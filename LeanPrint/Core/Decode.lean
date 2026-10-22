import LeanPrint.Core.Plan
import LeanPrint.Core.Validate

/-! Strict decoder for the canonical schema-3 contracts, versions 1 through 6. This reads
the chosen plan; it never re-runs presentation planning or infers missing flags.
Schema-1/2 migration belongs to `LeanPrint.Bridge`, not this module. -/
namespace LeanPrint.Core
open Lean

private def required [FromJson α] (json : Json) (key : String) : Except String α :=
  (json.getObjValAs? α key).mapError (fun error => s!"{key}: {error}")

private def array (json : Json) (key : String) : Except String (Array Json) :=
  required json key

/-- JSON object field order has no semantic significance. Arrays retain order. -/
partial def equivalentJson (left right : Json) : Bool :=
  match left, right with
  | .obj xs, .obj ys => xs.toList.length == ys.toList.length &&
      xs.toList.all (fun (key, value) =>
        (right.getObjVal? key).toOption.any (equivalentJson value))
  | .arr xs, .arr ys => xs.size == ys.size &&
      (xs.zip ys).all (fun (x, y) => equivalentJson x y)
  | _, _ => left == right

private partial def logical (json : Json) : Except String PlannedLogical := do
  match ← required (α := String) json "kind" with
  | "formula" => return .formula (← required json "expr")
  | "scope" =>
    return .scope (← required json "label") (← required json "assumptions")
      (← required json "bindings") (← required json "continuation")
      (← logical (← required json "body")) (← required json "compactBody")
      (← required json "joinNextScope")
  | "assumption" =>
    return .assumption (← required json "label") (← required json "bindings")
      (← (← array json "premises").mapM logical) (← required json "continuation")
      (← logical (← required json "body"))
  | "let" =>
    return .letBindings (← required json "label") (← required json "bindings")
      (← logical (← required json "body"))
  | "group" =>
    let role ← match ← required (α := String) json "role" with
      | "sequence" => pure GroupRole.sequence
      | "alternatives" => pure GroupRole.alternatives
      | "equivalence" => pure GroupRole.equivalence
      | value => throw s!"Unknown planned group role: {value}"
    return .group role (← required json "label") (← (← array json "children").mapM logical)
  | value => throw s!"Unknown planned logical kind: {value}"

private def optionalLogical (json : Json) (key : String) : Except String (Option PlannedLogical) := do
  match ← json.getObjVal? key with
  | .null => return none
  | value => return some (← logical value)

private def field (version : Nat) (json : Json) : Except String PlannedField := do
  let original : Field ← required json "evidence"
  let presentation ← if version >= 3 then required json "presentation" else
    pure ({caption := original.name, description := original.doc} : FieldPresentation)
  return {
    original, presentation, body := ← logical (← required json "body"),
    inlineCandidate := ← required json "inlineCandidate"}

private def parent (version : Nat) (original : Parent) (json : Json) : Except String PlannedParent := do
  let fields ← (← array json "fields").mapM (field version)
  let receiver ← if version >= 6 then
    match (json.getObjVal? "receiver").toOption with
    | none => pure none
    | some value => some <$> fromJson? value
    else pure none
  let displayed : Parent := {
    name := ← required json "name", type := ← required json "type",
    components := ← required json "components", fields := original.fields, receiver }
  unless equivalentJson (toJson displayed) (toJson original) do
    throw "Planned parent contradicts its original parent evidence"
  unless fields.isEmpty || equivalentJson (toJson (fields.map (·.original))) (toJson original.fields) do
    throw "Inherited fields must be omitted or expanded completely in source order"
  return {original, fields}

private def declaration (version : Nat) (json : Json) : Except String PlannedDeclaration := do
  let original : Declaration ← required json "logicalEvidence"
  unless version >= 6 || !original.requiresV6 do
    throw "Comprehensions and parent receiver aliases require contract version 6"
  let parents ← array json "parents"
  unless parents.size == original.parents.size do throw "Planned parent inventory contradicts source evidence"
  let parents ← parents.mapIdxM fun i value => parent version original.parents[i]! value
  let definitionLabel : String ← required json "definitionLabel"
  let introduction ← if version >= 3 then required json "introduction" else
    pure ({
      signature := original.signature
      lead := if original.kind == .definition && !definitionLabel.isEmpty then
        original.definition.map (·.lhs) else none
      label := if original.kind == .definition then definitionLabel else "" } : DeclarationIntroduction)
  return {
    original, introduction
    occurrenceKey := ← required json "occurrenceKey"
    context := ← required json "context"
    contextRows := ← required json "contextRows"
    body := ← logical (← required json "body")
    displayBody := ← logical (← required json "displayBody")
    equation := ← required json "equation"
    definitionLabel
    presentation := ← optionalLogical json "presentation"
    fieldsLabel := ← required json "fieldsLabel"
    fields := ← (← array json "fields").mapM (field version)
    parents }

private partial def block (version : Nat) (json : Json) : Except String PlannedBlock := do
  match ← required (α := String) json "kind" with
  | "declaration" => return .declaration (← declaration version (← required json "value"))
  | "attachedDeclarations" => do
    unless version >= 5 do throw "Attached declarations require contract version 5"
    let attachments ← (← array json "attachments").mapM fun item => do
      return PlannedAttachment.mk (← required item "caption")
        (← declaration version (← required item "declaration"))
    return .attachedDeclarations (← declaration version (← required json "owner")) attachments
  | "paragraph" => return .paragraph (← required json "text")
  | "formula" => return .formula (← required json "expr")
  | "literal" => return .literal (← required json "source")
  | "section" =>
    return .section (← required json "id") (← required json "title")
      (← required json "level") (← (← array json "children").mapM (block version))
  | "editorialGroup" =>
    return .editorialGroup (← required json "id") (← required json "title")
      (← required json "note") (← (← array json "children").mapM (block version))
  | "inclusion" => return .inclusion (← required json "id") (← (← array json "children").mapM (block version))
  | value => throw s!"Unknown planned document block: {value}"

private def checkBinding (binding : PlannedBinding) (scope : Array BinderId) : Except String (Array BinderId) := do
  unless binding.id == binding.originalBinding.id && binding.tex == binding.formula.tex &&
      binding.typeTex == binding.originalBinding.type.tex &&
      binding.isProp == (binding.originalBinding.kind != .variable) do
    throw "Planned binding contradicts its retained binding evidence"
  let scope ← validateBindings #[binding.originalBinding] scope
  validateFormula binding.formula scope
  return scope

private def checkBindings (bindings : Array PlannedBinding) (scope : Array BinderId) :
    Except String (Array BinderId) := do
  let mut scope := scope
  for binding in bindings do scope ← checkBinding binding scope
  return scope

private partial def checkLogical (node : PlannedLogical) (scope : Array BinderId) : Except String Unit := do
  match node with
  | .formula f => validateFormula f scope
  | .scope _ _ bindings _ body _ _ | .letBindings _ bindings body =>
    checkLogical body (← checkBindings bindings scope)
  | .assumption _ bindings premises _ body =>
    unless bindings.size == premises.size do throw "Planned assumption premise/binding count mismatch"
    let mut scope := scope
    for (binding, premise) in bindings.zip premises do
      checkLogical premise scope
      scope ← checkBinding binding scope
    checkLogical body scope
  | .group _ _ children => children.forM (checkLogical · scope)

private def checkDeclaration (decl : PlannedDeclaration) : Except String Unit := do
  validateDeclaration decl.original
  let scope ← checkBindings decl.context #[]
  if let some signature := decl.introduction.signature then validateFormula signature scope
  if let some lead := decl.introduction.lead then validateFormula lead scope
  -- Context rows are an ordered display partition, never a second selection.
  unless equivalentJson (toJson (decl.contextRows.flatMap (·.bindings))) (toJson decl.context) do
    throw "Context rows omit, duplicate or reorder planned bindings"
  if decl.original.kind == .theorem || decl.original.kind == .definition then
    checkLogical decl.displayBody scope
  let mut fieldScope ← validateFields decl.original.fields scope
  for parent in decl.parents do
    validateFormula parent.original.type fieldScope
    if let some receiver := parent.original.receiver then validateFormula receiver fieldScope
    for i in [:parent.original.fields.size] do
      fieldScope ← validateFields #[parent.original.fields[i]!] fieldScope
      if let some shown := parent.fields[i]? then checkLogical shown.body fieldScope
    if let some components := parent.original.components then validateFormula components fieldScope
  for f in decl.fields do checkLogical f.body fieldScope

private partial def checkBlock : PlannedBlock → Except String Unit
  | .declaration decl => checkDeclaration decl
  | .attachedDeclarations owner attachments => do
    checkDeclaration owner
    attachments.forM (fun item => checkDeclaration item.declaration)
  | .paragraph _ => pure ()
  | .formula f => validateFormula f
  | .literal source => validateSource source
  | .editorialGroup id title _ children => do
    if id.isEmpty || title.isEmpty || children.size < 2 then
      throw "Editorial groups need an ID, title, and at least two declarations"
    for child in children do
      let .declaration decl := child
        | throw "Editorial groups contain declarations only"
      checkDeclaration decl
  | .section _ _ _ children | .inclusion _ children => children.forM checkBlock

/-- Decode a versioned selected plan. Duplicate inventories, source metadata,
counts and node keys must agree with the canonical typed value. -/
def decodePlan (json : Json) : Except String PlannedDocument := do
  unless (← required (α := Nat) json "schema") == 3 do throw "Expected LeanPrint schema 3"
  let version ← required (α := Nat) json "contractVersion"
  unless [1, 2, 3, 4, 5, 6].contains version do throw "Unsupported schema-3 contract version"
  let diagnostics ← required (α := Json) json "diagnostics"
  unless (← required (α := Nat) diagnostics "version") == 1 do throw "Unsupported diagnostic contract version"
  let result : PlannedDocument := {
    title := ← required json "title"
    assets := ← required json "assets"
    blocks := ← (← array json "blocks").mapM (block version)
    coverage := ← required json "coverage"
    diagnostics := ← required diagnostics "entries" }
  validatePlannedDocument result
  result.blocks.forM checkBlock
  -- Reconstructing v1 verifies its duplicate declaration index and historical
  -- fragment keys against the same authoritative block tree.
  let canonical := if version == 1 then result.toJsonV1 else if version == 2 then result.toJsonV2
    else if version == 3 then result.toJsonV3 else if version == 4 then result.toJsonV4
    else if version == 5 then result.toJsonV5 else result.toJsonV6
  unless equivalentJson canonical json do
    throw "Schema-3 plan has missing, conflicting or noncanonical contract fields"
  return result

instance : FromJson PlannedDocument := ⟨decodePlan⟩

end LeanPrint.Core
