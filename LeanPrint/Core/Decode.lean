import LeanPrint.Core.Plan
import LeanPrint.Core.Validate

/-! Strict decoder for the canonical schema-3 contracts, versions 1 and 2. This reads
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

private def field (json : Json) : Except String PlannedField := do
  return {
    original := ← required json "evidence", body := ← logical (← required json "body"),
    inlineCandidate := ← required json "inlineCandidate"}

private def parent (json : Json) : Except String PlannedParent := do
  let fields ← (← array json "fields").mapM field
  let original : Parent := {
    name := ← required json "name", type := ← required json "type",
    components := ← required json "components", fields := fields.map (·.original) }
  return {original, fields}

private def declaration (json : Json) : Except String PlannedDeclaration := do
  return {
    original := ← required json "logicalEvidence"
    occurrenceKey := ← required json "occurrenceKey"
    context := ← required json "context"
    contextRows := ← required json "contextRows"
    body := ← logical (← required json "body")
    displayBody := ← logical (← required json "displayBody")
    equation := ← required json "equation"
    definitionLabel := ← required json "definitionLabel"
    presentation := ← optionalLogical json "presentation"
    fieldsLabel := ← required json "fieldsLabel"
    fields := ← (← array json "fields").mapM field
    parents := ← (← array json "parents").mapM parent }

private partial def block (json : Json) : Except String PlannedBlock := do
  match ← required (α := String) json "kind" with
  | "declaration" => return .declaration (← declaration (← required json "value"))
  | "paragraph" => return .paragraph (← required json "text")
  | "formula" => return .formula (← required json "expr")
  | "literal" => return .literal (← required json "source")
  | "section" =>
    return .section (← required json "id") (← required json "title")
      (← required json "level") (← (← array json "children").mapM block)
  | "inclusion" => return .inclusion (← required json "id") (← (← array json "children").mapM block)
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
  -- Context rows are an ordered display partition, never a second selection.
  unless equivalentJson (toJson (decl.contextRows.flatMap (·.bindings))) (toJson decl.context) do
    throw "Context rows omit, duplicate or reorder planned bindings"
  if decl.original.kind == .theorem || decl.original.kind == .definition then
    checkLogical decl.displayBody scope
  let mut fieldScope ← validateFields decl.original.fields scope
  for parent in decl.parents do
    validateFormula parent.original.type fieldScope
    for f in parent.fields do
      fieldScope ← validateFields #[f.original] fieldScope
      checkLogical f.body fieldScope
    if let some components := parent.original.components then validateFormula components fieldScope
  for f in decl.fields do checkLogical f.body fieldScope

private partial def checkBlock : PlannedBlock → Except String Unit
  | .declaration decl => checkDeclaration decl
  | .paragraph _ => pure ()
  | .formula f => validateFormula f
  | .literal source => validateSource source
  | .section _ _ _ children | .inclusion _ children => children.forM checkBlock

/-- Decode a versioned selected plan. Duplicate inventories, source metadata,
counts and node keys must agree with the canonical typed value. -/
def decodePlan (json : Json) : Except String PlannedDocument := do
  unless (← required (α := Nat) json "schema") == 3 do throw "Expected LeanPrint schema 3"
  let version ← required (α := Nat) json "contractVersion"
  unless version == 1 || version == 2 do throw "Unsupported schema-3 contract version"
  let diagnostics ← required (α := Json) json "diagnostics"
  unless (← required (α := Nat) diagnostics "version") == 1 do throw "Unsupported diagnostic contract version"
  let result : PlannedDocument := {
    title := ← required json "title"
    assets := ← required json "assets"
    blocks := ← (← array json "blocks").mapM block
    coverage := ← required json "coverage"
    diagnostics := ← required diagnostics "entries" }
  validatePlannedDocument result
  result.blocks.forM checkBlock
  -- Reconstructing v1 verifies its duplicate declaration index and historical
  -- fragment keys against the same authoritative block tree.
  let canonical := if version == 1 then result.toJsonV1 else result.toJson
  unless equivalentJson canonical json do
    throw "Schema-3 plan has missing, conflicting or noncanonical contract fields"
  return result

instance : FromJson PlannedDocument := ⟨decodePlan⟩

end LeanPrint.Core
