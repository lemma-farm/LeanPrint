import LeanPrint.Core.Validate

/-! Shared wording, grouping and display planning. Backends only choose physical
widths, pagination, fonts and markup; they do not inspect Lean expressions. -/
namespace LeanPrint.Core
open Lean

/-- Source documentation remains evidence even when it is not displayed. -/
inductive FieldDescriptionPolicy where
  | sourceOnly
  | display
  /-- Use authored prose as the field introduction, falling back to its name
  when no description was supplied. -/
  | preferDescription
  deriving Inhabited, BEq, ToJson, FromJson

structure Policy where
  universal : String := "For every"
  existentialSingular : String := "There exists"
  existentialPlural : String := "There exist"
  assumption : String := "Assume that"
  letLabel : String := "Let"
  parameterLabel : String := "Parameters"
  hypothesisLabel : String := "Hypotheses"
  contextLabel : String := "Given"
  fieldDescriptions : FieldDescriptionPolicy := .sourceOnly
  /-- Normally refer readers to the parent structure. Expansion is an explicit
  document choice; original inherited fields remain source evidence either way. -/
  expandInheritedFields : Bool := false
  /-- Attach immediately following projection coercions to their owning
  structure. Standalone compilation always retains a complete presentation. -/
  attachProjectionRelationships : Bool := true
  deriving Inhabited, ToJson, FromJson

/-- Decode host editorial settings against the shared typed defaults. Unknown
keys are rejected so every host uses the same policy configuration semantics. -/
def Policy.fromPartialJson (json : Json) : Except String Policy := do
  let .obj supplied := json | throw "Expected an object of presentation settings"
  let mut merged := toJson ({} : Policy)
  for (key, value) in supplied.toList do
    unless (merged.getObjVal? key).isOk do throw s!"Unknown presentation setting: {key}"
    merged := merged.setObjVal! key value
  fromJson? merged

structure PlannedBinding where
  id : String
  tex : String
  formula : Formula
  typeTex : String
  isProp : Bool
  role : String
  originalBinding : Binding
  deriving Inhabited, ToJson, FromJson

inductive PlannedLogical where
  | formula (expr : Formula)
  | scope (label : String) (assumptions : Bool) (bindings : Array PlannedBinding)
      (continuation : String) (body : PlannedLogical) (compactBody joinNextScope : Bool)
  | assumption (label : String) (bindings : Array PlannedBinding)
      (premises : Array PlannedLogical) (continuation : String) (body : PlannedLogical)
  | letBindings (label : String) (bindings : Array PlannedBinding) (body : PlannedLogical)
  | group (role : GroupRole) (label : String) (children : Array PlannedLogical)
  deriving Inhabited

def GroupRole.wireName : GroupRole → String
  | .sequence => "sequence" | .alternatives => "alternatives" | .equivalence => "equivalence"

/-- A proposition-valued witness is still a binder introduction. Its factual
`isProp` category does not decide whether the authored name is displayed. -/
private inductive BindingPresentationRole where
  | introduction
  | assumption

private def bindingPlan (b : Binding)
    (presentationRole : BindingPresentationRole := .assumption) : PlannedBinding :=
  let isProp := b.kind != .variable
  let f := match presentationRole with
    | .introduction => b.display
    | .assumption => if isProp then b.type else b.display
  { id := b.id, tex := f.tex, formula := f, typeTex := b.type.tex, isProp
    role := if isProp then "hypothesis" else "parameter", originalBinding := b }

private def scopeLabel (policy : Policy) (header : ScopeHeader) (count : Nat) : String :=
  if !header.label.isEmpty then header.label else
  match header.kind with
  | .universal => policy.universal
  | .existential => if count == 1 then policy.existentialSingular else policy.existentialPlural
  | .comprehension => "Consists of"
  | .assumption => policy.assumption
  | .custom => ""

private def introducesConditions (kind : ScopeKind) : Bool :=
  kind == .existential || kind == .comprehension

private def scopeContinuation (kind : ScopeKind) (heading : String := "") : String :=
  let introduction := if introducesConditions kind then "such that" else ""
  if heading.isEmpty then introduction else
    (if introduction.isEmpty then "" else introduction ++ " ") ++ heading.toLower

private def quantifiedIntroduction (kind : ScopeKind) : Bool :=
  kind == .universal || kind == .existential

/-- Offer short quantified clauses as one flowing introduction. Their order,
labels and binding identities remain separate; backends still measure the fit.
Do not carry joining across an assumption, a local definition or a branch. -/
private def joinsScope (header : ScopeHeader) (bindings : Array Binding)
    (body : Logical) (child : PlannedLogical) : Bool :=
  match body, child with
  | .scope next nextBindings _, .scope _ false _ _ remainder _ _ =>
    quantifiedIntroduction header.kind && quantifiedIntroduction next.kind &&
      !bindings.isEmpty && !nextBindings.isEmpty && bindings.size + nextBindings.size <= 4 &&
      ((header.kind == .universal && next.kind == .universal) || match remainder with
      | .formula _ | .group .sequence .. => true
      | _ => false)
  | _, _ => false

private def bindingUses (binding : Binding) (id : BinderId) : Bool :=
  binding.type.references.contains id || binding.display.references.contains id ||
    binding.value.any (·.references.contains id)

private partial def logicalUses (logical : Logical) (id : BinderId) : Bool :=
  match logical with
  | .formula f => f.references.contains id
  | .scope _ bindings body | .letBindings bindings body =>
    bindings.any (bindingUses · id) || logicalUses body id
  | .assumption _ bindings premises body =>
    bindings.any (bindingUses · id) || premises.any (logicalUses · id) || logicalUses body id
  | .group _ _ children => children.any (logicalUses · id)

/-- Structural decisions are made once, before rendering. The source Logical
tree is retained on the declaration and never overwritten by the plan. -/
partial def planLogical (input : Logical) (policy : Policy := {}) : PlannedLogical :=
  match input with
  | .formula f => .formula f
  | .assumption header bindings premises body =>
    .assumption (scopeLabel policy header bindings.size) (bindings.map bindingPlan)
      (premises.map (planLogical · policy)) header.continuation (planLogical body policy)
  | .letBindings bindings body =>
    let shown := bindings.filter (fun b => b.kind == .variable || logicalUses body b.id ||
      bindings.any (fun other => other.id != b.id && bindingUses other b.id)) |>.map fun b =>
      let f := match b.value with
        | none => b.display
        | some value => { b.display with
            tex := b.display.tex ++ " := " ++ value.tex
            leanFallback := none, fragments := #[]
            equation := some {
              lhs := {tex := b.display.tex, leanFallback := b.display.leanFallback, fragments := b.display.fragments}
              rhs := {tex := value.tex, leanFallback := value.leanFallback, fragments := value.fragments} } }
      { bindingPlan b with tex := f.tex, formula := f }
    if shown.isEmpty then planLogical body policy else
      .letBindings policy.letLabel shown (planLogical body policy)
  | .group role label children =>
    if role == .sequence && children.size == 1 then planLogical children[0]! policy else
      .group role label (children.map (planLogical · policy))
  | .scope header bindings body => Id.run do
    let assumption := header.kind == .assumption
    let mut child := planLogical body policy
    let mut continuation := header.continuation
    if !assumption && continuation.isEmpty && header.inferContinuation then
      match child with
      | .group .sequence label children =>
        if children.size > 1 then
          continuation := scopeContinuation header.kind label
          child := .group .sequence "" children
      | .formula _ | .scope .. | .assumption .. =>
        continuation := scopeContinuation header.kind
      | _ => pure ()
    -- Older exports can record both the continuation and its child heading.
    -- They express the same introduction; keep one visible copy while the
    -- sequence and every mathematical child remain unchanged.
    if !assumption then
      if let .group .sequence label children := child then
        let repeated := scopeContinuation header.kind label
        if children.size > 1 && !label.isEmpty && continuation == repeated then
          child := .group .sequence "" children
    let compact := match child with | .formula _ => true | _ => false
    let join := joinsScope header bindings body child
    return .scope (scopeLabel policy header bindings.size) assumption
      (bindings.map (fun b => bindingPlan b (if assumption then .assumption else .introduction)))
      continuation child compact join

partial def PlannedLogical.toJson : PlannedLogical → Json
  | .formula expr => Json.mkObj [("kind", Lean.toJson "formula"), ("expr", Lean.toJson expr)]
  | .scope label assumptions bindings continuation body compactBody joinNextScope => Json.mkObj [
      ("kind", Lean.toJson "scope"), ("label", Lean.toJson label), ("assumptions", Lean.toJson assumptions),
      ("bindings", Lean.toJson bindings), ("continuation", Lean.toJson continuation),
      ("body", body.toJson), ("compactBody", Lean.toJson compactBody), ("joinNextScope", Lean.toJson joinNextScope)]
  | .assumption label bindings premises continuation body => Json.mkObj [
      ("kind", Lean.toJson "assumption"), ("label", Lean.toJson label),
      ("bindings", Lean.toJson bindings), ("premises", Json.arr (premises.map PlannedLogical.toJson)),
      ("continuation", Lean.toJson continuation), ("body", body.toJson)]
  | .letBindings label bindings body => Json.mkObj [
      ("kind", Lean.toJson "let"), ("label", Lean.toJson label), ("bindings", Lean.toJson bindings), ("body", body.toJson)]
  | .group role label children => Json.mkObj [
      ("kind", Lean.toJson "group"), ("role", Lean.toJson role.wireName), ("label", Lean.toJson label),
      ("children", Json.arr (children.map PlannedLogical.toJson))]

instance : ToJson PlannedLogical := ⟨PlannedLogical.toJson⟩

structure FieldPresentation where
  caption : String := ""
  description : String := ""
  deriving Inhabited, ToJson, FromJson

/-- Selected introduction, separate from retained declaration metadata.
A declaration signature opts in to a notation row. For definitions that row
uses `Definition.lhs`; a distinct `Declaration.signature` remains evidence.
Absent notation never removes the definition body. No textual equality is used. -/
structure DeclarationIntroduction where
  signature : Option Formula := none
  lead : Option Formula := none
  label : String := ""
  deriving Inhabited, ToJson, FromJson

structure PlannedField where
  original : Field
  body : PlannedLogical
  inlineCandidate : Bool
  presentation : FieldPresentation := {}
  deriving Inhabited

structure PlannedParent where
  original : Parent
  fields : Array PlannedField
  deriving Inhabited

structure ContextRow where
  label : String
  bindings : Array PlannedBinding
  deriving Inhabited, ToJson, FromJson

structure PlannedDeclaration where
  original : Declaration
  occurrenceKey : String
  context : Array PlannedBinding
  contextRows : Array ContextRow
  body : PlannedLogical
  displayBody : PlannedLogical
  equation : Option Formula
  definitionLabel : String
  introduction : DeclarationIntroduction := {}
  presentation : Option PlannedLogical
  fieldsLabel : String
  fields : Array PlannedField
  parents : Array PlannedParent
  deriving Inhabited

private def planField (field : Field) (policy : Policy) : PlannedField :=
  let body := if field.isProp then planLogical field.type policy else .formula field.binding
  let presentation : FieldPresentation := {
    caption := if policy.fieldDescriptions == .preferDescription && !field.doc.isEmpty then ""
      else field.name
    description := if policy.fieldDescriptions == .sourceOnly then "" else field.doc }
  { original := field, body, presentation, inlineCandidate := match body with
      | .formula _ => true
      | .scope _ _ _ _ (.formula _) true _ => true
      | _ => false }

private def contextRows (bindings : Array PlannedBinding) (policy : Policy) : Array ContextRow := Id.run do
  let mut rows : Array ContextRow := #[]
  for binding in bindings do
    let label := if binding.isProp then policy.hypothesisLabel else policy.parameterLabel
    if let some previous := rows.back? then
      if previous.label == label then
        rows := rows.set! (rows.size - 1) {previous with bindings := previous.bindings.push binding}
        continue
    rows := rows.push {label, bindings := #[binding]}
  -- An interleaved telescope is one context, not independently sortable lists.
  -- A neutral heading retains its order without repeating category headings.
  if rows.size > 2 then return #[{label := policy.contextLabel, bindings}]
  return rows

/-- Construct the defining equation once, inside all local-definition scopes.
Its evidence retains both operands; a fallback never claims to be literal source. -/
private partial def equationBody (lhs : Formula) : PlannedLogical → PlannedLogical
  | .letBindings label bindings body => .letBindings label bindings (equationBody lhs body)
  | .formula rhs => .formula {
      tex := lhs.tex ++ " := " ++ rhs.tex
      equation := some {
        lhs := {tex := lhs.tex, leanFallback := lhs.leanFallback, fragments := lhs.fragments}
        rhs := {tex := rhs.tex, leanFallback := rhs.leanFallback, fragments := rhs.fragments} }
      provenance := .derived "definition-equation" #[]
      references := lhs.references ++ rhs.references
      display := true
      evidence := some (Json.mkObj [("lhs", Lean.toJson lhs), ("rhs", Lean.toJson rhs)]) }
  | body => body

/-- Construct the map presentation from typed parts, preserving their navigation
and fallback fragments. Its ordinary arrow asserts no injectivity. -/
def ProjectionRelationship.formula (relationship : ProjectionRelationship) : Formula := Id.run do
  let parts := #[relationship.map, relationship.sourceType, relationship.targetType]
  let fragments := parts.map fun part => if part.fragments.isEmpty then
      match part.leanFallback with
      | some source => #[MathFragment.fallback part.tex source]
      | none => #[MathFragment.text part.tex]
    else part.fragments
  let tex := relationship.map.tex ++ " \\colon " ++ relationship.sourceType.tex ++
    " \\longrightarrow " ++ relationship.targetType.tex
  return {
    tex
    display := true
    fragments := fragments[0]! ++ #[.text " \\colon "] ++ fragments[1]! ++
      #[.text " \\longrightarrow "] ++ fragments[2]!
    references := parts.flatMap (·.references)
    provenance := .derived "direct-parent-coercion" #[relationship.projection]
    evidence := some (Lean.toJson relationship) }

def planDeclaration (decl : Declaration) (policy : Policy := {})
    (occurrencePath : String := "") : PlannedDeclaration :=
  let fields := if decl.fieldPresentation.isEmpty then decl.fields else decl.fieldPresentation
  let fields := if decl.parents.isEmpty then fields else fields.filter (!·.parent)
  let body := planLogical (decl.definition.map (·.body) |>.getD decl.body) policy
  let presentation := decl.definition.bind (·.presentation) |>.map (planLogical · policy)
  let displayBody := match presentation, decl.relationship, decl.definition with
    | some selected, _, _ => selected
    | none, some relation, _ => .formula relation.formula
    | none, none, some definition => if definition.isProp then body else equationBody definition.lhs body
    | none, none, none => body
  let context := decl.context.map bindingPlan
  let key := if decl.nodeKey.isEmpty then decl.id else decl.nodeKey
  { original := decl, occurrenceKey := if occurrencePath.isEmpty then key else occurrencePath ++ "/" ++ key
    context, contextRows := contextRows context policy
    body, displayBody, presentation
    equation := if decl.relationship.isNone && presentation.isNone && decl.definition.any (!·.isProp) then
      match displayBody with | .formula f => some f | _ => none
      else none
    definitionLabel := if decl.definition.any (·.isProp) then "means:" else ""
    introduction := {
      signature := if decl.relationship.isSome then none else
        match decl.definition with
        | some definition => decl.signature.map (fun _ => definition.lhs)
        | none => decl.signature
      lead := if decl.kind == .«inductive» then
        match decl.body with
        | .formula f => some { f with
            tex := "\\text{Define }" ++ f.tex ++ (if decl.inductiveRecursive then
              "\\text{ inductively as follows:}" else "\\text{ by cases as follows:}")
            fragments := #[.text "\\text{Define }"] ++ f.fragments ++ #[.text (if decl.inductiveRecursive then
              "\\text{ inductively as follows:}" else "\\text{ by cases as follows:}")] }
        | _ => none
        else none
      label := if decl.signature.isSome && decl.relationship.isNone && presentation.isNone &&
          decl.definition.any (·.isProp) then "means:" else "" }
    fieldsLabel := if fields.isEmpty then "" else if decl.kind == .«inductive» then "Constructors"
      else if decl.parents.isEmpty then "Contains the fields"
      else "New fields"
    fields := fields.map (planField · policy)
    parents := decl.parents.map fun p => {
      original := p
      fields := if policy.expandInheritedFields then p.fields.map (planField · policy) else #[]} }

private def fieldJson (field : PlannedField) (version : Nat) : Json := Json.mkObj ([
  ("id", Lean.toJson field.original.id), ("name", Lean.toJson field.original.name),
  ("binderId", Lean.toJson field.original.binderId),
  ("doc", Lean.toJson field.original.doc), ("isProp", Lean.toJson field.original.isProp),
  ("body", Lean.toJson field.body), ("inlineCandidate", Lean.toJson field.inlineCandidate),
  ("sources", Lean.toJson field.original.sources), ("evidence", Lean.toJson field.original)] ++
  if version >= 3 then [("presentation", Lean.toJson field.presentation)] else [])

def DeclarationKind.wireName : DeclarationKind → String
  | .theorem => "theorem" | .definition => "definition" | .structure => "structure"
  | .«inductive» => "inductive" | .literal => "literal"

/-- Keys follow declaration identity and structural path, not displayed text.
They are stable for an unchanged plan, not promised stable across arbitrary edits. -/
private partial def identifyNodes (value : Json) (path : String) (fragmentKeys : Bool) : Json :=
  match value with
  | .arr values => .arr (values.mapIdx fun i child => identifyNodes child s!"{path}/{i}" fragmentKeys)
  | .obj fields =>
    let result := Json.mkObj (fields.toList.map fun (key, child) =>
      (key, if ["evidence", "logicalEvidence", "originalBinding", "provenance", "source"].contains key ||
          (key == "fragments" && !fragmentKeys) then child
        else identifyNodes child (path ++ "/" ++ key) fragmentKeys))
    if (value.getObjVal? "kind").isOk || (value.getObjVal? "tex").isOk then
      result.setObjVal! "nodeKey" (Lean.toJson path)
    else result
  | other => other

private def sourceMetadata (decl : Declaration) : Json :=
  let (availability, reason) := if decl.source.isSome then ("available", none) else
    match decl.sourceAbsence with
    | .unknown reason => ("unknown", some reason)
    | .unavailable reason => ("unavailable", some reason)
  Json.mkObj [("version", Lean.toJson (1 : Nat)), ("owner", Lean.toJson decl.owner),
    ("availability", Lean.toJson availability), ("reason", Lean.toJson reason)]

private def originalJson (d : Declaration) (version : Nat) : Json :=
  let json := Lean.toJson d
  let json := if d.kind == .«inductive» then json else
    match json with
    | .obj fields => Json.mkObj (fields.toList.filter (·.1 != "inductiveRecursive"))
    | other => other
  let json := if version >= 6 then json else
    json.setObjVal! "parents" (Json.arr (d.parents.map fun parent =>
      match Lean.toJson parent with
      | .obj fields => Json.mkObj (fields.toList.filter (·.1 != "receiver"))
      | other => other))
  if version >= 4 then json else
    match json with
    | .obj fields => Json.mkObj (fields.toList.filter (·.1 != "relationship"))
    | other => other

private def declarationJson (d : PlannedDeclaration) (version : Nat) : Json :=
  let fragmentKeys := version == 1
  let key := d.occurrenceKey
  identifyNodes (Json.mkObj ([
  ("id", Lean.toJson d.original.id), ("name", Lean.toJson d.original.id),
  ("nodeKey", Lean.toJson (if d.original.nodeKey.isEmpty then d.original.id else d.original.nodeKey)),
  ("occurrenceKey", Lean.toJson d.occurrenceKey),
  ("selectionKey", Lean.toJson d.original.selectionKey),
  ("title", Lean.toJson d.original.title), ("kind", Lean.toJson d.original.kind.wireName),
  ("sourceKind", Lean.toJson d.original.sourceKind),
  ("section", Lean.toJson d.original.section), ("doc", Lean.toJson d.original.doc),
  ("leanType", Lean.toJson d.original.leanType), ("hasSorry", Lean.toJson d.original.hasSorry),
  ("newPage", Lean.toJson d.original.newPage),
  ("htmlMacros", d.original.htmlMacros),
  ("context", Lean.toJson d.context), ("body", Lean.toJson d.body),
  ("contextRows", Lean.toJson d.contextRows), ("displayBody", Lean.toJson d.displayBody),
  ("equation", Lean.toJson d.equation), ("definitionLabel", Lean.toJson d.definitionLabel),
  ("fieldsLabel", Lean.toJson d.fieldsLabel),
  ("signature", Lean.toJson d.original.signature),
  ("lhs", Lean.toJson (d.original.definition.map (·.lhs))),
  ("isProp", Lean.toJson (d.original.definition.map (·.isProp) |>.getD false)),
  ("presentation", Lean.toJson d.presentation), ("fields", Json.arr (d.fields.map (fieldJson · version))),
  ("parents", Json.arr (d.parents.map fun p => Json.mkObj ([
    ("name", Lean.toJson p.original.name), ("type", Lean.toJson p.original.type),
    ("components", Lean.toJson p.original.components), ("fields", Json.arr (p.fields.map (fieldJson · version)))] ++
    if version >= 6 then p.original.receiver.toList.map (fun receiver => ("receiver", Lean.toJson receiver)) else []))),
  ("source", Lean.toJson d.original.source), ("writtenAs", Lean.toJson d.original.writtenAs),
  ("sourceMetadata", sourceMetadata d.original),
  ("logicalEvidence", originalJson d.original version)] ++
    if version >= 3 then [("introduction", Lean.toJson d.introduction)] else [])) key fragmentKeys

private partial def Logical.requiresV6 : Logical → Bool
  | .formula _ => false
  | .scope header _ body => header.kind == .comprehension || body.requiresV6
  | .assumption header _ premises body =>
    header.kind == .comprehension || premises.any Logical.requiresV6 || body.requiresV6
  | .letBindings _ body => body.requiresV6
  | .group _ _ children => children.any Logical.requiresV6

def Declaration.requiresV6 (d : Declaration) : Bool :=
  d.body.requiresV6 || d.definition.any (fun definition =>
    definition.body.requiresV6 || definition.presentation.any Logical.requiresV6) ||
  (d.fields ++ d.fieldPresentation).any (fun field => field.type.requiresV6) ||
  d.parents.any (fun parent => parent.receiver.isSome || parent.fields.any (fun field => field.type.requiresV6))

def PlannedDeclaration.contractVersion (d : PlannedDeclaration) : Nat :=
  if d.original.requiresV6 then 6 else if d.original.relationship.isSome then 4 else 3

def PlannedDeclaration.toJson (d : PlannedDeclaration) : Json :=
  declarationJson d d.contractVersion

instance : ToJson PlannedDeclaration := ⟨PlannedDeclaration.toJson⟩

/-- A complete declaration displayed as a subordinate part of another object.
Its context, occurrence and evidence remain independent. -/
structure PlannedAttachment where
  caption : String
  declaration : PlannedDeclaration
  deriving Inhabited

inductive PlannedBlock where
  | declaration (value : PlannedDeclaration)
  | attachedDeclarations (owner : PlannedDeclaration) (attachments : Array PlannedAttachment)
  | paragraph (text : String)
  | formula (value : Formula)
  | literal (source : SourceSpan)
  | section (id title : String) (level : Nat) (children : Array PlannedBlock)
  | editorialGroup (id title note : String) (children : Array PlannedBlock)
  | inclusion (id : String) (children : Array PlannedBlock)
  deriving Inhabited

private partial def blockJson (version : Nat) : PlannedBlock → Json
  | .declaration value => Json.mkObj [("kind", Lean.toJson "declaration"), ("value", declarationJson value version)]
  | .attachedDeclarations owner attachments => Json.mkObj [
      ("kind", Lean.toJson "attachedDeclarations"), ("owner", declarationJson owner version),
      ("attachments", Json.arr (attachments.map fun item => Json.mkObj [
        ("caption", Lean.toJson item.caption), ("declaration", declarationJson item.declaration version)]))]
  | .paragraph text => Json.mkObj [("kind", Lean.toJson "paragraph"), ("text", Lean.toJson text)]
  | .formula value => Json.mkObj [("kind", Lean.toJson "formula"), ("expr", Lean.toJson value)]
  | .literal source => Json.mkObj [("kind", Lean.toJson "literal"), ("source", Lean.toJson source)]
  | .section id title level children => Json.mkObj [
      ("kind", Lean.toJson "section"), ("id", Lean.toJson id), ("title", Lean.toJson title),
      ("level", Lean.toJson level), ("children", Json.arr (children.map (blockJson version)))]
  | .editorialGroup id title note children => Json.mkObj [
      ("kind", Lean.toJson "editorialGroup"), ("id", Lean.toJson id),
      ("title", Lean.toJson title), ("note", Lean.toJson note),
      ("children", Json.arr (children.map (blockJson version)))]
  | .inclusion id children => Json.mkObj [("kind", Lean.toJson "inclusion"), ("id", Lean.toJson id),
      ("children", Json.arr (children.map (blockJson version)))]

/-- New composition shapes require a new contract; standalone relationships
keep version 4 and ordinary declarations keep version 3. -/
partial def PlannedBlock.contractVersion : PlannedBlock → Nat
  | .attachedDeclarations owner attachments =>
    attachments.foldl (fun version item => max version item.declaration.contractVersion)
      (max 5 owner.contractVersion)
  | .declaration value => value.contractVersion
  | .section _ _ _ children | .editorialGroup _ _ _ children | .inclusion _ children =>
    children.foldl (fun version child => max version child.contractVersion) 3
  | _ => 3

def PlannedBlock.toJson (block : PlannedBlock) : Json := blockJson block.contractVersion block

partial def PlannedBlock.declarations : PlannedBlock → Array PlannedDeclaration
  | .declaration value => #[value]
  | .attachedDeclarations owner attachments => #[owner] ++ attachments.map (·.declaration)
  | .section _ _ _ children | .editorialGroup _ _ _ children | .inclusion _ children =>
    children.flatMap PlannedBlock.declarations
  | _ => #[]

structure CoverageEntry where
  selectionKey : String
  declarationId : String
  occurrenceKey : String
  deriving Inhabited, ToJson, FromJson

/-- `rendered` and `fallback` partition emitted declaration occurrences.
Unavailable and omitted entries come only from explicit selection evidence. -/
structure CoverageReport where
  version : Nat := 1
  selectionKnown : Bool
  selected : Array Selection
  rendered : Array CoverageEntry
  fallback : Array CoverageEntry
  unavailable : Array Selection
  omitted : Array Selection
  accountingComplete : Bool := false
  deriving Inhabited, ToJson, FromJson

def validateCoverage (report : CoverageReport) : Except String Unit := do
  unless report.version == 1 do throw "Unsupported coverage contract version"
  let emitted := report.rendered ++ report.fallback
  let mut occurrences : Array String := #[]
  for entry in emitted do
    if entry.occurrenceKey.isEmpty || occurrences.contains entry.occurrenceKey then
      throw s!"Duplicate or empty coverage occurrence: {entry.occurrenceKey}"
    occurrences := occurrences.push entry.occurrenceKey
  unless report.selectionKnown do
    unless report.selected.isEmpty && report.unavailable.isEmpty && report.omitted.isEmpty do
      throw "An unknown selection inventory cannot assert selected or omitted entries"
    return
  let mut keys : Array String := #[]
  for selected in report.selected do
    if selected.key.isEmpty || keys.contains selected.key then
      throw s!"Duplicate or empty selection key: {selected.key}"
    keys := keys.push selected.key
    let emittedForSelection := emitted.filter (·.selectionKey == selected.key)
    if selected.disposition == .render then
      unless emittedForSelection.size == 1 do throw s!"Selection was not emitted exactly once: {selected.key}"
      if let some id := selected.declarationId then
        unless emittedForSelection[0]!.declarationId == id do throw s!"Selection declaration changed: {selected.key}"
    else
      unless emittedForSelection.isEmpty do throw s!"Unavailable/omitted selection was also emitted: {selected.key}"
      unless selected.reason.any (!·.isEmpty) do throw s!"Missing selection disposition reason: {selected.key}"
  for entry in emitted do
    unless keys.contains entry.selectionKey do throw s!"Emitted occurrence was not selected: {entry.occurrenceKey}"
  let unavailable := report.selected.filter (·.disposition == .unavailable)
  let omitted := report.selected.filter (·.disposition == .omitted)
  unless unavailable == report.unavailable && omitted == report.omitted do
    throw "Unavailable/omitted inventory does not match selection dispositions"

private partial def fragmentFallback : MathFragment → Bool
  | .fallback .. => true
  | .text _ => false
  | .reference _ children | .group children => children.any fragmentFallback

private def partFallback (part : FormulaPart) : Bool :=
  part.leanFallback.isSome || part.fragments.any fragmentFallback

private def formulaFallback (formula : Formula) : Bool :=
  formula.leanFallback.isSome || formula.fragments.any fragmentFallback ||
    formula.equation.any (fun e => partFallback e.lhs || partFallback e.rhs)

private partial def logicalFallback : PlannedLogical → Bool
  | .formula f => formulaFallback f
  | .scope _ _ bindings _ body _ _ | .letBindings _ bindings body =>
    bindings.any (fun b => formulaFallback b.formula) || logicalFallback body
  | .assumption _ _ premises _ body => premises.any logicalFallback || logicalFallback body
  | .group _ _ children => children.any logicalFallback

private def declarationFallback (decl : PlannedDeclaration) : Bool :=
  let introduction := decl.introduction.signature.any formulaFallback || decl.introduction.lead.any formulaFallback
  let common := introduction || decl.context.any (fun b => formulaFallback b.formula)
  match decl.original.kind with
  | .theorem | .definition => common || logicalFallback decl.displayBody
  | .structure | .«inductive» => common || decl.fields.any (fun f => logicalFallback f.body) ||
      decl.parents.any (fun p => formulaFallback p.original.type || p.original.components.any formulaFallback ||
        p.original.receiver.any formulaFallback ||
        p.fields.any (fun f => logicalFallback f.body))
  | .literal => introduction || decl.original.writtenAs.any formulaFallback

private def coverage (selections : Option (Array Selection)) (declarations : Array PlannedDeclaration) : CoverageReport := Id.run do
  let mut rendered := #[]
  let mut fallback := #[]
  for decl in declarations do
    let entry : CoverageEntry := {
      selectionKey := decl.original.selectionKey
      declarationId := decl.original.id, occurrenceKey := decl.occurrenceKey }
    if declarationFallback decl then fallback := fallback.push entry else rendered := rendered.push entry
  let selected := selections.getD #[]
  let report : CoverageReport := {
    selectionKnown := selections.isSome, selected, rendered, fallback
    unavailable := selected.filter (·.disposition == .unavailable)
    omitted := selected.filter (·.disposition == .omitted) }
  return {report with accountingComplete := selections.isSome && (validateCoverage report).isOk}

structure PlannedDocument where
  title : String
  assets : Assets
  blocks : Array PlannedBlock
  coverage : CoverageReport
  diagnostics : Array Diagnostic := #[]
  deriving Inhabited

private def coverageJson (report : CoverageReport) : Json :=
  (Lean.toJson report).setObjVal! "counts" (Json.mkObj [
    ("selected", if report.selectionKnown then Lean.toJson report.selected.size else Json.null),
    ("rendered", Lean.toJson report.rendered.size), ("fallback", Lean.toJson report.fallback.size),
    ("unavailable", Lean.toJson report.unavailable.size), ("omitted", Lean.toJson report.omitted.size)])

private def documentJson (doc : PlannedDocument) (version : Nat) : Json :=
  Json.mkObj ([
  ("schema", Lean.toJson (3 : Nat)), ("contractVersion", Lean.toJson version),
  ("title", Lean.toJson doc.title), ("assets", Lean.toJson doc.assets),
  ("coverage", coverageJson doc.coverage),
  ("diagnostics", Json.mkObj [("version", Lean.toJson (1 : Nat)), ("entries", Lean.toJson doc.diagnostics)]),
  ("blocks", Json.arr (doc.blocks.map (blockJson version)))] ++
  if version == 1 then [("declarations", Json.arr ((doc.blocks.flatMap PlannedBlock.declarations).map
    (fun declaration => declarationJson declaration 1)))] else [])

/-- Emit the smallest contract that represents the selected composition. -/
def PlannedDocument.toJson (doc : PlannedDocument) : Json := documentJson doc
  (doc.blocks.foldl (fun version block => max version block.contractVersion) 3)

def PlannedDocument.toJsonV3 (doc : PlannedDocument) : Json := documentJson doc 3

def PlannedDocument.toJsonV4 (doc : PlannedDocument) : Json := documentJson doc 4

def PlannedDocument.toJsonV5 (doc : PlannedDocument) : Json := documentJson doc 5

def PlannedDocument.toJsonV6 (doc : PlannedDocument) : Json := documentJson doc 6

/-- Version-1 canonical reconstruction for strict backwards-compatible reading.
New producers should use `toJson`; this retains the historical duplicate index. -/
def PlannedDocument.toJsonV1 (doc : PlannedDocument) : Json := documentJson doc 1

/-- Reconstruct the legacy version-2 shape for strict compatibility validation. -/
def PlannedDocument.toJsonV2 (doc : PlannedDocument) : Json := documentJson doc 2

instance : ToJson PlannedDocument := ⟨PlannedDocument.toJson⟩

partial def planBlock (input : Block) (policy : Policy) (path : String := "block") : PlannedBlock :=
  match input with
  | .declaration value => .declaration (planDeclaration value policy path)
  | .paragraph text => .paragraph text
  | .formula value => .formula value
  | .literal source => .literal source
  | .section id title level children => .section id title level
      (children.mapIdx fun i child => planBlock child policy s!"{path}/section/{i}")
  | .editorialGroup id title note children => .editorialGroup id title note
      (children.mapIdx fun i child => planBlock child policy s!"{path}/group/{i}")
  | .inclusion id children => .inclusion id
      (children.mapIdx fun i child => planBlock child policy s!"{path}/inclusion/{i}")

/-- Local, identity-based composition of complete planned declarations. Never
move source content or alter already allocated occurrence identities. -/
partial def attachProjectionRelationships (blocks : Array PlannedBlock) : Array PlannedBlock := Id.run do
  let mut output := #[]
  let mut i := 0
  while i < blocks.size do
    let block := blocks[i]!
    match block with
    | .declaration owner =>
      let mut attachments : Array PlannedAttachment := #[]
      if owner.original.kind == .structure then
        while i + attachments.size + 1 < blocks.size do
          let .declaration next := blocks[i + attachments.size + 1]! | break
          unless next.original.relationship.any (·.owner == owner.original.id) do break
          attachments := attachments.push {caption := next.original.title, declaration := next}
      if !attachments.isEmpty then
        output := output.push (.attachedDeclarations owner attachments)
      else output := output.push block
      i := i + attachments.size + 1
    | .section id title level children =>
      output := output.push (.section id title level (attachProjectionRelationships children))
      i := i + 1
    | .inclusion id children =>
      output := output.push (.inclusion id (attachProjectionRelationships children))
      i := i + 1
    | _ =>
      output := output.push block
      i := i + 1
  return output

/-- Assemble already-planned blocks without replanning, rebasing identities, or
changing presentation choices. Derive coverage and its diagnostics from exactly
these blocks. Selection completeness requires an explicit host inventory;
callers still validate the resulting document at their normal output boundary. -/
def PlannedDocument.ofBlocks (title : String) (blocks : Array PlannedBlock)
    (assets : Assets := {}) (selections : Option (Array Selection) := none)
    (diagnostics : Array Diagnostic := #[]) : PlannedDocument :=
  let report := LeanPrint.Core.coverage selections (blocks.flatMap PlannedBlock.declarations)
  let fallbackDiagnostics := report.fallback.map fun entry => {
    severity := .warning, code := "presentation.fallback",
    message := "This declaration occurrence contains generated Lean fallback."
    selectionKey := if entry.selectionKey.isEmpty then none else some entry.selectionKey
    occurrenceKey := some entry.occurrenceKey : Diagnostic }
  let coverageDiagnostic := if report.selectionKnown then #[] else #[{
    severity := .information, code := "coverage.selection_unknown",
    message := "The input did not record a complete selection inventory; completeness cannot be established." : Diagnostic }]
  { title, assets, blocks, coverage := report,
    diagnostics := diagnostics ++ fallbackDiagnostics ++ coverageDiagnostic }

def plan (doc : Document) (policy : Policy := {}) : PlannedDocument :=
  let blocks := doc.blocks.mapIdx fun i block => planBlock block policy s!"document/{i}"
  let blocks := if policy.attachProjectionRelationships then attachProjectionRelationships blocks else blocks
  PlannedDocument.ofBlocks doc.title blocks doc.assets doc.selections doc.diagnostics

/-- Occurrence identity is checked separately from declaration identity: the
same declaration may intentionally appear several times in a document. -/
def validateOccurrences (doc : PlannedDocument) : Except String Unit := do
  let mut seen : Array String := #[]
  for decl in doc.blocks.flatMap PlannedBlock.declarations do
    if decl.occurrenceKey.isEmpty || seen.contains decl.occurrenceKey then
      throw s!"Duplicate or empty document occurrence: {decl.occurrenceKey}"
    seen := seen.push decl.occurrenceKey

private partial def validateLogicalPresentation : PlannedLogical → Except String Unit
  | .formula formula => validateFormulaPresentation formula
  | .scope _ _ bindings _ body _ _ | .letBindings _ bindings body => do
    bindings.forM (fun binding => validateFormulaPresentation binding.formula)
    validateLogicalPresentation body
  | .assumption _ _ premises _ body => do
    premises.forM validateLogicalPresentation
    validateLogicalPresentation body
  | .group _ _ children => children.forM validateLogicalPresentation

private def validateDeclarationPresentation (decl : PlannedDeclaration) : Except String Unit := do
  if let some signature := decl.introduction.signature then validateFormulaPresentation signature
  if let some lead := decl.introduction.lead then validateFormulaPresentation lead
  if decl.original.kind == .literal then
    if let some written := decl.original.writtenAs then validateFormulaPresentation written
    return
  decl.context.forM (fun binding => validateFormulaPresentation binding.formula)
  match decl.original.kind with
  | .theorem | .definition =>
    validateLogicalPresentation decl.displayBody
  | .structure | .«inductive» =>
    for field in decl.fields do validateLogicalPresentation field.body
    for parent in decl.parents do
      validateFormulaPresentation parent.original.type
      if let some components := parent.original.components then validateFormulaPresentation components
      if let some receiver := parent.original.receiver then validateFormulaPresentation receiver
      for field in parent.fields do validateLogicalPresentation field.body
  | .literal => pure ()

private partial def validateBlockPresentation : PlannedBlock → Except String Unit
  | .declaration decl => (validateDeclarationPresentation decl).mapError
      (fun message => s!"{decl.original.id}: {message}")
  | .attachedDeclarations owner attachments => do
    unless !attachments.isEmpty do throw "Attached declarations require at least one attachment"
    validateDeclarationPresentation owner
    for item in attachments do
      unless !item.caption.trimAscii.toString.isEmpty do throw "Attachment captions must not be blank"
      validateDeclarationPresentation item.declaration
  | .formula formula => validateFormulaPresentation formula
  | .section _ _ _ children | .editorialGroup _ _ _ children | .inclusion _ children =>
    children.forM validateBlockPresentation
  | .paragraph _ | .literal _ => pure ()

/-- Audit the selected-plan inventory against the actual emitted plan, without
reconstructing or changing any mathematical presentation choices. -/
def validatePlannedDocument (doc : PlannedDocument) : Except String Unit := do
  let .obj glyphs := doc.assets.glyphs | throw "Invalid glyph asset map"
  for (key, value) in glyphs.toList do
    unless key.toList.length == 1 && (value.getStr?).isOk do
      throw s!"Invalid mathematical glyph: {key}"
  doc.blocks.forM validateBlockPresentation
  validateOccurrences doc
  validateCoverage doc.coverage
  let declarations := doc.blocks.flatMap PlannedBlock.declarations
  let expected := coverage (if doc.coverage.selectionKnown then some doc.coverage.selected else none) declarations
  unless Lean.toJson expected == Lean.toJson doc.coverage do
    throw "Coverage inventory does not describe the emitted plan"
  for diagnostic in doc.diagnostics do
    unless !diagnostic.code.isEmpty && !diagnostic.message.isEmpty do throw "Empty diagnostic code or message"
    if let some occurrence := diagnostic.occurrenceKey then
      unless declarations.any (·.occurrenceKey == occurrence) do
        throw s!"Diagnostic references an unknown occurrence: {occurrence}"
    if let some selection := diagnostic.selectionKey then
      if doc.coverage.selectionKnown && !doc.coverage.selected.any (·.key == selection) then
        throw s!"Diagnostic references an unknown selection: {selection}"
  for entry in doc.coverage.fallback do
    unless doc.diagnostics.any (fun d => d.code == "presentation.fallback" && d.occurrenceKey == some entry.occurrenceKey) do
      throw s!"Fallback occurrence lacks its diagnostic: {entry.occurrenceKey}"

end LeanPrint.Core
