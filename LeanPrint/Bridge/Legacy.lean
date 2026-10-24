import LeanPrint.Core.Model
import LeanPrint.Bridge.Navigation

/-! A checked ingress for the schema-2 mathematical export. Semantic layout is
already fixed by `LeanPrint.Bridge.LegacyDocument`; this module only transfers
that structure into the typed, output-independent model. The complete legacy
declaration remains explicit evidence. Missing literal spans are never inferred
from Lean's pretty-printer. -/
namespace LeanPrint.Bridge.Legacy
open Lean LeanPrint.Core

private def fail (path message : String) : Except String α :=
  .error s!"{path}: {message}"

private def member (j : Json) (key path : String) : Except String Json :=
  match j.getObjVal? key with
  | .ok value => .ok value
  | .error _ => fail path s!"missing `{key}`"

private def optional (j : Json) (key : String) : Option Json :=
  (j.getObjVal? key).toOption

private def string (j : Json) (path : String) : Except String String :=
  match j with
  | .str value => .ok value
  | _ => fail path "expected string"

private def boolean (j : Json) (path : String) : Except String Bool :=
  match j with
  | .bool value => .ok value
  | _ => fail path "expected boolean"

private def natural (j : Json) (path : String) : Except String Nat :=
  match j.getNat? with
  | .ok value => .ok value
  | .error _ => fail path "expected natural number"

private def array (j : Json) (path : String) : Except String (Array Json) :=
  match j with
  | .arr values => .ok values
  | _ => fail path "expected array"

private def requiredString (j : Json) (key path : String) : Except String String := do
  string (← member j key path) s!"{path}.{key}"

private def requiredBool (j : Json) (key path : String) : Except String Bool := do
  boolean (← member j key path) s!"{path}.{key}"

private def requiredArray (j : Json) (key path : String) : Except String (Array Json) := do
  array (← member j key path) s!"{path}.{key}"

private def optionalString (j : Json) (key path : String) : Except String (Option String) := do
  match optional j key with
  | none | some .null => return none
  | some value => return some (← string value s!"{path}.{key}")

private def optionalBool (j : Json) (key path : String) : Except String (Option Bool) := do
  match optional j key with
  | none | some .null => return none
  | some value => return some (← boolean value s!"{path}.{key}")

private def optionalArray (j : Json) (key path : String) : Except String (Array Json) := do
  match optional j key with
  | none | some .null => return #[]
  | some value => array value s!"{path}.{key}"

private def strings (j : Json) (path : String) : Except String (Array String) := do
  let values ← array j path
  values.mapIdxM fun i value => string value s!"{path}[{i}]"

private def span (j : Json) (path : String) : Except String SourceSpan := do
  let file ← requiredString j "file" path
  let startByte ← natural (← member j "startByte" path) s!"{path}.startByte"
  let endByte ← natural (← member j "endByte" path) s!"{path}.endByte"
  let text ← requiredString j "text" path
  if endByte < startByte || endByte - startByte != text.utf8ByteSize then
    fail path "source byte range does not match its exact text"
  else
    return { file, startByte, endByte, text }

private def optionalSpan (j : Json) (key path : String) : Except String (Option SourceSpan) := do
  match optional j key with
  | none | some .null => return none
  | some value => return some (← span value s!"{path}.{key}")

private def optionalOwner (j : Json) (path : String) : Except String (Option SourceOwner) := do
  match optional j "sourceOwner" with
  | none | some .null => return none
  | some value =>
    let moduleName ← requiredString value "module" s!"{path}.sourceOwner"
    let declaration ← optionalString value "declaration" s!"{path}.sourceOwner"
    let file ← optionalString value "file" s!"{path}.sourceOwner"
    return some { moduleName, declaration, file }

private partial def onlyFallback : MathFragment → Bool
  | .fallback .. => true
  | .text tex => tex.trimAscii.isEmpty
  | .reference _ children | .group children => children.all onlyFallback

/-- A leaf with `leanSource` is generated pretty Lean, not literal author text.
The schema-2 TeX itself does not state which printer rule made it, so its
provenance is marked legacy and its raw expression is kept as evidence. -/
private def formula (j : Json) (declaration path : String) : Except String Formula := do
  match j with
  | .str tex =>
    let (tex, fragments) ← Navigation.extract tex
    return { tex, fragments, provenance := .legacy s!"schema 2 string at {path}" }
  | .obj _ =>
    let rawTex ← requiredString j "tex" path
    let (tex, fragments) ← match optional j "fragments" with
      | some (.arr values) => do
        let fragments ← values.mapM MathFragment.fromJson
        if !fragments.isEmpty &&
            String.join (fragments.toList.map MathFragment.plainTex) != rawTex then
          fail path "structured fragments differ from printed TeX"
        pure (rawTex, fragments)
      | some _ => fail path "fragments must be an array"
      | none => Navigation.extract rawTex
    let fallback ← optionalString j "leanSource" path
    let refs ← match optional j "references" with
      | none => pure #[]
      | some value => strings value s!"{path}.references"
    let display := (← optionalBool j "display" path).getD false
    let provenance := match fallback with
      | some pretty => Origin.elaborated declaration pretty
      | none => Origin.legacy s!"schema 2 printed expression at {path}"
    let result : Formula := {
      tex := tex
      -- Preserve already-rendered mathematics when only a subexpression is
      -- unsupported. Its fallback fragment and the complete elaborated source
      -- remain evidence; only a wholly unsupported expression becomes a code block.
      leanFallback := if fragments.isEmpty || fragments.all onlyFallback then fallback else none
      provenance := provenance
      references := refs
      fragments := fragments
      display := display
      evidence := some j
    }
    return result
  | _ => fail path "expected mathematical formula object or string"

/-- An empty ID is reserved for a display-only grouped binder whose schema-2
record has no binding identity. Its original source binders remain in `sources`.
Individual binders must have an ID. -/
private def binding (j : Json) (declaration path : String) : Except String Binding := do
  let sources ← optionalArray j "sources" path
  let id ← match ← optionalString j "id" path with
    | some id => pure id
    | none =>
      if !sources.isEmpty || optional j "bindingTex" != none &&
          optional j "nameTex" == some (toJson "") then
        pure ""
      else fail path "individual binding has no ID"
  let name := (← optionalString j "name" path).getD ""
  let type ← formula (← member j "type" path) declaration s!"{path}.type"
  let shown ← match ← optionalString j "bindingTex" path with
    | some value => pure value
    | none => requiredString j "nameTex" path
  let displayInput := match optional j "bindingFragments" with
    | some fragments => Json.mkObj [("tex", toJson shown), ("fragments", fragments)]
    | none => toJson shown
  let display ← formula displayInput declaration s!"{path}.bindingTex"
  let prop ← requiredBool j "isProp" path
  let inst ← requiredBool j "instance" path
  let kind := if inst then BindingKind.instance else if prop then .hypothesis else .variable
  let value ← match optional j "value" with
    | none | some .null => pure none
    | some value => pure (some (← formula value declaration s!"{path}.value"))
  return { id, name, display, type, kind, value, sources }

private def bindings (j : Json) (declaration path : String) : Except String (Array Binding) := do
  let values ← array j path
  values.mapIdxM fun i value => binding value declaration s!"{path}[{i}]"

private def role (value path : String) : Except String GroupRole :=
  match value with
  | "sequence" => .ok .sequence
  | "alternatives" => .ok .alternatives
  | "equivalence" => .ok .equivalence
  | _ => fail path s!"unsupported logical role `{value}`"

private partial def hasNestedPremise : Logical → Bool
  | .formula _ => false
  | .group _ _ children => children.any hasNestedPremise
  | .scope .. | .letBindings .. | .assumption .. => true

/-- An older schema-2 exporter appended this exact existential continuation to
`bindingTex` without appending its text fragment. Repair that recorded compiler
suffix only at existential scope ingress; any other mismatch remains an error. -/
private def archivedExistentialBinding (j : Json) : Json := Id.run do
  let some (.str shown) := optional j "bindingTex" | return j
  let some (.arr raw) := optional j "bindingFragments" | return j
  let some fragments := (raw.mapM MathFragment.fromJson).toOption | return j
  let plain := String.join (fragments.toList.map MathFragment.plainTex)
  let suffix := "\\text{ such that}"
  unless shown == plain ++ suffix do return j
  return j.setObjVal! "bindingFragments" (toJson (raw.push <|
    Json.mkObj [("kind", toJson "text"), ("tex", toJson suffix)]))

/-- The oldest schema-2 display-group row omitted category flags. Its enclosing
scope is the category witness; ordinary identified binders remain strict. -/
private def archivedScopeBinding (assumptions : Bool) (j : Json) : Json :=
  if optional j "isProp" == none && optional j "instance" == none &&
      optional j "id" == none && optional j "nameTex" == some (toJson "") &&
      (optional j "bindingTex").isSome && (optional j "type").isSome then
    j.setObjVal! "isProp" (toJson assumptions) |>.setObjVal! "instance" (toJson false)
  else j

/-- A historical let display row has presentation but no binder identity.
Retain its entire original row as source evidence instead of inventing an ID. -/
private def archivedLetBinding (j : Json) : Json :=
  if optional j "id" == none && optional j "sources" == none &&
      (optional j "nameTex").isSome && (optional j "value").isSome then
    j.setObjVal! "sources" (toJson #[j]) |>.setObjVal! "instance" (toJson false)
  else if optional j "instance" == none then j.setObjVal! "instance" (toJson false)
  else j

private partial def logical (j : Json) (declaration path : String) : Except String Logical := do
  match ← requiredString j "kind" path with
  | "formula" =>
    return .formula (← formula (← member j "expr" path) declaration s!"{path}.expr")
  | "scope" =>
    let label ← requiredString j "label" path
    let assumptions ← requiredBool j "assumptions" path
    let kind ← match optional j "scopeKind" with
      | some value => fromJson? (α := ScopeKind) value
      | none => pure <| if assumptions then ScopeKind.assumption
        else if label == "For every" then .universal
        else if label == "There exists" || label == "There exist" then .existential
        else .custom
    unless (kind == .assumption) == assumptions do
      fail path "scope kind disagrees with assumption boundary"
    let continuation := (← optionalString j "continuation" path).getD ""
    let rawBindings ← requiredArray j "bindings" path
    let rawBindings := rawBindings.map (archivedScopeBinding assumptions)
    let rawBindings := if kind == .existential && !rawBindings.isEmpty then
      rawBindings.set! (rawBindings.size - 1) (archivedExistentialBinding rawBindings.back!)
    else rawBindings
    let bs ← bindings (toJson rawBindings) declaration s!"{path}.bindings"
    let body ← logical (← member j "body" path) declaration s!"{path}.body"
    let header : ScopeHeader := {
      kind, label, continuation
      inferContinuation := (optional j "scopeKind").isSome }
    if assumptions then
      let premiseInputs ← match optional j "premises" with
        | some value => array value s!"{path}.premises"
        | none => rawBindings.mapIdxM fun i value => do
          let typeJson ← member value "type" s!"{path}.bindings[{i}]"
          match optional typeJson "logical" with
          | some nested => pure nested
          | none => pure <| Json.mkObj [("kind", toJson "formula"),
              ("expr", typeJson)]
      unless premiseInputs.size == bs.size do
        fail path "assumption premises must match proof bindings"
      let premises ← premiseInputs.mapIdxM fun i value =>
        logical value declaration s!"{path}.premises[{i}]"
      if premises.any hasNestedPremise then
        return .assumption header bs premises body
    return .scope header bs body
  | "let" =>
    -- Archived schema-2 lets omitted the instance flag before it was part of
    -- the wire format. The logical node proves this is a let, never an
    -- instance binder; all other binding kinds still require the flag.
    let raw ← requiredArray j "bindings" path
    let normalized := raw.map archivedLetBinding
    let bs ← bindings (toJson normalized) declaration s!"{path}.bindings"
    let body ← logical (← member j "body" path) declaration s!"{path}.body"
    return .letBindings bs body
  | "group" =>
    let r ← role (← requiredString j "role" path) s!"{path}.role"
    let label ← requiredString j "label" path
    let values ← requiredArray j "children" path
    let children ← values.mapIdxM fun i value =>
      logical value declaration s!"{path}.children[{i}]"
    return .group r label children
  | other => fail path s!"unsupported logical kind `{other}`"

private def expressionLogical (j : Json) (declaration path : String) : Except String Logical := do
  logical (← member j "logical" path) declaration s!"{path}.logical"

/-- Internal ingress for an elaborated open proposition. It shares the existing
expression decoder without manufacturing a definition or a kernel declaration. -/
def openProposition (expression : Json) (parameters : Array Json)
    (occurrenceId : String) : Except String Core.Declaration := do
  let body ← expressionLogical expression occurrenceId "proposition"
  let context ← bindings (toJson parameters) occurrenceId "proposition.context"
  return {
    id := occurrenceId, selectionKey := occurrenceId, title := "",
    kind := .theorem, sourceKind := "open-proposition", context, body,
    sourceAbsence := .unavailable "Open proposition in an elaborator context; no kernel declaration"
    evidence := some <| Json.mkObj [
      ("kind", toJson "open-proposition"), ("expression", expression),
      ("context", toJson parameters)] }

private def field (j : Json) (declaration path : String)
    (inherited : Bool := false) : Except String Field := do
  let name ← requiredString j "name" path
  let id := (← optionalString j "declarationName" path).getD name
  let binderId ← optionalString j "id" path
  let doc := (← optionalString j "doc" path).getD ""
  let isProp ← requiredBool j "isProp" path
  let type ← expressionLogical (← member j "type" path) declaration s!"{path}.type"
  let shown ← match ← optionalString j "bindingTex" path with
    | some value => pure value
    | none => requiredString j "nameTex" path
  let bindingInput := match optional j "bindingFragments" with
    | some fragments => Json.mkObj [("tex", toJson shown), ("fragments", fragments)]
    | none => toJson shown
  let binding ← formula bindingInput declaration s!"{path}.binding"
  let parent ← match ← optionalBool j "parent" path with
    | some value => pure value
    | none => if inherited && isProp then pure false else fail path "missing `parent`"
  let sources ← (← optionalArray j "sources" path).mapIdxM fun i source =>
    requiredString source "id" s!"{path}.sources[{i}]"
  return { id, binderId, name, doc, isProp, binding, type, parent, sources }

private def fields (j : Json) (declaration path : String)
    (inherited : Bool := false) : Except String (Array Field) := do
  let values ← array j path
  values.mapIdxM fun i value => field value declaration s!"{path}[{i}]" inherited

private def parent (j : Json) (declaration path : String) : Except String Parent := do
  let name ← requiredString j "name" path
  let type ← formula (← member j "type" path) declaration s!"{path}.type"
  let components ← match ← optionalString j "componentsTex" path with
    | some value => if value.isEmpty then pure none else
        pure (some (← formula (toJson value) declaration s!"{path}.componentsTex"))
    | none => pure none
  let receiver ← match optional j "receiver" with
    | none | some .null => pure none
    | some value => pure (some (← formula value declaration s!"{path}.receiver"))
  let fs ← fields (← member j "fields" path) declaration s!"{path}.fields" true
  return { name, type, components, receiver, fields := fs }

private def parents (j : Json) (declaration path : String) : Except String (Array Parent) := do
  let values ← array j path
  values.mapIdxM fun i value => parent value declaration s!"{path}[{i}]"

private def declaration (j : Json) (path : String) : Except String Core.Declaration := do
  let id ← requiredString j "name" path
  let title ← requiredString j "title" path
  let kind ← match ← requiredString j "kind" path with
    | "theorem" => pure DeclarationKind.theorem
    | "definition" => pure .definition
    | "structure" => pure .structure
    | other => fail path s!"unsupported declaration kind `{other}`"
  let sectionTitle ← requiredString j "section" path
  let doc ← requiredString j "doc" path
  let leanType ← requiredString j "leanType" path
  let hasSorry ← requiredBool j "hasSorry" path
  let newPage ← requiredBool j "newPage" path
  let htmlMacros ← member j "htmlMacros" path
  let typeJson ← member j "type" path
  let inspectionType ← formula typeJson id s!"{path}.type"
  let source ← optionalSpan j "sourceSpan" path
  let owner ← optionalOwner j path
  let mut context := #[]
  let mut body : Logical := .formula inspectionType
  let mut signature : Option Formula := none
  let mut definition : Option Definition := none
  let mut relationship : Option ProjectionRelationship := none
  let mut ps := #[]
  let mut fs := #[]
  let mut fieldPresentation := #[]
  match kind with
  | .theorem =>
    body ← expressionLogical typeJson id s!"{path}.type"
    if (← optionalBool j "hasNotation" path).getD false then
      signature := some (← formula (← member j "nameTex" path) id s!"{path}.nameTex")
  | .definition =>
    let d ← member j "definition" path
    context ← bindings (← member d "parameters" s!"{path}.definition") id s!"{path}.definition.parameters"
    let lhs ← formula (← member d "lhs" s!"{path}.definition") id s!"{path}.definition.lhs"
    -- Old exports did not distinguish authored notation from a generated name.
    if (← optionalBool j "hasNotation" path).getD true then signature := some lhs
    let value ← member d "body" s!"{path}.definition"
    body ← expressionLogical value id s!"{path}.definition.body"
    let presentation ← match optional d "presentation" with
      | none | some .null => pure none
      | some value => pure (some (← expressionLogical value id s!"{path}.definition.presentation"))
    let isProp ← requiredBool d "isProp" s!"{path}.definition"
    let resultType ← match optional d "resultType" with
      | none | some .null => pure none
      | some value => pure (some (← formula value id s!"{path}.definition.resultType"))
    definition := some { lhs, body, presentation, isProp, resultType }
    if let some value := optional d "relationship" then
      if value != .null then
        relationship := some {
          family := ← requiredString value "family" path
          owner := ← requiredString value "owner" path
          parent := ← requiredString value "parent" path
          projection := ← requiredString value "projection" path
          sourceType := ← formula (← member value "sourceType" path) id s!"{path}.relationship.sourceType"
          targetType := ← formula (← member value "targetType" path) id s!"{path}.relationship.targetType"
          map := ← formula (← member value "map" path) id s!"{path}.relationship.map" }
  | .structure =>
    context ← bindings (← member j "parameters" path) id s!"{path}.parameters"
    ps ← parents (← member j "parents" path) id s!"{path}.parents"
    fs ← fields (← member j "fields" path) id s!"{path}.fields"
    if let some value := optional j "fieldPresentation" then
      fieldPresentation ← fields value id s!"{path}.fieldPresentation"
    let lhs ← formula (← member j "lhs" path) id s!"{path}.lhs"
    -- Old exports did not distinguish authored notation from a generated name.
    if (← optionalBool j "hasNotation" path).getD true then signature := some lhs
    body := .formula lhs
  | .literal => fail path "literal declarations belong to reference ingress"
  let result : Core.Declaration := {
    id, title, kind, «section» := sectionTitle,
    doc, leanType, hasSorry, newPage, context, body,
    signature, definition, relationship,
    sourceKind := if relationship.isSome then "instance" else "",
    parents := ps, fields := fs, fieldPresentation, source, owner,
    sourceAbsence := .unknown "The legacy export supplied no exact sourceSpan for this declaration",
    htmlMacros := htmlMacros,
    evidence := some j
  }
  return result

/-- Schema-2 `section` is an ordered transition marker shared by notes and
declarations. Materialize its consecutive runs without reordering either. -/
private def sectionBlocks (items : Array (String × Block)) : Array Block := Id.run do
  let mut result : Array Block := #[]
  let mut activeTitle := ""
  let mut active : Array Block := #[]
  let mut serial := 0
  for (title, block) in items do
    if title != activeTitle then
      if !active.isEmpty then
        result := result.push (.section s!"legacy-section-{serial}" activeTitle 1 active)
        serial := serial + 1
        active := #[]
      activeTitle := title
    if title.isEmpty then result := result.push block
    else active := active.push block
  if !active.isEmpty then
    result := result.push (.section s!"legacy-section-{serial}" activeTitle 1 active)
  return result

private structure EditorialNote where
  beforeDeclaration : Nat
  text : String
  sectionTitle : String

private def editorialNotes (j : Json) (count : Nat) : Except String (Array EditorialNote) := do
  let values ← optionalArray j "notes" "document"
  values.mapIdxM fun i value => do
    let path := s!"document.notes[{i}]"
    let beforeDeclaration ← natural (← member value "beforeDeclaration" path)
      s!"{path}.beforeDeclaration"
    if beforeDeclaration > count then fail path "note position exceeds declaration count"
    return {
      beforeDeclaration := beforeDeclaration
      text := ← requiredString value "text" path
      sectionTitle := ← requiredString value "section" path
    }

private structure EditorialGroup where
  id : String
  title : String
  note : String
  deriving BEq

private def editorialGroup? (j : Json) (path : String) : Except String (Option EditorialGroup) := do
  match optional j "group" with
  | none | some .null => return none
  | some group =>
    let id ← requiredString group "id" s!"{path}.group"
    let title ← requiredString group "title" s!"{path}.group"
    let note ← requiredString group "note" s!"{path}.group"
    if id.isEmpty || title.isEmpty then fail path "group ID and title must be nonempty"
    return some { id, title, note }

private def editorialConventions (j : Json) : Except String (Array (String × String)) := do
  match optional j "conventions" with
  | none => return #[]
  | some (.obj values) =>
    let mut result := #[]
    for (trigger, explanation) in values.toList do
      if trigger.isEmpty then fail "document.conventions" "empty notation trigger"
      result := result.push (trigger, ← string explanation s!"document.conventions.{trigger}")
    return result
  | some _ => fail "document.conventions" "expected notation convention map"

private def formulaUses (f : Formula) (trigger : String) : Bool :=
  f.leanFallback.isNone && (f.tex.splitOn trigger).length > 1

private partial def logicalUses (value : Logical) (trigger : String) : Bool :=
  match value with
  | .formula f => formulaUses f trigger
  | .scope _ bindings body | .letBindings bindings body =>
    bindings.any (fun b => formulaUses b.display trigger || formulaUses b.type trigger ||
      b.value.any (formulaUses · trigger)) || logicalUses body trigger
  | .assumption _ bindings premises body =>
    bindings.any (fun b => formulaUses b.display trigger || formulaUses b.type trigger) ||
      premises.any (logicalUses · trigger) || logicalUses body trigger
  | .group _ _ children => children.any (logicalUses · trigger)

private def declarationUses (decl : Core.Declaration) (trigger : String) : Bool :=
  let context := decl.context.any (fun b => formulaUses b.display trigger || formulaUses b.type trigger)
  let body := match decl.definition with
    | some definition => formulaUses definition.lhs trigger ||
        logicalUses (definition.presentation.getD definition.body) trigger
    | none => logicalUses decl.body trigger || decl.signature.any (formulaUses · trigger)
  let fields := decl.fieldPresentation ++ decl.fields
  context || body || fields.any (fun f => formulaUses f.binding trigger || logicalUses f.type trigger) ||
    decl.parents.any (fun p => formulaUses p.type trigger || p.receiver.any (formulaUses · trigger) || p.fields.any
      (fun f => formulaUses f.binding trigger || logicalUses f.type trigger))

/-- An authored note can occur before the first declaration or after the last.
Groups own contiguous declarations only; a note cannot be silently moved across
a group boundary. -/
private def documentBlocks (raw : Array Json) (declarations : Array Core.Declaration)
    (notes : Array EditorialNote) (conventions : Array (String × String)) : Except String (Array Block) := do
  let mut items : Array (String × Block) := #[]
  let mut seenGroups : Array String := #[]
  let mut usedConventions : Array String := #[]
  let mut index := 0
  while index ≤ declarations.size do
    for note in notes do
      if note.beforeDeclaration == index then
        items := items.push (note.sectionTitle, .paragraph note.text)
    if index == declarations.size then break
    let path := s!"document.declarations[{index}]"
    let some group ← editorialGroup? raw[index]! path | do
      for (trigger, explanation) in conventions do
        if !usedConventions.contains trigger && declarationUses declarations[index]! trigger then
          items := items.push (declarations[index]!.section, .paragraph explanation)
          usedConventions := usedConventions.push trigger
      items := items.push (declarations[index]!.section, .declaration declarations[index]!)
      index := index + 1
      continue
    if seenGroups.contains group.id then fail path "noncontiguous declaration group"
    seenGroups := seenGroups.push group.id
    let sectionTitle := declarations[index]!.section
    let mut members : Array Block := #[]
    while index < declarations.size do
      let found ← editorialGroup? raw[index]! s!"document.declarations[{index}]"
      if found != some group then break
      if declarations[index]!.section != sectionTitle then
        fail path "group crosses a section boundary"
      if !members.isEmpty && notes.any (·.beforeDeclaration == index) then
        fail path "document note interrupts a declaration group"
      members := members.push (.declaration declarations[index]!)
      index := index + 1
    if members.size < 2 then fail path "declaration group needs at least two members"
    for (trigger, explanation) in conventions do
      if !usedConventions.contains trigger &&
          (declarations.extract (index - members.size) index).any (declarationUses · trigger) then
        items := items.push (sectionTitle, .paragraph explanation)
        usedConventions := usedConventions.push trigger
    items := items.push (sectionTitle, .editorialGroup group.id group.title group.note members)
  return sectionBlocks items

/-- Strictly ingest a schema-2 pretty export. Unsupported structure is an
explicit error; no renderer must reconstruct these semantics. -/
def document (j : Json) : Except String Core.Document := do
  let schema ← natural (← member j "schema" "document") "document.schema"
  if schema != 2 then fail "document" s!"expected schema 2, got {schema}"
  let mode ← requiredString j "mode" "document"
  if mode != "pretty" then fail "document" s!"expected pretty mode, got `{mode}`"
  let title ← requiredString j "title" "document"
  let preamble ← requiredString j "preamble" "document"
  let glyphs ← member j "glyphs" "document"
  let ds ← requiredArray j "declarations" "document"
  let declarations ← ds.mapIdxM fun i value => do
    let d ← declaration value s!"document.declarations[{i}]"
    return { d with selectionKey := s!"pretty/{i}" }
  let notes ← editorialNotes j declarations.size
  let conventions ← editorialConventions j
  let blocks ← documentBlocks ds declarations notes conventions
  let selections := declarations.map fun d =>
    { key := d.selectionKey, declarationId := some d.id : Selection }
  return { title := title, assets := {texPreamble := preamble, glyphs := glyphs}, blocks := blocks, selections := some selections }

/-- Literal reference export keeps each declaration's exact author slice. Its
kind and structural preview remain in the raw evidence; the mathematical body
is deliberately empty because literal Lean text is not TeX. -/
private def referenceDeclaration (j : Json) (path : String) : Except String Core.Declaration := do
  let id ← requiredString j "name" path
  let legacyKind ← requiredString j "kind" path
  let label ← requiredString j "label" path
  let sourceText ← requiredString j "source" path
  let some source ← optionalSpan j "sourceSpan" path
    | fail path "reference declaration lacks exact source span"
  if source.text != sourceText then fail path "source span differs from literal declaration text"
  let doc ← requiredString j "doc" path
  let leanType ← requiredString j "leanType" path
  let hasSorry ← requiredBool j "hasSorry" path
  let writtenText ← requiredString j "writtenAs" path
  let owner ← optionalOwner j path
  let writtenAs : Option Formula := if writtenText.isEmpty then none else
    some { tex := writtenText, provenance := Origin.legacy s!"schema 1 annotation preview for {id}" }
  let body : Logical := .formula { tex := "", provenance := .literal source, source := some source }
  let result : Core.Declaration := {
    id := id
    nodeKey := s!"{id}@{source.file}:{source.startByte}"
    title := if label.isEmpty then id else label
    kind := .literal
    sourceKind := legacyKind
    doc := doc
    leanType := leanType
    hasSorry := hasSorry
    body := body
    source := some source
    owner := owner
    writtenAs := writtenAs
    evidence := some j
  }
  return result

def referenceDocument (j : Json) : Except String Core.Document := do
  let schema ← natural (← member j "schema" "document") "document.schema"
  if schema != 1 then fail "document" s!"expected reference schema 1, got {schema}"
  let mode ← requiredString j "mode" "document"
  if mode != "reference" then fail "document" s!"expected reference mode, got `{mode}`"
  let title ← requiredString j "title" "document"
  let htmlMacros ← member j "htmlMacros" "document"
  let ds ← requiredArray j "declarations" "document"
  let declarations ← ds.mapIdxM fun i value => do
    let d ← referenceDeclaration value s!"document.declarations[{i}]"
    return { d with selectionKey := s!"reference/{i}" }
  let blocks := declarations.map Block.declaration
  let selections := declarations.map fun d =>
    { key := d.selectionKey, declarationId := some d.id : Selection }
  return { title := title, assets := { htmlMacros := htmlMacros }, blocks := blocks, selections := some selections }

def anyDocument (j : Json) : Except String Core.Document := do
  match ← requiredString j "mode" "document" with
  | "pretty" => document j
  | "reference" => referenceDocument j
  | other => fail "document" s!"unsupported mode `{other}`"

end LeanPrint.Bridge.Legacy
