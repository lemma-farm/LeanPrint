import LeanPrint.Compile
import LeanPrint.Core.Decode
import LeanPrint.Presentation

open Lean Elab Command LeanPrint LeanPrint.Compiler

namespace ProjectionCoercionTest

@[tex_name "D"] structure Data (n : Nat) where
  value : Nat

@[tex_name "S"] structure Solution (n : Nat) extends Data n where
  condition : True

attribute [tex_name "data"] Solution.toData

/-- A solution can be used wherever its underlying data are expected. -/
instance {n : Nat} : CoeOut (Solution n) (Data n) := ⟨Solution.toData⟩

structure Eta (n : Nat) extends Data n
instance eta {n : Nat} : Coe (Eta n) (Data n) := ⟨fun x => x.toData⟩

structure Computed (n : Nat) extends Data n
instance computed {n : Nat} : CoeOut (Computed n) (Data n) :=
  ⟨fun x => {value := x.value + 1}⟩

structure Field (n : Nat) where
  data : Data n
instance field {n : Nat} : CoeOut (Field n) (Data n) := ⟨Field.data⟩

structure Box (α : Type) where
  value : α
instance toParameter {α : Type} : CoeOut (Box α) α := ⟨Box.value⟩
instance toFunction {α : Type} : Coe (Box α) (Unit → α) := ⟨fun x _ => x.value⟩

structure Grandchild (n : Nat) extends Solution n
instance composed {n : Nat} : CoeOut (Grandchild n) (Data n) := ⟨fun x => x.toSolution.toData⟩

@[instance_reducible] def unregistered {n : Nat} : CoeOut (Solution n) (Data n) := ⟨Solution.toData⟩

structure Guarded (n : Nat) extends Data n
instance guarded {n : Nat} [Fact (n > 0)] : CoeOut (Guarded n) (Data n) := ⟨Guarded.toData⟩

run_elab do
  let env ← getEnv
  let sources := sourceEntries.getState env
  let some source := sources.find? fun e => e.kind == "instance" && e.source.contains "⟨Solution.toData⟩"
    | throwError "Anonymous instance source was not captured"
  unless !source.declarationName.isAnonymous && (env.find? source.declarationName).isSome do
    throwError "Source capture lost the generated instance name"
  unless (sourceEntryAt? env source.file source.offset).any (·.declarationName == source.declarationName) do
    throwError "Host source lookup lost the instance identity"
  let some identity ← withProjectionCoercion? source.declarationName fun v => pure v.toProjectionCoercionIdentity
    | throwError "Direct projection was not recognized"
  unless identity.owner == ``Solution && identity.parent == ``Data &&
      identity.projection == ``Solution.toData && identity.family == ``CoeOut do
    throwError "Wrong projection relationship"
  for name in [``eta, ``guarded] do
    unless (← withProjectionCoercion? name fun _ => pure ()).isSome do
      throwError "Supported coercion rejected: {name}"
  for name in [``computed, ``field, ``toParameter, ``toFunction, ``composed, ``unregistered] do
    if (← withProjectionCoercion? name fun _ => pure ()).isSome then
      throwError "Unsupported coercion was described as an underlying structure: {name}"
  let context := capturePresentationContextFrom env
    (LeanPrint.compact.set (← getOptions) true) #[``Data, ``Solution]
  let single ← compileSourceEntry source "host/instance" (context := some context)
  let original := single.declaration.original
  let some relation := original.relationship | throwError "Typed relationship missing"
  unless original.source.any (·.text == source.source) && original.definition.isSome &&
      original.id == source.declarationName.toString && original.sourceKind == "instance" do
    throwError "Instance evidence or literal source was lost"
  unless single.declaration.introduction.signature.isNone &&
      single.declaration.introduction.label.isEmpty &&
      single.declaration.equation.isNone do
    throwError "Instance was presented as a defining equation"
  let .formula formula := single.declaration.displayBody | throwError "Missing map presentation"
  unless formula.tex.contains "data \\colon" && formula.tex.contains "\\longrightarrow" &&
      !formula.tex.contains "\\hookrightarrow" && !formula.tex.contains "CoeOut" do
    throwError "Unexpected map presentation: {formula.tex}"
  unless formula.tex == relation.formula.tex && !formula.references.isEmpty &&
      !relation.map.fragments.isEmpty do
    throwError "Typed composition or binding/navigation evidence lost"
  unless (← ofExcept <| Core.decodePlan single.toJson).toJson == single.toJson do
    throwError "Relationship plan failed canonical decoding"
  let authored : Core.Logical := .formula {tex := "\\pi"}
  let explicit := { original with definition := original.definition.map fun d =>
      {d with presentation := some authored} }
  let .formula selected := (Core.planDeclaration explicit).displayBody
    | throwError "Explicit presentation lost"
  unless selected.tex == "\\pi" do
    throwError "Automatic relationship overrode explicit presentation"
  let fallbackRelation := { relation with map := {relation.map with
    tex := "\\text{unprinted}", leanFallback := some "unprinted", fragments := #[]} }
  let fallback ← ofExcept <| compileDocument {single.compilation.document with blocks := #[.declaration
    {original with relationship := some fallbackRelation}]}
  unless fallback.planned.coverage.fallback.size == 1 &&
      (Core.decodePlan fallback.toJson).isOk do
    throwError "Composable fallback lost coverage or produced an invalid fragment"
  let batch ← compileDeclarations #[
    {name := ``Solution, occurrenceId := "host/owner"},
    {name := source.declarationName, occurrenceId := "host/instance"}] (context := some context)
  let some (Core.PlannedBlock.attachedDeclarations owner attachments) := batch.planned.blocks[0]?
    | throwError "Adjacent relationship was not attached to its structure"
  unless owner.original.id == (``Solution).toString && attachments.size == 1 &&
      attachments[0]!.caption == "Underlying structure" && batch.declarations.size == 2 &&
      batch.planned.coverage.accountingComplete do
    throwError "Attachment dropped an occurrence"
  let some attached := batch.declaration? "host/instance" | throwError "Attached instance lost"
  let .formula attachedFormula := attached.displayBody | throwError "Attached map lost"
  -- Fresh Lean local IDs belong to each extraction; the displayed mathematics
  -- and declaration identities remain independent of selection and placement.
  unless attachedFormula.tex == formula.tex &&
      attached.original.relationship.any (·.projection == relation.projection) do
    throwError "Singleton/batch relationship presentation differs"
  let separate ← compileDocument batch.document {attachProjectionRelationships := false} |> ofExcept
  unless separate.planned.blocks.size == 2 do throwError "Host placement policy ignored"
  for before in separate.declarations, after in batch.declarations do
    unless before.occurrenceKey == after.occurrenceKey do
      throwError "Attachment changed a declaration's navigation identity"
  unless (Core.decodePlan batch.toJson).isOk &&
      !(Core.decodePlan batch.planned.toJsonV4).isOk do
    throwError "Attachment contract version is not enforced"
  let withProse := { batch.document with blocks := #[batch.document.blocks[0]!,
    .paragraph "Do not move this note", batch.document.blocks[1]!] }
  let withProse ← ofExcept <| compileDocument withProse
  unless withProse.planned.blocks.size == 3 do throwError "Attachment crossed prose"
  let repeated ← compileDeclarations #[
    {name := source.declarationName, occurrenceId := "before"},
    {name := ``Solution, occurrenceId := "owner"},
    {name := source.declarationName, occurrenceId := "after"}] (context := some context)
  unless repeated.declarations.size == 3 && repeated.planned.coverage.accountingComplete do
    throwError "Reordered/repeated selections lost coverage"
  for id in ["before", "after"] do
    let some value := repeated.declaration? id | throwError "Repeated occurrence missing"
    let .formula repeatedFormula := value.displayBody | throwError "Repeated map missing"
    unless repeatedFormula.tex == formula.tex do throwError "Selection changed relationship notation"
  let guardedResult ← compileDeclaration {name := ``guarded, occurrenceId := "guarded"}
  unless guardedResult.declaration.context.any (·.isProp) do
    throwError "Conditional instance lost its hypothesis"
  let guardedObject ← compileDeclarations #[
    {name := ``Guarded, occurrenceId := "guarded-owner"},
    {name := ``guarded, occurrenceId := "guarded-map"}]
  let #[.attachedDeclarations _ guardedAttachments] := guardedObject.planned.blocks
    | throwError "Guarded instance was not attached"
  unless guardedAttachments[0]!.declaration.context.any (·.isProp) do
    throwError "Attaching a coercion hid its additional hypothesis"
  let some computedSource := sources.find? (·.declarationName == ``computed)
    | throwError "Named instance source was not captured"
  let literal ← compileSourceEntry computedSource "computed"
  unless literal.declaration.original.kind == .literal &&
      literal.declaration.original.id == (``computed).toString &&
      literal.declaration.original.title == (``computed).toString &&
      literal.declaration.original.source.any (·.text == computedSource.source) do
    throwError "Unsupported instance did not retain source presentation"
  IO.FS.createDirAll "output/projection-coercion"
  IO.FS.writeFile "output/projection-coercion/single.json" single.toJson.pretty
  IO.FS.writeFile "output/projection-coercion/attached.json" batch.toJson.pretty
  IO.FS.writeFile "output/projection-coercion/literal.json" literal.toJson.pretty

end ProjectionCoercionTest
