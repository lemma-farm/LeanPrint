import LeanPrint.Mathematics
import LeanPrint.Export

open Lean Meta Elab Command Term

namespace RecordTests
namespace First
structure Data (n : ℕ) where
  value : Fin n → ℝ
end First
namespace Second
structure Data (n : ℕ) where
  value : Fin n → ℝ
end Second

structure ImplicitData {α : Type} where
  value : α

structure OrderedData (α : Type) [LE α] where
  value : α

@[tex_name "\\mathcal P"] structure NamedData where
  value : ℝ

def OrdinaryDefinition := ℝ

structure ExposedData (n : ℕ) where
  value : Fin n
#render ExposedData

elab "#record_render " t:term " contains " needle:str : command => do
  let text ← runTermElabM fun _ => do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless (text.splitOn needle.getString).length > 1 do
    throwError "Expected {needle.getString} in {text}"

elab "#record_render " t:term " omits " needle:str : command => do
  let text ← runTermElabM fun _ => do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) {}
  if (text.splitOn needle.getString).length > 1 then
    throwError "Unexpected {needle.getString} in {text}"

#record_render (First.Data 2) contains "RecordTests.First.Data"
#record_render (Second.Data 2) contains "RecordTests.Second.Data"
#record_render (First.Data 2) contains "2"
#record_render (ExposedData 2) omits "RecordTests.ExposedData"
#record_render (ImplicitData (α := ℝ)) contains r"\mathbb R"
#record_render NamedData contains r"\mathcal P"
#record_render OrdinaryDefinition contains "PrintUnsupported"
#record_render (ℝ →L[ℝ] ℝ) contains r"\mathcal L"
#record_render (OrderedData ℝ) omits "PrintUnsupported"
#record_render (BoundedContinuousFunction (ℕ × ℝ) ℝ) omits "PrintUnsupported"

@[tex_name "\\preceq"] abbrev alternateOrder : LE ℝ := ⟨fun x y => y ≤ x⟩
#record_render (@OrderedData ℝ alternateOrder) contains r"\preceq"

section
variable (α : Type) (order : LE α) (p q : First.Data 2) (i : Fin 2)
#record_render (@OrderedData α order) contains r"\alpha"
#record_render (p.value i) contains "p"
#record_render (q.value i) contains "q"
#record_render (p.value i) contains "i"
end

structure CertifiedData (n : ℕ) (_h : 0 < n) where
  value : ℕ
  positive : 0 < value

#record_render (CertifiedData 2 (by decide)) omits "PrintUnsupported"
#record_render (@CertifiedData.mk 2 (by decide) 3 (by decide)) omits "PrintUnsupported"
#record_render (@CertifiedData.mk 2 (by decide) 3 (by decide)) contains "{value}:=3"
#record_render (@CertifiedData.mk 2 (by decide) 3 (by decide)) contains "CertifiedData"

@[tex_name "F"] def proofArgument (x : ℕ) (_h : 0 < x) : ℕ := x
#record_render (proofArgument 2 (by decide)) omits "PrintUnsupported"
#record_render (proofArgument 2 (by decide)) contains "F(2)"

-- Projection templates need a receiver; a record schema introduces field
-- binders instead. Its data fields and dependent properties must agree.
structure CoordinateJet (K : Type) where
  value : K
  radial : K
  equal : value = radial
attribute [tex_notation r"{@self@}_{0}"] CoordinateJet.value
attribute [tex_notation r"{@self@}_{X}"] CoordinateJet.radial

structure ExtendedJet (K : Type) extends CoordinateJet K where
  repeated : value = radial

elab "#check_schema_templates " n:ident : command => do
  let j ← liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo n
    ((LeanPrint.declaration name).run {}).run' {}
  let rec inspect (fuel : Nat) (j : Json) : CommandElabM Unit := do
    match fuel with
    | 0 => throwError "Unexpectedly deep schema"
    | fuel + 1 =>
      match j with
      | .str text =>
        if LeanTeX.hasUnresolvedTemplateSlot text then
          throwError "Leaked projection template: {text}"
      | .arr values => values.forM (inspect fuel)
      | .obj values => values.toList.forM (fun (_, value) => inspect fuel value)
      | _ => pure ()
  inspect 100 j
  let text := j.compress
  unless (text.splitOn "value").length > 1 && (text.splitOn "radial").length > 1 do
    throwError "Missing natural field labels: {j}"

#check_schema_templates CoordinateJet
#check_schema_templates ExtendedJet
#record_render (fun a : CoordinateJet ℝ => a.value) contains "{a}_{0}"
#record_render (fun a : CoordinateJet ℝ => a.radial) contains "{a}_{X}"

-- Schema components have their own explicitly authored binder names. The
-- names propagate through dependent constraints; projection notation remains
-- receiver-dependent and local overrides are captured at #render time.
section
attribute [local tex_field_name "a_{0}"] CoordinateJet.value
attribute [local tex_field_name "a_{X}"] CoordinateJet.radial
#render CoordinateJet as "Named jet components"
run_elab do
  let j ← ((LeanPrint.declaration ``CoordinateJet).run {}).run' {}
  let fields := (j.getObjValAs? (Array Json) "fields").toOption.getD #[]
  unless (fields[0]!.getObjValAs? String "nameTex").toOption == some "a_{0}" do
    throwError "Schema component did not acquire its explicit name: {j}"
  unless (fields[1]!.getObjValAs? String "nameTex").toOption == some "a_{X}" do
    throwError "Second schema component did not acquire its explicit name: {j}"
  let constraint := (fields[2]!.getObjVal? "type").toOption.getD Json.null
  let tex := (constraint.getObjValAs? String "tex").toOption.getD ""
  unless (tex.splitOn "a_{0}").length > 1 && (tex.splitOn "a_{X}").length > 1 do
    throwError "Dependent constraint did not use the same bound names: {constraint}"
  let inherited ← ((LeanPrint.declaration ``ExtendedJet).run {}).run' {}
  let inheritedFields := (inherited.getObjValAs? (Array Json) "fields").toOption.getD #[]
  let repeatedType := (inheritedFields.back!.getObjVal? "type").toOption.getD Json.null
  let repeatedTex := (repeatedType.getObjValAs? String "tex").toOption.getD ""
  unless (repeatedTex.splitOn "a_{0}").length > 1 &&
      (repeatedTex.splitOn "a_{X}").length > 1 do
    throwError "Dependent inherited components lost their schema names: {repeatedType}"
#record_render (fun a : CoordinateJet ℝ => a.value) contains "{a}_{0}"
end
run_elab do
  unless (LeanPrint.schemaFieldNames.getState (← getEnv)).find? ``CoordinateJet.value == none do
    throwError "A local schema name escaped its scope"
  let selected := (LeanPrint.localEntries.getState (← getEnv)).back!
  unless selected.fieldNames.find? ``CoordinateJet.value == some "a_{0}" do
    throwError "Selected record lost the local schema names after scope exit"

/-- error: A schema field name must be nonempty and cannot contain template slots -/
#guard_msgs in
attribute [local tex_field_name "@self@"] CoordinateJet.value

/-- error: tex_field_name applies only to structure projections -/
#guard_msgs in
attribute [local tex_field_name "a"] OrdinaryDefinition

-- An invalid final symbol must fail before any PDF or live consumer receives it.
@[tex_name "@0@"] def InvalidTemplateSymbol : ℝ := 0
run_elab do
  let rejected ← try
      let _ ← LeanTeX.run_latexPP (mkConst ``InvalidTemplateSymbol) {}
      pure false
    catch _ => pure true
  unless rejected do throwError "Unresolved final template was accepted"



structure DecoratedProjection where
  coefficient : ℝ
attribute [tex_name r"c_\infty"] DecoratedProjection.coefficient
#record_render (fun d : DecoratedProjection => d.coefficient) contains r"{c_\infty}_{d}"

end RecordTests
