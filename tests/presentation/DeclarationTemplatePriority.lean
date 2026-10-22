import LeanPrint.Mathematics
import LeanPrint.Export
import LeanPrint.Bridge.Legacy
import LeanPrint.Core.Decode

open Lean Meta Elab Command Term

elab "#template_display " t:term " contains " expected:str : command =>
  liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    let actual ← LeanTeX.run_latexPP (← instantiateMVars e) {}
    unless actual.contains expected.getString do
      throwError "Expected {expected.getString} in {actual}"

namespace DeclarationTemplatePriority

section
attribute [local tex_notation r"\ell^2(@n@;@𝕜@)"] EuclideanSpace
attribute [local tex_notation r"[@n@]"] Fin

@[tex_notation r"\mathbb R^{@d@}"]
def Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

#template_display (EuclideanSpace ℝ (Fin 3)) contains r"\ell^2([3];\mathbb R)"
#template_display (Fin 7) contains "[7]"

-- The alias and its target have distinct identities and authored notations.
-- The complete exported definition must retain both sides of that equation.
run_cmd liftTermElabM do
  let info ← getConstInfoDefn ``Space
  let (definition, _) ← ((withOptions (·.setBool `LeanTeX.navigation true) <|
    LeanPrint.definitionBody (mkConst ``Space) info.value).run {}).run {}
  let .ok lhs := definition.getObjValAs? String "lhs" | throwError "Missing alias lhs"
  let .ok body := definition.getObjVal? "body" | throwError "Missing alias body"
  let .ok rhs := body.getObjValAs? String "tex" | throwError "Missing alias RHS"
  unless lhs == "\\mathbb R^{d}" && rhs == "\\ell^2([d];\\mathbb R)" do
    throwError "Authored type alias lost its informative definition: {lhs} := {rhs}"

run_cmd do
  let env ← getEnv
  let selected := LeanPrint.captureEntry env ``Space "Space" ""
  elabCommand (← `(command|
    attribute [local tex_notation "LATE(@n@;@𝕜@)"] EuclideanSpace))
  let document ← liftTermElabM <|
    LeanPrint.prettySelectedDocument "Captured template" #[selected] #[``Space]
  let .ok declarations := document.getObjValAs? (Array Json) "declarations"
    | throwError "Missing captured alias"
  let .ok definition := declarations[0]!.getObjVal? "definition"
    | throwError "Missing captured definition"
  let .ok body := definition.getObjVal? "body" | throwError "Missing captured body"
  let .ok rhs := body.getObjValAs? String "tex" | throwError "Missing captured RHS"
  unless rhs.contains "\\ell^2" && !rhs.contains "LATE" do
    throwError "A later template leaked into a selected printer snapshot: {rhs}"

-- A more-specific native notation keeps precedence even when the declaration
-- template is authored afterwards; unmatched expressions still use the template.
@[renders_as r"\mathbf{Native}"]
local notation "nativeFinite" => Fin 7
attribute [local tex_notation r"\operatorname{Finite}(@n@)"] Fin
#template_display nativeFinite contains r"\mathbf{Native}"
#template_display (Fin 8) contains r"\operatorname{Finite}(8)"
#template_display (nativeFinite : Type) contains r"{\mathbf{Native}}_{(\text{Sets})}"
end

#template_display (Fin 7) contains r"\{0,\ldots,6\}"
#template_display (EuclideanSpace ℝ (Fin 3))
  contains r"\mathbb R^{3}"
#template_display (EuclideanSpace ℝ (Fin 0))
  contains r"\mathbb R^{0}"
#template_display (EuclideanSpace ℂ (Fin 2))
  contains r"\mathbb C^{2}"
#template_display (fun ι : Type => EuclideanSpace ℝ ι)
  contains r"\operatorname{Eucl}(\mathbb R;\iota)"
#template_display (EuclideanSpace ℝ ℕ)
  contains r"\operatorname{Eucl}(\mathbb R;\mathbb{N})"
#template_display ((EuclideanSpace ℝ (Fin 2)) → EuclideanSpace ℂ (Fin 3))
  contains r"\mathbb R^{2} \to \mathbb C^{3}"

@[tex_notation r"E_{@ι@}"]
def IndexedSpace (ι : Type) := EuclideanSpace ℝ ι

run_cmd liftTermElabM do
  let info ← getConstInfoDefn ``IndexedSpace
  let (definition, _) ← ((LeanPrint.definitionBody (mkConst ``IndexedSpace) info.value).run {}).run {}
  let .ok lhs := definition.getObjValAs? String "lhs" | throwError "Missing indexed alias lhs"
  let .ok body := definition.getObjVal? "body" | throwError "Missing indexed alias body"
  let .ok rhs := body.getObjValAs? String "tex" | throwError "Missing indexed alias RHS"
  unless lhs == "E_{\\iota}" &&
      rhs == "\\text{Euclidean space over }\\mathbb R\\text{ indexed by }\\iota" do
    throwError "The indexed alias leaked its implementation: {lhs} := {rhs}"

run_cmd liftTermElabM do
  let info ← getConstInfoDefn ``Space
  let (definition, _) ← ((LeanPrint.definitionBody (mkConst ``Space) info.value).run {}).run {}
  let .ok lhs := definition.getObjValAs? String "lhs" | throwError "Missing default alias lhs"
  let .ok body := definition.getObjVal? "body" | throwError "Missing default alias body"
  let .ok rhs := body.getObjValAs? String "tex" | throwError "Missing default alias RHS"
  unless lhs == "\\mathbb R^{d}" &&
      rhs == "d\\text{-dimensional Euclidean space over }\\mathbb R" do
    throwError "The default alias definition lost its explanatory type: {lhs} := {rhs}"
  let .ok parameters := definition.getObjValAs? (Array Json) "parameters"
    | throwError "Missing definition telescope"
  let .ok binder := parameters[0]!.getObjValAs? String "id" | throwError "Missing dimension identity"
  unless (body.getObjValAs? (Array String) "references").toOption == some #[binder] do
    throwError "The root description lost the actual dimension reference"
  unless (body.getObjValAs? String "kind").toOption == some "app" do
    throwError "A root description replaced the original application evidence"

-- Selected descriptions preserve expression evidence, binder ownership and the
-- canonical plan contract. A nested Euclidean type receives no root description.
def SpaceMap (d : ℕ) := EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)

run_cmd liftTermElabM do
  let info ← getConstInfoDefn ``SpaceMap
  let (definition, _) ← ((LeanPrint.definitionBody (mkConst ``SpaceMap) info.value).run {}).run {}
  let .ok body := definition.getObjVal? "body" | throwError "Missing map body"
  let .ok rhs := body.getObjValAs? String "tex" | throwError "Missing map RHS"
  unless rhs == "\\mathbb R^{d} \\to \\mathbb R^{d}" do
    throwError "Defining-root description leaked into a nested type: {rhs}"
  let env ← getEnv
  let selected := LeanPrint.captureEntry env ``Space "Space" ""
  let raw ← LeanPrint.prettySelectedDocument "Default space" #[selected] #[``Space]
  let .ok document := LeanPrint.Bridge.Legacy.anyDocument raw
    | throwError "Description failed typed migration"
  let .ok _ := LeanPrint.Core.validate document | throwError "Description lost binder references"
  let planned := LeanPrint.Core.plan document
  let .ok _ := LeanPrint.Core.decodePlan planned.toJson | throwError "Description failed canonical decoding"

private def lateDefinitionDescription : LeanPrint.DefinitionPresentationCallback := fun _ =>
  return some (LeanPrint.atom "LATE_DESCRIPTION")

section
run_cmd do
  let env ← getEnv
  let selected := LeanPrint.captureEntry env ``Space "Space" ""
  elabCommand (← `(command| attribute [local print_definition_presentation] lateDefinitionDescription))
  unless (LeanPrint.presentationCallbackDeclarations (← getEnv)).contains ``lateDefinitionDescription do
    throwError "The root-description hook is absent from the callback inventory"
  let fresh := LeanPrint.captureEntry (← getEnv) ``Space "Space" ""
  let freshRaw ← liftTermElabM <|
    LeanPrint.prettySelectedDocument "Fresh description" #[fresh] #[``Space]
  let .ok freshDeclarations := freshRaw.getObjValAs? (Array Json) "declarations" | throwError "Missing fresh selection"
  let .ok freshDefinition := freshDeclarations[0]!.getObjVal? "definition" | throwError "Missing fresh definition"
  let .ok freshBody := freshDefinition.getObjVal? "body" | throwError "Missing fresh body"
  unless (freshBody.getObjValAs? String "tex").toOption == some "LATE_DESCRIPTION" do
    throwError "The new root-description registration was not activated"
  let raw ← liftTermElabM <|
    LeanPrint.prettySelectedDocument "Captured description" #[selected] #[``Space]
  let .ok declarations := raw.getObjValAs? (Array Json) "declarations" | throwError "Missing selection"
  let .ok definition := declarations[0]!.getObjVal? "definition" | throwError "Missing definition"
  let .ok body := definition.getObjVal? "body" | throwError "Missing body"
  unless (body.getObjValAs? String "tex").toOption ==
      some "d\\text{-dimensional Euclidean space over }\\mathbb R" do
    throwError "A later root-description registration leaked into a captured selection"
end

@[tex_notation r"\operatorname{Wrapped}(@x@)", tex_expand]
def Wrapped (x : ℕ) := x + 1
#template_display (Wrapped 3) contains "3 + 1"

section
attribute [local tex_name "CustomReal"] Real
attribute [local tex_notation "CustomNNReal"] NNReal
attribute [local tex_name "CustomENNReal"] ENNReal
attribute [local tex_notation "CustomPi"] Real.pi
#template_display ℝ contains "CustomReal"
#template_display NNReal contains "CustomNNReal"
#template_display ENNReal contains "CustomENNReal"
#template_display Real.pi contains "CustomPi"
end

#template_display ℝ contains r"\mathbb R"
#template_display NNReal contains r"\mathbb R_{\geq0}"
#template_display ENNReal contains r"[0,\infty]"
#template_display Real.pi contains r"\pi"

end DeclarationTemplatePriority
