import LeanPrint.Mathematics
import LeanPrint.Export

open Lean Meta Elab Command Term

elab "#typed_render " t:term " contains " needle:str : command => do
  let rendered ← liftTermElabM do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless (rendered.splitOn needle.getString).length > 1 do
    throwError "Expected {needle.getString} in {rendered}"

-- Real casts are visually implicit; the export provenance below retains explicit annotations.
#typed_render (0 : ℝ) contains "0"
#typed_render (0 : ℕ) contains r"0_{(\mathbb{N})}"
#typed_render (fun (x : ℝ) => x > (0 : ℝ)) contains "0"
#typed_render (fun (n : ℕ) => (↑n : ℝ)) contains r"\mapsto n"

abbrev TestScalar := ℝ
#typed_render (0 : TestScalar) contains "0"
#typed_render (fun (x : ℝ) => (x + 1 : ℝ)) contains r"\mapsto x + 1"

-- Presentation metadata is transparent to the kernel.
example : (0 : ℝ) = 0 := rfl
example (n : ℕ) : (↑n : ℝ) = n := rfl

/-- An explicit real bound. -/
def explicitRealBound : Prop := ∀ ε > (0 : ℝ), ε = ε
/-- An inferred real bound. -/
def inferredRealBound : Prop := ∀ ε : ℝ, ε > 0 → ε = ε
elab "#check_typed_export " n:ident " marked " marked:ident : command => do
  let j ← liftTermElabM do
    let name ← realizeGlobalConstNoOverloadWithInfo n
    let (j, _) ← ((LeanPrint.declaration name).run {}).run {}
    pure j
  let found := (j.compress.splitOn "typedTex").length > 1
  unless found == (marked.getId == `yes) do
    throwError "Incorrect explicit type metadata: {j}"

#check_typed_export explicitRealBound marked yes
#check_typed_export inferredRealBound marked no
