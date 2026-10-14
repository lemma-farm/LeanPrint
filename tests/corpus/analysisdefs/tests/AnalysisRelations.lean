import LeanPrint.AnalysisRelations
import LeanPrint.Export

open Lean Meta Elab Command Term Filter
open scoped Topology

elab "#relation_render " t:term " contains " needle:str : command => do
  let text ← runTermElabM fun _ => do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless (text.splitOn needle.getString).length > 1 do
    throwError "Expected {needle.getString} in {text}"

section
variable (f g : ℝ → ℝ) (s t : Set ℝ) (x v : ℝ)
variable (sets : ℕ → Set ℝ) (family : ℕ → ℝ → ℝ) (p : Filter ℕ)

#relation_render (f '' s) contains "f[s]"
#relation_render (f ⁻¹' s) contains "f^{-1}[s]"
#relation_render (Set.preimage f) contains r"\mapsto"
#relation_render (⋃ i, sets i) contains r"\bigcup"
#relation_render (⋃ i, sets i) contains r"\mathbb{N}"
#relation_render (Set.range f) contains r"\operatorname{range}"
#relation_render s.Nonempty contains r"\ne\varnothing"
#relation_render (Disjoint s t) contains "disjoint"
#relation_render (Monotone f) contains "monotone"
#relation_render (ContinuousAt f x) contains "x"
#relation_render (DifferentiableOn ℝ f s) contains r"over }\mathbb R"
#relation_render (DifferentiableOn ℝ f s) contains "on }s"
#relation_render (HasDerivWithinAt f v s x) contains "within }s"
#relation_render (HasDerivWithinAt f v s x) contains "at }x"
#relation_render (HasDerivWithinAt f v s x) contains "derivative }v"
#relation_render (iteratedFDerivWithin ℝ 2 f s x) contains r"\mathbb R;s"
#relation_render (Convex ℝ s) contains r"over }\mathbb R"
#relation_render (family =ᶠ[p] family) contains "along }p"
#relation_render (TendstoUniformlyOn family f p s) contains "uniformly on }s"
#relation_render (TendstoUniformlyOn family f p s) contains "along }p"
#relation_render (TendstoLocallyUniformly family f p) contains "locally uniformly along }p"
end

section
variable (f g : ℝ → ℝ) (l : Filter ℝ)
#relation_render (Asymptotics.IsBigO l f g) contains "f = O_{l}(g)"
#relation_render (Asymptotics.IsBigO Filter.atTop f g) contains r"O_{+\infty}(g)"
end


section
variable (family : ℤ → EuclideanSpace ℝ (Fin 3) → ℝ)
variable (f : EuclideanSpace ℝ (Fin 3) → ℝ) (p : Filter ℤ)
#relation_render (TendstoUniformly family f p) contains r"uniformly on }\mathbb R^{3}"
#relation_render (TendstoUniformly family f p) contains "along }p"
#relation_render (TendstoUniformly family f p) contains r"\longrightarrow f"
end
section
variable (family : ℝ → ℕ → ℝ) (f : ℕ → ℝ)
#relation_render (TendstoUniformly family f (𝓝[<] (1 : ℝ))) contains r"uniformly on }\mathbb{N}"
#relation_render (TendstoUniformly family f (𝓝[<] (1 : ℝ))) contains r"(-\infty,1)"
end

-- An explicitly different target uniformity is not silently replaced by the
-- ambient real metric when displaying uniform convergence.
run_elab do
  let e ← elabTerm (← `(term| TendstoUniformly (fun n x : ℝ => n + x) (fun x : ℝ => x) Filter.atTop)) none
  synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let args := e.getAppArgs
  let mut checked := false
  for i in [:args.size] do
    let ty ← inferType args[i]!
    if ty.getAppFn.isConstOf ``UniformSpace then
      let custom ← elabTerm (← `(term| (⊥ : UniformSpace ℝ))) (some ty)
      synthesizeSyntheticMVarsNoPostponing
      let custom ← instantiateMVars custom
      let printed ← LeanTeX.run_latexPP (mkAppN e.getAppFn (args.set! i custom)) {}
      unless (printed.splitOn "TendstoUniformly").length > 1 do
        throwError "Suppressed a noncanonical target uniformity: {printed}"
      checked := true
  unless checked do throwError "Uniform convergence regression did not exercise its uniformity"


-- Lambda scopes stop before the convergence arrow and before its qualification.
run_elab do
  let e ← elabTerm (← `(term| TendstoUniformly (fun n x : ℝ => n + x)
    (fun x : ℝ => x) Filter.atTop)) none
  synthesizeSyntheticMVarsNoPostponing
  let printed ← LeanTeX.run_latexPP (← instantiateMVars e) {}
  let sides := printed.splitOn "\\longrightarrow"
  unless sides.length == 2 && sides[0]!.trimAscii.toString.endsWith ")" do
    throwError "The family lambda escaped its convergence operand: {printed}"
  let limit := (sides[1]!.splitOn "\\text")[0]!.trimAscii.toString
  unless limit.endsWith ")" do
    throwError "The limit lambda swallowed the convergence qualification: {printed}"
