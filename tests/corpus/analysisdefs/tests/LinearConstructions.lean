import LeanPrint.LinearConstructions
import LeanPrint.Export

open Lean Meta Elab Command Term MeasureTheory

elab "#linear_render " t:term " contains " needle:str : command => do
  let text ← runTermElabM fun _ => do
    let e ← elabTerm t none
    synthesizeSyntheticMVarsNoPostponing
    LeanTeX.run_latexPP (← instantiateMVars e) {}
  unless (text.splitOn needle.getString).length > 1 do
    throwError "Expected {needle.getString} in {text}"

#linear_render (![1, 2, 3] : Fin 3 → ℝ) contains "1,2,3"
#linear_render (Matrix.vecEmpty : Fin 0 → ℝ) contains "()"
#linear_render Complex.I contains r"\mathrm i"
#linear_render (RingHom.id ℂ) contains r"\mathbb C"
#linear_render (ContinuousLinearMap.id ℝ (ℝ × ℝ)) contains r"\mathbb R \times \mathbb R"
#linear_render (ContinuousLinearMap.fst ℝ ℝ ℝ) contains r"\pi_1"
#linear_render (ContinuousLinearMap.snd ℝ ℝ ℝ) contains r"\pi_2"
#linear_render (FormalMultilinearSeries ℂ ℂ ℂ) contains r"\mathcal L^n_{\mathbb C}"
#linear_render (WithLp 2 (Fin 3 → ℝ)) contains r"\ell^{2}([3];\mathbb R)"

section
variable (A B : ℝ →L[ℝ] ℝ) (e : ℝ ≃L[ℝ] ℝ)
variable (g : ℝ → ℝ) (s : Set ℝ) (μ : Measure ℝ)
#linear_render (A.prod B) contains "pair"
#linear_render (A.prodMap B) contains r"A\times B"
#linear_render e.symm contains "e^{-1}"
#linear_render A.IsInvertible contains "is continuously invertible"
#linear_render A.inverse contains r"\operatorname{inv}_{\mathrm{or}\,0}(A)"
#linear_render ((0 : ℝ →L[ℝ] ℝ).inverse) contains r"\operatorname{inv}_{\mathrm{or}\,0}(0_"
#linear_render (IsFiniteMeasure μ) contains r"\mu(\mathbb R) < \infty"
#linear_render (IntegrableOn g s μ) contains r"is integrable on }s\text{ with respect to }\mu"
#linear_render (IntegrableOn g s) contains "is integrable on }s"
#linear_render (IntegrableOn g s volume) contains "is integrable on }s"
end

section
variable (f : ContinuousMultilinearMap ℝ (fun _ : Fin 0 => ℝ) ℝ)
variable (g : ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ) ℝ)
#linear_render f.curry0 contains "f(())"
#linear_render g.curryLeft contains r"\operatorname{curry}_1(g)"
end
