import AnalysisDefs.Analysis.TestFunctions
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Supplied weak derivatives on open subsets of finite-dimensional real inner-product spaces,
with analytic admissibility explicit. The measure is additive Haar measure; its
normalization can vary without introducing weighted differentiation. There is
no chosen total weak-gradient function. -/
noncomputable section
namespace AnalysisDefs.Analysis
open MeasureTheory
open scoped Gradient InnerProductSpace

variable {E F : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- `Du` is a supplied weak differential of `u` on `Ω`. Both `u` and the entire
operator-valued differential field are locally integrable. The integral identity
uses scalar compact tests and all continuous real-valued dual functionals. -/
structure HasWeakDerivativeOn (Ω : Set E) (u : E → F)
    (Du : E → (E →L[ℝ] F)) (μ : Measure E := volume) [Measure.IsAddHaarMeasure μ] : Prop where
  domainIsOpen : IsOpen Ω
  functionLocallyIntegrable : LocallyIntegrableOn u Ω μ
  derivativeLocallyIntegrable : LocallyIntegrableOn Du Ω μ
  integral_eq : ∀ φ ∈ TestFunctions Ω ℝ,
    ∀ (v : E) (y' : F →L[ℝ] ℝ),
      ∫ x in Ω, φ x * y' (Du x v) ∂μ =
        -∫ x in Ω, ⟪gradient φ x, v⟫_ℝ * y' (u x) ∂μ

/-- A supplied scalar weak directional derivative, with local integrability of
both scalar functions and the usual integration-by-parts sign. -/
structure HasWeakDirectionalDerivativeOn (Ω : Set E) (v : E) (u g : E → ℝ)
    (μ : Measure E := volume) [Measure.IsAddHaarMeasure μ] : Prop where
  domainIsOpen : IsOpen Ω
  functionLocallyIntegrable : LocallyIntegrableOn u Ω μ
  derivativeLocallyIntegrable : LocallyIntegrableOn g Ω μ
  integral_eq : ∀ φ ∈ TestFunctions Ω ℝ,
      ∫ x in Ω, φ x * g x ∂μ =
        -∫ x in Ω, ⟪gradient φ x, v⟫_ℝ * u x ∂μ

/-- A supplied scalar weak gradient. The whole gradient is locally integrable;
its pairing against every constant direction gives the weak derivative identity. -/
structure HasWeakGradientOn (Ω : Set E) (u : E → ℝ) (G : E → E)
    (μ : Measure E := volume) [Measure.IsAddHaarMeasure μ] : Prop where
  domainIsOpen : IsOpen Ω
  functionLocallyIntegrable : LocallyIntegrableOn u Ω μ
  gradientLocallyIntegrable : LocallyIntegrableOn G Ω μ
  integral_eq : ∀ φ ∈ TestFunctions Ω ℝ, ∀ v : E,
      ∫ x in Ω, φ x * ⟪G x, v⟫_ℝ ∂μ =
        -∫ x in Ω, ⟪gradient φ x, v⟫_ℝ * u x ∂μ

/-- `div J = h` weakly on `Ω`. Interior compact tests encode no boundary condition;
local integrability prevents total integral defaults from expressing a false equation. -/
structure HasWeakDivergenceOn (Ω : Set E) (J : E → E) (h : E → ℝ)
    (μ : Measure E := volume) [Measure.IsAddHaarMeasure μ] : Prop where
  domainIsOpen : IsOpen Ω
  fieldLocallyIntegrable : LocallyIntegrableOn J Ω μ
  divergenceLocallyIntegrable : LocallyIntegrableOn h Ω μ
  integral_eq : ∀ φ ∈ TestFunctions Ω ℝ,
      -∫ x in Ω, ⟪J x, gradient φ x⟫_ℝ ∂μ =
        ∫ x in Ω, h x * φ x ∂μ

end AnalysisDefs.Analysis
