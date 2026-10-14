import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.Basic

/-! Partial derivatives on a rectangle and a common holomorphic extension of
real scalar families. Within-set derivatives retain the endpoint convention. -/

noncomputable section
namespace AnalysisDefs.Analysis
open Set

/-- `∂₁ⁱ∂₂ʲ f`, differentiating within the two specified coordinate sets.
The second-coordinate derivatives are taken first. -/
def mixedDerivativeWithin {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (i j : ℕ) (S T : Set ℝ) (f : ℝ × ℝ → V) (x y : ℝ) : V :=
  iteratedDerivWithin i
    (fun s => iteratedDerivWithin j (fun t => f (s, t)) T y) S x

/-- All members of a real scalar family extend holomorphically to one common
open complex neighborhood of `K`. The extension may depend on the family index;
the neighborhood does not. No uniform bound on the extensions is asserted. -/
def HasCommonHolomorphicExtension {ι : Type*} (f : ι → ℝ → ℝ) (K : Set ℝ) : Prop :=
  ∃ Ω : Set ℂ, IsOpen Ω ∧ (∀ x ∈ K, (x : ℂ) ∈ Ω) ∧
    ∀ i, ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g Ω ∧
      ∀ x ∈ K, g (x : ℂ) = (f i x : ℂ)

end AnalysisDefs.Analysis
