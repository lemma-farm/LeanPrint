import Mathlib.Analysis.FunctionalSpaces.BesselPotentialSpace
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

/-! Definitions-only clients of existing mathematical constructions.

These examples use actual quotient spaces, certified smooth derivatives and
bounded maps. They assert no analytic equivalences or existence results and add
no production wrapper for closure, preimage, time classes or operator lifting. -/
noncomputable section
set_option autoImplicit false

namespace AnalysisDefsTests.Constructions

open MeasureTheory
open scoped SchwartzMap ENNReal

/-- Compact smooth tests inside Ω, represented as Schwartz functions on the line.
The Schwartz object itself carries smoothness and decay. -/
def compactSmoothCore (Ω : Set ℝ) : Set 𝓢(ℝ, ℂ) :=
  {φ | HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

/-- A smooth function and its actual derivative, both in ambient L².
The product has its existing product norm, not an invented Sobolev norm. -/
def smoothDerivativePair (φ : 𝓢(ℝ, ℂ)) :
    Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ) :=
  (φ.toLp 2, (SchwartzMap.derivCLM ℂ ℂ φ).toLp 2)

/-- Closure of the compact smooth derivative graph in L² × L².
This is a closed set of pairs, not a claimed trace kernel or operator graph. -/
def zeroBoundaryGraphClosure (Ω : Set ℝ) :
    Set (Lp ℂ 2 (volume : Measure ℝ) × Lp ℂ 2 (volume : Measure ℝ)) :=
  closure (smoothDerivativePair '' compactSmoothCore Ω)

/-- Membership retains both the function and differential coordinates. -/
def compactCoreApproximationClass (Ω : Set ℝ)
    (u Du : Lp ℂ 2 (volume : Measure ℝ)) : Prop :=
  (u, Du) ∈ zeroBoundaryGraphClosure Ω

/-- Mathlib's complete whole-line inhomogeneous Bessel potential space.
Its Fourier weight is (1 + |ξ|²)^(s/2). -/
abbrev SobolevState (s : ℝ) := BesselPotentialSpace ℝ ℂ s 2

/-- A displacement–velocity carrier with inhomogeneous spatial orders.
This declares a state space, not a wave propagator or conserved energy. -/
abbrev WaveState (s : ℝ) := SobolevState (s + 1) × SobolevState s

/-- Continuous wave-state paths on the supplied interval subtype. -/
abbrev WavePaths (s : ℝ) (J : Set ℝ) := C(J, WaveState s)

/-- Time-a.e. wave-state classes with the given restricted measure.
The exponent certificate puts this in the normed Lq regime. -/
abbrev WaveTimeLp (s : ℝ) (J : Set ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)] :=
  Lp (WaveState s) q (volume.restrict J)

/-- The actual bounded displacement projection on the paired state. -/
def displacementProjection (s : ℝ) : WaveState s →L[ℂ] SobolevState (s + 1) :=
  ContinuousLinearMap.fst ℂ (SobolevState (s + 1)) (SobolevState s)

/-- Lifting that same projection to time-a.e. classes uses Mathlib directly. -/
def displacementTimeProjection (s : ℝ) (J : Set ℝ) (q : ℝ≥0∞)
    [Fact (1 ≤ q)] :
    WaveTimeLp s J q →L[ℂ] Lp (SobolevState (s + 1)) q (volume.restrict J) :=
  (displacementProjection s).compLpL q (volume.restrict J)

/-- Continuous-path lifting preserves the interval-specific path carrier. -/
def displacementPath (s : ℝ) (J : Set ℝ) (z : WavePaths s J) :
    C(J, SobolevState (s + 1)) :=
  (⟨displacementProjection s, (displacementProjection s).continuous⟩ :
    C(WaveState s, SobolevState (s + 1))).comp z

/-- Prescribed displacement is simply an affine operator preimage. -/
def prescribedDisplacement (s : ℝ) (g : SobolevState (s + 1)) :
    Set (WaveState s) :=
  displacementProjection s ⁻¹' {g}

/-- A bounded observation and its independently chosen admissible output class.
No new observation predicate or hidden representative is selected. -/
def admissibleObservation (s : ℝ) (B : WaveState s →L[ℂ] ℂ) (C : Set ℂ) :
    Set (WaveState s) :=
  B ⁻¹' C

/-- Both constraints act on one common certified paired state. -/
def constrainedStates (s : ℝ) (g : SobolevState (s + 1))
    (B : WaveState s →L[ℂ] ℂ) (C : Set ℂ) : Set (WaveState s) :=
  prescribedDisplacement s g ∩ admissibleObservation s B C

#check SchwartzMap.derivCLM_apply
#check BesselPotentialSpace.toLpₗᵢ
#check ContinuousLinearMap.coeFn_compLpL

end AnalysisDefsTests.Constructions
