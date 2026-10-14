import AnalysisDefs.Geometry.Euclidean
import Mathlib.Topology.MetricSpace.Snowflaking
import Mathlib.MeasureTheory.Measure.Hausdorff

/-! Parabolic geometry is separate from the background product metric used for
space-time coordinates and classical differentiation. -/
noncomputable section
set_option autoImplicit false
namespace AnalysisDefs.Parabolic
open MeasureTheory Set

abbrev Time := Metric.Snowflaking ℝ (1 / 2 : ℝ) one_half_pos (le_of_lt one_half_lt_one)
instance : MeasurableSpace Time := borel Time
instance : BorelSpace Time := ⟨rfl⟩

/-- Parabolic Hausdorff measure, transported onto the ordinary SpaceTime carrier. -/
def hausdorffMeasure (d : ℕ) (s : ℝ) : Measure (SpaceTime d) :=
  Measure.map
    ((((Homeomorph.refl (Space d)).prodCongr
      (Metric.Snowflaking.homeomorph : Time ≃ₜ ℝ)).trans
      SpaceTime.homeomorphProd.symm).toMeasurableEquiv)
    (Measure.hausdorffMeasure s : Measure (Space d × Time))

/-- Backward ball-cylinder with time interval (t-r²,t]. -/
def backwardCylinderIoc {d : ℕ} (r : ℝ) (z₀ : SpaceTime d) :
    Set (SpaceTime d) :=
  SpaceTime.cylinder (Metric.ball z₀.x r) (Ioc (z₀.t - r ^ 2) z₀.t)

/-- Open backward cylinder, with both temporal endpoints excluded. -/
def backwardCylinderIoo {d : ℕ} (r : ℝ) (z₀ : SpaceTime d) :
    Set (SpaceTime d) :=
  SpaceTime.cylinder (Metric.ball z₀.x r) (Ioo (z₀.t - r ^ 2) z₀.t)
end AnalysisDefs.Parabolic
