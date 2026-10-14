import AnalysisDefs.Analysis.Differential

/-! Time-first coordinates for the existing space-time differential operators.
This is the ordinary product `ℝ × Space d`, with its product norm. The explicit
swap selects the library's space-first carrier without identifying the two orders. -/

noncomputable section
namespace AnalysisDefs.TimeFirst
variable {d : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

abbrev SpaceTime (d : ℕ) := ℝ × Space d

/-- Read a time-first field in the library's space-first coordinates. -/
def spaceFirst (u : SpaceTime d → F) : AnalysisDefs.SpaceTime d → F :=
  fun z => u (z.t, z.x)

/-- The time derivative with spatial coordinate held fixed. -/
def timeDerivative (u : SpaceTime d → F) (t : ℝ) (x : Space d) : F :=
  Analysis.timeDerivative (spaceFirst u) ⟨x, t⟩

/-- The spatial Fréchet derivative with time held fixed. -/
def spatialDerivative (u : SpaceTime d → F) (t : ℝ) (x : Space d) : Space d →L[ℝ] F :=
  Analysis.spatialDerivative (spaceFirst u) ⟨x, t⟩

scoped notation "∂ₜ" => timeDerivative
scoped notation "Dₓ" => spatialDerivative

end AnalysisDefs.TimeFirst
