import Mathlib.Analysis.Distribution.TestFunction

/-! Sets of smooth compactly supported functions on arbitrary set domains.
For open domains, Mathlib also provides the bundled `TestFunction` API. -/
namespace AnalysisDefs.Analysis

/-- Smooth compactly supported functions with topological support contained in `Ω`.
The domain need not be open. Ordinary normed-space instances cover both spatial
and space-time domains, with scalar or vector-valued targets. -/
def TestFunctions
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set E) (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] : Set (E → F) :=
  {φ | ContDiff ℝ (⊤ : ℕ∞) φ ∧ HasCompactSupport φ ∧ tsupport φ ⊆ Ω}

end AnalysisDefs.Analysis
