import Mathlib.Analysis.Distribution.SchwartzSpace.Basic

/-! Schwartz functions as a set of ordinary functions, using Mathlib's bundled
Schwartz space without duplicating its smoothness or decay conditions. -/

namespace AnalysisDefs.Analysis

/-- The Schwartz class in `E → F`: functions equal to the coercion of a
Mathlib `SchwartzMap E F`. The domain and target have exactly the real
normed-space assumptions of `SchwartzMap`.

Membership is pointwise, not modulo almost-everywhere equality. To express
existence of a Schwartz representative, use `AE[μ] (SchwartzFunctions E F)`
from `AnalysisDefs.Analysis.Representative`. -/
def SchwartzFunctions (E F : Type*)
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] : Set (E → F) :=
  Set.range (fun g : SchwartzMap E F => (g : E → F))

end AnalysisDefs.Analysis
