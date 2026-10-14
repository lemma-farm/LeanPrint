import LeanPrint.Mathematics
import LeanPrint.Export

namespace RenderingExample

def energy (x : ℝ) : ℝ := x * x

namespace ThisNotation
attribute [scoped tex_name r"\mathcal E"] energy

@[renders_as r"\mathcal Q(#1)" (priority := 1200)]
scoped notation "Q(" x ")" => energy x
end ThisNotation

section
open ThisNotation

/-- The scoped mathematical pattern renders this as Q(x). -/
@[tex] def withNotation (x : ℝ) : ℝ := energy x

section
@[renders_as r"\mathcal L(#1)" (priority := 1300)]
local notation "LocalQ(" x ")" => energy x

/-- A higher-priority local pattern takes precedence. -/
@[tex] def localOverride (x : ℝ) : ℝ := energy x
end

/-- Leaving the inner section restores Q(x). -/
@[tex] def restored (x : ℝ) : ℝ := energy x
end

end RenderingExample
