import Math
import LeanPrint.Export

open AnalysisDefs
noncomputable section
namespace CoordinatePatterns

/-- Cartesian components introduced by a checked equivalence. The argument is
still one point of the Euclidean plane. -/
@[tex "Coordinates in the plane", tex_name "F"]
def planar (p : Space 2) : ℝ :=
  let ⟨x, y⟩ := Space.coordinates 2 p
  x ^ 2 + y ^ 2

/-- The same shared equivalence supplies all three coordinates, in order. -/
@[tex "Three spatial coordinates", tex_name "G"]
def spatial (p : Space 3) : ℝ :=
  let ⟨x, y, z⟩ := Space.coordinates 3 p
  x ^ 2 + y ^ 2 + z ^ 2

/-- Spatial coordinates stay grouped as one point, separate from time.
Both bindings are ordinary, checked Lean destructuring. -/
@[tex "Spatial coordinates together with time", tex_name "H"]
def spacetime (q : SpaceTime 3) : ℝ :=
  let ⟨space, t⟩ := q
  let ⟨x, y, z⟩ := Space.coordinates 3 space
  x ^ 2 + y ^ 2 + z ^ 2 - t

end CoordinatePatterns

#export_document pretty "output/pdf/coordinate-patterns.json" title "Coordinates from checked Lean patterns"
