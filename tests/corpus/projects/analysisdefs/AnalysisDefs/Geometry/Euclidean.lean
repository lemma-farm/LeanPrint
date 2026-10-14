import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.Topology.MetricSpace.Basic

/-! Euclidean space and a distinct space-time carrier. The background space-time
metric is the ordinary product metric; the parabolic metric is separate.
Only coordinate identifications and existing Mathlib constructions are used. -/
noncomputable section
set_option autoImplicit false
namespace AnalysisDefs
open MeasureTheory

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- Finite Cartesian coordinates. A singleton is a scalar; larger tuples use
Lean's right-associated products. The zero-dimensional tuple is a unit value. -/
@[reducible] def CoordinateTuple (α : Type*) : ℕ → Type _
  | 0 => PUnit
  | 1 => α
  | n + 2 => α × CoordinateTuple α (n + 1)

/-- Standard coordinates assembled from Mathlib's head/tail and singleton
equivalences, in their original zero-based index order. -/
def coordinateTupleEquiv (α : Type*) : (n : ℕ) → (Fin n → α) ≃ CoordinateTuple α n
  | 0 => Equiv.equivPUnit _
  | 1 => Equiv.funUnique (Fin 1) α
  | n + 2 => (Fin.consEquiv (fun _ : Fin (n + 2) => α)).symm.trans
      ((Equiv.refl α).prodCongr (coordinateTupleEquiv α (n + 1)))

/-- Reversible Cartesian coordinates in any dimension. This is an equivalence
of carriers, not an identification of Euclidean and product norms. -/
def Space.coordinates (n : ℕ) : Space n ≃ CoordinateTuple ℝ n :=
  (WithLp.equiv 2 (Fin n → ℝ)).trans (coordinateTupleEquiv ℝ n)

@[simp] theorem Space.coordinates_two (p : Space 2) :
    coordinates 2 p = (p 0, p 1) := rfl

@[simp] theorem Space.coordinates_three (p : Space 3) :
    coordinates 3 p = (p 0, p 1, p 2) := rfl

/-- Positive coordinate vector, using the actual coordinate index of the space.
No new basis or dimension-specific vector is introduced. -/
scoped notation "e[" i "]" => EuclideanSpace.single i (1 : ℝ)

/- Standard fixed-dimensional notation, available with `open AnalysisDefs` or
`open scoped AnalysisDefs`. These are the same Euclidean carriers as `Space d`. -/
scoped notation "ℝ²" => Space 2
scoped notation "ℝ³" => Space 3
scoped notation "ℝ⁴" => Space 4
scoped notation "ℝ⁵" => Space 5
scoped notation "ℝ⁶" => Space 6
scoped notation "ℝ⁷" => Space 7
scoped notation "ℝ⁸" => Space 8
scoped notation "ℝ⁹" => Space 9

/-- Ordinary space × time, named separately so spatial/time APIs can select it.
All analytic and measure structures are the existing product structures. -/
def SpaceTime (d : ℕ) := Space d × ℝ

namespace SpaceTime
variable {d : ℕ}

abbrev x (z : SpaceTime d) : Space d := z.1
abbrev t (z : SpaceTime d) : ℝ := z.2

instance : NormedAddCommGroup (SpaceTime d) :=
  inferInstanceAs (NormedAddCommGroup (Space d × ℝ))
instance : NormedSpace ℝ (SpaceTime d) :=
  inferInstanceAs (NormedSpace ℝ (Space d × ℝ))
instance : CompleteSpace (SpaceTime d) :=
  inferInstanceAs (CompleteSpace (Space d × ℝ))
instance : FiniteDimensional ℝ (SpaceTime d) :=
  inferInstanceAs (FiniteDimensional ℝ (Space d × ℝ))
instance : MeasurableSpace (SpaceTime d) :=
  inferInstanceAs (MeasurableSpace (Space d × ℝ))
instance : BorelSpace (SpaceTime d) :=
  inferInstanceAs (BorelSpace (Space d × ℝ))
instance : MeasureSpace (SpaceTime d) :=
  inferInstanceAs (MeasureSpace (Space d × ℝ))

/-- These coordinate identifications are definitionally the identity. -/
abbrev toProd (z : SpaceTime d) : Space d × ℝ := z
abbrev ofProd (z : Space d × ℝ) : SpaceTime d := z
abbrev equivProd : SpaceTime d ≃ Space d × ℝ := Equiv.refl _
abbrev homeomorphProd : SpaceTime d ≃ₜ Space d × ℝ := Homeomorph.refl _

def origin (d : ℕ) : SpaceTime d := ⟨0, 0⟩

/-- Product region, with no implicit endpoint convention on the time set. -/
def cylinder (Ω : Set (Space d)) (I : Set ℝ) : Set (SpaceTime d) :=
  {z | z.x ∈ Ω ∧ z.t ∈ I}

def spaceSlice {F : Type*} (u : SpaceTime d → F) (t : ℝ) : Space d → F :=
  fun x => u ⟨x, t⟩
def timeSlice {F : Type*} (u : SpaceTime d → F) (x : Space d) : ℝ → F :=
  fun t => u ⟨x, t⟩
end SpaceTime
end AnalysisDefs
