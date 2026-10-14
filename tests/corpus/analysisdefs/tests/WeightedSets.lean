import AnalysisDefsTargets.CoarseDeGiorgi
import LeanPrint.Mathematics
open AnalysisDefs AnalysisDefs.Analysis AnalysisDefsTargets.CoarseDeGiorgi
open MeasureTheory
open scoped InnerProductSpace
noncomputable section

-- Frozen pre-refactor conditions from 4ed40cb; retained only for equivalence checks.
namespace Before
structure HasWeightedSobolevRegularity {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ) (V : Set (Space d))
    (u : Space d → ℝ) (G : Space d → Space d) : Prop where

  functionMeasurable : AEStronglyMeasurable u (volume.restrict V)

  gradientMeasurable : AEStronglyMeasurable G (volume.restrict V)

  approximation : ∃ φ : ℕ → Space d → ℝ, IsWeightedSobolevApproximation a V u G φ

structure IsWeightedSolution {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) (u : Space d → ℝ) (G : Space d → Space d) : Prop where

  regularity : HasWeightedSobolevRegularity a V u G

  fluxIntegrable : ∀ φ ∈ TestFunctions V ℝ,
    Integrable (fun x => ⟪gradient φ x, (a x).toEuclideanLin (G x)⟫_ℝ) (volume.restrict V)

  equation : ∀ φ ∈ TestFunctions V ℝ,
    ∫ x in V, ⟪gradient φ x, (a x).toEuclideanLin (G x)⟫_ℝ ∂volume = 0

structure IsWeightedSubsolution {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) (u : Space d → ℝ) (G : Space d → Space d) : Prop where

  regularity : HasWeightedSobolevRegularity a V u G

  fluxIntegrable : ∀ φ ∈ TestFunctions V ℝ, (∀ x, 0 ≤ φ x) →
    Integrable (fun x => ⟪gradient φ x, (a x).toEuclideanLin (G x)⟫_ℝ) (volume.restrict V)

  inequality : ∀ φ ∈ TestFunctions V ℝ, (∀ x, 0 ≤ φ x) →
    ∫ x in V, ⟪gradient φ x, (a x).toEuclideanLin (G x)⟫_ℝ ∂volume ≤ 0

def IsWeightedSupersolution {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
    (V : Set (Space d)) (u : Space d → ℝ) (G : Space d → Space d) : Prop :=
  IsWeightedSubsolution a V (fun x => -u x) (fun x => -G x)
end Before
variable {d : ℕ} (a : Space d → Matrix (Fin d) (Fin d) ℝ)
  (V : Set (Space d)) (u : Space d → ℝ) (G : Space d → Space d)

theorem regularity_unchanged :
    (u, G) ∈ weightedSobolevSpace a V ↔ Before.HasWeightedSobolevRegularity a V u G := by
  constructor
  · rintro ⟨hu, hG, hφ⟩
    exact ⟨hu, hG, hφ⟩
  · rintro ⟨hu, hG, hφ⟩
    exact ⟨hu, hG, hφ⟩

theorem solutions_unchanged :
    (u, G) ∈ weightedSolutions a V ↔ Before.IsWeightedSolution a V u G := by
  constructor
  · rintro ⟨hreg, h⟩
    exact ⟨(regularity_unchanged a V u G).mp hreg,
      fun φ hφ => (h φ hφ).1, fun φ hφ => (h φ hφ).2⟩
  · rintro ⟨hreg, hi, he⟩
    exact ⟨(regularity_unchanged a V u G).mpr hreg, fun φ hφ => ⟨hi φ hφ, he φ hφ⟩⟩

theorem subsolutions_unchanged :
    (u, G) ∈ weightedSubsolutions a V ↔ Before.IsWeightedSubsolution a V u G := by
  constructor
  · rintro ⟨hreg, h⟩
    exact ⟨(regularity_unchanged a V u G).mp hreg,
      fun φ hφ hp => (h φ hφ hp).1, fun φ hφ hp => (h φ hφ hp).2⟩
  · rintro ⟨hreg, hi, he⟩
    exact ⟨(regularity_unchanged a V u G).mpr hreg,
      fun φ hφ hp => ⟨hi φ hφ hp, he φ hφ hp⟩⟩

theorem supersolutions_unchanged :
    (u, G) ∈ weightedSupersolutions a V ↔ Before.IsWeightedSupersolution a V u G :=
  subsolutions_unchanged a V (-u) (-G)

#print axioms regularity_unchanged
#print axioms solutions_unchanged
#print axioms subsolutions_unchanged
#print axioms supersolutions_unchanged

-- Set builders use the same checked constructor patterns as declaration binders.
open Lean Elab Term Command in
run_elab do
  let term ← `(term| {pair : ℝ × ℝ | let ⟨x, y⟩ := pair; x ≤ y})
  let expr ← elabTerm term none
  synthesizeSyntheticMVarsNoPostponing
  let tex ← LeanTeX.run_latexPP (← instantiateMVars expr) {}
  if (tex.splitOn "pair").length > 1 || (tex.splitOn "pi_").length > 1 then
    throwError "Set pattern exposed its receiver or projections: {tex}"
  unless (tex.splitOn "x").length > 1 && (tex.splitOn "y").length > 1 do
    throwError "Set pattern lost its bound coordinates: {tex}"

-- The set-definition view is exported structurally, not inferred by PDF code.
open Lean Meta Elab Term Command in
run_elab do
  let n := ``weightedSubsolutions
  let ci ← getConstInfo n
  let j ← ((LeanPrint.definitionBody (mkConst n) ci.value!).run {}).run' {}
  let .ok view := j.getObjVal? "presentation" | throwError "Missing definition view"
  unless view.getObjValAs? String "label" == .ok "Consists of" do
    throwError "Set definition did not expose its conditions"
  let .ok _ := view.getObjVal? "body" | throwError "Missing set predicate"
