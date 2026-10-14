import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Interval
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite differentiability on a compact interval

For `a < b`, `CK hab k` is the space of Banach-valued `C^k` functions on `[a,b]`.
It is realized as compatible continuous jets: each component is the primitive of
the next, up to its value at the left endpoint. The norm is the maximum of the
supremum norms of the components. Closed linear constraints give completeness.

Derivatives at endpoints are derivatives within the closed interval. The
constant extension used in the construction is only a way to evaluate a path
outside its domain; no smoothness of that extension across the endpoints is claimed.

This realization is useful for parameter-dependent ordinary differential
equations and multiplication by smooth operator-valued coefficients. It is
independent of any particular interval or paper.

Adapted from `openai/NavierStokesAndEuler` at
`f9e8bc5b38b6e212696e8a30e3e91517af887bbd`; see
`LICENSES/openai__NavierStokesAndEuler.txt`.
-/

noncomputable section


namespace AnalysisDefs.Analysis.IntervalCk

variable {a b : ℝ} (hab : a < b)

open Set MeasureTheory
open scoped Topology ContDiff

abbrev I (_hab : a < b) : Set ℝ := Icc a b

variable (E : Type*) [NormedAddCommGroup E]

abbrev Path := C(I hab, E)
abbrev Jets (k : ℕ) := Fin (k + 1) → Path hab E

variable {E}

def extend (f : Path hab E) : ℝ → E := Set.IccExtend (le_of_lt hab) f

theorem extend_continuous (f : Path hab E) : Continuous (extend hab f) :=
  continuous_IccExtend_iff.mpr f.continuous

@[simp] theorem extend_apply (f : Path hab E) (x : I hab) : extend hab f x = f x := by
  simp [extend]

theorem extend_of_mem (f : Path hab E) {x : ℝ} (hx : x ∈ I hab) :
    extend hab f x = f ⟨x,hx⟩ := extend_apply hab f ⟨x,hx⟩

@[simp] theorem extend_zero : extend hab (0 : Path hab E) = 0 := by funext x; rfl
@[simp] theorem extend_add (f g : Path hab E) : extend hab (f + g) = extend hab f + extend hab g := by funext x; rfl

variable [NormedSpace ℝ E]

@[simp] theorem extend_smul (c : ℝ) (f : Path hab E) : extend hab (c • f) = c • extend hab f := by funext x; rfl

def primitiveLinear (x : ℝ) : Path hab E →ₗ[ℝ] E where
  toFun f := ∫ t in a..x, extend hab f t
  map_add' f g := by
    simp only [(extend_add hab), Pi.add_apply]
    exact intervalIntegral.integral_add ((extend_continuous hab f).intervalIntegrable _ _)
      ((extend_continuous hab g).intervalIntegrable _ _)
  map_smul' c f := by
    simp only [(extend_smul hab), Pi.smul_apply, RingHom.id_apply]
    exact intervalIntegral.integral_smul c (extend hab f)

theorem norm_primitiveLinear_le (x : ℝ) (f : Path hab E) :
    ‖primitiveLinear hab x f‖ ≤ |x - a| * ‖f‖ := by
  have hb : ∀ t ∈ uIcc a x, ‖extend hab f t‖ ≤ ‖f‖ := by
    intro t ht
    exact f.norm_coe_le_norm _
  have hi := intervalIntegral.norm_integral_le_of_norm_le_const (fun t ht => hb t (uIoc_subset_uIcc ht))
  simpa only [primitiveLinear, LinearMap.coe_mk, AddHom.coe_mk, sub_neg_eq_add,
    mul_comm] using hi

def primitive (x : ℝ) : Path hab E →L[ℝ] E :=
  (primitiveLinear hab x).mkContinuous |x - a| (norm_primitiveLinear_le hab x)

@[simp] theorem primitive_apply (x : ℝ) (f : Path hab E) :
    primitive hab x f = ∫ t in a..x, extend hab f t := rfl

def leftEndpoint : I hab := ⟨a, le_rfl, le_of_lt hab⟩

def constraint (k : ℕ) (j : Fin k) (x : I hab) : Jets hab E k →L[ℝ] E :=
  (((ContinuousMap.evalCLM ℝ x - ContinuousMap.evalCLM ℝ (leftEndpoint hab)) : Path hab E →L[ℝ] E).comp
    (ContinuousLinearMap.proj j.castSucc)) -
      (primitive hab x).comp (ContinuousLinearMap.proj j.succ)

@[simp] theorem constraint_apply (k : ℕ) (j : Fin k) (x : I hab) (f : Jets hab E k) :
    constraint hab k j x f = f j.castSucc x-f j.castSucc (leftEndpoint hab)-
      ∫ t in a..(x:ℝ), extend hab (f j.succ) t := rfl

/-- Every compatibility condition is the kernel of a concrete continuous linear map. -/
def jetSubmodule (k : ℕ) : Submodule ℝ (Jets hab E k) :=
  ⨅ (j : Fin k) (x : I hab), (constraint hab k j x).ker

theorem mem_jetSubmodule_iff (k : ℕ) (f : Jets hab E k) :
    f ∈ jetSubmodule hab k ↔ ∀ (j : Fin k) (x : I hab),
      f j.castSucc x = f j.castSucc (leftEndpoint hab)+
        ∫ t in a..(x:ℝ), extend hab (f j.succ) t := by
  simp only [jetSubmodule, Submodule.mem_iInf, LinearMap.mem_ker]
  constructor
  · intro hf j x
    have hx := hf j x
    change f j.castSucc x-f j.castSucc (leftEndpoint hab)-
      (∫ t in a..(x:ℝ), extend hab (f j.succ) t) = 0 at hx
    exact (sub_eq_iff_eq_add.mp (sub_eq_zero.mp hx)).trans (add_comm _ _)
  · intro hf j x
    change f j.castSucc x-f j.castSucc (leftEndpoint hab)-
      (∫ t in a..(x:ℝ), extend hab (f j.succ) t) = 0
    rw [hf j x]
    abel

theorem jetSubmodule_closed (k : ℕ) : IsClosed (jetSubmodule (E := E) hab k : Set (Jets hab E k)) := by
  simp only [jetSubmodule, Submodule.coe_iInf]
  exact isClosed_iInter (fun j => isClosed_iInter (fun x => (constraint hab k j x).isClosed_ker))

/-- The actual finite `C^k` jet space with the inherited maximum-component norm. -/
def CK (k : ℕ) : Type _ := jetSubmodule (E := E) hab k

instance (k : ℕ) : NormedAddCommGroup (CK (E := E) hab k) :=
  inferInstanceAs (NormedAddCommGroup (jetSubmodule (E := E) hab k))

instance (k : ℕ) : NormedSpace ℝ (CK (E := E) hab k) :=
  inferInstanceAs (NormedSpace ℝ (jetSubmodule (E := E) hab k))

instance [CompleteSpace E] (k : ℕ) : CompleteSpace (CK (E := E) hab k) :=
  (jetSubmodule_closed (E := E) hab k).completeSpace_coe

theorem uniqueDiff : UniqueDiffOn ℝ (I hab) := uniqueDiffOn_Icc hab

variable [CompleteSpace E]

/-- Compatibility gives the actual one-sided derivative, including both endpoints. -/
theorem component_hasDerivWithinAt {k : ℕ} (f : CK (E := E) hab k) (j : Fin k) (x : I hab) :
    HasDerivWithinAt (extend hab (f.val j.castSucc)) (f.val j.succ x) (I hab) x := by
  have hc := extend_continuous hab (f.val j.succ)
  have hd := intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable a x)
    (hc.continuousOn.stronglyMeasurableAtFilter isOpen_univ x (mem_univ _)) hc.continuousAt
  have hs := (hd.const_add (f.val j.castSucc (leftEndpoint hab))).hasDerivWithinAt (s := (I hab))
  rw [(extend_apply hab)] at hs
  have he : EqOn (extend hab (f.val j.castSucc))
      (fun y => f.val j.castSucc (leftEndpoint hab)+∫ t in a..y, extend hab (f.val j.succ) t) (I hab) := by
    intro y hy
    have h := (mem_jetSubmodule_iff hab k f.val).mp f.property j ⟨y,hy⟩
    simpa only [← (extend_apply hab), Subtype.coe_mk] using h
  exact hs.congr he (he x.property)

/-- Every stored component is the actual iterated parameter derivative. -/
theorem actual_jet {k : ℕ} (f : CK (E := E) hab k) (n : ℕ) (hn : n ≤ k) (x : I hab) :
    iteratedDerivWithin n (extend hab (f.val 0)) (I hab) x = f.val ⟨n,by omega⟩ x := by
  induction n generalizing x with
  | zero => simp [iteratedDerivWithin_zero]
  | succ n ih =>
      have hnk : n ≤ k := by omega
      have he : EqOn (iteratedDerivWithin n (extend hab (f.val 0)) (I hab))
          (extend hab (f.val ⟨n,by omega⟩)) (I hab) := by
        intro y hy
        simpa only [extend_of_mem hab _ hy] using ih hnk ⟨y,hy⟩
      rw [iteratedDerivWithin_succ, derivWithin_congr he (he x.property)]
      exact (component_hasDerivWithinAt hab f ⟨n,by omega⟩ x).derivWithin ((uniqueDiff hab) x x.property)

/-- Genuine `C^k` regularity follows from the defining closed constraints. -/
theorem contDiffOn {k : ℕ} (f : CK (E := E) hab k) :
    ContDiffOn ℝ k (extend hab (f.val 0)) (I hab) := by
  apply (contDiffOn_nat_iff_continuousOn_differentiableOn_deriv (uniqueDiff hab)).mpr
  constructor
  · intro n hn
    apply (extend_continuous hab (f.val ⟨n,by omega⟩)).continuousOn.congr
    intro x hx
    simpa only [extend_of_mem hab _ hx] using actual_jet hab f n hn ⟨x,hx⟩
  · intro n hn x hx
    have hj : (⟨n,hn⟩ : Fin k).castSucc = (⟨n,by omega⟩ : Fin (k + 1)) := Fin.ext rfl
    have hd : DifferentiableWithinAt ℝ (extend hab (f.val (⟨n,by omega⟩ : Fin (k + 1)))) (I hab) x := by
      simpa only [hj] using (component_hasDerivWithinAt hab f ⟨n,hn⟩ ⟨x,hx⟩).differentiableWithinAt
    apply hd.congr
    · intro y hy
      simpa only [extend_of_mem hab _ hy] using actual_jet hab f n hn.le ⟨y,hy⟩
    · simpa only [extend_of_mem hab _ hx] using actual_jet hab f n hn.le ⟨x,hx⟩

/-- The inherited norm is precisely the maximum norm of all derivatives through `k`. -/
theorem norm_le_iff {k : ℕ} (f : CK (E := E) hab k) {B : ℝ} (hB : 0 ≤ B) :
    ‖f‖ ≤ B ↔ ∀ n ≤ k, ∀ x : I hab, ‖iteratedDerivWithin n (extend hab (f.val 0)) (I hab) x‖ ≤ B := by
  change ‖f.val‖ ≤ B ↔ _
  rw [pi_norm_le_iff_of_nonneg hB]
  constructor
  · intro hf n hn x
    rw [actual_jet hab f n hn x]
    exact (ContinuousMap.norm_le (f.val ⟨n,by omega⟩) hB).mp (hf _) x
  · intro hf j
    apply (ContinuousMap.norm_le (f.val j) hB).mpr
    intro x
    have hh := hf j.val (by omega) x
    rw [actual_jet hab f j.val (by omega) x] at hh
    exact hh

/-- Forgetting derivatives is a continuous linear map to continuous functions. -/
def value (k : ℕ) : CK (E := E) hab k →L[ℝ] Path hab E :=
  (ContinuousLinearMap.proj 0).comp (jetSubmodule (E := E) hab k).subtypeL

omit [CompleteSpace E] in
@[simp] theorem value_apply {k : ℕ} (f : CK (E := E) hab k) : value hab k f = f.val 0 := rfl

theorem value_injective (k : ℕ) : Function.Injective (value (E := E) hab k) := by
  intro f g hfg
  have he : extend hab (f.val 0) = extend hab (g.val 0) := congrArg (extend hab) hfg
  apply Subtype.ext
  funext j
  apply ContinuousMap.ext
  intro x
  rw [← actual_jet hab f j.val (by omega) x, ← actual_jet hab g j.val (by omega) x, he]

theorem norm_value_le {k : ℕ} (f : CK (E := E) hab k) : ‖value hab k f‖ ≤ ‖f‖ := by
  apply (ContinuousMap.norm_le _ (norm_nonneg f)).mpr
  intro x
  simpa only [iteratedDerivWithin_zero, (value_apply hab), (extend_apply hab)] using
    (norm_le_iff hab f (norm_nonneg f)).mp le_rfl 0 (Nat.zero_le _) x

theorem norm_zero_eq_value (f : CK (E := E) hab 0) : ‖f‖ = ‖value hab 0 f‖ := by
  apply le_antisymm _ (norm_value_le hab f)
  apply (norm_le_iff hab f (norm_nonneg _)).mpr
  intro n hn x
  have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
  subst n
  simpa only [iteratedDerivWithin_zero, (value_apply hab), (extend_apply hab)] using
    (value hab 0 f).norm_coe_le_norm x

/-- The actual derivative tuple of a `C^k` function. -/
def functionJets {k : ℕ} (f : ℝ → E) (hf : ContDiffOn ℝ k f (I hab)) : Jets hab E k :=
  fun j => ⟨fun x => iteratedDerivWithin j.val f (I hab) x,
    (hf.continuousOn_iteratedDerivWithin (by exact_mod_cast Nat.le_of_lt_succ j.isLt)
      (uniqueDiff hab)).domRestrict⟩

omit [CompleteSpace E] in
@[simp] theorem functionJets_apply {k : ℕ} (f : ℝ → E) (hf : ContDiffOn ℝ k f (I hab))
    (j : Fin (k + 1)) (x : I hab) : functionJets hab f hf j x = iteratedDerivWithin j.val f (I hab) x := rfl

theorem functionJets_mem {k : ℕ} (f : ℝ → E) (hf : ContDiffOn ℝ k f (I hab)) :
    functionJets hab f hf ∈ jetSubmodule hab k := by
  apply (mem_jetSubmodule_iff hab k _).mpr
  intro j x
  have hj : j.val < k := j.isLt
  have hcont := hf.continuousOn_iteratedDerivWithin (m := j.val) (by exact_mod_cast hj.le) (uniqueDiff hab)
  have hcont' := hf.continuousOn_iteratedDerivWithin (m := j.val + 1) (by exact_mod_cast Nat.succ_le_of_lt hj) (uniqueDiff hab)
  have hsub : Icc a (x:ℝ) ⊆ (I hab) := Icc_subset_Icc le_rfl x.property.2
  have hder : ∀ y ∈ Ioo a (x:ℝ),
      HasDerivAt (iteratedDerivWithin j.val f (I hab)) (iteratedDerivWithin (j.val + 1) f (I hab) y) y := by
    intro y hy
    have hyI : y ∈ I hab := ⟨hy.1.le,hy.2.le.trans x.property.2⟩
    have hd := (hf.differentiableOn_iteratedDerivWithin (m := j.val)
      (by exact_mod_cast hj) (uniqueDiff hab) y hyI).hasDerivWithinAt
    have hn : I hab ∈ nhds y := Icc_mem_nhds hy.1 (hy.2.trans_le x.property.2)
    simpa only [← iteratedDerivWithin_succ] using hd.hasDerivAt hn
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le x.property.1
    (hcont.mono hsub) hder ((hcont'.mono hsub).intervalIntegrable_of_Icc x.property.1)
  have he : (∫ t in a..(x:ℝ), extend hab (functionJets hab f hf j.succ) t) =
      ∫ t in a..(x:ℝ), iteratedDerivWithin (j.val + 1) f (I hab) t := by
    apply intervalIntegral.integral_congr
    intro y hy
    have hyI : y ∈ I hab := hsub (by simpa only [uIcc_of_le x.property.1] using hy)
    rw [extend_of_mem hab _ hyI]
    rfl
  rw [he, hi]
  simp only [(functionJets_apply hab), Fin.val_castSucc, leftEndpoint]
  abel

/-- Every ordinary `C^k` function supplies an element of the complete jet space. -/
def ofContDiffOn {k : ℕ} (f : ℝ → E) (hf : ContDiffOn ℝ k f (I hab)) : CK (E := E) hab k :=
  ⟨functionJets hab f hf,functionJets_mem hab f hf⟩

@[simp] theorem ofContDiffOn_value {k : ℕ} (f : ℝ → E) (hf : ContDiffOn ℝ k f (I hab)) (x : I hab) :
    value hab k (ofContDiffOn hab f hf) x = f x := rfl

/-- The standard maximum-derivative `C^k` norm of a function on `[a,b]`.
The regularity witness supplies membership in the normed space; this does not
put a norm on the space of all unrestricted functions. -/
def functionNorm {k : ℕ} (f : ℝ → E) (hf : ContDiffOn ℝ k f (I hab)) : ℝ :=
  ‖ofContDiffOn hab f hf‖

@[simp] theorem functionNorm_eq {k : ℕ} (f : ℝ → E)
    (hf : ContDiffOn ℝ k f (I hab)) :
    functionNorm hab f hf = ‖ofContDiffOn hab f hf‖ := rfl

theorem norm_ofContDiffOn_le_iff {k : ℕ} (f : ℝ → E) (hf : ContDiffOn ℝ k f (I hab))
    {B : ℝ} (hB : 0 ≤ B) :
    ‖ofContDiffOn hab f hf‖ ≤ B ↔ ∀ n ≤ k, ∀ x : I hab, ‖iteratedDerivWithin n f (I hab) x‖ ≤ B := by
  change ‖functionJets hab f hf‖ ≤ B ↔ _
  rw [pi_norm_le_iff_of_nonneg hB]
  constructor
  · intro hb n hn x
    exact (ContinuousMap.norm_le (functionJets hab f hf ⟨n,by omega⟩) hB).mp (hb _) x
  · intro hb j
    apply (ContinuousMap.norm_le (functionJets hab f hf j) hB).mpr
    exact fun x => hb j.val (by omega) x

/-- A `C^k` norm bound is exactly the simultaneous supremum bound on all
within-interval derivatives through order `k`. -/
theorem functionNorm_le_iff {k : ℕ} (f : ℝ → E)
    (hf : ContDiffOn ℝ k f (I hab)) {B : ℝ} (hB : 0 ≤ B) :
    functionNorm hab f hf ≤ B ↔
      ∀ n ≤ k, ∀ x : I hab, ‖iteratedDerivWithin n f (I hab) x‖ ≤ B :=
  norm_ofContDiffOn_le_iff hab f hf hB

def lowerValue {k l : ℕ} (h : l ≤ k) (f : CK (E := E) hab k) : CK (E := E) hab l :=
  ofContDiffOn hab (extend hab (value hab k f)) ((contDiffOn hab f).of_le (by exact_mod_cast h))

@[simp] theorem lowerValue_value {k l : ℕ} (h : l ≤ k) (f : CK (E := E) hab k) (x : I hab) :
    value hab l (lowerValue hab h f) x = value hab k f x := by
  change extend hab (value hab k f) x = _
  exact extend_apply hab _ _

theorem norm_lowerValue_le {k l : ℕ} (h : l ≤ k) (f : CK (E := E) hab k) :
    ‖lowerValue hab h f‖ ≤ ‖f‖ := by
  apply (norm_ofContDiffOn_le_iff hab _ _ (norm_nonneg f)).mpr
  intro n hn x
  exact (norm_le_iff hab f (norm_nonneg f)).mp le_rfl n (hn.trans h) x

def lowerLinear {k l : ℕ} (h : l ≤ k) : CK (E := E) hab k →ₗ[ℝ] CK (E := E) hab l where
  toFun := lowerValue hab h
  map_add' f g := by
    apply value_injective hab l
    apply ContinuousMap.ext
    intro x
    simp only [(lowerValue_value hab), map_add, ContinuousMap.add_apply]
  map_smul' c f := by
    apply value_injective hab l
    apply ContinuousMap.ext
    intro x
    simp only [(lowerValue_value hab), map_smul, ContinuousMap.smul_apply, RingHom.id_apply]

/-- The natural inclusion `C^k → C^l` for `l ≤ k`, with its actual maximum derivative norm. -/
def lower {k l : ℕ} (h : l ≤ k) : CK (E := E) hab k →L[ℝ] CK (E := E) hab l :=
  (lowerLinear (E := E) hab h).mkContinuous 1 (fun f => by
    change ‖lowerValue hab h f‖ ≤ 1 * ‖f‖
    simpa only [one_mul] using norm_lowerValue_le hab h f)

@[simp] theorem lower_apply {k l : ℕ} (h : l ≤ k) (f : CK (E := E) hab k) : lower hab h f = lowerValue hab h f := rfl

theorem lower_injective {k l : ℕ} (h : l ≤ k) : Function.Injective (lower (E := E) hab h) := by
  intro f g hfg
  apply value_injective hab k
  apply ContinuousMap.ext
  intro x
  have he := congrArg (fun u : CK (E := E) hab l => value hab l u x) hfg
  simpa only [(lower_apply hab), (lowerValue_value hab)] using he

@[simp] theorem lower_ofContDiffOn {k l : ℕ} (h : l ≤ k) (f : ℝ → E) (hf : ContDiffOn ℝ k f (I hab)) :
    lower hab h (ofContDiffOn hab f hf) = ofContDiffOn hab f (hf.of_le (by exact_mod_cast h)) := by
  apply value_injective hab l
  apply ContinuousMap.ext
  intro x
  simp only [(lower_apply hab), (lowerValue_value hab), (ofContDiffOn_value hab)]

end AnalysisDefs.Analysis.IntervalCk

namespace AnalysisDefs.Analysis.IntervalCk

variable {a b : ℝ} (hab : a < b)

open Set
open scoped Topology ContDiff BigOperators

variable {E F G : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- A bounded bilinear map acts on actual finite differentiability spaces pointwise. -/
def postBilinear {k : ℕ} (A : E →L[ℝ] F →L[ℝ] G) (u : CK (E := E) hab k) (v : CK (E := F) hab k) :
    CK (E := G) hab k :=
  ofContDiffOn hab (fun x => A (extend hab (value hab k u) x) (extend hab (value hab k v) x))
    ((A.contDiff.comp_contDiffOn (contDiffOn hab u)).clm_apply (contDiffOn hab v))

@[simp] theorem postBilinear_value {k : ℕ} (A : E →L[ℝ] F →L[ℝ] G)
    (u : CK (E := E) hab k) (v : CK (E := F) hab k) (x : I hab) :
    value hab k (postBilinear hab A u v) x = A (value hab k u x) (value hab k v x) := by
  change A (extend hab (value hab k u) x) (extend hab (value hab k v) x) = _
  rw [(extend_apply hab), (extend_apply hab)]

theorem norm_postBilinear_le {k : ℕ} (A : E →L[ℝ] F →L[ℝ] G)
    (u : CK (E := E) hab k) (v : CK (E := F) hab k) :
    ‖postBilinear hab A u v‖ ≤ ‖A‖ * (2:ℝ)^k * ‖u‖ * ‖v‖ := by
  apply (norm_ofContDiffOn_le_iff hab _ _ (by positivity)).mpr
  intro n hn x
  have hb := A.norm_iteratedFDerivWithin_le_of_bilinear (contDiffOn hab u) (contDiffOn hab v)
    (uniqueDiff hab) x.property (by exact_mod_cast hn : (n : ℕ∞ω) ≤ k)
  simp only [norm_iteratedFDerivWithin_eq_norm_iteratedDerivWithin] at hb
  have hu (i : ℕ) (hi : i ≤ k) := (norm_le_iff hab u (norm_nonneg u)).mp le_rfl i hi x
  have hv (i : ℕ) (hi : i ≤ k) := (norm_le_iff hab v (norm_nonneg v)).mp le_rfl i hi x
  refine hb.trans ?_
  have hs : (∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) *
      ‖iteratedDerivWithin i (extend hab (value hab k u)) (I hab) x‖ *
      ‖iteratedDerivWithin (n-i) (extend hab (value hab k v)) (I hab) x‖) ≤ (2:ℝ)^k * ‖u‖ * ‖v‖ := by
    calc
      _ ≤ ∑ i ∈ Finset.range (n+1), (n.choose i : ℝ) * ‖u‖ * ‖v‖ := by
        apply Finset.sum_le_sum
        intro i hi
        have hin : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (hu i (hin.trans hn)) (Nat.cast_nonneg _))
          (hv (n-i) ((Nat.sub_le _ _).trans hn)) (norm_nonneg _)
          (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))
      _ = (2:ℝ)^n * ‖u‖ * ‖v‖ := by
        rw [← Finset.sum_mul, ← Finset.sum_mul]
        congr 2
        exact_mod_cast Nat.sum_range_choose n
      _ ≤ (2:ℝ)^k * ‖u‖ * ‖v‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) hn) (norm_nonneg _)) (norm_nonneg _)
  exact (mul_le_mul_of_nonneg_left hs (norm_nonneg A)).trans_eq (by ring)

def bilinearLinear (k : ℕ) (A : E →L[ℝ] F →L[ℝ] G) :
    CK (E := E) hab k →ₗ[ℝ] CK (E := F) hab k →ₗ[ℝ] CK (E := G) hab k where
  toFun u := {
    toFun := postBilinear hab A u
    map_add' v w := by
      apply value_injective hab k
      ext x
      simp only [(postBilinear_value hab), map_add, ContinuousMap.add_apply]
    map_smul' c v := by
      apply value_injective hab k
      ext x
      simp only [(postBilinear_value hab), map_smul, ContinuousMap.smul_apply, RingHom.id_apply] }
  map_add' u v := by
    apply LinearMap.ext
    intro w
    apply value_injective hab k
    ext x
    change value hab k (postBilinear hab A (u + v) w) x = value hab k (postBilinear hab A u w + postBilinear hab A v w) x
    simp only [(postBilinear_value hab), map_add, ContinuousMap.add_apply, add_apply]
  map_smul' c u := by
    apply LinearMap.ext
    intro v
    apply value_injective hab k
    ext x
    change value hab k (postBilinear hab A (c • u) v) x = value hab k (c • postBilinear hab A u v) x
    simp only [(postBilinear_value hab), map_smul, ContinuousMap.smul_apply, smul_apply]

def bilinear (k : ℕ) (A : E →L[ℝ] F →L[ℝ] G) :
    CK (E := E) hab k →L[ℝ] CK (E := F) hab k →L[ℝ] CK (E := G) hab k :=
  LinearMap.mkContinuous₂ (E := CK (E := E) hab k) (F := CK (E := F) hab k)
    (G := CK (E := G) hab k) (σ₁₃ := RingHom.id ℝ) (σ₂₃ := RingHom.id ℝ)
    (bilinearLinear hab k A) (‖A‖ * (2:ℝ)^k)
    (fun u v => norm_postBilinear_le hab A u v)

@[simp] theorem bilinear_apply (k : ℕ) (A : E →L[ℝ] F →L[ℝ] G)
    (u : CK (E := E) hab k) (v : CK (E := F) hab k) : bilinear hab k A u v = postBilinear hab A u v := rfl

/-- Multiplication by an actual matrix-valued coefficient on `C^k`. -/
def coefficientOperator (k : ℕ) (B : ℝ → E →L[ℝ] F) (hB : ContDiffOn ℝ k B (I hab)) :
    CK (E := E) hab k →L[ℝ] CK (E := F) hab k :=
  bilinear hab k (ContinuousLinearMap.apply ℝ F).flip (ofContDiffOn hab B hB)

@[simp] theorem coefficientOperator_value (k : ℕ) (B : ℝ → E →L[ℝ] F)
    (hB : ContDiffOn ℝ k B (I hab)) (f : CK (E := E) hab k) (x : I hab) :
    value hab k (coefficientOperator hab k B hB f) x = B x (value hab k f x) := by
  rw [coefficientOperator, (bilinear_apply hab), (postBilinear_value hab), (ofContDiffOn_value hab)]
  rfl

/-- The actual bilinear coefficient family acts on the same `C^k` space. -/
def quadraticOperator (k : ℕ) (A : ℝ → E →L[ℝ] F →L[ℝ] G)
    (hA : ContDiffOn ℝ k A (I hab)) : CK (E := E) hab k →L[ℝ] CK (E := F) hab k →L[ℝ] CK (E := G) hab k :=
  (bilinear hab k (ContinuousLinearMap.apply ℝ G).flip).comp (coefficientOperator hab k A hA)

@[simp] theorem quadraticOperator_value (k : ℕ) (A : ℝ → E →L[ℝ] F →L[ℝ] G)
    (hA : ContDiffOn ℝ k A (I hab)) (f : CK (E := E) hab k) (g : CK (E := F) hab k) (x : I hab) :
    value hab k (quadraticOperator hab k A hA f g) x = A x (value hab k f x) (value hab k g x) := by
  change value hab k (bilinear hab k (ContinuousLinearMap.apply ℝ G).flip (coefficientOperator hab k A hA f) g) x = _
  rw [(bilinear_apply hab), (postBilinear_value hab), (coefficientOperator_value hab)]
  rfl

theorem inverse_coefficient_smooth {k : ℕ} (B : ℝ → E →L[ℝ] E)
    (hB : ContDiffOn ℝ k B (I hab)) (hinv : ∀ x ∈ I hab, (B x).IsInvertible) :
    ContDiffOn ℝ k (fun x => (B x).inverse) (I hab) := by
  intro x hx
  exact ((hinv x hx).contDiffAt_map_inverse (𝕜 := ℝ) (n := k)).comp_contDiffWithinAt x (hB x hx)

/-- An invertible matrix family gives the genuine multiplication equivalence on `C^k`. -/
def coefficientEquiv (k : ℕ) (B : ℝ → E →L[ℝ] E)
    (hB : ContDiffOn ℝ k B (I hab)) (hinv : ∀ x ∈ I hab, (B x).IsInvertible) :
    CK (E := E) hab k ≃L[ℝ] CK (E := E) hab k := by
  let hBi := inverse_coefficient_smooth hab B hB hinv
  refine ContinuousLinearEquiv.equivOfInverse (coefficientOperator hab k B hB)
    (coefficientOperator hab k (fun x => (B x).inverse) hBi) ?_ ?_
  · intro f
    apply value_injective hab k
    apply ContinuousMap.ext
    intro x
    rw [(coefficientOperator_value hab), (coefficientOperator_value hab)]
    obtain ⟨e,he⟩ := hinv x x.property
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.symm_apply_apply _
  · intro f
    apply value_injective hab k
    apply ContinuousMap.ext
    intro x
    rw [(coefficientOperator_value hab), (coefficientOperator_value hab)]
    obtain ⟨e,he⟩ := hinv x x.property
    rw [← he, ContinuousLinearMap.inverse_equiv]
    exact e.apply_symm_apply _

@[simp] theorem coefficientEquiv_apply (k : ℕ) (B : ℝ → E →L[ℝ] E)
    (hB : ContDiffOn ℝ k B (I hab)) (hinv : ∀ x ∈ I hab, (B x).IsInvertible) (f : CK (E := E) hab k) :
    coefficientEquiv hab k B hB hinv f = coefficientOperator hab k B hB f := rfl

@[simp] theorem coefficientEquiv_symm_apply (k : ℕ) (B : ℝ → E →L[ℝ] E)
    (hB : ContDiffOn ℝ k B (I hab)) (hinv : ∀ x ∈ I hab, (B x).IsInvertible) (f : CK (E := E) hab k) :
    (coefficientEquiv hab k B hB hinv).symm f =
      coefficientOperator hab k (fun x => (B x).inverse) (inverse_coefficient_smooth hab B hB hinv) f := rfl

@[simp] theorem lower_coefficientOperator {k l : ℕ} (h : l ≤ k)
    (B : ℝ → E →L[ℝ] F) (hB : ContDiffOn ℝ k B (I hab)) (f : CK (E := E) hab k) :
    lower hab h (coefficientOperator hab k B hB f) =
      coefficientOperator hab l B (hB.of_le (by exact_mod_cast h)) (lower hab h f) := by
  apply value_injective hab l
  apply ContinuousMap.ext
  intro x
  simp only [(lower_apply hab), (lowerValue_value hab), (coefficientOperator_value hab)]

@[simp] theorem lower_quadraticOperator {k l : ℕ} (h : l ≤ k)
    (A : ℝ → E →L[ℝ] F →L[ℝ] G) (hA : ContDiffOn ℝ k A (I hab))
    (f : CK (E := E) hab k) (g : CK (E := F) hab k) :
    lower hab h (quadraticOperator hab k A hA f g) =
      quadraticOperator hab l A (hA.of_le (by exact_mod_cast h)) (lower hab h f) (lower hab h g) := by
  apply value_injective hab l
  apply ContinuousMap.ext
  intro x
  simp only [(lower_apply hab), (lowerValue_value hab), (quadraticOperator_value hab)]

/-- Constant functions identify the order-zero operator norm with the pointwise one. -/
def constant (k : ℕ) (a : E) : CK (E := E) hab k :=
  ofContDiffOn hab (fun _ => a) contDiffOn_const

@[simp] theorem constant_value (k : ℕ) (a : E) (x : I hab) : value hab k (constant hab k a) x = a := rfl

theorem norm_constant_zero (a : E) : ‖constant hab 0 a‖ = ‖a‖ := by
  apply le_antisymm
  · apply (norm_ofContDiffOn_le_iff hab _ _ (norm_nonneg a)).mpr
    intro n hn x
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero hn
    subst n
    exact le_rfl
  · have he := ((value hab 0 (constant hab 0 a)).norm_coe_le_norm (leftEndpoint hab)).trans
      (norm_value_le hab (constant hab 0 a))
    exact he

theorem norm_coefficient_le (B : ℝ → E →L[ℝ] F) (hB : ContDiffOn ℝ 0 B (I hab)) (x : I hab) :
    ‖B x‖ ≤ ‖coefficientOperator (E := E) (F := F) hab 0 B hB‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro a
  have he := ((value hab 0 (coefficientOperator hab 0 B hB (constant hab 0 a))).norm_coe_le_norm x).trans
    (norm_value_le hab _)
  rw [coefficientOperator_value hab 0 B hB (constant hab 0 a) x, (constant_value hab)] at he
  exact he.trans (by simpa only [(norm_constant_zero hab)] using
    (coefficientOperator hab 0 B hB).le_opNorm (constant hab 0 a))

theorem norm_quadratic_coefficient_le (A : ℝ → E →L[ℝ] F →L[ℝ] G)
    (hA : ContDiffOn ℝ 0 A (I hab)) (x : I hab) :
    ‖A x‖ ≤ ‖quadraticOperator (E := E) (F := F) (G := G) hab 0 A hA‖ := by
  apply ContinuousLinearMap.opNorm_le_bound (A x) (norm_nonneg (quadraticOperator hab 0 A hA))
  intro a
  apply ContinuousLinearMap.opNorm_le_bound (A x a) (by positivity)
  intro b
  have he := ((value hab 0 (quadraticOperator hab 0 A hA (constant hab 0 a) (constant hab 0 b))).norm_coe_le_norm x).trans
    (norm_value_le hab _)
  rw [quadraticOperator_value hab 0 A hA (constant hab 0 a) (constant hab 0 b) x,
    (constant_value hab), (constant_value hab)] at he
  exact he.trans (by simpa only [(norm_constant_zero hab)] using
    (quadraticOperator hab 0 A hA).le_opNorm₂ (constant hab 0 a) (constant hab 0 b))

theorem norm_coefficientOperator_zero_le (B : ℝ → E →L[ℝ] F)
    (hB : ContDiffOn ℝ 0 B (I hab)) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x ∈ I hab, ‖B x‖ ≤ M) :
    ‖coefficientOperator hab 0 B hB‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound (coefficientOperator hab 0 B hB) hM
  intro f
  rw [(norm_zero_eq_value hab)]
  apply (ContinuousMap.norm_le _ (mul_nonneg hM (norm_nonneg _))).mpr
  intro x
  rw [coefficientOperator_value hab 0 B hB f x]
  exact ((B x).le_opNorm (value hab 0 f x)).trans
    (mul_le_mul (hbound x x.property)
      (((value hab 0 f).norm_coe_le_norm x).trans (norm_value_le hab f)) (norm_nonneg _) hM)

theorem norm_quadraticOperator_zero_le (A : ℝ → E →L[ℝ] F →L[ℝ] G)
    (hA : ContDiffOn ℝ 0 A (I hab)) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ x ∈ I hab, ‖A x‖ ≤ M) :
    ‖quadraticOperator hab 0 A hA‖ ≤ M := by
  apply ContinuousLinearMap.opNorm_le_bound (quadraticOperator hab 0 A hA) hM
  intro f
  apply ContinuousLinearMap.opNorm_le_bound (quadraticOperator hab 0 A hA f)
    (mul_nonneg hM (norm_nonneg _))
  intro g
  rw [(norm_zero_eq_value hab)]
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  rw [quadraticOperator_value hab 0 A hA f g x]
  exact ((A x).le_opNorm₂ (value hab 0 f x) (value hab 0 g x)).trans
    (mul_le_mul (mul_le_mul (hbound x x.property)
      (((value hab 0 f).norm_coe_le_norm x).trans (norm_value_le hab f)) (norm_nonneg _) hM)
      (((value hab 0 g).norm_coe_le_norm x).trans (norm_value_le hab g)) (norm_nonneg _)
      (mul_nonneg hM (norm_nonneg _)))

/-- The order-zero multiplication norm is exactly the supremum of the
pointwise matrix norms, as in `outgoing:steering`. -/
theorem norm_coefficientOperator_zero (B : ℝ → E →L[ℝ] F) (hB : ContDiffOn ℝ 0 B (I hab)) :
    ‖coefficientOperator hab 0 B hB‖ = ⨆ x : I hab, ‖B x‖ := by
  let b : Path hab (E →L[ℝ] F) := value hab 0 (ofContDiffOn hab B hB)
  have he : ‖b‖ = ⨆ x : I hab, ‖B x‖ := b.norm_eq_iSup_norm
  rw [← he]
  apply le_antisymm
  · apply norm_coefficientOperator_zero_le hab B hB (norm_nonneg b)
    intro x hx
    exact b.norm_coe_le_norm ⟨x,hx⟩
  · apply (ContinuousMap.norm_le b (norm_nonneg _)).mpr
    intro x
    exact norm_coefficient_le hab B hB x

/-- The order-zero bilinear norm is exactly its pointwise supremum. -/
theorem norm_quadraticOperator_zero (A : ℝ → E →L[ℝ] F →L[ℝ] G) (hA : ContDiffOn ℝ 0 A (I hab)) :
    ‖quadraticOperator hab 0 A hA‖ = ⨆ x : I hab, ‖A x‖ := by
  let a : Path hab (E →L[ℝ] F →L[ℝ] G) := value hab 0 (ofContDiffOn hab A hA)
  have he : ‖a‖ = ⨆ x : I hab, ‖A x‖ := a.norm_eq_iSup_norm
  rw [← he]
  apply le_antisymm
  · apply norm_quadraticOperator_zero_le hab A hA (norm_nonneg a)
    intro x hx
    exact a.norm_coe_le_norm ⟨x,hx⟩
  · apply (ContinuousMap.norm_le a (norm_nonneg (quadraticOperator hab 0 A hA))).mpr
    intro x
    exact norm_quadratic_coefficient_le hab A hA x

end AnalysisDefs.Analysis.IntervalCk
