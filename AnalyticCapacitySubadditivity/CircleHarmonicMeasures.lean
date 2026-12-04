import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.DiskOperator
import AnalyticCapacitySubadditivity.ClassicalInterface
import AnalyticCapacitySubadditivity.HilbertHardyLaurent
import AnalyticCapacitySubadditivity.BoundaryHopfWinding
import AnalyticCapacitySubadditivity.GarabedianNonvanishing

/-!
# Concrete Harmonic Measures, Period Matrix `T = (π P)⁻¹ ≻ 0`, Canonical 1-Forms `ν_k`,
# and 1-Variable Real-Analyticity on Circle Domains
-/

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real BigOperators InnerProductSpace ENNReal Matrix

namespace AnalyticCapacitySubadditivity

noncomputable section

/-!
## Section 1: Canonical Enumeration of `A : Finset (Fin n)` (`2 ≤ A.card`)
-/

/-- Canonical strictly increasing enumeration of a finite disk index set `A : Finset (Fin n)`. -/
def diskEnum {n : ℕ} (A : Finset (Fin n)) : Fin A.card ↪o Fin n :=
  A.orderEmbOfFin rfl

lemma diskEnum_mem {n : ℕ} (A : Finset (Fin n)) (i : Fin A.card) :
    diskEnum A i ∈ A :=
  Finset.orderEmbOfFin_mem A rfl i

lemma diskEnum_injective {n : ℕ} (A : Finset (Fin n)) :
    Function.Injective (diskEnum A) :=
  (diskEnum A).injective

/-- Equivalence `Fin A.card ≃ {j : Fin n // j ∈ A}` induced by `diskEnum`. -/
def diskEnumEquiv {n : ℕ} (A : Finset (Fin n)) : Fin A.card ≃ { j : Fin n // j ∈ A } :=
  Equiv.ofBijective (fun i => ⟨diskEnum A i, diskEnum_mem A i⟩) <| by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, ?_⟩
    · intro i₁ i₂ h
      exact diskEnum_injective A (congrArg Subtype.val h)
    · simp

/-- The `k`-th active disk index (`0 ≤ k < A.card - 1`). -/
def activeIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : Fin n :=
  diskEnum A ⟨k.1, by omega⟩

/-- The reference disk index (the largest index in `A`). -/
def refIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) : Fin n :=
  diskEnum A ⟨A.card - 1, by omega⟩

lemma activeIdx_mem {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : activeIdx A hcard k ∈ A :=
  diskEnum_mem A ⟨k.1, by omega⟩

lemma refIdx_mem {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    refIdx A hcard ∈ A :=
  diskEnum_mem A ⟨A.card - 1, by omega⟩

/-- Active disk index packaged as a subtype element of `{j // j ∈ A}`. -/
def activeSub {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : { j : Fin n // j ∈ A } :=
  ⟨activeIdx A hcard k, activeIdx_mem A hcard k⟩

/-- Reference disk index packaged as a subtype element of `{j // j ∈ A}`. -/
def refSub {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) : { j : Fin n // j ∈ A } :=
  ⟨refIdx A hcard, refIdx_mem A hcard⟩

@[simp]
lemma activeSub_val {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    (activeSub A hcard k).1 = activeIdx A hcard k := rfl

@[simp]
lemma refSub_val {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    (refSub A hcard).1 = refIdx A hcard := rfl

lemma activeIdx_injective {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    Function.Injective (activeIdx A hcard) := by
  intro k₁ k₂ h
  have h' := diskEnum_injective A h
  exact Fin.ext (by simpa using congrArg Fin.val h')

lemma activeSub_injective {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    Function.Injective (activeSub A hcard) := by
  intro k₁ k₂ h
  exact activeIdx_injective A hcard (congrArg Subtype.val h)

lemma activeIdx_ne_refIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : activeIdx A hcard k ≠ refIdx A hcard := by
  intro h
  have h' := diskEnum_injective A h
  have hval : k.1 = A.card - 1 := by simpa using congrArg Fin.val h'
  omega

lemma activeSub_ne_refSub {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : activeSub A hcard k ≠ refSub A hcard :=
  fun h => activeIdx_ne_refIdx A hcard k (congrArg Subtype.val h)

/-- Decompose a sum over `Fin A.card` into the first `A.card - 1` terms plus the last term. -/
lemma sum_fin_card_eq_active_add_ref {M : Type*} [AddCommMonoid M]
    {m : ℕ} (hm : 2 ≤ m) (f : Fin m → M) :
    ∑ i : Fin m, f i =
      (∑ k : Fin (m - 1), f ⟨k.1, by omega⟩) + f ⟨m - 1, by omega⟩ := by
  have heq : m - 1 + 1 = m := by omega
  let e : Fin (m - 1 + 1) ≃ Fin m := finCongr heq
  rw [← Equiv.sum_comp e f, Fin.sum_univ_castSucc]
  congr 1

/-- Decompose a sum over `{j // j ∈ A}` into active indices plus the reference index. -/
lemma sum_subtype_eq_sum_active_add_ref {n : ℕ} {M : Type*} [AddCommMonoid M]
    (A : Finset (Fin n)) (hcard : 2 ≤ A.card) (f : { j : Fin n // j ∈ A } → M) :
    ∑ j : { j : Fin n // j ∈ A }, f j =
      (∑ k : Fin (A.card - 1), f (activeSub A hcard k)) + f (refSub A hcard) := by
  rw [← Equiv.sum_comp (diskEnumEquiv A) f]
  exact sum_fin_card_eq_active_add_ref hcard (fun i => f (diskEnumEquiv A i))

/-- Decompose a sum over `j ∈ A` into active indices plus the reference index. -/
lemma sum_finset_eq_sum_active_add_ref {n : ℕ} {M : Type*} [AddCommMonoid M]
    (A : Finset (Fin n)) (hcard : 2 ≤ A.card) (f : Fin n → M) :
    ∑ j ∈ A, f j =
      (∑ k : Fin (A.card - 1), f (activeIdx A hcard k)) + f (refIdx A hcard) := by
  rw [← Finset.sum_attach A f]
  exact sum_subtype_eq_sum_active_add_ref A hcard (fun j => f j.1)

/-- Every element of `{j // j ∈ A}` is either `activeSub A hcard k` or `refSub A hcard`. -/
lemma subtype_eq_activeSub_or_refSub {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (j : { j : Fin n // j ∈ A }) :
    (∃ k : Fin (A.card - 1), j = activeSub A hcard k) ∨ j = refSub A hcard := by
  let i := (diskEnumEquiv A).symm j
  have hi : diskEnumEquiv A i = j := (diskEnumEquiv A).apply_symm_apply j
  by_cases hlt : i.1 < A.card - 1
  · left
    refine ⟨⟨i.1, hlt⟩, ?_⟩
    rw [← hi]
    rfl
  · right
    have heq : i.1 = A.card - 1 := by omega
    rw [← hi]
    apply Subtype.ext
    change diskEnum A i = diskEnum A ⟨A.card - 1, by omega⟩
    congr 1
    exact Fin.ext heq

/-!
## Section 2: Weighted Dirichlet Reflection Operator `R_op`
-/

section ReflectionOperator

lemma lp2_mem_iff_summable {ι : Type*} {f : ι → ℂ} :
    Memℓp f 2 ↔ Summable (fun i : ι => ‖f i‖ ^ 2) := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  rw [memℓp_gen_iff h2]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

lemma lp2_norm_sq_eq_tsum' {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  have h2 : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by norm_num
  have h := lp.norm_rpow_eq_tsum h2 x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

lemma lp2_inner_eq_tsum' {ι : Type*} (x y : lp (fun _ : ι => ℂ) 2) :
    ⟪x, y⟫_ℂ = ∑' i : ι, starRingEnd ℂ (x i) * y i := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  simp [mul_comm]

lemma lp2_summable_norm_sq' {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    Summable (fun i : ι => ‖x i‖ ^ 2) :=
  lp2_mem_iff_summable.mp x.2

lemma conj_tsum {ι : Type*} (f : ι → ℂ) :
    starRingEnd ℂ (∑' i : ι, f i) = ∑' i : ι, starRingEnd ℂ (f i) :=
  Complex.conjCLE.map_tsum

lemma lp2_inner_lp2Conj_lp2Conj {ι : Type*} (x y : lp (fun _ : ι => ℂ) 2) :
    ⟪lp2Conj x, lp2Conj y⟫_ℂ = starRingEnd ℂ ⟪x, y⟫_ℂ := by
  rw [lp2_inner_eq_tsum', lp2_inner_eq_tsum', conj_tsum]
  refine tsum_congr fun i => ?_
  simp [lp2Conj_apply]

/-- `lp2Conj` packaged as a continuous `ℝ`-linear isometric operator on `ℓ²(ι, ℂ)`. -/
def lp2ConjCLM {ι : Type*} : lp (fun _ : ι => ℂ) 2 →L[ℝ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := lp2Conj
      map_add' := fun x y => by ext i; simp [lp2Conj_apply]
      map_smul' := fun c x => by
        ext i
        change starRingEnd ℂ ((c : ℂ) * x i) = (c : ℂ) * starRingEnd ℂ (x i)
        simp }
    1 (fun x => by rw [one_mul]; exact (lp2Conj_norm x).le)

@[simp]
lemma lp2ConjCLM_apply {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    lp2ConjCLM x = lp2Conj x := rfl

lemma lp2ConjCLM_norm_le {ι : Type*} :
    ‖(lp2ConjCLM (ι := ι))‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by
    rw [one_mul, lp2ConjCLM_apply, lp2Conj_norm])

/-- Weighted Dirichlet reflection kernel `R_entry D A ((k, l), (j, m))`. -/
def R_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    DiskIdx n A × DiskIdx n A → ℂ
  | ((k, l), (j, m)) =>
    if k.1 = j.1 then 0
    else
      ((Real.sqrt (((l + 1 : ℝ) / (m + 1 : ℝ))) : ℝ) : ℂ) *
        starRingEnd ℂ
          (((-1 : ℂ) ^ (l + 1)) * (Nat.choose (m + l + 1) (l + 1) : ℂ) *
            ((D.radius j.1 : ℂ) ^ (m + 1)) * ((D.radius k.1 : ℂ) ^ (l + 1)) /
            (D.center k.1 - D.center j.1) ^ (m + l + 2))

private lemma choose_mul_succ_symm (m l : ℕ) :
    (l + 1) * Nat.choose (m + l + 1) (l + 1) = (m + 1) * Nat.choose (m + l + 1) (m + 1) := by
  have h1 : Nat.choose (m + l + 1) (l + 1) * (l + 1) =
      Nat.choose (m + l + 1) l * (m + l + 1 - l) :=
    Nat.choose_succ_right_eq (m + l + 1) l
  have hsub : m + l + 1 - l = m + 1 := by omega
  have hsym : Nat.choose (m + l + 1) l = Nat.choose (m + l + 1) (m + 1) := by
    have h := Nat.choose_symm (show m + 1 ≤ m + l + 1 by omega)
    rw [show m + l + 1 - (m + 1) = l by omega] at h
    exact h
  rw [hsub, hsym] at h1
  linarith

/-- Complex symmetry of `R_entry`: `R_entry D A (q, p) = R_entry D A (p, q)`. -/
lemma R_entry_symm {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (p q : DiskIdx n A) :
    R_entry D A (q, p) = R_entry D A (p, q) := by
  rcases p with ⟨k, l⟩
  rcases q with ⟨j, m⟩
  simp only [R_entry]
  by_cases hkj : k.1 = j.1
  · simp only [hkj, ↓reduceIte]
  · have hjk : j.1 ≠ k.1 := Ne.symm hkj
    rw [ite_eq_right_iff.mpr (fun h => (hjk h).elim), ite_eq_right_iff.mpr (fun h => (hkj h).elim)]
    have hl_pos : (0 : ℝ) < (l + 1 : ℝ) := by positivity
    have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    have hchoose_real :
        Real.sqrt ((m + 1 : ℝ) / (l + 1 : ℝ)) * (Nat.choose (l + m + 1) (m + 1) : ℝ) =
        Real.sqrt ((l + 1 : ℝ) / (m + 1 : ℝ)) * (Nat.choose (m + l + 1) (l + 1) : ℝ) := by
      have hnat : ((l + 1 : ℝ)) * (Nat.choose (m + l + 1) (l + 1) : ℝ) =
          ((m + 1 : ℝ)) * (Nat.choose (m + l + 1) (m + 1) : ℝ) := by
        exact_mod_cast choose_mul_succ_symm m l
      rw [add_comm l m, Real.sqrt_div hm_pos.le, Real.sqrt_div hl_pos.le]
      have hsq_l : Real.sqrt (l + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hl_pos).ne'
      have hsq_m : Real.sqrt (m + 1 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      field_simp [hsq_l, hsq_m]
      rw [Real.sq_sqrt hm_pos.le, Real.sq_sqrt hl_pos.le]
      linarith
    have hchoose_c :
        ((Real.sqrt ((m + 1 : ℝ) / (l + 1 : ℝ)) : ℝ) : ℂ) *
          (Nat.choose (l + m + 1) (m + 1) : ℂ) =
        ((Real.sqrt ((l + 1 : ℝ) / (m + 1 : ℝ)) : ℝ) : ℂ) *
          (Nat.choose (m + l + 1) (l + 1) : ℂ) := by
      exact_mod_cast hchoose_real
    have hsub : D.center j.1 - D.center k.1 = -(D.center k.1 - D.center j.1) := by ring
    have hpow : (D.center j.1 - D.center k.1) ^ (l + m + 2) =
        (-1 : ℂ) ^ (m + l + 2) * (D.center k.1 - D.center j.1) ^ (m + l + 2) := by
      rw [hsub, add_comm l m, neg_eq_neg_one_mul, mul_pow]
    have hsign : (-1 : ℂ) ^ (m + 1) / (-1 : ℂ) ^ (m + l + 2) = (-1 : ℂ) ^ (l + 1) := by
      have hne : (-1 : ℂ) ^ (m + l + 2) ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [div_eq_iff hne, ← pow_add,
        show l + 1 + (m + l + 2) = (m + 1) + 2 * (l + 1) by omega,
        pow_add (-1 : ℂ) (m + 1) (2 * (l + 1)), pow_mul]
      norm_num
    have hinner :
        ((Real.sqrt ((m + 1 : ℝ) / (l + 1 : ℝ)) : ℝ) : ℂ) *
          (((-1 : ℂ) ^ (m + 1)) * (Nat.choose (l + m + 1) (m + 1) : ℂ) *
            ((D.radius k.1 : ℂ) ^ (l + 1)) * ((D.radius j.1 : ℂ) ^ (m + 1)) /
            (D.center j.1 - D.center k.1) ^ (l + m + 2)) =
        ((Real.sqrt ((l + 1 : ℝ) / (m + 1 : ℝ)) : ℝ) : ℂ) *
          (((-1 : ℂ) ^ (l + 1)) * (Nat.choose (m + l + 1) (l + 1) : ℂ) *
            ((D.radius j.1 : ℂ) ^ (m + 1)) * ((D.radius k.1 : ℂ) ^ (l + 1)) /
            (D.center k.1 - D.center j.1) ^ (m + l + 2)) := by
      rw [hpow]
      set s1 : ℂ := ((Real.sqrt ((m + 1 : ℝ) / (l + 1 : ℝ)) : ℝ) : ℂ)
      set s2 : ℂ := ((Real.sqrt ((l + 1 : ℝ) / (m + 1 : ℝ)) : ℝ) : ℂ)
      set c1 : ℂ := (Nat.choose (l + m + 1) (m + 1) : ℂ)
      set c2 : ℂ := (Nat.choose (m + l + 1) (l + 1) : ℂ)
      set rk : ℂ := (D.radius k.1 : ℂ) ^ (l + 1)
      set rj : ℂ := (D.radius j.1 : ℂ) ^ (m + 1)
      set dz : ℂ := (D.center k.1 - D.center j.1) ^ (m + l + 2)
      have h1 : s1 * ((-1 : ℂ) ^ (m + 1) * c1 * rk * rj / ((-1 : ℂ) ^ (m + l + 2) * dz)) =
          ((-1 : ℂ) ^ (m + 1) / (-1 : ℂ) ^ (m + l + 2)) * (s1 * c1) * (rj * rk / dz) := by
        rw [div_eq_mul_inv (_ * _ * _ * _), mul_inv, div_eq_mul_inv ((-1 : ℂ) ^ _),
          div_eq_mul_inv (rj * rk)]
        ring
      rw [h1, hsign, hchoose_c]
      ring
    have hconj := congrArg (starRingEnd ℂ) hinner
    simpa only [map_mul, Complex.conj_ofReal] using hconj

/-- Exact norm-squared upper bound comparing `R_entry` to `hlEntry (m + 2) (l + 2)`. -/
private lemma R_entry_norm_sq_le_hlEntry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {k j : { i : Fin n // i ∈ A }} (hkj : k.1 ≠ j.1) (l m : ℕ) :
    ‖R_entry D A ((k, l), (j, m))‖ ^ 2 ≤
      (dist (D.center k.1) (D.center j.1) ^ 2 / (D.radius j.1 * D.radius k.1)) *
        ‖hlEntry (m + 2) (l + 2) (D.center k.1) (D.center j.1) (D.radius j.1) (D.radius k.1)‖ ^ 2 := by
  set rj := D.radius j.1 with hrj_def
  set rk := D.radius k.1 with hrk_def
  set d := dist (D.center k.1) (D.center j.1) with hd_def
  have hrj : 0 < rj := D.radius_pos j.1
  have hrk : 0 < rk := D.radius_pos k.1
  have hd_pos : 0 < d := by linarith [D.disjoint k.1 j.1 hkj]
  have hd_norm : ‖D.center k.1 - D.center j.1‖ = d := (dist_eq_norm _ _).symm
  have hl_pos : (0 : ℝ) < (l + 1 : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
  have hnorm_R : ‖R_entry D A ((k, l), (j, m))‖ ^ 2 =
      ((l + 1 : ℝ) / (m + 1 : ℝ)) * (Nat.choose (m + l + 1) (l + 1) : ℝ) ^ 2 *
        (rj ^ (2 * (m + 1)) * rk ^ (2 * (l + 1)) / d ^ (2 * (m + l + 2))) := by
    simp only [R_entry, hkj, ↓reduceIte, norm_mul, RCLike.norm_conj, norm_div, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, Complex.norm_real, Complex.norm_natCast,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), hd_norm]
    rw [← hrj_def, ← hrk_def, Real.norm_of_nonneg hrj.le, Real.norm_of_nonneg hrk.le,
      mul_pow, Real.sq_sqrt (div_nonneg hl_pos.le hm_pos.le), div_pow, mul_pow, mul_pow,
      ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m + 1) 2, mul_comm (l + 1) 2,
      mul_comm (m + l + 2) 2]
    ring
  have hchoose_bound :
      ((l + 1 : ℝ) / (m + 1 : ℝ)) * (Nat.choose (m + l + 1) (l + 1) : ℝ) ^ 2 ≤
        (Nat.choose ((m + 1) + (l + 1)) (l + 1) : ℝ) ^ 2 := by
    have hnat : (l + 1 : ℝ) * (Nat.choose (m + l + 1) (l + 1) : ℝ) =
        (m + 1 : ℝ) * (Nat.choose (m + l + 1) (m + 1) : ℝ) := by
      exact_mod_cast choose_mul_succ_symm m l
    have hprod :
        ((l + 1 : ℝ) / (m + 1 : ℝ)) * (Nat.choose (m + l + 1) (l + 1) : ℝ) ^ 2 =
          (Nat.choose (m + l + 1) (m + 1) : ℝ) * (Nat.choose (m + l + 1) (l + 1) : ℝ) := by
      have hm_ne : (m + 1 : ℝ) ≠ 0 := hm_pos.ne'
      field_simp [hm_ne]
      nlinarith [hnat]
    rw [hprod]
    have hsym : Nat.choose (m + l + 1) (m + 1) = Nat.choose (m + l + 1) l := by
      have h := Nat.choose_symm (show m + 1 ≤ m + l + 1 by omega)
      rw [show m + l + 1 - (m + 1) = l by omega] at h
      exact h.symm
    have hpascal : Nat.choose ((m + 1) + (l + 1)) (l + 1) =
        Nat.choose (m + l + 1) l + Nat.choose (m + l + 1) (l + 1) := by
      rw [show (m + 1) + (l + 1) = (m + l + 1) + 1 by omega]
      exact Nat.choose_succ_succ (m + l + 1) l
    have hle1 : (Nat.choose (m + l + 1) (m + 1) : ℝ) ≤
        (Nat.choose ((m + 1) + (l + 1)) (l + 1) : ℝ) := by
      rw [hsym, hpascal]
      exact_mod_cast Nat.le_add_right _ _
    have hle2 : (Nat.choose (m + l + 1) (l + 1) : ℝ) ≤
        (Nat.choose ((m + 1) + (l + 1)) (l + 1) : ℝ) := by
      rw [hpascal]
      exact_mod_cast Nat.le_add_left _ _
    rw [sq]
    exact mul_le_mul hle1 hle2 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hhl := hlEntry_norm_sq (m + 1) (l + 1) (D.center k.1) (D.center j.1) hrj hrk
  have hhl_rhs :
      (d ^ 2 / (rj * rk)) *
        ‖hlEntry (m + 2) (l + 2) (D.center k.1) (D.center j.1) rj rk‖ ^ 2 =
      (Nat.choose ((m + 1) + (l + 1)) (l + 1) : ℝ) ^ 2 *
        (rj ^ (2 * (m + 1)) * rk ^ (2 * (l + 1)) / d ^ (2 * (m + l + 2))) := by
    rw [hhl, ← hd_def]
    have hrj_ne : rj ≠ 0 := hrj.ne'
    have hrk_ne : rk ≠ 0 := hrk.ne'
    have hd_ne : d ≠ 0 := hd_pos.ne'
    simp only [div_pow]
    rw [show 2 * (m + l + 2) = 2 * (m + 1) + 2 * (l + 1) by omega, pow_add]
    field_simp [hrj_ne, hrk_ne, hd_ne]
  rw [hnorm_R, hhl_rhs]
  exact mul_le_mul_of_nonneg_right hchoose_bound (by positivity)

private def rIdxProdEquiv (n : ℕ) (A : Finset (Fin n)) :
    ({ k : Fin n // k ∈ A } × { j : Fin n // j ∈ A }) × (ℕ × ℕ) ≃
      DiskIdx n A × DiskIdx n A where
  toFun := fun ((k, j), (l, m)) => ((k, l), (j, m))
  invFun := fun ((k, l), (j, m)) => ((k, j), (l, m))
  left_inv := fun ((_, _), (_, _)) => rfl
  right_inv := fun ((_, _), (_, _)) => rfl

/-- `R_entry D A` is Hilbert–Schmidt (square-summable on `DiskIdx n A × DiskIdx n A`). -/
theorem R_entry_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Summable (fun p : DiskIdx n A × DiskIdx n A => ‖R_entry D A p‖ ^ 2) := by
  rw [← (rIdxProdEquiv n A).summable_iff]
  have hfiber : ∀ kj : { k : Fin n // k ∈ A } × { j : Fin n // j ∈ A },
      Summable (fun lm : ℕ × ℕ => ‖R_entry D A (rIdxProdEquiv n A (kj, lm))‖ ^ 2) := by
    rintro ⟨k, j⟩
    by_cases hkj : k.1 = j.1
    · have hzero : (fun lm : ℕ × ℕ => ‖R_entry D A (rIdxProdEquiv n A ((k, j), lm))‖ ^ 2) =
          fun _ => (0 : ℝ) := by
        funext lm; simp [rIdxProdEquiv, R_entry, hkj]
      rw [hzero]
      exact summable_zero
    · have hsep : D.radius j.1 + D.radius k.1 < dist (D.center k.1) (D.center j.1) := by
        rw [add_comm]
        exact D.disjoint k.1 j.1 hkj
      have hhl_sum := (hlEntry_sq_summable_and_le (D.radius_pos j.1) (D.radius_pos k.1) hsep).1
      have hshift : Summable (fun lm : ℕ × ℕ =>
          ‖hlEntry (lm.2 + 2) (lm.1 + 2) (D.center k.1) (D.center j.1)
            (D.radius j.1) (D.radius k.1)‖ ^ 2) := by
        have hinj : Function.Injective (fun lm : ℕ × ℕ => (lm.2 + 1, lm.1 + 1)) := by
          rintro ⟨l₁, m₁⟩ ⟨l₂, m₂⟩ h
          simp only [Prod.mk.injEq, Nat.succ.injEq] at h
          exact Prod.ext h.2 h.1
        have hcomp : Summable ((fun kl : ℕ × ℕ =>
            ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center k.1) (D.center j.1)
              (D.radius j.1) (D.radius k.1)‖ ^ 2) ∘ (fun lm : ℕ × ℕ => (lm.2 + 1, lm.1 + 1))) :=
          hhl_sum.comp_injective hinj
        exact hcomp
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun lm => ?_)
        (hshift.mul_left (dist (D.center k.1) (D.center j.1) ^ 2 / (D.radius j.1 * D.radius k.1)))
      exact R_entry_norm_sq_le_hlEntry D A hkj lm.1 lm.2
  have hfin : ∀ s : Finset (({ k : Fin n // k ∈ A } × { j : Fin n // j ∈ A }) × (ℕ × ℕ)),
      ∑ p ∈ s, ‖R_entry D A (rIdxProdEquiv n A p)‖ ^ 2 ≤
        ∑ kj : { k : Fin n // k ∈ A } × { j : Fin n // j ∈ A },
          ∑' lm : ℕ × ℕ, ‖R_entry D A (rIdxProdEquiv n A (kj, lm))‖ ^ 2 := by
    intro s
    let s₂ : Finset (ℕ × ℕ) := s.image Prod.snd
    have hsub : s ⊆ Finset.univ ×ˢ s₂ := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩
    calc
      ∑ p ∈ s, ‖R_entry D A (rIdxProdEquiv n A p)‖ ^ 2
          ≤ ∑ p ∈ Finset.univ ×ˢ s₂, ‖R_entry D A (rIdxProdEquiv n A p)‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = ∑ kj, ∑ lm ∈ s₂, ‖R_entry D A (rIdxProdEquiv n A (kj, lm))‖ ^ 2 :=
            Finset.sum_product Finset.univ s₂ _
      _ ≤ ∑ kj, ∑' lm : ℕ × ℕ, ‖R_entry D A (rIdxProdEquiv n A (kj, lm))‖ ^ 2 :=
            Finset.sum_le_sum fun kj _ => (hfiber kj).sum_le_tsum s₂ (fun _ _ => sq_nonneg _)
  exact summable_of_sum_le (fun _ => sq_nonneg _) hfin

/-- The `ℂ`-linear Hilbert–Schmidt operator `R_lin D A` induced by `R_entry D A`. -/
def R_lin {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    DiskHilbert n A →L[ℂ] DiskHilbert n A :=
  hsOp (R_entry D A) (R_entry_hs D A)

lemma R_lin_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) (p : DiskIdx n A) :
    R_lin D A x p = ∑' q : DiskIdx n A, R_entry D A (p, q) * x q :=
  hsOp_apply (R_entry D A) (R_entry_hs D A) x p

/-- The anti-linear (`ℝ`-linear) weighted Dirichlet reflection operator `R_op D A : x ↦ R_lin (conj x)`. -/
def R_op {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    DiskHilbert n A →L[ℝ] DiskHilbert n A :=
  ((R_lin D A).restrictScalars ℝ).comp lp2ConjCLM

lemma R_op_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) (p : DiskIdx n A) :
    R_op D A x p = ∑' q : DiskIdx n A, R_entry D A (p, q) * starRingEnd ℂ (x q) :=
  R_lin_apply D A (lp2Conj x) p

lemma R_lin_adjoint_conj {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) :
    (R_lin D A).adjoint x = lp2Conj (R_op D A x) := by
  ext p
  rw [R_lin, hsOp_adjoint_apply, lp2Conj_apply, R_op_apply, conj_tsum]
  refine tsum_congr fun q => ?_
  rw [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, R_entry_symm]

/-- `R_op D A` is self-adjoint with respect to the real inner product `(⟪·, ·⟫_ℂ).re`. -/
theorem R_op_selfAdj {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x y : DiskHilbert n A) :
    (⟪R_op D A x, y⟫_ℂ).re = (⟪x, R_op D A y⟫_ℂ).re := by
  have h1 : ⟪x, R_op D A y⟫_ℂ = starRingEnd ℂ ⟪R_op D A x, y⟫_ℂ := by
    calc
      ⟪x, R_op D A y⟫_ℂ = ⟪x, R_lin D A (lp2Conj y)⟫_ℂ := rfl
      _ = ⟪(R_lin D A).adjoint x, lp2Conj y⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left (R_lin D A) (lp2Conj y) x).symm
      _ = ⟪lp2Conj (R_op D A x), lp2Conj y⟫_ℂ := by rw [R_lin_adjoint_conj]
      _ = starRingEnd ℂ ⟪R_op D A x, y⟫_ℂ := lp2_inner_lp2Conj_lp2Conj (R_op D A x) y
  rw [h1, Complex.conj_re]

/-- Finite-mode truncation of `R_entry D A` to modes `l < N, m < N`. -/
def R_entry_trunc {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (N : ℕ) :
    DiskIdx n A × DiskIdx n A → ℂ :=
  fun pq => if pq.1.2 < N ∧ pq.2.2 < N then R_entry D A pq else 0

lemma R_entry_trunc_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (N : ℕ) :
    Summable (fun p : DiskIdx n A × DiskIdx n A => ‖R_entry_trunc D A N p‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) (R_entry_hs D A)
  by_cases h : p.1.2 < N ∧ p.2.2 < N
  · simp [R_entry_trunc, h]
  · simp [R_entry_trunc, h]

/-- Finite-rank truncation operator `R_op_trunc D A N : DiskHilbert n A →L[ℝ] DiskHilbert n A`. -/
def R_op_trunc {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (N : ℕ) :
    DiskHilbert n A →L[ℝ] DiskHilbert n A :=
  ((hsOp (R_entry_trunc D A N) (R_entry_trunc_hs D A N)).restrictScalars ℝ).comp lp2ConjCLM

private lemma modeEmbed_memLp {n : ℕ} (A : Finset (Fin n)) (N : ℕ)
    (v : { k : Fin n // k ∈ A } × Fin N → ℂ) :
    Memℓp (fun p : DiskIdx n A => if h : p.2 < N then v (p.1, ⟨p.2, h⟩) else 0) 2 := by
  refine lp2_mem_iff_summable.mpr ?_
  let S : Finset (DiskIdx n A) := Finset.univ ×ˢ Finset.range N
  refine summable_of_ne_finset_zero (s := S) fun p hp => ?_
  have hge : ¬ p.2 < N := fun hlt =>
    hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hlt⟩)
  simp [hge]

private def modeEmbedLin {n : ℕ} (A : Finset (Fin n)) (N : ℕ) :
    ({ k : Fin n // k ∈ A } × Fin N → ℂ) →ₗ[ℝ] DiskHilbert n A where
  toFun v := ⟨fun p => if h : p.2 < N then v (p.1, ⟨p.2, h⟩) else 0, modeEmbed_memLp A N v⟩
  map_add' v w := by
    ext p
    change (if h : p.2 < N then v (p.1, ⟨p.2, h⟩) + w (p.1, ⟨p.2, h⟩) else 0) =
      (if h : p.2 < N then v (p.1, ⟨p.2, h⟩) else 0) +
        (if h : p.2 < N then w (p.1, ⟨p.2, h⟩) else 0)
    by_cases h : p.2 < N <;> simp [h]
  map_smul' c v := by
    ext p
    change (if h : p.2 < N then (c : ℂ) * v (p.1, ⟨p.2, h⟩) else 0) =
      (c : ℂ) * (if h : p.2 < N then v (p.1, ⟨p.2, h⟩) else 0)
    by_cases h : p.2 < N <;> simp [h]

private def modeEmbed {n : ℕ} (A : Finset (Fin n)) (N : ℕ) :
    ({ k : Fin n // k ∈ A } × Fin N → ℂ) →L[ℝ] DiskHilbert n A :=
  (modeEmbedLin A N).mkContinuous
    (Real.sqrt (Fintype.card ({ k : Fin n // k ∈ A } × Fin N))) (fun v => by
      have hsq : ‖modeEmbedLin A N v‖ ^ 2 ≤
          (Fintype.card ({ k : Fin n // k ∈ A } × Fin N) : ℝ) * ‖v‖ ^ 2 := by
        rw [lp2_norm_sq_eq_tsum']
        let S : Finset (DiskIdx n A) := Finset.univ ×ˢ Finset.range N
        have htsum : (∑' p : DiskIdx n A, ‖modeEmbedLin A N v p‖ ^ 2) =
            ∑ p ∈ S, ‖modeEmbedLin A N v p‖ ^ 2 := by
          refine tsum_eq_sum fun p hp => ?_
          have hge : ¬ p.2 < N := fun hlt =>
            hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr hlt⟩)
          change ‖if h : p.2 < N then v (p.1, ⟨p.2, h⟩) else 0‖ ^ 2 = 0
          simp [hge]
        rw [htsum]
        calc
          ∑ p ∈ S, ‖modeEmbedLin A N v p‖ ^ 2
              ≤ ∑ _p ∈ S, ‖v‖ ^ 2 := by
                refine Finset.sum_le_sum fun p hp => ?_
                have hlt : p.2 < N := Finset.mem_range.mp (Finset.mem_product.mp hp).2
                change ‖if h : p.2 < N then v (p.1, ⟨p.2, h⟩) else 0‖ ^ 2 ≤ ‖v‖ ^ 2
                simp only [hlt, ↓reduceDIte]
                exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm v _) 2
          _ = (S.card : ℝ) * ‖v‖ ^ 2 := by simp
          _ = (Fintype.card ({ k : Fin n // k ∈ A } × Fin N) : ℝ) * ‖v‖ ^ 2 := by
                simp [S, Finset.card_product, Fintype.card_prod]
      have hrhs : 0 ≤ Real.sqrt (Fintype.card ({ k : Fin n // k ∈ A } × Fin N)) * ‖v‖ :=
        mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
      have hsq' : ‖modeEmbedLin A N v‖ ^ 2 ≤
          (Real.sqrt (Fintype.card ({ k : Fin n // k ∈ A } × Fin N)) * ‖v‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact hsq
      nlinarith [norm_nonneg (modeEmbedLin A N v)])

lemma R_op_trunc_range_finiteDimensional {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (N : ℕ) :
    FiniteDimensional ℝ (LinearMap.range (R_op_trunc D A N).toLinearMap) := by
  have hle : LinearMap.range (R_op_trunc D A N).toLinearMap ≤
      LinearMap.range (modeEmbed A N).toLinearMap := by
    rintro _ ⟨x, rfl⟩
    refine ⟨fun p => R_op_trunc D A N x (p.1, p.2.1), ?_⟩
    ext ⟨k, l⟩
    change (if h : l < N then R_op_trunc D A N x (k, l) else 0) = R_op_trunc D A N x (k, l)
    by_cases h : l < N
    · simp [h]
    · simp only [h, ↓reduceDIte]
      change (0 : ℂ) = ∑' q : DiskIdx n A, R_entry_trunc D A N ((k, l), q) * starRingEnd ℂ (x q)
      have hz : (∑' q : DiskIdx n A, R_entry_trunc D A N ((k, l), q) * starRingEnd ℂ (x q)) =
          ∑' _ : DiskIdx n A, (0 : ℂ) :=
        tsum_congr fun q => by simp [R_entry_trunc, h]
      rw [hz, tsum_zero]
  have : FiniteDimensional ℝ ({ k : Fin n // k ∈ A } × Fin N → ℂ) := Module.Finite.pi
  have : FiniteDimensional ℝ (LinearMap.range (modeEmbed A N).toLinearMap) :=
    LinearMap.finiteDimensional_range (modeEmbed A N).toLinearMap
  exact Submodule.finiteDimensional_of_le hle

/-- Norm-limit compact approximation of `R_op D A` by the finite-rank operators `R_op_trunc D A N`. -/
theorem R_op_compact_approx {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    (∀ N : ℕ, FiniteDimensional ℝ (LinearMap.range (R_op_trunc D A N).toLinearMap)) ∧
    Tendsto (fun N : ℕ => ‖R_op D A - R_op_trunc D A N‖) atTop (𝓝 0) := by
  refine ⟨fun N => R_op_trunc_range_finiteDimensional D A N, ?_⟩
  have hbound : ∀ N : ℕ, ‖R_op D A - R_op_trunc D A N‖ ≤
      Real.sqrt (∑' pq : DiskIdx n A × DiskIdx n A,
        ‖R_entry D A pq - R_entry_trunc D A N pq‖ ^ 2) := by
    intro N
    set G : DiskIdx n A × DiskIdx n A → ℂ := fun pq => R_entry D A pq - R_entry_trunc D A N pq
    have hG : Summable (fun pq => ‖G pq‖ ^ 2) := hs_sub_summable (R_entry_hs D A) (R_entry_trunc_hs D A N)
    have hsub : R_op D A - R_op_trunc D A N = ((hsOp G hG).restrictScalars ℝ).comp lp2ConjCLM := by
      ext x p
      have hsub_op := hsOp_sub (R_entry_hs D A) (R_entry_trunc_hs D A N)
      have happ : (hsOp (R_entry D A) (R_entry_hs D A) -
            hsOp (R_entry_trunc D A N) (R_entry_trunc_hs D A N)) (lp2Conj x) =
          hsOp G hG (lp2Conj x) := by rw [hsub_op]
      have hp := congrArg (fun v : DiskHilbert n A => v p) happ
      simpa [R_op, R_lin, R_op_trunc] using hp
    rw [hsub]
    calc
      ‖((hsOp G hG).restrictScalars ℝ).comp lp2ConjCLM‖
          ≤ ‖(hsOp G hG).restrictScalars ℝ‖ * ‖(lp2ConjCLM (ι := DiskIdx n A))‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖hsOp G hG‖ * 1 := by
            refine mul_le_mul ?_ lp2ConjCLM_norm_le (norm_nonneg _) (norm_nonneg _)
            exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg (hsOp G hG))
              (fun x => ContinuousLinearMap.le_opNorm (hsOp G hG) x)
      _ = ‖hsOp G hG‖ := mul_one _
      _ ≤ Real.sqrt (∑' pq, ‖G pq‖ ^ 2) := hsOp_norm_le G hG
  have htail : Tendsto (fun N : ℕ =>
      ∑' pq : DiskIdx n A × DiskIdx n A, ‖R_entry D A pq - R_entry_trunc D A N pq‖ ^ 2)
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hhs := R_entry_hs D A
    have hhasSum : Tendsto (fun s : Finset (DiskIdx n A × DiskIdx n A) =>
        ∑ pq ∈ s, ‖R_entry D A pq‖ ^ 2) atTop (𝓝 (∑' pq, ‖R_entry D A pq‖ ^ 2)) :=
      hhs.hasSum
    rw [Metric.tendsto_atTop] at hhasSum
    obtain ⟨S, hS⟩ := hhasSum ε hε
    let N₀ : ℕ := S.sup (fun pq => max pq.1.2 pq.2.2) + 1
    refine ⟨N₀, fun N hN => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have htsum_nn : 0 ≤ ∑' pq, ‖R_entry D A pq - R_entry_trunc D A N pq‖ ^ 2 :=
      tsum_nonneg fun _ => sq_nonneg _
    rw [abs_of_nonneg htsum_nn]
    let F : Finset (DiskIdx n A × DiskIdx n A) :=
      (Finset.univ ×ˢ Finset.range N) ×ˢ (Finset.univ ×ˢ Finset.range N)
    have hSF : S ⊆ F := by
      intro pq hpq
      have hle : max pq.1.2 pq.2.2 ≤ S.sup (fun pq => max pq.1.2 pq.2.2) :=
        Finset.le_sup (f := fun pq : DiskIdx n A × DiskIdx n A => max pq.1.2 pq.2.2) hpq
      have h1 : pq.1.2 < N := by omega
      have h2 : pq.2.2 < N := by omega
      exact Finset.mem_product.mpr
        ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr h1⟩,
         Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr h2⟩⟩
    have hF_dist := hS F hSF
    rw [Real.dist_eq] at hF_dist
    have hF_le : ∑ pq ∈ F, ‖R_entry D A pq‖ ^ 2 ≤ ∑' pq, ‖R_entry D A pq‖ ^ 2 :=
      hhs.sum_le_tsum F (fun _ _ => sq_nonneg _)
    have hdiff_lt : (∑' pq, ‖R_entry D A pq‖ ^ 2) - ∑ pq ∈ F, ‖R_entry D A pq‖ ^ 2 < ε := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hF_le)] at hF_dist
      exact hF_dist
    have heq_tail :
        (∑' pq, ‖R_entry D A pq - R_entry_trunc D A N pq‖ ^ 2) =
          (∑' pq, ‖R_entry D A pq‖ ^ 2) - ∑ pq ∈ F, ‖R_entry D A pq‖ ^ 2 := by
      have hsplit : (∑' pq, ‖R_entry D A pq‖ ^ 2) =
          (∑ pq ∈ F, ‖R_entry D A pq‖ ^ 2) +
            ∑' pq, ‖R_entry D A pq - R_entry_trunc D A N pq‖ ^ 2 := by
        have hF_eq : ∑ pq ∈ F, ‖R_entry D A pq‖ ^ 2 = ∑' pq, ‖R_entry_trunc D A N pq‖ ^ 2 := by
          rw [tsum_eq_sum (s := F)]
          · refine Finset.sum_congr rfl fun pq hpq => ?_
            have h1 : pq.1.2 < N :=
              Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hpq).1).2
            have h2 : pq.2.2 < N :=
              Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_product.mp hpq).2).2
            simp [R_entry_trunc, h1, h2]
          · intro pq hpq
            have hnot : ¬ (pq.1.2 < N ∧ pq.2.2 < N) := by
              rintro ⟨h1, h2⟩
              exact hpq (Finset.mem_product.mpr
                ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr h1⟩,
                 Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr h2⟩⟩)
            simp [R_entry_trunc, hnot]
        rw [hF_eq, ← (R_entry_trunc_hs D A N).tsum_add
          (hs_sub_summable (R_entry_hs D A) (R_entry_trunc_hs D A N))]
        refine tsum_congr fun pq => ?_
        by_cases h : pq.1.2 < N ∧ pq.2.2 < N <;> simp [R_entry_trunc, h]
      linarith
    rw [heq_tail]
    exact hdiff_lt
  have hsqrt : Tendsto (fun N : ℕ =>
      Real.sqrt (∑' pq : DiskIdx n A × DiskIdx n A,
        ‖R_entry D A pq - R_entry_trunc D A N pq‖ ^ 2)) atTop (𝓝 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp htail
    simpa [Real.sqrt_zero, Function.comp_def] using hcomp
  exact squeeze_zero (fun _ => norm_nonneg _) hbound hsqrt

/-- Compactness of `closure (R_op D A '' closedBall 0 1)`. -/
lemma R_op_isCompact_image_closedBall {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    IsCompact (closure (R_op D A '' closedBall (0 : DiskHilbert n A) 1)) := by
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨hfin, htend⟩ := R_op_compact_approx D A
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (ε / 3) (by positivity)
  have hnorm_diff : ‖R_op D A - R_op_trunc D A N‖ < ε / 3 := by
    have h := hN N le_rfl
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at h
  let V : Submodule ℝ (DiskHilbert n A) := LinearMap.range (R_op_trunc D A N).toLinearMap
  have : FiniteDimensional ℝ V := hfin N
  have hsub_V : R_op_trunc D A N '' closedBall (0 : DiskHilbert n A) 1 ⊆
      (V : Set (DiskHilbert n A)) ∩ closedBall 0 (‖R_op_trunc D A N‖) := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨⟨x, rfl⟩, ?_⟩
    rw [mem_closedBall, dist_zero_right] at hx ⊢
    calc
      ‖R_op_trunc D A N x‖ ≤ ‖R_op_trunc D A N‖ * ‖x‖ := ContinuousLinearMap.le_opNorm _ x
      _ ≤ ‖R_op_trunc D A N‖ * 1 := mul_le_mul_of_nonneg_left hx (norm_nonneg _)
      _ = ‖R_op_trunc D A N‖ := mul_one _
  have hcomp_V : IsCompact ((V : Set (DiskHilbert n A)) ∩ closedBall 0 (‖R_op_trunc D A N‖)) := by
    have hcomp_sub : IsCompact (closedBall (0 : V) (‖R_op_trunc D A N‖)) :=
      isCompact_closedBall _ _
    have himg : ((Subtype.val : V → DiskHilbert n A) '' closedBall (0 : V) (‖R_op_trunc D A N‖)) =
        (V : Set (DiskHilbert n A)) ∩ closedBall 0 (‖R_op_trunc D A N‖) := by
      ext y
      simp only [Set.mem_image, mem_closedBall, dist_zero_right, Set.mem_inter_iff,
        SetLike.mem_coe]
      constructor
      · rintro ⟨⟨v, hv⟩, hvn, rfl⟩
        exact ⟨hv, hvn⟩
      · rintro ⟨hy, hyn⟩
        exact ⟨⟨y, hy⟩, hyn, rfl⟩
    rw [← himg]
    exact hcomp_sub.image continuous_subtype_val
  have htb_N : TotallyBounded (R_op_trunc D A N '' closedBall (0 : DiskHilbert n A) 1) :=
    hcomp_V.totallyBounded.subset hsub_V
  rw [Metric.totallyBounded_iff] at htb_N
  obtain ⟨t, ht_fin, ht_cov⟩ := htb_N (ε / 3) (by positivity)
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx_norm : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
  have hmem : R_op_trunc D A N x ∈ ⋃ y ∈ t, ball y (ε / 3) := ht_cov ⟨x, hx, rfl⟩
  simp only [Set.mem_iUnion, mem_ball, exists_prop] at hmem ⊢
  obtain ⟨y, hy, hdist⟩ := hmem
  refine ⟨y, hy, ?_⟩
  calc
    dist (R_op D A x) y ≤ dist (R_op D A x) (R_op_trunc D A N x) + dist (R_op_trunc D A N x) y :=
      dist_triangle _ _ _
    _ = ‖(R_op D A - R_op_trunc D A N) x‖ + dist (R_op_trunc D A N x) y := by
      rw [dist_eq_norm, sub_apply]
    _ ≤ ‖R_op D A - R_op_trunc D A N‖ * ‖x‖ + dist (R_op_trunc D A N x) y := by
      gcongr; exact ContinuousLinearMap.le_opNorm _ x
    _ ≤ ‖R_op D A - R_op_trunc D A N‖ * 1 + dist (R_op_trunc D A N x) y := by
      gcongr
    _ < ε / 3 + ε / 3 := by linarith
    _ < ε := by linarith

end ReflectionOperator


/-!
## Section 3: Harmonic Potentials, Bootstrap, Boundary Constancy, Circle Average,
## Strong Maximum Principle, Zero-Kernel, and Fredholm Invertibility
-/

section HarmonicPotentialAndFredholm

/-- Dilated disk family with radii `ρ * D.radius j` whenever `ρ > 0` preserves strict separation. -/
def dilateDiskFamily {n : ℕ} (D : DiskFamily n) (ρ : ℝ) (hρ : 0 < ρ)
    (hsep : ∀ i j : Fin n, i ≠ j →
      ρ * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    DiskFamily n where
  center := D.center
  radius j := ρ * D.radius j
  radius_pos j := mul_pos hρ (D.radius_pos j)
  disjoint i j hij := by
    have := hsep i j hij
    linarith

lemma R_entry_dilate {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ i j : Fin n, i ≠ j →
      ρ * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (p q : DiskIdx n A) :
    R_entry (dilateDiskFamily D ρ hρ hsep) A (p, q) =
      ((ρ ^ (q.2 + p.2 + 2) : ℝ) : ℂ) * R_entry D A (p, q) := by
  rcases p with ⟨k, l⟩
  rcases q with ⟨j, m⟩
  simp only [R_entry, dilateDiskFamily]
  by_cases hkj : k.1 = j.1
  · simp [hkj]
  · rw [ite_eq_right_iff.mpr (fun h => (hkj h).elim), ite_eq_right_iff.mpr (fun h => (hkj h).elim)]
    have hmul :
        ((ρ * D.radius j.1 : ℝ) : ℂ) ^ (m + 1) * ((ρ * D.radius k.1 : ℝ) : ℂ) ^ (l + 1) =
          ((ρ ^ (m + l + 2) : ℝ) : ℂ) *
            ((D.radius j.1 : ℂ) ^ (m + 1) * (D.radius k.1 : ℂ) ^ (l + 1)) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_pow]
      rw [show m + l + 2 = (m + 1) + (l + 1) by omega, pow_add]
      ring
    have hconj_rho : starRingEnd ℂ ((ρ ^ (m + l + 2) : ℝ) : ℂ) = ((ρ ^ (m + l + 2) : ℝ) : ℂ) :=
      Complex.conj_ofReal _
    calc
      ((Real.sqrt ((l + 1 : ℝ) / (m + 1 : ℝ)) : ℝ) : ℂ) *
          starRingEnd ℂ ((-1 : ℂ) ^ (l + 1) * (Nat.choose (m + l + 1) (l + 1) : ℂ) *
            ((ρ * D.radius j.1 : ℝ) : ℂ) ^ (m + 1) * ((ρ * D.radius k.1 : ℝ) : ℂ) ^ (l + 1) /
            (D.center k.1 - D.center j.1) ^ (m + l + 2))
          = ((Real.sqrt ((l + 1 : ℝ) / (m + 1 : ℝ)) : ℝ) : ℂ) *
              starRingEnd ℂ (((ρ ^ (m + l + 2) : ℝ) : ℂ) *
                ((-1 : ℂ) ^ (l + 1) * (Nat.choose (m + l + 1) (l + 1) : ℂ) *
                  ((D.radius j.1 : ℂ) ^ (m + 1)) * ((D.radius k.1 : ℂ) ^ (l + 1)) /
                  (D.center k.1 - D.center j.1) ^ (m + l + 2))) := by
            congr 2
            rw [mul_assoc (_ * _), hmul]
            ring
      _ = ((ρ ^ (m + l + 2) : ℝ) : ℂ) *
            (((Real.sqrt ((l + 1 : ℝ) / (m + 1 : ℝ)) : ℝ) : ℂ) *
              starRingEnd ℂ ((-1 : ℂ) ^ (l + 1) * (Nat.choose (m + l + 1) (l + 1) : ℂ) *
                ((D.radius j.1 : ℂ) ^ (m + 1)) * ((D.radius k.1 : ℂ) ^ (l + 1)) /
                (D.center k.1 - D.center j.1) ^ (m + l + 2))) := by
            rw [map_mul, hconj_rho]
            ring

/-- Contractive diagonal mode-scaling operator `S_{ρ⁻¹} : x (j, m) ↦ ρ^{-(m+1)} x (j, m)`
for `1 ≤ ρ`. -/
private lemma diagScaleInv_memLp {n : ℕ} {A : Finset (Fin n)} {ρ : ℝ} (hρ : 1 ≤ ρ)
    (x : DiskHilbert n A) :
    Memℓp (fun p : DiskIdx n A => ((ρ⁻¹ ^ (p.2 + 1) : ℝ) : ℂ) * x p) 2 := by
  refine lp2_mem_iff_summable.mpr ?_
  have hinv0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr (by linarith)
  have hinv1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
    (lp2_summable_norm_sq' x)
  have hpow : ρ⁻¹ ^ (p.2 + 1) ≤ 1 := pow_le_one₀ hinv0 hinv1
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hinv0 _)]
  have hle : ρ⁻¹ ^ (p.2 + 1) * ‖x p‖ ≤ 1 * ‖x p‖ :=
    mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
  rw [one_mul] at hle
  exact pow_le_pow_left₀ (by positivity) hle 2

private def diagScaleInvLin {n : ℕ} (A : Finset (Fin n)) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    DiskHilbert n A →ₗ[ℝ] DiskHilbert n A where
  toFun x := ⟨fun p => ((ρ⁻¹ ^ (p.2 + 1) : ℝ) : ℂ) * x p, diagScaleInv_memLp hρ x⟩
  map_add' x y := by ext p; change _ * (x p + y p) = _ * x p + _ * y p; ring
  map_smul' c x := by ext p; change _ * ((c : ℂ) * x p) = (c : ℂ) * (_ * x p); ring

def diagScaleInvOp {n : ℕ} (A : Finset (Fin n)) (ρ : ℝ) (hρ : 1 ≤ ρ) :
    DiskHilbert n A →L[ℝ] DiskHilbert n A :=
  (diagScaleInvLin A ρ hρ).mkContinuous 1 (fun x => by
    rw [one_mul]
    have hinv0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr (by linarith)
    have hinv1 : ρ⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hρ
    have hsq : ‖diagScaleInvLin A ρ hρ x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
      rw [lp2_norm_sq_eq_tsum', lp2_norm_sq_eq_tsum']
      refine Summable.tsum_le_tsum (fun p => ?_) (lp2_summable_norm_sq' (diagScaleInvLin A ρ hρ x))
        (lp2_summable_norm_sq' x)
      change ‖((ρ⁻¹ ^ (p.2 + 1) : ℝ) : ℂ) * x p‖ ^ 2 ≤ ‖x p‖ ^ 2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hinv0 _)]
      have hle : ρ⁻¹ ^ (p.2 + 1) * ‖x p‖ ≤ 1 * ‖x p‖ :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hinv0 hinv1) (norm_nonneg _)
      rw [one_mul] at hle
      exact pow_le_pow_left₀ (by positivity) hle 2
    nlinarith [norm_nonneg (diagScaleInvLin A ρ hρ x), norm_nonneg x])

@[simp]
lemma diagScaleInvOp_apply {n : ℕ} (A : Finset (Fin n)) (ρ : ℝ) (hρ : 1 ≤ ρ)
    (x : DiskHilbert n A) (p : DiskIdx n A) :
    diagScaleInvOp A ρ hρ x p = ((ρ⁻¹ ^ (p.2 + 1) : ℝ) : ℂ) * x p := rfl

/-- Right-hand side entry for the harmonic boundary-constancy integral equation. -/
def rhs_harm_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a : { j : Fin n // j ∈ A } → ℝ) : DiskIdx n A → ℂ
  | (k, l) =>
    -∑ j : { j : Fin n // j ∈ A },
      if j.1 = k.1 then 0
      else (a j : ℂ) * ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ) *
        starRingEnd ℂ ((((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) *
          ((D.radius k.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (l + 1))

/-- Simplified algebraic form of `rhs_harm_entry` using `z_k - z_j = -(z_j - z_k)`. -/
lemma rhs_harm_entry_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a : { j : Fin n // j ∈ A } → ℝ) (k : { j : Fin n // j ∈ A }) (l : ℕ) :
    rhs_harm_entry D A a (k, l) =
      ∑ j : { j : Fin n // j ∈ A },
        if j.1 = k.1 then 0
        else ((a j : ℂ) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
          starRingEnd ℂ (((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1)) := by
  simp only [rhs_harm_entry, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjk : j.1 = k.1
  · simp [hjk]
  · simp only [hjk, ↓reduceIte]
    have hl_pos : (0 : ℝ) < (l + 1 : ℝ) := by positivity
    have hsq_ne : ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hl_pos).ne'
    have hsq_sq : ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ) ^ 2 = ((l + 1 : ℝ) : ℂ) := by
      exact_mod_cast Real.sq_sqrt hl_pos.le
    have hsub : D.center k.1 - D.center j.1 = -(D.center j.1 - D.center k.1) := by ring
    have hpow : ((D.radius k.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (l + 1) =
        (-1 : ℂ) ^ (l + 1) * ((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1) := by
      rw [hsub, div_neg, neg_eq_neg_one_mul, mul_pow]
    have hsign : (-1 : ℂ) ^ l * (-1 : ℂ) ^ (l + 1) = -1 := by
      rw [← pow_add, show l + (l + 1) = 2 * l + 1 by omega, pow_succ, pow_mul]
      norm_num
    rw [hpow]
    have hinside :
        (((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) *
          ((-1 : ℂ) ^ (l + 1) * ((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1)) =
        -((((l + 1 : ℝ) : ℂ)⁻¹) *
          ((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1)) := by
      calc
        (((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) *
            ((-1 : ℂ) ^ (l + 1) * ((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1))
            = (((-1 : ℂ) ^ l * (-1 : ℂ) ^ (l + 1)) * (((l + 1 : ℝ) : ℂ)⁻¹)) *
              ((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1) := by
              rw [div_eq_mul_inv]; ring
        _ = -((((l + 1 : ℝ) : ℂ)⁻¹) *
              ((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1)) := by
              rw [hsign]; ring
    rw [hinside, map_neg, map_mul, map_inv₀, Complex.conj_ofReal]
    rw [← hsq_sq]
    field_simp [hsq_ne]

lemma rhs_harm_entry_dilate {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a : { j : Fin n // j ∈ A } → ℝ) {ρ : ℝ} (hρ : 0 < ρ)
    (hsep : ∀ i j : Fin n, i ≠ j →
      ρ * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (p : DiskIdx n A) :
    rhs_harm_entry (dilateDiskFamily D ρ hρ hsep) A a p =
      ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * rhs_harm_entry D A a p := by
  rcases p with ⟨k, l⟩
  rw [rhs_harm_entry_eq, rhs_harm_entry_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjk : j.1 = k.1
  · simp [hjk]
  · simp only [hjk, ↓reduceIte, dilateDiskFamily]
    have hpow : (((ρ * D.radius k.1 : ℝ) : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1) =
        ((ρ ^ (l + 1) : ℝ) : ℂ) * ((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1) := by
      simp only [Complex.ofReal_mul, Complex.ofReal_pow, mul_div_assoc, mul_pow]
    rw [hpow, map_mul, Complex.conj_ofReal]
    ring

lemma rhs_harm_entry_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a : { j : Fin n // j ∈ A } → ℝ) :
    Memℓp (rhs_harm_entry D A a) 2 := by
  refine lp2_mem_iff_summable.mpr ?_
  have hfiber : ∀ k : { j : Fin n // j ∈ A },
      Summable (fun l : ℕ => ‖rhs_harm_entry D A a (k, l)‖ ^ 2) := by
    intro k
    have hterm : ∀ j : { j : Fin n // j ∈ A },
        Summable (fun l : ℕ =>
          ‖if j.1 = k.1 then (0 : ℂ)
           else ((a j : ℂ) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
             starRingEnd ℂ (((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1))‖ ^ 2) := by
      intro j
      by_cases hjk : j.1 = k.1
      · simp [hjk]
      · simp only [hjk, ↓reduceIte]
        have hrk : 0 < D.radius k.1 := D.radius_pos k.1
        have hd : D.radius k.1 < dist (D.center j.1) (D.center k.1) := by
          have hsep := D.disjoint j.1 k.1 hjk
          linarith [D.radius_pos j.1]
        have hd_pos : 0 < dist (D.center j.1) (D.center k.1) := lt_trans hrk hd
        set q : ℝ := (D.radius k.1 / dist (D.center j.1) (D.center k.1)) ^ 2
        have hq0 : 0 ≤ q := sq_nonneg _
        have hq1 : q < 1 := by
          have h1 : D.radius k.1 / dist (D.center j.1) (D.center k.1) < 1 :=
            (div_lt_one hd_pos).mpr hd
          have h0 : 0 ≤ D.radius k.1 / dist (D.center j.1) (D.center k.1) :=
            div_nonneg hrk.le hd_pos.le
          nlinarith
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun l => ?_)
          ((summable_geometric_of_lt_one hq0 hq1).mul_left (|a j| ^ 2))
        have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (l + 1 : ℝ) := by
          calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
            _ ≤ Real.sqrt (l + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) l])
        rw [norm_mul, norm_div, RCLike.norm_conj, norm_pow, norm_div, Complex.norm_real,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hrk.le,
          ← dist_eq_norm]
        have hdiv_le : |a j| / Real.sqrt (l + 1 : ℝ) ≤ |a j| :=
          div_le_self (abs_nonneg _) hsq_ge1
        have hpow_le : (D.radius k.1 / dist (D.center j.1) (D.center k.1)) ^ (l + 1) ≤
            (D.radius k.1 / dist (D.center j.1) (D.center k.1)) ^ l := by
          rw [pow_succ]
          exact mul_le_of_le_one_right (pow_nonneg (div_nonneg hrk.le hd_pos.le) _)
            ((div_lt_one hd_pos).mpr hd).le
        have hprod :
            (|a j| / Real.sqrt (l + 1 : ℝ)) *
              (D.radius k.1 / dist (D.center j.1) (D.center k.1)) ^ (l + 1) ≤
            |a j| * (D.radius k.1 / dist (D.center j.1) (D.center k.1)) ^ l :=
          mul_le_mul hdiv_le hpow_le (pow_nonneg (div_nonneg hrk.le hd_pos.le) _) (abs_nonneg _)
        calc
          ((|a j| / Real.sqrt (l + 1 : ℝ)) *
              (D.radius k.1 / dist (D.center j.1) (D.center k.1)) ^ (l + 1)) ^ 2
              ≤ (|a j| * (D.radius k.1 / dist (D.center j.1) (D.center k.1)) ^ l) ^ 2 :=
                pow_le_pow_left₀ (by positivity) hprod 2
          _ = |a j| ^ 2 * q ^ l := by
                rw [mul_pow, ← pow_mul, mul_comm l 2, pow_mul]
    have hsum_dom : Summable (fun l : ℕ =>
        (Fintype.card { j : Fin n // j ∈ A } : ℝ) *
          ∑ j : { j : Fin n // j ∈ A },
            ‖if j.1 = k.1 then (0 : ℂ)
             else ((a j : ℂ) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
               starRingEnd ℂ (((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1))‖ ^ 2) :=
      (summable_sum fun j _ => hterm j).mul_left _
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun l => ?_) hsum_dom
    rw [rhs_harm_entry_eq]
    have htri : ‖∑ j : { j : Fin n // j ∈ A },
        (if j.1 = k.1 then (0 : ℂ)
         else ((a j : ℂ) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
           starRingEnd ℂ (((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1)))‖ ≤
        ∑ j : { j : Fin n // j ∈ A },
          ‖if j.1 = k.1 then (0 : ℂ)
           else ((a j : ℂ) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
             starRingEnd ℂ (((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1))‖ :=
      norm_sum_le _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (Finset.univ : Finset { j : Fin n // j ∈ A }) (fun _ => (1 : ℝ))
      (fun j =>
        ‖if j.1 = k.1 then (0 : ℂ)
         else ((a j : ℂ) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
           starRingEnd ℂ (((D.radius k.1 : ℂ) / (D.center j.1 - D.center k.1)) ^ (l + 1))‖)
    calc
      ‖∑ j : { j : Fin n // j ∈ A }, _‖ ^ 2
          ≤ (∑ j : { j : Fin n // j ∈ A }, ‖_‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ ≤ (Fintype.card { j : Fin n // j ∈ A } : ℝ) * ∑ j : { j : Fin n // j ∈ A }, ‖_‖ ^ 2 := by
            simpa [Finset.card_univ] using hcs
  have hfin : ∀ s : Finset (DiskIdx n A),
      ∑ p ∈ s, ‖rhs_harm_entry D A a p‖ ^ 2 ≤
        ∑ k : { j : Fin n // j ∈ A }, ∑' l : ℕ, ‖rhs_harm_entry D A a (k, l)‖ ^ 2 := by
    intro s
    let s₂ : Finset ℕ := s.image Prod.snd
    have hsub : s ⊆ Finset.univ ×ˢ s₂ := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩
    calc
      ∑ p ∈ s, ‖rhs_harm_entry D A a p‖ ^ 2
          ≤ ∑ p ∈ Finset.univ ×ˢ s₂, ‖rhs_harm_entry D A a p‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)
      _ = ∑ k, ∑ l ∈ s₂, ‖rhs_harm_entry D A a (k, l)‖ ^ 2 :=
            Finset.sum_product Finset.univ s₂ _
      _ ≤ ∑ k, ∑' l : ℕ, ‖rhs_harm_entry D A a (k, l)‖ ^ 2 :=
            Finset.sum_le_sum fun k _ => (hfiber k).sum_le_tsum s₂ (fun _ _ => sq_nonneg _)
  exact summable_of_sum_le (fun _ => sq_nonneg _) hfin

/-- The `ℓ²`-vector `rhs_harm D A a : DiskHilbert n A`. -/
def rhs_harm {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a : { j : Fin n // j ∈ A } → ℝ) : DiskHilbert n A :=
  ⟨rhs_harm_entry D A a, rhs_harm_entry_memLp D A a⟩

@[simp]
lemma rhs_harm_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a : { j : Fin n // j ∈ A } → ℝ) (p : DiskIdx n A) :
    rhs_harm D A a p = rhs_harm_entry D A a p := rfl

lemma rhs_harm_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    rhs_harm D A 0 = 0 := by
  ext ⟨k, l⟩
  simp [rhs_harm_entry]

lemma rhs_harm_add {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a b : { j : Fin n // j ∈ A } → ℝ) :
    rhs_harm D A (a + b) = rhs_harm D A a + rhs_harm D A b := by
  ext ⟨k, l⟩
  change rhs_harm_entry D A (a + b) (k, l) =
    rhs_harm_entry D A a (k, l) + rhs_harm_entry D A b (k, l)
  rw [rhs_harm_entry_eq, rhs_harm_entry_eq, rhs_harm_entry_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjk : j.1 = k.1
  · simp [hjk]
  · simp only [hjk, ↓reduceIte, Pi.add_apply, Complex.ofReal_add]
    ring

lemma rhs_harm_smul {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (c : ℝ) (a : { j : Fin n // j ∈ A } → ℝ) :
    rhs_harm D A (c • a) = c • rhs_harm D A a := by
  ext ⟨k, l⟩
  change rhs_harm_entry D A (c • a) (k, l) = (c : ℂ) * rhs_harm_entry D A a (k, l)
  rw [rhs_harm_entry_eq, rhs_harm_entry_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hjk : j.1 = k.1
  · simp [hjk]
  · simp only [hjk, ↓reduceIte, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul]
    ring

/-- **1-Line Exponential Decay Bootstrap**:
If `(1 + R_op D A) x = rhs_harm D A a` and `ρ > 1` keeps `D_ρ` strictly disjoint, then
`S_ρ x = rhs_harm D_ρ A a - R_op D_ρ A (S_{ρ⁻¹} x) ∈ DiskHilbert n A`. -/
lemma solution_scaled_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {a : { j : Fin n // j ∈ A } → ℝ} {x : DiskHilbert n A}
    (hx : x + R_op D A x = rhs_harm D A a)
    {ρ : ℝ} (hρ : 1 < ρ)
    (hsep : ∀ i j : Fin n, i ≠ j →
      ρ * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (p : DiskIdx n A) :
    ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p =
      (rhs_harm (dilateDiskFamily D ρ (by linarith) hsep) A a -
        R_op (dilateDiskFamily D ρ (by linarith) hsep) A
          (diagScaleInvOp A ρ hρ.le x)) p := by
  have hρ0 : 0 < ρ := by linarith
  have hp_eq : x p = rhs_harm D A a p - R_op D A x p := by
    have h := congrArg (fun v : DiskHilbert n A => v p) hx
    change x p + R_op D A x p = rhs_harm D A a p at h
    exact eq_sub_of_add_eq h
  change ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p =
    rhs_harm (dilateDiskFamily D ρ hρ0 hsep) A a p -
      R_op (dilateDiskFamily D ρ hρ0 hsep) A (diagScaleInvOp A ρ hρ.le x) p
  rw [hp_eq, mul_sub, rhs_harm_apply, rhs_harm_apply, rhs_harm_entry_dilate D A a hρ0 hsep p]
  congr 1
  rw [R_op_apply, R_op_apply, ← tsum_mul_left]
  refine tsum_congr fun q => ?_
  rw [diagScaleInvOp_apply, R_entry_dilate D A hρ0 hsep p q, map_mul, Complex.conj_ofReal]
  have hcancel :
      ((ρ ^ (q.2 + p.2 + 2) : ℝ) : ℂ) * ((ρ⁻¹ ^ (q.2 + 1) : ℝ) : ℂ) =
        ((ρ ^ (p.2 + 1) : ℝ) : ℂ) := by
    norm_cast
    rw [show q.2 + p.2 + 2 = (q.2 + 1) + (p.2 + 1) by omega, pow_add, inv_pow]
    have hne : ρ ^ (q.2 + 1) ≠ 0 := pow_ne_zero _ hρ0.ne'
    field_simp [hne]
  calc
    ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * (R_entry D A (p, q) * starRingEnd ℂ (x q))
        = (((ρ ^ (q.2 + p.2 + 2) : ℝ) : ℂ) * ((ρ⁻¹ ^ (q.2 + 1) : ℝ) : ℂ)) *
            (R_entry D A (p, q) * starRingEnd ℂ (x q)) := by rw [hcancel]
    _ = ((ρ ^ (q.2 + p.2 + 2) : ℝ) : ℂ) * R_entry D A (p, q) *
          (((ρ⁻¹ ^ (q.2 + 1) : ℝ) : ℂ) * starRingEnd ℂ (x q)) := by ring

lemma solution_scaled_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {a : { j : Fin n // j ∈ A } → ℝ} {x : DiskHilbert n A}
    (hx : x + R_op D A x = rhs_harm D A a)
    {ρ : ℝ} (hρ : 1 < ρ)
    (hsep : ∀ i j : Fin n, i ≠ j →
      ρ * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    Memℓp (fun p : DiskIdx n A => ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p) 2 := by
  have heq : (fun p : DiskIdx n A => ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p) =
      (rhs_harm (dilateDiskFamily D ρ (by linarith) hsep) A a -
        R_op (dilateDiskFamily D ρ (by linarith) hsep) A
          (diagScaleInvOp A ρ hρ.le x) : DiskHilbert n A) := by
    funext p
    exact solution_scaled_eq D A hx hρ hsep p
  rw [heq]
  exact (rhs_harm (dilateDiskFamily D ρ (by linarith) hsep) A a -
    R_op (dilateDiskFamily D ρ (by linarith) hsep) A (diagScaleInvOp A ρ hρ.le x)).2

/-- Holomorphic Laurent part of the harmonic potential:
`∑' (j, m), (x_{j, m} / √(m + 1)) * (r_j / (z - z_j))^(m + 1)`. -/
def laurentPart {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) (z : ℂ) : ℂ :=
  ∑' p : DiskIdx n A,
    (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
      ((D.radius p.1.1 : ℂ) / (z - D.center p.1.1)) ^ (p.2 + 1)

/-- Concrete harmonic potential on `(D.unionSet A)ᶜ` (extending to `scaledDomain D A ρ`):
`∑ j ∈ A, a_j log (‖z - z_j‖ / r_j) + Re (laurentPart D A x z)`. -/
def harmPot {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a : { j : Fin n // j ∈ A } → ℝ) (x : DiskHilbert n A) (z : ℂ) : ℝ :=
  (∑ j : { j : Fin n // j ∈ A }, a j * Real.log (‖z - D.center j.1‖ / D.radius j.1)) +
    (laurentPart D A x z).re

/-- Constant boundary value of `harmPot D A a x` on `∂D_k`. -/
def bdryVal {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a : { j : Fin n // j ∈ A } → ℝ) (x : DiskHilbert n A) (k : { j : Fin n // j ∈ A }) : ℝ :=
  (∑ j : { j : Fin n // j ∈ A },
      if j.1 = k.1 then 0 else a j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1)) +
    (∑' p : DiskIdx n A,
      if p.1.1 = k.1 then 0
      else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)).re


/-- Differentiate a locally uniformly summable series of holomorphic functions on an open set `U`. -/
lemma hasDerivAt_tsum_of_summableLocallyUniformlyOn {ι : Type*} {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hU : IsOpen U) (hsum : SummableLocallyUniformlyOn f U)
    (hdiff : ∀ i : ι, DifferentiableOn ℂ (f i) U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w => ∑' i : ι, f i w) (∑' i : ι, deriv (f i) z) z ∧
      Summable (fun i : ι => deriv (f i) z) := by
  have hhas : HasSumLocallyUniformlyOn f (fun w => ∑' i : ι, f i w) U :=
    hsum.hasSumLocallyUniformlyOn
  have hdiff_sum : DifferentiableOn ℂ (fun w => ∑' i : ι, f i w) U :=
    hsum.differentiableOn hU fun i w hw => (hdiff i w hw).differentiableAt (hU.mem_nhds hw)
  have hderiv_unif : TendstoLocallyUniformlyOn
      (fun (s : Finset ι) (w : ℂ) => deriv (fun u => ∑ i ∈ s, f i u) w)
      (deriv (fun w => ∑' i : ι, f i w)) atTop U :=
    TendstoLocallyUniformlyOn.deriv hhas
      (Eventually.of_forall fun s => DifferentiableOn.fun_sum fun i _ => hdiff i) hU
  have hpt : Tendsto (fun s : Finset ι => deriv (fun u => ∑ i ∈ s, f i u) z)
      atTop (𝓝 (deriv (fun w => ∑' i : ι, f i w) z)) :=
    hderiv_unif.tendsto_at hz
  have hpt' : Tendsto (fun s : Finset ι => ∑ i ∈ s, deriv (f i) z)
      atTop (𝓝 (deriv (fun w => ∑' i : ι, f i w) z)) := by
    refine hpt.congr fun s => ?_
    have hd : HasDerivAt (fun u => ∑ i ∈ s, f i u) (∑ i ∈ s, deriv (f i) z) z :=
      HasDerivAt.fun_sum fun i _ => ((hdiff i z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt
    exact hd.deriv
  have hhasSum : HasSum (fun i : ι => deriv (f i) z) (deriv (fun w => ∑' i : ι, f i w) z) := hpt'
  refine ⟨?_, hhasSum.summable⟩
  rw [hhasSum.tsum_eq]
  exact ((hdiff_sum z hz).differentiableAt (hU.mem_nhds hz)).hasDerivAt

/-- Pointwise norm bound extracted from `Memℓp (fun p => ρ^{p.2 + 1} * x p) 2`. -/
lemma scaled_memLp_norm_le {n : ℕ} {A : Finset (Fin n)} {ρ : ℝ} (hρ : 0 < ρ)
    {x : DiskHilbert n A}
    (hx : Memℓp (fun p : DiskIdx n A => ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : DiskIdx n A, ‖x p‖ ≤ C * ρ⁻¹ ^ (p.2 + 1) := by
  let y : DiskHilbert n A := ⟨fun p => ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p, hx⟩
  refine ⟨‖y‖, norm_nonneg y, fun p => ?_⟩
  have hle : ‖y p‖ ≤ ‖y‖ := lp.norm_apply_le_norm (by norm_num) y p
  have hnorm : ‖y p‖ = ρ ^ (p.2 + 1) * ‖x p‖ := by
    change ‖((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p‖ = ρ ^ (p.2 + 1) * ‖x p‖
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hρ.le _)]
  rw [hnorm] at hle
  have hpow_pos : 0 < ρ ^ (p.2 + 1) := pow_pos hρ _
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpow_pos, mul_comm]
  exact hle

/-- The Laurent series defining `laurentPart D A x` is locally uniformly summable on
`scaledDomain D A ρ` whenever `S_ρ x ∈ ℓ²`. -/
lemma laurentPart_summableLocallyUniformlyOn_scaledDomain {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) {ρ : ℝ} (hρ : 1 < ρ) {x : DiskHilbert n A}
    (hx : Memℓp (fun p : DiskIdx n A => ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p) 2) :
    SummableLocallyUniformlyOn
      (fun (p : DiskIdx n A) (z : ℂ) =>
        (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) / (z - D.center p.1.1)) ^ (p.2 + 1))
      (scaledDomain D A ρ) := by
  have hρ0 : 0 < ρ := by linarith
  obtain ⟨C, hC0, hC⟩ := scaled_memLp_norm_le hρ0 hx
  have hopen := isOpen_scaledDomain D A ρ
  refine SummableLocallyUniformlyOn_of_locally_bounded hopen fun K hK_sub hK_comp => ?_
  by_cases hKne : K.Nonempty
  · have hmin : ∀ j : { j : Fin n // j ∈ A },
        ∃ m : ℝ, D.radius j.1 / ρ < m ∧ ∀ z ∈ K, m ≤ dist z (D.center j.1) := by
      intro j
      obtain ⟨z₀, hz₀K, hz₀min⟩ := hK_comp.exists_isMinOn hKne
        (continuous_id.dist continuous_const).continuousOn
      have hz₀_dom : z₀ ∈ scaledDomain D A ρ := hK_sub hz₀K
      simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz₀_dom
      exact ⟨dist z₀ (D.center j.1), hz₀_dom j.1 j.2, fun z hz => hz₀min hz⟩
    choose m hm_gt hm_le using hmin
    let M : DiskIdx n A → ℝ := fun p => C * ((D.radius p.1.1 / ρ) / m p.1) ^ (p.2 + 1)
    have hM_sum : Summable M := by
      have hfiber : ∀ j : { j : Fin n // j ∈ A }, Summable (fun l : ℕ => M (j, l)) := by
        intro j
        have hm_pos : 0 < m j := lt_trans (div_pos (D.radius_pos j.1) hρ0) (hm_gt j)
        set q : ℝ := (D.radius j.1 / ρ) / m j
        have hq0 : 0 ≤ q := div_nonneg (div_nonneg (D.radius_pos j.1).le hρ0.le) hm_pos.le
        have hq1 : q < 1 := (div_lt_one hm_pos).mpr (hm_gt j)
        have heq : (fun l : ℕ => M (j, l)) = fun l => (C * q) * q ^ l := by
          funext l; simp only [M, q, pow_succ]; ring
        rw [heq]
        exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
      have hfin : ∀ s : Finset (DiskIdx n A),
          ∑ p ∈ s, M p ≤ ∑ j : { j : Fin n // j ∈ A }, ∑' l : ℕ, M (j, l) := by
        intro s
        let s₂ : Finset ℕ := s.image Prod.snd
        have hsub : s ⊆ Finset.univ ×ˢ s₂ := fun p hp =>
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩
        have hM_nn : ∀ p, 0 ≤ M p := fun p => by
          have hm_pos : 0 < m p.1 := lt_trans (div_pos (D.radius_pos p.1.1) hρ0) (hm_gt p.1)
          exact mul_nonneg hC0 (pow_nonneg (div_nonneg (div_nonneg (D.radius_pos p.1.1).le hρ0.le) hm_pos.le) _)
        calc
          ∑ p ∈ s, M p ≤ ∑ p ∈ Finset.univ ×ˢ s₂, M p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hM_nn p)
          _ = ∑ j, ∑ l ∈ s₂, M (j, l) := Finset.sum_product Finset.univ s₂ M
          _ ≤ ∑ j, ∑' l : ℕ, M (j, l) :=
            Finset.sum_le_sum fun j _ => (hfiber j).sum_le_tsum s₂ (fun _ _ => hM_nn _)
      refine summable_of_sum_le (fun p => ?_) hfin
      have hm_pos : 0 < m p.1 := lt_trans (div_pos (D.radius_pos p.1.1) hρ0) (hm_gt p.1)
      exact mul_nonneg hC0 (pow_nonneg (div_nonneg (div_nonneg (D.radius_pos p.1.1).le hρ0.le) hm_pos.le) _)
    refine ⟨M, hM_sum, fun p z hz => ?_⟩
    have hm_pos : 0 < m p.1 := lt_trans (div_pos (D.radius_pos p.1.1) hρ0) (hm_gt p.1)
    have hdist_ge : m p.1 ≤ ‖z - D.center p.1.1‖ := by
      simpa [dist_eq_norm] using hm_le p.1 z hz
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (p.2 + 1 : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (p.2 + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p.2])
    rw [norm_mul, norm_div, norm_pow, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (D.radius_pos p.1.1).le]
    have hx_le : ‖x p‖ / Real.sqrt (p.2 + 1 : ℝ) ≤ C * ρ⁻¹ ^ (p.2 + 1) :=
      (div_le_self (norm_nonneg _) hsq_ge1).trans (hC p)
    have hrat_le : D.radius p.1.1 / ‖z - D.center p.1.1‖ ≤ D.radius p.1.1 / m p.1 :=
      div_le_div_of_nonneg_left (D.radius_pos p.1.1).le hm_pos hdist_ge
    have hpow_le : (D.radius p.1.1 / ‖z - D.center p.1.1‖) ^ (p.2 + 1) ≤
        (D.radius p.1.1 / m p.1) ^ (p.2 + 1) :=
      pow_le_pow_left₀ (div_nonneg (D.radius_pos p.1.1).le (norm_nonneg _)) hrat_le _
    have hrp := D.radius_pos p.1.1
    calc
      (‖x p‖ / Real.sqrt (p.2 + 1 : ℝ)) * (D.radius p.1.1 / ‖z - D.center p.1.1‖) ^ (p.2 + 1)
          ≤ (C * ρ⁻¹ ^ (p.2 + 1)) * (D.radius p.1.1 / m p.1) ^ (p.2 + 1) :=
            mul_le_mul hx_le hpow_le (by positivity) (by positivity)
      _ = M p := by
            simp only [M]
            rw [mul_assoc, ← mul_pow]
            congr 2
            field_simp [hρ0.ne', hm_pos.ne']
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    subst hKne
    exact ⟨fun _ => 0, summable_zero, fun _ _ hx => hx.elim⟩

lemma laurentPart_differentiableOn_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {ρ : ℝ} (hρ : 1 < ρ) {x : DiskHilbert n A}
    (hx : Memℓp (fun p : DiskIdx n A => ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p) 2) :
    DifferentiableOn ℂ (laurentPart D A x) (scaledDomain D A ρ) := by
  have hsum := laurentPart_summableLocallyUniformlyOn_scaledDomain D A hρ hx
  refine hsum.differentiableOn (isOpen_scaledDomain D A ρ) fun p z hz => ?_
  have hne : z - D.center p.1.1 ≠ 0 := by
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
    have hgt : 0 < dist z (D.center p.1.1) :=
      lt_trans (div_pos (D.radius_pos p.1.1) (by linarith)) (hz p.1.1 p.1.2)
    exact sub_ne_zero.mpr (dist_pos.mp hgt)
  have hsub : DifferentiableAt ℂ (fun w : ℂ => w - D.center p.1.1) z :=
    differentiableAt_id.sub_const _
  exact (differentiableAt_const _).fun_mul (((differentiableAt_const _).fun_div hsub hne).fun_pow _)

lemma laurentPart_hasDerivAt_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {ρ : ℝ} (hρ : 1 < ρ) {x : DiskHilbert n A}
    (hx : Memℓp (fun p : DiskIdx n A => ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p) 2)
    {z : ℂ} (hz : z ∈ scaledDomain D A ρ) :
    HasDerivAt (laurentPart D A x)
      (-∑' p : DiskIdx n A,
        (((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))) z ∧
    Summable (fun p : DiskIdx n A =>
      (((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))) := by
  have hopen := isOpen_scaledDomain D A ρ
  have hsum := laurentPart_summableLocallyUniformlyOn_scaledDomain D A hρ hx
  have hdiff_each : ∀ p : DiskIdx n A, DifferentiableOn ℂ
      (fun w => (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) / (w - D.center p.1.1)) ^ (p.2 + 1)) (scaledDomain D A ρ) := by
    intro p w hw
    have hne : w - D.center p.1.1 ≠ 0 := by
      simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hw
      have hgt : 0 < dist w (D.center p.1.1) :=
        lt_trans (div_pos (D.radius_pos p.1.1) (by linarith)) (hw p.1.1 p.1.2)
      exact sub_ne_zero.mpr (dist_pos.mp hgt)
    have hsub : DifferentiableAt ℂ (fun u : ℂ => u - D.center p.1.1) w :=
      differentiableAt_id.sub_const _
    exact ((differentiableAt_const _).fun_mul
      (((differentiableAt_const _).fun_div hsub hne).fun_pow _)).differentiableWithinAt
  have hderiv_each : ∀ p : DiskIdx n A,
      deriv (fun w => (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) / (w - D.center p.1.1)) ^ (p.2 + 1)) z =
      -((((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))) := by
    intro p
    have hne : z - D.center p.1.1 ≠ 0 := by
      simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
      have hgt : 0 < dist z (D.center p.1.1) :=
        lt_trans (div_pos (D.radius_pos p.1.1) (by linarith)) (hz p.1.1 p.1.2)
      exact sub_ne_zero.mpr (dist_pos.mp hgt)
    have hsub : HasDerivAt (fun w : ℂ => w - D.center p.1.1) 1 z :=
      (hasDerivAt_id z).sub_const _
    have hdiv : HasDerivAt (fun w : ℂ => (D.radius p.1.1 : ℂ) / (w - D.center p.1.1))
        (-((D.radius p.1.1 : ℂ) / (z - D.center p.1.1) ^ 2)) z := by
      have h1 := (hasDerivAt_const z (D.radius p.1.1 : ℂ)).fun_div hsub hne
      simpa [neg_div] using h1
    have hpow := hdiv.fun_pow (p.2 + 1)
    have hmul := hpow.const_mul (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ))
    rw [hmul.deriv, div_pow, show (p.2 + 1 : ℕ) - 1 = p.2 by omega,
      show ((p.2 + 1 : ℕ) : ℂ) = ((p.2 + 1 : ℝ) : ℂ) by push_cast; ring]
    field_simp [hne]
    rw [show (D.radius p.1.1 : ℂ) ^ (p.2 + 1) = (D.radius p.1.1 : ℂ) ^ p.2 * (D.radius p.1.1 : ℂ) by
      rw [pow_succ],
      show (z - D.center p.1.1) ^ (p.2 + 2) = (z - D.center p.1.1) ^ p.2 * (z - D.center p.1.1) ^ 2 by
      rw [pow_add]]
    ring
  obtain ⟨hd, hs⟩ := hasDerivAt_tsum_of_summableLocallyUniformlyOn hopen hsum hdiff_each hz
  have hs_neg : Summable (fun p : DiskIdx n A =>
      (((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))) := by
    have hs' : Summable (fun p : DiskIdx n A =>
        -((((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2)))) := by
      simpa only [hderiv_each] using hs
    simpa only [neg_neg] using hs'.neg
  refine ⟨?_, hs_neg⟩
  have heq_tsum : (∑' p : DiskIdx n A,
      deriv (fun w => (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) / (w - D.center p.1.1)) ^ (p.2 + 1)) z) =
      -∑' p : DiskIdx n A,
        (((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2)) := by
    rw [← tsum_neg]
    exact tsum_congr hderiv_each
  rw [← heq_tsum]
  exact hd


/-- `laurentPart D A x z → 0` as `z → ∞` for EVERY `x : DiskHilbert n A`. -/
lemma laurentPart_tendsto_zero_cocompact {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) :
    Tendsto (laurentPart D A x) (cocompact ℂ) (𝓝 0) := by
  let R₀ : ℝ := 1 + ∑ j : { j : Fin n // j ∈ A }, (2 * ‖D.center j.1‖ + 4 * D.radius j.1 + 1)
  let M : ℝ := 4 * ‖x‖ * ∑ j : { j : Fin n // j ∈ A }, D.radius j.1
  have hdom : Tendsto (fun z : ℂ => M * ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := M)).mul
      (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_norm_ge_cocompact R₀] with z hzn
  have hz_pos : 0 < ‖z‖ := by
    have hsum_nn : 0 ≤ ∑ j : { j : Fin n // j ∈ A }, (2 * ‖D.center j.1‖ + 4 * D.radius j.1 + 1) :=
      Finset.sum_nonneg fun j _ => by linarith [norm_nonneg (D.center j.1), D.radius_pos j.1]
    linarith
  have hdist_ge : ∀ j : { j : Fin n // j ∈ A },
      ‖z‖ / 2 ≤ ‖z - D.center j.1‖ ∧ 2 * D.radius j.1 ≤ ‖z - D.center j.1‖ := by
    intro j
    have hsingle : 2 * ‖D.center j.1‖ + 4 * D.radius j.1 + 1 ≤ R₀ := by
      have h1 := Finset.single_le_sum
        (f := fun i : { i : Fin n // i ∈ A } => 2 * ‖D.center i.1‖ + 4 * D.radius i.1 + 1)
        (fun i _ => by linarith [norm_nonneg (D.center i.1), D.radius_pos i.1]) (Finset.mem_univ j)
      linarith
    have htri : ‖z‖ - ‖D.center j.1‖ ≤ ‖z - D.center j.1‖ := norm_sub_norm_le z (D.center j.1)
    exact ⟨by linarith [D.radius_pos j.1], by linarith [norm_nonneg (D.center j.1)]⟩
  have hterm_le : ∀ p : DiskIdx n A,
      ‖(x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) / (z - D.center p.1.1)) ^ (p.2 + 1)‖ ≤
        (‖x‖ * (2 * D.radius p.1.1 * ‖z‖⁻¹)) * (1 / 2 : ℝ) ^ p.2 := by
    intro p
    have hx_le : ‖x p‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x p
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (p.2 + 1 : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (p.2 + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p.2])
    have hd1 := (hdist_ge p.1).1
    have hd2 := (hdist_ge p.1).2
    have hdn_pos : 0 < ‖z - D.center p.1.1‖ := by linarith [D.radius_pos p.1.1]
    have hrat1 : D.radius p.1.1 / ‖z - D.center p.1.1‖ ≤ 2 * D.radius p.1.1 * ‖z‖⁻¹ := by
      rw [div_le_iff₀ hdn_pos]
      have h2 : 1 ≤ 2 * ‖z‖⁻¹ * ‖z - D.center p.1.1‖ := by
        have : ‖z‖ / 2 ≤ ‖z - D.center p.1.1‖ := hd1
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)] at this
        have hmul := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hz_pos.le)
        rw [inv_mul_cancel₀ hz_pos.ne'] at hmul
        linarith
      nlinarith [D.radius_pos p.1.1]
    have hrat2 : D.radius p.1.1 / ‖z - D.center p.1.1‖ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hdn_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    rw [norm_mul, norm_div, norm_pow, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (D.radius_pos p.1.1).le,
      pow_succ']
    have hdiv_x : ‖x p‖ / Real.sqrt (p.2 + 1 : ℝ) ≤ ‖x‖ :=
      (div_le_self (norm_nonneg _) hsq_ge1).trans hx_le
    have hpow2 : (D.radius p.1.1 / ‖z - D.center p.1.1‖) ^ p.2 ≤ (1 / 2 : ℝ) ^ p.2 :=
      pow_le_pow_left₀ (div_nonneg (D.radius_pos p.1.1).le hdn_pos.le) hrat2 _
    have hrp := D.radius_pos p.1.1
    have hmul_r :
        (D.radius p.1.1 / ‖z - D.center p.1.1‖) *
          (D.radius p.1.1 / ‖z - D.center p.1.1‖) ^ p.2 ≤
        (2 * D.radius p.1.1 * ‖z‖⁻¹) * (1 / 2 : ℝ) ^ p.2 :=
      mul_le_mul hrat1 hpow2 (by positivity) (by positivity)
    calc
      (‖x p‖ / Real.sqrt (p.2 + 1 : ℝ)) *
          ((D.radius p.1.1 / ‖z - D.center p.1.1‖) *
            (D.radius p.1.1 / ‖z - D.center p.1.1‖) ^ p.2)
          ≤ ‖x‖ * ((2 * D.radius p.1.1 * ‖z‖⁻¹) * (1 / 2 : ℝ) ^ p.2) :=
            mul_le_mul hdiv_x hmul_r (by positivity) (norm_nonneg x)
      _ = (‖x‖ * (2 * D.radius p.1.1 * ‖z‖⁻¹)) * (1 / 2 : ℝ) ^ p.2 := by ring
  let domF : DiskIdx n A → ℝ := fun p => (‖x‖ * (2 * D.radius p.1.1 * ‖z‖⁻¹)) * (1 / 2 : ℝ) ^ p.2
  have hsum_dom : Summable domF := by
    have hfiber : ∀ j : { j : Fin n // j ∈ A },
        Summable (fun l : ℕ => (‖x‖ * (2 * D.radius j.1 * ‖z‖⁻¹)) * (1 / 2 : ℝ) ^ l) := fun j =>
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have hfin : ∀ s : Finset (DiskIdx n A),
        ∑ p ∈ s, (‖x‖ * (2 * D.radius p.1.1 * ‖z‖⁻¹)) * (1 / 2 : ℝ) ^ p.2 ≤
          ∑ j : { j : Fin n // j ∈ A },
            ∑' l : ℕ, (‖x‖ * (2 * D.radius j.1 * ‖z‖⁻¹)) * (1 / 2 : ℝ) ^ l := by
      intro s
      let s₂ : Finset ℕ := s.image Prod.snd
      have hsub : s ⊆ Finset.univ ×ˢ s₂ := fun p hp =>
        Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩
      calc
        ∑ p ∈ s, domF p
            ≤ ∑ p ∈ Finset.univ ×ˢ s₂, domF p :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by
                have := D.radius_pos p.1.1; simp only [domF]; positivity)
        _ = ∑ j, ∑ l ∈ s₂, domF (j, l) :=
              Finset.sum_product Finset.univ s₂ domF
        _ ≤ ∑ j, ∑' l : ℕ, domF (j, l) :=
              Finset.sum_le_sum fun j _ => (hfiber j).sum_le_tsum s₂ (fun _ _ => by
                have := D.radius_pos j.1; simp only [domF]; positivity)
    exact summable_of_sum_le (fun p => by have := D.radius_pos p.1.1; simp only [domF]; positivity) hfin
  have hsum_norm : Summable (fun p : DiskIdx n A =>
      ‖(x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) / (z - D.center p.1.1)) ^ (p.2 + 1)‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hsum_dom
  calc
    ‖laurentPart D A x z‖
        ≤ ∑' p : DiskIdx n A,
            ‖(x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
              ((D.radius p.1.1 : ℂ) / (z - D.center p.1.1)) ^ (p.2 + 1)‖ :=
          norm_tsum_le_tsum_norm hsum_norm
    _ ≤ ∑' p : DiskIdx n A, domF p :=
          hsum_norm.tsum_le_tsum hterm_le hsum_dom
    _ = ∑ j : { j : Fin n // j ∈ A }, ∑' l : ℕ, domF (j, l) := by
          rw [hsum_dom.tsum_prod, tsum_fintype]
    _ = ∑ j : { j : Fin n // j ∈ A }, (‖x‖ * (2 * D.radius j.1 * ‖z‖⁻¹)) * 2 := by
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [domF]; rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
          norm_num
    _ = M * ‖z‖⁻¹ := by
          simp only [M, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by ring

/-- Local holomorphic representation of `harmPot D A a x` on `scaledDomain D A ρ`
together with the exact complex derivative `F'(z)`. -/
lemma harmPot_local_re_holomorphic {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a : { j : Fin n // j ∈ A } → ℝ) {ρ : ℝ} (hρ : 1 < ρ) {x : DiskHilbert n A}
    (hx : Memℓp (fun p : DiskIdx n A => ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p) 2)
    {z₀ : ℂ} (hz₀ : z₀ ∈ scaledDomain D A ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ball z₀ δ ⊆ scaledDomain D A ρ ∧
      ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball z₀ δ) ∧
        (∀ z ∈ ball z₀ δ, harmPot D A a x z = (F z).re) ∧
        (∀ z ∈ ball z₀ δ,
          HasDerivAt F
            ((∑ j : { j : Fin n // j ∈ A }, (a j : ℂ) / (z - D.center j.1)) -
              ∑' p : DiskIdx n A,
                (((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
                  ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))) z) := by
  have hopen := isOpen_scaledDomain D A ρ
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  have hdist_pos : ∀ j : { j : Fin n // j ∈ A }, 0 < dist z₀ (D.center j.1) := by
    intro j
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz₀
    exact lt_trans (div_pos (D.radius_pos j.1) (by linarith)) (hz₀ j.1 j.2)
  have hδ₂_ex : ∃ δ₂ : ℝ, 0 < δ₂ ∧ ∀ j : { j : Fin n // j ∈ A }, δ₂ < dist z₀ (D.center j.1) := by
    by_cases hAne : A.Nonempty
    · have : Nonempty { j : Fin n // j ∈ A } := ⟨⟨hAne.choose, hAne.choose_spec⟩⟩
      let m := Finset.univ.inf' Finset.univ_nonempty (fun j : { j : Fin n // j ∈ A } => dist z₀ (D.center j.1))
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]; intro j _; exact hdist_pos j
      refine ⟨m / 2, half_pos hm_pos, fun j => ?_⟩
      have hle : m ≤ dist z₀ (D.center j.1) := Finset.inf'_le _ (Finset.mem_univ j)
      linarith
    · exact ⟨1, zero_lt_one, fun j => (hAne ⟨j.1, j.2⟩).elim⟩
  obtain ⟨δ₂, hδ₂, hδ₂_lt⟩ := hδ₂_ex
  let δ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  have hball_sub : ball z₀ δ ⊆ scaledDomain D A ρ :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  let F : ℂ → ℂ := fun z =>
    (∑ j : { j : Fin n // j ∈ A },
      (a j : ℂ) * ((Real.log (‖z₀ - D.center j.1‖ / D.radius j.1) : ℂ) +
        Complex.log (1 + (z - z₀) / (z₀ - D.center j.1)))) +
      laurentPart D A x z
  have hmem_slit : ∀ j : { j : Fin n // j ∈ A }, ∀ z ∈ ball z₀ δ,
      (1 + (z - z₀) / (z₀ - D.center j.1)) ∈ Complex.slitPlane := by
    intro j z hz
    rw [Complex.mem_slitPlane_iff]
    left
    have hnorm : ‖(z - z₀) / (z₀ - D.center j.1)‖ < 1 := by
      rw [norm_div, ← dist_eq_norm, ← dist_eq_norm]
      have h1 : dist z z₀ < δ := mem_ball.mp hz
      have h2 : δ < dist z₀ (D.center j.1) := lt_of_le_of_lt (min_le_right _ _) (hδ₂_lt j)
      exact (div_lt_one (hdist_pos j)).mpr (lt_trans h1 h2)
    have hre_abs : |((z - z₀) / (z₀ - D.center j.1)).re| < 1 :=
      lt_of_le_of_lt (Complex.abs_re_le_norm _) hnorm
    have hre_gt : -1 < ((z - z₀) / (z₀ - D.center j.1)).re := (abs_lt.mp hre_abs).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  have hF_deriv : ∀ z ∈ ball z₀ δ,
      HasDerivAt F
        ((∑ j : { j : Fin n // j ∈ A }, (a j : ℂ) / (z - D.center j.1)) -
          ∑' p : DiskIdx n A,
            (((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
              ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))) z := by
    intro z hz
    have hlog_deriv : ∀ j : { j : Fin n // j ∈ A },
        HasDerivAt
          (fun w => (a j : ℂ) * ((Real.log (‖z₀ - D.center j.1‖ / D.radius j.1) : ℂ) +
            Complex.log (1 + (w - z₀) / (z₀ - D.center j.1))))
          ((a j : ℂ) / (z - D.center j.1)) z := by
      intro j
      have hne0 : z₀ - D.center j.1 ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (hdist_pos j))
      have hinner : HasDerivAt (fun w : ℂ => 1 + (w - z₀) / (z₀ - D.center j.1))
          (1 / (z₀ - D.center j.1)) z := by
        have h1 : HasDerivAt (fun w : ℂ => (w - z₀) / (z₀ - D.center j.1))
            (1 / (z₀ - D.center j.1)) z := ((hasDerivAt_id z).sub_const z₀).div_const _
        simpa using h1.const_add (1 : ℂ)
      have hlog := hinner.clog (hmem_slit j z hz)
      have hadd := hlog.const_add (Real.log (‖z₀ - D.center j.1‖ / D.radius j.1) : ℂ)
      have hmul := hadd.const_mul (a j : ℂ)
      have hsim : 1 + (z - z₀) / (z₀ - D.center j.1) = (z - D.center j.1) / (z₀ - D.center j.1) := by
        field_simp [hne0]; ring
      have hnez : z - D.center j.1 ≠ 0 := by
        have hdom := hball_sub hz
        simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hdom
        have hgt : 0 < dist z (D.center j.1) :=
          lt_trans (div_pos (D.radius_pos j.1) (by linarith)) (hdom j.1 j.2)
        exact sub_ne_zero.mpr (dist_pos.mp hgt)
      convert hmul using 1
      rw [hsim]
      field_simp [hne0, hnez]
    have hsum_d := HasDerivAt.fun_sum (u := (Finset.univ : Finset { j : Fin n // j ∈ A }))
      fun j _ => hlog_deriv j
    have hlaur_d := (laurentPart_hasDerivAt_scaledDomain D A hρ hx (hball_sub hz)).1
    have hadd := hsum_d.fun_add hlaur_d
    rwa [← sub_eq_add_neg] at hadd
  refine ⟨δ, hδ, hball_sub, F, fun z hz => (hF_deriv z hz).differentiableAt.differentiableWithinAt,
    ?_, hF_deriv⟩
  intro z hz
  simp only [harmPot, F, Complex.add_re, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hne0 : z₀ - D.center j.1 ≠ 0 := sub_ne_zero.mpr (dist_pos.mp (hdist_pos j))
  have hsim : 1 + (z - z₀) / (z₀ - D.center j.1) = (z - D.center j.1) / (z₀ - D.center j.1) := by
    field_simp [hne0]; ring
  have hnez : z - D.center j.1 ≠ 0 := by
    have hdom := hball_sub hz
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hdom
    have hgt : 0 < dist z (D.center j.1) :=
      lt_trans (div_pos (D.radius_pos j.1) (by linarith)) (hdom j.1 j.2)
    exact sub_ne_zero.mpr (dist_pos.mp hgt)
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.add_re,
    Complex.ofReal_re, Complex.log_re, hsim, norm_div]
  have hr_pos : 0 < D.radius j.1 := D.radius_pos j.1
  have hn0_pos : 0 < ‖z₀ - D.center j.1‖ := norm_pos_iff.mpr hne0
  have hnz_pos : 0 < ‖z - D.center j.1‖ := norm_pos_iff.mpr hnez
  rw [Real.log_div hnz_pos.ne' hn0_pos.ne', Real.log_div hn0_pos.ne' hr_pos.ne',
    Real.log_div hnz_pos.ne' hr_pos.ne']
  ring


/-- Local holomorphic representation of `w ↦ harmPot D A a x w⁻¹` at `w = 0` (i.e. `z = ∞`)
whenever `∑ j, a j = 0`. -/
lemma harmPot_infty_local_re_holomorphic {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {a : { j : Fin n // j ∈ A } → ℝ} (ha_sum : ∑ j : { j : Fin n // j ∈ A }, a j = 0)
    (x : DiskHilbert n A) :
    ∃ ε : ℝ, 0 < ε ∧
      ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 ε) ∧
        (G 0).re = -∑ j : { j : Fin n // j ∈ A }, a j * Real.log (D.radius j.1) ∧
        (∀ w ∈ ball (0 : ℂ) ε, w ≠ 0 →
          w⁻¹ ∈ (D.unionSet A)ᶜ ∧ harmPot D A a x w⁻¹ = (G w).re) := by
  let R : ℝ := 1 + ∑ j : { j : Fin n // j ∈ A }, (2 * ‖D.center j.1‖ + 4 * D.radius j.1 + 1)
  have hR_pos : 0 < R := by
    have hnn : 0 ≤ ∑ j : { j : Fin n // j ∈ A }, (2 * ‖D.center j.1‖ + 4 * D.radius j.1 + 1) :=
      Finset.sum_nonneg fun j _ => by linarith [norm_nonneg (D.center j.1), D.radius_pos j.1]
    linarith
  let ε : ℝ := R⁻¹
  have hε_pos : 0 < ε := inv_pos.mpr hR_pos
  have hsingle_R : ∀ j : { j : Fin n // j ∈ A }, 2 * ‖D.center j.1‖ + 4 * D.radius j.1 + 1 < R := by
    intro j
    have hle := Finset.single_le_sum
      (f := fun i : { i : Fin n // i ∈ A } => 2 * ‖D.center i.1‖ + 4 * D.radius i.1 + 1)
      (fun i _ => by linarith [norm_nonneg (D.center i.1), D.radius_pos i.1]) (Finset.mem_univ j)
    linarith
  have hw_bound : ∀ w ∈ ball (0 : ℂ) ε, ∀ j : { j : Fin n // j ∈ A },
      ‖D.center j.1 * w‖ < 1 / 2 ∧ ‖(D.radius j.1 : ℂ) * w / (1 - D.center j.1 * w)‖ ≤ 1 / 2 := by
    intro w hw j
    have hw_lt : ‖w‖ < ε := by simpa [mem_ball, dist_zero_right] using hw
    have h1 : ‖D.center j.1 * w‖ < 1 / 2 := by
      rw [norm_mul]
      have hlt := hsingle_R j
      have hprod : ‖D.center j.1‖ * ‖w‖ ≤ ‖D.center j.1‖ * ε :=
        mul_le_mul_of_nonneg_left hw_lt.le (norm_nonneg _)
      have h2 : ‖D.center j.1‖ * ε < 1 / 2 := by
        rw [show ε = R⁻¹ from rfl, ← div_eq_mul_inv, div_lt_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 2)]
        linarith [D.radius_pos j.1]
      exact lt_of_le_of_lt hprod h2
    have hden_ge : 1 / 2 ≤ ‖1 - D.center j.1 * w‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖D.center j.1 * w‖ ≤ ‖1 - D.center j.1 * w‖ := norm_sub_norm_le _ _
      rw [norm_one] at htri
      linarith
    have hnum_le : ‖(D.radius j.1 : ℂ) * w‖ ≤ 1 / 4 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos j.1).le]
      have hlt := hsingle_R j
      have h1' : D.radius j.1 * ‖w‖ ≤ D.radius j.1 * ε :=
        mul_le_mul_of_nonneg_left hw_lt.le (D.radius_pos j.1).le
      have h2' : D.radius j.1 * ε ≤ 1 / 4 := by
        rw [show ε = R⁻¹ from rfl, ← div_eq_mul_inv, div_le_div_iff₀ hR_pos (by norm_num : (0 : ℝ) < 4)]
        linarith [norm_nonneg (D.center j.1)]
      exact h1'.trans h2'
    refine ⟨h1, ?_⟩
    rw [norm_div]
    exact (div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge).trans (by norm_num)
  let G : ℂ → ℂ := fun w =>
    (∑ j : { j : Fin n // j ∈ A },
      (a j : ℂ) * (Complex.log (1 - D.center j.1 * w) - (Real.log (D.radius j.1) : ℂ))) +
    ∑' p : DiskIdx n A,
      (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) * w / (1 - D.center p.1.1 * w)) ^ (p.2 + 1)
  have hG_laur_unif : SummableLocallyUniformlyOn
      (fun (p : DiskIdx n A) (w : ℂ) =>
        (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) * w / (1 - D.center p.1.1 * w)) ^ (p.2 + 1))
      (ball (0 : ℂ) ε) := by
    refine SummableLocallyUniformlyOn_of_locally_bounded isOpen_ball fun K hK_sub _ => ?_
    let M : DiskIdx n A → ℝ := fun p => ‖x‖ * (1 / 2 : ℝ) ^ (p.2 + 1)
    have hM_sum : Summable M := by
      have hfiber : ∀ j : { j : Fin n // j ∈ A }, Summable (fun l : ℕ => M (j, l)) := fun j => by
        have heq : (fun l : ℕ => M (j, l)) = fun l => (‖x‖ * (1 / 2 : ℝ)) * (1 / 2 : ℝ) ^ l := by
          funext l; simp only [M, pow_succ]; ring
        rw [heq]
        exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hfin : ∀ s : Finset (DiskIdx n A),
          ∑ p ∈ s, M p ≤ ∑ j : { j : Fin n // j ∈ A }, ∑' l : ℕ, M (j, l) := by
        intro s
        let s₂ : Finset ℕ := s.image Prod.snd
        have hsub : s ⊆ Finset.univ ×ˢ s₂ := fun p hp =>
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩
        calc
          ∑ p ∈ s, M p ≤ ∑ p ∈ Finset.univ ×ˢ s₂, M p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by simp only [M]; positivity)
          _ = ∑ j, ∑ l ∈ s₂, M (j, l) := Finset.sum_product Finset.univ s₂ M
          _ ≤ ∑ j, ∑' l : ℕ, M (j, l) :=
            Finset.sum_le_sum fun j _ => (hfiber j).sum_le_tsum s₂ (fun _ _ => by simp only [M]; positivity)
      exact summable_of_sum_le (fun _ => by simp only [M]; positivity) hfin
    refine ⟨M, hM_sum, fun p w hw => ?_⟩
    have hx_le : ‖x p‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x p
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (p.2 + 1 : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (p.2 + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p.2])
    rw [norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul ((div_le_self (norm_nonneg _) hsq_ge1).trans hx_le)
      (pow_le_pow_left₀ (norm_nonneg _) (hw_bound w (hK_sub hw) p.1).2 _)
      (by positivity) (norm_nonneg x)
  have hG_diff : DifferentiableOn ℂ G (ball 0 ε) := by
    refine DifferentiableOn.add ?_ ?_
    · refine DifferentiableOn.fun_sum fun j _ w hw => ?_
      have hslit : (1 - D.center j.1 * w) ∈ Complex.slitPlane := by
        rw [Complex.mem_slitPlane_iff]
        left
        have hlt := (hw_bound w hw j).1
        have hre : |(D.center j.1 * w).re| < 1 / 2 := lt_of_le_of_lt (Complex.abs_re_le_norm _) hlt
        simp only [Complex.sub_re, Complex.one_re]
        linarith [(abs_lt.mp hre).2]
      have h1 : DifferentiableAt ℂ (fun u => 1 - D.center j.1 * u) w :=
        (differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id)
      exact ((differentiableAt_const _).mul
        ((h1.clog hslit).sub (differentiableAt_const _))).differentiableWithinAt
    · refine hG_laur_unif.differentiableOn isOpen_ball fun p w hw => ?_
      have hne : 1 - D.center p.1.1 * w ≠ 0 := by
        intro h0
        have h1 : ‖D.center p.1.1 * w‖ = 1 := by
          have : D.center p.1.1 * w = 1 := by linear_combination -h0
          rw [this, norm_one]
        linarith [(hw_bound w hw p.1).1]
      have hnum : DifferentiableAt ℂ (fun u : ℂ => (D.radius p.1.1 : ℂ) * u) w :=
        (differentiableAt_const _).fun_mul differentiableAt_id
      have hden : DifferentiableAt ℂ (fun u : ℂ => 1 - D.center p.1.1 * u) w :=
        (differentiableAt_const _).fun_sub ((differentiableAt_const _).fun_mul differentiableAt_id)
      exact (differentiableAt_const _).fun_mul ((hnum.fun_div hden hne).fun_pow _)
  refine ⟨ε, hε_pos, G, hG_diff, ?_, ?_⟩
  · have hzero_tsum : (∑' p : DiskIdx n A,
        (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) * 0 / (1 - D.center p.1.1 * 0)) ^ (p.2 + 1)) = 0 := by
      have hz : (∑' p : DiskIdx n A,
          (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius p.1.1 : ℂ) * 0 / (1 - D.center p.1.1 * 0)) ^ (p.2 + 1)) =
          ∑' _ : DiskIdx n A, (0 : ℂ) :=
        tsum_congr fun p => by simp [zero_pow (Nat.succ_ne_zero p.2)]
      rw [hz, tsum_zero]
    dsimp only [G]
    rw [hzero_tsum, add_zero]
    simp [Finset.sum_neg_distrib]
  · intro w hw hw0
    have hw_lt : ‖w‖ < ε := by simpa [mem_ball, dist_zero_right] using hw
    have hwinv_gt : R < ‖w⁻¹‖ := by
      rw [norm_inv]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have h1 : R * ‖w‖ < R * ε := mul_lt_mul_of_pos_left hw_lt hR_pos
      rw [show ε = R⁻¹ from rfl, mul_inv_cancel₀ hR_pos.ne'] at h1
      exact (lt_inv_comm₀ hR_pos hw_pos).mpr hw_lt
    refine ⟨?_, ?_⟩
    · intro hmem
      simp only [DiskFamily.unionSet, DiskFamily.disk, Set.mem_iUnion, mem_closedBall,
        exists_prop] at hmem
      obtain ⟨j, hj, hle⟩ := hmem
      have htri : ‖w⁻¹‖ - ‖D.center j‖ ≤ ‖w⁻¹ - D.center j‖ := norm_sub_norm_le _ _
      rw [dist_eq_norm] at hle
      linarith [hsingle_R ⟨j, hj⟩, norm_nonneg (D.center j), D.radius_pos j]
    · simp only [harmPot, laurentPart, G, Complex.add_re]
      congr 1
      · rw [Complex.re_sum]
        have hsum_log : (∑ j : { j : Fin n // j ∈ A }, a j * Real.log (‖w⁻¹‖)) = 0 := by
          rw [← Finset.sum_mul, ha_sum, zero_mul]
        calc
          ∑ j : { j : Fin n // j ∈ A }, a j * Real.log (‖w⁻¹ - D.center j.1‖ / D.radius j.1)
              = (∑ j : { j : Fin n // j ∈ A }, a j * Real.log (‖w⁻¹ - D.center j.1‖ / D.radius j.1)) -
                  ∑ j : { j : Fin n // j ∈ A }, a j * Real.log (‖w⁻¹‖) := by rw [hsum_log, sub_zero]
          _ = ∑ j : { j : Fin n // j ∈ A },
                ((a j : ℂ) * (Complex.log (1 - D.center j.1 * w) - (Real.log (D.radius j.1) : ℂ))).re := by
                rw [← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                have hne_w : w⁻¹ ≠ 0 := inv_ne_zero hw0
                have hfac : w⁻¹ - D.center j.1 = w⁻¹ * (1 - D.center j.1 * w) := by
                  field_simp [hw0]
                have h1ne : 1 - D.center j.1 * w ≠ 0 := by
                  intro h0
                  have : ‖D.center j.1 * w‖ = 1 := by
                    have h' : D.center j.1 * w = 1 := by linear_combination -h0
                    rw [h', norm_one]
                  linarith [(hw_bound w hw j).1]
                rw [hfac, norm_mul,
                  Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hne_w) (norm_ne_zero_iff.mpr h1ne))
                    (D.radius_pos j.1).ne',
                  Real.log_mul (norm_ne_zero_iff.mpr hne_w) (norm_ne_zero_iff.mpr h1ne),
                  Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
                  Complex.sub_re, Complex.log_re, Complex.ofReal_re]
                ring
      · congr 1
        refine tsum_congr fun p => ?_
        have hfac : (D.radius p.1.1 : ℂ) / (w⁻¹ - D.center p.1.1) =
            (D.radius p.1.1 : ℂ) * w / (1 - D.center p.1.1 * w) := by
          have h1ne : 1 - D.center p.1.1 * w ≠ 0 := by
            intro h0
            have : ‖D.center p.1.1 * w‖ = 1 := by
              have h' : D.center p.1.1 * w = 1 := by linear_combination -h0
              rw [h', norm_one]
            linarith [(hw_bound w hw p.1).1]
          have h2ne : w⁻¹ - D.center p.1.1 ≠ 0 := by
            intro h0
            apply h1ne
            have h' : w⁻¹ = D.center p.1.1 := sub_eq_zero.mp h0
            rw [← h', inv_mul_cancel₀ hw0, sub_self]
          field_simp [hw0, h1ne, h2ne]
        rw [hfac]

lemma harmPot_tendsto_cocompact {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {a : { j : Fin n // j ∈ A } → ℝ} (ha_sum : ∑ j : { j : Fin n // j ∈ A }, a j = 0)
    (x : DiskHilbert n A) :
    Tendsto (harmPot D A a x) (cocompact ℂ)
      (𝓝 (-∑ j : { j : Fin n // j ∈ A }, a j * Real.log (D.radius j.1))) := by
  obtain ⟨ε, hε, G, hG_diff, hG0, hG_eq⟩ := harmPot_infty_local_re_holomorphic D A ha_sum x
  have hG_cont : ContinuousAt (fun w => (G w).re) 0 :=
    Complex.continuous_re.continuousAt.comp
      ((hG_diff 0 (mem_ball_self hε)).continuousWithinAt.continuousAt (ball_mem_nhds 0 hε))
  have htend : Tendsto (fun z : ℂ => (G z⁻¹).re) (cocompact ℂ) (𝓝 (G 0).re) :=
    hG_cont.tendsto.comp tendsto_inv_cocompact
  rw [hG0] at htend
  refine htend.congr' ?_
  filter_upwards [eventually_norm_ge_cocompact (ε⁻¹ + 1)] with z hzn
  have hz0 : z ≠ 0 := by
    intro h; rw [h, norm_zero] at hzn; linarith [inv_pos.mpr hε]
  have hzinv_mem : z⁻¹ ∈ ball (0 : ℂ) ε := by
    simp only [mem_ball, dist_zero_right, norm_inv]
    have h1 : ε⁻¹ < ‖z‖ := by linarith
    exact (inv_lt_comm₀ (norm_pos_iff.mpr hz0) hε).mpr h1
  have h := (hG_eq z⁻¹ hzinv_mem (inv_ne_zero hz0)).2
  simpa [inv_inv] using h.symm


/-- Shifted Taylor series of `Complex.log (1 + w)` for `‖w‖ < 1`. -/
lemma hasSum_log_one_add_succ {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun l : ℕ => (((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) * w ^ (l + 1)) (Complex.log (1 + w)) := by
  have h0 := Complex.hasSum_taylorSeries_log hw
  have hshift := (hasSum_nat_add_iff' 1 (f := fun n : ℕ => (-1 : ℂ) ^ (n + 1) * w ^ n / (n : ℂ))).mpr h0
  simp only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero] at hshift
  refine hshift.congr_fun fun l => ?_
  have hsign : (-1 : ℂ) ^ (l + 1 + 1) = (-1 : ℂ) ^ l := by
    rw [show l + 1 + 1 = l + 2 by omega, pow_add]
    norm_num
  rw [hsign]
  push_cast
  ring

/-- Binomial series for `1 / (1 + w) ^ (m + 1)` when `‖w‖ < 1`. -/
lemma hasSum_one_div_one_add_pow (m : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun n : ℕ => (-1 : ℂ) ^ n * (Nat.choose (m + n) n : ℂ) * w ^ n)
      (1 / (1 + w) ^ (m + 1)) := by
  have hfps := Complex.one_div_one_sub_pow_hasFPowerSeriesOnBall_zero m
  have hmem : (-w) ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, enorm_neg, ← ofReal_norm, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hw
  have hsum := hfps.hasSum hmem
  simp only [zero_add, sub_neg_eq_add] at hsum
  refine hsum.congr_fun fun n => ?_
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, neg_eq_neg_one_mul w, mul_pow]
  have hsym : Nat.choose (m + n) m = Nat.choose (m + n) n := by
    have h := Nat.choose_symm (show m ≤ m + n by omega)
    rw [show m + n - m = n by omega] at h
    exact h.symm
  rw [hsym]
  ring

/-- Off-diagonal Laurent Fourier mode on `∂D_k` arising from disk `j ≠ k`. -/
private def offDiagMode {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) (k : { j : Fin n // j ∈ A }) (θ : ℝ)
    (j : { j : Fin n // j ∈ A }) (m l : ℕ) : ℂ :=
  if j.1 = k.1 then 0
  else (x (j, m) / ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
    ((-1 : ℂ) ^ (l + 1) * (Nat.choose (m + l + 1) (l + 1) : ℂ) *
      ((D.radius j.1 : ℂ) ^ (m + 1)) * ((D.radius k.1 : ℂ) ^ (l + 1)) /
      (D.center k.1 - D.center j.1) ^ (m + l + 2)) *
    Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)

private lemma offDiagMode_eq_R_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) (k : { j : Fin n // j ∈ A }) (θ : ℝ)
    (j : { j : Fin n // j ∈ A }) (m l : ℕ) :
    offDiagMode D A x k θ j m l =
      (starRingEnd ℂ (R_entry D A ((k, l), (j, m)) * starRingEnd ℂ (x (j, m))) /
        ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
      Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
  by_cases hjk : j.1 = k.1
  · simp only [offDiagMode, R_entry, hjk, ↓reduceIte, zero_mul, map_zero, zero_div]
  · have hkj : k.1 ≠ j.1 := Ne.symm hjk
    simp only [offDiagMode, R_entry, hjk, hkj, ↓reduceIte, map_mul, RingHomCompTriple.comp_apply,
      RingHom.id_apply, Complex.conj_ofReal]
    have hl_pos : (0 : ℝ) < (l + 1 : ℝ) := by positivity
    have hsq_l : ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr hl_pos).ne'
    have hsq_div : ((Real.sqrt ((l + 1 : ℝ) / (m + 1 : ℝ)) : ℝ) : ℂ) /
        ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ) = 1 / ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ) := by
      rw [Real.sqrt_div hl_pos.le, Complex.ofReal_div]
      field_simp [hsq_l]
    calc
      (x (j, m) / ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
          ((-1 : ℂ) ^ (l + 1) * (Nat.choose (m + l + 1) (l + 1) : ℂ) *
            ((D.radius j.1 : ℂ) ^ (m + 1)) * ((D.radius k.1 : ℂ) ^ (l + 1)) /
            (D.center k.1 - D.center j.1) ^ (m + l + 2)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)
          = (1 / ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
              (((-1 : ℂ) ^ (l + 1) * (Nat.choose (m + l + 1) (l + 1) : ℂ) *
                ((D.radius j.1 : ℂ) ^ (m + 1)) * ((D.radius k.1 : ℂ) ^ (l + 1)) /
                (D.center k.1 - D.center j.1) ^ (m + l + 2)) * x (j, m)) *
              Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by ring
      _ = (((Real.sqrt ((l + 1 : ℝ) / (m + 1 : ℝ)) : ℝ) : ℂ) /
              ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
              (((-1 : ℂ) ^ (l + 1) * (Nat.choose (m + l + 1) (l + 1) : ℂ) *
                ((D.radius j.1 : ℂ) ^ (m + 1)) * ((D.radius k.1 : ℂ) ^ (l + 1)) /
                (D.center k.1 - D.center j.1) ^ (m + l + 2)) * x (j, m)) *
              Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by rw [hsq_div]
      _ = ((Real.sqrt ((l + 1 : ℝ) / (m + 1 : ℝ)) : ℝ) : ℂ) *
            (((-1 : ℂ) ^ (l + 1) * (Nat.choose (m + l + 1) (l + 1) : ℂ) *
              ((D.radius j.1 : ℂ) ^ (m + 1)) * ((D.radius k.1 : ℂ) ^ (l + 1)) /
              (D.center k.1 - D.center j.1) ^ (m + l + 2))) * x (j, m) /
            ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ) *
            Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by ring

private lemma offDiagMode_joint_summable {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) (k : { j : Fin n // j ∈ A }) (θ : ℝ)
    (j : { j : Fin n // j ∈ A }) :
    Summable (fun ml : ℕ × ℕ => ‖offDiagMode D A x k θ j ml.1 ml.2‖) := by
  obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
  have hρ0 : 0 < ρ := by linarith
  let Dρ := dilateDiskFamily D ρ hρ0 hρ_sep
  have hRρ_sum : Summable (fun ml : ℕ × ℕ => ‖R_entry Dρ A ((k, ml.2), (j, ml.1))‖ ^ 2) := by
    have hinj : Function.Injective (fun ml : ℕ × ℕ => ((k, ml.2), (j, ml.1))) := by
      rintro ⟨m₁, l₁⟩ ⟨m₂, l₂⟩ h
      simp only [Prod.mk.injEq] at h
      exact Prod.ext h.2.2 h.1.2
    have hcomp : Summable ((fun p : DiskIdx n A × DiskIdx n A => ‖R_entry Dρ A p‖ ^ 2) ∘
        (fun ml : ℕ × ℕ => ((k, ml.2), (j, ml.1)))) :=
      (R_entry_hs Dρ A).comp_injective hinj
    exact hcomp
  have hx_sq : Summable (fun m : ℕ => ‖x (j, m)‖ ^ 2) :=
    (lp2_summable_norm_sq' x).comp_injective (fun m₁ m₂ (h : (j, m₁) = (j, m₂)) => (Prod.mk.inj h).2)
  have hgeom : Summable (fun ml : ℕ × ℕ => (‖x (j, ml.1)‖ ^ 2) * (ρ⁻¹ ^ (2 * (ml.2 + 1)))) := by
    have hinv_l : Summable (fun l : ℕ => (ρ⁻¹ ^ 2) ^ (l + 1)) := by
      have h1 : Summable (fun l : ℕ => (ρ⁻¹ ^ 2) ^ l) :=
        summable_geometric_of_lt_one (sq_nonneg _) (by
          have hinv1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
          have hinv0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ0.le
          nlinarith)
      exact (h1.mul_left (ρ⁻¹ ^ 2)).congr fun l => by ring
    exact (hx_sq.mul_of_nonneg hinv_l (fun _ => sq_nonneg _) (fun _ => by positivity)).congr
      fun ml => by rw [← pow_mul]
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ml => ?_)
    ((hRρ_sum.add hgeom).div_const 2)
  rw [offDiagMode_eq_R_entry, norm_mul, norm_div, RCLike.norm_conj, norm_mul, RCLike.norm_conj,
    Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show ((ml.2 + 1 : ℕ) : ℂ) * (θ : ℂ) * I = (((ml.2 + 1 : ℕ) * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  have hR_scale : ‖R_entry Dρ A ((k, ml.2), (j, ml.1))‖ =
      ρ ^ (ml.1 + ml.2 + 2) * ‖R_entry D A ((k, ml.2), (j, ml.1))‖ := by
    rw [R_entry_dilate D A hρ0 hρ_sep (k, ml.2) (j, ml.1), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg hρ0.le _)]
  have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (ml.2 + 1 : ℝ) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (ml.2 + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) ml.2])
  have hR_le : ‖R_entry D A ((k, ml.2), (j, ml.1))‖ ≤
      ‖R_entry Dρ A ((k, ml.2), (j, ml.1))‖ * ρ⁻¹ ^ (ml.2 + 1) := by
    rw [hR_scale, mul_assoc, mul_comm (‖R_entry D A _‖), ← mul_assoc]
    have hle1 : 1 ≤ ρ ^ (ml.1 + ml.2 + 2) * ρ⁻¹ ^ (ml.2 + 1) := by
      rw [inv_pow, ← div_eq_mul_inv, one_le_div (pow_pos hρ0 _)]
      exact pow_le_pow_right₀ hρ1.le (by omega)
    nlinarith [norm_nonneg (R_entry D A ((k, ml.2), (j, ml.1)))]
  have h1 : ‖R_entry D A ((k, ml.2), (j, ml.1))‖ * ‖x (j, ml.1)‖ / Real.sqrt (ml.2 + 1 : ℝ) ≤
      ‖R_entry Dρ A ((k, ml.2), (j, ml.1))‖ * (‖x (j, ml.1)‖ * ρ⁻¹ ^ (ml.2 + 1)) := by
    calc
      ‖R_entry D A ((k, ml.2), (j, ml.1))‖ * ‖x (j, ml.1)‖ / Real.sqrt (ml.2 + 1 : ℝ)
          ≤ ‖R_entry D A ((k, ml.2), (j, ml.1))‖ * ‖x (j, ml.1)‖ :=
            div_le_self (by positivity) hsq_ge1
      _ ≤ (‖R_entry Dρ A ((k, ml.2), (j, ml.1))‖ * ρ⁻¹ ^ (ml.2 + 1)) * ‖x (j, ml.1)‖ :=
            mul_le_mul_of_nonneg_right hR_le (norm_nonneg _)
      _ = ‖R_entry Dρ A ((k, ml.2), (j, ml.1))‖ * (‖x (j, ml.1)‖ * ρ⁻¹ ^ (ml.2 + 1)) := by ring
  have hsq_eq : (‖x (j, ml.1)‖ * ρ⁻¹ ^ (ml.2 + 1)) ^ 2 =
      ‖x (j, ml.1)‖ ^ 2 * ρ⁻¹ ^ (2 * (ml.2 + 1)) := by
    rw [mul_pow, ← pow_mul, mul_comm (ml.2 + 1) 2]
  nlinarith [h1, hsq_eq, sq_nonneg (‖R_entry Dρ A ((k, ml.2), (j, ml.1))‖ -
    ‖x (j, ml.1)‖ * ρ⁻¹ ^ (ml.2 + 1))]


private lemma offDiag_row_tsum_eq_R_op {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) (k : { j : Fin n // j ∈ A }) (θ : ℝ) (l : ℕ) :
    (∑ j : { j : Fin n // j ∈ A }, ∑' m : ℕ, offDiagMode D A x k θ j m l) =
      (starRingEnd ℂ (R_op D A x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
        Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
  rw [R_op_apply, conj_tsum, ← tsum_div_const, ← tsum_mul_right]
  have h1 : Summable (fun q : DiskIdx n A => R_entry D A ((k, l), q) * starRingEnd ℂ (x q)) := by
    have hrow : Summable (fun q : DiskIdx n A => ‖R_entry D A ((k, l), q)‖ ^ 2) :=
      (R_entry_hs D A).prod_factor (k, l)
    have hdom : Summable (fun q : DiskIdx n A =>
        (‖R_entry D A ((k, l), q)‖ ^ 2 + ‖x q‖ ^ 2) / 2) :=
      (hrow.add (lp2_summable_norm_sq' x)).div_const 2
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_) hdom)
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖R_entry D A ((k, l), q)‖ - ‖x q‖)]
  have hR_row : Summable (fun q : DiskIdx n A =>
      (starRingEnd ℂ (R_entry D A ((k, l), q) * starRingEnd ℂ (x q)) /
        ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) * Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) :=
    ((Complex.conjCLE.summable.mpr h1).div_const _).mul_right _
  rw [hR_row.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun j _ => tsum_congr fun m => offDiagMode_eq_R_entry D A x k θ j m l

private lemma const_offDiag_laurent_summable {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) (k : { j : Fin n // j ∈ A }) :
    Summable (fun p : DiskIdx n A =>
      if p.1.1 = k.1 then (0 : ℂ)
      else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)) := by
  have hfiber : ∀ j : { j : Fin n // j ∈ A }, Summable (fun m : ℕ =>
      ‖if j.1 = k.1 then (0 : ℂ)
       else (x (j, m) / ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
         ((D.radius j.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (m + 1)‖) := by
    intro j
    by_cases hjk : j.1 = k.1
    · simp [hjk]
    · simp only [hjk, ↓reduceIte]
      have hrj : 0 < D.radius j.1 := D.radius_pos j.1
      have hsep := D.disjoint k.1 j.1 (Ne.symm hjk)
      have hd_pos : 0 < dist (D.center k.1) (D.center j.1) := by linarith [D.radius_pos k.1]
      set q : ℝ := D.radius j.1 / dist (D.center k.1) (D.center j.1)
      have hq0 : 0 ≤ q := div_nonneg hrj.le hd_pos.le
      have hq1 : q < 1 := (div_lt_one hd_pos).mpr (by linarith [D.radius_pos k.1])
      refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
        ((summable_geometric_of_lt_one hq0 hq1).mul_left (‖x‖ * q))
      have hx_le : ‖x (j, m)‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x (j, m)
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (m + 1 : ℝ) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (m + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
      rw [norm_mul, norm_div, norm_pow, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hrj.le, ← dist_eq_norm]
      calc
        (‖x (j, m)‖ / Real.sqrt (m + 1 : ℝ)) * q ^ (m + 1)
            ≤ ‖x‖ * q ^ (m + 1) :=
              mul_le_mul_of_nonneg_right ((div_le_self (norm_nonneg _) hsq_ge1).trans hx_le)
                (pow_nonneg hq0 _)
        _ = ‖x‖ * q * q ^ m := by rw [pow_succ']; ring
  let g : DiskIdx n A → ℝ := fun p =>
    ‖if p.1.1 = k.1 then (0 : ℂ)
     else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
       ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)‖
  have hfin : ∀ s : Finset (DiskIdx n A),
      ∑ p ∈ s, g p ≤ ∑ j : { j : Fin n // j ∈ A }, ∑' m : ℕ, g (j, m) := by
    intro s
    let s₂ : Finset ℕ := s.image Prod.snd
    have hsub : s ⊆ Finset.univ ×ˢ s₂ := fun p hp =>
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩
    calc
      ∑ p ∈ s, g p ≤ ∑ p ∈ Finset.univ ×ˢ s₂, g p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      _ = ∑ j, ∑ m ∈ s₂, g (j, m) := Finset.sum_product Finset.univ s₂ g
      _ ≤ ∑ j, ∑' m : ℕ, g (j, m) :=
        Finset.sum_le_sum fun j _ => (hfiber j).sum_le_tsum s₂ (fun _ _ => norm_nonneg _)
  exact (summable_of_sum_le (fun _ => norm_nonneg _) hfin).of_norm

/-- **Boundary Constancy Theorem**: If `x + R_op D A x = rhs_harm D A a`, then on every
boundary circle `∂D_k` (`k ∈ A`), `harmPot D A a x (radialPoint D k.1 θ 0) = bdryVal D A a x k`. -/
theorem harmPot_eq_bdryVal_on_boundary {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {a : { j : Fin n // j ∈ A } → ℝ} {x : DiskHilbert n A}
    (hx : x + R_op D A x = rhs_harm D A a)
    (k : { j : Fin n // j ∈ A }) (θ : ℝ) :
    harmPot D A a x (radialPoint D k.1 θ 0) = bdryVal D A a x k := by
  obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
  have hx_scaled : Memℓp (fun p : DiskIdx n A => ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p) 2 :=
    solution_scaled_memLp D A hx hρ1 hρ_sep
  set z : ℂ := radialPoint D k.1 θ 0
  have hz_eq : z = D.center k.1 + (D.radius k.1 : ℂ) * Complex.exp ((θ : ℂ) * I) := by
    simp [z, radialPoint]
  have hexp_norm : ∀ t : ℝ, ‖Complex.exp ((t : ℂ) * I)‖ = 1 :=
    fun t => Complex.norm_exp_ofReal_mul_I t
  have hrad_dist : ‖z - D.center k.1‖ = D.radius k.1 := by
    rw [hz_eq, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (D.radius_pos k.1).le, hexp_norm, mul_one]
  -- 1. Logarithmic part Fourier expansion on ∂D_k
  have hlog_off_sum : ∀ j : { j : Fin n // j ∈ A }, j.1 ≠ k.1 →
      HasSum (fun l : ℕ =>
        (a j : ℂ) * (((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) *
          ((D.radius k.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (l + 1) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I))
        ((a j : ℂ) * Complex.log (1 + (D.radius k.1 : ℂ) * Complex.exp ((θ : ℂ) * I) /
          (D.center k.1 - D.center j.1))) := by
    intro j hjk
    set w : ℂ := (D.radius k.1 : ℂ) * Complex.exp ((θ : ℂ) * I) / (D.center k.1 - D.center j.1)
    have hw_lt : ‖w‖ < 1 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos k.1).le,
        hexp_norm, mul_one, ← dist_eq_norm]
      have hsep := D.disjoint k.1 j.1 (Ne.symm hjk)
      exact (div_lt_one (by linarith [D.radius_pos k.1, D.radius_pos j.1])).mpr
        (by linarith [D.radius_pos j.1])
    refine ((hasSum_log_one_add_succ hw_lt).mul_left (a j : ℂ)).congr_fun fun l => ?_
    have hexp_pow : (Complex.exp ((θ : ℂ) * I)) ^ (l + 1) =
        Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_nat_mul]; congr 1; ring
    have hw_pow : w ^ (l + 1) =
        ((D.radius k.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (l + 1) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
      simp only [w]; rw [mul_div_right_comm, mul_pow, hexp_pow]
    rw [hw_pow]; ring
  have hlog_l_sum : Summable (fun l : ℕ =>
      (∑ j : { j : Fin n // j ∈ A },
        if j.1 = k.1 then (0 : ℂ)
        else (a j : ℂ) * (((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) *
          ((D.radius k.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (l + 1)) *
        Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) := by
    simp_rw [Finset.sum_mul]
    refine summable_sum fun j _ => ?_
    by_cases hjk : j.1 = k.1
    · simp [hjk]
    · simp only [hjk, ↓reduceIte]; exact (hlog_off_sum j hjk).summable
  have hlog_expand :
      (∑ j : { j : Fin n // j ∈ A }, a j * Real.log (‖z - D.center j.1‖ / D.radius j.1)) =
      (∑ j : { j : Fin n // j ∈ A },
        if j.1 = k.1 then 0 else a j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1)) +
      (∑' l : ℕ,
        (∑ j : { j : Fin n // j ∈ A },
          if j.1 = k.1 then (0 : ℂ)
          else (a j : ℂ) * (((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) *
            ((D.radius k.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (l + 1)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)).re := by
    have hswap :
        (∑' l : ℕ,
          (∑ j : { j : Fin n // j ∈ A },
            if j.1 = k.1 then (0 : ℂ)
            else (a j : ℂ) * (((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) *
              ((D.radius k.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (l + 1)) *
            Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) =
        ∑ j : { j : Fin n // j ∈ A },
          ∑' l : ℕ,
            (if j.1 = k.1 then (0 : ℂ)
             else (a j : ℂ) * (((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) *
               ((D.radius k.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (l + 1)) *
              Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
      simp_rw [Finset.sum_mul]
      refine Summable.tsum_finsetSum fun j _ => ?_
      by_cases hjk : j.1 = k.1
      · simp [hjk]
      · simp only [hjk, ↓reduceIte]; exact (hlog_off_sum j hjk).summable
    rw [hswap, Complex.re_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjk : j.1 = k.1
    · have hjk' : j = k := Subtype.ext hjk
      subst hjk'
      simp only [↓reduceIte, zero_mul, tsum_zero, Complex.zero_re, add_zero, hrad_dist,
        div_self (D.radius_pos j.1).ne', Real.log_one, mul_zero]
    · simp only [hjk, ↓reduceIte]
      rw [(hlog_off_sum j hjk).tsum_eq]
      have hsep := D.disjoint k.1 j.1 (Ne.symm hjk)
      have hne_kj : D.center k.1 - D.center j.1 ≠ 0 :=
        sub_ne_zero.mpr (dist_pos.mp (by linarith [D.radius_pos k.1, D.radius_pos j.1]))
      have hfac : z - D.center j.1 =
          (D.center k.1 - D.center j.1) *
            (1 + (D.radius k.1 : ℂ) * Complex.exp ((θ : ℂ) * I) / (D.center k.1 - D.center j.1)) := by
        rw [hz_eq]; field_simp [hne_kj]; ring
      have h1ne : 1 + (D.radius k.1 : ℂ) * Complex.exp ((θ : ℂ) * I) / (D.center k.1 - D.center j.1) ≠ 0 := by
        intro h0
        have hnorm : ‖(D.radius k.1 : ℂ) * Complex.exp ((θ : ℂ) * I) / (D.center k.1 - D.center j.1)‖ = 1 := by
          have h' : (D.radius k.1 : ℂ) * Complex.exp ((θ : ℂ) * I) / (D.center k.1 - D.center j.1) = -1 := by
            linear_combination h0
          rw [h', norm_neg, norm_one]
        rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos k.1).le,
          hexp_norm, mul_one, ← dist_eq_norm] at hnorm
        have hlt : D.radius k.1 / dist (D.center k.1) (D.center j.1) < 1 :=
          (div_lt_one (by linarith [D.radius_pos k.1, D.radius_pos j.1])).mpr (by linarith [D.radius_pos j.1])
        linarith
      rw [hfac, norm_mul,
        Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hne_kj) (norm_ne_zero_iff.mpr h1ne))
          (D.radius_pos j.1).ne',
        Real.log_mul (norm_ne_zero_iff.mpr hne_kj) (norm_ne_zero_iff.mpr h1ne),
        Real.log_div (norm_ne_zero_iff.mpr hne_kj) (D.radius_pos j.1).ne',
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.log_re]
      ring
  -- 2. Laurent part Fourier expansion on ∂D_k
  have hz_scaled : z ∈ scaledDomain D A ρ := radialPoint_mem_scaledDomain D A hρ1 k.2 θ
  have hlaur_sum : Summable (fun p : DiskIdx n A =>
      (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) / (z - D.center p.1.1)) ^ (p.2 + 1)) :=
    (laurentPart_summableLocallyUniformlyOn_scaledDomain D A hρ1 hx_scaled).summable hz_scaled
  have hdiag_conj_eq : ∀ l : ℕ,
      starRingEnd ℂ ((x (k, l) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius k.1 : ℂ) / (z - D.center k.1)) ^ (l + 1)) =
      (starRingEnd ℂ (x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
        Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
    intro l
    have hrat : (D.radius k.1 : ℂ) / (z - D.center k.1) = Complex.exp (-(θ : ℂ) * I) := by
      rw [hz_eq, add_sub_cancel_left]
      have hr_ne : (D.radius k.1 : ℂ) ≠ 0 := by exact_mod_cast (D.radius_pos k.1).ne'
      rw [div_mul_eq_div_div, div_self hr_ne, one_div, ← Complex.exp_neg]; congr 1; ring
    rw [hrat, ← Complex.exp_nat_mul, map_mul, map_div₀, Complex.conj_ofReal, ← Complex.exp_conj]
    congr 1; congr 1
    simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, map_natCast]; ring
  have hdiag_laur_sum : Summable (fun l : ℕ =>
      (starRingEnd ℂ (x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
        Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) := by
    have h0 := Complex.conjCLE.summable.mpr
      (hlaur_sum.comp_injective (fun l₁ l₂ (h : (k, l₁) = (k, l₂)) => (Prod.mk.inj h).2))
    exact h0.congr hdiag_conj_eq
  have hoff_l_sum : Summable (fun l : ℕ =>
      (starRingEnd ℂ (R_op D A x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
        Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) := by
    have hsum_j_l : ∀ j : { j : Fin n // j ∈ A },
        Summable (fun l : ℕ => ∑' m : ℕ, offDiagMode D A x k θ j m l) :=
      fun j => ((offDiagMode_joint_summable D A x k θ j).of_norm.prod_symm).prod
    exact (summable_sum fun j _ => hsum_j_l j).congr (offDiag_row_tsum_eq_R_op D A x k θ)
  have hoff_each_m : ∀ (j : { j : Fin n // j ∈ A }), j.1 ≠ k.1 → ∀ m : ℕ,
      (x (j, m) / ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius j.1 : ℂ) / (z - D.center j.1)) ^ (m + 1) =
      (x (j, m) / ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius j.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (m + 1) +
      ∑' l : ℕ, offDiagMode D A x k θ j m l := by
    intro j hjk m
    set w : ℂ := (D.radius k.1 : ℂ) * Complex.exp ((θ : ℂ) * I) / (D.center k.1 - D.center j.1)
    have hsep := D.disjoint k.1 j.1 (Ne.symm hjk)
    have hw_lt : ‖w‖ < 1 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos k.1).le,
        hexp_norm, mul_one, ← dist_eq_norm]
      exact (div_lt_one (by linarith [D.radius_pos k.1, D.radius_pos j.1])).mpr
        (by linarith [D.radius_pos j.1])
    have hbin := hasSum_one_div_one_add_pow m hw_lt
    have hne_kj : D.center k.1 - D.center j.1 ≠ 0 :=
      sub_ne_zero.mpr (dist_pos.mp (by linarith [D.radius_pos k.1, D.radius_pos j.1]))
    have hfac : (D.radius j.1 : ℂ) / (z - D.center j.1) =
        ((D.radius j.1 : ℂ) / (D.center k.1 - D.center j.1)) * (1 / (1 + w)) := by
      rw [hz_eq]; simp only [w]; field_simp [hne_kj]; ring
    rw [hfac, mul_pow, one_div_pow, ← mul_assoc, ← hbin.tsum_eq, ← tsum_mul_left,
      (hbin.summable.mul_left _).tsum_eq_zero_add]
    congr 1
    · simp
    · refine tsum_congr fun l => ?_
      simp only [offDiagMode, hjk, ↓reduceIte]
      have hexp_pow : (Complex.exp ((θ : ℂ) * I)) ^ (l + 1) =
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
        rw [← Complex.exp_nat_mul]; congr 1; ring
      have hw_pow : w ^ (l + 1) =
          ((D.radius k.1 : ℂ) ^ (l + 1) / (D.center k.1 - D.center j.1) ^ (l + 1)) *
            Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
        simp only [w]; rw [mul_div_right_comm, mul_pow, div_pow, hexp_pow]
      rw [hw_pow, div_pow, show (D.center k.1 - D.center j.1) ^ (m + l + 2) =
        (D.center k.1 - D.center j.1) ^ (m + 1) * (D.center k.1 - D.center j.1) ^ (l + 1) by
        rw [← pow_add]; congr 1; omega]
      have hne1 : (D.center k.1 - D.center j.1) ^ (m + 1) ≠ 0 := pow_ne_zero _ hne_kj
      have hne2 : (D.center k.1 - D.center j.1) ^ (l + 1) ≠ 0 := pow_ne_zero _ hne_kj
      field_simp [hne1, hne2]
      rw [show m + (l + 1) = m + l + 1 by omega]; ring
  have hconst_sum := const_offDiag_laurent_summable D A x k
  have hlaur_split : laurentPart D A x z =
      (∑' l : ℕ, (x (k, l) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius k.1 : ℂ) / (z - D.center k.1)) ^ (l + 1)) +
      ((∑' p : DiskIdx n A,
        if p.1.1 = k.1 then (0 : ℂ)
        else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)) +
        ∑' l : ℕ, (starRingEnd ℂ (R_op D A x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) := by
    rw [laurentPart, hlaur_sum.tsum_prod, tsum_fintype,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
    congr 1
    have hconst_prod :
        (∑' p : DiskIdx n A,
          if p.1.1 = k.1 then (0 : ℂ)
          else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)) =
        ∑ j ∈ Finset.univ.erase k, ∑' m : ℕ,
          (x (j, m) / ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius j.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (m + 1) := by
      rw [hconst_sum.tsum_prod, tsum_fintype,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      simp only [↓reduceIte, tsum_zero, zero_add]
      refine Finset.sum_congr rfl fun j hj => tsum_congr fun m => ?_
      have hjk : j.1 ≠ k.1 := fun h => Finset.ne_of_mem_erase hj (Subtype.ext h)
      simp [hjk]
    have hoff_prod :
        (∑' l : ℕ, (starRingEnd ℂ (R_op D A x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) =
        ∑ j ∈ Finset.univ.erase k, ∑' m : ℕ, ∑' l : ℕ, offDiagMode D A x k θ j m l := by
      have hsum_j_l : ∀ j : { j : Fin n // j ∈ A },
          Summable (fun l : ℕ => ∑' m : ℕ, offDiagMode D A x k θ j m l) :=
        fun j => ((offDiagMode_joint_summable D A x k θ j).of_norm.prod_symm).prod
      rw [tsum_congr (fun l => (offDiag_row_tsum_eq_R_op D A x k θ l).symm),
        Summable.tsum_finsetSum fun j _ => hsum_j_l j,
        ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
      have hzero_k : (∑' l : ℕ, ∑' m : ℕ, offDiagMode D A x k θ k m l) = 0 := by
        have h1 : ∀ l, (∑' m : ℕ, offDiagMode D A x k θ k m l) = 0 := fun l => by
          rw [show (∑' m : ℕ, offDiagMode D A x k θ k m l) = ∑' _ : ℕ, (0 : ℂ) from
            tsum_congr fun m => by simp [offDiagMode], tsum_zero]
        rw [show (∑' l : ℕ, ∑' m : ℕ, offDiagMode D A x k θ k m l) = ∑' _ : ℕ, (0 : ℂ) from
          tsum_congr h1, tsum_zero]
      rw [hzero_k, zero_add]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hunc : Summable (Function.uncurry (offDiagMode D A x k θ j)) :=
        (offDiagMode_joint_summable D A x k θ j).of_norm
      exact hunc.tsum_comm
    rw [hconst_prod, hoff_prod, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j.1 ≠ k.1 := fun h => Finset.ne_of_mem_erase hj (Subtype.ext h)
    have hs1 : Summable (fun m : ℕ =>
        (x (j, m) / ((Real.sqrt (m + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius j.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (m + 1)) := by
      have h1 := hconst_sum.comp_injective (fun m₁ m₂ (h : (j, m₁) = (j, m₂)) => (Prod.mk.inj h).2)
      refine h1.congr fun m => by simp only [Function.comp_apply, hjk, ↓reduceIte]
    rw [← hs1.tsum_add ((offDiagMode_joint_summable D A x k θ j).of_norm).prod]
    exact tsum_congr (hoff_each_m j hjk)
  -- 3. Combine and cancel all modes l ≥ 0 via hx
  have hdiag_re :
      (∑' l : ℕ, (x (k, l) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius k.1 : ℂ) / (z - D.center k.1)) ^ (l + 1)).re =
      (∑' l : ℕ, (starRingEnd ℂ (x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
        Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)).re := by
    rw [← Complex.conj_re, conj_tsum]
    exact congrArg Complex.re (tsum_congr hdiag_conj_eq)
  have hcancel :
      (∑' l : ℕ,
        (∑ j : { j : Fin n // j ∈ A },
          if j.1 = k.1 then (0 : ℂ)
          else (a j : ℂ) * (((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) *
            ((D.radius k.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (l + 1)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
      ((∑' l : ℕ, (starRingEnd ℂ (x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
       (∑' l : ℕ, (starRingEnd ℂ (R_op D A x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I))) = 0 := by
    rw [← hdiag_laur_sum.tsum_add hoff_l_sum, ← hlog_l_sum.tsum_add (hdiag_laur_sum.add hoff_l_sum)]
    have hzero_l : ∀ l : ℕ,
        (∑ j : { j : Fin n // j ∈ A },
          if j.1 = k.1 then (0 : ℂ)
          else (a j : ℂ) * (((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) *
            ((D.radius k.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (l + 1)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) +
        ((starRingEnd ℂ (x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) +
         (starRingEnd ℂ (R_op D A x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) = 0 := by
      intro l
      have hkl : x (k, l) + R_op D A x (k, l) = rhs_harm_entry D A a (k, l) :=
        congrArg (fun v : DiskHilbert n A => v (k, l)) hx
      have hconj_kl : starRingEnd ℂ (x (k, l)) + starRingEnd ℂ (R_op D A x (k, l)) =
          starRingEnd ℂ (rhs_harm_entry D A a (k, l)) := by
        rw [← map_add, hkl]
      have hterm :
          starRingEnd ℂ (rhs_harm_entry D A a (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ) =
          -(∑ j : { j : Fin n // j ∈ A },
            if j.1 = k.1 then (0 : ℂ)
            else (a j : ℂ) * (((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) *
              ((D.radius k.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (l + 1)) := by
        rw [rhs_harm_entry, map_neg, map_sum, neg_div, Finset.sum_div]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hjk : j.1 = k.1
        · simp [hjk]
        · simp only [hjk, ↓reduceIte, map_mul, Complex.conj_ofReal,
            RingHomCompTriple.comp_apply, RingHom.id_apply]
          have hsq_ne : ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
            exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < l + 1)).ne'
          field_simp [hsq_ne]
      have hcomb_l :
          (starRingEnd ℂ (x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
            Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) +
          (starRingEnd ℂ (R_op D A x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
            Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) =
          (starRingEnd ℂ (rhs_harm_entry D A a (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
            Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
        rw [← hconj_kl]; ring
      rw [hcomb_l, hterm]; ring
    rw [show (∑' l : ℕ, _) = ∑' _ : ℕ, (0 : ℂ) from tsum_congr hzero_l, tsum_zero]
  have hre0 : ((∑' l : ℕ,
        (∑ j : { j : Fin n // j ∈ A },
          if j.1 = k.1 then (0 : ℂ)
          else (a j : ℂ) * (((-1 : ℂ) ^ l) / ((l + 1 : ℝ) : ℂ)) *
            ((D.radius k.1 : ℂ) / (D.center k.1 - D.center j.1)) ^ (l + 1)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
      ((∑' l : ℕ, (starRingEnd ℂ (x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
       (∑' l : ℕ, (starRingEnd ℂ (R_op D A x (k, l)) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
          Complex.exp (((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I)))).re = 0 := by
    rw [hcancel, Complex.zero_re]
  rw [Complex.add_re, Complex.add_re] at hre0
  rw [harmPot, hlog_expand, hlaur_split, Complex.add_re, Complex.add_re, hdiag_re, bdryVal]
  linarith


/-- Cauchy mean-value property for any function `F` holomorphic on `ball c r` and continuous on
`closedBall c r` (`0 < r`). -/
lemma circleAverage_holomorphic {c : ℂ} {r : ℝ} (hr : 0 < r) {F : ℂ → ℂ}
    (hF : DiffContOnCl ℂ F (ball c r)) :
    (((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), F (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) = F c := by
  have hcauchy := hF.circleIntegral_sub_inv_smul (mem_ball_self hr)
  rw [circleIntegral] at hcauchy
  have hintegrand : ∀ θ : ℝ,
      deriv (circleMap c r) θ • ((circleMap c r θ - c)⁻¹ • F (circleMap c r θ)) =
        I * F (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
    intro θ
    rw [deriv_circleMap, circleMap, circleMap, zero_add, add_sub_cancel_left]
    simp only [smul_eq_mul]
    have hr_ne : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
    have hexp_ne : Complex.exp ((θ : ℂ) * I) ≠ 0 := Complex.exp_ne_zero _
    have hmul_ne : (r : ℂ) * Complex.exp ((θ : ℂ) * I) ≠ 0 := mul_ne_zero hr_ne hexp_ne
    have hinv : ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * I) *
        ((r : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ = I := by
      field_simp [hmul_ne]
    calc
      ((r : ℂ) * Complex.exp ((θ : ℂ) * I) * I) *
          (((r : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹ * F (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)))
          = (((r : ℂ) * Complex.exp ((θ : ℂ) * I) * I) *
              ((r : ℂ) * Complex.exp ((θ : ℂ) * I))⁻¹) *
            F (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by ring
      _ = I * F (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by rw [hinv]
  simp_rw [hintegrand] at hcauchy
  rw [intervalIntegral.integral_const_mul] at hcauchy
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
    exact mul_ne_zero (mul_ne_zero two_ne_zero hpi) Complex.I_ne_zero
  have hI_ne : (I : ℂ) ≠ 0 := Complex.I_ne_zero
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hI_eq : I * (∫ θ in (0 : ℝ)..(2 * Real.pi), F (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I))) =
      I * (((2 * Real.pi : ℝ) : ℂ) * F c) := by
    calc
      I * (∫ θ in (0 : ℝ)..(2 * Real.pi), F (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)))
          = (2 * Real.pi * I : ℂ) • F c := hcauchy
      _ = I * (((2 * Real.pi : ℝ) : ℂ) * F c) := by
            simp only [smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]; ring
  have hint_eq := mul_left_cancel₀ hI_ne hI_eq
  rw [hint_eq, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul]

/-- Integral of `exp (-i (m + 1) θ)` over `[0, 2π]` vanishes for every `m : ℕ`. -/
lemma integral_exp_neg_succ_eq_zero (m : ℕ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), Complex.exp (-((m + 1 : ℕ) : ℂ) * (θ : ℂ) * I) = 0 := by
  set c : ℂ := -((m + 1 : ℕ) : ℂ) * I
  have hc_ne : c ≠ 0 := by
    have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact mul_ne_zero (neg_ne_zero.mpr hm) Complex.I_ne_zero
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t : ℝ => c⁻¹ * Complex.exp (c * (t : ℂ)))
        (Complex.exp (-((m + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) θ := by
    intro θ _
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c θ := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_mul c
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp (c * (t : ℂ))) (Complex.exp (c * (θ : ℂ)) * c) θ :=
      h1.cexp
    have h3 := h2.const_mul c⁻¹
    refine h3.congr_deriv ?_
    have hmul : c⁻¹ * (Complex.exp (c * (θ : ℂ)) * c) = Complex.exp (c * (θ : ℂ)) := by
      field_simp [hc_ne]
    rw [hmul]
    congr 1; simp only [c]; ring
  have hcont : Continuous (fun θ : ℝ => Complex.exp (-((m + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) := by
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  have hexp_2pi : Complex.exp (c * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
    have heq : c * ((2 * Real.pi : ℝ) : ℂ) = ((-(m + 1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I) := by
      simp only [c]; push_cast; ring
    rw [heq]
    exact Complex.exp_int_mul_two_pi_mul_I (-(m + 1 : ℤ))
  rw [hexp_2pi]
  simp

/-- **Circle-Average Identity**: For any `r > r_k` such that `closedBall z_k r` is strictly disjoint
from all other disks `D_j` (`j ≠ k`), the circle average of `harmPot D A a x` on `C(z_k, r)`
equals `bdryVal D A a x k + a k * Real.log (r / D.radius k.1)`. -/
theorem harmPot_circleAverage_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a : { j : Fin n // j ∈ A } → ℝ) (x : DiskHilbert n A)
    (k : { j : Fin n // j ∈ A }) {r : ℝ} (hr_gt : D.radius k.1 < r)
    (hr_sep : ∀ j : { j : Fin n // j ∈ A }, j.1 ≠ k.1 →
      r + D.radius j.1 < dist (D.center k.1) (D.center j.1)) :
    (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          harmPot D A a x (D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
      bdryVal D A a x k + a k * Real.log (r / D.radius k.1) := by
  have hr_pos : 0 < r := lt_trans (D.radius_pos k.1) hr_gt
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  have hexp_norm : ∀ θ : ℝ, ‖Complex.exp ((θ : ℂ) * I)‖ = 1 :=
    fun θ => Complex.norm_exp_ofReal_mul_I θ
  -- 1. Logarithmic part circle average
  have hlog_avg : ∀ j : { j : Fin n // j ∈ A },
      IntervalIntegrable (fun θ : ℝ =>
        a j * Real.log (‖D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center j.1‖ /
          D.radius j.1)) MeasureTheory.volume 0 (2 * Real.pi) ∧
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        a j * Real.log (‖D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center j.1‖ /
          D.radius j.1) =
        if j.1 = k.1 then a k * Real.log (r / D.radius k.1)
        else a j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1) := by
    intro j
    by_cases hjk : j.1 = k.1
    · have hjk' : j = k := Subtype.ext hjk
      subst hjk'
      have hconst : (fun θ : ℝ =>
          a j * Real.log (‖D.center j.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center j.1‖ /
            D.radius j.1)) = fun _ => a j * Real.log (r / D.radius j.1) := by
        funext θ
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          hexp_norm, mul_one]
      rw [hconst]
      refine ⟨intervalIntegrable_const, ?_⟩
      simp only [↓reduceIte, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      field_simp [h2pi_pos.ne']
    · have hsep := hr_sep j hjk
      have hd_gt_r : r < dist (D.center k.1) (D.center j.1) := by linarith [D.radius_pos j.1]
      have hd_pos : 0 < dist (D.center k.1) (D.center j.1) := lt_trans hr_pos hd_gt_r
      have hne_kj : D.center k.1 - D.center j.1 ≠ 0 :=
        sub_ne_zero.mpr (dist_pos.mp hd_pos)
      let F_log : ℂ → ℂ := fun z => Complex.log (1 + (z - D.center k.1) / (D.center k.1 - D.center j.1))
      have hF_slit : ∀ z ∈ closedBall (D.center k.1) r,
          1 + (z - D.center k.1) / (D.center k.1 - D.center j.1) ∈ Complex.slitPlane := by
        intro z hz
        rw [Complex.mem_slitPlane_iff]
        left
        have hnorm : ‖(z - D.center k.1) / (D.center k.1 - D.center j.1)‖ < 1 := by
          rw [norm_div, ← dist_eq_norm, ← dist_eq_norm]
          exact (div_lt_one hd_pos).mpr (lt_of_le_of_lt (mem_closedBall.mp hz) hd_gt_r)
        have hre : |((z - D.center k.1) / (D.center k.1 - D.center j.1)).re| < 1 :=
          lt_of_le_of_lt (Complex.abs_re_le_norm _) hnorm
        simp only [Complex.add_re, Complex.one_re]
        linarith [(abs_lt.mp hre).1]
      have hF_diff : DiffContOnCl ℂ F_log (ball (D.center k.1) r) := by
        have hdiff_cb : DifferentiableOn ℂ F_log (closedBall (D.center k.1) r) := by
          intro z hz
          have h1 : DifferentiableAt ℂ (fun w : ℂ => 1 + (w - D.center k.1) / (D.center k.1 - D.center j.1)) z :=
            (differentiableAt_const _).fun_add ((differentiableAt_id.sub_const _).div_const _)
          exact (h1.clog (hF_slit z hz)).differentiableWithinAt
        exact ⟨hdiff_cb.mono ball_subset_closedBall,
          by rw [closure_ball _ hr_pos.ne']; exact hdiff_cb.continuousOn⟩
      have hF_avg := circleAverage_holomorphic hr_pos hF_diff
      have hF_zero : F_log (D.center k.1) = 0 := by simp [F_log]
      rw [hF_zero] at hF_avg
      have hF_int_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi),
          (F_log (D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I))).re) = 0 := by
        have hcont_F : Continuous (fun θ : ℝ => F_log (D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I))) := by
          refine hF_diff.continuousOn.comp_continuous (by fun_prop) fun θ => ?_
          rw [closure_ball _ hr_pos.ne', mem_closedBall, dist_eq_norm, add_sub_cancel_left,
            norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hexp_norm, mul_one]
        have hre_int := Complex.reCLM.intervalIntegral_comp_comm (hcont_F.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
        have h2pi_inv_ne : (((2 * Real.pi : ℝ)⁻¹ : ℂ)) ≠ 0 := by
          exact_mod_cast (inv_pos.mpr h2pi_pos).ne'
        have hint0 : (∫ θ in (0 : ℝ)..(2 * Real.pi),
            F_log (D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I))) = 0 :=
          (mul_eq_zero.mp hF_avg).resolve_left h2pi_inv_ne
        have hre0 := congrArg Complex.re hint0
        simpa [Complex.reCLM_apply] using hre_int.trans hre0
      have hlog_eq : ∀ θ : ℝ,
          a j * Real.log (‖D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center j.1‖ /
            D.radius j.1) =
          a j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1) +
            a j * (F_log (D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I))).re := by
        intro θ
        set z := D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)
        have hz_cb : z ∈ closedBall (D.center k.1) r := by
          rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr_pos.le, hexp_norm, mul_one]
        have h1ne : 1 + (z - D.center k.1) / (D.center k.1 - D.center j.1) ≠ 0 :=
          Complex.slitPlane_ne_zero (hF_slit z hz_cb)
        have hfac : z - D.center j.1 =
            (D.center k.1 - D.center j.1) * (1 + (z - D.center k.1) / (D.center k.1 - D.center j.1)) := by
          field_simp [hne_kj]; ring
        rw [hfac, norm_mul,
          Real.log_div (mul_ne_zero (norm_ne_zero_iff.mpr hne_kj) (norm_ne_zero_iff.mpr h1ne))
            (D.radius_pos j.1).ne',
          Real.log_mul (norm_ne_zero_iff.mpr hne_kj) (norm_ne_zero_iff.mpr h1ne),
          Real.log_div (norm_ne_zero_iff.mpr hne_kj) (D.radius_pos j.1).ne']
        simp only [F_log, Complex.log_re]
        ring
      have hcont_F_re : Continuous (fun θ : ℝ =>
          (F_log (D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I))).re) := by
        refine Complex.continuous_re.comp (hF_diff.continuousOn.comp_continuous (by fun_prop) fun θ => ?_)
        rw [closure_ball _ hr_pos.ne', mem_closedBall, dist_eq_norm, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, hexp_norm, mul_one]
      simp_rw [hlog_eq]
      refine ⟨intervalIntegrable_const.add ((hcont_F_re.intervalIntegrable _ _).const_mul _), ?_⟩
      simp only [hjk, ↓reduceIte]
      rw [intervalIntegral.integral_add intervalIntegrable_const
        ((hcont_F_re.intervalIntegrable _ _).const_mul _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hF_int_zero,
        mul_zero, add_zero, sub_zero, smul_eq_mul]
      field_simp [h2pi_pos.ne']
  -- 2. Laurent part circle average via uniform summability on the circle C(z_k, r)
  let termL : DiskIdx n A → ℝ → ℂ := fun p θ =>
    (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
      ((D.radius p.1.1 : ℂ) / (D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center p.1.1)) ^ (p.2 + 1)
  have htermL_bound : ∃ M : DiskIdx n A → ℝ, Summable M ∧
      ∀ p θ, ‖termL p θ‖ ≤ M p := by
    let q_of : { j : Fin n // j ∈ A } → ℝ := fun j =>
      if j.1 = k.1 then D.radius k.1 / r
      else D.radius j.1 / (dist (D.center k.1) (D.center j.1) - r)
    have hq_lt1 : ∀ j : { j : Fin n // j ∈ A }, 0 ≤ q_of j ∧ q_of j < 1 := by
      intro j
      by_cases hjk : j.1 = k.1
      · simp only [q_of, hjk, ↓reduceIte]
        exact ⟨div_nonneg (D.radius_pos k.1).le hr_pos.le, (div_lt_one hr_pos).mpr hr_gt⟩
      · simp only [q_of, hjk, ↓reduceIte]
        have hsep := hr_sep j hjk
        have hden : 0 < dist (D.center k.1) (D.center j.1) - r := by linarith [D.radius_pos j.1]
        exact ⟨div_nonneg (D.radius_pos j.1).le hden.le, (div_lt_one hden).mpr (by linarith)⟩
    let M : DiskIdx n A → ℝ := fun p => ‖x‖ * q_of p.1 ^ (p.2 + 1)
    have hM_sum : Summable M := by
      have hfiber : ∀ j : { j : Fin n // j ∈ A }, Summable (fun l : ℕ => M (j, l)) := fun j => by
        have heq : (fun l : ℕ => M (j, l)) = fun l => (‖x‖ * q_of j) * (q_of j) ^ l := by
          funext l; simp only [M, pow_succ']; ring
        rw [heq]
        exact (summable_geometric_of_lt_one (hq_lt1 j).1 (hq_lt1 j).2).mul_left _
      have hfin : ∀ s : Finset (DiskIdx n A),
          ∑ p ∈ s, M p ≤ ∑ j : { j : Fin n // j ∈ A }, ∑' l : ℕ, M (j, l) := by
        intro s
        let s₂ : Finset ℕ := s.image Prod.snd
        have hsub : s ⊆ Finset.univ ×ˢ s₂ := fun p hp =>
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩
        calc
          ∑ p ∈ s, M p ≤ ∑ p ∈ Finset.univ ×ˢ s₂, M p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
              mul_nonneg (norm_nonneg x) (pow_nonneg (hq_lt1 p.1).1 _))
          _ = ∑ j, ∑ l ∈ s₂, M (j, l) := Finset.sum_product Finset.univ s₂ M
          _ ≤ ∑ j, ∑' l : ℕ, M (j, l) :=
            Finset.sum_le_sum fun j _ => (hfiber j).sum_le_tsum s₂ (fun _ _ =>
              mul_nonneg (norm_nonneg x) (pow_nonneg (hq_lt1 j).1 _))
      exact summable_of_sum_le (fun p => mul_nonneg (norm_nonneg x) (pow_nonneg (hq_lt1 p.1).1 _)) hfin
    refine ⟨M, hM_sum, fun p θ => ?_⟩
    have hx_le : ‖x p‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x p
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (p.2 + 1 : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (p.2 + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p.2])
    have hrat_le : D.radius p.1.1 / ‖D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center p.1.1‖ ≤
        q_of p.1 := by
      by_cases hpk : p.1.1 = k.1
      · simp only [q_of, hpk, ↓reduceIte]
        rw [add_sub_cancel_left, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
          hexp_norm, mul_one]
      · simp only [q_of, hpk, ↓reduceIte]
        have hsep := hr_sep p.1 hpk
        have hden : 0 < dist (D.center k.1) (D.center p.1.1) - r := by linarith [D.radius_pos p.1.1]
        have htri : dist (D.center k.1) (D.center p.1.1) - r ≤
            ‖D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center p.1.1‖ := by
          have h1 : ‖(D.center k.1 - D.center p.1.1) - (-(r : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≥
              ‖D.center k.1 - D.center p.1.1‖ - ‖-(r : ℂ) * Complex.exp ((θ : ℂ) * I)‖ :=
            norm_sub_norm_le _ _
          have heq : (D.center k.1 - D.center p.1.1) - (-(r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
              D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center p.1.1 := by ring
          rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            hexp_norm, mul_one] at h1
          rwa [dist_eq_norm]
        exact div_le_div_of_nonneg_left (D.radius_pos p.1.1).le hden htri
    simp only [termL, norm_mul, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (D.radius_pos p.1.1).le]
    have hrp := D.radius_pos p.1.1
    exact mul_le_mul ((div_le_self (norm_nonneg _) hsq_ge1).trans hx_le)
      (pow_le_pow_left₀ (div_nonneg hrp.le (norm_nonneg _)) hrat_le _)
      (by positivity) (norm_nonneg x)
  obtain ⟨M, hM_sum, hM_le⟩ := htermL_bound
  have htermL_cont : ∀ p : DiskIdx n A, Continuous (termL p) := by
    intro p
    have hden_ne : ∀ θ : ℝ, D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center p.1.1 ≠ 0 := by
      intro θ h0
      by_cases hpk : p.1.1 = k.1
      · rw [hpk, add_sub_cancel_left] at h0
        have := mul_eq_zero.mp h0
        rcases this with hr0 | hexp0
        · exact hr_pos.ne' (Complex.ofReal_eq_zero.mp hr0)
        · exact Complex.exp_ne_zero _ hexp0
      · have hsep := hr_sep p.1 hpk
        have h1 : D.center k.1 - D.center p.1.1 = -(r : ℂ) * Complex.exp ((θ : ℂ) * I) := by
          linear_combination h0
        have h2 : dist (D.center k.1) (D.center p.1.1) = r := by
          rw [dist_eq_norm, h1, norm_mul, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg hr_pos.le, hexp_norm, mul_one]
        linarith [D.radius_pos p.1.1]
    exact continuous_const.mul ((continuous_const.div (by fun_prop) hden_ne).pow _)
  have hlaur_int_comm :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), laurentPart D A x (D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I))) =
      ∑' p : DiskIdx n A, ∫ θ in (0 : ℝ)..(2 * Real.pi), termL p θ := by
    have h1 := intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ => M p) (fun p => (htermL_cont p).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun θ _ => hM_le p θ)
      (Eventually.of_forall fun _ _ => hM_sum)
      (intervalIntegrable_const (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi))
      (Eventually.of_forall fun θ _ =>
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hM_le p θ) hM_sum).of_norm.hasSum)
    exact h1.tsum_eq.symm
  have htermL_avg : ∀ p : DiskIdx n A,
      (((2 * Real.pi : ℝ)⁻¹ : ℂ)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), termL p θ =
        if p.1.1 = k.1 then 0
        else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1) := by
    intro p
    by_cases hpk : p.1.1 = k.1
    · simp only [hpk, ↓reduceIte]
      have hterm_eq : termL p = fun θ : ℝ =>
          ((x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius k.1 : ℂ) / (r : ℂ)) ^ (p.2 + 1)) *
          Complex.exp (-((p.2 + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
        funext θ
        simp only [termL, hpk, add_sub_cancel_left]
        have hexp_pow : (Complex.exp ((θ : ℂ) * I))⁻¹ ^ (p.2 + 1) =
            Complex.exp (-((p.2 + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
          rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; ring
        rw [div_mul_eq_div_div, div_eq_mul_inv ((D.radius k.1 : ℂ) / (r : ℂ)), mul_pow, hexp_pow]
        ring
      rw [hterm_eq, intervalIntegral.integral_const_mul, integral_exp_neg_succ_eq_zero, mul_zero, mul_zero]
    · simp only [hpk, ↓reduceIte]
      have hsep := hr_sep p.1 hpk
      have hdiff_cb : DifferentiableOn ℂ
          (fun z : ℂ => (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius p.1.1 : ℂ) / (z - D.center p.1.1)) ^ (p.2 + 1))
          (closedBall (D.center k.1) r) := by
        intro z hz
        have hne : z - D.center p.1.1 ≠ 0 := by
          intro h0
          have hz_eq : z = D.center p.1.1 := sub_eq_zero.mp h0
          have hle : dist (D.center p.1.1) (D.center k.1) ≤ r := by
            rw [← hz_eq]; exact mem_closedBall.mp hz
          rw [dist_comm] at hle
          linarith [D.radius_pos p.1.1]
        have hsub : DifferentiableAt ℂ (fun u : ℂ => u - D.center p.1.1) z :=
          differentiableAt_id.sub_const _
        exact ((differentiableAt_const _).fun_mul
          (((differentiableAt_const _).fun_div hsub hne).fun_pow _)).differentiableWithinAt
      have hdc : DiffContOnCl ℂ
          (fun z : ℂ => (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius p.1.1 : ℂ) / (z - D.center p.1.1)) ^ (p.2 + 1))
          (ball (D.center k.1) r) :=
        ⟨hdiff_cb.mono ball_subset_closedBall,
          by rw [closure_ball _ hr_pos.ne']; exact hdiff_cb.continuousOn⟩
      exact circleAverage_holomorphic hr_pos hdc
  -- Combine log and Laurent parts
  have hlaur_cont : Continuous (fun θ : ℝ =>
      laurentPart D A x (D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I))) :=
    continuous_tsum htermL_cont hM_sum hM_le
  have hlaur_avg : (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (laurentPart D A x (D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I))).re =
      (∑' p : DiskIdx n A,
        if p.1.1 = k.1 then (0 : ℂ)
        else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)).re := by
    have hre_int := Complex.reCLM.intervalIntegral_comp_comm (hlaur_cont.intervalIntegrable (μ := MeasureTheory.volume) 0 (2 * Real.pi))
    have hmul_c : (((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          laurentPart D A x (D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        ∑' p : DiskIdx n A,
          if p.1.1 = k.1 then (0 : ℂ)
          else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1) := by
      rw [hlaur_int_comm, ← tsum_mul_left]
      exact tsum_congr htermL_avg
    have hre := congrArg Complex.re hmul_c
    rw [Complex.mul_re, ← Complex.ofReal_inv, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
    simp only [Complex.reCLM_apply] at hre_int
    rw [hre_int]
    exact hre
  have hlog_int_sum :
      IntervalIntegrable (fun θ : ℝ =>
        ∑ j : { j : Fin n // j ∈ A },
          a j * Real.log (‖D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center j.1‖ /
            D.radius j.1)) MeasureTheory.volume 0 (2 * Real.pi) :=
    by
      have h := IntervalIntegrable.sum Finset.univ fun j _ => (hlog_avg j).1
      convert h using 1
      funext θ
      simp
  have hlaur_re_int :
      IntervalIntegrable (fun θ : ℝ =>
        (laurentPart D A x (D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I))).re)
        MeasureTheory.volume 0 (2 * Real.pi) :=
    (Complex.continuous_re.comp hlaur_cont).intervalIntegrable _ _
  simp only [harmPot]
  rw [intervalIntegral.integral_add hlog_int_sum hlaur_re_int,
    mul_add, hlaur_avg,
    intervalIntegral.integral_finsetSum (fun j _ => (hlog_avg j).1),
    Finset.mul_sum]
  have hlog_total :
      (∑ j : { j : Fin n // j ∈ A },
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          a j * Real.log (‖D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center j.1‖ /
            D.radius j.1)) =
      (∑ j : { j : Fin n // j ∈ A },
        if j.1 = k.1 then 0 else a j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1)) +
      a k * Real.log (r / D.radius k.1) := by
    rw [Finset.sum_congr rfl fun j _ => (hlog_avg j).2,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
      ← Finset.add_sum_erase Finset.univ (fun j : { j : Fin n // j ∈ A } =>
        if j.1 = k.1 then 0 else a j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1))
        (Finset.mem_univ k)]
    simp only [↓reduceIte, zero_add]
    have hrest :
        (∑ j ∈ Finset.univ.erase k,
          if j.1 = k.1 then a k * Real.log (r / D.radius k.1)
          else a j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1)) =
        ∑ j ∈ Finset.univ.erase k,
          if j.1 = k.1 then 0 else a j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjk : j.1 ≠ k.1 := fun h => Finset.ne_of_mem_erase hj (Subtype.ext h)
      simp [hjk]
    rw [hrest, add_comm]
  rw [hlog_total, bdryVal]
  ring


/-- Existence of a positive collar width `δ > 0` around disk `k ∈ A` staying strictly disjoint
from all other disks `D_j` (`j ∈ A, j ≠ k`). -/
lemma exists_disk_collar {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (k : Fin n) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ j ∈ A, j ≠ k → (D.radius k + δ) + D.radius j < dist (D.center k) (D.center j) := by
  let S : Finset (Fin n) := A.erase k
  by_cases hS : S.Nonempty
  · let m : ℝ := S.inf' hS (fun j => dist (D.center k) (D.center j) - (D.radius k + D.radius j))
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      have hjk : k ≠ j := (Finset.ne_of_mem_erase hj).symm
      linarith [D.disjoint k j hjk]
    refine ⟨m / 2, half_pos hm_pos, fun j hj hjk => ?_⟩
    have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hjk, hj⟩
    have hle : m ≤ dist (D.center k) (D.center j) - (D.radius k + D.radius j) :=
      Finset.inf'_le _ hjS
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    refine ⟨1, zero_lt_one, fun j hj hjk => ?_⟩
    exfalso
    have hjS : j ∈ S := Finset.mem_erase.mpr ⟨hjk, hj⟩
    rw [hS] at hjS
    exact Finset.notMem_empty j hjS

lemma radialPoint_mem_compl_unionSet_of_collar {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {k : Fin n} {δ s : ℝ} (hs0 : 0 < s) (hsδ : s ≤ δ)
    (hcollar : ∀ j ∈ A, j ≠ k → (D.radius k + δ) + D.radius j < dist (D.center k) (D.center j))
    (θ : ℝ) :
    radialPoint D k θ s ∈ (D.unionSet A)ᶜ := by
  intro hmem
  simp only [DiskFamily.unionSet, DiskFamily.disk, Set.mem_iUnion, mem_closedBall, exists_prop] at hmem
  obtain ⟨j, hj, hle⟩ := hmem
  have hdist_k : dist (radialPoint D k θ s) (D.center k) = D.radius k + s := by
    rw [dist_eq_norm, radialPoint, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [D.radius_pos k]), Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hjk : j = k
  · subst hjk; linarith
  · have hsep := hcollar j hj hjk
    have htri := dist_triangle (D.center k) (radialPoint D k θ s) (D.center j)
    rw [dist_comm (D.center k) (radialPoint D k θ s), hdist_k] at htri
    linarith

lemma radialPoint_mem_closure_compl_unionSet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (k : Fin n) (θ : ℝ) :
    radialPoint D k θ 0 ∈ closure (D.unionSet A)ᶜ := by
  obtain ⟨δ, hδ, hcollar⟩ := exists_disk_collar D A k
  rw [mem_closure_iff_seq_limit]
  refine ⟨fun m : ℕ => radialPoint D k θ (δ / (m + 1 : ℝ)), fun m => ?_, ?_⟩
  · refine radialPoint_mem_compl_unionSet_of_collar D A (by positivity) ?_ hcollar θ
    exact div_le_self hδ.le (by linarith [Nat.cast_nonneg (α := ℝ) m])
  · have htend0 : Tendsto (fun m : ℕ => δ / (m + 1 : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := δ)).mul
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    have hcont : Continuous (fun s : ℝ => radialPoint D k θ s) := by
      unfold radialPoint; fun_prop
    exact (hcont.tendsto 0).comp htend0

/-- A real-valued function `u : ℂ → ℝ` is locally the real part of a holomorphic function on `U`. -/
def IsLocalReHolomorphic (u : ℂ → ℝ) (U : Set ℂ) : Prop :=
  ∀ z₀ ∈ U, ∃ δ : ℝ, 0 < δ ∧ ball z₀ δ ⊆ U ∧
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F (ball z₀ δ) ∧ ∀ z ∈ ball z₀ δ, u z = (F z).re

lemma IsLocalReHolomorphic.continuousOn {u : ℂ → ℝ} {U : Set ℂ}
    (hu : IsLocalReHolomorphic u U) : ContinuousOn u U := by
  intro z₀ hz₀
  obtain ⟨δ, hδ, _, F, hF, hEq⟩ := hu z₀ hz₀
  have hcontF : ContinuousAt (fun z => (F z).re) z₀ :=
    Complex.continuous_re.continuousAt.comp
      ((hF z₀ (mem_ball_self hδ)).continuousWithinAt.continuousAt (ball_mem_nhds z₀ hδ))
  have hcontU : ContinuousAt u z₀ :=
    hcontF.congr (Filter.eventually_of_mem (ball_mem_nhds z₀ hδ) fun z hz => (hEq z hz).symm)
  exact hcontU.continuousWithinAt

/-- **Strong Maximum Principle** for functions locally equal to `Re F` (`F` holomorphic)
on a preconnected open set `U ⊆ ℂ`. -/
theorem strong_max_principle_localReHolomorphic {u : ℂ → ℝ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hu : IsLocalReHolomorphic u U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hmax : ∀ z ∈ U, u z ≤ u z₀) :
    ∀ z ∈ U, u z = u z₀ := by
  let S : Set ℂ := { z ∈ U | u z = u z₀ }
  let T : Set ℂ := { z ∈ U | u z ≠ u z₀ }
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨δ, hδ, hball_sub, F, hF, hEq⟩ := hu z hz.1
    refine ⟨δ, hδ, fun w hw => ⟨hball_sub hw, ?_⟩⟩
    have hexp_diff : DifferentiableOn ℂ (fun y => Complex.exp (F y)) (ball z δ) :=
      fun y hy => (hF y hy).cexp
    have hexp_max : IsMaxOn (fun y => ‖Complex.exp (F y)‖) (ball z δ) z := by
      intro y hy
      change ‖Complex.exp (F y)‖ ≤ ‖Complex.exp (F z)‖
      rw [Complex.norm_exp, Complex.norm_exp, ← hEq y hy, ← hEq z (mem_ball_self hδ)]
      exact Real.exp_le_exp.mpr ((hmax y (hball_sub hy)).trans_eq hz.2.symm)
    have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
      (convex_ball z δ).isPreconnected isOpen_ball hexp_diff (mem_ball_self hδ) hexp_max hw
    have hnorm_eq := congrArg norm hconst
    simp only [Function.const_apply, Complex.norm_exp] at hnorm_eq
    rw [← hEq w hw, ← hEq z (mem_ball_self hδ)] at hnorm_eq
    exact (Real.exp_injective hnorm_eq).trans hz.2
  have hT_open : IsOpen T := by
    have hcont := hu.continuousOn
    rw [Metric.isOpen_iff]
    intro z hz
    have hcont_at : ContinuousAt u z := (hcont z hz.1).continuousAt (hU_open.mem_nhds hz.1)
    have hne_nhds : { w | u w ≠ u z₀ } ∈ 𝓝 z :=
      hcont_at.preimage_mem_nhds (isOpen_ne.mem_nhds hz.2)
    have hinter : U ∩ { w | u w ≠ u z₀ } ∈ 𝓝 z :=
      Filter.inter_mem (hU_open.mem_nhds hz.1) hne_nhds
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hinter
    exact ⟨δ, hδ, hball⟩
  have hcov : U ⊆ S ∪ T := fun z hz => by
    by_cases h : u z = u z₀
    · exact Or.inl ⟨hz, h⟩
    · exact Or.inr ⟨hz, h⟩
  have hdisj : U ∩ (S ∩ T) = ∅ := by
    ext z; simp only [S, T, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    tauto
  rcases isPreconnected_iff_subset_of_disjoint.mp hU_conn S T hS_open hT_open hcov hdisj with hUS | hUT
  · exact fun z hz => (hUS hz).2
  · exfalso; exact (hUT hz₀).2 rfl

/-- **Strong Minimum Principle** for functions locally equal to `Re F` (`F` holomorphic). -/
theorem strong_min_principle_localReHolomorphic {u : ℂ → ℝ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hu : IsLocalReHolomorphic u U)
    {z₀ : ℂ} (hz₀ : z₀ ∈ U) (hmin : ∀ z ∈ U, u z₀ ≤ u z) :
    ∀ z ∈ U, u z = u z₀ := by
  have hneg : IsLocalReHolomorphic (fun z => -u z) U := by
    intro z hz
    obtain ⟨δ, hδ, hsub, F, hF, hEq⟩ := hu z hz
    exact ⟨δ, hδ, hsub, fun w => -F w, hF.neg, fun w hw => by simp [hEq w hw]⟩
  have h := strong_max_principle_localReHolomorphic hU_open hU_conn hneg hz₀
    (fun z hz => neg_le_neg (hmin z hz))
  intro z hz
  linarith [h z hz]

/-- Every point of `closure (D.unionSet A)ᶜ \ (D.unionSet A)ᶜ` lies on `∂D_j` for some `j ∈ A`. -/
lemma mem_boundary_circle_of_mem_closure_sdiff {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {z : ℂ} (hz_cl : z ∈ closure (D.unionSet A)ᶜ) (hz_not : z ∉ (D.unionSet A)ᶜ) :
    ∃ (j : { j : Fin n // j ∈ A }) (θ : ℝ), z = radialPoint D j.1 θ 0 := by
  rw [Set.mem_compl_iff, not_not] at hz_not
  simp only [DiskFamily.unionSet, DiskFamily.disk, Set.mem_iUnion, mem_closedBall, exists_prop] at hz_not
  obtain ⟨j, hj, hle⟩ := hz_not
  have heq : dist z (D.center j) = D.radius j := by
    refine le_antisymm hle ?_
    by_contra hlt
    push Not at hlt
    have hball_sub : ball (D.center j) (D.radius j) ⊆ D.unionSet A := fun w hw =>
      Set.mem_biUnion hj (ball_subset_closedBall hw)
    have hmem_nhds : D.unionSet A ∈ 𝓝 z :=
      Filter.mem_of_superset (isOpen_ball.mem_nhds hlt) hball_sub
    have hnot_cl : z ∉ closure (D.unionSet A)ᶜ := by
      rw [mem_closure_iff_nhds]
      push Not
      exact ⟨D.unionSet A, hmem_nhds, by simp⟩
    exact hnot_cl hz_cl
  refine ⟨⟨j, hj⟩, Complex.arg (z - D.center j), ?_⟩
  rw [radialPoint, add_zero]
  have hnorm : ‖z - D.center j‖ = D.radius j := by rwa [← dist_eq_norm]
  have hpolar := Complex.norm_mul_exp_arg_mul_I (z - D.center j)
  rw [hnorm] at hpolar
  linear_combination hpolar.symm

/-- **Exterior Maximum Principle Including `∞`**. -/
theorem exterior_max_principle {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} (hAne : A.Nonempty)
    {u : ℂ → ℝ} {M : ℝ}
    (hu_cont : ContinuousOn u (closure (D.unionSet A)ᶜ))
    (hu_harm : IsLocalReHolomorphic u (D.unionSet A)ᶜ)
    (hu_inf : ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 ε) ∧
      ∀ w ∈ ball (0 : ℂ) ε, w ≠ 0 → w⁻¹ ∈ (D.unionSet A)ᶜ ∧ u w⁻¹ = (G w).re)
    (hbdry : ∀ j : { j : Fin n // j ∈ A }, ∀ θ : ℝ, u (radialPoint D j.1 θ 0) ≤ M) :
    (∀ z ∈ (D.unionSet A)ᶜ, u z ≤ M) ∧
    (∀ z₀ ∈ (D.unionSet A)ᶜ, u z₀ = M → ∀ z ∈ closure (D.unionSet A)ᶜ, u z = M) := by
  have hΩ_open : IsOpen (D.unionSet A)ᶜ := (D.isCompact_unionSet A).isClosed.isOpen_compl
  have hΩ_conn : IsPreconnected (D.unionSet A)ᶜ := (isConnected_compl_unionSet D A).isPreconnected
  have hle_M : ∀ z ∈ (D.unionSet A)ᶜ, u z ≤ M := by
    obtain ⟨ε, hε, G, hG_diff, hG_eq⟩ := hu_inf
    obtain ⟨R₀, hR₀⟩ := (D.isBounded_unionSet A).subset_closedBall (0 : ℂ)
    let R : ℝ := max (max R₀ 0 + 1) (2 / ε)
    have hR_pos : 0 < R := lt_of_lt_of_le (by linarith [le_max_right R₀ 0]) (le_max_left _ _)
    have hR_gt_R0 : R₀ < R := lt_of_lt_of_le (by linarith [le_max_left R₀ 0]) (le_max_left _ _)
    have hRinv_lt : R⁻¹ < ε := by
      have h1 : 2 / ε ≤ R := le_max_right _ _
      have h2 : 2 ≤ R * ε := (div_le_iff₀ hε).mp h1
      rw [inv_eq_one_div, div_lt_iff₀ hR_pos]
      linarith
    have hRinv_pos : 0 < R⁻¹ := inv_pos.mpr hR_pos
    have hout_Ω : ∀ z : ℂ, R ≤ ‖z‖ → z ∈ (D.unionSet A)ᶜ := by
      intro z hz hmem
      have hle : ‖z‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hR₀ hmem
      linarith
    let K₁ : Set ℂ := closure (D.unionSet A)ᶜ ∩ closedBall 0 R
    have hK₁_comp : IsCompact K₁ := (isCompact_closedBall (0 : ℂ) R).inter_left isClosed_closure
    have hK₁_ne : K₁.Nonempty := by
      refine ⟨(R : ℂ), subset_closure (hout_Ω (R : ℂ) ?_), ?_⟩
      · rw [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      · simp [mem_closedBall, dist_zero_right, Real.norm_of_nonneg hR_pos.le]
    obtain ⟨z₁, hz₁K, hz₁max⟩ := hK₁_comp.exists_isMaxOn hK₁_ne (hu_cont.mono Set.inter_subset_left)
    let K₂ : Set ℂ := closedBall (0 : ℂ) R⁻¹
    have hK₂_sub : K₂ ⊆ ball (0 : ℂ) ε := closedBall_subset_ball hRinv_lt
    have hG_re_cont : ContinuousOn (fun w => (G w).re) K₂ :=
      Complex.continuous_re.comp_continuousOn (hG_diff.continuousOn.mono hK₂_sub)
    obtain ⟨w₂, hw₂K, hw₂max⟩ := (isCompact_closedBall (0 : ℂ) R⁻¹).exists_isMaxOn
      ⟨0, mem_closedBall_self hRinv_pos.le⟩ hG_re_cont
    set μ : ℝ := max (u z₁) (G w₂).re
    have hle_μ_Ω : ∀ z ∈ (D.unionSet A)ᶜ, u z ≤ μ := by
      intro z hz
      by_cases hzn : ‖z‖ ≤ R
      · exact (hz₁max ⟨subset_closure hz, by simpa [mem_closedBall, dist_zero_right] using hzn⟩).trans
          (le_max_left _ _)
      · push Not at hzn
        have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hzn; linarith
        have hzinv_mem : z⁻¹ ∈ K₂ := by
          simp only [K₂, mem_closedBall, dist_zero_right, norm_inv]
          exact inv_anti₀ hR_pos hzn.le
        have hEq := (hG_eq z⁻¹ (hK₂_sub hzinv_mem) (inv_ne_zero hz0)).2
        rw [inv_inv] at hEq
        rw [hEq]
        exact (hw₂max hzinv_mem).trans (le_max_right _ _)
    have hμ_le_of_attained : ∀ z₀ ∈ (D.unionSet A)ᶜ, u z₀ = μ → μ ≤ M := by
      intro z₀ hz₀ hEq
      have hconst_Ω : ∀ z ∈ (D.unionSet A)ᶜ, u z = μ := fun z hz =>
        (strong_max_principle_localReHolomorphic hΩ_open hΩ_conn hu_harm hz₀
          (fun w hw => (hle_μ_Ω w hw).trans_eq hEq.symm) z hz).trans hEq
      have hconst_cl : ∀ z ∈ closure (D.unionSet A)ᶜ, u z = μ := by
        intro z hz
        obtain ⟨s, hsΩ, hstend⟩ := mem_closure_iff_seq_limit.mp hz
        have hu_tend : Tendsto (u ∘ s) atTop (𝓝 (u z)) :=
          (hu_cont z hz).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hstend
              (Eventually.of_forall fun k => subset_closure (hsΩ k)))
        have hc_tend : Tendsto (u ∘ s) atTop (𝓝 μ) := by
          have : u ∘ s = fun _ => μ := funext fun k => hconst_Ω (s k) (hsΩ k)
          rw [this]; exact tendsto_const_nhds
        exact tendsto_nhds_unique hu_tend hc_tend
      obtain ⟨j, hj⟩ := hAne
      have hbd_eq : u (radialPoint D j 0 0) = μ :=
        hconst_cl _ (radialPoint_mem_closure_compl_unionSet D A j 0)
      linarith [hbdry ⟨j, hj⟩ 0]
    have hμ_le : μ ≤ M := by
      rcases le_total (u z₁) (G w₂).re with hle | hle
      · have hμ_eq : μ = (G w₂).re := max_eq_right hle
        by_cases hw₂_ball : w₂ ∈ ball (0 : ℂ) R⁻¹
        · have hG_harm : IsLocalReHolomorphic (fun w => (G w).re) (ball (0 : ℂ) R⁻¹) := by
            intro w hw
            obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp isOpen_ball w hw
            exact ⟨δ, hδ, hsub, G, hG_diff.mono (hsub.trans (ball_subset_closedBall.trans hK₂_sub)),
              fun _ _ => rfl⟩
          have hG_const := strong_max_principle_localReHolomorphic isOpen_ball
            (convex_ball (0 : ℂ) R⁻¹).isPreconnected hG_harm hw₂_ball
            (fun w hw => hw₂max (ball_subset_closedBall hw))
          let w₁ : ℂ := ((R⁻¹ / 2 : ℝ) : ℂ)
          have hw₁_ball : w₁ ∈ ball (0 : ℂ) R⁻¹ := by
            simp only [w₁, mem_ball, dist_zero_right, Complex.norm_real,
              Real.norm_of_nonneg (half_pos hRinv_pos).le]
            linarith
          have hw₁_ne : w₁ ≠ 0 := by
            dsimp only [w₁]; exact_mod_cast (half_pos hRinv_pos).ne'
          have hspec := hG_eq w₁ (hK₂_sub (ball_subset_closedBall hw₁_ball)) hw₁_ne
          exact hμ_le_of_attained w₁⁻¹ hspec.1 (hspec.2.trans ((hG_const w₁ hw₁_ball).trans hμ_eq.symm))
        · have hw₂_ne : w₂ ≠ 0 := by
            intro h0; rw [h0] at hw₂_ball; exact hw₂_ball (mem_ball_self hRinv_pos)
          have hspec := hG_eq w₂ (hK₂_sub hw₂K) hw₂_ne
          exact hμ_le_of_attained w₂⁻¹ hspec.1 (hspec.2.trans hμ_eq.symm)
      · have hμ_eq : μ = u z₁ := max_eq_left hle
        by_cases hz₁_Ω : z₁ ∈ (D.unionSet A)ᶜ
        · exact hμ_le_of_attained z₁ hz₁_Ω hμ_eq.symm
        · obtain ⟨j, θ, rfl⟩ := mem_boundary_circle_of_mem_closure_sdiff D A hz₁K.1 hz₁_Ω
          rw [hμ_eq]
          exact hbdry j θ
    exact fun z hz => (hle_μ_Ω z hz).trans hμ_le
  refine ⟨hle_M, fun z₀ hz₀ hEq => ?_⟩
  have hconst_Ω : ∀ z ∈ (D.unionSet A)ᶜ, u z = M := fun z hz =>
    (strong_max_principle_localReHolomorphic hΩ_open hΩ_conn hu_harm hz₀
      (fun w hw => (hle_M w hw).trans_eq hEq.symm) z hz).trans hEq
  intro z hz
  obtain ⟨s, hsΩ, hstend⟩ := mem_closure_iff_seq_limit.mp hz
  have hu_tend : Tendsto (u ∘ s) atTop (𝓝 (u z)) :=
    (hu_cont z hz).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within s hstend
        (Eventually.of_forall fun k => subset_closure (hsΩ k)))
  have hc_tend : Tendsto (u ∘ s) atTop (𝓝 M) := by
    have : u ∘ s = fun _ => M := funext fun k => hconst_Ω (s k) (hsΩ k)
    rw [this]; exact tendsto_const_nhds
  exact tendsto_nhds_unique hu_tend hc_tend

/-- **Exterior Minimum Principle Including `∞`**. -/
theorem exterior_min_principle {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} (hAne : A.Nonempty)
    {u : ℂ → ℝ} {m : ℝ}
    (hu_cont : ContinuousOn u (closure (D.unionSet A)ᶜ))
    (hu_harm : IsLocalReHolomorphic u (D.unionSet A)ᶜ)
    (hu_inf : ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 ε) ∧
      ∀ w ∈ ball (0 : ℂ) ε, w ≠ 0 → w⁻¹ ∈ (D.unionSet A)ᶜ ∧ u w⁻¹ = (G w).re)
    (hbdry : ∀ j : { j : Fin n // j ∈ A }, ∀ θ : ℝ, m ≤ u (radialPoint D j.1 θ 0)) :
    (∀ z ∈ (D.unionSet A)ᶜ, m ≤ u z) ∧
    (∀ z₀ ∈ (D.unionSet A)ᶜ, u z₀ = m → ∀ z ∈ closure (D.unionSet A)ᶜ, u z = m) := by
  have hneg_harm : IsLocalReHolomorphic (fun z => -u z) (D.unionSet A)ᶜ := by
    intro z hz
    obtain ⟨δ, hδ, hsub, F, hF, hEq⟩ := hu_harm z hz
    exact ⟨δ, hδ, hsub, fun w => -F w, hF.neg, fun w hw => by simp [hEq w hw]⟩
  have hneg_inf : ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 ε) ∧
      ∀ w ∈ ball (0 : ℂ) ε, w ≠ 0 → w⁻¹ ∈ (D.unionSet A)ᶜ ∧ -u w⁻¹ = (G w).re := by
    obtain ⟨ε, hε, G, hG, hEq⟩ := hu_inf
    exact ⟨ε, hε, fun w => -G w, hG.neg, fun w hw hw0 =>
      ⟨(hEq w hw hw0).1, by simp [(hEq w hw hw0).2]⟩⟩
  obtain ⟨h1, h2⟩ := exterior_max_principle D hAne (M := -m) hu_cont.neg hneg_harm hneg_inf
    (fun j θ => neg_le_neg (hbdry j θ))
  refine ⟨fun z hz => ?_, fun z₀ hz₀ hEq z hz => ?_⟩
  · have h := h1 z hz; simp only [Pi.neg_apply] at h; linarith
  · have h := h2 z₀ hz₀ (by simp only [Pi.neg_apply]; linarith) z hz
    simp only [Pi.neg_apply] at h; linarith


/-- A holomorphic function on a connected open set `U` whose real part vanishes identically is
locally constant, hence constant on `U`. -/
lemma eq_const_of_differentiableOn_re_eq_zero {f : ℂ → ℂ} {U : Set ℂ}
    (hU_open : IsOpen U) (hU_conn : IsPreconnected U) (hf : DifferentiableOn ℂ f U)
    (hre : ∀ z ∈ U, (f z).re = 0) {z₀ : ℂ} (hz₀ : z₀ ∈ U) :
    ∀ z ∈ U, f z = f z₀ := by
  have hexp_const : ∀ z ∈ U, Complex.exp (f z) = Complex.exp (f z₀) := by
    have hexp_diff : DifferentiableOn ℂ (fun w => Complex.exp (f w)) U :=
      fun w hw => (hf w hw).cexp
    have hmax : IsMaxOn (fun w => ‖Complex.exp (f w)‖) U z₀ := fun w hw => by
      simp [Complex.norm_exp, hre w hw, hre z₀ hz₀]
    exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hU_conn hU_open hexp_diff hz₀ hmax
  have hderiv_zero : ∀ z ∈ U, deriv f z = 0 := by
    intro z hz
    have hf_at : DifferentiableAt ℂ f z := (hf z hz).differentiableAt (hU_open.mem_nhds hz)
    have hcexp : HasDerivAt (fun w => Complex.exp (f w)) (Complex.exp (f z) * deriv f z) z :=
      hf_at.hasDerivAt.cexp
    have hconst_d : HasDerivAt (fun _ : ℂ => Complex.exp (f z₀)) 0 z := hasDerivAt_const z _
    have hconst_d' : HasDerivAt (fun w => Complex.exp (f w)) 0 z :=
      hconst_d.congr_of_eventuallyEq (Filter.eventually_of_mem (hU_open.mem_nhds hz) hexp_const)
    have hmul0 : Complex.exp (f z) * deriv f z = 0 := hcexp.unique hconst_d'
    exact (mul_eq_zero.mp hmul0).resolve_left (Complex.exp_ne_zero _)
  exact fun z hz => hU_open.is_const_of_deriv_eq_zero hU_conn hf hderiv_zero hz hz₀

/-- **Laurent Coefficient Uniqueness**: If `laurentPart D A x z = 0` for all `z ∈ (D.unionSet A)ᶜ`,
then `x = 0`. -/
lemma eq_zero_of_laurentPart_eq_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {x : DiskHilbert n A} (hzero : ∀ z ∈ (D.unionSet A)ᶜ, laurentPart D A x z = 0) :
    x = 0 := by
  ext ⟨k, l⟩
  obtain ⟨δ, hδ, hcollar⟩ := exists_disk_collar D A k.1
  let r : ℝ := D.radius k.1 + δ / 2
  have hr_gt : D.radius k.1 < r := by dsimp only [r]; linarith
  have hr_pos : 0 < r := lt_trans (D.radius_pos k.1) hr_gt
  have hr_sep : ∀ j : { j : Fin n // j ∈ A }, j.1 ≠ k.1 →
      r + D.radius j.1 < dist (D.center k.1) (D.center j.1) := fun j hjk => by
    have := hcollar j.1 j.2 hjk; dsimp only [r]; linarith
  have hcircle_Ω : ∀ θ : ℝ, D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ (D.unionSet A)ᶜ :=
    fun θ => by
      have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ
      simpa [radialPoint, r] using h
  -- Integrate `(z - z_k)^l * laurentPart D A x z` around `C(z_k, r)` term by term
  let g : DiskIdx n A → ℝ → ℂ := fun p θ =>
    deriv (circleMap (D.center k.1) r) θ •
      ((circleMap (D.center k.1) r θ - D.center k.1) ^ l *
        ((x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) / (circleMap (D.center k.1) r θ - D.center p.1.1)) ^ (p.2 + 1)))
  have hbound : ∃ M : DiskIdx n A → ℝ, Summable M ∧ ∀ p θ, ‖g p θ‖ ≤ M p := by
    let q_of : { j : Fin n // j ∈ A } → ℝ := fun j =>
      if j.1 = k.1 then D.radius k.1 / r
      else D.radius j.1 / (dist (D.center k.1) (D.center j.1) - r)
    have hq_lt1 : ∀ j : { j : Fin n // j ∈ A }, 0 ≤ q_of j ∧ q_of j < 1 := by
      intro j
      by_cases hjk : j.1 = k.1
      · simp only [q_of, hjk, ↓reduceIte]
        exact ⟨div_nonneg (D.radius_pos k.1).le hr_pos.le, (div_lt_one hr_pos).mpr hr_gt⟩
      · simp only [q_of, hjk, ↓reduceIte]
        have hsep := hr_sep j hjk
        have hden : 0 < dist (D.center k.1) (D.center j.1) - r := by linarith [D.radius_pos j.1]
        exact ⟨div_nonneg (D.radius_pos j.1).le hden.le, (div_lt_one hden).mpr (by linarith)⟩
    let M : DiskIdx n A → ℝ := fun p => (r * r ^ l * ‖x‖) * q_of p.1 ^ (p.2 + 1)
    have hM_sum : Summable M := by
      have hfiber : ∀ j : { j : Fin n // j ∈ A }, Summable (fun m : ℕ => M (j, m)) := fun j => by
        have heq : (fun m : ℕ => M (j, m)) = fun m => ((r * r ^ l * ‖x‖) * q_of j) * (q_of j) ^ m := by
          funext m; simp only [M, pow_succ']; ring
        rw [heq]
        exact (summable_geometric_of_lt_one (hq_lt1 j).1 (hq_lt1 j).2).mul_left _
      have hfin : ∀ s : Finset (DiskIdx n A),
          ∑ p ∈ s, M p ≤ ∑ j : { j : Fin n // j ∈ A }, ∑' m : ℕ, M (j, m) := by
        intro s
        let s₂ : Finset ℕ := s.image Prod.snd
        have hsub : s ⊆ Finset.univ ×ˢ s₂ := fun p hp =>
          Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩
        calc
          ∑ p ∈ s, M p ≤ ∑ p ∈ Finset.univ ×ˢ s₂, M p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ =>
              mul_nonneg (by positivity) (pow_nonneg (hq_lt1 p.1).1 _))
          _ = ∑ j, ∑ m ∈ s₂, M (j, m) := Finset.sum_product Finset.univ s₂ M
          _ ≤ ∑ j, ∑' m : ℕ, M (j, m) :=
            Finset.sum_le_sum fun j _ => (hfiber j).sum_le_tsum s₂ (fun _ _ =>
              mul_nonneg (by positivity) (pow_nonneg (hq_lt1 j).1 _))
      exact summable_of_sum_le (fun p => mul_nonneg (by positivity) (pow_nonneg (hq_lt1 p.1).1 _)) hfin
    refine ⟨M, hM_sum, fun p θ => ?_⟩
    have hx_le : ‖x p‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x p
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (p.2 + 1 : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (p.2 + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p.2])
    have hderiv_norm : ‖deriv (circleMap (D.center k.1) r) θ‖ = r := by
      rw [deriv_circleMap, circleMap, zero_add, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
    have hsub_k_norm : ‖circleMap (D.center k.1) r θ - D.center k.1‖ = r := by
      rw [circleMap, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hrat_le : D.radius p.1.1 / ‖circleMap (D.center k.1) r θ - D.center p.1.1‖ ≤ q_of p.1 := by
      by_cases hpk : p.1.1 = k.1
      · simp only [q_of, hpk, ↓reduceIte, hsub_k_norm]; exact le_rfl
      · simp only [q_of, hpk, ↓reduceIte]
        have hsep := hr_sep p.1 hpk
        have hden : 0 < dist (D.center k.1) (D.center p.1.1) - r := by linarith [D.radius_pos p.1.1]
        have htri : dist (D.center k.1) (D.center p.1.1) - r ≤
            ‖circleMap (D.center k.1) r θ - D.center p.1.1‖ := by
          have h1 := norm_sub_norm_le (D.center k.1 - D.center p.1.1)
            (-(r : ℂ) * Complex.exp ((θ : ℂ) * I))
          have heq : (D.center k.1 - D.center p.1.1) - (-(r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
              circleMap (D.center k.1) r θ - D.center p.1.1 := by simp [circleMap]; ring
          rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one] at h1
          rwa [dist_eq_norm]
        exact div_le_div_of_nonneg_left (D.radius_pos p.1.1).le hden htri
    simp only [g, smul_eq_mul, norm_mul, norm_pow, norm_div, hderiv_norm, hsub_k_norm,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (D.radius_pos p.1.1).le]
    have hrp := D.radius_pos p.1.1
    calc
      r * (r ^ l * (‖x p‖ / Real.sqrt (p.2 + 1 : ℝ) *
          (D.radius p.1.1 / ‖circleMap (D.center k.1) r θ - D.center p.1.1‖) ^ (p.2 + 1)))
          = (r * r ^ l) * (‖x p‖ / Real.sqrt (p.2 + 1 : ℝ) *
              (D.radius p.1.1 / ‖circleMap (D.center k.1) r θ - D.center p.1.1‖) ^ (p.2 + 1)) := by ring
      _ ≤ (r * r ^ l) * (‖x‖ * q_of p.1 ^ (p.2 + 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul ((div_le_self (norm_nonneg _) hsq_ge1).trans hx_le)
              (pow_le_pow_left₀ (div_nonneg hrp.le (norm_nonneg _)) hrat_le _)
              (by positivity) (norm_nonneg x)
      _ = M p := by simp only [M]; ring
  obtain ⟨M, hM_sum, hM_le⟩ := hbound
  have hg_cont : ∀ p : DiskIdx n A, Continuous (g p) := by
    intro p
    have hden_ne : ∀ θ : ℝ, circleMap (D.center k.1) r θ - D.center p.1.1 ≠ 0 := by
      intro θ h0
      have hΩ := hcircle_Ω θ
      apply hΩ
      have hz_eq : D.center k.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) = D.center p.1.1 :=
        sub_eq_zero.mp (by simpa [circleMap] using h0)
      rw [hz_eq]
      exact Set.mem_biUnion p.1.2 (mem_closedBall_self (D.radius_pos p.1.1).le)
    simp only [g, deriv_circleMap, smul_eq_mul]
    have hc1 : Continuous (fun θ : ℝ => circleMap 0 r θ * I) := by unfold circleMap; fun_prop
    have hc2 : Continuous (fun θ : ℝ => (circleMap (D.center k.1) r θ - D.center k.1) ^ l) := by
      unfold circleMap; fun_prop
    have hc3 : Continuous (fun θ : ℝ => (D.radius p.1.1 : ℂ) / (circleMap (D.center k.1) r θ - D.center p.1.1)) :=
      continuous_const.div (by unfold circleMap; fun_prop) hden_ne
    exact hc1.mul (hc2.mul (continuous_const.mul (hc3.pow _)))
  have hsum_int :
      (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' p : DiskIdx n A, g p θ) =
      ∑' p : DiskIdx n A, ∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ := by
    have h1 := intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ => M p) (fun p => (hg_cont p).aestronglyMeasurable)
      (fun p => Eventually.of_forall fun θ _ => hM_le p θ)
      (Eventually.of_forall fun _ _ => hM_sum)
      (intervalIntegrable_const (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi))
      (Eventually.of_forall fun θ _ =>
        (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hM_le p θ) hM_sum).of_norm.hasSum)
    exact h1.tsum_eq.symm
  have hLHS_zero : (∫ θ in (0 : ℝ)..(2 * Real.pi), ∑' p : DiskIdx n A, g p θ) = 0 := by
    have hpt : ∀ θ : ℝ, (∑' p : DiskIdx n A, g p θ) = 0 := by
      intro θ
      have hfactor : (∑' p : DiskIdx n A, g p θ) =
          deriv (circleMap (D.center k.1) r) θ *
            ((circleMap (D.center k.1) r θ - D.center k.1) ^ l *
              laurentPart D A x (circleMap (D.center k.1) r θ)) := by
        simp only [g, smul_eq_mul, laurentPart]
        rw [← tsum_mul_left, ← tsum_mul_left]
      rw [hfactor, hzero (circleMap (D.center k.1) r θ) (hcircle_Ω θ), mul_zero, mul_zero]
    simp [hpt]
  -- Evaluate each circle integral `∫ θ, g p θ = ∮ (z - z_k)^l * term_p dz`
  have hterm_int : ∀ p : DiskIdx n A,
      (∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ) =
        if p = (k, l) then
          (2 * Real.pi * I : ℂ) * ((x (k, l) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius k.1 : ℂ) ^ (l + 1)))
        else 0 := by
    intro p
    have hcircle_eq : (∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ) =
        ∮ z in C(D.center k.1, r),
          (z - D.center k.1) ^ l *
            ((x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
              ((D.radius p.1.1 : ℂ) / (z - D.center p.1.1)) ^ (p.2 + 1)) := rfl
    rw [hcircle_eq]
    by_cases hp : p = (k, l)
    · subst hp
      simp only [↓reduceIte]
      have hrew : (fun z : ℂ => (z - D.center k.1) ^ l *
          ((x (k, l) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius k.1 : ℂ) / (z - D.center k.1)) ^ (l + 1))) =
          fun z => ((x (k, l) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius k.1 : ℂ) ^ (l + 1))) * (z - D.center k.1)⁻¹ := by
        funext z
        by_cases hzk : z - D.center k.1 = 0
        · simp [hzk, zero_pow (Nat.succ_ne_zero l)]
        · rw [div_pow, pow_succ]
          field_simp [hzk]
          rw [pow_succ]; ring
      rw [hrew, circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hr_pos)]
      ring
    · simp only [hp, ↓reduceIte]
      by_cases hpk : p.1 = k
      · have hne_l : p.2 ≠ l := fun h => hp (Prod.ext hpk h)
        have hrew : ∀ z ∈ sphere (D.center k.1) r,
            (z - D.center k.1) ^ l *
              ((x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
                ((D.radius p.1.1 : ℂ) / (z - D.center p.1.1)) ^ (p.2 + 1)) =
            ((x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
              ((D.radius p.1.1 : ℂ) ^ (p.2 + 1))) *
              (z - D.center k.1) ^ ((l : ℤ) - (p.2 + 1 : ℤ)) := by
          intro z hz
          have hzk : z - D.center k.1 ≠ 0 := by
            intro h0
            have : dist z (D.center k.1) = 0 := by rw [dist_eq_norm, h0, norm_zero]
            rw [mem_sphere.mp hz] at this
            linarith
          have hcast : ((l : ℤ) - (p.2 + 1 : ℤ)) = (l : ℤ) - ((p.2 + 1 : ℕ) : ℤ) := by
            push_cast; ring
          rw [hpk, hcast, div_pow, zpow_sub₀ hzk, zpow_natCast, zpow_natCast]
          ring
        rw [circleIntegral.integral_congr hr_pos.le hrew, circleIntegral.integral_const_mul]
        have hexp_ne : ((l : ℤ) - (p.2 + 1 : ℤ)) ≠ -1 := by omega
        rw [circleIntegral.integral_sub_zpow_of_ne hexp_ne, mul_zero]
      · have hpk' : p.1.1 ≠ k.1 := fun h => hpk (Subtype.ext h)
        have hsep := hr_sep p.1 hpk'
        have hdiff_cb : DifferentiableOn ℂ
            (fun z : ℂ => (z - D.center k.1) ^ l *
              ((x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
                ((D.radius p.1.1 : ℂ) / (z - D.center p.1.1)) ^ (p.2 + 1)))
            (closedBall (D.center k.1) r) := by
          intro z hz
          have hne : z - D.center p.1.1 ≠ 0 := by
            intro h0
            have hz_eq : z = D.center p.1.1 := sub_eq_zero.mp h0
            have hle : dist (D.center p.1.1) (D.center k.1) ≤ r := by
              rw [← hz_eq]; exact mem_closedBall.mp hz
            rw [dist_comm] at hle
            linarith [D.radius_pos p.1.1]
          have h1 : DifferentiableAt ℂ (fun u : ℂ => (u - D.center k.1) ^ l) z :=
            (differentiableAt_id.sub_const _).fun_pow _
          have h2 : DifferentiableAt ℂ (fun u : ℂ => u - D.center p.1.1) z :=
            differentiableAt_id.sub_const _
          exact (h1.fun_mul ((differentiableAt_const _).fun_mul
            (((differentiableAt_const _).fun_div h2 hne).fun_pow _))).differentiableWithinAt
        have hdc : DiffContOnCl ℂ
            (fun z : ℂ => (z - D.center k.1) ^ l *
              ((x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
                ((D.radius p.1.1 : ℂ) / (z - D.center p.1.1)) ^ (p.2 + 1)))
            (ball (D.center k.1) r) :=
          ⟨hdiff_cb.mono ball_subset_closedBall,
            by rw [closure_ball _ hr_pos.ne']; exact hdiff_cb.continuousOn⟩
        exact hdc.circleIntegral_eq_zero hr_pos.le
  rw [hLHS_zero] at hsum_int
  simp_rw [hterm_int] at hsum_int
  rw [tsum_ite_eq] at hsum_int
  have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
  have hr_pow : ((D.radius k.1 : ℂ) ^ (l + 1)) ≠ 0 :=
    pow_ne_zero _ (by exact_mod_cast (D.radius_pos k.1).ne')
  have hsq_ne : ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < l + 1)).ne'
  have h0 : (x (k, l) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) * ((D.radius k.1 : ℂ) ^ (l + 1)) = 0 :=
    (mul_eq_zero.mp hsum_int.symm).resolve_left h2piI
  have h1 : x (k, l) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ) = 0 :=
    (mul_eq_zero.mp h0).resolve_right hr_pow
  exact (div_eq_zero_iff.mp h1).resolve_right hsq_ne

/-- **Zero-Kernel Theorem**: `1 + R_op D A` is injective on `DiskHilbert n A`. -/
theorem oneAddR_op_injective {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Function.Injective ((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hx' : x + R_op D A x = rhs_harm D A 0 := by
    rw [rhs_harm_zero]; exact hx
  by_cases hAne : A.Nonempty
  · obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
    have hx_scaled := solution_scaled_memLp D A hx' hρ1 hρ_sep
    let u : ℂ → ℝ := harmPot D A 0 x
    have hu_eq : ∀ z : ℂ, u z = (laurentPart D A x z).re := fun z => by
      simp [u, harmPot]
    have hu_harm : IsLocalReHolomorphic u (D.unionSet A)ᶜ := by
      intro z₀ hz₀
      obtain ⟨δ, hδ, hsub, F, hF, hEq, _⟩ := harmPot_local_re_holomorphic D A 0 hρ1 hx_scaled
        (compl_unionSet_subset_scaledDomain D A hρ1 hz₀)
      obtain ⟨δ', hδ', hball_Ω⟩ := Metric.isOpen_iff.mp
        (D.isCompact_unionSet A).isClosed.isOpen_compl z₀ hz₀
      refine ⟨min δ δ', lt_min hδ hδ', (Metric.ball_subset_ball (min_le_right _ _)).trans hball_Ω,
        F, hF.mono (Metric.ball_subset_ball (min_le_left _ _)),
        fun z hz => hEq z (Metric.ball_subset_ball (min_le_left _ _) hz)⟩
    have hu_cont : ContinuousOn u (closure (D.unionSet A)ᶜ) := by
      have hdiff := laurentPart_differentiableOn_scaledDomain D A hρ1 hx_scaled
      have hcont_sc : ContinuousOn u (scaledDomain D A ρ) :=
        (Complex.continuous_re.comp_continuousOn hdiff.continuousOn).congr fun z _ => hu_eq z
      exact hcont_sc.mono (closure_compl_unionSet_subset_scaledDomain D A hρ1)
    have hu_inf : ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 ε) ∧
        ∀ w ∈ ball (0 : ℂ) ε, w ≠ 0 → w⁻¹ ∈ (D.unionSet A)ᶜ ∧ u w⁻¹ = (G w).re := by
      obtain ⟨ε, hε, G, hG, _, hEq⟩ := harmPot_infty_local_re_holomorphic D A (a := 0) (by simp) x
      exact ⟨ε, hε, G, hG, hEq⟩
    have hu_tend0 : Tendsto u (cocompact ℂ) (𝓝 0) := by
      simpa using harmPot_tendsto_cocompact D A (a := 0) (by simp) x
    have hu_bdry : ∀ k : { j : Fin n // j ∈ A }, ∀ θ : ℝ,
        u (radialPoint D k.1 θ 0) = bdryVal D A 0 x k :=
      fun k θ => harmPot_eq_bdryVal_on_boundary D A hx' k θ
    -- Show max boundary value ≤ 0 and min boundary value ≥ 0
    have : Nonempty { j : Fin n // j ∈ A } := ⟨⟨hAne.choose, hAne.choose_spec⟩⟩
    obtain ⟨k_max, _, hk_max⟩ := Finset.exists_max_image Finset.univ (bdryVal D A 0 x) Finset.univ_nonempty
    obtain ⟨k_min, _, hk_min⟩ := Finset.exists_min_image Finset.univ (bdryVal D A 0 x) Finset.univ_nonempty
    set M := bdryVal D A 0 x k_max
    set m := bdryVal D A 0 x k_min
    have hM_nonpos : M ≤ 0 := by
      by_contra hM_pos
      push Not at hM_pos
      obtain ⟨hΩ_le, hΩ_att⟩ := exterior_max_principle D hAne hu_cont hu_harm hu_inf
        (fun j θ => by rw [hu_bdry j θ]; exact hk_max j (Finset.mem_univ j))
      have hΩ_lt : ∀ z ∈ (D.unionSet A)ᶜ, u z < M := by
        intro z hz
        refine lt_of_le_of_ne (hΩ_le z hz) fun hEq => ?_
        have hconst := hΩ_att z hz hEq
        have htendM : Tendsto u (cocompact ℂ) (𝓝 M) := by
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨R, hR⟩ := (D.isBounded_unionSet A).subset_closedBall (0 : ℂ)
          filter_upwards [eventually_norm_ge_cocompact (max R 0 + 1)] with w hw
          have hwΩ : w ∈ (D.unionSet A)ᶜ := fun hmem => by
            have hle : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
            linarith [le_max_left R 0]
          exact (hconst w (subset_closure hwΩ)).symm
        have hM0 : M = 0 := tendsto_nhds_unique htendM hu_tend0
        linarith
      obtain ⟨δ, hδ, hcollar⟩ := exists_disk_collar D A k_max.1
      let r := D.radius k_max.1 + δ / 2
      have havg := harmPot_circleAverage_eq D A 0 x k_max (r := r) (by dsimp only [r]; linarith)
        (fun j hjk => by have := hcollar j.1 j.2 hjk; dsimp only [r]; linarith)
      simp only [Pi.zero_apply, zero_mul, add_zero] at havg
      have hcont_c : ContinuousOn (fun θ : ℝ => u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)))
          (Set.Icc 0 (2 * Real.pi)) := by
        refine hu_cont.comp (by fun_prop) fun θ _ => subset_closure ?_
        have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ
        simpa [radialPoint, r] using h
      obtain ⟨θ₀, hθ₀, hθ₀_max⟩ := isCompact_Icc.exists_isMaxOn
        ⟨0, Set.left_mem_Icc.mpr (mul_pos two_pos Real.pi_pos).le⟩ hcont_c
      have hlt_M : u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) < M :=
        hΩ_lt _ (by
          have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ₀
          simpa [radialPoint, r] using h)
      have hint_le : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) ≤
          u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) := by
        have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
        have hmono := intervalIntegral.integral_mono_on h2pi_pos.le
          (hcont_c.intervalIntegrable_of_Icc h2pi_pos.le)
          (intervalIntegrable_const (μ := MeasureTheory.volume))
          (fun θ hθ => hθ₀_max hθ)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
        have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr h2pi_pos.le)
        have hcancel : (2 * Real.pi)⁻¹ * (2 * Real.pi *
            u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))) =
            u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) := by
          field_simp [h2pi_pos.ne']
        rwa [hcancel] at hmul
      linarith
    have hm_nonneg : 0 ≤ m := by
      by_contra hm_neg
      push Not at hm_neg
      obtain ⟨hΩ_ge, hΩ_att⟩ := exterior_min_principle D hAne hu_cont hu_harm hu_inf
        (fun j θ => by rw [hu_bdry j θ]; exact hk_min j (Finset.mem_univ j))
      have hΩ_gt : ∀ z ∈ (D.unionSet A)ᶜ, m < u z := by
        intro z hz
        refine lt_of_le_of_ne (hΩ_ge z hz) fun hEq => ?_
        have hconst := hΩ_att z hz hEq.symm
        have htendm : Tendsto u (cocompact ℂ) (𝓝 m) := by
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨R, hR⟩ := (D.isBounded_unionSet A).subset_closedBall (0 : ℂ)
          filter_upwards [eventually_norm_ge_cocompact (max R 0 + 1)] with w hw
          have hwΩ : w ∈ (D.unionSet A)ᶜ := fun hmem => by
            have hle : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
            linarith [le_max_left R 0]
          exact (hconst w (subset_closure hwΩ)).symm
        have hm0 : m = 0 := tendsto_nhds_unique htendm hu_tend0
        linarith
      obtain ⟨δ, hδ, hcollar⟩ := exists_disk_collar D A k_min.1
      let r := D.radius k_min.1 + δ / 2
      have havg := harmPot_circleAverage_eq D A 0 x k_min (r := r) (by dsimp only [r]; linarith)
        (fun j hjk => by have := hcollar j.1 j.2 hjk; dsimp only [r]; linarith)
      simp only [Pi.zero_apply, zero_mul, add_zero] at havg
      have hcont_c : ContinuousOn (fun θ : ℝ => u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)))
          (Set.Icc 0 (2 * Real.pi)) := by
        refine hu_cont.comp (by fun_prop) fun θ _ => subset_closure ?_
        have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ
        simpa [radialPoint, r] using h
      obtain ⟨θ₀, hθ₀, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn
        ⟨0, Set.left_mem_Icc.mpr (mul_pos two_pos Real.pi_pos).le⟩ hcont_c
      have hgt_m : m < u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) :=
        hΩ_gt _ (by
          have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ₀
          simpa [radialPoint, r] using h)
      have hint_ge : u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) ≤
          (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
        have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
        have hmono := intervalIntegral.integral_mono_on h2pi_pos.le
          (intervalIntegrable_const (μ := MeasureTheory.volume))
          (hcont_c.intervalIntegrable_of_Icc h2pi_pos.le)
          (fun θ hθ => hθ₀_min hθ)
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
        have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr h2pi_pos.le)
        have hcancel : (2 * Real.pi)⁻¹ * (2 * Real.pi *
            u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))) =
            u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) := by
          field_simp [h2pi_pos.ne']
        rwa [hcancel] at hmul
      linarith
    have hu_zero : ∀ z ∈ (D.unionSet A)ᶜ, (laurentPart D A x z).re = 0 := by
      have hle0 := (exterior_max_principle D hAne hu_cont hu_harm hu_inf
        (fun j θ => by rw [hu_bdry j θ]; exact (hk_max j (Finset.mem_univ j)).trans hM_nonpos)).1
      have hge0 := (exterior_min_principle D hAne hu_cont hu_harm hu_inf
        (fun j θ => by rw [hu_bdry j θ]; exact hm_nonneg.trans (hk_min j (Finset.mem_univ j)))).1
      intro z hz
      rw [← hu_eq z]
      exact le_antisymm (hle0 z hz) (hge0 z hz)
    have hlaur_zero : ∀ z ∈ (D.unionSet A)ᶜ, laurentPart D A x z = 0 := by
      obtain ⟨z₀, hz₀⟩ := (isConnected_compl_unionSet D A).nonempty
      have hdiff_Ω : DifferentiableOn ℂ (laurentPart D A x) (D.unionSet A)ᶜ :=
        (laurentPart_differentiableOn_scaledDomain D A hρ1 hx_scaled).mono
          (compl_unionSet_subset_scaledDomain D A hρ1)
      have hconst := eq_const_of_differentiableOn_re_eq_zero
        (D.isCompact_unionSet A).isClosed.isOpen_compl
        (isConnected_compl_unionSet D A).isPreconnected hdiff_Ω hu_zero hz₀
      have hval0 : laurentPart D A x z₀ = 0 := by
        have htend_c : Tendsto (laurentPart D A x) (cocompact ℂ) (𝓝 (laurentPart D A x z₀)) := by
          refine tendsto_const_nhds.congr' ?_
          obtain ⟨R, hR⟩ := (D.isBounded_unionSet A).subset_closedBall (0 : ℂ)
          filter_upwards [eventually_norm_ge_cocompact (max R 0 + 1)] with w hw
          have hwΩ : w ∈ (D.unionSet A)ᶜ := fun hmem => by
            have hle : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
            linarith [le_max_left R 0]
          exact (hconst w hwΩ).symm
        exact tendsto_nhds_unique htend_c (laurentPart_tendsto_zero_cocompact D A x)
      intro z hz
      exact (hconst z hz).trans hval0
    exact eq_zero_of_laurentPart_eq_zero D A hlaur_zero
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    ext p
    exact (Finset.notMem_empty p.1.1 p.1.2).elim


/-- `1 + R_op D A` is bounded below on `DiskHilbert n A` (by compactness of `R_op` and
`oneAddR_op_injective`). -/
lemma oneAddR_op_bounded_below {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    ∃ c : ℝ, 0 < c ∧
      ∀ x : DiskHilbert n A,
        c * ‖x‖ ≤ ‖((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A) x‖ := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ m : ℕ, ∃ x : DiskHilbert n A,
      ‖x‖ = 1 ∧ ‖x + R_op D A x‖ < 1 / (m + 1 : ℝ) := by
    intro m
    obtain ⟨y, hy⟩ := hnot (1 / (m + 1 : ℝ)) (by positivity)
    have hy0 : y ≠ 0 := by
      intro h0; rw [h0, map_zero, norm_zero, mul_zero] at hy; exact lt_irrefl 0 hy
    have hyn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
    refine ⟨‖y‖⁻¹ • y, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le), inv_mul_cancel₀ hyn.ne']
    · have hlin : ‖y‖⁻¹ • y + R_op D A (‖y‖⁻¹ • y) =
          ‖y‖⁻¹ • (((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A) y) := by
        simp [map_smul, smul_add]
      rw [hlin, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hyn.le)]
      have hmul := mul_lt_mul_of_pos_left hy (inv_pos.mpr hyn)
      have hcancel : ‖y‖⁻¹ * (1 / (m + 1 : ℝ) * ‖y‖) = 1 / (m + 1 : ℝ) := by
        field_simp [hyn.ne']
      rwa [hcancel] at hmul
  choose u hu_norm hu_lt using hex
  have hcomp := R_op_isCompact_image_closedBall D A
  have hmem : ∀ m : ℕ, R_op D A (u m) ∈ closure (R_op D A '' closedBall (0 : DiskHilbert n A) 1) :=
    fun m => subset_closure ⟨u m, by simp [mem_closedBall, dist_zero_right, hu_norm m], rfl⟩
  obtain ⟨y, _, φ, hφ_mono, hφ_tend⟩ := hcomp.isSeqCompact hmem
  have hsum_tend : Tendsto (fun k : ℕ => u (φ k) + R_op D A (u (φ k))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k => (hu_lt (φ k)).le) ?_
    exact tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  have hu_tend : Tendsto (fun k : ℕ => u (φ k)) atTop (𝓝 (-y)) := by
    have h := hsum_tend.sub hφ_tend
    simp only [zero_sub] at h
    exact h.congr fun k => by simp
  have hnorm_y : ‖-y‖ = 1 := by
    have h1 : Tendsto (fun k : ℕ => ‖u (φ k)‖) atTop (𝓝 ‖-y‖) :=
      continuous_norm.continuousAt.tendsto.comp hu_tend
    have h2 : Tendsto (fun k : ℕ => ‖u (φ k)‖) atTop (𝓝 1) := by
      simp [hu_norm]
    exact tendsto_nhds_unique h1 h2
  have hker : ((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A) (-y) = 0 := by
    have h1 : Tendsto (fun k : ℕ =>
        ((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A) (u (φ k))) atTop
        (𝓝 (((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A) (-y))) :=
      (((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A).continuous.tendsto _).comp hu_tend
    exact tendsto_nhds_unique h1 hsum_tend
  have hy0 : -y = 0 := oneAddR_op_injective D A (hker.trans (map_zero _).symm)
  rw [hy0, norm_zero] at hnorm_y
  norm_num at hnorm_y

/-- Hilbert projection onto a nonempty closed convex subset of `DiskHilbert n A` (via the
parallelogram law). -/
private lemma exists_closest_in_closed_convex {n : ℕ} {A : Finset (Fin n)}
    {K : Set (DiskHilbert n A)} (hKne : K.Nonempty) (hKclosed : IsClosed K)
    (hKconv : Convex ℝ K) (u : DiskHilbert n A) :
    ∃ v ∈ K, ∀ w ∈ K, ‖u - v‖ ≤ ‖u - w‖ := by
  let δ : ℝ := ⨅ w : K, ‖u - w.1‖
  have hbdd : BddBelow (Set.range (fun w : K => ‖u - w.1‖)) := ⟨0, by rintro _ ⟨_, rfl⟩; exact norm_nonneg _⟩
  have hδ_le : ∀ w ∈ K, δ ≤ ‖u - w‖ := fun w hw => ciInf_le hbdd ⟨w, hw⟩
  have hex : ∀ m : ℕ, ∃ w ∈ K, ‖u - w‖ < δ + 1 / (m + 1 : ℝ) := by
    intro m
    have hlt : δ < δ + 1 / (m + 1 : ℝ) := lt_add_of_pos_right δ (by positivity)
    have : Nonempty K := hKne.to_subtype
    obtain ⟨⟨w, hw⟩, h⟩ := exists_lt_of_ciInf_lt hlt
    exact ⟨w, hw, h⟩
  choose w hwK hw_lt using hex
  have hnorm_tend : Tendsto (fun m : ℕ => ‖u - w m‖) atTop (𝓝 δ) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := δ)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
      (fun m => hδ_le (w m) (hwK m)) (fun m => (hw_lt m).le)
  have hcauchy : CauchySeq w := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    have hsq_tend : Tendsto (fun m : ℕ => ‖u - w m‖ ^ 2) atTop (𝓝 (δ ^ 2)) :=
      (continuous_pow 2).continuousAt.tendsto.comp hnorm_tend
    rw [Metric.tendsto_atTop] at hsq_tend
    obtain ⟨N, hN⟩ := hsq_tend (ε ^ 2 / 4) (by positivity)
    refine ⟨N, fun p hp q hq => ?_⟩
    have hmid : ((1 / 2 : ℝ) • w p + (1 / 2 : ℝ) • w q) ∈ K :=
      hKconv (hwK p) (hwK q) (by norm_num) (by norm_num) (by norm_num)
    have hδ_mid : δ ≤ ‖u - ((1 / 2 : ℝ) • w p + (1 / 2 : ℝ) • w q)‖ := hδ_le _ hmid
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (u - w p) (u - w q)
    have hadd_eq : (u - w p) + (u - w q) =
        (2 : ℝ) • (u - ((1 / 2 : ℝ) • w p + (1 / 2 : ℝ) • w q)) := by
      simp only [smul_sub, smul_add, smul_smul]; norm_num; rw [two_smul]; abel
    have hsub_eq : (u - w p) - (u - w q) = w q - w p := by abel
    have hadd_norm : ‖(u - w p) + (u - w q)‖ =
        2 * ‖u - ((1 / 2 : ℝ) • w p + (1 / 2 : ℝ) • w q)‖ := by
      rw [hadd_eq, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have : Nonempty K := hKne.to_subtype
    have hδ_nn : 0 ≤ δ := le_ciInf (fun x : K => norm_nonneg _)
    have hadd_sq : 4 * δ ^ 2 ≤ ‖(u - w p) + (u - w q)‖ * ‖(u - w p) + (u - w q)‖ := by
      rw [hadd_norm]; nlinarith
    have hp_lt : ‖u - w p‖ ^ 2 < δ ^ 2 + ε ^ 2 / 4 := by
      have h := hN p hp
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    have hq_lt : ‖u - w q‖ ^ 2 < δ ^ 2 + ε ^ 2 / 4 := by
      have h := hN q hq
      rw [Real.dist_eq] at h
      linarith [(abs_lt.mp h).2]
    have hdist_sq : dist (w p) (w q) ^ 2 < ε ^ 2 := by
      rw [dist_comm, dist_eq_norm, ← hsub_eq]
      nlinarith [hpar, hadd_sq, hp_lt, hq_lt]
    nlinarith [dist_nonneg (x := w p) (y := w q)]
  obtain ⟨v, hv_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hvK : v ∈ K := hKclosed.mem_of_tendsto hv_tend (Eventually.of_forall hwK)
  have hnorm_v : ‖u - v‖ = δ := by
    have h1 : Tendsto (fun m : ℕ => ‖u - w m‖) atTop (𝓝 ‖u - v‖) :=
      (continuous_norm.comp (continuous_const.sub continuous_id)).continuousAt.tendsto.comp hv_tend
    exact tendsto_nhds_unique h1 hnorm_tend
  exact ⟨v, hvK, fun y hy => hnorm_v.symm ▸ hδ_le y hy⟩

/-- **Fredholm Bijectivity**: `1 + R_op D A` is bijective on `DiskHilbert n A`. -/
theorem oneAddR_op_bijective {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Function.Bijective ((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A) := by
  let L : DiskHilbert n A →L[ℝ] DiskHilbert n A :=
    (1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A
  refine ⟨oneAddR_op_injective D A, ?_⟩
  obtain ⟨c, hc_pos, hc_le⟩ := oneAddR_op_bounded_below D A
  -- 1. Range of L is closed
  have hrange_closed : IsClosed (Set.range L) := by
    rw [← isSeqClosed_iff_isClosed]
    intro seq y hseq_mem hseq_tend
    choose x hx using hseq_mem
    have hcauchy : CauchySeq x := by
      have hc_seq : CauchySeq seq := hseq_tend.cauchySeq
      rw [Metric.cauchySeq_iff] at hc_seq ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := hc_seq (c * ε) (mul_pos hc_pos hε)
      refine ⟨N, fun p hp q hq => ?_⟩
      have h1 := hc_le (x p - x q)
      rw [map_sub, hx p, hx q] at h1
      have h2 : ‖seq p - seq q‖ < c * ε := by simpa [dist_eq_norm] using hN p hp q hq
      rw [dist_eq_norm]
      nlinarith
    obtain ⟨x₀, hx₀_tend⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hL_tend : Tendsto (fun k => L (x k)) atTop (𝓝 (L x₀)) :=
      (L.continuous.tendsto x₀).comp hx₀_tend
    have heq : L x₀ = y := tendsto_nhds_unique hL_tend (by simpa [hx] using hseq_tend)
    exact ⟨x₀, heq⟩
  -- 2. Range of L is convex (being an ℝ-linear subspace)
  have hrange_conv : Convex ℝ (Set.range L) := by
    rintro _ ⟨x₁, rfl⟩ _ ⟨x₂, rfl⟩ a b _ _ _
    exact ⟨a • x₁ + b • x₂, by simp [map_add, map_smul]⟩
  -- 3. Surjectivity via projection + self-adjointness + injectivity
  intro y
  by_contra hy_not
  have hrange_ne : (Set.range L).Nonempty := ⟨0, ⟨0, map_zero L⟩⟩
  obtain ⟨v, hvK, hv_min⟩ := exists_closest_in_closed_convex hrange_ne hrange_closed hrange_conv y
  set w := y - v
  have hw_orth : ∀ x : DiskHilbert n A, (⟪w, L x⟫_ℂ).re = 0 := by
    intro x
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * ‖L x‖ ^ 2 - 2 * t * (⟪w, L x⟫_ℂ).re := by
      intro t
      have hvt : v + t • L x ∈ Set.range L := by
        obtain ⟨u, rfl⟩ := hvK
        exact ⟨u + t • x, by simp [map_add, map_smul]⟩
      have hle := hv_min (v + t • L x) hvt
      have hsq : ‖w‖ ^ 2 ≤ ‖w - t • L x‖ ^ 2 := by
        have heq : y - (v + t • L x) = w - t • L x := by simp only [w]; abel
        rw [← heq]
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
      have hexp : ‖w - t • L x‖ ^ 2 =
          ‖w‖ ^ 2 - 2 * t * (⟪w, L x⟫_ℂ).re + t ^ 2 * ‖L x‖ ^ 2 := by
        have h1 := norm_sub_sq (𝕜 := ℂ) w ((t : ℂ) • L x)
        have hsmul_eq : (t : ℂ) • L x = t • L x := by
          ext p; rfl
        rw [inner_smul_right, norm_smul, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs, hsmul_eq] at h1
        simp only [RCLike.re_to_complex, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero] at h1
        linarith
      linarith
    by_contra hne
    set α := (⟪w, L x⟫_ℂ).re
    by_cases hLx0 : ‖L x‖ = 0
    · have h1 := hquad α
      rw [hLx0] at h1
      nlinarith [mul_self_pos.mpr hne]
    · have hLx_pos : 0 < ‖L x‖ ^ 2 := sq_pos_of_ne_zero hLx0
      have h1 := hquad (α / ‖L x‖ ^ 2)
      have hsimp : (α / ‖L x‖ ^ 2) ^ 2 * ‖L x‖ ^ 2 - 2 * (α / ‖L x‖ ^ 2) * α =
          -(α ^ 2 / ‖L x‖ ^ 2) := by
        field_simp [hLx_pos.ne']; ring
      rw [hsimp] at h1
      have hpos : 0 < α ^ 2 / ‖L x‖ ^ 2 := div_pos (sq_pos_of_ne_zero hne) hLx_pos
      linarith
  have hLw_orth : ∀ x : DiskHilbert n A, (⟪L w, x⟫_ℂ).re = 0 := by
    intro x
    have hself : (⟪L w, x⟫_ℂ).re = (⟪w, L x⟫_ℂ).re := by
      simp only [L, add_apply, one_apply_eq_self,
        inner_add_left, inner_add_right, Complex.add_re, R_op_selfAdj D A w x]
    rw [hself, hw_orth x]
  have hLw0 : L w = 0 := by
    have hre := hLw_orth (L w)
    have hnorm_sq : (⟪L w, L w⟫_ℂ).re = ‖L w‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    rw [hnorm_sq] at hre
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hre)
  have hw0 : w = 0 := oneAddR_op_injective D A (hLw0.trans (map_zero L).symm)
  have hyv : y = v := sub_eq_zero.mp hw0
  exact hy_not (hyv ▸ hvK)

/-- Continuous `ℝ`-linear equivalence `(1 + R_op D A) : DiskHilbert n A ≃L[ℝ] DiskHilbert n A`. -/
def oneAddR_equiv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    DiskHilbert n A ≃L[ℝ] DiskHilbert n A :=
  ContinuousLinearEquiv.ofBijective
    ((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A)
    (LinearMap.ker_eq_bot.mpr (oneAddR_op_bijective D A).1)
    (LinearMap.range_eq_top.mpr (oneAddR_op_bijective D A).2)

@[simp]
lemma oneAddR_equiv_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) :
    oneAddR_equiv D A x = x + R_op D A x := rfl

lemma oneAddR_equiv_symm_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (y : DiskHilbert n A) :
    (oneAddR_equiv D A).symm y + R_op D A ((oneAddR_equiv D A).symm y) = y :=
  (oneAddR_equiv D A).apply_symm_apply y

/-- `1 + R_op D A` is a unit in the Banach algebra `DiskHilbert n A →L[ℝ] DiskHilbert n A`. -/
theorem oneAddR_op_isUnit {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    IsUnit ((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A) := by
  refine ⟨⟨(1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A,
    (oneAddR_equiv D A).symm.toContinuousLinearMap, ?_, ?_⟩, rfl⟩
  · ext x p; exact congrArg (fun v : DiskHilbert n A => v p) ((oneAddR_equiv D A).apply_symm_apply x)
  · ext x p; exact congrArg (fun v : DiskHilbert n A => v p) ((oneAddR_equiv D A).symm_apply_apply x)

lemma ring_inverse_oneAddR_op {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Ring.inverse ((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A) =
      (oneAddR_equiv D A).symm.toContinuousLinearMap := by
  have hu : ((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A) *
      (oneAddR_equiv D A).symm.toContinuousLinearMap = 1 := by
    ext x p; exact congrArg (fun v : DiskHilbert n A => v p) ((oneAddR_equiv D A).apply_symm_apply x)
  have hv : (oneAddR_equiv D A).symm.toContinuousLinearMap *
      ((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A) = 1 := by
    ext x p; exact congrArg (fun v : DiskHilbert n A => v p) ((oneAddR_equiv D A).symm_apply_apply x)
  let U : (DiskHilbert n A →L[ℝ] DiskHilbert n A)ˣ :=
    ⟨(1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op D A,
      (oneAddR_equiv D A).symm.toContinuousLinearMap, hu, hv⟩
  exact Ring.inverse_unit U

end HarmonicPotentialAndFredholm

/-!
## Section 4: Harmonic Measures `ω_k`, Capacitance Matrix `P ≻ 0`, Period Matrix `T = (π P)⁻¹ ≻ 0`,
## Canonical 1-Forms `ν_k`, Uniqueness, `wVec_hm`, and `eVec_hm_along_path`
-/

section HarmonicMeasuresAndPeriodMatrix

/-- Extend `a : Fin (A.card - 1) → ℝ` to a zero-sum vector on `{j // j ∈ A}` by setting
the value at `refSub A hcard` to `-∑ k, a k`. -/
def extZeroSum {n : ℕ} (A : Finset (Fin n)) (_ : 2 ≤ A.card)
    (a : Fin (A.card - 1) → ℝ) (j : { j : Fin n // j ∈ A }) : ℝ :=
  if h : ((diskEnumEquiv A).symm j).1 < A.card - 1 then
    a ⟨((diskEnumEquiv A).symm j).1, h⟩
  else
    -∑ k : Fin (A.card - 1), a k

lemma extZeroSum_active {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (a : Fin (A.card - 1) → ℝ) (k : Fin (A.card - 1)) :
    extZeroSum A hcard a (activeSub A hcard k) = a k := by
  have hsymm : (diskEnumEquiv A).symm (activeSub A hcard k) = ⟨k.1, by omega⟩ := by
    apply (diskEnumEquiv A).injective
    rw [Equiv.apply_symm_apply]
    rfl
  simp only [extZeroSum, hsymm, k.2, ↓reduceDIte, Fin.eta]

lemma extZeroSum_ref {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (a : Fin (A.card - 1) → ℝ) :
    extZeroSum A hcard a (refSub A hcard) = -∑ k : Fin (A.card - 1), a k := by
  have hsymm : (diskEnumEquiv A).symm (refSub A hcard) = ⟨A.card - 1, by omega⟩ := by
    apply (diskEnumEquiv A).injective
    rw [Equiv.apply_symm_apply]
    rfl
  simp only [extZeroSum, hsymm, lt_irrefl, ↓reduceDIte]

lemma sum_extZeroSum {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (a : Fin (A.card - 1) → ℝ) :
    ∑ j : { j : Fin n // j ∈ A }, extZeroSum A hcard a j = 0 := by
  rw [sum_subtype_eq_sum_active_add_ref A hcard, extZeroSum_ref]
  simp_rw [extZeroSum_active]
  ring

lemma extZeroSum_zero {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    extZeroSum A hcard 0 = 0 := by
  funext j
  unfold extZeroSum
  split_ifs <;> simp

lemma extZeroSum_add {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (a b : Fin (A.card - 1) → ℝ) :
    extZeroSum A hcard (a + b) = extZeroSum A hcard a + extZeroSum A hcard b := by
  funext j
  simp only [extZeroSum, Pi.add_apply]
  split_ifs with h
  · rfl
  · rw [Finset.sum_add_distrib, neg_add]

lemma extZeroSum_smul {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (c : ℝ) (a : Fin (A.card - 1) → ℝ) :
    extZeroSum A hcard (c • a) = c • extZeroSum A hcard a := by
  funext j
  simp only [extZeroSum, Pi.smul_apply, smul_eq_mul]
  split_ifs with h
  · rfl
  · rw [← Finset.mul_sum]; ring

/-- Solution `x_sol D A hcard a := (1 + R_op D A)⁻¹ (rhs_harm D A (extZeroSum a))`. -/
def x_sol {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (a : Fin (A.card - 1) → ℝ) : DiskHilbert n A :=
  (oneAddR_equiv D A).symm (rhs_harm D A (extZeroSum A hcard a))

lemma x_sol_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (a : Fin (A.card - 1) → ℝ) :
    x_sol D A hcard a + R_op D A (x_sol D A hcard a) = rhs_harm D A (extZeroSum A hcard a) :=
  oneAddR_equiv_symm_eq D A _

lemma x_sol_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    x_sol D A hcard 0 = 0 := by
  simp [x_sol, extZeroSum_zero, rhs_harm_zero]

lemma x_sol_add {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (a b : Fin (A.card - 1) → ℝ) :
    x_sol D A hcard (a + b) = x_sol D A hcard a + x_sol D A hcard b := by
  simp only [x_sol, extZeroSum_add, rhs_harm_add, map_add]

lemma x_sol_smul {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (c : ℝ) (a : Fin (A.card - 1) → ℝ) :
    x_sol D A hcard (c • a) = c • x_sol D A hcard a := by
  simp only [x_sol, extZeroSum_smul, rhs_harm_smul, map_smul]

lemma bdryVal_add {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a₁ a₂ : { j : Fin n // j ∈ A } → ℝ) (x₁ x₂ : DiskHilbert n A)
    (k : { j : Fin n // j ∈ A }) :
    bdryVal D A (a₁ + a₂) (x₁ + x₂) k = bdryVal D A a₁ x₁ k + bdryVal D A a₂ x₂ k := by
  simp only [bdryVal]
  have h1 :
      (∑ j : { j : Fin n // j ∈ A },
        if j.1 = k.1 then 0 else (a₁ + a₂) j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1)) =
      (∑ j : { j : Fin n // j ∈ A },
        if j.1 = k.1 then 0 else a₁ j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1)) +
      (∑ j : { j : Fin n // j ∈ A },
        if j.1 = k.1 then 0 else a₂ j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjk : j.1 = k.1 <;> simp [hjk, add_mul]
  have h2 :
      (∑' p : DiskIdx n A,
        if p.1.1 = k.1 then (0 : ℂ)
        else ((x₁ + x₂) p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)) =
      (∑' p : DiskIdx n A,
        if p.1.1 = k.1 then (0 : ℂ)
        else (x₁ p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)) +
      (∑' p : DiskIdx n A,
        if p.1.1 = k.1 then (0 : ℂ)
        else (x₂ p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)) := by
    rw [← (const_offDiag_laurent_summable D A x₁ k).tsum_add (const_offDiag_laurent_summable D A x₂ k)]
    refine tsum_congr fun p => ?_
    by_cases hpk : p.1.1 = k.1
    · simp [hpk]
    · simp only [hpk, ↓reduceIte, lp.coeFn_add, Pi.add_apply]; ring
  rw [h1, h2, Complex.add_re]
  ring

lemma bdryVal_smul {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (c : ℝ) (a : { j : Fin n // j ∈ A } → ℝ) (x : DiskHilbert n A)
    (k : { j : Fin n // j ∈ A }) :
    bdryVal D A (c • a) (c • x) k = c * bdryVal D A a x k := by
  simp only [bdryVal]
  have h1 :
      (∑ j : { j : Fin n // j ∈ A },
        if j.1 = k.1 then 0 else (c • a) j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1)) =
      c * ∑ j : { j : Fin n // j ∈ A },
        if j.1 = k.1 then 0 else a j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjk : j.1 = k.1 <;> simp [hjk, mul_assoc]
  have h2 :
      (∑' p : DiskIdx n A,
        if p.1.1 = k.1 then (0 : ℂ)
        else ((c • x) p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)) =
      (c : ℂ) * ∑' p : DiskIdx n A,
        if p.1.1 = k.1 then (0 : ℂ)
        else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun p => ?_
    by_cases hpk : p.1.1 = k.1
    · simp [hpk]
    · simp only [hpk, ↓reduceIte]
      change (((c : ℂ) * x p) / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) * _ = (c : ℂ) * _
      ring
  rw [h1, h2, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

lemma bdryVal_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (k : { j : Fin n // j ∈ A }) :
    bdryVal D A 0 0 k = 0 := by
  have h := bdryVal_smul D A 0 0 0 k
  simpa using h

/-- Boundary-value linear map `M_bdry D A hcard : Matrix (Fin A.card) (Fin A.card) ℝ`,
mapping `(c_0, a_0, ..., a_{g-1})` to `(c_0 + bdryVal D A a_ext (x_sol a) (diskEnumEquiv A r))_r`. -/
def M_bdry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    Matrix (Fin A.card) (Fin A.card) ℝ :=
  Matrix.of fun r c =>
    if h : c.1 = 0 then 1
    else
      let k : Fin (A.card - 1) := ⟨c.1 - 1, by omega⟩
      bdryVal D A (extZeroSum A hcard (Pi.single k 1))
        (x_sol D A hcard (Pi.single k 1)) (diskEnumEquiv A r)

lemma M_bdry_mulVec_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (v : Fin A.card → ℝ) (r : Fin A.card) :
    (M_bdry D A hcard).mulVec v r =
      v ⟨0, by omega⟩ +
        bdryVal D A
          (extZeroSum A hcard (fun k : Fin (A.card - 1) => v ⟨k.1 + 1, by omega⟩))
          (x_sol D A hcard (fun k : Fin (A.card - 1) => v ⟨k.1 + 1, by omega⟩))
          (diskEnumEquiv A r) := by
  let a : Fin (A.card - 1) → ℝ := fun k => v ⟨k.1 + 1, by omega⟩
  have hsplit : ∀ f : Fin A.card → ℝ,
      ∑ c : Fin A.card, f c = f ⟨0, by omega⟩ + ∑ k : Fin (A.card - 1), f ⟨k.1 + 1, by omega⟩ := by
    intro f
    have heq : A.card - 1 + 1 = A.card := by omega
    let e : Fin (A.card - 1 + 1) ≃ Fin A.card := finCongr heq
    rw [← Equiv.sum_comp e f, Fin.sum_univ_succ]
    congr 1
  simp only [Matrix.mulVec, dotProduct]
  rw [hsplit]
  simp only [M_bdry, Matrix.of_apply, ↓reduceDIte, one_mul]
  congr 1
  have hlin : ∀ (S : Finset (Fin (A.card - 1))),
      (∑ k ∈ S,
        bdryVal D A (extZeroSum A hcard (Pi.single k 1))
          (x_sol D A hcard (Pi.single k 1)) (diskEnumEquiv A r) * a k) =
      bdryVal D A
        (extZeroSum A hcard (∑ k ∈ S, a k • Pi.single k (1 : ℝ)))
        (x_sol D A hcard (∑ k ∈ S, a k • Pi.single k (1 : ℝ)))
        (diskEnumEquiv A r) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty, extZeroSum_zero, x_sol_zero, bdryVal_zero]
    | @insert k s hks ih =>
      rw [Finset.sum_insert hks, Finset.sum_insert hks, extZeroSum_add, x_sol_add, bdryVal_add,
        ← ih, extZeroSum_smul, x_sol_smul, bdryVal_smul, mul_comm (a k)]
  have ha_eq : (∑ k : Fin (A.card - 1), a k • Pi.single k (1 : ℝ)) = a := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hstep :
      (∑ k : Fin (A.card - 1),
        (if h : k.1 + 1 = 0 then (1 : ℝ)
         else bdryVal D A (extZeroSum A hcard (Pi.single ⟨k.1 + 1 - 1, by omega⟩ 1))
           (x_sol D A hcard (Pi.single ⟨k.1 + 1 - 1, by omega⟩ 1)) (diskEnumEquiv A r)) *
          v ⟨k.1 + 1, by omega⟩) =
      ∑ k : Fin (A.card - 1),
        bdryVal D A (extZeroSum A hcard (Pi.single k 1))
          (x_sol D A hcard (Pi.single k 1)) (diskEnumEquiv A r) * a k := by
    refine Finset.sum_congr rfl fun k _ => ?_
    have hne : k.1 + 1 ≠ 0 := Nat.succ_ne_zero k.1
    simp only [hne, ↓reduceDIte, Nat.add_sub_cancel, Fin.eta, a]
  rw [hstep, hlin Finset.univ, ha_eq]

/-- `M_bdry D A hcard` is invertible (`det ≠ 0`). -/
theorem M_bdry_isUnit {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    IsUnit (M_bdry D A hcard) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  have hker : ∀ v : Fin A.card → ℝ, (M_bdry D A hcard).mulVec v = 0 → v = 0 := by
    intro v hv
    let c₀ : ℝ := v ⟨0, by omega⟩
    let a : Fin (A.card - 1) → ℝ := fun k => v ⟨k.1 + 1, by omega⟩
    let a_ext := extZeroSum A hcard a
    let x := x_sol D A hcard a
    have hx_eq : x + R_op D A x = rhs_harm D A a_ext := x_sol_eq D A hcard a
    have ha_sum : ∑ j : { j : Fin n // j ∈ A }, a_ext j = 0 := sum_extZeroSum A hcard a
    have hbdry_zero : ∀ j : { j : Fin n // j ∈ A }, c₀ + bdryVal D A a_ext x j = 0 := by
      intro j
      have h := congrFun hv ((diskEnumEquiv A).symm j)
      rw [M_bdry_mulVec_eq, Equiv.apply_symm_apply] at h
      exact h
    obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
    have hx_scaled := solution_scaled_memLp D A hx_eq hρ1 hρ_sep
    let u : ℂ → ℝ := fun z => c₀ + harmPot D A a_ext x z
    have hu_harm_sc : IsLocalReHolomorphic u (scaledDomain D A ρ) := by
      intro z₀ hz₀
      obtain ⟨δ, hδ, hsub, F, hF, hEq, _⟩ := harmPot_local_re_holomorphic D A a_ext hρ1 hx_scaled hz₀
      exact ⟨δ, hδ, hsub, fun z => (c₀ : ℂ) + F z, (differentiableOn_const _).add hF,
        fun z hz => by simp [u, hEq z hz]⟩
    have hu_cont : ContinuousOn u (closure (D.unionSet A)ᶜ) :=
      hu_harm_sc.continuousOn.mono (closure_compl_unionSet_subset_scaledDomain D A hρ1)
    have hu_harm : IsLocalReHolomorphic u (D.unionSet A)ᶜ := by
      intro z₀ hz₀
      obtain ⟨δ, hδ, _, F, hF, hEq⟩ := hu_harm_sc z₀ (compl_unionSet_subset_scaledDomain D A hρ1 hz₀)
      obtain ⟨δ', hδ', hball_Ω⟩ := Metric.isOpen_iff.mp
        (D.isCompact_unionSet A).isClosed.isOpen_compl z₀ hz₀
      exact ⟨min δ δ', lt_min hδ hδ', (Metric.ball_subset_ball (min_le_right _ _)).trans hball_Ω,
        F, hF.mono (Metric.ball_subset_ball (min_le_left _ _)),
        fun z hz => hEq z (Metric.ball_subset_ball (min_le_left _ _) hz)⟩
    have hu_inf : ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 ε) ∧
        ∀ w ∈ ball (0 : ℂ) ε, w ≠ 0 → w⁻¹ ∈ (D.unionSet A)ᶜ ∧ u w⁻¹ = (G w).re := by
      obtain ⟨ε, hε, G, hG, _, hEq⟩ := harmPot_infty_local_re_holomorphic D A ha_sum x
      exact ⟨ε, hε, fun w => (c₀ : ℂ) + G w, (differentiableOn_const _).add hG,
        fun w hw hw0 => ⟨(hEq w hw hw0).1, by simp [u, (hEq w hw hw0).2]⟩⟩
    have hu_bdry : ∀ j : { j : Fin n // j ∈ A }, ∀ θ : ℝ, u (radialPoint D j.1 θ 0) = 0 := by
      intro j θ
      simp only [u, harmPot_eq_bdryVal_on_boundary D A hx_eq j θ, hbdry_zero j]
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hu_zero : ∀ z ∈ (D.unionSet A)ᶜ, u z = 0 := by
      have hle0 := (exterior_max_principle D hAne hu_cont hu_harm hu_inf
        (fun j θ => (hu_bdry j θ).le)).1
      have hge0 := (exterior_min_principle D hAne hu_cont hu_harm hu_inf
        (fun j θ => (hu_bdry j θ).ge)).1
      intro z hz
      exact le_antisymm (hle0 z hz) (hge0 z hz)
    -- Circle average forces a_ext j = 0 for every j ∈ A
    have ha_ext_zero : ∀ j : { j : Fin n // j ∈ A }, a_ext j = 0 := by
      intro j
      obtain ⟨δ, hδ, hcollar⟩ := exists_disk_collar D A j.1
      let r : ℝ := D.radius j.1 + δ / 2
      have havg := harmPot_circleAverage_eq D A a_ext x j (r := r) (by dsimp only [r]; linarith)
        (fun i hij => by have := hcollar i.1 i.2 hij; dsimp only [r]; linarith)
      have hpt : ∀ θ : ℝ, harmPot D A a_ext x (D.center j.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) = -c₀ := by
        intro θ
        have hΩ : D.center j.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ (D.unionSet A)ᶜ := by
          have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ
          simpa [radialPoint, r] using h
        have := hu_zero _ hΩ
        simp only [u] at this
        linarith
      simp_rw [hpt] at havg
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at havg
      have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      have hcancel : (2 * Real.pi)⁻¹ * (2 * Real.pi * -c₀) = -c₀ := by field_simp [h2pi_pos.ne']
      rw [hcancel] at havg
      have hlog_pos : 0 < Real.log (r / D.radius j.1) := by
        refine Real.log_pos ?_
        rw [one_lt_div (D.radius_pos j.1)]
        dsimp only [r]; linarith
      have hprod0 : a_ext j * Real.log (r / D.radius j.1) = 0 := by linarith [hbdry_zero j]
      exact (mul_eq_zero.mp hprod0).resolve_right hlog_pos.ne'
    have ha_zero : a = 0 := by
      funext k
      have h := ha_ext_zero (activeSub A hcard k)
      dsimp only [a_ext] at h
      rwa [extZeroSum_active] at h
    have hc0_zero : c₀ = 0 := by
      have hx0 : x = 0 := by simp only [x, ha_zero, x_sol_zero]
      have hae0 : a_ext = 0 := by simp only [a_ext, ha_zero, extZeroSum_zero]
      have h := hbdry_zero (refSub A hcard)
      rw [hae0, hx0, bdryVal_zero, add_zero] at h
      exact h
    funext i
    by_cases hi0 : i.1 = 0
    · have hi : i = ⟨0, by omega⟩ := Fin.ext hi0
      rw [hi]; exact hc0_zero
    · have hk : i = ⟨(i.1 - 1) + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      rw [hk]
      exact congrFun ha_zero ⟨i.1 - 1, by omega⟩
  have hinj : Function.Injective (M_bdry D A hcard).mulVec := by
    intro v₁ v₂ h
    have hsub : (M_bdry D A hcard).mulVec (v₁ - v₂) = 0 := by rw [Matrix.mulVec_sub, h, sub_self]
    exact sub_eq_zero.mp (hker (v₁ - v₂) hsub)
  exact Matrix.mulVec_injective_iff_isUnit.mp hinj |> (Matrix.isUnit_iff_isUnit_det _).mp |>.ne_zero


/-- Solution vector `(c_0, a_0, ..., a_{g-1})` for the `k`-th harmonic measure `ω_k`
obtained by inverting `M_bdry D A hcard` on the `k`-th standard basis vector. -/
def omegaCoeffs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : Fin A.card → ℝ :=
  (M_bdry D A hcard)⁻¹.mulVec (Pi.single ⟨k.1, by omega⟩ 1)

def omegaConst {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : ℝ :=
  omegaCoeffs D A hcard k ⟨0, by omega⟩

def omegaActiveA {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : Fin (A.card - 1) → ℝ :=
  fun j => omegaCoeffs D A hcard k ⟨j.1 + 1, by omega⟩

def omegaA {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : { j : Fin n // j ∈ A } → ℝ :=
  extZeroSum A hcard (omegaActiveA D A hcard k)

def omegaX {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : DiskHilbert n A :=
  x_sol D A hcard (omegaActiveA D A hcard k)

lemma omegaA_sum_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    ∑ j : { j : Fin n // j ∈ A }, omegaA D A hcard k j = 0 :=
  sum_extZeroSum A hcard (omegaActiveA D A hcard k)

lemma omegaX_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    omegaX D A hcard k + R_op D A (omegaX D A hcard k) = rhs_harm D A (omegaA D A hcard k) :=
  x_sol_eq D A hcard (omegaActiveA D A hcard k)

lemma omega_bdryVal_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (r : Fin A.card) :
    omegaConst D A hcard k +
        bdryVal D A (omegaA D A hcard k) (omegaX D A hcard k) (diskEnumEquiv A r) =
      if r = ⟨k.1, by omega⟩ then 1 else 0 := by
  have hmul : (M_bdry D A hcard).mulVec (omegaCoeffs D A hcard k) =
      Pi.single ⟨k.1, by omega⟩ (1 : ℝ) := by
    rw [omegaCoeffs, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (M_bdry_isUnit D A hcard)),
      Matrix.one_mulVec]
  have hr := congrFun hmul r
  rw [M_bdry_mulVec_eq] at hr
  rw [Pi.single_apply] at hr
  exact hr

/-- Concrete harmonic measure `ω_k` (`k : Fin (A.card - 1)`): harmonic on `scaledDomain D A ρ`,
equal to `1` on `∂D_{activeIdx k}` and `0` on all other `∂D_j` (including `∂D_{refIdx}`). -/
def harmMeasure {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (z : ℂ) : ℝ :=
  omegaConst D A hcard k + harmPot D A (omegaA D A hcard k) (omegaX D A hcard k) z

lemma harmMeasure_bdry_active {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k j : Fin (A.card - 1)) (θ : ℝ) :
    harmMeasure D A hcard k (radialPoint D (activeIdx A hcard j) θ 0) =
      if j = k then 1 else 0 := by
  rw [harmMeasure, ← activeSub_val A hcard j,
    harmPot_eq_bdryVal_on_boundary D A (omegaX_eq D A hcard k) (activeSub A hcard j) θ]
  have heq := omega_bdryVal_eq D A hcard k ⟨j.1, by omega⟩
  have hsub : diskEnumEquiv A ⟨j.1, by omega⟩ = activeSub A hcard j := rfl
  rw [hsub] at heq
  rw [heq]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hne : (⟨j.1, by omega⟩ : Fin A.card) ≠ ⟨k.1, by omega⟩ := fun h =>
      hjk (Fin.ext (by simpa using congrArg Fin.val h))
    simp [hjk, hne]

lemma harmMeasure_bdry_ref {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (θ : ℝ) :
    harmMeasure D A hcard k (radialPoint D (refIdx A hcard) θ 0) = 0 := by
  rw [harmMeasure, ← refSub_val A hcard,
    harmPot_eq_bdryVal_on_boundary D A (omegaX_eq D A hcard k) (refSub A hcard) θ]
  have heq := omega_bdryVal_eq D A hcard k ⟨A.card - 1, by omega⟩
  have hsub : diskEnumEquiv A ⟨A.card - 1, by omega⟩ = refSub A hcard := rfl
  rw [hsub] at heq
  have hne : (⟨A.card - 1, by omega⟩ : Fin A.card) ≠ ⟨k.1, by omega⟩ := fun h => by
    have : A.card - 1 = k.1 := by simpa using congrArg Fin.val h
    omega
  rw [heq, ite_eq_right_iff.mpr (fun h => (hne h).elim)]

lemma harmMeasure_mem_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) {z : ℂ} (hz : z ∈ (D.unionSet A)ᶜ) :
    0 < harmMeasure D A hcard k z ∧ harmMeasure D A hcard k z < 1 := by
  obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
  have hx_scaled := solution_scaled_memLp D A (omegaX_eq D A hcard k) hρ1 hρ_sep
  have hu_harm_sc : IsLocalReHolomorphic (harmMeasure D A hcard k) (scaledDomain D A ρ) := by
    intro z₀ hz₀
    obtain ⟨δ, hδ, hsub, F, hF, hEq, _⟩ :=
      harmPot_local_re_holomorphic D A (omegaA D A hcard k) hρ1 hx_scaled hz₀
    exact ⟨δ, hδ, hsub, fun w => (omegaConst D A hcard k : ℂ) + F w,
      (differentiableOn_const _).add hF, fun w hw => by simp [harmMeasure, hEq w hw]⟩
  have hu_cont : ContinuousOn (harmMeasure D A hcard k) (closure (D.unionSet A)ᶜ) :=
    hu_harm_sc.continuousOn.mono (closure_compl_unionSet_subset_scaledDomain D A hρ1)
  have hu_harm : IsLocalReHolomorphic (harmMeasure D A hcard k) (D.unionSet A)ᶜ := by
    intro z₀ hz₀
    obtain ⟨δ, hδ, _, F, hF, hEq⟩ := hu_harm_sc z₀ (compl_unionSet_subset_scaledDomain D A hρ1 hz₀)
    obtain ⟨δ', hδ', hball_Ω⟩ := Metric.isOpen_iff.mp
      (D.isCompact_unionSet A).isClosed.isOpen_compl z₀ hz₀
    exact ⟨min δ δ', lt_min hδ hδ', (Metric.ball_subset_ball (min_le_right _ _)).trans hball_Ω,
      F, hF.mono (Metric.ball_subset_ball (min_le_left _ _)),
      fun w hw => hEq w (Metric.ball_subset_ball (min_le_left _ _) hw)⟩
  have hu_inf : ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 ε) ∧
      ∀ w ∈ ball (0 : ℂ) ε, w ≠ 0 → w⁻¹ ∈ (D.unionSet A)ᶜ ∧
        harmMeasure D A hcard k w⁻¹ = (G w).re := by
    obtain ⟨ε, hε, G, hG, _, hEq⟩ :=
      harmPot_infty_local_re_holomorphic D A (omegaA_sum_zero D A hcard k) (omegaX D A hcard k)
    exact ⟨ε, hε, fun w => (omegaConst D A hcard k : ℂ) + G w, (differentiableOn_const _).add hG,
      fun w hw hw0 => ⟨(hEq w hw hw0).1, by simp [harmMeasure, (hEq w hw hw0).2]⟩⟩
  have hbdry_01 : ∀ j : { j : Fin n // j ∈ A }, ∀ θ : ℝ,
      0 ≤ harmMeasure D A hcard k (radialPoint D j.1 θ 0) ∧
        harmMeasure D A hcard k (radialPoint D j.1 θ 0) ≤ 1 := by
    intro j θ
    rcases subtype_eq_activeSub_or_refSub A hcard j with ⟨m, rfl⟩ | rfl
    · rw [activeSub_val, harmMeasure_bdry_active]
      split_ifs <;> norm_num
    · rw [refSub_val, harmMeasure_bdry_ref]
      norm_num
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨hle1, hatt1⟩ := exterior_max_principle D hAne hu_cont hu_harm hu_inf
    (fun j θ => (hbdry_01 j θ).2)
  obtain ⟨hge0, hatt0⟩ := exterior_min_principle D hAne hu_cont hu_harm hu_inf
    (fun j θ => (hbdry_01 j θ).1)
  refine ⟨lt_of_le_of_ne (hge0 z hz) ?_, lt_of_le_of_ne (hle1 z hz) ?_⟩
  · intro h0
    have hconst := hatt0 z hz h0.symm
    have h1 := hconst (radialPoint D (activeIdx A hcard k) 0 0)
      (radialPoint_mem_closure_compl_unionSet D A (activeIdx A hcard k) 0)
    rw [harmMeasure_bdry_active, ite_eq_left_iff.mpr (fun h => (h rfl).elim)] at h1
    norm_num at h1
  · intro h1
    have hconst := hatt1 z hz h1
    have h0 := hconst (radialPoint D (refIdx A hcard) 0 0)
      (radialPoint_mem_closure_compl_unionSet D A (refIdx A hcard) 0)
    rw [harmMeasure_bdry_ref] at h0
    norm_num at h0

/-- Concrete capacitance matrix `P : Matrix (Fin g) (Fin g) ℝ` with `P_{j, k} = -a_{k, activeIdx j}`. -/
def capMatrix {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    Matrix (Fin (A.card - 1)) (Fin (A.card - 1)) ℝ :=
  Matrix.of fun j k => -omegaA D A hcard k (activeSub A hcard j)

/-- Exact algebraic pairing identity (ZERO 2D integrals!):
For any zero-sum `a' : {j // j ∈ A} → ℝ`,
`∑ k, a'_k bdryVal D A a x k = ∑_{k ≠ j} a'_k a_j log|z_k - z_j| + ∑_j a'_j a_j log r_j + Re ⟪rhs(a'), x⟫_ℂ`. -/
lemma sum_mul_bdryVal_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {a' : { j : Fin n // j ∈ A } → ℝ} (ha'_sum : ∑ k : { j : Fin n // j ∈ A }, a' k = 0)
    (a : { j : Fin n // j ∈ A } → ℝ) (x : DiskHilbert n A) :
    (∑ k : { j : Fin n // j ∈ A }, a' k * bdryVal D A a x k) =
      (∑ k : { j : Fin n // j ∈ A }, ∑ j : { j : Fin n // j ∈ A },
        if j.1 = k.1 then 0 else a' k * a j * Real.log ‖D.center k.1 - D.center j.1‖) +
      (∑ j : { j : Fin n // j ∈ A }, a' j * a j * Real.log (D.radius j.1)) +
      (⟪rhs_harm D A a', x⟫_ℂ).re := by
  simp only [bdryVal, mul_add, Finset.sum_add_distrib]
  congr 1
  · -- Logarithmic part
    have hlog_split :
        (∑ k : { j : Fin n // j ∈ A }, a' k *
          ∑ j : { j : Fin n // j ∈ A },
            if j.1 = k.1 then 0 else a j * Real.log (‖D.center k.1 - D.center j.1‖ / D.radius j.1)) =
        (∑ k : { j : Fin n // j ∈ A }, ∑ j : { j : Fin n // j ∈ A },
          if j.1 = k.1 then 0 else a' k * a j * Real.log ‖D.center k.1 - D.center j.1‖) -
        (∑ k : { j : Fin n // j ∈ A }, ∑ j : { j : Fin n // j ∈ A },
          if j.1 = k.1 then 0 else a' k * a j * Real.log (D.radius j.1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjk : j.1 = k.1
      · simp [hjk]
      · simp only [hjk, ↓reduceIte]
        have hsep := D.disjoint k.1 j.1 (Ne.symm hjk)
        have hd_pos : 0 < ‖D.center k.1 - D.center j.1‖ := by
          rw [← dist_eq_norm]; linarith [D.radius_pos k.1, D.radius_pos j.1]
        rw [Real.log_div hd_pos.ne' (D.radius_pos j.1).ne']
        ring
    have hsub_term :
        (∑ k : { j : Fin n // j ∈ A }, ∑ j : { j : Fin n // j ∈ A },
          if j.1 = k.1 then 0 else a' k * a j * Real.log (D.radius j.1)) =
        -(∑ j : { j : Fin n // j ∈ A }, a' j * a j * Real.log (D.radius j.1)) := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsum_erase : (∑ k ∈ Finset.univ.erase j, a' k) = -a' j := by
        have h := Finset.add_sum_erase Finset.univ a' (Finset.mem_univ j)
        linarith
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      simp only [↓reduceIte, zero_add]
      have hrest :
          (∑ k ∈ Finset.univ.erase j,
            if j.1 = k.1 then 0 else a' k * a j * Real.log (D.radius j.1)) =
          (∑ k ∈ Finset.univ.erase j, a' k) * (a j * Real.log (D.radius j.1)) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hjk : j.1 ≠ k.1 := fun h => Finset.ne_of_mem_erase hk (Subtype.ext h.symm)
        simp only [hjk, ↓reduceIte]; ring
      rw [hrest, hsum_erase]
      ring
    rw [hlog_split, hsub_term]
    ring
  · -- Laurent part = Re ⟪rhs_harm D A a', x⟫_ℂ
    rw [lp2_inner_eq_tsum']
    have hsum_k : ∀ k : { j : Fin n // j ∈ A },
        Summable (fun p : DiskIdx n A =>
          (a' k : ℂ) * (if p.1.1 = k.1 then (0 : ℂ)
            else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
              ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1))) :=
      fun k => (const_offDiag_laurent_summable D A x k).mul_left (a' k : ℂ)
    have htsum_eq :
        (∑ k : { j : Fin n // j ∈ A }, (a' k : ℂ) *
          ∑' p : DiskIdx n A,
            if p.1.1 = k.1 then (0 : ℂ)
            else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
              ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)) =
        ∑' p : DiskIdx n A, starRingEnd ℂ (rhs_harm D A a' p) * x p := by
      have h1 : ∀ k : { j : Fin n // j ∈ A },
          (a' k : ℂ) * (∑' p : DiskIdx n A,
            if p.1.1 = k.1 then (0 : ℂ)
            else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
              ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)) =
          ∑' p : DiskIdx n A, (a' k : ℂ) *
            (if p.1.1 = k.1 then (0 : ℂ)
             else (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
               ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1)) :=
        fun k => tsum_mul_left.symm
      simp_rw [h1]
      rw [← Summable.tsum_finsetSum fun k _ => hsum_k k]
      refine tsum_congr fun ⟨j, m⟩ => ?_
      rw [rhs_harm_apply, rhs_harm_entry_eq, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkj : k.1 = j.1
      · simp only [hkj, ↓reduceIte, mul_zero, map_zero, zero_mul]
      · have hjk : j.1 ≠ k.1 := Ne.symm hkj
        rw [ite_eq_right_iff.mpr (fun h => (hjk h).elim),
          ite_eq_right_iff.mpr (fun h => (hkj h).elim)]
        simp only [map_mul, map_div₀, Complex.conj_ofReal, RingHomCompTriple.comp_apply,
          RingHom.id_apply]
        ring
    have hre := congrArg Complex.re htsum_eq
    rw [Complex.re_sum] at hre
    rw [← hre]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- **Symmetry of the Capacitance Matrix** `Pᵀ = P` (purely algebraic from `R_op_selfAdj`!). -/
theorem capMatrix_symm {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    (capMatrix D A hcard)ᵀ = capMatrix D A hcard := by
  ext p q
  simp only [Matrix.transpose_apply, capMatrix, Matrix.of_apply]
  -- Evaluate ∑ k, omegaA p k * bdryVal (omegaA q) (omegaX q) k in two ways!
  have hpair : ∀ (i j : Fin (A.card - 1)),
      (∑ k : { r : Fin n // r ∈ A },
        omegaA D A hcard i k * bdryVal D A (omegaA D A hcard j) (omegaX D A hcard j) k) =
      omegaA D A hcard i (activeSub A hcard j) := by
    intro i j
    have hshift :
        (∑ k : { r : Fin n // r ∈ A },
          omegaA D A hcard i k *
            (omegaConst D A hcard j + bdryVal D A (omegaA D A hcard j) (omegaX D A hcard j) k)) =
        ∑ k : { r : Fin n // r ∈ A },
          omegaA D A hcard i k * bdryVal D A (omegaA D A hcard j) (omegaX D A hcard j) k := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, omegaA_sum_zero, zero_mul, zero_add]
    rw [← hshift, sum_subtype_eq_sum_active_add_ref A hcard]
    have href0 : omegaConst D A hcard j +
        bdryVal D A (omegaA D A hcard j) (omegaX D A hcard j) (refSub A hcard) = 0 := by
      have h := harmMeasure_bdry_ref D A hcard j 0
      rwa [harmMeasure, ← refSub_val A hcard,
        harmPot_eq_bdryVal_on_boundary D A (omegaX_eq D A hcard j) (refSub A hcard) 0] at h
    rw [href0, mul_zero, add_zero]
    have hact : ∀ r : Fin (A.card - 1),
        omegaA D A hcard i (activeSub A hcard r) *
          (omegaConst D A hcard j +
            bdryVal D A (omegaA D A hcard j) (omegaX D A hcard j) (activeSub A hcard r)) =
        if r = j then omegaA D A hcard i (activeSub A hcard j) else 0 := by
      intro r
      have h := harmMeasure_bdry_active D A hcard j r 0
      rw [harmMeasure, ← activeSub_val A hcard r,
        harmPot_eq_bdryVal_on_boundary D A (omegaX_eq D A hcard j) (activeSub A hcard r) 0] at h
      rw [h]
      by_cases hrj : r = j
      · subst hrj; simp
      · simp [hrj]
    simp_rw [hact]
    simp
  have hsymm_pair :
      (∑ k : { r : Fin n // r ∈ A },
        omegaA D A hcard q k * bdryVal D A (omegaA D A hcard p) (omegaX D A hcard p) k) =
      (∑ k : { r : Fin n // r ∈ A },
        omegaA D A hcard p k * bdryVal D A (omegaA D A hcard q) (omegaX D A hcard q) k) := by
    rw [sum_mul_bdryVal_eq D A (omegaA_sum_zero D A hcard q),
      sum_mul_bdryVal_eq D A (omegaA_sum_zero D A hcard p)]
    congr 1
    · congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hkj : k.1 = j.1
        · simp only [hkj, ↓reduceIte]
        · have hjk : j.1 ≠ k.1 := Ne.symm hkj
          rw [ite_eq_right_iff.mpr (fun h => (hkj h).elim),
            ite_eq_right_iff.mpr (fun h => (hjk h).elim), norm_sub_rev]
          ring
      · refine Finset.sum_congr rfl fun j _ => by ring
    · -- Symmetry of Re ⟪rhs(q), (1 + R_op)⁻¹ rhs(p)⟫_ℂ via R_op_selfAdj!
      rw [← omegaX_eq D A hcard q, ← omegaX_eq D A hcard p]
      have h1 : (⟪omegaX D A hcard q + R_op D A (omegaX D A hcard q), omegaX D A hcard p⟫_ℂ).re =
          (⟪omegaX D A hcard q, omegaX D A hcard p + R_op D A (omegaX D A hcard p)⟫_ℂ).re := by
        simp only [inner_add_left, inner_add_right, Complex.add_re, R_op_selfAdj]
      rw [h1, ← inner_conj_symm, Complex.conj_re]
  rw [hpair q p, hpair p q] at hsymm_pair
  linarith

/-- **Positive Definiteness of the Capacitance Matrix** `P ≻ 0` (via strict diagonal dominance
from the strong maximum principle + circle average, and sum-of-squares!). -/
theorem capMatrix_posDef {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    (capMatrix D A hcard).PosDef := by
  have hsymm := capMatrix_symm D A hcard
  have hsign_active_diag : ∀ k : Fin (A.card - 1), omegaA D A hcard k (activeSub A hcard k) < 0 := by
    intro k
    obtain ⟨δ, hδ, hcollar⟩ := exists_disk_collar D A (activeIdx A hcard k)
    let r : ℝ := D.radius (activeIdx A hcard k) + δ / 2
    have havg := harmPot_circleAverage_eq D A (omegaA D A hcard k) (omegaX D A hcard k)
      (activeSub A hcard k) (r := r) (by simp only [activeSub_val]; dsimp only [r]; linarith)
      (fun j hjk => by
        simp only [activeSub_val] at hjk ⊢
        have := hcollar j.1 j.2 hjk; dsimp only [r]; linarith)
    simp only [activeSub_val] at havg
    have hbd : omegaConst D A hcard k +
        bdryVal D A (omegaA D A hcard k) (omegaX D A hcard k) (activeSub A hcard k) = 1 := by
      have h := harmMeasure_bdry_active D A hcard k k 0
      rw [harmMeasure, ← activeSub_val A hcard k,
        harmPot_eq_bdryVal_on_boundary D A (omegaX_eq D A hcard k) (activeSub A hcard k) 0] at h
      simpa using h
    have hcont_c : ContinuousOn (fun θ : ℝ =>
        harmMeasure D A hcard k (D.center (activeIdx A hcard k) + (r : ℂ) * Complex.exp ((θ : ℂ) * I)))
        (Set.Icc 0 (2 * Real.pi)) := by
      obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
      have hx_scaled := solution_scaled_memLp D A (omegaX_eq D A hcard k) hρ1 hρ_sep
      have hcont_sc : ContinuousOn (harmMeasure D A hcard k) (scaledDomain D A ρ) := by
        have hh : IsLocalReHolomorphic (harmMeasure D A hcard k) (scaledDomain D A ρ) := by
          intro z₀ hz₀
          obtain ⟨δ', hδ', hsub, F, hF, hEq, _⟩ :=
            harmPot_local_re_holomorphic D A (omegaA D A hcard k) hρ1 hx_scaled hz₀
          exact ⟨δ', hδ', hsub, fun w => (omegaConst D A hcard k : ℂ) + F w,
            (differentiableOn_const _).add hF, fun w hw => by simp [harmMeasure, hEq w hw]⟩
        exact hh.continuousOn
      refine hcont_sc.comp (by fun_prop) fun θ _ =>
        compl_unionSet_subset_scaledDomain D A hρ1 ?_
      have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ
      simpa [radialPoint, r] using h
    have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    obtain ⟨θ₀, _, hθ₀_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, Set.left_mem_Icc.mpr h2pi_pos.le⟩ hcont_c
    have hlt1 : harmMeasure D A hcard k
        (D.center (activeIdx A hcard k) + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) < 1 :=
      (harmMeasure_mem_Ioo D A hcard k (by
        have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ₀
        simpa [radialPoint, r] using h)).2
    have havg_hm : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        harmMeasure D A hcard k (D.center (activeIdx A hcard k) + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        1 + omegaA D A hcard k (activeSub A hcard k) * Real.log (r / D.radius (activeIdx A hcard k)) := by
      have hhp_int : IntervalIntegrable (fun θ : ℝ =>
          harmPot D A (omegaA D A hcard k) (omegaX D A hcard k)
            (D.center (activeIdx A hcard k) + (r : ℂ) * Complex.exp ((θ : ℂ) * I)))
          MeasureTheory.volume 0 (2 * Real.pi) := by
        have h := (hcont_c.sub (continuousOn_const (c := omegaConst D A hcard k))).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h2pi_pos.le
        convert h using 1; funext θ; simp [harmMeasure]
      simp only [harmMeasure]
      rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := MeasureTheory.volume)) hhp_int,
        mul_add, havg, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hcancel : (2 * Real.pi)⁻¹ * (2 * Real.pi * omegaConst D A hcard k) =
          omegaConst D A hcard k := by field_simp [h2pi_pos.ne']
      rw [hcancel]; linarith
    have hint_le : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        harmMeasure D A hcard k (D.center (activeIdx A hcard k) + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) ≤
        harmMeasure D A hcard k (D.center (activeIdx A hcard k) + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) := by
      have hmono := intervalIntegral.integral_mono_on h2pi_pos.le
        (hcont_c.intervalIntegrable_of_Icc h2pi_pos.le)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (fun θ hθ => hθ₀_max hθ)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr h2pi_pos.le)
      have hcancel : (2 * Real.pi)⁻¹ * (2 * Real.pi *
          harmMeasure D A hcard k (D.center (activeIdx A hcard k) + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))) =
          harmMeasure D A hcard k (D.center (activeIdx A hcard k) + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) := by
        field_simp [h2pi_pos.ne']
      rwa [hcancel] at hmul
    have hlog_pos : 0 < Real.log (r / D.radius (activeIdx A hcard k)) := by
      refine Real.log_pos ((one_lt_div (D.radius_pos _)).mpr ?_)
      dsimp only [r]; linarith
    have hneg : omegaA D A hcard k (activeSub A hcard k) *
        Real.log (r / D.radius (activeIdx A hcard k)) < 0 := by linarith
    exact (mul_neg_iff.mp hneg).resolve_left (fun h => not_lt.mpr h.2.le hlog_pos) |>.1
  have hsign_other : ∀ (k : Fin (A.card - 1)) (j : { i : Fin n // i ∈ A }),
      j ≠ activeSub A hcard k → 0 < omegaA D A hcard k j := by
    intro k j hjk
    obtain ⟨δ, hδ, hcollar⟩ := exists_disk_collar D A j.1
    let r : ℝ := D.radius j.1 + δ / 2
    have havg := harmPot_circleAverage_eq D A (omegaA D A hcard k) (omegaX D A hcard k) j
      (r := r) (by dsimp only [r]; linarith)
      (fun i hij => by have := hcollar i.1 i.2 hij; dsimp only [r]; linarith)
    have hbd0 : omegaConst D A hcard k +
        bdryVal D A (omegaA D A hcard k) (omegaX D A hcard k) j = 0 := by
      rcases subtype_eq_activeSub_or_refSub A hcard j with ⟨m, rfl⟩ | rfl
      · have hmk : m ≠ k := fun h => hjk (by subst h; rfl)
        have h := harmMeasure_bdry_active D A hcard k m 0
        rw [harmMeasure, ← activeSub_val A hcard m,
          harmPot_eq_bdryVal_on_boundary D A (omegaX_eq D A hcard k) (activeSub A hcard m) 0] at h
        simpa [hmk] using h
      · have h := harmMeasure_bdry_ref D A hcard k 0
        rwa [harmMeasure, ← refSub_val A hcard,
          harmPot_eq_bdryVal_on_boundary D A (omegaX_eq D A hcard k) (refSub A hcard) 0] at h
    have hcont_c : ContinuousOn (fun θ : ℝ =>
        harmMeasure D A hcard k (D.center j.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)))
        (Set.Icc 0 (2 * Real.pi)) := by
      obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
      have hx_scaled := solution_scaled_memLp D A (omegaX_eq D A hcard k) hρ1 hρ_sep
      have hcont_sc : ContinuousOn (harmMeasure D A hcard k) (scaledDomain D A ρ) := by
        have hh : IsLocalReHolomorphic (harmMeasure D A hcard k) (scaledDomain D A ρ) := by
          intro z₀ hz₀
          obtain ⟨δ', hδ', hsub, F, hF, hEq, _⟩ :=
            harmPot_local_re_holomorphic D A (omegaA D A hcard k) hρ1 hx_scaled hz₀
          exact ⟨δ', hδ', hsub, fun w => (omegaConst D A hcard k : ℂ) + F w,
            (differentiableOn_const _).add hF, fun w hw => by simp [harmMeasure, hEq w hw]⟩
        exact hh.continuousOn
      refine hcont_sc.comp (by fun_prop) fun θ _ =>
        compl_unionSet_subset_scaledDomain D A hρ1 ?_
      have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ
      simpa [radialPoint, r] using h
    have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
    obtain ⟨θ₀, _, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, Set.left_mem_Icc.mpr h2pi_pos.le⟩ hcont_c
    have hgt0 : 0 < harmMeasure D A hcard k
        (D.center j.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) :=
      (harmMeasure_mem_Ioo D A hcard k (by
        have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ₀
        simpa [radialPoint, r] using h)).1
    have havg_hm : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        harmMeasure D A hcard k (D.center j.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        omegaA D A hcard k j * Real.log (r / D.radius j.1) := by
      have hhp_int : IntervalIntegrable (fun θ : ℝ =>
          harmPot D A (omegaA D A hcard k) (omegaX D A hcard k)
            (D.center j.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)))
          MeasureTheory.volume 0 (2 * Real.pi) := by
        have h := (hcont_c.sub (continuousOn_const (c := omegaConst D A hcard k))).intervalIntegrable_of_Icc (μ := MeasureTheory.volume) h2pi_pos.le
        convert h using 1; funext θ; simp [harmMeasure]
      simp only [harmMeasure]
      rw [intervalIntegral.integral_add (intervalIntegrable_const (μ := MeasureTheory.volume)) hhp_int,
        mul_add, havg, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
      have hcancel : (2 * Real.pi)⁻¹ * (2 * Real.pi * omegaConst D A hcard k) =
          omegaConst D A hcard k := by field_simp [h2pi_pos.ne']
      rw [hcancel]; linarith
    have hint_ge : harmMeasure D A hcard k (D.center j.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          harmMeasure D A hcard k (D.center j.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
      have hmono := intervalIntegral.integral_mono_on h2pi_pos.le
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hcont_c.intervalIntegrable_of_Icc h2pi_pos.le)
        (fun θ hθ => hθ₀_min hθ)
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr h2pi_pos.le)
      have hcancel : (2 * Real.pi)⁻¹ * (2 * Real.pi *
          harmMeasure D A hcard k (D.center j.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))) =
          harmMeasure D A hcard k (D.center j.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) := by
        field_simp [h2pi_pos.ne']
      rwa [hcancel] at hmul
    have hlog_pos : 0 < Real.log (r / D.radius j.1) := by
      refine Real.log_pos ((one_lt_div (D.radius_pos _)).mpr ?_)
      dsimp only [r]; linarith
    have hpos : 0 < omegaA D A hcard k j * Real.log (r / D.radius j.1) := by linarith
    exact (mul_pos_iff.mp hpos).resolve_right (fun h => not_lt.mpr h.2.le hlog_pos) |>.1
  -- Strictly diagonally dominant symmetric ⇒ PosDef via exact sum-of-squares identity!
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨by rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]; exact hsymm, ?_⟩
  intro v hv
  set P := capMatrix D A hcard
  have hP_symm : ∀ i j, P i j = P j i := fun i j => by
    have := congrFun (congrFun hsymm j) i
    simpa [Matrix.transpose_apply] using this
  have hP_off_neg : ∀ i j, i ≠ j → P i j < 0 := fun i j hij => by
    have h := hsign_other j (activeSub A hcard i) (fun heq => hij (activeSub_injective A hcard heq))
    simp only [P, capMatrix, Matrix.of_apply]; linarith
  have hP_row_sum : ∀ i : Fin (A.card - 1), ∑ j : Fin (A.card - 1), P i j = omegaA D A hcard i (refSub A hcard) := by
    intro i
    have h0 := omegaA_sum_zero D A hcard i
    rw [sum_subtype_eq_sum_active_add_ref A hcard] at h0
    have hcol : ∑ j : Fin (A.card - 1), P i j = ∑ j : Fin (A.card - 1), P j i :=
      Finset.sum_congr rfl fun j _ => hP_symm i j
    rw [hcol]
    simp only [P, capMatrix, Matrix.of_apply, Finset.sum_neg_distrib]
    linarith
  have hP_row_pos : ∀ i : Fin (A.card - 1), 0 < ∑ j : Fin (A.card - 1), P i j := fun i => by
    rw [hP_row_sum i]
    exact hsign_other i (refSub A hcard) (activeSub_ne_refSub A hcard i).symm
  have hquad : dotProduct (star v) (P.mulVec v) =
      (∑ i : Fin (A.card - 1), (∑ j : Fin (A.card - 1), P i j) * v i ^ 2) +
      (1 / 2 : ℝ) * ∑ i : Fin (A.card - 1), ∑ j : Fin (A.card - 1),
        (-P i j) * (v i - v j) ^ 2 := by
    have hLHS : dotProduct (star v) (P.mulVec v) =
        ∑ i : Fin (A.card - 1), ∑ j : Fin (A.card - 1), P i j * v i * v j := by
      simp only [star_trivial, dotProduct, Matrix.mulVec]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by ring
    have h1 :
        (∑ i : Fin (A.card - 1), ∑ j : Fin (A.card - 1), (-P i j) * (v i - v j) ^ 2) =
        (∑ i : Fin (A.card - 1), ∑ j : Fin (A.card - 1), (-P i j) * v i ^ 2) +
        (∑ i : Fin (A.card - 1), ∑ j : Fin (A.card - 1), (-P i j) * v j ^ 2) +
        2 * (∑ i : Fin (A.card - 1), ∑ j : Fin (A.card - 1), P i j * v i * v j) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have h2 :
        (∑ i : Fin (A.card - 1), ∑ j : Fin (A.card - 1), (-P i j) * v j ^ 2) =
        ∑ i : Fin (A.card - 1), ∑ j : Fin (A.card - 1), (-P i j) * v i ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hP_symm j i]
    have h3 : (∑ i : Fin (A.card - 1), (∑ j : Fin (A.card - 1), P i j) * v i ^ 2) +
        (∑ i : Fin (A.card - 1), ∑ j : Fin (A.card - 1), (-P i j) * v i ^ 2) = 0 := by
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by ring
    rw [hLHS, h1, h2]
    linarith
  rw [hquad]
  have hterm2_nn : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin (A.card - 1), ∑ j : Fin (A.card - 1),
      (-P i j) * (v i - v j) ^ 2 := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
    by_cases hij : i = j
    · subst hij; simp
    · exact mul_nonneg (by linarith [hP_off_neg i j hij]) (sq_nonneg _)
  have hterm1_pos : 0 < ∑ i : Fin (A.card - 1), (∑ j : Fin (A.card - 1), P i j) * v i ^ 2 := by
    have hex : ∃ i₀ : Fin (A.card - 1), v i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    refine Finset.sum_pos' (fun i _ => mul_nonneg (hP_row_pos i).le (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, mul_pos (hP_row_pos i₀) (sq_pos_of_ne_zero hi₀)⟩
  linarith

/-- Concrete Riemann period matrix `T = (π P)⁻¹ ≻ 0`. -/
def periodMatrix_hm {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    Matrix (Fin (A.card - 1)) (Fin (A.card - 1)) ℝ :=
  ((Real.pi : ℝ) • capMatrix D A hcard)⁻¹

/-- **Positive Definiteness of the Riemann Period Matrix `T = (π P)⁻¹ ≻ 0`**. -/
theorem periodMatrix_hm_posDef {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) :
    (periodMatrix_hm D A hcard).PosDef :=
  ((capMatrix_posDef D A hcard).smul Real.pi_pos).inv



/-- Elementary geometric derivative sum: `∑' m, (m + 1) * q ^ m ≤ (1 - q)⁻¹ ^ 2` for `0 ≤ q < 1`. -/
lemma summable_succ_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun m : ℕ => (m + 1 : ℝ) * q ^ m) ∧
      (∑' m : ℕ, (m + 1 : ℝ) * q ^ m) ≤ (1 - q)⁻¹ ^ 2 := by
  have h1q : 0 < 1 - q := by linarith
  have hpart : ∀ N : ℕ,
      (1 - q) ^ 2 * ∑ m ∈ Finset.range N, (m + 1 : ℝ) * q ^ m =
        1 - (N + 1 : ℝ) * q ^ N + (N : ℝ) * q ^ (N + 1) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ q N, pow_succ q (N + 1), pow_succ q N]
      ring
  have hle : ∀ N : ℕ, ∑ m ∈ Finset.range N, (m + 1 : ℝ) * q ^ m ≤ (1 - q)⁻¹ ^ 2 := by
    intro N
    have h1 : (1 - q) ^ 2 * ∑ m ∈ Finset.range N, (m + 1 : ℝ) * q ^ m ≤ 1 := by
      rw [hpart N, pow_succ q N]
      have hqN : 0 ≤ q ^ N := pow_nonneg hq0 N
      have hsub : (N : ℝ) * (q ^ N * q) ≤ (N + 1 : ℝ) * q ^ N := by
        have hNq : (N : ℝ) * q ≤ (N + 1 : ℝ) := by
          have : (N : ℝ) * q ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hq1.le (Nat.cast_nonneg N)
          linarith
        nlinarith
      linarith
    have hsq_pos : 0 < (1 - q) ^ 2 := sq_pos_of_pos h1q
    rw [inv_pow, ← one_div, le_div_iff₀ hsq_pos, mul_comm]
    exact h1
  have hsum : Summable (fun m : ℕ => (m + 1 : ℝ) * q ^ m) :=
    summable_of_sum_range_le (fun m => by positivity) hle
  refine ⟨hsum, ?_⟩
  exact hsum.tsum_le_of_sum_range_le hle

/-- Linearity of `circleIntegral` over finite sums. -/
lemma circleIntegral_finsetSum {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {c : ℂ} {r : ℝ}
    (hf : ∀ i ∈ s, CircleIntegrable (f i) c r) :
    (∮ z in C(c, r), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C(c, r), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [circleIntegral]
  | @insert a t hat ih =>
    have ha : CircleIntegrable (f a) c r := hf a (Finset.mem_insert_self a t)
    have ht : ∀ i ∈ t, CircleIntegrable (f i) c r := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have ht_sum : CircleIntegrable (fun z => ∑ i ∈ t, f i z) c r := by
      have h := CircleIntegrable.sum t ht
      convert h using 1; funext z; simp
    simp_rw [Finset.sum_insert hat]
    rw [circleIntegral.integral_add ha ht_sum, ih ht]

/-- Holomorphic 1-form `η_k = i * ∂_z (2 ω_k)` on `scaledDomain D A ρ`. -/
def etaForm {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (z : ℂ) : ℂ :=
  Complex.I *
    ((∑ j : { j : Fin n // j ∈ A }, (omegaA D A hcard k j : ℂ) / (z - D.center j.1)) -
      ∑' p : DiskIdx n A,
        (((p.2 + 1 : ℝ) : ℂ) * (omegaX D A hcard k p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2)))

/-- Canonical normalized holomorphic 1-form `ν_k = (2π)⁻¹ ∑_m (P⁻¹)_{k, m} η_m`. -/
def nuForm {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (z : ℂ) : ℂ :=
  (((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
    ∑ m : Fin (A.card - 1),
      (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * etaForm D A hcard m z

lemma etaForm_differentiableOn_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {ρ : ℝ} (hρ : 1 < ρ)
    (hρ_sep : ∀ i j : Fin n, i ≠ j →
      ρ * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (k : Fin (A.card - 1)) :
    DifferentiableOn ℂ (etaForm D A hcard k) (scaledDomain D A ρ) := by
  have hx_scaled := solution_scaled_memLp D A (omegaX_eq D A hcard k) hρ hρ_sep
  intro z₀ hz₀
  obtain ⟨δ, hδ, _, F, hF, _, hF_deriv⟩ :=
    harmPot_local_re_holomorphic D A (omegaA D A hcard k) hρ hx_scaled hz₀
  have hderivF_diff : DifferentiableAt ℂ (deriv F) z₀ :=
    (hF.deriv isOpen_ball z₀ (mem_ball_self hδ)).differentiableAt (ball_mem_nhds z₀ hδ)
  have hIdiff : DifferentiableAt ℂ (fun z => Complex.I * deriv F z) z₀ :=
    (differentiableAt_const _).fun_mul hderivF_diff
  have hev : (fun z => Complex.I * deriv F z) =ᶠ[𝓝 z₀] etaForm D A hcard k := by
    filter_upwards [ball_mem_nhds z₀ hδ] with z hz
    rw [(hF_deriv z hz).deriv, etaForm]
  exact (hIdiff.congr_of_eventuallyEq hev.symm).differentiableWithinAt

/-- `nuForm D A hcard k` is holomorphic on `scaledDomain D A ρ` for any valid scaling `ρ > 1`. -/
theorem nuForm_differentiableOn_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {ρ : ℝ} (hρ : 1 < ρ)
    (hρ_sep : ∀ i j : Fin n, i ≠ j →
      ρ * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (k : Fin (A.card - 1)) :
    DifferentiableOn ℂ (nuForm D A hcard k) (scaledDomain D A ρ) := by
  refine DifferentiableOn.const_mul ?_ _
  refine DifferentiableOn.fun_sum fun m _ => ?_
  exact (etaForm_differentiableOn_scaledDomain D A hcard hρ hρ_sep m).const_mul _

/-- A nonnegative function on `DiskIdx n A` is summable if every fiber `m ↦ f (j, m)` is summable. -/
private lemma summable_diskIdx_of_fiber {n : ℕ} {A : Finset (Fin n)} {f : DiskIdx n A → ℝ}
    (hf_nn : ∀ p, 0 ≤ f p)
    (hfiber : ∀ j : { j : Fin n // j ∈ A }, Summable (fun m : ℕ => f (j, m))) :
    Summable f := by
  refine summable_of_sum_le (c := ∑ j : { j : Fin n // j ∈ A }, ∑' m : ℕ, f (j, m)) hf_nn fun s => ?_
  let s₂ : Finset ℕ := s.image Prod.snd
  have hsub : s ⊆ (Finset.univ : Finset { j : Fin n // j ∈ A }) ×ˢ s₂ := fun p hp =>
    Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩
  calc
    ∑ p ∈ s, f p ≤ ∑ p ∈ (Finset.univ : Finset { j : Fin n // j ∈ A }) ×ˢ s₂, f p :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => hf_nn p
    _ = ∑ j : { j : Fin n // j ∈ A }, ∑ m ∈ s₂, f (j, m) :=
      Finset.sum_product Finset.univ s₂ f
    _ ≤ ∑ j : { j : Fin n // j ∈ A }, ∑' m : ℕ, f (j, m) :=
      Finset.sum_le_sum fun j _ => (hfiber j).sum_le_tsum s₂ fun m _ => hf_nn (j, m)

/-- Explicit `O(1/z²)` decay of `etaForm D A hcard k` at `∞`. -/
lemma etaForm_decay_infty {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 < B ∧ ∀ z : ℂ, B ≤ ‖z‖ → ‖etaForm D A hcard k z‖ ≤ C / ‖z‖ ^ 2 := by
  let a := omegaA D A hcard k
  let x := omegaX D A hcard k
  let B : ℝ := 1 + ∑ j : { j : Fin n // j ∈ A }, (2 * ‖D.center j.1‖ + 4 * D.radius j.1 + 1)
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∑ j : { j : Fin n // j ∈ A }, (2 * ‖D.center j.1‖ + 4 * D.radius j.1 + 1) :=
      Finset.sum_nonneg fun j _ => by linarith [norm_nonneg (D.center j.1), D.radius_pos j.1]
    linarith
  let C₁ : ℝ := ∑ j : { j : Fin n // j ∈ A }, 2 * |a j| * ‖D.center j.1‖
  let C₂ : ℝ := ∑ j : { j : Fin n // j ∈ A }, 16 * ‖x‖ * D.radius j.1
  refine ⟨C₁ + C₂, B, by
    have h1 : 0 ≤ C₁ := Finset.sum_nonneg fun j _ => by positivity
    have h2 : 0 ≤ C₂ := Finset.sum_nonneg fun j _ => by have := D.radius_pos j.1; positivity
    linarith, hB_pos, fun z hzn => ?_⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hB_pos hzn
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hdist_ge : ∀ j : { j : Fin n // j ∈ A },
      ‖z‖ / 2 ≤ ‖z - D.center j.1‖ ∧ 2 * D.radius j.1 ≤ ‖z - D.center j.1‖ := by
    intro j
    have hsingle : 2 * ‖D.center j.1‖ + 4 * D.radius j.1 + 1 ≤ B := by
      have h1 := Finset.single_le_sum
        (f := fun i : { i : Fin n // i ∈ A } => 2 * ‖D.center i.1‖ + 4 * D.radius i.1 + 1)
        (fun i _ => by linarith [norm_nonneg (D.center i.1), D.radius_pos i.1]) (Finset.mem_univ j)
      linarith
    have htri := norm_sub_norm_le z (D.center j.1)
    exact ⟨by linarith [D.radius_pos j.1], by linarith [norm_nonneg (D.center j.1)]⟩
  have hsum1_eq : (∑ j : { j : Fin n // j ∈ A }, (a j : ℂ) / (z - D.center j.1)) =
      ∑ j : { j : Fin n // j ∈ A }, (a j : ℂ) * D.center j.1 / (z * (z - D.center j.1)) := by
    have hsub0 : (∑ j : { j : Fin n // j ∈ A }, (a j : ℂ) / z) = 0 := by
      rw [← Finset.sum_div]
      have ha0 : (∑ j : { j : Fin n // j ∈ A }, (a j : ℂ)) = 0 := by
        exact_mod_cast omegaA_sum_zero D A hcard k
      rw [ha0, zero_div]
    calc
      (∑ j : { j : Fin n // j ∈ A }, (a j : ℂ) / (z - D.center j.1))
          = (∑ j : { j : Fin n // j ∈ A }, (a j : ℂ) / (z - D.center j.1)) -
              (∑ j : { j : Fin n // j ∈ A }, (a j : ℂ) / z) := by rw [hsub0, sub_zero]
      _ = ∑ j : { j : Fin n // j ∈ A }, ((a j : ℂ) / (z - D.center j.1) - (a j : ℂ) / z) := by
            rw [← Finset.sum_sub_distrib]
      _ = ∑ j : { j : Fin n // j ∈ A }, (a j : ℂ) * D.center j.1 / (z * (z - D.center j.1)) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            have hne : z - D.center j.1 ≠ 0 :=
              norm_ne_zero_iff.mp (by linarith [(hdist_ge j).2, D.radius_pos j.1])
            field_simp [hz_ne, hne]; ring
  have hnorm1 : ‖∑ j : { j : Fin n // j ∈ A }, (a j : ℂ) / (z - D.center j.1)‖ ≤ C₁ / ‖z‖ ^ 2 := by
    rw [hsum1_eq, Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    have hd1 := (hdist_ge j).1
    have hdn_pos : 0 < ‖z - D.center j.1‖ := by linarith [(hdist_ge j).2, D.radius_pos j.1]
    rw [norm_div, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hden_ge : ‖z‖ ^ 2 / 2 ≤ ‖z‖ * ‖z - D.center j.1‖ := by nlinarith
    have h1 : |a j| * ‖D.center j.1‖ / (‖z‖ * ‖z - D.center j.1‖) ≤
        |a j| * ‖D.center j.1‖ / (‖z‖ ^ 2 / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
    have h2 : |a j| * ‖D.center j.1‖ / (‖z‖ ^ 2 / 2) = 2 * |a j| * ‖D.center j.1‖ / ‖z‖ ^ 2 := by
      field_simp [hz_pos.ne']
    linarith
  have hterm_le : ∀ p : DiskIdx n A,
      ‖(((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))‖ ≤
        (4 * ‖x‖ * D.radius p.1.1 / ‖z‖ ^ 2) * ((p.2 + 1 : ℝ) * (1 / 2 : ℝ) ^ p.2) := by
    intro p
    have hx_le : ‖x p‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num) x p
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (p.2 + 1 : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (p.2 + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p.2])
    have hd1 := (hdist_ge p.1).1
    have hd2 := (hdist_ge p.1).2
    have hrp := D.radius_pos p.1.1
    have hdn_pos : 0 < ‖z - D.center p.1.1‖ := by linarith
    have hrat2 : D.radius p.1.1 / ‖z - D.center p.1.1‖ ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hdn_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    have hden2 : ‖z‖ ^ 2 / 4 ≤ ‖z - D.center p.1.1‖ ^ 2 := by nlinarith
    rw [norm_div, norm_mul, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ p.2 + 1),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hrp.le,
      pow_succ' (D.radius p.1.1), show p.2 + 2 = 2 + p.2 by omega, pow_add]
    have hrew :
        (p.2 + 1 : ℝ) * (‖x p‖ / Real.sqrt (p.2 + 1 : ℝ)) * (D.radius p.1.1 * D.radius p.1.1 ^ p.2) /
            (‖z - D.center p.1.1‖ ^ 2 * ‖z - D.center p.1.1‖ ^ p.2) =
        ((‖x p‖ / Real.sqrt (p.2 + 1 : ℝ)) * (D.radius p.1.1 / ‖z - D.center p.1.1‖ ^ 2)) *
          ((p.2 + 1 : ℝ) * (D.radius p.1.1 / ‖z - D.center p.1.1‖) ^ p.2) := by
      rw [div_pow]; field_simp [hdn_pos.ne']
    rw [hrew]
    have hA : (‖x p‖ / Real.sqrt (p.2 + 1 : ℝ)) * (D.radius p.1.1 / ‖z - D.center p.1.1‖ ^ 2) ≤
        4 * ‖x‖ * D.radius p.1.1 / ‖z‖ ^ 2 := by
      have h1 : ‖x p‖ / Real.sqrt (p.2 + 1 : ℝ) ≤ ‖x‖ :=
        (div_le_self (norm_nonneg _) hsq_ge1).trans hx_le
      have h2 : D.radius p.1.1 / ‖z - D.center p.1.1‖ ^ 2 ≤ 4 * D.radius p.1.1 / ‖z‖ ^ 2 := by
        have h3 := div_le_div_of_nonneg_left hrp.le (by positivity : 0 < ‖z‖ ^ 2 / 4) hden2
        have h4 : D.radius p.1.1 / (‖z‖ ^ 2 / 4) = 4 * D.radius p.1.1 / ‖z‖ ^ 2 := by
          field_simp [hz_pos.ne']
        linarith
      calc
        (‖x p‖ / Real.sqrt (p.2 + 1 : ℝ)) * (D.radius p.1.1 / ‖z - D.center p.1.1‖ ^ 2)
            ≤ ‖x‖ * (4 * D.radius p.1.1 / ‖z‖ ^ 2) :=
              mul_le_mul h1 h2 (by positivity) (norm_nonneg x)
        _ = 4 * ‖x‖ * D.radius p.1.1 / ‖z‖ ^ 2 := by ring
    have hB' : (p.2 + 1 : ℝ) * (D.radius p.1.1 / ‖z - D.center p.1.1‖) ^ p.2 ≤
        (p.2 + 1 : ℝ) * (1 / 2 : ℝ) ^ p.2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat2 _) (by positivity)
    exact mul_le_mul hA hB' (by positivity) (by positivity)
  have hsum_nat : Summable (fun m : ℕ => (m + 1 : ℝ) * (1 / 2 : ℝ) ^ m) ∧
      (∑' m : ℕ, (m + 1 : ℝ) * (1 / 2 : ℝ) ^ m) ≤ 4 := by
    have h := summable_succ_mul_pow_le (q := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
    refine ⟨h.1, h.2.trans (by norm_num)⟩
  let domF : DiskIdx n A → ℝ := fun p =>
    (4 * ‖x‖ * D.radius p.1.1 / ‖z‖ ^ 2) * ((p.2 + 1 : ℝ) * (1 / 2 : ℝ) ^ p.2)
  have hdom_sum : Summable domF :=
    summable_diskIdx_of_fiber
      (fun p => mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) (norm_nonneg x))
        (D.radius_pos p.1.1).le) (sq_nonneg _))
        (mul_nonneg (by positivity) (pow_nonneg (by norm_num) _)))
      (fun j => hsum_nat.1.mul_left (4 * ‖x‖ * D.radius j.1 / ‖z‖ ^ 2))
  have hnorm2_sum : Summable (fun p : DiskIdx n A =>
      ‖(((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le hdom_sum
  have hnorm2 : ‖∑' p : DiskIdx n A,
      (((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))‖ ≤ C₂ / ‖z‖ ^ 2 := by
    calc
      ‖∑' p : DiskIdx n A, _‖ ≤ ∑' p : DiskIdx n A, ‖_‖ := norm_tsum_le_tsum_norm hnorm2_sum
      _ ≤ ∑' p : DiskIdx n A, domF p := hnorm2_sum.tsum_le_tsum hterm_le hdom_sum
      _ = ∑ j : { j : Fin n // j ∈ A }, ∑' m : ℕ, domF (j, m) := by
            rw [hdom_sum.tsum_prod, tsum_fintype]
      _ ≤ ∑ j : { j : Fin n // j ∈ A }, (4 * ‖x‖ * D.radius j.1 / ‖z‖ ^ 2) * 4 := by
            refine Finset.sum_le_sum fun j _ => ?_
            simp only [domF]
            rw [tsum_mul_left]
            have := D.radius_pos j.1
            exact mul_le_mul_of_nonneg_left hsum_nat.2 (by positivity)
      _ = C₂ / ‖z‖ ^ 2 := by
            simp only [C₂, Finset.sum_div]
            refine Finset.sum_congr rfl fun j _ => by ring
  rw [etaForm, norm_mul, Complex.norm_I, one_mul, add_div]
  exact (norm_sub_le _ _).trans (add_le_add hnorm1 hnorm2)

/-- Explicit `O(1/z²)` decay of `nuForm D A hcard k` at `∞`. -/
theorem nuForm_decay_infty {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    ∃ C B : ℝ, 0 ≤ C ∧ 0 < B ∧ ∀ z : ℂ, B ≤ ‖z‖ → ‖nuForm D A hcard k z‖ ≤ C / ‖z‖ ^ 2 := by
  have hex : ∀ m : Fin (A.card - 1), ∃ C B : ℝ, 0 ≤ C ∧ 0 < B ∧
      ∀ z : ℂ, B ≤ ‖z‖ → ‖etaForm D A hcard m z‖ ≤ C / ‖z‖ ^ 2 :=
    etaForm_decay_infty D A hcard
  choose Cm Bm hCm_nn hBm_pos hCm_le using hex
  let B : ℝ := 1 + ∑ m : Fin (A.card - 1), Bm m
  have hB_pos : 0 < B := by
    have hnn : 0 ≤ ∑ m : Fin (A.card - 1), Bm m := Finset.sum_nonneg fun m _ => (hBm_pos m).le
    linarith
  let C : ℝ := (2 * Real.pi)⁻¹ * ∑ m : Fin (A.card - 1), |(capMatrix D A hcard)⁻¹ k m| * Cm m
  have hC_nn : 0 ≤ C := by
    refine mul_nonneg (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le)
      (Finset.sum_nonneg fun m _ => mul_nonneg (abs_nonneg _) (hCm_nn m))
  refine ⟨C, B, hC_nn, hB_pos, fun z hzn => ?_⟩
  rw [nuForm, norm_mul, ← Complex.ofReal_inv, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le)]
  have hsum_le : ‖∑ m : Fin (A.card - 1),
      (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * etaForm D A hcard m z‖ ≤
      (∑ m : Fin (A.card - 1), |(capMatrix D A hcard)⁻¹ k m| * Cm m) / ‖z‖ ^ 2 := by
    rw [Finset.sum_div]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => ?_)
    have hBm_le : Bm m ≤ B := by
      have h1 := Finset.single_le_sum (f := Bm) (fun i _ => (hBm_pos i).le) (Finset.mem_univ m)
      linarith
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hCm_le m z (hBm_le.trans hzn)) (abs_nonneg _)
  calc
    (2 * Real.pi)⁻¹ * ‖∑ m, (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * etaForm D A hcard m z‖
        ≤ (2 * Real.pi)⁻¹ * ((∑ m, |(capMatrix D A hcard)⁻¹ k m| * Cm m) / ‖z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (mul_pos two_pos Real.pi_pos).le)
    _ = C / ‖z‖ ^ 2 := by simp only [C]; ring

lemma nuForm_tendsto_mul_zero_cocompact {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    Tendsto (fun z : ℂ => z * nuForm D A hcard k z) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨C, B, hC0, hB0, hle⟩ := nuForm_decay_infty D A hcard k
  have hdom : Tendsto (fun z : ℂ => C * ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := C)).mul
      (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_norm_ge_cocompact B] with z hzn
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hB0 hzn
  rw [norm_mul]
  calc
    ‖z‖ * ‖nuForm D A hcard k z‖ ≤ ‖z‖ * (C / ‖z‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (hle z hzn) hz_pos.le
    _ = C * ‖z‖⁻¹ := by field_simp [hz_pos.ne']

/-- Boundary reality of `etaForm`: `(etaForm D A hcard k ζ * τ).im = 0` on every `∂D_j` (`j ∈ A`). -/
lemma etaForm_boundary_real {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    (etaForm D A hcard k (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im = 0 := by
  obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
  have hx_scaled := solution_scaled_memLp D A (omegaX_eq D A hcard k) hρ1 hρ_sep
  set ζ : ℂ := radialPoint D j θ 0
  have hζ_mem : ζ ∈ scaledDomain D A ρ := radialPoint_mem_scaledDomain D A hρ1 hj θ
  obtain ⟨δ, hδ, _, F, _, hEq, hF_deriv⟩ :=
    harmPot_local_re_holomorphic D A (omegaA D A hcard k) hρ1 hx_scaled hζ_mem
  have hγ_deriv : HasDerivAt (fun t : ℝ => radialPoint D j t 0)
      ((D.radius j : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
      simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
    have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
        (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := h1.cexp
    have h3 := (h2.const_mul ((D.radius j + 0 : ℝ) : ℂ)).const_add (D.center j)
    refine h3.congr_deriv ?_
    simp only [add_zero]; ring
  have hF_at : HasDerivAt F (-Complex.I * etaForm D A hcard k ζ) ζ := by
    have h := hF_deriv ζ (mem_ball_self hδ)
    refine h.congr_deriv ?_
    simp only [etaForm]
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  have hcomp_c : HasDerivAt (fun t : ℝ => F (radialPoint D j t 0))
      ((-Complex.I * etaForm D A hcard k ζ) *
        ((D.radius j : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))) θ := by
    have h := HasDerivAt.scomp θ hF_at hγ_deriv
    refine h.congr_deriv ?_
    simp only [smul_eq_mul]; ring
  have hcomp_re : HasDerivAt (fun t : ℝ => (F (radialPoint D j t 0)).re)
      (((-Complex.I * etaForm D A hcard k ζ) *
        ((D.radius j : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))).re) θ := by
    have h := Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hcomp_c
    simpa [Function.comp_def, Complex.reCLM_apply] using h
  have hev_const : (fun t : ℝ => (F (radialPoint D j t 0)).re) =ᶠ[𝓝 θ]
      fun _ => bdryVal D A (omegaA D A hcard k) (omegaX D A hcard k) ⟨j, hj⟩ := by
    have hcont : ContinuousAt (fun t : ℝ => radialPoint D j t 0) θ := hγ_deriv.continuousAt
    filter_upwards [hcont.preimage_mem_nhds (ball_mem_nhds ζ hδ)] with t ht
    rw [← hEq (radialPoint D j t 0) ht]
    exact harmPot_eq_bdryVal_on_boundary D A (omegaX_eq D A hcard k) ⟨j, hj⟩ t
  have hderiv0 : HasDerivAt (fun t : ℝ => (F (radialPoint D j t 0)).re) 0 θ :=
    (hasDerivAt_const θ _).congr_of_eventuallyEq hev_const
  have hre0 := hcomp_re.unique hderiv0
  have hsimp :
      ((-Complex.I * etaForm D A hcard k ζ) *
        ((D.radius j : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))).re =
      D.radius j * (etaForm D A hcard k ζ * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im := by
    have hmul :
        (-Complex.I * etaForm D A hcard k ζ) *
          ((D.radius j : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) =
        ((D.radius j : ℂ)) * ((-Complex.I) * (etaForm D A hcard k ζ *
          (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))) := by ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      neg_mul, Complex.neg_re, Complex.I_mul]
    simp
  rw [hsimp] at hre0
  exact (mul_eq_zero.mp hre0).resolve_left (D.radius_pos j).ne'

/-- **Boundary Reality of Canonical 1-Forms**: `(nuForm D A hcard k ζ * τ).im = 0` on every `∂D_j`. -/
theorem nuForm_boundary_real {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    (nuForm D A hcard k (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im = 0 := by
  rw [nuForm, mul_assoc, Finset.sum_mul, ← Complex.ofReal_inv, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum]
  have h0 : ∀ m : Fin (A.card - 1),
      ((((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * etaForm D A hcard m (radialPoint D j θ 0) *
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im = 0 := by
    intro m
    rw [mul_assoc, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      etaForm_boundary_real D A hcard m hj θ, mul_zero]
  simp [h0]


/-- Exact circle integral of `etaForm D A hcard k` around `∂D_j`: `-2π * omegaA k j`. -/
lemma etaForm_circleIntegral {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (j : { i : Fin n // i ∈ A }) :
    (∮ z in C(D.center j.1, D.radius j.1), etaForm D A hcard k z) =
      -(((2 * Real.pi : ℝ) : ℂ)) * (omegaA D A hcard k j : ℂ) := by
  obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
  have hρ0 : 0 < ρ := by linarith
  have hx_scaled := solution_scaled_memLp D A (omegaX_eq D A hcard k) hρ1 hρ_sep
  obtain ⟨C, hC0, hC⟩ := scaled_memLp_norm_le hρ0 hx_scaled
  have hrj : 0 < D.radius j.1 := D.radius_pos j.1
  let x := omegaX D A hcard k
  let g : DiskIdx n A → ℝ → ℂ := fun p θ =>
    deriv (circleMap (D.center j.1) (D.radius j.1)) θ •
      ((((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
        ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) /
        (circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1) ^ (p.2 + 2)))
  have hbound : ∃ M : DiskIdx n A → ℝ, Summable M ∧ ∀ p θ, ‖g p θ‖ ≤ M p := by
    let m_of : { i : Fin n // i ∈ A } → ℝ := fun i =>
      if i.1 = j.1 then D.radius j.1 else dist (D.center j.1) (D.center i.1) - D.radius j.1
    have hm_gt : ∀ i : { i : Fin n // i ∈ A }, D.radius i.1 / ρ < m_of i := by
      intro i
      by_cases hij : i.1 = j.1
      · simp only [m_of, hij, ↓reduceIte]; exact div_lt_self (D.radius_pos j.1) hρ1
      · simp only [m_of, hij, ↓reduceIte]
        have hsep := D.disjoint j.1 i.1 (Ne.symm hij)
        have h1 : D.radius i.1 / ρ < D.radius i.1 := div_lt_self (D.radius_pos i.1) hρ1
        linarith
    have hm_pos : ∀ i : { i : Fin n // i ∈ A }, 0 < m_of i := fun i =>
      lt_trans (div_pos (D.radius_pos i.1) hρ0) (hm_gt i)
    let q_of : { i : Fin n // i ∈ A } → ℝ := fun i => (D.radius i.1 / ρ) / m_of i
    have hq_lt1 : ∀ i : { i : Fin n // i ∈ A }, 0 ≤ q_of i ∧ q_of i < 1 := fun i =>
      ⟨div_nonneg (div_nonneg (D.radius_pos i.1).le hρ0.le) (hm_pos i).le,
       (div_lt_one (hm_pos i)).mpr (hm_gt i)⟩
    let M : DiskIdx n A → ℝ := fun p =>
      (D.radius j.1 * C / m_of p.1) * ((p.2 + 1 : ℝ) * q_of p.1 ^ (p.2 + 1))
    have hM_sum : Summable M :=
      summable_diskIdx_of_fiber
        (fun p => mul_nonneg (div_nonneg (mul_nonneg hrj.le hC0) (hm_pos p.1).le)
          (mul_nonneg (by positivity) (pow_nonneg (hq_lt1 p.1).1 _)))
        (fun i => by
          have hsum_q : Summable (fun l : ℕ => (l + 1 : ℝ) * q_of i ^ (l + 1)) := by
            have h1 := (summable_succ_mul_pow_le (hq_lt1 i).1 (hq_lt1 i).2).1
            exact (h1.mul_right (q_of i)).congr fun l => by rw [pow_succ]; ring
          exact hsum_q.mul_left (D.radius j.1 * C / m_of i))
    refine ⟨M, hM_sum, fun p θ => ?_⟩
    have hderiv_norm : ‖deriv (circleMap (D.center j.1) (D.radius j.1)) θ‖ = D.radius j.1 := by
      rw [deriv_circleMap, circleMap, zero_add, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hrj.le, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
    have hdist_ge : m_of p.1 ≤ ‖circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1‖ := by
      by_cases hpj : p.1.1 = j.1
      · simp only [m_of, hpj, ↓reduceIte, circleMap, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hrj.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact le_rfl
      · simp only [m_of, hpj, ↓reduceIte]
        have h1 := norm_sub_norm_le (D.center j.1 - D.center p.1.1)
          (-(D.radius j.1 : ℂ) * Complex.exp ((θ : ℂ) * I))
        have heq : (D.center j.1 - D.center p.1.1) - (-(D.radius j.1 : ℂ) * Complex.exp ((θ : ℂ) * I)) =
            circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1 := by simp [circleMap]; ring
        rw [heq, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg hrj.le,
          Complex.norm_exp_ofReal_mul_I, mul_one] at h1
        rwa [dist_eq_norm]
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (p.2 + 1 : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (p.2 + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) p.2])
    have hrp := D.radius_pos p.1.1
    have hmp := hm_pos p.1
    have hdn_pos : 0 < ‖circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1‖ :=
      lt_of_lt_of_le hmp hdist_ge
    simp only [g, smul_eq_mul, norm_mul, norm_div, norm_pow, hderiv_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ p.2 + 1),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg hrp.le]
    have hrew :
        D.radius j.1 * ((p.2 + 1 : ℝ) * (‖x p‖ / Real.sqrt (p.2 + 1 : ℝ)) * D.radius p.1.1 ^ (p.2 + 1) /
            ‖circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1‖ ^ (p.2 + 2)) =
        D.radius j.1 * ((‖x p‖ / Real.sqrt (p.2 + 1 : ℝ)) *
          ((p.2 + 1 : ℝ) * (D.radius p.1.1 / ‖circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1‖) ^ (p.2 + 1) /
            ‖circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1‖)) := by
      rw [div_pow, show p.2 + 2 = (p.2 + 1) + 1 by omega, pow_succ]
      field_simp [hdn_pos.ne']
      rw [pow_succ]; ring
    rw [hrew]
    have hx_le : ‖x p‖ / Real.sqrt (p.2 + 1 : ℝ) ≤ C * ρ⁻¹ ^ (p.2 + 1) :=
      (div_le_self (norm_nonneg _) hsq_ge1).trans (hC p)
    have hrat_le : D.radius p.1.1 / ‖circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1‖ ≤
        D.radius p.1.1 / m_of p.1 :=
      div_le_div_of_nonneg_left hrp.le hmp hdist_ge
    have hinv_le : (‖circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1‖)⁻¹ ≤ (m_of p.1)⁻¹ :=
      inv_anti₀ hmp hdist_ge
    have hstep1 :
        (‖x p‖ / Real.sqrt (p.2 + 1 : ℝ)) *
          ((p.2 + 1 : ℝ) * (D.radius p.1.1 / ‖circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1‖) ^ (p.2 + 1) /
            ‖circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1‖) ≤
        (C * ρ⁻¹ ^ (p.2 + 1)) *
          ((p.2 + 1 : ℝ) * (D.radius p.1.1 / m_of p.1) ^ (p.2 + 1) / m_of p.1) := by
      refine mul_le_mul hx_le ?_ (by positivity) (by positivity)
      rw [div_eq_mul_inv, div_eq_mul_inv]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat_le _) (by positivity))
        hinv_le (by positivity) (by positivity)
    calc
      D.radius j.1 * _ ≤ D.radius j.1 * ((C * ρ⁻¹ ^ (p.2 + 1)) *
          ((p.2 + 1 : ℝ) * (D.radius p.1.1 / m_of p.1) ^ (p.2 + 1) / m_of p.1)) :=
        mul_le_mul_of_nonneg_left hstep1 hrj.le
      _ = M p := by
        simp only [M, q_of]
        have hpow : ρ⁻¹ ^ (p.2 + 1) * (D.radius p.1.1 / m_of p.1) ^ (p.2 + 1) =
            (D.radius p.1.1 / ρ / m_of p.1) ^ (p.2 + 1) := by
          rw [← mul_pow]; congr 1; field_simp [hρ0.ne', hmp.ne']
        calc
          D.radius j.1 * (C * ρ⁻¹ ^ (p.2 + 1) * ((p.2 + 1 : ℝ) * (D.radius p.1.1 / m_of p.1) ^ (p.2 + 1) / m_of p.1))
              = (D.radius j.1 * C / m_of p.1) * ((p.2 + 1 : ℝ) * (ρ⁻¹ ^ (p.2 + 1) * (D.radius p.1.1 / m_of p.1) ^ (p.2 + 1))) := by
                ring
          _ = (D.radius j.1 * C / m_of p.1) * ((p.2 + 1 : ℝ) * (D.radius p.1.1 / ρ / m_of p.1) ^ (p.2 + 1)) := by
                rw [hpow]
  obtain ⟨M, hM_sum, hM_le⟩ := hbound
  have hg_cont : ∀ p : DiskIdx n A, Continuous (g p) := by
    intro p
    have hden_ne : ∀ θ : ℝ, circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1 ≠ 0 := by
      intro θ h0
      have hrad : radialPoint D j.1 θ 0 = circleMap (D.center j.1) (D.radius j.1) θ := by
        simp [radialPoint, circleMap]
      have hsc := radialPoint_mem_scaledDomain D A hρ1 j.2 θ
      simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hsc
      have hgt : 0 < dist (radialPoint D j.1 θ 0) (D.center p.1.1) :=
        lt_trans (div_pos (D.radius_pos p.1.1) hρ0) (hsc p.1.1 p.1.2)
      rw [hrad, dist_eq_norm, h0, norm_zero] at hgt
      exact lt_irrefl 0 hgt
    simp only [g, deriv_circleMap, smul_eq_mul]
    have hc1 : Continuous (fun θ : ℝ => circleMap 0 (D.radius j.1) θ * I) := by unfold circleMap; fun_prop
    have hc2 : Continuous (fun θ : ℝ => (circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1) ^ (p.2 + 2)) := by
      unfold circleMap; fun_prop
    exact hc1.mul (continuous_const.div hc2 fun θ => pow_ne_zero _ (hden_ne θ))
  have hlaur_int_zero :
      (∮ z in C(D.center j.1, D.radius j.1),
        ∑' p : DiskIdx n A,
          (((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))) = 0 := by
    rw [circleIntegral]
    have hcomm :
        (∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap (D.center j.1) (D.radius j.1)) θ •
            ∑' p : DiskIdx n A,
              (((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
                ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) /
                (circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1) ^ (p.2 + 2))) =
        ∑' p : DiskIdx n A, ∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ := by
      have hfactor : ∀ θ : ℝ,
          deriv (circleMap (D.center j.1) (D.radius j.1)) θ •
            (∑' p : DiskIdx n A,
              (((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
                ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) /
                (circleMap (D.center j.1) (D.radius j.1) θ - D.center p.1.1) ^ (p.2 + 2))) =
          ∑' p : DiskIdx n A, g p θ := fun θ => by
        simp only [g, smul_eq_mul, tsum_mul_left]
      simp_rw [hfactor]
      have h1 := intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun p _ => M p) (fun p => (hg_cont p).aestronglyMeasurable)
        (fun p => Eventually.of_forall fun θ _ => hM_le p θ)
        (Eventually.of_forall fun _ _ => hM_sum)
        (intervalIntegrable_const (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi))
        (Eventually.of_forall fun θ _ =>
          (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => hM_le p θ) hM_sum).of_norm.hasSum)
      exact h1.tsum_eq.symm
    rw [hcomm]
    have heach0 : ∀ p : DiskIdx n A, (∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ) = 0 := by
      intro p
      have heq : (∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ) =
          (((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius p.1.1 : ℂ) ^ (p.2 + 1))) *
          ∮ z in C(D.center j.1, D.radius j.1), (z - D.center p.1.1) ^ (-((p.2 + 2 : ℕ) : ℤ)) := by
        rw [← circleIntegral.integral_const_mul, circleIntegral]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [g, smul_eq_mul, zpow_neg, zpow_natCast, div_eq_mul_inv]
      rw [heq, circleIntegral.integral_sub_zpow_of_ne (by omega : (-((p.2 + 2 : ℕ) : ℤ)) ≠ -1), mul_zero]
    rw [show (∑' p : DiskIdx n A, ∫ θ in (0 : ℝ)..(2 * Real.pi), g p θ) = ∑' _ : DiskIdx n A, (0 : ℂ) from
      tsum_congr heach0, tsum_zero]
  have hlog_int_each : ∀ i : { i : Fin n // i ∈ A },
      CircleIntegrable (fun z : ℂ => (omegaA D A hcard k i : ℂ) / (z - D.center i.1))
        (D.center j.1) (D.radius j.1) ∧
      (∮ z in C(D.center j.1, D.radius j.1), (omegaA D A hcard k i : ℂ) / (z - D.center i.1)) =
        if i = j then (2 * Real.pi * I : ℂ) * (omegaA D A hcard k j : ℂ) else 0 := by
    intro i
    have hcont_i : ContinuousOn (fun z : ℂ => (omegaA D A hcard k i : ℂ) / (z - D.center i.1))
        (sphere (D.center j.1) (D.radius j.1)) := by
      refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz => ?_
      have hdist : dist z (D.center j.1) = D.radius j.1 := mem_sphere.mp hz
      by_cases hij : i.1 = j.1
      · rw [hij]; exact sub_ne_zero.mpr (dist_pos.mp (by linarith))
      · have hsep := D.disjoint j.1 i.1 (Ne.symm hij)
        have htri := dist_triangle (D.center j.1) z (D.center i.1)
        rw [dist_comm] at hdist
        exact sub_ne_zero.mpr (dist_pos.mp (by linarith [D.radius_pos i.1]))
    refine ⟨hcont_i.circleIntegrable hrj.le, ?_⟩
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, div_eq_mul_inv, circleIntegral.integral_const_mul,
        circleIntegral.integral_sub_inv_of_mem_ball (mem_ball_self hrj)]
      ring
    · simp only [hij, ↓reduceIte]
      have hij' : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
      have hsep := D.disjoint j.1 i.1 (Ne.symm hij')
      have hdiff_cb : DifferentiableOn ℂ (fun z : ℂ => (omegaA D A hcard k i : ℂ) / (z - D.center i.1))
          (closedBall (D.center j.1) (D.radius j.1)) := by
        intro z hz
        have hne : z - D.center i.1 ≠ 0 := by
          intro h0
          have hz_eq : z = D.center i.1 := sub_eq_zero.mp h0
          have hle : dist (D.center i.1) (D.center j.1) ≤ D.radius j.1 := by
            rw [← hz_eq]; exact mem_closedBall.mp hz
          rw [dist_comm] at hle
          linarith [D.radius_pos i.1]
        have hsub : DifferentiableAt ℂ (fun u : ℂ => u - D.center i.1) z :=
          differentiableAt_id.sub_const _
        exact ((differentiableAt_const _).fun_div hsub hne).differentiableWithinAt
      have hdc : DiffContOnCl ℂ (fun z : ℂ => (omegaA D A hcard k i : ℂ) / (z - D.center i.1))
          (ball (D.center j.1) (D.radius j.1)) :=
        ⟨hdiff_cb.mono ball_subset_closedBall,
          by rw [closure_ball _ hrj.ne']; exact hdiff_cb.continuousOn⟩
      exact hdc.circleIntegral_eq_zero hrj.le
  have hlog_ci : CircleIntegrable
      (fun z : ℂ => ∑ i : { i : Fin n // i ∈ A }, (omegaA D A hcard k i : ℂ) / (z - D.center i.1))
      (D.center j.1) (D.radius j.1) := by
    have h := CircleIntegrable.sum Finset.univ fun i _ => (hlog_int_each i).1
    convert h using 1; funext z; simp
  have hlaur_ci : CircleIntegrable
      (fun z : ℂ => ∑' p : DiskIdx n A,
        (((p.2 + 1 : ℝ) : ℂ) * (x p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2)))
      (D.center j.1) (D.radius j.1) := by
    have heta_ci : CircleIntegrable (etaForm D A hcard k) (D.center j.1) (D.radius j.1) := by
      have hdiff := etaForm_differentiableOn_scaledDomain D A hcard hρ1 hρ_sep k
      refine (hdiff.continuousOn.mono fun z hz => ?_).circleIntegrable hrj.le
      have hnorm : ‖z - D.center j.1‖ = D.radius j.1 := by rw [← dist_eq_norm]; exact mem_sphere.mp hz
      have hpolar := Complex.norm_mul_exp_arg_mul_I (z - D.center j.1)
      rw [hnorm] at hpolar
      have hz_eq : z = radialPoint D j.1 (Complex.arg (z - D.center j.1)) 0 := by
        rw [radialPoint, add_zero]; linear_combination hpolar.symm
      rw [hz_eq]
      exact radialPoint_mem_scaledDomain D A hρ1 j.2 _
    have hsub : CircleIntegrable (fun z => (∑ i : { i : Fin n // i ∈ A }, (omegaA D A hcard k i : ℂ) / (z - D.center i.1)) -
        (-Complex.I) * etaForm D A hcard k z) (D.center j.1) (D.radius j.1) :=
      hlog_ci.sub (heta_ci.const_mul _)
    convert hsub using 1
    funext z
    simp only [etaForm, x]
    rw [← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
    ring
  simp only [etaForm, circleIntegral.integral_const_mul]
  rw [circleIntegral.integral_sub hlog_ci hlaur_ci, hlaur_int_zero, sub_zero,
    circleIntegral_finsetSum Finset.univ (fun i _ => (hlog_int_each i).1)]
  simp_rw [(hlog_int_each _).2]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Complex.ofReal_mul, Complex.ofReal_ofNat]
  calc
    I * (2 * ↑π * I * ↑(omegaA D A hcard k j))
        = (I * I) * (2 * ↑π * ↑(omegaA D A hcard k j)) := by ring
    _ = -(2 * ↑π) * ↑(omegaA D A hcard k j) := by rw [Complex.I_mul_I]; ring

/-- **Exact `a`-Periods on Active Circles**: `∮_{∂D_{activeIdx j}} ν_k dz = δ_{j, k}`. -/
theorem nuForm_period_active {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k j : Fin (A.card - 1)) :
    (∮ z in C(D.center (activeIdx A hcard j), D.radius (activeIdx A hcard j)),
      nuForm D A hcard k z) = if j = k then 1 else 0 := by
  obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
  have hci : ∀ m : Fin (A.card - 1),
      CircleIntegrable (fun z => (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * etaForm D A hcard m z)
        (D.center (activeIdx A hcard j)) (D.radius (activeIdx A hcard j)) := by
    intro m
    have hdiff := etaForm_differentiableOn_scaledDomain D A hcard hρ1 hρ_sep m
    refine ((hdiff.continuousOn.mono fun z hz => ?_).circleIntegrable
      (D.radius_pos _).le).const_mul _
    have hnorm : ‖z - D.center (activeIdx A hcard j)‖ = D.radius (activeIdx A hcard j) := by
      rw [← dist_eq_norm]; exact mem_sphere.mp hz
    have hpolar := Complex.norm_mul_exp_arg_mul_I (z - D.center (activeIdx A hcard j))
    rw [hnorm] at hpolar
    have hz_eq : z = radialPoint D (activeIdx A hcard j)
        (Complex.arg (z - D.center (activeIdx A hcard j))) 0 := by
      rw [radialPoint, add_zero]; linear_combination hpolar.symm
    rw [hz_eq]
    exact radialPoint_mem_scaledDomain D A hρ1 (activeIdx_mem A hcard j) _
  simp only [nuForm, circleIntegral.integral_const_mul]
  rw [circleIntegral_finsetSum Finset.univ (fun m _ => hci m)]
  simp_rw [circleIntegral.integral_const_mul, ← activeSub_val A hcard j,
    etaForm_circleIntegral D A hcard _ (activeSub A hcard j)]
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have hsum_eq :
      (((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
        ∑ m : Fin (A.card - 1),
          (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) *
            (-((2 * Real.pi : ℝ) : ℂ) * (omegaA D A hcard m (activeSub A hcard j) : ℂ)) =
      (((∑ m : Fin (A.card - 1),
          (capMatrix D A hcard)⁻¹ k m * capMatrix D A hcard m j : ℝ)) : ℂ) := by
    have hsymm := capMatrix_symm D A hcard
    have hP_symm : ∀ m, capMatrix D A hcard m j = -omegaA D A hcard m (activeSub A hcard j) := by
      intro m
      have h := congrFun (congrFun hsymm j) m
      simpa [Matrix.transpose_apply, capMatrix, Matrix.of_apply] using h
    simp_rw [hP_symm, Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_neg]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hinv_mul : ((2 : ℂ) * (Real.pi : ℂ))⁻¹ * ((2 : ℂ) * (Real.pi : ℂ)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    calc
      ((2 : ℂ) * (Real.pi : ℂ))⁻¹ *
          ((((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) *
            (-((2 : ℂ) * (Real.pi : ℂ)) * (omegaA D A hcard m (activeSub A hcard j) : ℂ)))
          = -(((2 : ℂ) * (Real.pi : ℂ))⁻¹ * ((2 : ℂ) * (Real.pi : ℂ))) *
              ((((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) *
                (omegaA D A hcard m (activeSub A hcard j) : ℂ)) := by ring
      _ = (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) *
            -(omegaA D A hcard m (activeSub A hcard j) : ℂ) := by rw [hinv_mul]; ring
  rw [hsum_eq]
  have hmul_inv : (capMatrix D A hcard)⁻¹ * capMatrix D A hcard = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (capMatrix_posDef D A hcard).isUnit)
  have hentry := congrFun (congrFun hmul_inv k) j
  simp only [Matrix.mul_apply, Matrix.one_apply] at hentry
  rw [hentry]
  by_cases hjk : j = k
  · subst hjk; simp
  · have hkj : k ≠ j := Ne.symm hjk
    simp [hjk, hkj]

/-- **Exact `a`-Period on the Reference Circle**: `∮_{∂D_{refIdx}} ν_k dz = -1`. -/
theorem nuForm_period_ref {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    (∮ z in C(D.center (refIdx A hcard), D.radius (refIdx A hcard)),
      nuForm D A hcard k z) = -1 := by
  obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
  have hci : ∀ m : Fin (A.card - 1),
      CircleIntegrable (fun z => (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * etaForm D A hcard m z)
        (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) := by
    intro m
    have hdiff := etaForm_differentiableOn_scaledDomain D A hcard hρ1 hρ_sep m
    refine ((hdiff.continuousOn.mono fun z hz => ?_).circleIntegrable
      (D.radius_pos _).le).const_mul _
    have hnorm : ‖z - D.center (refIdx A hcard)‖ = D.radius (refIdx A hcard) := by
      rw [← dist_eq_norm]; exact mem_sphere.mp hz
    have hpolar := Complex.norm_mul_exp_arg_mul_I (z - D.center (refIdx A hcard))
    rw [hnorm] at hpolar
    have hz_eq : z = radialPoint D (refIdx A hcard)
        (Complex.arg (z - D.center (refIdx A hcard))) 0 := by
      rw [radialPoint, add_zero]; linear_combination hpolar.symm
    rw [hz_eq]
    exact radialPoint_mem_scaledDomain D A hρ1 (refIdx_mem A hcard) _
  simp only [nuForm, circleIntegral.integral_const_mul]
  rw [circleIntegral_finsetSum Finset.univ (fun m _ => hci m)]
  simp_rw [circleIntegral.integral_const_mul, ← refSub_val A hcard,
    etaForm_circleIntegral D A hcard _ (refSub A hcard)]
  have h2pi_ne : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos two_pos Real.pi_pos).ne'
  have href_sum : ∀ m : Fin (A.card - 1),
      -omegaA D A hcard m (refSub A hcard) = -∑ j : Fin (A.card - 1), capMatrix D A hcard m j := by
    intro m
    have h0 := omegaA_sum_zero D A hcard m
    rw [sum_subtype_eq_sum_active_add_ref A hcard] at h0
    have hsymm := capMatrix_symm D A hcard
    have hP : ∀ j, capMatrix D A hcard m j = -omegaA D A hcard m (activeSub A hcard j) := fun j => by
      have h := congrFun (congrFun hsymm j) m
      simpa [Matrix.transpose_apply, capMatrix, Matrix.of_apply] using h
    simp_rw [hP, Finset.sum_neg_distrib]
    linarith
  have hsum_eq :
      (((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
        ∑ m : Fin (A.card - 1),
          (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) *
            (-((2 * Real.pi : ℝ) : ℂ) * (omegaA D A hcard m (refSub A hcard) : ℂ)) =
      -(((∑ j : Fin (A.card - 1),
          ∑ m : Fin (A.card - 1), (capMatrix D A hcard)⁻¹ k m * capMatrix D A hcard m j : ℝ)) : ℂ) := by
    rw [Finset.sum_comm]
    simp only [Complex.ofReal_sum, Complex.ofReal_mul]
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have href_c : (-(omegaA D A hcard m (refSub A hcard) : ℂ)) =
        -∑ j : Fin (A.card - 1), (capMatrix D A hcard m j : ℂ) := by
      exact_mod_cast href_sum m
    have hinv_mul : ((2 : ℂ) * (Real.pi : ℂ))⁻¹ * ((2 : ℂ) * (Real.pi : ℂ)) = 1 :=
      inv_mul_cancel₀ (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
    calc
      ((2 : ℂ) * (Real.pi : ℂ))⁻¹ * ((((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) *
          (-((2 : ℂ) * (Real.pi : ℂ)) * (omegaA D A hcard m (refSub A hcard) : ℂ)))
          = (((2 : ℂ) * (Real.pi : ℂ))⁻¹ * ((2 : ℂ) * (Real.pi : ℂ))) *
              ((((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * (-(omegaA D A hcard m (refSub A hcard) : ℂ))) := by ring
      _ = (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * (-(omegaA D A hcard m (refSub A hcard) : ℂ)) := by
            rw [hinv_mul, one_mul]
      _ = -∑ j : Fin (A.card - 1),
            (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * (capMatrix D A hcard m j : ℂ) := by
            rw [href_c, mul_neg, Finset.mul_sum]
  rw [hsum_eq]
  have hmul_inv : (capMatrix D A hcard)⁻¹ * capMatrix D A hcard = 1 :=
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp (capMatrix_posDef D A hcard).isUnit)
  have hrow_sum : (∑ j : Fin (A.card - 1),
      ∑ m : Fin (A.card - 1), (capMatrix D A hcard)⁻¹ k m * capMatrix D A hcard m j) = 1 := by
    have hentry : ∀ j : Fin (A.card - 1),
        (∑ m : Fin (A.card - 1), (capMatrix D A hcard)⁻¹ k m * capMatrix D A hcard m j) =
          if k = j then 1 else 0 := fun j => by
      have h := congrFun (congrFun hmul_inv k) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using h
    simp_rw [hentry]
    simp
  rw [hrow_sum]
  simp


/-! ### Uniqueness of Canonical 1-Forms `ν_k` from Periods and Boundary Reality -/

/-- **Annulus Cauchy Integral Formula**: for `f` continuous on `closedBall c r₂ \ ball c r₁` and
holomorphic on `ball c r₂ \ closedBall c r₁`, every `w` in the open annulus satisfies
`(2πi) f(w) = ∮_{C(c, r₂)} (ζ - w)⁻¹ f(ζ) dζ - ∮_{C(c, r₁)} (ζ - w)⁻¹ f(ζ) dζ`. -/
private lemma annulus_cauchy_formula {c w : ℂ} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    {f : ℂ → ℂ} (hc : ContinuousOn f (closedBall c r₂ \ ball c r₁))
    (hd : ∀ z ∈ ball c r₂ \ closedBall c r₁, DifferentiableAt ℂ f z)
    (hw : w ∈ ball c r₂ \ closedBall c r₁) :
    (2 * Real.pi * I : ℂ) * f w =
      (∮ ζ in C(c, r₂), (ζ - w)⁻¹ * f ζ) - (∮ ζ in C(c, r₁), (ζ - w)⁻¹ * f ζ) := by
  have hr₂ : 0 < r₂ := lt_trans hr₁ hr₁₂
  let h : ℂ → ℂ := fun ζ => if ζ = w then deriv f w else (f ζ - f w) / (ζ - w)
  have hopen_ann : IsOpen (ball c r₂ \ closedBall c r₁) := isOpen_ball.sdiff isClosed_closedBall
  have hh_cont : ContinuousOn h (closedBall c r₂ \ ball c r₁) := by
    intro ζ hζ
    by_cases hζw : ζ = w
    · rw [hζw]
      have hf_at : HasDerivAt f (deriv f w) w := (hd w hw).hasDerivAt
      have htend : Tendsto (fun u => (u - w)⁻¹ * (f u - f w)) (𝓝[≠] w) (𝓝 (deriv f w)) :=
        (hasDerivAt_iff_tendsto_slope.mp hf_at).congr fun u => by simp [slope_def_field, div_eq_inv_mul]
      have hcont_at : ContinuousAt h w := by
        rw [Metric.continuousAt_iff]
        intro ε hε
        obtain ⟨δ, hδ, hball⟩ := Metric.tendsto_nhdsWithin_nhds.mp htend ε hε
        refine ⟨δ, hδ, fun u hu => ?_⟩
        by_cases huw : u = w
        · subst huw; simpa using hε
        · have h1 := hball huw hu
          simpa only [h, huw, ↓reduceIte, div_eq_inv_mul] using h1
      exact hcont_at.continuousWithinAt
    · have hne : ζ - w ≠ 0 := sub_ne_zero.mpr hζw
      have hquot : ContinuousWithinAt (fun u => (f u - f w) / (u - w))
          (closedBall c r₂ \ ball c r₁) ζ :=
        ((hc ζ hζ).sub continuousWithinAt_const).div
          (continuousWithinAt_id.sub continuousWithinAt_const) hne
      have hev : (fun u => (f u - f w) / (u - w)) =ᶠ[𝓝[closedBall c r₂ \ ball c r₁] ζ] h := by
        filter_upwards [nhdsWithin_le_nhds (isOpen_ne.mem_nhds hζw)] with u hu
        have huw : u ≠ w := hu
        simp [h, huw]
      exact hquot.congr_of_eventuallyEq hev.symm (by simp [h, hζw])
  have hh_diff : ∀ ζ ∈ (ball c r₂ \ closedBall c r₁) \ {w}, DifferentiableAt ℂ h ζ := by
    intro ζ hζ
    have hζw : ζ ≠ w := hζ.2
    have hne : ζ - w ≠ 0 := sub_ne_zero.mpr hζw
    have hq : DifferentiableAt ℂ (fun u => (f u - f w) / (u - w)) ζ :=
      DifferentiableAt.div ((hd ζ hζ.1).sub (differentiableAt_const _))
        (differentiableAt_id.sub (differentiableAt_const _)) hne
    have hev : (fun u => (f u - f w) / (u - w)) =ᶠ[𝓝 ζ] h := by
      filter_upwards [isOpen_ne.mem_nhds hζw] with u hu
      have huw : u ≠ w := hu
      simp [h, huw]
    exact hq.congr_of_eventuallyEq hev.symm
  have heq := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr₁ hr₁₂.le (Set.countable_singleton w) hh_cont hh_diff
  -- Split `h` on `C(c, r₂)` and `C(c, r₁)`
  have hsplit : ∀ r : ℝ, 0 < r → (∀ ζ ∈ sphere c r, ζ ≠ w) →
      sphere c r ⊆ closedBall c r₂ \ ball c r₁ →
      (∮ ζ in C(c, r), h ζ) =
        (∮ ζ in C(c, r), (ζ - w)⁻¹ * f ζ) - f w * (∮ ζ in C(c, r), (ζ - w)⁻¹) := by
    intro r hr hne hsub
    have h1 : ContinuousOn (fun ζ => (ζ - w)⁻¹ * f ζ) (sphere c r) :=
      (continuousOn_id.sub continuousOn_const).inv₀ (fun ζ hζ => sub_ne_zero.mpr (hne ζ hζ))
        |>.mul (hc.mono hsub)
    have h2 : ContinuousOn (fun ζ => f w * (ζ - w)⁻¹) (sphere c r) :=
      continuousOn_const.mul
        ((continuousOn_id.sub continuousOn_const).inv₀ (fun ζ hζ => sub_ne_zero.mpr (hne ζ hζ)))
    have hcongr : ∀ ζ ∈ sphere c r, h ζ = (ζ - w)⁻¹ * f ζ - f w * (ζ - w)⁻¹ := by
      intro ζ hζ
      simp only [h, hne ζ hζ, ↓reduceIte]
      ring
    rw [circleIntegral.integral_congr hr.le hcongr,
      circleIntegral.integral_sub (h1.circleIntegrable hr.le) (h2.circleIntegrable hr.le),
      circleIntegral.integral_const_mul]
  have hne2 : ∀ ζ ∈ sphere c r₂, ζ ≠ w := fun ζ hζ h0 => by
    rw [h0] at hζ
    have h1 : dist w c = r₂ := mem_sphere.mp hζ
    have h2 : dist w c < r₂ := mem_ball.mp hw.1
    linarith
  have hsub2 : sphere c r₂ ⊆ closedBall c r₂ \ ball c r₁ := fun ζ hζ =>
    ⟨sphere_subset_closedBall hζ, fun hlt => by
      have h1 : dist ζ c = r₂ := mem_sphere.mp hζ
      have h2 : dist ζ c < r₁ := mem_ball.mp hlt
      linarith⟩
  have hne1 : ∀ ζ ∈ sphere c r₁, ζ ≠ w := fun ζ hζ h0 => by
    rw [h0] at hζ
    exact hw.2 (sphere_subset_closedBall hζ)
  have hsub1 : sphere c r₁ ⊆ closedBall c r₂ \ ball c r₁ := fun ζ hζ =>
    ⟨by rw [mem_closedBall]; linarith [mem_sphere.mp hζ], fun hlt => by
      linarith [mem_sphere.mp hζ, mem_ball.mp hlt]⟩
  rw [hsplit r₂ hr₂ hne2 hsub2, hsplit r₁ hr₁ hne1 hsub1] at heq
  have hint2 : (∮ ζ in C(c, r₂), (ζ - w)⁻¹) = 2 * Real.pi * I :=
    circleIntegral.integral_sub_inv_of_mem_ball hw.1
  have hint1 : (∮ ζ in C(c, r₁), (ζ - w)⁻¹) = 0 := by
    have hdiff_cb : DifferentiableOn ℂ (fun ζ : ℂ => (ζ - w)⁻¹) (closedBall c r₁) := by
      intro ζ hζ
      have hne : ζ - w ≠ 0 := sub_ne_zero.mpr fun h0 => hw.2 (h0 ▸ hζ)
      have hsub : DifferentiableAt ℂ (fun u : ℂ => u - w) ζ := differentiableAt_id.sub_const _
      exact (hsub.inv hne).differentiableWithinAt
    have hdc : DiffContOnCl ℂ (fun ζ : ℂ => (ζ - w)⁻¹) (ball c r₁) :=
      ⟨hdiff_cb.mono ball_subset_closedBall,
        by rw [closure_ball _ hr₁.ne']; exact hdiff_cb.continuousOn⟩
    exact hdc.circleIntegral_eq_zero hr₁.le
  rw [hint2, hint1, mul_zero, sub_zero] at heq
  linear_combination -heq

/-- Laurent coefficient of `f` on the circle `C(c, r)`. -/
private noncomputable def outerLaurentCoeff (c : ℂ) (r : ℝ) (f : ℂ → ℂ) (m : ℕ) : ℂ :=
  ((2 * Real.pi * I : ℂ)⁻¹) * ∮ ζ in C(c, r), f ζ * (ζ - c) ^ m

/-- Uniform Cauchy bound and exterior Laurent expansion of the outer Cauchy integral. -/
private lemma outer_cauchy_eq_laurent {c : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf_cont : ContinuousOn f (sphere c r)) :
    (∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ‖outerLaurentCoeff c r f m‖ ≤ M * r ^ m) ∧
    (∀ z : ℂ, r < ‖z - c‖ →
      -((2 * Real.pi * I : ℂ)⁻¹) * (∮ ζ in C(c, r), (ζ - z)⁻¹ * f ζ) =
        ∑' m : ℕ, outerLaurentCoeff c r f m / (z - c) ^ (m + 1)) := by
  have hcomp : IsCompact (sphere c r) := isCompact_sphere c r
  have hbdd : ∃ K : ℝ, 0 ≤ K ∧ ∀ ζ ∈ sphere c r, ‖f ζ‖ ≤ K := by
    obtain ⟨K₀, hK₀⟩ := (hcomp.image_of_continuousOn hf_cont.norm).isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max K₀ 0, le_max_right _ _, fun ζ hζ => ?_⟩
    have hmem : ‖f ζ‖ ∈ closedBall (0 : ℝ) K₀ := hK₀ ⟨ζ, hζ, rfl⟩
    rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hmem
    exact hmem.trans (le_max_left _ _)
  obtain ⟨K, hK0, hK⟩ := hbdd
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
  constructor
  · refine ⟨r * K, mul_nonneg hr.le hK0, fun m => ?_⟩
    rw [outerLaurentCoeff, norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hle : ‖∮ ζ in C(c, r), f ζ * (ζ - c) ^ m‖ ≤ 2 * Real.pi * r * (K * r ^ m) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hr.le fun ζ hζ => ?_
      rw [norm_mul, norm_pow]
      have hdist : ‖ζ - c‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hζ
      rw [hdist]
      exact mul_le_mul_of_nonneg_right (hK ζ hζ) (pow_nonneg hr.le m)
    calc
      (2 * Real.pi)⁻¹ * ‖∮ ζ in C(c, r), f ζ * (ζ - c) ^ m‖
          ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * r * (K * r ^ m)) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr h2pi_pos.le)
      _ = (r * K) * r ^ m := by field_simp [h2pi_pos.ne']
  · intro z hz
    have hzc_pos : 0 < ‖z - c‖ := lt_trans hr hz
    have hzc_ne : z - c ≠ 0 := norm_ne_zero_iff.mp hzc_pos.ne'
    let q : ℝ := r / ‖z - c‖
    have hq0 : 0 ≤ q := div_nonneg hr.le hzc_pos.le
    have hq1 : q < 1 := (div_lt_one hzc_pos).mpr hz
    let g : ℕ → ℝ → ℂ := fun m θ =>
      deriv (circleMap c r) θ • (f (circleMap c r θ) * (circleMap c r θ - c) ^ m / (z - c) ^ (m + 1))
    let M : ℕ → ℝ := fun m => (r * K / ‖z - c‖) * q ^ m
    have hM_sum : Summable M := (summable_geometric_of_lt_one hq0 hq1).mul_left _
    have hM_le : ∀ m θ, ‖g m θ‖ ≤ M m := by
      intro m θ
      have hcm : circleMap c r θ ∈ sphere c r := circleMap_mem_sphere c hr.le θ
      have hderiv_n : ‖deriv (circleMap c r) θ‖ = r := by
        rw [deriv_circleMap, circleMap, zero_add, norm_mul, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one, mul_one]
      have hdist : ‖circleMap c r θ - c‖ = r := by rw [← dist_eq_norm]; exact mem_sphere.mp hcm
      simp only [g, smul_eq_mul, norm_mul, norm_div, norm_pow, hderiv_n, hdist, M, q]
      rw [pow_succ, div_pow]
      have hrew : r * (‖f (circleMap c r θ)‖ * r ^ m / (‖z - c‖ ^ m * ‖z - c‖)) =
          (r * ‖f (circleMap c r θ)‖ / ‖z - c‖) * (r ^ m / ‖z - c‖ ^ m) := by
        field_simp [hzc_pos.ne']
      rw [hrew]
      exact mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hK _ hcm) hr.le) hzc_pos.le)
        (div_nonneg (pow_nonneg hr.le m) (pow_nonneg hzc_pos.le m))
    have hg_cont : ∀ m : ℕ, Continuous (g m) := by
      intro m
      have hfc : Continuous (fun θ : ℝ => f (circleMap c r θ)) :=
        hf_cont.comp_continuous (continuous_circleMap c r) (fun θ => circleMap_mem_sphere c hr.le θ)
      have hc1 : Continuous (fun θ : ℝ => deriv (circleMap c r) θ) := by
        simp only [deriv_circleMap]; unfold circleMap; fun_prop
      have hc2 : Continuous (fun θ : ℝ => (circleMap c r θ - c) ^ m) := by
        unfold circleMap; fun_prop
      exact hc1.smul ((hfc.mul hc2).div_const _)
    have hpt_sum : ∀ θ : ℝ,
        HasSum (fun m : ℕ => g m θ)
          (-(deriv (circleMap c r) θ • ((circleMap c r θ - z)⁻¹ * f (circleMap c r θ)))) := by
      intro θ
      set ζ := circleMap c r θ
      have hratio_lt : ‖(ζ - c) / (z - c)‖ < 1 := by
        rw [norm_div]
        have hdist : ‖ζ - c‖ = r := by
          rw [← dist_eq_norm]; exact mem_sphere.mp (circleMap_mem_sphere c hr.le θ)
        rw [hdist]
        exact hq1
      have hgeom := hasSum_geometric_of_norm_lt_one hratio_lt
      have hident : -(deriv (circleMap c r) θ * ((ζ - z)⁻¹ * f ζ)) =
          (deriv (circleMap c r) θ * f ζ / (z - c)) * (1 - (ζ - c) / (z - c))⁻¹ := by
        have hne1 : ζ - z ≠ 0 := by
          intro h0
          have h1 : ‖ζ - c‖ = r := by
            rw [← dist_eq_norm]; exact mem_sphere.mp (circleMap_mem_sphere c hr.le θ)
          have h2 : ζ = z := sub_eq_zero.mp h0
          rw [h2] at h1; linarith
        have hne2 : (1 : ℂ) - (ζ - c) / (z - c) ≠ 0 := by
          intro h0
          have : (ζ - c) / (z - c) = 1 := sub_eq_zero.mp h0 |>.symm
          have h1 := congrArg norm this
          rw [norm_one] at h1; linarith
        have h1 : (1 : ℂ) - (ζ - c) / (z - c) = -(ζ - z) / (z - c) := by
          field_simp [hzc_ne]; ring
        rw [h1, inv_div]
        field_simp [hzc_ne, hne1]
      have hscaled := hgeom.mul_left (deriv (circleMap c r) θ * f ζ / (z - c))
      rw [← hident] at hscaled
      refine hscaled.congr_fun fun m => ?_
      simp only [g, smul_eq_mul, ζ, div_pow, pow_succ]
      field_simp [hzc_ne]
    have hdom := intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ => M m) (fun m => (hg_cont m).aestronglyMeasurable)
      (fun m => Eventually.of_forall fun θ _ => hM_le m θ)
      (Eventually.of_forall fun _ _ => hM_sum)
      (intervalIntegrable_const (μ := MeasureTheory.volume) (a := 0) (b := 2 * Real.pi))
      (Eventually.of_forall fun θ _ => hpt_sum θ)
    have hLHS : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        -(deriv (circleMap c r) θ • ((circleMap c r θ - z)⁻¹ * f (circleMap c r θ)))) =
        -(∮ ζ in C(c, r), (ζ - z)⁻¹ * f ζ) := by
      rw [intervalIntegral.integral_neg, circleIntegral]
    rw [hLHS] at hdom
    have hterm : ∀ m : ℕ,
        ((2 * Real.pi * I : ℂ)⁻¹) * (∫ θ in (0 : ℝ)..(2 * Real.pi), g m θ) =
          outerLaurentCoeff c r f m / (z - c) ^ (m + 1) := by
      intro m
      have h1 : (∫ θ in (0 : ℝ)..(2 * Real.pi), g m θ) =
          (∮ ζ in C(c, r), f ζ * (ζ - c) ^ m) / (z - c) ^ (m + 1) := by
        rw [circleIntegral, ← intervalIntegral.integral_div]
        refine intervalIntegral.integral_congr fun θ _ => ?_
        simp only [g, smul_eq_mul]; ring
      rw [h1, outerLaurentCoeff]; ring
    have hscaled := hdom.mul_left ((2 * Real.pi * I : ℂ)⁻¹)
    rw [mul_neg, ← neg_mul] at hscaled
    exact (hscaled.congr_fun fun m => (hterm m).symm).tsum_eq.symm

/-- **Global Laurent Decomposition on `scaledDomain`**: any function `f` holomorphic on
`scaledDomain D A lam` (`lam > 1`) with `f(z) → 0` at `∞` decomposes on `scaledDomain D A μ`
(`μ := (1 + lam) / 2`) as `∑ j ∈ A, ∑' m, c_{j, m} / (z - z_j)^(m+1)` where
`c_{j, m} = outerLaurentCoeff (D.center j) (D.radius j / μ) f m`. -/
private lemma laurent_decomp_of_differentiableOn_scaledDomain {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) {lam : ℝ} (hlam : 1 < lam) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (scaledDomain D A lam))
    (hf_tend0 : Tendsto f (cocompact ℂ) (𝓝 0)) :
    let μ : ℝ := (1 + lam) / 2
    (1 < μ ∧ μ < lam) ∧
    (∀ j : { i : Fin n // i ∈ A },
      (∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ‖outerLaurentCoeff (D.center j.1) (D.radius j.1 / μ) f m‖ ≤
        M * (D.radius j.1 / μ) ^ m) ∧
      outerLaurentCoeff (D.center j.1) (D.radius j.1 / μ) f 0 =
        ((2 * Real.pi * I : ℂ)⁻¹) * ∮ ζ in C(D.center j.1, D.radius j.1), f ζ) ∧
    (∀ z ∈ scaledDomain D A μ,
      f z = ∑ j : { i : Fin n // i ∈ A },
        ∑' m : ℕ, outerLaurentCoeff (D.center j.1) (D.radius j.1 / μ) f m / (z - D.center j.1) ^ (m + 1)) := by
  classical
  intro μ
  have hμ1 : 1 < μ := by dsimp only [μ]; linarith
  have hμlam : μ < lam := by dsimp only [μ]; linarith
  have hμ0 : 0 < μ := by linarith
  have hlam0 : 0 < lam := by linarith
  -- Annulus `closedBall z_j r_j \ ball z_j (r_j / μ)` lies inside `scaledDomain D A lam`
  have hann_sub : ∀ j : { i : Fin n // i ∈ A },
      closedBall (D.center j.1) (D.radius j.1) \ ball (D.center j.1) (D.radius j.1 / μ) ⊆
        scaledDomain D A lam := by
    intro j z hz
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq]
    intro i hi
    by_cases hij : i = j.1
    · rw [hij]
      have hge : D.radius j.1 / μ ≤ dist z (D.center j.1) := not_lt.mp (by simpa [mem_ball] using hz.2)
      have hlt : D.radius j.1 / lam < D.radius j.1 / μ :=
        div_lt_div_of_pos_left (D.radius_pos j.1) hμ0 hμlam
      linarith
    · have hsep := D.disjoint j.1 i (Ne.symm hij)
      have hle : dist z (D.center j.1) ≤ D.radius j.1 := mem_closedBall.mp hz.1
      have htri := dist_triangle (D.center j.1) z (D.center i)
      rw [dist_comm (D.center j.1) z] at htri
      have hlt : D.radius i / lam < D.radius i := div_lt_self (D.radius_pos i) hlam
      linarith
  have hsphere_sub : ∀ j : { i : Fin n // i ∈ A },
      sphere (D.center j.1) (D.radius j.1 / μ) ⊆ scaledDomain D A lam := fun j z hz =>
    hann_sub j ⟨by rw [mem_closedBall]; linarith [mem_sphere.mp hz, div_lt_self (D.radius_pos j.1) hμ1],
      by simp [mem_ball, mem_sphere.mp hz]⟩
  have hf_cont_sph : ∀ j : { i : Fin n // i ∈ A },
      ContinuousOn f (sphere (D.center j.1) (D.radius j.1 / μ)) := fun j =>
    hf_diff.continuousOn.mono (hsphere_sub j)
  have hf_ci_sph : ∀ j : { i : Fin n // i ∈ A },
      CircleIntegrable f (D.center j.1) (D.radius j.1 / μ) := fun j =>
    (hf_cont_sph j).circleIntegrable (div_pos (D.radius_pos j.1) hμ0).le
  -- Outer Cauchy integral for each disk `j`
  let f_part : { i : Fin n // i ∈ A } → ℂ → ℂ := fun j z =>
    -((2 * Real.pi * I : ℂ)⁻¹) * ∮ ζ in C(D.center j.1, D.radius j.1 / μ), (ζ - z)⁻¹ * f ζ
  -- Inner radius `r_inner j := D.radius j * (1 + μ⁻¹) / 2` satisfies `r_j / μ < r_inner j < r_j`
  let r_inner : { i : Fin n // i ∈ A } → ℝ := fun j => D.radius j.1 * (1 + μ⁻¹) / 2
  have hr_inner_gt : ∀ j, D.radius j.1 / μ < r_inner j := by
    intro j
    have hinv : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
    have hr := D.radius_pos j.1
    dsimp only [r_inner]
    rw [div_eq_mul_inv]
    nlinarith
  have hr_inner_lt : ∀ j, r_inner j < D.radius j.1 := by
    intro j
    have hinv : μ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hμ1
    have hr := D.radius_pos j.1
    dsimp only [r_inner]
    nlinarith
  have hr_inner_pos : ∀ j, 0 < r_inner j := fun j =>
    lt_trans (div_pos (D.radius_pos j.1) hμ0) (hr_inner_gt j)
  have hsphere_in_sub : ∀ j : { i : Fin n // i ∈ A },
      sphere (D.center j.1) (r_inner j) ⊆ scaledDomain D A lam := fun j z hz =>
    hann_sub j ⟨by rw [mem_closedBall]; linarith [mem_sphere.mp hz, hr_inner_lt j],
      by rw [mem_ball]; linarith [mem_sphere.mp hz, hr_inner_gt j]⟩
  have hf_ci_in : ∀ j : { i : Fin n // i ∈ A },
      CircleIntegrable f (D.center j.1) (r_inner j) := fun j =>
    (hf_diff.continuousOn.mono (hsphere_in_sub j)).circleIntegrable (hr_inner_pos j).le
  -- Balls `ball (D.center j) (r_inner j)` are pairwise disjoint
  have hballs_disj : ∀ j k : { i : Fin n // i ∈ A }, j ≠ k →
      Disjoint (ball (D.center j.1) (r_inner j)) (ball (D.center k.1) (r_inner k)) := by
    intro j k hjk
    rw [Set.disjoint_left]
    intro z hzj hzk
    have hjk' : j.1 ≠ k.1 := fun h => hjk (Subtype.ext h)
    have hsep := D.disjoint j.1 k.1 hjk'
    have htri := dist_triangle (D.center j.1) z (D.center k.1)
    rw [dist_comm (D.center j.1) z] at htri
    linarith [mem_ball.mp hzj, mem_ball.mp hzk, hr_inner_lt j, hr_inner_lt k]
  -- Define entire extension `G : ℂ → ℂ`
  let f_in : { i : Fin n // i ∈ A } → ℂ → ℂ := fun k z =>
    ((2 * Real.pi * I : ℂ)⁻¹) * ∮ ζ in C(D.center k.1, r_inner k), (ζ - z)⁻¹ * f ζ
  let G : ℂ → ℂ := fun z =>
    if h : ∃ k : { i : Fin n // i ∈ A }, z ∈ ball (D.center k.1) (r_inner k) then
      f_in h.choose z - ∑ i ∈ Finset.univ.erase h.choose, f_part i z
    else
      f z - ∑ i : { i : Fin n // i ∈ A }, f_part i z
  -- On `ball z_k (r_inner k) \ closedBall z_k (r_k / μ)`, `f z - f_part k z = f_in k z`
  have hmatch_ann : ∀ (k : { i : Fin n // i ∈ A }) (z : ℂ),
      z ∈ ball (D.center k.1) (r_inner k) \ closedBall (D.center k.1) (D.radius k.1 / μ) →
      f z - f_part k z = f_in k z := by
    intro k z hz
    have hann_sub_k : closedBall (D.center k.1) (r_inner k) \ ball (D.center k.1) (D.radius k.1 / μ) ⊆
        scaledDomain D A lam :=
      (Set.sdiff_subset_sdiff_left (closedBall_subset_closedBall (hr_inner_lt k).le)).trans (hann_sub k)
    have hopen_sc := isOpen_scaledDomain D A lam
    have hopen_sub : ball (D.center k.1) (r_inner k) \ closedBall (D.center k.1) (D.radius k.1 / μ) ⊆
        scaledDomain D A lam :=
      (Set.sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall).trans hann_sub_k
    have hcauchy := annulus_cauchy_formula (div_pos (D.radius_pos k.1) hμ0) (hr_inner_gt k)
      (hf_diff.continuousOn.mono hann_sub_k)
      (fun w hw => (hf_diff w (hopen_sub hw)).differentiableAt (hopen_sc.mem_nhds (hopen_sub hw))) hz
    have h2piI : (2 * Real.pi * I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_pos.ne')) Complex.I_ne_zero
    simp only [f_part, f_in]
    calc
      f z - -((2 * Real.pi * I : ℂ)⁻¹) * ∮ ζ in C(D.center k.1, D.radius k.1 / μ), (ζ - z)⁻¹ * f ζ
          = ((2 * Real.pi * I : ℂ)⁻¹) *
              ((2 * Real.pi * I : ℂ) * f z +
                ∮ ζ in C(D.center k.1, D.radius k.1 / μ), (ζ - z)⁻¹ * f ζ) := by
            field_simp [h2piI]; ring
      _ = ((2 * Real.pi * I : ℂ)⁻¹) * ∮ ζ in C(D.center k.1, r_inner k), (ζ - z)⁻¹ * f ζ := by
            rw [hcauchy]; ring
  -- `G` equals `f_in k - ∑ i ≠ k, f_part i` on `ball z_k (r_inner k)`
  have hG_on_ball : ∀ (k : { i : Fin n // i ∈ A }) (z : ℂ),
      z ∈ ball (D.center k.1) (r_inner k) →
      G z = f_in k z - ∑ i ∈ Finset.univ.erase k, f_part i z := by
    intro k z hz
    have hex : ∃ j : { i : Fin n // i ∈ A }, z ∈ ball (D.center j.1) (r_inner j) := ⟨k, hz⟩
    simp only [G, hex, ↓reduceDIte]
    have hch : hex.choose = k := by
      by_contra hne
      exact Set.disjoint_left.mp (hballs_disj hex.choose k hne) hex.choose_spec hz
    rw [hch]
  -- `G` equals `f - ∑ i, f_part i` on `scaledDomain D A μ`
  have hG_on_sc : ∀ z ∈ scaledDomain D A μ,
      G z = f z - ∑ i : { i : Fin n // i ∈ A }, f_part i z := by
    intro z hz
    by_cases hex : ∃ k : { i : Fin n // i ∈ A }, z ∈ ball (D.center k.1) (r_inner k)
    · obtain ⟨k, hzk⟩ := hex
      rw [hG_on_ball k z hzk]
      have hz_out : z ∉ closedBall (D.center k.1) (D.radius k.1 / μ) := by
        simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
        rw [mem_closedBall, not_le]
        exact hz k.1 k.2
      rw [← hmatch_ann k z ⟨hzk, hz_out⟩, ← Finset.add_sum_erase _ _ (Finset.mem_univ k)]
      ring
    · simp only [G, hex, ↓reduceDIte]
  -- `G` is entire!
  have hG_diff : Differentiable ℂ G := by
    intro z
    by_cases hex : ∃ k : { i : Fin n // i ∈ A }, z ∈ ball (D.center k.1) (r_inner k)
    · obtain ⟨k, hzk⟩ := hex
      have hdiff_in : DifferentiableAt ℂ (f_in k) z := by
        have hns : z ∉ sphere (D.center k.1) |r_inner k| := by
          rw [abs_of_pos (hr_inner_pos k), mem_sphere]
          exact ne_of_lt (mem_ball.mp hzk)
        have hd := Complex.hasDerivAt_circleIntegral_sub_inv_smul (hf_ci_in k) hns
        exact (hd.differentiableAt.const_mul ((2 * Real.pi * I : ℂ)⁻¹)).congr_of_eventuallyEq
          (Eventually.of_forall fun w => by simp only [f_in, smul_eq_mul])
      have hdiff_other : DifferentiableAt ℂ (fun w => ∑ i ∈ Finset.univ.erase k, f_part i w) z := by
        refine DifferentiableAt.fun_sum fun i hi => ?_
        have hik : i ≠ k := Finset.ne_of_mem_erase hi
        have hns : z ∉ sphere (D.center i.1) |D.radius i.1 / μ| := by
          rw [abs_of_pos (div_pos (D.radius_pos i.1) hμ0), mem_sphere]
          have hsep := D.disjoint k.1 i.1 (fun h => hik (Subtype.ext h.symm))
          have htri := dist_triangle (D.center k.1) z (D.center i.1)
          rw [dist_comm (D.center k.1) z] at htri
          have hlt := div_lt_self (D.radius_pos i.1) hμ1
          linarith [mem_ball.mp hzk, hr_inner_lt k]
        have hd := Complex.hasDerivAt_circleIntegral_sub_inv_smul (hf_ci_sph i) hns
        exact (hd.differentiableAt.const_mul (-((2 * Real.pi * I : ℂ)⁻¹))).congr_of_eventuallyEq
          (Eventually.of_forall fun w => by simp only [f_part, smul_eq_mul])
      refine (hdiff_in.sub hdiff_other).congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hzk] with w hw
      exact hG_on_ball k w hw
    · have hz_sc : z ∈ scaledDomain D A μ := by
        simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq]
        intro i hi
        push Not at hex
        have hnot := hex ⟨i, hi⟩
        rw [mem_ball, not_lt] at hnot
        exact lt_of_lt_of_le (hr_inner_gt ⟨i, hi⟩) hnot
      have hsc_sub : scaledDomain D A μ ⊆ scaledDomain D A lam := by
        intro w hw
        simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hw ⊢
        intro i hi
        exact lt_trans (div_lt_div_of_pos_left (D.radius_pos i) hμ0 hμlam) (hw i hi)
      have hdiff_f : DifferentiableAt ℂ f z :=
        (hf_diff z (hsc_sub hz_sc)).differentiableAt ((isOpen_scaledDomain D A lam).mem_nhds (hsc_sub hz_sc))
      have hdiff_parts : DifferentiableAt ℂ (fun w => ∑ i : { i : Fin n // i ∈ A }, f_part i w) z := by
        refine DifferentiableAt.fun_sum fun i _ => ?_
        have hns : z ∉ sphere (D.center i.1) |D.radius i.1 / μ| := by
          rw [abs_of_pos (div_pos (D.radius_pos i.1) hμ0), mem_sphere]
          simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz_sc
          exact ne_of_gt (hz_sc i.1 i.2)
        have hd := Complex.hasDerivAt_circleIntegral_sub_inv_smul (hf_ci_sph i) hns
        exact (hd.differentiableAt.const_mul (-((2 * Real.pi * I : ℂ)⁻¹))).congr_of_eventuallyEq
          (Eventually.of_forall fun w => by simp only [f_part, smul_eq_mul])
      refine (hdiff_f.sub hdiff_parts).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_scaledDomain D A μ).mem_nhds hz_sc] with w hw
      exact hG_on_sc w hw
  -- `f_part j z → 0` at `∞` for each `j`
  have hf_part_tend0 : ∀ j : { i : Fin n // i ∈ A }, Tendsto (f_part j) (cocompact ℂ) (𝓝 0) := by
    intro j
    obtain ⟨M, hM0, hM⟩ := (outer_cauchy_eq_laurent (div_pos (D.radius_pos j.1) hμ0) (hf_cont_sph j)).1
    have hcoeff_eq := (outer_cauchy_eq_laurent (div_pos (D.radius_pos j.1) hμ0) (hf_cont_sph j)).2
    have hr' := div_pos (D.radius_pos j.1) hμ0
    have hbound_ev : ∀ᶠ z in cocompact ℂ, ‖f_part j z‖ ≤ (4 * M) * ‖z‖⁻¹ := by
      filter_upwards [eventually_norm_ge_cocompact (2 * ‖D.center j.1‖ + 4 * (D.radius j.1 / μ) + 1)] with z hz
      have hdist_ge : ‖z‖ / 2 ≤ ‖z - D.center j.1‖ := by
        have := norm_sub_norm_le z (D.center j.1); linarith
      have hdist_gt : 2 * (D.radius j.1 / μ) ≤ ‖z - D.center j.1‖ := by
        have := norm_sub_norm_le z (D.center j.1); linarith [norm_nonneg (D.center j.1)]
      have hdn_pos : 0 < ‖z - D.center j.1‖ := by linarith
      have hgt : D.radius j.1 / μ < ‖z - D.center j.1‖ := by linarith
      dsimp only [f_part]; rw [hcoeff_eq z hgt]
      have hterm : ∀ m : ℕ, ‖outerLaurentCoeff (D.center j.1) (D.radius j.1 / μ) f m / (z - D.center j.1) ^ (m + 1)‖ ≤
          (M / ‖z - D.center j.1‖) * (1 / 2 : ℝ) ^ m := by
        intro m
        rw [norm_div, norm_pow, pow_succ]
        have hrat : (D.radius j.1 / μ) / ‖z - D.center j.1‖ ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hdn_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        calc
          ‖outerLaurentCoeff (D.center j.1) (D.radius j.1 / μ) f m‖ / (‖z - D.center j.1‖ ^ m * ‖z - D.center j.1‖)
              ≤ (M * (D.radius j.1 / μ) ^ m) / (‖z - D.center j.1‖ ^ m * ‖z - D.center j.1‖) :=
                div_le_div_of_nonneg_right (hM m) (by positivity)
          _ = (M / ‖z - D.center j.1‖) * ((D.radius j.1 / μ) / ‖z - D.center j.1‖) ^ m := by
                rw [div_pow]; ring
          _ ≤ (M / ‖z - D.center j.1‖) * (1 / 2 : ℝ) ^ m :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat m) (by positivity)
      have hdom : Summable (fun m : ℕ => (M / ‖z - D.center j.1‖) * (1 / 2 : ℝ) ^ m) :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hsum_n : Summable (fun m : ℕ =>
          ‖outerLaurentCoeff (D.center j.1) (D.radius j.1 / μ) f m / (z - D.center j.1) ^ (m + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom
      have hz_pos : 0 < ‖z‖ := by linarith [norm_nonneg (D.center j.1)]
      calc
        ‖∑' m : ℕ, outerLaurentCoeff (D.center j.1) (D.radius j.1 / μ) f m / (z - D.center j.1) ^ (m + 1)‖
            ≤ ∑' m : ℕ, ‖outerLaurentCoeff (D.center j.1) (D.radius j.1 / μ) f m / (z - D.center j.1) ^ (m + 1)‖ :=
              norm_tsum_le_tsum_norm hsum_n
        _ ≤ ∑' m : ℕ, (M / ‖z - D.center j.1‖) * (1 / 2 : ℝ) ^ m :=
              hsum_n.tsum_le_tsum hterm hdom
        _ = (M / ‖z - D.center j.1‖) * 2 := by
              rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
        _ ≤ (M / (‖z‖ / 2)) * 2 :=
              mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left hM0 (half_pos hz_pos) hdist_ge) (by norm_num)
        _ = (4 * M) * ‖z‖⁻¹ := by field_simp [hz_pos.ne']; ring
    have hnorm_inv : Tendsto (fun z : ℂ => ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) := by
      simpa [norm_inv] using tendsto_inv_cocompact.norm
    have hnorm0 : Tendsto (fun z : ℂ => ‖f_part j z‖) (cocompact ℂ) (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound_ev
        (by simpa using (hnorm_inv.const_mul (4 * M)))
    exact tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0
  -- Hence `G z → 0` at `∞`, so `G ≡ 0` by Liouville's theorem
  have hG_tend0 : Tendsto G (cocompact ℂ) (𝓝 0) := by
    have hsum_tend0 : Tendsto (fun z => f z - ∑ i : { i : Fin n // i ∈ A }, f_part i z)
        (cocompact ℂ) (𝓝 0) := by
      have h1 : Tendsto (fun z => ∑ i : { i : Fin n // i ∈ A }, f_part i z) (cocompact ℂ) (𝓝 0) := by
        simpa using tendsto_finsetSum (Finset.univ : Finset { i : Fin n // i ∈ A }) fun i _ => hf_part_tend0 i
      simpa using hf_tend0.sub h1
    refine hsum_tend0.congr' ?_
    obtain ⟨R, hR⟩ := (D.isBounded_unionSet A).subset_closedBall (0 : ℂ)
    filter_upwards [eventually_norm_ge_cocompact (max R 0 + 1)] with z hz
    have hz_compl : z ∈ (D.unionSet A)ᶜ := fun hmem => by
      have hle : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
      linarith [le_max_left R 0]
    exact (hG_on_sc z (compl_unionSet_subset_scaledDomain D A hμ1 hz_compl)).symm
  have hG_zero : G = Function.const ℂ 0 := hG_diff.eq_const_of_tendsto_cocompact hG_tend0
  -- Collect the 3 conclusions
  refine ⟨⟨hμ1, hμlam⟩, fun j => ?_, fun z hz => ?_⟩
  · refine ⟨(outer_cauchy_eq_laurent (div_pos (D.radius_pos j.1) hμ0) (hf_cont_sph j)).1, ?_⟩
    simp only [outerLaurentCoeff, pow_zero, mul_one]
    congr 1
    have hopen_sc := isOpen_scaledDomain D A lam
    have hopen_sub : ball (D.center j.1) (D.radius j.1) \ closedBall (D.center j.1) (D.radius j.1 / μ) ⊆
        scaledDomain D A lam :=
      (Set.sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall).trans (hann_sub j)
    exact (Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      (div_pos (D.radius_pos j.1) hμ0) (div_lt_self (D.radius_pos j.1) hμ1).le
      Set.countable_empty (hf_diff.continuousOn.mono (hann_sub j))
      (fun w hw => (hf_diff w (hopen_sub hw.1)).differentiableAt (hopen_sc.mem_nhds (hopen_sub hw.1)))).symm
  · have hGz : G z = 0 := congrFun hG_zero z
    rw [hG_on_sc z hz] at hGz
    have hf_eq : f z = ∑ j : { i : Fin n // i ∈ A }, f_part j z := sub_eq_zero.mp hGz
    rw [hf_eq]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
    have hgt : D.radius j.1 / μ < ‖z - D.center j.1‖ := by rw [← dist_eq_norm]; exact hz j.1 j.2
    exact (outer_cauchy_eq_laurent (div_pos (D.radius_pos j.1) hμ0) (hf_cont_sph j)).2 z hgt


/-- If a rapidly decaying Laurent series `laurentPart D A x` has constant real part on every
boundary circle `∂D_k`, then `laurentPart D A x ≡ 0` on `(D.unionSet A)ᶜ`. -/
private lemma laurentPart_eq_zero_of_bdry_const {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)}
    (hAne : A.Nonempty) {ρ : ℝ} (hρ : 1 < ρ) {x : DiskHilbert n A}
    (hx_scaled : Memℓp (fun p : DiskIdx n A => ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * x p) 2)
    (v : { j : Fin n // j ∈ A } → ℝ)
    (hv : ∀ k : { j : Fin n // j ∈ A }, ∀ θ : ℝ, (laurentPart D A x (radialPoint D k.1 θ 0)).re = v k) :
    ∀ z ∈ (D.unionSet A)ᶜ, laurentPart D A x z = 0 := by
  have hρ0 : 0 < ρ := by linarith
  let u : ℂ → ℝ := harmPot D A 0 x
  have hu_eq : ∀ z : ℂ, u z = (laurentPart D A x z).re := fun z => by simp [u, harmPot]
  have hdiff_sc := laurentPart_differentiableOn_scaledDomain D A hρ hx_scaled
  have hu_cont_sc : ContinuousOn u (scaledDomain D A ρ) :=
    (Complex.continuous_re.comp_continuousOn hdiff_sc.continuousOn).congr fun z _ => hu_eq z
  have hu_cont : ContinuousOn u (closure (D.unionSet A)ᶜ) :=
    hu_cont_sc.mono (closure_compl_unionSet_subset_scaledDomain D A hρ)
  have hv_eq_bdry : ∀ k : { j : Fin n // j ∈ A }, v k = bdryVal D A 0 x k := by
    intro k
    obtain ⟨δ, hδ, hcollar⟩ := exists_disk_collar D A k.1
    let r_seq : ℕ → ℝ := fun m => D.radius k.1 + δ / (2 * ((m : ℝ) + 1))
    have hr_gt : ∀ m : ℕ, D.radius k.1 < r_seq m := fun m => by
      dsimp only [r_seq]; linarith [div_pos hδ (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1))]
    have hr_le : ∀ m : ℕ, r_seq m ≤ D.radius k.1 + δ / 2 := fun m => by
      dsimp only [r_seq]
      have h1 : δ / (2 * ((m : ℝ) + 1)) ≤ δ / 2 := by
        refine div_le_div_of_nonneg_left hδ.le two_pos ?_
        linarith [Nat.cast_nonneg (α := ℝ) m]
      linarith
    have hr_tend : Tendsto r_seq atTop (𝓝 (D.radius k.1)) := by
      have h0 : Tendsto (fun m : ℕ => δ / (2 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
        have hinv : Tendsto (fun m : ℕ => ((m : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
        have hmul := hinv.const_mul (δ / 2)
        rw [mul_zero] at hmul
        exact hmul.congr fun m => by field_simp
      simpa [r_seq] using tendsto_const_nhds.add h0
    let K_ann : Set ℂ := closedBall (D.center k.1) (D.radius k.1 + δ / 2) \ ball (D.center k.1) (D.radius k.1)
    have hK_sub : K_ann ⊆ scaledDomain D A ρ := by
      intro z hz
      simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq]
      intro j hj
      by_cases hjk : j = k.1
      · rw [hjk]
        have hge : D.radius k.1 ≤ dist z (D.center k.1) := not_lt.mp (by simpa [mem_ball] using hz.2)
        have hlt := div_lt_self (D.radius_pos k.1) hρ
        linarith
      · have hsep := hcollar j hj hjk
        have hle : dist z (D.center k.1) ≤ D.radius k.1 + δ / 2 := mem_closedBall.mp hz.1
        have htri := dist_triangle (D.center k.1) z (D.center j)
        rw [dist_comm (D.center k.1) z] at htri
        have hlt := div_lt_self (D.radius_pos j) hρ
        linarith
    have hK_comp : IsCompact K_ann := (isCompact_closedBall _ _).diff isOpen_ball
    obtain ⟨B₀, hB₀⟩ := (hK_comp.image_of_continuousOn (hu_cont_sc.mono hK_sub).norm).isBounded.subset_closedBall (0 : ℝ)
    let B : ℝ := max B₀ 0
    have hB_le : ∀ z ∈ K_ann, ‖u z‖ ≤ B := fun z hz => by
      have hmem : ‖u z‖ ∈ closedBall (0 : ℝ) B₀ := hB₀ ⟨z, hz, rfl⟩
      rw [mem_closedBall, dist_zero_right, Real.norm_of_nonneg (norm_nonneg _)] at hmem
      exact hmem.trans (le_max_left _ _)
    have hmem_K : ∀ m : ℕ, ∀ θ : ℝ, D.center k.1 + (r_seq m : ℂ) * Complex.exp ((θ : ℂ) * I) ∈ K_ann := by
      intro m θ
      have hdist : dist (D.center k.1 + (r_seq m : ℂ) * Complex.exp ((θ : ℂ) * I)) (D.center k.1) = r_seq m := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (lt_trans (D.radius_pos k.1) (hr_gt m)).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      exact ⟨by rw [mem_closedBall, hdist]; exact hr_le m,
        by rw [mem_ball, hdist, not_lt]; exact (hr_gt m).le⟩
    have hdom : Tendsto (fun m : ℕ => ∫ θ in (0 : ℝ)..(2 * Real.pi),
        u (D.center k.1 + (r_seq m : ℂ) * Complex.exp ((θ : ℂ) * I)))
        atTop (𝓝 (∫ _ in (0 : ℝ)..(2 * Real.pi), v k)) := by
      refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
        (fun _ => B) ?_ ?_ (intervalIntegrable_const (μ := MeasureTheory.volume)) ?_
      · refine Eventually.of_forall fun m => ?_
        have hc : Continuous (fun θ : ℝ => u (D.center k.1 + (r_seq m : ℂ) * Complex.exp ((θ : ℂ) * I))) :=
          (hu_cont_sc.mono hK_sub).comp_continuous (by fun_prop) (hmem_K m)
        exact hc.aestronglyMeasurable
      · refine Eventually.of_forall fun m => Eventually.of_forall fun θ _ => hB_le _ (hmem_K m θ)
      · refine Eventually.of_forall fun θ _ => ?_
        have hz_tend : Tendsto (fun m : ℕ => D.center k.1 + (r_seq m : ℂ) * Complex.exp ((θ : ℂ) * I))
            atTop (𝓝 (radialPoint D k.1 θ 0)) := by
          have h1 : Tendsto (fun m : ℕ => (r_seq m : ℂ)) atTop (𝓝 (D.radius k.1 : ℂ)) :=
            Complex.continuous_ofReal.continuousAt.tendsto.comp hr_tend
          simpa [radialPoint] using tendsto_const_nhds.add (h1.mul tendsto_const_nhds)
        have hcont_at : ContinuousAt u (radialPoint D k.1 θ 0) :=
          hu_cont_sc.continuousAt ((isOpen_scaledDomain D A ρ).mem_nhds
            (radialPoint_mem_scaledDomain D A hρ k.2 θ))
        have hlim := hcont_at.tendsto.comp hz_tend
        rwa [hu_eq, hv k θ] at hlim
    have havg_const : ∀ m : ℕ, (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), u (D.center k.1 + (r_seq m : ℂ) * Complex.exp ((θ : ℂ) * I)) =
        bdryVal D A 0 x k := fun m => by
      have h := harmPot_circleAverage_eq D A 0 x k (r := r_seq m) (hr_gt m)
        (fun j hjk => by have := hcollar j.1 j.2 hjk; linarith [hr_le m])
      simpa using h
    have htend1 : Tendsto (fun m : ℕ => (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), u (D.center k.1 + (r_seq m : ℂ) * Complex.exp ((θ : ℂ) * I)))
        atTop (𝓝 (bdryVal D A 0 x k)) := by
      simp_rw [havg_const]; exact tendsto_const_nhds
    have htend2 : Tendsto (fun m : ℕ => (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), u (D.center k.1 + (r_seq m : ℂ) * Complex.exp ((θ : ℂ) * I)))
        atTop (𝓝 (v k)) := by
      have h := hdom.const_mul (2 * Real.pi)⁻¹
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, ← mul_assoc,
        inv_mul_cancel₀ (mul_pos two_pos Real.pi_pos).ne', one_mul] at h
      exact h
    exact tendsto_nhds_unique htend2 htend1
  have hu_bdry : ∀ k : { j : Fin n // j ∈ A }, ∀ θ : ℝ,
      u (radialPoint D k.1 θ 0) = bdryVal D A 0 x k := fun k θ => by
    rw [hu_eq, hv k θ, hv_eq_bdry k]
  have hu_harm : IsLocalReHolomorphic u (D.unionSet A)ᶜ := by
    intro z₀ hz₀
    obtain ⟨δ, hδ, _, F, hF, hEq, _⟩ := harmPot_local_re_holomorphic D A 0 hρ hx_scaled
      (compl_unionSet_subset_scaledDomain D A hρ hz₀)
    obtain ⟨δ', hδ', hball_Ω⟩ := Metric.isOpen_iff.mp
      (D.isCompact_unionSet A).isClosed.isOpen_compl z₀ hz₀
    refine ⟨min δ δ', lt_min hδ hδ', (Metric.ball_subset_ball (min_le_right _ _)).trans hball_Ω,
      F, hF.mono (Metric.ball_subset_ball (min_le_left _ _)),
      fun z hz => hEq z (Metric.ball_subset_ball (min_le_left _ _) hz)⟩
  have hu_inf : ∃ ε : ℝ, 0 < ε ∧ ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 ε) ∧
      ∀ w ∈ ball (0 : ℂ) ε, w ≠ 0 → w⁻¹ ∈ (D.unionSet A)ᶜ ∧ u w⁻¹ = (G w).re := by
    obtain ⟨ε, hε, G, hG, _, hEq⟩ := harmPot_infty_local_re_holomorphic D A (a := 0) (by simp) x
    exact ⟨ε, hε, G, hG, hEq⟩
  have hu_tend0 : Tendsto u (cocompact ℂ) (𝓝 0) := by
    simpa using harmPot_tendsto_cocompact D A (a := 0) (by simp) x
  have : Nonempty { j : Fin n // j ∈ A } := ⟨⟨hAne.choose, hAne.choose_spec⟩⟩
  obtain ⟨k_max, _, hk_max⟩ := Finset.exists_max_image Finset.univ (bdryVal D A 0 x) Finset.univ_nonempty
  obtain ⟨k_min, _, hk_min⟩ := Finset.exists_min_image Finset.univ (bdryVal D A 0 x) Finset.univ_nonempty
  set M := bdryVal D A 0 x k_max
  set m := bdryVal D A 0 x k_min
  have hM_nonpos : M ≤ 0 := by
    by_contra hM_pos
    push Not at hM_pos
    obtain ⟨hΩ_le, hΩ_att⟩ := exterior_max_principle D hAne hu_cont hu_harm hu_inf
      (fun j θ => by rw [hu_bdry j θ]; exact hk_max j (Finset.mem_univ j))
    have hΩ_lt : ∀ z ∈ (D.unionSet A)ᶜ, u z < M := by
      intro z hz
      refine lt_of_le_of_ne (hΩ_le z hz) fun hEq => ?_
      have hconst := hΩ_att z hz hEq
      have htendM : Tendsto u (cocompact ℂ) (𝓝 M) := by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨R, hR⟩ := (D.isBounded_unionSet A).subset_closedBall (0 : ℂ)
        filter_upwards [eventually_norm_ge_cocompact (max R 0 + 1)] with w hw
        have hwΩ : w ∈ (D.unionSet A)ᶜ := fun hmem => by
          have hle : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
          linarith [le_max_left R 0]
        exact (hconst w (subset_closure hwΩ)).symm
      linarith [tendsto_nhds_unique htendM hu_tend0]
    obtain ⟨δ, hδ, hcollar⟩ := exists_disk_collar D A k_max.1
    let r := D.radius k_max.1 + δ / 2
    have havg := harmPot_circleAverage_eq D A 0 x k_max (r := r) (by dsimp only [r]; linarith)
      (fun j hjk => by have := hcollar j.1 j.2 hjk; dsimp only [r]; linarith)
    simp only [Pi.zero_apply, zero_mul, add_zero] at havg
    have hcont_c : ContinuousOn (fun θ : ℝ => u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)))
        (Set.Icc 0 (2 * Real.pi)) := by
      refine hu_cont.comp (by fun_prop) fun θ _ => subset_closure ?_
      have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ
      simpa [radialPoint, r] using h
    obtain ⟨θ₀, hθ₀, hθ₀_max⟩ := isCompact_Icc.exists_isMaxOn
      ⟨0, Set.left_mem_Icc.mpr (mul_pos two_pos Real.pi_pos).le⟩ hcont_c
    have hlt_M : u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) < M :=
      hΩ_lt _ (by
        have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ₀
        simpa [radialPoint, r] using h)
    have hint_le : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) ≤
        u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) := by
      have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      have hmono := intervalIntegral.integral_mono_on h2pi_pos.le
        (hcont_c.intervalIntegrable_of_Icc h2pi_pos.le)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (fun θ hθ => hθ₀_max hθ)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      calc
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
            u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I))
            ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))) :=
              mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr h2pi_pos.le)
        _ = u (D.center k_max.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) := by field_simp [h2pi_pos.ne']
    rw [havg] at hint_le
    linarith
  have hm_nonneg : 0 ≤ m := by
    by_contra hm_neg
    push Not at hm_neg
    obtain ⟨hΩ_ge, hΩ_att⟩ := exterior_min_principle D hAne hu_cont hu_harm hu_inf
      (fun j θ => by rw [hu_bdry j θ]; exact hk_min j (Finset.mem_univ j))
    have hΩ_gt : ∀ z ∈ (D.unionSet A)ᶜ, m < u z := by
      intro z hz
      refine lt_of_le_of_ne (hΩ_ge z hz) fun hEq => ?_
      have hconst := hΩ_att z hz hEq.symm
      have htendm : Tendsto u (cocompact ℂ) (𝓝 m) := by
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨R, hR⟩ := (D.isBounded_unionSet A).subset_closedBall (0 : ℂ)
        filter_upwards [eventually_norm_ge_cocompact (max R 0 + 1)] with w hw
        have hwΩ : w ∈ (D.unionSet A)ᶜ := fun hmem => by
          have hle : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
          linarith [le_max_left R 0]
        exact (hconst w (subset_closure hwΩ)).symm
      linarith [tendsto_nhds_unique htendm hu_tend0]
    obtain ⟨δ, hδ, hcollar⟩ := exists_disk_collar D A k_min.1
    let r := D.radius k_min.1 + δ / 2
    have havg := harmPot_circleAverage_eq D A 0 x k_min (r := r) (by dsimp only [r]; linarith)
      (fun j hjk => by have := hcollar j.1 j.2 hjk; dsimp only [r]; linarith)
    simp only [Pi.zero_apply, zero_mul, add_zero] at havg
    have hcont_c : ContinuousOn (fun θ : ℝ => u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)))
        (Set.Icc 0 (2 * Real.pi)) := by
      refine hu_cont.comp (by fun_prop) fun θ _ => subset_closure ?_
      have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ
      simpa [radialPoint, r] using h
    obtain ⟨θ₀, hθ₀, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, Set.left_mem_Icc.mpr (mul_pos two_pos Real.pi_pos).le⟩ hcont_c
    have hgt_m : m < u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) :=
      hΩ_gt _ (by
        have h := radialPoint_mem_compl_unionSet_of_collar D A (s := δ / 2) (half_pos hδ) (by linarith) hcollar θ₀
        simpa [radialPoint, r] using h)
    have hint_ge : u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) ≤
        (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
          u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
      have h2pi_pos : 0 < 2 * Real.pi := mul_pos two_pos Real.pi_pos
      have hmono := intervalIntegral.integral_mono_on h2pi_pos.le
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (hcont_c.intervalIntegrable_of_Icc h2pi_pos.le)
        (fun θ hθ => hθ₀_min hθ)
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      calc
        u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))
            = (2 * Real.pi)⁻¹ * (2 * Real.pi * u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))) := by
              field_simp [h2pi_pos.ne']
        _ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
              u (D.center k_min.1 + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) :=
              mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr h2pi_pos.le)
    rw [havg] at hint_ge
    linarith
  have hu_zero : ∀ z ∈ (D.unionSet A)ᶜ, (laurentPart D A x z).re = 0 := by
    intro z hz
    have hle := (exterior_max_principle D hAne hu_cont hu_harm hu_inf
      (fun j θ => by rw [hu_bdry j θ]; exact (hk_max j (Finset.mem_univ j)).trans hM_nonpos)).1 z hz
    have hge := (exterior_min_principle D hAne hu_cont hu_harm hu_inf
      (fun j θ => by rw [hu_bdry j θ]; exact hm_nonneg.trans (hk_min j (Finset.mem_univ j)))).1 z hz
    rw [← hu_eq]; linarith
  obtain ⟨z₀, hz₀⟩ := (isConnected_compl_unionSet D A).nonempty
  have hconst := eq_const_of_differentiableOn_re_eq_zero
    (D.isCompact_unionSet A).isClosed.isOpen_compl
    (isConnected_compl_unionSet D A).isPreconnected
    (hdiff_sc.mono (compl_unionSet_subset_scaledDomain D A hρ)) hu_zero hz₀
  have hc0 : laurentPart D A x z₀ = 0 := by
    have ht1 : Tendsto (laurentPart D A x) (cocompact ℂ) (𝓝 (laurentPart D A x z₀)) := by
      refine tendsto_const_nhds.congr' ?_
      obtain ⟨R, hR⟩ := (D.isBounded_unionSet A).subset_closedBall (0 : ℂ)
      filter_upwards [eventually_norm_ge_cocompact (max R 0 + 1)] with w hw
      have hwΩ : w ∈ (D.unionSet A)ᶜ := fun hmem => by
        have hle : ‖w‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
        linarith [le_max_left R 0]
      exact (hconst w hwΩ).symm
    exact tendsto_nhds_unique ht1 (laurentPart_tendsto_zero_cocompact D A x)
  intro z hz
  rw [hconst z hz, hc0]


/-- Vanishing theorem: a holomorphic 1-form `f` on `scaledDomain D A lam` (`lam > 1`) with
`O(1/z²)` decay at `∞`, real boundary tangential values `(f(ζ) τ).im = 0` on every `∂D_j` (`j ∈ A`),
and vanishing active periods `∮_{∂D_{activeIdx j}} f = 0` must vanish identically on `(D.unionSet A)ᶜ`. -/
private lemma zero_of_periods_and_reality {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam : ℝ} (hlam : 1 < lam) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (scaledDomain D A lam))
    (hf_decay : ∃ C B : ℝ, 0 ≤ C ∧ 0 < B ∧ ∀ z : ℂ, B ≤ ‖z‖ → ‖f z‖ ≤ C / ‖z‖ ^ 2)
    (hf_real : ∀ j ∈ A, ∀ θ : ℝ,
      (f (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im = 0)
    (hf_per : ∀ j : Fin (A.card - 1),
      (∮ z in C(D.center (activeIdx A hcard j), D.radius (activeIdx A hcard j)), f z) = 0) :
    ∀ z ∈ (D.unionSet A)ᶜ, f z = 0 := by
  obtain ⟨C, B, hC0, hB0, hdecay⟩ := hf_decay
  have hzf_tend0 : Tendsto (fun z : ℂ => z * f z) (cocompact ℂ) (𝓝 0) := by
    have hnorm_ev : ∀ᶠ z in cocompact ℂ, ‖z * f z‖ ≤ C * ‖z‖⁻¹ := by
      filter_upwards [eventually_norm_ge_cocompact B] with z hz
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hB0 hz
      rw [norm_mul]
      calc
        ‖z‖ * ‖f z‖ ≤ ‖z‖ * (C / ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left (hdecay z hz) hz_pos.le
        _ = C * ‖z‖⁻¹ := by field_simp [hz_pos.ne']
    have hnorm_inv : Tendsto (fun z : ℂ => ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) := by
      simpa [norm_inv] using tendsto_inv_cocompact.norm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      hnorm_ev (by simpa using hnorm_inv.const_mul C))
  have hf_tend0 : Tendsto f (cocompact ℂ) (𝓝 0) := by
    have hnorm_ev : ∀ᶠ z in cocompact ℂ, ‖f z‖ ≤ (C / B) * ‖z‖⁻¹ := by
      filter_upwards [eventually_norm_ge_cocompact B] with z hz
      have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hB0 hz
      calc
        ‖f z‖ ≤ C / ‖z‖ ^ 2 := hdecay z hz
        _ ≤ C / (B * ‖z‖) := div_le_div_of_nonneg_left hC0 (mul_pos hB0 hz_pos) (by nlinarith)
        _ = (C / B) * ‖z‖⁻¹ := by field_simp [hB0.ne', hz_pos.ne']
    have hnorm_inv : Tendsto (fun z : ℂ => ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) := by
      simpa [norm_inv] using tendsto_inv_cocompact.norm
    exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      hnorm_ev (by simpa using hnorm_inv.const_mul (C / B)))
  have hdecomp := laurent_decomp_of_differentiableOn_scaledDomain D A hlam hf_diff hf_tend0
  set μ : ℝ := (1 + lam) / 2
  obtain ⟨⟨hμ1, hμlam⟩, hcoeffs, hf_laurent⟩ := hdecomp
  have hμ0 : 0 < μ := by linarith
  let c : { i : Fin n // i ∈ A } → ℕ → ℂ := fun j m =>
    outerLaurentCoeff (D.center j.1) (D.radius j.1 / μ) f m
  have hc0_active : ∀ r : Fin (A.card - 1), c (activeSub A hcard r) 0 = 0 := fun r => by
    dsimp only [c]; rw [(hcoeffs (activeSub A hcard r)).2, activeSub_val, hf_per r, mul_zero]
  have hc0_sum : (∑ j : { i : Fin n // i ∈ A }, c j 0) = 0 := by
    have hterm_tend : ∀ j : { i : Fin n // i ∈ A },
        Tendsto (fun z : ℂ => z * ∑' m : ℕ, c j m / (z - D.center j.1) ^ (m + 1))
          (cocompact ℂ) (𝓝 (c j 0)) := by
      intro j
      obtain ⟨M, hM0, hM⟩ := (hcoeffs j).1
      have h1 : Tendsto (fun z : ℂ => z * (c j 0 / (z - D.center j.1))) (cocompact ℂ) (𝓝 (c j 0)) := by
        have hratio : Tendsto (fun z : ℂ => (1 - D.center j.1 * z⁻¹)⁻¹) (cocompact ℂ) (𝓝 1) := by
          have hz_inv0 : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := tendsto_inv_cocompact
          have hsub : Tendsto (fun z : ℂ => (1 : ℂ) - D.center j.1 * z⁻¹) (cocompact ℂ) (𝓝 1) := by
            simpa using tendsto_const_nhds.sub (hz_inv0.const_mul (D.center j.1))
          simpa using hsub.inv₀ one_ne_zero
        have hmul := hratio.mul_const (c j 0)
        rw [one_mul] at hmul
        refine hmul.congr' ?_
        filter_upwards [eventually_norm_ge_cocompact (‖D.center j.1‖ + 1)] with z hz
        have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp (by linarith [norm_nonneg (D.center j.1)])
        have hzc_ne : z - D.center j.1 ≠ 0 := by
          intro h0
          have : ‖z‖ = ‖D.center j.1‖ := congrArg norm (sub_eq_zero.mp h0)
          linarith
        have h1_ne : (1 : ℂ) - D.center j.1 * z⁻¹ ≠ 0 := by
          intro h0
          have : z - D.center j.1 = 0 := by
            calc z - D.center j.1 = z * (1 - D.center j.1 * z⁻¹) := by field_simp [hz_ne]
              _ = 0 := by rw [h0, mul_zero]
          exact hzc_ne this
        field_simp [hz_ne, hzc_ne, h1_ne]
      have h2 : Tendsto (fun z : ℂ => z * ∑' l : ℕ, c j (l + 1) / (z - D.center j.1) ^ (l + 2))
          (cocompact ℂ) (𝓝 0) := by
        have hbound_ev : ∀ᶠ z in cocompact ℂ,
            ‖z * ∑' l : ℕ, c j (l + 1) / (z - D.center j.1) ^ (l + 2)‖ ≤
              (8 * M * (D.radius j.1 / μ)) * ‖z‖⁻¹ := by
          filter_upwards [eventually_norm_ge_cocompact (2 * ‖D.center j.1‖ + 4 * (D.radius j.1 / μ) + 1)] with z hz
          have hr' := div_pos (D.radius_pos j.1) hμ0
          have hz_pos : 0 < ‖z‖ := by linarith [norm_nonneg (D.center j.1)]
          have hdist_ge : ‖z‖ / 2 ≤ ‖z - D.center j.1‖ := by
            have := norm_sub_norm_le z (D.center j.1); linarith
          have hdist_gt : 2 * (D.radius j.1 / μ) ≤ ‖z - D.center j.1‖ := by
            have := norm_sub_norm_le z (D.center j.1); linarith [norm_nonneg (D.center j.1)]
          have hdn_pos : 0 < ‖z - D.center j.1‖ := by linarith
          have hrat : (D.radius j.1 / μ) / ‖z - D.center j.1‖ ≤ 1 / 2 := by
            rw [div_le_div_iff₀ hdn_pos (by norm_num : (0 : ℝ) < 2)]; linarith
          have hterm : ∀ l : ℕ, ‖c j (l + 1) / (z - D.center j.1) ^ (l + 2)‖ ≤
              (M * (D.radius j.1 / μ) / ‖z - D.center j.1‖ ^ 2) * (1 / 2 : ℝ) ^ l := by
            intro l
            rw [norm_div, norm_pow, show l + 2 = 2 + l by omega, pow_add]
            calc
              ‖c j (l + 1)‖ / (‖z - D.center j.1‖ ^ 2 * ‖z - D.center j.1‖ ^ l)
                  ≤ (M * (D.radius j.1 / μ) ^ (l + 1)) / (‖z - D.center j.1‖ ^ 2 * ‖z - D.center j.1‖ ^ l) :=
                    div_le_div_of_nonneg_right (hM (l + 1)) (by positivity)
              _ = (M * (D.radius j.1 / μ) / ‖z - D.center j.1‖ ^ 2) *
                    ((D.radius j.1 / μ) / ‖z - D.center j.1‖) ^ l := by
                    rw [pow_succ', div_pow]; ring
              _ ≤ (M * (D.radius j.1 / μ) / ‖z - D.center j.1‖ ^ 2) * (1 / 2 : ℝ) ^ l :=
                    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat l) (by positivity)
          have hdom : Summable (fun l : ℕ => (M * (D.radius j.1 / μ) / ‖z - D.center j.1‖ ^ 2) * (1 / 2 : ℝ) ^ l) :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
          have hsn : Summable (fun l : ℕ => ‖c j (l + 1) / (z - D.center j.1) ^ (l + 2)‖) :=
            Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm hdom
          rw [norm_mul]
          calc
            ‖z‖ * ‖∑' l : ℕ, c j (l + 1) / (z - D.center j.1) ^ (l + 2)‖
                ≤ ‖z‖ * ∑' l : ℕ, ‖c j (l + 1) / (z - D.center j.1) ^ (l + 2)‖ :=
                  mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsn) hz_pos.le
            _ ≤ ‖z‖ * ∑' l : ℕ, (M * (D.radius j.1 / μ) / ‖z - D.center j.1‖ ^ 2) * (1 / 2 : ℝ) ^ l :=
                  mul_le_mul_of_nonneg_left (hsn.tsum_le_tsum hterm hdom) hz_pos.le
            _ = ‖z‖ * ((M * (D.radius j.1 / μ) / ‖z - D.center j.1‖ ^ 2) * 2) := by
                  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
            _ ≤ ‖z‖ * ((M * (D.radius j.1 / μ) / (‖z‖ ^ 2 / 4)) * 2) := by
                  have hsq : ‖z‖ ^ 2 / 4 ≤ ‖z - D.center j.1‖ ^ 2 := by nlinarith
                  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
                    (div_le_div_of_nonneg_left (by positivity) (by positivity) hsq) (by norm_num)) hz_pos.le
            _ = (8 * M * (D.radius j.1 / μ)) * ‖z‖⁻¹ := by field_simp [hz_pos.ne']; ring
        have hnorm_inv : Tendsto (fun z : ℂ => ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) := by
          simpa [norm_inv] using tendsto_inv_cocompact.norm
        exact tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero'
          (Eventually.of_forall fun _ => norm_nonneg _) hbound_ev
          (by simpa using hnorm_inv.const_mul (8 * M * (D.radius j.1 / μ))))
      have hadd := h1.add h2
      rw [add_zero] at hadd
      refine hadd.congr' ?_
      filter_upwards [eventually_norm_ge_cocompact (‖D.center j.1‖ + 2 * (D.radius j.1 / μ) + 1)] with z hz
      have hr' := div_pos (D.radius_pos j.1) hμ0
      have hdist_gt : 2 * (D.radius j.1 / μ) ≤ ‖z - D.center j.1‖ := by
        have := norm_sub_norm_le z (D.center j.1); linarith
      have hdn_pos : 0 < ‖z - D.center j.1‖ := by linarith
      have hrat : (D.radius j.1 / μ) / ‖z - D.center j.1‖ ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hdn_pos (by norm_num : (0 : ℝ) < 2)]; linarith
      have hsum_all : Summable (fun m : ℕ => c j m / (z - D.center j.1) ^ (m + 1)) := by
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun m => ?_) ((summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num)).mul_left (M / ‖z - D.center j.1‖)))
        rw [norm_div, norm_pow, pow_succ]
        calc
          ‖c j m‖ / (‖z - D.center j.1‖ ^ m * ‖z - D.center j.1‖)
              ≤ (M * (D.radius j.1 / μ) ^ m) / (‖z - D.center j.1‖ ^ m * ‖z - D.center j.1‖) :=
                div_le_div_of_nonneg_right (hM m) (by positivity)
          _ = (M / ‖z - D.center j.1‖) * ((D.radius j.1 / μ) / ‖z - D.center j.1‖) ^ m := by
                rw [div_pow]; ring
          _ ≤ (M / ‖z - D.center j.1‖) * (1 / 2 : ℝ) ^ m :=
                mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hrat m) (by positivity)
      rw [hsum_all.tsum_eq_zero_add, mul_add, pow_one]
    have hsum_tend : Tendsto (fun z : ℂ => z * f z) (cocompact ℂ) (𝓝 (∑ j : { i : Fin n // i ∈ A }, c j 0)) := by
      have h := tendsto_finsetSum (Finset.univ : Finset { i : Fin n // i ∈ A }) fun j _ => hterm_tend j
      refine h.congr' ?_
      obtain ⟨R, hR⟩ := (D.isBounded_unionSet A).subset_closedBall (0 : ℂ)
      filter_upwards [eventually_norm_ge_cocompact (max R 0 + 1)] with z hz
      have hz_compl : z ∈ (D.unionSet A)ᶜ := fun hmem => by
        have hle : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hmem
        linarith [le_max_left R 0]
      rw [hf_laurent z (compl_unionSet_subset_scaledDomain D A hμ1 hz_compl), Finset.mul_sum]
    exact tendsto_nhds_unique hsum_tend hzf_tend0
  have hc0_all : ∀ j : { i : Fin n // i ∈ A }, c j 0 = 0 := by
    rw [sum_subtype_eq_sum_active_add_ref A hcard] at hc0_sum
    simp_rw [hc0_active, Finset.sum_const_zero, zero_add] at hc0_sum
    intro j
    rcases subtype_eq_activeSub_or_refSub A hcard j with ⟨r, rfl⟩ | rfl
    · exact hc0_active r
    · exact hc0_sum
  let ρ' : ℝ := (1 + μ) / 2
  have hρ'1 : 1 < ρ' := by dsimp only [ρ']; linarith
  have hρ'μ : ρ' < μ := by dsimp only [ρ']; linarith
  have hρ'0 : 0 < ρ' := by linarith
  let x_fn : DiskIdx n A → ℂ := fun p =>
    -(((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) / ((p.2 + 1 : ℕ) : ℂ)) *
      c p.1 (p.2 + 1) / (D.radius p.1.1 : ℂ) ^ (p.2 + 1)
  have hx_scaled_mem : Memℓp (fun p : DiskIdx n A => ((ρ' ^ (p.2 + 1) : ℝ) : ℂ) * x_fn p) 2 := by
    rw [lp2_mem_iff_summable]
    have hM_exists : ∀ j : { i : Fin n // i ∈ A }, ∃ M : ℝ, 0 ≤ M ∧ ∀ m : ℕ, ‖c j m‖ ≤ M * (D.radius j.1 / μ) ^ m :=
      fun j => (hcoeffs j).1
    choose M_of hM0 hM using hM_exists
    have hq_lt1 : (ρ' / μ) ^ 2 < 1 := by
      have h1 : 0 < ρ' / μ := div_pos hρ'0 hμ0
      have h2 : ρ' / μ < 1 := (div_lt_one hμ0).mpr hρ'μ
      nlinarith
    have hdom_sum : Summable (fun p : DiskIdx n A => (M_of p.1) ^ 2 * ((ρ' / μ) ^ 2) ^ (p.2 + 1)) :=
      summable_diskIdx_of_fiber
        (fun p => mul_nonneg (sq_nonneg _) (pow_nonneg (sq_nonneg _) _))
        (fun j => ((summable_geometric_of_lt_one (sq_nonneg _) hq_lt1).mul_right ((ρ' / μ) ^ 2)
          |>.congr fun l => by dsimp; exact (pow_succ ((ρ' / μ) ^ 2) l).symm).mul_left ((M_of j) ^ 2))
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) hdom_sum
    have hrp := D.radius_pos p.1.1
    have hsq_le : Real.sqrt (p.2 + 1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ) ≤ 1 := by
      have hpos : (0 : ℝ) < p.2 + 1 := by positivity
      have hge1 : (1 : ℝ) ≤ p.2 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) p.2]
      have h1 : Real.sqrt (p.2 + 1 : ℝ) ≤ p.2 + 1 := by
        calc Real.sqrt (p.2 + 1 : ℝ) ≤ Real.sqrt ((p.2 + 1 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
          _ = p.2 + 1 := Real.sqrt_sq hpos.le
      rw [div_le_one (by exact_mod_cast hpos)]
      simpa only [Nat.cast_add, Nat.cast_one] using h1
    have hnorm_le : ‖((ρ' ^ (p.2 + 1) : ℝ) : ℂ) * x_fn p‖ ≤ M_of p.1 * (ρ' / μ) ^ (p.2 + 1) := by
      simp only [x_fn, norm_mul, norm_div, norm_neg, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg hρ'0.le _), Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg hrp.le, Complex.norm_natCast]
      have hpow_eq : ρ' ^ (p.2 + 1) * (D.radius p.1.1 / μ) ^ (p.2 + 1) / D.radius p.1.1 ^ (p.2 + 1) =
          (ρ' / μ) ^ (p.2 + 1) := by
        rw [← mul_pow, ← div_pow]
        congr 1
        field_simp [hrp.ne', hμ0.ne']
      calc
        ρ' ^ (p.2 + 1) * (Real.sqrt (p.2 + 1 : ℝ) / ((p.2 + 1 : ℕ) : ℝ) * ‖c p.1 (p.2 + 1)‖ / D.radius p.1.1 ^ (p.2 + 1))
            ≤ ρ' ^ (p.2 + 1) * (1 * (M_of p.1 * (D.radius p.1.1 / μ) ^ (p.2 + 1)) / D.radius p.1.1 ^ (p.2 + 1)) := by
              refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
                (mul_le_mul hsq_le (hM p.1 (p.2 + 1)) (norm_nonneg _) zero_le_one) (by positivity)) (by positivity)
        _ = M_of p.1 * (ρ' ^ (p.2 + 1) * (D.radius p.1.1 / μ) ^ (p.2 + 1) / D.radius p.1.1 ^ (p.2 + 1)) := by ring
        _ = M_of p.1 * (ρ' / μ) ^ (p.2 + 1) := by rw [hpow_eq]
    calc
      ‖((ρ' ^ (p.2 + 1) : ℝ) : ℂ) * x_fn p‖ ^ 2
          ≤ (M_of p.1 * (ρ' / μ) ^ (p.2 + 1)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
      _ = M_of p.1 ^ 2 * ((ρ' / μ) ^ 2) ^ (p.2 + 1) := by
            rw [mul_pow, ← pow_mul, mul_comm (p.2 + 1) 2, pow_mul]
  have hx_mem : Memℓp x_fn 2 := by
    rw [lp2_mem_iff_summable]
    have hsc := lp2_mem_iff_summable.mp hx_scaled_mem
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) hsc
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hρ'0.le _), mul_pow]
    have hge1 : (1 : ℝ) ≤ (ρ' ^ (p.2 + 1)) ^ 2 := by
      have h1 : (1 : ℝ) ≤ ρ' ^ (p.2 + 1) := one_le_pow₀ hρ'1.le
      nlinarith
    nlinarith [sq_nonneg ‖x_fn p‖]
  let x : DiskHilbert n A := ⟨x_fn, hx_mem⟩
  have hx_scaled_x : Memℓp (fun p : DiskIdx n A => ((ρ' ^ (p.2 + 1) : ℝ) : ℂ) * x p) 2 := hx_scaled_mem
  have hderiv_eq : ∀ z ∈ scaledDomain D A ρ', HasDerivAt (laurentPart D A x) (f z) z := by
    intro z hz
    have hhd := (laurentPart_hasDerivAt_scaledDomain D A hρ'1 hx_scaled_x hz).1
    have hsum_p := (laurentPart_hasDerivAt_scaledDomain D A hρ'1 hx_scaled_x hz).2
    have hsc_μ : z ∈ scaledDomain D A μ := by
      simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz ⊢
      intro i hi
      exact lt_trans (div_lt_div_of_pos_left (D.radius_pos i) hρ'0 hρ'μ) (hz i hi)
    convert hhd using 1
    rw [hf_laurent z hsc_μ, ← tsum_neg, hsum_p.neg.tsum_prod, tsum_fintype]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hterm_eq : ∀ l : ℕ,
        -((((l + 1 : ℝ) : ℂ) * (x (j, l) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius j.1 : ℂ) ^ (l + 1)) / (z - D.center j.1) ^ (l + 2))) =
        c j (l + 1) / (z - D.center j.1) ^ (l + 2) := by
      intro l
      have hsq_ne : ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
        exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < l + 1)).ne'
      have hnat_ne : ((l + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero l)
      have hr_ne : ((D.radius j.1 : ℂ) ^ (l + 1)) ≠ 0 :=
        pow_ne_zero _ (by exact_mod_cast (D.radius_pos j.1).ne')
      have hcast : ((l + 1 : ℝ) : ℂ) = ((l + 1 : ℕ) : ℂ) := by push_cast; ring
      change -((((l + 1 : ℝ) : ℂ) * (x_fn (j, l) / ((Real.sqrt (l + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius j.1 : ℂ) ^ (l + 1)) / (z - D.center j.1) ^ (l + 2))) = _
      simp only [x_fn, hcast]
      field_simp [hsq_ne, hnat_ne, hr_ne]
    simp_rw [hterm_eq]
    have hsum_j : Summable (fun l : ℕ => c j (l + 1) / (z - D.center j.1) ^ (l + 2)) := by
      have hinj : Function.Injective (fun l : ℕ => ((j, l) : DiskIdx n A)) :=
        fun a b h => by simpa using h
      have hf1 := hsum_p.neg.comp_injective hinj
      exact hf1.congr hterm_eq
    have hsum_all : Summable (fun m : ℕ => c j m / (z - D.center j.1) ^ (m + 1)) :=
      (summable_nat_add_iff 1).mp hsum_j
    rw [hsum_all.tsum_eq_zero_add, hc0_all j, zero_div, zero_add]
  let y : DiskHilbert n A := (-Complex.I) • x
  have hy_scaled : Memℓp (fun p : DiskIdx n A => ((ρ' ^ (p.2 + 1) : ℝ) : ℂ) * y p) 2 := by
    have h1 := hx_scaled_mem.const_smul (-Complex.I)
    convert h1 using 1
    funext p
    simp only [y, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
    ring
  have hy_laurent : ∀ z : ℂ, laurentPart D A y z = (-Complex.I) * laurentPart D A x z := fun z => by
    simp only [laurentPart, y, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, ← tsum_mul_left]
    refine tsum_congr fun p => by ring
  have hy_bdry_const : ∀ k : { j : Fin n // j ∈ A }, ∀ θ : ℝ,
      (laurentPart D A y (radialPoint D k.1 θ 0)).re =
        (laurentPart D A y (radialPoint D k.1 0 0)).re := by
    intro k
    have hderiv0 : ∀ θ : ℝ, HasDerivAt
        (fun t : ℝ => (laurentPart D A y (radialPoint D k.1 t 0)).re) 0 θ := by
      intro θ
      have hz_sc := radialPoint_mem_scaledDomain D A hρ'1 k.2 θ
      have hγ : HasDerivAt (fun t : ℝ => radialPoint D k.1 t 0)
          ((D.radius k.1 : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
          simpa using Complex.ofRealCLM.hasDerivAt.mul_const Complex.I
        have h2 : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
            (Complex.exp ((θ : ℂ) * Complex.I) * Complex.I) θ := h1.cexp
        have h3 := (h2.const_mul (D.radius k.1 : ℂ)).const_add (D.center k.1)
        convert h3 using 1
        · funext t; simp [radialPoint]
        · ring
      have hcomp := (hderiv_eq _ hz_sc).scomp θ hγ
      have hcomp_y : HasDerivAt (fun t : ℝ => laurentPart D A y (radialPoint D k.1 t 0))
          ((-Complex.I) * (((D.radius k.1 : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) *
            f (radialPoint D k.1 θ 0))) θ := by
        simpa [hy_laurent, smul_eq_mul] using hcomp.const_mul (-Complex.I)
      have hre : HasDerivAt (fun t : ℝ => (laurentPart D A y (radialPoint D k.1 t 0)).re)
          (Complex.reCLM
            ((-Complex.I) * (((D.radius k.1 : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) *
              f (radialPoint D k.1 θ 0)))) θ :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ hcomp_y
      have hval : Complex.reCLM
          ((-Complex.I) * (((D.radius k.1 : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) *
            f (radialPoint D k.1 θ 0))) = 0 := by
        have heq : (-Complex.I) * (((D.radius k.1 : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) *
            f (radialPoint D k.1 θ 0)) =
            (-Complex.I) * ((D.radius k.1 : ℂ) *
              (f (radialPoint D k.1 θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))) := by ring
        rw [heq, Complex.reCLM_apply]
        set w : ℂ := f (radialPoint D k.1 θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
        simp only [Complex.mul_re, Complex.neg_re, Complex.I_re, Complex.I_im,
          zero_mul, neg_mul, one_mul, zero_sub, neg_neg, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, add_zero]
        rw [hf_real k.1 k.2 θ, mul_zero]
      rwa [hval] at hre
    intro θ
    exact is_const_of_deriv_eq_zero (fun t => (hderiv0 t).differentiableAt)
      (fun t => (hderiv0 t).deriv) θ 0
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hy_zero := laurentPart_eq_zero_of_bdry_const D hAne hρ'1 hy_scaled
    (fun k => (laurentPart D A y (radialPoint D k.1 0 0)).re) hy_bdry_const
  have hx_zero : ∀ z ∈ (D.unionSet A)ᶜ, laurentPart D A x z = 0 := fun z hz => by
    have h := hy_zero z hz
    rw [hy_laurent z] at h
    exact (mul_eq_zero.mp h).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
  intro z hz
  have hhd := hderiv_eq z (compl_unionSet_subset_scaledDomain D A hρ'1 hz)
  have hopen := (D.isCompact_unionSet A).isClosed.isOpen_compl
  have hzero_deriv : HasDerivAt (laurentPart D A x) 0 z :=
    (hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hopen.mem_nhds hz) hx_zero)
  exact hhd.unique hzero_deriv

/-- **Uniqueness Theorem for Canonical 1-Forms `ν_k`**: any family `v : Fin g → ℂ → ℂ` of
holomorphic functions on `scaledDomain D A lam` (`lam > 1`) with `O(1/z²)` decay at `∞`,
real boundary tangential values `(v_k(ζ) τ).im = 0` on every `∂D_j` (`j ∈ A`), and exact
`a`-periods `∮_{∂D_{activeIdx j}} v_k dz = δ_{jk}` must equal `nuForm D A hcard k` identically
on `(D.unionSet A)ᶜ`. -/
theorem nuForm_eq_of_periods_and_reality {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam : ℝ} (hlam : 1 < lam)
    (v : Fin (A.card - 1) → ℂ → ℂ)
    (hv_diff : ∀ k, DifferentiableOn ℂ (v k) (scaledDomain D A lam))
    (hv_decay : ∀ k, ∃ C B : ℝ, 0 ≤ C ∧ 0 < B ∧ ∀ z : ℂ, B ≤ ‖z‖ → ‖v k z‖ ≤ C / ‖z‖ ^ 2)
    (hv_real : ∀ k, ∀ j ∈ A, ∀ θ : ℝ,
      (v k (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im = 0)
    (hv_per : ∀ k j : Fin (A.card - 1),
      (∮ z in C(D.center (activeIdx A hcard j), D.radius (activeIdx A hcard j)), v k z) =
        if j = k then 1 else 0) :
    ∀ k : Fin (A.card - 1), ∀ z ∈ (D.unionSet A)ᶜ, v k z = nuForm D A hcard k z := by
  obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
  let lam' : ℝ := min lam ρ
  have hlam'1 : 1 < lam' := lt_min hlam hρ1
  have hsub_lam : scaledDomain D A lam' ⊆ scaledDomain D A lam := by
    intro z hz
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz ⊢
    intro i hi
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_left (D.radius_pos i).le (by linarith) (min_le_left _ _)) (hz i hi)
  have hsub_ρ : scaledDomain D A lam' ⊆ scaledDomain D A ρ := by
    intro z hz
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz ⊢
    intro i hi
    exact lt_of_le_of_lt
      (div_le_div_of_nonneg_left (D.radius_pos i).le (by linarith) (min_le_right _ _)) (hz i hi)
  intro k z hz
  have hf_diff : DifferentiableOn ℂ (fun w => v k w - nuForm D A hcard k w) (scaledDomain D A lam') :=
    ((hv_diff k).mono hsub_lam).sub ((nuForm_differentiableOn_scaledDomain D A hcard hρ1 hρ_sep k).mono hsub_ρ)
  have hf_decay : ∃ C B : ℝ, 0 ≤ C ∧ 0 < B ∧ ∀ w : ℂ, B ≤ ‖w‖ →
      ‖v k w - nuForm D A hcard k w‖ ≤ C / ‖w‖ ^ 2 := by
    obtain ⟨C₁, B₁, hC₁, hB₁, hd₁⟩ := hv_decay k
    obtain ⟨C₂, B₂, hC₂, hB₂, hd₂⟩ := nuForm_decay_infty D A hcard k
    refine ⟨C₁ + C₂, max B₁ B₂, by linarith, lt_of_lt_of_le hB₁ (le_max_left _ _), fun w hw => ?_⟩
    rw [add_div]
    exact (norm_sub_le _ _).trans (add_le_add (hd₁ w ((le_max_left _ _).trans hw))
      (hd₂ w ((le_max_right _ _).trans hw)))
  have hf_real : ∀ j ∈ A, ∀ θ : ℝ,
      ((v k (radialPoint D j θ 0) - nuForm D A hcard k (radialPoint D j θ 0)) *
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im = 0 := by
    intro j hj θ
    rw [sub_mul, Complex.sub_im, hv_real k j hj θ, nuForm_boundary_real D A hcard k hj θ, sub_self]
  have hf_per : ∀ j : Fin (A.card - 1),
      (∮ w in C(D.center (activeIdx A hcard j), D.radius (activeIdx A hcard j)),
        (v k w - nuForm D A hcard k w)) = 0 := by
    intro j
    have hrad_sub : sphere (D.center (activeIdx A hcard j)) (D.radius (activeIdx A hcard j)) ⊆
        scaledDomain D A lam' := fun w hw => by
      have hnorm : ‖w - D.center (activeIdx A hcard j)‖ = D.radius (activeIdx A hcard j) := by
        rw [← dist_eq_norm]; exact mem_sphere.mp hw
      have hpolar := Complex.norm_mul_exp_arg_mul_I (w - D.center (activeIdx A hcard j))
      rw [hnorm] at hpolar
      have hw_eq : w = radialPoint D (activeIdx A hcard j)
          (Complex.arg (w - D.center (activeIdx A hcard j))) 0 := by
        rw [radialPoint, add_zero]; linear_combination hpolar.symm
      rw [hw_eq]
      exact radialPoint_mem_scaledDomain D A hlam'1 (activeIdx_mem A hcard j) _
    have hci1 : CircleIntegrable (v k) (D.center (activeIdx A hcard j)) (D.radius (activeIdx A hcard j)) :=
      (((hv_diff k).mono hsub_lam).continuousOn.mono hrad_sub).circleIntegrable (D.radius_pos _).le
    have hci2 : CircleIntegrable (nuForm D A hcard k)
        (D.center (activeIdx A hcard j)) (D.radius (activeIdx A hcard j)) :=
      (((nuForm_differentiableOn_scaledDomain D A hcard hρ1 hρ_sep k).mono hsub_ρ).continuousOn.mono
        hrad_sub).circleIntegrable (D.radius_pos _).le
    rw [circleIntegral.integral_sub hci1 hci2, hv_per k j, nuForm_period_active D A hcard k j, sub_self]
  have h0 := zero_of_periods_and_reality D A hcard hlam'1 hf_diff hf_decay hf_real hf_per z hz
  exact sub_eq_zero.mp h0


/-! ### Boundary Vector `wVec_hm`, Piecewise-Linear Paths, and `eVec_hm_along_path` -/

/-- Real tangential boundary values `wVec_hm D A hcard j θ k := Re(ν_k(z_j + r_j e^{iθ}) * i e^{iθ})`. -/
noncomputable def wVec_hm {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (j : Fin n) (θ : ℝ) : Fin (A.card - 1) → ℝ :=
  fun k => (nuForm D A hcard k (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).re

/-- Line integral of `f : ℂ → ℂ` along the straight segment from `a` to `b`. -/
noncomputable def segIntegral (f : ℂ → ℂ) (a b : ℂ) : ℂ :=
  ∫ s in (0 : ℝ)..1, (b - a) * f (a + (s : ℂ) * (b - a))

/-- Line integral of `f : ℂ → ℂ` along a piecewise-linear vertex list `γ : List ℂ`. -/
noncomputable def plIntegral (f : ℂ → ℂ) : List ℂ → ℂ
  | [] => 0
  | [_] => 0
  | a :: b :: rest => segIntegral f a b + plIntegral f (b :: rest)

/-- Inductive predicate asserting that `γ : List ℂ` is a piecewise-linear path in `U` from `a` to `b`. -/
inductive IsPLChainIn (U : Set ℂ) : ℂ → ℂ → List ℂ → Prop
  | single {a : ℂ} (ha : a ∈ U) : IsPLChainIn U a a [a]
  | cons {a b c : ℂ} {rest : List ℂ}
      (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, a + (s : ℂ) * (b - a) ∈ U)
      (htail : IsPLChainIn U b c (b :: rest)) :
      IsPLChainIn U a c (a :: b :: rest)

lemma IsPLChainIn.mono {U V : Set ℂ} (hUV : U ⊆ V) {a b : ℂ} {γ : List ℂ}
    (hγ : IsPLChainIn U a b γ) : IsPLChainIn V a b γ := by
  induction hγ with
  | single ha => exact .single (hUV ha)
  | cons hseg _ ih => exact .cons (fun s hs => hUV (hseg s hs)) ih

lemma segIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (a b : ℂ) :
    segIntegral (fun z => c * f z) a b = c * segIntegral f a b := by
  simp only [segIntegral, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun s _ => by ring

lemma segIntegral_add {f g : ℂ → ℂ} {U : Set ℂ} {a b : ℂ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, a + (s : ℂ) * (b - a) ∈ U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    segIntegral (fun z => f z + g z) a b = segIntegral f a b + segIntegral g a b := by
  have hcont : ∀ {h : ℂ → ℂ}, ContinuousOn h U →
      IntervalIntegrable (fun s : ℝ => (b - a) * h (a + (s : ℂ) * (b - a))) MeasureTheory.volume 0 1 := by
    intro h hh
    have hc : ContinuousOn (fun s : ℝ => (b - a) * h (a + (s : ℂ) * (b - a))) (Set.Icc 0 1) :=
      continuousOn_const.mul (hh.comp (by fun_prop) fun s hs => hseg s hs)
    exact hc.intervalIntegrable_of_Icc zero_le_one
  simp only [segIntegral, mul_add]
  exact intervalIntegral.integral_add (hcont hf) (hcont hg)

lemma segIntegral_sub {f g : ℂ → ℂ} {U : Set ℂ} {a b : ℂ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, a + (s : ℂ) * (b - a) ∈ U)
    (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    segIntegral (fun z => f z - g z) a b = segIntegral f a b - segIntegral g a b := by
  have hcont : ∀ {h : ℂ → ℂ}, ContinuousOn h U →
      IntervalIntegrable (fun s : ℝ => (b - a) * h (a + (s : ℂ) * (b - a))) MeasureTheory.volume 0 1 := by
    intro h hh
    have hc : ContinuousOn (fun s : ℝ => (b - a) * h (a + (s : ℂ) * (b - a))) (Set.Icc 0 1) :=
      continuousOn_const.mul (hh.comp (by fun_prop) fun s hs => hseg s hs)
    exact hc.intervalIntegrable_of_Icc zero_le_one
  rw [segIntegral, segIntegral, segIntegral, ← intervalIntegral.integral_sub (hcont hf) (hcont hg)]
  refine intervalIntegral.integral_congr fun s _ => by ring

lemma segIntegral_finsetSum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) {U : Set ℂ} {a b : ℂ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, a + (s : ℂ) * (b - a) ∈ U)
    (hf : ∀ i ∈ S, ContinuousOn (f i) U) :
    segIntegral (fun z => ∑ i ∈ S, f i z) a b = ∑ i ∈ S, segIntegral (f i) a b := by
  simp only [segIntegral, Finset.mul_sum]
  refine intervalIntegral.integral_finsetSum fun i hi => ?_
  have hc : ContinuousOn (fun s : ℝ => (b - a) * f i (a + (s : ℂ) * (b - a))) (Set.Icc 0 1) :=
    continuousOn_const.mul ((hf i hi).comp (by fun_prop) fun s hs => hseg s hs)
  exact hc.intervalIntegrable_of_Icc zero_le_one

lemma plIntegral_const_mul (c : ℂ) (f : ℂ → ℂ) (γ : List ℂ) :
    plIntegral (fun z => c * f z) γ = c * plIntegral f γ := by
  match γ with
  | [] => simp [plIntegral]
  | [_] => simp [plIntegral]
  | a :: b :: rest =>
    simp only [plIntegral, segIntegral_const_mul, plIntegral_const_mul c f (b :: rest), mul_add]

lemma plIntegral_sub {f g : ℂ → ℂ} {U : Set ℂ} {a b : ℂ} {γ : List ℂ}
    (hγ : IsPLChainIn U a b γ) (hf : ContinuousOn f U) (hg : ContinuousOn g U) :
    plIntegral (fun z => f z - g z) γ = plIntegral f γ - plIntegral g γ := by
  induction hγ with
  | single _ => simp [plIntegral]
  | cons hseg _ ih =>
    simp only [plIntegral, segIntegral_sub hseg hf hg, ih]
    ring

lemma plIntegral_finsetSum {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) {U : Set ℂ} {a b : ℂ} {γ : List ℂ}
    (hγ : IsPLChainIn U a b γ) (hf : ∀ i ∈ S, ContinuousOn (f i) U) :
    plIntegral (fun z => ∑ i ∈ S, f i z) γ = ∑ i ∈ S, plIntegral (f i) γ := by
  induction hγ with
  | single _ => simp [plIntegral]
  | cons hseg _ ih =>
    simp only [plIntegral, segIntegral_finsetSum S f hseg hf, ih, Finset.sum_add_distrib]

/-- Fundamental Theorem of Calculus along a single straight segment in `U`. -/
lemma segIntegral_hasDerivAt {F f : ℂ → ℂ} {U : Set ℂ} {a b : ℂ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, a + (s : ℂ) * (b - a) ∈ U)
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) (hf : ContinuousOn f U) :
    segIntegral f a b = F b - F a := by
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => F (a + (t : ℂ) * (b - a)))
        ((b - a) * f (a + (s : ℂ) * (b - a))) s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hγ : HasDerivAt (fun t : ℝ => a + (t : ℂ) * (b - a)) (b - a) s := by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (b - a)).const_add a
    exact ((hF _ (hseg s hs)).scomp s hγ).congr_deriv (by simp [smul_eq_mul])
  have hint : IntervalIntegrable (fun s : ℝ => (b - a) * f (a + (s : ℂ) * (b - a)))
      MeasureTheory.volume 0 1 := by
    have hc : ContinuousOn (fun s : ℝ => (b - a) * f (a + (s : ℂ) * (b - a))) (Set.Icc 0 1) :=
      continuousOn_const.mul (hf.comp (by fun_prop) fun s hs => hseg s hs)
    exact hc.intervalIntegrable_of_Icc zero_le_one
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [segIntegral] using hftc

/-- Fundamental Theorem of Calculus along a piecewise-linear path in `U`. -/
lemma plIntegral_hasDerivAt {F f : ℂ → ℂ} {U : Set ℂ} {a b : ℂ} {γ : List ℂ}
    (hγ : IsPLChainIn U a b γ) (hF : ∀ z ∈ U, HasDerivAt F (f z) z) (hf : ContinuousOn f U) :
    plIntegral f γ = F b - F a := by
  induction hγ with
  | single _ => simp [plIntegral]
  | cons hseg _ ih =>
    simp only [plIntegral, segIntegral_hasDerivAt hseg hF hf, ih]
    ring

/-- **Existence of Piecewise-Linear Path in `(D.unionSet A)ᶜ`**: for every `w ∈ (D.unionSet A)ᶜ` and
every `R : ℝ` with `∀ j ∈ A, ‖D.center j‖ + D.radius j < R`, there exists a piecewise-linear path
`γ : List ℂ` in `(D.unionSet A)ᶜ` from `w` to `(R : ℂ)`. -/
theorem exists_plPath_in_compl_unionSet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∈ (D.unionSet A)ᶜ) {R : ℝ}
    (hR : ∀ j ∈ A, ‖D.center j‖ + D.radius j < R) :
    ∃ γ : List ℂ, IsPLChainIn (D.unionSet A)ᶜ w (R : ℂ) γ := by
  have hΩ_open : IsOpen (D.unionSet A)ᶜ := (D.isCompact_unionSet A).isClosed.isOpen_compl
  have hR_mem : (R : ℂ) ∈ (D.unionSet A)ᶜ := by
    intro hmem
    simp only [DiskFamily.unionSet, Set.mem_iUnion] at hmem
    obtain ⟨j, hj, hdisk⟩ := hmem
    rw [DiskFamily.disk, mem_closedBall, dist_eq_norm] at hdisk
    have h1 := norm_sub_norm_le (R : ℂ) (D.center j)
    have hR0 : 0 ≤ R := by linarith [hR j hj, norm_nonneg (D.center j), D.radius_pos j]
    rw [Complex.norm_real, Real.norm_of_nonneg hR0] at h1
    linarith [hR j hj]
  let S : Set ℂ := { z : ℂ | z ∈ (D.unionSet A)ᶜ ∧ ∃ γ : List ℂ, IsPLChainIn (D.unionSet A)ᶜ z (R : ℂ) γ }
  have hseg_ball : ∀ {z₀ u v : ℂ} {ε : ℝ}, u ∈ ball z₀ ε → v ∈ ball z₀ ε →
      ∀ s ∈ Set.Icc (0 : ℝ) 1, u + (s : ℂ) * (v - u) ∈ ball z₀ ε := by
    intro z₀ u v ε hu hv s hs
    rw [mem_ball, dist_eq_norm] at hu hv ⊢
    have hrew : u + (s : ℂ) * (v - u) - z₀ = ((1 - s : ℝ) : ℂ) * (u - z₀) + (s : ℂ) * (v - z₀) := by
      push_cast; ring
    rw [hrew]
    calc
      ‖((1 - s : ℝ) : ℂ) * (u - z₀) + (s : ℂ) * (v - z₀)‖
          ≤ ‖((1 - s : ℝ) : ℂ) * (u - z₀)‖ + ‖(s : ℂ) * (v - z₀)‖ := norm_add_le _ _
      _ = (1 - s) * ‖u - z₀‖ + s * ‖v - z₀‖ := by
            rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
              Real.norm_of_nonneg (by linarith [hs.2]), Real.norm_of_nonneg hs.1]
      _ < (1 - s) * ε + s * ε := by
            by_cases hs0 : s = 0
            · subst hs0; linarith
            · have hs_pos : 0 < s := lt_of_le_of_ne hs.1 (Ne.symm hs0)
              have h1 : (1 - s) * ‖u - z₀‖ ≤ (1 - s) * ε :=
                mul_le_mul_of_nonneg_left hu.le (by linarith [hs.2])
              have h2 : s * ‖v - z₀‖ < s * ε := mul_lt_mul_of_pos_left hv hs_pos
              linarith
      _ = ε := by ring
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ_open z hz.1
    obtain ⟨γ, hγ⟩ := hz.2
    refine ⟨ε, hε, fun z' hz' => ⟨hball hz', ?_⟩⟩
    cases hγ with
    | single ha =>
      exact ⟨[z', (R : ℂ)], .cons (fun s hs => hball (hseg_ball hz' (mem_ball_self hε) s hs)) (.single ha)⟩
    | cons hseg htail =>
      exact ⟨z' :: _ :: _, .cons (fun s hs => hball (hseg_ball hz' (mem_ball_self hε) s hs)) (.cons hseg htail)⟩
  have hT_open : IsOpen ((D.unionSet A)ᶜ \ S) := by
    rw [Metric.isOpen_iff]
    intro z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hΩ_open z hz.1
    refine ⟨ε, hε, fun z' hz' => ⟨hball hz', fun hz'S => hz.2 ⟨hz.1, ?_⟩⟩⟩
    obtain ⟨γ, hγ⟩ := hz'S.2
    cases hγ with
    | single ha =>
      exact ⟨[z, (R : ℂ)], .cons (fun s hs => hball (hseg_ball (mem_ball_self hε) hz' s hs)) (.single ha)⟩
    | cons hseg htail =>
      exact ⟨z :: _ :: _, .cons (fun s hs => hball (hseg_ball (mem_ball_self hε) hz' s hs)) (.cons hseg htail)⟩
  have hR_in_S : (R : ℂ) ∈ S := ⟨hR_mem, [(R : ℂ)], .single hR_mem⟩
  have hsub : (D.unionSet A)ᶜ ⊆ S ∪ ((D.unionSet A)ᶜ \ S) := fun z hz => by
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hconn := (isConnected_compl_unionSet D A).isPreconnected S ((D.unionSet A)ᶜ \ S)
    hS_open hT_open hsub ⟨(R : ℂ), hR_mem, hR_in_S⟩
  by_contra hno
  have hw_not_S : w ∉ S := fun h => hno h.2
  have hne : ((D.unionSet A)ᶜ ∩ ((D.unionSet A)ᶜ \ S)).Nonempty := ⟨w, hw, hw, hw_not_S⟩
  obtain ⟨z, _, hzS, hzT⟩ := hconn hne
  exact hzT.2 hzS

/-- Every piecewise-linear path in `(D.unionSet A)ᶜ` maintains a uniform positive margin `δ > 0`
away from every disk `closedBall (D.center j) (D.radius j)` (`j ∈ A`). -/
lemma exists_margin_of_isPLChainIn {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {a b : ℂ} {γ : List ℂ} (hγ : IsPLChainIn (D.unionSet A)ᶜ a b γ) :
    ∃ δ : ℝ, 0 < δ ∧
      IsPLChainIn { z : ℂ | ∀ j ∈ A, D.radius j + δ < dist z (D.center j) } a b γ := by
  induction hγ with
  | @single a ha =>
    by_cases hAne : A.Nonempty
    · let m : ℝ := A.inf' hAne fun j => dist a (D.center j) - D.radius j
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro j hj
        have hnot : a ∉ D.disk j := fun hd => ha (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hd⟩⟩)
        rw [DiskFamily.disk, mem_closedBall, not_le] at hnot
        linarith
      refine ⟨m / 2, half_pos hm_pos, .single fun j hj => ?_⟩
      have hle : m ≤ dist a (D.center j) - D.radius j := Finset.inf'_le _ hj
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hAne
      subst hAne
      exact ⟨1, one_pos, .single fun j hj => by simp at hj⟩
  | @cons a b c rest hseg htail ih =>
    obtain ⟨δ₂, hδ₂, htail_m⟩ := ih
    have hseg_m : ∃ δ₁ : ℝ, 0 < δ₁ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ j ∈ A, D.radius j + δ₁ < dist (a + (s : ℂ) * (b - a)) (D.center j) := by
      by_cases hAne : A.Nonempty
      · have hmin_j : ∀ j ∈ A, ∃ m_j : ℝ, 0 < m_j ∧
            ∀ s ∈ Set.Icc (0 : ℝ) 1, D.radius j + m_j ≤ dist (a + (s : ℂ) * (b - a)) (D.center j) := by
          intro j hj
          have hcont : ContinuousOn (fun s : ℝ => dist (a + (s : ℂ) * (b - a)) (D.center j) - D.radius j)
              (Set.Icc 0 1) := by fun_prop
          obtain ⟨s₀, hs₀, hs₀_min⟩ := isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ hcont
          have hpos : 0 < dist (a + (s₀ : ℂ) * (b - a)) (D.center j) - D.radius j := by
            have hnot : a + (s₀ : ℂ) * (b - a) ∉ D.disk j := fun hd =>
              hseg s₀ hs₀ (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hj, hd⟩⟩)
            rw [DiskFamily.disk, mem_closedBall, not_le] at hnot
            linarith
          refine ⟨dist (a + (s₀ : ℂ) * (b - a)) (D.center j) - D.radius j, hpos, fun s hs => ?_⟩
          have hle : dist (a + (s₀ : ℂ) * (b - a)) (D.center j) - D.radius j ≤
              dist (a + (s : ℂ) * (b - a)) (D.center j) - D.radius j := hs₀_min hs
          linarith
        choose m_of hm_pos hm_le using fun j : { i : Fin n // i ∈ A } => hmin_j j.1 j.2
        have hU_ne : (Finset.univ : Finset { i : Fin n // i ∈ A }).Nonempty :=
          ⟨⟨hAne.choose, hAne.choose_spec⟩, Finset.mem_univ _⟩
        let m : ℝ := (Finset.univ : Finset { i : Fin n // i ∈ A }).inf' hU_ne m_of
        have hm_pos' : 0 < m := by
          rw [Finset.lt_inf'_iff]; intro j _; exact hm_pos j
        refine ⟨m / 2, half_pos hm_pos', fun s hs j hj => ?_⟩
        have hle1 : m ≤ m_of ⟨j, hj⟩ := Finset.inf'_le _ (Finset.mem_univ _)
        have hle2 := hm_le ⟨j, hj⟩ s hs
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty] at hAne
        subst hAne
        exact ⟨1, one_pos, fun _ _ j hj => by simp at hj⟩
    obtain ⟨δ₁, hδ₁, hseg_δ₁⟩ := hseg_m
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, .cons (fun s hs j hj => ?_)
      (htail_m.mono (V := { z : ℂ | ∀ j ∈ A, D.radius j + min δ₁ δ₂ < dist z (D.center j) })
        (fun z hz j hj => by linarith [hz j hj, min_le_right δ₁ δ₂]))⟩
    linarith [hseg_δ₁ s hs j hj, min_le_left δ₁ δ₂]


/-- Exact convergent tail antiderivative of `etaForm D A hcard m` near `∞` (vanishing at `∞`). -/
noncomputable def etaTailAntideriv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (m : Fin (A.card - 1)) (z : ℂ) : ℂ :=
  Complex.I * (∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) * Complex.log (1 - D.center j.1 / z) +
    laurentPart D A (omegaX D A hcard m) z)

/-- Exact convergent tail antiderivative of `nuForm D A hcard k` near `∞` (vanishing at `∞`). -/
noncomputable def nuTailAntideriv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (z : ℂ) : ℂ :=
  (((2 * Real.pi : ℝ)⁻¹ : ℂ)) * ∑ m : Fin (A.card - 1),
    (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * etaTailAntideriv D A hcard m z

/-- `etaTailAntideriv` has exact derivative `etaForm` at every `z` with `∀ j ∈ A, ‖D.center j‖ + D.radius j < ‖z‖`. -/
lemma etaTailAntideriv_hasDerivAt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (m : Fin (A.card - 1)) {z : ℂ}
    (hz : ∀ j ∈ A, ‖D.center j‖ + D.radius j < ‖z‖) :
    HasDerivAt (etaTailAntideriv D A hcard m) (etaForm D A hcard m z) z := by
  obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
  have hx_scaled := solution_scaled_memLp D A (omegaX_eq D A hcard m) hρ1 hρ_sep
  have hz_pos : 0 < ‖z‖ := by
    have hmem := refIdx_mem A hcard
    linarith [hz (refIdx A hcard) hmem, norm_nonneg (D.center (refIdx A hcard)), D.radius_pos (refIdx A hcard)]
  have hz_ne : z ≠ 0 := norm_ne_zero_iff.mp hz_pos.ne'
  have hz_sc : z ∈ scaledDomain D A ρ := by
    refine compl_unionSet_subset_scaledDomain D A hρ1 ?_
    intro hmem
    simp only [DiskFamily.unionSet, Set.mem_iUnion] at hmem
    obtain ⟨j, hj, hdisk⟩ := hmem
    rw [DiskFamily.disk, mem_closedBall, dist_eq_norm] at hdisk
    have h1 := norm_sub_norm_le z (D.center j)
    linarith [hz j hj]
  have hlog_deriv : ∀ j : { i : Fin n // i ∈ A },
      HasDerivAt (fun w : ℂ => (omegaA D A hcard m j : ℂ) * Complex.log (1 - D.center j.1 / w))
        ((omegaA D A hcard m j : ℂ) * (1 / (z - D.center j.1) - 1 / z)) z := by
    intro j
    have hlt1 : ‖D.center j.1 / z‖ < 1 := by
      rw [norm_div, div_lt_one hz_pos]
      linarith [hz j.1 j.2, D.radius_pos j.1]
    have hslit : (1 : ℂ) - D.center j.1 / z ∈ Complex.slitPlane := by
      refine Complex.mem_slitPlane_iff.mpr (Or.inl ?_)
      simp only [Complex.sub_re, Complex.one_re]
      have hre : (D.center j.1 / z).re ≤ ‖D.center j.1 / z‖ := Complex.re_le_norm _
      linarith
    have hdiv : HasDerivAt (fun w : ℂ => 1 - D.center j.1 / w) (D.center j.1 / z ^ 2) z := by
      have h1 : HasDerivAt (fun w : ℂ => w⁻¹) (-(z ^ 2)⁻¹) z := hasDerivAt_inv hz_ne
      have h2 := (h1.const_mul (D.center j.1)).const_sub (1 : ℂ)
      convert h2 using 1
      · funext w; simp [div_eq_mul_inv]
      · ring
    have hcomp := HasDerivAt.clog hdiv hslit
    refine (hcomp.const_mul (omegaA D A hcard m j : ℂ)).congr_deriv ?_
    have hzj_ne : z - D.center j.1 ≠ 0 := by
      intro h0
      have : ‖z‖ = ‖D.center j.1‖ := congrArg norm (sub_eq_zero.mp h0)
      linarith [hz j.1 j.2, D.radius_pos j.1]
    have h1_ne : (1 : ℂ) - D.center j.1 / z ≠ 0 := by
      intro h0
      have : z - D.center j.1 = 0 := by
        calc z - D.center j.1 = z * (1 - D.center j.1 / z) := by field_simp [hz_ne]
          _ = 0 := by rw [h0, mul_zero]
      exact hzj_ne this
    field_simp [hz_ne, hzj_ne, h1_ne]
    ring
  have hsum_log : HasDerivAt
      (fun w : ℂ => ∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) * Complex.log (1 - D.center j.1 / w))
      (∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) / (z - D.center j.1)) z := by
    have h1 := HasDerivAt.fun_sum (u := (Finset.univ : Finset { i : Fin n // i ∈ A })) fun j _ => hlog_deriv j
    convert h1 using 1
    have ha0 : (∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ)) = 0 := by
      exact_mod_cast omegaA_sum_zero D A hcard m
    have hsub0 : (∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) * (1 / z)) = 0 := by
      rw [← Finset.sum_mul, ha0, zero_mul]
    calc
      (∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) / (z - D.center j.1))
          = (∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) * (1 / (z - D.center j.1))) -
              (∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) * (1 / z)) := by
            rw [hsub0, sub_zero]; refine Finset.sum_congr rfl fun j _ => by ring
      _ = ∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) * (1 / (z - D.center j.1) - 1 / z) := by
            rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun j _ => by ring
  have hlaur := (laurentPart_hasDerivAt_scaledDomain D A hρ1 hx_scaled hz_sc).1
  have htot : HasDerivAt (etaTailAntideriv D A hcard m)
      (Complex.I * ((∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) / (z - D.center j.1)) +
        (-∑' p : DiskIdx n A,
          (((p.2 + 1 : ℝ) : ℂ) * (omegaX D A hcard m p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))))) z :=
    (hsum_log.add hlaur).const_mul Complex.I
  exact htot.congr_deriv (by rw [etaForm, sub_eq_add_neg])

/-- `etaTailAntideriv D A hcard m z → 0` as `z → ∞`. -/
lemma etaTailAntideriv_tendsto_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (m : Fin (A.card - 1)) :
    Tendsto (etaTailAntideriv D A hcard m) (cocompact ℂ) (𝓝 0) := by
  have hlog0 : ∀ j : { i : Fin n // i ∈ A },
      Tendsto (fun z : ℂ => (omegaA D A hcard m j : ℂ) * Complex.log (1 - D.center j.1 / z))
        (cocompact ℂ) (𝓝 0) := by
    intro j
    have harg : Tendsto (fun z : ℂ => (1 : ℂ) - D.center j.1 / z) (cocompact ℂ) (𝓝 1) := by
      have h1 : Tendsto (fun z : ℂ => D.center j.1 / z) (cocompact ℂ) (𝓝 0) := by
        simpa [div_eq_mul_inv] using tendsto_inv_cocompact.const_mul (D.center j.1)
      simpa using tendsto_const_nhds.sub h1
    have hlog : Tendsto (fun z : ℂ => Complex.log (1 - D.center j.1 / z)) (cocompact ℂ) (𝓝 (Complex.log 1)) :=
      (Complex.hasDerivAt_log (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp)))).continuousAt.tendsto.comp harg
    rw [Complex.log_one] at hlog
    simpa using hlog.const_mul (omegaA D A hcard m j : ℂ)
  have hsum : Tendsto (fun z : ℂ =>
      ∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) * Complex.log (1 - D.center j.1 / z))
      (cocompact ℂ) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset { i : Fin n // i ∈ A }) fun j _ => hlog0 j
  have hlaur := laurentPart_tendsto_zero_cocompact D A (omegaX D A hcard m)
  have htot := (hsum.add hlaur).const_mul Complex.I
  rw [add_zero, mul_zero] at htot
  exact htot

/-- `nuTailAntideriv` has exact derivative `nuForm` at every `z` with `∀ j ∈ A, ‖D.center j‖ + D.radius j < ‖z‖`. -/
lemma nuTailAntideriv_hasDerivAt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) {z : ℂ}
    (hz : ∀ j ∈ A, ‖D.center j‖ + D.radius j < ‖z‖) :
    HasDerivAt (nuTailAntideriv D A hcard k) (nuForm D A hcard k z) z := by
  have h1 := HasDerivAt.fun_sum (u := (Finset.univ : Finset (Fin (A.card - 1)))) fun m _ =>
    (etaTailAntideriv_hasDerivAt D A hcard m hz).const_mul (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ)
  exact h1.const_mul (((2 * Real.pi : ℝ)⁻¹ : ℂ))

/-- `nuTailAntideriv D A hcard k z → 0` as `z → ∞`. -/
lemma nuTailAntideriv_tendsto_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    Tendsto (nuTailAntideriv D A hcard k) (cocompact ℂ) (𝓝 0) := by
  have h1 : Tendsto (fun z : ℂ => ∑ m : Fin (A.card - 1),
      (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * etaTailAntideriv D A hcard m z)
      (cocompact ℂ) (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin (A.card - 1))) fun m _ =>
      (etaTailAntideriv_tendsto_zero D A hcard m).const_mul (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ)
  have h2 := h1.const_mul (((2 * Real.pi : ℝ)⁻¹ : ℂ))
  rw [mul_zero] at h2
  exact h2

/-- **Evaluation Vector `eVec_hm_along_path`**: computes `2 * Re(∫_w^∞ ν_k)` as
`2 * Re(plIntegral (nuForm k) γ - nuTailAntideriv k R)` along a piecewise-linear path `γ` in
`(D.unionSet A)ᶜ` from `w` to a large real point `R`. -/
noncomputable def eVec_hm_along_path {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (γ : List ℂ) (R : ℝ) : Fin (A.card - 1) → ℝ :=
  fun k => 2 * (plIntegral (nuForm D A hcard k) γ - nuTailAntideriv D A hcard k (R : ℂ)).re

/-- **Exact Algebraic Telescoping for `etaForm` Path Integral**: along any PL path `γ` in
`(D.unionSet A)ᶜ` from `w` to `(R : ℂ)`, the Laurent part cancels at `R`, leaving path integrals
of `(z - D.center j)⁻¹` (independent of radii!) and `-laurentPart D A (omegaX m) w`. -/
lemma etaForm_plIntegral_sub_tail_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (m : Fin (A.card - 1)) {w : ℂ} {R : ℝ} {γ : List ℂ}
    (hγ : IsPLChainIn (D.unionSet A)ᶜ w (R : ℂ) γ) :
    plIntegral (etaForm D A hcard m) γ - etaTailAntideriv D A hcard m (R : ℂ) =
      Complex.I *
        (∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) *
          (plIntegral (fun z : ℂ => (z - D.center j.1)⁻¹) γ - Complex.log (1 - D.center j.1 / (R : ℂ))) -
        laurentPart D A (omegaX D A hcard m) w) := by
  obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
  have hx_scaled := solution_scaled_memLp D A (omegaX_eq D A hcard m) hρ1 hρ_sep
  let U := (D.unionSet A)ᶜ
  have hlog_cont : ∀ j : { i : Fin n // i ∈ A },
      ContinuousOn (fun z : ℂ => (omegaA D A hcard m j : ℂ) / (z - D.center j.1)) U := by
    intro j
    refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) fun z hz h0 => ?_
    have hzeq : z = D.center j.1 := sub_eq_zero.mp h0
    have hmem : z ∈ D.unionSet A :=
      Set.mem_iUnion.mpr ⟨j.1, Set.mem_iUnion.mpr ⟨j.2, by
        rw [DiskFamily.disk, hzeq, mem_closedBall, dist_self]; exact (D.radius_pos j.1).le⟩⟩
    exact hz hmem
  have hsum_log_cont : ContinuousOn
      (fun z : ℂ => ∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) / (z - D.center j.1)) U :=
    continuousOn_finsetSum Finset.univ fun j _ => hlog_cont j
  have hlaur_deriv : ∀ z ∈ U, HasDerivAt (laurentPart D A (omegaX D A hcard m))
      (-∑' p : DiskIdx n A,
        (((p.2 + 1 : ℝ) : ℂ) * (omegaX D A hcard m p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))) z := fun z hz =>
    (laurentPart_hasDerivAt_scaledDomain D A hρ1 hx_scaled
      (compl_unionSet_subset_scaledDomain D A hρ1 hz)).1
  have hlaur_deriv_cont : ContinuousOn (fun z : ℂ =>
      ∑' p : DiskIdx n A,
        (((p.2 + 1 : ℝ) : ℂ) * (omegaX D A hcard m p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))) U := by
    have hdiff_sc := laurentPart_differentiableOn_scaledDomain D A hρ1 hx_scaled
    have hcont_d : ContinuousOn (deriv (laurentPart D A (omegaX D A hcard m))) (scaledDomain D A ρ) :=
      (hdiff_sc.deriv (isOpen_scaledDomain D A ρ)).continuousOn
    refine (hcont_d.neg.mono (compl_unionSet_subset_scaledDomain D A hρ1)).congr fun z hz => ?_
    simp only [Pi.neg_apply]
    rw [(hlaur_deriv z hz).deriv, neg_neg]
  have hlaur_pl : plIntegral (fun z : ℂ =>
      ∑' p : DiskIdx n A,
        (((p.2 + 1 : ℝ) : ℂ) * (omegaX D A hcard m p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
          ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))) γ =
      laurentPart D A (omegaX D A hcard m) w - laurentPart D A (omegaX D A hcard m) (R : ℂ) := by
    have hftc := plIntegral_hasDerivAt hγ
      (fun z hz => (hlaur_deriv z hz).neg) (hlaur_deriv_cont.congr fun z _ => by simp)
    have hrew : plIntegral (fun z : ℂ =>
        -(-∑' p : DiskIdx n A,
          (((p.2 + 1 : ℝ) : ℂ) * (omegaX D A hcard m p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2)))) γ =
        plIntegral (fun z : ℂ =>
          ∑' p : DiskIdx n A,
            (((p.2 + 1 : ℝ) : ℂ) * (omegaX D A hcard m p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
              ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))) γ := by
      congr 1; funext z; exact neg_neg _
    rw [hrew] at hftc
    rw [hftc]; simp only [Pi.neg_apply]; ring
  have hlog_pl : plIntegral (fun z : ℂ =>
      ∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) / (z - D.center j.1)) γ =
      ∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) *
        plIntegral (fun z : ℂ => (z - D.center j.1)⁻¹) γ := by
    rw [plIntegral_finsetSum Finset.univ _ hγ (fun j _ => hlog_cont j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [div_eq_mul_inv, plIntegral_const_mul]
  rw [show plIntegral (etaForm D A hcard m) γ =
      Complex.I * plIntegral (fun z : ℂ =>
        (∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) / (z - D.center j.1)) -
        ∑' p : DiskIdx n A,
          (((p.2 + 1 : ℝ) : ℂ) * (omegaX D A hcard m p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
            ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z - D.center p.1.1) ^ (p.2 + 2))) γ from
    plIntegral_const_mul Complex.I _ γ]
  rw [plIntegral_sub hγ hsum_log_cont hlaur_deriv_cont, hlog_pl, hlaur_pl, etaTailAntideriv]
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

/-- Explicit algebraic formula for `eVec_hm_along_path` with `laurentPart` cancelled at `R`. -/
lemma eVec_hm_along_path_eq_explicit {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {w : ℂ} {R : ℝ} {γ : List ℂ}
    (hγ : IsPLChainIn (D.unionSet A)ᶜ w (R : ℂ) γ) (k : Fin (A.card - 1)) :
    eVec_hm_along_path D A hcard γ R k =
      2 * ((((2 * Real.pi : ℝ)⁻¹ : ℂ)) * ∑ m : Fin (A.card - 1),
        (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) *
          (Complex.I *
            (∑ j : { i : Fin n // i ∈ A }, (omegaA D A hcard m j : ℂ) *
              (plIntegral (fun z : ℂ => (z - D.center j.1)⁻¹) γ - Complex.log (1 - D.center j.1 / (R : ℂ))) -
            laurentPart D A (omegaX D A hcard m) w))).re := by
  obtain ⟨ρ, hρ1, hρ_sep⟩ := exists_scaling_factor D
  have heta_cont : ∀ m : Fin (A.card - 1),
      ContinuousOn (fun z => (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * etaForm D A hcard m z)
        (D.unionSet A)ᶜ := fun m =>
    continuousOn_const.mul ((etaForm_differentiableOn_scaledDomain D A hcard hρ1 hρ_sep m).continuousOn.mono
      (compl_unionSet_subset_scaledDomain D A hρ1))
  have hnu_pl : plIntegral (nuForm D A hcard k) γ =
      (((2 * Real.pi : ℝ)⁻¹ : ℂ)) * ∑ m : Fin (A.card - 1),
        (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * plIntegral (etaForm D A hcard m) γ := by
    change plIntegral (fun z => (((2 * Real.pi : ℝ)⁻¹ : ℂ)) * ∑ m : Fin (A.card - 1),
      (((capMatrix D A hcard)⁻¹ k m : ℝ) : ℂ) * etaForm D A hcard m z) γ = _
    rw [plIntegral_const_mul, plIntegral_finsetSum Finset.univ _ hγ (fun m _ => heta_cont m)]
    refine congrArg _ (Finset.sum_congr rfl fun m _ => plIntegral_const_mul _ _ γ)
  simp only [eVec_hm_along_path, nuTailAntideriv]
  rw [hnu_pl]
  rw [← mul_sub, ← Finset.sum_sub_distrib]
  congr 2
  congr 1
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← mul_sub, etaForm_plIntegral_sub_tail_eq D A hcard m hγ]

end HarmonicMeasuresAndPeriodMatrix

section RealAnalyticityInScale

/-!
## 5. 1-Variable Real-Analyticity on `Set.Ioc (0 : ℝ) 1`

We extend the scaled disk family `D_t` past `t = 1` up to `maxScale D > 1` so that `Set.Ioc 0 1`
lies strictly inside the open interval `Set.Ioo 0 (maxScale D)`, and prove `AnalyticOnNhd ℝ` of
`R_op`, `(1 + R_op)⁻¹`, `periodMatrix_hm`, `wVec_hm`, and `eVec_hm_along_path`.
-/

/-- General real-Banach-space power series analyticity criterion on `ball 0 R`:
if `∀ r ∈ (0, R), ∃ C, ∀ n, ‖c n‖ * r^n ≤ C`, then `t ↦ ∑' n, t^n • c n` is real-analytic
on `ball 0 R`. -/
lemma analyticOnNhd_tsum_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (c : ℕ → E) {R : ℝ} (hR : 0 < R)
    (hbound : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ, ∀ n : ℕ, ‖c n‖ * r ^ n ≤ C) :
    AnalyticOnNhd ℝ (fun t : ℝ => ∑' n : ℕ, t ^ n • c n) (Metric.ball 0 R) := by
  let p : FormalMultilinearSeries ℝ ℝ E :=
    fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (c n)
  have hp_apply : ∀ (n : ℕ) (y : ℝ), p n (fun _ : Fin n => y) = y ^ n • c n := fun n y => by
    simp [p, ContinuousMultilinearMap.mkPiRing_apply]
  have hradius : ENNReal.ofReal R ≤ p.radius := by
    by_contra hlt
    push Not at hlt
    obtain ⟨r, hr1, hr2⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hlt
    have hr_pos : 0 < (r : ℝ) := by
      have hpos : (0 : ℝ≥0∞) < (r : ℝ≥0∞) := lt_of_le_of_lt bot_le hr1
      exact NNReal.coe_pos.mpr (ENNReal.coe_pos.mp hpos)
    have hrR : (r : ℝ) < R := by
      rw [← ENNReal.ofReal_coe_nnreal] at hr2
      exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hr2
    obtain ⟨C, hC⟩ := hbound r hr_pos hrR
    have hle : (r : ℝ≥0∞) ≤ p.radius := p.le_radius_of_bound C fun n => by
      rw [ContinuousMultilinearMap.norm_mkPiRing]
      exact hC n
    exact not_lt_of_ge hle hr1
  have hfp : HasFPowerSeriesOnBall (fun t : ℝ => ∑' n : ℕ, t ^ n • c n) p 0 (ENNReal.ofReal R) :=
    { r_le := hradius
      r_pos := ENNReal.ofReal_pos.mpr hR
      hasSum := fun {y} hy => by
        have hy_lt : ‖y‖ < R := by
          rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hy
          exact (ENNReal.ofReal_lt_ofReal_iff hR).mp hy
        let r : ℝ := (‖y‖ + R) / 2
        have hr_pos : 0 < r := by dsimp only [r]; linarith [norm_nonneg y]
        have hr_lt : r < R := by dsimp only [r]; linarith
        have hy_lt_r : ‖y‖ < r := by dsimp only [r]; linarith
        obtain ⟨C, hC⟩ := hbound r hr_pos hr_lt
        have hC0 : 0 ≤ C := by
          have := hC 0; simp only [pow_zero, mul_one] at this; linarith [norm_nonneg (c 0)]
        have hq0 : 0 ≤ ‖y‖ / r := div_nonneg (norm_nonneg y) hr_pos.le
        have hq1 : ‖y‖ / r < 1 := (div_lt_one hr_pos).mpr hy_lt_r
        have hsum_norm : Summable (fun n : ℕ => ‖y ^ n • c n‖) := by
          refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => ?_)
            ((summable_geometric_of_lt_one hq0 hq1).mul_left C)
          rw [norm_smul, norm_pow, div_pow]
          have h1 : ‖y‖ ^ n * ‖c n‖ = (‖c n‖ * r ^ n) * (‖y‖ ^ n / r ^ n) := by
            field_simp [hr_pos.ne']
          rw [h1]
          exact mul_le_mul_of_nonneg_right (hC n) (div_nonneg (pow_nonneg (norm_nonneg y) n) (pow_nonneg hr_pos.le n))
        have hhas := hsum_norm.of_norm.hasSum
        rw [zero_add]
        exact hhas.congr_fun fun n => hp_apply n y }
  intro t ht
  have ht_eb : t ∈ Metric.eball (0 : ℝ) (ENNReal.ofReal R) := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
    exact (ENNReal.ofReal_lt_ofReal_iff hR).mpr (by simpa [Metric.mem_ball, dist_zero_right] using ht)
  exact hfp.analyticAt_of_mem ht_eb

/-- Continuous `ℝ`-linear operator application `(A t) (x t)` preserves `AnalyticAt ℝ`. -/
lemma analyticAt_clm_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {A : ℝ → E →L[ℝ] F} {x : ℝ → E} {t₀ : ℝ}
    (hA : AnalyticAt ℝ A t₀) (hx : AnalyticAt ℝ x t₀) :
    AnalyticAt ℝ (fun t => A t (x t)) t₀ :=
  ((ContinuousLinearMap.id ℝ (E →L[ℝ] F)).analyticAt_bilinear (A t₀, x t₀)).comp
    (f := fun t => (A t, x t)) (hA.prod hx)

/-- The complex inner product on `DiskHilbert n A` viewed as a continuous `ℝ`-bilinear map
`DiskHilbert n A →L[ℝ] DiskHilbert n A →L[ℝ] ℂ`. -/
noncomputable def innerRBL {n : ℕ} (A : Finset (Fin n)) :
    DiskHilbert n A →L[ℝ] DiskHilbert n A →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun x =>
        { toFun := fun y => ⟪x, y⟫_ℂ
          map_add' := fun y₁ y₂ => inner_add_right x y₁ y₂
          map_smul' := fun r y => by
            change ⟪x, ((r : ℂ) • y)⟫_ℂ = (r : ℂ) * ⟪x, y⟫_ℂ
            rw [inner_smul_right] }
      map_add' := fun x₁ x₂ => by ext y; exact inner_add_left x₁ x₂ y
      map_smul' := fun r x => by
        ext y
        change ⟪((r : ℂ) • x), y⟫_ℂ = (r : ℂ) * ⟪x, y⟫_ℂ
        rw [inner_smul_left, Complex.conj_ofReal] }
    1 (fun x y => by rw [one_mul]; exact norm_inner_le_norm x y)

lemma innerRBL_apply {n : ℕ} (A : Finset (Fin n)) (x y : DiskHilbert n A) :
    innerRBL A x y = ⟪x, y⟫_ℂ := rfl

/-- The complex inner product `t ↦ ⟪u t, v t⟫_ℂ` of two real-analytic `DiskHilbert`-valued maps
is real-analytic (`ℝ → ℂ`). -/
lemma analyticAt_innerRBL {n : ℕ} {A : Finset (Fin n)} {u v : ℝ → DiskHilbert n A} {t₀ : ℝ}
    (hu : AnalyticAt ℝ u t₀) (hv : AnalyticAt ℝ v t₀) :
    AnalyticAt ℝ (fun t => ⟪u t, v t⟫_ℂ) t₀ :=
  ((innerRBL A).analyticAt_bilinear (u t₀, v t₀)).comp (f := fun t => (u t, v t)) (hu.prod hv)

/-- Real-analyticity of the determinant of an entrywise real-analytic matrix family. -/
lemma analyticAt_matrix_det {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ} {t₀ : ℝ}
    (hM : ∀ i j, AnalyticAt ℝ (fun t => M t i j) t₀) :
    AnalyticAt ℝ (fun t => (M t).det) t₀ := by
  have hrew : (fun t => (M t).det) =
      fun t => ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin m, M t (σ i) i := by
    funext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => by simp [Units.smul_def, zsmul_eq_mul]
  rw [hrew]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ => ?_
  refine analyticAt_const.mul ?_
  exact Finset.analyticAt_fun_prod Finset.univ fun i _ => hM (σ i) i

/-- Real-analyticity of each entry of the adjugate of an entrywise real-analytic matrix family. -/
lemma analyticAt_matrix_adjugate {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ} {t₀ : ℝ}
    (hM : ∀ i j, AnalyticAt ℝ (fun t => M t i j) t₀) (i j : Fin m) :
    AnalyticAt ℝ (fun t => (M t).adjugate i j) t₀ := by
  have hrew : (fun t => (M t).adjugate i j) =
      fun t => ((M t).updateRow j (Pi.single i (1 : ℝ))).det := by
    funext t; exact Matrix.adjugate_apply (M t) i j
  rw [hrew]
  refine analyticAt_matrix_det fun r c => ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hr]
    exact hM r c

/-- Real-analyticity of each entry of the inverse `(M t)⁻¹` near a point `t₀` where `IsUnit (M t₀)`. -/
lemma analyticAt_matrix_inv_entry {m : ℕ} {M : ℝ → Matrix (Fin m) (Fin m) ℝ} {t₀ : ℝ}
    (hM : ∀ i j, AnalyticAt ℝ (fun t => M t i j) t₀) (hunit : IsUnit (M t₀)) (i j : Fin m) :
    AnalyticAt ℝ (fun t => (M t)⁻¹ i j) t₀ := by
  have hdet_ne : (M t₀).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
  have hrew : (fun t => (M t)⁻¹ i j) = fun t => ((M t).det)⁻¹ * (M t).adjugate i j := by
    funext t
    rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [hrew]
  exact ((analyticAt_matrix_det hM).inv hdet_ne).mul (analyticAt_matrix_adjugate hM i j)

/-- Maximum valid dilation factor `maxScale D > 1` keeping all disks in `D` pairwise disjoint. -/
noncomputable def maxScale {n : ℕ} (D : DiskFamily n) : ℝ :=
  if h : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).Nonempty then
    (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).inf' h
      (fun p => dist (D.center p.1) (D.center p.2) / (D.radius p.1 + D.radius p.2))
  else 2

lemma one_lt_maxScale {n : ℕ} (D : DiskFamily n) : 1 < maxScale D := by
  unfold maxScale
  split_ifs with h
  · rw [Finset.lt_inf'_iff]
    intro p hp
    have hne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    have hpos : 0 < D.radius p.1 + D.radius p.2 := add_pos (D.radius_pos p.1) (D.radius_pos p.2)
    rw [one_lt_div hpos]
    exact D.disjoint p.1 p.2 hne
  · norm_num

lemma maxScale_pos {n : ℕ} (D : DiskFamily n) : 0 < maxScale D :=
  lt_trans zero_lt_one (one_lt_maxScale D)

lemma maxScale_sep {n : ℕ} (D : DiskFamily n) {t : ℝ} (ht0 : 0 < t) (ht : t < maxScale D)
    {i j : Fin n} (hij : i ≠ j) :
    t * (D.radius i + D.radius j) < dist (D.center i) (D.center j) := by
  have hmem : (i, j) ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
  have hne : (Finset.univ.filter (fun p : Fin n × Fin n => p.1 ≠ p.2)).Nonempty := ⟨(i, j), hmem⟩
  have hle : maxScale D ≤ dist (D.center i) (D.center j) / (D.radius i + D.radius j) := by
    unfold maxScale
    simp only [hne, ↓reduceDIte]
    exact Finset.inf'_le _ hmem
  have hpos : 0 < D.radius i + D.radius j := add_pos (D.radius_pos i) (D.radius_pos j)
  have hlt : t < dist (D.center i) (D.center j) / (D.radius i + D.radius j) := lt_of_lt_of_le ht hle
  have _ := ht0
  exact (lt_div_iff₀ hpos).mp hlt

private lemma DiskFamily.ext' {n : ℕ} {D₁ D₂ : DiskFamily n}
    (hc : D₁.center = D₂.center) (hr : D₁.radius = D₂.radius) : D₁ = D₂ := by
  cases D₁; cases D₂; congr

/-- Total scaled disk family `t ↦ D_t` defined on all of `ℝ`: for `t ∈ (0, maxScale D)` it has
centers `D.center` and radii `t * D.radius`; outside `(0, maxScale D)` it defaults to `D`. -/
noncomputable def scaleDiskFamilyTotal {n : ℕ} (D : DiskFamily n) (t : ℝ) : DiskFamily n :=
  if ht : 0 < t ∧ t < maxScale D then
    dilateDiskFamily D t ht.1 (fun _ _ hij => maxScale_sep D ht.1 ht.2 hij)
  else D

lemma scaleDiskFamilyTotal_eq_dilate {n : ℕ} (D : DiskFamily n) {t : ℝ}
    (ht0 : 0 < t) (ht : t < maxScale D) :
    scaleDiskFamilyTotal D t =
      dilateDiskFamily D t ht0 (fun _ _ hij => maxScale_sep D ht0 ht hij) := by
  simp only [scaleDiskFamilyTotal, ht0, ht, and_self, ↓reduceDIte]

lemma scaleDiskFamilyTotal_center {n : ℕ} (D : DiskFamily n) (t : ℝ) :
    (scaleDiskFamilyTotal D t).center = D.center := by
  unfold scaleDiskFamilyTotal
  split_ifs <;> rfl

lemma scaleDiskFamilyTotal_radius {n : ℕ} (D : DiskFamily n) {t : ℝ}
    (ht0 : 0 < t) (ht : t < maxScale D) (j : Fin n) :
    (scaleDiskFamilyTotal D t).radius j = t * D.radius j := by
  rw [scaleDiskFamilyTotal_eq_dilate D ht0 ht]; rfl

lemma scaleDiskFamilyTotal_eq_scaleDiskFamily {n : ℕ} (D : DiskFamily n) {t : ℝ}
    (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    scaleDiskFamilyTotal D t = scaleDiskFamily D t ht := by
  have ht_lt : t < maxScale D := lt_of_le_of_lt ht.2 (one_lt_maxScale D)
  rw [scaleDiskFamilyTotal_eq_dilate D ht.1 ht_lt]
  cases D; rfl

lemma scaleDiskFamilyTotal_one {n : ℕ} (D : DiskFamily n) :
    scaleDiskFamilyTotal D 1 = D := by
  have h1 := scaleDiskFamilyTotal_eq_dilate D zero_lt_one (one_lt_maxScale D)
  rw [h1]
  cases D
  simp [dilateDiskFamily]

lemma Ioc_zero_one_subset_Ioo_maxScale {n : ℕ} (D : DiskFamily n) :
    Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioo 0 (maxScale D) := fun _ ht =>
  ⟨ht.1, lt_of_le_of_lt ht.2 (one_lt_maxScale D)⟩


/-- Continuous `ℝ`-linear coordinate evaluation `x ↦ x p` on `DiskHilbert n A`. -/
private noncomputable def evalCoordCLM {n : ℕ} (A : Finset (Fin n)) (p : DiskIdx n A) :
    DiskHilbert n A →L[ℝ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun x => x p
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1 (fun x => by rw [one_mul]; exact lp.norm_apply_le_norm (by norm_num) x p)

/-- Reusable power-series analyticity for any `DiskHilbert`-valued family of the form
`p ↦ t ^ (p.2 + 1) * v p` when `p ↦ r ^ (p.2 + 1) * v p ∈ ℓ²` for every `0 < r < R`. -/
private lemma diskHilbert_pow_series_analytic {n : ℕ} {A : Finset (Fin n)} (v : DiskIdx n A → ℂ)
    {R : ℝ} (hR : 0 < R)
    (hv : ∀ r : ℝ, 0 < r → r < R →
      Memℓp (fun p : DiskIdx n A => ((r ^ (p.2 + 1) : ℝ) : ℂ) * v p) 2)
    (f : ℝ → DiskHilbert n A) (S : Set ℝ) (hS_sub : S ⊆ Metric.ball 0 R)
    (hS_open : IsOpen S)
    (hf : ∀ t ∈ S, ∀ p : DiskIdx n A, (f t) p = ((t ^ (p.2 + 1) : ℝ) : ℂ) * v p) :
    AnalyticOnNhd ℝ f S := by
  let slice_fn : ℕ → DiskIdx n A → ℂ := fun N p => if p.2 + 1 = N then v p else 0
  have hslice_mem : ∀ N : ℕ, Memℓp (slice_fn N) 2 := by
    intro N
    rw [lp2_mem_iff_summable]
    refine summable_of_ne_finset_zero
      (s := (Finset.univ : Finset { i : Fin n // i ∈ A }) ×ˢ {N - 1}) fun p hp => ?_
    have hne : p.2 + 1 ≠ N := by
      intro hEq
      exact hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr (by omega)⟩)
    simp [slice_fn, hne]
  let slice : ℕ → DiskHilbert n A := fun N => ⟨slice_fn N, hslice_mem N⟩
  have hbound : ∀ r : ℝ, 0 < r → r < R → ∃ C : ℝ, ∀ N : ℕ, ‖slice N‖ * r ^ N ≤ C := by
    intro r hr0 hrR
    let vr : DiskHilbert n A := ⟨fun p => ((r ^ (p.2 + 1) : ℝ) : ℂ) * v p, hv r hr0 hrR⟩
    refine ⟨‖vr‖, fun N => ?_⟩
    have hsq : (‖slice N‖ * r ^ N) ^ 2 ≤ ‖vr‖ ^ 2 := by
      rw [mul_pow, lp2_norm_sq_eq_tsum', lp2_norm_sq_eq_tsum', ← tsum_mul_right]
      refine Summable.tsum_le_tsum (fun p => ?_)
        ((lp2_summable_norm_sq' (slice N)).mul_right _) (lp2_summable_norm_sq' vr)
      change ‖slice_fn N p‖ ^ 2 * (r ^ N) ^ 2 ≤ ‖((r ^ (p.2 + 1) : ℝ) : ℂ) * v p‖ ^ 2
      by_cases hN : p.2 + 1 = N
      · subst hN
        simp only [slice_fn, ↓reduceIte, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg hr0.le _), mul_pow, mul_comm]
        exact le_rfl
      · simp only [slice_fn, hN, ↓reduceIte, norm_zero, sq, zero_mul]
        positivity
    nlinarith [norm_nonneg (slice N), norm_nonneg vr, pow_nonneg hr0.le N]
  have htsum_an := analyticOnNhd_tsum_pow_smul slice hR hbound
  intro t ht
  have ht_ball : t ∈ Metric.ball (0 : ℝ) R := hS_sub ht
  have heq_on : ∀ s ∈ S, (∑' N : ℕ, s ^ N • slice N) = f s := by
    intro s hs
    have hs_ball : s ∈ Metric.ball (0 : ℝ) R := hS_sub hs
    have hs_lt : ‖s‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hs_ball
    let r : ℝ := (‖s‖ + R) / 2
    have hr0 : 0 < r := by dsimp only [r]; linarith [norm_nonneg s]
    have hrR : r < R := by dsimp only [r]; linarith
    have hs_lt_r : ‖s‖ < r := by dsimp only [r]; linarith
    obtain ⟨C, hC⟩ := hbound r hr0 hrR
    have hsum_s : Summable (fun N : ℕ => s ^ N • slice N) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun N => ?_)
        ((summable_geometric_of_lt_one (div_nonneg (norm_nonneg s) hr0.le)
          ((div_lt_one hr0).mpr hs_lt_r)).mul_left C))
      rw [norm_smul, norm_pow, div_pow]
      have h1 : ‖s‖ ^ N * ‖slice N‖ = (‖slice N‖ * r ^ N) * (‖s‖ ^ N / r ^ N) := by
        field_simp [hr0.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hC N) (div_nonneg (pow_nonneg (norm_nonneg s) N) (pow_nonneg hr0.le N))
    ext p
    have hev := (evalCoordCLM A p).map_tsum hsum_s
    change (∑' N : ℕ, s ^ N • slice N) p = (f s) p
    change (∑' N : ℕ, s ^ N • slice N) p = ∑' N : ℕ, evalCoordCLM A p (s ^ N • slice N) at hev
    rw [hev, hf s hs p]
    have hterm : ∀ N : ℕ, evalCoordCLM A p (s ^ N • slice N) =
        if N = p.2 + 1 then ((s ^ (p.2 + 1) : ℝ) : ℂ) * v p else 0 := by
      intro N
      change ((s ^ N : ℝ) : ℂ) * slice_fn N p = _
      by_cases hN : N = p.2 + 1
      · subst hN; simp [slice_fn]
      · have hN' : p.2 + 1 ≠ N := Ne.symm hN
        simp [slice_fn, hN, hN']
    simp_rw [hterm, tsum_ite_eq]
  exact (htsum_an t ht_ball).congr (Filter.eventually_of_mem (hS_open.mem_nhds ht) heq_on)

/-- Homogeneous degree-`N` kernel of `R_op` under scaling `D ↦ D_t`. -/
private noncomputable def R_hom_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (N : ℕ)
    (pq : DiskIdx n A × DiskIdx n A) : ℂ :=
  if pq.1.2 + pq.2.2 + 2 = N then R_entry D A pq else 0

private lemma R_hom_entry_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (N : ℕ) :
    Summable (fun pq : DiskIdx n A × DiskIdx n A => ‖R_hom_entry D A N pq‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun pq => ?_) (R_entry_hs D A)
  by_cases h : pq.1.2 + pq.2.2 + 2 = N <;> simp [R_hom_entry, h]

private noncomputable def R_hom_op {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (N : ℕ) :
    DiskHilbert n A →L[ℝ] DiskHilbert n A :=
  ((hsOp (R_hom_entry D A N) (R_hom_entry_hs D A N)).restrictScalars ℝ).comp lp2ConjCLM

/-- **Real-Analyticity of `t ↦ R_op (scaleDiskFamilyTotal D t) A` on `Set.Ioo 0 (maxScale D)`**. -/
theorem R_op_analyticOnNhd_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    AnalyticOnNhd ℝ (fun t : ℝ => R_op (scaleDiskFamilyTotal D t) A) (Set.Ioo 0 (maxScale D)) := by
  have hbound : ∀ r : ℝ, 0 < r → r < maxScale D →
      ∃ C : ℝ, ∀ N : ℕ, ‖R_hom_op D A N‖ * r ^ N ≤ C := by
    intro r hr0 hrM
    let D_r := dilateDiskFamily D r hr0 (fun _ _ hij => maxScale_sep D hr0 hrM hij)
    refine ⟨Real.sqrt (∑' pq : DiskIdx n A × DiskIdx n A, ‖R_entry D_r A pq‖ ^ 2), fun N => ?_⟩
    have hop_le : ‖R_hom_op D A N‖ ≤
        Real.sqrt (∑' pq : DiskIdx n A × DiskIdx n A, ‖R_hom_entry D A N pq‖ ^ 2) := by
      refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
      change ‖hsOp (R_hom_entry D A N) (R_hom_entry_hs D A N) (lp2Conj x)‖ ≤ _
      have h1 : ‖hsOp (R_hom_entry D A N) (R_hom_entry_hs D A N) (lp2Conj x)‖ ≤
          Real.sqrt (∑' pq : DiskIdx n A × DiskIdx n A, ‖R_hom_entry D A N pq‖ ^ 2) * ‖lp2Conj x‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hsOp_norm_le (R_hom_entry D A N) (R_hom_entry_hs D A N)) (norm_nonneg _))
      have hconj_n : ‖lp2Conj x‖ = ‖x‖ := by
        have hsq : ‖lp2Conj x‖ ^ 2 = ‖x‖ ^ 2 := by
          rw [lp2_norm_sq_eq_tsum', lp2_norm_sq_eq_tsum']
          refine tsum_congr fun p => ?_
          simp [lp2Conj]
        nlinarith [norm_nonneg (lp2Conj x), norm_nonneg x]
      rwa [hconj_n] at h1
    have hsum_le : (∑' pq, ‖R_hom_entry D A N pq‖ ^ 2) * (r ^ N) ^ 2 ≤
        ∑' pq, ‖R_entry D_r A pq‖ ^ 2 := by
      rw [← tsum_mul_right]
      refine Summable.tsum_le_tsum (fun pq => ?_) ((R_hom_entry_hs D A N).mul_right _) (R_entry_hs D_r A)
      by_cases hN : pq.1.2 + pq.2.2 + 2 = N
      · simp only [R_hom_entry, hN, ↓reduceIte]
        have hd := R_entry_dilate D A hr0 (fun _ _ hij => maxScale_sep D hr0 hrM hij) pq.1 pq.2
        have hcomm : pq.2.2 + pq.1.2 + 2 = N := by omega
        rw [hd, hcomm, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0.le _), mul_pow, mul_comm]
      · simp only [R_hom_entry, hN, ↓reduceIte, norm_zero, sq, zero_mul]
        positivity
    calc
      ‖R_hom_op D A N‖ * r ^ N
          ≤ Real.sqrt (∑' pq, ‖R_hom_entry D A N pq‖ ^ 2) * r ^ N :=
            mul_le_mul_of_nonneg_right hop_le (pow_nonneg hr0.le N)
      _ = Real.sqrt ((∑' pq, ‖R_hom_entry D A N pq‖ ^ 2) * (r ^ N) ^ 2) := by
            rw [Real.sqrt_mul (tsum_nonneg fun _ => sq_nonneg _), Real.sqrt_sq (pow_nonneg hr0.le N)]
      _ ≤ Real.sqrt (∑' pq, ‖R_entry D_r A pq‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
  have htsum_an := analyticOnNhd_tsum_pow_smul (R_hom_op D A) (maxScale_pos D) hbound
  intro t ht
  have ht_ball : t ∈ Metric.ball (0 : ℝ) (maxScale D) := by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]; exact ht.2
  have heq_on : ∀ s ∈ Set.Ioo 0 (maxScale D),
      (∑' N : ℕ, s ^ N • R_hom_op D A N) = R_op (scaleDiskFamilyTotal D s) A := by
    intro s hs
    let r : ℝ := (s + maxScale D) / 2
    have hr0 : 0 < r := by dsimp only [r]; linarith [hs.1, hs.2]
    have hrM : r < maxScale D := by dsimp only [r]; linarith [hs.2]
    have hs_lt_r : s < r := by dsimp only [r]; linarith [hs.2]
    obtain ⟨C, hC⟩ := hbound r hr0 hrM
    have hsum_op : Summable (fun N : ℕ => s ^ N • R_hom_op D A N) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun N => ?_)
        ((summable_geometric_of_lt_one (div_nonneg hs.1.le hr0.le) ((div_lt_one hr0).mpr hs_lt_r)).mul_left C))
      rw [norm_smul, norm_pow, Real.norm_of_nonneg hs.1.le, div_pow]
      have h1 : s ^ N * ‖R_hom_op D A N‖ = (‖R_hom_op D A N‖ * r ^ N) * (s ^ N / r ^ N) := by
        field_simp [hr0.ne']
      rw [h1]
      exact mul_le_mul_of_nonneg_right (hC N) (div_nonneg (pow_nonneg hs.1.le N) (pow_nonneg hr0.le N))
    ext x p
    let ev : (DiskHilbert n A →L[ℝ] DiskHilbert n A) →L[ℝ] ℂ :=
      (evalCoordCLM A p).comp (ContinuousLinearMap.apply ℝ (DiskHilbert n A) x)
    have hev := ev.map_tsum hsum_op
    change ((∑' N : ℕ, s ^ N • R_hom_op D A N) x) p = (R_op (scaleDiskFamilyTotal D s) A x) p
    change ((∑' N : ℕ, s ^ N • R_hom_op D A N) x) p =
      ∑' N : ℕ, ((s ^ N : ℝ) : ℂ) * (R_hom_op D A N x) p at hev
    rw [hev, scaleDiskFamilyTotal_eq_dilate D hs.1 hs.2, R_op_apply]
    let D_s := dilateDiskFamily D s hs.1 (fun _ _ hij => maxScale_sep D hs.1 hs.2 hij)
    have hterm_zero : ∀ N < p.2 + 2, ((s ^ N : ℝ) : ℂ) * (R_hom_op D A N x) p = 0 := by
      intro N hN
      have h0 : (R_hom_op D A N x) p = 0 := by
        change (hsOp (R_hom_entry D A N) (R_hom_entry_hs D A N) (lp2Conj x)) p = 0
        rw [hsOp_apply]
        have hq0 : ∀ q : DiskIdx n A, R_hom_entry D A N (p, q) * (lp2Conj x) q = 0 := fun q => by
          have hne : p.2 + q.2 + 2 ≠ N := by omega
          simp [R_hom_entry, hne]
        simp_rw [hq0, tsum_zero]
      rw [h0, mul_zero]
    have hterm_shift : ∀ m : ℕ,
        ((s ^ (m + (p.2 + 2)) : ℝ) : ℂ) * (R_hom_op D A (m + (p.2 + 2)) x) p =
        ∑ j : { i : Fin n // i ∈ A }, R_entry D_s A (p, (j, m)) * (starRingEnd ℂ) (x (j, m)) := by
      intro m
      change ((s ^ (m + (p.2 + 2)) : ℝ) : ℂ) *
        (hsOp (R_hom_entry D A (m + (p.2 + 2))) (R_hom_entry_hs D A (m + (p.2 + 2))) (lp2Conj x)) p = _
      rw [hsOp_apply]
      have hsum_q : Summable (fun q : DiskIdx n A =>
          R_hom_entry D A (m + (p.2 + 2)) (p, q) * (lp2Conj x) q) := by
        refine summable_of_ne_finset_zero
          (s := (Finset.univ : Finset { i : Fin n // i ∈ A }) ×ˢ {m}) fun q hq => ?_
        have hne : p.2 + q.2 + 2 ≠ m + (p.2 + 2) := by
          intro hEq
          exact hq (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_singleton.mpr (by omega)⟩)
        simp [R_hom_entry, hne]
      rw [hsum_q.tsum_prod, tsum_fintype, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hite : ∀ l : ℕ, R_hom_entry D A (m + (p.2 + 2)) (p, (j, l)) * (lp2Conj x) (j, l) =
          if l = m then R_entry D A (p, (j, m)) * (starRingEnd ℂ) (x (j, m)) else 0 := by
        intro l
        by_cases hlm : l = m
        · subst hlm
          have hEq : p.2 + l + 2 = l + (p.2 + 2) := by omega
          simp [R_hom_entry, hEq, lp2Conj]
        · have hne : p.2 + l + 2 ≠ m + (p.2 + 2) := by omega
          simp [R_hom_entry, hlm, hne]
      simp_rw [hite, tsum_ite_eq]
      rw [R_entry_dilate D A hs.1 (fun _ _ hij => maxScale_sep D hs.1 hs.2 hij) p (j, m)]
      have hexp : m + p.2 + 2 = m + (p.2 + 2) := by omega
      rw [hexp]; ring
    have hsum_ev : Summable (fun N : ℕ => ((s ^ N : ℝ) : ℂ) * (R_hom_op D A N x) p) := by
      have h1 := hsum_op.map ev ev.continuous
      exact h1
    rw [← hsum_ev.sum_add_tsum_nat_add (p.2 + 2)]
    have hfin0 : ∑ N ∈ Finset.range (p.2 + 2), ((s ^ N : ℝ) : ℂ) * (R_hom_op D A N x) p = 0 :=
      Finset.sum_eq_zero fun N hN => hterm_zero N (Finset.mem_range.mp hN)
    rw [hfin0, zero_add]
    simp_rw [hterm_shift]
    have hsum_dt : Summable (fun q : DiskIdx n A => R_entry D_s A (p, q) * (starRingEnd ℂ) (x q)) := by
      have hrow : Summable (fun q : DiskIdx n A => ‖R_entry D_s A (p, q)‖ ^ 2) :=
        (R_entry_hs D_s A).comp_injective (fun a b h => by simpa using h)
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun q => by
          rw [norm_mul, starRingEnd_apply, norm_star]
          have := sq_nonneg (‖R_entry D_s A (p, q)‖ - ‖x q‖)
          nlinarith)
        ((hrow.add (lp2_summable_norm_sq' x)).mul_left (1 / 2 : ℝ)))
    have hprod_eq : (∑' q : DiskIdx n A, R_entry D_s A (p, q) * (starRingEnd ℂ) (x q)) =
        ∑ j : { i : Fin n // i ∈ A }, ∑' m : ℕ, R_entry D_s A (p, (j, m)) * (starRingEnd ℂ) (x (j, m)) := by
      rw [hsum_dt.tsum_prod]; exact tsum_fintype _
    rw [hprod_eq]
    exact (Summable.tsum_finsetSum (s := (Finset.univ : Finset { i : Fin n // i ∈ A }))
      (f := fun j m => R_entry D_s A (p, (j, m)) * (starRingEnd ℂ) (x (j, m))) fun j _ => by
        have hinj : Function.Injective (fun m : ℕ => ((j, m) : DiskIdx n A)) :=
          fun a b h => by simpa using h
        exact hsum_dt.comp_injective hinj)
  exact (htsum_an t ht_ball).congr (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) heq_on)

/-- **Real-Analyticity of `t ↦ R_op (scaleDiskFamilyTotal D t) A` on `Set.Ioc (0 : ℝ) 1`**. -/
theorem R_op_analyticOnNhd_Ioc {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    AnalyticOnNhd ℝ (fun t : ℝ => R_op (scaleDiskFamilyTotal D t) A) (Set.Ioc (0 : ℝ) 1) :=
  (R_op_analyticOnNhd_Ioo D A).mono (Ioc_zero_one_subset_Ioo_maxScale D)

/-- **Real-Analyticity of `t ↦ (oneAddR_equiv (scaleDiskFamilyTotal D t) A).symm` on `Set.Ioo 0 (maxScale D)`**. -/
theorem oneAddR_inv_analyticOnNhd_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    AnalyticOnNhd ℝ
      (fun t : ℝ => (oneAddR_equiv (scaleDiskFamilyTotal D t) A).symm.toContinuousLinearMap)
      (Set.Ioo 0 (maxScale D)) := by
  intro t ht
  have h1 : AnalyticAt ℝ (fun s : ℝ => (1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) +
      R_op (scaleDiskFamilyTotal D s) A) t :=
    analyticAt_const.add (R_op_analyticOnNhd_Ioo D A t ht)
  have hinv_at : AnalyticAt ℝ Ring.inverse
      ((1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op (scaleDiskFamilyTotal D t) A) :=
    analyticAt_inverse (𝕜 := ℝ) (oneAddR_op_isUnit (scaleDiskFamilyTotal D t) A).unit
  have hinv := hinv_at.comp
    (f := fun s : ℝ => (1 : DiskHilbert n A →L[ℝ] DiskHilbert n A) + R_op (scaleDiskFamilyTotal D s) A) h1
  refine hinv.congr (Eventually.of_forall fun s => ?_)
  exact ring_inverse_oneAddR_op (scaleDiskFamilyTotal D s) A

/-- **Real-Analyticity of `t ↦ (oneAddR_equiv (scaleDiskFamilyTotal D t) A).symm` on `Set.Ioc (0 : ℝ) 1`**. -/
theorem oneAddR_inv_analyticOnNhd_Ioc {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    AnalyticOnNhd ℝ
      (fun t : ℝ => (oneAddR_equiv (scaleDiskFamilyTotal D t) A).symm.toContinuousLinearMap)
      (Set.Ioc (0 : ℝ) 1) :=
  (oneAddR_inv_analyticOnNhd_Ioo D A).mono (Ioc_zero_one_subset_Ioo_maxScale D)

lemma rhs_harm_analyticOnNhd_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a : { j : Fin n // j ∈ A } → ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => rhs_harm (scaleDiskFamilyTotal D t) A a) (Set.Ioo 0 (maxScale D)) := by
  refine diskHilbert_pow_series_analytic (rhs_harm_entry D A a) (maxScale_pos D) ?_ _ _
    (fun t ht => by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]; exact ht.2)
    isOpen_Ioo ?_
  · intro r hr0 hrM
    let D_r := dilateDiskFamily D r hr0 (fun _ _ hij => maxScale_sep D hr0 hrM hij)
    have hmem := rhs_harm_entry_memLp D_r A a
    convert hmem using 1
    funext p
    exact (rhs_harm_entry_dilate D A a hr0 (fun _ _ hij => maxScale_sep D hr0 hrM hij) p).symm
  · intro t ht p
    rw [scaleDiskFamilyTotal_eq_dilate D ht.1 ht.2]
    exact rhs_harm_entry_dilate D A a ht.1 (fun _ _ hij => maxScale_sep D ht.1 ht.2 hij) p

lemma x_sol_analyticOnNhd_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (a : Fin (A.card - 1) → ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => x_sol (scaleDiskFamilyTotal D t) A hcard a) (Set.Ioo 0 (maxScale D)) :=
  fun t ht => analyticAt_clm_apply (oneAddR_inv_analyticOnNhd_Ioo D A t ht)
    (rhs_harm_analyticOnNhd_Ioo D A (extZeroSum A hcard a) t ht)

lemma bdryVal_analyticOnNhd_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (a : { j : Fin n // j ∈ A } → ℝ) {x : ℝ → DiskHilbert n A}
    (hx : AnalyticOnNhd ℝ x (Set.Ioo 0 (maxScale D))) (k : { j : Fin n // j ∈ A }) :
    AnalyticOnNhd ℝ (fun t : ℝ => bdryVal (scaleDiskFamilyTotal D t) A a (x t) k)
      (Set.Ioo 0 (maxScale D)) := by
  let b_fn : DiskIdx n A → ℂ := fun p =>
    if p.1.1 = k.1 then 0
    else starRingEnd ℂ ((1 / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
      ((D.radius p.1.1 : ℂ) / (D.center k.1 - D.center p.1.1)) ^ (p.2 + 1))
  have hb_mem : ∀ r : ℝ, 0 < r → r < maxScale D →
      Memℓp (fun p : DiskIdx n A => ((r ^ (p.2 + 1) : ℝ) : ℂ) * b_fn p) 2 := by
    intro r hr0 hrM
    rw [lp2_mem_iff_summable]
    have hq_lt : ∀ j : { i : Fin n // i ∈ A }, j.1 ≠ k.1 →
        (r * D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ 2 < 1 := by
      intro j hjk
      have hsep := maxScale_sep D hr0 hrM hjk.symm
      rw [dist_eq_norm] at hsep
      have hpos : 0 < ‖D.center k.1 - D.center j.1‖ := by linarith [mul_pos hr0 (D.radius_pos j.1), mul_pos hr0 (D.radius_pos k.1)]
      have hlt1 : r * D.radius j.1 / ‖D.center k.1 - D.center j.1‖ < 1 := by
        rw [div_lt_one hpos]; linarith [mul_pos hr0 (D.radius_pos k.1)]
      have hnn : 0 ≤ r * D.radius j.1 / ‖D.center k.1 - D.center j.1‖ := by
        exact div_nonneg (mul_nonneg hr0.le (D.radius_pos j.1).le) hpos.le
      nlinarith
    refine summable_diskIdx_of_fiber (fun _ => sq_nonneg _) fun j => ?_
    by_cases hjk : j.1 = k.1
    · simp only [b_fn, hjk, ↓reduceIte, mul_zero, norm_zero, sq]
      exact summable_zero
    · let q := (r * D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ 2
      have hsum_q : Summable (fun m : ℕ => q ^ (m + 1)) :=
        (summable_geometric_of_lt_one (sq_nonneg _) (hq_lt j hjk)).mul_right q
          |>.congr fun m => (pow_succ q m).symm
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun m => ?_) hsum_q
      have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (m + 1 : ℝ) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (m + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) m])
      simp only [b_fn, hjk, ↓reduceIte, norm_mul, starRingEnd_apply, norm_star, norm_div, norm_one,
        norm_pow, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0.le _),
        Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (D.radius_pos j.1).le]
      have h1 : r ^ (m + 1) * ((1 / Real.sqrt (m + 1 : ℝ)) * (D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ (m + 1)) ≤
          (r * D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ (m + 1) := by
        have hinv : 1 / Real.sqrt (m + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ hsq_ge1 (Real.sqrt_nonneg _)
        have hpow_eq : r ^ (m + 1) * (D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ (m + 1) =
            (r * D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ (m + 1) := by
          rw [← mul_pow]; congr 1; ring
        have hrad_nn : 0 ≤ (D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ (m + 1) :=
          pow_nonneg (div_nonneg (D.radius_pos j.1).le (norm_nonneg _)) _
        calc
          r ^ (m + 1) * ((1 / Real.sqrt (m + 1 : ℝ)) * (D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ (m + 1))
              ≤ r ^ (m + 1) * (1 * (D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ (m + 1)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hrad_nn) (pow_nonneg hr0.le _)
          _ = (r * D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ (m + 1) := by rw [one_mul, hpow_eq]
      have hterm_nn : 0 ≤ r ^ (m + 1) * ((1 / Real.sqrt (m + 1 : ℝ)) *
          (D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ (m + 1)) :=
        mul_nonneg (pow_nonneg hr0.le _) (mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
          (pow_nonneg (div_nonneg (D.radius_pos j.1).le (norm_nonneg _)) _))
      calc
        (r ^ (m + 1) * ((1 / Real.sqrt (m + 1 : ℝ)) * (D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ (m + 1))) ^ 2
            ≤ ((r * D.radius j.1 / ‖D.center k.1 - D.center j.1‖) ^ (m + 1)) ^ 2 :=
              pow_le_pow_left₀ hterm_nn h1 2
        _ = q ^ (m + 1) := by dsimp only [q]; rw [← pow_mul, mul_comm (m + 1) 2, pow_mul]
  let b_vec : ℝ → DiskHilbert n A := fun t =>
    if ht : 0 < t ∧ t < maxScale D then
      ⟨fun p => ((t ^ (p.2 + 1) : ℝ) : ℂ) * b_fn p, hb_mem t ht.1 ht.2⟩
    else 0
  have hb_an : AnalyticOnNhd ℝ b_vec (Set.Ioo 0 (maxScale D)) :=
    diskHilbert_pow_series_analytic b_fn (maxScale_pos D) hb_mem b_vec (Set.Ioo 0 (maxScale D))
      (fun t ht => by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]; exact ht.2)
      isOpen_Ioo (fun t ht p => by simp only [b_vec, ht.1, ht.2, and_self, ↓reduceDIte])
  intro t ht
  have hlog_an : AnalyticAt ℝ (fun s : ℝ => ∑ j : { i : Fin n // i ∈ A },
      if j.1 = k.1 then 0 else a j * Real.log (‖D.center k.1 - D.center j.1‖ / (s * D.radius j.1))) t := by
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ => ?_
    by_cases hjk : j.1 = k.1
    · simp only [hjk, ↓reduceIte]; exact analyticAt_const
    · simp only [hjk, ↓reduceIte]
      have hpos : 0 < ‖D.center k.1 - D.center j.1‖ / (t * D.radius j.1) := by
        have hsep := D.disjoint k.1 j.1 (Ne.symm hjk)
        rw [dist_eq_norm] at hsep
        exact div_pos (by linarith [D.radius_pos k.1, D.radius_pos j.1]) (mul_pos ht.1 (D.radius_pos j.1))
      have hdiv_an : AnalyticAt ℝ (fun s : ℝ => ‖D.center k.1 - D.center j.1‖ / (s * D.radius j.1)) t :=
        analyticAt_const.div (analyticAt_id.mul analyticAt_const) (mul_pos ht.1 (D.radius_pos j.1)).ne'
      exact analyticAt_const.mul (hdiv_an.log hpos)
  have hinner_an : AnalyticAt ℝ (fun s : ℝ => (⟪b_vec s, x s⟫_ℂ).re) t :=
    (Complex.reCLM.analyticAt _).comp (analyticAt_innerRBL (hb_an t ht) (hx t ht))
  refine (hlog_an.add hinner_an).congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  dsimp only [Pi.add_apply]
  rw [bdryVal]
  congr 1
  · refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hjk : j.1 = k.1
    · simp [hjk]
    · simp only [hjk, ↓reduceIte, scaleDiskFamilyTotal_center, scaleDiskFamilyTotal_radius D hs.1 hs.2]
  · congr 1
    rw [lp2_inner_eq_tsum']
    refine tsum_congr fun p => ?_
    simp only [b_vec, hs.1, hs.2, and_self, ↓reduceDIte]
    change starRingEnd ℂ (((s ^ (p.2 + 1) : ℝ) : ℂ) * b_fn p) * (x s) p = _
    by_cases hpk : p.1.1 = k.1
    · simp [b_fn, hpk]
    · simp only [b_fn, hpk, ↓reduceIte, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
        scaleDiskFamilyTotal_center, scaleDiskFamilyTotal_radius D hs.1 hs.2, Complex.ofReal_mul]
      rw [mul_div_assoc, mul_pow, Complex.ofReal_pow]
      ring

lemma M_bdry_analyticOnNhd_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (r c : Fin A.card) :
    AnalyticOnNhd ℝ (fun t : ℝ => M_bdry (scaleDiskFamilyTotal D t) A hcard r c)
      (Set.Ioo 0 (maxScale D)) := by
  by_cases hc : c.1 = 0
  · have hconst : (fun t : ℝ => M_bdry (scaleDiskFamilyTotal D t) A hcard r c) = fun _ => 1 := by
      funext t; simp [M_bdry, hc]
    rw [hconst]; exact analyticOnNhd_const
  · have heq : (fun t : ℝ => M_bdry (scaleDiskFamilyTotal D t) A hcard r c) =
        fun t => bdryVal (scaleDiskFamilyTotal D t) A
          (extZeroSum A hcard (Pi.single ⟨c.1 - 1, by omega⟩ 1))
          (x_sol (scaleDiskFamilyTotal D t) A hcard (Pi.single ⟨c.1 - 1, by omega⟩ 1))
          (diskEnumEquiv A r) := by
      funext t; simp [M_bdry, hc]
    rw [heq]
    exact bdryVal_analyticOnNhd_Ioo D A _ (x_sol_analyticOnNhd_Ioo D A hcard _) _

lemma omegaActiveA_analyticOnNhd_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k j : Fin (A.card - 1)) :
    AnalyticOnNhd ℝ (fun t : ℝ => omegaActiveA (scaleDiskFamilyTotal D t) A hcard k j)
      (Set.Ioo 0 (maxScale D)) := by
  intro t ht
  have heq : (fun s : ℝ => omegaActiveA (scaleDiskFamilyTotal D s) A hcard k j) =
      fun s => (M_bdry (scaleDiskFamilyTotal D s) A hcard)⁻¹ ⟨j.1 + 1, by omega⟩ ⟨k.1, by omega⟩ := by
    funext s
    simp only [omegaActiveA, omegaCoeffs, Matrix.mulVec, dotProduct]
    rw [Finset.sum_eq_single ⟨k.1, by omega⟩]
    · simp
    · intro b _ hne; simp [Pi.single_eq_of_ne hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  exact analyticAt_matrix_inv_entry
    (fun r c => M_bdry_analyticOnNhd_Ioo D A hcard r c t ht)
    (M_bdry_isUnit (scaleDiskFamilyTotal D t) A hcard) _ _

lemma omegaA_analyticOnNhd_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (j : { i : Fin n // i ∈ A }) :
    AnalyticOnNhd ℝ (fun t : ℝ => omegaA (scaleDiskFamilyTotal D t) A hcard k j)
      (Set.Ioo 0 (maxScale D)) := by
  rcases subtype_eq_activeSub_or_refSub A hcard j with ⟨r, rfl⟩ | rfl
  · have heq : (fun t : ℝ => omegaA (scaleDiskFamilyTotal D t) A hcard k (activeSub A hcard r)) =
        fun t => omegaActiveA (scaleDiskFamilyTotal D t) A hcard k r := by
      funext t; exact extZeroSum_active A hcard _ r
    rw [heq]; exact omegaActiveA_analyticOnNhd_Ioo D A hcard k r
  · have heq : (fun t : ℝ => omegaA (scaleDiskFamilyTotal D t) A hcard k (refSub A hcard)) =
        fun t => -∑ r : Fin (A.card - 1), omegaActiveA (scaleDiskFamilyTotal D t) A hcard k r := by
      funext t; exact extZeroSum_ref A hcard _
    rw [heq]
    intro t ht
    exact (Finset.analyticAt_fun_sum Finset.univ fun r _ => omegaActiveA_analyticOnNhd_Ioo D A hcard k r t ht).neg

lemma omegaX_analyticOnNhd_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    AnalyticOnNhd ℝ (fun t : ℝ => omegaX (scaleDiskFamilyTotal D t) A hcard k)
      (Set.Ioo 0 (maxScale D)) := by
  have hlin : ∀ (D' : DiskFamily n) (a : Fin (A.card - 1) → ℝ),
      x_sol D' A hcard a = ∑ r : Fin (A.card - 1), a r • x_sol D' A hcard (Pi.single r 1) := by
    intro D' a
    have ha : a = ∑ r : Fin (A.card - 1), a r • Pi.single r (1 : ℝ) := by
      funext i
      rw [Finset.sum_apply, Finset.sum_eq_single i]
      · simp
      · intro b _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
      · intro h; exact absurd (Finset.mem_univ _) h
    conv_lhs => rw [ha]
    induction (Finset.univ : Finset (Fin (A.card - 1))) using Finset.cons_induction with
    | empty => simp [x_sol_zero]
    | cons r s hrs ih =>
      rw [Finset.sum_cons, Finset.sum_cons, x_sol_add, x_sol_smul, ih]
  have heq : (fun t : ℝ => omegaX (scaleDiskFamilyTotal D t) A hcard k) =
      fun t => ∑ r : Fin (A.card - 1),
        omegaActiveA (scaleDiskFamilyTotal D t) A hcard k r •
          x_sol (scaleDiskFamilyTotal D t) A hcard (Pi.single r 1) := by
    funext t; exact hlin (scaleDiskFamilyTotal D t) (omegaActiveA (scaleDiskFamilyTotal D t) A hcard k)
  rw [heq]
  intro t ht
  refine Finset.analyticAt_fun_sum Finset.univ fun r _ => ?_
  exact (omegaActiveA_analyticOnNhd_Ioo D A hcard k r t ht).smul
    (x_sol_analyticOnNhd_Ioo D A hcard (Pi.single r 1) t ht)

lemma capMatrix_analyticOnNhd_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (i j : Fin (A.card - 1)) :
    AnalyticOnNhd ℝ (fun t : ℝ => capMatrix (scaleDiskFamilyTotal D t) A hcard i j)
      (Set.Ioo 0 (maxScale D)) := by
  have heq : (fun t : ℝ => capMatrix (scaleDiskFamilyTotal D t) A hcard i j) =
      fun t => -omegaA (scaleDiskFamilyTotal D t) A hcard j (activeSub A hcard i) := rfl
  rw [heq]
  intro t ht
  exact (omegaA_analyticOnNhd_Ioo D A hcard j (activeSub A hcard i) t ht).neg

lemma capMatrix_inv_analyticOnNhd_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (i j : Fin (A.card - 1)) :
    AnalyticOnNhd ℝ (fun t : ℝ => (capMatrix (scaleDiskFamilyTotal D t) A hcard)⁻¹ i j)
      (Set.Ioo 0 (maxScale D)) := fun t ht =>
  analyticAt_matrix_inv_entry
    (fun r c => capMatrix_analyticOnNhd_Ioo D A hcard r c t ht)
    (capMatrix_posDef (scaleDiskFamilyTotal D t) A hcard).isUnit i j

/-- **Real-Analyticity of the Period Matrix `T(t) = periodMatrix_hm (D_t) A hcard`** entrywise on
`Set.Ioo 0 (maxScale D)`. -/
theorem periodMatrix_hm_entry_analyticOnNhd_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (i j : Fin (A.card - 1)) :
    AnalyticOnNhd ℝ (fun t : ℝ => periodMatrix_hm (scaleDiskFamilyTotal D t) A hcard i j)
      (Set.Ioo 0 (maxScale D)) := fun t ht =>
  analyticAt_matrix_inv_entry
    (fun r c => (analyticAt_const.mul (capMatrix_analyticOnNhd_Ioo D A hcard r c t ht)))
    (by
      have hpos : ((Real.pi : ℝ) • capMatrix (scaleDiskFamilyTotal D t) A hcard).PosDef :=
        (capMatrix_posDef (scaleDiskFamilyTotal D t) A hcard).smul Real.pi_pos
      exact hpos.isUnit) i j

/-- **Real-Analyticity of the Period Matrix Entries on `Set.Ioc (0 : ℝ) 1`**. -/
theorem periodMatrix_hm_entry_analyticOnNhd_Ioc {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (i j : Fin (A.card - 1)) :
    AnalyticOnNhd ℝ (fun t : ℝ => periodMatrix_hm (scaleDiskFamilyTotal D t) A hcard i j)
      (Set.Ioc (0 : ℝ) 1) :=
  (periodMatrix_hm_entry_analyticOnNhd_Ioo D A hcard i j).mono (Ioc_zero_one_subset_Ioo_maxScale D)

/-- **Real-Analyticity of `t ↦ periodMatrix_hm (scaleDiskFamilyTotal D t) A hcard`** (as a
`Fin g → Fin g → ℝ`-valued function) on `Set.Ioc (0 : ℝ) 1`. -/
theorem periodMatrix_hm_analyticOnNhd_Ioc {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) :
    AnalyticOnNhd ℝ
      (fun (t : ℝ) (i j : Fin (A.card - 1)) =>
        periodMatrix_hm (scaleDiskFamilyTotal D t) A hcard i j)
      (Set.Ioc (0 : ℝ) 1) := by
  intro t ht
  exact AnalyticAt.pi fun i => AnalyticAt.pi fun j =>
    periodMatrix_hm_entry_analyticOnNhd_Ioc D A hcard i j t ht


/-- Off-diagonal boundary derivative test vector `u_off t : DiskHilbert n A` is real-analytic
on `Set.Ioo 0 (maxScale D)` and satisfies
`star ((u_off t) (i, l)) = √(l+1) * (t * r_i)^(l+1) / (z_j + t * r_j e^{iθ} - z_i)^(l+2)`
for `i.1 ≠ j` (and `0` for `i.1 = j`). -/
private lemma exists_offDiag_bdry_vec_analytic {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) (θ : ℝ) :
    ∃ u_off : ℝ → DiskHilbert n A,
      AnalyticOnNhd ℝ u_off (Set.Ioo 0 (maxScale D)) ∧
      ∀ {t : ℝ}, t ∈ Set.Ioo 0 (maxScale D) → ∀ p : DiskIdx n A,
        starRingEnd ℂ ((u_off t) p) =
          if p.1.1 = j then 0
          else ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) * ((t * D.radius p.1.1 : ℝ) : ℂ) ^ (p.2 + 1) /
            (D.center j + ((t * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center p.1.1) ^ (p.2 + 2) := by
  let u_off_fn : ℕ → DiskIdx n A → ℂ := fun N p =>
    if p.1.1 ≠ j ∧ p.2 + 1 ≤ N then
      starRingEnd ℂ (((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) * (-1 : ℂ) ^ (N - (p.2 + 1)) *
        (Nat.choose N (p.2 + 1) : ℂ) * ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) *
        ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I)) ^ (N - (p.2 + 1)) /
        (D.center j - D.center p.1.1) ^ (N + 1))
    else 0
  have hu_off_mem : ∀ N : ℕ, Memℓp (u_off_fn N) 2 := by
    intro N
    rw [lp2_mem_iff_summable]
    refine summable_of_ne_finset_zero
      (s := (Finset.univ : Finset { i : Fin n // i ∈ A }) ×ˢ Finset.range N) fun p hp => ?_
    have hge : ¬ (p.2 + 1 ≤ N) := fun hle =>
      hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩)
    simp only [u_off_fn, hge, and_false, ↓reduceIte, norm_zero, sq, mul_zero]
  let u_off_hom : ℕ → DiskHilbert n A := fun N => ⟨u_off_fn N, hu_off_mem N⟩
  have hu_off_bound : ∀ r : ℝ, 0 < r → r < maxScale D →
      ∃ C : ℝ, ∀ N : ℕ, ‖u_off_hom N‖ * r ^ N ≤ C := by
    intro r hr0 hrM
    let q_of : { i : Fin n // i ∈ A } → ℝ := fun i =>
      if i.1 = j then 0 else (r * D.radius i.1 + r * D.radius j) / ‖D.center j - D.center i.1‖
    have hq_bounds : ∀ i : { i : Fin n // i ∈ A }, 0 ≤ q_of i ∧ q_of i < 1 := by
      intro i
      by_cases hij : i.1 = j
      · simp [q_of, hij]
      · simp only [q_of, hij, ↓reduceIte]
        have hsep := maxScale_sep D hr0 hrM (Ne.symm hij)
        rw [dist_eq_norm] at hsep
        have hpos : 0 < ‖D.center j - D.center i.1‖ := by
          linarith [mul_pos hr0 (D.radius_pos i.1), mul_pos hr0 (D.radius_pos j)]
        have hnum_nn : 0 ≤ r * D.radius i.1 + r * D.radius j :=
          add_nonneg (mul_nonneg hr0.le (D.radius_pos i.1).le) (mul_nonneg hr0.le (D.radius_pos j).le)
        exact ⟨div_nonneg hnum_nn hpos.le, (div_lt_one hpos).mpr (by linarith)⟩
    let C : ℝ := ∑ i : { i : Fin n // i ∈ A },
      if i.1 = j then 0 else (1 / ‖D.center j - D.center i.1‖) * (1 - q_of i)⁻¹ ^ 2
    refine ⟨C, fun N => ?_⟩
    have hnorm_le_l1 : ‖u_off_hom N‖ ≤ ∑ i : { i : Fin n // i ∈ A }, ∑ l ∈ Finset.range N, ‖u_off_fn N (i, l)‖ := by
      have hsq : ‖u_off_hom N‖ ^ 2 ≤ (∑ i : { i : Fin n // i ∈ A }, ∑ l ∈ Finset.range N, ‖u_off_fn N (i, l)‖) ^ 2 := by
        rw [lp2_norm_sq_eq_tsum']
        have htsum_fin : (∑' p : DiskIdx n A, ‖u_off_fn N p‖ ^ 2) =
            ∑ i : { i : Fin n // i ∈ A }, ∑ l ∈ Finset.range N, ‖u_off_fn N (i, l)‖ ^ 2 := by
          rw [tsum_eq_sum (s := (Finset.univ : Finset { i : Fin n // i ∈ A }) ×ˢ Finset.range N) (fun p hp => ?_),
            Finset.sum_product]
          have hge : ¬ (p.2 + 1 ≤ N) := by
            intro hle
            exact hp (Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_range.mpr (by omega)⟩)
          simp only [u_off_fn, hge, and_false, ↓reduceIte, norm_zero, sq, mul_zero]
        rw [htsum_fin]
        have hsum_sq : ∀ {ι : Type} (S : Finset ι) (g : ι → ℝ),
            (∀ a ∈ S, 0 ≤ g a) → ∑ a ∈ S, g a ^ 2 ≤ (∑ a ∈ S, g a) ^ 2 := by
          intro ι S g hg
          induction S using Finset.cons_induction with
          | empty => simp
          | cons a s ha ih =>
            rw [Finset.sum_cons, Finset.sum_cons, add_sq]
            have h1 := ih (fun b hb => hg b (Finset.mem_cons_of_mem hb))
            have h2 : 0 ≤ 2 * g a * ∑ b ∈ s, g b :=
              mul_nonneg (mul_nonneg two_pos.le (hg a (Finset.mem_cons_self a s)))
                (Finset.sum_nonneg fun b hb => hg b (Finset.mem_cons_of_mem hb))
            linarith
        calc
          ∑ i : { i : Fin n // i ∈ A }, ∑ l ∈ Finset.range N, ‖u_off_fn N (i, l)‖ ^ 2
              ≤ ∑ i : { i : Fin n // i ∈ A }, (∑ l ∈ Finset.range N, ‖u_off_fn N (i, l)‖) ^ 2 :=
                Finset.sum_le_sum fun i _ => hsum_sq _ _ fun l _ => norm_nonneg _
          _ ≤ (∑ i : { i : Fin n // i ∈ A }, ∑ l ∈ Finset.range N, ‖u_off_fn N (i, l)‖) ^ 2 :=
                hsum_sq (S := Finset.univ) (g := fun i => ∑ l ∈ Finset.range N, ‖u_off_fn N (i, l)‖)
                  fun i _ => Finset.sum_nonneg fun l _ => norm_nonneg _
      have hnn : 0 ≤ ∑ i : { i : Fin n // i ∈ A }, ∑ l ∈ Finset.range N, ‖u_off_fn N (i, l)‖ :=
        Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _
      nlinarith [norm_nonneg (u_off_hom N)]
    calc
      ‖u_off_hom N‖ * r ^ N
          ≤ (∑ i : { i : Fin n // i ∈ A }, ∑ l ∈ Finset.range N, ‖u_off_fn N (i, l)‖) * r ^ N :=
            mul_le_mul_of_nonneg_right hnorm_le_l1 (pow_nonneg hr0.le N)
      _ = ∑ i : { i : Fin n // i ∈ A }, (∑ l ∈ Finset.range N, ‖u_off_fn N (i, l)‖ * r ^ N) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => Finset.sum_mul ..
      _ ≤ C := by
            refine Finset.sum_le_sum fun i _ => ?_
            by_cases hij : i.1 = j
            · simp only [hij, ↓reduceIte]
              have h0 : ∀ l ∈ Finset.range N, ‖u_off_fn N (i, l)‖ * r ^ N = 0 := fun l _ => by
                simp [u_off_fn, hij]
              rw [Finset.sum_eq_zero h0]
            · simp only [hij, ↓reduceIte]
              have hsep := maxScale_sep D hr0 hrM (Ne.symm hij)
              rw [dist_eq_norm] at hsep
              have hdn_pos : 0 < ‖D.center j - D.center i.1‖ := by
                linarith [mul_pos hr0 (D.radius_pos i.1), mul_pos hr0 (D.radius_pos j)]
              have hterm : ∀ l ∈ Finset.range N,
                  ‖u_off_fn N (i, l)‖ * r ^ N ≤
                    ((N : ℝ) / ‖D.center j - D.center i.1‖ ^ (N + 1)) *
                      ((Nat.choose N (l + 1) : ℝ) * (r * D.radius i.1) ^ (l + 1) *
                        (r * D.radius j) ^ (N - (l + 1))) := by
                intro l hl
                have hleN : l + 1 ≤ N := Finset.mem_range.mp hl
                have hsq_le_N : Real.sqrt (l + 1 : ℝ) ≤ (N : ℝ) := by
                  have h1 : (l + 1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hleN
                  have hge1 : (1 : ℝ) ≤ l + 1 := by linarith [Nat.cast_nonneg (α := ℝ) l]
                  have h2 : Real.sqrt (l + 1 : ℝ) ≤ l + 1 := by
                    calc Real.sqrt (l + 1 : ℝ) ≤ Real.sqrt ((l + 1 : ℝ) ^ 2) := Real.sqrt_le_sqrt (by nlinarith)
                      _ = l + 1 := Real.sqrt_sq (by positivity)
                  linarith
                simp only [u_off_fn, hij, hleN, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
                  starRingEnd_apply, norm_star, norm_div, norm_mul, norm_pow, Complex.norm_real,
                  Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_neg, norm_one, one_pow, mul_one,
                  Complex.norm_natCast, Real.norm_of_nonneg (D.radius_pos _).le,
                  Complex.norm_exp_ofReal_mul_I]
                have hpow_r : r ^ N = r ^ (l + 1) * r ^ (N - (l + 1)) := by
                  rw [← pow_add, Nat.add_sub_of_le hleN]
                rw [hpow_r, mul_pow, mul_pow]
                have hrew :
                    Real.sqrt (l + 1 : ℝ) * (Nat.choose N (l + 1) : ℝ) * D.radius i.1 ^ (l + 1) *
                      D.radius j ^ (N - (l + 1)) / ‖D.center j - D.center i.1‖ ^ (N + 1) *
                      (r ^ (l + 1) * r ^ (N - (l + 1))) =
                    (Real.sqrt (l + 1 : ℝ) / ‖D.center j - D.center i.1‖ ^ (N + 1)) *
                      ((Nat.choose N (l + 1) : ℝ) * (r ^ (l + 1) * D.radius i.1 ^ (l + 1)) *
                        (r ^ (N - (l + 1)) * D.radius j ^ (N - (l + 1)))) := by ring
                rw [hrew]
                have hrhs_nn : 0 ≤ (Nat.choose N (l + 1) : ℝ) * (r ^ (l + 1) * D.radius i.1 ^ (l + 1)) *
                    (r ^ (N - (l + 1)) * D.radius j ^ (N - (l + 1))) :=
                  mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
                    (mul_nonneg (pow_nonneg hr0.le _) (pow_nonneg (D.radius_pos i.1).le _)))
                    (mul_nonneg (pow_nonneg hr0.le _) (pow_nonneg (D.radius_pos j).le _))
                exact mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hsq_le_N (pow_nonneg hdn_pos.le _)) hrhs_nn
              have hbinom : ∑ l ∈ Finset.range N,
                  ((Nat.choose N (l + 1) : ℝ) * (r * D.radius i.1) ^ (l + 1) *
                    (r * D.radius j) ^ (N - (l + 1))) ≤ (r * D.radius i.1 + r * D.radius j) ^ N := by
                rw [add_pow]
                have hrew := Finset.sum_range_succ'
                  (fun m => (r * D.radius i.1) ^ m * (r * D.radius j) ^ (N - m) * (Nat.choose N m : ℝ)) N
                rw [hrew]
                have h0_nn : 0 ≤ (r * D.radius i.1) ^ 0 * (r * D.radius j) ^ (N - 0) * (Nat.choose N 0 : ℝ) :=
                  mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hr0.le (D.radius_pos i.1).le) _)
                    (pow_nonneg (mul_nonneg hr0.le (D.radius_pos j).le) _)) (Nat.cast_nonneg _)
                have hsum_eq : ∑ l ∈ Finset.range N,
                    (Nat.choose N (l + 1) : ℝ) * (r * D.radius i.1) ^ (l + 1) * (r * D.radius j) ^ (N - (l + 1)) =
                    ∑ l ∈ Finset.range N,
                      (r * D.radius i.1) ^ (l + 1) * (r * D.radius j) ^ (N - (l + 1)) * (Nat.choose N (l + 1) : ℝ) :=
                  Finset.sum_congr rfl fun l _ => by ring
                linarith
              have hNq : (N : ℝ) * q_of i ^ N ≤ (1 - q_of i)⁻¹ ^ 2 := by
                have hsum_s := summable_succ_mul_pow_le (hq_bounds i).1 (hq_bounds i).2
                have hterm_le : (N + 1 : ℝ) * q_of i ^ N ≤ ∑' m : ℕ, (m + 1 : ℝ) * q_of i ^ m :=
                  Summable.le_tsum hsum_s.1 N fun m _ => mul_nonneg (by positivity) (pow_nonneg (hq_bounds i).1 m)
                have hN_le : (N : ℝ) * q_of i ^ N ≤ (N + 1 : ℝ) * q_of i ^ N :=
                  mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg (hq_bounds i).1 N)
                exact (hN_le.trans hterm_le).trans hsum_s.2
              calc
                ∑ l ∈ Finset.range N, ‖u_off_fn N (i, l)‖ * r ^ N
                    ≤ ∑ l ∈ Finset.range N,
                        ((N : ℝ) / ‖D.center j - D.center i.1‖ ^ (N + 1)) *
                          ((Nat.choose N (l + 1) : ℝ) * (r * D.radius i.1) ^ (l + 1) *
                            (r * D.radius j) ^ (N - (l + 1))) :=
                      Finset.sum_le_sum hterm
                _ = ((N : ℝ) / ‖D.center j - D.center i.1‖ ^ (N + 1)) *
                      ∑ l ∈ Finset.range N,
                        ((Nat.choose N (l + 1) : ℝ) * (r * D.radius i.1) ^ (l + 1) *
                          (r * D.radius j) ^ (N - (l + 1))) := (Finset.mul_sum ..).symm
                _ ≤ ((N : ℝ) / ‖D.center j - D.center i.1‖ ^ (N + 1)) *
                      (r * D.radius i.1 + r * D.radius j) ^ N :=
                      mul_le_mul_of_nonneg_left hbinom (by positivity)
                _ = (1 / ‖D.center j - D.center i.1‖) * ((N : ℝ) * q_of i ^ N) := by
                      simp only [q_of, hij, ↓reduceIte, pow_succ, div_pow]
                      field_simp [hdn_pos.ne']
                _ ≤ (1 / ‖D.center j - D.center i.1‖) * (1 - q_of i)⁻¹ ^ 2 :=
                      mul_le_mul_of_nonneg_left hNq (by positivity)
  refine ⟨fun t => ∑' N : ℕ, t ^ N • u_off_hom N, fun t ht =>
    analyticOnNhd_tsum_pow_smul u_off_hom (maxScale_pos D) hu_off_bound t
      (by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]; exact ht.2),
    fun {t} ht p => ?_⟩
  let r : ℝ := (t + maxScale D) / 2
  have hr0 : 0 < r := by dsimp only [r]; linarith [ht.1, ht.2]
  have hrM : r < maxScale D := by dsimp only [r]; linarith [ht.2]
  have ht_lt_r : t < r := by dsimp only [r]; linarith [ht.2]
  obtain ⟨C, hC⟩ := hu_off_bound r hr0 hrM
  have hsum_t : Summable (fun N : ℕ => t ^ N • u_off_hom N) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun N => ?_)
      ((summable_geometric_of_lt_one (div_nonneg ht.1.le hr0.le) ((div_lt_one hr0).mpr ht_lt_r)).mul_left C))
    rw [norm_smul, norm_pow, Real.norm_of_nonneg ht.1.le, div_pow]
    have h1 : t ^ N * ‖u_off_hom N‖ = (‖u_off_hom N‖ * r ^ N) * (t ^ N / r ^ N) := by
      field_simp [hr0.ne']
    rw [h1]; exact mul_le_mul_of_nonneg_right (hC N) (div_nonneg (pow_nonneg ht.1.le N) (pow_nonneg hr0.le N))
  have hev := (evalCoordCLM A p).map_tsum hsum_t
  change (∑' N : ℕ, t ^ N • u_off_hom N) p = ∑' N : ℕ, ((t ^ N : ℝ) : ℂ) * u_off_fn N p at hev
  rw [hev, conj_tsum]
  by_cases hpj : p.1.1 = j
  · simp only [hpj, ↓reduceIte]
    have h0 : ∀ N : ℕ, starRingEnd ℂ (((t ^ N : ℝ) : ℂ) * u_off_fn N p) = 0 := fun N => by
      simp [u_off_fn, hpj]
    simp_rw [h0, tsum_zero]
  · simp only [hpj, ↓reduceIte]
    have hsep := maxScale_sep D ht.1 ht.2 (Ne.symm hpj)
    rw [dist_eq_norm] at hsep
    have hdn_pos : 0 < ‖D.center j - D.center p.1.1‖ := by
      linarith [mul_pos ht.1 (D.radius_pos p.1.1), mul_pos ht.1 (D.radius_pos j)]
    have hdn_ne : D.center j - D.center p.1.1 ≠ 0 := norm_ne_zero_iff.mp hdn_pos.ne'
    let w : ℂ := ((t * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) / (D.center j - D.center p.1.1)
    have hw_lt : ‖w‖ < 1 := by
      simp only [w, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos ht.1 (D.radius_pos j)).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [div_lt_one hdn_pos]; linarith [mul_pos ht.1 (D.radius_pos p.1.1)]
    have hhas := (hasSum_one_div_one_add_pow (p.2 + 1) hw_lt).mul_left
      (((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) * ((t * D.radius p.1.1 : ℝ) : ℂ) ^ (p.2 + 1) /
        (D.center j - D.center p.1.1) ^ (p.2 + 2))
    have hsum_val :
        ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) * ((t * D.radius p.1.1 : ℝ) : ℂ) ^ (p.2 + 1) /
          (D.center j - D.center p.1.1) ^ (p.2 + 2) * (1 / (1 + w) ^ (p.2 + 1 + 1)) =
        ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) * ((t * D.radius p.1.1 : ℝ) : ℂ) ^ (p.2 + 1) /
          (D.center j + ((t * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center p.1.1) ^ (p.2 + 2) := by
      have h1 : (D.center j - D.center p.1.1) * (1 + w) =
          D.center j + ((t * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center p.1.1 := by
        dsimp only [w]; field_simp [hdn_ne]; ring
      have hpow : (D.center j - D.center p.1.1) ^ (p.2 + 2) * (1 + w) ^ (p.2 + 2) =
          (D.center j + ((t * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center p.1.1) ^ (p.2 + 2) := by
        rw [← mul_pow, h1]
      rw [show p.2 + 1 + 1 = p.2 + 2 by omega, mul_one_div, div_div, hpow]
    rw [hsum_val] at hhas
    have hsum_ev : Summable (fun N : ℕ => starRingEnd ℂ (((t ^ N : ℝ) : ℂ) * u_off_fn N p)) := by
      have h1 := hsum_t.map (evalCoordCLM A p) (evalCoordCLM A p).continuous
      exact h1.map Complex.conjCLE Complex.conjCLE.continuous
    rw [← hsum_ev.sum_add_tsum_nat_add (p.2 + 1)]
    have hfin0 : ∑ N ∈ Finset.range (p.2 + 1), starRingEnd ℂ (((t ^ N : ℝ) : ℂ) * u_off_fn N p) = 0 :=
      Finset.sum_eq_zero fun N hN => by
        have hnot : ¬ (p.2 + 1 ≤ N) := not_le.mpr (Finset.mem_range.mp hN)
        simp only [u_off_fn, hnot, and_false, ↓reduceIte, mul_zero, map_zero]
    rw [hfin0, zero_add]
    refine (hhas.congr_fun fun k => ?_).tsum_eq
    have hle : p.2 + 1 ≤ k + (p.2 + 1) := Nat.le_add_left _ _
    have hsub : k + (p.2 + 1) - (p.2 + 1) = k := Nat.add_sub_cancel_right k (p.2 + 1)
    have hch : Nat.choose (k + (p.2 + 1)) (p.2 + 1) = Nat.choose (p.2 + 1 + k) k := by
      rw [Nat.add_comm k (p.2 + 1), ← Nat.choose_symm_add]
    simp only [u_off_fn, hpj, hle, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
      map_mul, Complex.conj_ofReal, starRingEnd_self_apply, hsub, hch, w, Complex.ofReal_mul]
    rw [mul_pow, mul_pow, div_pow, Complex.ofReal_pow, pow_add (t : ℂ) k (p.2 + 1),
      show k + (p.2 + 1) + 1 = (p.2 + 2) + k by omega, pow_add (D.center j - D.center p.1.1)]
    field_simp [hdn_ne]
    ring


/-- **Real-Analyticity of `t ↦ wVec_hm (scaleDiskFamilyTotal D t) A hcard j θ` on `Set.Ioc (0 : ℝ) 1`**
for every boundary circle `j ∈ A` and angle `θ : ℝ`. -/
theorem wVec_hm_analyticOnNhd_Ioc {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {j : Fin n} (_hj : j ∈ A) (θ : ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => wVec_hm (scaleDiskFamilyTotal D t) A hcard j θ)
      (Set.Ioc (0 : ℝ) 1) := by
  let ρ : ℝ := (1 + Real.sqrt (maxScale D)) / 2
  have hsqrt_gt1 : 1 < Real.sqrt (maxScale D) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (one_lt_maxScale D)
  have hρ1 : 1 < ρ := by dsimp only [ρ]; linarith
  have hρ0 : 0 < ρ := by linarith
  have hρ_lt_sqrt : ρ < Real.sqrt (maxScale D) := by dsimp only [ρ]; linarith
  have hρ_sq : ρ * ρ < maxScale D := by
    calc ρ * ρ < Real.sqrt (maxScale D) * Real.sqrt (maxScale D) :=
          mul_lt_mul'' hρ_lt_sqrt hρ_lt_sqrt hρ0.le hρ0.le
      _ = maxScale D := Real.mul_self_sqrt (maxScale_pos D).le
  have hρ_lt_M : ρ < maxScale D := by nlinarith
  have hIoo_sub : Set.Ioo (0 : ℝ) ρ ⊆ Set.Ioo 0 (maxScale D) := fun s hs =>
    ⟨hs.1, lt_trans hs.2 hρ_lt_M⟩
  have hIoo_mul : ∀ s ∈ Set.Ioo (0 : ℝ) ρ, ρ * s ∈ Set.Ioo 0 (maxScale D) := fun s hs =>
    ⟨mul_pos hρ0 hs.1, lt_trans (mul_lt_mul_of_pos_left hs.2 hρ0) hρ_sq⟩
  have hIoc_sub : Set.Ioc (0 : ℝ) 1 ⊆ Set.Ioo 0 ρ := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 hρ1⟩
  let scaledOmegaX : Fin (A.card - 1) → ℝ → DiskHilbert n A := fun m t =>
    (∑ r : Fin (A.card - 1), omegaActiveA (scaleDiskFamilyTotal D t) A hcard m r •
      rhs_harm (scaleDiskFamilyTotal D (ρ * t)) A (extZeroSum A hcard (Pi.single r 1))) -
    R_op (scaleDiskFamilyTotal D (ρ * t)) A
      (diagScaleInvOp A ρ hρ1.le (omegaX (scaleDiskFamilyTotal D t) A hcard m))
  have hscaled_an : ∀ m : Fin (A.card - 1), AnalyticOnNhd ℝ (scaledOmegaX m) (Set.Ioo 0 ρ) := by
    intro m t ht
    have ht_M := hIoo_sub ht
    have hρt_M := hIoo_mul t ht
    have hmul_an : AnalyticAt ℝ (fun s : ℝ => ρ * s) t := analyticAt_const.mul analyticAt_id
    have h1 : AnalyticAt ℝ (fun s : ℝ => ∑ r : Fin (A.card - 1),
        omegaActiveA (scaleDiskFamilyTotal D s) A hcard m r •
          rhs_harm (scaleDiskFamilyTotal D (ρ * s)) A (extZeroSum A hcard (Pi.single r 1))) t := by
      refine Finset.analyticAt_fun_sum Finset.univ fun r _ => ?_
      exact (omegaActiveA_analyticOnNhd_Ioo D A hcard m r t ht_M).smul
        ((rhs_harm_analyticOnNhd_Ioo D A (extZeroSum A hcard (Pi.single r 1)) (ρ * t) hρt_M).comp hmul_an)
    have hR_comp : AnalyticAt ℝ (fun s : ℝ => R_op (scaleDiskFamilyTotal D (ρ * s)) A) t :=
      (R_op_analyticOnNhd_Ioo D A (ρ * t) hρt_M).comp hmul_an
    have hdiag_an : AnalyticAt ℝ (fun s : ℝ =>
        diagScaleInvOp A ρ hρ1.le (omegaX (scaleDiskFamilyTotal D s) A hcard m)) t :=
      ((diagScaleInvOp A ρ hρ1.le).analyticAt _).comp (omegaX_analyticOnNhd_Ioo D A hcard m t ht_M)
    exact h1.sub (analyticAt_clm_apply hR_comp hdiag_an)
  have hscaled_eq : ∀ (m : Fin (A.card - 1)) {t : ℝ}, t ∈ Set.Ioo 0 ρ → ∀ p : DiskIdx n A,
      (scaledOmegaX m t) p =
        ((ρ ^ (p.2 + 1) : ℝ) : ℂ) * (omegaX (scaleDiskFamilyTotal D t) A hcard m) p := by
    intro m t ht p
    have ht_M := hIoo_sub ht
    have hρt_M := hIoo_mul t ht
    have hsep_t : ∀ i k : Fin n, i ≠ k →
        ρ * ((scaleDiskFamilyTotal D t).radius i + (scaleDiskFamilyTotal D t).radius k) <
          dist ((scaleDiskFamilyTotal D t).center i) ((scaleDiskFamilyTotal D t).center k) := by
      intro i k hik
      rw [scaleDiskFamilyTotal_center, scaleDiskFamilyTotal_radius D ht_M.1 ht_M.2,
        scaleDiskFamilyTotal_radius D ht_M.1 ht_M.2]
      have := maxScale_sep D hρt_M.1 hρt_M.2 hik
      linarith
    have hdil_eq : dilateDiskFamily (scaleDiskFamilyTotal D t) ρ hρ0 hsep_t =
        scaleDiskFamilyTotal D (ρ * t) := by
      rw [scaleDiskFamilyTotal_eq_dilate D hρt_M.1 hρt_M.2]
      refine DiskFamily.ext' (by simp [dilateDiskFamily, scaleDiskFamilyTotal_center]) ?_
      funext i
      simp only [dilateDiskFamily, scaleDiskFamilyTotal_radius D ht_M.1 ht_M.2]
      ring
    have hsol := solution_scaled_eq (scaleDiskFamilyTotal D t) A
      (omegaX_eq (scaleDiskFamilyTotal D t) A hcard m) hρ1 hsep_t p
    rw [hdil_eq] at hsol
    rw [hsol]
    have hrhs_lin : rhs_harm (scaleDiskFamilyTotal D (ρ * t)) A (omegaA (scaleDiskFamilyTotal D t) A hcard m) =
        ∑ r : Fin (A.card - 1), omegaActiveA (scaleDiskFamilyTotal D t) A hcard m r •
          rhs_harm (scaleDiskFamilyTotal D (ρ * t)) A (extZeroSum A hcard (Pi.single r 1)) := by
      have ha : omegaActiveA (scaleDiskFamilyTotal D t) A hcard m =
          ∑ r : Fin (A.card - 1), omegaActiveA (scaleDiskFamilyTotal D t) A hcard m r • Pi.single r (1 : ℝ) := by
        funext i
        rw [Finset.sum_apply, Finset.sum_eq_single i]
        · simp
        · intro b _ hne; simp [Pi.single_eq_of_ne (Ne.symm hne)]
        · intro h; exact absurd (Finset.mem_univ _) h
      change rhs_harm (scaleDiskFamilyTotal D (ρ * t)) A
        (extZeroSum A hcard (omegaActiveA (scaleDiskFamilyTotal D t) A hcard m)) = _
      conv_lhs => rw [ha]
      induction (Finset.univ : Finset (Fin (A.card - 1))) using Finset.cons_induction with
      | empty => simp [extZeroSum_zero, rhs_harm_zero]
      | cons r s hrs ih =>
        rw [Finset.sum_cons, Finset.sum_cons, extZeroSum_add, extZeroSum_smul,
          rhs_harm_add, rhs_harm_smul, ih]
    dsimp only [scaledOmegaX]; rw [← hrhs_lin]
  let u_diag_fn : DiskIdx n A → ℂ := fun p =>
    if p.1.1 = j then
      starRingEnd ℂ (((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) * ((ρ⁻¹ ^ (p.2 + 1) : ℝ) : ℂ) *
        Complex.exp (-((p.2 + 2 : ℕ) : ℂ) * (θ : ℂ) * I))
    else 0
  have hu_diag_mem : Memℓp u_diag_fn 2 := by
    rw [lp2_mem_iff_summable]
    have hq_lt : ρ⁻¹ ^ 2 < 1 := by
      have h1 : 0 < ρ⁻¹ := inv_pos.mpr hρ0
      have h2 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ1
      nlinarith
    refine summable_diskIdx_of_fiber (fun _ => sq_nonneg _) fun i => ?_
    by_cases hij : i.1 = j
    · have hsum := ((summable_succ_mul_pow_le (sq_nonneg ρ⁻¹) hq_lt).1.mul_right (ρ⁻¹ ^ 2)).congr
        fun l => by rw [mul_assoc, ← pow_succ]
      refine hsum.congr fun l => ?_
      simp only [u_diag_fn, hij, ↓reduceIte, starRingEnd_apply, norm_star, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ0.le) _)]
      have hexp : ‖Complex.exp (-((l + 2 : ℕ) : ℂ) * (θ : ℂ) * I)‖ = 1 := by
        have hrew : -((l + 2 : ℕ) : ℂ) * (θ : ℂ) * I = ((-((l + 2 : ℕ) : ℝ) * θ : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [hrew, Complex.norm_exp_ofReal_mul_I]
      rw [hexp, mul_one, mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm 2 (l + 1), pow_mul]
    · simp only [u_diag_fn, hij, ↓reduceIte, norm_zero, sq, zero_mul]
      exact summable_zero
  let u_diag : DiskHilbert n A := ⟨u_diag_fn, hu_diag_mem⟩
  obtain ⟨u_off, hu_off_an, hu_off_apply⟩ := exists_offDiag_bdry_vec_analytic D A j θ
  have heta_bdry_an : ∀ m : Fin (A.card - 1),
      AnalyticOnNhd ℝ
        (fun t : ℝ => etaForm (scaleDiskFamilyTotal D t) A hcard m
          (radialPoint (scaleDiskFamilyTotal D t) j θ 0))
        (Set.Ioo 0 ρ) := by
    intro m t ht
    have ht_M := hIoo_sub ht
    have hlog_an : AnalyticAt ℝ (fun s : ℝ => ∑ i : { i : Fin n // i ∈ A },
        (omegaA (scaleDiskFamilyTotal D s) A hcard m i : ℂ) /
          (D.center j + ((s * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center i.1)) t := by
      refine Finset.analyticAt_fun_sum Finset.univ fun i _ => ?_
      have hnum : AnalyticAt ℝ (fun s : ℝ => (omegaA (scaleDiskFamilyTotal D s) A hcard m i : ℂ)) t :=
        (Complex.ofRealCLM.analyticAt _).comp (omegaA_analyticOnNhd_Ioo D A hcard m i t ht_M)
      have hden : AnalyticAt ℝ (fun s : ℝ =>
          D.center j + ((s * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center i.1) t := by
        have hs_c : AnalyticAt ℝ (fun s : ℝ => (s : ℂ)) t := Complex.ofRealCLM.analyticAt t
        have hrew : (fun s : ℝ => D.center j + ((s * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center i.1) =
            fun s : ℝ => D.center j + ((s : ℂ) * (D.radius j : ℂ)) * Complex.exp ((θ : ℂ) * I) - D.center i.1 := by
          funext s; simp [Complex.ofReal_mul]
        rw [hrew]
        exact (analyticAt_const.add ((hs_c.mul analyticAt_const).mul analyticAt_const)).sub analyticAt_const
      have hden_ne : D.center j + ((t * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center i.1 ≠ 0 := by
        by_cases hij : i.1 = j
        · rw [hij, add_sub_cancel_left]
          exact mul_ne_zero (by exact_mod_cast (mul_pos ht.1 (D.radius_pos j)).ne') (Complex.exp_ne_zero _)
        · have hsep := maxScale_sep D ht_M.1 ht_M.2 (Ne.symm hij)
          rw [dist_eq_norm] at hsep
          intro h0
          have h1 : ‖D.center j - D.center i.1‖ = t * D.radius j := by
            have heq : D.center j - D.center i.1 = -(((t * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
              linear_combination h0
            rw [heq, norm_neg, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (mul_pos ht.1 (D.radius_pos j)).le,
              Complex.norm_exp_ofReal_mul_I, mul_one]
          linarith [mul_pos ht.1 (D.radius_pos i.1)]
      exact hnum.div hden hden_ne
    have hdiag_an : AnalyticAt ℝ (fun s : ℝ =>
        ((s * D.radius j : ℝ) : ℂ)⁻¹ * ⟪u_diag, scaledOmegaX m s⟫_ℂ) t := by
      have hinv : AnalyticAt ℝ (fun s : ℝ => ((s * D.radius j : ℝ) : ℂ)⁻¹) t := by
        have h1 : AnalyticAt ℝ (fun s : ℝ => (s : ℂ) * (D.radius j : ℂ)) t :=
          (Complex.ofRealCLM.analyticAt t).mul analyticAt_const
        have hrew : (fun s : ℝ => ((s * D.radius j : ℝ) : ℂ)⁻¹) =
            fun s : ℝ => ((s : ℂ) * (D.radius j : ℂ))⁻¹ := by funext s; simp [Complex.ofReal_mul]
        rw [hrew]
        exact h1.inv (mul_ne_zero (by exact_mod_cast ht.1.ne') (by exact_mod_cast (D.radius_pos j).ne'))
      exact hinv.mul (analyticAt_innerRBL analyticAt_const (hscaled_an m t ht))
    have hoff_an : AnalyticAt ℝ (fun s : ℝ =>
        ⟪u_off s, omegaX (scaleDiskFamilyTotal D s) A hcard m⟫_ℂ) t :=
      analyticAt_innerRBL (hu_off_an t ht_M) (omegaX_analyticOnNhd_Ioo D A hcard m t ht_M)
    refine ((analyticAt_const (v := Complex.I)).mul (hlog_an.sub (hdiag_an.add hoff_an))).congr ?_
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    have hs_M := hIoo_sub hs
    have hrad : radialPoint (scaleDiskFamilyTotal D s) j θ 0 =
        D.center j + ((s * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) := by
      simp [radialPoint, scaleDiskFamilyTotal_center, scaleDiskFamilyTotal_radius D hs_M.1 hs_M.2]
    dsimp only [Pi.mul_apply, Pi.sub_apply, Pi.add_apply]
    rw [etaForm, hrad]
    congr 1; congr 1
    · refine Finset.sum_congr rfl fun i _ => by rw [scaleDiskFamilyTotal_center]
    · rw [lp2_inner_eq_tsum', lp2_inner_eq_tsum', ← tsum_mul_left]
      have hsum_d : Summable (fun p : DiskIdx n A =>
          ((s * D.radius j : ℝ) : ℂ)⁻¹ * (starRingEnd ℂ (u_diag p) * (scaledOmegaX m s) p)) := by
        have h1 : Summable (fun p : DiskIdx n A => starRingEnd ℂ (u_diag p) * (scaledOmegaX m s) p) :=
          Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
            (fun p => by
              rw [norm_mul, starRingEnd_apply, norm_star]
              have := sq_nonneg (‖u_diag p‖ - ‖(scaledOmegaX m s) p‖); nlinarith)
            (((lp2_summable_norm_sq' u_diag).add (lp2_summable_norm_sq' (scaledOmegaX m s))).mul_left (1 / 2 : ℝ)))
        exact h1.mul_left _
      have hsum_o : Summable (fun p : DiskIdx n A =>
          starRingEnd ℂ ((u_off s) p) * omegaX (scaleDiskFamilyTotal D s) A hcard m p) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
          (fun p => by
            rw [norm_mul, starRingEnd_apply, norm_star]
            have := sq_nonneg (‖(u_off s) p‖ - ‖omegaX (scaleDiskFamilyTotal D s) A hcard m p‖); nlinarith)
          (((lp2_summable_norm_sq' (u_off s)).add
            (lp2_summable_norm_sq' (omegaX (scaleDiskFamilyTotal D s) A hcard m))).mul_left (1 / 2 : ℝ)))
      rw [← hsum_d.tsum_add hsum_o]
      refine tsum_congr fun p => ?_
      rw [hu_off_apply hs_M p, hscaled_eq m hs p, scaleDiskFamilyTotal_center,
        scaleDiskFamilyTotal_radius D hs_M.1 hs_M.2]
      by_cases hpj : p.1.1 = j
      · simp only [u_diag, u_diag_fn, hpj, ↓reduceIte, zero_mul, add_zero, starRingEnd_self_apply,
          add_sub_cancel_left]
        have hsr_ne : ((s * D.radius j : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (mul_pos hs.1 (D.radius_pos j)).ne'
        have hsq_ne : ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < p.2 + 1)).ne'
        have hsq_sq : ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) =
            ((p.2 + 1 : ℝ) : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ p.2 + 1)
        have hρ_inv : ((ρ⁻¹ ^ (p.2 + 1) : ℝ) : ℂ) * ((ρ ^ (p.2 + 1) : ℝ) : ℂ) = 1 := by
          exact_mod_cast by rw [← mul_pow, inv_mul_cancel₀ hρ0.ne', one_pow]
        have hexp_inv : Complex.exp (-((p.2 + 2 : ℕ) : ℂ) * (θ : ℂ) * I) =
            (Complex.exp ((θ : ℂ) * I) ^ (p.2 + 2))⁻¹ := by
          rw [← Complex.exp_nat_mul, ← Complex.exp_neg]; congr 1; ring
        rw [mul_pow, hexp_inv, show p.2 + 2 = (p.2 + 1) + 1 by omega, pow_succ ((s * D.radius j : ℝ) : ℂ)]
        have hexp_ne : Complex.exp ((θ : ℂ) * I) ^ (p.2 + 1 + 1) ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
        calc
          ((s * D.radius j : ℝ) : ℂ)⁻¹ *
              (((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) * ((ρ⁻¹ ^ (p.2 + 1) : ℝ) : ℂ) *
                (Complex.exp ((θ : ℂ) * I) ^ (p.2 + 1 + 1))⁻¹ *
                (((ρ ^ (p.2 + 1) : ℝ) : ℂ) * omegaX (scaleDiskFamilyTotal D s) A hcard m p))
              = (((ρ⁻¹ ^ (p.2 + 1) : ℝ) : ℂ) * ((ρ ^ (p.2 + 1) : ℝ) : ℂ)) *
                  (((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) * omegaX (scaleDiskFamilyTotal D s) A hcard m p *
                    (((s * D.radius j : ℝ) : ℂ)⁻¹ * (Complex.exp ((θ : ℂ) * I) ^ (p.2 + 1 + 1))⁻¹)) := by ring
          _ = ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) * omegaX (scaleDiskFamilyTotal D s) A hcard m p *
                (((s * D.radius j : ℝ) : ℂ)⁻¹ * (Complex.exp ((θ : ℂ) * I) ^ (p.2 + 1 + 1))⁻¹) := by
                rw [hρ_inv, one_mul]
          _ = ((p.2 + 1 : ℝ) : ℂ) * (omegaX (scaleDiskFamilyTotal D s) A hcard m p /
                ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) * ((s * D.radius j : ℝ) : ℂ) ^ (p.2 + 1) /
                (((s * D.radius j : ℝ) : ℂ) ^ (p.2 + 1) * ((s * D.radius j : ℝ) : ℂ) *
                  Complex.exp ((θ : ℂ) * I) ^ (p.2 + 1 + 1)) := by
                rw [← hsq_sq]
                field_simp [hsr_ne, hsq_ne, hexp_ne]
      · simp only [u_diag, u_diag_fn, hpj, ↓reduceIte, map_zero, zero_mul, mul_zero, zero_add]
        have hsq_ne : ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < p.2 + 1)).ne'
        have hsq_sq : ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) * ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ) =
            ((p.2 + 1 : ℝ) : ℂ) := by
          exact_mod_cast Real.mul_self_sqrt (by positivity : (0 : ℝ) ≤ p.2 + 1)
        rw [← hsq_sq]
        field_simp [hsq_ne]
  intro t ht
  have ht_oo := hIoc_sub ht
  have ht_M := hIoo_sub ht_oo
  refine AnalyticAt.pi fun k => ?_
  have heq : (fun s : ℝ => wVec_hm (scaleDiskFamilyTotal D s) A hcard j θ k) =
      fun s => ((((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∑ m : Fin (A.card - 1),
        (((capMatrix (scaleDiskFamilyTotal D s) A hcard)⁻¹ k m : ℝ) : ℂ) *
          etaForm (scaleDiskFamilyTotal D s) A hcard m (radialPoint (scaleDiskFamilyTotal D s) j θ 0)) *
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).re := rfl
  rw [heq]
  have hinner : AnalyticAt ℝ (fun s : ℝ =>
      (((2 * Real.pi : ℝ)⁻¹ : ℂ) * ∑ m : Fin (A.card - 1),
        (((capMatrix (scaleDiskFamilyTotal D s) A hcard)⁻¹ k m : ℝ) : ℂ) *
          etaForm (scaleDiskFamilyTotal D s) A hcard m (radialPoint (scaleDiskFamilyTotal D s) j θ 0)) *
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) t := by
    refine (analyticAt_const.mul ?_).mul analyticAt_const
    refine Finset.analyticAt_fun_sum Finset.univ fun m _ => ?_
    exact ((Complex.ofRealCLM.analyticAt _).comp
      (capMatrix_inv_analyticOnNhd_Ioo D A hcard k m t ht_M)).mul (heta_bdry_an m t ht_oo)
  exact (Complex.reCLM.analyticAt _).comp hinner

/-- **Real-Analyticity of `t ↦ eVec_hm_along_path (scaleDiskFamilyTotal D t) A hcard γ R` on
`Set.Ioc (0 : ℝ) 1`** for any fixed piecewise-linear path `γ` in `(D.unionSet A)ᶜ` from `w` to `R`. -/
theorem eVec_hm_along_path_analyticOnNhd_Ioc {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {w : ℂ} {R : ℝ} {γ : List ℂ}
    (hγ : IsPLChainIn (D.unionSet A)ᶜ w (R : ℂ) γ) :
    AnalyticOnNhd ℝ (fun t : ℝ => eVec_hm_along_path (scaleDiskFamilyTotal D t) A hcard γ R)
      (Set.Ioc (0 : ℝ) 1) := by
  obtain ⟨δ, hδ, hγ_m⟩ := exists_margin_of_isPLChainIn D A hγ
  have hw_m : ∀ j ∈ A, D.radius j + δ < dist w (D.center j) := by
    cases hγ_m with
    | single ha => exact ha
    | cons hseg _ =>
      have h0 := hseg 0 (Set.left_mem_Icc.mpr zero_le_one)
      simpa using h0
  let R_sum : ℝ := 1 + ∑ j : Fin n, D.radius j
  have hR_sum_pos : 0 < R_sum := by
    have hnn : 0 ≤ ∑ j : Fin n, D.radius j := Finset.sum_nonneg fun j _ => (D.radius_pos j).le
    linarith
  let t_γ : ℝ := min (maxScale D) (1 + δ / R_sum)
  have ht_γ_gt1 : 1 < t_γ := lt_min (one_lt_maxScale D) (by linarith [div_pos hδ hR_sum_pos])
  have ht_γ_pos : 0 < t_γ := lt_trans zero_lt_one ht_γ_gt1
  have ht_γ_le : t_γ ≤ maxScale D := min_le_left _ _
  have hrad_lt : ∀ {t : ℝ}, 0 < t → t < t_γ → ∀ j : Fin n, t * D.radius j < D.radius j + δ := by
    intro t ht0 htt j
    have ht_le : t < 1 + δ / R_sum := lt_of_lt_of_le htt (min_le_right _ _)
    have hr_le : D.radius j ≤ R_sum := by
      have h1 := Finset.single_le_sum (f := D.radius) (fun i _ => (D.radius_pos i).le) (Finset.mem_univ j)
      linarith
    have hmul : (δ / R_sum) * D.radius j ≤ δ := by
      calc (δ / R_sum) * D.radius j ≤ (δ / R_sum) * R_sum :=
            mul_le_mul_of_nonneg_left hr_le (div_nonneg hδ.le hR_sum_pos.le)
        _ = δ := div_mul_cancel₀ δ hR_sum_pos.ne'
    have h1 : t * D.radius j < (1 + δ / R_sum) * D.radius j :=
      mul_lt_mul_of_pos_right ht_le (D.radius_pos j)
    linarith
  have hγ_t : ∀ {t : ℝ}, t ∈ Set.Ioo 0 t_γ →
      IsPLChainIn ((scaleDiskFamilyTotal D t).unionSet A)ᶜ w (R : ℂ) γ := by
    intro t ht
    have ht_M : t < maxScale D := lt_of_lt_of_le ht.2 ht_γ_le
    refine hγ_m.mono (V := ((scaleDiskFamilyTotal D t).unionSet A)ᶜ) fun z hz hmem => ?_
    simp only [DiskFamily.unionSet, Set.mem_iUnion] at hmem
    obtain ⟨j, hj, hdisk⟩ := hmem
    rw [DiskFamily.disk, mem_closedBall, scaleDiskFamilyTotal_center,
      scaleDiskFamilyTotal_radius D ht.1 ht_M] at hdisk
    linarith [hz j hj, hrad_lt ht.1 ht.2 j]
  -- Power series vector `psi_w` on `Set.Ioo 0 t_γ` representing `laurentPart D_t (omegaX D_t m) w`
  let psi_fn : DiskIdx n A → ℂ := fun p =>
    starRingEnd ℂ ((1 / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
      ((D.radius p.1.1 : ℂ) / (w - D.center p.1.1)) ^ (p.2 + 1))
  have hpsi_mem : ∀ r : ℝ, 0 < r → r < t_γ →
      Memℓp (fun p : DiskIdx n A => ((r ^ (p.2 + 1) : ℝ) : ℂ) * psi_fn p) 2 := by
    intro r hr0 hrt
    rw [lp2_mem_iff_summable]
    refine summable_diskIdx_of_fiber (fun _ => sq_nonneg _) fun j => ?_
    have hdist_gt : r * D.radius j.1 < ‖w - D.center j.1‖ := by
      rw [← dist_eq_norm]; linarith [hw_m j.1 j.2, hrad_lt hr0 hrt j.1]
    have hdn_pos : 0 < ‖w - D.center j.1‖ := lt_trans (mul_pos hr0 (D.radius_pos j.1)) hdist_gt
    let q : ℝ := (r * D.radius j.1 / ‖w - D.center j.1‖) ^ 2
    have hq_lt1 : q < 1 := by
      have h1 : 0 < r * D.radius j.1 / ‖w - D.center j.1‖ := div_pos (mul_pos hr0 (D.radius_pos j.1)) hdn_pos
      have h2 : r * D.radius j.1 / ‖w - D.center j.1‖ < 1 := (div_lt_one hdn_pos).mpr hdist_gt
      dsimp only [q]; nlinarith
    have hsum_q : Summable (fun l : ℕ => q ^ (l + 1)) :=
      (summable_geometric_of_lt_one (sq_nonneg _) hq_lt1).mul_right q
        |>.congr fun l => (pow_succ q l).symm
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun l => ?_) hsum_q
    have hsq_ge1 : (1 : ℝ) ≤ Real.sqrt (l + 1 : ℝ) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (l + 1 : ℝ) := Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) l])
    simp only [psi_fn, norm_mul, starRingEnd_apply, norm_star, norm_div, norm_one, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hr0.le _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (D.radius_pos j.1).le]
    have h1 : r ^ (l + 1) * ((1 / Real.sqrt (l + 1 : ℝ)) * (D.radius j.1 / ‖w - D.center j.1‖) ^ (l + 1)) ≤
        (r * D.radius j.1 / ‖w - D.center j.1‖) ^ (l + 1) := by
      have hinv : 1 / Real.sqrt (l + 1 : ℝ) ≤ 1 := div_le_one_of_le₀ hsq_ge1 (Real.sqrt_nonneg _)
      have hpow_eq : r ^ (l + 1) * (D.radius j.1 / ‖w - D.center j.1‖) ^ (l + 1) =
          (r * D.radius j.1 / ‖w - D.center j.1‖) ^ (l + 1) := by
        rw [← mul_pow]; congr 1; ring
      have hrad_nn : 0 ≤ (D.radius j.1 / ‖w - D.center j.1‖) ^ (l + 1) :=
        pow_nonneg (div_nonneg (D.radius_pos j.1).le (norm_nonneg _)) _
      calc
        r ^ (l + 1) * ((1 / Real.sqrt (l + 1 : ℝ)) * (D.radius j.1 / ‖w - D.center j.1‖) ^ (l + 1))
            ≤ r ^ (l + 1) * (1 * (D.radius j.1 / ‖w - D.center j.1‖) ^ (l + 1)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv hrad_nn) (pow_nonneg hr0.le _)
        _ = (r * D.radius j.1 / ‖w - D.center j.1‖) ^ (l + 1) := by rw [one_mul, hpow_eq]
    have hterm_nn : 0 ≤ r ^ (l + 1) * ((1 / Real.sqrt (l + 1 : ℝ)) *
        (D.radius j.1 / ‖w - D.center j.1‖) ^ (l + 1)) :=
      mul_nonneg (pow_nonneg hr0.le _) (mul_nonneg (div_nonneg zero_le_one (Real.sqrt_nonneg _))
        (pow_nonneg (div_nonneg (D.radius_pos j.1).le (norm_nonneg _)) _))
    calc
      (r ^ (l + 1) * ((1 / Real.sqrt (l + 1 : ℝ)) * (D.radius j.1 / ‖w - D.center j.1‖) ^ (l + 1))) ^ 2
          ≤ ((r * D.radius j.1 / ‖w - D.center j.1‖) ^ (l + 1)) ^ 2 := pow_le_pow_left₀ hterm_nn h1 2
      _ = q ^ (l + 1) := by dsimp only [q]; rw [← pow_mul, mul_comm (l + 1) 2, pow_mul]
  let psi_w : ℝ → DiskHilbert n A := fun t =>
    if ht : 0 < t ∧ t < t_γ then
      ⟨fun p => ((t ^ (p.2 + 1) : ℝ) : ℂ) * psi_fn p, hpsi_mem t ht.1 ht.2⟩
    else 0
  have hpsi_an : AnalyticOnNhd ℝ psi_w (Set.Ioo 0 t_γ) :=
    diskHilbert_pow_series_analytic psi_fn ht_γ_pos hpsi_mem psi_w (Set.Ioo 0 t_γ)
      (fun t ht => by rw [Metric.mem_ball, dist_zero_right, Real.norm_of_nonneg ht.1.le]; exact ht.2)
      isOpen_Ioo (fun t ht p => by simp only [psi_w, ht.1, ht.2, and_self, ↓reduceDIte])
  have hlaur_w_eq : ∀ {t : ℝ}, t ∈ Set.Ioo 0 t_γ → ∀ m : Fin (A.card - 1),
      laurentPart (scaleDiskFamilyTotal D t) A (omegaX (scaleDiskFamilyTotal D t) A hcard m) w =
        ⟪psi_w t, omegaX (scaleDiskFamilyTotal D t) A hcard m⟫_ℂ := by
    intro t ht m
    have ht_M : t < maxScale D := lt_of_lt_of_le ht.2 ht_γ_le
    rw [laurentPart, lp2_inner_eq_tsum']
    refine tsum_congr fun p => ?_
    simp only [psi_w, ht.1, ht.2, and_self, ↓reduceDIte, scaleDiskFamilyTotal_center,
      scaleDiskFamilyTotal_radius D ht.1 ht_M]
    change _ = starRingEnd ℂ (((t ^ (p.2 + 1) : ℝ) : ℂ) * psi_fn p) * omegaX (scaleDiskFamilyTotal D t) A hcard m p
    simp only [psi_fn, map_mul, Complex.conj_ofReal, starRingEnd_self_apply, Complex.ofReal_mul]
    rw [mul_div_assoc, mul_pow, Complex.ofReal_pow]
    ring
  intro t ht
  have ht_γ_mem : t ∈ Set.Ioo 0 t_γ := ⟨ht.1, lt_of_le_of_lt ht.2 ht_γ_gt1⟩
  have ht_M : t ∈ Set.Ioo 0 (maxScale D) := ⟨ht.1, lt_of_lt_of_le ht_γ_mem.2 ht_γ_le⟩
  refine AnalyticAt.pi fun k => ?_
  have hform_an : AnalyticAt ℝ (fun s : ℝ =>
      2 * ((((2 * Real.pi : ℝ)⁻¹ : ℂ)) * ∑ m : Fin (A.card - 1),
        (((capMatrix (scaleDiskFamilyTotal D s) A hcard)⁻¹ k m : ℝ) : ℂ) *
          (Complex.I *
            (∑ j : { i : Fin n // i ∈ A }, (omegaA (scaleDiskFamilyTotal D s) A hcard m j : ℂ) *
              (plIntegral (fun z : ℂ => (z - D.center j.1)⁻¹) γ - Complex.log (1 - D.center j.1 / (R : ℂ))) -
            ⟪psi_w s, omegaX (scaleDiskFamilyTotal D s) A hcard m⟫_ℂ))).re) t := by
    refine analyticAt_const.mul ((Complex.reCLM.analyticAt _).comp (analyticAt_const.mul ?_))
    refine Finset.analyticAt_fun_sum Finset.univ fun m _ => ?_
    refine ((Complex.ofRealCLM.analyticAt _).comp
      (capMatrix_inv_analyticOnNhd_Ioo D A hcard k m t ht_M)).mul (analyticAt_const.mul ?_)
    have hlog_sum : AnalyticAt ℝ (fun s : ℝ =>
        ∑ j : { i : Fin n // i ∈ A }, (omegaA (scaleDiskFamilyTotal D s) A hcard m j : ℂ) *
          (plIntegral (fun z : ℂ => (z - D.center j.1)⁻¹) γ - Complex.log (1 - D.center j.1 / (R : ℂ)))) t :=
      Finset.analyticAt_fun_sum Finset.univ fun j _ =>
        ((Complex.ofRealCLM.analyticAt _).comp (omegaA_analyticOnNhd_Ioo D A hcard m j t ht_M)).mul analyticAt_const
    exact hlog_sum.sub (analyticAt_innerRBL (hpsi_an t ht_γ_mem) (omegaX_analyticOnNhd_Ioo D A hcard m t ht_M))
  refine hform_an.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht_γ_mem] with s hs
  rw [eVec_hm_along_path_eq_explicit (scaleDiskFamilyTotal D s) A hcard (hγ_t hs) k]
  simp_rw [scaleDiskFamilyTotal_center, hlaur_w_eq hs]

end RealAnalyticityInScale
end

end AnalyticCapacitySubadditivity
