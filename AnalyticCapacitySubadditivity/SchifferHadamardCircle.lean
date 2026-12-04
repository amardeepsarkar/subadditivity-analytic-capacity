import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.DiskOperator
import AnalyticCapacitySubadditivity.HilbertHardyLaurent
import AnalyticCapacitySubadditivity.SchurAndWronskian
import AnalyticCapacitySubadditivity.HilbertHadamardBridge

/-!
# Schiffer–Hadamard Radial Variation Formula on Arbitrary Circle Domains

This module unconditionally proves **Proposition 4.1** (the Schiffer–Hadamard radial variation
formula for the Szegő–Garabedian interior defect `Ψ_Ω(w)`) on arbitrary `n`-disk circle domains
from first principles in Mathlib4, with ZERO `sorry`, ZERO `admit`, and ZERO `axiom`.
-/

open Complex Metric Set Filter Topology
open scoped Real ENNReal InnerProductSpace BigOperators

namespace AnalyticCapacitySubadditivity

noncomputable section

/-!
## Section 0: Local `ℓ²`, Conjugation, Skew-Symmetry, and Decay Helpers
-/

private lemma two_toReal_pos_sh : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by
  norm_num

private lemma lp2_memLp_iff_sh {ι : Type*} {f : ι → ℂ} :
    Memℓp f 2 ↔ Summable (fun i : ι => ‖f i‖ ^ 2) := by
  rw [memℓp_gen_iff two_toReal_pos_sh]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma lp2_mem_iff_sh {ι : Type*} {f : ι → ℂ} :
    f ∈ lp (fun _ : ι => ℂ) 2 ↔ Summable (fun i : ι => ‖f i‖ ^ 2) :=
  lp2_memLp_iff_sh

private lemma lp2_norm_sq_eq_tsum_sh {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum two_toReal_pos_sh x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma lp2_summable_norm_sq_sh {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    Summable (fun i : ι => ‖x i‖ ^ 2) :=
  lp2_memLp_iff_sh.mp x.2

private lemma lp2_inner_eq_tsum_sh {ι : Type*} (x y : lp (fun _ : ι => ℂ) 2) :
    ⟪x, y⟫_ℂ = ∑' i : ι, starRingEnd ℂ (x i) * y i := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  simp [mul_comm]

private lemma lp2_summable_mul_sh {ι : Type*} (x y : lp (fun _ : ι => ℂ) 2) :
    Summable (fun i : ι => ‖x i * y i‖) := by
  have hsum : Summable (fun i : ι => (‖x i‖ ^ 2 + ‖y i‖ ^ 2) / 2) :=
    ((lp2_summable_norm_sq_sh x).add (lp2_summable_norm_sq_sh y)).div_const 2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) hsum
  rw [norm_mul]
  nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]

private lemma lp2Conj_lp2Conj {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    lp2Conj (lp2Conj x) = x := by
  ext i
  simp [lp2Conj_apply]

private lemma lp2_inner_conj_right_comm {ι : Type*} (x y : lp (fun _ : ι => ℂ) 2) :
    ⟪x, lp2Conj y⟫_ℂ = ⟪y, lp2Conj x⟫_ℂ := by
  rw [lp2_inner_eq_tsum_sh, lp2_inner_eq_tsum_sh]
  refine tsum_congr fun i => ?_
  simp only [lp2Conj_apply]
  ring

private lemma lp2_inner_conj_conj {ι : Type*} (x y : lp (fun _ : ι => ℂ) 2) :
    ⟪lp2Conj x, lp2Conj y⟫_ℂ = ⟪y, x⟫_ℂ := by
  rw [lp2_inner_eq_tsum_sh, lp2_inner_eq_tsum_sh]
  refine tsum_congr fun i => ?_
  simp only [lp2Conj_apply, RingHomCompTriple.comp_apply, RingHom.id_apply]
  ring

private lemma B_op_selfAdj {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x y : DiskHilbert n A) :
    ⟪x, B_op D A y⟫_ℂ = ⟪B_op D A x, y⟫_ℂ := by
  simp only [B_op_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    inner_add_right, inner_add_left, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_left]

private lemma K_op_conj_K_eq_neg_conj_adj {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) :
    K_op D A (lp2Conj (K_op D A x)) = -lp2Conj ((K_op D A).adjoint (K_op D A x)) := by
  have h := K_op_adjoint_eq_neg_conj D A (K_op D A x)
  ext p
  have hp := congr_arg (fun z : DiskHilbert n A => starRingEnd ℂ (z p)) h
  simp only [lp.coeFn_neg, Pi.neg_apply, lp2Conj_apply, map_neg,
    RingHomCompTriple.comp_apply, RingHom.id_apply] at hp ⊢
  linear_combination hp

/-- Universal skew-symmetry pairing: `⟪B x, conj(K y)⟫ = -⟪B y, conj(K x)⟫` for ALL `x, y`. -/
private lemma inner_B_op_conj_K_skew {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x y : DiskHilbert n A) :
    ⟪B_op D A x, lp2Conj (K_op D A y)⟫_ℂ = -⟪B_op D A y, lp2Conj (K_op D A x)⟫_ℂ := by
  have h1 : ⟪x, lp2Conj (K_op D A y)⟫_ℂ = -⟪y, lp2Conj (K_op D A x)⟫_ℂ := by
    calc
      ⟪x, lp2Conj (K_op D A y)⟫_ℂ
          = ⟪K_op D A y, lp2Conj x⟫_ℂ := lp2_inner_conj_right_comm x (K_op D A y)
      _ = ⟪y, (K_op D A).adjoint (lp2Conj x)⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_right (K_op D A) y (lp2Conj x)).symm
      _ = ⟪y, -lp2Conj (K_op D A (lp2Conj (lp2Conj x)))⟫_ℂ := by
            rw [K_op_adjoint_eq_neg_conj]
      _ = -⟪y, lp2Conj (K_op D A x)⟫_ℂ := by
            rw [lp2Conj_lp2Conj, inner_neg_right]
  have h2 : ⟪(K_op D A).adjoint (K_op D A x), lp2Conj (K_op D A y)⟫_ℂ =
      -⟪(K_op D A).adjoint (K_op D A y), lp2Conj (K_op D A x)⟫_ℂ := by
    calc
      ⟪(K_op D A).adjoint (K_op D A x), lp2Conj (K_op D A y)⟫_ℂ
          = ⟪K_op D A x, K_op D A (lp2Conj (K_op D A y))⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left (K_op D A) (lp2Conj (K_op D A y)) (K_op D A x)
      _ = ⟪K_op D A x, -lp2Conj ((K_op D A).adjoint (K_op D A y))⟫_ℂ := by
            rw [K_op_conj_K_eq_neg_conj_adj]
      _ = -⟪K_op D A x, lp2Conj ((K_op D A).adjoint (K_op D A y))⟫_ℂ := inner_neg_right _ _
      _ = -⟪(K_op D A).adjoint (K_op D A y), lp2Conj (K_op D A x)⟫_ℂ := by
            rw [lp2_inner_conj_right_comm]
  simp only [B_op_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    inner_add_left, h1, h2]
  ring

private lemma summable_prod_of_fintype_nonneg_sh {F β : Type*} [Fintype F]
    {f : F × β → ℝ} (hf_nn : ∀ p, 0 ≤ f p)
    (hfib : ∀ a : F, Summable (fun b : β => f (a, b))) :
    Summable f ∧ (∑' p : F × β, f p) = ∑ a : F, ∑' b : β, f (a, b) := by
  classical
  have hbound : ∀ s : Finset (F × β), ∑ p ∈ s, f p ≤ ∑ a : F, ∑' b : β, f (a, b) := by
    intro s
    let t : Finset β := s.image Prod.snd
    have hsub : s ⊆ Finset.univ ×ˢ t := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_univ p.1, Finset.mem_image_of_mem Prod.snd hp⟩
    calc
      ∑ p ∈ s, f p ≤ ∑ p ∈ Finset.univ ×ˢ t, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf_nn p)
      _ = ∑ a : F, ∑ b ∈ t, f (a, b) := Finset.sum_product _ _ _
      _ ≤ ∑ a : F, ∑' b : β, f (a, b) :=
        Finset.sum_le_sum fun a _ => (hfib a).sum_le_tsum t (fun b _ => hf_nn (a, b))
  have hsum : Summable f := summable_of_sum_le hf_nn hbound
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod, tsum_fintype]

private lemma exp_decay_norm_le_sh {n : ℕ} {A : Finset (Fin n)} {lam : ℝ} (hlam : 1 < lam)
    {c : DiskIdx n A → ℂ}
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : DiskIdx n A, ‖c p‖ ≤ C * lam ^ (-((p.2 : ℝ) + 1 / 2)) := by
  let x : DiskHilbert n A := ⟨_, hc⟩
  refine ⟨‖x‖, norm_nonneg x, fun p => ?_⟩
  have hlam_pos : 0 < lam := by linarith
  have hpow_pos : 0 < lam ^ ((p.2 : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hlam_pos _
  have hle : ‖x p‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x p
  have hxp : ‖x p‖ = lam ^ ((p.2 : ℝ) + 1 / 2) * ‖c p‖ := by
    change ‖((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_pos.le]
  rw [hxp] at hle
  rw [Real.rpow_neg hlam_pos.le, ← div_eq_mul_inv]
  exact (le_div_iff₀ hpow_pos).mpr (by linarith)

private lemma exp_decay_fiber_l1_sh {n : ℕ} {A : Finset (Fin n)} {lam : ℝ} (hlam : 1 < lam)
    {c : DiskIdx n A → ℂ}
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2)
    (j : { j : Fin n // j ∈ A }) :
    Summable (fun k : ℕ => ‖c (j, k)‖) := by
  obtain ⟨C, hC0, hC⟩ := exp_decay_norm_le_sh hlam hc
  have hlam_pos : 0 < lam := by linarith
  have hq0 : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam_pos.le
  have hq1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left (C * lam ^ (-(1 / 2 : ℝ))))
  have hk := hC (j, k)
  have hrpow : lam ^ (-((k : ℝ) + 1 / 2)) = lam ^ (-(1 / 2 : ℝ)) * (lam⁻¹) ^ k := by
    have hlamk : lam ^ (-(k : ℝ)) = (lam⁻¹) ^ k := by
      rw [Real.rpow_neg hlam_pos.le, Real.rpow_natCast, inv_pow]
    rw [show -((k : ℝ) + 1 / 2) = -(1 / 2 : ℝ) + -(k : ℝ) by ring,
      Real.rpow_add hlam_pos, hlamk]
  rw [hrpow] at hk
  linarith

private lemma mul_rpow_le_const_mul_rpow_sh {b lam α : ℝ}
    (hb : 1 < b) (hbl : b < lam) (_hα : 0 ≤ α) :
    α * b ^ α ≤ (1 / Real.log (lam / b)) * lam ^ α := by
  have hb0 : 0 < b := by linarith
  have hq1 : 1 < lam / b := (one_lt_div hb0).mpr hbl
  have hlog_pos : 0 < Real.log (lam / b) := Real.log_pos hq1
  have hexp : 1 + α * Real.log (lam / b) ≤ Real.exp (α * Real.log (lam / b)) := by
    have := Real.add_one_le_exp (α * Real.log (lam / b))
    linarith
  have hlin : α * Real.log (lam / b) ≤ (lam / b) ^ α := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < lam / b), mul_comm (Real.log (lam / b)) α]
    linarith
  have hdiv : α ≤ (1 / Real.log (lam / b)) * (lam / b) ^ α := by
    rw [one_div, ← div_eq_inv_mul]
    exact (le_div_iff₀ hlog_pos).mpr hlin
  have hmul := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hb0.le α)
  rw [mul_assoc, ← Real.mul_rpow (by positivity : 0 ≤ lam / b) hb0.le,
    div_mul_cancel₀ _ hb0.ne'] at hmul
  exact hmul

private lemma sq_mul_rpow_le_const_mul_rpow_sh {b lam α : ℝ}
    (hb : 1 < b) (hbl : b < lam) (hα : 0 ≤ α) :
    α ^ 2 * b ^ α ≤ (4 / (Real.log (lam / b)) ^ 2) * lam ^ α := by
  have hb0 : 0 < b := by linarith
  have hq1 : 1 < lam / b := (one_lt_div hb0).mpr hbl
  have hlog_pos : 0 < Real.log (lam / b) := Real.log_pos hq1
  set t : ℝ := α * Real.log (lam / b)
  have ht0 : 0 ≤ t := mul_nonneg hα hlog_pos.le
  have hhalf : 1 + t / 2 ≤ Real.exp (t / 2) := by
    have := Real.add_one_le_exp (t / 2)
    linarith
  have hsq_half : (t / 2) ^ 2 ≤ Real.exp t := by
    have h1 : t / 2 ≤ Real.exp (t / 2) := by linarith
    have h2 : (t / 2) ^ 2 ≤ (Real.exp (t / 2)) ^ 2 :=
      pow_le_pow_left₀ (by linarith) h1 2
    have h3 : (Real.exp (t / 2)) ^ 2 = Real.exp t := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    linarith
  have hexp_eq : Real.exp t = (lam / b) ^ α := by
    rw [Real.rpow_def_of_pos (by linarith : 0 < lam / b)]
    congr 1; dsimp [t]; ring
  have ht2 : α ^ 2 * (Real.log (lam / b)) ^ 2 ≤ 4 * (lam / b) ^ α := by
    rw [hexp_eq] at hsq_half
    have : t ^ 2 = α ^ 2 * (Real.log (lam / b)) ^ 2 := by dsimp [t]; ring
    linarith
  have hdiv : α ^ 2 ≤ (4 / (Real.log (lam / b)) ^ 2) * (lam / b) ^ α := by
    have hpos : 0 < (Real.log (lam / b)) ^ 2 := sq_pos_of_pos hlog_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos]
    linarith
  have hmul := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hb0.le α)
  rw [mul_assoc, ← Real.mul_rpow (by positivity : 0 ≤ lam / b) hb0.le,
    div_mul_cancel₀ _ hb0.ne'] at hmul
  exact hmul

private lemma exp_decay_fiber_moment_l1_sh {n : ℕ} {A : Finset (Fin n)} {lam : ℝ} (hlam : 1 < lam)
    {c : DiskIdx n A → ℂ}
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2)
    (j : { j : Fin n // j ∈ A }) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c (j, k)‖) := by
  obtain ⟨C, hC0, hC⟩ := exp_decay_norm_le_sh hlam hc
  let b : ℝ := (1 + lam) / 2
  have hb1 : 1 < b := by dsimp [b]; linarith
  have hbl : b < lam := by dsimp [b]; linarith
  have hb0 : 0 < b := by linarith
  have hlam0 : 0 < lam := by linarith
  have hgeom : Summable (fun k : ℕ => (b⁻¹) ^ k) :=
    summable_geometric_of_lt_one (inv_nonneg.mpr hb0.le) (inv_lt_one_of_one_lt₀ hb1)
  let M : ℝ := C * (1 / Real.log (lam / b)) * lam ^ (1 / 2 : ℝ) * b⁻¹
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hgeom.mul_left M)
  have h1 := hC (j, k)
  have h2 := mul_rpow_le_const_mul_rpow_sh hb1 hbl (α := (k : ℝ) + 1) (by positivity)
  have h3 : ((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2)) ≤
      (1 / Real.log (lam / b)) * lam ^ (1 / 2 : ℝ) * b⁻¹ * (b⁻¹) ^ k := by
    have hdiv : ((k : ℝ) + 1) ≤ (1 / Real.log (lam / b)) * lam ^ ((k : ℝ) + 1) * b ^ (-((k : ℝ) + 1)) := by
      have hbpos : 0 < b ^ ((k : ℝ) + 1) := Real.rpow_pos_of_pos hb0 _
      rw [Real.rpow_neg hb0.le, ← div_eq_mul_inv]
      exact (le_div_iff₀ hbpos).mpr h2
    have hmul := mul_le_mul_of_nonneg_right hdiv (Real.rpow_nonneg hlam0.le (-((k : ℝ) + 1 / 2)))
    have hlam_comb : lam ^ ((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2)) = lam ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hlam0]; congr 1; ring
    have hb_comb : b ^ (-((k : ℝ) + 1)) = b⁻¹ * (b⁻¹) ^ k := by
      rw [show -((k : ℝ) + 1) = (-1 : ℝ) + -(k : ℝ) by ring, Real.rpow_add hb0,
        Real.rpow_neg_one, Real.rpow_neg hb0.le, Real.rpow_natCast, inv_pow]
    calc
      ((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2))
          ≤ (1 / Real.log (lam / b)) * lam ^ ((k : ℝ) + 1) * b ^ (-((k : ℝ) + 1)) *
              lam ^ (-((k : ℝ) + 1 / 2)) := hmul
      _ = (1 / Real.log (lam / b)) * (lam ^ ((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2))) *
              b ^ (-((k : ℝ) + 1)) := by ring
      _ = (1 / Real.log (lam / b)) * lam ^ (1 / 2 : ℝ) * b⁻¹ * (b⁻¹) ^ k := by
            rw [hlam_comb, hb_comb]; ring
  calc
    ((k : ℝ) + 1) * ‖c (j, k)‖
        ≤ ((k : ℝ) + 1) * (C * lam ^ (-((k : ℝ) + 1 / 2))) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = C * (((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2))) := by ring
    _ ≤ C * ((1 / Real.log (lam / b)) * lam ^ (1 / 2 : ℝ) * b⁻¹ * (b⁻¹) ^ k) :=
          mul_le_mul_of_nonneg_left h3 hC0
    _ = M * (b⁻¹) ^ k := by dsimp [M]; ring

/-- Any exponentially decaying sequence `c` defines a holomorphic Laurent series on `scaledDomain`. -/
private lemma laurent_series_differentiableOn_scaled_sh {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) {lam : ℝ} (hlam : 1 < lam) {c : DiskIdx n A → ℂ}
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' p : DiskIdx n A, phi_entry D A z p * c p)
      (scaledDomain D A lam) := by
  obtain ⟨C, hC0, hC⟩ := exp_decay_norm_le_sh hlam hc
  have hlam_pos : 0 < lam := by linarith
  have hopen : IsOpen (scaledDomain D A lam) := isOpen_scaledDomain D A lam
  have hloc : SummableLocallyUniformlyOn
      (fun p : DiskIdx n A => fun z : ℂ => phi_entry D A z p * c p)
      (scaledDomain D A lam) := by
    refine SummableLocallyUniformlyOn_of_locally_bounded hopen fun K hK_sub hK_comp => ?_
    by_cases hKne : K.Nonempty
    · have hex : ∀ j : { j : Fin n // j ∈ A },
          ∃ m : ℝ, D.radius j.1 / lam < m ∧ ∀ z ∈ K, m ≤ dist z (D.center j.1) := by
        intro j
        have hcont : ContinuousOn (fun z : ℂ => dist z (D.center j.1)) K :=
          (continuous_id.dist continuous_const).continuousOn
        obtain ⟨z₀, hz₀K, hz₀_min⟩ := hK_comp.exists_isMinOn hKne hcont
        refine ⟨dist z₀ (D.center j.1), ?_, fun z hz => hz₀_min hz⟩
        have hz₀_mem : z₀ ∈ scaledDomain D A lam := hK_sub hz₀K
        simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz₀_mem
        exact hz₀_mem j.1 j.2
      choose m hm_gt hm_le using hex
      let u : DiskIdx n A → ℝ := fun p =>
        C * (D.radius p.1.1 / lam) ^ (1 / 2 : ℝ) / m p.1 *
          ((D.radius p.1.1 / lam) / m p.1) ^ p.2
      refine ⟨u, ?_, fun p z hz => ?_⟩
      · refine (summable_prod_of_fintype_nonneg_sh (f := u) (fun p => ?_) fun j => ?_).1
        · dsimp only [u]
          have hrl_pos : 0 < D.radius p.1.1 / lam := div_pos (D.radius_pos p.1.1) hlam_pos
          have hm_pos : 0 < m p.1 := lt_trans hrl_pos (hm_gt p.1)
          exact mul_nonneg (div_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hrl_pos.le _)) hm_pos.le)
            (pow_nonneg (div_nonneg hrl_pos.le hm_pos.le) _)
        · dsimp only [u]
          have hrl_pos : 0 < D.radius j.1 / lam := div_pos (D.radius_pos j.1) hlam_pos
          have hm_pos : 0 < m j := lt_trans hrl_pos (hm_gt j)
          have hq0 : 0 ≤ (D.radius j.1 / lam) / m j := div_nonneg hrl_pos.le hm_pos.le
          have hq1 : (D.radius j.1 / lam) / m j < 1 := (div_lt_one hm_pos).mpr (hm_gt j)
          exact (summable_geometric_of_lt_one hq0 hq1).mul_left
            (C * (D.radius j.1 / lam) ^ (1 / 2 : ℝ) / m j)
      · rcases p with ⟨j, k⟩
        have hr_pos : 0 < D.radius j.1 := D.radius_pos j.1
        have hrl_pos : 0 < D.radius j.1 / lam := div_pos hr_pos hlam_pos
        have hm_pos : 0 < m j := lt_trans hrl_pos (hm_gt j)
        have hdist_ge : m j ≤ dist z (D.center j.1) := hm_le j z hz
        have hrp_nn : 0 ≤ D.radius j.1 ^ ((k : ℝ) + 1 / 2) := Real.rpow_nonneg hr_pos.le _
        have hphi_norm : ‖phi_entry D A z (j, k)‖ =
            D.radius j.1 ^ ((k : ℝ) + 1 / 2) / dist z (D.center j.1) ^ (k + 1) := by
          simp only [phi_entry, norm_div, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hrp_nn, ← dist_eq_norm]
        have hphi_le : ‖phi_entry D A z (j, k)‖ ≤
            D.radius j.1 ^ ((k : ℝ) + 1 / 2) / m j ^ (k + 1) := by
          rw [hphi_norm]
          exact div_le_div_of_nonneg_left hrp_nn (pow_pos hm_pos _)
            (pow_le_pow_left₀ hm_pos.le hdist_ge _)
        calc
          ‖phi_entry D A z (j, k) * c (j, k)‖
              = ‖phi_entry D A z (j, k)‖ * ‖c (j, k)‖ := norm_mul _ _
          _ ≤ (D.radius j.1 ^ ((k : ℝ) + 1 / 2) / m j ^ (k + 1)) *
                (C * lam ^ (-((k : ℝ) + 1 / 2))) :=
              mul_le_mul hphi_le (hC (j, k)) (norm_nonneg _) (div_nonneg hrp_nn (pow_nonneg hm_pos.le _))
          _ = u (j, k) := by
            have hdiv_rpow : D.radius j.1 ^ ((k : ℝ) + 1 / 2) * lam ^ (-((k : ℝ) + 1 / 2)) =
                (D.radius j.1 / lam) ^ (1 / 2 : ℝ) * (D.radius j.1 / lam) ^ k := by
              rw [Real.rpow_neg hlam_pos.le, ← div_eq_mul_inv,
                ← Real.div_rpow hr_pos.le hlam_pos.le, add_comm (k : ℝ) (1 / 2 : ℝ),
                Real.rpow_add hrl_pos, Real.rpow_natCast]
            dsimp only [u]
            rw [pow_succ, div_pow]
            calc
              D.radius j.1 ^ ((k : ℝ) + 1 / 2) / (m j ^ k * m j) *
                  (C * lam ^ (-((k : ℝ) + 1 / 2)))
                  = C * (D.radius j.1 ^ ((k : ℝ) + 1 / 2) * lam ^ (-((k : ℝ) + 1 / 2))) /
                      (m j ^ k * m j) := by ring
              _ = C * ((D.radius j.1 / lam) ^ (1 / 2 : ℝ) * (D.radius j.1 / lam) ^ k) /
                      (m j ^ k * m j) := by rw [hdiv_rpow]
              _ = C * (D.radius j.1 / lam) ^ (1 / 2 : ℝ) / m j *
                    ((D.radius j.1 / lam) ^ k / m j ^ k) := by ring
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨fun _ => 0, summable_zero, fun _ _ hx => hx.elim⟩
  refine hloc.differentiableOn hopen fun p z hz => ?_
  have hne : z - D.center p.1.1 ≠ 0 := by
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
    have hgt : 0 < dist z (D.center p.1.1) :=
      lt_trans (div_pos (D.radius_pos p.1.1) hlam_pos) (hz p.1.1 p.1.2)
    exact sub_ne_zero.mpr (dist_pos.mp hgt)
  refine DifferentiableAt.mul ?_ (differentiableAt_const _)
  exact (differentiableAt_const _).div
    ((differentiableAt_id.sub (differentiableAt_const _)).pow _) (pow_ne_zero _ hne)

/-!
## Section 1: Concrete Szegő & Garabedian Kernels on Circle Domains
-/

/-- The Hilbert-space solution vector `u_w = (1 + K† K)⁻¹ (conj (φ(w)))` for `w ∉ D.unionSet A`. -/
def u_w_vec {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ)
    (hw : w ∉ D.unionSet A) : DiskHilbert n A :=
  (B_equiv D A).symm (lp2Conj (phi_vec D A w hw))

lemma B_op_u_w_vec {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ)
    (hw : w ∉ D.unionSet A) :
    B_op D A (u_w_vec D A w hw) = lp2Conj (phi_vec D A w hw) := by
  change B_equiv D A ((B_equiv D A).symm (lp2Conj (phi_vec D A w hw))) = _
  exact (B_equiv D A).apply_symm_apply _

/-- Fundamental conjugate boundary equation for `u_w`: `K (conj (K u_w)) = conj u_w - φ(w)`. -/
lemma K_op_conj_Ku_w {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ)
    (hw : w ∉ D.unionSet A) :
    K_op D A (lp2Conj (K_op D A (u_w_vec D A w hw))) =
      lp2Conj (u_w_vec D A w hw) - phi_vec D A w hw := by
  have hB : u_w_vec D A w hw + (K_op D A).adjoint (K_op D A (u_w_vec D A w hw)) =
      lp2Conj (phi_vec D A w hw) := by
    simpa [B_op_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] using
      B_op_u_w_vec D A w hw
  rw [K_op_adjoint_eq_neg_conj] at hB
  ext p
  have hp := congr_arg (fun x : DiskHilbert n A => starRingEnd ℂ (x p)) hB
  simp only [lp.coeFn_add, lp.coeFn_neg, lp.coeFn_sub, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
    lp2Conj_apply, map_add, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply] at hp ⊢
  linear_combination -hp

/-- Concrete Szegő kernel `S_hl(z, w) = ∑' p, φ_p(z) * (u_w)_p` on circle domains. -/
def S_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z w : ℂ)
    (hw : w ∉ D.unionSet A) : ℂ :=
  ∑' p : DiskIdx n A, phi_entry D A z p * u_w_vec D A w hw p

/-- Concrete Garabedian kernel `L_hl(z, w) = (z - w)⁻¹ - ∑' p, φ_p(z) * conj((K u_w)_p)`. -/
def L_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z w : ℂ)
    (hw : w ∉ D.unionSet A) : ℂ :=
  (z - w)⁻¹ - ∑' p : DiskIdx n A, phi_entry D A z p * starRingEnd ℂ (K_op D A (u_w_vec D A w hw) p)

/-- Auxiliary Schiffer–Garabedian kernel `Fw_hl(z) = conj(q(w)) L(z, w) - H(w) S(z, w)`. -/
def Fw_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ)
    (hw : w ∉ D.unionSet A) (z : ℂ) : ℂ :=
  starRingEnd ℂ (q_hl D A w) * L_hl D A z w hw - H_hl D A w * S_hl D A z w hw

/-- Auxiliary Schiffer–Szegő kernel `Gw_hl(z) = q(w) S(z, w) - conj(H(w)) L(z, w)`. -/
def Gw_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ)
    (hw : w ∉ D.unionSet A) (z : ℂ) : ℂ :=
  q_hl D A w * S_hl D A z w hw - starRingEnd ℂ (H_hl D A w) * L_hl D A z w hw

/-- Auxiliary boundary-real combination `Pw_hl(ζ) = q(ζ) Fw(ζ) + H(ζ) Gw(ζ)`. -/
def Pw_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ)
    (hw : w ∉ D.unionSet A) (ζ : ℂ) : ℂ :=
  q_hl D A ζ * Fw_hl D A w hw ζ + H_hl D A ζ * Gw_hl D A w hw ζ

/-- Boundary Schiffer–Hadamard kernel `Kw_hl` on `∂D_j`. -/
def Kw_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ)
    (hw : w ∉ D.unionSet A) (j : Fin n) (θ : ℝ) : ℝ :=
  let ζ := radialPoint D j θ 0
  let τ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  (-2 : ℝ) * (((q_hl D A ζ * deriv (Fw_hl D A w hw) ζ -
    deriv (q_hl D A) ζ * Fw_hl D A w hw ζ) * τ ^ 2).re)

lemma S_hl_eq_inner {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {z w : ℂ} (hz : z ∉ D.unionSet A) (hw : w ∉ D.unionSet A) :
    S_hl D A z w hw = ⟪lp2Conj (phi_vec D A z hz), u_w_vec D A w hw⟫_ℂ := by
  rw [lp2_inner_conj_left]
  rfl

lemma L_hl_eq_inner {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {z w : ℂ} (hz : z ∉ D.unionSet A) (hw : w ∉ D.unionSet A) :
    L_hl D A z w hw = (z - w)⁻¹ - ⟪lp2Conj (phi_vec D A z hz), lp2Conj (K_op D A (u_w_vec D A w hw))⟫_ℂ := by
  rw [lp2_inner_conj_left]
  rfl

/-- Hermitian symmetry of the concrete Szegő kernel: `S_hl(z, w) = conj (S_hl(w, z))`. -/
theorem S_hl_conj_symm {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {z w : ℂ} (hz : z ∉ D.unionSet A) (hw : w ∉ D.unionSet A) :
    S_hl D A z w hw = starRingEnd ℂ (S_hl D A w z hz) := by
  rw [S_hl_eq_inner D A hz hw, S_hl_eq_inner D A hw hz, inner_conj_symm,
    ← B_op_u_w_vec D A z hz, ← B_op_u_w_vec D A w hw, B_op_selfAdj]

/-- Skew-symmetry of the concrete Garabedian kernel: `L_hl(z, w) = -L_hl(w, z)`. -/
theorem L_hl_skew {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {z w : ℂ} (hz : z ∉ D.unionSet A) (hw : w ∉ D.unionSet A) :
    L_hl D A z w hw = -L_hl D A w z hz := by
  rw [L_hl_eq_inner D A hz hw, L_hl_eq_inner D A hw hz,
    ← B_op_u_w_vec D A z hz, ← B_op_u_w_vec D A w hw, inner_B_op_conj_K_skew]
  have hinv : (z - w)⁻¹ = -(w - z)⁻¹ := by
    rw [← inv_neg, neg_sub]
  rw [hinv]
  ring

/-!
## Section 2: `D_λ`-Decay, Holomorphicity Across `∂E_A`, and Boundary Fourier Expansions
-/

/-- Existence of a scaling factor `λ > 1` separating all disks AND keeping `λ r_j < dist w z_j`. -/
lemma exists_scaling_factor_for_point {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) :
    ∃ lam : ℝ, 1 < lam ∧
      (∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) ∧
      (∀ j ∈ A, lam * D.radius j < dist w (D.center j)) := by
  obtain ⟨lam₁, hlam₁_gt, hlam₁_sep⟩ := exists_scaling_factor D
  by_cases hAne : A.Nonempty
  · let f : Fin n → ℝ := fun j => dist w (D.center j) / D.radius j
    let m : ℝ := A.inf' hAne f
    have hm_gt : 1 < m := by
      rw [Finset.lt_inf'_iff]
      intro j hj
      have hgt : D.radius j < dist w (D.center j) := by
        by_contra hle
        push Not at hle
        exact hw (Set.mem_biUnion hj (mem_closedBall.mpr hle))
      exact (one_lt_div (D.radius_pos j)).mpr hgt
    let lam : ℝ := min lam₁ ((1 + m) / 2)
    have hlam1 : 1 < lam := lt_min hlam₁_gt (by linarith)
    refine ⟨lam, hlam1, fun i j hij => ?_, fun j hj => ?_⟩
    · have hle : lam ≤ lam₁ := min_le_left _ _
      have hpos : 0 < D.radius i + D.radius j := add_pos (D.radius_pos i) (D.radius_pos j)
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hle hpos.le) (hlam₁_sep i j hij)
    · have hle1 : lam ≤ (1 + m) / 2 := min_le_right _ _
      have hle2 : m ≤ f j := Finset.inf'_le f hj
      have hlt : lam < f j := by linarith
      exact (lt_div_iff₀ (D.radius_pos j)).mp hlt
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    exact ⟨lam₁, hlam₁_gt, hlam₁_sep, fun j hj => (Finset.notMem_empty j hj).elim⟩

/-- Exponential decay of `phi_vec D A w hw` for `lam * r_j < dist w z_j`. -/
lemma phi_vec_scaled_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_w : ∀ j ∈ A, lam * D.radius j < dist w (D.center j)) :
    Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * phi_entry D A w p) 2 := by
  have hlam0 : 0 < lam := by linarith
  rw [lp2_memLp_iff_sh]
  refine (summable_prod_of_fintype_nonneg_sh (fun _ => sq_nonneg _) fun j => ?_).1
  have hr_pos : 0 < D.radius j.1 := D.radius_pos j.1
  have hgt : lam * D.radius j.1 < dist w (D.center j.1) := hlam_w j.1 j.2
  have hd_pos : 0 < dist w (D.center j.1) := lt_trans (mul_pos hlam0 hr_pos) hgt
  have hq0 : 0 ≤ (lam * D.radius j.1 / dist w (D.center j.1)) ^ 2 := sq_nonneg _
  have hq1 : (lam * D.radius j.1 / dist w (D.center j.1)) ^ 2 < 1 := by
    have h1 : lam * D.radius j.1 / dist w (D.center j.1) < 1 := (div_lt_one hd_pos).mpr hgt
    have h0 : 0 ≤ lam * D.radius j.1 / dist w (D.center j.1) := by positivity
    nlinarith
  have heq : (fun k : ℕ => ‖((lam ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) * phi_entry D A w (j, k)‖ ^ 2) =
      fun k : ℕ => (lam * D.radius j.1 / dist w (D.center j.1) ^ 2) *
        ((lam * D.radius j.1 / dist w (D.center j.1)) ^ 2) ^ k := by
    funext k
    have hlp : 0 ≤ lam ^ ((k : ℝ) + 1 / 2) := Real.rpow_nonneg hlam0.le _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlp, mul_pow, phi_entry_norm_sq]
    have hl2 : (lam ^ ((k : ℝ) + 1 / 2)) ^ 2 = lam * (lam ^ 2) ^ k := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam0.le]
      have hexp : ((k : ℝ) + 1 / 2) * (2 : ℕ) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_succ, mul_comm, pow_mul]
    rw [hl2]
    have hpow : ((lam * D.radius j.1 / dist w (D.center j.1)) ^ 2) ^ k =
        (lam ^ 2) ^ k * ((D.radius j.1 / dist w (D.center j.1)) ^ 2) ^ k := by
      rw [← mul_pow, ← mul_pow]; congr 2; ring
    rw [hpow]
    ring
  rw [heq]
  exact (summable_geometric_of_lt_one hq0 hq1).mul_left _

/-- Exponential decay of `u_w_vec D A w hw` (via `u_w = conj(φ(w)) + conj(K (conj (K u_w)))`). -/
lemma u_w_vec_scaled_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hlam_w : ∀ j ∈ A, lam * D.radius j < dist w (D.center j)) :
    Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * u_w_vec D A w hw p) 2 := by
  have hphi_sc := phi_vec_scaled_memLp D A hlam1 hlam_w
  have hKu_sc := K_op_scaled_memLp D A hlam1 hlam_sep (lp2Conj (K_op D A (u_w_vec D A w hw)))
  let x1 : DiskHilbert n A := lp2Conj ⟨_, hphi_sc⟩
  let x2 : DiskHilbert n A := lp2Conj ⟨_, hKu_sc⟩
  have heq : (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * u_w_vec D A w hw p) =
      fun p => (x1 + x2) p := by
    funext p
    have hu : u_w_vec D A w hw p =
        starRingEnd ℂ (phi_entry D A w p) +
          starRingEnd ℂ (K_op D A (lp2Conj (K_op D A (u_w_vec D A w hw))) p) := by
      have h := congr_arg (fun y : DiskHilbert n A => starRingEnd ℂ (y p)) (K_op_conj_Ku_w D A w hw)
      simp only [lp.coeFn_sub, Pi.sub_apply, lp2Conj_apply, phi_vec_apply, map_sub,
        RingHomCompTriple.comp_apply, RingHom.id_apply] at h
      linear_combination -h
    rw [hu, lp.coeFn_add, Pi.add_apply]
    simp only [x1, x2, lp2Conj_apply, map_mul, Complex.conj_ofReal]
    ring
  rw [heq]
  exact (x1 + x2).2

/-- Exponential decay of `conj(K_op D A (u_w_vec D A w hw))`. -/
lemma conj_Ku_w_scaled_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    Memℓp (fun p : DiskIdx n A =>
      ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * starRingEnd ℂ (K_op D A (u_w_vec D A w hw) p)) 2 := by
  have h := K_op_scaled_memLp D A hlam1 hlam_sep (u_w_vec D A w hw)
  rw [lp2_memLp_iff_sh] at h ⊢
  refine h.congr fun p => ?_
  simp only [norm_mul, RCLike.norm_conj]

/-- Holomorphicity of `z ↦ S_hl D A z w hw` on the enlarged domain `scaledDomain D A lam`. -/
theorem S_hl_holomorphic_scaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hlam_w : ∀ j ∈ A, lam * D.radius j < dist w (D.center j)) :
    DifferentiableOn ℂ (fun z : ℂ => S_hl D A z w hw) (scaledDomain D A lam) :=
  laurent_series_differentiableOn_scaled_sh D A hlam1 (u_w_vec_scaled_memLp D A hw hlam1 hlam_sep hlam_w)

/-- Holomorphicity of `z ↦ L_hl D A z w hw` on `scaledDomain D A lam \ {w}`. -/
theorem L_hl_holomorphic_scaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    DifferentiableOn ℂ (fun z : ℂ => L_hl D A z w hw) (scaledDomain D A lam \ {w}) := by
  have hreg : DifferentiableOn ℂ
      (fun z : ℂ => ∑' p : DiskIdx n A, phi_entry D A z p * starRingEnd ℂ (K_op D A (u_w_vec D A w hw) p))
      (scaledDomain D A lam) :=
    laurent_series_differentiableOn_scaled_sh D A hlam1 (conj_Ku_w_scaled_memLp D A hw hlam1 hlam_sep)
  have hinv : DifferentiableOn ℂ (fun z : ℂ => (z - w)⁻¹) (scaledDomain D A lam \ {w}) := by
    intro z hz
    have hne : z - w ≠ 0 := sub_ne_zero.mpr (by simpa [Set.mem_sdiff, Set.mem_singleton_iff] using hz.2)
    exact ((differentiableAt_id.sub (differentiableAt_const w)).inv hne).differentiableWithinAt
  exact hinv.sub (hreg.mono Set.sdiff_subset)

/-- Holomorphicity of `Fw_hl D A w hw` on `scaledDomain D A lam \ {w}`. -/
theorem Fw_hl_holomorphic_scaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hlam_w : ∀ j ∈ A, lam * D.radius j < dist w (D.center j)) :
    DifferentiableOn ℂ (Fw_hl D A w hw) (scaledDomain D A lam \ {w}) := by
  unfold Fw_hl
  exact ((differentiableOn_const _).mul (L_hl_holomorphic_scaled D A hw hlam1 hlam_sep)).sub
    ((differentiableOn_const _).mul ((S_hl_holomorphic_scaled D A hw hlam1 hlam_sep hlam_w).mono Set.sdiff_subset))

/-- Holomorphicity of `Gw_hl D A w hw` on `scaledDomain D A lam \ {w}`. -/
theorem Gw_hl_holomorphic_scaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hlam_w : ∀ j ∈ A, lam * D.radius j < dist w (D.center j)) :
    DifferentiableOn ℂ (Gw_hl D A w hw) (scaledDomain D A lam \ {w}) := by
  unfold Gw_hl
  exact ((differentiableOn_const _).mul
      ((S_hl_holomorphic_scaled D A hw hlam1 hlam_sep hlam_w).mono Set.sdiff_subset)).sub
    ((differentiableOn_const _).mul (L_hl_holomorphic_scaled D A hw hlam1 hlam_sep))

/-- Boundary Cauchy-kernel expansion on `∂D_j`:
`(ζ - w)⁻¹ = -r_j^{-1/2} ∑' l, φ_{j, l}(w) e^{i l θ}`. -/
private lemma inv_sub_boundary_fourier {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    (radialPoint D j θ 0 - w)⁻¹ =
      -((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑' l : ℕ, phi_entry D A w (⟨j, hj⟩, l) * Complex.exp ((l : ℂ) * (θ : ℂ) * I) := by
  have hr_pos : 0 < D.radius j := D.radius_pos j
  have hgt : D.radius j < dist w (D.center j) := by
    by_contra hle
    push Not at hle
    exact hw (Set.mem_biUnion hj (mem_closedBall.mpr hle))
  have hw_ne : w - D.center j ≠ 0 := by
    intro h
    have h0 : dist w (D.center j) = 0 := by rw [dist_eq_norm, h, norm_zero]
    linarith
  let q : ℂ := ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I)) / (w - D.center j)
  have hq_norm : ‖q‖ < 1 := by
    dsimp [q]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le,
      Complex.norm_exp_ofReal_mul_I, mul_one, ← dist_eq_norm]
    exact (div_lt_one (lt_trans hr_pos hgt)).mpr hgt
  have hgeom : (1 - q)⁻¹ = ∑' l : ℕ, q ^ l := (hasSum_geometric_of_norm_lt_one hq_norm).tsum_eq.symm
  have hfactor : radialPoint D j θ 0 - w = -(w - D.center j) * (1 - q) := by
    unfold radialPoint
    dsimp [q]
    simp only [add_zero]
    field_simp [hw_ne]
    ring
  rw [hfactor, mul_inv, inv_neg, hgeom, ← tsum_mul_left]
  have hpull : -((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ∑' l : ℕ, phi_entry D A w (⟨j, hj⟩, l) * Complex.exp ((l : ℂ) * (θ : ℂ) * I) =
      ∑' l : ℕ, -((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        (phi_entry D A w (⟨j, hj⟩, l) * Complex.exp ((l : ℂ) * (θ : ℂ) * I)) :=
    tsum_mul_left.symm
  rw [hpull]
  refine tsum_congr fun l => ?_
  have hrpow : D.radius j ^ (-(1 / 2 : ℝ)) * D.radius j ^ ((l : ℝ) + 1 / 2) = D.radius j ^ l := by
    rw [← Real.rpow_add hr_pos]
    have : -(1 / 2 : ℝ) + ((l : ℝ) + 1 / 2) = (l : ℝ) := by ring
    rw [this, Real.rpow_natCast]
  have hexp_pow : Complex.exp ((θ : ℂ) * I) ^ l = Complex.exp ((l : ℂ) * (θ : ℂ) * I) := by
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  dsimp only [q, phi_entry]
  rw [div_pow, mul_pow, hexp_pow, pow_succ]
  have hrpowC : ((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      ((D.radius j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) = (D.radius j : ℂ) ^ l := by
    rw [← Complex.ofReal_mul, hrpow, Complex.ofReal_pow]
  calc
    -(w - D.center j)⁻¹ * ((D.radius j : ℂ) ^ l * Complex.exp ((l : ℂ) * (θ : ℂ) * I) /
        (w - D.center j) ^ l)
        = -((D.radius j : ℂ) ^ l / ((w - D.center j) ^ l * (w - D.center j)) *
            Complex.exp ((l : ℂ) * (θ : ℂ) * I)) := by field_simp [hw_ne]
    _ = -(((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((D.radius j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) /
            ((w - D.center j) ^ l * (w - D.center j)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I)) := by
          rw [hrpowC]
    _ = -((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          (((D.radius j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) /
            ((w - D.center j) ^ l * (w - D.center j)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I)) := by
          ring

/-- Boundary Fourier expansion of `S_hl D A (radialPoint D j θ 0) w hw`. -/
theorem S_hl_boundary_fourier {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    S_hl D A (radialPoint D j θ 0) w hw =
      ((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((∑' k : ℕ, u_w_vec D A w hw (⟨j, hj⟩, k) *
            Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
         (∑' l : ℕ, (K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, l) *
            Complex.exp ((l : ℂ) * (θ : ℂ) * I))) := by
  obtain ⟨lam, hlam1, hlam_sep, hlam_w⟩ := exists_scaling_factor_for_point D A hw
  have hl1 : ∀ i : { i : Fin n // i ∈ A }, Summable (fun k : ℕ => ‖u_w_vec D A w hw (i, k)‖) :=
    fun i => exp_decay_fiber_l1_sh hlam1 (u_w_vec_scaled_memLp D A hw hlam1 hlam_sep hlam_w) i
  exact boundary_eval_fourier D A (u_w_vec D A w hw) hl1 ⟨j, hj⟩ θ

/-- Boundary Fourier expansion of `L_hl D A (radialPoint D j θ 0) w hw`. -/
theorem L_hl_boundary_fourier {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    L_hl D A (radialPoint D j θ 0) w hw =
      -((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((∑' k : ℕ, starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)) *
            Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
         (∑' l : ℕ, starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, l)) *
            Complex.exp ((l : ℂ) * (θ : ℂ) * I))) := by
  obtain ⟨lam, hlam1, hlam_sep, hlam_w⟩ := exists_scaling_factor_for_point D A hw
  have hl1_Ku : ∀ i : { i : Fin n // i ∈ A },
      Summable (fun k : ℕ => ‖(lp2Conj (K_op D A (u_w_vec D A w hw))) (i, k)‖) :=
    fun i => exp_decay_fiber_l1_sh hlam1 (conj_Ku_w_scaled_memLp D A hw hlam1 hlam_sep) i
  have hl1_u : Summable (fun l : ℕ => ‖u_w_vec D A w hw (⟨j, hj⟩, l)‖) :=
    exp_decay_fiber_l1_sh hlam1 (u_w_vec_scaled_memLp D A hw hlam1 hlam_sep hlam_w) ⟨j, hj⟩
  have hl1_phi : Summable (fun l : ℕ => ‖phi_entry D A w (⟨j, hj⟩, l)‖) :=
    exp_decay_fiber_l1_sh hlam1 (phi_vec_scaled_memLp D A hlam1 hlam_w) ⟨j, hj⟩
  have hsum_u : Summable (fun l : ℕ =>
      starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, l)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I)) := by
    refine Summable.of_norm (hl1_u.congr fun l => ?_)
    have hexp1 : ‖Complex.exp ((l : ℂ) * (θ : ℂ) * I)‖ = 1 := by
      rw [show (l : ℂ) * (θ : ℂ) * I = (((l : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [norm_mul, RCLike.norm_conj, hexp1, mul_one]
  have hsum_phi : Summable (fun l : ℕ =>
      phi_entry D A w (⟨j, hj⟩, l) * Complex.exp ((l : ℂ) * (θ : ℂ) * I)) := by
    refine Summable.of_norm (hl1_phi.congr fun l => ?_)
    have hexp1 : ‖Complex.exp ((l : ℂ) * (θ : ℂ) * I)‖ = 1 := by
      rw [show (l : ℂ) * (θ : ℂ) * I = (((l : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [norm_mul, hexp1, mul_one]
  have hL_exp := boundary_eval_fourier D A (lp2Conj (K_op D A (u_w_vec D A w hw))) hl1_Ku ⟨j, hj⟩ θ
  rw [L_hl]
  have heq : (∑' p : DiskIdx n A, phi_entry D A (radialPoint D j θ 0) p *
      starRingEnd ℂ (K_op D A (u_w_vec D A w hw) p)) =
      ∑' p : DiskIdx n A, phi_entry D A (radialPoint D j θ 0) p *
        (lp2Conj (K_op D A (u_w_vec D A w hw))) p := rfl
  rw [heq, hL_exp, K_op_conj_Ku_w D A w hw, inv_sub_boundary_fourier D A hw hj θ]
  have hsplit : (∑' l : ℕ, (lp2Conj (u_w_vec D A w hw) - phi_vec D A w hw) (⟨j, hj⟩, l) *
      Complex.exp ((l : ℂ) * (θ : ℂ) * I)) =
      (∑' l : ℕ, starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, l)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I)) -
      (∑' l : ℕ, phi_entry D A w (⟨j, hj⟩, l) * Complex.exp ((l : ℂ) * (θ : ℂ) * I)) := by
    have hfun : (fun l : ℕ => (lp2Conj (u_w_vec D A w hw) - phi_vec D A w hw) (⟨j, hj⟩, l) *
        Complex.exp ((l : ℂ) * (θ : ℂ) * I)) =
        fun l => starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, l)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I) -
          phi_entry D A w (⟨j, hj⟩, l) * Complex.exp ((l : ℂ) * (θ : ℂ) * I) := by
      funext l
      simp only [lp.coeFn_sub, Pi.sub_apply, lp2Conj_apply, phi_vec_apply]
      ring
    rw [hfun, hsum_u.tsum_sub hsum_phi]
  rw [hsplit]
  simp only [lp2Conj_apply]
  ring

/-- **Boundary Szegő–Garabedian adjoint relation for `S_hl` and `L_hl`**:
`conj (S_hl ζ w) = i * L_hl ζ w * (i * e^{iθ})`. -/
theorem S_hl_L_hl_boundary_adj {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    starRingEnd ℂ (S_hl D A (radialPoint D j θ 0) w hw) =
      Complex.I * L_hl D A (radialPoint D j θ 0) w hw * (Complex.I * Complex.exp ((θ : ℂ) * I)) := by
  have hphase : Complex.I * L_hl D A (radialPoint D j θ 0) w hw *
      (Complex.I * Complex.exp ((θ : ℂ) * I)) =
      -Complex.exp ((θ : ℂ) * I) * L_hl D A (radialPoint D j θ 0) w hw := by
    calc
      Complex.I * L_hl D A (radialPoint D j θ 0) w hw * (Complex.I * Complex.exp ((θ : ℂ) * I))
          = (Complex.I * Complex.I) * Complex.exp ((θ : ℂ) * I) *
              L_hl D A (radialPoint D j θ 0) w hw := by ring
      _ = -Complex.exp ((θ : ℂ) * I) * L_hl D A (radialPoint D j θ 0) w hw := by
          rw [Complex.I_mul_I]; ring
  rw [hphase, S_hl_boundary_fourier D A hw hj θ, L_hl_boundary_fourier D A hw hj θ]
  simp only [map_mul, map_add, Complex.conj_ofReal]
  have hconj1 : starRingEnd ℂ (∑' k : ℕ, u_w_vec D A w hw (⟨j, hj⟩, k) *
      Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) =
      Complex.exp ((θ : ℂ) * I) *
        ∑' k : ℕ, starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) *
          Complex.exp ((k : ℂ) * (θ : ℂ) * I) := by
    have hmap : starRingEnd ℂ (∑' k : ℕ, u_w_vec D A w hw (⟨j, hj⟩, k) *
        Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) =
        ∑' k : ℕ, starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k) *
          Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) :=
      Complex.conjCLE.map_tsum
    rw [hmap, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have harg : starRingEnd ℂ (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I) =
        ((θ : ℂ) * I) + ((k : ℂ) * (θ : ℂ) * I) := by
      simp only [map_mul, map_neg, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [map_mul, ← Complex.exp_conj, harg, Complex.exp_add]
    ring
  have hconj2 : starRingEnd ℂ (∑' l : ℕ, (K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, l) *
      Complex.exp ((l : ℂ) * (θ : ℂ) * I)) =
      Complex.exp ((θ : ℂ) * I) *
        ∑' l : ℕ, starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, l)) *
          Complex.exp (-((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
    have hmap : starRingEnd ℂ (∑' l : ℕ, (K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, l) *
        Complex.exp ((l : ℂ) * (θ : ℂ) * I)) =
        ∑' l : ℕ, starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, l) *
          Complex.exp ((l : ℂ) * (θ : ℂ) * I)) :=
      Complex.conjCLE.map_tsum
    rw [hmap, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have harg : starRingEnd ℂ ((l : ℂ) * (θ : ℂ) * I) =
        ((θ : ℂ) * I) + (-((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
      simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    rw [map_mul, ← Complex.exp_conj, harg, Complex.exp_add]
    ring
  rw [hconj1, hconj2]
  ring

/-- Dual boundary adjoint relation: `conj (L_hl ζ w) = i * S_hl ζ w * (i * e^{iθ})`. -/
theorem L_hl_S_hl_boundary_adj {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    starRingEnd ℂ (L_hl D A (radialPoint D j θ 0) w hw) =
      Complex.I * S_hl D A (radialPoint D j θ 0) w hw * (Complex.I * Complex.exp ((θ : ℂ) * I)) := by
  have h := congr_arg (starRingEnd ℂ) (S_hl_L_hl_boundary_adj D A hw hj θ)
  set τ : ℂ := Complex.I * Complex.exp ((θ : ℂ) * I)
  have hτ_norm : ‖τ‖ = 1 := by
    simp only [τ, norm_mul, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hτ_mul : τ * starRingEnd ℂ τ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hτ_norm]; norm_num
  simp only [map_mul, Complex.conj_I, RingHomCompTriple.comp_apply, RingHom.id_apply] at h
  calc
    starRingEnd ℂ (L_hl D A (radialPoint D j θ 0) w hw)
        = (starRingEnd ℂ (L_hl D A (radialPoint D j θ 0) w hw) * starRingEnd ℂ τ) * τ := by
          rw [mul_assoc, mul_comm (starRingEnd ℂ τ) τ, hτ_mul, mul_one]
    _ = (Complex.I * (-Complex.I * starRingEnd ℂ (L_hl D A (radialPoint D j θ 0) w hw) *
          starRingEnd ℂ τ)) * τ := by
          have : Complex.I * -Complex.I = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
          linear_combination -starRingEnd ℂ (L_hl D A (radialPoint D j θ 0) w hw) *
            starRingEnd ℂ τ * τ * this
    _ = Complex.I * S_hl D A (radialPoint D j θ 0) w hw * τ := by
          rw [← h]

/-- Boundary adjoint relations for `Fw_hl` and `Gw_hl`. -/
theorem Fw_hl_Gw_hl_boundary_adj {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    let ζ := radialPoint D j θ 0
    let τ := Complex.I * Complex.exp ((θ : ℂ) * I)
    starRingEnd ℂ (Fw_hl D A w hw ζ) = Complex.I * Gw_hl D A w hw ζ * τ ∧
    starRingEnd ℂ (Gw_hl D A w hw ζ) = Complex.I * Fw_hl D A w hw ζ * τ :=
  boundary_Fw_Gw_adj (S_hl_L_hl_boundary_adj D A hw hj θ) (L_hl_S_hl_boundary_adj D A hw hj θ)

/-- Boundary reality of `Pw_hl(ζ) * τ`. -/
theorem Pw_hl_tau_im_eq_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    (Pw_hl D A w hw (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * I))).im = 0 := by
  have hτ : ‖Complex.I * Complex.exp ((θ : ℂ) * I)‖ = 1 := by
    simp [Complex.norm_exp_ofReal_mul_I]
  have hH := H_hl_q_hl_boundary_adj D A hj θ
  have hq : starRingEnd ℂ (q_hl D A (radialPoint D j θ 0)) =
      -Complex.I * H_hl D A (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * I)) := by
    have h := congr_arg (starRingEnd ℂ) hH
    set τ : ℂ := Complex.I * Complex.exp ((θ : ℂ) * I)
    have hτ_mul : τ * starRingEnd ℂ τ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hτ]; norm_num
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply] at h
    calc
      starRingEnd ℂ (q_hl D A (radialPoint D j θ 0))
          = (starRingEnd ℂ (q_hl D A (radialPoint D j θ 0)) * starRingEnd ℂ τ) * τ := by
            rw [mul_assoc, mul_comm (starRingEnd ℂ τ) τ, hτ_mul, mul_one]
      _ = (-Complex.I * (Complex.I * starRingEnd ℂ (q_hl D A (radialPoint D j θ 0)) *
            starRingEnd ℂ τ)) * τ := by
            have : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
            linear_combination -starRingEnd ℂ (q_hl D A (radialPoint D j θ 0)) *
              starRingEnd ℂ τ * τ * this
      _ = -Complex.I * H_hl D A (radialPoint D j θ 0) * τ := by
            rw [← h]
  exact boundary_Pw_tau_im_eq_zero_of_LS hτ hH hq
    (S_hl_L_hl_boundary_adj D A hw hj θ) (L_hl_S_hl_boundary_adj D A hw hj θ)

/-- Continuity of `θ ↦ Kw_hl D A w hw j θ` on `ℝ` for every `j ∈ A`. -/
theorem Kw_hl_continuous {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) :
    Continuous (Kw_hl D A w hw j) := by
  obtain ⟨lam, hlam1, hlam_sep, hlam_w⟩ := exists_scaling_factor_for_point D A hw
  have hopen_U : IsOpen (scaledDomain D A lam \ {w}) :=
    (isOpen_scaledDomain D A lam).sdiff isClosed_singleton
  have hq_hol : DifferentiableOn ℂ (q_hl D A) (scaledDomain D A lam \ {w}) :=
    (q_hl_holomorphic_scaled D A hlam1 hlam_sep).mono Set.sdiff_subset
  have hFw_hol : DifferentiableOn ℂ (Fw_hl D A w hw) (scaledDomain D A lam \ {w}) :=
    Fw_hl_holomorphic_scaled D A hw hlam1 hlam_sep hlam_w
  have hq'_hol : DifferentiableOn ℂ (deriv (q_hl D A)) (scaledDomain D A lam \ {w}) :=
    hq_hol.deriv hopen_U
  have hFw'_hol : DifferentiableOn ℂ (deriv (Fw_hl D A w hw)) (scaledDomain D A lam \ {w}) :=
    hFw_hol.deriv hopen_U
  have hrad_cont : Continuous (fun θ : ℝ => radialPoint D j θ 0) := by
    unfold radialPoint
    exact continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have hrad_mem : ∀ θ : ℝ, radialPoint D j θ 0 ∈ scaledDomain D A lam \ {w} := by
    intro θ
    refine ⟨radialPoint_mem_scaledDomain D A hlam1 hj θ, ?_⟩
    intro heq
    rw [Set.mem_singleton_iff] at heq
    have hmem_disk : radialPoint D j θ 0 ∈ D.unionSet A := by
      refine Set.mem_biUnion hj ?_
      rw [DiskFamily.disk, mem_closedBall, dist_eq_norm]
      unfold radialPoint
      simp only [add_zero, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (D.radius_pos j).le, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
    rw [heq] at hmem_disk
    exact hw hmem_disk
  have hq_cont : Continuous (fun θ : ℝ => q_hl D A (radialPoint D j θ 0)) :=
    hq_hol.continuousOn.comp_continuous hrad_cont hrad_mem
  have hFw_cont : Continuous (fun θ : ℝ => Fw_hl D A w hw (radialPoint D j θ 0)) :=
    hFw_hol.continuousOn.comp_continuous hrad_cont hrad_mem
  have hq'_cont : Continuous (fun θ : ℝ => deriv (q_hl D A) (radialPoint D j θ 0)) :=
    hq'_hol.continuousOn.comp_continuous hrad_cont hrad_mem
  have hFw'_cont : Continuous (fun θ : ℝ => deriv (Fw_hl D A w hw) (radialPoint D j θ 0)) :=
    hFw'_hol.continuousOn.comp_continuous hrad_cont hrad_mem
  have hτ_cont : Continuous (fun θ : ℝ => Complex.I * Complex.exp ((θ : ℂ) * I)) :=
    continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
  unfold Kw_hl
  exact continuous_const.mul (Complex.continuous_re.comp
    (((hq_cont.mul hFw'_cont).sub (hq'_cont.mul hFw_cont)).mul (hτ_cont.pow 2)))

/-- Interval integrability of `θ ↦ Kw_hl D A w hw j θ` on `[0, 2π]` for every `j ∈ A`. -/
theorem Kw_hl_intervalIntegrable {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) :
    IntervalIntegrable (Kw_hl D A w hw j) MeasureTheory.volume 0 (2 * Real.pi) :=
  (Kw_hl_continuous D A hw hj).intervalIntegrable 0 (2 * Real.pi)


/-!
## Section 3: Exact Bilinear Wronskian Parseval Identity for `∫_0^{2π} Kw_hl`
-/

private lemma integral_exp_int_mul_I_sh (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * π), Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp [intervalIntegral.integral_const]
  · simp only [hk, ↓reduceIte]
    have hkc : ((k : ℂ) * I) ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have h1 := integral_exp_mul_complex (a := (0 : ℝ)) (b := 2 * π) hkc
    have hfun : (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
        fun θ : ℝ => Complex.exp (((k : ℂ) * I) * (θ : ℂ)) := by
      funext θ; congr 1; ring
    rw [hfun, h1]
    have hexp2pi : Complex.exp (((k : ℂ) * I) * ((2 * π : ℝ) : ℂ)) = 1 := by
      have : ((k : ℂ) * I) * ((2 * π : ℝ) : ℂ) = (k : ℂ) * (2 * π * I) := by push_cast; ring
      rw [this, Complex.exp_int_mul_two_pi_mul_I]
    rw [hexp2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

private lemma summable_int_of_nat_negSucc_sh {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f : ℤ → M}
    (h1 : Summable (fun k : ℕ => f (Int.ofNat k)))
    (h2 : Summable (fun k : ℕ => f (Int.negSucc k))) :
    Summable f := by
  rw [← Equiv.intEquivNatSumNat.symm.summable_iff]
  exact Summable.sum (fun x : ℕ ⊕ ℕ => f (Equiv.intEquivNatSumNat.symm x)) h1 h2

private lemma tsum_int_eq_nat_add_negSucc_sh {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [T2Space M] [ContinuousAdd M] {f : ℤ → M}
    (h1 : Summable (fun k : ℕ => f (Int.ofNat k)))
    (h2 : Summable (fun k : ℕ => f (Int.negSucc k))) :
    (∑' m : ℤ, f m) = (∑' k : ℕ, f (Int.ofNat k)) + (∑' k : ℕ, f (Int.negSucc k)) := by
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq]
  exact Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ => f (Equiv.intEquivNatSumNat.symm x)) h1 h2

private def fourierIntCoeff_sh (c_r : ℂ) (c_pos c_neg : ℕ → ℂ) : ℤ → ℂ
  | Int.ofNat l => c_r * c_pos l
  | Int.negSucc k => c_r * c_neg k

private lemma fourier_int_coeff_summable_sh {c_r : ℂ} {c_pos c_neg : ℕ → ℂ}
    (hpos_l1 : Summable (fun l : ℕ => ‖c_pos l‖))
    (hneg_l1 : Summable (fun k : ℕ => ‖c_neg k‖))
    (hpos_m1 : Summable (fun l : ℕ => ((l : ℝ) + 1) * ‖c_pos l‖))
    (hneg_m1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c_neg k‖)) :
    Summable (fun m : ℤ => ‖fourierIntCoeff_sh c_r c_pos c_neg m‖) ∧
    Summable (fun m : ℤ => |(m : ℝ)| * ‖fourierIntCoeff_sh c_r c_pos c_neg m‖) := by
  constructor
  · refine summable_int_of_nat_negSucc_sh ?_ ?_
    · refine (hpos_l1.mul_left ‖c_r‖).congr fun l => ?_
      simp [fourierIntCoeff_sh]
    · refine (hneg_l1.mul_left ‖c_r‖).congr fun k => ?_
      simp [fourierIntCoeff_sh]
  · refine summable_int_of_nat_negSucc_sh ?_ ?_
    · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun l => ?_)
        (hpos_m1.mul_left ‖c_r‖)
      simp only [fourierIntCoeff_sh, Int.ofNat_eq_natCast, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l), norm_mul]
      nlinarith [norm_nonneg c_r, norm_nonneg (c_pos l)]
    · refine (hneg_m1.mul_left ‖c_r‖).congr fun k => ?_
      simp only [fourierIntCoeff_sh, Int.cast_negSucc, abs_neg, Nat.cast_add, Nat.cast_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), norm_mul]
      ring

private lemma fourier_int_eval_split_sh {c_r : ℂ} {c_pos c_neg : ℕ → ℂ}
    (hpos_l1 : Summable (fun l : ℕ => ‖c_pos l‖))
    (hneg_l1 : Summable (fun k : ℕ => ‖c_neg k‖)) (θ : ℝ) :
    (∑' m : ℤ, fourierIntCoeff_sh c_r c_pos c_neg m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) =
      c_r * ((∑' k : ℕ, c_neg k * Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
             (∑' l : ℕ, c_pos l * Complex.exp ((l : ℂ) * (θ : ℂ) * I))) := by
  have hexp_norm : ∀ (m : ℤ), ‖Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖ = 1 := fun m => by
    rw [show (m : ℂ) * (θ : ℂ) * I = (((m : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h1 : Summable (fun l : ℕ =>
      fourierIntCoeff_sh c_r c_pos c_neg (Int.ofNat l) *
        Complex.exp (((Int.ofNat l : ℤ) : ℂ) * (θ : ℂ) * I)) := by
    refine Summable.of_norm ((hpos_l1.mul_left ‖c_r‖).congr fun l => ?_)
    simp only [fourierIntCoeff_sh, norm_mul, hexp_norm (Int.ofNat l), mul_one]
  have h2 : Summable (fun k : ℕ =>
      fourierIntCoeff_sh c_r c_pos c_neg (Int.negSucc k) *
        Complex.exp (((Int.negSucc k : ℤ) : ℂ) * (θ : ℂ) * I)) := by
    refine Summable.of_norm ((hneg_l1.mul_left ‖c_r‖).congr fun k => ?_)
    simp only [fourierIntCoeff_sh, norm_mul, hexp_norm (Int.negSucc k), mul_one]
  have hpos_eq : (∑' l : ℕ,
      fourierIntCoeff_sh c_r c_pos c_neg (Int.ofNat l) *
        Complex.exp (((Int.ofNat l : ℤ) : ℂ) * (θ : ℂ) * I)) =
      c_r * ∑' l : ℕ, c_pos l * Complex.exp ((l : ℂ) * (θ : ℂ) * I) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    simp only [fourierIntCoeff_sh, Int.ofNat_eq_natCast, Int.cast_natCast, mul_assoc]
  have hneg_eq : (∑' k : ℕ,
      fourierIntCoeff_sh c_r c_pos c_neg (Int.negSucc k) *
        Complex.exp (((Int.negSucc k : ℤ) : ℂ) * (θ : ℂ) * I)) =
      c_r * ∑' k : ℕ, c_neg k * Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [fourierIntCoeff_sh]
    have harg : ((Int.negSucc k : ℤ) : ℂ) * (θ : ℂ) * I = -((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I := by
      rw [Int.cast_negSucc]
    rw [harg, mul_assoc]
  rw [tsum_int_eq_nat_add_negSucc_sh
      (f := fun m : ℤ => fourierIntCoeff_sh c_r c_pos c_neg m * Complex.exp ((m : ℂ) * (θ : ℂ) * I))
      h1 h2, hpos_eq, hneg_eq, add_comm, ← mul_add]

/-- **Bilinear Fourier-Wronskian Parseval identity**:
for `Q(θ) = ∑ a_m e^{imθ}` and `F(θ) = ∑ b_n e^{inθ}` with `ℓ¹`-summable first moments:
1. `Q'(θ) = i ∑ m a_m e^{imθ}` and `F'(θ) = i ∑ n b_n e^{inθ}`;
2. `∫_0^{2π} (-e^{iθ} (Q F₁ - Q₁ F)) dθ = 2π ∑_m (2m + 1) a_m b_{-(m+1)}`. -/
private lemma fourier_wronskian_parseval_int {a b : ℤ → ℂ}
    (ha_l1 : Summable (fun m : ℤ => ‖a m‖))
    (ha_d1 : Summable (fun m : ℤ => |(m : ℝ)| * ‖a m‖))
    (hb_l1 : Summable (fun m : ℤ => ‖b m‖))
    (hb_d1 : Summable (fun m : ℤ => |(m : ℝ)| * ‖b m‖)) :
    let Q : ℝ → ℂ := fun θ => ∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)
    let Q₁ : ℝ → ℂ := fun θ => ∑' m : ℤ, ((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)
    let F : ℝ → ℂ := fun θ => ∑' m : ℤ, b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)
    let F₁ : ℝ → ℂ := fun θ => ∑' m : ℤ, ((m : ℝ) : ℂ) * b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)
    (∀ θ : ℝ, HasDerivAt Q (I * Q₁ θ) θ) ∧
    (∀ θ : ℝ, HasDerivAt F (I * F₁ θ) θ) ∧
    (∫ θ in (0 : ℝ)..(2 * π), (-Complex.exp ((θ : ℂ) * I) * (Q θ * F₁ θ - Q₁ θ * F θ))) =
      ((2 * π : ℝ) : ℂ) * ∑' m : ℤ, ((2 * (m : ℝ) + 1 : ℝ) : ℂ) * a m * b (-(m + 1)) := by
  intro Q Q₁ F F₁
  have hexp_norm : ∀ (m : ℤ) (θ : ℝ), ‖Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖ = 1 := fun m θ => by
    rw [show (m : ℂ) * (θ : ℂ) * I = (((m : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hderiv_gen : ∀ (c : ℤ → ℂ), Summable (fun m : ℤ => ‖c m‖) →
      Summable (fun m : ℤ => |(m : ℝ)| * ‖c m‖) →
      ∀ θ : ℝ, HasDerivAt (fun t : ℝ => ∑' m : ℤ, c m * Complex.exp ((m : ℂ) * (t : ℂ) * I))
        (I * ∑' m : ℤ, ((m : ℝ) : ℂ) * c m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) θ := by
    intro c hc_l1 hc_d1 θ
    have hg : ∀ (m : ℤ) (y : ℝ),
        HasDerivAt (fun z : ℝ => c m * Complex.exp ((m : ℂ) * (z : ℂ) * I))
          (I * (((m : ℝ) : ℂ) * c m * Complex.exp ((m : ℂ) * (y : ℂ) * I))) y := by
      intro m y
      have harg : HasDerivAt (fun z : ℝ => (m : ℂ) * (z : ℂ) * I) ((m : ℂ) * I) y := by
        have hz : HasDerivAt (fun z : ℝ => (z : ℂ)) (1 : ℂ) y :=
          (hasDerivAt_id y).ofReal_comp
        simpa using (hz.const_mul (m : ℂ)).mul_const I
      convert harg.cexp.const_mul (c m) using 1
      push_cast; ring
    have hg_bd : ∀ (m : ℤ) (y : ℝ),
        ‖I * (((m : ℝ) : ℂ) * c m * Complex.exp ((m : ℂ) * (y : ℂ) * I))‖ ≤
          |(m : ℝ)| * ‖c m‖ := by
      intro m y
      rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, hexp_norm m y, mul_one]
    have hg0 : Summable (fun m : ℤ => c m * Complex.exp ((m : ℂ) * ((0 : ℝ) : ℂ) * I)) :=
      Summable.of_norm (by simpa using hc_l1)
    have hts := hasDerivAt_tsum hc_d1 hg hg_bd hg0 θ
    have hpull : (∑' m : ℤ, I * (((m : ℝ) : ℂ) * c m * Complex.exp ((m : ℂ) * (θ : ℂ) * I))) =
        I * ∑' m : ℤ, ((m : ℝ) : ℂ) * c m * Complex.exp ((m : ℂ) * (θ : ℂ) * I) :=
      tsum_mul_left
    rwa [hpull] at hts
  refine ⟨hderiv_gen a ha_l1 ha_d1, hderiv_gen b hb_l1 hb_d1, ?_⟩
  have hhasSum_pt : ∀ θ : ℝ,
      HasSum (fun p : ℤ × ℤ =>
          (((p.1 : ℝ) - (p.2 : ℝ) : ℝ) : ℂ) * a p.1 * b p.2 *
            Complex.exp (((p.1 + p.2 + 1 : ℤ) : ℂ) * (θ : ℂ) * I))
        (-Complex.exp ((θ : ℂ) * I) * (Q θ * F₁ θ - Q₁ θ * F θ)) := by
    intro θ
    have hQ_s : Summable (fun m : ℤ => ‖a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖) :=
      ha_l1.congr fun m => by rw [norm_mul, hexp_norm m θ, mul_one]
    have hQ1_s : Summable (fun m : ℤ =>
        ‖((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖) :=
      ha_d1.congr fun m => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_norm m θ, mul_one]
    have hF_s : Summable (fun m : ℤ => ‖b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖) :=
      hb_l1.congr fun m => by rw [norm_mul, hexp_norm m θ, mul_one]
    have hF1_s : Summable (fun m : ℤ =>
        ‖((m : ℝ) : ℂ) * b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖) :=
      hb_d1.congr fun m => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_norm m θ, mul_one]
    have hQF1 : HasSum (fun p : ℤ × ℤ =>
        (a p.1 * Complex.exp ((p.1 : ℂ) * (θ : ℂ) * I)) *
        (((p.2 : ℝ) : ℂ) * b p.2 * Complex.exp ((p.2 : ℂ) * (θ : ℂ) * I)))
        (Q θ * F₁ θ) := by
      have hp := (summable_mul_of_summable_norm hQ_s hF1_s).hasSum
      rwa [tsum_mul_tsum_of_summable_norm hQ_s hF1_s]
    have hQ1F : HasSum (fun p : ℤ × ℤ =>
        (((p.1 : ℝ) : ℂ) * a p.1 * Complex.exp ((p.1 : ℂ) * (θ : ℂ) * I)) *
        (b p.2 * Complex.exp ((p.2 : ℂ) * (θ : ℂ) * I)))
        (Q₁ θ * F θ) := by
      have hp := (summable_mul_of_summable_norm hQ1_s hF_s).hasSum
      rwa [tsum_mul_tsum_of_summable_norm hQ1_s hF_s]
    have hsub := (hQF1.sub hQ1F).mul_left (-Complex.exp ((θ : ℂ) * I))
    refine hsub.congr_fun fun ⟨m₁, m₂⟩ => Eq.symm ?_
    have hexp_comb : Complex.exp ((θ : ℂ) * I) *
        (Complex.exp ((m₁ : ℂ) * (θ : ℂ) * I) * Complex.exp ((m₂ : ℂ) * (θ : ℂ) * I)) =
        Complex.exp (((m₁ + m₂ + 1 : ℤ) : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      -Complex.exp ((θ : ℂ) * I) *
          (a m₁ * Complex.exp ((m₁ : ℂ) * (θ : ℂ) * I) *
              (((m₂ : ℝ) : ℂ) * b m₂ * Complex.exp ((m₂ : ℂ) * (θ : ℂ) * I)) -
           ((m₁ : ℝ) : ℂ) * a m₁ * Complex.exp ((m₁ : ℂ) * (θ : ℂ) * I) *
              (b m₂ * Complex.exp ((m₂ : ℂ) * (θ : ℂ) * I)))
          = (((m₁ : ℝ) - (m₂ : ℝ) : ℝ) : ℂ) * a m₁ * b m₂ *
              (Complex.exp ((θ : ℂ) * I) *
                (Complex.exp ((m₁ : ℂ) * (θ : ℂ) * I) * Complex.exp ((m₂ : ℂ) * (θ : ℂ) * I))) := by
            push_cast; ring
      _ = (((m₁ : ℝ) - (m₂ : ℝ) : ℝ) : ℂ) * a m₁ * b m₂ *
            Complex.exp (((m₁ + m₂ + 1 : ℤ) : ℂ) * (θ : ℂ) * I) := by
            rw [hexp_comb]
  have hbound_sum : Summable (fun p : ℤ × ℤ =>
      (|(p.1 : ℝ)| * ‖a p.1‖) * ‖b p.2‖ + ‖a p.1‖ * (|(p.2 : ℝ)| * ‖b p.2‖)) :=
    (ha_d1.mul_of_nonneg hb_l1 (fun _ => by positivity) (fun _ => norm_nonneg _)).add
      (ha_l1.mul_of_nonneg hb_d1 (fun _ => norm_nonneg _) (fun _ => by positivity))
  have hint_hasSum : HasSum
      (fun p : ℤ × ℤ => ∫ θ in (0 : ℝ)..(2 * π),
        (((p.1 : ℝ) - (p.2 : ℝ) : ℝ) : ℂ) * a p.1 * b p.2 *
          Complex.exp (((p.1 + p.2 + 1 : ℤ) : ℂ) * (θ : ℂ) * I))
      (∫ θ in (0 : ℝ)..(2 * π), (-Complex.exp ((θ : ℂ) * I) * (Q θ * F₁ θ - Q₁ θ * F θ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p (_ : ℝ) => (|(p.1 : ℝ)| * ‖a p.1‖) * ‖b p.2‖ + ‖a p.1‖ * (|(p.2 : ℝ)| * ‖b p.2‖))
      (fun p => by
        refine (Continuous.mul continuous_const ?_).aestronglyMeasurable
        exact Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      (fun p => Filter.Eventually.of_forall fun θ _ => by
        rw [norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          hexp_norm (p.1 + p.2 + 1) θ, mul_one]
        have habs : |(p.1 : ℝ) - (p.2 : ℝ)| ≤ |(p.1 : ℝ)| + |(p.2 : ℝ)| := abs_sub _ _
        have hnn : 0 ≤ ‖a p.1‖ * ‖b p.2‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
        calc
          |(p.1 : ℝ) - (p.2 : ℝ)| * ‖a p.1‖ * ‖b p.2‖
              = |(p.1 : ℝ) - (p.2 : ℝ)| * (‖a p.1‖ * ‖b p.2‖) := by ring
          _ ≤ (|(p.1 : ℝ)| + |(p.2 : ℝ)|) * (‖a p.1‖ * ‖b p.2‖) :=
                mul_le_mul_of_nonneg_right habs hnn
          _ = (|(p.1 : ℝ)| * ‖a p.1‖) * ‖b p.2‖ + ‖a p.1‖ * (|(p.2 : ℝ)| * ‖b p.2‖) := by ring)
      (Filter.Eventually.of_forall fun _ _ => hbound_sum)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ => hhasSum_pt θ)
  have hterm_eval : ∀ p : ℤ × ℤ,
      (∫ θ in (0 : ℝ)..(2 * π),
        (((p.1 : ℝ) - (p.2 : ℝ) : ℝ) : ℂ) * a p.1 * b p.2 *
          Complex.exp (((p.1 + p.2 + 1 : ℤ) : ℂ) * (θ : ℂ) * I)) =
      if p.2 = -(p.1 + 1) then
        ((2 * π : ℝ) : ℂ) * (((2 * (p.1 : ℝ) + 1 : ℝ) : ℂ) * a p.1 * b (-(p.1 + 1)))
      else 0 := by
    rintro ⟨m₁, m₂⟩
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I_sh (m₁ + m₂ + 1)]
    by_cases h12 : m₂ = -(m₁ + 1)
    · subst h12
      have h0 : m₁ + -(m₁ + 1) + 1 = 0 := by ring
      simp only [h0, ↓reduceIte]
      push_cast; ring
    · have hne : m₁ + m₂ + 1 ≠ 0 := by
        intro h0
        exact h12 (by omega)
      simp only [h12, hne, ↓reduceIte, mul_zero]
  have hanti_sum : Summable (fun m : ℤ => ((2 * (m : ℝ) + 1 : ℝ) : ℂ) * a m * b (-(m + 1))) := by
    refine Summable.of_norm ?_
    let M : ℝ := ∑' n : ℤ, ‖b n‖
    have hM_nn : 0 ≤ M := tsum_nonneg fun _ => norm_nonneg _
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_)
      (((ha_d1.mul_left 2).add ha_l1).mul_right M)
    have hb_le : ‖b (-(m + 1))‖ ≤ M := hb_l1.le_tsum (-(m + 1)) (fun _ _ => norm_nonneg _)
    have h2m : |2 * (m : ℝ) + 1| ≤ 2 * |(m : ℝ)| + 1 := by
      calc
        |2 * (m : ℝ) + 1| ≤ |2 * (m : ℝ)| + |1| := abs_add_le _ _
        _ = 2 * |(m : ℝ)| + 1 := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_one]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc
      |2 * (m : ℝ) + 1| * ‖a m‖ * ‖b (-(m + 1))‖
          ≤ (2 * |(m : ℝ)| + 1) * ‖a m‖ * M := by
            have h1 : |2 * (m : ℝ) + 1| * ‖a m‖ ≤ (2 * |(m : ℝ)| + 1) * ‖a m‖ :=
              mul_le_mul_of_nonneg_right h2m (norm_nonneg _)
            exact mul_le_mul h1 hb_le (norm_nonneg _) (by positivity)
      _ = (2 * (|(m : ℝ)| * ‖a m‖) + ‖a m‖) * M := by ring
  have hdiag_hasSum : HasSum
      (fun p : ℤ × ℤ =>
        if p.2 = -(p.1 + 1) then
          ((2 * π : ℝ) : ℂ) * (((2 * (p.1 : ℝ) + 1 : ℝ) : ℂ) * a p.1 * b (-(p.1 + 1)))
        else 0)
      (((2 * π : ℝ) : ℂ) * ∑' m : ℤ, ((2 * (m : ℝ) + 1 : ℝ) : ℂ) * a m * b (-(m + 1))) := by
    have h1 := hanti_sum.hasSum.mul_left ((2 * π : ℝ) : ℂ)
    have hrange : ∀ p : ℤ × ℤ, p ∉ Set.range (fun m : ℤ => (m, -(m + 1))) →
        (if p.2 = -(p.1 + 1) then
          ((2 * π : ℝ) : ℂ) * (((2 * (p.1 : ℝ) + 1 : ℝ) : ℂ) * a p.1 * b (-(p.1 + 1)))
        else 0) = 0 := by
      rintro ⟨m₁, m₂⟩ hp
      have hne : m₂ ≠ -(m₁ + 1) := fun h => hp ⟨m₁, by simp [h]⟩
      simp only [hne, ↓reduceIte]
    rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (fun m : ℤ => (m, -(m + 1))))
      (fun p hp => by by_contra h; exact hp (hrange p h))]
    let eAnti : ℤ ≃ Set.range (fun m : ℤ => (m, -(m + 1))) :=
      Equiv.ofInjective (fun m : ℤ => (m, -(m + 1))) (fun _ _ h => (Prod.mk.inj h).1)
    rw [← eAnti.hasSum_iff]
    refine h1.congr_fun fun m => ?_
    have he : ((eAnti m : Set.range (fun k : ℤ => (k, -(k + 1)))) : ℤ × ℤ) = (m, -(m + 1)) := rfl
    change (if ((eAnti m : ℤ × ℤ)).2 = -(((eAnti m : ℤ × ℤ)).1 + 1) then _ else 0) = _
    simp [he]
  exact (hint_hasSum.congr_fun fun p => (hterm_eval p).symm).unique hdiag_hasSum


private lemma hasDerivAt_radialPoint_theta {n : ℕ} (D : DiskFamily n) (j : Fin n) (θ : ℝ) :
    HasDerivAt (fun t : ℝ => radialPoint D j t 0)
      ((D.radius j : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * I))) θ := by
  have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
    simpa using ((hasDerivAt_id θ).ofReal_comp).mul_const I
  have h2 := (h1.cexp.const_mul (D.radius j : ℂ)).const_add (D.center j)
  convert h2 using 1
  · funext t; unfold radialPoint; simp
  · ring

private lemma hasDerivAt_comp_complex_sh {f : ℂ → ℂ} {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ}
    (hf : DifferentiableAt ℂ f (γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s : ℝ => f (γ s)) (deriv f (γ t) * γ') t := by
  have hf_R : HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f (γ t))).restrictScalars ℝ) (γ t) :=
    hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hcomp := hf_R.comp_hasDerivAt t hγ
  have hval : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f (γ t))).restrictScalars ℝ) γ' =
      deriv f (γ t) * γ' := by
    simp [mul_comm]
  rw [hval] at hcomp
  exact hcomp

/-- **Exact Parseval identity for `∫_0^{2π} Kw_hl`**:
expresses `-(r_j / (2π)) ∫_0^{2π} Kw_hl(θ) dθ` as a weighted `ℓ²` pairing on `∂D_j`. -/
theorem integral_Kw_hl_eq_weighted_sum
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) (j : Fin n) (hj : j ∈ A) :
    let α : ℕ → ℂ := fun k =>
      -(starRingEnd ℂ (q_hl D A w) * starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)) +
        H_hl D A w * u_w_vec D A w hw (⟨j, hj⟩, k))
    let β : ℕ → ℂ := fun k =>
      -(starRingEnd ℂ (q_hl D A w) * starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) +
        H_hl D A w * (K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k));
    -(D.radius j / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Kw_hl D A w hw j θ =
      4 * ∑' k : ℕ, (((k : ℝ) + 1 / 2) / D.radius j : ℝ) *
        (starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * α k -
         starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * β k).re := by
  intro α β
  obtain ⟨lam, hlam1, hlam_sep, hlam_w⟩ := exists_scaling_factor_for_point D A hw
  set r : ℝ := D.radius j
  have hr_pos : 0 < r := D.radius_pos j
  set c_r : ℂ := ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hcr_sq : c_r * c_r = ((r⁻¹ : ℝ) : ℂ) := by
    simp only [c_r, ← Complex.ofReal_mul]
    congr 1
    rw [← Real.rpow_add hr_pos]
    norm_num [Real.rpow_neg_one]
  have hu_sc := u_vec_scaled_memLp D A hlam1 hlam_sep
  have hKu_sc := K_op_scaled_memLp D A hlam1 hlam_sep (u_vec D A)
  have huw_sc := u_w_vec_scaled_memLp D A hw hlam1 hlam_sep hlam_w
  have hKuw_sc := K_op_scaled_memLp D A hlam1 hlam_sep (u_w_vec D A w hw)
  have hu_l1 := exp_decay_fiber_l1_sh hlam1 hu_sc ⟨j, hj⟩
  have hu_m1 := exp_decay_fiber_moment_l1_sh hlam1 hu_sc ⟨j, hj⟩
  have hKu_l1 := exp_decay_fiber_l1_sh hlam1 hKu_sc ⟨j, hj⟩
  have hKu_m1 := exp_decay_fiber_moment_l1_sh hlam1 hKu_sc ⟨j, hj⟩
  have huw_l1 := exp_decay_fiber_l1_sh hlam1 huw_sc ⟨j, hj⟩
  have huw_m1 := exp_decay_fiber_moment_l1_sh hlam1 huw_sc ⟨j, hj⟩
  have hKuw_l1 := exp_decay_fiber_l1_sh hlam1 hKuw_sc ⟨j, hj⟩
  have hKuw_m1 := exp_decay_fiber_moment_l1_sh hlam1 hKuw_sc ⟨j, hj⟩
  have hα_l1 : Summable (fun k : ℕ => ‖α k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((hKuw_l1.mul_left ‖q_hl D A w‖).add (huw_l1.mul_left ‖H_hl D A w‖))
    dsimp only [α]
    rw [norm_neg]
    refine le_trans (norm_add_le _ _) ?_
    simp only [norm_mul, RCLike.norm_conj, le_refl]
  have hα_m1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖α k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((hKuw_m1.mul_left ‖q_hl D A w‖).add (huw_m1.mul_left ‖H_hl D A w‖))
    dsimp only [α]
    rw [norm_neg]
    have hle : ‖starRingEnd ℂ (q_hl D A w) * starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)) +
        H_hl D A w * u_w_vec D A w hw (⟨j, hj⟩, k)‖ ≤
        ‖q_hl D A w‖ * ‖(K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)‖ +
        ‖H_hl D A w‖ * ‖u_w_vec D A w hw (⟨j, hj⟩, k)‖ := by
      refine le_trans (norm_add_le _ _) ?_
      simp only [norm_mul, RCLike.norm_conj, le_refl]
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    linarith
  have hβ_l1 : Summable (fun k : ℕ => ‖β k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((huw_l1.mul_left ‖q_hl D A w‖).add (hKuw_l1.mul_left ‖H_hl D A w‖))
    dsimp only [β]
    rw [norm_neg]
    refine le_trans (norm_add_le _ _) ?_
    simp only [norm_mul, RCLike.norm_conj, le_refl]
  have hβ_m1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖β k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((huw_m1.mul_left ‖q_hl D A w‖).add (hKuw_m1.mul_left ‖H_hl D A w‖))
    dsimp only [β]
    rw [norm_neg]
    have hle : ‖starRingEnd ℂ (q_hl D A w) * starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) +
        H_hl D A w * (K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)‖ ≤
        ‖q_hl D A w‖ * ‖u_w_vec D A w hw (⟨j, hj⟩, k)‖ +
        ‖H_hl D A w‖ * ‖(K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)‖ := by
      refine le_trans (norm_add_le _ _) ?_
      simp only [norm_mul, RCLike.norm_conj, le_refl]
    have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1)
    linarith
  let a : ℤ → ℂ := fourierIntCoeff_sh c_r
    (fun l => starRingEnd ℂ (u_vec D A (⟨j, hj⟩, l)))
    (fun k => starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)))
  let b : ℤ → ℂ := fourierIntCoeff_sh c_r β α
  have hconj_u_l1 : Summable (fun l : ℕ => ‖starRingEnd ℂ (u_vec D A (⟨j, hj⟩, l))‖) := by
    simpa [RCLike.norm_conj] using hu_l1
  have hconj_Ku_l1 : Summable (fun k : ℕ => ‖starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k))‖) := by
    simpa [RCLike.norm_conj] using hKu_l1
  have hconj_u_m1 : Summable (fun l : ℕ => ((l : ℝ) + 1) * ‖starRingEnd ℂ (u_vec D A (⟨j, hj⟩, l))‖) := by
    simpa [RCLike.norm_conj] using hu_m1
  have hconj_Ku_m1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k))‖) := by
    simpa [RCLike.norm_conj] using hKu_m1
  have ha_pair := fourier_int_coeff_summable_sh (c_r := c_r) hconj_u_l1 hconj_Ku_l1 hconj_u_m1 hconj_Ku_m1
  have hb_pair := fourier_int_coeff_summable_sh (c_r := c_r) hβ_l1 hα_l1 hβ_m1 hα_m1
  have ha_l1 : Summable (fun m : ℤ => ‖a m‖) := ha_pair.1
  have ha_d1 : Summable (fun m : ℤ => |(m : ℝ)| * ‖a m‖) := ha_pair.2
  have hb_l1 : Summable (fun m : ℤ => ‖b m‖) := hb_pair.1
  have hb_d1 : Summable (fun m : ℤ => |(m : ℝ)| * ‖b m‖) := hb_pair.2
  obtain ⟨hQ_deriv, hF_deriv, hparseval⟩ := fourier_wronskian_parseval_int ha_l1 ha_d1 hb_l1 hb_d1
  have hQ_eq : (fun θ : ℝ => ∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) =
      fun θ : ℝ => q_hl D A (radialPoint D j θ 0) := by
    funext θ
    rw [fourier_int_eval_split_sh (by simpa [RCLike.norm_conj] using hu_l1)
      (by simpa [RCLike.norm_conj] using hKu_l1) θ, q_hl_boundary_fourier D A hj θ]
  have hF_eq : (fun θ : ℝ => ∑' m : ℤ, b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) =
      fun θ : ℝ => Fw_hl D A w hw (radialPoint D j θ 0) := by
    funext θ
    rw [fourier_int_eval_split_sh hβ_l1 hα_l1 θ, Fw_hl,
      L_hl_boundary_fourier D A hw hj θ, S_hl_boundary_fourier D A hw hj θ]
    have hexp_neg_norm : ∀ k : ℕ, ‖Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)‖ = 1 := fun k => by
      rw [show -((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I = ((-((k + 1 : ℕ) : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hexp_pos_norm : ∀ l : ℕ, ‖Complex.exp ((l : ℂ) * (θ : ℂ) * I)‖ = 1 := fun l => by
      rw [show (l : ℂ) * (θ : ℂ) * I = (((l : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hs1_base : Summable (fun k : ℕ =>
        starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)) *
          Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) :=
      Summable.of_norm (hKuw_l1.congr fun k => by
        rw [norm_mul, RCLike.norm_conj, hexp_neg_norm k, mul_one])
    have hs2_base : Summable (fun k : ℕ =>
        u_w_vec D A w hw (⟨j, hj⟩, k) *
          Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) :=
      Summable.of_norm (huw_l1.congr fun k => by
        rw [norm_mul, hexp_neg_norm k, mul_one])
    have hs3_base : Summable (fun l : ℕ =>
        starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, l)) *
          Complex.exp ((l : ℂ) * (θ : ℂ) * I)) :=
      Summable.of_norm (huw_l1.congr fun l => by
        rw [norm_mul, RCLike.norm_conj, hexp_pos_norm l, mul_one])
    have hs4_base : Summable (fun l : ℕ =>
        (K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, l) *
          Complex.exp ((l : ℂ) * (θ : ℂ) * I)) :=
      Summable.of_norm (hKuw_l1.congr fun l => by
        rw [norm_mul, hexp_pos_norm l, mul_one])
    have hs1 := hs1_base.mul_left (starRingEnd ℂ (q_hl D A w))
    have hs2 := hs2_base.mul_left (H_hl D A w)
    have hs3 := hs3_base.mul_left (starRingEnd ℂ (q_hl D A w))
    have hs4 := hs4_base.mul_left (H_hl D A w)
    have hα_sum : (∑' k : ℕ, α k * Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) =
        -(starRingEnd ℂ (q_hl D A w) *
            ∑' k : ℕ, starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)) *
              Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I) +
          H_hl D A w *
            ∑' k : ℕ, u_w_vec D A w hw (⟨j, hj⟩, k) *
              Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← hs1.tsum_add hs2, ← tsum_neg]
      refine tsum_congr fun k => by dsimp only [α]; ring
    have hβ_sum : (∑' l : ℕ, β l * Complex.exp ((l : ℂ) * (θ : ℂ) * I)) =
        -(starRingEnd ℂ (q_hl D A w) *
            ∑' l : ℕ, starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, l)) *
              Complex.exp ((l : ℂ) * (θ : ℂ) * I) +
          H_hl D A w *
            ∑' l : ℕ, (K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, l) *
              Complex.exp ((l : ℂ) * (θ : ℂ) * I)) := by
      rw [← tsum_mul_left, ← tsum_mul_left, ← hs3.tsum_add hs4, ← tsum_neg]
      refine tsum_congr fun l => by dsimp only [β]; ring
    rw [hα_sum, hβ_sum]
    ring
  have hopen_U : IsOpen (scaledDomain D A lam \ {w}) :=
    (isOpen_scaledDomain D A lam).sdiff isClosed_singleton
  have hq_hol : DifferentiableOn ℂ (q_hl D A) (scaledDomain D A lam \ {w}) :=
    (q_hl_holomorphic_scaled D A hlam1 hlam_sep).mono Set.sdiff_subset
  have hFw_hol := Fw_hl_holomorphic_scaled D A hw hlam1 hlam_sep hlam_w
  have hrad_mem : ∀ θ : ℝ, radialPoint D j θ 0 ∈ scaledDomain D A lam \ {w} := by
    intro θ
    refine ⟨radialPoint_mem_scaledDomain D A hlam1 hj θ, ?_⟩
    intro heq
    rw [Set.mem_singleton_iff] at heq
    have hmem_disk : radialPoint D j θ 0 ∈ D.unionSet A := by
      refine Set.mem_biUnion hj ?_
      rw [DiskFamily.disk, mem_closedBall, dist_eq_norm]
      unfold radialPoint
      simp only [add_zero, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (D.radius_pos j).le, Complex.norm_exp_ofReal_mul_I, mul_one, le_refl]
    rw [heq] at hmem_disk
    exact hw hmem_disk
  have hpt : ∀ θ : ℝ,
      ((r : ℂ) * ((q_hl D A (radialPoint D j θ 0) * deriv (Fw_hl D A w hw) (radialPoint D j θ 0) -
          deriv (q_hl D A) (radialPoint D j θ 0) * Fw_hl D A w hw (radialPoint D j θ 0)) *
        (Complex.I * Complex.exp ((θ : ℂ) * I)) ^ 2)) =
      -Complex.exp ((θ : ℂ) * I) *
        ((∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) *
         (∑' m : ℤ, ((m : ℝ) : ℂ) * b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) -
         (∑' m : ℤ, ((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) *
         (∑' m : ℤ, b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I))) := by
    intro θ
    set ζ := radialPoint D j θ 0
    set τ := Complex.I * Complex.exp ((θ : ℂ) * I)
    have hq_diff : DifferentiableAt ℂ (q_hl D A) ζ :=
      hq_hol.differentiableAt (hopen_U.mem_nhds (hrad_mem θ))
    have hFw_diff : DifferentiableAt ℂ (Fw_hl D A w hw) ζ :=
      hFw_hol.differentiableAt (hopen_U.mem_nhds (hrad_mem θ))
    have hq_d1 := hasDerivAt_comp_complex_sh (γ := fun t : ℝ => radialPoint D j t 0)
      hq_diff (hasDerivAt_radialPoint_theta D j θ)
    have hFw_d1 := hasDerivAt_comp_complex_sh (γ := fun t : ℝ => radialPoint D j t 0)
      hFw_diff (hasDerivAt_radialPoint_theta D j θ)
    have hq_d2 : HasDerivAt (fun t : ℝ => q_hl D A (radialPoint D j t 0))
        (I * ∑' m : ℤ, ((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) θ := by
      simpa only [hQ_eq] using hQ_deriv θ
    have hFw_d2 : HasDerivAt (fun t : ℝ => Fw_hl D A w hw (radialPoint D j t 0))
        (I * ∑' m : ℤ, ((m : ℝ) : ℂ) * b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) θ := by
      simpa only [hF_eq] using hF_deriv θ
    have hq_eq' : deriv (q_hl D A) ζ * ((r : ℂ) * τ) =
        I * ∑' m : ℤ, ((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I) :=
      hq_d1.unique hq_d2
    have hFw_eq' : deriv (Fw_hl D A w hw) ζ * ((r : ℂ) * τ) =
        I * ∑' m : ℤ, ((m : ℝ) : ℂ) * b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I) :=
      hFw_d1.unique hFw_d2
    have hQ_val : (∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) = q_hl D A ζ :=
      congr_fun hQ_eq θ
    have hF_val : (∑' m : ℤ, b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) = Fw_hl D A w hw ζ :=
      congr_fun hF_eq θ
    rw [hQ_val, hF_val]
    calc
      (r : ℂ) * ((q_hl D A ζ * deriv (Fw_hl D A w hw) ζ - deriv (q_hl D A) ζ * Fw_hl D A w hw ζ) * τ ^ 2)
          = (q_hl D A ζ * (deriv (Fw_hl D A w hw) ζ * ((r : ℂ) * τ)) -
              (deriv (q_hl D A) ζ * ((r : ℂ) * τ)) * Fw_hl D A w hw ζ) * τ := by ring
      _ = (q_hl D A ζ * (I * ∑' m : ℤ, ((m : ℝ) : ℂ) * b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) -
            (I * ∑' m : ℤ, ((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) * Fw_hl D A w hw ζ) *
            (I * Complex.exp ((θ : ℂ) * I)) := by rw [hq_eq', hFw_eq']
      _ = (I * I) * Complex.exp ((θ : ℂ) * I) *
            (q_hl D A ζ * (∑' m : ℤ, ((m : ℝ) : ℂ) * b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) -
             (∑' m : ℤ, ((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) * Fw_hl D A w hw ζ) := by
            ring
      _ = -Complex.exp ((θ : ℂ) * I) *
            (q_hl D A ζ * (∑' m : ℤ, ((m : ℝ) : ℂ) * b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) -
             (∑' m : ℤ, ((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) * Fw_hl D A w hw ζ) := by
            rw [Complex.I_mul_I]; ring
  have hwronsk_int : IntervalIntegrable (fun θ : ℝ =>
      ((r : ℂ) * ((q_hl D A (radialPoint D j θ 0) * deriv (Fw_hl D A w hw) (radialPoint D j θ 0) -
          deriv (q_hl D A) (radialPoint D j θ 0) * Fw_hl D A w hw (radialPoint D j θ 0)) *
        (Complex.I * Complex.exp ((θ : ℂ) * I)) ^ 2))) MeasureTheory.volume 0 (2 * π) := by
    have hrad_cont : Continuous (fun θ : ℝ => radialPoint D j θ 0) := by
      unfold radialPoint
      exact continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
    have hq_cont := hq_hol.continuousOn.comp_continuous hrad_cont hrad_mem
    have hFw_cont := hFw_hol.continuousOn.comp_continuous hrad_cont hrad_mem
    have hq'_cont := (hq_hol.deriv hopen_U).continuousOn.comp_continuous hrad_cont hrad_mem
    have hFw'_cont := (hFw_hol.deriv hopen_U).continuousOn.comp_continuous hrad_cont hrad_mem
    have hτ_cont : Continuous (fun θ : ℝ => Complex.I * Complex.exp ((θ : ℂ) * I)) :=
      continuous_const.mul (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    exact (continuous_const.mul (((hq_cont.mul hFw'_cont).sub (hq'_cont.mul hFw_cont)).mul
      (hτ_cont.pow 2))).intervalIntegrable 0 (2 * π)
  have hre_comm := Complex.reCLM.intervalIntegral_comp_comm hwronsk_int
  change (∫ θ in (0 : ℝ)..(2 * π),
      ((r : ℂ) * ((q_hl D A (radialPoint D j θ 0) * deriv (Fw_hl D A w hw) (radialPoint D j θ 0) -
          deriv (q_hl D A) (radialPoint D j θ 0) * Fw_hl D A w hw (radialPoint D j θ 0)) *
        (Complex.I * Complex.exp ((θ : ℂ) * I)) ^ 2)).re) =
      (∫ θ in (0 : ℝ)..(2 * π),
        ((r : ℂ) * ((q_hl D A (radialPoint D j θ 0) * deriv (Fw_hl D A w hw) (radialPoint D j θ 0) -
            deriv (q_hl D A) (radialPoint D j θ 0) * Fw_hl D A w hw (radialPoint D j θ 0)) *
          (Complex.I * Complex.exp ((θ : ℂ) * I)) ^ 2))).re at hre_comm
  have hint_eq_C :
      (∫ θ in (0 : ℝ)..(2 * π),
        ((r : ℂ) * ((q_hl D A (radialPoint D j θ 0) * deriv (Fw_hl D A w hw) (radialPoint D j θ 0) -
            deriv (q_hl D A) (radialPoint D j θ 0) * Fw_hl D A w hw (radialPoint D j θ 0)) *
          (Complex.I * Complex.exp ((θ : ℂ) * I)) ^ 2))) =
      ((2 * π : ℝ) : ℂ) * ∑' m : ℤ, ((2 * (m : ℝ) + 1 : ℝ) : ℂ) * a m * b (-(m + 1)) := by
    rw [show (fun θ : ℝ =>
        ((r : ℂ) * ((q_hl D A (radialPoint D j θ 0) * deriv (Fw_hl D A w hw) (radialPoint D j θ 0) -
            deriv (q_hl D A) (radialPoint D j θ 0) * Fw_hl D A w hw (radialPoint D j θ 0)) *
          (Complex.I * Complex.exp ((θ : ℂ) * I)) ^ 2))) =
        fun θ : ℝ => -Complex.exp ((θ : ℂ) * I) *
          ((∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) *
           (∑' m : ℤ, ((m : ℝ) : ℂ) * b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) -
           (∑' m : ℤ, ((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) *
           (∑' m : ℤ, b m * Complex.exp ((m : ℂ) * (θ : ℂ) * I))) from funext hpt]
    exact hparseval
  have hlhs_eq :
      -(r / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), Kw_hl D A w hw j θ =
        2 * (∑' m : ℤ, ((2 * (m : ℝ) + 1 : ℝ) : ℂ) * a m * b (-(m + 1))).re := by
    have hKw_rew : (fun θ : ℝ => Kw_hl D A w hw j θ) =
        fun θ : ℝ => (-2 / r) * ((r : ℂ) * ((q_hl D A (radialPoint D j θ 0) *
            deriv (Fw_hl D A w hw) (radialPoint D j θ 0) -
            deriv (q_hl D A) (radialPoint D j θ 0) * Fw_hl D A w hw (radialPoint D j θ 0)) *
          (Complex.I * Complex.exp ((θ : ℂ) * I)) ^ 2)).re := by
      funext θ
      unfold Kw_hl
      rw [Complex.re_ofReal_mul]
      field_simp [hr_pos.ne']
    rw [hKw_rew, intervalIntegral.integral_const_mul, hre_comm, hint_eq_C, Complex.re_ofReal_mul]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp [hr_pos.ne', hpi]
  rw [hlhs_eq]
  have hsum_pos : Summable (fun k : ℕ =>
      ((2 * ((Int.ofNat k : ℤ) : ℝ) + 1 : ℝ) : ℂ) * a (Int.ofNat k) * b (-((Int.ofNat k : ℤ) + 1))) := by
    refine Summable.of_norm ?_
    let M : ℝ := ∑' l : ℕ, ‖α l‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((hu_m1.mul_left (2 * ‖c_r‖ ^ 2)).mul_right M)
    have hα_le : ‖α k‖ ≤ M := hα_l1.le_tsum k (fun _ _ => norm_nonneg _)
    have hneg : -((Int.ofNat k : ℤ) + 1) = Int.negSucc k := by rw [Int.ofNat_eq_natCast, Int.negSucc_eq]
    rw [hneg]
    simp only [a, b, fourierIntCoeff_sh, Int.ofNat_eq_natCast, Int.cast_natCast, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (k : ℝ) + 1),
      RCLike.norm_conj]
    have h1 : (2 * (k : ℝ) + 1) * (‖c_r‖ * ‖u_vec D A (⟨j, hj⟩, k)‖) ≤
        2 * ‖c_r‖ * (((k : ℝ) + 1) * ‖u_vec D A (⟨j, hj⟩, k)‖) := by
      nlinarith [norm_nonneg c_r, norm_nonneg (u_vec D A (⟨j, hj⟩, k))]
    have h2 : ‖c_r‖ * ‖α k‖ ≤ ‖c_r‖ * M := mul_le_mul_of_nonneg_left hα_le (norm_nonneg _)
    calc
      (2 * (k : ℝ) + 1) * (‖c_r‖ * ‖u_vec D A (⟨j, hj⟩, k)‖) * (‖c_r‖ * ‖α k‖)
          ≤ (2 * ‖c_r‖ * (((k : ℝ) + 1) * ‖u_vec D A (⟨j, hj⟩, k)‖)) * (‖c_r‖ * M) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * ‖c_r‖ ^ 2 * (((k : ℝ) + 1) * ‖u_vec D A (⟨j, hj⟩, k)‖) * M := by ring
  have hsum_neg : Summable (fun k : ℕ =>
      ((2 * ((Int.negSucc k : ℤ) : ℝ) + 1 : ℝ) : ℂ) * a (Int.negSucc k) * b (-((Int.negSucc k : ℤ) + 1))) := by
    refine Summable.of_norm ?_
    let M : ℝ := ∑' l : ℕ, ‖β l‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((hKu_m1.mul_left (2 * ‖c_r‖ ^ 2)).mul_right M)
    have hβ_le : ‖β k‖ ≤ M := hβ_l1.le_tsum k (fun _ _ => norm_nonneg _)
    have hpos : -((Int.negSucc k : ℤ) + 1) = Int.ofNat k := by rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; ring
    rw [hpos]
    simp only [a, b, fourierIntCoeff_sh, Int.cast_negSucc, Nat.cast_add, Nat.cast_one, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj]
    have habs : |2 * -((k : ℝ) + 1) + 1| = 2 * (k : ℝ) + 1 := by
      rw [show 2 * -((k : ℝ) + 1) + 1 = -(2 * (k : ℝ) + 1) by ring, abs_neg,
        abs_of_nonneg (by positivity)]
    rw [habs]
    have h1 : (2 * (k : ℝ) + 1) * (‖c_r‖ * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖) ≤
        2 * ‖c_r‖ * (((k : ℝ) + 1) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖) := by
      nlinarith [norm_nonneg c_r, norm_nonneg ((K_op D A (u_vec D A)) (⟨j, hj⟩, k))]
    have h2 : ‖c_r‖ * ‖β k‖ ≤ ‖c_r‖ * M := mul_le_mul_of_nonneg_left hβ_le (norm_nonneg _)
    calc
      (2 * (k : ℝ) + 1) * (‖c_r‖ * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖) * (‖c_r‖ * ‖β k‖)
          ≤ (2 * ‖c_r‖ * (((k : ℝ) + 1) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖)) * (‖c_r‖ * M) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = 2 * ‖c_r‖ ^ 2 * (((k : ℝ) + 1) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖) * M := by ring
  rw [tsum_int_eq_nat_add_negSucc_sh
      (f := fun m : ℤ => ((2 * (m : ℝ) + 1 : ℝ) : ℂ) * a m * b (-(m + 1))) hsum_pos hsum_neg,
    ← hsum_pos.tsum_add hsum_neg]
  have hre_tsum : (∑' k : ℕ,
      (((2 * ((Int.ofNat k : ℤ) : ℝ) + 1 : ℝ) : ℂ) * a (Int.ofNat k) * b (-((Int.ofNat k : ℤ) + 1)) +
       ((2 * ((Int.negSucc k : ℤ) : ℝ) + 1 : ℝ) : ℂ) * a (Int.negSucc k) * b (-((Int.negSucc k : ℤ) + 1)))).re =
      ∑' k : ℕ,
      (((2 * ((Int.ofNat k : ℤ) : ℝ) + 1 : ℝ) : ℂ) * a (Int.ofNat k) * b (-((Int.ofNat k : ℤ) + 1)) +
       ((2 * ((Int.negSucc k : ℤ) : ℝ) + 1 : ℝ) : ℂ) * a (Int.negSucc k) * b (-((Int.negSucc k : ℤ) + 1))).re :=
    Complex.reCLM.map_tsum (hsum_pos.add hsum_neg)
  rw [hre_tsum, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hneg : -((Int.ofNat k : ℤ) + 1) = Int.negSucc k := by rw [Int.ofNat_eq_natCast, Int.negSucc_eq]
  have hpos : -((Int.negSucc k : ℤ) + 1) = Int.ofNat k := by rw [Int.ofNat_eq_natCast, Int.negSucc_eq]; ring
  rw [hneg, hpos]
  simp only [a, b, fourierIntCoeff_sh, Int.ofNat_eq_natCast, Int.cast_natCast, Int.cast_negSucc,
    Nat.cast_add, Nat.cast_one]
  have hcomb :
      ((2 * (k : ℝ) + 1 : ℝ) : ℂ) * (c_r * starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k))) * (c_r * α k) +
      ((2 * -((k : ℝ) + 1) + 1 : ℝ) : ℂ) * (c_r * starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k))) * (c_r * β k) =
      ((2 * (((k : ℝ) + 1 / 2) / r) : ℝ) : ℂ) *
        (starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * α k -
         starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * β k) := by
    have hcoeff : ((2 * (k : ℝ) + 1 : ℝ) : ℂ) * (c_r * c_r) =
        ((2 * (((k : ℝ) + 1 / 2) / r) : ℝ) : ℂ) := by
      rw [hcr_sq, ← Complex.ofReal_mul]
      congr 1; ring
    have hcoeff2 : ((2 * -((k : ℝ) + 1) + 1 : ℝ) : ℂ) * (c_r * c_r) =
        -((2 * (((k : ℝ) + 1 / 2) / r) : ℝ) : ℂ) := by
      rw [hcr_sq, ← Complex.ofReal_mul, ← Complex.ofReal_neg]
      congr 1; ring
    calc
      ((2 * (k : ℝ) + 1 : ℝ) : ℂ) * (c_r * starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k))) * (c_r * α k) +
      ((2 * -((k : ℝ) + 1) + 1 : ℝ) : ℂ) * (c_r * starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k))) * (c_r * β k)
          = (((2 * (k : ℝ) + 1 : ℝ) : ℂ) * (c_r * c_r)) *
              (starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * α k) +
            (((2 * -((k : ℝ) + 1) + 1 : ℝ) : ℂ) * (c_r * c_r)) *
              (starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * β k) := by ring
      _ = ((2 * (((k : ℝ) + 1 / 2) / r) : ℝ) : ℂ) *
              (starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * α k) +
            (-((2 * (((k : ℝ) + 1 / 2) / r) : ℝ) : ℂ)) *
              (starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * β k) := by rw [hcoeff, hcoeff2]
      _ = ((2 * (((k : ℝ) + 1 / 2) / r) : ℝ) : ℂ) *
            (starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * α k -
             starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * β k) := by ring
  rw [hcomb, Complex.re_ofReal_mul]
  ring


/-!
## Section 4: Feynman–Hellmann Operator Radius Derivatives for `H_hl`, `q_hl`, and `Psi_hl`
-/

private lemma rpow_taylor_bound_sh {α δ t : ℝ} (hα : 1 / 2 ≤ α) (hδ : 0 ≤ δ)
    (ht1 : 1 / 2 ≤ t) (ht2 : t ≤ 1 + δ) :
    |t ^ α - 1 - α * (t - 1)| ≤ 4 * α ^ 2 * (1 + δ) ^ α * (t - 1) ^ 2 := by
  have hC1_bound : ∀ u ∈ Icc (1 / 2 : ℝ) (1 + δ),
      ‖(α - 1) * u ^ ((α - 1) - 1)‖ ≤ 4 * α * (1 + δ) ^ α := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le (by norm_num) hu.1
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg hu_pos.le _)]
    have habs : |α - 1| ≤ α := abs_le.mpr ⟨by linarith, by linarith⟩
    have hsplit : u ^ ((α - 1) - 1) = u ^ (-(3 / 2 : ℝ)) * u ^ (α - 1 / 2) := by
      rw [← Real.rpow_add hu_pos]
      congr 1; ring
    have hneg : u ^ (-(3 / 2 : ℝ)) ≤ 4 := by
      have h1 : u ^ (-(3 / 2 : ℝ)) ≤ (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) := by
        rw [Real.rpow_neg hu_pos.le, Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) _)
          (Real.rpow_le_rpow (by norm_num) hu.1 (by norm_num))
      have h2 : (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) ≤ 4 := by
        have hnn : 0 ≤ (1 / 2 : ℝ) ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (by norm_num) _
        have hsq : ((1 / 2 : ℝ) ^ (-(3 / 2 : ℝ))) ^ 2 = 8 := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by norm_num)]
          norm_num [Real.rpow_neg]
        nlinarith
      exact le_trans h1 h2
    have hpos_pow : u ^ (α - 1 / 2) ≤ (1 + δ) ^ α := by
      have h1 : u ^ (α - 1 / 2) ≤ (1 + δ) ^ (α - 1 / 2) :=
        Real.rpow_le_rpow hu_pos.le hu.2 (by linarith)
      have h2 : (1 + δ) ^ (α - 1 / 2) ≤ (1 + δ) ^ α :=
        Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      exact le_trans h1 h2
    have hprod : u ^ ((α - 1) - 1) ≤ 4 * (1 + δ) ^ α := by
      rw [hsplit]
      exact mul_le_mul hneg hpos_pow (Real.rpow_nonneg hu_pos.le _) (by norm_num)
    calc
      |α - 1| * u ^ ((α - 1) - 1)
          ≤ α * (4 * (1 + δ) ^ α) :=
            mul_le_mul habs hprod (Real.rpow_nonneg hu_pos.le _) (by linarith)
      _ = 4 * α * (1 + δ) ^ α := by ring
  have hmvt1 : ∀ s ∈ Icc (1 / 2 : ℝ) (1 + δ),
      |s ^ (α - 1) - 1| ≤ 4 * α * (1 + δ) ^ α * |s - 1| := by
    intro s hs
    have hderiv : ∀ u ∈ Icc (1 / 2 : ℝ) (1 + δ),
        HasDerivWithinAt (fun x : ℝ => x ^ (α - 1)) ((α - 1) * u ^ ((α - 1) - 1))
          (Icc (1 / 2 : ℝ) (1 + δ)) u := by
      intro u hu
      have hu_ne : u ≠ 0 := (lt_of_lt_of_le (by norm_num) hu.1).ne'
      exact (Real.hasDerivAt_rpow_const (p := α - 1) (Or.inl hu_ne)).hasDerivWithinAt
    have hle := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hC1_bound
      (convex_Icc _ _) (show (1 : ℝ) ∈ Icc (1 / 2 : ℝ) (1 + δ) from ⟨by norm_num, by linarith⟩) hs
    simpa only [Real.one_rpow, Real.norm_eq_abs] using hle
  let h : ℝ → ℝ := fun s => s ^ α - 1 - α * (s - 1)
  have huIcc_sub : uIcc 1 t ⊆ Icc (1 / 2 : ℝ) (1 + δ) :=
    Set.uIcc_subset_Icc ⟨by norm_num, by linarith⟩ ⟨ht1, ht2⟩
  have hderiv2 : ∀ s ∈ uIcc 1 t,
      HasDerivWithinAt h (α * (s ^ (α - 1) - 1)) (uIcc 1 t) s := by
    intro s hs
    have hs_pos : 0 < s := lt_of_lt_of_le (by norm_num) (huIcc_sub hs).1
    have h1 := Real.hasDerivAt_rpow_const (p := α) (Or.inl hs_pos.ne')
    have h2 : HasDerivAt (fun x : ℝ => α * (x - 1)) (α * 1) s :=
      ((hasDerivAt_id s).sub_const 1).const_mul α
    have h3 : HasDerivAt h (α * s ^ (α - 1) - 0 - α * 1) s :=
      ((h1.sub (hasDerivAt_const s (1 : ℝ))).sub h2)
    have h3' : HasDerivAt h (α * (s ^ (α - 1) - 1)) s := by
      convert h3 using 1; ring
    exact h3'.hasDerivWithinAt
  have hC2_bound : ∀ s ∈ uIcc 1 t,
      ‖α * (s ^ (α - 1) - 1)‖ ≤ 4 * α ^ 2 * (1 + δ) ^ α * |t - 1| := by
    intro s hs
    have hs_dist : |s - 1| ≤ |t - 1| := by
      rcases le_total 1 t with h1t | ht1'
      · rw [uIcc_of_le h1t] at hs
        rw [abs_of_nonneg (by linarith [hs.1]), abs_of_nonneg (by linarith)]
        linarith [hs.2]
      · rw [uIcc_of_ge ht1'] at hs
        rw [abs_of_nonpos (by linarith [hs.2]), abs_of_nonpos (by linarith)]
        linarith [hs.1]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
    calc
      α * |s ^ (α - 1) - 1|
          ≤ α * (4 * α * (1 + δ) ^ α * |s - 1|) :=
            mul_le_mul_of_nonneg_left (hmvt1 s (huIcc_sub hs)) (by linarith)
      _ = 4 * α ^ 2 * (1 + δ) ^ α * |s - 1| := by ring
      _ ≤ 4 * α ^ 2 * (1 + δ) ^ α * |t - 1| :=
            mul_le_mul_of_nonneg_left hs_dist (by positivity)
  have hmvt2 := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv2 hC2_bound
    (convex_uIcc 1 t) left_mem_uIcc right_mem_uIcc
  have hh1 : h 1 = 0 := by simp [h]
  rw [hh1, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, ← sq, sq_abs] at hmvt2
  exact hmvt2

private def diskIdxProdEquiv_sh (n : ℕ) (A : Finset (Fin n)) :
    (({ j : Fin n // j ∈ A } × { i : Fin n // i ∈ A }) × (ℕ × ℕ)) ≃
      (DiskIdx n A × DiskIdx n A) where
  toFun p := ((p.1.1, p.2.2), (p.1.2, p.2.1))
  invFun q := ((q.1.1, q.2.1), (q.2.2, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

private def alphaExp_sh {n : ℕ} {A : Finset (Fin n)} (j : Fin n)
    (p : DiskIdx n A × DiskIdx n A) : ℝ :=
  if p.1.1.1 = j ∧ p.2.1.1 ≠ j then (p.1.2 : ℝ) + 1 / 2
  else if p.1.1.1 ≠ j ∧ p.2.1.1 = j then (p.2.2 : ℝ) + 1 / 2
  else 0

private lemma W_entry_hs_sh {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ a b : Fin n, a ≠ b → lam * (D.radius a + D.radius b) < dist (D.center a) (D.center b)) :
    Summable (fun p : DiskIdx n A × DiskIdx n A =>
      (lam ^ (alphaExp_sh j p) * ‖K_entry D A p‖) ^ 2) := by
  have hlam0 : 0 < lam := by linarith
  rw [← (diskIdxProdEquiv_sh n A).summable_iff]
  refine (summable_prod_of_fintype_nonneg_sh (fun _ => sq_nonneg _) fun ab => ?_).1
  rcases ab with ⟨a, b⟩
  by_cases hab : a.1 = b.1
  · have hzero : (fun kl : ℕ × ℕ =>
        (lam ^ (alphaExp_sh j (diskIdxProdEquiv_sh n A ((a, b), kl))) *
          ‖K_entry D A (diskIdxProdEquiv_sh n A ((a, b), kl))‖) ^ 2) = fun _ => (0 : ℝ) := by
      funext kl
      simp [diskIdxProdEquiv_sh, K_entry, hab]
    rw [hzero]; exact summable_zero
  · by_cases haj : a.1 = j
    · have hbj : b.1 ≠ j := fun h => hab (haj.trans h.symm)
      have heq : (fun kl : ℕ × ℕ =>
          (lam ^ (alphaExp_sh j (diskIdxProdEquiv_sh n A ((a, b), kl))) *
            ‖K_entry D A (diskIdxProdEquiv_sh n A ((a, b), kl))‖) ^ 2) =
          fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center a.1) (D.center b.1)
            (D.radius b.1) (lam * D.radius a.1)‖ ^ 2 := by
        funext kl
        change (lam ^ (alphaExp_sh j ((a, kl.2), (b, kl.1))) *
            ‖K_entry D A ((a, kl.2), (b, kl.1))‖) ^ 2 = _
        have hal : alphaExp_sh j ((a, kl.2), (b, kl.1)) = (kl.2 : ℝ) + 1 / 2 := by
          simp [alphaExp_sh, haj, hbj]
        rw [hal]
        have hK : ((lam ^ ((kl.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * K_entry D A ((a, kl.2), (b, kl.1)) =
            hlEntry (kl.1 + 1) (kl.2 + 1) (D.center a.1) (D.center b.1)
              (D.radius b.1) (lam * D.radius a.1) := by
          simp only [K_entry, hab, ↓reduceIte, hlEntry_succ_succ]
          rw [Real.mul_rpow hlam0.le (D.radius_pos a.1).le]
          simp only [Complex.ofReal_mul]; ring
        rw [← hK, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _)]
      rw [heq]
      have hsep : D.radius b.1 + lam * D.radius a.1 < dist (D.center a.1) (D.center b.1) := by
        have h1 := hlam_sep a.1 b.1 hab
        have h2 : D.radius b.1 < lam * D.radius b.1 := by nlinarith [D.radius_pos b.1]
        linarith
      exact (hlEntry_sq_summable_and_le (D.radius_pos b.1) (mul_pos hlam0 (D.radius_pos a.1)) hsep).1
    · by_cases hbj : b.1 = j
      · have heq : (fun kl : ℕ × ℕ =>
            (lam ^ (alphaExp_sh j (diskIdxProdEquiv_sh n A ((a, b), kl))) *
              ‖K_entry D A (diskIdxProdEquiv_sh n A ((a, b), kl))‖) ^ 2) =
            fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center a.1) (D.center b.1)
              (lam * D.radius b.1) (D.radius a.1)‖ ^ 2 := by
          funext kl
          change (lam ^ (alphaExp_sh j ((a, kl.2), (b, kl.1))) *
              ‖K_entry D A ((a, kl.2), (b, kl.1))‖) ^ 2 = _
          have hal : alphaExp_sh j ((a, kl.2), (b, kl.1)) = (kl.1 : ℝ) + 1 / 2 := by
            simp [alphaExp_sh, haj, hbj]
          rw [hal]
          have hK : ((lam ^ ((kl.1 : ℝ) + 1 / 2) : ℝ) : ℂ) * K_entry D A ((a, kl.2), (b, kl.1)) =
              hlEntry (kl.1 + 1) (kl.2 + 1) (D.center a.1) (D.center b.1)
                (lam * D.radius b.1) (D.radius a.1) := by
            simp only [K_entry, hab, ↓reduceIte, hlEntry_succ_succ]
            rw [Real.mul_rpow hlam0.le (D.radius_pos b.1).le]
            simp only [Complex.ofReal_mul]; ring
          rw [← hK, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _)]
        rw [heq]
        have hsep : lam * D.radius b.1 + D.radius a.1 < dist (D.center a.1) (D.center b.1) := by
          have h1 := hlam_sep a.1 b.1 hab
          have h2 : D.radius a.1 < lam * D.radius a.1 := by nlinarith [D.radius_pos a.1]
          linarith
        exact (hlEntry_sq_summable_and_le (mul_pos hlam0 (D.radius_pos b.1))
          (D.radius_pos a.1) hsep).1
      · have heq : (fun kl : ℕ × ℕ =>
            (lam ^ (alphaExp_sh j (diskIdxProdEquiv_sh n A ((a, b), kl))) *
              ‖K_entry D A (diskIdxProdEquiv_sh n A ((a, b), kl))‖) ^ 2) =
            fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center a.1) (D.center b.1)
              (D.radius b.1) (D.radius a.1)‖ ^ 2 := by
          funext kl
          change (lam ^ (alphaExp_sh j ((a, kl.2), (b, kl.1))) *
              ‖K_entry D A ((a, kl.2), (b, kl.1))‖) ^ 2 = _
          have hal : alphaExp_sh j ((a, kl.2), (b, kl.1)) = 0 := by simp [alphaExp_sh, haj, hbj]
          rw [hal, Real.rpow_zero, one_mul]
          simp [K_entry, hab]
        rw [heq]
        have hsep : D.radius b.1 + D.radius a.1 < dist (D.center a.1) (D.center b.1) := by
          rw [add_comm]; exact D.disjoint a.1 b.1 hab
        exact (hlEntry_sq_summable_and_le (D.radius_pos b.1) (D.radius_pos a.1) hsep).1

private lemma K_entry_withRadius_eq_sh {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) {r : ℝ} (hr_pos : 0 < r)
    (hr_sep : ∀ k, k ≠ j → r + D.radius k < dist (D.center j) (D.center k))
    (p : DiskIdx n A × DiskIdx n A) :
    K_entry (D.withRadius j r hr_pos hr_sep) A p =
      (((r / D.radius j) ^ (alphaExp_sh j p) : ℝ) : ℂ) * K_entry D A p := by
  rcases p with ⟨⟨a, l⟩, ⟨b, k⟩⟩
  have hr₀ : 0 < D.radius j := D.radius_pos j
  by_cases hab : a.1 = b.1
  · simp [K_entry, hab]
  · by_cases haj : a.1 = j
    · have hbj : b.1 ≠ j := fun h => hab (haj.trans h.symm)
      have hal : alphaExp_sh j ((a, l), (b, k)) = (l : ℝ) + 1 / 2 := by simp [alphaExp_sh, haj, hbj]
      rw [hal]
      simp only [K_entry, hab, ↓reduceIte, DiskFamily.withRadius, hlEntry_succ_succ]
      rw [haj, Function.update_self, Function.update_of_ne hbj, Real.div_rpow hr_pos.le hr₀.le]
      have hcancel : ((r ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) /
          ((D.radius j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) *
          ((D.radius j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) =
          ((r ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) :=
        div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr₀ _).ne')
      simp only [Complex.ofReal_div, Complex.ofReal_mul]
      calc
        (-1 : ℂ) ^ l * (Nat.choose (k + l) l : ℂ) *
            (((D.radius b.1 ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) * ((r ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ)) /
            (D.center j - D.center b.1) ^ (k + l + 1)
            = (-1 : ℂ) ^ l * (Nat.choose (k + l) l : ℂ) *
                (((D.radius b.1 ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
                  (((r ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) /
                    ((D.radius j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) *
                    ((D.radius j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ))) /
                (D.center j - D.center b.1) ^ (k + l + 1) := by rw [hcancel]
        _ = ((r ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) / ((D.radius j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) *
              ((-1 : ℂ) ^ l * (Nat.choose (k + l) l : ℂ) *
                (((D.radius b.1 ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
                  ((D.radius j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ)) /
                (D.center j - D.center b.1) ^ (k + l + 1)) := by ring
    · by_cases hbj : b.1 = j
      · have hal : alphaExp_sh j ((a, l), (b, k)) = (k : ℝ) + 1 / 2 := by simp [alphaExp_sh, haj, hbj]
        rw [hal]
        simp only [K_entry, hab, ↓reduceIte, DiskFamily.withRadius, hlEntry_succ_succ]
        rw [hbj, Function.update_self, Function.update_of_ne haj, Real.div_rpow hr_pos.le hr₀.le]
        have hcancel : ((r ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) /
            ((D.radius j ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
            ((D.radius j ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) =
            ((r ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) :=
          div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr₀ _).ne')
        simp only [Complex.ofReal_div, Complex.ofReal_mul]
        calc
          (-1 : ℂ) ^ l * (Nat.choose (k + l) l : ℂ) *
              (((r ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) * ((D.radius a.1 ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ)) /
              (D.center a.1 - D.center j) ^ (k + l + 1)
              = (-1 : ℂ) ^ l * (Nat.choose (k + l) l : ℂ) *
                  ((((r ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) /
                      ((D.radius j ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
                      ((D.radius j ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ)) *
                    ((D.radius a.1 ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ)) /
                  (D.center a.1 - D.center j) ^ (k + l + 1) := by rw [hcancel]
          _ = ((r ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) / ((D.radius j ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
                ((-1 : ℂ) ^ l * (Nat.choose (k + l) l : ℂ) *
                  (((D.radius j ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
                    ((D.radius a.1 ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ)) /
                  (D.center a.1 - D.center j) ^ (k + l + 1)) := by ring
      · have hal : alphaExp_sh j ((a, l), (b, k)) = 0 := by simp [alphaExp_sh, haj, hbj]
        rw [hal, Real.rpow_zero, Complex.ofReal_one, one_mul]
        simp only [K_entry, hab, ↓reduceIte, DiskFamily.withRadius,
          Function.update_of_ne haj, Function.update_of_ne hbj]


private lemma unionSet_withRadius_eq_sh {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) {r : ℝ} (hr_pos : 0 < r)
    (hr_sep : ∀ k, k ≠ j → r + D.radius k < dist (D.center j) (D.center k)) :
    (D.withRadius j r hr_pos hr_sep).unionSet A =
      D.unionSet (A.erase j) ∪ closedBall (D.center j) r := by
  ext z
  simp only [DiskFamily.unionSet, DiskFamily.disk, DiskFamily.withRadius,
    mem_iUnion, mem_union, exists_prop, Finset.mem_erase]
  constructor
  · rintro ⟨k, hkA, hz⟩
    by_cases hkj : k = j
    · subst hkj; right; simpa using hz
    · left; exact ⟨k, ⟨hkj, hkA⟩, by simpa [Function.update_of_ne hkj] using hz⟩
  · rintro (⟨k, ⟨hkj, hkA⟩, hz⟩ | hz)
    · exact ⟨k, hkA, by simpa [Function.update_of_ne hkj] using hz⟩
    · exact ⟨j, hj, by simpa using hz⟩

private def K'_entry_sh {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    (p : DiskIdx n A × DiskIdx n A) : ℂ :=
  ((alphaExp_sh j p / D.radius j : ℝ) : ℂ) * K_entry D A p

private lemma K'_entry_hs_sh {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) :
    Summable (fun p : DiskIdx n A × DiskIdx n A => ‖K'_entry_sh D A j p‖ ^ 2) := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hW_hs := W_entry_hs_sh D A j hlam1 hlam_sep
  let b_mid : ℝ := (1 + lam) / 2
  have hb1 : 1 < b_mid := by dsimp [b_mid]; linarith
  have hbl : b_mid < lam := by dsimp [b_mid]; linarith
  have hr₀_pos : 0 < D.radius j := D.radius_pos j
  let C₁ : ℝ := (1 / Real.log (lam / b_mid)) / D.radius j
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
    (hW_hs.mul_left (C₁ ^ 2))
  have hα0 : 0 ≤ alphaExp_sh j p := by
    unfold alphaExp_sh
    split_ifs <;> positivity
  have hlin := mul_rpow_le_const_mul_rpow_sh hb1 hbl hα0
  have hb_ge : 1 ≤ b_mid ^ (alphaExp_sh j p) := Real.one_le_rpow hb1.le hα0
  have hα_le : alphaExp_sh j p ≤ (1 / Real.log (lam / b_mid)) * lam ^ (alphaExp_sh j p) :=
    le_trans (le_mul_of_one_le_right hα0 hb_ge) hlin
  have hnorm : ‖K'_entry_sh D A j p‖ ≤ C₁ * (lam ^ (alphaExp_sh j p) * ‖K_entry D A p‖) := by
    rw [show ‖K'_entry_sh D A j p‖ = (alphaExp_sh j p / D.radius j) * ‖K_entry D A p‖ by
      simp only [K'_entry_sh, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hα0 hr₀_pos.le)]]
    calc
      (alphaExp_sh j p / D.radius j) * ‖K_entry D A p‖
          ≤ (((1 / Real.log (lam / b_mid)) * lam ^ (alphaExp_sh j p)) / D.radius j) *
              ‖K_entry D A p‖ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hα_le hr₀_pos.le)
              (norm_nonneg _)
      _ = C₁ * (lam ^ (alphaExp_sh j p) * ‖K_entry D A p‖) := by dsimp [C₁]; ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rwa [mul_pow] at hsq

private def K'_op_sh {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) :
    DiskHilbert n A →L[ℂ] DiskHilbert n A :=
  hsOp (K'_entry_sh D A j) (K'_entry_hs_sh D A j)

private lemma hasDerivAt_oneAddAdjointComp_sh
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Kfun : ℝ → (H →L[ℂ] H)} {K' : H →L[ℂ] H} {r₀ : ℝ}
    (hK : HasDerivAt Kfun K' r₀) :
    HasDerivAt (fun r => oneAddAdjointComp (Kfun r))
      (K'.adjoint.comp (Kfun r₀) + (Kfun r₀).adjoint.comp K') r₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslopeK := hasDerivAt_iff_tendsto_slope.mp hK
  have hK_cont : Tendsto Kfun (𝓝[≠] r₀) (𝓝 (Kfun r₀)) :=
    hK.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hadj_cont : Continuous (fun T : H →L[ℂ] H => T.adjoint) :=
    ContinuousLinearMap.adjoint.continuous
  have hslopeK_adj : Tendsto (fun r => (slope Kfun r₀ r).adjoint) (𝓝[≠] r₀)
      (𝓝 K'.adjoint) := (hadj_cont.tendsto K').comp hslopeK
  have hprod1 : Tendsto (fun r => (slope Kfun r₀ r).adjoint.comp (Kfun r)) (𝓝[≠] r₀)
      (𝓝 (K'.adjoint.comp (Kfun r₀))) :=
    hslopeK_adj.mul hK_cont
  have hprod2 : Tendsto (fun r => (Kfun r₀).adjoint.comp (slope Kfun r₀ r)) (𝓝[≠] r₀)
      (𝓝 ((Kfun r₀).adjoint.comp K')) :=
    tendsto_const_nhds.mul hslopeK
  refine (hprod1.add hprod2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (_hr : r ≠ r₀)
  have hB_sub : oneAddAdjointComp (Kfun r) - oneAddAdjointComp (Kfun r₀) =
      ((Kfun r).adjoint - (Kfun r₀).adjoint).comp (Kfun r) +
      (Kfun r₀).adjoint.comp (Kfun r - Kfun r₀) := by
    simp only [oneAddAdjointComp]
    apply ContinuousLinearMap.ext
    intro x
    simp only [sub_apply, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hadj_real_smul : ∀ (c : ℝ) (T : H →L[ℂ] H), (c • T).adjoint = c • T.adjoint := by
    intro c T
    have h1 : c • T = (c : ℂ) • T := by
      apply ContinuousLinearMap.ext; intro x
      exact (algebraMap_smul ℂ c (T x)).symm
    have h2 : c • T.adjoint = (c : ℂ) • T.adjoint := by
      apply ContinuousLinearMap.ext; intro x
      exact (algebraMap_smul ℂ c (T.adjoint x)).symm
    rw [h1, h2, map_smulₛₗ, Complex.conj_ofReal]
  symm
  rw [slope_def_module, hB_sub, smul_add]
  have h1 : (r - r₀)⁻¹ • ((Kfun r).adjoint - (Kfun r₀).adjoint).comp (Kfun r) =
      (slope Kfun r₀ r).adjoint.comp (Kfun r) := by
    rw [slope_def_module, hadj_real_smul, map_sub]
    apply ContinuousLinearMap.ext; intro x; simp
  have h2 : (r - r₀)⁻¹ • (Kfun r₀).adjoint.comp (Kfun r - Kfun r₀) =
      (Kfun r₀).adjoint.comp (slope Kfun r₀ r) := by
    rw [slope_def_module]
    apply ContinuousLinearMap.ext; intro x
    simp only [smul_apply, ContinuousLinearMap.comp_apply]
    rw [← algebraMap_smul ℂ (r - r₀)⁻¹ ((Kfun r₀).adjoint ((Kfun r - Kfun r₀) x)),
      ← algebraMap_smul ℂ (r - r₀)⁻¹ ((Kfun r - Kfun r₀) x), map_smul]
  rw [h1, h2]

private lemma hs_row_mul_summable_sh {ι : Type*} {G : ι × ι → ℂ}
    (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2)) (x : lp (fun _ : ι => ℂ) 2) (q : ι) :
    Summable (fun ik : ι => G (q, ik) * x ik) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ik => ?_)
    (((hG.prod_factor q).add (lp2_summable_norm_sq_sh x)).div_const 2))
  rw [norm_mul]
  nlinarith [sq_nonneg (‖G (q, ik)‖ - ‖x ik‖)]

private lemma hasDerivAt_Kfun_radius_sh {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    {lam₀ lam r_min r_max : ℝ}
    (hlam1 : 1 < lam) (hlam_lt : lam < lam₀)
    (hlam₀_sep : ∀ a b : Fin n, a ≠ b →
      lam₀ * (D.radius a + D.radius b) < dist (D.center a) (D.center b))
    (hr_min_eq : r_min = D.radius j / 2)
    (hr_max_eq : r_max = (lam₀ / lam) * D.radius j)
    (hsep : ∀ r ∈ Ioo r_min r_max,
      ∀ k, k ≠ j → r + D.radius k < dist (D.center j) (D.center k)) :
    let Kfun : ℝ → (DiskHilbert n A →L[ℂ] DiskHilbert n A) := fun r =>
      if hr : r ∈ Ioo r_min r_max then
        K_op (D.withRadius j r (lt_trans (by rw [hr_min_eq]; exact half_pos (D.radius_pos j)) hr.1)
          (hsep r hr)) A
      else 0
    HasDerivAt Kfun (K'_op_sh D A j) (D.radius j) := by
  intro Kfun
  set r₀ : ℝ := D.radius j
  have hr₀_pos : 0 < r₀ := D.radius_pos j
  have hlam_pos : 0 < lam := by linarith
  have hlam_sep : ∀ a b : Fin n, a ≠ b →
      lam * (D.radius a + D.radius b) < dist (D.center a) (D.center b) := by
    intro a b hab
    have h1 := hlam₀_sep a b hab
    have hpos : 0 < D.radius a + D.radius b := add_pos (D.radius_pos a) (D.radius_pos b)
    nlinarith
  have hW_hs := W_entry_hs_sh D A j hlam1 hlam_sep
  have hr₀_mem : r₀ ∈ Ioo r_min r_max := by
    rw [hr_min_eq, hr_max_eq]
    refine ⟨half_lt_self hr₀_pos, ?_⟩
    have hq : 1 < lam₀ / lam := (one_lt_div hlam_pos).mpr hlam_lt
    nlinarith
  have hK_r₀ : Kfun r₀ = K_op D A := by
    simp only [Kfun, hr₀_mem, ↓reduceDIte]
    have hD_eq : D.withRadius j r₀ (lt_trans (by rw [hr_min_eq]; exact half_pos hr₀_pos) hr₀_mem.1)
        (hsep r₀ hr₀_mem) = D := by
      cases D with
      | mk center radius radius_pos disjoint =>
        simp only [DiskFamily.withRadius, r₀]
        congr 1; ext k
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [Function.update_of_ne hkj]
    rw [hD_eq]
  let b_mid : ℝ := (1 + lam) / 2
  have hb1 : 1 < b_mid := by dsimp [b_mid]; linarith
  have hbl : b_mid < lam := by dsimp [b_mid]; linarith
  let δ : ℝ := min (1 / 4 : ℝ) (min ((b_mid - 1) / 2) ((lam₀ / lam - 1) / 2))
  have hδ_pos : 0 < δ := by
    have hq1 : 1 < lam₀ / lam := (one_lt_div hlam_pos).mpr hlam_lt
    have hinner : (0 : ℝ) < min ((b_mid - 1) / 2) ((lam₀ / lam - 1) / 2) :=
      lt_min (by linarith) (by linarith)
    exact lt_min (by norm_num : (0 : ℝ) < 1 / 4) hinner
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lt_b : 1 + δ < b_mid := by
    have h1 : δ ≤ (b_mid - 1) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hδ_lt_q : 1 + δ < lam₀ / lam := by
    have h1 : δ ≤ (lam₀ / lam - 1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have h1δ_lt_lam : 1 + δ < lam := lt_trans hδ_lt_b hbl
  have h1δ_gt1 : 1 < 1 + δ := by linarith
  let C₂ : ℝ := (4 * (4 / (Real.log (lam / (1 + δ))) ^ 2) / r₀ ^ 2) *
      Real.sqrt (∑' p : DiskIdx n A × DiskIdx n A,
        (lam ^ (alphaExp_sh j p) * ‖K_entry D A p‖) ^ 2)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min (δ * r₀) (ε / (C₂ + 1))
  have hη_pos : 0 < η := lt_min (mul_pos hδ_pos hr₀_pos) (div_pos hε (by linarith))
  have hIoo_nhds : Ioo (r₀ - η) (r₀ + η) ∈ 𝓝 r₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hmem_punct : ({r₀}ᶜ ∩ Ioo (r₀ - η) (r₀ + η)) ∈ 𝓝[≠] r₀ :=
    inter_mem_nhdsWithin _ hIoo_nhds
  filter_upwards [hmem_punct] with r ⟨hr_ne, hr_Ioo⟩
  have hr_abs : |r - r₀| < η := abs_lt.mpr ⟨by linarith [hr_Ioo.1], by linarith [hr_Ioo.2]⟩
  have hr_abs_δ : |r - r₀| ≤ δ * r₀ := le_trans hr_abs.le (min_le_left _ _)
  have ht1 : 1 / 2 ≤ r / r₀ := by
    have h1 : -(δ * r₀) ≤ r - r₀ := (abs_le.mp hr_abs_δ).1
    rw [le_div_iff₀ hr₀_pos]; nlinarith
  have ht2 : r / r₀ ≤ 1 + δ := by
    have h2 : r - r₀ ≤ δ * r₀ := (abs_le.mp hr_abs_δ).2
    rw [div_le_iff₀ hr₀_pos]; nlinarith
  have hr_in : r ∈ Ioo r_min r_max := by
    rw [hr_min_eq, hr_max_eq]
    constructor
    · have h1 : -(δ * r₀) ≤ r - r₀ := (abs_le.mp hr_abs_δ).1; nlinarith
    · have h2 : r - r₀ ≤ δ * r₀ := (abs_le.mp hr_abs_δ).2; nlinarith
  let E : DiskIdx n A × DiskIdx n A → ℂ := fun p =>
    ((((r / r₀) ^ (alphaExp_sh j p) - 1 - alphaExp_sh j p * (r / r₀ - 1) : ℝ) : ℂ)) * K_entry D A p
  set M_err : ℝ := 4 * (4 / (Real.log (lam / (1 + δ))) ^ 2) / r₀ ^ 2 * (r - r₀) ^ 2
  have hM_nn : 0 ≤ M_err := by positivity
  have hE_bd : ∀ p : DiskIdx n A × DiskIdx n A,
      ‖E p‖ ≤ M_err * (lam ^ (alphaExp_sh j p) * ‖K_entry D A p‖) := by
    intro p
    by_cases hα0 : alphaExp_sh j p = 0
    · simp only [E, hα0, Real.rpow_zero, sub_self, zero_mul, Complex.ofReal_zero, norm_zero]
      positivity
    · have hα_half : 1 / 2 ≤ alphaExp_sh j p := by
        unfold alphaExp_sh at hα0 ⊢
        split_ifs at hα0 ⊢
        · linarith [Nat.cast_nonneg (α := ℝ) p.1.2]
        · linarith [Nat.cast_nonneg (α := ℝ) p.2.2]
        · exact (hα0 rfl).elim
      have htay := rpow_taylor_bound_sh hα_half hδ_pos.le ht1 ht2
      have hsq_rpow := sq_mul_rpow_le_const_mul_rpow_sh (α := alphaExp_sh j p) h1δ_gt1 h1δ_lt_lam
        (by linarith)
      have htr : (r / r₀ - 1) ^ 2 = (r - r₀) ^ 2 / r₀ ^ 2 := by
        have : r / r₀ - 1 = (r - r₀) / r₀ := by field_simp [hr₀_pos.ne']
        rw [this, div_pow]
      rw [show ‖E p‖ = |(r / r₀) ^ (alphaExp_sh j p) - 1 - alphaExp_sh j p * (r / r₀ - 1)| *
          ‖K_entry D A p‖ by simp only [E, norm_mul, Complex.norm_real, Real.norm_eq_abs]]
      calc
        |(r / r₀) ^ (alphaExp_sh j p) - 1 - alphaExp_sh j p * (r / r₀ - 1)| * ‖K_entry D A p‖
            ≤ (4 * (alphaExp_sh j p) ^ 2 * (1 + δ) ^ (alphaExp_sh j p) * (r / r₀ - 1) ^ 2) *
                ‖K_entry D A p‖ := mul_le_mul_of_nonneg_right htay (norm_nonneg _)
        _ = 4 * ((alphaExp_sh j p) ^ 2 * (1 + δ) ^ (alphaExp_sh j p)) *
              ((r - r₀) ^ 2 / r₀ ^ 2) * ‖K_entry D A p‖ := by rw [htr]; ring
        _ ≤ 4 * ((4 / (Real.log (lam / (1 + δ))) ^ 2) * lam ^ (alphaExp_sh j p)) *
              ((r - r₀) ^ 2 / r₀ ^ 2) * ‖K_entry D A p‖ := by
              have hnn : 0 ≤ (r - r₀) ^ 2 / r₀ ^ 2 := by positivity
              have h1 := mul_le_mul_of_nonneg_left hsq_rpow (by norm_num : (0 : ℝ) ≤ 4)
              have h2 := mul_le_mul_of_nonneg_right h1 hnn
              exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = M_err * (lam ^ (alphaExp_sh j p) * ‖K_entry D A p‖) := by dsimp [M_err]; ring
  have hE_hs : Summable (fun p : DiskIdx n A × DiskIdx n A => ‖E p‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) (hW_hs.mul_left (M_err ^ 2))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hE_bd p) 2
    rwa [mul_pow] at hsq
  have hOp_eq : Kfun r - Kfun r₀ - (r - r₀) • K'_op_sh D A j = hsOp E hE_hs := by
    apply ContinuousLinearMap.ext
    intro x
    ext q
    let hr_pos_r : 0 < r := lt_trans (by rw [hr_min_eq]; exact half_pos hr₀_pos) hr_in.1
    let Dr := D.withRadius j r hr_pos_r (hsep r hr_in)
    have hK_r_eq : Kfun r = K_op Dr A := by simp only [Kfun, hr_in, ↓reduceDIte, Dr]
    rw [sub_apply, sub_apply, smul_apply, hK_r_eq, hK_r₀]
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
      K_op_apply, K'_op_sh, hsOp_apply]
    have hrow_r := hs_row_mul_summable_sh (K_entry_hs Dr A) x q
    have hrow_0 := hs_row_mul_summable_sh (K_entry_hs D A) x q
    have hrow_d : Summable (fun ik : DiskIdx n A =>
        ((r - r₀ : ℝ) : ℂ) * (K'_entry_sh D A j (q, ik) * x ik)) :=
      (hs_row_mul_summable_sh (K'_entry_hs_sh D A j) x q).mul_left _
    rw [← tsum_mul_left, ← hrow_r.tsum_sub hrow_0, ← (hrow_r.sub hrow_0).tsum_sub hrow_d]
    refine tsum_congr fun ik => ?_
    rw [K_entry_withRadius_eq_sh D A j hr_pos_r (hsep r hr_in) (q, ik)]
    have hscalar : ((r : ℂ) - (r₀ : ℂ)) * ((alphaExp_sh j (q, ik) / D.radius j : ℝ) : ℂ) =
        ((alphaExp_sh j (q, ik) * (r / r₀ - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 1
      have : D.radius j = r₀ := rfl
      rw [this]
      field_simp [hr₀_pos.ne']
    simp only [E, K'_entry_sh, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination -hscalar * K_entry D A (q, ik) * x ik
  have hE_norm : ‖Kfun r - Kfun r₀ - (r - r₀) • K'_op_sh D A j‖ ≤ C₂ * (r - r₀) ^ 2 := by
    rw [hOp_eq]
    refine le_trans (hsOp_norm_le E hE_hs) ?_
    have htsum_le : (∑' p : DiskIdx n A × DiskIdx n A, ‖E p‖ ^ 2) ≤
        M_err ^ 2 * ∑' p : DiskIdx n A × DiskIdx n A,
          (lam ^ (alphaExp_sh j p) * ‖K_entry D A p‖) ^ 2 := by
      rw [← tsum_mul_left]
      refine hE_hs.tsum_le_tsum (fun p => ?_) (hW_hs.mul_left (M_err ^ 2))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hE_bd p) 2
      rwa [mul_pow] at hsq
    calc
      Real.sqrt (∑' p, ‖E p‖ ^ 2)
          ≤ Real.sqrt (M_err ^ 2 * ∑' p, (lam ^ (alphaExp_sh j p) * ‖K_entry D A p‖) ^ 2) :=
            Real.sqrt_le_sqrt htsum_le
      _ = M_err * Real.sqrt (∑' p, (lam ^ (alphaExp_sh j p) * ‖K_entry D A p‖) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM_nn]
      _ = C₂ * (r - r₀) ^ 2 := by dsimp [C₂, M_err]; ring
  have hr_sub_ne : r - r₀ ≠ 0 := sub_ne_zero.mpr hr_ne
  have hslope_eq : slope Kfun r₀ r - K'_op_sh D A j =
      (r - r₀)⁻¹ • (Kfun r - Kfun r₀ - (r - r₀) • K'_op_sh D A j) := by
    symm
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hr_sub_ne, one_smul, slope_def_module]
  rw [dist_eq_norm, hslope_eq, norm_smul, Real.norm_eq_abs, abs_inv]
  have hpos_abs : 0 < |r - r₀| := abs_pos.mpr hr_sub_ne
  calc
    |r - r₀|⁻¹ * ‖Kfun r - Kfun r₀ - (r - r₀) • K'_op_sh D A j‖
        ≤ |r - r₀|⁻¹ * (C₂ * (r - r₀) ^ 2) :=
          mul_le_mul_of_nonneg_left hE_norm (inv_nonneg.mpr hpos_abs.le)
    _ = C₂ * |r - r₀| := by
          rw [← sq_abs (r - r₀)]
          field_simp [hpos_abs.ne']
    _ ≤ C₂ * η := mul_le_mul_of_nonneg_left hr_abs.le hC₂_nn
    _ ≤ C₂ * (ε / (C₂ + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₂_nn
    _ < ε := by
          have h1 : C₂ / (C₂ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          calc
            C₂ * (ε / (C₂ + 1)) = (C₂ / (C₂ + 1)) * ε := by ring
            _ < 1 * ε := mul_lt_mul_of_pos_right h1 hε
            _ = ε := one_mul ε


/-- `lp2Conj` packaged as an `ℝ`-continuous linear isometry on `DiskHilbert n A`. -/
private def lp2ConjRLM {n : ℕ} {A : Finset (Fin n)} :
    DiskHilbert n A →L[ℝ] DiskHilbert n A :=
  LinearMap.mkContinuous
    { toFun := lp2Conj
      map_add' := fun x y => by ext p; simp [lp2Conj_apply]
      map_smul' := fun c x => by
        ext p
        simp only [lp2Conj_apply, RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply,
          Complex.real_smul, map_mul, Complex.conj_ofReal] }
    1 (fun x => by rw [one_mul]; exact (lp2Conj_norm x).le)

private lemma hasDerivAt_lp2Conj_sh {n : ℕ} {A : Finset (Fin n)}
    {f : ℝ → DiskHilbert n A} {f' : DiskHilbert n A} {r₀ : ℝ}
    (hf : HasDerivAt f f' r₀) :
    HasDerivAt (fun r => lp2Conj (f r)) (lp2Conj f') r₀ :=
  lp2ConjRLM.hasFDerivAt.comp_hasDerivAt r₀ hf

private lemma hasDerivAt_clm_apply_sh
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {T : ℝ → (H →L[ℂ] H)} {T' : H →L[ℂ] H} {x : ℝ → H} {x' : H} {r₀ : ℝ}
    (hT : HasDerivAt T T' r₀) (hx : HasDerivAt x x' r₀) :
    HasDerivAt (fun r => T r (x r)) (T' (x r₀) + T r₀ x') r₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslopeT := hasDerivAt_iff_tendsto_slope.mp hT
  have hslopex := hasDerivAt_iff_tendsto_slope.mp hx
  have hx_tend : Tendsto x (𝓝[≠] r₀) (𝓝 (x r₀)) :=
    hx.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have heval : Continuous (fun p : (H →L[ℂ] H) × H => p.1 p.2) :=
    isBoundedBilinearMap_apply.continuous
  have h1 : Tendsto (fun r => (slope T r₀ r) (x r)) (𝓝[≠] r₀) (𝓝 (T' (x r₀))) :=
    (heval.tendsto (T', x r₀)).comp (hslopeT.prodMk_nhds hx_tend)
  have h2 : Tendsto (fun r => T r₀ (slope x r₀ r)) (𝓝[≠] r₀) (𝓝 (T r₀ x')) :=
    ((T r₀).continuous.tendsto x').comp hslopex
  refine (h1.add h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (_hr : r ≠ r₀)
  have hdiff : T r (x r) - T r₀ (x r₀) = (T r - T r₀) (x r) + T r₀ (x r - x r₀) := by
    simp only [sub_apply, map_sub]; abel
  symm
  rw [slope_def_module, hdiff, smul_add]
  have ha : (r - r₀)⁻¹ • (T r - T r₀) (x r) = (slope T r₀ r) (x r) := by
    rw [slope_def_module, smul_apply]
  have hb : (r - r₀)⁻¹ • T r₀ (x r - x r₀) = T r₀ (slope x r₀ r) := by
    rw [slope_def_module, ← algebraMap_smul ℂ (r - r₀)⁻¹ (T r₀ (x r - x r₀)),
      ← algebraMap_smul ℂ (r - r₀)⁻¹ (x r - x r₀), map_smul]
  rw [ha, hb]

private lemma hasDerivAt_inner_complex_sh
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {f g : ℝ → H} {f' g' : H} {r₀ : ℝ}
    (hf : HasDerivAt f f' r₀) (hg : HasDerivAt g g' r₀) :
    HasDerivAt (fun r => ⟪f r, g r⟫_ℂ) (⟪f', g r₀⟫_ℂ + ⟪f r₀, g'⟫_ℂ) r₀ := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hslopef := hasDerivAt_iff_tendsto_slope.mp hf
  have hslopeg := hasDerivAt_iff_tendsto_slope.mp hg
  have hg_tend : Tendsto g (𝓝[≠] r₀) (𝓝 (g r₀)) :=
    hg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun r => ⟪slope f r₀ r, g r⟫_ℂ) (𝓝[≠] r₀) (𝓝 ⟪f', g r₀⟫_ℂ) :=
    hslopef.inner hg_tend
  have h2 : Tendsto (fun r => ⟪f r₀, slope g r₀ r⟫_ℂ) (𝓝[≠] r₀) (𝓝 ⟪f r₀, g'⟫_ℂ) :=
    tendsto_const_nhds.inner hslopeg
  refine (h1.add h2).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r (_hr : r ≠ r₀)
  have hdiff : ⟪f r, g r⟫_ℂ - ⟪f r₀, g r₀⟫_ℂ = ⟪f r - f r₀, g r⟫_ℂ + ⟪f r₀, g r - g r₀⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right]; ring
  symm
  rw [slope_def_module, hdiff, smul_add]
  have ha : (r - r₀)⁻¹ • ⟪f r - f r₀, g r⟫_ℂ = ⟪slope f r₀ r, g r⟫_ℂ := by
    rw [slope_def_module, ← algebraMap_smul ℂ (r - r₀)⁻¹ (f r - f r₀),
      inner_smul_left, Complex.coe_algebraMap, Complex.conj_ofReal, Complex.real_smul]
  have hb : (r - r₀)⁻¹ • ⟪f r₀, g r - g r₀⟫_ℂ = ⟪f r₀, slope g r₀ r⟫_ℂ := by
    rw [slope_def_module, ← algebraMap_smul ℂ (r - r₀)⁻¹ (g r - g r₀),
      inner_smul_right, Complex.coe_algebraMap, Complex.real_smul]
  rw [ha, hb]

private lemma hasDerivAt_norm_sq_complex_sh {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ => ‖g s‖ ^ 2) (2 * (starRingEnd ℂ (g t) * g').re) t := by
  have hre : HasDerivAt (fun s => (g s).re) g'.re t := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have him : HasDerivAt (fun s => (g s).im) g'.im t := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hsum := (hre.pow 2).add (him.pow 2)
  have hfun : (fun s : ℝ => ‖g s‖ ^ 2) = fun s => (g s).re ^ 2 + (g s).im ^ 2 := by
    funext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
  rw [hfun]
  convert hsum using 1
  simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Weighted diagonal operator `N_j` preserves `ℓ²` for any `D_λ`-exponentially decaying vector. -/
private lemma weighted_memLp_of_exp_decay_sh {n : ℕ} {A : Finset (Fin n)} (j : Fin n)
    {lam : ℝ} (hlam1 : 1 < lam) (c : DiskHilbert n A)
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2) :
    Memℓp (fun p : DiskIdx n A =>
      if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * c p else 0) 2 := by
  let b_mid : ℝ := (1 + lam) / 2
  have hb1 : 1 < b_mid := by dsimp [b_mid]; linarith
  have hbl : b_mid < lam := by dsimp [b_mid]; linarith
  have hb0 : 0 < b_mid := by linarith
  have hlam0 : 0 < lam := by linarith
  rw [lp2_memLp_iff_sh]
  refine (summable_prod_of_fintype_nonneg_sh (fun _ => sq_nonneg _) fun a => ?_).1
  by_cases haj : a.1 = j
  · obtain ⟨C, _hC0, hC⟩ := exp_decay_norm_le_sh hlam1 hc
    have hgeom : Summable (fun k : ℕ => (b_mid⁻¹) ^ k) :=
      summable_geometric_of_lt_one (inv_nonneg.mpr hb0.le) (inv_lt_one_of_one_lt₀ hb1)
    let M : ℝ := C ^ 2 * (4 / (Real.log (lam / b_mid)) ^ 2) * lam ^ (-(1 / 2 : ℝ))
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (hgeom.mul_left M)
    simp only [haj, ↓reduceIte, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 / 2), mul_pow]
    have hck := hC (a, k)
    have hsq_rpow := sq_mul_rpow_le_const_mul_rpow_sh hb1 hbl (α := (k : ℝ) + 1 / 2) (by positivity)
    have hck2 : ‖c (a, k)‖ ^ 2 ≤ C ^ 2 * lam ^ (-(2 * ((k : ℝ) + 1 / 2))) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hck 2
      rw [mul_pow, ← Real.rpow_natCast (lam ^ _) 2, ← Real.rpow_mul hlam0.le] at h1
      convert h1 using 2; congr 1; ring
    have hpow_comb : lam ^ ((k : ℝ) + 1 / 2) * lam ^ (-(2 * ((k : ℝ) + 1 / 2))) =
        lam ^ (-((k : ℝ) + 1 / 2)) := by
      rw [← Real.rpow_add hlam0]; congr 1; ring
    have hpow_le : lam ^ (-((k : ℝ) + 1 / 2)) ≤ lam ^ (-(1 / 2 : ℝ)) * (b_mid⁻¹) ^ k := by
      have hlamk : lam ^ (-(k : ℝ)) = (lam⁻¹) ^ k := by
        rw [Real.rpow_neg hlam0.le, Real.rpow_natCast, inv_pow]
      rw [show -((k : ℝ) + 1 / 2) = -(1 / 2 : ℝ) + (-(k : ℝ)) by ring,
        Real.rpow_add hlam0, hlamk]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (inv_nonneg.mpr hlam0.le) (inv_anti₀ hb0 hbl.le) k)
        (Real.rpow_nonneg hlam0.le _)
    have hb_ge1 : 1 ≤ b_mid ^ ((k : ℝ) + 1 / 2) := Real.one_le_rpow hb1.le (by positivity)
    have hk2 : ((k : ℝ) + 1 / 2) ^ 2 ≤
        (4 / (Real.log (lam / b_mid)) ^ 2) * lam ^ ((k : ℝ) + 1 / 2) :=
      le_trans (le_mul_of_one_le_right (sq_nonneg _) hb_ge1) hsq_rpow
    calc
      ((k : ℝ) + 1 / 2) ^ 2 * ‖c (a, k)‖ ^ 2
          ≤ ((4 / (Real.log (lam / b_mid)) ^ 2) * lam ^ ((k : ℝ) + 1 / 2)) *
              (C ^ 2 * lam ^ (-(2 * ((k : ℝ) + 1 / 2)))) :=
            mul_le_mul hk2 hck2 (sq_nonneg _) (by positivity)
      _ = C ^ 2 * (4 / (Real.log (lam / b_mid)) ^ 2) *
            (lam ^ ((k : ℝ) + 1 / 2) * lam ^ (-(2 * ((k : ℝ) + 1 / 2)))) := by ring
      _ = C ^ 2 * (4 / (Real.log (lam / b_mid)) ^ 2) * lam ^ (-((k : ℝ) + 1 / 2)) := by
            rw [hpow_comb]
      _ ≤ C ^ 2 * (4 / (Real.log (lam / b_mid)) ^ 2) * (lam ^ (-(1 / 2 : ℝ)) * (b_mid⁻¹) ^ k) :=
            mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = M * (b_mid⁻¹) ^ k := by dsimp [M]; ring
  · simp [haj]

/-- Fundamental commutator identity `r_j • K' x = N_j (K x) + K (N_j x)` for any decaying `x`. -/
private lemma weighted_K'_comm_sh {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    (x : DiskHilbert n A)
    (hx : Memℓp (fun p : DiskIdx n A =>
      if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * x p else 0) 2)
    (hKx : Memℓp (fun p : DiskIdx n A =>
      if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * (K_op D A x) p else 0) 2) :
    (D.radius j : ℂ) • (K'_op_sh D A j x) =
      (⟨_, hKx⟩ : DiskHilbert n A) + K_op D A ⟨_, hx⟩ := by
  have hr₀_pos : 0 < D.radius j := D.radius_pos j
  ext ⟨a, l⟩
  simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
    K'_op_sh, hsOp_apply, K_op_apply]
  change (D.radius j : ℂ) * ∑' ik : DiskIdx n A, K'_entry_sh D A j ((a, l), ik) * x ik =
    (if a.1 = j then (((l : ℝ) + 1 / 2 : ℝ) : ℂ) * (K_op D A x) (a, l) else 0) +
    ∑' ik : DiskIdx n A, K_entry D A ((a, l), ik) *
      (if ik.1.1 = j then (((ik.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * x ik else 0)
  rw [← tsum_mul_left]
  by_cases haj : a.1 = j
  · simp only [haj, ↓reduceIte, K_op_apply]
    have hzero_fn : ∀ ik : DiskIdx n A, K_entry D A ((a, l), ik) *
        (if ik.1.1 = j then (((ik.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * x ik else 0) = 0 := by
      rintro ⟨b, k⟩
      by_cases hbj : b.1 = j
      · simp [K_entry, haj, hbj]
      · simp [hbj]
    simp only [hzero_fn, tsum_zero, add_zero]
    rw [← tsum_mul_left]
    refine tsum_congr fun ⟨b, k⟩ => ?_
    by_cases hbj : b.1 = j
    · simp [K'_entry_sh, K_entry, haj, hbj]
    · have hal : alphaExp_sh j ((a, l), (b, k)) = (l : ℝ) + 1 / 2 := by simp [alphaExp_sh, haj, hbj]
      have hcancel : (D.radius j : ℂ) * ((alphaExp_sh j ((a, l), (b, k)) / D.radius j : ℝ) : ℂ) =
          (((l : ℝ) + 1 / 2 : ℝ) : ℂ) := by
        rw [hal, Complex.ofReal_div]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
      simp only [K'_entry_sh]
      calc
        (D.radius j : ℂ) * (((alphaExp_sh j ((a, l), (b, k)) / D.radius j : ℝ) : ℂ) *
            K_entry D A ((a, l), (b, k)) * x (b, k))
            = ((D.radius j : ℂ) * ((alphaExp_sh j ((a, l), (b, k)) / D.radius j : ℝ) : ℂ)) *
                K_entry D A ((a, l), (b, k)) * x (b, k) := by ring
        _ = (((l : ℝ) + 1 / 2 : ℝ) : ℂ) * (K_entry D A ((a, l), (b, k)) * x (b, k)) := by
              rw [hcancel]; ring
  · simp only [haj, ↓reduceIte, zero_add]
    refine tsum_congr fun ⟨b, k⟩ => ?_
    by_cases hbj : b.1 = j
    · have hal : alphaExp_sh j ((a, l), (b, k)) = (k : ℝ) + 1 / 2 := by simp [alphaExp_sh, haj, hbj]
      have hcancel : (D.radius j : ℂ) * ((alphaExp_sh j ((a, l), (b, k)) / D.radius j : ℝ) : ℂ) =
          (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by
        rw [hal, Complex.ofReal_div]
        exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
      simp only [K'_entry_sh, hbj, ↓reduceIte]
      calc
        (D.radius j : ℂ) * (((alphaExp_sh j ((a, l), (b, k)) / D.radius j : ℝ) : ℂ) *
            K_entry D A ((a, l), (b, k)) * x (b, k))
            = ((D.radius j : ℂ) * ((alphaExp_sh j ((a, l), (b, k)) / D.radius j : ℝ) : ℂ)) *
                K_entry D A ((a, l), (b, k)) * x (b, k) := by ring
        _ = K_entry D A ((a, l), (b, k)) *
              ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) * x (b, k)) := by
              rw [hcancel]; ring
    · have hal : alphaExp_sh j ((a, l), (b, k)) = 0 := by simp [alphaExp_sh, haj, hbj]
      simp [K'_entry_sh, hal, hbj]

private lemma weighted_inner_tsum_sh {n : ℕ} {A : Finset (Fin n)} {j : Fin n} (hj : j ∈ A)
    (x y : DiskHilbert n A)
    (hx : Memℓp (fun p : DiskIdx n A =>
      if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * x p else 0) 2) :
    ⟪(⟨_, hx⟩ : DiskHilbert n A), y⟫_ℂ =
      ∑' k : ℕ, (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (starRingEnd ℂ (x (⟨j, hj⟩, k)) * y (⟨j, hj⟩, k)) := by
  let Nx : DiskHilbert n A := ⟨_, hx⟩
  rw [lp2_inner_eq_tsum_sh]
  have hsum_all : Summable (fun p : DiskIdx n A => starRingEnd ℂ (Nx p) * y p) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      (((lp2_summable_norm_sq_sh Nx).add (lp2_summable_norm_sq_sh y)).div_const 2))
    rw [norm_mul, RCLike.norm_conj]
    nlinarith [sq_nonneg (‖Nx p‖ - ‖y p‖)]
  rw [hsum_all.tsum_prod, tsum_fintype]
  have hsingle : (∑ a : { a : Fin n // a ∈ A },
      ∑' k : ℕ, starRingEnd ℂ (Nx (a, k)) * y (a, k)) =
      ∑' k : ℕ, starRingEnd ℂ (Nx (⟨j, hj⟩, k)) * y (⟨j, hj⟩, k) := by
    refine Finset.sum_eq_single (⟨j, hj⟩ : { a : Fin n // a ∈ A }) (fun a _ ha => ?_)
      (fun h => (h (Finset.mem_univ _)).elim)
    have haj : a.1 ≠ j := fun h => ha (Subtype.ext h)
    have hzero : ∀ k : ℕ, starRingEnd ℂ (Nx (a, k)) * y (a, k) = 0 := fun k => by
      change starRingEnd ℂ (if a.1 = j then _ else 0) * y (a, k) = 0
      simp [haj]
    simp only [hzero, tsum_zero]
  rw [hsingle]
  refine tsum_congr fun k => ?_
  change starRingEnd ℂ (if j = j then (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * x (⟨j, hj⟩, k) else 0) *
    y (⟨j, hj⟩, k) = _
  simp only [↓reduceIte, map_mul, Complex.conj_ofReal]
  ring

private lemma weighted_selfAdj_sh {n : ℕ} {A : Finset (Fin n)} (j : Fin n)
    (x y : DiskHilbert n A)
    (hx : Memℓp (fun p : DiskIdx n A =>
      if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * x p else 0) 2)
    (hy : Memℓp (fun p : DiskIdx n A =>
      if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * y p else 0) 2) :
    ⟪(⟨_, hx⟩ : DiskHilbert n A), y⟫_ℂ = ⟪x, (⟨_, hy⟩ : DiskHilbert n A)⟫_ℂ := by
  rw [lp2_inner_eq_tsum_sh, lp2_inner_eq_tsum_sh]
  refine tsum_congr fun p => ?_
  change starRingEnd ℂ (if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * x p else 0) * y p =
    starRingEnd ℂ (x p) * (if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * y p else 0)
  by_cases hp : p.1.1 = j
  · simp only [hp, ↓reduceIte, map_mul, Complex.conj_ofReal]; ring
  · simp [hp]


/-- Radius derivative of `r ↦ phi_vec (D.withRadius j r) A w` in `DiskHilbert n A`. -/
private lemma hasDerivAt_phifun_radius_sh {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    {w : ℂ} (hw : w ∉ D.unionSet A)
    {lam₀ lam r_min r_max : ℝ}
    (hlam1 : 1 < lam) (hlam_lt : lam < lam₀)
    (hlam₀_w : ∀ a ∈ A, lam₀ * D.radius a < dist w (D.center a))
    (hr_min_eq : r_min = D.radius j / 2)
    (hr_max_eq : r_max = (lam₀ / lam) * D.radius j)
    (hsep : ∀ r ∈ Ioo r_min r_max,
      ∀ k, k ≠ j → r + D.radius k < dist (D.center j) (D.center k))
    (hw_r : ∀ r (hr : r ∈ Ioo r_min r_max),
      w ∉ (D.withRadius j r (lt_trans (by rw [hr_min_eq]; exact half_pos (D.radius_pos j)) hr.1)
        (hsep r hr)).unionSet A) :
    let phifun : ℝ → DiskHilbert n A := fun r =>
      if hr : r ∈ Ioo r_min r_max then
        phi_vec (D.withRadius j r (lt_trans (by rw [hr_min_eq]; exact half_pos (D.radius_pos j)) hr.1)
          (hsep r hr)) A w (hw_r r hr)
      else 0
    let hlam_w : ∀ a ∈ A, lam * D.radius a < dist w (D.center a) := fun a ha =>
      lt_trans (mul_lt_mul_of_pos_right hlam_lt (D.radius_pos a)) (hlam₀_w a ha)
    let Nphi : DiskHilbert n A :=
      ⟨_, weighted_memLp_of_exp_decay_sh j hlam1 (phi_vec D A w hw) (phi_vec_scaled_memLp D A hlam1 hlam_w)⟩
    HasDerivAt phifun ((((D.radius j)⁻¹ : ℝ) : ℂ) • Nphi) (D.radius j) := by
  intro phifun hlam_w Nphi
  set r₀ : ℝ := D.radius j
  have hr₀_pos : 0 < r₀ := D.radius_pos j
  have hlam_pos : 0 < lam := by linarith
  have hphi_sc := phi_vec_scaled_memLp D A hlam1 hlam_w
  have hW_sum : Summable (fun p : DiskIdx n A => (lam ^ ((p.2 : ℝ) + 1 / 2) * ‖phi_entry D A w p‖) ^ 2) := by
    rw [lp2_memLp_iff_sh] at hphi_sc
    refine hphi_sc.congr fun p => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hlam_pos.le _)]
  have hr₀_mem : r₀ ∈ Ioo r_min r_max := by
    rw [hr_min_eq, hr_max_eq]
    refine ⟨half_lt_self hr₀_pos, ?_⟩
    have hq : 1 < lam₀ / lam := (one_lt_div hlam_pos).mpr hlam_lt
    nlinarith
  have hphi_r₀ : phifun r₀ = phi_vec D A w hw := by
    simp only [phifun, hr₀_mem, ↓reduceDIte]
    ext ⟨a, k⟩
    simp only [phi_vec_apply, phi_entry, DiskFamily.withRadius]
    by_cases haj : a.1 = j
    · subst haj; simp [r₀]
    · simp [Function.update_of_ne haj]
  let b_mid : ℝ := (1 + lam) / 2
  have hb1 : 1 < b_mid := by dsimp [b_mid]; linarith
  have hbl : b_mid < lam := by dsimp [b_mid]; linarith
  let δ : ℝ := min (1 / 4 : ℝ) (min ((b_mid - 1) / 2) ((lam₀ / lam - 1) / 2))
  have hδ_pos : 0 < δ := by
    have hq1 : 1 < lam₀ / lam := (one_lt_div hlam_pos).mpr hlam_lt
    exact lt_min (by norm_num : (0 : ℝ) < 1 / 4) (lt_min (by linarith) (by linarith))
  have hδ_le1 : δ ≤ 1 / 4 := min_le_left _ _
  have hδ_lt_b : 1 + δ < b_mid := by
    have h1 : δ ≤ (b_mid - 1) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
    linarith
  have hδ_lt_q : 1 + δ < lam₀ / lam := by
    have h1 : δ ≤ (lam₀ / lam - 1) / 2 := le_trans (min_le_right _ _) (min_le_right _ _)
    linarith
  have h1δ_lt_lam : 1 + δ < lam := lt_trans hδ_lt_b hbl
  have h1δ_gt1 : 1 < 1 + δ := by linarith
  let C₂ : ℝ := (4 * (4 / (Real.log (lam / (1 + δ))) ^ 2) / r₀ ^ 2) *
      Real.sqrt (∑' p : DiskIdx n A, (lam ^ ((p.2 : ℝ) + 1 / 2) * ‖phi_entry D A w p‖) ^ 2)
  have hC₂_nn : 0 ≤ C₂ := by positivity
  rw [hasDerivAt_iff_tendsto_slope, Metric.tendsto_nhds]
  intro ε hε
  let η : ℝ := min (δ * r₀) (ε / (C₂ + 1))
  have hη_pos : 0 < η := lt_min (mul_pos hδ_pos hr₀_pos) (div_pos hε (by linarith))
  have hmem_punct : ({r₀}ᶜ ∩ Ioo (r₀ - η) (r₀ + η)) ∈ 𝓝[≠] r₀ :=
    inter_mem_nhdsWithin _ (Ioo_mem_nhds (by linarith) (by linarith))
  filter_upwards [hmem_punct] with r ⟨hr_ne, hr_Ioo⟩
  have hr_abs : |r - r₀| < η := abs_lt.mpr ⟨by linarith [hr_Ioo.1], by linarith [hr_Ioo.2]⟩
  have hr_abs_δ : |r - r₀| ≤ δ * r₀ := le_trans hr_abs.le (min_le_left _ _)
  have ht1 : 1 / 2 ≤ r / r₀ := by
    have h1 : -(δ * r₀) ≤ r - r₀ := (abs_le.mp hr_abs_δ).1
    rw [le_div_iff₀ hr₀_pos]; nlinarith
  have ht2 : r / r₀ ≤ 1 + δ := by
    have h2 : r - r₀ ≤ δ * r₀ := (abs_le.mp hr_abs_δ).2
    rw [div_le_iff₀ hr₀_pos]; nlinarith
  have hr_in : r ∈ Ioo r_min r_max := by
    rw [hr_min_eq, hr_max_eq]
    constructor
    · have h1 : -(δ * r₀) ≤ r - r₀ := (abs_le.mp hr_abs_δ).1; nlinarith
    · have h2 : r - r₀ ≤ δ * r₀ := (abs_le.mp hr_abs_δ).2; nlinarith
  set M_err : ℝ := 4 * (4 / (Real.log (lam / (1 + δ))) ^ 2) / r₀ ^ 2 * (r - r₀) ^ 2
  have hM_nn : 0 ≤ M_err := by positivity
  let diff_vec : DiskHilbert n A := phifun r - phifun r₀ - (r - r₀) • ((((r₀⁻¹ : ℝ) : ℂ) • Nphi))
  have hdiff_bd : ∀ p : DiskIdx n A,
      ‖diff_vec p‖ ≤ M_err * (lam ^ ((p.2 : ℝ) + 1 / 2) * ‖phi_entry D A w p‖) := by
    rintro ⟨a, k⟩
    have hr_pos_r : 0 < r := lt_trans (by rw [hr_min_eq]; exact half_pos hr₀_pos) hr_in.1
    have hval : diff_vec (a, k) =
        if a.1 = j then
          ((((r / r₀) ^ ((k : ℝ) + 1 / 2) - 1 - ((k : ℝ) + 1 / 2) * (r / r₀ - 1) : ℝ) : ℂ)) *
            phi_entry D A w (a, k)
        else 0 := by
      dsimp only [diff_vec]
      rw [lp.coeFn_sub, lp.coeFn_sub, lp.coeFn_smul, lp.coeFn_smul]
      simp only [Pi.sub_apply, Pi.smul_apply, Complex.real_smul, smul_eq_mul, hphi_r₀,
        phifun, hr_in, ↓reduceDIte, phi_vec_apply]
      change phi_entry (D.withRadius j r _ _) A w (a, k) - phi_entry D A w (a, k) -
        ((r - r₀ : ℝ) : ℂ) * (((r₀⁻¹ : ℝ) : ℂ) *
          (if a.1 = j then (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * phi_entry D A w (a, k) else 0)) = _
      by_cases haj : a.1 = j
      · simp only [haj, ↓reduceIte]
        have hphi_scale : phi_entry (D.withRadius j r hr_pos_r (hsep r hr_in)) A w (a, k) =
            (((r / r₀) ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) * phi_entry D A w (a, k) := by
          simp only [phi_entry, DiskFamily.withRadius, haj, Function.update_self]
          rw [Real.div_rpow hr_pos_r.le hr₀_pos.le, Complex.ofReal_div]
          have hne : ((r₀ ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) ≠ 0 :=
            Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr₀_pos _).ne'
          have : D.radius j = r₀ := rfl
          rw [this]
          have hcancel : ((r ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) /
              ((r₀ ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
              ((r₀ ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) =
              ((r ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) := div_mul_cancel₀ _ hne
          calc
            ((r ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) / (w - D.center j) ^ (k + 1)
                = (((r ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) / ((r₀ ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
                    ((r₀ ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ)) / (w - D.center j) ^ (k + 1) := by rw [hcancel]
            _ = ((r ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) / ((r₀ ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
                  (((r₀ ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) / (w - D.center j) ^ (k + 1)) := by ring
        rw [hphi_scale]
        have hscalar : ((r - r₀ : ℝ) : ℂ) * (((r₀⁻¹ : ℝ) : ℂ) * (((k : ℝ) + 1 / 2 : ℝ) : ℂ)) =
            ((((k : ℝ) + 1 / 2) * (r / r₀ - 1) : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
          congr 1; field_simp [hr₀_pos.ne']
        simp only [Complex.ofReal_sub, Complex.ofReal_one] at hscalar ⊢
        linear_combination -hscalar * phi_entry D A w (a, k)
      · simp only [haj, ↓reduceIte, mul_zero, sub_zero]
        simp only [phi_entry, DiskFamily.withRadius, Function.update_of_ne haj, sub_self]
    rw [hval]
    by_cases haj : a.1 = j
    · simp only [haj, ↓reduceIte, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have hα_half : (1 / 2 : ℝ) ≤ (k : ℝ) + 1 / 2 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      have htay := rpow_taylor_bound_sh hα_half hδ_pos.le ht1 ht2
      have hsq_rpow := sq_mul_rpow_le_const_mul_rpow_sh (α := (k : ℝ) + 1 / 2) h1δ_gt1 h1δ_lt_lam
        (by linarith)
      have htr : (r / r₀ - 1) ^ 2 = (r - r₀) ^ 2 / r₀ ^ 2 := by
        have : r / r₀ - 1 = (r - r₀) / r₀ := by field_simp [hr₀_pos.ne']
        rw [this, div_pow]
      calc
        |(r / r₀) ^ ((k : ℝ) + 1 / 2) - 1 - ((k : ℝ) + 1 / 2) * (r / r₀ - 1)| * ‖phi_entry D A w (a, k)‖
            ≤ (4 * ((k : ℝ) + 1 / 2) ^ 2 * (1 + δ) ^ ((k : ℝ) + 1 / 2) * (r / r₀ - 1) ^ 2) *
                ‖phi_entry D A w (a, k)‖ := mul_le_mul_of_nonneg_right htay (norm_nonneg _)
        _ = 4 * (((k : ℝ) + 1 / 2) ^ 2 * (1 + δ) ^ ((k : ℝ) + 1 / 2)) *
              ((r - r₀) ^ 2 / r₀ ^ 2) * ‖phi_entry D A w (a, k)‖ := by rw [htr]; ring
        _ ≤ 4 * ((4 / (Real.log (lam / (1 + δ))) ^ 2) * lam ^ ((k : ℝ) + 1 / 2)) *
              ((r - r₀) ^ 2 / r₀ ^ 2) * ‖phi_entry D A w (a, k)‖ := by
              have hnn : 0 ≤ (r - r₀) ^ 2 / r₀ ^ 2 := by positivity
              have h1 := mul_le_mul_of_nonneg_left hsq_rpow (by norm_num : (0 : ℝ) ≤ 4)
              have h2 := mul_le_mul_of_nonneg_right h1 hnn
              exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = M_err * (lam ^ ((k : ℝ) + 1 / 2) * ‖phi_entry D A w (a, k)‖) := by dsimp [M_err]; ring
    · simp only [haj, ↓reduceIte, norm_zero]
      positivity
  have hdiff_norm : ‖diff_vec‖ ≤ C₂ * (r - r₀) ^ 2 := by
    have hsq_le : ‖diff_vec‖ ^ 2 ≤ (C₂ * (r - r₀) ^ 2) ^ 2 := by
      rw [lp2_norm_sq_eq_tsum_sh]
      have htsum_le : (∑' p : DiskIdx n A, ‖diff_vec p‖ ^ 2) ≤
          M_err ^ 2 * ∑' p : DiskIdx n A, (lam ^ ((p.2 : ℝ) + 1 / 2) * ‖phi_entry D A w p‖) ^ 2 := by
        rw [← tsum_mul_left]
        refine (lp2_summable_norm_sq_sh diff_vec).tsum_le_tsum (fun p => ?_) (hW_sum.mul_left (M_err ^ 2))
        have hsq := pow_le_pow_left₀ (norm_nonneg _) (hdiff_bd p) 2
        rwa [mul_pow] at hsq
      have hC_sq : (C₂ * (r - r₀) ^ 2) ^ 2 =
          M_err ^ 2 * ∑' p : DiskIdx n A, (lam ^ ((p.2 : ℝ) + 1 / 2) * ‖phi_entry D A w p‖) ^ 2 := by
        dsimp only [C₂, M_err]
        rw [mul_pow, mul_pow, Real.sq_sqrt (tsum_nonneg fun _ => sq_nonneg _)]
        ring
      linarith
    nlinarith [norm_nonneg diff_vec, mul_nonneg hC₂_nn (sq_nonneg (r - r₀))]
  have hr_sub_ne : r - r₀ ≠ 0 := sub_ne_zero.mpr hr_ne
  have hslope_eq : slope phifun r₀ r - ((((r₀⁻¹ : ℝ) : ℂ) • Nphi)) =
      (r - r₀)⁻¹ • diff_vec := by
    symm
    dsimp only [diff_vec]
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hr_sub_ne, one_smul, slope_def_module]
  rw [dist_eq_norm, hslope_eq, norm_smul, Real.norm_eq_abs, abs_inv]
  have hpos_abs : 0 < |r - r₀| := abs_pos.mpr hr_sub_ne
  calc
    |r - r₀|⁻¹ * ‖diff_vec‖ ≤ |r - r₀|⁻¹ * (C₂ * (r - r₀) ^ 2) :=
      mul_le_mul_of_nonneg_left hdiff_norm (inv_nonneg.mpr hpos_abs.le)
    _ = C₂ * |r - r₀| := by rw [← sq_abs (r - r₀)]; field_simp [hpos_abs.ne']
    _ ≤ C₂ * η := mul_le_mul_of_nonneg_left hr_abs.le hC₂_nn
    _ ≤ C₂ * (ε / (C₂ + 1)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC₂_nn
    _ < ε := by
      have h1 : C₂ / (C₂ + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
      calc
        C₂ * (ε / (C₂ + 1)) = (C₂ / (C₂ + 1)) * ε := by ring
        _ < 1 * ε := mul_lt_mul_of_pos_right h1 hε
        _ = ε := one_mul ε


/-- Helper: `r₀ • v'_vec = N_j (v_vec D A)`. -/
private lemma r0_smul_v'_eq_Nv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) :
    let r₀ : ℝ := D.radius j
    let v'_vec : DiskHilbert n A :=
      (((2 * Real.sqrt r₀)⁻¹ : ℝ) : ℂ) • lp.single 2 (⟨j, hj⟩, 0) (1 : ℂ)
    have hv_mem : Memℓp (fun p : DiskIdx n A =>
        if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * v_vec D A p else 0) 2 := by
      rw [lp2_memLp_iff_sh]
      refine summable_of_ne_finset_zero (s := {(⟨j, hj⟩, 0)}) fun p hp => ?_
      have hp_ne : p ≠ (⟨j, hj⟩, 0) := Finset.notMem_singleton.mp hp
      by_cases hpj : p.1.1 = j
      · have hp2 : p.2 ≠ 0 := fun h0 => hp_ne (Prod.ext (Subtype.ext hpj) h0)
        simp [hpj, v_vec_apply, hp2]
      · simp [hpj]
    (r₀ : ℂ) • v'_vec = (⟨_, hv_mem⟩ : DiskHilbert n A) := by
  intro r₀ v'_vec hv_mem
  have hr₀_pos : 0 < r₀ := D.radius_pos j
  ext p
  simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, v'_vec, lp.coeFn_single]
  change (r₀ : ℂ) * ((((2 * Real.sqrt r₀)⁻¹ : ℝ) : ℂ) * Pi.single (M := fun _ : DiskIdx n A => ℂ) (⟨j, hj⟩, 0) (1 : ℂ) p) =
    if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * v_vec D A p else 0
  by_cases hp : p = (⟨j, hj⟩, 0)
  · subst hp
    simp only [Pi.single_eq_same, mul_one, ↓reduceIte, Nat.cast_zero, zero_add, v_vec_apply]
    have hsqrt_eq : r₀ * (2 * Real.sqrt r₀)⁻¹ = (1 / 2 : ℝ) * Real.sqrt r₀ := by
      have hsq : Real.sqrt r₀ ≠ 0 := (Real.sqrt_pos.mpr hr₀_pos).ne'
      have hmul : Real.sqrt r₀ * Real.sqrt r₀ = r₀ := Real.mul_self_sqrt hr₀_pos.le
      field_simp [hsq]; linarith
    calc
      (r₀ : ℂ) * (((2 * Real.sqrt r₀)⁻¹ : ℝ) : ℂ)
          = ((r₀ * (2 * Real.sqrt r₀)⁻¹ : ℝ) : ℂ) := by rw [Complex.ofReal_mul]
      _ = (((1 / 2 : ℝ) * Real.sqrt r₀ : ℝ) : ℂ) := by rw [hsqrt_eq]
      _ = (((1 / 2 : ℝ) : ℂ)) * (Real.sqrt r₀ : ℂ) := by rw [Complex.ofReal_mul]
  · rw [Pi.single_eq_of_ne hp, mul_zero, mul_zero]
    by_cases hpj : p.1.1 = j
    · have hp2 : p.2 ≠ 0 := fun h0 => hp (Prod.ext (Subtype.ext hpj) h0)
      simp [hpj, v_vec_apply, hp2]
    · simp [hpj]

/-- Pure-algebra Feynman–Hellmann identity for `∂_{r_j} H_hl(w)`. -/
private lemma H_hl_radius_deriv_alg {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) {w : ℂ} (hw : w ∉ D.unionSet A)
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ a b : Fin n, a ≠ b → lam * (D.radius a + D.radius b) < dist (D.center a) (D.center b))
    (hlam_w : ∀ a ∈ A, lam * D.radius a < dist w (D.center a)) :
    let r₀ : ℝ := D.radius j
    let v'_vec : DiskHilbert n A :=
      (((2 * Real.sqrt r₀)⁻¹ : ℝ) : ℂ) • lp.single 2 (⟨j, hj⟩, 0) (1 : ℂ)
    let Nphi : DiskHilbert n A :=
      ⟨_, weighted_memLp_of_exp_decay_sh j hlam1 (phi_vec D A w hw) (phi_vec_scaled_memLp D A hlam1 hlam_w)⟩
    let phi'_vec : DiskHilbert n A := (((r₀⁻¹ : ℝ) : ℂ)) • Nphi
    let B'_op : DiskHilbert n A →L[ℂ] DiskHilbert n A :=
      (K'_op_sh D A j).adjoint.comp (K_op D A) + (K_op D A).adjoint.comp (K'_op_sh D A j)
    let u'_vec : DiskHilbert n A := (B_equiv D A).symm (v'_vec - B'_op (u_vec D A))
    ⟪lp2Conj phi'_vec, u_vec D A⟫_ℂ + ⟪lp2Conj (phi_vec D A w hw), u'_vec⟫_ℂ =
      2 * ∑' k : ℕ, ((((k : ℝ) + 1 / 2) / r₀ : ℝ) : ℂ) *
        (starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) * u_vec D A (⟨j, hj⟩, k) -
         starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)) * (K_op D A (u_vec D A)) (⟨j, hj⟩, k)) := by
  intro r₀ v'_vec Nphi phi'_vec B'_op u'_vec
  have hr₀_pos : 0 < r₀ := D.radius_pos j
  have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  set u := u_vec D A
  set Ku := K_op D A u
  set uw := u_w_vec D A w hw
  set Kuw := K_op D A uw
  have hu_mem := weighted_memLp_of_exp_decay_sh j hlam1 u (u_vec_scaled_memLp D A hlam1 hlam_sep)
  have hKu_mem := weighted_memLp_of_exp_decay_sh j hlam1 Ku (K_op_scaled_memLp D A hlam1 hlam_sep u)
  have huw_mem := weighted_memLp_of_exp_decay_sh j hlam1 uw (u_w_vec_scaled_memLp D A hw hlam1 hlam_sep hlam_w)
  have hKuw_mem := weighted_memLp_of_exp_decay_sh j hlam1 Kuw (K_op_scaled_memLp D A hlam1 hlam_sep uw)
  have hphi_mem := weighted_memLp_of_exp_decay_sh j hlam1 (phi_vec D A w hw) (phi_vec_scaled_memLp D A hlam1 hlam_w)
  have hconj_phi_mem : Memℓp (fun p : DiskIdx n A =>
      if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * (lp2Conj (phi_vec D A w hw)) p else 0) 2 := by
    rw [lp2_memLp_iff_sh] at hphi_mem ⊢
    refine hphi_mem.congr fun p => ?_
    by_cases hp : p.1.1 = j
    · simp only [hp, ↓reduceIte, norm_mul, lp2Conj_apply, RCLike.norm_conj]
    · simp [hp]
  let Nu : DiskHilbert n A := ⟨_, hu_mem⟩
  let NKu : DiskHilbert n A := ⟨_, hKu_mem⟩
  let Nuw : DiskHilbert n A := ⟨_, huw_mem⟩
  let NKuw : DiskHilbert n A := ⟨_, hKuw_mem⟩
  let NconjPhi : DiskHilbert n A := ⟨_, hconj_phi_mem⟩
  have hcomm_u : (r₀ : ℂ) • (K'_op_sh D A j u) = NKu + K_op D A Nu :=
    weighted_K'_comm_sh D A j u hu_mem hKu_mem
  have hcomm_uw : (r₀ : ℂ) • (K'_op_sh D A j uw) = NKuw + K_op D A Nuw :=
    weighted_K'_comm_sh D A j uw huw_mem hKuw_mem
  have hBu' : B_op D A u'_vec = v'_vec - B'_op u := (B_equiv D A).apply_symm_apply _
  have hterm2 : ⟪lp2Conj (phi_vec D A w hw), u'_vec⟫_ℂ =
      ⟪uw, v'_vec⟫_ℂ - ⟪K'_op_sh D A j uw, Ku⟫_ℂ - ⟪Kuw, K'_op_sh D A j u⟫_ℂ := by
    rw [← B_op_u_w_vec D A w hw, ← B_op_selfAdj, hBu', inner_sub_right]
    have hB' : ⟪uw, B'_op u⟫_ℂ = ⟪K'_op_sh D A j uw, Ku⟫_ℂ + ⟪Kuw, K'_op_sh D A j u⟫_ℂ := by
      simp only [B'_op, add_apply, ContinuousLinearMap.comp_apply, inner_add_right,
        ContinuousLinearMap.adjoint_inner_right]; rfl
    rw [hB']; ring
  -- Multiply by `r₀` and apply commutator cancellations
  have hmul : (r₀ : ℂ) * (⟪lp2Conj phi'_vec, u⟫_ℂ + ⟪lp2Conj (phi_vec D A w hw), u'_vec⟫_ℂ) =
      2 * (⟪Nuw, u⟫_ℂ - ⟪NKuw, Ku⟫_ℂ) := by
    rw [hterm2]
    have hr_phi' : (r₀ : ℂ) • lp2Conj phi'_vec = NconjPhi := by
      ext p
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp2Conj_apply, phi'_vec, map_mul,
        Complex.conj_ofReal]
      change (r₀ : ℂ) * (((r₀⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (Nphi p)) =
        if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * starRingEnd ℂ (phi_vec D A w hw p) else 0
      have hcancel : (r₀ : ℂ) * ((r₀⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr₀_pos.ne', Complex.ofReal_one]
      rw [← mul_assoc, hcancel, one_mul]
      change starRingEnd ℂ (if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * phi_vec D A w hw p else 0) = _
      by_cases hp : p.1.1 = j
      · simp only [hp, ↓reduceIte, map_mul, Complex.conj_ofReal]
      · simp [hp]
    have h1 : (r₀ : ℂ) * ⟪lp2Conj phi'_vec, u⟫_ℂ = ⟪Nuw, u⟫_ℂ + ⟪Kuw, K_op D A Nu⟫_ℂ := by
      have ha : (r₀ : ℂ) * ⟪lp2Conj phi'_vec, u⟫_ℂ = ⟪(r₀ : ℂ) • lp2Conj phi'_vec, u⟫_ℂ := by
        rw [inner_smul_left, Complex.conj_ofReal]
      rw [ha, hr_phi', weighted_selfAdj_sh j (lp2Conj (phi_vec D A w hw)) u hconj_phi_mem hu_mem,
        ← B_op_u_w_vec D A w hw]
      simp only [B_op_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        inner_add_left, ContinuousLinearMap.adjoint_inner_left]
      rw [weighted_selfAdj_sh j uw u huw_mem hu_mem]
    have h2 : (r₀ : ℂ) * ⟪uw, v'_vec⟫_ℂ = ⟪Nuw, u⟫_ℂ + ⟪K_op D A Nuw, Ku⟫_ℂ := by
      rw [← inner_smul_right, r0_smul_v'_eq_Nv D A hj,
        ← weighted_selfAdj_sh j uw (v_vec D A) huw_mem _, ← B_op_u_vec D A]
      simp only [B_op_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        inner_add_right, ContinuousLinearMap.adjoint_inner_right]; rfl
    have h3 : (r₀ : ℂ) * ⟪K'_op_sh D A j uw, Ku⟫_ℂ = ⟪NKuw, Ku⟫_ℂ + ⟪K_op D A Nuw, Ku⟫_ℂ := by
      have ha : (r₀ : ℂ) * ⟪K'_op_sh D A j uw, Ku⟫_ℂ = ⟪(r₀ : ℂ) • (K'_op_sh D A j uw), Ku⟫_ℂ := by
        rw [inner_smul_left, Complex.conj_ofReal]
      rw [ha, hcomm_uw, inner_add_left]
    have h4 : (r₀ : ℂ) * ⟪Kuw, K'_op_sh D A j u⟫_ℂ = ⟪NKuw, Ku⟫_ℂ + ⟪Kuw, K_op D A Nu⟫_ℂ := by
      rw [← inner_smul_right, hcomm_u, inner_add_right,
        weighted_selfAdj_sh j Kuw Ku hKuw_mem hKu_mem]
    calc
      (r₀ : ℂ) * (⟪lp2Conj phi'_vec, u⟫_ℂ +
          (⟪uw, v'_vec⟫_ℂ - ⟪K'_op_sh D A j uw, Ku⟫_ℂ - ⟪Kuw, K'_op_sh D A j u⟫_ℂ))
          = (r₀ : ℂ) * ⟪lp2Conj phi'_vec, u⟫_ℂ + (r₀ : ℂ) * ⟪uw, v'_vec⟫_ℂ -
              (r₀ : ℂ) * ⟪K'_op_sh D A j uw, Ku⟫_ℂ - (r₀ : ℂ) * ⟪Kuw, K'_op_sh D A j u⟫_ℂ := by ring
      _ = (⟪Nuw, u⟫_ℂ + ⟪Kuw, K_op D A Nu⟫_ℂ) + (⟪Nuw, u⟫_ℂ + ⟪K_op D A Nuw, Ku⟫_ℂ) -
            (⟪NKuw, Ku⟫_ℂ + ⟪K_op D A Nuw, Ku⟫_ℂ) - (⟪NKuw, Ku⟫_ℂ + ⟪Kuw, K_op D A Nu⟫_ℂ) := by
            rw [h1, h2, h3, h4]
      _ = 2 * (⟪Nuw, u⟫_ℂ - ⟪NKuw, Ku⟫_ℂ) := by ring
  have hsum1 : Summable (fun k : ℕ =>
      (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (starRingEnd ℂ (uw (⟨j, hj⟩, k)) * u (⟨j, hj⟩, k))) := by
    have h := (lp2_summable_mul_sh (lp2Conj Nuw) u).prod_factor (⟨j, hj⟩ : { a : Fin n // a ∈ A })
    refine Summable.of_norm (h.congr fun k => ?_)
    change ‖starRingEnd ℂ (if j = j then (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * uw (⟨j, hj⟩, k) else 0) *
        u (⟨j, hj⟩, k)‖ = _
    simp only [↓reduceIte, map_mul, Complex.conj_ofReal, mul_assoc]
  have hsum2 : Summable (fun k : ℕ =>
      (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * (starRingEnd ℂ (Kuw (⟨j, hj⟩, k)) * Ku (⟨j, hj⟩, k))) := by
    have h := (lp2_summable_mul_sh (lp2Conj NKuw) Ku).prod_factor (⟨j, hj⟩ : { a : Fin n // a ∈ A })
    refine Summable.of_norm (h.congr fun k => ?_)
    change ‖starRingEnd ℂ (if j = j then (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * Kuw (⟨j, hj⟩, k) else 0) *
        Ku (⟨j, hj⟩, k)‖ = _
    simp only [↓reduceIte, map_mul, Complex.conj_ofReal, mul_assoc]
  rw [weighted_inner_tsum_sh hj uw u huw_mem, weighted_inner_tsum_sh hj Kuw Ku hKuw_mem,
    ← hsum1.tsum_sub hsum2] at hmul
  apply mul_left_cancel₀ hr₀_ne
  rw [hmul, ← mul_assoc, mul_comm (r₀ : ℂ) 2, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  rw [Complex.ofReal_div]
  field_simp [hr₀_ne]

/-- Pure-algebra Feynman–Hellmann identity for `∂_{r_j} q_hl(w)`. -/
private lemma q_hl_radius_deriv_alg {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) {w : ℂ} (hw : w ∉ D.unionSet A)
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ a b : Fin n, a ≠ b → lam * (D.radius a + D.radius b) < dist (D.center a) (D.center b))
    (hlam_w : ∀ a ∈ A, lam * D.radius a < dist w (D.center a)) :
    let r₀ : ℝ := D.radius j
    let v'_vec : DiskHilbert n A :=
      (((2 * Real.sqrt r₀)⁻¹ : ℝ) : ℂ) • lp.single 2 (⟨j, hj⟩, 0) (1 : ℂ)
    let Nphi : DiskHilbert n A :=
      ⟨_, weighted_memLp_of_exp_decay_sh j hlam1 (phi_vec D A w hw) (phi_vec_scaled_memLp D A hlam1 hlam_w)⟩
    let phi'_vec : DiskHilbert n A := (((r₀⁻¹ : ℝ) : ℂ)) • Nphi
    let B'_op : DiskHilbert n A →L[ℂ] DiskHilbert n A :=
      (K'_op_sh D A j).adjoint.comp (K_op D A) + (K_op D A).adjoint.comp (K'_op_sh D A j)
    let u'_vec : DiskHilbert n A := (B_equiv D A).symm (v'_vec - B'_op (u_vec D A))
    ⟪lp2Conj phi'_vec, lp2Conj (K_op D A (u_vec D A))⟫_ℂ +
        ⟪lp2Conj (phi_vec D A w hw), lp2Conj (K'_op_sh D A j (u_vec D A) + K_op D A u'_vec)⟫_ℂ =
      2 * ∑' k : ℕ, ((((k : ℝ) + 1 / 2) / r₀ : ℝ) : ℂ) *
        (starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) -
         starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k))) := by
  intro r₀ v'_vec Nphi phi'_vec B'_op u'_vec
  have hr₀_pos : 0 < r₀ := D.radius_pos j
  have hr₀_ne : (r₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀_pos.ne'
  set u := u_vec D A
  set Ku := K_op D A u
  set uw := u_w_vec D A w hw
  set Kuw := K_op D A uw
  have hu_mem := weighted_memLp_of_exp_decay_sh j hlam1 u (u_vec_scaled_memLp D A hlam1 hlam_sep)
  have hKu_mem := weighted_memLp_of_exp_decay_sh j hlam1 Ku (K_op_scaled_memLp D A hlam1 hlam_sep u)
  have huw_mem := weighted_memLp_of_exp_decay_sh j hlam1 uw (u_w_vec_scaled_memLp D A hw hlam1 hlam_sep hlam_w)
  have hKuw_mem := weighted_memLp_of_exp_decay_sh j hlam1 Kuw (K_op_scaled_memLp D A hlam1 hlam_sep uw)
  have hconjKu_mem : Memℓp (fun p : DiskIdx n A =>
      if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * (lp2Conj Ku) p else 0) 2 :=
    weighted_memLp_of_exp_decay_sh j hlam1 (lp2Conj Ku) (conj_Ku_scaled_memLp D A hlam1 hlam_sep)
  have hconjKuw_mem : Memℓp (fun p : DiskIdx n A =>
      if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * (lp2Conj Kuw) p else 0) 2 :=
    weighted_memLp_of_exp_decay_sh j hlam1 (lp2Conj Kuw) (conj_Ku_w_scaled_memLp D A hw hlam1 hlam_sep)
  have hKconjKuw_mem : Memℓp (fun p : DiskIdx n A =>
      if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * (K_op D A (lp2Conj Kuw)) p else 0) 2 :=
    weighted_memLp_of_exp_decay_sh j hlam1 (K_op D A (lp2Conj Kuw))
      (K_op_scaled_memLp D A hlam1 hlam_sep (lp2Conj Kuw))
  have hphi_mem := weighted_memLp_of_exp_decay_sh j hlam1 (phi_vec D A w hw) (phi_vec_scaled_memLp D A hlam1 hlam_w)
  have hconj_phi_mem : Memℓp (fun p : DiskIdx n A =>
      if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * (lp2Conj (phi_vec D A w hw)) p else 0) 2 := by
    rw [lp2_memLp_iff_sh] at hphi_mem ⊢
    refine hphi_mem.congr fun p => ?_
    by_cases hp : p.1.1 = j
    · simp only [hp, ↓reduceIte, norm_mul, lp2Conj_apply, RCLike.norm_conj]
    · simp [hp]
  let Nu : DiskHilbert n A := ⟨_, hu_mem⟩
  let NKu : DiskHilbert n A := ⟨_, hKu_mem⟩
  let Nuw : DiskHilbert n A := ⟨_, huw_mem⟩
  let NconjKu : DiskHilbert n A := ⟨_, hconjKu_mem⟩
  let NconjKuw : DiskHilbert n A := ⟨_, hconjKuw_mem⟩
  let NKconjKuw : DiskHilbert n A := ⟨_, hKconjKuw_mem⟩
  let NconjPhi : DiskHilbert n A := ⟨_, hconj_phi_mem⟩
  have hNconjKu_eq : NconjKu = lp2Conj NKu := by
    ext p
    simp only [lp2Conj_apply]
    change (if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * starRingEnd ℂ (Ku p) else 0) =
      starRingEnd ℂ (if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * Ku p else 0)
    by_cases hp : p.1.1 = j
    · simp only [hp, ↓reduceIte, map_mul, Complex.conj_ofReal]
    · simp [hp]
  have hcomm_u : (r₀ : ℂ) • (K'_op_sh D A j u) = NKu + K_op D A Nu :=
    weighted_K'_comm_sh D A j u hu_mem hKu_mem
  have hcomm_conjKuw : (r₀ : ℂ) • (K'_op_sh D A j (lp2Conj Kuw)) = NKconjKuw + K_op D A NconjKuw :=
    weighted_K'_comm_sh D A j (lp2Conj Kuw) hconjKuw_mem hKconjKuw_mem
  have hK_skew_pair : ∀ x : DiskHilbert n A,
      ⟪Kuw, K_op D A (lp2Conj x)⟫_ℂ = -⟪x, K_op D A (lp2Conj Kuw)⟫_ℂ := by
    intro x
    calc
      ⟪Kuw, K_op D A (lp2Conj x)⟫_ℂ
          = ⟪(K_op D A).adjoint Kuw, lp2Conj x⟫_ℂ :=
            (ContinuousLinearMap.adjoint_inner_left (K_op D A) (lp2Conj x) Kuw).symm
      _ = ⟪x, lp2Conj ((K_op D A).adjoint Kuw)⟫_ℂ := lp2_inner_conj_right_comm _ _
      _ = -⟪x, K_op D A (lp2Conj Kuw)⟫_ℂ := by
            have h := K_op_conj_K_eq_neg_conj_adj D A uw
            have h2 : lp2Conj ((K_op D A).adjoint Kuw) = -K_op D A (lp2Conj Kuw) := by
              rw [h, neg_neg]
            rw [h2, inner_neg_right]
  have hBu' : B_op D A u'_vec = v'_vec - B'_op u := (B_equiv D A).apply_symm_apply _
  have hsplit_conj : lp2Conj (K'_op_sh D A j u + K_op D A u'_vec) =
      lp2Conj (K'_op_sh D A j u) + lp2Conj (K_op D A u'_vec) := by
    ext p; simp [lp2Conj_apply]
  have hterm_u' : ⟪lp2Conj (phi_vec D A w hw), lp2Conj (K_op D A u'_vec)⟫_ℂ =
      -⟪v'_vec, lp2Conj Kuw⟫_ℂ + ⟪Ku, K'_op_sh D A j (lp2Conj Kuw)⟫_ℂ +
        ⟪K'_op_sh D A j u, K_op D A (lp2Conj Kuw)⟫_ℂ := by
    rw [← B_op_u_w_vec D A w hw, inner_B_op_conj_K_skew, hBu', inner_sub_left]
    have hB' : ⟪B'_op u, lp2Conj Kuw⟫_ℂ =
        ⟪Ku, K'_op_sh D A j (lp2Conj Kuw)⟫_ℂ + ⟪K'_op_sh D A j u, K_op D A (lp2Conj Kuw)⟫_ℂ := by
      simp only [B'_op, add_apply, ContinuousLinearMap.comp_apply, inner_add_left,
        ContinuousLinearMap.adjoint_inner_left]; rfl
    rw [hB']; ring
  -- Multiply by `r₀` and apply exact commutator cancellations
  have hmul : (r₀ : ℂ) * (⟪lp2Conj phi'_vec, lp2Conj Ku⟫_ℂ +
        ⟪lp2Conj (phi_vec D A w hw), lp2Conj (K'_op_sh D A j u + K_op D A u'_vec)⟫_ℂ) =
      2 * (⟪Nuw, lp2Conj Ku⟫_ℂ - ⟪Nu, lp2Conj Kuw⟫_ℂ) := by
    rw [hsplit_conj, inner_add_right, hterm_u']
    have hr_phi' : (r₀ : ℂ) • lp2Conj phi'_vec = NconjPhi := by
      ext p
      simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp2Conj_apply, phi'_vec, map_mul,
        Complex.conj_ofReal]
      change (r₀ : ℂ) * (((r₀⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (Nphi p)) =
        if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * starRingEnd ℂ (phi_vec D A w hw p) else 0
      have hcancel : (r₀ : ℂ) * ((r₀⁻¹ : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_inv_cancel₀ hr₀_pos.ne', Complex.ofReal_one]
      rw [← mul_assoc, hcancel, one_mul]
      change starRingEnd ℂ (if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * phi_vec D A w hw p else 0) = _
      by_cases hp : p.1.1 = j
      · simp only [hp, ↓reduceIte, map_mul, Complex.conj_ofReal]
      · simp [hp]
    have hI : (r₀ : ℂ) * ⟪lp2Conj phi'_vec, lp2Conj Ku⟫_ℂ =
        ⟪Nuw, lp2Conj Ku⟫_ℂ - ⟪NKu, K_op D A (lp2Conj Kuw)⟫_ℂ := by
      have ha : (r₀ : ℂ) * ⟪lp2Conj phi'_vec, lp2Conj Ku⟫_ℂ = ⟪(r₀ : ℂ) • lp2Conj phi'_vec, lp2Conj Ku⟫_ℂ := by
        rw [inner_smul_left, Complex.conj_ofReal]
      rw [ha, hr_phi', weighted_selfAdj_sh j (lp2Conj (phi_vec D A w hw)) (lp2Conj Ku) hconj_phi_mem hconjKu_mem,
        ← B_op_u_w_vec D A w hw]
      simp only [B_op_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        inner_add_left, ContinuousLinearMap.adjoint_inner_left]
      change ⟪uw, NconjKu⟫_ℂ + ⟪Kuw, K_op D A NconjKu⟫_ℂ = _
      rw [← weighted_selfAdj_sh j uw (lp2Conj Ku) huw_mem hconjKu_mem, hNconjKu_eq, hK_skew_pair]
      ring
    have hII : (r₀ : ℂ) * ⟪lp2Conj (phi_vec D A w hw), lp2Conj (K'_op_sh D A j u)⟫_ℂ =
        (⟪Nuw, lp2Conj Ku⟫_ℂ - ⟪NKu, K_op D A (lp2Conj Kuw)⟫_ℂ) -
        (⟪Nu, lp2Conj Kuw⟫_ℂ + ⟪K_op D A Nu, K_op D A (lp2Conj Kuw)⟫_ℂ) := by
      have hr_conj : (r₀ : ℂ) • lp2Conj (K'_op_sh D A j u) = lp2Conj ((r₀ : ℂ) • K'_op_sh D A j u) := by
        ext p; simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp2Conj_apply, map_mul, Complex.conj_ofReal]
      have ha : (r₀ : ℂ) * ⟪lp2Conj (phi_vec D A w hw), lp2Conj (K'_op_sh D A j u)⟫_ℂ =
          ⟪lp2Conj (phi_vec D A w hw), lp2Conj ((r₀ : ℂ) • K'_op_sh D A j u)⟫_ℂ := by
        rw [← inner_smul_right, hr_conj]
      have hsplit2 : lp2Conj (NKu + K_op D A Nu) = lp2Conj NKu + lp2Conj (K_op D A Nu) := by
        ext p; simp [lp2Conj_apply]
      rw [ha, hcomm_u, hsplit2, inner_add_right, ← B_op_u_w_vec D A w hw]
      have hp1 : ⟪B_op D A uw, lp2Conj NKu⟫_ℂ = ⟪Nuw, lp2Conj Ku⟫_ℂ - ⟪NKu, K_op D A (lp2Conj Kuw)⟫_ℂ := by
        simp only [B_op_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
          inner_add_left, ContinuousLinearMap.adjoint_inner_left]
        rw [← hNconjKu_eq, ← weighted_selfAdj_sh j uw (lp2Conj Ku) huw_mem hconjKu_mem,
          hNconjKu_eq, hK_skew_pair]
        ring
      have hp2 : ⟪B_op D A uw, lp2Conj (K_op D A Nu)⟫_ℂ =
          -(⟪Nu, lp2Conj Kuw⟫_ℂ + ⟪K_op D A Nu, K_op D A (lp2Conj Kuw)⟫_ℂ) := by
        rw [inner_B_op_conj_K_skew]
        simp only [B_op_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
          inner_add_left, ContinuousLinearMap.adjoint_inner_left]; rfl
      rw [hp1, hp2]; ring
    have hIII : (r₀ : ℂ) * ⟪v'_vec, lp2Conj Kuw⟫_ℂ =
        ⟪Nu, lp2Conj Kuw⟫_ℂ + ⟪Ku, K_op D A NconjKuw⟫_ℂ := by
      have ha : (r₀ : ℂ) * ⟪v'_vec, lp2Conj Kuw⟫_ℂ = ⟪(r₀ : ℂ) • v'_vec, lp2Conj Kuw⟫_ℂ := by
        symm
        calc
          ⟪(r₀ : ℂ) • v'_vec, lp2Conj Kuw⟫_ℂ = starRingEnd ℂ (r₀ : ℂ) * ⟪v'_vec, lp2Conj Kuw⟫_ℂ :=
            inner_smul_left _ _ _
          _ = (r₀ : ℂ) * ⟪v'_vec, lp2Conj Kuw⟫_ℂ := by rw [Complex.conj_ofReal]
      rw [ha, r0_smul_v'_eq_Nv D A hj,
        weighted_selfAdj_sh j (v_vec D A) (lp2Conj Kuw) _ hconjKuw_mem, ← B_op_u_vec D A]
      simp only [B_op_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        inner_add_left, ContinuousLinearMap.adjoint_inner_left]
      rw [← weighted_selfAdj_sh j u (lp2Conj Kuw) hu_mem hconjKuw_mem]
    have hIV : (r₀ : ℂ) * ⟪Ku, K'_op_sh D A j (lp2Conj Kuw)⟫_ℂ =
        ⟪NKu, K_op D A (lp2Conj Kuw)⟫_ℂ + ⟪Ku, K_op D A NconjKuw⟫_ℂ := by
      rw [← inner_smul_right, hcomm_conjKuw, inner_add_right,
        ← weighted_selfAdj_sh j Ku (K_op D A (lp2Conj Kuw)) hKu_mem hKconjKuw_mem]
    have hV : (r₀ : ℂ) * ⟪K'_op_sh D A j u, K_op D A (lp2Conj Kuw)⟫_ℂ =
        ⟪NKu, K_op D A (lp2Conj Kuw)⟫_ℂ + ⟪K_op D A Nu, K_op D A (lp2Conj Kuw)⟫_ℂ := by
      have ha : (r₀ : ℂ) * ⟪K'_op_sh D A j u, K_op D A (lp2Conj Kuw)⟫_ℂ =
          ⟪(r₀ : ℂ) • (K'_op_sh D A j u), K_op D A (lp2Conj Kuw)⟫_ℂ := by
        rw [inner_smul_left, Complex.conj_ofReal]
      rw [ha, hcomm_u, inner_add_left]
    calc
      (r₀ : ℂ) * (⟪lp2Conj phi'_vec, lp2Conj Ku⟫_ℂ +
          (⟪lp2Conj (phi_vec D A w hw), lp2Conj (K'_op_sh D A j u)⟫_ℂ +
            (-⟪v'_vec, lp2Conj Kuw⟫_ℂ + ⟪Ku, K'_op_sh D A j (lp2Conj Kuw)⟫_ℂ +
              ⟪K'_op_sh D A j u, K_op D A (lp2Conj Kuw)⟫_ℂ)))
          = (r₀ : ℂ) * ⟪lp2Conj phi'_vec, lp2Conj Ku⟫_ℂ +
              (r₀ : ℂ) * ⟪lp2Conj (phi_vec D A w hw), lp2Conj (K'_op_sh D A j u)⟫_ℂ -
              (r₀ : ℂ) * ⟪v'_vec, lp2Conj Kuw⟫_ℂ +
              (r₀ : ℂ) * ⟪Ku, K'_op_sh D A j (lp2Conj Kuw)⟫_ℂ +
              (r₀ : ℂ) * ⟪K'_op_sh D A j u, K_op D A (lp2Conj Kuw)⟫_ℂ := by ring
      _ = (⟪Nuw, lp2Conj Ku⟫_ℂ - ⟪NKu, K_op D A (lp2Conj Kuw)⟫_ℂ) +
            ((⟪Nuw, lp2Conj Ku⟫_ℂ - ⟪NKu, K_op D A (lp2Conj Kuw)⟫_ℂ) -
              (⟪Nu, lp2Conj Kuw⟫_ℂ + ⟪K_op D A Nu, K_op D A (lp2Conj Kuw)⟫_ℂ)) -
            (⟪Nu, lp2Conj Kuw⟫_ℂ + ⟪Ku, K_op D A NconjKuw⟫_ℂ) +
            (⟪NKu, K_op D A (lp2Conj Kuw)⟫_ℂ + ⟪Ku, K_op D A NconjKuw⟫_ℂ) +
            (⟪NKu, K_op D A (lp2Conj Kuw)⟫_ℂ + ⟪K_op D A Nu, K_op D A (lp2Conj Kuw)⟫_ℂ) := by
            rw [hI, hII, hIII, hIV, hV]
      _ = 2 * (⟪Nuw, lp2Conj Ku⟫_ℂ - ⟪Nu, lp2Conj Kuw⟫_ℂ) := by ring
  have hsum1 : Summable (fun k : ℕ =>
      (((k : ℝ) + 1 / 2 : ℝ) : ℂ) *
        (starRingEnd ℂ (uw (⟨j, hj⟩, k)) * (lp2Conj Ku) (⟨j, hj⟩, k))) := by
    have h := (lp2_summable_mul_sh (lp2Conj Nuw) (lp2Conj Ku)).prod_factor (⟨j, hj⟩ : { a : Fin n // a ∈ A })
    refine Summable.of_norm (h.congr fun k => ?_)
    change ‖starRingEnd ℂ (if j = j then (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * uw (⟨j, hj⟩, k) else 0) *
        (lp2Conj Ku) (⟨j, hj⟩, k)‖ = _
    simp only [↓reduceIte, map_mul, Complex.conj_ofReal, mul_assoc]
  have hsum2 : Summable (fun k : ℕ =>
      (((k : ℝ) + 1 / 2 : ℝ) : ℂ) *
        (starRingEnd ℂ (u (⟨j, hj⟩, k)) * (lp2Conj Kuw) (⟨j, hj⟩, k))) := by
    have h := (lp2_summable_mul_sh (lp2Conj Nu) (lp2Conj Kuw)).prod_factor (⟨j, hj⟩ : { a : Fin n // a ∈ A })
    refine Summable.of_norm (h.congr fun k => ?_)
    change ‖starRingEnd ℂ (if j = j then (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * u (⟨j, hj⟩, k) else 0) *
        (lp2Conj Kuw) (⟨j, hj⟩, k)‖ = _
    simp only [↓reduceIte, map_mul, Complex.conj_ofReal, mul_assoc]
  rw [weighted_inner_tsum_sh hj uw (lp2Conj Ku) huw_mem,
    weighted_inner_tsum_sh hj u (lp2Conj Kuw) hu_mem, ← hsum1.tsum_sub hsum2] at hmul
  apply mul_left_cancel₀ hr₀_ne
  rw [hmul, ← mul_assoc, mul_comm (r₀ : ℂ) 2, mul_assoc]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  simp only [lp2Conj_apply, Complex.ofReal_div]
  field_simp [hr₀_ne]


/-- Set-invariant extension of `H_hl` to arbitrary disk unions (for clean radius variation). -/
def HCircle (E : Set ℂ) (w : ℂ) : ℂ :=
  @dite _ (IsDiskUnion E) (Classical.propDecidable _)
    (fun h =>
      let D := Classical.choose (Classical.choose_spec h)
      let A := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      H_hl D A w)
    (fun _ => 0)

/-- Set-invariant extension of `q_hl` to arbitrary disk unions (for clean radius variation). -/
def qCircle (E : Set ℂ) (w : ℂ) : ℂ :=
  @dite _ (IsDiskUnion E) (Classical.propDecidable _)
    (fun h =>
      let D := Classical.choose (Classical.choose_spec h)
      let A := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      q_hl D A w)
    (fun _ => 1)

theorem HCircle_unionSet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) :
    HCircle (D.unionSet A) w = H_hl D A w := by
  unfold HCircle
  split_ifs with h
  · exact H_hl_eq_of_unionSet_eq _ _ D A
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))) w
  · exact (h ⟨n, D, A, rfl⟩).elim

theorem qCircle_unionSet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) :
    qCircle (D.unionSet A) w = q_hl D A w := by
  unfold qCircle
  split_ifs with h
  · exact q_hl_eq_of_unionSet_eq _ _ D A
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))) w
  · exact (h ⟨n, D, A, rfl⟩).elim

/-- Combined Feynman–Hellmann radius derivatives of `HCircle` and `qCircle` at `r = D.radius j`. -/
private lemma hasDerivAt_H_and_q_radius_core {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) (hj : j ∈ A) (w : ℂ) (hw : w ∉ D.unionSet A) :
    HasDerivAt (fun r : ℝ => HCircle (D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) r) w)
      (2 * ∑' k : ℕ, ((((k : ℝ) + 1 / 2) / D.radius j : ℝ) : ℂ) *
        (starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) * u_vec D A (⟨j, hj⟩, k) -
         starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)) * (K_op D A (u_vec D A)) (⟨j, hj⟩, k)))
      (D.radius j) ∧
    HasDerivAt (fun r : ℝ => qCircle (D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) r) w)
      (2 * ∑' k : ℕ, ((((k : ℝ) + 1 / 2) / D.radius j : ℝ) : ℂ) *
        (starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) -
         starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k))))
      (D.radius j) := by
  set r₀ : ℝ := D.radius j
  have hr₀_pos : 0 < r₀ := D.radius_pos j
  obtain ⟨lam₀, hlam₀_gt, hlam₀_sep, hlam₀_w⟩ := exists_scaling_factor_for_point D A hw
  let lam : ℝ := (1 + lam₀) / 2
  have hlam1 : 1 < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < lam₀ := by dsimp [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  have hlam_sep : ∀ a b : Fin n, a ≠ b →
      lam * (D.radius a + D.radius b) < dist (D.center a) (D.center b) := fun a b hab => by
    have h1 := hlam₀_sep a b hab
    have hpos : 0 < D.radius a + D.radius b := add_pos (D.radius_pos a) (D.radius_pos b)
    nlinarith
  have hlam_w : ∀ a ∈ A, lam * D.radius a < dist w (D.center a) := fun a ha =>
    lt_trans (mul_lt_mul_of_pos_right hlam_lt (D.radius_pos a)) (hlam₀_w a ha)
  let r_min : ℝ := r₀ / 2
  let r_max : ℝ := (lam₀ / lam) * r₀
  have hr_min_pos : 0 < r_min := half_pos hr₀_pos
  have hr_min_lt : r_min < r₀ := half_lt_self hr₀_pos
  have hr₀_lt_max : r₀ < r_max := by
    dsimp [r_max]
    have hq : 1 < lam₀ / lam := (one_lt_div hlam_pos).mpr hlam_lt
    nlinarith
  have hr₀_mem : r₀ ∈ Ioo r_min r_max := ⟨hr_min_lt, hr₀_lt_max⟩
  have hsep_of_mem : ∀ r ∈ Ioo r_min r_max,
      ∀ k, k ≠ j → r + D.radius k < dist (D.center j) (D.center k) := by
    intro r hr k hkj
    have hlr : lam * r < lam₀ * r₀ := by
      have h1 : r < (lam₀ / lam) * r₀ := hr.2
      have h2 := mul_lt_mul_of_pos_left h1 hlam_pos
      rwa [← mul_assoc, mul_div_cancel₀ _ hlam_pos.ne'] at h2
    have hlk : lam * D.radius k < lam₀ * D.radius k :=
      mul_lt_mul_of_pos_right hlam_lt (D.radius_pos k)
    have h1 := hlam₀_sep j k hkj.symm
    have h2 : r + D.radius k < lam * (r + D.radius k) := by
      nlinarith [lt_trans hr_min_pos hr.1, D.radius_pos k]
    linarith
  let D_r : ∀ r : ℝ, r ∈ Ioo r_min r_max → DiskFamily n :=
    fun r hr => D.withRadius j r (lt_trans hr_min_pos hr.1) (hsep_of_mem r hr)
  have hw_r : ∀ r (hr : r ∈ Ioo r_min r_max), w ∉ (D_r r hr).unionSet A := by
    intro r hr hmem
    rw [DiskFamily.unionSet, Set.mem_iUnion₂] at hmem
    rcases hmem with ⟨a, haA, hwa⟩
    rw [DiskFamily.disk, mem_closedBall] at hwa
    by_cases haj : a = j
    · subst haj
      simp only [D_r, DiskFamily.withRadius, Function.update_self] at hwa
      have hlr : r < lam₀ * r₀ := by
        have h1 : r < (lam₀ / lam) * r₀ := hr.2
        have h2 : lam₀ / lam < lam₀ := (div_lt_iff₀ hlam_pos).mpr (by nlinarith)
        nlinarith
      have hdist := hlam₀_w a haA
      linarith
    · simp only [D_r, DiskFamily.withRadius, Function.update_of_ne haj] at hwa
      exact hw (Set.mem_biUnion haA (mem_closedBall.mpr hwa))
  have hDr_self : ∀ hr : r₀ ∈ Ioo r_min r_max, D_r r₀ hr = D := by
    intro hr
    cases D with
    | mk center radius radius_pos disjoint =>
      simp only [D_r, DiskFamily.withRadius, r₀]
      congr 1; ext k
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Function.update_of_ne hkj]
  let Kfun : ℝ → (DiskHilbert n A →L[ℂ] DiskHilbert n A) :=
    fun r => if hr : r ∈ Ioo r_min r_max then K_op (D_r r hr) A else 0
  let Bfun : ℝ → (DiskHilbert n A →L[ℂ] DiskHilbert n A) := fun r => oneAddAdjointComp (Kfun r)
  let vfun : ℝ → DiskHilbert n A := fun r => if hr : r ∈ Ioo r_min r_max then v_vec (D_r r hr) A else 0
  let ufun : ℝ → DiskHilbert n A := fun r => if hr : r ∈ Ioo r_min r_max then u_vec (D_r r hr) A else 0
  let phifun : ℝ → DiskHilbert n A := fun r =>
    if hr : r ∈ Ioo r_min r_max then phi_vec (D_r r hr) A w (hw_r r hr) else 0
  have hK_r₀ : Kfun r₀ = K_op D A := by simp only [Kfun, hr₀_mem, ↓reduceDIte, hDr_self hr₀_mem]
  have hB_r₀ : Bfun r₀ = B_op D A := by simp only [Bfun, hK_r₀]; rfl
  have hv_r₀ : vfun r₀ = v_vec D A := by simp only [vfun, hr₀_mem, ↓reduceDIte, hDr_self hr₀_mem]
  have hu_r₀ : ufun r₀ = u_vec D A := by simp only [ufun, hr₀_mem, ↓reduceDIte, hDr_self hr₀_mem]
  have hphi_r₀ : phifun r₀ = phi_vec D A w hw := by
    simp only [phifun, hr₀_mem, ↓reduceDIte]
    ext p; simp [phi_vec_apply, hDr_self hr₀_mem]
  have hK_deriv : HasDerivAt Kfun (K'_op_sh D A j) r₀ :=
    hasDerivAt_Kfun_radius_sh D A j hlam1 hlam_lt hlam₀_sep rfl rfl hsep_of_mem
  let B'_op : DiskHilbert n A →L[ℂ] DiskHilbert n A :=
    (K'_op_sh D A j).adjoint.comp (K_op D A) + (K_op D A).adjoint.comp (K'_op_sh D A j)
  have hB_deriv : HasDerivAt Bfun B'_op r₀ := by
    have h := hasDerivAt_oneAddAdjointComp_sh hK_deriv
    rwa [hK_r₀] at h
  -- Derivative of `vfun`
  let p₀ : DiskIdx n A := (⟨j, hj⟩, 0)
  let e₀ : DiskHilbert n A := lp.single 2 p₀ (1 : ℂ)
  let v'_vec : DiskHilbert n A := (((2 * Real.sqrt r₀)⁻¹ : ℝ) : ℂ) • e₀
  have hv_deriv : HasDerivAt vfun v'_vec r₀ := by
    have hsqrt : HasDerivAt (fun r : ℝ => Real.sqrt r) (2 * Real.sqrt r₀)⁻¹ r₀ := by
      simpa only [one_div] using Real.hasDerivAt_sqrt hr₀_pos.ne'
    have hsmul : HasDerivAt (fun r : ℝ => v_vec D A + (Real.sqrt r - Real.sqrt r₀) • e₀)
        ((2 * Real.sqrt r₀)⁻¹ • e₀) r₀ :=
      ((hsqrt.sub_const (Real.sqrt r₀)).smul_const e₀).const_add (v_vec D A)
    have hsmul' : HasDerivAt (fun r : ℝ => v_vec D A + ((Real.sqrt r - Real.sqrt r₀ : ℝ) : ℂ) • e₀)
        v'_vec r₀ := by
      have hfn : (fun r : ℝ => v_vec D A + (Real.sqrt r - Real.sqrt r₀) • e₀) =
          fun r : ℝ => v_vec D A + ((Real.sqrt r - Real.sqrt r₀ : ℝ) : ℂ) • e₀ := by
        funext r
        rw [← algebraMap_smul ℂ (Real.sqrt r - Real.sqrt r₀) e₀, Complex.coe_algebraMap]
      have hval : (2 * Real.sqrt r₀)⁻¹ • e₀ = v'_vec :=
        (algebraMap_smul ℂ (2 * Real.sqrt r₀)⁻¹ e₀).symm
      rwa [hfn, hval] at hsmul
    refine hsmul'.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr₀_mem] with r hr
    simp only [vfun, hr, ↓reduceDIte]
    ext ⟨a, k⟩
    simp only [lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      v_vec_apply, e₀, lp.coeFn_single]
    by_cases hak : (a, k) = p₀
    · rcases Prod.mk.inj hak with ⟨ha, hk⟩
      have ha1 : a.1 = j := congr_arg Subtype.val ha
      subst hk
      simp only [hak, Pi.single_eq_same, mul_one, ↓reduceIte, D_r, DiskFamily.withRadius,
        ha1, Function.update_self, Complex.ofReal_sub]
      ring
    · simp only [Pi.single_eq_of_ne hak, mul_zero, add_zero]
      by_cases hk0 : k = 0
      · subst hk0
        have haj : a.1 ≠ j := fun h => hak (Prod.ext (Subtype.ext h) rfl)
        simp [D_r, DiskFamily.withRadius, Function.update_of_ne haj]
      · simp [hk0]
  -- Continuity and derivative of `ufun` at `r₀`
  have hu_cont : ContinuousAt ufun r₀ := by
    rw [Metric.continuousAt_iff]
    intro ε hε
    have hbound_cont : ContinuousAt (fun r : ℝ =>
        ‖vfun r - vfun r₀‖ + ‖Bfun r - Bfun r₀‖ * ‖ufun r₀‖) r₀ :=
      ((hv_deriv.continuousAt.sub continuousAt_const).norm).add
        (((hB_deriv.continuousAt.sub continuousAt_const).norm).mul continuousAt_const)
    have hbound_zero : ‖vfun r₀ - vfun r₀‖ + ‖Bfun r₀ - Bfun r₀‖ * ‖ufun r₀‖ = 0 := by simp
    have hev1 : ∀ᶠ r in 𝓝 r₀, ‖vfun r - vfun r₀‖ + ‖Bfun r - Bfun r₀‖ * ‖ufun r₀‖ < ε := by
      obtain ⟨δ₁, hδ₁, hδ₁_bd⟩ := (Metric.continuousAt_iff.mp hbound_cont) ε hε
      filter_upwards [Metric.ball_mem_nhds r₀ hδ₁] with r hr
      have := hδ₁_bd hr
      rwa [hbound_zero, dist_zero_right, Real.norm_of_nonneg (by positivity)] at this
    have hev : ∀ᶠ r in 𝓝 r₀, dist (ufun r) (ufun r₀) < ε := by
      filter_upwards [hev1, isOpen_Ioo.mem_nhds hr₀_mem] with r hr1 hr2
      rw [dist_eq_norm]
      have hBu_r : Bfun r (ufun r) = vfun r := by
        simp only [Bfun, Kfun, ufun, vfun, hr2, ↓reduceDIte]; exact B_op_u_vec (D_r r hr2) A
      have hBu_0 : Bfun r₀ (ufun r₀) = vfun r₀ := by
        rw [hB_r₀, hu_r₀, hv_r₀]; exact B_op_u_vec D A
      have hdiff_B : Bfun r (ufun r - ufun r₀) = (vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r₀) := by
        simp only [map_sub, sub_apply, hBu_r, hBu_0]; abel
      have hsymm : ufun r - ufun r₀ =
          (B_equiv (D_r r hr2) A).symm ((vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r₀)) := by
        rw [← hdiff_B]
        have hBeq : Bfun r (ufun r - ufun r₀) = B_equiv (D_r r hr2) A (ufun r - ufun r₀) := by
          simp only [Bfun, Kfun, hr2, ↓reduceDIte, B_equiv_apply]; rfl
        rw [hBeq, ContinuousLinearEquiv.symm_apply_apply]
      have hle : ‖ufun r - ufun r₀‖ ≤ ‖vfun r - vfun r₀‖ + ‖Bfun r - Bfun r₀‖ * ‖ufun r₀‖ := by
        rw [hsymm]
        let S : DiskHilbert n A →L[ℂ] DiskHilbert n A :=
          ((B_equiv (D_r r hr2) A).symm : DiskHilbert n A →L[ℂ] DiskHilbert n A)
        calc
          ‖S ((vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r₀))‖
              ≤ ‖S‖ * ‖(vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r₀)‖ := S.le_opNorm _
          _ ≤ 1 * ‖(vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r₀)‖ :=
                mul_le_mul_of_nonneg_right (B_equiv_symm_norm_le (D_r r hr2) A) (norm_nonneg _)
          _ = ‖(vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r₀)‖ := one_mul _
          _ ≤ ‖vfun r - vfun r₀‖ + ‖(Bfun r - Bfun r₀) (ufun r₀)‖ := norm_sub_le _ _
          _ ≤ ‖vfun r - vfun r₀‖ + ‖Bfun r - Bfun r₀‖ * ‖ufun r₀‖ :=
                add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)
      exact lt_of_le_of_lt hle hr1
    exact Metric.eventually_nhds_iff.mp hev
  let u'_vec : DiskHilbert n A := (B_equiv D A).symm (v'_vec - B'_op (u_vec D A))
  have hu_deriv : HasDerivAt ufun u'_vec r₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope_v := hasDerivAt_iff_tendsto_slope.mp hv_deriv
    have hslope_B := hasDerivAt_iff_tendsto_slope.mp hB_deriv
    have hu_tend : Tendsto ufun (𝓝[≠] r₀) (𝓝 (u_vec D A)) := by
      rw [← hu_r₀]; exact hu_cont.tendsto.mono_left nhdsWithin_le_nhds
    have heval : Continuous (fun p : (DiskHilbert n A →L[ℂ] DiskHilbert n A) × DiskHilbert n A => p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous
    have hBu_tend : Tendsto (fun r => (slope Bfun r₀ r) (ufun r)) (𝓝[≠] r₀) (𝓝 (B'_op (u_vec D A))) :=
      (heval.tendsto (B'_op, u_vec D A)).comp (hslope_B.prodMk_nhds hu_tend)
    have hmain := (((B_equiv D A).symm.continuous.tendsto _).comp (hslope_v.sub hBu_tend))
    refine hmain.congr' ?_
    filter_upwards [inter_mem_nhdsWithin _ (isOpen_Ioo.mem_nhds hr₀_mem)] with r ⟨_hr_ne, hr_in⟩
    have hBu_r : Bfun r (ufun r) = vfun r := by
      simp only [Bfun, Kfun, ufun, vfun, hr_in, ↓reduceDIte]; exact B_op_u_vec (D_r r hr_in) A
    have hBu_0 : Bfun r₀ (ufun r₀) = vfun r₀ := by
      rw [hB_r₀, hu_r₀, hv_r₀]; exact B_op_u_vec D A
    have hB0_diff : B_equiv D A (ufun r - ufun r₀) = (vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r) := by
      change B_op D A (ufun r - ufun r₀) = _
      rw [← hB_r₀]
      simp only [map_sub, sub_apply, hBu_r, hBu_0]; abel
    have hsymm_eq : ufun r - ufun r₀ =
        (B_equiv D A).symm ((vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r)) := by
      rw [← hB0_diff, ContinuousLinearEquiv.symm_apply_apply]
    symm
    rw [slope_def_module, hsymm_eq, ← algebraMap_smul ℂ (r - r₀)⁻¹, ← map_smul,
      algebraMap_smul ℂ, smul_sub]
    have h1 : (r - r₀)⁻¹ • (vfun r - vfun r₀) = slope vfun r₀ r := (slope_def_module _ _ _).symm
    have h2 : (r - r₀)⁻¹ • (Bfun r - Bfun r₀) (ufun r) = (slope Bfun r₀ r) (ufun r) := by
      rw [slope_def_module, smul_apply]
    rw [h1, h2]; rfl
  -- Derivative of `phifun` at `r₀`
  let Nphi : DiskHilbert n A :=
    ⟨_, weighted_memLp_of_exp_decay_sh j hlam1 (phi_vec D A w hw) (phi_vec_scaled_memLp D A hlam1 hlam_w)⟩
  let phi'_vec : DiskHilbert n A := (((r₀⁻¹ : ℝ) : ℂ)) • Nphi
  have hphi_deriv : HasDerivAt phifun phi'_vec r₀ :=
    hasDerivAt_phifun_radius_sh D A j hw hlam1 hlam_lt hlam₀_w rfl rfl hsep_of_mem hw_r
  -- Combine into `HCircle` and `qCircle` derivatives
  have hH_raw := hasDerivAt_inner_complex_sh (hasDerivAt_lp2Conj_sh hphi_deriv) hu_deriv
  rw [hphi_r₀, hu_r₀, H_hl_radius_deriv_alg D A hj hw hlam1 hlam_sep hlam_w] at hH_raw
  have hKu_deriv := hasDerivAt_clm_apply_sh hK_deriv hu_deriv
  rw [hK_r₀, hu_r₀] at hKu_deriv
  have hq_raw := (hasDerivAt_inner_complex_sh (hasDerivAt_lp2Conj_sh hphi_deriv)
    (hasDerivAt_lp2Conj_sh hKu_deriv)).const_add (1 : ℂ)
  rw [hphi_r₀, hK_r₀, hu_r₀, q_hl_radius_deriv_alg D A hj hw hlam1 hlam_sep hlam_w] at hq_raw
  constructor
  · refine hH_raw.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr₀_mem] with r hr
    rw [← unionSet_withRadius_eq_sh D A hj (lt_trans hr_min_pos hr.1) (hsep_of_mem r hr),
      HCircle_unionSet, H_hl_eq_inner _ A w (hw_r r hr)]
    simp only [phifun, ufun, hr, ↓reduceDIte, D_r]
  · refine hq_raw.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_Ioo.mem_nhds hr₀_mem] with r hr
    rw [← unionSet_withRadius_eq_sh D A hj (lt_trans hr_min_pos hr.1) (hsep_of_mem r hr),
      qCircle_unionSet, q_hl_eq_inner _ A w (hw_r r hr)]
    simp only [phifun, Kfun, ufun, hr, ↓reduceDIte, D_r]

/-- Exact Feynman–Hellmann radius derivative of `H_hl` (`HCircle`) at `r = D.radius j`. -/
theorem hasDerivAt_H_hl_radius {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) (hj : j ∈ A) (w : ℂ) (hw : w ∉ D.unionSet A) :
    HasDerivAt (fun r : ℝ => HCircle (D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) r) w)
      (2 * ∑' k : ℕ, ((((k : ℝ) + 1 / 2) / D.radius j : ℝ) : ℂ) *
        (starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) * u_vec D A (⟨j, hj⟩, k) -
         starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)) * (K_op D A (u_vec D A)) (⟨j, hj⟩, k)))
      (D.radius j) :=
  (hasDerivAt_H_and_q_radius_core D A j hj w hw).1

/-- Exact Feynman–Hellmann radius derivative of `q_hl` (`qCircle`) at `r = D.radius j`. -/
theorem hasDerivAt_q_hl_radius {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) (hj : j ∈ A) (w : ℂ) (hw : w ∉ D.unionSet A) :
    HasDerivAt (fun r : ℝ => qCircle (D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) r) w)
      (2 * ∑' k : ℕ, ((((k : ℝ) + 1 / 2) / D.radius j : ℝ) : ℂ) *
        (starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) -
         starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k))))
      (D.radius j) :=
  (hasDerivAt_H_and_q_radius_core D A j hj w hw).2


/-- Exact Feynman–Hellmann radius derivative of `PsiCircle` (`Psi_hl`) at `r = D.radius j`
in weighted `ℓ²` form. -/
theorem hasDerivAt_Psi_hl_radius {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) (hj : j ∈ A) (w : ℂ) (hw : w ∉ D.unionSet A) :
    let α : ℕ → ℂ := fun k =>
      -(starRingEnd ℂ (q_hl D A w) * starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)) +
        H_hl D A w * u_w_vec D A w hw (⟨j, hj⟩, k))
    let β : ℕ → ℂ := fun k =>
      -(starRingEnd ℂ (q_hl D A w) * starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) +
        H_hl D A w * (K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k));
    HasDerivAt (fun r : ℝ => PsiCircle (D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) r) w)
      (4 * ∑' k : ℕ, (((k : ℝ) + 1 / 2) / D.radius j : ℝ) *
        (starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * α k -
         starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * β k).re)
      (D.radius j) := by
  intro α β
  have hH := hasDerivAt_H_hl_radius D A j hj w hw
  have hq := hasDerivAt_q_hl_radius D A j hj w hw
  have hnorm_q := hasDerivAt_norm_sq_complex_sh hq
  have hnorm_H := hasDerivAt_norm_sq_complex_sh hH
  have hdiff := hnorm_q.sub hnorm_H
  have hPsi_eq : (fun r : ℝ => PsiCircle (D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) r) w) =
      fun r : ℝ =>
        ‖qCircle (D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) r) w‖ ^ 2 -
        ‖HCircle (D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) r) w‖ ^ 2 := by
    funext r
    unfold PsiCircle qCircle HCircle
    split_ifs with h
    · rfl
    · simp
  rw [hPsi_eq]
  have hunion_self : D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) (D.radius j) = D.unionSet A := by
    ext z
    simp only [DiskFamily.unionSet, DiskFamily.disk, mem_union, mem_iUnion, exists_prop, Finset.mem_erase]
    constructor
    · rintro (⟨k, ⟨_, hkA⟩, hz⟩ | hz)
      · exact ⟨k, hkA, hz⟩
      · exact ⟨j, hj, hz⟩
    · rintro ⟨k, hkA, hz⟩
      by_cases hkj : k = j
      · subst hkj; right; exact hz
      · left; exact ⟨k, ⟨hkj, hkA⟩, hz⟩
  rw [hunion_self, qCircle_unionSet, HCircle_unionSet] at hdiff
  -- Identify the derivative value term-by-term
  obtain ⟨lam, hlam1, hlam_sep, hlam_w⟩ := exists_scaling_factor_for_point D A hw
  set r₀ : ℝ := D.radius j
  have hr₀_pos : 0 < r₀ := D.radius_pos j
  have hu_sc := u_vec_scaled_memLp D A hlam1 hlam_sep
  have hKu_sc := K_op_scaled_memLp D A hlam1 hlam_sep (u_vec D A)
  have huw_sc := u_w_vec_scaled_memLp D A hw hlam1 hlam_sep hlam_w
  have hKuw_sc := K_op_scaled_memLp D A hlam1 hlam_sep (u_w_vec D A w hw)
  have hu_m1 := exp_decay_fiber_moment_l1_sh hlam1 hu_sc ⟨j, hj⟩
  have hKu_m1 := exp_decay_fiber_moment_l1_sh hlam1 hKu_sc ⟨j, hj⟩
  have huw_l1 := exp_decay_fiber_l1_sh hlam1 huw_sc ⟨j, hj⟩
  have hKuw_l1 := exp_decay_fiber_l1_sh hlam1 hKuw_sc ⟨j, hj⟩
  let fH : ℕ → ℂ := fun k => ((((k : ℝ) + 1 / 2) / r₀ : ℝ) : ℂ) *
    (starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) * u_vec D A (⟨j, hj⟩, k) -
     starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)) * (K_op D A (u_vec D A)) (⟨j, hj⟩, k))
  let fq : ℕ → ℂ := fun k => ((((k : ℝ) + 1 / 2) / r₀ : ℝ) : ℂ) *
    (starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) -
     starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)))
  have hsum_fH : Summable fH := by
    refine Summable.of_norm ?_
    let M1 : ℝ := ∑' l : ℕ, ‖u_w_vec D A w hw (⟨j, hj⟩, l)‖
    let M2 : ℝ := ∑' l : ℕ, ‖(K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, l)‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (((hu_m1.mul_left M1).add (hKu_m1.mul_left M2)).mul_left r₀⁻¹)
    have hle1 : ‖u_w_vec D A w hw (⟨j, hj⟩, k)‖ ≤ M1 := huw_l1.le_tsum k (fun _ _ => norm_nonneg _)
    have hle2 : ‖(K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)‖ ≤ M2 := hKuw_l1.le_tsum k (fun _ _ => norm_nonneg _)
    have hk_le : ((k : ℝ) + 1 / 2) / r₀ ≤ r₀⁻¹ * ((k : ℝ) + 1) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr₀_pos.le)
    have hnorm_sub : ‖starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) * u_vec D A (⟨j, hj⟩, k) -
        starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)) * (K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖ ≤
        M1 * ‖u_vec D A (⟨j, hj⟩, k)‖ + M2 * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖ := by
      refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
      · rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
      · rw [norm_mul, RCLike.norm_conj]; exact mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)
    dsimp only [fH]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      (((k : ℝ) + 1 / 2) / r₀) * ‖_‖
          ≤ (r₀⁻¹ * ((k : ℝ) + 1)) * (M1 * ‖u_vec D A (⟨j, hj⟩, k)‖ + M2 * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖) :=
            mul_le_mul hk_le hnorm_sub (norm_nonneg _) (by positivity)
      _ = r₀⁻¹ * (M1 * (((k : ℝ) + 1) * ‖u_vec D A (⟨j, hj⟩, k)‖) +
            M2 * (((k : ℝ) + 1) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖)) := by ring
  have hsum_fq : Summable fq := by
    refine Summable.of_norm ?_
    let M1 : ℝ := ∑' l : ℕ, ‖u_w_vec D A w hw (⟨j, hj⟩, l)‖
    let M2 : ℝ := ∑' l : ℕ, ‖(K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, l)‖
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (((hKu_m1.mul_left M1).add (hu_m1.mul_left M2)).mul_left r₀⁻¹)
    have hle1 : ‖u_w_vec D A w hw (⟨j, hj⟩, k)‖ ≤ M1 := huw_l1.le_tsum k (fun _ _ => norm_nonneg _)
    have hle2 : ‖(K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k)‖ ≤ M2 := hKuw_l1.le_tsum k (fun _ _ => norm_nonneg _)
    have hk_le : ((k : ℝ) + 1 / 2) / r₀ ≤ r₀⁻¹ * ((k : ℝ) + 1) := by
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hr₀_pos.le)
    have hnorm_sub : ‖starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * starRingEnd ℂ (u_w_vec D A w hw (⟨j, hj⟩, k)) -
        starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * starRingEnd ℂ ((K_op D A (u_w_vec D A w hw)) (⟨j, hj⟩, k))‖ ≤
        M1 * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖ + M2 * ‖u_vec D A (⟨j, hj⟩, k)‖ := by
      refine le_trans (norm_sub_le _ _) (add_le_add ?_ ?_)
      · rw [norm_mul, RCLike.norm_conj, RCLike.norm_conj, mul_comm]
        exact mul_le_mul_of_nonneg_right hle1 (norm_nonneg _)
      · rw [norm_mul, RCLike.norm_conj, RCLike.norm_conj, mul_comm]
        exact mul_le_mul_of_nonneg_right hle2 (norm_nonneg _)
    dsimp only [fq]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    calc
      (((k : ℝ) + 1 / 2) / r₀) * ‖_‖
          ≤ (r₀⁻¹ * ((k : ℝ) + 1)) * (M1 * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖ + M2 * ‖u_vec D A (⟨j, hj⟩, k)‖) :=
            mul_le_mul hk_le hnorm_sub (norm_nonneg _) (by positivity)
      _ = r₀⁻¹ * (M1 * (((k : ℝ) + 1) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖) +
            M2 * (((k : ℝ) + 1) * ‖u_vec D A (⟨j, hj⟩, k)‖)) := by ring
  have hval :
      2 * (starRingEnd ℂ (q_hl D A w) * (2 * ∑' k : ℕ, fq k)).re -
      2 * (starRingEnd ℂ (H_hl D A w) * (2 * ∑' k : ℕ, fH k)).re =
      4 * ∑' k : ℕ, (((k : ℝ) + 1 / 2) / r₀ : ℝ) *
        (starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * α k -
         starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * β k).re := by
    have hconj_H : (starRingEnd ℂ (H_hl D A w) * (2 * ∑' k : ℕ, fH k)).re =
        (H_hl D A w * (2 * ∑' k : ℕ, starRingEnd ℂ (fH k))).re := by
      have hmap : starRingEnd ℂ (∑' k : ℕ, fH k) = ∑' k : ℕ, starRingEnd ℂ (fH k) :=
        Complex.conjCLE.map_tsum
      have h1 := Complex.conj_re (starRingEnd ℂ (H_hl D A w) * (2 * ∑' k : ℕ, fH k))
      simp only [map_mul, map_ofNat, RingHomCompTriple.comp_apply, RingHom.id_apply, hmap] at h1
      exact h1.symm
    rw [hconj_H]
    have hpull_q : starRingEnd ℂ (q_hl D A w) * (2 * ∑' k : ℕ, fq k) =
        2 * ∑' k : ℕ, starRingEnd ℂ (q_hl D A w) * fq k := by
      rw [← mul_assoc, mul_comm (starRingEnd ℂ (q_hl D A w)) 2, mul_assoc, ← tsum_mul_left]
    have hpull_H : H_hl D A w * (2 * ∑' k : ℕ, starRingEnd ℂ (fH k)) =
        2 * ∑' k : ℕ, H_hl D A w * starRingEnd ℂ (fH k) := by
      rw [← mul_assoc, mul_comm (H_hl D A w) 2, mul_assoc, ← tsum_mul_left]
    rw [hpull_q, hpull_H]
    have hsq_s : Summable (fun k : ℕ => starRingEnd ℂ (q_hl D A w) * fq k) := hsum_fq.mul_left _
    have hsH_s : Summable (fun k : ℕ => H_hl D A w * starRingEnd ℂ (fH k)) := by
      have hconj_s : Summable (fun k : ℕ => starRingEnd ℂ (fH k)) :=
        Summable.of_norm (by simpa [RCLike.norm_conj] using hsum_fH.norm)
      exact hconj_s.mul_left _
    have htwo_re : ∀ z : ℂ, (2 * z).re = 2 * z.re := fun z => by
      simp
    rw [htwo_re, htwo_re]
    have hcomb_re :
        2 * (2 * (∑' k : ℕ, starRingEnd ℂ (q_hl D A w) * fq k).re) -
        2 * (2 * (∑' k : ℕ, H_hl D A w * starRingEnd ℂ (fH k)).re) =
        4 * ((∑' k : ℕ, starRingEnd ℂ (q_hl D A w) * fq k) -
             (∑' k : ℕ, H_hl D A w * starRingEnd ℂ (fH k))).re := by
      rw [Complex.sub_re]; ring
    have hre_map : (∑' k : ℕ, (starRingEnd ℂ (q_hl D A w) * fq k - H_hl D A w * starRingEnd ℂ (fH k))).re =
        ∑' k : ℕ, (starRingEnd ℂ (q_hl D A w) * fq k - H_hl D A w * starRingEnd ℂ (fH k)).re :=
      Complex.reCLM.map_tsum (hsq_s.sub hsH_s)
    rw [hcomb_re, ← hsq_s.tsum_sub hsH_s, hre_map]
    congr 1
    refine tsum_congr fun k => ?_
    have hterm_eq : starRingEnd ℂ (q_hl D A w) * fq k - H_hl D A w * starRingEnd ℂ (fH k) =
        ((((k : ℝ) + 1 / 2) / r₀ : ℝ) : ℂ) *
          (starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * α k -
           starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) * β k) := by
      dsimp only [fq, fH, α, β]
      simp only [map_mul, map_sub, Complex.conj_ofReal,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      ring
    rw [hterm_eq, Complex.re_ofReal_mul]
  exact hval ▸ hdiff

/-!
## Section 5: Unconditional Proposition 4.1 (Schiffer–Hadamard Radial Variation Formula)
-/

/-- **Proposition 4.1 (Interior-Disk Form, 100% Unconditional)**:
for any `D : DiskFamily n`, `A : Finset (Fin n)`, `j ∈ A`, and `w ∉ D.unionSet A`,
`∂_{r_j} Ψ_{E_{A \ {j}} ∪ D(z_j, r)}(w)|_{r = r_j} = -(r_j / (2π)) ∫_0^{2π} Kw_hl D A w hw j θ dθ`. -/
theorem hasDerivAt_PsiCircle_radius_mem
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (hj : j ∈ A)
    (w : ℂ) (hw : w ∉ D.unionSet A) :
    HasDerivAt (fun r : ℝ => PsiCircle (D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) r) w)
      (-(D.radius j / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Kw_hl D A w hw j θ)
      (D.radius j) := by
  rw [integral_Kw_hl_eq_weighted_sum D A hw j hj]
  exact hasDerivAt_Psi_hl_radius D A j hj w hw

/-- Canonical `(A.card + 1)`-disk family representing `E_A ∪ closedBall (D.center i) t`
with the nucleated disk `i` placed at index `0 : Fin (A.card + 1)`. -/
def diskFamily_insert_withRadius
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (_hi : i ∉ A)
    (R : ℝ) (_hR : 0 < R)
    (hsep : ∀ j ∈ A, R + D.radius j < dist (D.center i) (D.center j))
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) R) :
    DiskFamily (A.card + 1) :=
  let e : { j : Fin n // j ∈ A } ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  { center := Fin.cases (D.center i) (fun k : Fin A.card => D.center (e.symm k).1)
    radius := Fin.cases t (fun k : Fin A.card => D.radius (e.symm k).1)
    radius_pos := fun m => by
      refine Fin.cases ?_ (fun k => ?_) m
      · exact ht.1
      · exact D.radius_pos (e.symm k).1
    disjoint := fun a b => by
      refine Fin.cases ?_ (fun k₁ => ?_) a
      · refine Fin.cases ?_ (fun k₂ => ?_) b
        · intro hab; exact (hab rfl).elim
        · intro _
          simp only [Fin.cases_zero, Fin.cases_succ]
          have h1 := hsep (e.symm k₂).1 (e.symm k₂).2
          linarith [ht.2]
      · refine Fin.cases ?_ (fun k₂ => ?_) b
        · intro _
          simp only [Fin.cases_zero, Fin.cases_succ]
          have h1 := hsep (e.symm k₁).1 (e.symm k₁).2
          rw [dist_comm]
          linarith [ht.2]
        · intro hab
          simp only [Fin.cases_succ]
          have hk : k₁ ≠ k₂ := fun h => hab (by rw [h])
          have hne : (e.symm k₁).1 ≠ (e.symm k₂).1 := fun h => hk (e.symm.injective (Subtype.ext h))
          exact D.disjoint (e.symm k₁).1 (e.symm k₂).1 hne }

@[simp]
lemma diskFamily_insert_withRadius_center_zero
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    (R : ℝ) (hR : 0 < R)
    (hsep : ∀ j ∈ A, R + D.radius j < dist (D.center i) (D.center j))
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) R) :
    (diskFamily_insert_withRadius D A i hi R hR hsep t ht).center 0 = D.center i := rfl

@[simp]
lemma diskFamily_insert_withRadius_radius_zero
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    (R : ℝ) (hR : 0 < R)
    (hsep : ∀ j ∈ A, R + D.radius j < dist (D.center i) (D.center j))
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) R) :
    (diskFamily_insert_withRadius D A i hi R hR hsep t ht).radius 0 = t := rfl

lemma diskFamily_insert_withRadius_unionSet_erase_zero
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    (R : ℝ) (hR : 0 < R)
    (hsep : ∀ j ∈ A, R + D.radius j < dist (D.center i) (D.center j))
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) R) :
    (diskFamily_insert_withRadius D A i hi R hR hsep t ht).unionSet (Finset.univ.erase 0) =
      D.unionSet A := by
  let e : { j : Fin n // j ∈ A } ≃ Fin A.card := Fintype.equivFinOfCardEq (Fintype.card_coe A)
  ext z
  simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, exists_prop, Finset.mem_erase,
    Finset.mem_univ, and_true]
  constructor
  · rintro ⟨m, hm0, hzm⟩
    refine Fin.cases ?_ (fun k => ?_) m hm0 hzm
    · intro h0; exact (h0 rfl).elim
    · intro _ hzk
      exact ⟨(e.symm k).1, (e.symm k).2, by simpa [diskFamily_insert_withRadius, e] using hzk⟩
  · rintro ⟨j, hjA, hzj⟩
    let k : Fin A.card := e ⟨j, hjA⟩
    refine ⟨k.succ, Fin.succ_ne_zero k, ?_⟩
    have hsymm : (e.symm k).1 = j := by simp [k]
    simpa [diskFamily_insert_withRadius, e, hsymm] using hzj

lemma diskFamily_insert_withRadius_unionSet_univ
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    (R : ℝ) (hR : 0 < R)
    (hsep : ∀ j ∈ A, R + D.radius j < dist (D.center i) (D.center j))
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) R) :
    (diskFamily_insert_withRadius D A i hi R hR hsep t ht).unionSet Finset.univ =
      D.unionSet A ∪ Metric.closedBall (D.center i) t := by
  have huniv : (Finset.univ : Finset (Fin (A.card + 1))) = insert 0 (Finset.univ.erase 0) :=
    (Finset.insert_erase (Finset.mem_univ 0)).symm
  rw [huniv, DiskFamily.unionSet_insert,
    diskFamily_insert_withRadius_unionSet_erase_zero D A i hi R hR hsep t ht,
    Set.union_comm]
  rfl

lemma diskFamily_insert_withRadius_notMem
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    (R : ℝ) (hR : 0 < R)
    (hsep : ∀ j ∈ A, R + D.radius j < dist (D.center i) (D.center j))
    {w : ℂ} (hw : w ∉ D.unionSet A ∪ Metric.closedBall (D.center i) R)
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) R) :
    w ∉ (diskFamily_insert_withRadius D A i hi R hR hsep t ht).unionSet Finset.univ := by
  rw [diskFamily_insert_withRadius_unionSet_univ D A i hi R hR hsep t ht]
  intro hmem
  apply hw
  rcases hmem with hA | ht_ball
  · exact Or.inl hA
  · exact Or.inr (Metric.closedBall_subset_closedBall ht.2 ht_ball)

/-- **Proposition 4.1 (Unconditional Schiffer–Hadamard Radial Variation Formula for `Ψ_Ω(w)`)**:
for any `D : DiskFamily n`, `A : Finset (Fin n)`, `i ∉ A`, `R > 0` separated from `A`,
`w ∉ E_A ∪ closedBall (z_i, R)`, and every `t ∈ (0, R]`,
`∂_r Ψ_{E_A ∪ D(z_i, r)}(w)|_{r = t} = -(t / (2π)) ∫_0^{2π} Kw_hl Dt univ w hw_t 0 θ dθ`,
100% unconditionally with ZERO `sorry`, ZERO `admit`, and ZERO `axiom`! -/
theorem hasDerivAt_PsiCircle_radius_unconditional
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    (R : ℝ) (hR : 0 < R)
    (hsep : ∀ j ∈ A, R + D.radius j < dist (D.center i) (D.center j))
    (w : ℂ) (hw : w ∉ D.unionSet A ∪ Metric.closedBall (D.center i) R) :
    ∀ t (ht : t ∈ Set.Ioc (0 : ℝ) R),
      let Dt : DiskFamily (A.card + 1) :=
        diskFamily_insert_withRadius D A i hi R hR hsep t ht
      let hw_t : w ∉ Dt.unionSet Finset.univ :=
        diskFamily_insert_withRadius_notMem D A i hi R hR hsep hw t ht
      HasDerivAt (fun r : ℝ => PsiCircle (D.unionSet A ∪ Metric.closedBall (D.center i) r) w)
        (-(t / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Kw_hl Dt Finset.univ w hw_t 0 θ)
        t := by
  intro t ht Dt hw_t
  have h := hasDerivAt_PsiCircle_radius_mem Dt Finset.univ 0 (Finset.mem_univ 0) w hw_t
  simpa only [Dt, diskFamily_insert_withRadius_unionSet_erase_zero,
    diskFamily_insert_withRadius_center_zero, diskFamily_insert_withRadius_radius_zero] using h

end

end AnalyticCapacitySubadditivity
