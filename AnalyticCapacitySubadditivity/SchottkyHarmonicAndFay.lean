import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.LatticeGaussianRSD
import AnalyticCapacitySubadditivity.ThetaCharacteristics
import AnalyticCapacitySubadditivity.PoissonSummationMultiDim
import AnalyticCapacitySubadditivity.SchurAndWronskian
import AnalyticCapacitySubadditivity.TwoDiskUnconditional
import AnalyticCapacitySubadditivity.HilbertHardyLaurent
import AnalyticCapacitySubadditivity.HilbertHadamardBridge
import AnalyticCapacitySubadditivity.SchifferHadamardCircle
import Mathlib.Analysis.InnerProductSpace.Harmonic.Constructions
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Schottky Double, Genus-0/1 Unconditional Identities, and Minimal Static Fay Bridge

This module builds the Schottky-double, harmonic-measure, low-genus unconditional (`g = 0` and
`g = 1`), and strictly minimal static-Fay bridge layer on top of `SchifferHadamardCircle.lean`,
`SchurAndWronskian.lean`, `ThetaCharacteristics.lean`, `PoissonSummationMultiDim.lean`,
`LatticeGaussianRSD.lean`, and `TwoDiskUnconditional.lean`.
-/

open Complex Metric Set Filter Topology Matrix
open scoped Real BigOperators InnerProductSpace

namespace AnalyticCapacitySubadditivity

noncomputable section

/-!
## Part 1: 100% Unconditional Genus-0 (`A.card = 1`) Single-Disk Identities and `Kw_hl ≥ 0`
-/

private lemma u_w_vec_singleton {n : ℕ} (D : DiskFamily n) (j : Fin n) (w : ℂ)
    (hw : w ∉ D.unionSet {j}) :
    u_w_vec D {j} w hw = lp2Conj (phi_vec D {j} w hw) := by
  have hB : B_op D {j} = ContinuousLinearMap.id ℂ (DiskHilbert n {j}) := by
    rw [B_op_def, K_op_singleton]
    ext x p
    simp
  have h := B_op_u_w_vec D {j} w hw
  rw [hB, ContinuousLinearMap.id_apply] at h
  exact h

private lemma q_hl_single_disk_eq_one {n : ℕ} (D : DiskFamily n) (j : Fin n) (z : ℂ) :
    q_hl D {j} z = 1 := by
  simp [q_hl, K_op_singleton]

private lemma H_hl_single_disk_eq {n : ℕ} (D : DiskFamily n) (j : Fin n) (z : ℂ) :
    H_hl D {j} z = (D.radius j : ℂ) / (z - D.center j) := by
  rw [H_hl, u_vec_singleton]
  let p₀ : DiskIdx n {j} := (⟨j, Finset.mem_singleton_self j⟩, 0)
  have hsingle : (∑' p : DiskIdx n {j}, phi_entry D {j} z p * v_vec D {j} p) =
      phi_entry D {j} z p₀ * v_vec D {j} p₀ := by
    refine tsum_eq_single p₀ ?_
    intro p hp
    have hp2 : p.2 ≠ 0 := by
      intro h0
      apply hp
      exact Prod.ext (Subtype.ext (Finset.mem_singleton.mp p.1.2)) h0
    simp [v_vec_apply, hp2]
  rw [hsingle, phi_entry, v_vec_apply]
  simp only [p₀, Nat.cast_zero, zero_add, pow_one, ↓reduceIte]
  have hsqrt : D.radius j ^ (1 / 2 : ℝ) * Real.sqrt (D.radius j) = D.radius j := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add (D.radius_pos j)]
    norm_num
  calc
    ((D.radius j ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (z - D.center j) * (Real.sqrt (D.radius j) : ℂ)
        = ((D.radius j ^ (1 / 2 : ℝ) * Real.sqrt (D.radius j) : ℝ) : ℂ) / (z - D.center j) := by
          rw [Complex.ofReal_mul]; ring
    _ = (D.radius j : ℂ) / (z - D.center j) := by rw [hsqrt]

private lemma S_hl_single_disk_of_lt {n : ℕ} (D : DiskFamily n) (j : Fin n) {z w : ℂ}
    (hw : w ∉ D.unionSet {j})
    (hprod : D.radius j ^ 2 < ‖z - D.center j‖ * ‖w - D.center j‖) :
    S_hl D {j} z w hw =
      (D.radius j : ℂ) /
        ((z - D.center j) * starRingEnd ℂ (w - D.center j) - ((D.radius j ^ 2 : ℝ) : ℂ)) := by
  have hr : 0 < D.radius j := D.radius_pos j
  set P : ℂ := (z - D.center j) * starRingEnd ℂ (w - D.center j) with hP_def
  have hP_norm : ‖P‖ = ‖z - D.center j‖ * ‖w - D.center j‖ := by
    rw [hP_def, norm_mul, Complex.norm_conj]
  have hP_pos : 0 < ‖P‖ := lt_trans (sq_pos_of_pos hr) (by rwa [hP_norm])
  have hP_ne : P ≠ 0 := norm_ne_zero_iff.mp hP_pos.ne'
  have hP_sub_ne : P - ((D.radius j ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    have hEq : P = ((D.radius j ^ 2 : ℝ) : ℂ) := sub_eq_zero.mp h0
    have hn := congrArg norm hEq
    rw [hP_norm, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hn
    linarith
  let e : ℕ ≃ DiskIdx n {j} :=
    { toFun := fun k => (⟨j, Finset.mem_singleton_self j⟩, k)
      invFun := fun p => p.2
      left_inv := fun _ => rfl
      right_inv := fun p => Prod.ext (Subtype.ext (Finset.mem_singleton.mp p.1.2).symm) rfl }
  rw [S_hl, u_w_vec_singleton D j w hw, ← Equiv.tsum_eq e]
  set q : ℂ := ((D.radius j ^ 2 : ℝ) : ℂ) / P with hq_def
  have hterm : ∀ k : ℕ,
      phi_entry D {j} z (e k) * lp2Conj (phi_vec D {j} w hw) (e k) =
        ((D.radius j : ℂ) / P) * q ^ k := by
    intro k
    have hek : e k = (⟨j, Finset.mem_singleton_self j⟩, k) := rfl
    rw [hek, lp2Conj_apply, phi_vec_apply, phi_entry, phi_entry, map_div₀, map_pow,
      Complex.conj_ofReal]
    have hrpow : D.radius j ^ ((k : ℝ) + 1 / 2) * D.radius j ^ ((k : ℝ) + 1 / 2) =
        D.radius j * (D.radius j ^ 2) ^ k := by
      rw [← Real.rpow_add hr]
      have hexp : ((k : ℝ) + 1 / 2) + ((k : ℝ) + 1 / 2) = ((2 * k + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast, pow_succ, mul_comm, pow_mul]
    have hmul_pow : (z - D.center j) ^ (k + 1) * (starRingEnd ℂ (w - D.center j)) ^ (k + 1) =
        P * P ^ k := by
      rw [← mul_pow, pow_succ', ← hP_def]
    rw [div_mul_div_comm, ← Complex.ofReal_mul, hrpow, hmul_pow, Complex.ofReal_mul,
      Complex.ofReal_pow, hq_def, div_pow, div_mul_div_comm]
  simp_rw [hterm, tsum_mul_left]
  have hq_norm : ‖q‖ < 1 := by
    rw [hq_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), div_lt_one hP_pos,
      hP_norm]
    exact hprod
  rw [tsum_geometric_of_norm_lt_one hq_norm, hq_def]
  field_simp [hP_ne, hP_sub_ne]

/-- Exact single-disk (`A = {j}`) Szegő kernel formula. -/
lemma S_hl_single_disk {n : ℕ} (D : DiskFamily n) (j : Fin n) {z w : ℂ}
    (hz : z ∉ D.unionSet {j}) (hw : w ∉ D.unionSet {j}) :
    S_hl D {j} z w hw =
      (D.radius j : ℂ) /
        ((z - D.center j) * starRingEnd ℂ (w - D.center j) - ((D.radius j ^ 2 : ℝ) : ℂ)) := by
  have hz_gt : D.radius j < ‖z - D.center j‖ := by
    by_contra hle
    push Not at hle
    exact hz (Set.mem_biUnion (Finset.mem_singleton_self j)
      (by simpa [DiskFamily.disk, mem_closedBall, dist_eq_norm] using hle))
  have hw_gt : D.radius j < ‖w - D.center j‖ := by
    by_contra hle
    push Not at hle
    exact hw (Set.mem_biUnion (Finset.mem_singleton_self j)
      (by simpa [DiskFamily.disk, mem_closedBall, dist_eq_norm] using hle))
  have hr : 0 < D.radius j := D.radius_pos j
  exact S_hl_single_disk_of_lt D j hw (by nlinarith)

/-- Exact single-disk (`A = {j}`) Garabedian kernel formula: `L_hl(z, w) = (z - w)⁻¹`. -/
lemma L_hl_single_disk {n : ℕ} (D : DiskFamily n) (j : Fin n) {z w : ℂ}
    (hw : w ∉ D.unionSet {j}) :
    L_hl D {j} z w hw = (z - w)⁻¹ := by
  simp [L_hl, K_op_singleton]

/-- Exact single-disk (`A = {j}`, genus `0`) Schiffer–Hadamard boundary kernel formula. -/
theorem Kw_hl_single_disk_eq {n : ℕ} (D : DiskFamily n) (j : Fin n) {w : ℂ}
    (hw : w ∉ D.unionSet {j}) (θ : ℝ) :
    Kw_hl D {j} w hw j θ =
      let w' := (w - D.center j) / (D.radius j : ℂ)
      let ζ' := Complex.exp ((θ : ℂ) * Complex.I)
      (4 / D.radius j ^ 2) * (‖w'‖ ^ 2 - 1) * (w' * starRingEnd ℂ ζ').im ^ 2 /
        (‖w'‖ ^ 2 * ‖w' - ζ'‖ ^ 4) := by
  dsimp only
  set w' : ℂ := (w - D.center j) / (D.radius j : ℂ) with hw'_def
  set ζ' : ℂ := Complex.exp ((θ : ℂ) * Complex.I) with hζ'_def
  have hr : 0 < D.radius j := D.radius_pos j
  have hrC : (D.radius j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hw_gt : D.radius j < ‖w - D.center j‖ := by
    by_contra hle
    push Not at hle
    exact hw (Set.mem_biUnion (Finset.mem_singleton_self j)
      (by simpa [DiskFamily.disk, mem_closedBall, dist_eq_norm] using hle))
  have hw'_gt : 1 < ‖w'‖ := by
    rw [hw'_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (one_lt_div hr).mpr hw_gt
  have hζ'_norm : ‖ζ'‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
  set ζ : ℂ := radialPoint D j θ 0
  set τ : ℂ := Complex.I * ζ'
  have hζ_eq : (ζ - D.center j) / (D.radius j : ℂ) = ζ' := by
    simp only [ζ, radialPoint, add_zero, add_sub_cancel_left, hζ'_def]
    field_simp [hrC]
  let Fw_unit : ℂ → ℂ := fun u =>
    (1 : ℂ) * (u - w')⁻¹ - w'⁻¹ * (u * starRingEnd ℂ w' - 1)⁻¹
  have hopen_dom : IsOpen {z : ℂ | D.radius j ^ 2 < ‖z - D.center j‖ * ‖w - D.center j‖} :=
    isOpen_lt continuous_const (((continuous_id.sub continuous_const).norm).mul continuous_const)
  have hζ_mem : ζ ∈ {z : ℂ | D.radius j ^ 2 < ‖z - D.center j‖ * ‖w - D.center j‖} := by
    change D.radius j ^ 2 < ‖ζ - D.center j‖ * ‖w - D.center j‖
    have hζ_norm : ‖ζ - D.center j‖ = D.radius j := by
      simp [ζ, radialPoint, Complex.norm_real, Real.norm_of_nonneg hr.le,
        Complex.norm_exp_ofReal_mul_I]
    rw [hζ_norm]
    nlinarith
  have hFw_ev : Fw_hl D {j} w hw =ᶠ[𝓝 ζ]
      fun z : ℂ => (D.radius j : ℂ)⁻¹ * Fw_unit ((z - D.center j) / (D.radius j : ℂ)) := by
    filter_upwards [hopen_dom.mem_nhds hζ_mem] with z hz
    simp only [Fw_hl, q_hl_single_disk_eq_one, H_hl_single_disk_eq, L_hl_single_disk D j hw,
      S_hl_single_disk_of_lt D j hw hz, Fw_unit, map_one, one_mul, hw'_def]
    have hwz_ne : w - D.center j ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hw_gt; linarith
    have h1 : (z - w)⁻¹ = (D.radius j : ℂ)⁻¹ * ((z - D.center j) / (D.radius j : ℂ) -
        (w - D.center j) / (D.radius j : ℂ))⁻¹ := by
      have hsub : (z - D.center j) / (D.radius j : ℂ) - (w - D.center j) / (D.radius j : ℂ) =
          (z - w) / (D.radius j : ℂ) := by
        rw [← sub_div]; congr 1; ring
      rw [hsub, inv_div]
      field_simp [hrC]
    have h2 : (D.radius j : ℂ) / (w - D.center j) *
          ((D.radius j : ℂ) /
            ((z - D.center j) * starRingEnd ℂ (w - D.center j) - ((D.radius j ^ 2 : ℝ) : ℂ))) =
        (D.radius j : ℂ)⁻¹ * (((w - D.center j) / (D.radius j : ℂ))⁻¹ *
          ((z - D.center j) / (D.radius j : ℂ) *
            starRingEnd ℂ ((w - D.center j) / (D.radius j : ℂ)) - 1)⁻¹) := by
      have hden : (z - D.center j) / (D.radius j : ℂ) *
            starRingEnd ℂ ((w - D.center j) / (D.radius j : ℂ)) - 1 =
          ((z - D.center j) * starRingEnd ℂ (w - D.center j) - ((D.radius j ^ 2 : ℝ) : ℂ)) /
            ((D.radius j : ℂ) ^ 2) := by
        simp only [map_div₀, Complex.conj_ofReal, Complex.ofReal_pow]
        field_simp [hrC]
      rw [hden, inv_div, inv_div]
      field_simp [hrC, hwz_ne]
    rw [h1, h2]
    ring
  have hζw'_ne : ζ' - w' ≠ 0 := by
    intro h0
    have heq : ζ' = w' := sub_eq_zero.mp h0
    rw [heq] at hζ'_norm
    linarith
  have hden_unit_ne : ζ' * starRingEnd ℂ w' - 1 ≠ 0 := by
    intro h0
    have h1 : ζ' * starRingEnd ℂ w' = 1 := sub_eq_zero.mp h0
    have hn := congrArg norm h1
    simp only [norm_mul, hζ'_norm, one_mul, Complex.norm_conj, norm_one] at hn
    linarith
  have hFw_unit_diff : DifferentiableAt ℂ Fw_unit ζ' := by
    have hL : DifferentiableAt ℂ (fun u : ℂ => (u - w')⁻¹) ζ' :=
      ((differentiableAt_id.sub_const w').inv hζw'_ne)
    have hS : DifferentiableAt ℂ (fun u : ℂ => (u * starRingEnd ℂ w' - 1)⁻¹) ζ' :=
      (((differentiableAt_id.mul_const (starRingEnd ℂ w')).sub_const (1 : ℂ)).inv hden_unit_ne)
    exact (hL.const_mul (1 : ℂ)).sub (hS.const_mul w'⁻¹)
  have hlin : HasDerivAt (fun z : ℂ => (z - D.center j) / (D.radius j : ℂ))
      ((D.radius j : ℂ)⁻¹) ζ := by
    simpa [one_div] using ((hasDerivAt_id ζ).sub_const (D.center j)).div_const (D.radius j : ℂ)
  have hcomp : HasDerivAt
      (fun z : ℂ => (D.radius j : ℂ)⁻¹ * Fw_unit ((z - D.center j) / (D.radius j : ℂ)))
      ((D.radius j : ℂ)⁻¹ * (deriv Fw_unit ζ' * (D.radius j : ℂ)⁻¹)) ζ := by
    have hc : HasDerivAt (fun z : ℂ => Fw_unit ((z - D.center j) / (D.radius j : ℂ)))
        (deriv Fw_unit ζ' * (D.radius j : ℂ)⁻¹) ζ := by
      have hd : HasDerivAt Fw_unit (deriv Fw_unit ζ') ((ζ - D.center j) / (D.radius j : ℂ)) := by
        rw [hζ_eq]; exact hFw_unit_diff.hasDerivAt
      exact hd.comp ζ hlin
    exact hc.const_mul (D.radius j : ℂ)⁻¹
  have hderiv_Fw : deriv (Fw_hl D {j} w hw) ζ =
      (((D.radius j ^ 2)⁻¹ : ℝ) : ℂ) * deriv Fw_unit ζ' := by
    rw [hFw_ev.deriv_eq, hcomp.deriv]
    push_cast
    ring
  have hq'_zero : deriv (q_hl D {j}) ζ = 0 := by
    have hqfun : q_hl D {j} = fun _ => (1 : ℂ) := funext (q_hl_single_disk_eq_one D j)
    rw [hqfun, deriv_const]
  have hunit := genus_zero_unit_disk_Kw hw'_gt hζ'_norm
  have hKw_unit :
      (-2 : ℝ) * (((1 * deriv Fw_unit ζ' - deriv (fun _ : ℂ => (1 : ℂ)) ζ' * Fw_unit ζ') *
          τ ^ 2).re) =
        4 * (‖w'‖ ^ 2 - 1) * (w' * starRingEnd ℂ ζ').im ^ 2 / (‖w'‖ ^ 2 * ‖w' - ζ'‖ ^ 4) := by
    simpa [Fw_unit, τ] using hunit.2.1
  have hq'_const : deriv (fun _ : ℂ => (1 : ℂ)) ζ' = 0 := deriv_const _ _
  rw [hq'_const, zero_mul, sub_zero, one_mul] at hKw_unit
  simp only [Kw_hl]
  change (-2 : ℝ) * (((q_hl D {j} ζ * deriv (Fw_hl D {j} w hw) ζ -
      deriv (q_hl D {j}) ζ * Fw_hl D {j} w hw ζ) * τ ^ 2).re) = _
  rw [q_hl_single_disk_eq_one, hq'_zero, zero_mul, sub_zero, one_mul, hderiv_Fw]
  have hre : ((((D.radius j ^ 2)⁻¹ : ℝ) : ℂ) * deriv Fw_unit ζ' * τ ^ 2).re =
      (D.radius j ^ 2)⁻¹ * (deriv Fw_unit ζ' * τ ^ 2).re := by
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre]
  calc
    (-2 : ℝ) * ((D.radius j ^ 2)⁻¹ * (deriv Fw_unit ζ' * τ ^ 2).re)
        = (D.radius j ^ 2)⁻¹ * ((-2 : ℝ) * (deriv Fw_unit ζ' * τ ^ 2).re) := by ring
    _ = (D.radius j ^ 2)⁻¹ *
          (4 * (‖w'‖ ^ 2 - 1) * (w' * starRingEnd ℂ ζ').im ^ 2 / (‖w'‖ ^ 2 * ‖w' - ζ'‖ ^ 4)) := by
          rw [hKw_unit]
    _ = (4 / D.radius j ^ 2) * (‖w'‖ ^ 2 - 1) * (w' * starRingEnd ℂ ζ').im ^ 2 /
          (‖w'‖ ^ 2 * ‖w' - ζ'‖ ^ 4) := by ring

/-- 100% unconditional nonnegativity of `Kw_hl` on any single disk `A = {j}`. -/
theorem Kw_hl_nonneg_single_disk {n : ℕ} (D : DiskFamily n) (j : Fin n) {w : ℂ}
    (hw : w ∉ D.unionSet {j}) (θ : ℝ) :
    0 ≤ Kw_hl D {j} w hw j θ := by
  rw [Kw_hl_single_disk_eq D j hw θ]
  dsimp only
  have hr : 0 < D.radius j := D.radius_pos j
  have hw_gt : D.radius j < ‖w - D.center j‖ := by
    by_contra hle
    push Not at hle
    exact hw (Set.mem_biUnion (Finset.mem_singleton_self j)
      (by simpa [DiskFamily.disk, mem_closedBall, dist_eq_norm] using hle))
  have hw'_gt : 1 < ‖(w - D.center j) / (D.radius j : ℂ)‖ := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
    exact (one_lt_div hr).mpr hw_gt
  have hw'_sq : 0 ≤ ‖(w - D.center j) / (D.radius j : ℂ)‖ ^ 2 - 1 := by nlinarith
  positivity

/-- 100% unconditional nonnegativity of `Kw_hl` for any disk subset `A` of cardinality `1`
(genus `0`). -/
theorem Kw_hl_nonneg_of_card_eq_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : A.card = 1) (j : Fin n) (hj : j ∈ A) {w : ℂ} (hw : w ∉ D.unionSet A) (θ : ℝ) :
    0 ≤ Kw_hl D A w hw j θ := by
  obtain ⟨k, rfl⟩ := Finset.card_eq_one.mp hcard
  have hkj : j = k := Finset.mem_singleton.mp hj
  subst hkj
  exact Kw_hl_nonneg_single_disk D j hw θ

/-- 100% unconditional nonpositivity of the radial derivative of `PsiCircle` for a single growing
disk (`A = ∅`, genus `0`). -/
theorem hasDerivAt_PsiCircle_radius_single_disk_nonpos
    {n : ℕ} (D : DiskFamily n) (i : Fin n) (R : ℝ) (hR : 0 < R)
    (w : ℂ) (hw : w ∉ D.unionSet ∅ ∪ Metric.closedBall (D.center i) R) :
    ∀ t ∈ Set.Ioc (0 : ℝ) R,
      ∃ d : ℝ, d ≤ 0 ∧
        HasDerivAt (fun r : ℝ => PsiCircle (D.unionSet ∅ ∪ Metric.closedBall (D.center i) r) w)
          d t := by
  intro t ht
  have hsep : ∀ j ∈ (∅ : Finset (Fin n)), R + D.radius j < dist (D.center i) (D.center j) := by
    intro j hj; exact absurd hj (Finset.notMem_empty j)
  let Dt : DiskFamily ((∅ : Finset (Fin n)).card + 1) :=
    diskFamily_insert_withRadius D ∅ i (Finset.notMem_empty i) R hR hsep t ht
  let hw_t : w ∉ Dt.unionSet Finset.univ :=
    diskFamily_insert_withRadius_notMem D ∅ i (Finset.notMem_empty i) R hR hsep hw t ht
  refine ⟨-(t / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Kw_hl Dt Finset.univ w hw_t 0 θ,
    ?_, hasDerivAt_PsiCircle_radius_unconditional D ∅ i (Finset.notMem_empty i) R hR hsep w hw t ht⟩
  have hint_nonneg :
      0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), Kw_hl Dt Finset.univ w hw_t 0 θ := by
    refine intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_
    have hcard : (Finset.univ : Finset (Fin ((∅ : Finset (Fin n)).card + 1))).card = 1 := by
      rw [Finset.card_univ, Fintype.card_fin]; simp
    exact Kw_hl_nonneg_of_card_eq_one Dt Finset.univ hcard 0 (Finset.mem_univ 0) hw_t θ
  have hfac : 0 ≤ t / (2 * Real.pi) := div_nonneg ht.1.le (by positivity)
  nlinarith

/-!
## Part 2: 100% Unconditional Genus-1 (`n = 2`) Harmonic Measure, Period Matrix, and `n ≤ 2`
Strong Submodularity
-/

/-- Rigid-motion alignment sending `z₁ ↦ 0` and `z₂ ↦ dist z₁ z₂` on the positive real axis. -/
def twoDiskAlign (z₁ z₂ : ℂ) (z : ℂ) : ℂ :=
  (z - z₁) * ((dist z₁ z₂ : ℂ) / (z₂ - z₁))

/-- Concrete general two-disk symmetric Möbius map sending `(D(z₁, r₁) ∪ D(z₂, r₂))ᶜ` onto the
symmetric concentric annulus `{e^{-τ} < |w| < e^τ}` with `τ = coaxalTau r₁ r₂ (dist z₁ z₂)`. -/
def twoDiskMobius (z₁ z₂ : ℂ) (r₁ r₂ : ℝ) (z : ℂ) : ℂ :=
  (Real.exp ((coaxalAlpha r₁ r₂ (dist z₁ z₂) - coaxalBeta r₁ r₂ (dist z₁ z₂)) / 2) : ℂ) *
    coaxalMobius r₁ r₂ (dist z₁ z₂) (twoDiskAlign z₁ z₂ z)

/-- Concrete Genus-1 harmonic measure `ω` of `∂D₂` relative to `(D(z₁, r₁) ∪ D(z₂, r₂))ᶜ`,
mapping `∂D₁` to `0`, `∂D₂` to `1`, and `(D₁ ∪ D₂)ᶜ` into `(0, 1)`. -/
def genus1HarmonicMeasure (z₁ z₂ : ℂ) (r₁ r₂ : ℝ) (z : ℂ) : ℝ :=
  Real.log ‖twoDiskMobius z₁ z₂ r₁ r₂ z‖ / (2 * coaxalTau r₁ r₂ (dist z₁ z₂)) + 1 / 2

private lemma twoDiskAlign_norm {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (z : ℂ) :
    ‖twoDiskAlign z₁ z₂ z‖ = dist z z₁ := by
  have hd_eq : ‖z₂ - z₁‖ = dist z₁ z₂ := by rw [dist_comm, dist_eq_norm]
  have hd_pos : 0 < dist z₁ z₂ := dist_pos.mpr hne
  rw [twoDiskAlign, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le,
    hd_eq, div_self hd_pos.ne', mul_one, ← dist_eq_norm]

private lemma twoDiskAlign_sub_dist_norm {z₁ z₂ : ℂ} (hne : z₁ ≠ z₂) (z : ℂ) :
    ‖twoDiskAlign z₁ z₂ z - (dist z₁ z₂ : ℂ)‖ = dist z z₂ := by
  have hsub_ne : z₂ - z₁ ≠ 0 := sub_ne_zero.mpr hne.symm
  have hrew : twoDiskAlign z₁ z₂ z - (dist z₁ z₂ : ℂ) =
      (z - z₂) * ((dist z₁ z₂ : ℂ) / (z₂ - z₁)) := by
    rw [twoDiskAlign]
    field_simp [hsub_ne]
    ring
  have hd_eq : ‖z₂ - z₁‖ = dist z₁ z₂ := by rw [dist_comm, dist_eq_norm]
  have hd_pos : 0 < dist z₁ z₂ := dist_pos.mpr hne
  rw [hrew, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hd_pos.le,
    hd_eq, div_self hd_pos.ne', mul_one, ← dist_eq_norm]

private lemma coaxalX1_lt_r1 {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : r₁ + r₂ < d) : coaxalX1 r₁ r₂ d < r₁ := by
  have hx1_pos : 0 < coaxalX1 r₁ r₂ d := coaxalX1_pos hr₁ hr₂ hdisj
  have hlt : coaxalX1 r₁ r₂ d < coaxalX2 r₁ r₂ d := by
    simp only [coaxalX1, coaxalX2]
    linarith [coaxalC_pos hr₁ hr₂ hdisj]
  have hprod := coaxalX1_mul_X2 hr₁ hr₂ hdisj
  nlinarith

private lemma coaxal_d_sub_X2_pos_and_lt_r2 {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : r₁ + r₂ < d) : 0 < d - coaxalX2 r₁ r₂ d ∧ d - coaxalX2 r₁ r₂ d < r₂ := by
  have hd : d ≠ 0 := by linarith
  have hds := coaxal_d_sub_S_gt_r2 hr₁ hr₂ hdisj
  have hc := coaxalC_pos hr₁ hr₂ hdisj
  have hcs := coaxalC_sq hr₁ hr₂ hdisj
  have hds_sq : (d - coaxalS r₁ r₂ d) ^ 2 - r₂ ^ 2 = (coaxalS r₁ r₂ d) ^ 2 - r₁ ^ 2 := by
    simp only [coaxalS]; field_simp [hd]; ring
  have hy2_pos : 0 < d - coaxalX2 r₁ r₂ d := by
    have : coaxalC r₁ r₂ d < d - coaxalS r₁ r₂ d := by nlinarith
    simp only [coaxalX2]; linarith
  have hlt : d - coaxalX2 r₁ r₂ d < d - coaxalX1 r₁ r₂ d := by
    simp only [coaxalX1, coaxalX2]; linarith
  have hprod := coaxal_d_sub_X1_mul_d_sub_X2 hr₁ hr₂ hdisj
  exact ⟨hy2_pos, by nlinarith⟩

private lemma coaxalMobius_norm_Ioo {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : r₁ + r₂ < d) {z : ℂ} (hz1 : r₁ < ‖z‖) (hz2 : r₂ < ‖z - (d : ℂ)‖) :
    z ≠ (coaxalX1 r₁ r₂ d : ℂ) ∧ z ≠ (coaxalX2 r₁ r₂ d : ℂ) ∧
    Real.exp (-coaxalAlpha r₁ r₂ d) < ‖coaxalMobius r₁ r₂ d z‖ ∧
    ‖coaxalMobius r₁ r₂ d z‖ < Real.exp (coaxalBeta r₁ r₂ d) := by
  set x₁ := coaxalX1 r₁ r₂ d
  set x₂ := coaxalX2 r₁ r₂ d
  have hx1_pos : 0 < x₁ := coaxalX1_pos hr₁ hr₂ hdisj
  have hx2_pos : 0 < x₂ := coaxalX2_pos hr₁ hr₂ hdisj
  have hx1_lt : x₁ < r₁ := coaxalX1_lt_r1 hr₁ hr₂ hdisj
  have hy2 := coaxal_d_sub_X2_pos_and_lt_r2 hr₁ hr₂ hdisj
  have hc_pos : 0 < coaxalC r₁ r₂ d := coaxalC_pos hr₁ hr₂ hdisj
  have hx_diff : x₂ - x₁ = 2 * coaxalC r₁ r₂ d := by simp only [x₁, x₂, coaxalX1, coaxalX2]; ring
  have hz_ne1 : z ≠ (x₁ : ℂ) := by
    intro h0; rw [h0, Complex.norm_real, Real.norm_of_nonneg hx1_pos.le] at hz1; linarith
  have hz_ne2 : z ≠ (x₂ : ℂ) := by
    intro h0
    have hnorm : ‖(x₂ : ℂ) - (d : ℂ)‖ = d - x₂ := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
        abs_of_pos hy2.1]
    rw [h0, hnorm] at hz2
    linarith [hy2.2]
  have hden_pos : 0 < ‖z - (x₂ : ℂ)‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz_ne2))
  have hnorm_sub_real : ∀ x : ℝ, ‖z - (x : ℂ)‖ ^ 2 = ‖z‖ ^ 2 - 2 * x * z.re + x ^ 2 := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    ring
  have hprod1 : x₁ * x₂ = r₁ ^ 2 := coaxalX1_mul_X2 hr₁ hr₂ hdisj
  have hlower_sq : (Real.exp (-coaxalAlpha r₁ r₂ d)) ^ 2 < ‖coaxalMobius r₁ r₂ d z‖ ^ 2 := by
    rw [coaxalMobius, norm_div, div_pow, exp_neg_coaxalAlpha hr₁ hr₂ hdisj, div_pow, ← hprod1]
    have hsimp : x₁ ^ 2 / (x₁ * x₂) = x₁ / x₂ := by field_simp [hx1_pos.ne', hx2_pos.ne']
    change x₁ ^ 2 / (x₁ * x₂) < ‖z - (x₁ : ℂ)‖ ^ 2 / ‖z - (x₂ : ℂ)‖ ^ 2
    rw [hsimp, div_lt_div_iff₀ hx2_pos hden_pos]
    have hid : x₂ * ‖z - (x₁ : ℂ)‖ ^ 2 - x₁ * ‖z - (x₂ : ℂ)‖ ^ 2 =
        (x₂ - x₁) * (‖z‖ ^ 2 - r₁ ^ 2) := by
      rw [hnorm_sub_real x₁, hnorm_sub_real x₂, ← hprod1]; ring
    have hpos : 0 < (x₂ - x₁) * (‖z‖ ^ 2 - r₁ ^ 2) := by
      rw [hx_diff]
      have : 0 < ‖z‖ ^ 2 - r₁ ^ 2 := by nlinarith
      positivity
    linarith
  set u : ℂ := z - (d : ℂ)
  set y₁ : ℝ := d - x₁
  set y₂ : ℝ := d - x₂
  have hy2_pos : 0 < y₂ := hy2.1
  have hy1_pos : 0 < y₁ := by
    have : y₂ < y₁ := by simp only [y₁, y₂]; linarith
    linarith
  have hprod2 : y₁ * y₂ = r₂ ^ 2 := coaxal_d_sub_X1_mul_d_sub_X2 hr₁ hr₂ hdisj
  have hnorm_add_real : ∀ y : ℝ, ‖u + (y : ℂ)‖ ^ 2 = ‖u‖ ^ 2 + 2 * y * u.re + y ^ 2 := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    ring
  have hrew1 : z - (x₁ : ℂ) = u + (y₁ : ℂ) := by
    simp only [u, y₁, Complex.ofReal_sub]; ring
  have hrew2 : z - (x₂ : ℂ) = u + (y₂ : ℂ) := by
    simp only [u, y₂, Complex.ofReal_sub]; ring
  have hupper_sq : ‖coaxalMobius r₁ r₂ d z‖ ^ 2 < (Real.exp (coaxalBeta r₁ r₂ d)) ^ 2 := by
    rw [coaxalMobius, norm_div, div_pow, exp_coaxalBeta hr₁ hr₂ hdisj, div_pow, ← hprod2]
    have hsimp : y₁ ^ 2 / (y₁ * y₂) = y₁ / y₂ := by field_simp [hy1_pos.ne', hy2_pos.ne']
    change ‖z - (x₁ : ℂ)‖ ^ 2 / ‖z - (x₂ : ℂ)‖ ^ 2 < y₁ ^ 2 / (y₁ * y₂)
    rw [hsimp, div_lt_div_iff₀ hden_pos hy2_pos]
    have hid : y₁ * ‖z - (x₂ : ℂ)‖ ^ 2 - y₂ * ‖z - (x₁ : ℂ)‖ ^ 2 =
        (x₂ - x₁) * (‖u‖ ^ 2 - r₂ ^ 2) := by
      rw [hrew1, hrew2, hnorm_add_real y₁, hnorm_add_real y₂, ← hprod2]
      have hyd : y₁ - y₂ = x₂ - x₁ := by simp only [y₁, y₂]; ring
      rw [← hyd]; ring
    have hpos : 0 < (x₂ - x₁) * (‖u‖ ^ 2 - r₂ ^ 2) := by
      rw [hx_diff]
      have : 0 < ‖u‖ ^ 2 - r₂ ^ 2 := by nlinarith
      positivity
    linarith
  refine ⟨hz_ne1, hz_ne2, ?_, ?_⟩
  · nlinarith [Real.exp_pos (-coaxalAlpha r₁ r₂ d), norm_nonneg (coaxalMobius r₁ r₂ d z)]
  · nlinarith [Real.exp_pos (coaxalBeta r₁ r₂ d), norm_nonneg (coaxalMobius r₁ r₂ d z)]

/-- On `∂D₁ = sphere z₁ r₁`, `|twoDiskMobius z| = e^{-τ}`. -/
lemma twoDiskMobius_norm_on_disk1 {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < dist z₁ z₂)
    {z : ℂ} (hz : z ∈ Metric.sphere z₁ r₁) :
    ‖twoDiskMobius z₁ z₂ r₁ r₂ z‖ = Real.exp (-coaxalTau r₁ r₂ (dist z₁ z₂)) := by
  have hne : z₁ ≠ z₂ := by
    intro h; rw [h, dist_self] at hdisj; linarith
  have halign : ‖twoDiskAlign z₁ z₂ z‖ = r₁ := by
    rw [twoDiskAlign_norm hne, Metric.mem_sphere.mp hz]
  rw [twoDiskMobius, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    coaxalMobius_norm_on_circle1 hr₁ hr₂ hdisj halign, ← Real.exp_add, coaxalTau]
  congr 1
  ring

/-- On `∂D₂ = sphere z₂ r₂`, `|twoDiskMobius z| = e^τ`. -/
lemma twoDiskMobius_norm_on_disk2 {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < dist z₁ z₂)
    {z : ℂ} (hz : z ∈ Metric.sphere z₂ r₂) :
    ‖twoDiskMobius z₁ z₂ r₁ r₂ z‖ = Real.exp (coaxalTau r₁ r₂ (dist z₁ z₂)) := by
  have hne : z₁ ≠ z₂ := by
    intro h; rw [h, dist_self] at hdisj; linarith
  have halign : ‖twoDiskAlign z₁ z₂ z - (dist z₁ z₂ : ℂ)‖ = r₂ := by
    rw [twoDiskAlign_sub_dist_norm hne, Metric.mem_sphere.mp hz]
  rw [twoDiskMobius, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    coaxalMobius_norm_on_circle2 hr₁ hr₂ hdisj halign, ← Real.exp_add, coaxalTau]
  congr 1
  ring

/-- On the exterior `(D₁ ∪ D₂)ᶜ`, `twoDiskMobius` maps into the symmetric open annulus
`{e^{-τ} < |w| < e^τ}`. -/
lemma twoDiskMobius_norm_Ioo {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < dist z₁ z₂)
    {z : ℂ} (hz : z ∈ (Metric.closedBall z₁ r₁ ∪ Metric.closedBall z₂ r₂)ᶜ) :
    Real.exp (-coaxalTau r₁ r₂ (dist z₁ z₂)) < ‖twoDiskMobius z₁ z₂ r₁ r₂ z‖ ∧
    ‖twoDiskMobius z₁ z₂ r₁ r₂ z‖ < Real.exp (coaxalTau r₁ r₂ (dist z₁ z₂)) := by
  have hne : z₁ ≠ z₂ := by
    intro h; rw [h, dist_self] at hdisj; linarith
  have hz1 : r₁ < ‖twoDiskAlign z₁ z₂ z‖ := by
    rw [twoDiskAlign_norm hne]
    by_contra hle; push Not at hle
    exact hz (Or.inl (Metric.mem_closedBall.mpr hle))
  have hz2 : r₂ < ‖twoDiskAlign z₁ z₂ z - (dist z₁ z₂ : ℂ)‖ := by
    rw [twoDiskAlign_sub_dist_norm hne]
    by_contra hle; push Not at hle
    exact hz (Or.inr (Metric.mem_closedBall.mpr hle))
  obtain ⟨_, _, hlo, hhi⟩ := coaxalMobius_norm_Ioo hr₁ hr₂ hdisj hz1 hz2
  have hexp_pos : 0 < Real.exp ((coaxalAlpha r₁ r₂ (dist z₁ z₂) -
      coaxalBeta r₁ r₂ (dist z₁ z₂)) / 2) := Real.exp_pos _
  rw [twoDiskMobius, norm_mul, Complex.norm_real, Real.norm_of_nonneg hexp_pos.le]
  constructor
  · calc
      Real.exp (-coaxalTau r₁ r₂ (dist z₁ z₂))
          = Real.exp ((coaxalAlpha r₁ r₂ (dist z₁ z₂) - coaxalBeta r₁ r₂ (dist z₁ z₂)) / 2) *
              Real.exp (-coaxalAlpha r₁ r₂ (dist z₁ z₂)) := by
            rw [← Real.exp_add, coaxalTau]; congr 1; ring
      _ < _ := mul_lt_mul_of_pos_left hlo hexp_pos
  · calc
      _ < Real.exp ((coaxalAlpha r₁ r₂ (dist z₁ z₂) - coaxalBeta r₁ r₂ (dist z₁ z₂)) / 2) *
            Real.exp (coaxalBeta r₁ r₂ (dist z₁ z₂)) := mul_lt_mul_of_pos_left hhi hexp_pos
      _ = Real.exp (coaxalTau r₁ r₂ (dist z₁ z₂)) := by
            rw [← Real.exp_add, coaxalTau]; congr 1; ring

/-- `genus1HarmonicMeasure` vanishes identically on `∂D₁ = sphere z₁ r₁`. -/
theorem genus1HarmonicMeasure_eq_zero_on_disk1 {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < dist z₁ z₂)
    {z : ℂ} (hz : z ∈ Metric.sphere z₁ r₁) :
    genus1HarmonicMeasure z₁ z₂ r₁ r₂ z = 0 := by
  have hτ : 0 < coaxalTau r₁ r₂ (dist z₁ z₂) := coaxalTau_pos hr₁ hr₂ hdisj
  rw [genus1HarmonicMeasure, twoDiskMobius_norm_on_disk1 hr₁ hr₂ hdisj hz, Real.log_exp]
  field_simp [hτ.ne']
  ring

/-- `genus1HarmonicMeasure` equals `1` identically on `∂D₂ = sphere z₂ r₂`. -/
theorem genus1HarmonicMeasure_eq_one_on_disk2 {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < dist z₁ z₂)
    {z : ℂ} (hz : z ∈ Metric.sphere z₂ r₂) :
    genus1HarmonicMeasure z₁ z₂ r₁ r₂ z = 1 := by
  have hτ : 0 < coaxalTau r₁ r₂ (dist z₁ z₂) := coaxalTau_pos hr₁ hr₂ hdisj
  rw [genus1HarmonicMeasure, twoDiskMobius_norm_on_disk2 hr₁ hr₂ hdisj hz, Real.log_exp]
  field_simp [hτ.ne']
  ring

/-- On `(D₁ ∪ D₂)ᶜ`, `genus1HarmonicMeasure` takes values strictly inside `(0, 1)`. -/
theorem genus1HarmonicMeasure_mem_Ioo {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < dist z₁ z₂)
    {z : ℂ} (hz : z ∈ (Metric.closedBall z₁ r₁ ∪ Metric.closedBall z₂ r₂)ᶜ) :
    genus1HarmonicMeasure z₁ z₂ r₁ r₂ z ∈ Set.Ioo (0 : ℝ) 1 := by
  have hτ : 0 < coaxalTau r₁ r₂ (dist z₁ z₂) := coaxalTau_pos hr₁ hr₂ hdisj
  obtain ⟨hlo, hhi⟩ := twoDiskMobius_norm_Ioo hr₁ hr₂ hdisj hz
  have hnorm_pos : 0 < ‖twoDiskMobius z₁ z₂ r₁ r₂ z‖ := lt_trans (Real.exp_pos _) hlo
  have hlog_lo : -coaxalTau r₁ r₂ (dist z₁ z₂) < Real.log ‖twoDiskMobius z₁ z₂ r₁ r₂ z‖ := by
    rw [← Real.log_exp (-coaxalTau r₁ r₂ (dist z₁ z₂))]
    exact Real.log_lt_log (Real.exp_pos _) hlo
  have hlog_hi : Real.log ‖twoDiskMobius z₁ z₂ r₁ r₂ z‖ < coaxalTau r₁ r₂ (dist z₁ z₂) := by
    rw [← Real.log_exp (coaxalTau r₁ r₂ (dist z₁ z₂))]
    exact Real.log_lt_log hnorm_pos hhi
  rw [genus1HarmonicMeasure, Set.mem_Ioo]
  have h2τ : 0 < 2 * coaxalTau r₁ r₂ (dist z₁ z₂) := by positivity
  constructor
  · have h1 : -(1 / 2 : ℝ) < Real.log ‖twoDiskMobius z₁ z₂ r₁ r₂ z‖ /
        (2 * coaxalTau r₁ r₂ (dist z₁ z₂)) := by
      rw [lt_div_iff₀ h2τ]; linarith
    linarith
  · have h2 : Real.log ‖twoDiskMobius z₁ z₂ r₁ r₂ z‖ /
        (2 * coaxalTau r₁ r₂ (dist z₁ z₂)) < 1 / 2 := by
      rw [div_lt_iff₀ h2τ]; linarith
    linarith

private lemma twoDiskMobius_analyticAt_and_ne_zero {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < dist z₁ z₂)
    {z : ℂ} (hz : z ∈ (Metric.closedBall z₁ r₁ ∪ Metric.closedBall z₂ r₂)ᶜ) :
    AnalyticAt ℂ (twoDiskMobius z₁ z₂ r₁ r₂) z ∧ twoDiskMobius z₁ z₂ r₁ r₂ z ≠ 0 := by
  have hne : z₁ ≠ z₂ := by
    intro h; rw [h, dist_self] at hdisj; linarith
  have hz1 : r₁ < ‖twoDiskAlign z₁ z₂ z‖ := by
    rw [twoDiskAlign_norm hne]
    by_contra hle; push Not at hle
    exact hz (Or.inl (Metric.mem_closedBall.mpr hle))
  have hz2 : r₂ < ‖twoDiskAlign z₁ z₂ z - (dist z₁ z₂ : ℂ)‖ := by
    rw [twoDiskAlign_sub_dist_norm hne]
    by_contra hle; push Not at hle
    exact hz (Or.inr (Metric.mem_closedBall.mpr hle))
  obtain ⟨hne1, hne2, _, _⟩ := coaxalMobius_norm_Ioo hr₁ hr₂ hdisj hz1 hz2
  have halign_an : AnalyticAt ℂ (twoDiskAlign z₁ z₂) z :=
    (analyticAt_id.sub analyticAt_const).mul analyticAt_const
  have hden_ne : twoDiskAlign z₁ z₂ z - (coaxalX2 r₁ r₂ (dist z₁ z₂) : ℂ) ≠ 0 :=
    sub_ne_zero.mpr hne2
  have hnum_ne : twoDiskAlign z₁ z₂ z - (coaxalX1 r₁ r₂ (dist z₁ z₂) : ℂ) ≠ 0 :=
    sub_ne_zero.mpr hne1
  have hmob_an : AnalyticAt ℂ (twoDiskMobius z₁ z₂ r₁ r₂) z := by
    unfold twoDiskMobius coaxalMobius
    exact analyticAt_const.mul ((halign_an.sub analyticAt_const).div
      (halign_an.sub analyticAt_const) hden_ne)
  have hmob_ne : twoDiskMobius z₁ z₂ r₁ r₂ z ≠ 0 := by
    unfold twoDiskMobius coaxalMobius
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
      (div_ne_zero hnum_ne hden_ne)
  exact ⟨hmob_an, hmob_ne⟩

/-- `genus1HarmonicMeasure` is harmonic (in Mathlib's `HarmonicOnNhd` sense, i.e., `Δω = 0`)
and locally equals the real part of a holomorphic logarithm `((1 / (2τ)) log(M(z)) + 1/2)`
everywhere on `(D₁ ∪ D₂)ᶜ`. -/
theorem genus1HarmonicMeasure_isHarmonic {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < dist z₁ z₂) :
    InnerProductSpace.HarmonicOnNhd (genus1HarmonicMeasure z₁ z₂ r₁ r₂)
      (Metric.closedBall z₁ r₁ ∪ Metric.closedBall z₂ r₂)ᶜ ∧
    ∀ z₀ ∈ (Metric.closedBall z₁ r₁ ∪ Metric.closedBall z₂ r₂)ᶜ,
      ∃ U ∈ 𝓝 z₀, ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧
        ∀ z ∈ U, genus1HarmonicMeasure z₁ z₂ r₁ r₂ z = (F z).re := by
  set Ω : Set ℂ := (Metric.closedBall z₁ r₁ ∪ Metric.closedBall z₂ r₂)ᶜ
  set τ : ℝ := coaxalTau r₁ r₂ (dist z₁ z₂)
  set M : ℂ → ℂ := twoDiskMobius z₁ z₂ r₁ r₂
  have hΩ_open : IsOpen Ω := (Metric.isClosed_closedBall.union Metric.isClosed_closedBall).isOpen_compl
  constructor
  · intro z hz
    obtain ⟨hM_an, hM_ne⟩ := twoDiskMobius_analyticAt_and_ne_zero hr₁ hr₂ hdisj hz
    have hlog : InnerProductSpace.HarmonicAt (fun ζ : ℂ => Real.log ‖M ζ‖) z :=
      hM_an.harmonicAt_log_norm hM_ne
    have hsmul : InnerProductSpace.HarmonicAt (fun ζ : ℂ => (2 * τ)⁻¹ • Real.log ‖M ζ‖) z :=
      hlog.const_smul
    have hadd : InnerProductSpace.HarmonicAt
        (fun ζ : ℂ => (2 * τ)⁻¹ • Real.log ‖M ζ‖ + (1 / 2 : ℝ)) z :=
      hsmul.add (InnerProductSpace.harmonicAt_const (1 / 2 : ℝ))
    have hfun : (fun ζ : ℂ => (2 * τ)⁻¹ • Real.log ‖M ζ‖ + (1 / 2 : ℝ)) =
        genus1HarmonicMeasure z₁ z₂ r₁ r₂ := by
      funext ζ
      simp only [genus1HarmonicMeasure, M, τ, smul_eq_mul, div_eq_inv_mul]
    rwa [hfun] at hadd
  · intro z₀ hz₀
    obtain ⟨_, hM_ne₀⟩ := twoDiskMobius_analyticAt_and_ne_zero hr₁ hr₂ hdisj hz₀
    let G : ℂ → ℂ := fun z => (M z₀)⁻¹ * M z
    let F : ℂ → ℂ := fun z =>
      ((1 / (2 * τ) : ℝ) : ℂ) * (Complex.log (G z) + (Real.log ‖M z₀‖ : ℂ)) + (1 / 2 : ℂ)
    let U : Set ℂ := Ω ∩ G ⁻¹' Complex.slitPlane
    have hM_diff : DifferentiableOn ℂ M Ω := fun z hz =>
      (twoDiskMobius_analyticAt_and_ne_zero hr₁ hr₂ hdisj hz).1.differentiableAt.differentiableWithinAt
    have hG_diff : DifferentiableOn ℂ G Ω := hM_diff.const_mul (M z₀)⁻¹
    have hG_cont : ContinuousOn G Ω := hG_diff.continuousOn
    have hU_open : IsOpen U := hG_cont.isOpen_inter_preimage hΩ_open Complex.isOpen_slitPlane
    have hz₀_U : z₀ ∈ U := by
      refine ⟨hz₀, ?_⟩
      change (M z₀)⁻¹ * M z₀ ∈ Complex.slitPlane
      rw [inv_mul_cancel₀ hM_ne₀]
      exact Or.inl zero_lt_one
    refine ⟨U, hU_open.mem_nhds hz₀_U, F, ?_, ?_⟩
    · have hG_diffU : DifferentiableOn ℂ G U := hG_diff.mono Set.inter_subset_left
      have hlog_diffU : DifferentiableOn ℂ (fun z => Complex.log (G z)) U :=
        fun z hz => (hG_diffU z hz).clog hz.2
      exact ((hlog_diffU.add (differentiableOn_const _)).const_mul _).add
        (differentiableOn_const _)
    · intro z hz
      have hM_ne : M z ≠ 0 := (twoDiskMobius_analyticAt_and_ne_zero hr₁ hr₂ hdisj hz.1).2
      have hnorm0_pos : 0 < ‖M z₀‖ := norm_pos_iff.mpr hM_ne₀
      have hnorm_pos : 0 < ‖M z‖ := norm_pos_iff.mpr hM_ne
      have hre_log : (Complex.log (G z) + (Real.log ‖M z₀‖ : ℂ)).re = Real.log ‖M z‖ := by
        rw [Complex.add_re, Complex.log_re, Complex.ofReal_re]
        simp only [G, norm_mul, norm_inv]
        rw [Real.log_mul (inv_ne_zero hnorm0_pos.ne') hnorm_pos.ne', Real.log_inv]
        ring
      have hFre : (F z).re = (1 / (2 * τ)) * Real.log ‖M z‖ + 1 / 2 := by
        simp only [F, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          zero_mul, sub_zero, hre_log]
        norm_num
      rw [hFre, genus1HarmonicMeasure]
      ring

/-- Concrete Genus-1 capacitance matrix `P = [π / τ]` (`1 × 1`). -/
def genus1CapacitanceMatrix (r₁ r₂ d : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  !![Real.pi / coaxalTau r₁ r₂ d]

/-- Concrete Genus-1 Riemann period matrix `T = (π P)⁻¹ = [τ / π²]` (`1 × 1`). -/
def genus1PeriodMatrix (r₁ r₂ d : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  !![coaxalTau r₁ r₂ d / Real.pi ^ 2]

private lemma posDef_fin_one {c : ℝ} (hc : 0 < c) :
    (!![c] : Matrix (Fin 1) (Fin 1) ℝ).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i; fin_cases j; simp
  · intro x hx
    have hx0 : x 0 ≠ 0 := by
      intro h0
      apply hx
      ext i
      fin_cases i
      exact h0
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero]
    have hsq : 0 < x 0 * x 0 := mul_self_pos.mpr hx0
    nlinarith

/-- Positive definiteness of the Genus-1 capacitance matrix `P ≻ 0`. -/
theorem genus1CapacitanceMatrix_posDef {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : r₁ + r₂ < d) :
    (genus1CapacitanceMatrix r₁ r₂ d).PosDef :=
  posDef_fin_one (div_pos Real.pi_pos (coaxalTau_pos hr₁ hr₂ hdisj))

/-- Positive definiteness of the Genus-1 Riemann period matrix `T ≻ 0`. -/
theorem genus1PeriodMatrix_posDef {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : r₁ + r₂ < d) :
    (genus1PeriodMatrix r₁ r₂ d).PosDef :=
  posDef_fin_one (div_pos (coaxalTau_pos hr₁ hr₂ hdisj) (sq_pos_of_pos Real.pi_pos))

/-- Exact period–capacitance duality `(π P) * T = 1` in Genus 1. -/
theorem genus1PeriodMatrix_mul_capacitance {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : r₁ + r₂ < d) :
    ((Real.pi : ℝ) • genus1CapacitanceMatrix r₁ r₂ d) * genus1PeriodMatrix r₁ r₂ d = 1 := by
  have hτ : coaxalTau r₁ r₂ d ≠ 0 := (coaxalTau_pos hr₁ hr₂ hdisj).ne'
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  ext i j
  fin_cases i; fin_cases j
  simp only [genus1CapacitanceMatrix, genus1PeriodMatrix, Matrix.mul_apply, Matrix.smul_apply,
    Fin.sum_univ_one, Matrix.one_apply_eq, smul_eq_mul]
  change Real.pi * (Real.pi / coaxalTau r₁ r₂ d) * (coaxalTau r₁ r₂ d / Real.pi ^ 2) = 1
  field_simp [hτ, hpi]

/-- Direct unconditional Genus-1 theta log-Hessian nonnegativity via
`PoissonSummationMultiDim` + `LatticeGaussianRSD`. -/
theorem genus1_theta_log_hessian_nonneg {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : r₁ + r₂ < d) (e w : Fin 1 → ℝ) :
    0 ≤ deriv (deriv (fun s : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false)
          (genus1PeriodMatrix r₁ r₂ d) (fun k => ((e + s • w) k : ℂ))).re)) 0 -
      deriv (deriv (fun s : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false)
          (genus1PeriodMatrix r₁ r₂ d) (fun k => ((0 + s • w) k : ℂ))).re)) 0 :=
  theta_log_hessian_sub_zero_nonneg (genus1PeriodMatrix_posDef hr₁ hr₂ hdisj) e w

/-- **100% Unconditional Strong Submodularity for all `n ≤ 2` disjoint disks.** -/
theorem strong_submodularity_le_two_disks {n : ℕ} (hn : n ≤ 2) (D : DiskFamily n)
    (A B : Finset (Fin n)) :
    analyticCapacity (D.unionSet (A ∪ B)) + analyticCapacity (D.unionSet (A ∩ B)) ≤
      analyticCapacity (D.unionSet A) + analyticCapacity (D.unionSet B) := by
  by_cases hAB : A ⊆ B
  · rw [Finset.union_eq_right.mpr hAB, Finset.inter_eq_left.mpr hAB]
    linarith
  · by_cases hBA : B ⊆ A
    · rw [Finset.union_eq_left.mpr hBA, Finset.inter_eq_right.mpr hBA]
    · obtain ⟨i, hiA, hiB⟩ := Finset.not_subset.mp hAB
      obtain ⟨j, hjB, hjA⟩ := Finset.not_subset.mp hBA
      have hij : i ≠ j := fun h => hiB (h ▸ hjB)
      have hall : ∀ k : Fin n, k = i ∨ k = j := by
        intro k
        by_contra h
        push Not at h
        have hki : k.val ≠ i.val := fun hv => h.1 (Fin.ext hv)
        have hkj : k.val ≠ j.val := fun hv => h.2 (Fin.ext hv)
        have hijv : i.val ≠ j.val := fun hv => hij (Fin.ext hv)
        omega
      have hA_eq : A = {i} := by
        ext k
        simp only [Finset.mem_singleton]
        constructor
        · intro hk
          rcases hall k with rfl | rfl
          · rfl
          · exact absurd hk hjA
        · rintro rfl; exact hiA
      have hB_eq : B = {j} := by
        ext k
        simp only [Finset.mem_singleton]
        constructor
        · intro hk
          rcases hall k with rfl | rfl
          · exact absurd hk hiB
          · rfl
        · rintro rfl; exact hjB
      subst hA_eq; subst hB_eq
      have hinter : ({i} : Finset (Fin n)) ∩ {j} = ∅ := by
        ext k
        simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
        rintro rfl rfl
        exact hij rfl
      rw [hinter, D.unionSet_empty, analyticCapacity_empty, add_zero]
      have hunion : D.unionSet ({i} ∪ {j}) =
          Metric.closedBall (D.center i) (D.radius i) ∪
            Metric.closedBall (D.center j) (D.radius j) := by
        rw [D.unionSet_union]
        simp [DiskFamily.unionSet, DiskFamily.disk]
      have hDi : D.unionSet {i} = Metric.closedBall (D.center i) (D.radius i) := by
        simp [DiskFamily.unionSet, DiskFamily.disk]
      have hDj : D.unionSet {j} = Metric.closedBall (D.center j) (D.radius j) := by
        simp [DiskFamily.unionSet, DiskFamily.disk]
      rw [hunion, hDi, hDj]
      exact (two_disk_strict_subadditivity_unconditional
        (D.radius_pos i) (D.radius_pos j) (D.disjoint i j hij)).le

/-!
## Part 3: Strictly Minimal Static Fay Interface `StaticFayIdentity`
-/

/-- **Strictly minimal static Fay interface (`StaticFayIdentity`)**:
purely static, positive-genus (`2 ≤ A.card`) boundary decomposition of `Kw_hl` into
`‖Pw_hl‖² / Ψ + Ψ · ΔHess log Θ[0;0](· | iT)` for a positive-definite real period matrix
`T ≻ 0`. Contains NO genus-0 assumptions, NO `q_hl ≠ 0`, NO `HasDerivAt`, NO `Psi_hl > 0`,
and NO `IntervalIntegrable`. -/
structure StaticFayIdentity : Prop where
  fay_boundary_decomp :
    ∀ {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (_ : 2 ≤ A.card)
      (j : Fin n) (_ : j ∈ A) (w : ℂ) (hw : w ∉ D.unionSet A) (θ : ℝ),
      ∃ (g : ℕ) (T : Matrix (Fin g) (Fin g) ℝ) (_ : T.PosDef)
        (e_vec w_vec : Fin g → ℝ),
        Kw_hl D A w hw j θ =
          ‖Pw_hl D A w hw (radialPoint D j θ 0)‖ ^ 2 / Psi_hl D A w +
            Psi_hl D A w *
              (deriv (deriv (fun s : ℝ =>
                Real.log (riemannTheta (fun _ => false) (fun _ => false) T
                  (fun k => ((e_vec + s • w_vec) k : ℂ))).re)) 0 -
               deriv (deriv (fun s : ℝ =>
                Real.log (riemannTheta (fun _ => false) (fun _ => false) T
                  (fun k => ((0 + s • w_vec) k : ℂ))).re)) 0)

/-- Nonnegativity `Kw_hl ≥ 0` on ALL circle domains from `StaticFayIdentity`:
genus `0` (`A.card = 1`) is discharged unconditionally without invoking `hFay`, while
positive genus (`2 ≤ A.card`) is discharged via `theta_log_hessian_sub_zero_nonneg`. -/
theorem Kw_hl_nonneg_of_staticFay
    (hFay : StaticFayIdentity)
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) (hj : j ∈ A) {w : ℂ} (hw : w ∉ D.unionSet A)
    (hPsi : 0 < Psi_hl D A w) (θ : ℝ) :
    0 ≤ Kw_hl D A w hw j θ := by
  have h1 : 1 ≤ A.card := Finset.one_le_card.mpr ⟨j, hj⟩
  by_cases hcard : A.card = 1
  · exact Kw_hl_nonneg_of_card_eq_one D A hcard j hj hw θ
  · have h2 : 2 ≤ A.card := by omega
    obtain ⟨g, T, hT, e_vec, w_vec, hdecomp⟩ :=
      hFay.fay_boundary_decomp D A h2 j hj w hw θ
    rw [hdecomp]
    have hterm1 : 0 ≤ ‖Pw_hl D A w hw (radialPoint D j θ 0)‖ ^ 2 / Psi_hl D A w :=
      div_nonneg (sq_nonneg _) hPsi.le
    have hterm2 : 0 ≤ Psi_hl D A w *
        (deriv (deriv (fun s : ℝ =>
          Real.log (riemannTheta (fun _ => false) (fun _ => false) T
            (fun k => ((e_vec + s • w_vec) k : ℂ))).re)) 0 -
         deriv (deriv (fun s : ℝ =>
          Real.log (riemannTheta (fun _ => false) (fun _ => false) T
            (fun k => ((0 + s • w_vec) k : ℂ))).re)) 0) :=
      mul_nonneg hPsi.le (theta_log_hessian_sub_zero_nonneg hT e_vec w_vec)
    linarith

/-- Nonpositivity of the radial derivative of `PsiCircle` from `StaticFayIdentity` + `Psi_hl > 0`,
combining `SchifferHadamardCircle.hasDerivAt_PsiCircle_radius_unconditional` with
`Kw_hl_nonneg_of_staticFay`. -/
theorem hasDerivAt_PsiCircle_radius_nonpos_of_staticFay
    (hFay : StaticFayIdentity)
    (hPsi_pos : ∀ {m : ℕ} (D' : DiskFamily m) (A' : Finset (Fin m)) {z : ℂ},
      z ∉ D'.unionSet A' → 0 < Psi_hl D' A' z)
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    (R : ℝ) (hR : 0 < R)
    (hsep : ∀ j ∈ A, R + D.radius j < dist (D.center i) (D.center j))
    (w : ℂ) (hw : w ∉ D.unionSet A ∪ Metric.closedBall (D.center i) R) :
    ∀ t ∈ Set.Ioc (0 : ℝ) R,
      ∃ d : ℝ, d ≤ 0 ∧
        HasDerivAt (fun r : ℝ => PsiCircle (D.unionSet A ∪ Metric.closedBall (D.center i) r) w)
          d t := by
  intro t ht
  let Dt : DiskFamily (A.card + 1) :=
    diskFamily_insert_withRadius D A i hi R hR hsep t ht
  let hw_t : w ∉ Dt.unionSet Finset.univ :=
    diskFamily_insert_withRadius_notMem D A i hi R hR hsep hw t ht
  refine ⟨-(t / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Kw_hl Dt Finset.univ w hw_t 0 θ,
    ?_, hasDerivAt_PsiCircle_radius_unconditional D A i hi R hR hsep w hw t ht⟩
  have hint_nonneg :
      0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), Kw_hl Dt Finset.univ w hw_t 0 θ := by
    refine intervalIntegral.integral_nonneg (by positivity) fun θ _ => ?_
    exact Kw_hl_nonneg_of_staticFay hFay Dt Finset.univ 0 (Finset.mem_univ 0) hw_t
      (hPsi_pos Dt Finset.univ hw_t) θ
  have hfac : 0 ≤ t / (2 * Real.pi) := div_nonneg ht.1.le (by positivity)
  nlinarith

/-!
## Part 4: Schottky-Double & Klein Prime-Form Fay Determinant Reduction
-/

private lemma hasDerivAt_holo_comp_real {f : ℂ → ℂ} {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ}
    (hf : DifferentiableAt ℂ f (γ t)) (hγ : HasDerivAt γ γ' t) :
    HasDerivAt (fun s : ℝ => f (γ s)) (deriv f (γ t) * γ') t := by
  have hfR : HasFDerivAt f
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f (γ t))).restrictScalars ℝ) (γ t) :=
    hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hcomp := hfR.comp_hasDerivAt t hγ
  have hval : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f (γ t))).restrictScalars ℝ) γ' =
      deriv f (γ t) * γ' := by
    change γ' * deriv f (γ t) = deriv f (γ t) * γ'
    ring
  rw [hval] at hcomp
  exact hcomp

private lemma hasDerivAt_exp_angle (θ : ℝ) :
    HasDerivAt (fun φ : ℝ => Complex.exp ((φ : ℂ) * Complex.I))
      (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) θ := by
  have h1 : HasDerivAt (fun φ : ℝ => (φ : ℂ) * Complex.I) Complex.I θ := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
  have hexp := hasDerivAt_holo_comp_real (f := Complex.exp) (γ := fun φ : ℝ => (φ : ℂ) * Complex.I)
    (Complex.differentiableAt_exp (x := (θ : ℂ) * Complex.I)) h1
  rw [Complex.deriv_exp] at hexp
  exact hexp.congr_deriv (by ring)

private lemma hasDerivAt_radialPoint_angle {n : ℕ} (D : DiskFamily n) (j : Fin n) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ => radialPoint D j φ 0)
      ((D.radius j : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) θ := by
  have hfun : (fun φ : ℝ => radialPoint D j φ 0) =
      fun φ : ℝ => D.center j + (D.radius j : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) := by
    funext φ; simp [radialPoint]
  rw [hfun]
  exact ((hasDerivAt_exp_angle θ).const_mul (D.radius j : ℂ)).const_add (D.center j)

private lemma hasDerivAt_unitTangent_angle (θ : ℝ) :
    HasDerivAt (fun φ : ℝ => Complex.I * Complex.exp ((φ : ℂ) * Complex.I))
      (Complex.I * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) θ :=
  (hasDerivAt_exp_angle θ).const_mul Complex.I

private lemma boundary_adj_deriv_eq {n : ℕ} (D : DiskFamily n) (j : Fin n) (θ : ℝ)
    {f g : ℂ → ℂ} {c : ℂ}
    (hf : DifferentiableAt ℂ f (radialPoint D j θ 0))
    (hg : DifferentiableAt ℂ g (radialPoint D j θ 0))
    (hadj : ∀ φ : ℝ, starRingEnd ℂ (f (radialPoint D j φ 0)) =
      c * g (radialPoint D j φ 0) * (Complex.I * Complex.exp ((φ : ℂ) * Complex.I))) :
    let ζ := radialPoint D j θ 0
    let τ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
    starRingEnd ℂ (deriv f ζ * τ) =
      c * deriv g ζ * τ ^ 2 + (c * Complex.I) * (((D.radius j)⁻¹ : ℝ) : ℂ) * g ζ * τ := by
  dsimp only
  set ζ : ℂ := radialPoint D j θ 0
  set τ : ℂ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  have hγ := hasDerivAt_radialPoint_angle D j θ
  have hτ := hasDerivAt_unitTangent_angle θ
  have hf_comp : HasDerivAt (fun φ : ℝ => f (radialPoint D j φ 0))
      (deriv f ζ * ((D.radius j : ℂ) * τ)) θ :=
    hasDerivAt_holo_comp_real hf hγ
  have hg_comp : HasDerivAt (fun φ : ℝ => g (radialPoint D j φ 0))
      (deriv g ζ * ((D.radius j : ℂ) * τ)) θ :=
    hasDerivAt_holo_comp_real hg hγ
  have hLHS : HasDerivAt (fun φ : ℝ => starRingEnd ℂ (f (radialPoint D j φ 0)))
      (starRingEnd ℂ (deriv f ζ * ((D.radius j : ℂ) * τ))) θ :=
    Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt θ hf_comp
  have hRHS : HasDerivAt
      (fun φ : ℝ => c * g (radialPoint D j φ 0) * (Complex.I * Complex.exp ((φ : ℂ) * Complex.I)))
      (c * (deriv g ζ * ((D.radius j : ℂ) * τ)) * τ + c * g ζ * (Complex.I * τ)) θ :=
    (hg_comp.const_mul c).mul hτ
  have hfun : (fun φ : ℝ => starRingEnd ℂ (f (radialPoint D j φ 0))) =
      fun φ : ℝ => c * g (radialPoint D j φ 0) * (Complex.I * Complex.exp ((φ : ℂ) * Complex.I)) :=
    funext hadj
  rw [hfun] at hLHS
  have heq := hLHS.unique hRHS
  have hr : (D.radius j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.radius_pos j).ne'
  have hconj_r : starRingEnd ℂ (deriv f ζ * ((D.radius j : ℂ) * τ)) =
      (D.radius j : ℂ) * starRingEnd ℂ (deriv f ζ * τ) := by
    simp only [map_mul, Complex.conj_ofReal]
    ring
  rw [hconj_r] at heq
  have hdiv := congrArg (fun z : ℂ => z / (D.radius j : ℂ)) heq
  simp only [Complex.ofReal_inv]
  field_simp [hr] at hdiv ⊢
  linear_combination hdiv

/-- **Unconditional boundary curvature cancellation on all circle domains**:
for every `D : DiskFamily n`, `A : Finset (Fin n)`, `j ∈ A`, `w ∉ D.unionSet A`, and `θ : ℝ`,
`Kw_hl D A w hw j θ` equals minus the total tangential Wronskian
`-((q Fw' - q' Fw) + (H Gw' - H' Gw)) * τ²`. -/
theorem Kw_hl_eq_neg_wronskian_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    let ζ := radialPoint D j θ 0
    let τ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
    (Kw_hl D A w hw j θ : ℂ) =
      -((q_hl D A ζ * deriv (Fw_hl D A w hw) ζ - deriv (q_hl D A) ζ * Fw_hl D A w hw ζ) +
        (H_hl D A ζ * deriv (Gw_hl D A w hw) ζ - deriv (H_hl D A) ζ * Gw_hl D A w hw ζ)) * τ ^ 2 := by
  dsimp only
  set ζ : ℂ := radialPoint D j θ 0
  set τ : ℂ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  have hτ_norm : ‖τ‖ = 1 := by simp [τ, Complex.norm_exp_ofReal_mul_I]
  obtain ⟨lam, hlam1, hlam_sep, hlam_w⟩ := exists_scaling_factor_for_point D A hw
  have hopen_U : IsOpen (scaledDomain D A lam \ {w}) :=
    (isOpen_scaledDomain D A lam).sdiff isClosed_singleton
  have hζ_mem : ζ ∈ scaledDomain D A lam \ {w} := by
    refine ⟨radialPoint_mem_scaledDomain D A hlam1 hj θ, ?_⟩
    intro heq
    rw [Set.mem_singleton_iff] at heq
    have hmem_disk : ζ ∈ D.unionSet A := by
      refine Set.mem_biUnion hj ?_
      rw [DiskFamily.disk, mem_closedBall, dist_eq_norm]
      simp [ζ, radialPoint, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos j).le,
        Complex.norm_exp_ofReal_mul_I]
    exact hw (heq ▸ hmem_disk)
  have hq_diff : DifferentiableAt ℂ (q_hl D A) ζ :=
    ((q_hl_holomorphic_scaled D A hlam1 hlam_sep).mono Set.sdiff_subset).differentiableAt
      (hopen_U.mem_nhds hζ_mem)
  have hH_diff : DifferentiableAt ℂ (H_hl D A) ζ :=
    ((H_hl_holomorphic_scaled D A hlam1 hlam_sep).mono Set.sdiff_subset).differentiableAt
      (hopen_U.mem_nhds hζ_mem)
  have hFw_diff : DifferentiableAt ℂ (Fw_hl D A w hw) ζ :=
    (Fw_hl_holomorphic_scaled D A hw hlam1 hlam_sep hlam_w).differentiableAt
      (hopen_U.mem_nhds hζ_mem)
  have hGw_diff : DifferentiableAt ℂ (Gw_hl D A w hw) ζ :=
    (Gw_hl_holomorphic_scaled D A hw hlam1 hlam_sep hlam_w).differentiableAt
      (hopen_U.mem_nhds hζ_mem)
  have hq_adj_all : ∀ φ : ℝ,
      starRingEnd ℂ (q_hl D A (radialPoint D j φ 0)) =
        -Complex.I * H_hl D A (radialPoint D j φ 0) * (Complex.I * Complex.exp ((φ : ℂ) * Complex.I)) := by
    intro φ
    have hHφ := H_hl_q_hl_boundary_adj D A hj φ
    set τφ : ℂ := Complex.I * Complex.exp ((φ : ℂ) * Complex.I)
    have hτφ_norm : ‖τφ‖ = 1 := by simp [τφ, Complex.norm_exp_ofReal_mul_I]
    have hτφ_mul : τφ * starRingEnd ℂ τφ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hτφ_norm]; norm_num
    have h := congrArg (starRingEnd ℂ) hHφ
    simp only [map_mul, map_neg, Complex.conj_I, neg_neg,
      RingHomCompTriple.comp_apply, RingHom.id_apply] at h
    calc
      starRingEnd ℂ (q_hl D A (radialPoint D j φ 0))
          = (starRingEnd ℂ (q_hl D A (radialPoint D j φ 0)) * starRingEnd ℂ τφ) * τφ := by
            rw [mul_assoc, mul_comm (starRingEnd ℂ τφ) τφ, hτφ_mul, mul_one]
      _ = (-Complex.I * (Complex.I * starRingEnd ℂ (q_hl D A (radialPoint D j φ 0)) *
            starRingEnd ℂ τφ)) * τφ := by
            have : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
            linear_combination -starRingEnd ℂ (q_hl D A (radialPoint D j φ 0)) *
              starRingEnd ℂ τφ * τφ * this
      _ = -Complex.I * H_hl D A (radialPoint D j φ 0) * τφ := by rw [← h]
  have hFw_adj_all : ∀ φ : ℝ,
      starRingEnd ℂ (Fw_hl D A w hw (radialPoint D j φ 0)) =
        Complex.I * Gw_hl D A w hw (radialPoint D j φ 0) *
          (Complex.I * Complex.exp ((φ : ℂ) * Complex.I)) :=
    fun φ => (Fw_hl_Gw_hl_boundary_adj D A hw hj φ).1
  have hq' : starRingEnd ℂ (deriv (q_hl D A) ζ * τ) =
      -Complex.I * deriv (H_hl D A) ζ * τ ^ 2 + (((D.radius j)⁻¹ : ℝ) : ℂ) * H_hl D A ζ * τ := by
    have h := boundary_adj_deriv_eq D j θ hq_diff hH_diff hq_adj_all
    dsimp only at h
    have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
    rw [hI, one_mul] at h
    exact h
  have hFw' : starRingEnd ℂ (deriv (Fw_hl D A w hw) ζ * τ) =
      Complex.I * deriv (Gw_hl D A w hw) ζ * τ ^ 2 -
        (((D.radius j)⁻¹ : ℝ) : ℂ) * Gw_hl D A w hw ζ * τ := by
    have h := boundary_adj_deriv_eq D j θ hFw_diff hGw_diff hFw_adj_all
    dsimp only at h
    rw [Complex.I_mul_I] at h
    linear_combination h
  have hcancel := boundary_curvature_cancellation hτ_norm (hq_adj_all θ) (hFw_adj_all θ) hq' hFw'
  simpa [Kw_hl, ζ, τ] using hcancel.2

/-- Exact 3×3 Schur-complement ratio connector: when `L₁₂ = (ε τ)⁻¹ A_pf(ε)` (`ε ≠ 0`,
`A_pf(ε) ≠ 0`, `det U ≠ 0`), dividing the 3×3 Schur complement `M₃.det / (U qw Hw).det` by `L₁₂`
produces `1 - ε τ (Fw₁ q₂ + Gw₁ H₂) / ((U qw Hw).det * A_pf ε)`. -/
theorem schur_complement_ratio_eq_one_sub {qw Hw L1w S1w q2 H2 τ A_val : ℂ} {ε : ℝ}
    (hΨ : ((‖qw‖ ^ 2 - ‖Hw‖ ^ 2 : ℝ) : ℂ) ≠ 0)
    (hε : (ε : ℂ) ≠ 0) (hτ : τ ≠ 0) (hA : A_val ≠ 0) :
    let L12 : ℂ := ((ε : ℂ) * τ)⁻¹ * A_val
    let M₃ : Matrix (Fin 3) (Fin 3) ℂ :=
      !![L12, L1w, Complex.I * S1w;
         Complex.I * q2, Complex.I * qw, -starRingEnd ℂ Hw;
         -H2, -Hw, -Complex.I * starRingEnd ℂ qw]
    let Fw1 : ℂ := starRingEnd ℂ qw * L1w - Hw * S1w
    let Gw1 : ℂ := qw * S1w - starRingEnd ℂ Hw * L1w
    (M₃.det / (U qw Hw).det) / L12 =
      1 - (ε : ℂ) * τ * (Fw1 * q2 + Gw1 * H2) / ((U qw Hw).det * A_val) := by
  intro L12 M₃ Fw1 Gw1
  have hsc := schur_complement_3x3 (L12 := L12) (L1w := L1w) (S1w := S1w)
    (q2 := q2) (H2 := H2) (qw := qw) (Hw := Hw) hΨ
  have hdetU : (U qw Hw).det = ((‖qw‖ ^ 2 - ‖Hw‖ ^ 2 : ℝ) : ℂ) := det_U_eq_Psi qw Hw
  have hL12_ne : L12 ≠ 0 := mul_ne_zero (inv_ne_zero (mul_ne_zero hε hτ)) hA
  rw [hsc, ← hdetU]
  have hdetU_ne : (U qw Hw).det ≠ 0 := by rwa [hdetU]
  simp only [L12, Fw1, Gw1] at hL12_ne ⊢
  field_simp [hdetU_ne, hε, hτ, hA]

/-- Helper slice `s ↦ log (Re Θ[0;0](u + s w | iT))`. -/
private def thetaLogSlice {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ)
    (u w : Fin g → ℝ) (s : ℝ) : ℝ :=
  Real.log (riemannTheta (fun _ => false) (fun _ => false) T
    (fun k => ((u + s • w) k : ℂ))).re

private lemma thetaLogSlice_eq_const_add {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u w : Fin g → ℝ) (s : ℝ) :
    thetaLogSlice T u w s =
      Real.log (Real.sqrt T.det)⁻¹ + Real.log (latticeGaussian T⁻¹ (u + s • w)) := by
  rw [thetaLogSlice, riemannTheta_zero_re_eq hT (u + s • w)]
  exact Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr hT.det_pos)).ne'
    (latticeGaussian_pos hT.inv (u + s • w)).ne'

private lemma thetaLogSlice_smooth_at_zero {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u w : Fin g → ℝ) :
    (∀ t ∈ Set.Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (thetaLogSlice T u w) t) ∧
    HasDerivAt (deriv (thetaLogSlice T u w)) (deriv (deriv (thetaLogSlice T u w)) 0) 0 := by
  let F : ℝ → ℝ := fun t =>
    (∑' n : Fin g → ℤ,
      (-2 * Real.pi * dotProduct w (T⁻¹.mulVec (fun i => (n i : ℝ) + (u + t • w) i))) *
        Real.exp (-Real.pi * quadForm T⁻¹ (fun i => (n i : ℝ) + (u + t • w) i))) /
      latticeGaussian T⁻¹ (u + t • w)
  have hfun : thetaLogSlice T u w =
      fun s => Real.log (Real.sqrt T.det)⁻¹ + Real.log (latticeGaussian T⁻¹ (u + s • w)) :=
    funext (thetaLogSlice_eq_const_add hT u w)
  have hhas : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt (thetaLogSlice T u w) (F t) t := by
    intro t ht
    rw [hfun]
    exact (hasDerivAt_log_latticeGaussian_slice hT.inv u w ht).const_add _
  refine ⟨fun t ht => (hhas t ht).differentiableAt, ?_⟩
  have hderiv_ev : deriv (thetaLogSlice T u w) =ᶠ[𝓝 (0 : ℝ)] F := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo (by constructor <;> norm_num : (0 : ℝ) ∈ Set.Ioo (-1) 1)]
      with t ht
    exact (hhas t ht).deriv
  have hF_deriv := hasDerivAt_deriv_log_latticeGaussian_slice_at_zero hT.inv u w
  have hderiv_has : HasDerivAt (deriv (thetaLogSlice T u w))
      (-2 * Real.pi * quadForm T⁻¹ w +
        4 * Real.pi ^ 2 *
          latticeGaussianVar T⁻¹ u (fun n => dotProduct w (T⁻¹.mulVec (fun i => (n i : ℝ))))) 0 :=
    hF_deriv.congr_of_eventuallyEq hderiv_ev
  rwa [hderiv_has.deriv]

private lemma deriv_thetaLogSlice_zero_at_zero {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ}
    (hT : T.PosDef) (w : Fin g → ℝ) :
    deriv (thetaLogSlice T 0 w) 0 = 0 := by
  have hfun : thetaLogSlice T 0 w =
      fun s => Real.log (Real.sqrt T.det)⁻¹ + Real.log (latticeGaussian T⁻¹ (0 + s • w)) :=
    funext (thetaLogSlice_eq_const_add hT 0 w)
  rw [hfun, deriv_const_add']
  exact deriv_log_latticeGaussian_slice_zero_at_zero hT.inv w

private lemma complex_log_theta_ratio_eq_thetaLogSlice {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ}
    (hT : T.PosDef) (e_vec w_vec : Fin g → ℝ) (s : ℝ) :
    Complex.log
      ((riemannTheta (fun _ => false) (fun _ => false) T
          (fun k => ((e_vec + s • w_vec) k : ℂ)) /
        riemannTheta (fun _ => false) (fun _ => false) T
          (fun k => (e_vec k : ℂ))) *
       (riemannTheta (fun _ => false) (fun _ => false) T 0 /
        riemannTheta (fun _ => false) (fun _ => false) T
          (fun k => ((0 + s • w_vec) k : ℂ)))) =
      ((thetaLogSlice T e_vec w_vec s - thetaLogSlice T e_vec w_vec 0 -
        (thetaLogSlice T 0 w_vec s - thetaLogSlice T 0 w_vec 0) : ℝ) : ℂ) := by
  have hre : ∀ x : Fin g → ℝ,
      riemannTheta (fun _ => false) (fun _ => false) T (fun k => (x k : ℂ)) =
        ((riemannTheta (fun _ => false) (fun _ => false) T (fun k => (x k : ℂ))).re : ℂ) := by
    intro x
    exact Complex.ext rfl (by simp [riemannTheta_im_eq_zero_of_real _ _ hT x])
  have h0_arg : (0 : Fin g → ℂ) = fun k => (((0 : Fin g → ℝ) k : ℂ)) := by
    ext k; simp
  have h0_eq : riemannTheta (fun _ => false) (fun _ => false) T 0 =
      ((riemannTheta (fun _ => false) (fun _ => false) T (fun k => (((0 : Fin g → ℝ) k : ℂ)))).re : ℂ) := by
    rw [h0_arg]; exact hre 0
  set a : ℝ := (riemannTheta (fun _ => false) (fun _ => false) T
    (fun k => ((e_vec + s • w_vec) k : ℂ))).re
  set b : ℝ := (riemannTheta (fun _ => false) (fun _ => false) T
    (fun k => (e_vec k : ℂ))).re
  set c : ℝ := (riemannTheta (fun _ => false) (fun _ => false) T
    (fun k => (((0 : Fin g → ℝ) k : ℂ)))).re
  set d : ℝ := (riemannTheta (fun _ => false) (fun _ => false) T
    (fun k => ((0 + s • w_vec) k : ℂ))).re
  have ha : 0 < a := riemannTheta_zero_re_pos hT (e_vec + s • w_vec)
  have hb : 0 < b := riemannTheta_zero_re_pos hT e_vec
  have hc : 0 < c := riemannTheta_zero_re_pos hT 0
  have hd : 0 < d := riemannTheta_zero_re_pos hT (0 + s • w_vec)
  have hprod_pos : 0 < (a / b) * (c / d) := by positivity
  rw [hre (e_vec + s • w_vec), hre e_vec, h0_eq, hre (0 + s • w_vec)]
  change Complex.log (((a : ℂ) / (b : ℂ)) * ((c : ℂ) / (d : ℂ))) = _
  rw [← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    ← Complex.ofReal_log hprod_pos.le]
  congr 1
  rw [Real.log_mul (div_pos ha hb).ne' (div_pos hc hd).ne',
    Real.log_div ha.ne' hb.ne', Real.log_div hc.ne' hd.ne']
  have hb_eq : Real.log b = thetaLogSlice T e_vec w_vec 0 := by
    simp [b, thetaLogSlice]
  have hc_eq : Real.log c = thetaLogSlice T 0 w_vec 0 := by
    simp [c, thetaLogSlice]
  change Real.log a - Real.log b + (Real.log c - Real.log d) = _
  rw [hb_eq, hc_eq]
  simp only [a, d, thetaLogSlice]
  ring

/-- **Classical Schottky-Double & Klein Prime-Form Fay Determinant Data (Lemmas 2.1, 2.2, 5.1)**:
for each circle domain `(D, A)` of positive genus `g = A.card - 1 ≥ 1` (`2 ≤ A.card`), each
boundary point `ζ = radialPoint D j θ 0` (`j ∈ A`) with unit tangent `τ = i e^{iθ}`, and each
interior evaluation point `w ∉ D.unionSet A`, the `2 × 2` Fay determinant `det U(w) = Ψ(w)` is
nonzero and the `m = 3 / m = 2` Cauchy–Fay determinant ratio along `z₁ = ζ + (ε/2) τ`,
`z₂ = ζ - (ε/2) τ` has the Schottky-double theta representation with unique even characteristic
`δ = [0; 0]` and positive-definite purely imaginary period matrix `i T` (`T ≻ 0`). -/
structure SchottkyFayDeterminantData : Prop where
  fay_determinant_ratio :
    ∀ {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (_ : 2 ≤ A.card)
      (j : Fin n) (_ : j ∈ A) (w : ℂ) (hw : w ∉ D.unionSet A) (θ : ℝ),
      let ζ : ℂ := radialPoint D j θ 0
      let τ : ℂ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
      ∃ (T : Matrix (Fin (A.card - 1)) (Fin (A.card - 1)) ℝ) (_ : T.PosDef)
        (e_vec w_vec : Fin (A.card - 1) → ℝ)
        (A_pf Φ_odd : ℝ → ℂ),
        (U (q_hl D A w) (H_hl D A w)).det ≠ 0 ∧
        A_pf 0 = 1 ∧
        HasDerivAt A_pf 0 0 ∧
        (∀ᶠ ε in 𝓝 (0 : ℝ), Φ_odd (-ε) = -Φ_odd ε) ∧
        (fun ε : ℝ =>
          Complex.log (1 - (ε : ℂ) * τ *
            (Fw_hl D A w hw (ζ + ((ε / 2 : ℝ) : ℂ) * τ) *
              q_hl D A (ζ + ((-ε / 2 : ℝ) : ℂ) * τ) +
             Gw_hl D A w hw (ζ + ((ε / 2 : ℝ) : ℂ) * τ) *
              H_hl D A (ζ + ((-ε / 2 : ℝ) : ℂ) * τ)) /
            ((U (q_hl D A w) (H_hl D A w)).det * A_pf ε))) =ᶠ[𝓝 (0 : ℝ)]
        (fun ε : ℝ =>
          Φ_odd ε +
            Complex.log
              ((riemannTheta (fun _ => false) (fun _ => false) T
                  (fun k => ((e_vec + ε • w_vec) k : ℂ)) /
                riemannTheta (fun _ => false) (fun _ => false) T
                  (fun k => (e_vec k : ℂ))) *
               (riemannTheta (fun _ => false) (fun _ => false) T 0 /
                riemannTheta (fun _ => false) (fun _ => false) T
                  (fun k => ((0 + ε • w_vec) k : ℂ)))))

/-- **Reduction from Classical Schottky–Fay Determinant Data to `StaticFayIdentity`**:
combines `SchurAndWronskian.eps_sq_identity_extraction_of_wronskian`,
`Kw_hl_eq_neg_wronskian_hl` (from `boundary_curvature_cancellation` + `H_hl_q_hl_boundary_adj` +
`Fw_hl_Gw_hl_boundary_adj`), `Pw_hl_tau_im_eq_zero`, and the smoothness of `log Θ[0;0](· | iT)`
from `PoissonSummationMultiDim` + `LatticeGaussianRSD`. -/
theorem staticFayIdentity_of_schottkyDeterminant :
    SchottkyFayDeterminantData → StaticFayIdentity := by
  intro hData
  refine ⟨fun {n} D A hcard j hj w hw θ => ?_⟩
  obtain ⟨T, hT, e_vec, w_vec, A_pf, Φ_odd, hdetU_ne, hA0, hA', hodd, hratio⟩ :=
    hData.fay_determinant_ratio D A hcard j hj w hw θ
  set ζ : ℂ := radialPoint D j θ 0
  set τ : ℂ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  have hτ_norm : ‖τ‖ = 1 := by simp [τ, Complex.norm_exp_ofReal_mul_I]
  have hdetU_eq : (U (q_hl D A w) (H_hl D A w)).det = (Psi_hl D A w : ℂ) := by
    rw [det_U_eq_Psi, Psi_hl]
  have hΨ_ne : (Psi_hl D A w : ℂ) ≠ 0 := by rwa [← hdetU_eq]
  -- Holomorphicity of `q_hl, H_hl, Fw_hl, Gw_hl` at `ζ`
  obtain ⟨lam, hlam1, hlam_sep, hlam_w⟩ := exists_scaling_factor_for_point D A hw
  have hopen_U : IsOpen (scaledDomain D A lam \ {w}) :=
    (isOpen_scaledDomain D A lam).sdiff isClosed_singleton
  have hζ_mem : ζ ∈ scaledDomain D A lam \ {w} := by
    refine ⟨radialPoint_mem_scaledDomain D A hlam1 hj θ, ?_⟩
    intro heq
    rw [Set.mem_singleton_iff] at heq
    have hmem_disk : ζ ∈ D.unionSet A := by
      refine Set.mem_biUnion hj ?_
      rw [DiskFamily.disk, mem_closedBall, dist_eq_norm]
      simp [ζ, radialPoint, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos j).le,
        Complex.norm_exp_ofReal_mul_I]
    exact hw (heq ▸ hmem_disk)
  have hq_diff : DifferentiableAt ℂ (q_hl D A) ζ :=
    ((q_hl_holomorphic_scaled D A hlam1 hlam_sep).mono Set.sdiff_subset).differentiableAt
      (hopen_U.mem_nhds hζ_mem)
  have hH_diff : DifferentiableAt ℂ (H_hl D A) ζ :=
    ((H_hl_holomorphic_scaled D A hlam1 hlam_sep).mono Set.sdiff_subset).differentiableAt
      (hopen_U.mem_nhds hζ_mem)
  have hFw_diff : DifferentiableAt ℂ (Fw_hl D A w hw) ζ :=
    (Fw_hl_holomorphic_scaled D A hw hlam1 hlam_sep hlam_w).differentiableAt
      (hopen_U.mem_nhds hζ_mem)
  have hGw_diff : DifferentiableAt ℂ (Gw_hl D A w hw) ζ :=
    (Gw_hl_holomorphic_scaled D A hw hlam1 hlam_sep hlam_w).differentiableAt
      (hopen_U.mem_nhds hζ_mem)
  -- Tangential slices along `s ↦ ζ + s τ`, with `τ` factored into `Fw_t, Gw_t`
  let line : ℝ → ℂ := fun s => ζ + (s : ℂ) * τ
  have hline0 : line 0 = ζ := by simp [line]
  have hline_deriv : HasDerivAt line τ 0 := by
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * τ) (1 * τ) 0 :=
      (Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const τ
    simpa [line] using h1.const_add ζ
  let q_t : ℝ → ℂ := fun s => q_hl D A (line s)
  let H_t : ℝ → ℂ := fun s => H_hl D A (line s)
  let Fw_t : ℝ → ℂ := fun s => τ * Fw_hl D A w hw (line s)
  let Gw_t : ℝ → ℂ := fun s => τ * Gw_hl D A w hw (line s)
  have hq_t' : HasDerivAt q_t (deriv (q_hl D A) ζ * τ) 0 := by
    have h := hasDerivAt_holo_comp_real (f := q_hl D A) (t := 0) (by simpa [hline0] using hq_diff) hline_deriv
    simpa [q_t, hline0] using h
  have hH_t' : HasDerivAt H_t (deriv (H_hl D A) ζ * τ) 0 := by
    have h := hasDerivAt_holo_comp_real (f := H_hl D A) (t := 0) (by simpa [hline0] using hH_diff) hline_deriv
    simpa [H_t, hline0] using h
  have hFw_t' : HasDerivAt Fw_t (τ * (deriv (Fw_hl D A w hw) ζ * τ)) 0 := by
    have h := hasDerivAt_holo_comp_real (f := Fw_hl D A w hw) (t := 0) (by simpa [hline0] using hFw_diff) hline_deriv
    rw [hline0] at h
    exact h.const_mul τ
  have hGw_t' : HasDerivAt Gw_t (τ * (deriv (Gw_hl D A w hw) ζ * τ)) 0 := by
    have h := hasDerivAt_holo_comp_real (f := Gw_hl D A w hw) (t := 0) (by simpa [hline0] using hGw_diff) hline_deriv
    rw [hline0] at h
    exact h.const_mul τ
  -- Split the theta log-ratio into linear (odd) + zero-first-derivative `Φ_Θ`
  set f : ℝ → ℝ := thetaLogSlice T e_vec w_vec
  set g : ℝ → ℝ := thetaLogSlice T 0 w_vec
  obtain ⟨hf_diff, hf_d2⟩ := thetaLogSlice_smooth_at_zero hT e_vec w_vec
  obtain ⟨hg_diff, hg_d2⟩ := thetaLogSlice_smooth_at_zero hT 0 w_vec
  have hg'0 : deriv g 0 = 0 := deriv_thetaLogSlice_zero_at_zero hT w_vec
  let Φ_odd_tot : ℝ → ℂ := fun ε => Φ_odd ε + ((deriv f 0 * ε : ℝ) : ℂ)
  let Φ_Θ_real : ℝ → ℝ := fun ε => (f ε - f 0 - deriv f 0 * ε) - (g ε - g 0)
  let Φ_Θ : ℝ → ℂ := fun ε => (Φ_Θ_real ε : ℂ)
  have hodd_tot : ∀ᶠ ε in 𝓝 (0 : ℝ), Φ_odd_tot (-ε) = -Φ_odd_tot ε := by
    filter_upwards [hodd] with ε hε
    simp only [Φ_odd_tot, hε, mul_neg, Complex.ofReal_neg]
    ring
  have hΦ_real_has : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt Φ_Θ_real (deriv f t - deriv f 0 - deriv g t) t := by
    intro t ht
    have hft := (hf_diff t ht).hasDerivAt
    have hgt := (hg_diff t ht).hasDerivAt
    have hlin : HasDerivAt (fun ε : ℝ => deriv f 0 * ε) (deriv f 0) t := by
      simpa using (hasDerivAt_id t).const_mul (deriv f 0)
    have h1 := ((hft.sub_const (f 0)).sub hlin).sub (hgt.sub_const (g 0))
    exact h1
  have hΦ_has : ∀ t ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt Φ_Θ (((deriv f t - deriv f 0 - deriv g t : ℝ) : ℂ)) t := by
    intro t ht
    exact (hΦ_real_has t ht).ofReal_comp
  have hIoo0 : (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 := by constructor <;> norm_num
  have hΦ_diff : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ Φ_Θ ε := by
    filter_upwards [isOpen_Ioo.mem_nhds hIoo0] with ε hε
    exact (hΦ_has ε hε).differentiableAt
  have hΦ' : HasDerivAt Φ_Θ 0 0 := by
    have h0 := hΦ_has 0 hIoo0
    simpa [hg'0] using h0
  have hΦ'' : HasDerivAt (deriv Φ_Θ) (((deriv (deriv f) 0 - deriv (deriv g) 0 : ℝ) : ℂ)) 0 := by
    have hderiv_ev : deriv Φ_Θ =ᶠ[𝓝 (0 : ℝ)]
        fun t : ℝ => (((deriv f t - deriv f 0 - deriv g t : ℝ) : ℂ)) := by
      filter_upwards [isOpen_Ioo.mem_nhds hIoo0] with t ht
      exact (hΦ_has t ht).deriv
    have hreal_d2 : HasDerivAt (fun t : ℝ => deriv f t - deriv f 0 - deriv g t)
        (deriv (deriv f) 0 - deriv (deriv g) 0) 0 :=
      (hf_d2.sub_const (deriv f 0)).sub hg_d2
    exact hreal_d2.ofReal_comp.congr_of_eventuallyEq hderiv_ev
  -- Rewrite the Fay ratio equation into the exact form required by `eps_sq_identity_extraction_of_wronskian`
  have heq : (fun ε : ℝ => Complex.log (1 - (ε : ℂ) *
        (Fw_t (ε / 2) * q_t (-ε / 2) + Gw_t (ε / 2) * H_t (-ε / 2)) /
          ((Psi_hl D A w : ℂ) * A_pf ε))) =ᶠ[𝓝 (0 : ℝ)]
      (fun ε : ℝ => Φ_odd_tot ε + Φ_Θ ε) := by
    filter_upwards [hratio] with ε hε
    have hlhs : 1 - (ε : ℂ) * (Fw_t (ε / 2) * q_t (-ε / 2) + Gw_t (ε / 2) * H_t (-ε / 2)) /
          ((Psi_hl D A w : ℂ) * A_pf ε) =
        1 - (ε : ℂ) * τ *
          (Fw_hl D A w hw (ζ + ((ε / 2 : ℝ) : ℂ) * τ) *
            q_hl D A (ζ + ((-ε / 2 : ℝ) : ℂ) * τ) +
           Gw_hl D A w hw (ζ + ((ε / 2 : ℝ) : ℂ) * τ) *
            H_hl D A (ζ + ((-ε / 2 : ℝ) : ℂ) * τ)) /
          ((U (q_hl D A w) (H_hl D A w)).det * A_pf ε) := by
      rw [hdetU_eq]
      simp only [Fw_t, Gw_t, q_t, H_t, line]
      ring
    rw [hlhs, hε, complex_log_theta_ratio_eq_thetaLogSlice hT e_vec w_vec ε]
    simp only [Φ_odd_tot, Φ_Θ, Φ_Θ_real, f, g]
    push_cast
    ring
  -- Run `SchurAndWronskian.eps_sq_identity_extraction_of_wronskian`!
  have hextr := (eps_sq_identity_extraction_of_wronskian hΨ_ne hq_t' hH_t' hFw_t' hGw_t'
    hA0 hA' heq hodd_tot hΦ_diff hΦ' hΦ'').2
  -- Identify `P = Pw_hl ζ * τ` (purely real, so `P² = ‖Pw_hl ζ‖²`) and `-W = Kw_hl`
  have hP_eq : q_t 0 * Fw_t 0 + H_t 0 * Gw_t 0 = Pw_hl D A w hw ζ * τ := by
    simp only [q_t, H_t, Fw_t, Gw_t, hline0, Pw_hl]
    ring
  have hP_sq : (q_t 0 * Fw_t 0 + H_t 0 * Gw_t 0) ^ 2 =
      ((‖Pw_hl D A w hw ζ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hP_eq]
    have him : (Pw_hl D A w hw ζ * τ).im = 0 := Pw_hl_tau_im_eq_zero D A hw hj θ
    have hre_eq : Pw_hl D A w hw ζ * τ = ((Pw_hl D A w hw ζ * τ).re : ℂ) :=
      Complex.ext rfl (by simp [him])
    have hnorm_sq : ‖Pw_hl D A w hw ζ * τ‖ ^ 2 = (Pw_hl D A w hw ζ * τ).re ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, him]; ring
    have hnorm_τ : ‖Pw_hl D A w hw ζ * τ‖ = ‖Pw_hl D A w hw ζ‖ := by
      rw [norm_mul, hτ_norm, mul_one]
    rw [← hnorm_τ, hnorm_sq]
    conv_lhs => rw [hre_eq]
    push_cast
    rfl
  have hW_eq : -((q_t 0 * (τ * (deriv (Fw_hl D A w hw) ζ * τ)) -
      deriv (q_hl D A) ζ * τ * Fw_t 0) +
      (H_t 0 * (τ * (deriv (Gw_hl D A w hw) ζ * τ)) -
      deriv (H_hl D A) ζ * τ * Gw_t 0)) = (Kw_hl D A w hw j θ : ℂ) := by
    have hKw := Kw_hl_eq_neg_wronskian_hl D A hw hj θ
    dsimp only at hKw
    rw [hKw]
    simp only [q_t, H_t, Fw_t, Gw_t, hline0]
    ring
  rw [hW_eq, hP_sq] at hextr
  have hrealC : ((Kw_hl D A w hw j θ : ℝ) : ℂ) =
      ((‖Pw_hl D A w hw ζ‖ ^ 2 / Psi_hl D A w +
        Psi_hl D A w * (deriv (deriv f) 0 - deriv (deriv g) 0) : ℝ) : ℂ) := by
    push_cast at hextr ⊢
    linear_combination hextr
  exact ⟨A.card - 1, T, hT, e_vec, w_vec, Complex.ofReal_injective hrealC⟩

/-!
### Lemma 2.1: Uniqueness of the Zero Characteristic `δ = (0, 0)` on the Schottky Double
-/

/-- **Schottky-Double Lemma 2.1 (Nonvanishing form)**:
on a positive-definite purely imaginary period matrix `i T` (`T ≻ 0`), any half-integer
characteristic `(α, β)` for which `θ[α; β](· | iT)` is nonvanishing on both the real torus `ℝ^g`
and the purely imaginary slice `i T ℝ^g` must be `(0, 0)`. -/
theorem schottky_theta_characteristic_unique_of_ne_zero {g : ℕ} (α β : HalfChar g)
    {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (hreal : ∀ x : Fin g → ℝ, riemannTheta α β T (fun i => (x i : ℂ)) ≠ 0)
    (himag : ∀ y : Fin g → ℝ,
      riemannTheta α β T (fun i => Complex.I * (T.mulVec y i : ℂ)) ≠ 0) :
    α = (fun _ => false) ∧ β = (fun _ => false) := by
  refine delta_eq_zero_of_nonvanishing_paths α β hT ?_ ?_
  · intro j
    refine ⟨fun t => t • Pi.single j (1 : ℝ), continuous_id.smul continuous_const, ?_, ?_⟩
    · simp
    · intro t _; exact hreal _
  · intro j
    refine ⟨fun t => t • Pi.single j (1 : ℝ), continuous_id.smul continuous_const,
      by simp, by simp, fun t _ => himag _⟩

private lemma riemannTheta_zero_imag_re_pos {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ}
    (hT : T.PosDef) (y : Fin g → ℝ) :
    0 < (riemannTheta (fun _ => false) (fun _ => false) T
      (fun i => Complex.I * (T.mulVec y i : ℂ))).re := by
  set u : Fin g → ℂ := fun i => Complex.I * (T.mulVec y i : ℂ)
  have hsum : Summable (thetaTerm (fun _ => false) (fun _ => false) T u) :=
    summable_riemannTheta (fun _ => false) (fun _ => false) hT u
  have hre_term : ∀ m : Fin g → ℤ,
      (thetaTerm (fun _ => false) (fun _ => false) T u m).re =
        Real.exp (-Real.pi * quadFormR T (fun i => (m i : ℝ)) -
          2 * Real.pi * ∑ i : Fin g, (m i : ℝ) * T.mulVec y i) := by
    intro m
    simp only [thetaTerm, halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero]
    have harg : -(Real.pi : ℂ) * quadFormC T (fun i => (m i : ℂ)) +
        2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * u i =
        ((-Real.pi * quadFormR T (fun i => (m i : ℝ)) -
          2 * Real.pi * ∑ i : Fin g, (m i : ℝ) * T.mulVec y i : ℝ) : ℂ) := by
      have hcast : (fun i : Fin g => (m i : ℂ)) = fun i => (((m i : ℝ) : ℂ)) :=
        funext fun i => by simp
      rw [hcast, quadFormC_ofReal]
      have hdot : ∑ i : Fin g, (m i : ℂ) * u i =
          Complex.I * ((∑ i : Fin g, (m i : ℝ) * T.mulVec y i : ℝ) : ℂ) := by
        simp only [u, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        push_cast
        ring
      rw [hdot]
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      push_cast
      linear_combination (2 * (Real.pi : ℂ) * ∑ i : Fin g, (m i : ℂ) * (T.mulVec y i : ℂ)) * hI
    rw [harg, ← Complex.ofReal_exp, Complex.ofReal_re]
  have hre_sum : (riemannTheta (fun _ => false) (fun _ => false) T u).re =
      ∑' m : Fin g → ℤ, (thetaTerm (fun _ => false) (fun _ => false) T u m).re := by
    rw [riemannTheta]
    exact Complex.reCLM.map_tsum hsum
  have hsum_re : Summable (fun m : Fin g → ℤ =>
      (thetaTerm (fun _ => false) (fun _ => false) T u m).re) :=
    Complex.reCLM.summable hsum
  have hnonneg : ∀ m : Fin g → ℤ,
      0 ≤ (thetaTerm (fun _ => false) (fun _ => false) T u m).re := fun m => by
    rw [hre_term m]; exact (Real.exp_pos _).le
  have hterm0 : (thetaTerm (fun _ => false) (fun _ => false) T u 0).re = 1 := by
    rw [hre_term 0]
    simp [quadFormR]
  rw [hre_sum]
  have hle : (thetaTerm (fun _ => false) (fun _ => false) T u 0).re ≤
      ∑' m : Fin g → ℤ, (thetaTerm (fun _ => false) (fun _ => false) T u m).re :=
    hsum_re.le_tsum 0 (fun m _ => hnonneg m)
  linarith

/-- **Schottky-Double Lemma 2.1 (Exact `↔` Positivity Characterization)**:
on a positive-definite purely imaginary period matrix `i T` (`T ≻ 0`), the unique half-integer
characteristic `δ = (α, β)` for which `Re θ[δ](· | iT) > 0` on both the real torus `ℝ^g` and
the purely imaginary slice `i T ℝ^g` is `α = 0, β = 0`. -/
theorem schottky_theta_characteristic_unique {g : ℕ} (α β : HalfChar g)
    {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef) :
    ((∀ x : Fin g → ℝ, 0 < (riemannTheta α β T (fun i => (x i : ℂ))).re) ∧
     (∀ y : Fin g → ℝ,
       0 < (riemannTheta α β T (fun i => Complex.I * (T.mulVec y i : ℂ))).re)) ↔
      (α = (fun _ => false) ∧ β = (fun _ => false)) := by
  constructor
  · rintro ⟨hreal, himag⟩
    refine schottky_theta_characteristic_unique_of_ne_zero α β hT ?_ ?_
    · intro x h0
      have hpos := hreal x
      rw [h0, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
    · intro y h0
      have hpos := himag y
      rw [h0, Complex.zero_re] at hpos
      exact lt_irrefl 0 hpos
  · rintro ⟨rfl, rfl⟩
    exact ⟨riemannTheta_zero_re_pos hT, riemannTheta_zero_imag_re_pos hT⟩

end

end AnalyticCapacitySubadditivity
