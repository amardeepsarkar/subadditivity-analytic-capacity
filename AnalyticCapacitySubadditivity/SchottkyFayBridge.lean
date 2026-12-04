import AnalyticCapacitySubadditivity.SchottkyFayAbstract
import AnalyticCapacitySubadditivity.ThetaHessianRealAnalytic
import AnalyticCapacitySubadditivity.SchottkyHarmonicAndFay
import AnalyticCapacitySubadditivity.GarabedianNonvanishing

/-!
# Exact Pointwise Schottky–Fay Bridge (`SchottkyFayData → StaticFayIdentity`)

This module bridges the abstract Schottky-double Fay ratio identity
(`SchottkyFayAbstract.fay_m3_m2_ratio_at_boundary`) and the real-analytic Riemann theta
log-Hessian expansion (`ThetaHessianRealAnalytic.hasDerivAt_second_log_theta_ratio_comp_odd`)
into the exact pointwise boundary Schiffer–Hadamard / Fay identity (`Kw_hl`).

1. **Unconditional Regularization of `A_pf(ε) = ε τ L_hl(ζ + (ε/2) τ, ζ - (ε/2) τ)`:**
   Using two-sided Hilbert–Schmidt smoothing of the cross-block operator `K_op` on
   `scaledDomain D A lam`, the regular part of the Garabedian kernel `L_hl(z, w) - (z - w)⁻¹`
   extends continuously across `∂E_A × ∂E_A`. Combining this with `L_hl_skew` gives
   `A_pf 0 = 1`, local evenness `A_pf (-ε) = A_pf ε`, and `HasDerivAt A_pf 0 0`.
2. **Exact Pointwise Static Fay Identity (`staticFay_pointwise_of_schottkyFayData`):**
   Given `data : SchottkyFayData D A hcard` together with a real representative `e_vec` of
   `abel_inf z_n - abel_inf w - abel_inf (σ_n w)` modulo `ℤ^g` and a real tangent vector `w_vec`
   representing the boundary tangential derivative of a local holomorphic branch `A_loc` of
   `abel_inf` at `ζ = radialPoint D j θ 0`, extracts the exact pointwise `Kw_hl` identity via
   `SchurAndWronskian.eps_sq_identity_extraction_of_wronskian`.
-/

open Complex Metric Set Filter Topology
open scoped Real ENNReal InnerProductSpace BigOperators Classical

namespace AnalyticCapacitySubadditivity

/-!
## Section 1: Unconditional Evenness & Unit Normalization of `A_pf`
-/

section GarabedianDiagonal

private lemma two_toReal_pos_sfb : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by
  norm_num

private lemma lp2_memLp_iff_sfb {ι : Type*} {f : ι → ℂ} :
    Memℓp f 2 ↔ Summable (fun i : ι => ‖f i‖ ^ 2) := by
  rw [memℓp_gen_iff two_toReal_pos_sfb]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma lp2_norm_sq_eq_tsum_sfb {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum two_toReal_pos_sfb x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma summable_prod_of_fintype_nonneg_sfb {F β : Type*} [Fintype F]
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

private def diskIdxProdEquiv_sfb (n : ℕ) (A : Finset (Fin n)) :
    (({ j : Fin n // j ∈ A } × { i : Fin n // i ∈ A }) × (ℕ × ℕ)) ≃
      (DiskIdx n A × DiskIdx n A) where
  toFun p := ((p.1.1, p.2.2), (p.1.2, p.2.1))
  invFun q := ((q.1.1, q.2.1), (q.2.2, q.1.2))
  left_inv p := by rcases p with ⟨⟨j, i⟩, ⟨k, l⟩⟩; rfl
  right_inv q := by rcases q with ⟨⟨j, l⟩, ⟨i, k⟩⟩; rfl

private lemma lp2Conj_add_sfb {ι : Type*} (x y : lp (fun _ : ι => ℂ) 2) :
    lp2Conj (x + y) = lp2Conj x + lp2Conj y := by
  ext i
  simp [lp2Conj_apply]

private lemma lp2Conj_neg_sfb {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    lp2Conj (-x) = -lp2Conj x := by
  ext i
  simp [lp2Conj_apply]

private lemma lp2Conj_sub_sfb {ι : Type*} (x y : lp (fun _ : ι => ℂ) 2) :
    lp2Conj (x - y) = lp2Conj x - lp2Conj y := by
  ext i
  simp [lp2Conj_apply]

private lemma continuous_lp2Conj_sfb {ι : Type*} :
    Continuous (lp2Conj : lp (fun _ : ι => ℂ) 2 → lp (fun _ : ι => ℂ) 2) := by
  have hisom : Isometry (lp2Conj : lp (fun _ : ι => ℂ) 2 → lp (fun _ : ι => ℂ) 2) := by
    rw [isometry_iff_dist_eq]
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← lp2Conj_sub_sfb, lp2Conj_norm]
  exact hisom.continuous

/-- Column-scaled kernel `L_{(j, l), (i, k)} = λ^{k + 1/2} K_{(j, l), (i, k)}`. -/
private noncomputable def L_entry_sfb {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (lam : ℝ) :
    DiskIdx n A × DiskIdx n A → ℂ
  | ((j, l), (i, k)) => ((lam ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) * K_entry D A ((j, l), (i, k))

/-- Row-scaled kernel `M_{(j, l), (i, k)} = λ^{l + 1/2} K_{(j, l), (i, k)}`. -/
private noncomputable def M_entry_sfb {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (lam : ℝ) :
    DiskIdx n A × DiskIdx n A → ℂ
  | ((j, l), (i, k)) => ((lam ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) * K_entry D A ((j, l), (i, k))

/-- Two-sided scaled kernel `N_{(j, l), (i, k)} = λ^{l + 1/2} λ^{k + 1/2} K_{(j, l), (i, k)}`. -/
private noncomputable def N_entry_sfb {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (lam : ℝ) :
    DiskIdx n A × DiskIdx n A → ℂ
  | ((j, l), (i, k)) =>
      ((lam ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) * ((lam ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
        K_entry D A ((j, l), (i, k))

private lemma L_entry_sfb_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    Summable (fun p : DiskIdx n A × DiskIdx n A => ‖L_entry_sfb D A lam p‖ ^ 2) := by
  have hlam0 : 0 < lam := by linarith
  rw [← (diskIdxProdEquiv_sfb n A).summable_iff]
  refine (summable_prod_of_fintype_nonneg_sfb (fun _ => sq_nonneg _) fun ji => ?_).1
  rcases ji with ⟨j, i⟩
  by_cases hji : j.1 = i.1
  · have hzero : (fun kl : ℕ × ℕ =>
        ‖L_entry_sfb D A lam (diskIdxProdEquiv_sfb n A ((j, i), kl))‖ ^ 2) = fun _ => (0 : ℝ) := by
      funext kl
      simp [diskIdxProdEquiv_sfb, L_entry_sfb, K_entry, hji]
    rw [hzero]
    exact summable_zero
  · have heq : (fun kl : ℕ × ℕ =>
        ‖L_entry_sfb D A lam (diskIdxProdEquiv_sfb n A ((j, i), kl))‖ ^ 2) =
        fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center j.1) (D.center i.1)
          (lam * D.radius i.1) (D.radius j.1)‖ ^ 2 := by
      funext kl
      change ‖L_entry_sfb D A lam ((j, kl.2), (i, kl.1))‖ ^ 2 = _
      have hent : L_entry_sfb D A lam ((j, kl.2), (i, kl.1)) =
          hlEntry (kl.1 + 1) (kl.2 + 1) (D.center j.1) (D.center i.1)
            (lam * D.radius i.1) (D.radius j.1) := by
        simp only [L_entry_sfb, K_entry, hji, ↓reduceIte, hlEntry_succ_succ]
        rw [Real.mul_rpow hlam0.le (D.radius_pos i.1).le]
        simp only [Complex.ofReal_mul]
        ring
      rw [hent]
    rw [heq]
    have hsep : lam * D.radius i.1 + D.radius j.1 < dist (D.center j.1) (D.center i.1) := by
      have h1 := hlam_sep j.1 i.1 hji
      have h2 : D.radius j.1 < lam * D.radius j.1 := by nlinarith [D.radius_pos j.1]
      linarith
    exact (hlEntry_sq_summable_and_le (mul_pos hlam0 (D.radius_pos i.1)) (D.radius_pos j.1) hsep).1

private lemma M_entry_sfb_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    Summable (fun p : DiskIdx n A × DiskIdx n A => ‖M_entry_sfb D A lam p‖ ^ 2) := by
  have hlam0 : 0 < lam := by linarith
  rw [← (diskIdxProdEquiv_sfb n A).summable_iff]
  refine (summable_prod_of_fintype_nonneg_sfb (fun _ => sq_nonneg _) fun ji => ?_).1
  rcases ji with ⟨j, i⟩
  by_cases hji : j.1 = i.1
  · have hzero : (fun kl : ℕ × ℕ =>
        ‖M_entry_sfb D A lam (diskIdxProdEquiv_sfb n A ((j, i), kl))‖ ^ 2) = fun _ => (0 : ℝ) := by
      funext kl
      simp [diskIdxProdEquiv_sfb, M_entry_sfb, K_entry, hji]
    rw [hzero]
    exact summable_zero
  · have heq : (fun kl : ℕ × ℕ =>
        ‖M_entry_sfb D A lam (diskIdxProdEquiv_sfb n A ((j, i), kl))‖ ^ 2) =
        fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center j.1) (D.center i.1)
          (D.radius i.1) (lam * D.radius j.1)‖ ^ 2 := by
      funext kl
      change ‖M_entry_sfb D A lam ((j, kl.2), (i, kl.1))‖ ^ 2 = _
      have hent : M_entry_sfb D A lam ((j, kl.2), (i, kl.1)) =
          hlEntry (kl.1 + 1) (kl.2 + 1) (D.center j.1) (D.center i.1)
            (D.radius i.1) (lam * D.radius j.1) := by
        simp only [M_entry_sfb, K_entry, hji, ↓reduceIte, hlEntry_succ_succ]
        rw [Real.mul_rpow hlam0.le (D.radius_pos j.1).le]
        simp only [Complex.ofReal_mul]
        ring
      rw [hent]
    rw [heq]
    have hsep : D.radius i.1 + lam * D.radius j.1 < dist (D.center j.1) (D.center i.1) := by
      have h1 := hlam_sep j.1 i.1 hji
      have h2 : D.radius i.1 < lam * D.radius i.1 := by nlinarith [D.radius_pos i.1]
      linarith
    exact (hlEntry_sq_summable_and_le (D.radius_pos i.1) (mul_pos hlam0 (D.radius_pos j.1)) hsep).1

private lemma N_entry_sfb_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    Summable (fun p : DiskIdx n A × DiskIdx n A => ‖N_entry_sfb D A lam p‖ ^ 2) := by
  have hlam0 : 0 < lam := by linarith
  rw [← (diskIdxProdEquiv_sfb n A).summable_iff]
  refine (summable_prod_of_fintype_nonneg_sfb (fun _ => sq_nonneg _) fun ji => ?_).1
  rcases ji with ⟨j, i⟩
  by_cases hji : j.1 = i.1
  · have hzero : (fun kl : ℕ × ℕ =>
        ‖N_entry_sfb D A lam (diskIdxProdEquiv_sfb n A ((j, i), kl))‖ ^ 2) = fun _ => (0 : ℝ) := by
      funext kl
      simp [diskIdxProdEquiv_sfb, N_entry_sfb, K_entry, hji]
    rw [hzero]
    exact summable_zero
  · have heq : (fun kl : ℕ × ℕ =>
        ‖N_entry_sfb D A lam (diskIdxProdEquiv_sfb n A ((j, i), kl))‖ ^ 2) =
        fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center j.1) (D.center i.1)
          (lam * D.radius i.1) (lam * D.radius j.1)‖ ^ 2 := by
      funext kl
      change ‖N_entry_sfb D A lam ((j, kl.2), (i, kl.1))‖ ^ 2 = _
      have hent : N_entry_sfb D A lam ((j, kl.2), (i, kl.1)) =
          hlEntry (kl.1 + 1) (kl.2 + 1) (D.center j.1) (D.center i.1)
            (lam * D.radius i.1) (lam * D.radius j.1) := by
        simp only [N_entry_sfb, K_entry, hji, ↓reduceIte, hlEntry_succ_succ]
        rw [Real.mul_rpow hlam0.le (D.radius_pos i.1).le,
          Real.mul_rpow hlam0.le (D.radius_pos j.1).le]
        simp only [Complex.ofReal_mul]
        ring
      rw [hent]
    rw [heq]
    have hsep : lam * D.radius i.1 + lam * D.radius j.1 < dist (D.center j.1) (D.center i.1) := by
      have h1 := hlam_sep j.1 i.1 hji
      linarith
    exact (hlEntry_sq_summable_and_le
      (mul_pos hlam0 (D.radius_pos i.1)) (mul_pos hlam0 (D.radius_pos j.1)) hsep).1

/-- Down-scaled evaluation entry `ψ_{i, k}(z) = λ^{-(k + 1/2)} φ_{i, k}(z)`, square-summable
throughout the enlarged open domain `scaledDomain D A lam`. -/
private noncomputable def psi_entry_sfb {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (lam : ℝ) (z : ℂ) (p : DiskIdx n A) : ℂ :=
  ((lam ^ (-((p.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) * phi_entry D A z p

private lemma psi_entry_sfb_norm_sq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam0 : 0 < lam) (z : ℂ) (i : { j : Fin n // j ∈ A }) (k : ℕ) :
    ‖psi_entry_sfb D A lam z (i, k)‖ ^ 2 =
      (D.radius i.1 / (lam * dist z (D.center i.1) ^ 2)) *
        ((D.radius i.1 / (lam * dist z (D.center i.1))) ^ 2) ^ k := by
  have hlp : 0 ≤ lam ^ (-((k : ℝ) + 1 / 2)) := Real.rpow_nonneg hlam0.le _
  rw [psi_entry_sfb, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlp, mul_pow,
    phi_entry_norm_sq]
  have hl2 : (lam ^ (-((k : ℝ) + 1 / 2))) ^ 2 = lam⁻¹ * (lam⁻¹ ^ 2) ^ k := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam0.le]
    have hexp : (-((k : ℝ) + 1 / 2)) * (2 : ℕ) = -((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_neg hlam0.le, Real.rpow_natCast, ← inv_pow, pow_succ, mul_comm, pow_mul]
  rw [hl2]
  have hpow : ((D.radius i.1 / (lam * dist z (D.center i.1))) ^ 2) ^ k =
      (lam⁻¹ ^ 2) ^ k * ((D.radius i.1 / dist z (D.center i.1)) ^ 2) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 2
    field_simp [hlam0.ne']
  rw [hpow]
  field_simp [hlam0.ne']

private lemma psi_entry_sfb_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam0 : 0 < lam) {z : ℂ} (hz : z ∈ scaledDomain D A lam) :
    Memℓp (psi_entry_sfb D A lam z) 2 := by
  rw [lp2_memLp_iff_sfb]
  refine (summable_prod_of_fintype_nonneg_sfb (fun _ => sq_nonneg _) fun i => ?_).1
  simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
  have hgt : D.radius i.1 / lam < dist z (D.center i.1) := hz i.1 i.2
  have hd_pos : 0 < dist z (D.center i.1) := lt_trans (div_pos (D.radius_pos i.1) hlam0) hgt
  have hden_pos : 0 < lam * dist z (D.center i.1) := mul_pos hlam0 hd_pos
  have hq0 : 0 ≤ (D.radius i.1 / (lam * dist z (D.center i.1))) ^ 2 := sq_nonneg _
  have hq1 : (D.radius i.1 / (lam * dist z (D.center i.1))) ^ 2 < 1 := by
    have h1 : D.radius i.1 / (lam * dist z (D.center i.1)) < 1 := by
      rw [div_lt_one hden_pos]
      exact (div_lt_iff₀ hlam0).mp hgt |>.trans_eq (mul_comm _ _)
    have h0 : 0 ≤ D.radius i.1 / (lam * dist z (D.center i.1)) := div_nonneg (D.radius_pos i.1).le hden_pos.le
    nlinarith
  have heq : (fun k : ℕ => ‖psi_entry_sfb D A lam z (i, k)‖ ^ 2) =
      fun k : ℕ => (D.radius i.1 / (lam * dist z (D.center i.1) ^ 2)) *
        ((D.radius i.1 / (lam * dist z (D.center i.1))) ^ 2) ^ k :=
    funext fun k => psi_entry_sfb_norm_sq D A hlam0 z i k
  rw [heq]
  exact (summable_geometric_of_lt_one hq0 hq1).mul_left _

private noncomputable def psi_vec_sfb {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam0 : 0 < lam) (z : ℂ) : DiskHilbert n A :=
  if hz : z ∈ scaledDomain D A lam then ⟨psi_entry_sfb D A lam z, psi_entry_sfb_memLp D A hlam0 hz⟩
  else 0

private lemma psi_vec_sfb_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam0 : 0 < lam) {z : ℂ} (hz : z ∈ scaledDomain D A lam) (p : DiskIdx n A) :
    psi_vec_sfb D A hlam0 z p = psi_entry_sfb D A lam z p := by
  simp [psi_vec_sfb, hz]

private lemma continuousAt_psi_vec_sfb {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam0 : 0 < lam) {ζ : ℂ} (hζ : ζ ∈ scaledDomain D A lam) :
    ContinuousAt (psi_vec_sfb D A hlam0) ζ := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  let m : { i : Fin n // i ∈ A } → ℝ := fun i => (D.radius i.1 / lam + dist ζ (D.center i.1)) / 2
  have hζ_mem : ∀ i ∈ A, D.radius i / lam < dist ζ (D.center i) := by
    simpa only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] using hζ
  have hm_gt : ∀ i : { i : Fin n // i ∈ A }, D.radius i.1 / lam < m i := fun i => by
    have := hζ_mem i.1 i.2; dsimp only [m]; linarith
  have hm_lt : ∀ i : { i : Fin n // i ∈ A }, m i < dist ζ (D.center i.1) := fun i => by
    have := hζ_mem i.1 i.2; dsimp only [m]; linarith
  have hm_pos : ∀ i : { i : Fin n // i ∈ A }, 0 < m i := fun i =>
    lt_trans (div_pos (D.radius_pos i.1) hlam0) (hm_gt i)
  let U : Set ℂ := scaledDomain D A lam ∩
    ⋂ i : { i : Fin n // i ∈ A }, { z : ℂ | m i < dist z (D.center i.1) }
  have hU_open : IsOpen U :=
    (isOpen_scaledDomain D A lam).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have hζ_U : ζ ∈ U := by
    refine ⟨hζ, Set.mem_iInter.mpr fun i => hm_lt i⟩
  let bound : DiskIdx n A → ℝ := fun p =>
    4 * ((D.radius p.1.1 / (lam * (m p.1) ^ 2)) *
      ((D.radius p.1.1 / (lam * m p.1)) ^ 2) ^ p.2)
  have hbound_sum : Summable bound := by
    refine (summable_prod_of_fintype_nonneg_sfb (fun p => by
      dsimp only [bound]
      have := hm_pos p.1; have := D.radius_pos p.1.1; positivity) fun i => ?_).1
    have hden_pos : 0 < lam * m i := mul_pos hlam0 (hm_pos i)
    have hq0 : 0 ≤ (D.radius i.1 / (lam * m i)) ^ 2 := sq_nonneg _
    have hq1 : (D.radius i.1 / (lam * m i)) ^ 2 < 1 := by
      have h1 : D.radius i.1 / (lam * m i) < 1 := by
        rw [div_lt_one hden_pos]
        exact (div_lt_iff₀ hlam0).mp (hm_gt i) |>.trans_eq (mul_comm _ _)
      have h0 : 0 ≤ D.radius i.1 / (lam * m i) := div_nonneg (D.radius_pos i.1).le hden_pos.le
      nlinarith
    dsimp only [bound]
    exact ((summable_geometric_of_lt_one hq0 hq1).mul_left _).mul_left 4
  have hterm_tend : ∀ p : DiskIdx n A,
      Tendsto (fun z : ℂ => ‖psi_entry_sfb D A lam z p - psi_entry_sfb D A lam ζ p‖ ^ 2)
        (𝓝 ζ) (𝓝 0) := by
    intro ⟨i, k⟩
    have hne : ζ - D.center i.1 ≠ 0 := by
      have hd : 0 < dist ζ (D.center i.1) := lt_trans (hm_pos i) (hm_lt i)
      rw [dist_eq_norm] at hd
      exact norm_pos_iff.mp hd
    have hphi_cont : ContinuousAt (fun z : ℂ => phi_entry D A z (i, k)) ζ := by
      unfold phi_entry
      exact continuousAt_const.div ((continuousAt_id.sub continuousAt_const).pow (k + 1))
        (pow_ne_zero (k + 1) hne)
    have hpsi_cont : ContinuousAt (fun z : ℂ => psi_entry_sfb D A lam z (i, k)) ζ :=
      continuousAt_const.mul hphi_cont
    have hsq_cont : ContinuousAt
        (fun z : ℂ => ‖psi_entry_sfb D A lam z (i, k) - psi_entry_sfb D A lam ζ (i, k)‖ ^ 2) ζ :=
      ((hpsi_cont.sub continuousAt_const).norm).pow 2
    simpa using hsq_cont.tendsto
  have hdom : ∀ᶠ z in 𝓝 ζ, ∀ p : DiskIdx n A,
      ‖‖psi_entry_sfb D A lam z p - psi_entry_sfb D A lam ζ p‖ ^ 2‖ ≤ bound p := by
    filter_upwards [hU_open.mem_nhds hζ_U] with z hz ⟨i, k⟩
    have hz_m : m i < dist z (D.center i.1) := Set.mem_iInter.mp hz.2 i
    have hζ_m : m i < dist ζ (D.center i.1) := hm_lt i
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hle_pt : ∀ w : ℂ, m i < dist w (D.center i.1) →
        ‖psi_entry_sfb D A lam w (i, k)‖ ^ 2 ≤
          (D.radius i.1 / (lam * (m i) ^ 2)) * ((D.radius i.1 / (lam * m i)) ^ 2) ^ k := by
      intro w hw
      rw [psi_entry_sfb_norm_sq D A hlam0 w i k]
      have hm0 : 0 < m i := hm_pos i
      have hr0 : 0 < D.radius i.1 := D.radius_pos i.1
      have hd0 : 0 < dist w (D.center i.1) := lt_trans hm0 hw
      have h1 : D.radius i.1 / (lam * dist w (D.center i.1) ^ 2) ≤
          D.radius i.1 / (lam * (m i) ^ 2) := by
        apply div_le_div_of_nonneg_left (D.radius_pos i.1).le (by positivity)
        have : (m i) ^ 2 ≤ dist w (D.center i.1) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left this hlam0.le
      have h2 : ((D.radius i.1 / (lam * dist w (D.center i.1))) ^ 2) ^ k ≤
          ((D.radius i.1 / (lam * m i)) ^ 2) ^ k := by
        apply pow_le_pow_left₀ (sq_nonneg _)
        have hdiv : D.radius i.1 / (lam * dist w (D.center i.1)) ≤
            D.radius i.1 / (lam * m i) :=
          div_le_div_of_nonneg_left (D.radius_pos i.1).le (by positivity)
            (mul_le_mul_of_nonneg_left hw.le hlam0.le)
        have hnn : 0 ≤ D.radius i.1 / (lam * dist w (D.center i.1)) := by positivity
        nlinarith
      exact mul_le_mul h1 h2 (pow_nonneg (sq_nonneg _) k) (by positivity)
    have htri : ‖psi_entry_sfb D A lam z (i, k) - psi_entry_sfb D A lam ζ (i, k)‖ ^ 2 ≤
        2 * (‖psi_entry_sfb D A lam z (i, k)‖ ^ 2 + ‖psi_entry_sfb D A lam ζ (i, k)‖ ^ 2) := by
      have h1 : ‖psi_entry_sfb D A lam z (i, k) - psi_entry_sfb D A lam ζ (i, k)‖ ≤
          ‖psi_entry_sfb D A lam z (i, k)‖ + ‖psi_entry_sfb D A lam ζ (i, k)‖ :=
        norm_sub_le _ _
      nlinarith [norm_nonneg (psi_entry_sfb D A lam z (i, k) - psi_entry_sfb D A lam ζ (i, k)),
        sq_nonneg (‖psi_entry_sfb D A lam z (i, k)‖ - ‖psi_entry_sfb D A lam ζ (i, k)‖)]
    have hbz := hle_pt z hz_m
    have hbζ := hle_pt ζ hζ_m
    dsimp only [bound]
    linarith
  have htsum_tend : Tendsto
      (fun z : ℂ => ∑' p : DiskIdx n A, ‖psi_entry_sfb D A lam z p - psi_entry_sfb D A lam ζ p‖ ^ 2)
      (𝓝 ζ) (𝓝 0) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hbound_sum hterm_tend hdom
  have hsq_tend : Tendsto (fun z : ℂ => ‖psi_vec_sfb D A hlam0 z - psi_vec_sfb D A hlam0 ζ‖ ^ 2)
      (𝓝 ζ) (𝓝 0) := by
    refine htsum_tend.congr' ?_
    filter_upwards [(isOpen_scaledDomain D A lam).mem_nhds hζ] with z hz
    rw [lp2_norm_sq_eq_tsum_sfb]
    refine tsum_congr fun p => ?_
    simp only [lp.coeFn_sub, Pi.sub_apply, psi_vec_sfb_apply D A hlam0 hz,
      psi_vec_sfb_apply D A hlam0 hζ]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_tend
  simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt

/-- Regularized continuous extension of the Garabedian regular part
`R_hl(z, w) = ∑' p, φ_p(z) conj((K u_w)_p)` to `scaledDomain D A lam × scaledDomain D A lam`. -/
private noncomputable def R_ext_sfb {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (z w : ℂ) : ℂ :=
  have hlam0 : 0 < lam := by linarith
  let Lop := hsOp (L_entry_sfb D A lam) (L_entry_sfb_hs D A hlam1 hlam_sep)
  let Mop := hsOp (M_entry_sfb D A lam) (M_entry_sfb_hs D A hlam1 hlam_sep)
  let Nop := hsOp (N_entry_sfb D A lam) (N_entry_sfb_hs D A hlam1 hlam_sep)
  let y_ext : DiskHilbert n A :=
    (B_equiv D A).symm (lp2Conj (Lop (lp2Conj (psi_vec_sfb D A hlam0 w))))
  let scaled_y : DiskHilbert n A :=
    lp2Conj (Nop (lp2Conj (psi_vec_sfb D A hlam0 w))) +
      lp2Conj (Mop (lp2Conj (K_op D A y_ext)))
  ⟪lp2Conj (psi_vec_sfb D A hlam0 z), scaled_y⟫_ℂ

private lemma continuousAt_R_ext_sfb {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {ζ : ℂ} (hζ : ζ ∈ scaledDomain D A lam) :
    ContinuousAt (fun p : ℂ × ℂ => R_ext_sfb D A hlam1 hlam_sep p.1 p.2) (ζ, ζ) := by
  have hlam0 : 0 < lam := by linarith
  let Lop := hsOp (L_entry_sfb D A lam) (L_entry_sfb_hs D A hlam1 hlam_sep)
  let Mop := hsOp (M_entry_sfb D A lam) (M_entry_sfb_hs D A hlam1 hlam_sep)
  let Nop := hsOp (N_entry_sfb D A lam) (N_entry_sfb_hs D A hlam1 hlam_sep)
  have hψ : ContinuousAt (psi_vec_sfb D A hlam0) ζ := continuousAt_psi_vec_sfb D A hlam0 hζ
  have hψ1 : ContinuousAt (fun p : ℂ × ℂ => psi_vec_sfb D A hlam0 p.1) (ζ, ζ) :=
    ContinuousAt.comp (g := psi_vec_sfb D A hlam0) (f := Prod.fst) hψ continuousAt_fst
  have hleft : ContinuousAt (fun p : ℂ × ℂ => lp2Conj (psi_vec_sfb D A hlam0 p.1)) (ζ, ζ) :=
    continuous_lp2Conj_sfb.continuousAt.comp hψ1
  have hψ2_raw : ContinuousAt (fun p : ℂ × ℂ => psi_vec_sfb D A hlam0 p.2) (ζ, ζ) :=
    ContinuousAt.comp (g := psi_vec_sfb D A hlam0) (f := Prod.snd) hψ continuousAt_snd
  have hψ2 : ContinuousAt (fun p : ℂ × ℂ => lp2Conj (psi_vec_sfb D A hlam0 p.2)) (ζ, ζ) :=
    continuous_lp2Conj_sfb.continuousAt.comp hψ2_raw
  have hy : ContinuousAt
      (fun p : ℂ × ℂ => (B_equiv D A).symm (lp2Conj (Lop (lp2Conj (psi_vec_sfb D A hlam0 p.2)))))
      (ζ, ζ) :=
    (B_equiv D A).symm.continuous.continuousAt.comp
      (continuous_lp2Conj_sfb.continuousAt.comp (Lop.continuous.continuousAt.comp hψ2))
  have hright1 : ContinuousAt
      (fun p : ℂ × ℂ => lp2Conj (Nop (lp2Conj (psi_vec_sfb D A hlam0 p.2)))) (ζ, ζ) :=
    continuous_lp2Conj_sfb.continuousAt.comp (Nop.continuous.continuousAt.comp hψ2)
  have hright2 : ContinuousAt
      (fun p : ℂ × ℂ => lp2Conj (Mop (lp2Conj (K_op D A
        ((B_equiv D A).symm (lp2Conj (Lop (lp2Conj (psi_vec_sfb D A hlam0 p.2))))))))) (ζ, ζ) :=
    continuous_lp2Conj_sfb.continuousAt.comp
      (Mop.continuous.continuousAt.comp
        (continuous_lp2Conj_sfb.continuousAt.comp ((K_op D A).continuous.continuousAt.comp hy)))
  exact hleft.inner (hright1.add hright2)

private lemma L_hl_eq_inv_sub_R_ext_sfb {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {z w : ℂ} (hz : z ∈ scaledDomain D A lam) (hw : w ∉ D.unionSet A) :
    L_hl D A z w hw = (z - w)⁻¹ - R_ext_sfb D A hlam1 hlam_sep z w := by
  have hlam0 : 0 < lam := by linarith
  have hw_sc : w ∈ scaledDomain D A lam := compl_unionSet_subset_scaledDomain D A hlam1 hw
  let Lop := hsOp (L_entry_sfb D A lam) (L_entry_sfb_hs D A hlam1 hlam_sep)
  let Mop := hsOp (M_entry_sfb D A lam) (M_entry_sfb_hs D A hlam1 hlam_sep)
  let Nop := hsOp (N_entry_sfb D A lam) (N_entry_sfb_hs D A hlam1 hlam_sep)
  -- Step 1: `K_op (conj (phi_vec w)) = Lop (conj (psi_vec w))`
  have hKphi : K_op D A (lp2Conj (phi_vec D A w hw)) =
      Lop (lp2Conj (psi_vec_sfb D A hlam0 w)) := by
    ext p
    rw [K_op_apply, hsOp_apply]
    refine tsum_congr fun q => ?_
    simp only [L_entry_sfb, lp2Conj_apply, phi_vec_apply, psi_vec_sfb_apply D A hlam0 hw_sc,
      psi_entry_sfb, map_mul, Complex.conj_ofReal]
    have hrpow : lam ^ ((q.2 : ℝ) + 1 / 2) * lam ^ (-((q.2 : ℝ) + 1 / 2)) = 1 := by
      rw [Real.rpow_neg hlam0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hlam0 _).ne']
    have hrpowC : ((lam ^ ((q.2 : ℝ) + 1 / 2) : ℝ) : ℂ) *
        ((lam ^ (-((q.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) = 1 := by
      exact_mod_cast hrpow
    calc
      K_entry D A (p, q) * starRingEnd ℂ (phi_entry D A w q)
          = 1 * (K_entry D A (p, q) * starRingEnd ℂ (phi_entry D A w q)) := by ring
      _ = (((lam ^ ((q.2 : ℝ) + 1 / 2) : ℝ) : ℂ) *
            ((lam ^ (-((q.2 : ℝ) + 1 / 2)) : ℝ) : ℂ)) *
            (K_entry D A (p, q) * starRingEnd ℂ (phi_entry D A w q)) := by rw [hrpowC]
      _ = ((lam ^ ((q.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * K_entry D A (p, q) *
            (((lam ^ (-((q.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) * starRingEnd ℂ (phi_entry D A w q)) := by
            ring
  -- Step 2: `B_op (conj (K u_w)) = conj (K (conj (phi_vec w)))`
  let x : DiskHilbert n A := u_w_vec D A w hw
  let y : DiskHilbert n A := lp2Conj (K_op D A x)
  have hBy : B_op D A y = lp2Conj (K_op D A (lp2Conj (phi_vec D A w hw))) := by
    have hadj_K : (K_op D A).adjoint (K_op D A y) =
        lp2Conj (K_op D A ((K_op D A).adjoint (K_op D A x))) := by
      rw [K_op_adjoint_eq_neg_conj D A (K_op D A y)]
      have hinner : lp2Conj (K_op D A y) = -(K_op D A).adjoint (K_op D A x) := by
        have h := K_op_adjoint_eq_neg_conj D A (K_op D A x)
        change (K_op D A).adjoint (K_op D A x) = -lp2Conj (K_op D A y) at h
        rw [h, neg_neg]
      rw [hinner, map_neg, lp2Conj_neg_sfb, neg_neg]
    have hBdef : B_op D A y = y + (K_op D A).adjoint (K_op D A y) := rfl
    rw [hBdef, hadj_K]
    change lp2Conj (K_op D A x) + lp2Conj (K_op D A ((K_op D A).adjoint (K_op D A x))) = _
    rw [← lp2Conj_add_sfb, ← map_add]
    have hBx : x + (K_op D A).adjoint (K_op D A x) = lp2Conj (phi_vec D A w hw) :=
      B_op_u_w_vec D A w hw
    rw [hBx]
  have hy_eq : y = (B_equiv D A).symm (lp2Conj (Lop (lp2Conj (psi_vec_sfb D A hlam0 w)))) := by
    apply (B_equiv D A).injective
    rw [ContinuousLinearEquiv.apply_symm_apply, B_equiv_apply, hBy, hKphi]
  -- Step 3: Entrywise scaled formula `λ^{p.2 + 1/2} y p = scaled_y p`
  have hscaled_y : ∀ p : DiskIdx n A,
      ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * y p =
        (lp2Conj (Nop (lp2Conj (psi_vec_sfb D A hlam0 w))) +
          lp2Conj (Mop (lp2Conj (K_op D A y)))) p := by
    intro p
    have hy_split : y = lp2Conj (K_op D A (lp2Conj (phi_vec D A w hw))) +
        lp2Conj (K_op D A (lp2Conj (K_op D A y))) := by
      have hBdef : y + (K_op D A).adjoint (K_op D A y) =
          lp2Conj (K_op D A (lp2Conj (phi_vec D A w hw))) := hBy
      rw [K_op_adjoint_eq_neg_conj D A (K_op D A y)] at hBdef
      exact eq_add_of_sub_eq (by simpa [sub_eq_add_neg] using hBdef)
    have hp1 : ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) *
        lp2Conj (K_op D A (lp2Conj (phi_vec D A w hw))) p =
        lp2Conj (Nop (lp2Conj (psi_vec_sfb D A hlam0 w))) p := by
      simp only [lp2Conj_apply]
      rw [← Complex.conj_ofReal (lam ^ ((p.2 : ℝ) + 1 / 2)), ← map_mul]
      congr 1
      rw [K_op_apply, hsOp_apply, ← tsum_mul_left]
      refine tsum_congr fun q => ?_
      simp only [N_entry_sfb, lp2Conj_apply, phi_vec_apply, psi_vec_sfb_apply D A hlam0 hw_sc,
        psi_entry_sfb, map_mul, Complex.conj_ofReal]
      have hrpow : lam ^ ((q.2 : ℝ) + 1 / 2) * lam ^ (-((q.2 : ℝ) + 1 / 2)) = 1 := by
        rw [Real.rpow_neg hlam0.le, mul_inv_cancel₀ (Real.rpow_pos_of_pos hlam0 _).ne']
      have hrpowC : ((lam ^ ((q.2 : ℝ) + 1 / 2) : ℝ) : ℂ) *
          ((lam ^ (-((q.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) = 1 := by
        exact_mod_cast hrpow
      calc
        ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) *
            (K_entry D A (p, q) * starRingEnd ℂ (phi_entry D A w q))
            = ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) *
                (((lam ^ ((q.2 : ℝ) + 1 / 2) : ℝ) : ℂ) *
                  ((lam ^ (-((q.2 : ℝ) + 1 / 2)) : ℝ) : ℂ)) *
                (K_entry D A (p, q) * starRingEnd ℂ (phi_entry D A w q)) := by
              rw [hrpowC, mul_one]
        _ = ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * ((lam ^ ((q.2 : ℝ) + 1 / 2) : ℝ) : ℂ) *
              K_entry D A (p, q) *
              (((lam ^ (-((q.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) * starRingEnd ℂ (phi_entry D A w q)) := by
              ring
    have hp2 : ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) *
        lp2Conj (K_op D A (lp2Conj (K_op D A y))) p =
        lp2Conj (Mop (lp2Conj (K_op D A y))) p := by
      simp only [lp2Conj_apply]
      rw [← Complex.conj_ofReal (lam ^ ((p.2 : ℝ) + 1 / 2)), ← map_mul]
      congr 1
      rw [K_op_apply, hsOp_apply, ← tsum_mul_left]
      refine tsum_congr fun q => ?_
      simp only [M_entry_sfb]
      ring
    conv_lhs => rw [hy_split]
    rw [lp.coeFn_add, Pi.add_apply, mul_add, hp1, hp2, lp.coeFn_add, Pi.add_apply]
  -- Step 4: Match `L_hl` regular sum with `R_ext_sfb`
  unfold L_hl R_ext_sfb
  congr 1
  rw [lp2_inner_conj_left]
  refine tsum_congr fun p => ?_
  rw [psi_vec_sfb_apply D A hlam0 hz, psi_entry_sfb, ← hy_eq, ← hscaled_y p]
  have hrpow : lam ^ (-((p.2 : ℝ) + 1 / 2)) * lam ^ ((p.2 : ℝ) + 1 / 2) = 1 := by
    rw [Real.rpow_neg hlam0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hlam0 _).ne']
  have hrpowC : ((lam ^ (-((p.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) *
      ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) = 1 := by
    exact_mod_cast hrpow
  change phi_entry D A z p * y p =
    (((lam ^ (-((p.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) * phi_entry D A z p) *
      (((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * y p)
  calc
    phi_entry D A z p * y p = 1 * (phi_entry D A z p * y p) := by ring
    _ = (((lam ^ (-((p.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) * ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ)) *
          (phi_entry D A z p * y p) := by rw [hrpowC]
    _ = (((lam ^ (-((p.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) * phi_entry D A z p) *
          (((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * y p) := by ring

/-- Regularized Garabedian diagonal factor along the boundary tangent at `ζ = radialPoint D j θ 0`:
`A_pf D A j θ ε = (ε : ℂ) * τ * L_hl D A (ζ + (ε/2) τ) (ζ - (ε/2) τ)` for small `ε ≠ 0`
(where `z₂ ε ∉ D.unionSet A`), with value `1` at `ε = 0`. -/
noncomputable def A_pf {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) (θ : ℝ) (ε : ℝ) : ℂ :=
  let ζ := radialPoint D j θ 0
  let τ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  let z₁ := ζ + ((ε / 2 : ℝ) : ℂ) * τ
  let z₂ := ζ + ((-ε / 2 : ℝ) : ℂ) * τ
  if h : ε ≠ 0 ∧ z₂ ∉ D.unionSet A then (ε : ℂ) * τ * L_hl D A z₁ z₂ h.2 else 1

/-- Unit normalization `A_pf D A j θ 0 = 1`. -/
theorem A_pf_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ) :
    A_pf D A j θ 0 = 1 := by
  simp [A_pf]

/-- Evaluation of `A_pf` away from `0` when `z₂ ε ∉ D.unionSet A`. -/
theorem A_pf_eq_of_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) (θ : ℝ) {ε : ℝ} (hε : ε ≠ 0)
    (hz₂ : radialPoint D j θ 0 + ((-ε / 2 : ℝ) : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) ∉
      D.unionSet A) :
    A_pf D A j θ ε =
      (ε : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) *
        L_hl D A
          (radialPoint D j θ 0 + ((ε / 2 : ℝ) : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))
          (radialPoint D j θ 0 + ((-ε / 2 : ℝ) : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)))
          hz₂ := by
  unfold A_pf
  dsimp only
  split_ifs with h
  · rfl
  · exact absurd ⟨hε, hz₂⟩ h

private lemma eventually_tangent_pair_notMem_unionSet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ),
      radialPoint D j θ 0 + ((ε / 2 : ℝ) : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) ∉
        D.unionSet A ∧
      radialPoint D j θ 0 + ((-ε / 2 : ℝ) : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) ∉
        D.unionSet A := by
  have h1 : ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ),
      radialPoint D j θ 0 + ((ε / 2 : ℝ) : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) ∉
        D.unionSet A := by
    have hmap : Tendsto (fun ε : ℝ => ε / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun ε : ℝ => ε / 2) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε ⊢
        exact div_ne_zero hε (by norm_num)
    exact hmap.eventually (SchottkyFayData.tangent_perturbation_notMem_unionSet hj θ)
  have h2 : ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ),
      radialPoint D j θ 0 + ((-ε / 2 : ℝ) : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) ∉
        D.unionSet A := by
    have hmap : Tendsto (fun ε : ℝ => -ε / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun ε : ℝ => -ε / 2) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε ⊢
        exact div_ne_zero (neg_ne_zero.mpr hε) (by norm_num)
    exact hmap.eventually (SchottkyFayData.tangent_perturbation_notMem_unionSet hj θ)
  exact h1.and h2

/-- Local evenness of the regularized Garabedian factor: `A_pf (-ε) = A_pf ε` near `0`. -/
theorem A_pf_even {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), A_pf D A j θ (-ε) = A_pf D A j θ ε := by
  have hp := eventually_tangent_pair_notMem_unionSet D A hj θ
  rw [eventually_nhdsWithin_iff] at hp
  filter_upwards [hp] with ε hε
  by_cases h0 : ε = 0
  · subst h0; simp
  · have hmem : ε ∈ ({(0 : ℝ)}ᶜ : Set ℝ) := h0
    obtain ⟨hz1, hz2⟩ := hε hmem
    have hneg0 : -ε ≠ 0 := neg_ne_zero.mpr h0
    have hneg_neg : (-(-ε) / 2 : ℝ) = ε / 2 := by ring
    have hz1' : radialPoint D j θ 0 + ((-(-ε) / 2 : ℝ) : ℂ) *
        (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) ∉ D.unionSet A := by
      rwa [hneg_neg]
    rw [A_pf_eq_of_ne_zero D A j θ hneg0 hz1', A_pf_eq_of_ne_zero D A j θ h0 hz2]
    simp only [hneg_neg]
    rw [L_hl_skew D A hz2 hz1]
    push_cast
    ring

/-- Zero first derivative of the regularized Garabedian factor at `0`: `HasDerivAt (A_pf D A j θ) 0 0`. -/
theorem hasDerivAt_A_pf_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    HasDerivAt (A_pf D A j θ) 0 0 := by
  set ζ : ℂ := radialPoint D j θ 0
  set τ : ℂ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  have hτ_ne : τ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  let z₁ : ℝ → ℂ := fun ε => ζ + ((ε / 2 : ℝ) : ℂ) * τ
  let z₂ : ℝ → ℂ := fun ε => ζ + ((-ε / 2 : ℝ) : ℂ) * τ
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hζ_sc : ζ ∈ scaledDomain D A lam := radialPoint_mem_scaledDomain D A hlam1 hj θ
  let fR : ℝ → ℂ := fun ε => R_ext_sfb D A hlam1 hlam_sep (z₁ ε) (z₂ ε)
  have hpair_cont : ContinuousAt (fun ε : ℝ => (z₁ ε, z₂ ε)) 0 := by
    refine ContinuousAt.prodMk ?_ ?_ <;> (dsimp only [z₁, z₂]; fun_prop)
  have hfR_cont : ContinuousAt fR 0 := by
    have h0 : (z₁ 0, z₂ 0) = (ζ, ζ) := by simp [z₁, z₂]
    have hR : ContinuousAt (fun p : ℂ × ℂ => R_ext_sfb D A hlam1 hlam_sep p.1 p.2) (z₁ 0, z₂ 0) := by
      rw [h0]; exact continuousAt_R_ext_sfb D A hlam1 hlam_sep hζ_sc
    exact ContinuousAt.comp
      (g := fun p : ℂ × ℂ => R_ext_sfb D A hlam1 hlam_sep p.1 p.2)
      (f := fun ε : ℝ => (z₁ ε, z₂ ε)) hR hpair_cont
  have hfR_tend : Tendsto fR (𝓝[≠] (0 : ℝ)) (𝓝 (R_ext_sfb D A hlam1 hlam_sep ζ ζ)) := by
    have h0 : fR 0 = R_ext_sfb D A hlam1 hlam_sep ζ ζ := by simp [fR, z₁, z₂]
    rw [← h0]
    exact hfR_cont.tendsto.mono_left nhdsWithin_le_nhds
  -- Express `A_pf ε = 1 - ε τ fR ε` for small `ε ≠ 0`
  have hA_eq : ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ), A_pf D A j θ ε = 1 - (ε : ℂ) * τ * fR ε := by
    filter_upwards [self_mem_nhdsWithin, eventually_tangent_pair_notMem_unionSet D A hj θ] with ε hε ⟨hz1, hz2⟩
    have hε0 : ε ≠ 0 := hε
    have hz1_sc : z₁ ε ∈ scaledDomain D A lam := compl_unionSet_subset_scaledDomain D A hlam1 hz1
    have hsub : z₁ ε - z₂ ε = (ε : ℂ) * τ := by
      simp only [z₁, z₂]; push_cast; ring
    have hετ_ne : (ε : ℂ) * τ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hε0) hτ_ne
    rw [A_pf_eq_of_ne_zero D A j θ hε0 hz2,
      L_hl_eq_inv_sub_R_ext_sfb D A hlam1 hlam_sep hz1_sc hz2, hsub]
    change (ε : ℂ) * τ * (((ε : ℂ) * τ)⁻¹ - fR ε) = 1 - (ε : ℂ) * τ * fR ε
    rw [mul_sub, mul_inv_cancel₀ hετ_ne]
  -- Deduce `fR (-ε) = -fR ε` for small `ε ≠ 0`, hence `R_ext_sfb ζ ζ = 0`
  have hneg_map : Tendsto (fun ε : ℝ => -ε) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε ⊢
      exact neg_ne_zero.mpr hε
  have hfR_neg_eq : (fun ε : ℝ => fR (-ε)) =ᶠ[𝓝[≠] (0 : ℝ)] (fun ε : ℝ => -fR ε) := by
    filter_upwards [self_mem_nhdsWithin, hA_eq, hneg_map.eventually hA_eq,
      (A_pf_even D A hj θ).filter_mono nhdsWithin_le_nhds] with ε hε hA hAneg heven
    have hε0 : ε ≠ 0 := hε
    have hετ_ne : (ε : ℂ) * τ ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hε0) hτ_ne
    have h1 : 1 - ((-ε : ℝ) : ℂ) * τ * fR (-ε) = 1 - (ε : ℂ) * τ * fR ε := by
      rw [← hAneg, ← hA, heven]
    have h2 : (ε : ℂ) * τ * (fR (-ε) + fR ε) = 0 := by
      push_cast at h1
      linear_combination h1
    have h3 : fR (-ε) + fR ε = 0 := (mul_eq_zero.mp h2).resolve_left hετ_ne
    linear_combination h3
  have hR_zero : R_ext_sfb D A hlam1 hlam_sep ζ ζ = 0 := by
    have ht1 : Tendsto (fun ε : ℝ => fR (-ε)) (𝓝[≠] (0 : ℝ))
        (𝓝 (R_ext_sfb D A hlam1 hlam_sep ζ ζ)) := hfR_tend.comp hneg_map
    have ht2 : Tendsto (fun ε : ℝ => fR (-ε)) (𝓝[≠] (0 : ℝ))
        (𝓝 (-R_ext_sfb D A hlam1 hlam_sep ζ ζ)) :=
      hfR_tend.neg.congr' hfR_neg_eq.symm
    have heq : R_ext_sfb D A hlam1 hlam_sep ζ ζ = -R_ext_sfb D A hlam1 hlam_sep ζ ζ :=
      tendsto_nhds_unique ht1 ht2
    have h2 : (2 : ℂ) * R_ext_sfb D A hlam1 hlam_sep ζ ζ = 0 := by linear_combination heq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  -- Conclude `HasDerivAt (A_pf D A j θ) 0 0` via the slope limit
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hslope_tend : Tendsto (fun ε : ℝ => -τ * fR ε) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := -τ)).mul hfR_tend
    simpa [hR_zero] using h
  refine hslope_tend.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hA_eq] with ε hε hA
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  rw [zero_add, hA, A_pf_zero, Complex.real_smul]
  push_cast
  field_simp [hεC]
  ring

end GarabedianDiagonal

/-!
## Section 2: Continuity of `P_pf` and Exact Pointwise Static Fay Identity
-/

private lemma hasDerivAt_holo_comp_real_sfb {f : ℂ → ℂ} {γ : ℝ → ℂ} {γ' : ℂ} {t : ℝ}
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

/-- Continuity of the prime-form cross-ratio `data.P_pf j w θ` at `ε = 0`. -/
theorem continuousAt_P_pf_zero
    {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)} {hcard : 2 ≤ A.card}
    (data : SchottkyFayData D A hcard)
    {j : Fin n} (hj : j ∈ A) {w : ℂ} (hw : w ∉ D.unionSet A) (θ : ℝ) :
    ContinuousAt (data.P_pf j w θ) 0 := by
  obtain ⟨lam_w, hlamw_1, _, hlamw_w⟩ := exists_scaling_factor_for_point D A hw
  let lam := min lam_w data.lam₀
  have hlam1 : 1 < lam := lt_min hlamw_1 data.hlam₀_1
  have hlam_le : lam ≤ data.lam₀ := min_le_right _ _
  have hlam_w : ∀ i ∈ A, lam * D.radius i < dist w (D.center i) := fun i hi =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (D.radius_pos i).le) (hlamw_w i hi)
  let ζ : ℂ := radialPoint D j θ 0
  let τ : ℂ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  let z_n : ℂ := D.center (sfaRefIdx A hcard)
  have hζ_mem : ζ ∈ doubleScaledDomain D A hcard lam :=
    radialPoint_mem_doubleScaledDomain D A hcard hlam1 hj θ
  have hζ_dom : ζ ∈ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlam_le hζ_mem
  have hw_int : IsInteriorAtScale D A hcard lam w := IsInteriorAtScale.of_compl hlam_w
  have hsig_int : IsInteriorAtScale D A hcard lam (σ_n D A hcard w) :=
    IsInteriorAtScale.σ_n_of_compl hlam1 hlam_w
  have hzn_int : IsInteriorAtScale D A hcard lam z_n := IsInteriorAtScale.refCenter D A hcard lam
  have hw_dom : w ∈ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlam_le (hw_int.mem_doubleScaledDomain hlam1)
  have hsig_dom : σ_n D A hcard w ∈ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlam_le (hsig_int.mem_doubleScaledDomain hlam1)
  have hzn_dom : z_n ∈ doubleScaledDomain D A hcard data.lam₀ :=
    refCenter_mem_doubleScaledDomain D A hcard data.lam₀
  have hopen := isOpen_doubleScaledDomain D A hcard data.hlam₀_1
  have hcont_oinf : ContinuousAt data.omega_inf ζ :=
    (data.homega_inf_diff.differentiableAt (hopen.mem_nhds hζ_dom)).continuousAt
  have hcont_ozn : ContinuousAt (fun z => data.omega z z_n) ζ :=
    ((data.homega_diff z_n hzn_dom).differentiableAt (hopen.mem_nhds hζ_dom)).continuousAt
  have hcont_ow : ContinuousAt (fun z => data.omega z w) ζ :=
    ((data.homega_diff w hw_dom).differentiableAt (hopen.mem_nhds hζ_dom)).continuousAt
  have hcont_osig : ContinuousAt (fun z => data.omega z (σ_n D A hcard w)) ζ :=
    ((data.homega_diff (σ_n D A hcard w) hsig_dom).differentiableAt (hopen.mem_nhds hζ_dom)).continuousAt
  let z₁ : ℝ → ℂ := fun ε => ζ + ((ε / 2 : ℝ) : ℂ) * τ
  let z₂ : ℝ → ℂ := fun ε => ζ + ((-ε / 2 : ℝ) : ℂ) * τ
  have hz1_cont : ContinuousAt z₁ 0 := by dsimp only [z₁]; fun_prop
  have hz2_cont : ContinuousAt z₂ 0 := by dsimp only [z₂]; fun_prop
  have hz1_0 : z₁ 0 = ζ := by simp [z₁]
  have hz2_0 : z₂ 0 = ζ := by simp [z₂]
  have hne_w : ζ ≠ w := (SchottkyFayData.radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hw_int hj θ).1
  have hne_sig : ζ ≠ σ_n D A hcard w :=
    (SchottkyFayData.radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hsig_int hj θ).1
  have hne_zn : ζ ≠ z_n := (SchottkyFayData.radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hzn_int hj θ).1
  have hden_ne : data.omega_inf (z₂ 0) * data.omega (z₂ 0) z_n * data.omega (z₁ 0) w *
      data.omega (z₁ 0) (σ_n D A hcard w) ≠ 0 := by
    rw [hz1_0, hz2_0]
    exact mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (data.homega_inf_ne_zero ζ hζ_dom)
          (data.homega_ne_zero hlam1 hlam_le z_n hzn_int ζ hζ_mem hne_zn))
        (data.homega_ne_zero hlam1 hlam_le w hw_int ζ hζ_mem hne_w))
      (data.homega_ne_zero hlam1 hlam_le (σ_n D A hcard w) hsig_int ζ hζ_mem hne_sig)
  have c_oinf1 : ContinuousAt (fun ε => data.omega_inf (z₁ ε)) 0 :=
    ContinuousAt.comp (g := data.omega_inf) (f := z₁) (by rwa [hz1_0]) hz1_cont
  have c_oinf2 : ContinuousAt (fun ε => data.omega_inf (z₂ ε)) 0 :=
    ContinuousAt.comp (g := data.omega_inf) (f := z₂) (by rwa [hz2_0]) hz2_cont
  have c_ozn1 : ContinuousAt (fun ε => data.omega (z₁ ε) z_n) 0 :=
    ContinuousAt.comp (g := fun z => data.omega z z_n) (f := z₁) (by rwa [hz1_0]) hz1_cont
  have c_ozn2 : ContinuousAt (fun ε => data.omega (z₂ ε) z_n) 0 :=
    ContinuousAt.comp (g := fun z => data.omega z z_n) (f := z₂) (by rwa [hz2_0]) hz2_cont
  have c_ow1 : ContinuousAt (fun ε => data.omega (z₁ ε) w) 0 :=
    ContinuousAt.comp (g := fun z => data.omega z w) (f := z₁) (by rwa [hz1_0]) hz1_cont
  have c_ow2 : ContinuousAt (fun ε => data.omega (z₂ ε) w) 0 :=
    ContinuousAt.comp (g := fun z => data.omega z w) (f := z₂) (by rwa [hz2_0]) hz2_cont
  have c_osig1 : ContinuousAt (fun ε => data.omega (z₁ ε) (σ_n D A hcard w)) 0 :=
    ContinuousAt.comp (g := fun z => data.omega z (σ_n D A hcard w)) (f := z₁) (by rwa [hz1_0]) hz1_cont
  have c_osig2 : ContinuousAt (fun ε => data.omega (z₂ ε) (σ_n D A hcard w)) 0 :=
    ContinuousAt.comp (g := fun z => data.omega z (σ_n D A hcard w)) (f := z₂) (by rwa [hz2_0]) hz2_cont
  have hn1 : ContinuousAt (fun ε : ℝ => data.omega_inf (z₁ ε) * data.omega (z₁ ε) z_n) 0 :=
    ContinuousAt.mul c_oinf1 c_ozn1
  have hn2 : ContinuousAt (fun ε : ℝ =>
      data.omega_inf (z₁ ε) * data.omega (z₁ ε) z_n * data.omega (z₂ ε) w) 0 :=
    ContinuousAt.mul hn1 c_ow2
  have hnum : ContinuousAt (fun ε : ℝ =>
      data.omega_inf (z₁ ε) * data.omega (z₁ ε) z_n * data.omega (z₂ ε) w *
        data.omega (z₂ ε) (σ_n D A hcard w)) 0 :=
    ContinuousAt.mul hn2 c_osig2
  have hd1 : ContinuousAt (fun ε : ℝ => data.omega_inf (z₂ ε) * data.omega (z₂ ε) z_n) 0 :=
    ContinuousAt.mul c_oinf2 c_ozn2
  have hd2 : ContinuousAt (fun ε : ℝ =>
      data.omega_inf (z₂ ε) * data.omega (z₂ ε) z_n * data.omega (z₁ ε) w) 0 :=
    ContinuousAt.mul hd1 c_ow1
  have hden : ContinuousAt (fun ε : ℝ =>
      data.omega_inf (z₂ ε) * data.omega (z₂ ε) z_n * data.omega (z₁ ε) w *
        data.omega (z₁ ε) (σ_n D A hcard w)) 0 :=
    ContinuousAt.mul hd2 c_osig1
  have hP_eq : data.P_pf j w θ = fun ε : ℝ =>
      (data.omega_inf (z₁ ε) * data.omega (z₁ ε) z_n * data.omega (z₂ ε) w *
        data.omega (z₂ ε) (σ_n D A hcard w)) /
      (data.omega_inf (z₂ ε) * data.omega (z₂ ε) z_n * data.omega (z₁ ε) w *
        data.omega (z₁ ε) (σ_n D A hcard w)) := rfl
  rw [hP_eq]
  exact ContinuousAt.div hnum hden hden_ne

/-- **Exact Pointwise Static Fay Identity from `SchottkyFayData`**:
extracts the exact boundary Schiffer–Hadamard identity for `Kw_hl D A w hw j θ` from
`SchottkyFayData`, a real representative `e_vec` of the Abel shift modulo `ℤ^g`, and a real
tangential derivative `w_vec` of a local holomorphic branch of `data.abel_inf` at `ζ`. -/
theorem staticFay_pointwise_of_schottkyFayData
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (data : SchottkyFayData D A hcard)
    {j : Fin n} (hj : j ∈ A) {w : ℂ} (hw : w ∉ D.unionSet A) (θ : ℝ)
    (e_vec w_vec : Fin (A.card - 1) → ℝ)
    (he_mod : ∀ k : Fin (A.card - 1), ∃ m : ℤ,
      (data.abel_inf (D.center (sfaRefIdx A hcard)) k -
       data.abel_inf w k -
       data.abel_inf (σ_n D A hcard w) k) - (e_vec k : ℂ) = (m : ℂ))
    (hw_loc : ∃ (V : Set ℂ) (_ : V ∈ 𝓝 (radialPoint D j θ 0))
      (A_loc : ℂ → Fin (A.card - 1) → ℂ),
      DifferentiableOn ℂ A_loc V ∧
      (∀ z ∈ V, ∀ k : Fin (A.card - 1), ∃ m : ℤ, data.abel_inf z k - A_loc z k = (m : ℂ)) ∧
      (∀ k : Fin (A.card - 1),
        deriv (fun z => A_loc z k) (radialPoint D j θ 0) *
          (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) = (w_vec k : ℂ))) :
    Kw_hl D A w hw j θ =
      ‖Pw_hl D A w hw (radialPoint D j θ 0)‖ ^ 2 / Psi_hl D A w +
        Psi_hl D A w *
          (deriv (deriv (fun s : ℝ =>
            Real.log (riemannTheta (fun _ => false) (fun _ => false) data.T
              (fun k => ((e_vec + s • w_vec) k : ℂ))).re)) 0 -
           deriv (deriv (fun s : ℝ =>
            Real.log (riemannTheta (fun _ => false) (fun _ => false) data.T
              (fun k => ((0 + s • w_vec) k : ℂ))).re)) 0) := by
  set ζ : ℂ := radialPoint D j θ 0
  set τ : ℂ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  have hτ_norm : ‖τ‖ = 1 := by simp [τ, Complex.norm_exp_ofReal_mul_I]
  let z₁ : ℝ → ℂ := fun ε => ζ + ((ε / 2 : ℝ) : ℂ) * τ
  let z₂ : ℝ → ℂ := fun ε => ζ + ((-ε / 2 : ℝ) : ℂ) * τ
  have hz1_0 : z₁ 0 = ζ := by simp [z₁]
  have hz2_0 : z₂ 0 = ζ := by simp [z₂]
  have hz1_cont : ContinuousAt z₁ 0 := by dsimp only [z₁]; fun_prop
  have hz2_cont : ContinuousAt z₂ 0 := by dsimp only [z₂]; fun_prop
  have hz1_deriv : ∀ ε : ℝ, HasDerivAt z₁ (((1 / 2 : ℝ) : ℂ) * τ) ε := fun ε => by
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2 : ℝ) ε := by
      simpa using (hasDerivAt_id ε).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => ((t / 2 : ℝ) : ℂ)) (((1 / 2 : ℝ) : ℂ)) ε :=
      h1.ofReal_comp
    simpa [z₁] using (h2.mul_const τ).const_add ζ
  have hz2_deriv : ∀ ε : ℝ, HasDerivAt z₂ (((-1 / 2 : ℝ) : ℂ) * τ) ε := fun ε => by
    have h1 : HasDerivAt (fun t : ℝ => -t / 2) (-1 / 2 : ℝ) ε := by
      simpa using (hasDerivAt_neg ε).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ => ((-t / 2 : ℝ) : ℂ)) (((-1 / 2 : ℝ) : ℂ)) ε :=
      h1.ofReal_comp
    simpa [z₂] using (h2.mul_const τ).const_add ζ
  -- Step 1: Construct the smooth odd local Abel curve `u_loc` near `ε = 0`
  obtain ⟨V, hV_nhds, A_loc, hA_diff, hA_mod, hA_deriv⟩ := hw_loc
  obtain ⟨U, hUV, hU_open, hζ_U⟩ := _root_.mem_nhds_iff.mp hV_nhds
  have hA_diffU : DifferentiableOn ℂ A_loc U := hA_diff.mono hUV
  have hA_coord_diffU : ∀ k : Fin (A.card - 1), DifferentiableOn ℂ (fun z => A_loc z k) U :=
    fun k z hz => (differentiableWithinAt_pi.mp (hA_diffU z hz)) k
  have hA_coord_deriv_diffU : ∀ k : Fin (A.card - 1),
      DifferentiableOn ℂ (deriv (fun z => A_loc z k)) U :=
    fun k => (hA_coord_diffU k).deriv hU_open
  let u_loc : ℝ → Fin (A.card - 1) → ℂ := fun ε k => A_loc (z₁ ε) k - A_loc (z₂ ε) k
  have hu0 : u_loc 0 = 0 := by ext k; simp [u_loc, hz1_0, hz2_0]
  have hu_odd : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), u_loc (-ε) = -u_loc ε :=
    Eventually.of_forall fun ε => by
      ext k
      have h1 : z₁ (-ε) = z₂ ε := rfl
      have h2 : z₂ (-ε) = z₁ ε := by
        simp only [z₁, z₂]; congr 2; exact_mod_cast (show -(-ε) / 2 = ε / 2 by ring)
      simp only [u_loc, Pi.neg_apply, h1, h2]
      ring
  have hev_U : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), z₁ ε ∈ U ∧ z₂ ε ∈ U := by
    have h1 := hz1_cont.preimage_mem_nhds (by rw [hz1_0]; exact hU_open.mem_nhds hζ_U)
    have h2 := hz2_cont.preimage_mem_nhds (by rw [hz2_0]; exact hU_open.mem_nhds hζ_U)
    exact Filter.inter_mem h1 h2
  have hu_hasDeriv_ev : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ),
      HasDerivAt u_loc (fun k =>
        (deriv (fun z => A_loc z k) (z₁ ε) + deriv (fun z => A_loc z k) (z₂ ε)) *
          (((1 / 2 : ℝ) : ℂ) * τ)) ε := by
    filter_upwards [hev_U] with ε ⟨hz1U, hz2U⟩
    rw [hasDerivAt_pi]
    intro k
    have hd1 : HasDerivAt (fun t => A_loc (z₁ t) k)
        (deriv (fun z => A_loc z k) (z₁ ε) * (((1 / 2 : ℝ) : ℂ) * τ)) ε :=
      hasDerivAt_holo_comp_real_sfb ((hA_coord_diffU k).differentiableAt (hU_open.mem_nhds hz1U))
        (hz1_deriv ε)
    have hd2 : HasDerivAt (fun t => A_loc (z₂ t) k)
        (deriv (fun z => A_loc z k) (z₂ ε) * (((-1 / 2 : ℝ) : ℂ) * τ)) ε :=
      hasDerivAt_holo_comp_real_sfb ((hA_coord_diffU k).differentiableAt (hU_open.mem_nhds hz2U))
        (hz2_deriv ε)
    exact (hd1.sub hd2).congr_deriv (by push_cast; ring)
  have hu_diff : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), DifferentiableAt ℝ u_loc ε :=
    hu_hasDeriv_ev.mono fun _ h => h.differentiableAt
  have hu' : HasDerivAt u_loc (fun k => (w_vec k : ℂ)) 0 := by
    have h0 := hu_hasDeriv_ev.self_of_nhds
    refine h0.congr_deriv ?_
    ext k
    rw [hz1_0, hz2_0, ← hA_deriv k]
    push_cast
    ring
  have hu'' : HasDerivAt (deriv u_loc) 0 0 := by
    have hderiv_ev : deriv u_loc =ᶠ[𝓝 (0 : ℝ)] fun ε k =>
        (deriv (fun z => A_loc z k) (z₁ ε) + deriv (fun z => A_loc z k) (z₂ ε)) *
          (((1 / 2 : ℝ) : ℂ) * τ) :=
      hu_hasDeriv_ev.mono fun _ h => h.deriv
    have hhas : HasDerivAt (fun ε k =>
        (deriv (fun z => A_loc z k) (z₁ ε) + deriv (fun z => A_loc z k) (z₂ ε)) *
          (((1 / 2 : ℝ) : ℂ) * τ)) 0 0 := by
      rw [hasDerivAt_pi]
      intro k
      have hd1 : HasDerivAt (fun t => deriv (fun z => A_loc z k) (z₁ t))
          (deriv (deriv (fun z => A_loc z k)) ζ * (((1 / 2 : ℝ) : ℂ) * τ)) 0 := by
        simpa [hz1_0] using hasDerivAt_holo_comp_real_sfb
          ((hA_coord_deriv_diffU k).differentiableAt (by rw [hz1_0]; exact hU_open.mem_nhds hζ_U))
          (hz1_deriv 0)
      have hd2 : HasDerivAt (fun t => deriv (fun z => A_loc z k) (z₂ t))
          (deriv (deriv (fun z => A_loc z k)) ζ * (((-1 / 2 : ℝ) : ℂ) * τ)) 0 := by
        simpa [hz2_0] using hasDerivAt_holo_comp_real_sfb
          ((hA_coord_deriv_diffU k).differentiableAt (by rw [hz2_0]; exact hU_open.mem_nhds hζ_U))
          (hz2_deriv 0)
      exact ((hd1.add hd2).mul_const (((1 / 2 : ℝ) : ℂ) * τ)).congr_deriv (by
        simp only [Pi.zero_apply]; push_cast; ring)
    exact hhas.congr_of_eventuallyEq hderiv_ev
  -- Step 2: Second-order theta log-ratio expansion along `u_loc`
  let Θ : (Fin (A.card - 1) → ℂ) → ℂ := riemannTheta (fun _ => false) (fun _ => false) data.T
  let eC : Fin (A.card - 1) → ℂ := fun k => (e_vec k : ℂ)
  let f_Θ : ℝ → ℂ := fun ε =>
    Complex.log (Θ (fun k => eC k + u_loc ε k) / Θ eC) -
      Complex.log (Θ (u_loc ε) / Θ 0)
  let c1 : ℂ := deriv f_Θ 0
  let Φ_odd : ℝ → ℂ := fun ε => Complex.log (data.P_pf j w θ ε) + c1 * (ε : ℂ)
  let Φ_Θ : ℝ → ℂ := fun ε => f_Θ ε - c1 * (ε : ℂ)
  obtain ⟨hΦ_diff, hΦ', hΦ''⟩ :=
    hasDerivAt_second_log_theta_ratio_comp_odd data.hT e_vec w_vec hu_diff hu_odd hu0 hu' hu''
  -- Step 3: Local logarithm splitting and oddness of `Φ_odd`
  let ΘRatio : ℝ → ℂ := fun ε =>
    (Θ (fun k => eC k + u_loc ε k) / Θ eC) * (Θ 0 / Θ (u_loc ε))
  have hΘe_ne : Θ eC ≠ 0 := by
    have hp : 0 < (Θ eC).re := riemannTheta_zero_re_pos data.hT e_vec
    intro h0; rw [h0, Complex.zero_re] at hp; exact lt_irrefl 0 hp
  have hΘ0_ne : Θ 0 ≠ 0 := by
    have hp : 0 < (Θ 0).re := by
      have h0 : (0 : Fin (A.card - 1) → ℂ) = fun k => (((0 : Fin (A.card - 1) → ℝ) k : ℂ)) := by
        ext k; simp
      rw [h0]; exact riemannTheta_zero_re_pos data.hT 0
    intro h0; rw [h0, Complex.zero_re] at hp; exact lt_irrefl 0 hp
  have hu_cont : ContinuousAt u_loc 0 := hu'.continuousAt
  have hΘRatio_cont : ContinuousAt ΘRatio 0 := by
    have h1 : ContinuousAt (fun ε => Θ (fun k => eC k + u_loc ε k) / Θ eC) 0 :=
      ((continuous_riemannTheta _ _ data.hT).continuousAt.comp
        (continuousAt_const.add hu_cont)).div_const (Θ eC)
    have h2 : ContinuousAt (fun ε => Θ 0 / Θ (u_loc ε)) 0 :=
      continuousAt_const.div ((continuous_riemannTheta _ _ data.hT).continuousAt.comp hu_cont)
        (by rwa [hu0])
    exact h1.mul h2
  have hΘRatio_0 : ΘRatio 0 = 1 := by
    simp [ΘRatio, hu0, div_self hΘe_ne, div_self hΘ0_ne]
  have hP_cont : ContinuousAt (data.P_pf j w θ) 0 := continuousAt_P_pf_zero data hj hw θ
  have hP_0 : data.P_pf j w θ 0 = 1 := data.P_pf_zero hj hw θ
  have hΘRatio_re : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (ΘRatio ε).re :=
    (Complex.continuous_re.continuousAt.comp hΘRatio_cont).eventually
      (Ioi_mem_nhds (by simp [hΘRatio_0]))
  have hP_re : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (data.P_pf j w θ ε).re :=
    (Complex.continuous_re.continuousAt.comp hP_cont).eventually
      (Ioi_mem_nhds (by simp [hP_0]))
  have hodd_Φ : ∀ᶠ ε in 𝓝 (0 : ℝ), Φ_odd (-ε) = -Φ_odd ε := by
    filter_upwards [hP_re] with ε hPre
    have harg_lt : |(data.P_pf j w θ ε).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hPre)
    have harg_ne : (data.P_pf j w θ ε).arg ≠ Real.pi := by
      have h2 := abs_lt.mp harg_lt
      linarith [Real.pi_pos]
    simp only [Φ_odd, data.P_pf_neg_eq_inv j w θ ε, Complex.log_inv _ harg_ne, Complex.ofReal_neg]
    ring
  have hlog_prod : (fun ε : ℝ => Complex.log (ΘRatio ε * data.P_pf j w θ ε)) =ᶠ[𝓝 (0 : ℝ)]
      (fun ε : ℝ => Φ_odd ε + Φ_Θ ε) := by
    have hsub := eventuallyEq_log_theta_ratio_prod_sub data.hT e_vec hu_cont hu0
    filter_upwards [hΘRatio_re, hP_re, hsub] with ε hΘre hPre hsub_ε
    have hΘ_ne : ΘRatio ε ≠ 0 := by intro h; rw [h, Complex.zero_re] at hΘre; linarith
    have hP_ne : data.P_pf j w θ ε ≠ 0 := by intro h; rw [h, Complex.zero_re] at hPre; linarith
    have hargΘ : |(ΘRatio ε).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hΘre)
    have hargP : |(data.P_pf j w θ ε).arg| < Real.pi / 2 :=
      Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hPre)
    have hsum_arg : (ΘRatio ε).arg + (data.P_pf j w θ ε).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
      rw [Set.mem_Ioc]
      have h1 := abs_lt.mp hargΘ
      have h2 := abs_lt.mp hargP
      constructor <;> linarith
    rw [Complex.log_mul hΘ_ne hP_ne hsum_arg]
    change Complex.log (ΘRatio ε) + Complex.log (data.P_pf j w θ ε) =
      (Complex.log (data.P_pf j w θ ε) + c1 * (ε : ℂ)) + (f_Θ ε - c1 * (ε : ℂ))
    rw [hsub_ε]
    ring
  -- Step 4: Holomorphicity & tangential slices of `q_hl, H_hl, Fw_hl, Gw_hl` at `ζ`
  have hΨ_pos : 0 < Psi_hl D A w := Psi_hl_pos_unconditional D A hw
  have hΨ_ne : (Psi_hl D A w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΨ_pos.ne'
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
    simpa [q_t, hline0] using hasDerivAt_holo_comp_real_sfb (by simpa [hline0] using hq_diff) hline_deriv
  have hH_t' : HasDerivAt H_t (deriv (H_hl D A) ζ * τ) 0 := by
    simpa [H_t, hline0] using hasDerivAt_holo_comp_real_sfb (by simpa [hline0] using hH_diff) hline_deriv
  have hFw_t' : HasDerivAt Fw_t (τ * (deriv (Fw_hl D A w hw) ζ * τ)) 0 := by
    have h := hasDerivAt_holo_comp_real_sfb (by simpa [hline0] using hFw_diff) hline_deriv
    rw [hline0] at h
    exact h.const_mul τ
  have hGw_t' : HasDerivAt Gw_t (τ * (deriv (Gw_hl D A w hw) ζ * τ)) 0 := by
    have h := hasDerivAt_holo_comp_real_sfb (by simpa [hline0] using hGw_diff) hline_deriv
    rw [hline0] at h
    exact h.const_mul τ
  -- Step 5: Bridge `fay_m3_m2_ratio_at_boundary` onto `𝓝 (0 : ℝ)` via `ℤ^g`-periodicity
  have hfay := (data.fay_m3_m2_ratio_at_boundary hj hw θ).2.2.2
  rw [eventually_nhdsWithin_iff] at hfay
  have heq : (fun ε : ℝ => Complex.log (1 - (ε : ℂ) *
        (Fw_t (ε / 2) * q_t (-ε / 2) + Gw_t (ε / 2) * H_t (-ε / 2)) /
          ((Psi_hl D A w : ℂ) * A_pf D A j θ ε))) =ᶠ[𝓝 (0 : ℝ)]
      (fun ε : ℝ => Φ_odd ε + Φ_Θ ε) := by
    filter_upwards [hfay, hev_U, hlog_prod] with ε hε_fay ⟨hz1U, hz2U⟩ hlog_ε
    by_cases h0 : ε = 0
    · subst h0
      rw [← hlog_ε, hΘRatio_0, hP_0, mul_one]
      simp
    · obtain ⟨hz₂, hratio⟩ := hε_fay h0
      have hA_val : A_pf D A j θ ε = (ε : ℂ) * τ * L_hl D A (z₁ ε) (z₂ ε) hz₂ :=
        A_pf_eq_of_ne_zero D A j θ h0 hz₂
      have hlhs : 1 - (ε : ℂ) * (Fw_t (ε / 2) * q_t (-ε / 2) + Gw_t (ε / 2) * H_t (-ε / 2)) /
            ((Psi_hl D A w : ℂ) * A_pf D A j θ ε) =
          1 - (ε : ℂ) * τ *
            (Fw_hl D A w hw (z₁ ε) * q_hl D A (z₂ ε) +
             Gw_hl D A w hw (z₁ ε) * H_hl D A (z₂ ε)) /
            ((Psi_hl D A w : ℂ) * ((ε : ℂ) * τ * L_hl D A (z₁ ε) (z₂ ε) hz₂)) := by
        rw [hA_val]
        simp only [Fw_t, Gw_t, q_t, H_t, line, z₁, z₂]
        ring
      -- Replace `e_vec_C` and `u_C ε` by `eC` and `u_loc ε` using `thetaZero_eq_of_sub_int`
      let e_vec_C : Fin (A.card - 1) → ℂ := fun k =>
        data.abel_inf (D.center (sfaRefIdx A hcard)) k -
          data.abel_inf w k - data.abel_inf (σ_n D A hcard w) k
      let u_C : Fin (A.card - 1) → ℂ := fun k =>
        data.abel_inf (z₁ ε) k - data.abel_inf (z₂ ε) k
      have hu_mod : ∀ k : Fin (A.card - 1), ∃ m : ℤ, u_C k - u_loc ε k = (m : ℂ) := by
        intro k
        obtain ⟨m1, hm1⟩ := hA_mod (z₁ ε) (hUV hz1U) k
        obtain ⟨m2, hm2⟩ := hA_mod (z₂ ε) (hUV hz2U) k
        refine ⟨m1 - m2, ?_⟩
        simp only [u_C, u_loc, Int.cast_sub]
        linear_combination hm1 - hm2
      have heu_mod : ∀ k : Fin (A.card - 1), ∃ m : ℤ,
          (e_vec_C k + u_C k) - (eC k + u_loc ε k) = (m : ℂ) := by
        intro k
        obtain ⟨me, hme⟩ := he_mod k
        obtain ⟨mu, hmu⟩ := hu_mod k
        refine ⟨me + mu, ?_⟩
        simp only [Int.cast_add]
        linear_combination hme + hmu
      have hθ_e : data.theta e_vec_C = Θ eC := thetaZero_eq_of_sub_int data.T he_mod
      have hθ_u : data.theta u_C = Θ (u_loc ε) := thetaZero_eq_of_sub_int data.T hu_mod
      have hθ_eu : data.theta (fun k => e_vec_C k + u_C k) = Θ (fun k => eC k + u_loc ε k) :=
        thetaZero_eq_of_sub_int data.T heu_mod
      have hθ_0 : data.theta 0 = Θ 0 := rfl
      rw [hlhs, hratio, hθ_e, hθ_u, hθ_eu, hθ_0]
      exact hlog_ε
  -- Step 6: Extract `ε²` coefficient via `eps_sq_identity_extraction_of_wronskian`
  have hextr := (eps_sq_identity_extraction_of_wronskian hΨ_ne hq_t' hH_t' hFw_t' hGw_t'
    (A_pf_zero D A j θ) (hasDerivAt_A_pf_zero D A hj θ) heq hodd_Φ hΦ_diff hΦ' hΦ'').2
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
        Psi_hl D A w *
          (deriv (deriv (fun s : ℝ =>
            Real.log (riemannTheta (fun _ => false) (fun _ => false) data.T
              (fun k => ((e_vec + s • w_vec) k : ℂ))).re)) 0 -
           deriv (deriv (fun s : ℝ =>
            Real.log (riemannTheta (fun _ => false) (fun _ => false) data.T
              (fun k => ((0 + s • w_vec) k : ℂ))).re)) 0) : ℝ) : ℂ) := by
    push_cast at hextr ⊢
    linear_combination hextr
  exact Complex.ofReal_injective hrealC

end AnalyticCapacitySubadditivity
