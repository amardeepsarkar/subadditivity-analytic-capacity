import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Order.IntermediateValue
import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.HilbertHardyLaurent
import AnalyticCapacitySubadditivity.HilbertHadamardBridge
import AnalyticCapacitySubadditivity.BoundaryHopfWinding

/-!
# Unconditional Nonvanishing of the Garabedian Dual Kernel `q_hl`

This module discharges `MinimalSchottkyFayPackage.q_hl_ne_zero` **100% unconditionally**
from Mathlib4 via the scaling-homotopy / continuity method on `t ∈ (0, 1]` combined with the
boundary Hopf lemma and multi-hole winding calculus from `BoundaryHopfWinding.lean`, and deduces
the immediate unconditional corollaries:

- `q_hl_ne_zero_unconditional`: `q_hl D A z ≠ 0` for all `z ∈ closure (D.unionSet A)ᶜ`;
- `Psi_hl_pos_unconditional`: `0 < Psi_hl D A w` for all `w ∉ D.unionSet A`;
- `PsiCircle_pos_unconditional`: `0 < PsiCircle (D.unionSet A) w` for all `w ∉ D.unionSet A`;
- `analyticCapacity_eq_gamma_hl_unconditional`: `analyticCapacity (D.unionSet A) = gamma_hl D A`;
- `hasDerivAt_analyticCapacity_circle_unconditional`: Hadamard radius variation (Lemma 6.1) for
  `analyticCapacity` on arbitrary `n`-disk circle domains;
- `ahlfors_function_circle_unconditional`: `H_hl / q_hl` is an extremal admissible (Ahlfors)
  function on `(D.unionSet A)ᶜ`.
-/

open Complex Metric Set Filter Topology
open scoped Real BigOperators InnerProductSpace ENNReal

namespace AnalyticCapacitySubadditivity

noncomputable section

/-!
## Section 1: Private `ℓ²` & Scaling-Family Helpers
-/

section Helpers

private lemma two_toReal_pos_gn : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by
  norm_num

private lemma lp2_memLp_iff_gn {ι : Type*} {f : ι → ℂ} :
    Memℓp f 2 ↔ Summable (fun i : ι => ‖f i‖ ^ 2) := by
  rw [memℓp_gen_iff two_toReal_pos_gn]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma lp2_norm_sq_eq_tsum_gn {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum two_toReal_pos_gn x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma lp2Conj_sub {ι : Type*} (x y : lp (fun _ : ι => ℂ) 2) :
    lp2Conj (x - y) = lp2Conj x - lp2Conj y := by
  ext i
  simp [lp2Conj_apply]

private lemma lp2Conj_continuous {ι : Type*} :
    Continuous (lp2Conj (ι := ι)) := by
  refine continuous_iff_continuousAt.mpr fun x => ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun y hy => ?_⟩
  rw [dist_eq_norm, ← lp2Conj_sub, lp2Conj_norm]
  simpa [dist_eq_norm] using hy

private lemma summable_prod_of_fintype_nonneg_gn {F β : Type*} [Fintype F] [DecidableEq β]
    {f : F × β → ℝ}
    (hf_nonneg : ∀ p, 0 ≤ f p)
    (hf_fiber : ∀ a : F, Summable (fun b : β => f (a, b))) :
    Summable f ∧ (∑' p : F × β, f p) = ∑ a : F, ∑' b : β, f (a, b) := by
  have hfin : ∀ s : Finset (F × β), ∑ p ∈ s, f p ≤ ∑ a : F, ∑' b : β, f (a, b) := by
    intro s
    let s₂ : Finset β := s.image Prod.snd
    have hsub : s ⊆ Finset.univ ×ˢ s₂ := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩
    calc
      ∑ p ∈ s, f p ≤ ∑ p ∈ Finset.univ ×ˢ s₂, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf_nonneg p)
      _ = ∑ a : F, ∑ b ∈ s₂, f (a, b) := Finset.sum_product Finset.univ s₂ f
      _ ≤ ∑ a : F, ∑' b : β, f (a, b) :=
        Finset.sum_le_sum fun a _ => (hf_fiber a).sum_le_tsum s₂ (fun b _ => hf_nonneg (a, b))
  have hsum : Summable f := summable_of_sum_le hf_nonneg hfin
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod, tsum_fintype]

private def diskIdxProdEquiv_gn (n : ℕ) (A : Finset (Fin n)) :
    ({ j : Fin n // j ∈ A } × { i : Fin n // i ∈ A }) × (ℕ × ℕ) ≃
      DiskIdx n A × DiskIdx n A where
  toFun := fun ((j, i), (k, l)) => ((j, l), (i, k))
  invFun := fun ((j, l), (i, k)) => ((j, i), (k, l))
  left_inv := fun ((_, _), (_, _)) => rfl
  right_inv := fun ((_, _), (_, _)) => rfl

/-- Empty-subset value of `q_hl`: `q_hl D ∅ z = 1`. -/
lemma q_hl_empty {n : ℕ} (D : DiskFamily n) (z : ℂ) :
    q_hl D ∅ z = 1 := by
  have : IsEmpty (DiskIdx n ∅) := ⟨fun p => Finset.notMem_empty p.1.1 p.1.2⟩
  simp [q_hl, tsum_empty]

/-- Radius-scaled disk family `D_t` with centers `D.center` and radii `t * D.radius j`
for `t ∈ (0, 1]`. -/
def scaleDiskFamily {n : ℕ} (D : DiskFamily n) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    DiskFamily n where
  center := D.center
  radius j := t * D.radius j
  radius_pos j := mul_pos ht.1 (D.radius_pos j)
  disjoint i j hij := by
    have hsep := D.disjoint i j hij
    have hsum_pos : 0 < D.radius i + D.radius j := add_pos (D.radius_pos i) (D.radius_pos j)
    have hle : t * D.radius i + t * D.radius j ≤ D.radius i + D.radius j := by
      have : t * (D.radius i + D.radius j) ≤ 1 * (D.radius i + D.radius j) :=
        mul_le_mul_of_nonneg_right ht.2 hsum_pos.le
      linarith
    linarith

lemma scaleDiskFamily_one {n : ℕ} (D : DiskFamily n) (h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1) :
    scaleDiskFamily D 1 h1 = D := by
  cases D
  simp [scaleDiskFamily]

lemma scaleDiskFamily_lam_sep {n : ℕ} (D : DiskFamily n) {lam : ℝ}
    (hlam0 : 0 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    ∀ i j : Fin n, i ≠ j →
      lam * ((scaleDiskFamily D t ht).radius i + (scaleDiskFamily D t ht).radius j) <
        dist ((scaleDiskFamily D t ht).center i) ((scaleDiskFamily D t ht).center j) := by
  intro i j hij
  have hsep := hlam_sep i j hij
  have hpos : 0 < lam * (D.radius i + D.radius j) :=
    mul_pos hlam0 (add_pos (D.radius_pos i) (D.radius_pos j))
  have hle : t * (lam * (D.radius i + D.radius j)) ≤ 1 * (lam * (D.radius i + D.radius j)) :=
    mul_le_mul_of_nonneg_right ht.2 hpos.le
  change lam * (t * D.radius i + t * D.radius j) < dist (D.center i) (D.center j)
  linarith

lemma K_entry_scaleDiskFamily {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (p : DiskIdx n A × DiskIdx n A) :
    K_entry (scaleDiskFamily D t ht) A p =
      ((t ^ (p.1.2 + p.2.2 + 1) : ℝ) : ℂ) * K_entry D A p := by
  rcases p with ⟨⟨j, l⟩, ⟨i, k⟩⟩
  by_cases hji : j.1 = i.1
  · simp [K_entry, hji]
  · simp only [K_entry, hji, ↓reduceIte, scaleDiskFamily, hlEntry_succ_succ]
    rw [Real.mul_rpow ht.1.le (D.radius_pos i.1).le,
      Real.mul_rpow ht.1.le (D.radius_pos j.1).le]
    have hpow : t ^ ((k : ℝ) + 1 / 2) * t ^ ((l : ℝ) + 1 / 2) = t ^ (l + k + 1) := by
      rw [← Real.rpow_add ht.1]
      have hexp : ((k : ℝ) + 1 / 2) + ((l : ℝ) + 1 / 2) = ((l + k + 1 : ℕ) : ℝ) := by
        push_cast; ring
      rw [hexp, Real.rpow_natCast]
    have hreal : t ^ ((k : ℝ) + 1 / 2) * D.radius i.1 ^ ((k : ℝ) + 1 / 2) *
        (t ^ ((l : ℝ) + 1 / 2) * D.radius j.1 ^ ((l : ℝ) + 1 / 2)) =
        t ^ (l + k + 1) * (D.radius i.1 ^ ((k : ℝ) + 1 / 2) * D.radius j.1 ^ ((l : ℝ) + 1 / 2)) := by
      rw [← hpow]; ring
    rw [hreal, Complex.ofReal_mul]
    ring

lemma v_vec_scaleDiskFamily {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    v_vec (scaleDiskFamily D t ht) A = ((Real.sqrt t : ℝ) : ℂ) • v_vec D A := by
  ext p
  simp only [v_vec_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, scaleDiskFamily]
  split_ifs with hp
  · rw [Real.sqrt_mul ht.1.le, Complex.ofReal_mul]
  · simp

lemma phi_entry_scaleDiskFamily {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (z : ℂ) (p : DiskIdx n A) :
    phi_entry (scaleDiskFamily D t ht) A z p =
      ((t ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * phi_entry D A z p := by
  simp only [phi_entry, scaleDiskFamily]
  rw [Real.mul_rpow ht.1.le (D.radius_pos p.1.1).le, Complex.ofReal_mul, mul_div_assoc]

/-- Row-scaled Hilbert–Schmidt kernel `M_{(j,l),(i,k)} = λ^{l + 1/2} K_{(j,l),(i,k)}`. -/
private def M_entry_gn {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (lam : ℝ) :
    DiskIdx n A × DiskIdx n A → ℂ
  | ((j, l), (i, k)) => ((lam ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) * K_entry D A ((j, l), (i, k))

private lemma M_entry_gn_scaleDiskFamily {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (lam : ℝ) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (p : DiskIdx n A × DiskIdx n A) :
    M_entry_gn (scaleDiskFamily D t ht) A lam p =
      ((t ^ (p.1.2 + p.2.2 + 1) : ℝ) : ℂ) * M_entry_gn D A lam p := by
  rcases p with ⟨⟨j, l⟩, ⟨i, k⟩⟩
  simp only [M_entry_gn]
  rw [K_entry_scaleDiskFamily D A t ht ((j, l), (i, k))]
  ring

private lemma M_entry_gn_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    Summable (fun p : DiskIdx n A × DiskIdx n A => ‖M_entry_gn D A lam p‖ ^ 2) := by
  have hlam0 : 0 < lam := by linarith
  rw [← (diskIdxProdEquiv_gn n A).summable_iff]
  refine (summable_prod_of_fintype_nonneg_gn (fun _ => sq_nonneg _) fun ji => ?_).1
  rcases ji with ⟨j, i⟩
  by_cases hji : j.1 = i.1
  · have hzero : (fun kl : ℕ × ℕ =>
        ‖M_entry_gn D A lam (diskIdxProdEquiv_gn n A ((j, i), kl))‖ ^ 2) = fun _ => (0 : ℝ) := by
      funext kl
      simp [diskIdxProdEquiv_gn, M_entry_gn, K_entry, hji]
    rw [hzero]
    exact summable_zero
  · have heq : (fun kl : ℕ × ℕ =>
        ‖M_entry_gn D A lam (diskIdxProdEquiv_gn n A ((j, i), kl))‖ ^ 2) =
        fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center j.1) (D.center i.1)
          (D.radius i.1) (lam * D.radius j.1)‖ ^ 2 := by
      funext kl
      change ‖M_entry_gn D A lam ((j, kl.2), (i, kl.1))‖ ^ 2 = _
      have hm : M_entry_gn D A lam ((j, kl.2), (i, kl.1)) =
          hlEntry (kl.1 + 1) (kl.2 + 1) (D.center j.1) (D.center i.1)
            (D.radius i.1) (lam * D.radius j.1) := by
        simp only [M_entry_gn, K_entry, hji, ↓reduceIte, hlEntry_succ_succ]
        rw [Real.mul_rpow hlam0.le (D.radius_pos j.1).le]
        simp only [Complex.ofReal_mul]
        ring
      rw [hm]
    rw [heq]
    have hsep : D.radius i.1 + lam * D.radius j.1 < dist (D.center j.1) (D.center i.1) := by
      have h1 := hlam_sep j.1 i.1 hji
      have h2 : D.radius i.1 < lam * D.radius i.1 := by nlinarith [D.radius_pos i.1]
      linarith
    exact (hlEntry_sq_summable_and_le (D.radius_pos i.1) (mul_pos hlam0 (D.radius_pos j.1)) hsep).1

private def M_op_gn {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    DiskHilbert n A →L[ℂ] DiskHilbert n A :=
  hsOp (M_entry_gn D A lam) (M_entry_gn_hs D A hlam1 hlam_sep)

private lemma M_op_gn_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (x : DiskHilbert n A) (p : DiskIdx n A) :
    M_op_gn D A hlam1 hlam_sep x p =
      ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * K_op D A x p := by
  rcases p with ⟨j, l⟩
  rw [M_op_gn, hsOp_apply, K_op_apply, ← tsum_mul_left]
  refine tsum_congr fun ik => ?_
  simp only [M_entry_gn]
  ring

private def scaledKu_gn {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    DiskHilbert n A :=
  lp2Conj (M_op_gn D A hlam1 hlam_sep (u_vec D A))

private lemma scaledKu_gn_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (p : DiskIdx n A) :
    scaledKu_gn D A hlam1 hlam_sep p =
      ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * starRingEnd ℂ (K_op D A (u_vec D A) p) := by
  simp only [scaledKu_gn, lp2Conj_apply, M_op_gn_apply, map_mul, Complex.conj_ofReal]

private def scaledU_gn {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    DiskHilbert n A :=
  ((lam ^ (1 / 2 : ℝ) : ℝ) : ℂ) • v_vec D A +
    lp2Conj (M_op_gn D A hlam1 hlam_sep (lp2Conj (K_op D A (u_vec D A))))

private lemma scaledU_gn_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (p : DiskIdx n A) :
    scaledU_gn D A hlam1 hlam_sep p =
      ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * u_vec D A p := by
  have hu : u_vec D A p = v_vec D A p +
      starRingEnd ℂ (K_op D A (lp2Conj (K_op D A (u_vec D A))) p) := by
    have h := congr_arg (fun y : DiskHilbert n A => starRingEnd ℂ (y p)) (K_op_conj_Ku D A)
    simp only [lp.coeFn_sub, Pi.sub_apply, lp2Conj_apply, map_sub,
      RingHomCompTriple.comp_apply, RingHom.id_apply] at h
    linear_combination -h
  rw [hu]
  simp only [scaledU_gn, lp.coeFn_add, Pi.add_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp2Conj_apply, M_op_gn_apply, map_mul, Complex.conj_ofReal]
  by_cases hp2 : p.2 = 0
  · simp only [hp2, Nat.cast_zero, zero_add]
    ring
  · simp only [v_vec_apply, hp2, ↓reduceIte, mul_zero, zero_add]

/-- Inverse-`λ`-scaled evaluation entry `λ^{-(k + 1/2)} φ_{j,k}(z)`. -/
private def invScaledPhi_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (lam : ℝ) (z : ℂ) (p : DiskIdx n A) : ℂ :=
  ((lam ^ (-((p.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) * phi_entry D A z p

private lemma invScaledPhi_entry_scaleDiskFamily {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (lam : ℝ) (t : ℝ) (ht : t ∈ Set.Ioc (0 : ℝ) 1) (z : ℂ) (p : DiskIdx n A) :
    invScaledPhi_entry (scaleDiskFamily D t ht) A lam z p =
      ((t ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * invScaledPhi_entry D A lam z p := by
  simp only [invScaledPhi_entry]
  rw [phi_entry_scaleDiskFamily D A t ht z p]
  ring

private lemma invScaledPhi_entry_norm_sq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam0 : 0 < lam) (z : ℂ) (j : { j : Fin n // j ∈ A }) (k : ℕ) :
    ‖invScaledPhi_entry D A lam z (j, k)‖ ^ 2 =
      (D.radius j.1 / (lam * dist z (D.center j.1) ^ 2)) *
        ((D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2) ^ k := by
  have h1 : ‖invScaledPhi_entry D A lam z (j, k)‖ ^ 2 =
      (lam ^ (-((k : ℝ) + 1 / 2))) ^ 2 * ‖phi_entry D A z (j, k)‖ ^ 2 := by
    simp only [invScaledPhi_entry, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hlam0.le _), mul_pow]
  rw [h1, phi_entry_norm_sq]
  have hlam_pow : (lam ^ (-((k : ℝ) + 1 / 2))) ^ 2 = lam⁻¹ * ((lam⁻¹) ^ 2) ^ k := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hlam0.le]
    have hexp : (-((k : ℝ) + 1 / 2)) * (2 : ℕ) = (-1 : ℝ) + (-2 : ℝ) * (k : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_add hlam0, Real.rpow_neg_one, Real.rpow_mul hlam0.le, Real.rpow_natCast]
    congr 1
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hlam0.le, Real.rpow_natCast]
    rw [← inv_pow]
  rw [hlam_pow]
  have hmul_pow : ((lam⁻¹) ^ 2) ^ k * ((D.radius j.1 / dist z (D.center j.1)) ^ 2) ^ k =
      ((D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2) ^ k := by
    rw [← mul_pow, ← mul_pow]
    congr 2
    field_simp
  calc
    lam⁻¹ * ((lam⁻¹) ^ 2) ^ k *
        (D.radius j.1 / dist z (D.center j.1) ^ 2 * ((D.radius j.1 / dist z (D.center j.1)) ^ 2) ^ k)
      = (lam⁻¹ * (D.radius j.1 / dist z (D.center j.1) ^ 2)) *
          (((lam⁻¹) ^ 2) ^ k * ((D.radius j.1 / dist z (D.center j.1)) ^ 2) ^ k) := by ring
    _ = (D.radius j.1 / (lam * dist z (D.center j.1) ^ 2)) *
          ((D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2) ^ k := by
        rw [hmul_pow]
        congr 1
        field_simp

private lemma invScaledPhi_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam0 : 0 < lam) {z : ℂ} (hz : z ∈ scaledDomain D A lam) :
    Memℓp (invScaledPhi_entry D A lam z) 2 := by
  rw [lp2_memLp_iff_gn]
  refine (summable_prod_of_fintype_nonneg_gn (fun _ => sq_nonneg _) fun j => ?_).1
  have hgt : D.radius j.1 / lam < dist z (D.center j.1) := by
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
    exact hz j.1 j.2
  have hd_pos : 0 < dist z (D.center j.1) := lt_trans (div_pos (D.radius_pos j.1) hlam0) hgt
  have hq_lt : D.radius j.1 / (lam * dist z (D.center j.1)) < 1 := by
    rw [div_lt_one (mul_pos hlam0 hd_pos)]
    have := (div_lt_iff₀ hlam0).mp hgt
    linarith
  have hq0 : 0 ≤ (D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2 := sq_nonneg _
  have hq1 : (D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2 < 1 := by
    have hnn : 0 ≤ D.radius j.1 / (lam * dist z (D.center j.1)) :=
      div_nonneg (D.radius_pos j.1).le (mul_pos hlam0 hd_pos).le
    nlinarith
  have heq : (fun k : ℕ => ‖invScaledPhi_entry D A lam z (j, k)‖ ^ 2) =
      fun k => (D.radius j.1 / (lam * dist z (D.center j.1) ^ 2)) *
        ((D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2) ^ k :=
    funext (invScaledPhi_entry_norm_sq D A hlam0 z j)
  rw [heq]
  exact (summable_geometric_of_lt_one hq0 hq1).mul_left _

private def invScaledPhi_vec {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam0 : 0 < lam) {z : ℂ} (hz : z ∈ scaledDomain D A lam) : DiskHilbert n A :=
  ⟨invScaledPhi_entry D A lam z, invScaledPhi_memLp D A hlam0 hz⟩

private lemma q_hl_sub_one_eq_inner_scaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {z : ℂ} (hz : z ∈ scaledDomain D A lam) :
    q_hl D A z - 1 =
      ⟪lp2Conj (invScaledPhi_vec D A (by linarith : 0 < lam) hz),
        scaledKu_gn D A hlam1 hlam_sep⟫_ℂ := by
  have hlam0 : 0 < lam := by linarith
  rw [lp2_inner_conj_left, q_hl, add_sub_cancel_left]
  refine tsum_congr fun p => ?_
  change phi_entry D A z p * starRingEnd ℂ (K_op D A (u_vec D A) p) =
    invScaledPhi_entry D A lam z p * scaledKu_gn D A hlam1 hlam_sep p
  rw [invScaledPhi_entry, scaledKu_gn_apply]
  have hcancel : lam ^ (-((p.2 : ℝ) + 1 / 2)) * lam ^ ((p.2 : ℝ) + 1 / 2) = 1 := by
    rw [← Real.rpow_add hlam0, neg_add_cancel, Real.rpow_zero]
  have hcancelC : ((lam ^ (-((p.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) *
      ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hcancel, Complex.ofReal_one]
  calc
    phi_entry D A z p * starRingEnd ℂ (K_op D A (u_vec D A) p)
      = 1 * (phi_entry D A z p * starRingEnd ℂ (K_op D A (u_vec D A) p)) := (one_mul _).symm
    _ = (((lam ^ (-((p.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) * ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ)) *
          (phi_entry D A z p * starRingEnd ℂ (K_op D A (u_vec D A) p)) := by rw [hcancelC]
    _ = ((lam ^ (-((p.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) * phi_entry D A z p *
          (((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * starRingEnd ℂ (K_op D A (u_vec D A) p)) := by
        ring

private lemma H_hl_eq_inner_scaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {z : ℂ} (hz : z ∈ scaledDomain D A lam) :
    H_hl D A z =
      ⟪lp2Conj (invScaledPhi_vec D A (by linarith : 0 < lam) hz),
        scaledU_gn D A hlam1 hlam_sep⟫_ℂ := by
  have hlam0 : 0 < lam := by linarith
  rw [lp2_inner_conj_left, H_hl]
  refine tsum_congr fun p => ?_
  change phi_entry D A z p * u_vec D A p =
    invScaledPhi_entry D A lam z p * scaledU_gn D A hlam1 hlam_sep p
  rw [invScaledPhi_entry, scaledU_gn_apply]
  have hcancel : lam ^ (-((p.2 : ℝ) + 1 / 2)) * lam ^ ((p.2 : ℝ) + 1 / 2) = 1 := by
    rw [← Real.rpow_add hlam0, neg_add_cancel, Real.rpow_zero]
  have hcancelC : ((lam ^ (-((p.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) *
      ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, hcancel, Complex.ofReal_one]
  calc
    phi_entry D A z p * u_vec D A p
      = 1 * (phi_entry D A z p * u_vec D A p) := (one_mul _).symm
    _ = (((lam ^ (-((p.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) * ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ)) *
          (phi_entry D A z p * u_vec D A p) := by rw [hcancelC]
    _ = ((lam ^ (-((p.2 : ℝ) + 1 / 2)) : ℝ) : ℂ) * phi_entry D A z p *
          (((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * u_vec D A p) := by ring

end Helpers

/-!
## Section 2: Step 1 — Nonvanishing for Small Scaling Parameter `t`
-/

section SmallScale

/-- For sufficiently small `t ∈ (0, 1]`, `q_hl (scaleDiskFamily D t ht) A` is uniformly close
to `1` on `closure ((scaleDiskFamily D t ht).unionSet A)ᶜ`, hence nonvanishing there. -/
private lemma exists_small_t_q_hl_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    ∃ t : Set.Ioc (0 : ℝ) 1,
      ∀ z ∈ closure ((scaleDiskFamily D t.1 t.2).unionSet A)ᶜ,
        q_hl (scaleDiskFamily D t.1 t.2) A z ≠ 0 := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hlam0 : 0 < lam := by linarith
  have hlam_inv_sq_lt : (lam⁻¹) ^ 2 < 1 := by
    have h1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam1
    have h0 : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam0.le
    nlinarith
  let C_M : ℝ := Real.sqrt (∑' p : DiskIdx n A × DiskIdx n A, ‖M_entry_gn D A lam p‖ ^ 2)
  let C_phi : ℝ := Real.sqrt (∑ j : { j : Fin n // j ∈ A },
    (1 / (lam * D.radius j.1)) * (1 - (lam⁻¹) ^ 2)⁻¹)
  let C : ℝ := C_phi * (C_M * ‖v_vec D A‖)
  have hC_nn : 0 ≤ C := mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  let t₀ : ℝ := min 1 (1 / (2 * C + 1))
  have ht₀_pos : 0 < t₀ := lt_min zero_lt_one (by positivity)
  have ht₀_le1 : t₀ ≤ 1 := min_le_left _ _
  have ht₀_mem : t₀ ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht₀_pos, ht₀_le1⟩
  refine ⟨⟨t₀, ht₀_mem⟩, fun z hz => ?_⟩
  let Dt := scaleDiskFamily D t₀ ht₀_mem
  have hsep_t := scaleDiskFamily_lam_sep D hlam0 hlam_sep t₀ ht₀_mem
  have hz_dom : z ∈ scaledDomain Dt A lam := closure_compl_unionSet_subset_scaledDomain Dt A hlam1 hz
  have hq_eq := q_hl_sub_one_eq_inner_scaled Dt A hlam1 hsep_t hz_dom
  -- Bound ‖M_op_gn Dt‖ ≤ t₀ * C_M
  have hM_norm : ‖M_op_gn Dt A hlam1 hsep_t‖ ≤ t₀ * C_M := by
    have h1 := hsOp_norm_le (M_entry_gn Dt A lam) (M_entry_gn_hs Dt A hlam1 hsep_t)
    have hsum_le : (∑' p : DiskIdx n A × DiskIdx n A, ‖M_entry_gn Dt A lam p‖ ^ 2) ≤
        t₀ ^ 2 * ∑' p : DiskIdx n A × DiskIdx n A, ‖M_entry_gn D A lam p‖ ^ 2 := by
      rw [← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun p => ?_) (M_entry_gn_hs Dt A hlam1 hsep_t)
        ((M_entry_gn_hs D A hlam1 hlam_sep).mul_left _)
      rw [M_entry_gn_scaleDiskFamily D A lam t₀ ht₀_mem p, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (pow_nonneg ht₀_pos.le _), mul_pow]
      have hpow_le : t₀ ^ (p.1.2 + p.2.2 + 1) ≤ t₀ := by
        rw [pow_succ]
        have hle1 : t₀ ^ (p.1.2 + p.2.2) ≤ 1 := pow_le_one₀ ht₀_pos.le ht₀_le1
        nlinarith [ht₀_pos]
      have hsq_le : (t₀ ^ (p.1.2 + p.2.2 + 1)) ^ 2 ≤ t₀ ^ 2 := by
        nlinarith [pow_nonneg ht₀_pos.le (p.1.2 + p.2.2 + 1), ht₀_pos]
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    have hsqrt_le : Real.sqrt (∑' p, ‖M_entry_gn Dt A lam p‖ ^ 2) ≤ t₀ * C_M := by
      calc
        Real.sqrt (∑' p, ‖M_entry_gn Dt A lam p‖ ^ 2)
          ≤ Real.sqrt (t₀ ^ 2 * ∑' p, ‖M_entry_gn D A lam p‖ ^ 2) := Real.sqrt_le_sqrt hsum_le
        _ = Real.sqrt (t₀ ^ 2) * C_M := Real.sqrt_mul (sq_nonneg _) _
        _ = t₀ * C_M := by rw [Real.sqrt_sq ht₀_pos.le]
    exact le_trans h1 hsqrt_le
  -- Bound ‖u_vec Dt A‖ ≤ √t₀ * ‖v_vec D A‖
  have hu_norm : ‖u_vec Dt A‖ ≤ Real.sqrt t₀ * ‖v_vec D A‖ := by
    have hv_norm : ‖v_vec Dt A‖ = Real.sqrt t₀ * ‖v_vec D A‖ := by
      rw [v_vec_scaleDiskFamily D A t₀ ht₀_mem, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    calc
      ‖u_vec Dt A‖ = ‖((B_equiv Dt A).symm : DiskHilbert n A →L[ℂ] DiskHilbert n A) (v_vec Dt A)‖ := rfl
      _ ≤ ‖((B_equiv Dt A).symm : DiskHilbert n A →L[ℂ] DiskHilbert n A)‖ * ‖v_vec Dt A‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖v_vec Dt A‖ := mul_le_mul_of_nonneg_right (B_equiv_symm_norm_le Dt A) (norm_nonneg _)
      _ = Real.sqrt t₀ * ‖v_vec D A‖ := by rw [one_mul, hv_norm]
  -- Bound ‖scaledKu_gn Dt‖ ≤ t₀ * √t₀ * C_M * ‖v_vec D A‖
  have hKu_norm : ‖scaledKu_gn Dt A hlam1 hsep_t‖ ≤ t₀ * Real.sqrt t₀ * (C_M * ‖v_vec D A‖) := by
    rw [scaledKu_gn, lp2Conj_norm]
    calc
      ‖M_op_gn Dt A hlam1 hsep_t (u_vec Dt A)‖
        ≤ ‖M_op_gn Dt A hlam1 hsep_t‖ * ‖u_vec Dt A‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (t₀ * C_M) * (Real.sqrt t₀ * ‖v_vec D A‖) :=
          mul_le_mul hM_norm hu_norm (norm_nonneg _) (mul_nonneg ht₀_pos.le (Real.sqrt_nonneg _))
      _ = t₀ * Real.sqrt t₀ * (C_M * ‖v_vec D A‖) := by ring
  -- Bound ‖invScaledPhi_vec Dt‖ ≤ C_phi / √t₀
  have hphi_norm : ‖invScaledPhi_vec Dt A hlam0 hz_dom‖ ≤ C_phi / Real.sqrt t₀ := by
    have hsq_le : ‖invScaledPhi_vec Dt A hlam0 hz_dom‖ ^ 2 ≤
        (1 / t₀) * (∑ j : { j : Fin n // j ∈ A },
          (1 / (lam * D.radius j.1)) * (1 - (lam⁻¹) ^ 2)⁻¹) := by
      rw [lp2_norm_sq_eq_tsum_gn]
      have hprod := summable_prod_of_fintype_nonneg_gn
        (f := fun p : DiskIdx n A => ‖invScaledPhi_entry Dt A lam z p‖ ^ 2)
        (fun _ => sq_nonneg _) (fun j => by
          have hmem := lp2_memLp_iff_gn.mp (invScaledPhi_memLp Dt A hlam0 hz_dom)
          exact hmem.comp_injective (fun k₁ k₂ h => (Prod.mk.inj h).2))
      change (∑' p : DiskIdx n A, ‖invScaledPhi_entry Dt A lam z p‖ ^ 2) ≤ _
      rw [hprod.2, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      have hge : t₀ * D.radius j.1 ≤ dist z (D.center j.1) := by
        rw [closure_compl_unionSet_eq] at hz
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hz
        exact hz j.1 j.2
      have htr_pos : 0 < t₀ * D.radius j.1 := mul_pos ht₀_pos (D.radius_pos j.1)
      have hd_pos : 0 < dist z (D.center j.1) := lt_of_lt_of_le htr_pos hge
      have hsum_geom : Summable (fun k : ℕ =>
          (1 / (lam * (t₀ * D.radius j.1))) * ((lam⁻¹) ^ 2) ^ k) :=
        (summable_geometric_of_lt_one (sq_nonneg _) hlam_inv_sq_lt).mul_left _
      have htsum_le : (∑' k : ℕ, ‖invScaledPhi_entry Dt A lam z (j, k)‖ ^ 2) ≤
          ∑' k : ℕ, (1 / (lam * (t₀ * D.radius j.1))) * ((lam⁻¹) ^ 2) ^ k := by
        refine Summable.tsum_le_tsum (fun k => ?_) ?_ hsum_geom
        · rw [invScaledPhi_entry_norm_sq Dt A hlam0 z j k]
          change (t₀ * D.radius j.1 / (lam * dist z (D.center j.1) ^ 2)) *
              ((t₀ * D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2) ^ k ≤ _
          have h1 : t₀ * D.radius j.1 / (lam * dist z (D.center j.1) ^ 2) ≤
              1 / (lam * (t₀ * D.radius j.1)) := by
            rw [div_le_div_iff₀ (mul_pos hlam0 (sq_pos_of_pos hd_pos)) (mul_pos hlam0 htr_pos)]
            have hsq : (t₀ * D.radius j.1) ^ 2 ≤ dist z (D.center j.1) ^ 2 := by nlinarith
            nlinarith [hlam0]
          have h2 : (t₀ * D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2 ≤ (lam⁻¹) ^ 2 := by
            have hratio : t₀ * D.radius j.1 / (lam * dist z (D.center j.1)) ≤ lam⁻¹ := by
              rw [inv_eq_one_div, div_le_div_iff₀ (mul_pos hlam0 hd_pos) hlam0]
              nlinarith [hlam0]
            have hnn : 0 ≤ t₀ * D.radius j.1 / (lam * dist z (D.center j.1)) := by positivity
            nlinarith
          have h2k : ((t₀ * D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2) ^ k ≤
              ((lam⁻¹) ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg _) h2 k
          exact mul_le_mul h1 h2k (pow_nonneg (sq_nonneg _) _) (by positivity)
        · have hmem := lp2_memLp_iff_gn.mp (invScaledPhi_memLp Dt A hlam0 hz_dom)
          exact hmem.comp_injective (fun k₁ k₂ h => (Prod.mk.inj h).2)
      calc
        ∑' k : ℕ, ‖invScaledPhi_entry Dt A lam z (j, k)‖ ^ 2
          ≤ ∑' k : ℕ, (1 / (lam * (t₀ * D.radius j.1))) * ((lam⁻¹) ^ 2) ^ k := htsum_le
        _ = (1 / (lam * (t₀ * D.radius j.1))) * (1 - (lam⁻¹) ^ 2)⁻¹ := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (sq_nonneg _) hlam_inv_sq_lt]
        _ = (1 / t₀) * ((1 / (lam * D.radius j.1)) * (1 - (lam⁻¹) ^ 2)⁻¹) := by ring
    have hsqrt_le := Real.sqrt_le_sqrt hsq_le
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (by positivity), one_div, Real.sqrt_inv] at hsqrt_le
    simpa [C_phi, div_eq_inv_mul] using hsqrt_le
  -- Cauchy–Schwarz gives ‖q_hl Dt A z - 1‖ ≤ C * t₀ < 1/2
  have hdiff_lt : ‖q_hl Dt A z - 1‖ < 1 := by
    have hcs : ‖q_hl Dt A z - 1‖ ≤
        ‖invScaledPhi_vec Dt A hlam0 hz_dom‖ * ‖scaledKu_gn Dt A hlam1 hsep_t‖ := by
      rw [hq_eq]
      calc
        ‖⟪lp2Conj (invScaledPhi_vec Dt A hlam0 hz_dom), scaledKu_gn Dt A hlam1 hsep_t⟫_ℂ‖
          ≤ ‖lp2Conj (invScaledPhi_vec Dt A hlam0 hz_dom)‖ * ‖scaledKu_gn Dt A hlam1 hsep_t‖ :=
            norm_inner_le_norm _ _
        _ = ‖invScaledPhi_vec Dt A hlam0 hz_dom‖ * ‖scaledKu_gn Dt A hlam1 hsep_t‖ := by
            rw [lp2Conj_norm]
    have hprod_le : ‖invScaledPhi_vec Dt A hlam0 hz_dom‖ * ‖scaledKu_gn Dt A hlam1 hsep_t‖ ≤
        C * t₀ := by
      calc
        ‖invScaledPhi_vec Dt A hlam0 hz_dom‖ * ‖scaledKu_gn Dt A hlam1 hsep_t‖
          ≤ (C_phi / Real.sqrt t₀) * (t₀ * Real.sqrt t₀ * (C_M * ‖v_vec D A‖)) :=
            mul_le_mul hphi_norm hKu_norm (norm_nonneg _) (by positivity)
        _ = C * t₀ := by
            have hsq_ne : Real.sqrt t₀ ≠ 0 := (Real.sqrt_pos.mpr ht₀_pos).ne'
            dsimp [C]
            field_simp [hsq_ne]
    have hCt_lt : C * t₀ < 1 := by
      have ht_le : t₀ ≤ 1 / (2 * C + 1) := min_le_right _ _
      have h1 : C * t₀ ≤ C / (2 * C + 1) := by
        calc C * t₀ ≤ C * (1 / (2 * C + 1)) := mul_le_mul_of_nonneg_left ht_le hC_nn
          _ = C / (2 * C + 1) := by ring
      have h2 : C / (2 * C + 1) < 1 := by
        rw [div_lt_one (by linarith)]
        linarith
      linarith
    linarith
  intro h0
  rw [h0, zero_sub, norm_neg, norm_one] at hdiff_lt
  linarith

end SmallScale

/-!
## Section 3: Step 2 — Operator Continuity & Uniform Convergence of `q_hl` and `H_hl`
-/

section Continuity

private lemma hsOp_scale_continuous {n : ℕ} {A : Finset (Fin n)}
    {G : DiskIdx n A × DiskIdx n A → ℂ}
    (hG : Summable (fun p => ‖G p‖ ^ 2))
    (Gt : Set.Ioc (0 : ℝ) 1 → DiskIdx n A × DiskIdx n A → ℂ)
    (hGt : ∀ t, Summable (fun p => ‖Gt t p‖ ^ 2))
    (hscale : ∀ t p, Gt t p = ((t.1 ^ (p.1.2 + p.2.2 + 1) : ℝ) : ℂ) * G p) :
    Continuous (fun t : Set.Ioc (0 : ℝ) 1 => hsOp (Gt t) (hGt t)) := by
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  rw [Metric.continuousAt_iff']
  have htsum_tend : Tendsto
      (fun t : Set.Ioc (0 : ℝ) 1 =>
        ∑' p : DiskIdx n A × DiskIdx n A, ‖Gt t p - Gt t₀ p‖ ^ 2)
      (𝓝 t₀) (𝓝 0) := by
    have hraw := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 t₀) (f := fun t p => ‖Gt t p - Gt t₀ p‖ ^ 2)
      (g := fun _ => (0 : ℝ)) (bound := fun p => 4 * ‖G p‖ ^ 2)
      (hG.mul_left 4) (fun p => ?_) ?_
    · simpa only [tsum_zero] using hraw
    · have hpt : (fun t : Set.Ioc (0 : ℝ) 1 => ‖Gt t p - Gt t₀ p‖ ^ 2) =
          fun t => (t.1 ^ (p.1.2 + p.2.2 + 1) - t₀.1 ^ (p.1.2 + p.2.2 + 1)) ^ 2 * ‖G p‖ ^ 2 := by
        funext t
        rw [hscale t p, hscale t₀ p, ← sub_mul, ← Complex.ofReal_sub, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hpt]
      have hcont : Continuous (fun t : Set.Ioc (0 : ℝ) 1 =>
          (t.1 ^ (p.1.2 + p.2.2 + 1) - t₀.1 ^ (p.1.2 + p.2.2 + 1)) ^ 2 * ‖G p‖ ^ 2) :=
        (((continuous_subtype_val.pow _).sub continuous_const).pow 2).mul continuous_const
      simpa using (hcont.continuousAt (x := t₀)).tendsto
    · filter_upwards with t p
      rw [Real.norm_of_nonneg (sq_nonneg _), hscale t p, hscale t₀ p, ← sub_mul,
        ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      have h1 : 0 ≤ t.1 ^ (p.1.2 + p.2.2 + 1) := pow_nonneg t.2.1.le _
      have h2 : t.1 ^ (p.1.2 + p.2.2 + 1) ≤ 1 := pow_le_one₀ t.2.1.le t.2.2
      have h3 : 0 ≤ t₀.1 ^ (p.1.2 + p.2.2 + 1) := pow_nonneg t₀.2.1.le _
      have h4 : t₀.1 ^ (p.1.2 + p.2.2 + 1) ≤ 1 := pow_le_one₀ t₀.2.1.le t₀.2.2
      have hdiff_sq : (t.1 ^ (p.1.2 + p.2.2 + 1) - t₀.1 ^ (p.1.2 + p.2.2 + 1)) ^ 2 ≤ 4 := by
        nlinarith
      exact mul_le_mul_of_nonneg_right hdiff_sq (sq_nonneg _)
  have hsqrt_tend : Tendsto
      (fun t : Set.Ioc (0 : ℝ) 1 =>
        Real.sqrt (∑' p : DiskIdx n A × DiskIdx n A, ‖Gt t p - Gt t₀ p‖ ^ 2))
      (𝓝 t₀) (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp htsum_tend
  intro ε hε
  filter_upwards [hsqrt_tend.eventually (Iio_mem_nhds hε)] with t ht
  rw [dist_eq_norm, hsOp_sub]
  exact lt_of_le_of_lt (hsOp_norm_le _ _) ht

private lemma K_op_scale_continuous {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Continuous (fun t : Set.Ioc (0 : ℝ) 1 => K_op (scaleDiskFamily D t.1 t.2) A) :=
  hsOp_scale_continuous (K_entry_hs D A)
    (fun t => K_entry (scaleDiskFamily D t.1 t.2) A)
    (fun t => K_entry_hs (scaleDiskFamily D t.1 t.2) A)
    (fun t p => K_entry_scaleDiskFamily D A t.1 t.2 p)

private lemma M_op_gn_scale_continuous {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    Continuous (fun t : Set.Ioc (0 : ℝ) 1 =>
      M_op_gn (scaleDiskFamily D t.1 t.2) A hlam1
        (scaleDiskFamily_lam_sep D (by linarith) hlam_sep t.1 t.2)) :=
  hsOp_scale_continuous (M_entry_gn_hs D A hlam1 hlam_sep)
    (fun t => M_entry_gn (scaleDiskFamily D t.1 t.2) A lam)
    (fun t => M_entry_gn_hs (scaleDiskFamily D t.1 t.2) A hlam1
      (scaleDiskFamily_lam_sep D (by linarith) hlam_sep t.1 t.2))
    (fun t p => M_entry_gn_scaleDiskFamily D A lam t.1 t.2 p)

private lemma v_vec_scale_continuous {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Continuous (fun t : Set.Ioc (0 : ℝ) 1 => v_vec (scaleDiskFamily D t.1 t.2) A) := by
  have heq : (fun t : Set.Ioc (0 : ℝ) 1 => v_vec (scaleDiskFamily D t.1 t.2) A) =
      fun t => ((Real.sqrt t.1 : ℝ) : ℂ) • v_vec D A := by
    funext t
    exact v_vec_scaleDiskFamily D A t.1 t.2
  rw [heq]
  exact (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp continuous_subtype_val)).smul
    continuous_const

private lemma B_op_scale_continuous {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Continuous (fun t : Set.Ioc (0 : ℝ) 1 => B_op (scaleDiskFamily D t.1 t.2) A) := by
  have hK := K_op_scale_continuous D A
  have hKadj : Continuous (fun t : Set.Ioc (0 : ℝ) 1 =>
      (K_op (scaleDiskFamily D t.1 t.2) A).adjoint) :=
    ContinuousLinearMap.adjoint.continuous.comp hK
  have heq : (fun t : Set.Ioc (0 : ℝ) 1 => B_op (scaleDiskFamily D t.1 t.2) A) =
      fun t => ContinuousLinearMap.id ℂ (DiskHilbert n A) +
        (K_op (scaleDiskFamily D t.1 t.2) A).adjoint * (K_op (scaleDiskFamily D t.1 t.2) A) := by
    funext t
    exact B_op_def (scaleDiskFamily D t.1 t.2) A
  rw [heq]
  exact continuous_const.add (hKadj.mul hK)

private lemma u_vec_scale_continuous {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Continuous (fun t : Set.Ioc (0 : ℝ) 1 => u_vec (scaleDiskFamily D t.1 t.2) A) := by
  have hv := v_vec_scale_continuous D A
  have hB := B_op_scale_continuous D A
  refine continuous_iff_continuousAt.mpr fun t₀ => ?_
  rw [Metric.continuousAt_iff']
  let u₀ := u_vec (scaleDiskFamily D t₀.1 t₀.2) A
  let v₀ := v_vec (scaleDiskFamily D t₀.1 t₀.2) A
  let B₀ := B_op (scaleDiskFamily D t₀.1 t₀.2) A
  have hbound_tend : Tendsto (fun t : Set.Ioc (0 : ℝ) 1 =>
      ‖v_vec (scaleDiskFamily D t.1 t.2) A - v₀‖ +
        ‖B_op (scaleDiskFamily D t.1 t.2) A - B₀‖ * ‖u₀‖) (𝓝 t₀) (𝓝 0) := by
    have h1 : Tendsto (fun t : Set.Ioc (0 : ℝ) 1 =>
        ‖v_vec (scaleDiskFamily D t.1 t.2) A - v₀‖) (𝓝 t₀) (𝓝 0) := by
      simpa [v₀] using (((hv.continuousAt (x := t₀)).tendsto.sub (tendsto_const_nhds (x := v₀))).norm)
    have h2 : Tendsto (fun t : Set.Ioc (0 : ℝ) 1 =>
        ‖B_op (scaleDiskFamily D t.1 t.2) A - B₀‖ * ‖u₀‖) (𝓝 t₀) (𝓝 0) := by
      simpa [B₀] using ((((hB.continuousAt (x := t₀)).tendsto.sub (tendsto_const_nhds (x := B₀))).norm).mul (tendsto_const_nhds (x := ‖u₀‖)))
    simpa using h1.add h2
  intro ε hε
  filter_upwards [hbound_tend.eventually (Iio_mem_nhds hε)] with t ht
  let Dt := scaleDiskFamily D t.1 t.2
  have hres : B_op Dt A (u_vec Dt A - u₀) =
      (v_vec Dt A - v₀) - (B_op Dt A - B₀) u₀ := by
    rw [map_sub, B_op_u_vec Dt A, sub_apply]
    have hB0 : B₀ u₀ = v₀ := B_op_u_vec (scaleDiskFamily D t₀.1 t₀.2) A
    rw [hB0]
    abel
  have hnorm_le : ‖u_vec Dt A - u₀‖ ≤ ‖v_vec Dt A - v₀‖ + ‖B_op Dt A - B₀‖ * ‖u₀‖ := by
    have hinv : u_vec Dt A - u₀ =
        ((B_equiv Dt A).symm : DiskHilbert n A →L[ℂ] DiskHilbert n A)
          (B_op Dt A (u_vec Dt A - u₀)) := by
      exact ((B_equiv Dt A).symm_apply_apply (u_vec Dt A - u₀)).symm
    calc
      ‖u_vec Dt A - u₀‖
        = ‖((B_equiv Dt A).symm : DiskHilbert n A →L[ℂ] DiskHilbert n A)
            (B_op Dt A (u_vec Dt A - u₀))‖ := congr_arg norm hinv
      _ ≤ ‖((B_equiv Dt A).symm : DiskHilbert n A →L[ℂ] DiskHilbert n A)‖ *
            ‖B_op Dt A (u_vec Dt A - u₀)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ 1 * ‖B_op Dt A (u_vec Dt A - u₀)‖ :=
            mul_le_mul_of_nonneg_right (B_equiv_symm_norm_le Dt A) (norm_nonneg _)
      _ = ‖(v_vec Dt A - v₀) - (B_op Dt A - B₀) u₀‖ := by rw [one_mul, hres]
      _ ≤ ‖v_vec Dt A - v₀‖ + ‖(B_op Dt A - B₀) u₀‖ := norm_sub_le _ _
      _ ≤ ‖v_vec Dt A - v₀‖ + ‖B_op Dt A - B₀‖ * ‖u₀‖ :=
            add_le_add_right (ContinuousLinearMap.le_opNorm _ _) _
  rw [dist_eq_norm]
  exact lt_of_le_of_lt hnorm_le ht

private lemma scaledKu_gn_scale_continuous {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    Continuous (fun t : Set.Ioc (0 : ℝ) 1 =>
      scaledKu_gn (scaleDiskFamily D t.1 t.2) A hlam1
        (scaleDiskFamily_lam_sep D (by linarith) hlam_sep t.1 t.2)) := by
  have hM := M_op_gn_scale_continuous D A hlam1 hlam_sep
  have hu := u_vec_scale_continuous D A
  exact lp2Conj_continuous.comp (hM.clm_apply hu)

private lemma scaledU_gn_scale_continuous {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    Continuous (fun t : Set.Ioc (0 : ℝ) 1 =>
      scaledU_gn (scaleDiskFamily D t.1 t.2) A hlam1
        (scaleDiskFamily_lam_sep D (by linarith) hlam_sep t.1 t.2)) := by
  have hv := v_vec_scale_continuous D A
  have hK := K_op_scale_continuous D A
  have hu := u_vec_scale_continuous D A
  have hM := M_op_gn_scale_continuous D A hlam1 hlam_sep
  have h1 : Continuous (fun t : Set.Ioc (0 : ℝ) 1 =>
      ((lam ^ (1 / 2 : ℝ) : ℝ) : ℂ) • v_vec (scaleDiskFamily D t.1 t.2) A) :=
    Continuous.smul (continuous_const (y := ((lam ^ (1 / 2 : ℝ) : ℝ) : ℂ))) hv
  have h2 : Continuous (fun t : Set.Ioc (0 : ℝ) 1 =>
      lp2Conj (M_op_gn (scaleDiskFamily D t.1 t.2) A hlam1
        (scaleDiskFamily_lam_sep D (by linarith) hlam_sep t.1 t.2)
        (lp2Conj (K_op (scaleDiskFamily D t.1 t.2) A (u_vec (scaleDiskFamily D t.1 t.2) A))))) :=
    lp2Conj_continuous.comp (hM.clm_apply (lp2Conj_continuous.comp (hK.clm_apply hu)))
  exact h1.add h2

/-- Generic uniform convergence of `z ↦ ⟪lp2Conj (invScaledPhi_vec D_t z), c t⟫` on the
unbounded exterior `{z | ∀ j ∈ A, (t₀ - η) * r_j ≤ dist z c_j}` for any continuous family
`c : Set.Ioc 0 1 → DiskHilbert n A`. -/
private lemma inner_invScaledPhi_uniform_tendsto {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    (c : Set.Ioc (0 : ℝ) 1 → DiskHilbert n A) (hc : Continuous c)
    (t₀ : Set.Ioc (0 : ℝ) 1) :
    let η : ℝ := ((lam - 1) / (lam + 3)) * t₀.1
    0 < η ∧ η < t₀.1 ∧ t₀.1 / lam < t₀.1 - η ∧
    ∀ ε > 0, ∃ δ > 0, ∀ t : Set.Ioc (0 : ℝ) 1, |t.1 - t₀.1| < δ →
      ∀ z : ℂ, (hz_ext : ∀ j ∈ A, (t₀.1 - η) * D.radius j ≤ dist z (D.center j)) →
        ∃ (hz_t : z ∈ scaledDomain (scaleDiskFamily D t.1 t.2) A lam)
          (hz_0 : z ∈ scaledDomain (scaleDiskFamily D t₀.1 t₀.2) A lam),
          ‖⟪lp2Conj (invScaledPhi_vec (scaleDiskFamily D t.1 t.2) A (by linarith) hz_t), c t⟫_ℂ -
           ⟪lp2Conj (invScaledPhi_vec (scaleDiskFamily D t₀.1 t₀.2) A (by linarith) hz_0), c t₀⟫_ℂ‖ < ε := by
  intro η
  have hlam0 : 0 < lam := by linarith
  have hη_pos : 0 < η := mul_pos (div_pos (by linarith) (by linarith)) t₀.2.1
  have hη_lt : η < t₀.1 := by
    have hfrac : (lam - 1) / (lam + 3) < 1 := by
      rw [div_lt_one (by linarith)]; linarith
    dsimp [η]
    nlinarith [t₀.2.1]
  have ht₀_sub_pos : 0 < t₀.1 - η := sub_pos.mpr hη_lt
  have hsub_eq : t₀.1 - η = (4 / (lam + 3)) * t₀.1 := by
    dsimp [η]; field_simp; ring
  have hadd_eq : t₀.1 + η = ((2 * lam + 2) / (lam + 3)) * t₀.1 := by
    dsimp [η]; field_simp; ring
  have hdiv_lt : t₀.1 / lam < t₀.1 - η := by
    rw [hsub_eq, div_lt_iff₀ hlam0]
    have h1 : 1 < (4 / (lam + 3)) * lam := by
      rw [show (4 / (lam + 3)) * lam = (4 * lam) / (lam + 3) by ring, one_lt_div (by linarith)]
      linarith
    nlinarith [t₀.2.1]
  refine ⟨hη_pos, hη_lt, hdiv_lt, ?_⟩
  let q : ℝ := (lam + 1) / (2 * lam)
  have hq_pos : 0 < q := by dsimp [q]; positivity
  have hq_lt1 : q < 1 := by
    dsimp [q]; rw [div_lt_one (by linarith)]; linarith
  have hq_sq_lt1 : q ^ 2 < 1 := by nlinarith
  let s : ℝ := lam * (t₀.1 - η)
  have hs_pos : 0 < s := mul_pos hlam0 ht₀_sub_pos
  have hratio_eq : (t₀.1 + η) / s = q := by
    dsimp [s, q]
    rw [hadd_eq, hsub_eq]
    have ht0_ne : t₀.1 ≠ 0 := t₀.2.1.ne'
    have hlam3_ne : lam + 3 ≠ 0 := by linarith
    field_simp [ht0_ne, hlam3_ne, hlam0.ne']
    ring
  have hdom : ∀ (t : Set.Ioc (0 : ℝ) 1), |t.1 - t₀.1| ≤ η →
      ∀ z : ℂ, (∀ j ∈ A, (t₀.1 - η) * D.radius j ≤ dist z (D.center j)) →
        z ∈ scaledDomain (scaleDiskFamily D t.1 t.2) A lam := by
    intro t ht z hz_ext
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq, scaleDiskFamily]
    intro j hj
    have ht_le : t.1 ≤ t₀.1 + η := by linarith [(abs_le.mp ht).2]
    have h1 : t.1 / lam ≤ q * (t₀.1 - η) := by
      rw [div_le_iff₀ hlam0]
      have : t.1 ≤ q * s := by
        rw [← hratio_eq, div_mul_cancel₀ _ hs_pos.ne']
        exact ht_le
      dsimp [s] at this
      linarith
    have h2 : q * (t₀.1 - η) < t₀.1 - η := by nlinarith
    have h3 : t.1 * D.radius j / lam < (t₀.1 - η) * D.radius j := by
      rw [mul_div_right_comm]
      exact mul_lt_mul_of_pos_right (lt_of_le_of_lt h1 h2) (D.radius_pos j)
    exact lt_of_lt_of_le h3 (hz_ext j hj)
  have hmaj_sum : Summable (fun p : DiskIdx n A =>
      (q ^ 2) ^ p.2 / ((t₀.1 - η) * D.radius p.1.1)) := by
    refine (summable_prod_of_fintype_nonneg_gn (fun p => by
        exact div_nonneg (pow_nonneg (sq_nonneg _) _) (mul_pos ht₀_sub_pos (D.radius_pos p.1.1)).le)
      fun j => ?_).1
    have heq : (fun k : ℕ => (q ^ 2) ^ k / ((t₀.1 - η) * D.radius j.1)) =
        fun k => (1 / ((t₀.1 - η) * D.radius j.1)) * (q ^ 2) ^ k := by
      funext k; ring
    rw [heq]
    exact (summable_geometric_of_lt_one (sq_nonneg _) hq_sq_lt1).mul_left _
  let C_phi0 : ℝ := Real.sqrt (∑' p : DiskIdx n A, (q ^ 2) ^ p.2 / ((t₀.1 - η) * D.radius p.1.1))
  have hphi0_le : ∀ z : ℂ, (hz_ext : ∀ j ∈ A, (t₀.1 - η) * D.radius j ≤ dist z (D.center j)) →
      ‖invScaledPhi_vec (scaleDiskFamily D t₀.1 t₀.2) A hlam0
        (hdom t₀ (by simp [hη_pos.le]) z hz_ext)‖ ≤ C_phi0 := by
    intro z hz_ext
    have hz0 := hdom t₀ (by simp [hη_pos.le]) z hz_ext
    have hsq : ‖invScaledPhi_vec (scaleDiskFamily D t₀.1 t₀.2) A hlam0 hz0‖ ^ 2 ≤
        ∑' p : DiskIdx n A, (q ^ 2) ^ p.2 / ((t₀.1 - η) * D.radius p.1.1) := by
      rw [lp2_norm_sq_eq_tsum_gn]
      refine Summable.tsum_le_tsum (fun p => ?_)
        (lp2_memLp_iff_gn.mp (invScaledPhi_memLp _ A hlam0 hz0)) hmaj_sum
      rcases p with ⟨j, k⟩
      change ‖invScaledPhi_entry (scaleDiskFamily D t₀.1 t₀.2) A lam z (j, k)‖ ^ 2 ≤ _
      rw [invScaledPhi_entry_norm_sq _ A hlam0 z j k]
      change (t₀.1 * D.radius j.1 / (lam * dist z (D.center j.1) ^ 2)) *
        ((t₀.1 * D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2) ^ k ≤ _
      have hge := hz_ext j.1 j.2
      have hden_pos : 0 < (t₀.1 - η) * D.radius j.1 := mul_pos ht₀_sub_pos (D.radius_pos j.1)
      have hrat_le : t₀.1 * D.radius j.1 / (lam * dist z (D.center j.1)) ≤ q := by
        have ht0_le : t₀.1 / s ≤ q := by
          rw [← hratio_eq]; exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
        have h1 : t₀.1 * D.radius j.1 / (lam * dist z (D.center j.1)) ≤
            t₀.1 * D.radius j.1 / (lam * ((t₀.1 - η) * D.radius j.1)) :=
          div_le_div_of_nonneg_left (mul_pos t₀.2.1 (D.radius_pos j.1)).le
            (mul_pos hlam0 hden_pos) (mul_le_mul_of_nonneg_left hge hlam0.le)
        have h2 : t₀.1 * D.radius j.1 / (lam * ((t₀.1 - η) * D.radius j.1)) = t₀.1 / s := by
          dsimp [s]; field_simp [(D.radius_pos j.1).ne', hlam0.ne', ht₀_sub_pos.ne']
        linarith
      have hpref_le : t₀.1 * D.radius j.1 / (lam * dist z (D.center j.1) ^ 2) ≤
          1 / ((t₀.1 - η) * D.radius j.1) := by
        have h1 : t₀.1 * D.radius j.1 / (lam * dist z (D.center j.1) ^ 2) ≤
            t₀.1 * D.radius j.1 / (lam * ((t₀.1 - η) * D.radius j.1) ^ 2) :=
          div_le_div_of_nonneg_left (mul_pos t₀.2.1 (D.radius_pos j.1)).le
            (mul_pos hlam0 (sq_pos_of_pos hden_pos))
            (mul_le_mul_of_nonneg_left (by nlinarith) hlam0.le)
        have h2 : t₀.1 * D.radius j.1 / (lam * ((t₀.1 - η) * D.radius j.1) ^ 2) =
            (t₀.1 / s) / ((t₀.1 - η) * D.radius j.1) := by
          dsimp [s]; field_simp [(D.radius_pos j.1).ne', hlam0.ne', ht₀_sub_pos.ne']
        have h3 : t₀.1 / s ≤ 1 := by
          have : t₀.1 / s ≤ q := by
            rw [← hratio_eq]; exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
          linarith
        have h4 : (t₀.1 / s) / ((t₀.1 - η) * D.radius j.1) ≤ 1 / ((t₀.1 - η) * D.radius j.1) :=
          div_le_div_of_nonneg_right h3 hden_pos.le
        linarith
      have hsq_rat : (t₀.1 * D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2 ≤ q ^ 2 := by
        have hnn : 0 ≤ t₀.1 * D.radius j.1 / (lam * dist z (D.center j.1)) := div_nonneg (mul_pos t₀.2.1 (D.radius_pos j.1)).le (mul_pos hlam0 (lt_of_lt_of_le hden_pos hge)).le
        nlinarith
      have hpow_le : ((t₀.1 * D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2) ^ k ≤
          (q ^ 2) ^ k := pow_le_pow_left₀ (sq_nonneg _) hsq_rat k
      calc
        (t₀.1 * D.radius j.1 / (lam * dist z (D.center j.1) ^ 2)) *
            ((t₀.1 * D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2) ^ k
          ≤ (1 / ((t₀.1 - η) * D.radius j.1)) * (q ^ 2) ^ k :=
            mul_le_mul hpref_le hpow_le (pow_nonneg (sq_nonneg _) _) (by positivity)
        _ = (q ^ 2) ^ k / ((t₀.1 - η) * D.radius j.1) := by ring
    simpa [C_phi0, Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  let phiDiffSq : Set.Ioc (0 : ℝ) 1 → DiskIdx n A → ℝ := fun t p =>
    ((t.1 / s) ^ ((p.2 : ℝ) + 1 / 2) - (t₀.1 / s) ^ ((p.2 : ℝ) + 1 / 2)) ^ 2 /
      ((t₀.1 - η) * D.radius p.1.1)
  have hphiDiff_le : ∀ (t : Set.Ioc (0 : ℝ) 1) (ht : |t.1 - t₀.1| ≤ η) (p : DiskIdx n A),
      phiDiffSq t p ≤ (q ^ 2) ^ p.2 / ((t₀.1 - η) * D.radius p.1.1) := by
    intro t ht p
    dsimp [phiDiffSq]
    refine div_le_div_of_nonneg_right ?_ (mul_pos ht₀_sub_pos (D.radius_pos p.1.1)).le
    have ht_le_q : t.1 / s ≤ q := by
      rw [← hratio_eq]
      exact div_le_div_of_nonneg_right (by linarith [(abs_le.mp ht).2]) hs_pos.le
    have ht0_le_q : t₀.1 / s ≤ q := by
      rw [← hratio_eq]
      exact div_le_div_of_nonneg_right (by linarith) hs_pos.le
    have hq_rpow_le : q ^ ((p.2 : ℝ) + 1 / 2) ≤ q ^ p.2 := by
      rw [Real.rpow_add hq_pos, Real.rpow_natCast]
      have hsq : q ^ (1 / 2 : ℝ) ≤ 1 := Real.rpow_le_one hq_pos.le hq_lt1.le (by norm_num)
      nlinarith [pow_nonneg hq_pos.le p.2]
    have h1_nn : 0 ≤ (t.1 / s) ^ ((p.2 : ℝ) + 1 / 2) := Real.rpow_nonneg (div_pos t.2.1 hs_pos).le _
    have h2_nn : 0 ≤ (t₀.1 / s) ^ ((p.2 : ℝ) + 1 / 2) := Real.rpow_nonneg (div_pos t₀.2.1 hs_pos).le _
    have h1_le : (t.1 / s) ^ ((p.2 : ℝ) + 1 / 2) ≤ q ^ p.2 :=
      le_trans (Real.rpow_le_rpow (div_pos t.2.1 hs_pos).le ht_le_q (by positivity)) hq_rpow_le
    have h2_le : (t₀.1 / s) ^ ((p.2 : ℝ) + 1 / 2) ≤ q ^ p.2 :=
      le_trans (Real.rpow_le_rpow (div_pos t₀.2.1 hs_pos).le ht0_le_q (by positivity)) hq_rpow_le
    have hsq_le : ((t.1 / s) ^ ((p.2 : ℝ) + 1 / 2) - (t₀.1 / s) ^ ((p.2 : ℝ) + 1 / 2)) ^ 2 ≤
        (q ^ p.2) ^ 2 := by
      nlinarith
    have hpow_eq : (q ^ p.2) ^ 2 = (q ^ 2) ^ p.2 := by rw [← pow_mul, mul_comm, pow_mul]
    rwa [← hpow_eq]
  have hphiDiff_tend : Tendsto
      (fun t : Set.Ioc (0 : ℝ) 1 => Real.sqrt (∑' p : DiskIdx n A, phiDiffSq t p))
      (𝓝 t₀) (𝓝 0) := by
    have htsum : Tendsto (fun t : Set.Ioc (0 : ℝ) 1 => ∑' p : DiskIdx n A, phiDiffSq t p)
        (𝓝 t₀) (𝓝 0) := by
      have hraw := tendsto_tsum_of_dominated_convergence (𝓕 := 𝓝 t₀) (f := phiDiffSq)
        (g := fun _ => (0 : ℝ)) hmaj_sum (fun p => ?_) ?_
      · simpa only [tsum_zero] using hraw
      · have hcont : ContinuousAt (fun t : Set.Ioc (0 : ℝ) 1 => phiDiffSq t p) t₀ := by
          dsimp [phiDiffSq]
          have hbase : ContinuousAt (fun t : Set.Ioc (0 : ℝ) 1 => t.1 / s) t₀ :=
            (continuous_subtype_val.continuousAt).div_const s
          have hrpow : ContinuousAt (fun t : Set.Ioc (0 : ℝ) 1 =>
              (t.1 / s) ^ ((p.2 : ℝ) + 1 / 2)) t₀ :=
            hbase.rpow continuousAt_const (Or.inl (div_pos t₀.2.1 hs_pos).ne')
          exact ((hrpow.sub continuousAt_const).pow 2).div_const _
        simpa [phiDiffSq] using hcont.tendsto
      · filter_upwards [Metric.ball_mem_nhds t₀ hη_pos] with t ht p
        have htab : |t.1 - t₀.1| ≤ η := by
          have : dist t.1 t₀.1 < η := ht
          rw [Real.dist_eq] at this
          exact this.le
        rw [Real.norm_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos ht₀_sub_pos (D.radius_pos p.1.1)).le)]
        exact hphiDiff_le t htab p
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp htsum
  have hphi_vec_diff_le : ∀ (t : Set.Ioc (0 : ℝ) 1) (ht : |t.1 - t₀.1| ≤ η) (z : ℂ)
      (hz_ext : ∀ j ∈ A, (t₀.1 - η) * D.radius j ≤ dist z (D.center j)),
      ‖invScaledPhi_vec (scaleDiskFamily D t.1 t.2) A hlam0 (hdom t ht z hz_ext) -
       invScaledPhi_vec (scaleDiskFamily D t₀.1 t₀.2) A hlam0
         (hdom t₀ (by simp [hη_pos.le]) z hz_ext)‖ ≤
        Real.sqrt (∑' p : DiskIdx n A, phiDiffSq t p) := by
    intro t ht z hz_ext
    have hzt := hdom t ht z hz_ext
    have hz0 := hdom t₀ (by simp [hη_pos.le]) z hz_ext
    have hsum_t : Summable (phiDiffSq t) :=
      Summable.of_nonneg_of_le
        (fun p => div_nonneg (sq_nonneg _) (mul_pos ht₀_sub_pos (D.radius_pos p.1.1)).le)
        (hphiDiff_le t ht) hmaj_sum
    have hsq : ‖invScaledPhi_vec (scaleDiskFamily D t.1 t.2) A hlam0 hzt -
        invScaledPhi_vec (scaleDiskFamily D t₀.1 t₀.2) A hlam0 hz0‖ ^ 2 ≤
        ∑' p : DiskIdx n A, phiDiffSq t p := by
      rw [lp2_norm_sq_eq_tsum_gn]
      refine Summable.tsum_le_tsum (fun p => ?_)
        (lp2_memLp_iff_gn.mp (invScaledPhi_vec (scaleDiskFamily D t.1 t.2) A hlam0 hzt -
          invScaledPhi_vec (scaleDiskFamily D t₀.1 t₀.2) A hlam0 hz0).2) hsum_t
      rcases p with ⟨j, k⟩
      change ‖invScaledPhi_entry (scaleDiskFamily D t.1 t.2) A lam z (j, k) -
          invScaledPhi_entry (scaleDiskFamily D t₀.1 t₀.2) A lam z (j, k)‖ ^ 2 ≤ _
      rw [invScaledPhi_entry_scaleDiskFamily D A lam t.1 t.2 z (j, k),
        invScaledPhi_entry_scaleDiskFamily D A lam t₀.1 t₀.2 z (j, k),
        ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        mul_pow, sq_abs, invScaledPhi_entry_norm_sq D A hlam0 z j k]
      have hge := hz_ext j.1 j.2
      have hden_pos : 0 < (t₀.1 - η) * D.radius j.1 := mul_pos ht₀_sub_pos (D.radius_pos j.1)
      have h1 : D.radius j.1 / (lam * dist z (D.center j.1) ^ 2) *
          ((D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2) ^ k ≤
          (1 / (lam * (t₀.1 - η) ^ 2 * D.radius j.1)) * ((1 / s) ^ 2) ^ k := by
        have ha : D.radius j.1 / (lam * dist z (D.center j.1) ^ 2) ≤
            1 / (lam * (t₀.1 - η) ^ 2 * D.radius j.1) := by
          have h1a : D.radius j.1 / (lam * dist z (D.center j.1) ^ 2) ≤
              D.radius j.1 / (lam * ((t₀.1 - η) * D.radius j.1) ^ 2) :=
            div_le_div_of_nonneg_left (D.radius_pos j.1).le
              (mul_pos hlam0 (sq_pos_of_pos hden_pos))
              (mul_le_mul_of_nonneg_left (by nlinarith) hlam0.le)
          have h2a : D.radius j.1 / (lam * ((t₀.1 - η) * D.radius j.1) ^ 2) =
              1 / (lam * (t₀.1 - η) ^ 2 * D.radius j.1) := by
            field_simp [(D.radius_pos j.1).ne', hlam0.ne', ht₀_sub_pos.ne']
          linarith
        have hb : (D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2 ≤ (1 / s) ^ 2 := by
          have h1b : D.radius j.1 / (lam * dist z (D.center j.1)) ≤ 1 / s := by
            have h1c : D.radius j.1 / (lam * dist z (D.center j.1)) ≤
                D.radius j.1 / (lam * ((t₀.1 - η) * D.radius j.1)) :=
              div_le_div_of_nonneg_left (D.radius_pos j.1).le
                (mul_pos hlam0 hden_pos) (mul_le_mul_of_nonneg_left hge hlam0.le)
            have h2c : D.radius j.1 / (lam * ((t₀.1 - η) * D.radius j.1)) = 1 / s := by
              dsimp [s]; field_simp [(D.radius_pos j.1).ne', hlam0.ne', ht₀_sub_pos.ne']
            linarith
          have hrj_pos := D.radius_pos j.1
          have hd_pos : 0 < dist z (D.center j.1) := lt_of_lt_of_le hden_pos hge
          have hnn : 0 ≤ D.radius j.1 / (lam * dist z (D.center j.1)) := by positivity
          nlinarith
        have hrj_pos := D.radius_pos j.1
        exact mul_le_mul ha (pow_le_pow_left₀ (sq_nonneg _) hb k) (pow_nonneg (sq_nonneg _) _) (by positivity)
      have h2 : (t.1 ^ ((k : ℝ) + 1 / 2) - t₀.1 ^ ((k : ℝ) + 1 / 2)) ^ 2 *
          ((1 / (lam * (t₀.1 - η) ^ 2 * D.radius j.1)) * ((1 / s) ^ 2) ^ k) =
          phiDiffSq t (j, k) := by
        have hs_pow : (s ^ ((k : ℝ) + 1 / 2)) ^ 2 = s * (s ^ 2) ^ k := by
          rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hs_pos.le]
          have hexp : ((k : ℝ) + 1 / 2) * (2 : ℕ) = ((1 + 2 * k : ℕ) : ℝ) := by push_cast; ring
          rw [hexp, Real.rpow_natCast, pow_add, pow_one, pow_mul]
        dsimp [phiDiffSq]
        rw [Real.div_rpow t.2.1.le hs_pos.le, Real.div_rpow t₀.2.1.le hs_pos.le,
          ← sub_div, div_pow (t.1 ^ ((k : ℝ) + 1 / 2) - t₀.1 ^ ((k : ℝ) + 1 / 2)), hs_pow]
        rw [one_div s, inv_pow, inv_pow]
        have hs_def : lam * (t₀.1 - η) ^ 2 * D.radius j.1 = s * ((t₀.1 - η) * D.radius j.1) := by
          dsimp [s]; ring
        rw [hs_def]
        field_simp [hs_pos.ne', ht₀_sub_pos.ne', (D.radius_pos j.1).ne']
      calc
        (t.1 ^ ((k : ℝ) + 1 / 2) - t₀.1 ^ ((k : ℝ) + 1 / 2)) ^ 2 *
            (D.radius j.1 / (lam * dist z (D.center j.1) ^ 2) *
              ((D.radius j.1 / (lam * dist z (D.center j.1))) ^ 2) ^ k)
          ≤ (t.1 ^ ((k : ℝ) + 1 / 2) - t₀.1 ^ ((k : ℝ) + 1 / 2)) ^ 2 *
              ((1 / (lam * (t₀.1 - η) ^ 2 * D.radius j.1)) * ((1 / s) ^ 2) ^ k) :=
            mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = phiDiffSq t (j, k) := h2
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  have htot_tend : Tendsto (fun t : Set.Ioc (0 : ℝ) 1 =>
      Real.sqrt (∑' p : DiskIdx n A, phiDiffSq t p) * ‖c t‖ + C_phi0 * ‖c t - c t₀‖)
      (𝓝 t₀) (𝓝 0) := by
    have h1 : Tendsto (fun t : Set.Ioc (0 : ℝ) 1 =>
        Real.sqrt (∑' p : DiskIdx n A, phiDiffSq t p) * ‖c t‖) (𝓝 t₀) (𝓝 0) := by
      simpa using hphiDiff_tend.mul ((hc.continuousAt (x := t₀)).tendsto.norm)
    have h2 : Tendsto (fun t : Set.Ioc (0 : ℝ) 1 => C_phi0 * ‖c t - c t₀‖) (𝓝 t₀) (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C_phi0)).mul (((hc.continuousAt (x := t₀)).tendsto.sub (tendsto_const_nhds (x := c t₀))).norm)
    simpa using h1.add h2
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.tendsto_nhds_nhds.mp htot_tend ε hε
  refine ⟨min δ₁ η, lt_min hδ₁_pos hη_pos, fun t ht z hz_ext => ?_⟩
  have ht_η : |t.1 - t₀.1| ≤ η := le_trans ht.le (min_le_right _ _)
  have ht_δ₁ : dist t t₀ < δ₁ := by
    change |t.1 - t₀.1| < δ₁
    exact lt_of_lt_of_le ht (min_le_left _ _)
  have hzt := hdom t ht_η z hz_ext
  have hz0 := hdom t₀ (by simp [hη_pos.le]) z hz_ext
  refine ⟨hzt, hz0, ?_⟩
  let φt := invScaledPhi_vec (scaleDiskFamily D t.1 t.2) A hlam0 hzt
  let φ0 := invScaledPhi_vec (scaleDiskFamily D t₀.1 t₀.2) A hlam0 hz0
  have hsplit : ⟪lp2Conj φt, c t⟫_ℂ - ⟪lp2Conj φ0, c t₀⟫_ℂ =
      ⟪lp2Conj (φt - φ0), c t⟫_ℂ + ⟪lp2Conj φ0, c t - c t₀⟫_ℂ := by
    rw [lp2Conj_sub, inner_sub_left, inner_sub_right]
    ring
  have hle : ‖⟪lp2Conj φt, c t⟫_ℂ - ⟪lp2Conj φ0, c t₀⟫_ℂ‖ ≤
      Real.sqrt (∑' p : DiskIdx n A, phiDiffSq t p) * ‖c t‖ + C_phi0 * ‖c t - c t₀‖ := by
    rw [hsplit]
    calc
      ‖⟪lp2Conj (φt - φ0), c t⟫_ℂ + ⟪lp2Conj φ0, c t - c t₀⟫_ℂ‖
        ≤ ‖⟪lp2Conj (φt - φ0), c t⟫_ℂ‖ + ‖⟪lp2Conj φ0, c t - c t₀⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖lp2Conj (φt - φ0)‖ * ‖c t‖ + ‖lp2Conj φ0‖ * ‖c t - c t₀‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = ‖φt - φ0‖ * ‖c t‖ + ‖φ0‖ * ‖c t - c t₀‖ := by rw [lp2Conj_norm, lp2Conj_norm]
      _ ≤ Real.sqrt (∑' p : DiskIdx n A, phiDiffSq t p) * ‖c t‖ + C_phi0 * ‖c t - c t₀‖ :=
          add_le_add
            (mul_le_mul_of_nonneg_right (hphi_vec_diff_le t ht_η z hz_ext) (norm_nonneg _))
            (mul_le_mul_of_nonneg_right (hphi0_le z hz_ext) (norm_nonneg _))
  have hlt := hδ₁ ht_δ₁
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))] at hlt
  exact lt_of_le_of_lt hle hlt

private lemma q_hl_uniform_tendsto {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (t₀ : Set.Ioc (0 : ℝ) 1) :
    let η : ℝ := ((lam - 1) / (lam + 3)) * t₀.1
    0 < η ∧ η < t₀.1 ∧ t₀.1 / lam < t₀.1 - η ∧
    ∀ ε > 0, ∃ δ > 0, ∀ t : Set.Ioc (0 : ℝ) 1, |t.1 - t₀.1| < δ →
      ∀ z : ℂ, (∀ j ∈ A, (t₀.1 - η) * D.radius j ≤ dist z (D.center j)) →
        ‖q_hl (scaleDiskFamily D t.1 t.2) A z -
         q_hl (scaleDiskFamily D t₀.1 t₀.2) A z‖ < ε := by
  have h := inner_invScaledPhi_uniform_tendsto D A hlam1
    (fun t => scaledKu_gn (scaleDiskFamily D t.1 t.2) A hlam1
      (scaleDiskFamily_lam_sep D (by linarith) hlam_sep t.1 t.2))
    (scaledKu_gn_scale_continuous D A hlam1 hlam_sep) t₀
  refine ⟨h.1, h.2.1, h.2.2.1, fun ε hε => ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := h.2.2.2 ε hε
  refine ⟨δ, hδ_pos, fun t ht z hz_ext => ?_⟩
  obtain ⟨hzt, hz0, hlt⟩ := hδ t ht z hz_ext
  have hdiff : q_hl (scaleDiskFamily D t.1 t.2) A z - q_hl (scaleDiskFamily D t₀.1 t₀.2) A z =
      (q_hl (scaleDiskFamily D t.1 t.2) A z - 1) - (q_hl (scaleDiskFamily D t₀.1 t₀.2) A z - 1) := by
    ring
  rw [hdiff,
    q_hl_sub_one_eq_inner_scaled (scaleDiskFamily D t.1 t.2) A hlam1
      (scaleDiskFamily_lam_sep D (by linarith) hlam_sep t.1 t.2) hzt,
    q_hl_sub_one_eq_inner_scaled (scaleDiskFamily D t₀.1 t₀.2) A hlam1
      (scaleDiskFamily_lam_sep D (by linarith) hlam_sep t₀.1 t₀.2) hz0]
  exact hlt

private lemma H_hl_uniform_tendsto {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (t₀ : Set.Ioc (0 : ℝ) 1) :
    let η : ℝ := ((lam - 1) / (lam + 3)) * t₀.1
    0 < η ∧ η < t₀.1 ∧ t₀.1 / lam < t₀.1 - η ∧
    ∀ ε > 0, ∃ δ > 0, ∀ t : Set.Ioc (0 : ℝ) 1, |t.1 - t₀.1| < δ →
      ∀ z : ℂ, (∀ j ∈ A, (t₀.1 - η) * D.radius j ≤ dist z (D.center j)) →
        ‖H_hl (scaleDiskFamily D t.1 t.2) A z -
         H_hl (scaleDiskFamily D t₀.1 t₀.2) A z‖ < ε := by
  have h := inner_invScaledPhi_uniform_tendsto D A hlam1
    (fun t => scaledU_gn (scaleDiskFamily D t.1 t.2) A hlam1
      (scaleDiskFamily_lam_sep D (by linarith) hlam_sep t.1 t.2))
    (scaledU_gn_scale_continuous D A hlam1 hlam_sep) t₀
  refine ⟨h.1, h.2.1, h.2.2.1, fun ε hε => ?_⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := h.2.2.2 ε hε
  refine ⟨δ, hδ_pos, fun t ht z hz_ext => ?_⟩
  obtain ⟨hzt, hz0, hlt⟩ := hδ t ht z hz_ext
  rw [H_hl_eq_inner_scaled (scaleDiskFamily D t.1 t.2) A hlam1
      (scaleDiskFamily_lam_sep D (by linarith) hlam_sep t.1 t.2) hzt,
    H_hl_eq_inner_scaled (scaleDiskFamily D t₀.1 t₀.2) A hlam1
      (scaleDiskFamily_lam_sep D (by linarith) hlam_sep t₀.1 t₀.2) hz0]
  exact hlt

end Continuity

/-!
## Section 4: Step 3 — Openness of the Nonvanishing Homotopy Set
-/

section Openness

/-- The homotopy set `S ⊆ (0, 1]` of scaling parameters where `q_hl D_t A` does not vanish
on `closure (D_t.unionSet A)ᶜ`. -/
private def homotopySet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Set (Set.Ioc (0 : ℝ) 1) :=
  { t | ∀ z ∈ closure ((scaleDiskFamily D t.1 t.2).unionSet A)ᶜ,
          q_hl (scaleDiskFamily D t.1 t.2) A z ≠ 0 }

private lemma isOpen_homotopySet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    IsOpen (homotopySet D A) := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hlam0 : 0 < lam := by linarith
  rw [Metric.isOpen_iff]
  intro t₀ ht₀
  let Dt₀ := scaleDiskFamily D t₀.1 t₀.2
  have hsep₀ := scaleDiskFamily_lam_sep D hlam0 hlam_sep t₀.1 t₀.2
  obtain ⟨hη_pos, hη_lt, hdiv_lt, hunif⟩ := q_hl_uniform_tendsto D A hlam1 hlam_sep t₀
  let η : ℝ := ((lam - 1) / (lam + 3)) * t₀.1
  have hinf : ∀ᶠ z : ℂ in cocompact ℂ, ‖q_hl Dt₀ A z - 1‖ < 1 / 2 :=
    (Metric.tendsto_nhds.mp (q_hl_tendsto_infty Dt₀ A) (1 / 2) (by norm_num)).mono fun z hz => by
      simpa [dist_eq_norm] using hz
  obtain ⟨R₀, hR₀⟩ := exists_norm_ge_of_eventually_cocompact hinf
  let R : ℝ := max R₀ 1
  have hR_ge : ∀ z : ℂ, R ≤ ‖z‖ → (1 / 2 : ℝ) ≤ ‖q_hl Dt₀ A z‖ := by
    intro z hz
    have hlt := hR₀ z (le_trans (le_max_left _ _) hz)
    have htri : ‖(1 : ℂ)‖ - ‖q_hl Dt₀ A z‖ ≤ ‖1 - q_hl Dt₀ A z‖ := norm_sub_norm_le _ _
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hEη_sub : ∀ z : ℂ, (∀ j ∈ A, (t₀.1 - η) * D.radius j ≤ dist z (D.center j)) →
      z ∈ scaledDomain Dt₀ A lam := by
    intro z hz
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq, Dt₀, scaleDiskFamily]
    intro j hj
    have h1 : t₀.1 * D.radius j / lam < (t₀.1 - η) * D.radius j := by
      rw [mul_div_right_comm]
      exact mul_lt_mul_of_pos_right hdiv_lt (D.radius_pos j)
    exact lt_of_lt_of_le h1 (hz j hj)
  have hex_η' : ∃ η' : ℝ, 0 < η' ∧ η' ≤ η ∧
      ∀ z ∈ closedBall (0 : ℂ) R,
        (∀ j ∈ A, (t₀.1 - η') * D.radius j ≤ dist z (D.center j)) →
        q_hl Dt₀ A z ≠ 0 := by
    by_contra hall
    push Not at hall
    have hseq : ∀ k : ℕ, ∃ z ∈ closedBall (0 : ℂ) R,
        (∀ j ∈ A, (t₀.1 - η / ((k : ℝ) + 1)) * D.radius j ≤ dist z (D.center j)) ∧
        q_hl Dt₀ A z = 0 := by
      intro k
      have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact hall (η / ((k : ℝ) + 1)) (div_pos hη_pos hk_pos) (div_le_self hη_pos.le hk_ge1)
    choose z_seq hz_ball hz_dist hz_zero using hseq
    obtain ⟨z_star, _hz_star_ball, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : ℂ) R).tendsto_subseq hz_ball
    have hz_star_cl : z_star ∈ closure (Dt₀.unionSet A)ᶜ := by
      rw [closure_compl_unionSet_eq]
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, Dt₀, scaleDiskFamily]
      intro j hj
      have hlim_lhs : Tendsto (fun k : ℕ =>
          (t₀.1 - η / (((φ k : ℕ) : ℝ) + 1)) * D.radius j) atTop (𝓝 (t₀.1 * D.radius j)) := by
        have hdiv : Tendsto (fun k : ℕ => η / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun k : ℕ => ((φ k : ℕ) : ℝ) + 1) atTop atTop :=
            (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
          simpa using tendsto_const_nhds.div_atTop h1
        simpa using (tendsto_const_nhds.sub hdiv).mul_const (D.radius j)
      have hlim_rhs : Tendsto (fun k : ℕ => dist (z_seq (φ k)) (D.center j))
          atTop (𝓝 (dist z_star (D.center j))) :=
        (continuous_id.dist continuous_const).continuousAt.tendsto.comp hφ_lim
      exact le_of_tendsto_of_tendsto hlim_lhs hlim_rhs
        (Eventually.of_forall fun k => hz_dist (φ k) j hj)
    have hq_cont_zstar : ContinuousAt (q_hl Dt₀ A) z_star :=
      ((q_hl_holomorphic_scaled Dt₀ A hlam1 hsep₀).continuousOn.continuousAt
        ((isOpen_scaledDomain Dt₀ A lam).mem_nhds
          (closure_compl_unionSet_subset_scaledDomain Dt₀ A hlam1 hz_star_cl)))
    have hq_lim : Tendsto (fun k : ℕ => q_hl Dt₀ A (z_seq (φ k))) atTop (𝓝 (q_hl Dt₀ A z_star)) :=
      hq_cont_zstar.tendsto.comp hφ_lim
    have hq_zero_lim : Tendsto (fun k : ℕ => q_hl Dt₀ A (z_seq (φ k))) atTop (𝓝 0) := by
      simp [hz_zero]
    have hq_zstar_zero : q_hl Dt₀ A z_star = 0 := tendsto_nhds_unique hq_lim hq_zero_lim
    exact ht₀ z_star hz_star_cl hq_zstar_zero
  obtain ⟨η', hη'_pos, hη'_le, hη'_ne⟩ := hex_η'
  let K : Set ℂ := closedBall (0 : ℂ) R ∩
    ⋂ j ∈ A, { z : ℂ | (t₀.1 - η') * D.radius j ≤ dist z (D.center j) }
  have hK_closed_inter : IsClosed (⋂ j ∈ A, { z : ℂ | (t₀.1 - η') * D.radius j ≤ dist z (D.center j) }) :=
    isClosed_biInter fun j _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) R).inter_right hK_closed_inter
  have hK_sub_dom : K ⊆ scaledDomain Dt₀ A lam := fun z hz => hEη_sub z fun j hj => by
    have h1 : (t₀.1 - η') * D.radius j ≤ dist z (D.center j) := by
      have hz2 := hz.2
      simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hz2
      exact hz2 j hj
    have h2 : (t₀.1 - η) * D.radius j ≤ (t₀.1 - η') * D.radius j :=
      mul_le_mul_of_nonneg_right (by linarith) (D.radius_pos j).le
    exact le_trans h2 h1
  have hm₁ : ∃ m₁ : ℝ, 0 < m₁ ∧ ∀ z ∈ K, m₁ ≤ ‖q_hl Dt₀ A z‖ := by
    by_cases hKne : K.Nonempty
    · have hcont : ContinuousOn (fun z => ‖q_hl Dt₀ A z‖) K :=
        ((q_hl_holomorphic_scaled Dt₀ A hlam1 hsep₀).continuousOn.mono hK_sub_dom).norm
      obtain ⟨zmin, hzmin_K, hzmin⟩ := hK_compact.exists_isMinOn hKne hcont
      have hne : q_hl Dt₀ A zmin ≠ 0 := hη'_ne zmin hzmin_K.1 fun j hj => by
        have hz2 := hzmin_K.2
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hz2
        exact hz2 j hj
      exact ⟨‖q_hl Dt₀ A zmin‖, norm_pos_iff.mpr hne, fun z hz => hzmin hz⟩
    · refine ⟨1, zero_lt_one, fun z hz => (hKne ⟨z, hz⟩).elim⟩
  obtain ⟨m₁, hm₁_pos, hm₁_le⟩ := hm₁
  let m : ℝ := min m₁ (1 / 2)
  have hm_pos : 0 < m := lt_min hm₁_pos (by norm_num)
  have hm_all : ∀ z : ℂ, (∀ j ∈ A, (t₀.1 - η') * D.radius j ≤ dist z (D.center j)) →
      m ≤ ‖q_hl Dt₀ A z‖ := by
    intro z hz
    by_cases hRle : ‖z‖ ≤ R
    · have hzK : z ∈ K := ⟨by simpa [mem_closedBall, dist_zero_right] using hRle, by
        simp only [Set.mem_iInter, Set.mem_ofPred_eq]; exact hz⟩
      exact le_trans (min_le_left _ _) (hm₁_le z hzK)
    · push Not at hRle
      exact le_trans (min_le_right _ _) (hR_ge z hRle.le)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif (m / 2) (half_pos hm_pos)
  refine ⟨min δ₁ η', lt_min hδ₁_pos hη'_pos, fun t ht => ?_⟩
  have htab : |t.1 - t₀.1| < min δ₁ η' := by
    have : dist t.1 t₀.1 < min δ₁ η' := ht
    rwa [Real.dist_eq] at this
  have ht_δ₁ : |t.1 - t₀.1| < δ₁ := lt_of_lt_of_le htab (min_le_left _ _)
  have ht_η' : |t.1 - t₀.1| < η' := lt_of_lt_of_le htab (min_le_right _ _)
  intro z hz
  have hz_ge_t : ∀ j ∈ A, t.1 * D.radius j ≤ dist z (D.center j) := by
    rw [closure_compl_unionSet_eq] at hz
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, scaleDiskFamily] at hz
    exact hz
  have hz_ge_η' : ∀ j ∈ A, (t₀.1 - η') * D.radius j ≤ dist z (D.center j) := fun j hj => by
    have h1 : t₀.1 - η' ≤ t.1 := by linarith [(abs_lt.mp ht_η').1]
    exact le_trans (mul_le_mul_of_nonneg_right h1 (D.radius_pos j).le) (hz_ge_t j hj)
  have hz_ge_η : ∀ j ∈ A, (t₀.1 - η) * D.radius j ≤ dist z (D.center j) := fun j hj =>
    le_trans (mul_le_mul_of_nonneg_right (by linarith) (D.radius_pos j).le) (hz_ge_η' j hj)
  have hm_z : m ≤ ‖q_hl Dt₀ A z‖ := hm_all z hz_ge_η'
  have hdiff_z : ‖q_hl (scaleDiskFamily D t.1 t.2) A z - q_hl Dt₀ A z‖ < m / 2 :=
    hδ₁ t ht_δ₁ z hz_ge_η
  have htri : ‖q_hl Dt₀ A z‖ - ‖q_hl (scaleDiskFamily D t.1 t.2) A z‖ ≤
      ‖q_hl Dt₀ A z - q_hl (scaleDiskFamily D t.1 t.2) A z‖ := norm_sub_norm_le _ _
  rw [norm_sub_rev] at htri
  have hpos_z : 0 < ‖q_hl (scaleDiskFamily D t.1 t.2) A z‖ := by linarith
  exact norm_pos_iff.mp hpos_z

end Openness

/-!
## Section 5: Step 4 — Closedness of the Nonvanishing Homotopy Set via Boundary Hopf Winding
-/

section Closedness

/-- Whenever `q_hl D A` does not vanish on `closure (D.unionSet A)ᶜ`, the quotient
`z ↦ H_hl D A z / q_hl D A z` is admissible for `D.unionSet A` with derivative `gamma_hl D A`
at `∞`. -/
private lemma isAdmissible_H_div_q_of_q_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hq_ne : ∀ z ∈ closure (D.unionSet A)ᶜ, q_hl D A z ≠ 0) :
    IsAdmissible (D.unionSet A) (fun z => H_hl D A z / q_hl D A z) (gamma_hl D A : ℂ) := by
  let f : ℂ → ℂ := fun z => H_hl D A z / q_hl D A z
  have hf_diff : DifferentiableOn ℂ f (D.unionSet A)ᶜ :=
    (H_hl_holomorphic D A).div (q_hl_holomorphic D A) (fun z hz => hq_ne z (subset_closure hz))
  have hf_tend_infty : Tendsto (fun z : ℂ => z * f z) (cocompact ℂ) (𝓝 (gamma_hl D A : ℂ)) := by
    have hmul : Tendsto (fun z : ℂ => (z * H_hl D A z) / q_hl D A z) (cocompact ℂ)
        (𝓝 ((gamma_hl D A : ℂ) / 1)) :=
      (H_hl_tendsto_infty D A).div (q_hl_tendsto_infty D A) one_ne_zero
    simpa only [div_one, f, mul_div_assoc] using hmul
  have hf_tend_zero : Tendsto f (cocompact ℂ) (𝓝 0) :=
    tendsto_zero_of_tendsto_mul_cocompact hf_tend_infty
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hH_cont_cl : ContinuousOn (H_hl D A) (closure (D.unionSet A)ᶜ) :=
    (H_hl_holomorphic_scaled D A hlam1 hlam_sep).continuousOn.mono
      (closure_compl_unionSet_subset_scaledDomain D A hlam1)
  have hq_cont_cl : ContinuousOn (q_hl D A) (closure (D.unionSet A)ᶜ) :=
    (q_hl_holomorphic_scaled D A hlam1 hlam_sep).continuousOn.mono
      (closure_compl_unionSet_subset_scaledDomain D A hlam1)
  have hf_cont_cl : ContinuousOn f (closure (D.unionSet A)ᶜ) :=
    hH_cont_cl.div hq_cont_cl hq_ne
  have hf_norm_le : ∀ z ∈ (D.unionSet A)ᶜ, ‖f z‖ ≤ 1 := by
    intro z hz
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have hev : ∀ᶠ w : ℂ in cocompact ℂ, ‖f w‖ < 1 + ε := by
      rw [Metric.tendsto_nhds] at hf_tend_zero
      filter_upwards [hf_tend_zero (1 + ε) (by linarith)] with w hw
      simpa [dist_zero_right] using hw
    obtain ⟨B, hB⟩ := exists_norm_ge_of_eventually_cocompact hev
    let M : ℝ := max (max B (‖z‖ + 1)) 1
    have hB_le : B ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    have hz_lt : ‖z‖ < M := by
      have := le_trans (le_max_right B (‖z‖ + 1)) (le_max_left _ 1)
      linarith
    let U : Set ℂ := ball (0 : ℂ) M \ D.unionSet A
    have hU_open : IsOpen U := isOpen_ball.sdiff (D.isCompact_unionSet A).isClosed
    have hU_bdd : Bornology.IsBounded U := isBounded_ball.subset sdiff_subset
    have hU_sub_compl : U ⊆ (D.unionSet A)ᶜ := fun w hw => hw.2
    have hclU_sub : closure U ⊆ closure (D.unionSet A)ᶜ := closure_mono hU_sub_compl
    have hf_diffCont : DiffContOnCl ℂ f U :=
      ⟨hf_diff.mono hU_sub_compl, hf_cont_cl.mono hclU_sub⟩
    have hz_mem_U : z ∈ U := ⟨by simpa [mem_ball, dist_zero_right] using hz_lt, hz⟩
    refine Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hf_diffCont ?_
      (subset_closure hz_mem_U)
    intro w hw
    have hw_cl : w ∈ closure U := hw.1
    have hw_notU : w ∉ U := by
      rw [frontier, hU_open.interior_eq] at hw
      exact hw.2
    by_cases hw_ball : w ∈ ball (0 : ℂ) M
    · have hw_union : w ∈ D.unionSet A := by
        by_contra hnot
        exact hw_notU ⟨hw_ball, hnot⟩
      simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_closedBall,
        exists_prop] at hw_union
      obtain ⟨j, hjA, hw_le⟩ := hw_union
      have hw_ge : D.radius j ≤ dist w (D.center j) := by
        have hw_cl_compl : w ∈ closure (D.unionSet A)ᶜ := hclU_sub hw_cl
        rw [closure_compl_unionSet_eq] at hw_cl_compl
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hw_cl_compl
        exact hw_cl_compl j hjA
      have hw_dist : dist w (D.center j) = D.radius j := le_antisymm hw_le hw_ge
      have hw_rad : w = radialPoint D j (Complex.arg (w - D.center j)) 0 := by
        have hnorm : ‖w - D.center j‖ = D.radius j := by rw [← dist_eq_norm, hw_dist]
        unfold radialPoint
        rw [add_zero, ← hnorm, Complex.norm_mul_exp_arg_mul_I (w - D.center j)]
        ring
      have hpsi : Psi_hl D A w = 0 := by
        rw [hw_rad]
        exact Psi_hl_boundary_zero D A hjA (Complex.arg (w - D.center j))
      rw [Psi_hl, sub_eq_zero] at hpsi
      have hnorm_eq : ‖H_hl D A w‖ = ‖q_hl D A w‖ := by
        nlinarith [norm_nonneg (H_hl D A w), norm_nonneg (q_hl D A w)]
      have hq_w_ne : ‖q_hl D A w‖ ≠ 0 := norm_ne_zero_iff.mpr (hq_ne w (hclU_sub hw_cl))
      have hfw : ‖f w‖ = 1 := by
        simp only [f, norm_div, hnorm_eq, div_self hq_w_ne]
      linarith
    · have hw_dist_ge : M ≤ ‖w‖ := by
        rw [mem_ball, dist_zero_right, not_lt] at hw_ball
        exact hw_ball
      exact (hB w (le_trans hB_le hw_dist_ge)).le
  exact ⟨hf_diff, hf_norm_le, hf_tend_infty⟩

private lemma norm_H_hl_le_norm_q_hl_of_q_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hq_ne : ∀ z ∈ closure (D.unionSet A)ᶜ, q_hl D A z ≠ 0) :
    ∀ z ∈ (D.unionSet A)ᶜ, ‖H_hl D A z‖ ≤ ‖q_hl D A z‖ := by
  have hadm := isAdmissible_H_div_q_of_q_ne_zero D A hq_ne
  intro z hz
  have hle := hadm.norm_le z hz
  have hq_pos : 0 < ‖q_hl D A z‖ := norm_pos_iff.mpr (hq_ne z (subset_closure hz))
  rw [norm_div, div_le_one hq_pos] at hle
  exact hle

/-- Strict maximum modulus inequality on `(D.unionSet A)ᶜ`: any holomorphic function bounded
by `1` on `(D.unionSet A)ᶜ` and vanishing at `∞` satisfies `‖f z‖ < 1` everywhere on
`(D.unionSet A)ᶜ`. -/
private lemma norm_lt_one_of_norm_le_one_tendsto_zero {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (D.unionSet A)ᶜ)
    (hf_le : ∀ z ∈ (D.unionSet A)ᶜ, ‖f z‖ ≤ 1)
    (hf_zero : Tendsto f (cocompact ℂ) (𝓝 0)) :
    ∀ z ∈ (D.unionSet A)ᶜ, ‖f z‖ < 1 := by
  intro z₀ hz₀
  by_contra hnot
  have hnorm1 : ‖f z₀‖ = 1 := le_antisymm (hf_le z₀ hz₀) (not_lt.mp hnot)
  have hmax : IsMaxOn (norm ∘ f) (D.unionSet A)ᶜ z₀ := fun z hz => by
    simp only [Function.comp_apply, hnorm1]
    exact hf_le z hz
  have heqOn := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (isConnected_compl_unionSet D A).isPreconnected
    (D.isCompact_unionSet A).isClosed.isOpen_compl hf_diff hz₀ hmax
  have hmem_cocompact : (D.unionSet A)ᶜ ∈ cocompact ℂ :=
    Filter.mem_cocompact.mpr ⟨D.unionSet A, D.isCompact_unionSet A, Subset.rfl⟩
  have hconst : Tendsto f (cocompact ℂ) (𝓝 (f z₀)) :=
    (tendsto_const_nhds (x := f z₀)).congr' (Filter.mem_of_superset hmem_cocompact fun z hz =>
      (heqOn hz).symm)
  have hf0 : f z₀ = 0 := tendsto_nhds_unique hconst hf_zero
  rw [hf0, norm_zero] at hnorm1
  norm_num at hnorm1

/-- Along `θ_k = θ + 1 / (k + 1)`, the boundary points `radialPoint D j θ_k 0` are pairwise
distinct, hence eventually avoid any finite set `S : Finset ℂ`. -/
private lemma eventually_radialPoint_notMem_finset {n : ℕ} (D : DiskFamily n)
    (j : Fin n) (θ : ℝ) (S : Finset ℂ) :
    ∀ᶠ k : ℕ in atTop, radialPoint D j (θ + Real.pi / ((k : ℝ) + 1)) 0 ∉ S := by
  have hinj : Function.Injective (fun k : ℕ => radialPoint D j (θ + Real.pi / ((k : ℝ) + 1)) 0) := by
    intro k₁ k₂ heq
    unfold radialPoint at heq
    simp only [add_zero] at heq
    have hr_ne : (D.radius j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.radius_pos j).ne'
    have hexp : Complex.exp (((θ + Real.pi / ((k₁ : ℝ) + 1) : ℝ) : ℂ) * I) =
        Complex.exp (((θ + Real.pi / ((k₂ : ℝ) + 1) : ℝ) : ℂ) * I) :=
      mul_left_cancel₀ hr_ne (add_left_cancel heq)
    have hdiv : Complex.exp (((Real.pi / ((k₁ : ℝ) + 1) - Real.pi / ((k₂ : ℝ) + 1) : ℝ) : ℂ) * I) = 1 := by
      have harg : (((Real.pi / ((k₁ : ℝ) + 1) - Real.pi / ((k₂ : ℝ) + 1) : ℝ) : ℂ) * I) =
          (((θ + Real.pi / ((k₁ : ℝ) + 1) : ℝ) : ℂ) * I) - (((θ + Real.pi / ((k₂ : ℝ) + 1) : ℝ) : ℂ) * I) := by
        push_cast; ring
      rw [harg, Complex.exp_sub, hexp, div_self (Complex.exp_ne_zero _)]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hdiv
    have hreal : Real.pi / ((k₁ : ℝ) + 1) - Real.pi / ((k₂ : ℝ) + 1) = (m : ℝ) * (2 * Real.pi) := by
      have h1 : (((Real.pi / ((k₁ : ℝ) + 1) - Real.pi / ((k₂ : ℝ) + 1) : ℝ) : ℂ)) =
          (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) := by
        apply mul_right_cancel₀ Complex.I_ne_zero
        calc
          ((Real.pi / ((k₁ : ℝ) + 1) - Real.pi / ((k₂ : ℝ) + 1) : ℝ) : ℂ) * I = ↑m * (2 * ↑Real.pi * I) := hm
          _ = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * I := by push_cast; ring
      exact Complex.ofReal_injective h1
    have h1_pos : (0 : ℝ) < Real.pi / ((k₁ : ℝ) + 1) := by positivity
    have h2_pos : (0 : ℝ) < Real.pi / ((k₂ : ℝ) + 1) := by positivity
    have h1_le : Real.pi / ((k₁ : ℝ) + 1) ≤ Real.pi := by
      exact div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k₁])
    have h2_le : Real.pi / ((k₂ : ℝ) + 1) ≤ Real.pi := by
      exact div_le_self Real.pi_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) k₂])
    have habs_lt : |(m : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
      rw [← hreal, abs_lt]
      have hpi := Real.pi_pos
      constructor <;> linarith
    have hm0 : m = 0 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)] at habs_lt
      have hm_lt1 : |(m : ℝ)| < 1 := by nlinarith [Real.pi_pos]
      have hm_int : |m| < 1 := by exact_mod_cast hm_lt1
      have hm_bounds := abs_lt.mp hm_int
      omega
    rw [hm0, Int.cast_zero, zero_mul, sub_eq_zero] at hreal
    have hden : ((k₁ : ℝ) + 1) = ((k₂ : ℝ) + 1) := by
      have hk1_ne : ((k₁ : ℝ) + 1) ≠ 0 := by positivity
      have hk2_ne : ((k₂ : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hk1_ne, hk2_ne] at hreal
      exact hreal.symm
    exact Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ))
  have hfin : ({ k : ℕ | radialPoint D j (θ + Real.pi / ((k : ℝ) + 1)) 0 ∈ S }).Finite :=
    S.finite_toSet.preimage hinj.injOn
  obtain ⟨N, hN⟩ := hfin.bddAbove
  refine Filter.eventually_atTop.mpr ⟨N + 1, fun k hk hmem => ?_⟩
  have hle : k ≤ N := hN hmem
  omega

/-- Exact boundary winding identity on circle `j ∈ A` for the factorization
`q_hl D A z = (∏ a ∈ Z, (z - a) ^ m a) * Q z` and quotient `H_hl D A z = f z * q_hl D A z`. -/
private lemma boundary_winding_identity_of_factorization {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) {U V : Set ℂ} (hV_open : IsOpen V)
    (hV_sup : closure (D.unionSet A)ᶜ ⊆ V) (hV_sub : V ⊆ U)
    {f Q : ℂ → ℂ} {Z : Finset ℂ} {m : ℂ → ℕ}
    (hf_an : AnalyticOnNhd ℂ f V) (hQ_an : AnalyticOnNhd ℂ Q U)
    (hQ_ne_cl : ∀ z ∈ closure (D.unionSet A)ᶜ, Q z ≠ 0)
    (hZ_cl : ∀ a ∈ Z, a ∈ closure (D.unionSet A)ᶜ)
    (hf_eq : ∀ z ∈ V, H_hl D A z = f z * q_hl D A z)
    (hq_fact : ∀ z ∈ U, q_hl D A z = (∏ a ∈ Z, (z - a) ^ m a) * Q z)
    {j : Fin n} (hj : j ∈ A)
    (hf_norm : ∀ ζ ∈ Metric.sphere (D.center j) (D.radius j), ‖f ζ‖ = 1) :
    let Z_j : Finset ℂ := @Finset.filter ℂ (fun a => a ∈ Metric.sphere (D.center j) (D.radius j))
      (Classical.decPred _) Z
    let M_j : ℕ := ∑ a ∈ Z_j, m a
    (0 : ℂ) = circleWinding f (D.center j) (D.radius j) +
      2 * circleWinding Q (D.center j) (D.radius j) + ((M_j + 1 : ℕ) : ℂ) := by
  classical
  intro Z_j M_j
  let c : ℂ := D.center j
  let r : ℝ := D.radius j
  have hr : 0 < r := D.radius_pos j
  have hrC_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsph_cl : Metric.sphere c r ⊆ closure (D.unionSet A)ᶜ :=
    sphere_subset_closure_compl_unionSet D hj
  have hsph_V : Metric.sphere c r ⊆ V := hsph_cl.trans hV_sup
  have hU_sub : closure (D.unionSet A)ᶜ ⊆ U := hV_sup.trans hV_sub
  let Z_other : Finset ℂ := Z \ Z_j
  have hZj_sub : Z_j ⊆ Z := Finset.filter_subset _ _
  have hZ_other_out : ∀ a ∈ Z_other, a ∉ Metric.closedBall c r := by
    intro a ha hmem
    have haZ : a ∈ Z := (Finset.mem_sdiff.mp ha).1
    have haNotZj : a ∉ Z_j := (Finset.mem_sdiff.mp ha).2
    have hcl : a ∈ closure (D.unionSet A)ᶜ := hZ_cl a haZ
    rw [closure_compl_unionSet_eq] at hcl
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hcl
    have hge : r ≤ dist a c := hcl j hj
    have hle : dist a c ≤ r := Metric.mem_closedBall.mp hmem
    exact haNotZj (Finset.mem_filter.mpr ⟨haZ, Metric.mem_sphere.mpr (le_antisymm hle hge)⟩)
  let θ_of : ℂ → ℝ := fun a => Complex.arg (a - c)
  have ha_polar : ∀ a ∈ Z_j, a = c + (r : ℂ) * Complex.exp ((θ_of a : ℂ) * I) := by
    intro a ha
    have hsph_a : a ∈ Metric.sphere c r := (Finset.mem_filter.mp ha).2
    have hnorm : ‖a - c‖ = r := by rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hsph_a
    dsimp [θ_of]
    rw [← hnorm, Complex.norm_mul_exp_arg_mul_I (a - c)]
    ring
  let const_j : ℂ := ∏ a ∈ Z_j, (-Complex.exp ((θ_of a : ℂ) * I)) ^ m a
  have hconst_ne : const_j ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ =>
      pow_ne_zero (m a) (neg_ne_zero.mpr (Complex.exp_ne_zero _))
  let F_j : ℂ → ℂ := fun z =>
    f z * ((Q z) ^ 2 * ((∏ a ∈ Z_other, (z - a) ^ (2 * m a)) *
      (const_j * ((z - c) / (r : ℂ)) ^ (M_j + 1))))
  have hf_diffV : DifferentiableOn ℂ f V := hf_an.differentiableOn
  have hQ_diffV : DifferentiableOn ℂ Q V := (hQ_an.differentiableOn).mono hV_sub
  have hQ2_diffV : DifferentiableOn ℂ (fun z => (Q z) ^ 2) V := hQ_diffV.pow 2
  have hOther_diffV : DifferentiableOn ℂ (fun z => ∏ a ∈ Z_other, (z - a) ^ (2 * m a)) V := by
    intro z _
    exact DifferentiableWithinAt.fun_finsetProd fun a _ =>
      ((differentiableWithinAt_id.sub (differentiableWithinAt_const a)).pow (2 * m a))
  have hQuot_diffV : DifferentiableOn ℂ (fun z => ((z - c) / (r : ℂ)) ^ (M_j + 1)) V :=
    ((differentiableOn_id.sub (differentiableOn_const c)).div_const (r : ℂ)).pow (M_j + 1)
  have hF_diffV : DifferentiableOn ℂ F_j V :=
    hf_diffV.mul (hQ2_diffV.mul (hOther_diffV.mul ((differentiableOn_const const_j).mul hQuot_diffV)))
  have hf_ne_sph : ∀ z ∈ Metric.sphere c r, f z ≠ 0 := fun z hz => by
    intro h0
    have h1 := hf_norm z hz
    rw [h0, norm_zero] at h1
    norm_num at h1
  have hQ_ne_sph : ∀ z ∈ Metric.sphere c r, Q z ≠ 0 := fun z hz => hQ_ne_cl z (hsph_cl hz)
  have hQ2_ne_sph : ∀ z ∈ Metric.sphere c r, (Q z) ^ 2 ≠ 0 :=
    fun z hz => pow_ne_zero 2 (hQ_ne_sph z hz)
  have hOther_ne_sph : ∀ z ∈ Metric.sphere c r, (∏ a ∈ Z_other, (z - a) ^ (2 * m a)) ≠ 0 :=
    fun z hz => Finset.prod_ne_zero_iff.mpr fun a ha =>
      pow_ne_zero (2 * m a) (sub_ne_zero.mpr fun hEq =>
        hZ_other_out a ha (hEq ▸ Metric.sphere_subset_closedBall hz))
  have hQuot_ne_sph : ∀ z ∈ Metric.sphere c r, ((z - c) / (r : ℂ)) ^ (M_j + 1) ≠ 0 :=
    fun z hz => pow_ne_zero _ (div_ne_zero (sub_ne_zero.mpr fun hEq => by
      rw [Metric.mem_sphere, hEq, dist_self] at hz; linarith) hrC_ne)
  have hF_ne_sph : ∀ z ∈ Metric.sphere c r, F_j z ≠ 0 := fun z hz =>
    mul_ne_zero (hf_ne_sph z hz) (mul_ne_zero (hQ2_ne_sph z hz)
      (mul_ne_zero (hOther_ne_sph z hz) (mul_ne_zero hconst_ne (hQuot_ne_sph z hz))))
  have halg : ∀ θ : ℝ,
      let ζ : ℂ := c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)
      let S_j : ℝ := ∏ a ∈ Z_j, (4 * r ^ 2 * Real.sin ((θ - θ_of a) / 2) ^ 2) ^ m a
      (S_j : ℂ) * F_j ζ = ((‖q_hl D A ζ‖ ^ 2 : ℝ) : ℂ) := by
    intro θ ζ S_j
    have hζ_rad : ζ = radialPoint D j θ 0 := by simp only [ζ, radialPoint, c, r, add_zero]
    have hζ_sph : ζ ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, dist_eq_norm]
      simp only [ζ, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hζ_cl : ζ ∈ closure (D.unionSet A)ᶜ := hsph_cl hζ_sph
    have hquot_ζ : (ζ - c) / (r : ℂ) = Complex.exp ((θ : ℂ) * I) := by
      simp only [ζ, add_sub_cancel_left]
      exact mul_div_cancel_left₀ _ hrC_ne
    have hfq : f ζ * (q_hl D A ζ) ^ 2 * ((ζ - c) / (r : ℂ)) =
        ((‖q_hl D A ζ‖ ^ 2 : ℝ) : ℂ) := by
      have hadj := H_hl_q_hl_boundary_adj D A hj θ
      rw [← hζ_rad] at hadj
      have hadj' : starRingEnd ℂ (H_hl D A ζ) = q_hl D A ζ * ((ζ - c) / (r : ℂ)) := by
        rw [hadj, hquot_ζ]
        have hI : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
        calc
          -Complex.I * q_hl D A ζ * (Complex.I * Complex.exp ((θ : ℂ) * I))
            = ((-Complex.I) * Complex.I) * (q_hl D A ζ * Complex.exp ((θ : ℂ) * I)) := by ring
          _ = q_hl D A ζ * Complex.exp ((θ : ℂ) * I) := by rw [hI, one_mul]
      have hpsi : Psi_hl D A ζ = 0 := by rw [hζ_rad]; exact Psi_hl_boundary_zero D A hj θ
      rw [Psi_hl, sub_eq_zero] at hpsi
      have hmul_conj : H_hl D A ζ * starRingEnd ℂ (H_hl D A ζ) =
          ((‖H_hl D A ζ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hH_eq : H_hl D A ζ = f ζ * q_hl D A ζ := hf_eq ζ (hV_sup hζ_cl)
      calc
        f ζ * (q_hl D A ζ) ^ 2 * ((ζ - c) / (r : ℂ))
          = (f ζ * q_hl D A ζ) * (q_hl D A ζ * ((ζ - c) / (r : ℂ))) := by ring
        _ = H_hl D A ζ * starRingEnd ℂ (H_hl D A ζ) := by rw [← hH_eq, ← hadj']
        _ = ((‖H_hl D A ζ‖ ^ 2 : ℝ) : ℂ) := hmul_conj
        _ = ((‖q_hl D A ζ‖ ^ 2 : ℝ) : ℂ) := by rw [hpsi]
    have hq_sq : (q_hl D A ζ) ^ 2 =
        (S_j : ℂ) * const_j * ((ζ - c) / (r : ℂ)) ^ M_j *
          (∏ a ∈ Z_other, (ζ - a) ^ (2 * m a)) * (Q ζ) ^ 2 := by
      rw [hq_fact ζ (hU_sub hζ_cl), mul_pow]
      have hsplit : (∏ a ∈ Z, (ζ - a) ^ m a) =
          (∏ a ∈ Z_j, (ζ - a) ^ m a) * (∏ a ∈ Z_other, (ζ - a) ^ m a) :=
        (Finset.prod_sdiff hZj_sub).symm.trans (mul_comm _ _)
      rw [hsplit, mul_pow]
      have hother_sq : (∏ a ∈ Z_other, (ζ - a) ^ m a) ^ 2 =
          ∏ a ∈ Z_other, (ζ - a) ^ (2 * m a) := by
        rw [← Finset.prod_pow]
        refine Finset.prod_congr rfl fun a _ => ?_
        rw [← pow_mul, mul_comm]
      have hZj_sq : (∏ a ∈ Z_j, (ζ - a) ^ m a) ^ 2 =
          (S_j : ℂ) * const_j * ((ζ - c) / (r : ℂ)) ^ M_j := by
        have h1 : (∏ a ∈ Z_j, (ζ - a) ^ m a) ^ 2 = ∏ a ∈ Z_j, ((ζ - a) ^ 2) ^ m a := by
          rw [← Finset.prod_pow]
          refine Finset.prod_congr rfl fun a _ => ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
        rw [h1]
        have h2 : (∏ a ∈ Z_j, ((ζ - a) ^ 2) ^ m a) =
            ∏ a ∈ Z_j, (((4 * r ^ 2 * Real.sin ((θ - θ_of a) / 2) ^ 2 : ℝ) : ℂ) ^ m a *
              (-Complex.exp ((θ_of a : ℂ) * I)) ^ m a * ((ζ - c) / (r : ℂ)) ^ m a) := by
          refine Finset.prod_congr rfl fun a ha => ?_
          have hid := circle_sub_sq_identity c hr θ (θ_of a)
          dsimp only at hid
          rw [← ha_polar a ha] at hid
          change ((ζ - a) ^ 2) ^ m a = _
          rw [hid, mul_pow, mul_pow]
        rw [h2, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hS_cast : (S_j : ℂ) =
            ∏ a ∈ Z_j, ((4 * r ^ 2 * Real.sin ((θ - θ_of a) / 2) ^ 2 : ℝ) : ℂ) ^ m a := by
          dsimp [S_j]; push_cast; rfl
        rw [hS_cast]
      rw [hother_sq, hZj_sq]
    rw [← hfq, hq_sq]
    dsimp [F_j]
    rw [pow_succ]
    ring
  have hF_pos : ∀ θ : ℝ,
      0 < (F_j (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I))).re ∧
      (F_j (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I))).im = 0 := by
    have hpos_avoid : ∀ θ : ℝ,
        c + (r : ℂ) * Complex.exp ((θ : ℂ) * I) ∉ Z_j →
        0 < (F_j (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I))).re ∧
        (F_j (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I))).im = 0 := by
      intro θ hnot
      let ζ : ℂ := c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)
      have hnot' : ζ ∉ Z_j := hnot
      let S_j : ℝ := ∏ a ∈ Z_j, (4 * r ^ 2 * Real.sin ((θ - θ_of a) / 2) ^ 2) ^ m a
      have hζ_sph : ζ ∈ Metric.sphere c r := by
        rw [Metric.mem_sphere, dist_eq_norm]
        simp only [ζ, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hζ_cl : ζ ∈ closure (D.unionSet A)ᶜ := hsph_cl hζ_sph
      have hS_pos : 0 < S_j := by
        refine Finset.prod_pos fun a ha => pow_pos ?_ (m a)
        have hne_a : ζ ≠ a := fun hEq => hnot' (hEq ▸ ha)
        have hid := circle_sub_sq_identity c hr θ (θ_of a)
        dsimp only at hid
        rw [← ha_polar a ha] at hid
        have hsq_ne : (ζ - a) ^ 2 ≠ 0 := pow_ne_zero 2 (sub_ne_zero.mpr hne_a)
        have hreal_ne : (4 * r ^ 2 * Real.sin ((θ - θ_of a) / 2) ^ 2 : ℝ) ≠ 0 := by
          intro h0
          apply hsq_ne
          rw [hid, h0, Complex.ofReal_zero, zero_mul, zero_mul]
        have hreal_nn : 0 ≤ 4 * r ^ 2 * Real.sin ((θ - θ_of a) / 2) ^ 2 := by positivity
        exact lt_of_le_of_ne hreal_nn hreal_ne.symm
      have hq_ne_ζ : q_hl D A ζ ≠ 0 := by
        rw [hq_fact ζ (hU_sub hζ_cl)]
        refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a ha => ?_) (hQ_ne_cl ζ hζ_cl)
        refine pow_ne_zero (m a) (sub_ne_zero.mpr fun hEq => ?_)
        by_cases haZj : a ∈ Z_j
        · exact hnot' (hEq ▸ haZj)
        · exact hZ_other_out a (Finset.mem_sdiff.mpr ⟨ha, haZj⟩)
            (hEq ▸ Metric.sphere_subset_closedBall hζ_sph)
      have hq_norm_pos : 0 < ‖q_hl D A ζ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hq_ne_ζ)
      have heq_alg := halg θ
      have hF_eq : F_j ζ = (((‖q_hl D A ζ‖ ^ 2 / S_j : ℝ)) : ℂ) := by
        have hS_neC : (S_j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
        apply mul_left_cancel₀ hS_neC
        rw [heq_alg, ← Complex.ofReal_mul, mul_div_cancel₀ _ hS_pos.ne']
      change 0 < (F_j ζ).re ∧ (F_j ζ).im = 0
      rw [hF_eq, Complex.ofReal_re, Complex.ofReal_im]
      exact ⟨div_pos hq_norm_pos hS_pos, rfl⟩
    intro θ
    let ζ : ℂ := c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)
    have hζ_sph : ζ ∈ Metric.sphere c r := by
      rw [Metric.mem_sphere, dist_eq_norm]
      simp only [ζ, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr.le, Complex.norm_exp_ofReal_mul_I, mul_one]
    have hseq_tend : Tendsto (fun k : ℕ => radialPoint D j (θ + Real.pi / ((k : ℝ) + 1)) 0)
        atTop (𝓝 ζ) := by
      have hζ_rad : ζ = radialPoint D j θ 0 := by simp [ζ, radialPoint, c, r]
      rw [hζ_rad]
      have hθ_tend : Tendsto (fun k : ℕ => θ + Real.pi / ((k : ℝ) + 1)) atTop (𝓝 (θ + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at hθ_tend
      have hrad_cont : Continuous (fun φ : ℝ => radialPoint D j φ 0) := by
        unfold radialPoint
        exact continuous_const.add (continuous_const.mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal).mul continuous_const)))
      exact (hrad_cont.tendsto θ).comp hθ_tend
    have hF_cont_ζ : ContinuousAt F_j ζ :=
      (hF_diffV.continuousOn.continuousAt (hV_open.mem_nhds (hsph_V hζ_sph)))
    have hF_lim : Tendsto (fun k : ℕ => F_j (radialPoint D j (θ + Real.pi / ((k : ℝ) + 1)) 0))
        atTop (𝓝 (F_j ζ)) := hF_cont_ζ.tendsto.comp hseq_tend
    have hre_nn : 0 ≤ (F_j ζ).re := by
      refine ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hF_lim) ?_
      filter_upwards [eventually_radialPoint_notMem_finset D j θ Z_j] with k hk
      have hp := hpos_avoid (θ + Real.pi / ((k : ℝ) + 1)) (by simpa [radialPoint, c, r] using hk)
      simpa [radialPoint, c, r] using hp.1.le
    have him_eq : (F_j ζ).im = 0 := by
      have him_lim : Tendsto (fun k : ℕ => (F_j (radialPoint D j (θ + Real.pi / ((k : ℝ) + 1)) 0)).im)
          atTop (𝓝 (F_j ζ).im) := Complex.continuous_im.continuousAt.tendsto.comp hF_lim
      have him_zero : Tendsto (fun k : ℕ => (F_j (radialPoint D j (θ + Real.pi / ((k : ℝ) + 1)) 0)).im)
          atTop (𝓝 0) := by
        refine (tendsto_const_nhds (x := (0 : ℝ))).congr' ?_
        filter_upwards [eventually_radialPoint_notMem_finset D j θ Z_j] with k hk
        have hp := hpos_avoid (θ + Real.pi / ((k : ℝ) + 1)) (by simpa [radialPoint, c, r] using hk)
        simpa [radialPoint, c, r] using hp.2.symm
      exact tendsto_nhds_unique him_lim him_zero
    have hre_ne : (F_j ζ).re ≠ 0 := by
      intro h0
      apply hF_ne_sph ζ hζ_sph
      exact Complex.ext h0 him_eq
    exact ⟨lt_of_le_of_ne hre_nn hre_ne.symm, him_eq⟩
  have hF_wind0 : circleWinding F_j c r = 0 :=
    circleWinding_of_pos_real hr hV_open hsph_V hF_diffV hF_pos
  have hsub_diffV : ∀ b : ℂ, DifferentiableOn ℂ (fun z : ℂ => z - b) V :=
    fun b => differentiableOn_id.sub (differentiableOn_const b)
  have hdiv_diffV : DifferentiableOn ℂ (fun z : ℂ => (z - c) / (r : ℂ)) V :=
    (hsub_diffV c).div_const (r : ℂ)
  have hOther_wind0 : circleWinding (fun z => ∏ a ∈ Z_other, (z - a) ^ (2 * m a)) c r = 0 := by
    rw [circleWinding_finset_prod Z_other (fun a z => (z - a) ^ (2 * m a)) hr.le hV_open hsph_V
      (fun a _ => (hsub_diffV a).pow (2 * m a))
      (fun a ha z hz => pow_ne_zero _ (sub_ne_zero.mpr fun hEq =>
        hZ_other_out a ha (hEq ▸ Metric.sphere_subset_closedBall hz)))]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [circleWinding_pow hr.le hV_open hsph_V (hsub_diffV a)
      (fun z hz => sub_ne_zero.mpr fun hEq =>
        hZ_other_out a ha (hEq ▸ Metric.sphere_subset_closedBall hz)) (2 * m a),
      circleWinding_sub_outside hr (hZ_other_out a ha), mul_zero]
  have hQuot_wind : circleWinding (fun z => ((z - c) / (r : ℂ)) ^ (M_j + 1)) c r =
      ((M_j + 1 : ℕ) : ℂ) := by
    rw [circleWinding_pow hr.le hV_open hsph_V hdiv_diffV
      (fun z hz => div_ne_zero (sub_ne_zero.mpr fun hEq => by
        rw [Metric.mem_sphere, hEq, dist_self] at hz; linarith) hrC_ne) (M_j + 1),
      circleWinding_div hr.le hV_open hsph_V (hsub_diffV c) (differentiableOn_const (r : ℂ))
        (fun z hz => sub_ne_zero.mpr fun hEq => by
          rw [Metric.mem_sphere, hEq, dist_self] at hz; linarith)
        (fun _ _ => hrC_ne),
      circleWinding_sub_center c hr, circleWinding_const, sub_zero, mul_one]
  have hF_expand : circleWinding F_j c r =
      circleWinding f c r + 2 * circleWinding Q c r + ((M_j + 1 : ℕ) : ℂ) := by
    have h4_diff : DifferentiableOn ℂ (fun z => const_j * ((z - c) / (r : ℂ)) ^ (M_j + 1)) V :=
      (differentiableOn_const const_j).mul hQuot_diffV
    have h3_diff : DifferentiableOn ℂ (fun z => (∏ a ∈ Z_other, (z - a) ^ (2 * m a)) *
        (const_j * ((z - c) / (r : ℂ)) ^ (M_j + 1))) V :=
      hOther_diffV.mul h4_diff
    have h2_diff : DifferentiableOn ℂ (fun z => (Q z) ^ 2 * ((∏ a ∈ Z_other, (z - a) ^ (2 * m a)) *
        (const_j * ((z - c) / (r : ℂ)) ^ (M_j + 1)))) V :=
      hQ2_diffV.mul h3_diff
    have h1 := circleWinding_mul hr.le hV_open hsph_V hf_diffV h2_diff hf_ne_sph
      (fun z hz => mul_ne_zero (hQ2_ne_sph z hz)
        (mul_ne_zero (hOther_ne_sph z hz) (mul_ne_zero hconst_ne (hQuot_ne_sph z hz))))
    have h2 := circleWinding_mul hr.le hV_open hsph_V hQ2_diffV h3_diff hQ2_ne_sph
      (fun z hz => mul_ne_zero (hOther_ne_sph z hz) (mul_ne_zero hconst_ne (hQuot_ne_sph z hz)))
    have h3 := circleWinding_mul hr.le hV_open hsph_V hOther_diffV h4_diff hOther_ne_sph
      (fun z hz => mul_ne_zero hconst_ne (hQuot_ne_sph z hz))
    have h4 := circleWinding_mul hr.le hV_open hsph_V
      (differentiableOn_const const_j) hQuot_diffV (fun _ _ => hconst_ne) hQuot_ne_sph
    have hQ2_wind : circleWinding (fun z => (Q z) ^ 2) c r = 2 * circleWinding Q c r := by
      simpa using circleWinding_pow hr.le hV_open hsph_V hQ_diffV hQ_ne_sph 2
    change circleWinding (fun z => f z * ((Q z) ^ 2 * ((∏ a ∈ Z_other, (z - a) ^ (2 * m a)) *
      (const_j * ((z - c) / (r : ℂ)) ^ (M_j + 1))))) c r = _
    rw [h1, h2, h3, h4, hQ2_wind, hOther_wind0, circleWinding_const, hQuot_wind]
    ring
  rw [← hF_wind0, hF_expand]

/-- Closedness of the homotopy set `homotopySet D A` in `Set.Ioc (0 : ℝ) 1`. -/
private lemma isClosed_homotopySet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    IsClosed (homotopySet D A) := by
  classical
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hlam0 : 0 < lam := by linarith
  refine isSeqClosed_iff_isClosed.mp ?_
  intro t_seq t_star ht_mem ht_lim
  let D_star := scaleDiskFamily D t_star.1 t_star.2
  have hsep_star := scaleDiskFamily_lam_sep D hlam0 hlam_sep t_star.1 t_star.2
  -- Step 4a: ‖H_hl D_star A z‖ ≤ ‖q_hl D_star A z‖ for all z ∈ (D_star.unionSet A)ᶜ
  have hnorm_le : ∀ z ∈ (D_star.unionSet A)ᶜ, ‖H_hl D_star A z‖ ≤ ‖q_hl D_star A z‖ := by
    intro z hz
    have hz_gt : ∀ j ∈ A, t_star.1 * D.radius j < dist z (D.center j) := by
      intro j hj
      by_contra hle
      push Not at hle
      exact hz (Set.mem_biUnion hj (mem_closedBall.mpr hle))
    have hmem_ev : ∀ᶠ k : ℕ in atTop,
        z ∈ ((scaleDiskFamily D (t_seq k).1 (t_seq k).2).unionSet A)ᶜ := by
      have hall : ∀ j ∈ A, ∀ᶠ k : ℕ in atTop,
          (t_seq k).1 * D.radius j < dist z (D.center j) := fun j hj => by
        have ht1 : Tendsto (fun k : ℕ => (t_seq k).1 * D.radius j) atTop
            (𝓝 (t_star.1 * D.radius j)) :=
          ((continuous_subtype_val.tendsto t_star).comp ht_lim).mul_const (D.radius j)
        exact ht1.eventually (Iio_mem_nhds (hz_gt j hj))
      have hfin : ∀ᶠ k : ℕ in atTop, ∀ j ∈ A,
          (t_seq k).1 * D.radius j < dist z (D.center j) :=
        (Filter.eventually_all_finset A).mpr hall
      filter_upwards [hfin] with k hk hz_in
      simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_closedBall,
        exists_prop, scaleDiskFamily] at hz_in
      obtain ⟨j, hjA, hle⟩ := hz_in
      linarith [hk j hjA]
    have hq_unif := q_hl_uniform_tendsto D A hlam1 hlam_sep t_star
    have hH_unif := H_hl_uniform_tendsto D A hlam1 hlam_sep t_star
    let η : ℝ := ((lam - 1) / (lam + 3)) * t_star.1
    have hz_ext : ∀ j ∈ A, (t_star.1 - η) * D.radius j ≤ dist z (D.center j) := fun j hj => by
      have h1 : (t_star.1 - η) * D.radius j ≤ t_star.1 * D.radius j :=
        mul_le_mul_of_nonneg_right (by linarith [hq_unif.1]) (D.radius_pos j).le
      exact le_trans h1 (hz_gt j hj).le
    have hH_lim : Tendsto (fun k : ℕ => H_hl (scaleDiskFamily D (t_seq k).1 (t_seq k).2) A z)
        atTop (𝓝 (H_hl D_star A z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := hH_unif.2.2.2 ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht_lim δ hδ_pos
      refine ⟨N, fun k hk => ?_⟩
      have hdist : |(t_seq k).1 - t_star.1| < δ := by
        have := hN k hk
        change dist (t_seq k).1 t_star.1 < δ at this
        rwa [Real.dist_eq] at this
      rw [dist_eq_norm]
      exact hδ (t_seq k) hdist z hz_ext
    have hq_lim : Tendsto (fun k : ℕ => q_hl (scaleDiskFamily D (t_seq k).1 (t_seq k).2) A z)
        atTop (𝓝 (q_hl D_star A z)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨δ, hδ_pos, hδ⟩ := hq_unif.2.2.2 ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht_lim δ hδ_pos
      refine ⟨N, fun k hk => ?_⟩
      have hdist : |(t_seq k).1 - t_star.1| < δ := by
        have := hN k hk
        change dist (t_seq k).1 t_star.1 < δ at this
        rwa [Real.dist_eq] at this
      rw [dist_eq_norm]
      exact hδ (t_seq k) hdist z hz_ext
    refine le_of_tendsto_of_tendsto hH_lim.norm hq_lim.norm ?_
    filter_upwards [hmem_ev] with k hk
    exact norm_H_hl_le_norm_q_hl_of_q_ne_zero _ A (ht_mem k) z hk
  -- Step 4b: Analytic quotient f_star on open V ⊇ closure (D_star.unionSet A)ᶜ
  let U : Set ℂ := scaledDomain D_star A lam
  have hU_open : IsOpen U := isOpen_scaledDomain D_star A lam
  have hU_conn : IsPreconnected U := (isConnected_scaledDomain D_star A hlam1.le).isPreconnected
  have hU_sub : closure (D_star.unionSet A)ᶜ ⊆ U :=
    closure_compl_unionSet_subset_scaledDomain D_star A hlam1
  have hH_an : AnalyticOnNhd ℂ (H_hl D_star A) U :=
    (H_hl_holomorphic_scaled D_star A hlam1 hsep_star).analyticOnNhd hU_open
  have hq_an : AnalyticOnNhd ℂ (q_hl D_star A) U :=
    (q_hl_holomorphic_scaled D_star A hlam1 hsep_star).analyticOnNhd hU_open
  have hq_ev_ne : ∀ᶠ z : ℂ in cocompact ℂ, q_hl D_star A z ≠ 0 := by
    filter_upwards [Metric.tendsto_nhds.mp (q_hl_tendsto_infty D_star A) (1 / 2) (by norm_num)] with z hz h0
    rw [h0, dist_zero_left, norm_one] at hz
    norm_num at hz
  have hcompl_ev : ∀ᶠ z : ℂ in cocompact ℂ, z ∈ (D_star.unionSet A)ᶜ :=
    Filter.mem_cocompact.mpr ⟨D_star.unionSet A, D_star.isCompact_unionSet A, Subset.rfl⟩
  have hq_nontriv : ∃ z₀ ∈ U, q_hl D_star A z₀ ≠ 0 := by
    obtain ⟨B, hB⟩ := exists_norm_ge_of_eventually_cocompact (hq_ev_ne.and hcompl_ev)
    let z₀ : ℂ := ((max B 1 : ℝ) : ℂ)
    have hnorm_z0 : B ≤ ‖z₀‖ := by
      simp only [z₀, Complex.norm_real, Real.norm_of_nonneg (le_trans zero_le_one (le_max_right _ _))]
      exact le_max_left _ _
    obtain ⟨hne, hmem⟩ := hB z₀ hnorm_z0
    exact ⟨z₀, hU_sub (subset_closure hmem), hne⟩
  obtain ⟨f_star, V, hV_open, hV_sup, hV_sub, hf_an, hf_eq, hf_le⟩ :=
    exists_analytic_quotient_of_norm_le D_star A hU_open hU_conn hU_sub hH_an hq_an hq_nontriv hnorm_le
  have hf_zero : Tendsto f_star (cocompact ℂ) (𝓝 0) := by
    have hdiv : Tendsto (fun z : ℂ => H_hl D_star A z / q_hl D_star A z) (cocompact ℂ) (𝓝 (0 / 1)) :=
      (tendsto_zero_of_tendsto_mul_cocompact (H_hl_tendsto_infty D_star A)).div
        (q_hl_tendsto_infty D_star A) one_ne_zero
    rw [zero_div] at hdiv
    refine hdiv.congr' ?_
    filter_upwards [hq_ev_ne, hcompl_ev] with z hqne hmem
    have hEq := hf_eq z (hV_sup (subset_closure hmem))
    rw [hEq, mul_div_cancel_right₀ _ hqne]
  have hf_lt_one : ∀ z ∈ (D_star.unionSet A)ᶜ, ‖f_star z‖ < 1 :=
    norm_lt_one_of_norm_le_one_tendsto_zero D_star A
      (hf_an.differentiableOn.mono (subset_closure.trans hV_sup)) hf_le hf_zero
  -- Step 4d: Factor all zeros of q_hl D_star A in closure (D_star.unionSet A)ᶜ
  obtain ⟨R₀, hR₀⟩ := exists_norm_ge_of_eventually_cocompact hq_ev_ne
  let R : ℝ := max R₀ 1
  have hR_ne : ∀ z : ℂ, R ≤ ‖z‖ → q_hl D_star A z ≠ 0 :=
    fun z hz => hR₀ z (le_trans (le_max_left _ _) hz)
  let K : Set ℂ := closure (D_star.unionSet A)ᶜ ∩ closedBall (0 : ℂ) R
  have hK_compact : IsCompact K := (isCompact_closedBall (0 : ℂ) R).inter_left isClosed_closure
  have hKU : K ⊆ U := Set.inter_subset_left.trans hU_sub
  obtain ⟨Z, m, Q, hZ_mem, hQ_an, hQ_ne_K, hq_fact⟩ :=
    analytic_zero_factorization_of_isPreconnected hU_open hU_conn hK_compact hKU hq_an hq_nontriv
  have hQ_ne_cl : ∀ z ∈ closure (D_star.unionSet A)ᶜ, Q z ≠ 0 := by
    intro z hz
    by_cases hle : ‖z‖ ≤ R
    · exact hQ_ne_K z ⟨hz, by simpa [mem_closedBall, dist_zero_right] using hle⟩
    · push Not at hle
      have hne := hR_ne z hle.le
      rw [hq_fact z (hU_sub hz)] at hne
      exact right_ne_zero_of_mul hne
  let Z_bdry : Fin n → Finset ℂ := fun j =>
    @Finset.filter ℂ (fun a => a ∈ Metric.sphere (D_star.center j) (D_star.radius j))
      (Classical.decPred _) Z
  let Z_int : Finset ℂ := Z.filter (fun a => a ∈ (D_star.unionSet A)ᶜ)
  let M_j : Fin n → ℕ := fun j => ∑ a ∈ Z_bdry j, m a
  let M_bdry : ℕ := ∑ j ∈ A, M_j j
  let Z_Ω : ℕ := ∑ a ∈ Z_int, m a
  let N : ℕ := ∑ a ∈ Z, m a
  have hZ_bdry_disj : Set.PairwiseDisjoint (A : Set (Fin n)) Z_bdry := by
    intro i hi j hj hij
    change Disjoint (Z_bdry i) (Z_bdry j)
    rw [Finset.disjoint_left]
    intro a hai haj
    simp only [Z_bdry, Finset.mem_filter, Metric.mem_sphere] at hai haj
    have htri : dist (D_star.center i) (D_star.center j) ≤
        dist (D_star.center i) a + dist a (D_star.center j) := dist_triangle _ _ _
    rw [dist_comm (D_star.center i) a, hai.2, haj.2] at htri
    linarith [D_star.disjoint i j hij]
  have hZ_biUnion_disj : Disjoint (A.biUnion Z_bdry) Z_int := by
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [Finset.mem_biUnion, Z_bdry, Z_int, Finset.mem_filter, Metric.mem_sphere] at ha1 ha2
    obtain ⟨j, hjA, _, hdist⟩ := ha1
    exact ha2.2 (Set.mem_biUnion hjA (mem_closedBall.mpr hdist.le))
  have hZ_part : Z = A.biUnion Z_bdry ∪ Z_int := by
    ext a
    simp only [Finset.mem_union, Finset.mem_biUnion, Z_bdry, Z_int, Finset.mem_filter]
    constructor
    · intro ha
      by_cases hcompl : a ∈ (D_star.unionSet A)ᶜ
      · exact Or.inr ⟨ha, hcompl⟩
      · left
        have hin : a ∈ D_star.unionSet A := not_not.mp hcompl
        simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_closedBall,
          exists_prop] at hin
        obtain ⟨j, hjA, hle⟩ := hin
        have hcl : a ∈ closure (D_star.unionSet A)ᶜ := (hZ_mem a ha).1.1
        rw [closure_compl_unionSet_eq] at hcl
        simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hcl
        exact ⟨j, hjA, ha, Metric.mem_sphere.mpr (le_antisymm hle (hcl j hjA))⟩
    · rintro (⟨_, _, ha, _⟩ | ⟨ha, _⟩) <;> exact ha
  have hN_eq : N = M_bdry + Z_Ω := by
    dsimp [N, M_bdry, M_j, Z_Ω]
    rw [hZ_part, Finset.sum_union hZ_biUnion_disj, Finset.sum_biUnion hZ_bdry_disj]
  have hQ_tend : Tendsto (fun z : ℂ => z ^ N * Q z) (cocompact ℂ) (𝓝 1) := by
    have hprod_tend : Tendsto (fun z : ℂ => ∏ a ∈ Z, ((z - a) / z) ^ m a)
        (cocompact ℂ) (𝓝 (∏ a ∈ Z, (1 : ℂ) ^ m a)) := by
      refine tendsto_finsetProd Z fun a _ => ?_
      have hsub : Tendsto (fun z : ℂ => (1 : ℂ) - a * z⁻¹) (cocompact ℂ) (𝓝 (1 - a * 0)) :=
        tendsto_const_nhds.sub ((tendsto_const_nhds (x := a)).mul tendsto_inv_cocompact)
      simp only [mul_zero, sub_zero] at hsub
      have hquot : Tendsto (fun z : ℂ => (z - a) / z) (cocompact ℂ) (𝓝 1) := by
        refine hsub.congr' ?_
        filter_upwards [eventually_norm_ge_cocompact 1] with z hz
        have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith
        field_simp [hz0]
      exact hquot.pow (m a)
    simp only [one_pow, Finset.prod_const_one] at hprod_tend
    have hdiv : Tendsto (fun z : ℂ => q_hl D_star A z / ∏ a ∈ Z, ((z - a) / z) ^ m a)
        (cocompact ℂ) (𝓝 (1 / 1)) :=
      (q_hl_tendsto_infty D_star A).div hprod_tend one_ne_zero
    rw [div_one] at hdiv
    have hprod_ne : ∀ᶠ z : ℂ in cocompact ℂ, (∏ a ∈ Z, ((z - a) / z) ^ m a) ≠ 0 := by
      filter_upwards [Metric.tendsto_nhds.mp hprod_tend (1 / 2) (by norm_num)] with z hz h0
      rw [h0, dist_zero_left, norm_one] at hz
      norm_num at hz
    refine hdiv.congr' ?_
    filter_upwards [hcompl_ev, eventually_norm_ge_cocompact 1, hprod_ne] with z hmem hz1 hpne
    have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz1; linarith
    have hprod_alg : (∏ a ∈ Z, (z - a) ^ m a) = z ^ N * ∏ a ∈ Z, ((z - a) / z) ^ m a := by
      dsimp [N]
      rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun a _ => ?_
      rw [← mul_pow, mul_div_cancel₀ _ hz0]
    rw [hq_fact z (hU_sub (subset_closure hmem)), hprod_alg, mul_right_comm,
      mul_div_cancel_right₀ _ hpne]
  have hQ_wind_sum : ∑ j ∈ A, circleWinding Q (D_star.center j) (D_star.radius j) = -(N : ℂ) :=
    multiHole_circleWinding_sum D_star A hlam1 N hQ_an hQ_ne_cl hQ_tend
  have hf_norm_bdry : ∀ j ∈ A, ∀ ζ ∈ Metric.sphere (D_star.center j) (D_star.radius j),
      ‖f_star ζ‖ = 1 := by
    intro j hj ζ hζ
    let θ : ℝ := Complex.arg (ζ - D_star.center j)
    have hζ_eq : ζ = radialPoint D_star j θ 0 := by
      have hnorm : ‖ζ - D_star.center j‖ = D_star.radius j := by
        rw [← dist_eq_norm]; exact Metric.mem_sphere.mp hζ
      unfold radialPoint
      rw [add_zero, ← hnorm, Complex.norm_mul_exp_arg_mul_I (ζ - D_star.center j)]
      ring
    have hseq_tend : Tendsto (fun k : ℕ => radialPoint D_star j (θ + Real.pi / ((k : ℝ) + 1)) 0)
        atTop (𝓝 ζ) := by
      rw [hζ_eq]
      have hθ_tend : Tendsto (fun k : ℕ => θ + Real.pi / ((k : ℝ) + 1)) atTop (𝓝 (θ + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
      rw [add_zero] at hθ_tend
      have hrad_cont : Continuous (fun φ : ℝ => radialPoint D_star j φ 0) := by
        unfold radialPoint
        exact continuous_const.add (continuous_const.mul
          (Complex.continuous_exp.comp ((Complex.continuous_ofReal).mul continuous_const)))
      exact (hrad_cont.tendsto θ).comp hθ_tend
    have hf_cont_ζ : ContinuousAt f_star ζ :=
      (hf_an ζ (hV_sup (sphere_subset_closure_compl_unionSet D_star hj hζ))).continuousAt
    have hnorm_lim : Tendsto (fun k : ℕ => ‖f_star (radialPoint D_star j (θ + Real.pi / ((k : ℝ) + 1)) 0)‖)
        atTop (𝓝 ‖f_star ζ‖) :=
      (hf_cont_ζ.norm.tendsto).comp hseq_tend
    have hconst_lim : Tendsto (fun k : ℕ => ‖f_star (radialPoint D_star j (θ + Real.pi / ((k : ℝ) + 1)) 0)‖)
        atTop (𝓝 1) := by
      refine (tendsto_const_nhds (x := (1 : ℝ))).congr' ?_
      filter_upwards [eventually_radialPoint_notMem_finset D_star j θ Z] with k hk
      let ζk := radialPoint D_star j (θ + Real.pi / ((k : ℝ) + 1)) 0
      have hk' : ζk ∉ Z := hk
      have hζk_sph : ζk ∈ Metric.sphere (D_star.center j) (D_star.radius j) := by
        rw [Metric.mem_sphere, dist_eq_norm]
        simp only [ζk, radialPoint, add_zero, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (D_star.radius_pos j).le, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hζk_cl : ζk ∈ closure (D_star.unionSet A)ᶜ :=
        sphere_subset_closure_compl_unionSet D_star hj hζk_sph
      have hq_ne_k : q_hl D_star A ζk ≠ 0 := by
        rw [hq_fact ζk (hU_sub hζk_cl)]
        refine mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun a ha => ?_) (hQ_ne_cl ζk hζk_cl)
        exact pow_ne_zero (m a) (sub_ne_zero.mpr fun hEq => hk' (hEq ▸ ha))
      have hpsi : Psi_hl D_star A ζk = 0 := Psi_hl_boundary_zero D_star A hj _
      rw [Psi_hl, sub_eq_zero] at hpsi
      have hnorm_eq : ‖H_hl D_star A ζk‖ = ‖q_hl D_star A ζk‖ := by
        nlinarith [norm_nonneg (H_hl D_star A ζk), norm_nonneg (q_hl D_star A ζk)]
      have hEqk := hf_eq ζk (hV_sup hζk_cl)
      have hmul_norm : ‖f_star ζk‖ * ‖q_hl D_star A ζk‖ = ‖q_hl D_star A ζk‖ := by
        rw [← norm_mul, ← hEqk, hnorm_eq]
      have h1 : ‖f_star ζk‖ = 1 :=
        mul_right_cancel₀ (norm_ne_zero_iff.mpr hq_ne_k) (by rw [hmul_norm, one_mul])
      exact h1.symm
    exact tendsto_nhds_unique hnorm_lim hconst_lim
  -- Step 4c: Strict negative winding k_f j ≤ -1 on every boundary circle j ∈ A
  have hk_ex : ∀ j : Fin n, j ∈ A →
      ∃ k : ℤ, k ≤ -1 ∧ circleWinding f_star (D_star.center j) (D_star.radius j) = (k : ℂ) := by
    intro j hj
    have hsph_V : Metric.sphere (D_star.center j) (D_star.radius j) ⊆ V :=
      (sphere_subset_closure_compl_unionSet D_star hj).trans hV_sup
    have hex_δ : ∃ δ : ℝ, 0 < δ ∧ ∀ z : ℂ,
        D_star.radius j < dist z (D_star.center j) →
        dist z (D_star.center j) < D_star.radius j + δ → ‖f_star z‖ < 1 := by
      by_cases herase : (A.erase j).Nonempty
      · let δ : ℝ := (A.erase j).inf' herase (fun i =>
          dist (D_star.center j) (D_star.center i) - D_star.radius j - D_star.radius i)
        have hδ_pos : 0 < δ := by
          rw [Finset.lt_inf'_iff]
          intro i hi
          have hne : j ≠ i := (Finset.mem_erase.mp hi).1.symm
          linarith [D_star.disjoint j i hne]
        refine ⟨δ, hδ_pos, fun z hz_gt hz_lt => hf_lt_one z ?_⟩
        intro hz_in
        simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_closedBall,
          exists_prop] at hz_in
        obtain ⟨i, hiA, hi_le⟩ := hz_in
        by_cases hij : i = j
        · subst hij; linarith
        · have hi_er : i ∈ A.erase j := Finset.mem_erase.mpr ⟨hij, hiA⟩
          have hδ_le : δ ≤ dist (D_star.center j) (D_star.center i) -
              D_star.radius j - D_star.radius i := Finset.inf'_le _ hi_er
          have htri : dist (D_star.center j) (D_star.center i) ≤
              dist (D_star.center j) z + dist z (D_star.center i) := dist_triangle _ _ _
          rw [dist_comm (D_star.center j) z] at htri
          linarith
      · refine ⟨1, zero_lt_one, fun z hz_gt _ => hf_lt_one z ?_⟩
        intro hz_in
        simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_closedBall,
          exists_prop] at hz_in
        obtain ⟨i, hiA, hi_le⟩ := hz_in
        by_cases hij : i = j
        · subst hij; linarith
        · exact (herase ⟨i, Finset.mem_erase.mpr ⟨hij, hiA⟩⟩).elim
    exact circleWinding_le_neg_one_of_hopf (D_star.radius_pos j)
      (hf_an.mono hsph_V) (hf_norm_bdry j hj) hex_δ
  choose k_f hk_f_le hk_f_eq using hk_ex
  -- Step 4e: Apply boundary_winding_identity_of_factorization on each j ∈ A
  have hwind_id : ∀ j ∈ A,
      (0 : ℂ) = circleWinding f_star (D_star.center j) (D_star.radius j) +
        2 * circleWinding Q (D_star.center j) (D_star.radius j) + ((M_j j + 1 : ℕ) : ℂ) :=
    fun j hj => boundary_winding_identity_of_factorization D_star A hV_open hV_sup hV_sub
      hf_an hQ_an hQ_ne_cl (fun a ha => (hZ_mem a ha).1.1) hf_eq hq_fact hj (hf_norm_bdry j hj)
  -- Step 4f: Sum over j ∈ A and conclude M_bdry = 0 and Z_Ω = 0, hence Z = ∅
  have hsum_eq : (0 : ℂ) =
      (∑ j ∈ A, circleWinding f_star (D_star.center j) (D_star.radius j)) +
      2 * (∑ j ∈ A, circleWinding Q (D_star.center j) (D_star.radius j)) +
      ∑ j ∈ A, ((M_j j + 1 : ℕ) : ℂ) := by
    have h := Finset.sum_congr rfl hwind_id
    simp only [Finset.sum_const_zero, Finset.sum_add_distrib, ← Finset.mul_sum] at h
    exact h
  have hsum_re : (0 : ℝ) =
      (∑ j ∈ A.attach, ((k_f j.1 j.2 : ℝ) + 1)) - ((M_bdry : ℝ) + 2 * (Z_Ω : ℝ)) := by
    have hf_sum : (∑ j ∈ A, circleWinding f_star (D_star.center j) (D_star.radius j)) =
        ∑ j ∈ A.attach, (k_f j.1 j.2 : ℂ) := by
      rw [← Finset.sum_attach A]
      refine Finset.sum_congr rfl fun j _ => hk_f_eq j.1 j.2
    have hM_sum : (∑ j ∈ A, ((M_j j + 1 : ℕ) : ℂ)) = (M_bdry : ℂ) + ∑ j ∈ A.attach, (1 : ℂ) := by
      have h1 : (∑ j ∈ A, ((M_j j + 1 : ℕ) : ℂ)) = (∑ j ∈ A, (M_j j : ℂ)) + ∑ j ∈ A, (1 : ℂ) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => by push_cast; rfl
      rw [h1, Finset.sum_attach A (fun _ => (1 : ℂ))]
      dsimp [M_bdry]
      push_cast
      rfl
    rw [hf_sum, hQ_wind_sum, hN_eq, hM_sum] at hsum_eq
    have hcomb : (0 : ℂ) =
        (∑ j ∈ A.attach, ((k_f j.1 j.2 : ℂ) + 1)) - ((M_bdry : ℂ) + 2 * (Z_Ω : ℂ)) := by
      rw [Finset.sum_add_distrib]
      push_cast at hsum_eq ⊢
      linear_combination hsum_eq
    have hre := congr_arg Complex.re hcomb
    simp only [Complex.zero_re, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, Complex.natCast_re, Complex.natCast_im, Complex.intCast_re,
      Complex.one_re, mul_zero, sub_zero, Complex.re_sum] at hre
    exact hre
  have hkf_nonpos : (∑ j ∈ A.attach, ((k_f j.1 j.2 : ℝ) + 1)) ≤ 0 := by
    refine Finset.sum_nonpos fun j _ => ?_
    have hk : (k_f j.1 j.2 : ℝ) ≤ -1 := by exact_mod_cast hk_f_le j.1 j.2
    linarith
  have hM_zero : M_bdry = 0 := by
    have hM_nn : (0 : ℝ) ≤ (M_bdry : ℝ) := Nat.cast_nonneg _
    have hZ_nn : (0 : ℝ) ≤ (Z_Ω : ℝ) := Nat.cast_nonneg _
    have hM_real : (M_bdry : ℝ) = 0 := by linarith
    exact Nat.cast_eq_zero.mp hM_real
  have hZ_zero : Z_Ω = 0 := by
    have hM_nn : (0 : ℝ) ≤ (M_bdry : ℝ) := Nat.cast_nonneg _
    have hZ_nn : (0 : ℝ) ≤ (Z_Ω : ℝ) := Nat.cast_nonneg _
    have hZ_real : (Z_Ω : ℝ) = 0 := by linarith
    exact Nat.cast_eq_zero.mp hZ_real
  have hN_zero : N = 0 := by rw [hN_eq, hM_zero, hZ_zero]
  have hZ_empty : Z = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have hm0 : m a = 0 := (Finset.sum_eq_zero_iff.mp hN_zero) a ha
    linarith [(hZ_mem a ha).2]
  intro z hz
  rw [hq_fact z (hU_sub hz), hZ_empty, Finset.prod_empty, one_mul]
  exact hQ_ne_cl z hz

end Closedness

/-!
## Section 6: Unconditional Garabedian Nonvanishing & Landmark Corollaries
-/

section MainResults

/-- **Unconditional Nonvanishing of the Garabedian Dual Kernel (`MinimalSchottkyFayPackage.q_hl_ne_zero`):**
For every `n : ℕ`, every pairwise disjoint family of closed disks `D : DiskFamily n`, every
`A : Finset (Fin n)`, and every `z ∈ closure (D.unionSet A)ᶜ`, we have `q_hl D A z ≠ 0`. -/
theorem q_hl_ne_zero_unconditional {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (z : ℂ) (hz : z ∈ closure (D.unionSet A)ᶜ) :
    q_hl D A z ≠ 0 := by
  by_cases hA : A = ∅
  · subst hA
    rw [q_hl_empty]
    exact one_ne_zero
  · have : PreconnectedSpace (Set.Ioc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Ioc
    have hne : (homotopySet D A).Nonempty := exists_small_t_q_hl_ne_zero D A
    have hclopen : IsClopen (homotopySet D A) :=
      ⟨isClosed_homotopySet D A, isOpen_homotopySet D A⟩
    have huniv : homotopySet D A = Set.univ := hclopen.eq_univ hne
    have h1_mem : (⟨1, Set.right_mem_Ioc.mpr zero_lt_one⟩ : Set.Ioc (0 : ℝ) 1) ∈ homotopySet D A := by
      rw [huniv]; trivial
    have hD1 : scaleDiskFamily D 1 (Set.right_mem_Ioc.mpr zero_lt_one) = D :=
      scaleDiskFamily_one D (Set.right_mem_Ioc.mpr zero_lt_one)
    have h := h1_mem z
    rw [hD1] at h
    exact h hz

/-- **Unconditional Strict Positivity of `Psi_hl`:**
`0 < Psi_hl D A w` for every `w ∉ D.unionSet A`. -/
theorem Psi_hl_pos_unconditional {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) :
    0 < Psi_hl D A w := by
  have hadm := isAdmissible_H_div_q_of_q_ne_zero D A (q_hl_ne_zero_unconditional D A)
  have hlt : ‖H_hl D A w / q_hl D A w‖ < 1 :=
    norm_lt_one_of_norm_le_one_tendsto_zero D A hadm.diff hadm.norm_le
      (tendsto_zero_of_tendsto_mul_cocompact hadm.tendsto_infty) w hw
  have hq_pos : 0 < ‖q_hl D A w‖ :=
    norm_pos_iff.mpr (q_hl_ne_zero_unconditional D A w (subset_closure hw))
  rw [norm_div, div_lt_one hq_pos] at hlt
  unfold Psi_hl
  nlinarith [norm_nonneg (H_hl D A w), hq_pos]

/-- **Unconditional Strict Positivity of `PsiCircle`:**
`0 < PsiCircle (D.unionSet A) w` for every `w ∉ D.unionSet A`. -/
theorem PsiCircle_pos_unconditional {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) :
    0 < PsiCircle (D.unionSet A) w := by
  rw [PsiCircle_unionSet]
  exact Psi_hl_pos_unconditional D A hw

/-- **Unconditional Exact Analytic Capacity Formula on Circle Domains:**
`analyticCapacity (D.unionSet A) = gamma_hl D A` for arbitrary `n`-disk circle domains. -/
theorem analyticCapacity_eq_gamma_hl_unconditional {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) :
    analyticCapacity (D.unionSet A) = gamma_hl D A :=
  analyticCapacity_eq_gamma_hl_of_q_ne_zero D A (q_hl_ne_zero_unconditional D A)

private lemma unionSet_withRadius_eq_gn {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) {r : ℝ} (hr_pos : 0 < r)
    (hr_sep : ∀ k, k ≠ j → r + D.radius k < dist (D.center j) (D.center k)) :
    (D.withRadius j r hr_pos hr_sep).unionSet A =
      D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) r := by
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

/-- **Unconditional Hadamard Radius Variation Formula for `analyticCapacity` (Lemma 6.1):**
For any pairwise disjoint family of `n` closed disks `D`, any `A : Finset (Fin n)`, and any
`j ∈ A`, the analytic capacity has derivative `(r_j / (4π)) ∫₀^{2π} ∂_n Ψ_hl dθ` with respect
to the `j`-th radius at `r = D.radius j`. -/
theorem hasDerivAt_analyticCapacity_circle_unconditional {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) (j : Fin n) (hj : j ∈ A) :
    HasDerivAt
      (fun r : ℝ => analyticCapacity (D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) r))
      ((D.radius j / (4 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Psi_hl_normalDeriv D A j hj θ)
      (D.radius j) := by
  have hgamma := hasDerivAt_gammaCircle_radius D A j hj
  obtain ⟨lam₀, hlam₀_gt, hlam₀_sep⟩ := exists_scaling_factor D
  let lam : ℝ := (1 + lam₀) / 2
  have hlam_pos : 0 < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < lam₀ := by dsimp [lam]; linarith
  let r_min : ℝ := D.radius j / 2
  let r_max : ℝ := (lam₀ / lam) * D.radius j
  have hr₀_mem : D.radius j ∈ Set.Ioo r_min r_max := by
    refine ⟨half_lt_self (D.radius_pos j), ?_⟩
    dsimp [r_max]
    have hq : 1 < lam₀ / lam := (one_lt_div hlam_pos).mpr hlam_lt
    nlinarith [D.radius_pos j]
  refine hgamma.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hr₀_mem] with r hr
  have hr_pos : 0 < r := lt_trans (half_pos (D.radius_pos j)) hr.1
  have hr_sep : ∀ k, k ≠ j → r + D.radius k < dist (D.center j) (D.center k) := by
    intro k hkj
    have hlr : lam * r < lam₀ * D.radius j := by
      have h1 : r < (lam₀ / lam) * D.radius j := hr.2
      have h2 := mul_lt_mul_of_pos_left h1 hlam_pos
      rwa [← mul_assoc, mul_div_cancel₀ _ hlam_pos.ne'] at h2
    have hlk : lam * D.radius k < lam₀ * D.radius k :=
      mul_lt_mul_of_pos_right hlam_lt (D.radius_pos k)
    have h1 := hlam₀_sep j k hkj.symm
    have h2 : r + D.radius k < lam * (r + D.radius k) := by
      have hlam1 : 1 < lam := by dsimp [lam]; linarith
      nlinarith [hr_pos, D.radius_pos k]
    linarith
  let Dr := D.withRadius j r hr_pos hr_sep
  have hunion : Dr.unionSet A = D.unionSet (A.erase j) ∪ Metric.closedBall (D.center j) r :=
    unionSet_withRadius_eq_gn D A hj hr_pos hr_sep
  rw [← hunion, gammaCircle_unionSet, analyticCapacity_eq_gamma_hl_unconditional Dr A]

/-- **Unconditional Ahlfors Function on Circle Domains:**
The quotient `z ↦ H_hl D A z / q_hl D A z` is an extremal admissible (Ahlfors) function for
`D.unionSet A`, attaining `‖f'(∞)‖ = gamma_hl D A = analyticCapacity (D.unionSet A)`. -/
theorem ahlfors_function_circle_unconditional {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    IsAdmissible (D.unionSet A) (fun z => H_hl D A z / q_hl D A z) (gamma_hl D A : ℂ) ∧
    ‖(gamma_hl D A : ℂ)‖ = analyticCapacity (D.unionSet A) := by
  refine ⟨isAdmissible_H_div_q_of_q_ne_zero D A (q_hl_ne_zero_unconditional D A), ?_⟩
  rw [analyticCapacity_eq_gamma_hl_unconditional, Complex.norm_real,
    Real.norm_of_nonneg (gamma_hl_nonneg D A)]

end MainResults

end
end AnalyticCapacitySubadditivity
