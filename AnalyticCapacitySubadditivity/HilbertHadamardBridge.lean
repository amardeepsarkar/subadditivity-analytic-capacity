import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.ClassicalInterface
import AnalyticCapacitySubadditivity.DiskOperator
import AnalyticCapacitySubadditivity.HilbertHardyLaurent
import AnalyticCapacitySubadditivity.PoissonSummationMultiDim
import AnalyticCapacitySubadditivity.SchurAndWronskian
import AnalyticCapacitySubadditivity.MonotonicityAndTelescoping

/-!
# Hilbert–Hardy–Laurent to Szegő–Hadamard Bridge

This module connects the unconditional Hilbert–Hardy–Laurent construction
(`HilbertHardyLaurent.lean`) and multi-dimensional Poisson summation (`PoissonSummationMultiDim.lean`)
directly to the `DiskSzegoHadamardData` variational interface (`ClassicalInterface.lean`).

Specifically, we prove unconditionally (fully verified from Mathlib4):
1. **Set-invariance**: `Psi_hl` and `gamma_hl` depend only on the compact disk union `D.unionSet A`,
   yielding genuine set functions `PsiCircle` and `gammaCircle` with exact empty, single-disk,
   boundary-vanishing, and nucleation-limit identities.
2. **Boundary normal derivative**: `PsiCircle` is smooth across each boundary circle `∂D_j`, with
   continuous (hence interval-integrable) normal derivative `Psi_hl_normalDeriv`.
3. **Exact capacity equality**: whenever `q_hl D A ≠ 0` on `closure (D.unionSet A)ᶜ`,
   `analyticCapacity (D.unionSet A) = gamma_hl D A`.
4. **Parseval + operator radius derivative (Lemma 6.1 for `gamma_hl`)**:
   `(r_j / (4π)) ∫_0^{2π} Psi_hl_normalDeriv = ∂_{r_j} gammaCircle`.
5. **Minimal classical interface `MinimalSchottkyFayPackage`**: reduces the 10-field
   `DiskSzegoHadamardData` to just 2 irreducible classical facts (Garabedian nonvanishing of `q_hl`
   and the Schottky/Fay radial variation identity), discharging positivity of `K_w` via
   `PoissonSummationMultiDim.theta_log_hessian_sub_zero_nonneg`, and yielding both
   `strong_submodularity_disks_from_minimal` and `constant_one_subadditivity_from_minimal`.
-/

open Complex Metric Set Filter Topology
open scoped Real ENNReal InnerProductSpace

namespace AnalyticCapacitySubadditivity

noncomputable section

/-!
## Local `ℓ²` Convenience Lemmas
-/

private lemma two_toReal_pos_bridge : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by
  norm_num

private lemma lp2_memLp_iff_bridge {ι : Type*} {f : ι → ℂ} :
    Memℓp f 2 ↔ Summable (fun i : ι => ‖f i‖ ^ 2) := by
  rw [memℓp_gen_iff two_toReal_pos_bridge]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma lp2_mem_iff_bridge {ι : Type*} {f : ι → ℂ} :
    f ∈ lp (fun _ : ι => ℂ) 2 ↔ Summable (fun i : ι => ‖f i‖ ^ 2) :=
  lp2_memLp_iff_bridge

private lemma lp2_norm_sq_eq_tsum_bridge {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum two_toReal_pos_bridge x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma lp2_summable_norm_sq_bridge {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    Summable (fun i : ι => ‖x i‖ ^ 2) :=
  lp2_memLp_iff_bridge.mp x.2

private lemma lp2_inner_eq_tsum_bridge {ι : Type*} (x y : lp (fun _ : ι => ℂ) 2) :
    ⟪x, y⟫_ℂ = ∑' i : ι, starRingEnd ℂ (x i) * y i := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  simp [mul_comm]

/-!
## Part 1: Set-Invariance of `Psi_hl` and `gamma_hl` → `PsiCircle` and `gammaCircle`
-/

/-- Two closed balls in `ℂ` of positive radii are equal only if their centers and radii agree. -/
theorem closedBall_eq_closedBall_of_pos {c₁ c₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h : closedBall c₁ r₁ = closedBall c₂ r₂) :
    c₁ = c₂ ∧ r₁ = r₂ := by
  have hc : c₁ = c₂ := by
    by_contra hne
    have hpos : 0 < ‖c₁ - c₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    let u : ℂ := (c₁ - c₂) / (‖c₁ - c₂‖ : ℂ)
    have hu : ‖u‖ = 1 := by
      simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hpos.le, div_self hpos.ne']
    let p₁ : ℂ := c₁ + (r₁ : ℂ) * u
    have hp₁ : p₁ ∈ closedBall c₁ r₁ := by
      rw [mem_closedBall, dist_eq_norm]
      simp only [p₁, add_sub_cancel_left, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr₁.le, hu, mul_one, le_refl]
    rw [h] at hp₁
    have hp₁_dist : dist p₁ c₂ = ‖c₁ - c₂‖ + r₁ := by
      rw [dist_eq_norm]
      have hrew : p₁ - c₂ = (((‖c₁ - c₂‖ + r₁) / ‖c₁ - c₂‖ : ℝ) : ℂ) * (c₁ - c₂) := by
        simp only [p₁, u, Complex.ofReal_div, Complex.ofReal_add]
        field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
        ring
      rw [hrew, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (by linarith) hpos.le),
        div_mul_cancel₀ _ hpos.ne']
    have hle1 : ‖c₁ - c₂‖ + r₁ ≤ r₂ := by
      have := mem_closedBall.mp hp₁
      linarith
    let p₂ : ℂ := c₂ - (r₂ : ℂ) * u
    have hp₂ : p₂ ∈ closedBall c₂ r₂ := by
      rw [mem_closedBall, dist_eq_norm]
      simp only [p₂, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr₂.le, hu, mul_one, le_refl]
    rw [← h] at hp₂
    have hp₂_dist : dist p₂ c₁ = ‖c₁ - c₂‖ + r₂ := by
      rw [dist_eq_norm]
      have hrew : p₂ - c₁ = (-(((‖c₁ - c₂‖ + r₂) / ‖c₁ - c₂‖ : ℝ) : ℂ)) * (c₁ - c₂) := by
        simp only [p₂, u, Complex.ofReal_div, Complex.ofReal_add]
        field_simp [Complex.ofReal_ne_zero.mpr hpos.ne']
        ring
      rw [hrew, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (by linarith) hpos.le),
        div_mul_cancel₀ _ hpos.ne']
    have hle2 : ‖c₁ - c₂‖ + r₂ ≤ r₁ := by
      have := mem_closedBall.mp hp₂
      linarith
    linarith
  subst hc
  refine ⟨rfl, le_antisymm ?_ ?_⟩
  · have hm : c₁ + (r₁ : ℂ) ∈ closedBall c₁ r₁ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hr₁.le]
    rw [h, mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hr₁.le] at hm
    exact hm
  · have hm : c₁ + (r₂ : ℂ) ∈ closedBall c₁ r₂ := by
      rw [mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hr₂.le]
    rw [← h, mem_closedBall, dist_eq_norm, add_sub_cancel_left, Complex.norm_real,
      Real.norm_of_nonneg hr₂.le] at hm
    exact hm

private lemma disk_disjoint_of_ne {n : ℕ} (D : DiskFamily n) {i j : Fin n} (hij : i ≠ j) :
    Disjoint (D.disk i) (D.disk j) := by
  rw [Set.disjoint_left]
  intro z hzi hzj
  have h1 : dist z (D.center i) ≤ D.radius i := mem_closedBall.mp hzi
  have h2 : dist z (D.center j) ≤ D.radius j := mem_closedBall.mp hzj
  have htri : dist (D.center i) (D.center j) ≤
      dist (D.center i) z + dist z (D.center j) := dist_triangle _ _ _
  rw [dist_comm (D.center i) z] at htri
  have hsep := D.disjoint i j hij
  linarith

private lemma connected_subset_disk_of_subset_unionSet {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) {S : Set ℂ} (hS : IsConnected S) (hsub : S ⊆ D.unionSet A) :
    ∃ k ∈ A, S ⊆ D.disk k := by
  classical
  obtain ⟨z₀, hz₀⟩ := hS.nonempty
  have hz₀U : z₀ ∈ D.unionSet A := hsub hz₀
  simp only [DiskFamily.unionSet, mem_iUnion, exists_prop] at hz₀U
  obtain ⟨k, hkA, hz₀k⟩ := hz₀U
  refine ⟨k, hkA, ?_⟩
  let u : Set ℂ := D.disk k
  let v : Set ℂ := ⋃ k' ∈ A.erase k, D.disk k'
  have hu : IsClosed u := isClosed_closedBall
  have hv : IsClosed v :=
    (A.erase k).finite_toSet.isClosed_biUnion fun k' _ => isClosed_closedBall
  have hcov : S ⊆ u ∪ v := by
    intro z hz
    have hzU := hsub hz
    simp only [DiskFamily.unionSet, mem_iUnion, exists_prop] at hzU
    obtain ⟨k', hk'A, hzk'⟩ := hzU
    by_cases hkk' : k' = k
    · subst hkk'; exact Or.inl hzk'
    · exact Or.inr (Set.mem_biUnion (Finset.mem_erase.mpr ⟨hkk', hk'A⟩) hzk')
  have hdisj : S ∩ (u ∩ v) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨_, hzu, hzv⟩
    simp only [v, mem_iUnion, exists_prop] at hzv
    obtain ⟨k', hk'e, hzk'⟩ := hzv
    have hne : k' ≠ k := (Finset.mem_erase.mp hk'e).1
    exact Set.disjoint_left.mp (disk_disjoint_of_ne D hne) hzk' hzu
  rcases (isPreconnected_iff_subset_of_disjoint_closed.mp hS.isPreconnected) u v hu hv hcov hdisj with
    hSu | hSv
  · exact hSu
  · exfalso
    have hz₀v : z₀ ∈ v := hSv hz₀
    simp only [v, mem_iUnion, exists_prop] at hz₀v
    obtain ⟨k', hk'e, hz₀k'⟩ := hz₀v
    have hne : k' ≠ k := (Finset.mem_erase.mp hk'e).1
    exact Set.disjoint_left.mp (disk_disjoint_of_ne D hne) hz₀k' hz₀k

/-- If two finite pairwise disjoint disk families have the same compact union, there is a
canonical bijection between their active index sets preserving centers and radii. -/
theorem diskFamily_equiv_of_unionSet_eq {n₁ n₂ : ℕ}
    (D₁ : DiskFamily n₁) (A₁ : Finset (Fin n₁))
    (D₂ : DiskFamily n₂) (A₂ : Finset (Fin n₂))
    (hU : D₁.unionSet A₁ = D₂.unionSet A₂) :
    ∃ e : { j : Fin n₁ // j ∈ A₁ } ≃ { k : Fin n₂ // k ∈ A₂ },
      (∀ j, D₂.center (e j).1 = D₁.center j.1) ∧
      (∀ j, D₂.radius (e j).1 = D₁.radius j.1) := by
  have hex1 : ∀ j : { j : Fin n₁ // j ∈ A₁ },
      ∃ k : { k : Fin n₂ // k ∈ A₂ }, D₁.disk j.1 = D₂.disk k.1 := by
    intro j
    have hconn1 : IsConnected (D₁.disk j.1) :=
      ⟨⟨D₁.center j.1, mem_closedBall_self (D₁.radius_pos j.1).le⟩,
        (convex_closedBall (D₁.center j.1) (D₁.radius j.1)).isPreconnected⟩
    have hsub1 : D₁.disk j.1 ⊆ D₂.unionSet A₂ := by
      rw [← hU]
      exact Set.subset_biUnion_of_mem j.2
    obtain ⟨k, hkA₂, hjk⟩ := connected_subset_disk_of_subset_unionSet D₂ A₂ hconn1 hsub1
    have hconn2 : IsConnected (D₂.disk k) :=
      ⟨⟨D₂.center k, mem_closedBall_self (D₂.radius_pos k).le⟩,
        (convex_closedBall (D₂.center k) (D₂.radius k)).isPreconnected⟩
    have hsub2 : D₂.disk k ⊆ D₁.unionSet A₁ := by
      rw [hU]
      exact Set.subset_biUnion_of_mem hkA₂
    obtain ⟨j', hj'A₁, hkj'⟩ := connected_subset_disk_of_subset_unionSet D₁ A₁ hconn2 hsub2
    have hjj' : j' = j.1 := by
      by_contra hne
      have hc : D₁.center j.1 ∈ D₁.disk j.1 := mem_closedBall_self (D₁.radius_pos j.1).le
      exact Set.disjoint_left.mp (disk_disjoint_of_ne D₁ hne) (hkj' (hjk hc)) hc
    subst hjj'
    exact ⟨⟨k, hkA₂⟩, subset_antisymm hjk hkj'⟩
  have hex2 : ∀ k : { k : Fin n₂ // k ∈ A₂ },
      ∃ j : { j : Fin n₁ // j ∈ A₁ }, D₂.disk k.1 = D₁.disk j.1 := by
    intro k
    have hconn2 : IsConnected (D₂.disk k.1) :=
      ⟨⟨D₂.center k.1, mem_closedBall_self (D₂.radius_pos k.1).le⟩,
        (convex_closedBall (D₂.center k.1) (D₂.radius k.1)).isPreconnected⟩
    have hsub2 : D₂.disk k.1 ⊆ D₁.unionSet A₁ := by
      rw [hU]
      exact Set.subset_biUnion_of_mem k.2
    obtain ⟨j, hjA₁, hkj⟩ := connected_subset_disk_of_subset_unionSet D₁ A₁ hconn2 hsub2
    obtain ⟨k', hk'⟩ := hex1 ⟨j, hjA₁⟩
    have hkk' : k'.1 = k.1 := by
      by_contra hne
      have hc : D₂.center k.1 ∈ D₂.disk k.1 := mem_closedBall_self (D₂.radius_pos k.1).le
      have hck' : D₂.center k.1 ∈ D₂.disk k'.1 := by rw [← hk']; exact hkj hc
      exact Set.disjoint_left.mp (disk_disjoint_of_ne D₂ hne) hck' hc
    refine ⟨⟨j, hjA₁⟩, ?_⟩
    rw [hk', hkk']
  let toFun : { j : Fin n₁ // j ∈ A₁ } → { k : Fin n₂ // k ∈ A₂ } :=
    fun j => Classical.choose (hex1 j)
  let invFun : { k : Fin n₂ // k ∈ A₂ } → { j : Fin n₁ // j ∈ A₁ } :=
    fun k => Classical.choose (hex2 k)
  have hto : ∀ j, D₁.disk j.1 = D₂.disk (toFun j).1 :=
    fun j => Classical.choose_spec (hex1 j)
  have hinv : ∀ k, D₂.disk k.1 = D₁.disk (invFun k).1 :=
    fun k => Classical.choose_spec (hex2 k)
  let e : { j : Fin n₁ // j ∈ A₁ } ≃ { k : Fin n₂ // k ∈ A₂ } :=
    { toFun := toFun
      invFun := invFun
      left_inv := fun j => by
        apply Subtype.ext
        by_contra hne
        have heq : D₁.disk j.1 = D₁.disk (invFun (toFun j)).1 := (hto j).trans (hinv (toFun j))
        have hc : D₁.center j.1 ∈ D₁.disk j.1 := mem_closedBall_self (D₁.radius_pos j.1).le
        exact Set.disjoint_left.mp (disk_disjoint_of_ne D₁ hne) (heq ▸ hc) hc
      right_inv := fun k => by
        apply Subtype.ext
        by_contra hne
        have heq : D₂.disk k.1 = D₂.disk (toFun (invFun k)).1 := (hinv k).trans (hto (invFun k))
        have hc : D₂.center k.1 ∈ D₂.disk k.1 := mem_closedBall_self (D₂.radius_pos k.1).le
        exact Set.disjoint_left.mp (disk_disjoint_of_ne D₂ hne) (heq ▸ hc) hc }
  refine ⟨e, fun j => ?_, fun j => ?_⟩
  · have hdisk : closedBall (D₂.center (e j).1) (D₂.radius (e j).1) =
        closedBall (D₁.center j.1) (D₁.radius j.1) := (hto j).symm
    exact (closedBall_eq_closedBall_of_pos (D₂.radius_pos (e j).1) (D₁.radius_pos j.1) hdisk).1
  · have hdisk : closedBall (D₂.center (e j).1) (D₂.radius (e j).1) =
        closedBall (D₁.center j.1) (D₁.radius j.1) := (hto j).symm
    exact (closedBall_eq_closedBall_of_pos (D₂.radius_pos (e j).1) (D₁.radius_pos j.1) hdisk).2

private def lp2CongrLeftFun {ι₁ ι₂ : Type*} (σ : ι₁ ≃ ι₂)
    (x : lp (fun _ : ι₁ => ℂ) 2) : lp (fun _ : ι₂ => ℂ) 2 :=
  ⟨fun q => x (σ.symm q),
    lp2_mem_iff_bridge.mpr ((σ.symm.summable_iff).mpr (lp2_summable_norm_sq_bridge x))⟩

/-- Linear isometry equivalence `ℓ²(ι₁, ℂ) ≃ₗᵢ[ℂ] ℓ²(ι₂, ℂ)` induced by an index bijection `σ : ι₁ ≃ ι₂`. -/
private def lp2CongrLeft {ι₁ ι₂ : Type*} (σ : ι₁ ≃ ι₂) :
    lp (fun _ : ι₁ => ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : ι₂ => ℂ) 2 where
  toFun := lp2CongrLeftFun σ
  invFun := lp2CongrLeftFun σ.symm
  left_inv x := by ext p; simp [lp2CongrLeftFun]
  right_inv y := by ext q; simp [lp2CongrLeftFun]
  map_add' x y := by ext q; rfl
  map_smul' c x := by ext q; rfl
  norm_map' x := by
    change ‖lp2CongrLeftFun σ x‖ = ‖x‖
    have hsq : ‖lp2CongrLeftFun σ x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [lp2_norm_sq_eq_tsum_bridge, lp2_norm_sq_eq_tsum_bridge]
      exact σ.symm.tsum_eq (fun p => ‖x p‖ ^ 2)
    have h1 := norm_nonneg (lp2CongrLeftFun σ x)
    have h2 := norm_nonneg x
    nlinarith

private lemma lp2CongrLeft_apply {ι₁ ι₂ : Type*} (σ : ι₁ ≃ ι₂)
    (x : lp (fun _ : ι₁ => ℂ) 2) (q : ι₂) :
    lp2CongrLeft σ x q = x (σ.symm q) := rfl

private lemma lp2CongrLeft_apply_self {ι₁ ι₂ : Type*} (σ : ι₁ ≃ ι₂)
    (x : lp (fun _ : ι₁ => ℂ) 2) (p : ι₁) :
    lp2CongrLeft σ x (σ p) = x p := by
  simp [lp2CongrLeft_apply]

/-- Transport of `u_vec` and `K_op u_vec` under a disk-union-preserving index equivalence. -/
private lemma transport_u_vec_and_Ku {n₁ n₂ : ℕ}
    (D₁ : DiskFamily n₁) (A₁ : Finset (Fin n₁))
    (D₂ : DiskFamily n₂) (A₂ : Finset (Fin n₂))
    (e : { j : Fin n₁ // j ∈ A₁ } ≃ { k : Fin n₂ // k ∈ A₂ })
    (hc : ∀ j, D₂.center (e j).1 = D₁.center j.1)
    (hr : ∀ j, D₂.radius (e j).1 = D₁.radius j.1) :
    let σ : DiskIdx n₁ A₁ ≃ DiskIdx n₂ A₂ := Equiv.prodCongr e (Equiv.refl ℕ)
    lp2CongrLeft σ (u_vec D₁ A₁) = u_vec D₂ A₂ ∧
    lp2CongrLeft σ (K_op D₁ A₁ (u_vec D₁ A₁)) = K_op D₂ A₂ (u_vec D₂ A₂) := by
  intro σ
  let U := lp2CongrLeft σ
  have hK_entry : ∀ p q : DiskIdx n₁ A₁,
      K_entry D₂ A₂ (σ p, σ q) = K_entry D₁ A₁ (p, q) := by
    rintro ⟨j, l⟩ ⟨i, k⟩
    simp only [σ, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, K_entry]
    have hiff : (e j).1 = (e i).1 ↔ j.1 = i.1 := by
      constructor
      · intro h
        exact congr_arg Subtype.val (e.injective (Subtype.ext h))
      · intro h
        exact congr_arg Subtype.val (congr_arg e (Subtype.ext h))
    by_cases hji : j.1 = i.1
    · have heji : (e j).1 = (e i).1 := hiff.mpr hji
      simp [hji, heji]
    · have heji : (e j).1 ≠ (e i).1 := fun h => hji (hiff.mp h)
      simp only [hji, heji, ↓reduceIte]
      rw [hc j, hc i, hr i, hr j]
  have hUK : ∀ x : DiskHilbert n₁ A₁, U (K_op D₁ A₁ x) = K_op D₂ A₂ (U x) := by
    intro x
    ext q
    obtain ⟨p, rfl⟩ := σ.surjective q
    rw [lp2CongrLeft_apply_self, K_op_apply, K_op_apply]
    rw [← σ.tsum_eq (fun r => K_entry D₂ A₂ (σ p, r) * U x r)]
    refine tsum_congr fun r => ?_
    rw [hK_entry p r, lp2CongrLeft_apply_self]
  have hUK_adj : ∀ x : DiskHilbert n₁ A₁,
      U ((K_op D₁ A₁).adjoint x) = (K_op D₂ A₂).adjoint (U x) := by
    intro x
    ext q
    obtain ⟨p, rfl⟩ := σ.surjective q
    rw [lp2CongrLeft_apply_self, K_op_adjoint_apply, K_op_adjoint_apply]
    rw [← σ.tsum_eq (fun r => starRingEnd ℂ (K_entry D₂ A₂ (r, σ p)) * U x r)]
    refine tsum_congr fun r => ?_
    rw [hK_entry r p, lp2CongrLeft_apply_self]
  have hUB : ∀ x : DiskHilbert n₁ A₁, U (B_op D₁ A₁ x) = B_op D₂ A₂ (U x) := by
    intro x
    simp only [B_op_def, add_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_add, hUK_adj, hUK]
  have hUv : U (v_vec D₁ A₁) = v_vec D₂ A₂ := by
    ext q
    obtain ⟨⟨j, k⟩, rfl⟩ := σ.surjective q
    rw [lp2CongrLeft_apply_self]
    simp only [σ, Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply, v_vec_apply, hr j]
  have hBu : B_equiv D₂ A₂ (U (u_vec D₁ A₁)) = B_equiv D₂ A₂ (u_vec D₂ A₂) := by
    rw [B_equiv_apply, B_equiv_apply, ← hUB, B_op_u_vec, hUv, B_op_u_vec]
  have hUu : U (u_vec D₁ A₁) = u_vec D₂ A₂ := (B_equiv D₂ A₂).injective hBu
  exact ⟨hUu, by rw [hUK, hUu]⟩

/-- Set-invariance of `H_hl`: depends only on `D.unionSet A`. -/
theorem H_hl_eq_of_unionSet_eq {n₁ n₂ : ℕ}
    (D₁ : DiskFamily n₁) (A₁ : Finset (Fin n₁))
    (D₂ : DiskFamily n₂) (A₂ : Finset (Fin n₂))
    (hU : D₁.unionSet A₁ = D₂.unionSet A₂) (w : ℂ) :
    H_hl D₁ A₁ w = H_hl D₂ A₂ w := by
  obtain ⟨e, hc, hr⟩ := diskFamily_equiv_of_unionSet_eq D₁ A₁ D₂ A₂ hU
  let σ : DiskIdx n₁ A₁ ≃ DiskIdx n₂ A₂ := Equiv.prodCongr e (Equiv.refl ℕ)
  obtain ⟨hUu, _⟩ := transport_u_vec_and_Ku D₁ A₁ D₂ A₂ e hc hr
  rw [H_hl, H_hl, ← σ.tsum_eq (fun q => phi_entry D₂ A₂ w q * u_vec D₂ A₂ q)]
  refine tsum_congr fun ⟨j, k⟩ => ?_
  have hphi : phi_entry D₂ A₂ w (σ (j, k)) = phi_entry D₁ A₁ w (j, k) := by
    simp [σ, phi_entry, hc j, hr j]
  have hu : u_vec D₂ A₂ (σ (j, k)) = u_vec D₁ A₁ (j, k) := by
    rw [← hUu, lp2CongrLeft_apply_self]
  rw [hphi, hu]

/-- Set-invariance of `q_hl`: depends only on `D.unionSet A`. -/
theorem q_hl_eq_of_unionSet_eq {n₁ n₂ : ℕ}
    (D₁ : DiskFamily n₁) (A₁ : Finset (Fin n₁))
    (D₂ : DiskFamily n₂) (A₂ : Finset (Fin n₂))
    (hU : D₁.unionSet A₁ = D₂.unionSet A₂) (w : ℂ) :
    q_hl D₁ A₁ w = q_hl D₂ A₂ w := by
  obtain ⟨e, hc, hr⟩ := diskFamily_equiv_of_unionSet_eq D₁ A₁ D₂ A₂ hU
  let σ : DiskIdx n₁ A₁ ≃ DiskIdx n₂ A₂ := Equiv.prodCongr e (Equiv.refl ℕ)
  obtain ⟨_, hUKu⟩ := transport_u_vec_and_Ku D₁ A₁ D₂ A₂ e hc hr
  rw [q_hl, q_hl]
  congr 1
  rw [← σ.tsum_eq (fun q => phi_entry D₂ A₂ w q * starRingEnd ℂ (K_op D₂ A₂ (u_vec D₂ A₂) q))]
  refine tsum_congr fun ⟨j, k⟩ => ?_
  have hphi : phi_entry D₂ A₂ w (σ (j, k)) = phi_entry D₁ A₁ w (j, k) := by
    simp [σ, phi_entry, hc j, hr j]
  have hKu : K_op D₂ A₂ (u_vec D₂ A₂) (σ (j, k)) = K_op D₁ A₁ (u_vec D₁ A₁) (j, k) := by
    rw [← hUKu, lp2CongrLeft_apply_self]
  rw [hphi, hKu]

/-- Set-invariance of `Psi_hl`: depends only on `D.unionSet A`. -/
theorem Psi_hl_eq_of_unionSet_eq {n₁ n₂ : ℕ}
    (D₁ : DiskFamily n₁) (A₁ : Finset (Fin n₁))
    (D₂ : DiskFamily n₂) (A₂ : Finset (Fin n₂))
    (hU : D₁.unionSet A₁ = D₂.unionSet A₂) (w : ℂ) :
    Psi_hl D₁ A₁ w = Psi_hl D₂ A₂ w := by
  rw [Psi_hl, Psi_hl, H_hl_eq_of_unionSet_eq D₁ A₁ D₂ A₂ hU w,
    q_hl_eq_of_unionSet_eq D₁ A₁ D₂ A₂ hU w]

/-- Set-invariance of `gamma_hl`: depends only on `D.unionSet A`. -/
theorem gamma_hl_eq_of_unionSet_eq {n₁ n₂ : ℕ}
    (D₁ : DiskFamily n₁) (A₁ : Finset (Fin n₁))
    (D₂ : DiskFamily n₂) (A₂ : Finset (Fin n₂))
    (hU : D₁.unionSet A₁ = D₂.unionSet A₂) :
    gamma_hl D₁ A₁ = gamma_hl D₂ A₂ := by
  obtain ⟨e, hc, hr⟩ := diskFamily_equiv_of_unionSet_eq D₁ A₁ D₂ A₂ hU
  let σ : DiskIdx n₁ A₁ ≃ DiskIdx n₂ A₂ := Equiv.prodCongr e (Equiv.refl ℕ)
  obtain ⟨hUu, hUKu⟩ := transport_u_vec_and_Ku D₁ A₁ D₂ A₂ e hc hr
  rw [gamma_hl, gamma_hl, ← hUKu, ← hUu, (lp2CongrLeft σ).norm_map, (lp2CongrLeft σ).norm_map]

/-- Predicate asserting that `E ⊆ ℂ` is a finite union of pairwise disjoint closed disks. -/
def IsDiskUnion (E : Set ℂ) : Prop :=
  ∃ (n : ℕ) (D : DiskFamily n) (A : Finset (Fin n)), D.unionSet A = E

/-- Canonical set-valued Szegő–Garabedian defect `Ψ(E, w)` on circle domains. -/
noncomputable def PsiCircle (E : Set ℂ) (w : ℂ) : ℝ :=
  @dite _ (IsDiskUnion E) (Classical.propDecidable _)
    (fun h =>
      let D := Classical.choose (Classical.choose_spec h)
      let A := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      Psi_hl D A w)
    (fun _ => 1)

/-- Canonical set-valued Hilbert–Hardy–Laurent capacity `γ_hl(E)` on circle domains. -/
noncomputable def gammaCircle (E : Set ℂ) : ℝ :=
  @dite _ (IsDiskUnion E) (Classical.propDecidable _)
    (fun h =>
      let D := Classical.choose (Classical.choose_spec h)
      let A := Classical.choose (Classical.choose_spec (Classical.choose_spec h))
      gamma_hl D A)
    (fun _ => 0)

theorem PsiCircle_unionSet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) :
    PsiCircle (D.unionSet A) w = Psi_hl D A w := by
  unfold PsiCircle
  split_ifs with h
  · exact Psi_hl_eq_of_unionSet_eq _ _ D A
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h))) w
  · exact (h ⟨n, D, A, rfl⟩).elim

theorem gammaCircle_unionSet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    gammaCircle (D.unionSet A) = gamma_hl D A := by
  unfold gammaCircle
  split_ifs with h
  · exact gamma_hl_eq_of_unionSet_eq _ _ D A
      (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec h)))
  · exact (h ⟨n, D, A, rfl⟩).elim

theorem PsiCircle_empty (w : ℂ) : PsiCircle ∅ w = 1 := by
  let D₀ : DiskFamily 0 :=
    { center := Fin.elim0
      radius := Fin.elim0
      radius_pos := fun j => j.elim0
      disjoint := fun i => i.elim0 }
  have h0 : D₀.unionSet ∅ = ∅ := D₀.unionSet_empty
  rw [← h0, PsiCircle_unionSet, Psi_hl_empty]

theorem PsiCircle_single_disk {z₀ : ℂ} {r : ℝ} (hr : 0 < r) {w : ℂ}
    (hw : w ∉ closedBall z₀ r) :
    PsiCircle (closedBall z₀ r) w = 1 - (r / dist w z₀) ^ 2 := by
  let D₁ : DiskFamily 1 :=
    { center := fun _ => z₀
      radius := fun _ => r
      radius_pos := fun _ => hr
      disjoint := fun i j hij => (hij (Subsingleton.elim i j)).elim }
  have h1 : D₁.unionSet {0} = closedBall z₀ r := by
    ext z
    simp [DiskFamily.unionSet, DiskFamily.disk, D₁]
  rw [← h1, PsiCircle_unionSet]
  exact Psi_hl_single_disk D₁ 0 (by simpa [DiskFamily.disk, D₁] using hw)

theorem PsiCircle_boundary_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    PsiCircle (D.unionSet A) (radialPoint D j θ 0) = 0 := by
  rw [PsiCircle_unionSet]
  exact Psi_hl_boundary_zero D A hj θ

theorem PsiCircle_tendsto_zero {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)}
    {i : Fin n} (hi : i ∉ A) {w : ℂ} (hw : w ∉ D.unionSet A) (hwi : w ≠ D.center i) :
    Tendsto (fun ε : ℝ => PsiCircle (D.unionSet A ∪ closedBall (D.center i) ε) w)
      (𝓝[>] 0) (𝓝 (PsiCircle (D.unionSet A) w)) := by
  rw [PsiCircle_unionSet]
  refine (Psi_hl_tendsto_zero D hi hw hwi).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (D.radius_pos i)] with ε hε
  split_ifs with hcond
  · rw [← D.unionSet_withRadiusLe_insert hi hcond.1 hcond.2, PsiCircle_unionSet]
  · exact (hcond ⟨hε.1, hε.2.le⟩).elim

/-!
## Part 2: Unconditional Boundary Normal Derivative & Integrability
-/

/-- Explicit normal derivative `∂_{n_in} Ψ_{E_A}(z_j + r_j e^{iθ}) = 2 Re(q' e^{iθ} q̄ - H' e^{iθ} H̄)`. -/
noncomputable def Psi_hl_normalDeriv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) (_ : j ∈ A) (θ : ℝ) : ℝ :=
  let ζ := radialPoint D j θ 0
  let u := Complex.exp ((θ : ℂ) * I)
  2 * ((deriv (q_hl D A) ζ * u * starRingEnd ℂ (q_hl D A ζ)).re -
       (deriv (H_hl D A) ζ * u * starRingEnd ℂ (H_hl D A ζ)).re)

private lemma hasDerivAt_radialPoint_s {n : ℕ} (D : DiskFamily n) (j : Fin n) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => radialPoint D j θ s) (Complex.exp ((θ : ℂ) * I)) 0 := by
  have hr : HasDerivAt (fun s : ℝ => D.radius j + s) (1 : ℝ) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_add (D.radius j)
  have h1 : HasDerivAt (fun s : ℝ => ((D.radius j + s : ℝ) : ℂ)) (1 : ℂ) 0 := by
    simpa using hr.ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => D.center j + ((D.radius j + s : ℝ) : ℂ) *
      Complex.exp ((θ : ℂ) * I)) (1 * Complex.exp ((θ : ℂ) * I)) 0 :=
    (h1.mul_const (Complex.exp ((θ : ℂ) * I))).const_add (D.center j)
  simpa [radialPoint] using h2

private lemma hasDerivAt_norm_sq_comp_real {g : ℝ → ℂ} {g' : ℂ} {t : ℝ}
    (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ => ‖g s‖ ^ 2) (2 * (g' * starRingEnd ℂ (g t)).re) t := by
  have hre : HasDerivAt (fun s : ℝ => (g s).re) g'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hg
  have him : HasDerivAt (fun s : ℝ => (g s).im) g'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hg
  have hsq : HasDerivAt (fun s : ℝ => (g s).re ^ 2 + (g s).im ^ 2)
      (2 * (g t).re ^ (2 - 1) * g'.re + 2 * (g t).im ^ (2 - 1) * g'.im) t :=
    (hre.pow 2).add (him.pow 2)
  have hfn : (fun s : ℝ => (g s).re ^ 2 + (g s).im ^ 2) = fun s : ℝ => ‖g s‖ ^ 2 := by
    funext s
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  rw [hfn] at hsq
  convert hsq using 1
  simp only [Nat.reduceSub, pow_one, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma hasDerivAt_comp_of_complex_differentiableAt {f : ℂ → ℂ} {γ : ℝ → ℂ}
    {v : ℂ} {t : ℝ} (hf : DifferentiableAt ℂ f (γ t)) (hγ : HasDerivAt γ v t) :
    HasDerivAt (fun s : ℝ => f (γ s)) (deriv f (γ t) * v) t := by
  have hfR : HasFDerivAt f ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f (γ t))).restrictScalars ℝ) (γ t) :=
    hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ
  have hcomp := hfR.comp_hasDerivAt t hγ
  have hval : ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (deriv f (γ t))).restrictScalars ℝ) v =
      deriv f (γ t) * v := by
    simp [mul_comm]
  rw [hval] at hcomp
  exact hcomp

theorem PsiCircle_hasDerivAt_normal {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    HasDerivAt (fun s : ℝ => PsiCircle (D.unionSet A) (radialPoint D j θ s))
      (Psi_hl_normalDeriv D A j hj θ) 0 := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hmem : radialPoint D j θ 0 ∈ scaledDomain D A lam :=
    radialPoint_mem_scaledDomain D A hlam1 hj θ
  have hnhds : scaledDomain D A lam ∈ 𝓝 (radialPoint D j θ 0) :=
    (isOpen_scaledDomain D A lam).mem_nhds hmem
  have hq_diff : DifferentiableAt ℂ (q_hl D A) (radialPoint D j θ 0) :=
    (q_hl_holomorphic_scaled D A hlam1 hlam_sep).differentiableAt hnhds
  have hH_diff : DifferentiableAt ℂ (H_hl D A) (radialPoint D j θ 0) :=
    (H_hl_holomorphic_scaled D A hlam1 hlam_sep).differentiableAt hnhds
  have hrad := hasDerivAt_radialPoint_s D j θ
  have hq_comp := hasDerivAt_comp_of_complex_differentiableAt hq_diff hrad
  have hH_comp := hasDerivAt_comp_of_complex_differentiableAt hH_diff hrad
  have hsub := (hasDerivAt_norm_sq_comp_real hq_comp).sub (hasDerivAt_norm_sq_comp_real hH_comp)
  have hfn : (fun s : ℝ => PsiCircle (D.unionSet A) (radialPoint D j θ s)) =
      fun s : ℝ => ‖q_hl D A (radialPoint D j θ s)‖ ^ 2 - ‖H_hl D A (radialPoint D j θ s)‖ ^ 2 := by
    funext s
    rw [PsiCircle_unionSet, Psi_hl]
  rw [hfn]
  convert hsub using 1
  simp only [Psi_hl_normalDeriv]
  ring

theorem PsiCircle_hasDerivWithinAt_normal {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    HasDerivWithinAt (fun s : ℝ => PsiCircle (D.unionSet A) (radialPoint D j θ s))
      (Psi_hl_normalDeriv D A j hj θ) (Set.Ici 0) 0 :=
  (PsiCircle_hasDerivAt_normal D A hj θ).hasDerivWithinAt

theorem Psi_hl_normalDeriv_continuous {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) :
    Continuous (Psi_hl_normalDeriv D A j hj) := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hopen := isOpen_scaledDomain D A lam
  have hq_hol := q_hl_holomorphic_scaled D A hlam1 hlam_sep
  have hH_hol := H_hl_holomorphic_scaled D A hlam1 hlam_sep
  have hq'_hol : DifferentiableOn ℂ (deriv (q_hl D A)) (scaledDomain D A lam) := hq_hol.deriv hopen
  have hH'_hol : DifferentiableOn ℂ (deriv (H_hl D A)) (scaledDomain D A lam) := hH_hol.deriv hopen
  have hrad_cont : Continuous (fun θ : ℝ => radialPoint D j θ 0) := by
    unfold radialPoint
    exact continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have hrad_mem : ∀ θ : ℝ, radialPoint D j θ 0 ∈ scaledDomain D A lam :=
    fun θ => radialPoint_mem_scaledDomain D A hlam1 hj θ
  have hq_cont : Continuous (fun θ : ℝ => q_hl D A (radialPoint D j θ 0)) :=
    hq_hol.continuousOn.comp_continuous hrad_cont hrad_mem
  have hH_cont : Continuous (fun θ : ℝ => H_hl D A (radialPoint D j θ 0)) :=
    hH_hol.continuousOn.comp_continuous hrad_cont hrad_mem
  have hq'_cont : Continuous (fun θ : ℝ => deriv (q_hl D A) (radialPoint D j θ 0)) :=
    hq'_hol.continuousOn.comp_continuous hrad_cont hrad_mem
  have hH'_cont : Continuous (fun θ : ℝ => deriv (H_hl D A) (radialPoint D j θ 0)) :=
    hH'_hol.continuousOn.comp_continuous hrad_cont hrad_mem
  have hu_cont : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hconj_q : Continuous (fun θ : ℝ => starRingEnd ℂ (q_hl D A (radialPoint D j θ 0))) :=
    Complex.continuous_conj.comp hq_cont
  have hconj_H : Continuous (fun θ : ℝ => starRingEnd ℂ (H_hl D A (radialPoint D j θ 0))) :=
    Complex.continuous_conj.comp hH_cont
  unfold Psi_hl_normalDeriv
  exact continuous_const.mul
    ((Complex.continuous_re.comp ((hq'_cont.mul hu_cont).mul hconj_q)).sub
     (Complex.continuous_re.comp ((hH'_cont.mul hu_cont).mul hconj_H)))

theorem Psi_hl_normalDeriv_integrable {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) :
    IntervalIntegrable (Psi_hl_normalDeriv D A j hj) MeasureTheory.volume 0 (2 * Real.pi) :=
  (Psi_hl_normalDeriv_continuous D A hj).intervalIntegrable 0 (2 * Real.pi)

/-!
## Part 3: Unconditional Exact Capacity Equality Given `q_hl ≠ 0`
-/

private lemma closure_compl_unionSet_subset_scaledDomain {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) {lam : ℝ} (hlam : 1 < lam) :
    closure (D.unionSet A)ᶜ ⊆ scaledDomain D A lam := by
  intro z hz
  simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq]
  intro j hj
  have hge : D.radius j ≤ dist z (D.center j) := by
    by_contra hlt
    push Not at hlt
    have hball_nhds : ball (D.center j) (D.radius j) ∈ 𝓝 z :=
      isOpen_ball.mem_nhds (mem_ball.mpr hlt)
    rw [mem_closure_iff_nhds] at hz
    obtain ⟨w, hw_ball, hw_compl⟩ := hz (ball (D.center j) (D.radius j)) hball_nhds
    exact hw_compl (Set.mem_biUnion hj (ball_subset_closedBall hw_ball))
  have hdiv : D.radius j / lam < D.radius j := div_lt_self (D.radius_pos j) hlam
  linarith

/-- Whenever `q_hl D A` does not vanish on `closure (D.unionSet A)ᶜ`, the quotient
`H_hl / q_hl` is admissible for `D.unionSet A` with derivative `gamma_hl D A` at `∞`,
giving the exact equality `analyticCapacity (D.unionSet A) = gamma_hl D A`. -/
theorem analyticCapacity_eq_gamma_hl_of_q_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hq_ne : ∀ z ∈ closure (D.unionSet A)ᶜ, q_hl D A z ≠ 0) :
    analyticCapacity (D.unionSet A) = gamma_hl D A := by
  refine le_antisymm (analyticCapacity_le_gamma_hl D A) ?_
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
    have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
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
    have hw_clBall : w ∈ closedBall (0 : ℂ) M := by
      have hsub : closure U ⊆ closedBall (0 : ℂ) M := by
        rw [← closure_ball (0 : ℂ) hM_pos.ne']
        exact closure_mono sdiff_subset
      exact hsub hw_cl
    by_cases hw_ball : w ∈ ball (0 : ℂ) M
    · have hw_union : w ∈ D.unionSet A := by
        by_contra hnot
        exact hw_notU ⟨hw_ball, hnot⟩
      simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_closedBall,
        exists_prop] at hw_union
      obtain ⟨j, hjA, hw_le⟩ := hw_union
      have hw_ge : D.radius j ≤ dist w (D.center j) := by
        by_contra hlt
        push Not at hlt
        have hnhds : ball (D.center j) (D.radius j) ∈ 𝓝 w :=
          isOpen_ball.mem_nhds (mem_ball.mpr hlt)
        have hw_cl_compl : w ∈ closure (D.unionSet A)ᶜ := hclU_sub hw_cl
        rw [mem_closure_iff_nhds] at hw_cl_compl
        obtain ⟨y, hy_ball, hy_compl⟩ := hw_cl_compl _ hnhds
        exact hy_compl (Set.mem_biUnion hjA (ball_subset_closedBall hy_ball))
      have hw_dist : dist w (D.center j) = D.radius j := le_antisymm hw_le hw_ge
      have hw_rad : w = radialPoint D j (Complex.arg (w - D.center j)) 0 := by
        have hnorm : ‖w - D.center j‖ = D.radius j := by rw [← dist_eq_norm, hw_dist]
        unfold radialPoint
        rw [add_zero, ← hnorm]
        have hpolar := Complex.norm_mul_exp_arg_mul_I (w - D.center j)
        rw [hpolar]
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
  have hadm : IsAdmissible (D.unionSet A) f (gamma_hl D A : ℂ) :=
    ⟨hf_diff, hf_norm_le, hf_tend_infty⟩
  have hle := norm_le_analyticCapacity (D.isBounded_unionSet A) hadm
  simpa only [Complex.norm_real, Real.norm_of_nonneg (gamma_hl_nonneg D A)] using hle

/-!
## Part 4: Unconditional Parseval + Operator Radius Derivative (Lemma 6.1 for `gamma_hl`)
-/

private lemma integral_exp_int_mul_I_bridge (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * π), Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hc_ne : ((k : ℂ) * I) ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have heq : (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
        fun θ : ℝ => Complex.exp (((k : ℂ) * I) * (θ : ℂ)) := by
      funext θ; congr 1; ring
    rw [heq, integral_exp_mul_complex hc_ne]
    have hexp2pi : Complex.exp (((k : ℂ) * I) * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show ((k : ℂ) * I) * ((2 * π : ℝ) : ℂ) = (k : ℂ) * (2 * π * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

private lemma summable_int_of_nat_negSucc_bridge {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f : ℤ → M}
    (h₁ : Summable (fun l : ℕ => f (Int.ofNat l)))
    (h₂ : Summable (fun k : ℕ => f (Int.negSucc k))) :
    Summable f := by
  rw [← Equiv.intEquivNatSumNat.symm.summable_iff]
  exact Summable.sum (fun x : ℕ ⊕ ℕ => f (Equiv.intEquivNatSumNat.symm x)) h₁ h₂

private lemma tsum_int_eq_nat_add_negSucc_bridge {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] [T2Space M] {f : ℤ → M}
    (h₁ : Summable (fun l : ℕ => f (Int.ofNat l)))
    (h₂ : Summable (fun k : ℕ => f (Int.negSucc k))) :
    (∑' m : ℤ, f m) = (∑' l : ℕ, f (Int.ofNat l)) + (∑' k : ℕ, f (Int.negSucc k)) := by
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq]
  exact Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ => f (Equiv.intEquivNatSumNat.symm x)) h₁ h₂

/-- Elementary exponential-vs-polynomial bound: for `1 < b < lam` and `α ≥ 0`,
`α ^ 2 * b ^ α ≤ (4 / (log (lam / b)) ^ 2) * lam ^ α`. -/
private lemma sq_mul_rpow_le_const_mul_rpow {b lam α : ℝ}
    (hb : 1 < b) (hbl : b < lam) (hα : 0 ≤ α) :
    α ^ 2 * b ^ α ≤ (4 / (Real.log (lam / b)) ^ 2) * lam ^ α := by
  have hb0 : 0 < b := by linarith
  have hlam0 : 0 < lam := by linarith
  have hq1 : 1 < lam / b := (one_lt_div hb0).mpr hbl
  have hlog_pos : 0 < Real.log (lam / b) := Real.log_pos hq1
  set c : ℝ := Real.log (lam / b)
  have hhalf : 0 ≤ c * α / 2 := by positivity
  have hexp1 : c * α / 2 ≤ Real.exp (c * α / 2) := by
    linarith [Real.add_one_le_exp (c * α / 2)]
  have hexp2 : (c * α / 2) ^ 2 ≤ Real.exp (c * α) := by
    have hsq : (c * α / 2) ^ 2 ≤ (Real.exp (c * α / 2)) ^ 2 :=
      pow_le_pow_left₀ hhalf hexp1 2
    have hrexp : (Real.exp (c * α / 2)) ^ 2 = Real.exp (c * α) := by
      rw [sq, ← Real.exp_add]
      congr 1; ring
    rwa [hrexp] at hsq
  have hpow : Real.exp (c * α) = lam ^ α / b ^ α := by
    rw [← Real.div_rpow hlam0.le hb0.le, Real.rpow_def_of_pos (div_pos hlam0 hb0)]
  rw [hpow] at hexp2
  have hbpow : 0 < b ^ α := Real.rpow_pos_of_pos hb0 α
  have h1 : (c * α / 2) ^ 2 * b ^ α ≤ lam ^ α :=
    (le_div_iff₀ hbpow).mp hexp2
  have hc2 : 0 < c ^ 2 := sq_pos_of_pos hlog_pos
  have hrew : (c * α / 2) ^ 2 * b ^ α = (c ^ 2 / 4) * (α ^ 2 * b ^ α) := by ring
  rw [hrew] at h1
  calc
    α ^ 2 * b ^ α = (4 / c ^ 2) * ((c ^ 2 / 4) * (α ^ 2 * b ^ α)) := by
      field_simp [hc2.ne']
    _ ≤ (4 / c ^ 2) * lam ^ α := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Elementary exponential-vs-linear bound: for `1 < b < lam` and `α ≥ 0`,
`α * b ^ α ≤ (1 / log (lam / b)) * lam ^ α`. -/
private lemma mul_rpow_le_const_mul_rpow {b lam α : ℝ}
    (hb : 1 < b) (hbl : b < lam) (_hα : 0 ≤ α) :
    α * b ^ α ≤ (1 / Real.log (lam / b)) * lam ^ α := by
  have hb0 : 0 < b := by linarith
  have hlam0 : 0 < lam := by linarith
  have hq1 : 1 < lam / b := (one_lt_div hb0).mpr hbl
  have hlog_pos : 0 < Real.log (lam / b) := Real.log_pos hq1
  set c : ℝ := Real.log (lam / b)
  have hexp1 : c * α ≤ Real.exp (c * α) := by linarith [Real.add_one_le_exp (c * α)]
  have hpow : Real.exp (c * α) = lam ^ α / b ^ α := by
    rw [← Real.div_rpow hlam0.le hb0.le, Real.rpow_def_of_pos (div_pos hlam0 hb0)]
  rw [hpow] at hexp1
  have hbpow : 0 < b ^ α := Real.rpow_pos_of_pos hb0 α
  have h1 : c * α * b ^ α ≤ lam ^ α := (le_div_iff₀ hbpow).mp hexp1
  calc
    α * b ^ α = (1 / c) * (c * α * b ^ α) := by field_simp [hlog_pos.ne']
    _ ≤ (1 / c) * lam ^ α := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- Pointwise exponential decay bound from weighted `ℓ²` membership. -/
private lemma exp_decay_norm_le_bridge {n : ℕ} {A : Finset (Fin n)} {lam : ℝ} (hlam : 1 < lam)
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
  rw [Real.rpow_neg hlam_pos.le]
  calc
    ‖c p‖ = (lam ^ ((p.2 : ℝ) + 1 / 2) * ‖c p‖) * (lam ^ ((p.2 : ℝ) + 1 / 2))⁻¹ := by
      field_simp [hpow_pos.ne']
    _ ≤ ‖x‖ * (lam ^ ((p.2 : ℝ) + 1 / 2))⁻¹ :=
      mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpow_pos.le)

/-- Exponentially decaying fibers have summable first moments `∑ (k + 1) ‖c_{j,k}‖ < ∞`. -/
private lemma exp_decay_fiber_moment_l1 {n : ℕ} {A : Finset (Fin n)} {lam : ℝ} (hlam : 1 < lam)
    {c : DiskIdx n A → ℂ}
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2)
    (j : { j : Fin n // j ∈ A }) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c (j, k)‖) := by
  obtain ⟨C, hC0, hC⟩ := exp_decay_norm_le_bridge hlam hc
  have hlam0 : 0 < lam := by linarith
  let b : ℝ := (1 + lam) / 2
  have hb1 : 1 < b := by dsimp [b]; linarith
  have hbl : b < lam := by dsimp [b]; linarith
  have hb0 : 0 < b := by linarith
  have hgeom : Summable (fun k : ℕ => (b⁻¹) ^ k) :=
    summable_geometric_of_lt_one (inv_nonneg.mpr hb0.le) (inv_lt_one_of_one_lt₀ hb1)
  let M : ℝ := C * (1 / Real.log (lam / b)) * lam ^ (1 / 2 : ℝ) * b⁻¹
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_) (hgeom.mul_left M)
  have hck := hC (j, k)
  have hlin := mul_rpow_le_const_mul_rpow hb1 hbl (α := (k : ℝ) + 1) (by positivity)
  have hbpow : b ^ ((k : ℝ) + 1) = b * b ^ k := by
    rw [Real.rpow_add hb0, Real.rpow_natCast, Real.rpow_one, mul_comm]
  have hlampow : lam ^ ((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2)) = lam ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hlam0]
    congr 1; ring
  have hbound : ((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2)) ≤
      (1 / Real.log (lam / b)) * lam ^ (1 / 2 : ℝ) * b⁻¹ * (b⁻¹) ^ k := by
    have hb_pos : 0 < b ^ ((k : ℝ) + 1) := Real.rpow_pos_of_pos hb0 _
    have hmul := mul_le_mul_of_nonneg_right hlin (Real.rpow_nonneg hlam0.le (-((k : ℝ) + 1 / 2)))
    have hmul' : ((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2)) * b ^ ((k : ℝ) + 1) ≤
        (1 / Real.log (lam / b)) * lam ^ (1 / 2 : ℝ) := by
      calc
        ((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2)) * b ^ ((k : ℝ) + 1)
            = ((k : ℝ) + 1) * b ^ ((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2)) := by ring
        _ ≤ (1 / Real.log (lam / b)) * lam ^ ((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2)) := hmul
        _ = (1 / Real.log (lam / b)) * (lam ^ ((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2))) := by ring
        _ = (1 / Real.log (lam / b)) * lam ^ (1 / 2 : ℝ) := by rw [hlampow]
    have hdiv := (le_div_iff₀ hb_pos).mpr hmul'
    calc
      ((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2))
          ≤ ((1 / Real.log (lam / b)) * lam ^ (1 / 2 : ℝ)) / b ^ ((k : ℝ) + 1) := hdiv
      _ = (1 / Real.log (lam / b)) * lam ^ (1 / 2 : ℝ) * b⁻¹ * (b⁻¹) ^ k := by
          rw [hbpow, inv_pow]; field_simp [hb0.ne']
  calc
    ((k : ℝ) + 1) * ‖c (j, k)‖
        ≤ ((k : ℝ) + 1) * (C * lam ^ (-((k : ℝ) + 1 / 2))) :=
          mul_le_mul_of_nonneg_left hck (by positivity)
    _ = C * (((k : ℝ) + 1) * lam ^ (-((k : ℝ) + 1 / 2))) := by ring
    _ ≤ C * ((1 / Real.log (lam / b)) * lam ^ (1 / 2 : ℝ) * b⁻¹ * (b⁻¹) ^ k) :=
          mul_le_mul_of_nonneg_left hbound hC0
    _ = M * (b⁻¹) ^ k := by dsimp [M]; ring

private lemma exp_decay_fiber_l1_bridge {n : ℕ} {A : Finset (Fin n)} {lam : ℝ} (hlam : 1 < lam)
    {c : DiskIdx n A → ℂ}
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2)
    (j : { j : Fin n // j ∈ A }) :
    Summable (fun k : ℕ => ‖c (j, k)‖) := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
    (exp_decay_fiber_moment_l1 hlam hc j)
  have h1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  nlinarith [norm_nonneg (c (j, k))]

private lemma exp_decay_fiber_moment_l2 {n : ℕ} {A : Finset (Fin n)} {lam : ℝ} (hlam : 1 < lam)
    {c : DiskIdx n A → ℂ}
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2)
    (j : { j : Fin n // j ∈ A }) :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c (j, k)‖ ^ 2) := by
  obtain ⟨C, hC0, hC⟩ := exp_decay_norm_le_bridge hlam hc
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
    ((exp_decay_fiber_moment_l1 hlam hc j).mul_right C)
  have hpow_le : lam ^ (-((k : ℝ) + 1 / 2)) ≤ 1 := by
    have hlam0 : 0 < lam := by linarith
    rw [Real.rpow_neg hlam0.le]
    exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlam.le (by positivity))
  have hck : ‖c (j, k)‖ ≤ C := le_trans (hC (j, k)) (by nlinarith)
  have h1 : 0 ≤ ((k : ℝ) + 1) * ‖c (j, k)‖ := by positivity
  calc
    ((k : ℝ) + 1) * ‖c (j, k)‖ ^ 2 = (((k : ℝ) + 1) * ‖c (j, k)‖) * ‖c (j, k)‖ := by ring
    _ ≤ (((k : ℝ) + 1) * ‖c (j, k)‖) * C := mul_le_mul_of_nonneg_left hck h1

/-- Weighted Fourier-derivative Parseval identity for a `ℤ`-indexed Fourier series with
summable first derivative moments:
1. `F(θ) = ∑'_m a_m e^{i m θ}` has derivative `I * G(θ)` where `G(θ) = ∑'_m m a_m e^{i m θ}`;
2. `∫_0^{2π} Re(G(θ) * conj(F(θ))) dθ = 2π * ∑'_m m * ‖a_m‖²`. -/
private lemma fourier_deriv_parseval_int {a : ℤ → ℂ}
    (ha_l1 : Summable (fun m : ℤ => ‖a m‖))
    (ha_d1 : Summable (fun m : ℤ => |(m : ℝ)| * ‖a m‖))
    (ha_d2 : Summable (fun m : ℤ => |(m : ℝ)| * ‖a m‖ ^ 2)) :
    let F : ℝ → ℂ := fun θ => ∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)
    let G : ℝ → ℂ := fun θ => ∑' m : ℤ, ((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)
    (∀ θ : ℝ, HasDerivAt F (I * G θ) θ) ∧
    (∫ θ in (0 : ℝ)..(2 * π), (G θ * starRingEnd ℂ (F θ)).re) =
      2 * π * ∑' m : ℤ, (m : ℝ) * ‖a m‖ ^ 2 := by
  intro F G
  have hexp_norm : ∀ (m : ℤ) (θ : ℝ), ‖Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖ = 1 := fun m θ => by
    rw [show (m : ℂ) * (θ : ℂ) * I = (((m : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hderiv : ∀ θ : ℝ, HasDerivAt F (I * G θ) θ := by
    intro θ
    have hg : ∀ (m : ℤ) (y : ℝ),
        HasDerivAt (fun z : ℝ => a m * Complex.exp ((m : ℂ) * (z : ℂ) * I))
          (I * (((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (y : ℂ) * I))) y := by
      intro m y
      have harg : HasDerivAt (fun z : ℝ => (m : ℂ) * (z : ℂ) * I) ((m : ℂ) * I) y := by
        have hz : HasDerivAt (fun z : ℝ => (z : ℂ)) (1 : ℂ) y :=
          (hasDerivAt_id y).ofReal_comp
        have h1 := (hz.const_mul (m : ℂ)).mul_const I
        simpa using h1
      have hcexp := harg.cexp
      have hmul := hcexp.const_mul (a m)
      convert hmul using 1
      push_cast; ring
    have hg_bd : ∀ (m : ℤ) (y : ℝ),
        ‖I * (((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (y : ℂ) * I))‖ ≤
          |(m : ℝ)| * ‖a m‖ := by
      intro m y
      rw [norm_mul, Complex.norm_I, one_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, hexp_norm m y, mul_one]
    have hg0 : Summable (fun m : ℤ => a m * Complex.exp ((m : ℂ) * ((0 : ℝ) : ℂ) * I)) := by
      refine Summable.of_norm ?_
      simpa using ha_l1
    have hts := hasDerivAt_tsum ha_d1 hg hg_bd hg0 θ
    have hpull : (∑' m : ℤ, I * (((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I))) =
        I * G θ := tsum_mul_left
    rwa [hpull] at hts
  refine ⟨hderiv, ?_⟩
  have hhasSum_pt : ∀ θ : ℝ,
      HasSum (fun p : ℤ × ℤ =>
          ((p.1 : ℝ) : ℂ) * a p.1 * starRingEnd ℂ (a p.2) *
            Complex.exp (((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ) * I))
        (G θ * starRingEnd ℂ (F θ)) := by
    intro θ
    have hf1 : Summable (fun m : ℤ =>
        ‖((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖) := by
      refine ha_d1.congr fun m => ?_
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_norm m θ, mul_one]
    have hf2 : Summable (fun m : ℤ =>
        ‖starRingEnd ℂ (a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I))‖) := by
      refine ha_l1.congr fun m => ?_
      rw [RCLike.norm_conj, norm_mul, hexp_norm m θ, mul_one]
    have hconj_tsum : starRingEnd ℂ (F θ) =
        ∑' m : ℤ, starRingEnd ℂ (a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) :=
      Complex.conjCLE.map_tsum
    rw [hconj_tsum]
    change HasSum _ ((∑' m : ℤ, ((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) *
      ∑' m : ℤ, starRingEnd ℂ (a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)))
    rw [tsum_mul_tsum_of_summable_norm hf1 hf2]
    have hprod := (summable_mul_of_summable_norm hf1 hf2).hasSum
    refine hprod.congr_fun fun ⟨m₁, m₂⟩ => Eq.symm ?_
    rw [map_mul, ← Complex.exp_conj]
    have harg : starRingEnd ℂ ((m₂ : ℂ) * (θ : ℂ) * I) = -((m₂ : ℂ) * (θ : ℂ) * I) := by
      simp only [map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [harg]
    have hexp_comb : Complex.exp ((m₁ : ℂ) * (θ : ℂ) * I) *
        Complex.exp (-((m₂ : ℂ) * (θ : ℂ) * I)) =
        Complex.exp (((m₁ - m₂ : ℤ) : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1; push_cast; ring
    calc
      ((m₁ : ℝ) : ℂ) * a m₁ * Complex.exp ((m₁ : ℂ) * (θ : ℂ) * I) *
          (starRingEnd ℂ (a m₂) * Complex.exp (-((m₂ : ℂ) * (θ : ℂ) * I)))
          = ((m₁ : ℝ) : ℂ) * a m₁ * starRingEnd ℂ (a m₂) *
              (Complex.exp ((m₁ : ℂ) * (θ : ℂ) * I) *
                Complex.exp (-((m₂ : ℂ) * (θ : ℂ) * I))) := by ring
      _ = ((m₁ : ℝ) : ℂ) * a m₁ * starRingEnd ℂ (a m₂) *
            Complex.exp (((m₁ - m₂ : ℤ) : ℂ) * (θ : ℂ) * I) := by rw [hexp_comb]
  have hbound_sum : Summable (fun p : ℤ × ℤ => (|(p.1 : ℝ)| * ‖a p.1‖) * ‖a p.2‖) :=
    ha_d1.mul_of_nonneg ha_l1 (fun _ => by positivity) (fun _ => norm_nonneg _)
  have hint_hasSum : HasSum
      (fun p : ℤ × ℤ => ∫ θ in (0 : ℝ)..(2 * π),
        ((p.1 : ℝ) : ℂ) * a p.1 * starRingEnd ℂ (a p.2) *
          Complex.exp (((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ) * I))
      (∫ θ in (0 : ℝ)..(2 * π), G θ * starRingEnd ℂ (F θ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p (_ : ℝ) => (|(p.1 : ℝ)| * ‖a p.1‖) * ‖a p.2‖)
      (fun p => by
        refine (Continuous.mul continuous_const ?_).aestronglyMeasurable
        exact Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      (fun p => Filter.Eventually.of_forall fun θ _ => by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, RCLike.norm_conj,
          hexp_norm (p.1 - p.2) θ, mul_one, le_refl])
      (Filter.Eventually.of_forall fun _ _ => hbound_sum)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ => hhasSum_pt θ)
  have hterm_eval : ∀ p : ℤ × ℤ,
      (∫ θ in (0 : ℝ)..(2 * π),
        ((p.1 : ℝ) : ℂ) * a p.1 * starRingEnd ℂ (a p.2) *
          Complex.exp (((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ) * I)) =
      if p.1 = p.2 then ((2 * π * ((p.1 : ℝ) * ‖a p.1‖ ^ 2) : ℝ) : ℂ) else 0 := by
    rintro ⟨m₁, m₂⟩
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I_bridge (m₁ - m₂)]
    by_cases h12 : m₁ = m₂
    · subst h12
      simp only [sub_self, ↓reduceIte]
      have hmul : a m₁ * starRingEnd ℂ (a m₁) = ((‖a m₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        ((m₁ : ℝ) : ℂ) * a m₁ * starRingEnd ℂ (a m₁) * (2 * π : ℂ)
            = ((m₁ : ℝ) : ℂ) * (a m₁ * starRingEnd ℂ (a m₁)) * (2 * π : ℂ) := by ring
        _ = ((m₁ : ℝ) : ℂ) * ((‖a m₁‖ ^ 2 : ℝ) : ℂ) * (2 * π : ℂ) := by rw [hmul]
        _ = ((2 * π * ((m₁ : ℝ) * ‖a m₁‖ ^ 2) : ℝ) : ℂ) := by push_cast; ring
    · have hsub_ne : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr h12
      simp [h12, hsub_ne]
  have ha_d2_signed : Summable (fun m : ℤ => (m : ℝ) * ‖a m‖ ^ 2) := by
    refine Summable.of_norm ?_
    refine ha_d2.congr fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖a m‖)]
  have hdiag_hasSum : HasSum
      (fun p : ℤ × ℤ =>
        if p.1 = p.2 then ((2 * π * ((p.1 : ℝ) * ‖a p.1‖ ^ 2) : ℝ) : ℂ) else 0)
      (((2 * π * ∑' m : ℤ, (m : ℝ) * ‖a m‖ ^ 2 : ℝ) : ℂ)) := by
    have hdiag_real : HasSum (fun m : ℤ => ((2 * π * ((m : ℝ) * ‖a m‖ ^ 2) : ℝ) : ℂ))
        (((2 * π * ∑' m : ℤ, (m : ℝ) * ‖a m‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.hasSum (ha_d2_signed.hasSum.mul_left (2 * π))
    have hrange : ∀ p : ℤ × ℤ, p ∉ Set.range (fun m : ℤ => (m, m)) →
        (if p.1 = p.2 then ((2 * π * ((p.1 : ℝ) * ‖a p.1‖ ^ 2) : ℝ) : ℂ) else 0) = 0 := by
      rintro ⟨m₁, m₂⟩ hp
      have hne : m₁ ≠ m₂ := fun h => hp ⟨m₁, by simp [h]⟩
      simp [hne]
    rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (fun m : ℤ => (m, m)))
      (fun p hp => by by_contra h; exact hp (hrange p h))]
    let eDiag : ℤ ≃ Set.range (fun m : ℤ => (m, m)) :=
      Equiv.ofInjective (fun m : ℤ => (m, m)) (fun _ _ h => (Prod.mk.inj h).1)
    rw [← eDiag.hasSum_iff]
    refine hdiag_real.congr_fun fun m => ?_
    have he : ((eDiag m : Set.range (fun k : ℤ => (k, k))) : ℤ × ℤ) = (m, m) := rfl
    change (if ((eDiag m : ℤ × ℤ)).1 = ((eDiag m : ℤ × ℤ)).2 then _ else 0) = _
    simp [he]
  have hint_eq := (hint_hasSum.congr_fun fun p => (hterm_eval p).symm).unique hdiag_hasSum
  have hF_cont : Continuous F := continuous_iff_continuousAt.mpr fun θ => (hderiv θ).continuousAt
  have hG_cont : Continuous G := by
    refine continuous_tsum (fun m => continuous_const.mul
      (Complex.continuous_exp.comp ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)))
      ha_d1 (fun m θ => by
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hexp_norm m θ, mul_one])
  have hint_GF : IntervalIntegrable (fun θ => G θ * starRingEnd ℂ (F θ))
      MeasureTheory.volume 0 (2 * π) :=
    (hG_cont.mul (Complex.continuous_conj.comp hF_cont)).intervalIntegrable 0 (2 * π)
  have hre := Complex.reCLM.intervalIntegral_comp_comm hint_GF
  change (∫ θ in (0 : ℝ)..(2 * π), (G θ * starRingEnd ℂ (F θ)).re) =
      (∫ θ in (0 : ℝ)..(2 * π), G θ * starRingEnd ℂ (F θ)).re at hre
  rw [hre, hint_eq, Complex.ofReal_re]

/-- Cauchy–Riemann radial-to-angular Parseval identity on a boundary circle `∂D_j`:
for any function `f` holomorphic on `scaledDomain D A lam` whose boundary restriction has
exponentially decaying Fourier coefficients `a : ℤ → ℂ`,
`∫_0^{2π} Re(f'(ζ) e^{iθ} conj(f(ζ))) dθ = (2π / r_j) ∑'_m m * ‖a_m‖²`. -/
private lemma boundary_normal_deriv_integral_of_fourier {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) {lam : ℝ} (hlam : 1 < lam)
    {j : Fin n} (hj : j ∈ A) {f : ℂ → ℂ}
    (hf_hol : DifferentiableOn ℂ f (scaledDomain D A lam))
    {a : ℤ → ℂ}
    (ha_l1 : Summable (fun m : ℤ => ‖a m‖))
    (ha_d1 : Summable (fun m : ℤ => |(m : ℝ)| * ‖a m‖))
    (ha_d2 : Summable (fun m : ℤ => |(m : ℝ)| * ‖a m‖ ^ 2))
    (hf_eq : ∀ θ : ℝ, f (radialPoint D j θ 0) =
      ∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) :
    (∫ θ in (0 : ℝ)..(2 * π),
      (deriv f (radialPoint D j θ 0) * Complex.exp ((θ : ℂ) * I) *
        starRingEnd ℂ (f (radialPoint D j θ 0))).re) =
      (2 * π / D.radius j) * ∑' m : ℤ, (m : ℝ) * ‖a m‖ ^ 2 := by
  let F : ℝ → ℂ := fun θ => ∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)
  let G : ℝ → ℂ := fun θ => ∑' m : ℤ, ((m : ℝ) : ℂ) * a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)
  obtain ⟨hF_deriv, hparseval⟩ := fourier_deriv_parseval_int ha_l1 ha_d1 ha_d2
  have hpt : ∀ θ : ℝ,
      (deriv f (radialPoint D j θ 0) * Complex.exp ((θ : ℂ) * I) *
        starRingEnd ℂ (f (radialPoint D j θ 0))).re =
      (D.radius j)⁻¹ * (G θ * starRingEnd ℂ (F θ)).re := by
    intro θ
    have hmem := radialPoint_mem_scaledDomain D A hlam hj θ
    have hf_diff : DifferentiableAt ℂ f (radialPoint D j θ 0) :=
      hf_hol.differentiableAt ((isOpen_scaledDomain D A lam).mem_nhds hmem)
    have hrad_deriv : HasDerivAt (fun t : ℝ => radialPoint D j t 0)
        ((D.radius j : ℂ) * (Complex.exp ((θ : ℂ) * I) * I)) θ := by
      have harg : HasDerivAt (fun t : ℝ => (t : ℂ) * I) I θ := by
        simpa using ((hasDerivAt_id θ).ofReal_comp).mul_const I
      have hexp := harg.cexp
      have hmul := (hexp.const_mul (D.radius j : ℂ)).const_add (D.center j)
      simpa [radialPoint] using hmul
    have hcomp := hasDerivAt_comp_of_complex_differentiableAt
      (γ := fun t : ℝ => radialPoint D j t 0) hf_diff hrad_deriv
    have hfun : (fun t : ℝ => f (radialPoint D j t 0)) = F := funext hf_eq
    rw [hfun] at hcomp
    have huniq := hcomp.unique (hF_deriv θ)
    have hr_ne : (D.radius j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.radius_pos j).ne'
    have hcr : deriv f (radialPoint D j θ 0) * Complex.exp ((θ : ℂ) * I) =
        ((D.radius j)⁻¹ : ℝ) * G θ := by
      have h1 : I * ((D.radius j : ℂ) * (deriv f (radialPoint D j θ 0) *
          Complex.exp ((θ : ℂ) * I))) = I * G θ := by
        linear_combination huniq
      have h2 := mul_left_cancel₀ Complex.I_ne_zero h1
      rw [Complex.ofReal_inv]
      calc
        deriv f (radialPoint D j θ 0) * Complex.exp ((θ : ℂ) * I)
            = (D.radius j : ℂ)⁻¹ * ((D.radius j : ℂ) *
                (deriv f (radialPoint D j θ 0) * Complex.exp ((θ : ℂ) * I))) := by
              field_simp [hr_ne]
        _ = (D.radius j : ℂ)⁻¹ * G θ := by rw [h2]
    rw [hcr, hf_eq θ, mul_assoc, Complex.re_ofReal_mul]
  have heq : (∫ θ in (0 : ℝ)..(2 * π),
      (deriv f (radialPoint D j θ 0) * Complex.exp ((θ : ℂ) * I) *
        starRingEnd ℂ (f (radialPoint D j θ 0))).re) =
      (D.radius j)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), (G θ * starRingEnd ℂ (F θ)).re := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => hpt θ
  rw [heq, hparseval]
  ring

private def fourierIntCoeff (c_r : ℂ) (c_pos c_neg : ℕ → ℂ) : ℤ → ℂ
  | Int.ofNat l => c_r * c_pos l
  | Int.negSucc k => c_r * c_neg k

private lemma fourier_int_coeff_summable {c_r : ℂ} {c_pos c_neg : ℕ → ℂ}
    (hpos_l1 : Summable (fun k : ℕ => ‖c_pos k‖))
    (hpos_m1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c_pos k‖))
    (hpos_m2 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c_pos k‖ ^ 2))
    (hneg_l1 : Summable (fun k : ℕ => ‖c_neg k‖))
    (hneg_m1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c_neg k‖))
    (hneg_m2 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c_neg k‖ ^ 2)) :
    Summable (fun m : ℤ => ‖fourierIntCoeff c_r c_pos c_neg m‖) ∧
    Summable (fun m : ℤ => |(m : ℝ)| * ‖fourierIntCoeff c_r c_pos c_neg m‖) ∧
    Summable (fun m : ℤ => |(m : ℝ)| * ‖fourierIntCoeff c_r c_pos c_neg m‖ ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · exact summable_int_of_nat_negSucc_bridge
      (by simpa [fourierIntCoeff, norm_mul] using hpos_l1.mul_left ‖c_r‖)
      (by simpa [fourierIntCoeff, norm_mul] using hneg_l1.mul_left ‖c_r‖)
  · refine summable_int_of_nat_negSucc_bridge ?_ ?_
    · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun l => ?_)
        (hpos_m1.mul_left ‖c_r‖)
      simp only [fourierIntCoeff, Int.ofNat_eq_natCast, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l), norm_mul]
      nlinarith [norm_nonneg c_r, norm_nonneg (c_pos l)]
    · refine (hneg_m1.mul_left ‖c_r‖).congr fun k => ?_
      simp only [fourierIntCoeff, Int.cast_negSucc, abs_neg, Nat.cast_add, Nat.cast_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), norm_mul]
      ring
  · refine summable_int_of_nat_negSucc_bridge ?_ ?_
    · refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun l => ?_)
        (hpos_m2.mul_left (‖c_r‖ ^ 2))
      simp only [fourierIntCoeff, Int.ofNat_eq_natCast, Int.cast_natCast,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) l), norm_mul, mul_pow]
      nlinarith [sq_nonneg ‖c_r‖, sq_nonneg ‖c_pos l‖]
    · refine (hneg_m2.mul_left (‖c_r‖ ^ 2)).congr fun k => ?_
      simp only [fourierIntCoeff, Int.cast_negSucc, abs_neg, Nat.cast_add, Nat.cast_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), norm_mul, mul_pow]
      ring

private lemma fourier_int_eval_split {c_r : ℂ} {c_pos c_neg : ℕ → ℂ}
    (hpos_l1 : Summable (fun k : ℕ => ‖c_pos k‖))
    (hneg_l1 : Summable (fun k : ℕ => ‖c_neg k‖)) (θ : ℝ) :
    (∑' m : ℤ, fourierIntCoeff c_r c_pos c_neg m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) =
      c_r * ((∑' k : ℕ, c_neg k * Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
             (∑' l : ℕ, c_pos l * Complex.exp ((l : ℂ) * (θ : ℂ) * I))) := by
  have hexp_norm : ∀ m : ℤ, ‖Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖ = 1 := fun m => by
    rw [show (m : ℂ) * (θ : ℂ) * I = (((m : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h1 : Summable (fun l : ℕ => fourierIntCoeff c_r c_pos c_neg (Int.ofNat l) *
      Complex.exp (((Int.ofNat l : ℤ) : ℂ) * (θ : ℂ) * I)) := by
    refine Summable.of_norm ((hpos_l1.mul_left ‖c_r‖).congr fun l => ?_)
    simp only [fourierIntCoeff, norm_mul, hexp_norm, mul_one]
  have h2 : Summable (fun k : ℕ => fourierIntCoeff c_r c_pos c_neg (Int.negSucc k) *
      Complex.exp (((Int.negSucc k : ℤ) : ℂ) * (θ : ℂ) * I)) := by
    refine Summable.of_norm ((hneg_l1.mul_left ‖c_r‖).congr fun k => ?_)
    simp only [fourierIntCoeff, norm_mul, hexp_norm, mul_one]
  have hpos_eq : (∑' l : ℕ, fourierIntCoeff c_r c_pos c_neg (Int.ofNat l) *
      Complex.exp (((Int.ofNat l : ℤ) : ℂ) * (θ : ℂ) * I)) =
      c_r * ∑' l : ℕ, c_pos l * Complex.exp ((l : ℂ) * (θ : ℂ) * I) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    simp only [fourierIntCoeff, Int.ofNat_eq_natCast, Int.cast_natCast, mul_assoc]
  have hneg_eq : (∑' k : ℕ, fourierIntCoeff c_r c_pos c_neg (Int.negSucc k) *
      Complex.exp (((Int.negSucc k : ℤ) : ℂ) * (θ : ℂ) * I)) =
      c_r * ∑' k : ℕ, c_neg k * Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    simp only [fourierIntCoeff]
    have harg : ((Int.negSucc k : ℤ) : ℂ) * (θ : ℂ) * I = -((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I := by
      rw [Int.cast_negSucc]
    rw [harg, mul_assoc]
  rw [tsum_int_eq_nat_add_negSucc_bridge
      (f := fun m : ℤ => fourierIntCoeff c_r c_pos c_neg m * Complex.exp ((m : ℂ) * (θ : ℂ) * I))
      h1 h2, hpos_eq, hneg_eq, add_comm, ← mul_add]

private lemma fourier_int_weighted_sum {c_r : ℂ} {c_pos c_neg : ℕ → ℂ} {r_inv : ℝ}
    (hcr : ‖c_r‖ ^ 2 = r_inv)
    (hpos_k : Summable (fun l : ℕ => (l : ℝ) * ‖c_pos l‖ ^ 2))
    (hneg_m2 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c_neg k‖ ^ 2)) :
    (∑' m : ℤ, (m : ℝ) * ‖fourierIntCoeff c_r c_pos c_neg m‖ ^ 2) =
      r_inv * ((∑' l : ℕ, (l : ℝ) * ‖c_pos l‖ ^ 2) -
               (∑' k : ℕ, ((k : ℝ) + 1) * ‖c_neg k‖ ^ 2)) := by
  have h1 : Summable (fun l : ℕ =>
      ((Int.ofNat l : ℤ) : ℝ) * ‖fourierIntCoeff c_r c_pos c_neg (Int.ofNat l)‖ ^ 2) := by
    refine (hpos_k.mul_left r_inv).congr fun l => ?_
    simp only [fourierIntCoeff, Int.ofNat_eq_natCast, Int.cast_natCast, norm_mul, mul_pow, hcr]
    ring
  have h2 : Summable (fun k : ℕ =>
      ((Int.negSucc k : ℤ) : ℝ) * ‖fourierIntCoeff c_r c_pos c_neg (Int.negSucc k)‖ ^ 2) := by
    refine ((hneg_m2.mul_left r_inv).neg).congr fun k => ?_
    simp only [fourierIntCoeff, Int.cast_negSucc, Nat.cast_add, Nat.cast_one, norm_mul, mul_pow, hcr]
    ring
  have ht1 : (∑' l : ℕ,
      ((Int.ofNat l : ℤ) : ℝ) * ‖fourierIntCoeff c_r c_pos c_neg (Int.ofNat l)‖ ^ 2) =
      r_inv * ∑' l : ℕ, (l : ℝ) * ‖c_pos l‖ ^ 2 := by
    rw [← tsum_mul_left]
    refine tsum_congr fun l => ?_
    simp only [fourierIntCoeff, Int.ofNat_eq_natCast, Int.cast_natCast, norm_mul, mul_pow, hcr]
    ring
  have ht2 : (∑' k : ℕ,
      ((Int.negSucc k : ℤ) : ℝ) * ‖fourierIntCoeff c_r c_pos c_neg (Int.negSucc k)‖ ^ 2) =
      -(r_inv * ∑' k : ℕ, ((k : ℝ) + 1) * ‖c_neg k‖ ^ 2) := by
    rw [← tsum_mul_left, ← tsum_neg]
    refine tsum_congr fun k => ?_
    simp only [fourierIntCoeff, Int.cast_negSucc, Nat.cast_add, Nat.cast_one, norm_mul, mul_pow, hcr]
    ring
  rw [tsum_int_eq_nat_add_negSucc_bridge
      (f := fun m : ℤ => (m : ℝ) * ‖fourierIntCoeff c_r c_pos c_neg m‖ ^ 2)
      h1 h2, ht1, ht2, ← sub_eq_add_neg, ← mul_sub]

/-- **Weighted Parseval identity for the boundary normal derivative of `Psi_hl`**:
`(r_j / (4π)) ∫_0^{2π} ∂_{n_in} Ψ(z_j + r_j e^{iθ}) dθ = (2 / r_j) (∑ (k+1/2) ‖u_{j,k}‖² - ∑ (l+1/2) ‖(Ku)_{j,l}‖²)`. -/
theorem integral_Psi_hl_normalDeriv_eq_weighted_diff {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) (j : Fin n) (hj : j ∈ A) :
    (D.radius j / (4 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Psi_hl_normalDeriv D A j hj θ =
      (2 / D.radius j) *
        ((∑' k : ℕ, ((k : ℝ) + 1 / 2) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) -
         (∑' l : ℕ, ((l : ℝ) + 1 / 2) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2)) := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hu_sc := u_vec_scaled_memLp D A hlam1 hlam_sep
  have hKu_sc' := K_op_scaled_memLp D A hlam1 hlam_sep (u_vec D A)
  have hr_pos : 0 < D.radius j := D.radius_pos j
  set r : ℝ := D.radius j
  set c_r : ℂ := ((r ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)
  have hcr_norm_sq : ‖c_r‖ ^ 2 = r⁻¹ := by
    have hnn : 0 ≤ r ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hr_pos.le _
    rw [show ‖c_r‖ = r ^ (-(1 / 2 : ℝ)) by
      simp only [c_r, Complex.norm_real, Real.norm_of_nonneg hnn]]
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr_pos.le]
    norm_num [Real.rpow_neg_one]
  have hu_l1 := exp_decay_fiber_l1_bridge hlam1 hu_sc ⟨j, hj⟩
  have hu_m1 := exp_decay_fiber_moment_l1 hlam1 hu_sc ⟨j, hj⟩
  have hu_m2 := exp_decay_fiber_moment_l2 hlam1 hu_sc ⟨j, hj⟩
  have hKu_l1 := exp_decay_fiber_l1_bridge hlam1 hKu_sc' ⟨j, hj⟩
  have hKu_m1 := exp_decay_fiber_moment_l1 hlam1 hKu_sc' ⟨j, hj⟩
  have hKu_m2 := exp_decay_fiber_moment_l2 hlam1 hKu_sc' ⟨j, hj⟩
  have hu_k_l2 : Summable (fun k : ℕ => (k : ℝ) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => by
      have : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      nlinarith [sq_nonneg ‖u_vec D A (⟨j, hj⟩, k)‖]) hu_m2
  have hKu_k_l2 : Summable (fun k : ℕ => (k : ℝ) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖ ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => by
      have : (k : ℝ) ≤ (k : ℝ) + 1 := by linarith
      nlinarith [sq_nonneg ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, k)‖]) hKu_m2
  let c_u_conj : ℕ → ℂ := fun k => starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k))
  let c_Ku_conj : ℕ → ℂ := fun k => starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k))
  let c_u : ℕ → ℂ := fun k => u_vec D A (⟨j, hj⟩, k)
  let c_Ku : ℕ → ℂ := fun k => (K_op D A (u_vec D A)) (⟨j, hj⟩, k)
  have hcu_conj_l1 : Summable (fun k : ℕ => ‖c_u_conj k‖) := by simpa [c_u_conj] using hu_l1
  have hcu_conj_m1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c_u_conj k‖) := by simpa [c_u_conj] using hu_m1
  have hcu_conj_m2 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c_u_conj k‖ ^ 2) := by simpa [c_u_conj] using hu_m2
  have hcu_conj_k : Summable (fun k : ℕ => (k : ℝ) * ‖c_u_conj k‖ ^ 2) := by simpa [c_u_conj] using hu_k_l2
  have hcKu_conj_l1 : Summable (fun k : ℕ => ‖c_Ku_conj k‖) := by simpa [c_Ku_conj] using hKu_l1
  have hcKu_conj_m1 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c_Ku_conj k‖) := by simpa [c_Ku_conj] using hKu_m1
  have hcKu_conj_m2 : Summable (fun k : ℕ => ((k : ℝ) + 1) * ‖c_Ku_conj k‖ ^ 2) := by simpa [c_Ku_conj] using hKu_m2
  obtain ⟨haq_l1, haq_d1, haq_d2⟩ :=
    fourier_int_coeff_summable (c_r := c_r) hcu_conj_l1 hcu_conj_m1 hcu_conj_m2
      hcKu_conj_l1 hcKu_conj_m1 hcKu_conj_m2
  obtain ⟨haH_l1, haH_d1, haH_d2⟩ :=
    fourier_int_coeff_summable (c_r := c_r) hKu_l1 hKu_m1 hKu_m2 hu_l1 hu_m1 hu_m2
  have hq_fourier : ∀ θ : ℝ, q_hl D A (radialPoint D j θ 0) =
      ∑' m : ℤ, fourierIntCoeff c_r c_u_conj c_Ku_conj m * Complex.exp ((m : ℂ) * (θ : ℂ) * I) := by
    intro θ
    rw [q_hl_boundary_fourier D A hj θ]
    exact (fourier_int_eval_split (c_r := c_r) hcu_conj_l1 hcKu_conj_l1 θ).symm
  have hH_fourier : ∀ θ : ℝ, H_hl D A (radialPoint D j θ 0) =
      ∑' m : ℤ, fourierIntCoeff c_r c_Ku c_u m * Complex.exp ((m : ℂ) * (θ : ℂ) * I) := by
    intro θ
    rw [H_hl_boundary_fourier D A hj θ]
    exact (fourier_int_eval_split (c_r := c_r) hKu_l1 hu_l1 θ).symm
  have hint_q := boundary_normal_deriv_integral_of_fourier D A hlam1 hj
    (q_hl_holomorphic_scaled D A hlam1 hlam_sep) haq_l1 haq_d1 haq_d2 hq_fourier
  have hint_H := boundary_normal_deriv_integral_of_fourier D A hlam1 hj
    (H_hl_holomorphic_scaled D A hlam1 hlam_sep) haH_l1 haH_d1 haH_d2 hH_fourier
  have hopen := isOpen_scaledDomain D A lam
  have hrad_cont : Continuous (fun θ : ℝ => radialPoint D j θ 0) := by
    unfold radialPoint
    exact continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))
  have hrad_mem : ∀ θ : ℝ, radialPoint D j θ 0 ∈ scaledDomain D A lam :=
    fun θ => radialPoint_mem_scaledDomain D A hlam1 hj θ
  have hu_cont : Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * I)) :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hq_int : IntervalIntegrable (fun θ : ℝ =>
      (deriv (q_hl D A) (radialPoint D j θ 0) * Complex.exp ((θ : ℂ) * I) *
        starRingEnd ℂ (q_hl D A (radialPoint D j θ 0))).re) MeasureTheory.volume 0 (2 * π) := by
    refine (Complex.continuous_re.comp (((((q_hl_holomorphic_scaled D A hlam1 hlam_sep).deriv
      hopen).continuousOn.comp_continuous hrad_cont hrad_mem).mul hu_cont).mul
      (Complex.continuous_conj.comp
        ((q_hl_holomorphic_scaled D A hlam1 hlam_sep).continuousOn.comp_continuous hrad_cont
          hrad_mem)))).intervalIntegrable 0 (2 * π)
  have hH_int : IntervalIntegrable (fun θ : ℝ =>
      (deriv (H_hl D A) (radialPoint D j θ 0) * Complex.exp ((θ : ℂ) * I) *
        starRingEnd ℂ (H_hl D A (radialPoint D j θ 0))).re) MeasureTheory.volume 0 (2 * π) := by
    refine (Complex.continuous_re.comp (((((H_hl_holomorphic_scaled D A hlam1 hlam_sep).deriv
      hopen).continuousOn.comp_continuous hrad_cont hrad_mem).mul hu_cont).mul
      (Complex.continuous_conj.comp
        ((H_hl_holomorphic_scaled D A hlam1 hlam_sep).continuousOn.comp_continuous hrad_cont
          hrad_mem)))).intervalIntegrable 0 (2 * π)
  have hsplit : (∫ θ in (0 : ℝ)..(2 * π), Psi_hl_normalDeriv D A j hj θ) =
      2 * ((2 * π / r) * ∑' m : ℤ, (m : ℝ) * ‖fourierIntCoeff c_r c_u_conj c_Ku_conj m‖ ^ 2 -
           (2 * π / r) * ∑' m : ℤ, (m : ℝ) * ‖fourierIntCoeff c_r c_Ku c_u m‖ ^ 2) := by
    unfold Psi_hl_normalDeriv
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hq_int hH_int,
      hint_q, hint_H]
  have hsum_q : (∑' m : ℤ, (m : ℝ) * ‖fourierIntCoeff c_r c_u_conj c_Ku_conj m‖ ^ 2) =
      r⁻¹ * ((∑' k : ℕ, (k : ℝ) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) -
             (∑' l : ℕ, ((l : ℝ) + 1) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2)) := by
    simpa [c_u_conj, c_Ku_conj] using fourier_int_weighted_sum hcr_norm_sq hcu_conj_k hcKu_conj_m2
  have hsum_H : (∑' m : ℤ, (m : ℝ) * ‖fourierIntCoeff c_r c_Ku c_u m‖ ^ 2) =
      r⁻¹ * ((∑' l : ℕ, (l : ℝ) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2) -
             (∑' k : ℕ, ((k : ℝ) + 1) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2)) := by
    simpa [c_Ku, c_u] using fourier_int_weighted_sum hcr_norm_sq hKu_k_l2 hu_m2
  have hcombine_u :
      (∑' k : ℕ, (k : ℝ) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) +
      (∑' k : ℕ, ((k : ℝ) + 1) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) =
      2 * ∑' k : ℕ, ((k : ℝ) + 1 / 2) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2 := by
    rw [← hu_k_l2.tsum_add hu_m2, ← tsum_mul_left]
    refine tsum_congr fun k => by ring
  have hcombine_Ku :
      (∑' l : ℕ, ((l : ℝ) + 1) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2) +
      (∑' l : ℕ, (l : ℝ) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2) =
      2 * ∑' l : ℕ, ((l : ℝ) + 1 / 2) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2 := by
    rw [← hKu_m2.tsum_add hKu_k_l2, ← tsum_mul_left]
    refine tsum_congr fun l => by ring
  rw [hsplit, hsum_q, hsum_H]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have hr_ne : r ≠ 0 := hr_pos.ne'
  have hdiff :
      ((∑' k : ℕ, (k : ℝ) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) -
       (∑' l : ℕ, ((l : ℝ) + 1) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2)) -
      ((∑' l : ℕ, (l : ℝ) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2) -
       (∑' k : ℕ, ((k : ℝ) + 1) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2)) =
      2 * ((∑' k : ℕ, ((k : ℝ) + 1 / 2) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) -
           (∑' l : ℕ, ((l : ℝ) + 1 / 2) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2)) := by
    linarith [hcombine_u, hcombine_Ku]
  calc
    (r / (4 * π)) * (2 * ((2 * π / r) * (r⁻¹ *
        ((∑' k : ℕ, (k : ℝ) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) -
         (∑' l : ℕ, ((l : ℝ) + 1) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2))) -
      (2 * π / r) * (r⁻¹ *
        ((∑' l : ℕ, (l : ℝ) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2) -
         (∑' k : ℕ, ((k : ℝ) + 1) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2)))))
        = (1 / r) * (((∑' k : ℕ, (k : ℝ) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) -
           (∑' l : ℕ, ((l : ℝ) + 1) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2)) -
          ((∑' l : ℕ, (l : ℝ) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2) -
           (∑' k : ℕ, ((k : ℝ) + 1) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2))) := by
          field_simp [hpi_ne, hr_ne]; ring
    _ = (1 / r) * (2 * ((∑' k : ℕ, ((k : ℝ) + 1 / 2) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) -
         (∑' l : ℕ, ((l : ℝ) + 1 / 2) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2))) := by
          rw [hdiff]
    _ = (2 / r) * ((∑' k : ℕ, ((k : ℝ) + 1 / 2) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) -
         (∑' l : ℕ, ((l : ℝ) + 1 / 2) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2)) := by
          ring

/-- Uniform quadratic Taylor remainder bound for `t ↦ t ^ α` around `t = 1`:
for `α ≥ 1/2`, `δ ≥ 0`, and `t ∈ [1/2, 1 + δ]`,
`|t ^ α - 1 - α * (t - 1)| ≤ 4 * α ^ 2 * (1 + δ) ^ α * (t - 1) ^ 2`. -/
private lemma rpow_taylor_bound {α δ t : ℝ} (hα : 1 / 2 ≤ α) (hδ : 0 ≤ δ)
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

private lemma summable_prod_of_fintype_nonneg_bridge {F β : Type*} [Fintype F]
    {f : F × β → ℝ} (hf0 : ∀ p, 0 ≤ f p) (hf : ∀ i : F, Summable (fun b : β => f (i, b))) :
    Summable f := by
  classical
  have hbound : ∀ s : Finset (F × β), ∑ p ∈ s, f p ≤ ∑ i : F, ∑' b : β, f (i, b) := by
    intro s
    let t : Finset β := s.image Prod.snd
    have hsub : s ⊆ Finset.univ ×ˢ t := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_univ p.1, Finset.mem_image_of_mem Prod.snd hp⟩
    calc
      ∑ p ∈ s, f p ≤ ∑ p ∈ Finset.univ ×ˢ t, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf0 p)
      _ = ∑ i : F, ∑ b ∈ t, f (i, b) := Finset.sum_product _ _ _
      _ ≤ ∑ i : F, ∑' b : β, f (i, b) :=
        Finset.sum_le_sum fun i _ => (hf i).sum_le_tsum t (fun b _ => hf0 (i, b))
  exact summable_of_sum_le (fun p => hf0 p) hbound

private def diskIdxProdEquiv_bridge (n : ℕ) (A : Finset (Fin n)) :
    (({ j : Fin n // j ∈ A } × { i : Fin n // i ∈ A }) × (ℕ × ℕ)) ≃
      (DiskIdx n A × DiskIdx n A) where
  toFun p := ((p.1.1, p.2.2), (p.1.2, p.2.1))
  invFun q := ((q.1.1, q.2.1), (q.2.2, q.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exponent of `r_j` in `K_entry D A ((a, l), (b, k))`. -/
private def alphaExp {n : ℕ} {A : Finset (Fin n)} (j : Fin n)
    (p : DiskIdx n A × DiskIdx n A) : ℝ :=
  if p.1.1.1 = j ∧ p.2.1.1 ≠ j then (p.1.2 : ℝ) + 1 / 2
  else if p.1.1.1 ≠ j ∧ p.2.1.1 = j then (p.2.2 : ℝ) + 1 / 2
  else 0

private lemma W_entry_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ a b : Fin n, a ≠ b → lam * (D.radius a + D.radius b) < dist (D.center a) (D.center b)) :
    Summable (fun p : DiskIdx n A × DiskIdx n A =>
      (lam ^ (alphaExp j p) * ‖K_entry D A p‖) ^ 2) := by
  have hlam0 : 0 < lam := by linarith
  rw [← (diskIdxProdEquiv_bridge n A).summable_iff]
  refine summable_prod_of_fintype_nonneg_bridge (fun _ => sq_nonneg _) fun ab => ?_
  dsimp only [Function.comp_def]
  rcases ab with ⟨a, b⟩
  by_cases hab : a.1 = b.1
  · have hzero : (fun kl : ℕ × ℕ =>
        (lam ^ (alphaExp j (diskIdxProdEquiv_bridge n A ((a, b), kl))) *
          ‖K_entry D A (diskIdxProdEquiv_bridge n A ((a, b), kl))‖) ^ 2) = fun _ => (0 : ℝ) := by
      funext kl
      simp [diskIdxProdEquiv_bridge, K_entry, hab]
    rw [hzero]; exact summable_zero
  · by_cases haj : a.1 = j
    · have hbj : b.1 ≠ j := fun h => hab (haj.trans h.symm)
      have heq : (fun kl : ℕ × ℕ =>
          (lam ^ (alphaExp j (diskIdxProdEquiv_bridge n A ((a, b), kl))) *
            ‖K_entry D A (diskIdxProdEquiv_bridge n A ((a, b), kl))‖) ^ 2) =
          fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center a.1) (D.center b.1)
            (D.radius b.1) (lam * D.radius a.1)‖ ^ 2 := by
        funext kl
        change (lam ^ (alphaExp j ((a, kl.2), (b, kl.1))) *
            ‖K_entry D A ((a, kl.2), (b, kl.1))‖) ^ 2 = _
        have hal : alphaExp j ((a, kl.2), (b, kl.1)) = (kl.2 : ℝ) + 1 / 2 := by
          simp [alphaExp, haj, hbj]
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
            (lam ^ (alphaExp j (diskIdxProdEquiv_bridge n A ((a, b), kl))) *
              ‖K_entry D A (diskIdxProdEquiv_bridge n A ((a, b), kl))‖) ^ 2) =
            fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center a.1) (D.center b.1)
              (lam * D.radius b.1) (D.radius a.1)‖ ^ 2 := by
          funext kl
          change (lam ^ (alphaExp j ((a, kl.2), (b, kl.1))) *
              ‖K_entry D A ((a, kl.2), (b, kl.1))‖) ^ 2 = _
          have hal : alphaExp j ((a, kl.2), (b, kl.1)) = (kl.1 : ℝ) + 1 / 2 := by
            simp [alphaExp, haj, hbj]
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
            (lam ^ (alphaExp j (diskIdxProdEquiv_bridge n A ((a, b), kl))) *
              ‖K_entry D A (diskIdxProdEquiv_bridge n A ((a, b), kl))‖) ^ 2) =
            fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center a.1) (D.center b.1)
              (D.radius b.1) (D.radius a.1)‖ ^ 2 := by
          funext kl
          change (lam ^ (alphaExp j ((a, kl.2), (b, kl.1))) *
              ‖K_entry D A ((a, kl.2), (b, kl.1))‖) ^ 2 = _
          have hal : alphaExp j ((a, kl.2), (b, kl.1)) = 0 := by simp [alphaExp, haj, hbj]
          rw [hal, Real.rpow_zero, one_mul]
          simp [K_entry, hab]
        rw [heq]
        have hsep : D.radius b.1 + D.radius a.1 < dist (D.center a.1) (D.center b.1) := by
          rw [add_comm]; exact D.disjoint a.1 b.1 hab
        exact (hlEntry_sq_summable_and_le (D.radius_pos b.1) (D.radius_pos a.1) hsep).1

/-- Scaling identity for `K_entry` when the `j`-th radius is updated from `r₀` to `r`. -/
private lemma K_entry_withRadius_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) {r : ℝ} (hr_pos : 0 < r)
    (hr_sep : ∀ k, k ≠ j → r + D.radius k < dist (D.center j) (D.center k))
    (p : DiskIdx n A × DiskIdx n A) :
    K_entry (D.withRadius j r hr_pos hr_sep) A p =
      (((r / D.radius j) ^ (alphaExp j p) : ℝ) : ℂ) * K_entry D A p := by
  rcases p with ⟨⟨a, l⟩, ⟨b, k⟩⟩
  have hr₀ : 0 < D.radius j := D.radius_pos j
  by_cases hab : a.1 = b.1
  · simp [K_entry, hab]
  · by_cases haj : a.1 = j
    · have hbj : b.1 ≠ j := fun h => hab (haj.trans h.symm)
      have hal : alphaExp j ((a, l), (b, k)) = (l : ℝ) + 1 / 2 := by simp [alphaExp, haj, hbj]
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
      · have hal : alphaExp j ((a, l), (b, k)) = (k : ℝ) + 1 / 2 := by simp [alphaExp, haj, hbj]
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
      · have hal : alphaExp j ((a, l), (b, k)) = 0 := by simp [alphaExp, haj, hbj]
        rw [hal, Real.rpow_zero, Complex.ofReal_one, one_mul]
        simp [K_entry, hab, DiskFamily.withRadius, Function.update_of_ne haj,
          Function.update_of_ne hbj]

private lemma unionSet_withRadius_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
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

/-- Derivative kernel `∂_{r_j} K_entry D A` evaluated at `r_j = D.radius j`. -/
private def K'_entry_def {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    (p : DiskIdx n A × DiskIdx n A) : ℂ :=
  ((alphaExp j p / D.radius j : ℝ) : ℂ) * K_entry D A p

private lemma K'_entry_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) :
    Summable (fun p : DiskIdx n A × DiskIdx n A => ‖K'_entry_def D A j p‖ ^ 2) := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hW_hs := W_entry_hs D A j hlam1 hlam_sep
  let b_mid : ℝ := (1 + lam) / 2
  have hb1 : 1 < b_mid := by dsimp [b_mid]; linarith
  have hbl : b_mid < lam := by dsimp [b_mid]; linarith
  have hr₀_pos : 0 < D.radius j := D.radius_pos j
  let C₁ : ℝ := (1 / Real.log (lam / b_mid)) / D.radius j
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
    (hW_hs.mul_left (C₁ ^ 2))
  have hα0 : 0 ≤ alphaExp j p := by
    unfold alphaExp
    split_ifs <;> positivity
  have hlin := mul_rpow_le_const_mul_rpow hb1 hbl hα0
  have hb_ge : 1 ≤ b_mid ^ (alphaExp j p) := Real.one_le_rpow hb1.le hα0
  have hα_le : alphaExp j p ≤ (1 / Real.log (lam / b_mid)) * lam ^ (alphaExp j p) :=
    le_trans (le_mul_of_one_le_right hα0 hb_ge) hlin
  have hnorm : ‖K'_entry_def D A j p‖ ≤ C₁ * (lam ^ (alphaExp j p) * ‖K_entry D A p‖) := by
    rw [show ‖K'_entry_def D A j p‖ = (alphaExp j p / D.radius j) * ‖K_entry D A p‖ by
      simp only [K'_entry_def, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hα0 hr₀_pos.le)]]
    calc
      (alphaExp j p / D.radius j) * ‖K_entry D A p‖
          ≤ (((1 / Real.log (lam / b_mid)) * lam ^ (alphaExp j p)) / D.radius j) *
              ‖K_entry D A p‖ :=
            mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hα_le hr₀_pos.le)
              (norm_nonneg _)
      _ = C₁ * (lam ^ (alphaExp j p) * ‖K_entry D A p‖) := by dsimp [C₁]; ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rwa [mul_pow] at hsq

private def K'_op_def {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) :
    DiskHilbert n A →L[ℂ] DiskHilbert n A :=
  hsOp (K'_entry_def D A j) (K'_entry_hs D A j)

/-- General operator derivative of `r ↦ 1 + K(r)† K(r)` from `HasDerivAt K K' r₀`. -/
private lemma hasDerivAt_oneAddAdjointComp_of_hasDerivAt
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

private lemma hs_row_mul_summable {ι : Type*} {G : ι × ι → ℂ}
    (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2)) (x : lp (fun _ : ι => ℂ) 2) (q : ι) :
    Summable (fun ik : ι => G (q, ik) * x ik) := by
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun ik => ?_)
    (((hG.prod_factor q).add (lp2_summable_norm_sq_bridge x)).div_const 2))
  rw [norm_mul]
  nlinarith [sq_nonneg (‖G (q, ik)‖ - ‖x ik‖)]

/-- Operator-norm differentiability of `r ↦ K_op (D.withRadius j r) A` at `r = D.radius j`. -/
private lemma hasDerivAt_Kfun_radius {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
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
    HasDerivAt Kfun (K'_op_def D A j) (D.radius j) := by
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
  have hW_hs := W_entry_hs D A j hlam1 hlam_sep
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
        (lam ^ (alphaExp j p) * ‖K_entry D A p‖) ^ 2)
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
    ((((r / r₀) ^ (alphaExp j p) - 1 - alphaExp j p * (r / r₀ - 1) : ℝ) : ℂ)) * K_entry D A p
  set M_err : ℝ := 4 * (4 / (Real.log (lam / (1 + δ))) ^ 2) / r₀ ^ 2 * (r - r₀) ^ 2
  have hM_nn : 0 ≤ M_err := by positivity
  have hE_bd : ∀ p : DiskIdx n A × DiskIdx n A,
      ‖E p‖ ≤ M_err * (lam ^ (alphaExp j p) * ‖K_entry D A p‖) := by
    intro p
    by_cases hα0 : alphaExp j p = 0
    · simp only [E, hα0, Real.rpow_zero, sub_self, zero_mul, Complex.ofReal_zero, norm_zero]
      positivity
    · have hα_half : 1 / 2 ≤ alphaExp j p := by
        unfold alphaExp at hα0 ⊢
        split_ifs at hα0 ⊢
        · linarith [Nat.cast_nonneg (α := ℝ) p.1.2]
        · linarith [Nat.cast_nonneg (α := ℝ) p.2.2]
        · exact (hα0 rfl).elim
      have htay := rpow_taylor_bound hα_half hδ_pos.le ht1 ht2
      have hsq_rpow := sq_mul_rpow_le_const_mul_rpow (α := alphaExp j p) h1δ_gt1 h1δ_lt_lam
        (by linarith)
      have htr : (r / r₀ - 1) ^ 2 = (r - r₀) ^ 2 / r₀ ^ 2 := by
        have : r / r₀ - 1 = (r - r₀) / r₀ := by field_simp [hr₀_pos.ne']
        rw [this, div_pow]
      rw [show ‖E p‖ = |(r / r₀) ^ (alphaExp j p) - 1 - alphaExp j p * (r / r₀ - 1)| *
          ‖K_entry D A p‖ by simp only [E, norm_mul, Complex.norm_real, Real.norm_eq_abs]]
      calc
        |(r / r₀) ^ (alphaExp j p) - 1 - alphaExp j p * (r / r₀ - 1)| * ‖K_entry D A p‖
            ≤ (4 * (alphaExp j p) ^ 2 * (1 + δ) ^ (alphaExp j p) * (r / r₀ - 1) ^ 2) *
                ‖K_entry D A p‖ := mul_le_mul_of_nonneg_right htay (norm_nonneg _)
        _ = 4 * ((alphaExp j p) ^ 2 * (1 + δ) ^ (alphaExp j p)) *
              ((r - r₀) ^ 2 / r₀ ^ 2) * ‖K_entry D A p‖ := by rw [htr]; ring
        _ ≤ 4 * ((4 / (Real.log (lam / (1 + δ))) ^ 2) * lam ^ (alphaExp j p)) *
              ((r - r₀) ^ 2 / r₀ ^ 2) * ‖K_entry D A p‖ := by
              have hnn : 0 ≤ (r - r₀) ^ 2 / r₀ ^ 2 := by positivity
              have h1 := mul_le_mul_of_nonneg_left hsq_rpow (by norm_num : (0 : ℝ) ≤ 4)
              have h2 := mul_le_mul_of_nonneg_right h1 hnn
              exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ = M_err * (lam ^ (alphaExp j p) * ‖K_entry D A p‖) := by dsimp [M_err]; ring
  have hE_hs : Summable (fun p : DiskIdx n A × DiskIdx n A => ‖E p‖ ^ 2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) (hW_hs.mul_left (M_err ^ 2))
    have hsq := pow_le_pow_left₀ (norm_nonneg _) (hE_bd p) 2
    rwa [mul_pow] at hsq
  have hOp_eq : Kfun r - Kfun r₀ - (r - r₀) • K'_op_def D A j = hsOp E hE_hs := by
    apply ContinuousLinearMap.ext
    intro x
    ext q
    let hr_pos_r : 0 < r := lt_trans (by rw [hr_min_eq]; exact half_pos hr₀_pos) hr_in.1
    let Dr := D.withRadius j r hr_pos_r (hsep r hr_in)
    have hK_r_eq : Kfun r = K_op Dr A := by simp only [Kfun, hr_in, ↓reduceDIte, Dr]
    rw [sub_apply, sub_apply, smul_apply, hK_r_eq, hK_r₀]
    simp only [lp.coeFn_sub, lp.coeFn_smul, Pi.sub_apply, Pi.smul_apply, Complex.real_smul,
      K_op_apply, K'_op_def, hsOp_apply]
    have hrow_r := hs_row_mul_summable (K_entry_hs Dr A) x q
    have hrow_0 := hs_row_mul_summable (K_entry_hs D A) x q
    have hrow_d : Summable (fun ik : DiskIdx n A =>
        ((r - r₀ : ℝ) : ℂ) * (K'_entry_def D A j (q, ik) * x ik)) :=
      (hs_row_mul_summable (K'_entry_hs D A j) x q).mul_left _
    rw [← tsum_mul_left, ← hrow_r.tsum_sub hrow_0, ← (hrow_r.sub hrow_0).tsum_sub hrow_d]
    refine tsum_congr fun ik => ?_
    rw [K_entry_withRadius_eq D A j hr_pos_r (hsep r hr_in) (q, ik)]
    have hscalar : ((r : ℂ) - (r₀ : ℂ)) * ((alphaExp j (q, ik) / D.radius j : ℝ) : ℂ) =
        ((alphaExp j (q, ik) * (r / r₀ - 1) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_sub, ← Complex.ofReal_mul]
      congr 1
      have : D.radius j = r₀ := rfl
      rw [this]
      field_simp [hr₀_pos.ne']
    simp only [E, K'_entry_def, Complex.ofReal_sub, Complex.ofReal_one]
    linear_combination -hscalar * K_entry D A (q, ik) * x ik
  have hE_norm : ‖Kfun r - Kfun r₀ - (r - r₀) • K'_op_def D A j‖ ≤ C₂ * (r - r₀) ^ 2 := by
    rw [hOp_eq]
    refine le_trans (hsOp_norm_le E hE_hs) ?_
    have htsum_le : (∑' p : DiskIdx n A × DiskIdx n A, ‖E p‖ ^ 2) ≤
        M_err ^ 2 * ∑' p : DiskIdx n A × DiskIdx n A,
          (lam ^ (alphaExp j p) * ‖K_entry D A p‖) ^ 2 := by
      rw [← tsum_mul_left]
      refine hE_hs.tsum_le_tsum (fun p => ?_) (hW_hs.mul_left (M_err ^ 2))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (hE_bd p) 2
      rwa [mul_pow] at hsq
    calc
      Real.sqrt (∑' p, ‖E p‖ ^ 2)
          ≤ Real.sqrt (M_err ^ 2 * ∑' p, (lam ^ (alphaExp j p) * ‖K_entry D A p‖) ^ 2) :=
            Real.sqrt_le_sqrt htsum_le
      _ = M_err * Real.sqrt (∑' p, (lam ^ (alphaExp j p) * ‖K_entry D A p‖) ^ 2) := by
            rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hM_nn]
      _ = C₂ * (r - r₀) ^ 2 := by dsimp [C₂, M_err]; ring
  have hr_sub_ne : r - r₀ ≠ 0 := sub_ne_zero.mpr hr_ne
  have hslope_eq : slope Kfun r₀ r - K'_op_def D A j =
      (r - r₀)⁻¹ • (Kfun r - Kfun r₀ - (r - r₀) • K'_op_def D A j) := by
    symm
    rw [smul_sub, smul_smul, inv_mul_cancel₀ hr_sub_ne, one_smul, slope_def_module]
  rw [dist_eq_norm, hslope_eq, norm_smul, Real.norm_eq_abs, abs_inv]
  have hpos_abs : 0 < |r - r₀| := abs_pos.mpr hr_sub_ne
  calc
    |r - r₀|⁻¹ * ‖Kfun r - Kfun r₀ - (r - r₀) • K'_op_def D A j‖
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

/-- Exact weighted-norm identity for the Feynman–Hellmann radius derivative term:
`2 Re(⟪u₀, v'⟫ - ⟪K' u₀, K₀ u₀⟫) = (2 / r_j) (∑ (k+1/2) ‖u_{j,k}‖² - ∑ (l+1/2) ‖(Ku)_{j,l}‖²)`. -/
private lemma weighted_inner_diff_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) (hj : j ∈ A) :
    let v'_vec : DiskHilbert n A :=
      (((2 * Real.sqrt (D.radius j))⁻¹ : ℝ) : ℂ) • lp.single 2 (⟨j, hj⟩, 0) (1 : ℂ)
    2 * ((⟪u_vec D A, v'_vec⟫_ℂ).re -
      (⟪K'_op_def D A j (u_vec D A), K_op D A (u_vec D A)⟫_ℂ).re) =
    (2 / D.radius j) *
      ((∑' k : ℕ, ((k : ℝ) + 1 / 2) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) -
       (∑' l : ℕ, ((l : ℝ) + 1 / 2) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2)) := by
  intro v'_vec
  set r₀ : ℝ := D.radius j
  have hr₀_pos : 0 < r₀ := D.radius_pos j
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  let b_mid : ℝ := (1 + lam) / 2
  have hb1 : 1 < b_mid := by dsimp [b_mid]; linarith
  have hbl : b_mid < lam := by dsimp [b_mid]; linarith
  have hu_sc := u_vec_scaled_memLp D A hlam1 hlam_sep
  have hKu_sc := K_op_scaled_memLp D A hlam1 hlam_sep (u_vec D A)
  have hweighted_mem : ∀ (c : DiskIdx n A → ℂ),
      Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2 →
      Memℓp (fun p : DiskIdx n A =>
        if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * c p else 0) 2 := by
    intro c hc
    rw [lp2_memLp_iff_bridge]
    refine summable_prod_of_fintype_nonneg_bridge (fun _ => sq_nonneg _) fun a => ?_
    by_cases haj : a.1 = j
    · have ha_eq : a = ⟨j, hj⟩ := Subtype.ext haj
      subst ha_eq
      obtain ⟨C, _hC0, hC⟩ := exp_decay_norm_le_bridge hlam1 hc
      have hgeom : Summable (fun k : ℕ => (b_mid⁻¹) ^ k) :=
        summable_geometric_of_lt_one (inv_nonneg.mpr (by linarith : 0 ≤ b_mid))
          (inv_lt_one_of_one_lt₀ hb1)
      let M : ℝ := C ^ 2 * (4 / (Real.log (lam / b_mid)) ^ 2) * lam ^ (-(1 / 2 : ℝ))
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_) (hgeom.mul_left M)
      simp only [↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1 / 2), mul_pow]
      have hck := hC (⟨j, hj⟩, k)
      have hsq_rpow := sq_mul_rpow_le_const_mul_rpow hb1 hbl (α := (k : ℝ) + 1 / 2)
        (by positivity)
      have hb0 : 0 < b_mid := by linarith
      have hlam0 : 0 < lam := by linarith
      have hck2 : ‖c (⟨j, hj⟩, k)‖ ^ 2 ≤ C ^ 2 * lam ^ (-(2 * ((k : ℝ) + 1 / 2))) := by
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
          (pow_le_pow_left₀ (inv_nonneg.mpr hlam0.le)
            (inv_anti₀ hb0 hbl.le) k) (Real.rpow_nonneg hlam0.le _)
      have hb_ge1 : 1 ≤ b_mid ^ ((k : ℝ) + 1 / 2) := Real.one_le_rpow hb1.le (by positivity)
      have hk2 : ((k : ℝ) + 1 / 2) ^ 2 ≤
          (4 / (Real.log (lam / b_mid)) ^ 2) * lam ^ ((k : ℝ) + 1 / 2) :=
        le_trans (le_mul_of_one_le_right (sq_nonneg _) hb_ge1) hsq_rpow
      calc
        ((k : ℝ) + 1 / 2) ^ 2 * ‖c (⟨j, hj⟩, k)‖ ^ 2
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
  let Nu₀ : DiskHilbert n A := ⟨_, hweighted_mem (u_vec D A) hu_sc⟩
  let NKu₀ : DiskHilbert n A := ⟨_, hweighted_mem (K_op D A (u_vec D A)) hKu_sc⟩
  have hNu_apply : ∀ p : DiskIdx n A,
      Nu₀ p = if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * u_vec D A p else 0 :=
    fun _ => rfl
  have hNKu_apply : ∀ p : DiskIdx n A,
      NKu₀ p = if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * (K_op D A (u_vec D A)) p else 0 :=
    fun _ => rfl
  have hcomm : (r₀ : ℂ) • (K'_op_def D A j (u_vec D A)) = NKu₀ + K_op D A Nu₀ := by
    ext ⟨a, l⟩
    simp only [lp.coeFn_smul, lp.coeFn_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      K'_op_def, hsOp_apply, K_op_apply, hNu_apply, hNKu_apply]
    rw [← tsum_mul_left]
    by_cases haj : a.1 = j
    · simp only [haj, ↓reduceIte]
      have hzero_fn : ∀ ik : DiskIdx n A, K_entry D A ((a, l), ik) *
          (if ik.1.1 = j then (((ik.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * u_vec D A ik else 0) = 0 := by
        rintro ⟨b, k⟩
        by_cases hbj : b.1 = j
        · simp [K_entry, haj, hbj]
        · simp [hbj]
      simp only [hzero_fn, tsum_zero, add_zero]
      rw [← tsum_mul_left]
      refine tsum_congr fun ⟨b, k⟩ => ?_
      by_cases hbj : b.1 = j
      · simp [K'_entry_def, K_entry, haj, hbj]
      · have hal : alphaExp j ((a, l), (b, k)) = (l : ℝ) + 1 / 2 := by simp [alphaExp, haj, hbj]
        have hcancel : (r₀ : ℂ) * ((alphaExp j ((a, l), (b, k)) / D.radius j : ℝ) : ℂ) =
            (((l : ℝ) + 1 / 2 : ℝ) : ℂ) := by
          rw [hal, Complex.ofReal_div]
          have : (D.radius j : ℂ) = (r₀ : ℂ) := rfl
          rw [this]
          exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
        simp only [K'_entry_def]
        calc
          (r₀ : ℂ) * (((alphaExp j ((a, l), (b, k)) / D.radius j : ℝ) : ℂ) *
              K_entry D A ((a, l), (b, k)) * u_vec D A (b, k))
              = ((r₀ : ℂ) * ((alphaExp j ((a, l), (b, k)) / D.radius j : ℝ) : ℂ)) *
                  K_entry D A ((a, l), (b, k)) * u_vec D A (b, k) := by ring
          _ = (((l : ℝ) + 1 / 2 : ℝ) : ℂ) * (K_entry D A ((a, l), (b, k)) * u_vec D A (b, k)) := by
                rw [hcancel]; ring
    · simp only [haj, ↓reduceIte, zero_add]
      refine tsum_congr fun ⟨b, k⟩ => ?_
      by_cases hbj : b.1 = j
      · have hal : alphaExp j ((a, l), (b, k)) = (k : ℝ) + 1 / 2 := by simp [alphaExp, haj, hbj]
        have hcancel : (r₀ : ℂ) * ((alphaExp j ((a, l), (b, k)) / D.radius j : ℝ) : ℂ) =
            (((k : ℝ) + 1 / 2 : ℝ) : ℂ) := by
          rw [hal, Complex.ofReal_div]
          have : (D.radius j : ℂ) = (r₀ : ℂ) := rfl
          rw [this]
          exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hr₀_pos.ne')
        simp only [K'_entry_def, hbj, ↓reduceIte]
        calc
          (r₀ : ℂ) * (((alphaExp j ((a, l), (b, k)) / D.radius j : ℝ) : ℂ) *
              K_entry D A ((a, l), (b, k)) * u_vec D A (b, k))
              = ((r₀ : ℂ) * ((alphaExp j ((a, l), (b, k)) / D.radius j : ℝ) : ℂ)) *
                  K_entry D A ((a, l), (b, k)) * u_vec D A (b, k) := by ring
          _ = K_entry D A ((a, l), (b, k)) *
                ((((k : ℝ) + 1 / 2 : ℝ) : ℂ) * u_vec D A (b, k)) := by
                rw [hcancel]; ring
      · have hal : alphaExp j ((a, l), (b, k)) = 0 := by simp [alphaExp, haj, hbj]
        simp [K'_entry_def, hal, hbj]
  let p₀ : DiskIdx n A := (⟨j, hj⟩, 0)
  have hNu_v : ⟪Nu₀, v_vec D A⟫_ℂ = ⟪u_vec D A, (r₀ : ℂ) • v'_vec⟫_ℂ := by
    rw [lp2_inner_eq_tsum_bridge, lp2_inner_eq_tsum_bridge]
    have hL : (∑' p : DiskIdx n A, starRingEnd ℂ (Nu₀ p) * v_vec D A p) =
        starRingEnd ℂ (Nu₀ p₀) * v_vec D A p₀ := by
      refine tsum_eq_single p₀ fun p hp => ?_
      rw [hNu_apply]
      by_cases hpj : p.1.1 = j
      · have hp2 : p.2 ≠ 0 := fun h0 => hp (Prod.ext (Subtype.ext hpj) h0)
        simp [v_vec_apply, hp2]
      · simp [hpj]
    have hR : (∑' p : DiskIdx n A, starRingEnd ℂ (u_vec D A p) * ((r₀ : ℂ) • v'_vec) p) =
        starRingEnd ℂ (u_vec D A p₀) * ((r₀ : ℂ) • v'_vec) p₀ := by
      refine tsum_eq_single p₀ fun p hp => ?_
      have hp' : p ≠ (⟨j, hj⟩, 0) := hp
      have hsingle0 : ((r₀ : ℂ) • v'_vec) p = 0 := by
        simp only [v'_vec, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single]
        rw [Pi.single_eq_of_ne hp']; ring
      rw [hsingle0, mul_zero]
    rw [hL, hR, hNu_apply]
    have hR_val : ((r₀ : ℂ) • v'_vec) p₀ = (r₀ : ℂ) * (((2 * Real.sqrt r₀)⁻¹ : ℝ) : ℂ) := by
      simp only [v'_vec, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp.coeFn_single, p₀, r₀]
      rw [Pi.single_eq_same]; ring
    rw [hR_val]
    simp only [p₀, ↓reduceIte, Nat.cast_zero, zero_add, map_mul, Complex.conj_ofReal,
      v_vec_apply]
    have hsqrt_eq : r₀ * (2 * Real.sqrt r₀)⁻¹ = (1 / 2 : ℝ) * Real.sqrt r₀ := by
      have hsq : Real.sqrt r₀ ≠ 0 := (Real.sqrt_pos.mpr hr₀_pos).ne'
      have hmul : Real.sqrt r₀ * Real.sqrt r₀ = r₀ := Real.mul_self_sqrt hr₀_pos.le
      field_simp [hsq]; linarith
    calc
      (((1 / 2 : ℝ) : ℂ) * starRingEnd ℂ (u_vec D A (⟨j, hj⟩, 0))) * (Real.sqrt r₀ : ℂ)
          = starRingEnd ℂ (u_vec D A (⟨j, hj⟩, 0)) * (((1 / 2 : ℝ) * Real.sqrt r₀ : ℝ) : ℂ) := by
            push_cast; ring
      _ = starRingEnd ℂ (u_vec D A (⟨j, hj⟩, 0)) * ((r₀ * (2 * Real.sqrt r₀)⁻¹ : ℝ) : ℂ) := by
            rw [hsqrt_eq]
      _ = starRingEnd ℂ (u_vec D A (⟨j, hj⟩, 0)) *
            ((r₀ : ℂ) * (((2 * Real.sqrt r₀)⁻¹ : ℝ) : ℂ)) := by
            push_cast; ring
  have hdiag_re : ∀ (x : DiskHilbert n A) (hx : Memℓp (fun p : DiskIdx n A =>
      if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * x p else 0) 2),
      (⟪(⟨_, hx⟩ : DiskHilbert n A), x⟫_ℂ).re =
        ∑' k : ℕ, ((k : ℝ) + 1 / 2) * ‖x (⟨j, hj⟩, k)‖ ^ 2 := by
    intro x hx
    let Nx : DiskHilbert n A := ⟨_, hx⟩
    have hNx_apply : ∀ p : DiskIdx n A,
        Nx p = if p.1.1 = j then (((p.2 : ℝ) + 1 / 2 : ℝ) : ℂ) * x p else 0 :=
      fun _ => rfl
    rw [lp2_inner_eq_tsum_bridge]
    have hsum_all : Summable (fun p : DiskIdx n A => starRingEnd ℂ (Nx p) * x p) := by
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
        (((lp2_summable_norm_sq_bridge Nx).add (lp2_summable_norm_sq_bridge x)).div_const 2))
      rw [norm_mul, RCLike.norm_conj]
      nlinarith [sq_nonneg (‖Nx p‖ - ‖x p‖)]
    rw [hsum_all.tsum_prod, tsum_fintype]
    have hsingle : (∑ a : { a : Fin n // a ∈ A },
        ∑' k : ℕ, starRingEnd ℂ (Nx (a, k)) * x (a, k)) =
        ∑' k : ℕ, starRingEnd ℂ (Nx (⟨j, hj⟩, k)) * x (⟨j, hj⟩, k) := by
      refine Finset.sum_eq_single (⟨j, hj⟩ : { a : Fin n // a ∈ A }) (fun a _ ha => ?_)
        (fun h => (h (Finset.mem_univ _)).elim)
      have haj : a.1 ≠ j := fun h => ha (Subtype.ext h)
      have hzero : ∀ k : ℕ, starRingEnd ℂ (Nx (a, k)) * x (a, k) = 0 := fun k => by
        rw [hNx_apply]; simp [haj]
      simp only [hzero, tsum_zero]
    rw [hsingle]
    have hterm : (fun k : ℕ => starRingEnd ℂ (Nx (⟨j, hj⟩, k)) * x (⟨j, hj⟩, k)) =
        fun k : ℕ => (((((k : ℝ) + 1 / 2) * ‖x (⟨j, hj⟩, k)‖ ^ 2 : ℝ) : ℂ)) := by
      funext k
      rw [hNx_apply]
      simp only [↓reduceIte, map_mul, Complex.conj_ofReal]
      have hsq : starRingEnd ℂ (x (⟨j, hj⟩, k)) * x (⟨j, hj⟩, k) =
          ((‖x (⟨j, hj⟩, k)‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_assoc, hsq, Complex.ofReal_mul]
    rw [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hNu_u := hdiag_re (u_vec D A) (hweighted_mem (u_vec D A) hu_sc)
  have hNKu_Ku := hdiag_re (K_op D A (u_vec D A)) (hweighted_mem (K_op D A (u_vec D A)) hKu_sc)
  have hK'Ku_inner : ⟪(r₀ : ℂ) • (K'_op_def D A j (u_vec D A)), K_op D A (u_vec D A)⟫_ℂ =
      ⟪NKu₀, K_op D A (u_vec D A)⟫_ℂ + ⟪Nu₀, v_vec D A⟫_ℂ - ⟪Nu₀, u_vec D A⟫_ℂ := by
    rw [hcomm, inner_add_left, ← ContinuousLinearMap.adjoint_inner_right]
    have hKadjKu : (K_op D A).adjoint (K_op D A (u_vec D A)) = v_vec D A - u_vec D A := by
      have hB := B_op_u_vec D A
      simp only [B_op_def, add_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.comp_apply] at hB
      exact eq_sub_of_add_eq' hB
    rw [hKadjKu, inner_sub_right]; ring
  have hmul_r₀ :
      r₀ * ((⟪u_vec D A, v'_vec⟫_ℂ).re -
        (⟪K'_op_def D A j (u_vec D A), K_op D A (u_vec D A)⟫_ℂ).re) =
      (∑' k : ℕ, ((k : ℝ) + 1 / 2) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) -
      (∑' l : ℕ, ((l : ℝ) + 1 / 2) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2) := by
    have h1 : (⟪u_vec D A, (r₀ : ℂ) • v'_vec⟫_ℂ).re = r₀ * (⟪u_vec D A, v'_vec⟫_ℂ).re := by
      rw [inner_smul_right, Complex.re_ofReal_mul]
    have h2 : (⟪(r₀ : ℂ) • (K'_op_def D A j (u_vec D A)), K_op D A (u_vec D A)⟫_ℂ).re =
        r₀ * (⟪K'_op_def D A j (u_vec D A), K_op D A (u_vec D A)⟫_ℂ).re := by
      rw [inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    rw [mul_sub, ← h1, ← h2, hK'Ku_inner, ← hNu_v, Complex.sub_re, Complex.add_re, hNu_u, hNKu_Ku]
    ring
  have hr₀_ne : r₀ ≠ 0 := hr₀_pos.ne'
  calc
    2 * ((⟪u_vec D A, v'_vec⟫_ℂ).re - (⟪K'_op_def D A j (u_vec D A), K_op D A (u_vec D A)⟫_ℂ).re)
        = (2 / r₀) * (r₀ * ((⟪u_vec D A, v'_vec⟫_ℂ).re -
            (⟪K'_op_def D A j (u_vec D A), K_op D A (u_vec D A)⟫_ℂ).re)) := by
          field_simp [hr₀_ne]
    _ = (2 / r₀) *
          ((∑' k : ℕ, ((k : ℝ) + 1 / 2) * ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) -
           (∑' l : ℕ, ((l : ℝ) + 1 / 2) * ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2)) := by
          rw [hmul_r₀]

/-- **Lemma 6.1 (Operator Radius Derivative / Hadamard Formula for `gammaCircle`)**:
for any finite pairwise disjoint disk family `D`, active subset `A`, and `j ∈ A`,
`∂_{r_j} gammaCircle(E_{A \ {j}} ∪ D(z_j, r))|_{r = r_j} = (r_j / (4π)) ∫_0^{2π} Psi_hl_normalDeriv`. -/
theorem hasDerivAt_gammaCircle_radius {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) (j : Fin n) (hj : j ∈ A) :
    HasDerivAt (fun r : ℝ => gammaCircle (D.unionSet (A.erase j) ∪ closedBall (D.center j) r))
      ((D.radius j / (4 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), Psi_hl_normalDeriv D A j hj θ)
      (D.radius j) := by
  rw [integral_Psi_hl_normalDeriv_eq_weighted_diff D A j hj]
  set r₀ : ℝ := D.radius j
  have hr₀_pos : 0 < r₀ := D.radius_pos j
  obtain ⟨lam₀, hlam₀_gt, hlam₀_sep⟩ := exists_scaling_factor D
  let lam : ℝ := (1 + lam₀) / 2
  have hlam1 : 1 < lam := by dsimp [lam]; linarith
  have hlam_lt : lam < lam₀ := by dsimp [lam]; linarith
  have hlam_pos : 0 < lam := by linarith
  let r_min : ℝ := r₀ / 2
  let r_max : ℝ := (lam₀ / lam) * r₀
  have hr_min_pos : 0 < r_min := half_pos hr₀_pos
  have hr_min_lt : r_min < r₀ := half_lt_self hr₀_pos
  have hr₀_lt_max : r₀ < r_max := by
    dsimp [r_max]
    have hq : 1 < lam₀ / lam := (one_lt_div hlam_pos).mpr hlam_lt
    nlinarith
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
  have hDr_self : ∀ hr : r₀ ∈ Ioo r_min r_max, D_r r₀ hr = D := by
    intro hr
    cases D with
    | mk center radius radius_pos disjoint =>
      simp only [D_r, DiskFamily.withRadius, r₀]
      congr 1; ext k
      by_cases hkj : k = j
      · subst hkj; simp
      · simp [Function.update_of_ne hkj]
  have hr₀_mem : r₀ ∈ Ioo r_min r_max := ⟨hr_min_lt, hr₀_lt_max⟩
  let Kfun : ℝ → (DiskHilbert n A →L[ℂ] DiskHilbert n A) :=
    fun r => if hr : r ∈ Ioo r_min r_max then K_op (D_r r hr) A else 0
  let Bfun : ℝ → (DiskHilbert n A →L[ℂ] DiskHilbert n A) :=
    fun r => oneAddAdjointComp (Kfun r)
  let vfun : ℝ → DiskHilbert n A :=
    fun r => if hr : r ∈ Ioo r_min r_max then v_vec (D_r r hr) A else 0
  let ufun : ℝ → DiskHilbert n A :=
    fun r => if hr : r ∈ Ioo r_min r_max then u_vec (D_r r hr) A else 0
  have hK_r₀ : Kfun r₀ = K_op D A := by simp only [Kfun, hr₀_mem, ↓reduceDIte, hDr_self hr₀_mem]
  have hB_r₀ : Bfun r₀ = B_op D A := by simp only [Bfun, hK_r₀]; rfl
  have hv_r₀ : vfun r₀ = v_vec D A := by simp only [vfun, hr₀_mem, ↓reduceDIte, hDr_self hr₀_mem]
  have hu_r₀ : ufun r₀ = u_vec D A := by simp only [ufun, hr₀_mem, ↓reduceDIte, hDr_self hr₀_mem]
  have hK_deriv : HasDerivAt Kfun (K'_op_def D A j) r₀ :=
    hasDerivAt_Kfun_radius D A j hlam1 hlam_lt hlam₀_sep rfl rfl hsep_of_mem
  let B'_op : DiskHilbert n A →L[ℂ] DiskHilbert n A :=
    (K'_op_def D A j).adjoint.comp (K_op D A) + (K_op D A).adjoint.comp (K'_op_def D A j)
  have hB_deriv : HasDerivAt Bfun B'_op r₀ := by
    have h := hasDerivAt_oneAddAdjointComp_of_hasDerivAt hK_deriv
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
  -- Continuity of `ufun` at `r₀`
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
        simp only [Bfun, Kfun, ufun, vfun, hr2, ↓reduceDIte]
        exact B_op_u_vec (D_r r hr2) A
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
        let S : DiskHilbert n A →L[ℂ] DiskHilbert n A := ((B_equiv (D_r r hr2) A).symm : DiskHilbert n A →L[ℂ] DiskHilbert n A)
        calc
          ‖S ((vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r₀))‖
              ≤ ‖S‖ * ‖(vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r₀)‖ :=
                S.le_opNorm _
          _ ≤ 1 * ‖(vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r₀)‖ :=
                mul_le_mul_of_nonneg_right (B_equiv_symm_norm_le (D_r r hr2) A) (norm_nonneg _)
          _ = ‖(vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r₀)‖ := one_mul _
          _ ≤ ‖vfun r - vfun r₀‖ + ‖(Bfun r - Bfun r₀) (ufun r₀)‖ := norm_sub_le _ _
          _ ≤ ‖vfun r - vfun r₀‖ + ‖Bfun r - Bfun r₀‖ * ‖ufun r₀‖ :=
                add_le_add le_rfl (ContinuousLinearMap.le_opNorm _ _)
      exact lt_of_le_of_lt hle hr1
    exact Metric.eventually_nhds_iff.mp hev
  -- Feynman–Hellmann derivative of `r ↦ (⟪ufun r, vfun r⟫_ℂ).re` at `r₀`
  have hinner_deriv : HasDerivAt (fun r : ℝ => ⟪ufun r, vfun r⟫_ℂ)
      (⟪u_vec D A, v'_vec⟫_ℂ + ⟪v'_vec, u_vec D A⟫_ℂ - ⟪B'_op (u_vec D A), u_vec D A⟫_ℂ) r₀ := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope_v := hasDerivAt_iff_tendsto_slope.mp hv_deriv
    have hslope_B := hasDerivAt_iff_tendsto_slope.mp hB_deriv
    have hu_tend : Tendsto ufun (𝓝[≠] r₀) (𝓝 (u_vec D A)) := by
      rw [← hu_r₀]; exact hu_cont.tendsto.mono_left nhdsWithin_le_nhds
    have hterm1 : Tendsto (fun r => ⟪ufun r, slope vfun r₀ r⟫_ℂ) (𝓝[≠] r₀)
        (𝓝 ⟪u_vec D A, v'_vec⟫_ℂ) := hu_tend.inner hslope_v
    have hterm2 : Tendsto (fun r => ⟪slope vfun r₀ r, u_vec D A⟫_ℂ) (𝓝[≠] r₀)
        (𝓝 ⟪v'_vec, u_vec D A⟫_ℂ) := hslope_v.inner tendsto_const_nhds
    have hBu_tend : Tendsto (fun r => (slope Bfun r₀ r) (ufun r)) (𝓝[≠] r₀)
        (𝓝 (B'_op (u_vec D A))) := by
      have heval : Continuous (fun p : (DiskHilbert n A →L[ℂ] DiskHilbert n A) × DiskHilbert n A =>
          p.1 p.2) := isBoundedBilinearMap_apply.continuous
      exact (heval.tendsto (B'_op, u_vec D A)).comp (hslope_B.prodMk_nhds hu_tend)
    have hterm3 : Tendsto (fun r => ⟪(slope Bfun r₀ r) (ufun r), u_vec D A⟫_ℂ) (𝓝[≠] r₀)
        (𝓝 ⟪B'_op (u_vec D A), u_vec D A⟫_ℂ) := hBu_tend.inner tendsto_const_nhds
    refine ((hterm1.add hterm2).sub hterm3).congr' ?_
    have hmem : ({r₀}ᶜ ∩ Ioo r_min r_max) ∈ 𝓝[≠] r₀ :=
      inter_mem_nhdsWithin _ (isOpen_Ioo.mem_nhds hr₀_mem)
    filter_upwards [hmem] with r ⟨_hr_ne, hr_in⟩
    have hBu_r : Bfun r (ufun r) = vfun r := by
      simp only [Bfun, Kfun, ufun, vfun, hr_in, ↓reduceDIte]
      exact B_op_u_vec (D_r r hr_in) A
    have hBu_0 : Bfun r₀ (ufun r₀) = vfun r₀ := by
      rw [hB_r₀, hu_r₀, hv_r₀]; exact B_op_u_vec D A
    have hB0_selfAdj : ∀ x y : DiskHilbert n A, ⟪x, B_op D A y⟫_ℂ = ⟪B_op D A x, y⟫_ℂ := by
      intro x y
      simp only [B_op_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
        inner_add_right, inner_add_left, ContinuousLinearMap.adjoint_inner_right,
        ContinuousLinearMap.adjoint_inner_left]
    have hdiff_inner : ⟪ufun r, vfun r⟫_ℂ - ⟪ufun r₀, vfun r₀⟫_ℂ =
        ⟪ufun r, vfun r - vfun r₀⟫_ℂ + ⟪vfun r - vfun r₀, u_vec D A⟫_ℂ -
        ⟪(Bfun r - Bfun r₀) (ufun r), u_vec D A⟫_ℂ := by
      have hstep1 : ⟪ufun r, vfun r⟫_ℂ - ⟪ufun r₀, vfun r₀⟫_ℂ =
          ⟪ufun r, vfun r - vfun r₀⟫_ℂ + ⟪ufun r - ufun r₀, vfun r₀⟫_ℂ := by
        rw [inner_sub_right, inner_sub_left]; ring
      have hstep2 : ⟪ufun r - ufun r₀, vfun r₀⟫_ℂ = ⟪Bfun r₀ (ufun r - ufun r₀), u_vec D A⟫_ℂ := by
        rw [← hBu_0, hB_r₀, hu_r₀, hB0_selfAdj]
      have hstep3 : Bfun r₀ (ufun r - ufun r₀) = (vfun r - vfun r₀) - (Bfun r - Bfun r₀) (ufun r) := by
        simp only [map_sub, sub_apply, hBu_r, hBu_0]; abel
      rw [hstep1, hstep2, hstep3, inner_sub_left]; ring
    symm
    rw [slope_def_module, hdiff_inner, smul_sub, smul_add]
    have hs1 : (r - r₀)⁻¹ • ⟪ufun r, vfun r - vfun r₀⟫_ℂ = ⟪ufun r, slope vfun r₀ r⟫_ℂ := by
      rw [slope_def_module, ← algebraMap_smul ℂ (r - r₀)⁻¹ (vfun r - vfun r₀),
        inner_smul_right, Complex.coe_algebraMap, Complex.real_smul]
    have hs2 : (r - r₀)⁻¹ • ⟪vfun r - vfun r₀, u_vec D A⟫_ℂ = ⟪slope vfun r₀ r, u_vec D A⟫_ℂ := by
      rw [slope_def_module, ← algebraMap_smul ℂ (r - r₀)⁻¹ (vfun r - vfun r₀),
        inner_smul_left, Complex.coe_algebraMap, Complex.conj_ofReal, Complex.real_smul]
    have hs3 : (r - r₀)⁻¹ • ⟪(Bfun r - Bfun r₀) (ufun r), u_vec D A⟫_ℂ =
        ⟪(slope Bfun r₀ r) (ufun r), u_vec D A⟫_ℂ := by
      rw [slope_def_module, smul_apply,
        ← algebraMap_smul ℂ (r - r₀)⁻¹ ((Bfun r - Bfun r₀) (ufun r)),
        inner_smul_left, Complex.coe_algebraMap, Complex.conj_ofReal, Complex.real_smul]
    rw [hs1, hs2, hs3]
  have hre_deriv : HasDerivAt (fun r : ℝ => (⟪ufun r, vfun r⟫_ℂ).re)
      (2 * ((⟪u_vec D A, v'_vec⟫_ℂ).re -
        (⟪K'_op_def D A j (u_vec D A), K_op D A (u_vec D A)⟫_ℂ).re)) r₀ := by
    have h1 : HasDerivAt (fun r : ℝ => (⟪ufun r, vfun r⟫_ℂ).re)
        (⟪u_vec D A, v'_vec⟫_ℂ + ⟪v'_vec, u_vec D A⟫_ℂ - ⟪B'_op (u_vec D A), u_vec D A⟫_ℂ).re r₀ :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt r₀ hinner_deriv
    have hconj : (⟪v'_vec, u_vec D A⟫_ℂ).re = (⟪u_vec D A, v'_vec⟫_ℂ).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    have hB' : (⟪B'_op (u_vec D A), u_vec D A⟫_ℂ).re =
        2 * (⟪K'_op_def D A j (u_vec D A), K_op D A (u_vec D A)⟫_ℂ).re := by
      have h1' : ⟪B'_op (u_vec D A), u_vec D A⟫_ℂ =
          ⟪K_op D A (u_vec D A), K'_op_def D A j (u_vec D A)⟫_ℂ +
          ⟪K'_op_def D A j (u_vec D A), K_op D A (u_vec D A)⟫_ℂ := by
        simp only [B'_op, add_apply, ContinuousLinearMap.comp_apply, inner_add_left,
          ContinuousLinearMap.adjoint_inner_left]
      have h2' : (⟪K_op D A (u_vec D A), K'_op_def D A j (u_vec D A)⟫_ℂ).re =
          (⟪K'_op_def D A j (u_vec D A), K_op D A (u_vec D A)⟫_ℂ).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      rw [h1', Complex.add_re, h2']; ring
    have hval : (⟪u_vec D A, v'_vec⟫_ℂ + ⟪v'_vec, u_vec D A⟫_ℂ -
          ⟪B'_op (u_vec D A), u_vec D A⟫_ℂ).re =
        2 * ((⟪u_vec D A, v'_vec⟫_ℂ).re -
          (⟪K'_op_def D A j (u_vec D A), K_op D A (u_vec D A)⟫_ℂ).re) := by
      rw [Complex.sub_re, Complex.add_re, hconj, hB']
      ring
    rwa [hval] at h1
  rw [weighted_inner_diff_eq D A j hj] at hre_deriv
  refine hre_deriv.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds hr₀_mem] with r hr
  rw [← unionSet_withRadius_eq D A hj (lt_trans hr_min_pos hr.1) (hsep_of_mem r hr),
    gammaCircle_unionSet, gamma_hl_eq_re_inner]
  simp only [ufun, vfun, hr, ↓reduceDIte, D_r]

/-!
## Part 5: Minimal Classical Interface `MinimalSchottkyFayPackage` & Construction `mkDiskSzegoHadamardData`
-/

/-- Minimal irreducible classical Riemann-surface / Garabedian inputs on circle domains
(replacing the 10-field `DiskSzegoHadamardData` with only 2 classical facts):
1. Garabedian (1949) nonvanishing of `q_hl` on `closure (D.unionSet A)ᶜ`;
2. Proposition 4.1 + Fay's `m = 2, 3` quadratic differential identity Eq. (5.1) on circle domains
   (whose positivity `K_w ≥ 0` is then PROVED in Lean via `PoissonSummationMultiDim` +
   `LatticeGaussianRSD`). -/
structure MinimalSchottkyFayPackage : Prop where
  q_hl_ne_zero :
    ∀ {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z : ℂ),
      z ∈ closure (D.unionSet A)ᶜ → q_hl D A z ≠ 0
  schottky_fay_radial_variation :
    ∀ {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (_ : i ∉ A)
      (R : ℝ) (_ : 0 < R) (_ : ∀ j ∈ A, R + D.radius j < dist (D.center i) (D.center j))
      (w : ℂ) (_ : w ∉ D.unionSet A ∪ closedBall (D.center i) R),
      ∀ t ∈ Set.Ioc (0 : ℝ) R,
        ∃ (g : ℕ) (T : Matrix (Fin g) (Fin g) ℝ) (_ : T.PosDef)
          (e_vec : Fin g → ℝ) (w_vec : ℝ → (Fin g → ℝ))
          (P_sq : ℝ → ℝ) (Ψ_val : ℝ) (K_w : ℝ → ℝ),
          0 < Ψ_val ∧
          (∀ θ, 0 ≤ P_sq θ) ∧
          (∀ θ, K_w θ = P_sq θ / Ψ_val +
            Ψ_val * (deriv (deriv (fun s : ℝ =>
              Real.log (riemannTheta (fun _ => false) (fun _ => false) T
                (fun k => ((e_vec + s • w_vec θ) k : ℂ))).re)) 0 -
              deriv (deriv (fun s : ℝ =>
                Real.log (riemannTheta (fun _ => false) (fun _ => false) T
                  (fun k => ((0 + s • w_vec θ) k : ℂ))).re)) 0)) ∧
          IntervalIntegrable K_w MeasureTheory.volume 0 (2 * Real.pi) ∧
          HasDerivAt (fun r : ℝ => PsiCircle (D.unionSet A ∪ closedBall (D.center i) r) w)
            (-(t / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), K_w θ) t

/-- Full construction of `DiskSzegoHadamardData` from `MinimalSchottkyFayPackage`, discharging
every analytic field via `HilbertHardyLaurent` and `PoissonSummationMultiDim`. -/
def mkDiskSzegoHadamardData (hSF : MinimalSchottkyFayPackage) : DiskSzegoHadamardData where
  Psi := PsiCircle
  Psi_empty := PsiCircle_empty
  Psi_single_disk := fun _ _ hr _ hw => PsiCircle_single_disk hr hw
  Psi_boundary_zero := fun D A _ hj θ => PsiCircle_boundary_zero D A hj θ
  Psi_hasDerivAt_radius_nonpos := by
    intro n D A i hi R hR hsep w hw t ht
    obtain ⟨g, T, hT, e_vec, w_vec, P_sq, Ψ_val, K_w, hΨ_pos, hP_nn, hK_eq, _hK_int, hderiv⟩ :=
      hSF.schottky_fay_radial_variation D A i hi R hR hsep w hw t ht
    have hK_nn : ∀ θ : ℝ, 0 ≤ K_w θ := by
      intro θ
      rw [hK_eq θ]
      have h1 : 0 ≤ P_sq θ / Ψ_val := div_nonneg (hP_nn θ) hΨ_pos.le
      have h2 : 0 ≤ deriv (deriv (fun s : ℝ =>
            Real.log (riemannTheta (fun _ => false) (fun _ => false) T
              (fun k => ((e_vec + s • w_vec θ) k : ℂ))).re)) 0 -
          deriv (deriv (fun s : ℝ =>
            Real.log (riemannTheta (fun _ => false) (fun _ => false) T
              (fun k => ((0 + s • w_vec θ) k : ℂ))).re)) 0 :=
        theta_log_hessian_sub_zero_nonneg hT e_vec (w_vec θ)
      exact add_nonneg h1 (mul_nonneg hΨ_pos.le h2)
    have hint_nn : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), K_w θ :=
      intervalIntegral.integral_nonneg (by positivity) (fun θ _ => hK_nn θ)
    have hnonpos : -(t / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), K_w θ ≤ 0 := by
      have ht_pos : 0 < t := ht.1
      have hcoeff : 0 ≤ t / (2 * Real.pi) := by positivity
      nlinarith
    exact ⟨-(t / (2 * Real.pi)) * ∫ θ in (0 : ℝ)..(2 * Real.pi), K_w θ, hnonpos, hderiv⟩
  Psi_tendsto_zero := fun D _ _ hi _ hw hwi => PsiCircle_tendsto_zero D hi hw hwi
  Psi_normalDeriv := fun D A j hj => Psi_hl_normalDeriv D A j hj
  Psi_hasDerivWithinAt_normal := fun D A _ hj θ => PsiCircle_hasDerivWithinAt_normal D A hj θ
  Psi_normalDeriv_integrable := fun D A _ hj => Psi_hl_normalDeriv_integrable D A hj
  hadamard_capacity_deriv := by
    intro n D A j hj
    have hgamma := hasDerivAt_gammaCircle_radius D A j hj
    obtain ⟨lam₀, hlam₀_gt, hlam₀_sep⟩ := exists_scaling_factor D
    let lam : ℝ := (1 + lam₀) / 2
    have hlam_pos : 0 < lam := by dsimp [lam]; linarith
    have hlam_lt : lam < lam₀ := by dsimp [lam]; linarith
    let r_min : ℝ := D.radius j / 2
    let r_max : ℝ := (lam₀ / lam) * D.radius j
    have hr₀_mem : D.radius j ∈ Ioo r_min r_max := by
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
    have hunion : Dr.unionSet A = D.unionSet (A.erase j) ∪ closedBall (D.center j) r :=
      unionSet_withRadius_eq D A hj hr_pos hr_sep
    rw [← hunion, gammaCircle_unionSet,
      analyticCapacity_eq_gamma_hl_of_q_ne_zero Dr A (hSF.q_hl_ne_zero Dr A)]

/-- **Strong submodularity for arbitrary finite families of pairwise disjoint disks**
directly from the 2-field `MinimalSchottkyFayPackage`. -/
theorem strong_submodularity_disks_from_minimal (hSF : MinimalSchottkyFayPackage)
    {n : ℕ} (D : DiskFamily n) (A B : Finset (Fin n)) :
    analyticCapacity (D.unionSet (A ∪ B)) + analyticCapacity (D.unionSet (A ∩ B)) ≤
      analyticCapacity (D.unionSet A) + analyticCapacity (D.unionSet B) :=
  strong_submodularity_disks (mkDiskSzegoHadamardData hSF) D A B

/-- **Global constant-one subadditivity of analytic capacity for ALL compact sets `E, F ⊆ ℂ`**
directly from `MinimalSchottkyFayPackage` and `YounsiRansfordTheorem71`. -/
theorem constant_one_subadditivity_from_minimal (hSF : MinimalSchottkyFayPackage)
    (hyr : YounsiRansfordTheorem71) {E F : Set ℂ} (hE : IsCompact E) (hF : IsCompact F) :
    analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F :=
  constant_one_subadditivity_all_compact (mkDiskSzegoHadamardData hSF) hyr hE hF

end

end AnalyticCapacitySubadditivity
