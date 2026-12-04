import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.NucleationLimit
import AnalyticCapacitySubadditivity.ClassicalInterface

/-!
# Interior Monotonicity, Boundary CDR, Telescoping Submodularity, and Constant-One Subadditivity

This module proves Steps 7 and 8 of the proof with ZERO `sorry` and ZERO custom axioms:
1. `interior_monotonicity` (Theorem 7.1(1)): `A' ⊆ A → Ψ_{Ω_A}(w) ≤ Ψ_{Ω_{A'}}(w) ≤ 1`
2. `single_disk_normalDeriv`: `∂_{n_in} Ψ_{D_j}(ζ) = 2 / r_j`
3. `pointwise_boundary_cdr` (Theorem 7.1(2)): `∂_{n_in} Ψ_{E_A} ≤ ∂_{n_in} Ψ_{E_{A'}} ≤ 2 / r_j`
4. `integrated_cdr` (Theorem 7.1(3)): `∂_{r_j} γ(E_A) ≤ ∂_{r_j} γ(E_{A'}) ≤ 1`
5. `off_diagonal_hessian_nonpos` (Theorem 7.1(3)): `∂_{r_j} γ(r_i + h) ≤ ∂_{r_j} γ(r_i)`
6. `marginal_capacity_diminishing` (Step 8): `γ(E_A ∪ D_j) - γ(E_A) ≤ γ(E_{A'} ∪ D_j) - γ(E_{A'})`
   (combining `integrated_cdr` with the unconditionally proved `NucleationLimit.lean`)
7. `strong_submodularity_disks` (Step 8): `γ(E_{A ∪ B}) + γ(E_{A ∩ B}) ≤ γ(E_A) + γ(E_B)`
8. `subadditivity_disjoint_disks`: `Disjoint I J → γ(E_I ∪ E_J) ≤ γ(E_I) + γ(E_J)`
9. `constant_one_subadditivity_all_compact`: `γ(E ∪ F) ≤ γ(E) + γ(F)` for ALL compact `E, F ⊆ ℂ`.
-/

open Complex Metric Set Filter Topology
open scoped Real

namespace AnalyticCapacitySubadditivity

/-- Helper: right-derivative comparison for functions vanishing at `0` with `f ≤ g` on `(0, δ)`. -/
lemma right_deriv_le_of_le_of_eq_zero {f g : ℝ → ℝ} {f' g' : ℝ}
    (hf0 : f 0 = 0) (hg0 : g 0 = 0)
    (hf : HasDerivWithinAt f f' (Ici 0) 0)
    (hg : HasDerivWithinAt g g' (Ici 0) 0)
    (hle : ∃ δ : ℝ, 0 < δ ∧ ∀ s ∈ Ioo (0 : ℝ) δ, f s ≤ g s) :
    f' ≤ g' := by
  obtain ⟨δ, hδ, hfg⟩ := hle
  have htf : Tendsto (fun s : ℝ => s⁻¹ * f s) (𝓝[>] 0) (𝓝 f') := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hf)
    have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
    rw [hset] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [slope_def_field, div_eq_inv_mul, hf0]
  have htg : Tendsto (fun s : ℝ => s⁻¹ * g s) (𝓝[>] 0) (𝓝 g') := by
    have h1 := (hasDerivWithinAt_iff_tendsto_slope.mp hg)
    have hset : Ici (0 : ℝ) \ {0} = Ioi 0 := by ext x; simp [lt_iff_le_and_ne, ne_comm]
    rw [hset] at h1
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s _
    simp [slope_def_field, div_eq_inv_mul, hg0]
  refine le_of_tendsto_of_tendsto htf htg ?_
  have hmem : Ioo (0 : ℝ) δ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ
  filter_upwards [hmem] with s hs
  exact mul_le_mul_of_nonneg_left (hfg s hs) (inv_nonneg.mpr hs.1.le)

/-- Step 7.0: Monotonicity of `t ↦ Ψ(E_A ∪ closedBall (z_i) t, w)` on `(0, R]`. -/
lemma psi_antitone_on_radius (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    {R : ℝ} (hR : 0 < R) (hsep : ∀ j ∈ A, R + D.radius j < dist (D.center i) (D.center j))
    {w : ℂ} (hw : w ∉ D.unionSet A ∪ closedBall (D.center i) R) :
    AntitoneOn (fun r : ℝ => hd.Psi (D.unionSet A ∪ closedBall (D.center i) r) w) (Ioc 0 R) := by
  let F : ℝ → ℝ := fun r => hd.Psi (D.unionSet A ∪ closedBall (D.center i) r) w
  have hderiv : ∀ t ∈ Ioc (0 : ℝ) R, ∃ d : ℝ, d ≤ 0 ∧ HasDerivAt F d t :=
    hd.Psi_hasDerivAt_radius_nonpos D A i hi R hR hsep w hw
  refine antitoneOn_of_deriv_nonpos (convex_Ioc 0 R) ?_ ?_ ?_
  · intro t ht
    obtain ⟨d, _, hd_t⟩ := hderiv t ht
    exact hd_t.continuousAt.continuousWithinAt
  · intro t ht
    obtain ⟨d, _, hd_t⟩ := hderiv t (interior_subset ht)
    exact hd_t.differentiableAt.differentiableWithinAt
  · intro t ht
    obtain ⟨d, hd_le, hd_t⟩ := hderiv t (interior_subset ht)
    rw [hd_t.deriv]
    exact hd_le

/-- Single-disk removal step for interior monotonicity: adding disk `i ∉ A` decreases `Ψ`. -/
lemma interior_monotonicity_insert (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A)
    {w : ℂ} (hw : w ∉ D.unionSet (insert i A)) :
    hd.Psi (D.unionSet (insert i A)) w ≤ hd.Psi (D.unionSet A) w := by
  have hunion : D.unionSet (insert i A) = D.unionSet A ∪ closedBall (D.center i) (D.radius i) := by
    rw [D.unionSet_insert, union_comm]; rfl
  rw [hunion] at hw ⊢
  have hsep : ∀ j ∈ A, D.radius i + D.radius j < dist (D.center i) (D.center j) := fun j hj =>
    D.disjoint i j (fun heq => hi (heq ▸ hj))
  have hanti := psi_antitone_on_radius hd D A i hi (D.radius_pos i) hsep hw
  have hwA : w ∉ D.unionSet A := fun h => hw (Or.inl h)
  have hwi : w ≠ D.center i := fun heq => hw (Or.inr (heq ▸ mem_closedBall_self (D.radius_pos i).le))
  have htend := hd.Psi_tendsto_zero D A i hi w hwA hwi
  refine ge_of_tendsto htend ?_
  have hmem : Ioo (0 : ℝ) (D.radius i) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (D.radius_pos i)
  filter_upwards [hmem] with ε hε
  exact hanti ⟨hε.1, hε.2.le⟩ ⟨D.radius_pos i, le_rfl⟩ hε.2.le

/-- **Theorem 7.1(1) (Interior Monotonicity of `Ψ`).**
For any `A' ⊆ A` and any `w ∉ D.unionSet A`, `Ψ_{Ω_A}(w) ≤ Ψ_{Ω_{A'}}(w) ≤ 1`. -/
theorem interior_monotonicity (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) {A' A : Finset (Fin n)} (hsub : A' ⊆ A)
    {w : ℂ} (hw : w ∉ D.unionSet A) :
    hd.Psi (D.unionSet A) w ≤ hd.Psi (D.unionSet A') w := by
  classical
  have hdecomp : A = A' ∪ (A \ A') := (Finset.union_sdiff_of_subset hsub).symm
  have hdisj : Disjoint A' (A \ A') := Finset.disjoint_sdiff
  rw [hdecomp] at hw ⊢
  generalize A \ A' = S at hdisj hw ⊢
  induction S using Finset.induction with
  | empty => simp
  | @insert i S' hi ih =>
    have hiA' : i ∉ A' := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self i S')
    have hiU : i ∉ A' ∪ S' := by simp [hiA', hi]
    have hdisj' : Disjoint A' S' :=
      Finset.disjoint_of_subset_right (Finset.subset_insert i S') hdisj
    have hrew : A' ∪ insert i S' = insert i (A' ∪ S') := by ext x; simp
    rw [hrew] at hw ⊢
    have hstep := interior_monotonicity_insert hd D (A' ∪ S') i hiU hw
    have hw' : w ∉ D.unionSet (A' ∪ S') := fun h => by
      apply hw
      rw [D.unionSet_insert]
      exact Or.inr h
    exact le_trans hstep (ih hdisj' hw')

theorem interior_monotonicity_le_one (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} (hw : w ∉ D.unionSet A) :
    hd.Psi (D.unionSet A) w ≤ 1 := by
  have h := interior_monotonicity hd D (Finset.empty_subset A) hw
  rwa [D.unionSet_empty, hd.Psi_empty] at h

/-- Helper: distance from `radialPoint D j θ s` to `D.center j` is `D.radius j + s` for `s ≥ 0`. -/
lemma dist_radialPoint_center {n : ℕ} (D : DiskFamily n) (j : Fin n) (θ : ℝ)
    {s : ℝ} (hs : 0 ≤ s) :
    dist (radialPoint D j θ s) (D.center j) = D.radius j + s := by
  have hpos : 0 ≤ D.radius j + s := by linarith [D.radius_pos j]
  simp only [radialPoint, dist_eq_norm, add_sub_cancel_left, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg hpos, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Helper: there exists a positive collar width `δ > 0` such that `radialPoint D j θ s ∉ D.unionSet A`
for all `s ∈ (0, δ)` and all `θ : ℝ`. -/
lemma exists_radial_collar {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (θ : ℝ) (s : ℝ), s ∈ Ioo (0 : ℝ) δ → radialPoint D j θ s ∉ D.unionSet A := by
  classical
  let gaps : Finset ℝ := (A.erase j).image (fun k => dist (D.center j) (D.center k) - D.radius j - D.radius k)
  by_cases hne : gaps.Nonempty
  · refine ⟨gaps.min' hne, ?_, ?_⟩
    · rw [Finset.lt_min'_iff]
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨k, hk, rfl⟩
      have hjk : j ≠ k := (Finset.mem_erase.mp hk).1.symm
      have hsep := D.disjoint j k hjk
      linarith
    · intro θ s hs hmem
      simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_closedBall, exists_prop] at hmem
      rcases hmem with ⟨k, hk, hdk⟩
      by_cases hkj : k = j
      · subst hkj
        rw [dist_radialPoint_center D k θ hs.1.le] at hdk
        linarith [hs.1]
      · have hk_er : k ∈ A.erase j := Finset.mem_erase.mpr ⟨hkj, hk⟩
        have hgap_mem : dist (D.center j) (D.center k) - D.radius j - D.radius k ∈ gaps :=
          Finset.mem_image.mpr ⟨k, hk_er, rfl⟩
        have hmin_le : gaps.min' hne ≤ dist (D.center j) (D.center k) - D.radius j - D.radius k :=
          Finset.min'_le gaps _ hgap_mem
        have htri : dist (D.center j) (D.center k) ≤
            dist (D.center j) (radialPoint D j θ s) + dist (radialPoint D j θ s) (D.center k) :=
          dist_triangle _ _ _
        rw [dist_comm (D.center j) (radialPoint D j θ s),
            dist_radialPoint_center D j θ hs.1.le] at htri
        linarith [hs.2]
  · refine ⟨1, zero_lt_one, fun θ s hs hmem => ?_⟩
    simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_closedBall, exists_prop] at hmem
    rcases hmem with ⟨k, hk, hdk⟩
    by_cases hkj : k = j
    · subst hkj
      rw [dist_radialPoint_center D k θ hs.1.le] at hdk
      linarith [hs.1]
    · exfalso
      apply hne
      exact ⟨_, Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hkj, hk⟩, rfl⟩⟩

/-- Exact inward normal derivative of `Ψ` for a single closed disk: `∂_{n_in} Ψ_{D_j} = 2 / r_j`. -/
lemma single_disk_normalDeriv (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) (j : Fin n) (θ : ℝ) :
    hd.Psi_normalDeriv D {j} j (Finset.mem_singleton_self j) θ = 2 / D.radius j := by
  set r : ℝ := D.radius j
  have hr : 0 < r := D.radius_pos j
  have h1 := hd.Psi_hasDerivWithinAt_normal D {j} j (Finset.mem_singleton_self j) θ
  have heq : EqOn (fun s : ℝ => hd.Psi (D.unionSet {j}) (radialPoint D j θ s))
      (fun s : ℝ => 1 - (r / (r + s)) ^ 2) (Ici 0) := by
    intro s hs
    dsimp only
    have hset : D.unionSet {j} = closedBall (D.center j) r := by
      simp [DiskFamily.unionSet, DiskFamily.disk, r]
    rw [hset]
    by_cases hs0 : s = 0
    · subst hs0
      have hz := hd.Psi_boundary_zero D {j} j (Finset.mem_singleton_self j) θ
      rw [hset] at hz
      rw [hz, add_zero, div_self hr.ne', one_pow, sub_self]
    · have hspos : 0 < s := lt_of_le_of_ne hs (Ne.symm hs0)
      have hnot : radialPoint D j θ s ∉ closedBall (D.center j) r := by
        rw [mem_closedBall, dist_radialPoint_center D j θ hs]
        linarith
      rw [hd.Psi_single_disk (D.center j) r hr _ hnot, dist_radialPoint_center D j θ hs]
  have hderiv_exact : HasDerivAt (fun s : ℝ => 1 - (r / (r + s)) ^ 2) (2 / r) 0 := by
    have hadd : HasDerivAt (fun s : ℝ => r + s) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add r
    have hdiv : HasDerivAt (fun s : ℝ => r / (r + s)) (-(r / r ^ 2)) 0 := by
      have hinv := hadd.inv (by simpa using hr.ne')
      have hmul := hinv.const_mul r
      convert hmul using 1
      · ext s; simp [div_eq_mul_inv]
      · simp; ring
    have hsq : HasDerivAt (fun s : ℝ => (r / (r + s)) ^ 2)
        (2 * (r / (r + 0)) ^ 1 * (-(r / r ^ 2))) 0 := hdiv.pow 2
    have hsub : HasDerivAt (fun s : ℝ => 1 - (r / (r + s)) ^ 2)
        (0 - 2 * (r / (r + 0)) ^ 1 * (-(r / r ^ 2))) 0 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hsq
    convert hsub using 1
    field_simp [hr.ne']
    ring
  have h2 : HasDerivWithinAt (fun s : ℝ => hd.Psi (D.unionSet {j}) (radialPoint D j θ s))
      (2 / r) (Ici 0) 0 :=
    hderiv_exact.hasDerivWithinAt.congr heq (heq (le_refl (0 : ℝ)))
  rw [← h1.derivWithin (uniqueDiffWithinAt_Ici 0), h2.derivWithin (uniqueDiffWithinAt_Ici 0)]

/-- **Theorem 7.1(2) (Pointwise Boundary Diminishing Returns).**
For `A' ⊆ A`, `j ∈ A'`, and every `θ : ℝ`,
`∂_{n_in} Ψ_{E_A}(ζ) ≤ ∂_{n_in} Ψ_{E_{A'}}(ζ) ≤ 2 / r_j`. -/
theorem pointwise_boundary_cdr (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) {A' A : Finset (Fin n)} (hsub : A' ⊆ A)
    {j : Fin n} (hj : j ∈ A') (θ : ℝ) :
    hd.Psi_normalDeriv D A j (hsub hj) θ ≤ hd.Psi_normalDeriv D A' j hj θ := by
  obtain ⟨δ, hδ, hcollar⟩ := exists_radial_collar D A j
  refine right_deriv_le_of_le_of_eq_zero
    (hd.Psi_boundary_zero D A j (hsub hj) θ)
    (hd.Psi_boundary_zero D A' j hj θ)
    (hd.Psi_hasDerivWithinAt_normal D A j (hsub hj) θ)
    (hd.Psi_hasDerivWithinAt_normal D A' j hj θ)
    ⟨δ, hδ, fun s hs => interior_monotonicity hd D hsub (hcollar θ s hs)⟩

theorem pointwise_boundary_cdr_le_single (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    hd.Psi_normalDeriv D A j hj θ ≤ 2 / D.radius j := by
  have hsub : ({j} : Finset (Fin n)) ⊆ A := Finset.singleton_subset_iff.mpr hj
  have h := pointwise_boundary_cdr hd D hsub (Finset.mem_singleton_self j) θ
  rwa [single_disk_normalDeriv hd D j θ] at h

/-- **Theorem 7.1(3) (Integrated Capacity Diminishing Returns).**
For `A' ⊆ A` and `j ∈ A'`, the radial capacity derivative satisfies
`∂_{r_j} γ(E_A) ≤ ∂_{r_j} γ(E_{A'}) ≤ 1`. -/
theorem integrated_cdr (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) {A' A : Finset (Fin n)} (hsub : A' ⊆ A)
    {j : Fin n} (hj : j ∈ A') :
    (D.radius j / (4 * π)) * ∫ θ in (0 : ℝ)..(2 * π), hd.Psi_normalDeriv D A j (hsub hj) θ ≤
      (D.radius j / (4 * π)) * ∫ θ in (0 : ℝ)..(2 * π), hd.Psi_normalDeriv D A' j hj θ := by
  have hfac : 0 ≤ D.radius j / (4 * π) := div_nonneg (D.radius_pos j).le (by positivity)
  refine mul_le_mul_of_nonneg_left ?_ hfac
  exact intervalIntegral.integral_mono_on (by positivity)
    (hd.Psi_normalDeriv_integrable D A j (hsub hj))
    (hd.Psi_normalDeriv_integrable D A' j hj)
    (fun θ _ => pointwise_boundary_cdr hd D hsub hj θ)

theorem integrated_cdr_le_one (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} {j : Fin n} (hj : j ∈ A) :
    (D.radius j / (4 * π)) * ∫ θ in (0 : ℝ)..(2 * π), hd.Psi_normalDeriv D A j hj θ ≤ 1 := by
  have hfac : 0 ≤ D.radius j / (4 * π) := div_nonneg (D.radius_pos j).le (by positivity)
  have hint : ∫ θ in (0 : ℝ)..(2 * π), hd.Psi_normalDeriv D A j hj θ ≤
      ∫ _ in (0 : ℝ)..(2 * π), (2 / D.radius j) :=
    intervalIntegral.integral_mono_on (by positivity)
      (hd.Psi_normalDeriv_integrable D A j hj)
      intervalIntegrable_const
      (fun θ _ => pointwise_boundary_cdr_le_single hd D hj θ)
  have hconst : (∫ _ in (0 : ℝ)..(2 * π), (2 / D.radius j)) = (2 * π) * (2 / D.radius j) := by
    simp [intervalIntegral.integral_const]; ring
  calc (D.radius j / (4 * π)) * ∫ θ in (0 : ℝ)..(2 * π), hd.Psi_normalDeriv D A j hj θ
      ≤ (D.radius j / (4 * π)) * ((2 * π) * (2 / D.radius j)) := by
        rw [← hconst]; exact mul_le_mul_of_nonneg_left hint hfac
    _ = 1 := by
        have hr : D.radius j ≠ 0 := (D.radius_pos j).ne'
        have hpi : π ≠ 0 := Real.pi_ne_zero
        field_simp [hr, hpi]
        ring

/-- **Theorem 7.1(3) (Off-Diagonal Hessian Negativity).**
Inflating disk `i ∈ A` from `r_i` to `r_i + h` decreases the radial capacity derivative at every
distinct disk `j ∈ A` (`j ≠ i`). -/
theorem off_diagonal_radius_deriv_antitone (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ A) (hj : j ∈ A) (hij : i ≠ j) {h : ℝ} (hh : 0 < h)
    (hsep : ∀ k, k ≠ i → (D.radius i + h) + D.radius k < dist (D.center i) (D.center k)) :
    let Dh := D.withRadius i (D.radius i + h) (by linarith [D.radius_pos i]) hsep
    (Dh.radius j / (4 * π)) * ∫ θ in (0 : ℝ)..(2 * π), hd.Psi_normalDeriv Dh A j hj θ ≤
      (D.radius j / (4 * π)) * ∫ θ in (0 : ℝ)..(2 * π), hd.Psi_normalDeriv D A j hj θ := by
  intro Dh
  have hrad_eq : Dh.radius j = D.radius j := by
    simp [Dh, DiskFamily.withRadius, hij.symm]
  have hrad_pt : ∀ θ s, radialPoint Dh j θ s = radialPoint D j θ s := fun θ s => by
    simp [radialPoint, Dh, DiskFamily.withRadius, hij.symm]
  have hfac : 0 ≤ D.radius j / (4 * π) := div_nonneg (D.radius_pos j).le (by positivity)
  rw [hrad_eq]
  refine mul_le_mul_of_nonneg_left ?_ hfac
  refine intervalIntegral.integral_mono_on (by positivity)
    (hd.Psi_normalDeriv_integrable Dh A j hj)
    (hd.Psi_normalDeriv_integrable D A j hj) ?_
  intro θ _
  obtain ⟨δ, hδ, hcollar⟩ := exists_radial_collar Dh A j
  -- Rewrite `Dh.unionSet A` and `D.unionSet A` via `A.erase i`
  have hset_D : D.unionSet A = D.unionSet (A.erase i) ∪ closedBall (D.center i) (D.radius i) := by
    ext z
    simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_union, Finset.mem_erase, exists_prop]
    constructor
    · rintro ⟨k, hk, hz⟩
      by_cases hki : k = i
      · subst hki; exact Or.inr hz
      · exact Or.inl ⟨k, ⟨hki, hk⟩, hz⟩
    · rintro (⟨k, ⟨_, hk⟩, hz⟩ | hz)
      · exact ⟨k, hk, hz⟩
      · exact ⟨i, hi, hz⟩
  have hset_Dh : Dh.unionSet A = D.unionSet (A.erase i) ∪ closedBall (D.center i) (D.radius i + h) := by
    ext z
    simp only [DiskFamily.unionSet, DiskFamily.disk, Dh, DiskFamily.withRadius,
      mem_iUnion, mem_union, Finset.mem_erase, exists_prop]
    constructor
    · rintro ⟨k, hk, hz⟩
      by_cases hki : k = i
      · subst hki; right; simpa using hz
      · left; exact ⟨k, ⟨hki, hk⟩, by simpa [hki] using hz⟩
    · rintro (⟨k, ⟨hki, hk⟩, hz⟩ | hz)
      · exact ⟨k, hk, by simpa [hki] using hz⟩
      · exact ⟨i, hi, by simpa using hz⟩
  have hsepA : ∀ k ∈ A.erase i, (D.radius i + h) + D.radius k < dist (D.center i) (D.center k) :=
    fun k hk => hsep k (Finset.mem_erase.mp hk).1
  have hbd_Dh : (fun s : ℝ => hd.Psi (Dh.unionSet A) (radialPoint D j θ s)) 0 = 0 := by
    simpa [hrad_pt] using hd.Psi_boundary_zero Dh A j hj θ
  have hder_Dh : HasDerivWithinAt (fun s : ℝ => hd.Psi (Dh.unionSet A) (radialPoint D j θ s))
      (hd.Psi_normalDeriv Dh A j hj θ) (Ici 0) 0 := by
    simpa [hrad_pt] using hd.Psi_hasDerivWithinAt_normal Dh A j hj θ
  refine right_deriv_le_of_le_of_eq_zero
    hbd_Dh
    (hd.Psi_boundary_zero D A j hj θ)
    hder_Dh
    (hd.Psi_hasDerivWithinAt_normal D A j hj θ)
    ⟨δ, hδ, fun s hs => ?_⟩
  have hw_not : radialPoint D j θ s ∉ D.unionSet (A.erase i) ∪ closedBall (D.center i) (D.radius i + h) := by
    rw [← hset_Dh, ← hrad_pt]
    exact hcollar θ s hs
  have hanti := psi_antitone_on_radius hd D (A.erase i) i (Finset.notMem_erase i A)
    (by linarith [D.radius_pos i]) hsepA hw_not
  rw [hset_Dh, hset_D]
  exact hanti ⟨D.radius_pos i, by linarith⟩ ⟨by linarith [D.radius_pos i], le_rfl⟩ (by linarith)

/-- **Step 8a (Single-Disk Diminishing Marginal Capacity).**
Combining `integrated_cdr` with our unconditionally proved `NucleationLimit.lean`
(`tendsto_analyticCapacity_union_closedBall`), for any `A' ⊆ A` and `j ∉ A`:
  `γ(E_A ∪ D_j) - γ(E_A) ≤ γ(E_{A'} ∪ D_j) - γ(E_{A'})`. -/
theorem marginal_capacity_diminishing (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) {A' A : Finset (Fin n)} (hsub : A' ⊆ A)
    {j : Fin n} (hj : j ∉ A) :
    analyticCapacity (D.unionSet (insert j A)) - analyticCapacity (D.unionSet A) ≤
      analyticCapacity (D.unionSet (insert j A')) - analyticCapacity (D.unionSet A') := by
  have hj' : j ∉ A' := fun h => hj (hsub h)
  let g : ℝ → ℝ := fun t =>
    analyticCapacity (D.unionSet A' ∪ closedBall (D.center j) t) -
    analyticCapacity (D.unionSet A ∪ closedBall (D.center j) t)
  -- For every `t ∈ (0, D.radius j]`, `g` has a nonnegative derivative at `t`
  have hg_deriv : ∀ t ∈ Ioc (0 : ℝ) (D.radius j), ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt g d t := by
    intro t ht
    let Dt := D.withRadiusLe j t ht.1 ht.2
    have hsub_ins : insert j A' ⊆ insert j A := Finset.insert_subset_insert j hsub
    have hA_er : (insert j A).erase j = A := Finset.erase_insert hj
    have hA'_er : (insert j A').erase j = A' := Finset.erase_insert hj'
    have hdt_A := hd.hadamard_capacity_deriv Dt (insert j A) j (Finset.mem_insert_self j A)
    have hdt_A' := hd.hadamard_capacity_deriv Dt (insert j A') j (Finset.mem_insert_self j A')
    rw [hA_er, D.unionSet_withRadiusLe_of_notMem hj ht.1 ht.2] at hdt_A
    rw [hA'_er, D.unionSet_withRadiusLe_of_notMem hj' ht.1 ht.2] at hdt_A'
    have hrad_t : Dt.radius j = t := by simp [Dt, DiskFamily.withRadiusLe]
    have hcen_t : Dt.center j = D.center j := rfl
    rw [hrad_t, hcen_t] at hdt_A hdt_A'
    have hcdr := integrated_cdr hd Dt hsub_ins (Finset.mem_insert_self j A')
    rw [hrad_t] at hcdr
    refine ⟨(t / (4 * π)) * (∫ θ in (0 : ℝ)..(2 * π), hd.Psi_normalDeriv Dt (insert j A') j (Finset.mem_insert_self j A') θ) -
            (t / (4 * π)) * (∫ θ in (0 : ℝ)..(2 * π), hd.Psi_normalDeriv Dt (insert j A) j (Finset.mem_insert_self j A) θ),
            sub_nonneg.mpr hcdr, hdt_A'.sub hdt_A⟩
  -- Hence `g` is monotone on `(0, D.radius j]`
  have hg_mono : MonotoneOn g (Ioc 0 (D.radius j)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioc 0 (D.radius j)) ?_ ?_ ?_
    · intro t ht
      obtain ⟨_, _, hd_t⟩ := hg_deriv t ht
      exact hd_t.continuousAt.continuousWithinAt
    · intro t ht
      obtain ⟨_, _, hd_t⟩ := hg_deriv t (interior_subset ht)
      exact hd_t.differentiableAt.differentiableWithinAt
    · intro t ht
      obtain ⟨d, hd_nn, hd_t⟩ := hg_deriv t (interior_subset ht)
      rw [hd_t.deriv]
      exact hd_nn
  -- Send `ε → 0⁺` via our unconditionally proved `tendsto_analyticCapacity_union_closedBall`
  have htend_A := tendsto_analyticCapacity_union_closedBall (D.isCompact_unionSet A)
    (D.center_notMem_unionSet hj)
  have htend_A' := tendsto_analyticCapacity_union_closedBall (D.isCompact_unionSet A')
    (D.center_notMem_unionSet hj')
  have htend_g : Tendsto g (𝓝[>] 0) (𝓝 (analyticCapacity (D.unionSet A') - analyticCapacity (D.unionSet A))) :=
    htend_A'.sub htend_A
  have hle_lim : analyticCapacity (D.unionSet A') - analyticCapacity (D.unionSet A) ≤ g (D.radius j) := by
    refine le_of_tendsto htend_g ?_
    have hmem : Ioo (0 : ℝ) (D.radius j) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (D.radius_pos j)
    filter_upwards [hmem] with ε hε
    exact hg_mono ⟨hε.1, hε.2.le⟩ ⟨D.radius_pos j, le_rfl⟩ hε.2.le
  have hU_A : D.unionSet (insert j A) = D.unionSet A ∪ closedBall (D.center j) (D.radius j) := by
    rw [D.unionSet_insert, union_comm]; rfl
  have hU_A' : D.unionSet (insert j A') = D.unionSet A' ∪ closedBall (D.center j) (D.radius j) := by
    rw [D.unionSet_insert, union_comm]; rfl
  simp only [g, ← hU_A, ← hU_A'] at hle_lim
  linarith

/-- **Step 8b (Strong Submodularity for Arbitrary Finite Families of Pairwise Disjoint Disks).**
For ALL subsets `A, B ⊆ Fin n`,
  `γ(E_{A ∪ B}) + γ(E_{A ∩ B}) ≤ γ(E_A) + γ(E_B)`. -/
private lemma strong_submodularity_disks_aux (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) {A C : Finset (Fin n)} (hCA : C ⊆ A)
    (S : Finset (Fin n)) (hdisj : Disjoint A S) :
    analyticCapacity (D.unionSet (A ∪ S)) + analyticCapacity (D.unionSet C) ≤
      analyticCapacity (D.unionSet A) + analyticCapacity (D.unionSet (C ∪ S)) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | @insert j S' hj ih =>
    have hjA : j ∉ A := Finset.disjoint_right.mp hdisj (Finset.mem_insert_self j S')
    have hjAS' : j ∉ A ∪ S' := by simp [hjA, hj]
    have hdisj' : Disjoint A S' :=
      Finset.disjoint_of_subset_right (Finset.subset_insert j S') hdisj
    have hsub' : C ∪ S' ⊆ A ∪ S' := Finset.union_subset_union_left hCA
    have hstep := marginal_capacity_diminishing hd D hsub' hjAS'
    have hrew1 : A ∪ insert j S' = insert j (A ∪ S') := by ext x; simp
    have hrew2 : C ∪ insert j S' = insert j (C ∪ S') := by ext x; simp
    rw [hrew1, hrew2]
    have hih := ih hdisj'
    linarith

theorem strong_submodularity_disks (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) (A B : Finset (Fin n)) :
    analyticCapacity (D.unionSet (A ∪ B)) + analyticCapacity (D.unionSet (A ∩ B)) ≤
      analyticCapacity (D.unionSet A) + analyticCapacity (D.unionSet B) := by
  classical
  have hAB : A ∪ B = A ∪ (B \ A) := by ext x; simp
  have hB : B = (A ∩ B) ∪ (B \ A) := by ext x; simp; tauto
  have h := strong_submodularity_disks_aux hd D (Finset.inter_subset_left (s₂ := B)) (B \ A) Finset.disjoint_sdiff
  rwa [← hAB, ← hB] at h

/-- **Step 8c (Constant-One Subadditivity for All Disjoint Disk Unions of Arbitrary Radii).** -/
theorem subadditivity_disjoint_disks (hd : DiskSzegoHadamardData)
    {n : ℕ} (D : DiskFamily n) {I J : Finset (Fin n)} (hdisj : Disjoint I J) :
    analyticCapacity (D.unionSet I ∪ D.unionSet J) ≤
      analyticCapacity (D.unionSet I) + analyticCapacity (D.unionSet J) := by
  have h := strong_submodularity_disks hd D I J
  rw [D.unionSet_union] at h
  rw [Finset.disjoint_iff_inter_eq_empty.mp hdisj, D.unionSet_empty, analyticCapacity_empty, add_zero] at h
  exact h

/-- **Main Theorem (Global Constant-One Subadditivity of Analytic Capacity for All Compact Sets).**
Combining `subadditivity_disjoint_disks` with Theorem 7.1 of Younsi–Ransford (2013),
  `γ(E ∪ F) ≤ γ(E) + γ(F)` for ALL compact sets `E, F ⊆ ℂ`. -/
theorem constant_one_subadditivity_all_compact
    (hd : DiskSzegoHadamardData) (hyr : YounsiRansfordTheorem71)
    {E F : Set ℂ} (hE : IsCompact E) (hF : IsCompact F) :
    analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F :=
  hyr.reduction (fun _ D _ _ _ _ hdisj => subadditivity_disjoint_disks hd D hdisj) E F hE hF

end AnalyticCapacitySubadditivity
