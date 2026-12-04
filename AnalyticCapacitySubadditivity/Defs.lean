import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.AbsMax

/-!
# Analytic Capacity: Core Definitions and Basic Properties

This module defines the analytic capacity `γ(K)` of a set `K ⊆ ℂ` directly from first principles
in Lean 4 / Mathlib and proves its fundamental properties unconditionally (zero `sorry`, zero axioms):
- `analyticCapacity_nonneg`: `0 ≤ γ(K)`
- `analyticCapacity_empty`: `γ(∅) = 0` (via Liouville's theorem)
- `analyticCapacity_le_radius`: `K ⊆ closedBall z₀ r → 0 ≤ r → γ(K) ≤ r`
- `analyticCapacity_closedBall`: `0 ≤ r → γ(closedBall z₀ r) = r`
- `analyticCapacity_mono`: `K₁ ⊆ K₂ → Bornology.IsBounded K₂ → γ(K₁) ≤ γ(K₂)`
- `DiskFamily`: pairwise disjoint finite family of closed disks in `ℂ`.
-/

open Complex Metric Set Filter Topology
open scoped Real

namespace AnalyticCapacitySubadditivity

/-- A function `f : ℂ → ℂ` is *admissible* for `K ⊆ ℂ` with derivative at infinity `c ∈ ℂ` if:
1. `f` is complex-differentiable on `Kᶜ`;
2. `‖f z‖ ≤ 1` for all `z ∈ Kᶜ`;
3. `z * f z → c` as `z → ∞` (along `cocompact ℂ`), which implies `f(z) → 0` at `∞`. -/
structure IsAdmissible (K : Set ℂ) (f : ℂ → ℂ) (c : ℂ) : Prop where
  diff : DifferentiableOn ℂ f Kᶜ
  norm_le : ∀ z ∈ Kᶜ, ‖f z‖ ≤ 1
  tendsto_infty : Tendsto (fun z : ℂ => z * f z) (cocompact ℂ) (𝓝 c)

/-- The set of real values `‖f'(∞)‖` attained by admissible functions on `Kᶜ`. -/
def admissibleValues (K : Set ℂ) : Set ℝ :=
  { x : ℝ | ∃ (f : ℂ → ℂ) (c : ℂ), IsAdmissible K f c ∧ x = ‖c‖ }

/-- Analytic capacity `γ(K) := sup { ‖f'(∞)‖ : f admissible for K }`. -/
noncomputable def analyticCapacity (K : Set ℂ) : ℝ :=
  sSup (admissibleValues K)

lemma isAdmissible_zero (K : Set ℂ) : IsAdmissible K (fun _ => 0) 0 where
  diff := differentiableOn_const 0
  norm_le _ _ := by simp
  tendsto_infty := by simp

lemma zero_mem_admissibleValues (K : Set ℂ) : (0 : ℝ) ∈ admissibleValues K :=
  ⟨fun _ => 0, 0, isAdmissible_zero K, by simp⟩

lemma admissibleValues_nonempty (K : Set ℂ) : (admissibleValues K).Nonempty :=
  ⟨0, zero_mem_admissibleValues K⟩

/-- Along `cocompact ℂ`, `‖z‖ ≥ B` holds eventually for any `B : ℝ`. -/
lemma eventually_norm_ge_cocompact (B : ℝ) : ∀ᶠ z : ℂ in cocompact ℂ, B ≤ ‖z‖ :=
  tendsto_norm_cocompact_atTop.eventually (eventually_ge_atTop B)

/-- Along `cocompact ℂ`, `z⁻¹ → 0`. -/
lemma tendsto_inv_cocompact : Tendsto (fun z : ℂ => z⁻¹) (cocompact ℂ) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h : Tendsto (fun z : ℂ => ‖z‖⁻¹) (cocompact ℂ) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop
  exact h.congr (fun z => (norm_inv z).symm)

/-- If `P` holds eventually along `cocompact ℂ`, there exists `B : ℝ` such that `B ≤ ‖z‖ → P z`. -/
lemma exists_norm_ge_of_eventually_cocompact {P : ℂ → Prop}
    (h : ∀ᶠ z : ℂ in cocompact ℂ, P z) :
    ∃ B : ℝ, ∀ z : ℂ, B ≤ ‖z‖ → P z := by
  rw [Filter.Eventually, mem_cocompact] at h
  obtain ⟨K, hK, hKP⟩ := h
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  refine ⟨max R 0 + 1, fun z hz => hKP ?_⟩
  intro hzK
  have h1 : ‖z‖ ≤ R := by simpa [mem_closedBall, dist_zero_right] using hR hzK
  linarith [le_max_left R 0]

/-- If `z * f z → c` at `∞`, then `f z → 0` at `∞`. -/
lemma tendsto_zero_of_tendsto_mul_cocompact {f : ℂ → ℂ} {c : ℂ}
    (htend : Tendsto (fun z : ℂ => z * f z) (cocompact ℂ) (𝓝 c)) :
    Tendsto f (cocompact ℂ) (𝓝 0) := by
  have hmul : Tendsto (fun z : ℂ => z⁻¹ * (z * f z)) (cocompact ℂ) (𝓝 (0 * c)) :=
    tendsto_inv_cocompact.mul htend
  rw [zero_mul] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_norm_ge_cocompact 1] with z hz
  have hne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; linarith
  field_simp [hne]

/-- If `z * f z → c` at `∞`, then `(z - z₀) * f z → c` at `∞` for any `z₀ ∈ ℂ`. -/
lemma tendsto_sub_mul_of_tendsto_mul_cocompact {f : ℂ → ℂ} {c : ℂ}
    (htend : Tendsto (fun z : ℂ => z * f z) (cocompact ℂ) (𝓝 c)) (z₀ : ℂ) :
    Tendsto (fun z : ℂ => (z - z₀) * f z) (cocompact ℂ) (𝓝 c) := by
  have hzero := tendsto_zero_of_tendsto_mul_cocompact htend
  have h1 : Tendsto (fun z : ℂ => z * f z - z₀ * f z) (cocompact ℂ) (𝓝 (c - z₀ * 0)) :=
    htend.sub ((tendsto_const_nhds (x := z₀)).mul hzero)
  simp only [mul_zero, sub_zero] at h1
  exact h1.congr (fun z => by ring)

/-- For any `f` holomorphic on `Kᶜ` with `K ⊆ ball z₀ R` (`R > 0`) and `z * f z → c` at `∞`,
the derivative at infinity equals `(2πi)⁻¹ ∮_{C(z₀, R)} f(ζ) dζ`. -/
theorem circleIntegral_eq_two_pi_I_mul_of_tendsto_infty
    {K : Set ℂ} {f : ℂ → ℂ} {c z₀ : ℂ} {R : ℝ}
    (hR : 0 < R) (hK : K ⊆ ball z₀ R)
    (hf : DifferentiableOn ℂ f Kᶜ)
    (htend : Tendsto (fun z : ℂ => z * f z) (cocompact ℂ) (𝓝 c)) :
    (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, R), f ζ) = c := by
  have hsub := tendsto_sub_mul_of_tendsto_mul_cocompact htend z₀
  have hconst : ∀ M : ℝ, R ≤ M → (∮ ζ in C(z₀, M), f ζ) = (∮ ζ in C(z₀, R), f ζ) := by
    intro M hRM
    have hsub_ann : closedBall z₀ M \ ball z₀ R ⊆ Kᶜ := fun z hz hk => hz.2 (hK hk)
    refine Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      hR hRM countable_empty (hf.mono hsub_ann).continuousOn ?_
    intro z hz
    have hopen : IsOpen (ball z₀ M \ closedBall z₀ R) :=
      isOpen_ball.sdiff isClosed_closedBall
    have hsub_open : ball z₀ M \ closedBall z₀ R ⊆ Kᶜ := fun w hw hk =>
      hw.2 (ball_subset_closedBall (hK hk))
    exact (hf.mono hsub_open).differentiableAt (hopen.mem_nhds hz.1)
  have hlim : Tendsto (fun M : ℝ => (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, M), f ζ)) atTop (𝓝 c) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rw [Metric.tendsto_nhds] at hsub
    obtain ⟨B, hB⟩ := exists_norm_ge_of_eventually_cocompact (hsub (ε / 2) (half_pos hε))
    refine ⟨max R (B + ‖z₀‖ + 1), fun M hM => ?_⟩
    have hRM : R ≤ M := le_trans (le_max_left _ _) hM
    have hMpos : 0 < M := lt_of_lt_of_le hR hRM
    have hMgt : B + ‖z₀‖ < M := by
      have := le_trans (le_max_right R (B + ‖z₀‖ + 1)) hM
      linarith
    have hci : (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, M), c / (ζ - z₀)) = c := by
      have h1 : (∮ ζ in C(z₀, M), (ζ - z₀)⁻¹ • c) = (2 * ↑π * I) • c :=
        Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
          countable_empty (mem_ball_self hMpos) continuousOn_const
          (fun _ _ => differentiableAt_const c)
      have h2 : (∮ ζ in C(z₀, M), c / (ζ - z₀)) = (2 * ↑π * I) • c := by
        convert h1 using 1
        refine circleIntegral.integral_congr hMpos.le (fun ζ _ => ?_)
        simp [div_eq_inv_mul, smul_eq_mul, mul_comm]
      rw [h2, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]), one_smul]
    have hint1 : CircleIntegrable f z₀ M := by
      have hsub_sp : sphere z₀ M ⊆ Kᶜ := fun ζ hζ hk => by
        have h1 : dist ζ z₀ < R := hK hk
        have h2 : dist ζ z₀ = M := hζ
        linarith
      exact (hf.mono hsub_sp).continuousOn.circleIntegrable hMpos.le
    have hint2 : CircleIntegrable (fun ζ : ℂ => c / (ζ - z₀)) z₀ M := by
      have hcont : ContinuousOn (fun ζ : ℂ => c / (ζ - z₀)) (sphere z₀ M) := by
        refine continuousOn_const.div (continuousOn_id.sub continuousOn_const) ?_
        intro ζ hζ
        rw [sub_ne_zero]
        intro heq
        rw [mem_sphere, heq, dist_self] at hζ
        linarith
      exact hcont.circleIntegrable hMpos.le
    have hrew : (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, M), f ζ) - c =
        (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, M), (f ζ - c / (ζ - z₀))) := by
      rw [circleIntegral.integral_sub hint1 hint2, smul_sub, hci]
    rw [dist_eq_norm, hrew]
    have hbd : ∀ ζ ∈ sphere z₀ M, ‖f ζ - c / (ζ - z₀)‖ ≤ (ε / 2) / M := by
      intro ζ hζ
      have hdist : ‖ζ - z₀‖ = M := by simpa [mem_sphere, dist_eq_norm] using hζ
      have hne : ζ - z₀ ≠ 0 := by
        intro h0
        rw [h0, norm_zero] at hdist
        linarith
      have hnorm_ge : B ≤ ‖ζ‖ := by
        have htri : ‖ζ - z₀‖ ≤ ‖ζ‖ + ‖z₀‖ := norm_sub_le ζ z₀
        linarith
      have hclose : ‖(ζ - z₀) * f ζ - c‖ < ε / 2 := by
        have := hB ζ hnorm_ge
        simpa [dist_eq_norm] using this
      have hfac : f ζ - c / (ζ - z₀) = ((ζ - z₀) * f ζ - c) / (ζ - z₀) := by
        field_simp [hne]
      rw [hfac, norm_div, hdist]
      exact div_le_div_of_nonneg_right hclose.le hMpos.le
    have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hMpos.le hbd
    have hsimp : M * ((ε / 2) / M) = ε / 2 := mul_div_cancel₀ (ε / 2) hMpos.ne'
    linarith
  have hlim_const : Tendsto (fun M : ℝ => (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, M), f ζ))
      atTop (𝓝 ((2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, R), f ζ))) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop R] with M hM
    rw [hconst M hM]
  exact tendsto_nhds_unique hlim_const hlim

/-- Cauchy estimate for any admissible function on a set `K ⊆ closedBall z₀ r`. -/
lemma IsAdmissible.norm_le_radius {K : Set ℂ} {f : ℂ → ℂ} {c z₀ : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hK : K ⊆ closedBall z₀ r) (hf : IsAdmissible K f c) :
    ‖c‖ ≤ r := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set R : ℝ := r + ε
  have hR : 0 < R := by linarith
  have hKR : K ⊆ ball z₀ R := fun z hz => by
    have h1 : dist z z₀ ≤ r := hK hz
    change dist z z₀ < r + ε
    linarith
  have heq := circleIntegral_eq_two_pi_I_mul_of_tendsto_infty hR hKR hf.diff hf.tendsto_infty
  rw [← heq]
  have hbd : ∀ ζ ∈ sphere z₀ R, ‖f ζ‖ ≤ 1 := fun ζ hζ => by
    refine hf.norm_le ζ ?_
    intro hk
    have h1 : dist ζ z₀ ≤ r := hK hk
    have h2 : dist ζ z₀ = R := hζ
    linarith
  have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbd
  simpa [R] using hle

/-- If `K` is bounded, then `admissibleValues K` is bounded above. -/
lemma admissibleValues_bddAbove {K : Set ℂ} (hK : Bornology.IsBounded K) :
    BddAbove (admissibleValues K) := by
  obtain ⟨r, hr⟩ := hK.subset_closedBall (0 : ℂ)
  refine ⟨max r 0, ?_⟩
  rintro x ⟨f, c, hf, rfl⟩
  have hK' : K ⊆ closedBall (0 : ℂ) (max r 0) :=
    hr.trans (closedBall_subset_closedBall (le_max_left r 0))
  exact hf.norm_le_radius (le_max_right r 0) hK'

/-- Analytic capacity is nonnegative for every bounded set `K ⊆ ℂ`. -/
theorem analyticCapacity_nonneg {K : Set ℂ} (hK : Bornology.IsBounded K) :
    0 ≤ analyticCapacity K :=
  le_csSup (admissibleValues_bddAbove hK) (zero_mem_admissibleValues K)

/-- Analytic capacity upper bound for admissible functions. -/
lemma norm_le_analyticCapacity {K : Set ℂ} {f : ℂ → ℂ} {c : ℂ}
    (hK : Bornology.IsBounded K) (hf : IsAdmissible K f c) :
    ‖c‖ ≤ analyticCapacity K :=
  le_csSup (admissibleValues_bddAbove hK) ⟨f, c, hf, rfl⟩

/-- Monotonicity of analytic capacity: `K₁ ⊆ K₂ → γ(K₁) ≤ γ(K₂)` (for bounded `K₂`). -/
theorem analyticCapacity_mono {K₁ K₂ : Set ℂ} (hsub : K₁ ⊆ K₂)
    (hK₂ : Bornology.IsBounded K₂) :
    analyticCapacity K₁ ≤ analyticCapacity K₂ := by
  refine csSup_le_csSup (admissibleValues_bddAbove hK₂) (admissibleValues_nonempty K₁) ?_
  rintro x ⟨f, c, hf, rfl⟩
  have hcompl : K₂ᶜ ⊆ K₁ᶜ := compl_subset_compl.mpr hsub
  exact ⟨f, c, ⟨hf.diff.mono hcompl, fun z hz => hf.norm_le z (hcompl hz), hf.tendsto_infty⟩, rfl⟩

/-- Upper bound `γ(K) ≤ r` whenever `K ⊆ closedBall z₀ r` (`r ≥ 0`). -/
theorem analyticCapacity_le_radius {K : Set ℂ} {z₀ : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hK : K ⊆ closedBall z₀ r) :
    analyticCapacity K ≤ r := by
  refine csSup_le (admissibleValues_nonempty K) ?_
  rintro x ⟨f, c, hf, rfl⟩
  exact hf.norm_le_radius hr hK

/-- Analytic capacity of the empty set is `0` (via Liouville's theorem). -/
theorem analyticCapacity_empty : analyticCapacity ∅ = 0 := by
  refine le_antisymm ?_ (analyticCapacity_nonneg Bornology.isBounded_empty)
  refine csSup_le (admissibleValues_nonempty ∅) ?_
  rintro x ⟨f, c, hf, rfl⟩
  have hdiff : Differentiable ℂ f := by
    rw [← differentiableOn_univ]
    simpa using hf.diff
  have hzero := tendsto_zero_of_tendsto_mul_cocompact hf.tendsto_infty
  have hconst := hdiff.eq_const_of_tendsto_cocompact hzero
  have hf0 : ∀ z, f z = 0 := fun z => congr_fun hconst z
  have ht0 : Tendsto (fun z : ℂ => z * f z) (cocompact ℂ) (𝓝 0) := by
    simp [hf0]
  have hc0 : c = 0 := tendsto_nhds_unique hf.tendsto_infty ht0
  simp [hc0]

/-- Exact analytic capacity of a closed disk: `γ(closedBall z₀ r) = r` for every `r ≥ 0`. -/
theorem analyticCapacity_closedBall (z₀ : ℂ) {r : ℝ} (hr : 0 ≤ r) :
    analyticCapacity (closedBall z₀ r) = r := by
  refine le_antisymm (analyticCapacity_le_radius hr Subset.rfl) ?_
  have hbdd : Bornology.IsBounded (closedBall z₀ r) := isBounded_closedBall
  let f : ℂ → ℂ := fun z => (r : ℂ) / (z - z₀)
  have hf : IsAdmissible (closedBall z₀ r) f (r : ℂ) := by
    refine ⟨?_, ?_, ?_⟩
    · refine differentiableOn_const _ |>.div (differentiableOn_id.sub (differentiableOn_const z₀)) ?_
      intro z hz
      rw [sub_ne_zero]
      intro heq
      apply hz
      rw [heq]
      exact mem_closedBall_self hr
    · intro z hz
      have hgt : r < dist z z₀ := by
        simpa [mem_closedBall, not_le] using hz
      have hnorm_gt : r < ‖z - z₀‖ := by simpa [dist_eq_norm] using hgt
      have hpos : 0 < ‖z - z₀‖ := lt_of_le_of_lt hr hnorm_gt
      simp only [f, norm_div, Complex.norm_real, Real.norm_of_nonneg hr]
      exact (div_le_one hpos).mpr hnorm_gt.le
    · have h1 : Tendsto (fun z : ℂ => (r : ℂ) * (1 - z₀ * z⁻¹)⁻¹) (cocompact ℂ)
          (𝓝 ((r : ℂ) * (1 - z₀ * 0)⁻¹)) := by
        refine (tendsto_const_nhds (x := (r : ℂ))).mul ?_
        refine Tendsto.inv₀ ?_ (by simp)
        exact (tendsto_const_nhds (x := (1 : ℂ))).sub
          ((tendsto_const_nhds (x := z₀)).mul tendsto_inv_cocompact)
      simp only [mul_zero, sub_zero, inv_one, mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_norm_ge_cocompact (‖z₀‖ + 1)] with z hzn
      have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; linarith [norm_nonneg z₀]
      have hsub0 : z - z₀ ≠ 0 := by
        intro h
        have : ‖z‖ = ‖z₀‖ := by rw [sub_eq_zero.mp h]
        linarith
      simp only [f]
      field_simp [hz0, hsub0]
  have hle := norm_le_analyticCapacity hbdd hf
  simpa [Complex.norm_real, Real.norm_of_nonneg hr] using hle

/-- A finite family of pairwise disjoint closed disks in `ℂ` of arbitrary positive radii. -/
structure DiskFamily (n : ℕ) where
  center : Fin n → ℂ
  radius : Fin n → ℝ
  radius_pos : ∀ j, 0 < radius j
  disjoint : ∀ i j, i ≠ j → radius i + radius j < dist (center i) (center j)

namespace DiskFamily

/-- The closed disk corresponding to index `j`. -/
def disk {n : ℕ} (D : DiskFamily n) (j : Fin n) : Set ℂ :=
  closedBall (D.center j) (D.radius j)

/-- The union `E_A = ⋃_{j ∈ A} D_j` for a subset `A ⊆ Fin n`. -/
def unionSet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) : Set ℂ :=
  ⋃ j ∈ A, D.disk j

/-- The exterior domain `Ω_A = ℂ \ E_A` (finite part of `ℂ̂ \ E_A`). -/
def domain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) : Set ℂ :=
  (D.unionSet A)ᶜ

lemma isCompact_unionSet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    IsCompact (D.unionSet A) :=
  A.isCompact_biUnion fun j _ => isCompact_closedBall (D.center j) (D.radius j)

lemma isBounded_unionSet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Bornology.IsBounded (D.unionSet A) :=
  (D.isCompact_unionSet A).isBounded

lemma unionSet_empty {n : ℕ} (D : DiskFamily n) :
    D.unionSet ∅ = ∅ := by
  simp [unionSet]

lemma unionSet_insert {n : ℕ} (D : DiskFamily n) (j : Fin n) (A : Finset (Fin n)) :
    D.unionSet (insert j A) = D.disk j ∪ D.unionSet A := by
  simp [unionSet]

lemma unionSet_union {n : ℕ} (D : DiskFamily n) (A B : Finset (Fin n)) :
    D.unionSet (A ∪ B) = D.unionSet A ∪ D.unionSet B := by
  ext z
  simp [unionSet, or_and_right, exists_or]

lemma center_notMem_unionSet {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) : D.center i ∉ D.unionSet A := by
  simp only [unionSet, disk, mem_iUnion, mem_closedBall, exists_prop, not_exists, not_and, not_le]
  intro j hj
  have hne : i ≠ j := fun h => hi (h ▸ hj)
  have hsep := D.disjoint i j hne
  linarith [D.radius_pos i]

end DiskFamily

end AnalyticCapacitySubadditivity
