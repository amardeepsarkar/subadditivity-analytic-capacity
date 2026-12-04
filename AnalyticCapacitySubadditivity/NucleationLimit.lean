import AnalyticCapacitySubadditivity.Defs

/-!
# Disk-Nucleation Limit for Analytic Capacity (Lemma 6.2(2))

This module proves unconditionally from Mathlib4 (zero `sorry`, zero axioms) that for EVERY
compact set `X ⊆ ℂ` and EVERY point `z₀ ∉ X`,
  `lim_{ε → 0⁺} γ(X ∪ closedBall z₀ ε) = γ(X)`.

The proof uses the exact CCW Cauchy integral decomposition
  `f₂(z) := (2πi)⁻¹ ∮_{|ζ - z₀| = 2ε} f(ζ) / (z - ζ) dζ`
  `f₁(z) := f(z) - f₂(z)` (continued across `ball z₀ δ` by `(2πi)⁻¹ ∮_{|ζ - z₀| = δ} f(ζ) / (ζ - z) dζ`),
Cauchy's annulus theorem (`circleIntegral_eq_of_differentiable_on_annulus_off_countable`),
and the Maximum Modulus Principle localized to the closed disk `closedBall z₀ δ ⊆ Xᶜ`.
-/

open Complex Metric Set Filter Topology
open scoped Real

namespace AnalyticCapacitySubadditivity

/-- Helper: Cauchy integral formula on an annulus `r < |z - z₀| < δ`.
If `f` is complex-differentiable on the closed annulus `closedBall z₀ δ \ ball z₀ r` (`0 < r < δ`),
then for every `z ∈ ball z₀ δ \ closedBall z₀ r`,
`(2πi)⁻¹ ∮_{C(z₀, δ)} (ζ - z)⁻¹ f(ζ) dζ = f(z) + (2πi)⁻¹ ∮_{C(z₀, r)} (ζ - z)⁻¹ f(ζ) dζ`. -/
lemma cauchy_integral_annulus {f : ℂ → ℂ} {z₀ z : ℂ} {r δ : ℝ}
    (hr : 0 < r) (hrδ : r < δ)
    (hdiff : DifferentiableOn ℂ f (closedBall z₀ δ \ ball z₀ r))
    (hdiff_z : DifferentiableAt ℂ f z)
    (hz_in : z ∈ ball z₀ δ) (hz_out : z ∉ closedBall z₀ r) :
    (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, δ), (ζ - z)⁻¹ • f ζ) =
      f z + (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, r), (ζ - z)⁻¹ • f ζ) := by
  have hδ : 0 < δ := lt_trans hr hrδ
  let G : ℂ → ℂ := fun ζ => if ζ = z then deriv f z else (ζ - z)⁻¹ • (f ζ - f z)
  have hG_cont : ContinuousOn G (closedBall z₀ δ \ ball z₀ r) := by
    intro ζ hζ
    by_cases hζz : ζ = z
    · subst hζz
      have hslope : Tendsto (fun w : ℂ => (w - ζ)⁻¹ • (f w - f ζ)) (𝓝[≠] ζ) (𝓝 (deriv f ζ)) :=
        hdiff_z.hasDerivAt.tendsto_slope.congr fun w => by
          simp [slope_def_field, div_eq_inv_mul, smul_eq_mul]
      have hlim : ContinuousAt G ζ := by
        rw [ContinuousAt, Metric.tendsto_nhds_nhds]
        intro η hη
        rw [Metric.tendsto_nhdsWithin_nhds] at hslope
        obtain ⟨ρ, hρ, hρ_est⟩ := hslope η hη
        refine ⟨ρ, hρ, fun w hw => ?_⟩
        by_cases hwz : w = ζ
        · simp [hwz, hη]
        · have h1 := hρ_est hwz hw
          simpa [G, hwz] using h1
      exact hlim.continuousWithinAt
    · have hne : ζ - z ≠ 0 := sub_ne_zero.mpr hζz
      have hcont_quot : ContinuousWithinAt (fun w : ℂ => (w - z)⁻¹ • (f w - f z))
          (closedBall z₀ δ \ ball z₀ r) ζ := by
        refine (ContinuousWithinAt.inv₀ (continuousWithinAt_id.sub continuousWithinAt_const) hne).smul ?_
        exact (hdiff.continuousOn ζ hζ).sub continuousWithinAt_const
      refine hcont_quot.congr_of_eventuallyEq ?_ (by simp [G, hζz])
      have hopen : {w : ℂ | w ≠ z} ∈ 𝓝 ζ := isOpen_ne.mem_nhds hζz
      filter_upwards [nhdsWithin_le_nhds hopen] with w hw
      simp [G, hw]
  have hG_diff : ∀ ζ ∈ (ball z₀ δ \ closedBall z₀ r) \ ({z} : Set ℂ), DifferentiableAt ℂ G ζ := by
    intro ζ hζ
    have hζz : ζ ≠ z := by simpa using hζ.2
    have hopen_ann : IsOpen (ball z₀ δ \ closedBall z₀ r) := isOpen_ball.sdiff isClosed_closedBall
    have hsub_ann : ball z₀ δ \ closedBall z₀ r ⊆ closedBall z₀ δ \ ball z₀ r := fun w hw =>
      ⟨ball_subset_closedBall hw.1, fun hb => hw.2 (ball_subset_closedBall hb)⟩
    have hfζ : DifferentiableAt ℂ f ζ :=
      (hdiff.mono hsub_ann).differentiableAt (hopen_ann.mem_nhds hζ.1)
    have hne : ζ - z ≠ 0 := sub_ne_zero.mpr hζz
    have hd_quot : DifferentiableAt ℂ (fun w : ℂ => (w - z)⁻¹ • (f w - f z)) ζ :=
      ((differentiableAt_id.sub_const z).inv hne).smul (hfζ.sub_const (f z))
    refine hd_quot.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ne.mem_nhds hζz] with w hw
    simp [G, hw]
  have hG_eq : (∮ ζ in C(z₀, δ), G ζ) = ∮ ζ in C(z₀, r), G ζ :=
    Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      hr hrδ.le (Set.countable_singleton z) hG_cont hG_diff
  have hz_not_spδ : z ∉ sphere z₀ δ := by
    intro hm; rw [mem_sphere] at hm; rw [mem_ball] at hz_in; linarith
  have hz_not_spr : z ∉ sphere z₀ r := fun hm => hz_out (sphere_subset_closedBall hm)
  have hspδ_sub : sphere z₀ δ ⊆ closedBall z₀ δ \ ball z₀ r := fun ζ hζ =>
    ⟨sphere_subset_closedBall hζ, fun hb => by
      rw [mem_sphere] at hζ; rw [mem_ball] at hb; linarith⟩
  have hspr_sub : sphere z₀ r ⊆ closedBall z₀ δ \ ball z₀ r := fun ζ hζ =>
    ⟨by rw [mem_closedBall]; rw [mem_sphere] at hζ; linarith,
     fun hb => by rw [mem_sphere] at hζ; rw [mem_ball] at hb; linarith⟩
  have hinv_contδ : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere z₀ δ) :=
    ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun ζ hζ =>
      sub_ne_zero.mpr (fun heq => hz_not_spδ (heq ▸ hζ))
  have hinv_contr : ContinuousOn (fun ζ : ℂ => (ζ - z)⁻¹) (sphere z₀ r) :=
    ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun ζ hζ =>
      sub_ne_zero.mpr (fun heq => hz_not_spr (heq ▸ hζ))
  have hint_fδ : CircleIntegrable (fun ζ : ℂ => (ζ - z)⁻¹ • f ζ) z₀ δ :=
    (hinv_contδ.smul (hdiff.continuousOn.mono hspδ_sub)).circleIntegrable hδ.le
  have hint_cδ : CircleIntegrable (fun ζ : ℂ => (ζ - z)⁻¹ • f z) z₀ δ :=
    (hinv_contδ.smul continuousOn_const).circleIntegrable hδ.le
  have hint_fr : CircleIntegrable (fun ζ : ℂ => (ζ - z)⁻¹ • f ζ) z₀ r :=
    (hinv_contr.smul (hdiff.continuousOn.mono hspr_sub)).circleIntegrable hr.le
  have hint_cr : CircleIntegrable (fun ζ : ℂ => (ζ - z)⁻¹ • f z) z₀ r :=
    (hinv_contr.smul continuousOn_const).circleIntegrable hr.le
  have hLHS : (∮ ζ in C(z₀, δ), G ζ) =
      (∮ ζ in C(z₀, δ), (ζ - z)⁻¹ • f ζ) - (∮ ζ in C(z₀, δ), (ζ - z)⁻¹ • f z) := by
    rw [← circleIntegral.integral_sub hint_fδ hint_cδ]
    refine circleIntegral.integral_congr hδ.le fun ζ hζ => ?_
    have hne : ζ ≠ z := fun heq => hz_not_spδ (heq ▸ hζ)
    simp only [G, ite_eq_right hne, smul_eq_mul]
    ring
  have hRHS : (∮ ζ in C(z₀, r), G ζ) =
      (∮ ζ in C(z₀, r), (ζ - z)⁻¹ • f ζ) - (∮ ζ in C(z₀, r), (ζ - z)⁻¹ • f z) := by
    rw [← circleIntegral.integral_sub hint_fr hint_cr]
    refine circleIntegral.integral_congr hr.le fun ζ hζ => ?_
    have hne : ζ ≠ z := fun heq => hz_not_spr (heq ▸ hζ)
    simp only [G, ite_eq_right hne, smul_eq_mul]
    ring
  have hvalδ : (∮ ζ in C(z₀, δ), (ζ - z)⁻¹ • f z) = (2 * ↑π * I) • f z :=
    Complex.circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty hz_in continuousOn_const (fun _ _ => differentiableAt_const (f z))
  have hvalr : (∮ ζ in C(z₀, r), (ζ - z)⁻¹ • f z) = 0 := by
    refine Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable hr.le countable_empty ?_ ?_
    · refine (ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun ζ hζ => ?_).smul
        continuousOn_const
      refine sub_ne_zero.mpr fun heq => hz_out ?_
      change ζ = z at heq
      exact heq ▸ hζ
    · intro ζ hζ
      have hne : ζ - z ≠ 0 := sub_ne_zero.mpr (fun heq => hz_out (heq ▸ ball_subset_closedBall hζ.1))
      exact ((differentiableAt_id.sub_const z).inv hne).smul (differentiableAt_const (f z))
  rw [hLHS, hRHS, hvalδ, hvalr, sub_zero] at hG_eq
  have hmul : (∮ ζ in C(z₀, δ), (ζ - z)⁻¹ • f ζ) =
      (2 * ↑π * I) • f z + (∮ ζ in C(z₀, r), (ζ - z)⁻¹ • f ζ) :=
    sub_eq_iff_eq_add'.mp hG_eq
  rw [hmul, smul_add, smul_smul, inv_mul_cancel₀ (by simp [Real.pi_ne_zero, I_ne_zero]), one_smul]

/-- Helper: asymptotic residue of the outer Cauchy integral `f₂` at infinity. -/
lemma tendsto_mul_cauchy_outer {f : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hcont : ContinuousOn f (sphere z₀ r))
    (hbd_f : ∀ ζ ∈ sphere z₀ r, ‖f ζ‖ ≤ 1) :
    Tendsto
      (fun z : ℂ => z * (-((2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, r), (ζ - z)⁻¹ • f ζ))))
      (cocompact ℂ)
      (𝓝 ((2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, r), f ζ))) := by
  have hint_f : CircleIntegrable f z₀ r := hcont.circleIntegrable hr.le
  rw [Metric.tendsto_nhds]
  intro η hη
  let R₀ : ℝ := ‖z₀‖ + r
  have hR₀_nonneg : 0 ≤ R₀ := by positivity
  let B : ℝ := R₀ + r * R₀ / η + 1
  filter_upwards [eventually_norm_ge_cocompact B] with z hzB
  have hgap_z : R₀ < ‖z‖ := by
    have : 0 ≤ r * R₀ / η := by positivity
    linarith
  have hζ_norm : ∀ ζ ∈ sphere z₀ r, ‖ζ‖ ≤ R₀ := fun ζ hζ => by
    have h1 : ‖ζ - z₀‖ = r := by simpa [mem_sphere, dist_eq_norm] using hζ
    have h2 : ‖ζ‖ ≤ ‖ζ - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (ζ - z₀) z₀
    linarith
  have hne_sp : ∀ ζ ∈ sphere z₀ r, z - ζ ≠ 0 := fun ζ hζ h0 => by
    have h1 := hζ_norm ζ hζ
    rw [sub_eq_zero.mp h0] at hgap_z
    linarith
  have hcont_div : ContinuousOn (fun ζ : ℂ => (z / (z - ζ)) * f ζ) (sphere z₀ r) :=
    (continuousOn_const.div (continuousOn_const.sub continuousOn_id) hne_sp).mul hcont
  have hint_diff : CircleIntegrable (fun ζ : ℂ => (z / (z - ζ)) * f ζ) z₀ r :=
    hcont_div.circleIntegrable hr.le
  have hzf₂ : z * (-((2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, r), (ζ - z)⁻¹ • f ζ))) =
      (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, r), (z / (z - ζ)) * f ζ) := by
    have h1 : z * (-((2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, r), (ζ - z)⁻¹ • f ζ))) =
        (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, r), (-z) • ((ζ - z)⁻¹ • f ζ)) := by
      rw [circleIntegral.integral_smul]
      simp [smul_eq_mul]
      ring
    rw [h1]
    congr 1
    refine circleIntegral.integral_congr hr.le fun ζ hζ => ?_
    have hne := hne_sp ζ hζ
    have hne' : ζ - z ≠ 0 := by intro h; exact hne (by linear_combination -h)
    simp only [smul_eq_mul]
    field_simp [hne, hne']
    ring
  have hrew : z * (-((2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, r), (ζ - z)⁻¹ • f ζ))) -
      (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, r), f ζ) =
      (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, r), (ζ / (z - ζ)) * f ζ) := by
    rw [hzf₂, ← smul_sub, ← circleIntegral.integral_sub hint_diff hint_f]
    congr 1
    refine circleIntegral.integral_congr hr.le fun ζ hζ => ?_
    have hne := hne_sp ζ hζ
    field_simp [hne]
    ring
  rw [dist_eq_norm, hrew]
  have hbd_int : ∀ ζ ∈ sphere z₀ r, ‖(ζ / (z - ζ)) * f ζ‖ ≤ R₀ / (‖z‖ - R₀) := fun ζ hζ => by
    have h1 := hζ_norm ζ hζ
    have hden : ‖z‖ - R₀ ≤ ‖z - ζ‖ := by
      have htri : ‖z‖ ≤ ‖z - ζ‖ + ‖ζ‖ := by simpa using norm_add_le (z - ζ) ζ
      linarith
    have hpos : 0 < ‖z‖ - R₀ := by linarith
    rw [norm_mul, norm_div]
    calc ‖ζ‖ / ‖z - ζ‖ * ‖f ζ‖
        ≤ ‖ζ‖ / ‖z - ζ‖ * 1 := mul_le_mul_of_nonneg_left (hbd_f ζ hζ) (by positivity)
      _ = ‖ζ‖ / ‖z - ζ‖ := mul_one _
      _ ≤ R₀ / (‖z‖ - R₀) := div_le_div₀ hR₀_nonneg h1 hpos hden
  have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr.le hbd_int
  have hpos : 0 < ‖z‖ - R₀ := by linarith
  have hstrict : r * R₀ / (‖z‖ - R₀) < η := by
    rw [div_lt_iff₀ hpos]
    have hB' : r * R₀ / η + 1 ≤ ‖z‖ - R₀ := by linarith
    have hmul := mul_le_mul_of_nonneg_left hB' hη.le
    rw [mul_add, mul_div_cancel₀ _ hη.ne'] at hmul
    linarith
  calc ‖(2 * ↑π * I)⁻¹ • ∮ ζ in C(z₀, r), ζ / (z - ζ) * f ζ‖
      ≤ r * (R₀ / (‖z‖ - R₀)) := hle
    _ = r * R₀ / (‖z‖ - R₀) := by ring
    _ < η := hstrict

/-- Helper: differentiability of the Cauchy transform away from the circle `sphere c |R|`. -/
lemma differentiableAt_cauchy_transform {f : ℂ → ℂ} {c w : ℂ} {R : ℝ}
    (hf : CircleIntegrable f c R) (hw : w ∉ sphere c |R|) :
    DifferentiableAt ℂ (fun z : ℂ => (2 * ↑π * I)⁻¹ • (∮ ζ in C(c, R), (ζ - z)⁻¹ • f ζ)) w := by
  have h1 := (Complex.hasDerivAt_circleIntegral_sub_inv_smul hf hw).differentiableAt
  simpa only [smul_eq_mul] using h1.const_mul (2 * ↑π * I)⁻¹

/-- Quantitative upper bound for adding a tiny closed disk `closedBall z₀ ε` to a compact set `X`.
Whenever `closedBall z₀ δ ⊆ Xᶜ` and `0 < 2ε < δ`,
`γ(X ∪ closedBall z₀ ε) ≤ (1 + 2ε / (δ - 2ε)) * γ(X) + 2ε`. -/
theorem analyticCapacity_union_closedBall_le {X : Set ℂ} (hX : IsCompact X)
    {z₀ : ℂ} {δ ε : ℝ} (hδ_sub : closedBall z₀ δ ⊆ Xᶜ)
    (hε : 0 < ε) (h2εδ : 2 * ε < δ) :
    analyticCapacity (X ∪ closedBall z₀ ε) ≤
      (1 + 2 * ε / (δ - 2 * ε)) * analyticCapacity X + 2 * ε := by
  classical
  have hδ : 0 < δ := by linarith
  have h2ε : 0 < 2 * ε := by linarith
  have hgap : 0 < δ - 2 * ε := by linarith
  set M : ℝ := 1 + 2 * ε / (δ - 2 * ε)
  have hMpos : 0 < M := by
    have : 0 ≤ 2 * ε / (δ - 2 * ε) := div_nonneg h2ε.le hgap.le
    linarith
  refine csSup_le (admissibleValues_nonempty _) ?_
  rintro x ⟨f, c, hf, rfl⟩
  have hann_sub : closedBall z₀ δ \ ball z₀ (2 * ε) ⊆ (X ∪ closedBall z₀ ε)ᶜ := by
    intro ζ hζ hmem
    rcases hmem with hXmem | hDmem
    · exact hδ_sub hζ.1 hXmem
    · have h1 : dist ζ z₀ ≤ ε := hDmem
      have h2 : ¬ dist ζ z₀ < 2 * ε := hζ.2
      linarith
  have hsp2ε_sub : sphere z₀ (2 * ε) ⊆ (X ∪ closedBall z₀ ε)ᶜ := fun ζ hζ =>
    hann_sub ⟨by rw [mem_closedBall]; rw [mem_sphere] at hζ; linarith,
              fun hb => by rw [mem_sphere] at hζ; rw [mem_ball] at hb; linarith⟩
  have hspδ_sub : sphere z₀ δ ⊆ (X ∪ closedBall z₀ ε)ᶜ := fun ζ hζ =>
    hann_sub ⟨sphere_subset_closedBall hζ,
              fun hb => by rw [mem_sphere] at hζ; rw [mem_ball] at hb; linarith⟩
  have hcont_f2ε : ContinuousOn f (sphere z₀ (2 * ε)) := (hf.diff.mono hsp2ε_sub).continuousOn
  have hint_f2ε : CircleIntegrable f z₀ (2 * ε) := hcont_f2ε.circleIntegrable h2ε.le
  have hint_fδ : CircleIntegrable f z₀ δ := (hf.diff.mono hspδ_sub).continuousOn.circleIntegrable hδ.le
  let f₂ : ℂ → ℂ := fun z => -((2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, 2 * ε), (ζ - z)⁻¹ • f ζ))
  let g₁ : ℂ → ℂ := fun z => (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, δ), (ζ - z)⁻¹ • f ζ)
  let f₁ : ℂ → ℂ := fun z => if z ∈ ball z₀ δ then g₁ z else f z - f₂ z
  -- Step 1: On the annulus `ball z₀ δ \ closedBall z₀ (2ε)`, `g₁ z = f z - f₂ z`
  have hmatch : ∀ z ∈ ball z₀ δ \ closedBall z₀ (2 * ε), g₁ z = f z - f₂ z := by
    intro z hz
    have hopen : IsOpen (ball z₀ δ \ closedBall z₀ (2 * ε)) :=
      isOpen_ball.sdiff isClosed_closedBall
    have hsub_open : ball z₀ δ \ closedBall z₀ (2 * ε) ⊆ (X ∪ closedBall z₀ ε)ᶜ := fun w hw =>
      hann_sub ⟨ball_subset_closedBall hw.1, fun hb => hw.2 (ball_subset_closedBall hb)⟩
    have hdz : DifferentiableAt ℂ f z :=
      (hf.diff.mono hsub_open).differentiableAt (hopen.mem_nhds hz)
    have hca := cauchy_integral_annulus h2ε h2εδ (hf.diff.mono hann_sub) hdz hz.1 hz.2
    simp only [g₁, f₂, sub_neg_eq_add]
    exact hca
  -- Step 2: `f₁` is complex-differentiable on all of `Xᶜ`
  have hf₁_diff : DifferentiableOn ℂ f₁ Xᶜ := by
    intro z hz
    refine DifferentiableAt.differentiableWithinAt ?_
    by_cases hzin : z ∈ ball z₀ δ
    · have hz_not_sp : z ∉ sphere z₀ |δ| := by
        rw [abs_of_pos hδ]
        intro hm; rw [mem_sphere] at hm; rw [mem_ball] at hzin; linarith
      have hg₁_diff : DifferentiableAt ℂ g₁ z :=
        differentiableAt_cauchy_transform hint_fδ hz_not_sp
      refine hg₁_diff.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds hzin] with w hw
      simp only [f₁, ite_eq_left hw]
    · have hzout : z ∈ Xᶜ \ closedBall z₀ (2 * ε) := by
        refine ⟨hz, fun hcb => hzin ?_⟩
        have h1 : dist z z₀ ≤ 2 * ε := hcb
        change dist z z₀ < δ
        linarith
      have hopen : IsOpen (Xᶜ \ closedBall z₀ (2 * ε)) :=
        hX.isClosed.isOpen_compl.sdiff isClosed_closedBall
      have hsub_ext : Xᶜ \ closedBall z₀ (2 * ε) ⊆ (X ∪ closedBall z₀ ε)ᶜ := by
        intro w hw hmem
        rcases hmem with hXm | hDm
        · exact hw.1 hXm
        · exact hw.2 (closedBall_subset_closedBall (by linarith) hDm)
      have hfd : DifferentiableAt ℂ f z :=
        (hf.diff.mono hsub_ext).differentiableAt (hopen.mem_nhds hzout)
      have hz_not_sp : z ∉ sphere z₀ |2 * ε| := by
        rw [abs_of_pos h2ε]
        intro hm; exact hzout.2 (sphere_subset_closedBall hm)
      have hf₂d : DifferentiableAt ℂ f₂ z :=
        (differentiableAt_cauchy_transform hint_f2ε hz_not_sp).neg
      refine (hfd.sub hf₂d).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds hzout] with w hw
      by_cases hwb : w ∈ ball z₀ δ
      · simp only [f₁, ite_eq_left hwb]
        exact hmatch w ⟨hwb, hw.2⟩
      · simp only [f₁, ite_eq_right hwb]; rfl
  -- Step 3: Bound `‖f₂ z‖ ≤ 2ε / (δ - 2ε)` for `z ∉ ball z₀ δ`
  have hf₂_bd : ∀ z, z ∉ ball z₀ δ → ‖f₂ z‖ ≤ 2 * ε / (δ - 2 * ε) := by
    intro z hz
    have hz_ge : δ ≤ dist z z₀ := not_lt.mp (by simpa [mem_ball] using hz)
    have hsp_bd : ∀ ζ ∈ sphere z₀ (2 * ε), ‖(ζ - z)⁻¹ • f ζ‖ ≤ (δ - 2 * ε)⁻¹ := by
      intro ζ hζ
      have hζd : dist ζ z₀ = 2 * ε := hζ
      have htri : dist z z₀ ≤ dist ζ z₀ + dist ζ z := by
        have h1 := dist_triangle z ζ z₀
        rw [dist_comm z ζ] at h1
        linarith
      have hsep : δ - 2 * ε ≤ ‖ζ - z‖ := by rw [← dist_eq_norm]; linarith
      have hf_le : ‖f ζ‖ ≤ 1 := hf.norm_le ζ (hsp2ε_sub hζ)
      rw [norm_smul, norm_inv]
      calc ‖ζ - z‖⁻¹ * ‖f ζ‖
          ≤ ‖ζ - z‖⁻¹ * 1 := mul_le_mul_of_nonneg_left hf_le (inv_nonneg.mpr (norm_nonneg _))
        _ = ‖ζ - z‖⁻¹ := mul_one _
        _ ≤ (δ - 2 * ε)⁻¹ := inv_anti₀ hgap hsep
    simp only [f₂, norm_neg]
    have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const h2ε.le hsp_bd
    simpa [div_eq_mul_inv] using hle
  -- Step 4: Bound `‖f₁ z‖ ≤ M` on all of `Xᶜ` (via MMP on `closedBall z₀ δ`)
  have hf₁_out_bd : ∀ z ∈ Xᶜ, z ∉ ball z₀ δ → ‖f₁ z‖ ≤ M := by
    intro z hz hzb
    simp only [f₁, ite_eq_right hzb]
    have hzf : z ∈ (X ∪ closedBall z₀ ε)ᶜ := by
      intro hmem
      rcases hmem with hXm | hDm
      · exact hz hXm
      · apply hzb
        have h1 : dist z z₀ ≤ ε := hDm
        change dist z z₀ < δ
        linarith
    calc ‖f z - f₂ z‖
        ≤ ‖f z‖ + ‖f₂ z‖ := norm_sub_le _ _
      _ ≤ 1 + 2 * ε / (δ - 2 * ε) := add_le_add (hf.norm_le z hzf) (hf₂_bd z hzb)
  have hf₁_bd : ∀ z ∈ Xᶜ, ‖f₁ z‖ ≤ M := by
    intro z hz
    by_cases hzb : z ∈ ball z₀ δ
    · have hsub_cl : closure (ball z₀ δ) ⊆ Xᶜ := by
        rw [closure_ball z₀ hδ.ne']; exact hδ_sub
      have hcl : DiffContOnCl ℂ f₁ (ball z₀ δ) := (hf₁_diff.mono hsub_cl).diffContOnCl
      refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl ?_ (subset_closure hzb)
      intro w hw
      rw [frontier_ball z₀ hδ.ne'] at hw
      have hwX : w ∈ Xᶜ := hδ_sub (sphere_subset_closedBall hw)
      have hwnot : w ∉ ball z₀ δ := by
        intro hb; rw [mem_sphere] at hw; rw [mem_ball] at hb; linarith
      exact hf₁_out_bd w hwX hwnot
    · exact hf₁_out_bd z hz hzb
  -- Step 5: Asymptotic residue `c₂ = f₂'(∞)` with `‖c₂‖ ≤ 2ε`
  let c₂ : ℂ := (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₀, 2 * ε), f ζ)
  have hc₂_bd : ‖c₂‖ ≤ 2 * ε := by
    have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const h2ε.le
      (fun ζ hζ => hf.norm_le ζ (hsp2ε_sub hζ))
    simpa [c₂] using hle
  have hf₂_tend : Tendsto (fun z : ℂ => z * f₂ z) (cocompact ℂ) (𝓝 c₂) :=
    tendsto_mul_cauchy_outer h2ε hcont_f2ε (fun ζ hζ => hf.norm_le ζ (hsp2ε_sub hζ))
  -- Step 6: `M⁻¹ * f₁` is admissible for `X` with derivative `(M : ℂ)⁻¹ * (c - c₂)`
  have hf₁_tend : Tendsto (fun z : ℂ => z * f₁ z) (cocompact ℂ) (𝓝 (c - c₂)) := by
    refine (hf.tendsto_infty.sub hf₂_tend).congr' ?_
    filter_upwards [eventually_norm_ge_cocompact (‖z₀‖ + δ + 1)] with z hz
    have hnot : z ∉ ball z₀ δ := by
      intro hb
      have h1 : ‖z - z₀‖ < δ := by simpa [mem_ball, dist_eq_norm] using hb
      have h2 : ‖z‖ ≤ ‖z - z₀‖ + ‖z₀‖ := by simpa using norm_add_le (z - z₀) z₀
      linarith
    simp only [f₁, ite_eq_right hnot, mul_sub]
  let f₁_scaled : ℂ → ℂ := fun z => (M : ℂ)⁻¹ * f₁ z
  have hadm : IsAdmissible X f₁_scaled ((M : ℂ)⁻¹ * (c - c₂)) := by
    refine ⟨(differentiableOn_const _).mul hf₁_diff, ?_, ?_⟩
    · intro z hz
      simp only [f₁_scaled, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMpos.le]
      rw [inv_mul_le_iff₀ hMpos, mul_one]
      exact hf₁_bd z hz
    · have h1 := (tendsto_const_nhds (x := (M : ℂ)⁻¹)).mul hf₁_tend
      exact h1.congr (fun z => by simp only [f₁_scaled]; ring)
  have hcap := norm_le_analyticCapacity hX.isBounded hadm
  simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hMpos.le] at hcap
  rw [inv_mul_le_iff₀ hMpos] at hcap
  calc ‖c‖ = ‖(c - c₂) + c₂‖ := by ring_nf
    _ ≤ ‖c - c₂‖ + ‖c₂‖ := norm_add_le _ _
    _ ≤ M * analyticCapacity X + 2 * ε := add_le_add hcap hc₂_bd

/-- **Lemma 6.2(2) (Disk-Nucleation Continuity of Analytic Capacity).**
For EVERY compact set `X ⊆ ℂ` and EVERY point `z₀ ∉ X`,
`lim_{ε → 0⁺} γ(X ∪ closedBall z₀ ε) = γ(X)`. -/
theorem tendsto_analyticCapacity_union_closedBall {X : Set ℂ} (hX : IsCompact X)
    {z₀ : ℂ} (hz₀ : z₀ ∉ X) :
    Tendsto (fun ε : ℝ => analyticCapacity (X ∪ closedBall z₀ ε))
      (𝓝[>] 0) (𝓝 (analyticCapacity X)) := by
  have hopen : IsOpen Xᶜ := hX.isClosed.isOpen_compl
  obtain ⟨δ', hδ'_pos, hδ'_ball⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  set δ : ℝ := δ' / 2 with hδ_def
  have hδ_pos : 0 < δ := half_pos hδ'_pos
  have hδ_lt : δ < δ' := by rw [hδ_def]; linarith
  have hδ_sub : closedBall z₀ δ ⊆ Xᶜ :=
    (closedBall_subset_ball hδ_lt).trans hδ'_ball
  have hupper_lim : Tendsto (fun ε : ℝ => (1 + 2 * ε / (δ - 2 * ε)) * analyticCapacity X + 2 * ε)
      (𝓝[>] 0) (𝓝 (analyticCapacity X)) := by
    have hcont : ContinuousAt (fun ε : ℝ => (1 + 2 * ε / (δ - 2 * ε)) * analyticCapacity X + 2 * ε) 0 := by
      refine ContinuousAt.add ?_ (continuousAt_const.mul continuousAt_id)
      refine ContinuousAt.mul ?_ continuousAt_const
      refine ContinuousAt.add continuousAt_const ?_
      refine (continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) ?_
      simp [hδ_pos.ne']
    have hval : (1 + 2 * (0 : ℝ) / (δ - 2 * 0)) * analyticCapacity X + 2 * 0 = analyticCapacity X := by
      simp
    have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
    simpa only [hval] using h1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper_lim ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with ε _
    exact analyticCapacity_mono subset_union_left (hX.isBounded.union isBounded_closedBall)
  · have hmem : Ioo (0 : ℝ) (δ / 2) ∈ 𝓝[>] (0 : ℝ) :=
      Ioo_mem_nhdsGT (half_pos hδ_pos)
    filter_upwards [hmem] with ε ⟨hε_pos, hε_lt⟩
    exact analyticCapacity_union_closedBall_le hX hδ_sub hε_pos (by linarith)

end AnalyticCapacitySubadditivity
