import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.OuterContinuity
import AnalyticCapacitySubadditivity.ClassicalInterface
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unconditional Proof of Younsi–Ransford Theorem 7.1

This module proves `YounsiRansfordTheorem71` unconditionally from first principles using only
Mathlib4 and `OuterContinuity.lean` (zero `sorry`, zero axioms, zero external theorems):
if constant-one subadditivity `γ(E ∪ F) ≤ γ(E) + γ(F)` holds for all disjoint finite unions
of pairwise disjoint closed disks of equal radius, then it holds for all compact sets `E, F ⊆ ℂ`.
-/

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real ENNReal

namespace AnalyticCapacitySubadditivity

/-! ### Section 1: Metric Thickenings and Outer Continuity Helpers -/

lemma isCompact_cthickening_of_isCompact {K : Set ℂ} (hK : IsCompact K) (δ : ℝ) :
    IsCompact (Metric.cthickening δ K) := by
  refine Metric.isCompact_of_isClosed_isBounded Metric.isClosed_cthickening ?_
  by_cases hne : K.Nonempty
  · obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    rw [Metric.isBounded_iff_subset_closedBall (0 : ℂ)]
    refine ⟨max R 0 + max δ 0 + 1, fun x hx => ?_⟩
    rw [Metric.mem_cthickening_iff] at hx
    have hinf_lt : Metric.infEDist x K < ENNReal.ofReal (max δ 0 + 1) := by
      refine lt_of_le_of_lt hx ?_
      exact ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr (by linarith [le_max_left δ 0])
    obtain ⟨y, hyK, hyx⟩ := Metric.infEDist_lt_iff.mp hinf_lt
    have hdist_xy : dist x y < max δ 0 + 1 := by
      rwa [edist_dist, ENNReal.ofReal_lt_ofReal_iff (by positivity)] at hyx
    have hdist_y0 : dist y 0 ≤ max R 0 := (hR hyK).trans (le_max_left R 0)
    rw [mem_closedBall]
    linarith [dist_triangle x y 0]
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    simp [Metric.cthickening_empty]

lemma mem_cthickening_add {S : Set ℂ} {z w : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hz : z ∈ Metric.cthickening r₁ S) (hdist : dist w z ≤ r₂) :
    w ∈ Metric.cthickening (r₁ + r₂) S := by
  rw [Metric.mem_cthickening_iff] at hz ⊢
  calc Metric.infEDist w S
      ≤ edist w z + Metric.infEDist z S := Metric.infEDist_le_edist_add_infEDist
    _ ≤ ENNReal.ofReal r₂ + ENNReal.ofReal r₁ := by
        refine add_le_add ?_ hz
        rw [edist_dist]
        exact ENNReal.ofReal_le_ofReal hdist
    _ = ENNReal.ofReal (r₁ + r₂) := by
        rw [add_comm, ← ENNReal.ofReal_add hr₁ hr₂]

lemma iInter_cthickening_inv_nat {K : Set ℂ} (hK : IsClosed K) :
    (⋂ m : ℕ, Metric.cthickening (1 / ((m : ℝ) + 1)) K) = K := by
  let s : Set ℝ := Set.range (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 1))
  have hs : ∀ ε : ℝ, 0 < ε → (s ∩ Set.Ioc 0 ε).Nonempty := by
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
    refine ⟨1 / ((m : ℝ) + 1), ⟨m, rfl⟩, ?_, hm.le⟩
    positivity
  calc (⋂ m : ℕ, Metric.cthickening (1 / ((m : ℝ) + 1)) K)
      = ⋂ δ ∈ s, Metric.cthickening δ K := by ext z; simp [s]
    _ = closure K := (Metric.closure_eq_iInter_cthickening' K s hs).symm
    _ = K := hK.closure_eq

lemma exists_cthickening_cap_close_single {K : Set ℂ} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀,
      analyticCapacity (Metric.cthickening (1 / ((m : ℝ) + 1)) K) ≤ analyticCapacity K + ε := by
  let L : ℕ → Set ℂ := fun m => Metric.cthickening (1 / ((m : ℝ) + 1)) K
  have hL_comp : ∀ m, IsCompact (L m) := fun m => isCompact_cthickening_of_isCompact hK _
  have hL_anti : Antitone L := by
    intro m n hmn
    apply Metric.cthickening_mono
    have hmn' : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have htend := analyticCapacity_outer_continuous hL_comp hL_anti
  rw [iInter_cthickening_inv_nat hK.isClosed] at htend
  have hev := (Metric.tendsto_atTop.mp htend) ε hε
  obtain ⟨m₀, hm₀⟩ := hev
  refine ⟨m₀, fun m hm => ?_⟩
  have hdist := hm₀ m hm
  rw [Real.dist_eq] at hdist
  linarith [(abs_lt.mp hdist).2]

lemma exists_cthickening_cap_close {E F : Set ℂ} (hE : IsCompact E) (hF : IsCompact F)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧
      analyticCapacity (Metric.cthickening δ E) ≤ analyticCapacity E + ε ∧
      analyticCapacity (Metric.cthickening δ F) ≤ analyticCapacity F + ε := by
  obtain ⟨mE, hmE⟩ := exists_cthickening_cap_close_single hE hε
  obtain ⟨mF, hmF⟩ := exists_cthickening_cap_close_single hF hε
  let m : ℕ := max mE mF
  refine ⟨1 / ((m : ℝ) + 1), by positivity, ?_, ?_⟩
  · exact hmE m (le_max_left mE mF)
  · exact hmF m (le_max_right mE mF)

/-! ### Section 2: Smooth Cutoff Function via `ContDiffBump` -/

lemma exists_smooth_cutoff_compact {K : Set ℂ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ φ : ℂ → ℝ,
      ContDiff ℝ 1 φ ∧
      (∀ z : ℂ, 0 ≤ φ z ∧ φ z ≤ 1) ∧
      (∀ z ∈ Metric.cthickening (δ / 3) K, φ z = 1) ∧
      (∀ z : ℂ, z ∉ Metric.cthickening (2 * δ / 3) K → φ z = 0) := by
  let K₁ : Set ℂ := Metric.cthickening (δ / 3) K
  have hK₁ : IsCompact K₁ := isCompact_cthickening_of_isCompact hK (δ / 3)
  have hcov : K₁ ⊆ ⋃ c : K₁, Metric.ball (c : ℂ) (δ / 9) := fun z hz =>
    Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (by positivity)⟩
  obtain ⟨t, ht⟩ := hK₁.elim_finite_subcover (fun c : K₁ => Metric.ball (c : ℂ) (δ / 9))
    (fun _ => isOpen_ball) hcov
  let b : ∀ c : K₁, ContDiffBump (c : ℂ) := fun c =>
    { rIn := δ / 9
      rOut := 2 * δ / 9
      rIn_pos := by positivity
      rIn_lt_rOut := by linarith }
  let φ : ℂ → ℝ := fun z => 1 - ∏ c ∈ t, (1 - (b c) z)
  refine ⟨φ, ?_, ?_, ?_, ?_⟩
  · refine contDiff_const.sub ?_
    have hprod : ContDiff ℝ 1 (∏ c ∈ t, fun z : ℂ => 1 - (b c) z) :=
      Finset.prod_induction (fun c : K₁ => fun z : ℂ => 1 - (b c) z)
        (fun g : ℂ → ℝ => ContDiff ℝ 1 g)
        (fun _ _ h₁ h₂ => h₁.mul h₂)
        contDiff_const
        (fun c _ => contDiff_const.sub (b c).contDiff)
    have heq : (fun z : ℂ => ∏ c ∈ t, (1 - (b c) z)) = (∏ c ∈ t, fun z : ℂ => 1 - (b c) z) := by
      ext z; simp [Finset.prod_apply]
    rw [heq]
    exact hprod
  · intro z
    have hprod_bounds : 0 ≤ (∏ c ∈ t, (1 - (b c) z)) ∧ (∏ c ∈ t, (1 - (b c) z)) ≤ 1 := by
      refine Finset.prod_induction (fun c : K₁ => 1 - (b c) z)
        (fun x : ℝ => 0 ≤ x ∧ x ≤ 1)
        (fun x y hx hy => ⟨mul_nonneg hx.1 hy.1,
          (mul_le_mul hx.2 hy.2 hy.1 zero_le_one).trans (by norm_num)⟩)
        ⟨zero_le_one, le_refl 1⟩
        (fun c _ => ⟨sub_nonneg.mpr (b c).le_one, sub_le_self 1 (b c).nonneg⟩)
    exact ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  · intro z hz
    have hmem := ht hz
    rw [Set.mem_iUnion₂] at hmem
    obtain ⟨c, hc, hzc⟩ := hmem
    have hbc : (b c) z = 1 := (b c).one_of_mem_closedBall (Metric.ball_subset_closedBall hzc)
    have hprod0 : ∏ c' ∈ t, (1 - (b c') z) = 0 :=
      Finset.prod_eq_zero hc (by simp [hbc])
    simp [φ, hprod0]
  · intro z hz
    have hprod1 : ∏ c ∈ t, (1 - (b c) z) = 1 := by
      refine Finset.prod_eq_one fun c _ => ?_
      have hle : (b c).rOut ≤ dist z (c : ℂ) := by
        by_contra hlt
        have hlt' : dist z (c : ℂ) < 2 * δ / 9 := lt_of_not_ge hlt
        have hz' : z ∈ Metric.cthickening (δ / 3 + δ / 3) K :=
          mem_cthickening_add (by positivity) (by positivity) c.2 (by linarith)
        have hring : δ / 3 + δ / 3 = 2 * δ / 3 := by ring
        rw [hring] at hz'
        exact hz hz'
      have hbc : (b c) z = 0 := (b c).zero_of_le_dist hle
      simp [hbc]
    simp [φ, hprod1]

/-! ### Section 3: Wirtinger Derivative `dbar` and Cutoff of the Ahlfors Function -/

/-- The Wirtinger derivative `∂̄u(z) = (1/2) (∂_x u(z) + i ∂_y u(z))`. -/
noncomputable def dbar (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ u z 1 + Complex.I * fderiv ℝ u z Complex.I)

lemma dbar_eq_zero_of_differentiableAt {f : ℂ → ℂ} {z : ℂ} (hf : DifferentiableAt ℂ f z) :
    dbar f z = 0 := by
  have hres : fderiv ℝ f z = (fderiv ℂ f z).restrictScalars ℝ :=
    hf.fderiv_restrictScalars (𝕜 := ℝ)
  have h1 : fderiv ℝ f z Complex.I = Complex.I * fderiv ℝ f z 1 := by
    rw [hres]
    change fderiv ℂ f z Complex.I = Complex.I * fderiv ℂ f z 1
    have hI : (Complex.I : ℂ) = Complex.I • (1 : ℂ) := by simp
    conv_lhs => rw [hI]
    rw [map_smul, smul_eq_mul]
  unfold dbar
  rw [h1]
  ring_nf
  simp

lemma dbar_congr_nhds {u v : ℂ → ℂ} {z : ℂ} (h : u =ᶠ[𝓝 z] v) :
    dbar u z = dbar v z := by
  unfold dbar
  rw [h.fderiv_eq]

lemma dbar_comp_add_left (u : ℂ → ℂ) (z w : ℂ) :
    dbar (fun ζ : ℂ => u (z + ζ)) w = dbar u (z + w) := by
  unfold dbar
  have h : fderiv ℝ (fun ζ : ℂ => u (z + ζ)) w = fderiv ℝ u (z + w) := by
    simpa [add_comm] using (fderiv_comp_add_right (𝕜 := ℝ) (f := u) z (x := w))
  rw [h]

lemma continuous_dbar_of_contDiff {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u) :
    Continuous (dbar u) := by
  unfold dbar
  have h1 : Continuous (fun z : ℂ => fderiv ℝ u z 1) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have h2 : Continuous (fun z : ℂ => fderiv ℝ u z Complex.I) :=
    (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const
  exact continuous_const.mul (h1.add (continuous_const.mul h2))

lemma exists_smooth_cutoff_ahlfors {K : Set ℂ} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g : ℂ → ℂ,
      ContDiff ℝ 1 g ∧
      (∀ z : ℂ, ‖g z‖ ≤ 1) ∧
      Tendsto (fun z : ℂ => z * g z) (cocompact ℂ) (𝓝 (analyticCapacity K : ℂ)) ∧
      (∀ z : ℂ, z ∉ Metric.cthickening (2 * δ / 3) K → dbar g z = 0) := by
  obtain ⟨f, hf⟩ := exists_ahlfors_function hK
  obtain ⟨φ, hφ_smooth, hφ_bounds, hφ_one, hφ_zero⟩ := exists_smooth_cutoff_compact hK hδ
  let g : ℂ → ℂ := fun z => ((1 - φ z : ℝ) : ℂ) * f z
  have hg_smooth : ContDiff ℝ 1 g := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ K
    · have hopen : IsOpen (Metric.thickening (δ / 3) K) := Metric.isOpen_thickening
      have hz_mem : z ∈ Metric.thickening (δ / 3) K :=
        Metric.self_subset_thickening (by positivity) K hz
      have heq : g =ᶠ[𝓝 z] fun _ => (0 : ℂ) := by
        filter_upwards [hopen.mem_nhds hz_mem] with w hw
        have hct : w ∈ Metric.cthickening (δ / 3) K :=
          Metric.thickening_subset_cthickening (δ / 3) K hw
        simp [g, hφ_one w hct]
      exact contDiffAt_const.congr_of_eventuallyEq heq
    · have hopen : IsOpen Kᶜ := hK.isClosed.isOpen_compl
      have hf_ana : AnalyticOnNhd ℂ f Kᶜ := hf.diff.analyticOnNhd hopen
      have hf_cd : ContDiffOn ℝ 1 f Kᶜ :=
        (hf_ana.contDiffOn (n := 1) hopen.uniqueDiffOn).restrict_scalars ℝ
      have hf_at : ContDiffAt ℝ 1 f z := hf_cd.contDiffAt (hopen.mem_nhds hz)
      have hφ_cd : ContDiff ℝ 1 (fun w : ℂ => ((1 - φ w : ℝ) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_const.sub hφ_smooth)
      exact hφ_cd.contDiffAt.mul hf_at
  have hg_norm : ∀ z : ℂ, ‖g z‖ ≤ 1 := by
    intro z
    by_cases hz : z ∈ K
    · have hct : z ∈ Metric.cthickening (δ / 3) K := Metric.self_subset_cthickening K hz
      simp [g, hφ_one z hct]
    · have hb := hφ_bounds z
      have h1 : ‖((1 - φ z : ℝ) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      have h2 : ‖f z‖ ≤ 1 := hf.norm_le z hz
      calc ‖g z‖ = ‖((1 - φ z : ℝ) : ℂ)‖ * ‖f z‖ := norm_mul _ _
        _ ≤ 1 * 1 := mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hg_eq_f : ∀ z : ℂ, z ∉ Metric.cthickening (2 * δ / 3) K → g z = f z := by
    intro z hz
    simp [g, hφ_zero z hz]
  have hct_comp : IsCompact (Metric.cthickening (2 * δ / 3) K) :=
    isCompact_cthickening_of_isCompact hK (2 * δ / 3)
  have hg_tend : Tendsto (fun z : ℂ => z * g z) (cocompact ℂ) (𝓝 (analyticCapacity K : ℂ)) := by
    refine hf.tendsto_infty.congr' ?_
    filter_upwards [Filter.mem_cocompact.mpr ⟨Metric.cthickening (2 * δ / 3) K, hct_comp, Subset.rfl⟩]
      with z hz
    rw [hg_eq_f z hz]
  have hg_dbar : ∀ z : ℂ, z ∉ Metric.cthickening (2 * δ / 3) K → dbar g z = 0 := by
    intro z hz
    have hopen : IsOpen (Metric.cthickening (2 * δ / 3) K)ᶜ :=
      Metric.isClosed_cthickening.isOpen_compl
    have heq : g =ᶠ[𝓝 z] f := by
      filter_upwards [hopen.mem_nhds hz] with w hw
      exact hg_eq_f w hw
    rw [dbar_congr_nhds heq]
    have hzK : z ∉ K := fun hk => hz (Metric.self_subset_cthickening K hk)
    exact dbar_eq_zero_of_differentiableAt
      (hf.diff.differentiableAt (hK.isClosed.isOpen_compl.mem_nhds hzK))
  exact ⟨g, hg_smooth, hg_norm, hg_tend, hg_dbar⟩

/-! ### Section 4: Polar-Coordinate Cauchy–Pompeiu Formula -/

private lemma exists_norm_bound_dbar {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    {R₀ : ℝ} (hsupp : ∀ w : ℂ, R₀ ≤ ‖w‖ → dbar u w = 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w : ℂ, ‖dbar u w‖ ≤ M := by
  have hcont : Continuous (fun w : ℂ => ‖dbar u w‖) := (continuous_dbar_of_contDiff hu).norm
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) R₀).exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max M 0, le_max_right M 0, fun w => ?_⟩
  by_cases hw : ‖w‖ ≤ R₀
  · have hmem : w ∈ closedBall (0 : ℂ) R₀ := by simpa [mem_closedBall, dist_zero_right] using hw
    have := hM w hmem
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact this.trans (le_max_left M 0)
  · rw [hsupp w (le_of_not_ge hw), norm_zero]
    exact le_max_right M 0

lemma integrable_dbar_div_id {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    {R₀ : ℝ} (hsupp : ∀ w : ℂ, R₀ ≤ ‖w‖ → dbar u w = 0) :
    Integrable (fun w : ℂ => dbar u w / w) volume := by
  obtain ⟨M, _hM_nonneg, hM⟩ := exists_norm_bound_dbar hu hsupp
  refine ⟨((continuous_dbar_of_contDiff hu).measurable.div measurable_id).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  have hl := Complex.lintegral_comp_polarCoord_symm (fun w : ℂ => ‖dbar u w / w‖ₑ)
  rw [← hl]
  have hmeas_rect : MeasurableSet (Set.Ioo (0 : ℝ) R₀ ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioo.prod measurableSet_Ioo
  have hle :
      (∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • ‖dbar u (Complex.polarCoord.symm p) / Complex.polarCoord.symm p‖ₑ) ≤
      (∫⁻ _ in Set.Ioo (0 : ℝ) R₀ ×ˢ Set.Ioo (-π) π, ENNReal.ofReal M) := by
    calc (∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 • ‖dbar u (Complex.polarCoord.symm p) / Complex.polarCoord.symm p‖ₑ)
        ≤ ∫⁻ p in polarCoord.target,
            (Set.Ioo (0 : ℝ) R₀ ×ˢ Set.Ioo (-π) π).indicator (fun _ => ENNReal.ofReal M) p := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
          rw [polarCoord_target] at hp
          have hp1 : 0 < p.1 := hp.1
          have hp2 : p.2 ∈ Set.Ioo (-π) π := hp.2
          have hnorm_p : ‖Complex.polarCoord.symm p‖ = p.1 := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
          by_cases hlt : p.1 < R₀
          · have hmem : p ∈ Set.Ioo (0 : ℝ) R₀ ×ˢ Set.Ioo (-π) π := ⟨⟨hp1, hlt⟩, hp2⟩
            rw [Set.indicator_of_mem hmem]
            rw [← ofReal_norm, norm_div, hnorm_p,
                ENNReal.ofReal_div_of_pos hp1, smul_eq_mul,
                ENNReal.mul_div_cancel (by positivity) ENNReal.ofReal_ne_top]
            exact ENNReal.ofReal_le_ofReal (hM _)
          · have hge : R₀ ≤ ‖Complex.polarCoord.symm p‖ := by rw [hnorm_p]; linarith
            rw [hsupp _ hge, zero_div, enorm_zero, smul_zero]
            exact zero_le
      _ = ∫⁻ _ in Set.Ioo (0 : ℝ) R₀ ×ˢ Set.Ioo (-π) π, ENNReal.ofReal M := by
          rw [lintegral_indicator hmeas_rect]
          have hsub : Set.Ioo (0 : ℝ) R₀ ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := fun p hp =>
            ⟨hp.1.1, hp.2⟩
          rw [Measure.restrict_restrict hmeas_rect, Set.inter_eq_self_of_subset_left hsub]
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)

lemma integrable_dbar_div_sub {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    {R₀ : ℝ} (hsupp : ∀ w : ℂ, R₀ ≤ ‖w‖ → dbar u w = 0) (z : ℂ) :
    Integrable (fun ζ : ℂ => dbar u ζ / (z - ζ)) volume := by
  let v : ℂ → ℂ := fun w => u (z + w)
  have hv : ContDiff ℝ 1 v := hu.comp (contDiff_const.add contDiff_id)
  have hv_supp : ∀ w : ℂ, R₀ + ‖z‖ ≤ ‖w‖ → dbar v w = 0 := by
    intro w hw
    rw [dbar_comp_add_left]
    apply hsupp
    have htri : ‖w‖ ≤ ‖z + w‖ + ‖z‖ := by
      calc ‖w‖ = ‖(z + w) - z‖ := by simp
        _ ≤ ‖z + w‖ + ‖z‖ := norm_sub_le _ _
    linarith
  have hint_v : Integrable (fun w : ℂ => dbar v w / w) volume :=
    integrable_dbar_div_id hv hv_supp
  have hint_shift : Integrable (fun ζ : ℂ => -(dbar v (ζ - z) / (ζ - z))) volume :=
    hint_v.neg.comp_sub_right z
  refine hint_shift.congr (Filter.Eventually.of_forall fun ζ => ?_)
  simp only [v]
  rw [dbar_comp_add_left, add_sub_cancel]
  have hsub : z - ζ = -(ζ - z) := by ring
  rw [hsub, div_neg]

private lemma dbar_polar_identity (L : ℂ →L[ℝ] ℂ) (θ : ℝ) :
    ((1 / 2 : ℂ) * (L 1 + Complex.I * L Complex.I)) * Complex.exp (-(θ : ℂ) * Complex.I) =
      (1 / 2 : ℂ) *
        (L (Complex.exp ((θ : ℂ) * Complex.I)) +
          Complex.I * L (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) := by
  have he : Complex.exp ((θ : ℂ) * Complex.I) =
      (Real.cos θ) • (1 : ℂ) + (Real.sin θ) • Complex.I := by
    rw [Complex.exp_mul_I]
    simp [Complex.real_smul, Complex.ofReal_cos, Complex.ofReal_sin]
  have hIe : Complex.I * Complex.exp ((θ : ℂ) * Complex.I) =
      (-Real.sin θ) • (1 : ℂ) + (Real.cos θ) • Complex.I := by
    rw [Complex.exp_mul_I]
    simp only [Complex.ofReal_cos, Complex.ofReal_sin, Complex.real_smul, Complex.ofReal_neg]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hneg : Complex.exp (-(θ : ℂ) * Complex.I) =
      (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    have : -(θ : ℂ) * Complex.I = ((-θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [this, Complex.exp_mul_I]
    simp [Complex.ofReal_cos, Complex.ofReal_sin, sub_eq_add_neg]
  rw [hIe, he, hneg, map_add, map_add, map_smul, map_smul, map_smul, map_smul]
  simp only [Complex.real_smul, Complex.ofReal_neg]
  ring_nf
  simp [Complex.I_sq]
  ring

lemma cauchy_pompeiu_zero {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hsupp : ∀ w : ℂ, R₀ ≤ ‖w‖ → dbar u w = 0)
    (htend : Tendsto u (cocompact ℂ) (𝓝 0)) :
    u 0 = -((Real.pi : ℂ)⁻¹) * ∫ w : ℂ, dbar u w / w := by
  let e : ℝ → ℂ := fun θ => Complex.exp ((θ : ℂ) * Complex.I)
  let G : ℝ × ℝ → ℂ := fun p => dbar u ((p.1 : ℂ) * e p.2) * Complex.exp (-(p.2 : ℂ) * Complex.I)
  let A : ℝ × ℝ → ℂ := fun p => fderiv ℝ u ((p.1 : ℂ) * e p.2) (e p.2)
  let B : ℝ × ℝ → ℂ := fun p => Complex.I * fderiv ℝ u ((p.1 : ℂ) * e p.2) (Complex.I * e p.2)
  have he_cont : Continuous e :=
    Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)
  have hpe_cont : Continuous (fun p : ℝ × ℝ => (p.1 : ℂ) * e p.2) :=
    (Complex.continuous_ofReal.comp continuous_fst).mul (he_cont.comp continuous_snd)
  have hA_cont : Continuous A :=
    ((hu.continuous_fderiv one_ne_zero).comp hpe_cont).clm_apply (he_cont.comp continuous_snd)
  have hB_cont : Continuous B :=
    continuous_const.mul
      (((hu.continuous_fderiv one_ne_zero).comp hpe_cont).clm_apply
        (continuous_const.mul (he_cont.comp continuous_snd)))
  have hGAB : ∀ p : ℝ × ℝ, G p = (1 / 2 : ℂ) * (A p + B p) := fun p =>
    dbar_polar_identity (fderiv ℝ u ((p.1 : ℂ) * e p.2)) p.2
  have hR_eq : ∀ R : ℝ, R₀ ≤ R →
      (∫ w : ℂ, dbar u w / w) =
        (1 / 2 : ℂ) * (∫ θ in Set.Ioo (-π) π, u ((R : ℂ) * e θ)) - (Real.pi : ℂ) * u 0 := by
    intro R hR
    have hRpos : 0 < R := lt_of_lt_of_le hR₀ hR
    have hpolar := Complex.integral_comp_polarCoord_symm (fun w : ℂ => dbar u w / w)
    rw [← hpolar]
    have hcongr :
        (∫ p in polarCoord.target,
            p.1 • (dbar u (Complex.polarCoord.symm p) / Complex.polarCoord.symm p)) =
        ∫ p in polarCoord.target, G p := by
      refine setIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
      rw [polarCoord_target] at hp
      have hp1 : 0 < p.1 := hp.1
      have hp1c : (p.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp1.ne'
      have hsymm : Complex.polarCoord.symm p = (p.1 : ℂ) * e p.2 := by
        rw [Complex.polarCoord_symm_apply]
        simp only [e, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
      rw [hsymm, Complex.real_smul]
      dsimp only [G]
      have hneg : -(p.2 : ℂ) * Complex.I = -((p.2 : ℂ) * Complex.I) := by ring
      rw [hneg, Complex.exp_neg]
      have hexp : Complex.exp ((p.2 : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
      dsimp only [e]
      field_simp [hp1c, hexp]
    rw [hcongr]
    have hsub : Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := fun p hp =>
      ⟨hp.1.1, hp.2⟩
    have hrestrict :
        (∫ p in polarCoord.target, G p) =
        ∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π, G p := by
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
        polarCoord.open_target.measurableSet hsub fun p hp => ?_
      have hp1_mem : p ∈ polarCoord.target := hp.1
      rw [polarCoord_target] at hp1_mem
      have hge : R ≤ p.1 := by
        by_contra hlt
        exact hp.2 ⟨⟨hp1_mem.1, lt_of_not_ge hlt⟩, hp1_mem.2⟩
      have hnorm : ‖(p.1 : ℂ) * e p.2‖ = p.1 := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hp1_mem.1.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      have h0 : dbar u ((p.1 : ℂ) * e p.2) = 0 := hsupp _ (by rw [hnorm]; linarith)
      simp [G, h0]
    rw [hrestrict]
    have hcomp_rect : IsCompact (Set.Icc (0 : ℝ) R ×ˢ Set.Icc (-π) π) :=
      isCompact_Icc.prod isCompact_Icc
    have hsub_rect : Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π ⊆ Set.Icc (0 : ℝ) R ×ˢ Set.Icc (-π) π :=
      Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
    have hA_int : IntegrableOn A (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π) volume :=
      (hA_cont.continuousOn.integrableOn_compact hcomp_rect).mono_set hsub_rect
    have hB_int : IntegrableOn B (Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π) volume :=
      (hB_cont.continuousOn.integrableOn_compact hcomp_rect).mono_set hsub_rect
    have hsplit :
        (∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π, G p) =
        (1 / 2 : ℂ) * ((∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π, A p) +
          (∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π, B p)) := by
      simp_rw [hGAB]
      rw [integral_const_mul, integral_add hA_int hB_int]
    rw [hsplit]
    have hB_zero : (∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π, B p) = 0 := by
      rw [Measure.volume_eq_prod, setIntegral_prod B hB_int]
      refine setIntegral_eq_zero_of_forall_eq_zero fun ρ hρ => ?_
      have hρ_pos : 0 < ρ := hρ.1
      have hρc : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ_pos.ne'
      have hderiv_θ : ∀ θ : ℝ,
          HasDerivAt (fun t : ℝ => u ((ρ : ℂ) * e t))
            ((ρ : ℂ) * fderiv ℝ u ((ρ : ℂ) * e θ) (Complex.I * e θ)) θ := by
        intro θ
        have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) * Complex.I) Complex.I θ := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := θ)).mul_const Complex.I
        have h2 : HasDerivAt e (e θ * Complex.I) θ := h1.cexp
        have h3 : HasDerivAt (fun t : ℝ => (ρ : ℂ) * e t) ((ρ : ℂ) * (Complex.I * e θ)) θ := by
          simpa [mul_comm, mul_left_comm, mul_assoc] using h2.const_mul (ρ : ℂ)
        have h4 : HasFDerivAt u (fderiv ℝ u ((ρ : ℂ) * e θ)) ((ρ : ℂ) * e θ) :=
          (hu.differentiable one_ne_zero ((ρ : ℂ) * e θ)).hasFDerivAt
        have h5 : HasDerivAt (fun t : ℝ => u ((ρ : ℂ) * e t))
            (fderiv ℝ u ((ρ : ℂ) * e θ) ((ρ : ℂ) * (Complex.I * e θ))) θ :=
          h4.comp_hasDerivAt θ h3
        have hlin : fderiv ℝ u ((ρ : ℂ) * e θ) ((ρ : ℂ) * (Complex.I * e θ)) =
            (ρ : ℂ) * fderiv ℝ u ((ρ : ℂ) * e θ) (Complex.I * e θ) := by
          simpa [Complex.real_smul] using map_smul (fderiv ℝ u ((ρ : ℂ) * e θ)) ρ (Complex.I * e θ)
        rwa [hlin] at h5
      have hB_eq : ∀ θ : ℝ, B (ρ, θ) =
          (Complex.I * (ρ : ℂ)⁻¹) * deriv (fun t : ℝ => u ((ρ : ℂ) * e t)) θ := by
        intro θ
        rw [(hderiv_θ θ).deriv]
        dsimp only [B]
        field_simp [hρc]
      simp_rw [hB_eq]
      rw [integral_const_mul, ← MeasureTheory.integral_Ioc_eq_integral_Ioo,
          ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
      have hftc :
          (∫ θ in (-π)..π, deriv (fun t : ℝ => u ((ρ : ℂ) * e t)) θ) =
            u ((ρ : ℂ) * e π) - u ((ρ : ℂ) * e (-π)) := by
        refine intervalIntegral.integral_deriv_eq_sub (fun θ _ => (hderiv_θ θ).differentiableAt) ?_
        have hcont_d : Continuous (fun θ : ℝ => deriv (fun t : ℝ => u ((ρ : ℂ) * e t)) θ) := by
          have : (fun θ : ℝ => deriv (fun t : ℝ => u ((ρ : ℂ) * e t)) θ) =
              fun θ => (ρ : ℂ) * fderiv ℝ u ((ρ : ℂ) * e θ) (Complex.I * e θ) :=
            funext fun θ => (hderiv_θ θ).deriv
          rw [this]
          exact continuous_const.mul
            (((hu.continuous_fderiv one_ne_zero).comp (continuous_const.mul he_cont)).clm_apply
              (continuous_const.mul he_cont))
        exact hcont_d.intervalIntegrable _ _
      rw [hftc]
      have he_eq : e π = e (-π) := by
        simp only [e, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg,
          inv_one]
      rw [he_eq, sub_self, mul_zero]
    rw [hB_zero, add_zero]
    have hA_val :
        (∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π, A p) =
        (∫ θ in Set.Ioo (-π) π, u ((R : ℂ) * e θ)) - (2 * Real.pi : ℂ) * u 0 := by
      have hswap :
          (∫ p in Set.Ioo (0 : ℝ) R ×ˢ Set.Ioo (-π) π, A p) =
          ∫ θ in Set.Ioo (-π) π, ∫ ρ in Set.Ioo (0 : ℝ) R, A (ρ, θ) := by
        rw [Measure.volume_eq_prod] at hA_int ⊢
        rw [setIntegral_prod A hA_int]
        have hA_int' : Integrable (Function.uncurry fun ρ θ => A (ρ, θ))
            ((volume.restrict (Set.Ioo (0 : ℝ) R)).prod (volume.restrict (Set.Ioo (-π) π))) := by
          rw [Measure.prod_restrict]
          exact hA_int
        exact integral_integral_swap hA_int'
      rw [hswap]
      have hinner : ∀ θ : ℝ,
          (∫ ρ in Set.Ioo (0 : ℝ) R, A (ρ, θ)) = u ((R : ℂ) * e θ) - u 0 := by
        intro θ
        have hderiv_ρ : ∀ ρ : ℝ,
            HasDerivAt (fun r : ℝ => u ((r : ℂ) * e θ)) (A (ρ, θ)) ρ := by
          intro ρ
          have h1 : HasDerivAt (fun r : ℝ => (r : ℂ) * e θ) (e θ) ρ := by
            simpa using (Complex.ofRealCLM.hasDerivAt (x := ρ)).mul_const (e θ)
          have h2 : HasFDerivAt u (fderiv ℝ u ((ρ : ℂ) * e θ)) ((ρ : ℂ) * e θ) :=
            (hu.differentiable one_ne_zero ((ρ : ℂ) * e θ)).hasFDerivAt
          exact h2.comp_hasDerivAt ρ h1
        have hA_eq : ∀ ρ : ℝ, A (ρ, θ) = deriv (fun r : ℝ => u ((r : ℂ) * e θ)) ρ :=
          fun ρ => (hderiv_ρ ρ).deriv.symm
        simp_rw [hA_eq]
        rw [← MeasureTheory.integral_Ioc_eq_integral_Ioo,
            ← intervalIntegral.integral_of_le hRpos.le]
        have hftc :
            (∫ ρ in (0 : ℝ)..R, deriv (fun r : ℝ => u ((r : ℂ) * e θ)) ρ) =
              u ((R : ℂ) * e θ) - u ((0 : ℂ) * e θ) := by
          refine intervalIntegral.integral_deriv_eq_sub (fun ρ _ => (hderiv_ρ ρ).differentiableAt) ?_
          have hcont_d : Continuous (fun ρ : ℝ => deriv (fun r : ℝ => u ((r : ℂ) * e θ)) ρ) := by
            have : (fun ρ : ℝ => deriv (fun r : ℝ => u ((r : ℂ) * e θ)) ρ) = fun ρ => A (ρ, θ) :=
              funext fun ρ => (hderiv_ρ ρ).deriv
            rw [this]
            exact hA_cont.comp (continuous_id.prodMk continuous_const)
          exact hcont_d.intervalIntegrable _ _
        simpa using hftc
      simp_rw [hinner]
      have hint_u : IntegrableOn (fun θ : ℝ => u ((R : ℂ) * e θ)) (Set.Ioo (-π) π) volume := by
        have hcont : Continuous (fun θ : ℝ => u ((R : ℂ) * e θ)) :=
          hu.continuous.comp (continuous_const.mul he_cont)
        exact (hcont.continuousOn.integrableOn_compact isCompact_Icc).mono_set
          Set.Ioo_subset_Icc_self
      have hint_c : IntegrableOn (fun _ : ℝ => u 0) (Set.Ioo (-π) π) volume :=
        integrableOn_const (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top.ne)
      rw [integral_sub hint_u hint_c, setIntegral_const]
      rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
      rw [Complex.real_smul]
      push_cast
      ring
    rw [hA_val]
    ring
  have hmain : (∫ w : ℂ, dbar u w / w) = -((Real.pi : ℂ) * u 0) := by
    rw [← sub_eq_zero, ← norm_eq_zero]
    refine le_antisymm ?_ (norm_nonneg _)
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    have hε' : 0 < ε / Real.pi := div_pos hε Real.pi_pos
    have hev := (Metric.tendsto_nhds.mp htend) (ε / Real.pi) hε'
    obtain ⟨B, hB⟩ := exists_norm_ge_of_eventually_cocompact hev
    let R : ℝ := max R₀ (max B 1)
    have hR_ge : R₀ ≤ R := le_max_left _ _
    have hR_B : B ≤ R := le_trans (le_max_left _ _) (le_max_right _ _)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
    rw [hR_eq R hR_ge]
    have hdiff :
        (1 / 2 : ℂ) * (∫ θ in Set.Ioo (-π) π, u ((R : ℂ) * e θ)) - (Real.pi : ℂ) * u 0 -
          -((Real.pi : ℂ) * u 0) =
        (1 / 2 : ℂ) * (∫ θ in Set.Ioo (-π) π, u ((R : ℂ) * e θ)) := by ring
    rw [hdiff, norm_mul]
    have hhalf : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [hhalf]
    have hbd : ∀ θ ∈ Set.Ioo (-π) π, ‖u ((R : ℂ) * e θ)‖ ≤ ε / Real.pi := by
      intro θ _
      have hnorm : ‖(R : ℂ) * e θ‖ = R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
            Complex.norm_exp_ofReal_mul_I, mul_one]
      have hlt := hB ((R : ℂ) * e θ) (by rw [hnorm]; exact hR_B)
      simpa [dist_zero_right] using hlt.le
    have hmeas : volume (Set.Ioo (-π) π) < ⊤ := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top
    have hint_le := norm_setIntegral_le_of_norm_le_const hmeas hbd
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])] at hint_le
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    calc (1 / 2 : ℝ) * ‖∫ θ in Set.Ioo (-π) π, u ((R : ℂ) * e θ)‖
        ≤ (1 / 2 : ℝ) * ((ε / Real.pi) * (π - -π)) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = ε := by field_simp [hpi_ne]; ring
  rw [hmain]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

theorem cauchy_pompeiu_of_tendsto_zero {u : ℂ → ℂ} (hu : ContDiff ℝ 1 u)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hsupp : ∀ w : ℂ, R₀ ≤ ‖w‖ → dbar u w = 0)
    (htend : Tendsto u (cocompact ℂ) (𝓝 0)) (z : ℂ) :
    u z = ((Real.pi : ℂ)⁻¹) * ∫ ζ : ℂ, dbar u ζ / (z - ζ) := by
  let v : ℂ → ℂ := fun w => u (z + w)
  have hv : ContDiff ℝ 1 v := hu.comp (contDiff_const.add contDiff_id)
  have hv_supp : ∀ w : ℂ, R₀ + ‖z‖ ≤ ‖w‖ → dbar v w = 0 := by
    intro w hw
    rw [dbar_comp_add_left]
    apply hsupp
    have htri : ‖w‖ ≤ ‖z + w‖ + ‖z‖ := by
      calc ‖w‖ = ‖(z + w) - z‖ := by simp
        _ ≤ ‖z + w‖ + ‖z‖ := norm_sub_le _ _
    linarith
  have hv_tend : Tendsto v (cocompact ℂ) (𝓝 0) :=
    htend.comp ((Homeomorph.addLeft z).map_cocompact.le)
  have h0 := cauchy_pompeiu_zero hv (by positivity) hv_supp hv_tend
  have hv0 : v 0 = u z := by simp [v]
  rw [hv0] at h0
  rw [h0]
  have hch : (∫ w : ℂ, dbar v w / w) = -(∫ ζ : ℂ, dbar u ζ / (z - ζ)) := by
    have h1 : (∫ w : ℂ, dbar v w / w) = ∫ ζ : ℂ, dbar v (ζ - z) / (ζ - z) :=
      (MeasureTheory.integral_sub_right_eq_self (fun w : ℂ => dbar v w / w) z).symm
    rw [h1, ← integral_neg]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    simp only [v]
    rw [dbar_comp_add_left, add_sub_cancel]
    have hsub : z - ζ = -(ζ - z) := by ring
    rw [hsub, div_neg, neg_neg]
  rw [hch]
  ring

theorem cauchy_pompeiu_residue_at_infty {u : ℂ → ℂ} {c : ℂ} (hu : ContDiff ℝ 1 u)
    {R₀ : ℝ} (hR₀ : 0 < R₀) (hsupp : ∀ w : ℂ, R₀ ≤ ‖w‖ → dbar u w = 0)
    (htend : Tendsto (fun z : ℂ => z * u z) (cocompact ℂ) (𝓝 c)) :
    c = ((Real.pi : ℂ)⁻¹) * ∫ ζ : ℂ, dbar u ζ := by
  have htend0 : Tendsto u (cocompact ℂ) (𝓝 0) := tendsto_zero_of_tendsto_mul_cocompact htend
  obtain ⟨M, hM_nonneg, hM⟩ := exists_norm_bound_dbar hu hsupp
  have hdbar_int : Integrable (dbar u) volume := by
    have h1 : IntegrableOn (dbar u) (closedBall (0 : ℂ) R₀) volume :=
      (continuous_dbar_of_contDiff hu).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R₀)
    refine (integrableOn_univ.mp ?_)
    rw [← Set.union_compl_self (closedBall (0 : ℂ) R₀)]
    refine h1.union ?_
    have hzero : Set.EqOn (dbar u) 0 (closedBall (0 : ℂ) R₀)ᶜ := fun w hw => by
      have hgt : R₀ < ‖w‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hw
      exact hsupp w hgt.le
    exact (integrableOn_zero).congr_fun hzero.symm isClosed_closedBall.isOpen_compl.measurableSet
  have htend_rhs :
      Tendsto (fun z : ℂ => z * u z) (cocompact ℂ) (𝓝 (((Real.pi : ℂ)⁻¹) * ∫ ζ : ℂ, dbar u ζ)) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let V : ℝ := volume.real (closedBall (0 : ℂ) R₀)
    have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
    let B : ℝ := max (2 * R₀) (4 * (Real.pi)⁻¹ * V * M * R₀ / ε + 1)
    filter_upwards [eventually_norm_ge_cocompact B] with z hz
    have hz_ge : 2 * R₀ ≤ ‖z‖ := le_trans (le_max_left _ _) hz
    have hz_pos : 0 < ‖z‖ := by linarith
    have huz := cauchy_pompeiu_of_tendsto_zero hu hR₀ hsupp htend0 z
    rw [huz, dist_eq_norm]
    have hdiff :
        z * (((Real.pi : ℂ)⁻¹) * ∫ ζ : ℂ, dbar u ζ / (z - ζ)) -
          ((Real.pi : ℂ)⁻¹) * ∫ ζ : ℂ, dbar u ζ =
        ((Real.pi : ℂ)⁻¹) * ∫ ζ : ℂ, dbar u ζ * (ζ / (z - ζ)) := by
      have hmul : z * (((Real.pi : ℂ)⁻¹) * ∫ ζ : ℂ, dbar u ζ / (z - ζ)) =
          ((Real.pi : ℂ)⁻¹) * ∫ ζ : ℂ, dbar u ζ * (z / (z - ζ)) := by
        rw [mul_left_comm, ← integral_const_mul]
        congr 1
        refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
        ring
      rw [hmul, ← mul_sub]
      congr 1
      have hint1 : Integrable (fun ζ : ℂ => dbar u ζ * (z / (z - ζ))) volume := by
        have := (integrable_dbar_div_sub hu hsupp z).const_mul z
        refine this.congr (Filter.Eventually.of_forall fun ζ => ?_)
        ring
      rw [← integral_sub hint1 hdbar_int]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
      by_cases hζ : ‖ζ‖ < R₀
      · have hne : z - ζ ≠ 0 := by
          intro h0
          have : ‖z‖ = ‖ζ‖ := by rw [sub_eq_zero.mp h0]
          linarith
        field_simp [hne]
        ring
      · dsimp only
        rw [hsupp ζ (not_lt.mp hζ)]
        ring
    rw [hdiff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    have hset_eq :
        (∫ ζ : ℂ, dbar u ζ * (ζ / (z - ζ))) =
        ∫ ζ in closedBall (0 : ℂ) R₀, dbar u ζ * (ζ / (z - ζ)) := by
      rw [← setIntegral_univ]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (Set.subset_univ _) fun ζ hζ => ?_
      have hgt : R₀ < ‖ζ‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hζ.2
      rw [hsupp ζ hgt.le, zero_mul]
    rw [hset_eq]
    have hbd : ∀ ζ ∈ closedBall (0 : ℂ) R₀,
        ‖dbar u ζ * (ζ / (z - ζ))‖ ≤ 2 * M * R₀ / ‖z‖ := by
      intro ζ hζ
      have hζ_le : ‖ζ‖ ≤ R₀ := by simpa [mem_closedBall, dist_zero_right] using hζ
      have hsub_ge : ‖z‖ / 2 ≤ ‖z - ζ‖ := by
        have htri : ‖z‖ - ‖ζ‖ ≤ ‖z - ζ‖ := norm_sub_norm_le z ζ
        linarith
      have hsub_pos : 0 < ‖z - ζ‖ := by linarith
      rw [norm_mul, norm_div]
      calc ‖dbar u ζ‖ * (‖ζ‖ / ‖z - ζ‖)
          ≤ M * (R₀ / (‖z‖ / 2)) := by
            refine mul_le_mul (hM ζ) ?_ (by positivity) hM_nonneg
            exact div_le_div₀ hR₀.le hζ_le (by positivity) hsub_ge
        _ = 2 * M * R₀ / ‖z‖ := by ring
    have hmeas : volume (closedBall (0 : ℂ) R₀) < ⊤ :=
      (isCompact_closedBall (0 : ℂ) R₀).measure_lt_top
    have hint_le := norm_setIntegral_le_of_norm_le_const hmeas hbd
    have hz_B : 4 * (Real.pi)⁻¹ * V * M * R₀ / ε < ‖z‖ := by
      have := le_trans (le_max_right (2 * R₀) _) hz
      linarith
    calc (Real.pi)⁻¹ * ‖∫ ζ in closedBall (0 : ℂ) R₀, dbar u ζ * (ζ / (z - ζ))‖
        ≤ (Real.pi)⁻¹ * ((2 * M * R₀ / ‖z‖) * V) :=
          mul_le_mul_of_nonneg_left hint_le (by positivity)
      _ = (2 * (Real.pi)⁻¹ * V * M * R₀) / ‖z‖ := by ring
      _ < ε := by
          rw [div_lt_iff₀ hz_pos]
          have h1 : 4 * (Real.pi)⁻¹ * V * M * R₀ < ‖z‖ * ε := (div_lt_iff₀ hε).mp hz_B
          have hnn : 0 ≤ 2 * (Real.pi)⁻¹ * V * M * R₀ := by positivity
          linarith
  exact tendsto_nhds_unique htend htend_rhs

/-! ### Section 5: Polar Norm Integrals and Square-Grid Discretization -/

lemma integrableOn_inv_norm_closedBall {r : ℝ} (_hr : 0 < r) :
    IntegrableOn (fun w : ℂ => ‖w‖⁻¹) (closedBall (0 : ℂ) r) volume := by
  rw [← integrable_indicator_iff isClosed_closedBall.measurableSet]
  refine ⟨((continuous_norm.measurable.inv).indicator isClosed_closedBall.measurableSet).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  rw [← Complex.lintegral_comp_polarCoord_symm]
  have hmeas : MeasurableSet (Set.Ioc (0 : ℝ) r ×ˢ Set.Ioo (-π) π) :=
    measurableSet_Ioc.prod measurableSet_Ioo
  have hle :
      (∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • ‖(closedBall (0 : ℂ) r).indicator (fun w : ℂ => ‖w‖⁻¹)
            (Complex.polarCoord.symm p)‖ₑ) ≤
      ∫⁻ _ in Set.Ioc (0 : ℝ) r ×ˢ Set.Ioo (-π) π, (1 : ℝ≥0∞) := by
    calc (∫⁻ p in polarCoord.target,
            ENNReal.ofReal p.1 • ‖(closedBall (0 : ℂ) r).indicator (fun w : ℂ => ‖w‖⁻¹)
              (Complex.polarCoord.symm p)‖ₑ)
        ≤ ∫⁻ p in polarCoord.target,
            (Set.Ioc (0 : ℝ) r ×ˢ Set.Ioo (-π) π).indicator (fun _ => (1 : ℝ≥0∞)) p := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_restrict_mem polarCoord.open_target.measurableSet] with p hp
          rw [polarCoord_target] at hp
          have hp1 : 0 < p.1 := hp.1
          have hnorm : ‖Complex.polarCoord.symm p‖ = p.1 := by
            rw [Complex.norm_polarCoord_symm, abs_of_pos hp1]
          by_cases hle_r : p.1 ≤ r
          · have hmem_rect : p ∈ Set.Ioc (0 : ℝ) r ×ˢ Set.Ioo (-π) π := ⟨⟨hp1, hle_r⟩, hp.2⟩
            have hmem_ball : Complex.polarCoord.symm p ∈ closedBall (0 : ℂ) r := by
              rw [mem_closedBall, dist_zero_right, hnorm]
              exact hle_r
            rw [Set.indicator_of_mem hmem_rect, Set.indicator_of_mem hmem_ball,
                ← ofReal_norm, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
                hnorm, smul_eq_mul, ← ENNReal.ofReal_mul hp1.le, mul_inv_cancel₀ hp1.ne',
                ENNReal.ofReal_one]
          · have hnot_ball : Complex.polarCoord.symm p ∉ closedBall (0 : ℂ) r := by
              rw [mem_closedBall, dist_zero_right, hnorm]
              exact hle_r
            rw [Set.indicator_of_notMem hnot_ball, enorm_zero, smul_zero]
            exact zero_le
      _ = ∫⁻ _ in Set.Ioc (0 : ℝ) r ×ˢ Set.Ioo (-π) π, (1 : ℝ≥0∞) := by
          rw [lintegral_indicator hmeas]
          have hsub : Set.Ioc (0 : ℝ) r ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := fun p hp =>
            ⟨hp.1.1, hp.2⟩
          rw [Measure.restrict_restrict hmeas, Set.inter_eq_self_of_subset_left hsub]
  refine lt_of_le_of_lt hle ?_
  rw [setLIntegral_const, one_mul, Measure.volume_eq_prod, Measure.prod_prod,
      Real.volume_Ioc, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

lemma setIntegral_inv_norm_closedBall {r : ℝ} (hr : 0 < r) :
    (∫ w in closedBall (0 : ℂ) r, ‖w‖⁻¹) = 2 * Real.pi * r := by
  rw [← integral_indicator isClosed_closedBall.measurableSet]
  rw [← Complex.integral_comp_polarCoord_symm]
  have hsub : Set.Ioc (0 : ℝ) r ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := fun p hp =>
    ⟨hp.1.1, hp.2⟩
  have hrestr :
      (∫ p in polarCoord.target,
          p.1 • (closedBall (0 : ℂ) r).indicator (fun w : ℂ => ‖w‖⁻¹) (Complex.polarCoord.symm p)) =
      ∫ p in Set.Ioc (0 : ℝ) r ×ˢ Set.Ioo (-π) π,
          p.1 • (closedBall (0 : ℂ) r).indicator (fun w : ℂ => ‖w‖⁻¹) (Complex.polarCoord.symm p) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet
      hsub fun p hp => ?_
    have hp1_mem : p ∈ polarCoord.target := hp.1
    rw [polarCoord_target] at hp1_mem
    have hgt : r < p.1 := by
      by_contra hle
      exact hp.2 ⟨⟨hp1_mem.1, not_lt.mp hle⟩, hp1_mem.2⟩
    have hp1 : 0 < p.1 := hp1_mem.1
    have hnot : Complex.polarCoord.symm p ∉ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp1]
      linarith
    rw [Set.indicator_of_notMem hnot, smul_zero]
  rw [hrestr]
  have hcongr :
      (∫ p in Set.Ioc (0 : ℝ) r ×ˢ Set.Ioo (-π) π,
          p.1 • (closedBall (0 : ℂ) r).indicator (fun w : ℂ => ‖w‖⁻¹) (Complex.polarCoord.symm p)) =
      ∫ _ in Set.Ioc (0 : ℝ) r ×ˢ Set.Ioo (-π) π, (1 : ℝ) := by
    refine setIntegral_congr_fun (measurableSet_Ioc.prod measurableSet_Ioo) fun p hp => ?_
    have hmem : Complex.polarCoord.symm p ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
      exact hp.1.2
    rw [Set.indicator_of_mem hmem, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1, smul_eq_mul,
        mul_inv_cancel₀ hp.1.1.ne']
  rw [hcongr, setIntegral_const, smul_eq_mul, mul_one, Measure.real,
      Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioc, Real.volume_Ioo,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (by linarith),
      ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
  ring

lemma integrableOn_inv_norm_sub_closedBall (z : ℂ) {r : ℝ} (hr : 0 < r) :
    IntegrableOn (fun ζ : ℂ => ‖z - ζ‖⁻¹) (closedBall z r) volume := by
  rw [← integrable_indicator_iff isClosed_closedBall.measurableSet]
  have h0 : Integrable ((closedBall (0 : ℂ) r).indicator (fun w : ℂ => ‖w‖⁻¹)) volume :=
    (integrable_indicator_iff isClosed_closedBall.measurableSet).mpr
      (integrableOn_inv_norm_closedBall hr)
  refine (h0.comp_sub_right z).congr (Filter.Eventually.of_forall fun ζ => ?_)
  dsimp only
  by_cases hζ : ζ ∈ closedBall z r
  · have hζ0 : ζ - z ∈ closedBall (0 : ℂ) r := by
      simpa [mem_closedBall, dist_eq_norm] using hζ
    rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ0, norm_sub_rev]
  · have hζ0 : ζ - z ∉ closedBall (0 : ℂ) r := by
      simpa [mem_closedBall, dist_eq_norm] using hζ
    rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ0]

lemma setIntegral_inv_norm_sub_closedBall (z : ℂ) {r : ℝ} (hr : 0 < r) :
    (∫ ζ in closedBall z r, ‖z - ζ‖⁻¹) = 2 * Real.pi * r := by
  rw [← integral_indicator isClosed_closedBall.measurableSet]
  have hcongr :
      (∫ ζ : ℂ, (closedBall z r).indicator (fun ζ : ℂ => ‖z - ζ‖⁻¹) ζ) =
      ∫ ζ : ℂ, (closedBall (0 : ℂ) r).indicator (fun w : ℂ => ‖w‖⁻¹) (ζ - z) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    dsimp only
    by_cases hζ : ζ ∈ closedBall z r
    · have hζ0 : ζ - z ∈ closedBall (0 : ℂ) r := by
        simpa [mem_closedBall, dist_eq_norm] using hζ
      rw [Set.indicator_of_mem hζ, Set.indicator_of_mem hζ0, norm_sub_rev]
    · have hζ0 : ζ - z ∉ closedBall (0 : ℂ) r := by
        simpa [mem_closedBall, dist_eq_norm] using hζ
      rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem hζ0]
  rw [hcongr, MeasureTheory.integral_sub_right_eq_self,
      integral_indicator isClosed_closedBall.measurableSet]
  exact setIntegral_inv_norm_closedBall hr

lemma integrableOn_inv_norm_sq_annulus (z : ℂ) {r R : ℝ} (hr : 0 < r) :
    IntegrableOn (fun ζ : ℂ => (‖z - ζ‖ ^ 2)⁻¹) (closedBall z R \ ball z r) volume := by
  have hcomp : IsCompact (closedBall z R \ ball z r) :=
    (isCompact_closedBall z R).diff isOpen_ball
  refine ContinuousOn.integrableOn_compact hcomp ?_
  refine ContinuousOn.inv₀ (((continuous_const.sub continuous_id).norm.pow 2).continuousOn) ?_
  intro ζ hζ
  have hge : r ≤ dist ζ z := by simpa [mem_ball, not_lt] using hζ.2
  have hpos : 0 < ‖z - ζ‖ := by
    rw [norm_sub_rev, ← dist_eq_norm]
    linarith
  exact pow_ne_zero 2 hpos.ne'

lemma setIntegral_inv_norm_sq_annulus (z : ℂ) {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    (∫ ζ in closedBall z R \ ball z r, (‖z - ζ‖ ^ 2)⁻¹) = 2 * Real.pi * Real.log (R / r) := by
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hmeas_ann : MeasurableSet (closedBall z R \ ball z r) :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  have hmeas_ann0 : MeasurableSet (closedBall (0 : ℂ) R \ ball (0 : ℂ) r) :=
    isClosed_closedBall.measurableSet.diff isOpen_ball.measurableSet
  rw [← integral_indicator hmeas_ann]
  have hcongr :
      (∫ ζ : ℂ, (closedBall z R \ ball z r).indicator (fun ζ : ℂ => (‖z - ζ‖ ^ 2)⁻¹) ζ) =
      ∫ ζ : ℂ, (closedBall (0 : ℂ) R \ ball (0 : ℂ) r).indicator
        (fun w : ℂ => (‖w‖ ^ 2)⁻¹) (ζ - z) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
    dsimp only
    have hiff : ζ ∈ closedBall z R \ ball z r ↔ ζ - z ∈ closedBall (0 : ℂ) R \ ball (0 : ℂ) r := by
      simp [mem_closedBall, mem_ball, dist_eq_norm]
    by_cases hζ : ζ ∈ closedBall z R \ ball z r
    · rw [Set.indicator_of_mem hζ, Set.indicator_of_mem (hiff.mp hζ), norm_sub_rev]
    · rw [Set.indicator_of_notMem hζ, Set.indicator_of_notMem (mt hiff.mpr hζ)]
  rw [hcongr, MeasureTheory.integral_sub_right_eq_self, ← Complex.integral_comp_polarCoord_symm]
  have hsub : Set.Icc r R ×ˢ Set.Ioo (-π) π ⊆ polarCoord.target := fun p hp =>
    ⟨lt_of_lt_of_le hr hp.1.1, hp.2⟩
  have hrestr :
      (∫ p in polarCoord.target,
          p.1 • (closedBall (0 : ℂ) R \ ball (0 : ℂ) r).indicator (fun w : ℂ => (‖w‖ ^ 2)⁻¹)
            (Complex.polarCoord.symm p)) =
      ∫ p in Set.Icc r R ×ˢ Set.Ioo (-π) π,
          p.1 • (closedBall (0 : ℂ) R \ ball (0 : ℂ) r).indicator (fun w : ℂ => (‖w‖ ^ 2)⁻¹)
            (Complex.polarCoord.symm p) := by
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero polarCoord.open_target.measurableSet
      hsub fun p hp => ?_
    have hp1_mem : p ∈ polarCoord.target := hp.1
    rw [polarCoord_target] at hp1_mem
    have hp1 : 0 < p.1 := hp1_mem.1
    have hnot : Complex.polarCoord.symm p ∉ closedBall (0 : ℂ) R \ ball (0 : ℂ) r := by
      intro hmem
      have h1 : p.1 ≤ R := by
        have := hmem.1
        rwa [mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp1] at this
      have h2 : r ≤ p.1 := by
        have := hmem.2
        rwa [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm, abs_of_pos hp1, not_lt] at this
      exact hp.2 ⟨⟨h2, h1⟩, hp1_mem.2⟩
    rw [Set.indicator_of_notMem hnot, smul_zero]
  rw [hrestr]
  have hcongr2 :
      (∫ p in Set.Icc r R ×ˢ Set.Ioo (-π) π,
          p.1 • (closedBall (0 : ℂ) R \ ball (0 : ℂ) r).indicator (fun w : ℂ => (‖w‖ ^ 2)⁻¹)
            (Complex.polarCoord.symm p)) =
      ∫ p in Set.Icc r R ×ˢ Set.Ioo (-π) π, p.1⁻¹ := by
    refine setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Ioo) fun p hp => ?_
    have hp1 : 0 < p.1 := lt_of_lt_of_le hr hp.1.1
    have hmem : Complex.polarCoord.symm p ∈ closedBall (0 : ℂ) R \ ball (0 : ℂ) r := by
      refine ⟨?_, ?_⟩
      · simpa [mem_closedBall, dist_zero_right, Complex.norm_polarCoord_symm,
          abs_of_pos hp1] using hp.1.2
      · simpa [mem_ball, dist_zero_right, Complex.norm_polarCoord_symm,
          abs_of_pos hp1, not_lt] using hp.1.1
    rw [Set.indicator_of_mem hmem, Complex.norm_polarCoord_symm, abs_of_pos hp1, smul_eq_mul]
    field_simp [hp1.ne']
  rw [hcongr2]
  have hint_prod : IntegrableOn (fun p : ℝ × ℝ => p.1⁻¹) (Set.Icc r R ×ˢ Set.Ioo (-π) π) volume := by
    have hcont : ContinuousOn (fun p : ℝ × ℝ => p.1⁻¹) (Set.Icc r R ×ˢ Set.Icc (-π) π) :=
      ContinuousOn.inv₀ continuous_fst.continuousOn fun p hp => (lt_of_lt_of_le hr hp.1.1).ne'
    exact (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Subset.rfl Set.Ioo_subset_Icc_self)
  rw [Measure.volume_eq_prod] at hint_prod ⊢
  rw [setIntegral_prod (fun p : ℝ × ℝ => p.1⁻¹) hint_prod]
  have hvol : volume.real (Set.Ioo (-π) π) = 2 * Real.pi := by
    rw [Measure.real, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith [Real.pi_pos])]
    ring
  simp_rw [setIntegral_const, smul_eq_mul, hvol]
  rw [integral_const_mul, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le hrR, integral_inv_of_pos hr hR]

/-! ### Square-Grid Partition of `[-R₀, R₀) × [-R₀, R₀)` -/

/-- The `p`-th 1D half-open subinterval of `[-R₀, R₀)` of length `2 R₀ / N`. -/
noncomputable def gridIco (R₀ : ℝ) (N : ℕ) (p : Fin N) : Set ℝ :=
  Set.Ico (-R₀ + (p : ℝ) * (2 * R₀ / (N : ℝ))) (-R₀ + ((p : ℝ) + 1) * (2 * R₀ / (N : ℝ)))

/-- The `(p, q)`-th half-open grid square in `ℂ`. -/
noncomputable def gridSquare (R₀ : ℝ) (N : ℕ) (idx : Fin N × Fin N) : Set ℂ :=
  { ζ : ℂ | ζ.re ∈ gridIco R₀ N idx.1 ∧ ζ.im ∈ gridIco R₀ N idx.2 }

/-- The center of the `(p, q)`-th grid square in `ℂ`. -/
noncomputable def gridCenter (R₀ : ℝ) (N : ℕ) (idx : Fin N × Fin N) : ℂ :=
  ⟨-R₀ + ((idx.1 : ℝ) + 1 / 2) * (2 * R₀ / (N : ℝ)),
   -R₀ + ((idx.2 : ℝ) + 1 / 2) * (2 * R₀ / (N : ℝ))⟩

/-- The bounding half-open square `[-R₀, R₀) × [-R₀, R₀)` in `ℂ`. -/
def bigSquare (R₀ : ℝ) : Set ℂ :=
  { ζ : ℂ | ζ.re ∈ Set.Ico (-R₀) R₀ ∧ ζ.im ∈ Set.Ico (-R₀) R₀ }

lemma measurableSet_re_im_rect {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableSet { ζ : ℂ | ζ.re ∈ s ∧ ζ.im ∈ t } := by
  have heq : { ζ : ℂ | ζ.re ∈ s ∧ ζ.im ∈ t } =
      Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) := by
    ext ζ; simp [Complex.measurableEquivRealProd]
  rw [heq]
  exact Complex.measurableEquivRealProd.measurable (hs.prod ht)

lemma volume_re_im_rect {s t : Set ℝ} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    volume { ζ : ℂ | ζ.re ∈ s ∧ ζ.im ∈ t } = volume s * volume t := by
  have heq : { ζ : ℂ | ζ.re ∈ s ∧ ζ.im ∈ t } =
      Complex.measurableEquivRealProd ⁻¹' (s ×ˢ t) := by
    ext ζ; simp [Complex.measurableEquivRealProd]
  rw [heq, Complex.volume_preserving_equiv_real_prod.measure_preimage
        (hs.prod ht).nullMeasurableSet, Measure.volume_eq_prod, Measure.prod_prod]

lemma measurableSet_gridSquare (R₀ : ℝ) (N : ℕ) (idx : Fin N × Fin N) :
    MeasurableSet (gridSquare R₀ N idx) :=
  measurableSet_re_im_rect measurableSet_Ico measurableSet_Ico

lemma volume_gridSquare {R₀ : ℝ} (hR₀ : 0 < R₀) {N : ℕ} (hN : 0 < N)
    (idx : Fin N × Fin N) :
    volume (gridSquare R₀ N idx) = ENNReal.ofReal ((2 * R₀ / (N : ℝ)) ^ 2) := by
  have hh : 0 < 2 * R₀ / (N : ℝ) := by positivity
  rw [gridSquare, gridIco, gridIco, volume_re_im_rect measurableSet_Ico measurableSet_Ico,
      Real.volume_Ico, Real.volume_Ico]
  have h1 : -R₀ + ((idx.1 : ℝ) + 1) * (2 * R₀ / (N : ℝ)) -
      (-R₀ + (idx.1 : ℝ) * (2 * R₀ / (N : ℝ))) = 2 * R₀ / (N : ℝ) := by ring
  have h2 : -R₀ + ((idx.2 : ℝ) + 1) * (2 * R₀ / (N : ℝ)) -
      (-R₀ + (idx.2 : ℝ) * (2 * R₀ / (N : ℝ))) = 2 * R₀ / (N : ℝ) := by ring
  rw [h1, h2, ← ENNReal.ofReal_mul hh.le, sq]

lemma disjoint_gridIco {R₀ : ℝ} (hR₀ : 0 < R₀) {N : ℕ} (hN : 0 < N)
    {p q : Fin N} (hpq : p ≠ q) :
    Disjoint (gridIco R₀ N p) (gridIco R₀ N q) := by
  have hh : 0 < 2 * R₀ / (N : ℝ) := by positivity
  rw [Set.disjoint_left]
  intro x hxp hxq
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hpq) with hlt | hgt
  · have hle : (p : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
    have hmul : ((p : ℝ) + 1) * (2 * R₀ / (N : ℝ)) ≤ (q : ℝ) * (2 * R₀ / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hle hh.le
    linarith [hxp.2, hxq.1]
  · have hle : (q : ℝ) + 1 ≤ (p : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
    have hmul : ((q : ℝ) + 1) * (2 * R₀ / (N : ℝ)) ≤ (p : ℝ) * (2 * R₀ / (N : ℝ)) :=
      mul_le_mul_of_nonneg_right hle hh.le
    linarith [hxq.2, hxp.1]

lemma disjoint_gridSquare {R₀ : ℝ} (hR₀ : 0 < R₀) {N : ℕ} (hN : 0 < N)
    {idx₁ idx₂ : Fin N × Fin N} (hne : idx₁ ≠ idx₂) :
    Disjoint (gridSquare R₀ N idx₁) (gridSquare R₀ N idx₂) := by
  rw [Set.disjoint_left]
  intro ζ h1 h2
  by_cases hfst : idx₁.1 = idx₂.1
  · have hsnd : idx₁.2 ≠ idx₂.2 := fun h => hne (Prod.ext hfst h)
    exact Set.disjoint_left.mp (disjoint_gridIco hR₀ hN hsnd) h1.2 h2.2
  · exact Set.disjoint_left.mp (disjoint_gridIco hR₀ hN hfst) h1.1 h2.1

lemma exists_mem_gridIco {R₀ : ℝ} (hR₀ : 0 < R₀) {N : ℕ} (hN : 0 < N)
    {x : ℝ} (hx : x ∈ Set.Ico (-R₀) R₀) :
    ∃ p : Fin N, x ∈ gridIco R₀ N p := by
  let h : ℝ := 2 * R₀ / (N : ℝ)
  have hh : 0 < h := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let k : ℕ := Nat.floor ((x + R₀) / h)
  have hnonneg : 0 ≤ (x + R₀) / h := div_nonneg (by linarith [hx.1]) hh.le
  have hk_le : (k : ℝ) ≤ (x + R₀) / h := Nat.floor_le hnonneg
  have hk_lt_add : (x + R₀) / h < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hlt_N : (x + R₀) / h < (N : ℝ) := by
    rw [div_lt_iff₀ hh]
    have hNh : (N : ℝ) * h = 2 * R₀ := by dsimp [h]; field_simp [hNpos.ne']
    linarith [hx.2]
  have hk_lt : k < N := Nat.cast_lt.mp (lt_of_le_of_lt hk_le hlt_N)
  refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
  · have h1 : (k : ℝ) * h ≤ x + R₀ := (le_div_iff₀ hh).mp hk_le
    dsimp [h] at h1
    linarith
  · have h2 : x + R₀ < ((k : ℝ) + 1) * h := (div_lt_iff₀ hh).mp hk_lt_add
    dsimp [h] at h2
    linarith

lemma exists_mem_gridSquare {R₀ : ℝ} (hR₀ : 0 < R₀) {N : ℕ} (hN : 0 < N)
    {ζ : ℂ} (hζ : ζ ∈ bigSquare R₀) :
    ∃ idx : Fin N × Fin N, ζ ∈ gridSquare R₀ N idx := by
  obtain ⟨p, hp⟩ := exists_mem_gridIco hR₀ hN hζ.1
  obtain ⟨q, hq⟩ := exists_mem_gridIco hR₀ hN hζ.2
  exact ⟨(p, q), hp, hq⟩

lemma gridSquare_subset_bigSquare {R₀ : ℝ} (hR₀ : 0 < R₀) {N : ℕ} (hN : 0 < N)
    (idx : Fin N × Fin N) :
    gridSquare R₀ N idx ⊆ bigSquare R₀ := by
  have hh : 0 < 2 * R₀ / (N : ℝ) := by positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNh : (N : ℝ) * (2 * R₀ / (N : ℝ)) = 2 * R₀ := by field_simp [hNpos.ne']
  intro ζ hζ
  have hp_le : (idx.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt idx.1.2
  have hq_le : (idx.2 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt idx.2.2
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · have : 0 ≤ (idx.1 : ℝ) * (2 * R₀ / (N : ℝ)) := by positivity
    linarith [hζ.1.1]
  · have : ((idx.1 : ℝ) + 1) * (2 * R₀ / (N : ℝ)) ≤ 2 * R₀ := by
      calc ((idx.1 : ℝ) + 1) * (2 * R₀ / (N : ℝ))
          ≤ (N : ℝ) * (2 * R₀ / (N : ℝ)) := mul_le_mul_of_nonneg_right hp_le hh.le
        _ = 2 * R₀ := hNh
    linarith [hζ.1.2]
  · have : 0 ≤ (idx.2 : ℝ) * (2 * R₀ / (N : ℝ)) := by positivity
    linarith [hζ.2.1]
  · have : ((idx.2 : ℝ) + 1) * (2 * R₀ / (N : ℝ)) ≤ 2 * R₀ := by
      calc ((idx.2 : ℝ) + 1) * (2 * R₀ / (N : ℝ))
          ≤ (N : ℝ) * (2 * R₀ / (N : ℝ)) := mul_le_mul_of_nonneg_right hq_le hh.le
        _ = 2 * R₀ := hNh
    linarith [hζ.2.2]

lemma ball_subset_bigSquare {R₀ : ℝ} :
    Metric.ball (0 : ℂ) R₀ ⊆ bigSquare R₀ := by
  intro ζ hζ
  have hnorm : ‖ζ‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hζ
  have hre : |ζ.re| < R₀ := lt_of_le_of_lt (Complex.abs_re_le_norm ζ) hnorm
  have him : |ζ.im| < R₀ := lt_of_le_of_lt (Complex.abs_im_le_norm ζ) hnorm
  exact ⟨⟨(abs_lt.mp hre).1.le, (abs_lt.mp hre).2⟩, ⟨(abs_lt.mp him).1.le, (abs_lt.mp him).2⟩⟩

lemma norm_le_two_mul_of_mem_bigSquare {R₀ : ℝ} (hR₀ : 0 < R₀) {ζ : ℂ} (hζ : ζ ∈ bigSquare R₀) :
    ‖ζ‖ ≤ 2 * R₀ := by
  have hre : |ζ.re| ≤ R₀ := abs_le.mpr ⟨hζ.1.1, hζ.1.2.le⟩
  have him : |ζ.im| ≤ R₀ := abs_le.mpr ⟨hζ.2.1, hζ.2.2.le⟩
  have hsq : ‖ζ‖ ^ 2 ≤ (2 * R₀) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : ζ.re * ζ.re ≤ R₀ ^ 2 := by nlinarith [abs_le.mp hre]
    have h2 : ζ.im * ζ.im ≤ R₀ ^ 2 := by nlinarith [abs_le.mp him]
    nlinarith
  nlinarith [norm_nonneg ζ]

lemma dist_le_of_mem_gridSquare {R₀ : ℝ} (hR₀ : 0 < R₀) {N : ℕ} (hN : 0 < N)
    {idx : Fin N × Fin N} {ζ : ℂ} (hζ : ζ ∈ gridSquare R₀ N idx) :
    dist ζ (gridCenter R₀ N idx) ≤ (3 / 4 : ℝ) * (2 * R₀ / (N : ℝ)) := by
  let h : ℝ := 2 * R₀ / (N : ℝ)
  have hh : 0 < h := by positivity
  have hre : |(ζ - gridCenter R₀ N idx).re| ≤ h / 2 := by
    rw [Complex.sub_re, abs_le]
    dsimp [gridCenter, h]
    constructor <;> linarith [hζ.1.1, hζ.1.2]
  have him : |(ζ - gridCenter R₀ N idx).im| ≤ h / 2 := by
    rw [Complex.sub_im, abs_le]
    dsimp [gridCenter, h]
    constructor <;> linarith [hζ.2.1, hζ.2.2]
  have hsq : ‖ζ - gridCenter R₀ N idx‖ ^ 2 ≤ ((3 / 4 : ℝ) * h) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    have h1 : (ζ - gridCenter R₀ N idx).re * (ζ - gridCenter R₀ N idx).re ≤ (h / 2) ^ 2 := by
      nlinarith [abs_le.mp hre]
    have h2 : (ζ - gridCenter R₀ N idx).im * (ζ - gridCenter R₀ N idx).im ≤ (h / 2) ^ 2 := by
      nlinarith [abs_le.mp him]
    nlinarith
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (ζ - gridCenter R₀ N idx)]

lemma dist_gridCenter_ge {R₀ : ℝ} (hR₀ : 0 < R₀) {N : ℕ} (hN : 0 < N)
    {idx₁ idx₂ : Fin N × Fin N} (hne : idx₁ ≠ idx₂) :
    2 * R₀ / (N : ℝ) ≤ dist (gridCenter R₀ N idx₁) (gridCenter R₀ N idx₂) := by
  let h : ℝ := 2 * R₀ / (N : ℝ)
  have hh : 0 < h := by positivity
  rw [dist_eq_norm]
  by_cases hfst : idx₁.1 = idx₂.1
  · have hsnd : idx₁.2 ≠ idx₂.2 := fun h => hne (Prod.ext hfst h)
    have hdiff : (1 : ℝ) ≤ |(idx₁.2 : ℝ) - (idx₂.2 : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hsnd) with hlt | hgt
      · have : (idx₁.2 : ℝ) + 1 ≤ (idx₂.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (idx₂.2 : ℝ) + 1 ≤ (idx₁.2 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have him : h ≤ |(gridCenter R₀ N idx₁ - gridCenter R₀ N idx₂).im| := by
      rw [Complex.sub_im]
      have heq : (gridCenter R₀ N idx₁).im - (gridCenter R₀ N idx₂).im =
          ((idx₁.2 : ℝ) - (idx₂.2 : ℝ)) * h := by dsimp [gridCenter, h]; ring
      rw [heq, abs_mul, abs_of_pos hh]
      nlinarith
    exact him.trans (Complex.abs_im_le_norm _)
  · have hdiff : (1 : ℝ) ≤ |(idx₁.1 : ℝ) - (idx₂.1 : ℝ)| := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hfst) with hlt | hgt
      · have : (idx₁.1 : ℝ) + 1 ≤ (idx₂.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
        rw [abs_of_neg (by linarith)]
        linarith
      · have : (idx₂.1 : ℝ) + 1 ≤ (idx₁.1 : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
        rw [abs_of_pos (by linarith)]
        linarith
    have hre : h ≤ |(gridCenter R₀ N idx₁ - gridCenter R₀ N idx₂).re| := by
      rw [Complex.sub_re]
      have heq : (gridCenter R₀ N idx₁).re - (gridCenter R₀ N idx₂).re =
          ((idx₁.1 : ℝ) - (idx₂.1 : ℝ)) * h := by dsimp [gridCenter, h]; ring
      rw [heq, abs_mul, abs_of_pos hh]
      nlinarith
    exact hre.trans (Complex.abs_re_le_norm _)

private lemma log_five_fourths_mul_le (N : ℕ) (hN : 0 < N) :
    Real.log (5 * (N : ℝ) / 4) ≤ 4 * Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hy : 0 < 5 * (N : ℝ) / 4 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (5 * (N : ℝ) / 4) := Real.sqrt_pos.mpr hy
  have h1 : Real.log (Real.sqrt (5 * (N : ℝ) / 4)) ≤ Real.sqrt (5 * (N : ℝ) / 4) - 1 :=
    Real.log_le_sub_one_of_pos hsqrt_pos
  rw [Real.log_sqrt hy.le] at h1
  have h2 : Real.sqrt (5 * (N : ℝ) / 4) ≤ Real.sqrt (4 * (N : ℝ)) :=
    Real.sqrt_le_sqrt (by linarith)
  have h3 : Real.sqrt (4 * (N : ℝ)) = 2 * Real.sqrt (N : ℝ) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
    rw [h4]
  linarith

lemma exists_equal_radius_disks_approx
    {g : ℂ → ℂ} {c : ℂ} {K_supp : Set ℂ} {δ ε : ℝ}
    (hg_cd : ContDiff ℝ 1 g)
    (hg_tend : Tendsto (fun z : ℂ => z * g z) (cocompact ℂ) (𝓝 c))
    (hK_comp : IsCompact K_supp)
    (hg_dbar : ∀ ζ : ℂ, ζ ∉ K_supp → dbar g ζ = 0)
    (hδ : 0 < δ) (hε : 0 < ε) :
    ∃ (R₀ : ℝ) (N : ℕ) (S : Finset (Fin N × Fin N)) (a : Fin N × Fin N → ℂ),
      0 < R₀ ∧ 0 < N ∧ 2 * R₀ / (N : ℝ) < δ / 10 ∧
      (∀ idx ∈ S, (gridSquare R₀ N idx ∩ K_supp).Nonempty) ∧
      (∑ idx ∈ S, a idx = c) ∧
      (∀ z : ℂ, z ∉ ⋃ idx ∈ S, closedBall (gridCenter R₀ N idx) ((2 * R₀ / (N : ℝ)) / 4) →
        ‖(∑ idx ∈ S, a idx / (z - gridCenter R₀ N idx)) - g z‖ ≤ ε) := by
  classical
  obtain ⟨R₁, hR₁⟩ := hK_comp.isBounded.subset_closedBall (0 : ℂ)
  let R₀ : ℝ := max R₁ 0 + 1
  have hR₀ : 0 < R₀ := by dsimp [R₀]; linarith [le_max_right R₁ 0]
  have hK_ball : K_supp ⊆ Metric.ball (0 : ℂ) R₀ := fun ζ hζ => by
    have hle : dist ζ 0 ≤ R₁ := hR₁ hζ
    change dist ζ 0 < max R₁ 0 + 1
    linarith [le_max_left R₁ 0]
  have hsupp_ball : ∀ ζ : ℂ, R₀ ≤ ‖ζ‖ → dbar g ζ = 0 := fun ζ hζ => by
    apply hg_dbar
    intro hk
    have hlt : ‖ζ‖ < R₀ := by simpa [mem_ball, dist_zero_right] using hK_ball hk
    linarith
  obtain ⟨M, hM_nonneg, hM⟩ := exists_norm_bound_dbar hg_cd hsupp_ball
  let C : ℝ := (Real.pi)⁻¹ * (M * (2 * R₀) * (256 + 8 * Real.pi + 8) +
    2 * M * (2 * Real.pi) * (8 * R₀))
  have hC_nonneg : 0 ≤ C := by dsimp [C]; positivity
  let N : ℕ := max 1 (max (Nat.ceil (20 * R₀ / δ) + 1) (Nat.ceil ((C / ε) ^ 2) + 1))
  have hN : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (le_max_left 1 _ : 1 ≤ N)
  let h : ℝ := 2 * R₀ / (N : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  have hh_lt : h < δ / 10 := by
    have hN_gt : 20 * R₀ / δ < (N : ℝ) := by
      have hceil : 20 * R₀ / δ ≤ (Nat.ceil (20 * R₀ / δ) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil (20 * R₀ / δ) + 1 : ℕ) ≤ N :=
        le_trans (le_max_left _ _) (le_max_right _ _)
      have hle' : (Nat.ceil (20 * R₀ / δ) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hle
      linarith
    dsimp [h]
    rw [div_lt_iff₀ hNpos]
    have hmul : 20 * R₀ < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN_gt
    linarith
  have hC_sqrt_le : C / Real.sqrt (N : ℝ) ≤ ε := by
    have hsq_le : (C / ε) ^ 2 ≤ (N : ℝ) := by
      have hceil : (C / ε) ^ 2 ≤ (Nat.ceil ((C / ε) ^ 2) : ℝ) := Nat.le_ceil _
      have hle : (Nat.ceil ((C / ε) ^ 2) + 1 : ℕ) ≤ N :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      have hle' : (Nat.ceil ((C / ε) ^ 2) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hle
      linarith
    have hsqrt_ge : C / ε ≤ Real.sqrt (N : ℝ) := by
      calc C / ε = Real.sqrt ((C / ε) ^ 2) := (Real.sqrt_sq (div_nonneg hC_nonneg hε.le)).symm
        _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt hsq_le
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    rw [div_le_iff₀ hsqrt_pos]
    have h1 : C ≤ Real.sqrt (N : ℝ) * ε := (div_le_iff₀ hε).mp hsqrt_ge
    linarith
  let S : Finset (Fin N × Fin N) :=
    Finset.univ.filter (fun idx => (gridSquare R₀ N idx ∩ K_supp).Nonempty)
  let a : Fin N × Fin N → ℂ := fun idx => ((Real.pi : ℂ)⁻¹) * ∫ ζ in gridSquare R₀ N idx, dbar g ζ
  have hK_cov : K_supp ⊆ ⋃ idx ∈ S, gridSquare R₀ N idx := by
    intro ζ hζ
    have hbig : ζ ∈ bigSquare R₀ := ball_subset_bigSquare (hK_ball hζ)
    obtain ⟨idx, hidx⟩ := exists_mem_gridSquare hR₀ hN hbig
    refine Set.mem_iUnion₂.mpr ⟨idx, ?_, hidx⟩
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨ζ, hidx, hζ⟩
  have hdbar_int : Integrable (dbar g) volume := by
    have h1 : IntegrableOn (dbar g) (closedBall (0 : ℂ) R₀) volume :=
      (continuous_dbar_of_contDiff hg_cd).continuousOn.integrableOn_compact
        (isCompact_closedBall 0 R₀)
    refine integrableOn_univ.mp ?_
    rw [← Set.union_compl_self (closedBall (0 : ℂ) R₀)]
    refine h1.union ?_
    have hzero : Set.EqOn (dbar g) 0 (closedBall (0 : ℂ) R₀)ᶜ := fun w hw => by
      have hgt : R₀ < ‖w‖ := by simpa [mem_closedBall, dist_zero_right, not_le] using hw
      exact hsupp_ball w hgt.le
    exact integrableOn_zero.congr_fun hzero.symm isClosed_closedBall.isOpen_compl.measurableSet
  have hS_disj : Set.PairwiseDisjoint (S : Set (Fin N × Fin N)) (gridSquare R₀ N) :=
    fun idx₁ _ idx₂ _ hne => disjoint_gridSquare hR₀ hN hne
  have hsum_a : ∑ idx ∈ S, a idx = c := by
    rw [cauchy_pompeiu_residue_at_infty hg_cd hR₀ hsupp_ball hg_tend]
    dsimp only [a]
    rw [← Finset.mul_sum]
    congr 1
    rw [← integral_biUnion_finset S (fun idx _ => measurableSet_gridSquare R₀ N idx) hS_disj
          (fun idx _ => hdbar_int.integrableOn)]
    symm
    conv_lhs => rw [← setIntegral_univ]
    refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (Set.subset_univ _)
      fun ζ hζ => ?_
    exact hg_dbar ζ fun hk => hζ.2 (hK_cov hk)
  refine ⟨R₀, N, S, a, hR₀, hN, hh_lt, ?_, hsum_a, ?_⟩
  · intro idx hidx
    simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and] using hidx
  · intro z hz
    have htend0 : Tendsto g (cocompact ℂ) (𝓝 0) := tendsto_zero_of_tendsto_mul_cocompact hg_tend
    have hint_sub : Integrable (fun ζ : ℂ => dbar g ζ / (z - ζ)) volume :=
      integrable_dbar_div_sub hg_cd hsupp_ball z
    have hgz : g z = ((Real.pi : ℂ)⁻¹) *
        ∑ idx ∈ S, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ) := by
      rw [cauchy_pompeiu_of_tendsto_zero hg_cd hR₀ hsupp_ball htend0 z]
      congr 1
      rw [← integral_biUnion_finset S (fun idx _ => measurableSet_gridSquare R₀ N idx) hS_disj
            (fun idx _ => hint_sub.integrableOn)]
      rw [← setIntegral_univ]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ (Set.subset_univ _)
        fun ζ hζ => ?_
      rw [hg_dbar ζ fun hk => hζ.2 (hK_cov hk), zero_div]
    have hRz : (∑ idx ∈ S, a idx / (z - gridCenter R₀ N idx)) = ((Real.pi : ℂ)⁻¹) *
        ∑ idx ∈ S, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx) := by
      dsimp only [a]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [mul_div_assoc, integral_div]
    rw [hRz, hgz, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    let Near : Finset (Fin N × Fin N) :=
      S.filter (fun idx => dist z (gridCenter R₀ N idx) ≤ 3 * h)
    let Far : Finset (Fin N × Fin N) :=
      S.filter (fun idx => ¬ dist z (gridCenter R₀ N idx) ≤ 3 * h)
    have hsplit_sum :
        (∑ idx ∈ S, ((∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
          (∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ)))) =
        (∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
        (∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ)) +
        (∑ idx ∈ Far, ((∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
          (∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ)))) := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.sum_filter_add_sum_filter_not S
        (fun idx => dist z (gridCenter R₀ N idx) ≤ 3 * h) _).symm
    -- Geometric containment for `Near`: every square in `Near` lies inside `closedBall z (4 * h)`.
    have hNear_ball : ∀ idx ∈ Near, gridSquare R₀ N idx ⊆ closedBall z (4 * h) := by
      intro idx hidx ζ hζ
      have hidx_dist : dist z (gridCenter R₀ N idx) ≤ 3 * h := (Finset.mem_filter.mp hidx).2
      have hζ_dist : dist ζ (gridCenter R₀ N idx) ≤ (3 / 4 : ℝ) * h :=
        dist_le_of_mem_gridSquare hR₀ hN hζ
      rw [mem_closedBall]
      have htri := dist_triangle ζ (gridCenter R₀ N idx) z
      rw [dist_comm (gridCenter R₀ N idx) z] at htri
      linarith
    -- Cardinality bound: `(Near.card : ℝ) ≤ 64`.
    have hNear_card : (Near.card : ℝ) ≤ 64 := by
      let box : Set ℂ :=
        { ζ : ℂ | ζ.re ∈ Set.Icc (z.re - 4 * h) (z.re + 4 * h) ∧
                  ζ.im ∈ Set.Icc (z.im - 4 * h) (z.im + 4 * h) }
      have hsub_box : (⋃ idx ∈ Near, gridSquare R₀ N idx) ⊆ box := by
        intro ζ hζ
        rw [Set.mem_iUnion₂] at hζ
        obtain ⟨idx, hidx, hζQ⟩ := hζ
        have hball : ‖ζ - z‖ ≤ 4 * h := by
          simpa [mem_closedBall, dist_eq_norm] using hNear_ball idx hidx hζQ
        have hre : |ζ.re - z.re| ≤ 4 * h := by
          simpa [Complex.sub_re] using (Complex.abs_re_le_norm (ζ - z)).trans hball
        have him : |ζ.im - z.im| ≤ 4 * h := by
          simpa [Complex.sub_im] using (Complex.abs_im_le_norm (ζ - z)).trans hball
        exact ⟨⟨by linarith [(abs_le.mp hre).1], by linarith [(abs_le.mp hre).2]⟩,
               ⟨by linarith [(abs_le.mp him).1], by linarith [(abs_le.mp him).2]⟩⟩
      have hNear_disj : Set.PairwiseDisjoint (Near : Set (Fin N × Fin N)) (gridSquare R₀ N) :=
        fun idx₁ _ idx₂ _ hne => disjoint_gridSquare hR₀ hN hne
      have hvol_lhs : volume (⋃ idx ∈ Near, gridSquare R₀ N idx) =
          ENNReal.ofReal ((Near.card : ℝ) * h ^ 2) := by
        rw [MeasureTheory.measure_biUnion_finset hNear_disj
              (fun idx _ => measurableSet_gridSquare R₀ N idx)]
        have hterm : ∀ idx ∈ Near, volume (gridSquare R₀ N idx) = ENNReal.ofReal (h ^ 2) :=
          fun idx _ => volume_gridSquare hR₀ hN idx
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      have hvol_box : volume box = ENNReal.ofReal (64 * h ^ 2) := by
        rw [volume_re_im_rect measurableSet_Icc measurableSet_Icc,
            Real.volume_Icc, Real.volume_Icc]
        have h1 : z.re + 4 * h - (z.re - 4 * h) = 8 * h := by ring
        have h2 : z.im + 4 * h - (z.im - 4 * h) = 8 * h := by ring
        rw [h1, h2, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      have hle_vol : ENNReal.ofReal ((Near.card : ℝ) * h ^ 2) ≤ ENNReal.ofReal (64 * h ^ 2) := by
        rw [← hvol_lhs, ← hvol_box]
        exact measure_mono hsub_box
      have hle_real : (Near.card : ℝ) * h ^ 2 ≤ 64 * h ^ 2 :=
        (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hle_vol
      have hh2 : 0 < h ^ 2 := by positivity
      exact le_of_mul_le_mul_right hle_real hh2
    -- Bound on `Near₁`.
    have hNear1_le :
        ‖∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)‖ ≤
          256 * M * h := by
      have hterm : ∀ idx ∈ Near,
          ‖∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)‖ ≤ 4 * M * h := by
        intro idx hidx
        have hidxS : idx ∈ S := (Finset.mem_filter.mp hidx).1
        have hdist_gt : h / 4 < ‖z - gridCenter R₀ N idx‖ := by
          have hnot : z ∉ closedBall (gridCenter R₀ N idx) (h / 4) := fun hmem =>
            hz (Set.mem_iUnion₂.mpr ⟨idx, hidxS, hmem⟩)
          simpa [mem_closedBall, dist_eq_norm, not_le] using hnot
        have hbd : ∀ ζ ∈ gridSquare R₀ N idx,
            ‖dbar g ζ / (z - gridCenter R₀ N idx)‖ ≤ 4 * M / h := by
          intro ζ _
          rw [norm_div]
          calc ‖dbar g ζ‖ / ‖z - gridCenter R₀ N idx‖
              ≤ M / (h / 4) := div_le_div₀ hM_nonneg (hM ζ) (by positivity) hdist_gt.le
            _ = 4 * M / h := by rw [div_div_eq_mul_div]; ring
        have hmeas : volume (gridSquare R₀ N idx) < ⊤ := by
          rw [volume_gridSquare hR₀ hN idx]; exact ENNReal.ofReal_lt_top
        have hle := norm_setIntegral_le_of_norm_le_const hmeas hbd
        rw [Measure.real, volume_gridSquare hR₀ hN idx, ENNReal.toReal_ofReal (by positivity)] at hle
        calc ‖∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)‖
            ≤ (4 * M / h) * h ^ 2 := hle
          _ = 4 * M * h := by field_simp [hh.ne']
      calc ‖∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)‖
          ≤ ∑ idx ∈ Near, ‖∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _ ∈ Near, (4 * M * h) := Finset.sum_le_sum hterm
        _ = (Near.card : ℝ) * (4 * M * h) := by simp
        _ ≤ 64 * (4 * M * h) := mul_le_mul_of_nonneg_right hNear_card (by positivity)
        _ = 256 * M * h := by ring
    -- Bound on `Near₂`.
    have hNear2_le :
        ‖∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ)‖ ≤
          8 * Real.pi * M * h := by
      have hNear_disj : Set.PairwiseDisjoint (Near : Set (Fin N × Fin N)) (gridSquare R₀ N) :=
        fun idx₁ _ idx₂ _ hne => disjoint_gridSquare hR₀ hN hne
      rw [← integral_biUnion_finset Near (fun idx _ => measurableSet_gridSquare R₀ N idx)
            hNear_disj (fun idx _ => hint_sub.integrableOn)]
      have hsub_ball : (⋃ idx ∈ Near, gridSquare R₀ N idx) ⊆ closedBall z (4 * h) :=
        Set.iUnion₂_subset hNear_ball
      have hint_dom : IntegrableOn (fun ζ : ℂ => M * ‖z - ζ‖⁻¹) (closedBall z (4 * h)) volume :=
        (integrableOn_inv_norm_sub_closedBall z (by positivity)).const_mul M
      calc ‖∫ ζ in ⋃ idx ∈ Near, gridSquare R₀ N idx, dbar g ζ / (z - ζ)‖
          ≤ ∫ ζ in ⋃ idx ∈ Near, gridSquare R₀ N idx, ‖dbar g ζ / (z - ζ)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ ζ in ⋃ idx ∈ Near, gridSquare R₀ N idx, M * ‖z - ζ‖⁻¹ := by
            refine setIntegral_mono_on (hint_sub.norm.integrableOn) (hint_dom.mono_set hsub_ball)
              (Near.measurableSet_biUnion fun idx _ => measurableSet_gridSquare R₀ N idx)
              fun ζ _ => ?_
            rw [norm_div, div_eq_mul_inv]
            exact mul_le_mul_of_nonneg_right (hM ζ) (inv_nonneg.mpr (norm_nonneg _))
        _ ≤ ∫ ζ in closedBall z (4 * h), M * ‖z - ζ‖⁻¹ := by
            refine setIntegral_mono_set hint_dom ?_ hsub_ball.eventuallyLE
            exact Filter.Eventually.of_forall fun ζ => mul_nonneg hM_nonneg (inv_nonneg.mpr (norm_nonneg _))
        _ = M * ∫ ζ in closedBall z (4 * h), ‖z - ζ‖⁻¹ := integral_const_mul _ _
        _ = M * (2 * Real.pi * (4 * h)) := by
            rw [setIntegral_inv_norm_sub_closedBall z (by positivity)]
        _ = 8 * Real.pi * M * h := by ring
    -- Bound on `Far`.
    have hFar_le :
        ‖∑ idx ∈ Far, ((∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
          (∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ)))‖ ≤
          2 * M * h * (4 + 2 * Real.pi * Real.log (5 * (N : ℝ) / 4)) := by
      have hFar_disj : Set.PairwiseDisjoint (Far : Set (Fin N × Fin N)) (gridSquare R₀ N) :=
        fun idx₁ _ idx₂ _ hne => disjoint_gridSquare hR₀ hN hne
      have hFar_geom : ∀ idx ∈ Far, ∀ ζ ∈ gridSquare R₀ N idx,
          2 * h < ‖z - ζ‖ ∧ (1 / 2 : ℝ) * ‖z - ζ‖ ≤ ‖z - gridCenter R₀ N idx‖ := by
        intro idx hidx ζ hζ
        have hgt : 3 * h < dist z (gridCenter R₀ N idx) := lt_of_not_ge (Finset.mem_filter.mp hidx).2
        have hζ_le : dist ζ (gridCenter R₀ N idx) ≤ (3 / 4 : ℝ) * h :=
          dist_le_of_mem_gridSquare hR₀ hN hζ
        have h1 : 2 * h < dist z ζ := by
          have htri := dist_triangle z ζ (gridCenter R₀ N idx)
          linarith
        have h2 : (1 / 2 : ℝ) * dist z ζ ≤ dist z (gridCenter R₀ N idx) := by
          have htri := dist_triangle z (gridCenter R₀ N idx) ζ
          rw [dist_comm (gridCenter R₀ N idx) ζ] at htri
          linarith
        simpa only [dist_eq_norm] using And.intro h1 h2
      have hFar_int_inv_sq :
          IntegrableOn (fun ζ : ℂ => (‖z - ζ‖ ^ 2)⁻¹) (⋃ idx ∈ Far, gridSquare R₀ N idx) volume := by
        have hsub_far : (⋃ idx ∈ Far, gridSquare R₀ N idx) ⊆
            closedBall z (‖z‖ + 2 * R₀) \ ball z (2 * h) := by
          intro ζ hζ
          rw [Set.mem_iUnion₂] at hζ
          obtain ⟨idx, hidx, hζQ⟩ := hζ
          have hζ_big : ζ ∈ bigSquare R₀ := gridSquare_subset_bigSquare hR₀ hN idx hζQ
          have hζ_norm : ‖ζ‖ ≤ 2 * R₀ := norm_le_two_mul_of_mem_bigSquare hR₀ hζ_big
          have h2h : 2 * h < ‖z - ζ‖ := (hFar_geom idx hidx ζ hζQ).1
          refine ⟨?_, ?_⟩
          · rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
            calc ‖z - ζ‖ ≤ ‖z‖ + ‖ζ‖ := norm_sub_le z ζ
              _ ≤ ‖z‖ + 2 * R₀ := by linarith
          · rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
            exact h2h.le
        exact (integrableOn_inv_norm_sq_annulus z (by positivity)).mono_set hsub_far
      have hterm_far : ∀ idx ∈ Far,
          ‖(∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
            (∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ))‖ ≤
          ∫ ζ in gridSquare R₀ N idx, 2 * M * h * (‖z - ζ‖ ^ 2)⁻¹ := by
        intro idx hidx
        have hint1 : IntegrableOn (fun ζ : ℂ => dbar g ζ / (z - gridCenter R₀ N idx))
            (gridSquare R₀ N idx) volume := hdbar_int.integrableOn.div_const _
        rw [← integral_sub hint1 hint_sub.integrableOn]
        calc ‖∫ ζ in gridSquare R₀ N idx,
                (dbar g ζ / (z - gridCenter R₀ N idx) - dbar g ζ / (z - ζ))‖
            ≤ ∫ ζ in gridSquare R₀ N idx,
                ‖dbar g ζ / (z - gridCenter R₀ N idx) - dbar g ζ / (z - ζ)‖ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ ζ in gridSquare R₀ N idx, 2 * M * h * (‖z - ζ‖ ^ 2)⁻¹ := by
              have hsub_idx : gridSquare R₀ N idx ⊆ ⋃ idx' ∈ Far, gridSquare R₀ N idx' :=
                Set.subset_biUnion_of_mem hidx
              refine setIntegral_mono_on (hint1.sub hint_sub.integrableOn).norm
                ((hFar_int_inv_sq.mono_set hsub_idx).const_mul (2 * M * h))
                (measurableSet_gridSquare R₀ N idx) fun ζ hζ => ?_
              have hg := hFar_geom idx hidx ζ hζ
              have hzζ_pos : 0 < ‖z - ζ‖ := lt_trans (by positivity) hg.1
              have hzw_pos : 0 < ‖z - gridCenter R₀ N idx‖ :=
                lt_of_lt_of_le (by positivity) hg.2
              have hzζ_ne : z - ζ ≠ 0 := norm_pos_iff.mp hzζ_pos
              have hzw_ne : z - gridCenter R₀ N idx ≠ 0 := norm_pos_iff.mp hzw_pos
              have halg : dbar g ζ / (z - gridCenter R₀ N idx) - dbar g ζ / (z - ζ) =
                  dbar g ζ * (gridCenter R₀ N idx - ζ) /
                    ((z - gridCenter R₀ N idx) * (z - ζ)) := by
                rw [div_sub_div _ _ hzw_ne hzζ_ne]; ring
              rw [halg, norm_div, norm_mul, norm_mul]
              have hdist_ζw : ‖gridCenter R₀ N idx - ζ‖ ≤ h := by
                rw [norm_sub_rev, ← dist_eq_norm]
                linarith [dist_le_of_mem_gridSquare hR₀ hN hζ]
              have hdenom : (1 / 2 : ℝ) * ‖z - ζ‖ ^ 2 ≤
                  ‖z - gridCenter R₀ N idx‖ * ‖z - ζ‖ := by
                have := mul_le_mul_of_nonneg_right hg.2 hzζ_pos.le
                linarith [sq ‖z - ζ‖]
              calc ‖dbar g ζ‖ * ‖gridCenter R₀ N idx - ζ‖ /
                      (‖z - gridCenter R₀ N idx‖ * ‖z - ζ‖)
                  ≤ (M * h) / ((1 / 2 : ℝ) * ‖z - ζ‖ ^ 2) := by
                    refine div_le_div₀ (by positivity)
                      (mul_le_mul (hM ζ) hdist_ζw (norm_nonneg _) hM_nonneg)
                      (by positivity) hdenom
                _ = 2 * M * h * (‖z - ζ‖ ^ 2)⁻¹ := by ring
      have hFar_int_bound :
          (∫ ζ in ⋃ idx ∈ Far, gridSquare R₀ N idx, (‖z - ζ‖ ^ 2)⁻¹) ≤
            4 + 2 * Real.pi * Real.log (5 * (N : ℝ) / 4) := by
        have hlog_nonneg : 0 ≤ Real.log (5 * (N : ℝ) / 4) :=
          Real.log_nonneg (by linarith)
        by_cases hz_big : 3 * R₀ ≤ ‖z‖
        · have hsub_big : (⋃ idx ∈ Far, gridSquare R₀ N idx) ⊆ bigSquare R₀ :=
            Set.iUnion₂_subset fun idx _ => gridSquare_subset_bigSquare hR₀ hN idx
          have hbd : ∀ ζ ∈ ⋃ idx ∈ Far, gridSquare R₀ N idx,
              ‖(‖z - ζ‖ ^ 2)⁻¹‖ ≤ (R₀ ^ 2)⁻¹ := by
            intro ζ hζ
            have hζ_norm : ‖ζ‖ ≤ 2 * R₀ := norm_le_two_mul_of_mem_bigSquare hR₀ (hsub_big hζ)
            have hzζ_ge : R₀ ≤ ‖z - ζ‖ := by
              have htri := norm_sub_norm_le z ζ
              linarith
            rw [Real.norm_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
            exact inv_anti₀ (by positivity) (by nlinarith)
          have hvol_big : volume (bigSquare R₀) = ENNReal.ofReal (4 * R₀ ^ 2) := by
            rw [bigSquare, volume_re_im_rect measurableSet_Ico measurableSet_Ico,
                Real.volume_Ico]
            have h1 : R₀ - -R₀ = 2 * R₀ := by ring
            rw [h1, ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
          have hmeas_far : volume (⋃ idx ∈ Far, gridSquare R₀ N idx) < ⊤ :=
            lt_of_le_of_lt (measure_mono hsub_big) (by rw [hvol_big]; exact ENNReal.ofReal_lt_top)
          have hle1 := norm_setIntegral_le_of_norm_le_const hmeas_far hbd
          have hnonneg_int : 0 ≤ ∫ ζ in ⋃ idx ∈ Far, gridSquare R₀ N idx, (‖z - ζ‖ ^ 2)⁻¹ :=
            setIntegral_nonneg
              (Far.measurableSet_biUnion fun idx _ => measurableSet_gridSquare R₀ N idx)
              fun _ _ => inv_nonneg.mpr (sq_nonneg _)
          rw [Real.norm_of_nonneg hnonneg_int] at hle1
          have hreal_le : volume.real (⋃ idx ∈ Far, gridSquare R₀ N idx) ≤ 4 * R₀ ^ 2 := by
            rw [Measure.real]
            calc (volume (⋃ idx ∈ Far, gridSquare R₀ N idx)).toReal
                ≤ (volume (bigSquare R₀)).toReal :=
                  ENNReal.toReal_mono (by rw [hvol_big]; exact ENNReal.ofReal_ne_top)
                    (measure_mono hsub_big)
              _ = 4 * R₀ ^ 2 := by rw [hvol_big, ENNReal.toReal_ofReal (by positivity)]
          calc (∫ ζ in ⋃ idx ∈ Far, gridSquare R₀ N idx, (‖z - ζ‖ ^ 2)⁻¹)
              ≤ (R₀ ^ 2)⁻¹ * volume.real (⋃ idx ∈ Far, gridSquare R₀ N idx) := hle1
            _ ≤ (R₀ ^ 2)⁻¹ * (4 * R₀ ^ 2) := mul_le_mul_of_nonneg_left hreal_le (by positivity)
            _ = 4 := by field_simp [hR₀.ne']
            _ ≤ 4 + 2 * Real.pi * Real.log (5 * (N : ℝ) / 4) := by
                linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.pi) hlog_nonneg]
        · have hz_lt : ‖z‖ < 3 * R₀ := lt_of_not_ge hz_big
          have h2h_le : 2 * h ≤ 5 * R₀ := by
            dsimp [h]
            have h1 : 2 * (2 * R₀ / (N : ℝ)) = 4 * R₀ / (N : ℝ) := by ring
            rw [h1]
            have h2 : 4 * R₀ / (N : ℝ) ≤ 4 * R₀ := div_le_self (by positivity) hN1
            linarith
          have hsub_ann : (⋃ idx ∈ Far, gridSquare R₀ N idx) ⊆
              closedBall z (5 * R₀) \ ball z (2 * h) := by
            intro ζ hζ
            rw [Set.mem_iUnion₂] at hζ
            obtain ⟨idx, hidx, hζQ⟩ := hζ
            have hζ_norm : ‖ζ‖ ≤ 2 * R₀ :=
              norm_le_two_mul_of_mem_bigSquare hR₀ (gridSquare_subset_bigSquare hR₀ hN idx hζQ)
            have h2h : 2 * h < ‖z - ζ‖ := (hFar_geom idx hidx ζ hζQ).1
            refine ⟨?_, ?_⟩
            · rw [mem_closedBall, dist_eq_norm, norm_sub_rev]
              calc ‖z - ζ‖ ≤ ‖z‖ + ‖ζ‖ := norm_sub_le z ζ
                _ ≤ 5 * R₀ := by linarith
            · rw [mem_ball, dist_eq_norm, norm_sub_rev, not_lt]
              exact h2h.le
          have hratio : 5 * R₀ / (2 * h) = 5 * (N : ℝ) / 4 := by
            dsimp [h]
            rw [div_eq_div_iff (by positivity) (by norm_num : (4 : ℝ) ≠ 0)]
            have h1 : 5 * (N : ℝ) * (2 * (2 * R₀ / (N : ℝ))) =
                5 * 4 * R₀ * ((N : ℝ) / (N : ℝ)) := by ring
            rw [h1, div_self hNpos.ne']
            ring
          calc (∫ ζ in ⋃ idx ∈ Far, gridSquare R₀ N idx, (‖z - ζ‖ ^ 2)⁻¹)
              ≤ ∫ ζ in closedBall z (5 * R₀) \ ball z (2 * h), (‖z - ζ‖ ^ 2)⁻¹ :=
                setIntegral_mono_set (integrableOn_inv_norm_sq_annulus z (by positivity))
                  (Filter.Eventually.of_forall fun _ => inv_nonneg.mpr (sq_nonneg _))
                  hsub_ann.eventuallyLE
            _ = 2 * Real.pi * Real.log (5 * R₀ / (2 * h)) :=
                setIntegral_inv_norm_sq_annulus z (by positivity) h2h_le
            _ = 2 * Real.pi * Real.log (5 * (N : ℝ) / 4) := by rw [hratio]
            _ ≤ 4 + 2 * Real.pi * Real.log (5 * (N : ℝ) / 4) := by linarith
      calc ‖∑ idx ∈ Far, ((∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
              (∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ)))‖
          ≤ ∑ idx ∈ Far,
              ‖(∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
                (∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ))‖ := norm_sum_le _ _
        _ ≤ ∑ idx ∈ Far, ∫ ζ in gridSquare R₀ N idx, 2 * M * h * (‖z - ζ‖ ^ 2)⁻¹ :=
            Finset.sum_le_sum hterm_far
        _ = ∫ ζ in ⋃ idx ∈ Far, gridSquare R₀ N idx, 2 * M * h * (‖z - ζ‖ ^ 2)⁻¹ := by
            symm
            refine integral_biUnion_finset Far (fun idx _ => measurableSet_gridSquare R₀ N idx)
              hFar_disj fun idx hidx =>
                (hFar_int_inv_sq.mono_set (Set.subset_biUnion_of_mem hidx)).const_mul _
        _ = 2 * M * h * ∫ ζ in ⋃ idx ∈ Far, gridSquare R₀ N idx, (‖z - ζ‖ ^ 2)⁻¹ :=
            integral_const_mul _ _
        _ ≤ 2 * M * h * (4 + 2 * Real.pi * Real.log (5 * (N : ℝ) / 4)) :=
            mul_le_mul_of_nonneg_left hFar_int_bound (by positivity)
    -- Combine `Near₁`, `Near₂`, and `Far` into `C / √N ≤ ε`.
    have hsqrt_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
    have hsqrt_ge1 : 1 ≤ Real.sqrt (N : ℝ) := by
      simpa using Real.sqrt_le_sqrt hN1
    have hsqrt_le_N : Real.sqrt (N : ℝ) ≤ (N : ℝ) := by
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      nlinarith
    have hh_le_sqrt : h ≤ 2 * R₀ / Real.sqrt (N : ℝ) := by
      dsimp [h]
      exact div_le_div_of_nonneg_left (by positivity) hsqrt_pos hsqrt_le_N
    have hh_log_le : h * Real.log (5 * (N : ℝ) / 4) ≤ 8 * R₀ / Real.sqrt (N : ℝ) := by
      have hlog := log_five_fourths_mul_le N hN
      have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
      calc h * Real.log (5 * (N : ℝ) / 4)
          ≤ h * (4 * Real.sqrt (N : ℝ)) := mul_le_mul_of_nonneg_left hlog hh.le
        _ = 8 * R₀ / Real.sqrt (N : ℝ) := by
            dsimp [h]
            rw [div_mul_eq_mul_div, div_eq_div_iff hNpos.ne' hsqrt_pos.ne']
            nlinarith [hsq]
    have hsum_norm :
        ‖∑ idx ∈ S, ((∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
          (∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ)))‖ ≤
        M * (2 * R₀ / Real.sqrt (N : ℝ)) * (256 + 8 * Real.pi + 8) +
          2 * M * (2 * Real.pi) * (8 * R₀ / Real.sqrt (N : ℝ)) := by
      rw [hsplit_sum]
      calc ‖(∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
              (∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ)) +
              (∑ idx ∈ Far, ((∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
                (∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ))))‖
          ≤ ‖(∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
              (∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ))‖ +
            ‖∑ idx ∈ Far, ((∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
              (∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ)))‖ := norm_add_le _ _
        _ ≤ ‖∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)‖ +
            ‖∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ)‖ +
            ‖∑ idx ∈ Far, ((∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
              (∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ)))‖ := by
            linarith [norm_sub_le
              (∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx))
              (∑ idx ∈ Near, ∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ))]
        _ ≤ 256 * M * h + 8 * Real.pi * M * h +
            2 * M * h * (4 + 2 * Real.pi * Real.log (5 * (N : ℝ) / 4)) := by
            linarith [hNear1_le, hNear2_le, hFar_le]
        _ = M * h * (256 + 8 * Real.pi + 8) +
            2 * M * (2 * Real.pi) * (h * Real.log (5 * (N : ℝ) / 4)) := by ring
        _ ≤ M * (2 * R₀ / Real.sqrt (N : ℝ)) * (256 + 8 * Real.pi + 8) +
            2 * M * (2 * Real.pi) * (8 * R₀ / Real.sqrt (N : ℝ)) := by
            have h1 : M * h * (256 + 8 * Real.pi + 8) ≤
                M * (2 * R₀ / Real.sqrt (N : ℝ)) * (256 + 8 * Real.pi + 8) := by
              have hpos : 0 ≤ 256 + 8 * Real.pi + 8 := by positivity
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hh_le_sqrt hM_nonneg) hpos
            have h2 : 2 * M * (2 * Real.pi) * (h * Real.log (5 * (N : ℝ) / 4)) ≤
                2 * M * (2 * Real.pi) * (8 * R₀ / Real.sqrt (N : ℝ)) :=
              mul_le_mul_of_nonneg_left hh_log_le (by positivity)
            linarith
    calc (Real.pi)⁻¹ *
            ‖∑ idx ∈ S, ((∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - gridCenter R₀ N idx)) -
              (∫ ζ in gridSquare R₀ N idx, dbar g ζ / (z - ζ)))‖
        ≤ (Real.pi)⁻¹ *
            (M * (2 * R₀ / Real.sqrt (N : ℝ)) * (256 + 8 * Real.pi + 8) +
              2 * M * (2 * Real.pi) * (8 * R₀ / Real.sqrt (N : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_norm (by positivity)
      _ = C / Real.sqrt (N : ℝ) := by dsimp [C]; ring
      _ ≤ ε := hC_sqrt_le

/-! ### Section 6: Unconditional Proof of Younsi–Ransford Theorem 7.1 -/

private lemma tendsto_mul_div_sub_cocompact (a w : ℂ) :
    Tendsto (fun z : ℂ => z * (a / (z - w))) (cocompact ℂ) (𝓝 a) := by
  have h1 : Tendsto (fun z : ℂ => a * (1 - w * z⁻¹)⁻¹) (cocompact ℂ)
      (𝓝 (a * (1 - w * 0)⁻¹)) := by
    refine tendsto_const_nhds.mul ?_
    refine Tendsto.inv₀ ?_ (by simp)
    exact tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_cocompact)
  simp only [mul_zero, sub_zero, inv_one, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_norm_ge_cocompact (‖w‖ + 1)] with z hzn
  have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; linarith [norm_nonneg w]
  have hsub0 : z - w ≠ 0 := by
    intro h
    have : ‖z‖ = ‖w‖ := by rw [sub_eq_zero.mp h]
    linarith
  field_simp [hz0, hsub0]

private lemma tendsto_mul_sum_rational_cocompact {ι : Type*} (S : Finset ι)
    (a w : ι → ℂ) :
    Tendsto (fun z : ℂ => z * ∑ idx ∈ S, a idx / (z - w idx)) (cocompact ℂ)
      (𝓝 (∑ idx ∈ S, a idx)) := by
  have hsum : Tendsto (fun z : ℂ => ∑ idx ∈ S, z * (a idx / (z - w idx))) (cocompact ℂ)
      (𝓝 (∑ idx ∈ S, a idx)) :=
    tendsto_finsetSum S fun idx _ => tendsto_mul_div_sub_cocompact (a idx) (w idx)
  refine hsum.congr fun z => ?_
  rw [Finset.mul_sum]

/-- **Unconditional Proof of Theorem 7.1 of Younsi and Ransford**
(*Comput. Methods Funct. Theory* **13** (2013), 337–382):
constant-one subadditivity `γ(E ∪ F) ≤ γ(E) + γ(F)` for all compact sets `E, F ⊆ ℂ`
reduces unconditionally to disjoint finite unions of pairwise disjoint closed disks of equal
radius. Proved completely from first principles (zero `sorry`, zero axioms). -/
theorem younsiRansfordTheorem71_unconditional : YounsiRansfordTheorem71 := by
  classical
  refine ⟨fun h_eq_disks E F hE hF => ?_⟩
  by_cases hE_empty : E = ∅
  · subst hE_empty
    simp [analyticCapacity_empty]
  by_cases hF_empty : F = ∅
  · subst hF_empty
    simp [analyticCapacity_empty]
  -- It suffices to prove `γ(E ∪ F) ≤ (1 + ε) * (γ(E) + γ(F) + 2 * ε)` for every `ε > 0`.
  suffices hε_bound : ∀ ε : ℝ, 0 < ε →
      analyticCapacity (E ∪ F) ≤ (1 + ε) * (analyticCapacity E + analyticCapacity F + 2 * ε) by
    refine le_of_forall_pos_le_add fun η hη => ?_
    let b : ℝ := analyticCapacity E + analyticCapacity F
    have hb : 0 ≤ b := add_nonneg (analyticCapacity_nonneg hE.isBounded)
      (analyticCapacity_nonneg hF.isBounded)
    let ε : ℝ := min 1 (η / (b + 5))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hη (by linarith))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hε_eta : ε * (b + 5) ≤ η := by
      have h1 : ε ≤ η / (b + 5) := min_le_right _ _
      exact (le_div_iff₀ (by linarith)).mp h1
    have hstep := hε_bound ε hε_pos
    have hε2 : ε * ε ≤ ε := by nlinarith
    have hmul : (1 + ε) * (b + 2 * ε) ≤ b + η := by
      have hdiff : (1 + ε) * (b + 2 * ε) - b = ε * b + 2 * ε + 2 * (ε * ε) := by ring
      nlinarith
    exact hstep.trans hmul
  intro ε hε
  -- Step 1: Outer continuity gives `δ > 0` with `γ(cthickening δ E) ≤ γ(E) + ε` and similarly for `F`.
  obtain ⟨δ, hδ, hE_cap, hF_cap⟩ := exists_cthickening_cap_close hE hF hε
  -- Step 2: Smooth cutoff `g` of the Ahlfors function for `E ∪ F`.
  obtain ⟨g, hg_cd, hg_norm, hg_tend, hg_dbar⟩ := exists_smooth_cutoff_ahlfors (hE.union hF) hδ
  -- Step 3: Square-grid discretization with equal-radius disjoint disks.
  let K_supp : Set ℂ := Metric.cthickening (2 * δ / 3) (E ∪ F)
  have hK_supp_comp : IsCompact K_supp := isCompact_cthickening_of_isCompact (hE.union hF) (2 * δ / 3)
  obtain ⟨R₀, N, S, a, hR₀, hN, hh_lt, hS_inter, hsum_a, happrox⟩ :=
    exists_equal_radius_disks_approx hg_cd hg_tend hK_supp_comp hg_dbar hδ hε
  let h : ℝ := 2 * R₀ / (N : ℝ)
  have hh : 0 < h := by dsimp [h]; positivity
  -- Step 4: Assemble the equal-radius `DiskFamily` indexed by `Fin S.card`.
  let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let D : DiskFamily S.card :=
    { center := fun j => gridCenter R₀ N (e j).1
      radius := fun _ => h / 4
      radius_pos := fun _ => by positivity
      disjoint := fun i j hij => by
        have hne : (e i).1 ≠ (e j).1 := fun heq => hij (e.injective (Subtype.ext heq))
        have hge : h ≤ dist (gridCenter R₀ N (e i).1) (gridCenter R₀ N (e j).1) :=
          dist_gridCenter_ge hR₀ hN hne
        linarith }
  -- Step 5: Partition the disks into disjoint `I` (inside `cthickening δ E`) and `J` (inside `cthickening δ F`).
  let I : Finset (Fin S.card) :=
    Finset.univ.filter (fun j => D.disk j ⊆ Metric.cthickening δ E)
  let J : Finset (Fin S.card) := Finset.univ \ I
  have hdisj : Disjoint I J := disjoint_sdiff_self_right
  have hI_sub : D.unionSet I ⊆ Metric.cthickening δ E := by
    intro z hz
    simp only [DiskFamily.unionSet, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨j, hj, hzj⟩ := hz
    exact (Finset.mem_filter.mp hj).2 hzj
  have hJ_sub : D.unionSet J ⊆ Metric.cthickening δ F := by
    intro z hz
    simp only [DiskFamily.unionSet, Set.mem_iUnion, exists_prop] at hz
    obtain ⟨j, hj, hzj⟩ := hz
    have hj_notI : ¬ (D.disk j ⊆ Metric.cthickening δ E) := by
      have hnot : j ∉ I := (Finset.mem_sdiff.mp hj).2
      simpa only [I, Finset.mem_filter, Finset.mem_univ, true_and] using hnot
    obtain ⟨ζ₀, hζ₀_Q, hζ₀_K⟩ := hS_inter (e j).1 (e j).2
    have hζ₀_union : ζ₀ ∈ Metric.cthickening (2 * δ / 3) E ∪ Metric.cthickening (2 * δ / 3) F := by
      simpa [K_supp, Metric.cthickening_union] using hζ₀_K
    have hdist_disk : ∀ w ∈ D.disk j, dist w ζ₀ ≤ δ / 3 := by
      intro w hw
      have hw1 : dist w (gridCenter R₀ N (e j).1) ≤ h / 4 := hw
      have hw2 : dist ζ₀ (gridCenter R₀ N (e j).1) ≤ (3 / 4 : ℝ) * h :=
        dist_le_of_mem_gridSquare hR₀ hN hζ₀_Q
      have htri := dist_triangle w (gridCenter R₀ N (e j).1) ζ₀
      rw [dist_comm (gridCenter R₀ N (e j).1) ζ₀] at htri
      linarith
    rcases hζ₀_union with hζ₀_E | hζ₀_F
    · exfalso
      apply hj_notI
      intro w hw
      have hmem := mem_cthickening_add (by positivity) (by positivity) hζ₀_E (hdist_disk w hw)
      have hring : 2 * δ / 3 + δ / 3 = δ := by ring
      rwa [hring] at hmem
    · have hmem := mem_cthickening_add (by positivity) (by positivity) hζ₀_F (hdist_disk z hzj)
      have hring : 2 * δ / 3 + δ / 3 = δ := by ring
      rwa [hring] at hmem
  have hunion_eq :
      D.unionSet I ∪ D.unionSet J =
      ⋃ idx ∈ S, closedBall (gridCenter R₀ N idx) (h / 4) := by
    rw [← DiskFamily.unionSet_union, Finset.union_sdiff_of_subset (Finset.subset_univ I)]
    ext z
    simp only [DiskFamily.unionSet, DiskFamily.disk, D, Finset.mem_univ, Set.mem_iUnion,
      exists_prop, true_and]
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨(e j).1, (e j).2, hj⟩
    · rintro ⟨idx, hidx, hz⟩
      exact ⟨e.symm ⟨idx, hidx⟩, by simpa using hz⟩
  -- Step 6: Build the rescaled admissible rational function for `D.unionSet I ∪ D.unionSet J`.
  let R_rat : ℂ → ℂ := fun z => ∑ idx ∈ S, a idx / (z - gridCenter R₀ N idx)
  let F_adm : ℂ → ℂ := fun z => ((1 + ε : ℝ) : ℂ)⁻¹ * R_rat z
  let c_adm : ℂ := ((1 + ε : ℝ) : ℂ)⁻¹ * (analyticCapacity (E ∪ F) : ℂ)
  have hF_adm : IsAdmissible (D.unionSet I ∪ D.unionSet J) F_adm c_adm := by
    refine ⟨?_, ?_, ?_⟩
    · refine DifferentiableOn.const_mul ?_ _
      refine DifferentiableOn.fun_sum fun idx hidx => ?_
      refine (differentiableOn_const (a idx)).div
        (differentiableOn_id.sub (differentiableOn_const (gridCenter R₀ N idx))) ?_
      intro z hz
      rw [hunion_eq] at hz
      rw [sub_ne_zero]
      intro heq
      apply hz
      refine Set.mem_iUnion₂.mpr ⟨idx, hidx, ?_⟩
      rw [heq]
      exact mem_closedBall_self (by positivity)
    · intro z hz
      have hz' : z ∉ ⋃ idx ∈ S, closedBall (gridCenter R₀ N idx) (h / 4) := by
        rwa [← hunion_eq]
      have hdiff_le : ‖R_rat z - g z‖ ≤ ε := happrox z hz'
      have hR_le : ‖R_rat z‖ ≤ 1 + ε := by
        calc ‖R_rat z‖ = ‖(R_rat z - g z) + g z‖ := by ring_nf
          _ ≤ ‖R_rat z - g z‖ + ‖g z‖ := norm_add_le _ _
          _ ≤ ε + 1 := add_le_add hdiff_le (hg_norm z)
          _ = 1 + ε := add_comm _ _
      dsimp only [F_adm]
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      calc (1 + ε)⁻¹ * ‖R_rat z‖ ≤ (1 + ε)⁻¹ * (1 + ε) :=
            mul_le_mul_of_nonneg_left hR_le (by positivity)
        _ = 1 := inv_mul_cancel₀ (by linarith)
    · have hbase : Tendsto (fun z : ℂ => z * R_rat z) (cocompact ℂ)
          (𝓝 (analyticCapacity (E ∪ F) : ℂ)) := by
        rw [← hsum_a]
        exact tendsto_mul_sum_rational_cocompact S a (gridCenter R₀ N)
      have hmul := hbase.const_mul (((1 + ε : ℝ) : ℂ)⁻¹)
      refine hmul.congr fun z => ?_
      dsimp only [F_adm]
      ring
  -- Step 7: Apply `h_eq_disks`, monotonicity, and outer-continuity bounds.
  have hcap_EF_nonneg : 0 ≤ analyticCapacity (E ∪ F) :=
    analyticCapacity_nonneg (hE.union hF).isBounded
  have hnorm_c : ‖c_adm‖ = analyticCapacity (E ∪ F) / (1 + ε) := by
    dsimp only [c_adm]
    rw [norm_mul, norm_inv, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg hcap_EF_nonneg]
    ring
  have hbdd_IJ : Bornology.IsBounded (D.unionSet I ∪ D.unionSet J) :=
    (D.isBounded_unionSet I).union (D.isBounded_unionSet J)
  have h1 : analyticCapacity (E ∪ F) / (1 + ε) ≤
      analyticCapacity (D.unionSet I ∪ D.unionSet J) := by
    rw [← hnorm_c]
    exact norm_le_analyticCapacity hbdd_IJ hF_adm
  have h2 : analyticCapacity (D.unionSet I ∪ D.unionSet J) ≤
      analyticCapacity (D.unionSet I) + analyticCapacity (D.unionSet J) :=
    h_eq_disks S.card D (h / 4) (fun _ => rfl) I J hdisj
  have h3 : analyticCapacity (D.unionSet I) ≤ analyticCapacity E + ε :=
    (analyticCapacity_mono hI_sub (isCompact_cthickening_of_isCompact hE δ).isBounded).trans hE_cap
  have h4 : analyticCapacity (D.unionSet J) ≤ analyticCapacity F + ε :=
    (analyticCapacity_mono hJ_sub (isCompact_cthickening_of_isCompact hF δ).isBounded).trans hF_cap
  have hcomb : analyticCapacity (E ∪ F) / (1 + ε) ≤
      analyticCapacity E + analyticCapacity F + 2 * ε := by linarith
  have h1ε : 0 < 1 + ε := by linarith
  have hfinal := (div_le_iff₀ h1ε).mp hcomb
  linarith

end AnalyticCapacitySubadditivity
