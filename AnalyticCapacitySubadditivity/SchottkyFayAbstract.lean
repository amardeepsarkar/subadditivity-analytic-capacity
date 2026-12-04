import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RemovableSingularity
import AnalyticCapacitySubadditivity.TwoDiskUnconditional
import AnalyticCapacitySubadditivity.BoundaryHopfWinding
import AnalyticCapacitySubadditivity.HilbertHardyLaurent
import AnalyticCapacitySubadditivity.SchifferHadamardCircle
import AnalyticCapacitySubadditivity.GarabedianNonvanishing
import AnalyticCapacitySubadditivity.SchurAndWronskian
import AnalyticCapacitySubadditivity.ThetaCharacteristics
import AnalyticCapacitySubadditivity.PoissonSummationMultiDim
import AnalyticCapacitySubadditivity.SchottkyHarmonicAndFay

/-!
# Abstract Schottky-Double Vanishing, Kernel Identification, and Fay Determinant Identities

This module establishes the self-contained complex-analytic and algebraic backbone connecting
the concrete circle-domain Hilbert–Hardy–Laurent kernels (`q_hl`, `H_hl`, `S_hl`, `L_hl`,
`Fw_hl`, `Gw_hl`, `Psi_hl`) to the Schottky-double Riemann theta / Klein prime-form calculus:

1. **Disk-Double `h⁰(Ω̂, L₀) = 0` Vanishing (`h0_vanishing_disk_double`, `h0_vanishing_disk_double_neg`)**.
2. **Concrete Kernel Uniqueness (`L_S_hl_unique`, `q_H_hl_unique`)**.
3. **Riemann Theta Helpers**: evenness, integer `a`-period invariance, general `b`-period shift,
   holomorphicity of `z ↦ Θ(F z)`, and local Lipschitz bound at `0`.
4. **Double Scaled Domain `doubleScaledDomain` & `SchottkyFayData`**: openness, connectedness,
   `h0_vanishing_automorphic`, and all six concrete kernel identifications
   `S_Sch_identifies_all_hl_kernels`.
5. **Fay Determinant Identities (`fay_det_m2`, `fay_det_m3`, `fay_det_m2_inf`, `fay_det_m3_inf`)**
   and the exact boundary `m = 3 / m = 2` Schur-complement ratio `fay_m3_m2_ratio_at_boundary`.
-/

open Complex Metric Set Filter Topology
open scoped Real InnerProductSpace

namespace AnalyticCapacitySubadditivity

/-!
## Section 1: `h⁰(Ω̂, L₀) = 0` Vanishing Theorem on Circle Domains
-/

/-- Helper: if `f₁` and `f₂` are both `O(1/‖z‖)` at `∞`, then `z * (f₁ z * f₂ z) → 0`
along `cocompact ℂ`. -/
lemma tendsto_mul_mul_cocompact_zero_of_isBigO_inv {f₁ f₂ : ℂ → ℂ}
    (hf₁ : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₁ z‖ ≤ C / ‖z‖)
    (hf₂ : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₂ z‖ ≤ C / ‖z‖) :
    Tendsto (fun z : ℂ => z * (f₁ z * f₂ z)) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨C₁, R₁, h₁⟩ := hf₁
  obtain ⟨C₂, R₂, h₂⟩ := hf₂
  let M : ℝ := max C₁ 0 * max C₂ 0
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom : Tendsto (fun z : ℂ => M * ‖z‖⁻¹) (cocompact ℂ) (𝓝 (M * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)
  rw [mul_zero] at hdom
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_norm_ge_cocompact (max (max R₁ R₂) 1)] with z hz
  have hzR₁ : R₁ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hzR₂ : R₂ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
  have hzpos : 0 < ‖z‖ := by linarith
  have h1z : ‖f₁ z‖ ≤ max C₁ 0 / ‖z‖ :=
    le_trans (h₁ z hzR₁) (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
  have h2z : ‖f₂ z‖ ≤ max C₂ 0 / ‖z‖ :=
    le_trans (h₂ z hzR₂) (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
  have hmul : ‖f₁ z‖ * ‖f₂ z‖ ≤ (max C₁ 0 / ‖z‖) * (max C₂ 0 / ‖z‖) :=
    mul_le_mul h1z h2z (norm_nonneg _) (div_nonneg (le_max_right _ _) hzpos.le)
  rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul, norm_mul]
  calc
    ‖z‖ * (‖f₁ z‖ * ‖f₂ z‖)
        ≤ ‖z‖ * ((max C₁ 0 / ‖z‖) * (max C₂ 0 / ‖z‖)) :=
          mul_le_mul_of_nonneg_left hmul hzpos.le
    _ = M * ‖z‖⁻¹ := by
          dsimp only [M]
          field_simp [hzpos.ne']

/-- Helper: if `f` is `O(1/‖z‖)` at `∞`, then `f z → 0` along `cocompact ℂ`. -/
lemma tendsto_zero_of_isBigO_inv {f : ℂ → ℂ}
    (hf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f z‖ ≤ C / ‖z‖) :
    Tendsto f (cocompact ℂ) (𝓝 0) := by
  obtain ⟨C, R, h⟩ := hf
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hdom : Tendsto (fun z : ℂ => max C 0 * ‖z‖⁻¹) (cocompact ℂ) (𝓝 (max C 0 * 0)) :=
    tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)
  rw [mul_zero] at hdom
  refine squeeze_zero_norm' ?_ hdom
  filter_upwards [eventually_norm_ge_cocompact (max R 1)] with z hz
  have hzR : R ≤ ‖z‖ := le_trans (le_max_left _ _) hz
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hz)
  rw [Real.norm_of_nonneg (norm_nonneg _), ← div_eq_mul_inv]
  exact le_trans (h z hzR) (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)

/-- Helper: if `f` is entire and `O(1/‖z‖)` at `∞`, then `f ≡ 0` by Liouville's theorem. -/
private lemma eq_zero_of_entire_isBigO_inv {f : ℂ → ℂ}
    (hf : Differentiable ℂ f)
    (hf_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f z‖ ≤ C / ‖z‖) :
    ∀ z : ℂ, f z = 0 := by
  have htend : Tendsto f (cocompact ℂ) (𝓝 0) := tendsto_zero_of_isBigO_inv hf_inf
  have hev : ∀ᶠ z : ℂ in cocompact ℂ, ‖f z‖ ≤ 1 := by
    have hball : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 (0 : ℂ) :=
      Metric.closedBall_mem_nhds 0 zero_lt_one
    filter_upwards [htend.eventually hball] with z hz
    simpa [Metric.mem_closedBall, dist_zero_right] using hz
  obtain ⟨R, hR⟩ := exists_norm_ge_of_eventually_cocompact hev
  let R₀ : ℝ := max R 0
  have hcomp : IsCompact (Metric.closedBall (0 : ℂ) R₀) := isCompact_closedBall 0 R₀
  have hbd_in : ∃ M : ℝ, ∀ z ∈ Metric.closedBall (0 : ℂ) R₀, ‖f z‖ ≤ M := by
    obtain ⟨z₀, _, hmax⟩ := hcomp.exists_isMaxOn (Metric.nonempty_closedBall.mpr (le_max_right R 0))
      hf.continuous.norm.continuousOn
    exact ⟨‖f z₀‖, fun z hz => hmax hz⟩
  obtain ⟨M, hM⟩ := hbd_in
  have hbdd : Bornology.IsBounded (Set.range f) := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨max M 1, ?_⟩
    rintro _ ⟨z, rfl⟩
    simp only [Metric.mem_closedBall, dist_zero_right]
    by_cases hz : ‖z‖ ≤ R₀
    · exact le_trans (hM z (by simpa [Metric.mem_closedBall, dist_zero_right] using hz))
        (le_max_left _ _)
    · push Not at hz
      have hzR : R ≤ ‖z‖ := le_trans (le_max_left R 0) hz.le
      exact le_trans (hR z hzR) (le_max_right _ _)
  have hconst : ∀ z w : ℂ, f z = f w := fun z w => hf.apply_eq_apply_of_bounded hbdd z w
  intro z
  have hconst_tend : Tendsto (fun _ : ℂ => f z) (cocompact ℂ) (𝓝 (f z)) := tendsto_const_nhds
  have heq : f = (fun _ : ℂ => f z) := funext fun w => hconst w z
  rw [heq] at htend
  exact tendsto_nhds_unique hconst_tend htend

/-- Helper: a continuous nonnegative function `g : ℝ → ℝ` with `∫ θ in 0..(2π), g θ = 0`
vanishes on the open interval `(0, 2π)`. -/
private lemma eq_zero_on_Ioo_of_integral_zero {g : ℝ → ℝ}
    (hg_cont : Continuous g) (hg_nn : ∀ θ : ℝ, 0 ≤ g θ)
    (hint : ∫ θ in (0 : ℝ)..(2 * Real.pi), g θ = 0) :
    ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), g θ = 0 := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  have hint_ae := (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae hpi
    (Filter.Eventually.of_forall hg_nn) (hg_cont.intervalIntegrable 0 (2 * Real.pi))).mp hint
  intro θ hθ
  by_contra hne
  have hpos : 0 < g θ := lt_of_le_of_ne (hg_nn θ) (Ne.symm hne)
  have hopen : IsOpen ({x : ℝ | 0 < g x} ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
    (isOpen_lt continuous_const hg_cont).inter isOpen_Ioo
  have hmem : θ ∈ {x : ℝ | 0 < g x} ∩ Set.Ioo (0 : ℝ) (2 * Real.pi) := ⟨hpos, hθ⟩
  have hmeas_pos : 0 < MeasureTheory.volume ({x : ℝ | 0 < g x} ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)) :=
    hopen.measure_pos MeasureTheory.volume ⟨θ, hmem⟩
  have hzero_ae : ∀ᵐ x ∂(MeasureTheory.volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))), g x = 0 :=
    hint_ae
  rw [MeasureTheory.ae_restrict_iff' measurableSet_Ioc] at hzero_ae
  have hsub : {x : ℝ | 0 < g x} ∩ Set.Ioo (0 : ℝ) (2 * Real.pi) ⊆
      {x : ℝ | ¬ (x ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) → g x = 0)} := by
    intro x hx h
    have hx_pos : 0 < g x := hx.1
    have hx_ioc : x ∈ Set.Ioc (0 : ℝ) (2 * Real.pi) := Set.Ioo_subset_Ioc_self hx.2
    linarith [hx_pos, h hx_ioc]
  have hmeas_zero : MeasureTheory.volume ({x : ℝ | 0 < g x} ∩ Set.Ioo (0 : ℝ) (2 * Real.pi)) = 0 :=
    MeasureTheory.measure_mono_null hsub (MeasureTheory.ae_iff.mp hzero_ae)
  exact hmeas_pos.ne' hmeas_zero

/-- Helper: if `f` is holomorphic on `scaledDomain D A lam` (`1 < lam`) and vanishes on the
arc `{ radialPoint D j θ 0 | θ ∈ (0, 2π) }` for some `j ∈ A`, then `f ≡ 0` on
`scaledDomain D A lam`. -/
private lemma eq_zero_on_scaledDomain_of_vanish_on_circle
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ} (hlam1 : 1 < lam)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (scaledDomain D A lam))
    {j : Fin n} (hj : j ∈ A)
    (hvan : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), f (radialPoint D j θ 0) = 0) :
    ∀ z ∈ scaledDomain D A lam, f z = 0 := by
  have hopen : IsOpen (scaledDomain D A lam) := isOpen_scaledDomain D A lam
  have hconn : IsPreconnected (scaledDomain D A lam) :=
    (isConnected_scaledDomain D A hlam1.le).isPreconnected
  have han : AnalyticOnNhd ℂ f (scaledDomain D A lam) :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).mpr hf
  let θ₀ : ℝ := Real.pi / 2
  let z₀ : ℂ := radialPoint D j θ₀ 0
  have hz₀_mem : z₀ ∈ scaledDomain D A lam := radialPoint_mem_scaledDomain D A hlam1 hj θ₀
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, f z = 0 := by
    rw [Filter.Frequently]
    intro hev
    rw [eventually_nhdsWithin_iff] at hev
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨ε, hε_pos, hε⟩ := hev
    have hcont : ContinuousAt (fun θ : ℝ => radialPoint D j θ 0) θ₀ := by
      unfold radialPoint
      fun_prop
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont ε hε_pos
    let δ' : ℝ := min (δ / 2) (Real.pi / 2)
    have hδ'_pos : 0 < δ' := lt_min (half_pos hδ_pos) (half_pos Real.pi_pos)
    have hδ'_lt_δ : δ' < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hδ'_le_half_pi : δ' ≤ Real.pi / 2 := min_le_right _ _
    let θ₁ : ℝ := θ₀ + δ'
    have hθ₁_mem : θ₁ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
      refine ⟨by dsimp [θ₁, θ₀]; linarith [Real.pi_pos], ?_⟩
      dsimp [θ₁, θ₀]
      linarith [Real.pi_pos]
    have hdist_θ : dist θ₁ θ₀ < δ := by
      rw [Real.dist_eq]
      have : θ₁ - θ₀ = δ' := by dsimp [θ₁]; ring
      rw [this, abs_of_pos hδ'_pos]
      exact hδ'_lt_δ
    have hdist_z : dist (radialPoint D j θ₁ 0) z₀ < ε := hδ hdist_θ
    have hne : radialPoint D j θ₁ 0 ≠ z₀ := by
      intro heq
      have hr_ne : (D.radius j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.radius_pos j).ne'
      have hexp_eq : Complex.exp ((θ₁ : ℂ) * I) = Complex.exp ((θ₀ : ℂ) * I) := by
        simp only [z₀, radialPoint, add_zero] at heq
        exact mul_left_cancel₀ hr_ne (add_left_cancel heq)
      have hexp_one : Complex.exp (((θ₁ - θ₀ : ℝ) : ℂ) * I) = 1 := by
        have harg : (((θ₁ - θ₀ : ℝ) : ℂ) * I) = (θ₁ : ℂ) * I - (θ₀ : ℂ) * I := by
          push_cast; ring
        rw [harg, Complex.exp_sub, hexp_eq, div_self (Complex.exp_ne_zero _)]
      rw [Complex.exp_eq_one_iff] at hexp_one
      obtain ⟨k, hk⟩ := hexp_one
      have him := congr_arg Complex.im hk
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_one, mul_zero, add_zero, zero_mul, sub_zero,
        Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
      have hk_real : δ' = (k : ℝ) * (2 * Real.pi) := by
        have hsub : θ₁ - θ₀ = δ' := by dsimp [θ₁]; ring
        rw [hsub] at him
        linarith
      have hk_pos : (0 : ℝ) < (k : ℝ) := by
        by_contra hle
        push Not at hle
        have : (k : ℝ) * (2 * Real.pi) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hle (by positivity)
        linarith
      have hk_ge_one : (1 : ℤ) ≤ k := by
        have : (0 : ℤ) < k := by exact_mod_cast hk_pos
        omega
      have hk_ge_one_R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge_one
      have : 2 * Real.pi ≤ δ' := by
        rw [hk_real]
        nlinarith [Real.pi_pos]
      linarith [Real.pi_pos]
    exact hε hdist_z hne (hvan θ₁ hθ₁_mem)
  intro z hz
  exact han.eqOn_zero_of_preconnected_of_frequently_eq_zero hconn hz₀_mem hfreq hz

/-- **`h⁰(Ω̂, L₀) = 0` Vanishing Theorem on Circle Domains**:
if `(f₁, f₂)` are holomorphic on `scaledDomain D A lam` (`1 < lam`), both `O(1/‖z‖)` at `∞`,
and satisfy the boundary adjoint relation `conj(f₂ ζ) = i * f₁ ζ * (i e^{iθ})` on every
boundary circle `∂D_j` (`j ∈ A`), then `f₁ ≡ 0` and `f₂ ≡ 0` on `scaledDomain D A lam`. -/
theorem h0_vanishing_disk_double
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (scaledDomain D A lam))
    (hf₂ : DifferentiableOn ℂ f₂ (scaledDomain D A lam))
    (hf₁_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₁ z‖ ≤ C / ‖z‖)
    (hf₂_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₂ z‖ ≤ C / ‖z‖)
    (hbdry : ∀ j ∈ A, ∀ θ : ℝ,
      starRingEnd ℂ (f₂ (radialPoint D j θ 0)) =
        Complex.I * f₁ (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) :
    (∀ z ∈ scaledDomain D A lam, f₁ z = 0) ∧ (∀ z ∈ scaledDomain D A lam, f₂ z = 0) := by
  by_cases hA : A.Nonempty
  · have hlam_pos : 0 < lam := by linarith
    have hK_eq : (scaledDomain D A lam)ᶜ =
        ⋃ j ∈ A, Metric.closedBall (D.center j) (D.radius j / lam) := by
      ext z
      simp only [scaledDomain, Set.mem_compl_iff, Set.mem_iInter, Set.mem_ofPred_eq,
        Set.mem_iUnion, Metric.mem_closedBall, exists_prop, not_forall, not_lt]
    have hcauchy := multiHole_cauchy_tendsto_infty A D.center
      (fun j => D.radius j / lam) D.radius
      (K := (scaledDomain D A lam)ᶜ) (f := fun z => f₁ z * f₂ z) (c := 0)
      (fun j _ => div_nonneg (D.radius_pos j).le hlam_pos.le)
      (fun j _ => div_lt_self (D.radius_pos j) hlam1)
      (fun i _ j _ hij => D.disjoint i j hij)
      hK_eq.subset
      (by simpa only [compl_compl] using hf₁.fun_mul hf₂)
      (tendsto_mul_mul_cocompact_zero_of_isBigO_inv hf₁_inf hf₂_inf)
    have hcircle_eval : ∀ j ∈ A,
        ∮ ζ in C(D.center j, D.radius j), (f₁ ζ * f₂ ζ) =
          -Complex.I * ((D.radius j *
            ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f₂ (radialPoint D j θ 0)‖ ^ 2 : ℝ) : ℂ) := by
      intro j hj
      unfold circleIntegral
      have hintegrand : ∀ θ : ℝ,
          deriv (circleMap (D.center j) (D.radius j)) θ •
            (f₁ (circleMap (D.center j) (D.radius j) θ) *
             f₂ (circleMap (D.center j) (D.radius j) θ)) =
          (-Complex.I * (D.radius j : ℂ)) * ((‖f₂ (radialPoint D j θ 0)‖ ^ 2 : ℝ) : ℂ) := by
        intro θ
        have hcm : circleMap (D.center j) (D.radius j) θ = radialPoint D j θ 0 := by
          simp [circleMap, radialPoint]
        have hderiv : deriv (circleMap (D.center j) (D.radius j)) θ =
            (D.radius j : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
          rw [deriv_circleMap]
          simp [circleMap]
          ring
        rw [smul_eq_mul, hcm, hderiv]
        set ζ : ℂ := radialPoint D j θ 0
        set τ : ℂ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
        have hadj : f₁ ζ * τ = -Complex.I * starRingEnd ℂ (f₂ ζ) := by
          have hb := hbdry j hj θ
          calc
            f₁ ζ * τ = -(Complex.I * Complex.I) * (f₁ ζ * τ) := by
              rw [Complex.I_mul_I]; ring
            _ = -Complex.I * (Complex.I * f₁ ζ * τ) := by ring
            _ = -Complex.I * starRingEnd ℂ (f₂ ζ) := by rw [← hb]
        have hnorm : starRingEnd ℂ (f₂ ζ) * f₂ ζ = ((‖f₂ ζ‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          (D.radius j : ℂ) * τ * (f₁ ζ * f₂ ζ)
              = (D.radius j : ℂ) * (f₁ ζ * τ) * f₂ ζ := by ring
          _ = (D.radius j : ℂ) * (-Complex.I * starRingEnd ℂ (f₂ ζ)) * f₂ ζ := by rw [hadj]
          _ = (-Complex.I * (D.radius j : ℂ)) * (starRingEnd ℂ (f₂ ζ) * f₂ ζ) := by ring
          _ = (-Complex.I * (D.radius j : ℂ)) * ((‖f₂ ζ‖ ^ 2 : ℝ) : ℂ) := by rw [hnorm]
      simp_rw [hintegrand]
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
      push_cast
      ring
    have hsum_zero : ∑ j ∈ A, D.radius j *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f₂ (radialPoint D j θ 0)‖ ^ 2 = 0 := by
      have hc0 : (∑ j ∈ A, ∮ ζ in C(D.center j, D.radius j), (f₁ ζ * f₂ ζ)) = 0 := by
        have hfactor : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
            (∑ j ∈ A, ∮ ζ in C(D.center j, D.radius j), (f₁ ζ * f₂ ζ)) = 0 := by
          rw [Finset.mul_sum]
          simpa only [smul_eq_mul] using hcauchy.symm
        have h2piI : (2 * (Real.pi : ℂ) * Complex.I)⁻¹ ≠ 0 :=
          inv_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
            Complex.I_ne_zero)
        exact (mul_eq_zero.mp hfactor).resolve_left h2piI
      rw [Finset.sum_congr rfl hcircle_eval, ← Finset.mul_sum] at hc0
      have hreal0 : ∑ j ∈ A, ((D.radius j *
          ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f₂ (radialPoint D j θ 0)‖ ^ 2 : ℝ) : ℂ) = 0 :=
        (mul_eq_zero.mp hc0).resolve_left (neg_ne_zero.mpr Complex.I_ne_zero)
      rw [← Complex.ofReal_sum] at hreal0
      exact Complex.ofReal_eq_zero.mp hreal0
    have hterm_nn : ∀ j ∈ A, 0 ≤ D.radius j *
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f₂ (radialPoint D j θ 0)‖ ^ 2 := by
      intro j _
      refine mul_nonneg (D.radius_pos j).le ?_
      exact intervalIntegral.integral_nonneg (by positivity) fun θ _ => sq_nonneg _
    have hterm_zero := (Finset.sum_eq_zero_iff_of_nonneg hterm_nn).mp hsum_zero
    obtain ⟨j₀, hj₀⟩ := hA
    have hint_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖f₂ (radialPoint D j₀ θ 0)‖ ^ 2 = 0 :=
      (mul_eq_zero.mp (hterm_zero j₀ hj₀)).resolve_left (D.radius_pos j₀).ne'
    have hf₂_cont_circle : Continuous (fun θ : ℝ => ‖f₂ (radialPoint D j₀ θ 0)‖ ^ 2) := by
      have hmap_cont : Continuous (fun θ : ℝ => radialPoint D j₀ θ 0) := by
        unfold radialPoint; fun_prop
      have hcomp : Continuous (fun θ : ℝ => f₂ (radialPoint D j₀ θ 0)) :=
        hf₂.continuousOn.comp_continuous hmap_cont
          (fun θ => radialPoint_mem_scaledDomain D A hlam1 hj₀ θ)
      exact hcomp.norm.pow 2
    have hvan₂ : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), f₂ (radialPoint D j₀ θ 0) = 0 := by
      intro θ hθ
      have hsq := eq_zero_on_Ioo_of_integral_zero hf₂_cont_circle
        (fun x => sq_nonneg _) hint_zero θ hθ
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    have hvan₁ : ∀ θ ∈ Set.Ioo (0 : ℝ) (2 * Real.pi), f₁ (radialPoint D j₀ θ 0) = 0 := by
      intro θ hθ
      have hb := hbdry j₀ hj₀ θ
      rw [hvan₂ θ hθ, map_zero] at hb
      have hτ_ne : Complex.I * Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
      have h1 : Complex.I * f₁ (radialPoint D j₀ θ 0) = 0 :=
        (mul_eq_zero.mp hb.symm).resolve_right hτ_ne
      exact (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
    exact ⟨eq_zero_on_scaledDomain_of_vanish_on_circle D A hlam1 hf₁ hj₀ hvan₁,
      eq_zero_on_scaledDomain_of_vanish_on_circle D A hlam1 hf₂ hj₀ hvan₂⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    have huniv : scaledDomain D ∅ lam = Set.univ := by
      ext z; simp [scaledDomain]
    rw [huniv] at hf₁ hf₂ ⊢
    exact ⟨fun z _ => eq_zero_of_entire_isBigO_inv (differentiableOn_univ.mp hf₁) hf₁_inf z,
      fun z _ => eq_zero_of_entire_isBigO_inv (differentiableOn_univ.mp hf₂) hf₂_inf z⟩

/-- Twin vanishing theorem with `-i` in the boundary adjoint relation
`conj(f₂ ζ) = -i * f₁ ζ * (i e^{iθ})`. -/
theorem h0_vanishing_disk_double_neg
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    {f₁ f₂ : ℂ → ℂ}
    (hf₁ : DifferentiableOn ℂ f₁ (scaledDomain D A lam))
    (hf₂ : DifferentiableOn ℂ f₂ (scaledDomain D A lam))
    (hf₁_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₁ z‖ ≤ C / ‖z‖)
    (hf₂_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₂ z‖ ≤ C / ‖z‖)
    (hbdry : ∀ j ∈ A, ∀ θ : ℝ,
      starRingEnd ℂ (f₂ (radialPoint D j θ 0)) =
        -Complex.I * f₁ (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) :
    (∀ z ∈ scaledDomain D A lam, f₁ z = 0) ∧ (∀ z ∈ scaledDomain D A lam, f₂ z = 0) := by
  have hneg_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖(-f₂ z)‖ ≤ C / ‖z‖ := by
    obtain ⟨C, R, h⟩ := hf₂_inf
    exact ⟨C, R, fun z hz => by simpa only [norm_neg] using h z hz⟩
  have hres := h0_vanishing_disk_double D A hlam1 hf₁ hf₂.neg hf₁_inf hneg_inf (fun j hj θ => by
    simp only [Pi.neg_apply, map_neg, hbdry j hj θ]
    ring)
  exact ⟨hres.1, fun z hz => neg_eq_zero.mp (hres.2 z hz)⟩

/-!
## Section 2: `O(1/‖z‖)` Decay Bounds and Concrete Kernel Uniqueness (`L_S_hl_unique`, `q_H_hl_unique`)
-/

private lemma lp2_memLp_iff_sfa {ι : Type*} {f : ι → ℂ} :
    Memℓp f 2 ↔ Summable (fun i : ι => ‖f i‖ ^ 2) := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma lp2_norm_sq_eq_tsum_sfa {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal) x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

/-- Uniform `O(1/‖z‖)` bound at `∞` for any `ℓ²`-paired Cauchy–Laurent expansion
`z ↦ ∑' p, φ_p(z) * v_p`. -/
lemma laurent_series_isBigO_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (v : DiskHilbert n A) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      ‖∑' p : DiskIdx n A, phi_entry D A z p * v p‖ ≤ C / ‖z‖ := by
  let R : ℝ := 1 + ∑ j ∈ A, (2 * ‖D.center j‖ + 4 * D.radius j)
  let M : ℝ := Real.sqrt (8 * ∑ j ∈ A, D.radius j) * ‖v‖
  refine ⟨M, R, fun z hz => ?_⟩
  have hR_ge_one : 1 ≤ R := by
    have hsum_nn : 0 ≤ ∑ j ∈ A, (2 * ‖D.center j‖ + 4 * D.radius j) :=
      Finset.sum_nonneg fun j _ => add_nonneg (by positivity) (by linarith [D.radius_pos j])
    linarith
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans hR_ge_one hz)
  have hdist_ge : ∀ j ∈ A, ‖z‖ / 2 ≤ dist z (D.center j) ∧ 2 * D.radius j ≤ dist z (D.center j) := by
    intro j hj
    have hle_sum : 2 * ‖D.center j‖ + 4 * D.radius j ≤
        ∑ i ∈ A, (2 * ‖D.center i‖ + 4 * D.radius i) :=
      Finset.single_le_sum (f := fun i => 2 * ‖D.center i‖ + 4 * D.radius i)
        (fun i _ => add_nonneg (by positivity) (by linarith [D.radius_pos i])) hj
    have hnorm_tri : ‖z‖ - ‖D.center j‖ ≤ dist z (D.center j) := by
      rw [dist_eq_norm]
      linarith [norm_sub_norm_le z (D.center j)]
    have h1 : ‖z‖ / 2 ≤ dist z (D.center j) := by
      dsimp only [R] at hz
      linarith [D.radius_pos j]
    have h2 : 2 * D.radius j ≤ dist z (D.center j) := by
      dsimp only [R] at hz
      linarith [D.radius_pos j]
    exact ⟨h1, h2⟩
  have hz_notMem : z ∉ D.unionSet A := by
    intro hmem
    simp only [DiskFamily.unionSet, DiskFamily.disk, Set.mem_iUnion, Metric.mem_closedBall,
      exists_prop] at hmem
    obtain ⟨j, hj, hle⟩ := hmem
    linarith [(hdist_ge j hj).2, D.radius_pos j]
  have hinner : ∑' p : DiskIdx n A, phi_entry D A z p * v p =
      ⟪lp2Conj (phi_vec D A z hz_notMem), v⟫_ℂ := by
    rw [lp2_inner_conj_left]; rfl
  rw [hinner]
  have hcs : ‖⟪lp2Conj (phi_vec D A z hz_notMem), v⟫_ℂ‖ ≤
      ‖phi_vec D A z hz_notMem‖ * ‖v‖ := by
    calc
      ‖⟪lp2Conj (phi_vec D A z hz_notMem), v⟫_ℂ‖
          ≤ ‖lp2Conj (phi_vec D A z hz_notMem)‖ * ‖v‖ := norm_inner_le_norm _ _
      _ = ‖phi_vec D A z hz_notMem‖ * ‖v‖ := by rw [lp2Conj_norm]
  have hphi_sq : ‖phi_vec D A z hz_notMem‖ ^ 2 ≤ (8 * ∑ j ∈ A, D.radius j) / ‖z‖ ^ 2 := by
    rw [lp2_norm_sq_eq_tsum_sfa]
    have hsum_norm : Summable (fun p : DiskIdx n A => ‖phi_entry D A z p‖ ^ 2) :=
      lp2_memLp_iff_sfa.mp (phi_entry_memLp D A z hz_notMem)
    simp only [phi_vec_apply]
    rw [hsum_norm.tsum_prod, tsum_fintype]
    have hterm : ∀ j : { j : Fin n // j ∈ A },
        ∑' k : ℕ, ‖phi_entry D A z (j, k)‖ ^ 2 ≤ 8 * D.radius j.1 / ‖z‖ ^ 2 := by
      intro j
      simp_rw [phi_entry_norm_sq]
      rw [tsum_mul_left]
      have hd_ge := hdist_ge j.1 j.2
      have hr_pos : 0 < D.radius j.1 := D.radius_pos j.1
      have hd_pos : 0 < dist z (D.center j.1) := by linarith
      have hq_nn : 0 ≤ (D.radius j.1 / dist z (D.center j.1)) ^ 2 := sq_nonneg _
      have hq_le_quarter : (D.radius j.1 / dist z (D.center j.1)) ^ 2 ≤ 1 / 4 := by
        have hq_le : D.radius j.1 / dist z (D.center j.1) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ hd_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hq_nonneg : 0 ≤ D.radius j.1 / dist z (D.center j.1) := div_nonneg hr_pos.le hd_pos.le
        nlinarith
      have hq_lt1 : (D.radius j.1 / dist z (D.center j.1)) ^ 2 < 1 := by linarith
      rw [tsum_geometric_of_lt_one hq_nn hq_lt1]
      have hinv_le : (1 - (D.radius j.1 / dist z (D.center j.1)) ^ 2)⁻¹ ≤ 2 := by
        have hden : (1 / 2 : ℝ) ≤ 1 - (D.radius j.1 / dist z (D.center j.1)) ^ 2 := by linarith
        calc
          (1 - (D.radius j.1 / dist z (D.center j.1)) ^ 2)⁻¹
              ≤ (1 / 2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hden
          _ = 2 := by norm_num
      have hd2_ge : ‖z‖ ^ 2 / 4 ≤ dist z (D.center j.1) ^ 2 := by
        have h1 : ‖z‖ / 2 ≤ dist z (D.center j.1) := hd_ge.1
        nlinarith
      have hfrac_le : D.radius j.1 / dist z (D.center j.1) ^ 2 ≤ 4 * D.radius j.1 / ‖z‖ ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) (sq_pos_of_pos hz_pos)]
        nlinarith
      calc
        D.radius j.1 / dist z (D.center j.1) ^ 2 *
            (1 - (D.radius j.1 / dist z (D.center j.1)) ^ 2)⁻¹
            ≤ (4 * D.radius j.1 / ‖z‖ ^ 2) * 2 :=
              mul_le_mul hfrac_le hinv_le (inv_nonneg.mpr (by linarith))
                (div_nonneg (by positivity) (sq_nonneg _))
        _ = 8 * D.radius j.1 / ‖z‖ ^ 2 := by ring
    calc
      ∑ j : { j : Fin n // j ∈ A }, ∑' k : ℕ, ‖phi_entry D A z (j, k)‖ ^ 2
          ≤ ∑ j : { j : Fin n // j ∈ A }, (8 * D.radius j.1 / ‖z‖ ^ 2) :=
            Finset.sum_le_sum fun j _ => hterm j
      _ = (8 * ∑ j : { j : Fin n // j ∈ A }, D.radius j.1) / ‖z‖ ^ 2 := by
            rw [← Finset.sum_div, Finset.mul_sum]
      _ = (8 * ∑ j ∈ A, D.radius j) / ‖z‖ ^ 2 := by
            rw [Finset.sum_coe_sort A D.radius]
  have hphi_le : ‖phi_vec D A z hz_notMem‖ ≤ Real.sqrt (8 * ∑ j ∈ A, D.radius j) / ‖z‖ := by
    have hsqrt := Real.sqrt_le_sqrt hphi_sq
    rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_div (by
      exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => (D.radius_pos j).le)),
      Real.sqrt_sq hz_pos.le] at hsqrt
    exact hsqrt
  calc
    ‖⟪lp2Conj (phi_vec D A z hz_notMem), v⟫_ℂ‖
        ≤ ‖phi_vec D A z hz_notMem‖ * ‖v‖ := hcs
    _ ≤ (Real.sqrt (8 * ∑ j ∈ A, D.radius j) / ‖z‖) * ‖v‖ :=
          mul_le_mul_of_nonneg_right hphi_le (norm_nonneg _)
    _ = M / ‖z‖ := by dsimp only [M]; ring

/-- Helper: `z ↦ (z - w)⁻¹` is `O(1/‖z‖)` at `∞`. -/
lemma inv_sub_isBigO_inv (w : ℂ) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖(z - w)⁻¹‖ ≤ C / ‖z‖ := by
  refine ⟨2, max (2 * ‖w‖) 1, fun z hz => ?_⟩
  have h1 : 2 * ‖w‖ ≤ ‖z‖ := le_trans (le_max_left _ _) hz
  have h2 : 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
  have hzpos : 0 < ‖z‖ := by linarith
  have hsub : ‖z‖ / 2 ≤ ‖z - w‖ := by linarith [norm_sub_norm_le z w]
  rw [norm_inv]
  calc
    ‖z - w‖⁻¹ ≤ (‖z‖ / 2)⁻¹ := inv_anti₀ (by linarith) hsub
    _ = 2 / ‖z‖ := by field_simp [hzpos.ne']

/-- Helper: difference of two `O(1/‖z‖)` functions is `O(1/‖z‖)`. -/
lemma isBigO_inv_sub {f g : ℂ → ℂ}
    (hf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f z‖ ≤ C / ‖z‖)
    (hg : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖g z‖ ≤ C / ‖z‖) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f z - g z‖ ≤ C / ‖z‖ := by
  obtain ⟨C₁, R₁, h₁⟩ := hf
  obtain ⟨C₂, R₂, h₂⟩ := hg
  refine ⟨C₁ + C₂, max R₁ R₂, fun z hz => ?_⟩
  calc
    ‖f z - g z‖ ≤ ‖f z‖ + ‖g z‖ := norm_sub_le _ _
    _ ≤ C₁ / ‖z‖ + C₂ / ‖z‖ :=
          add_le_add (h₁ z (le_trans (le_max_left _ _) hz))
            (h₂ z (le_trans (le_max_right _ _) hz))
    _ = (C₁ + C₂) / ‖z‖ := (add_div _ _ _).symm

/-- Helper: `S_hl D A · w hw` is `O(1/‖z‖)` at `∞`. -/
lemma S_hl_isBigO_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖S_hl D A z w hw‖ ≤ C / ‖z‖ :=
  laurent_series_isBigO_inv D A (u_w_vec D A w hw)

/-- Helper: `L_hl D A · w hw` is `O(1/‖z‖)` at `∞`. -/
lemma L_hl_isBigO_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖L_hl D A z w hw‖ ≤ C / ‖z‖ := by
  have h1 := inv_sub_isBigO_inv w
  have h2 := laurent_series_isBigO_inv D A (lp2Conj (K_op D A (u_w_vec D A w hw)))
  simpa only [L_hl, lp2Conj_apply] using isBigO_inv_sub h1 h2

/-- Helper: `H_hl D A` is `O(1/‖z‖)` at `∞`. -/
lemma H_hl_isBigO_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖H_hl D A z‖ ≤ C / ‖z‖ :=
  laurent_series_isBigO_inv D A (u_vec D A)

/-- Helper: `q_hl D A z - 1` is `O(1/‖z‖)` at `∞`. -/
lemma q_hl_sub_one_isBigO_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖q_hl D A z - 1‖ ≤ C / ‖z‖ := by
  have h := laurent_series_isBigO_inv D A (lp2Conj (K_op D A (u_vec D A)))
  simpa only [q_hl, add_sub_cancel_left, lp2Conj_apply] using h

/-- Helper: `z ↦ L_hl D A z w hw - (z - w)⁻¹` is locally bounded near `w ∉ D.unionSet A`. -/
private lemma L_hl_sub_inv_bddAbove_near_w {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) :
    ∃ δ > 0, Metric.ball w δ ⊆ (D.unionSet A)ᶜ ∧
      BddAbove ((norm ∘ (fun z : ℂ => L_hl D A z w hw - (z - w)⁻¹)) '' (Metric.ball w δ \ {w})) := by
  have hopen : IsOpen (D.unionSet A)ᶜ := (D.isCompact_unionSet A).isClosed.isOpen_compl
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen w hw
  let δ : ℝ := r / 2
  have hδ_pos : 0 < δ := half_pos hr_pos
  have hsub_cb : Metric.closedBall w δ ⊆ (D.unionSet A)ᶜ :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  have hdist_min : ∀ j ∈ A, ∃ m : ℝ, D.radius j < m ∧
      ∀ z ∈ Metric.closedBall w δ, m ≤ dist z (D.center j) := by
    intro j hj
    obtain ⟨z₀, hz₀_mem, hz₀_min⟩ := (isCompact_closedBall w δ).exists_isMinOn
      (Metric.nonempty_closedBall.mpr hδ_pos.le)
      (continuous_id.dist continuous_const).continuousOn
    refine ⟨dist z₀ (D.center j), ?_, fun z hz => hz₀_min hz⟩
    have hz₀_out : z₀ ∉ D.unionSet A := hsub_cb hz₀_mem
    by_contra hle
    push Not at hle
    exact hz₀_out (Set.mem_biUnion hj (Metric.mem_closedBall.mpr hle))
  choose m hm_gt hm_le using hdist_min
  let v : DiskHilbert n A := lp2Conj (K_op D A (u_w_vec D A w hw))
  let B : ℝ := Real.sqrt (∑ j : { j : Fin n // j ∈ A },
    (D.radius j.1 / m j.1 j.2 ^ 2) * (1 - (D.radius j.1 / m j.1 j.2) ^ 2)⁻¹) * ‖v‖
  refine ⟨δ, hδ_pos, Metric.ball_subset_closedBall.trans hsub_cb, B, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hz_cb : z ∈ Metric.closedBall w δ := Metric.ball_subset_closedBall hz.1
  have hz_out : z ∉ D.unionSet A := hsub_cb hz_cb
  have heq : L_hl D A z w hw - (z - w)⁻¹ = -⟪lp2Conj (phi_vec D A z hz_out), v⟫_ℂ := by
    rw [L_hl_eq_inner D A hz_out hw]
    dsimp only [v]
    ring
  simp only [Function.comp_apply, heq, norm_neg]
  have hcs : ‖⟪lp2Conj (phi_vec D A z hz_out), v⟫_ℂ‖ ≤ ‖phi_vec D A z hz_out‖ * ‖v‖ := by
    calc
      ‖⟪lp2Conj (phi_vec D A z hz_out), v⟫_ℂ‖
          ≤ ‖lp2Conj (phi_vec D A z hz_out)‖ * ‖v‖ := norm_inner_le_norm _ _
      _ = ‖phi_vec D A z hz_out‖ * ‖v‖ := by rw [lp2Conj_norm]
  have hphi_sq : ‖phi_vec D A z hz_out‖ ^ 2 ≤
      ∑ j : { j : Fin n // j ∈ A },
        (D.radius j.1 / m j.1 j.2 ^ 2) * (1 - (D.radius j.1 / m j.1 j.2) ^ 2)⁻¹ := by
    rw [lp2_norm_sq_eq_tsum_sfa]
    have hsum_norm : Summable (fun p : DiskIdx n A => ‖phi_entry D A z p‖ ^ 2) :=
      lp2_memLp_iff_sfa.mp (phi_entry_memLp D A z hz_out)
    simp only [phi_vec_apply]
    rw [hsum_norm.tsum_prod, tsum_fintype]
    refine Finset.sum_le_sum fun j _ => ?_
    simp_rw [phi_entry_norm_sq]
    rw [tsum_mul_left]
    have hr_pos : 0 < D.radius j.1 := D.radius_pos j.1
    have hm_pos : 0 < m j.1 j.2 := lt_trans hr_pos (hm_gt j.1 j.2)
    have hd_ge : m j.1 j.2 ≤ dist z (D.center j.1) := hm_le j.1 j.2 z hz_cb
    have hd_pos : 0 < dist z (D.center j.1) := lt_of_lt_of_le hm_pos hd_ge
    have hqm_lt1 : (D.radius j.1 / m j.1 j.2) ^ 2 < 1 := by
      have h1 : D.radius j.1 / m j.1 j.2 < 1 := (div_lt_one hm_pos).mpr (hm_gt j.1 j.2)
      have h0 : 0 ≤ D.radius j.1 / m j.1 j.2 := div_nonneg hr_pos.le hm_pos.le
      nlinarith
    have hqd_le : (D.radius j.1 / dist z (D.center j.1)) ^ 2 ≤ (D.radius j.1 / m j.1 j.2) ^ 2 := by
      have h1 : D.radius j.1 / dist z (D.center j.1) ≤ D.radius j.1 / m j.1 j.2 :=
        div_le_div_of_nonneg_left hr_pos.le hm_pos hd_ge
      have h0 : 0 ≤ D.radius j.1 / dist z (D.center j.1) := div_nonneg hr_pos.le hd_pos.le
      nlinarith
    rw [tsum_geometric_of_lt_one (sq_nonneg _) (lt_of_le_of_lt hqd_le hqm_lt1)]
    refine mul_le_mul
      (div_le_div_of_nonneg_left hr_pos.le (sq_pos_of_pos hm_pos) (by nlinarith))
      (inv_anti₀ (by linarith) (by linarith))
      (inv_nonneg.mpr (by linarith))
      (div_nonneg hr_pos.le (sq_nonneg _))
  have hphi_le : ‖phi_vec D A z hz_out‖ ≤ Real.sqrt (∑ j : { j : Fin n // j ∈ A },
      (D.radius j.1 / m j.1 j.2 ^ 2) * (1 - (D.radius j.1 / m j.1 j.2) ^ 2)⁻¹) := by
    have hs := Real.sqrt_le_sqrt hphi_sq
    rwa [Real.sqrt_sq (norm_nonneg _)] at hs
  exact le_trans hcs (mul_le_mul_of_nonneg_right hphi_le (norm_nonneg _))

/-- **Concrete Uniqueness of `(L_hl, S_hl)`**:
any pair `(L_c, S_c)` on `scaledDomain D A lam` (`1 < lam`, separated, `w` at scale `lam`) such that
`z ↦ L_c z - (z - w)⁻¹` and `S_c` are holomorphic on `scaledDomain D A lam`, both are `O(1/‖z‖)`
at `∞`, and `conj(S_c ζ) = i * L_c ζ * (i e^{iθ})` on every `∂D_j` (`j ∈ A`), agrees identically
with `(L_hl D A · w hw, S_hl D A · w hw)`. -/
theorem L_S_hl_unique
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A)
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hlam_w : ∀ j ∈ A, lam * D.radius j < dist w (D.center j))
    {L_c S_c : ℂ → ℂ}
    (hL_diff : DifferentiableOn ℂ (fun z : ℂ => L_c z - (z - w)⁻¹) (scaledDomain D A lam))
    (hS_diff : DifferentiableOn ℂ S_c (scaledDomain D A lam))
    (hL_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖L_c z‖ ≤ C / ‖z‖)
    (hS_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖S_c z‖ ≤ C / ‖z‖)
    (hbdry : ∀ j ∈ A, ∀ θ : ℝ,
      starRingEnd ℂ (S_c (radialPoint D j θ 0)) =
        Complex.I * L_c (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) :
    (∀ z ∈ scaledDomain D A lam \ {w}, L_c z = L_hl D A z w hw) ∧
    (∀ z ∈ scaledDomain D A lam, S_c z = S_hl D A z w hw) := by
  let f₁_raw : ℂ → ℂ := fun z => L_c z - L_hl D A z w hw
  let f₁ : ℂ → ℂ := Function.update f₁_raw w (limUnder (𝓝[≠] w) f₁_raw)
  let f₂ : ℂ → ℂ := fun z => S_c z - S_hl D A z w hw
  have hw_mem : w ∈ scaledDomain D A lam := compl_unionSet_subset_scaledDomain D A hlam1 hw
  have hopen : IsOpen (scaledDomain D A lam) := isOpen_scaledDomain D A lam
  have hf₁_raw_diff : DifferentiableOn ℂ f₁_raw (scaledDomain D A lam \ {w}) := by
    have hL_c_diff : DifferentiableOn ℂ L_c (scaledDomain D A lam \ {w}) := by
      have hinv : DifferentiableOn ℂ (fun z : ℂ => (z - w)⁻¹) (scaledDomain D A lam \ {w}) := by
        intro z hz
        have hne : z - w ≠ 0 := sub_ne_zero.mpr hz.2
        exact ((differentiableAt_id.sub (differentiableAt_const w)).inv hne).differentiableWithinAt
      have heq : ∀ z ∈ scaledDomain D A lam \ {w}, L_c z = (L_c z - (z - w)⁻¹) + (z - w)⁻¹ :=
        fun z _ => by ring
      exact ((hL_diff.mono Set.sdiff_subset).add hinv).congr heq
    exact hL_c_diff.sub (L_hl_holomorphic_scaled D A hw hlam1 hlam_sep)
  have hf₁_diff : DifferentiableOn ℂ f₁ (scaledDomain D A lam) := by
    obtain ⟨δ₁, hδ₁_pos, hδ₁_sub, hbd_hl⟩ := L_hl_sub_inv_bddAbove_near_w D A hw
    have hL_cont : ContinuousAt (fun z : ℂ => L_c z - (z - w)⁻¹) w :=
      (hL_diff.differentiableAt (hopen.mem_nhds hw_mem)).continuousAt
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hL_cont 1 zero_lt_one
    obtain ⟨δ₃, hδ₃_pos, hδ₃_sub⟩ := Metric.isOpen_iff.mp hopen w hw_mem
    let δ : ℝ := min (min δ₁ δ₂) δ₃
    have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos hδ₂_pos) hδ₃_pos
    have hball_sub : Metric.ball w δ ⊆ scaledDomain D A lam :=
      (Metric.ball_subset_ball (min_le_right _ _)).trans hδ₃_sub
    obtain ⟨M_hl, hM_hl⟩ := hbd_hl
    have hbd_ball : BddAbove ((norm ∘ f₁_raw) '' (Metric.ball w δ \ {w})) := by
      refine ⟨‖L_c w - (w - w)⁻¹‖ + 1 + M_hl, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have h1 : ‖L_c z - (z - w)⁻¹‖ ≤ ‖L_c w - (w - w)⁻¹‖ + 1 := by
        have hlt : dist (L_c z - (z - w)⁻¹) (L_c w - (w - w)⁻¹) < 1 :=
          hδ₂ (lt_of_lt_of_le (Metric.mem_ball.mp hz.1)
            (le_trans (min_le_left _ _) (min_le_right _ _)))
        rw [dist_eq_norm] at hlt
        linarith [norm_sub_norm_le (L_c z - (z - w)⁻¹) (L_c w - (w - w)⁻¹)]
      have h2 : ‖L_hl D A z w hw - (z - w)⁻¹‖ ≤ M_hl := by
        refine hM_hl ⟨z, ⟨Metric.ball_subset_ball (le_trans (min_le_left _ _) (min_le_left _ _)) hz.1,
          hz.2⟩, rfl⟩
      have hsplit : f₁_raw z = (L_c z - (z - w)⁻¹) - (L_hl D A z w hw - (z - w)⁻¹) := by
        dsimp only [f₁_raw]; ring
      simp only [Function.comp_apply, hsplit]
      exact le_trans (norm_sub_le _ _) (by linarith)
    have hdiff_ball : DifferentiableOn ℂ f₁ (Metric.ball w δ) :=
      Complex.differentiableOn_update_limUnder_of_bddAbove (Metric.ball_mem_nhds w hδ_pos)
        (hf₁_raw_diff.mono (Set.sdiff_subset_sdiff_left hball_sub)) hbd_ball
    intro z hz
    by_cases hzw : z = w
    · subst hzw
      exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds z hδ_pos)).differentiableWithinAt
    · have hnhds : scaledDomain D A lam \ {w} ∈ 𝓝 z :=
        (hopen.sdiff isClosed_singleton).mem_nhds ⟨hz, hzw⟩
      have heq : f₁ =ᶠ[𝓝 z] f₁_raw := by
        filter_upwards [isOpen_ne.mem_nhds hzw] with u hu
        exact Function.update_of_ne hu _ _
      exact ((hf₁_raw_diff.differentiableAt hnhds).congr_of_eventuallyEq heq).differentiableWithinAt
  have hf₂_diff : DifferentiableOn ℂ f₂ (scaledDomain D A lam) :=
    hS_diff.sub (S_hl_holomorphic_scaled D A hw hlam1 hlam_sep hlam_w)
  have hf₁_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₁ z‖ ≤ C / ‖z‖ := by
    obtain ⟨C, R, h⟩ := isBigO_inv_sub hL_inf (L_hl_isBigO_inv D A hw)
    refine ⟨C, max R (‖w‖ + 1), fun z hz => ?_⟩
    have hne : z ≠ w := by
      intro heq; subst heq; linarith [le_max_right R (‖z‖ + 1)]
    simpa only [f₁, Function.update_of_ne hne] using h z (le_trans (le_max_left _ _) hz)
  have hf₂_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₂ z‖ ≤ C / ‖z‖ :=
    isBigO_inv_sub hS_inf (S_hl_isBigO_inv D A hw)
  have hbdry_diff : ∀ j ∈ A, ∀ θ : ℝ,
      starRingEnd ℂ (f₂ (radialPoint D j θ 0)) =
        Complex.I * f₁ (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro j hj θ
    have hne : radialPoint D j θ 0 ≠ w := by
      intro heq
      have hmem : radialPoint D j θ 0 ∈ D.unionSet A := by
        refine Set.mem_biUnion hj ?_
        rw [DiskFamily.disk, Metric.mem_closedBall, dist_eq_norm, radialPoint]
        simp [Complex.norm_real, Real.norm_of_nonneg (D.radius_pos j).le,
          Complex.norm_exp_ofReal_mul_I]
      exact hw (heq ▸ hmem)
    simp only [f₁, f₂, f₁_raw, Function.update_of_ne hne, map_sub,
      hbdry j hj θ, S_hl_L_hl_boundary_adj D A hw hj θ]
    ring
  obtain ⟨h1, h2⟩ := h0_vanishing_disk_double D A hlam1 hf₁_diff hf₂_diff hf₁_inf hf₂_inf hbdry_diff
  refine ⟨fun z hz => ?_, fun z hz => sub_eq_zero.mp (h2 z hz)⟩
  have hz1 := h1 z hz.1
  rw [show f₁ z = f₁_raw z from Function.update_of_ne hz.2 _ _] at hz1
  exact sub_eq_zero.mp hz1

/-- **Concrete Uniqueness of `(q_hl, H_hl)`**:
any pair `(q_c, H_c)` holomorphic on `scaledDomain D A lam` (`1 < lam`, separated) such that
`q_c z - 1 = O(1/‖z‖)`, `H_c z = O(1/‖z‖)`, and `conj(H_c ζ) = -i * q_c ζ * (i e^{iθ})` on
every `∂D_j` (`j ∈ A`), agrees identically with `(q_hl D A, H_hl D A)`. -/
theorem q_H_hl_unique
    {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {q_c H_c : ℂ → ℂ}
    (hq_diff : DifferentiableOn ℂ q_c (scaledDomain D A lam))
    (hH_diff : DifferentiableOn ℂ H_c (scaledDomain D A lam))
    (hq_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖q_c z - 1‖ ≤ C / ‖z‖)
    (hH_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖H_c z‖ ≤ C / ‖z‖)
    (hbdry : ∀ j ∈ A, ∀ θ : ℝ,
      starRingEnd ℂ (H_c (radialPoint D j θ 0)) =
        -Complex.I * q_c (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))) :
    (∀ z ∈ scaledDomain D A lam, q_c z = q_hl D A z) ∧
    (∀ z ∈ scaledDomain D A lam, H_c z = H_hl D A z) := by
  let f₁ : ℂ → ℂ := fun z => q_c z - q_hl D A z
  let f₂ : ℂ → ℂ := fun z => H_c z - H_hl D A z
  have hf₁_diff : DifferentiableOn ℂ f₁ (scaledDomain D A lam) :=
    hq_diff.sub (q_hl_holomorphic_scaled D A hlam1 hlam_sep)
  have hf₂_diff : DifferentiableOn ℂ f₂ (scaledDomain D A lam) :=
    hH_diff.sub (H_hl_holomorphic_scaled D A hlam1 hlam_sep)
  have hf₁_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₁ z‖ ≤ C / ‖z‖ := by
    have h := isBigO_inv_sub hq_inf (q_hl_sub_one_isBigO_inv D A)
    obtain ⟨C, R, hCR⟩ := h
    exact ⟨C, R, fun z hz => by
      have heq : (q_c z - 1) - (q_hl D A z - 1) = f₁ z := by dsimp only [f₁]; ring
      rw [← heq]; exact hCR z hz⟩
  have hf₂_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₂ z‖ ≤ C / ‖z‖ :=
    isBigO_inv_sub hH_inf (H_hl_isBigO_inv D A)
  have hbdry_diff : ∀ j ∈ A, ∀ θ : ℝ,
      starRingEnd ℂ (f₂ (radialPoint D j θ 0)) =
        -Complex.I * f₁ (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro j hj θ
    simp only [f₁, f₂, map_sub, hbdry j hj θ, H_hl_q_hl_boundary_adj D A hj θ]
    ring
  obtain ⟨h1, h2⟩ := h0_vanishing_disk_double_neg D A hlam1 hf₁_diff hf₂_diff hf₁_inf hf₂_inf hbdry_diff
  exact ⟨fun z hz => sub_eq_zero.mp (h1 z hz), fun z hz => sub_eq_zero.mp (h2 z hz)⟩

/-!
## Section 3: Riemann Theta Helpers for Characteristic `[0; 0]`
-/

/-- Shorthand for the zero-characteristic Riemann theta function `Θ[0; 0](u | i T)`. -/
noncomputable def thetaZero {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (u : Fin g → ℂ) : ℂ :=
  riemannTheta (fun _ => false) (fun _ => false) T u

/-- Evenness of `Θ[0; 0]`: `Θ(-u) = Θ(u)`. -/
theorem thetaZero_neg {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (u : Fin g → ℂ) :
    thetaZero T (-u) = thetaZero T u := by
  unfold thetaZero riemannTheta
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := Equiv.neg (Fin g → ℤ)
  rw [← Equiv.tsum_eq e]
  refine tsum_congr fun m => ?_
  unfold thetaTerm
  congr 1
  have hq : quadFormC T (fun i => ((e m i : ℂ) + (halfVal false : ℂ))) =
      quadFormC T (fun i => ((m i : ℂ) + (halfVal false : ℂ))) := by
    simp only [quadFormC, halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero,
      e, Equiv.neg_apply, Pi.neg_apply, Int.cast_neg]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have hlin : (∑ i : Fin g, ((e m i : ℂ) + (halfVal false : ℂ)) * ((-u) i + (halfVal false : ℂ))) =
      ∑ i : Fin g, ((m i : ℂ) + (halfVal false : ℂ)) * (u i + (halfVal false : ℂ)) := by
    simp only [halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero,
      e, Equiv.neg_apply, Pi.neg_apply, Int.cast_neg]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [hq, hlin]

/-- Full `ℤ^g`-periodicity of `Θ[0; 0]`: if `u - v ∈ ℤ^g`, then `Θ(u) = Θ(v)`. -/
theorem thetaZero_eq_of_sub_int {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) {u v : Fin g → ℂ}
    (huv : ∀ j : Fin g, ∃ m : ℤ, u j - v j = (m : ℂ)) :
    thetaZero T u = thetaZero T v := by
  choose k hk using huv
  unfold thetaZero riemannTheta
  refine tsum_congr fun m => ?_
  unfold thetaTerm
  have hlin : (∑ i : Fin g, ((m i : ℂ) + (halfVal false : ℂ)) * (u i + (halfVal false : ℂ))) =
      (∑ i : Fin g, ((m i : ℂ) + (halfVal false : ℂ)) * (v i + (halfVal false : ℂ))) +
      ((∑ i : Fin g, m i * k i : ℤ) : ℂ) := by
    simp only [halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero,
      Int.cast_sum, Int.cast_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : u i = v i + (k i : ℂ) := eq_add_of_sub_eq' (hk i)
    rw [hi]; ring
  rw [hlin, mul_add, ← add_assoc, Complex.exp_add]
  have hexp1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin g, m i * k i : ℤ) : ℂ)) = 1 := by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I (∑ i : Fin g, m i * k i)
  rw [hexp1, mul_one]

/-- General `b`-period quasi-periodicity of `Θ[0; 0]`:
`Θ(u - i T e_k) = exp(π T_{kk} + 2πi u_k) * Θ(u)` for any `u : Fin g → ℂ` and `k : Fin g`. -/
theorem thetaZero_shift_b_neg {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u : Fin g → ℂ) (k : Fin g) :
    thetaZero T (fun j => u j - Complex.I * (T k j : ℂ)) =
      Complex.exp ((Real.pi : ℂ) * (T k k : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * u k) *
        thetaZero T u := by
  have hsymm : ∀ i j : Fin g, T i j = T j i := by
    intro i j
    have hh := congr_fun (congr_fun hT.isHermitian.eq j) i
    simpa [Matrix.conjTranspose_apply] using hh
  let ekZ : Fin g → ℤ := Pi.single k 1
  let ekC : Fin g → ℂ := Pi.single k 1
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := Equiv.addRight ekZ
  unfold thetaZero riemannTheta
  rw [← tsum_mul_left, ← Equiv.tsum_eq e]
  refine tsum_congr fun m => ?_
  unfold thetaTerm
  rw [← Complex.exp_add]
  congr 1
  have he_cast : ∀ i : Fin g, ((e m i : ℂ) + (halfVal false : ℂ)) = (m i : ℂ) + ekC i := by
    intro i
    by_cases hik : i = k
    · subst hik; simp [e, ekZ, ekC, halfVal]
    · simp [e, ekZ, ekC, halfVal, Pi.single_eq_of_ne hik]
  have hm_cast : ∀ i : Fin g, ((m i : ℂ) + (halfVal false : ℂ)) = (m i : ℂ) := by
    intro i; simp [halfVal]
  have hquad_shift : quadFormC T (fun i => ((e m i : ℂ) + (halfVal false : ℂ))) =
      quadFormC T (fun i => (m i : ℂ) + (halfVal false : ℂ)) +
      2 * (∑ i : Fin g, (T k i : ℂ) * (m i : ℂ)) + (T k k : ℂ) := by
    simp only [quadFormC, he_cast, hm_cast]
    have hexpand : ∀ i j : Fin g,
        (T i j : ℂ) * ((m i : ℂ) + ekC i) * ((m j : ℂ) + ekC j) =
        (T i j : ℂ) * (m i : ℂ) * (m j : ℂ) +
        (T i j : ℂ) * (m i : ℂ) * ekC j +
        (T i j : ℂ) * ekC i * (m j : ℂ) +
        (T i j : ℂ) * ekC i * ekC j := fun i j => by ring
    simp_rw [hexpand, Finset.sum_add_distrib]
    have ht2 : ∑ i : Fin g, ∑ j : Fin g, (T i j : ℂ) * (m i : ℂ) * ekC j =
        ∑ i : Fin g, (T k i : ℂ) * (m i : ℂ) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single k]
      · simp [ekC, hsymm i k]
      · intro j _ hjk; simp [ekC, Pi.single_eq_of_ne hjk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have ht3 : ∑ i : Fin g, ∑ j : Fin g, (T i j : ℂ) * ekC i * (m j : ℂ) =
        ∑ j : Fin g, (T k j : ℂ) * (m j : ℂ) := by
      rw [Finset.sum_eq_single k]
      · refine Finset.sum_congr rfl fun j _ => ?_; simp [ekC]
      · intro i _ hik; simp [ekC, Pi.single_eq_of_ne hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have ht4 : ∑ i : Fin g, ∑ j : Fin g, (T i j : ℂ) * ekC i * ekC j = (T k k : ℂ) := by
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp [ekC]
        · intro j _ hjk; simp [ekC, Pi.single_eq_of_ne hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
      · intro i _ hik; simp [ekC, Pi.single_eq_of_ne hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [ht2, ht3, ht4]; ring
  have hlin_shift : ∑ i : Fin g, ((e m i : ℂ) + (halfVal false : ℂ)) *
        ((u i - Complex.I * (T k i : ℂ)) + (halfVal false : ℂ)) =
      (∑ i : Fin g, ((m i : ℂ) + (halfVal false : ℂ)) * (u i + (halfVal false : ℂ))) +
      u k - Complex.I * (∑ i : Fin g, (T k i : ℂ) * (m i : ℂ)) - Complex.I * (T k k : ℂ) := by
    simp_rw [he_cast, hm_cast]
    simp only [halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero]
    have hexpand : ∀ i : Fin g,
        ((m i : ℂ) + ekC i) * (u i - Complex.I * (T k i : ℂ)) =
        (m i : ℂ) * u i + ekC i * u i - Complex.I * ((T k i : ℂ) * (m i : ℂ)) -
          Complex.I * ((T k i : ℂ) * ekC i) := fun i => by ring
    simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hu_k : ∑ i : Fin g, ekC i * u i = u k := by
      rw [Finset.sum_eq_single k]
      · simp [ekC]
      · intro i _ hik; simp [ekC, Pi.single_eq_of_ne hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hT_kk : ∑ i : Fin g, (T k i : ℂ) * ekC i = (T k k : ℂ) := by
      rw [Finset.sum_eq_single k]
      · simp [ekC]
      · intro i _ hik; simp [ekC, Pi.single_eq_of_ne hik]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    rw [hu_k, hT_kk]
  rw [hquad_shift, hlin_shift]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    -(Real.pi : ℂ) * (quadFormC T (fun i => (m i : ℂ) + (halfVal false : ℂ)) +
          2 * ∑ i : Fin g, (T k i : ℂ) * (m i : ℂ) + (T k k : ℂ)) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((∑ i : Fin g, ((m i : ℂ) + (halfVal false : ℂ)) * (u i + (halfVal false : ℂ))) +
            u k - Complex.I * (∑ i : Fin g, (T k i : ℂ) * (m i : ℂ)) -
            Complex.I * (T k k : ℂ))
        = -(Real.pi : ℂ) * quadFormC T (fun i => (m i : ℂ) + (halfVal false : ℂ)) -
          2 * (Real.pi : ℂ) * (1 + Complex.I * Complex.I) * (∑ i : Fin g, (T k i : ℂ) * (m i : ℂ)) -
          (Real.pi : ℂ) * (1 + 2 * (Complex.I * Complex.I)) * (T k k : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            (∑ i : Fin g, ((m i : ℂ) + (halfVal false : ℂ)) * (u i + (halfVal false : ℂ))) +
          2 * (Real.pi : ℂ) * Complex.I * u k := by ring
    _ = ((Real.pi : ℂ) * (T k k : ℂ) + 2 * (Real.pi : ℂ) * Complex.I * u k) +
          (-(Real.pi : ℂ) * quadFormC T (fun i => (m i : ℂ) + (halfVal false : ℂ)) +
            2 * (Real.pi : ℂ) * Complex.I *
              ∑ i : Fin g, ((m i : ℂ) + (halfVal false : ℂ)) * (u i + (halfVal false : ℂ))) := by
          rw [hI2]; ring

/-- Nonvanishing of `Θ[0; 0](0 | i T)` for positive definite `T`. -/
theorem thetaZero_zero_ne_zero {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef) :
    thetaZero T 0 ≠ 0 := by
  have hpos := riemannTheta_zero_re_pos hT (0 : Fin g → ℝ)
  intro h0
  have hzero_vec : (fun i : Fin g => ((0 : Fin g → ℝ) i : ℂ)) = (0 : Fin g → ℂ) := by
    ext i; simp
  rw [hzero_vec] at hpos
  change 0 < (thetaZero T 0).re at hpos
  rw [h0, Complex.zero_re] at hpos
  exact lt_irrefl 0 hpos

/-- Uniform summable majorant for `thetaTerm 0 0 T u m` on `{ u | ‖u‖ ≤ M }` (`M ≥ 0`),
constructed cleanly via the `2^g` purely imaginary corners `(± i M, …, ± i M)`. -/
lemma thetaTerm_zero_uniform_majorant {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (M : ℝ) :
    ∃ maj : (Fin g → ℤ) → ℝ, Summable maj ∧
      ∀ (u : Fin g → ℂ), ‖u‖ ≤ M → ∀ m : Fin g → ℤ,
        ‖thetaTerm (fun _ => false) (fun _ => false) T u m‖ ≤ maj m := by
  let corner : (Fin g → Bool) → (Fin g → ℂ) := fun σ i =>
    Complex.I * (if σ i then (-M : ℂ) else (M : ℂ))
  let maj : (Fin g → ℤ) → ℝ := fun m =>
    ∑ σ : Fin g → Bool, ‖thetaTerm (fun _ => false) (fun _ => false) T (corner σ) m‖
  refine ⟨maj, ?_, fun u hu m => ?_⟩
  · exact summable_sum fun σ _ => (summable_riemannTheta _ _ hT (corner σ)).norm
  · let σm : Fin g → Bool := fun i => decide (0 ≤ m i)
    have hnorm_eq : ∀ (v : Fin g → ℂ),
        ‖thetaTerm (fun _ => false) (fun _ => false) T v m‖ =
          Real.exp (-Real.pi * quadFormR T (fun i => (m i : ℝ)) -
            2 * Real.pi * ∑ i : Fin g, (m i : ℝ) * (v i).im) := by
      intro v
      unfold thetaTerm
      rw [Complex.norm_exp]
      congr 1
      have hq : quadFormC T (fun i => ((m i : ℂ) + (halfVal false : ℂ))) =
          (quadFormR T (fun i => (m i : ℝ)) : ℂ) := by
        have : (fun i : Fin g => ((m i : ℂ) + (halfVal false : ℂ))) =
            fun i : Fin g => (((m i : ℝ) : ℂ)) := by
          ext i; simp [halfVal]
        rw [this, quadFormC_ofReal]
      rw [hq]
      simp only [halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero,
        Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.re_sum, Complex.im_sum,
        Complex.intCast_re, Complex.intCast_im, zero_mul, mul_zero, add_zero, sub_zero, mul_one]
      ring
    have hle_corner : ‖thetaTerm (fun _ => false) (fun _ => false) T u m‖ ≤
        ‖thetaTerm (fun _ => false) (fun _ => false) T (corner σm) m‖ := by
      rw [hnorm_eq u, hnorm_eq (corner σm)]
      apply Real.exp_le_exp.mpr
      have hsum_le : ∑ i : Fin g, (m i : ℝ) * (corner σm i).im ≤
          ∑ i : Fin g, (m i : ℝ) * (u i).im := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hui : |(u i).im| ≤ M :=
          le_trans (Complex.abs_im_le_norm (u i)) (le_trans (norm_le_pi_norm u i) hu)
        have hci : (corner σm i).im = if 0 ≤ m i then -M else M := by
          dsimp only [corner, σm]
          by_cases hmi : 0 ≤ m i
          · simp [hmi]
          · simp [hmi]
        rw [hci]
        by_cases hmi : 0 ≤ m i
        · simp only [hmi, ↓reduceIte]
          have hmiR : (0 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hmi
          have hlow : -M ≤ (u i).im := (abs_le.mp hui).1
          nlinarith
        · simp only [hmi, ↓reduceIte]
          have hmiR : (m i : ℝ) ≤ 0 := by
            have : m i ≤ 0 := by omega
            exact_mod_cast this
          have hhigh : (u i).im ≤ M := (abs_le.mp hui).2
          nlinarith
      nlinarith [Real.pi_pos]
    exact le_trans hle_corner (Finset.single_le_sum
      (f := fun σ => ‖thetaTerm (fun _ => false) (fun _ => false) T (corner σ) m‖)
      (fun σ _ => norm_nonneg _) (Finset.mem_univ σm))

/-- Composition `z ↦ Θ[0; 0](F z | i T)` is holomorphic on any open set `U` where `F : ℂ → Fin g → ℂ`
is holomorphic. -/
theorem differentiableOn_thetaZero_comp {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    {U : Set ℂ} (hU : IsOpen U) {F : ℂ → (Fin g → ℂ)} (hF : DifferentiableOn ℂ F U) :
    DifferentiableOn ℂ (fun z : ℂ => thetaZero T (F z)) U := by
  intro z₀ hz₀
  have hF_cont : ContinuousAt F z₀ := (hF.differentiableAt (hU.mem_nhds hz₀)).continuousAt
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hF_cont 1 zero_lt_one
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  let δ : ℝ := min δ₁ δ₂
  have hδ_pos : 0 < δ := lt_min hδ₁_pos hδ₂_pos
  have hball_sub : Metric.ball z₀ δ ⊆ U := (Metric.ball_subset_ball (min_le_right _ _)).trans hδ₂
  let M : ℝ := ‖F z₀‖ + 1
  obtain ⟨maj, hmaj_sum, hmaj_le⟩ := thetaTerm_zero_uniform_majorant hT M
  have hterm_diff : ∀ m : Fin g → ℤ,
      DifferentiableOn ℂ (fun z : ℂ => thetaTerm (fun _ => false) (fun _ => false) T (F z) m)
        (Metric.ball z₀ δ) := by
    intro m
    unfold thetaTerm
    refine DifferentiableOn.cexp ?_
    refine (differentiableOn_const _).add ?_
    refine (differentiableOn_const _).mul ?_
    refine DifferentiableOn.fun_sum fun i _ => ?_
    refine (differentiableOn_const _).mul ?_
    refine (DifferentiableOn.add ?_ (differentiableOn_const _))
    intro z hz
    have hFz : DifferentiableAt ℂ F z := (hF.mono hball_sub).differentiableAt
      (Metric.isOpen_ball.mem_nhds hz)
    exact ((differentiableAt_pi.mp hFz) i).differentiableWithinAt
  have hnorm_le : ∀ (m : Fin g → ℤ) (z : ℂ), z ∈ Metric.ball z₀ δ →
      ‖thetaTerm (fun _ => false) (fun _ => false) T (F z) m‖ ≤ maj m := by
    intro m z hz
    refine hmaj_le (F z) ?_ m
    have hlt : dist (F z) (F z₀) < 1 :=
      hδ₁ (lt_of_lt_of_le (Metric.mem_ball.mp hz) (min_le_left _ _))
    rw [dist_eq_norm] at hlt
    linarith [norm_sub_norm_le (F z) (F z₀)]
  have hball_diff : DifferentiableOn ℂ (fun z : ℂ => thetaZero T (F z)) (Metric.ball z₀ δ) :=
    Complex.differentiableOn_tsum_of_summable_norm hmaj_sum hterm_diff Metric.isOpen_ball hnorm_le
  exact (hball_diff.differentiableAt (Metric.ball_mem_nhds z₀ hδ_pos)).differentiableWithinAt

/-- Elementary complex exponential Lipschitz bound: `‖exp w - 1‖ ≤ ‖w‖ * exp ‖w‖`. -/
private lemma norm_cexp_sub_one_le (w : ℂ) :
    ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  let γ : ℝ → ℂ := fun t => Complex.exp ((t : ℂ) * w)
  have hderiv : ∀ t : ℝ, HasDerivAt γ (w * Complex.exp ((t : ℂ) * w)) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => (s : ℂ) * w) (1 * w) t :=
      Complex.ofRealCLM.hasDerivAt.mul_const w
    rw [one_mul] at h1
    simpa only [γ, mul_comm] using h1.cexp
  have hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖deriv γ t‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
    intro t ht
    rw [(hderiv t).deriv, norm_mul, Complex.norm_exp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
    have hre : ((t : ℂ) * w).re = t * w.re := by simp
    rw [hre]
    calc
      t * w.re ≤ t * ‖w‖ := mul_le_mul_of_nonneg_left (Complex.re_le_norm w) ht.1
      _ ≤ 1 * ‖w‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
      _ = ‖w‖ := one_mul _
  have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (hderiv t).differentiableAt) hbound (convex_Icc (0 : ℝ) 1)
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
  simpa only [γ, Complex.ofReal_one, one_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
    sub_zero, norm_one, mul_one] using hmvt

/-- Local Lipschitz bound of `Θ[0; 0](u | i T)` at `u = 0`: for `‖u‖ ≤ 1`,
`‖Θ(u) - Θ(0)‖ ≤ C * ‖u‖`. -/
theorem thetaZero_sub_zero_lipschitz {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef) :
    ∃ C : ℝ, ∀ u : Fin g → ℂ, ‖u‖ ≤ 1 → ‖thetaZero T u - thetaZero T 0‖ ≤ C * ‖u‖ := by
  obtain ⟨maj, hmaj_sum, hmaj_le⟩ := thetaTerm_zero_uniform_majorant hT 2
  refine ⟨∑' m : Fin g → ℤ, maj m, fun u hu => ?_⟩
  have hsum_u : Summable (thetaTerm (fun _ => false) (fun _ => false) T u) :=
    summable_riemannTheta _ _ hT u
  have hsum_0 : Summable (thetaTerm (fun _ => false) (fun _ => false) T 0) :=
    summable_riemannTheta _ _ hT 0
  have hsub_eq : thetaZero T u - thetaZero T 0 =
      ∑' m : Fin g → ℤ,
        (thetaTerm (fun _ => false) (fun _ => false) T u m -
         thetaTerm (fun _ => false) (fun _ => false) T 0 m) := by
    unfold thetaZero riemannTheta
    exact (hsum_u.tsum_sub hsum_0).symm
  rw [hsub_eq]
  have hterm_le : ∀ m : Fin g → ℤ,
      ‖thetaTerm (fun _ => false) (fun _ => false) T u m -
       thetaTerm (fun _ => false) (fun _ => false) T 0 m‖ ≤ maj m * ‖u‖ := by
    intro m
    let w : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * u i
    have hfactor : thetaTerm (fun _ => false) (fun _ => false) T u m -
        thetaTerm (fun _ => false) (fun _ => false) T 0 m =
        thetaTerm (fun _ => false) (fun _ => false) T 0 m * (Complex.exp w - 1) := by
      unfold thetaTerm
      simp only [halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero,
        Pi.zero_apply, mul_zero, Finset.sum_const_zero]
      rw [Complex.exp_add]
      dsimp only [w]
      ring
    rw [hfactor, norm_mul]
    have h0_norm : ‖thetaTerm (fun _ => false) (fun _ => false) T 0 m‖ =
        Real.exp (-Real.pi * quadFormR T (fun i => (m i : ℝ))) := by
      unfold thetaTerm
      rw [Complex.norm_exp]
      congr 1
      have hq : quadFormC T (fun i => ((m i : ℂ) + (halfVal false : ℂ))) =
          (quadFormR T (fun i => (m i : ℝ)) : ℂ) := by
        have : (fun i : Fin g => ((m i : ℂ) + (halfVal false : ℂ))) =
            fun i : Fin g => (((m i : ℝ) : ℂ)) := by
          ext i; simp [halfVal]
        rw [this, quadFormC_ofReal]
      rw [hq]
      simp [halfVal]
    let S : ℝ := 2 * Real.pi * ∑ i : Fin g, |(m i : ℝ)|
    have hS_nn : 0 ≤ S := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => abs_nonneg _)
    have hw_le : ‖w‖ ≤ S * ‖u‖ := by
      dsimp only [w, S]
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
        Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
      have hsum_norm : ‖∑ i : Fin g, (m i : ℂ) * u i‖ ≤ (∑ i : Fin g, |(m i : ℝ)|) * ‖u‖ := by
        calc
          ‖∑ i : Fin g, (m i : ℂ) * u i‖
              ≤ ∑ i : Fin g, ‖(m i : ℂ) * u i‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin g, |(m i : ℝ)| * ‖u‖ := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [norm_mul, Complex.norm_intCast]
                exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (abs_nonneg _)
          _ = (∑ i : Fin g, |(m i : ℝ)|) * ‖u‖ := (Finset.sum_mul _ _ _).symm
      calc
        2 * Real.pi * ‖∑ i : Fin g, (m i : ℂ) * u i‖
            ≤ 2 * Real.pi * ((∑ i : Fin g, |(m i : ℝ)|) * ‖u‖) :=
              mul_le_mul_of_nonneg_left hsum_norm (by positivity)
        _ = (2 * Real.pi * ∑ i : Fin g, |(m i : ℝ)|) * ‖u‖ := by ring
    have hw_le_S : ‖w‖ ≤ S := by
      calc
        ‖w‖ ≤ S * ‖u‖ := hw_le
        _ ≤ S * 1 := mul_le_mul_of_nonneg_left hu hS_nn
        _ = S := mul_one _
    have hexp_bound : ‖Complex.exp w - 1‖ ≤ Real.exp (2 * S) * ‖u‖ := by
      have h1 := norm_cexp_sub_one_le w
      have h2 : S ≤ Real.exp S := le_trans (by linarith) (Real.add_one_le_exp S)
      have h3 : Real.exp ‖w‖ ≤ Real.exp S := Real.exp_le_exp.mpr hw_le_S
      calc
        ‖Complex.exp w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := h1
        _ ≤ (S * ‖u‖) * Real.exp S :=
              mul_le_mul hw_le h3 (Real.exp_nonneg _) (mul_nonneg hS_nn (norm_nonneg _))
        _ = (S * Real.exp S) * ‖u‖ := by ring
        _ ≤ (Real.exp S * Real.exp S) * ‖u‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right h2 (Real.exp_nonneg _)) (norm_nonneg _)
        _ = Real.exp (2 * S) * ‖u‖ := by rw [← Real.exp_add, two_mul]
    -- Compare `exp(-π mᵀ T m + 2 S)` with `‖thetaTerm 0 0 T v_m m‖ ≤ maj m` where `‖v_m‖ ≤ 2`
    let vm : Fin g → ℂ := fun i => Complex.I * (if 0 ≤ m i then (-2 : ℂ) else (2 : ℂ))
    have hvm_norm : ‖vm‖ ≤ 2 := by
      rw [pi_norm_le_iff_of_nonneg (by norm_num)]
      intro i
      dsimp only [vm]
      by_cases hmi : 0 ≤ m i <;> simp [hmi]
    have hvm_term : Real.exp (-Real.pi * quadFormR T (fun i => (m i : ℝ))) * Real.exp (2 * S) =
        ‖thetaTerm (fun _ => false) (fun _ => false) T vm m‖ := by
      rw [← Real.exp_add]
      unfold thetaTerm
      rw [Complex.norm_exp]
      congr 1
      have hq : quadFormC T (fun i => ((m i : ℂ) + (halfVal false : ℂ))) =
          (quadFormR T (fun i => (m i : ℝ)) : ℂ) := by
        have : (fun i : Fin g => ((m i : ℂ) + (halfVal false : ℂ))) =
            fun i : Fin g => (((m i : ℝ) : ℂ)) := by
          ext i; simp [halfVal]
        rw [this, quadFormC_ofReal]
      rw [hq]
      have hsum_vm : ∑ i : Fin g, (m i : ℝ) * (vm i).im = -2 * ∑ i : Fin g, |(m i : ℝ)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [vm]
        by_cases hmi : 0 ≤ m i
        · have hmiR : (0 : ℝ) ≤ (m i : ℝ) := by exact_mod_cast hmi
          simp [hmi, abs_of_nonneg hmiR]; ring
        · have hmiR : (m i : ℝ) ≤ 0 := by
            have : m i ≤ 0 := by omega
            exact_mod_cast this
          simp [hmi, abs_of_nonpos hmiR]; ring
      simp only [halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero,
        Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.neg_re, Complex.neg_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        Complex.re_ofNat, Complex.im_ofNat, Complex.re_sum, Complex.im_sum,
        Complex.intCast_re, Complex.intCast_im, zero_mul, mul_zero, sub_zero, mul_one]
      dsimp only [S]
      rw [hsum_vm]
      ring
    calc
      ‖thetaTerm (fun _ => false) (fun _ => false) T 0 m‖ * ‖Complex.exp w - 1‖
          ≤ Real.exp (-Real.pi * quadFormR T (fun i => (m i : ℝ))) * (Real.exp (2 * S) * ‖u‖) := by
            rw [h0_norm]
            exact mul_le_mul_of_nonneg_left hexp_bound (Real.exp_nonneg _)
      _ = (Real.exp (-Real.pi * quadFormR T (fun i => (m i : ℝ))) * Real.exp (2 * S)) * ‖u‖ := by
            ring
      _ = ‖thetaTerm (fun _ => false) (fun _ => false) T vm m‖ * ‖u‖ := by rw [hvm_term]
      _ ≤ maj m * ‖u‖ := mul_le_mul_of_nonneg_right (hmaj_le vm hvm_norm m) (norm_nonneg _)
  calc
    ‖∑' m : Fin g → ℤ,
        (thetaTerm (fun _ => false) (fun _ => false) T u m -
         thetaTerm (fun _ => false) (fun _ => false) T 0 m)‖
        ≤ ∑' m : Fin g → ℤ,
            ‖thetaTerm (fun _ => false) (fun _ => false) T u m -
             thetaTerm (fun _ => false) (fun _ => false) T 0 m‖ :=
          norm_tsum_le_tsum_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
            (hmaj_sum.mul_right ‖u‖))
    _ ≤ ∑' m : Fin g → ℤ, (maj m * ‖u‖) :=
          Summable.tsum_le_tsum hterm_le
            (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le (hmaj_sum.mul_right ‖u‖))
            (hmaj_sum.mul_right ‖u‖)
    _ = (∑' m : Fin g → ℤ, maj m) * ‖u‖ := tsum_mul_right

/-!
## Section 4: Canonical Disk Indexing, Reflection `σ_n`, and `doubleScaledDomain`
-/

/-- Canonical `k`-th active disk index (`0 ≤ k < A.card - 1`) in `A`. -/
def sfaActiveIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) : Fin n :=
  A.orderEmbOfFin rfl ⟨k.1, by omega⟩

/-- Canonical reference disk index (the largest element of `A`). -/
def sfaRefIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) : Fin n :=
  A.orderEmbOfFin rfl ⟨A.card - 1, by omega⟩

lemma sfaActiveIdx_mem {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    sfaActiveIdx A hcard k ∈ A :=
  A.orderEmbOfFin_mem rfl ⟨k.1, by omega⟩

lemma sfaRefIdx_mem {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    sfaRefIdx A hcard ∈ A :=
  A.orderEmbOfFin_mem rfl ⟨A.card - 1, by omega⟩

lemma sfaActiveIdx_ne_sfaRefIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    sfaActiveIdx A hcard k ≠ sfaRefIdx A hcard := by
  intro heq
  have hfin := (A.orderEmbOfFin rfl).injective heq
  have hval := congr_arg Fin.val hfin
  dsimp only at hval
  omega

lemma mem_A_iff_refIdx_or_activeIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) (j : Fin n) :
    j ∈ A ↔ j = sfaRefIdx A hcard ∨ ∃ k : Fin (A.card - 1), j = sfaActiveIdx A hcard k := by
  constructor
  · intro hj
    have hrange := A.range_orderEmbOfFin rfl
    have hj' : j ∈ Set.range (A.orderEmbOfFin rfl) := by rw [hrange]; exact hj
    obtain ⟨idx, hidx⟩ := hj'
    by_cases hlast : idx.1 = A.card - 1
    · left
      rw [← hidx]
      unfold sfaRefIdx
      congr 1
      exact Fin.ext hlast
    · right
      refine ⟨⟨idx.1, by omega⟩, ?_⟩
      rw [← hidx]
      rfl
  · rintro (rfl | ⟨k, rfl⟩)
    · exact sfaRefIdx_mem A hcard
    · exact sfaActiveIdx_mem A hcard k

/-- Antiholomorphic inversion `σ_n` across the reference boundary circle `∂D_{sfaRefIdx}`. -/
noncomputable def σ_n {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z : ℂ) : ℂ :=
  D.center (sfaRefIdx A hcard) +
    ((D.radius (sfaRefIdx A hcard) : ℂ) ^ 2) / starRingEnd ℂ (z - D.center (sfaRefIdx A hcard))

lemma σ_n_sub_center {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z : ℂ) :
    σ_n D A hcard z - D.center (sfaRefIdx A hcard) =
      ((D.radius (sfaRefIdx A hcard) : ℂ) ^ 2) / starRingEnd ℂ (z - D.center (sfaRefIdx A hcard)) := by
  simp [σ_n]

lemma σ_n_ne_refCenter {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {z : ℂ} (hz : z ≠ D.center (sfaRefIdx A hcard)) :
    σ_n D A hcard z ≠ D.center (sfaRefIdx A hcard) := by
  rw [← sub_ne_zero, σ_n_sub_center]
  refine div_ne_zero (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne')) ?_
  intro h0
  exact sub_ne_zero.mpr hz ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp h0)

lemma σ_n_involutive {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {z : ℂ} (hz : z ≠ D.center (sfaRefIdx A hcard)) :
    σ_n D A hcard (σ_n D A hcard z) = z := by
  have hr : (D.radius (sfaRefIdx A hcard) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne'
  have hsub : z - D.center (sfaRefIdx A hcard) ≠ 0 := sub_ne_zero.mpr hz
  rw [σ_n, σ_n_sub_center, map_div₀, map_pow, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  field_simp [hr, hsub]
  ring

lemma σ_n_radialPoint_ref {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (θ : ℝ) :
    σ_n D A hcard (radialPoint D (sfaRefIdx A hcard) θ 0) = radialPoint D (sfaRefIdx A hcard) θ 0 := by
  have hr : (D.radius (sfaRefIdx A hcard) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne'
  unfold σ_n radialPoint
  simp only [add_zero, add_sub_cancel_left, map_mul, Complex.conj_ofReal, ← Complex.exp_conj,
    Complex.conj_I]
  have harg : (θ : ℂ) * -Complex.I = -((θ : ℂ) * Complex.I) := by ring
  rw [harg, Complex.exp_neg]
  have hexp : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  field_simp [hr, hexp]

lemma dist_σ_n_refCenter {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z : ℂ) :
    dist (σ_n D A hcard z) (D.center (sfaRefIdx A hcard)) =
      D.radius (sfaRefIdx A hcard) ^ 2 / dist z (D.center (sfaRefIdx A hcard)) := by
  rw [dist_eq_norm, σ_n_sub_center, norm_div, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (D.radius_pos _).le, Complex.norm_conj, ← dist_eq_norm]

lemma continuousOn_σ_n {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    ContinuousOn (σ_n D A hcard) {D.center (sfaRefIdx A hcard)}ᶜ := by
  intro z hz
  have hne : starRingEnd ℂ (z - D.center (sfaRefIdx A hcard)) ≠ 0 := by
    intro h0
    exact hz ((sub_eq_zero.mp ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp h0)))
  refine ContinuousAt.continuousWithinAt ?_
  unfold σ_n
  refine continuousAt_const.add (continuousAt_const.div ?_ hne)
  exact Complex.continuous_conj.continuousAt.comp (continuousAt_id.sub continuousAt_const)

lemma tendsto_σ_n_cocompact {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    Tendsto (σ_n D A hcard) (cocompact ℂ) (𝓝 (D.center (sfaRefIdx A hcard))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let z_n := D.center (sfaRefIdx A hcard)
  let r_n := D.radius (sfaRefIdx A hcard)
  filter_upwards [eventually_norm_ge_cocompact (‖z_n‖ + r_n ^ 2 / ε + 1)] with z hz
  have hd_gt : r_n ^ 2 / ε < dist z z_n := by
    have htri : ‖z‖ - ‖z_n‖ ≤ dist z z_n := by
      rw [dist_eq_norm]; linarith [norm_sub_norm_le z z_n]
    linarith
  have hd_pos : 0 < dist z z_n := lt_of_le_of_lt (by positivity) hd_gt
  have hne : z ≠ z_n := dist_pos.mp hd_pos
  rw [dist_σ_n_refCenter D A hcard z]
  exact (div_lt_iff₀ hd_pos).mpr (by
    have h1 := (div_lt_iff₀ hε).mp hd_gt
    linarith)

/-- Antiholomorphic reflection preserves holomorphicity: if `f` is complex-differentiable at
`σ_n z` (`z ≠ z_n`), then `u ↦ conj(f (σ_n u))` is complex-differentiable at `z`. -/
lemma differentiableAt_conj_comp_σ_n {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {f : ℂ → ℂ} {z : ℂ}
    (hz : z ≠ D.center (sfaRefIdx A hcard))
    (hf : DifferentiableAt ℂ f (σ_n D A hcard z)) :
    DifferentiableAt ℂ (fun u : ℂ => starRingEnd ℂ (f (σ_n D A hcard u))) z := by
  let z_n := D.center (sfaRefIdx A hcard)
  let r_n := D.radius (sfaRefIdx A hcard)
  let g : ℂ → ℂ := fun s => starRingEnd ℂ (f (starRingEnd ℂ s))
  let h : ℂ → ℂ := fun u => starRingEnd ℂ z_n + ((r_n : ℂ) ^ 2) / (u - z_n)
  have hcomp : (fun u : ℂ => starRingEnd ℂ (f (σ_n D A hcard u))) = g ∘ h := by
    ext u
    dsimp only [Function.comp_apply, g, h, σ_n, z_n, r_n]
    congr 2
    simp only [map_add, map_div₀, map_pow, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  rw [hcomp]
  have hh : DifferentiableAt ℂ h z := by
    dsimp only [h]
    exact (differentiableAt_const _).add
      ((differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
        (sub_ne_zero.mpr hz))
  have hhz : starRingEnd ℂ (h z) = σ_n D A hcard z := by
    dsimp only [h, σ_n, z_n, r_n]
    simp only [map_add, map_div₀, map_pow, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hg : DifferentiableAt ℂ g (h z) := by
    have hfd : HasDerivAt f (deriv f (starRingEnd ℂ (h z))) (starRingEnd ℂ (h z)) :=
      (hhz.symm ▸ hf).hasDerivAt
    have hslope := hasDerivAt_iff_tendsto_slope.mp hfd
    have hg_deriv : HasDerivAt g (starRingEnd ℂ (deriv f (starRingEnd ℂ (h z)))) (h z) := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hconj_tend : Tendsto (starRingEnd ℂ) (𝓝[≠] (h z)) (𝓝[≠] (starRingEnd ℂ (h z))) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (Complex.continuous_conj.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        exact fun heq => hs ((starRingEnd ℂ).injective heq)
      have h1 := Complex.continuous_conj.continuousAt.tendsto.comp (hslope.comp hconj_tend)
      refine h1.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s _
      dsimp only [Function.comp_apply, g, slope]
      simp only [smul_eq_mul, vsub_eq_sub, map_mul, map_inv₀, map_sub,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
    exact hg_deriv.differentiableAt
  exact hg.comp z hh

/-- Enlarged open fundamental neighborhood of the Schottky double at scale `lam > 1`:
`doubleScaledDomain D A hcard lam = Ω_λ ∪ σ_n(Ω_λ) ∪ {z_n}`. -/
def doubleScaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (lam : ℝ) : Set ℂ :=
  scaledDomain D A lam ∪ (σ_n D A hcard '' scaledDomain D A lam) ∪ {D.center (sfaRefIdx A hcard)}

lemma scaledDomain_subset_doubleScaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (lam : ℝ) :
    scaledDomain D A lam ⊆ doubleScaledDomain D A hcard lam :=
  Set.subset_union_left.trans Set.subset_union_left

lemma σ_n_mem_doubleScaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam : ℝ} {z : ℂ} (hz : z ∈ scaledDomain D A lam) :
    σ_n D A hcard z ∈ doubleScaledDomain D A hcard lam :=
  Or.inl (Or.inr ⟨z, hz, rfl⟩)

lemma refCenter_mem_doubleScaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (lam : ℝ) :
    D.center (sfaRefIdx A hcard) ∈ doubleScaledDomain D A hcard lam :=
  Or.inr rfl

lemma radialPoint_mem_doubleScaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam : ℝ} (hlam1 : 1 < lam) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    radialPoint D j θ 0 ∈ doubleScaledDomain D A hcard lam :=
  scaledDomain_subset_doubleScaledDomain D A hcard lam (radialPoint_mem_scaledDomain D A hlam1 hj θ)

lemma scaledDomain_mono {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hle : lam₁ ≤ lam₂) :
    scaledDomain D A lam₁ ⊆ scaledDomain D A lam₂ := by
  intro z hz
  simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz ⊢
  intro j hj
  have hdiv : D.radius j / lam₂ ≤ D.radius j / lam₁ :=
    div_le_div_of_nonneg_left (D.radius_pos j).le hlam₁ hle
  exact lt_of_le_of_lt hdiv (hz j hj)

lemma doubleScaledDomain_mono {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam₁ lam₂ : ℝ} (hlam₁ : 0 < lam₁) (hle : lam₁ ≤ lam₂) :
    doubleScaledDomain D A hcard lam₁ ⊆ doubleScaledDomain D A hcard lam₂ := by
  have hsub := scaledDomain_mono D A hlam₁ hle
  rintro z ((hz | ⟨w, hw, rfl⟩) | rfl)
  · exact Or.inl (Or.inl (hsub hz))
  · exact Or.inl (Or.inr ⟨w, hsub hw, rfl⟩)
  · exact Or.inr rfl

lemma ne_refCenter_of_mem_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam : ℝ} (hlam_pos : 0 < lam) {z : ℂ}
    (hz : z ∈ scaledDomain D A lam) :
    z ≠ D.center (sfaRefIdx A hcard) := by
  intro heq
  subst heq
  simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
  have h := hz (sfaRefIdx A hcard) (sfaRefIdx_mem A hcard)
  rw [dist_self] at h
  linarith [div_pos (D.radius_pos (sfaRefIdx A hcard)) hlam_pos]

/-- Helper: exterior of a sufficiently large ball around `z_n` lies inside `scaledDomain D A lam`. -/
lemma exists_outer_ball_subset_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam : ℝ} (hlam1 : 1 < lam) :
    ∃ R > 0, ∀ z : ℂ, R < dist z (D.center (sfaRefIdx A hcard)) → z ∈ scaledDomain D A lam := by
  let z_n := D.center (sfaRefIdx A hcard)
  let R : ℝ := 1 + ∑ j ∈ A, (dist (D.center j) z_n + D.radius j)
  have hR_pos : 0 < R := by
    have hnn : 0 ≤ ∑ j ∈ A, (dist (D.center j) z_n + D.radius j) :=
      Finset.sum_nonneg fun j _ => add_nonneg dist_nonneg (D.radius_pos j).le
    linarith
  refine ⟨R, hR_pos, fun z hz => ?_⟩
  simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq]
  intro j hj
  have hle : dist (D.center j) z_n + D.radius j ≤ ∑ i ∈ A, (dist (D.center i) z_n + D.radius i) :=
    Finset.single_le_sum (f := fun i => dist (D.center i) z_n + D.radius i)
      (fun i _ => add_nonneg dist_nonneg (D.radius_pos i).le) hj
  have htri : dist z z_n ≤ dist z (D.center j) + dist (D.center j) z_n := dist_triangle _ _ _
  have hdiv : D.radius j / lam < D.radius j := div_lt_self (D.radius_pos j) hlam1
  dsimp only [R, z_n] at hz hle htri
  linarith

/-- `doubleScaledDomain D A hcard lam` is open for every `1 < lam`. -/
theorem isOpen_doubleScaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam : ℝ} (hlam1 : 1 < lam) :
    IsOpen (doubleScaledDomain D A hcard lam) := by
  have hlam_pos : 0 < lam := by linarith
  let z_n := D.center (sfaRefIdx A hcard)
  let r_n := D.radius (sfaRefIdx A hcard)
  rw [isOpen_iff_mem_nhds]
  rintro u ((hu | ⟨w, hw, rfl⟩) | rfl)
  · exact Filter.mem_of_superset ((isOpen_scaledDomain D A lam).mem_nhds hu)
      (scaledDomain_subset_doubleScaledDomain D A hcard lam)
  · have hw_ne : w ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hw
    have hu_ne : σ_n D A hcard w ≠ z_n := σ_n_ne_refCenter D A hcard hw_ne
    have hcont : ContinuousAt (σ_n D A hcard) (σ_n D A hcard w) :=
      (continuousOn_σ_n D A hcard).continuousAt (isOpen_ne.mem_nhds hu_ne)
    have hpre : (σ_n D A hcard) ⁻¹' scaledDomain D A lam ∈ 𝓝 (σ_n D A hcard w) := by
      have hmem : σ_n D A hcard (σ_n D A hcard w) ∈ scaledDomain D A lam := by
        rw [σ_n_involutive D A hcard hw_ne]; exact hw
      exact hcont.preimage_mem_nhds ((isOpen_scaledDomain D A lam).mem_nhds hmem)
    filter_upwards [hpre, isOpen_ne.mem_nhds hu_ne] with y hy hy_ne
    have hy_eq : σ_n D A hcard (σ_n D A hcard y) = y := σ_n_involutive D A hcard hy_ne
    exact Or.inl (Or.inr ⟨σ_n D A hcard y, hy, hy_eq⟩)
  · obtain ⟨R, hR_pos, hR⟩ := exists_outer_ball_subset_scaledDomain D A hcard hlam1
    have hball_pos : 0 < r_n ^ 2 / R := div_pos (sq_pos_of_pos (D.radius_pos _)) hR_pos
    refine Filter.mem_of_superset (Metric.ball_mem_nhds z_n hball_pos) fun y hy => ?_
    by_cases hyz : y = z_n
    · exact Or.inr hyz
    · have hd_pos : 0 < dist y z_n := dist_pos.mpr hyz
      have hd_lt : dist y z_n < r_n ^ 2 / R := Metric.mem_ball.mp hy
      have hsig_gt : R < dist (σ_n D A hcard y) z_n := by
        rw [dist_σ_n_refCenter D A hcard y]
        exact (lt_div_iff₀ hd_pos).mpr (by
          have h1 := (lt_div_iff₀ hR_pos).mp hd_lt
          linarith)
      exact Or.inl (Or.inr ⟨σ_n D A hcard y, hR _ hsig_gt, σ_n_involutive D A hcard hyz⟩)

/-- `doubleScaledDomain D A hcard lam` is connected for every `1 < lam`. -/
theorem isConnected_doubleScaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam : ℝ} (hlam1 : 1 < lam) :
    IsConnected (doubleScaledDomain D A hcard lam) := by
  have hlam_pos : 0 < lam := by linarith
  have hconn1 : IsConnected (scaledDomain D A lam) := isConnected_scaledDomain D A hlam1.le
  have hsub_compl : scaledDomain D A lam ⊆ {D.center (sfaRefIdx A hcard)}ᶜ := fun z hz =>
    ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hz
  have hconn2 : IsConnected (σ_n D A hcard '' scaledDomain D A lam) :=
    hconn1.image _ ((continuousOn_σ_n D A hcard).mono hsub_compl)
  let ζ₀ : ℂ := radialPoint D (sfaRefIdx A hcard) 0 0
  have hζ₀_1 : ζ₀ ∈ scaledDomain D A lam :=
    radialPoint_mem_scaledDomain D A hlam1 (sfaRefIdx_mem A hcard) 0
  have hζ₀_2 : ζ₀ ∈ σ_n D A hcard '' scaledDomain D A lam :=
    ⟨ζ₀, hζ₀_1, σ_n_radialPoint_ref D A hcard 0⟩
  have hconn12 : IsPreconnected (scaledDomain D A lam ∪ (σ_n D A hcard '' scaledDomain D A lam)) :=
    hconn1.isPreconnected.union' ⟨ζ₀, hζ₀_1, hζ₀_2⟩ hconn2.isPreconnected
  have hzn_cl : D.center (sfaRefIdx A hcard) ∈
      closure (scaledDomain D A lam ∪ (σ_n D A hcard '' scaledDomain D A lam)) := by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨R, hR_pos, hR⟩ := exists_outer_ball_subset_scaledDomain D A hcard hlam1
    let r_n := D.radius (sfaRefIdx A hcard)
    let δ : ℝ := min (ε / 2) (r_n ^ 2 / (2 * R))
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (div_pos (sq_pos_of_pos (D.radius_pos _)) (by linarith))
    let y : ℂ := D.center (sfaRefIdx A hcard) + (δ : ℂ)
    have hyd : dist y (D.center (sfaRefIdx A hcard)) = δ := by
      rw [dist_eq_norm]
      simp [y, Complex.norm_real, Real.norm_of_nonneg hδ_pos.le]
    have hy_ne : y ≠ D.center (sfaRefIdx A hcard) := dist_pos.mp (hyd ▸ hδ_pos)
    have hsig_gt : R < dist (σ_n D A hcard y) (D.center (sfaRefIdx A hcard)) := by
      rw [dist_σ_n_refCenter D A hcard y, hyd]
      rw [lt_div_iff₀ hδ_pos]
      have hle : δ ≤ r_n ^ 2 / (2 * R) := min_le_right _ _
      have h1 : R * δ ≤ R * (r_n ^ 2 / (2 * R)) := mul_le_mul_of_nonneg_left hle hR_pos.le
      have h2 : R * (r_n ^ 2 / (2 * R)) = r_n ^ 2 / 2 := by field_simp [hR_pos.ne']
      nlinarith [sq_pos_of_pos (D.radius_pos (sfaRefIdx A hcard))]
    refine ⟨y, Or.inr ⟨σ_n D A hcard y, hR _ hsig_gt, σ_n_involutive D A hcard hy_ne⟩, ?_⟩
    rw [dist_comm, hyd]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
  refine ⟨⟨ζ₀, Or.inl (Or.inl hζ₀_1)⟩, ?_⟩
  refine hconn12.subset_closure Set.subset_union_left ?_
  rintro z (hz | rfl)
  · exact subset_closure hz
  · exact hzn_cl

/-- Strictly interior points of the fundamental domain at scale `lam > 1`:
points in `Ω_ext(lam) ∪ σ_n(Ω_ext(lam)) ∪ {z_n}` where no nontrivial Schottky translate `γ(w)`
can enter `doubleScaledDomain D A hcard lam`. -/
def IsInteriorAtScale {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (lam : ℝ) (w : ℂ) : Prop :=
  (∀ j ∈ A, lam * D.radius j < dist w (D.center j)) ∨
  (w ≠ D.center (sfaRefIdx A hcard) ∧ ∀ j ∈ A, lam * D.radius j < dist (σ_n D A hcard w) (D.center j)) ∨
  w = D.center (sfaRefIdx A hcard)

lemma IsInteriorAtScale.of_compl {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {lam : ℝ} {w : ℂ}
    (hw : ∀ j ∈ A, lam * D.radius j < dist w (D.center j)) :
    IsInteriorAtScale D A hcard lam w :=
  Or.inl hw

lemma IsInteriorAtScale.σ_n_of_compl {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {lam : ℝ} (hlam1 : 1 < lam) {w : ℂ}
    (hw : ∀ j ∈ A, lam * D.radius j < dist w (D.center j)) :
    IsInteriorAtScale D A hcard lam (σ_n D A hcard w) := by
  have hw_ne : w ≠ D.center (sfaRefIdx A hcard) := by
    intro heq
    have h := hw (sfaRefIdx A hcard) (sfaRefIdx_mem A hcard)
    rw [heq, dist_self] at h
    nlinarith [D.radius_pos (sfaRefIdx A hcard)]
  refine Or.inr (Or.inl ⟨σ_n_ne_refCenter D A hcard hw_ne, ?_⟩)
  rw [σ_n_involutive D A hcard hw_ne]
  exact hw

lemma IsInteriorAtScale.refCenter {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (lam : ℝ) :
    IsInteriorAtScale D A hcard lam (D.center (sfaRefIdx A hcard)) :=
  Or.inr (Or.inr rfl)

lemma IsInteriorAtScale.mem_doubleScaledDomain {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {lam : ℝ} (hlam1 : 1 < lam) {w : ℂ}
    (hw : IsInteriorAtScale D A hcard lam w) :
    w ∈ doubleScaledDomain D A hcard lam := by
  have hmem_scaled : ∀ u : ℂ, (∀ j ∈ A, lam * D.radius j < dist u (D.center j)) →
      u ∈ scaledDomain D A lam := by
    intro u hu
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq]
    intro j hj
    have h1 : D.radius j / lam < D.radius j := div_lt_self (D.radius_pos j) hlam1
    have h2 : D.radius j < lam * D.radius j := by nlinarith [D.radius_pos j]
    linarith [hu j hj]
  rcases hw with hw | ⟨hw_ne, hw⟩ | rfl
  · exact scaledDomain_subset_doubleScaledDomain D A hcard lam (hmem_scaled w hw)
  · exact Or.inl (Or.inr ⟨σ_n D A hcard w, hmem_scaled _ hw, σ_n_involutive D A hcard hw_ne⟩)
  · exact refCenter_mem_doubleScaledDomain D A hcard lam

/-!
## Section 5: Abstract Schottky-Double Interface `SchottkyFayData`, `h0_vanishing_automorphic`,
and All Six Concrete Kernel Identifications
-/

/-- Abstract Schottky-double data for a circle domain `(D, A)` of genus `g = A.card - 1 ≥ 1`
(`2 ≤ A.card`): generators/cocycles on the active boundary circles `∂D_k`, positive-definite
period matrix `T`, Abel map `abel_inf` from `∞`, and Klein/Schottky prime form `(omega, omega_inf)`.
Notice that NO Schwarz symmetry of `omega` is assumed: all six Szegő/Garabedian kernel
identifications follow unconditionally from `h0_vanishing_disk_double`! -/
structure SchottkyFayData {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) where
  /-- Maximal scaling factor `lam₀ > 1` separating all disks. -/
  lam₀ : ℝ
  hlam₀_1 : 1 < lam₀
  hlam₀_sep : ∀ i j : Fin n, i ≠ j →
    lam₀ * (D.radius i + D.radius j) < dist (D.center i) (D.center j)
  /-- Schottky generators `θ_k` and automorphy cocycles `χ_k` on active boundary circles `∂D_k`. -/
  θ_map : Fin (A.card - 1) → ℂ → ℂ
  χ_map : Fin (A.card - 1) → ℂ → ℂ
  hθ_bdry : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
    θ_map k (radialPoint D (sfaActiveIdx A hcard k) θ 0) =
      σ_n D A hcard (radialPoint D (sfaActiveIdx A hcard k) θ 0)
  hχ_bdry : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
    χ_map k (radialPoint D (sfaActiveIdx A hcard k) θ 0) =
      (D.radius (sfaRefIdx A hcard) : ℂ) /
        (Complex.exp ((θ : ℂ) * Complex.I) *
          starRingEnd ℂ (radialPoint D (sfaActiveIdx A hcard k) θ 0 - D.center (sfaRefIdx A hcard)))
  /-- Symmetric positive-definite period matrix `T` (`i T` is the Riemann period matrix). -/
  T : Matrix (Fin (A.card - 1)) (Fin (A.card - 1)) ℝ
  hT : T.PosDef
  /-- Abel map from `∞`: `abel_inf z = ∫_∞^z v` (locally holomorphic up to `ℤ^g`). -/
  abel_inf : ℂ → (Fin (A.card - 1) → ℂ)
  habel_inf_loc : ∀ z₀ ∈ doubleScaledDomain D A hcard lam₀,
    ∃ V ∈ 𝓝 z₀, ∃ A_loc : ℂ → (Fin (A.card - 1) → ℂ),
      DifferentiableOn ℂ A_loc V ∧
      ∀ z ∈ V, ∀ j : Fin (A.card - 1), ∃ m : ℤ, abel_inf z j - A_loc z j = (m : ℂ)
  habel_inf_shift : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
    let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
    ∀ j : Fin (A.card - 1), ∃ m : ℤ,
      abel_inf (θ_map k ζ) j - (abel_inf ζ j - Complex.I * (T k j : ℂ)) = (m : ℂ)
  habel_inf_decay : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖abel_inf z‖ ≤ C / ‖z‖
  /-- Schottky prime form `ω(z, w)` and its `∞`-normalization `ω_∞(z) = lim_{p→∞} ω(p, z) / p`. -/
  omega : ℂ → ℂ → ℂ
  omega_inf : ℂ → ℂ
  homega_diff : ∀ w ∈ doubleScaledDomain D A hcard lam₀,
    DifferentiableOn ℂ (fun z => omega z w) (doubleScaledDomain D A hcard lam₀)
  homega_inf_diff : DifferentiableOn ℂ omega_inf (doubleScaledDomain D A hcard lam₀)
  homega_skew : ∀ z ∈ doubleScaledDomain D A hcard lam₀,
    ∀ w ∈ doubleScaledDomain D A hcard lam₀, omega w z = -omega z w
  homega_deriv : ∀ w ∈ doubleScaledDomain D A hcard lam₀,
    HasDerivAt (fun z => omega z w) 1 w
  homega_ne_zero : ∀ {lam : ℝ}, 1 < lam → lam ≤ lam₀ →
    ∀ w, IsInteriorAtScale D A hcard lam w →
    ∀ z ∈ doubleScaledDomain D A hcard lam, z ≠ w → omega z w ≠ 0
  homega_inf_ne_zero : ∀ z ∈ doubleScaledDomain D A hcard lam₀, omega_inf z ≠ 0
  homega_shift : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
    let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
    ∀ w ∈ doubleScaledDomain D A hcard lam₀,
      omega (θ_map k ζ) w =
        χ_map k ζ *
          Complex.exp ((Real.pi : ℂ) * (T k k : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * (abel_inf ζ k - abel_inf w k)) *
          omega ζ w
  homega_inf_shift : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
    let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
    omega_inf (θ_map k ζ) =
      χ_map k ζ *
        Complex.exp ((Real.pi : ℂ) * (T k k : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * abel_inf ζ k) *
        omega_inf ζ
  homega_asymptotic : ∀ w ∈ doubleScaledDomain D A hcard lam₀,
    Tendsto (fun z : ℂ => omega z w / z) (cocompact ℂ) (𝓝 (omega_inf w))
  homega_inf_asymptotic : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖omega_inf z - 1‖ ≤ C / ‖z‖

namespace SchottkyFayData

variable {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)} {hcard : 2 ≤ A.card}

/-- Zero-characteristic Riemann theta function associated to `data`. -/
noncomputable def theta (data : SchottkyFayData D A hcard) (u : Fin (A.card - 1) → ℂ) : ℂ :=
  thetaZero data.T u

/-- Relative Abel map `abel w z = ∫_w^z v = abel_inf z - abel_inf w`. -/
noncomputable def abel (data : SchottkyFayData D A hcard) (w z : ℂ) : Fin (A.card - 1) → ℂ :=
  fun k => data.abel_inf z k - data.abel_inf w k

/-- Schottky Szegő–Garabedian kernel `S_Sch(z, w) = Θ(∫_w^z v) / (Θ(0) ω(z, w))`. -/
noncomputable def S_Sch (data : SchottkyFayData D A hcard) (z w : ℂ) : ℂ :=
  data.theta (data.abel w z) / (data.theta 0 * data.omega z w)

/-- Schottky `∞`-normalized kernel `q_Sch(z) = Θ(∫_∞^z v) / (Θ(0) ω_∞(z))`. -/
noncomputable def q_Sch (data : SchottkyFayData D A hcard) (z : ℂ) : ℂ :=
  data.theta (data.abel_inf z) / (data.theta 0 * data.omega_inf z)

lemma theta_zero_ne_zero (data : SchottkyFayData D A hcard) : data.theta 0 ≠ 0 :=
  thetaZero_zero_ne_zero data.hT

lemma omega_self (data : SchottkyFayData D A hcard) {w : ℂ}
    (hw : w ∈ doubleScaledDomain D A hcard data.lam₀) :
    data.omega w w = 0 := by
  have h := data.homega_skew w hw w hw
  linear_combination h / 2

lemma S_Sch_skew (data : SchottkyFayData D A hcard) {z w : ℂ}
    (hz : z ∈ doubleScaledDomain D A hcard data.lam₀)
    (hw : w ∈ doubleScaledDomain D A hcard data.lam₀) :
    data.S_Sch w z = -data.S_Sch z w := by
  unfold S_Sch theta
  have hab : data.abel z w = -data.abel w z := by
    ext k; simp [abel]
  rw [hab, thetaZero_neg, data.homega_skew z hz w hw]
  ring

/-- `z ↦ Θ(c + abel_inf z)` is holomorphic on `doubleScaledDomain D A hcard data.lam₀` for any
constant shift `c : Fin g → ℂ`. -/
lemma differentiableOn_theta_add_abel_inf (data : SchottkyFayData D A hcard)
    (c : Fin (A.card - 1) → ℂ) :
    DifferentiableOn ℂ (fun z : ℂ => data.theta (fun k => c k + data.abel_inf z k))
      (doubleScaledDomain D A hcard data.lam₀) := by
  intro z₀ hz₀
  obtain ⟨V, hV_nhds, A_loc, hA_diff, hA_int⟩ := data.habel_inf_loc z₀ hz₀
  obtain ⟨U, hU_sub, hU_open, hz₀_U⟩ := _root_.mem_nhds_iff.mp hV_nhds
  have hF_diff : DifferentiableOn ℂ (fun z : ℂ => fun k => c k + A_loc z k) U := by
    intro z hz
    have hAz : DifferentiableAt ℂ A_loc z := (hA_diff.mono hU_sub).differentiableAt (hU_open.mem_nhds hz)
    refine (differentiableAt_pi.mpr fun k => ?_).differentiableWithinAt
    exact (differentiableAt_const (c k)).add ((differentiableAt_pi.mp hAz) k)
  have hcomp_diff : DifferentiableOn ℂ
      (fun z : ℂ => data.theta (fun k => c k + A_loc z k)) U :=
    differentiableOn_thetaZero_comp data.hT hU_open hF_diff
  have hev : (fun z : ℂ => data.theta (fun k => c k + data.abel_inf z k)) =ᶠ[𝓝 z₀]
      (fun z : ℂ => data.theta (fun k => c k + A_loc z k)) := by
    filter_upwards [hU_open.mem_nhds hz₀_U] with z hz
    refine thetaZero_eq_of_sub_int data.T fun j => ?_
    obtain ⟨m, hm⟩ := hA_int z (hU_sub hz) j
    exact ⟨m, by linear_combination hm⟩
  exact ((hcomp_diff.differentiableAt (hU_open.mem_nhds hz₀_U)).congr_of_eventuallyEq hev).differentiableWithinAt

/-- Quasi-periodicity of `z ↦ Θ(c + abel_inf z)` across the active boundary circle `∂D_k`. -/
lemma theta_add_abel_inf_shift (data : SchottkyFayData D A hcard)
    (c : Fin (A.card - 1) → ℂ) (k : Fin (A.card - 1)) (θ : ℝ) :
    let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
    data.theta (fun j => c j + data.abel_inf (data.θ_map k ζ) j) =
      Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (c k + data.abel_inf ζ k)) *
        data.theta (fun j => c j + data.abel_inf ζ j) := by
  intro ζ
  have hint : data.theta (fun j => c j + data.abel_inf (data.θ_map k ζ) j) =
      data.theta (fun j => (c j + data.abel_inf ζ j) - Complex.I * (data.T k j : ℂ)) := by
    refine thetaZero_eq_of_sub_int data.T fun j => ?_
    obtain ⟨m, hm⟩ := data.habel_inf_shift k θ j
    exact ⟨m, by dsimp only [ζ]; linear_combination hm⟩
  rw [hint]
  exact thetaZero_shift_b_neg data.hT (fun j => c j + data.abel_inf ζ j) k

/-- General simple-pole subtraction lemma via `dslope`:
if `G` is holomorphic on an open set `U ⊆ doubleScaledDomain D A hcard data.lam₀`, `q ∈ U`,
and `data.omega z q ≠ 0` on `U \ {q}`, then there exists `R : ℂ → ℂ` holomorphic on ALL of `U`
such that `∀ z ∈ U \ {q}, R z = G z / data.omega z q - G q / (z - q)`. -/
lemma exists_holomorphic_sub_simple_pole (data : SchottkyFayData D A hcard)
    {U : Set ℂ} (hU_open : IsOpen U) (hU_sub : U ⊆ doubleScaledDomain D A hcard data.lam₀)
    {q : ℂ} (hq : q ∈ U) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G U)
    (hω_ne : ∀ z ∈ U, z ≠ q → data.omega z q ≠ 0) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R U ∧
      ∀ z ∈ U \ {q}, R z = G z / data.omega z q - G q / (z - q) := by
  have hq_dom : q ∈ doubleScaledDomain D A hcard data.lam₀ := hU_sub hq
  let h : ℂ → ℂ := dslope (fun u => data.omega u q) q
  have hh_diff : DifferentiableOn ℂ h U :=
    (Complex.differentiableOn_dslope (hU_open.mem_nhds hq)).mpr
      ((data.homega_diff q hq_dom).mono hU_sub)
  have hh_q : h q = 1 := by
    dsimp only [h]
    rw [dslope_same, (data.homega_deriv q hq_dom).deriv]
  have hh_ne : ∀ z ∈ U, h z ≠ 0 := by
    intro z hz
    by_cases hzq : z = q
    · rw [hzq, hh_q]; exact one_ne_zero
    · have hsub := sub_smul_dslope (fun u => data.omega u q) q z
      rw [smul_eq_mul, data.omega_self hq_dom, sub_zero] at hsub
      intro h0
      have : data.omega z q = 0 := by rw [← hsub, show dslope (fun u => data.omega u q) q z = h z from rfl, h0, mul_zero]
      exact hω_ne z hz hzq this
  let N : ℂ → ℂ := fun z => G z / h z
  have hN_diff : DifferentiableOn ℂ N U := fun z hz =>
    (hG z hz).div (hh_diff z hz) (hh_ne z hz)
  have hN_q : N q = G q := by simp [N, hh_q]
  let R : ℂ → ℂ := dslope N q
  have hR_diff : DifferentiableOn ℂ R U :=
    (Complex.differentiableOn_dslope (hU_open.mem_nhds hq)).mpr hN_diff
  refine ⟨R, hR_diff, fun z hz => ?_⟩
  have hzq : z ≠ q := hz.2
  have hsub_ne : z - q ≠ 0 := sub_ne_zero.mpr hzq
  have hω_eq : (z - q) * h z = data.omega z q := by
    have h1 := sub_smul_dslope (fun u => data.omega u q) q z
    rw [smul_eq_mul, data.omega_self hq_dom, sub_zero] at h1
    exact h1
  have hR_eq : (z - q) * R z = N z - G q := by
    have h1 := sub_smul_dslope N q z
    rw [smul_eq_mul, hN_q] at h1
    exact h1
  have hh_z_ne : h z ≠ 0 := hh_ne z hz.1
  have hω_z_ne : data.omega z q ≠ 0 := hω_ne z hz.1 hzq
  dsimp only [N] at hR_eq
  rw [← hω_eq]
  have hR_div : R z = (G z / h z - G q) / (z - q) :=
    eq_div_of_mul_eq hsub_ne (by rw [mul_comm]; exact hR_eq)
  rw [hR_div]
  field_simp [hsub_ne, hh_z_ne]

lemma S_Sch_diff (data : SchottkyFayData D A hcard) {lam : ℝ}
    (hlam1 : 1 < lam) (hlam_le : lam ≤ data.lam₀) {w : ℂ}
    (hw : IsInteriorAtScale D A hcard lam w) :
    DifferentiableOn ℂ (fun z => data.S_Sch z w) (doubleScaledDomain D A hcard lam \ {w}) := by
  have hsub : doubleScaledDomain D A hcard lam ⊆ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlam_le
  have hw_dom : w ∈ doubleScaledDomain D A hcard data.lam₀ := hsub (hw.mem_doubleScaledDomain hlam1)
  have hnum : DifferentiableOn ℂ (fun z => data.theta (data.abel w z))
      (doubleScaledDomain D A hcard lam \ {w}) := by
    have h1 : DifferentiableOn ℂ (fun z => data.theta (fun k => -data.abel_inf w k + data.abel_inf z k))
        (doubleScaledDomain D A hcard lam \ {w}) :=
      (data.differentiableOn_theta_add_abel_inf (fun k => -data.abel_inf w k)).mono
        (Set.sdiff_subset.trans hsub)
    refine h1.congr fun z _ => ?_
    congr 1; ext k; simp [abel]; ring
  have hden : DifferentiableOn ℂ (fun z => data.theta 0 * data.omega z w)
      (doubleScaledDomain D A hcard lam \ {w}) :=
    (differentiableOn_const _).fun_mul ((data.homega_diff w hw_dom).mono (Set.sdiff_subset.trans hsub))
  intro z hz
  exact (hnum z hz).div (hden z hz)
    (mul_ne_zero data.theta_zero_ne_zero (data.homega_ne_zero hlam1 hlam_le w hw z hz.1 hz.2))

lemma S_Sch_sub_inv_holomorphic (data : SchottkyFayData D A hcard) {lam : ℝ}
    (hlam1 : 1 < lam) (hlam_le : lam ≤ data.lam₀) {w : ℂ}
    (hw : IsInteriorAtScale D A hcard lam w) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {w}, R z = data.S_Sch z w - (z - w)⁻¹ := by
  have hsub : doubleScaledDomain D A hcard lam ⊆ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlam_le
  let G : ℂ → ℂ := fun z => data.theta (data.abel w z) / data.theta 0
  have hG_diff : DifferentiableOn ℂ G (doubleScaledDomain D A hcard lam) := by
    have h1 := (data.differentiableOn_theta_add_abel_inf (fun k => -data.abel_inf w k)).mono hsub
    have h2 : DifferentiableOn ℂ (fun z => data.theta (data.abel w z))
        (doubleScaledDomain D A hcard lam) :=
      h1.congr fun z _ => by congr 1; ext k; simp [abel]; ring
    exact h2.div_const (data.theta 0)
  have hG_w : G w = 1 := by
    have hab0 : data.abel w w = 0 := by ext k; simp [abel]
    simp [G, hab0, div_self data.theta_zero_ne_zero]
  obtain ⟨R, hR_diff, hR_eq⟩ := data.exists_holomorphic_sub_simple_pole
    (isOpen_doubleScaledDomain D A hcard hlam1) hsub (hw.mem_doubleScaledDomain hlam1)
    hG_diff (fun z hz hzw => data.homega_ne_zero hlam1 hlam_le w hw z hz hzw)
  refine ⟨R, hR_diff, fun z hz => ?_⟩
  rw [hR_eq z hz, hG_w, one_div]
  simp only [S_Sch, G, div_div]

lemma S_Sch_automorphic (data : SchottkyFayData D A hcard) (k : Fin (A.card - 1)) (θ : ℝ)
    {w : ℂ} (hw : w ∈ doubleScaledDomain D A hcard data.lam₀) :
    let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
    data.S_Sch (data.θ_map k ζ) w * data.χ_map k ζ = data.S_Sch ζ w := by
  intro ζ
  unfold S_Sch
  have hnum : data.theta (data.abel w (data.θ_map k ζ)) =
      Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf ζ k - data.abel_inf w k)) *
        data.theta (data.abel w ζ) := by
    have h1 := data.theta_add_abel_inf_shift (fun j => -data.abel_inf w j) k θ
    dsimp only [ζ] at h1 ⊢
    have heq1 : (fun j => -data.abel_inf w j + data.abel_inf (data.θ_map k (radialPoint D (sfaActiveIdx A hcard k) θ 0)) j) =
        data.abel w (data.θ_map k (radialPoint D (sfaActiveIdx A hcard k) θ 0)) := by ext j; simp [abel]; ring
    have heq2 : (fun j => -data.abel_inf w j + data.abel_inf (radialPoint D (sfaActiveIdx A hcard k) θ 0) j) =
        data.abel w (radialPoint D (sfaActiveIdx A hcard k) θ 0) := by ext j; simp [abel]; ring
    have heq3 : -data.abel_inf w k + data.abel_inf (radialPoint D (sfaActiveIdx A hcard k) θ 0) k =
        data.abel_inf (radialPoint D (sfaActiveIdx A hcard k) θ 0) k - data.abel_inf w k := by ring
    simpa only [heq1, heq2, heq3] using h1
  have hden := data.homega_shift k θ w hw
  have hχ_ne : data.χ_map k ζ ≠ 0 := by
    rw [data.hχ_bdry k θ]
    refine div_ne_zero (Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne') ?_
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    intro h0
    have hsub0 : radialPoint D (sfaActiveIdx A hcard k) θ 0 = D.center (sfaRefIdx A hcard) :=
      sub_eq_zero.mp ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp h0)
    have hdist_eq : dist (D.center (sfaActiveIdx A hcard k)) (D.center (sfaRefIdx A hcard)) =
        D.radius (sfaActiveIdx A hcard k) := by
      rw [← hsub0, dist_comm, dist_eq_norm, radialPoint, add_zero, add_sub_cancel_left,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos _).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsep := D.disjoint (sfaActiveIdx A hcard k) (sfaRefIdx A hcard) (sfaActiveIdx_ne_sfaRefIdx A hcard k)
    linarith [D.radius_pos (sfaRefIdx A hcard)]
  have hexp_ne : Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf ζ k - data.abel_inf w k)) ≠ 0 :=
    Complex.exp_ne_zero _
  dsimp only [ζ] at hnum hden hχ_ne hexp_ne ⊢
  rw [hnum, hden]
  by_cases hω0 : data.omega (radialPoint D (sfaActiveIdx A hcard k) θ 0) w = 0
  · simp [hω0]
  · field_simp [hχ_ne, hexp_ne, data.theta_zero_ne_zero, hω0]

lemma S_Sch_isBigO_inv (data : SchottkyFayData D A hcard) {w : ℂ}
    (hw : w ∈ doubleScaledDomain D A hcard data.lam₀) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖data.S_Sch z w‖ ≤ C / ‖z‖ := by
  have hω_inf_ne : data.omega_inf w ≠ 0 := data.homega_inf_ne_zero w hw
  have hω_inf_pos : 0 < ‖data.omega_inf w‖ := norm_pos_iff.mpr hω_inf_ne
  -- Eventually `‖omega z w / z‖ ≥ ‖omega_inf w‖ / 2`
  have hev_ω : ∀ᶠ z : ℂ in cocompact ℂ, ‖data.omega_inf w‖ / 2 ≤ ‖data.omega z w / z‖ := by
    have htend := (data.homega_asymptotic w hw).norm
    exact htend.eventually (le_mem_nhds (half_lt_self hω_inf_pos))
  obtain ⟨R₁, hR₁⟩ := exists_norm_ge_of_eventually_cocompact hev_ω
  -- Eventually `‖theta (abel w z)‖ ≤ ‖theta (-abel_inf w)‖ + 1`
  have hab_tend : Tendsto (fun z : ℂ => data.abel w z) (cocompact ℂ) (𝓝 (-data.abel_inf w)) := by
    have h0 : Tendsto data.abel_inf (cocompact ℂ) (𝓝 0) := by
      obtain ⟨C, R, hC⟩ := data.habel_inf_decay
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun z : ℂ => max C 0 * ‖z‖⁻¹) (cocompact ℂ) (𝓝 (max C 0 * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)
      rw [mul_zero] at hdom
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_norm_ge_cocompact (max R 1)] with z hz
      have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hz)
      rw [Real.norm_of_nonneg (norm_nonneg _), ← div_eq_mul_inv]
      exact le_trans (hC z (le_trans (le_max_left _ _) hz))
        (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
    have hsub : Tendsto (fun z : ℂ => data.abel_inf z - data.abel_inf w) (cocompact ℂ)
        (𝓝 (0 - data.abel_inf w)) := h0.sub tendsto_const_nhds
    rw [zero_sub] at hsub
    exact hsub.congr fun z => by ext k; rfl
  have hθ_tend : Tendsto (fun z : ℂ => ‖data.theta (data.abel w z)‖) (cocompact ℂ)
      (𝓝 ‖data.theta (-data.abel_inf w)‖) :=
    ((continuous_riemannTheta _ _ data.hT).continuousAt.tendsto.comp hab_tend).norm
  have hev_θ : ∀ᶠ z : ℂ in cocompact ℂ,
      ‖data.theta (data.abel w z)‖ ≤ ‖data.theta (-data.abel_inf w)‖ + 1 :=
    hθ_tend.eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨R₂, hR₂⟩ := exists_norm_ge_of_eventually_cocompact hev_θ
  let M : ℝ := (‖data.theta (-data.abel_inf w)‖ + 1) / (‖data.theta 0‖ * (‖data.omega_inf w‖ / 2))
  refine ⟨M, max (max R₁ R₂) 1, fun z hz => ?_⟩
  have hzR₁ : R₁ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hzR₂ : R₂ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hz)
  have hω_lb : (‖data.omega_inf w‖ / 2) * ‖z‖ ≤ ‖data.omega z w‖ := by
    have h1 := hR₁ z hzR₁
    rw [norm_div] at h1
    exact (le_div_iff₀ hzpos).mp h1
  have hden_pos : 0 < ‖data.theta 0‖ * ((‖data.omega_inf w‖ / 2) * ‖z‖) :=
    mul_pos (norm_pos_iff.mpr data.theta_zero_ne_zero) (mul_pos (half_pos hω_inf_pos) hzpos)
  unfold S_Sch
  rw [norm_div, norm_mul]
  calc
    ‖data.theta (data.abel w z)‖ / (‖data.theta 0‖ * ‖data.omega z w‖)
        ≤ (‖data.theta (-data.abel_inf w)‖ + 1) /
            (‖data.theta 0‖ * ((‖data.omega_inf w‖ / 2) * ‖z‖)) :=
          div_le_div₀ (by positivity) (hR₂ z hzR₂) hden_pos
            (mul_le_mul_of_nonneg_left hω_lb (norm_nonneg _))
    _ = M / ‖z‖ := by
          dsimp only [M]
          field_simp [hzpos.ne', (norm_pos_iff.mpr data.theta_zero_ne_zero).ne', hω_inf_pos.ne']

lemma q_Sch_diff (data : SchottkyFayData D A hcard) :
    DifferentiableOn ℂ data.q_Sch (doubleScaledDomain D A hcard data.lam₀) := by
  have hnum : DifferentiableOn ℂ (fun z => data.theta (data.abel_inf z))
      (doubleScaledDomain D A hcard data.lam₀) := by
    have h1 := data.differentiableOn_theta_add_abel_inf 0
    refine h1.congr fun z _ => ?_
    congr 1; ext k; simp
  have hden : DifferentiableOn ℂ (fun z => data.theta 0 * data.omega_inf z)
      (doubleScaledDomain D A hcard data.lam₀) :=
    (differentiableOn_const _).fun_mul data.homega_inf_diff
  intro z hz
  exact (hnum z hz).div (hden z hz)
    (mul_ne_zero data.theta_zero_ne_zero (data.homega_inf_ne_zero z hz))

lemma q_Sch_automorphic (data : SchottkyFayData D A hcard) (k : Fin (A.card - 1)) (θ : ℝ) :
    let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
    data.q_Sch (data.θ_map k ζ) * data.χ_map k ζ = data.q_Sch ζ := by
  intro ζ
  unfold q_Sch
  have hnum : data.theta (data.abel_inf (data.θ_map k ζ)) =
      Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * data.abel_inf ζ k) *
        data.theta (data.abel_inf ζ) := by
    have h1 := data.theta_add_abel_inf_shift 0 k θ
    simpa only [Pi.zero_apply, zero_add] using h1
  have hden := data.homega_inf_shift k θ
  have hζ_mem : ζ ∈ doubleScaledDomain D A hcard data.lam₀ :=
    radialPoint_mem_doubleScaledDomain D A hcard data.hlam₀_1 (sfaActiveIdx_mem A hcard k) θ
  have hω_ne : data.omega_inf ζ ≠ 0 := data.homega_inf_ne_zero ζ hζ_mem
  have hχ_ne : data.χ_map k ζ ≠ 0 := by
    rw [data.hχ_bdry k θ]
    refine div_ne_zero (Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne') ?_
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    intro h0
    have hsub0 : radialPoint D (sfaActiveIdx A hcard k) θ 0 = D.center (sfaRefIdx A hcard) :=
      sub_eq_zero.mp ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp h0)
    have hdist_eq : dist (D.center (sfaActiveIdx A hcard k)) (D.center (sfaRefIdx A hcard)) =
        D.radius (sfaActiveIdx A hcard k) := by
      rw [← hsub0, dist_comm, dist_eq_norm, radialPoint, add_zero, add_sub_cancel_left,
        norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos _).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsep := D.disjoint (sfaActiveIdx A hcard k) (sfaRefIdx A hcard) (sfaActiveIdx_ne_sfaRefIdx A hcard k)
    linarith [D.radius_pos (sfaRefIdx A hcard)]
  have hexp_ne : Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * data.abel_inf ζ k) ≠ 0 :=
    Complex.exp_ne_zero _
  dsimp only [ζ] at hnum hden hω_ne hχ_ne hexp_ne ⊢
  rw [hnum, hden]
  field_simp [hχ_ne, hexp_ne, data.theta_zero_ne_zero, hω_ne]

lemma q_Sch_sub_one_isBigO_inv (data : SchottkyFayData D A hcard) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖data.q_Sch z - 1‖ ≤ C / ‖z‖ := by
  obtain ⟨C_ab, R_ab, h_ab⟩ := data.habel_inf_decay
  obtain ⟨C_ω, R_ω, h_ω⟩ := data.homega_inf_asymptotic
  obtain ⟨C_θ, h_θ⟩ := thetaZero_sub_zero_lipschitz data.hT
  let C_ab' : ℝ := max C_ab 0
  let C_ω' : ℝ := max C_ω 0
  let C_θ' : ℝ := max C_θ 0
  let R : ℝ := max (max R_ab R_ω) (max (C_ab' + 1) (2 * C_ω' + 1))
  let M : ℝ := (C_θ' * C_ab' + ‖data.theta 0‖ * C_ω') / (‖data.theta 0‖ / 2)
  refine ⟨M, R, fun z hz => ?_⟩
  have hzR_ab : R_ab ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
  have hzR_ω : R_ω ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
  have hz_ab : C_ab' + 1 ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  have hz_ω : 2 * C_ω' + 1 ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
  have hzpos : 0 < ‖z‖ := by linarith [le_max_right C_ab 0]
  have hab_z : ‖data.abel_inf z‖ ≤ C_ab' / ‖z‖ :=
    le_trans (h_ab z hzR_ab) (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
  have hab_le1 : ‖data.abel_inf z‖ ≤ 1 := by
    refine le_trans hab_z ?_
    rw [div_le_one hzpos]; linarith
  have hω_z : ‖data.omega_inf z - 1‖ ≤ C_ω' / ‖z‖ :=
    le_trans (h_ω z hzR_ω) (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
  have hω_le_half : ‖data.omega_inf z - 1‖ ≤ 1 / 2 := by
    refine le_trans hω_z ?_
    rw [div_le_div_iff₀ hzpos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hω_lb : 1 / 2 ≤ ‖data.omega_inf z‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) (data.omega_inf z)
    rw [norm_one, norm_sub_rev] at htri
    linarith
  have hω_ne : data.omega_inf z ≠ 0 := norm_pos_iff.mp (by linarith)
  have hθ_z : ‖data.theta (data.abel_inf z) - data.theta 0‖ ≤ C_θ' * (C_ab' / ‖z‖) := by
    calc
      ‖data.theta (data.abel_inf z) - data.theta 0‖
          ≤ C_θ * ‖data.abel_inf z‖ := h_θ (data.abel_inf z) hab_le1
      _ ≤ C_θ' * ‖data.abel_inf z‖ := mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ ≤ C_θ' * (C_ab' / ‖z‖) := mul_le_mul_of_nonneg_left hab_z (le_max_right _ _)
  have hq_sub : data.q_Sch z - 1 =
      ((data.theta (data.abel_inf z) - data.theta 0) - data.theta 0 * (data.omega_inf z - 1)) /
        (data.theta 0 * data.omega_inf z) := by
    unfold q_Sch
    field_simp [data.theta_zero_ne_zero, hω_ne]
    ring
  rw [hq_sub, norm_div, norm_mul]
  have hnum_le : ‖(data.theta (data.abel_inf z) - data.theta 0) -
      data.theta 0 * (data.omega_inf z - 1)‖ ≤
      (C_θ' * C_ab' + ‖data.theta 0‖ * C_ω') / ‖z‖ := by
    calc
      ‖(data.theta (data.abel_inf z) - data.theta 0) - data.theta 0 * (data.omega_inf z - 1)‖
          ≤ ‖data.theta (data.abel_inf z) - data.theta 0‖ +
              ‖data.theta 0‖ * ‖data.omega_inf z - 1‖ := by
            rw [← norm_mul]; exact norm_sub_le _ _
      _ ≤ C_θ' * (C_ab' / ‖z‖) + ‖data.theta 0‖ * (C_ω' / ‖z‖) :=
            add_le_add hθ_z (mul_le_mul_of_nonneg_left hω_z (norm_nonneg _))
      _ = (C_θ' * C_ab' + ‖data.theta 0‖ * C_ω') / ‖z‖ := by ring
  have hden_lb : ‖data.theta 0‖ / 2 ≤ ‖data.theta 0‖ * ‖data.omega_inf z‖ := by
    calc
      ‖data.theta 0‖ / 2 = ‖data.theta 0‖ * (1 / 2) := by ring
      _ ≤ ‖data.theta 0‖ * ‖data.omega_inf z‖ :=
            mul_le_mul_of_nonneg_left hω_lb (norm_nonneg _)
  have hθ0_pos : 0 < ‖data.theta 0‖ := norm_pos_iff.mpr data.theta_zero_ne_zero
  calc
    ‖(data.theta (data.abel_inf z) - data.theta 0) - data.theta 0 * (data.omega_inf z - 1)‖ /
        (‖data.theta 0‖ * ‖data.omega_inf z‖)
        ≤ ((C_θ' * C_ab' + ‖data.theta 0‖ * C_ω') / ‖z‖) / (‖data.theta 0‖ / 2) :=
          div_le_div₀ (div_nonneg (add_nonneg (mul_nonneg (le_max_right _ _) (le_max_right _ _))
            (mul_nonneg (norm_nonneg _) (le_max_right _ _))) hzpos.le)
            hnum_le (half_pos hθ0_pos) hden_lb
    _ = M / ‖z‖ := by dsimp only [M]; ring

/-- Helper: boundary adjoint algebra for reflected automorphic functions on all `∂D_j` (`j ∈ A`). -/
private lemma reflected_boundary_adj (data : SchottkyFayData D A hcard)
    {f : ℂ → ℂ} (s : ℂ)
    (hauto : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      f (data.θ_map k ζ) * data.χ_map k ζ = f ζ)
    (j : Fin n) (hj : j ∈ A) (θ : ℝ) :
    let ζ := radialPoint D j θ 0
    let z_n := D.center (sfaRefIdx A hcard)
    let r_n := D.radius (sfaRefIdx A hcard)
    starRingEnd ℂ (s * ((r_n : ℂ) / (ζ - z_n)) * starRingEnd ℂ (f (σ_n D A hcard ζ))) =
      (-starRingEnd ℂ s) * Complex.I * f ζ * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
  intro ζ z_n r_n
  have hr_ne : (r_n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne'
  have hexp_ne : Complex.exp ((θ : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hphase : (-starRingEnd ℂ s) * Complex.I * f ζ *
      (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) =
      starRingEnd ℂ s * Complex.exp ((θ : ℂ) * Complex.I) * f ζ := by
    calc
      (-starRingEnd ℂ s) * Complex.I * f ζ * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))
          = -(Complex.I * Complex.I) * starRingEnd ℂ s * Complex.exp ((θ : ℂ) * Complex.I) * f ζ := by ring
      _ = starRingEnd ℂ s * Complex.exp ((θ : ℂ) * Complex.I) * f ζ := by rw [hI2]; ring
  rw [hphase]
  simp only [map_mul, map_div₀, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  rcases (mem_A_iff_refIdx_or_activeIdx A hcard j).mp hj with rfl | ⟨k, rfl⟩
  · -- Reference circle `∂D_{sfaRefIdx}`: `σ_n ζ = ζ`, `ζ - z_n = r_n e^{iθ}`
    have hsig : σ_n D A hcard ζ = ζ := σ_n_radialPoint_ref D A hcard θ
    have hsub : starRingEnd ℂ (ζ - z_n) = (r_n : ℂ) * (Complex.exp ((θ : ℂ) * Complex.I))⁻¹ := by
      dsimp only [ζ, z_n, r_n, radialPoint]
      simp only [add_zero, add_sub_cancel_left, map_mul, Complex.conj_ofReal,
        ← Complex.exp_conj, Complex.conj_I]
      have harg : (θ : ℂ) * -Complex.I = -((θ : ℂ) * Complex.I) := by ring
      rw [harg, Complex.exp_neg]
    rw [hsig, hsub]
    field_simp [hr_ne, hexp_ne]
  · -- Active circle `∂D_{sfaActiveIdx k}`: `θ_map k ζ = σ_n ζ` and `f (θ_map k ζ) * χ_map k ζ = f ζ`
    have hθ_eq := data.hθ_bdry k θ
    have hχ_eq := data.hχ_bdry k θ
    have ha := hauto k θ
    dsimp only [ζ, z_n, r_n] at hθ_eq hχ_eq ha ⊢
    rw [hθ_eq, hχ_eq] at ha
    have hsub_ne : starRingEnd ℂ (radialPoint D (sfaActiveIdx A hcard k) θ 0 - D.center (sfaRefIdx A hcard)) ≠ 0 := by
      intro h0
      have hsub0 : radialPoint D (sfaActiveIdx A hcard k) θ 0 = D.center (sfaRefIdx A hcard) :=
        sub_eq_zero.mp ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp h0)
      have hdist_eq : dist (D.center (sfaActiveIdx A hcard k)) (D.center (sfaRefIdx A hcard)) =
          D.radius (sfaActiveIdx A hcard k) := by
        rw [← hsub0, dist_comm, dist_eq_norm, radialPoint, add_zero, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hsep := D.disjoint (sfaActiveIdx A hcard k) (sfaRefIdx A hcard) (sfaActiveIdx_ne_sfaRefIdx A hcard k)
      linarith [D.radius_pos (sfaRefIdx A hcard)]
    have hkey : ((r_n : ℂ) / starRingEnd ℂ (ζ - z_n)) * f (σ_n D A hcard ζ) =
        Complex.exp ((θ : ℂ) * Complex.I) * f ζ := by
      dsimp only [ζ, z_n, r_n]
      rw [← ha]
      field_simp [hexp_ne, hsub_ne]
    calc
      starRingEnd ℂ s * ((r_n : ℂ) / starRingEnd ℂ (ζ - z_n)) * f (σ_n D A hcard ζ)
          = starRingEnd ℂ s * (((r_n : ℂ) / starRingEnd ℂ (ζ - z_n)) * f (σ_n D A hcard ζ)) := by ring
      _ = starRingEnd ℂ s * (Complex.exp ((θ : ℂ) * Complex.I) * f ζ) := by rw [hkey]
      _ = starRingEnd ℂ s * Complex.exp ((θ : ℂ) * Complex.I) * f ζ := by ring

/-- Helper: `z ↦ s * (r_n / (z - z_n)) * conj(f (σ_n z))` is `O(1/‖z‖)` at `∞` whenever `f` is
continuous at `z_n`. -/
private lemma reflected_isBigO_inv {f : ℂ → ℂ} (s : ℂ)
    (hf_cont : ContinuousAt f (D.center (sfaRefIdx A hcard))) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      ‖s * ((D.radius (sfaRefIdx A hcard) : ℂ) / (z - D.center (sfaRefIdx A hcard))) *
        starRingEnd ℂ (f (σ_n D A hcard z))‖ ≤ C / ‖z‖ := by
  let z_n := D.center (sfaRefIdx A hcard)
  let r_n := D.radius (sfaRefIdx A hcard)
  have htend : Tendsto (fun z : ℂ => ‖f (σ_n D A hcard z)‖) (cocompact ℂ) (𝓝 ‖f z_n‖) :=
    (hf_cont.tendsto.comp (tendsto_σ_n_cocompact D A hcard)).norm
  have hev : ∀ᶠ z : ℂ in cocompact ℂ, ‖f (σ_n D A hcard z)‖ ≤ ‖f z_n‖ + 1 :=
    htend.eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨R₁, hR₁⟩ := exists_norm_ge_of_eventually_cocompact hev
  obtain ⟨C_inv, R₂, hinv⟩ := inv_sub_isBigO_inv z_n
  refine ⟨‖s‖ * r_n * C_inv * (‖f z_n‖ + 1), max R₁ R₂, fun z hz => ?_⟩
  have h1 := hR₁ z (le_trans (le_max_left _ _) hz)
  have h2 := hinv z (le_trans (le_max_right _ _) hz)
  have h2_nn : 0 ≤ C_inv / ‖z‖ := le_trans (norm_nonneg _) h2
  rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos _).le,
    Complex.norm_conj, div_eq_mul_inv, ← norm_inv]
  calc
    ‖s‖ * (r_n * ‖(z - z_n)⁻¹‖) * ‖f (σ_n D A hcard z)‖
        ≤ ‖s‖ * (r_n * (C_inv / ‖z‖)) * (‖f z_n‖ + 1) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (D.radius_pos _).le)
              (norm_nonneg _))
            h1 (norm_nonneg _)
            (mul_nonneg (norm_nonneg _) (mul_nonneg (D.radius_pos _).le h2_nn))
    _ = (‖s‖ * r_n * C_inv * (‖f z_n‖ + 1)) / ‖z‖ := by ring

/-- **Master Theorem 1 (`h0_vanishing_automorphic`)**:
any holomorphic function `f` on `doubleScaledDomain D A hcard lam` (`1 < lam ≤ data.lam₀`) that
is `O(1/‖z‖)` at `∞` and satisfies the weight-`1` automorphic law `f(θ_k ζ) * χ_k(ζ) = f(ζ)` on
every active boundary circle `∂D_k` vanishes identically on `doubleScaledDomain D A hcard lam`. -/
theorem h0_vanishing_automorphic (data : SchottkyFayData D A hcard)
    {lam : ℝ} (hlam1 : 1 < lam)
    {f : ℂ → ℂ}
    (hf_diff : DifferentiableOn ℂ f (doubleScaledDomain D A hcard lam))
    (hf_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f z‖ ≤ C / ‖z‖)
    (hauto : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      f (data.θ_map k ζ) * data.χ_map k ζ = f ζ) :
    ∀ z ∈ doubleScaledDomain D A hcard lam, f z = 0 := by
  have hlam_pos : 0 < lam := by linarith
  let z_n := D.center (sfaRefIdx A hcard)
  let r_n := D.radius (sfaRefIdx A hcard)
  let f₂ : ℂ → ℂ := fun z => (-1 : ℂ) * ((r_n : ℂ) / (z - z_n)) * starRingEnd ℂ (f (σ_n D A hcard z))
  have hf₁_diff : DifferentiableOn ℂ f (scaledDomain D A lam) :=
    hf_diff.mono (scaledDomain_subset_doubleScaledDomain D A hcard lam)
  have hf₂_diff : DifferentiableOn ℂ f₂ (scaledDomain D A lam) := by
    intro z hz
    have hz_ne : z ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hz
    have hsig_mem : σ_n D A hcard z ∈ doubleScaledDomain D A hcard lam :=
      σ_n_mem_doubleScaledDomain D A hcard hz
    have hf_at : DifferentiableAt ℂ f (σ_n D A hcard z) :=
      hf_diff.differentiableAt ((isOpen_doubleScaledDomain D A hcard hlam1).mem_nhds hsig_mem)
    have hconj := differentiableAt_conj_comp_σ_n D A hcard hz_ne hf_at
    have hfrac : DifferentiableAt ℂ (fun u => (-1 : ℂ) * ((r_n : ℂ) / (u - z_n))) z :=
      (differentiableAt_const _).mul
        ((differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
          (sub_ne_zero.mpr hz_ne))
    exact (hfrac.mul hconj).differentiableWithinAt
  have hf_cont_zn : ContinuousAt f z_n :=
    (hf_diff.differentiableAt ((isOpen_doubleScaledDomain D A hcard hlam1).mem_nhds
      (refCenter_mem_doubleScaledDomain D A hcard lam))).continuousAt
  have hf₂_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₂ z‖ ≤ C / ‖z‖ :=
    reflected_isBigO_inv (-1 : ℂ) hf_cont_zn
  have hbdry : ∀ j ∈ A, ∀ θ : ℝ,
      starRingEnd ℂ (f₂ (radialPoint D j θ 0)) =
        Complex.I * f (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro j hj θ
    have h := data.reflected_boundary_adj (-1 : ℂ) hauto j hj θ
    simpa only [f₂, map_neg, map_one, neg_neg, one_mul] using h
  have hvan_scaled : ∀ z ∈ scaledDomain D A lam, f z = 0 :=
    (h0_vanishing_disk_double D A hlam1 hf₁_diff hf₂_diff hf_inf hf₂_inf hbdry).1
  -- Extend from open nonempty `scaledDomain D A lam` to connected open `doubleScaledDomain`
  have hopen := isOpen_doubleScaledDomain D A hcard hlam1
  have hconn := (isConnected_doubleScaledDomain D A hcard hlam1).isPreconnected
  have han : AnalyticOnNhd ℂ f (doubleScaledDomain D A hcard lam) :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).mpr hf_diff
  let ζ₀ : ℂ := radialPoint D (sfaRefIdx A hcard) 0 0
  have hζ₀_scaled : ζ₀ ∈ scaledDomain D A lam :=
    radialPoint_mem_scaledDomain D A hlam1 (sfaRefIdx_mem A hcard) 0
  have hζ₀_dom : ζ₀ ∈ doubleScaledDomain D A hcard lam :=
    scaledDomain_subset_doubleScaledDomain D A hcard lam hζ₀_scaled
  have hev_zero : f =ᶠ[𝓝 ζ₀] 0 := by
    filter_upwards [(isOpen_scaledDomain D A lam).mem_nhds hζ₀_scaled] with z hz
    exact hvan_scaled z hz
  intro z hz
  exact han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hζ₀_dom hev_zero hz

/-- Concrete kernel identification (1) & (2a): `S_Sch z w = L_hl D A z w hw` and
`-(r_n / (z - z_n)) * conj(S_Sch (σ_n z) w) = S_hl D A z w hw`. -/
theorem S_Sch_eq_L_hl_and_reflected_S_hl (data : SchottkyFayData D A hcard)
    {w : ℂ} (hw : w ∉ D.unionSet A) {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ data.lam₀)
    (hlam_w : ∀ j ∈ A, lam * D.radius j < dist w (D.center j)) :
    (∀ z ∈ scaledDomain D A lam \ {w}, data.S_Sch z w = L_hl D A z w hw) ∧
    (∀ z ∈ scaledDomain D A lam,
      -((D.radius (sfaRefIdx A hcard) : ℂ) / (z - D.center (sfaRefIdx A hcard))) *
        starRingEnd ℂ (data.S_Sch (σ_n D A hcard z) w) = S_hl D A z w hw) := by
  have hlam_pos : 0 < lam := by linarith
  have hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j) := fun i j hij =>
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hlam_le (add_pos (D.radius_pos i) (D.radius_pos j)).le)
      (data.hlam₀_sep i j hij)
  let z_n := D.center (sfaRefIdx A hcard)
  let r_n := D.radius (sfaRefIdx A hcard)
  have hw_int : IsInteriorAtScale D A hcard lam w := IsInteriorAtScale.of_compl hlam_w
  have hsub_dom : doubleScaledDomain D A hcard lam ⊆ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard hlam_pos hlam_le
  have hw_dom : w ∈ doubleScaledDomain D A hcard data.lam₀ :=
    hsub_dom (hw_int.mem_doubleScaledDomain hlam1)
  obtain ⟨R_w, hR_diff, hR_eq⟩ := data.S_Sch_sub_inv_holomorphic hlam1 hlam_le hw_int
  let L_c : ℂ → ℂ := fun z => if z = w then R_w w else data.S_Sch z w
  let S_c : ℂ → ℂ := fun z =>
    (-1 : ℂ) * ((r_n : ℂ) / (z - z_n)) * starRingEnd ℂ (data.S_Sch (σ_n D A hcard z) w)
  have hL_sub_diff : DifferentiableOn ℂ (fun z => L_c z - (z - w)⁻¹) (scaledDomain D A lam) := by
    have heq : ∀ z ∈ scaledDomain D A lam, L_c z - (z - w)⁻¹ = R_w z := by
      intro z hz
      by_cases hzw : z = w
      · subst hzw; simp [L_c]
      · simp only [L_c, hzw, ↓reduceIte]
        exact (hR_eq z ⟨scaledDomain_subset_doubleScaledDomain D A hcard lam hz, hzw⟩).symm
    exact (hR_diff.mono (scaledDomain_subset_doubleScaledDomain D A hcard lam)).congr heq
  have hsig_ne_w : ∀ z ∈ scaledDomain D A lam, σ_n D A hcard z ≠ w := by
    intro z hz heq
    have hz_gt : r_n / lam < dist z z_n := by
      simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
      exact hz (sfaRefIdx A hcard) (sfaRefIdx_mem A hcard)
    have hz_pos : 0 < dist z z_n := lt_trans (div_pos (D.radius_pos _) hlam_pos) hz_gt
    have hsig_lt : dist (σ_n D A hcard z) z_n < lam * r_n := by
      rw [dist_σ_n_refCenter D A hcard z, div_lt_iff₀ hz_pos]
      have h1 := (div_lt_iff₀ hlam_pos).mp hz_gt
      have h2 : r_n ^ 2 < lam * r_n * dist z z_n := by
        have hr_pos : 0 < r_n := D.radius_pos _
        nlinarith
      exact h2
    have hw_gt : lam * r_n < dist w z_n := hlam_w (sfaRefIdx A hcard) (sfaRefIdx_mem A hcard)
    rw [heq] at hsig_lt
    linarith
  have hS_diff : DifferentiableOn ℂ S_c (scaledDomain D A lam) := by
    intro z hz
    have hz_ne : z ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hz
    have hsig_mem : σ_n D A hcard z ∈ doubleScaledDomain D A hcard lam \ {w} :=
      ⟨σ_n_mem_doubleScaledDomain D A hcard hz, hsig_ne_w z hz⟩
    have hf_at : DifferentiableAt ℂ (fun u => data.S_Sch u w) (σ_n D A hcard z) :=
      (data.S_Sch_diff hlam1 hlam_le hw_int).differentiableAt
        (((isOpen_doubleScaledDomain D A hcard hlam1).sdiff isClosed_singleton).mem_nhds hsig_mem)
    have hconj := differentiableAt_conj_comp_σ_n D A hcard hz_ne hf_at
    have hfrac : DifferentiableAt ℂ (fun u => (-1 : ℂ) * ((r_n : ℂ) / (u - z_n))) z :=
      (differentiableAt_const _).mul
        ((differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
          (sub_ne_zero.mpr hz_ne))
    exact (hfrac.mul hconj).differentiableWithinAt
  have hL_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖L_c z‖ ≤ C / ‖z‖ := by
    obtain ⟨C, R, h⟩ := data.S_Sch_isBigO_inv hw_dom
    refine ⟨C, max R (‖w‖ + 1), fun z hz => ?_⟩
    have hne : z ≠ w := by intro heq; subst heq; linarith [le_max_right R (‖z‖ + 1)]
    simpa only [L_c, hne, ↓reduceIte] using h z (le_trans (le_max_left _ _) hz)
  have hzn_ne_w : z_n ≠ w := by
    intro heq
    have h := hlam_w (sfaRefIdx A hcard) (sfaRefIdx_mem A hcard)
    rw [← heq, dist_self] at h
    nlinarith [D.radius_pos (sfaRefIdx A hcard)]
  have hS_cont_zn : ContinuousAt (fun u => data.S_Sch u w) z_n :=
    ((data.S_Sch_diff hlam1 hlam_le hw_int).differentiableAt
      (((isOpen_doubleScaledDomain D A hcard hlam1).sdiff isClosed_singleton).mem_nhds
        ⟨refCenter_mem_doubleScaledDomain D A hcard lam, hzn_ne_w⟩)).continuousAt
  have hS_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖S_c z‖ ≤ C / ‖z‖ :=
    reflected_isBigO_inv (-1 : ℂ) hS_cont_zn
  have hbdry : ∀ j ∈ A, ∀ θ : ℝ,
      starRingEnd ℂ (S_c (radialPoint D j θ 0)) =
        Complex.I * L_c (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro j hj θ
    have hne : radialPoint D j θ 0 ≠ w := by
      intro heq
      have hmem : radialPoint D j θ 0 ∈ D.unionSet A := by
        refine Set.mem_biUnion hj ?_
        rw [DiskFamily.disk, Metric.mem_closedBall, dist_eq_norm, radialPoint]
        simp [Complex.norm_real, Real.norm_of_nonneg (D.radius_pos j).le,
          Complex.norm_exp_ofReal_mul_I]
      exact hw (heq ▸ hmem)
    have h := data.reflected_boundary_adj (f := fun u => data.S_Sch u w) (-1 : ℂ)
      (fun k θ' => data.S_Sch_automorphic k θ' hw_dom) j hj θ
    simpa only [S_c, L_c, hne, ↓reduceIte, map_neg, map_one, neg_neg, one_mul] using h
  obtain ⟨h1, h2⟩ := L_S_hl_unique D A hw hlam1 hlam_sep hlam_w hL_sub_diff hS_diff hL_inf hS_inf hbdry
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · have hz1 := h1 z hz
    have hzw : z ≠ w := hz.2
    simp only [L_c, hzw, ↓reduceIte] at hz1
    exact hz1
  · have hz2 := h2 z hz
    dsimp only [S_c] at hz2
    linear_combination hz2

/-- Concrete kernel identification (2):
`(r_n / conj(w - z_n)) * S_Sch z (σ_n w) = S_hl D A z w hw` on ALL of `scaledDomain D A lam`. -/
theorem S_Sch_sigma_eq_S_hl (data : SchottkyFayData D A hcard)
    {w : ℂ} (hw : w ∉ D.unionSet A) {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ data.lam₀)
    (hlam_w : ∀ j ∈ A, lam * D.radius j < dist w (D.center j)) :
    ∀ z ∈ scaledDomain D A lam,
      ((D.radius (sfaRefIdx A hcard) : ℂ) / starRingEnd ℂ (w - D.center (sfaRefIdx A hcard))) *
        data.S_Sch z (σ_n D A hcard w) = S_hl D A z w hw := by
  have hlam_pos : 0 < lam := by linarith
  have hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j) := fun i j hij =>
    lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right hlam_le (add_pos (D.radius_pos i) (D.radius_pos j)).le)
      (data.hlam₀_sep i j hij)
  let z_n := D.center (sfaRefIdx A hcard)
  let r_n := D.radius (sfaRefIdx A hcard)
  have hsub_dom : doubleScaledDomain D A hcard lam ⊆ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard hlam_pos hlam_le
  have hsig_w_int : IsInteriorAtScale D A hcard lam (σ_n D A hcard w) :=
    IsInteriorAtScale.σ_n_of_compl hlam1 hlam_w
  -- First prove the identity on the open exterior `(D.unionSet A)ᶜ`
  have heq_compl : ∀ z ∈ (D.unionSet A)ᶜ,
      ((r_n : ℂ) / starRingEnd ℂ (w - z_n)) * data.S_Sch z (σ_n D A hcard w) = S_hl D A z w hw := by
    intro z hz
    obtain ⟨lam_z, hlamz_1, _, hlamz_z⟩ := exists_scaling_factor_for_point D A hz
    let lam' : ℝ := min lam lam_z
    have hlam'_1 : 1 < lam' := lt_min hlam1 hlamz_1
    have hlam'_le : lam' ≤ data.lam₀ := le_trans (min_le_left _ _) hlam_le
    have hlam'_z : ∀ j ∈ A, lam' * D.radius j < dist z (D.center j) := fun j hj =>
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (D.radius_pos j).le)
        (hlamz_z j hj)
    have h2 := (data.S_Sch_eq_L_hl_and_reflected_S_hl hz hlam'_1 hlam'_le hlam'_z).2 w
      (compl_unionSet_subset_scaledDomain D A hlam'_1 hw)
    have hconj := congr_arg (starRingEnd ℂ) h2
    simp only [map_mul, map_neg, map_div₀, Complex.conj_ofReal,
      RingHomCompTriple.comp_apply, RingHom.id_apply] at hconj
    rw [S_hl_conj_symm D A hz hw, ← hconj]
    have hz_dom : z ∈ doubleScaledDomain D A hcard data.lam₀ :=
      scaledDomain_subset_doubleScaledDomain D A hcard data.lam₀
        (compl_unionSet_subset_scaledDomain D A data.hlam₀_1 hz)
    have hsig_w_dom : σ_n D A hcard w ∈ doubleScaledDomain D A hcard data.lam₀ :=
      hsub_dom (hsig_w_int.mem_doubleScaledDomain hlam1)
    rw [data.S_Sch_skew hsig_w_dom hz_dom]
    ring
  -- Extend from `(D.unionSet A)ᶜ` to ALL of `scaledDomain D A lam` by identity theorem
  have hne_sig_w : ∀ z ∈ scaledDomain D A lam, z ≠ σ_n D A hcard w := by
    intro z hz heq
    have hz_gt : r_n / lam < dist z z_n := by
      simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
      exact hz (sfaRefIdx A hcard) (sfaRefIdx_mem A hcard)
    have hw_gt : lam * r_n < dist w z_n := hlam_w (sfaRefIdx A hcard) (sfaRefIdx_mem A hcard)
    have hw_pos : 0 < dist w z_n := lt_trans (mul_pos hlam_pos (D.radius_pos _)) hw_gt
    have hsig_lt : dist (σ_n D A hcard w) z_n < r_n / lam := by
      rw [dist_σ_n_refCenter D A hcard w, div_lt_iff₀ hw_pos]
      have hr_pos : 0 < r_n := D.radius_pos _
      have h1 : (r_n / lam) * (lam * r_n) = r_n ^ 2 := by field_simp [hlam_pos.ne']
      have h2 : (r_n / lam) * (lam * r_n) < (r_n / lam) * dist w z_n :=
        mul_lt_mul_of_pos_left hw_gt (div_pos hr_pos hlam_pos)
      linarith
    rw [heq] at hz_gt
    linarith
  let diff_fn : ℂ → ℂ := fun z =>
    ((r_n : ℂ) / starRingEnd ℂ (w - z_n)) * data.S_Sch z (σ_n D A hcard w) - S_hl D A z w hw
  have hdiff_holo : DifferentiableOn ℂ diff_fn (scaledDomain D A lam) := by
    have h1 : DifferentiableOn ℂ (fun z => data.S_Sch z (σ_n D A hcard w)) (scaledDomain D A lam) :=
      (data.S_Sch_diff hlam1 hlam_le hsig_w_int).mono fun z hz =>
        ⟨scaledDomain_subset_doubleScaledDomain D A hcard lam hz, hne_sig_w z hz⟩
    exact ((differentiableOn_const _).fun_mul h1).sub
      (S_hl_holomorphic_scaled D A hw hlam1 hlam_sep hlam_w)
  have hopen := isOpen_scaledDomain D A lam
  have hconn := (isConnected_scaledDomain D A hlam1.le).isPreconnected
  have han : AnalyticOnNhd ℂ diff_fn (scaledDomain D A lam) :=
    (Complex.analyticOnNhd_iff_differentiableOn hopen).mpr hdiff_holo
  have hw_scaled : w ∈ scaledDomain D A lam := compl_unionSet_subset_scaledDomain D A hlam1 hw
  have hev : diff_fn =ᶠ[𝓝 w] 0 := by
    have hopen_compl : IsOpen (D.unionSet A)ᶜ := (D.isCompact_unionSet A).isClosed.isOpen_compl
    filter_upwards [hopen_compl.mem_nhds hw] with z hz
    exact sub_eq_zero.mpr (heq_compl z hz)
  intro z hz
  exact sub_eq_zero.mp (han.eqOn_zero_of_preconnected_of_eventuallyEq_zero hconn hw_scaled hev hz)

/-- Concrete kernel identifications (3) & (4):
`q_Sch z = q_hl D A z` and `q_Sch (σ_n z) = (conj(z - z_n) / r_n) * conj(H_hl D A z)`. -/
theorem q_Sch_eq_q_hl_and_reflected_H_hl (data : SchottkyFayData D A hcard) :
    (∀ z ∈ scaledDomain D A data.lam₀, data.q_Sch z = q_hl D A z) ∧
    (∀ z ∈ scaledDomain D A data.lam₀,
      data.q_Sch (σ_n D A hcard z) =
        (starRingEnd ℂ (z - D.center (sfaRefIdx A hcard)) / (D.radius (sfaRefIdx A hcard) : ℂ)) *
          starRingEnd ℂ (H_hl D A z)) := by
  have hlam_pos : 0 < data.lam₀ := by linarith [data.hlam₀_1]
  let z_n := D.center (sfaRefIdx A hcard)
  let r_n := D.radius (sfaRefIdx A hcard)
  let H_c : ℂ → ℂ := fun z =>
    (1 : ℂ) * ((r_n : ℂ) / (z - z_n)) * starRingEnd ℂ (data.q_Sch (σ_n D A hcard z))
  have hq_diff : DifferentiableOn ℂ data.q_Sch (scaledDomain D A data.lam₀) :=
    data.q_Sch_diff.mono (scaledDomain_subset_doubleScaledDomain D A hcard data.lam₀)
  have hH_diff : DifferentiableOn ℂ H_c (scaledDomain D A data.lam₀) := by
    intro z hz
    have hz_ne : z ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hz
    have hsig_mem : σ_n D A hcard z ∈ doubleScaledDomain D A hcard data.lam₀ :=
      σ_n_mem_doubleScaledDomain D A hcard hz
    have hq_at : DifferentiableAt ℂ data.q_Sch (σ_n D A hcard z) :=
      data.q_Sch_diff.differentiableAt
        ((isOpen_doubleScaledDomain D A hcard data.hlam₀_1).mem_nhds hsig_mem)
    have hconj := differentiableAt_conj_comp_σ_n D A hcard hz_ne hq_at
    have hfrac : DifferentiableAt ℂ (fun u => (1 : ℂ) * ((r_n : ℂ) / (u - z_n))) z :=
      (differentiableAt_const _).mul
        ((differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
          (sub_ne_zero.mpr hz_ne))
    exact (hfrac.mul hconj).differentiableWithinAt
  have hq_cont_zn : ContinuousAt data.q_Sch z_n :=
    (data.q_Sch_diff.differentiableAt
      ((isOpen_doubleScaledDomain D A hcard data.hlam₀_1).mem_nhds
        (refCenter_mem_doubleScaledDomain D A hcard data.lam₀))).continuousAt
  have hH_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖H_c z‖ ≤ C / ‖z‖ :=
    reflected_isBigO_inv (1 : ℂ) hq_cont_zn
  have hbdry : ∀ j ∈ A, ∀ θ : ℝ,
      starRingEnd ℂ (H_c (radialPoint D j θ 0)) =
        -Complex.I * data.q_Sch (radialPoint D j θ 0) *
          (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro j hj θ
    have h := data.reflected_boundary_adj (1 : ℂ) data.q_Sch_automorphic j hj θ
    simpa only [H_c, map_one, neg_mul, one_mul] using h
  obtain ⟨h1, h2⟩ := q_H_hl_unique D A data.hlam₀_1 data.hlam₀_sep hq_diff hH_diff
    data.q_Sch_sub_one_isBigO_inv hH_inf hbdry
  refine ⟨h1, fun z hz => ?_⟩
  have hconj := congr_arg (starRingEnd ℂ) (h2 z hz)
  simp only [H_c, one_mul, map_mul, map_div₀, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply] at hconj
  have hr_ne : (r_n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne'
  have hz_ne : z ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hz
  have hsub_ne : starRingEnd ℂ (z - z_n) ≠ 0 := by
    intro h0
    exact hz_ne (sub_eq_zero.mp ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp h0))
  rw [← hconj]
  dsimp only [z_n, r_n] at hr_ne hsub_ne ⊢
  field_simp [hr_ne, hsub_ne]

/-- Concrete kernel identifications (5) & (6):
`r_n * S_Sch z z_n = H_hl D A z` and
`r_n * S_Sch (σ_n z) z_n = (conj(z - z_n) / r_n) * conj(q_hl D A z)`. -/
theorem S_Sch_refCenter_eq_H_hl_and_reflected_q_hl (data : SchottkyFayData D A hcard) :
    (∀ z ∈ scaledDomain D A data.lam₀,
      (D.radius (sfaRefIdx A hcard) : ℂ) * data.S_Sch z (D.center (sfaRefIdx A hcard)) = H_hl D A z) ∧
    (∀ z ∈ scaledDomain D A data.lam₀,
      (D.radius (sfaRefIdx A hcard) : ℂ) * data.S_Sch (σ_n D A hcard z) (D.center (sfaRefIdx A hcard)) =
        (starRingEnd ℂ (z - D.center (sfaRefIdx A hcard)) / (D.radius (sfaRefIdx A hcard) : ℂ)) *
          starRingEnd ℂ (q_hl D A z)) := by
  have hlam_pos : 0 < data.lam₀ := by linarith [data.hlam₀_1]
  let z_n := D.center (sfaRefIdx A hcard)
  let r_n := D.radius (sfaRefIdx A hcard)
  have hr_ne : (r_n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne'
  have hzn_int : IsInteriorAtScale D A hcard data.lam₀ z_n :=
    IsInteriorAtScale.refCenter D A hcard data.lam₀
  have hzn_dom : z_n ∈ doubleScaledDomain D A hcard data.lam₀ :=
    refCenter_mem_doubleScaledDomain D A hcard data.lam₀
  let H_c : ℂ → ℂ := fun z => (r_n : ℂ) * data.S_Sch z z_n
  let q_c : ℂ → ℂ := fun z =>
    (1 : ℂ) * ((r_n : ℂ) / (z - z_n)) * starRingEnd ℂ (H_c (σ_n D A hcard z))
  have hH_diff : DifferentiableOn ℂ H_c (scaledDomain D A data.lam₀) := by
    have h1 : DifferentiableOn ℂ (fun z => data.S_Sch z z_n) (scaledDomain D A data.lam₀) :=
      (data.S_Sch_diff data.hlam₀_1 le_rfl hzn_int).mono fun z hz =>
        ⟨scaledDomain_subset_doubleScaledDomain D A hcard data.lam₀ hz,
          ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hz⟩
    exact (differentiableOn_const _).fun_mul h1
  have hq_diff : DifferentiableOn ℂ q_c (scaledDomain D A data.lam₀) := by
    intro z hz
    have hz_ne : z ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hz
    have hsig_mem : σ_n D A hcard z ∈ doubleScaledDomain D A hcard data.lam₀ \ {z_n} :=
      ⟨σ_n_mem_doubleScaledDomain D A hcard hz, σ_n_ne_refCenter D A hcard hz_ne⟩
    have hH_at : DifferentiableAt ℂ H_c (σ_n D A hcard z) :=
      ((differentiableOn_const _).fun_mul
        (data.S_Sch_diff data.hlam₀_1 le_rfl hzn_int)).differentiableAt
        (((isOpen_doubleScaledDomain D A hcard data.hlam₀_1).sdiff isClosed_singleton).mem_nhds
          hsig_mem)
    have hconj := differentiableAt_conj_comp_σ_n D A hcard hz_ne hH_at
    have hfrac : DifferentiableAt ℂ (fun u => (1 : ℂ) * ((r_n : ℂ) / (u - z_n))) z :=
      (differentiableAt_const _).mul
        ((differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
          (sub_ne_zero.mpr hz_ne))
    exact (hfrac.mul hconj).differentiableWithinAt
  have hH_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖H_c z‖ ≤ C / ‖z‖ := by
    obtain ⟨C, R, h⟩ := data.S_Sch_isBigO_inv hzn_dom
    refine ⟨r_n * C, R, fun z hz => ?_⟩
    dsimp only [H_c]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos _).le]
    calc
      r_n * ‖data.S_Sch z z_n‖ ≤ r_n * (C / ‖z‖) :=
        mul_le_mul_of_nonneg_left (h z hz) (D.radius_pos _).le
      _ = r_n * C / ‖z‖ := by ring
  -- Asymptotics `q_c z - 1 = O(1/‖z‖)` from simple pole `S_Sch u z_n = (u - z_n)⁻¹ + R_zn u`
  have hq_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖q_c z - 1‖ ≤ C / ‖z‖ := by
    obtain ⟨R_zn, hR_diff, hR_eq⟩ := data.S_Sch_sub_inv_holomorphic data.hlam₀_1 le_rfl hzn_int
    have hR_cont : ContinuousAt R_zn z_n :=
      (hR_diff.differentiableAt
        ((isOpen_doubleScaledDomain D A hcard data.hlam₀_1).mem_nhds hzn_dom)).continuousAt
    obtain ⟨C₁, R₁, h₁⟩ := reflected_isBigO_inv (r_n : ℂ) hR_cont
    obtain ⟨R₂, hR₂_pos, hR₂⟩ := exists_outer_ball_subset_scaledDomain D A hcard data.hlam₀_1
    refine ⟨C₁, max R₁ (‖z_n‖ + R₂ + 1), fun z hz => ?_⟩
    have hzR₁ : R₁ ≤ ‖z‖ := le_trans (le_max_left _ _) hz
    have hdist_gt : R₂ < dist z z_n := by
      have htri : ‖z‖ - ‖z_n‖ ≤ dist z z_n := by
        rw [dist_eq_norm]; linarith [norm_sub_norm_le z z_n]
      linarith [le_max_right R₁ (‖z_n‖ + R₂ + 1)]
    have hz_scaled : z ∈ scaledDomain D A data.lam₀ := hR₂ z hdist_gt
    have hz_ne : z ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hz_scaled
    have hsig_mem : σ_n D A hcard z ∈ doubleScaledDomain D A hcard data.lam₀ \ {z_n} :=
      ⟨σ_n_mem_doubleScaledDomain D A hcard hz_scaled, σ_n_ne_refCenter D A hcard hz_ne⟩
    have hS_split : data.S_Sch (σ_n D A hcard z) z_n =
        (σ_n D A hcard z - z_n)⁻¹ + R_zn (σ_n D A hcard z) := by
      have h := hR_eq (σ_n D A hcard z) hsig_mem
      linear_combination -h
    have hsub_ne : z - z_n ≠ 0 := sub_ne_zero.mpr hz_ne
    have hqc_eq : q_c z - 1 =
        (r_n : ℂ) * ((r_n : ℂ) / (z - z_n)) * starRingEnd ℂ (R_zn (σ_n D A hcard z)) := by
      dsimp only [q_c, H_c]
      rw [hS_split, σ_n_sub_center]
      simp only [one_mul, map_mul, map_add, map_inv₀, map_div₀, map_pow, Complex.conj_ofReal,
        RingHomCompTriple.comp_apply, RingHom.id_apply]
      dsimp only [z_n, r_n] at hr_ne hsub_ne ⊢
      field_simp [hr_ne, hsub_ne]
      ring
    rw [hqc_eq]
    exact h₁ z hzR₁
  -- Boundary adjoint relation `conj(H_c ζ) = -i * q_c ζ * (i e^{iθ})`
  have hbdry : ∀ j ∈ A, ∀ θ : ℝ,
      starRingEnd ℂ (H_c (radialPoint D j θ 0)) =
        -Complex.I * q_c (radialPoint D j θ 0) *
          (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) := by
    intro j hj θ
    have hH_auto : ∀ (k : Fin (A.card - 1)) (θ' : ℝ),
        let ζ := radialPoint D (sfaActiveIdx A hcard k) θ' 0
        H_c (data.θ_map k ζ) * data.χ_map k ζ = H_c ζ := by
      intro k θ'
      dsimp only [H_c]
      rw [mul_assoc, data.S_Sch_automorphic k θ' hzn_dom]
    have h1 := data.reflected_boundary_adj (1 : ℂ) hH_auto j hj θ
    -- `h1` states `conj(q_c ζ) = -I * H_c ζ * τ = e^{iθ} * H_c ζ`; conjugate it!
    have hconj := congr_arg (starRingEnd ℂ) h1
    set ζ : ℂ := radialPoint D j θ 0
    set τ : ℂ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
    have hτ_mul : τ * starRingEnd ℂ τ = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      simp [τ, Complex.norm_exp_ofReal_mul_I]
    simp only [q_c, map_mul, map_neg, map_one, Complex.conj_I, one_mul,
      RingHomCompTriple.comp_apply, RingHom.id_apply] at hconj ⊢
    have hconj' : (r_n : ℂ) / (ζ - z_n) * starRingEnd ℂ (H_c (σ_n D A hcard ζ)) =
        Complex.I * starRingEnd ℂ (H_c ζ) * starRingEnd ℂ τ := by
      dsimp only [z_n, r_n]
      linear_combination hconj
    calc
      starRingEnd ℂ (H_c ζ)
          = (starRingEnd ℂ (H_c ζ) * starRingEnd ℂ τ) * τ := by
            rw [mul_assoc, mul_comm (starRingEnd ℂ τ) τ, hτ_mul, mul_one]
      _ = (-Complex.I * (Complex.I * starRingEnd ℂ (H_c ζ) * starRingEnd ℂ τ)) * τ := by
            have hI : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
            linear_combination -starRingEnd ℂ (H_c ζ) * starRingEnd ℂ τ * τ * hI
      _ = -Complex.I * ((r_n : ℂ) / (ζ - z_n) * starRingEnd ℂ (H_c (σ_n D A hcard ζ))) * τ := by
            rw [← hconj']
  obtain ⟨h1, h2⟩ := q_H_hl_unique D A data.hlam₀_1 data.hlam₀_sep hq_diff hH_diff hq_inf hH_inf hbdry
  refine ⟨h2, fun z hz => ?_⟩
  have hconj := congr_arg (starRingEnd ℂ) (h1 z hz)
  simp only [q_c, H_c, one_mul, map_mul, map_div₀, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply] at hconj
  have hz_ne : z ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hz
  have hsub_ne : starRingEnd ℂ (z - z_n) ≠ 0 := by
    intro h0
    exact hz_ne (sub_eq_zero.mp ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp h0))
  rw [← hconj]
  dsimp only [z_n, r_n] at hr_ne hsub_ne ⊢
  field_simp [hr_ne, hsub_ne]

/-- **Master Theorem 2 (`S_Sch_identifies_all_hl_kernels`)**:
all six concrete Szegő/Garabedian kernels (`L_hl`, `S_hl`, `q_hl`, `H_hl` and their `σ_n`
reflections) are identified simultaneously from `SchottkyFayData` with zero Schwarz-symmetry
assumption on `omega`. -/
theorem S_Sch_identifies_all_hl_kernels (data : SchottkyFayData D A hcard)
    {w : ℂ} (hw : w ∉ D.unionSet A) {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ data.lam₀)
    (hlam_w : ∀ j ∈ A, lam * D.radius j < dist w (D.center j)) :
    let z_n := D.center (sfaRefIdx A hcard)
    let r_n := D.radius (sfaRefIdx A hcard)
    (∀ z ∈ scaledDomain D A lam \ {w}, data.S_Sch z w = L_hl D A z w hw) ∧
    (∀ z ∈ scaledDomain D A lam,
      ((r_n : ℂ) / starRingEnd ℂ (w - z_n)) * data.S_Sch z (σ_n D A hcard w) = S_hl D A z w hw) ∧
    (∀ z ∈ scaledDomain D A lam, data.q_Sch z = q_hl D A z) ∧
    (∀ z ∈ scaledDomain D A lam,
      data.q_Sch (σ_n D A hcard z) =
        (starRingEnd ℂ (z - z_n) / (r_n : ℂ)) * starRingEnd ℂ (H_hl D A z)) ∧
    (∀ z ∈ scaledDomain D A lam, (r_n : ℂ) * data.S_Sch z z_n = H_hl D A z) ∧
    (∀ z ∈ scaledDomain D A lam,
      (r_n : ℂ) * data.S_Sch (σ_n D A hcard z) z_n =
        (starRingEnd ℂ (z - z_n) / (r_n : ℂ)) * starRingEnd ℂ (q_hl D A z)) := by
  have hsub : scaledDomain D A lam ⊆ scaledDomain D A data.lam₀ :=
    scaledDomain_mono D A (by linarith) hlam_le
  have hLS := data.S_Sch_eq_L_hl_and_reflected_S_hl hw hlam1 hlam_le hlam_w
  have hS := data.S_Sch_sigma_eq_S_hl hw hlam1 hlam_le hlam_w
  have hqH := data.q_Sch_eq_q_hl_and_reflected_H_hl
  have hzn := data.S_Sch_refCenter_eq_H_hl_and_reflected_q_hl
  exact ⟨hLS.1, hS, fun z hz => hqH.1 z (hsub hz), fun z hz => hqH.2 z (hsub hz),
    fun z hz => hzn.1 z (hsub hz), fun z hz => hzn.2 z (hsub hz)⟩

/-!
## Section 6: Abstract `m = 2` and `m = 3` Fay Determinant Identities (Finite and `∞`-Normalized)
-/

/-- Any point interior at scale `lam > 1` is distinct from every boundary point
`radialPoint D j θ 0` (`j ∈ A`) and its reflection `σ_n (radialPoint D j θ 0)`. -/
lemma radialPoint_and_sigma_ne_of_isInteriorAtScale
    {lam : ℝ} (hlam1 : 1 < lam) {q : ℂ} (hq : IsInteriorAtScale D A hcard lam q)
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    radialPoint D j θ 0 ≠ q ∧ σ_n D A hcard (radialPoint D j θ 0) ≠ q := by
  have hlam_pos : 0 < lam := by linarith
  let ζ : ℂ := radialPoint D j θ 0
  let z_n : ℂ := D.center (sfaRefIdx A hcard)
  let r_n : ℝ := D.radius (sfaRefIdx A hcard)
  have hζ_scaled : ζ ∈ scaledDomain D A lam := radialPoint_mem_scaledDomain D A hlam1 hj θ
  have hζ_dist_j : dist ζ (D.center j) = D.radius j := by
    dsimp only [ζ]
    rw [dist_eq_norm, radialPoint, add_zero, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (D.radius_pos j).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hζ_dist_zn : r_n / lam < dist ζ z_n := by
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hζ_scaled
    exact hζ_scaled (sfaRefIdx A hcard) (sfaRefIdx_mem A hcard)
  have hζ_ne_zn : ζ ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard hlam_pos hζ_scaled
  have hsig_dist_zn : dist (σ_n D A hcard ζ) z_n < lam * r_n := by
    have hd_pos : 0 < dist ζ z_n := dist_pos.mpr hζ_ne_zn
    rw [dist_σ_n_refCenter D A hcard ζ, div_lt_iff₀ hd_pos]
    have h1 := (div_lt_iff₀ hlam_pos).mp hζ_dist_zn
    have hr_pos : 0 < r_n := D.radius_pos _
    nlinarith
  rcases hq with hq | ⟨hq_ne, hq⟩ | rfl
  · constructor
    · intro heq
      have h1 := hq j hj
      rw [← heq, hζ_dist_j] at h1
      nlinarith [D.radius_pos j]
    · intro heq
      have h1 := hq (sfaRefIdx A hcard) (sfaRefIdx_mem A hcard)
      rw [← heq] at h1
      linarith
  · constructor
    · intro heq
      have h1 := hq (sfaRefIdx A hcard) (sfaRefIdx_mem A hcard)
      have hq_dist_pos : 0 < dist (σ_n D A hcard q) z_n :=
        lt_trans (mul_pos hlam_pos (D.radius_pos _)) h1
      have hq_lt : dist q z_n < r_n / lam := by
        have heq_inv := σ_n_involutive D A hcard hq_ne
        have hdist_q : dist q z_n = r_n ^ 2 / dist (σ_n D A hcard q) z_n := by
          conv_lhs => rw [← heq_inv]
          exact dist_σ_n_refCenter D A hcard (σ_n D A hcard q)
        rw [hdist_q, div_lt_iff₀ hq_dist_pos]
        have hr_pos : 0 < r_n := D.radius_pos _
        have h2 : (r_n / lam) * (lam * r_n) = r_n ^ 2 := by field_simp [hlam_pos.ne']
        have h3 : (r_n / lam) * (lam * r_n) < (r_n / lam) * dist (σ_n D A hcard q) z_n :=
          mul_lt_mul_of_pos_left h1 (div_pos hr_pos hlam_pos)
        linarith
      dsimp only [ζ] at hζ_dist_zn
      rw [heq] at hζ_dist_zn
      linarith
    · intro heq
      have h1 := hq j hj
      have hinv : σ_n D A hcard q = ζ := by
        rw [← heq, σ_n_involutive D A hcard hζ_ne_zn]
      rw [hinv, hζ_dist_j] at h1
      nlinarith [D.radius_pos j]
  · exact ⟨hζ_ne_zn, σ_n_ne_refCenter D A hcard hζ_ne_zn⟩

/-- Asymptotic upper bound `‖omega z w‖ ≤ C * ‖z‖` at `∞`. -/
private lemma omega_upper_bound_infty (data : SchottkyFayData D A hcard) {w : ℂ}
    (hw : w ∈ doubleScaledDomain D A hcard data.lam₀) :
    ∃ C > 0, ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖data.omega z w‖ ≤ C * ‖z‖ := by
  have htend := (data.homega_asymptotic w hw).norm
  have hev : ∀ᶠ z : ℂ in cocompact ℂ, ‖data.omega z w / z‖ ≤ ‖data.omega_inf w‖ + 1 :=
    htend.eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨R, hR⟩ := exists_norm_ge_of_eventually_cocompact hev
  refine ⟨‖data.omega_inf w‖ + 1, by positivity, max R 1, fun z hz => ?_⟩
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hz)
  have h1 := hR z (le_trans (le_max_left _ _) hz)
  rw [norm_div] at h1
  exact (div_le_iff₀ hzpos).mp h1

/-- Asymptotic lower bound `c * ‖z‖ ≤ ‖omega z w‖` (`c > 0`) at `∞`. -/
private lemma omega_lower_bound_infty (data : SchottkyFayData D A hcard) {w : ℂ}
    (hw : w ∈ doubleScaledDomain D A hcard data.lam₀) :
    ∃ c > 0, ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → c * ‖z‖ ≤ ‖data.omega z w‖ := by
  have hpos : 0 < ‖data.omega_inf w‖ := norm_pos_iff.mpr (data.homega_inf_ne_zero w hw)
  have htend := (data.homega_asymptotic w hw).norm
  have hev : ∀ᶠ z : ℂ in cocompact ℂ, ‖data.omega_inf w‖ / 2 ≤ ‖data.omega z w / z‖ :=
    htend.eventually (le_mem_nhds (half_lt_self hpos))
  obtain ⟨R, hR⟩ := exists_norm_ge_of_eventually_cocompact hev
  refine ⟨‖data.omega_inf w‖ / 2, half_pos hpos, max R 1, fun z hz => ?_⟩
  have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hz)
  have h1 := hR z (le_trans (le_max_left _ _) hz)
  rw [norm_div] at h1
  exact (le_div_iff₀ hzpos).mp h1

/-- Asymptotic boundedness of `z ↦ Θ(c + abel_inf z)` at `∞`. -/
private lemma theta_add_abel_inf_bounded_infty (data : SchottkyFayData D A hcard)
    (c : Fin (A.card - 1) → ℂ) :
    ∃ M > 0, ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ →
      ‖data.theta (fun k => c k + data.abel_inf z k)‖ ≤ M := by
  have h0 : Tendsto data.abel_inf (cocompact ℂ) (𝓝 0) := by
    obtain ⟨C, R, hC⟩ := data.habel_inf_decay
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hdom : Tendsto (fun z : ℂ => max C 0 * ‖z‖⁻¹) (cocompact ℂ) (𝓝 (max C 0 * 0)) :=
      tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)
    rw [mul_zero] at hdom
    refine squeeze_zero_norm' ?_ hdom
    filter_upwards [eventually_norm_ge_cocompact (max R 1)] with z hz
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hz)
    rw [Real.norm_of_nonneg (norm_nonneg _), ← div_eq_mul_inv]
    exact le_trans (hC z (le_trans (le_max_left _ _) hz))
      (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
  have hadd : Tendsto (fun z : ℂ => fun k => c k + data.abel_inf z k) (cocompact ℂ) (𝓝 c) := by
    have h1 : Tendsto (fun z : ℂ => c + data.abel_inf z) (cocompact ℂ) (𝓝 (c + 0)) :=
      tendsto_const_nhds.add h0
    rw [add_zero] at h1
    exact h1.congr fun z => by ext k; rfl
  have hθ := ((continuous_riemannTheta (fun _ => false) (fun _ => false) data.hT).continuousAt.tendsto.comp hadd).norm
  have hev : ∀ᶠ z : ℂ in cocompact ℂ,
      ‖data.theta (fun k => c k + data.abel_inf z k)‖ ≤ ‖data.theta c‖ + 1 :=
    hθ.eventually (ge_mem_nhds (lt_add_one _))
  obtain ⟨R, hR⟩ := exists_norm_ge_of_eventually_cocompact hev
  exact ⟨‖data.theta c‖ + 1, by positivity, R, hR⟩

/-- Asymptotic boundedness of `omega_inf z` at `∞`. -/
private lemma omega_inf_bounded_infty (data : SchottkyFayData D A hcard) :
    ∃ M > 0, ∃ R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖data.omega_inf z‖ ≤ M := by
  obtain ⟨C, R, hC⟩ := data.homega_inf_asymptotic
  let C' : ℝ := max C 0
  refine ⟨2, by norm_num, max R (C' + 1), fun z hz => ?_⟩
  have hzpos : 0 < ‖z‖ := by linarith [le_max_right R (C' + 1), le_max_right C 0]
  have h1 : ‖data.omega_inf z - 1‖ ≤ C' / ‖z‖ :=
    le_trans (hC z (le_trans (le_max_left _ _) hz))
      (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
  have h2 : C' / ‖z‖ ≤ 1 := (div_le_one hzpos).mpr (by linarith [le_max_right R (C' + 1)])
  have htri : ‖data.omega_inf z‖ - ‖(1 : ℂ)‖ ≤ ‖data.omega_inf z - 1‖ :=
    norm_sub_norm_le _ _
  rw [norm_one] at htri
  linarith

/-- Helper: simple-pole cancellation between `c * S_Sch z q + H₁ z` and `G z / omega z q`
when `G q = c`. -/
private lemma exists_holomorphic_pole_cancel (data : SchottkyFayData D A hcard)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ data.lam₀)
    {U₀ : Set ℂ} (hU₀_open : IsOpen U₀) (hU₀_sub : U₀ ⊆ doubleScaledDomain D A hcard lam)
    {q : ℂ} (hq_U₀ : q ∈ U₀) (hq_int : IsInteriorAtScale D A hcard lam q)
    {c : ℂ} {f₁ f₂ H₁ G : ℂ → ℂ}
    (hH₁ : DifferentiableOn ℂ H₁ U₀) (hG : DifferentiableOn ℂ G U₀)
    (hGq : G q = c)
    (hf₁_eq : ∀ z ∈ U₀ \ {q}, f₁ z = c * data.S_Sch z q + H₁ z)
    (hf₂_eq : ∀ z ∈ U₀ \ {q}, f₂ z = G z / data.omega z q) :
    ∃ R : ℂ → ℂ, DifferentiableOn ℂ R U₀ ∧ ∀ z ∈ U₀ \ {q}, R z = f₁ z - f₂ z := by
  have hsub_lam₀ : doubleScaledDomain D A hcard lam ⊆ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlam_le
  obtain ⟨R₁, hR₁_diff, hR₁_eq⟩ := data.S_Sch_sub_inv_holomorphic hlam1 hlam_le hq_int
  obtain ⟨R₂, hR₂_diff, hR₂_eq⟩ := data.exists_holomorphic_sub_simple_pole hU₀_open
    (hU₀_sub.trans hsub_lam₀) hq_U₀ hG
    (fun z hz hzq => data.homega_ne_zero hlam1 hlam_le q hq_int z (hU₀_sub hz) hzq)
  let R : ℂ → ℂ := fun z => c * R₁ z + H₁ z - R₂ z
  refine ⟨R, (((differentiableOn_const c).fun_mul (hR₁_diff.mono hU₀_sub)).add hH₁).sub hR₂_diff,
    fun z hz => ?_⟩
  have h1 := hR₁_eq z ⟨hU₀_sub hz.1, hz.2⟩
  have h2 := hR₂_eq z hz
  rw [hf₁_eq z hz, hf₂_eq z hz]
  dsimp only [R]
  rw [h1, h2, hGq, div_eq_mul_inv]
  ring

/-- Helper: two automorphic `O(1/‖z‖)` functions with matching simple poles at two distinct
interior points `q₁, q₂` are equal on `doubleScaledDomain D A hcard lam \ {q₁, q₂}`. -/
private lemma eq_of_matching_two_poles_automorphic (data : SchottkyFayData D A hcard)
    {lam : ℝ} (hlam1 : 1 < lam)
    {q₁ q₂ : ℂ} (hq₁ : IsInteriorAtScale D A hcard lam q₁)
    (hq₂ : IsInteriorAtScale D A hcard lam q₂) (hq₁₂ : q₁ ≠ q₂)
    {f₁ f₂ : ℂ → ℂ}
    (hR₁ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₂}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂}, R z = f₁ z - f₂ z)
    (hR₂ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₁}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂}, R z = f₁ z - f₂ z)
    (hf₁_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₁ z‖ ≤ C / ‖z‖)
    (hf₂_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₂ z‖ ≤ C / ‖z‖)
    (hauto₁ : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      f₁ (data.θ_map k ζ) * data.χ_map k ζ = f₁ ζ)
    (hauto₂ : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      f₂ (data.θ_map k ζ) * data.χ_map k ζ = f₂ ζ) :
    ∀ z ∈ doubleScaledDomain D A hcard lam, z ≠ q₁ → z ≠ q₂ → f₁ z = f₂ z := by
  obtain ⟨R₁, hR₁_diff, hR₁_eq⟩ := hR₁
  obtain ⟨R₂, hR₂_diff, hR₂_eq⟩ := hR₂
  let U : Set ℂ := doubleScaledDomain D A hcard lam
  have hU_open : IsOpen U := isOpen_doubleScaledDomain D A hcard hlam1
  let F : ℂ → ℂ := fun z => if z = q₁ then R₁ q₁ else if z = q₂ then R₂ q₂ else f₁ z - f₂ z
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z hz
    by_cases hz₂ : z = q₂
    · subst hz₂
      have hnhds : U \ {q₁} ∈ 𝓝 z := (hU_open.sdiff isClosed_singleton).mem_nhds ⟨hz, hq₁₂.symm⟩
      have hev : F =ᶠ[𝓝 z] R₂ := by
        filter_upwards [hnhds] with u hu
        have hu₁ : u ≠ q₁ := hu.2
        by_cases hu₂ : u = z
        · subst hu₂; simp [F, hu₁]
        · simp only [F, hu₁, hu₂, ↓reduceIte]
          exact (hR₂_eq u ⟨hu.1, by simp [hu₁, hu₂]⟩).symm
      exact ((hR₂_diff.differentiableAt hnhds).congr_of_eventuallyEq hev).differentiableWithinAt
    · have hnhds : U \ {q₂} ∈ 𝓝 z := (hU_open.sdiff isClosed_singleton).mem_nhds ⟨hz, hz₂⟩
      have hev : F =ᶠ[𝓝 z] R₁ := by
        filter_upwards [hnhds] with u hu
        have hu₂ : u ≠ q₂ := hu.2
        by_cases hu₁ : u = q₁
        · subst hu₁; simp [F]
        · simp only [F, hu₁, hu₂, ↓reduceIte]
          exact (hR₁_eq u ⟨hu.1, by simp [hu₁, hu₂]⟩).symm
      exact ((hR₁_diff.differentiableAt hnhds).congr_of_eventuallyEq hev).differentiableWithinAt
  have hF_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖ := by
    obtain ⟨C, R, hCR⟩ := isBigO_inv_sub hf₁_inf hf₂_inf
    refine ⟨C, max R (max ‖q₁‖ ‖q₂‖ + 1), fun z hz => ?_⟩
    have hzq₁ : z ≠ q₁ := by
      intro heq; subst heq; linarith [le_max_right R (max ‖z‖ ‖q₂‖ + 1), le_max_left ‖z‖ ‖q₂‖]
    have hzq₂ : z ≠ q₂ := by
      intro heq; subst heq; linarith [le_max_right R (max ‖q₁‖ ‖z‖ + 1), le_max_right ‖q₁‖ ‖z‖]
    simp only [F, hzq₁, hzq₂, ↓reduceIte]
    exact hCR z (le_trans (le_max_left _ _) hz)
  have hF_auto : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      F (data.θ_map k ζ) * data.χ_map k ζ = F ζ := by
    intro k θ ζ
    have hne₁ := radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₁ (sfaActiveIdx_mem A hcard k) θ
    have hne₂ := radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₂ (sfaActiveIdx_mem A hcard k) θ
    have hθ_eq := data.hθ_bdry k θ
    have hζ₁ : ζ ≠ q₁ := hne₁.1
    have hζ₂ : ζ ≠ q₂ := hne₂.1
    have hθ₁ : data.θ_map k ζ ≠ q₁ := hθ_eq.symm ▸ hne₁.2
    have hθ₂ : data.θ_map k ζ ≠ q₂ := hθ_eq.symm ▸ hne₂.2
    simp only [F, hζ₁, hζ₂, hθ₁, hθ₂, ↓reduceIte]
    rw [sub_mul, hauto₁ k θ, hauto₂ k θ]
  have hvan := data.h0_vanishing_automorphic hlam1 hF_diff hF_inf hF_auto
  intro z hz hzq₁ hzq₂
  have hz0 := hvan z hz
  simp only [F, hzq₁, hzq₂, ↓reduceIte] at hz0
  exact sub_eq_zero.mp hz0

/-- Helper: two automorphic `O(1/‖z‖)` functions with matching simple poles at three pairwise
distinct interior points `q₁, q₂, q₃` are equal on `doubleScaledDomain D A hcard lam \ {q₁, q₂, q₃}`. -/
private lemma eq_of_matching_three_poles_automorphic (data : SchottkyFayData D A hcard)
    {lam : ℝ} (hlam1 : 1 < lam)
    {q₁ q₂ q₃ : ℂ} (hq₁ : IsInteriorAtScale D A hcard lam q₁)
    (hq₂ : IsInteriorAtScale D A hcard lam q₂) (hq₃ : IsInteriorAtScale D A hcard lam q₃)
    (hq₁₂ : q₁ ≠ q₂) (hq₁₃ : q₁ ≠ q₃) (hq₂₃ : q₂ ≠ q₃)
    {f₁ f₂ : ℂ → ℂ}
    (hR₁ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₂, q₃}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂, q₃}, R z = f₁ z - f₂ z)
    (hR₂ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₁, q₃}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂, q₃}, R z = f₁ z - f₂ z)
    (hR₃ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₁, q₂}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂, q₃}, R z = f₁ z - f₂ z)
    (hf₁_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₁ z‖ ≤ C / ‖z‖)
    (hf₂_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖f₂ z‖ ≤ C / ‖z‖)
    (hauto₁ : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      f₁ (data.θ_map k ζ) * data.χ_map k ζ = f₁ ζ)
    (hauto₂ : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      f₂ (data.θ_map k ζ) * data.χ_map k ζ = f₂ ζ) :
    ∀ z ∈ doubleScaledDomain D A hcard lam, z ≠ q₁ → z ≠ q₂ → z ≠ q₃ → f₁ z = f₂ z := by
  obtain ⟨R₁, hR₁_diff, hR₁_eq⟩ := hR₁
  obtain ⟨R₂, hR₂_diff, hR₂_eq⟩ := hR₂
  obtain ⟨R₃, hR₃_diff, hR₃_eq⟩ := hR₃
  let U : Set ℂ := doubleScaledDomain D A hcard lam
  have hU_open : IsOpen U := isOpen_doubleScaledDomain D A hcard hlam1
  let F : ℂ → ℂ := fun z =>
    if z = q₁ then R₁ q₁ else if z = q₂ then R₂ q₂ else if z = q₃ then R₃ q₃ else f₁ z - f₂ z
  have hF_diff : DifferentiableOn ℂ F U := by
    intro z hz
    by_cases hz₁ : z = q₁
    · subst hz₁
      have hnhds : U \ {q₂, q₃} ∈ 𝓝 z :=
        (hU_open.sdiff (isClosed_singleton.union isClosed_singleton)).mem_nhds
          ⟨hz, by simp [hq₁₂, hq₁₃]⟩
      have hev : F =ᶠ[𝓝 z] R₁ := by
        filter_upwards [hnhds] with u hu
        have hu₂ : u ≠ q₂ := fun h => hu.2 (Or.inl h)
        have hu₃ : u ≠ q₃ := fun h => hu.2 (Or.inr h)
        by_cases hu₁ : u = z
        · subst hu₁; simp [F]
        · simp only [F, hu₁, hu₂, hu₃, ↓reduceIte]
          exact (hR₁_eq u ⟨hu.1, by simp [hu₁, hu₂, hu₃]⟩).symm
      exact ((hR₁_diff.differentiableAt hnhds).congr_of_eventuallyEq hev).differentiableWithinAt
    · by_cases hz₂ : z = q₂
      · subst hz₂
        have hnhds : U \ {q₁, q₃} ∈ 𝓝 z :=
          (hU_open.sdiff (isClosed_singleton.union isClosed_singleton)).mem_nhds
            ⟨hz, by simp [hq₁₂.symm, hq₂₃]⟩
        have hev : F =ᶠ[𝓝 z] R₂ := by
          filter_upwards [hnhds] with u hu
          have hu₁ : u ≠ q₁ := fun h => hu.2 (Or.inl h)
          have hu₃ : u ≠ q₃ := fun h => hu.2 (Or.inr h)
          by_cases hu₂ : u = z
          · subst hu₂; simp [F, hu₁]
          · simp only [F, hu₁, hu₂, hu₃, ↓reduceIte]
            exact (hR₂_eq u ⟨hu.1, by simp [hu₁, hu₂, hu₃]⟩).symm
        exact ((hR₂_diff.differentiableAt hnhds).congr_of_eventuallyEq hev).differentiableWithinAt
      · have hnhds : U \ {q₁, q₂} ∈ 𝓝 z :=
          (hU_open.sdiff (isClosed_singleton.union isClosed_singleton)).mem_nhds
            ⟨hz, by simp [hz₁, hz₂]⟩
        have hev : F =ᶠ[𝓝 z] R₃ := by
          filter_upwards [hnhds] with u hu
          have hu₁ : u ≠ q₁ := fun h => hu.2 (Or.inl h)
          have hu₂ : u ≠ q₂ := fun h => hu.2 (Or.inr h)
          by_cases hu₃ : u = q₃
          · subst hu₃; simp [F, hu₁, hu₂]
          · simp only [F, hu₁, hu₂, hu₃, ↓reduceIte]
            exact (hR₃_eq u ⟨hu.1, by simp [hu₁, hu₂, hu₃]⟩).symm
        exact ((hR₃_diff.differentiableAt hnhds).congr_of_eventuallyEq hev).differentiableWithinAt
  have hF_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖F z‖ ≤ C / ‖z‖ := by
    obtain ⟨C, R, hCR⟩ := isBigO_inv_sub hf₁_inf hf₂_inf
    refine ⟨C, max R (max (max ‖q₁‖ ‖q₂‖) ‖q₃‖ + 1), fun z hz => ?_⟩
    have hB : max (max ‖q₁‖ ‖q₂‖) ‖q₃‖ + 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
    have hzq₁ : z ≠ q₁ := by intro h; subst h; linarith [le_max_left ‖z‖ ‖q₂‖, le_max_left (max ‖z‖ ‖q₂‖) ‖q₃‖]
    have hzq₂ : z ≠ q₂ := by intro h; subst h; linarith [le_max_right ‖q₁‖ ‖z‖, le_max_left (max ‖q₁‖ ‖z‖) ‖q₃‖]
    have hzq₃ : z ≠ q₃ := by intro h; subst h; linarith [le_max_right (max ‖q₁‖ ‖q₂‖) ‖z‖]
    simp only [F, hzq₁, hzq₂, hzq₃, ↓reduceIte]
    exact hCR z (le_trans (le_max_left _ _) hz)
  have hF_auto : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      F (data.θ_map k ζ) * data.χ_map k ζ = F ζ := by
    intro k θ ζ
    have hne₁ := radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₁ (sfaActiveIdx_mem A hcard k) θ
    have hne₂ := radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₂ (sfaActiveIdx_mem A hcard k) θ
    have hne₃ := radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₃ (sfaActiveIdx_mem A hcard k) θ
    have hθ_eq := data.hθ_bdry k θ
    have hζ₁ : ζ ≠ q₁ := hne₁.1
    have hζ₂ : ζ ≠ q₂ := hne₂.1
    have hζ₃ : ζ ≠ q₃ := hne₃.1
    have hθ₁ : data.θ_map k ζ ≠ q₁ := hθ_eq.symm ▸ hne₁.2
    have hθ₂ : data.θ_map k ζ ≠ q₂ := hθ_eq.symm ▸ hne₂.2
    have hθ₃ : data.θ_map k ζ ≠ q₃ := hθ_eq.symm ▸ hne₃.2
    simp only [F, hζ₁, hζ₂, hζ₃, hθ₁, hθ₂, hθ₃, ↓reduceIte]
    rw [sub_mul, hauto₁ k θ, hauto₂ k θ]
  have hvan := data.h0_vanishing_automorphic hlam1 hF_diff hF_inf hF_auto
  intro z hz hzq₁ hzq₂ hzq₃
  have hz0 := hvan z hz
  simp only [F, hzq₁, hzq₂, hzq₃, ↓reduceIte] at hz0
  exact sub_eq_zero.mp hz0

/-- **Finite `m = 2` Fay Determinant Identity**:
proved directly from `h0_vanishing_automorphic` by varying `p₁`. -/
theorem fay_det_m2 (data : SchottkyFayData D A hcard) {lam : ℝ}
    (hlam1 : 1 < lam) (hlam_le : lam ≤ data.lam₀)
    {p₁ p₂ q₁ q₂ : ℂ}
    (hp₁ : p₁ ∈ doubleScaledDomain D A hcard lam)
    (hp₂ : p₂ ∈ doubleScaledDomain D A hcard lam)
    (hq₁ : IsInteriorAtScale D A hcard lam q₁)
    (hq₂ : IsInteriorAtScale D A hcard lam q₂)
    (hq₁₂ : q₁ ≠ q₂) (hp₁q₁ : p₁ ≠ q₁) (hp₁q₂ : p₁ ≠ q₂)
    (hp₂q₁ : p₂ ≠ q₁) (hp₂q₂ : p₂ ≠ q₂) :
    (!![data.S_Sch p₁ q₁, data.S_Sch p₁ q₂;
        data.S_Sch p₂ q₁, data.S_Sch p₂ q₂] : Matrix (Fin 2) (Fin 2) ℂ).det =
      (data.theta (fun k => data.abel_inf p₁ k + data.abel_inf p₂ k -
          data.abel_inf q₁ k - data.abel_inf q₂ k) / data.theta 0) *
        (data.omega p₁ p₂ * data.omega q₂ q₁) /
        (data.omega p₁ q₁ * data.omega p₁ q₂ * data.omega p₂ q₁ * data.omega p₂ q₂) := by
  have hsub : doubleScaledDomain D A hcard lam ⊆ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlam_le
  have hU_open : IsOpen (doubleScaledDomain D A hcard lam) := isOpen_doubleScaledDomain D A hcard hlam1
  have hp₂_dom : p₂ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub hp₂
  have hq₁_dom : q₁ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub (hq₁.mem_doubleScaledDomain hlam1)
  have hq₂_dom : q₂ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub (hq₂.mem_doubleScaledDomain hlam1)
  have hω_p₂q₁ : data.omega p₂ q₁ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₁ hq₁ p₂ hp₂ hp₂q₁
  have hω_p₂q₂ : data.omega p₂ q₂ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₂ hq₂ p₂ hp₂ hp₂q₂
  have hω_q₁q₂ : data.omega q₁ q₂ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₂ hq₂ q₁ (hq₁.mem_doubleScaledDomain hlam1) hq₁₂
  have hω_q₂q₁ : data.omega q₂ q₁ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₁ hq₁ q₂ (hq₂.mem_doubleScaledDomain hlam1) hq₁₂.symm
  let c_vec : Fin (A.card - 1) → ℂ := fun k => data.abel_inf p₂ k - data.abel_inf q₁ k - data.abel_inf q₂ k
  let LHS : ℂ → ℂ := fun z => data.S_Sch z q₁ * data.S_Sch p₂ q₂ - data.S_Sch z q₂ * data.S_Sch p₂ q₁
  let RHS : ℂ → ℂ := fun z =>
    (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
      (data.omega z p₂ * data.omega q₂ q₁) /
      (data.omega z q₁ * data.omega z q₂ * data.omega p₂ q₁ * data.omega p₂ q₂)
  have hθ_diff : DifferentiableOn ℂ (fun z => data.theta (fun k => c_vec k + data.abel_inf z k))
      (doubleScaledDomain D A hcard lam) :=
    (data.differentiableOn_theta_add_abel_inf c_vec).mono hsub
  have hω_p₂_diff : DifferentiableOn ℂ (fun z => data.omega z p₂) (doubleScaledDomain D A hcard lam) :=
    (data.homega_diff p₂ hp₂_dom).mono hsub
  -- Pole cancellation at `q₁`
  have hR₁ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₂}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂}, R z = LHS z - RHS z := by
    let U₀ := doubleScaledDomain D A hcard lam \ {q₂}
    let G₁ : ℂ → ℂ := fun z =>
      (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega z p₂ * data.omega q₂ q₁) /
        (data.omega z q₂ * data.omega p₂ q₁ * data.omega p₂ q₂)
    have hG₁_diff : DifferentiableOn ℂ G₁ U₀ := by
      have hnum : DifferentiableOn ℂ
          (fun z => (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
            (data.omega z p₂ * data.omega q₂ q₁)) U₀ :=
        ((hθ_diff.mono Set.sdiff_subset).div_const _).fun_mul
          ((hω_p₂_diff.mono Set.sdiff_subset).mul_const _)
      have hden : DifferentiableOn ℂ (fun z => data.omega z q₂ * data.omega p₂ q₁ * data.omega p₂ q₂) U₀ :=
        (((data.homega_diff q₂ hq₂_dom).mono (Set.sdiff_subset.trans hsub)).mul_const _).mul_const _
      intro z hz
      exact (hnum z hz).div (hden z hz)
        (mul_ne_zero (mul_ne_zero (data.homega_ne_zero hlam1 hlam_le q₂ hq₂ z hz.1 hz.2) hω_p₂q₁) hω_p₂q₂)
    have hG₁_val : G₁ q₁ = data.S_Sch p₂ q₂ := by
      dsimp only [G₁, S_Sch]
      have hab : (fun k => c_vec k + data.abel_inf q₁ k) = data.abel q₂ p₂ := by
        ext k; dsimp only [c_vec, abel]; ring
      rw [hab, data.homega_skew p₂ hp₂_dom q₁ hq₁_dom, data.homega_skew q₁ hq₁_dom q₂ hq₂_dom]
      field_simp [data.theta_zero_ne_zero, hω_p₂q₁, hω_p₂q₂, hω_q₁q₂]
    obtain ⟨R, hR_diff, hR_eq⟩ := data.exists_holomorphic_pole_cancel hlam1 hlam_le
      (hU_open.sdiff isClosed_singleton) Set.sdiff_subset
      ⟨hq₁.mem_doubleScaledDomain hlam1, hq₁₂⟩ hq₁
      (f₁ := LHS) (f₂ := RHS)
      (H₁ := fun z => -(data.S_Sch p₂ q₁ * data.S_Sch z q₂))
      (G := G₁)
      (((differentiableOn_const _).fun_mul (data.S_Sch_diff hlam1 hlam_le hq₂)).neg)
      hG₁_diff hG₁_val
      (fun z _ => by dsimp only [LHS]; ring)
      (fun z _ => by dsimp only [RHS, G₁]; ring)
    exact ⟨R, hR_diff, fun z hz => hR_eq z ⟨⟨hz.1, fun h => hz.2 (Or.inr h)⟩, fun h => hz.2 (Or.inl h)⟩⟩
  -- Pole cancellation at `q₂`
  have hR₂ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₁}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂}, R z = LHS z - RHS z := by
    let U₀ := doubleScaledDomain D A hcard lam \ {q₁}
    let G₂ : ℂ → ℂ := fun z =>
      (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega z p₂ * data.omega q₂ q₁) /
        (data.omega z q₁ * data.omega p₂ q₁ * data.omega p₂ q₂)
    have hG₂_diff : DifferentiableOn ℂ G₂ U₀ := by
      have hnum : DifferentiableOn ℂ
          (fun z => (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
            (data.omega z p₂ * data.omega q₂ q₁)) U₀ :=
        ((hθ_diff.mono Set.sdiff_subset).div_const _).fun_mul
          ((hω_p₂_diff.mono Set.sdiff_subset).mul_const _)
      have hden : DifferentiableOn ℂ (fun z => data.omega z q₁ * data.omega p₂ q₁ * data.omega p₂ q₂) U₀ :=
        (((data.homega_diff q₁ hq₁_dom).mono (Set.sdiff_subset.trans hsub)).mul_const _).mul_const _
      intro z hz
      exact (hnum z hz).div (hden z hz)
        (mul_ne_zero (mul_ne_zero (data.homega_ne_zero hlam1 hlam_le q₁ hq₁ z hz.1 hz.2) hω_p₂q₁) hω_p₂q₂)
    have hG₂_val : G₂ q₂ = -data.S_Sch p₂ q₁ := by
      dsimp only [G₂, S_Sch]
      have hab : (fun k => c_vec k + data.abel_inf q₂ k) = data.abel q₁ p₂ := by
        ext k; dsimp only [c_vec, abel]; ring
      rw [hab, data.homega_skew p₂ hp₂_dom q₂ hq₂_dom]
      field_simp [data.theta_zero_ne_zero, hω_p₂q₁, hω_p₂q₂, hω_q₂q₁]
    obtain ⟨R, hR_diff, hR_eq⟩ := data.exists_holomorphic_pole_cancel hlam1 hlam_le
      (hU_open.sdiff isClosed_singleton) Set.sdiff_subset
      ⟨hq₂.mem_doubleScaledDomain hlam1, hq₁₂.symm⟩ hq₂
      (f₁ := LHS) (f₂ := RHS)
      (H₁ := fun z => data.S_Sch z q₁ * data.S_Sch p₂ q₂)
      (G := G₂)
      ((data.S_Sch_diff hlam1 hlam_le hq₁).mul_const _)
      hG₂_diff hG₂_val
      (fun z _ => by dsimp only [LHS]; ring)
      (fun z _ => by dsimp only [RHS, G₂]; ring)
    exact ⟨R, hR_diff, fun z hz => hR_eq z ⟨⟨hz.1, fun h => hz.2 (Or.inl h)⟩, fun h => hz.2 (Or.inr h)⟩⟩
  -- `O(1/‖z‖)` decay at `∞`
  have hLHS_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖LHS z‖ ≤ C / ‖z‖ := by
    obtain ⟨C₁, R₁, h₁⟩ := data.S_Sch_isBigO_inv hq₁_dom
    obtain ⟨C₂, R₂, h₂⟩ := data.S_Sch_isBigO_inv hq₂_dom
    refine ⟨max C₁ 0 * ‖data.S_Sch p₂ q₂‖ + max C₂ 0 * ‖data.S_Sch p₂ q₁‖, max (max R₁ R₂) 1, fun z hz => ?_⟩
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hz)
    have h1z : ‖data.S_Sch z q₁‖ ≤ max C₁ 0 / ‖z‖ :=
      le_trans (h₁ z (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz))
        (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
    have h2z : ‖data.S_Sch z q₂‖ ≤ max C₂ 0 / ‖z‖ :=
      le_trans (h₂ z (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz))
        (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
    dsimp only [LHS]
    calc
      ‖data.S_Sch z q₁ * data.S_Sch p₂ q₂ - data.S_Sch z q₂ * data.S_Sch p₂ q₁‖
          ≤ ‖data.S_Sch z q₁‖ * ‖data.S_Sch p₂ q₂‖ + ‖data.S_Sch z q₂‖ * ‖data.S_Sch p₂ q₁‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ (max C₁ 0 / ‖z‖) * ‖data.S_Sch p₂ q₂‖ + (max C₂ 0 / ‖z‖) * ‖data.S_Sch p₂ q₁‖ :=
            add_le_add (mul_le_mul_of_nonneg_right h1z (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h2z (norm_nonneg _))
      _ = (max C₁ 0 * ‖data.S_Sch p₂ q₂‖ + max C₂ 0 * ‖data.S_Sch p₂ q₁‖) / ‖z‖ := by ring
  have hRHS_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖RHS z‖ ≤ C / ‖z‖ := by
    obtain ⟨Mθ, hMθ, Rθ, hRθ⟩ := data.theta_add_abel_inf_bounded_infty c_vec
    obtain ⟨C_p₂, hC_p₂, R_p₂, hR_p₂⟩ := data.omega_upper_bound_infty hp₂_dom
    obtain ⟨c₁, hc₁, R₁, hR₁⟩ := data.omega_lower_bound_infty hq₁_dom
    obtain ⟨c₂, hc₂, R₂, hR₂⟩ := data.omega_lower_bound_infty hq₂_dom
    let K : ℝ := (Mθ / ‖data.theta 0‖) * (C_p₂ * ‖data.omega q₂ q₁‖) /
      (c₁ * c₂ * ‖data.omega p₂ q₁‖ * ‖data.omega p₂ q₂‖)
    refine ⟨K, max (max Rθ R_p₂) (max (max R₁ R₂) 1), fun z hz => ?_⟩
    have hzRθ : Rθ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz
    have hzRp₂ : R_p₂ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
    have hzR₁ : R₁ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hz
    have hzR₂ : R₂ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_right _ _))) hz
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz)
    dsimp only [RHS]
    rw [norm_div, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
    have hnum_le : ‖data.theta (fun k => c_vec k + data.abel_inf z k)‖ / ‖data.theta 0‖ *
        (‖data.omega z p₂‖ * ‖data.omega q₂ q₁‖) ≤
        (Mθ / ‖data.theta 0‖) * (C_p₂ * ‖z‖ * ‖data.omega q₂ q₁‖) := by
      refine mul_le_mul
        (div_le_div_of_nonneg_right (hRθ z hzRθ) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hR_p₂ z hzRp₂) (norm_nonneg _))
        (by positivity) (by positivity)
    have hden_ge : c₁ * ‖z‖ * (c₂ * ‖z‖) * ‖data.omega p₂ q₁‖ * ‖data.omega p₂ q₂‖ ≤
        ‖data.omega z q₁‖ * ‖data.omega z q₂‖ * ‖data.omega p₂ q₁‖ * ‖data.omega p₂ q₂‖ := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (hR₁ z hzR₁) (hR₂ z hzR₂) (by positivity) (norm_nonneg _))
          (norm_nonneg _))
        (norm_nonneg _)
    have hden_pos : 0 < c₁ * ‖z‖ * (c₂ * ‖z‖) * ‖data.omega p₂ q₁‖ * ‖data.omega p₂ q₂‖ :=
      mul_pos (mul_pos (mul_pos (mul_pos hc₁ hzpos) (mul_pos hc₂ hzpos)) (norm_pos_iff.mpr hω_p₂q₁))
        (norm_pos_iff.mpr hω_p₂q₂)
    calc
      ‖data.theta (fun k => c_vec k + data.abel_inf z k)‖ / ‖data.theta 0‖ *
          (‖data.omega z p₂‖ * ‖data.omega q₂ q₁‖) /
          (‖data.omega z q₁‖ * ‖data.omega z q₂‖ * ‖data.omega p₂ q₁‖ * ‖data.omega p₂ q₂‖)
          ≤ (Mθ / ‖data.theta 0‖) * (C_p₂ * ‖z‖ * ‖data.omega q₂ q₁‖) /
              (c₁ * ‖z‖ * (c₂ * ‖z‖) * ‖data.omega p₂ q₁‖ * ‖data.omega p₂ q₂‖) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = K / ‖z‖ := by
            dsimp only [K]
            field_simp [hzpos.ne', hc₁.ne', hc₂.ne', (norm_pos_iff.mpr hω_p₂q₁).ne',
              (norm_pos_iff.mpr hω_p₂q₂).ne', (norm_pos_iff.mpr data.theta_zero_ne_zero).ne']
  -- Automorphy on `∂D_k`
  have hauto_LHS : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      LHS (data.θ_map k ζ) * data.χ_map k ζ = LHS ζ := by
    intro k θ ζ
    dsimp only [LHS]
    have h1 := data.S_Sch_automorphic k θ hq₁_dom
    have h2 := data.S_Sch_automorphic k θ hq₂_dom
    dsimp only at h1 h2
    calc
      (data.S_Sch (data.θ_map k ζ) q₁ * data.S_Sch p₂ q₂ -
          data.S_Sch (data.θ_map k ζ) q₂ * data.S_Sch p₂ q₁) * data.χ_map k ζ
          = (data.S_Sch (data.θ_map k ζ) q₁ * data.χ_map k ζ) * data.S_Sch p₂ q₂ -
            (data.S_Sch (data.θ_map k ζ) q₂ * data.χ_map k ζ) * data.S_Sch p₂ q₁ := by ring
      _ = data.S_Sch ζ q₁ * data.S_Sch p₂ q₂ - data.S_Sch ζ q₂ * data.S_Sch p₂ q₁ := by
            rw [h1, h2]
  have hauto_RHS : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      RHS (data.θ_map k ζ) * data.χ_map k ζ = RHS ζ := by
    intro k θ ζ
    dsimp only [RHS]
    have hθ_sh := data.theta_add_abel_inf_shift c_vec k θ
    have hω_p₂_sh := data.homega_shift k θ p₂ hp₂_dom
    have hω_q₁_sh := data.homega_shift k θ q₁ hq₁_dom
    have hω_q₂_sh := data.homega_shift k θ q₂ hq₂_dom
    have hne₁ := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₁ (sfaActiveIdx_mem A hcard k) θ).1
    have hne₂ := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₂ (sfaActiveIdx_mem A hcard k) θ).1
    have hζ_mem : ζ ∈ doubleScaledDomain D A hcard lam :=
      radialPoint_mem_doubleScaledDomain D A hcard hlam1 (sfaActiveIdx_mem A hcard k) θ
    have hω_ζq₁ : data.omega ζ q₁ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₁ hq₁ ζ hζ_mem hne₁
    have hω_ζq₂ : data.omega ζ q₂ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₂ hq₂ ζ hζ_mem hne₂
    have hχ_ne : data.χ_map k ζ ≠ 0 := by
      rw [data.hχ_bdry k θ]
      refine div_ne_zero (Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne')
        (mul_ne_zero (Complex.exp_ne_zero _) ?_)
      intro h0
      have hsub0 : radialPoint D (sfaActiveIdx A hcard k) θ 0 = D.center (sfaRefIdx A hcard) :=
        sub_eq_zero.mp ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp h0)
      have hdist_eq : dist (D.center (sfaActiveIdx A hcard k)) (D.center (sfaRefIdx A hcard)) =
          D.radius (sfaActiveIdx A hcard k) := by
        rw [← hsub0, dist_comm, dist_eq_norm, radialPoint, add_zero, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hsep := D.disjoint (sfaActiveIdx A hcard k) (sfaRefIdx A hcard) (sfaActiveIdx_ne_sfaRefIdx A hcard k)
      linarith [D.radius_pos (sfaRefIdx A hcard)]
    dsimp only [ζ] at hθ_sh hω_p₂_sh hω_q₁_sh hω_q₂_sh hω_ζq₁ hω_ζq₂ hχ_ne ⊢
    rw [hθ_sh, hω_p₂_sh, hω_q₁_sh, hω_q₂_sh]
    set E₁ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (c_vec k + data.abel_inf (radialPoint D (sfaActiveIdx A hcard k) θ 0) k))
    set E₂ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf (radialPoint D (sfaActiveIdx A hcard k) θ 0) k - data.abel_inf p₂ k))
    set E₃ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf (radialPoint D (sfaActiveIdx A hcard k) θ 0) k - data.abel_inf q₁ k))
    set E₄ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf (radialPoint D (sfaActiveIdx A hcard k) θ 0) k - data.abel_inf q₂ k))
    have hE_eq : E₁ * E₂ = E₃ * E₄ := by
      dsimp only [E₁, E₂, E₃, E₄, c_vec]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hE₃ : E₃ ≠ 0 := Complex.exp_ne_zero _
    have hE₄ : E₄ ≠ 0 := Complex.exp_ne_zero _
    field_simp [hχ_ne, hE₃, hE₄, data.theta_zero_ne_zero, hω_ζq₁, hω_ζq₂, hω_p₂q₁, hω_p₂q₂]
    linear_combination (data.theta (fun j => c_vec j + data.abel_inf (radialPoint D (sfaActiveIdx A hcard k) θ 0) j) *
      data.omega (radialPoint D (sfaActiveIdx A hcard k) θ 0) p₂) * hE_eq
  have heq := data.eq_of_matching_two_poles_automorphic hlam1 hq₁ hq₂ hq₁₂ hR₁ hR₂
    hLHS_inf hRHS_inf hauto_LHS hauto_RHS p₁ hp₁ hp₁q₁ hp₁q₂
  rw [Matrix.det_fin_two_of]
  have harg : (fun k => c_vec k + data.abel_inf p₁ k) =
      fun k => data.abel_inf p₁ k + data.abel_inf p₂ k - data.abel_inf q₁ k - data.abel_inf q₂ k := by
    ext k; dsimp only [c_vec]; ring
  simpa only [LHS, RHS, harg] using heq

/-- **Finite `m = 3` Fay Determinant Identity**:
proved inductively from `fay_det_m2` and `h0_vanishing_automorphic` by varying `p₁`. -/
theorem fay_det_m3 (data : SchottkyFayData D A hcard) {lam : ℝ}
    (hlam1 : 1 < lam) (hlam_le : lam ≤ data.lam₀)
    {p₁ p₂ p₃ q₁ q₂ q₃ : ℂ}
    (hp₁ : p₁ ∈ doubleScaledDomain D A hcard lam)
    (hp₂ : p₂ ∈ doubleScaledDomain D A hcard lam)
    (hp₃ : p₃ ∈ doubleScaledDomain D A hcard lam)
    (hq₁ : IsInteriorAtScale D A hcard lam q₁)
    (hq₂ : IsInteriorAtScale D A hcard lam q₂)
    (hq₃ : IsInteriorAtScale D A hcard lam q₃)
    (hq₁₂ : q₁ ≠ q₂) (hq₁₃ : q₁ ≠ q₃) (hq₂₃ : q₂ ≠ q₃)
    (hp₁q₁ : p₁ ≠ q₁) (hp₁q₂ : p₁ ≠ q₂) (hp₁q₃ : p₁ ≠ q₃)
    (hp₂q₁ : p₂ ≠ q₁) (hp₂q₂ : p₂ ≠ q₂) (hp₂q₃ : p₂ ≠ q₃)
    (hp₃q₁ : p₃ ≠ q₁) (hp₃q₂ : p₃ ≠ q₂) (hp₃q₃ : p₃ ≠ q₃) :
    (!![data.S_Sch p₁ q₁, data.S_Sch p₁ q₂, data.S_Sch p₁ q₃;
        data.S_Sch p₂ q₁, data.S_Sch p₂ q₂, data.S_Sch p₂ q₃;
        data.S_Sch p₃ q₁, data.S_Sch p₃ q₂, data.S_Sch p₃ q₃] : Matrix (Fin 3) (Fin 3) ℂ).det =
      (data.theta (fun k => data.abel_inf p₁ k + data.abel_inf p₂ k + data.abel_inf p₃ k -
          data.abel_inf q₁ k - data.abel_inf q₂ k - data.abel_inf q₃ k) / data.theta 0) *
        (data.omega p₁ p₂ * data.omega p₁ p₃ * data.omega p₂ p₃ *
         data.omega q₂ q₁ * data.omega q₃ q₁ * data.omega q₃ q₂) /
        (data.omega p₁ q₁ * data.omega p₁ q₂ * data.omega p₁ q₃ *
         data.omega p₂ q₁ * data.omega p₂ q₂ * data.omega p₂ q₃ *
         data.omega p₃ q₁ * data.omega p₃ q₂ * data.omega p₃ q₃) := by
  have hsub : doubleScaledDomain D A hcard lam ⊆ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlam_le
  have hU_open : IsOpen (doubleScaledDomain D A hcard lam) := isOpen_doubleScaledDomain D A hcard hlam1
  have hp₂_dom : p₂ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub hp₂
  have hp₃_dom : p₃ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub hp₃
  have hq₁_dom : q₁ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub (hq₁.mem_doubleScaledDomain hlam1)
  have hq₂_dom : q₂ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub (hq₂.mem_doubleScaledDomain hlam1)
  have hq₃_dom : q₃ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub (hq₃.mem_doubleScaledDomain hlam1)
  have hω_p₂q₁ : data.omega p₂ q₁ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₁ hq₁ p₂ hp₂ hp₂q₁
  have hω_p₂q₂ : data.omega p₂ q₂ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₂ hq₂ p₂ hp₂ hp₂q₂
  have hω_p₂q₃ : data.omega p₂ q₃ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₃ hq₃ p₂ hp₂ hp₂q₃
  have hω_p₃q₁ : data.omega p₃ q₁ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₁ hq₁ p₃ hp₃ hp₃q₁
  have hω_p₃q₂ : data.omega p₃ q₂ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₂ hq₂ p₃ hp₃ hp₃q₂
  have hω_p₃q₃ : data.omega p₃ q₃ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₃ hq₃ p₃ hp₃ hp₃q₃
  have hω_q₁q₂ : data.omega q₁ q₂ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₂ hq₂ q₁ (hq₁.mem_doubleScaledDomain hlam1) hq₁₂
  have hω_q₁q₃ : data.omega q₁ q₃ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₃ hq₃ q₁ (hq₁.mem_doubleScaledDomain hlam1) hq₁₃
  have hω_q₂q₁ : data.omega q₂ q₁ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₁ hq₁ q₂ (hq₂.mem_doubleScaledDomain hlam1) hq₁₂.symm
  have hω_q₂q₃ : data.omega q₂ q₃ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₃ hq₃ q₂ (hq₂.mem_doubleScaledDomain hlam1) hq₂₃
  have hω_q₃q₁ : data.omega q₃ q₁ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₁ hq₁ q₃ (hq₃.mem_doubleScaledDomain hlam1) hq₁₃.symm
  have hω_q₃q₂ : data.omega q₃ q₂ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₂ hq₂ q₃ (hq₃.mem_doubleScaledDomain hlam1) hq₂₃.symm
  let C₁ : ℂ := (!![data.S_Sch p₂ q₂, data.S_Sch p₂ q₃; data.S_Sch p₃ q₂, data.S_Sch p₃ q₃] :
    Matrix (Fin 2) (Fin 2) ℂ).det
  let C₂ : ℂ := (!![data.S_Sch p₂ q₁, data.S_Sch p₂ q₃; data.S_Sch p₃ q₁, data.S_Sch p₃ q₃] :
    Matrix (Fin 2) (Fin 2) ℂ).det
  let C₃ : ℂ := (!![data.S_Sch p₂ q₁, data.S_Sch p₂ q₂; data.S_Sch p₃ q₁, data.S_Sch p₃ q₂] :
    Matrix (Fin 2) (Fin 2) ℂ).det
  have hC₁ : C₁ = (data.theta (fun k => data.abel_inf p₂ k + data.abel_inf p₃ k -
        data.abel_inf q₂ k - data.abel_inf q₃ k) / data.theta 0) *
      (data.omega p₂ p₃ * data.omega q₃ q₂) /
      (data.omega p₂ q₂ * data.omega p₂ q₃ * data.omega p₃ q₂ * data.omega p₃ q₃) :=
    data.fay_det_m2 hlam1 hlam_le hp₂ hp₃ hq₂ hq₃ hq₂₃ hp₂q₂ hp₂q₃ hp₃q₂ hp₃q₃
  have hC₂ : C₂ = (data.theta (fun k => data.abel_inf p₂ k + data.abel_inf p₃ k -
        data.abel_inf q₁ k - data.abel_inf q₃ k) / data.theta 0) *
      (data.omega p₂ p₃ * data.omega q₃ q₁) /
      (data.omega p₂ q₁ * data.omega p₂ q₃ * data.omega p₃ q₁ * data.omega p₃ q₃) :=
    data.fay_det_m2 hlam1 hlam_le hp₂ hp₃ hq₁ hq₃ hq₁₃ hp₂q₁ hp₂q₃ hp₃q₁ hp₃q₃
  have hC₃ : C₃ = (data.theta (fun k => data.abel_inf p₂ k + data.abel_inf p₃ k -
        data.abel_inf q₁ k - data.abel_inf q₂ k) / data.theta 0) *
      (data.omega p₂ p₃ * data.omega q₂ q₁) /
      (data.omega p₂ q₁ * data.omega p₂ q₂ * data.omega p₃ q₁ * data.omega p₃ q₂) :=
    data.fay_det_m2 hlam1 hlam_le hp₂ hp₃ hq₁ hq₂ hq₁₂ hp₂q₁ hp₂q₂ hp₃q₁ hp₃q₂
  let c_vec : Fin (A.card - 1) → ℂ := fun k =>
    data.abel_inf p₂ k + data.abel_inf p₃ k - data.abel_inf q₁ k - data.abel_inf q₂ k - data.abel_inf q₃ k
  let D_const : ℂ :=
    data.omega p₂ q₁ * data.omega p₂ q₂ * data.omega p₂ q₃ *
    data.omega p₃ q₁ * data.omega p₃ q₂ * data.omega p₃ q₃
  have hD_ne : D_const ≠ 0 := by
    dsimp only [D_const]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hω_p₂q₁ hω_p₂q₂) hω_p₂q₃)
      hω_p₃q₁) hω_p₃q₂) hω_p₃q₃
  let N_const : ℂ := data.omega p₂ p₃ * data.omega q₂ q₁ * data.omega q₃ q₁ * data.omega q₃ q₂
  let LHS : ℂ → ℂ := fun z => data.S_Sch z q₁ * C₁ - data.S_Sch z q₂ * C₂ + data.S_Sch z q₃ * C₃
  let RHS : ℂ → ℂ := fun z =>
    (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
      (data.omega z p₂ * data.omega z p₃ * N_const) /
      (data.omega z q₁ * data.omega z q₂ * data.omega z q₃ * D_const)
  have hnum_diff : DifferentiableOn ℂ
      (fun z => (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega z p₂ * data.omega z p₃ * N_const))
      (doubleScaledDomain D A hcard lam) :=
    (((data.differentiableOn_theta_add_abel_inf c_vec).mono hsub).div_const _).fun_mul
      ((((data.homega_diff p₂ hp₂_dom).mono hsub).fun_mul
        ((data.homega_diff p₃ hp₃_dom).mono hsub)).mul_const _)
  -- Pole cancellation at `q₁`
  have hR₁ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₂, q₃}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂, q₃}, R z = LHS z - RHS z := by
    let U₀ := doubleScaledDomain D A hcard lam \ {q₂, q₃}
    let G₁ : ℂ → ℂ := fun z =>
      (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega z p₂ * data.omega z p₃ * N_const) /
        (data.omega z q₂ * data.omega z q₃ * D_const)
    have hG₁_diff : DifferentiableOn ℂ G₁ U₀ := by
      have hden : DifferentiableOn ℂ (fun z => data.omega z q₂ * data.omega z q₃ * D_const) U₀ :=
        ((((data.homega_diff q₂ hq₂_dom).mono (Set.sdiff_subset.trans hsub)).fun_mul
          ((data.homega_diff q₃ hq₃_dom).mono (Set.sdiff_subset.trans hsub))).mul_const _)
      intro z hz
      exact ((hnum_diff.mono Set.sdiff_subset) z hz).div (hden z hz)
        (mul_ne_zero (mul_ne_zero
          (data.homega_ne_zero hlam1 hlam_le q₂ hq₂ z hz.1 (fun h => hz.2 (Or.inl h)))
          (data.homega_ne_zero hlam1 hlam_le q₃ hq₃ z hz.1 (fun h => hz.2 (Or.inr h)))) hD_ne)
    have hG₁_val : G₁ q₁ = C₁ := by
      rw [hC₁]
      dsimp only [G₁, N_const, D_const]
      have hab : (fun k => c_vec k + data.abel_inf q₁ k) =
          fun k => data.abel_inf p₂ k + data.abel_inf p₃ k - data.abel_inf q₂ k - data.abel_inf q₃ k := by
        ext k; dsimp only [c_vec]; ring
      rw [hab, data.homega_skew p₂ hp₂_dom q₁ hq₁_dom, data.homega_skew p₃ hp₃_dom q₁ hq₁_dom,
        data.homega_skew q₁ hq₁_dom q₂ hq₂_dom, data.homega_skew q₁ hq₁_dom q₃ hq₃_dom]
      field_simp [data.theta_zero_ne_zero, hω_p₂q₁, hω_p₂q₂, hω_p₂q₃, hω_p₃q₁, hω_p₃q₂, hω_p₃q₃,
        hω_q₁q₂, hω_q₁q₃]
    have hH₁_diff : DifferentiableOn ℂ (fun z => -(data.S_Sch z q₂ * C₂) + data.S_Sch z q₃ * C₃) U₀ :=
      ((((data.S_Sch_diff hlam1 hlam_le hq₂).mono (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩)).mul_const _).neg).add
        (((data.S_Sch_diff hlam1 hlam_le hq₃).mono (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inr h)⟩)).mul_const _)
    obtain ⟨R, hR_diff, hR_eq⟩ := data.exists_holomorphic_pole_cancel hlam1 hlam_le
      (hU_open.sdiff (isClosed_singleton.union isClosed_singleton)) Set.sdiff_subset
      ⟨hq₁.mem_doubleScaledDomain hlam1, by simp [hq₁₂, hq₁₃]⟩ hq₁
      (f₁ := LHS) (f₂ := RHS) hH₁_diff hG₁_diff hG₁_val
      (fun z _ => by dsimp only [LHS]; ring)
      (fun z _ => by dsimp only [RHS, G₁]; ring)
    exact ⟨R, hR_diff, fun z hz => hR_eq z ⟨⟨hz.1, by intro h; rcases h with rfl | rfl <;> exact hz.2 (by simp)⟩,
      fun h => hz.2 (Or.inl h)⟩⟩
  -- Pole cancellation at `q₂`
  have hR₂ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₁, q₃}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂, q₃}, R z = LHS z - RHS z := by
    let U₀ := doubleScaledDomain D A hcard lam \ {q₁, q₃}
    let G₂ : ℂ → ℂ := fun z =>
      (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega z p₂ * data.omega z p₃ * N_const) /
        (data.omega z q₁ * data.omega z q₃ * D_const)
    have hG₂_diff : DifferentiableOn ℂ G₂ U₀ := by
      have hden : DifferentiableOn ℂ (fun z => data.omega z q₁ * data.omega z q₃ * D_const) U₀ :=
        ((((data.homega_diff q₁ hq₁_dom).mono (Set.sdiff_subset.trans hsub)).fun_mul
          ((data.homega_diff q₃ hq₃_dom).mono (Set.sdiff_subset.trans hsub))).mul_const _)
      intro z hz
      exact ((hnum_diff.mono Set.sdiff_subset) z hz).div (hden z hz)
        (mul_ne_zero (mul_ne_zero
          (data.homega_ne_zero hlam1 hlam_le q₁ hq₁ z hz.1 (fun h => hz.2 (Or.inl h)))
          (data.homega_ne_zero hlam1 hlam_le q₃ hq₃ z hz.1 (fun h => hz.2 (Or.inr h)))) hD_ne)
    have hG₂_val : G₂ q₂ = -C₂ := by
      rw [hC₂]
      dsimp only [G₂, N_const, D_const]
      have hab : (fun k => c_vec k + data.abel_inf q₂ k) =
          fun k => data.abel_inf p₂ k + data.abel_inf p₃ k - data.abel_inf q₁ k - data.abel_inf q₃ k := by
        ext k; dsimp only [c_vec]; ring
      rw [hab, data.homega_skew p₂ hp₂_dom q₂ hq₂_dom, data.homega_skew p₃ hp₃_dom q₂ hq₂_dom,
        data.homega_skew q₂ hq₂_dom q₃ hq₃_dom]
      field_simp [data.theta_zero_ne_zero, hω_p₂q₁, hω_p₂q₂, hω_p₂q₃, hω_p₃q₁, hω_p₃q₂, hω_p₃q₃,
        hω_q₂q₁, hω_q₂q₃]
    have hH₂_diff : DifferentiableOn ℂ (fun z => data.S_Sch z q₁ * C₁ + data.S_Sch z q₃ * C₃) U₀ :=
      (((data.S_Sch_diff hlam1 hlam_le hq₁).mono (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩)).mul_const _).add
        (((data.S_Sch_diff hlam1 hlam_le hq₃).mono (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inr h)⟩)).mul_const _)
    obtain ⟨R, hR_diff, hR_eq⟩ := data.exists_holomorphic_pole_cancel hlam1 hlam_le
      (hU_open.sdiff (isClosed_singleton.union isClosed_singleton)) Set.sdiff_subset
      ⟨hq₂.mem_doubleScaledDomain hlam1, by simp [hq₁₂.symm, hq₂₃]⟩ hq₂
      (f₁ := LHS) (f₂ := RHS) hH₂_diff hG₂_diff hG₂_val
      (fun z _ => by dsimp only [LHS]; ring)
      (fun z _ => by dsimp only [RHS, G₂]; ring)
    exact ⟨R, hR_diff, fun z hz => hR_eq z ⟨⟨hz.1, by intro h; rcases h with rfl | rfl <;> exact hz.2 (by simp)⟩,
      fun h => hz.2 (Or.inr (Or.inl h))⟩⟩
  -- Pole cancellation at `q₃`
  have hR₃ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₁, q₂}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂, q₃}, R z = LHS z - RHS z := by
    let U₀ := doubleScaledDomain D A hcard lam \ {q₁, q₂}
    let G₃ : ℂ → ℂ := fun z =>
      (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega z p₂ * data.omega z p₃ * N_const) /
        (data.omega z q₁ * data.omega z q₂ * D_const)
    have hG₃_diff : DifferentiableOn ℂ G₃ U₀ := by
      have hden : DifferentiableOn ℂ (fun z => data.omega z q₁ * data.omega z q₂ * D_const) U₀ :=
        ((((data.homega_diff q₁ hq₁_dom).mono (Set.sdiff_subset.trans hsub)).fun_mul
          ((data.homega_diff q₂ hq₂_dom).mono (Set.sdiff_subset.trans hsub))).mul_const _)
      intro z hz
      exact ((hnum_diff.mono Set.sdiff_subset) z hz).div (hden z hz)
        (mul_ne_zero (mul_ne_zero
          (data.homega_ne_zero hlam1 hlam_le q₁ hq₁ z hz.1 (fun h => hz.2 (Or.inl h)))
          (data.homega_ne_zero hlam1 hlam_le q₂ hq₂ z hz.1 (fun h => hz.2 (Or.inr h)))) hD_ne)
    have hG₃_val : G₃ q₃ = C₃ := by
      rw [hC₃]
      dsimp only [G₃, N_const, D_const]
      have hab : (fun k => c_vec k + data.abel_inf q₃ k) =
          fun k => data.abel_inf p₂ k + data.abel_inf p₃ k - data.abel_inf q₁ k - data.abel_inf q₂ k := by
        ext k; dsimp only [c_vec]; ring
      rw [hab, data.homega_skew p₂ hp₂_dom q₃ hq₃_dom, data.homega_skew p₃ hp₃_dom q₃ hq₃_dom]
      field_simp [data.theta_zero_ne_zero, hω_p₂q₁, hω_p₂q₂, hω_p₂q₃, hω_p₃q₁, hω_p₃q₂, hω_p₃q₃,
        hω_q₃q₁, hω_q₃q₂]
    have hH₃_diff : DifferentiableOn ℂ (fun z => data.S_Sch z q₁ * C₁ - data.S_Sch z q₂ * C₂) U₀ :=
      (((data.S_Sch_diff hlam1 hlam_le hq₁).mono (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩)).mul_const _).sub
        (((data.S_Sch_diff hlam1 hlam_le hq₂).mono (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inr h)⟩)).mul_const _)
    obtain ⟨R, hR_diff, hR_eq⟩ := data.exists_holomorphic_pole_cancel hlam1 hlam_le
      (hU_open.sdiff (isClosed_singleton.union isClosed_singleton)) Set.sdiff_subset
      ⟨hq₃.mem_doubleScaledDomain hlam1, by simp [hq₁₃.symm, hq₂₃.symm]⟩ hq₃
      (f₁ := LHS) (f₂ := RHS) hH₃_diff hG₃_diff hG₃_val
      (fun z _ => by dsimp only [LHS]; ring)
      (fun z _ => by dsimp only [RHS, G₃]; ring)
    exact ⟨R, hR_diff, fun z hz => hR_eq z ⟨⟨hz.1, by intro h; rcases h with rfl | rfl <;> exact hz.2 (by simp)⟩,
      fun h => hz.2 (Or.inr (Or.inr h))⟩⟩
  -- `O(1/‖z‖)` decay at `∞`
  have hLHS_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖LHS z‖ ≤ C / ‖z‖ := by
    obtain ⟨K₁, R₁, h₁⟩ := data.S_Sch_isBigO_inv hq₁_dom
    obtain ⟨K₂, R₂, h₂⟩ := data.S_Sch_isBigO_inv hq₂_dom
    obtain ⟨K₃, R₃, h₃⟩ := data.S_Sch_isBigO_inv hq₃_dom
    refine ⟨max K₁ 0 * ‖C₁‖ + max K₂ 0 * ‖C₂‖ + max K₃ 0 * ‖C₃‖,
      max (max (max R₁ R₂) R₃) 1, fun z hz => ?_⟩
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hz)
    have hz₁ : R₁ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hz
    have hz₂ : R₂ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hz
    have hz₃ : R₃ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
    have h1z : ‖data.S_Sch z q₁‖ ≤ max K₁ 0 / ‖z‖ :=
      le_trans (h₁ z hz₁) (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
    have h2z : ‖data.S_Sch z q₂‖ ≤ max K₂ 0 / ‖z‖ :=
      le_trans (h₂ z hz₂) (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
    have h3z : ‖data.S_Sch z q₃‖ ≤ max K₃ 0 / ‖z‖ :=
      le_trans (h₃ z hz₃) (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
    dsimp only [LHS]
    calc
      ‖data.S_Sch z q₁ * C₁ - data.S_Sch z q₂ * C₂ + data.S_Sch z q₃ * C₃‖
          ≤ ‖data.S_Sch z q₁ * C₁ - data.S_Sch z q₂ * C₂‖ + ‖data.S_Sch z q₃ * C₃‖ := norm_add_le _ _
      _ ≤ (‖data.S_Sch z q₁ * C₁‖ + ‖data.S_Sch z q₂ * C₂‖) + ‖data.S_Sch z q₃ * C₃‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖data.S_Sch z q₁‖ * ‖C₁‖ + ‖data.S_Sch z q₂‖ * ‖C₂‖ + ‖data.S_Sch z q₃‖ * ‖C₃‖ := by
            simp only [norm_mul]
      _ ≤ (max K₁ 0 / ‖z‖) * ‖C₁‖ + (max K₂ 0 / ‖z‖) * ‖C₂‖ + (max K₃ 0 / ‖z‖) * ‖C₃‖ :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1z (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h2z (norm_nonneg _)))
              (mul_le_mul_of_nonneg_right h3z (norm_nonneg _))
      _ = (max K₁ 0 * ‖C₁‖ + max K₂ 0 * ‖C₂‖ + max K₃ 0 * ‖C₃‖) / ‖z‖ := by ring
  have hRHS_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖RHS z‖ ≤ C / ‖z‖ := by
    obtain ⟨Mθ, hMθ, Rθ, hRθ⟩ := data.theta_add_abel_inf_bounded_infty c_vec
    obtain ⟨Cp₂, hCp₂, Rp₂, hRp₂⟩ := data.omega_upper_bound_infty hp₂_dom
    obtain ⟨Cp₃, hCp₃, Rp₃, hRp₃⟩ := data.omega_upper_bound_infty hp₃_dom
    obtain ⟨c₁, hc₁, R₁, hR₁⟩ := data.omega_lower_bound_infty hq₁_dom
    obtain ⟨c₂, hc₂, R₂, hR₂⟩ := data.omega_lower_bound_infty hq₂_dom
    obtain ⟨c₃, hc₃, R₃, hR₃⟩ := data.omega_lower_bound_infty hq₃_dom
    let K : ℝ := (Mθ / ‖data.theta 0‖) * (Cp₂ * Cp₃ * ‖N_const‖) / (c₁ * c₂ * c₃ * ‖D_const‖)
    refine ⟨K, max (max (max Rθ Rp₂) Rp₃) (max (max (max R₁ R₂) R₃) 1), fun z hz => ?_⟩
    have hzL : max (max Rθ Rp₂) Rp₃ ≤ ‖z‖ := le_trans (le_max_left _ _) hz
    have hzR : max (max (max R₁ R₂) R₃) 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
    have hzRθ : Rθ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hzL
    have hzRp₂ : Rp₂ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hzL
    have hzRp₃ : Rp₃ ≤ ‖z‖ := le_trans (le_max_right _ _) hzL
    have hzR₁ : R₁ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hzR
    have hzR₂ : R₂ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hzR
    have hzR₃ : R₃ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hzR
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hzR)
    have hnorm_RHS : ‖RHS z‖ =
        ‖data.theta (fun k => c_vec k + data.abel_inf z k)‖ / ‖data.theta 0‖ *
          (‖data.omega z p₂‖ * ‖data.omega z p₃‖ * ‖N_const‖) /
          (‖data.omega z q₁‖ * ‖data.omega z q₂‖ * ‖data.omega z q₃‖ * ‖D_const‖) := by
      dsimp only [RHS]
      rw [norm_div, norm_mul, norm_div,
        norm_mul (data.omega z p₂ * data.omega z p₃) N_const, norm_mul (data.omega z p₂) (data.omega z p₃),
        norm_mul (data.omega z q₁ * data.omega z q₂ * data.omega z q₃) D_const,
        norm_mul (data.omega z q₁ * data.omega z q₂) (data.omega z q₃),
        norm_mul (data.omega z q₁) (data.omega z q₂)]
    rw [hnorm_RHS]
    have hnum_le : ‖data.theta (fun k => c_vec k + data.abel_inf z k)‖ / ‖data.theta 0‖ *
        (‖data.omega z p₂‖ * ‖data.omega z p₃‖ * ‖N_const‖) ≤
        (Mθ / ‖data.theta 0‖) * (Cp₂ * ‖z‖ * (Cp₃ * ‖z‖) * ‖N_const‖) := by
      refine mul_le_mul
        (div_le_div_of_nonneg_right (hRθ z hzRθ) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (hRp₂ z hzRp₂) (hRp₃ z hzRp₃) (norm_nonneg _) (by positivity))
          (norm_nonneg _))
        (by positivity) (by positivity)
    have hden_ge : c₁ * ‖z‖ * (c₂ * ‖z‖) * (c₃ * ‖z‖) * ‖D_const‖ ≤
        ‖data.omega z q₁‖ * ‖data.omega z q₂‖ * ‖data.omega z q₃‖ * ‖D_const‖ := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul (hR₁ z hzR₁) (hR₂ z hzR₂) (by positivity) (norm_nonneg _))
          (hR₃ z hzR₃) (by positivity) (by positivity))
        (norm_nonneg _)
    have hden_pos : 0 < c₁ * ‖z‖ * (c₂ * ‖z‖) * (c₃ * ‖z‖) * ‖D_const‖ :=
      mul_pos (mul_pos (mul_pos (mul_pos hc₁ hzpos) (mul_pos hc₂ hzpos)) (mul_pos hc₃ hzpos))
        (norm_pos_iff.mpr hD_ne)
    calc
      ‖data.theta (fun k => c_vec k + data.abel_inf z k)‖ / ‖data.theta 0‖ *
          (‖data.omega z p₂‖ * ‖data.omega z p₃‖ * ‖N_const‖) /
          (‖data.omega z q₁‖ * ‖data.omega z q₂‖ * ‖data.omega z q₃‖ * ‖D_const‖)
          ≤ (Mθ / ‖data.theta 0‖) * (Cp₂ * ‖z‖ * (Cp₃ * ‖z‖) * ‖N_const‖) /
              (c₁ * ‖z‖ * (c₂ * ‖z‖) * (c₃ * ‖z‖) * ‖D_const‖) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = K / ‖z‖ := by
            dsimp only [K]
            field_simp [hzpos.ne', hc₁.ne', hc₂.ne', hc₃.ne', (norm_pos_iff.mpr hD_ne).ne',
              (norm_pos_iff.mpr data.theta_zero_ne_zero).ne']
  -- Automorphy on `∂D_k`
  have hauto_LHS : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      LHS (data.θ_map k ζ) * data.χ_map k ζ = LHS ζ := by
    intro k θ ζ
    dsimp only [LHS]
    have h1 := data.S_Sch_automorphic k θ hq₁_dom
    have h2 := data.S_Sch_automorphic k θ hq₂_dom
    have h3 := data.S_Sch_automorphic k θ hq₃_dom
    dsimp only at h1 h2 h3
    calc
      (data.S_Sch (data.θ_map k ζ) q₁ * C₁ - data.S_Sch (data.θ_map k ζ) q₂ * C₂ +
          data.S_Sch (data.θ_map k ζ) q₃ * C₃) * data.χ_map k ζ
          = (data.S_Sch (data.θ_map k ζ) q₁ * data.χ_map k ζ) * C₁ -
            (data.S_Sch (data.θ_map k ζ) q₂ * data.χ_map k ζ) * C₂ +
            (data.S_Sch (data.θ_map k ζ) q₃ * data.χ_map k ζ) * C₃ := by ring
      _ = data.S_Sch ζ q₁ * C₁ - data.S_Sch ζ q₂ * C₂ + data.S_Sch ζ q₃ * C₃ := by
            rw [h1, h2, h3]
  have hauto_RHS : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      RHS (data.θ_map k ζ) * data.χ_map k ζ = RHS ζ := by
    intro k θ ζ
    dsimp only [RHS]
    have hθ_sh := data.theta_add_abel_inf_shift c_vec k θ
    have hω_p₂_sh := data.homega_shift k θ p₂ hp₂_dom
    have hω_p₃_sh := data.homega_shift k θ p₃ hp₃_dom
    have hω_q₁_sh := data.homega_shift k θ q₁ hq₁_dom
    have hω_q₂_sh := data.homega_shift k θ q₂ hq₂_dom
    have hω_q₃_sh := data.homega_shift k θ q₃ hq₃_dom
    have hne₁ := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₁ (sfaActiveIdx_mem A hcard k) θ).1
    have hne₂ := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₂ (sfaActiveIdx_mem A hcard k) θ).1
    have hne₃ := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₃ (sfaActiveIdx_mem A hcard k) θ).1
    have hζ_mem : ζ ∈ doubleScaledDomain D A hcard lam :=
      radialPoint_mem_doubleScaledDomain D A hcard hlam1 (sfaActiveIdx_mem A hcard k) θ
    have hω_ζq₁ : data.omega ζ q₁ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₁ hq₁ ζ hζ_mem hne₁
    have hω_ζq₂ : data.omega ζ q₂ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₂ hq₂ ζ hζ_mem hne₂
    have hω_ζq₃ : data.omega ζ q₃ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₃ hq₃ ζ hζ_mem hne₃
    have hχ_ne : data.χ_map k ζ ≠ 0 := by
      rw [data.hχ_bdry k θ]
      refine div_ne_zero (Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne')
        (mul_ne_zero (Complex.exp_ne_zero _) ?_)
      intro h0
      have hsub0 : radialPoint D (sfaActiveIdx A hcard k) θ 0 = D.center (sfaRefIdx A hcard) :=
        sub_eq_zero.mp ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp h0)
      have hdist_eq : dist (D.center (sfaActiveIdx A hcard k)) (D.center (sfaRefIdx A hcard)) =
          D.radius (sfaActiveIdx A hcard k) := by
        rw [← hsub0, dist_comm, dist_eq_norm, radialPoint, add_zero, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hsep := D.disjoint (sfaActiveIdx A hcard k) (sfaRefIdx A hcard) (sfaActiveIdx_ne_sfaRefIdx A hcard k)
      linarith [D.radius_pos (sfaRefIdx A hcard)]
    dsimp only [ζ] at hθ_sh hω_p₂_sh hω_p₃_sh hω_q₁_sh hω_q₂_sh hω_q₃_sh hω_ζq₁ hω_ζq₂ hω_ζq₃ hχ_ne ⊢
    rw [hθ_sh, hω_p₂_sh, hω_p₃_sh, hω_q₁_sh, hω_q₂_sh, hω_q₃_sh]
    set z0 := radialPoint D (sfaActiveIdx A hcard k) θ 0
    set E₁ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (c_vec k + data.abel_inf z0 k))
    set E₂ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf z0 k - data.abel_inf p₂ k))
    set E₃ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf z0 k - data.abel_inf p₃ k))
    set F₁ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf z0 k - data.abel_inf q₁ k))
    set F₂ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf z0 k - data.abel_inf q₂ k))
    set F₃ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf z0 k - data.abel_inf q₃ k))
    have hE_eq : E₁ * E₂ * E₃ = F₁ * F₂ * F₃ := by
      dsimp only [E₁, E₂, E₃, F₁, F₂, F₃, c_vec]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hF₁ : F₁ ≠ 0 := Complex.exp_ne_zero _
    have hF₂ : F₂ ≠ 0 := Complex.exp_ne_zero _
    have hF₃ : F₃ ≠ 0 := Complex.exp_ne_zero _
    field_simp [hχ_ne, hF₁, hF₂, hF₃, data.theta_zero_ne_zero, hω_ζq₁, hω_ζq₂, hω_ζq₃, hD_ne]
    linear_combination (data.theta (fun j => c_vec j + data.abel_inf z0 j) *
      data.omega z0 p₂ * data.omega z0 p₃ * N_const) * hE_eq
  have heq := data.eq_of_matching_three_poles_automorphic hlam1 hq₁ hq₂ hq₃ hq₁₂ hq₁₃ hq₂₃
    hR₁ hR₂ hR₃ hLHS_inf hRHS_inf hauto_LHS hauto_RHS p₁ hp₁ hp₁q₁ hp₁q₂ hp₁q₃
  have hdet3 : (!![data.S_Sch p₁ q₁, data.S_Sch p₁ q₂, data.S_Sch p₁ q₃;
      data.S_Sch p₂ q₁, data.S_Sch p₂ q₂, data.S_Sch p₂ q₃;
      data.S_Sch p₃ q₁, data.S_Sch p₃ q₂, data.S_Sch p₃ q₃] : Matrix (Fin 3) (Fin 3) ℂ).det =
      LHS p₁ := by
    simp only [Matrix.det_fin_three, Matrix.det_fin_two_of, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, LHS, C₁, C₂, C₃]
    ring
  rw [hdet3, heq]
  dsimp only [RHS, N_const, D_const]
  have harg : (fun k => c_vec k + data.abel_inf p₁ k) =
      fun k => data.abel_inf p₁ k + data.abel_inf p₂ k + data.abel_inf p₃ k -
        data.abel_inf q₁ k - data.abel_inf q₂ k - data.abel_inf q₃ k := by
    ext k; dsimp only [c_vec]; ring
  rw [harg]
  ring

/-- **`∞`-Normalized `m = 2` Fay Determinant Identity** (`p₁ = ∞`, `p₂` finite):
proved directly by varying `p₂` via `h0_vanishing_automorphic` without taking any limit. -/
theorem fay_det_m2_inf (data : SchottkyFayData D A hcard) {lam : ℝ}
    (hlam1 : 1 < lam) (hlam_le : lam ≤ data.lam₀)
    {p₂ q₁ q₂ : ℂ}
    (hp₂ : p₂ ∈ doubleScaledDomain D A hcard lam)
    (hq₁ : IsInteriorAtScale D A hcard lam q₁)
    (hq₂ : IsInteriorAtScale D A hcard lam q₂)
    (hq₁₂ : q₁ ≠ q₂) (hp₂q₁ : p₂ ≠ q₁) (hp₂q₂ : p₂ ≠ q₂) :
    (!![data.q_Sch q₁,     data.q_Sch q₂;
        data.S_Sch p₂ q₁,  data.S_Sch p₂ q₂] : Matrix (Fin 2) (Fin 2) ℂ).det =
      (data.theta (fun k => data.abel_inf p₂ k - data.abel_inf q₁ k - data.abel_inf q₂ k) /
          data.theta 0) *
        (data.omega_inf p₂ * data.omega q₂ q₁) /
        (data.omega_inf q₁ * data.omega_inf q₂ * data.omega p₂ q₁ * data.omega p₂ q₂) := by
  have hsub : doubleScaledDomain D A hcard lam ⊆ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlam_le
  have hU_open : IsOpen (doubleScaledDomain D A hcard lam) := isOpen_doubleScaledDomain D A hcard hlam1
  have hq₁_dom : q₁ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub (hq₁.mem_doubleScaledDomain hlam1)
  have hq₂_dom : q₂ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub (hq₂.mem_doubleScaledDomain hlam1)
  have hωinf_q₁ : data.omega_inf q₁ ≠ 0 := data.homega_inf_ne_zero q₁ hq₁_dom
  have hωinf_q₂ : data.omega_inf q₂ ≠ 0 := data.homega_inf_ne_zero q₂ hq₂_dom
  have hω_q₁q₂ : data.omega q₁ q₂ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₂ hq₂ q₁ (hq₁.mem_doubleScaledDomain hlam1) hq₁₂
  have hω_q₂q₁ : data.omega q₂ q₁ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₁ hq₁ q₂ (hq₂.mem_doubleScaledDomain hlam1) hq₁₂.symm
  let c_vec : Fin (A.card - 1) → ℂ := fun k => -data.abel_inf q₁ k - data.abel_inf q₂ k
  let LHS : ℂ → ℂ := fun z => data.q_Sch q₁ * data.S_Sch z q₂ - data.q_Sch q₂ * data.S_Sch z q₁
  let RHS : ℂ → ℂ := fun z =>
    (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
      (data.omega_inf z * data.omega q₂ q₁) /
      (data.omega_inf q₁ * data.omega_inf q₂ * data.omega z q₁ * data.omega z q₂)
  have hnum_diff : DifferentiableOn ℂ
      (fun z => (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega_inf z * data.omega q₂ q₁))
      (doubleScaledDomain D A hcard lam) :=
    (((data.differentiableOn_theta_add_abel_inf c_vec).mono hsub).div_const _).fun_mul
      ((data.homega_inf_diff.mono hsub).mul_const _)
  -- Pole cancellation at `q₁`
  have hR₁ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₂}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂}, R z = LHS z - RHS z := by
    let U₀ := doubleScaledDomain D A hcard lam \ {q₂}
    let G₁ : ℂ → ℂ := fun z =>
      (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega_inf z * data.omega q₂ q₁) /
        (data.omega_inf q₁ * data.omega_inf q₂ * data.omega z q₂)
    have hG₁_diff : DifferentiableOn ℂ G₁ U₀ := by
      have hden : DifferentiableOn ℂ (fun z => data.omega_inf q₁ * data.omega_inf q₂ * data.omega z q₂) U₀ :=
        (differentiableOn_const _).fun_mul ((data.homega_diff q₂ hq₂_dom).mono (Set.sdiff_subset.trans hsub))
      intro z hz
      exact ((hnum_diff.mono Set.sdiff_subset) z hz).div (hden z hz)
        (mul_ne_zero (mul_ne_zero hωinf_q₁ hωinf_q₂)
          (data.homega_ne_zero hlam1 hlam_le q₂ hq₂ z hz.1 hz.2))
    have hG₁_val : G₁ q₁ = -data.q_Sch q₂ := by
      dsimp only [G₁, q_Sch]
      have hab : (fun k => c_vec k + data.abel_inf q₁ k) = -data.abel_inf q₂ := by
        ext k; dsimp only [c_vec, Pi.neg_apply]; ring
      rw [hab, show data.theta (-data.abel_inf q₂) = data.theta (data.abel_inf q₂) from
        thetaZero_neg data.T (data.abel_inf q₂), data.homega_skew q₁ hq₁_dom q₂ hq₂_dom]
      field_simp [data.theta_zero_ne_zero, hωinf_q₁, hωinf_q₂, hω_q₁q₂]
    obtain ⟨R, hR_diff, hR_eq⟩ := data.exists_holomorphic_pole_cancel hlam1 hlam_le
      (hU_open.sdiff isClosed_singleton) Set.sdiff_subset
      ⟨hq₁.mem_doubleScaledDomain hlam1, hq₁₂⟩ hq₁
      (f₁ := LHS) (f₂ := RHS)
      (H₁ := fun z => data.q_Sch q₁ * data.S_Sch z q₂)
      (G := G₁)
      ((differentiableOn_const _).fun_mul (data.S_Sch_diff hlam1 hlam_le hq₂))
      hG₁_diff hG₁_val
      (fun z _ => by dsimp only [LHS]; ring)
      (fun z _ => by dsimp only [RHS, G₁]; ring)
    exact ⟨R, hR_diff, fun z hz => hR_eq z ⟨⟨hz.1, fun h => hz.2 (Or.inr h)⟩, fun h => hz.2 (Or.inl h)⟩⟩
  -- Pole cancellation at `q₂`
  have hR₂ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₁}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂}, R z = LHS z - RHS z := by
    let U₀ := doubleScaledDomain D A hcard lam \ {q₁}
    let G₂ : ℂ → ℂ := fun z =>
      (data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega_inf z * data.omega q₂ q₁) /
        (data.omega_inf q₁ * data.omega_inf q₂ * data.omega z q₁)
    have hG₂_diff : DifferentiableOn ℂ G₂ U₀ := by
      have hden : DifferentiableOn ℂ (fun z => data.omega_inf q₁ * data.omega_inf q₂ * data.omega z q₁) U₀ :=
        (differentiableOn_const _).fun_mul ((data.homega_diff q₁ hq₁_dom).mono (Set.sdiff_subset.trans hsub))
      intro z hz
      exact ((hnum_diff.mono Set.sdiff_subset) z hz).div (hden z hz)
        (mul_ne_zero (mul_ne_zero hωinf_q₁ hωinf_q₂)
          (data.homega_ne_zero hlam1 hlam_le q₁ hq₁ z hz.1 hz.2))
    have hG₂_val : G₂ q₂ = data.q_Sch q₁ := by
      dsimp only [G₂, q_Sch]
      have hab : (fun k => c_vec k + data.abel_inf q₂ k) = -data.abel_inf q₁ := by
        ext k; dsimp only [c_vec, Pi.neg_apply]; ring
      rw [hab, show data.theta (-data.abel_inf q₁) = data.theta (data.abel_inf q₁) from
        thetaZero_neg data.T (data.abel_inf q₁)]
      field_simp [data.theta_zero_ne_zero, hωinf_q₁, hωinf_q₂, hω_q₂q₁]
    obtain ⟨R, hR_diff, hR_eq⟩ := data.exists_holomorphic_pole_cancel hlam1 hlam_le
      (hU_open.sdiff isClosed_singleton) Set.sdiff_subset
      ⟨hq₂.mem_doubleScaledDomain hlam1, hq₁₂.symm⟩ hq₂
      (f₁ := LHS) (f₂ := RHS)
      (H₁ := fun z => -(data.q_Sch q₂ * data.S_Sch z q₁))
      (G := G₂)
      (((differentiableOn_const _).fun_mul (data.S_Sch_diff hlam1 hlam_le hq₁)).neg)
      hG₂_diff hG₂_val
      (fun z _ => by dsimp only [LHS]; ring)
      (fun z _ => by dsimp only [RHS, G₂]; ring)
    exact ⟨R, hR_diff, fun z hz => hR_eq z ⟨⟨hz.1, fun h => hz.2 (Or.inl h)⟩, fun h => hz.2 (Or.inr h)⟩⟩
  -- `O(1/‖z‖)` decay at `∞`
  have hLHS_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖LHS z‖ ≤ C / ‖z‖ := by
    obtain ⟨C₁, R₁, h₁⟩ := data.S_Sch_isBigO_inv hq₁_dom
    obtain ⟨C₂, R₂, h₂⟩ := data.S_Sch_isBigO_inv hq₂_dom
    refine ⟨max C₂ 0 * ‖data.q_Sch q₁‖ + max C₁ 0 * ‖data.q_Sch q₂‖, max (max R₁ R₂) 1, fun z hz => ?_⟩
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hz)
    have h1z : ‖data.S_Sch z q₁‖ ≤ max C₁ 0 / ‖z‖ :=
      le_trans (h₁ z (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hz))
        (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
    have h2z : ‖data.S_Sch z q₂‖ ≤ max C₂ 0 / ‖z‖ :=
      le_trans (h₂ z (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz))
        (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
    dsimp only [LHS]
    calc
      ‖data.q_Sch q₁ * data.S_Sch z q₂ - data.q_Sch q₂ * data.S_Sch z q₁‖
          ≤ ‖data.q_Sch q₁‖ * ‖data.S_Sch z q₂‖ + ‖data.q_Sch q₂‖ * ‖data.S_Sch z q₁‖ :=
            (norm_sub_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ ‖data.q_Sch q₁‖ * (max C₂ 0 / ‖z‖) + ‖data.q_Sch q₂‖ * (max C₁ 0 / ‖z‖) :=
            add_le_add (mul_le_mul_of_nonneg_left h2z (norm_nonneg _))
              (mul_le_mul_of_nonneg_left h1z (norm_nonneg _))
      _ = (max C₂ 0 * ‖data.q_Sch q₁‖ + max C₁ 0 * ‖data.q_Sch q₂‖) / ‖z‖ := by ring
  have hRHS_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖RHS z‖ ≤ C / ‖z‖ := by
    obtain ⟨Mθ, hMθ, Rθ, hRθ⟩ := data.theta_add_abel_inf_bounded_infty c_vec
    obtain ⟨Mω, hMω, Rω, hRω⟩ := data.omega_inf_bounded_infty
    obtain ⟨c₁, hc₁, R₁, hR₁⟩ := data.omega_lower_bound_infty hq₁_dom
    obtain ⟨c₂, hc₂, R₂, hR₂⟩ := data.omega_lower_bound_infty hq₂_dom
    let K : ℝ := (Mθ / ‖data.theta 0‖) * (Mω * ‖data.omega q₂ q₁‖) /
      (‖data.omega_inf q₁‖ * ‖data.omega_inf q₂‖ * c₁ * c₂)
    refine ⟨K, max (max Rθ Rω) (max (max R₁ R₂) 1), fun z hz => ?_⟩
    have hzL : max Rθ Rω ≤ ‖z‖ := le_trans (le_max_left _ _) hz
    have hzR : max (max R₁ R₂) 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
    have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hzR
    have hzpos : 0 < ‖z‖ := by linarith
    have hzRθ : Rθ ≤ ‖z‖ := le_trans (le_max_left _ _) hzL
    have hzRω : Rω ≤ ‖z‖ := le_trans (le_max_right _ _) hzL
    have hzR₁ : R₁ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hzR
    have hzR₂ : R₂ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hzR
    dsimp only [RHS]
    rw [norm_div, norm_mul, norm_div, norm_mul, norm_mul, norm_mul, norm_mul]
    have hnum_le : ‖data.theta (fun k => c_vec k + data.abel_inf z k)‖ / ‖data.theta 0‖ *
        (‖data.omega_inf z‖ * ‖data.omega q₂ q₁‖) ≤
        (Mθ / ‖data.theta 0‖) * (Mω * ‖data.omega q₂ q₁‖) :=
      mul_le_mul (div_le_div_of_nonneg_right (hRθ z hzRθ) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right (hRω z hzRω) (norm_nonneg _))
        (by positivity) (by positivity)
    have hden_ge : ‖data.omega_inf q₁‖ * ‖data.omega_inf q₂‖ * (c₁ * ‖z‖) * (c₂ * ‖z‖) ≤
        ‖data.omega_inf q₁‖ * ‖data.omega_inf q₂‖ * ‖data.omega z q₁‖ * ‖data.omega z q₂‖ := by
      have hmul : (c₁ * ‖z‖) * (c₂ * ‖z‖) ≤ ‖data.omega z q₁‖ * ‖data.omega z q₂‖ :=
        mul_le_mul (hR₁ z hzR₁) (hR₂ z hzR₂) (by positivity) (norm_nonneg _)
      have h1 := mul_le_mul_of_nonneg_left hmul
        (mul_nonneg (norm_nonneg (data.omega_inf q₁)) (norm_nonneg (data.omega_inf q₂)))
      linarith
    have hden_pos : 0 < ‖data.omega_inf q₁‖ * ‖data.omega_inf q₂‖ * (c₁ * ‖z‖) * (c₂ * ‖z‖) :=
      mul_pos (mul_pos (mul_pos (norm_pos_iff.mpr hωinf_q₁) (norm_pos_iff.mpr hωinf_q₂))
        (mul_pos hc₁ hzpos)) (mul_pos hc₂ hzpos)
    have hsq_ge : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
    calc
      ‖data.theta (fun k => c_vec k + data.abel_inf z k)‖ / ‖data.theta 0‖ *
          (‖data.omega_inf z‖ * ‖data.omega q₂ q₁‖) /
          (‖data.omega_inf q₁‖ * ‖data.omega_inf q₂‖ * ‖data.omega z q₁‖ * ‖data.omega z q₂‖)
          ≤ (Mθ / ‖data.theta 0‖) * (Mω * ‖data.omega q₂ q₁‖) /
              (‖data.omega_inf q₁‖ * ‖data.omega_inf q₂‖ * (c₁ * ‖z‖) * (c₂ * ‖z‖)) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = K / ‖z‖ ^ 2 := by
            dsimp only [K]
            field_simp [hzpos.ne', hc₁.ne', hc₂.ne', (norm_pos_iff.mpr hωinf_q₁).ne',
              (norm_pos_iff.mpr hωinf_q₂).ne', (norm_pos_iff.mpr data.theta_zero_ne_zero).ne']
      _ ≤ K / ‖z‖ := div_le_div_of_nonneg_left (by positivity) hzpos hsq_ge
  -- Automorphy on `∂D_k`
  have hauto_LHS : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      LHS (data.θ_map k ζ) * data.χ_map k ζ = LHS ζ := by
    intro k θ ζ
    dsimp only [LHS]
    have h1 := data.S_Sch_automorphic k θ hq₁_dom
    have h2 := data.S_Sch_automorphic k θ hq₂_dom
    dsimp only at h1 h2
    calc
      (data.q_Sch q₁ * data.S_Sch (data.θ_map k ζ) q₂ -
          data.q_Sch q₂ * data.S_Sch (data.θ_map k ζ) q₁) * data.χ_map k ζ
          = data.q_Sch q₁ * (data.S_Sch (data.θ_map k ζ) q₂ * data.χ_map k ζ) -
            data.q_Sch q₂ * (data.S_Sch (data.θ_map k ζ) q₁ * data.χ_map k ζ) := by ring
      _ = data.q_Sch q₁ * data.S_Sch ζ q₂ - data.q_Sch q₂ * data.S_Sch ζ q₁ := by rw [h1, h2]
  have hauto_RHS : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      RHS (data.θ_map k ζ) * data.χ_map k ζ = RHS ζ := by
    intro k θ ζ
    dsimp only [RHS]
    have hθ_sh := data.theta_add_abel_inf_shift c_vec k θ
    have hωinf_sh := data.homega_inf_shift k θ
    have hω_q₁_sh := data.homega_shift k θ q₁ hq₁_dom
    have hω_q₂_sh := data.homega_shift k θ q₂ hq₂_dom
    have hne₁ := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₁ (sfaActiveIdx_mem A hcard k) θ).1
    have hne₂ := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₂ (sfaActiveIdx_mem A hcard k) θ).1
    have hζ_mem : ζ ∈ doubleScaledDomain D A hcard lam :=
      radialPoint_mem_doubleScaledDomain D A hcard hlam1 (sfaActiveIdx_mem A hcard k) θ
    have hω_ζq₁ : data.omega ζ q₁ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₁ hq₁ ζ hζ_mem hne₁
    have hω_ζq₂ : data.omega ζ q₂ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₂ hq₂ ζ hζ_mem hne₂
    have hχ_ne : data.χ_map k ζ ≠ 0 := by
      rw [data.hχ_bdry k θ]
      refine div_ne_zero (Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne')
        (mul_ne_zero (Complex.exp_ne_zero _) ?_)
      intro h0
      have hsub0 : radialPoint D (sfaActiveIdx A hcard k) θ 0 = D.center (sfaRefIdx A hcard) :=
        sub_eq_zero.mp ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp h0)
      have hdist_eq : dist (D.center (sfaActiveIdx A hcard k)) (D.center (sfaRefIdx A hcard)) =
          D.radius (sfaActiveIdx A hcard k) := by
        rw [← hsub0, dist_comm, dist_eq_norm, radialPoint, add_zero, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hsep := D.disjoint (sfaActiveIdx A hcard k) (sfaRefIdx A hcard) (sfaActiveIdx_ne_sfaRefIdx A hcard k)
      linarith [D.radius_pos (sfaRefIdx A hcard)]
    dsimp only [ζ] at hθ_sh hωinf_sh hω_q₁_sh hω_q₂_sh hω_ζq₁ hω_ζq₂ hχ_ne ⊢
    rw [hθ_sh, hωinf_sh, hω_q₁_sh, hω_q₂_sh]
    set z0 := radialPoint D (sfaActiveIdx A hcard k) θ 0
    set E₁ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (c_vec k + data.abel_inf z0 k))
    set E₂ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * data.abel_inf z0 k)
    set E₃ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf z0 k - data.abel_inf q₁ k))
    set E₄ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf z0 k - data.abel_inf q₂ k))
    have hE_eq : E₁ * E₂ = E₃ * E₄ := by
      dsimp only [E₁, E₂, E₃, E₄, c_vec]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hE₃ : E₃ ≠ 0 := Complex.exp_ne_zero _
    have hE₄ : E₄ ≠ 0 := Complex.exp_ne_zero _
    field_simp [hχ_ne, hE₃, hE₄, data.theta_zero_ne_zero, hωinf_q₁, hωinf_q₂, hω_ζq₁, hω_ζq₂]
    linear_combination (data.theta (fun j => c_vec j + data.abel_inf z0 j) *
      data.omega_inf z0) * hE_eq
  have heq := data.eq_of_matching_two_poles_automorphic hlam1 hq₁ hq₂ hq₁₂ hR₁ hR₂
    hLHS_inf hRHS_inf hauto_LHS hauto_RHS p₂ hp₂ hp₂q₁ hp₂q₂
  rw [Matrix.det_fin_two_of]
  have harg : (fun k => c_vec k + data.abel_inf p₂ k) =
      fun k => data.abel_inf p₂ k - data.abel_inf q₁ k - data.abel_inf q₂ k := by
    ext k; dsimp only [c_vec]; ring
  simpa only [LHS, RHS, harg] using heq

/-- **`∞`-Normalized `m = 3` Fay Determinant Identity** (`p₁` finite, `p₂ = ∞`, `p₃` finite):
proved inductively from `fay_det_m2_inf` and `h0_vanishing_automorphic` without taking any limit. -/
theorem fay_det_m3_inf (data : SchottkyFayData D A hcard) {lam : ℝ}
    (hlam1 : 1 < lam) (hlam_le : lam ≤ data.lam₀)
    {p₁ p₃ q₁ q₂ q₃ : ℂ}
    (hp₁ : p₁ ∈ doubleScaledDomain D A hcard lam)
    (hp₃ : p₃ ∈ doubleScaledDomain D A hcard lam)
    (hq₁ : IsInteriorAtScale D A hcard lam q₁)
    (hq₂ : IsInteriorAtScale D A hcard lam q₂)
    (hq₃ : IsInteriorAtScale D A hcard lam q₃)
    (hq₁₂ : q₁ ≠ q₂) (hq₁₃ : q₁ ≠ q₃) (hq₂₃ : q₂ ≠ q₃)
    (hp₁q₁ : p₁ ≠ q₁) (hp₁q₂ : p₁ ≠ q₂) (hp₁q₃ : p₁ ≠ q₃)
    (hp₃q₁ : p₃ ≠ q₁) (hp₃q₂ : p₃ ≠ q₂) (hp₃q₃ : p₃ ≠ q₃) :
    (!![data.S_Sch p₁ q₁, data.S_Sch p₁ q₂, data.S_Sch p₁ q₃;
        data.q_Sch q₁,    data.q_Sch q₂,    data.q_Sch q₃;
        data.S_Sch p₃ q₁, data.S_Sch p₃ q₂, data.S_Sch p₃ q₃] : Matrix (Fin 3) (Fin 3) ℂ).det =
      -(data.theta (fun k => data.abel_inf p₁ k + data.abel_inf p₃ k -
          data.abel_inf q₁ k - data.abel_inf q₂ k - data.abel_inf q₃ k) / data.theta 0) *
        (data.omega_inf p₁ * data.omega p₁ p₃ * data.omega_inf p₃ *
         data.omega q₂ q₁ * data.omega q₃ q₁ * data.omega q₃ q₂) /
        (data.omega p₁ q₁ * data.omega p₁ q₂ * data.omega p₁ q₃ *
         data.omega_inf q₁ * data.omega_inf q₂ * data.omega_inf q₃ *
         data.omega p₃ q₁ * data.omega p₃ q₂ * data.omega p₃ q₃) := by
  have hsub : doubleScaledDomain D A hcard lam ⊆ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlam_le
  have hU_open : IsOpen (doubleScaledDomain D A hcard lam) := isOpen_doubleScaledDomain D A hcard hlam1
  have hp₃_dom : p₃ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub hp₃
  have hq₁_dom : q₁ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub (hq₁.mem_doubleScaledDomain hlam1)
  have hq₂_dom : q₂ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub (hq₂.mem_doubleScaledDomain hlam1)
  have hq₃_dom : q₃ ∈ doubleScaledDomain D A hcard data.lam₀ := hsub (hq₃.mem_doubleScaledDomain hlam1)
  have hωinf_q₁ : data.omega_inf q₁ ≠ 0 := data.homega_inf_ne_zero q₁ hq₁_dom
  have hωinf_q₂ : data.omega_inf q₂ ≠ 0 := data.homega_inf_ne_zero q₂ hq₂_dom
  have hωinf_q₃ : data.omega_inf q₃ ≠ 0 := data.homega_inf_ne_zero q₃ hq₃_dom
  have hω_p₃q₁ : data.omega p₃ q₁ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₁ hq₁ p₃ hp₃ hp₃q₁
  have hω_p₃q₂ : data.omega p₃ q₂ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₂ hq₂ p₃ hp₃ hp₃q₂
  have hω_p₃q₃ : data.omega p₃ q₃ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₃ hq₃ p₃ hp₃ hp₃q₃
  have hω_q₁q₂ : data.omega q₁ q₂ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₂ hq₂ q₁ (hq₁.mem_doubleScaledDomain hlam1) hq₁₂
  have hω_q₁q₃ : data.omega q₁ q₃ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₃ hq₃ q₁ (hq₁.mem_doubleScaledDomain hlam1) hq₁₃
  have hω_q₂q₁ : data.omega q₂ q₁ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₁ hq₁ q₂ (hq₂.mem_doubleScaledDomain hlam1) hq₁₂.symm
  have hω_q₂q₃ : data.omega q₂ q₃ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₃ hq₃ q₂ (hq₂.mem_doubleScaledDomain hlam1) hq₂₃
  have hω_q₃q₁ : data.omega q₃ q₁ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₁ hq₁ q₃ (hq₃.mem_doubleScaledDomain hlam1) hq₁₃.symm
  have hω_q₃q₂ : data.omega q₃ q₂ ≠ 0 :=
    data.homega_ne_zero hlam1 hlam_le q₂ hq₂ q₃ (hq₃.mem_doubleScaledDomain hlam1) hq₂₃.symm
  let C₁ : ℂ := (!![data.q_Sch q₂, data.q_Sch q₃; data.S_Sch p₃ q₂, data.S_Sch p₃ q₃] :
    Matrix (Fin 2) (Fin 2) ℂ).det
  let C₂ : ℂ := (!![data.q_Sch q₁, data.q_Sch q₃; data.S_Sch p₃ q₁, data.S_Sch p₃ q₃] :
    Matrix (Fin 2) (Fin 2) ℂ).det
  let C₃ : ℂ := (!![data.q_Sch q₁, data.q_Sch q₂; data.S_Sch p₃ q₁, data.S_Sch p₃ q₂] :
    Matrix (Fin 2) (Fin 2) ℂ).det
  have hC₁ : C₁ = (data.theta (fun k => data.abel_inf p₃ k - data.abel_inf q₂ k - data.abel_inf q₃ k) /
        data.theta 0) *
      (data.omega_inf p₃ * data.omega q₃ q₂) /
      (data.omega_inf q₂ * data.omega_inf q₃ * data.omega p₃ q₂ * data.omega p₃ q₃) :=
    data.fay_det_m2_inf hlam1 hlam_le hp₃ hq₂ hq₃ hq₂₃ hp₃q₂ hp₃q₃
  have hC₂ : C₂ = (data.theta (fun k => data.abel_inf p₃ k - data.abel_inf q₁ k - data.abel_inf q₃ k) /
        data.theta 0) *
      (data.omega_inf p₃ * data.omega q₃ q₁) /
      (data.omega_inf q₁ * data.omega_inf q₃ * data.omega p₃ q₁ * data.omega p₃ q₃) :=
    data.fay_det_m2_inf hlam1 hlam_le hp₃ hq₁ hq₃ hq₁₃ hp₃q₁ hp₃q₃
  have hC₃ : C₃ = (data.theta (fun k => data.abel_inf p₃ k - data.abel_inf q₁ k - data.abel_inf q₂ k) /
        data.theta 0) *
      (data.omega_inf p₃ * data.omega q₂ q₁) /
      (data.omega_inf q₁ * data.omega_inf q₂ * data.omega p₃ q₁ * data.omega p₃ q₂) :=
    data.fay_det_m2_inf hlam1 hlam_le hp₃ hq₁ hq₂ hq₁₂ hp₃q₁ hp₃q₂
  let c_vec : Fin (A.card - 1) → ℂ := fun k =>
    data.abel_inf p₃ k - data.abel_inf q₁ k - data.abel_inf q₂ k - data.abel_inf q₃ k
  let D_const : ℂ :=
    data.omega_inf q₁ * data.omega_inf q₂ * data.omega_inf q₃ *
    data.omega p₃ q₁ * data.omega p₃ q₂ * data.omega p₃ q₃
  have hD_ne : D_const ≠ 0 := by
    dsimp only [D_const]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hωinf_q₁ hωinf_q₂) hωinf_q₃)
      hω_p₃q₁) hω_p₃q₂) hω_p₃q₃
  let N_const : ℂ := data.omega_inf p₃ * data.omega q₂ q₁ * data.omega q₃ q₁ * data.omega q₃ q₂
  let LHS : ℂ → ℂ := fun z => data.S_Sch z q₁ * C₁ - data.S_Sch z q₂ * C₂ + data.S_Sch z q₃ * C₃
  let RHS : ℂ → ℂ := fun z =>
    -(data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
      (data.omega_inf z * data.omega z p₃ * N_const) /
      (data.omega z q₁ * data.omega z q₂ * data.omega z q₃ * D_const)
  have hnum_diff : DifferentiableOn ℂ
      (fun z => -(data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega_inf z * data.omega z p₃ * N_const))
      (doubleScaledDomain D A hcard lam) :=
    ((((data.differentiableOn_theta_add_abel_inf c_vec).mono hsub).div_const _).neg).fun_mul
      (((data.homega_inf_diff.mono hsub).fun_mul
        ((data.homega_diff p₃ hp₃_dom).mono hsub)).mul_const _)
  -- Pole cancellation at `q₁`
  have hR₁ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₂, q₃}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂, q₃}, R z = LHS z - RHS z := by
    let U₀ := doubleScaledDomain D A hcard lam \ {q₂, q₃}
    let G₁ : ℂ → ℂ := fun z =>
      -(data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega_inf z * data.omega z p₃ * N_const) /
        (data.omega z q₂ * data.omega z q₃ * D_const)
    have hG₁_diff : DifferentiableOn ℂ G₁ U₀ := by
      have hden : DifferentiableOn ℂ (fun z => data.omega z q₂ * data.omega z q₃ * D_const) U₀ :=
        ((((data.homega_diff q₂ hq₂_dom).mono (Set.sdiff_subset.trans hsub)).fun_mul
          ((data.homega_diff q₃ hq₃_dom).mono (Set.sdiff_subset.trans hsub))).mul_const _)
      intro z hz
      exact ((hnum_diff.mono Set.sdiff_subset) z hz).div (hden z hz)
        (mul_ne_zero (mul_ne_zero
          (data.homega_ne_zero hlam1 hlam_le q₂ hq₂ z hz.1 (fun h => hz.2 (Or.inl h)))
          (data.homega_ne_zero hlam1 hlam_le q₃ hq₃ z hz.1 (fun h => hz.2 (Or.inr h)))) hD_ne)
    have hG₁_val : G₁ q₁ = C₁ := by
      rw [hC₁]
      dsimp only [G₁, N_const, D_const]
      have hab : (fun k => c_vec k + data.abel_inf q₁ k) =
          fun k => data.abel_inf p₃ k - data.abel_inf q₂ k - data.abel_inf q₃ k := by
        ext k; dsimp only [c_vec]; ring
      rw [hab, data.homega_skew p₃ hp₃_dom q₁ hq₁_dom,
        data.homega_skew q₁ hq₁_dom q₂ hq₂_dom, data.homega_skew q₁ hq₁_dom q₃ hq₃_dom]
      field_simp [data.theta_zero_ne_zero, hωinf_q₁, hωinf_q₂, hωinf_q₃,
        hω_p₃q₁, hω_p₃q₂, hω_p₃q₃, hω_q₁q₂, hω_q₁q₃]
    have hH₁_diff : DifferentiableOn ℂ (fun z => -(data.S_Sch z q₂ * C₂) + data.S_Sch z q₃ * C₃) U₀ :=
      ((((data.S_Sch_diff hlam1 hlam_le hq₂).mono (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩)).mul_const _).neg).add
        (((data.S_Sch_diff hlam1 hlam_le hq₃).mono (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inr h)⟩)).mul_const _)
    obtain ⟨R, hR_diff, hR_eq⟩ := data.exists_holomorphic_pole_cancel hlam1 hlam_le
      (hU_open.sdiff (isClosed_singleton.union isClosed_singleton)) Set.sdiff_subset
      ⟨hq₁.mem_doubleScaledDomain hlam1, by simp [hq₁₂, hq₁₃]⟩ hq₁
      (f₁ := LHS) (f₂ := RHS) hH₁_diff hG₁_diff hG₁_val
      (fun z _ => by dsimp only [LHS]; ring)
      (fun z _ => by dsimp only [RHS, G₁]; ring)
    exact ⟨R, hR_diff, fun z hz => hR_eq z ⟨⟨hz.1, by intro h; rcases h with rfl | rfl <;> exact hz.2 (by simp)⟩,
      fun h => hz.2 (Or.inl h)⟩⟩
  -- Pole cancellation at `q₂`
  have hR₂ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₁, q₃}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂, q₃}, R z = LHS z - RHS z := by
    let U₀ := doubleScaledDomain D A hcard lam \ {q₁, q₃}
    let G₂ : ℂ → ℂ := fun z =>
      -(data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega_inf z * data.omega z p₃ * N_const) /
        (data.omega z q₁ * data.omega z q₃ * D_const)
    have hG₂_diff : DifferentiableOn ℂ G₂ U₀ := by
      have hden : DifferentiableOn ℂ (fun z => data.omega z q₁ * data.omega z q₃ * D_const) U₀ :=
        ((((data.homega_diff q₁ hq₁_dom).mono (Set.sdiff_subset.trans hsub)).fun_mul
          ((data.homega_diff q₃ hq₃_dom).mono (Set.sdiff_subset.trans hsub))).mul_const _)
      intro z hz
      exact ((hnum_diff.mono Set.sdiff_subset) z hz).div (hden z hz)
        (mul_ne_zero (mul_ne_zero
          (data.homega_ne_zero hlam1 hlam_le q₁ hq₁ z hz.1 (fun h => hz.2 (Or.inl h)))
          (data.homega_ne_zero hlam1 hlam_le q₃ hq₃ z hz.1 (fun h => hz.2 (Or.inr h)))) hD_ne)
    have hG₂_val : G₂ q₂ = -C₂ := by
      rw [hC₂]
      dsimp only [G₂, N_const, D_const]
      have hab : (fun k => c_vec k + data.abel_inf q₂ k) =
          fun k => data.abel_inf p₃ k - data.abel_inf q₁ k - data.abel_inf q₃ k := by
        ext k; dsimp only [c_vec]; ring
      rw [hab, data.homega_skew p₃ hp₃_dom q₂ hq₂_dom, data.homega_skew q₂ hq₂_dom q₃ hq₃_dom]
      field_simp [data.theta_zero_ne_zero, hωinf_q₁, hωinf_q₂, hωinf_q₃,
        hω_p₃q₁, hω_p₃q₂, hω_p₃q₃, hω_q₂q₁, hω_q₂q₃]
    have hH₂_diff : DifferentiableOn ℂ (fun z => data.S_Sch z q₁ * C₁ + data.S_Sch z q₃ * C₃) U₀ :=
      (((data.S_Sch_diff hlam1 hlam_le hq₁).mono (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩)).mul_const _).add
        (((data.S_Sch_diff hlam1 hlam_le hq₃).mono (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inr h)⟩)).mul_const _)
    obtain ⟨R, hR_diff, hR_eq⟩ := data.exists_holomorphic_pole_cancel hlam1 hlam_le
      (hU_open.sdiff (isClosed_singleton.union isClosed_singleton)) Set.sdiff_subset
      ⟨hq₂.mem_doubleScaledDomain hlam1, by simp [hq₁₂.symm, hq₂₃]⟩ hq₂
      (f₁ := LHS) (f₂ := RHS) hH₂_diff hG₂_diff hG₂_val
      (fun z _ => by dsimp only [LHS]; ring)
      (fun z _ => by dsimp only [RHS, G₂]; ring)
    exact ⟨R, hR_diff, fun z hz => hR_eq z ⟨⟨hz.1, by intro h; rcases h with rfl | rfl <;> exact hz.2 (by simp)⟩,
      fun h => hz.2 (Or.inr (Or.inl h))⟩⟩
  -- Pole cancellation at `q₃`
  have hR₃ : ∃ R : ℂ → ℂ, DifferentiableOn ℂ R (doubleScaledDomain D A hcard lam \ {q₁, q₂}) ∧
      ∀ z ∈ doubleScaledDomain D A hcard lam \ {q₁, q₂, q₃}, R z = LHS z - RHS z := by
    let U₀ := doubleScaledDomain D A hcard lam \ {q₁, q₂}
    let G₃ : ℂ → ℂ := fun z =>
      -(data.theta (fun k => c_vec k + data.abel_inf z k) / data.theta 0) *
        (data.omega_inf z * data.omega z p₃ * N_const) /
        (data.omega z q₁ * data.omega z q₂ * D_const)
    have hG₃_diff : DifferentiableOn ℂ G₃ U₀ := by
      have hden : DifferentiableOn ℂ (fun z => data.omega z q₁ * data.omega z q₂ * D_const) U₀ :=
        ((((data.homega_diff q₁ hq₁_dom).mono (Set.sdiff_subset.trans hsub)).fun_mul
          ((data.homega_diff q₂ hq₂_dom).mono (Set.sdiff_subset.trans hsub))).mul_const _)
      intro z hz
      exact ((hnum_diff.mono Set.sdiff_subset) z hz).div (hden z hz)
        (mul_ne_zero (mul_ne_zero
          (data.homega_ne_zero hlam1 hlam_le q₁ hq₁ z hz.1 (fun h => hz.2 (Or.inl h)))
          (data.homega_ne_zero hlam1 hlam_le q₂ hq₂ z hz.1 (fun h => hz.2 (Or.inr h)))) hD_ne)
    have hG₃_val : G₃ q₃ = C₃ := by
      rw [hC₃]
      dsimp only [G₃, N_const, D_const]
      have hab : (fun k => c_vec k + data.abel_inf q₃ k) =
          fun k => data.abel_inf p₃ k - data.abel_inf q₁ k - data.abel_inf q₂ k := by
        ext k; dsimp only [c_vec]; ring
      rw [hab, data.homega_skew p₃ hp₃_dom q₃ hq₃_dom]
      field_simp [data.theta_zero_ne_zero, hωinf_q₁, hωinf_q₂, hωinf_q₃,
        hω_p₃q₁, hω_p₃q₂, hω_p₃q₃, hω_q₃q₁, hω_q₃q₂]
    have hH₃_diff : DifferentiableOn ℂ (fun z => data.S_Sch z q₁ * C₁ - data.S_Sch z q₂ * C₂) U₀ :=
      (((data.S_Sch_diff hlam1 hlam_le hq₁).mono (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inl h)⟩)).mul_const _).sub
        (((data.S_Sch_diff hlam1 hlam_le hq₂).mono (fun z hz => ⟨hz.1, fun h => hz.2 (Or.inr h)⟩)).mul_const _)
    obtain ⟨R, hR_diff, hR_eq⟩ := data.exists_holomorphic_pole_cancel hlam1 hlam_le
      (hU_open.sdiff (isClosed_singleton.union isClosed_singleton)) Set.sdiff_subset
      ⟨hq₃.mem_doubleScaledDomain hlam1, by simp [hq₁₃.symm, hq₂₃.symm]⟩ hq₃
      (f₁ := LHS) (f₂ := RHS) hH₃_diff hG₃_diff hG₃_val
      (fun z _ => by dsimp only [LHS]; ring)
      (fun z _ => by dsimp only [RHS, G₃]; ring)
    exact ⟨R, hR_diff, fun z hz => hR_eq z ⟨⟨hz.1, by intro h; rcases h with rfl | rfl <;> exact hz.2 (by simp)⟩,
      fun h => hz.2 (Or.inr (Or.inr h))⟩⟩
  -- `O(1/‖z‖)` decay at `∞`
  have hLHS_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖LHS z‖ ≤ C / ‖z‖ := by
    obtain ⟨K₁, R₁, h₁⟩ := data.S_Sch_isBigO_inv hq₁_dom
    obtain ⟨K₂, R₂, h₂⟩ := data.S_Sch_isBigO_inv hq₂_dom
    obtain ⟨K₃, R₃, h₃⟩ := data.S_Sch_isBigO_inv hq₃_dom
    refine ⟨max K₁ 0 * ‖C₁‖ + max K₂ 0 * ‖C₂‖ + max K₃ 0 * ‖C₃‖,
      max (max (max R₁ R₂) R₃) 1, fun z hz => ?_⟩
    have hzpos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hz)
    have hz₁ : R₁ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hz
    have hz₂ : R₂ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hz
    have hz₃ : R₃ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hz
    have h1z : ‖data.S_Sch z q₁‖ ≤ max K₁ 0 / ‖z‖ :=
      le_trans (h₁ z hz₁) (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
    have h2z : ‖data.S_Sch z q₂‖ ≤ max K₂ 0 / ‖z‖ :=
      le_trans (h₂ z hz₂) (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
    have h3z : ‖data.S_Sch z q₃‖ ≤ max K₃ 0 / ‖z‖ :=
      le_trans (h₃ z hz₃) (div_le_div_of_nonneg_right (le_max_left _ _) hzpos.le)
    dsimp only [LHS]
    calc
      ‖data.S_Sch z q₁ * C₁ - data.S_Sch z q₂ * C₂ + data.S_Sch z q₃ * C₃‖
          ≤ ‖data.S_Sch z q₁ * C₁ - data.S_Sch z q₂ * C₂‖ + ‖data.S_Sch z q₃ * C₃‖ := norm_add_le _ _
      _ ≤ (‖data.S_Sch z q₁ * C₁‖ + ‖data.S_Sch z q₂ * C₂‖) + ‖data.S_Sch z q₃ * C₃‖ :=
            add_le_add (norm_sub_le _ _) le_rfl
      _ = ‖data.S_Sch z q₁‖ * ‖C₁‖ + ‖data.S_Sch z q₂‖ * ‖C₂‖ + ‖data.S_Sch z q₃‖ * ‖C₃‖ := by
            simp only [norm_mul]
      _ ≤ (max K₁ 0 / ‖z‖) * ‖C₁‖ + (max K₂ 0 / ‖z‖) * ‖C₂‖ + (max K₃ 0 / ‖z‖) * ‖C₃‖ :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_right h1z (norm_nonneg _))
              (mul_le_mul_of_nonneg_right h2z (norm_nonneg _)))
              (mul_le_mul_of_nonneg_right h3z (norm_nonneg _))
      _ = (max K₁ 0 * ‖C₁‖ + max K₂ 0 * ‖C₂‖ + max K₃ 0 * ‖C₃‖) / ‖z‖ := by ring
  have hRHS_inf : ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖RHS z‖ ≤ C / ‖z‖ := by
    obtain ⟨Mθ, hMθ, Rθ, hRθ⟩ := data.theta_add_abel_inf_bounded_infty c_vec
    obtain ⟨Mω, hMω, Rω, hRω⟩ := data.omega_inf_bounded_infty
    obtain ⟨Cp₃, hCp₃, Rp₃, hRp₃⟩ := data.omega_upper_bound_infty hp₃_dom
    obtain ⟨c₁, hc₁, R₁, hR₁⟩ := data.omega_lower_bound_infty hq₁_dom
    obtain ⟨c₂, hc₂, R₂, hR₂⟩ := data.omega_lower_bound_infty hq₂_dom
    obtain ⟨c₃, hc₃, R₃, hR₃⟩ := data.omega_lower_bound_infty hq₃_dom
    let K : ℝ := (Mθ / ‖data.theta 0‖) * (Mω * Cp₃ * ‖N_const‖) / (c₁ * c₂ * c₃ * ‖D_const‖)
    refine ⟨K, max (max (max Rθ Rω) Rp₃) (max (max (max R₁ R₂) R₃) 1), fun z hz => ?_⟩
    have hzL : max (max Rθ Rω) Rp₃ ≤ ‖z‖ := le_trans (le_max_left _ _) hz
    have hzR : max (max (max R₁ R₂) R₃) 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
    have hz1 : 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hzR
    have hzpos : 0 < ‖z‖ := by linarith
    have hzRθ : Rθ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hzL
    have hzRω : Rω ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hzL
    have hzRp₃ : Rp₃ ≤ ‖z‖ := le_trans (le_max_right _ _) hzL
    have hzR₁ : R₁ ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hzR
    have hzR₂ : R₂ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_trans (le_max_left _ _) (le_max_left _ _))) hzR
    have hzR₃ : R₃ ≤ ‖z‖ := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hzR
    have hnorm_RHS : ‖RHS z‖ =
        ‖data.theta (fun k => c_vec k + data.abel_inf z k)‖ / ‖data.theta 0‖ *
          (‖data.omega_inf z‖ * ‖data.omega z p₃‖ * ‖N_const‖) /
          (‖data.omega z q₁‖ * ‖data.omega z q₂‖ * ‖data.omega z q₃‖ * ‖D_const‖) := by
      dsimp only [RHS]
      rw [norm_div, norm_mul, norm_neg, norm_div,
        norm_mul (data.omega_inf z * data.omega z p₃) N_const, norm_mul (data.omega_inf z) (data.omega z p₃),
        norm_mul (data.omega z q₁ * data.omega z q₂ * data.omega z q₃) D_const,
        norm_mul (data.omega z q₁ * data.omega z q₂) (data.omega z q₃),
        norm_mul (data.omega z q₁) (data.omega z q₂)]
    rw [hnorm_RHS]
    have hnum_le : ‖data.theta (fun k => c_vec k + data.abel_inf z k)‖ / ‖data.theta 0‖ *
        (‖data.omega_inf z‖ * ‖data.omega z p₃‖ * ‖N_const‖) ≤
        (Mθ / ‖data.theta 0‖) * (Mω * (Cp₃ * ‖z‖) * ‖N_const‖) := by
      refine mul_le_mul
        (div_le_div_of_nonneg_right (hRθ z hzRθ) (norm_nonneg _))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (hRω z hzRω) (hRp₃ z hzRp₃) (norm_nonneg _) hMω.le)
          (norm_nonneg _))
        (by positivity) (by positivity)
    have hden_ge : c₁ * ‖z‖ * (c₂ * ‖z‖) * (c₃ * ‖z‖) * ‖D_const‖ ≤
        ‖data.omega z q₁‖ * ‖data.omega z q₂‖ * ‖data.omega z q₃‖ * ‖D_const‖ := by
      refine mul_le_mul_of_nonneg_right
        (mul_le_mul (mul_le_mul (hR₁ z hzR₁) (hR₂ z hzR₂) (by positivity) (norm_nonneg _))
          (hR₃ z hzR₃) (by positivity) (by positivity))
        (norm_nonneg _)
    have hden_pos : 0 < c₁ * ‖z‖ * (c₂ * ‖z‖) * (c₃ * ‖z‖) * ‖D_const‖ :=
      mul_pos (mul_pos (mul_pos (mul_pos hc₁ hzpos) (mul_pos hc₂ hzpos)) (mul_pos hc₃ hzpos))
        (norm_pos_iff.mpr hD_ne)
    have hsq_ge : ‖z‖ ≤ ‖z‖ ^ 2 := by nlinarith
    calc
      ‖data.theta (fun k => c_vec k + data.abel_inf z k)‖ / ‖data.theta 0‖ *
          (‖data.omega_inf z‖ * ‖data.omega z p₃‖ * ‖N_const‖) /
          (‖data.omega z q₁‖ * ‖data.omega z q₂‖ * ‖data.omega z q₃‖ * ‖D_const‖)
          ≤ (Mθ / ‖data.theta 0‖) * (Mω * (Cp₃ * ‖z‖) * ‖N_const‖) /
              (c₁ * ‖z‖ * (c₂ * ‖z‖) * (c₃ * ‖z‖) * ‖D_const‖) :=
            div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
      _ = K / ‖z‖ ^ 2 := by
            dsimp only [K]
            field_simp [hzpos.ne', hc₁.ne', hc₂.ne', hc₃.ne', (norm_pos_iff.mpr hD_ne).ne',
              (norm_pos_iff.mpr data.theta_zero_ne_zero).ne']
      _ ≤ K / ‖z‖ := div_le_div_of_nonneg_left (by positivity) hzpos hsq_ge
  -- Automorphy on `∂D_k`
  have hauto_LHS : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      LHS (data.θ_map k ζ) * data.χ_map k ζ = LHS ζ := by
    intro k θ ζ
    dsimp only [LHS]
    have h1 := data.S_Sch_automorphic k θ hq₁_dom
    have h2 := data.S_Sch_automorphic k θ hq₂_dom
    have h3 := data.S_Sch_automorphic k θ hq₃_dom
    dsimp only at h1 h2 h3
    calc
      (data.S_Sch (data.θ_map k ζ) q₁ * C₁ - data.S_Sch (data.θ_map k ζ) q₂ * C₂ +
          data.S_Sch (data.θ_map k ζ) q₃ * C₃) * data.χ_map k ζ
          = (data.S_Sch (data.θ_map k ζ) q₁ * data.χ_map k ζ) * C₁ -
            (data.S_Sch (data.θ_map k ζ) q₂ * data.χ_map k ζ) * C₂ +
            (data.S_Sch (data.θ_map k ζ) q₃ * data.χ_map k ζ) * C₃ := by ring
      _ = data.S_Sch ζ q₁ * C₁ - data.S_Sch ζ q₂ * C₂ + data.S_Sch ζ q₃ * C₃ := by
            rw [h1, h2, h3]
  have hauto_RHS : ∀ (k : Fin (A.card - 1)) (θ : ℝ),
      let ζ := radialPoint D (sfaActiveIdx A hcard k) θ 0
      RHS (data.θ_map k ζ) * data.χ_map k ζ = RHS ζ := by
    intro k θ ζ
    dsimp only [RHS]
    have hθ_sh := data.theta_add_abel_inf_shift c_vec k θ
    have hωinf_sh := data.homega_inf_shift k θ
    have hω_p₃_sh := data.homega_shift k θ p₃ hp₃_dom
    have hω_q₁_sh := data.homega_shift k θ q₁ hq₁_dom
    have hω_q₂_sh := data.homega_shift k θ q₂ hq₂_dom
    have hω_q₃_sh := data.homega_shift k θ q₃ hq₃_dom
    have hne₁ := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₁ (sfaActiveIdx_mem A hcard k) θ).1
    have hne₂ := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₂ (sfaActiveIdx_mem A hcard k) θ).1
    have hne₃ := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hq₃ (sfaActiveIdx_mem A hcard k) θ).1
    have hζ_mem : ζ ∈ doubleScaledDomain D A hcard lam :=
      radialPoint_mem_doubleScaledDomain D A hcard hlam1 (sfaActiveIdx_mem A hcard k) θ
    have hω_ζq₁ : data.omega ζ q₁ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₁ hq₁ ζ hζ_mem hne₁
    have hω_ζq₂ : data.omega ζ q₂ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₂ hq₂ ζ hζ_mem hne₂
    have hω_ζq₃ : data.omega ζ q₃ ≠ 0 := data.homega_ne_zero hlam1 hlam_le q₃ hq₃ ζ hζ_mem hne₃
    have hχ_ne : data.χ_map k ζ ≠ 0 := by
      rw [data.hχ_bdry k θ]
      refine div_ne_zero (Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne')
        (mul_ne_zero (Complex.exp_ne_zero _) ?_)
      intro h0
      have hsub0 : radialPoint D (sfaActiveIdx A hcard k) θ 0 = D.center (sfaRefIdx A hcard) :=
        sub_eq_zero.mp ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp h0)
      have hdist_eq : dist (D.center (sfaActiveIdx A hcard k)) (D.center (sfaRefIdx A hcard)) =
          D.radius (sfaActiveIdx A hcard k) := by
        rw [← hsub0, dist_comm, dist_eq_norm, radialPoint, add_zero, add_sub_cancel_left,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos _).le,
          Complex.norm_exp_ofReal_mul_I, mul_one]
      have hsep := D.disjoint (sfaActiveIdx A hcard k) (sfaRefIdx A hcard) (sfaActiveIdx_ne_sfaRefIdx A hcard k)
      linarith [D.radius_pos (sfaRefIdx A hcard)]
    dsimp only [ζ] at hθ_sh hωinf_sh hω_p₃_sh hω_q₁_sh hω_q₂_sh hω_q₃_sh hω_ζq₁ hω_ζq₂ hω_ζq₃ hχ_ne ⊢
    rw [hθ_sh, hωinf_sh, hω_p₃_sh, hω_q₁_sh, hω_q₂_sh, hω_q₃_sh]
    set z0 := radialPoint D (sfaActiveIdx A hcard k) θ 0
    set E₁ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (c_vec k + data.abel_inf z0 k))
    set E₂ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * data.abel_inf z0 k)
    set E₃ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf z0 k - data.abel_inf p₃ k))
    set F₁ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf z0 k - data.abel_inf q₁ k))
    set F₂ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf z0 k - data.abel_inf q₂ k))
    set F₃ := Complex.exp ((Real.pi : ℂ) * (data.T k k : ℂ) +
      2 * (Real.pi : ℂ) * Complex.I * (data.abel_inf z0 k - data.abel_inf q₃ k))
    have hE_eq : E₁ * E₂ * E₃ = F₁ * F₂ * F₃ := by
      dsimp only [E₁, E₂, E₃, F₁, F₂, F₃, c_vec]
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; ring
    have hF₁ : F₁ ≠ 0 := Complex.exp_ne_zero _
    have hF₂ : F₂ ≠ 0 := Complex.exp_ne_zero _
    have hF₃ : F₃ ≠ 0 := Complex.exp_ne_zero _
    field_simp [hχ_ne, hF₁, hF₂, hF₃, data.theta_zero_ne_zero, hω_ζq₁, hω_ζq₂, hω_ζq₃, hD_ne]
    linear_combination -(data.theta (fun j => c_vec j + data.abel_inf z0 j) *
      data.omega_inf z0 * data.omega z0 p₃ * N_const) * hE_eq
  have heq := data.eq_of_matching_three_poles_automorphic hlam1 hq₁ hq₂ hq₃ hq₁₂ hq₁₃ hq₂₃
    hR₁ hR₂ hR₃ hLHS_inf hRHS_inf hauto_LHS hauto_RHS p₁ hp₁ hp₁q₁ hp₁q₂ hp₁q₃
  have hdet3 : (!![data.S_Sch p₁ q₁, data.S_Sch p₁ q₂, data.S_Sch p₁ q₃;
      data.q_Sch q₁, data.q_Sch q₂, data.q_Sch q₃;
      data.S_Sch p₃ q₁, data.S_Sch p₃ q₂, data.S_Sch p₃ q₃] : Matrix (Fin 3) (Fin 3) ℂ).det =
      LHS p₁ := by
    simp only [Matrix.det_fin_three, Matrix.det_fin_two_of, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, LHS, C₁, C₂, C₃]
    ring
  rw [hdet3, heq]
  dsimp only [RHS, N_const, D_const]
  have harg : (fun k => c_vec k + data.abel_inf p₁ k) =
      fun k => data.abel_inf p₁ k + data.abel_inf p₃ k -
        data.abel_inf q₁ k - data.abel_inf q₂ k - data.abel_inf q₃ k := by
    ext k; dsimp only [c_vec]; ring
  rw [harg]
  ring

/-!
## Section 7: Exact `m = 3 / m = 2` Boundary Schur-Complement Ratio Identity
-/

/-- Prime-form cross-ratio `P_pf(z₁, z₂)` along the boundary tangent `z₁ = ζ + (ε/2) τ`,
`z₂ = ζ - (ε/2) τ`. -/
noncomputable def P_pf (data : SchottkyFayData D A hcard)
    (j : Fin n) (w : ℂ) (θ : ℝ) (ε : ℝ) : ℂ :=
  let ζ := radialPoint D j θ 0
  let τ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  let z₁ := ζ + ((ε / 2 : ℝ) : ℂ) * τ
  let z₂ := ζ + ((-ε / 2 : ℝ) : ℂ) * τ
  let z_n := D.center (sfaRefIdx A hcard)
  (data.omega_inf z₁ * data.omega z₁ z_n * data.omega z₂ w * data.omega z₂ (σ_n D A hcard w)) /
    (data.omega_inf z₂ * data.omega z₂ z_n * data.omega z₁ w * data.omega z₁ (σ_n D A hcard w))

/-- Exact inversion symmetry `P_pf(-ε) = (P_pf ε)⁻¹`, valid unconditionally for all `ε : ℝ`. -/
theorem P_pf_neg_eq_inv (data : SchottkyFayData D A hcard)
    (j : Fin n) (w : ℂ) (θ : ℝ) (ε : ℝ) :
    data.P_pf j w θ (-ε) = (data.P_pf j w θ ε)⁻¹ := by
  unfold P_pf
  rw [inv_div]
  have h1 : ((-ε / 2 : ℝ) : ℂ) = ((-ε / 2 : ℝ) : ℂ) := rfl
  have h2 : (-(-ε) / 2 : ℝ) = ε / 2 := by ring
  simp only [h2]

/-- Normalization `P_pf 0 = 1` at `ε = 0` for any `w ∉ D.unionSet A` and `j ∈ A`. -/
theorem P_pf_zero (data : SchottkyFayData D A hcard)
    {j : Fin n} (hj : j ∈ A) {w : ℂ} (hw : w ∉ D.unionSet A) (θ : ℝ) :
    data.P_pf j w θ 0 = 1 := by
  obtain ⟨lam_w, hlamw_1, _, hlamw_w⟩ := exists_scaling_factor_for_point D A hw
  let lam := min lam_w data.lam₀
  have hlam1 : 1 < lam := lt_min hlamw_1 data.hlam₀_1
  have hlam_le : lam ≤ data.lam₀ := min_le_right _ _
  have hlam_w : ∀ i ∈ A, lam * D.radius i < dist w (D.center i) := fun i hi =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (D.radius_pos i).le) (hlamw_w i hi)
  let ζ := radialPoint D j θ 0
  let z_n := D.center (sfaRefIdx A hcard)
  have hζ_mem : ζ ∈ doubleScaledDomain D A hcard lam :=
    radialPoint_mem_doubleScaledDomain D A hcard hlam1 hj θ
  have hζ_dom : ζ ∈ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlam_le hζ_mem
  have hw_int : IsInteriorAtScale D A hcard lam w := IsInteriorAtScale.of_compl hlam_w
  have hsig_int : IsInteriorAtScale D A hcard lam (σ_n D A hcard w) :=
    IsInteriorAtScale.σ_n_of_compl hlam1 hlam_w
  have hzn_int : IsInteriorAtScale D A hcard lam z_n := IsInteriorAtScale.refCenter D A hcard lam
  have hne_w : ζ ≠ w := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hw_int hj θ).1
  have hne_sig : ζ ≠ σ_n D A hcard w :=
    (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hsig_int hj θ).1
  have hne_zn : ζ ≠ z_n := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlam1 hzn_int hj θ).1
  have hden_ne : data.omega_inf ζ * data.omega ζ z_n * data.omega ζ w *
      data.omega ζ (σ_n D A hcard w) ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero (data.homega_inf_ne_zero ζ hζ_dom)
          (data.homega_ne_zero hlam1 hlam_le z_n hzn_int ζ hζ_mem hne_zn))
        (data.homega_ne_zero hlam1 hlam_le w hw_int ζ hζ_mem hne_w))
      (data.homega_ne_zero hlam1 hlam_le (σ_n D A hcard w) hsig_int ζ hζ_mem hne_sig)
  unfold P_pf
  simp only [zero_div, neg_zero, Complex.ofReal_zero, zero_mul, add_zero]
  exact div_self hden_ne

/-- Geometric lemma: for small `t ≠ 0`, the tangent perturbation `ζ + t τ` of `ζ ∈ ∂D_j` lies
strictly outside `D.unionSet A`. -/
lemma tangent_perturbation_notMem_unionSet {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[≠] (0 : ℝ),
      radialPoint D j θ 0 + (t : ℂ) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) ∉
        D.unionSet A := by
  let ζ := radialPoint D j θ 0
  let τ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  -- For every `i ∈ A \ {j}`, `dist ζ (D.center i) > D.radius i`, so an open neighborhood avoids `D_i`
  let U_other : Set ℂ := ⋂ i ∈ A.erase j, { z : ℂ | D.radius i < dist z (D.center i) }
  have hU_open : IsOpen U_other :=
    isOpen_biInter_finset fun i _ => isOpen_lt continuous_const (continuous_id.dist continuous_const)
  have hζ_in : ζ ∈ U_other := by
    simp only [U_other, Set.mem_iInter, Finset.mem_erase, Set.mem_ofPred_eq]
    intro i ⟨hij, _⟩
    have htri := dist_triangle (D.center i) ζ (D.center j)
    have hrad : dist ζ (D.center j) = D.radius j := by
      dsimp only [ζ]
      rw [dist_eq_norm, radialPoint, add_zero, add_sub_cancel_left, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (D.radius_pos j).le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hsep := D.disjoint i j hij
    rw [dist_comm (D.center i) ζ] at htri
    linarith
  have hcont : ContinuousAt (fun t : ℝ => ζ + (t : ℂ) * τ) 0 := by fun_prop
  have hpre : (fun t : ℝ => ζ + (t : ℂ) * τ) ⁻¹' U_other ∈ 𝓝 (0 : ℝ) :=
    hcont.preimage_mem_nhds (by simpa using hU_open.mem_nhds hζ_in)
  filter_upwards [nhdsWithin_le_nhds hpre, self_mem_nhdsWithin] with t ht ht_ne
  intro hmem
  simp only [DiskFamily.unionSet, DiskFamily.disk, Set.mem_iUnion, Metric.mem_closedBall,
    exists_prop] at hmem
  obtain ⟨i, hi, hle⟩ := hmem
  by_cases hij : i = j
  · subst hij
    have hsub : ζ + (t : ℂ) * τ - D.center i =
        ((D.radius i : ℂ) + (t : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
      dsimp only [ζ, τ, radialPoint]
      simp only [add_zero]; ring
    have hnorm_sq : dist (ζ + (t : ℂ) * τ) (D.center i) ^ 2 = D.radius i ^ 2 + t ^ 2 := by
      rw [dist_eq_norm, hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      simp [sq]
    have ht_sq : 0 < t ^ 2 := sq_pos_of_ne_zero ht_ne
    have hle_sq : dist (ζ + (t : ℂ) * τ) (D.center i) ^ 2 ≤ D.radius i ^ 2 := by
      nlinarith [dist_nonneg (x := ζ + (t : ℂ) * τ) (y := D.center i), D.radius_pos i]
    linarith
  · simp only [Set.mem_preimage, U_other, Set.mem_iInter, Finset.mem_erase, Set.mem_ofPred_eq] at ht
    linarith [ht i ⟨hij, hi⟩]

/-- Pure algebraic 2×2 determinant rescaling between `U(w)` and the `m = 2` Schottky matrix `F₂`. -/
private lemma det_U_eq_scale_mul_det_F2 {qw Hw r c : ℂ} (hr : r ≠ 0) (hc : c ≠ 0) :
    (U qw Hw).det =
      (-(r ^ 2) / c) *
        (!![qw, (c / r) * starRingEnd ℂ Hw;
            -(Hw / r), -(c / r ^ 2) * starRingEnd ℂ qw] : Matrix (Fin 2) (Fin 2) ℂ).det := by
  simp only [U, Matrix.det_fin_two_of]
  field_simp [hr, hc]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Pure algebraic 3×3 determinant rescaling between `M₃` and the `m = 3` Schottky matrix `F₃`. -/
private lemma det_M3_eq_scale_mul_det_F3 {L12 L1w S1w q2 H2 qw Hw r c : ℂ}
    (hr : r ≠ 0) (hc : c ≠ 0) :
    (!![L12, L1w, Complex.I * S1w;
        Complex.I * q2, Complex.I * qw, -starRingEnd ℂ Hw;
        -H2, -Hw, -Complex.I * starRingEnd ℂ qw] : Matrix (Fin 3) (Fin 3) ℂ).det =
      (-(r ^ 2) / c) *
        (!![L12, L1w, (c / r) * S1w;
            q2, qw, (c / r) * starRingEnd ℂ Hw;
            -(H2 / r), -(Hw / r), -(c / r ^ 2) * starRingEnd ℂ qw] : Matrix (Fin 3) (Fin 3) ℂ).det := by
  simp only [Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  field_simp [hr, hc]
  ring_nf
  rw [Complex.I_sq]
  ring

/-- Pure algebraic simplification of `(RHS₃_inf / RHS₂_inf) / S_Sch(z₁, z₂)`. -/
private lemma fay_m3_m2_ratio_algebra
    {t_eu t_e t_0 t_u ωi1 ωi2 ωiw ωis ωin ω12 ω1n ω1w ω1s ω2n ω2w ω2s ωnw ωns ωsw : ℂ}
    (ht0 : t_0 ≠ 0) (hte : t_e ≠ 0) (htu : t_u ≠ 0)
    (hω12 : ω12 ≠ 0) (hωi2 : ωi2 ≠ 0) (hωiw : ωiw ≠ 0) (hωis : ωis ≠ 0) (hωin : ωin ≠ 0)
    (hω1w : ω1w ≠ 0) (hω1s : ω1s ≠ 0) (hω2n : ω2n ≠ 0) (hωnw : ωnw ≠ 0) (hωns : ωns ≠ 0)
    (hωsw : ωsw ≠ 0) :
    (-(t_eu / t_0) * (ωi1 * ω1n * ωin * (-ω2w) * (-ω2s) * ωsw) /
      (ω12 * ω1w * ω1s * ωi2 * ωiw * ωis * (-ω2n) * ωnw * ωns) /
      ((t_e / t_0) * (ωin * ωsw) / (ωiw * ωis * ωnw * ωns))) /
      (t_u / (t_0 * ω12)) =
    (t_eu / t_e) * (t_0 / t_u) * ((ωi1 * ω1n * ω2w * ω2s) / (ωi2 * ω2n * ω1w * ω1s)) := by
  field_simp [ht0, hte, htu, hω12, hωi2, hωiw, hωis, hωin, hω1w, hω1s, hω2n, hωnw, hωns, hωsw]

/-- **Master Theorem 3 (`fay_m3_m2_ratio_at_boundary`)**:
for any circle domain `(D, A)` of genus `g = A.card - 1 ≥ 1`, any boundary point
`ζ = radialPoint D j θ 0` (`j ∈ A`) with unit tangent `τ = i e^{iθ}`, and any interior
evaluation point `w ∉ D.unionSet A`, let `z₁(ε) = ζ + (ε/2) τ`, `z₂(ε) = ζ - (ε/2) τ`,
`e_vec_C = abel_inf z_n - abel_inf w - abel_inf (σ_n w)`, and `u_C(ε) = abel_inf (z₁ ε) - abel_inf (z₂ ε)`.
Then:
1. `data.theta e_vec_C ≠ 0` (automatically from `Psi_hl_pos_unconditional` + `fay_det_m2_inf`),
2. `∀ ε : ℝ, data.P_pf j w θ (-ε) = (data.P_pf j w θ ε)⁻¹` and `data.P_pf j w θ 0 = 1`,
3. Eventually for small `ε ≠ 0` (along `𝓝[≠] 0`), `z₂ ε ∉ D.unionSet A` and the exact
   `m = 3 / m = 2` Schur-complement / Fay ratio identity holds:
   ```
   1 - ε τ (Fw_hl z₁ * q_hl z₂ + Gw_hl z₁ * H_hl z₂) / (Psi_hl w * (ε τ L_hl z₁ z₂))
     = (Θ(e_vec_C + u_C ε) / Θ(e_vec_C)) * (Θ(0) / Θ(u_C ε)) * P_pf(ε).
   ``` -/
theorem fay_m3_m2_ratio_at_boundary (data : SchottkyFayData D A hcard)
    {j : Fin n} (hj : j ∈ A) {w : ℂ} (hw : w ∉ D.unionSet A) (θ : ℝ) :
    let ζ := radialPoint D j θ 0
    let τ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
    let z₁ : ℝ → ℂ := fun ε => ζ + ((ε / 2 : ℝ) : ℂ) * τ
    let z₂ : ℝ → ℂ := fun ε => ζ + ((-ε / 2 : ℝ) : ℂ) * τ
    let z_n := D.center (sfaRefIdx A hcard)
    let e_vec_C : Fin (A.card - 1) → ℂ := fun k =>
      data.abel_inf z_n k - data.abel_inf w k - data.abel_inf (σ_n D A hcard w) k
    let u_C : ℝ → Fin (A.card - 1) → ℂ := fun ε k =>
      data.abel_inf (z₁ ε) k - data.abel_inf (z₂ ε) k
    data.theta e_vec_C ≠ 0 ∧
    (∀ ε : ℝ, data.P_pf j w θ (-ε) = (data.P_pf j w θ ε)⁻¹) ∧
    data.P_pf j w θ 0 = 1 ∧
    ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ),
      ∃ hz₂ : z₂ ε ∉ D.unionSet A,
        1 - (ε : ℂ) * τ *
            (Fw_hl D A w hw (z₁ ε) * q_hl D A (z₂ ε) +
             Gw_hl D A w hw (z₁ ε) * H_hl D A (z₂ ε)) /
            ((Psi_hl D A w : ℂ) * ((ε : ℂ) * τ * L_hl D A (z₁ ε) (z₂ ε) hz₂)) =
          (data.theta (fun k => e_vec_C k + u_C ε k) / data.theta e_vec_C) *
            (data.theta 0 / data.theta (u_C ε)) * data.P_pf j w θ ε := by
  intro ζ τ z₁ z₂ z_n e_vec_C u_C
  let r_n := D.radius (sfaRefIdx A hcard)
  have hr_ne : (r_n : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (D.radius_pos _).ne'
  have hτ_ne : τ ≠ 0 := mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  -- Step 1: Choose `lam_w ∈ (1, data.lam₀]` separating `w`
  obtain ⟨lam_w₀, hlamw₀_1, _, hlamw₀_w⟩ := exists_scaling_factor_for_point D A hw
  let lam_w := min lam_w₀ data.lam₀
  have hlamw_1 : 1 < lam_w := lt_min hlamw₀_1 data.hlam₀_1
  have hlamw_le : lam_w ≤ data.lam₀ := min_le_right _ _
  have hlamw_w : ∀ i ∈ A, lam_w * D.radius i < dist w (D.center i) := fun i hi =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_left _ _) (D.radius_pos i).le) (hlamw₀_w i hi)
  have hw_scaled : w ∈ scaledDomain D A lam_w := compl_unionSet_subset_scaledDomain D A hlamw_1 hw
  have hw_ne_zn : w ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard (by linarith) hw_scaled
  have hsub_w_ne : starRingEnd ℂ (w - z_n) ≠ 0 := by
    intro h0
    exact hw_ne_zn (sub_eq_zero.mp ((map_eq_zero_iff (starRingEnd ℂ) (starRingEnd ℂ).injective).mp h0))
  have hw_ne_sig : w ≠ σ_n D A hcard w := by
    intro heq
    have hgt : lam_w * r_n < dist w z_n := hlamw_w (sfaRefIdx A hcard) (sfaRefIdx_mem A hcard)
    have hr_pos : 0 < r_n := D.radius_pos _
    have hdw_pos : 0 < dist w z_n := lt_trans (mul_pos (by linarith) hr_pos) hgt
    have hdist_sig := dist_σ_n_refCenter D A hcard w
    rw [← heq] at hdist_sig
    have hsq : dist w z_n ^ 2 = r_n ^ 2 := by
      have h1 := (eq_div_iff hdw_pos.ne').mp hdist_sig
      nlinarith
    have hlt : r_n < dist w z_n := by nlinarith
    nlinarith
  have hzn_ne_sig : z_n ≠ σ_n D A hcard w := (σ_n_ne_refCenter D A hcard hw_ne_zn).symm
  -- Step 2: Evaluate `det F₂` via `fay_det_m2_inf` and link to `det U = Psi_hl D A w > 0`
  have hw_int : IsInteriorAtScale D A hcard lam_w w := IsInteriorAtScale.of_compl hlamw_w
  have hsig_int : IsInteriorAtScale D A hcard lam_w (σ_n D A hcard w) :=
    IsInteriorAtScale.σ_n_of_compl hlamw_1 hlamw_w
  have hzn_mem_w : z_n ∈ doubleScaledDomain D A hcard lam_w :=
    refCenter_mem_doubleScaledDomain D A hcard lam_w
  have hF2_fay := data.fay_det_m2_inf hlamw_1 hlamw_le hzn_mem_w hw_int hsig_int
    hw_ne_sig hw_ne_zn.symm hzn_ne_sig
  have hkern_w := data.S_Sch_identifies_all_hl_kernels hw hlamw_1 hlamw_le hlamw_w
  have hq_w : data.q_Sch w = q_hl D A w := hkern_w.2.2.1 w hw_scaled
  have hq_sigw : data.q_Sch (σ_n D A hcard w) =
      (starRingEnd ℂ (w - z_n) / (r_n : ℂ)) * starRingEnd ℂ (H_hl D A w) := hkern_w.2.2.2.1 w hw_scaled
  have hS_zn_w : data.S_Sch z_n w = -(H_hl D A w / (r_n : ℂ)) := by
    have hsub_w : doubleScaledDomain D A hcard lam_w ⊆ doubleScaledDomain D A hcard data.lam₀ :=
      doubleScaledDomain_mono D A hcard (by linarith) hlamw_le
    rw [data.S_Sch_skew (hsub_w (hw_int.mem_doubleScaledDomain hlamw_1)) (hsub_w hzn_mem_w)]
    have h1 := hkern_w.2.2.2.2.1 w hw_scaled
    rw [← h1]
    dsimp only [r_n, z_n] at hr_ne ⊢
    field_simp [hr_ne]
  have hS_zn_sigw : data.S_Sch z_n (σ_n D A hcard w) =
      -(starRingEnd ℂ (w - z_n) / (r_n : ℂ) ^ 2) * starRingEnd ℂ (q_hl D A w) := by
    have hsub_w : doubleScaledDomain D A hcard lam_w ⊆ doubleScaledDomain D A hcard data.lam₀ :=
      doubleScaledDomain_mono D A hcard (by linarith) hlamw_le
    rw [data.S_Sch_skew (hsub_w (hsig_int.mem_doubleScaledDomain hlamw_1)) (hsub_w hzn_mem_w)]
    have h1 := hkern_w.2.2.2.2.2 w hw_scaled
    have h2 : data.S_Sch (σ_n D A hcard w) z_n =
        (starRingEnd ℂ (w - z_n) / (r_n : ℂ) ^ 2) * starRingEnd ℂ (q_hl D A w) := by
      have h1' : (r_n : ℂ) * data.S_Sch (σ_n D A hcard w) z_n =
          (starRingEnd ℂ (w - z_n) / (r_n : ℂ)) * starRingEnd ℂ (q_hl D A w) := h1
      field_simp [hr_ne] at h1' ⊢
      linear_combination h1'
    rw [h2]; ring
  let scale : ℂ := -((r_n : ℂ) ^ 2) / starRingEnd ℂ (w - z_n)
  have hscale_ne : scale ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hr_ne)) hsub_w_ne
  have hdetU_eq_scale_F2 : (U (q_hl D A w) (H_hl D A w)).det =
      scale * (!![data.q_Sch w, data.q_Sch (σ_n D A hcard w);
                  data.S_Sch z_n w, data.S_Sch z_n (σ_n D A hcard w)] : Matrix (Fin 2) (Fin 2) ℂ).det := by
    rw [hq_w, hq_sigw, hS_zn_w, hS_zn_sigw]
    exact det_U_eq_scale_mul_det_F2 hr_ne hsub_w_ne
  have hPsi_pos : 0 < Psi_hl D A w := Psi_hl_pos_unconditional D A hw
  have hPsi_ne : (Psi_hl D A w : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hPsi_pos.ne'
  have hdetU_eq_Psi : (U (q_hl D A w) (H_hl D A w)).det = (Psi_hl D A w : ℂ) := by
    rw [det_U_eq_Psi, Psi_hl]
  have hdetF2_ne : (!![data.q_Sch w, data.q_Sch (σ_n D A hcard w);
      data.S_Sch z_n w, data.S_Sch z_n (σ_n D A hcard w)] : Matrix (Fin 2) (Fin 2) ℂ).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdetU_eq_scale_F2
    exact hPsi_ne (hdetU_eq_Psi.symm.trans hdetU_eq_scale_F2)
  have hθ_e_ne : data.theta e_vec_C ≠ 0 := by
    intro h0
    rw [show (fun k => data.abel_inf z_n k - data.abel_inf w k - data.abel_inf (σ_n D A hcard w) k) =
      e_vec_C from rfl, h0, zero_div, zero_mul, zero_div] at hF2_fay
    exact hdetF2_ne hF2_fay
  refine ⟨hθ_e_ne, data.P_pf_neg_eq_inv j w θ, data.P_pf_zero hj hw θ, ?_⟩
  -- Step 3: Gather all eventual conditions for small `ε ≠ 0`
  have hζ_scaled_w : ζ ∈ scaledDomain D A lam_w := radialPoint_mem_scaledDomain D A hlamw_1 hj θ
  have hζ_dom : ζ ∈ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlamw_le
      (scaledDomain_subset_doubleScaledDomain D A hcard lam_w hζ_scaled_w)
  have hcont_z1 : ContinuousAt z₁ 0 := by dsimp only [z₁]; fun_prop
  have hcont_z2 : ContinuousAt z₂ 0 := by dsimp only [z₂]; fun_prop
  have hz1_0 : z₁ 0 = ζ := by simp [z₁]
  have hz2_0 : z₂ 0 = ζ := by simp [z₂]
  have hev_z1_scaled : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), z₁ ε ∈ scaledDomain D A lam_w :=
    hcont_z1.preimage_mem_nhds (by rw [hz1_0]; exact (isOpen_scaledDomain D A lam_w).mem_nhds hζ_scaled_w)
  have hev_z2_scaled : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), z₂ ε ∈ scaledDomain D A lam_w :=
    hcont_z2.preimage_mem_nhds (by rw [hz2_0]; exact (isOpen_scaledDomain D A lam_w).mem_nhds hζ_scaled_w)
  have hζ_ne_w : ζ ≠ w := (radialPoint_and_sigma_ne_of_isInteriorAtScale hlamw_1 hw_int hj θ).1
  have hζ_ne_sig : ζ ≠ σ_n D A hcard w :=
    (radialPoint_and_sigma_ne_of_isInteriorAtScale hlamw_1 hsig_int hj θ).1
  have hζ_ne_zn : ζ ≠ z_n :=
    (radialPoint_and_sigma_ne_of_isInteriorAtScale hlamw_1 (IsInteriorAtScale.refCenter D A hcard lam_w) hj θ).1
  have hev_z1_ne_w : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), z₁ ε ≠ w :=
    hcont_z1.tendsto.eventually (by rw [hz1_0]; exact isOpen_ne.mem_nhds hζ_ne_w)
  have hev_z1_ne_sig : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), z₁ ε ≠ σ_n D A hcard w :=
    hcont_z1.tendsto.eventually (by rw [hz1_0]; exact isOpen_ne.mem_nhds hζ_ne_sig)
  have hev_z2_ne_w : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), z₂ ε ≠ w :=
    hcont_z2.tendsto.eventually (by rw [hz2_0]; exact isOpen_ne.mem_nhds hζ_ne_w)
  have hev_z2_ne_sig : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), z₂ ε ≠ σ_n D A hcard w :=
    hcont_z2.tendsto.eventually (by rw [hz2_0]; exact isOpen_ne.mem_nhds hζ_ne_sig)
  have hev_z2_ne_zn : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), z₂ ε ≠ z_n :=
    hcont_z2.tendsto.eventually (by rw [hz2_0]; exact isOpen_ne.mem_nhds hζ_ne_zn)
  -- `z₁ ε, z₂ ε ∉ D.unionSet A` for small `ε ≠ 0`
  have hev_z1_out : ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ), z₁ ε ∉ D.unionSet A := by
    have hmap : Tendsto (fun ε : ℝ => ε / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun ε : ℝ => ε / 2) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε ⊢
        exact div_ne_zero hε (by norm_num)
    exact hmap.eventually (tangent_perturbation_notMem_unionSet hj θ)
  have hev_z2_out : ∀ᶠ ε : ℝ in 𝓝[≠] (0 : ℝ), z₂ ε ∉ D.unionSet A := by
    have hmap : Tendsto (fun ε : ℝ => -ε / 2) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hc : ContinuousAt (fun ε : ℝ => -ε / 2) 0 := by fun_prop
        simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hε ⊢
        exact div_ne_zero (neg_ne_zero.mpr hε) (by norm_num)
    exact hmap.eventually (tangent_perturbation_notMem_unionSet hj θ)
  -- `data.theta (u_C ε) ≠ 0` for small `ε`
  have hev_θu_ne : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), data.theta (u_C ε) ≠ 0 := by
    obtain ⟨V, hV_nhds, A_loc, hA_diff, hA_int⟩ := data.habel_inf_loc ζ hζ_dom
    obtain ⟨U_loc, hU_sub, hU_open, hζ_U⟩ := _root_.mem_nhds_iff.mp hV_nhds
    have hA_cont : ContinuousAt A_loc ζ :=
      (hA_diff.mono hU_sub).differentiableAt (hU_open.mem_nhds hζ_U) |>.continuousAt
    have hloc_tend : Tendsto (fun ε : ℝ => A_loc (z₁ ε) - A_loc (z₂ ε)) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ => A_loc (z₁ ε)) (𝓝 (0 : ℝ)) (𝓝 (A_loc ζ)) :=
        hA_cont.tendsto.comp (hz1_0 ▸ hcont_z1.tendsto)
      have h2 : Tendsto (fun ε : ℝ => A_loc (z₂ ε)) (𝓝 (0 : ℝ)) (𝓝 (A_loc ζ)) :=
        hA_cont.tendsto.comp (hz2_0 ▸ hcont_z2.tendsto)
      simpa only [sub_self] using h1.sub h2
    have hθ_loc_tend : Tendsto (fun ε : ℝ => data.theta (A_loc (z₁ ε) - A_loc (z₂ ε)))
        (𝓝 (0 : ℝ)) (𝓝 (data.theta 0)) :=
      (continuous_riemannTheta _ _ data.hT).continuousAt.tendsto.comp hloc_tend
    have hev_loc_ne : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), data.theta (A_loc (z₁ ε) - A_loc (z₂ ε)) ≠ 0 :=
      hθ_loc_tend.eventually (isOpen_ne.mem_nhds data.theta_zero_ne_zero)
    have hev_z1_U : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), z₁ ε ∈ U_loc :=
      hcont_z1.preimage_mem_nhds (by rw [hz1_0]; exact hU_open.mem_nhds hζ_U)
    have hev_z2_U : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), z₂ ε ∈ U_loc :=
      hcont_z2.preimage_mem_nhds (by rw [hz2_0]; exact hU_open.mem_nhds hζ_U)
    filter_upwards [hev_loc_ne, hev_z1_U, hev_z2_U] with ε hne h1U h2U
    have heq_θ : data.theta (u_C ε) = data.theta (A_loc (z₁ ε) - A_loc (z₂ ε)) := by
      refine thetaZero_eq_of_sub_int data.T fun k => ?_
      obtain ⟨m₁, hm₁⟩ := hA_int (z₁ ε) (hU_sub h1U) k
      obtain ⟨m₂, hm₂⟩ := hA_int (z₂ ε) (hU_sub h2U) k
      exact ⟨m₁ - m₂, by
        dsimp only [u_C, Pi.sub_apply]
        push_cast
        linear_combination hm₁ - hm₂⟩
    rwa [heq_θ]
  -- Step 4: Combine everything for each small `ε ≠ 0`
  filter_upwards [self_mem_nhdsWithin, hev_z1_out, hev_z2_out,
    nhdsWithin_le_nhds hev_z1_scaled, nhdsWithin_le_nhds hev_z2_scaled,
    nhdsWithin_le_nhds hev_z1_ne_w, nhdsWithin_le_nhds hev_z1_ne_sig,
    nhdsWithin_le_nhds hev_z2_ne_w, nhdsWithin_le_nhds hev_z2_ne_sig,
    nhdsWithin_le_nhds hev_z2_ne_zn, nhdsWithin_le_nhds hev_θu_ne]
    with ε hε_ne hz₁_out hz₂_out hz₁_sw hz₂_sw hz₁_w hz₁_sig hz₂_w hz₂_sig hz₂_zn hθu_ne
  have hεC_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε_ne
  have hz₁_ne_z₂ : z₁ ε ≠ z₂ ε := by
    intro heq
    have hdiff : z₁ ε - z₂ ε = (ε : ℂ) * τ := by
      dsimp only [z₁, z₂]; push_cast; ring
    rw [heq, sub_self] at hdiff
    exact mul_ne_zero hεC_ne hτ_ne hdiff.symm
  refine ⟨hz₂_out, ?_⟩
  -- Choose `lam_ε ∈ (1, lam_w]` so BOTH `w` and `z₂ ε` are strictly interior at scale `lam_ε`
  obtain ⟨lam_z₂, hlamz₂_1, _, hlamz₂_z₂⟩ := exists_scaling_factor_for_point D A hz₂_out
  let lam_ε := min lam_w lam_z₂
  have hlamε_1 : 1 < lam_ε := lt_min hlamw_1 hlamz₂_1
  have hlamε_le_w : lam_ε ≤ lam_w := min_le_left _ _
  have hlamε_le : lam_ε ≤ data.lam₀ := le_trans hlamε_le_w hlamw_le
  have hlamε_w : ∀ i ∈ A, lam_ε * D.radius i < dist w (D.center i) := fun i hi =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right hlamε_le_w (D.radius_pos i).le) (hlamw_w i hi)
  have hlamε_z₂ : ∀ i ∈ A, lam_ε * D.radius i < dist (z₂ ε) (D.center i) := fun i hi =>
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (min_le_right _ _) (D.radius_pos i).le) (hlamz₂_z₂ i hi)
  have hz₁_sε : z₁ ε ∈ scaledDomain D A lam_ε := compl_unionSet_subset_scaledDomain D A hlamε_1 hz₁_out
  have hz₂_sε : z₂ ε ∈ scaledDomain D A lam_ε := compl_unionSet_subset_scaledDomain D A hlamε_1 hz₂_out
  have hsub_ε : doubleScaledDomain D A hcard lam_ε ⊆ doubleScaledDomain D A hcard data.lam₀ :=
    doubleScaledDomain_mono D A hcard (by linarith) hlamε_le
  have hz₁_dε : z₁ ε ∈ doubleScaledDomain D A hcard lam_ε :=
    scaledDomain_subset_doubleScaledDomain D A hcard lam_ε hz₁_sε
  have hzn_dε : z_n ∈ doubleScaledDomain D A hcard lam_ε :=
    refCenter_mem_doubleScaledDomain D A hcard lam_ε
  have hz₂_int : IsInteriorAtScale D A hcard lam_ε (z₂ ε) := IsInteriorAtScale.of_compl hlamε_z₂
  have hw_int_ε : IsInteriorAtScale D A hcard lam_ε w := IsInteriorAtScale.of_compl hlamε_w
  have hsig_int_ε : IsInteriorAtScale D A hcard lam_ε (σ_n D A hcard w) :=
    IsInteriorAtScale.σ_n_of_compl hlamε_1 hlamε_w
  have hzn_int_ε : IsInteriorAtScale D A hcard lam_ε z_n := IsInteriorAtScale.refCenter D A hcard lam_ε
  -- Evaluate `det F₃` via `fay_det_m3_inf`
  have hF3_fay := data.fay_det_m3_inf hlamε_1 hlamε_le hz₁_dε hzn_dε hz₂_int hw_int_ε hsig_int_ε
    hz₂_w hz₂_sig hw_ne_sig hz₁_ne_z₂ hz₁_w hz₁_sig hz₂_zn.symm hw_ne_zn.symm hzn_ne_sig
  -- Identify all entries of `F₃` with concrete kernels
  have hkern_z₂ := data.S_Sch_identifies_all_hl_kernels hz₂_out hlamε_1 hlamε_le hlamε_z₂
  have hS_z1_z2 : data.S_Sch (z₁ ε) (z₂ ε) = L_hl D A (z₁ ε) (z₂ ε) hz₂_out :=
    hkern_z₂.1 (z₁ ε) ⟨hz₁_sε, hz₁_ne_z₂⟩
  have hS_z1_w : data.S_Sch (z₁ ε) w = L_hl D A (z₁ ε) w hw :=
    hkern_w.1 (z₁ ε) ⟨hz₁_sw, hz₁_w⟩
  have hS_z1_sigw : data.S_Sch (z₁ ε) (σ_n D A hcard w) =
      (starRingEnd ℂ (w - z_n) / (r_n : ℂ)) * S_hl D A (z₁ ε) w hw := by
    have h1 := hkern_w.2.1 (z₁ ε) hz₁_sw
    rw [← h1]
    dsimp only [r_n, z_n] at hr_ne hsub_w_ne ⊢
    field_simp [hr_ne, hsub_w_ne]
  have hq_z2 : data.q_Sch (z₂ ε) = q_hl D A (z₂ ε) := hkern_w.2.2.1 (z₂ ε) hz₂_sw
  have hS_zn_z2 : data.S_Sch z_n (z₂ ε) = -(H_hl D A (z₂ ε) / (r_n : ℂ)) := by
    rw [data.S_Sch_skew (hsub_ε (hz₂_int.mem_doubleScaledDomain hlamε_1)) (hsub_ε hzn_dε)]
    have h1 := hkern_w.2.2.2.2.1 (z₂ ε) hz₂_sw
    rw [← h1]
    dsimp only [r_n, z_n] at hr_ne ⊢
    field_simp [hr_ne]
  -- Relate `M₃.det` to `scale * F₃.det`
  let L12 : ℂ := L_hl D A (z₁ ε) (z₂ ε) hz₂_out
  let L1w : ℂ := L_hl D A (z₁ ε) w hw
  let S1w : ℂ := S_hl D A (z₁ ε) w hw
  let q2 : ℂ := q_hl D A (z₂ ε)
  let H2 : ℂ := H_hl D A (z₂ ε)
  let qw : ℂ := q_hl D A w
  let Hw : ℂ := H_hl D A w
  let M₃ : Matrix (Fin 3) (Fin 3) ℂ :=
    !![L12, L1w, Complex.I * S1w;
       Complex.I * q2, Complex.I * qw, -starRingEnd ℂ Hw;
       -H2, -Hw, -Complex.I * starRingEnd ℂ qw]
  let F₃ : Matrix (Fin 3) (Fin 3) ℂ :=
    !![data.S_Sch (z₁ ε) (z₂ ε), data.S_Sch (z₁ ε) w, data.S_Sch (z₁ ε) (σ_n D A hcard w);
       data.q_Sch (z₂ ε), data.q_Sch w, data.q_Sch (σ_n D A hcard w);
       data.S_Sch z_n (z₂ ε), data.S_Sch z_n w, data.S_Sch z_n (σ_n D A hcard w)]
  let F₂ : Matrix (Fin 2) (Fin 2) ℂ :=
    !![data.q_Sch w, data.q_Sch (σ_n D A hcard w);
       data.S_Sch z_n w, data.S_Sch z_n (σ_n D A hcard w)]
  have hdetM3_eq : M₃.det = scale * F₃.det := by
    dsimp only [M₃, F₃, scale]
    rw [hS_z1_z2, hS_z1_w, hS_z1_sigw, hq_z2, hq_w, hq_sigw, hS_zn_z2, hS_zn_w, hS_zn_sigw]
    exact det_M3_eq_scale_mul_det_F3 hr_ne hsub_w_ne
  -- Connect LHS to `(M₃.det / (U qw Hw).det) / L12` via `schur_complement_ratio_eq_one_sub`
  have hω_z1_z2 : data.omega (z₁ ε) (z₂ ε) ≠ 0 :=
    data.homega_ne_zero hlamε_1 hlamε_le (z₂ ε) hz₂_int (z₁ ε) hz₁_dε hz₁_ne_z₂
  have hL12_ne : L12 ≠ 0 := by
    dsimp only [L12]
    rw [← hS_z1_z2, S_Sch]
    exact div_ne_zero hθu_ne (mul_ne_zero data.theta_zero_ne_zero hω_z1_z2)
  have hA_val_ne : (ε : ℂ) * τ * L12 ≠ 0 := mul_ne_zero (mul_ne_zero hεC_ne hτ_ne) hL12_ne
  have hPsi_det_ne : ((‖qw‖ ^ 2 - ‖Hw‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by
    simpa only [Psi_hl] using hPsi_ne
  have hschur := schur_complement_ratio_eq_one_sub (qw := qw) (Hw := Hw) (L1w := L1w)
    (S1w := S1w) (q2 := q2) (H2 := H2) (τ := τ) (A_val := (ε : ℂ) * τ * L12) (ε := ε)
    hPsi_det_ne hεC_ne hτ_ne hA_val_ne
  have hL12_simp : ((ε : ℂ) * τ)⁻¹ * ((ε : ℂ) * τ * L12) = L12 := by
    field_simp [hεC_ne, hτ_ne]
  simp only [hL12_simp] at hschur
  have hLHS_eq : 1 - (ε : ℂ) * τ *
        (Fw_hl D A w hw (z₁ ε) * q_hl D A (z₂ ε) +
         Gw_hl D A w hw (z₁ ε) * H_hl D A (z₂ ε)) /
        ((Psi_hl D A w : ℂ) * ((ε : ℂ) * τ * L_hl D A (z₁ ε) (z₂ ε) hz₂_out)) =
      (F₃.det / F₂.det) / data.S_Sch (z₁ ε) (z₂ ε) := by
    have hFw : Fw_hl D A w hw (z₁ ε) = starRingEnd ℂ qw * L1w - Hw * S1w := rfl
    have hGw : Gw_hl D A w hw (z₁ ε) = qw * S1w - starRingEnd ℂ Hw * L1w := rfl
    rw [hFw, hGw, ← hdetU_eq_Psi, ← hschur, hdetM3_eq, hdetU_eq_scale_F2, hS_z1_z2]
    change ((scale * F₃.det) / (scale * F₂.det)) / L12 = (F₃.det / F₂.det) / L12
    rw [mul_div_mul_left _ _ hscale_ne]
  -- Simplify `(F₃.det / F₂.det) / S_Sch (z₁ ε) (z₂ ε)` using `hF3_fay` and `hF2_fay`
  rw [hLHS_eq]
  change (F₃.det / F₂.det) / data.S_Sch (z₁ ε) (z₂ ε) =
    (data.theta (fun k => e_vec_C k + u_C ε k) / data.theta e_vec_C) *
      (data.theta 0 / data.theta (u_C ε)) * data.P_pf j w θ ε
  rw [show F₃.det = _ from hF3_fay, show F₂.det = _ from hF2_fay]
  unfold S_Sch P_pf
  -- All nonzero prime-form and theta factors for `field_simp`
  have hz₁_dom : z₁ ε ∈ doubleScaledDomain D A hcard data.lam₀ := hsub_ε hz₁_dε
  have hz₂_dom : z₂ ε ∈ doubleScaledDomain D A hcard data.lam₀ :=
    hsub_ε (hz₂_int.mem_doubleScaledDomain hlamε_1)
  have hw_dom : w ∈ doubleScaledDomain D A hcard data.lam₀ :=
    hsub_ε (hw_int_ε.mem_doubleScaledDomain hlamε_1)
  have hsig_dom : σ_n D A hcard w ∈ doubleScaledDomain D A hcard data.lam₀ :=
    hsub_ε (hsig_int_ε.mem_doubleScaledDomain hlamε_1)
  have hzn_dom : z_n ∈ doubleScaledDomain D A hcard data.lam₀ := hsub_ε hzn_dε
  have hωinf_z2 : data.omega_inf (z₂ ε) ≠ 0 := data.homega_inf_ne_zero (z₂ ε) hz₂_dom
  have hωinf_w : data.omega_inf w ≠ 0 := data.homega_inf_ne_zero w hw_dom
  have hωinf_sig : data.omega_inf (σ_n D A hcard w) ≠ 0 := data.homega_inf_ne_zero _ hsig_dom
  have hωinf_zn : data.omega_inf z_n ≠ 0 := data.homega_inf_ne_zero z_n hzn_dom
  have hω_z1_w : data.omega (z₁ ε) w ≠ 0 :=
    data.homega_ne_zero hlamε_1 hlamε_le w hw_int_ε (z₁ ε) hz₁_dε hz₁_w
  have hω_z1_sig : data.omega (z₁ ε) (σ_n D A hcard w) ≠ 0 :=
    data.homega_ne_zero hlamε_1 hlamε_le (σ_n D A hcard w) hsig_int_ε (z₁ ε) hz₁_dε hz₁_sig
  have hω_z2_zn : data.omega (z₂ ε) z_n ≠ 0 :=
    data.homega_ne_zero hlamε_1 hlamε_le z_n hzn_int_ε (z₂ ε) (hz₂_int.mem_doubleScaledDomain hlamε_1) hz₂_zn
  have hω_zn_w : data.omega z_n w ≠ 0 :=
    data.homega_ne_zero hlamε_1 hlamε_le w hw_int_ε z_n hzn_dε hw_ne_zn.symm
  have hω_zn_sig : data.omega z_n (σ_n D A hcard w) ≠ 0 :=
    data.homega_ne_zero hlamε_1 hlamε_le (σ_n D A hcard w) hsig_int_ε z_n hzn_dε hzn_ne_sig
  have hω_sig_w : data.omega (σ_n D A hcard w) w ≠ 0 :=
    data.homega_ne_zero hlamε_1 hlamε_le w hw_int_ε (σ_n D A hcard w)
      (hsig_int_ε.mem_doubleScaledDomain hlamε_1) hw_ne_sig.symm
  have harg1 : (fun k => data.abel_inf (z₁ ε) k + data.abel_inf z_n k -
      data.abel_inf (z₂ ε) k - data.abel_inf w k - data.abel_inf (σ_n D A hcard w) k) =
      fun k => e_vec_C k + u_C ε k := by
    ext k; dsimp only [e_vec_C, u_C]; ring
  have harg2 : (fun k => data.abel_inf z_n k - data.abel_inf w k -
      data.abel_inf (σ_n D A hcard w) k) = e_vec_C := rfl
  have harg3 : data.abel (z₂ ε) (z₁ ε) = u_C ε := rfl
  have hskew1 : data.omega w (z₂ ε) = -data.omega (z₂ ε) w := data.homega_skew (z₂ ε) hz₂_dom w hw_dom
  have hskew2 : data.omega (σ_n D A hcard w) (z₂ ε) = -data.omega (z₂ ε) (σ_n D A hcard w) :=
    data.homega_skew (z₂ ε) hz₂_dom (σ_n D A hcard w) hsig_dom
  have hskew3 : data.omega z_n (z₂ ε) = -data.omega (z₂ ε) z_n :=
    data.homega_skew (z₂ ε) hz₂_dom z_n hzn_dom
  rw [harg1, harg2, harg3, hskew1, hskew2, hskew3]
  exact fay_m3_m2_ratio_algebra data.theta_zero_ne_zero hθ_e_ne hθu_ne hω_z1_z2 hωinf_z2 hωinf_w
    hωinf_sig hωinf_zn hω_z1_w hω_z1_sig hω_z2_zn hω_zn_w hω_zn_sig hω_sig_w

end SchottkyFayData

end AnalyticCapacitySubadditivity
