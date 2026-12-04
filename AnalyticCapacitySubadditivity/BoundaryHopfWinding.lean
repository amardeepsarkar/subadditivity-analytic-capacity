import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.TwoDiskUnconditional
import AnalyticCapacitySubadditivity.HilbertHardyLaurent
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Order
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Boundary Hopf Lemma, Winding Number Calculus, Finite Zero Factorization,
# and Multi-Hole Log-Derivative Sum

This module provides a 100% unconditional complex-analytic toolkit (zero `sorry`, zero axioms):
1. **Boundary Hopf Lemma on an Exterior Disk** (`boundary_hopf_exterior_disk`)
2. **Strict Negative Integer Winding Number** (`circleWinding_eq_int`, `circleWinding_le_neg_one_of_hopf`)
3. **Winding Number Calculus & Exact Circle Trig Identity**
   (`circle_sub_sq_identity`, `circleWinding_of_pos_real`, `circleWinding_mul`,
    `circleWinding_const`, `circleWinding_pow`, `circleWinding_sub_center`,
    `circleWinding_sub_outside`, `circleWinding_finset_prod`)
4. **Finite Zero Factorization & Multi-Hole Cauchy Log-Derivative Sum**
   (`analytic_zero_factorization`, `multiHole_circleWinding_sum`)
5. **Boundary Zero Order Dominance** (`exists_analytic_quotient_of_norm_le`)
-/

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real BigOperators

namespace AnalyticCapacitySubadditivity

noncomputable section

/-- Logarithmic-derivative winding number of `f` around the positively oriented circle `C(c, r)`. -/
def circleWinding (f : ℂ → ℂ) (c : ℂ) (r : ℝ) : ℂ :=
  (2 * ↑Real.pi * Complex.I)⁻¹ * ∮ z in C(c, r), deriv f z / f z

/-!
## Section 0: Representation Lemmas for `circleWinding`
-/

lemma circleWinding_eq_intervalIntegral_radial (f : ℂ → ℂ) (c : ℂ) (r : ℝ) :
    circleWinding f c r =
      (2 * (↑π : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        (r : ℂ) * Complex.exp ((θ : ℂ) * I) * deriv f (circleMap c r θ) / f (circleMap c r θ) := by
  unfold circleWinding
  rw [circleIntegral]
  have hrew : (fun θ : ℝ => deriv (circleMap c r) θ • (deriv f (circleMap c r θ) / f (circleMap c r θ))) =
      (fun θ : ℝ => I * ((r : ℂ) * Complex.exp ((θ : ℂ) * I) *
        deriv f (circleMap c r θ) / f (circleMap c r θ))) := by
    ext θ
    rw [deriv_circleMap, circleMap, zero_add, smul_eq_mul]
    ring
  rw [hrew, intervalIntegral.integral_const_mul]
  rw [mul_inv_rev, ← mul_assoc]
  have hcancel : I⁻¹ * (2 * (↑π : ℂ))⁻¹ * I = (2 * (↑π : ℂ))⁻¹ := by
    rw [mul_comm I⁻¹, mul_assoc, inv_mul_cancel₀ Complex.I_ne_zero, mul_one]
  rw [hcancel]

lemma circleWinding_eq_intervalIntegral_comp {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hf : ∀ ζ ∈ Metric.sphere c r, DifferentiableAt ℂ f ζ) :
    circleWinding f c r =
      (2 * (↑π : ℂ) * I)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π),
        deriv (f ∘ circleMap c r) θ / f (circleMap c r θ) := by
  unfold circleWinding
  rw [circleIntegral]
  congr 1
  refine intervalIntegral.integral_congr fun θ _ => ?_
  have hmem : circleMap c r θ ∈ Metric.sphere c r := circleMap_mem_sphere c hr θ
  have hcomp : HasDerivAt (f ∘ circleMap c r)
      (deriv (circleMap c r) θ * deriv f (circleMap c r θ)) θ := by
    have h1 := (hf _ hmem).hasDerivAt
    have h2 := hasDerivAt_circleMap c r θ
    simpa [smul_eq_mul] using h1.scomp θ h2
  rw [hcomp.deriv, smul_eq_mul, mul_div_assoc]

/-!
## Section 1: Boundary Hopf Lemma on an Exterior Disk
-/

private lemma re_neg_of_norm_one_add_lt_one {z : ℂ} (h : ‖1 + z‖ < 1) : z.re < 0 := by
  have hsq : ‖1 + z‖ ^ 2 < 1 := by nlinarith [norm_nonneg (1 + z)]
  have hns : Complex.normSq (1 + z) < 1 := by
    rwa [← Complex.sq_norm]
  rw [Complex.normSq_apply] at hns
  simp only [add_re, one_re, add_im, one_im, zero_add] at hns
  nlinarith [sq_nonneg z.re, sq_nonneg z.im]

private lemma radial_order_one_and_neg_real {u : ℂ} {k : ℕ} (hu : u ≠ 0) (hk : 1 ≤ k)
    (h : ∀ φ : ℝ, 0 < Real.cos φ → (u * Complex.exp (((k : ℝ) * φ : ℂ) * I)).re ≤ 0) :
    k = 1 ∧ u.re < 0 ∧ u.im = 0 := by
  have h_re_formula : ∀ δ : ℝ,
      (u * Complex.exp ((δ : ℂ) * I)).re = u.re * Real.cos δ - u.im * Real.sin δ := by
    intro δ
    rw [Complex.exp_mul_I]
    simp [mul_re, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
      Complex.sin_ofReal_re, Complex.sin_ofReal_im]
  have h_ineq : ∀ φ : ℝ, 0 < Real.cos φ →
      u.re * Real.cos ((k : ℝ) * φ) - u.im * Real.sin ((k : ℝ) * φ) ≤ 0 := by
    intro φ hφ
    have h1 := h φ hφ
    have h2 : (((k : ℝ) * φ : ℝ) : ℂ) = (k : ℝ) * (φ : ℂ) := by push_cast; rfl
    rw [← h2, h_re_formula] at h1
    exact h1
  have hk1 : k = 1 := by
    by_contra hne
    have hk2 : 2 ≤ k := by omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have h_delta : ∀ δ : ℝ, |δ| < π → u.re * Real.cos δ - u.im * Real.sin δ ≤ 0 := by
      intro δ hδ
      set φ := δ / (k : ℝ)
      have hφ_abs : |φ| < π / 2 := by
        rw [abs_div, abs_of_pos hk_pos]
        have hk2r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2
        have h1 : |δ| / (k : ℝ) < π / (k : ℝ) := div_lt_div_of_pos_right hδ hk_pos
        have h2 : π / (k : ℝ) ≤ π / 2 := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hk2r
        linarith
      have hcos : 0 < Real.cos φ := Real.cos_pos_of_mem_Ioo (abs_lt.mp hφ_abs)
      have hmul : (k : ℝ) * φ = δ := mul_div_cancel₀ δ hk_pos.ne'
      have := h_ineq φ hcos
      rwa [hmul] at this
    have h0 : u.re ≤ 0 := by
      have := h_delta 0 (by simpa using Real.pi_pos)
      simpa using this
    have hp2 : -u.im ≤ 0 := by
      have := h_delta (π / 2) (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])
      simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using this
    have hm2 : u.im ≤ 0 := by
      have := h_delta (-(π / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith [Real.pi_pos])
      simpa [Real.cos_pi_div_two, Real.sin_pi_div_two] using this
    have him : u.im = 0 := by linarith
    have h23 : u.re * Real.cos (2 * π / 3) - u.im * Real.sin (2 * π / 3) ≤ 0 :=
      h_delta (2 * π / 3) (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])
    have hcos23 : Real.cos (2 * π / 3) = -(1 / 2) := by
      have : 2 * π / 3 = π - π / 3 := by ring
      rw [this, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [him, zero_mul, sub_zero, hcos23] at h23
    have hre : u.re = 0 := by linarith
    exact hu (Complex.ext hre him)
  subst hk1
  have h1 : ∀ φ : ℝ, 0 < Real.cos φ → u.re * Real.cos φ - u.im * Real.sin φ ≤ 0 := by
    intro φ hφ
    simpa using h_ineq φ hφ
  have hre_le : u.re ≤ 0 := by
    simpa using h1 0 (by norm_num)
  have hcont : Continuous (fun φ : ℝ => u.re * Real.cos φ - u.im * Real.sin φ) :=
    (continuous_const.mul Real.continuous_cos).sub (continuous_const.mul Real.continuous_sin)
  have him_ge : 0 ≤ u.im := by
    have h_ev : ∀ᶠ φ in 𝓝[<] (π / 2), u.re * Real.cos φ - u.im * Real.sin φ ≤ 0 := by
      have hmem : Ioo (0 : ℝ) (π / 2) ∈ 𝓝[<] (π / 2) := Ioo_mem_nhdsLT (by positivity)
      filter_upwards [hmem] with φ hφ
      exact h1 φ (Real.cos_pos_of_mem_Ioo ⟨by linarith [hφ.1, Real.pi_pos], hφ.2⟩)
    have hlim := le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h_ev
    simp only [Real.cos_pi_div_two, mul_zero, Real.sin_pi_div_two, mul_one, zero_sub] at hlim
    linarith
  have him_le : u.im ≤ 0 := by
    have h_ev : ∀ᶠ φ in 𝓝[>] (-(π / 2)), u.re * Real.cos φ - u.im * Real.sin φ ≤ 0 := by
      have hmem : Ioo (-(π / 2) : ℝ) 0 ∈ 𝓝[>] (-(π / 2)) := Ioo_mem_nhdsGT (by linarith [Real.pi_pos])
      filter_upwards [hmem] with φ hφ
      exact h1 φ (Real.cos_pos_of_mem_Ioo ⟨hφ.1, by linarith [hφ.2, Real.pi_pos]⟩)
    have hlim := le_of_tendsto (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) h_ev
    simp only [Real.cos_neg, Real.cos_pi_div_two, mul_zero, Real.sin_neg, Real.sin_pi_div_two,
      mul_neg, mul_one, zero_sub, neg_neg] at hlim
    exact hlim
  have him : u.im = 0 := le_antisymm him_le him_ge
  have hre_ne : u.re ≠ 0 := fun hre => hu (Complex.ext hre him)
  exact ⟨rfl, lt_of_le_of_ne hre_le hre_ne, him⟩

/-- **Boundary Hopf Lemma on an Exterior Disk**:
If `f` is analytic at `ζ₀ = c + r e^{i θ₀}`, `‖f ζ₀‖ = 1`, and `‖f z‖ < 1` at all exterior points
`dist z c > r` near `ζ₀`, then `deriv f ζ₀ ≠ 0` and the radial logarithmic derivative
`r e^{i θ₀} f'(ζ₀) / f(ζ₀)` is strictly negative and purely real. -/
theorem boundary_hopf_exterior_disk {c : ℂ} {r : ℝ} (hr : 0 < r) (θ₀ : ℝ) {f : ℂ → ℂ}
    (hf_an : AnalyticAt ℂ f (c + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)))
    (hf_norm : ‖f (c + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))‖ = 1)
    (hf_ext : ∃ δ > 0, ∀ z ∈ Metric.ball (c + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) δ,
      r < dist z c → ‖f z‖ < 1) :
    deriv f (c + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) ≠ 0 ∧
    ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I) *
      deriv f (c + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) /
      f (c + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))).re < 0 ∧
    ((r : ℂ) * Complex.exp ((θ₀ : ℂ) * I) *
      deriv f (c + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)) /
      f (c + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I))).im = 0 := by
  set ζ₀ : ℂ := c + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)
  set w₀ : ℂ := Complex.exp (-(θ₀ : ℂ) * I)
  obtain ⟨δ, hδ, hlt⟩ := hf_ext
  have hw₀_ne : w₀ ≠ 0 := Complex.exp_ne_zero _
  have hw₀_norm : ‖w₀‖ = 1 := by
    have : -(θ₀ : ℂ) * I = ((-θ₀ : ℝ) : ℂ) * I := by push_cast; ring
    rw [show w₀ = Complex.exp (((-θ₀ : ℝ) : ℂ) * I) by rw [← this]]
    exact Complex.norm_exp_ofReal_mul_I (-θ₀)
  have hinv_w₀ : w₀⁻¹ = Complex.exp ((θ₀ : ℂ) * I) := by
    rw [show w₀ = Complex.exp (-(θ₀ : ℂ) * I) from rfl, ← Complex.exp_neg]
    congr 1; ring
  have hmap_w₀ : c + (r : ℂ) / w₀ = ζ₀ := by
    rw [div_eq_mul_inv, hinv_w₀]
  have hfζ₀_ne : f ζ₀ ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hf_norm; norm_num at hf_norm
  let ψ : ℂ → ℂ := fun w => c + (r : ℂ) / w
  let h : ℂ → ℂ := fun w => f (ψ w)
  let H : ℂ → ℂ := fun w => h w / h w₀ - 1
  have hψ_w₀ : ψ w₀ = ζ₀ := hmap_w₀
  have hψ_an : AnalyticAt ℂ ψ w₀ :=
    analyticAt_const.add (analyticAt_const.div analyticAt_id hw₀_ne)
  have hh_an : AnalyticAt ℂ h w₀ := by
    have hcomp : AnalyticAt ℂ (f ∘ ψ) w₀ := AnalyticAt.comp (by rw [hψ_w₀]; exact hf_an) hψ_an
    exact hcomp
  have hh_w₀ : h w₀ = f ζ₀ := by simp [h, hψ_w₀]
  have hH_an : AnalyticAt ℂ H w₀ :=
    (hh_an.div analyticAt_const (by rw [show f (ψ w₀) = f ζ₀ from hh_w₀]; exact hfζ₀_ne)).sub
      analyticAt_const
  have hH_w₀ : H w₀ = 0 := by
    simp [H, hh_w₀, div_self hfζ₀_ne]
  -- Helper: along any ray `w(s) = w₀ * (1 - s * exp(i φ))` with `cos φ > 0`, for small `s > 0`,
  -- `‖h(w(s))‖ < 1`.
  have h_ray_lt : ∀ φ : ℝ, 0 < Real.cos φ →
      ∀ᶠ s : ℝ in 𝓝[>] 0, ‖h (w₀ * (1 - (s : ℂ) * Complex.exp ((φ : ℂ) * I)))‖ < 1 := by
    intro φ hφ
    let w : ℝ → ℂ := fun s => w₀ * (1 - (s : ℂ) * Complex.exp ((φ : ℂ) * I))
    have hw_cont : Continuous w := by fun_prop
    have hw0 : w 0 = w₀ := by simp [w]
    have hψ_tend : Tendsto (fun s : ℝ => ψ (w s)) (𝓝[>] 0) (𝓝 ζ₀) := by
      have h1 : Tendsto w (𝓝[>] 0) (𝓝 w₀) := by
        rw [← hw0]
        exact (hw_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (ψ ∘ w) (𝓝[>] 0) (𝓝 (ψ w₀)) :=
        hψ_an.continuousAt.tendsto.comp h1
      rw [hψ_w₀] at h2
      exact h2
    have hball_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, ψ (w s) ∈ Metric.ball ζ₀ δ :=
      hψ_tend.eventually (Metric.ball_mem_nhds ζ₀ hδ)
    have hs_ev : ∀ᶠ s : ℝ in 𝓝[>] 0, s ∈ Ioo (0 : ℝ) (min (2 * Real.cos φ) 1) :=
      Ioo_mem_nhdsGT (lt_min (by linarith) zero_lt_one)
    filter_upwards [hball_ev, hs_ev] with s hs_ball hs_Ioo
    have hs_pos : 0 < s := hs_Ioo.1
    have hs_lt_cos : s < 2 * Real.cos φ := lt_of_lt_of_le hs_Ioo.2 (min_le_left _ _)
    have hs_lt_one : s < 1 := lt_of_lt_of_le hs_Ioo.2 (min_le_right _ _)
    have hfactor_norm_sq : ‖1 - (s : ℂ) * Complex.exp ((φ : ℂ) * I)‖ ^ 2 < 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hre : (1 - (s : ℂ) * Complex.exp ((φ : ℂ) * I)).re = 1 - s * Real.cos φ := by
        rw [Complex.exp_mul_I]
        simp [mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
      have him : (1 - (s : ℂ) * Complex.exp ((φ : ℂ) * I)).im = -(s * Real.sin φ) := by
        rw [Complex.exp_mul_I]
        simp [mul_im, Complex.cos_ofReal_im, Complex.sin_ofReal_re]
      rw [hre, him]
      have htrig : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have hsq_eq : (1 - s * Real.cos φ) * (1 - s * Real.cos φ) +
          -(s * Real.sin φ) * -(s * Real.sin φ) = 1 - s * (2 * Real.cos φ - s) := by
        linear_combination s ^ 2 * htrig
      rw [hsq_eq]
      linarith [mul_pos hs_pos (sub_pos.mpr hs_lt_cos)]
    have hfactor_lt_one : ‖1 - (s : ℂ) * Complex.exp ((φ : ℂ) * I)‖ < 1 := by
      nlinarith [norm_nonneg (1 - (s : ℂ) * Complex.exp ((φ : ℂ) * I))]
    have hfactor_pos : 0 < ‖1 - (s : ℂ) * Complex.exp ((φ : ℂ) * I)‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖(s : ℂ) * Complex.exp ((φ : ℂ) * I)‖ ≤
          ‖1 - (s : ℂ) * Complex.exp ((φ : ℂ) * I)‖ := norm_sub_norm_le _ _
      simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le,
        Complex.norm_exp_ofReal_mul_I, mul_one] at htri
      linarith
    have hws_norm_lt : ‖w s‖ < 1 := by
      simp only [w, norm_mul, hw₀_norm, one_mul]
      exact hfactor_lt_one
    have hws_norm_pos : 0 < ‖w s‖ := by
      simp only [w, norm_mul, hw₀_norm, one_mul]
      exact hfactor_pos
    have hdist_gt : r < dist (ψ (w s)) c := by
      rw [dist_eq_norm, show ψ (w s) - c = (r : ℂ) / w s by simp [ψ],
        norm_div, Complex.norm_real, Real.norm_of_nonneg hr.le]
      exact (lt_div_iff₀ hws_norm_pos).mpr (by nlinarith)
    exact hlt (ψ (w s)) hs_ball hdist_gt
  -- Show `H` is not identically zero near `w₀`.
  have hH_not_zero : ¬ ∀ᶠ w in 𝓝 w₀, H w = 0 := by
    intro hzero
    let w : ℝ → ℂ := fun s => w₀ * (1 - (s : ℂ) * Complex.exp (((0 : ℝ) : ℂ) * I))
    have hw_tend : Tendsto w (𝓝[>] 0) (𝓝 w₀) := by
      have hc : Continuous w := by fun_prop
      have h0 : w 0 = w₀ := by simp [w]
      rw [← h0]
      exact (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h1 := h_ray_lt 0 (by norm_num)
    have h2 := hw_tend.eventually hzero
    obtain ⟨s, hs1, hs2⟩ := (h1.and h2).exists
    have hheq : h (w s) = h w₀ := by
      have : h (w s) / h w₀ = 1 := sub_eq_zero.mp hs2
      exact (div_eq_one_iff_eq (by rw [hh_w₀]; exact hfζ₀_ne)).mp this
    rw [hheq, hh_w₀, hf_norm] at hs1
    exact lt_irrefl 1 hs1
  -- Factor `H w = (w - w₀) ^ k * g w` with `g w₀ ≠ 0`.
  obtain ⟨k, g, hg_an, hg_ne, hH_fac⟩ :=
    (hH_an.exists_eventuallyEq_pow_smul_nonzero_iff).mpr hH_not_zero
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    subst hk_eq
    have h0 := hH_fac.self_of_nhds
    simp [hH_w₀] at h0
    exact hg_ne h0.symm
  -- Deduce `(g w₀ * (-w₀) ^ k * exp(i k φ)).re ≤ 0` for all `cos φ > 0`.
  set u : ℂ := g w₀ * (-w₀) ^ k
  have hu_ne : u ≠ 0 := mul_ne_zero hg_ne (pow_ne_zero k (neg_ne_zero.mpr hw₀_ne))
  have hu_ineq : ∀ φ : ℝ, 0 < Real.cos φ →
      (u * Complex.exp (((k : ℝ) * φ : ℂ) * I)).re ≤ 0 := by
    intro φ hφ
    let w : ℝ → ℂ := fun s => w₀ * (1 - (s : ℂ) * Complex.exp ((φ : ℂ) * I))
    have hw_cont : Continuous w := by fun_prop
    have hw0 : w 0 = w₀ := by simp [w]
    have hw_tend : Tendsto w (𝓝[>] 0) (𝓝 w₀) := by
      rw [← hw0]
      exact (hw_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
    have h1 := h_ray_lt φ hφ
    have h2 := hw_tend.eventually hH_fac
    have h_ev : ∀ᶠ s : ℝ in 𝓝[>] 0,
        (g (w s) * (-w₀) ^ k * Complex.exp (((k : ℝ) * φ : ℂ) * I)).re < 0 := by
      filter_upwards [h1, h2, self_mem_nhdsWithin] with s hs_lt hs_fac hs_pos
      have hs_pos' : (0 : ℝ) < s := hs_pos
      have hnorm_H : ‖1 + H (w s)‖ < 1 := by
        have : 1 + H (w s) = h (w s) / h w₀ := by simp [H]
        rw [this, norm_div, hh_w₀, hf_norm, div_one]
        exact hs_lt
      have hH_re_neg : (H (w s)).re < 0 := re_neg_of_norm_one_add_lt_one hnorm_H
      have hdiff : w s - w₀ = (s : ℂ) * ((-w₀) * Complex.exp ((φ : ℂ) * I)) := by
        simp only [w]; ring
      have hexp_pow : (Complex.exp ((φ : ℂ) * I)) ^ k =
          Complex.exp (((k : ℝ) * φ : ℂ) * I) := by
        rw [← Complex.exp_nat_mul]
        congr 1; push_cast; ring
      have hH_eq : H (w s) = ((s ^ k : ℝ) : ℂ) *
          (g (w s) * (-w₀) ^ k * Complex.exp (((k : ℝ) * φ : ℂ) * I)) := by
        rw [hs_fac, smul_eq_mul, hdiff, mul_pow, mul_pow, hexp_pow]
        push_cast; ring
      rw [hH_eq, Complex.re_ofReal_mul] at hH_re_neg
      exact (mul_neg_iff.mp hH_re_neg).resolve_right (fun hcon => by linarith [pow_pos hs_pos' k])
        |>.2
    have htend_re : Tendsto
        (fun s : ℝ => (g (w s) * (-w₀) ^ k * Complex.exp (((k : ℝ) * φ : ℂ) * I)).re)
        (𝓝[>] 0) (𝓝 (u * Complex.exp (((k : ℝ) * φ : ℂ) * I)).re) := by
      have hg_tend : Tendsto (fun s => g (w s)) (𝓝[>] 0) (𝓝 (g w₀)) :=
        hg_an.continuousAt.tendsto.comp hw_tend
      exact Complex.continuous_re.continuousAt.tendsto.comp
        ((hg_tend.mul tendsto_const_nhds).mul tendsto_const_nhds)
    exact le_of_tendsto htend_re (h_ev.mono fun _ hlt => hlt.le)
  -- Conclude `k = 1`, `u.re < 0`, `u.im = 0`.
  obtain ⟨hk1, hu_re, hu_im⟩ := radial_order_one_and_neg_real hu_ne hk_pos hu_ineq
  subst hk1
  -- Compute `g w₀ = deriv H w₀` and express `u = g w₀ * (-w₀)` in terms of `deriv f ζ₀`.
  have hderiv_H_eq_g : HasDerivAt H (g w₀) w₀ := by
    have hprod : HasDerivAt (fun w : ℂ => (w - w₀) * g w) (g w₀) w₀ := by
      have h1 : HasDerivAt (fun w : ℂ => w - w₀) 1 w₀ := (hasDerivAt_id w₀).sub_const w₀
      have h2 : HasDerivAt g (deriv g w₀) w₀ := hg_an.differentiableAt.hasDerivAt
      simpa using h1.fun_mul h2
    refine hprod.congr_of_eventuallyEq ?_
    filter_upwards [hH_fac] with w hw
    simpa [smul_eq_mul, pow_one] using hw
  have hderiv_ψ : HasDerivAt ψ (-(r : ℂ) / w₀ ^ 2) w₀ := by
    have h1 : HasDerivAt (fun w : ℂ => (r : ℂ) / w) (-(r : ℂ) / w₀ ^ 2) w₀ := by
      simpa using (hasDerivAt_const w₀ (r : ℂ)).fun_div (hasDerivAt_id w₀) hw₀_ne
    simpa [ψ] using h1.const_add c
  have hderiv_H_chain : HasDerivAt H
      ((deriv f ζ₀ * (-(r : ℂ) / w₀ ^ 2)) / f ζ₀) w₀ := by
    have hf_d : HasDerivAt f (deriv f ζ₀) (ψ w₀) := by
      rw [hψ_w₀]
      exact hf_an.differentiableAt.hasDerivAt
    have hh_d : HasDerivAt h (deriv f ζ₀ * (-(r : ℂ) / w₀ ^ 2)) w₀ :=
      hf_d.comp w₀ hderiv_ψ
    simpa [H, hh_w₀] using (hh_d.div_const (f ζ₀)).sub_const 1
  have hgw₀ : g w₀ = (deriv f ζ₀ * (-(r : ℂ) / w₀ ^ 2)) / f ζ₀ :=
    hderiv_H_eq_g.unique hderiv_H_chain
  have hu_eq : u = (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I) * deriv f ζ₀ / f ζ₀ := by
    simp only [u, pow_one, hgw₀, ← hinv_w₀]
    field_simp [hw₀_ne, hfζ₀_ne]
  have hderiv_ne : deriv f ζ₀ ≠ 0 := by
    intro h0
    rw [h0, mul_zero, zero_div] at hu_eq
    exact hu_ne hu_eq
  rw [hu_eq] at hu_re hu_im
  exact ⟨hderiv_ne, hu_re, hu_im⟩

/-!
## Section 2: Integrality & Strict Negative Winding Number via Boundary Hopf Lemma
-/

/-- The winding number `circleWinding f c r` of a function that is differentiable with continuous
derivative and nonvanishing on `Metric.sphere c r` is an integer. -/
theorem circleWinding_eq_int {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf_diff : ∀ ζ ∈ Metric.sphere c r, DifferentiableAt ℂ f ζ)
    (hf'_cont : ContinuousOn (deriv f) (Metric.sphere c r))
    (hf_ne : ∀ ζ ∈ Metric.sphere c r, f ζ ≠ 0) :
    ∃ k : ℤ, circleWinding f c r = (k : ℂ) := by
  let γ : ℝ → ℂ := circleMap c r
  let g : ℝ → ℂ := fun θ => deriv (f ∘ γ) θ / f (γ θ)
  have hγ_mem : ∀ θ : ℝ, γ θ ∈ Metric.sphere c r := fun θ => circleMap_mem_sphere c hr.le θ
  have hcomp_deriv : ∀ θ : ℝ,
      HasDerivAt (f ∘ γ) (deriv (circleMap c r) θ * deriv f (γ θ)) θ := by
    intro θ
    simpa [smul_eq_mul] using (hf_diff _ (hγ_mem θ)).hasDerivAt.scomp θ (hasDerivAt_circleMap c r θ)
  have hf_cont_sphere : ContinuousOn f (Metric.sphere c r) := fun ζ hζ =>
    (hf_diff ζ hζ).continuousAt.continuousWithinAt
  have hg_cont : Continuous g := by
    have heq : g = fun θ => (circleMap 0 r θ * I * deriv f (γ θ)) / f (γ θ) := by
      ext θ
      simp only [g, (hcomp_deriv θ).deriv, deriv_circleMap]
    rw [heq]
    have hγ_cont : Continuous γ := continuous_circleMap c r
    have hγ0_cont : Continuous (circleMap 0 r) := continuous_circleMap 0 r
    have h1 : Continuous (fun θ => deriv f (γ θ)) :=
      hf'_cont.comp_continuous hγ_cont hγ_mem
    have h2 : Continuous (fun θ => f (γ θ)) :=
      hf_cont_sphere.comp_continuous hγ_cont hγ_mem
    exact ((hγ0_cont.mul continuous_const).mul h1).div h2 (fun θ => hf_ne _ (hγ_mem θ))
  let G : ℝ → ℂ := fun t => ∫ θ in (0 : ℝ)..t, g θ
  let F : ℝ → ℂ := fun t => f (γ t) * Complex.exp (-G t)
  have hG_deriv : ∀ t : ℝ, HasDerivAt G (g t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right
      (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t))
      hg_cont.continuousAt
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := by
    intro t
    have h1 : HasDerivAt (fun s => f (γ s)) (deriv (f ∘ γ) t) t := by
      rw [(hcomp_deriv t).deriv]
      exact hcomp_deriv t
    have h2 : HasDerivAt (fun s => Complex.exp (-G s)) (Complex.exp (-G t) * (-g t)) t :=
      (hG_deriv t).neg.cexp
    have hprod := h1.fun_mul h2
    have hzero : deriv (f ∘ γ) t * Complex.exp (-G t) +
        f (γ t) * (Complex.exp (-G t) * -g t) = 0 := by
      have hfne := hf_ne _ (hγ_mem t)
      simp only [g]
      field_simp [hfne]
      ring
    rw [hzero] at hprod
    exact hprod
  have hF_const : F (2 * π) = F 0 := by
    have hdiff : Differentiable ℝ F := fun t => (hF_deriv t).differentiableAt
    have hzero : ∀ t, deriv F t = 0 := fun t => (hF_deriv t).deriv
    exact is_const_of_deriv_eq_zero hdiff hzero (2 * π) 0
  have hγ_2pi : γ (2 * π) = γ 0 := by
    simpa [γ] using periodic_circleMap c r 0
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hexp_neg_eq_one : Complex.exp (-G (2 * π)) = 1 := by
    simp only [F, hγ_2pi, hG0, neg_zero, Complex.exp_zero, mul_one] at hF_const
    have hf0_ne : f (γ 0) ≠ 0 := hf_ne _ (hγ_mem 0)
    exact mul_left_cancel₀ hf0_ne (by simpa [mul_one] using hF_const)
  have hexp_eq_one : Complex.exp (G (2 * π)) = 1 := by
    have h1 := congr_arg (fun z => z⁻¹) hexp_neg_eq_one
    simpa [Complex.exp_neg] using h1
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp_eq_one
  refine ⟨k, ?_⟩
  rw [circleWinding_eq_intervalIntegral_comp hr.le hf_diff]
  change (2 * (↑π : ℂ) * I)⁻¹ * G (2 * π) = (k : ℂ)
  rw [hk]
  have h2piI : (2 * (↑π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  field_simp [h2piI]

/-- **Strict Negative Integer Winding Number via Boundary Hopf Lemma**:
If `f` is analytic on a neighborhood of `Metric.sphere c r` (`r > 0`), has unit modulus on
`Metric.sphere c r`, and satisfies `‖f z‖ < 1` on a thin exterior annulus `r < dist z c < r + δ`,
then `circleWinding f c r` is an integer `k ≤ -1`. -/
theorem circleWinding_le_neg_one_of_hopf {c : ℂ} {r : ℝ} (hr : 0 < r) {f : ℂ → ℂ}
    (hf_an : AnalyticOnNhd ℂ f (Metric.sphere c r))
    (hf_norm : ∀ ζ ∈ Metric.sphere c r, ‖f ζ‖ = 1)
    (hf_ext : ∃ δ > 0, ∀ z : ℂ, r < dist z c → dist z c < r + δ → ‖f z‖ < 1) :
    ∃ k : ℤ, k ≤ -1 ∧ circleWinding f c r = (k : ℂ) := by
  obtain ⟨δ, hδ, hlt⟩ := hf_ext
  have hf_diff : ∀ ζ ∈ Metric.sphere c r, DifferentiableAt ℂ f ζ := fun ζ hζ =>
    (hf_an ζ hζ).differentiableAt
  have hf'_cont : ContinuousOn (deriv f) (Metric.sphere c r) := fun ζ hζ =>
    (hf_an ζ hζ).deriv.continuousAt.continuousWithinAt
  have hf_ne : ∀ ζ ∈ Metric.sphere c r, f ζ ≠ 0 := fun ζ hζ h0 => by
    have := hf_norm ζ hζ; rw [h0, norm_zero] at this; norm_num at this
  obtain ⟨k, hk⟩ := circleWinding_eq_int hr hf_diff hf'_cont hf_ne
  -- Apply `boundary_hopf_exterior_disk` at every angle `θ`.
  let h : ℝ → ℂ := fun θ =>
    (r : ℂ) * Complex.exp ((θ : ℂ) * I) * deriv f (circleMap c r θ) / f (circleMap c r θ)
  have hhopf : ∀ θ : ℝ, (h θ).re < 0 ∧ (h θ).im = 0 := by
    intro θ
    have hmem : circleMap c r θ ∈ Metric.sphere c r := circleMap_mem_sphere c hr.le θ
    have h_ext_ball : ∃ δ' > 0, ∀ z ∈ Metric.ball (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) δ',
        r < dist z c → ‖f z‖ < 1 := by
      refine ⟨δ, hδ, fun z hz hgt => hlt z hgt ?_⟩
      have hdist_c : dist (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) c = r := by
        simpa [Metric.mem_sphere] using hmem
      have htri : dist z c ≤ dist z (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) +
          dist (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)) c := dist_triangle _ _ _
      rw [Metric.mem_ball] at hz
      linarith
    have hres := boundary_hopf_exterior_disk hr θ (hf_an _ hmem) (hf_norm _ hmem) h_ext_ball
    exact ⟨hres.2.1, hres.2.2⟩
  -- Rewrite the winding number as a real integral of `(h θ).re`.
  have hh_real : ∀ θ : ℝ, h θ = ((h θ).re : ℂ) := fun θ =>
    Complex.ext (by simp) (by simpa using (hhopf θ).2)
  have hw_eq : circleWinding f c r =
      (((2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), (h θ).re : ℝ) : ℂ) := by
    rw [circleWinding_eq_intervalIntegral_radial]
    have hcongr : (∫ θ in (0 : ℝ)..(2 * π), h θ) =
        ((∫ θ in (0 : ℝ)..(2 * π), (h θ).re : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun θ _ => hh_real θ
    change (2 * (↑π : ℂ))⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), h θ = _
    rw [hcongr]
    push_cast
    rfl
  -- Continuity of `θ ↦ (h θ).re` on `[0, 2π]` gives a negative upper bound `M < 0`.
  have hh_cont : Continuous (fun θ : ℝ => (h θ).re) := by
    have hγ_cont : Continuous (circleMap c r) := continuous_circleMap c r
    have hγ_mem : ∀ θ, circleMap c r θ ∈ Metric.sphere c r := fun θ => circleMap_mem_sphere c hr.le θ
    have hf_cont : ContinuousOn f (Metric.sphere c r) := fun ζ hζ =>
      (hf_diff ζ hζ).continuousAt.continuousWithinAt
    have h1 : Continuous (fun θ => deriv f (circleMap c r θ)) :=
      hf'_cont.comp_continuous hγ_cont hγ_mem
    have h2 : Continuous (fun θ => f (circleMap c r θ)) :=
      hf_cont.comp_continuous hγ_cont hγ_mem
    have hh_c : Continuous h := by
      refine (((continuous_const.mul
        ((Complex.continuous_ofReal.mul continuous_const).cexp)).mul h1).div h2
        (fun θ => hf_ne _ (hγ_mem θ)))
    exact Complex.continuous_re.comp hh_c
  have hnonempty : (Icc (0 : ℝ) (2 * π)).Nonempty :=
    nonempty_Icc.mpr (by positivity)
  obtain ⟨θ_max, _, hθ_max⟩ := isCompact_Icc.exists_isMaxOn hnonempty hh_cont.continuousOn
  set M : ℝ := (h θ_max).re
  have hM_neg : M < 0 := (hhopf θ_max).1
  have hint_le : ∫ θ in (0 : ℝ)..(2 * π), (h θ).re ≤ ∫ _ in (0 : ℝ)..(2 * π), M :=
    intervalIntegral.integral_mono_on (by positivity)
      (hh_cont.intervalIntegrable 0 (2 * π)) intervalIntegrable_const
      (fun θ hθ => hθ_max hθ)
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  have hint_neg : ∫ θ in (0 : ℝ)..(2 * π), (h θ).re < 0 :=
    lt_of_le_of_lt hint_le (mul_neg_of_pos_of_neg Real.two_pi_pos hM_neg)
  have hk_real : (k : ℝ) = (2 * π)⁻¹ * ∫ θ in (0 : ℝ)..(2 * π), (h θ).re := by
    have hre := congr_arg Complex.re (hk.symm.trans hw_eq)
    simpa using hre
  have hk_neg : (k : ℝ) < 0 := by
    rw [hk_real]
    exact mul_neg_of_pos_of_neg (inv_pos.mpr Real.two_pi_pos) hint_neg
  have hk_int_lt : k < 0 := by exact_mod_cast hk_neg
  exact ⟨k, by omega, hk⟩

/-!
## Section 3: Winding Number Calculus & Exact Circle Trig Identity
-/

/-- Exact algebraic identity on `Metric.sphere c r` for `(ζ - ζ₀)²`. -/
theorem circle_sub_sq_identity (c : ℂ) {r : ℝ} (hr : 0 < r) (θ θ₀ : ℝ) :
    let ζ : ℂ := c + (r : ℂ) * Complex.exp ((θ : ℂ) * I)
    let ζ₀ : ℂ := c + (r : ℂ) * Complex.exp ((θ₀ : ℂ) * I)
    (ζ - ζ₀) ^ 2 =
      ((4 * r ^ 2 * Real.sin ((θ - θ₀) / 2) ^ 2 : ℝ) : ℂ) *
        (-Complex.exp ((θ₀ : ℂ) * I)) * ((ζ - c) / (r : ℂ)) := by
  intro ζ ζ₀
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hsub : ζ - ζ₀ = (r : ℂ) * (Complex.exp ((θ : ℂ) * I) - Complex.exp ((θ₀ : ℂ) * I)) := by
    simp only [ζ, ζ₀]; ring
  have hquot : (ζ - c) / (r : ℂ) = Complex.exp ((θ : ℂ) * I) := by
    simp only [ζ, add_sub_cancel_left]
    exact mul_div_cancel_left₀ _ hr_ne
  rw [hsub, hquot]
  have hsin_sq : (4 : ℂ) * ((Real.sin ((θ - θ₀) / 2) : ℝ) : ℂ) ^ 2 =
      -(Complex.exp ((((θ - θ₀) / 2 : ℝ) : ℂ) * I) -
        Complex.exp (-((((θ - θ₀) / 2 : ℝ) : ℂ) * I))) ^ 2 := by
    rw [Complex.ofReal_sin, Complex.sin]
    have hneg : -((((θ - θ₀) / 2 : ℝ) : ℂ) * I) = -(((θ - θ₀) / 2 : ℝ) : ℂ) * I := by ring
    rw [hneg, div_pow, mul_pow, Complex.I_sq]
    ring
  set α : ℂ := (((θ - θ₀) / 2 : ℝ) : ℂ) * I
  have ha1 : Complex.exp α * Complex.exp α * Complex.exp ((θ₀ : ℂ) * I) *
      Complex.exp ((θ : ℂ) * I) = (Complex.exp ((θ : ℂ) * I)) ^ 2 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, sq, ← Complex.exp_add]
    congr 1
    simp only [α]
    push_cast
    ring
  have ha2 : Complex.exp (-α) * Complex.exp (-α) * Complex.exp ((θ₀ : ℂ) * I) *
      Complex.exp ((θ : ℂ) * I) = (Complex.exp ((θ₀ : ℂ) * I)) ^ 2 := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add, sq, ← Complex.exp_add]
    congr 1
    simp only [α]
    push_cast
    ring
  have ha3 : Complex.exp α * Complex.exp (-α) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hcast : ((4 * r ^ 2 * Real.sin ((θ - θ₀) / 2) ^ 2 : ℝ) : ℂ) =
      (r : ℂ) ^ 2 * ((4 : ℂ) * ((Real.sin ((θ - θ₀) / 2) : ℝ) : ℂ) ^ 2) := by
    push_cast; ring
  rw [hcast, hsin_sq]
  calc
    ((r : ℂ) * (Complex.exp ((θ : ℂ) * I) - Complex.exp ((θ₀ : ℂ) * I))) ^ 2
        = (r : ℂ) ^ 2 * ((Complex.exp ((θ : ℂ) * I)) ^ 2 -
            2 * (Complex.exp ((θ₀ : ℂ) * I) * Complex.exp ((θ : ℂ) * I)) +
            (Complex.exp ((θ₀ : ℂ) * I)) ^ 2) := by ring
    _ = (r : ℂ) ^ 2 * (Complex.exp α * Complex.exp α * Complex.exp ((θ₀ : ℂ) * I) *
            Complex.exp ((θ : ℂ) * I) -
            2 * (Complex.exp α * Complex.exp (-α)) * Complex.exp ((θ₀ : ℂ) * I) *
            Complex.exp ((θ : ℂ) * I) +
            Complex.exp (-α) * Complex.exp (-α) * Complex.exp ((θ₀ : ℂ) * I) *
            Complex.exp ((θ : ℂ) * I)) := by rw [ha1, ha2, ha3, mul_one]; ring
    _ = (r : ℂ) ^ 2 * -(Complex.exp α - Complex.exp (-α)) ^ 2 *
          -Complex.exp ((θ₀ : ℂ) * I) * Complex.exp ((θ : ℂ) * I) := by ring

/-- A holomorphic function whose values on `Metric.sphere c r` are strictly positive reals has
winding number `0`. -/
theorem circleWinding_of_pos_real {F : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    {U : Set ℂ} (hU : IsOpen U) (hsub : Metric.sphere c r ⊆ U)
    (hF : DifferentiableOn ℂ F U)
    (hpos : ∀ θ : ℝ, 0 < (F (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I))).re ∧
      (F (c + (r : ℂ) * Complex.exp ((θ : ℂ) * I))).im = 0) :
    circleWinding F c r = 0 := by
  let γ : ℝ → ℂ := circleMap c r
  let φ : ℝ → ℝ := fun t => (F (γ t)).re
  have hF_an : AnalyticOnNhd ℂ F U := hF.analyticOnNhd hU
  have hF_diff : ∀ ζ ∈ Metric.sphere c r, DifferentiableAt ℂ F ζ := fun ζ hζ =>
    (hF_an ζ (hsub hζ)).differentiableAt
  have hF'_cont : ContinuousOn (deriv F) (Metric.sphere c r) := fun ζ hζ =>
    (hF_an ζ (hsub hζ)).deriv.continuousAt.continuousWithinAt
  have hγ_mem : ∀ t : ℝ, γ t ∈ Metric.sphere c r := fun t => circleMap_mem_sphere c hr.le t
  have hcomp_deriv : ∀ t : ℝ,
      HasDerivAt (F ∘ γ) (deriv (circleMap c r) t * deriv F (γ t)) t := fun t => by
    simpa [smul_eq_mul] using (hF_diff _ (hγ_mem t)).hasDerivAt.scomp t (hasDerivAt_circleMap c r t)
  have hFγ_real : ∀ t : ℝ, F (γ t) = (φ t : ℂ) := fun t =>
    Complex.ext (by simp [φ]) (by simpa [γ, circleMap] using (hpos t).2)
  have hderiv_im_zero : ∀ t : ℝ, (deriv (F ∘ γ) t).im = 0 := by
    intro t
    have h1 : HasDerivAt (F ∘ γ) (deriv (F ∘ γ) t) t := by
      rw [(hcomp_deriv t).deriv]; exact hcomp_deriv t
    have him1 : HasDerivAt (fun s => (F (γ s)).im) (deriv (F ∘ γ) t).im t :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt t h1
    have him0 : HasDerivAt (fun s => (F (γ s)).im) 0 t := by
      have heq : (fun s : ℝ => (F (γ s)).im) = fun _ => (0 : ℝ) := by
        ext s; exact (hpos s).2
      rw [heq]; exact hasDerivAt_const t (0 : ℝ)
    exact him1.unique him0
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (deriv (F ∘ γ) t).re t := by
    intro t
    have h1 : HasDerivAt (F ∘ γ) (deriv (F ∘ γ) t) t := by
      rw [(hcomp_deriv t).deriv]; exact hcomp_deriv t
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t h1
  have hlog_deriv : ∀ t : ℝ, HasDerivAt (fun s => Real.log (φ s)) ((deriv (F ∘ γ) t).re / φ t) t :=
    fun t => (hφ_deriv t).log (hpos t).1.ne'
  have hquot_eq : ∀ t : ℝ,
      deriv (F ∘ γ) t / F (γ t) = (((deriv (F ∘ γ) t).re / φ t : ℝ) : ℂ) := by
    intro t
    have hnum : deriv (F ∘ γ) t = ((deriv (F ∘ γ) t).re : ℂ) :=
      Complex.ext (by simp) (by simpa using hderiv_im_zero t)
    rw [hnum, hFγ_real t]
    push_cast
    rfl
  have hreal_cont : Continuous (fun t : ℝ => (deriv (F ∘ γ) t).re / φ t) := by
    have hγ_cont : Continuous γ := continuous_circleMap c r
    have hγ0_cont : Continuous (circleMap 0 r) := continuous_circleMap 0 r
    have h1 : Continuous (fun t => deriv F (γ t)) :=
      hF'_cont.comp_continuous hγ_cont hγ_mem
    have hd_cont : Continuous (fun t => deriv (F ∘ γ) t) := by
      have heq : (fun t => deriv (F ∘ γ) t) = fun t => circleMap 0 r t * I * deriv F (γ t) := by
        ext t; rw [(hcomp_deriv t).deriv, deriv_circleMap]
      rw [heq]
      exact (hγ0_cont.mul continuous_const).mul h1
    have hF_cont_s : ContinuousOn F (Metric.sphere c r) := fun ζ hζ =>
      (hF_diff ζ hζ).continuousAt.continuousWithinAt
    have hF_cont : Continuous (fun t => F (γ t)) :=
      hF_cont_s.comp_continuous hγ_cont hγ_mem
    have hφ_cont : Continuous φ := Complex.continuous_re.comp hF_cont
    exact (Complex.continuous_re.comp hd_cont).div hφ_cont (fun t => (hpos t).1.ne')
  have hint_real : ∫ t in (0 : ℝ)..(2 * π), (deriv (F ∘ γ) t).re / φ t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hlog_deriv t)
      (hreal_cont.intervalIntegrable 0 (2 * π))]
    have hγ2pi : γ (2 * π) = γ 0 := by simpa [γ] using periodic_circleMap c r 0
    simp [φ, hγ2pi]
  rw [circleWinding_eq_intervalIntegral_comp hr.le hF_diff]
  have hint_c : (∫ t in (0 : ℝ)..(2 * π), deriv (F ∘ γ) t / F (γ t)) = 0 := by
    have hcongr : (∫ t in (0 : ℝ)..(2 * π), deriv (F ∘ γ) t / F (γ t)) =
        ((∫ t in (0 : ℝ)..(2 * π), (deriv (F ∘ γ) t).re / φ t : ℝ) : ℂ) := by
      rw [← intervalIntegral.integral_ofReal]
      exact intervalIntegral.integral_congr fun t _ => hquot_eq t
    rw [hcongr, hint_real, Complex.ofReal_zero]
  rw [hint_c, mul_zero]

/-- Winding number of a constant function is `0`. -/
theorem circleWinding_const (a c : ℂ) (r : ℝ) :
    circleWinding (fun _ => a) c r = 0 := by
  unfold circleWinding
  simp [circleIntegral]

/-- Congruence of `circleWinding` for functions agreeing on an open neighborhood of the circle. -/
theorem circleWinding_congr_of_eqOn {f g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {U : Set ℂ} (hU : IsOpen U) (hsub : Metric.sphere c r ⊆ U)
    (heq : Set.EqOn f g U) :
    circleWinding f c r = circleWinding g c r := by
  unfold circleWinding
  congr 1
  refine circleIntegral.integral_congr hr fun z hz => ?_
  have hzU : z ∈ U := hsub hz
  have hf_eq : f =ᶠ[𝓝 z] g := heq.eventuallyEq_of_mem (hU.mem_nhds hzU)
  rw [hf_eq.deriv_eq, heq hzU]

private lemma circleIntegrable_logDeriv {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {U : Set ℂ} (hU : IsOpen U) (hsub : Metric.sphere c r ⊆ U)
    (hf : DifferentiableOn ℂ f U)
    (hf_ne : ∀ z ∈ Metric.sphere c r, f z ≠ 0) :
    CircleIntegrable (fun z => deriv f z / f z) c r := by
  have hf_an : AnalyticOnNhd ℂ f U := hf.analyticOnNhd hU
  have hcont : ContinuousOn (fun z => deriv f z / f z) (Metric.sphere c r) := by
    refine ContinuousOn.div ?_ ?_ hf_ne
    · exact fun z hz => (hf_an z (hsub hz)).deriv.continuousAt.continuousWithinAt
    · exact fun z hz => (hf_an z (hsub hz)).continuousAt.continuousWithinAt
  exact hcont.circleIntegrable hr

/-- Product rule for `circleWinding`. -/
theorem circleWinding_mul {f g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {U : Set ℂ} (hU : IsOpen U) (hsub : Metric.sphere c r ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf_ne : ∀ z ∈ Metric.sphere c r, f z ≠ 0)
    (hg_ne : ∀ z ∈ Metric.sphere c r, g z ≠ 0) :
    circleWinding (fun z => f z * g z) c r = circleWinding f c r + circleWinding g c r := by
  unfold circleWinding
  have hcongr : Set.EqOn (fun z => deriv (fun w => f w * g w) z / (f z * g z))
      (fun z => deriv f z / f z + deriv g z / g z) (Metric.sphere c r) := by
    intro z hz
    have hfd : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds (hsub hz))
    have hgd : DifferentiableAt ℂ g z := hg.differentiableAt (hU.mem_nhds (hsub hz))
    have hdm : deriv (fun w => f w * g w) z = deriv f z * g z + f z * deriv g z :=
      deriv_fun_mul hfd hgd
    have hfz := hf_ne z hz
    have hgz := hg_ne z hz
    dsimp only
    rw [hdm]
    field_simp [hfz, hgz]
  rw [circleIntegral.integral_congr hr hcongr,
    circleIntegral.integral_add
      (circleIntegrable_logDeriv hr hU hsub hf hf_ne)
      (circleIntegrable_logDeriv hr hU hsub hg hg_ne),
    mul_add]

/-- Quotient rule for `circleWinding`. -/
theorem circleWinding_div {f g : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {U : Set ℂ} (hU : IsOpen U) (hsub : Metric.sphere c r ⊆ U)
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf_ne : ∀ z ∈ Metric.sphere c r, f z ≠ 0)
    (hg_ne : ∀ z ∈ Metric.sphere c r, g z ≠ 0) :
    circleWinding (fun z => f z / g z) c r = circleWinding f c r - circleWinding g c r := by
  unfold circleWinding
  have hcongr : Set.EqOn (fun z => deriv (fun w => f w / g w) z / (f z / g z))
      (fun z => deriv f z / f z - deriv g z / g z) (Metric.sphere c r) := by
    intro z hz
    have hfd : DifferentiableAt ℂ f z := hf.differentiableAt (hU.mem_nhds (hsub hz))
    have hgd : DifferentiableAt ℂ g z := hg.differentiableAt (hU.mem_nhds (hsub hz))
    have hfz := hf_ne z hz
    have hgz := hg_ne z hz
    have hdd : deriv (fun w => f w / g w) z =
        (deriv f z * g z - f z * deriv g z) / g z ^ 2 :=
      deriv_fun_div hfd hgd hgz
    dsimp only
    rw [hdd]
    field_simp [hfz, hgz]
  rw [circleIntegral.integral_congr hr hcongr,
    circleIntegral.integral_sub
      (circleIntegrable_logDeriv hr hU hsub hf hf_ne)
      (circleIntegrable_logDeriv hr hU hsub hg hg_ne),
    mul_sub]

/-- Power rule for `circleWinding`. -/
theorem circleWinding_pow {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 ≤ r)
    {U : Set ℂ} (hU : IsOpen U) (hsub : Metric.sphere c r ⊆ U)
    (hf : DifferentiableOn ℂ f U)
    (hf_ne : ∀ z ∈ Metric.sphere c r, f z ≠ 0) (m : ℕ) :
    circleWinding (fun z => (f z) ^ m) c r = (m : ℂ) * circleWinding f c r := by
  induction m with
  | zero =>
    simpa using circleWinding_const 1 c r
  | succ m ih =>
    have hpow : (fun z => (f z) ^ (m + 1)) = (fun z => (f z) ^ m * f z) := by
      ext z; exact pow_succ (f z) m
    rw [hpow, circleWinding_mul hr hU hsub (hf.fun_pow m) hf
      (fun z hz => pow_ne_zero m (hf_ne z hz)) hf_ne, ih]
    push_cast
    ring

/-- Winding number of `z ↦ z - c` around `C(c, r)` is `1` for `r > 0`. -/
theorem circleWinding_sub_center (c : ℂ) {r : ℝ} (hr : 0 < r) :
    circleWinding (fun z => z - c) c r = 1 := by
  unfold circleWinding
  have hderiv : (fun z : ℂ => deriv (fun w => w - c) z / (z - c)) = fun z => (z - c)⁻¹ := by
    ext z
    have h1 : HasDerivAt (fun w : ℂ => w - c) 1 z := (hasDerivAt_id z).sub_const c
    rw [h1.deriv, one_div]
  rw [hderiv, circleIntegral.integral_sub_inv_of_mem_ball (Metric.mem_ball_self hr)]
  have h2piI : (2 * (↑π : ℂ) * I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  exact inv_mul_cancel₀ h2piI

/-- Winding number of `z ↦ z - a` around `C(c, r)` is `0` when `a ∉ closedBall c r`. -/
theorem circleWinding_sub_outside {c a : ℂ} {r : ℝ} (hr : 0 < r)
    (ha : a ∉ Metric.closedBall c r) :
    circleWinding (fun z => z - a) c r = 0 := by
  unfold circleWinding
  have hderiv : (fun z : ℂ => deriv (fun w => w - a) z / (z - a)) = fun z => (z - a)⁻¹ := by
    ext z
    have h1 : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
    rw [h1.deriv, one_div]
  rw [hderiv]
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => (z - a)⁻¹) (Metric.closedBall c r) := by
    refine (differentiableOn_id.sub (differentiableOn_const a)).inv ?_
    intro z hz h0
    have hza : z = a := sub_eq_zero.mp h0
    exact ha (hza ▸ hz)
  have hzero : (∮ z in C(c, r), (z - a)⁻¹) = 0 :=
    (hdiff.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
  rw [hzero, mul_zero]

/-- Finite product rule for `circleWinding`. -/
theorem circleWinding_finset_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℂ → ℂ)
    {c : ℂ} {r : ℝ} (hr : 0 ≤ r) {U : Set ℂ} (hU : IsOpen U)
    (hsub : Metric.sphere c r ⊆ U)
    (hf : ∀ i ∈ s, DifferentiableOn ℂ (f i) U)
    (hf_ne : ∀ i ∈ s, ∀ z ∈ Metric.sphere c r, f i z ≠ 0) :
    circleWinding (fun z => ∏ i ∈ s, f i z) c r = ∑ i ∈ s, circleWinding (f i) c r := by
  induction s using Finset.induction_on with
  | empty =>
    simpa using circleWinding_const 1 c r
  | @insert a t ha ih =>
    have hprod_eq : (fun z => ∏ i ∈ insert a t, f i z) =
        fun z => f a z * ∏ i ∈ t, f i z := by
      ext z; exact Finset.prod_insert ha
    have hdiff_t : DifferentiableOn ℂ (fun z => ∏ i ∈ t, f i z) U := by
      intro z hz
      exact DifferentiableWithinAt.fun_finsetProd fun i hi => hf i (Finset.mem_insert_of_mem hi) z hz
    have hne_t : ∀ z ∈ Metric.sphere c r, (∏ i ∈ t, f i z) ≠ 0 := fun z hz =>
      Finset.prod_ne_zero_iff.mpr fun i hi => hf_ne i (Finset.mem_insert_of_mem hi) z hz
    rw [hprod_eq, circleWinding_mul hr hU hsub (hf a (Finset.mem_insert_self a t)) hdiff_t
      (hf_ne a (Finset.mem_insert_self a t)) hne_t,
      Finset.sum_insert ha,
      ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
         (fun i hi => hf_ne i (Finset.mem_insert_of_mem hi))]

/-!
## Section 4: Finite Zero Factorization & Multi-Hole Cauchy Log-Derivative Sum
-/

private lemma differentiableOn_iterate_dslope {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (k : ℕ) :
    DifferentiableOn ℂ ((Function.swap dslope a)^[k] f) U := by
  induction k with
  | zero => exact hf
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact (Complex.differentiableOn_dslope (hU.mem_nhds ha)).mpr ih

private lemma analyticOnNhd_factor_single_zero {U : Set ℂ} (hU : IsOpen U) {a : ℂ} (ha : a ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hfa : f a = 0)
    (hnot : ¬ ∀ᶠ z in 𝓝 a, f z = 0) :
    ∃ (k : ℕ) (g : ℂ → ℂ),
      0 < k ∧ AnalyticOnNhd ℂ g U ∧ g a ≠ 0 ∧ ∀ z : ℂ, f z = (z - a) ^ k * g z := by
  obtain ⟨p, hp⟩ := hf a ha
  have hp_ne : p ≠ 0 := mt hp.locally_zero_iff.mpr hnot
  set k : ℕ := p.order
  set g : ℂ → ℂ := (Function.swap dslope a)^[k] f
  have hga_ne : g a ≠ 0 := hp.iterate_dslope_fslope_ne_zero hp_ne
  have hfac : ∀ z : ℂ, f z = (z - a) ^ k * g z := fun z => by
    simpa [g, smul_eq_mul] using hp.eq_pow_order_mul_iterate_dslope z
  have hk_pos : 0 < k := by
    by_contra hk0
    have hkeq : k = 0 := by omega
    have h0 := hfac a
    rw [hkeq, pow_zero, one_mul] at h0
    exact hga_ne (h0.symm.trans hfa)
  have hg_an : AnalyticOnNhd ℂ g U := by
    rw [analyticOnNhd_iff_differentiableOn hU]
    exact differentiableOn_iterate_dslope hU ha ((analyticOnNhd_iff_differentiableOn hU).mp hf) k
  exact ⟨k, g, hk_pos, hg_an, hga_ne, hfac⟩

private lemma analytic_factor_finset_zeros {U : Set ℂ} (hU : IsOpen U)
    (Z : Finset ℂ) {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q U)
    (hZ_sub : ∀ a ∈ Z, a ∈ U)
    (hZ_zero : ∀ a ∈ Z, q a = 0)
    (hZ_not : ∀ a ∈ Z, ¬ ∀ᶠ z in 𝓝 a, q z = 0) :
    ∃ (m : ℂ → ℕ) (Q : ℂ → ℂ),
      (∀ a ∈ Z, 0 < m a) ∧
      AnalyticOnNhd ℂ Q U ∧
      (∀ a ∈ Z, Q a ≠ 0) ∧
      (∀ z : ℂ, q z = (∏ a ∈ Z, (z - a) ^ m a) * Q z) := by
  induction Z using Finset.induction_on generalizing q with
  | empty =>
    exact ⟨fun _ => 0, q, by simp, hq, by simp, fun z => by simp⟩
  | @insert a t ha ih =>
    have haU : a ∈ U := hZ_sub a (Finset.mem_insert_self a t)
    have hqa : q a = 0 := hZ_zero a (Finset.mem_insert_self a t)
    have hnot_a : ¬ ∀ᶠ z in 𝓝 a, q z = 0 := hZ_not a (Finset.mem_insert_self a t)
    obtain ⟨k, q₁, hk_pos, hq₁_an, hq₁_a_ne, hfac_a⟩ :=
      analyticOnNhd_factor_single_zero hU haU hq hqa hnot_a
    have ht_sub : ∀ b ∈ t, b ∈ U := fun b hb => hZ_sub b (Finset.mem_insert_of_mem hb)
    have ht_zero : ∀ b ∈ t, q₁ b = 0 := by
      intro b hb
      have hba : b ≠ a := fun h => ha (h ▸ hb)
      have hqb : q b = 0 := hZ_zero b (Finset.mem_insert_of_mem hb)
      rw [hfac_a b] at hqb
      exact (mul_eq_zero.mp hqb).resolve_left (pow_ne_zero k (sub_ne_zero.mpr hba))
    have ht_not : ∀ b ∈ t, ¬ ∀ᶠ z in 𝓝 b, q₁ z = 0 := by
      intro b hb hzero
      apply hZ_not b (Finset.mem_insert_of_mem hb)
      filter_upwards [hzero] with z hz
      rw [hfac_a z, hz, mul_zero]
    obtain ⟨m', Q, hm'_pos, hQ_an, hQ_t_ne, hfac_t⟩ := ih hq₁_an ht_sub ht_zero ht_not
    let m : ℂ → ℕ := Function.update m' a k
    have hm_pos : ∀ b ∈ insert a t, 0 < m b := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbt
      · simpa [m] using hk_pos
      · have hba : b ≠ a := fun h => ha (h ▸ hbt)
        simpa [m, Function.update_of_ne hba] using hm'_pos b hbt
    have hQ_ne : ∀ b ∈ insert a t, Q b ≠ 0 := by
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hbt
      · intro hQa
        have := hfac_t b
        rw [hQa, mul_zero] at this
        exact hq₁_a_ne this
      · exact hQ_t_ne b hbt
    have hfac_all : ∀ z : ℂ, q z = (∏ b ∈ insert a t, (z - b) ^ m b) * Q z := by
      intro z
      rw [Finset.prod_insert ha]
      have hprod_t : (∏ b ∈ t, (z - b) ^ m b) = ∏ b ∈ t, (z - b) ^ m' b := by
        refine Finset.prod_congr rfl fun b hb => ?_
        have hba : b ≠ a := fun h => ha (h ▸ hb)
        simp [m, Function.update_of_ne hba]
      rw [hprod_t]
      simp only [m, Function.update_self]
      rw [hfac_a z, hfac_t z]
      ring
    exact ⟨m, Q, hm_pos, hQ_an, hQ_ne, hfac_all⟩

/-- **Finite Zero Factorization on Compact Subsets**:
If `q` is analytic on an open set `U ⊇ K` (`K` compact) and does not vanish identically near any
point of `K`, then `q` has finitely many zeros `Z ⊆ K` and factors as
`q z = (∏ a ∈ Z, (z - a) ^ m a) * Q z` on `U` with `Q` analytic on `U` and nonvanishing on `K`. -/
theorem analytic_zero_factorization {U K : Set ℂ} (hU : IsOpen U) (hK : IsCompact K)
    (hKU : K ⊆ U) {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q U)
    (hnotzero : ∀ x ∈ K, ¬ ∀ᶠ z in 𝓝 x, q z = 0) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (Q : ℂ → ℂ),
      (∀ a ∈ Z, a ∈ K ∧ 0 < m a) ∧
      AnalyticOnNhd ℂ Q U ∧
      (∀ z ∈ K, Q z ≠ 0) ∧
      (∀ z ∈ U, q z = (∏ a ∈ Z, (z - a) ^ m a) * Q z) := by
  let S : Set ℂ := { a ∈ K | q a = 0 }
  have hS_closed : IsClosed S := by
    rw [← closure_subset_iff_isClosed]
    intro x hx
    have hxK : x ∈ K := hK.isClosed.closure_subset (closure_mono (fun _ ha => ha.1) hx)
    have hq_cont : ContinuousAt q x := (hq x (hKU hxK)).continuousAt
    have hqx : q x = 0 := by
      have hmem : q x ∈ closure (q '' S) :=
        mem_closure_image hq_cont hx
      have hsub : q '' S ⊆ {0} := by
        rintro _ ⟨a, ha, rfl⟩
        exact ha.2
      exact (isClosed_singleton.closure_subset_iff.mpr hsub) hmem
    exact ⟨hxK, hqx⟩
  have hS_compact : IsCompact S := hK.of_isClosed_subset hS_closed (fun _ ha => ha.1)
  have h_isol : ∀ x ∈ S, ∃ r > 0, ∀ z ∈ Metric.ball x r, z ≠ x → q z ≠ 0 := by
    intro x hx
    have h_ev : ∀ᶠ z in 𝓝[≠] x, q z ≠ 0 :=
      (hq x (hKU hx.1)).eventually_eq_zero_or_eventually_ne_zero.resolve_left (hnotzero x hx.1)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at h_ev
    obtain ⟨r, hr, hball⟩ := h_ev
    exact ⟨r, hr, fun z hz hzx => hball (Metric.mem_ball.mp hz) hzx⟩
  choose r hr_pos hr_isol using h_isol
  let V : S → Set ℂ := fun x => Metric.ball x.1 (r x.1 x.2)
  have hV_open : ∀ x : S, IsOpen (V x) := fun _ => Metric.isOpen_ball
  have hV_cover : S ⊆ ⋃ x : S, V x := fun a ha =>
    Set.mem_iUnion.mpr ⟨⟨a, ha⟩, Metric.mem_ball_self (hr_pos a ha)⟩
  obtain ⟨t, ht_cover⟩ := hS_compact.elim_finite_subcover V hV_open hV_cover
  have hS_sub : S ⊆ (t.image Subtype.val : Set ℂ) := by
    intro a ha
    have hmem := ht_cover ha
    simp only [Set.mem_iUnion, exists_prop] at hmem
    obtain ⟨x, hxt, hax⟩ := hmem
    have ha_eq : a = x.1 := by
      by_contra hne
      exact hr_isol x.1 x.2 a hax hne ha.2
    rw [ha_eq]
    exact Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val hxt)
  have hS_fin : S.Finite := (t.image Subtype.val).finite_toSet.subset hS_sub
  let Z : Finset ℂ := hS_fin.toFinset
  have hZ_iff : ∀ a : ℂ, a ∈ Z ↔ a ∈ K ∧ q a = 0 := fun a => by
    simp [Z, S]
  obtain ⟨m, Q, hm_pos, hQ_an, hQ_Z_ne, hfac⟩ := analytic_factor_finset_zeros hU Z hq
    (fun a ha => hKU ((hZ_iff a).mp ha).1)
    (fun a ha => ((hZ_iff a).mp ha).2)
    (fun a ha => hnotzero a ((hZ_iff a).mp ha).1)
  refine ⟨Z, m, Q, fun a ha => ⟨((hZ_iff a).mp ha).1, hm_pos a ha⟩, hQ_an, ?_, fun z _ => hfac z⟩
  intro z hzK
  by_cases hzZ : z ∈ Z
  · exact hQ_Z_ne z hzZ
  · have hqz : q z ≠ 0 := fun h0 => hzZ ((hZ_iff z).mpr ⟨hzK, h0⟩)
    intro hQz
    have := hfac z
    rw [hQz, mul_zero] at this
    exact hqz this

/-- Connected-domain corollary of `analytic_zero_factorization`. -/
theorem analytic_zero_factorization_of_isPreconnected {U K : Set ℂ} (hU : IsOpen U)
    (hU_conn : IsPreconnected U) (hK : IsCompact K) (hKU : K ⊆ U)
    {q : ℂ → ℂ} (hq : AnalyticOnNhd ℂ q U) (hnontriv : ∃ z₀ ∈ U, q z₀ ≠ 0) :
    ∃ (Z : Finset ℂ) (m : ℂ → ℕ) (Q : ℂ → ℂ),
      (∀ a ∈ Z, a ∈ K ∧ 0 < m a) ∧
      AnalyticOnNhd ℂ Q U ∧
      (∀ z ∈ K, Q z ≠ 0) ∧
      (∀ z ∈ U, q z = (∏ a ∈ Z, (z - a) ^ m a) * Q z) := by
  refine analytic_zero_factorization hU hK hKU hq fun x hxK hzero => ?_
  obtain ⟨z₀, hz₀U, hqz₀⟩ := hnontriv
  have h_eq := hq.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn (hKU hxK) hzero
  exact hqz₀ (h_eq hz₀U)

/-!
### Domain Geometry Helpers for `DiskFamily`
-/

/-- From any point `z` with `∀ j ∈ A, D.radius j ≤ dist z (D.center j)`, there is a unit vector `u`
pointing immediately into the open exterior domain `(D.unionSet A)ᶜ`. -/
lemma outward_ray_mem_compl_unionSet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {z : ℂ}
    (hz : ∀ j ∈ A, D.radius j ≤ dist z (D.center j)) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ ∃ ε : ℝ, 0 < ε ∧
      ∀ s : ℝ, 0 < s → s < ε → z + (s : ℂ) * u ∈ (D.unionSet A)ᶜ := by
  by_cases hstrict : ∀ j ∈ A, D.radius j < dist z (D.center j)
  · have hz_mem : z ∈ (D.unionSet A)ᶜ := by
      intro hmem
      simp only [DiskFamily.unionSet, DiskFamily.disk, Set.mem_iUnion, Metric.mem_closedBall,
        exists_prop] at hmem
      obtain ⟨j, hj, hle⟩ := hmem
      linarith [hstrict j hj]
    have hopen : IsOpen (D.unionSet A)ᶜ := (D.isCompact_unionSet A).isClosed.isOpen_compl
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen z hz_mem
    refine ⟨1, norm_one, ε, hε, fun s hs_pos hs_lt => hball ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le]
    exact hs_lt
  · push Not at hstrict
    obtain ⟨j₀, hj₀, hle₀⟩ := hstrict
    have heq₀ : dist z (D.center j₀) = D.radius j₀ := le_antisymm hle₀ (hz j₀ hj₀)
    have hr₀ : 0 < D.radius j₀ := D.radius_pos j₀
    let u : ℂ := (z - D.center j₀) / (D.radius j₀ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hr₀.le, ← dist_eq_norm, heq₀]
      exact div_self hr₀.ne'
    have hother_pos : ∀ i ∈ A.erase j₀, 0 < dist z (D.center i) - D.radius i := by
      intro i hi
      have hiA : i ∈ A := Finset.mem_of_mem_erase hi
      have hne : i ≠ j₀ := Finset.ne_of_mem_erase hi
      have hsep := D.disjoint i j₀ hne
      have htri : dist (D.center i) (D.center j₀) ≤
          dist (D.center i) z + dist z (D.center j₀) := dist_triangle _ _ _
      rw [dist_comm (D.center i) z, heq₀] at htri
      linarith
    have hε_exists : ∃ ε : ℝ, 0 < ε ∧ ∀ i ∈ A.erase j₀, ε ≤ dist z (D.center i) - D.radius i := by
      by_cases hne : (A.erase j₀).Nonempty
      · refine ⟨(A.erase j₀).inf' hne (fun i => dist z (D.center i) - D.radius i), ?_, ?_⟩
        · rw [Finset.lt_inf'_iff]; exact hother_pos
        · intro i hi; exact Finset.inf'_le _ hi
      · exact ⟨1, zero_lt_one, fun i hi => absurd ⟨i, hi⟩ hne⟩
    obtain ⟨ε, hε, hε_le⟩ := hε_exists
    refine ⟨u, hu_norm, ε, hε, fun s hs_pos hs_lt => ?_⟩
    intro hmem
    simp only [DiskFamily.unionSet, DiskFamily.disk, Set.mem_iUnion, Metric.mem_closedBall,
      exists_prop] at hmem
    obtain ⟨i, hiA, hdist_le⟩ := hmem
    by_cases hij : i = j₀
    · subst hij
      have hsub : z + (s : ℂ) * u - D.center i =
          ((1 + s / D.radius i : ℝ) : ℂ) * (z - D.center i) := by
        simp only [u]
        push_cast
        have hrne : (D.radius i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₀.ne'
        field_simp [hrne]; ring
      have hdist_eq : dist (z + (s : ℂ) * u) (D.center i) = D.radius i + s := by
        rw [dist_eq_norm, hsub, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity), ← dist_eq_norm, heq₀]
        have hrne : D.radius i ≠ 0 := hr₀.ne'
        field_simp [hrne]
      linarith
    · have hi_erase : i ∈ A.erase j₀ := Finset.mem_erase.mpr ⟨hij, hiA⟩
      have htri : dist z (D.center i) ≤
          dist z (z + (s : ℂ) * u) + dist (z + (s : ℂ) * u) (D.center i) := dist_triangle _ _ _
      have hstep : dist z (z + (s : ℂ) * u) = s := by
        rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs_pos.le, hu_norm, mul_one]
      have := hε_le i hi_erase
      linarith

/-- Exact characterization of `closure (D.unionSet A)ᶜ`. -/
lemma closure_compl_unionSet_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    closure (D.unionSet A)ᶜ = ⋂ j ∈ A, { z : ℂ | D.radius j ≤ dist z (D.center j) } := by
  apply Set.Subset.antisymm
  · have hclosed : IsClosed (⋂ j ∈ A, { z : ℂ | D.radius j ≤ dist z (D.center j) }) :=
      isClosed_biInter fun j _ => isClosed_le continuous_const (continuous_id.dist continuous_const)
    refine hclosed.closure_subset_iff.mpr fun z hz => ?_
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    intro j hj
    by_contra hlt
    push Not at hlt
    exact hz (Set.mem_biUnion hj (Metric.mem_closedBall.mpr hlt.le))
  · intro z hz
    simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hz
    obtain ⟨u, hu_norm, ε, hε, hray⟩ := outward_ray_mem_compl_unionSet D A hz
    rw [Metric.mem_closure_iff]
    intro δ hδ
    set s := min (ε / 2) (δ / 2)
    have hs_pos : 0 < s := lt_min (by linarith) (by linarith)
    refine ⟨z + (s : ℂ) * u, hray s hs_pos (lt_of_le_of_lt (min_le_left _ _) (by linarith)), ?_⟩
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le, hu_norm, mul_one]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)

lemma closure_compl_unionSet_subset_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 1 < lam) :
    closure (D.unionSet A)ᶜ ⊆ scaledDomain D A lam := by
  rw [closure_compl_unionSet_eq]
  intro z hz
  simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hz
  simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq]
  intro j hj
  exact lt_of_lt_of_le (div_lt_self (D.radius_pos j) hlam) (hz j hj)

lemma sphere_subset_closure_compl_unionSet {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)}
    {j : Fin n} (hj : j ∈ A) :
    Metric.sphere (D.center j) (D.radius j) ⊆ closure (D.unionSet A)ᶜ := by
  rw [closure_compl_unionSet_eq]
  intro z hz
  rw [Metric.mem_sphere] at hz
  simp only [Set.mem_iInter, Set.mem_ofPred_eq]
  intro i hi
  by_cases hij : i = j
  · subst hij; exact hz.ge
  · have hsep := D.disjoint i j hij
    have htri : dist (D.center i) (D.center j) ≤ dist (D.center i) z + dist z (D.center j) :=
      dist_triangle _ _ _
    rw [dist_comm (D.center i) z, hz] at htri
    linarith

private lemma exists_shrunk_scaling_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 1 < lam) {Q : ℂ → ℂ}
    (hQ_an : AnalyticOnNhd ℂ Q (scaledDomain D A lam))
    (hQ_ne : ∀ z ∈ closure (D.unionSet A)ᶜ, Q z ≠ 0) :
    ∃ lam' : ℝ, 1 < lam' ∧ lam' ≤ lam ∧ ∀ z ∈ scaledDomain D A lam', Q z ≠ 0 := by
  by_cases hA : A.Nonempty
  · let W : Set ℂ := { z ∈ scaledDomain D A lam | Q z ≠ 0 }
    have hW_open : IsOpen W := by
      refine isOpen_iff_mem_nhds.mpr fun z hz => ?_
      have h1 : scaledDomain D A lam ∈ 𝓝 z := (isOpen_scaledDomain D A lam).mem_nhds hz.1
      have h2 : { w | Q w ≠ 0 } ∈ 𝓝 z := (hQ_an z hz.1).continuousAt.eventually_ne hz.2
      exact Filter.inter_mem h1 h2
    have hδ_exists : ∀ j ∈ A, ∃ δ > 0,
        Metric.thickening δ (Metric.sphere (D.center j) (D.radius j)) ⊆ W := by
      intro j hj
      have hsub : Metric.sphere (D.center j) (D.radius j) ⊆ W := fun z hz =>
        have hcl := sphere_subset_closure_compl_unionSet D hj hz
        ⟨closure_compl_unionSet_subset_scaledDomain D A hlam hcl, hQ_ne z hcl⟩
      exact (isCompact_sphere (D.center j) (D.radius j)).exists_thickening_subset_open hW_open hsub
    choose δ hδ_pos hδ_sub using hδ_exists
    let δ' : ∀ j ∈ A, ℝ := fun j hj => min (δ j hj) (D.radius j / 2)
    have hδ'_pos : ∀ j (hj : j ∈ A), 0 < δ' j hj := fun j hj =>
      lt_min (hδ_pos j hj) (half_pos (D.radius_pos j))
    have hδ'_lt : ∀ j (hj : j ∈ A), δ' j hj < D.radius j := fun j hj =>
      lt_of_le_of_lt (min_le_right _ _) (half_lt_self (D.radius_pos j))
    let ratio : Fin n → ℝ := fun j =>
      if hj : j ∈ A then D.radius j / (D.radius j - δ' j hj) else 2
    have hratio_gt : ∀ j ∈ A, 1 < ratio j := by
      intro j hj
      simp only [ratio, hj, ↓reduceDIte]
      have hpos : 0 < D.radius j - δ' j hj := sub_pos.mpr (hδ'_lt j hj)
      exact (one_lt_div hpos).mpr (by linarith [hδ'_pos j hj])
    set m : ℝ := A.inf' hA ratio
    have hm_gt : 1 < m := (Finset.lt_inf'_iff hA).mpr hratio_gt
    set lam' : ℝ := min lam ((1 + m) / 2)
    have hlam'_gt : 1 < lam' := lt_min hlam (by linarith)
    have hlam'_le : lam' ≤ lam := min_le_left _ _
    refine ⟨lam', hlam'_gt, hlam'_le, fun z hz => ?_⟩
    by_cases hzcl : z ∈ closure (D.unionSet A)ᶜ
    · exact hQ_ne z hzcl
    · rw [closure_compl_unionSet_eq] at hzcl
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_le] at hzcl
      obtain ⟨j, hj, hdist_lt⟩ := hzcl
      simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
      have hdist_gt : D.radius j / lam' < dist z (D.center j) := hz j hj
      have hlam'_lt_ratio : lam' < D.radius j / (D.radius j - δ' j hj) := by
        have hle_m : m ≤ ratio j := Finset.inf'_le ratio hj
        simp only [ratio, hj, ↓reduceDIte] at hle_m
        have hlt_m : lam' < m := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        exact lt_of_lt_of_le hlt_m hle_m
      have hsub_pos : 0 < D.radius j - δ' j hj := sub_pos.mpr (hδ'_lt j hj)
      have hlam'_pos : 0 < lam' := by linarith
      have hrad_sub_lt : D.radius j - δ' j hj < D.radius j / lam' := by
        rw [lt_div_iff₀ hlam'_pos]
        have := (lt_div_iff₀ hsub_pos).mp hlam'_lt_ratio
        linarith
      have hdist_pos : 0 < dist z (D.center j) := by linarith
      let ζ : ℂ := D.center j + ((D.radius j / dist z (D.center j) : ℝ) : ℂ) * (z - D.center j)
      have hζ_mem : ζ ∈ Metric.sphere (D.center j) (D.radius j) := by
        rw [Metric.mem_sphere, dist_eq_norm]
        simp only [ζ, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_pos (D.radius_pos j) hdist_pos).le, ← dist_eq_norm]
        exact div_mul_cancel₀ _ hdist_pos.ne'
      have hdist_zζ : dist z ζ < δ j hj := by
        have hdiff : z - ζ =
            ((1 - D.radius j / dist z (D.center j) : ℝ) : ℂ) * (z - D.center j) := by
          simp only [ζ]; push_cast; ring
        rw [dist_eq_norm, hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs, ← dist_eq_norm]
        have hneg : 1 - D.radius j / dist z (D.center j) ≤ 0 := by
          have : 1 ≤ D.radius j / dist z (D.center j) := (one_le_div hdist_pos).mpr hdist_lt.le
          linarith
        rw [abs_of_nonpos hneg]
        have hval : -(1 - D.radius j / dist z (D.center j)) * dist z (D.center j) =
            D.radius j - dist z (D.center j) := by
          field_simp [hdist_pos.ne']; ring
        rw [hval]
        have : δ' j hj ≤ δ j hj := min_le_left _ _
        linarith
      have hz_thick : z ∈ Metric.thickening (δ j hj) (Metric.sphere (D.center j) (D.radius j)) :=
        Metric.mem_thickening_iff.mpr ⟨ζ, hζ_mem, hdist_zζ⟩
      exact (hδ_sub j hj hz_thick).2
  · rw [Finset.not_nonempty_iff_eq_empty] at hA
    subst hA
    refine ⟨lam, hlam, le_refl lam, fun z _ => hQ_ne z ?_⟩
    simp [DiskFamily.unionSet_empty]

private lemma tendsto_mul_deriv_zero_of_tendsto_const {g : ℂ → ℂ} {L : ℂ} {R₀ : ℝ}
    (hg_diff : DifferentiableOn ℂ g { z : ℂ | R₀ < ‖z‖ })
    (hg_tend : Tendsto g (cocompact ℂ) (𝓝 L)) :
    Tendsto (fun z : ℂ => z * deriv g z) (cocompact ℂ) (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have h1 : ∀ᶠ w : ℂ in cocompact ℂ, ‖g w - L‖ < ε / 4 := by
    have hlt := Metric.tendsto_nhds.mp hg_tend (ε / 4) (by positivity)
    filter_upwards [hlt] with w hw
    simpa [dist_eq_norm] using hw
  obtain ⟨B₁, hB₁⟩ := exists_norm_ge_of_eventually_cocompact h1
  set B : ℝ := max (max B₁ (R₀ + 1)) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [eventually_norm_ge_cocompact (2 * B)] with z hz
  have hz_pos : 0 < ‖z‖ := by linarith
  set R : ℝ := ‖z‖ / 2
  have hR_pos : 0 < R := half_pos hz_pos
  have hball_norm : ∀ w ∈ Metric.closedBall z R, B ≤ ‖w‖ := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have htri : ‖z‖ - ‖w‖ ≤ ‖w - z‖ := by
      have := norm_sub_norm_le z w
      rwa [norm_sub_rev] at this
    have hwR : ‖w - z‖ ≤ ‖z‖ / 2 := hw
    linarith
  have hdiff_cl : DiffContOnCl ℂ (fun w => g w - L) (Metric.ball z R) := by
    have hopen : IsOpen { w : ℂ | R₀ < ‖w‖ } := isOpen_lt continuous_const continuous_norm
    have hsub : Metric.closedBall z R ⊆ { w : ℂ | R₀ < ‖w‖ } := by
      intro w hw
      have h1 := hball_norm w hw
      have h2 : R₀ + 1 ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
      change R₀ < ‖w‖
      linarith
    exact ((hg_diff.sub (differentiableOn_const L)).mono
      (Metric.closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  have hsphere_bd : ∀ w ∈ Metric.sphere z R, ‖g w - L‖ ≤ ε / 4 := by
    intro w hw
    have h1 := hball_norm w (Metric.sphere_subset_closedBall hw)
    have h2 : B₁ ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
    exact (hB₁ w (le_trans h2 h1)).le
  have hderiv_le : ‖deriv (fun w => g w - L) z‖ ≤ (ε / 4) / R :=
    Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR_pos hdiff_cl hsphere_bd
  have hderiv_eq : deriv (fun w => g w - L) z = deriv g z := deriv_sub_const L
  rw [hderiv_eq] at hderiv_le
  rw [dist_zero_right, norm_mul]
  calc
    ‖z‖ * ‖deriv g z‖ ≤ ‖z‖ * ((ε / 4) / (‖z‖ / 2)) :=
      mul_le_mul_of_nonneg_left hderiv_le hz_pos.le
    _ = ε / 2 := by field_simp [hz_pos.ne']; ring
    _ < ε := half_lt_self hε

private lemma tendsto_mul_logDeriv_of_tendsto_pow_mul {Q : ℂ → ℂ} {R₀ : ℝ} (N : ℕ)
    (hQ_diff : DifferentiableOn ℂ Q { z : ℂ | R₀ < ‖z‖ })
    (hQ_tend : Tendsto (fun z : ℂ => z ^ N * Q z) (cocompact ℂ) (𝓝 1)) :
    Tendsto (fun z : ℂ => z * (deriv Q z / Q z)) (cocompact ℂ) (𝓝 (-(N : ℂ))) := by
  let g : ℂ → ℂ := fun z => z ^ N * Q z
  have hg_diff : DifferentiableOn ℂ g { z : ℂ | R₀ < ‖z‖ } :=
    (differentiableOn_id.fun_pow N).mul hQ_diff
  have hzdg : Tendsto (fun z : ℂ => z * deriv g z) (cocompact ℂ) (𝓝 0) :=
    tendsto_mul_deriv_zero_of_tendsto_const hg_diff hQ_tend
  have hquot : Tendsto (fun z : ℂ => z * deriv g z / g z - (N : ℂ))
      (cocompact ℂ) (𝓝 (0 / 1 - (N : ℂ))) :=
    (hzdg.div hQ_tend one_ne_zero).sub tendsto_const_nhds
  simp only [zero_div, zero_sub] at hquot
  refine hquot.congr' ?_
  have hg_ne : ∀ᶠ z : ℂ in cocompact ℂ, g z ≠ 0 :=
    hQ_tend.eventually_ne one_ne_zero
  have hopen : IsOpen { z : ℂ | R₀ < ‖z‖ } := isOpen_lt continuous_const continuous_norm
  filter_upwards [hg_ne, eventually_norm_ge_cocompact (max R₀ 0 + 1)] with z hgz hzn
  have hz_mem : z ∈ { w : ℂ | R₀ < ‖w‖ } := by
    change R₀ < ‖z‖; linarith [le_max_left R₀ 0]
  have hz_ne : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hzn; linarith [le_max_right R₀ 0]
  have hQz_ne : Q z ≠ 0 := right_ne_zero_of_mul hgz
  have hQd : DifferentiableAt ℂ Q z := hQ_diff.differentiableAt (hopen.mem_nhds hz_mem)
  have hgd : HasDerivAt g (((N : ℂ) * z ^ (N - 1)) * Q z + z ^ N * deriv Q z) z := by
    simpa using (hasDerivAt_pow N z).fun_mul hQd.hasDerivAt
  have hzpow : z * ((N : ℂ) * z ^ (N - 1)) = (N : ℂ) * z ^ N := by
    cases N with
    | zero => simp
    | succ k => simp [pow_succ]; ring
  have hzg : z * deriv g z = (N : ℂ) * g z + g z * (z * (deriv Q z / Q z)) := by
    rw [hgd.deriv]
    simp only [g]
    have h1 : z * ((N : ℂ) * z ^ (N - 1) * Q z + z ^ N * deriv Q z) =
        z * ((N : ℂ) * z ^ (N - 1)) * Q z + z ^ N * (z * deriv Q z) := by ring
    rw [h1, hzpow]
    field_simp [hQz_ne]
  rw [hzg]
  field_simp [hgz]
  ring

/-- **Multi-Hole Cauchy Log-Derivative Sum**:
If `Q` is analytic on `scaledDomain D A lam` (`lam > 1`), nonvanishing on `closure (D.unionSet A)ᶜ`,
and satisfies `z ^ N * Q z → 1` at `∞`, then the sum of winding numbers of `Q` over all boundary
circles `C(D.center j, D.radius j)` (`j ∈ A`) equals `-N`. -/
theorem multiHole_circleWinding_sum {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 1 < lam) (N : ℕ) {Q : ℂ → ℂ}
    (hQ_an : AnalyticOnNhd ℂ Q (scaledDomain D A lam))
    (hQ_ne : ∀ z ∈ closure (D.unionSet A)ᶜ, Q z ≠ 0)
    (hQ_tend : Tendsto (fun z : ℂ => z ^ N * Q z) (cocompact ℂ) (𝓝 1)) :
    ∑ j ∈ A, circleWinding Q (D.center j) (D.radius j) = -(N : ℂ) := by
  obtain ⟨lam', hlam'_gt, hlam'_le, hQ_ne'⟩ := exists_shrunk_scaling_ne_zero D A hlam hQ_an hQ_ne
  have hsub_dom : scaledDomain D A lam' ⊆ scaledDomain D A lam := by
    intro z hz
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz ⊢
    intro j hj
    have hle : D.radius j / lam ≤ D.radius j / lam' :=
      div_le_div_of_nonneg_left (D.radius_pos j).le (by linarith) hlam'_le
    linarith [hz j hj]
  have hQ_an' : AnalyticOnNhd ℂ Q (scaledDomain D A lam') := hQ_an.mono hsub_dom
  have hlog_diff : DifferentiableOn ℂ (fun z => deriv Q z / Q z) (scaledDomain D A lam') := by
    intro z hz
    have hQa := hQ_an' z hz
    exact (hQa.deriv.differentiableAt.div hQa.differentiableAt (hQ_ne' z hz)).differentiableWithinAt
  -- Find `R₀` so that `{z | R₀ < ‖z‖} ⊆ scaledDomain D A lam'`.
  obtain ⟨R₀, hR₀⟩ := (D.isBounded_unionSet A).subset_closedBall (0 : ℂ)
  have hout_sub : { z : ℂ | R₀ < ‖z‖ } ⊆ scaledDomain D A lam' := by
    intro z hz
    have hnot : z ∉ D.unionSet A := fun hmem => by
      have hle : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hmem
      exact not_lt.mpr hle hz
    exact compl_unionSet_subset_scaledDomain D A hlam'_gt hnot
  have htend : Tendsto (fun z : ℂ => z * (deriv Q z / Q z)) (cocompact ℂ) (𝓝 (-(N : ℂ))) :=
    tendsto_mul_logDeriv_of_tendsto_pow_mul N
      (((analyticOnNhd_iff_differentiableOn (isOpen_scaledDomain D A lam')).mp hQ_an').mono hout_sub)
      hQ_tend
  -- Apply `multiHole_cauchy_tendsto_infty`.
  let K : Set ℂ := (scaledDomain D A lam')ᶜ
  have hK_sub : K ⊆ ⋃ j ∈ A, Metric.closedBall (D.center j) (D.radius j / lam') := by
    intro z hz
    simp only [K, Set.mem_compl_iff, scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq,
      not_forall, not_lt] at hz
    obtain ⟨j, hj, hle⟩ := hz
    exact Set.mem_biUnion hj (Metric.mem_closedBall.mpr hle)
  have hK_compl : Kᶜ = scaledDomain D A lam' := compl_compl _
  have hmc := multiHole_cauchy_tendsto_infty A D.center (fun j => D.radius j / lam') D.radius
    (fun j _ => div_nonneg (D.radius_pos j).le (by linarith))
    (fun j _ => div_lt_self (D.radius_pos j) hlam'_gt)
    (fun i _ j _ hij => D.disjoint i j hij)
    hK_sub
    (by rwa [hK_compl])
    htend
  rw [hmc]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [circleWinding, smul_eq_mul]


/-- Removing a closed disk `closedBall c r` (`r ≥ 0`) whose slightly enlarged closed disk
`closedBall c (r + δ)` (`δ > 0`) lies inside a preconnected set `Ω ⊆ ℂ` preserves preconnectedness. -/
theorem isPreconnected_sdiff_closedBall {Ω : Set ℂ} (hΩ : IsPreconnected Ω)
    {c : ℂ} {r δ : ℝ} (hr : 0 ≤ r) (hδ : 0 < δ)
    (hsub : Metric.closedBall c (r + δ) ⊆ Ω) :
    IsPreconnected (Ω \ Metric.closedBall c r) := by
  let Ann : Set ℂ := Metric.closedBall c (r + δ) \ Metric.closedBall c r
  have hAnn_sub : Ann ⊆ Ω \ Metric.closedBall c r := fun z hz => ⟨hsub hz.1, hz.2⟩
  have hAnn_eq : Ann = (fun p : ℝ × ℝ => circleMap c p.1 p.2) '' (Ioc r (r + δ) ×ˢ (univ : Set ℝ)) := by
    ext z
    constructor
    · intro ⟨h1, h2⟩
      rw [Metric.mem_closedBall] at h1 h2
      push Not at h2
      refine ⟨(dist z c, Complex.arg (z - c)), ⟨⟨h2, h1⟩, trivial⟩, ?_⟩
      simp only [circleMap]
      have harg : (dist z c : ℂ) * Complex.exp ((Complex.arg (z - c) : ℂ) * I) = z - c := by
        rw [dist_eq_norm]
        exact Complex.norm_mul_exp_arg_mul_I (z - c)
      rw [harg, add_sub_cancel]
    · rintro ⟨⟨ρ, θ⟩, ⟨⟨hρ1, hρ2⟩, _⟩, rfl⟩
      have hρ_nonneg : 0 ≤ ρ := le_trans hr hρ1.le
      have hdist : dist (circleMap c ρ θ) c = ρ :=
        Metric.mem_sphere.mp (circleMap_mem_sphere c hρ_nonneg θ)
      refine ⟨?_, ?_⟩
      · change dist (circleMap c ρ θ) c ≤ r + δ
        rw [hdist]; exact hρ2
      · change ¬ dist (circleMap c ρ θ) c ≤ r
        rw [hdist]; exact not_le.mpr hρ1
  have hAnn_conn : IsPreconnected Ann := by
    rw [hAnn_eq]
    have hcont : Continuous (fun p : ℝ × ℝ => circleMap c p.1 p.2) := by
      unfold circleMap
      fun_prop
    exact ((convex_Ioc r (r + δ)).isPreconnected.prod isPreconnected_univ).image _ hcont.continuousOn
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hcov hdisj
  have hAnn_cov : Ann ⊆ U ∪ V := hAnn_sub.trans hcov
  have hAnn_disj : Ann ∩ (U ∩ V) = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro hzA hzU hzV
    have : z ∈ (Ω \ Metric.closedBall c r) ∩ (U ∩ V) := ⟨hAnn_sub hzA, hzU, hzV⟩
    rwa [hdisj] at this
  have h_helper : ∀ (A B : Set ℂ), IsOpen A → IsOpen B →
      Ω \ Metric.closedBall c r ⊆ A ∪ B →
      (Ω \ Metric.closedBall c r) ∩ (A ∩ B) = ∅ →
      Ann ⊆ A → Ω \ Metric.closedBall c r ⊆ A := by
    intro A B hA hB hAB hAB_disj hAnnA
    let A' : Set ℂ := A ∪ Metric.ball c (r + δ)
    let B' : Set ℂ := B \ Metric.closedBall c (r + δ)
    have hA'_open : IsOpen A' := hA.union Metric.isOpen_ball
    have hB'_open : IsOpen B' := hB.sdiff Metric.isClosed_closedBall
    have hΩ_cov : Ω ⊆ A' ∪ B' := by
      intro z hz
      by_cases hlt : dist z c < r + δ
      · exact Or.inl (Or.inr (Metric.mem_ball.mpr hlt))
      · by_cases heq : dist z c = r + δ
        · have hzAnn : z ∈ Ann := by
            refine ⟨Metric.mem_closedBall.mpr heq.le, ?_⟩
            rw [Metric.mem_closedBall, heq]
            linarith
          exact Or.inl (Or.inl (hAnnA hzAnn))
        · have hgt : r + δ < dist z c := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm heq)
          have hnot_cb : z ∉ Metric.closedBall c (r + δ) := by
            rw [Metric.mem_closedBall]; exact not_le.mpr hgt
          have hnot_r : z ∉ Metric.closedBall c r := by
            rw [Metric.mem_closedBall]; linarith
          rcases hAB ⟨hz, hnot_r⟩ with hzA | hzB
          · exact Or.inl (Or.inl hzA)
          · exact Or.inr ⟨hzB, hnot_cb⟩
    have hΩ_disj : Ω ∩ (A' ∩ B') = ∅ := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
      intro hzΩ hzA' ⟨hzB, hz_not_cb⟩
      have hz_not_ball : z ∉ Metric.ball c (r + δ) := fun hb =>
        hz_not_cb (Metric.ball_subset_closedBall hb)
      have hzA : z ∈ A := hzA'.resolve_right hz_not_ball
      have hz_not_r : z ∉ Metric.closedBall c r := fun hr_mem =>
        hz_not_cb (Metric.closedBall_subset_closedBall (by linarith) hr_mem)
      have : z ∈ (Ω \ Metric.closedBall c r) ∩ (A ∩ B) := ⟨⟨hzΩ, hz_not_r⟩, hzA, hzB⟩
      rwa [hAB_disj] at this
    have hΩ_sub := (isPreconnected_iff_subset_of_disjoint.mp hΩ) A' B' hA'_open hB'_open hΩ_cov hΩ_disj
    have hΩA' : Ω ⊆ A' := by
      refine hΩ_sub.resolve_right fun hΩB' => ?_
      have hcΩ : c ∈ Ω := hsub (Metric.mem_closedBall_self (by linarith))
      exact (hΩB' hcΩ).2 (Metric.mem_closedBall_self (by linarith))
    intro z ⟨hzΩ, hz_not_r⟩
    by_cases hcb : z ∈ Metric.closedBall c (r + δ)
    · exact hAnnA ⟨hcb, hz_not_r⟩
    · have hnot_ball : z ∉ Metric.ball c (r + δ) := fun hb =>
        hcb (Metric.ball_subset_closedBall hb)
      exact (hΩA' hzΩ).resolve_right hnot_ball
  rcases (isPreconnected_iff_subset_of_disjoint.mp hAnn_conn) U V hU hV hAnn_cov hAnn_disj with
    hAnnU | hAnnV
  · exact Or.inl (h_helper U V hU hV hcov hdisj hAnnU)
  · exact Or.inr (h_helper V U hV hU (by rwa [Set.union_comm]) (by rwa [Set.inter_comm V U]) hAnnV)

/-- The complement of a finite pairwise strictly disjoint family of closed disks in `ℂ` is
connected. -/
theorem isConnected_compl_disjoint_closedBalls {n : ℕ} (A : Finset (Fin n))
    (c : Fin n → ℂ) (r : Fin n → ℝ)
    (hr : ∀ j ∈ A, 0 ≤ r j)
    (hdisj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → r i + r j < dist (c i) (c j)) :
    IsConnected (⋃ j ∈ A, Metric.closedBall (c j) (r j))ᶜ := by
  have hpre : IsPreconnected (⋃ j ∈ A, Metric.closedBall (c j) (r j))ᶜ := by
    induction A using Finset.induction_on with
    | empty =>
      simpa using isPreconnected_univ
    | @insert a t ha ih =>
      have hpre_t : IsPreconnected (⋃ j ∈ t, Metric.closedBall (c j) (r j))ᶜ :=
        ih (fun j hj => hr j (Finset.mem_insert_of_mem hj))
          (fun i hi j hj hij => hdisj i (Finset.mem_insert_of_mem hi) j
            (Finset.mem_insert_of_mem hj) hij)
      have hset_eq : (⋃ j ∈ insert a t, Metric.closedBall (c j) (r j))ᶜ =
          (⋃ j ∈ t, Metric.closedBall (c j) (r j))ᶜ \ Metric.closedBall (c a) (r a) := by
        ext z
        simp only [Set.mem_compl_iff, Set.mem_iUnion, Finset.mem_insert, exists_prop,
          Set.mem_sdiff, not_exists, not_and]
        constructor
        · intro h
          refine ⟨fun j hj => h j (Or.inr hj), h a (Or.inl rfl)⟩
        · rintro ⟨ht, ha'⟩ j (rfl | hj)
          · exact ha'
          · exact ht j hj
      rw [hset_eq]
      have hδ_exists : ∃ δ : ℝ, 0 < δ ∧
          Metric.closedBall (c a) (r a + δ) ⊆ (⋃ j ∈ t, Metric.closedBall (c j) (r j))ᶜ := by
        by_cases ht_ne : t.Nonempty
        · set m := t.inf' ht_ne (fun j => dist (c a) (c j) - (r a + r j))
          have hm_pos : 0 < m := by
            rw [Finset.lt_inf'_iff]
            intro j hj
            have haj : a ≠ j := fun h => ha (h ▸ hj)
            linarith [hdisj a (Finset.mem_insert_self a t) j (Finset.mem_insert_of_mem hj) haj]
          refine ⟨m / 2, half_pos hm_pos, fun z hz hmem => ?_⟩
          simp only [Set.mem_iUnion, exists_prop] at hmem
          obtain ⟨j, hj, hzj⟩ := hmem
          have hle_m : m ≤ dist (c a) (c j) - (r a + r j) := Finset.inf'_le _ hj
          have htri : dist (c a) (c j) ≤ dist (c a) z + dist z (c j) := dist_triangle _ _ _
          rw [Metric.mem_closedBall, dist_comm] at hz
          rw [Metric.mem_closedBall] at hzj
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at ht_ne
          subst ht_ne
          exact ⟨1, zero_lt_one, by simp⟩
      obtain ⟨δ, hδ, hsub⟩ := hδ_exists
      exact isPreconnected_sdiff_closedBall hpre_t (hr a (Finset.mem_insert_self a t)) hδ hsub
  refine ⟨?_, hpre⟩
  have hbdd : Bornology.IsBounded (⋃ j ∈ A, Metric.closedBall (c j) (r j)) :=
    (A.isCompact_biUnion fun j _ => isCompact_closedBall (c j) (r j)).isBounded
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℂ)
  refine ⟨((max R 0 + 1 : ℝ) : ℂ), fun hmem => ?_⟩
  have hle : ‖((max R 0 + 1 : ℝ) : ℂ)‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hmem
  rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [le_max_right R 0])] at hle
  linarith [le_max_left R 0]

/-- The exterior domain `(D.unionSet A)ᶜ` of a `DiskFamily` is connected. -/
theorem isConnected_compl_unionSet {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    IsConnected (D.unionSet A)ᶜ :=
  isConnected_compl_disjoint_closedBalls A D.center D.radius
    (fun j _ => (D.radius_pos j).le) (fun i _ j _ hij => D.disjoint i j hij)

/-- The enlarged open domain `scaledDomain D A lam` is connected for every `lam ≥ 1`. -/
theorem isConnected_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 1 ≤ lam) :
    IsConnected (scaledDomain D A lam) := by
  have heq : scaledDomain D A lam =
      (⋃ j ∈ A, Metric.closedBall (D.center j) (D.radius j / lam))ᶜ := by
    ext z
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion,
      Metric.mem_closedBall, exists_prop, not_exists, not_and, not_le]
  rw [heq]
  refine isConnected_compl_disjoint_closedBalls A D.center (fun j => D.radius j / lam)
    (fun j _ => div_nonneg (D.radius_pos j).le (by linarith)) ?_
  intro i _ j _ hij
  have hi : D.radius i / lam ≤ D.radius i := div_le_self (D.radius_pos i).le hlam
  have hj : D.radius j / lam ≤ D.radius j := div_le_self (D.radius_pos j).le hlam
  linarith [D.disjoint i j hij]

/-!
## Section 5: Boundary Zero Order Dominance
-/

/-- **Boundary Zero Order Dominance**:
If `H, q` are analytic on an open preconnected set `U ⊇ closure (D.unionSet A)ᶜ`, `q` is not
identically zero on `U`, and `‖H z‖ ≤ ‖q z‖` on `(D.unionSet A)ᶜ`, then there exist an open set
`V` with `closure (D.unionSet A)ᶜ ⊆ V ⊆ U` and `f : ℂ → ℂ` analytic on `V` such that
`H z = f z * q z` on `V` and `‖f z‖ ≤ 1` on `(D.unionSet A)ᶜ`. -/
theorem exists_analytic_quotient_of_norm_le {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {U : Set ℂ} (hU_open : IsOpen U) (hU_conn : IsPreconnected U)
    (hU_sub : closure (D.unionSet A)ᶜ ⊆ U)
    {H q : ℂ → ℂ} (hH_an : AnalyticOnNhd ℂ H U) (hq_an : AnalyticOnNhd ℂ q U)
    (hq_nontriv : ∃ z₀ ∈ U, q z₀ ≠ 0)
    (hnorm : ∀ z ∈ (D.unionSet A)ᶜ, ‖H z‖ ≤ ‖q z‖) :
    ∃ (f : ℂ → ℂ) (V : Set ℂ),
      IsOpen V ∧ closure (D.unionSet A)ᶜ ⊆ V ∧ V ⊆ U ∧
      AnalyticOnNhd ℂ f V ∧
      (∀ z ∈ V, H z = f z * q z) ∧
      (∀ z ∈ (D.unionSet A)ᶜ, ‖f z‖ ≤ 1) := by
  have hq_not_zero : ∀ ζ ∈ U, ¬ ∀ᶠ z in 𝓝 ζ, q z = 0 := by
    intro ζ hζU hzero
    obtain ⟨z₀, hz₀U, hqz₀⟩ := hq_nontriv
    exact hqz₀ (hq_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hζU hzero hz₀U)
  -- Local analytic quotient at every point of `closure (D.unionSet A)ᶜ`.
  have hlocal : ∀ ζ₀ ∈ closure (D.unionSet A)ᶜ,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g ζ₀ ∧ ∀ᶠ z in 𝓝 ζ₀, H z = g z * q z := by
    intro ζ₀ hζ₀
    have hζ₀U : ζ₀ ∈ U := hU_sub hζ₀
    obtain ⟨p, g_q, hgq_an, hgq_ne, hq_fac⟩ :=
      (hq_an ζ₀ hζ₀U).exists_eventuallyEq_pow_smul_nonzero_iff.mpr (hq_not_zero ζ₀ hζ₀U)
    by_cases hH0 : ∀ᶠ z in 𝓝 ζ₀, H z = 0
    · refine ⟨fun _ => 0, analyticAt_const, ?_⟩
      filter_upwards [hH0] with z hz
      simp [hz]
    · obtain ⟨m, g_H, hgH_an, hgH_ne, hH_fac⟩ :=
        (hH_an ζ₀ hζ₀U).exists_eventuallyEq_pow_smul_nonzero_iff.mpr hH0
      have hpm : p ≤ m := by
        by_contra hlt
        push Not at hlt
        have hζ₀_dist : ∀ j ∈ A, D.radius j ≤ dist ζ₀ (D.center j) := by
          rw [closure_compl_unionSet_eq] at hζ₀
          simpa only [Set.mem_iInter, Set.mem_ofPred_eq] using hζ₀
        obtain ⟨u, hu_norm, ε, hε, hray⟩ := outward_ray_mem_compl_unionSet D A hζ₀_dist
        let γ : ℝ → ℂ := fun s => ζ₀ + (s : ℂ) * u
        have hγ_cont : Continuous γ := by fun_prop
        have hγ0 : γ 0 = ζ₀ := by simp [γ]
        have hγ_tend : Tendsto γ (𝓝[>] (0 : ℝ)) (𝓝 ζ₀) := by
          rw [← hγ0]
          exact (hγ_cont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        have h_ev : ∀ᶠ s : ℝ in 𝓝[>] 0,
            ‖g_H (γ s)‖ ≤ s ^ (p - m) * ‖g_q (γ s)‖ := by
          filter_upwards [Ioo_mem_nhdsGT hε, hγ_tend.eventually hH_fac,
            hγ_tend.eventually hq_fac] with s hs hHs hqs
          have hmem : γ s ∈ (D.unionSet A)ᶜ := hray s hs.1 hs.2
          have hle := hnorm (γ s) hmem
          have hstep : γ s - ζ₀ = (s : ℂ) * u := by simp [γ]
          have hstep_norm : ‖(s : ℂ) * u‖ = s := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs.1.le, hu_norm, mul_one]
          rw [hHs, hqs, smul_eq_mul, smul_eq_mul, hstep, norm_mul, norm_mul, norm_pow, norm_pow,
            hstep_norm] at hle
          have hpow_split : s ^ p = s ^ m * s ^ (p - m) := by
            rw [← pow_add, Nat.add_sub_of_le hlt.le]
          rw [hpow_split, mul_assoc] at hle
          exact le_of_mul_le_mul_left hle (pow_pos hs.1 m)
        have htend_lhs : Tendsto (fun s : ℝ => ‖g_H (γ s)‖) (𝓝[>] 0) (𝓝 ‖g_H ζ₀‖) :=
          (hgH_an.continuousAt.tendsto.comp hγ_tend).norm
        have htend_rhs : Tendsto (fun s : ℝ => s ^ (p - m) * ‖g_q (γ s)‖) (𝓝[>] 0) (𝓝 0) := by
          have h1 : Tendsto (fun s : ℝ => s ^ (p - m)) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ (p - m))) :=
            (continuous_pow (p - m)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
          have h2 : Tendsto (fun s : ℝ => ‖g_q (γ s)‖) (𝓝[>] 0) (𝓝 ‖g_q ζ₀‖) :=
            (hgq_an.continuousAt.tendsto.comp hγ_tend).norm
          have hpm_ne : p - m ≠ 0 := by omega
          simpa [zero_pow hpm_ne] using h1.mul h2
        have hle0 : ‖g_H ζ₀‖ ≤ 0 := le_of_tendsto_of_tendsto htend_lhs htend_rhs h_ev
        exact absurd hle0 (not_le.mpr (norm_pos_iff.mpr hgH_ne))
      let g : ℂ → ℂ := fun z => (z - ζ₀) ^ (m - p) * (g_H z / g_q z)
      have hg_an : AnalyticAt ℂ g ζ₀ :=
        ((analyticAt_id.sub analyticAt_const).pow (m - p)).mul (hgH_an.div hgq_an hgq_ne)
      refine ⟨g, hg_an, ?_⟩
      filter_upwards [hH_fac, hq_fac, hgq_an.continuousAt.eventually_ne hgq_ne] with z hHz hqz hgq_z
      simp only [g, smul_eq_mul] at hHz hqz ⊢
      rw [hHz, hqz]
      have hpow : (z - ζ₀) ^ m = (z - ζ₀) ^ (m - p) * (z - ζ₀) ^ p := by
        rw [← pow_add, Nat.sub_add_cancel hpm]
      rw [hpow]
      field_simp [hgq_z]
  -- Define the global quotient `f` via punctured limit `limUnder (𝓝[≠] z) (H / q)`.
  let f : ℂ → ℂ := fun z => limUnder (𝓝[≠] z) (fun w => H w / q w)
  -- For each `ζ₀ ∈ closure (D.unionSet A)ᶜ`, find an open neighborhood `W ⊆ U` on which `f = g`.
  have hpatch : ∀ ζ₀ ∈ closure (D.unionSet A)ᶜ,
      ∃ (W : Set ℂ) (g : ℂ → ℂ),
        IsOpen W ∧ ζ₀ ∈ W ∧ W ⊆ U ∧ AnalyticOnNhd ℂ g W ∧
        (∀ z ∈ W, H z = g z * q z) ∧ (∀ z ∈ W, f z = g z) := by
    intro ζ₀ hζ₀
    obtain ⟨g, hg_an, hg_eq⟩ := hlocal ζ₀ hζ₀
    have hq_ne_punct : ∀ᶠ z in 𝓝[≠] ζ₀, q z ≠ 0 :=
      (hq_an ζ₀ (hU_sub hζ₀)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (hq_not_zero ζ₀ (hU_sub hζ₀))
    rw [eventually_nhdsWithin_iff] at hq_ne_punct
    have hcomb : ∀ᶠ z in 𝓝 ζ₀,
        z ∈ U ∧ AnalyticAt ℂ g z ∧ H z = g z * q z ∧ (z ≠ ζ₀ → q z ≠ 0) :=
      Filter.Eventually.and (hU_open.mem_nhds (hU_sub hζ₀))
        (hg_an.eventually_analyticAt.and (hg_eq.and hq_ne_punct))
    obtain ⟨W, hW_prop, hW_open, hζ₀W⟩ := _root_.eventually_nhds_iff.mp hcomb
    refine ⟨W, g, hW_open, hζ₀W, fun z hz => (hW_prop z hz).1,
      fun z hz => (hW_prop z hz).2.1, fun z hz => (hW_prop z hz).2.2.1, ?_⟩
    intro z hz
    have hq_ne_z : ∀ᶠ w in 𝓝[≠] z, q w ≠ 0 := by
      by_cases hzz₀ : z = ζ₀
      · subst hzz₀
        rw [eventually_nhdsWithin_iff]
        filter_upwards [hW_open.mem_nhds hz] with w hw hwne
        exact (hW_prop w hw).2.2.2 hwne
      · have hqz : q z ≠ 0 := (hW_prop z hz).2.2.2 hzz₀
        exact ((hq_an z (hW_prop z hz).1).continuousAt.eventually_ne hqz).filter_mono
          nhdsWithin_le_nhds
    have hquot_eq : (fun w => H w / q w) =ᶠ[𝓝[≠] z] g := by
      filter_upwards [nhdsWithin_le_nhds (hW_open.mem_nhds hz), hq_ne_z] with w hw hqw
      rw [(hW_prop w hw).2.2.1, mul_div_cancel_right₀ _ hqw]
    have hg_tend : Tendsto g (𝓝[≠] z) (𝓝 (g z)) :=
      (hW_prop z hz).2.1.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact (hg_tend.congr' hquot_eq.symm).limUnder_eq
  choose W g hW_open hW_mem hW_sub hg_an hg_eq hf_eq using hpatch
  let V : Set ℂ := ⋃ ζ₀ : closure (D.unionSet A)ᶜ, W ζ₀.1 ζ₀.2
  have hV_open : IsOpen V := isOpen_iUnion fun ζ₀ => hW_open ζ₀.1 ζ₀.2
  have hV_sup : closure (D.unionSet A)ᶜ ⊆ V := fun ζ₀ hζ₀ =>
    Set.mem_iUnion.mpr ⟨⟨ζ₀, hζ₀⟩, hW_mem ζ₀ hζ₀⟩
  have hV_sub : V ⊆ U := by
    rintro z hz
    obtain ⟨⟨ζ₀, hζ₀⟩, hzW⟩ := Set.mem_iUnion.mp hz
    exact hW_sub ζ₀ hζ₀ hzW
  have hf_an : AnalyticOnNhd ℂ f V := by
    intro z hz
    obtain ⟨⟨ζ₀, hζ₀⟩, hzW⟩ := Set.mem_iUnion.mp hz
    have heq : f =ᶠ[𝓝 z] g ζ₀ hζ₀ :=
      Filter.eventually_of_mem ((hW_open ζ₀ hζ₀).mem_nhds hzW) (hf_eq ζ₀ hζ₀)
    exact (hg_an ζ₀ hζ₀ z hzW).congr heq.symm
  have hH_eq : ∀ z ∈ V, H z = f z * q z := by
    intro z hz
    obtain ⟨⟨ζ₀, hζ₀⟩, hzW⟩ := Set.mem_iUnion.mp hz
    rw [hf_eq ζ₀ hζ₀ z hzW]
    exact hg_eq ζ₀ hζ₀ z hzW
  have hf_norm : ∀ z ∈ (D.unionSet A)ᶜ, ‖f z‖ ≤ 1 := by
    intro z hz
    have hzV : z ∈ V := hV_sup (subset_closure hz)
    have hq_ne_punct : ∀ᶠ w in 𝓝[≠] z, q w ≠ 0 :=
      (hq_an z (hV_sub hzV)).eventually_eq_zero_or_eventually_ne_zero.resolve_left
        (hq_not_zero z (hV_sub hzV))
    have hdom_open : IsOpen (D.unionSet A)ᶜ := (D.isCompact_unionSet A).isClosed.isOpen_compl
    have hle_ev : ∀ᶠ w in 𝓝[≠] z, ‖f w‖ ≤ 1 := by
      filter_upwards [nhdsWithin_le_nhds (hdom_open.mem_nhds hz),
        nhdsWithin_le_nhds (hV_open.mem_nhds hzV), hq_ne_punct] with w hw_dom hwV hqw
      have hmul : ‖f w‖ * ‖q w‖ ≤ 1 * ‖q w‖ := by
        rw [one_mul, ← norm_mul, ← hH_eq w hwV]
        exact hnorm w hw_dom
      exact le_of_mul_le_mul_right hmul (norm_pos_iff.mpr hqw)
    have htend : Tendsto (fun w => ‖f w‖) (𝓝[≠] z) (𝓝 ‖f z‖) :=
      (hf_an z hzV).continuousAt.norm.tendsto.mono_left nhdsWithin_le_nhds
    exact le_of_tendsto htend hle_ev
  exact ⟨f, V, hV_open, hV_sup, hV_sub, hf_an, hH_eq, hf_norm⟩

end
end AnalyticCapacitySubadditivity
