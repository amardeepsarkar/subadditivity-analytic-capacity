import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.LogDeriv

/-!
# Complex Infinite Products: Absolute Convergence, Holomorphicity, and Logarithmic Derivatives

This module provides a self-contained complex infinite-product (`∏'`) engine built purely on
Mathlib, tailored for the Schottky–Klein prime form `ω(z, w)` and its boundary / infinity limits.

## Main results

### Section 1: Absolute convergence, nonvanishing, and quantitative bounds
- `complex_one_add_ne_zero_of_norm_lt_one`: `‖z‖ < 1 → 1 + z ≠ 0`.
- `complex_exp_log_one_add`: `‖z‖ ≤ 1 / 2 → Complex.exp (Complex.log (1 + z)) = 1 + z`.
- `complex_log_one_add_bound`: `‖z‖ ≤ 1 / 2 → ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖`.
- `multipliable_of_summable_sub_one`: `Summable (fun i => ‖f i - 1‖) → Multipliable f`.
- `tprod_ne_zero_of_summable_sub_one`: absolute convergence + nonvanishing factors implies
  `∏' i, f i ≠ 0`.
- `summable_log_of_summable_sub_one`, `cexp_tsum_log_eq_tprod_of_summable_sub_one`:
  `Complex.exp (∑' i, Complex.log (f i)) = ∏' i, f i`.
- `norm_tprod_sub_one_le_exp`: `‖(∏' i, f i) - 1‖ ≤ Real.exp (∑' i, ‖f i - 1‖) - 1`.
- `norm_tprod_sub_one_le`: if `∑' i, ‖f i - 1‖ ≤ M ≤ 1 / 2`, then `‖(∏' i, f i) - 1‖ ≤ 4 * M`.
- `norm_tprod_le_exp`: `‖∏' i, f i‖ ≤ Real.exp (∑' i, ‖f i - 1‖)`.

### Section 2: Uniform convergence, holomorphicity, and logarithmic differentiation
- `norm_tprod_sub_finset_prod_le_of_tail`: uniform tail estimate for `∏' i, h i - ∏ i ∈ F, h i`.
- `tendstoUniformlyOn_finset_prod_tprod`: Weierstrass M-test for infinite products on any set `s`.
- `tendstoLocallyUniformlyOn_finset_prod_tprod`: locally uniform convergence under local majorants.
- `continuousOn_tprod`: continuity of locally uniformly convergent infinite products.
- `differentiableOn_tprod`: holomorphicity of locally uniformly convergent infinite products.
- `deriv_tprod_eq_tprod_mul_tsum_logDeriv`: exact termwise logarithmic differentiation on open sets
  without requiring any separate derivative majorant (Cauchy's estimate is automatic via Mathlib's
  `Complex.hasSum_deriv_of_summable_norm`).
- `hasDerivAt_tprod_logDeriv`, `logDeriv_tprod_eq_tsum`: direct corollaries for `HasDerivAt` and
  `deriv / value`.

### Section 3: Algebraic rules, dominated limits, and logarithmic-derivative rigidity
- `tprod_mul_distrib`, `tprod_inv`, `tprod_div_distrib`, `tprod_conj`, `tprod_reindex`,
  `tprod_split_finset`, `tprod_split_single`.
- `tendsto_tprod_of_dominated`: dominated convergence theorem for complex infinite products along
  an arbitrary filter `l`.
- `eq_const_mul_exp_of_logDeriv_eq`: two nonvanishing holomorphic functions on a connected open set
  with equal logarithmic derivatives differ by a nonzero constant multiple.
- `eq_const_mul_exp_mul_of_logDeriv_eq_add`: constant-shift variant `f' / f = g' / g + c`.
-/

open Complex Filter Topology Set Finset

namespace AnalyticCapacitySubadditivity

/-! ### Section 1: Absolute Convergence, Nonvanishing, and Quantitative Bounds -/

lemma complex_one_add_ne_zero_of_norm_lt_one {z : ℂ} (hz : ‖z‖ < 1) : (1 : ℂ) + z ≠ 0 :=
  Complex.slitPlane_ne_zero (Complex.mem_slitPlane_of_norm_lt_one hz)

lemma complex_exp_log_one_add {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    Complex.exp (Complex.log (1 + z)) = 1 + z :=
  Complex.exp_log (complex_one_add_ne_zero_of_norm_lt_one (by linarith))

lemma complex_log_one_add_bound {z : ℂ} (hz : ‖z‖ ≤ 1 / 2) :
    ‖Complex.log (1 + z)‖ ≤ 2 * ‖z‖ := by
  have h1 : ‖Complex.log (1 + z)‖ ≤ (3 / 2 : ℝ) * ‖z‖ :=
    Complex.norm_log_one_add_half_le_self hz
  have h2 : 0 ≤ ‖z‖ := norm_nonneg z
  linarith

theorem multipliable_of_summable_sub_one {ι : Type*} {f : ι → ℂ}
    (hsum : Summable (fun i => ‖f i - 1‖)) : Multipliable f := by
  have h : Multipliable (fun i => 1 + (f i - 1)) := multipliable_one_add_of_summable hsum
  simpa only [add_sub_cancel] using h

theorem tprod_ne_zero_of_summable_sub_one {ι : Type*} {f : ι → ℂ}
    (hsum : Summable (fun i => ‖f i - 1‖)) (hne : ∀ i, f i ≠ 0) :
    ∏' i, f i ≠ 0 := by
  have hne' : ∀ i, (1 : ℂ) + (f i - 1) ≠ 0 := fun i => by simpa only [add_sub_cancel] using hne i
  have h := tprod_one_add_ne_zero_of_summable hne' hsum
  simpa only [add_sub_cancel] using h

theorem summable_log_of_summable_sub_one {ι : Type*} {f : ι → ℂ}
    (hsum : Summable (fun i => ‖f i - 1‖)) :
    Summable (fun i => Complex.log (f i)) := by
  have h := Complex.summable_log_one_add_of_summable (Summable.of_norm hsum)
  simpa only [add_sub_cancel] using h

theorem cexp_tsum_log_eq_tprod_of_summable_sub_one {ι : Type*} {f : ι → ℂ}
    (hsum : Summable (fun i => ‖f i - 1‖)) (hne : ∀ i, f i ≠ 0) :
    Complex.exp (∑' i, Complex.log (f i)) = ∏' i, f i :=
  Complex.cexp_tsum_eq_tprod hne (summable_log_of_summable_sub_one hsum)

theorem norm_tprod_sub_one_le_exp {ι : Type*} {f : ι → ℂ}
    (hsum : Summable (fun i => ‖f i - 1‖)) :
    ‖(∏' i, f i) - 1‖ ≤ Real.exp (∑' i, ‖f i - 1‖) - 1 := by
  have hmul : Multipliable f := multipliable_of_summable_sub_one hsum
  have htend : Tendsto (fun F : Finset ι => ‖(∏ i ∈ F, f i) - 1‖) atTop
      (𝓝 ‖(∏' i, f i) - 1‖) :=
    (hmul.hasProd.sub tendsto_const_nhds).norm
  refine le_of_tendsto htend (Eventually.of_forall fun F => ?_)
  have h1 : ‖(∏ i ∈ F, f i) - 1‖ ≤ Real.exp (∑ i ∈ F, ‖f i - 1‖) - 1 := by
    simpa only [add_sub_cancel] using Finset.norm_prod_one_add_sub_one_le F (fun i => f i - 1)
  have h2 : ∑ i ∈ F, ‖f i - 1‖ ≤ ∑' i, ‖f i - 1‖ :=
    hsum.sum_le_tsum F (fun _ _ => norm_nonneg _)
  linarith [Real.exp_le_exp.mpr h2]

theorem norm_tprod_le_exp {ι : Type*} {f : ι → ℂ}
    (hsum : Summable (fun i => ‖f i - 1‖)) :
    ‖∏' i, f i‖ ≤ Real.exp (∑' i, ‖f i - 1‖) := by
  have h := norm_tprod_sub_one_le_exp hsum
  have htri : ‖∏' i, f i‖ ≤ ‖(∏' i, f i) - 1‖ + ‖(1 : ℂ)‖ := by
    simpa only [sub_add_cancel] using norm_add_le ((∏' i, f i) - 1) 1
  rw [norm_one] at htri
  linarith

theorem norm_tprod_sub_one_le {ι : Type*} {f : ι → ℂ} {M : ℝ}
    (hsum : Summable (fun i => ‖f i - 1‖))
    (hM : ∑' i, ‖f i - 1‖ ≤ M) (hMhalf : M ≤ 1 / 2) :
    ‖(∏' i, f i) - 1‖ ≤ 4 * M := by
  have hle_half : ∀ i, ‖f i - 1‖ ≤ 1 / 2 := fun i =>
    (hsum.le_tsum i (fun _ _ => norm_nonneg _)).trans (hM.trans hMhalf)
  have hne : ∀ i, f i ≠ 0 := fun i => by
    have h := complex_one_add_ne_zero_of_norm_lt_one (by linarith [hle_half i] : ‖f i - 1‖ < 1)
    simpa only [add_sub_cancel] using h
  have hlog_bound : ∀ i, ‖Complex.log (f i)‖ ≤ 2 * ‖f i - 1‖ := fun i => by
    have h := complex_log_one_add_bound (hle_half i)
    simpa only [add_sub_cancel] using h
  have hlog_sum : Summable (fun i => Complex.log (f i)) :=
    (hsum.mul_left 2).of_norm_bounded hlog_bound
  have hexp_eq : Complex.exp (∑' i, Complex.log (f i)) = ∏' i, f i :=
    Complex.cexp_tsum_eq_tprod hne hlog_sum
  have hnorm_tsum : ‖∑' i, Complex.log (f i)‖ ≤ 2 * M := by
    calc
      ‖∑' i, Complex.log (f i)‖ ≤ ∑' i, ‖Complex.log (f i)‖ :=
        norm_tsum_le_tsum_norm hlog_sum.norm
      _ ≤ ∑' i, 2 * ‖f i - 1‖ :=
        Summable.tsum_le_tsum hlog_bound hlog_sum.norm (hsum.mul_left 2)
      _ = 2 * ∑' i, ‖f i - 1‖ := tsum_mul_left
      _ ≤ 2 * M := by linarith
  have hnorm_le_one : ‖∑' i, Complex.log (f i)‖ ≤ 1 := by linarith
  rw [← hexp_eq]
  calc
    ‖Complex.exp (∑' i, Complex.log (f i)) - 1‖ ≤ 2 * ‖∑' i, Complex.log (f i)‖ :=
      Complex.norm_exp_sub_one_le hnorm_le_one
    _ ≤ 4 * M := by linarith

/-! ### Section 2: Uniform Convergence, Holomorphicity, and Logarithmic Derivative -/

/-- Uniform tail estimate for a complex infinite product dominated by a summable majorant `M`.
If `Real.exp (∑ i ∈ T, M i) - 1 ≤ δ` for every finset `T` disjoint from `F`, then the difference
between the infinite product and the partial product over `F` has norm at most
`Real.exp (∑' i, M i) * δ`. -/
theorem norm_tprod_sub_finset_prod_le_of_tail {ι : Type*} {h : ι → ℂ} {M : ι → ℝ}
    (hM : Summable M) (hbound : ∀ i, ‖h i - 1‖ ≤ M i) (F : Finset ι) {δ : ℝ}
    (hδ : ∀ T : Finset ι, Disjoint T F → Real.exp (∑ i ∈ T, M i) - 1 ≤ δ) :
    ‖(∏' i, h i) - ∏ i ∈ F, h i‖ ≤ Real.exp (∑' i, M i) * δ := by
  classical
  have hM_nonneg : ∀ i, 0 ≤ M i := fun i => (norm_nonneg _).trans (hbound i)
  have hsum : Summable (fun i => ‖h i - 1‖) :=
    hM.of_nonneg_of_le (fun _ => norm_nonneg _) hbound
  have hmul : Multipliable h := multipliable_of_summable_sub_one hsum
  have hF_bound : ‖∏ i ∈ F, h i‖ ≤ Real.exp (∑' i, M i) := by
    calc
      ‖∏ i ∈ F, h i‖ = ∏ i ∈ F, ‖h i‖ := norm_prod F h
      _ ≤ ∏ i ∈ F, (1 + M i) := by
        gcongr with i _
        have htri : ‖h i‖ ≤ ‖(1 : ℂ)‖ + ‖h i - 1‖ := by
          simpa only [add_sub_cancel] using norm_add_le (1 : ℂ) (h i - 1)
        rw [norm_one] at htri
        linarith [hbound i]
      _ ≤ Real.exp (∑ i ∈ F, M i) := Real.prod_one_add_le_exp_sum F hM_nonneg
      _ ≤ Real.exp (∑' i, M i) :=
        Real.exp_le_exp.mpr (hM.sum_le_tsum F (fun _ _ => hM_nonneg _))
  have htend : Tendsto (fun G : Finset ι => ‖(∏ i ∈ G, h i) - ∏ i ∈ F, h i‖) atTop
      (𝓝 ‖(∏' i, h i) - ∏ i ∈ F, h i‖) :=
    (hmul.hasProd.sub tendsto_const_nhds).norm
  refine le_of_tendsto htend ?_
  filter_upwards [eventually_ge_atTop F] with G hFG
  have hsplit : (∏ i ∈ G, h i) - ∏ i ∈ F, h i =
      (∏ i ∈ F, h i) * ((∏ i ∈ G \ F, h i) - 1) := by
    rw [mul_sub, mul_one, ← Finset.prod_union disjoint_sdiff, Finset.union_sdiff_of_subset hFG]
  rw [hsplit, norm_mul]
  have htail : ‖(∏ i ∈ G \ F, h i) - 1‖ ≤ δ := by
    have h1 : ‖(∏ i ∈ G \ F, h i) - 1‖ ≤ Real.exp (∑ i ∈ G \ F, ‖h i - 1‖) - 1 := by
      simpa only [add_sub_cancel] using
        Finset.norm_prod_one_add_sub_one_le (G \ F) (fun i => h i - 1)
    have h2 : ∑ i ∈ G \ F, ‖h i - 1‖ ≤ ∑ i ∈ G \ F, M i :=
      Finset.sum_le_sum (fun i _ => hbound i)
    have h3 : Real.exp (∑ i ∈ G \ F, M i) - 1 ≤ δ := hδ (G \ F) sdiff_disjoint
    linarith [Real.exp_le_exp.mpr h2]
  exact mul_le_mul hF_bound htail (norm_nonneg _) (Real.exp_nonneg _)

/-- Auxiliary existence of a finite set outside which `Real.exp (∑ i ∈ T, M i) - 1 < δ`. -/
private lemma exists_finset_exp_sum_sub_one_lt {ι : Type*} {M : ι → ℝ}
    (hM : Summable M) {δ : ℝ} (hδ : 0 < δ) :
    ∃ F₀ : Finset ι, ∀ T : Finset ι, Disjoint T F₀ → Real.exp (∑ i ∈ T, M i) - 1 < δ := by
  have hnhds : {x : ℝ | Real.exp x - 1 < δ} ∈ 𝓝 (0 : ℝ) := by
    have hopen : Set.Iio δ ∈ 𝓝 ((fun x : ℝ => Real.exp x - 1) 0) := by
      simpa only [Real.exp_zero, sub_self] using Iio_mem_nhds hδ
    have hcont : ContinuousAt (fun x : ℝ => Real.exp x - 1) 0 := by fun_prop
    exact hcont.preimage_mem_nhds hopen
  exact hM.vanishing hnhds

/-- Weierstrass M-test for complex infinite products on an arbitrary subset `s ⊆ ℂ`
(no compactness or continuity hypotheses needed). -/
theorem tendstoUniformlyOn_finset_prod_tprod {ι : Type*} {f : ι → ℂ → ℂ} {s : Set ℂ} {M : ι → ℝ}
    (hM : Summable M) (hbound : ∀ i, ∀ z ∈ s, ‖f i z - 1‖ ≤ M i) :
    TendstoUniformlyOn (fun F : Finset ι => fun z => ∏ i ∈ F, f i z) (fun z => ∏' i, f i z)
      atTop s := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let C : ℝ := Real.exp (∑' i, M i)
  have hC_pos : 0 < C := Real.exp_pos _
  have hδ_pos : 0 < ε / (2 * C) := by positivity
  obtain ⟨F₀, hF₀⟩ := exists_finset_exp_sum_sub_one_lt hM hδ_pos
  filter_upwards [eventually_ge_atTop F₀] with F hF z hz
  rw [dist_eq_norm]
  have htail := norm_tprod_sub_finset_prod_le_of_tail hM (fun i => hbound i z hz) F
    (fun T hTF => (hF₀ T (Disjoint.mono_right hF hTF)).le)
  have hCδ : C * (ε / (2 * C)) = ε / 2 := by
    have hCne : C ≠ 0 := hC_pos.ne'
    field_simp
  linarith

theorem tendstoLocallyUniformlyOn_finset_prod_tprod {ι : Type*} {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hloc : ∀ z₀ ∈ U, ∃ V ∈ 𝓝 z₀, ∃ M : ι → ℝ, Summable M ∧ ∀ i, ∀ z ∈ V, ‖f i z - 1‖ ≤ M i) :
    TendstoLocallyUniformlyOn (fun F : Finset ι => fun z => ∏ i ∈ F, f i z)
      (fun z => ∏' i, f i z) atTop U := by
  intro u hu z₀ hz₀
  obtain ⟨V, hV, M, hM, hbound⟩ := hloc z₀ hz₀
  exact ⟨V, nhdsWithin_le_nhds hV, tendstoUniformlyOn_finset_prod_tprod hM hbound u hu⟩

theorem continuousOn_tprod {ι : Type*} {f : ι → ℂ → ℂ} {U : Set ℂ}
    (hcont : ∀ i, ContinuousOn (f i) U)
    (hloc : ∀ z₀ ∈ U, ∃ V ∈ 𝓝 z₀, ∃ M : ι → ℝ, Summable M ∧ ∀ i, ∀ z ∈ V, ‖f i z - 1‖ ≤ M i) :
    ContinuousOn (fun z => ∏' i, f i z) U := by
  refine (tendstoLocallyUniformlyOn_finset_prod_tprod hloc).continuousOn
    (Eventually.of_forall fun F => ?_).frequently
  exact continuousOn_finsetProd F (fun i _ => hcont i)

theorem differentiableOn_tprod {ι : Type*} {f : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hdiff : ∀ i, DifferentiableOn ℂ (f i) U)
    (hloc : ∀ z₀ ∈ U, ∃ V ∈ 𝓝 z₀, ∃ M : ι → ℝ, Summable M ∧ ∀ i, ∀ z ∈ V, ‖f i z - 1‖ ≤ M i) :
    DifferentiableOn ℂ (fun z => ∏' i, f i z) U := by
  refine (tendstoLocallyUniformlyOn_finset_prod_tprod hloc).differentiableOn
    (Eventually.of_forall fun F => ?_) hU
  exact DifferentiableOn.fun_finsetProd (fun i _ => hdiff i)

/-- **Master Logarithmic Derivative Theorem for Complex Infinite Products.**

If each `f i` is holomorphic and nonvanishing on an open set `U ⊆ ℂ`, and `∑' i, ‖f i z - 1‖` is
locally uniformly dominated on `U`, then at every `z ∈ U` the logarithmic-derivative series
`∑' i, deriv (f i) z / f i z` converges and
`deriv (fun w => ∏' i, f i w) z = (∏' i, f i z) * ∑' i, deriv (f i) z / f i z`. -/
theorem deriv_tprod_eq_tprod_mul_tsum_logDeriv
    {ι : Type*} {f : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hdiff : ∀ i, DifferentiableOn ℂ (f i) U)
    (hne : ∀ i, ∀ z ∈ U, f i z ≠ 0)
    (hloc : ∀ z₀ ∈ U, ∃ V ∈ 𝓝 z₀, ∃ M : ι → ℝ, Summable M ∧ ∀ i, ∀ z ∈ V, ‖f i z - 1‖ ≤ M i)
    {z : ℂ} (hz : z ∈ U) :
    Summable (fun i => deriv (f i) z / f i z) ∧
    deriv (fun w => ∏' i, f i w) z =
      (∏' i, f i z) * ∑' i, deriv (f i) z / f i z := by
  classical
  obtain ⟨V, hV, M, hM, hbound⟩ := hloc z hz
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hV (hU.mem_nhds hz))
  set W : Set ℂ := Metric.ball z r
  have hW_open : IsOpen W := Metric.isOpen_ball
  have hzW : z ∈ W := Metric.mem_ball_self hr
  have hWV : W ⊆ V := fun w hw => (hball hw).1
  have hWU : W ⊆ U := fun w hw => (hball hw).2
  have hM_ev : ∀ᶠ i in cofinite, M i ≤ 1 / 2 :=
    hM.tendsto_cofinite_zero.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2)
  have hbad_fin : {i : ι | ¬ M i ≤ 1 / 2}.Finite := by
    simpa only [Filter.eventually_cofinite] using hM_ev
  set S : Finset ι := hbad_fin.toFinset
  have hS_tail : ∀ i : ↑(S : Set ι)ᶜ, M i ≤ 1 / 2 := by
    intro i
    by_contra hnot
    have hiS : (i : ι) ∈ S := hbad_fin.mem_toFinset.mpr hnot
    exact i.2 hiS
  -- On `W`, every tail factor `f i w` lies in `slitPlane` and has `‖log (f i w)‖ ≤ 2 * M i`.
  have htail_slit : ∀ (i : ↑(S : Set ι)ᶜ), ∀ w ∈ W, f i w ∈ Complex.slitPlane := by
    intro i w hw
    have hlt : ‖f i w - 1‖ < 1 := by
      have h1 : ‖f i w - 1‖ ≤ M i := hbound i w (hWV hw)
      linarith [hS_tail i]
    simpa only [add_sub_cancel] using Complex.mem_slitPlane_of_norm_lt_one hlt
  have htail_hasDeriv : ∀ (i : ↑(S : Set ι)ᶜ), ∀ w ∈ W,
      HasDerivAt (fun x => Complex.log (f i x)) (deriv (f i) w / f i w) w := by
    intro i w hw
    have hfi : HasDerivAt (f i) (deriv (f i) w) w :=
      ((hdiff i).differentiableAt (hU.mem_nhds (hWU hw))).hasDerivAt
    have hcomp := (Complex.hasDerivAt_log (htail_slit i w hw)).comp w hfi
    simpa only [Function.comp_def, inv_mul_eq_div] using hcomp
  have htail_diff : ∀ (i : ↑(S : Set ι)ᶜ), DifferentiableOn ℂ (fun x => Complex.log (f i x)) W :=
    fun i w hw => (htail_hasDeriv i w hw).differentiableAt.differentiableWithinAt
  have htail_deriv_z : ∀ (i : ↑(S : Set ι)ᶜ),
      deriv (fun x => Complex.log (f i x)) z = deriv (f i) z / f i z :=
    fun i => (htail_hasDeriv i z hzW).deriv
  have htail_norm : ∀ (i : ↑(S : Set ι)ᶜ), ∀ w ∈ W, ‖Complex.log (f i w)‖ ≤ 2 * M i := by
    intro i w hw
    have hle : ‖f i w - 1‖ ≤ M i := hbound i w (hWV hw)
    have hle_half : ‖f i w - 1‖ ≤ 1 / 2 := hle.trans (hS_tail i)
    have hlog := complex_log_one_add_bound hle_half
    simpa only [add_sub_cancel] using hlog.trans (by linarith)
  have hM_tail_sum : Summable (fun i : ↑(S : Set ι)ᶜ => 2 * M i) :=
    (hM.subtype _).mul_left 2
  -- Define the holomorphic tail log-sum `g w := ∑' i : ↑(S : Set ι)ᶜ, Complex.log (f i w)`.
  set g : ℂ → ℂ := fun w => ∑' i : ↑(S : Set ι)ᶜ, Complex.log (f i w)
  have hg_diff : DifferentiableOn ℂ g W :=
    Complex.differentiableOn_tsum_of_summable_norm hM_tail_sum htail_diff hW_open htail_norm
  have hg_hasSum_deriv : HasSum (fun i : ↑(S : Set ι)ᶜ => deriv (f i) z / f i z) (deriv g z) := by
    have h := Complex.hasSum_deriv_of_summable_norm hM_tail_sum htail_diff hW_open htail_norm hzW
    simpa only [htail_deriv_z] using h
  -- Combine finite part `S` and tail `↑(S : Set ι)ᶜ` for the logarithmic derivative sum.
  have hld_hasSum : HasSum (fun i : ι => deriv (f i) z / f i z)
      ((∑ i ∈ S, deriv (f i) z / f i z) + deriv g z) :=
    (Finset.hasSum S (fun i => deriv (f i) z / f i z)).add_compl hg_hasSum_deriv
  refine ⟨hld_hasSum.summable, ?_⟩
  -- Factor `∏' i, f i w = (∏ i ∈ S, f i w) * Complex.exp (g w)` for all `w ∈ W`.
  have hfactor : ∀ w ∈ W, (∏' i, f i w) = (∏ i ∈ S, f i w) * Complex.exp (g w) := by
    intro w hw
    have hlog_w_sum : Summable (fun i : ↑(S : Set ι)ᶜ => Complex.log (f i w)) :=
      hM_tail_sum.of_norm_bounded (fun i => htail_norm i w hw)
    have htail_hasProd : HasProd (fun i : ↑(S : Set ι)ᶜ => f i w) (Complex.exp (g w)) :=
      Complex.hasProd_of_hasSum_log (fun i => hne i w (hWU hw)) hlog_w_sum.hasSum
    have hall_hasProd : HasProd (fun i : ι => f i w) ((∏ i ∈ S, f i w) * Complex.exp (g w)) :=
      (Finset.hasProd S (fun i => f i w)).mul_compl htail_hasProd
    exact hall_hasProd.tprod_eq
  -- Hence `∏' i, f i ·` and `(∏ i ∈ S, f i ·) * exp (g ·)` have the same derivative at `z`.
  have hev_eq : (fun w => ∏' i, f i w) =ᶠ[𝓝 z]
      (fun w => (∏ i ∈ S, f i w) * Complex.exp (g w)) :=
    Filter.eventuallyEq_of_mem (hW_open.mem_nhds hzW) hfactor
  rw [hev_eq.deriv_eq]
  -- Differentiate the finite product `P w := ∏ i ∈ S, f i w` and `Complex.exp (g w)` at `z`.
  have hP_diff : DifferentiableAt ℂ (fun w => ∏ i ∈ S, f i w) z :=
    (DifferentiableOn.fun_finsetProd (fun i _ => hdiff i)).differentiableAt (hU.mem_nhds hz)
  have hP_ne : (∏ i ∈ S, f i z) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun i _ => hne i z hz)
  have hP_deriv : deriv (fun w => ∏ i ∈ S, f i w) z =
      (∏ i ∈ S, f i z) * ∑ i ∈ S, deriv (f i) z / f i z := by
    have hldP := logDeriv_fun_prod (s := S) (f := f) (x := z)
      (fun i _ => hne i z hz)
      (fun i _ => (hdiff i).differentiableAt (hU.mem_nhds hz))
    simp only [logDeriv_apply] at hldP
    exact (div_eq_iff hP_ne).mp hldP |>.trans (mul_comm _ _)
  have hg_diff_z : DifferentiableAt ℂ g z := hg_diff.differentiableAt (hW_open.mem_nhds hzW)
  have hE_hasDeriv : HasDerivAt (fun w => Complex.exp (g w)) (Complex.exp (g z) * deriv g z) z := by
    simpa only [mul_comm] using hg_diff_z.hasDerivAt.cexp
  rw [deriv_fun_mul hP_diff hE_hasDeriv.differentiableAt, hP_deriv, hE_hasDeriv.deriv,
    hfactor z hzW, hld_hasSum.tsum_eq]
  ring

theorem hasDerivAt_tprod_logDeriv
    {ι : Type*} {f : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hdiff : ∀ i, DifferentiableOn ℂ (f i) U)
    (hne : ∀ i, ∀ z ∈ U, f i z ≠ 0)
    (hloc : ∀ z₀ ∈ U, ∃ V ∈ 𝓝 z₀, ∃ M : ι → ℝ, Summable M ∧ ∀ i, ∀ z ∈ V, ‖f i z - 1‖ ≤ M i)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun w => ∏' i, f i w) ((∏' i, f i z) * ∑' i, deriv (f i) z / f i z) z := by
  have hd : DifferentiableAt ℂ (fun w => ∏' i, f i w) z :=
    (differentiableOn_tprod hU hdiff hloc).differentiableAt (hU.mem_nhds hz)
  rw [← (deriv_tprod_eq_tprod_mul_tsum_logDeriv hU hdiff hne hloc hz).2]
  exact hd.hasDerivAt

theorem logDeriv_tprod_eq_tsum
    {ι : Type*} {f : ι → ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hdiff : ∀ i, DifferentiableOn ℂ (f i) U)
    (hne : ∀ i, ∀ z ∈ U, f i z ≠ 0)
    (hloc : ∀ z₀ ∈ U, ∃ V ∈ 𝓝 z₀, ∃ M : ι → ℝ, Summable M ∧ ∀ i, ∀ z ∈ V, ‖f i z - 1‖ ≤ M i)
    {z : ℂ} (hz : z ∈ U) :
    deriv (fun w => ∏' i, f i w) z / (∏' i, f i z) = ∑' i, deriv (f i) z / f i z := by
  obtain ⟨V, hV, M, hM, hbound⟩ := hloc z hz
  have hsum : Summable (fun i => ‖f i z - 1‖) :=
    hM.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => hbound i z (mem_of_mem_nhds hV))
  have htprod_ne : (∏' i, f i z) ≠ 0 :=
    tprod_ne_zero_of_summable_sub_one hsum (fun i => hne i z hz)
  rw [(deriv_tprod_eq_tprod_mul_tsum_logDeriv hU hdiff hne hloc hz).2,
    mul_div_cancel_left₀ _ htprod_ne]

/-! ### Section 3: Algebraic Rules, Dominated Limits, and Logarithmic-Derivative Rigidity -/

theorem tprod_mul_distrib {ι : Type*} {f g : ι → ℂ}
    (hf : Multipliable f) (hg : Multipliable g) :
    (∏' i, (f i * g i)) = (∏' i, f i) * (∏' i, g i) :=
  hf.tprod_mul hg

theorem tprod_inv {ι : Type*} {f : ι → ℂ}
    (hf : Multipliable f) (hne : ∏' i, f i ≠ 0) :
    (∏' i, (f i)⁻¹) = (∏' i, f i)⁻¹ :=
  hf.tprod_inv₀ hne

theorem tprod_div_distrib {ι : Type*} {f g : ι → ℂ}
    (hf : Multipliable f) (hg : Multipliable g) (hne : ∏' i, g i ≠ 0) :
    (∏' i, (f i / g i)) = (∏' i, f i) / (∏' i, g i) :=
  hf.tprod_div₀ hg hne

theorem tprod_conj {ι : Type*} {f : ι → ℂ} (hf : Multipliable f) :
    starRingEnd ℂ (∏' i, f i) = ∏' i, starRingEnd ℂ (f i) := by
  have h : HasProd (fun i => starRingEnd ℂ (f i)) (starRingEnd ℂ (∏' i, f i)) := by
    rw [HasProd]
    have h1 := (Complex.continuous_conj.tendsto _).comp hf.hasProd
    simpa only [Function.comp_def, map_prod] using h1
  exact h.tprod_eq.symm

theorem tprod_reindex {ι κ : Type*} (e : ι ≃ κ) (f : κ → ℂ) :
    (∏' i, f (e i)) = ∏' k, f k :=
  e.tprod_eq f

theorem tprod_split_finset {ι : Type*} {f : ι → ℂ}
    (hsum : Summable (fun i => ‖f i - 1‖)) (S : Finset ι) :
    (∏' i, f i) = (∏ i ∈ S, f i) * ∏' i : ↑(S : Set ι)ᶜ, f i := by
  have htail_sum : Summable (fun i : ↑(S : Set ι)ᶜ => ‖f i - 1‖) := hsum.subtype _
  have htail_mul : Multipliable (fun i : ↑(S : Set ι)ᶜ => f i) :=
    multipliable_of_summable_sub_one htail_sum
  exact ((Finset.hasProd S f).mul_compl htail_mul.hasProd).tprod_eq

theorem tprod_split_single {ι : Type*} {f : ι → ℂ}
    (hsum : Summable (fun i => ‖f i - 1‖)) (i₀ : ι) :
    (∏' i, f i) = f i₀ * ∏' i : {i : ι // i ≠ i₀}, f i := by
  have h := tprod_split_finset hsum {i₀}
  rw [Finset.prod_singleton] at h
  refine h.trans (congrArg (f i₀ * ·) ?_)
  let e : ↑(({i₀} : Finset ι) : Set ι)ᶜ ≃ {i : ι // i ≠ i₀} :=
    Equiv.subtypeEquivRight (fun i => by simp)
  exact e.tprod_eq (fun j : {i : ι // i ≠ i₀} => f j.1)

/-- Dominated convergence theorem for complex infinite products along an arbitrary filter `l`. -/
theorem tendsto_tprod_of_dominated {ι : Type*} {α : Type*} {l : Filter α}
    {f : α → ι → ℂ} {g : ι → ℂ} {M : ι → ℝ}
    (hM : Summable M)
    (hbound : ∀ᶠ a in l, ∀ i, ‖f a i - 1‖ ≤ M i)
    (hlim : ∀ i, Tendsto (fun a => f a i) l (𝓝 (g i))) :
    Tendsto (fun a => ∏' i, f a i) l (𝓝 (∏' i, g i)) := by
  rcases l.eq_or_neBot with rfl | hneBot
  · exact tendsto_bot
  have hg_bound : ∀ i, ‖g i - 1‖ ≤ M i := by
    intro i
    have ht : Tendsto (fun a => ‖f a i - 1‖) l (𝓝 ‖g i - 1‖) :=
      ((hlim i).sub tendsto_const_nhds).norm
    exact le_of_tendsto ht (hbound.mono fun a ha => ha i)
  rw [Metric.tendsto_nhds]
  intro ε hε
  let C : ℝ := Real.exp (∑' i, M i)
  have hC_pos : 0 < C := Real.exp_pos _
  have hδ_pos : 0 < ε / (3 * C) := by positivity
  obtain ⟨F, hF⟩ := exists_finset_exp_sum_sub_one_lt hM hδ_pos
  have hCδ : C * (ε / (3 * C)) = ε / 3 := by
    have hCne : C ≠ 0 := hC_pos.ne'
    field_simp
  have hg_tail : ‖(∏' i, g i) - ∏ i ∈ F, g i‖ ≤ ε / 3 := by
    have h := norm_tprod_sub_finset_prod_le_of_tail hM hg_bound F (fun T hTF => (hF T hTF).le)
    linarith
  have hfin_lim : Tendsto (fun a => ∏ i ∈ F, f a i) l (𝓝 (∏ i ∈ F, g i)) :=
    tendsto_finsetProd F (fun i _ => hlim i)
  have hfin_close : ∀ᶠ a in l, ‖(∏ i ∈ F, f a i) - ∏ i ∈ F, g i‖ < ε / 3 := by
    have h := (Metric.tendsto_nhds.mp hfin_lim) (ε / 3) (by positivity)
    simpa only [dist_eq_norm] using h
  filter_upwards [hbound, hfin_close] with a ha hclose
  rw [dist_eq_norm]
  have ha_tail : ‖(∏' i, f a i) - ∏ i ∈ F, f a i‖ ≤ ε / 3 := by
    have h := norm_tprod_sub_finset_prod_le_of_tail hM ha F (fun T hTF => (hF T hTF).le)
    linarith
  have hdecomp : (∏' i, f a i) - (∏' i, g i) =
      ((∏' i, f a i) - ∏ i ∈ F, f a i) +
      ((∏ i ∈ F, f a i) - ∏ i ∈ F, g i) -
      ((∏' i, g i) - ∏ i ∈ F, g i) := by ring
  rw [hdecomp]
  have htri1 := norm_sub_le
    (((∏' i, f a i) - ∏ i ∈ F, f a i) + ((∏ i ∈ F, f a i) - ∏ i ∈ F, g i))
    ((∏' i, g i) - ∏ i ∈ F, g i)
  have htri2 := norm_add_le
    ((∏' i, f a i) - ∏ i ∈ F, f a i)
    ((∏ i ∈ F, f a i) - ∏ i ∈ F, g i)
  linarith

/-- Two nonvanishing holomorphic functions on a connected open set with identical logarithmic
derivatives differ by a nonzero constant factor. -/
theorem eq_const_mul_exp_of_logDeriv_eq {U : Set ℂ} (hU : IsOpen U) (hconn : IsPreconnected U)
    {f g : ℂ → ℂ} (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf_ne : ∀ z ∈ U, f z ≠ 0) (hg_ne : ∀ z ∈ U, g z ≠ 0)
    (hld : ∀ z ∈ U, deriv f z / f z = deriv g z / g z) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ z ∈ U, f z = C * g z := by
  have hld' : Set.EqOn (logDeriv f) (logDeriv g) U := by
    intro z hz
    simp only [logDeriv_apply]
    exact hld z hz
  obtain ⟨C, hC_ne, hEq⟩ := (logDeriv_eqOn_iff hf hg hU hconn hg_ne hf_ne).mp hld'
  exact ⟨C, hC_ne, fun z hz => by simpa only [Pi.smul_apply, smul_eq_mul] using hEq hz⟩

/-- If two nonvanishing holomorphic functions on a connected open set satisfy
`f'(z)/f(z) = g'(z)/g(z) + c`, then `f(z) = C * exp(c * z) * g(z)` for a nonzero constant `C`. -/
theorem eq_const_mul_exp_mul_of_logDeriv_eq_add {U : Set ℂ} (hU : IsOpen U)
    (hconn : IsPreconnected U) {f g : ℂ → ℂ} {c : ℂ}
    (hf : DifferentiableOn ℂ f U) (hg : DifferentiableOn ℂ g U)
    (hf_ne : ∀ z ∈ U, f z ≠ 0) (hg_ne : ∀ z ∈ U, g z ≠ 0)
    (hld : ∀ z ∈ U, deriv f z / f z = deriv g z / g z + c) :
    ∃ C : ℂ, C ≠ 0 ∧ ∀ z ∈ U, f z = C * Complex.exp (c * z) * g z := by
  set h : ℂ → ℂ := fun z => Complex.exp (c * z) * g z
  have hh_diff : DifferentiableOn ℂ h U :=
    ((differentiableOn_id.const_mul c).cexp).mul hg
  have hh_ne : ∀ z ∈ U, h z ≠ 0 := fun z hz =>
    mul_ne_zero (Complex.exp_ne_zero _) (hg_ne z hz)
  have hh_ld : ∀ z ∈ U, deriv f z / f z = deriv h z / h z := by
    intro z hz
    have hgz : DifferentiableAt ℂ g z := hg.differentiableAt (hU.mem_nhds hz)
    have hexp : HasDerivAt (fun w => Complex.exp (c * w)) (Complex.exp (c * z) * c) z := by
      have h1 : HasDerivAt (fun w : ℂ => c * w) c z := by
        simpa only [mul_one] using (hasDerivAt_id' z).const_mul c
      simpa only [mul_comm] using h1.cexp
    have hderiv_h : deriv h z =
        Complex.exp (c * z) * c * g z + Complex.exp (c * z) * deriv g z :=
      (deriv_fun_mul hexp.differentiableAt hgz).trans (by rw [hexp.deriv])
    rw [hld z hz, hderiv_h]
    have hene : Complex.exp (c * z) ≠ 0 := Complex.exp_ne_zero _
    have hgne : g z ≠ 0 := hg_ne z hz
    change deriv g z / g z + c =
      (Complex.exp (c * z) * c * g z + Complex.exp (c * z) * deriv g z) /
        (Complex.exp (c * z) * g z)
    field_simp
    ring
  obtain ⟨C, hC_ne, hEq⟩ := eq_const_mul_exp_of_logDeriv_eq hU hconn hf hh_diff hf_ne hh_ne hh_ld
  exact ⟨C, hC_ne, fun z hz => by simpa only [h, mul_assoc] using hEq z hz⟩

end AnalyticCapacitySubadditivity
