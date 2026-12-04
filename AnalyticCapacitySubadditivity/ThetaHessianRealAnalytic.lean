import AnalyticCapacitySubadditivity.ThetaCharacteristics
import AnalyticCapacitySubadditivity.LatticeGaussianRSD
import AnalyticCapacitySubadditivity.PoissonSummationMultiDim
import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.ConvergenceRadius
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Riemann Theta Holomorphicity, Complex Chain Rule, and Real-Analyticity of the Log-Hessian

This module establishes:
1. Entire complex analyticity (`analyticOnNhd_riemannTheta_zero`, `differentiable_riemannTheta_zero`)
   of `u ↦ Θ[0;0](u | iT)` on `ℂ^g` for every real symmetric positive-definite `T ≻ 0`, via its
   explicit globally convergent multilinear power series;
2. Exact term-by-term first and second directional derivatives `thetaD1`, `thetaD2`, and the exact
   real-slice log-Hessian formula `theta_log_hessian_eq_thetaD`;
3. Complex second-order chain-rule identities (`hasDerivAt_second_log_theta_comp_odd`,
   `hasDerivAt_second_log_theta_ratio_comp_odd`) for `log(Θ(e + u(ε))/Θ(e))` along odd curves `u`;
4. Real-analyticity (`analyticOnNhd_theta_log_hessian`) of the log-Hessian
   `t ↦ d²/ds²|_{s=0} log Re Θ[0;0](e(t) + s w(t) | i T(t))` for real-analytic families
   `T(t) ≻ 0`, `e(t)`, `w(t)`, proved via local complexification and Weierstrass uniform convergence.
-/

open Complex Metric Set Filter Topology Matrix
open scoped Real BigOperators NNReal ENNReal

namespace AnalyticCapacitySubadditivity

noncomputable section

/-!
## Part 1: Universal Lattice-Gaussian Majorants and Matrix Symmetrization
-/

/-- Universal lattice-Gaussian majorant: for `a > 0` and any `B : ℝ`,
`m ↦ exp (-a ∑ m_i² + B ∑ |m_i|)` is summable over `Fin g → ℤ`. -/
private lemma summable_exp_neg_sq_add_abs {g : ℕ} {a : ℝ} (ha : 0 < a) (B : ℝ) :
    Summable (fun m : Fin g → ℤ =>
      Real.exp (-a * (∑ i : Fin g, (m i : ℝ) ^ 2) + B * (∑ i : Fin g, |(m i : ℝ)|))) := by
  have ha2 : 0 < a / 2 := half_pos ha
  have hbase : Summable (fun m : Fin g → ℤ =>
      Real.exp (-(a / 2) * ∑ i : Fin g, (m i : ℝ) ^ 2)) :=
    summable_exp_neg_mul_sum_sq ha2
  let C : ℝ := Real.exp ((g : ℝ) * (B ^ 2 / (2 * a)))
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun m => ?_) (hbase.mul_left C)
  dsimp only [C]
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hcoord : ∀ i : Fin g,
      -a * (m i : ℝ) ^ 2 + B * |(m i : ℝ)| ≤
        B ^ 2 / (2 * a) - (a / 2) * (m i : ℝ) ^ 2 := by
    intro i
    have hsq : 0 ≤ (a / 2) * (|(m i : ℝ)| - B / a) ^ 2 := by positivity
    have habs2 : |(m i : ℝ)| ^ 2 = (m i : ℝ) ^ 2 := sq_abs (m i : ℝ)
    have hexp : (a / 2) * (|(m i : ℝ)| - B / a) ^ 2 =
        (a / 2) * (m i : ℝ) ^ 2 - B * |(m i : ℝ)| + B ^ 2 / (2 * a) := by
      rw [← habs2]
      field_simp [ha.ne']
      ring
    linarith
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin g))) (fun i _ => hcoord i)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  linarith

/-- Elementary bound `x ^ d ≤ d! * exp x` for `x ≥ 0`. -/
private lemma pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (d : ℕ) :
    x ^ d ≤ (d.factorial : ℝ) * Real.exp x := by
  have h := Real.pow_div_factorial_le_exp x hx d
  have hfac : (0 : ℝ) < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos d)
  exact ((div_le_iff₀ hfac).mp h).trans_eq (mul_comm _ _)

/-- Exact norm formula for `thetaTerm 0 0 T u m`. -/
private lemma thetaTerm_zero_norm_eq {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ)
    (u : Fin g → ℂ) (m : Fin g → ℤ) :
    ‖thetaTerm (fun _ => false) (fun _ => false) T u m‖ =
      Real.exp (-Real.pi * quadFormR T (fun i => (m i : ℝ)) -
        2 * Real.pi * ∑ i : Fin g, (m i : ℝ) * (u i).im) := by
  unfold thetaTerm
  rw [Complex.norm_exp]
  congr 1
  simp only [halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero]
  have hq : quadFormC T (fun i => (m i : ℂ)) = (quadFormR T (fun i => (m i : ℝ)) : ℂ) := by
    have : (fun i : Fin g => (m i : ℂ)) = fun i => (((m i : ℝ) : ℂ)) := by ext i; simp
    rw [this, quadFormC_ofReal]
  rw [hq]
  have hre1 : (-(Real.pi : ℂ) * (quadFormR T (fun i => (m i : ℝ)) : ℂ)).re =
      -Real.pi * quadFormR T (fun i => (m i : ℝ)) := by
    rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hsum_im : (∑ i : Fin g, (m i : ℂ) * u i).im = ∑ i : Fin g, (m i : ℝ) * (u i).im := by
    rw [Complex.im_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : (m i : ℂ) = (((m i : ℝ) : ℂ)) := by simp
    rw [hm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  have hre2 : (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * u i).re =
      -2 * Real.pi * ∑ i : Fin g, (m i : ℝ) * (u i).im := by
    have hcoeff : (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hcoeff, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Complex.I_mul_re, hsum_im]
    ring
  rw [Complex.add_re, hre1, hre2]
  ring

/-- Additive shift formula for `thetaTerm 0 0`. -/
private lemma thetaTerm_zero_add {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ)
    (u h : Fin g → ℂ) (m : Fin g → ℤ) :
    thetaTerm (fun _ => false) (fun _ => false) T (u + h) m =
      thetaTerm (fun _ => false) (fun _ => false) T u m *
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * h i) := by
  unfold thetaTerm
  simp only [halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero, Pi.add_apply]
  rw [← Complex.exp_add]
  congr 1
  have hsum : ∑ i : Fin g, (m i : ℂ) * (u i + h i) =
      (∑ i : Fin g, (m i : ℂ) * u i) + ∑ i : Fin g, (m i : ℂ) * h i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hsum]
  ring

/-- Evenness of `riemannTheta 0 0 T`: `Θ[0;0](-u | iT) = Θ[0;0](u | iT)`. -/
lemma riemannTheta_zero_even {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (u : Fin g → ℂ) :
    riemannTheta (fun _ => false) (fun _ => false) T (-u) =
      riemannTheta (fun _ => false) (fun _ => false) T u := by
  unfold riemannTheta
  rw [← Equiv.tsum_eq (Equiv.neg (Fin g → ℤ))]
  refine tsum_congr fun m => ?_
  unfold thetaTerm
  simp only [Equiv.neg_apply, Pi.neg_apply, Int.cast_neg, halfVal, Bool.false_eq_true, ↓reduceIte,
    Complex.ofReal_zero, add_zero]
  congr 1
  have hq : quadFormC T (fun i => -(m i : ℂ)) = quadFormC T (fun i => (m i : ℂ)) :=
    quadFormC_neg T (fun i => (m i : ℂ))
  have hlin : ∑ i : Fin g, -(m i : ℂ) * -u i = ∑ i : Fin g, (m i : ℂ) * u i :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [hq, hlin]

/-- Symmetric part `(1 / 2) • (M + Mᵀ)` of a real matrix `M`. -/
private def symPart {g : ℕ} (M : Matrix (Fin g) (Fin g) ℝ) : Matrix (Fin g) (Fin g) ℝ :=
  (1 / 2 : ℝ) • (M + Mᵀ)

private lemma symPart_isHermitian {g : ℕ} (M : Matrix (Fin g) (Fin g) ℝ) :
    (symPart M).IsHermitian := by
  ext i j
  simp only [symPart, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.add_apply,
    Matrix.transpose_apply, smul_eq_mul, star_trivial]
  ring

private lemma quadFormC_symPart {g : ℕ} (M : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℂ) :
    quadFormC (symPart M) v = quadFormC M v := by
  unfold quadFormC symPart
  have h1 : ∀ i j : Fin g,
      (((1 / 2 : ℝ) • (M + Mᵀ)) i j : ℂ) * v i * v j =
        (1 / 2 : ℂ) * ((M i j : ℂ) * v i * v j) + (1 / 2 : ℂ) * ((M j i : ℂ) * v i * v j) := by
    intro i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
    push_cast
    ring
  simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hswap : ∑ i : Fin g, ∑ j : Fin g, (M j i : ℂ) * v i * v j =
      ∑ i : Fin g, ∑ j : Fin g, (M i j : ℂ) * v i * v j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hswap]
  ring

private lemma quadFormR_symPart {g : ℕ} (M : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℝ) :
    quadFormR (symPart M) v = quadFormR M v := by
  have h := quadFormC_symPart M (fun i => (v i : ℂ))
  rw [quadFormC_ofReal, quadFormC_ofReal] at h
  exact Complex.ofReal_injective h

private lemma thetaTerm_symPart {g : ℕ} (α β : HalfChar g) (M : Matrix (Fin g) (Fin g) ℝ)
    (u : Fin g → ℂ) (m : Fin g → ℤ) :
    thetaTerm α β (symPart M) u m = thetaTerm α β M u m := by
  unfold thetaTerm
  rw [quadFormC_symPart]

private lemma riemannTheta_symPart {g : ℕ} (α β : HalfChar g) (M : Matrix (Fin g) (Fin g) ℝ)
    (u : Fin g → ℂ) :
    riemannTheta α β (symPart M) u = riemannTheta α β M u := by
  unfold riemannTheta
  exact tsum_congr fun m => thetaTerm_symPart α β M u m

private lemma posDef_symPart_of_coercive {g : ℕ} {M : Matrix (Fin g) (Fin g) ℝ}
    {c : ℝ} (hc : 0 < c) (hcoerc : ∀ v : Fin g → ℝ, c * ∑ i : Fin g, (v i) ^ 2 ≤ quadFormR M v) :
    (symPart M).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨symPart_isHermitian M, fun x hx => ?_⟩
  have hex : ∃ i : Fin g, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  obtain ⟨i₀, hi₀⟩ := hex
  have hsum_pos : 0 < ∑ i : Fin g, (x i) ^ 2 := by
    have hle : (x i₀) ^ 2 ≤ ∑ i : Fin g, (x i) ^ 2 :=
      Finset.single_le_sum (fun i _ => sq_nonneg (x i)) (Finset.mem_univ i₀)
    exact lt_of_lt_of_le (sq_pos_of_ne_zero hi₀) hle
  have hpos : 0 < quadFormR (symPart M) x := by
    rw [quadFormR_symPart]
    exact lt_of_lt_of_le (mul_pos hc hsum_pos) (hcoerc x)
  simpa [star_trivial, quadFormR_eq_dotProduct_mulVec] using hpos

/-!
## Part 2: Entire Complex Analyticity and Differentiability of `riemannTheta 0 0 T` on `ℂ^g`
-/

/-- The linear functional `h ↦ 2 π i ∑_j m_j h_j` on `Fin g → ℂ`. -/
private def thetaLin {g : ℕ} (m : Fin g → ℤ) : (Fin g → ℂ) →L[ℂ] ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I) •
    ∑ i : Fin g, (m i : ℂ) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin g => ℂ) i

private lemma thetaLin_apply {g : ℕ} (m : Fin g → ℤ) (h : Fin g → ℂ) :
    thetaLin m h = 2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * h i := by
  simp only [thetaLin, _root_.smul_apply, _root_.sum_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul]

private lemma norm_thetaLin_le {g : ℕ} (m : Fin g → ℤ) :
    ‖thetaLin m‖ ≤ 2 * Real.pi * ∑ i : Fin g, |(m i : ℝ)| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [thetaLin_apply, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc
    2 * Real.pi * ‖∑ i : Fin g, (m i : ℂ) * h i‖
        ≤ 2 * Real.pi * ∑ i : Fin g, ‖(m i : ℂ) * h i‖ := by
          gcongr
          exact norm_sum_le _ _
    _ ≤ 2 * Real.pi * ∑ i : Fin g, |(m i : ℝ)| * ‖h‖ := by
          gcongr with i
          rw [norm_mul, Complex.norm_intCast]
          exact mul_le_mul_of_nonneg_left (norm_le_pi_norm h i) (abs_nonneg _)
    _ = 2 * Real.pi * (∑ i : Fin g, |(m i : ℝ)|) * ‖h‖ := by
          rw [← Finset.sum_mul]; ring

/-- Individual `m`-th term of the degree-`k` multilinear Taylor coefficient of `Θ[0;0](· | iT)` at `u₀`. -/
private def thetaPowerTerm {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (u₀ : Fin g → ℂ)
    (m : Fin g → ℤ) (k : ℕ) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin g → ℂ) ℂ :=
  (thetaTerm (fun _ => false) (fun _ => false) T u₀ m * ((k.factorial : ℂ)⁻¹)) •
    ((ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap fun _ => thetaLin m)

private lemma thetaPowerTerm_apply_const {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (u₀ : Fin g → ℂ)
    (m : Fin g → ℤ) (k : ℕ) (h : Fin g → ℂ) :
    thetaPowerTerm T u₀ m k (fun _ => h) =
      thetaTerm (fun _ => false) (fun _ => false) T u₀ m * ((thetaLin m h) ^ k / (k.factorial : ℂ)) := by
  simp only [thetaPowerTerm, _root_.smul_apply,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply, smul_eq_mul, List.ofFn_const,
    List.prod_replicate]
  ring

private lemma norm_thetaPowerTerm_le {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (u₀ : Fin g → ℂ)
    (m : Fin g → ℤ) (k : ℕ) :
    ‖thetaPowerTerm T u₀ m k‖ ≤
      ‖thetaTerm (fun _ => false) (fun _ => false) T u₀ m‖ *
        (‖thetaLin m‖ ^ k / (k.factorial : ℝ)) := by
  unfold thetaPowerTerm
  rw [norm_smul, norm_mul, norm_inv, Complex.norm_natCast]
  have hcomp := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ) (fun _ : Fin k => thetaLin m)
  rw [ContinuousMultilinearMap.norm_mkPiAlgebraFin, one_mul, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin] at hcomp
  calc
    ‖thetaTerm (fun _ => false) (fun _ => false) T u₀ m‖ * ((k.factorial : ℝ)⁻¹) *
        ‖(ContinuousMultilinearMap.mkPiAlgebraFin ℂ k ℂ).compContinuousLinearMap
          (fun _ => thetaLin m)‖
        ≤ ‖thetaTerm (fun _ => false) (fun _ => false) T u₀ m‖ * ((k.factorial : ℝ)⁻¹) *
            ‖thetaLin m‖ ^ k := by
          gcongr
    _ = ‖thetaTerm (fun _ => false) (fun _ => false) T u₀ m‖ *
          (‖thetaLin m‖ ^ k / (k.factorial : ℝ)) := by
          ring

/-- Evaluation of a continuous multilinear map at a fixed vector, as a continuous linear map. -/
private def evalMultilinearCLM {g k : ℕ} (v : Fin k → (Fin g → ℂ)) :
    ContinuousMultilinearMap ℂ (fun _ : Fin k => Fin g → ℂ) ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun f => f v
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    (∏ j : Fin k, ‖v j‖)
    (fun f => (f.le_opNorm v).trans_eq (mul_comm _ _))

private lemma summable_thetaPowerTerm_prod {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u₀ : Fin g → ℂ) {R : ℝ} (hR : 0 ≤ R) :
    Summable (fun p : (Fin g → ℤ) × ℕ =>
      ‖thetaTerm (fun _ => false) (fun _ => false) T u₀ p.1‖ *
        ((R * ‖thetaLin p.1‖) ^ p.2 / (p.2.factorial : ℝ))) := by
  obtain ⟨c, hc, hquad⟩ := posDef_exists_lower_bound hT
  have hsum_k : ∀ m : Fin g → ℤ,
      HasSum (fun k : ℕ =>
        ‖thetaTerm (fun _ => false) (fun _ => false) T u₀ m‖ *
          ((R * ‖thetaLin m‖) ^ k / (k.factorial : ℝ)))
        (‖thetaTerm (fun _ => false) (fun _ => false) T u₀ m‖ * Real.exp (R * ‖thetaLin m‖)) := by
    intro m
    have hexp : HasSum (fun k : ℕ => (R * ‖thetaLin m‖) ^ k / (k.factorial : ℝ))
        (Real.exp (R * ‖thetaLin m‖)) := by
      simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (R * ‖thetaLin m‖)
    exact hexp.mul_left _
  rw [summable_prod_of_nonneg (fun p => by positivity)]
  refine ⟨fun m => (hsum_k m).summable, ?_⟩
  have htsum_eq : (fun m : Fin g → ℤ =>
      ∑' k : ℕ, ‖thetaTerm (fun _ => false) (fun _ => false) T u₀ m‖ *
        ((R * ‖thetaLin m‖) ^ k / (k.factorial : ℝ))) =
      fun m : Fin g → ℤ =>
        ‖thetaTerm (fun _ => false) (fun _ => false) T u₀ m‖ * Real.exp (R * ‖thetaLin m‖) :=
    funext fun m => (hsum_k m).tsum_eq
  rw [htsum_eq]
  have hmaj := summable_exp_neg_sq_add_abs (g := g) (mul_pos Real.pi_pos hc)
    (2 * Real.pi * (‖u₀‖ + R))
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) hmaj
  rw [thetaTerm_zero_norm_eq, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : -Real.pi * quadFormR T (fun i => (m i : ℝ)) ≤
      -(Real.pi * c) * ∑ i : Fin g, (m i : ℝ) ^ 2 := by
    have hq := mul_le_mul_of_nonneg_left (hquad (fun i => (m i : ℝ))) Real.pi_pos.le
    linarith
  have h2 : -2 * Real.pi * ∑ i : Fin g, (m i : ℝ) * (u₀ i).im ≤
      2 * Real.pi * ‖u₀‖ * ∑ i : Fin g, |(m i : ℝ)| := by
    have hsum_le : -(∑ i : Fin g, (m i : ℝ) * (u₀ i).im) ≤
        ‖u₀‖ * ∑ i : Fin g, |(m i : ℝ)| := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      have him : |(u₀ i).im| ≤ ‖u₀‖ :=
        le_trans (Complex.abs_im_le_norm (u₀ i)) (norm_le_pi_norm u₀ i)
      calc
        -((m i : ℝ) * (u₀ i).im) ≤ |(m i : ℝ) * (u₀ i).im| := neg_le_abs _
        _ = |(m i : ℝ)| * |(u₀ i).im| := abs_mul _ _
        _ ≤ |(m i : ℝ)| * ‖u₀‖ := mul_le_mul_of_nonneg_left him (abs_nonneg _)
        _ = ‖u₀‖ * |(m i : ℝ)| := mul_comm _ _
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    nlinarith
  have h3 : R * ‖thetaLin m‖ ≤ 2 * Real.pi * R * ∑ i : Fin g, |(m i : ℝ)| := by
    have hL := mul_le_mul_of_nonneg_left (norm_thetaLin_le m) hR
    linarith
  linarith

/-- Globally convergent Taylor power series of `riemannTheta 0 0 T` around any `u₀ : Fin g → ℂ`. -/
theorem hasFPowerSeriesOnBall_riemannTheta_zero {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ}
    (hT : T.PosDef) (u₀ : Fin g → ℂ) :
    HasFPowerSeriesOnBall (riemannTheta (fun _ => false) (fun _ => false) T)
      (fun k => ∑' m : Fin g → ℤ, thetaPowerTerm T u₀ m k) u₀ ⊤ := by
  let p : FormalMultilinearSeries ℂ (Fin g → ℂ) ℂ :=
    fun k => ∑' m : Fin g → ℤ, thetaPowerTerm T u₀ m k
  have hterm_prod : ∀ R : ℝ, 0 ≤ R →
      Summable (fun q : (Fin g → ℤ) × ℕ => ‖thetaPowerTerm T u₀ q.1 q.2‖ * R ^ q.2) := by
    intro R hR
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun q => ?_)
      (summable_thetaPowerTerm_prod hT u₀ hR)
    have hle := norm_thetaPowerTerm_le T u₀ q.1 q.2
    calc
      ‖thetaPowerTerm T u₀ q.1 q.2‖ * R ^ q.2
          ≤ (‖thetaTerm (fun _ => false) (fun _ => false) T u₀ q.1‖ *
              (‖thetaLin q.1‖ ^ q.2 / (q.2.factorial : ℝ))) * R ^ q.2 := by gcongr
      _ = ‖thetaTerm (fun _ => false) (fun _ => false) T u₀ q.1‖ *
            ((R * ‖thetaLin q.1‖) ^ q.2 / (q.2.factorial : ℝ)) := by
          rw [mul_pow]; ring
  have hsum_m_norm : ∀ k : ℕ, Summable (fun m : Fin g → ℤ => ‖thetaPowerTerm T u₀ m k‖) := by
    intro k
    have h1 := (hterm_prod 1 zero_le_one).prod_symm
    have hk := (summable_prod_of_nonneg (fun _ => by positivity)).mp h1 |>.1 k
    simpa using hk
  have hsum_m : ∀ k : ℕ, Summable (fun m : Fin g → ℤ => thetaPowerTerm T u₀ m k) :=
    fun k => (hsum_m_norm k).of_norm
  have hrad : p.radius = ⊤ := by
    refine FormalMultilinearSeries.radius_eq_top_of_summable_norm p fun r => ?_
    have hprod := hterm_prod (r : ℝ) r.coe_nonneg
    have hk_sum : Summable (fun k : ℕ =>
        ∑' m : Fin g → ℤ, ‖thetaPowerTerm T u₀ m k‖ * (r : ℝ) ^ k) :=
      (summable_prod_of_nonneg (fun _ => by positivity)).mp hprod.prod_symm |>.2
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_) hk_sum
    have hnorm : ‖p k‖ ≤ ∑' m : Fin g → ℤ, ‖thetaPowerTerm T u₀ m k‖ :=
      norm_tsum_le_tsum_norm (hsum_m_norm k)
    calc
      ‖p k‖ * (r : ℝ) ^ k ≤ (∑' m : Fin g → ℤ, ‖thetaPowerTerm T u₀ m k‖) * (r : ℝ) ^ k := by
        gcongr
      _ = ∑' m : Fin g → ℤ, ‖thetaPowerTerm T u₀ m k‖ * (r : ℝ) ^ k := tsum_mul_right.symm
  refine ⟨hrad ▸ le_rfl, WithTop.top_pos, fun {h} _ => ?_⟩
  have hprod_eval_norm : Summable (fun q : (Fin g → ℤ) × ℕ =>
      ‖thetaPowerTerm T u₀ q.1 q.2 (fun _ => h)‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun q => ?_)
      (hterm_prod ‖h‖ (norm_nonneg h))
    simpa [Finset.prod_const, Finset.card_univ, Fintype.card_fin] using
      (thetaPowerTerm T u₀ q.1 q.2).le_opNorm (fun _ => h)
  have hprod_eval : Summable (fun q : (Fin g → ℤ) × ℕ =>
      thetaPowerTerm T u₀ q.1 q.2 (fun _ => h)) :=
    hprod_eval_norm.of_norm
  have hp_eval : ∀ k : ℕ, p k (fun _ => h) = ∑' m : Fin g → ℤ, thetaPowerTerm T u₀ m k (fun _ => h) := by
    intro k
    exact (evalMultilinearCLM (fun _ : Fin k => h)).map_tsum (hsum_m k)
  have hp_summable : Summable (fun k : ℕ => p k (fun _ => h)) := by
    have hpair := (summable_prod_of_nonneg (fun _ => norm_nonneg _)).mp hprod_eval_norm.prod_symm
    refine Summable.of_norm_bounded hpair.2 fun k => ?_
    rw [hp_eval k]
    exact norm_tsum_le_tsum_norm (hpair.1 k)
  refine hp_summable.hasSum_iff.mpr ?_
  simp_rw [hp_eval]
  have hcomm : (∑' k : ℕ, ∑' m : Fin g → ℤ, thetaPowerTerm T u₀ m k (fun _ => h)) =
      ∑' m : Fin g → ℤ, ∑' k : ℕ, thetaPowerTerm T u₀ m k (fun _ => h) :=
    hprod_eval.tsum_comm
  rw [hcomm]
  unfold riemannTheta
  refine tsum_congr fun m => ?_
  simp_rw [thetaPowerTerm_apply_const, tsum_mul_left]
  have hexp : ∑' k : ℕ, (thetaLin m h) ^ k / (k.factorial : ℂ) = Complex.exp (thetaLin m h) := by
    have hs := NormedSpace.expSeries_div_hasSum_exp (thetaLin m h)
    simpa [Complex.exp_eq_exp_ℂ] using hs.tsum_eq
  rw [hexp, thetaLin_apply, ← thetaTerm_zero_add]

/-- `riemannTheta 0 0 T` is complex-analytic everywhere on `Fin g → ℂ`. -/
theorem analyticOnNhd_riemannTheta_zero {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef) :
    AnalyticOnNhd ℂ (riemannTheta (fun _ => false) (fun _ => false) T) Set.univ :=
  fun u₀ _ => (hasFPowerSeriesOnBall_riemannTheta_zero hT u₀).analyticAt

/-- `riemannTheta 0 0 T` is complex-differentiable everywhere on `Fin g → ℂ`. -/
theorem differentiable_riemannTheta_zero {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef) :
    Differentiable ℂ (riemannTheta (fun _ => false) (fun _ => false) T) :=
  fun u₀ => (analyticOnNhd_riemannTheta_zero hT u₀ (Set.mem_univ u₀)).differentiableAt

/-!
## Part 3: Exact First and Second Directional Derivatives (`thetaD1`, `thetaD2`)
-/

/-- First directional derivative series of `Θ[0;0](· | iT)` along `w : Fin g → ℂ`. -/
def thetaD1 {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (u w : Fin g → ℂ) : ℂ :=
  ∑' m : Fin g → ℤ,
    (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) *
      thetaTerm (fun _ => false) (fun _ => false) T u m

/-- Second directional derivative series of `Θ[0;0](· | iT)` along `w : Fin g → ℂ`. -/
def thetaD2 {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (u w : Fin g → ℂ) : ℂ :=
  ∑' m : Fin g → ℤ,
    (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) ^ 2 *
      thetaTerm (fun _ => false) (fun _ => false) T u m

/-- Uniform summable majorant for `(2πi m · w)^d * thetaTerm 0 0 T (u + ζ • w) m`
on `Metric.ball (0 : ℂ) R`. -/
private lemma exists_summable_bound_thetaD_slice {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ}
    (hT : T.PosDef) (u w : Fin g → ℂ) (R : ℝ) (d : ℕ) :
    ∃ maj : (Fin g → ℤ) → ℝ, Summable maj ∧
      ∀ ζ ∈ Metric.ball (0 : ℂ) R, ∀ m : Fin g → ℤ,
        ‖(2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) ^ d *
          thetaTerm (fun _ => false) (fun _ => false) T (u + ζ • w) m‖ ≤ maj m := by
  obtain ⟨c, hc, hquad⟩ := posDef_exists_lower_bound hT
  let M : ℝ := (2 * Real.pi * ‖w‖) ^ d * (d.factorial : ℝ)
  let B : ℝ := 2 * Real.pi * (‖u‖ + R * ‖w‖) + 1
  have hsum := (summable_exp_neg_sq_add_abs (g := g) (mul_pos Real.pi_pos hc) B).mul_left M
  refine ⟨fun m => M * Real.exp (-(Real.pi * c) * (∑ i : Fin g, (m i : ℝ) ^ 2) +
    B * (∑ i : Fin g, |(m i : ℝ)|)), hsum, fun ζ hζ m => ?_⟩
  have hζ_le : ‖ζ‖ ≤ R := by
    have : dist ζ 0 < R := Metric.mem_ball.mp hζ
    rw [dist_zero_right] at this
    exact this.le
  have hpre : ‖(2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) ^ d‖ ≤
      M * Real.exp (∑ i : Fin g, |(m i : ℝ)|) := by
    rw [norm_pow, ← thetaLin_apply]
    have hL : ‖thetaLin m w‖ ≤ (2 * Real.pi * ‖w‖) * ∑ i : Fin g, |(m i : ℝ)| := by
      calc
        ‖thetaLin m w‖ ≤ ‖thetaLin m‖ * ‖w‖ := (thetaLin m).le_opNorm w
        _ ≤ (2 * Real.pi * ∑ i : Fin g, |(m i : ℝ)|) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (norm_thetaLin_le m) (norm_nonneg w)
        _ = (2 * Real.pi * ‖w‖) * ∑ i : Fin g, |(m i : ℝ)| := by ring
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hL d
    rw [mul_pow] at hpow
    have hsum_nn : 0 ≤ ∑ i : Fin g, |(m i : ℝ)| :=
      Finset.sum_nonneg (s := (Finset.univ : Finset (Fin g))) fun i _ => abs_nonneg (m i : ℝ)
    have hfac := pow_le_factorial_mul_exp hsum_nn d
    calc
      ‖thetaLin m w‖ ^ d ≤ (2 * Real.pi * ‖w‖) ^ d * (∑ i : Fin g, |(m i : ℝ)|) ^ d := hpow
      _ ≤ (2 * Real.pi * ‖w‖) ^ d * ((d.factorial : ℝ) * Real.exp (∑ i : Fin g, |(m i : ℝ)|)) := by
        gcongr
      _ = M * Real.exp (∑ i : Fin g, |(m i : ℝ)|) := by simp only [M]; ring
  have hterm : ‖thetaTerm (fun _ => false) (fun _ => false) T (u + ζ • w) m‖ ≤
      Real.exp (-(Real.pi * c) * (∑ i : Fin g, (m i : ℝ) ^ 2) +
        2 * Real.pi * (‖u‖ + R * ‖w‖) * (∑ i : Fin g, |(m i : ℝ)|)) := by
    rw [thetaTerm_zero_norm_eq]
    apply Real.exp_le_exp.mpr
    have h1 : -Real.pi * quadFormR T (fun i => (m i : ℝ)) ≤
        -(Real.pi * c) * ∑ i : Fin g, (m i : ℝ) ^ 2 := by
      have hq := mul_le_mul_of_nonneg_left (hquad (fun i => (m i : ℝ))) Real.pi_pos.le
      linarith
    have huζ : ‖u + ζ • w‖ ≤ ‖u‖ + R * ‖w‖ := by
      calc
        ‖u + ζ • w‖ ≤ ‖u‖ + ‖ζ • w‖ := norm_add_le _ _
        _ = ‖u‖ + ‖ζ‖ * ‖w‖ := by rw [norm_smul]
        _ ≤ ‖u‖ + R * ‖w‖ := by gcongr
    have h2 : -2 * Real.pi * ∑ i : Fin g, (m i : ℝ) * ((u + ζ • w) i).im ≤
        2 * Real.pi * (‖u‖ + R * ‖w‖) * ∑ i : Fin g, |(m i : ℝ)| := by
      have hsum_le : -(∑ i : Fin g, (m i : ℝ) * ((u + ζ • w) i).im) ≤
          (‖u‖ + R * ‖w‖) * ∑ i : Fin g, |(m i : ℝ)| := by
        rw [← Finset.sum_neg_distrib, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        have him : |((u + ζ • w) i).im| ≤ ‖u‖ + R * ‖w‖ :=
          le_trans (Complex.abs_im_le_norm _) (le_trans (norm_le_pi_norm _ i) huζ)
        calc
          -((m i : ℝ) * ((u + ζ • w) i).im) ≤ |(m i : ℝ) * ((u + ζ • w) i).im| := neg_le_abs _
          _ = |(m i : ℝ)| * |((u + ζ • w) i).im| := abs_mul _ _
          _ ≤ |(m i : ℝ)| * (‖u‖ + R * ‖w‖) := mul_le_mul_of_nonneg_left him (abs_nonneg _)
          _ = (‖u‖ + R * ‖w‖) * |(m i : ℝ)| := mul_comm _ _
      have hpi : 0 ≤ 2 * Real.pi := by positivity
      nlinarith
    linarith
  rw [norm_mul]
  calc
    ‖(2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) ^ d‖ *
        ‖thetaTerm (fun _ => false) (fun _ => false) T (u + ζ • w) m‖
        ≤ (M * Real.exp (∑ i : Fin g, |(m i : ℝ)|)) *
            Real.exp (-(Real.pi * c) * (∑ i : Fin g, (m i : ℝ) ^ 2) +
              2 * Real.pi * (‖u‖ + R * ‖w‖) * (∑ i : Fin g, |(m i : ℝ)|)) :=
          mul_le_mul hpre hterm (norm_nonneg _) (by positivity)
    _ = M * Real.exp (-(Real.pi * c) * (∑ i : Fin g, (m i : ℝ) ^ 2) +
          B * (∑ i : Fin g, |(m i : ℝ)|)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2
          simp only [B]
          ring

theorem summable_thetaD1 {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u w : Fin g → ℂ) :
    Summable (fun m : Fin g → ℤ =>
      (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) *
        thetaTerm (fun _ => false) (fun _ => false) T u m) := by
  obtain ⟨maj, hsum, hbound⟩ := exists_summable_bound_thetaD_slice hT u w 1 1
  refine Summable.of_norm_bounded hsum fun m => ?_
  simpa using hbound 0 (Metric.mem_ball_self zero_lt_one) m

theorem summable_thetaD2 {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u w : Fin g → ℂ) :
    Summable (fun m : Fin g → ℤ =>
      (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) ^ 2 *
        thetaTerm (fun _ => false) (fun _ => false) T u m) := by
  obtain ⟨maj, hsum, hbound⟩ := exists_summable_bound_thetaD_slice hT u w 1 2
  refine Summable.of_norm_bounded hsum fun m => ?_
  simpa using hbound 0 (Metric.mem_ball_self zero_lt_one) m

private lemma hasDerivAt_thetaTerm_slice {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ)
    (u w : Fin g → ℂ) (m : Fin g → ℤ) (z : ℂ) :
    HasDerivAt (fun ζ : ℂ => thetaTerm (fun _ => false) (fun _ => false) T (u + ζ • w) m)
      ((2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) *
        thetaTerm (fun _ => false) (fun _ => false) T (u + z • w) m) z := by
  have hfun : (fun ζ : ℂ => thetaTerm (fun _ => false) (fun _ => false) T (u + ζ • w) m) =
      fun ζ : ℂ => thetaTerm (fun _ => false) (fun _ => false) T u m *
        Complex.exp (ζ * (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i)) := by
    funext ζ
    rw [thetaTerm_zero_add]
    congr 2
    simp only [Pi.smul_apply, smul_eq_mul]
    have hsum : ∑ i : Fin g, (m i : ℂ) * (ζ * w i) = ζ * ∑ i : Fin g, (m i : ℂ) * w i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hsum]
    ring
  rw [hfun]
  set L : ℂ := 2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i
  have hlin : HasDerivAt (fun ζ : ℂ => ζ * L) L z := by
    simpa using (hasDerivAt_id z).mul_const L
  have hexp : HasDerivAt (fun ζ : ℂ => Complex.exp (ζ * L)) (Complex.exp (z * L) * L) z :=
    hlin.cexp
  have hmul := hexp.const_mul (thetaTerm (fun _ => false) (fun _ => false) T u m)
  refine hmul.congr_deriv ?_
  have hterm_z : thetaTerm (fun _ => false) (fun _ => false) T (u + z • w) m =
      thetaTerm (fun _ => false) (fun _ => false) T u m * Complex.exp (z * L) := by
    have := congrFun hfun z
    simpa [L] using this
  rw [hterm_z]
  ring

/-- Exact first directional derivative of `ζ ↦ Θ[0;0](u + ζ w | iT)`. -/
theorem hasDerivAt_riemannTheta_zero_line {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u w : Fin g → ℂ) (z : ℂ) :
    HasDerivAt (fun ζ : ℂ => riemannTheta (fun _ => false) (fun _ => false) T (u + ζ • w))
      (thetaD1 T (u + z • w) w) z := by
  let R : ℝ := ‖z‖ + 1
  have hzU : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  obtain ⟨maj, hsum, hbound⟩ := exists_summable_bound_thetaD_slice hT u w R 0
  have hdiff_term : ∀ m : Fin g → ℤ,
      DifferentiableOn ℂ (fun ζ : ℂ => thetaTerm (fun _ => false) (fun _ => false) T (u + ζ • w) m)
        (Metric.ball 0 R) :=
    fun m ζ _ => (hasDerivAt_thetaTerm_slice T u w m ζ).differentiableAt.differentiableWithinAt
  have hbound' : ∀ (m : Fin g → ℤ) (ζ : ℂ), ζ ∈ Metric.ball (0 : ℂ) R →
      ‖thetaTerm (fun _ => false) (fun _ => false) T (u + ζ • w) m‖ ≤ maj m := by
    intro m ζ hζ
    simpa using hbound ζ hζ m
  have hdiffOn := Complex.differentiableOn_tsum_of_summable_norm hsum hdiff_term Metric.isOpen_ball hbound'
  have hhasSum := Complex.hasSum_deriv_of_summable_norm hsum hdiff_term Metric.isOpen_ball hbound' hzU
  have hderiv_eq : deriv (fun ζ : ℂ => ∑' m : Fin g → ℤ,
      thetaTerm (fun _ => false) (fun _ => false) T (u + ζ • w) m) z =
      thetaD1 T (u + z • w) w := by
    rw [← hhasSum.tsum_eq]
    unfold thetaD1
    refine tsum_congr fun m => (hasDerivAt_thetaTerm_slice T u w m z).deriv
  unfold riemannTheta
  rw [← hderiv_eq]
  exact (hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hzU)).hasDerivAt

/-- Exact second directional derivative: derivative of `ζ ↦ thetaD1 T (u + ζ w) w`. -/
theorem hasDerivAt_thetaD1_line {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u w : Fin g → ℂ) (z : ℂ) :
    HasDerivAt (fun ζ : ℂ => thetaD1 T (u + ζ • w) w)
      (thetaD2 T (u + z • w) w) z := by
  let R : ℝ := ‖z‖ + 1
  have hzU : z ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    linarith
  obtain ⟨maj, hsum, hbound⟩ := exists_summable_bound_thetaD_slice hT u w R 1
  have hterm_deriv : ∀ (m : Fin g → ℤ) (ζ : ℂ),
      HasDerivAt
        (fun ξ : ℂ => (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) *
          thetaTerm (fun _ => false) (fun _ => false) T (u + ξ • w) m)
        ((2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) ^ 2 *
          thetaTerm (fun _ => false) (fun _ => false) T (u + ζ • w) m) ζ := by
    intro m ζ
    exact ((hasDerivAt_thetaTerm_slice T u w m ζ).const_mul _).congr_deriv (by ring)
  have hdiff_term : ∀ m : Fin g → ℤ,
      DifferentiableOn ℂ
        (fun ξ : ℂ => (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) *
          thetaTerm (fun _ => false) (fun _ => false) T (u + ξ • w) m)
        (Metric.ball 0 R) :=
    fun m ζ _ => (hterm_deriv m ζ).differentiableAt.differentiableWithinAt
  have hbound' : ∀ (m : Fin g → ℤ) (ζ : ℂ), ζ ∈ Metric.ball (0 : ℂ) R →
      ‖(2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) *
        thetaTerm (fun _ => false) (fun _ => false) T (u + ζ • w) m‖ ≤ maj m := by
    intro m ζ hζ
    simpa using hbound ζ hζ m
  have hdiffOn := Complex.differentiableOn_tsum_of_summable_norm hsum hdiff_term Metric.isOpen_ball hbound'
  have hhasSum := Complex.hasSum_deriv_of_summable_norm hsum hdiff_term Metric.isOpen_ball hbound' hzU
  have hderiv_eq : deriv (fun ζ : ℂ => ∑' m : Fin g → ℤ,
      (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * w i) *
        thetaTerm (fun _ => false) (fun _ => false) T (u + ζ • w) m) z =
      thetaD2 T (u + z • w) w := by
    rw [← hhasSum.tsum_eq]
    unfold thetaD2
    refine tsum_congr fun m => (hterm_deriv m z).deriv
  unfold thetaD1
  rw [← hderiv_eq]
  exact (hdiffOn.differentiableAt (Metric.isOpen_ball.mem_nhds hzU)).hasDerivAt

theorem deriv_riemannTheta_zero_line {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u w : Fin g → ℂ) :
    deriv (fun ζ : ℂ => riemannTheta (fun _ => false) (fun _ => false) T (u + ζ • w)) 0 =
      thetaD1 T u w := by
  simpa using (hasDerivAt_riemannTheta_zero_line hT u w 0).deriv

theorem deriv_deriv_riemannTheta_zero_line {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u w : Fin g → ℂ) :
    deriv (deriv (fun ζ : ℂ => riemannTheta (fun _ => false) (fun _ => false) T (u + ζ • w))) 0 =
      thetaD2 T u w := by
  have hfun : deriv (fun ζ : ℂ => riemannTheta (fun _ => false) (fun _ => false) T (u + ζ • w)) =
      fun ζ : ℂ => thetaD1 T (u + ζ • w) w :=
    funext fun ζ => (hasDerivAt_riemannTheta_zero_line hT u w ζ).deriv
  rw [hfun]
  simpa using (hasDerivAt_thetaD1_line hT u w 0).deriv

theorem fderiv_riemannTheta_zero_apply {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u w : Fin g → ℂ) :
    fderiv ℂ (riemannTheta (fun _ => false) (fun _ => false) T) u w = thetaD1 T u w := by
  have hline : HasDerivAt (fun ζ : ℂ => u + ζ • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add u
  have hF : HasFDerivAt (riemannTheta (fun _ => false) (fun _ => false) T)
      (fderiv ℂ (riemannTheta (fun _ => false) (fun _ => false) T) u) (u + (0 : ℂ) • w) := by
    simpa using (differentiable_riemannTheta_zero hT u).hasFDerivAt
  have hcomp := hF.comp_hasDerivAt (0 : ℂ) hline
  have h1 := hasDerivAt_riemannTheta_zero_line hT u w 0
  simpa using hcomp.unique h1

/-- First and second derivatives of the real theta log-slice `s ↦ Real.log (Θ(e + s • w)).re`. -/
private lemma hasDerivAt_theta_log_real_slice {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (e w : Fin g → ℝ) :
    let ψ : ℝ → ℝ := fun s =>
      Real.log (riemannTheta (fun _ => false) (fun _ => false) T
        (fun k => ((e + s • w) k : ℂ))).re
    (∀ s : ℝ, HasDerivAt ψ
      ((thetaD1 T (fun k => ((e + s • w) k : ℂ)) (fun k => (w k : ℂ))).re /
        (riemannTheta (fun _ => false) (fun _ => false) T (fun k => ((e + s • w) k : ℂ))).re) s) ∧
    HasDerivAt (deriv ψ)
      (((thetaD2 T (fun k => (e k : ℂ)) (fun k => (w k : ℂ))).re *
          (riemannTheta (fun _ => false) (fun _ => false) T (fun k => (e k : ℂ))).re -
        ((thetaD1 T (fun k => (e k : ℂ)) (fun k => (w k : ℂ))).re) ^ 2) /
      ((riemannTheta (fun _ => false) (fun _ => false) T (fun k => (e k : ℂ))).re) ^ 2) 0 := by
  dsimp only
  let eC : Fin g → ℂ := fun k => (e k : ℂ)
  let wC : Fin g → ℂ := fun k => (w k : ℂ)
  have harg : ∀ s : ℝ, (fun k : Fin g => ((e + s • w) k : ℂ)) = eC + (s : ℂ) • wC := by
    intro s; ext k; simp [eC, wC]
  let φ : ℝ → ℝ := fun s =>
    (riemannTheta (fun _ => false) (fun _ => false) T (eC + (s : ℂ) • wC)).re
  let φ₁ : ℝ → ℝ := fun s => (thetaD1 T (eC + (s : ℂ) • wC) wC).re
  have hφ_deriv : ∀ s : ℝ, HasDerivAt φ (φ₁ s) s := by
    intro s
    have hC := (hasDerivAt_riemannTheta_zero_line hT eC wC (s : ℂ)).comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hC
  have hφ₁_deriv : ∀ s : ℝ, HasDerivAt φ₁ (thetaD2 T (eC + (s : ℂ) • wC) wC).re s := by
    intro s
    have hC := (hasDerivAt_thetaD1_line hT eC wC (s : ℂ)).comp_ofReal
    exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hC
  have hφ_pos : ∀ s : ℝ, 0 < φ s := fun s => by
    dsimp only [φ]
    rw [← harg s]
    exact riemannTheta_zero_re_pos hT (e + s • w)
  have hlog_deriv : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Real.log (φ t)) (φ₁ s / φ s) s :=
    fun s => (hφ_deriv s).log (hφ_pos s).ne'
  have hfun_eq : (fun s : ℝ =>
      Real.log (riemannTheta (fun _ => false) (fun _ => false) T
        (fun k => ((e + s • w) k : ℂ))).re) = fun s => Real.log (φ s) := by
    funext s; simp only [φ, ← harg s]
  refine ⟨fun s => ?_, ?_⟩
  · rw [hfun_eq]
    simpa only [φ, φ₁, ← harg s] using hlog_deriv s
  · rw [hfun_eq]
    have hd1 : deriv (fun s : ℝ => Real.log (φ s)) = fun s => φ₁ s / φ s :=
      funext fun s => (hlog_deriv s).deriv
    rw [hd1]
    have hd2 := (hφ₁_deriv 0).fun_div (hφ_deriv 0) (hφ_pos 0).ne'
    simpa only [φ, φ₁, Complex.ofReal_zero, zero_smul, add_zero, sq] using hd2

/-- Exact closed-form formula for the real-slice theta log-Hessian in terms of
`Θ[0;0]`, `thetaD1`, and `thetaD2`. -/
theorem theta_log_hessian_eq_thetaD {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (e w : Fin g → ℝ) :
    deriv (deriv (fun s : ℝ =>
      Real.log (riemannTheta (fun _ => false) (fun _ => false) T
        (fun k => ((e + s • w) k : ℂ))).re)) 0 =
    ((thetaD2 T (fun k => (e k : ℂ)) (fun k => (w k : ℂ))).re *
        (riemannTheta (fun _ => false) (fun _ => false) T (fun k => (e k : ℂ))).re -
      ((thetaD1 T (fun k => (e k : ℂ)) (fun k => (w k : ℂ))).re) ^ 2) /
    ((riemannTheta (fun _ => false) (fun _ => false) T (fun k => (e k : ℂ))).re) ^ 2 :=
  (hasDerivAt_theta_log_real_slice hT e w).2.deriv

/-!
## Part 4: Complex Second-Order Chain Rule for `log(Θ(e + u ε)/Θ(e))` along Odd Curves
-/

/-- Restriction of scalars `((Fin g → ℂ) →L[ℂ] ℂ) →L[ℝ] ((Fin g → ℂ) →L[ℝ] ℂ)` as an `ℝ`-CLM. -/
private def restrictScalarsCLM (g : ℕ) :
    ((Fin g → ℂ) →L[ℂ] ℂ) →L[ℝ] ((Fin g → ℂ) →L[ℝ] ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun L => L.restrictScalars ℝ
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
    1
    (fun L => by
      change ‖L.restrictScalars ℝ‖ ≤ 1 * ‖L‖
      simp)

/-- General second-order chain rule for a `ℂ`-analytic function `Φ : (Fin g → ℂ) → ℂ` composed
with a curve `γ : ℝ → Fin g → ℂ` satisfying `γ 0 = p`, `γ'(0) = v`, `γ''(0) = 0`. -/
private lemma hasDerivAt_second_analytic_comp_curve {g : ℕ} {Φ : (Fin g → ℂ) → ℂ}
    {p v : Fin g → ℂ} (hΦ : AnalyticAt ℂ Φ p)
    {γ : ℝ → Fin g → ℂ}
    (hγ_diff : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ ε)
    (hγ0 : γ 0 = p)
    (hγ' : HasDerivAt γ v 0)
    (hγ'' : HasDerivAt (deriv γ) 0 0) :
    (∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ (Φ ∘ γ) ε) ∧
    HasDerivAt (Φ ∘ γ) (fderiv ℂ Φ p v) 0 ∧
    HasDerivAt (deriv (Φ ∘ γ)) ((fderiv ℂ (fderiv ℂ Φ) p v) v) 0 := by
  have hΦ_ev_an : ∀ᶠ x in 𝓝 p, AnalyticAt ℂ Φ x := hΦ.eventually_analyticAt
  have hγ_cont : ContinuousAt γ 0 := hγ'.continuousAt
  have hΦ_ev_comp : ∀ᶠ ε in 𝓝 (0 : ℝ), AnalyticAt ℂ Φ (γ ε) := by
    have hmem : γ ⁻¹' {x | AnalyticAt ℂ Φ x} ∈ 𝓝 (0 : ℝ) :=
      hγ_cont.preimage_mem_nhds (by rwa [hγ0])
    exact hmem
  have hhas_ev : ∀ᶠ ε in 𝓝 (0 : ℝ),
      HasDerivAt (Φ ∘ γ) (fderiv ℂ Φ (γ ε) (deriv γ ε)) ε := by
    filter_upwards [hΦ_ev_comp, hγ_diff] with ε hΦε hγε
    have hF : HasFDerivAt Φ ((fderiv ℂ Φ (γ ε)).restrictScalars ℝ) (γ ε) :=
      hΦε.differentiableAt.hasFDerivAt.restrictScalars ℝ
    exact hF.comp_hasDerivAt ε hγε.hasDerivAt
  have hdiff_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ (Φ ∘ γ) ε :=
    hhas_ev.mono fun _ h => h.differentiableAt
  have hderiv0 : HasDerivAt (Φ ∘ γ) (fderiv ℂ Φ p v) 0 := by
    have hF : HasFDerivAt Φ ((fderiv ℂ Φ p).restrictScalars ℝ) (γ 0) := by
      rw [hγ0]
      exact hΦ.differentiableAt.hasFDerivAt.restrictScalars ℝ
    exact hF.comp_hasDerivAt (0 : ℝ) hγ'
  have hderiv_ev : deriv (Φ ∘ γ) =ᶠ[𝓝 (0 : ℝ)] fun ε => fderiv ℂ Φ (γ ε) (deriv γ ε) :=
    hhas_ev.mono fun _ h => h.deriv
  have hL_diff : DifferentiableAt ℂ (fderiv ℂ Φ) p := hΦ.fderiv.differentiableAt
  have hL_has : HasDerivAt (fun ε => fderiv ℂ Φ (γ ε)) (fderiv ℂ (fderiv ℂ Φ) p v) 0 := by
    have hF : HasFDerivAt (fderiv ℂ Φ) ((fderiv ℂ (fderiv ℂ Φ) p).restrictScalars ℝ) (γ 0) := by
      rw [hγ0]
      exact hL_diff.hasFDerivAt.restrictScalars ℝ
    exact hF.comp_hasDerivAt (0 : ℝ) hγ'
  have hL_R : HasDerivAt (fun ε => (fderiv ℂ Φ (γ ε)).restrictScalars ℝ)
      ((fderiv ℂ (fderiv ℂ Φ) p v).restrictScalars ℝ) 0 :=
    (restrictScalarsCLM g).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hL_has
  have happly : HasDerivAt (fun ε => (fderiv ℂ Φ (γ ε)).restrictScalars ℝ (deriv γ ε))
      ((fderiv ℂ (fderiv ℂ Φ) p v).restrictScalars ℝ (deriv γ 0) +
        (fderiv ℂ Φ (γ 0)).restrictScalars ℝ 0) 0 :=
    hL_R.clm_apply hγ''
  have happly' : HasDerivAt (fun ε => fderiv ℂ Φ (γ ε) (deriv γ ε))
      ((fderiv ℂ (fderiv ℂ Φ) p v) v) 0 := by
    simpa [hγ0, hγ'.deriv] using happly
  exact ⟨hdiff_ev, hderiv0, happly'.congr_of_eventuallyEq hderiv_ev⟩

/-- **Critical Complex Chain-Rule Theorem (`hasDerivAt_second_log_theta_comp_odd`)**:
for any `T ≻ 0`, `e_vec, w_vec : Fin g → ℝ`, and any curve `u : ℝ → Fin g → ℂ` with
`u(0) = 0`, `u'(0) = w_vec`, `u''(0) = 0`, the subtracted function
`ε ↦ log(Θ[0;0](e + u(ε))/Θ[0;0](e)) - c₁ ε` has zero first derivative and exact second
derivative equal to the real-slice theta log-Hessian at `0`. -/
theorem hasDerivAt_second_log_theta_comp_odd
    {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (e_vec w_vec : Fin g → ℝ)
    {u : ℝ → Fin g → ℂ}
    (hu_diff : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ u ε)
    (_hu_odd : ∀ᶠ ε in 𝓝 (0 : ℝ), u (-ε) = -u ε)
    (hu0 : u 0 = 0)
    (hu' : HasDerivAt u (fun k => (w_vec k : ℂ)) 0)
    (hu'' : HasDerivAt (deriv u) 0 0) :
    let f : ℝ → ℂ := fun ε =>
      Complex.log (riemannTheta (fun _ => false) (fun _ => false) T
        (fun k => (e_vec k : ℂ) + u ε k) /
        riemannTheta (fun _ => false) (fun _ => false) T (fun k => (e_vec k : ℂ)))
    let c1 : ℂ := deriv f 0
    (∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun ε => f ε - c1 * (ε : ℂ)) ε) ∧
    HasDerivAt (fun ε => f ε - c1 * (ε : ℂ)) 0 0 ∧
    HasDerivAt (deriv (fun ε => f ε - c1 * (ε : ℂ)))
      ((deriv (deriv (fun s : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun k => ((e_vec + s • w_vec) k : ℂ))).re)) 0 : ℝ) : ℂ) 0 := by
  dsimp only
  let eC : Fin g → ℂ := fun k => (e_vec k : ℂ)
  let wC : Fin g → ℂ := fun k => (w_vec k : ℂ)
  let Θ : (Fin g → ℂ) → ℂ := riemannTheta (fun _ => false) (fun _ => false) T
  let Φ : (Fin g → ℂ) → ℂ := fun v => Complex.log (Θ v / Θ eC)
  have hΘe_pos : 0 < (Θ eC).re := riemannTheta_zero_re_pos hT e_vec
  have hΘe_ne : Θ eC ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hΘe_pos; exact lt_irrefl 0 hΘe_pos
  have hΦ_an : AnalyticAt ℂ Φ eC := by
    have hdiv : AnalyticAt ℂ (fun v => Θ v / Θ eC) eC :=
      (analyticOnNhd_riemannTheta_zero hT eC (Set.mem_univ _)).div analyticAt_const hΘe_ne
    refine hdiv.clog ?_
    rw [div_self hΘe_ne]
    exact Or.inl zero_lt_one
  -- Apply the 2nd-order chain rule to `γ(ε) = eC + u ε`
  let γ : ℝ → Fin g → ℂ := fun ε => eC + u ε
  have hγ_diff : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ ε :=
    hu_diff.mono fun ε h => (differentiableAt_const eC).add h
  have hγ0 : γ 0 = eC := by simp [γ, hu0]
  have hγ' : HasDerivAt γ wC 0 := by simpa [γ] using hu'.const_add eC
  have hγ_deriv_eq : deriv γ = deriv u := by
    funext ε; exact deriv_const_add eC
  have hγ'' : HasDerivAt (deriv γ) 0 0 := by rwa [hγ_deriv_eq]
  obtain ⟨hf_diff, hf_has0, hf_d2⟩ :=
    hasDerivAt_second_analytic_comp_curve hΦ_an hγ_diff hγ0 hγ' hγ''
  -- Apply the same 2nd-order chain rule to the straight real line `γ₀(s) = eC + (s : ℂ) • wC`
  let γ₀ : ℝ → Fin g → ℂ := fun s => eC + (s : ℂ) • wC
  have hγ₀_has : ∀ s : ℝ, HasDerivAt γ₀ wC s := fun s => by
    have h1 : HasDerivAt (fun t : ℝ => (t : ℂ) • wC) ((1 : ℂ) • wC) s :=
      (Complex.ofRealCLM.hasDerivAt (x := s)).smul_const wC
    simpa [γ₀] using h1.const_add eC
  have hγ₀_diff : ∀ᶠ s in 𝓝 (0 : ℝ), DifferentiableAt ℝ γ₀ s :=
    Eventually.of_forall fun s => (hγ₀_has s).differentiableAt
  have hγ₀0 : γ₀ 0 = eC := by simp [γ₀]
  have hγ₀'' : HasDerivAt (deriv γ₀) 0 0 := by
    have hconst : deriv γ₀ = fun _ => wC := funext fun s => (hγ₀_has s).deriv
    rw [hconst]
    exact hasDerivAt_const 0 wC
  obtain ⟨_, _, hf₀_d2⟩ :=
    hasDerivAt_second_analytic_comp_curve hΦ_an hγ₀_diff hγ₀0 (hγ₀_has 0) hγ₀''
  -- On the real line, `(Φ ∘ γ₀) s = ((Real.log (Θ (γ₀ s)).re - Real.log (Θ eC).re : ℝ) : ℂ)`
  have hreal_eq : (Φ ∘ γ₀) = fun s : ℝ =>
      ((Real.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun k => ((e_vec + s • w_vec) k : ℂ))).re -
        Real.log (Θ eC).re : ℝ) : ℂ) := by
    funext s
    have harg : γ₀ s = fun k => ((e_vec + s • w_vec) k : ℂ) := by
      ext k; simp [γ₀, eC, wC]
    simp only [Function.comp_apply, Φ, harg]
    have hs_im := riemannTheta_im_eq_zero_of_real (fun _ => false) (fun _ => false) hT (e_vec + s • w_vec)
    have he_im := riemannTheta_im_eq_zero_of_real (fun _ => false) (fun _ => false) hT e_vec
    have hs_pos : 0 < (Θ (fun k => ((e_vec + s • w_vec) k : ℂ))).re :=
      riemannTheta_zero_re_pos hT (e_vec + s • w_vec)
    have hs_eq : Θ (fun k => ((e_vec + s • w_vec) k : ℂ)) =
        ((Θ (fun k => ((e_vec + s • w_vec) k : ℂ))).re : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using hs_im)
    have he_eq : Θ eC = ((Θ eC).re : ℂ) :=
      Complex.ext rfl (by simpa only [Complex.ofReal_im] using he_im)
    conv_lhs => rw [hs_eq, he_eq]
    rw [← Complex.ofReal_div, ← Complex.ofReal_log (div_pos hs_pos hΘe_pos).le,
      Real.log_div hs_pos.ne' hΘe_pos.ne']
  -- Identify `((fderiv ℂ (fderiv ℂ Φ) eC wC) wC)` with the real log-Hessian cast to `ℂ`
  let ψ : ℝ → ℝ := fun s =>
    Real.log (riemannTheta (fun _ => false) (fun _ => false) T
      (fun k => ((e_vec + s • w_vec) k : ℂ))).re
  obtain ⟨hψ_d1, hψ_d2_raw⟩ := hasDerivAt_theta_log_real_slice hT e_vec w_vec
  have hψ_d2 : HasDerivAt (deriv ψ) (deriv (deriv ψ) 0) 0 := by
    have hd := hψ_d2_raw.deriv
    exact hd ▸ hψ_d2_raw
  have hf₀_real_d2 : HasDerivAt (deriv (Φ ∘ γ₀)) ((deriv (deriv ψ) 0 : ℝ) : ℂ) 0 := by
    have hd1_eq : deriv (Φ ∘ γ₀) = fun s : ℝ => ((deriv ψ s : ℝ) : ℂ) := by
      funext s
      rw [hreal_eq]
      exact (((hψ_d1 s).differentiableAt.hasDerivAt).sub_const (Real.log (Θ eC).re)).ofReal_comp.deriv
    rw [hd1_eq]
    exact hψ_d2.ofReal_comp
  have hval_eq : (fderiv ℂ (fderiv ℂ Φ) eC wC) wC = ((deriv (deriv ψ) 0 : ℝ) : ℂ) :=
    hf₀_d2.unique hf₀_real_d2
  -- Finally subtract the linear term `c1 * (ε : ℂ)`
  let f : ℝ → ℂ := Φ ∘ γ
  let c1 : ℂ := deriv f 0
  have hlin_has : ∀ ε : ℝ, HasDerivAt (fun t : ℝ => c1 * (t : ℂ)) c1 ε := fun ε => by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := ε)).const_mul c1
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [hf_diff] with ε hε
    exact hε.sub (hlin_has ε).differentiableAt
  · have hsub : HasDerivAt (fun ε : ℝ => f ε - c1 * (ε : ℂ)) (fderiv ℂ Φ eC wC - c1) 0 :=
      hf_has0.fun_sub (hlin_has 0)
    have hc1_eq : c1 = fderiv ℂ Φ eC wC := hf_has0.deriv
    have hzero : fderiv ℂ Φ eC wC - c1 = 0 := sub_eq_zero.mpr hc1_eq.symm
    exact hzero ▸ hsub
  · have hd_sub : deriv (fun ε : ℝ => f ε - c1 * (ε : ℂ)) =ᶠ[𝓝 (0 : ℝ)]
        fun ε : ℝ => deriv f ε - c1 := by
      filter_upwards [hf_diff] with ε hε
      exact (hε.hasDerivAt.fun_sub (hlin_has ε)).deriv
    rw [← hval_eq]
    exact (hf_d2.sub_const c1).congr_of_eventuallyEq hd_sub

/-- For an odd curve `u` near `0`, `ε ↦ log(Θ[0;0](u ε)/Θ[0;0](0))` is even near `0` and has
zero first derivative at `0`. -/
theorem deriv_log_theta_zero_comp_odd
    {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    {u : ℝ → Fin g → ℂ}
    (hu_odd : ∀ᶠ ε in 𝓝 (0 : ℝ), u (-ε) = -u ε)
    (hu0 : u 0 = 0)
    (hu_diff0 : DifferentiableAt ℝ u 0) :
    deriv (fun ε : ℝ =>
      Complex.log (riemannTheta (fun _ => false) (fun _ => false) T (u ε) /
        riemannTheta (fun _ => false) (fun _ => false) T 0)) 0 = 0 := by
  let gfun : ℝ → ℂ := fun ε =>
    Complex.log (riemannTheta (fun _ => false) (fun _ => false) T (u ε) /
      riemannTheta (fun _ => false) (fun _ => false) T 0)
  have hΘ0_pos : 0 < (riemannTheta (fun _ => false) (fun _ => false) T 0).re := by
    have h0 : (0 : Fin g → ℂ) = fun k => (((0 : Fin g → ℝ) k : ℂ)) := by ext k; simp
    rw [h0]
    exact riemannTheta_zero_re_pos hT 0
  have hΘ0_ne : riemannTheta (fun _ => false) (fun _ => false) T 0 ≠ 0 := by
    intro h0; rw [h0, Complex.zero_re] at hΘ0_pos; exact lt_irrefl 0 hΘ0_pos
  let Φ₀ : (Fin g → ℂ) → ℂ := fun v =>
    Complex.log (riemannTheta (fun _ => false) (fun _ => false) T v /
      riemannTheta (fun _ => false) (fun _ => false) T 0)
  have hΦ_an : AnalyticAt ℂ Φ₀ 0 := by
    have hdiv : AnalyticAt ℂ (fun v => riemannTheta (fun _ => false) (fun _ => false) T v /
        riemannTheta (fun _ => false) (fun _ => false) T 0) 0 :=
      (analyticOnNhd_riemannTheta_zero hT 0 (Set.mem_univ _)).div analyticAt_const hΘ0_ne
    refine hdiv.clog ?_
    change riemannTheta (fun _ => false) (fun _ => false) T 0 /
        riemannTheta (fun _ => false) (fun _ => false) T 0 ∈ Complex.slitPlane
    rw [div_self hΘ0_ne]
    exact Or.inl zero_lt_one
  have hg_diff0 : DifferentiableAt ℝ gfun 0 := by
    have hF : HasFDerivAt Φ₀ ((fderiv ℂ Φ₀ 0).restrictScalars ℝ) (u 0) := by
      rw [hu0]
      exact hΦ_an.differentiableAt.hasFDerivAt.restrictScalars ℝ
    exact (hF.comp_hasDerivAt (0 : ℝ) hu_diff0.hasDerivAt).differentiableAt
  have heven : (fun ε : ℝ => gfun (-ε)) =ᶠ[𝓝 (0 : ℝ)] gfun := by
    filter_upwards [hu_odd] with ε hε
    simp only [gfun, hε, riemannTheta_zero_even]
  have hneg : HasDerivAt (fun ε : ℝ => gfun (-ε)) (-deriv gfun 0) 0 := by
    have h1 : HasDerivAt gfun (deriv gfun 0) (-(0 : ℝ)) := by simpa using hg_diff0.hasDerivAt
    have h2 : HasDerivAt (fun ε : ℝ => -ε) (-1 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).neg
    have h3 : HasDerivAt (fun ε : ℝ => gfun (-ε)) ((-1 : ℝ) • deriv gfun 0) 0 :=
      h1.scomp (0 : ℝ) h2
    exact h3.congr_deriv (by simp)
  have hneg' : HasDerivAt gfun (-deriv gfun 0) 0 := hneg.congr_of_eventuallyEq heven.symm
  have heq : deriv gfun 0 = -deriv gfun 0 := hg_diff0.hasDerivAt.unique hneg'
  have h2 : (2 : ℂ) * deriv gfun 0 = 0 := by linear_combination heq
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- **Corollary (`hasDerivAt_second_log_theta_ratio_comp_odd`)**:
second-order expansion of the difference `log(Θ(e + u ε)/Θ(e)) - log(Θ(u ε)/Θ(0))`
along an odd curve `u` with `u(0) = 0`, `u'(0) = w_vec`, `u''(0) = 0`. -/
theorem hasDerivAt_second_log_theta_ratio_comp_odd
    {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (e_vec w_vec : Fin g → ℝ)
    {u : ℝ → Fin g → ℂ}
    (hu_diff : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ u ε)
    (hu_odd : ∀ᶠ ε in 𝓝 (0 : ℝ), u (-ε) = -u ε)
    (hu0 : u 0 = 0)
    (hu' : HasDerivAt u (fun k => (w_vec k : ℂ)) 0)
    (hu'' : HasDerivAt (deriv u) 0 0) :
    let f : ℝ → ℂ := fun ε =>
      Complex.log (riemannTheta (fun _ => false) (fun _ => false) T
        (fun k => (e_vec k : ℂ) + u ε k) /
        riemannTheta (fun _ => false) (fun _ => false) T (fun k => (e_vec k : ℂ))) -
      Complex.log (riemannTheta (fun _ => false) (fun _ => false) T (u ε) /
        riemannTheta (fun _ => false) (fun _ => false) T 0)
    let c1 : ℂ := deriv f 0
    (∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun ε => f ε - c1 * (ε : ℂ)) ε) ∧
    HasDerivAt (fun ε => f ε - c1 * (ε : ℂ)) 0 0 ∧
    HasDerivAt (deriv (fun ε => f ε - c1 * (ε : ℂ)))
      ((deriv (deriv (fun s : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun k => ((e_vec + s • w_vec) k : ℂ))).re)) 0 -
        deriv (deriv (fun s : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun k => ((0 + s • w_vec) k : ℂ))).re)) 0 : ℝ) : ℂ) 0 := by
  dsimp only
  let fe : ℝ → ℂ := fun ε =>
    Complex.log (riemannTheta (fun _ => false) (fun _ => false) T
      (fun k => (e_vec k : ℂ) + u ε k) /
      riemannTheta (fun _ => false) (fun _ => false) T (fun k => (e_vec k : ℂ)))
  let f0 : ℝ → ℂ := fun ε =>
    Complex.log (riemannTheta (fun _ => false) (fun _ => false) T (u ε) /
      riemannTheta (fun _ => false) (fun _ => false) T 0)
  have he := hasDerivAt_second_log_theta_comp_odd hT e_vec w_vec hu_diff hu_odd hu0 hu' hu''
  have h0_raw := hasDerivAt_second_log_theta_comp_odd hT 0 w_vec hu_diff hu_odd hu0 hu' hu''
  dsimp only at he h0_raw
  have h0_eq : ∀ ε : ℝ, (fun k : Fin g => (((0 : Fin g → ℝ) k : ℂ) + u ε k)) = u ε := by
    intro ε; ext k; simp
  have h0_arg : (fun k : Fin g => (((0 : Fin g → ℝ) k : ℂ))) = (0 : Fin g → ℂ) := by
    ext k; simp
  have h0_d1 : deriv f0 0 = 0 := deriv_log_theta_zero_comp_odd hT hu_odd hu0 hu'.differentiableAt
  simp_rw [h0_eq, h0_arg] at h0_raw
  change (∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun ε => f0 ε - deriv f0 0 * (ε : ℂ)) ε) ∧
      HasDerivAt (fun ε => f0 ε - deriv f0 0 * (ε : ℂ)) 0 0 ∧
      HasDerivAt (deriv (fun ε => f0 ε - deriv f0 0 * (ε : ℂ))) _ 0 at h0_raw
  rw [h0_d1] at h0_raw
  simp only [zero_mul, sub_zero] at h0_raw
  obtain ⟨he_diff, he_d1, he_d2⟩ := he
  obtain ⟨h0_diff, h0_d1_has, h0_d2⟩ := h0_raw
  let ce : ℂ := deriv fe 0
  have hlin : ∀ ε : ℝ, HasDerivAt (fun t : ℝ => ce * (t : ℂ)) ce ε := fun ε => by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := ε)).const_mul ce
  have hfe_has0 : HasDerivAt fe ce 0 := by
    have hadd := he_d1.fun_add (hlin 0)
    have hfun : (fun ε : ℝ => fe ε - ce * (ε : ℂ) + ce * (ε : ℂ)) = fe := by
      funext ε; ring
    rw [hfun, zero_add] at hadd
    exact hadd
  have hf_has0 : HasDerivAt (fun ε => fe ε - f0 ε) ce 0 := by
    simpa using hfe_has0.fun_sub h0_d1_has
  have hc1_eq : deriv (fun ε => fe ε - f0 ε) 0 = ce := hf_has0.deriv
  have hsplit : (fun ε : ℝ => (fe ε - f0 ε) - deriv (fun ε => fe ε - f0 ε) 0 * (ε : ℂ)) =
      fun ε : ℝ => (fe ε - ce * (ε : ℂ)) - f0 ε := by
    funext ε; rw [hc1_eq]; ring
  change (∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ
        (fun ε => (fe ε - f0 ε) - deriv (fun ε => fe ε - f0 ε) 0 * (ε : ℂ)) ε) ∧
      HasDerivAt (fun ε => (fe ε - f0 ε) - deriv (fun ε => fe ε - f0 ε) 0 * (ε : ℂ)) 0 0 ∧
      HasDerivAt (deriv (fun ε => (fe ε - f0 ε) - deriv (fun ε => fe ε - f0 ε) 0 * (ε : ℂ))) _ 0
  rw [hsplit]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [he_diff, h0_diff] with ε hεe hε0
    exact hεe.fun_sub hε0
  · simpa using he_d1.fun_sub h0_d1_has
  · have hd_ev : deriv (fun ε : ℝ => (fe ε - ce * (ε : ℂ)) - f0 ε) =ᶠ[𝓝 (0 : ℝ)]
        fun ε : ℝ => deriv (fun t => fe t - ce * (t : ℂ)) ε - deriv f0 ε := by
      filter_upwards [he_diff, h0_diff] with ε hεe hε0
      exact (hεe.hasDerivAt.fun_sub hε0.hasDerivAt).deriv
    have hsub := he_d2.fun_sub h0_d2
    rw [← Complex.ofReal_sub] at hsub
    exact hsub.congr_of_eventuallyEq hd_ev

/-- Near `ε = 0`, the single logarithm of the theta ratio product agrees with the difference of
logarithms `log(Θ(e + u ε)/Θ(e)) - log(Θ(u ε)/Θ(0))`. -/
theorem eventuallyEq_log_theta_ratio_prod_sub
    {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (e_vec : Fin g → ℝ)
    {u : ℝ → Fin g → ℂ}
    (hu_cont : ContinuousAt u 0) (hu0 : u 0 = 0) :
    (fun ε : ℝ =>
      Complex.log ((riemannTheta (fun _ => false) (fun _ => false) T
          (fun k => (e_vec k : ℂ) + u ε k) /
        riemannTheta (fun _ => false) (fun _ => false) T (fun k => (e_vec k : ℂ))) *
       (riemannTheta (fun _ => false) (fun _ => false) T 0 /
        riemannTheta (fun _ => false) (fun _ => false) T (u ε)))) =ᶠ[𝓝 (0 : ℝ)]
    (fun ε : ℝ =>
      Complex.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun k => (e_vec k : ℂ) + u ε k) /
        riemannTheta (fun _ => false) (fun _ => false) T (fun k => (e_vec k : ℂ))) -
      Complex.log (riemannTheta (fun _ => false) (fun _ => false) T (u ε) /
        riemannTheta (fun _ => false) (fun _ => false) T 0)) := by
  let eC : Fin g → ℂ := fun k => (e_vec k : ℂ)
  let Θ : (Fin g → ℂ) → ℂ := riemannTheta (fun _ => false) (fun _ => false) T
  let A : ℝ → ℂ := fun ε => Θ (fun k => eC k + u ε k) / Θ eC
  let B : ℝ → ℂ := fun ε => Θ (u ε) / Θ 0
  have hΘe_ne : Θ eC ≠ 0 := by
    have hp : 0 < (Θ eC).re := riemannTheta_zero_re_pos hT e_vec
    intro h0; rw [h0, Complex.zero_re] at hp; exact lt_irrefl 0 hp
  have hΘ0_ne : Θ 0 ≠ 0 := by
    have hp : 0 < (Θ 0).re := by
      have h0 : (0 : Fin g → ℂ) = fun k => (((0 : Fin g → ℝ) k : ℂ)) := by ext k; simp
      rw [h0]; exact riemannTheta_zero_re_pos hT 0
    intro h0; rw [h0, Complex.zero_re] at hp; exact lt_irrefl 0 hp
  have hA_cont : ContinuousAt A 0 := by
    have h1 : ContinuousAt (fun ε => eC + u ε) 0 := continuousAt_const.add hu_cont
    exact ((continuous_riemannTheta _ _ hT).continuousAt.comp h1).div_const (Θ eC)
  have hB_cont : ContinuousAt B 0 :=
    ((continuous_riemannTheta _ _ hT).continuousAt.comp hu_cont).div_const (Θ 0)
  have hA0 : A 0 = 1 := by simp [A, hu0, div_self hΘe_ne]
  have hB0 : B 0 = 1 := by simp [B, hu0, div_self hΘ0_ne]
  have hA_re : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (A ε).re :=
    (Complex.continuous_re.continuousAt.comp hA_cont).eventually (Ioi_mem_nhds (by simp [hA0]))
  have hB_re : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < (B ε).re :=
    (Complex.continuous_re.continuousAt.comp hB_cont).eventually (Ioi_mem_nhds (by simp [hB0]))
  filter_upwards [hA_re, hB_re] with ε hAre hBre
  have hA_ne : A ε ≠ 0 := by intro h; rw [h, Complex.zero_re] at hAre; linarith
  have hB_ne : B ε ≠ 0 := by intro h; rw [h, Complex.zero_re] at hBre; linarith
  have hBinv_re : 0 < (B ε)⁻¹.re := by
    rw [Complex.inv_re]
    exact div_pos hBre (Complex.normSq_pos.mpr hB_ne)
  have hargA : |(A ε).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hAre)
  have hargB : |(B ε).arg| < Real.pi / 2 := Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hBre)
  have hargBinv : |(B ε)⁻¹.arg| < Real.pi / 2 :=
    Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hBinv_re)
  have hsum_arg : (A ε).arg + (B ε)⁻¹.arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    rw [Set.mem_Ioc]
    have h1 := abs_lt.mp hargA
    have h2 := abs_lt.mp hargBinv
    constructor <;> linarith
  have hB_arg_ne : (B ε).arg ≠ Real.pi := by
    have h2 := abs_lt.mp hargB
    linarith [Real.pi_pos]
  have hBinv_eq : Θ 0 / Θ (u ε) = (B ε)⁻¹ := by simp [B]
  change Complex.log (A ε * (Θ 0 / Θ (u ε))) = Complex.log (A ε) - Complex.log (B ε)
  rw [hBinv_eq, Complex.log_mul hA_ne (inv_ne_zero hB_ne) hsum_arg, Complex.log_inv (B ε) hB_arg_ne]
  ring

/-!
## Part 5: Local Complexification and Real-Analyticity of the Theta Log-Hessian
-/

/-- Local complexification of a real-analytic scalar function `f : ℝ → ℝ` at `t₀`:
produces `r > 0` and `fC : ℂ → ℂ` holomorphic on `Metric.ball (t₀ : ℂ) r` agreeing with `f`
on real points `|t - t₀| < r`. -/
lemma exists_holomorphic_extension_of_analyticAt {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f t₀) :
    ∃ (r : ℝ) (fC : ℂ → ℂ), 0 < r ∧
      DifferentiableOn ℂ fC (Metric.ball (t₀ : ℂ) r) ∧
      ∀ t : ℝ, |t - t₀| < r → fC (t : ℂ) = (f t : ℂ) := by
  obtain ⟨p, r₀, hp⟩ := hf
  obtain ⟨r₁, hr₁_pos, hr₁_lt⟩ := exists_between hp.r_pos
  have hr₁_top : r₁ ≠ ⊤ := ne_top_of_lt hr₁_lt
  let ρ : ℝ≥0 := r₁.toNNReal
  have hρ_coe : (ρ : ℝ≥0∞) = r₁ := ENNReal.coe_toNNReal hr₁_top
  have hρ_pos : (0 : ℝ) < (ρ : ℝ) := by
    exact_mod_cast (show (0 : ℝ≥0∞) < (ρ : ℝ≥0∞) by rwa [hρ_coe])
  have hρ_lt_rad : (ρ : ℝ≥0∞) < p.radius := (hρ_coe ▸ hr₁_lt).trans_le hp.r_le
  have hsum : Summable (fun n : ℕ => ‖p n‖ * (ρ : ℝ) ^ n) :=
    p.summable_norm_mul_pow hρ_lt_rad
  let c : ℕ → ℝ := fun n => p n (fun _ => 1)
  have hc_le : ∀ n : ℕ, |c n| ≤ ‖p n‖ := fun n => by
    have h := (p n).le_opNorm (fun _ : Fin n => (1 : ℝ))
    simp only [Real.norm_eq_abs, abs_one, Finset.prod_const_one, mul_one] at h
    exact h
  let fC : ℂ → ℂ := fun z => ∑' n : ℕ, (c n : ℂ) * (z - (t₀ : ℂ)) ^ n
  refine ⟨(ρ : ℝ), fC, hρ_pos, ?_, ?_⟩
  · refine Complex.differentiableOn_tsum_of_summable_norm hsum (fun n => ?_)
      Metric.isOpen_ball (fun n z hz => ?_)
    · exact (((differentiableOn_id.sub (differentiableOn_const _)).pow n).const_mul _)
    · have hz_le : ‖z - (t₀ : ℂ)‖ ≤ (ρ : ℝ) := by
        have h := Metric.mem_ball.mp hz
        rw [dist_eq_norm] at h
        exact h.le
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow]
      exact mul_le_mul (hc_le n) (pow_le_pow_left₀ (norm_nonneg _) hz_le n)
        (pow_nonneg (norm_nonneg _) n) (norm_nonneg _)
  · intro t ht
    have hy_mem : (t - t₀) ∈ Metric.eball (0 : ℝ) r₀ := by
      rw [Metric.mem_eball, edist_dist, dist_zero_right, Real.norm_eq_abs]
      have h1 : ENNReal.ofReal |t - t₀| < ENNReal.ofReal (ρ : ℝ) :=
        (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr ht
      have h2 : ENNReal.ofReal (ρ : ℝ) = (ρ : ℝ≥0∞) := ENNReal.ofReal_coe_nnreal
      rw [h2, hρ_coe] at h1
      exact h1.trans hr₁_lt
    have hhas := hp.hasSum hy_mem
    have hterm_eq : ∀ n : ℕ, p n (fun _ : Fin n => t - t₀) = c n * (t - t₀) ^ n := by
      intro n
      have hsmul := (p n).map_smul_univ (fun _ : Fin n => t - t₀) (fun _ : Fin n => (1 : ℝ))
      simp only [smul_eq_mul, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hsmul
      rw [hsmul, mul_comm]
    have hhas' : HasSum (fun n : ℕ => c n * (t - t₀) ^ n) (f t) := by
      simpa [hterm_eq, add_sub_cancel] using hhas
    have hhasC : HasSum (fun n : ℕ => ((c n * (t - t₀) ^ n : ℝ) : ℂ)) (f t : ℂ) :=
      Complex.ofRealCLM.hasSum hhas'
    have hfunC : (fun n : ℕ => ((c n * (t - t₀) ^ n : ℝ) : ℂ)) =
        fun n : ℕ => (c n : ℂ) * ((t : ℂ) - (t₀ : ℂ)) ^ n := by
      funext n; push_cast; rfl
    rw [hfunC] at hhasC
    exact hhasC.tsum_eq

/-- Complex bilinear quadratic form `vᵀ M v` for a complex matrix `M : Matrix (Fin g) (Fin g) ℂ`. -/
private def quadFormComplex {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℂ) : ℂ :=
  ∑ i : Fin g, ∑ j : Fin g, M i j * v i * v j

private lemma quadFormComplex_re_of_real_vec {g : ℕ} (M : Matrix (Fin g) (Fin g) ℂ) (v : Fin g → ℝ) :
    (quadFormComplex M (fun i => (v i : ℂ))).re = quadFormR (Matrix.of fun i j => (M i j).re) v := by
  unfold quadFormComplex quadFormR
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h : M i j * (v i : ℂ) * (v j : ℂ) = M i j * ((v i * v j : ℝ) : ℂ) := by push_cast; ring
  rw [h, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Matrix.of_apply]
  ring

/-- Unified real-analyticity of the `d`-th theta directional derivative real part
`t ↦ (∑' m, (2πi m · w(t))^d * thetaTerm 0 0 (T t) (e(t)) m).re` at `t₀`. -/
private lemma analyticAt_theta_series_re_of_entries {g : ℕ} {t₀ : ℝ}
    {T : ℝ → Matrix (Fin g) (Fin g) ℝ}
    {e_vec w_vec : ℝ → (Fin g → ℝ)}
    (hT_an : ∀ i j : Fin g, AnalyticAt ℝ (fun t => T t i j) t₀)
    (hT_pos : (T t₀).PosDef)
    (he_an : ∀ i : Fin g, AnalyticAt ℝ (fun t => e_vec t i) t₀)
    (hw_an : ∀ i : Fin g, AnalyticAt ℝ (fun t => w_vec t i) t₀)
    (d : ℕ) :
    AnalyticAt ℝ (fun t : ℝ =>
      (∑' m : Fin g → ℤ,
        (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * (w_vec t i : ℂ)) ^ d *
          thetaTerm (fun _ => false) (fun _ => false) (T t) (fun k => (e_vec t k : ℂ)) m).re) t₀ := by
  -- Step 1: Complexify each coordinate of T, e_vec, w_vec
  choose rT TC hrT_pos hTC_diff hTC_eq using
    fun i j => exists_holomorphic_extension_of_analyticAt (hT_an i j)
  choose re eC hre_pos heC_diff heC_eq using
    fun i => exists_holomorphic_extension_of_analyticAt (he_an i)
  choose rw_ wC hrw_pos hwC_diff hwC_eq using
    fun i => exists_holomorphic_extension_of_analyticAt (hw_an i)
  -- Step 2: Obtain coercivity lower bound for T t₀
  obtain ⟨c, hc, hquad⟩ := posDef_exists_lower_bound hT_pos
  -- Step 3: Find a common open disk `Metric.ball (t₀ : ℂ) δ` where all extensions are holomorphic,
  -- `TC` stays close to `T t₀`, and `eC`, `wC` stay bounded.
  let εT : ℝ := c / (2 * (g : ℝ) + 1)
  have hεT_pos : 0 < εT := div_pos hc (by positivity)
  have hTC_near : ∀ i j : Fin g, ∀ᶠ z in 𝓝 (t₀ : ℂ),
      z ∈ Metric.ball (t₀ : ℂ) (rT i j) ∧ ‖TC i j z - (T t₀ i j : ℂ)‖ < εT := by
    intro i j
    have hopen : Metric.ball (t₀ : ℂ) (rT i j) ∈ 𝓝 (t₀ : ℂ) :=
      Metric.ball_mem_nhds _ (hrT_pos i j)
    have hcont : ContinuousAt (TC i j) (t₀ : ℂ) :=
      ((hTC_diff i j).differentiableAt hopen).continuousAt
    have hval : TC i j (t₀ : ℂ) = (T t₀ i j : ℂ) :=
      hTC_eq i j t₀ (by simp [hrT_pos i j])
    have hball : ∀ᶠ z in 𝓝 (t₀ : ℂ), ‖TC i j z - (T t₀ i j : ℂ)‖ < εT := by
      have h := hcont.eventually (Metric.ball_mem_nhds (TC i j (t₀ : ℂ)) hεT_pos)
      filter_upwards [h] with z hz
      rw [hval, dist_eq_norm] at hz
      exact hz
    filter_upwards [hopen, hball] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have heC_near : ∀ i : Fin g, ∀ᶠ z in 𝓝 (t₀ : ℂ),
      z ∈ Metric.ball (t₀ : ℂ) (re i) ∧ ‖eC i z - (e_vec t₀ i : ℂ)‖ < 1 := by
    intro i
    have hopen : Metric.ball (t₀ : ℂ) (re i) ∈ 𝓝 (t₀ : ℂ) :=
      Metric.ball_mem_nhds _ (hre_pos i)
    have hcont : ContinuousAt (eC i) (t₀ : ℂ) :=
      ((heC_diff i).differentiableAt hopen).continuousAt
    have hval : eC i (t₀ : ℂ) = (e_vec t₀ i : ℂ) :=
      heC_eq i t₀ (by simp [hre_pos i])
    have hball : ∀ᶠ z in 𝓝 (t₀ : ℂ), ‖eC i z - (e_vec t₀ i : ℂ)‖ < 1 := by
      have h := hcont.eventually (Metric.ball_mem_nhds (eC i (t₀ : ℂ)) zero_lt_one)
      filter_upwards [h] with z hz
      rw [hval, dist_eq_norm] at hz
      exact hz
    filter_upwards [hopen, hball] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hwC_near : ∀ i : Fin g, ∀ᶠ z in 𝓝 (t₀ : ℂ),
      z ∈ Metric.ball (t₀ : ℂ) (rw_ i) ∧ ‖wC i z - (w_vec t₀ i : ℂ)‖ < 1 := by
    intro i
    have hopen : Metric.ball (t₀ : ℂ) (rw_ i) ∈ 𝓝 (t₀ : ℂ) :=
      Metric.ball_mem_nhds _ (hrw_pos i)
    have hcont : ContinuousAt (wC i) (t₀ : ℂ) :=
      ((hwC_diff i).differentiableAt hopen).continuousAt
    have hval : wC i (t₀ : ℂ) = (w_vec t₀ i : ℂ) :=
      hwC_eq i t₀ (by simp [hrw_pos i])
    have hball : ∀ᶠ z in 𝓝 (t₀ : ℂ), ‖wC i z - (w_vec t₀ i : ℂ)‖ < 1 := by
      have h := hcont.eventually (Metric.ball_mem_nhds (wC i (t₀ : ℂ)) zero_lt_one)
      filter_upwards [h] with z hz
      rw [hval, dist_eq_norm] at hz
      exact hz
    filter_upwards [hopen, hball] with z hz1 hz2
    exact ⟨hz1, hz2⟩
  have hall_near : ∀ᶠ z in 𝓝 (t₀ : ℂ),
      (∀ i j : Fin g, z ∈ Metric.ball (t₀ : ℂ) (rT i j) ∧ ‖TC i j z - (T t₀ i j : ℂ)‖ < εT) ∧
      (∀ i : Fin g, z ∈ Metric.ball (t₀ : ℂ) (re i) ∧ ‖eC i z - (e_vec t₀ i : ℂ)‖ < 1) ∧
      (∀ i : Fin g, z ∈ Metric.ball (t₀ : ℂ) (rw_ i) ∧ ‖wC i z - (w_vec t₀ i : ℂ)‖ < 1) := by
    have h1 : ∀ᶠ z in 𝓝 (t₀ : ℂ), ∀ i j : Fin g,
        z ∈ Metric.ball (t₀ : ℂ) (rT i j) ∧ ‖TC i j z - (T t₀ i j : ℂ)‖ < εT :=
      eventually_all.mpr fun i => eventually_all.mpr fun j => hTC_near i j
    exact h1.and ((eventually_all.mpr heC_near).and (eventually_all.mpr hwC_near))
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.eventually_nhds_iff.mp hall_near
  let U : Set ℂ := Metric.ball (t₀ : ℂ) δ
  -- Step 4: Holomorphic summands on `U` and uniform Gaussian majorant
  let termC : (Fin g → ℤ) → ℂ → ℂ := fun m z =>
    (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * wC i z) ^ d *
      Complex.exp (-(Real.pi : ℂ) * quadFormComplex (Matrix.of fun i j => TC i j z)
          (fun i => (m i : ℂ)) +
        2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * eC i z)
  have hTC_diffU : ∀ i j : Fin g, DifferentiableOn ℂ (TC i j) U := fun i j =>
    (hTC_diff i j).mono fun z hz => (hδ_sub hz).1 i j |>.1
  have heC_diffU : ∀ i : Fin g, DifferentiableOn ℂ (eC i) U := fun i =>
    (heC_diff i).mono fun z hz => (hδ_sub hz).2.1 i |>.1
  have hwC_diffU : ∀ i : Fin g, DifferentiableOn ℂ (wC i) U := fun i =>
    (hwC_diff i).mono fun z hz => (hδ_sub hz).2.2 i |>.1
  have hterm_diffU : ∀ m : Fin g → ℤ, DifferentiableOn ℂ (termC m) U := by
    intro m
    have hpre : DifferentiableOn ℂ
        (fun z => (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * wC i z) ^ d) U := by
      refine (DifferentiableOn.const_mul ?_ _).pow d
      exact DifferentiableOn.fun_sum fun i _ => (hwC_diffU i).const_mul _
    have hq : DifferentiableOn ℂ
        (fun z => quadFormComplex (Matrix.of fun i j => TC i j z) (fun i => (m i : ℂ))) U := by
      unfold quadFormComplex
      exact DifferentiableOn.fun_sum fun i _ => DifferentiableOn.fun_sum fun j _ =>
        ((hTC_diffU i j).mul_const _).mul_const _
    have hlin : DifferentiableOn ℂ (fun z => ∑ i : Fin g, (m i : ℂ) * eC i z) U :=
      DifferentiableOn.fun_sum fun i _ => (heC_diffU i).const_mul _
    have hexp : DifferentiableOn ℂ
        (fun z => Complex.exp (-(Real.pi : ℂ) * quadFormComplex (Matrix.of fun i j => TC i j z)
            (fun i => (m i : ℂ)) +
          2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * eC i z)) U :=
      ((hq.const_mul _).add (hlin.const_mul _)).cexp
    exact hpre.mul hexp
  let Mw : ℝ := ‖w_vec t₀‖ + 1
  let Me : ℝ := ‖e_vec t₀‖ + 1
  let M : ℝ := (2 * Real.pi * Mw) ^ d * (d.factorial : ℝ)
  let B : ℝ := 2 * Real.pi * Me + 1
  have hmaj_sum : Summable (fun m : Fin g → ℤ =>
      M * Real.exp (-(Real.pi * (c / 2)) * (∑ i : Fin g, (m i : ℝ) ^ 2) +
        B * (∑ i : Fin g, |(m i : ℝ)|))) :=
    (summable_exp_neg_sq_add_abs (g := g) (mul_pos Real.pi_pos (half_pos hc)) B).mul_left M
  have hbound : ∀ (m : Fin g → ℤ) (z : ℂ), z ∈ U →
      ‖termC m z‖ ≤ M * Real.exp (-(Real.pi * (c / 2)) * (∑ i : Fin g, (m i : ℝ) ^ 2) +
        B * (∑ i : Fin g, |(m i : ℝ)|)) := by
    intro m z hz
    have hzd := hδ_sub hz
    -- Uniform coercivity of Re(TC z)
    have hcoerc_z : (c / 2) * ∑ i : Fin g, (m i : ℝ) ^ 2 ≤
        (quadFormComplex (Matrix.of fun i j => TC i j z) (fun i => (m i : ℂ))).re := by
      let v : Fin g → ℝ := fun i => (m i : ℝ)
      have hcast : (fun i : Fin g => (m i : ℂ)) = fun i => (v i : ℂ) := by
        ext i; simp [v]
      rw [hcast, quadFormComplex_re_of_real_vec]
      simp only [Matrix.of_apply]
      have hdiff_le : |quadFormR (Matrix.of fun i j => (TC i j z).re) v - quadFormR (T t₀) v| ≤
          (c / 2) * ∑ i : Fin g, (v i) ^ 2 := by
        have hrew : quadFormR (Matrix.of fun i j => (TC i j z).re) v - quadFormR (T t₀) v =
            ∑ i : Fin g, ∑ j : Fin g, ((TC i j z).re - T t₀ i j) * v i * v j := by
          unfold quadFormR
          simp_rw [← Finset.sum_sub_distrib, Matrix.of_apply]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        rw [hrew]
        have h1 : |∑ i : Fin g, ∑ j : Fin g, ((TC i j z).re - T t₀ i j) * v i * v j| ≤
            ∑ i : Fin g, ∑ j : Fin g, εT * (|v i| * |v j|) := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          rw [abs_mul, abs_mul, mul_assoc]
          have hre_diff : |(TC i j z).re - T t₀ i j| ≤ εT := by
            have hlt := (hzd.1 i j).2
            have habs : |(TC i j z - (T t₀ i j : ℂ)).re| ≤ ‖TC i j z - (T t₀ i j : ℂ)‖ :=
              Complex.abs_re_le_norm _
            rw [Complex.sub_re, Complex.ofReal_re] at habs
            exact habs.trans hlt.le
          exact mul_le_mul_of_nonneg_right hre_diff (by positivity)
        have h2 : ∑ i : Fin g, ∑ j : Fin g, |v i| * |v j| ≤ (g : ℝ) * ∑ i : Fin g, (v i) ^ 2 := by
          have hamgm : ∀ i j : Fin g, |v i| * |v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := fun i j => by
            nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
          calc
            ∑ i : Fin g, ∑ j : Fin g, |v i| * |v j|
                ≤ ∑ i : Fin g, ∑ j : Fin g, ((v i) ^ 2 + (v j) ^ 2) / 2 :=
                  Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hamgm i j
            _ = (g : ℝ) * ∑ i : Fin g, (v i) ^ 2 := by
                  simp_rw [← Finset.sum_div]
                  simp only [Finset.sum_add_distrib, Finset.sum_const,
                    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
                  ring
        have h3 : εT * ((g : ℝ) * ∑ i : Fin g, (v i) ^ 2) ≤ (c / 2) * ∑ i : Fin g, (v i) ^ 2 := by
          have hrat : εT * (g : ℝ) ≤ c / 2 := by
            simp only [εT]
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
            nlinarith
          have hsum_nn : 0 ≤ ∑ i : Fin g, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
          nlinarith
        calc
          |∑ i : Fin g, ∑ j : Fin g, ((TC i j z).re - T t₀ i j) * v i * v j|
              ≤ ∑ i : Fin g, ∑ j : Fin g, εT * (|v i| * |v j|) := h1
          _ = εT * ∑ i : Fin g, ∑ j : Fin g, |v i| * |v j| := by
                simp_rw [← Finset.mul_sum]
          _ ≤ εT * ((g : ℝ) * ∑ i : Fin g, (v i) ^ 2) :=
                mul_le_mul_of_nonneg_left h2 hεT_pos.le
          _ ≤ (c / 2) * ∑ i : Fin g, (v i) ^ 2 := h3
      have hlo := (abs_le.mp hdiff_le).1
      have hq := hquad v
      linarith
    -- Bounds on `wC i z` and `eC i z`
    have hw_le : ∀ i : Fin g, ‖wC i z‖ ≤ Mw := fun i => by
      have h1 := (hzd.2.2 i).2.le
      have h2 : ‖(w_vec t₀ i : ℂ)‖ ≤ ‖w_vec t₀‖ := by
        rw [Complex.norm_real]
        exact norm_le_pi_norm (w_vec t₀) i
      calc
        ‖wC i z‖ = ‖(wC i z - (w_vec t₀ i : ℂ)) + (w_vec t₀ i : ℂ)‖ := by abel_nf
        _ ≤ ‖wC i z - (w_vec t₀ i : ℂ)‖ + ‖(w_vec t₀ i : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + ‖w_vec t₀‖ := add_le_add h1 h2
        _ = Mw := by simp only [Mw]; ring
    have he_im_le : ∀ i : Fin g, |(eC i z).im| ≤ Me := fun i => by
      have h1 := (hzd.2.1 i).2.le
      have h2 : ‖(e_vec t₀ i : ℂ)‖ ≤ ‖e_vec t₀‖ := by
        rw [Complex.norm_real]
        exact norm_le_pi_norm (e_vec t₀) i
      calc
        |(eC i z).im| ≤ ‖eC i z‖ := Complex.abs_im_le_norm _
        _ = ‖(eC i z - (e_vec t₀ i : ℂ)) + (e_vec t₀ i : ℂ)‖ := by abel_nf
        _ ≤ ‖eC i z - (e_vec t₀ i : ℂ)‖ + ‖(e_vec t₀ i : ℂ)‖ := norm_add_le _ _
        _ ≤ 1 + ‖e_vec t₀‖ := add_le_add h1 h2
        _ = Me := by simp only [Me]; ring
    -- Bound prefactor and exponential
    have hpre : ‖(2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * wC i z) ^ d‖ ≤
        M * Real.exp (∑ i : Fin g, |(m i : ℝ)|) := by
      rw [norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
      have hsum_w : ‖∑ i : Fin g, (m i : ℂ) * wC i z‖ ≤ Mw * ∑ i : Fin g, |(m i : ℝ)| := by
        calc
          ‖∑ i : Fin g, (m i : ℂ) * wC i z‖ ≤ ∑ i : Fin g, ‖(m i : ℂ) * wC i z‖ := norm_sum_le _ _
          _ ≤ ∑ i : Fin g, |(m i : ℝ)| * Mw := by
                refine Finset.sum_le_sum fun i _ => ?_
                rw [norm_mul, Complex.norm_intCast]
                exact mul_le_mul_of_nonneg_left (hw_le i) (abs_nonneg _)
          _ = Mw * ∑ i : Fin g, |(m i : ℝ)| := by rw [← Finset.sum_mul, mul_comm]
      have hbase : 2 * Real.pi * ‖∑ i : Fin g, (m i : ℂ) * wC i z‖ ≤
          (2 * Real.pi * Mw) * ∑ i : Fin g, |(m i : ℝ)| := by
        have := mul_le_mul_of_nonneg_left hsum_w (by positivity : 0 ≤ 2 * Real.pi)
        linarith
      have hpow := pow_le_pow_left₀ (by positivity) hbase d
      have hsum_nn : 0 ≤ ∑ i : Fin g, |(m i : ℝ)| :=
        Finset.sum_nonneg (s := (Finset.univ : Finset (Fin g))) fun i _ => abs_nonneg (m i : ℝ)
      have hfac := pow_le_factorial_mul_exp hsum_nn d
      calc
        (2 * Real.pi * ‖∑ i : Fin g, (m i : ℂ) * wC i z‖) ^ d
            ≤ ((2 * Real.pi * Mw) * ∑ i : Fin g, |(m i : ℝ)|) ^ d := hpow
        _ = (2 * Real.pi * Mw) ^ d * (∑ i : Fin g, |(m i : ℝ)|) ^ d := mul_pow _ _ d
        _ ≤ (2 * Real.pi * Mw) ^ d * ((d.factorial : ℝ) * Real.exp (∑ i : Fin g, |(m i : ℝ)|)) := by
              gcongr
        _ = M * Real.exp (∑ i : Fin g, |(m i : ℝ)|) := by simp only [M]; ring
    have hexp : ‖Complex.exp (-(Real.pi : ℂ) * quadFormComplex (Matrix.of fun i j => TC i j z)
            (fun i => (m i : ℂ)) +
          2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * eC i z)‖ ≤
        Real.exp (-(Real.pi * (c / 2)) * (∑ i : Fin g, (m i : ℝ) ^ 2) +
          2 * Real.pi * Me * (∑ i : Fin g, |(m i : ℝ)|)) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.mpr
      have hre1 : (-(Real.pi : ℂ) * quadFormComplex (Matrix.of fun i j => TC i j z)
          (fun i => (m i : ℂ))).re =
          -Real.pi * (quadFormComplex (Matrix.of fun i j => TC i j z) (fun i => (m i : ℂ))).re := by
        rw [← Complex.ofReal_neg, Complex.re_ofReal_mul]
      have hre2 : (2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * eC i z).re =
          -2 * Real.pi * ∑ i : Fin g, (m i : ℝ) * (eC i z).im := by
        have hcoeff : (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
          push_cast; ring
        have hsum_im : (∑ i : Fin g, (m i : ℂ) * eC i z).im =
            ∑ i : Fin g, (m i : ℝ) * (eC i z).im := by
          rw [Complex.im_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hm : (m i : ℂ) = (((m i : ℝ) : ℂ)) := by simp
          rw [hm, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        rw [hcoeff, mul_assoc, Complex.re_ofReal_mul, Complex.I_mul_re, hsum_im]
        ring
      rw [Complex.add_re, hre1, hre2]
      have h1 : -Real.pi * (quadFormComplex (Matrix.of fun i j => TC i j z)
          (fun i => (m i : ℂ))).re ≤
          -(Real.pi * (c / 2)) * ∑ i : Fin g, (m i : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hcoerc_z Real.pi_pos.le
        linarith
      have h2 : -2 * Real.pi * ∑ i : Fin g, (m i : ℝ) * (eC i z).im ≤
          2 * Real.pi * Me * ∑ i : Fin g, |(m i : ℝ)| := by
        have hsum_le : -(∑ i : Fin g, (m i : ℝ) * (eC i z).im) ≤
            Me * ∑ i : Fin g, |(m i : ℝ)| := by
          rw [← Finset.sum_neg_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun i _ => ?_
          calc
            -((m i : ℝ) * (eC i z).im) ≤ |(m i : ℝ) * (eC i z).im| := neg_le_abs _
            _ = |(m i : ℝ)| * |(eC i z).im| := abs_mul _ _
            _ ≤ |(m i : ℝ)| * Me := mul_le_mul_of_nonneg_left (he_im_le i) (abs_nonneg _)
            _ = Me * |(m i : ℝ)| := mul_comm _ _
        have hpi : 0 ≤ 2 * Real.pi := by positivity
        nlinarith
      linarith
    simp only [termC, norm_mul]
    calc
      ‖(2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * wC i z) ^ d‖ *
          ‖Complex.exp (-(Real.pi : ℂ) * quadFormComplex (Matrix.of fun i j => TC i j z)
              (fun i => (m i : ℂ)) +
            2 * (Real.pi : ℂ) * Complex.I * ∑ i : Fin g, (m i : ℂ) * eC i z)‖
          ≤ (M * Real.exp (∑ i : Fin g, |(m i : ℝ)|)) *
              Real.exp (-(Real.pi * (c / 2)) * (∑ i : Fin g, (m i : ℝ) ^ 2) +
                2 * Real.pi * Me * (∑ i : Fin g, |(m i : ℝ)|)) :=
            mul_le_mul hpre hexp (norm_nonneg _) (by positivity)
      _ = M * Real.exp (-(Real.pi * (c / 2)) * (∑ i : Fin g, (m i : ℝ) ^ 2) +
            B * (∑ i : Fin g, |(m i : ℝ)|)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            simp only [B]
            ring
  -- Step 5: Weierstrass uniform limit gives holomorphicity of the sum on `U`, hence real-analyticity at `t₀`
  let GC : ℂ → ℂ := fun z => ∑' m : Fin g → ℤ, termC m z
  have hGC_diff : DifferentiableOn ℂ GC U :=
    Complex.differentiableOn_tsum_of_summable_norm hmaj_sum hterm_diffU Metric.isOpen_ball hbound
  have hGC_an : AnalyticAt ℂ GC (t₀ : ℂ) :=
    hGC_diff.analyticAt (Metric.ball_mem_nhds (t₀ : ℂ) hδ_pos)
  have hre_an : AnalyticAt ℝ (fun t : ℝ => (GC (t : ℂ)).re) t₀ := hGC_an.re_ofReal
  -- Step 6: On real `t ∈ Metric.ball t₀ δ`, `GC (t : ℂ)` agrees identically with the real series
  refine hre_an.congr ?_
  filter_upwards [Metric.ball_mem_nhds t₀ hδ_pos] with t ht
  have htC : (t : ℂ) ∈ U := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
    simpa [Metric.mem_ball, Real.dist_eq] using ht
  have hzd := hδ_sub htC
  have hTC_t : ∀ i j : Fin g, TC i j (t : ℂ) = (T t i j : ℂ) := fun i j => by
    refine hTC_eq i j t ?_
    have hmem := (hzd.1 i j).1
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hmem
    exact hmem
  have heC_t : ∀ i : Fin g, eC i (t : ℂ) = (e_vec t i : ℂ) := fun i => by
    refine heC_eq i t ?_
    have hmem := (hzd.2.1 i).1
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hmem
    exact hmem
  have hwC_t : ∀ i : Fin g, wC i (t : ℂ) = (w_vec t i : ℂ) := fun i => by
    refine hwC_eq i t ?_
    have hmem := (hzd.2.2 i).1
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at hmem
    exact hmem
  congr 1
  dsimp only [GC]
  refine tsum_congr fun m => ?_
  simp only [termC, thetaTerm, quadFormComplex, quadFormC, Matrix.of_apply, halfVal,
    Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero, hTC_t, heC_t, hwC_t]

/-- Entrywise version of `analyticOnNhd_theta_log_hessian` (independent of any matrix norm choice). -/
theorem analyticOnNhd_theta_log_hessian_entrywise
    {g : ℕ} {I : Set ℝ}
    {T : ℝ → Matrix (Fin g) (Fin g) ℝ}
    {e_vec w_vec : ℝ → (Fin g → ℝ)}
    (hT_an : ∀ i j : Fin g, AnalyticOnNhd ℝ (fun t => T t i j) I)
    (hT_pos : ∀ t ∈ I, (T t).PosDef)
    (he_an : ∀ i : Fin g, AnalyticOnNhd ℝ (fun t => e_vec t i) I)
    (hw_an : ∀ i : Fin g, AnalyticOnNhd ℝ (fun t => w_vec t i) I) :
    AnalyticOnNhd ℝ (fun t : ℝ =>
      deriv (deriv (fun s : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) (T t)
          (fun k => ((e_vec t + s • w_vec t) k : ℂ))).re)) 0) I := by
  intro t₀ ht₀
  have hT_at : ∀ i j : Fin g, AnalyticAt ℝ (fun t => T t i j) t₀ := fun i j => hT_an i j t₀ ht₀
  have he_at : ∀ i : Fin g, AnalyticAt ℝ (fun t => e_vec t i) t₀ := fun i => he_an i t₀ ht₀
  have hw_at : ∀ i : Fin g, AnalyticAt ℝ (fun t => w_vec t i) t₀ := fun i => hw_an i t₀ ht₀
  have h0_an : AnalyticAt ℝ (fun t : ℝ =>
      (riemannTheta (fun _ => false) (fun _ => false) (T t) (fun k => (e_vec t k : ℂ))).re) t₀ := by
    have h := analyticAt_theta_series_re_of_entries hT_at (hT_pos t₀ ht₀) he_at hw_at 0
    simpa only [pow_zero, one_mul, riemannTheta] using h
  have h1_an : AnalyticAt ℝ (fun t : ℝ =>
      (thetaD1 (T t) (fun k => (e_vec t k : ℂ)) (fun k => (w_vec t k : ℂ))).re) t₀ := by
    have h := analyticAt_theta_series_re_of_entries hT_at (hT_pos t₀ ht₀) he_at hw_at 1
    simpa only [pow_one, thetaD1] using h
  have h2_an : AnalyticAt ℝ (fun t : ℝ =>
      (thetaD2 (T t) (fun k => (e_vec t k : ℂ)) (fun k => (w_vec t k : ℂ))).re) t₀ :=
    analyticAt_theta_series_re_of_entries hT_at (hT_pos t₀ ht₀) he_at hw_at 2
  have hden_ne : ((riemannTheta (fun _ => false) (fun _ => false) (T t₀)
      (fun k => (e_vec t₀ k : ℂ))).re) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (riemannTheta_zero_re_pos (hT_pos t₀ ht₀) (e_vec t₀)).ne'
  have hrat_an : AnalyticAt ℝ (fun t : ℝ =>
      ((thetaD2 (T t) (fun k => (e_vec t k : ℂ)) (fun k => (w_vec t k : ℂ))).re *
          (riemannTheta (fun _ => false) (fun _ => false) (T t) (fun k => (e_vec t k : ℂ))).re -
        ((thetaD1 (T t) (fun k => (e_vec t k : ℂ)) (fun k => (w_vec t k : ℂ))).re) ^ 2) /
      ((riemannTheta (fun _ => false) (fun _ => false) (T t) (fun k => (e_vec t k : ℂ))).re) ^ 2) t₀ :=
    ((h2_an.mul h0_an).sub (h1_an.pow 2)).div (h0_an.pow 2) hden_ne
  -- Show `(symPart (T t)).PosDef` on a neighborhood of `t₀` in `ℝ` so `theta_log_hessian_eq_thetaD`
  -- applies locally even if `I` is not open!
  obtain ⟨c, hc, hquad⟩ := posDef_exists_lower_bound (hT_pos t₀ ht₀)
  let εT : ℝ := c / (2 * (g : ℝ) + 1)
  have hεT_pos : 0 < εT := div_pos hc (by positivity)
  have hT_near : ∀ᶠ t in 𝓝 t₀, ∀ i j : Fin g, |T t i j - T t₀ i j| < εT := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    have hcont := (hT_at i j).continuousAt
    have h := hcont.eventually (Metric.ball_mem_nhds (T t₀ i j) hεT_pos)
    filter_upwards [h] with t ht
    rwa [Real.dist_eq] at ht
  refine hrat_an.congr ?_
  filter_upwards [hT_near] with t ht
  have hcoerc_t : ∀ v : Fin g → ℝ, (c / 2) * ∑ i : Fin g, (v i) ^ 2 ≤ quadFormR (T t) v := by
    intro v
    have hdiff_le : |quadFormR (T t) v - quadFormR (T t₀) v| ≤
        (c / 2) * ∑ i : Fin g, (v i) ^ 2 := by
      have hrew : quadFormR (T t) v - quadFormR (T t₀) v =
          ∑ i : Fin g, ∑ j : Fin g, (T t i j - T t₀ i j) * v i * v j := by
        unfold quadFormR
        simp_rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [hrew]
      have h1 : |∑ i : Fin g, ∑ j : Fin g, (T t i j - T t₀ i j) * v i * v j| ≤
          ∑ i : Fin g, ∑ j : Fin g, εT * (|v i| * |v j|) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        rw [abs_mul, abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right (ht i j).le (by positivity)
      have h2 : ∑ i : Fin g, ∑ j : Fin g, |v i| * |v j| ≤ (g : ℝ) * ∑ i : Fin g, (v i) ^ 2 := by
        have hamgm : ∀ i j : Fin g, |v i| * |v j| ≤ ((v i) ^ 2 + (v j) ^ 2) / 2 := fun i j => by
          nlinarith [sq_nonneg (|v i| - |v j|), sq_abs (v i), sq_abs (v j)]
        calc
          ∑ i : Fin g, ∑ j : Fin g, |v i| * |v j|
              ≤ ∑ i : Fin g, ∑ j : Fin g, ((v i) ^ 2 + (v j) ^ 2) / 2 :=
                Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hamgm i j
          _ = (g : ℝ) * ∑ i : Fin g, (v i) ^ 2 := by
                simp_rw [← Finset.sum_div]
                simp only [Finset.sum_add_distrib, Finset.sum_const,
                  Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
                ring
      have h3 : εT * ((g : ℝ) * ∑ i : Fin g, (v i) ^ 2) ≤ (c / 2) * ∑ i : Fin g, (v i) ^ 2 := by
        have hrat : εT * (g : ℝ) ≤ c / 2 := by
          simp only [εT]
          rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) two_pos]
          nlinarith
        have hsum_nn : 0 ≤ ∑ i : Fin g, (v i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
        nlinarith
      calc
        |∑ i : Fin g, ∑ j : Fin g, (T t i j - T t₀ i j) * v i * v j|
            ≤ ∑ i : Fin g, ∑ j : Fin g, εT * (|v i| * |v j|) := h1
        _ = εT * ∑ i : Fin g, ∑ j : Fin g, |v i| * |v j| := by simp_rw [← Finset.mul_sum]
        _ ≤ εT * ((g : ℝ) * ∑ i : Fin g, (v i) ^ 2) := mul_le_mul_of_nonneg_left h2 hεT_pos.le
        _ ≤ (c / 2) * ∑ i : Fin g, (v i) ^ 2 := h3
    have hlo := (abs_le.mp hdiff_le).1
    have hq := hquad v
    linarith
  have hsym_pos : (symPart (T t)).PosDef := posDef_symPart_of_coercive (half_pos hc) hcoerc_t
  have hform := theta_log_hessian_eq_thetaD hsym_pos (e_vec t) (w_vec t)
  have hΘ_eq : ∀ u : Fin g → ℂ,
      riemannTheta (fun _ => false) (fun _ => false) (symPart (T t)) u =
        riemannTheta (fun _ => false) (fun _ => false) (T t) u :=
    fun u => riemannTheta_symPart _ _ (T t) u
  have hD1_eq : thetaD1 (symPart (T t)) (fun k => (e_vec t k : ℂ)) (fun k => (w_vec t k : ℂ)) =
      thetaD1 (T t) (fun k => (e_vec t k : ℂ)) (fun k => (w_vec t k : ℂ)) := by
    unfold thetaD1
    exact tsum_congr fun m => by rw [thetaTerm_symPart]
  have hD2_eq : thetaD2 (symPart (T t)) (fun k => (e_vec t k : ℂ)) (fun k => (w_vec t k : ℂ)) =
      thetaD2 (T t) (fun k => (e_vec t k : ℂ)) (fun k => (w_vec t k : ℂ)) := by
    unfold thetaD2
    exact tsum_congr fun m => by rw [thetaTerm_symPart]
  simp_rw [hΘ_eq, hD1_eq, hD2_eq] at hform
  exact hform.symm

section ElementwiseMatrixNorm

open scoped Matrix.Norms.Elementwise

/-- **Main Real-Analyticity Theorem (`analyticOnNhd_theta_log_hessian`)**:
under the elementwise matrix norm (`Matrix.Norms.Elementwise`), if `T(t) ≻ 0`, `e(t)`, and `w(t)`
depend real-analytically on `t ∈ I`, then the Riemann theta log-Hessian
`t ↦ d²/ds²|_{s=0} log Re Θ[0;0](e(t) + s w(t) | i T(t))` is real-analytic on `I`. -/
theorem analyticOnNhd_theta_log_hessian
    {g : ℕ} {I : Set ℝ}
    {T : ℝ → Matrix (Fin g) (Fin g) ℝ}
    {e_vec w_vec : ℝ → (Fin g → ℝ)}
    (hT_an : AnalyticOnNhd ℝ T I)
    (hT_pos : ∀ t ∈ I, (T t).PosDef)
    (he_an : AnalyticOnNhd ℝ e_vec I)
    (hw_an : AnalyticOnNhd ℝ w_vec I) :
    AnalyticOnNhd ℝ (fun t : ℝ =>
      deriv (deriv (fun s : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) (T t)
          (fun k => ((e_vec t + s • w_vec t) k : ℂ))).re)) 0) I := by
  have hT_entry : ∀ i j : Fin g, AnalyticOnNhd ℝ (fun t => T t i j) I := by
    intro i j t ht
    let evalIJ : Matrix (Fin g) (Fin g) ℝ →L[ℝ] ℝ :=
      LinearMap.mkContinuous
        { toFun := fun M => M i j
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
        1
        (fun M => by
          rw [one_mul, Matrix.norm_def]
          exact le_trans (norm_le_pi_norm (M i) j) (norm_le_pi_norm (fun a b => M a b) i))
    exact (evalIJ.analyticAt (T t)).comp (hT_an t ht)
  have he_entry : ∀ i : Fin g, AnalyticOnNhd ℝ (fun t => e_vec t i) I := fun i t ht =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g => ℝ) i).analyticAt (e_vec t)
      |>.comp (he_an t ht)
  have hw_entry : ∀ i : Fin g, AnalyticOnNhd ℝ (fun t => w_vec t i) I := fun i t ht =>
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin g => ℝ) i).analyticAt (w_vec t)
      |>.comp (hw_an t ht)
  exact analyticOnNhd_theta_log_hessian_entrywise hT_entry hT_pos he_entry hw_entry

end ElementwiseMatrixNorm

end

end AnalyticCapacitySubadditivity
