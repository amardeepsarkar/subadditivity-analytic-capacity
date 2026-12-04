import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real

open scoped Matrix BigOperators ComplexOrder

namespace AnalyticCapacitySubadditivity

noncomputable section

/-!
## Part 1: Self-Contained 3-Line Radius-Derivative Formula (Lemma 5.2(2))
-/

/-- The positive definite operator `B(t) = I + K(t)ᴴ K(t)`. -/
def B {m : ℕ} (K : ℝ → Matrix (Fin m) (Fin m) ℂ) (t : ℝ) : Matrix (Fin m) (Fin m) ℂ :=
  (1 : Matrix (Fin m) (Fin m) ℂ) + (K t)ᴴ * K t

/-- For every matrix `K t`, `B K t = 1 + (K t)ᴴ * K t` is positive definite. -/
theorem B_posDef {m : ℕ} (K : ℝ → Matrix (Fin m) (Fin m) ℂ) (t : ℝ) :
    (B K t).PosDef :=
  Matrix.PosDef.add_posSemidef Matrix.PosDef.one (Matrix.posSemidef_conjTranspose_mul_self (K t))

/-- `B K t` is Hermitian. -/
theorem B_isHermitian {m : ℕ} (K : ℝ → Matrix (Fin m) (Fin m) ℂ) (t : ℝ) :
    (B K t).IsHermitian :=
  (B_posDef K t).isHermitian

/-- `det (B K t)` is a unit in `ℂ` (in particular nonzero). -/
theorem isUnit_det_B {m : ℕ} (K : ℝ → Matrix (Fin m) (Fin m) ℂ) (t : ℝ) :
    IsUnit (B K t).det :=
  (Matrix.isUnit_iff_isUnit_det (B K t)).mp (B_posDef K t).isUnit

/-- `det (B K t)` is nonzero. -/
theorem det_B_ne_zero {m : ℕ} (K : ℝ → Matrix (Fin m) (Fin m) ℂ) (t : ℝ) :
    (B K t).det ≠ 0 :=
  (isUnit_det_B K t).ne_zero

/-- Right inverse identity `B(t) * B(t)⁻¹ = 1`. -/
theorem B_mul_inv {m : ℕ} (K : ℝ → Matrix (Fin m) (Fin m) ℂ) (t : ℝ) :
    B K t * (B K t)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv (B K t) (isUnit_det_B K t)

/-- Left inverse identity `B(t)⁻¹ * B(t) = 1`. -/
theorem inv_mul_B {m : ℕ} (K : ℝ → Matrix (Fin m) (Fin m) ℂ) (t : ℝ) :
    (B K t)⁻¹ * B K t = 1 :=
  Matrix.nonsing_inv_mul (B K t) (isUnit_det_B K t)

/-- The solution vector `u(t) = B(t)⁻¹ v(t)`. -/
def u {m : ℕ} (K : ℝ → Matrix (Fin m) (Fin m) ℂ) (v : ℝ → (Fin m → ℂ)) (t : ℝ) :
    Fin m → ℂ :=
  (B K t)⁻¹.mulVec (v t)

/-- The operator capacity functional `gammaOp(t) = Re ⟨u(t), v(t)⟩`. -/
def gammaOp {m : ℕ} (K : ℝ → Matrix (Fin m) (Fin m) ℂ) (v : ℝ → (Fin m → ℂ)) (t : ℝ) : ℝ :=
  (dotProduct (star (u K v t)) (v t)).re

/-- Fundamental linear equation `B(t) u(t) = v(t)`. -/
theorem B_mulVec_u {m : ℕ} (K : ℝ → Matrix (Fin m) (Fin m) ℂ) (v : ℝ → (Fin m → ℂ)) (t : ℝ) :
    (B K t).mulVec (u K v t) = v t := by
  rw [u, Matrix.mulVec_mulVec, B_mul_inv, Matrix.one_mulVec]

/-- Adjoint identity `⟨x, M y⟩ = ⟨Mᴴ x, y⟩` for the `ℂ`-dot product. -/
private lemma star_dotProduct_mulVec {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x y : Fin m → ℂ) :
    dotProduct (star x) (M.mulVec y) = dotProduct (star (Mᴴ.mulVec x)) y := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- Dual adjoint identity `⟨M x, y⟩ = ⟨x, Mᴴ y⟩`. -/
private lemma star_mulVec_dotProduct {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ)
    (x y : Fin m → ℂ) :
    dotProduct (star (M.mulVec x)) y = dotProduct (star x) (Mᴴ.mulVec y) := by
  have h := star_dotProduct_mulVec Mᴴ x y
  simpa only [Matrix.conjTranspose_conjTranspose] using h.symm

/-- For any vector `w : Fin m → ℂ`, `Re ⟨w, w⟩ = ∑ i, ‖w i‖ ^ 2`. -/
private lemma re_star_dotProduct_self {m : ℕ} (w : Fin m → ℂ) :
    (dotProduct (star w) w).re = ∑ i : Fin m, ‖w i‖ ^ 2 := by
  rw [dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply]
  have h : star (w i) * w i = ((‖w i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h, Complex.ofReal_re]

/-- Energy identity `gammaOp(t) = ∑ i, ‖u(t)_i‖² + ∑ i, ‖(K(t) u(t))_i‖²`. -/
theorem gammaOp_eq_norm_sq {m : ℕ} (K : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (v : ℝ → (Fin m → ℂ)) (t : ℝ) :
    gammaOp K v t = ∑ i : Fin m, ‖u K v t i‖ ^ 2 + ∑ i : Fin m, ‖(K t).mulVec (u K v t) i‖ ^ 2 := by
  have hv : v t = u K v t + (K t)ᴴ.mulVec ((K t).mulVec (u K v t)) := by
    rw [← B_mulVec_u K v t, B, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  rw [gammaOp, hv, dotProduct_add, Complex.add_re, re_star_dotProduct_self,
    ← star_mulVec_dotProduct, re_star_dotProduct_self]

/-- Entrywise differentiability of a matrix family implies differentiability of its determinant. -/
private lemma differentiableAt_det_of_entrywise {m : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℂ} {t₀ : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun t => A t i j) t₀) :
    DifferentiableAt ℝ (fun t => (A t).det) t₀ := by
  have hdet : (fun t => (A t).det) =
      fun t => ∑ σ : Equiv.Perm (Fin m), ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin m, A t (σ i) i := by
    funext t
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine DifferentiableAt.fun_sum fun σ _ => ?_
  refine DifferentiableAt.const_mul ?_ _
  exact DifferentiableAt.fun_finsetProd fun i _ => hA (σ i) i

/-- Entrywise differentiability implies differentiability of each adjugate entry. -/
private lemma differentiableAt_adjugate_of_entrywise {m : ℕ}
    {A : ℝ → Matrix (Fin m) (Fin m) ℂ} {t₀ : ℝ}
    (hA : ∀ i j, DifferentiableAt ℝ (fun t => A t i j) t₀) (i j : Fin m) :
    DifferentiableAt ℝ (fun t => (A t).adjugate i j) t₀ := by
  have hadj : (fun t => (A t).adjugate i j) =
      fun t => ((A t).updateRow j (Pi.single i 1)).det := by
    funext t
    exact Matrix.adjugate_apply (A t) i j
  rw [hadj]
  refine differentiableAt_det_of_entrywise fun r c => ?_
  by_cases hr : r = j
  · subst hr
    simp only [Matrix.updateRow_self]
    exact differentiableAt_const _
  · simp only [Matrix.updateRow_ne hr]
    exact hA r c

/-- Entrywise version of the 3-line radius-derivative formula (norm-independent). -/
theorem hasDerivAt_gammaOp_radius_entrywise {m : ℕ}
    (K : ℝ → Matrix (Fin m) (Fin m) ℂ) (N : Matrix (Fin m) (Fin m) ℂ)
    (v : ℝ → (Fin m → ℂ)) (t₀ : ℝ)
    (hN : N.IsHermitian)
    (hK : ∀ i j, HasDerivAt (fun t => K t i j) ((N * K t₀ + K t₀ * N) i j) t₀)
    (hv : ∀ i, HasDerivAt (fun t => v t i) (N.mulVec (v t₀) i) t₀) :
    HasDerivAt (gammaOp K v)
      (2 * ((dotProduct (star (u K v t₀)) (N.mulVec (u K v t₀))).re -
            (dotProduct (star ((K t₀).mulVec (u K v t₀)))
              (N.mulVec ((K t₀).mulVec (u K v t₀)))).re)) t₀ := by
  set K₀ : Matrix (Fin m) (Fin m) ℂ := K t₀
  set K' : Matrix (Fin m) (Fin m) ℂ := N * K₀ + K₀ * N
  set B₀ : Matrix (Fin m) (Fin m) ℂ := B K t₀
  set B' : Matrix (Fin m) (Fin m) ℂ := K'ᴴ * K₀ + K₀ᴴ * K'
  set u₀ : Fin m → ℂ := u K v t₀
  set v₀ : Fin m → ℂ := v t₀
  -- Step 1: Entrywise derivative of B(t) = 1 + K(t)ᴴ * K(t)
  have hB : ∀ i j, HasDerivAt (fun t => B K t i j) (B' i j) t₀ := by
    intro i j
    have hsum : HasDerivAt (fun t => ∑ k : Fin m, star (K t k i) * K t k j)
        (∑ k : Fin m, (star (K' k i) * K₀ k j + star (K₀ k i) * K' k j)) t₀ := by
      refine HasDerivAt.fun_sum fun k _ => ?_
      exact (hK k i).star.mul (hK k j)
    have hfun : (fun t => B K t i j) =
        fun t => (1 : Matrix (Fin m) (Fin m) ℂ) i j + ∑ k : Fin m, star (K t k i) * K t k j := by
      funext t
      simp only [B, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    rw [hfun]
    convert hsum.const_add ((1 : Matrix (Fin m) (Fin m) ℂ) i j) using 1
    simp only [B', Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Finset.sum_add_distrib]
  have hB_diff : ∀ i j, DifferentiableAt ℝ (fun t => B K t i j) t₀ :=
    fun i j => (hB i j).differentiableAt
  -- Step 2: Differentiability of B(t)⁻¹ and u(t) = B(t)⁻¹ v(t) via Cramer's rule
  have hBinv_diff : ∀ i j, DifferentiableAt ℝ (fun t => (B K t)⁻¹ i j) t₀ := by
    intro i j
    have hfun : (fun t => (B K t)⁻¹ i j) =
        fun t => ((B K t).det)⁻¹ * (B K t).adjugate i j := by
      funext t
      rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
    rw [hfun]
    exact ((differentiableAt_det_of_entrywise hB_diff).inv (det_B_ne_zero K t₀)).mul
      (differentiableAt_adjugate_of_entrywise hB_diff i j)
  have hu_diff : ∀ i, DifferentiableAt ℝ (fun t => u K v t i) t₀ := by
    intro i
    have hfun : (fun t => u K v t i) = fun t => ∑ j : Fin m, (B K t)⁻¹ i j * v t j := by
      funext t
      simp only [u, Matrix.mulVec, dotProduct]
    rw [hfun]
    exact DifferentiableAt.fun_sum fun j _ => (hBinv_diff i j).mul (hv j).differentiableAt
  set u' : Fin m → ℂ := fun i => deriv (fun t => u K v t i) t₀
  have hu' : ∀ i, HasDerivAt (fun t => u K v t i) (u' i) t₀ :=
    fun i => (hu_diff i).hasDerivAt
  -- Step 3: Differentiate B(t) u(t) = v(t) to obtain B₀ u' = N v₀ - B' u₀
  have hBu' : B₀.mulVec u' = N.mulVec v₀ - B'.mulVec u₀ := by
    ext i
    have hLHS : HasDerivAt (fun t => (B K t).mulVec (u K v t) i)
        ((B'.mulVec u₀ + B₀.mulVec u') i) t₀ := by
      have hfun : (fun t => (B K t).mulVec (u K v t) i) =
          fun t => ∑ j : Fin m, B K t i j * u K v t j := by
        funext t
        simp only [Matrix.mulVec, dotProduct]
      rw [hfun]
      convert HasDerivAt.fun_sum (fun j (_ : j ∈ Finset.univ) => (hB i j).mul (hu' j)) using 1
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.sum_add_distrib]
      rfl
    have hEq : (fun t => (B K t).mulVec (u K v t) i) = fun t => v t i := by
      funext t
      exact congrFun (B_mulVec_u K v t) i
    rw [hEq] at hLHS
    have heq := hLHS.unique (hv i)
    simp only [Pi.add_apply, Pi.sub_apply] at heq ⊢
    exact eq_sub_of_add_eq' heq
  -- Step 4: Differentiate ⟨u(t), v(t)⟩ and take its real part
  have hinner : HasDerivAt (fun t => dotProduct (star (u K v t)) (v t))
      (dotProduct (star u') v₀ + dotProduct (star u₀) (N.mulVec v₀)) t₀ := by
    have hfun : (fun t => dotProduct (star (u K v t)) (v t)) =
        fun t => ∑ i : Fin m, star (u K v t i) * v t i := by
      funext t
      simp only [dotProduct, Pi.star_apply]
    rw [hfun]
    convert HasDerivAt.fun_sum (fun i (_ : i ∈ Finset.univ) => (hu' i).star.mul (hv i)) using 1
    simp only [dotProduct, Pi.star_apply, Finset.sum_add_distrib]
    rfl
  have hre : HasDerivAt (gammaOp K v)
      ((dotProduct (star u') v₀ + dotProduct (star u₀) (N.mulVec v₀)).re) t₀ := by
    have hcomp := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t₀ hinner
    simpa only [gammaOp, Function.comp_def, Complex.reCLM_apply] using! hcomp
  -- Step 5: Exact 3-line algebraic cancellation
  have hB₀H : B₀ᴴ = B₀ := B_isHermitian K t₀
  have hNH : Nᴴ = N := hN
  have hv₀ : v₀ = B₀.mulVec u₀ := (B_mulVec_u K v t₀).symm
  have hB'H : B'ᴴ = B' := by
    simp only [B', Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, add_comm]
  have hB'_eq : B₀ * N + N * B₀ - B' = (2 : ℂ) • N - (2 : ℂ) • (K₀ᴴ * N * K₀) := by
    have hK'H : K'ᴴ = K₀ᴴ * N + N * K₀ᴴ := by
      simp only [K', Matrix.conjTranspose_add, Matrix.conjTranspose_mul, hNH, add_comm]
    have hB'_expand : B' = (K₀ᴴ * N * K₀ + N * (K₀ᴴ * K₀)) + (K₀ᴴ * N * K₀ + (K₀ᴴ * K₀) * N) := by
      rw [show B' = K'ᴴ * K₀ + K₀ᴴ * K' from rfl, hK'H]
      simp only [K', Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc]
    have hB₀_def : B₀ = 1 + K₀ᴴ * K₀ := rfl
    rw [hB'_expand, hB₀_def]
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_add,
      Matrix.add_mul, Matrix.one_mul, Matrix.mul_one, smul_eq_mul]
    ring
  have hterm1 : dotProduct (star u') v₀ =
      dotProduct (star u₀) ((B₀ * N) *ᵥ u₀) - dotProduct (star u₀) (B' *ᵥ u₀) := by
    rw [hv₀, star_dotProduct_mulVec, hB₀H, hBu', star_sub, sub_dotProduct,
      star_mulVec_dotProduct, hNH, hv₀, star_mulVec_dotProduct, hB₀H, ← Matrix.mulVec_mulVec,
      star_mulVec_dotProduct, hB'H]
  have hterm2 : dotProduct (star u₀) (N.mulVec v₀) = dotProduct (star u₀) ((N * B₀) *ᵥ u₀) := by
    rw [hv₀, ← Matrix.mulVec_mulVec]
  have htotal : dotProduct (star u') v₀ + dotProduct (star u₀) (N.mulVec v₀) =
      (2 : ℂ) * (dotProduct (star u₀) (N.mulVec u₀) -
                 dotProduct (star (K₀.mulVec u₀)) (N.mulVec (K₀.mulVec u₀))) := by
    rw [hterm1, hterm2]
    have hcomb :
        dotProduct (star u₀) ((B₀ * N) *ᵥ u₀) - dotProduct (star u₀) (B' *ᵥ u₀) +
          dotProduct (star u₀) ((N * B₀) *ᵥ u₀) =
        dotProduct (star u₀) ((B₀ * N + N * B₀ - B') *ᵥ u₀) := by
      simp only [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
      ring
    rw [hcomb, hB'_eq, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← star_mulVec_dotProduct]
    ring
  convert hre using 1
  rw [htotal, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.re_ofReal_mul, Complex.sub_re]

section ElementwiseMatrixNorm

open scoped Matrix.Norms.Elementwise

/-- **Theorem `hasDerivAt_gammaOp_radius` (Lemma 5.2(2)):**
Under the elementwise matrix norm (`Matrix.Norms.Elementwise`), if `N` is Hermitian,
`K'(t₀) = N K(t₀) + K(t₀) N`, and `v'(t₀) = N v(t₀)`, then
`gammaOp'(t₀) = 2 (Re ⟨u(t₀), N u(t₀)⟩ - Re ⟨K(t₀) u(t₀), N K(t₀) u(t₀)⟩)`. -/
theorem hasDerivAt_gammaOp_radius {m : ℕ}
    (K : ℝ → Matrix (Fin m) (Fin m) ℂ) (N : Matrix (Fin m) (Fin m) ℂ)
    (v : ℝ → (Fin m → ℂ)) (t₀ : ℝ)
    (hN : N.IsHermitian)
    (hK : HasDerivAt K (N * K t₀ + K t₀ * N) t₀)
    (hv : HasDerivAt v (N.mulVec (v t₀)) t₀) :
    HasDerivAt (gammaOp K v)
      (2 * ((dotProduct (star (u K v t₀)) (N.mulVec (u K v t₀))).re -
            (dotProduct (star ((K t₀).mulVec (u K v t₀)))
              (N.mulVec ((K t₀).mulVec (u K v t₀)))).re)) t₀ := by
  have hK_entry : ∀ i j, HasDerivAt (fun t => K t i j) ((N * K t₀ + K t₀ * N) i j) t₀ := by
    intro i j
    exact hasDerivAt_pi.mp (hasDerivAt_pi.mp hK i) j
  have hv_entry : ∀ i, HasDerivAt (fun t => v t i) (N.mulVec (v t₀) i) t₀ :=
    fun i => hasDerivAt_pi.mp hv i
  exact hasDerivAt_gammaOp_radius_entrywise K N v t₀ hN hK_entry hv_entry

end ElementwiseMatrixNorm

/-!
## Part 2: Exact Binomial Series Bound for Disk-Nucleation Hilbert–Schmidt Estimate (Lemma 6.2(1))
-/

/-- Hockey-stick identity: `∑_{i=0}^m C(n + i, i) = C(n + 1 + m, m)`. -/
private lemma sum_range_choose_add (n m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), Nat.choose (n + i) i = Nat.choose (n + 1 + m) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : n + 1 + (m + 1) = (n + 1 + m) + 1 := by omega
    have h2 : n + (m + 1) = n + 1 + m := by omega
    rw [h1, h2, Nat.choose_succ_succ]

/-- Core negative binomial series identity indexed by `n : ℕ` (`k = n + 1`). -/
private lemma hasSum_choose_add_mul_pow (n : ℕ) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun l : ℕ => (Nat.choose (n + l) l : ℝ) * b ^ l) ((1 - b)⁻¹ ^ (n + 1)) := by
  induction n with
  | zero =>
    simpa only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one] using
      hasSum_geometric_of_lt_one hb0 hb1
  | succ n ih =>
    have hgeom : HasSum (fun l : ℕ => b ^ l) (1 - b)⁻¹ :=
      hasSum_geometric_of_lt_one hb0 hb1
    have hf_norm : Summable (fun l : ℕ => ‖(Nat.choose (n + l) l : ℝ) * b ^ l‖) := by
      refine Summable.congr ih.summable fun l => ?_
      exact (Real.norm_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 l))).symm
    have hg_norm : Summable (fun l : ℕ => ‖b ^ l‖) := by
      refine Summable.congr hgeom.summable fun l => ?_
      exact (Real.norm_of_nonneg (pow_nonneg hb0 l)).symm
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [ih.tsum_eq, hgeom.tsum_eq, ← pow_succ] at hcauchy
    refine hcauchy.congr_fun fun m => ?_
    calc
      (Nat.choose (n + 1 + m) m : ℝ) * b ^ m
          = ((∑ i ∈ Finset.range (m + 1), Nat.choose (n + i) i : ℕ) : ℝ) * b ^ m := by
            rw [sum_range_choose_add]
      _ = (∑ i ∈ Finset.range (m + 1), (Nat.choose (n + i) i : ℝ)) * b ^ m := by
            rw [Nat.cast_sum]
      _ = ∑ i ∈ Finset.range (m + 1), (Nat.choose (n + i) i : ℝ) * b ^ m := by
            rw [Finset.sum_mul]
      _ = ∑ i ∈ Finset.range (m + 1), (Nat.choose (n + i) i : ℝ) * b ^ i * b ^ (m - i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' him]

/-- Exact `HasSum` for the binomial series `∑_l C(k + l - 1, l) b^l = (1 - b)⁻¹ ^ k`. -/
theorem hasSum_choose_mul_pow {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    HasSum (fun l : ℕ => (Nat.choose (k + l - 1) l : ℝ) * b ^ l) ((1 - b)⁻¹ ^ k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  simpa only [Nat.add_right_comm n 1, Nat.add_sub_cancel] using
    hasSum_choose_add_mul_pow n hb0 hb1

/-- Summability of `l ↦ C(k + l - 1, l) b^l` for `k ≥ 1` and `0 ≤ b < 1`. -/
theorem summable_choose_mul_pow {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Summable (fun l : ℕ => (Nat.choose (k + l - 1) l : ℝ) * b ^ l) :=
  (hasSum_choose_mul_pow hk hb0 hb1).summable

/-- Exact sum `∑' l, C(k + l - 1, l) b^l = (1 - b)⁻¹ ^ k`. -/
theorem tsum_choose_mul_pow {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    (∑' l : ℕ, (Nat.choose (k + l - 1) l : ℝ) * b ^ l) = (1 - b)⁻¹ ^ k :=
  (hasSum_choose_mul_pow hk hb0 hb1).tsum_eq

/-- Summability of the squared binomial series `l ↦ C(k + l - 1, l)^2 b^(2 l)`. -/
theorem summable_choose_sq_mul_pow {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Summable (fun l : ℕ => ((Nat.choose (k + l - 1) l : ℝ) ^ 2) * b ^ (2 * l)) := by
  set a : ℕ → ℝ := fun l => (Nat.choose (k + l - 1) l : ℝ) * b ^ l
  have ha_nonneg : ∀ l, 0 ≤ a l := fun l => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 l)
  have ha_sum : Summable a := summable_choose_mul_pow hk hb0 hb1
  have hsq : (fun l : ℕ => ((Nat.choose (k + l - 1) l : ℝ) ^ 2) * b ^ (2 * l)) =
      fun l => (a l) ^ 2 := by
    funext l
    simp only [a, mul_pow, ← pow_mul, mul_comm l 2]
  rw [hsq]
  refine summable_of_sum_le (fun l => sq_nonneg (a l)) (c := (∑' l, a l) ^ 2) fun s => ?_
  calc
    ∑ l ∈ s, (a l) ^ 2 ≤ (∑ l ∈ s, a l) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_le_sum fun l hl => ?_
      simpa only [sq] using
        Finset.single_le_sum (fun j _ => mul_nonneg (ha_nonneg l) (ha_nonneg j)) hl
    _ ≤ (∑' l, a l) ^ 2 := by
      have hle : ∑ l ∈ s, a l ≤ ∑' l, a l :=
        ha_sum.sum_le_tsum s (fun l _ => ha_nonneg l)
      exact pow_le_pow_left₀ (Finset.sum_nonneg fun l _ => ha_nonneg l) hle 2

/-- **Theorem `tsum_choose_sq_mul_pow_le` (Lemma 6.2(1)):**
For `k ≥ 1` and `0 ≤ b < 1`, the squared series is summable and bounded by `(1 - b)⁻¹ ^ (2 * k)`. -/
theorem tsum_choose_sq_mul_pow_le {k : ℕ} (hk : 1 ≤ k) {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1) :
    Summable (fun l : ℕ => ((Nat.choose (k + l - 1) l : ℝ) ^ 2) * b ^ (2 * l)) ∧
      (∑' l : ℕ, ((Nat.choose (k + l - 1) l : ℝ) ^ 2) * b ^ (2 * l)) ≤ (1 - b)⁻¹ ^ (2 * k) := by
  refine ⟨summable_choose_sq_mul_pow hk hb0 hb1, ?_⟩
  set a : ℕ → ℝ := fun l => (Nat.choose (k + l - 1) l : ℝ) * b ^ l
  have ha_nonneg : ∀ l, 0 ≤ a l := fun l => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hb0 l)
  have ha_sum : Summable a := summable_choose_mul_pow hk hb0 hb1
  have hsq : (fun l : ℕ => ((Nat.choose (k + l - 1) l : ℝ) ^ 2) * b ^ (2 * l)) =
      fun l => (a l) ^ 2 := by
    funext l
    simp only [a, mul_pow, ← pow_mul, mul_comm l 2]
  rw [hsq]
  have hle : ∑' l : ℕ, (a l) ^ 2 ≤ (∑' l : ℕ, a l) ^ 2 := by
    refine Real.tsum_le_of_sum_le (fun l => sq_nonneg (a l)) fun s => ?_
    calc
      ∑ l ∈ s, (a l) ^ 2 ≤ (∑ l ∈ s, a l) ^ 2 := by
        rw [sq, Finset.sum_mul_sum]
        refine Finset.sum_le_sum fun l hl => ?_
        simpa only [sq] using
          Finset.single_le_sum (fun j _ => mul_nonneg (ha_nonneg l) (ha_nonneg j)) hl
      _ ≤ (∑' l, a l) ^ 2 := by
        have hs : ∑ l ∈ s, a l ≤ ∑' l, a l :=
          ha_sum.sum_le_tsum s (fun l _ => ha_nonneg l)
        exact pow_le_pow_left₀ (Finset.sum_nonneg fun l _ => ha_nonneg l) hs 2
  calc
    ∑' l : ℕ, (a l) ^ 2 ≤ (∑' l : ℕ, a l) ^ 2 := hle
    _ = ((1 - b)⁻¹ ^ k) ^ 2 := by rw [tsum_choose_mul_pow hk hb0 hb1]
    _ = (1 - b)⁻¹ ^ (2 * k) := by rw [← pow_mul, mul_comm]

/-!
## Part 3: Exact Radius Scaling Derivative of Hardy–Laurent Kernel Entries
-/

/-- The `(k, l)` entry of the Hardy–Laurent interaction block between disks `(z_i, r_i)` and
`(z_j, r_j)`. -/
def hlEntry (k l : ℕ) (z_j z_i : ℂ) (r_i r_j : ℝ) : ℂ :=
  ((-1 : ℂ) ^ (l - 1)) * (Nat.choose (k + l - 2) (l - 1) : ℂ) *
    (((r_i ^ ((k : ℝ) - 1 / 2) * r_j ^ ((l : ℝ) - 1 / 2) : ℝ) : ℂ)) /
    (z_j - z_i) ^ (k + l - 1)

/-- Explicit `HasDerivAt` of `hlEntry` with respect to `r_j`. -/
theorem hasDerivAt_hlEntry_rj_val (k l : ℕ) (z_j z_i : ℂ) (r_i r_j : ℝ) (hr_j : 0 < r_j) :
    HasDerivAt (fun r => hlEntry k l z_j z_i r_i r)
      (((-1 : ℂ) ^ (l - 1)) * (Nat.choose (k + l - 2) (l - 1) : ℂ) *
        ((r_i ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) / (z_j - z_i) ^ (k + l - 1) *
        ((((l : ℝ) - 1 / 2) * r_j ^ (((l : ℝ) - 1 / 2) - 1) : ℝ) : ℂ)) r_j := by
  set C : ℂ := ((-1 : ℂ) ^ (l - 1)) * (Nat.choose (k + l - 2) (l - 1) : ℂ) *
    ((r_i ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) / (z_j - z_i) ^ (k + l - 1)
  have hfun : (fun r => hlEntry k l z_j z_i r_i r) =
      fun r => C * ((r ^ ((l : ℝ) - 1 / 2) : ℝ) : ℂ) := by
    funext r
    simp only [hlEntry, C, Complex.ofReal_mul]
    ring
  rw [hfun]
  exact ((Real.hasDerivAt_rpow_const (p := (l : ℝ) - 1 / 2) (Or.inl hr_j.ne')).ofReal_comp).const_mul C

/-- Explicit `HasDerivAt` of `hlEntry` with respect to `r_i`. -/
theorem hasDerivAt_hlEntry_ri_val (k l : ℕ) (z_j z_i : ℂ) (r_i r_j : ℝ) (hr_i : 0 < r_i) :
    HasDerivAt (fun r => hlEntry k l z_j z_i r r_j)
      (((-1 : ℂ) ^ (l - 1)) * (Nat.choose (k + l - 2) (l - 1) : ℂ) *
        ((r_j ^ ((l : ℝ) - 1 / 2) : ℝ) : ℂ) / (z_j - z_i) ^ (k + l - 1) *
        ((((k : ℝ) - 1 / 2) * r_i ^ (((k : ℝ) - 1 / 2) - 1) : ℝ) : ℂ)) r_i := by
  set C : ℂ := ((-1 : ℂ) ^ (l - 1)) * (Nat.choose (k + l - 2) (l - 1) : ℂ) *
    ((r_j ^ ((l : ℝ) - 1 / 2) : ℝ) : ℂ) / (z_j - z_i) ^ (k + l - 1)
  have hfun : (fun r => hlEntry k l z_j z_i r r_j) =
      fun r => C * ((r ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) := by
    funext r
    simp only [hlEntry, C, Complex.ofReal_mul]
    ring
  rw [hfun]
  exact ((Real.hasDerivAt_rpow_const (p := (k : ℝ) - 1 / 2) (Or.inl hr_i.ne')).ofReal_comp).const_mul C

/-- Exact Euler radius-scaling derivative with respect to `r_j`:
`r_j * ∂_{r_j} hlEntry = (l - 1/2) * hlEntry`. -/
theorem hasDerivAt_hlEntry_rj (k l : ℕ) (z_j z_i : ℂ) (r_i r_j : ℝ)
    (_hr_i : 0 < r_i) (hr_j : 0 < r_j) (_hz : z_j ≠ z_i) :
    (r_j : ℂ) * deriv (fun r => hlEntry k l z_j z_i r_i r) r_j =
      (((l : ℝ) - 1 / 2 : ℝ) : ℂ) * hlEntry k l z_j z_i r_i r_j := by
  rw [(hasDerivAt_hlEntry_rj_val k l z_j z_i r_i r_j hr_j).deriv]
  have hrpow : r_j * r_j ^ (((l : ℝ) - 1 / 2) - 1) = r_j ^ ((l : ℝ) - 1 / 2) := by
    rw [mul_comm, ← Real.rpow_add_one hr_j.ne', sub_add_cancel]
  simp only [hlEntry, Complex.ofReal_mul]
  calc
    (r_j : ℂ) * (((-1 : ℂ) ^ (l - 1)) * (Nat.choose (k + l - 2) (l - 1) : ℂ) *
        ((r_i ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) / (z_j - z_i) ^ (k + l - 1) *
        ((((l : ℝ) - 1 / 2 : ℝ) : ℂ) * ((r_j ^ (((l : ℝ) - 1 / 2) - 1) : ℝ) : ℂ)))
        = (((l : ℝ) - 1 / 2 : ℝ) : ℂ) * (((-1 : ℂ) ^ (l - 1)) * (Nat.choose (k + l - 2) (l - 1) : ℂ) *
            (((r_i ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) *
              (((r_j * r_j ^ (((l : ℝ) - 1 / 2) - 1) : ℝ) : ℂ))) /
            (z_j - z_i) ^ (k + l - 1)) := by
          rw [Complex.ofReal_mul]
          ring
    _ = (((l : ℝ) - 1 / 2 : ℝ) : ℂ) * (((-1 : ℂ) ^ (l - 1)) * (Nat.choose (k + l - 2) (l - 1) : ℂ) *
          (((r_i ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * ((r_j ^ ((l : ℝ) - 1 / 2) : ℝ) : ℂ)) /
          (z_j - z_i) ^ (k + l - 1)) := by
          rw [hrpow]

/-- Exact Euler radius-scaling derivative with respect to `r_i`:
`r_i * ∂_{r_i} hlEntry = (k - 1/2) * hlEntry`. -/
theorem hasDerivAt_hlEntry_ri (k l : ℕ) (z_j z_i : ℂ) (r_i r_j : ℝ)
    (hr_i : 0 < r_i) (_hr_j : 0 < r_j) (_hz : z_j ≠ z_i) :
    (r_i : ℂ) * deriv (fun r => hlEntry k l z_j z_i r r_j) r_i =
      (((k : ℝ) - 1 / 2 : ℝ) : ℂ) * hlEntry k l z_j z_i r_i r_j := by
  rw [(hasDerivAt_hlEntry_ri_val k l z_j z_i r_i r_j hr_i).deriv]
  have hrpow : r_i * r_i ^ (((k : ℝ) - 1 / 2) - 1) = r_i ^ ((k : ℝ) - 1 / 2) := by
    rw [mul_comm, ← Real.rpow_add_one hr_i.ne', sub_add_cancel]
  simp only [hlEntry, Complex.ofReal_mul]
  calc
    (r_i : ℂ) * (((-1 : ℂ) ^ (l - 1)) * (Nat.choose (k + l - 2) (l - 1) : ℂ) *
        ((r_j ^ ((l : ℝ) - 1 / 2) : ℝ) : ℂ) / (z_j - z_i) ^ (k + l - 1) *
        ((((k : ℝ) - 1 / 2 : ℝ) : ℂ) * ((r_i ^ (((k : ℝ) - 1 / 2) - 1) : ℝ) : ℂ)))
        = (((k : ℝ) - 1 / 2 : ℝ) : ℂ) * (((-1 : ℂ) ^ (l - 1)) * (Nat.choose (k + l - 2) (l - 1) : ℂ) *
            ((((r_i * r_i ^ (((k : ℝ) - 1 / 2) - 1) : ℝ) : ℂ)) *
              ((r_j ^ ((l : ℝ) - 1 / 2) : ℝ) : ℂ)) /
            (z_j - z_i) ^ (k + l - 1)) := by
          rw [Complex.ofReal_mul]
          ring
    _ = (((k : ℝ) - 1 / 2 : ℝ) : ℂ) * (((-1 : ℂ) ^ (l - 1)) * (Nat.choose (k + l - 2) (l - 1) : ℂ) *
          (((r_i ^ ((k : ℝ) - 1 / 2) : ℝ) : ℂ) * ((r_j ^ ((l : ℝ) - 1 / 2) : ℝ) : ℂ)) /
          (z_j - z_i) ^ (k + l - 1)) := by
          rw [hrpow]

end

end AnalyticCapacitySubadditivity
