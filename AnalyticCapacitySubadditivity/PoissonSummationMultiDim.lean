import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Analysis.Matrix.PosDef
import AnalyticCapacitySubadditivity.ThetaCharacteristics
import AnalyticCapacitySubadditivity.LatticeGaussianRSD

/-!
# Multi-Dimensional Gaussian Poisson Summation

This module proves the exact `g`-dimensional Gaussian Poisson summation identity bridging
`riemannTheta` (from `ThetaCharacteristics.lean`) to `latticeGaussian` (from
`LatticeGaussianRSD.lean`) for every dimension `g : ℕ`, every real symmetric positive definite
matrix `T : Matrix (Fin g) (Fin g) ℝ` (`hT : T.PosDef`), and every shift `x : Fin g → ℝ`:
$$\Theta\begin{bmatrix}0 \\ 0\end{bmatrix}(x; iT)
  = (\det T)^{-1/2} \sum_{n \in \mathbb{Z}^g} \exp\bigl(-\pi (n + x)^T T^{-1} (n + x)\bigr).$$

The proof proceeds by induction on the dimension `g`, combining Mathlib's 1D Gaussian Poisson
summation formula `Complex.tsum_exp_neg_quadratic` with the Schur complement decomposition of `T`
and `T⁻¹`.

As immediate consequences we obtain:
1. `theta_zero_eq_det_inv_sqrt_mul_latticeGaussian`: exact `g`-dimensional Poisson summation;
2. `riemannTheta_zero_re_pos`: strict positivity of the real part on `ℝ^g`;
3. `theta_log_hessian_eq_latticeGaussian`: exact equality of the second directional derivatives of
   `log Θ(u + t w; iT)` and `log latticeGaussian T⁻¹ (u + t w)` at `t = 0`;
4. `theta_log_hessian_ge_zero`: minimization of the Hessian of `log Θ(·; iT)` at the origin;
5. `theta_log_hessian_eq_var`, `theta_log_hessian_sub_zero_eq_var_sub`, and
   `theta_log_hessian_sub_zero_nonneg`: exact covariance difference identity.
-/

open Complex Matrix Filter Topology
open scoped Real BigOperators

namespace AnalyticCapacitySubadditivity

/-! ### Section 1: Schur Complement Algebra for Positive Definite Matrices -/

/-- Schur complement of the top-left entry `T 0 0` in a `(g + 1) × (g + 1)` real matrix `T`. -/
noncomputable def schurComp {g : ℕ} (T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) :
    Matrix (Fin g) (Fin g) ℝ :=
  Matrix.of fun i j => T i.succ j.succ - (T 0 0)⁻¹ * T 0 i.succ * T 0 j.succ

/-- Equivalence splitting `Fin (g + 1)` into `Unit ⊕ Fin g` (index `0` vs. `Fin.succ`). -/
def finSuccSplitEquiv (g : ℕ) : Unit ⊕ Fin g ≃ Fin (g + 1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (Sum.inl ()) Sum.inr
  left_inv := by
    rintro (⟨⟩ | j) <;> rfl
  right_inv := by
    intro i
    exact Fin.cases rfl (fun _ => rfl) i

lemma posDef_symm_entry {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (i j : Fin g) : T j i = T i j := by
  have h := congrFun (congrFun (transpose_eq_self_of_posDef hT) i) j
  simpa [Matrix.transpose_apply] using h

lemma quadForm_eq_double_sum {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℝ) :
    quadForm T v = ∑ i : Fin g, ∑ j : Fin g, T i j * v i * v j := by
  unfold quadForm
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quadForm_fin_cons {g : ℕ} {T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hT : T.PosDef)
    (c : ℝ) (v : Fin g → ℝ) :
    quadForm T (Fin.cons c v) =
      T 0 0 * c ^ 2 + 2 * c * (∑ j : Fin g, T 0 j.succ * v j) +
        quadForm (T.submatrix Fin.succ Fin.succ) v := by
  rw [quadForm_eq_double_sum T (Fin.cons c v),
    quadForm_eq_double_sum (T.submatrix Fin.succ Fin.succ) v]
  simp only [Matrix.submatrix_apply]
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.sum_univ_succ, Finset.sum_add_distrib]
  have hcross : (∑ i : Fin g, T i.succ 0 * v i * c) = ∑ j : Fin g, T 0 j.succ * c * v j := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [posDef_symm_entry hT 0 j.succ]
    ring
  have hmul : (∑ j : Fin g, T 0 j.succ * c * v j) = c * ∑ j : Fin g, T 0 j.succ * v j := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hcross, hmul]
  ring

lemma quadForm_schurComp {g : ℕ} (T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ) (v : Fin g → ℝ) :
    quadForm (schurComp T) v =
      quadForm (T.submatrix Fin.succ Fin.succ) v -
        (T 0 0)⁻¹ * (∑ j : Fin g, T 0 j.succ * v j) ^ 2 := by
  rw [quadForm_eq_double_sum (schurComp T) v,
    quadForm_eq_double_sum (T.submatrix Fin.succ Fin.succ) v]
  simp only [schurComp, Matrix.of_apply, Matrix.submatrix_apply]
  have hsplit : (∑ i : Fin g, ∑ j : Fin g,
      (T i.succ j.succ - (T 0 0)⁻¹ * T 0 i.succ * T 0 j.succ) * v i * v j) =
      (∑ i : Fin g, ∑ j : Fin g, T i.succ j.succ * v i * v j) -
        ∑ i : Fin g, ∑ j : Fin g, (T 0 0)⁻¹ * T 0 i.succ * T 0 j.succ * v i * v j := by
    simp only [sub_mul, Finset.sum_sub_distrib]
  rw [hsplit]
  congr 1
  rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quadForm_fin_cons_schur {g : ℕ} {T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hT : T.PosDef)
    (c : ℝ) (v : Fin g → ℝ) :
    quadForm T (Fin.cons c v) =
      T 0 0 * (c + (T 0 0)⁻¹ * ∑ j : Fin g, T 0 j.succ * v j) ^ 2 +
        quadForm (schurComp T) v := by
  have ha : T 0 0 ≠ 0 := (hT.diag_pos (i := 0)).ne'
  rw [quadForm_fin_cons hT c v, quadForm_schurComp T v]
  field_simp [ha]
  ring

lemma schurComp_posDef {g : ℕ} {T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hT : T.PosDef) :
    (schurComp T).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, schurComp, Matrix.of_apply]
    rw [posDef_symm_entry hT i.succ j.succ]
    ring
  · intro v hv
    let c : ℝ := -(T 0 0)⁻¹ * ∑ j : Fin g, T 0 j.succ * v j
    let w : Fin (g + 1) → ℝ := Fin.cons c v
    have hw : w ≠ 0 := by
      intro h0
      apply hv
      ext j
      have := congrFun h0 j.succ
      simpa [w] using this
    have hpos : 0 < quadForm T w := by
      simpa [quadForm] using hT.dotProduct_mulVec_pos hw
    have heq : quadForm T w = quadForm (schurComp T) v := by
      rw [quadForm_fin_cons_schur hT c v]
      have hzero : c + (T 0 0)⁻¹ * ∑ j : Fin g, T 0 j.succ * v j = 0 := by
        simp [c]
      rw [hzero]
      ring
    rw [heq] at hpos
    simpa [quadForm] using hpos

lemma det_eq_topLeft_mul_det_schurComp {g : ℕ} {T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ}
    (hT : T.PosDef) :
    T.det = T 0 0 * (schurComp T).det := by
  have ha : T 0 0 ≠ 0 := (hT.diag_pos (i := 0)).ne'
  let A : Matrix Unit Unit ℝ := Matrix.of fun _ _ => T 0 0
  let B : Matrix Unit (Fin g) ℝ := Matrix.of fun _ j => T 0 j.succ
  let C : Matrix (Fin g) Unit ℝ := Matrix.of fun i _ => T i.succ 0
  let D : Matrix (Fin g) (Fin g) ℝ := Matrix.of fun i j => T i.succ j.succ
  let _ : Invertible A :=
    { invOf := Matrix.of fun _ _ => (T 0 0)⁻¹
      invOf_mul_self := by
        ext ⟨⟩ ⟨⟩
        simp [A, Matrix.mul_apply, inv_mul_cancel₀ ha]
      mul_invOf_self := by
        ext ⟨⟩ ⟨⟩
        simp [A, Matrix.mul_apply, mul_inv_cancel₀ ha] }
  have hsub : T.submatrix (finSuccSplitEquiv g) (finSuccSplitEquiv g) =
      Matrix.fromBlocks A B C D := by
    ext x y
    rcases x with ⟨⟩ | i <;> rcases y with ⟨⟩ | j <;>
      simp [finSuccSplitEquiv, A, B, C, D]
  have hdet_eq : T.det = (Matrix.fromBlocks A B C D).det := by
    rw [← hsub, Matrix.det_submatrix_equiv_self]
  rw [hdet_eq, Matrix.det_fromBlocks₁₁ A B C D]
  have hAdet : A.det = T 0 0 := by
    rw [Matrix.det_unique]
    rfl
  have hS : D - C * ⅟A * B = schurComp T := by
    ext i j
    simp only [Matrix.sub_apply, Matrix.mul_apply, Fintype.sum_unique, D, C, B, schurComp,
      Matrix.of_apply]
    change T i.succ j.succ - T i.succ 0 * (T 0 0)⁻¹ * T 0 j.succ =
      T i.succ j.succ - (T 0 0)⁻¹ * T 0 i.succ * T 0 j.succ
    rw [posDef_symm_entry hT 0 i.succ]
    ring
  rw [hAdet, hS]

lemma quadForm_inv_fin_cons {g : ℕ} {T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℝ} (hT : T.PosDef)
    (y₀ : ℝ) (y' : Fin g → ℝ) :
    quadForm T⁻¹ (Fin.cons y₀ y') =
      (T 0 0)⁻¹ * y₀ ^ 2 +
        quadForm (schurComp T)⁻¹ (fun j => y' j - (T 0 0)⁻¹ * y₀ * T 0 j.succ) := by
  have ha : T 0 0 ≠ 0 := (hT.diag_pos (i := 0)).ne'
  have hS : (schurComp T).PosDef := schurComp_posDef hT
  let z : Fin g → ℝ := fun j => y' j - (T 0 0)⁻¹ * y₀ * T 0 j.succ
  let u' : Fin g → ℝ := (schurComp T)⁻¹.mulVec z
  let u₀ : ℝ := (T 0 0)⁻¹ * (y₀ - ∑ j : Fin g, T 0 j.succ * u' j)
  let u : Fin (g + 1) → ℝ := Fin.cons u₀ u'
  have hSu' : (schurComp T).mulVec u' = z := by
    simp only [u', Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv (schurComp T) ((schurComp T).isUnit_iff_isUnit_det.mp hS.isUnit),
      Matrix.one_mulVec]
  have hTu : T.mulVec u = Fin.cons y₀ y' := by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, Fin.cons_zero, Fin.cons_succ]
      simp only [u₀]
      field_simp [ha]
      ring
    · intro k
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, u, Fin.cons_zero, Fin.cons_succ]
      have hSk : (∑ j : Fin g, (schurComp T) k j * u' j) = z k := by
        simpa [Matrix.mulVec, dotProduct] using congrFun hSu' k
      have hSk' : (∑ j : Fin g, T k.succ j.succ * u' j) -
          (T 0 0)⁻¹ * T 0 k.succ * (∑ j : Fin g, T 0 j.succ * u' j) = z k := by
        rw [← hSk]
        simp only [schurComp, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [posDef_symm_entry hT 0 k.succ]
      have hterm : T 0 k.succ * u₀ =
          (T 0 0)⁻¹ * y₀ * T 0 k.succ -
            (T 0 0)⁻¹ * T 0 k.succ * (∑ j : Fin g, T 0 j.succ * u' j) := by
        simp only [u₀]
        ring
      rw [hterm]
      have hz : z k = y' k - (T 0 0)⁻¹ * y₀ * T 0 k.succ := rfl
      linarith
  have hinv : T⁻¹.mulVec (Fin.cons y₀ y') = u := by
    rw [← hTu, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul T (T.isUnit_iff_isUnit_det.mp hT.isUnit),
      Matrix.one_mulVec]
  change (Fin.cons y₀ y') ⬝ᵥ T⁻¹.mulVec (Fin.cons y₀ y') = _
  rw [hinv]
  simp only [dotProduct, Fin.sum_univ_succ, u, Fin.cons_zero, Fin.cons_succ]
  have hquadS : quadForm (schurComp T)⁻¹ z = ∑ j : Fin g, z j * u' j := rfl
  rw [hquadS]
  have hsum : ∑ j : Fin g, z j * u' j =
      (∑ j : Fin g, y' j * u' j) -
        (T 0 0)⁻¹ * y₀ * ∑ j : Fin g, T 0 j.succ * u' j := by
    simp only [z, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hsum]
  simp only [u₀]
  ring

/-! ### Section 2: 1D Complex Gaussian Poisson Wrapper and Summability -/

lemma thetaTerm_zero_real {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ)
    (m : Fin g → ℤ) :
    thetaTerm (fun _ => false) (fun _ => false) T (fun i => (x i : ℂ)) m =
      Complex.exp (-(Real.pi : ℂ) * (quadForm T (fun i => (m i : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((∑ i : Fin g, (m i : ℝ) * x i : ℝ) : ℂ)) := by
  simp only [thetaTerm, halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero]
  congr 1
  have hq : quadFormC T (fun i => (m i : ℂ)) = (quadForm T (fun i => (m i : ℝ)) : ℂ) := by
    have h1 := quadFormC_ofReal T (fun i => (m i : ℝ))
    have h2 := quadFormR_eq_dotProduct_mulVec T (fun i => (m i : ℝ))
    simpa only [Complex.ofReal_intCast, h2, quadForm] using h1
  rw [hq]
  push_cast
  rfl

lemma tsum_int_cexp_neg_quadratic_real {a : ℝ} (ha : 0 < a) (s x₀ : ℝ) :
    (∑' m₀ : ℤ, Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (m₀ : ℂ) ^ 2 +
      2 * (Real.pi : ℂ) * (-(s : ℂ) + Complex.I * (x₀ : ℂ)) * (m₀ : ℂ))) =
      (((Real.sqrt a)⁻¹ : ℝ) : ℂ) *
        ∑' n₀ : ℤ, Complex.exp (-(Real.pi : ℂ) * ((a⁻¹ : ℝ) : ℂ) * ((n₀ : ℂ) + (x₀ : ℂ)) ^ 2 +
          (Real.pi : ℂ) * ((a⁻¹ : ℝ) : ℂ) * (s : ℂ) ^ 2 -
          2 * (Real.pi : ℂ) * Complex.I * ((a⁻¹ : ℝ) : ℂ) * ((n₀ : ℂ) + (x₀ : ℂ)) * (s : ℂ)) := by
  have ha' : 0 < (a : ℂ).re := by simpa using ha
  have h1 := Complex.tsum_exp_neg_quadratic ha' (-(s : ℂ) + Complex.I * (x₀ : ℂ))
  have hcoeff : 1 / (a : ℂ) ^ (1 / 2 : ℂ) = (((Real.sqrt a)⁻¹ : ℝ) : ℂ) := by
    have hhalf : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, ← Complex.ofReal_cpow ha.le, ← Real.sqrt_eq_rpow, one_div, Complex.ofReal_inv]
  rw [hcoeff] at h1
  rw [h1]
  congr 1
  rw [← (Equiv.neg ℤ).tsum_eq]
  refine tsum_congr fun n₀ => ?_
  simp only [Equiv.neg_apply, Int.cast_neg]
  congr 1
  have hin : (-(n₀ : ℂ) + Complex.I * (-(s : ℂ) + Complex.I * (x₀ : ℂ))) =
      -((n₀ : ℂ) + (x₀ : ℂ) + Complex.I * (s : ℂ)) := by
    calc -(n₀ : ℂ) + Complex.I * (-(s : ℂ) + Complex.I * (x₀ : ℂ))
        = -(n₀ : ℂ) - Complex.I * (s : ℂ) + Complex.I ^ 2 * (x₀ : ℂ) := by ring
      _ = -((n₀ : ℂ) + (x₀ : ℂ) + Complex.I * (s : ℂ)) := by rw [Complex.I_sq]; ring
  rw [hin, div_eq_mul_inv, Complex.ofReal_inv]
  calc -(Real.pi : ℂ) * (a : ℂ)⁻¹ * (-((n₀ : ℂ) + (x₀ : ℂ) + Complex.I * (s : ℂ))) ^ 2
      = -(Real.pi : ℂ) * (a : ℂ)⁻¹ * (((n₀ : ℂ) + (x₀ : ℂ)) ^ 2 +
          2 * Complex.I * ((n₀ : ℂ) + (x₀ : ℂ)) * (s : ℂ) + Complex.I ^ 2 * (s : ℂ) ^ 2) := by ring
    _ = -(Real.pi : ℂ) * (a : ℂ)⁻¹ * ((n₀ : ℂ) + (x₀ : ℂ)) ^ 2 +
          (Real.pi : ℂ) * (a : ℂ)⁻¹ * (s : ℂ) ^ 2 -
          2 * (Real.pi : ℂ) * Complex.I * (a : ℂ)⁻¹ * ((n₀ : ℂ) + (x₀ : ℂ)) * (s : ℂ) := by
        rw [Complex.I_sq]; ring

lemma summable_int_exp_neg_mul_add_sq {α : ℝ} (hα : 0 < α) (x₀ : ℝ) :
    Summable (fun n₀ : ℤ => Real.exp (-α * ((n₀ : ℝ) + x₀) ^ 2)) := by
  have hα2 : 0 < α / 2 := by positivity
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n₀ => ?_)
    ((summable_int_exp_neg_mul_sq hα2).mul_left (Real.exp (α * x₀ ^ 2)))
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have hsq := add_sq_ge_half_sub (n₀ : ℝ) x₀
  nlinarith

/-! ### Section 3: Multi-Dimensional Gaussian Poisson Summation -/

/-- Exact `g`-dimensional Gaussian Poisson summation formula connecting the zero-characteristic
Riemann theta function `riemannTheta 0 0 T x` to `latticeGaussian T⁻¹ x`. -/
theorem theta_zero_eq_det_inv_sqrt_mul_latticeGaussian
    {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef) (x : Fin g → ℝ) :
    riemannTheta (fun _ => false) (fun _ => false) T (fun i => (x i : ℂ)) =
      (((Real.sqrt T.det)⁻¹ * latticeGaussian T⁻¹ x : ℝ) : ℂ) := by
  induction g with
  | zero =>
    have hL : riemannTheta (fun _ => false) (fun _ => false) T (fun i => (x i : ℂ)) = 1 := by
      unfold riemannTheta
      rw [tsum_fintype, Fintype.sum_unique]
      rw [thetaTerm_zero_real]
      simp [quadForm]
    have hR : latticeGaussian T⁻¹ x = 1 := by
      unfold latticeGaussian
      rw [tsum_fintype, Fintype.sum_unique]
      simp [quadForm]
    rw [hL, hR, Matrix.det_isEmpty]
    simp
  | succ g ih =>
    let a : ℝ := T 0 0
    have ha : 0 < a := hT.diag_pos (i := 0)
    let S : Matrix (Fin g) (Fin g) ℝ := schurComp T
    have hS : S.PosDef := schurComp_posDef hT
    let D : Matrix (Fin g) (Fin g) ℝ := T.submatrix Fin.succ Fin.succ
    let x₀ : ℝ := x 0
    let x' : Fin g → ℝ := fun j => x j.succ
    let s : (Fin g → ℤ) → ℝ := fun m' => ∑ j : Fin g, T 0 j.succ * (m' j : ℝ)
    let xShift : ℤ → Fin g → ℝ := fun n₀ j => x' j - a⁻¹ * ((n₀ : ℝ) + x₀) * T 0 j.succ
    let F : (Fin g → ℤ) → ℤ → ℂ := fun m' n₀ =>
      Complex.exp (-(Real.pi : ℂ) * ((a⁻¹ : ℝ) : ℂ) * ((n₀ : ℂ) + (x₀ : ℂ)) ^ 2 -
        (Real.pi : ℂ) * (quadForm S (fun j => (m' j : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I *
          ((∑ j : Fin g, (m' j : ℝ) * xShift n₀ j : ℝ) : ℂ))
    -- Step 1: Split the `Fin (g + 1) → ℤ` theta sum into `m' : Fin g → ℤ` and `m₀ : ℤ`.
    let eSplit : (Fin g → ℤ) × ℤ ≃ (Fin (g + 1) → ℤ) :=
      (Equiv.prodComm (Fin g → ℤ) ℤ).trans (Fin.consEquiv (fun _ : Fin (g + 1) => ℤ))
    have hsumm_theta : Summable (fun p : (Fin g → ℤ) × ℤ =>
        thetaTerm (fun _ => false) (fun _ => false) T (fun i => (x i : ℂ)) (eSplit p)) :=
      eSplit.summable_iff.mpr
        (summable_riemannTheta (fun _ => false) (fun _ => false) hT (fun i => (x i : ℂ)))
    have hstep1 : riemannTheta (fun _ => false) (fun _ => false) T (fun i => (x i : ℂ)) =
        ∑' m' : Fin g → ℤ, ∑' m₀ : ℤ,
          thetaTerm (fun _ => false) (fun _ => false) T (fun i => (x i : ℂ)) (Fin.cons m₀ m') := by
      unfold riemannTheta
      rw [← eSplit.tsum_eq, hsumm_theta.tsum_prod]
      rfl
    -- Step 2: Apply 1D Poisson summation to the inner `m₀ : ℤ` sum for each `m'`.
    have hstep2 : ∀ m' : Fin g → ℤ,
        (∑' m₀ : ℤ, thetaTerm (fun _ => false) (fun _ => false) T (fun i => (x i : ℂ))
            (Fin.cons m₀ m')) =
          (((Real.sqrt a)⁻¹ : ℝ) : ℂ) * ∑' n₀ : ℤ, F m' n₀ := by
      intro m'
      let C : ℂ := Complex.exp (-(Real.pi : ℂ) * (quadForm D (fun j => (m' j : ℝ)) : ℂ) +
        2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin g, (m' j : ℝ) * x' j : ℝ) : ℂ))
      have hfactor : ∀ m₀ : ℤ,
          thetaTerm (fun _ => false) (fun _ => false) T (fun i => (x i : ℂ)) (Fin.cons m₀ m') =
            C * Complex.exp (-(Real.pi : ℂ) * (a : ℂ) * (m₀ : ℂ) ^ 2 +
              2 * (Real.pi : ℂ) * (-(s m' : ℂ) + Complex.I * (x₀ : ℂ)) * (m₀ : ℂ)) := by
        intro m₀
        rw [thetaTerm_zero_real, ← Complex.exp_add]
        congr 1
        have hvec : (fun i : Fin (g + 1) => ((Fin.cons (α := fun _ => ℤ) m₀ m' i : ℤ) : ℝ)) =
            Fin.cons (m₀ : ℝ) (fun j => (m' j : ℝ)) := by
          ext i
          refine Fin.cases ?_ ?_ i <;> simp
        rw [hvec, quadForm_fin_cons hT (m₀ : ℝ) (fun j => (m' j : ℝ)), Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ]
        change _ = -(Real.pi : ℂ) * (quadForm D (fun j => (m' j : ℝ)) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I * ((∑ j : Fin g, (m' j : ℝ) * x' j : ℝ) : ℂ) +
          (-(Real.pi : ℂ) * (a : ℂ) * (m₀ : ℂ) ^ 2 +
            2 * (Real.pi : ℂ) * (-(s m' : ℂ) + Complex.I * (x₀ : ℂ)) * (m₀ : ℂ))
        simp only [a, D, x₀, x', s]
        push_cast
        ring
      simp_rw [hfactor]
      rw [tsum_mul_left, tsum_int_cexp_neg_quadratic_real ha (s m') x₀]
      rw [← mul_assoc, mul_comm C (((Real.sqrt a)⁻¹ : ℝ) : ℂ), mul_assoc, ← tsum_mul_left]
      congr 1
      refine tsum_congr fun n₀ => ?_
      simp only [C, F, ← Complex.exp_add]
      congr 1
      have hS_eq : quadForm S (fun j => (m' j : ℝ)) =
          quadForm D (fun j => (m' j : ℝ)) - a⁻¹ * (s m') ^ 2 :=
        quadForm_schurComp T (fun j => (m' j : ℝ))
      have hlin : (∑ j : Fin g, (m' j : ℝ) * xShift n₀ j) =
          (∑ j : Fin g, (m' j : ℝ) * x' j) - a⁻¹ * ((n₀ : ℝ) + x₀) * s m' := by
        simp only [xShift, mul_sub, Finset.sum_sub_distrib, s, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        ring
      rw [hS_eq, hlin]
      push_cast
      ring
    -- Step 3: Establish joint summability of `F` on `(Fin g → ℤ) × ℤ` and swap the sums.
    have hF_norm : ∀ p : (Fin g → ℤ) × ℤ,
        ‖Function.uncurry F p‖ =
          Real.exp (-Real.pi * quadForm S (fun j => (p.1 j : ℝ))) *
            Real.exp (-Real.pi * a⁻¹ * ((p.2 : ℝ) + x₀) ^ 2) := by
      rintro ⟨m', n₀⟩
      simp only [Function.uncurry, F, Complex.norm_exp, ← Real.exp_add]
      congr 1
      have hre : (-(Real.pi : ℂ) * ((a⁻¹ : ℝ) : ℂ) * ((n₀ : ℂ) + (x₀ : ℂ)) ^ 2 -
          (Real.pi : ℂ) * (quadForm S (fun j => (m' j : ℝ)) : ℂ) +
          2 * (Real.pi : ℂ) * Complex.I *
            ((∑ j : Fin g, (m' j : ℝ) * xShift n₀ j : ℝ) : ℂ)).re =
          -Real.pi * a⁻¹ * ((n₀ : ℝ) + x₀) ^ 2 -
            Real.pi * quadForm S (fun j => (m' j : ℝ)) := by
        have h1 : -(Real.pi : ℂ) * ((a⁻¹ : ℝ) : ℂ) * ((n₀ : ℂ) + (x₀ : ℂ)) ^ 2 -
            (Real.pi : ℂ) * (quadForm S (fun j => (m' j : ℝ)) : ℂ) =
            ((-Real.pi * a⁻¹ * ((n₀ : ℝ) + x₀) ^ 2 -
              Real.pi * quadForm S (fun j => (m' j : ℝ)) : ℝ) : ℂ) := by
          push_cast
          ring
        have h2 : 2 * (Real.pi : ℂ) * Complex.I *
            ((∑ j : Fin g, (m' j : ℝ) * xShift n₀ j : ℝ) : ℂ) =
            Complex.I * ((2 * Real.pi * ∑ j : Fin g, (m' j : ℝ) * xShift n₀ j : ℝ) : ℂ) := by
          push_cast
          ring
        rw [h1, h2, Complex.add_re, Complex.ofReal_re, Complex.I_mul_re, Complex.ofReal_im]
        ring
      rw [hre]
      ring
    have hsumm_m' : Summable (fun m' : Fin g → ℤ =>
        ‖Real.exp (-Real.pi * quadForm S (fun j => (m' j : ℝ)))‖) := by
      simpa using (summable_latticeGaussian hS 0).norm
    have hsumm_n₀ : Summable (fun n₀ : ℤ =>
        ‖Real.exp (-Real.pi * a⁻¹ * ((n₀ : ℝ) + x₀) ^ 2)‖) := by
      have hα : 0 < Real.pi * a⁻¹ := by positivity
      simpa [neg_mul] using (summable_int_exp_neg_mul_add_sq hα x₀).norm
    have hF_summable : Summable (Function.uncurry F) := by
      refine Summable.of_norm ?_
      have hprod := summable_mul_of_summable_norm hsumm_m' hsumm_n₀
      simpa only [hF_norm] using hprod
    -- Step 4: Apply the induction hypothesis to the inner `m'` sum for each `n₀`.
    have hstep4 : ∀ n₀ : ℤ,
        (∑' m' : Fin g → ℤ, F m' n₀) =
          (((Real.sqrt S.det)⁻¹ : ℝ) : ℂ) *
            ((∑' n' : Fin g → ℤ,
              Real.exp (-Real.pi *
                quadForm T⁻¹ (fun i =>
                  ((Fin.cons (α := fun _ => ℤ) n₀ n' i : ℤ) : ℝ) + x i)) : ℝ) : ℂ) := by
      intro n₀
      have hF_split : ∀ m' : Fin g → ℤ,
          F m' n₀ =
            ((Real.exp (-Real.pi * a⁻¹ * ((n₀ : ℝ) + x₀) ^ 2) : ℝ) : ℂ) *
              thetaTerm (fun _ => false) (fun _ => false) S
                (fun j => (xShift n₀ j : ℂ)) m' := by
        intro m'
        rw [thetaTerm_zero_real, Complex.ofReal_exp, ← Complex.exp_add]
        simp only [F]
        congr 1
        push_cast
        ring
      simp_rw [hF_split]
      rw [tsum_mul_left]
      change ((Real.exp (-Real.pi * a⁻¹ * ((n₀ : ℝ) + x₀) ^ 2) : ℝ) : ℂ) *
          riemannTheta (fun _ => false) (fun _ => false) S (fun j => (xShift n₀ j : ℂ)) = _
      rw [ih hS (xShift n₀)]
      rw [Complex.ofReal_mul, ← mul_assoc,
        mul_comm ((Real.exp (-Real.pi * a⁻¹ * ((n₀ : ℝ) + x₀) ^ 2) : ℝ) : ℂ)
          (((Real.sqrt S.det)⁻¹ : ℝ) : ℂ),
        mul_assoc]
      congr 1
      rw [← Complex.ofReal_mul]
      congr 1
      unfold latticeGaussian
      rw [← tsum_mul_left]
      refine tsum_congr fun n' => ?_
      rw [← Real.exp_add]
      congr 1
      have hcons : (fun i : Fin (g + 1) =>
            ((Fin.cons (α := fun _ => ℤ) n₀ n' i : ℤ) : ℝ) + x i) =
          Fin.cons ((n₀ : ℝ) + x₀) (fun j => (n' j : ℝ) + x' j) := by
        ext i
        refine Fin.cases ?_ ?_ i <;> simp [x₀, x']
      rw [hcons, quadForm_inv_fin_cons hT ((n₀ : ℝ) + x₀) (fun j => (n' j : ℝ) + x' j)]
      have harg : (fun j : Fin g => (n' j : ℝ) + xShift n₀ j) =
          (fun j : Fin g => ((n' j : ℝ) + x' j) - (T 0 0)⁻¹ * ((n₀ : ℝ) + x₀) * T 0 j.succ) := by
        ext j
        simp only [xShift, a]
        ring
      rw [harg]
      simp only [a, S]
      ring
    -- Step 5: Assemble the factors and recombine `(n₀, n')` into `n : Fin (g + 1) → ℤ`.
    rw [hstep1]
    simp_rw [hstep2]
    rw [tsum_mul_left, ← hF_summable.tsum_comm]
    simp_rw [hstep4]
    rw [tsum_mul_left, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_tsum]
    rw [← Complex.ofReal_mul]
    congr 1
    have hdet : (Real.sqrt a)⁻¹ * (Real.sqrt S.det)⁻¹ = (Real.sqrt T.det)⁻¹ := by
      rw [det_eq_topLeft_mul_det_schurComp hT, Real.sqrt_mul ha.le, mul_inv]
    rw [hdet]
    congr 1
    let eCons : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (g + 1) => ℤ)
    have hsumm_lat : Summable (fun p : ℤ × (Fin g → ℤ) =>
        Real.exp (-Real.pi * quadForm T⁻¹ (fun i => ((eCons p i : ℤ) : ℝ) + x i))) :=
      eCons.summable_iff.mpr (summable_latticeGaussian hT.inv x)
    change ∑' (n₀ : ℤ) (n' : Fin g → ℤ),
        Real.exp (-Real.pi * quadForm T⁻¹ (fun i => ((eCons (n₀, n') i : ℤ) : ℝ) + x i)) = _
    rw [← hsumm_lat.tsum_prod]
    exact eCons.tsum_eq (fun n : Fin (g + 1) → ℤ =>
      Real.exp (-Real.pi * quadForm T⁻¹ (fun i => (n i : ℝ) + x i)))

/-! ### Section 4: Positivity and Log-Theta Hessian Dominance -/

lemma riemannTheta_zero_re_eq {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (x : Fin g → ℝ) :
    (riemannTheta (fun _ => false) (fun _ => false) T (fun i => (x i : ℂ))).re =
      (Real.sqrt T.det)⁻¹ * latticeGaussian T⁻¹ x := by
  rw [theta_zero_eq_det_inv_sqrt_mul_latticeGaussian hT x, Complex.ofReal_re]

/-- The real part of the zero-characteristic Riemann theta function on `ℝ^g` is strictly positive. -/
theorem riemannTheta_zero_re_pos {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (x : Fin g → ℝ) :
    0 < (riemannTheta (fun _ => false) (fun _ => false) T (fun i => (x i : ℂ))).re := by
  rw [riemannTheta_zero_re_eq hT x]
  exact mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hT.det_pos)) (latticeGaussian_pos hT.inv x)

/-- Along every real line `u + t • w`, the second derivative of `log (Re Θ(u + t w; iT))` at
`t = 0` equals the second derivative of `log (latticeGaussian T⁻¹ (u + t w))` at `t = 0`. -/
theorem theta_log_hessian_eq_latticeGaussian {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ}
    (hT : T.PosDef) (u w : Fin g → ℝ) :
    deriv (deriv (fun t : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun i => ((u + t • w) i : ℂ))).re)) 0 =
      deriv (deriv (fun t : ℝ => Real.log (latticeGaussian T⁻¹ (u + t • w)))) 0 := by
  have hfn : (fun t : ℝ =>
      Real.log (riemannTheta (fun _ => false) (fun _ => false) T
        (fun i => ((u + t • w) i : ℂ))).re) =
      fun t : ℝ =>
        Real.log (Real.sqrt T.det)⁻¹ + Real.log (latticeGaussian T⁻¹ (u + t • w)) := by
    ext t
    rw [riemannTheta_zero_re_eq hT (u + t • w)]
    exact Real.log_mul (inv_pos.mpr (Real.sqrt_pos.mpr hT.det_pos)).ne'
      (latticeGaussian_pos hT.inv (u + t • w)).ne'
  rw [hfn, deriv_const_add']

/-- The Hessian of `log (Re Θ(·; iT))` is minimized at the origin `0`. -/
theorem theta_log_hessian_ge_zero {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u w : Fin g → ℝ) :
    deriv (deriv (fun t : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun i => ((0 + t • w) i : ℂ))).re)) 0 ≤
      deriv (deriv (fun t : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun i => ((u + t • w) i : ℂ))).re)) 0 := by
  rw [theta_log_hessian_eq_latticeGaussian hT 0 w,
    theta_log_hessian_eq_latticeGaussian hT u w]
  exact hessian_log_latticeGaussian_ge_zero hT.inv u w

/-- Exact variance formula for the directional Hessian of `log (Re Θ(u; iT))`. -/
theorem theta_log_hessian_eq_var {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (u w : Fin g → ℝ) :
    deriv (deriv (fun t : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun i => ((u + t • w) i : ℂ))).re)) 0 =
      -2 * Real.pi * quadForm T⁻¹ w +
        4 * Real.pi ^ 2 *
          latticeGaussianVar T⁻¹ u (fun n => dotProduct w (T⁻¹.mulVec (fun i => (n i : ℝ)))) := by
  rw [theta_log_hessian_eq_latticeGaussian hT u w]
  exact second_deriv_log_latticeGaussian_slice hT.inv u w

/-- Exact covariance difference identity expressing `ΔHess log Θ(u | iT)` as `4π²` times the
difference of lattice Gaussian variances at `u` and `0`. -/
theorem theta_log_hessian_sub_zero_eq_var_sub {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ}
    (hT : T.PosDef) (u w : Fin g → ℝ) :
    deriv (deriv (fun t : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun i => ((u + t • w) i : ℂ))).re)) 0 -
      deriv (deriv (fun t : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun i => ((0 + t • w) i : ℂ))).re)) 0 =
      4 * Real.pi ^ 2 *
        (latticeGaussianVar T⁻¹ u (fun n => dotProduct w (T⁻¹.mulVec (fun i => (n i : ℝ)))) -
          latticeGaussianVar T⁻¹ 0 (fun n => dotProduct w (T⁻¹.mulVec (fun i => (n i : ℝ))))) := by
  rw [theta_log_hessian_eq_var hT u w, theta_log_hessian_eq_var hT 0 w]
  ring

/-- Nonnegativity of `ΔHess log Θ(u | iT)`. -/
theorem theta_log_hessian_sub_zero_nonneg {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ}
    (hT : T.PosDef) (u w : Fin g → ℝ) :
    0 ≤ deriv (deriv (fun t : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun i => ((u + t • w) i : ℂ))).re)) 0 -
      deriv (deriv (fun t : ℝ =>
        Real.log (riemannTheta (fun _ => false) (fun _ => false) T
          (fun i => ((0 + t • w) i : ℂ))).re)) 0 :=
  sub_nonneg.mpr (theta_log_hessian_ge_zero hT u w)

end AnalyticCapacitySubadditivity
