import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Regev–Stephens-Davidowitz Inequality and Lattice Gaussian Covariance Positivity

This module formalizes the Regev–Stephens-Davidowitz (2017) inequality for discrete (lattice)
Gaussians over `ℤ^g` associated with any real symmetric positive definite matrix `A`, together
with its second-order `C²` directional derivative consequences:
- `rsd_inequality`:
  `(latticeGaussian A u) ^ 2 * (latticeGaussian A y) ^ 2 ≤ (latticeGaussian A 0) ^ 2 * latticeGaussian A (u + y) * latticeGaussian A (u - y)`
- `log_latticeGaussian_second_diff_nonneg`: nonnegativity of the shifted second finite difference
  of `log (latticeGaussian A ·)`
- `second_deriv_log_latticeGaussian_slice`: exact identity linking the second directional
  derivative of `log (latticeGaussian A (u + t • w))` at `t = 0` to `latticeGaussianVar`
- `hessian_log_latticeGaussian_ge_zero`: Hessian comparison at `0` vs `u`
- `latticeGaussian_var_ge_zero` & `latticeGaussian_cov_ge_zero`: covariance dominance of any
  shifted lattice Gaussian over the centered lattice Gaussian.
-/

open Matrix Finset Filter Topology Set
open scoped Real

namespace AnalyticCapacitySubadditivity

/-! ### Section 1: Core Definitions and Quadratic Form Properties -/

/-- The quadratic form `v ↦ vᵀ A v` associated with a real `g × g` matrix `A`. -/
def quadForm {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℝ) : ℝ :=
  dotProduct v (A.mulVec v)

/-- The lattice Gaussian partition function `∑_{n ∈ ℤ^g} exp(-π (n + x)ᵀ A (n + x))`. -/
noncomputable def latticeGaussian {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ) : ℝ :=
  ∑' n : Fin g → ℤ, Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i))

/-- Expectation of `F : (Fin g → ℤ) → ℝ` under the lattice Gaussian measure shifted by `x`. -/
noncomputable def latticeGaussianExpect {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ)
    (F : (Fin g → ℤ) → ℝ) : ℝ :=
  (∑' n : Fin g → ℤ, Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * F n) /
    latticeGaussian A x

/-- Variance of `F : (Fin g → ℤ) → ℝ` under the lattice Gaussian measure shifted by `x`. -/
noncomputable def latticeGaussianVar {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (x : Fin g → ℝ)
    (F : (Fin g → ℤ) → ℝ) : ℝ :=
  latticeGaussianExpect A x (fun n => (F n - latticeGaussianExpect A x F) ^ 2)

lemma transpose_eq_self_of_posDef {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) :
    Aᵀ = A := by
  have hH : Aᴴ = A := hA.isHermitian
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hH

lemma dotProduct_mulVec_symm {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u v : Fin g → ℝ) :
    dotProduct u (A.mulVec v) = dotProduct v (A.mulVec u) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, transpose_eq_self_of_posDef hA,
    dotProduct_comm]

lemma quadForm_add {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u v : Fin g → ℝ) :
    quadForm A (u + v) = quadForm A u + 2 * dotProduct u (A.mulVec v) + quadForm A v := by
  unfold quadForm
  rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_mulVec_symm hA v u]
  ring

lemma quadForm_sub {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u v : Fin g → ℝ) :
    quadForm A (u - v) = quadForm A u - 2 * dotProduct u (A.mulVec v) + quadForm A v := by
  unfold quadForm
  rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
    dotProduct_mulVec_symm hA v u]
  ring

lemma quadForm_neg {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℝ) :
    quadForm A (-v) = quadForm A v := by
  unfold quadForm
  simp [Matrix.mulVec_neg]

lemma quadForm_smul {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ) (c : ℝ) (v : Fin g → ℝ) :
    quadForm A (c • v) = c ^ 2 * quadForm A v := by
  unfold quadForm
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

lemma quadForm_parallelogram {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (v₁ v₂ u y : Fin g → ℝ) :
    quadForm A (v₁ + u) + quadForm A (v₂ + y) =
      (1 / 2) * quadForm A ((v₁ + v₂) + (u + y)) + (1 / 2) * quadForm A ((v₁ - v₂) + (u - y)) := by
  have h1 : (v₁ + v₂) + (u + y) = (v₁ + u) + (v₂ + y) := by ext i; simp; ring
  have h2 : (v₁ - v₂) + (u - y) = (v₁ + u) - (v₂ + y) := by ext i; simp; ring
  rw [h1, h2, quadForm_add hA (v₁ + u) (v₂ + y), quadForm_sub hA (v₁ + u) (v₂ + y)]
  ring

/-- Coercivity lower bound for any real symmetric positive definite matrix via its smallest
eigenvalue. -/
theorem quadForm_posDef_lower_bound {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef) :
    ∃ c > 0, ∀ v : Fin g → ℝ, c * ∑ i, (v i) ^ 2 ≤ quadForm A v := by
  rcases isEmpty_or_nonempty (Fin g) with hEmpty | hNonempty
  · refine ⟨1, one_pos, fun v => ?_⟩
    simp [quadForm, dotProduct]
  · let c : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun i => hA.1.eigenvalues i)
    have hc_pos : 0 < c :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).2 (fun i _ => hA.eigenvalues_pos i)
    have hc_le : ∀ i : Fin g, c ≤ hA.1.eigenvalues i :=
      fun i => Finset.inf'_le _ (Finset.mem_univ i)
    have hsub : A - c • (1 : Matrix (Fin g) (Fin g) ℝ) =
        Unitary.conjStarAlgAut ℝ (Matrix (Fin g) (Fin g) ℝ) hA.1.eigenvectorUnitary
          (Matrix.diagonal (fun i => hA.1.eigenvalues i - c)) := by
      conv_lhs => rw [hA.1.spectral_theorem]
      rw [← map_one (Unitary.conjStarAlgAut ℝ (Matrix (Fin g) (Fin g) ℝ) hA.1.eigenvectorUnitary),
        ← map_smul, ← map_sub]
      congr 1
      ext i j
      by_cases hij : i = j <;> simp [hij, Matrix.diagonal]
    have hdiag : (Matrix.diagonal (fun i => hA.1.eigenvalues i - c)).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
      · ext i j
        by_cases hij : i = j
        · simp [hij, Matrix.diagonal]
        · simp [hij, Ne.symm hij, Matrix.diagonal]
      · simp only [star_trivial, Matrix.mulVec_diagonal, dotProduct]
        exact Finset.sum_nonneg fun i _ => by
          have h1 : 0 ≤ hA.1.eigenvalues i - c := sub_nonneg.mpr (hc_le i)
          nlinarith [sq_nonneg (x i)]
    have hM : (A - c • (1 : Matrix (Fin g) (Fin g) ℝ)).PosSemidef := by
      rw [hsub, Unitary.conjStarAlgAut_apply]
      simpa [Matrix.star_eq_conjTranspose] using
        hdiag.mul_mul_conjTranspose_same (hA.1.eigenvectorUnitary : Matrix (Fin g) (Fin g) ℝ)
    refine ⟨c, hc_pos, fun v => ?_⟩
    have hv := hM.dotProduct_mulVec_nonneg v
    have hcalc : dotProduct (star v) ((A - c • (1 : Matrix (Fin g) (Fin g) ℝ)).mulVec v) =
        quadForm A v - c * ∑ i, (v i) ^ 2 := by
      rw [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul]
      unfold quadForm
      congr 1
      congr 1
      simp only [dotProduct, sq]
    rw [hcalc] at hv
    linarith

/-! ### Section 2: Summability, Positivity, and Evenness -/

lemma summable_int_exp_neg_mul_sq {α : ℝ} (hα : 0 < α) :
    Summable (fun k : ℤ => Real.exp (-α * (k : ℝ) ^ 2)) := by
  have hnat : Summable (fun k : ℕ => Real.exp (-α * (k : ℝ) ^ 2)) := by
    have hgeom : Summable (fun k : ℕ => (Real.exp (-α)) ^ k) :=
      summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))
    refine Summable.of_nonneg_of_le (fun k => (Real.exp_pos _).le) (fun k => ?_) hgeom
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hk : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
      cases k with
      | zero => simp
      | succ m =>
        have h1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos m
        nlinarith
    nlinarith
  refine summable_int_iff_summable_nat_and_neg.mpr ⟨?_, ?_⟩
  · simpa using hnat
  · simpa using hnat

lemma summable_exp_neg_mul_sum_sq {g : ℕ} {α : ℝ} (hα : 0 < α) :
    Summable (fun n : Fin g → ℤ => Real.exp (-α * ∑ i : Fin g, (n i : ℝ) ^ 2)) := by
  induction g with
  | zero => exact (hasSum_fintype _).summable
  | succ g ih =>
    let e : ℤ × (Fin g → ℤ) ≃ (Fin (g + 1) → ℤ) :=
      Fin.consEquiv (fun _ : Fin (g + 1) => ℤ)
    rw [← e.summable_iff]
    change Summable (fun p : ℤ × (Fin g → ℤ) =>
      Real.exp (-α * ∑ i : Fin (g + 1), (e p i : ℝ) ^ 2))
    have hfun : (fun p : ℤ × (Fin g → ℤ) =>
        Real.exp (-α * ∑ i : Fin (g + 1), (e p i : ℝ) ^ 2)) =
        (fun p : ℤ × (Fin g → ℤ) =>
          Real.exp (-α * (p.1 : ℝ) ^ 2) *
            Real.exp (-α * ∑ j : Fin g, (p.2 j : ℝ) ^ 2)) := by
      ext ⟨k, m⟩
      rw [← Real.exp_add, Fin.sum_univ_succ]
      congr 1
      have h0 : e (k, m) 0 = k := rfl
      have hs : ∀ j : Fin g, e (k, m) j.succ = m j := fun _ => rfl
      simp only [h0, hs]
      ring
    rw [hfun]
    have h1 : Summable (fun k : ℤ => ‖Real.exp (-α * (k : ℝ) ^ 2)‖) :=
      (summable_int_exp_neg_mul_sq hα).norm
    have h2 : Summable (fun m : Fin g → ℤ => ‖Real.exp (-α * ∑ j : Fin g, (m j : ℝ) ^ 2)‖) :=
      ih.norm
    exact summable_mul_of_summable_norm h1 h2

lemma add_sq_ge_half_sub (a b : ℝ) : (1 / 2 : ℝ) * a ^ 2 - b ^ 2 ≤ (a + b) ^ 2 := by
  nlinarith [sq_nonneg (a + 2 * b)]

lemma exp_quadForm_le_bound {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} {c : ℝ} (hc : 0 < c)
    (hlb : ∀ v : Fin g → ℝ, c * ∑ i, (v i) ^ 2 ≤ quadForm A v)
    (x : Fin g → ℝ) (n : Fin g → ℤ) :
    Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) ≤
      Real.exp (Real.pi * c * ∑ i, (x i) ^ 2) *
        Real.exp (-(Real.pi * c / 2) * ∑ i, (n i : ℝ) ^ 2) := by
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : c * ∑ i : Fin g, ((n i : ℝ) + x i) ^ 2 ≤
      quadForm A (fun i => (n i : ℝ) + x i) := hlb _
  have h2 : ∑ i : Fin g, ((1 / 2 : ℝ) * (n i : ℝ) ^ 2 - (x i) ^ 2) ≤
      ∑ i : Fin g, ((n i : ℝ) + x i) ^ 2 :=
    Finset.sum_le_sum (fun i _ => add_sq_ge_half_sub (n i : ℝ) (x i))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  have h3 : c * ((1 / 2 : ℝ) * ∑ i : Fin g, (n i : ℝ) ^ 2 - ∑ i : Fin g, (x i) ^ 2) ≤
      quadForm A (fun i => (n i : ℝ) + x i) :=
    (mul_le_mul_of_nonneg_left h2 hc.le).trans h1
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

theorem summable_latticeGaussian {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (x : Fin g → ℝ) :
    Summable (fun n : Fin g → ℤ => Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i))) := by
  obtain ⟨c, hc, hlb⟩ := quadForm_posDef_lower_bound hA
  have hα : 0 < Real.pi * c / 2 := by positivity
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le)
    (fun n => exp_quadForm_le_bound hc hlb x n) ?_
  exact (summable_exp_neg_mul_sum_sq hα).mul_left _

theorem latticeGaussian_pos {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (x : Fin g → ℝ) : 0 < latticeGaussian A x := by
  have h0 : 0 < Real.exp (-Real.pi * quadForm A (fun i => ((0 : Fin g → ℤ) i : ℝ) + x i)) :=
    Real.exp_pos _
  have hle : Real.exp (-Real.pi * quadForm A (fun i => ((0 : Fin g → ℤ) i : ℝ) + x i)) ≤
      latticeGaussian A x :=
    (summable_latticeGaussian hA x).le_tsum (0 : Fin g → ℤ) (fun _ _ => (Real.exp_pos _).le)
  exact lt_of_lt_of_le h0 hle

theorem latticeGaussian_even {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (x : Fin g → ℝ) :
    latticeGaussian A (-x) = latticeGaussian A x := by
  unfold latticeGaussian
  rw [← (Equiv.neg (Fin g → ℤ)).tsum_eq]
  refine tsum_congr fun n => ?_
  simp only [Equiv.neg_apply]
  have hv : (fun i => (((-n : Fin g → ℤ) i : ℝ) + (-x) i)) = -(fun i => (n i : ℝ) + x i) := by
    ext i
    simp [add_comm]
  rw [hv, quadForm_neg]

/-! ### Section 3: Exact Regev–Stephens-Davidowitz (2017) Proof -/

/-- Parity indicator `false ↦ 0`, `true ↦ 1` in `ℤ`. -/
def parityBit (b : Bool) : ℤ := if b then 1 else 0

/-- 1D parity bijection `ℤ × ℤ ≃ Bool × ℤ × ℤ` mapping `(a, b)` to `(c, ks, kd)` where
`a + b = 2 * ks + bit c` and `a - b = 2 * kd + bit c`. -/
def intPairEquiv : ℤ × ℤ ≃ Bool × ℤ × ℤ where
  toFun p := (decide ((p.1 + p.2) % 2 ≠ 0), (p.1 + p.2) / 2, (p.1 - p.2) / 2)
  invFun q := (q.2.1 + q.2.2 + parityBit q.1, q.2.1 - q.2.2)
  left_inv p := by
    rcases p with ⟨a, b⟩
    by_cases h : (a + b) % 2 = 0
    · simp only [parityBit, h, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        ↓reduceIte]
      ext <;> omega
    · simp only [parityBit, h, ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
      ext <;> omega
  right_inv q := by
    rcases q with ⟨c, ks, kd⟩
    cases c <;> simp only [parityBit] <;> ext <;> simp <;> omega

/-- Coordinatewise parity bijection `(Fin g → ℤ) × (Fin g → ℤ) ≃ (Fin g → Bool) × (Fin g → ℤ) × (Fin g → ℤ)`. -/
def pairParityEquiv (g : ℕ) :
    (Fin g → ℤ) × (Fin g → ℤ) ≃ (Fin g → Bool) × (Fin g → ℤ) × (Fin g → ℤ) where
  toFun p :=
    (fun i => (intPairEquiv (p.1 i, p.2 i)).1,
     fun i => (intPairEquiv (p.1 i, p.2 i)).2.1,
     fun i => (intPairEquiv (p.1 i, p.2 i)).2.2)
  invFun q :=
    (fun i => (intPairEquiv.symm (q.1 i, q.2.1 i, q.2.2 i)).1,
     fun i => (intPairEquiv.symm (q.1 i, q.2.1 i, q.2.2 i)).2)
  left_inv p := by
    rcases p with ⟨n₁, n₂⟩
    ext i
    · exact congrArg Prod.fst (intPairEquiv.left_inv (n₁ i, n₂ i))
    · exact congrArg Prod.snd (intPairEquiv.left_inv (n₁ i, n₂ i))
  right_inv q := by
    rcases q with ⟨c, ks, kd⟩
    ext i
    · exact congrArg Prod.fst (intPairEquiv.right_inv (c i, ks i, kd i))
    · exact congrArg (fun t => t.2.1) (intPairEquiv.right_inv (c i, ks i, kd i))
    · exact congrArg (fun t => t.2.2) (intPairEquiv.right_inv (c i, ks i, kd i))

lemma pairParityEquiv_symm_add {g : ℕ} (c : Fin g → Bool) (ks kd : Fin g → ℤ) (i : Fin g) :
    (((pairParityEquiv g).symm (c, ks, kd)).1 i : ℝ) +
      (((pairParityEquiv g).symm (c, ks, kd)).2 i : ℝ) =
      2 * (ks i : ℝ) + (parityBit (c i) : ℝ) := by
  simp only [pairParityEquiv, intPairEquiv, Equiv.coe_fn_symm_mk]
  push_cast
  ring

lemma pairParityEquiv_symm_sub {g : ℕ} (c : Fin g → Bool) (ks kd : Fin g → ℤ) (i : Fin g) :
    (((pairParityEquiv g).symm (c, ks, kd)).1 i : ℝ) -
      (((pairParityEquiv g).symm (c, ks, kd)).2 i : ℝ) =
      2 * (kd i : ℝ) + (parityBit (c i) : ℝ) := by
  simp only [pairParityEquiv, intPairEquiv, Equiv.coe_fn_symm_mk]
  push_cast
  ring

/-- Parity-restricted half-scale lattice Gaussian sum for parity vector `c : Fin g → Bool`. -/
noncomputable def parityGaussian {g : ℕ} (A : Matrix (Fin g) (Fin g) ℝ)
    (c : Fin g → Bool) (z : Fin g → ℝ) : ℝ :=
  ∑' k : Fin g → ℤ,
    Real.exp (-(Real.pi / 2) * quadForm A (fun i => 2 * (k i : ℝ) + (parityBit (c i) : ℝ) + z i))

lemma summable_parityGaussian {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (c : Fin g → Bool) (z : Fin g → ℝ) :
    Summable (fun k : Fin g → ℤ =>
      Real.exp (-(Real.pi / 2) *
        quadForm A (fun i => 2 * (k i : ℝ) + (parityBit (c i) : ℝ) + z i))) := by
  obtain ⟨c₀, hc₀, hlb⟩ := quadForm_posDef_lower_bound hA
  have hα : 0 < Real.pi * c₀ := by positivity
  let shift : Fin g → ℝ := fun i => ((parityBit (c i) : ℝ) + z i) / 2
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun k => ?_)
    ((summable_exp_neg_mul_sum_sq hα).mul_left
      (Real.exp (2 * Real.pi * c₀ * ∑ i, (shift i) ^ 2)))
  have hscale : (fun i => 2 * (k i : ℝ) + (parityBit (c i) : ℝ) + z i) =
      (2 : ℝ) • (fun i => (k i : ℝ) + shift i) := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, shift]
    ring
  rw [hscale, quadForm_smul, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h1 : c₀ * ∑ i : Fin g, ((k i : ℝ) + shift i) ^ 2 ≤
      quadForm A (fun i => (k i : ℝ) + shift i) := hlb _
  have h2 : ∑ i : Fin g, ((1 / 2 : ℝ) * (k i : ℝ) ^ 2 - (shift i) ^ 2) ≤
      ∑ i : Fin g, ((k i : ℝ) + shift i) ^ 2 :=
    Finset.sum_le_sum (fun i _ => add_sq_ge_half_sub (k i : ℝ) (shift i))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum] at h2
  have h3 : c₀ * ((1 / 2 : ℝ) * ∑ i : Fin g, (k i : ℝ) ^ 2 - ∑ i : Fin g, (shift i) ^ 2) ≤
      quadForm A (fun i => (k i : ℝ) + shift i) :=
    (mul_le_mul_of_nonneg_left h2 hc₀.le).trans h1
  have hpi : 0 < Real.pi := Real.pi_pos
  nlinarith

/-- Parity factorization of a product of two lattice Gaussians. -/
lemma latticeGaussian_mul_eq_sum_parity {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u y : Fin g → ℝ) :
    latticeGaussian A u * latticeGaussian A y =
      ∑ c : Fin g → Bool, parityGaussian A c (u + y) * parityGaussian A c (u - y) := by
  let f₁ : (Fin g → ℤ) → ℝ :=
    fun n => Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i))
  let f₂ : (Fin g → ℤ) → ℝ :=
    fun n => Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + y i))
  have hf₁ : Summable (fun n => ‖f₁ n‖) := (summable_latticeGaussian hA u).norm
  have hf₂ : Summable (fun n => ‖f₂ n‖) := (summable_latticeGaussian hA y).norm
  change (∑' n₁, f₁ n₁) * (∑' n₂, f₂ n₂) = _
  rw [tsum_mul_tsum_of_summable_norm hf₁ hf₂]
  let e := (pairParityEquiv g).symm
  rw [← e.tsum_eq]
  have hterm : ∀ q : (Fin g → Bool) × (Fin g → ℤ) × (Fin g → ℤ),
      f₁ (e q).1 * f₂ (e q).2 =
        Real.exp (-(Real.pi / 2) *
          quadForm A (fun i => 2 * (q.2.1 i : ℝ) + (parityBit (q.1 i) : ℝ) + (u + y) i)) *
        Real.exp (-(Real.pi / 2) *
          quadForm A (fun i => 2 * (q.2.2 i : ℝ) + (parityBit (q.1 i) : ℝ) + (u - y) i)) := by
    rintro ⟨c, ks, kd⟩
    simp only [f₁, f₂, ← Real.exp_add]
    congr 1
    let v₁ : Fin g → ℝ := fun i => ((e (c, ks, kd)).1 i : ℝ)
    let v₂ : Fin g → ℝ := fun i => ((e (c, ks, kd)).2 i : ℝ)
    have hpar := quadForm_parallelogram hA v₁ v₂ u y
    have hadd : (v₁ + v₂) + (u + y) =
        fun i => 2 * (ks i : ℝ) + (parityBit (c i) : ℝ) + (u + y) i := by
      ext i
      simp only [Pi.add_apply, v₁, v₂, e]
      rw [pairParityEquiv_symm_add c ks kd i]
    have hsub : (v₁ - v₂) + (u - y) =
        fun i => 2 * (kd i : ℝ) + (parityBit (c i) : ℝ) + (u - y) i := by
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, v₁, v₂, e]
      rw [pairParityEquiv_symm_sub c ks kd i]
    have hv1 : (fun i => ((e (c, ks, kd)).1 i : ℝ) + u i) = v₁ + u := rfl
    have hv2 : (fun i => ((e (c, ks, kd)).2 i : ℝ) + y i) = v₂ + y := rfl
    rw [hadd, hsub] at hpar
    rw [hv1, hv2]
    calc
      -Real.pi * quadForm A (v₁ + u) + -Real.pi * quadForm A (v₂ + y)
        = -Real.pi * (quadForm A (v₁ + u) + quadForm A (v₂ + y)) := by ring
      _ = -Real.pi *
            ((1 / 2) * quadForm A (fun i => 2 * (ks i : ℝ) + (parityBit (c i) : ℝ) + (u + y) i) +
              (1 / 2) * quadForm A (fun i => 2 * (kd i : ℝ) + (parityBit (c i) : ℝ) + (u - y) i)) := by
          rw [hpar]
      _ = -(Real.pi / 2) * quadForm A (fun i => 2 * (ks i : ℝ) + (parityBit (c i) : ℝ) + (u + y) i) +
            -(Real.pi / 2) * quadForm A (fun i => 2 * (kd i : ℝ) + (parityBit (c i) : ℝ) + (u - y) i) := by
          ring
  have hsum_all : Summable (fun q : (Fin g → Bool) × (Fin g → ℤ) × (Fin g → ℤ) =>
      f₁ (e q).1 * f₂ (e q).2) := by
    change Summable ((fun p : (Fin g → ℤ) × (Fin g → ℤ) => f₁ p.1 * f₂ p.2) ∘ e)
    rw [e.summable_iff]
    exact summable_mul_of_summable_norm hf₁ hf₂
  simp_rw [hterm] at hsum_all ⊢
  rw [hsum_all.tsum_prod, tsum_fintype]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hp1 : Summable (fun k : Fin g → ℤ =>
      ‖Real.exp (-(Real.pi / 2) *
        quadForm A (fun i => 2 * (k i : ℝ) + (parityBit (c i) : ℝ) + (u + y) i))‖) :=
    (summable_parityGaussian hA c (u + y)).norm
  have hp2 : Summable (fun k : Fin g → ℤ =>
      ‖Real.exp (-(Real.pi / 2) *
        quadForm A (fun i => 2 * (k i : ℝ) + (parityBit (c i) : ℝ) + (u - y) i))‖) :=
    (summable_parityGaussian hA c (u - y)).norm
  exact (tsum_mul_tsum_of_summable_norm hp1 hp2).symm

/-- **Regev–Stephens-Davidowitz (2017) inequality** for discrete lattice Gaussians. -/
theorem rsd_inequality {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u y : Fin g → ℝ) :
    (latticeGaussian A u) ^ 2 * (latticeGaussian A y) ^ 2 ≤
      (latticeGaussian A 0) ^ 2 * latticeGaussian A (u + y) * latticeGaussian A (u - y) := by
  have hprod := latticeGaussian_mul_eq_sum_parity hA u y
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin g → Bool))
    (fun c => parityGaussian A c (u + y)) (fun c => parityGaussian A c (u - y))
  have hplus : ∑ c : Fin g → Bool, (parityGaussian A c (u + y)) ^ 2 =
      latticeGaussian A (u + y) * latticeGaussian A 0 := by
    have h := latticeGaussian_mul_eq_sum_parity hA (u + y) 0
    simp only [add_zero, sub_zero, ← sq] at h
    exact h.symm
  have hminus : ∑ c : Fin g → Bool, (parityGaussian A c (u - y)) ^ 2 =
      latticeGaussian A (u - y) * latticeGaussian A 0 := by
    have h := latticeGaussian_mul_eq_sum_parity hA (u - y) 0
    simp only [add_zero, sub_zero, ← sq] at h
    exact h.symm
  rw [← hprod, hplus, hminus] at hcs
  nlinarith

/-- Nonnegativity of the shifted second finite difference of `log (latticeGaussian A ·)`. -/
theorem log_latticeGaussian_second_diff_nonneg {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosDef) (u w : Fin g → ℝ) {ε : ℝ} (hε : ε ≠ 0) :
    0 ≤ ((Real.log (latticeGaussian A (u + ε • w)) +
            Real.log (latticeGaussian A (u - ε • w)) -
            2 * Real.log (latticeGaussian A u)) -
          (2 * Real.log (latticeGaussian A (ε • w)) -
            2 * Real.log (latticeGaussian A 0))) / ε ^ 2 := by
  have hrsd := rsd_inequality hA u (ε • w)
  have hu : 0 < latticeGaussian A u := latticeGaussian_pos hA u
  have hew : 0 < latticeGaussian A (ε • w) := latticeGaussian_pos hA (ε • w)
  have h0 : 0 < latticeGaussian A 0 := latticeGaussian_pos hA 0
  have hp : 0 < latticeGaussian A (u + ε • w) := latticeGaussian_pos hA (u + ε • w)
  have hm : 0 < latticeGaussian A (u - ε • w) := latticeGaussian_pos hA (u - ε • w)
  have hlog : Real.log ((latticeGaussian A u) ^ 2 * (latticeGaussian A (ε • w)) ^ 2) ≤
      Real.log ((latticeGaussian A 0) ^ 2 * latticeGaussian A (u + ε • w) *
        latticeGaussian A (u - ε • w)) :=
    Real.log_le_log (by positivity) hrsd
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) hm.ne',
    Real.log_mul (by positivity) hp.ne',
    Real.log_pow, Real.log_pow, Real.log_pow] at hlog
  push_cast at hlog
  exact div_nonneg (by linarith) (sq_pos_of_ne_zero hε).le

/-! ### Section 4: `C²` Directional Derivatives and Covariance Dominance -/

lemma self_le_div_mul_exp {r x : ℝ} (hr : 0 < r) :
    x ≤ (1 / r) * Real.exp (r * x) := by
  have h1 : r * x + 1 ≤ Real.exp (r * x) := Real.add_one_le_exp (r * x)
  have h2 : r * x ≤ Real.exp (r * x) := by linarith
  have h3 : (1 / r) * (r * x) ≤ (1 / r) * Real.exp (r * x) :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have h4 : (1 / r) * (r * x) = x := by field_simp
  rwa [h4] at h3

lemma one_add_mul_exp_neg_le {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (1 + x) * Real.exp (-α * x) ≤ (1 + 2 / α) * Real.exp (-(α / 2) * x) := by
  have h1 : 1 ≤ Real.exp ((α / 2) * x) := Real.one_le_exp (by positivity)
  have h2 : x ≤ (2 / α) * Real.exp ((α / 2) * x) := by
    have h := self_le_div_mul_exp (r := α / 2) (x := x) (by positivity)
    have : 1 / (α / 2) = 2 / α := by field_simp
    rwa [this] at h
  have h3 : 1 + x ≤ (1 + 2 / α) * Real.exp ((α / 2) * x) := by linarith
  have h4 := mul_le_mul_of_nonneg_right h3 (Real.exp_pos (-α * x)).le
  calc
    (1 + x) * Real.exp (-α * x)
      ≤ ((1 + 2 / α) * Real.exp ((α / 2) * x)) * Real.exp (-α * x) := h4
    _ = (1 + 2 / α) * (Real.exp ((α / 2) * x) * Real.exp (-α * x)) := by ring
    _ = (1 + 2 / α) * Real.exp (-(α / 2) * x) := by
      rw [← Real.exp_add]
      congr 2
      ring

lemma one_add_sq_mul_exp_neg_le {α x : ℝ} (hα : 0 < α) (hx : 0 ≤ x) :
    (1 + x) ^ 2 * Real.exp (-α * x) ≤ (1 + 4 / α) ^ 2 * Real.exp (-(α / 2) * x) := by
  have h1 : 1 ≤ Real.exp ((α / 4) * x) := Real.one_le_exp (by positivity)
  have h2 : x ≤ (4 / α) * Real.exp ((α / 4) * x) := by
    have h := self_le_div_mul_exp (r := α / 4) (x := x) (by positivity)
    have : 1 / (α / 4) = 4 / α := by field_simp
    rwa [this] at h
  have h3 : 1 + x ≤ (1 + 4 / α) * Real.exp ((α / 4) * x) := by linarith
  have hsq : (1 + x) ^ 2 ≤ ((1 + 4 / α) * Real.exp ((α / 4) * x)) ^ 2 :=
    pow_le_pow_left₀ (by linarith) h3 2
  have h4 := mul_le_mul_of_nonneg_right hsq (Real.exp_pos (-α * x)).le
  calc
    (1 + x) ^ 2 * Real.exp (-α * x)
      ≤ ((1 + 4 / α) * Real.exp ((α / 4) * x)) ^ 2 * Real.exp (-α * x) := h4
    _ = (1 + 4 / α) ^ 2 * ((Real.exp ((α / 4) * x) * Real.exp ((α / 4) * x)) *
          Real.exp (-α * x)) := by ring
    _ = (1 + 4 / α) ^ 2 * Real.exp (-(α / 2) * x) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

lemma abs_dotProduct_mulVec_bound {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u w : Fin g → ℝ) (n : Fin g → ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    |dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + t • w) i))| ≤
      (∑ i, (A.mulVec w i) ^ 2 + 4 * ∑ i, (u i) ^ 2 + 4 * ∑ i, (w i) ^ 2) +
        2 * ∑ i, (n i : ℝ) ^ 2 := by
  let b : Fin g → ℝ := A.mulVec w
  have hsymm : dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + t • w) i)) =
      ∑ i : Fin g, b i * ((n i : ℝ) + (u + t • w) i) := by
    rw [dotProduct_mulVec_symm hA, dotProduct_comm]
    rfl
  rw [hsymm]
  calc
    |∑ i : Fin g, b i * ((n i : ℝ) + (u + t • w) i)|
      ≤ ∑ i : Fin g, |b i * ((n i : ℝ) + (u + t • w) i)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin g, ((b i) ^ 2 + 2 * (n i : ℝ) ^ 2 + 4 * (u i) ^ 2 + 4 * (w i) ^ 2) := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hab : |b i * ((n i : ℝ) + (u + t • w) i)| ≤
          (b i) ^ 2 + ((n i : ℝ) + (u + t • w) i) ^ 2 := by
        rw [abs_mul]
        nlinarith [sq_nonneg (|b i| - |(n i : ℝ) + (u + t • w) i|),
          sq_abs (b i), sq_abs ((n i : ℝ) + (u + t • w) i)]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
      have hv : ((n i : ℝ) + (u + t • w) i) ^ 2 ≤
          2 * (n i : ℝ) ^ 2 + 4 * (u i) ^ 2 + 4 * (w i) ^ 2 := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        nlinarith [sq_nonneg ((n i : ℝ) - (u i + t * w i)),
          sq_nonneg (u i - t * w i), sq_nonneg (w i)]
      linarith
    _ = (∑ i, (b i) ^ 2 + 4 * ∑ i, (u i) ^ 2 + 4 * ∑ i, (w i) ^ 2) +
          2 * ∑ i, (n i : ℝ) ^ 2 := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
      ring

lemma exp_quadForm_slice_uniform_bound {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} {c : ℝ}
    (hc : 0 < c) (hlb : ∀ v : Fin g → ℝ, c * ∑ i, (v i) ^ 2 ≤ quadForm A v)
    (u w : Fin g → ℝ) (n : Fin g → ℤ) {t : ℝ} (ht : |t| ≤ 1) :
    Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + t • w) i)) ≤
      Real.exp (Real.pi * c * (2 * ∑ i, (u i) ^ 2 + 2 * ∑ i, (w i) ^ 2)) *
        Real.exp (-(Real.pi * c / 2) * ∑ i, (n i : ℝ) ^ 2) := by
  have h := exp_quadForm_le_bound hc hlb (u + t • w) n
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  apply Real.exp_le_exp.mpr
  have hsum : ∑ i : Fin g, ((u + t • w) i) ^ 2 ≤
      2 * ∑ i : Fin g, (u i) ^ 2 + 2 * ∑ i : Fin g, (w i) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    have ht2 : t ^ 2 ≤ 1 := by nlinarith [abs_le.mp ht]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [sq_nonneg (u i - t * w i), sq_nonneg (w i)]
  have hpic : 0 ≤ Real.pi * c := by positivity
  exact mul_le_mul_of_nonneg_left hsum hpic

lemma quadForm_slice_expand {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u w : Fin g → ℝ) (n : Fin g → ℤ) (t : ℝ) :
    quadForm A (fun i => (n i : ℝ) + (u + t • w) i) =
      quadForm A (fun i => (n i : ℝ) + u i) +
        2 * t * dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i)) +
        t ^ 2 * quadForm A w := by
  have hvec : (fun i => (n i : ℝ) + (u + t • w) i) = (fun i => (n i : ℝ) + u i) + t • w := by
    ext i
    simp [Pi.add_apply, Pi.smul_apply, add_assoc]
  rw [hvec, quadForm_add hA, quadForm_smul, dotProduct_mulVec_symm hA _ (t • w),
    smul_dotProduct, smul_eq_mul]
  ring

lemma hasDerivAt_exp_slice_term {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u w : Fin g → ℝ) (n : Fin g → ℤ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ => Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + s • w) i)))
      ((-2 * Real.pi * dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + t • w) i))) *
        Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + t • w) i))) t := by
  let a := quadForm A (fun i => (n i : ℝ) + u i)
  let b := dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))
  let d := quadForm A w
  have hq : HasDerivAt (fun s : ℝ => a + 2 * s * b + s ^ 2 * d)
      (2 * b + 2 * t * d) t := by
    have h1 : HasDerivAt (fun s : ℝ => a + 2 * s * b) (0 + (2 * 1) * b) t :=
      (hasDerivAt_const t a).add (((hasDerivAt_id t).const_mul 2).mul_const b)
    have h2 : HasDerivAt (fun s : ℝ => s ^ 2 * d) ((2 * t ^ (2 - 1)) * d) t :=
      (hasDerivAt_pow 2 t).mul_const d
    convert h1.add h2 using 1
    ring
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-Real.pi * (a + 2 * s * b + s ^ 2 * d)))
      (Real.exp (-Real.pi * (a + 2 * t * b + t ^ 2 * d)) * (-Real.pi * (2 * b + 2 * t * d))) t :=
    (hq.const_mul (-Real.pi)).exp
  have hdot : dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + t • w) i)) = b + t * d := by
    have hvec : (fun i => (n i : ℝ) + (u + t • w) i) = (fun i => (n i : ℝ) + u i) + t • w := by
      ext i; simp [add_assoc]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rfl
  have hfun : (fun s : ℝ => Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + s • w) i))) =
      (fun s : ℝ => Real.exp (-Real.pi * (a + 2 * s * b + s ^ 2 * d))) := by
    ext s
    rw [quadForm_slice_expand hA u w n s]
  rw [hfun]
  convert hexp using 1
  rw [hdot, quadForm_slice_expand hA u w n t]
  ring

lemma hasDerivAt_deriv_exp_slice_term {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u w : Fin g → ℝ) (n : Fin g → ℤ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ =>
        (-2 * Real.pi * dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) *
          Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + s • w) i)))
      ((-2 * Real.pi * quadForm A w +
          4 * Real.pi ^ 2 * (dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + t • w) i))) ^ 2) *
        Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + t • w) i))) t := by
  let b := dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))
  let d := quadForm A w
  have hdot : ∀ s : ℝ, dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i)) = b + s * d := by
    intro s
    have hvec : (fun i => (n i : ℝ) + (u + s • w) i) = (fun i => (n i : ℝ) + u i) + s • w := by
      ext i; simp [add_assoc]
    rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, dotProduct_smul, smul_eq_mul]
    rfl
  have hlin : HasDerivAt
      (fun s : ℝ => -2 * Real.pi * dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i)))
      (-2 * Real.pi * d) t := by
    have h1 : HasDerivAt (fun s : ℝ => -2 * Real.pi * (b + s * d)) (-2 * Real.pi * (0 + 1 * d)) t :=
      ((hasDerivAt_const t b).add ((hasDerivAt_id t).mul_const d)).const_mul (-2 * Real.pi)
    have hfun : (fun s : ℝ => -2 * Real.pi *
        dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) =
        (fun s : ℝ => -2 * Real.pi * (b + s * d)) := by
      ext s; rw [hdot s]
    rw [hfun]
    convert h1 using 1
    ring
  have hexp := hasDerivAt_exp_slice_term hA u w n t
  convert hlin.mul hexp using 1
  ring

lemma hasDerivAt_latticeGaussian_slice {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u w : Fin g → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ => latticeGaussian A (u + s • w))
      (∑' n : Fin g → ℤ,
        (-2 * Real.pi * dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + t • w) i))) *
          Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + t • w) i))) t := by
  obtain ⟨c, hc, hlb⟩ := quadForm_posDef_lower_bound hA
  let α : ℝ := Real.pi * c / 2
  have hα : 0 < α := by positivity
  let M_exp : ℝ := Real.exp (Real.pi * c * (2 * ∑ i, (u i) ^ 2 + 2 * ∑ i, (w i) ^ 2))
  let K : ℝ := ∑ i, (A.mulVec w i) ^ 2 + 4 * ∑ i, (u i) ^ 2 + 4 * ∑ i, (w i) ^ 2
  have hK : 0 ≤ K := by positivity
  let C : ℝ := 2 * Real.pi * max K 2 * M_exp * (1 + 2 / α)
  let bound : (Fin g → ℤ) → ℝ := fun n => C * Real.exp (-(α / 2) * ∑ i, (n i : ℝ) ^ 2)
  have hbound : Summable bound :=
    (summable_exp_neg_mul_sum_sq (by positivity : 0 < α / 2)).mul_left C
  refine hasDerivAt_tsum_of_isPreconnected hbound isOpen_Ioo isPreconnected_Ioo
    (fun n s _ => hasDerivAt_exp_slice_term hA u w n s)
    (fun n s hs => ?_)
    (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)
    (summable_latticeGaussian hA (u + (0 : ℝ) • w)) ht
  have hs_abs : |s| ≤ 1 := by
    rw [abs_le]
    exact ⟨hs.1.le, hs.2.le⟩
  let S : ℝ := ∑ i : Fin g, (n i : ℝ) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hdot := abs_dotProduct_mulVec_bound hA u w n hs_abs
  have hexp := exp_quadForm_slice_uniform_bound hc hlb u w n hs_abs
  have hpoly : |dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))| ≤
      max K 2 * (1 + S) := by
    have hK1 : K ≤ max K 2 := le_max_left _ _
    have hK2 : 2 ≤ max K 2 := le_max_right _ _
    nlinarith
  have habs_factor : |-2 * Real.pi * dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))| ≤
      2 * Real.pi * max K 2 * (1 + S) := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos Real.pi_pos]
    have h2pi : 0 ≤ 2 * Real.pi := by positivity
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc
    |-2 * Real.pi * dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))| *
        Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + s • w) i))
      ≤ (2 * Real.pi * max K 2 * (1 + S)) * (M_exp * Real.exp (-α * S)) :=
        mul_le_mul habs_factor hexp (Real.exp_pos _).le (by positivity)
    _ = (2 * Real.pi * max K 2 * M_exp) * ((1 + S) * Real.exp (-α * S)) := by ring
    _ ≤ (2 * Real.pi * max K 2 * M_exp) * ((1 + 2 / α) * Real.exp (-(α / 2) * S)) :=
        mul_le_mul_of_nonneg_left (one_add_mul_exp_neg_le hα hS) (by positivity)
    _ = bound n := by simp only [bound, C, S]; ring

lemma summable_deriv_exp_slice {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u w : Fin g → ℝ) :
    Summable (fun n : Fin g → ℤ =>
      (-2 * Real.pi * dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))) *
        Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i))) := by
  obtain ⟨c, hc, hlb⟩ := quadForm_posDef_lower_bound hA
  let α : ℝ := Real.pi * c / 2
  have hα : 0 < α := by positivity
  let M_exp : ℝ := Real.exp (Real.pi * c * (2 * ∑ i, (u i) ^ 2 + 2 * ∑ i, (w i) ^ 2))
  let K : ℝ := ∑ i, (A.mulVec w i) ^ 2 + 4 * ∑ i, (u i) ^ 2 + 4 * ∑ i, (w i) ^ 2
  let C : ℝ := 2 * Real.pi * max K 2 * M_exp * (1 + 2 / α)
  refine Summable.of_norm_bounded
    ((summable_exp_neg_mul_sum_sq (by positivity : 0 < α / 2)).mul_left C) fun n => ?_
  let S : ℝ := ∑ i : Fin g, (n i : ℝ) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hdot : |dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))| ≤ K + 2 * S := by
    simpa using abs_dotProduct_mulVec_bound hA u w n (t := 0) (by norm_num)
  have hexp : Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) ≤
      M_exp * Real.exp (-α * S) := by
    simpa using exp_quadForm_slice_uniform_bound hc hlb u w n (t := 0) (by norm_num)
  have hpoly : |dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))| ≤ max K 2 * (1 + S) := by
    have hK1 : K ≤ max K 2 := le_max_left _ _
    have hK2 : 2 ≤ max K 2 := le_max_right _ _
    nlinarith
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_neg,
    abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos Real.pi_pos,
    abs_of_pos (Real.exp_pos _)]
  have h1 : 2 * Real.pi * |dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))| ≤
      2 * Real.pi * max K 2 * (1 + S) := by
    have h2pi : 0 ≤ 2 * Real.pi := by positivity
    nlinarith
  calc
    2 * Real.pi * |dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))| *
        Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i))
      ≤ (2 * Real.pi * max K 2 * (1 + S)) * (M_exp * Real.exp (-α * S)) :=
        mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
    _ = (2 * Real.pi * max K 2 * M_exp) * ((1 + S) * Real.exp (-α * S)) := by ring
    _ ≤ (2 * Real.pi * max K 2 * M_exp) * ((1 + 2 / α) * Real.exp (-(α / 2) * S)) :=
        mul_le_mul_of_nonneg_left (one_add_mul_exp_neg_le hα hS) (by positivity)
    _ = C * Real.exp (-(α / 2) * S) := by simp only [C]; ring

lemma summable_latticeGaussian_mul_lin_shift {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosDef) (u w : Fin g → ℝ) :
    Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) *
        dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))) := by
  have h := (summable_deriv_exp_slice hA u w).mul_left (-1 / (2 * Real.pi))
  refine h.congr fun n => ?_
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp

lemma summable_latticeGaussian_mul_lin_shift_sq {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosDef) (u w : Fin g → ℝ) :
    Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) *
        (dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))) ^ 2) := by
  obtain ⟨c, hc, hlb⟩ := quadForm_posDef_lower_bound hA
  let α : ℝ := Real.pi * c / 2
  have hα : 0 < α := by positivity
  let M_exp : ℝ := Real.exp (Real.pi * c * (2 * ∑ i, (u i) ^ 2 + 2 * ∑ i, (w i) ^ 2))
  let K : ℝ := ∑ i, (A.mulVec w i) ^ 2 + 4 * ∑ i, (u i) ^ 2 + 4 * ∑ i, (w i) ^ 2
  let C : ℝ := (max K 2) ^ 2 * M_exp * (1 + 4 / α) ^ 2
  refine Summable.of_nonneg_of_le
    (fun _ => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) (fun n => ?_)
    ((summable_exp_neg_mul_sum_sq (by positivity : 0 < α / 2)).mul_left C)
  let S : ℝ := ∑ i : Fin g, (n i : ℝ) ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have hdot : |dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))| ≤ K + 2 * S := by
    simpa using abs_dotProduct_mulVec_bound hA u w n (t := 0) (by norm_num)
  have hexp : Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) ≤
      M_exp * Real.exp (-α * S) := by
    simpa using exp_quadForm_slice_uniform_bound hc hlb u w n (t := 0) (by norm_num)
  have hpoly : |dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))| ≤ max K 2 * (1 + S) := by
    have hK1 : K ≤ max K 2 := le_max_left _ _
    have hK2 : 2 ≤ max K 2 := le_max_right _ _
    nlinarith
  have hsq : (dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))) ^ 2 ≤
      (max K 2) ^ 2 * (1 + S) ^ 2 := by
    calc
      (dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))) ^ 2
        = |dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))| ^ 2 := (sq_abs _).symm
      _ ≤ (max K 2 * (1 + S)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpoly 2
      _ = (max K 2) ^ 2 * (1 + S) ^ 2 := by ring
  calc
    Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) *
        (dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))) ^ 2
      ≤ (M_exp * Real.exp (-α * S)) * ((max K 2) ^ 2 * (1 + S) ^ 2) :=
        mul_le_mul hexp hsq (sq_nonneg _) (by positivity)
    _ = ((max K 2) ^ 2 * M_exp) * ((1 + S) ^ 2 * Real.exp (-α * S)) := by ring
    _ ≤ ((max K 2) ^ 2 * M_exp) * ((1 + 4 / α) ^ 2 * Real.exp (-(α / 2) * S)) :=
        mul_le_mul_of_nonneg_left (one_add_sq_mul_exp_neg_le hα hS) (by positivity)
    _ = C * Real.exp (-(α / 2) * S) := by simp only [C]; ring

lemma hasDerivAt_deriv_latticeGaussian_slice_at_zero {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosDef) (u w : Fin g → ℝ) :
    HasDerivAt
      (fun s : ℝ => ∑' n : Fin g → ℤ,
        (-2 * Real.pi * dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) *
          Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + s • w) i)))
      (∑' n : Fin g → ℤ,
        (-2 * Real.pi * quadForm A w +
          4 * Real.pi ^ 2 * (dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))) ^ 2) *
          Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i))) 0 := by
  obtain ⟨c, hc, hlb⟩ := quadForm_posDef_lower_bound hA
  let α : ℝ := Real.pi * c / 2
  have hα : 0 < α := by positivity
  let M_exp : ℝ := Real.exp (Real.pi * c * (2 * ∑ i, (u i) ^ 2 + 2 * ∑ i, (w i) ^ 2))
  let K : ℝ := ∑ i, (A.mulVec w i) ^ 2 + 4 * ∑ i, (u i) ^ 2 + 4 * ∑ i, (w i) ^ 2
  let D : ℝ := 2 * Real.pi * |quadForm A w| + 4 * Real.pi ^ 2 * (max K 2) ^ 2
  let C : ℝ := D * M_exp * (1 + 4 / α) ^ 2
  let bound : (Fin g → ℤ) → ℝ := fun n => C * Real.exp (-(α / 2) * ∑ i, (n i : ℝ) ^ 2)
  have hbound : Summable bound :=
    (summable_exp_neg_mul_sum_sq (by positivity : 0 < α / 2)).mul_left C
  have h0_sum : Summable (fun n : Fin g → ℤ =>
      (-2 * Real.pi * dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + (0 : ℝ) • w) i))) *
        Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + (0 : ℝ) • w) i))) := by
    simpa using summable_deriv_exp_slice hA u w
  have hmain := hasDerivAt_tsum_of_isPreconnected hbound isOpen_Ioo isPreconnected_Ioo
    (fun n s _ => hasDerivAt_deriv_exp_slice_term hA u w n s)
    (fun n s hs => ?_)
    (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)
    h0_sum
    (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)
  · simpa using hmain
  · have hs_abs : |s| ≤ 1 := by
      rw [abs_le]
      exact ⟨hs.1.le, hs.2.le⟩
    let S : ℝ := ∑ i : Fin g, (n i : ℝ) ^ 2
    have hS : 0 ≤ S := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
    have hdot := abs_dotProduct_mulVec_bound hA u w n hs_abs
    have hexp := exp_quadForm_slice_uniform_bound hc hlb u w n hs_abs
    have hpoly : |dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))| ≤
        max K 2 * (1 + S) := by
      have hK1 : K ≤ max K 2 := le_max_left _ _
      have hK2 : 2 ≤ max K 2 := le_max_right _ _
      nlinarith
    have hsq : (dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) ^ 2 ≤
        (max K 2) ^ 2 * (1 + S) ^ 2 := by
      calc
        (dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) ^ 2
          = |dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))| ^ 2 := (sq_abs _).symm
        _ ≤ (max K 2 * (1 + S)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hpoly 2
        _ = (max K 2) ^ 2 * (1 + S) ^ 2 := by ring
    have h1le : (1 : ℝ) ≤ (1 + S) ^ 2 := by nlinarith
    have hpref : |-2 * Real.pi * quadForm A w +
        4 * Real.pi ^ 2 * (dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) ^ 2| ≤
        D * (1 + S) ^ 2 := by
      have h4abs : |4 * Real.pi ^ 2 *
          (dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) ^ 2| =
          4 * Real.pi ^ 2 *
            (dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) ^ 2 :=
        abs_of_nonneg (by positivity)
      calc
        |-2 * Real.pi * quadForm A w +
            4 * Real.pi ^ 2 * (dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) ^ 2|
          ≤ |-2 * Real.pi * quadForm A w| +
            |4 * Real.pi ^ 2 * (dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) ^ 2| :=
            abs_add_le _ _
        _ = 2 * Real.pi * |quadForm A w| +
            4 * Real.pi ^ 2 * (dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) ^ 2 := by
          rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
            abs_of_pos Real.pi_pos, h4abs]
        _ ≤ 2 * Real.pi * |quadForm A w| * (1 + S) ^ 2 +
            4 * Real.pi ^ 2 * ((max K 2) ^ 2 * (1 + S) ^ 2) := by
          have h1 : 2 * Real.pi * |quadForm A w| ≤ 2 * Real.pi * |quadForm A w| * (1 + S) ^ 2 := by
            have : 0 ≤ 2 * Real.pi * |quadForm A w| := by positivity
            nlinarith
          have h2 : 4 * Real.pi ^ 2 *
              (dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) ^ 2 ≤
              4 * Real.pi ^ 2 * ((max K 2) ^ 2 * (1 + S) ^ 2) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
          linarith
        _ = D * (1 + S) ^ 2 := by simp only [D]; ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    calc
      |-2 * Real.pi * quadForm A w +
          4 * Real.pi ^ 2 * (dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) ^ 2| *
          Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + s • w) i))
        ≤ (D * (1 + S) ^ 2) * (M_exp * Real.exp (-α * S)) :=
          mul_le_mul hpref hexp (Real.exp_pos _).le (by positivity)
      _ = (D * M_exp) * ((1 + S) ^ 2 * Real.exp (-α * S)) := by ring
      _ ≤ (D * M_exp) * ((1 + 4 / α) ^ 2 * Real.exp (-(α / 2) * S)) :=
          mul_le_mul_of_nonneg_left (one_add_sq_mul_exp_neg_le hα hS) (by positivity)
      _ = bound n := by simp only [bound, C, S]; ring

/-! #### Algebraic identities for `latticeGaussianExpect` and `latticeGaussianVar` -/

lemma latticeGaussianExpect_const {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (x : Fin g → ℝ) (c : ℝ) :
    latticeGaussianExpect A x (fun _ => c) = c := by
  unfold latticeGaussianExpect
  rw [tsum_mul_right]
  have hZ : latticeGaussian A x ≠ 0 := (latticeGaussian_pos hA x).ne'
  change latticeGaussian A x * c / latticeGaussian A x = c
  field_simp

lemma latticeGaussianExpect_add {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (x : Fin g → ℝ) {F G : (Fin g → ℤ) → ℝ}
    (hF : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * F n))
    (hG : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * G n)) :
    latticeGaussianExpect A x (fun n => F n + G n) =
      latticeGaussianExpect A x F + latticeGaussianExpect A x G := by
  unfold latticeGaussianExpect
  simp_rw [mul_add]
  rw [hF.tsum_add hG, add_div]

lemma latticeGaussianExpect_sub {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (x : Fin g → ℝ) {F G : (Fin g → ℤ) → ℝ}
    (hF : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * F n))
    (hG : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * G n)) :
    latticeGaussianExpect A x (fun n => F n - G n) =
      latticeGaussianExpect A x F - latticeGaussianExpect A x G := by
  unfold latticeGaussianExpect
  simp_rw [mul_sub]
  rw [hF.tsum_sub hG, sub_div]

lemma latticeGaussianExpect_const_mul {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (x : Fin g → ℝ) (c : ℝ) (F : (Fin g → ℤ) → ℝ) :
    latticeGaussianExpect A x (fun n => c * F n) = c * latticeGaussianExpect A x F := by
  unfold latticeGaussianExpect
  have hfun : (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * (c * F n)) =
      (fun n : Fin g → ℤ =>
        c * (Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * F n)) := by
    ext n; ring
  rw [hfun, tsum_mul_left, mul_div_assoc]

lemma latticeGaussianVar_eq_expect_sq_sub_sq_expect {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosDef) (x : Fin g → ℝ) {F : (Fin g → ℤ) → ℝ}
    (hF : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * F n))
    (hF2 : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * (F n) ^ 2)) :
    latticeGaussianVar A x F =
      latticeGaussianExpect A x (fun n => (F n) ^ 2) - (latticeGaussianExpect A x F) ^ 2 := by
  unfold latticeGaussianVar
  set μ := latticeGaussianExpect A x F
  have hexp : (fun n : Fin g → ℤ => (F n - μ) ^ 2) =
      (fun n : Fin g → ℤ => ((F n) ^ 2 - (2 * μ) * F n) + μ ^ 2) := by
    ext n; ring
  rw [hexp]
  have h2μF : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * ((2 * μ) * F n)) := by
    refine (hF.mul_left (2 * μ)).congr fun n => ?_; ring
  have hμ2 : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * μ ^ 2) :=
    (summable_latticeGaussian hA x).mul_right (μ ^ 2)
  have hsub : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) *
        ((F n) ^ 2 - (2 * μ) * F n)) := by
    refine (hF2.sub h2μF).congr fun n => ?_; ring
  rw [latticeGaussianExpect_add x hsub hμ2,
    latticeGaussianExpect_sub x hF2 h2μF,
    latticeGaussianExpect_const_mul x (2 * μ) F,
    latticeGaussianExpect_const hA x (μ ^ 2)]
  ring

lemma latticeGaussianVar_add_const {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosDef) (x : Fin g → ℝ) {F : (Fin g → ℤ) → ℝ} (c : ℝ)
    (hF : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * F n)) :
    latticeGaussianVar A x (fun n => F n + c) = latticeGaussianVar A x F := by
  unfold latticeGaussianVar
  have hc : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + x i)) * c) :=
    (summable_latticeGaussian hA x).mul_right c
  rw [latticeGaussianExpect_add x hF hc, latticeGaussianExpect_const hA x c]
  congr 1
  ext n
  ring

/-! #### First and second derivatives of `t ↦ Real.log (latticeGaussian A (u + t • w))` -/

lemma hasDerivAt_log_latticeGaussian_slice {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosDef) (u w : Fin g → ℝ) {t : ℝ} (ht : t ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt
      (fun s : ℝ => Real.log (latticeGaussian A (u + s • w)))
      ((∑' n : Fin g → ℤ,
        (-2 * Real.pi * dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + t • w) i))) *
          Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + t • w) i))) /
        latticeGaussian A (u + t • w)) t := by
  have hφ := hasDerivAt_latticeGaussian_slice hA u w ht
  have hpos : latticeGaussian A (u + t • w) ≠ 0 := (latticeGaussian_pos hA (u + t • w)).ne'
  exact hφ.log hpos

theorem deriv_log_latticeGaussian_slice_zero_at_zero {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosDef) (w : Fin g → ℝ) :
    deriv (fun t : ℝ => Real.log (latticeGaussian A (0 + t • w))) 0 = 0 := by
  let ψ : ℝ → ℝ := fun t => Real.log (latticeGaussian A (0 + t • w))
  have hψ : HasDerivAt ψ (deriv ψ 0) 0 :=
    (hasDerivAt_log_latticeGaussian_slice hA 0 w (by norm_num)).differentiableAt.hasDerivAt
  have heven : (fun t : ℝ => ψ (-t)) = ψ := by
    ext t
    simp only [ψ, zero_add, neg_smul, latticeGaussian_even]
  have hψ_neg0 : HasDerivAt ψ (deriv ψ 0) (-(0 : ℝ)) := by simpa using hψ
  have hneg : HasDerivAt (fun t : ℝ => ψ (-t)) (deriv ψ 0 * (-1)) 0 :=
    hψ_neg0.comp 0 (hasDerivAt_neg (0 : ℝ))
  rw [heven] at hneg
  have heq : deriv ψ 0 * (-1) = deriv ψ 0 := hneg.unique hψ
  linarith

lemma hasDerivAt_deriv_log_latticeGaussian_slice_at_zero {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosDef) (u w : Fin g → ℝ) :
    HasDerivAt
      (fun s : ℝ =>
        (∑' n : Fin g → ℤ,
          (-2 * Real.pi * dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) *
            Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + s • w) i))) /
        latticeGaussian A (u + s • w))
      (-2 * Real.pi * quadForm A w +
        4 * Real.pi ^ 2 * latticeGaussianVar A u (fun n => dotProduct w (A.mulVec (fun i => (n i : ℝ)))))
      0 := by
  have hφ0 := hasDerivAt_latticeGaussian_slice hA u w (show (0 : ℝ) ∈ Set.Ioo (-1 : ℝ) 1 by norm_num)
  have hφ'0 := hasDerivAt_deriv_latticeGaussian_slice_at_zero hA u w
  have hZne : latticeGaussian A (u + (0 : ℝ) • w) ≠ 0 := (latticeGaussian_pos hA _).ne'
  have hdiv := hφ'0.div hφ0 hZne
  convert hdiv using 1
  simp only [zero_smul, add_zero]
  set Z := latticeGaussian A u
  have hZ : Z ≠ 0 := (latticeGaussian_pos hA u).ne'
  let L : (Fin g → ℤ) → ℝ := fun n => dotProduct w (A.mulVec (fun i => (n i : ℝ)))
  let c₀ : ℝ := dotProduct w (A.mulVec u)
  let Lshift : (Fin g → ℤ) → ℝ := fun n => dotProduct w (A.mulVec (fun i => (n i : ℝ) + u i))
  have hLshift_eq : Lshift = fun n => L n + c₀ := by
    ext n
    simp only [Lshift, L, c₀]
    have hvec : (fun i => (n i : ℝ) + u i) = (fun i => (n i : ℝ)) + u := rfl
    rw [hvec, Matrix.mulVec_add, dotProduct_add]
  have hsum_Lshift : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) * Lshift n) :=
    summable_latticeGaussian_mul_lin_shift hA u w
  have hsum_Lshift2 : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) * (Lshift n) ^ 2) :=
    summable_latticeGaussian_mul_lin_shift_sq hA u w
  have hsum_L : Summable (fun n : Fin g → ℤ =>
      Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) * L n) := by
    have hsub := hsum_Lshift.sub ((summable_latticeGaussian hA u).mul_right c₀)
    refine hsub.congr fun n => ?_
    have : Lshift n = L n + c₀ := congrFun hLshift_eq n
    rw [this]; ring
  have hφ1 : (∑' n : Fin g → ℤ,
      (-2 * Real.pi * Lshift n) *
        Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i))) =
      -2 * Real.pi * Z * latticeGaussianExpect A u Lshift := by
    have hfun : (fun n : Fin g → ℤ =>
        (-2 * Real.pi * Lshift n) *
          Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i))) =
        (fun n => (-2 * Real.pi) *
          (Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) * Lshift n)) := by
      ext n; ring
    rw [hfun, tsum_mul_left]
    unfold latticeGaussianExpect
    change (-2 * Real.pi) * (∑' n, Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) * Lshift n) =
      -2 * Real.pi * Z * ((∑' n, Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) * Lshift n) / Z)
    field_simp
  have hφ2 : (∑' n : Fin g → ℤ,
      (-2 * Real.pi * quadForm A w + 4 * Real.pi ^ 2 * (Lshift n) ^ 2) *
        Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i))) =
      -2 * Real.pi * quadForm A w * Z +
        4 * Real.pi ^ 2 * Z * latticeGaussianExpect A u (fun n => (Lshift n) ^ 2) := by
    have hfun : (fun n : Fin g → ℤ =>
        (-2 * Real.pi * quadForm A w + 4 * Real.pi ^ 2 * (Lshift n) ^ 2) *
          Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i))) =
        (fun n => (-2 * Real.pi * quadForm A w) *
            Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) +
          (4 * Real.pi ^ 2) *
            (Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) * (Lshift n) ^ 2)) := by
      ext n; ring
    rw [hfun,
      ((summable_latticeGaussian hA u).mul_left _).tsum_add (hsum_Lshift2.mul_left _),
      tsum_mul_left, tsum_mul_left]
    unfold latticeGaussianExpect
    change (-2 * Real.pi * quadForm A w) * Z +
        4 * Real.pi ^ 2 * (∑' n, Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) * (Lshift n) ^ 2) =
      -2 * Real.pi * quadForm A w * Z +
        4 * Real.pi ^ 2 * Z * ((∑' n, Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)) * (Lshift n) ^ 2) / Z)
    field_simp
  have hvar : latticeGaussianVar A u L =
      latticeGaussianExpect A u (fun n => (Lshift n) ^ 2) -
        (latticeGaussianExpect A u Lshift) ^ 2 := by
    rw [← latticeGaussianVar_add_const hA u c₀ hsum_L, ← hLshift_eq,
      latticeGaussianVar_eq_expect_sq_sub_sq_expect hA u hsum_Lshift hsum_Lshift2]
  change -2 * Real.pi * quadForm A w + 4 * Real.pi ^ 2 * latticeGaussianVar A u L =
    ((∑' n, (-2 * Real.pi * quadForm A w + 4 * Real.pi ^ 2 * (Lshift n) ^ 2) *
        Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i))) * Z -
      (∑' n, (-2 * Real.pi * Lshift n) *
        Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i))) *
      (∑' n, (-2 * Real.pi * Lshift n) *
        Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + u i)))) / Z ^ 2
  rw [hφ1, hφ2, hvar]
  field_simp
  ring

theorem second_deriv_log_latticeGaussian_slice {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosDef) (u w : Fin g → ℝ) :
    deriv (deriv (fun t : ℝ => Real.log (latticeGaussian A (u + t • w)))) 0 =
      -2 * Real.pi * quadForm A w +
        4 * Real.pi ^ 2 *
          latticeGaussianVar A u (fun n => dotProduct w (A.mulVec (fun i => (n i : ℝ)))) := by
  let ψ : ℝ → ℝ := fun t => Real.log (latticeGaussian A (u + t • w))
  let ψ' : ℝ → ℝ := fun s =>
    (∑' n : Fin g → ℤ,
      (-2 * Real.pi * dotProduct w (A.mulVec (fun i => (n i : ℝ) + (u + s • w) i))) *
        Real.exp (-Real.pi * quadForm A (fun i => (n i : ℝ) + (u + s • w) i))) /
    latticeGaussian A (u + s • w)
  have heq : deriv ψ =ᶠ[𝓝 (0 : ℝ)] ψ' := by
    refine Filter.eventuallyEq_of_mem
      (Ioo_mem_nhds (a := (-1 : ℝ)) (b := (1 : ℝ)) (by norm_num) (by norm_num)) fun t ht => ?_
    exact (hasDerivAt_log_latticeGaussian_slice hA u w ht).deriv
  have h2 := (hasDerivAt_deriv_log_latticeGaussian_slice_at_zero hA u w).congr_of_eventuallyEq heq
  exact h2.deriv

/-- Symmetric second finite difference converges to `f''(0)` for any `C²`-at-0 function
differentiable on `(-1, 1)`. -/
lemma tendsto_second_diff_of_hasDerivAt {f f' : ℝ → ℝ} {L : ℝ}
    (hf : ∀ t ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt f (f' t) t)
    (hf' : HasDerivAt f' L 0) :
    Tendsto (fun ε : ℝ => (f ε + f (-ε) - 2 * f 0) / ε ^ 2) (𝓝[>] (0 : ℝ)) (𝓝 L) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro η hη
  have hslope := hf'.tendsto_slope_zero
  rw [Metric.tendsto_nhdsWithin_nhds] at hslope
  obtain ⟨δ, hδ_pos, hδ⟩ := hslope η hη
  refine ⟨min δ 1, lt_min hδ_pos one_pos, fun ε hε_pos hε_lt => ?_⟩
  have hε0 : 0 < ε := hε_pos
  have hε_δ : ε < δ := by
    have : |ε| < min δ 1 := by simpa [Real.dist_eq] using hε_lt
    exact (abs_of_pos hε0 ▸ this).trans_le (min_le_left _ _)
  have hε_1 : ε < 1 := by
    have : |ε| < min δ 1 := by simpa [Real.dist_eq] using hε_lt
    exact (abs_of_pos hε0 ▸ this).trans_le (min_le_right _ _)
  let G : ℝ → ℝ := fun t => f t + f (-t) - 2 * f 0
  let G' : ℝ → ℝ := fun t => f' t - f' (-t)
  let D : ℝ → ℝ := fun t => t ^ 2
  let D' : ℝ → ℝ := fun t => 2 * t
  have hG_deriv : ∀ t ∈ Set.Icc (0 : ℝ) ε, HasDerivAt G (G' t) t := by
    intro t ht
    have ht1 : t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have ht2 : -t ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have h1 := hf t ht1
    have h2 : HasDerivAt (fun s => f (-s)) (f' (-t) * (-1)) t :=
      (hf (-t) ht2).comp t (hasDerivAt_neg t)
    convert (h1.add h2).sub (hasDerivAt_const t (2 * f 0)) using 1
    simp only [G']
    ring
  have hG_cont : ContinuousOn G (Set.Icc 0 ε) :=
    fun t ht => (hG_deriv t ht).continuousAt.continuousWithinAt
  have hD_cont : ContinuousOn D (Set.Icc 0 ε) := (continuous_pow 2).continuousOn
  have hD_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) ε, HasDerivAt D (D' t) t := by
    intro t _
    convert hasDerivAt_pow 2 t using 1
    simp only [D']
    ring
  obtain ⟨c, hc, hratio⟩ := exists_ratio_hasDerivAt_eq_ratio_slope G G' hε0 hG_cont
    (fun t ht => hG_deriv t ⟨ht.1.le, ht.2.le⟩) D D' hD_cont hD_deriv
  have hG0 : G 0 = 0 := by simp [G]; ring
  have hD0 : D 0 = 0 := by simp [D]
  have hc_pos : 0 < c := hc.1
  have hc_lt_δ : c < δ := hc.2.trans hε_δ
  have hquot : G ε / ε ^ 2 =
      ((c⁻¹ • (f' (0 + c) - f' 0)) + ((-c)⁻¹ • (f' (0 + (-c)) - f' 0))) / 2 := by
    simp only [D, D', G', hD0, hG0, sub_zero] at hratio
    simp only [smul_eq_mul, zero_add]
    have hεne : ε ≠ 0 := hε0.ne'
    have hcne : c ≠ 0 := hc_pos.ne'
    have h1 : G ε / ε ^ 2 = (f' c - f' (-c)) / (2 * c) := by
      rw [div_eq_div_iff (pow_ne_zero 2 hεne) (by positivity)]
      linarith
    rw [h1]
    field_simp
    ring
  have hpos_c : dist (c⁻¹ • (f' (0 + c) - f' 0)) L < η :=
    hδ (Set.mem_compl_singleton_iff.mpr hc_pos.ne')
      (by simpa [Real.dist_eq, abs_of_pos hc_pos] using hc_lt_δ)
  have hneg_c : dist ((-c)⁻¹ • (f' (0 + (-c)) - f' 0)) L < η :=
    hδ (Set.mem_compl_singleton_iff.mpr (neg_ne_zero.mpr hc_pos.ne'))
      (by simpa [Real.dist_eq, abs_neg, abs_of_pos hc_pos] using hc_lt_δ)
  rw [Real.dist_eq] at hpos_c hneg_c ⊢
  change |G ε / ε ^ 2 - L| < η
  rw [hquot]
  have hsplit : ((c⁻¹ • (f' (0 + c) - f' 0)) + ((-c)⁻¹ • (f' (0 + (-c)) - f' 0))) / 2 - L =
      ((c⁻¹ • (f' (0 + c) - f' 0) - L) + ((-c)⁻¹ • (f' (0 + (-c)) - f' 0) - L)) / 2 := by
    ring
  rw [hsplit, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have htri := abs_add_le (c⁻¹ • (f' (0 + c) - f' 0) - L)
    ((-c)⁻¹ • (f' (0 + (-c)) - f' 0) - L)
  linarith

/-- The Hessian of `log (latticeGaussian A ·)` is minimized at the origin. -/
theorem hessian_log_latticeGaussian_ge_zero {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ}
    (hA : A.PosDef) (u w : Fin g → ℝ) :
    deriv (deriv (fun t : ℝ => Real.log (latticeGaussian A (0 + t • w)))) 0 ≤
      deriv (deriv (fun t : ℝ => Real.log (latticeGaussian A (u + t • w)))) 0 := by
  let ψu : ℝ → ℝ := fun t => Real.log (latticeGaussian A (u + t • w))
  let ψ0 : ℝ → ℝ := fun t => Real.log (latticeGaussian A (0 + t • w))
  have htend_u : Tendsto (fun ε : ℝ => (ψu ε + ψu (-ε) - 2 * ψu 0) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (deriv ψu) 0)) := by
    rw [second_deriv_log_latticeGaussian_slice hA u w]
    exact tendsto_second_diff_of_hasDerivAt
      (fun t ht => hasDerivAt_log_latticeGaussian_slice hA u w ht)
      (hasDerivAt_deriv_log_latticeGaussian_slice_at_zero hA u w)
  have htend_0 : Tendsto (fun ε : ℝ => (ψ0 ε + ψ0 (-ε) - 2 * ψ0 0) / ε ^ 2)
      (𝓝[>] (0 : ℝ)) (𝓝 (deriv (deriv ψ0) 0)) := by
    rw [second_deriv_log_latticeGaussian_slice hA 0 w]
    exact tendsto_second_diff_of_hasDerivAt
      (fun t ht => hasDerivAt_log_latticeGaussian_slice hA 0 w ht)
      (hasDerivAt_deriv_log_latticeGaussian_slice_at_zero hA 0 w)
  refine le_of_tendsto_of_tendsto htend_0 htend_u ?_
  refine eventually_nhdsWithin_of_forall fun ε hε => ?_
  dsimp only
  have hε0 : ε ≠ 0 := ne_of_gt hε
  have hdiff := log_latticeGaussian_second_diff_nonneg hA u w hε0
  have hψu_eq : ψu ε + ψu (-ε) - 2 * ψu 0 =
      Real.log (latticeGaussian A (u + ε • w)) +
        Real.log (latticeGaussian A (u - ε • w)) -
        2 * Real.log (latticeGaussian A u) := by
    simp only [ψu, neg_smul, ← sub_eq_add_neg, zero_smul, add_zero]
  have hψ0_eq : ψ0 ε + ψ0 (-ε) - 2 * ψ0 0 =
      2 * Real.log (latticeGaussian A (ε • w)) - 2 * Real.log (latticeGaussian A 0) := by
    simp only [ψ0, zero_add, neg_smul, latticeGaussian_even, zero_smul]
    ring
  rw [hψu_eq, hψ0_eq]
  rw [sub_div] at hdiff
  linarith

/-- Variance of linear functionals of the form `n ↦ ⟨w, A n⟩` is minimized at shift `0`. -/
theorem latticeGaussian_var_ge_zero {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u w : Fin g → ℝ) :
    latticeGaussianVar A 0 (fun n => dotProduct w (A.mulVec (fun i => (n i : ℝ)))) ≤
      latticeGaussianVar A u (fun n => dotProduct w (A.mulVec (fun i => (n i : ℝ)))) := by
  have hhess := hessian_log_latticeGaussian_ge_zero hA u w
  rw [second_deriv_log_latticeGaussian_slice hA 0 w,
    second_deriv_log_latticeGaussian_slice hA u w] at hhess
  have h4pi : 0 < 4 * Real.pi ^ 2 := by positivity
  nlinarith

/-- Covariance positivity: for every `u v : Fin g → ℝ`, the variance of `n ↦ ⟨v, n⟩` under
the shifted lattice Gaussian at `u` is at least its variance at `0`. -/
theorem latticeGaussian_cov_ge_zero {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (u v : Fin g → ℝ) :
    latticeGaussianVar A 0 (fun n => dotProduct v (fun i => (n i : ℝ))) ≤
      latticeGaussianVar A u (fun n => dotProduct v (fun i => (n i : ℝ))) := by
  let w : Fin g → ℝ := A⁻¹.mulVec v
  have hvar := latticeGaussian_var_ge_zero hA u w
  have hfun : (fun n : Fin g → ℤ => dotProduct w (A.mulVec (fun i => (n i : ℝ)))) =
      (fun n : Fin g → ℤ => dotProduct v (fun i => (n i : ℝ))) := by
    ext n
    rw [dotProduct_mulVec_symm hA, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv A (A.isUnit_iff_isUnit_det.mp hA.isUnit),
      Matrix.one_mulVec, dotProduct_comm]
  simpa only [hfun] using hvar

end AnalyticCapacitySubadditivity
