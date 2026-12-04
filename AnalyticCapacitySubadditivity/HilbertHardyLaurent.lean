import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.SummableUniformlyOn
import Mathlib.Topology.Algebra.InfiniteSum.TsumUniformlyOn
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.DiskOperator
import AnalyticCapacitySubadditivity.ClassicalInterface

/-!
# Infinite-Dimensional Hilbert–Hardy–Laurent Operator for Circle Domains

This module constructs the concrete infinite-dimensional Hilbert-space Hardy–Laurent operator
for an arbitrary `DiskFamily n` and subset `A : Finset (Fin n)` (`E_A = D.unionSet A`), and
unconditionally proves from first principles in Mathlib4:

1. **Hilbert–Schmidt operator `K_op`** on `DiskHilbert n A := lp (fun _ : DiskIdx n A => ℂ) 2`,
   with Hilbert–Schmidt norm bound and explicit entrywise action and adjoint;
2. **Coercive invertibility of `B_op := 1 + K_op† K_op`**: `B_equiv : DiskHilbert n A ≃L[ℂ] DiskHilbert n A`
   with `‖(B_equiv D A).symm‖ ≤ 1`;
3. **Concrete Szegő–Garabedian kernels `H_hl`, `q_hl`, defect `Psi_hl`, and capacity functional `gamma_hl`**,
   together with exact empty and single-disk formulas;
4. **Exponential mode decay (`D_λ`-scaling)**, holomorphicity of `H_hl` and `q_hl` on the enlarged
   neighborhood `Ω_λ ⊃ (D.unionSet A)ᶜ ∪ ∂E_A`, and asymptotics at `∞`;
5. **Boundary adjoint relation `H_hl_q_hl_boundary_adj`** and **boundary vanishing `Psi_hl_boundary_zero`**;
6. **Disk-nucleation convergence `Psi_hl_tendsto_zero`** (Lemma 6.2(1));
7. **Garabedian capacity upper bound `analyticCapacity_le_gamma_hl`**.
-/

open Complex Metric Set Filter Topology
open scoped Real BigOperators InnerProductSpace ENNReal

namespace AnalyticCapacitySubadditivity

noncomputable section

/-!
## Section 1: General Hilbert–Schmidt Operators on `ℓ²(ι, ℂ)`
-/

section HilbertSchmidt

variable {ι : Type*}

private lemma two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by
  norm_num

private lemma lp2_memLp_iff {f : ι → ℂ} :
    Memℓp f 2 ↔ Summable (fun i : ι => ‖f i‖ ^ 2) := by
  rw [memℓp_gen_iff two_toReal_pos]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma lp2_mem_iff {f : ι → ℂ} :
    f ∈ lp (fun _ : ι => ℂ) 2 ↔ Summable (fun i : ι => ‖f i‖ ^ 2) :=
  lp2_memLp_iff

private lemma lp2_norm_sq_eq_tsum (x : lp (fun _ : ι => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum two_toReal_pos x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma lp2_summable_norm_sq (x : lp (fun _ : ι => ℂ) 2) :
    Summable (fun i : ι => ‖x i‖ ^ 2) :=
  lp2_memLp_iff.mp x.2

private lemma lp2_inner_eq_tsum (x y : lp (fun _ : ι => ℂ) 2) :
    ⟪x, y⟫_ℂ = ∑' i : ι, starRingEnd ℂ (x i) * y i := by
  rw [lp.inner_eq_tsum]
  refine tsum_congr fun i => ?_
  simp [mul_comm]

private lemma lp2_summable_mul (x y : lp (fun _ : ι => ℂ) 2) :
    Summable (fun i : ι => ‖x i * y i‖) := by
  have hsum : Summable (fun i : ι => (‖x i‖ ^ 2 + ‖y i‖ ^ 2) / 2) :=
    ((lp2_summable_norm_sq x).add (lp2_summable_norm_sq y)).div_const 2
  refine Summable.of_nonneg_of_le (fun i => norm_nonneg _) (fun i => ?_) hsum
  rw [norm_mul]
  nlinarith [sq_nonneg (‖x i‖ - ‖y i‖)]

/-- Entrywise complex conjugation on `ℓ²(ι, ℂ)`. -/
def lp2Conj (x : lp (fun _ : ι => ℂ) 2) : lp (fun _ : ι => ℂ) 2 :=
  ⟨fun i => starRingEnd ℂ (x i), lp2_mem_iff.mpr (by
    simpa only [RCLike.norm_conj] using lp2_summable_norm_sq x)⟩

@[simp]
lemma lp2Conj_apply (x : lp (fun _ : ι => ℂ) 2) (i : ι) :
    lp2Conj x i = starRingEnd ℂ (x i) := rfl

lemma lp2Conj_norm (x : lp (fun _ : ι => ℂ) 2) : ‖lp2Conj x‖ = ‖x‖ := by
  have hsq : ‖lp2Conj x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum]
    refine tsum_congr fun i => ?_
    simp
  nlinarith [norm_nonneg (lp2Conj x), norm_nonneg x]

lemma lp2_inner_conj_left (x y : lp (fun _ : ι => ℂ) 2) :
    ⟪lp2Conj x, y⟫_ℂ = ∑' i : ι, x i * y i := by
  rw [lp2_inner_eq_tsum]
  refine tsum_congr fun i => ?_
  simp

private lemma hs_row_summable {G : ι × ι → ℂ} (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2))
    (a : ι) : Summable (fun b : ι => ‖G (a, b)‖ ^ 2) :=
  hG.prod_factor a

private lemma hs_row_vec {G : ι × ι → ℂ} (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2))
    (a : ι) : Memℓp (fun b : ι => starRingEnd ℂ (G (a, b))) 2 := by
  rw [lp2_memLp_iff]
  simpa only [RCLike.norm_conj] using hs_row_summable hG a

private def hsRowLp (G : ι × ι → ℂ) (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2))
    (a : ι) : lp (fun _ : ι => ℂ) 2 :=
  ⟨fun b => starRingEnd ℂ (G (a, b)), hs_row_vec hG a⟩

private lemma hsRowLp_norm_sq (G : ι × ι → ℂ) (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2))
    (a : ι) : ‖hsRowLp G hG a‖ ^ 2 = ∑' b : ι, ‖G (a, b)‖ ^ 2 := by
  rw [lp2_norm_sq_eq_tsum]
  refine tsum_congr fun b => ?_
  simp [hsRowLp]

private lemma hsRowLp_inner (G : ι × ι → ℂ) (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2))
    (a : ι) (x : lp (fun _ : ι => ℂ) 2) :
    ⟪hsRowLp G hG a, x⟫_ℂ = ∑' b : ι, G (a, b) * x b := by
  rw [lp2_inner_eq_tsum]
  refine tsum_congr fun b => ?_
  simp [hsRowLp]

private lemma hs_summable_row_norm_sq {G : ι × ι → ℂ}
    (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2)) :
    Summable (fun a : ι => ∑' b : ι, ‖G (a, b)‖ ^ 2) :=
  hG.prod

private lemma hs_tsum_row_norm_sq {G : ι × ι → ℂ}
    (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2)) :
    (∑' a : ι, ∑' b : ι, ‖G (a, b)‖ ^ 2) = ∑' p : ι × ι, ‖G p‖ ^ 2 :=
  hG.tsum_prod.symm

private lemma hs_apply_memLp (G : ι × ι → ℂ) (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2))
    (x : lp (fun _ : ι => ℂ) 2) :
    Memℓp (fun a : ι => ∑' b : ι, G (a, b) * x b) 2 := by
  rw [lp2_memLp_iff]
  have hdom : Summable (fun a : ι => (∑' b : ι, ‖G (a, b)‖ ^ 2) * ‖x‖ ^ 2) :=
    (hs_summable_row_norm_sq hG).mul_right (‖x‖ ^ 2)
  refine Summable.of_nonneg_of_le (fun a => sq_nonneg _) (fun a => ?_) hdom
  rw [← hsRowLp_inner G hG a x, ← hsRowLp_norm_sq G hG a]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (hsRowLp G hG a) x
  have hsq : ‖⟪hsRowLp G hG a, x⟫_ℂ‖ ^ 2 ≤ (‖hsRowLp G hG a‖ * ‖x‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hcs 2
  simpa only [mul_pow] using hsq

/-- Underlying linear map of a Hilbert–Schmidt operator on `ℓ²(ι, ℂ)`. -/
private def hsLinearMap (G : ι × ι → ℂ) (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2)) :
    lp (fun _ : ι => ℂ) 2 →ₗ[ℂ] lp (fun _ : ι => ℂ) 2 where
  toFun x := ⟨fun a => ∑' b : ι, G (a, b) * x b, hs_apply_memLp G hG x⟩
  map_add' x y := by
    ext a
    have h1 : (∑' b : ι, G (a, b) * (x + y) b) = ⟪hsRowLp G hG a, x + y⟫_ℂ :=
      (hsRowLp_inner G hG a (x + y)).symm
    rw [inner_add_right, hsRowLp_inner, hsRowLp_inner] at h1
    simpa only [lp.coeFn_add, Pi.add_apply] using h1
  map_smul' c x := by
    ext a
    have h1 : (∑' b : ι, G (a, b) * (c • x) b) = ⟪hsRowLp G hG a, c • x⟫_ℂ :=
      (hsRowLp_inner G hG a (c • x)).symm
    rw [inner_smul_right, hsRowLp_inner] at h1
    simpa only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] using h1

private lemma hsLinearMap_bound (G : ι × ι → ℂ) (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2))
    (x : lp (fun _ : ι => ℂ) 2) :
    ‖hsLinearMap G hG x‖ ≤ Real.sqrt (∑' p : ι × ι, ‖G p‖ ^ 2) * ‖x‖ := by
  have hG_nonneg : 0 ≤ ∑' p : ι × ι, ‖G p‖ ^ 2 := tsum_nonneg (fun p => sq_nonneg _)
  have hsq : ‖hsLinearMap G hG x‖ ^ 2 ≤ (∑' p : ι × ι, ‖G p‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [lp2_norm_sq_eq_tsum]
    have hdom : Summable (fun a : ι => (∑' b : ι, ‖G (a, b)‖ ^ 2) * ‖x‖ ^ 2) :=
      (hs_summable_row_norm_sq hG).mul_right (‖x‖ ^ 2)
    have h1 : Summable (fun a : ι => ‖hsLinearMap G hG x a‖ ^ 2) :=
      lp2_summable_norm_sq (hsLinearMap G hG x)
    calc
      ∑' a : ι, ‖hsLinearMap G hG x a‖ ^ 2
          ≤ ∑' a : ι, (∑' b : ι, ‖G (a, b)‖ ^ 2) * ‖x‖ ^ 2 := by
            refine Summable.tsum_le_tsum (fun a => ?_) h1 hdom
            change ‖∑' b : ι, G (a, b) * x b‖ ^ 2 ≤ _
            rw [← hsRowLp_inner G hG a x, ← hsRowLp_norm_sq G hG a]
            have hcs := norm_inner_le_norm (𝕜 := ℂ) (hsRowLp G hG a) x
            simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hcs 2
      _ = (∑' a : ι, ∑' b : ι, ‖G (a, b)‖ ^ 2) * ‖x‖ ^ 2 := tsum_mul_right
      _ = (∑' p : ι × ι, ‖G p‖ ^ 2) * ‖x‖ ^ 2 := by rw [hs_tsum_row_norm_sq hG]
  have hbound : 0 ≤ Real.sqrt (∑' p : ι × ι, ‖G p‖ ^ 2) * ‖x‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg x)
  have hsq' : ‖hsLinearMap G hG x‖ ^ 2 ≤ (Real.sqrt (∑' p : ι × ι, ‖G p‖ ^ 2) * ‖x‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hG_nonneg]
    exact hsq
  nlinarith [norm_nonneg (hsLinearMap G hG x)]

/-- Bounded linear Hilbert–Schmidt operator on `ℓ²(ι, ℂ)` induced by a square-summable kernel `G`. -/
def hsOp (G : ι × ι → ℂ) (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2)) :
    lp (fun _ : ι => ℂ) 2 →L[ℂ] lp (fun _ : ι => ℂ) 2 :=
  (hsLinearMap G hG).mkContinuous (Real.sqrt (∑' p : ι × ι, ‖G p‖ ^ 2)) (hsLinearMap_bound G hG)

lemma hsOp_apply (G : ι × ι → ℂ) (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2))
    (x : lp (fun _ : ι => ℂ) 2) (a : ι) :
    hsOp G hG x a = ∑' b : ι, G (a, b) * x b := rfl

lemma hsOp_norm_le (G : ι × ι → ℂ) (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2)) :
    ‖hsOp G hG‖ ≤ Real.sqrt (∑' p : ι × ι, ‖G p‖ ^ 2) :=
  (hsLinearMap G hG).mkContinuous_norm_le (Real.sqrt_nonneg _) (hsLinearMap_bound G hG)

private lemma hs_adjoint_kernel_summable {G : ι × ι → ℂ}
    (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2)) :
    Summable (fun p : ι × ι => ‖starRingEnd ℂ (G (p.2, p.1))‖ ^ 2) := by
  have hswap : Summable (fun p : ι × ι => ‖G (p.2, p.1)‖ ^ 2) :=
    hG.comp_injective (Equiv.prodComm ι ι).injective
  simpa only [RCLike.norm_conj] using hswap

private lemma hs_triple_summable {G : ι × ι → ℂ}
    (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2))
    (x y : lp (fun _ : ι => ℂ) 2) :
    Summable (fun p : ι × ι => ‖starRingEnd ℂ (x p.1) * (G p * y p.2)‖) := by
  have hxy : Summable (fun p : ι × ι => ‖x p.1‖ ^ 2 * ‖y p.2‖ ^ 2) :=
    (lp2_summable_norm_sq x).mul_of_nonneg (lp2_summable_norm_sq y)
      (fun _ => sq_nonneg _) (fun _ => sq_nonneg _)
  have hdom : Summable (fun p : ι × ι => (‖G p‖ ^ 2 + ‖x p.1‖ ^ 2 * ‖y p.2‖ ^ 2) / 2) :=
    (hG.add hxy).div_const 2
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hdom
  simp only [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖G p‖ - ‖x p.1‖ * ‖y p.2‖)]

lemma hsOp_adjoint (G : ι × ι → ℂ) (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2)) :
    (hsOp G hG).adjoint =
      hsOp (fun p : ι × ι => starRingEnd ℂ (G (p.2, p.1))) (hs_adjoint_kernel_summable hG) := by
  set G' : ι × ι → ℂ := fun p => starRingEnd ℂ (G (p.2, p.1))
  have hG' : Summable (fun p : ι × ι => ‖G' p‖ ^ 2) := hs_adjoint_kernel_summable hG
  apply ContinuousLinearMap.ext
  intro x
  apply ext_inner_right ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_left]
  rw [lp2_inner_eq_tsum, lp2_inner_eq_tsum]
  let F : ι → ι → ℂ := fun a b => starRingEnd ℂ (x a) * (G (a, b) * y b)
  have hF : Summable (Function.uncurry F) := (hs_triple_summable hG x y).of_norm
  have hLHS : (∑' a : ι, starRingEnd ℂ (x a) * (hsOp G hG y) a) =
      ∑' a : ι, ∑' b : ι, F a b := by
    refine tsum_congr fun a => ?_
    rw [hsOp_apply, ← tsum_mul_left]
  have hRHS : (∑' b : ι, starRingEnd ℂ ((hsOp G' hG' x) b) * y b) =
      ∑' b : ι, ∑' a : ι, F a b := by
    refine tsum_congr fun b => ?_
    rw [hsOp_apply]
    have hconj : starRingEnd ℂ (∑' a : ι, G' (b, a) * x a) =
        ∑' a : ι, starRingEnd ℂ (G' (b, a) * x a) :=
      Complex.conjCLE.map_tsum
    rw [hconj, ← tsum_mul_right]
    refine tsum_congr fun a => ?_
    simp only [F, G', map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
    ring
  rw [hLHS, hRHS]
  exact hF.tsum_comm.symm

lemma hsOp_adjoint_apply (G : ι × ι → ℂ) (hG : Summable (fun p : ι × ι => ‖G p‖ ^ 2))
    (x : lp (fun _ : ι => ℂ) 2) (b : ι) :
    (hsOp G hG).adjoint x b = ∑' a : ι, starRingEnd ℂ (G (a, b)) * x a := by
  rw [hsOp_adjoint, hsOp_apply]

lemma hs_sub_summable {G₁ G₂ : ι × ι → ℂ}
    (hG₁ : Summable (fun p : ι × ι => ‖G₁ p‖ ^ 2))
    (hG₂ : Summable (fun p : ι × ι => ‖G₂ p‖ ^ 2)) :
    Summable (fun p : ι × ι => ‖G₁ p - G₂ p‖ ^ 2) := by
  have hdom : Summable (fun p : ι × ι => 2 * (‖G₁ p‖ ^ 2 + ‖G₂ p‖ ^ 2)) :=
    (hG₁.add hG₂).mul_left 2
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) hdom
  have htri : ‖G₁ p - G₂ p‖ ≤ ‖G₁ p‖ + ‖G₂ p‖ := norm_sub_le _ _
  have hsq : ‖G₁ p - G₂ p‖ ^ 2 ≤ (‖G₁ p‖ + ‖G₂ p‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  nlinarith [sq_nonneg (‖G₁ p‖ - ‖G₂ p‖)]

lemma hsOp_sub {G₁ G₂ : ι × ι → ℂ}
    (hG₁ : Summable (fun p : ι × ι => ‖G₁ p‖ ^ 2))
    (hG₂ : Summable (fun p : ι × ι => ‖G₂ p‖ ^ 2)) :
    hsOp G₁ hG₁ - hsOp G₂ hG₂ = hsOp (fun p => G₁ p - G₂ p) (hs_sub_summable hG₁ hG₂) := by
  apply ContinuousLinearMap.ext
  intro x
  ext a
  simp only [sub_apply, lp.coeFn_sub, Pi.sub_apply, hsOp_apply]
  have h1 : Summable (fun b : ι => G₁ (a, b) * x b) :=
    (lp2_summable_mul (lp2Conj (hsRowLp G₁ hG₁ a)) x).of_norm.congr fun b => by simp [hsRowLp]
  have h2 : Summable (fun b : ι => G₂ (a, b) * x b) :=
    (lp2_summable_mul (lp2Conj (hsRowLp G₂ hG₂ a)) x).of_norm.congr fun b => by simp [hsRowLp]
  rw [← h1.tsum_sub h2]
  refine tsum_congr fun b => ?_
  ring

end HilbertSchmidt

/-!
## Section 2: Coercivity & Invertibility of `I + T† T`
-/

section CoerciveInverse

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Positive-definite operator `B = I + T† T` on a complex Hilbert space. -/
def oneAddAdjointComp (T : H →L[ℂ] H) : H →L[ℂ] H :=
  ContinuousLinearMap.id ℂ H + T.adjoint.comp T

lemma inner_oneAddAdjointComp (T : H →L[ℂ] H) (x : H) :
    ⟪oneAddAdjointComp T x, x⟫_ℂ = ((‖x‖ ^ 2 + ‖T x‖ ^ 2 : ℝ) : ℂ) := by
  rw [oneAddAdjointComp, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    inner_add_left, ContinuousLinearMap.adjoint_inner_left,
    inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  simp only [Complex.coe_algebraMap, Complex.ofReal_add, Complex.ofReal_pow]

lemma re_inner_oneAddAdjointComp (T : H →L[ℂ] H) (x : H) :
    (⟪oneAddAdjointComp T x, x⟫_ℂ).re = ‖x‖ ^ 2 + ‖T x‖ ^ 2 := by
  rw [inner_oneAddAdjointComp, Complex.ofReal_re]

lemma norm_le_oneAddAdjointComp (T : H →L[ℂ] H) (x : H) :
    ‖x‖ ≤ ‖oneAddAdjointComp T x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  · have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have h1 : ‖x‖ ^ 2 ≤ (⟪oneAddAdjointComp T x, x⟫_ℂ).re := by
      rw [re_inner_oneAddAdjointComp]
      linarith [sq_nonneg ‖T x‖]
    have h2 : (⟪oneAddAdjointComp T x, x⟫_ℂ).re ≤ ‖⟪oneAddAdjointComp T x, x⟫_ℂ‖ :=
      Complex.re_le_norm _
    have h3 : ‖⟪oneAddAdjointComp T x, x⟫_ℂ‖ ≤ ‖oneAddAdjointComp T x‖ * ‖x‖ :=
      norm_inner_le_norm _ _
    nlinarith

lemma antilipschitz_oneAddAdjointComp (T : H →L[ℂ] H) :
    AntilipschitzWith 1 (oneAddAdjointComp T) := by
  refine AntilipschitzWith.of_le_mul_dist fun x y => ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, ← map_sub]
  exact norm_le_oneAddAdjointComp T (x - y)

lemma bijective_oneAddAdjointComp (T : H →L[ℂ] H) :
    Function.Bijective (oneAddAdjointComp T) := by
  have hinj : Function.Injective (oneAddAdjointComp T) :=
    (antilipschitz_oneAddAdjointComp T).injective
  refine ⟨hinj, ?_⟩
  set S : Submodule ℂ H := LinearMap.range (oneAddAdjointComp T).toLinearMap
  have hS_closed : IsClosed (S : Set H) := by
    have hrange : (S : Set H) = Set.range (oneAddAdjointComp T) := rfl
    rw [hrange]
    exact (antilipschitz_oneAddAdjointComp T).isClosed_range (oneAddAdjointComp T).uniformContinuous
  have hS_orth : Sᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h0 : ⟪oneAddAdjointComp T y, y⟫_ℂ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (LinearMap.mem_range_self _ y) hy
    have hre : ‖y‖ ^ 2 + ‖T y‖ ^ 2 = 0 := by
      rw [← re_inner_oneAddAdjointComp T y, h0, Complex.zero_re]
    have hy0 : ‖y‖ = 0 := by nlinarith [sq_nonneg ‖T y‖, norm_nonneg y]
    exact norm_eq_zero.mp hy0
  have hS_top : S = ⊤ := by
    have hcl : S.topologicalClosure = S := hS_closed.submodule_topologicalClosure_eq
    rw [← hcl, ← S.orthogonal_orthogonal_eq_closure, hS_orth, Submodule.bot_orthogonal_eq_top]
  intro y
  have hy : y ∈ S := by rw [hS_top]; trivial
  exact hy

/-- Continuous `ℂ`-linear equivalence `I + T† T : H ≃L[ℂ] H`, with `‖(I + T† T)⁻¹‖ ≤ 1`. -/
def oneAddAdjointCompEquiv (T : H →L[ℂ] H) : H ≃L[ℂ] H :=
  let e : H ≃ₗ[ℂ] H := LinearEquiv.ofBijective (oneAddAdjointComp T).toLinearMap
    (bijective_oneAddAdjointComp T)
  let invCLM : H →L[ℂ] H := e.symm.toLinearMap.mkContinuous 1 fun y => by
    have h := norm_le_oneAddAdjointComp T (e.symm y)
    have heq : oneAddAdjointComp T (e.symm y) = y := e.apply_symm_apply y
    rw [heq] at h
    simpa only [one_mul, LinearEquiv.coe_toLinearMap] using h
  { e with
    continuous_toFun := (oneAddAdjointComp T).continuous
    continuous_invFun := invCLM.continuous }

lemma oneAddAdjointCompEquiv_apply (T : H →L[ℂ] H) (x : H) :
    oneAddAdjointCompEquiv T x = oneAddAdjointComp T x := rfl

lemma oneAddAdjointCompEquiv_symm_norm_le (T : H →L[ℂ] H) :
    ‖((oneAddAdjointCompEquiv T).symm : H →L[ℂ] H)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun y => ?_
  have h := norm_le_oneAddAdjointComp T ((oneAddAdjointCompEquiv T).symm y)
  have heq : oneAddAdjointComp T ((oneAddAdjointCompEquiv T).symm y) = y :=
    (oneAddAdjointCompEquiv T).apply_symm_apply y
  rw [heq] at h
  simpa only [one_mul, ContinuousLinearEquiv.coe_coe] using h

end CoerciveInverse

/-!
## Section 3: Hardy–Laurent Hilbert Space `DiskHilbert`, `K_op`, `B_op`, `B_equiv`
-/

/-- Index type for Laurent modes on disks `j ∈ A`: `(j, k)` represents mode `k + 1 ≥ 1` on `∂D_j`. -/
abbrev DiskIdx (n : ℕ) (A : Finset (Fin n)) := { j : Fin n // j ∈ A } × ℕ

/-- Concrete infinite-dimensional Hilbert space `ℓ²(A × ℕ, ℂ)` of boundary Laurent coefficients. -/
abbrev DiskHilbert (n : ℕ) (A : Finset (Fin n)) := lp (fun _ : DiskIdx n A => ℂ) 2

/-- Helper: double sum bound on `ℕ × ℕ` for nonneg terms bounded row-by-row by a summable sequence. -/
private lemma summable_prod_nat_and_tsum_le {f : ℕ × ℕ → ℝ} {g : ℕ → ℝ}
    (hf_nonneg : ∀ p, 0 ≤ f p)
    (hf_row : ∀ k, Summable (fun l => f (k, l)))
    (hf_row_le : ∀ k, (∑' l, f (k, l)) ≤ g k)
    (hg : Summable g) :
    Summable f ∧ (∑' p : ℕ × ℕ, f p) ≤ ∑' k : ℕ, g k := by
  have hg_nonneg : ∀ k, 0 ≤ g k := fun k => le_trans (tsum_nonneg fun l => hf_nonneg (k, l)) (hf_row_le k)
  have hfin : ∀ s : Finset (ℕ × ℕ), ∑ p ∈ s, f p ≤ ∑' k : ℕ, g k := by
    intro s
    let s₁ : Finset ℕ := s.image Prod.fst
    let s₂ : Finset ℕ := s.image Prod.snd
    have hsub : s ⊆ s₁ ×ˢ s₂ := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp, Finset.mem_image_of_mem _ hp⟩
    calc
      ∑ p ∈ s, f p ≤ ∑ p ∈ s₁ ×ˢ s₂, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf_nonneg p)
      _ = ∑ k ∈ s₁, ∑ l ∈ s₂, f (k, l) := Finset.sum_product s₁ s₂ f
      _ ≤ ∑ k ∈ s₁, ∑' l : ℕ, f (k, l) :=
        Finset.sum_le_sum fun k _ => (hf_row k).sum_le_tsum s₂ (fun l _ => hf_nonneg (k, l))
      _ ≤ ∑ k ∈ s₁, g k := Finset.sum_le_sum fun k _ => hf_row_le k
      _ ≤ ∑' k : ℕ, g k := hg.sum_le_tsum s₁ (fun k _ => hg_nonneg k)
  exact ⟨summable_of_sum_le hf_nonneg hfin, Real.tsum_le_of_sum_le hf_nonneg hfin⟩

/-- Helper: summability over `F × β` when `F` is finite and each fiber `β` is summable (nonneg). -/
private lemma summable_prod_of_fintype_nonneg {F β : Type*} [Fintype F] [DecidableEq β]
    {f : F × β → ℝ}
    (hf_nonneg : ∀ p, 0 ≤ f p)
    (hf_fiber : ∀ a : F, Summable (fun b : β => f (a, b))) :
    Summable f ∧ (∑' p : F × β, f p) = ∑ a : F, ∑' b : β, f (a, b) := by
  have hfin : ∀ s : Finset (F × β), ∑ p ∈ s, f p ≤ ∑ a : F, ∑' b : β, f (a, b) := by
    intro s
    let s₂ : Finset β := s.image Prod.snd
    have hsub : s ⊆ Finset.univ ×ˢ s₂ := by
      intro p hp
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_image_of_mem Prod.snd hp⟩
    calc
      ∑ p ∈ s, f p ≤ ∑ p ∈ Finset.univ ×ˢ s₂, f p :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => hf_nonneg p)
      _ = ∑ a : F, ∑ b ∈ s₂, f (a, b) := Finset.sum_product Finset.univ s₂ f
      _ ≤ ∑ a : F, ∑' b : β, f (a, b) :=
        Finset.sum_le_sum fun a _ => (hf_fiber a).sum_le_tsum s₂ (fun b _ => hf_nonneg (a, b))
  have hsum : Summable f := summable_of_sum_le hf_nonneg hfin
  refine ⟨hsum, ?_⟩
  rw [hsum.tsum_prod, tsum_fintype]

/-- Exact formula for `hlEntry (k + 1) (l + 1)` with simplified natural indices. -/
lemma hlEntry_succ_succ (k l : ℕ) (z_j z_i : ℂ) (r_i r_j : ℝ) :
    hlEntry (k + 1) (l + 1) z_j z_i r_i r_j =
      ((-1 : ℂ) ^ l) * (Nat.choose (k + l) l : ℂ) *
      (((r_i ^ ((k : ℝ) + 1 / 2) * r_j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ)) /
      (z_j - z_i) ^ (k + l + 1) := by
  unfold hlEntry
  have h1 : l + 1 - 1 = l := by omega
  have h2 : k + 1 + (l + 1) - 2 = k + l := by omega
  have h3 : k + 1 + (l + 1) - 1 = k + l + 1 := by omega
  have hk : ((k + 1 : ℕ) : ℝ) - 1 / 2 = (k : ℝ) + 1 / 2 := by push_cast; ring
  have hl : ((l + 1 : ℕ) : ℝ) - 1 / 2 = (l : ℝ) + 1 / 2 := by push_cast; ring
  rw [h1, h2, h3, hk, hl]

/-- Skew-symmetry of `hlEntry`: swapping `(j, l)` and `(i, k)` negates the entry. -/
lemma hlEntry_skew (k l : ℕ) (z_j z_i : ℂ) (r_i r_j : ℝ) :
    hlEntry (l + 1) (k + 1) z_i z_j r_j r_i = - hlEntry (k + 1) (l + 1) z_j z_i r_i r_j := by
  rw [hlEntry_succ_succ, hlEntry_succ_succ]
  have hchoose : Nat.choose (l + k) k = Nat.choose (k + l) l := by
    rw [add_comm l k]
    exact Nat.choose_symm_add
  have hsub : z_i - z_j = -(z_j - z_i) := by ring
  have hpow : (z_i - z_j) ^ (l + k + 1) = (-1 : ℂ) ^ (k + l + 1) * (z_j - z_i) ^ (k + l + 1) := by
    rw [hsub, add_comm l k, neg_eq_neg_one_mul, mul_pow]
  rw [hchoose, hpow, mul_comm (r_j ^ ((l : ℝ) + 1 / 2))]
  have hsign : (-1 : ℂ) ^ k / (-1 : ℂ) ^ (k + l + 1) = -((-1 : ℂ) ^ l) := by
    have hne : (-1 : ℂ) ^ (k + l + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    rw [div_eq_iff hne]
    calc
      (-1 : ℂ) ^ k = (-1 : ℂ) ^ k * 1 := (mul_one _).symm
      _ = (-1 : ℂ) ^ k * ((-1 : ℂ) ^ (l + 1) * (-1 : ℂ) ^ (l + 1)) := by
        rw [← pow_add, show l + 1 + (l + 1) = 2 * (l + 1) by omega, pow_mul]
        norm_num
      _ = -((-1 : ℂ) ^ l) * (-1 : ℂ) ^ (k + l + 1) := by
        rw [show k + l + 1 = k + (l + 1) by omega, pow_add (-1 : ℂ) k (l + 1),
          pow_succ (-1 : ℂ) l]
        ring
  calc
    (-1 : ℂ) ^ k * (Nat.choose (k + l) l : ℂ) *
        ((r_i ^ ((k : ℝ) + 1 / 2) * r_j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) /
        ((-1 : ℂ) ^ (k + l + 1) * (z_j - z_i) ^ (k + l + 1))
        = ((-1 : ℂ) ^ k / (-1 : ℂ) ^ (k + l + 1)) *
          ((Nat.choose (k + l) l : ℂ) *
            ((r_i ^ ((k : ℝ) + 1 / 2) * r_j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) /
            (z_j - z_i) ^ (k + l + 1)) := by
          rw [div_eq_mul_inv, mul_inv]
          ring
    _ = -((-1 : ℂ) ^ l) *
          ((Nat.choose (k + l) l : ℂ) *
            ((r_i ^ ((k : ℝ) + 1 / 2) * r_j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) /
            (z_j - z_i) ^ (k + l + 1)) := by rw [hsign]
    _ = -((-1 : ℂ) ^ l * (Nat.choose (k + l) l : ℂ) *
          ((r_i ^ ((k : ℝ) + 1 / 2) * r_j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) /
          (z_j - z_i) ^ (k + l + 1)) := by ring

/-- Exact norm-squared formula for `hlEntry (k + 1) (l + 1)`. -/
lemma hlEntry_norm_sq (k l : ℕ) (z_j z_i : ℂ) {r_i r_j : ℝ} (hr_i : 0 < r_i) (hr_j : 0 < r_j) :
    ‖hlEntry (k + 1) (l + 1) z_j z_i r_i r_j‖ ^ 2 =
      (r_i * r_j / dist z_j z_i ^ 2) * (r_i / dist z_j z_i) ^ (2 * k) *
      (((Nat.choose (k + l) l : ℝ) ^ 2) * (r_j / dist z_j z_i) ^ (2 * l)) := by
  rw [hlEntry_succ_succ]
  set d : ℝ := dist z_j z_i
  have hd : ‖z_j - z_i‖ = d := (dist_eq_norm z_j z_i).symm
  have hpos_prod : 0 ≤ r_i ^ ((k : ℝ) + 1 / 2) * r_j ^ ((l : ℝ) + 1 / 2) :=
    mul_nonneg (Real.rpow_nonneg hr_i.le _) (Real.rpow_nonneg hr_j.le _)
  have hnorm : ‖((-1 : ℂ) ^ l) * (Nat.choose (k + l) l : ℂ) *
      (((r_i ^ ((k : ℝ) + 1 / 2) * r_j ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ)) /
      (z_j - z_i) ^ (k + l + 1)‖ =
      (Nat.choose (k + l) l : ℝ) * (r_i ^ ((k : ℝ) + 1 / 2) * r_j ^ ((l : ℝ) + 1 / 2)) /
      d ^ (k + l + 1) := by
    simp only [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hpos_prod, hd]
  rw [hnorm]
  have hri_sq : (r_i ^ ((k : ℝ) + 1 / 2)) ^ 2 = r_i * r_i ^ (2 * k) := by
    rw [← Real.rpow_natCast (r_i ^ ((k : ℝ) + 1 / 2)) 2, ← Real.rpow_mul hr_i.le]
    have hexp : ((k : ℝ) + 1 / 2) * (2 : ℕ) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, pow_succ, mul_comm]
  have hrj_sq : (r_j ^ ((l : ℝ) + 1 / 2)) ^ 2 = r_j * r_j ^ (2 * l) := by
    rw [← Real.rpow_natCast (r_j ^ ((l : ℝ) + 1 / 2)) 2, ← Real.rpow_mul hr_j.le]
    have hexp : ((l : ℝ) + 1 / 2) * (2 : ℕ) = ((2 * l + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, pow_succ, mul_comm]
  have hd_sq : (d ^ (k + l + 1)) ^ 2 = d ^ 2 * d ^ (2 * k) * d ^ (2 * l) := by
    rw [← pow_mul, show (k + l + 1) * 2 = 2 + 2 * k + 2 * l by omega, pow_add, pow_add]
  rw [div_pow, mul_pow, mul_pow, hri_sq, hrj_sq, hd_sq, div_pow, div_pow]
  ring

/-- **Fundamental Hilbert–Schmidt block bound**:
for separated disks `r_i + r_j < dist z_j z_i`, the squared entries over `(k, l) : ℕ × ℕ`
are summable with explicit closed-form bound `r_i * r_j / ((d - r_j)^2 - r_i^2)`. -/
theorem hlEntry_sq_summable_and_le {z_j z_i : ℂ} {r_i r_j : ℝ}
    (hr_i : 0 < r_i) (hr_j : 0 < r_j) (hsep : r_i + r_j < dist z_j z_i) :
    Summable (fun kl : ℕ × ℕ => ‖hlEntry (kl.1 + 1) (kl.2 + 1) z_j z_i r_i r_j‖ ^ 2) ∧
    (∑' kl : ℕ × ℕ, ‖hlEntry (kl.1 + 1) (kl.2 + 1) z_j z_i r_i r_j‖ ^ 2) ≤
      r_i * r_j / ((dist z_j z_i - r_j) ^ 2 - r_i ^ 2) := by
  set d : ℝ := dist z_j z_i
  have hd_pos : 0 < d := by linarith
  set a : ℝ := r_i / d
  set b : ℝ := r_j / d
  have ha0 : 0 ≤ a := div_nonneg hr_i.le hd_pos.le
  have hb0 : 0 ≤ b := div_nonneg hr_j.le hd_pos.le
  have hab : a + b < 1 := by
    rw [show a + b = (r_i + r_j) / d by ring]
    exact (div_lt_one hd_pos).mpr hsep
  have hb1 : b < 1 := by linarith
  have h1mb_pos : 0 < 1 - b := by linarith
  set q : ℝ := (a / (1 - b)) ^ 2
  have hq0 : 0 ≤ q := sq_nonneg _
  have hq1 : q < 1 := by
    have hlt : a / (1 - b) < 1 := (div_lt_one h1mb_pos).mpr (by linarith)
    have hnn : 0 ≤ a / (1 - b) := div_nonneg ha0 h1mb_pos.le
    nlinarith
  set C : ℝ := r_i * r_j / (d ^ 2 * (1 - b) ^ 2)
  let g : ℕ → ℝ := fun k => C * q ^ k
  have hg_hasSum : HasSum g (C * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq1).mul_left C
  have hmain := summable_prod_nat_and_tsum_le
    (f := fun kl : ℕ × ℕ => ‖hlEntry (kl.1 + 1) (kl.2 + 1) z_j z_i r_i r_j‖ ^ 2)
    (g := g)
    (fun _ => sq_nonneg _)
    (fun k => by
      have hrow := (tsum_choose_sq_mul_pow_le (k := k + 1) (Nat.succ_pos k) hb0 hb1).1
      have heq : (fun l : ℕ => ‖hlEntry (k + 1) (l + 1) z_j z_i r_i r_j‖ ^ 2) =
          fun l => (r_i * r_j / d ^ 2 * a ^ (2 * k)) *
            (((Nat.choose (k + 1 + l - 1) l : ℝ) ^ 2) * b ^ (2 * l)) := by
        funext l
        rw [hlEntry_norm_sq k l z_j z_i hr_i hr_j, show k + 1 + l - 1 = k + l by omega]
      rw [heq]
      exact hrow.mul_left _)
    (fun k => by
      have hle := (tsum_choose_sq_mul_pow_le (k := k + 1) (Nat.succ_pos k) hb0 hb1).2
      have heq : (fun l : ℕ => ‖hlEntry (k + 1) (l + 1) z_j z_i r_i r_j‖ ^ 2) =
          fun l => (r_i * r_j / d ^ 2 * a ^ (2 * k)) *
            (((Nat.choose (k + 1 + l - 1) l : ℝ) ^ 2) * b ^ (2 * l)) := by
        funext l
        rw [hlEntry_norm_sq k l z_j z_i hr_i hr_j, show k + 1 + l - 1 = k + l by omega]
      rw [heq, tsum_mul_left]
      have hfac_nn : 0 ≤ r_i * r_j / d ^ 2 * a ^ (2 * k) := by positivity
      calc
        r_i * r_j / d ^ 2 * a ^ (2 * k) *
            ∑' l : ℕ, ((Nat.choose (k + 1 + l - 1) l : ℝ) ^ 2) * b ^ (2 * l)
            ≤ r_i * r_j / d ^ 2 * a ^ (2 * k) * (1 - b)⁻¹ ^ (2 * (k + 1)) :=
              mul_le_mul_of_nonneg_left hle hfac_nn
        _ = g k := by
          simp only [g, C, q, div_pow, ← pow_mul, mul_comm 2 k]
          rw [show 2 * (k + 1) = 2 + 2 * k by omega, pow_add, inv_pow, inv_pow,
            div_eq_mul_inv (r_i * r_j) (d ^ 2 * (1 - b) ^ 2), mul_inv]
          ring)
    hg_hasSum.summable
  refine ⟨hmain.1, ?_⟩
  calc
    ∑' kl : ℕ × ℕ, ‖hlEntry (kl.1 + 1) (kl.2 + 1) z_j z_i r_i r_j‖ ^ 2
        ≤ ∑' k : ℕ, g k := hmain.2
    _ = C * (1 - q)⁻¹ := hg_hasSum.tsum_eq
    _ = r_i * r_j / ((d - r_j) ^ 2 - r_i ^ 2) := by
      have hd_ne : d ≠ 0 := hd_pos.ne'
      have hdm_pos : 0 < d - r_j := by linarith
      have hden_pos : 0 < (d - r_j) ^ 2 - r_i ^ 2 := by nlinarith
      simp only [C, q, a, b]
      field_simp [hd_ne, hdm_pos.ne', hden_pos.ne']

/-- Cross-block Hardy–Laurent kernel entry on `DiskIdx n A × DiskIdx n A`. -/
def K_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    DiskIdx n A × DiskIdx n A → ℂ
  | ((j, l), (i, k)) =>
    if j.1 = i.1 then 0
    else hlEntry (k + 1) (l + 1) (D.center j.1) (D.center i.1) (D.radius i.1) (D.radius j.1)

/-- `K_entry` is complex skew-symmetric: `K_{(i, k), (j, l)} = -K_{(j, l), (i, k)}`. -/
lemma K_entry_skew {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (p q : DiskIdx n A) :
    K_entry D A (q, p) = - K_entry D A (p, q) := by
  rcases p with ⟨j, l⟩
  rcases q with ⟨i, k⟩
  simp only [K_entry]
  by_cases hji : j.1 = i.1
  · have hij : i.1 = j.1 := hji.symm
    simp only [hij, ↓reduceIte, neg_zero]
  · have hij : i.1 ≠ j.1 := Ne.symm hji
    simp only [hji, hij, ↓reduceIte]
    exact hlEntry_skew k l (D.center j.1) (D.center i.1) (D.radius i.1) (D.radius j.1)

/-- Equivalence splitting `DiskIdx n A × DiskIdx n A` into `(disk pair) × (mode pair)`. -/
private def diskIdxProdEquiv (n : ℕ) (A : Finset (Fin n)) :
    ({ j : Fin n // j ∈ A } × { i : Fin n // i ∈ A }) × (ℕ × ℕ) ≃
      DiskIdx n A × DiskIdx n A where
  toFun := fun ((j, i), (k, l)) => ((j, l), (i, k))
  invFun := fun ((j, l), (i, k)) => ((j, i), (k, l))
  left_inv := fun ((_, _), (_, _)) => rfl
  right_inv := fun ((_, _), (_, _)) => rfl

private lemma diskIdxProdEquiv_apply (n : ℕ) (A : Finset (Fin n))
    (j i : { j : Fin n // j ∈ A }) (k l : ℕ) :
    diskIdxProdEquiv n A ((j, i), (k, l)) = ((j, l), (i, k)) := rfl

/-- `K_entry D A` is Hilbert–Schmidt (square-summable over `DiskIdx n A × DiskIdx n A`). -/
theorem K_entry_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Summable (fun p : DiskIdx n A × DiskIdx n A => ‖K_entry D A p‖ ^ 2) := by
  rw [← (diskIdxProdEquiv n A).summable_iff]
  refine (summable_prod_of_fintype_nonneg (fun _ => sq_nonneg _) fun ji => ?_).1
  rcases ji with ⟨j, i⟩
  by_cases hji : j.1 = i.1
  · have hzero : (fun kl : ℕ × ℕ => ‖K_entry D A (diskIdxProdEquiv n A ((j, i), kl))‖ ^ 2) =
        fun _ => (0 : ℝ) := by
      funext kl
      simp [diskIdxProdEquiv, K_entry, hji]
    rw [hzero]
    exact summable_zero
  · have heq : (fun kl : ℕ × ℕ => ‖K_entry D A (diskIdxProdEquiv n A ((j, i), kl))‖ ^ 2) =
        fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center j.1) (D.center i.1)
          (D.radius i.1) (D.radius j.1)‖ ^ 2 := by
      funext kl
      simp [diskIdxProdEquiv, K_entry, hji]
    rw [heq]
    have hsep : D.radius i.1 + D.radius j.1 < dist (D.center j.1) (D.center i.1) := by
      rw [add_comm]
      exact D.disjoint j.1 i.1 hji
    exact (hlEntry_sq_summable_and_le (D.radius_pos i.1) (D.radius_pos j.1) hsep).1

/-- The concrete bounded Hilbert–Schmidt cross-block operator `K_op D A`. -/
def K_op {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    DiskHilbert n A →L[ℂ] DiskHilbert n A :=
  hsOp (K_entry D A) (K_entry_hs D A)

lemma K_op_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) (jl : DiskIdx n A) :
    K_op D A x jl = ∑' ik : DiskIdx n A, K_entry D A (jl, ik) * x ik :=
  hsOp_apply (K_entry D A) (K_entry_hs D A) x jl

lemma K_op_norm_le {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    ‖K_op D A‖ ≤ Real.sqrt (∑' p : DiskIdx n A × DiskIdx n A, ‖K_entry D A p‖ ^ 2) :=
  hsOp_norm_le (K_entry D A) (K_entry_hs D A)

lemma K_op_adjoint_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (x : DiskHilbert n A) (ik : DiskIdx n A) :
    (K_op D A).adjoint x ik = ∑' jl : DiskIdx n A, starRingEnd ℂ (K_entry D A (jl, ik)) * x jl :=
  hsOp_adjoint_apply (K_entry D A) (K_entry_hs D A) x ik

/-- The coercive positive-definite operator `B_op := 1 + K_op† K_op`. -/
def B_op {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    DiskHilbert n A →L[ℂ] DiskHilbert n A :=
  oneAddAdjointComp (K_op D A)

lemma B_op_def {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    B_op D A = ContinuousLinearMap.id ℂ (DiskHilbert n A) + (K_op D A).adjoint.comp (K_op D A) :=
  rfl

lemma B_op_re_inner {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (x : DiskHilbert n A) :
    (⟪B_op D A x, x⟫_ℂ).re = ‖x‖ ^ 2 + ‖K_op D A x‖ ^ 2 :=
  re_inner_oneAddAdjointComp (K_op D A) x

/-- Continuous `ℂ`-linear equivalence `B_equiv D A : DiskHilbert n A ≃L[ℂ] DiskHilbert n A`
with `(B_equiv D A) x = B_op D A x` and `‖(B_equiv D A).symm‖ ≤ 1`. -/
def B_equiv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    DiskHilbert n A ≃L[ℂ] DiskHilbert n A :=
  oneAddAdjointCompEquiv (K_op D A)

lemma B_equiv_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (x : DiskHilbert n A) :
    B_equiv D A x = B_op D A x :=
  oneAddAdjointCompEquiv_apply (K_op D A) x

lemma B_equiv_symm_norm_le {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    ‖((B_equiv D A).symm : DiskHilbert n A →L[ℂ] DiskHilbert n A)‖ ≤ 1 :=
  oneAddAdjointCompEquiv_symm_norm_le (K_op D A)

/-!
## Section 4: Szegő–Garabedian Kernels `H_hl`, `q_hl`, `Psi_hl`, and Empty/Single-Disk Values
-/

/-- Raw entry of the RHS vector `v_vec`: supported on mode `k = 0` with value `√(r_j)`. -/
def v_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (p : DiskIdx n A) : ℂ :=
  if p.2 = 0 then (Real.sqrt (D.radius p.1.1) : ℂ) else 0

lemma v_entry_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Memℓp (v_entry D A) 2 := by
  rw [lp2_memLp_iff]
  refine summable_of_ne_finset_zero (s := (Finset.univ : Finset { j : Fin n // j ∈ A }).image
      (fun j => (j, 0))) ?_
  intro p hp
  have hp2 : p.2 ≠ 0 := by
    intro h0
    apply hp
    exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl h0.symm⟩
  simp [v_entry, hp2]

/-- The RHS vector `v_vec D A ∈ DiskHilbert n A`. -/
def v_vec {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) : DiskHilbert n A :=
  ⟨v_entry D A, v_entry_memLp D A⟩

@[simp]
lemma v_vec_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (p : DiskIdx n A) :
    v_vec D A p = if p.2 = 0 then (Real.sqrt (D.radius p.1.1) : ℂ) else 0 := rfl

/-- The unique Szegő–Garabedian coefficient vector `u_vec := B⁻¹ v`. -/
def u_vec {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) : DiskHilbert n A :=
  (B_equiv D A).symm (v_vec D A)

lemma B_op_u_vec {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    B_op D A (u_vec D A) = v_vec D A :=
  (B_equiv D A).apply_symm_apply (v_vec D A)

/-- The Hilbert–Hardy–Laurent capacity functional `gamma_hl := ‖u‖² + ‖K u‖²`. -/
def gamma_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) : ℝ :=
  ‖u_vec D A‖ ^ 2 + ‖K_op D A (u_vec D A)‖ ^ 2

lemma gamma_hl_nonneg {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    0 ≤ gamma_hl D A :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

lemma inner_v_vec_u_vec {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    ⟪v_vec D A, u_vec D A⟫_ℂ = (gamma_hl D A : ℂ) := by
  rw [← B_op_u_vec D A, B_op, inner_oneAddAdjointComp, gamma_hl]

lemma inner_u_vec_v_vec {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    ⟪u_vec D A, v_vec D A⟫_ℂ = (gamma_hl D A : ℂ) := by
  rw [← inner_conj_symm, inner_v_vec_u_vec, Complex.conj_ofReal]

lemma gamma_hl_eq_re_inner {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    gamma_hl D A = (⟪u_vec D A, v_vec D A⟫_ℂ).re := by
  rw [inner_u_vec_v_vec, Complex.ofReal_re]

lemma sum_sqrt_radius_mul_u_vec {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    (∑ j : { j : Fin n // j ∈ A }, (Real.sqrt (D.radius j.1) : ℂ) * u_vec D A (j, 0)) =
      (gamma_hl D A : ℂ) := by
  rw [← inner_v_vec_u_vec D A, lp2_inner_eq_tsum]
  have hsupp : (∑' p : DiskIdx n A, starRingEnd ℂ (v_vec D A p) * u_vec D A p) =
      ∑ p ∈ (Finset.univ : Finset { j : Fin n // j ∈ A }).image (fun j => (j, 0)),
        starRingEnd ℂ (v_vec D A p) * u_vec D A p := by
    refine tsum_eq_sum fun p hp => ?_
    have hp2 : p.2 ≠ 0 := by
      intro h0
      apply hp
      exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl h0.symm⟩
    simp [v_vec_apply, hp2]
  rw [hsupp, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1)]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [v_vec_apply]

/-- Raw Hardy–Laurent evaluation entry `φ_{j, k}(z) = r_j^{k + 1/2} / (z - z_j)^{k + 1}`. -/
def phi_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z : ℂ) (p : DiskIdx n A) : ℂ :=
  ((D.radius p.1.1 ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) / (z - D.center p.1.1) ^ (p.2 + 1)

lemma phi_entry_norm_sq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z : ℂ)
    (j : { j : Fin n // j ∈ A }) (k : ℕ) :
    ‖phi_entry D A z (j, k)‖ ^ 2 =
      (D.radius j.1 / dist z (D.center j.1) ^ 2) * ((D.radius j.1 / dist z (D.center j.1)) ^ 2) ^ k := by
  have hr : 0 < D.radius j.1 := D.radius_pos j.1
  have hrp : 0 ≤ D.radius j.1 ^ ((k : ℝ) + 1 / 2) := Real.rpow_nonneg hr.le _
  have hd : ‖z - D.center j.1‖ = dist z (D.center j.1) := (dist_eq_norm z (D.center j.1)).symm
  have hnorm : ‖phi_entry D A z (j, k)‖ =
      D.radius j.1 ^ ((k : ℝ) + 1 / 2) / dist z (D.center j.1) ^ (k + 1) := by
    simp only [phi_entry, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hrp, hd]
  rw [hnorm, div_pow]
  have hnum : (D.radius j.1 ^ ((k : ℝ) + 1 / 2)) ^ 2 = D.radius j.1 * (D.radius j.1 ^ 2) ^ k := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hr.le]
    have hexp : ((k : ℝ) + 1 / 2) * (2 : ℕ) = ((2 * k + 1 : ℕ) : ℝ) := by push_cast; ring
    rw [hexp, Real.rpow_natCast, pow_succ, mul_comm, pow_mul]
  have hden : (dist z (D.center j.1) ^ (k + 1)) ^ 2 =
      dist z (D.center j.1) ^ 2 * (dist z (D.center j.1) ^ 2) ^ k := by
    rw [← pow_mul, show (k + 1) * 2 = 2 + 2 * k by omega, pow_add, pow_mul]
  rw [hnum, hden, div_pow, div_pow]
  ring

lemma phi_entry_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z : ℂ)
    (hz : z ∉ D.unionSet A) :
    Memℓp (phi_entry D A z) 2 := by
  rw [lp2_memLp_iff]
  refine (summable_prod_of_fintype_nonneg (fun _ => sq_nonneg _) fun j => ?_).1
  have hgt : D.radius j.1 < dist z (D.center j.1) := by
    by_contra hle
    push Not at hle
    exact hz (Set.mem_biUnion j.2 (mem_closedBall.mpr hle))
  have hd_pos : 0 < dist z (D.center j.1) := lt_trans (D.radius_pos j.1) hgt
  have hq0 : 0 ≤ (D.radius j.1 / dist z (D.center j.1)) ^ 2 := sq_nonneg _
  have hq1 : (D.radius j.1 / dist z (D.center j.1)) ^ 2 < 1 := by
    have h1 : D.radius j.1 / dist z (D.center j.1) < 1 := (div_lt_one hd_pos).mpr hgt
    have h0 : 0 ≤ D.radius j.1 / dist z (D.center j.1) := div_nonneg (D.radius_pos j.1).le hd_pos.le
    nlinarith
  have heq : (fun k : ℕ => ‖phi_entry D A z (j, k)‖ ^ 2) =
      fun k => (D.radius j.1 / dist z (D.center j.1) ^ 2) *
        ((D.radius j.1 / dist z (D.center j.1)) ^ 2) ^ k :=
    funext (phi_entry_norm_sq D A z j)
  rw [heq]
  exact (summable_geometric_of_lt_one hq0 hq1).mul_left _

/-- The evaluation vector `phi_vec D A z hz ∈ DiskHilbert n A` for `z ∉ D.unionSet A`. -/
def phi_vec {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z : ℂ)
    (hz : z ∉ D.unionSet A) : DiskHilbert n A :=
  ⟨phi_entry D A z, phi_entry_memLp D A z hz⟩

@[simp]
lemma phi_vec_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z : ℂ)
    (hz : z ∉ D.unionSet A) (p : DiskIdx n A) :
    phi_vec D A z hz p = phi_entry D A z p := rfl

/-- The Szegő–Garabedian kernel `H_hl(z) = ∑' p, φ_p(z) * u_p`. -/
def H_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z : ℂ) : ℂ :=
  ∑' p : DiskIdx n A, phi_entry D A z p * u_vec D A p

/-- The Garabedian dual kernel `q_hl(z) = 1 + ∑' p, φ_p(z) * conj((K u)_p)`. -/
def q_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z : ℂ) : ℂ :=
  1 + ∑' p : DiskIdx n A, phi_entry D A z p * starRingEnd ℂ (K_op D A (u_vec D A) p)

/-- The Szegő–Garabedian interior defect `Ψ_hl(w) = |q_hl(w)|² - |H_hl(w)|²`. -/
def Psi_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) : ℝ :=
  ‖q_hl D A w‖ ^ 2 - ‖H_hl D A w‖ ^ 2

lemma H_hl_eq_inner {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z : ℂ)
    (hz : z ∉ D.unionSet A) :
    H_hl D A z = ⟪lp2Conj (phi_vec D A z hz), u_vec D A⟫_ℂ := by
  rw [lp2_inner_conj_left]
  rfl

lemma q_hl_eq_inner {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z : ℂ)
    (hz : z ∉ D.unionSet A) :
    q_hl D A z = 1 + ⟪lp2Conj (phi_vec D A z hz), lp2Conj (K_op D A (u_vec D A))⟫_ℂ := by
  rw [lp2_inner_conj_left]
  rfl

/-- Empty-set capacity value: `gamma_hl D ∅ = 0`. -/
theorem gamma_hl_empty {n : ℕ} (D : DiskFamily n) :
    gamma_hl D ∅ = 0 := by
  have hempty : IsEmpty (DiskIdx n ∅) := ⟨fun p => Finset.notMem_empty p.1.1 p.1.2⟩
  rw [gamma_hl, lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum, tsum_empty, tsum_empty, add_zero]

/-- Empty-set defect value: `Psi_hl D ∅ w = 1`. -/
theorem Psi_hl_empty {n : ℕ} (D : DiskFamily n) (w : ℂ) :
    Psi_hl D ∅ w = 1 := by
  have hempty : IsEmpty (DiskIdx n ∅) := ⟨fun p => Finset.notMem_empty p.1.1 p.1.2⟩
  simp [Psi_hl, H_hl, q_hl, tsum_empty]

lemma K_op_singleton {n : ℕ} (D : DiskFamily n) (j : Fin n) :
    K_op D {j} = 0 := by
  apply ContinuousLinearMap.ext
  intro x
  ext p
  rw [K_op_apply]
  have h0 : ∀ ik : DiskIdx n {j}, K_entry D {j} (p, ik) * x ik = 0 := by
    intro ik
    have hp : p.1.1 = j := Finset.mem_singleton.mp p.1.2
    have hik : ik.1.1 = j := Finset.mem_singleton.mp ik.1.2
    simp [K_entry, hp, hik]
  simp [h0]

lemma u_vec_singleton {n : ℕ} (D : DiskFamily n) (j : Fin n) :
    u_vec D {j} = v_vec D {j} := by
  have hB : B_op D {j} = ContinuousLinearMap.id ℂ (DiskHilbert n {j}) := by
    rw [B_op_def, K_op_singleton]
    ext x p
    simp
  have h := B_op_u_vec D {j}
  rw [hB, ContinuousLinearMap.id_apply] at h
  exact h

/-- Single-disk capacity value: `gamma_hl D {j} = D.radius j`. -/
theorem gamma_hl_single_disk {n : ℕ} (D : DiskFamily n) (j : Fin n) :
    gamma_hl D {j} = D.radius j := by
  rw [gamma_hl, K_op_singleton, zero_apply, norm_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero,
    u_vec_singleton, lp2_norm_sq_eq_tsum]
  let p₀ : DiskIdx n {j} := (⟨j, Finset.mem_singleton_self j⟩, 0)
  have hsingle : (∑' p : DiskIdx n {j}, ‖v_vec D {j} p‖ ^ 2) = ‖v_vec D {j} p₀‖ ^ 2 := by
    refine tsum_eq_single p₀ ?_
    intro p hp
    have hp2 : p.2 ≠ 0 := by
      intro h0
      apply hp
      exact Prod.ext (Subtype.ext (Finset.mem_singleton.mp p.1.2)) h0
    simp [v_vec_apply, hp2]
  rw [hsingle, v_vec_apply]
  simp only [p₀, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.sq_sqrt (D.radius_pos j).le]

/-- Single-disk defect value: for `w ∉ D.disk j`, `Psi_hl D {j} w = 1 - (r_j / dist w z_j)²`. -/
theorem Psi_hl_single_disk {n : ℕ} (D : DiskFamily n) (j : Fin n) {w : ℂ}
    (_hw : w ∉ D.disk j) :
    Psi_hl D {j} w = 1 - (D.radius j / dist w (D.center j)) ^ 2 := by
  have hq : q_hl D {j} w = 1 := by
    simp [q_hl, K_op_singleton]
  have hH : H_hl D {j} w = (D.radius j : ℂ) / (w - D.center j) := by
    rw [H_hl, u_vec_singleton]
    let p₀ : DiskIdx n {j} := (⟨j, Finset.mem_singleton_self j⟩, 0)
    have hsingle : (∑' p : DiskIdx n {j}, phi_entry D {j} w p * v_vec D {j} p) =
        phi_entry D {j} w p₀ * v_vec D {j} p₀ := by
      refine tsum_eq_single p₀ ?_
      intro p hp
      have hp2 : p.2 ≠ 0 := by
        intro h0
        apply hp
        exact Prod.ext (Subtype.ext (Finset.mem_singleton.mp p.1.2)) h0
      simp [v_vec_apply, hp2]
    rw [hsingle, phi_entry, v_vec_apply]
    simp only [p₀, Nat.cast_zero, zero_add, pow_one, ↓reduceIte]
    have hsqrt : D.radius j ^ (1 / 2 : ℝ) * Real.sqrt (D.radius j) = D.radius j := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add (D.radius_pos j)]
      norm_num
    calc
      ((D.radius j ^ (1 / 2 : ℝ) : ℝ) : ℂ) / (w - D.center j) * (Real.sqrt (D.radius j) : ℂ)
          = ((D.radius j ^ (1 / 2 : ℝ) * Real.sqrt (D.radius j) : ℝ) : ℂ) / (w - D.center j) := by
            rw [Complex.ofReal_mul]; ring
      _ = (D.radius j : ℂ) / (w - D.center j) := by rw [hsqrt]
  rw [Psi_hl, hq, hH]
  have hr : 0 ≤ D.radius j := (D.radius_pos j).le
  simp only [norm_one, one_pow, norm_div, Complex.norm_real, Real.norm_of_nonneg hr,
    ← dist_eq_norm]

/-!
## Section 5: `D_λ`-Scaling, Exponential Mode Decay, Holomorphicity on `Ω_λ`, and Asymptotics at `∞`
-/

/-- Adjoint–conjugate symmetry of `K_op`: `K† w = - conj (K (conj w))`, coming from `K^T = -K`. -/
lemma K_op_adjoint_eq_neg_conj {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (w : DiskHilbert n A) :
    (K_op D A).adjoint w = - lp2Conj (K_op D A (lp2Conj w)) := by
  ext p
  rw [K_op_adjoint_apply, lp.coeFn_neg, Pi.neg_apply, lp2Conj_apply, K_op_apply]
  have hconj : starRingEnd ℂ (∑' q : DiskIdx n A, K_entry D A (p, q) * (lp2Conj w) q) =
      ∑' q : DiskIdx n A, starRingEnd ℂ (K_entry D A (p, q) * (lp2Conj w) q) :=
    Complex.conjCLE.map_tsum
  rw [hconj, ← tsum_neg]
  refine tsum_congr fun q => ?_
  rw [K_entry_skew D A p q]
  simp only [lp2Conj_apply, map_neg, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply,
    neg_mul]

/-- Fundamental boundary equation in conjugate form: `K (conj (K u)) = conj u - conj v`. -/
lemma K_op_conj_Ku {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    K_op D A (lp2Conj (K_op D A (u_vec D A))) = lp2Conj (u_vec D A) - lp2Conj (v_vec D A) := by
  have hB : u_vec D A + (K_op D A).adjoint (K_op D A (u_vec D A)) = v_vec D A := by
    simpa [B_op_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] using
      B_op_u_vec D A
  rw [K_op_adjoint_eq_neg_conj] at hB
  ext p
  have hp := congr_arg (fun x : DiskHilbert n A => starRingEnd ℂ (x p)) hB
  simp only [lp.coeFn_add, lp.coeFn_neg, lp.coeFn_sub, Pi.add_apply, Pi.neg_apply, Pi.sub_apply,
    lp2Conj_apply, map_add, map_neg, RingHomCompTriple.comp_apply, RingHom.id_apply] at hp ⊢
  linear_combination -hp

/-- Existence of a strict scaling factor `λ > 1` keeping all scaled disks pairwise disjoint. -/
lemma exists_scaling_factor {n : ℕ} (D : DiskFamily n) :
    ∃ lam : ℝ, 1 < lam ∧
      ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  by_cases hne : S.Nonempty
  · let f : Fin n × Fin n → ℝ := fun p =>
      dist (D.center p.1) (D.center p.2) / (D.radius p.1 + D.radius p.2)
    let m : ℝ := S.inf' hne f
    have hm_gt : 1 < m := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
      have hpos : 0 < D.radius p.1 + D.radius p.2 := add_pos (D.radius_pos p.1) (D.radius_pos p.2)
      exact (one_lt_div hpos).mpr (D.disjoint p.1 p.2 hp_ne)
    refine ⟨(1 + m) / 2, by linarith, fun i j hij => ?_⟩
    have hmem : (i, j) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
    have hle : m ≤ f (i, j) := Finset.inf'_le f hmem
    have hlt : (1 + m) / 2 < f (i, j) := by linarith
    have hpos : 0 < D.radius i + D.radius j := add_pos (D.radius_pos i) (D.radius_pos j)
    exact (lt_div_iff₀ hpos).mp hlt
  · refine ⟨2, by norm_num, fun i j hij => ?_⟩
    exfalso
    exact hne ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩

/-- Enlarged open domain `Ω_λ = ⋂ j ∈ A, { z | r_j / λ < dist z z_j }` containing `Ω_A ∪ ∂E_A`. -/
def scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (lam : ℝ) : Set ℂ :=
  ⋂ j ∈ A, { z : ℂ | D.radius j / lam < dist z (D.center j) }

lemma isOpen_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (lam : ℝ) :
    IsOpen (scaledDomain D A lam) := by
  refine isOpen_biInter_finset fun j _ => ?_
  exact isOpen_lt continuous_const (continuous_id.dist continuous_const)

lemma compl_unionSet_subset_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 1 < lam) :
    (D.unionSet A)ᶜ ⊆ scaledDomain D A lam := by
  intro z hz
  simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq]
  intro j hj
  have hgt : D.radius j < dist z (D.center j) := by
    by_contra hle
    push Not at hle
    exact hz (Set.mem_biUnion hj (mem_closedBall.mpr hle))
  have hdiv : D.radius j / lam < D.radius j :=
    div_lt_self (D.radius_pos j) hlam
  linarith

lemma radialPoint_mem_scaledDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 1 < lam) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    radialPoint D j θ 0 ∈ scaledDomain D A lam := by
  simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq]
  intro i hi
  have hrad_dist : dist (radialPoint D j θ 0) (D.center j) = D.radius j := by
    rw [dist_eq_norm, radialPoint, add_zero, add_sub_cancel_left, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (D.radius_pos j).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  by_cases hij : i = j
  · subst hij
    rw [hrad_dist]
    exact div_lt_self (D.radius_pos i) hlam
  · have htri : dist (D.center i) (D.center j) ≤
        dist (D.center i) (radialPoint D j θ 0) + dist (radialPoint D j θ 0) (D.center j) :=
      dist_triangle _ _ _
    have hsep := D.disjoint i j hij
    have hgt : D.radius i < dist (radialPoint D j θ 0) (D.center i) := by
      rw [dist_comm (D.center i) (radialPoint D j θ 0)] at htri
      linarith
    have hdiv : D.radius i / lam < D.radius i := div_lt_self (D.radius_pos i) hlam
    linarith

/-- Row-scaled kernel `M_{(j, l), (i, k)} = λ^{l + 1/2} K_{(j, l), (i, k)}`. -/
private def M_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (lam : ℝ) :
    DiskIdx n A × DiskIdx n A → ℂ
  | ((j, l), (i, k)) => ((lam ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) * K_entry D A ((j, l), (i, k))

private lemma M_entry_eq_hlEntry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 0 < lam) (j i : { j : Fin n // j ∈ A }) (hij : j.1 ≠ i.1) (k l : ℕ) :
    M_entry D A lam ((j, l), (i, k)) =
      hlEntry (k + 1) (l + 1) (D.center j.1) (D.center i.1) (D.radius i.1) (lam * D.radius j.1) := by
  simp only [M_entry, K_entry, hij, ↓reduceIte, hlEntry_succ_succ]
  rw [Real.mul_rpow hlam.le (D.radius_pos j.1).le]
  simp only [Complex.ofReal_mul]
  ring

private lemma M_entry_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    Summable (fun p : DiskIdx n A × DiskIdx n A => ‖M_entry D A lam p‖ ^ 2) := by
  have hlam0 : 0 < lam := by linarith
  rw [← (diskIdxProdEquiv n A).summable_iff]
  refine (summable_prod_of_fintype_nonneg (fun _ => sq_nonneg _) fun ji => ?_).1
  rcases ji with ⟨j, i⟩
  by_cases hji : j.1 = i.1
  · have hzero : (fun kl : ℕ × ℕ => ‖M_entry D A lam (diskIdxProdEquiv n A ((j, i), kl))‖ ^ 2) =
        fun _ => (0 : ℝ) := by
      funext kl
      simp [diskIdxProdEquiv, M_entry, K_entry, hji]
    rw [hzero]
    exact summable_zero
  · have heq : (fun kl : ℕ × ℕ => ‖M_entry D A lam (diskIdxProdEquiv n A ((j, i), kl))‖ ^ 2) =
        fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center j.1) (D.center i.1)
          (D.radius i.1) (lam * D.radius j.1)‖ ^ 2 := by
      funext kl
      change ‖M_entry D A lam ((j, kl.2), (i, kl.1))‖ ^ 2 = _
      rw [M_entry_eq_hlEntry D A hlam0 j i hji kl.1 kl.2]
    rw [heq]
    have hsep : D.radius i.1 + lam * D.radius j.1 < dist (D.center j.1) (D.center i.1) := by
      have h1 := hlam_sep j.1 i.1 hji
      have h2 : D.radius i.1 < lam * D.radius i.1 := by nlinarith [D.radius_pos i.1]
      linarith
    exact (hlEntry_sq_summable_and_le (D.radius_pos i.1) (mul_pos hlam0 (D.radius_pos j.1)) hsep).1

/-- Exponential decay of `K_op D A x` for ANY `x : DiskHilbert n A` (single-step HS smoothing!). -/
lemma K_op_scaled_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (x : DiskHilbert n A) :
    Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * K_op D A x p) 2 := by
  let Mop := hsOp (M_entry D A lam) (M_entry_hs D A hlam1 hlam_sep)
  have heq : (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * K_op D A x p) =
      fun p => Mop x p := by
    funext ⟨j, l⟩
    rw [K_op_apply, hsOp_apply, ← tsum_mul_left]
    refine tsum_congr fun ik => ?_
    simp only [M_entry]
    ring
  rw [heq]
  exact (Mop x).2

/-- Exponential decay of `u_vec D A` (via `u = v + conj (K (conj (K u)))`). -/
lemma u_vec_scaled_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * u_vec D A p) 2 := by
  let w : DiskHilbert n A := K_op D A (u_vec D A)
  have hKw : Memℓp (fun p : DiskIdx n A =>
      ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * K_op D A (lp2Conj w) p) 2 :=
    K_op_scaled_memLp D A hlam1 hlam_sep (lp2Conj w)
  let x1 : DiskHilbert n A := ((lam ^ (1 / 2 : ℝ) : ℝ) : ℂ) • v_vec D A
  let x2 : DiskHilbert n A := lp2Conj ⟨_, hKw⟩
  have heq : (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * u_vec D A p) =
      fun p => (x1 + x2) p := by
    funext p
    have hu : u_vec D A p = v_vec D A p + starRingEnd ℂ (K_op D A (lp2Conj w) p) := by
      have h := congr_arg (fun y : DiskHilbert n A => starRingEnd ℂ (y p)) (K_op_conj_Ku D A)
      simp only [lp.coeFn_sub, Pi.sub_apply, lp2Conj_apply, map_sub,
        RingHomCompTriple.comp_apply, RingHom.id_apply] at h
      linear_combination -h
    rw [hu, lp.coeFn_add, Pi.add_apply]
    simp only [x1, x2, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, lp2Conj_apply, map_mul,
      Complex.conj_ofReal]
    by_cases hp2 : p.2 = 0
    · simp only [hp2, Nat.cast_zero, zero_add]
      ring
    · simp only [v_vec_apply, hp2, ↓reduceIte, mul_zero, zero_add]
  rw [heq]
  exact (x1 + x2).2

/-- Exponential decay of `lp2Conj (K_op D A (u_vec D A))`. -/
lemma conj_Ku_scaled_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    Memℓp (fun p : DiskIdx n A =>
      ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * starRingEnd ℂ (K_op D A (u_vec D A) p)) 2 := by
  have h := K_op_scaled_memLp D A hlam1 hlam_sep (u_vec D A)
  rw [lp2_memLp_iff] at h ⊢
  refine h.congr fun p => ?_
  simp only [norm_mul, RCLike.norm_conj]

/-- Any sequence with `λ^{k+1/2} c_{j, k} ∈ ℓ²` obeys a uniform pointwise exponential decay bound. -/
private lemma exp_decay_norm_le {n : ℕ} {A : Finset (Fin n)} {lam : ℝ} (hlam : 1 < lam)
    {c : DiskIdx n A → ℂ}
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : DiskIdx n A, ‖c p‖ ≤ C * lam ^ (-((p.2 : ℝ) + 1 / 2)) := by
  let x : DiskHilbert n A := ⟨_, hc⟩
  refine ⟨‖x‖, norm_nonneg x, fun p => ?_⟩
  have hlam_pos : 0 < lam := by linarith
  have hpow_pos : 0 < lam ^ ((p.2 : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hlam_pos _
  have hle : ‖x p‖ ≤ ‖x‖ := lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) x p
  have hxp : ‖x p‖ = lam ^ ((p.2 : ℝ) + 1 / 2) * ‖c p‖ := by
    change ‖((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p‖ = _
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow_pos.le]
  rw [hxp] at hle
  rw [Real.rpow_neg hlam_pos.le]
  calc
    ‖c p‖ = (lam ^ ((p.2 : ℝ) + 1 / 2) * ‖c p‖) * (lam ^ ((p.2 : ℝ) + 1 / 2))⁻¹ := by
      field_simp [hpow_pos.ne']
    _ ≤ ‖x‖ * (lam ^ ((p.2 : ℝ) + 1 / 2))⁻¹ :=
      mul_le_mul_of_nonneg_right hle (inv_nonneg.mpr hpow_pos.le)

/-- Exponentially decaying sequences are fiberwise `ℓ¹`-summable. -/
private lemma exp_decay_fiber_l1 {n : ℕ} {A : Finset (Fin n)} {lam : ℝ} (hlam : 1 < lam)
    {c : DiskIdx n A → ℂ}
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2)
    (j : { j : Fin n // j ∈ A }) :
    Summable (fun k : ℕ => ‖c (j, k)‖) := by
  obtain ⟨C, hC0, hC⟩ := exp_decay_norm_le hlam hc
  have hlam_pos : 0 < lam := by linarith
  have hinv0 : 0 ≤ lam⁻¹ := inv_nonneg.mpr hlam_pos.le
  have hinv1 : lam⁻¹ < 1 := inv_lt_one_of_one_lt₀ hlam
  have hdom : Summable (fun k : ℕ => (C * lam ^ (-(1 / 2 : ℝ))) * (lam⁻¹) ^ k) :=
    (summable_geometric_of_lt_one hinv0 hinv1).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_) hdom
  calc
    ‖c (j, k)‖ ≤ C * lam ^ (-((k : ℝ) + 1 / 2)) := hC (j, k)
    _ = (C * lam ^ (-(1 / 2 : ℝ))) * (lam⁻¹) ^ k := by
      have hpow_k : lam ^ (-(k : ℝ)) = (lam⁻¹) ^ k := by
        rw [Real.rpow_neg hlam_pos.le (k : ℝ), Real.rpow_natCast, inv_pow]
      rw [show -((k : ℝ) + 1 / 2) = -(1 / 2 : ℝ) + (-(k : ℝ)) by ring,
        Real.rpow_add hlam_pos, hpow_k]
      ring

/-- Holomorphicity on `Ω_λ` for any Laurent series `z ↦ ∑' p, φ_p(z) * c_p` with exponentially decaying `c`. -/
private lemma laurent_series_differentiableOn_scaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 1 < lam) {c : DiskIdx n A → ℂ}
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2) :
    DifferentiableOn ℂ (fun z : ℂ => ∑' p : DiskIdx n A, phi_entry D A z p * c p)
      (scaledDomain D A lam) := by
  obtain ⟨C, hC0, hC⟩ := exp_decay_norm_le hlam hc
  have hlam_pos : 0 < lam := by linarith
  have hopen : IsOpen (scaledDomain D A lam) := isOpen_scaledDomain D A lam
  have hloc : SummableLocallyUniformlyOn
      (fun p : DiskIdx n A => fun z : ℂ => phi_entry D A z p * c p)
      (scaledDomain D A lam) := by
    refine SummableLocallyUniformlyOn_of_locally_bounded hopen fun K hK hKc => ?_
    by_cases hKne : K.Nonempty
    · have hmin : ∀ j : { j : Fin n // j ∈ A },
          ∃ m : ℝ, D.radius j.1 / lam < m ∧ ∀ z ∈ K, m ≤ dist z (D.center j.1) := by
        intro j
        obtain ⟨z₀, hz₀K, hz₀min⟩ := hKc.exists_isMinOn hKne
          (continuous_id.dist continuous_const).continuousOn
        have hz₀_mem : z₀ ∈ scaledDomain D A lam := hK hz₀K
        simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz₀_mem
        exact ⟨dist z₀ (D.center j.1), hz₀_mem j.1 j.2, fun z hz => hz₀min hz⟩
      choose m hm_gt hm_le using hmin
      let u : DiskIdx n A → ℝ := fun p =>
        (C * (D.radius p.1.1 / lam) ^ (1 / 2 : ℝ) / m p.1) *
          ((D.radius p.1.1 / lam) / m p.1) ^ p.2
      refine ⟨u, ?_, fun p z hz => ?_⟩
      · refine (summable_prod_of_fintype_nonneg (f := u) (fun p => ?_) fun j => ?_).1
        · dsimp only [u]
          have hrl_pos : 0 < D.radius p.1.1 / lam := div_pos (D.radius_pos p.1.1) hlam_pos
          have hm_pos : 0 < m p.1 := lt_trans hrl_pos (hm_gt p.1)
          exact mul_nonneg (div_nonneg (mul_nonneg hC0 (Real.rpow_nonneg hrl_pos.le _)) hm_pos.le)
            (pow_nonneg (div_nonneg hrl_pos.le hm_pos.le) _)
        · dsimp only [u]
          have hrl_pos : 0 < D.radius j.1 / lam := div_pos (D.radius_pos j.1) hlam_pos
          have hm_pos : 0 < m j := lt_trans hrl_pos (hm_gt j)
          have hq0 : 0 ≤ (D.radius j.1 / lam) / m j := div_nonneg hrl_pos.le hm_pos.le
          have hq1 : (D.radius j.1 / lam) / m j < 1 := (div_lt_one hm_pos).mpr (hm_gt j)
          exact (summable_geometric_of_lt_one hq0 hq1).mul_left
            (C * (D.radius j.1 / lam) ^ (1 / 2 : ℝ) / m j)
      · rcases p with ⟨j, k⟩
        have hr_pos : 0 < D.radius j.1 := D.radius_pos j.1
        have hrl_pos : 0 < D.radius j.1 / lam := div_pos hr_pos hlam_pos
        have hm_pos : 0 < m j := lt_trans hrl_pos (hm_gt j)
        have hdist_ge : m j ≤ dist z (D.center j.1) := hm_le j z hz
        have hrp_nn : 0 ≤ D.radius j.1 ^ ((k : ℝ) + 1 / 2) := Real.rpow_nonneg hr_pos.le _
        have hphi_norm : ‖phi_entry D A z (j, k)‖ =
            D.radius j.1 ^ ((k : ℝ) + 1 / 2) / dist z (D.center j.1) ^ (k + 1) := by
          simp only [phi_entry, norm_div, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hrp_nn, ← dist_eq_norm]
        have hphi_le : ‖phi_entry D A z (j, k)‖ ≤
            D.radius j.1 ^ ((k : ℝ) + 1 / 2) / m j ^ (k + 1) := by
          rw [hphi_norm]
          exact div_le_div_of_nonneg_left hrp_nn (pow_pos hm_pos _)
            (pow_le_pow_left₀ hm_pos.le hdist_ge _)
        calc
          ‖phi_entry D A z (j, k) * c (j, k)‖
              = ‖phi_entry D A z (j, k)‖ * ‖c (j, k)‖ := norm_mul _ _
          _ ≤ (D.radius j.1 ^ ((k : ℝ) + 1 / 2) / m j ^ (k + 1)) *
                (C * lam ^ (-((k : ℝ) + 1 / 2))) :=
              mul_le_mul hphi_le (hC (j, k)) (norm_nonneg _) (div_nonneg hrp_nn (pow_nonneg hm_pos.le _))
          _ = u (j, k) := by
            have hdiv_rpow : D.radius j.1 ^ ((k : ℝ) + 1 / 2) * lam ^ (-((k : ℝ) + 1 / 2)) =
                (D.radius j.1 / lam) ^ (1 / 2 : ℝ) * (D.radius j.1 / lam) ^ k := by
              rw [Real.rpow_neg hlam_pos.le, ← div_eq_mul_inv,
                ← Real.div_rpow hr_pos.le hlam_pos.le, add_comm (k : ℝ) (1 / 2 : ℝ),
                Real.rpow_add hrl_pos, Real.rpow_natCast]
            dsimp only [u]
            rw [pow_succ, div_pow]
            calc
              D.radius j.1 ^ ((k : ℝ) + 1 / 2) / (m j ^ k * m j) *
                  (C * lam ^ (-((k : ℝ) + 1 / 2)))
                  = C * (D.radius j.1 ^ ((k : ℝ) + 1 / 2) * lam ^ (-((k : ℝ) + 1 / 2))) /
                      (m j ^ k * m j) := by ring
              _ = C * ((D.radius j.1 / lam) ^ (1 / 2 : ℝ) * (D.radius j.1 / lam) ^ k) /
                      (m j ^ k * m j) := by rw [hdiv_rpow]
              _ = C * (D.radius j.1 / lam) ^ (1 / 2 : ℝ) / m j *
                    ((D.radius j.1 / lam) ^ k / m j ^ k) := by ring
    · rw [Set.not_nonempty_iff_eq_empty] at hKne
      subst hKne
      exact ⟨fun _ => 0, summable_zero, fun _ _ hx => hx.elim⟩
  refine hloc.differentiableOn hopen fun p z hz => ?_
  have hne : z - D.center p.1.1 ≠ 0 := by
    simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
    have hgt : 0 < dist z (D.center p.1.1) :=
      lt_trans (div_pos (D.radius_pos p.1.1) hlam_pos) (hz p.1.1 p.1.2)
    exact sub_ne_zero.mpr (dist_pos.mp hgt)
  refine DifferentiableAt.mul ?_ (differentiableAt_const _)
  exact (differentiableAt_const _).div
    ((differentiableAt_id.sub (differentiableAt_const _)).pow _) (pow_ne_zero _ hne)

/-- Asymptotic limit at `∞`: `z * ∑' p, φ_p(z) * c_p → ∑ j ∈ A, √(r_j) * c_{j, 0}`. -/
private lemma laurent_series_tendsto_infty {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam : 1 < lam) {c : DiskIdx n A → ℂ}
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2) :
    Tendsto (fun z : ℂ => z * ∑' p : DiskIdx n A, phi_entry D A z p * c p) (cocompact ℂ)
      (𝓝 (∑ j : { j : Fin n // j ∈ A }, (Real.sqrt (D.radius j.1) : ℂ) * c (j, 0))) := by
  obtain ⟨C, hC0, hC⟩ := exp_decay_norm_le hlam hc
  have hlam_pos : 0 < lam := by linarith
  let R₀ : ℝ := 1 + ∑ j : { j : Fin n // j ∈ A }, (2 * ‖D.center j.1‖ + 4 * D.radius j.1 + 1)
  have hterm : ∀ j : { j : Fin n // j ∈ A },
      Tendsto (fun z : ℂ => z * ∑' k : ℕ, phi_entry D A z (j, k) * c (j, k)) (cocompact ℂ)
        (𝓝 ((Real.sqrt (D.radius j.1) : ℂ) * c (j, 0))) := by
    intro j
    have hr_pos : 0 < D.radius j.1 := D.radius_pos j.1
    have hk0 : Tendsto (fun z : ℂ => z * (phi_entry D A z (j, 0) * c (j, 0))) (cocompact ℂ)
        (𝓝 ((Real.sqrt (D.radius j.1) : ℂ) * c (j, 0))) := by
      have h1 : Tendsto (fun z : ℂ => (1 - D.center j.1 * z⁻¹)⁻¹ *
          ((Real.sqrt (D.radius j.1) : ℂ) * c (j, 0))) (cocompact ℂ)
          (𝓝 ((1 - D.center j.1 * 0)⁻¹ * ((Real.sqrt (D.radius j.1) : ℂ) * c (j, 0)))) := by
        refine (Tendsto.inv₀ ?_ (by simp)).mul tendsto_const_nhds
        exact tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_cocompact)
      simp only [mul_zero, sub_zero, inv_one, one_mul] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_norm_ge_cocompact (‖D.center j.1‖ + 1)] with z hzn
      have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hzn; linarith [norm_nonneg (D.center j.1)]
      have hsub0 : z - D.center j.1 ≠ 0 := by
        intro h
        have : ‖z‖ = ‖D.center j.1‖ := by rw [sub_eq_zero.mp h]
        linarith
      simp only [phi_entry, Nat.cast_zero, zero_add, pow_one, ← Real.sqrt_eq_rpow]
      field_simp [hz0, hsub0]
    have htail : Tendsto (fun z : ℂ => z * ∑' m : ℕ, phi_entry D A z (j, m + 1) * c (j, m + 1))
        (cocompact ℂ) (𝓝 0) := by
      let M : ℝ := 8 * (C * D.radius j.1 ^ (3 / 2 : ℝ))
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun z : ℂ => M * ‖z‖⁻¹) (cocompact ℂ) (𝓝 (M * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)
      rw [mul_zero] at hdom
      refine squeeze_zero_norm' ?_ hdom
      filter_upwards [eventually_norm_ge_cocompact (2 * ‖D.center j.1‖ + 4 * D.radius j.1 + 1)]
        with z hzn
      have hz_pos : 0 < ‖z‖ := by linarith [norm_nonneg (D.center j.1), hr_pos]
      have hdist_ge_half : ‖z‖ / 2 ≤ dist z (D.center j.1) := by
        have htri : ‖z‖ - ‖D.center j.1‖ ≤ ‖z - D.center j.1‖ := norm_sub_norm_le z (D.center j.1)
        rw [dist_eq_norm]
        linarith
      have hdist_ge_2r : 2 * D.radius j.1 ≤ dist z (D.center j.1) := by
        linarith [norm_nonneg (D.center j.1)]
      have hdist_pos : 0 < dist z (D.center j.1) := by linarith
      have hbound_m : ∀ m : ℕ, ‖phi_entry D A z (j, m + 1) * c (j, m + 1)‖ ≤
          (C * D.radius j.1 ^ (3 / 2 : ℝ) / dist z (D.center j.1) ^ 2) * (1 / 2 : ℝ) ^ m := by
        intro m
        have hrp_nn : 0 ≤ D.radius j.1 ^ (((m + 1 : ℕ) : ℝ) + 1 / 2) := Real.rpow_nonneg hr_pos.le _
        have hphi : ‖phi_entry D A z (j, m + 1)‖ =
            D.radius j.1 ^ (((m + 1 : ℕ) : ℝ) + 1 / 2) / dist z (D.center j.1) ^ (m + 2) := by
          simp only [phi_entry, norm_div, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg hrp_nn, ← dist_eq_norm]
        have hcm : ‖c (j, m + 1)‖ ≤ C := by
          have h1 := hC (j, m + 1)
          have hle1 : lam ^ (-(((m + 1 : ℕ) : ℝ) + 1 / 2)) ≤ 1 := by
            rw [Real.rpow_neg hlam_pos.le]
            exact inv_le_one_of_one_le₀ (Real.one_le_rpow hlam.le (by positivity))
          nlinarith
        have hratio : (D.radius j.1 / dist z (D.center j.1)) ^ m ≤ (1 / 2 : ℝ) ^ m := by
          refine pow_le_pow_left₀ (div_nonneg hr_pos.le hdist_pos.le) ?_ m
          rw [div_le_div_iff₀ hdist_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        have hpow_eq : D.radius j.1 ^ (((m + 1 : ℕ) : ℝ) + 1 / 2) / dist z (D.center j.1) ^ (m + 2) =
            (D.radius j.1 ^ (3 / 2 : ℝ) / dist z (D.center j.1) ^ 2) *
              (D.radius j.1 / dist z (D.center j.1)) ^ m := by
          have hexp : (((m + 1 : ℕ) : ℝ) + 1 / 2) = (3 / 2 : ℝ) + (m : ℝ) := by push_cast; ring
          rw [hexp, Real.rpow_add hr_pos, Real.rpow_natCast, pow_add, div_pow]
          ring
        rw [norm_mul, hphi, hpow_eq]
        have h1 := mul_le_mul_of_nonneg_left hratio
          (by positivity : 0 ≤ D.radius j.1 ^ (3 / 2 : ℝ) / dist z (D.center j.1) ^ 2)
        have h2 := mul_le_mul h1 hcm (norm_nonneg _) (by positivity)
        exact le_trans h2 (le_of_eq (by ring))
      have hdom_hasSum : HasSum (fun m : ℕ =>
          (C * D.radius j.1 ^ (3 / 2 : ℝ) / dist z (D.center j.1) ^ 2) * (1 / 2 : ℝ) ^ m)
          ((C * D.radius j.1 ^ (3 / 2 : ℝ) / dist z (D.center j.1) ^ 2) * (1 - 1 / 2 : ℝ)⁻¹) :=
        (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      have hsum_norm : Summable (fun m : ℕ => ‖phi_entry D A z (j, m + 1) * c (j, m + 1)‖) :=
        Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hbound_m hdom_hasSum.summable
      have htsum_le : ‖∑' m : ℕ, phi_entry D A z (j, m + 1) * c (j, m + 1)‖ ≤
          2 * (C * D.radius j.1 ^ (3 / 2 : ℝ) / dist z (D.center j.1) ^ 2) := by
        calc
          ‖∑' m : ℕ, phi_entry D A z (j, m + 1) * c (j, m + 1)‖
              ≤ ∑' m : ℕ, ‖phi_entry D A z (j, m + 1) * c (j, m + 1)‖ :=
                norm_tsum_le_tsum_norm hsum_norm
          _ ≤ ∑' m : ℕ, (C * D.radius j.1 ^ (3 / 2 : ℝ) / dist z (D.center j.1) ^ 2) *
                (1 / 2 : ℝ) ^ m :=
                Summable.tsum_le_tsum hbound_m hsum_norm hdom_hasSum.summable
          _ = (C * D.radius j.1 ^ (3 / 2 : ℝ) / dist z (D.center j.1) ^ 2) * (1 - 1 / 2 : ℝ)⁻¹ :=
                hdom_hasSum.tsum_eq
          _ = 2 * (C * D.radius j.1 ^ (3 / 2 : ℝ) / dist z (D.center j.1) ^ 2) := by ring
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), norm_mul]
      have hinv_sq : (dist z (D.center j.1) ^ 2)⁻¹ ≤ 4 * (‖z‖ ^ 2)⁻¹ := by
        have h1 : ‖z‖ ^ 2 / 4 ≤ dist z (D.center j.1) ^ 2 := by nlinarith
        have h2 : (dist z (D.center j.1) ^ 2)⁻¹ ≤ (‖z‖ ^ 2 / 4)⁻¹ :=
          inv_anti₀ (by positivity) h1
        simpa [div_eq_mul_inv, mul_comm] using h2
      calc
        ‖z‖ * ‖∑' m : ℕ, phi_entry D A z (j, m + 1) * c (j, m + 1)‖
            ≤ ‖z‖ * (2 * (C * D.radius j.1 ^ (3 / 2 : ℝ) / dist z (D.center j.1) ^ 2)) :=
              mul_le_mul_of_nonneg_left htsum_le (norm_nonneg z)
        _ = (2 * (C * D.radius j.1 ^ (3 / 2 : ℝ)) * ‖z‖) * (dist z (D.center j.1) ^ 2)⁻¹ := by
              ring
        _ ≤ (2 * (C * D.radius j.1 ^ (3 / 2 : ℝ)) * ‖z‖) * (4 * (‖z‖ ^ 2)⁻¹) :=
              mul_le_mul_of_nonneg_left hinv_sq (by positivity)
        _ = M * ‖z‖⁻¹ := by
              simp only [M]
              field_simp [hz_pos.ne']
              ring
    have hadd := hk0.add htail
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_norm_ge_cocompact (2 * ‖D.center j.1‖ + 4 * D.radius j.1 + 1)]
      with z hzn
    have hdist_gt : D.radius j.1 < dist z (D.center j.1) := by
      have htri : ‖z‖ - ‖D.center j.1‖ ≤ ‖z - D.center j.1‖ := norm_sub_norm_le z (D.center j.1)
      rw [dist_eq_norm]
      linarith [norm_nonneg (D.center j.1), hr_pos]
    have hsum_k : Summable (fun k : ℕ => phi_entry D A z (j, k) * c (j, k)) := by
      have hphi_l2 : Summable (fun k : ℕ => ‖phi_entry D A z (j, k)‖ ^ 2) := by
        have hd_pos : 0 < dist z (D.center j.1) := lt_trans hr_pos hdist_gt
        have hq0 : 0 ≤ (D.radius j.1 / dist z (D.center j.1)) ^ 2 := sq_nonneg _
        have hq1 : (D.radius j.1 / dist z (D.center j.1)) ^ 2 < 1 := by
          have h1 : D.radius j.1 / dist z (D.center j.1) < 1 := (div_lt_one hd_pos).mpr hdist_gt
          have h0 : 0 ≤ D.radius j.1 / dist z (D.center j.1) := div_nonneg hr_pos.le hd_pos.le
          nlinarith
        have heq : (fun k : ℕ => ‖phi_entry D A z (j, k)‖ ^ 2) =
            fun k => (D.radius j.1 / dist z (D.center j.1) ^ 2) *
              ((D.radius j.1 / dist z (D.center j.1)) ^ 2) ^ k :=
          funext (phi_entry_norm_sq D A z j)
        rw [heq]
        exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
      have hc_l2 : Summable (fun k : ℕ => ‖c (j, k)‖ ^ 2) := by
        have hl1 := exp_decay_fiber_l1 hlam hc j
        refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun k => ?_)
          (hl1.mul_left (∑' m, ‖c (j, m)‖))
        have hle : ‖c (j, k)‖ ≤ ∑' m, ‖c (j, m)‖ :=
          hl1.le_tsum k (fun _ _ => norm_nonneg _)
        nlinarith [norm_nonneg (c (j, k))]
      refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
        ((hphi_l2.add hc_l2).div_const 2))
      rw [norm_mul]
      nlinarith [sq_nonneg (‖phi_entry D A z (j, k)‖ - ‖c (j, k)‖)]
    rw [← mul_add, ← hsum_k.tsum_eq_zero_add]
  have hsum_tend := tendsto_finsetSum Finset.univ fun j _ => hterm j
  refine hsum_tend.congr' ?_
  filter_upwards [eventually_norm_ge_cocompact R₀] with z hzn
  have hz_notMem : z ∉ D.unionSet A := by
    intro hz
    simp only [DiskFamily.unionSet, DiskFamily.disk, Set.mem_iUnion, mem_closedBall,
      exists_prop] at hz
    obtain ⟨j, hj, hle⟩ := hz
    have htri : ‖z‖ - ‖D.center j‖ ≤ ‖z - D.center j‖ := norm_sub_norm_le z (D.center j)
    have hsingle : 2 * ‖D.center j‖ + 4 * D.radius j + 1 ≤
        ∑ i : { i : Fin n // i ∈ A }, (2 * ‖D.center i.1‖ + 4 * D.radius i.1 + 1) :=
      Finset.single_le_sum
        (f := fun i : { i : Fin n // i ∈ A } => 2 * ‖D.center i.1‖ + 4 * D.radius i.1 + 1)
        (fun i _ => by linarith [norm_nonneg (D.center i.1), D.radius_pos i.1])
        (Finset.mem_univ ⟨j, hj⟩)
    rw [dist_eq_norm] at hle
    linarith [norm_nonneg (D.center j), D.radius_pos j]
  have hsum_all : Summable (fun p : DiskIdx n A => phi_entry D A z p * c p) := by
    have hphi_l2 : Summable (fun p : DiskIdx n A => ‖phi_entry D A z p‖ ^ 2) :=
      lp2_memLp_iff.mp (phi_entry_memLp D A z hz_notMem)
    have hc_l2 : Summable (fun p : DiskIdx n A => ‖c p‖ ^ 2) := by
      have h1 := lp2_memLp_iff.mp hc
      refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) h1
      have hge1 : 1 ≤ lam ^ ((p.2 : ℝ) + 1 / 2) := Real.one_le_rpow hlam.le (by positivity)
      have hnorm : ‖((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p‖ =
          lam ^ ((p.2 : ℝ) + 1 / 2) * ‖c p‖ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hnorm]
      have hle : ‖c p‖ ≤ lam ^ ((p.2 : ℝ) + 1 / 2) * ‖c p‖ := by nlinarith [norm_nonneg (c p)]
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_)
      ((hphi_l2.add hc_l2).div_const 2))
    rw [norm_mul]
    nlinarith [sq_nonneg (‖phi_entry D A z p‖ - ‖c p‖)]
  rw [hsum_all.tsum_prod, tsum_fintype, Finset.mul_sum]

/-- `H_hl D A` is holomorphic on the enlarged open domain `Ω_λ`. -/
theorem H_hl_holomorphic_scaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    DifferentiableOn ℂ (H_hl D A) (scaledDomain D A lam) :=
  laurent_series_differentiableOn_scaled D A hlam1 (u_vec_scaled_memLp D A hlam1 hlam_sep)

/-- `q_hl D A` is holomorphic on the enlarged open domain `Ω_λ`. -/
theorem q_hl_holomorphic_scaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {lam : ℝ}
    (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j → lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    DifferentiableOn ℂ (q_hl D A) (scaledDomain D A lam) :=
  (differentiableOn_const 1).add
    (laurent_series_differentiableOn_scaled D A hlam1 (conj_Ku_scaled_memLp D A hlam1 hlam_sep))

/-- `H_hl D A` is holomorphic on the exterior domain `(D.unionSet A)ᶜ`. -/
theorem H_hl_holomorphic {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    DifferentiableOn ℂ (H_hl D A) (D.unionSet A)ᶜ := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  exact (H_hl_holomorphic_scaled D A hlam1 hlam_sep).mono
    (compl_unionSet_subset_scaledDomain D A hlam1)

/-- `q_hl D A` is holomorphic on the exterior domain `(D.unionSet A)ᶜ`. -/
theorem q_hl_holomorphic {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    DifferentiableOn ℂ (q_hl D A) (D.unionSet A)ᶜ := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  exact (q_hl_holomorphic_scaled D A hlam1 hlam_sep).mono
    (compl_unionSet_subset_scaledDomain D A hlam1)

/-- Asymptotic behavior of `H_hl` at `∞`: `z * H_hl D A z → gamma_hl D A`. -/
theorem H_hl_tendsto_infty {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Tendsto (fun z : ℂ => z * H_hl D A z) (cocompact ℂ) (𝓝 (gamma_hl D A : ℂ)) := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have h := laurent_series_tendsto_infty D A hlam1 (u_vec_scaled_memLp D A hlam1 hlam_sep)
  rwa [sum_sqrt_radius_mul_u_vec D A] at h

/-- Asymptotic behavior of `q_hl` at `∞`: `q_hl D A z → 1`. -/
theorem q_hl_tendsto_infty {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    Tendsto (q_hl D A) (cocompact ℂ) (𝓝 1) := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hmul := laurent_series_tendsto_infty D A hlam1 (conj_Ku_scaled_memLp D A hlam1 hlam_sep)
  have hzero := tendsto_zero_of_tendsto_mul_cocompact hmul
  have h1 : Tendsto (fun z : ℂ => (1 : ℂ) + ∑' p : DiskIdx n A,
      phi_entry D A z p * starRingEnd ℂ (K_op D A (u_vec D A) p)) (cocompact ℂ) (𝓝 (1 + 0)) :=
    tendsto_const_nhds.add hzero
  rw [add_zero] at h1
  exact h1

/-!
## Section 6: Boundary Adjoint Relation `H_hl_q_hl_boundary_adj` and `Psi_hl_boundary_zero`
-/

/-- Hockey-stick identity `∑_{i=0}^m C(k + i, i) = C(k + 1 + m, m)`. -/
private lemma sum_range_choose_add_hl (k m : ℕ) :
    ∑ i ∈ Finset.range (m + 1), Nat.choose (k + i) i = Nat.choose (k + 1 + m) m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : k + 1 + (m + 1) = (k + 1 + m) + 1 := by omega
    have h2 : k + (m + 1) = k + 1 + m := by omega
    rw [h1, h2, Nat.choose_succ_succ]

/-- Complex negative binomial series: `∑_{l=0}^∞ C(k + l, l) w^l = (1 - w)⁻¹ ^ (k + 1)` for `‖w‖ < 1`. -/
private lemma hasSum_choose_add_mul_pow_complex (k : ℕ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun l : ℕ => (Nat.choose (k + l) l : ℂ) * w ^ l) ((1 - w)⁻¹ ^ (k + 1)) := by
  induction k with
  | zero =>
    simpa only [zero_add, Nat.choose_self, Nat.cast_one, one_mul, pow_one] using
      hasSum_geometric_of_norm_lt_one hw
  | succ k ih =>
    have hgeom : HasSum (fun l : ℕ => w ^ l) (1 - w)⁻¹ :=
      hasSum_geometric_of_norm_lt_one hw
    have hf_norm : Summable (fun l : ℕ => ‖(Nat.choose (k + l) l : ℂ) * w ^ l‖) := by
      have hreal := summable_choose_mul_pow (k := k + 1) (Nat.succ_pos k) (norm_nonneg w) hw
      refine hreal.congr fun l => ?_
      simp only [norm_mul, Complex.norm_natCast, norm_pow, show k + 1 + l - 1 = k + l by omega]
    have hg_norm : Summable (fun l : ℕ => ‖w ^ l‖) := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg w) hw
    have hcauchy := hasSum_sum_range_mul_of_summable_norm hf_norm hg_norm
    rw [ih.tsum_eq, hgeom.tsum_eq, ← pow_succ] at hcauchy
    refine hcauchy.congr_fun fun m => ?_
    calc
      (Nat.choose (k + 1 + m) m : ℂ) * w ^ m
          = ((∑ i ∈ Finset.range (m + 1), Nat.choose (k + i) i : ℕ) : ℂ) * w ^ m := by
            rw [sum_range_choose_add_hl]
      _ = (∑ i ∈ Finset.range (m + 1), (Nat.choose (k + i) i : ℂ)) * w ^ m := by
            rw [Nat.cast_sum]
      _ = ∑ i ∈ Finset.range (m + 1), (Nat.choose (k + i) i : ℂ) * w ^ m := by
            rw [Finset.sum_mul]
      _ = ∑ i ∈ Finset.range (m + 1), (Nat.choose (k + i) i : ℂ) * w ^ i * w ^ (m - i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' him]

/-- Off-diagonal boundary Laurent-to-Taylor expansion of `φ_{i, k}(ζ)` on `∂D_j`. -/
private lemma hasSum_phi_entry_boundary {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j i : { j : Fin n // j ∈ A }} (hji : j.1 ≠ i.1) (k : ℕ) (θ : ℝ) :
    HasSum
      (fun l : ℕ => ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        K_entry D A ((j, l), (i, k)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I))
      (phi_entry D A (radialPoint D j.1 θ 0) (i, k)) := by
  have hrj : 0 < D.radius j.1 := D.radius_pos j.1
  have hri : 0 < D.radius i.1 := D.radius_pos i.1
  have hsep : D.radius j.1 + D.radius i.1 < dist (D.center j.1) (D.center i.1) :=
    D.disjoint j.1 i.1 hji
  have hd_pos : 0 < dist (D.center j.1) (D.center i.1) := by linarith
  have hdz_ne : D.center j.1 - D.center i.1 ≠ 0 := sub_ne_zero.mpr (dist_pos.mp hd_pos)
  set w : ℂ := -(((D.radius j.1 : ℂ) * Complex.exp ((θ : ℂ) * I)) / (D.center j.1 - D.center i.1))
  have hw_norm : ‖w‖ < 1 := by
    have hn : ‖w‖ = D.radius j.1 / dist (D.center j.1) (D.center i.1) := by
      simp only [w, norm_neg, norm_div, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hrj.le, Complex.norm_exp_ofReal_mul_I, mul_one, ← dist_eq_norm]
    rw [hn]
    exact (div_lt_one hd_pos).mpr (by linarith)
  have h1mw : 1 - w = (radialPoint D j.1 θ 0 - D.center i.1) / (D.center j.1 - D.center i.1) := by
    simp only [w, radialPoint, add_zero]
    field_simp [hdz_ne]
    ring
  have hsum0 := (hasSum_choose_add_mul_pow_complex k hw_norm).mul_left
    (((D.radius i.1 ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) / (D.center j.1 - D.center i.1) ^ (k + 1))
  have htarget :
      ((D.radius i.1 ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) / (D.center j.1 - D.center i.1) ^ (k + 1) *
        (1 - w)⁻¹ ^ (k + 1) = phi_entry D A (radialPoint D j.1 θ 0) (i, k) := by
    rw [h1mw, inv_div, div_pow, phi_entry]
    field_simp [pow_ne_zero (k + 1) hdz_ne]
  rw [htarget] at hsum0
  refine hsum0.congr_fun fun l => Eq.symm ?_
  simp only [K_entry, hji, ↓reduceIte, hlEntry_succ_succ]
  have hrj_pow : D.radius j.1 ^ (-(1 / 2 : ℝ)) * D.radius j.1 ^ ((l : ℝ) + 1 / 2) =
      D.radius j.1 ^ l := by
    rw [← Real.rpow_add hrj, show -(1 / 2 : ℝ) + ((l : ℝ) + 1 / 2) = (l : ℝ) by ring,
      Real.rpow_natCast]
  have hexp_pow : Complex.exp ((θ : ℂ) * I) ^ l = Complex.exp ((l : ℂ) * (θ : ℂ) * I) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    ring
  have hw_pow : w ^ l = ((-1 : ℂ) ^ l) * ((D.radius j.1 : ℂ) ^ l *
      Complex.exp ((l : ℂ) * (θ : ℂ) * I)) / (D.center j.1 - D.center i.1) ^ l := by
    have hw_eq : w = (-1 : ℂ) * (((D.radius j.1 : ℂ) * Complex.exp ((θ : ℂ) * I)) /
        (D.center j.1 - D.center i.1)) := by
      simp only [w, neg_one_mul]
    rw [hw_eq, mul_pow, div_pow, mul_pow, hexp_pow]
    ring
  rw [hw_pow]
  have hden : (D.center j.1 - D.center i.1) ^ (k + l + 1) =
      (D.center j.1 - D.center i.1) ^ (k + 1) * (D.center j.1 - D.center i.1) ^ l := by
    rw [← pow_add]
    congr 1
    omega
  rw [hden]
  calc
    ((D.radius i.1 ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) / (D.center j.1 - D.center i.1) ^ (k + 1) *
        ((Nat.choose (k + l) l : ℂ) *
          ((-1 : ℂ) ^ l * ((D.radius j.1 : ℂ) ^ l * Complex.exp ((l : ℂ) * (θ : ℂ) * I)) /
            (D.center j.1 - D.center i.1) ^ l))
        = (-1 : ℂ) ^ l * (Nat.choose (k + l) l : ℂ) *
            ((D.radius i.1 ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
            (((D.radius j.1 ^ l : ℝ) : ℂ)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I) /
            ((D.center j.1 - D.center i.1) ^ (k + 1) * (D.center j.1 - D.center i.1) ^ l) := by
          rw [Complex.ofReal_pow]
          field_simp [pow_ne_zero (k + 1) hdz_ne, pow_ne_zero l hdz_ne]
    _ = (-1 : ℂ) ^ l * (Nat.choose (k + l) l : ℂ) *
            ((D.radius i.1 ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) *
            (((D.radius j.1 ^ (-(1 / 2 : ℝ)) * D.radius j.1 ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ)) *
            Complex.exp ((l : ℂ) * (θ : ℂ) * I) /
            ((D.center j.1 - D.center i.1) ^ (k + 1) * (D.center j.1 - D.center i.1) ^ l) := by
          rw [hrj_pow]
    _ = ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((-1 : ℂ) ^ l * (Nat.choose (k + l) l : ℂ) *
            ((D.radius i.1 ^ ((k : ℝ) + 1 / 2) * D.radius j.1 ^ ((l : ℝ) + 1 / 2) : ℝ) : ℂ) /
            ((D.center j.1 - D.center i.1) ^ (k + 1) * (D.center j.1 - D.center i.1) ^ l)) *
          Complex.exp ((l : ℂ) * (θ : ℂ) * I) := by
          simp only [Complex.ofReal_mul]; ring

/-- Diagonal boundary evaluation of `φ_{j, k}(ζ)` on `∂D_j`. -/
private lemma phi_entry_boundary_diag {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : { j : Fin n // j ∈ A }) (k : ℕ) (θ : ℝ) :
    phi_entry D A (radialPoint D j.1 θ 0) (j, k) =
      ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
  have hrj : 0 < D.radius j.1 := D.radius_pos j.1
  simp only [phi_entry, radialPoint, add_zero, add_sub_cancel_left, mul_pow]
  have hr_pow : D.radius j.1 ^ ((k : ℝ) + 1 / 2) / D.radius j.1 ^ (k + 1) =
      D.radius j.1 ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.rpow_natCast (D.radius j.1) (k + 1), ← Real.rpow_sub hrj]
    congr 1
    push_cast
    ring
  have hexp_inv : (Complex.exp ((θ : ℂ) * I) ^ (k + 1))⁻¹ =
      Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_neg]
    congr 1
    ring
  calc
    ((D.radius j.1 ^ ((k : ℝ) + 1 / 2) : ℝ) : ℂ) /
        ((D.radius j.1 : ℂ) ^ (k + 1) * Complex.exp ((θ : ℂ) * I) ^ (k + 1))
        = (((D.radius j.1 ^ ((k : ℝ) + 1 / 2) / D.radius j.1 ^ (k + 1) : ℝ) : ℂ)) *
            (Complex.exp ((θ : ℂ) * I) ^ (k + 1))⁻¹ := by
          rw [Complex.ofReal_div, Complex.ofReal_pow, div_mul_eq_div_div, div_eq_mul_inv]
    _ = ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
          rw [hr_pow, hexp_inv]

/-- Joint absolute summability of the off-diagonal block `(k, l) ↦ ‖K_{(j, l), (i, k)} * c_{i, k}‖`. -/
private lemma hl_offdiag_joint_summable {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (c : DiskHilbert n A) {j i : { j : Fin n // j ∈ A }} (hji : j.1 ≠ i.1) :
    Summable (fun kl : ℕ × ℕ => ‖K_entry D A ((j, kl.2), (i, kl.1)) * c (i, kl.1)‖) := by
  have hrj : 0 < D.radius j.1 := D.radius_pos j.1
  have hri : 0 < D.radius i.1 := D.radius_pos i.1
  have hsep : D.radius j.1 + D.radius i.1 < dist (D.center j.1) (D.center i.1) :=
    D.disjoint j.1 i.1 hji
  set d : ℝ := dist (D.center j.1) (D.center i.1)
  have hd_pos : 0 < d := by linarith
  set a : ℝ := D.radius i.1 / d
  set b : ℝ := D.radius j.1 / d
  have ha0 : 0 ≤ a := div_nonneg hri.le hd_pos.le
  have hb0 : 0 ≤ b := div_nonneg hrj.le hd_pos.le
  have hb1 : b < 1 := (div_lt_one hd_pos).mpr (by linarith)
  have h1mb_pos : 0 < 1 - b := by linarith
  set q : ℝ := a / (1 - b)
  have hq0 : 0 ≤ q := div_nonneg ha0 h1mb_pos.le
  have hq1 : q < 1 := (div_lt_one h1mb_pos).mpr (by
    have : a + b < 1 := by
      rw [show a + b = (D.radius i.1 + D.radius j.1) / d by ring]
      exact (div_lt_one hd_pos).mpr (by linarith)
    linarith)
  have hc_bdd : ∀ k, ‖c (i, k)‖ ≤ ‖c‖ := fun k =>
    lp.norm_apply_le_norm (by norm_num : (2 : ℝ≥0∞) ≠ 0) c (i, k)
  have hnorm_eq : ∀ k l : ℕ,
      ‖K_entry D A ((j, l), (i, k)) * c (i, k)‖ =
        (Real.sqrt (D.radius i.1 * D.radius j.1) / d * ‖c (i, k)‖ * a ^ k) *
          ((Nat.choose (k + 1 + l - 1) l : ℝ) * b ^ l) := by
    intro k l
    have hrp_nn : 0 ≤ D.radius i.1 ^ ((k : ℝ) + 1 / 2) * D.radius j.1 ^ ((l : ℝ) + 1 / 2) :=
      mul_nonneg (Real.rpow_nonneg hri.le _) (Real.rpow_nonneg hrj.le _)
    simp only [K_entry, hji, ↓reduceIte, hlEntry_succ_succ, norm_mul, norm_div, norm_pow,
      norm_neg, norm_one, one_pow, one_mul, Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg hrp_nn, ← dist_eq_norm, show k + 1 + l - 1 = k + l by omega]
    have hri_split : D.radius i.1 ^ ((k : ℝ) + 1 / 2) = Real.sqrt (D.radius i.1) * D.radius i.1 ^ k := by
      rw [add_comm (k : ℝ) (1 / 2 : ℝ), Real.rpow_add hri, Real.rpow_natCast, Real.sqrt_eq_rpow]
    have hrj_split : D.radius j.1 ^ ((l : ℝ) + 1 / 2) = Real.sqrt (D.radius j.1) * D.radius j.1 ^ l := by
      rw [add_comm (l : ℝ) (1 / 2 : ℝ), Real.rpow_add hrj, Real.rpow_natCast, Real.sqrt_eq_rpow]
    rw [hri_split, hrj_split, Real.sqrt_mul hri.le, pow_succ, pow_add, div_pow, div_pow]
    ring
  refine (summable_prod_nat_and_tsum_le
    (g := fun k => (Real.sqrt (D.radius i.1 * D.radius j.1) / d * ‖c‖ * (1 - b)⁻¹) * q ^ k)
    (fun _ => norm_nonneg _)
    (fun k => by
      simp_rw [hnorm_eq k]
      exact (summable_choose_mul_pow (k := k + 1) (Nat.succ_pos k) hb0 hb1).mul_left _)
    (fun k => by
      simp_rw [hnorm_eq k]
      rw [tsum_mul_left, tsum_choose_mul_pow (k := k + 1) (Nat.succ_pos k) hb0 hb1]
      have h1 : Real.sqrt (D.radius i.1 * D.radius j.1) / d * ‖c (i, k)‖ * a ^ k ≤
          Real.sqrt (D.radius i.1 * D.radius j.1) / d * ‖c‖ * a ^ k :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hc_bdd k) (by positivity)) (pow_nonneg ha0 k)
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg (inv_nonneg.mpr h1mb_pos.le) (k + 1))
      refine le_trans h2 (le_of_eq ?_)
      simp only [q, div_pow, pow_succ, inv_pow]
      ring)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left _)).1

private lemma K_op_summable_row {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (c : DiskHilbert n A) (jl : DiskIdx n A) :
    Summable (fun ik : DiskIdx n A => K_entry D A (jl, ik) * c ik) := by
  have h1 := lp2_summable_mul (lp2Conj (hsRowLp (K_entry D A) (K_entry_hs D A) jl)) c
  refine h1.of_norm.congr fun ik => ?_
  simp [hsRowLp]

private lemma phi_mul_summable_boundary {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (c : DiskHilbert n A) (hc_l1 : ∀ i : { i : Fin n // i ∈ A }, Summable (fun k : ℕ => ‖c (i, k)‖))
    (j : { j : Fin n // j ∈ A }) (θ : ℝ) :
    Summable (fun p : DiskIdx n A => phi_entry D A (radialPoint D j.1 θ 0) p * c p) := by
  have hrj : 0 < D.radius j.1 := D.radius_pos j.1
  have hsum_fiber : ∀ i : { i : Fin n // i ∈ A },
      Summable (fun k : ℕ => ‖phi_entry D A (radialPoint D j.1 θ 0) (i, k) * c (i, k)‖) := by
    intro i
    have hri : 0 < D.radius i.1 := D.radius_pos i.1
    have hdist_ge : D.radius i.1 ≤ dist (radialPoint D j.1 θ 0) (D.center i.1) := by
      have hrad : dist (radialPoint D j.1 θ 0) (D.center j.1) = D.radius j.1 := by
        rw [dist_eq_norm, radialPoint, add_zero, add_sub_cancel_left, norm_mul,
          Complex.norm_real, Real.norm_of_nonneg hrj.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      by_cases hij : i.1 = j.1
      · rw [hij, hrad]
      · have htri := dist_triangle (D.center i.1) (radialPoint D j.1 θ 0) (D.center j.1)
        have hsep := D.disjoint i.1 j.1 hij
        rw [dist_comm (D.center i.1) (radialPoint D j.1 θ 0)] at htri
        linarith
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      ((hc_l1 i).mul_left (D.radius i.1 ^ (-(1 / 2 : ℝ))))
    have hrp_nn : 0 ≤ D.radius i.1 ^ ((k : ℝ) + 1 / 2) := Real.rpow_nonneg hri.le _
    have hphi : ‖phi_entry D A (radialPoint D j.1 θ 0) (i, k)‖ ≤ D.radius i.1 ^ (-(1 / 2 : ℝ)) := by
      have h1 : ‖phi_entry D A (radialPoint D j.1 θ 0) (i, k)‖ =
          D.radius i.1 ^ ((k : ℝ) + 1 / 2) / dist (radialPoint D j.1 θ 0) (D.center i.1) ^ (k + 1) := by
        simp only [phi_entry, norm_div, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hrp_nn, ← dist_eq_norm]
      rw [h1]
      calc
        D.radius i.1 ^ ((k : ℝ) + 1 / 2) / dist (radialPoint D j.1 θ 0) (D.center i.1) ^ (k + 1)
            ≤ D.radius i.1 ^ ((k : ℝ) + 1 / 2) / D.radius i.1 ^ (k + 1) :=
              div_le_div_of_nonneg_left hrp_nn (pow_pos hri _) (pow_le_pow_left₀ hri.le hdist_ge _)
        _ = D.radius i.1 ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_natCast (D.radius i.1) (k + 1), ← Real.rpow_sub hri]
              congr 1; push_cast; ring
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right hphi (norm_nonneg _)
  have hnorm : Summable (fun p : DiskIdx n A => ‖phi_entry D A (radialPoint D j.1 θ 0) p * c p‖) :=
    (summable_prod_of_fintype_nonneg
      (f := fun p : DiskIdx n A => ‖phi_entry D A (radialPoint D j.1 θ 0) p * c p‖)
      (fun _ => norm_nonneg _) hsum_fiber).1
  exact hnorm.of_norm

private lemma boundary_eval_offdiag_each {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (c : DiskHilbert n A) {j i : { j : Fin n // j ∈ A }} (hji : j.1 ≠ i.1) (θ : ℝ) :
    (∑' k : ℕ, phi_entry D A (radialPoint D j.1 θ 0) (i, k) * c (i, k)) =
      ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑' l : ℕ, (∑' k : ℕ, K_entry D A ((j, l), (i, k)) * c (i, k)) *
          Complex.exp ((l : ℂ) * (θ : ℂ) * I) := by
  have hexp_norm : ∀ l : ℕ, ‖Complex.exp ((l : ℂ) * (θ : ℂ) * I)‖ = 1 := fun l => by
    rw [show (l : ℂ) * (θ : ℂ) * I = (((l : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  let F : ℕ → ℕ → ℂ := fun k l =>
    K_entry D A ((j, l), (i, k)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I) * c (i, k)
  have hF : Summable (Function.uncurry F) := by
    refine Summable.of_norm ((hl_offdiag_joint_summable D A c hji).congr fun kl => ?_)
    simp only [Function.uncurry, F, norm_mul, hexp_norm kl.2, mul_one]
  calc
    (∑' k : ℕ, phi_entry D A (radialPoint D j.1 θ 0) (i, k) * c (i, k))
        = ∑' k : ℕ, (∑' l : ℕ, ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * F k l) := by
          refine tsum_congr fun k => ?_
          have hhas := (hasSum_phi_entry_boundary D A hji k θ).mul_right (c (i, k))
          rw [← hhas.tsum_eq]
          refine tsum_congr fun l => ?_
          simp only [F]
          ring
    _ = ∑' k : ℕ, ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑' l : ℕ, F k l := by
          refine tsum_congr fun k => tsum_mul_left
    _ = ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑' k : ℕ, ∑' l : ℕ, F k l := tsum_mul_left
    _ = ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ∑' l : ℕ, ∑' k : ℕ, F k l := by
          rw [hF.tsum_comm]
    _ = ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ∑' l : ℕ, (∑' k : ℕ, K_entry D A ((j, l), (i, k)) * c (i, k)) *
            Complex.exp ((l : ℂ) * (θ : ℂ) * I) := by
          congr 1
          refine tsum_congr fun l => ?_
          rw [← tsum_mul_right]
          refine tsum_congr fun k => ?_
          simp only [F]
          ring

private lemma boundary_eval_offdiag_summable {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (c : DiskHilbert n A) {j i : { j : Fin n // j ∈ A }} (hji : j.1 ≠ i.1) (θ : ℝ) :
    Summable (fun l : ℕ =>
      (∑' k : ℕ, K_entry D A ((j, l), (i, k)) * c (i, k)) *
        Complex.exp ((l : ℂ) * (θ : ℂ) * I)) := by
  have hexp_norm : ∀ l : ℕ, ‖Complex.exp ((l : ℂ) * (θ : ℂ) * I)‖ = 1 := fun l => by
    rw [show (l : ℂ) * (θ : ℂ) * I = (((l : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have hswap : Summable (fun lk : ℕ × ℕ => ‖K_entry D A ((j, lk.1), (i, lk.2)) * c (i, lk.2)‖) :=
    (hl_offdiag_joint_summable D A c hji).prod_symm
  refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun l => ?_) hswap.prod)
  rw [norm_mul, hexp_norm l, mul_one]
  exact norm_tsum_le_tsum_norm (hswap.prod_factor l)

/-- General boundary Fourier expansion of `∑' p, φ_p(ζ) c_p` on `∂D_j` for any `c ∈ ℓ²`
whose fibers are `ℓ¹`-summable. -/
lemma boundary_eval_fourier {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (c : DiskHilbert n A) (hc_l1 : ∀ i : { i : Fin n // i ∈ A }, Summable (fun k : ℕ => ‖c (i, k)‖))
    (j : { j : Fin n // j ∈ A }) (θ : ℝ) :
    (∑' p : DiskIdx n A, phi_entry D A (radialPoint D j.1 θ 0) p * c p) =
      ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((∑' k : ℕ, c (j, k) * Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
         (∑' l : ℕ, (K_op D A c) (j, l) * Complex.exp ((l : ℂ) * (θ : ℂ) * I))) := by
  have hsum_all := phi_mul_summable_boundary D A c hc_l1 j θ
  rw [hsum_all.tsum_prod, tsum_fintype,
    ← Finset.add_sum_erase Finset.univ
      (fun i => ∑' k : ℕ, phi_entry D A (radialPoint D j.1 θ 0) (i, k) * c (i, k))
      (Finset.mem_univ j)]
  have hdiag : (∑' k : ℕ, phi_entry D A (radialPoint D j.1 θ 0) (j, k) * c (j, k)) =
      ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑' k : ℕ, c (j, k) * Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
    rw [← tsum_mul_left]
    refine tsum_congr fun k => ?_
    rw [phi_entry_boundary_diag D A j k θ]
    ring
  have hoff_each : ∀ i ∈ Finset.univ.erase j,
      (∑' k : ℕ, phi_entry D A (radialPoint D j.1 θ 0) (i, k) * c (i, k)) =
      ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑' l : ℕ, (∑' k : ℕ, K_entry D A ((j, l), (i, k)) * c (i, k)) *
          Complex.exp ((l : ℂ) * (θ : ℂ) * I) := fun i hi =>
    boundary_eval_offdiag_each D A c (fun h => Finset.ne_of_mem_erase hi (Subtype.ext h.symm)) θ
  have hoff_sum_l : ∀ i ∈ Finset.univ.erase j,
      Summable (fun l : ℕ =>
        (∑' k : ℕ, K_entry D A ((j, l), (i, k)) * c (i, k)) *
          Complex.exp ((l : ℂ) * (θ : ℂ) * I)) := fun i hi =>
    boundary_eval_offdiag_summable D A c (fun h => Finset.ne_of_mem_erase hi (Subtype.ext h.symm)) θ
  have hoff_total :
      (∑ i ∈ Finset.univ.erase j,
        ∑' k : ℕ, phi_entry D A (radialPoint D j.1 θ 0) (i, k) * c (i, k)) =
      ((D.radius j.1 ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ∑' l : ℕ, (K_op D A c) (j, l) * Complex.exp ((l : ℂ) * (θ : ℂ) * I) := by
    rw [Finset.sum_congr rfl hoff_each, ← Finset.mul_sum, ← Summable.tsum_finsetSum hoff_sum_l]
    congr 1
    refine tsum_congr fun l => ?_
    rw [← Finset.sum_mul]
    congr 1
    rw [K_op_apply, (K_op_summable_row D A c (j, l)).tsum_prod, tsum_fintype,
      ← Finset.add_sum_erase Finset.univ (fun i => ∑' k : ℕ, K_entry D A ((j, l), (i, k)) * c (i, k))
        (Finset.mem_univ j)]
    have hzero : (∑' k : ℕ, K_entry D A ((j, l), (j, k)) * c (j, k)) = 0 := by
      simp [K_entry]
    rw [hzero, zero_add]
  rw [hdiag, hoff_total, mul_add]

/-- Boundary Fourier expansion of `H_hl D A` at `ζ = radialPoint D j θ 0`. -/
lemma H_hl_boundary_fourier {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    H_hl D A (radialPoint D j θ 0) =
      ((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((∑' k : ℕ, u_vec D A (⟨j, hj⟩, k) * Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
         (∑' l : ℕ, (K_op D A (u_vec D A)) (⟨j, hj⟩, l) * Complex.exp ((l : ℂ) * (θ : ℂ) * I))) := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hl1 : ∀ i : { i : Fin n // i ∈ A }, Summable (fun k : ℕ => ‖u_vec D A (i, k)‖) :=
    fun i => exp_decay_fiber_l1 hlam1 (u_vec_scaled_memLp D A hlam1 hlam_sep) i
  exact boundary_eval_fourier D A (u_vec D A) hl1 ⟨j, hj⟩ θ

/-- Boundary Fourier expansion of `q_hl D A` at `ζ = radialPoint D j θ 0`. -/
lemma q_hl_boundary_fourier {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    q_hl D A (radialPoint D j θ 0) =
      ((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((∑' k : ℕ, starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) *
            Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
         (∑' l : ℕ, starRingEnd ℂ (u_vec D A (⟨j, hj⟩, l)) *
            Complex.exp ((l : ℂ) * (θ : ℂ) * I))) := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hl1_Ku : ∀ i : { i : Fin n // i ∈ A },
      Summable (fun k : ℕ => ‖(lp2Conj (K_op D A (u_vec D A))) (i, k)‖) :=
    fun i => exp_decay_fiber_l1 hlam1 (conj_Ku_scaled_memLp D A hlam1 hlam_sep) i
  have hl1_u : Summable (fun l : ℕ => ‖u_vec D A (⟨j, hj⟩, l)‖) :=
    exp_decay_fiber_l1 hlam1 (u_vec_scaled_memLp D A hlam1 hlam_sep) ⟨j, hj⟩
  have hq_exp := boundary_eval_fourier D A (lp2Conj (K_op D A (u_vec D A))) hl1_Ku ⟨j, hj⟩ θ
  rw [q_hl]
  have heq : (∑' p : DiskIdx n A, phi_entry D A (radialPoint D j θ 0) p *
      starRingEnd ℂ (K_op D A (u_vec D A) p)) =
      ∑' p : DiskIdx n A, phi_entry D A (radialPoint D j θ 0) p *
        (lp2Conj (K_op D A (u_vec D A))) p := rfl
  rw [heq, hq_exp, K_op_conj_Ku D A]
  have hsum_u : Summable (fun l : ℕ =>
      starRingEnd ℂ (u_vec D A (⟨j, hj⟩, l)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I)) := by
    refine Summable.of_norm (hl1_u.congr fun l => ?_)
    have hexp1 : ‖Complex.exp ((l : ℂ) * (θ : ℂ) * I)‖ = 1 := by
      rw [show (l : ℂ) * (θ : ℂ) * I = (((l : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    simp only [norm_mul, RCLike.norm_conj, hexp1, mul_one]
  have hsum_v : Summable (fun l : ℕ =>
      starRingEnd ℂ (v_vec D A (⟨j, hj⟩, l)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I)) := by
    refine summable_of_ne_finset_zero (s := {0}) fun l hl => ?_
    have hl0 : l ≠ 0 := Finset.notMem_singleton.mp hl
    simp [v_vec_apply, hl0]
  have hv_eval : (∑' l : ℕ, starRingEnd ℂ (v_vec D A (⟨j, hj⟩, l)) *
      Complex.exp ((l : ℂ) * (θ : ℂ) * I)) = (Real.sqrt (D.radius j) : ℂ) := by
    rw [tsum_eq_single (0 : ℕ) (fun l hl => by simp [v_vec_apply, hl])]
    simp [v_vec_apply]
  have hsplit : (∑' l : ℕ, (lp2Conj (u_vec D A) - lp2Conj (v_vec D A)) (⟨j, hj⟩, l) *
      Complex.exp ((l : ℂ) * (θ : ℂ) * I)) =
      (∑' l : ℕ, starRingEnd ℂ (u_vec D A (⟨j, hj⟩, l)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I)) -
        (Real.sqrt (D.radius j) : ℂ) := by
    have hfun : (fun l : ℕ => (lp2Conj (u_vec D A) - lp2Conj (v_vec D A)) (⟨j, hj⟩, l) *
        Complex.exp ((l : ℂ) * (θ : ℂ) * I)) =
        fun l => starRingEnd ℂ (u_vec D A (⟨j, hj⟩, l)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I) -
          starRingEnd ℂ (v_vec D A (⟨j, hj⟩, l)) * Complex.exp ((l : ℂ) * (θ : ℂ) * I) := by
      funext l
      simp only [lp.coeFn_sub, Pi.sub_apply, lp2Conj_apply]
      ring
    rw [hfun, hsum_u.tsum_sub hsum_v, hv_eval]
  rw [hsplit]
  have hcancel : ((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sqrt (D.radius j) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add (D.radius_pos j)]
    norm_num
  calc
    1 + ((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        ((∑' k : ℕ, (lp2Conj (K_op D A (u_vec D A))) (⟨j, hj⟩, k) *
            Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
          ((∑' l : ℕ, starRingEnd ℂ (u_vec D A (⟨j, hj⟩, l)) *
            Complex.exp ((l : ℂ) * (θ : ℂ) * I)) - (Real.sqrt (D.radius j) : ℂ)))
        = (1 - ((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sqrt (D.radius j) : ℂ)) +
          ((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
            ((∑' k : ℕ, starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) *
                Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
              (∑' l : ℕ, starRingEnd ℂ (u_vec D A (⟨j, hj⟩, l)) *
                Complex.exp ((l : ℂ) * (θ : ℂ) * I))) := by
          simp only [lp2Conj_apply]
          ring
    _ = ((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((∑' k : ℕ, starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, k)) *
              Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) +
            (∑' l : ℕ, starRingEnd ℂ (u_vec D A (⟨j, hj⟩, l)) *
              Complex.exp ((l : ℂ) * (θ : ℂ) * I))) := by
          rw [hcancel, sub_self, zero_add]

/-- **Boundary Szegő–Garabedian adjoint relation**:
on every boundary point `ζ = radialPoint D j θ 0` (`j ∈ A`),
`conj (H_hl D A ζ) = -i * q_hl D A ζ * (i * e^{iθ}) = e^{iθ} * q_hl D A ζ`. -/
theorem H_hl_q_hl_boundary_adj {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    starRingEnd ℂ (H_hl D A (radialPoint D j θ 0)) =
      -Complex.I * q_hl D A (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * I)) := by
  have hphase : -Complex.I * q_hl D A (radialPoint D j θ 0) *
      (Complex.I * Complex.exp ((θ : ℂ) * I)) =
      Complex.exp ((θ : ℂ) * I) * q_hl D A (radialPoint D j θ 0) := by
    calc
      -Complex.I * q_hl D A (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * I))
          = -(Complex.I * Complex.I) * Complex.exp ((θ : ℂ) * I) *
              q_hl D A (radialPoint D j θ 0) := by ring
      _ = Complex.exp ((θ : ℂ) * I) * q_hl D A (radialPoint D j θ 0) := by
          rw [Complex.I_mul_I]; ring
  rw [hphase, H_hl_boundary_fourier D A hj θ, q_hl_boundary_fourier D A hj θ]
  simp only [map_mul, map_add, Complex.conj_ofReal]
  have hconj1 : starRingEnd ℂ (∑' k : ℕ, u_vec D A (⟨j, hj⟩, k) *
      Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) =
      Complex.exp ((θ : ℂ) * I) *
        ∑' k : ℕ, starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k)) * Complex.exp ((k : ℂ) * (θ : ℂ) * I) := by
    have hmap : starRingEnd ℂ (∑' k : ℕ, u_vec D A (⟨j, hj⟩, k) *
        Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) =
        ∑' k : ℕ, starRingEnd ℂ (u_vec D A (⟨j, hj⟩, k) *
          Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)) :=
      Complex.conjCLE.map_tsum
    rw [hmap, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have harg : starRingEnd ℂ (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I) =
        ((θ : ℂ) * I) + ((k : ℂ) * (θ : ℂ) * I) := by
      simp only [map_mul, map_neg, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [map_mul, ← Complex.exp_conj, harg, Complex.exp_add]
    ring
  have hconj2 : starRingEnd ℂ (∑' l : ℕ, (K_op D A (u_vec D A)) (⟨j, hj⟩, l) *
      Complex.exp ((l : ℂ) * (θ : ℂ) * I)) =
      Complex.exp ((θ : ℂ) * I) *
        ∑' l : ℕ, starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, l)) *
          Complex.exp (-((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
    have hmap : starRingEnd ℂ (∑' l : ℕ, (K_op D A (u_vec D A)) (⟨j, hj⟩, l) *
        Complex.exp ((l : ℂ) * (θ : ℂ) * I)) =
        ∑' l : ℕ, starRingEnd ℂ ((K_op D A (u_vec D A)) (⟨j, hj⟩, l) *
          Complex.exp ((l : ℂ) * (θ : ℂ) * I)) :=
      Complex.conjCLE.map_tsum
    rw [hmap, ← tsum_mul_left]
    refine tsum_congr fun l => ?_
    have harg : starRingEnd ℂ ((l : ℂ) * (θ : ℂ) * I) =
        ((θ : ℂ) * I) + (-((l + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
      simp only [map_mul, map_natCast, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      ring
    rw [map_mul, ← Complex.exp_conj, harg, Complex.exp_add]
    ring
  rw [hconj1, hconj2]
  ring

/-- **Boundary vanishing of the Szegő–Garabedian defect**: `Psi_hl D A (radialPoint D j θ 0) = 0`
for every `j ∈ A` and every `θ : ℝ`. -/
theorem Psi_hl_boundary_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    Psi_hl D A (radialPoint D j θ 0) = 0 := by
  have hadj := H_hl_q_hl_boundary_adj D A hj θ
  have hnorm : ‖H_hl D A (radialPoint D j θ 0)‖ = ‖q_hl D A (radialPoint D j θ 0)‖ := by
    calc
      ‖H_hl D A (radialPoint D j θ 0)‖ = ‖starRingEnd ℂ (H_hl D A (radialPoint D j θ 0))‖ :=
        (RCLike.norm_conj _).symm
      _ = ‖-Complex.I * q_hl D A (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * I))‖ := by
        rw [hadj]
      _ = ‖q_hl D A (radialPoint D j θ 0)‖ := by
        simp only [norm_mul, norm_neg, Complex.norm_I, Complex.norm_exp_ofReal_mul_I, one_mul,
          mul_one]
  rw [Psi_hl, hnorm, sub_self]

/-!
## Section 7: Disk-Nucleation Convergence (`Psi_hl_tendsto_zero`, Lemma 6.2(1))
-/

section DiskNucleation

/-- Zero-padding entry map from `DiskIdx n A` to `DiskIdx n (insert i A)`. -/
private def embedEntry {n : ℕ} {A : Finset (Fin n)} (i : Fin n) (x : DiskHilbert n A)
    (q : DiskIdx n (insert i A)) : ℂ :=
  if h : q.1.1 ∈ A then x (⟨q.1.1, h⟩, q.2) else 0

private lemma embedEntry_memLp {n : ℕ} {A : Finset (Fin n)} (i : Fin n) (x : DiskHilbert n A) :
    Memℓp (embedEntry i x) 2 := by
  rw [lp2_memLp_iff]
  refine (summable_prod_of_fintype_nonneg
    (f := fun q : DiskIdx n (insert i A) => ‖embedEntry i x q‖ ^ 2)
    (fun _ => sq_nonneg _) fun j => ?_).1
  by_cases hj : j.1 ∈ A
  · have heq : (fun k : ℕ => ‖embedEntry i x (j, k)‖ ^ 2) =
        fun k => ‖x (⟨j.1, hj⟩, k)‖ ^ 2 := by
      funext k
      simp [embedEntry, hj]
    rw [heq]
    exact (lp2_summable_norm_sq x).prod_factor ⟨j.1, hj⟩
  · have hzero : (fun k : ℕ => ‖embedEntry i x (j, k)‖ ^ 2) = fun _ => (0 : ℝ) := by
      funext k
      simp [embedEntry, hj]
    rw [hzero]
    exact summable_zero

/-- Isometric zero-padding embedding `DiskHilbert n A → DiskHilbert n (insert i A)`. -/
private def embedHilbert {n : ℕ} {A : Finset (Fin n)} (i : Fin n) (x : DiskHilbert n A) :
    DiskHilbert n (insert i A) :=
  ⟨embedEntry i x, embedEntry_memLp i x⟩

private lemma embedHilbert_apply {n : ℕ} {A : Finset (Fin n)} (i : Fin n) (x : DiskHilbert n A)
    (q : DiskIdx n (insert i A)) :
    embedHilbert i x q = if h : q.1.1 ∈ A then x (⟨q.1.1, h⟩, q.2) else 0 := rfl

private lemma embedHilbert_conj {n : ℕ} {A : Finset (Fin n)} (i : Fin n) (x : DiskHilbert n A) :
    lp2Conj (embedHilbert i x) = embedHilbert i (lp2Conj x) := by
  ext q
  simp only [lp2Conj_apply, embedHilbert_apply]
  split_ifs with h
  · rfl
  · simp

private lemma embedHilbert_inner {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A)
    (x y : DiskHilbert n A) :
    ⟪embedHilbert i x, embedHilbert i y⟫_ℂ = ⟪x, y⟫_ℂ := by
  rw [lp2_inner_eq_tsum, lp2_inner_eq_tsum]
  have h1 : Summable (fun q : DiskIdx n (insert i A) =>
      starRingEnd ℂ (embedHilbert i x q) * embedHilbert i y q) :=
    (lp2_summable_mul (lp2Conj (embedHilbert i x)) (embedHilbert i y)).of_norm
  have h2 : Summable (fun p : DiskIdx n A => starRingEnd ℂ (x p) * y p) :=
    (lp2_summable_mul (lp2Conj x) y).of_norm
  rw [h1.tsum_prod, tsum_fintype, h2.tsum_prod, tsum_fintype]
  let i' : { j : Fin n // j ∈ insert i A } := ⟨i, Finset.mem_insert_self i A⟩
  rw [← Finset.add_sum_erase Finset.univ
    (fun j : { j : Fin n // j ∈ insert i A } =>
      ∑' k : ℕ, starRingEnd ℂ (embedHilbert i x (j, k)) * embedHilbert i y (j, k))
    (Finset.mem_univ i')]
  have hi0 : (∑' k : ℕ, starRingEnd ℂ (embedHilbert i x (i', k)) * embedHilbert i y (i', k)) = 0 := by
    simp [i', embedHilbert_apply, hi]
  rw [hi0, zero_add]
  refine Finset.sum_bij (fun j hj => ⟨j.1, ?_⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
  · have hne : j ≠ i' := Finset.ne_of_mem_erase hj
    rcases Finset.mem_insert.mp j.2 with hji | hjA
    · exact absurd (Subtype.ext hji) hne
    · exact hjA
  · intro j₁ _ j₂ _ heq
    exact Subtype.ext (Subtype.mk.inj heq)
  · intro j _
    refine ⟨⟨j.1, Finset.mem_insert_of_mem j.2⟩, ?_, Subtype.ext rfl⟩
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
    intro heq
    have hval : j.1 = i := congr_arg Subtype.val heq
    exact hi (hval ▸ j.2)
  · intro j hj
    have hne : j ≠ i' := Finset.ne_of_mem_erase hj
    have hjA : j.1 ∈ A := by
      rcases Finset.mem_insert.mp j.2 with hji | hjA
      · exact absurd (Subtype.ext hji) hne
      · exact hjA
    refine tsum_congr fun k => ?_
    simp only [embedHilbert_apply, hjA, ↓reduceDIte]

private lemma embedHilbert_norm {n : ℕ} {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A)
    (x : DiskHilbert n A) :
    ‖embedHilbert i x‖ = ‖x‖ := by
  have h1 : (‖embedHilbert i x‖ : ℂ) ^ 2 = (‖x‖ : ℂ) ^ 2 := by
    have hinner := embedHilbert_inner hi x x
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    simpa only [Complex.coe_algebraMap] using hinner
  have hsqR : ‖embedHilbert i x‖ ^ 2 = ‖x‖ ^ 2 := by exact_mod_cast h1
  nlinarith [norm_nonneg (embedHilbert i x), norm_nonneg x]

/-- Zero-padded Hardy–Laurent kernel on `insert i A` supported on `A × A`. -/
private def K_embed_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) :
    DiskIdx n (insert i A) × DiskIdx n (insert i A) → ℂ
  | ((j, l), (m, k)) =>
    if hj : j.1 ∈ A then
      if hm : m.1 ∈ A then K_entry D A ((⟨j.1, hj⟩, l), (⟨m.1, hm⟩, k))
      else 0
    else 0

private lemma K_embed_entry_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) :
    Summable (fun p : DiskIdx n (insert i A) × DiskIdx n (insert i A) =>
      ‖K_embed_entry D A i p‖ ^ 2) := by
  rw [← (diskIdxProdEquiv n (insert i A)).summable_iff]
  refine (summable_prod_of_fintype_nonneg
    (f := fun p => ‖K_embed_entry D A i (diskIdxProdEquiv n (insert i A) p)‖ ^ 2)
    (fun _ => sq_nonneg _) fun jm => ?_).1
  rcases jm with ⟨j, m⟩
  by_cases hj : j.1 ∈ A
  · by_cases hm : m.1 ∈ A
    · by_cases hjm : j.1 = m.1
      · have hzero : (fun kl : ℕ × ℕ =>
            ‖K_embed_entry D A i (diskIdxProdEquiv n (insert i A) ((j, m), kl))‖ ^ 2) =
            fun _ => (0 : ℝ) := by
          funext ⟨k, l⟩
          simp [diskIdxProdEquiv_apply, K_embed_entry, hm, K_entry, hjm]
        rw [hzero]
        exact summable_zero
      · have heq : (fun kl : ℕ × ℕ =>
            ‖K_embed_entry D A i (diskIdxProdEquiv n (insert i A) ((j, m), kl))‖ ^ 2) =
            fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center j.1) (D.center m.1)
              (D.radius m.1) (D.radius j.1)‖ ^ 2 := by
          funext ⟨k, l⟩
          simp [diskIdxProdEquiv_apply, K_embed_entry, hj, hm, K_entry, hjm]
        rw [heq]
        have hsep : D.radius m.1 + D.radius j.1 < dist (D.center j.1) (D.center m.1) := by
          rw [add_comm]
          exact D.disjoint j.1 m.1 hjm
        exact (hlEntry_sq_summable_and_le (D.radius_pos m.1) (D.radius_pos j.1) hsep).1
    · have hzero : (fun kl : ℕ × ℕ =>
          ‖K_embed_entry D A i (diskIdxProdEquiv n (insert i A) ((j, m), kl))‖ ^ 2) =
          fun _ => (0 : ℝ) := by
        funext ⟨k, l⟩
        simp [diskIdxProdEquiv_apply, K_embed_entry, hj, hm]
      rw [hzero]
      exact summable_zero
  · have hzero : (fun kl : ℕ × ℕ =>
        ‖K_embed_entry D A i (diskIdxProdEquiv n (insert i A) ((j, m), kl))‖ ^ 2) =
        fun _ => (0 : ℝ) := by
      funext ⟨k, l⟩
      simp [diskIdxProdEquiv_apply, K_embed_entry, hj]
    rw [hzero]
    exact summable_zero

private def K_embed_op {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) :
    DiskHilbert n (insert i A) →L[ℂ] DiskHilbert n (insert i A) :=
  hsOp (K_embed_entry D A i) (K_embed_entry_hs D A i)

private lemma K_embed_op_embed {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) (x : DiskHilbert n A) :
    K_embed_op D A i (embedHilbert i x) = embedHilbert i (K_op D A x) := by
  ext ⟨j, l⟩
  rw [K_embed_op, hsOp_apply, embedHilbert_apply]
  by_cases hj : j.1 ∈ A
  · simp only [hj, ↓reduceDIte, K_op_apply]
    have hsum1 : Summable (fun mk : DiskIdx n (insert i A) =>
        K_embed_entry D A i ((j, l), mk) * embedHilbert i x mk) :=
      (lp2_summable_mul (lp2Conj (hsRowLp (K_embed_entry D A i) (K_embed_entry_hs D A i) (j, l)))
        (embedHilbert i x)).of_norm.congr fun mk => by simp [hsRowLp]
    have hsum2 : Summable (fun mk : DiskIdx n A => K_entry D A ((⟨j.1, hj⟩, l), mk) * x mk) :=
      K_op_summable_row D A x (⟨j.1, hj⟩, l)
    rw [hsum1.tsum_prod, tsum_fintype, hsum2.tsum_prod, tsum_fintype]
    let i' : { m : Fin n // m ∈ insert i A } := ⟨i, Finset.mem_insert_self i A⟩
    rw [← Finset.add_sum_erase Finset.univ
      (fun m : { m : Fin n // m ∈ insert i A } =>
        ∑' k : ℕ, K_embed_entry D A i ((j, l), (m, k)) * embedHilbert i x (m, k))
      (Finset.mem_univ i')]
    have hi0 : (∑' k : ℕ, K_embed_entry D A i ((j, l), (i', k)) * embedHilbert i x (i', k)) = 0 := by
      simp [i', K_embed_entry, hi]
    rw [hi0, zero_add]
    refine Finset.sum_bij (fun m hm => ⟨m.1, ?_⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · rcases Finset.mem_insert.mp m.2 with hmi | hmA
      · exact absurd (Subtype.ext hmi) (Finset.ne_of_mem_erase hm)
      · exact hmA
    · intro m₁ _ m₂ _ heq
      exact Subtype.ext (Subtype.mk.inj heq)
    · intro m _
      refine ⟨⟨m.1, Finset.mem_insert_of_mem m.2⟩, ?_, Subtype.ext rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hval : m.1 = i := congr_arg Subtype.val heq
      exact hi (hval ▸ m.2)
    · intro m hm
      have hmA : m.1 ∈ A := by
        rcases Finset.mem_insert.mp m.2 with hmi | hmA
        · exact absurd (Subtype.ext hmi) (Finset.ne_of_mem_erase hm)
        · exact hmA
      refine tsum_congr fun k => ?_
      simp only [K_embed_entry, embedHilbert_apply, hj, hmA, ↓reduceDIte]
  · simp only [hj, ↓reduceDIte]
    have hzero : ∀ mk : DiskIdx n (insert i A),
        K_embed_entry D A i ((j, l), mk) * embedHilbert i x mk = 0 := fun mk => by
      simp [K_embed_entry, hj]
    simp [hzero]

private lemma K_embed_op_adjoint_embed {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) (x : DiskHilbert n A) :
    (K_embed_op D A i).adjoint (embedHilbert i x) = embedHilbert i ((K_op D A).adjoint x) := by
  ext ⟨j, l⟩
  rw [K_embed_op, hsOp_adjoint_apply, embedHilbert_apply]
  by_cases hj : j.1 ∈ A
  · simp only [hj, ↓reduceDIte, K_op_adjoint_apply]
    have hsum1 : Summable (fun mk : DiskIdx n (insert i A) =>
        starRingEnd ℂ (K_embed_entry D A i (mk, (j, l))) * embedHilbert i x mk) := by
      have hG' := hs_adjoint_kernel_summable (K_embed_entry_hs D A i)
      exact (lp2_summable_mul (lp2Conj (hsRowLp _ hG' (j, l))) (embedHilbert i x)).of_norm.congr
        fun mk => by simp [hsRowLp]
    have hsum2 : Summable (fun mk : DiskIdx n A =>
        starRingEnd ℂ (K_entry D A (mk, (⟨j.1, hj⟩, l))) * x mk) := by
      have hG' := hs_adjoint_kernel_summable (K_entry_hs D A)
      exact (lp2_summable_mul (lp2Conj (hsRowLp _ hG' (⟨j.1, hj⟩, l))) x).of_norm.congr
        fun mk => by simp [hsRowLp]
    rw [hsum1.tsum_prod, tsum_fintype, hsum2.tsum_prod, tsum_fintype]
    let i' : { m : Fin n // m ∈ insert i A } := ⟨i, Finset.mem_insert_self i A⟩
    rw [← Finset.add_sum_erase Finset.univ
      (fun m : { m : Fin n // m ∈ insert i A } =>
        ∑' k : ℕ, starRingEnd ℂ (K_embed_entry D A i ((m, k), (j, l))) * embedHilbert i x (m, k))
      (Finset.mem_univ i')]
    have hi0 : (∑' k : ℕ,
        starRingEnd ℂ (K_embed_entry D A i ((i', k), (j, l))) * embedHilbert i x (i', k)) = 0 := by
      simp [i', K_embed_entry, hi]
    rw [hi0, zero_add]
    refine Finset.sum_bij (fun m hm => ⟨m.1, ?_⟩) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · rcases Finset.mem_insert.mp m.2 with hmi | hmA
      · exact absurd (Subtype.ext hmi) (Finset.ne_of_mem_erase hm)
      · exact hmA
    · intro m₁ _ m₂ _ heq
      exact Subtype.ext (Subtype.mk.inj heq)
    · intro m _
      refine ⟨⟨m.1, Finset.mem_insert_of_mem m.2⟩, ?_, Subtype.ext rfl⟩
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
      intro heq
      have hval : m.1 = i := congr_arg Subtype.val heq
      exact hi (hval ▸ m.2)
    · intro m hm
      have hmA : m.1 ∈ A := by
        rcases Finset.mem_insert.mp m.2 with hmi | hmA
        · exact absurd (Subtype.ext hmi) (Finset.ne_of_mem_erase hm)
        · exact hmA
      refine tsum_congr fun k => ?_
      simp only [K_embed_entry, embedHilbert_apply, hj, hmA, ↓reduceDIte]
  · simp only [hj, ↓reduceDIte]
    have hzero : ∀ mk : DiskIdx n (insert i A),
        starRingEnd ℂ (K_embed_entry D A i (mk, (j, l))) * embedHilbert i x mk = 0 := fun mk => by
      simp [K_embed_entry, hj]
    simp [hzero]

private lemma B_embed_u_vec {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) :
    oneAddAdjointComp (K_embed_op D A i) (embedHilbert i (u_vec D A)) =
      embedHilbert i (v_vec D A) := by
  have hB : u_vec D A + (K_op D A).adjoint (K_op D A (u_vec D A)) = v_vec D A := by
    simpa [B_op_def, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply] using
      B_op_u_vec D A
  rw [oneAddAdjointComp, add_apply, ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_apply,
    K_embed_op_embed D hi, K_embed_op_adjoint_embed D hi]
  ext q
  simp only [lp.coeFn_add, Pi.add_apply, embedHilbert_apply]
  split_ifs with h
  · have hq := congr_arg (fun y : DiskHilbert n A => y (⟨q.1.1, h⟩, q.2)) hB
    simpa only [lp.coeFn_add, Pi.add_apply] using hq
  · simp

/-- Uniform `O(√ε)` Hilbert–Schmidt operator-norm bound for `K_op D_ε (insert i A) - K_embed_op D A i`. -/
private lemma exists_K_diff_norm_le {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ε : ℝ) (hpos : 0 < ε) (hle : ε ≤ D.radius i),
        ‖K_op (D.withRadiusLe i ε hpos hle) (insert i A) - K_embed_op D A i‖ ≤
          Real.sqrt (C * ε) := by
  let blockConst : { j : Fin n // j ∈ insert i A } × { m : Fin n // m ∈ insert i A } → ℝ :=
    fun jm =>
      if jm.1.1 = jm.2.1 then 0
      else if jm.1.1 = i then
        D.radius jm.2.1 / ((dist (D.center i) (D.center jm.2.1) - D.radius i) ^ 2 -
          D.radius jm.2.1 ^ 2)
      else if jm.2.1 = i then
        D.radius jm.1.1 / ((dist (D.center jm.1.1) (D.center i) - D.radius jm.1.1) ^ 2 -
          D.radius i ^ 2)
      else 0
  have hbc_nonneg : ∀ jm, 0 ≤ blockConst jm := by
    intro ⟨j, m⟩
    dsimp only [blockConst]
    split_ifs with hjm hji hmi
    · exact le_rfl
    · have hne : i ≠ m.1 := fun h => hjm (hji.trans h)
      have hsep := D.disjoint i m.1 hne
      have hden : 0 < (dist (D.center i) (D.center m.1) - D.radius i) ^ 2 - D.radius m.1 ^ 2 := by
        nlinarith [D.radius_pos i, D.radius_pos m.1]
      exact div_nonneg (D.radius_pos m.1).le hden.le
    · have hne : j.1 ≠ i := hji
      have hsep := D.disjoint j.1 i hne
      have hden : 0 < (dist (D.center j.1) (D.center i) - D.radius j.1) ^ 2 - D.radius i ^ 2 := by
        nlinarith [D.radius_pos j.1, D.radius_pos i]
      exact div_nonneg (D.radius_pos j.1).le hden.le
    · exact le_rfl
  refine ⟨∑ jm : { j : Fin n // j ∈ insert i A } × { m : Fin n // m ∈ insert i A }, blockConst jm,
    Finset.sum_nonneg fun jm _ => hbc_nonneg jm, fun ε hpos hle => ?_⟩
  set Dε := D.withRadiusLe i ε hpos hle
  rw [K_op, K_embed_op, hsOp_sub]
  refine le_trans (hsOp_norm_le _ _) (Real.sqrt_le_sqrt ?_)
  have hsum_eq : (∑' p : DiskIdx n (insert i A) × DiskIdx n (insert i A),
      ‖K_entry Dε (insert i A) p - K_embed_entry D A i p‖ ^ 2) =
      ∑ jm : { j : Fin n // j ∈ insert i A } × { m : Fin n // m ∈ insert i A },
        ∑' kl : ℕ × ℕ,
          ‖K_entry Dε (insert i A) (diskIdxProdEquiv n (insert i A) (jm, kl)) -
            K_embed_entry D A i (diskIdxProdEquiv n (insert i A) (jm, kl))‖ ^ 2 := by
    rw [← (diskIdxProdEquiv n (insert i A)).tsum_eq]
    exact (summable_prod_of_fintype_nonneg
      (f := fun p =>
        ‖K_entry Dε (insert i A) (diskIdxProdEquiv n (insert i A) p) -
          K_embed_entry D A i (diskIdxProdEquiv n (insert i A) p)‖ ^ 2)
      (fun _ => sq_nonneg _)
      (fun jm =>
        ((hs_sub_summable (K_entry_hs Dε (insert i A)) (K_embed_entry_hs D A i)).comp_injective
          (diskIdxProdEquiv n (insert i A)).injective).prod_factor jm)).2
  rw [hsum_eq, Finset.sum_mul]
  refine Finset.sum_le_sum fun ⟨j, m⟩ _ => ?_
  by_cases hjm : j.1 = m.1
  · have hzero : ∀ kl : ℕ × ℕ,
        ‖K_entry Dε (insert i A) (diskIdxProdEquiv n (insert i A) ((j, m), kl)) -
          K_embed_entry D A i (diskIdxProdEquiv n (insert i A) ((j, m), kl))‖ ^ 2 = 0 := by
      rintro ⟨k, l⟩
      rw [diskIdxProdEquiv_apply]
      simp only [K_entry, K_embed_entry, hjm, ↓reduceIte]
      split_ifs <;> simp
    have hbc0 : blockConst (j, m) = 0 := by dsimp only [blockConst]; simp only [hjm, ↓reduceIte]
    simp only [hzero, tsum_zero, hbc0, zero_mul, le_refl]
  · by_cases hji : j.1 = i
    · have hm_ne : m.1 ≠ i := fun h => hjm (hji.trans h.symm)
      have him_ne : i ≠ m.1 := Ne.symm hm_ne
      have hterm : (fun kl : ℕ × ℕ =>
          ‖K_entry Dε (insert i A) (diskIdxProdEquiv n (insert i A) ((j, m), kl)) -
            K_embed_entry D A i (diskIdxProdEquiv n (insert i A) ((j, m), kl))‖ ^ 2) =
          fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center i) (D.center m.1)
            (D.radius m.1) ε‖ ^ 2 := by
        funext ⟨k, l⟩
        rw [diskIdxProdEquiv_apply]
        simp only [K_entry, K_embed_entry, hji, him_ne, hi, ↓reduceIte, ↓reduceDIte, sub_zero,
          Dε, DiskFamily.withRadiusLe, Function.update_self, Function.update_of_ne hm_ne]
      rw [hterm]
      have hsep0 : D.radius m.1 + D.radius i < dist (D.center i) (D.center m.1) := by
        rw [add_comm]
        exact D.disjoint i m.1 him_ne
      have hsep : D.radius m.1 + ε < dist (D.center i) (D.center m.1) := by linarith
      have hbound := (hlEntry_sq_summable_and_le (D.radius_pos m.1) hpos hsep).2
      refine le_trans hbound ?_
      dsimp only [blockConst]
      simp only [hji, him_ne, ↓reduceIte]
      have hden_pos : 0 < (dist (D.center i) (D.center m.1) - D.radius i) ^ 2 - D.radius m.1 ^ 2 := by
        nlinarith [D.radius_pos i, D.radius_pos m.1]
      have hden_le : (dist (D.center i) (D.center m.1) - D.radius i) ^ 2 - D.radius m.1 ^ 2 ≤
          (dist (D.center i) (D.center m.1) - ε) ^ 2 - D.radius m.1 ^ 2 := by
        nlinarith [D.radius_pos m.1]
      rw [div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_left (mul_nonneg (D.radius_pos m.1).le hpos.le) hden_pos hden_le
    · by_cases hmi : m.1 = i
      · have hj_ne : j.1 ≠ i := hji
        have hterm : (fun kl : ℕ × ℕ =>
            ‖K_entry Dε (insert i A) (diskIdxProdEquiv n (insert i A) ((j, m), kl)) -
              K_embed_entry D A i (diskIdxProdEquiv n (insert i A) ((j, m), kl))‖ ^ 2) =
            fun kl => ‖hlEntry (kl.1 + 1) (kl.2 + 1) (D.center j.1) (D.center i)
              ε (D.radius j.1)‖ ^ 2 := by
          funext ⟨k, l⟩
          rw [diskIdxProdEquiv_apply]
          simp only [K_entry, K_embed_entry, hmi, hj_ne, hi, ↓reduceIte, ↓reduceDIte,
            Dε, DiskFamily.withRadiusLe, Function.update_self, Function.update_of_ne hj_ne]
          split_ifs <;> simp
        rw [hterm]
        have hsep0 : D.radius i + D.radius j.1 < dist (D.center j.1) (D.center i) := by
          rw [add_comm]
          exact D.disjoint j.1 i hj_ne
        have hsep : ε + D.radius j.1 < dist (D.center j.1) (D.center i) := by linarith
        have hbound := (hlEntry_sq_summable_and_le hpos (D.radius_pos j.1) hsep).2
        refine le_trans hbound ?_
        dsimp only [blockConst]
        simp only [hmi, hj_ne, ↓reduceIte]
        have hden_pos : 0 < (dist (D.center j.1) (D.center i) - D.radius j.1) ^ 2 - D.radius i ^ 2 := by
          nlinarith [D.radius_pos j.1, D.radius_pos i]
        have hden_le : (dist (D.center j.1) (D.center i) - D.radius j.1) ^ 2 - D.radius i ^ 2 ≤
            (dist (D.center j.1) (D.center i) - D.radius j.1) ^ 2 - ε ^ 2 := by
          nlinarith [D.radius_pos i]
        rw [div_mul_eq_mul_div, mul_comm ε (D.radius j.1)]
        exact div_le_div_of_nonneg_left (mul_nonneg (D.radius_pos j.1).le hpos.le) hden_pos hden_le
      · have hjA : j.1 ∈ A := by
          rcases Finset.mem_insert.mp j.2 with h | h
          · exact absurd h hji
          · exact h
        have hmA : m.1 ∈ A := by
          rcases Finset.mem_insert.mp m.2 with h | h
          · exact absurd h hmi
          · exact h
        have hzero : ∀ kl : ℕ × ℕ,
            ‖K_entry Dε (insert i A) (diskIdxProdEquiv n (insert i A) ((j, m), kl)) -
              K_embed_entry D A i (diskIdxProdEquiv n (insert i A) ((j, m), kl))‖ ^ 2 = 0 := by
          rintro ⟨k, l⟩
          rw [diskIdxProdEquiv_apply]
          simp only [K_entry, K_embed_entry, hjm, hjA, hmA, ↓reduceIte, ↓reduceDIte,
            Dε, DiskFamily.withRadiusLe, Function.update_of_ne hji, Function.update_of_ne hmi,
            sub_self, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
        have hbc0 : blockConst (j, m) = 0 := by
          dsimp only [blockConst]
          simp only [hjm, hji, hmi, ↓reduceIte]
        simp only [hzero, tsum_zero, hbc0, zero_mul, le_refl]

private lemma v_vec_diff_norm {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) (ε : ℝ) (hpos : 0 < ε) (hle : ε ≤ D.radius i) :
    ‖v_vec (D.withRadiusLe i ε hpos hle) (insert i A) - embedHilbert i (v_vec D A)‖ =
      Real.sqrt ε := by
  set Dε := D.withRadiusLe i ε hpos hle
  let q₀ : DiskIdx n (insert i A) := (⟨i, Finset.mem_insert_self i A⟩, 0)
  have hsq : ‖v_vec Dε (insert i A) - embedHilbert i (v_vec D A)‖ ^ 2 = ε := by
    rw [lp2_norm_sq_eq_tsum]
    have hsingle : (∑' q : DiskIdx n (insert i A),
        ‖(v_vec Dε (insert i A) - embedHilbert i (v_vec D A)) q‖ ^ 2) =
        ‖(v_vec Dε (insert i A) - embedHilbert i (v_vec D A)) q₀‖ ^ 2 := by
      refine tsum_eq_single q₀ ?_
      intro q hq
      simp only [lp.coeFn_sub, Pi.sub_apply, v_vec_apply, embedHilbert_apply]
      by_cases hq2 : q.2 = 0
      · have hqi : q.1.1 ≠ i := by
          intro h
          apply hq
          exact Prod.ext (Subtype.ext h) hq2
        have hqA : q.1.1 ∈ A := by
          rcases Finset.mem_insert.mp q.1.2 with h | h
          · exact absurd h hqi
          · exact h
        simp [hq2, hqA, Dε, DiskFamily.withRadiusLe, hqi]
      · simp [hq2]
    rw [hsingle]
    simp only [q₀, lp.coeFn_sub, Pi.sub_apply, v_vec_apply, embedHilbert_apply, hi, ↓reduceIte,
      ↓reduceDIte, sub_zero, Dε, DiskFamily.withRadiusLe, Function.update_self, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt hpos.le]
  nlinarith [norm_nonneg (v_vec Dε (insert i A) - embedHilbert i (v_vec D A)),
    Real.sqrt_nonneg ε, Real.sq_sqrt hpos.le]

private lemma phi_vec_diff_norm_sq {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) {w : ℂ} (hw : w ∉ D.unionSet A)
    (ε : ℝ) (hpos : 0 < ε) (hle : ε ≤ D.radius i) (hεw : ε < dist w (D.center i))
    (hwε : w ∉ (D.withRadiusLe i ε hpos hle).unionSet (insert i A)) :
    ‖phi_vec (D.withRadiusLe i ε hpos hle) (insert i A) w hwε -
      embedHilbert i (phi_vec D A w hw)‖ ^ 2 =
      ε / (dist w (D.center i) ^ 2 - ε ^ 2) := by
  set Dε := D.withRadiusLe i ε hpos hle
  rw [lp2_norm_sq_eq_tsum]
  have hsum : Summable (fun q : DiskIdx n (insert i A) =>
      ‖(phi_vec Dε (insert i A) w hwε - embedHilbert i (phi_vec D A w hw)) q‖ ^ 2) :=
    lp2_summable_norm_sq _
  rw [hsum.tsum_prod, tsum_fintype]
  let i' : { j : Fin n // j ∈ insert i A } := ⟨i, Finset.mem_insert_self i A⟩
  rw [Finset.sum_eq_single i']
  · have hq0 : 0 ≤ (ε / dist w (D.center i)) ^ 2 := sq_nonneg _
    have hd_pos : 0 < dist w (D.center i) := lt_trans hpos hεw
    have hq1 : (ε / dist w (D.center i)) ^ 2 < 1 := by
      have h1 : ε / dist w (D.center i) < 1 := (div_lt_one hd_pos).mpr hεw
      have h0 : 0 ≤ ε / dist w (D.center i) := div_nonneg hpos.le hd_pos.le
      nlinarith
    have hterm : (fun k : ℕ =>
        ‖(phi_vec Dε (insert i A) w hwε - embedHilbert i (phi_vec D A w hw)) (i', k)‖ ^ 2) =
        fun k => (ε / dist w (D.center i) ^ 2) * ((ε / dist w (D.center i)) ^ 2) ^ k := by
      funext k
      simp only [lp.coeFn_sub, Pi.sub_apply, phi_vec_apply, embedHilbert_apply, i', hi,
        ↓reduceDIte, sub_zero]
      have h1 := phi_entry_norm_sq Dε (insert i A) w i' k
      simpa only [Dε, DiskFamily.withRadiusLe, Function.update_self, i'] using h1
    rw [hterm, tsum_mul_left, tsum_geometric_of_lt_one hq0 hq1]
    have hden_pos : 0 < dist w (D.center i) ^ 2 - ε ^ 2 := by nlinarith
    field_simp [hd_pos.ne', hden_pos.ne']
  · intro j _ hji
    have hj_ne : j.1 ≠ i := fun h => hji (Subtype.ext h)
    have hjA : j.1 ∈ A := by
      rcases Finset.mem_insert.mp j.2 with h | h
      · exact absurd h hj_ne
      · exact h
    have hzero : ∀ k : ℕ,
        ‖(phi_vec Dε (insert i A) w hwε - embedHilbert i (phi_vec D A w hw)) (j, k)‖ ^ 2 = 0 := by
      intro k
      simp only [lp.coeFn_sub, Pi.sub_apply, phi_vec_apply, embedHilbert_apply, hjA, ↓reduceDIte,
        phi_entry, Dε, DiskFamily.withRadiusLe, Function.update_of_ne hj_ne, sub_self, norm_zero,
        zero_pow (by norm_num : 2 ≠ 0)]
    simp only [hzero, tsum_zero]
  · intro h
    exact absurd (Finset.mem_univ i') h

private lemma B_op_diff_norm_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (K1 K0 : H →L[ℂ] H) {dK : ℝ} (hdK : ‖K1 - K0‖ ≤ dK) :
    ‖oneAddAdjointComp K1 - oneAddAdjointComp K0‖ ≤ dK * (2 * ‖K0‖ + dK) := by
  have hdecomp : oneAddAdjointComp K1 - oneAddAdjointComp K0 =
      (K1 - K0).adjoint.comp K1 + K0.adjoint.comp (K1 - K0) := by
    apply ContinuousLinearMap.ext
    intro x
    simp only [oneAddAdjointComp, add_apply, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.comp_apply, map_sub]
    abel
  have hK1_le : ‖K1‖ ≤ ‖K0‖ + ‖K1 - K0‖ := by
    have h := norm_add_le (K1 - K0) K0
    rw [sub_add_cancel] at h
    linarith
  have hadj1 : ‖(K1 - K0).adjoint‖ = ‖K1 - K0‖ := ContinuousLinearMap.adjoint.norm_map (K1 - K0)
  have hadj0 : ‖K0.adjoint‖ = ‖K0‖ := ContinuousLinearMap.adjoint.norm_map K0
  rw [hdecomp]
  calc
    ‖(K1 - K0).adjoint.comp K1 + K0.adjoint.comp (K1 - K0)‖
        ≤ ‖(K1 - K0).adjoint.comp K1‖ + ‖K0.adjoint.comp (K1 - K0)‖ := norm_add_le _ _
    _ ≤ ‖(K1 - K0).adjoint‖ * ‖K1‖ + ‖K0.adjoint‖ * ‖K1 - K0‖ :=
        add_le_add (ContinuousLinearMap.opNorm_comp_le _ _)
          (ContinuousLinearMap.opNorm_comp_le _ _)
    _ = ‖K1 - K0‖ * ‖K1‖ + ‖K0‖ * ‖K1 - K0‖ := by rw [hadj1, hadj0]
    _ ≤ ‖K1 - K0‖ * (‖K0‖ + ‖K1 - K0‖) + ‖K0‖ * ‖K1 - K0‖ :=
        add_le_add (mul_le_mul_of_nonneg_left hK1_le (norm_nonneg _)) le_rfl
    _ = ‖K1 - K0‖ * (2 * ‖K0‖ + ‖K1 - K0‖) := by ring
    _ ≤ dK * (2 * ‖K0‖ + dK) := by
        nlinarith [norm_nonneg (K1 - K0), norm_nonneg K0]

private lemma u_vec_and_Ku_diff_le {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) {C_K : ℝ} (ε : ℝ) (hpos : 0 < ε) (hle : ε ≤ D.radius i)
    (hK : ‖K_op (D.withRadiusLe i ε hpos hle) (insert i A) - K_embed_op D A i‖ ≤ Real.sqrt (C_K * ε)) :
    let K0 := K_embed_op D A i
    let u0 := embedHilbert i (u_vec D A)
    let w0 := embedHilbert i (K_op D A (u_vec D A))
    let dK := Real.sqrt (C_K * ε)
    let du := Real.sqrt ε + dK * (2 * ‖K0‖ + dK) * ‖u0‖
    ‖u_vec (D.withRadiusLe i ε hpos hle) (insert i A) - u0‖ ≤ du ∧
    ‖K_op (D.withRadiusLe i ε hpos hle) (insert i A)
        (u_vec (D.withRadiusLe i ε hpos hle) (insert i A)) - w0‖ ≤
      dK * (‖u0‖ + du) + ‖K0‖ * du := by
  set Dε := D.withRadiusLe i ε hpos hle
  set Kε := K_op Dε (insert i A)
  set K0 := K_embed_op D A i
  set uε := u_vec Dε (insert i A)
  set u0 := embedHilbert i (u_vec D A)
  set vε := v_vec Dε (insert i A)
  set v0 := embedHilbert i (v_vec D A)
  set w0 := embedHilbert i (K_op D A (u_vec D A))
  set dK := Real.sqrt (C_K * ε)
  set du := Real.sqrt ε + dK * (2 * ‖K0‖ + dK) * ‖u0‖
  have hBdiff : ‖B_op Dε (insert i A) - oneAddAdjointComp K0‖ ≤ dK * (2 * ‖K0‖ + dK) :=
    B_op_diff_norm_le Kε K0 hK
  have hdu : ‖uε - u0‖ ≤ du := by
    have hres : B_op Dε (insert i A) (uε - u0) =
        (vε - v0) - (B_op Dε (insert i A) - oneAddAdjointComp K0) u0 := by
      rw [map_sub, B_op_u_vec, sub_apply, B_embed_u_vec D hi]
      abel
    calc
      ‖uε - u0‖ ≤ ‖B_op Dε (insert i A) (uε - u0)‖ := norm_le_oneAddAdjointComp Kε (uε - u0)
      _ = ‖(vε - v0) - (B_op Dε (insert i A) - oneAddAdjointComp K0) u0‖ := by rw [hres]
      _ ≤ ‖vε - v0‖ + ‖(B_op Dε (insert i A) - oneAddAdjointComp K0) u0‖ := norm_sub_le _ _
      _ ≤ Real.sqrt ε + ‖B_op Dε (insert i A) - oneAddAdjointComp K0‖ * ‖u0‖ := by
          rw [v_vec_diff_norm D hi ε hpos hle]
          exact add_le_add le_rfl
            (ContinuousLinearMap.le_opNorm (B_op Dε (insert i A) - oneAddAdjointComp K0) u0)
      _ ≤ du := add_le_add le_rfl (mul_le_mul_of_nonneg_right hBdiff (norm_nonneg u0))
  refine ⟨hdu, ?_⟩
  have huε_le : ‖uε‖ ≤ ‖u0‖ + du := by
    have h := norm_add_le (uε - u0) u0
    rw [sub_add_cancel] at h
    linarith
  have hw0_eq : w0 = K0 u0 := (K_embed_op_embed D hi (u_vec D A)).symm
  have hw_split : Kε uε - w0 = (Kε - K0) uε + K0 (uε - u0) := by
    rw [hw0_eq, sub_apply, map_sub]
    abel
  calc
    ‖Kε uε - w0‖ = ‖(Kε - K0) uε + K0 (uε - u0)‖ := by rw [hw_split]
    _ ≤ ‖(Kε - K0) uε‖ + ‖K0 (uε - u0)‖ := norm_add_le _ _
    _ ≤ ‖Kε - K0‖ * ‖uε‖ + ‖K0‖ * ‖uε - u0‖ :=
        add_le_add (ContinuousLinearMap.le_opNorm _ _) (ContinuousLinearMap.le_opNorm _ _)
    _ ≤ dK * (‖u0‖ + du) + ‖K0‖ * du :=
        add_le_add
          (mul_le_mul hK huε_le (norm_nonneg _) (Real.sqrt_nonneg _))
          (mul_le_mul_of_nonneg_left hdu (norm_nonneg _))

/-- **Disk-nucleation convergence (`Psi_hl_tendsto_zero`, Lemma 6.2(1))**:
as the radius `ε` of a newly inserted disk at `z_i` (`i ∉ A`) shrinks to `0⁺`,
`Psi_hl (D.withRadiusLe i ε) (insert i A) w → Psi_hl D A w` for every `w ∉ D.unionSet A`, `w ≠ z_i`. -/
theorem Psi_hl_tendsto_zero {n : ℕ} (D : DiskFamily n) {A : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ A) {w : ℂ} (hw : w ∉ D.unionSet A) (hwi : w ≠ D.center i) :
    Tendsto (fun ε : ℝ =>
        if h : 0 < ε ∧ ε ≤ D.radius i then
          Psi_hl (D.withRadiusLe i ε h.1 h.2) (insert i A) w
        else 0)
      (𝓝[>] 0) (𝓝 (Psi_hl D A w)) := by
  obtain ⟨C_K, _, hCK⟩ := exists_K_diff_norm_le D hi
  let K0 := K_embed_op D A i
  let u0 := embedHilbert i (u_vec D A)
  let w0 := embedHilbert i (K_op D A (u_vec D A))
  let phi0 := embedHilbert i (phi_vec D A w hw)
  have hd_pos : 0 < dist w (D.center i) := dist_pos.mpr hwi
  let δ₀ : ℝ := min (D.radius i) (dist w (D.center i) / 2)
  have hδ₀_pos : 0 < δ₀ := lt_min (D.radius_pos i) (half_pos hd_pos)
  have hIoo : Set.Ioo (0 : ℝ) δ₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ₀_pos
  let dKfun : ℝ → ℝ := fun ε => Real.sqrt (C_K * ε)
  let dufun : ℝ → ℝ := fun ε => Real.sqrt ε + dKfun ε * (2 * ‖K0‖ + dKfun ε) * ‖u0‖
  let dwfun : ℝ → ℝ := fun ε => dKfun ε * (‖u0‖ + dufun ε) + ‖K0‖ * dufun ε
  let dphifun : ℝ → ℝ := fun ε => Real.sqrt (ε / (dist w (D.center i) ^ 2 - ε ^ 2))
  have hdK_cont : ContinuousAt dKfun 0 := (continuousAt_const.mul continuousAt_id).sqrt
  have hdu_cont : ContinuousAt dufun 0 :=
    continuousAt_id.sqrt.add ((hdK_cont.mul (continuousAt_const.add hdK_cont)).mul continuousAt_const)
  have hdw_cont : ContinuousAt dwfun 0 :=
    (hdK_cont.mul (continuousAt_const.add hdu_cont)).add (continuousAt_const.mul hdu_cont)
  have hdphi_cont : ContinuousAt dphifun 0 :=
    (continuousAt_id.div (continuousAt_const.sub (continuousAt_id.pow 2))
      (by simp [hd_pos.ne'])).sqrt
  let boundH : ℝ → ℝ := fun ε => dphifun ε * (‖u0‖ + dufun ε) + ‖phi0‖ * dufun ε
  let boundQ : ℝ → ℝ := fun ε => dphifun ε * (‖w0‖ + dwfun ε) + ‖phi0‖ * dwfun ε
  have hboundH_cont : ContinuousAt boundH 0 :=
    (hdphi_cont.mul (continuousAt_const.add hdu_cont)).add (continuousAt_const.mul hdu_cont)
  have hboundQ_cont : ContinuousAt boundQ 0 :=
    (hdphi_cont.mul (continuousAt_const.add hdw_cont)).add (continuousAt_const.mul hdw_cont)
  have hboundH_zero : boundH 0 = 0 := by simp [boundH, dphifun, dufun, dKfun]
  have hboundQ_zero : boundQ 0 = 0 := by simp [boundQ, dphifun, dwfun, dufun, dKfun]
  have hH_tend : Tendsto (fun ε : ℝ =>
      if h : 0 < ε ∧ ε ≤ D.radius i then
        H_hl (D.withRadiusLe i ε h.1 h.2) (insert i A) w
      else 0) (𝓝[>] 0) (𝓝 (H_hl D A w)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), boundH ε < η :=
      (hboundH_cont.tendsto.eventually (Iio_mem_nhds (by rwa [hboundH_zero]))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hIoo, hlt] with ε hε hblt
    have hpos : 0 < ε := hε.1
    have hle : ε ≤ D.radius i := le_trans hε.2.le (min_le_left _ _)
    have hεw : ε < dist w (D.center i) :=
      lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (by linarith))
    have hcond : 0 < ε ∧ ε ≤ D.radius i := ⟨hpos, hle⟩
    simp only [hcond, and_self, ↓reduceDIte]
    set Dε := D.withRadiusLe i ε hpos hle
    have hwε : w ∉ Dε.unionSet (insert i A) := by
      rw [DiskFamily.unionSet_withRadiusLe_insert D hi hpos hle]
      rintro (hwA | hwi_ball)
      · exact hw hwA
      · exact not_le_of_gt hεw (mem_closedBall.mp hwi_ball)
    have hdu := (u_vec_and_Ku_diff_le D hi ε hpos hle (hCK ε hpos hle)).1
    have huε_le : ‖u_vec Dε (insert i A)‖ ≤ ‖u0‖ + dufun ε := by
      have h := norm_add_le (u_vec Dε (insert i A) - u0) u0
      rw [sub_add_cancel] at h
      linarith
    have hdphi_eq : ‖phi_vec Dε (insert i A) w hwε - phi0‖ = dphifun ε := by
      have hsq := phi_vec_diff_norm_sq D hi hw ε hpos hle hεw hwε
      have hden : 0 < dist w (D.center i) ^ 2 - ε ^ 2 := by
        have hsq_lt : ε ^ 2 < dist w (D.center i) ^ 2 :=
          sq_lt_sq' (by linarith) hεw
        linarith
      have hrhs_nn : 0 ≤ ε / (dist w (D.center i) ^ 2 - ε ^ 2) := div_nonneg hpos.le hden.le
      exact ((Real.sqrt_eq_iff_eq_sq hrhs_nn (norm_nonneg _)).mpr hsq.symm).symm
    have hH_diff : H_hl Dε (insert i A) w - H_hl D A w =
        ⟪lp2Conj (phi_vec Dε (insert i A) w hwε - phi0), u_vec Dε (insert i A)⟫_ℂ +
          ⟪lp2Conj phi0, u_vec Dε (insert i A) - u0⟫_ℂ := by
      rw [H_hl_eq_inner Dε (insert i A) w hwε, H_hl_eq_inner D A w hw,
        ← embedHilbert_inner hi (lp2Conj (phi_vec D A w hw)) (u_vec D A), ← embedHilbert_conj]
      have hsub : lp2Conj (phi_vec Dε (insert i A) w hwε - phi0) =
          lp2Conj (phi_vec Dε (insert i A) w hwε) - lp2Conj phi0 := by
        ext q; simp [lp2Conj_apply]
      rw [hsub, inner_sub_left, inner_sub_right]
      ring
    have hdist_le : dist (H_hl Dε (insert i A) w) (H_hl D A w) ≤ boundH ε := by
      rw [dist_eq_norm, hH_diff]
      calc
        ‖⟪lp2Conj (phi_vec Dε (insert i A) w hwε - phi0), u_vec Dε (insert i A)⟫_ℂ +
            ⟪lp2Conj phi0, u_vec Dε (insert i A) - u0⟫_ℂ‖
            ≤ ‖lp2Conj (phi_vec Dε (insert i A) w hwε - phi0)‖ * ‖u_vec Dε (insert i A)‖ +
              ‖lp2Conj phi0‖ * ‖u_vec Dε (insert i A) - u0‖ :=
              le_trans (norm_add_le _ _) (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
        _ = dphifun ε * ‖u_vec Dε (insert i A)‖ + ‖phi0‖ * ‖u_vec Dε (insert i A) - u0‖ := by
              rw [lp2Conj_norm, lp2Conj_norm, hdphi_eq]
        _ ≤ boundH ε := add_le_add
              (mul_le_mul_of_nonneg_left huε_le (Real.sqrt_nonneg _))
              (mul_le_mul_of_nonneg_left hdu (norm_nonneg _))
    exact lt_of_le_of_lt hdist_le hblt
  have hq_tend : Tendsto (fun ε : ℝ =>
      if h : 0 < ε ∧ ε ≤ D.radius i then
        q_hl (D.withRadiusLe i ε h.1 h.2) (insert i A) w
      else 0) (𝓝[>] 0) (𝓝 (q_hl D A w)) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    have hlt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), boundQ ε < η :=
      (hboundQ_cont.tendsto.eventually (Iio_mem_nhds (by rwa [hboundQ_zero]))).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hIoo, hlt] with ε hε hblt
    have hpos : 0 < ε := hε.1
    have hle : ε ≤ D.radius i := le_trans hε.2.le (min_le_left _ _)
    have hεw : ε < dist w (D.center i) :=
      lt_of_lt_of_le hε.2 (le_trans (min_le_right _ _) (by linarith))
    have hcond : 0 < ε ∧ ε ≤ D.radius i := ⟨hpos, hle⟩
    simp only [hcond, and_self, ↓reduceDIte]
    set Dε := D.withRadiusLe i ε hpos hle
    have hwε : w ∉ Dε.unionSet (insert i A) := by
      rw [DiskFamily.unionSet_withRadiusLe_insert D hi hpos hle]
      rintro (hwA | hwi_ball)
      · exact hw hwA
      · exact not_le_of_gt hεw (mem_closedBall.mp hwi_ball)
    set wε := K_op Dε (insert i A) (u_vec Dε (insert i A))
    have hdw := (u_vec_and_Ku_diff_le D hi ε hpos hle (hCK ε hpos hle)).2
    have hwε_le : ‖wε‖ ≤ ‖w0‖ + dwfun ε := by
      have h := norm_add_le (wε - w0) w0
      rw [sub_add_cancel] at h
      linarith
    have hdphi_eq : ‖phi_vec Dε (insert i A) w hwε - phi0‖ = dphifun ε := by
      have hsq := phi_vec_diff_norm_sq D hi hw ε hpos hle hεw hwε
      have hden : 0 < dist w (D.center i) ^ 2 - ε ^ 2 := by
        have hsq_lt : ε ^ 2 < dist w (D.center i) ^ 2 :=
          sq_lt_sq' (by linarith) hεw
        linarith
      have hrhs_nn : 0 ≤ ε / (dist w (D.center i) ^ 2 - ε ^ 2) := div_nonneg hpos.le hden.le
      exact ((Real.sqrt_eq_iff_eq_sq hrhs_nn (norm_nonneg _)).mpr hsq.symm).symm
    have hq_diff : q_hl Dε (insert i A) w - q_hl D A w =
        ⟪lp2Conj (phi_vec Dε (insert i A) w hwε - phi0), lp2Conj wε⟫_ℂ +
          ⟪lp2Conj phi0, lp2Conj (wε - w0)⟫_ℂ := by
      rw [q_hl_eq_inner Dε (insert i A) w hwε, q_hl_eq_inner D A w hw,
        ← embedHilbert_inner hi (lp2Conj (phi_vec D A w hw)) (lp2Conj (K_op D A (u_vec D A))),
        ← embedHilbert_conj, ← embedHilbert_conj]
      have hsub1 : lp2Conj (phi_vec Dε (insert i A) w hwε - phi0) =
          lp2Conj (phi_vec Dε (insert i A) w hwε) - lp2Conj phi0 := by
        ext q; simp [lp2Conj_apply]
      have hsub2 : lp2Conj (wε - w0) = lp2Conj wε - lp2Conj w0 := by
        ext q; simp [lp2Conj_apply]
      rw [hsub1, hsub2, inner_sub_left, inner_sub_right]
      ring
    have hdist_le : dist (q_hl Dε (insert i A) w) (q_hl D A w) ≤ boundQ ε := by
      rw [dist_eq_norm, hq_diff]
      calc
        ‖⟪lp2Conj (phi_vec Dε (insert i A) w hwε - phi0), lp2Conj wε⟫_ℂ +
            ⟪lp2Conj phi0, lp2Conj (wε - w0)⟫_ℂ‖
            ≤ ‖lp2Conj (phi_vec Dε (insert i A) w hwε - phi0)‖ * ‖lp2Conj wε‖ +
              ‖lp2Conj phi0‖ * ‖lp2Conj (wε - w0)‖ :=
              le_trans (norm_add_le _ _) (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
        _ = dphifun ε * ‖wε‖ + ‖phi0‖ * ‖wε - w0‖ := by
              rw [lp2Conj_norm, lp2Conj_norm, lp2Conj_norm, lp2Conj_norm, hdphi_eq]
        _ ≤ boundQ ε := add_le_add
              (mul_le_mul_of_nonneg_left hwε_le (Real.sqrt_nonneg _))
              (mul_le_mul_of_nonneg_left hdw (norm_nonneg _))
    exact lt_of_le_of_lt hdist_le hblt
  have hPsi_comb := (hq_tend.norm.pow 2).sub (hH_tend.norm.pow 2)
  refine hPsi_comb.congr' ?_
  filter_upwards [hIoo] with ε hε
  have hcond : 0 < ε ∧ ε ≤ D.radius i := ⟨hε.1, le_trans hε.2.le (min_le_left _ _)⟩
  simp only [hcond, and_self, ↓reduceDIte, Psi_hl]

end DiskNucleation

/-!
## Section 8: Multi-Circle Cauchy Formula, Parseval, and Garabedian Upper Bound
-/

section GarabedianUpperBound

/-- Existence of a small inflation margin `δ > 0` keeping `2δ`-inflated disks pairwise disjoint. -/
private lemma exists_inflation_margin {n : ℕ} (D : DiskFamily n) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ i j : Fin n, i ≠ j →
        (D.radius i + 2 * δ) + (D.radius j + 2 * δ) < dist (D.center i) (D.center j) := by
  let S : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  by_cases hne : S.Nonempty
  · let f : Fin n × Fin n → ℝ := fun p =>
      (dist (D.center p.1) (D.center p.2) - (D.radius p.1 + D.radius p.2)) / 8
    let m : ℝ := S.inf' hne f
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      have hsep := D.disjoint p.1 p.2 (Finset.mem_filter.mp hp).2
      dsimp only [f]
      linarith
    refine ⟨m, hm_pos, fun i j hij => ?_⟩
    have hle : m ≤ f (i, j) := Finset.inf'_le f (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩)
    dsimp only [f] at hle
    linarith
  · refine ⟨1, by norm_num, fun i j hij => ?_⟩
    exfalso
    exact hne ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩⟩

/-- Annulus Cauchy representation: for `g` holomorphic on `closedBall c R \ ball c r` (`0 < r < R`),
every `w ∈ ball c R \ closedBall c r` satisfies
`g w = (2πi)⁻¹ ∮_{C(c, R)} (ζ - w)⁻¹ g(ζ) dζ - (2πi)⁻¹ ∮_{C(c, r)} (ζ - w)⁻¹ g(ζ) dζ`. -/
private lemma annulus_cauchy_representation {c w : ℂ} {r R : ℝ} {g : ℂ → ℂ}
    (hr : 0 < r) (hwr : r < dist w c) (hwR : dist w c < R)
    (hg_diff : DifferentiableOn ℂ g (closedBall c R \ ball c r))
    (hopen_ann : ∃ U : Set ℂ, IsOpen U ∧ closedBall c R \ ball c r ⊆ U ∧ DifferentiableOn ℂ g U) :
    g w = (2 * π * I : ℂ)⁻¹ * (∮ ζ in C(c, R), (ζ - w)⁻¹ * g ζ) -
          (2 * π * I : ℂ)⁻¹ * (∮ ζ in C(c, r), (ζ - w)⁻¹ * g ζ) := by
  obtain ⟨U, hU_open, hU_sub, hg_U⟩ := hopen_ann
  have hR_pos : 0 < R := lt_trans (lt_trans hr hwr) hwR
  have hrR : r ≤ R := (lt_trans hwr hwR).le
  have hw_ann : w ∈ ball c R \ closedBall c r := ⟨hwR, by simp [mem_closedBall, not_le, hwr]⟩
  have hw_cl_ann : w ∈ closedBall c R \ ball c r := ⟨hwR.le, by simp [mem_ball, not_lt, hwr.le]⟩
  have hann_nhds : closedBall c R \ ball c r ∈ 𝓝 w := by
    refine Filter.mem_of_superset ((isOpen_ball.sdiff isClosed_closedBall).mem_nhds hw_ann) ?_
    intro z hz
    exact ⟨ball_subset_closedBall hz.1, fun h => hz.2 (ball_subset_closedBall h)⟩
  have hg_diff_w : DifferentiableAt ℂ g w :=
    (hg_U w (hU_sub hw_cl_ann)).differentiableAt (hU_open.mem_nhds (hU_sub hw_cl_ann))
  have hdslope_cont : ContinuousOn (dslope g w) (closedBall c R \ ball c r) :=
    (continuousOn_dslope hann_nhds).mpr ⟨hg_diff.continuousOn, hg_diff_w⟩
  have hdslope_diff : ∀ z ∈ (ball c R \ closedBall c r) \ {w}, DifferentiableAt ℂ (dslope g w) z := by
    intro z hz
    have hzne : z ≠ w := hz.2
    have hz_cl : z ∈ closedBall c R \ ball c r :=
      ⟨ball_subset_closedBall hz.1.1, fun h => hz.1.2 (ball_subset_closedBall h)⟩
    have hgz : DifferentiableAt ℂ g z :=
      (hg_U z (hU_sub hz_cl)).differentiableAt (hU_open.mem_nhds (hU_sub hz_cl))
    exact (differentiableAt_dslope_of_ne hzne).mpr hgz
  have heq := Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
    hr hrR (Set.countable_singleton w) hdslope_cont hdslope_diff
  -- Expand `dslope g w ζ = (ζ - w)⁻¹ * g ζ - (ζ - w)⁻¹ * g w` on both circles
  have hsphR_sub : sphere c R ⊆ closedBall c R \ ball c r := by
    intro z hz
    have hdz : dist z c = R := mem_sphere.mp hz
    exact ⟨mem_closedBall.mpr hdz.le, by simp [mem_ball, hdz, hrR]⟩
  have hsphr_sub : sphere c r ⊆ closedBall c R \ ball c r := by
    intro z hz
    have hdz : dist z c = r := mem_sphere.mp hz
    exact ⟨mem_closedBall.mpr (hdz ▸ hrR), by simp [mem_ball, hdz]⟩
  have hsubR_ne : ∀ z ∈ sphere c R, z - w ≠ 0 := by
    intro z hz h0
    have hzw : z = w := sub_eq_zero.mp h0
    rw [hzw, mem_sphere] at hz
    linarith
  have hsubr_ne : ∀ z ∈ sphere c r, z - w ≠ 0 := by
    intro z hz h0
    have hzw : z = w := sub_eq_zero.mp h0
    rw [hzw, mem_sphere] at hz
    linarith
  have hciR1 : CircleIntegrable (fun ζ => (ζ - w)⁻¹ * g ζ) c R := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    refine ContinuousOn.mul ?_ (hg_diff.continuousOn.mono hsphR_sub)
    exact (continuousOn_id.sub continuousOn_const).inv₀ hsubR_ne
  have hciR2 : CircleIntegrable (fun ζ => (ζ - w)⁻¹ * g w) c R := by
    refine ContinuousOn.circleIntegrable hR_pos.le ?_
    exact ((continuousOn_id.sub continuousOn_const).inv₀ hsubR_ne).mul continuousOn_const
  have hcir1 : CircleIntegrable (fun ζ => (ζ - w)⁻¹ * g ζ) c r := by
    refine ContinuousOn.circleIntegrable hr.le ?_
    refine ContinuousOn.mul ?_ (hg_diff.continuousOn.mono hsphr_sub)
    exact (continuousOn_id.sub continuousOn_const).inv₀ hsubr_ne
  have hcir2 : CircleIntegrable (fun ζ => (ζ - w)⁻¹ * g w) c r := by
    refine ContinuousOn.circleIntegrable hr.le ?_
    exact ((continuousOn_id.sub continuousOn_const).inv₀ hsubr_ne).mul continuousOn_const
  have hcongrR : (∮ ζ in C(c, R), dslope g w ζ) =
      (∮ ζ in C(c, R), (ζ - w)⁻¹ * g ζ) - (∮ ζ in C(c, R), (ζ - w)⁻¹ * g w) := by
    rw [← circleIntegral.integral_sub hciR1 hciR2]
    refine circleIntegral.integral_congr hR_pos.le fun z hz => ?_
    have hne : z ≠ w := sub_ne_zero.mp (hsubR_ne z hz)
    rw [dslope_of_ne g hne, slope_def_field]
    ring
  have hcongrr : (∮ ζ in C(c, r), dslope g w ζ) =
      (∮ ζ in C(c, r), (ζ - w)⁻¹ * g ζ) - (∮ ζ in C(c, r), (ζ - w)⁻¹ * g w) := by
    rw [← circleIntegral.integral_sub hcir1 hcir2]
    refine circleIntegral.integral_congr hr.le fun z hz => ?_
    have hne : z ≠ w := sub_ne_zero.mp (hsubr_ne z hz)
    rw [dslope_of_ne g hne, slope_def_field]
    ring
  have hintR_const : (∮ ζ in C(c, R), (ζ - w)⁻¹ * g w) = (2 * π * I : ℂ) * g w := by
    have hcomm : (∮ ζ in C(c, R), (ζ - w)⁻¹ * g w) = ∮ ζ in C(c, R), g w * (ζ - w)⁻¹ :=
      circleIntegral.integral_congr hR_pos.le fun z _ => mul_comm _ _
    rw [hcomm, circleIntegral.integral_const_mul, circleIntegral.integral_sub_inv_of_mem_ball hwR,
      mul_comm]
  have hintr_const : (∮ ζ in C(c, r), (ζ - w)⁻¹ * g w) = 0 := by
    have hd : DifferentiableOn ℂ (fun ζ => (ζ - w)⁻¹ * g w) (closedBall c r) := by
      refine DifferentiableOn.mul ?_ (differentiableOn_const _)
      refine (differentiableOn_id.sub (differentiableOn_const w)).inv fun z hz => ?_
      intro h0
      have hzw : z = w := sub_eq_zero.mp h0
      rw [hzw, mem_closedBall] at hz
      linarith
    exact (hd.mono closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr.le
  rw [hcongrR, hcongrr, hintR_const, hintr_const, sub_zero] at heq
  have h2pi_ne : (2 * π * I : ℂ) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hgw : (2 * π * I : ℂ) * g w =
      (∮ ζ in C(c, R), (ζ - w)⁻¹ * g ζ) - (∮ ζ in C(c, r), (ζ - w)⁻¹ * g ζ) := by
    linear_combination -heq
  calc
    g w = (2 * π * I : ℂ)⁻¹ * ((2 * π * I : ℂ) * g w) := by field_simp [h2pi_ne]
    _ = (2 * π * I : ℂ)⁻¹ * ((∮ ζ in C(c, R), (ζ - w)⁻¹ * g ζ) -
          (∮ ζ in C(c, r), (ζ - w)⁻¹ * g ζ)) := by rw [hgw]
    _ = (2 * π * I : ℂ)⁻¹ * (∮ ζ in C(c, R), (ζ - w)⁻¹ * g ζ) -
          (2 * π * I : ℂ)⁻¹ * (∮ ζ in C(c, r), (ζ - w)⁻¹ * g ζ) := by ring

/-- **Multi-circle Cauchy residue formula at `∞`** (proved unconditionally via annulus Cauchy
representation + Liouville's theorem):
if `g` is holomorphic on `(D.unionSet A)ᶜ` and `z * g z → c` as `z → ∞`, then for every small
inflation margin `δ > 0`,
`c = ∑ j ∈ A, (2πi)⁻¹ ∮_{C(z_j, r_j + δ)} g(ζ) dζ`. -/
private lemma multiCircle_cauchy_infty {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {g : ℂ → ℂ} {c : ℂ}
    (hg_diff : DifferentiableOn ℂ g (D.unionSet A)ᶜ)
    (hg_tend : Tendsto (fun z : ℂ => z * g z) (cocompact ℂ) (𝓝 c))
    {δ : ℝ} (hδ_pos : 0 < δ)
    (hδ_sep : ∀ i j : Fin n, i ≠ j →
      (D.radius i + 2 * δ) + (D.radius j + 2 * δ) < dist (D.center i) (D.center j)) :
    c = ∑ j ∈ A, (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(D.center j, D.radius j + δ), g ζ := by
  classical
  let s : Fin n → ℝ := fun j => D.radius j + δ
  let t : Fin n → ℝ := fun j => D.radius j + 2 * δ
  have hs_pos : ∀ j, 0 < s j := fun j => add_pos (D.radius_pos j) hδ_pos
  have ht_pos : ∀ j, 0 < t j := fun j => by dsimp only [t]; linarith [D.radius_pos j]
  have hst : ∀ j, s j < t j := fun j => by dsimp only [s, t]; linarith
  have hdom_open : IsOpen (D.unionSet A)ᶜ := (D.isCompact_unionSet A).isClosed.isOpen_compl
  have hann_sub : ∀ j ∈ A, closedBall (D.center j) (t j) \ ball (D.center j) (s j) ⊆
      (D.unionSet A)ᶜ := by
    intro j hj z hz hzU
    simp only [DiskFamily.unionSet, DiskFamily.disk, Set.mem_iUnion, mem_closedBall,
      exists_prop] at hzU
    obtain ⟨k, hk, hzk⟩ := hzU
    by_cases hkj : k = j
    · subst hkj
      have hge : s k ≤ dist z (D.center k) := by
        simpa [mem_ball, not_lt] using hz.2
      dsimp only [s] at hge
      linarith
    · have hsep := hδ_sep k j hkj
      have htri := dist_triangle (D.center k) z (D.center j)
      have hle : dist z (D.center j) ≤ t j := mem_closedBall.mp hz.1
      rw [dist_comm (D.center k) z] at htri
      dsimp only [t] at hle
      linarith
  have hci_s : ∀ j ∈ A, CircleIntegrable g (D.center j) (s j) := by
    intro j hj
    refine ContinuousOn.circleIntegrable (hs_pos j).le ?_
    refine hg_diff.continuousOn.mono fun z hz => hann_sub j hj ?_
    have hdz : dist z (D.center j) = s j := mem_sphere.mp hz
    exact ⟨mem_closedBall.mpr (hdz ▸ (hst j).le), by simp [mem_ball, hdz]⟩
  have hci_t : ∀ j ∈ A, CircleIntegrable g (D.center j) (t j) := by
    intro j hj
    refine ContinuousOn.circleIntegrable (ht_pos j).le ?_
    refine hg_diff.continuousOn.mono fun z hz => hann_sub j hj ?_
    have hdz : dist z (D.center j) = t j := mem_sphere.mp hz
    exact ⟨mem_closedBall.mpr hdz.le, by simp [mem_ball, hdz, (hst j).le]⟩
  let G : Fin n → ℂ → ℂ := fun j w =>
    -(2 * π * I : ℂ)⁻¹ * ∮ ζ in C(D.center j, s j), (ζ - w)⁻¹ * g ζ
  let Hin : Fin n → ℂ → ℂ := fun j w =>
    (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(D.center j, t j), (ζ - w)⁻¹ * g ζ
  have hG_diff : ∀ j ∈ A, ∀ w, w ∉ sphere (D.center j) (s j) → DifferentiableAt ℂ (G j) w := by
    intro j hj w hw
    have hw_abs : w ∉ sphere (D.center j) |s j| := by
      rwa [abs_of_pos (hs_pos j)]
    have hd := Complex.hasDerivAt_circleIntegral_sub_inv_smul (hci_s j hj) hw_abs
    simpa only [G, smul_eq_mul] using (hd.const_mul (-(2 * π * I : ℂ)⁻¹)).differentiableAt
  have hHin_diff : ∀ j ∈ A, ∀ w, w ∉ sphere (D.center j) (t j) → DifferentiableAt ℂ (Hin j) w := by
    intro j hj w hw
    have hw_abs : w ∉ sphere (D.center j) |t j| := by
      rwa [abs_of_pos (ht_pos j)]
    have hd := Complex.hasDerivAt_circleIntegral_sub_inv_smul (hci_t j hj) hw_abs
    simpa only [Hin, smul_eq_mul] using (hd.const_mul ((2 * π * I : ℂ)⁻¹)).differentiableAt
  -- Define the entire patching function `H : ℂ → ℂ`
  let Kset : Set ℂ := ⋃ j ∈ A, closedBall (D.center j) (s j)
  have hKset_closed : IsClosed Kset :=
    isClosed_biUnion_finset fun j _ => isClosed_closedBall
  let H : ℂ → ℂ := fun w =>
    if h : ∃ j ∈ A, w ∈ closedBall (D.center j) (s j) then
      let j := Classical.choose h
      Hin j w - ∑ i ∈ A.erase j, G i w
    else
      g w - ∑ i ∈ A, G i w
  have hdisj_ball : ∀ j ∈ A, ∀ i ∈ A, i ≠ j → ∀ w ∈ ball (D.center j) (t j),
      w ∉ closedBall (D.center i) (s i) := by
    intro j _ i _ hij w hwj hwi
    have h1 : dist w (D.center j) < t j := mem_ball.mp hwj
    have h2 : dist w (D.center i) ≤ s i := mem_closedBall.mp hwi
    have hsep := hδ_sep i j hij
    have htri := dist_triangle (D.center i) w (D.center j)
    rw [dist_comm (D.center i) w] at htri
    dsimp only [s, t] at h1 h2
    linarith
  have hH_diff : Differentiable ℂ H := by
    intro w₀
    by_cases hw₀ : ∃ j ∈ A, w₀ ∈ closedBall (D.center j) (s j)
    · obtain ⟨j, hjA, hw₀j⟩ := hw₀
      have hw₀_ball : w₀ ∈ ball (D.center j) (t j) :=
        lt_of_le_of_lt (mem_closedBall.mp hw₀j) (hst j)
      have hev : H =ᶠ[𝓝 w₀] fun w => Hin j w - ∑ i ∈ A.erase j, G i w := by
        filter_upwards [isOpen_ball.mem_nhds hw₀_ball] with w hw
        by_cases hmem : ∃ k ∈ A, w ∈ closedBall (D.center k) (s k)
        · have hchoose_eq : Classical.choose hmem = j := by
            obtain ⟨hkA, hwk⟩ := Classical.choose_spec hmem
            by_contra hne
            exact hdisj_ball j hjA (Classical.choose hmem) hkA hne w hw hwk
          simp only [H, hmem, ↓reduceDIte, hchoose_eq]
        · simp only [H, hmem, ↓reduceDIte]
          have hnot_cl : w ∉ closedBall (D.center j) (s j) := fun h => hmem ⟨j, hjA, h⟩
          have hwr : s j < dist w (D.center j) := by
            simpa [mem_closedBall, not_le] using hnot_cl
          have hgw := annulus_cauchy_representation (hs_pos j) hwr (mem_ball.mp hw)
            (hg_diff.mono (hann_sub j hjA)) ⟨(D.unionSet A)ᶜ, hdom_open, hann_sub j hjA, hg_diff⟩
          have hsum_split : (∑ i ∈ A, G i w) = G j w + ∑ i ∈ A.erase j, G i w :=
            (Finset.add_sum_erase A (fun i => G i w) hjA).symm
          rw [hsum_split]
          dsimp only [G, Hin] at hgw ⊢
          linear_combination hgw
      have hd_local : DifferentiableAt ℂ (fun w => Hin j w - ∑ i ∈ A.erase j, G i w) w₀ := by
        refine DifferentiableAt.sub ?_ (DifferentiableAt.fun_sum fun i hi => ?_)
        · refine hHin_diff j hjA w₀ fun hsph => ?_
          have h1 : dist w₀ (D.center j) = t j := mem_sphere.mp hsph
          linarith [mem_ball.mp hw₀_ball]
        · have hiA : i ∈ A := Finset.mem_of_mem_erase hi
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          refine hG_diff i hiA w₀ fun hsph => ?_
          exact hdisj_ball j hjA i hiA hij w₀ hw₀_ball (sphere_subset_closedBall hsph)
      exact hd_local.congr_of_eventuallyEq hev
    · have hw₀_notK : w₀ ∉ Kset := by
        simpa only [Kset, Set.mem_iUnion, exists_prop] using hw₀
      have hev : H =ᶠ[𝓝 w₀] fun w => g w - ∑ i ∈ A, G i w := by
        filter_upwards [hKset_closed.isOpen_compl.mem_nhds hw₀_notK] with w hw
        have hnot : ¬ ∃ j ∈ A, w ∈ closedBall (D.center j) (s j) := by
          simpa only [Kset, Set.mem_compl_iff, Set.mem_iUnion, exists_prop] using hw
        simp only [H, hnot, ↓reduceDIte]
      have hw₀_compl : w₀ ∈ (D.unionSet A)ᶜ := by
        intro hU
        simp only [DiskFamily.unionSet, DiskFamily.disk, Set.mem_iUnion, mem_closedBall,
          exists_prop] at hU
        obtain ⟨j, hjA, hle⟩ := hU
        exact hw₀ ⟨j, hjA, mem_closedBall.mpr (by dsimp only [s]; linarith)⟩
      have hd_local : DifferentiableAt ℂ (fun w => g w - ∑ i ∈ A, G i w) w₀ := by
        refine DifferentiableAt.sub
          ((hg_diff w₀ hw₀_compl).differentiableAt (hdom_open.mem_nhds hw₀_compl))
          (DifferentiableAt.fun_sum fun i hi => ?_)
        refine hG_diff i hi w₀ fun hsph => ?_
        exact hw₀ ⟨i, hi, sphere_subset_closedBall hsph⟩
      exact hd_local.congr_of_eventuallyEq hev
  -- Limit of `w * G j w` as `w → ∞` is `(2πi)⁻¹ ∮_{C(z_j, s_j)} g(ζ) dζ`
  have hG_mul_tend : ∀ j ∈ A, Tendsto (fun w : ℂ => w * G j w) (cocompact ℂ)
      (𝓝 ((2 * π * I : ℂ)⁻¹ * ∮ ζ in C(D.center j, s j), g ζ)) := by
    intro j hj
    have hsph_comp : IsCompact (sphere (D.center j) (s j)) := isCompact_sphere _ _
    have hcont_zg : ContinuousOn (fun ζ : ℂ => ζ * g ζ) (sphere (D.center j) (s j)) :=
      continuousOn_id.mul (hg_diff.continuousOn.mono fun z hz => hann_sub j hj
        ⟨mem_closedBall.mpr ((mem_sphere.mp hz) ▸ (hst j).le), by simp [mem_ball, mem_sphere.mp hz]⟩)
    obtain ⟨M, hM⟩ := hsph_comp.exists_bound_of_continuousOn hcont_zg
    let M' : ℝ := max M 0
    have hM'_nn : 0 ≤ M' := le_max_right M 0
    rw [Metric.tendsto_nhds]
    intro η hη
    let R_cut : ℝ := ‖D.center j‖ + s j + 1 + (s j * M' + 1) / η
    filter_upwards [eventually_norm_ge_cocompact R_cut] with w hwn
    have hden_pos : 0 < ‖w‖ - (‖D.center j‖ + s j) := by
      have : 0 < (s j * M' + 1) / η := div_pos (by nlinarith [hs_pos j, hM'_nn]) hη
      linarith
    have hne_sph : ∀ ζ ∈ sphere (D.center j) (s j), w - ζ ≠ 0 := by
      intro ζ hζ h0
      have hζ_norm : ‖ζ‖ ≤ ‖D.center j‖ + s j := by
        have htri : ‖ζ‖ - ‖D.center j‖ ≤ ‖ζ - D.center j‖ := norm_sub_norm_le ζ (D.center j)
        rw [← dist_eq_norm, mem_sphere.mp hζ] at htri
        linarith
      have heq : ‖w‖ = ‖ζ‖ := by rw [sub_eq_zero.mp h0]
      linarith
    have hci_sub : CircleIntegrable (fun ζ => w * (-(ζ - w)⁻¹ * g ζ)) (D.center j) (s j) := by
      refine ContinuousOn.circleIntegrable (hs_pos j).le ?_
      refine continuousOn_const.mul (ContinuousOn.mul ?_ ?_)
      · refine ContinuousOn.neg ((continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => ?_)
        intro h0
        have h0' : ζ - w = 0 := h0
        exact hne_sph ζ hζ (by linear_combination -h0')
      · exact hg_diff.continuousOn.mono fun z hz => hann_sub j hj
          ⟨mem_closedBall.mpr ((mem_sphere.mp hz) ▸ (hst j).le), by simp [mem_ball, mem_sphere.mp hz]⟩
    have hdiff_int : w * G j w - (2 * π * I : ℂ)⁻¹ * (∮ ζ in C(D.center j, s j), g ζ) =
        (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(D.center j, s j), (w - ζ)⁻¹ * (ζ * g ζ) := by
      have h1 : w * G j w = (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(D.center j, s j),
          w * (-(ζ - w)⁻¹ * g ζ) := by
        dsimp only [G]
        have hcongr : (∮ ζ in C(D.center j, s j), w * (-(ζ - w)⁻¹ * g ζ)) =
            ∮ ζ in C(D.center j, s j), (-w) * ((ζ - w)⁻¹ * g ζ) :=
          circleIntegral.integral_congr (hs_pos j).le fun z _ => by ring
        rw [hcongr, circleIntegral.integral_const_mul]
        ring
      rw [h1, ← mul_sub, ← circleIntegral.integral_sub hci_sub (hci_s j hj)]
      congr 1
      refine circleIntegral.integral_congr (hs_pos j).le fun ζ hζ => ?_
      have hne1 : w - ζ ≠ 0 := hne_sph ζ hζ
      have hne2 : ζ - w ≠ 0 := fun h => hne1 (by linear_combination -h)
      field_simp [hne1, hne2]
      ring
    rw [dist_eq_norm, hdiff_int, norm_mul]
    have h2pi_norm : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
      simp only [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hbound : ‖∮ ζ in C(D.center j, s j), (w - ζ)⁻¹ * (ζ * g ζ)‖ ≤
        2 * π * s j * (M' / (‖w‖ - (‖D.center j‖ + s j))) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const (hs_pos j).le fun ζ hζ => ?_
      have hζ_norm : ‖ζ‖ ≤ ‖D.center j‖ + s j := by
        have htri : ‖ζ‖ - ‖D.center j‖ ≤ ‖ζ - D.center j‖ := norm_sub_norm_le ζ (D.center j)
        rw [← dist_eq_norm, mem_sphere.mp hζ] at htri
        linarith
      have hwmz : ‖w‖ - (‖D.center j‖ + s j) ≤ ‖w - ζ‖ := by
        have htri : ‖w‖ - ‖ζ‖ ≤ ‖w - ζ‖ := norm_sub_norm_le w ζ
        linarith
      rw [norm_mul, norm_inv, ← div_eq_inv_mul]
      exact div_le_div₀ hM'_nn (le_trans (hM ζ hζ) (le_max_left M 0)) hden_pos hwmz
    rw [h2pi_norm]
    have hpi_ne : (2 * π) ≠ 0 := by positivity
    calc
      (2 * π)⁻¹ * ‖∮ ζ in C(D.center j, s j), (w - ζ)⁻¹ * (ζ * g ζ)‖
          ≤ (2 * π)⁻¹ * (2 * π * s j * (M' / (‖w‖ - (‖D.center j‖ + s j)))) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
      _ = s j * M' / (‖w‖ - (‖D.center j‖ + s j)) := by field_simp [hpi_ne]
      _ < η := by
            rw [div_lt_iff₀ hden_pos]
            have hbig : (s j * M' + 1) / η < ‖w‖ - (‖D.center j‖ + s j) := by linarith
            have hbig' : s j * M' + 1 < (‖w‖ - (‖D.center j‖ + s j)) * η := (div_lt_iff₀ hη).mp hbig
            linarith
  have hG_zero : ∀ j ∈ A, Tendsto (G j) (cocompact ℂ) (𝓝 0) :=
    fun j hj => tendsto_zero_of_tendsto_mul_cocompact (hG_mul_tend j hj)
  -- Show `H w → 0` as `w → ∞`, hence `H ≡ 0` by Liouville
  have hH_zero : Tendsto H (cocompact ℂ) (𝓝 0) := by
    have hdiff_zero : Tendsto (fun w : ℂ => g w - ∑ i ∈ A, G i w) (cocompact ℂ) (𝓝 0) := by
      have h1 := tendsto_zero_of_tendsto_mul_cocompact hg_tend
      have h2 := tendsto_finsetSum A hG_zero
      simpa only [Finset.sum_const_zero, sub_zero] using h1.sub h2
    refine hdiff_zero.congr' ?_
    let R_K : ℝ := 1 + ∑ j ∈ A, (‖D.center j‖ + s j)
    filter_upwards [eventually_norm_ge_cocompact R_K] with w hwn
    have hnot : ¬ ∃ j ∈ A, w ∈ closedBall (D.center j) (s j) := by
      rintro ⟨j, hjA, hle⟩
      have htri : ‖w‖ - ‖D.center j‖ ≤ ‖w - D.center j‖ := norm_sub_norm_le w (D.center j)
      have hsingle : ‖D.center j‖ + s j ≤ ∑ i ∈ A, (‖D.center i‖ + s i) :=
        Finset.single_le_sum (f := fun i => ‖D.center i‖ + s i)
          (fun i _ => by linarith [norm_nonneg (D.center i), hs_pos i]) hjA
      rw [mem_closedBall, dist_eq_norm] at hle
      linarith
    simp only [H, hnot, ↓reduceDIte]
  have hH_const := hH_diff.eq_const_of_tendsto_cocompact hH_zero
  -- Therefore `w * g w = ∑ j ∈ A, w * G j w` for large `‖w‖`, and taking `w → ∞` gives the formula!
  have hwg_tend2 : Tendsto (fun w : ℂ => w * g w) (cocompact ℂ)
      (𝓝 (∑ j ∈ A, (2 * π * I : ℂ)⁻¹ * ∮ ζ in C(D.center j, s j), g ζ)) := by
    have hsum_tend := tendsto_finsetSum A hG_mul_tend
    refine hsum_tend.congr' ?_
    let R_K : ℝ := 1 + ∑ j ∈ A, (‖D.center j‖ + s j)
    filter_upwards [eventually_norm_ge_cocompact R_K] with w hwn
    have hnot : ¬ ∃ j ∈ A, w ∈ closedBall (D.center j) (s j) := by
      rintro ⟨j, hjA, hle⟩
      have htri : ‖w‖ - ‖D.center j‖ ≤ ‖w - D.center j‖ := norm_sub_norm_le w (D.center j)
      have hsingle : ‖D.center j‖ + s j ≤ ∑ i ∈ A, (‖D.center i‖ + s i) :=
        Finset.single_le_sum (f := fun i => ‖D.center i‖ + s i)
          (fun i _ => by linarith [norm_nonneg (D.center i), hs_pos i]) hjA
      rw [mem_closedBall, dist_eq_norm] at hle
      linarith
    have hHw0 : H w = 0 := congr_fun hH_const w
    simp only [H, hnot, ↓reduceDIte] at hHw0
    have hgw : g w = ∑ j ∈ A, G j w := sub_eq_zero.mp hHw0
    rw [hgw, Finset.mul_sum]
  exact tendsto_nhds_unique hg_tend hwg_tend2

/-- Fourier orthogonality: `∫ θ in 0..(2π), exp(k θ I) = if k = 0 then 2π else 0`. -/
private lemma integral_exp_int_mul_I (k : ℤ) :
    (∫ θ in (0 : ℝ)..(2 * π), Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
      if k = 0 then (2 * π : ℂ) else 0 := by
  by_cases hk : k = 0
  · subst hk
    simp
  · simp only [hk, ↓reduceIte]
    have hc_ne : ((k : ℂ) * I) ≠ 0 := mul_ne_zero (Int.cast_ne_zero.mpr hk) Complex.I_ne_zero
    have heq : (fun θ : ℝ => Complex.exp ((k : ℂ) * (θ : ℂ) * I)) =
        fun θ : ℝ => Complex.exp (((k : ℂ) * I) * (θ : ℂ)) := by
      funext θ; congr 1; ring
    rw [heq, integral_exp_mul_complex hc_ne]
    have hexp2pi : Complex.exp (((k : ℂ) * I) * ((2 * π : ℝ) : ℂ)) = 1 := by
      rw [show ((k : ℂ) * I) * ((2 * π : ℝ) : ℂ) = (k : ℂ) * (2 * π * I) by push_cast; ring]
      exact Complex.exp_int_mul_two_pi_mul_I k
    rw [hexp2pi, Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self, zero_div]

private lemma summable_int_of_nat_negSucc {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] {f : ℤ → M}
    (h₁ : Summable (fun l : ℕ => f (Int.ofNat l)))
    (h₂ : Summable (fun k : ℕ => f (Int.negSucc k))) :
    Summable f := by
  rw [← Equiv.intEquivNatSumNat.symm.summable_iff]
  exact Summable.sum (fun x : ℕ ⊕ ℕ => f (Equiv.intEquivNatSumNat.symm x)) h₁ h₂

private lemma tsum_int_eq_nat_add_negSucc {M : Type*} [AddCommMonoid M] [TopologicalSpace M]
    [ContinuousAdd M] [T2Space M] {f : ℤ → M}
    (h₁ : Summable (fun l : ℕ => f (Int.ofNat l)))
    (h₂ : Summable (fun k : ℕ => f (Int.negSucc k))) :
    (∑' m : ℤ, f m) = (∑' l : ℕ, f (Int.ofNat l)) + (∑' k : ℕ, f (Int.negSucc k)) := by
  rw [← Equiv.intEquivNatSumNat.symm.tsum_eq]
  exact Summable.tsum_sum (f := fun x : ℕ ⊕ ℕ => f (Equiv.intEquivNatSumNat.symm x)) h₁ h₂

/-- Generic Parseval identity for an absolutely convergent `ℤ`-indexed Fourier series on `[0, 2π]`. -/
private lemma parseval_int_fourier {a : ℤ → ℂ} (ha_l1 : Summable (fun m : ℤ => ‖a m‖))
    (ha_sq : Summable (fun m : ℤ => ‖a m‖ ^ 2)) :
    (∫ θ in (0 : ℝ)..(2 * π), ‖∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖ ^ 2) =
      2 * π * ∑' m : ℤ, ‖a m‖ ^ 2 := by
  have hhasSum_pt : ∀ θ : ℝ,
      HasSum (fun p : ℤ × ℤ => a p.1 * starRingEnd ℂ (a p.2) *
          Complex.exp (((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ) * I))
        (((‖∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖ ^ 2 : ℝ) : ℂ)) := by
    intro θ
    set S : ℂ := ∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)
    have hnorm_eq : ((‖S‖ ^ 2 : ℝ) : ℂ) = S * starRingEnd ℂ S := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [hnorm_eq]
    have hexp_norm : ∀ m : ℤ, ‖Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖ = 1 := fun m => by
      rw [show (m : ℂ) * (θ : ℂ) * I = (((m : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
      exact Complex.norm_exp_ofReal_mul_I _
    have hf1 : Summable (fun m : ℤ => ‖a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖) := by
      refine ha_l1.congr fun m => ?_
      rw [norm_mul, hexp_norm m, mul_one]
    have hf2 : Summable (fun m : ℤ =>
        ‖starRingEnd ℂ (a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I))‖) := by
      refine hf1.congr fun m => ?_
      rw [RCLike.norm_conj]
    have hconj_tsum : starRingEnd ℂ S =
        ∑' m : ℤ, starRingEnd ℂ (a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) :=
      Complex.conjCLE.map_tsum
    rw [hconj_tsum]
    change HasSum _ ((∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)) *
      ∑' m : ℤ, starRingEnd ℂ (a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)))
    rw [tsum_mul_tsum_of_summable_norm hf1 hf2]
    have hprod := (summable_mul_of_summable_norm hf1 hf2).hasSum
    refine hprod.congr_fun fun ⟨m₁, m₂⟩ => Eq.symm ?_
    rw [map_mul, ← Complex.exp_conj]
    have harg : starRingEnd ℂ ((m₂ : ℂ) * (θ : ℂ) * I) = -((m₂ : ℂ) * (θ : ℂ) * I) := by
      simp only [map_mul, map_intCast, Complex.conj_ofReal, Complex.conj_I]
      ring
    rw [harg]
    have hexp_comb : Complex.exp ((m₁ : ℂ) * (θ : ℂ) * I) *
        Complex.exp (-((m₂ : ℂ) * (θ : ℂ) * I)) =
        Complex.exp (((m₁ - m₂ : ℤ) : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    calc
      a m₁ * Complex.exp ((m₁ : ℂ) * (θ : ℂ) * I) *
          (starRingEnd ℂ (a m₂) * Complex.exp (-((m₂ : ℂ) * (θ : ℂ) * I)))
          = a m₁ * starRingEnd ℂ (a m₂) *
              (Complex.exp ((m₁ : ℂ) * (θ : ℂ) * I) *
                Complex.exp (-((m₂ : ℂ) * (θ : ℂ) * I))) := by ring
      _ = a m₁ * starRingEnd ℂ (a m₂) *
            Complex.exp (((m₁ - m₂ : ℤ) : ℂ) * (θ : ℂ) * I) := by rw [hexp_comb]
  have hbound_sum : Summable (fun p : ℤ × ℤ => ‖a p.1‖ * ‖a p.2‖) :=
    ha_l1.mul_of_nonneg ha_l1 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  have hint_hasSum : HasSum
      (fun p : ℤ × ℤ => ∫ θ in (0 : ℝ)..(2 * π),
        a p.1 * starRingEnd ℂ (a p.2) * Complex.exp (((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ) * I))
      (∫ θ in (0 : ℝ)..(2 * π),
        (((‖∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖ ^ 2 : ℝ) : ℂ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p (_ : ℝ) => ‖a p.1‖ * ‖a p.2‖)
      (fun p => by
        refine (Continuous.mul continuous_const ?_).aestronglyMeasurable
        exact Complex.continuous_exp.comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
      (fun p => Filter.Eventually.of_forall fun θ _ => by
        have hexp1 : ‖Complex.exp (((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ) * I)‖ = 1 := by
          rw [show ((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ) * I =
            ((((p.1 - p.2 : ℤ) : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
          exact Complex.norm_exp_ofReal_mul_I _
        simp only [norm_mul, RCLike.norm_conj, hexp1, mul_one, le_refl])
      (Filter.Eventually.of_forall fun _ _ => hbound_sum)
      intervalIntegrable_const
      (Filter.Eventually.of_forall fun θ _ => hhasSum_pt θ)
  have hterm_eval : ∀ p : ℤ × ℤ,
      (∫ θ in (0 : ℝ)..(2 * π),
        a p.1 * starRingEnd ℂ (a p.2) * Complex.exp (((p.1 - p.2 : ℤ) : ℂ) * (θ : ℂ) * I)) =
      if p.1 = p.2 then ((2 * π * ‖a p.1‖ ^ 2 : ℝ) : ℂ) else 0 := by
    rintro ⟨m₁, m₂⟩
    rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I (m₁ - m₂)]
    by_cases h12 : m₁ = m₂
    · subst h12
      simp only [sub_self, ↓reduceIte]
      have hmul : a m₁ * starRingEnd ℂ (a m₁) = ((‖a m₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hmul, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
      ring
    · have hsub_ne : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr h12
      simp [h12, hsub_ne]
  have hdiag_hasSum : HasSum
      (fun p : ℤ × ℤ => if p.1 = p.2 then ((2 * π * ‖a p.1‖ ^ 2 : ℝ) : ℂ) else 0)
      (((2 * π * ∑' m : ℤ, ‖a m‖ ^ 2 : ℝ) : ℂ)) := by
    have hdiag_real : HasSum (fun m : ℤ => ((2 * π * ‖a m‖ ^ 2 : ℝ) : ℂ))
        (((2 * π * ∑' m : ℤ, ‖a m‖ ^ 2 : ℝ) : ℂ)) := by
      have h1 : HasSum (fun m : ℤ => 2 * π * ‖a m‖ ^ 2) (2 * π * ∑' m : ℤ, ‖a m‖ ^ 2) :=
        ha_sq.hasSum.mul_left (2 * π)
      exact Complex.ofRealCLM.hasSum h1
    have hrange : ∀ p : ℤ × ℤ, p ∉ Set.range (fun m : ℤ => (m, m)) →
        (if p.1 = p.2 then ((2 * π * ‖a p.1‖ ^ 2 : ℝ) : ℂ) else 0) = 0 := by
      rintro ⟨m₁, m₂⟩ hp
      have hne : m₁ ≠ m₂ := fun h => hp ⟨m₁, by simp [h]⟩
      simp [hne]
    rw [← hasSum_subtype_iff_of_support_subset (s := Set.range (fun m : ℤ => (m, m)))
      (fun p hp => by by_contra h; exact hp (hrange p h))]
    let eDiag : ℤ ≃ Set.range (fun m : ℤ => (m, m)) :=
      Equiv.ofInjective (fun m : ℤ => (m, m)) (fun _ _ h => (Prod.mk.inj h).1)
    rw [← eDiag.hasSum_iff]
    refine hdiag_real.congr_fun fun m => ?_
    change (if m = m then ((2 * π * ‖a m‖ ^ 2 : ℝ) : ℂ) else 0) = ((2 * π * ‖a m‖ ^ 2 : ℝ) : ℂ)
    simp only [↓reduceIte]
  have hint_eq := (hint_hasSum.congr_fun fun p => (hterm_eval p).symm).unique hdiag_hasSum
  rw [intervalIntegral.integral_ofReal] at hint_eq
  exact_mod_cast hint_eq

/-- Parseval on a single circle `∂D_j`:
`(r_j / (2π)) ∫_0^{2π} ‖q_hl(z_j + r_j e^{iθ})‖² dθ = ∑'_k ‖u_{j,k}‖² + ∑'_l ‖(K u)_{j,l}‖²`. -/
private lemma boundary_norm_sq_integral_disk {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) :
    (D.radius j / (2 * π)) * ∫ θ in (0 : ℝ)..(2 * π), ‖q_hl D A (radialPoint D j θ 0)‖ ^ 2 =
      (∑' k : ℕ, ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) +
      (∑' l : ℕ, ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2) := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hl1_u : Summable (fun k : ℕ => ‖u_vec D A (⟨j, hj⟩, k)‖) :=
    exp_decay_fiber_l1 hlam1 (u_vec_scaled_memLp D A hlam1 hlam_sep) ⟨j, hj⟩
  have hl1_w : Summable (fun l : ℕ => ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖) := by
    have h := exp_decay_fiber_l1 hlam1 (conj_Ku_scaled_memLp D A hlam1 hlam_sep) ⟨j, hj⟩
    simpa only [RCLike.norm_conj] using h
  have hl2_u : Summable (fun k : ℕ => ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) :=
    (lp2_summable_norm_sq (u_vec D A)).prod_factor ⟨j, hj⟩
  have hl2_w : Summable (fun l : ℕ => ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2) :=
    (lp2_summable_norm_sq (K_op D A (u_vec D A))).prod_factor ⟨j, hj⟩
  let a : ℤ → ℂ := fun m =>
    match m with
    | Int.ofNat l => (K_op D A (u_vec D A)) (⟨j, hj⟩, l)
    | Int.negSucc k => u_vec D A (⟨j, hj⟩, k)
  have ha_l1 : Summable (fun m : ℤ => ‖a m‖) :=
    summable_int_of_nat_negSucc (f := fun m : ℤ => ‖a m‖) hl1_w hl1_u
  have ha_sq : Summable (fun m : ℤ => ‖a m‖ ^ 2) :=
    summable_int_of_nat_negSucc (f := fun m : ℤ => ‖a m‖ ^ 2) hl2_w hl2_u
  have hsum_a_sq : (∑' m : ℤ, ‖a m‖ ^ 2) =
      (∑' k : ℕ, ‖u_vec D A (⟨j, hj⟩, k)‖ ^ 2) +
      (∑' l : ℕ, ‖(K_op D A (u_vec D A)) (⟨j, hj⟩, l)‖ ^ 2) := by
    rw [tsum_int_eq_nat_add_negSucc (f := fun m : ℤ => ‖a m‖ ^ 2) hl2_w hl2_u, add_comm]
  have hpt : ∀ θ : ℝ,
      D.radius j * ‖q_hl D A (radialPoint D j θ 0)‖ ^ 2 =
        ‖∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖ ^ 2 := by
    intro θ
    have hqH : ‖q_hl D A (radialPoint D j θ 0)‖ ^ 2 = ‖H_hl D A (radialPoint D j θ 0)‖ ^ 2 := by
      have h0 := Psi_hl_boundary_zero D A hj θ
      rw [Psi_hl] at h0
      linarith
    have hH_eq : ((D.radius j ^ (1 / 2 : ℝ) : ℝ) : ℂ) * H_hl D A (radialPoint D j θ 0) =
        ∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I) := by
      rw [H_hl_boundary_fourier D A hj θ]
      have hcancel : ((D.radius j ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
          ((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Real.rpow_add (D.radius_pos j)]
        norm_num
      rw [← mul_assoc, hcancel, one_mul]
      have hexp_norm : ∀ m : ℤ, ‖Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖ = 1 := fun m => by
        rw [show (m : ℂ) * (θ : ℂ) * I = (((m : ℝ) * θ : ℝ) : ℂ) * I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      have hs1 : Summable (fun l : ℕ => a (Int.ofNat l) *
          Complex.exp (((Int.ofNat l : ℤ) : ℂ) * (θ : ℂ) * I)) := by
        refine Summable.of_norm (hl1_w.congr fun l => ?_)
        simp only [a, norm_mul, hexp_norm, mul_one]
      have hs2 : Summable (fun k : ℕ => a (Int.negSucc k) *
          Complex.exp (((Int.negSucc k : ℤ) : ℂ) * (θ : ℂ) * I)) := by
        refine Summable.of_norm (hl1_u.congr fun k => ?_)
        simp only [a, norm_mul, hexp_norm, mul_one]
      rw [tsum_int_eq_nat_add_negSucc (f := fun m : ℤ => a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I))
        hs1 hs2, add_comm]
      congr 1
      · refine tsum_congr fun k => ?_
        dsimp only [a]
        congr 2
        simp only [Int.cast_negSucc]
    rw [hqH, ← hH_eq, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg (D.radius_pos j).le _)]
    have hr_sq : (D.radius j ^ (1 / 2 : ℝ)) ^ 2 = D.radius j := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (D.radius_pos j).le]
      norm_num
    rw [hr_sq]
  have hint_eq : D.radius j * ∫ θ in (0 : ℝ)..(2 * π), ‖q_hl D A (radialPoint D j θ 0)‖ ^ 2 =
      2 * π * ∑' m : ℤ, ‖a m‖ ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    calc
      (∫ θ in (0 : ℝ)..(2 * π), D.radius j * ‖q_hl D A (radialPoint D j θ 0)‖ ^ 2)
          = ∫ θ in (0 : ℝ)..(2 * π), ‖∑' m : ℤ, a m * Complex.exp ((m : ℂ) * (θ : ℂ) * I)‖ ^ 2 :=
            intervalIntegral.integral_congr fun θ _ => hpt θ
      _ = 2 * π * ∑' m : ℤ, ‖a m‖ ^ 2 := parseval_int_fourier ha_l1 ha_sq
  rw [← hsum_a_sq]
  have h2pi_ne : (2 * π) ≠ 0 := by positivity
  calc
    D.radius j / (2 * π) * ∫ θ in (0 : ℝ)..(2 * π), ‖q_hl D A (radialPoint D j θ 0)‖ ^ 2
        = (D.radius j * ∫ θ in (0 : ℝ)..(2 * π), ‖q_hl D A (radialPoint D j θ 0)‖ ^ 2) / (2 * π) := by
          ring
    _ = (2 * π * ∑' m : ℤ, ‖a m‖ ^ 2) / (2 * π) := by rw [hint_eq]
    _ = ∑' m : ℤ, ‖a m‖ ^ 2 := by field_simp [h2pi_ne]

/-- **Total boundary `L²`-norm of `q_hl` equals `gamma_hl D A`**:
`∑ j ∈ A, (r_j / (2π)) ∫_0^{2π} ‖q_hl(z_j + r_j e^{iθ})‖² dθ = gamma_hl D A`. -/
theorem boundary_norm_sq_integral_eq_gamma_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    (∑ j ∈ A, (D.radius j / (2 * π)) *
        ∫ θ in (0 : ℝ)..(2 * π), ‖q_hl D A (radialPoint D j θ 0)‖ ^ 2) =
      gamma_hl D A := by
  have hsum_sub :
      (∑ j ∈ A, (D.radius j / (2 * π)) *
          ∫ θ in (0 : ℝ)..(2 * π), ‖q_hl D A (radialPoint D j θ 0)‖ ^ 2) =
      ∑ j : { j : Fin n // j ∈ A },
        ((∑' k : ℕ, ‖u_vec D A (j, k)‖ ^ 2) +
         (∑' l : ℕ, ‖(K_op D A (u_vec D A)) (j, l)‖ ^ 2)) := by
    rw [← Finset.sum_attach A]
    refine Finset.sum_congr rfl fun j _ => boundary_norm_sq_integral_disk D A j.2
  rw [hsum_sub, Finset.sum_add_distrib, gamma_hl, lp2_norm_sq_eq_tsum, lp2_norm_sq_eq_tsum,
    (lp2_summable_norm_sq (u_vec D A)).tsum_prod, tsum_fintype,
    (lp2_summable_norm_sq (K_op D A (u_vec D A))).tsum_prod, tsum_fintype]

/-- **Garabedian capacity upper bound (`analyticCapacity_le_gamma_hl`)**:
for every finite pairwise disjoint disk family `D` and subset `A ⊆ Fin n`,
`analyticCapacity (D.unionSet A) ≤ gamma_hl D A`. -/
theorem analyticCapacity_le_gamma_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    analyticCapacity (D.unionSet A) ≤ gamma_hl D A := by
  refine csSup_le (admissibleValues_nonempty (D.unionSet A)) ?_
  rintro x ⟨f, c, hf, rfl⟩
  let g : ℂ → ℂ := fun z => f z * (q_hl D A z) ^ 2
  have hg_diff : DifferentiableOn ℂ g (D.unionSet A)ᶜ :=
    hf.diff.mul ((q_hl_holomorphic D A).pow 2)
  have hg_tend : Tendsto (fun z : ℂ => z * g z) (cocompact ℂ) (𝓝 c) := by
    have hmul : Tendsto (fun z : ℂ => (z * f z) * (q_hl D A z) ^ 2) (cocompact ℂ)
        (𝓝 (c * (1 : ℂ) ^ 2)) :=
      hf.tendsto_infty.mul ((q_hl_tendsto_infty D A).pow 2)
    simpa only [one_pow, mul_one, g, mul_assoc] using hmul
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sep⟩ := exists_inflation_margin D
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D
  have hq_cont_lam : ContinuousOn (q_hl D A) (scaledDomain D A lam) :=
    (q_hl_holomorphic_scaled D A hlam1 hlam_sep).continuousOn
  -- For every `δ ∈ (0, δ₀]`, bound `‖c‖` by the circle integrals of `‖q_hl‖²` at radius `r_j + δ`
  have hc_le : ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ →
      ‖c‖ ≤ ∑ j ∈ A, ((D.radius j + δ) / (2 * π)) *
        ∫ θ in (0 : ℝ)..(2 * π), ‖q_hl D A (radialPoint D j θ δ)‖ ^ 2 := by
    intro δ hδ_pos hδ_le
    have hδ_sep : ∀ i j : Fin n, i ≠ j →
        (D.radius i + 2 * δ) + (D.radius j + 2 * δ) < dist (D.center i) (D.center j) := by
      intro i j hij
      linarith [hδ₀_sep i j hij]
    have hc_eq := multiCircle_cauchy_infty D A hg_diff hg_tend hδ_pos hδ_sep
    rw [hc_eq]
    refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun j hj => ?_)
    have hr_pos : 0 < D.radius j + δ := add_pos (D.radius_pos j) hδ_pos
    have h2pi_norm : ‖(2 * π * I : ℂ)⁻¹‖ = (2 * π)⁻¹ := by
      simp only [norm_inv, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    rw [norm_mul, h2pi_norm]
    have hrad_notMem : ∀ θ : ℝ, radialPoint D j θ δ ∈ (D.unionSet A)ᶜ := by
      intro θ hU
      simp only [DiskFamily.unionSet, DiskFamily.disk, Set.mem_iUnion, mem_closedBall,
        exists_prop] at hU
      obtain ⟨k, _, hle⟩ := hU
      have hdist_j : dist (radialPoint D j θ δ) (D.center j) = D.radius j + δ := by
        rw [dist_eq_norm, radialPoint, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
      by_cases hkj : k = j
      · subst hkj; linarith
      · have htri := dist_triangle (D.center k) (radialPoint D j θ δ) (D.center j)
        rw [dist_comm (D.center k) (radialPoint D j θ δ)] at htri
        linarith [hδ_sep k j hkj]
    have hcircle_le : ‖∮ ζ in C(D.center j, D.radius j + δ), g ζ‖ ≤
        (D.radius j + δ) * ∫ θ in (0 : ℝ)..(2 * π), ‖q_hl D A (radialPoint D j θ δ)‖ ^ 2 := by
      rw [circleIntegral]
      refine le_trans (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le) ?_
      rw [← intervalIntegral.integral_const_mul]
      have hint1 : IntervalIntegrable (fun θ : ℝ =>
          ‖deriv (circleMap (D.center j) (D.radius j + δ)) θ •
            g (circleMap (D.center j) (D.radius j + δ) θ)‖) MeasureTheory.volume 0 (2 * π) := by
        refine ContinuousOn.intervalIntegrable ?_
        refine Continuous.continuousOn ?_
        refine Continuous.norm ?_
        have hcm : Continuous (fun θ : ℝ => circleMap (D.center j) (D.radius j + δ) θ) :=
          continuous_circleMap _ _
        have hderiv_cm : Continuous (fun θ : ℝ => deriv (circleMap (D.center j) (D.radius j + δ)) θ) := by
          have : (fun θ : ℝ => deriv (circleMap (D.center j) (D.radius j + δ)) θ) =
              fun θ => circleMap 0 (D.radius j + δ) θ * I :=
            funext fun θ => deriv_circleMap _ _ _
          rw [this]
          exact (continuous_circleMap _ _).mul continuous_const
        have hg_comp : Continuous (fun θ : ℝ => g (circleMap (D.center j) (D.radius j + δ) θ)) := by
          refine ContinuousOn.comp_continuous hg_diff.continuousOn hcm fun θ => ?_
          have hcm_eq : circleMap (D.center j) (D.radius j + δ) θ = radialPoint D j θ δ := by
            simp [circleMap, radialPoint]
          rw [hcm_eq]
          exact hrad_notMem θ
        exact hderiv_cm.smul hg_comp
      have hint2 : IntervalIntegrable (fun θ : ℝ =>
          (D.radius j + δ) * ‖q_hl D A (radialPoint D j θ δ)‖ ^ 2)
          MeasureTheory.volume 0 (2 * π) := by
        refine ContinuousOn.intervalIntegrable (Continuous.continuousOn ?_)
        refine continuous_const.mul (Continuous.pow (Continuous.norm ?_) 2)
        have hrad_cont : Continuous (fun θ : ℝ => radialPoint D j θ δ) := by
          unfold radialPoint
          exact continuous_const.add
            (continuous_const.mul (Complex.continuous_exp.comp
              (Complex.continuous_ofReal.mul continuous_const)))
        exact hq_cont_lam.comp_continuous hrad_cont fun θ =>
          compl_unionSet_subset_scaledDomain D A hlam1 (hrad_notMem θ)
      refine intervalIntegral.integral_mono_on Real.two_pi_pos.le hint1 hint2 fun θ _ => ?_
      have hcm_eq : circleMap (D.center j) (D.radius j + δ) θ = radialPoint D j θ δ := by
        simp [circleMap, radialPoint]
      rw [deriv_circleMap, hcm_eq, smul_eq_mul, norm_mul, norm_mul, norm_circleMap_zero,
        abs_of_pos hr_pos, Complex.norm_I, mul_one]
      have hg_norm : ‖g (radialPoint D j θ δ)‖ ≤ ‖q_hl D A (radialPoint D j θ δ)‖ ^ 2 := by
        dsimp only [g]
        rw [norm_mul, norm_pow]
        have hf_le : ‖f (radialPoint D j θ δ)‖ ≤ 1 := hf.norm_le _ (hrad_notMem θ)
        nlinarith [sq_nonneg ‖q_hl D A (radialPoint D j θ δ)‖]
      exact mul_le_mul_of_nonneg_left hg_norm hr_pos.le
    calc
      (2 * π)⁻¹ * ‖∮ ζ in C(D.center j, D.radius j + δ), g ζ‖
          ≤ (2 * π)⁻¹ * ((D.radius j + δ) *
              ∫ θ in (0 : ℝ)..(2 * π), ‖q_hl D A (radialPoint D j θ δ)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hcircle_le (by positivity)
      _ = (D.radius j + δ) / (2 * π) *
            ∫ θ in (0 : ℝ)..(2 * π), ‖q_hl D A (radialPoint D j θ δ)‖ ^ 2 := by ring
  -- Send `δ → 0⁺` via dominated convergence on `[0, 2π]`
  have hrhs_tend : Tendsto (fun δ : ℝ =>
      ∑ j ∈ A, ((D.radius j + δ) / (2 * π)) *
        ∫ θ in (0 : ℝ)..(2 * π), ‖q_hl D A (radialPoint D j θ δ)‖ ^ 2)
      (𝓝[>] 0) (𝓝 (gamma_hl D A)) := by
    rw [← boundary_norm_sq_integral_eq_gamma_hl D A]
    refine tendsto_finsetSum A fun j hj => ?_
    have hcoeff : Tendsto (fun δ : ℝ => (D.radius j + δ) / (2 * π)) (𝓝[>] 0)
        (𝓝 (D.radius j / (2 * π))) := by
      have h1 : Tendsto (fun δ : ℝ => (D.radius j + δ) / (2 * π)) (𝓝 0)
          (𝓝 ((D.radius j + 0) / (2 * π))) :=
        ((tendsto_const_nhds.add tendsto_id).div_const (2 * π))
      rw [add_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    refine hcoeff.mul ?_
    -- Show `(δ, θ) ↦ radialPoint D j θ δ` maps `[0, δ₀] × [0, 2π]` continuously into `Ω_λ`
    have hmap_mem : ∀ δ ∈ Set.Icc (0 : ℝ) δ₀, ∀ θ : ℝ,
        radialPoint D j θ δ ∈ scaledDomain D A lam := by
      intro δ hδ θ
      by_cases hδ0 : δ = 0
      · subst hδ0
        exact radialPoint_mem_scaledDomain D A hlam1 hj θ
      · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ.1 (Ne.symm hδ0)
        refine compl_unionSet_subset_scaledDomain D A hlam1 ?_
        intro hU
        simp only [DiskFamily.unionSet, DiskFamily.disk, Set.mem_iUnion, mem_closedBall,
          exists_prop] at hU
        obtain ⟨k, _, hle⟩ := hU
        have hr_pos : 0 < D.radius j + δ := add_pos (D.radius_pos j) hδ_pos
        have hdist_j : dist (radialPoint D j θ δ) (D.center j) = D.radius j + δ := by
          rw [dist_eq_norm, radialPoint, add_sub_cancel_left, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
        by_cases hkj : k = j
        · subst hkj; linarith
        · have htri := dist_triangle (D.center k) (radialPoint D j θ δ) (D.center j)
          rw [dist_comm (D.center k) (radialPoint D j θ δ)] at htri
          linarith [hδ₀_sep k j hkj, hδ.2]
    have hrad_joint : Continuous (fun p : ℝ × ℝ => radialPoint D j p.2 p.1) := by
      unfold radialPoint
      refine continuous_const.add (Continuous.mul ?_ ?_)
      · exact Complex.continuous_ofReal.comp (continuous_const.add continuous_fst)
      · exact Complex.continuous_exp.comp
          ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)
    have hcomp_cont : ContinuousOn (fun p : ℝ × ℝ => ‖q_hl D A (radialPoint D j p.2 p.1)‖ ^ 2)
        (Set.Icc 0 δ₀ ×ˢ Set.Icc 0 (2 * π)) := by
      refine ContinuousOn.pow (ContinuousOn.norm ?_) 2
      exact hq_cont_lam.comp hrad_joint.continuousOn fun p hp => hmap_mem p.1 hp.1 p.2
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hcomp_cont
    have hIoo : Set.Ioo (0 : ℝ) δ₀ ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT hδ₀_pos
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence (fun _ => max M 0)
      ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [hIoo] with δ hδ
      have hcont_θ : Continuous (fun θ : ℝ => ‖q_hl D A (radialPoint D j θ δ)‖ ^ 2) := by
        refine Continuous.pow (Continuous.norm ?_) 2
        refine hq_cont_lam.comp_continuous (hrad_joint.comp (continuous_const.prodMk continuous_id)) ?_
        intro θ
        exact hmap_mem δ ⟨hδ.1.le, hδ.2.le⟩ θ
      exact hcont_θ.aestronglyMeasurable
    · filter_upwards [hIoo] with δ hδ
      refine Filter.Eventually.of_forall fun θ hθ => ?_
      have hθ_icc : θ ∈ Set.Icc (0 : ℝ) (2 * π) := by
        rw [Set.uIoc_of_le Real.two_pi_pos.le] at hθ
        exact ⟨hθ.1.le, hθ.2⟩
      exact le_trans (hM (δ, θ) ⟨⟨hδ.1.le, hδ.2.le⟩, hθ_icc⟩) (le_max_left M 0)
    · refine Filter.Eventually.of_forall fun θ _ => ?_
      have hopen_lam : IsOpen (scaledDomain D A lam) := isOpen_scaledDomain D A lam
      have hcont_at : ContinuousAt (fun δ : ℝ => ‖q_hl D A (radialPoint D j θ δ)‖ ^ 2) 0 := by
        refine ContinuousAt.pow (ContinuousAt.norm ?_) 2
        have hq_at : ContinuousAt (q_hl D A) (radialPoint D j θ 0) :=
          hq_cont_lam.continuousAt (hopen_lam.mem_nhds (radialPoint_mem_scaledDomain D A hlam1 hj θ))
        have hrad_at : ContinuousAt (fun δ : ℝ => radialPoint D j θ δ) 0 :=
          (hrad_joint.comp (continuous_id.prodMk continuous_const)).continuousAt
        exact hq_at.comp hrad_at
      exact hcont_at.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto hrhs_tend ?_
  filter_upwards [Ioo_mem_nhdsGT hδ₀_pos] with δ hδ
  exact hc_le δ hδ.1 hδ.2.le

end GarabedianUpperBound

end

end AnalyticCapacitySubadditivity
