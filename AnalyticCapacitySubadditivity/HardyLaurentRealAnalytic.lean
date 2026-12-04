import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Within
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.ClassicalInterface
import AnalyticCapacitySubadditivity.HilbertHardyLaurent
import AnalyticCapacitySubadditivity.SchifferHadamardCircle
import AnalyticCapacitySubadditivity.GarabedianNonvanishing

/-!
# 1-Variable Real-Analyticity of Hardy–Laurent Kernels Under Radius Scaling

This file establishes real-analyticity (`AnalyticOnNhd ℝ`) on `Set.Ioc (0 : ℝ) 1` (in fact on an
open interval `Set.Ioo (0 : ℝ) R_max` or `Set.Ioo (0 : ℝ) ρ` with `1 < ρ < R_max`) for the
1-parameter radius-scaled Hardy–Laurent operators, coefficient vectors, interior Szegő–Garabedian
defect `Psi_hl`, boundary bilinear combination `Pw_hl`, and boundary Schiffer–Hadamard kernel
`Kw_hl`.
-/

noncomputable section

open scoped Real BigOperators InnerProductSpace ENNReal Topology
open Complex Set Metric Filter

namespace AnalyticCapacitySubadditivity

/-!
## Section 1: Real-Analyticity Combinators on Complex Banach and Hilbert Spaces
-/

section AnalyticCombinators

private lemma hlra_two_toReal_pos : (0 : ℝ) < (2 : ℝ≥0∞).toReal := by
  norm_num

private lemma hlra_lp2_memLp_iff {ι : Type*} {f : ι → ℂ} :
    Memℓp f 2 ↔ Summable (fun i : ι => ‖f i‖ ^ 2) := by
  rw [memℓp_gen_iff hlra_two_toReal_pos]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]

private lemma hlra_lp2_norm_sq_eq_tsum {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    ‖x‖ ^ 2 = ∑' i : ι, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum hlra_two_toReal_pos x
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using h

private lemma hlra_lp2_summable_norm_sq {ι : Type*} (x : lp (fun _ : ι => ℂ) 2) :
    Summable (fun i : ι => ‖x i‖ ^ 2) :=
  hlra_lp2_memLp_iff.mp x.2

private lemma hlra_summable_prod_of_fintype_nonneg {F β : Type*} [Fintype F] [DecidableEq β]
    {f : F × β → ℝ} (hf_nonneg : ∀ p, 0 ≤ f p)
    (hf_fiber : ∀ a : F, Summable (fun b : β => f (a, b))) :
    Summable f ∧ (∑' p : F × β, f p) = ∑ a : F, ∑' b : β, f (a, b) := by
  classical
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

/-- Restriction of a holomorphic Banach-space-valued function to the real line is real-analytic. -/
lemma analyticAt_of_differentiableOn_complex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {U : Set ℂ} {f : ℂ → E} {t₀ : ℝ}
    (hU : IsOpen U) (hf : DifferentiableOn ℂ f U) (ht₀ : (t₀ : ℂ) ∈ U) :
    AnalyticAt ℝ (fun t : ℝ => f (t : ℂ)) t₀ := by
  have hAnC : AnalyticAt ℂ f (t₀ : ℂ) := hf.analyticAt (hU.mem_nhds ht₀)
  exact (hAnC.restrictScalars (𝕜 := ℝ)).comp (Complex.ofRealCLM.analyticAt t₀)

/-- `t ↦ t ^ a` is real-analytic at every `t₀ > 0`. -/
lemma analyticAt_rpow_const_of_pos {t₀ : ℝ} (ht₀ : 0 < t₀) (a : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => t ^ a) t₀ := by
  have hc : AnalyticAt ℂ (fun z : ℂ => z ^ (a : ℂ)) (t₀ : ℂ) :=
    analyticAt_id.cpow analyticAt_const (Or.inl (by simpa using ht₀))
  have hr : AnalyticAt ℝ (fun t : ℝ => ((t : ℂ) ^ (a : ℂ)).re) t₀ := hc.re_ofReal
  refine hr.congr ?_
  filter_upwards [isOpen_Ioi.mem_nhds ht₀] with t ht
  rw [← Complex.ofReal_cpow ht.le a, Complex.ofReal_re]

/-- `Real.sqrt` is real-analytic at every `t₀ > 0`. -/
lemma analyticAt_sqrt_of_pos {t₀ : ℝ} (ht₀ : 0 < t₀) :
    AnalyticAt ℝ Real.sqrt t₀ := by
  have h := analyticAt_rpow_const_of_pos ht₀ (1 / 2 : ℝ)
  exact h.congr (Eventually.of_forall fun t => (Real.sqrt_eq_rpow t).symm)

/-- The Hilbert-space adjoint map `T ↦ T.adjoint` as a continuous `ℝ`-linear map. -/
def adjointCLM_R (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous
    { toFun := fun T => T.adjoint
      map_add' := fun T S => map_add (ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := H) (F := H)) T S
      map_smul' := fun r T => by
        change ((r : ℂ) • T).adjoint = (r : ℂ) • T.adjoint
        rw [map_smulₛₗ]
        simp }
    1
    (fun T => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul,
        ContinuousLinearMap.adjoint.norm_map, le_refl])

lemma analyticAt_clm_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {f : ℝ → (H →L[ℂ] H)} {t₀ : ℝ} (hf : AnalyticAt ℝ f t₀) :
    AnalyticAt ℝ (fun t => (f t).adjoint) t₀ :=
  ((adjointCLM_R H).analyticAt (f t₀)).comp hf

/-- Entrywise complex conjugation `lp2Conj` on `ℓ²(ι, ℂ)` as a continuous `ℝ`-linear map. -/
def lp2ConjCLM_R (ι : Type*) : lp (fun _ : ι => ℂ) 2 →L[ℝ] lp (fun _ : ι => ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := lp2Conj
      map_add' := fun x y => by ext i; simp [lp2Conj_apply]
      map_smul' := fun r x => by
        ext i
        change starRingEnd ℂ ((r : ℂ) * x i) = (r : ℂ) * starRingEnd ℂ (x i)
        simp }
    1
    (fun x => by simp [lp2Conj_norm])

lemma analyticAt_lp2Conj {ι : Type*} {f : ℝ → lp (fun _ : ι => ℂ) 2} {t₀ : ℝ}
    (hf : AnalyticAt ℝ f t₀) :
    AnalyticAt ℝ (fun t => lp2Conj (f t)) t₀ :=
  ((lp2ConjCLM_R ι).analyticAt (f t₀)).comp hf

/-- Composition of bounded `ℂ`-linear endomorphisms as a continuous `ℝ`-bilinear map. -/
def clmCompBilin_R (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) →L[ℝ] (H →L[ℂ] H) :=
  LinearMap.mkContinuous₂
    { toFun := fun T =>
        { toFun := fun S => T.comp S
          map_add' := fun S₁ S₂ => T.comp_add S₁ S₂
          map_smul' := fun r S => by
            ext x
            change T ((r : ℂ) • S x) = (r : ℂ) • T (S x)
            exact map_smul T (r : ℂ) (S x) }
      map_add' := fun T₁ T₂ => by ext S x; simp
      map_smul' := fun r T => by
        ext S x
        change ((r : ℂ) • T) (S x) = (r : ℂ) • T (S x)
        rfl }
    1
    (fun T S => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact ContinuousLinearMap.opNorm_comp_le T S)

lemma analyticAt_clm_comp {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T S : ℝ → (H →L[ℂ] H)} {t₀ : ℝ}
    (hT : AnalyticAt ℝ T t₀) (hS : AnalyticAt ℝ S t₀) :
    AnalyticAt ℝ (fun t => (T t).comp (S t)) t₀ :=
  ((clmCompBilin_R H).analyticAt_bilinear (T t₀, S t₀)).comp₂ hT hS

/-- Evaluation `(T, x) ↦ T x` as a continuous `ℝ`-bilinear map. -/
def clmApplyBilin_R (H : Type*) [NormedAddCommGroup H] [NormedSpace ℂ H] :
    (H →L[ℂ] H) →L[ℝ] H →L[ℝ] H :=
  LinearMap.mkContinuous₂
    { toFun := fun T =>
        { toFun := fun x => T x
          map_add' := fun x y => map_add T x y
          map_smul' := fun r x => by
            change T ((r : ℂ) • x) = (r : ℂ) • T x
            exact map_smul T (r : ℂ) x }
      map_add' := fun T₁ T₂ => by ext x; rfl
      map_smul' := fun r T => by ext x; rfl }
    1
    (fun T x => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact T.le_opNorm x)

lemma hl_analyticAt_clm_apply {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    {T : ℝ → (H →L[ℂ] H)} {x : ℝ → H} {t₀ : ℝ}
    (hT : AnalyticAt ℝ T t₀) (hx : AnalyticAt ℝ x t₀) :
    AnalyticAt ℝ (fun t => T t (x t)) t₀ :=
  ((clmApplyBilin_R H).analyticAt_bilinear (T t₀, x t₀)).comp₂ hT hx

/-- The complex inner product `(x, y) ↦ ⟪x, y⟫_ℂ` as a continuous `ℝ`-bilinear map. -/
def innerBilin_R (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    H →L[ℝ] H →L[ℝ] ℂ :=
  LinearMap.mkContinuous₂
    { toFun := fun x =>
        { toFun := fun y => ⟪x, y⟫_ℂ
          map_add' := fun y₁ y₂ => inner_add_right x y₁ y₂
          map_smul' := fun r y => by
            change ⟪x, (r : ℂ) • y⟫_ℂ = (r : ℂ) * ⟪x, y⟫_ℂ
            exact inner_smul_right x y (r : ℂ) }
      map_add' := fun x₁ x₂ => by ext y; exact inner_add_left x₁ x₂ y
      map_smul' := fun r x => by
        ext y
        change ⟪(r : ℂ) • x, y⟫_ℂ = (r : ℂ) * ⟪x, y⟫_ℂ
        rw [inner_smul_left]
        simp }
    1
    (fun x y => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      exact norm_inner_le_norm x y)

lemma analyticAt_inner_complex {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x y : ℝ → H} {t₀ : ℝ} (hx : AnalyticAt ℝ x t₀) (hy : AnalyticAt ℝ y t₀) :
    AnalyticAt ℝ (fun t => ⟪x t, y t⟫_ℂ) t₀ :=
  ((innerBilin_R H).analyticAt_bilinear (x t₀, y t₀)).comp₂ hx hy

/-- Inversion `T ↦ Ring.inverse T` on `H →L[ℂ] H` preserves `AnalyticAt ℝ` at every unit. -/
lemma analyticAt_clm_ring_inverse {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [CompleteSpace H] {T : ℝ → (H →L[ℂ] H)} {t₀ : ℝ}
    (hT : AnalyticAt ℝ T t₀) (u : (H →L[ℂ] H)ˣ) (hu : (u : H →L[ℂ] H) = T t₀) :
    AnalyticAt ℝ (fun t => Ring.inverse (T t)) t₀ := by
  have hinvC : AnalyticAt ℂ Ring.inverse (u : H →L[ℂ] H) := analyticAt_inverse (𝕜 := ℂ) u
  have hinvR : AnalyticAt ℝ Ring.inverse (T t₀) := by
    rw [← hu]
    exact hinvC.restrictScalars (𝕜 := ℝ)
  exact hinvR.comp hT

lemma analyticAt_complex_conj {f : ℝ → ℂ} {t₀ : ℝ} (hf : AnalyticAt ℝ f t₀) :
    AnalyticAt ℝ (fun t => starRingEnd ℂ (f t)) t₀ :=
  (Complex.conjCLE.toContinuousLinearMap.analyticAt (f t₀)).comp hf

lemma analyticAt_complex_re {f : ℝ → ℂ} {t₀ : ℝ} (hf : AnalyticAt ℝ f t₀) :
    AnalyticAt ℝ (fun t => (f t).re) t₀ :=
  (Complex.reCLM.analyticAt (f t₀)).comp hf

lemma analyticAt_complex_norm_sq {f : ℝ → ℂ} {t₀ : ℝ} (hf : AnalyticAt ℝ f t₀) :
    AnalyticAt ℝ (fun t => ‖f t‖ ^ 2) t₀ := by
  have h : AnalyticAt ℝ (fun t => (f t * starRingEnd ℂ (f t)).re) t₀ :=
    analyticAt_complex_re (hf.fun_mul (analyticAt_complex_conj hf))
  refine h.congr (Eventually.of_forall fun t => ?_)
  dsimp only
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

end AnalyticCombinators

/-!
## Section 2: 1-Parameter Radius-Scaling Family `scaleDiskFamily` and `scaleDiskFamilyGen`
-/

/-- Shrinking radii keeps every exterior point `w ∉ D.unionSet A` outside `D_t.unionSet A`. -/
lemma scaleDiskFamily_mem_compl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    w ∉ (scaleDiskFamily D t ht).unionSet A := by
  intro hmem
  apply hw
  simp only [DiskFamily.unionSet, DiskFamily.disk, scaleDiskFamily, Set.mem_iUnion, mem_closedBall,
    exists_prop] at hmem ⊢
  rcases hmem with ⟨j, hj, hle⟩
  refine ⟨j, hj, ?_⟩
  have hr : 0 < D.radius j := D.radius_pos j
  exact le_trans hle (by nlinarith [ht.1, ht.2])

/-- Generalized 1-parameter radius-scaling family valid for `0 < t ≤ R_max`, where `R_max`
satisfies the strict pairwise separation bound `R_max * (r_i + r_j) < dist z_i z_j`. -/
def scaleDiskFamilyGen {n : ℕ} (D : DiskFamily n) {R_max : ℝ}
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (t : ℝ) (ht : 0 < t) (htR : t ≤ R_max) : DiskFamily n where
  center := D.center
  radius := fun j => t * D.radius j
  radius_pos := fun j => mul_pos ht (D.radius_pos j)
  disjoint := fun i j hij => by
    have h := hR_sep i j hij
    have hpos : 0 < D.radius i + D.radius j := add_pos (D.radius_pos i) (D.radius_pos j)
    have hle : t * (D.radius i + D.radius j) ≤ R_max * (D.radius i + D.radius j) :=
      mul_le_mul_of_nonneg_right htR hpos.le
    linarith

lemma scaleDiskFamilyGen_eq_scaleDiskFamily {n : ℕ} (D : DiskFamily n) {R_max : ℝ}
    (hR1 : 1 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    scaleDiskFamilyGen D hR_sep t ht.1 (ht.2.trans hR1.le) = scaleDiskFamily D t ht := rfl

lemma scaleDiskFamilyGen_mem_compl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} {R_max : ℝ}
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    {t : ℝ} (ht : 0 < t) (htR : t ≤ R_max) :
    w ∉ (scaleDiskFamilyGen D hR_sep t ht htR).unionSet A := by
  intro hmem
  simp only [DiskFamily.unionSet, DiskFamily.disk, scaleDiskFamilyGen, Set.mem_iUnion,
    mem_closedBall, exists_prop] at hmem
  rcases hmem with ⟨j, hj, hle⟩
  have h1 := hR_w j hj
  have h2 : t * D.radius j ≤ R_max * D.radius j :=
    mul_le_mul_of_nonneg_right htR (D.radius_pos j).le
  linarith

/-- Canonical strict upper scaling factor `R_max > 1` for a disk family `D`, subset `A`,
and exterior point `w ∉ D.unionSet A`. -/
def maxScaleFactor {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) : ℝ :=
  Classical.choose (exists_scaling_factor_for_point D A hw)

lemma maxScaleFactor_gt_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) :
    1 < maxScaleFactor D A hw :=
  (Classical.choose_spec (exists_scaling_factor_for_point D A hw)).1

lemma maxScaleFactor_sep {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) :
    ∀ i j : Fin n, i ≠ j →
      maxScaleFactor D A hw * (D.radius i + D.radius j) < dist (D.center i) (D.center j) :=
  (Classical.choose_spec (exists_scaling_factor_for_point D A hw)).2.1

lemma maxScaleFactor_w {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) :
    ∀ j ∈ A, maxScaleFactor D A hw * D.radius j < dist w (D.center j) :=
  (Classical.choose_spec (exists_scaling_factor_for_point D A hw)).2.2

/-- Strict positivity of `Psi_hl` along the entire scaled family `t ∈ (0, 1]`. -/
theorem Psi_hl_scaleDiskFamily_pos {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D.unionSet A) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    0 < Psi_hl (scaleDiskFamily D t ht) A w :=
  Psi_hl_pos_unconditional (scaleDiskFamily D t ht) A (scaleDiskFamily_mem_compl D A hw ht)

/-!
## Section 3: Real-Analyticity of `K_op`, `(K_op).adjoint`, `B_op`, and `Ring.inverse B_op`
-/

/-- Exact homogeneous scaling of `K_entry` under uniform radius scaling `r_j ↦ t * r_j`. -/
lemma K_entry_scale {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {t : ℝ} (ht : 0 < t) (htR : t ≤ R_max) (p : DiskIdx n A × DiskIdx n A) :
    K_entry (scaleDiskFamilyGen D hR_sep t ht htR) A p =
      (t : ℂ) ^ (p.1.2 + p.2.2 + 1) * K_entry D A p := by
  rcases p with ⟨⟨j, l⟩, ⟨i, k⟩⟩
  simp only [K_entry, scaleDiskFamilyGen]
  split_ifs with hji
  · simp
  · rw [hlEntry_succ_succ, hlEntry_succ_succ]
    have hri : 0 ≤ D.radius i.1 := (D.radius_pos i.1).le
    have hrj : 0 ≤ D.radius j.1 := (D.radius_pos j.1).le
    have hmul : (t * D.radius i.1) ^ ((k : ℝ) + 1 / 2) * (t * D.radius j.1) ^ ((l : ℝ) + 1 / 2) =
        t ^ (l + k + 1) * (D.radius i.1 ^ ((k : ℝ) + 1 / 2) * D.radius j.1 ^ ((l : ℝ) + 1 / 2)) := by
      rw [Real.mul_rpow ht.le hri, Real.mul_rpow ht.le hrj]
      have hexp : t ^ ((k : ℝ) + 1 / 2) * t ^ ((l : ℝ) + 1 / 2) = t ^ (l + k + 1) := by
        rw [← Real.rpow_add ht]
        have hsum : (k : ℝ) + 1 / 2 + ((l : ℝ) + 1 / 2) = ((l + k + 1 : ℕ) : ℝ) := by
          push_cast; ring
        rw [hsum, Real.rpow_natCast]
      calc
        t ^ ((k : ℝ) + 1 / 2) * D.radius i.1 ^ ((k : ℝ) + 1 / 2) *
            (t ^ ((l : ℝ) + 1 / 2) * D.radius j.1 ^ ((l : ℝ) + 1 / 2))
            = (t ^ ((k : ℝ) + 1 / 2) * t ^ ((l : ℝ) + 1 / 2)) *
              (D.radius i.1 ^ ((k : ℝ) + 1 / 2) * D.radius j.1 ^ ((l : ℝ) + 1 / 2)) := by ring
        _ = t ^ (l + k + 1) *
              (D.radius i.1 ^ ((k : ℝ) + 1 / 2) * D.radius j.1 ^ ((l : ℝ) + 1 / 2)) := by
            rw [hexp]
    rw [hmul, Complex.ofReal_mul, Complex.ofReal_pow]
    ring

/-- Degree-`N` homogeneous kernel slice of `K_entry D A`. -/
def K_homog_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (N : ℕ)
    (p : DiskIdx n A × DiskIdx n A) : ℂ :=
  if p.1.2 + p.2.2 + 1 = N then K_entry D A p else 0

lemma K_homog_entry_hs {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (N : ℕ) :
    Summable (fun p : DiskIdx n A × DiskIdx n A => ‖K_homog_entry D A N p‖ ^ 2) := by
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_) (K_entry_hs D A)
  unfold K_homog_entry
  split_ifs
  · exact le_rfl
  · simp

/-- Degree-`N` homogeneous Hilbert–Schmidt operator `K_homog D A N`. -/
def K_homog {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (N : ℕ) :
    DiskHilbert n A →L[ℂ] DiskHilbert n A :=
  hsOp (K_homog_entry D A N) (K_homog_entry_hs D A N)

lemma K_homog_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (N : ℕ)
    (x : DiskHilbert n A) (jl : DiskIdx n A) :
    K_homog D A N x jl = ∑' ik : DiskIdx n A, K_homog_entry D A N (jl, ik) * x ik :=
  hsOp_apply _ _ x jl

/-- Exponential operator-norm decay of `K_homog D A N` controlled by the `R_max`-scaled family. -/
lemma K_homog_norm_le {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (N : ℕ) :
    ‖K_homog D A N‖ ≤
      Real.sqrt (∑' p : DiskIdx n A × DiskIdx n A,
        ‖K_entry (scaleDiskFamilyGen D hR_sep R_max hR0 le_rfl) A p‖ ^ 2) * (R_max⁻¹) ^ N := by
  set D_R := scaleDiskFamilyGen D hR_sep R_max hR0 le_rfl
  have htsum_le :
      (∑' p : DiskIdx n A × DiskIdx n A, ‖K_homog_entry D A N p‖ ^ 2) ≤
        (R_max⁻¹) ^ (2 * N) *
          (∑' p : DiskIdx n A × DiskIdx n A, ‖K_entry D_R A p‖ ^ 2) := by
    rw [← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun p => ?_) (K_homog_entry_hs D A N)
      ((K_entry_hs D_R A).mul_left _)
    unfold K_homog_entry
    split_ifs with hN
    · rw [K_entry_scale D A hR_sep hR0 le_rfl p, hN, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hR0.le, mul_pow, ← pow_mul, mul_comm N 2,
        ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hR0.ne', one_pow, one_mul]
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (pow_nonneg (inv_nonneg.mpr hR0.le) _) (sq_nonneg _)
  have h1 : ‖K_homog D A N‖ ≤
      Real.sqrt (∑' p : DiskIdx n A × DiskIdx n A, ‖K_homog_entry D A N p‖ ^ 2) :=
    hsOp_norm_le _ _
  have h2 : Real.sqrt (∑' p : DiskIdx n A × DiskIdx n A, ‖K_homog_entry D A N p‖ ^ 2) ≤
      Real.sqrt ((R_max⁻¹) ^ (2 * N) *
        (∑' p : DiskIdx n A × DiskIdx n A, ‖K_entry D_R A p‖ ^ 2)) :=
    Real.sqrt_le_sqrt htsum_le
  have hsqrt : Real.sqrt ((R_max⁻¹) ^ (2 * N) *
      (∑' p : DiskIdx n A × DiskIdx n A, ‖K_entry D_R A p‖ ^ 2)) =
      Real.sqrt (∑' p : DiskIdx n A × DiskIdx n A, ‖K_entry D_R A p‖ ^ 2) * (R_max⁻¹) ^ N := by
    rw [Real.sqrt_mul (pow_nonneg (inv_nonneg.mpr hR0.le) _),
      show (R_max⁻¹) ^ (2 * N) = ((R_max⁻¹) ^ N) ^ 2 by rw [← pow_mul, mul_comm],
      Real.sqrt_sq (pow_nonneg (inv_nonneg.mpr hR0.le) _), mul_comm]
  linarith

/-- Complex analytic power-series extension of `t ↦ K_op (D_t) A` on `Metric.ball 0 R_max`. -/
def K_op_C {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z : ℂ) :
    DiskHilbert n A →L[ℂ] DiskHilbert n A :=
  ∑' N : ℕ, z ^ N • K_homog D A N

lemma K_op_C_summable {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {z : ℂ} (hz : ‖z‖ < R_max) :
    Summable (fun N : ℕ => z ^ N • K_homog D A N) := by
  set D_R := scaleDiskFamilyGen D hR_sep R_max hR0 le_rfl
  set C := Real.sqrt (∑' p : DiskIdx n A × DiskIdx n A, ‖K_entry D_R A p‖ ^ 2)
  have hq0 : 0 ≤ ‖z‖ / R_max := div_nonneg (norm_nonneg z) hR0.le
  have hq1 : ‖z‖ / R_max < 1 := (div_lt_one hR0).mpr hz
  refine Summable.of_norm_bounded (g := fun N => C * (‖z‖ / R_max) ^ N)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left C) fun N => ?_
  rw [norm_smul, norm_pow]
  calc
    ‖z‖ ^ N * ‖K_homog D A N‖ ≤ ‖z‖ ^ N * (C * (R_max⁻¹) ^ N) :=
      mul_le_mul_of_nonneg_left (K_homog_norm_le D A hR0 hR_sep N) (pow_nonneg (norm_nonneg z) N)
    _ = C * (‖z‖ / R_max) ^ N := by rw [div_eq_mul_inv, mul_pow]; ring

lemma K_op_C_differentiableOn {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    DifferentiableOn ℂ (K_op_C D A) (Metric.ball 0 R_max) := by
  set D_R := scaleDiskFamilyGen D hR_sep R_max hR0 le_rfl
  set C := Real.sqrt (∑' p : DiskIdx n A × DiskIdx n A, ‖K_entry D_R A p‖ ^ 2)
  intro z₀ hz₀
  have hz₀_lt : ‖z₀‖ < R_max := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
  set r : ℝ := (‖z₀‖ + R_max) / 2 with hr_def
  have hr_pos : 0 < r := by linarith [norm_nonneg z₀, hr_def]
  have hr_lt : r < R_max := by linarith [hr_def]
  have hz₀_r : z₀ ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hr_def]
  have hdiff_r : DifferentiableOn ℂ (K_op_C D A) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun N : ℕ => C * (r / R_max) ^ N)
      ((summable_geometric_of_lt_one (div_nonneg hr_pos.le hR0.le)
        ((div_lt_one hR0).mpr hr_lt)).mul_left C)
      (fun N => (differentiableOn_id.fun_pow N).fun_smul (differentiableOn_const _))
      Metric.isOpen_ball fun N z hz => ?_
    have hz_le : ‖z‖ ≤ r := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < r).le
    rw [norm_smul, norm_pow]
    calc
      ‖z‖ ^ N * ‖K_homog D A N‖ ≤ r ^ N * (C * (R_max⁻¹) ^ N) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz_le N)
          (K_homog_norm_le D A hR0 hR_sep N) (norm_nonneg _) (pow_nonneg hr_pos.le N)
      _ = C * (r / R_max) ^ N := by rw [div_eq_mul_inv, mul_pow]; ring
  exact (hdiff_r.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀_r)).differentiableWithinAt

/-- Real-parameter extension of `t ↦ K_op (D_t) A`. -/
def K_op_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (t : ℝ) :
    DiskHilbert n A →L[ℂ] DiskHilbert n A :=
  K_op_C D A (t : ℂ)

theorem analyticOnNhd_K_op_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    AnalyticOnNhd ℝ (K_op_ext D A) (Set.Ioo (-R_max) R_max) := by
  intro t ht
  have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) R_max := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact abs_lt.mpr ht
  exact analyticAt_of_differentiableOn_complex Metric.isOpen_ball
    (K_op_C_differentiableOn D A hR0 hR_sep) ht_mem

/-- On `0 < t < R_max`, `K_op_ext D A t` agrees identically with `K_op (D_t) A`. -/
theorem K_op_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {t : ℝ} (ht : 0 < t) (htR : t < R_max) :
    K_op_ext D A t = K_op (scaleDiskFamilyGen D hR_sep t ht htR.le) A := by
  set D_t := scaleDiskFamilyGen D hR_sep t ht htR.le with hDt_def
  have hsum_op : Summable (fun N : ℕ => (t : ℂ) ^ N • K_homog D A N) :=
    K_op_C_summable D A hR0 hR_sep (z := (t : ℂ))
      (by simpa [Complex.norm_real, Real.norm_of_nonneg ht.le] using htR)
  apply ContinuousLinearMap.ext
  intro x
  ext jl
  rcases jl with ⟨j, l⟩
  let evalOp : (DiskHilbert n A →L[ℂ] DiskHilbert n A) →L[ℂ] ℂ :=
    (lp.evalCLM ℂ (fun _ : DiskIdx n A => ℂ) 2 (j, l)).comp
      (ContinuousLinearMap.apply ℂ (DiskHilbert n A) x)
  have heval_apply : ∀ T : DiskHilbert n A →L[ℂ] DiskHilbert n A, evalOp T = T x (j, l) := fun _ => rfl
  rw [← heval_apply, K_op_ext, K_op_C, evalOp.map_tsum hsum_op]
  simp only [heval_apply, smul_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, K_homog_apply]
  have hterm : ∀ N : ℕ,
      (t : ℂ) ^ N * (∑' ik : DiskIdx n A, K_homog_entry D A N ((j, l), ik) * x ik) =
        if l + 1 ≤ N then
          ∑ i : { i : Fin n // i ∈ A }, K_entry D_t A ((j, l), (i, N - (l + 1))) * x (i, N - (l + 1))
        else 0 := by
    intro N
    by_cases hN : l + 1 ≤ N
    · simp only [hN, ↓reduceIte]
      set k : ℕ := N - (l + 1)
      have hk : l + k + 1 = N := by omega
      have hfin : (∑' ik : DiskIdx n A, K_homog_entry D A N ((j, l), ik) * x ik) =
          ∑ ik ∈ (Finset.univ : Finset { i : Fin n // i ∈ A }).image (fun i => (i, k)),
            K_homog_entry D A N ((j, l), ik) * x ik := by
        refine tsum_eq_sum fun ik hik => ?_
        have hne : l + ik.2 + 1 ≠ N := by
          intro heq
          apply hik
          exact Finset.mem_image.mpr ⟨ik.1, Finset.mem_univ _, Prod.ext rfl (by omega)⟩
        simp [K_homog_entry, hne]
      rw [hfin, Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [K_homog_entry, hk, ↓reduceIte]
      rw [hDt_def, K_entry_scale D A hR_sep ht htR.le ((j, l), (i, k)), hk]
      ring
    · simp only [hN, ↓reduceIte]
      have hzero : ∀ ik : DiskIdx n A, K_homog_entry D A N ((j, l), ik) * x ik = 0 := by
        intro ik
        have hne : l + ik.2 + 1 ≠ N := by omega
        simp [K_homog_entry, hne]
      simp [hzero]
  simp_rw [hterm]
  have hsplit : ∀ (m : ℕ) (f : ℕ → ℂ), (∀ N < m, f N = 0) →
      (∑' N : ℕ, f N) = ∑' k : ℕ, f (k + m) := by
    intro m
    induction m with
    | zero => intro f _; simp
    | succ m ih =>
      intro f hf0
      by_cases hs : Summable f
      · rw [hs.tsum_eq_zero_add, hf0 0 (Nat.zero_lt_succ m), zero_add]
        have hrec := ih (fun k => f (k + 1)) (fun k hk => hf0 (k + 1) (Nat.succ_lt_succ hk))
        rw [hrec]
        refine tsum_congr fun k => congrArg f (by omega)
      · have hs' : ¬ Summable (fun k => f (k + (m + 1))) := fun h =>
          hs ((summable_nat_add_iff (m + 1)).mp h)
        rw [tsum_eq_zero_of_not_summable hs, tsum_eq_zero_of_not_summable hs']
  have hshift :
      (∑' N : ℕ, if l + 1 ≤ N then
          ∑ i : { i : Fin n // i ∈ A }, K_entry D_t A ((j, l), (i, N - (l + 1))) * x (i, N - (l + 1))
        else 0) =
      ∑' k : ℕ, ∑ i : { i : Fin n // i ∈ A }, K_entry D_t A ((j, l), (i, k)) * x (i, k) := by
    rw [hsplit (l + 1) _ (fun N hN => by simp [Nat.not_le.mpr hN])]
    refine tsum_congr fun k => ?_
    have hk : l + 1 ≤ k + (l + 1) := by omega
    simp only [hk, ↓reduceIte]
    simp
  rw [hshift, K_op_apply]
  have hrow_sum : Summable (fun ik : DiskIdx n A => K_entry D_t A ((j, l), ik) * x ik) := by
    have hK_row : Summable (fun ik : DiskIdx n A => ‖K_entry D_t A ((j, l), ik)‖ ^ 2) :=
      (K_entry_hs D_t A).prod_factor (j, l)
    have hdom : Summable (fun ik : DiskIdx n A =>
        (‖K_entry D_t A ((j, l), ik)‖ ^ 2 + ‖x ik‖ ^ 2) / 2) :=
      (hK_row.add (hlra_lp2_summable_norm_sq x)).div_const 2
    refine Summable.of_norm_bounded hdom fun ik => ?_
    rw [norm_mul]
    have hsq : 0 ≤ (‖K_entry D_t A ((j, l), ik)‖ - ‖x ik‖) ^ 2 := sq_nonneg _
    have hexp : (‖K_entry D_t A ((j, l), ik)‖ - ‖x ik‖) ^ 2 =
        ‖K_entry D_t A ((j, l), ik)‖ ^ 2 - 2 * (‖K_entry D_t A ((j, l), ik)‖ * ‖x ik‖) + ‖x ik‖ ^ 2 := by ring
    linarith
  have hfiber : ∀ i : { i : Fin n // i ∈ A },
      Summable (fun k : ℕ => K_entry D_t A ((j, l), (i, k)) * x (i, k)) := fun i =>
    hrow_sum.comp_injective (fun k₁ k₂ h => (Prod.mk.inj h).2)
  symm
  rw [hrow_sum.tsum_prod' hfiber, tsum_fintype, ← Summable.tsum_finsetSum (fun i _ => hfiber i)]

theorem analyticOnNhd_K_op_ext_adjoint {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    AnalyticOnNhd ℝ (fun t => (K_op_ext D A t).adjoint) (Set.Ioo (-R_max) R_max) :=
  fun t ht => analyticAt_clm_adjoint (analyticOnNhd_K_op_ext D A hR0 hR_sep t ht)

/-- Real-parameter extension of `t ↦ B_op (D_t) A = 1 + (K_op (D_t) A)† (K_op (D_t) A)`. -/
def B_op_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (t : ℝ) :
    DiskHilbert n A →L[ℂ] DiskHilbert n A :=
  ContinuousLinearMap.id ℂ (DiskHilbert n A) + (K_op_ext D A t).adjoint.comp (K_op_ext D A t)

theorem analyticOnNhd_B_op_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    AnalyticOnNhd ℝ (B_op_ext D A) (Set.Ioo (-R_max) R_max) := by
  intro t ht
  exact analyticAt_const.add
    (analyticAt_clm_comp (analyticOnNhd_K_op_ext_adjoint D A hR0 hR_sep t ht)
      (analyticOnNhd_K_op_ext D A hR0 hR_sep t ht))

lemma B_op_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {t : ℝ} (ht : 0 < t) (htR : t < R_max) :
    B_op_ext D A t = B_op (scaleDiskFamilyGen D hR_sep t ht htR.le) A := by
  rw [B_op_ext, B_op_def, K_op_ext_eq D A hR0 hR_sep ht htR]

/-- Unit witnessing invertibility of `B_op D' A` inside `DiskHilbert n A →L[ℂ] DiskHilbert n A`. -/
def B_op_unit {n : ℕ} (D' : DiskFamily n) (A : Finset (Fin n)) :
    (DiskHilbert n A →L[ℂ] DiskHilbert n A)ˣ where
  val := (B_equiv D' A : DiskHilbert n A →L[ℂ] DiskHilbert n A)
  inv := ((B_equiv D' A).symm : DiskHilbert n A →L[ℂ] DiskHilbert n A)
  val_inv := by
    apply ContinuousLinearMap.ext
    intro x
    exact (B_equiv D' A).apply_symm_apply x
  inv_val := by
    apply ContinuousLinearMap.ext
    intro x
    exact (B_equiv D' A).symm_apply_apply x

lemma B_op_unit_val {n : ℕ} (D' : DiskFamily n) (A : Finset (Fin n)) :
    (B_op_unit D' A : DiskHilbert n A →L[ℂ] DiskHilbert n A) = B_op D' A := by
  apply ContinuousLinearMap.ext
  intro x
  exact B_equiv_apply D' A x

lemma ring_inverse_B_op {n : ℕ} (D' : DiskFamily n) (A : Finset (Fin n)) :
    Ring.inverse (B_op D' A) = ((B_equiv D' A).symm : DiskHilbert n A →L[ℂ] DiskHilbert n A) := by
  rw [← B_op_unit_val D' A, Ring.inverse_unit]
  rfl

theorem analyticOnNhd_B_op_ext_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    AnalyticOnNhd ℝ (fun t => Ring.inverse (B_op_ext D A t)) (Set.Ioo 0 R_max) := by
  intro t ht
  have ht_big : t ∈ Set.Ioo (-R_max) R_max := ⟨by linarith [ht.1], ht.2⟩
  have hB := analyticOnNhd_B_op_ext D A hR0 hR_sep t ht_big
  set D_t := scaleDiskFamilyGen D hR_sep t ht.1 ht.2.le
  refine analyticAt_clm_ring_inverse hB (B_op_unit D_t A) ?_
  rw [B_op_unit_val, B_op_ext_eq D A hR0 hR_sep ht.1 ht.2]

lemma B_op_ext_inv_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {t : ℝ} (ht : 0 < t) (htR : t < R_max) :
    Ring.inverse (B_op_ext D A t) =
      ((B_equiv (scaleDiskFamilyGen D hR_sep t ht htR.le) A).symm :
        DiskHilbert n A →L[ℂ] DiskHilbert n A) := by
  rw [B_op_ext_eq D A hR0 hR_sep ht htR, ring_inverse_B_op]

/-!
## Section 4: Real-Analyticity of `v_vec`, `phi_vec`, `u_vec`, `u_w_vec`, and Interior `H_hl, q_hl, Psi_hl`
-/

/-- Real-parameter extension of `t ↦ v_vec (D_t) A`. -/
def v_vec_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (t : ℝ) : DiskHilbert n A :=
  Real.sqrt t • v_vec D A

theorem analyticOnNhd_v_vec_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    AnalyticOnNhd ℝ (v_vec_ext D A) (Set.Ioi 0) :=
  fun _ ht => (analyticAt_sqrt_of_pos ht).fun_smul analyticAt_const

lemma v_vec_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {t : ℝ} (ht : 0 < t) (htR : t ≤ R_max) :
    v_vec_ext D A t = v_vec (scaleDiskFamilyGen D hR_sep t ht htR) A := by
  ext p
  change (Real.sqrt t : ℂ) * v_vec D A p = v_vec (scaleDiskFamilyGen D hR_sep t ht htR) A p
  simp only [v_vec_apply, scaleDiskFamilyGen]
  split_ifs
  · rw [← Complex.ofReal_mul, Real.sqrt_mul ht.le]
  · simp

/-- Mode-`k` slice of `phi_entry D A w` in `DiskHilbert n A`. -/
def phi_mode_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (k : ℕ)
    (p : DiskIdx n A) : ℂ :=
  if p.2 = k then phi_entry D A w p else 0

lemma phi_mode_entry_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (k : ℕ) :
    Memℓp (phi_mode_entry D A w k) 2 := by
  rw [hlra_lp2_memLp_iff]
  refine summable_of_ne_finset_zero
    (s := (Finset.univ : Finset { j : Fin n // j ∈ A }).image (fun j => (j, k))) fun p hp => ?_
  have hp2 : p.2 ≠ k := by
    intro hk
    apply hp
    exact Finset.mem_image.mpr ⟨p.1, Finset.mem_univ _, Prod.ext rfl hk.symm⟩
  simp [phi_mode_entry, hp2]

def phi_mode {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (k : ℕ) :
    DiskHilbert n A :=
  ⟨phi_mode_entry D A w k, phi_mode_entry_memLp D A w k⟩

@[simp]
lemma phi_mode_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (k : ℕ)
    (p : DiskIdx n A) :
    phi_mode D A w k p = if p.2 = k then phi_entry D A w p else 0 := rfl

lemma phi_entry_scale {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (z : ℂ) {t : ℝ} (ht : 0 < t) (htR : t ≤ R_max) (p : DiskIdx n A) :
    phi_entry (scaleDiskFamilyGen D hR_sep t ht htR) A z p =
      (Real.sqrt t : ℂ) * (t : ℂ) ^ p.2 * phi_entry D A z p := by
  simp only [phi_entry, scaleDiskFamilyGen]
  have hr : 0 ≤ D.radius p.1.1 := (D.radius_pos p.1.1).le
  have hpow : (t * D.radius p.1.1) ^ ((p.2 : ℝ) + 1 / 2) =
      Real.sqrt t * t ^ p.2 * D.radius p.1.1 ^ ((p.2 : ℝ) + 1 / 2) := by
    rw [Real.mul_rpow ht.le hr, Real.rpow_add ht, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    ring
  rw [hpow, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_pow]
  ring

lemma phi_mode_norm_le {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) (k : ℕ) :
    let D_R := scaleDiskFamilyGen D hR_sep R_max hR0 le_rfl
    let hw_R := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w hR0 le_rfl
    ‖phi_mode D A w k‖ ≤ (‖phi_vec D_R A w hw_R‖ / Real.sqrt R_max) * (R_max⁻¹) ^ k := by
  intro D_R hw_R
  have hsq : ‖phi_mode D A w k‖ ^ 2 ≤
      ((‖phi_vec D_R A w hw_R‖ / Real.sqrt R_max) * (R_max⁻¹) ^ k) ^ 2 := by
    rw [hlra_lp2_norm_sq_eq_tsum, mul_pow, div_pow, Real.sq_sqrt hR0.le,
      hlra_lp2_norm_sq_eq_tsum, div_eq_mul_inv, mul_assoc, ← tsum_mul_right]
    refine Summable.tsum_le_tsum (fun p => ?_) (hlra_lp2_summable_norm_sq _)
      ((hlra_lp2_summable_norm_sq _).mul_right _)
    simp only [phi_mode_apply, phi_vec_apply]
    split_ifs with hk
    · rw [phi_entry_scale D A hR_sep w hR0 le_rfl p, hk, norm_mul, norm_mul, norm_pow,
        Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.norm_of_nonneg hR0.le, mul_pow, mul_pow, Real.sq_sqrt hR0.le]
      have hne : R_max ≠ 0 := hR0.ne'
      have hpow_ne : R_max ^ k ≠ 0 := pow_ne_zero k hne
      rw [inv_pow]
      field_simp [hne, hpow_ne]
      exact le_rfl
    · simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      exact mul_nonneg (sq_nonneg _)
        (mul_nonneg (inv_nonneg.mpr hR0.le) (sq_nonneg _))
  have hrhs_nn : 0 ≤ (‖phi_vec D_R A w hw_R‖ / Real.sqrt R_max) * (R_max⁻¹) ^ k :=
    mul_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      (pow_nonneg (inv_nonneg.mpr hR0.le) _)
  nlinarith [norm_nonneg (phi_mode D A w k)]

/-- Complex power series `∑' k, z ^ k • phi_mode D A w k` converging on `Metric.ball 0 R_max`. -/
def phi_series_C {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (z : ℂ) :
    DiskHilbert n A :=
  ∑' k : ℕ, z ^ k • phi_mode D A w k

lemma phi_series_C_summable {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    {z : ℂ} (hz : ‖z‖ < R_max) :
    Summable (fun k : ℕ => z ^ k • phi_mode D A w k) := by
  set D_R := scaleDiskFamilyGen D hR_sep R_max hR0 le_rfl
  set hw_R := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w hR0 le_rfl
  set C := ‖phi_vec D_R A w hw_R‖ / Real.sqrt R_max
  have hq0 : 0 ≤ ‖z‖ / R_max := div_nonneg (norm_nonneg z) hR0.le
  have hq1 : ‖z‖ / R_max < 1 := (div_lt_one hR0).mpr hz
  refine Summable.of_norm_bounded (g := fun k => C * (‖z‖ / R_max) ^ k)
    ((summable_geometric_of_lt_one hq0 hq1).mul_left C) fun k => ?_
  rw [norm_smul, norm_pow]
  calc
    ‖z‖ ^ k * ‖phi_mode D A w k‖ ≤ ‖z‖ ^ k * (C * (R_max⁻¹) ^ k) :=
      mul_le_mul_of_nonneg_left (phi_mode_norm_le D A hR0 hR_sep hR_w k) (pow_nonneg (norm_nonneg z) k)
    _ = C * (‖z‖ / R_max) ^ k := by rw [div_eq_mul_inv, mul_pow]; ring

lemma phi_series_C_differentiableOn {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {R_max : ℝ} (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    DifferentiableOn ℂ (phi_series_C D A w) (Metric.ball 0 R_max) := by
  set D_R := scaleDiskFamilyGen D hR_sep R_max hR0 le_rfl
  set hw_R := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w hR0 le_rfl
  set C := ‖phi_vec D_R A w hw_R‖ / Real.sqrt R_max
  intro z₀ hz₀
  have hz₀_lt : ‖z₀‖ < R_max := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
  set r : ℝ := (‖z₀‖ + R_max) / 2 with hr_def
  have hr_pos : 0 < r := by linarith [norm_nonneg z₀, hr_def]
  have hr_lt : r < R_max := by linarith [hr_def]
  have hz₀_r : z₀ ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hr_def]
  have hdiff_r : DifferentiableOn ℂ (phi_series_C D A w) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm
      (u := fun k : ℕ => C * (r / R_max) ^ k)
      ((summable_geometric_of_lt_one (div_nonneg hr_pos.le hR0.le)
        ((div_lt_one hR0).mpr hr_lt)).mul_left C)
      (fun k => (differentiableOn_id.fun_pow k).fun_smul (differentiableOn_const _))
      Metric.isOpen_ball fun k z hz => ?_
    have hz_le : ‖z‖ ≤ r := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < r).le
    rw [norm_smul, norm_pow]
    calc
      ‖z‖ ^ k * ‖phi_mode D A w k‖ ≤ r ^ k * (C * (R_max⁻¹) ^ k) :=
        mul_le_mul (pow_le_pow_left₀ (norm_nonneg z) hz_le k)
          (phi_mode_norm_le D A hR0 hR_sep hR_w k) (norm_nonneg _) (pow_nonneg hr_pos.le k)
      _ = C * (r / R_max) ^ k := by rw [div_eq_mul_inv, mul_pow]; ring
  exact (hdiff_r.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀_r)).differentiableWithinAt

/-- Real-parameter extension of `t ↦ phi_vec (D_t) A w`. -/
def phi_vec_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (t : ℝ) :
    DiskHilbert n A :=
  Real.sqrt t • phi_series_C D A w (t : ℂ)

theorem analyticOnNhd_phi_vec_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {R_max : ℝ} (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (phi_vec_ext D A w) (Set.Ioo 0 R_max) := by
  intro t ht
  have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) R_max := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  exact (analyticAt_sqrt_of_pos ht.1).fun_smul
    (analyticAt_of_differentiableOn_complex Metric.isOpen_ball
      (phi_series_C_differentiableOn D A hR0 hR_sep hR_w) ht_mem)

lemma phi_vec_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    {t : ℝ} (ht : 0 < t) (htR : t < R_max) :
    phi_vec_ext D A w t =
      phi_vec (scaleDiskFamilyGen D hR_sep t ht htR.le) A w
        (scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht htR.le) := by
  have hsum := phi_series_C_summable D A hR0 hR_sep hR_w (z := (t : ℂ))
    (by simpa [Complex.norm_real, Real.norm_of_nonneg ht.le] using htR)
  ext p
  change (Real.sqrt t : ℂ) * (phi_series_C D A w (t : ℂ)) p =
    phi_entry (scaleDiskFamilyGen D hR_sep t ht htR.le) A w p
  have heval : (phi_series_C D A w (t : ℂ)) p =
      ∑' k : ℕ, ((t : ℂ) ^ k • phi_mode D A w k) p :=
    (lp.evalCLM ℂ (fun _ : DiskIdx n A => ℂ) 2 p).map_tsum hsum
  rw [heval]
  have htsum : (∑' k : ℕ, ((t : ℂ) ^ k • phi_mode D A w k) p) =
      (t : ℂ) ^ p.2 * phi_entry D A w p := by
    rw [tsum_eq_single p.2]
    · simp [phi_mode_apply]
    · intro k hk
      simp [phi_mode_apply, Ne.symm hk]
  rw [htsum, phi_entry_scale D A hR_sep w ht htR.le p]
  ring

/-- Real-parameter extension of `t ↦ u_vec (D_t) A`. -/
def u_vec_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (t : ℝ) : DiskHilbert n A :=
  (Ring.inverse (B_op_ext D A t)) (v_vec_ext D A t)

theorem analyticOnNhd_u_vec_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    AnalyticOnNhd ℝ (u_vec_ext D A) (Set.Ioo 0 R_max) :=
  fun t ht =>
    hl_analyticAt_clm_apply (analyticOnNhd_B_op_ext_inv D A hR0 hR_sep t ht)
      (analyticOnNhd_v_vec_ext D A t ht.1)

lemma u_vec_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {t : ℝ} (ht : 0 < t) (htR : t < R_max) :
    u_vec_ext D A t = u_vec (scaleDiskFamilyGen D hR_sep t ht htR.le) A := by
  rw [u_vec_ext, B_op_ext_inv_eq D A hR0 hR_sep ht htR, v_vec_ext_eq D A hR_sep ht htR.le]
  rfl

/-- Real-parameter extension of `t ↦ u_w_vec (D_t) A w`. -/
def uw_vec_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (t : ℝ) :
    DiskHilbert n A :=
  (Ring.inverse (B_op_ext D A t)) (lp2Conj (phi_vec_ext D A w t))

theorem analyticOnNhd_uw_vec_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {R_max : ℝ} (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (uw_vec_ext D A w) (Set.Ioo 0 R_max) :=
  fun t ht =>
    hl_analyticAt_clm_apply (analyticOnNhd_B_op_ext_inv D A hR0 hR_sep t ht)
      (analyticAt_lp2Conj (analyticOnNhd_phi_vec_ext D A hR0 hR_sep hR_w t ht))

lemma uw_vec_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    {t : ℝ} (ht : 0 < t) (htR : t < R_max) :
    uw_vec_ext D A w t =
      u_w_vec (scaleDiskFamilyGen D hR_sep t ht htR.le) A w
        (scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht htR.le) := by
  rw [uw_vec_ext, B_op_ext_inv_eq D A hR0 hR_sep ht htR,
    phi_vec_ext_eq D A hR0 hR_sep hR_w ht htR]
  rfl

/-- Real-parameter extensions of interior evaluations `H_hl (D_t) A w`, `q_hl (D_t) A w`,
and `Psi_hl (D_t) A w`. -/
def H_hl_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (t : ℝ) : ℂ :=
  ⟪lp2Conj (phi_vec_ext D A w t), u_vec_ext D A t⟫_ℂ

def q_hl_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (t : ℝ) : ℂ :=
  1 + ⟪lp2Conj (phi_vec_ext D A w t), lp2Conj (K_op_ext D A t (u_vec_ext D A t))⟫_ℂ

def Psi_hl_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (t : ℝ) : ℝ :=
  ‖q_hl_ext D A w t‖ ^ 2 - ‖H_hl_ext D A w t‖ ^ 2

theorem analyticOnNhd_H_hl_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {R_max : ℝ} (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (H_hl_ext D A w) (Set.Ioo 0 R_max) :=
  fun t ht =>
    analyticAt_inner_complex
      (analyticAt_lp2Conj (analyticOnNhd_phi_vec_ext D A hR0 hR_sep hR_w t ht))
      (analyticOnNhd_u_vec_ext D A hR0 hR_sep t ht)

theorem analyticOnNhd_q_hl_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {R_max : ℝ} (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (q_hl_ext D A w) (Set.Ioo 0 R_max) := by
  intro t ht
  have ht_big : t ∈ Set.Ioo (-R_max) R_max := ⟨by linarith [ht.1], ht.2⟩
  have hKu : AnalyticAt ℝ (fun s => K_op_ext D A s (u_vec_ext D A s)) t :=
    hl_analyticAt_clm_apply (analyticOnNhd_K_op_ext D A hR0 hR_sep t ht_big)
      (analyticOnNhd_u_vec_ext D A hR0 hR_sep t ht)
  exact analyticAt_const.add
    (analyticAt_inner_complex
      (analyticAt_lp2Conj (analyticOnNhd_phi_vec_ext D A hR0 hR_sep hR_w t ht))
      (analyticAt_lp2Conj hKu))

theorem analyticOnNhd_Psi_hl_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {R_max : ℝ} (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (Psi_hl_ext D A w) (Set.Ioo 0 R_max) :=
  fun t ht =>
    (analyticAt_complex_norm_sq (analyticOnNhd_q_hl_ext D A hR0 hR_sep hR_w t ht)).sub
      (analyticAt_complex_norm_sq (analyticOnNhd_H_hl_ext D A hR0 hR_sep hR_w t ht))

lemma H_hl_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    {t : ℝ} (ht : 0 < t) (htR : t < R_max) :
    H_hl_ext D A w t = H_hl (scaleDiskFamilyGen D hR_sep t ht htR.le) A w := by
  rw [H_hl_ext, phi_vec_ext_eq D A hR0 hR_sep hR_w ht htR, u_vec_ext_eq D A hR0 hR_sep ht htR,
    ← H_hl_eq_inner]

lemma q_hl_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    {t : ℝ} (ht : 0 < t) (htR : t < R_max) :
    q_hl_ext D A w t = q_hl (scaleDiskFamilyGen D hR_sep t ht htR.le) A w := by
  rw [q_hl_ext, phi_vec_ext_eq D A hR0 hR_sep hR_w ht htR, K_op_ext_eq D A hR0 hR_sep ht htR,
    u_vec_ext_eq D A hR0 hR_sep ht htR, ← q_hl_eq_inner]

lemma Psi_hl_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} {R_max : ℝ}
    (hR0 : 0 < R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    {t : ℝ} (ht : 0 < t) (htR : t < R_max) :
    Psi_hl_ext D A w t = Psi_hl (scaleDiskFamilyGen D hR_sep t ht htR.le) A w := by
  rw [Psi_hl_ext, Psi_hl, q_hl_ext_eq D A hR0 hR_sep hR_w ht htR,
    H_hl_ext_eq D A hR0 hR_sep hR_w ht htR]


/-!
## Section 5: The `S_ρ` Bootstrap (`diagDecay` and Boosted Coefficient Vectors)
-/

/-- Raw coordinatewise diagonal decay `x (j, k) ↦ ρ⁻ᵏ x (j, k)`. -/
def diagDecay_raw {n : ℕ} {A : Finset (Fin n)} (ρ : ℝ) (x : DiskHilbert n A)
    (p : DiskIdx n A) : ℂ :=
  ((ρ⁻¹ ^ p.2 : ℝ) : ℂ) * x p

lemma diagDecay_raw_memLp {n : ℕ} {A : Finset (Fin n)} {ρ : ℝ} (hρ : 1 < ρ)
    (x : DiskHilbert n A) : Memℓp (diagDecay_raw ρ x) 2 := by
  have hρ0 : 0 < ρ := by linarith
  have hinv_le : ρ⁻¹ ≤ 1 := (inv_le_one₀ hρ0).mpr hρ.le
  rw [hlra_lp2_memLp_iff]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun p => ?_)
    (hlra_lp2_summable_norm_sq x)
  have hpow0 : 0 ≤ ρ⁻¹ ^ p.2 := pow_nonneg (inv_nonneg.mpr hρ0.le) p.2
  have hpow1 : ρ⁻¹ ^ p.2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hρ0.le) hinv_le
  simp only [diagDecay_raw, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow0, mul_pow]
  have hsq1 : (ρ⁻¹ ^ p.2) ^ 2 ≤ 1 := by nlinarith
  nlinarith [sq_nonneg ‖x p‖]

/-- Bounded diagonal contraction `diagDecay ρ hρ : DiskHilbert n A →L[ℂ] DiskHilbert n A`
acting by `(diagDecay ρ hρ x) (j, k) = ρ⁻ᵏ x (j, k)`. -/
def diagDecay {n : ℕ} {A : Finset (Fin n)} (ρ : ℝ) (hρ : 1 < ρ) :
    DiskHilbert n A →L[ℂ] DiskHilbert n A :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨diagDecay_raw ρ x, diagDecay_raw_memLp hρ x⟩
      map_add' := fun x y => by
        ext p
        change ((ρ⁻¹ ^ p.2 : ℝ) : ℂ) * (x p + y p) =
          ((ρ⁻¹ ^ p.2 : ℝ) : ℂ) * x p + ((ρ⁻¹ ^ p.2 : ℝ) : ℂ) * y p
        ring
      map_smul' := fun c x => by ext p; simp [diagDecay_raw]; ring }
    1
    (fun x => by
      have hρ0 : 0 < ρ := by linarith
      have hinv_le : ρ⁻¹ ≤ 1 := (inv_le_one₀ hρ0).mpr hρ.le
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      have hsq : ‖(⟨diagDecay_raw ρ x, diagDecay_raw_memLp hρ x⟩ : DiskHilbert n A)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        rw [hlra_lp2_norm_sq_eq_tsum, hlra_lp2_norm_sq_eq_tsum]
        refine Summable.tsum_le_tsum (fun p => ?_)
          (hlra_lp2_summable_norm_sq ⟨diagDecay_raw ρ x, diagDecay_raw_memLp hρ x⟩)
          (hlra_lp2_summable_norm_sq x)
        have hpow0 : 0 ≤ ρ⁻¹ ^ p.2 := pow_nonneg (inv_nonneg.mpr hρ0.le) p.2
        have hpow1 : ρ⁻¹ ^ p.2 ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hρ0.le) hinv_le
        change ‖((ρ⁻¹ ^ p.2 : ℝ) : ℂ) * x p‖ ^ 2 ≤ ‖x p‖ ^ 2
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpow0, mul_pow]
        have hsq1 : (ρ⁻¹ ^ p.2) ^ 2 ≤ 1 := by nlinarith
        nlinarith [sq_nonneg ‖x p‖]
      nlinarith [norm_nonneg (⟨diagDecay_raw ρ x, diagDecay_raw_memLp hρ x⟩ : DiskHilbert n A),
        norm_nonneg x])

@[simp]
lemma diagDecay_apply {n : ℕ} {A : Finset (Fin n)} (ρ : ℝ) (hρ : 1 < ρ)
    (x : DiskHilbert n A) (p : DiskIdx n A) :
    diagDecay ρ hρ x p = ((ρ⁻¹ ^ p.2 : ℝ) : ℂ) * x p := rfl

/-- Exact algebraic `S_ρ` bootstrap identity for `K_op`. -/
lemma K_op_bootstrap {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max ρ t : ℝ}
    (hρ : 1 < ρ)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (ht : 0 < t) (hρtR : ρ * t ≤ R_max) (x : DiskHilbert n A) (p : DiskIdx n A) :
    let htR : t ≤ R_max := by nlinarith
    let hρt0 : 0 < ρ * t := mul_pos (by linarith) ht
    ((ρ ^ p.2 : ℝ) : ℂ) * (K_op (scaleDiskFamilyGen D hR_sep t ht htR) A x) p =
      ((ρ⁻¹ : ℝ) : ℂ) *
        (K_op (scaleDiskFamilyGen D hR_sep (ρ * t) hρt0 hρtR) A (diagDecay ρ hρ x)) p := by
  intro htR hρt0
  have hρ0 : 0 < ρ := by linarith
  have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  rw [K_op_apply, K_op_apply, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun ik => ?_
  simp only [diagDecay_apply]
  rw [K_entry_scale D A hR_sep ht htR (p, ik),
    K_entry_scale D A hR_sep hρt0 hρtR (p, ik)]
  push_cast
  rw [mul_pow, inv_pow]
  have hpow : (ρ : ℂ) ^ (p.2 + ik.2 + 1) = (ρ : ℂ) ^ p.2 * (ρ : ℂ) ^ ik.2 * (ρ : ℂ) := by
    rw [pow_add, pow_add, pow_one]
  rw [hpow]
  field_simp [hρne]

/-- Exact algebraic `S_ρ` bootstrap identity for `(K_op).adjoint`. -/
lemma K_op_adjoint_bootstrap {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {R_max ρ t : ℝ}
    (hρ : 1 < ρ)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (ht : 0 < t) (hρtR : ρ * t ≤ R_max) (y : DiskHilbert n A) (p : DiskIdx n A) :
    let htR : t ≤ R_max := by nlinarith
    let hρt0 : 0 < ρ * t := mul_pos (by linarith) ht
    ((ρ ^ p.2 : ℝ) : ℂ) * ((K_op (scaleDiskFamilyGen D hR_sep t ht htR) A).adjoint y) p =
      ((ρ⁻¹ : ℝ) : ℂ) *
        ((K_op (scaleDiskFamilyGen D hR_sep (ρ * t) hρt0 hρtR) A).adjoint (diagDecay ρ hρ y)) p := by
  intro htR hρt0
  have hρ0 : 0 < ρ := by linarith
  have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hρ0.ne'
  rw [K_op_adjoint_apply, K_op_adjoint_apply, ← tsum_mul_left, ← tsum_mul_left]
  refine tsum_congr fun jl => ?_
  simp only [diagDecay_apply]
  rw [K_entry_scale D A hR_sep ht htR (jl, p),
    K_entry_scale D A hR_sep hρt0 hρtR (jl, p),
    map_mul, map_mul, map_pow, map_pow, Complex.conj_ofReal, Complex.conj_ofReal]
  push_cast
  rw [mul_pow, inv_pow]
  have hpow : (ρ : ℂ) ^ (jl.2 + p.2 + 1) = (ρ : ℂ) ^ jl.2 * (ρ : ℂ) ^ p.2 * (ρ : ℂ) := by
    rw [pow_add, pow_add, pow_one]
  rw [hpow]
  field_simp [hρne]

/-- Boosted `u_vec` satisfying `u_vec_boosted t p = ρ^(p.2) * u_vec (D_t) A p`. -/
def u_vec_boosted {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (ρ : ℝ) (hρ : 1 < ρ)
    (t : ℝ) : DiskHilbert n A :=
  v_vec_ext D A t -
    ρ⁻¹ • ((K_op_ext D A (ρ * t)).adjoint (diagDecay ρ hρ (K_op_ext D A t (u_vec_ext D A t))))

/-- Boosted `K_op u_vec` satisfying `Ku_vec_boosted t p = ρ^(p.2) * (K_op (D_t) A (u_vec (D_t) A)) p`. -/
def Ku_vec_boosted {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (ρ : ℝ) (hρ : 1 < ρ)
    (t : ℝ) : DiskHilbert n A :=
  ρ⁻¹ • (K_op_ext D A (ρ * t) (diagDecay ρ hρ (u_vec_ext D A t)))

/-- Boosted `u_w_vec` satisfying `uw_vec_boosted t p = ρ^(p.2) * u_w_vec (D_t) A w p`. -/
def uw_vec_boosted {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (ρ : ℝ) (hρ : 1 < ρ)
    (t : ℝ) : DiskHilbert n A :=
  (ρ ^ (-(1 / 2 : ℝ))) • lp2Conj (phi_vec_ext D A w (ρ * t)) -
    ρ⁻¹ • ((K_op_ext D A (ρ * t)).adjoint (diagDecay ρ hρ (K_op_ext D A t (uw_vec_ext D A w t))))

/-- Boosted `K_op u_w_vec` satisfying `Kuw_vec_boosted t p = ρ^(p.2) * (K_op (D_t) A (u_w_vec (D_t) A w)) p`. -/
def Kuw_vec_boosted {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (ρ : ℝ) (hρ : 1 < ρ)
    (t : ℝ) : DiskHilbert n A :=
  ρ⁻¹ • (K_op_ext D A (ρ * t) (diagDecay ρ hρ (uw_vec_ext D A w t)))

theorem analyticOnNhd_u_vec_boosted {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    AnalyticOnNhd ℝ (u_vec_boosted D A ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  have hρt_lt : ρ * t < R_max := by nlinarith [ht.1, ht.2]
  have hρt_pos : 0 < ρ * t := mul_pos (by linarith) ht.1
  have hmul : AnalyticAt ℝ (fun s : ℝ => ρ * s) t := analyticAt_const.fun_mul analyticAt_id
  have hK_ρt_adj : AnalyticAt ℝ (fun s : ℝ => (K_op_ext D A (ρ * s)).adjoint) t :=
    (analyticOnNhd_K_op_ext_adjoint D A hR0 hR_sep (ρ * t) ⟨by linarith, hρt_lt⟩).comp hmul
  have hKu : AnalyticAt ℝ (fun s : ℝ => K_op_ext D A s (u_vec_ext D A s)) t :=
    hl_analyticAt_clm_apply
      (analyticOnNhd_K_op_ext D A hR0 hR_sep t ⟨by linarith [ht.1], htR⟩)
      (analyticOnNhd_u_vec_ext D A hR0 hR_sep t ⟨ht.1, htR⟩)
  have hD_Ku : AnalyticAt ℝ (fun s : ℝ => diagDecay ρ hρ (K_op_ext D A s (u_vec_ext D A s))) t :=
    hl_analyticAt_clm_apply analyticAt_const hKu
  exact (analyticOnNhd_v_vec_ext D A t ht.1).sub
    (analyticAt_const.fun_smul (hl_analyticAt_clm_apply hK_ρt_adj hD_Ku))

theorem analyticOnNhd_Ku_vec_boosted {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    AnalyticOnNhd ℝ (Ku_vec_boosted D A ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  have hρt_lt : ρ * t < R_max := by nlinarith [ht.1, ht.2]
  have hρt_pos : 0 < ρ * t := mul_pos (by linarith) ht.1
  have hmul : AnalyticAt ℝ (fun s : ℝ => ρ * s) t := analyticAt_const.fun_mul analyticAt_id
  have hK_ρt : AnalyticAt ℝ (fun s : ℝ => K_op_ext D A (ρ * s)) t :=
    (analyticOnNhd_K_op_ext D A hR0 hR_sep (ρ * t) ⟨by linarith, hρt_lt⟩).comp hmul
  have hD_u : AnalyticAt ℝ (fun s : ℝ => diagDecay ρ hρ (u_vec_ext D A s)) t :=
    hl_analyticAt_clm_apply analyticAt_const (analyticOnNhd_u_vec_ext D A hR0 hR_sep t ⟨ht.1, htR⟩)
  exact analyticAt_const.fun_smul (hl_analyticAt_clm_apply hK_ρt hD_u)

theorem analyticOnNhd_uw_vec_boosted {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (uw_vec_boosted D A w ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  have hρt_lt : ρ * t < R_max := by nlinarith [ht.1, ht.2]
  have hρt_pos : 0 < ρ * t := mul_pos (by linarith) ht.1
  have hmul : AnalyticAt ℝ (fun s : ℝ => ρ * s) t := analyticAt_const.fun_mul analyticAt_id
  have hphi_ρt : AnalyticAt ℝ (fun s : ℝ => phi_vec_ext D A w (ρ * s)) t :=
    (analyticOnNhd_phi_vec_ext D A hR0 hR_sep hR_w (ρ * t) ⟨hρt_pos, hρt_lt⟩).comp hmul
  have hK_ρt_adj : AnalyticAt ℝ (fun s : ℝ => (K_op_ext D A (ρ * s)).adjoint) t :=
    (analyticOnNhd_K_op_ext_adjoint D A hR0 hR_sep (ρ * t) ⟨by linarith, hρt_lt⟩).comp hmul
  have hKuw : AnalyticAt ℝ (fun s : ℝ => K_op_ext D A s (uw_vec_ext D A w s)) t :=
    hl_analyticAt_clm_apply
      (analyticOnNhd_K_op_ext D A hR0 hR_sep t ⟨by linarith [ht.1], htR⟩)
      (analyticOnNhd_uw_vec_ext D A hR0 hR_sep hR_w t ⟨ht.1, htR⟩)
  have hD_Kuw : AnalyticAt ℝ (fun s : ℝ => diagDecay ρ hρ (K_op_ext D A s (uw_vec_ext D A w s))) t :=
    hl_analyticAt_clm_apply analyticAt_const hKuw
  exact (analyticAt_const.fun_smul (analyticAt_lp2Conj hphi_ρt)).sub
    (analyticAt_const.fun_smul (hl_analyticAt_clm_apply hK_ρt_adj hD_Kuw))

theorem analyticOnNhd_Kuw_vec_boosted {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (Kuw_vec_boosted D A w ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  have hρt_lt : ρ * t < R_max := by nlinarith [ht.1, ht.2]
  have hρt_pos : 0 < ρ * t := mul_pos (by linarith) ht.1
  have hmul : AnalyticAt ℝ (fun s : ℝ => ρ * s) t := analyticAt_const.fun_mul analyticAt_id
  have hK_ρt : AnalyticAt ℝ (fun s : ℝ => K_op_ext D A (ρ * s)) t :=
    (analyticOnNhd_K_op_ext D A hR0 hR_sep (ρ * t) ⟨by linarith, hρt_lt⟩).comp hmul
  have hD_uw : AnalyticAt ℝ (fun s : ℝ => diagDecay ρ hρ (uw_vec_ext D A w s)) t :=
    hl_analyticAt_clm_apply analyticAt_const
      (analyticOnNhd_uw_vec_ext D A hR0 hR_sep hR_w t ⟨ht.1, htR⟩)
  exact analyticAt_const.fun_smul (hl_analyticAt_clm_apply hK_ρt hD_uw)

lemma u_vec_boosted_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) (p : DiskIdx n A) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    u_vec_boosted D A ρ hρ t p =
      ((ρ ^ p.2 : ℝ) : ℂ) * u_vec (scaleDiskFamilyGen D hR_sep t ht.1 htR.le) A p := by
  intro htR
  have hR0 : 0 < R_max := by nlinarith
  have hρt_pos : 0 < ρ * t := mul_pos (by linarith) ht.1
  have hρt_lt : ρ * t < R_max := by nlinarith [ht.1, ht.2]
  set D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
  rw [u_vec_boosted, lp.coeFn_sub, Pi.sub_apply,
    v_vec_ext_eq D A hR_sep ht.1 htR.le,
    K_op_ext_eq D A hR0 hR_sep ht.1 htR,
    u_vec_ext_eq D A hR0 hR_sep ht.1 htR,
    K_op_ext_eq D A hR0 hR_sep hρt_pos hρt_lt]
  change v_vec D_t A p -
    ((ρ⁻¹ : ℝ) : ℂ) *
      ((K_op (scaleDiskFamilyGen D hR_sep (ρ * t) hρt_pos hρt_lt.le) A).adjoint
        (diagDecay ρ hρ (K_op D_t A (u_vec D_t A)))) p =
    ((ρ ^ p.2 : ℝ) : ℂ) * u_vec D_t A p
  rw [← K_op_adjoint_bootstrap D A hρ hR_sep ht.1 hρt_lt.le (K_op D_t A (u_vec D_t A)) p]
  have hv_eq : ((ρ ^ p.2 : ℝ) : ℂ) * v_vec D_t A p = v_vec D_t A p := by
    simp only [v_vec_apply]
    split_ifs with hp0
    · simp [hp0]
    · simp
  have hB : u_vec D_t A p + ((K_op D_t A).adjoint (K_op D_t A (u_vec D_t A))) p = v_vec D_t A p := by
    have := congr_arg (fun z : DiskHilbert n A => z p) (B_op_u_vec D_t A)
    simpa [B_op_def] using this
  rw [← hv_eq, ← hB]
  ring

lemma Ku_vec_boosted_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) (p : DiskIdx n A) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    Ku_vec_boosted D A ρ hρ t p =
      ((ρ ^ p.2 : ℝ) : ℂ) *
        (K_op (scaleDiskFamilyGen D hR_sep t ht.1 htR.le) A
          (u_vec (scaleDiskFamilyGen D hR_sep t ht.1 htR.le) A)) p := by
  intro htR
  have hR0 : 0 < R_max := by nlinarith
  have hρt_pos : 0 < ρ * t := mul_pos (by linarith) ht.1
  have hρt_lt : ρ * t < R_max := by nlinarith [ht.1, ht.2]
  rw [Ku_vec_boosted, u_vec_ext_eq D A hR0 hR_sep ht.1 htR,
    K_op_ext_eq D A hR0 hR_sep hρt_pos hρt_lt]
  exact (K_op_bootstrap D A hρ hR_sep ht.1 hρt_lt.le
    (u_vec (scaleDiskFamilyGen D hR_sep t ht.1 htR.le) A) p).symm

lemma uw_vec_boosted_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) (p : DiskIdx n A) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    uw_vec_boosted D A w ρ hρ t p =
      ((ρ ^ p.2 : ℝ) : ℂ) *
        u_w_vec (scaleDiskFamilyGen D hR_sep t ht.1 htR.le) A w
          (scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le) p := by
  intro htR
  have hR0 : 0 < R_max := by nlinarith
  have hρ0 : 0 < ρ := by linarith
  have hρt_pos : 0 < ρ * t := mul_pos hρ0 ht.1
  have hρt_lt : ρ * t < R_max := by nlinarith [ht.1, ht.2]
  set D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
  set hw_t := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le
  rw [uw_vec_boosted, lp.coeFn_sub, Pi.sub_apply,
    phi_vec_ext_eq D A hR0 hR_sep hR_w hρt_pos hρt_lt,
    K_op_ext_eq D A hR0 hR_sep ht.1 htR,
    uw_vec_ext_eq D A hR0 hR_sep hR_w ht.1 htR,
    K_op_ext_eq D A hR0 hR_sep hρt_pos hρt_lt]
  change ((ρ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
      starRingEnd ℂ (phi_entry (scaleDiskFamilyGen D hR_sep (ρ * t) hρt_pos hρt_lt.le) A w p) -
    ((ρ⁻¹ : ℝ) : ℂ) *
      ((K_op (scaleDiskFamilyGen D hR_sep (ρ * t) hρt_pos hρt_lt.le) A).adjoint
        (diagDecay ρ hρ (K_op D_t A (u_w_vec D_t A w hw_t)))) p =
    ((ρ ^ p.2 : ℝ) : ℂ) * u_w_vec D_t A w hw_t p
  rw [← K_op_adjoint_bootstrap D A hρ hR_sep ht.1 hρt_lt.le (K_op D_t A (u_w_vec D_t A w hw_t)) p]
  have hphi_eq :
      ((ρ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
        starRingEnd ℂ (phi_entry (scaleDiskFamilyGen D hR_sep (ρ * t) hρt_pos hρt_lt.le) A w p) =
      ((ρ ^ p.2 : ℝ) : ℂ) * starRingEnd ℂ (phi_entry D_t A w p) := by
    rw [phi_entry_scale D A hR_sep w hρt_pos hρt_lt.le p,
      phi_entry_scale D A hR_sep w ht.1 htR.le p]
    rw [Real.sqrt_mul hρ0.le, Complex.ofReal_mul, Complex.ofReal_mul, mul_pow]
    simp only [map_mul, map_pow, Complex.conj_ofReal]
    have hcancel : ((ρ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sqrt ρ : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, Real.sqrt_eq_rpow, ← Real.rpow_add hρ0]
      norm_num
    calc
      ((ρ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) *
          ((Real.sqrt ρ : ℂ) * (Real.sqrt t : ℂ) * ((ρ : ℂ) ^ p.2 * (t : ℂ) ^ p.2) *
            starRingEnd ℂ (phi_entry D A w p))
          = (((ρ ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * (Real.sqrt ρ : ℂ)) *
            ((ρ : ℂ) ^ p.2 * ((Real.sqrt t : ℂ) * (t : ℂ) ^ p.2 *
              starRingEnd ℂ (phi_entry D A w p))) := by ring
      _ = ((ρ ^ p.2 : ℝ) : ℂ) *
            ((Real.sqrt t : ℂ) * (t : ℂ) ^ p.2 * starRingEnd ℂ (phi_entry D A w p)) := by
          rw [hcancel, one_mul, Complex.ofReal_pow]
  have hB : u_w_vec D_t A w hw_t p +
      ((K_op D_t A).adjoint (K_op D_t A (u_w_vec D_t A w hw_t))) p =
      starRingEnd ℂ (phi_entry D_t A w p) := by
    have := congr_arg (fun z : DiskHilbert n A => z p) (B_op_u_w_vec D_t A w hw_t)
    simpa [B_op_def, lp2Conj_apply, phi_vec_apply] using this
  rw [hphi_eq, ← hB]
  ring

lemma Kuw_vec_boosted_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) (p : DiskIdx n A) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    Kuw_vec_boosted D A w ρ hρ t p =
      ((ρ ^ p.2 : ℝ) : ℂ) *
        (K_op (scaleDiskFamilyGen D hR_sep t ht.1 htR.le) A
          (u_w_vec (scaleDiskFamilyGen D hR_sep t ht.1 htR.le) A w
            (scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le))) p := by
  intro htR
  have hR0 : 0 < R_max := by nlinarith
  have hρt_pos : 0 < ρ * t := mul_pos (by linarith) ht.1
  have hρt_lt : ρ * t < R_max := by nlinarith [ht.1, ht.2]
  rw [Kuw_vec_boosted, uw_vec_ext_eq D A hR0 hR_sep hR_w ht.1 htR,
    K_op_ext_eq D A hR0 hR_sep hρt_pos hρt_lt]
  exact (K_op_bootstrap D A hρ hR_sep ht.1 hρt_lt.le
    (u_w_vec (scaleDiskFamilyGen D hR_sep t ht.1 htR.le) A w
      (scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le)) p).symm

/-!
## Section 6: Exact Boundary Derivatives and Decayed Boundary Evaluation Vectors
-/

/-- Termwise complex derivative `d/dz phi_entry D A z p = -(k + 1) r_j^{k + 1/2} / (z - z_j)^{k + 2}`. -/
def phi_deriv_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (z : ℂ)
    (p : DiskIdx n A) : ℂ :=
  -((p.2 + 1 : ℕ) : ℂ) * ((D.radius p.1.1 ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) /
    (z - D.center p.1.1) ^ (p.2 + 2)

lemma hasDerivAt_phi_entry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {z : ℂ} (p : DiskIdx n A) (hz : z ≠ D.center p.1.1) :
    HasDerivAt (fun ζ : ℂ => phi_entry D A ζ p) (phi_deriv_entry D A z p) z := by
  have hsub : z - D.center p.1.1 ≠ 0 := sub_ne_zero.mpr hz
  have h1 : HasDerivAt (fun ζ : ℂ => ζ - D.center p.1.1) 1 z := (hasDerivAt_id z).sub_const _
  have h2 : HasDerivAt (fun ζ : ℂ => (ζ - D.center p.1.1) ^ (p.2 + 1))
      (((p.2 + 1 : ℕ) : ℂ) * (z - D.center p.1.1) ^ p.2 * 1) z := by
    simpa only [Nat.add_sub_cancel] using h1.fun_pow (p.2 + 1)
  have h3 : HasDerivAt (fun ζ : ℂ => ((ζ - D.center p.1.1) ^ (p.2 + 1))⁻¹)
      (-(((p.2 + 1 : ℕ) : ℂ) * (z - D.center p.1.1) ^ p.2 * 1) /
        ((z - D.center p.1.1) ^ (p.2 + 1)) ^ 2) z :=
    h2.fun_inv (pow_ne_zero _ hsub)
  have h4 := h3.const_mul ((D.radius p.1.1 ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ)
  have hfun : (fun ζ : ℂ => ((D.radius p.1.1 ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) *
      ((ζ - D.center p.1.1) ^ (p.2 + 1))⁻¹) = fun ζ => phi_entry D A ζ p := by
    ext ζ
    simp [phi_entry, div_eq_mul_inv]
  rw [hfun] at h4
  convert h4 using 1
  unfold phi_deriv_entry
  have hpow : (z - D.center p.1.1) ^ (p.2 + 2) =
      (z - D.center p.1.1) ^ p.2 * (z - D.center p.1.1) ^ 2 := by
    rw [pow_add]
  have hpow2 : ((z - D.center p.1.1) ^ (p.2 + 1)) ^ 2 =
      (z - D.center p.1.1) ^ p.2 * ((z - D.center p.1.1) ^ p.2 * (z - D.center p.1.1) ^ 2) := by
    rw [← pow_mul, show (p.2 + 1) * 2 = p.2 + (p.2 + 2) by omega, pow_add, pow_add]
  rw [hpow, hpow2]
  field_simp [hsub]

/-- Termwise complex differentiation of an exponentially decaying Hardy–Laurent series on
`scaledDomain D' A lam`. -/
lemma deriv_laurent_series_scaled {n : ℕ} (D' : DiskFamily n) (A : Finset (Fin n))
    {lam : ℝ} (hlam1 : 1 < lam) {c : DiskIdx n A → ℂ}
    (hc : Memℓp (fun p : DiskIdx n A => ((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p) 2)
    {z₀ : ℂ} (hz₀ : z₀ ∈ scaledDomain D' A lam) :
    deriv (fun ζ : ℂ => ∑' p : DiskIdx n A, phi_entry D' A ζ p * c p) z₀ =
      ∑' p : DiskIdx n A, phi_deriv_entry D' A z₀ p * c p := by
  by_cases hAne : A.Nonempty
  · have hlam0 : 0 < lam := by linarith
    have hz₀_dist : ∀ j ∈ A, D'.radius j / lam < dist z₀ (D'.center j) := by
      simpa [scaledDomain] using hz₀
    let gap : Fin n → ℝ := fun j => dist z₀ (D'.center j) - D'.radius j / lam
    have hgap_pos : ∀ j ∈ A, 0 < gap j := fun j hj => sub_pos.mpr (hz₀_dist j hj)
    set δ : ℝ := (A.inf' hAne gap) / 2 with hδ_def
    have hinf_pos : 0 < A.inf' hAne gap := (Finset.lt_inf'_iff hAne).mpr hgap_pos
    have hδ_pos : 0 < δ := by linarith [hδ_def]
    let m : Fin n → ℝ := fun j => dist z₀ (D'.center j) - δ
    have hm_gt : ∀ j ∈ A, D'.radius j / lam < m j := by
      intro j hj
      have hle : A.inf' hAne gap ≤ gap j := Finset.inf'_le gap hj
      dsimp only [m, gap] at hle ⊢
      linarith [hδ_def]
    have hm_pos : ∀ j ∈ A, 0 < m j := fun j hj =>
      lt_trans (div_pos (D'.radius_pos j) hlam0) (hm_gt j hj)
    let xc : DiskHilbert n A := ⟨_, hc⟩
    set C : ℝ := ‖xc‖
    have hC_nn : 0 ≤ C := norm_nonneg xc
    have hC_le : ∀ p : DiskIdx n A, ‖c p‖ ≤ C * lam ^ (-((p.2 : ℝ) + 1 / 2)) := by
      intro p
      have h1 : ‖xc p‖ ≤ C := lp.norm_apply_le_norm (by norm_num) xc p
      have hlp : 0 < lam ^ ((p.2 : ℝ) + 1 / 2) := Real.rpow_pos_of_pos hlam0 _
      have hx_norm : ‖xc p‖ = lam ^ ((p.2 : ℝ) + 1 / 2) * ‖c p‖ := by
        change ‖((lam ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) * c p‖ = _
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hlp.le]
      rw [hx_norm] at h1
      rw [Real.rpow_neg hlam0.le, ← div_eq_mul_inv]
      exact (le_div_iff₀' hlp).mpr h1
    let u : DiskIdx n A → ℝ := fun p =>
      (C * (D'.radius p.1.1 / lam) ^ (1 / 2 : ℝ) / m p.1.1) *
        ((D'.radius p.1.1 / lam) / m p.1.1) ^ p.2
    have hu_sum : Summable u := by
      refine (hlra_summable_prod_of_fintype_nonneg (f := u) (fun p => ?_) fun j => ?_).1
      · dsimp only [u]
        exact mul_nonneg
          (div_nonneg (mul_nonneg hC_nn (Real.rpow_nonneg (div_nonneg (D'.radius_pos _).le hlam0.le) _))
            (hm_pos p.1.1 p.1.2).le)
          (pow_nonneg (div_nonneg (div_nonneg (D'.radius_pos _).le hlam0.le) (hm_pos p.1.1 p.1.2).le) _)
      · dsimp only [u]
        have hq0 : 0 ≤ (D'.radius j.1 / lam) / m j.1 :=
          div_nonneg (div_nonneg (D'.radius_pos j.1).le hlam0.le) (hm_pos j.1 j.2).le
        have hq1 : (D'.radius j.1 / lam) / m j.1 < 1 :=
          (div_lt_one (hm_pos j.1 j.2)).mpr (hm_gt j.1 j.2)
        exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
    have hdist_ball : ∀ (j : { j : Fin n // j ∈ A }) (ζ : ℂ),
        ζ ∈ Metric.ball z₀ δ → m j.1 ≤ dist ζ (D'.center j.1) := by
      intro j ζ hζ
      have hζ_lt : dist ζ z₀ < δ := by simpa [Metric.mem_ball] using hζ
      have htri := dist_triangle z₀ ζ (D'.center j.1)
      rw [dist_comm z₀ ζ] at htri
      dsimp only [m]
      linarith
    have hdiff_term : ∀ p : DiskIdx n A,
        DifferentiableOn ℂ (fun ζ : ℂ => phi_entry D' A ζ p * c p) (Metric.ball z₀ δ) := by
      intro p ζ hζ
      have hne : ζ ≠ D'.center p.1.1 := by
        have hpos : 0 < dist ζ (D'.center p.1.1) :=
          lt_of_lt_of_le (hm_pos p.1.1 p.1.2) (hdist_ball p.1 ζ hζ)
        exact dist_pos.mp hpos
      exact ((hasDerivAt_phi_entry D' A p hne).mul_const (c p)).differentiableAt.differentiableWithinAt
    have hle_term : ∀ (p : DiskIdx n A) (ζ : ℂ), ζ ∈ Metric.ball z₀ δ →
        ‖phi_entry D' A ζ p * c p‖ ≤ u p := by
      intro p ζ hζ
      rcases p with ⟨j, k⟩
      have hr_pos : 0 < D'.radius j.1 := D'.radius_pos j.1
      have hrl_pos : 0 < D'.radius j.1 / lam := div_pos hr_pos hlam0
      have hm_j : 0 < m j.1 := hm_pos j.1 j.2
      have hdg : m j.1 ≤ dist ζ (D'.center j.1) := hdist_ball j ζ hζ
      have hphi_norm : ‖phi_entry D' A ζ (j, k)‖ =
          D'.radius j.1 ^ ((k : ℝ) + 1 / 2) / dist ζ (D'.center j.1) ^ (k + 1) := by
        simp only [phi_entry, norm_div, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg hr_pos.le _), dist_eq_norm]
      have hphi_le : ‖phi_entry D' A ζ (j, k)‖ ≤
          D'.radius j.1 ^ ((k : ℝ) + 1 / 2) / m j.1 ^ (k + 1) := by
        rw [hphi_norm]
        exact div_le_div_of_nonneg_left (Real.rpow_nonneg hr_pos.le _) (pow_pos hm_j _)
          (pow_le_pow_left₀ hm_j.le hdg _)
      have hdiv_rpow : D'.radius j.1 ^ ((k : ℝ) + 1 / 2) * lam ^ (-((k : ℝ) + 1 / 2)) =
          (D'.radius j.1 / lam) ^ (1 / 2 : ℝ) * (D'.radius j.1 / lam) ^ k := by
        rw [Real.rpow_neg hlam0.le, ← div_eq_mul_inv,
          ← Real.div_rpow hr_pos.le hlam0.le, add_comm (k : ℝ) (1 / 2 : ℝ),
          Real.rpow_add hrl_pos, Real.rpow_natCast]
      calc
        ‖phi_entry D' A ζ (j, k) * c (j, k)‖
            = ‖phi_entry D' A ζ (j, k)‖ * ‖c (j, k)‖ := norm_mul _ _
        _ ≤ (D'.radius j.1 ^ ((k : ℝ) + 1 / 2) / m j.1 ^ (k + 1)) *
              (C * lam ^ (-((k : ℝ) + 1 / 2))) :=
            mul_le_mul hphi_le (hC_le (j, k)) (norm_nonneg _)
              (div_nonneg (Real.rpow_nonneg hr_pos.le _) (pow_nonneg hm_j.le _))
        _ = C * (D'.radius j.1 ^ ((k : ℝ) + 1 / 2) * lam ^ (-((k : ℝ) + 1 / 2))) /
              (m j.1 ^ k * m j.1) := by rw [pow_succ]; ring
        _ = C * ((D'.radius j.1 / lam) ^ (1 / 2 : ℝ) * (D'.radius j.1 / lam) ^ k) /
              (m j.1 ^ k * m j.1) := by rw [hdiv_rpow]
        _ = u (j, k) := by dsimp only [u]; rw [div_pow]; ring
    have hhas := Complex.hasSum_deriv_of_summable_norm hu_sum hdiff_term Metric.isOpen_ball
      hle_term (Metric.mem_ball_self hδ_pos)
    rw [← hhas.tsum_eq]
    refine tsum_congr fun p => ?_
    have hne : z₀ ≠ D'.center p.1.1 := by
      have hpos : 0 < dist z₀ (D'.center p.1.1) :=
        lt_trans (div_pos (D'.radius_pos p.1.1) hlam0) (hz₀_dist p.1.1 p.1.2)
      exact dist_pos.mp hpos
    exact ((hasDerivAt_phi_entry D' A p hne).mul_const (c p)).deriv
  · rw [Finset.not_nonempty_iff_eq_empty] at hAne
    subst hAne
    have : IsEmpty (DiskIdx n ∅) := ⟨fun p => Finset.notMem_empty p.1.1 p.1.2⟩
    simp [tsum_empty]

lemma deriv_q_hl_eq_tsum {n : ℕ} (D' : DiskFamily n) (A : Finset (Fin n))
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    deriv (q_hl D' A) (radialPoint D' j θ 0) =
      ∑' p : DiskIdx n A,
        phi_deriv_entry D' A (radialPoint D' j θ 0) p *
          starRingEnd ℂ (K_op D' A (u_vec D' A) p) := by
  obtain ⟨lam, hlam1, hlam_sep⟩ := exists_scaling_factor D'
  have hmem := radialPoint_mem_scaledDomain D' A hlam1 hj θ
  have hfun : q_hl D' A = fun ζ =>
      1 + ∑' p : DiskIdx n A, phi_entry D' A ζ p * starRingEnd ℂ (K_op D' A (u_vec D' A) p) := rfl
  rw [hfun, deriv_const_add']
  exact deriv_laurent_series_scaled D' A hlam1 (conj_Ku_scaled_memLp D' A hlam1 hlam_sep) hmem

lemma deriv_S_hl_eq_tsum {n : ℕ} (D' : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D'.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    deriv (fun z : ℂ => S_hl D' A z w hw) (radialPoint D' j θ 0) =
      ∑' p : DiskIdx n A,
        phi_deriv_entry D' A (radialPoint D' j θ 0) p * u_w_vec D' A w hw p := by
  obtain ⟨lam, hlam1, hlam_sep, hlam_w⟩ := exists_scaling_factor_for_point D' A hw
  have hmem := radialPoint_mem_scaledDomain D' A hlam1 hj θ
  exact deriv_laurent_series_scaled D' A hlam1
    (u_w_vec_scaled_memLp D' A hw hlam1 hlam_sep hlam_w) hmem

lemma radialPoint_ne_of_notMem_unionSet {n : ℕ} (D' : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D'.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    radialPoint D' j θ 0 ≠ w := by
  intro heq
  apply hw
  refine Set.mem_biUnion hj ?_
  rw [DiskFamily.disk, mem_closedBall, ← heq, dist_eq_norm, radialPoint, add_zero,
    add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (D'.radius_pos j).le, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma deriv_L_hl_eq_tsum {n : ℕ} (D' : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D'.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    let ζ := radialPoint D' j θ 0
    deriv (fun z : ℂ => L_hl D' A z w hw) ζ =
      -((ζ - w) ^ 2)⁻¹ -
        ∑' p : DiskIdx n A,
          phi_deriv_entry D' A ζ p * starRingEnd ℂ (K_op D' A (u_w_vec D' A w hw) p) := by
  intro ζ
  obtain ⟨lam, hlam1, hlam_sep, _⟩ := exists_scaling_factor_for_point D' A hw
  have hmem : ζ ∈ scaledDomain D' A lam := radialPoint_mem_scaledDomain D' A hlam1 hj θ
  have hne : ζ - w ≠ 0 := sub_ne_zero.mpr (radialPoint_ne_of_notMem_unionSet D' A hw hj θ)
  have hinv_deriv : HasDerivAt (fun z : ℂ => (z - w)⁻¹) (-((ζ - w) ^ 2)⁻¹) ζ := by
    have h1 := ((hasDerivAt_id ζ).sub_const w).fun_inv hne
    simpa [div_eq_mul_inv] using h1
  have hopen : IsOpen (scaledDomain D' A lam \ {w}) :=
    (isOpen_scaledDomain D' A lam).sdiff isClosed_singleton
  have hmem_sdiff : ζ ∈ scaledDomain D' A lam \ {w} :=
    ⟨hmem, by simpa using radialPoint_ne_of_notMem_unionSet D' A hw hj θ⟩
  have hL_diff : DifferentiableAt ℂ (fun z : ℂ => L_hl D' A z w hw) ζ :=
    (L_hl_holomorphic_scaled D' A hw hlam1 hlam_sep).differentiableAt (hopen.mem_nhds hmem_sdiff)
  have hreg_diff : DifferentiableAt ℂ
      (fun z : ℂ => ∑' p : DiskIdx n A,
        phi_entry D' A z p * starRingEnd ℂ (K_op D' A (u_w_vec D' A w hw) p)) ζ := by
    have hsub_eq : (fun z : ℂ => ∑' p : DiskIdx n A,
        phi_entry D' A z p * starRingEnd ℂ (K_op D' A (u_w_vec D' A w hw) p)) =
        fun z => (z - w)⁻¹ - L_hl D' A z w hw := by
      ext z; simp [L_hl]
    rw [hsub_eq]
    exact hinv_deriv.differentiableAt.sub hL_diff
  have hfun : (fun z : ℂ => L_hl D' A z w hw) = fun z =>
      (z - w)⁻¹ - ∑' p : DiskIdx n A,
        phi_entry D' A z p * starRingEnd ℂ (K_op D' A (u_w_vec D' A w hw) p) := rfl
  rw [hfun, deriv_fun_sub hinv_deriv.differentiableAt hreg_diff, hinv_deriv.deriv,
    deriv_laurent_series_scaled D' A hlam1 (conj_Ku_w_scaled_memLp D' A hw hlam1 hlam_sep) hmem]

lemma deriv_Fw_hl_eq {n : ℕ} (D' : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} (hw : w ∉ D'.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    let ζ := radialPoint D' j θ 0
    deriv (Fw_hl D' A w hw) ζ =
      starRingEnd ℂ (q_hl D' A w) * deriv (fun z : ℂ => L_hl D' A z w hw) ζ -
        H_hl D' A w * deriv (fun z : ℂ => S_hl D' A z w hw) ζ := by
  intro ζ
  obtain ⟨lam, hlam1, hlam_sep, hlam_w⟩ := exists_scaling_factor_for_point D' A hw
  have hmem : ζ ∈ scaledDomain D' A lam := radialPoint_mem_scaledDomain D' A hlam1 hj θ
  have hne : ζ ≠ w := radialPoint_ne_of_notMem_unionSet D' A hw hj θ
  have hopen : IsOpen (scaledDomain D' A lam \ {w}) :=
    (isOpen_scaledDomain D' A lam).sdiff isClosed_singleton
  have hmem_sdiff : ζ ∈ scaledDomain D' A lam \ {w} := ⟨hmem, by simpa using hne⟩
  have hL_diff : DifferentiableAt ℂ (fun z : ℂ => L_hl D' A z w hw) ζ :=
    (L_hl_holomorphic_scaled D' A hw hlam1 hlam_sep).differentiableAt (hopen.mem_nhds hmem_sdiff)
  have hS_diff : DifferentiableAt ℂ (fun z : ℂ => S_hl D' A z w hw) ζ :=
    (S_hl_holomorphic_scaled D' A hw hlam1 hlam_sep hlam_w).differentiableAt
      ((isOpen_scaledDomain D' A lam).mem_nhds hmem)
  have hfun : Fw_hl D' A w hw = fun z =>
      starRingEnd ℂ (q_hl D' A w) * L_hl D' A z w hw - H_hl D' A w * S_hl D' A z w hw := rfl
  rw [hfun, deriv_fun_sub (hL_diff.const_mul _) (hS_diff.const_mul _),
    deriv_const_mul _ hL_diff, deriv_const_mul _ hS_diff]

/-- Diagonal (`i = j`) part of the decayed boundary evaluation vector `evalVec_decayed`. -/
def evalDiagEntry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (p : DiskIdx n A) : ℂ :=
  if p.1.1 = j then
    ((D.radius j ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ) * ((ρ⁻¹ ^ p.2 : ℝ) : ℂ) *
      Complex.exp (-((p.2 + 1 : ℕ) : ℂ) * (θ : ℂ) * I)
  else 0

lemma evalDiagEntry_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    {ρ : ℝ} (hρ : 1 < ρ) :
    Memℓp (evalDiagEntry D A j θ ρ) 2 := by
  have hρ0 : 0 < ρ := by linarith
  have hq0 : 0 ≤ (ρ⁻¹) ^ 2 := sq_nonneg _
  have hq1 : (ρ⁻¹) ^ 2 < 1 := by
    have h1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
    have h0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ0.le
    nlinarith
  rw [hlra_lp2_memLp_iff]
  refine (hlra_summable_prod_of_fintype_nonneg (fun _ => sq_nonneg _) fun i => ?_).1
  by_cases hij : i.1 = j
  · have heq : (fun k : ℕ => ‖evalDiagEntry D A j θ ρ (i, k)‖ ^ 2) =
        fun k => (D.radius j ^ (-(1 / 2 : ℝ))) ^ 2 * ((ρ⁻¹) ^ 2) ^ k := by
      ext k
      have hr : 0 ≤ D.radius j ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (D.radius_pos j).le _
      have hp : 0 ≤ ρ⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr hρ0.le) k
      have hexp : ‖Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I)‖ = 1 := by
        have : -((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I = (((-((k + 1 : ℕ) * θ) : ℝ) : ℂ) * I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      simp only [evalDiagEntry, hij, ↓reduceIte, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hr, Real.norm_of_nonneg hp, hexp, mul_one, mul_pow, ← pow_mul,
        mul_comm k 2]
    rw [heq]
    exact (summable_geometric_of_lt_one hq0 hq1).mul_left _
  · simp [evalDiagEntry, hij]

def evalDiagVec {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) : DiskHilbert n A :=
  ⟨evalDiagEntry D A j θ ρ, evalDiagEntry_memLp D A j θ hρ⟩

/-- Off-diagonal (`i ≠ j`) complex holomorphic summand for `evalVec_decayed`. -/
def evalOffDiag_term {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (p : DiskIdx n A) (z : ℂ) : ℂ :=
  if p.1.1 = j then 0
  else
    ((ρ⁻¹ ^ p.2 : ℝ) : ℂ) * z ^ p.2 * ((D.radius p.1.1 ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) /
      ((D.center j - D.center p.1.1) + z * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I))) ^ (p.2 + 1)

def evalOffDiag_C {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (z : ℂ) : DiskHilbert n A :=
  ∑' p : DiskIdx n A, evalOffDiag_term D A j θ ρ p z • lp.single 2 p (1 : ℂ)

/-- Denominator lower bound `R_max * r_i < ‖(z_j - z_i) + z r_j e^{iθ}‖` on `Metric.ball 0 R_max`. -/
lemma offDiag_denom_lower {n : ℕ} (D : DiskFamily n) {R_max : ℝ}
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {i j : Fin n} (hij : i ≠ j) (θ : ℝ) {z : ℂ} (hz : ‖z‖ < R_max) :
    R_max * D.radius i <
      ‖(D.center j - D.center i) + z * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
  have hsep := hR_sep i j hij
  rw [dist_comm, dist_eq_norm] at hsep
  have hsub : ‖D.center j - D.center i‖ - ‖z * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ≤
      ‖(D.center j - D.center i) + z * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I))‖ := by
    have htri := norm_add_le
      ((D.center j - D.center i) + z * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I)))
      (-(z * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I))))
    simp only [add_neg_cancel_right, norm_neg] at htri
    linarith
  have hzb : ‖z * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I))‖ = ‖z‖ * D.radius j := by
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (D.radius_pos j).le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  rw [hzb] at hsub
  have hzr : ‖z‖ * D.radius j < R_max * D.radius j :=
    mul_lt_mul_of_pos_right hz (D.radius_pos j)
  linarith

private lemma alg_eval_bound {x R r_i : ℝ} (hR : 0 < R) (hr : 0 < r_i) (k : ℕ) :
    x ^ k * r_i ^ ((k : ℝ) + 1 / 2) / (R * r_i) ^ (k + 1) =
      1 / (R * Real.sqrt r_i) * (x / R) ^ k := by
  have hrpow : r_i ^ ((k : ℝ) + 1 / 2) = r_i ^ k * Real.sqrt r_i := by
    rw [Real.rpow_add hr, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hs_ne : Real.sqrt r_i ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hR_ne : R ≠ 0 := hR.ne'
  rw [hrpow]
  set s := Real.sqrt r_i
  have hs2 : r_i = s ^ 2 := (Real.sq_sqrt hr.le).symm
  rw [hs2, mul_pow, pow_succ R k, pow_succ (s ^ 2) k, div_pow]
  field_simp [hs_ne, hR_ne]

private lemma alg_deriv_bound {x R r_i : ℝ} (hR : 0 < R) (hr : 0 < r_i) (k : ℕ) :
    ((k + 1 : ℕ) : ℝ) * x ^ k * r_i ^ ((k : ℝ) + 1 / 2) / (R * r_i) ^ (k + 2) =
      1 / (R ^ 2 * (r_i * Real.sqrt r_i)) * (((k + 1 : ℝ)) * (x / R) ^ k) := by
  have hrpow : r_i ^ ((k : ℝ) + 1 / 2) = r_i ^ k * Real.sqrt r_i := by
    rw [Real.rpow_add hr, Real.rpow_natCast, Real.sqrt_eq_rpow]
  have hs_ne : Real.sqrt r_i ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hR_ne : R ≠ 0 := hR.ne'
  rw [hrpow]
  set s := Real.sqrt r_i
  have hs2 : r_i = s ^ 2 := (Real.sq_sqrt hr.le).symm
  rw [hs2, pow_add, mul_pow, mul_pow, div_pow]
  push_cast
  field_simp [hs_ne, hR_ne]

lemma evalOffDiag_C_summable {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    {R_max ρ : ℝ} (hR0 : 0 < R_max) (hρ : 1 < ρ)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {z : ℂ} (hz : ‖z‖ < R_max) :
    Summable (fun p : DiskIdx n A => evalOffDiag_term D A j θ ρ p z • lp.single 2 p (1 : ℂ)) := by
  have hρ0 : 0 < ρ := by linarith
  have hinv_le : ρ⁻¹ ≤ 1 := (inv_le_one₀ hρ0).mpr hρ.le
  let u : DiskIdx n A → ℝ := fun p =>
    (1 / (R_max * Real.sqrt (D.radius p.1.1))) * (‖z‖ / R_max) ^ p.2
  have hu : Summable u := by
    refine (hlra_summable_prod_of_fintype_nonneg (f := u) (fun p => ?_) fun i => ?_).1
    · exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg hR0.le (Real.sqrt_nonneg _)))
        (pow_nonneg (div_nonneg (norm_nonneg z) hR0.le) _)
    · dsimp only [u]
      exact (summable_geometric_of_lt_one (div_nonneg (norm_nonneg z) hR0.le)
        ((div_lt_one hR0).mpr hz)).mul_left _
  refine Summable.of_norm_bounded hu fun p => ?_
  rw [norm_smul, lp.norm_single (by norm_num), norm_one, mul_one]
  rcases p with ⟨i, k⟩
  dsimp only [evalOffDiag_term, u]
  split_ifs with hij
  · rw [norm_zero]
    exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg hR0.le (Real.sqrt_nonneg _)))
      (pow_nonneg (div_nonneg (norm_nonneg z) hR0.le) _)
  · have hden := offDiag_denom_lower D hR_sep hij θ hz
    have hri : 0 < D.radius i.1 := D.radius_pos i.1
    have hRri : 0 < R_max * D.radius i.1 := mul_pos hR0 hri
    have hpow_le : ρ⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hρ0.le) hinv_le
    have hnum_le : ρ⁻¹ ^ k * ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) ≤
        ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) := by
      have hnn : 0 ≤ ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) :=
        mul_nonneg (pow_nonneg (norm_nonneg z) k) (Real.rpow_nonneg hri.le _)
      nlinarith
    rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ0.le) k),
      Real.norm_of_nonneg (Real.rpow_nonneg hri.le _)]
    calc
      ρ⁻¹ ^ k * ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) /
          ‖(D.center j - D.center i.1) + z * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ (k + 1)
          ≤ ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) / (R_max * D.radius i.1) ^ (k + 1) :=
        div_le_div₀ (mul_nonneg (pow_nonneg (norm_nonneg z) k) (Real.rpow_nonneg hri.le _))
          hnum_le (pow_pos hRri _) (pow_le_pow_left₀ hRri.le hden.le _)
      _ = 1 / (R_max * Real.sqrt (D.radius i.1)) * (‖z‖ / R_max) ^ k :=
        alg_eval_bound hR0 hri k

lemma evalOffDiag_C_differentiableOn {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    (θ : ℝ) {R_max ρ : ℝ} (hR0 : 0 < R_max) (hρ : 1 < ρ)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    DifferentiableOn ℂ (evalOffDiag_C D A j θ ρ) (Metric.ball 0 R_max) := by
  have hρ0 : 0 < ρ := by linarith
  have hinv_le : ρ⁻¹ ≤ 1 := (inv_le_one₀ hρ0).mpr hρ.le
  intro z₀ hz₀
  have hz₀_lt : ‖z₀‖ < R_max := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
  set r : ℝ := (‖z₀‖ + R_max) / 2 with hr_def
  have hr_pos : 0 < r := by linarith [norm_nonneg z₀, hr_def]
  have hr_lt : r < R_max := by linarith [hr_def]
  have hz₀_r : z₀ ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hr_def]
  let u : DiskIdx n A → ℝ := fun p =>
    (1 / (R_max * Real.sqrt (D.radius p.1.1))) * (r / R_max) ^ p.2
  have hu : Summable u := by
    refine (hlra_summable_prod_of_fintype_nonneg (f := u) (fun p => ?_) fun i => ?_).1
    · exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg hR0.le (Real.sqrt_nonneg _)))
        (pow_nonneg (div_nonneg hr_pos.le hR0.le) _)
    · dsimp only [u]
      exact (summable_geometric_of_lt_one (div_nonneg hr_pos.le hR0.le)
        ((div_lt_one hR0).mpr hr_lt)).mul_left _
  have hdiff_r : DifferentiableOn ℂ (evalOffDiag_C D A j θ ρ) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun p => ?_) Metric.isOpen_ball
      fun p z hz => ?_
    · refine DifferentiableOn.fun_smul ?_ (differentiableOn_const _)
      rcases p with ⟨i, k⟩
      unfold evalOffDiag_term
      split_ifs with hij
      · exact differentiableOn_const 0
      · refine DifferentiableOn.div
          (((differentiableOn_const _).fun_mul (differentiableOn_id.fun_pow k)).fun_mul
            (differentiableOn_const _))
          (((differentiableOn_const _).fun_add
            (differentiableOn_id.fun_mul (differentiableOn_const _))).fun_pow (k + 1)) ?_
        intro z hz
        have hz_lt : ‖z‖ < R_max := lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hz) hr_lt
        have hden := offDiag_denom_lower D hR_sep hij θ hz_lt
        exact pow_ne_zero _ (norm_pos_iff.mp (lt_trans (mul_pos hR0 (D.radius_pos i.1)) hden))
    · have hz_lt_r : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hz_lt : ‖z‖ < R_max := lt_trans hz_lt_r hr_lt
      rw [norm_smul, lp.norm_single (by norm_num), norm_one, mul_one]
      rcases p with ⟨i, k⟩
      dsimp only [evalOffDiag_term, u]
      split_ifs with hij
      · rw [norm_zero]
        exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg hR0.le (Real.sqrt_nonneg _)))
          (pow_nonneg (div_nonneg hr_pos.le hR0.le) _)
      · have hden := offDiag_denom_lower D hR_sep hij θ hz_lt
        have hri : 0 < D.radius i.1 := D.radius_pos i.1
        have hRri : 0 < R_max * D.radius i.1 := mul_pos hR0 hri
        have hpow_le : ρ⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hρ0.le) hinv_le
        have hnum_le : ρ⁻¹ ^ k * ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) ≤
            r ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) := by
          have h1 : ‖z‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg z) hz_lt_r.le k
          have h2 : ρ⁻¹ ^ k * ‖z‖ ^ k ≤ r ^ k := by
            have hnn : 0 ≤ ‖z‖ ^ k := pow_nonneg (norm_nonneg z) k
            nlinarith
          exact mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hri.le _)
        rw [norm_div, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ0.le) k),
          Real.norm_of_nonneg (Real.rpow_nonneg hri.le _)]
        calc
          ρ⁻¹ ^ k * ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) /
              ‖(D.center j - D.center i.1) + z * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ (k + 1)
              ≤ r ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) / (R_max * D.radius i.1) ^ (k + 1) :=
            div_le_div₀ (mul_nonneg (pow_nonneg hr_pos.le k) (Real.rpow_nonneg hri.le _))
              hnum_le (pow_pos hRri _) (pow_le_pow_left₀ hRri.le hden.le _)
          _ = 1 / (R_max * Real.sqrt (D.radius i.1)) * (r / R_max) ^ k :=
            alg_eval_bound hR0 hri k
  exact (hdiff_r.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀_r)).differentiableWithinAt

/-- Decayed boundary evaluation vector `evalVec_decayed D A j θ ρ hρ t ∈ DiskHilbert n A`
satisfying `evalVec_decayed t p = ρ^(-p.2) * phi_entry D_t A (radialPoint D_t j θ 0) p`. -/
def evalVec_decayed {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : DiskHilbert n A :=
  (Real.sqrt t)⁻¹ • evalDiagVec D A j θ ρ hρ + Real.sqrt t • evalOffDiag_C D A j θ ρ (t : ℂ)

theorem analyticOnNhd_evalVec_decayed {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    (θ : ℝ) {R_max ρ : ℝ} (hR0 : 0 < R_max) (hρ : 1 < ρ)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    AnalyticOnNhd ℝ (evalVec_decayed D A j θ ρ hρ) (Set.Ioo 0 R_max) := by
  intro t ht
  have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) R_max := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  have hsqrt := analyticAt_sqrt_of_pos ht.1
  have hinv_sqrt : AnalyticAt ℝ (fun s : ℝ => (Real.sqrt s)⁻¹) t :=
    hsqrt.inv (Real.sqrt_pos.mpr ht.1).ne'
  exact (hinv_sqrt.fun_smul analyticAt_const).add
    (hsqrt.fun_smul
      (analyticAt_of_differentiableOn_complex Metric.isOpen_ball
        (evalOffDiag_C_differentiableOn D A j θ hR0 hρ hR_sep) ht_mem))

lemma evalVec_decayed_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    {R_max ρ t : ℝ} (hR0 : 0 < R_max) (hρ : 1 < ρ)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (ht : 0 < t) (htR : t < R_max) (p : DiskIdx n A) :
    evalVec_decayed D A j θ ρ hρ t p =
      ((ρ⁻¹ ^ p.2 : ℝ) : ℂ) *
        phi_entry (scaleDiskFamilyGen D hR_sep t ht htR.le) A
          (radialPoint (scaleDiskFamilyGen D hR_sep t ht htR.le) j θ 0) p := by
  have hsum := evalOffDiag_C_summable D A j θ hR0 hρ hR_sep (z := (t : ℂ))
    (by simpa [Complex.norm_real, Real.norm_of_nonneg ht.le] using htR)
  have heval_off : (evalOffDiag_C D A j θ ρ (t : ℂ)) p = evalOffDiag_term D A j θ ρ p (t : ℂ) := by
    change (lp.evalCLM ℂ (fun _ : DiskIdx n A => ℂ) 2 p) (evalOffDiag_C D A j θ ρ (t : ℂ)) = _
    rw [evalOffDiag_C, (lp.evalCLM ℂ (fun _ : DiskIdx n A => ℂ) 2 p).map_tsum hsum]
    rw [tsum_eq_single p]
    · simp [lp.evalCLM]
    · intro q hq
      simp [lp.evalCLM, Pi.single_eq_of_ne (Ne.symm hq)]
  rw [evalVec_decayed, lp.coeFn_add, Pi.add_apply]
  change (((Real.sqrt t)⁻¹ : ℝ) : ℂ) * evalDiagEntry D A j θ ρ p +
    (Real.sqrt t : ℂ) * (evalOffDiag_C D A j θ ρ (t : ℂ)) p = _
  rw [heval_off]
  rcases p with ⟨i, k⟩
  by_cases hij : i.1 = j
  · subst hij
    simp only [evalDiagEntry, evalOffDiag_term, ↓reduceIte, mul_zero, add_zero, phi_entry,
      radialPoint, scaleDiskFamilyGen, add_zero, add_sub_cancel_left]
    have hr : 0 < D.radius i.1 := D.radius_pos i.1
    have htr : 0 < t * D.radius i.1 := mul_pos ht hr
    have hexp_pow : (Complex.exp ((θ : ℂ) * I)) ^ (k + 1) =
        Complex.exp (((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    have hexp_inv : (Complex.exp (((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I))⁻¹ =
        Complex.exp (-((k + 1 : ℕ) : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_neg]
      congr 1; ring
    have htr_rpow : (t * D.radius i.1) ^ ((k : ℝ) + 1 / 2) / (t * D.radius i.1) ^ (k + 1) =
        (Real.sqrt t)⁻¹ * D.radius i.1 ^ (-(1 / 2 : ℝ)) := by
      have h1 : (t * D.radius i.1) ^ ((k : ℝ) + 1 / 2) / (t * D.radius i.1) ^ (k + 1) =
          (t * D.radius i.1) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (t * D.radius i.1) (k + 1), ← Real.rpow_sub htr]
        congr 1; push_cast; ring
      rw [h1, Real.mul_rpow ht.le hr.le, Real.sqrt_eq_rpow, Real.rpow_neg ht.le]
    rw [mul_pow, hexp_pow, div_mul_eq_div_div, div_eq_mul_inv (_ / _), hexp_inv,
      ← Complex.ofReal_pow, ← Complex.ofReal_div, htr_rpow, Complex.ofReal_mul]
    ring
  · simp only [evalDiagEntry, evalOffDiag_term, hij, ↓reduceIte, mul_zero, zero_add]
    rw [phi_entry_scale D A hR_sep _ ht htR.le (i, k)]
    simp only [phi_entry, radialPoint, scaleDiskFamilyGen, add_zero]
    have hsub : D.center j + ((t * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center i.1 =
        (D.center j - D.center i.1) + (t : ℂ) * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
      rw [Complex.ofReal_mul]; ring
    rw [hsub]
    ring

/-- Diagonal (`i = j`) part of the decayed boundary derivative evaluation vector
`evalDerivVec_decayed`. -/
def evalDerivDiagEntry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (p : DiskIdx n A) : ℂ :=
  if p.1.1 = j then
    -((p.2 + 1 : ℕ) : ℂ) * ((D.radius j ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * ((ρ⁻¹ ^ p.2 : ℝ) : ℂ) *
      Complex.exp (-((p.2 + 2 : ℕ) : ℂ) * (θ : ℂ) * I)
  else 0

private lemma summable_succ_sq_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ => ((k + 1 : ℝ) ^ 2) * q ^ k) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  have h0 : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq0 hq1
  have h1 : Summable (fun k : ℕ => (k : ℝ) ^ 1 * q ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  have h2 : Summable (fun k : ℕ => (k : ℝ) ^ 2 * q ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 2 hnorm
  have hsum : Summable (fun k : ℕ => (k : ℝ) ^ 2 * q ^ k + 2 * ((k : ℝ) ^ 1 * q ^ k) + q ^ k) :=
    (h2.add (h1.mul_left 2)).add h0
  refine hsum.congr fun k => ?_
  ring

private lemma summable_succ_mul_geom {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Summable (fun k : ℕ => ((k + 1 : ℝ)) * q ^ k) := by
  have hnorm : ‖q‖ < 1 := by simpa [Real.norm_of_nonneg hq0] using hq1
  have h0 : Summable (fun k : ℕ => q ^ k) := summable_geometric_of_lt_one hq0 hq1
  have h1 : Summable (fun k : ℕ => (k : ℝ) ^ 1 * q ^ k) :=
    summable_pow_mul_geometric_of_norm_lt_one 1 hnorm
  refine (h1.add h0).congr fun k => ?_
  ring

lemma evalDerivDiagEntry_memLp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    {ρ : ℝ} (hρ : 1 < ρ) :
    Memℓp (evalDerivDiagEntry D A j θ ρ) 2 := by
  have hρ0 : 0 < ρ := by linarith
  have hq0 : 0 ≤ (ρ⁻¹) ^ 2 := sq_nonneg _
  have hq1 : (ρ⁻¹) ^ 2 < 1 := by
    have h1 : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
    have h0 : 0 ≤ ρ⁻¹ := inv_nonneg.mpr hρ0.le
    nlinarith
  rw [hlra_lp2_memLp_iff]
  refine (hlra_summable_prod_of_fintype_nonneg (fun _ => sq_nonneg _) fun i => ?_).1
  by_cases hij : i.1 = j
  · have heq : (fun k : ℕ => ‖evalDerivDiagEntry D A j θ ρ (i, k)‖ ^ 2) =
        fun k : ℕ => (D.radius j ^ (-(3 / 2 : ℝ))) ^ 2 * ((((k : ℝ) + 1) ^ 2) * ((ρ⁻¹) ^ 2) ^ k) := by
      ext k
      have hr : 0 ≤ D.radius j ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (D.radius_pos j).le _
      have hp : 0 ≤ ρ⁻¹ ^ k := pow_nonneg (inv_nonneg.mpr hρ0.le) k
      have hexp : ‖Complex.exp (-((k + 2 : ℕ) : ℂ) * (θ : ℂ) * I)‖ = 1 := by
        have : -((k + 2 : ℕ) : ℂ) * (θ : ℂ) * I = (((-((k + 2 : ℕ) * θ) : ℝ) : ℂ) * I) := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      simp only [evalDerivDiagEntry, hij, ↓reduceIte, norm_mul, norm_neg, Complex.norm_natCast,
        Complex.norm_real, Real.norm_of_nonneg hr, Real.norm_of_nonneg hp, hexp, mul_one]
      rw [mul_pow, mul_pow, ← pow_mul, mul_comm k 2, pow_mul]
      push_cast
      ring
    rw [heq]
    exact (summable_succ_sq_mul_geom hq0 hq1).mul_left _
  · simp [evalDerivDiagEntry, hij]

def evalDerivDiagVec {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) : DiskHilbert n A :=
  ⟨evalDerivDiagEntry D A j θ ρ, evalDerivDiagEntry_memLp D A j θ hρ⟩

/-- Off-diagonal (`i ≠ j`) complex holomorphic summand for `evalDerivVec_decayed`. -/
def evalDerivOffDiag_term {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (p : DiskIdx n A) (z : ℂ) : ℂ :=
  if p.1.1 = j then 0
  else
    -((p.2 + 1 : ℕ) : ℂ) * ((ρ⁻¹ ^ p.2 : ℝ) : ℂ) * z ^ p.2 *
      ((D.radius p.1.1 ^ ((p.2 : ℝ) + 1 / 2) : ℝ) : ℂ) /
      ((D.center j - D.center p.1.1) + z * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I))) ^ (p.2 + 2)

def evalDerivOffDiag_C {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (z : ℂ) : DiskHilbert n A :=
  ∑' p : DiskIdx n A, evalDerivOffDiag_term D A j θ ρ p z • lp.single 2 p (1 : ℂ)

lemma evalDerivOffDiag_C_summable {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    (θ : ℝ) {R_max ρ : ℝ} (hR0 : 0 < R_max) (hρ : 1 < ρ)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    {z : ℂ} (hz : ‖z‖ < R_max) :
    Summable (fun p : DiskIdx n A => evalDerivOffDiag_term D A j θ ρ p z • lp.single 2 p (1 : ℂ)) := by
  have hρ0 : 0 < ρ := by linarith
  have hinv_le : ρ⁻¹ ≤ 1 := (inv_le_one₀ hρ0).mpr hρ.le
  let u : DiskIdx n A → ℝ := fun p =>
    (1 / (R_max ^ 2 * (D.radius p.1.1 * Real.sqrt (D.radius p.1.1)))) *
      (((p.2 + 1 : ℝ)) * (‖z‖ / R_max) ^ p.2)
  have hu : Summable u := by
    refine (hlra_summable_prod_of_fintype_nonneg (f := u) (fun p => ?_) fun i => ?_).1
    · exact mul_nonneg
        (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _)
          (mul_nonneg (D.radius_pos _).le (Real.sqrt_nonneg _))))
        (mul_nonneg (by positivity) (pow_nonneg (div_nonneg (norm_nonneg z) hR0.le) _))
    · dsimp only [u]
      exact (summable_succ_mul_geom (div_nonneg (norm_nonneg z) hR0.le)
        ((div_lt_one hR0).mpr hz)).mul_left _
  refine Summable.of_norm_bounded hu fun p => ?_
  rw [norm_smul, lp.norm_single (by norm_num), norm_one, mul_one]
  rcases p with ⟨i, k⟩
  dsimp only [evalDerivOffDiag_term, u]
  split_ifs with hij
  · rw [norm_zero]
    exact mul_nonneg
      (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _)
        (mul_nonneg (D.radius_pos _).le (Real.sqrt_nonneg _))))
      (mul_nonneg (by positivity) (pow_nonneg (div_nonneg (norm_nonneg z) hR0.le) _))
  · have hden := offDiag_denom_lower D hR_sep hij θ hz
    have hri : 0 < D.radius i.1 := D.radius_pos i.1
    have hRri : 0 < R_max * D.radius i.1 := mul_pos hR0 hri
    have hpow_le : ρ⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hρ0.le) hinv_le
    have hnum_le : ((k + 1 : ℕ) : ℝ) * ρ⁻¹ ^ k * ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) ≤
        ((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) := by
      have hnn : 0 ≤ ((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) :=
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg z) k))
          (Real.rpow_nonneg hri.le _)
      nlinarith
    rw [norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, norm_pow, norm_pow,
      Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ0.le) k),
      Real.norm_of_nonneg (Real.rpow_nonneg hri.le _)]
    calc
      ((k + 1 : ℕ) : ℝ) * ρ⁻¹ ^ k * ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) /
          ‖(D.center j - D.center i.1) + z * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ (k + 2)
          ≤ ((k + 1 : ℕ) : ℝ) * ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) /
              (R_max * D.radius i.1) ^ (k + 2) :=
        div_le_div₀ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (norm_nonneg z) k))
            (Real.rpow_nonneg hri.le _))
          hnum_le (pow_pos hRri _) (pow_le_pow_left₀ hRri.le hden.le _)
      _ = 1 / (R_max ^ 2 * (D.radius i.1 * Real.sqrt (D.radius i.1))) *
            (((k + 1 : ℝ)) * (‖z‖ / R_max) ^ k) :=
        alg_deriv_bound hR0 hri k

lemma evalDerivOffDiag_C_differentiableOn {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) (θ : ℝ) {R_max ρ : ℝ} (hR0 : 0 < R_max) (hρ : 1 < ρ)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    DifferentiableOn ℂ (evalDerivOffDiag_C D A j θ ρ) (Metric.ball 0 R_max) := by
  have hρ0 : 0 < ρ := by linarith
  have hinv_le : ρ⁻¹ ≤ 1 := (inv_le_one₀ hρ0).mpr hρ.le
  intro z₀ hz₀
  have hz₀_lt : ‖z₀‖ < R_max := by simpa [Metric.mem_ball, dist_zero_right] using hz₀
  set r : ℝ := (‖z₀‖ + R_max) / 2 with hr_def
  have hr_pos : 0 < r := by linarith [norm_nonneg z₀, hr_def]
  have hr_lt : r < R_max := by linarith [hr_def]
  have hz₀_r : z₀ ∈ Metric.ball (0 : ℂ) r := by
    simp only [Metric.mem_ball, dist_zero_right]
    linarith [hr_def]
  let u : DiskIdx n A → ℝ := fun p =>
    (1 / (R_max ^ 2 * (D.radius p.1.1 * Real.sqrt (D.radius p.1.1)))) *
      (((p.2 + 1 : ℝ)) * (r / R_max) ^ p.2)
  have hu : Summable u := by
    refine (hlra_summable_prod_of_fintype_nonneg (f := u) (fun p => ?_) fun i => ?_).1
    · exact mul_nonneg
        (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _)
          (mul_nonneg (D.radius_pos _).le (Real.sqrt_nonneg _))))
        (mul_nonneg (by positivity) (pow_nonneg (div_nonneg hr_pos.le hR0.le) _))
    · dsimp only [u]
      exact (summable_succ_mul_geom (div_nonneg hr_pos.le hR0.le)
        ((div_lt_one hR0).mpr hr_lt)).mul_left _
  have hdiff_r : DifferentiableOn ℂ (evalDerivOffDiag_C D A j θ ρ) (Metric.ball 0 r) := by
    refine Complex.differentiableOn_tsum_of_summable_norm hu (fun p => ?_) Metric.isOpen_ball
      fun p z hz => ?_
    · refine DifferentiableOn.fun_smul ?_ (differentiableOn_const _)
      rcases p with ⟨i, k⟩
      unfold evalDerivOffDiag_term
      split_ifs with hij
      · exact differentiableOn_const 0
      · refine DifferentiableOn.div
          ((((differentiableOn_const _).fun_mul (differentiableOn_const _)).fun_mul
            (differentiableOn_id.fun_pow k)).fun_mul (differentiableOn_const _))
          (((differentiableOn_const _).fun_add
            (differentiableOn_id.fun_mul (differentiableOn_const _))).fun_pow (k + 2)) ?_
        intro z hz
        have hz_lt : ‖z‖ < R_max := lt_trans (by simpa [Metric.mem_ball, dist_zero_right] using hz) hr_lt
        have hden := offDiag_denom_lower D hR_sep hij θ hz_lt
        exact pow_ne_zero _ (norm_pos_iff.mp (lt_trans (mul_pos hR0 (D.radius_pos i.1)) hden))
    · have hz_lt_r : ‖z‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hz
      have hz_lt : ‖z‖ < R_max := lt_trans hz_lt_r hr_lt
      rw [norm_smul, lp.norm_single (by norm_num), norm_one, mul_one]
      rcases p with ⟨i, k⟩
      dsimp only [evalDerivOffDiag_term, u]
      split_ifs with hij
      · rw [norm_zero]
        exact mul_nonneg
          (div_nonneg zero_le_one (mul_nonneg (sq_nonneg _)
            (mul_nonneg (D.radius_pos _).le (Real.sqrt_nonneg _))))
          (mul_nonneg (by positivity) (pow_nonneg (div_nonneg hr_pos.le hR0.le) _))
      · have hden := offDiag_denom_lower D hR_sep hij θ hz_lt
        have hri : 0 < D.radius i.1 := D.radius_pos i.1
        have hRri : 0 < R_max * D.radius i.1 := mul_pos hR0 hri
        have hpow_le : ρ⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hρ0.le) hinv_le
        have hnum_le : ((k + 1 : ℕ) : ℝ) * ρ⁻¹ ^ k * ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) ≤
            ((k + 1 : ℕ) : ℝ) * r ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) := by
          have h1 : ‖z‖ ^ k ≤ r ^ k := pow_le_pow_left₀ (norm_nonneg z) hz_lt_r.le k
          have h2 : ρ⁻¹ ^ k * ‖z‖ ^ k ≤ r ^ k := by
            have hnn : 0 ≤ ‖z‖ ^ k := pow_nonneg (norm_nonneg z) k
            nlinarith
          have h3 : ((k + 1 : ℕ) : ℝ) * (ρ⁻¹ ^ k * ‖z‖ ^ k) ≤ ((k + 1 : ℕ) : ℝ) * r ^ k :=
            mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
          calc
            ((k + 1 : ℕ) : ℝ) * ρ⁻¹ ^ k * ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2)
                = ((k + 1 : ℕ) : ℝ) * (ρ⁻¹ ^ k * ‖z‖ ^ k) * D.radius i.1 ^ ((k : ℝ) + 1 / 2) := by ring
            _ ≤ ((k + 1 : ℕ) : ℝ) * r ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) :=
                mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hri.le _)
        rw [norm_div, norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_natCast, norm_pow, norm_pow,
          Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ0.le) k),
          Real.norm_of_nonneg (Real.rpow_nonneg hri.le _)]
        calc
          ((k + 1 : ℕ) : ℝ) * ρ⁻¹ ^ k * ‖z‖ ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) /
              ‖(D.center j - D.center i.1) + z * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I))‖ ^ (k + 2)
              ≤ ((k + 1 : ℕ) : ℝ) * r ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) /
                  (R_max * D.radius i.1) ^ (k + 2) :=
            div_le_div₀ (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr_pos.le k))
                (Real.rpow_nonneg hri.le _))
              hnum_le (pow_pos hRri _) (pow_le_pow_left₀ hRri.le hden.le _)
          _ = 1 / (R_max ^ 2 * (D.radius i.1 * Real.sqrt (D.radius i.1))) *
                (((k + 1 : ℝ)) * (r / R_max) ^ k) :=
            alg_deriv_bound hR0 hri k
  exact (hdiff_r.differentiableAt (Metric.isOpen_ball.mem_nhds hz₀_r)).differentiableWithinAt

/-- Decayed boundary derivative evaluation vector `evalDerivVec_decayed D A j θ ρ hρ t`
satisfying `evalDerivVec_decayed t p = ρ^(-p.2) * phi_deriv_entry D_t A (radialPoint D_t j θ 0) p`. -/
def evalDerivVec_decayed {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : DiskHilbert n A :=
  (t ^ (-(3 / 2 : ℝ))) • evalDerivDiagVec D A j θ ρ hρ +
    Real.sqrt t • evalDerivOffDiag_C D A j θ ρ (t : ℂ)

theorem analyticOnNhd_evalDerivVec_decayed {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (j : Fin n) (θ : ℝ) {R_max ρ : ℝ} (hR0 : 0 < R_max) (hρ : 1 < ρ)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    AnalyticOnNhd ℝ (evalDerivVec_decayed D A j θ ρ hρ) (Set.Ioo 0 R_max) := by
  intro t ht
  have ht_mem : (t : ℂ) ∈ Metric.ball (0 : ℂ) R_max := by
    simp only [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
    exact ht.2
  exact ((analyticAt_rpow_const_of_pos ht.1 (-(3 / 2 : ℝ))).fun_smul analyticAt_const).add
    ((analyticAt_sqrt_of_pos ht.1).fun_smul
      (analyticAt_of_differentiableOn_complex Metric.isOpen_ball
        (evalDerivOffDiag_C_differentiableOn D A j θ hR0 hρ hR_sep) ht_mem))

lemma evalDerivVec_decayed_apply {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    (θ : ℝ) {R_max ρ t : ℝ} (hR0 : 0 < R_max) (hρ : 1 < ρ)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (ht : 0 < t) (htR : t < R_max) (p : DiskIdx n A) :
    evalDerivVec_decayed D A j θ ρ hρ t p =
      ((ρ⁻¹ ^ p.2 : ℝ) : ℂ) *
        phi_deriv_entry (scaleDiskFamilyGen D hR_sep t ht htR.le) A
          (radialPoint (scaleDiskFamilyGen D hR_sep t ht htR.le) j θ 0) p := by
  have hsum := evalDerivOffDiag_C_summable D A j θ hR0 hρ hR_sep (z := (t : ℂ))
    (by simpa [Complex.norm_real, Real.norm_of_nonneg ht.le] using htR)
  have heval_off : (evalDerivOffDiag_C D A j θ ρ (t : ℂ)) p =
      evalDerivOffDiag_term D A j θ ρ p (t : ℂ) := by
    change (lp.evalCLM ℂ (fun _ : DiskIdx n A => ℂ) 2 p) (evalDerivOffDiag_C D A j θ ρ (t : ℂ)) = _
    rw [evalDerivOffDiag_C, (lp.evalCLM ℂ (fun _ : DiskIdx n A => ℂ) 2 p).map_tsum hsum]
    rw [tsum_eq_single p]
    · simp [lp.evalCLM]
    · intro q hq
      simp [lp.evalCLM, Pi.single_eq_of_ne (Ne.symm hq)]
  rw [evalDerivVec_decayed, lp.coeFn_add, Pi.add_apply]
  change ((t ^ (-(3 / 2 : ℝ)) : ℝ) : ℂ) * evalDerivDiagEntry D A j θ ρ p +
    (Real.sqrt t : ℂ) * (evalDerivOffDiag_C D A j θ ρ (t : ℂ)) p = _
  rw [heval_off]
  rcases p with ⟨i, k⟩
  by_cases hij : i.1 = j
  · subst hij
    simp only [evalDerivDiagEntry, evalDerivOffDiag_term, ↓reduceIte, mul_zero, add_zero,
      phi_deriv_entry, radialPoint, scaleDiskFamilyGen, add_zero, add_sub_cancel_left]
    have hr : 0 < D.radius i.1 := D.radius_pos i.1
    have htr : 0 < t * D.radius i.1 := mul_pos ht hr
    have hexp_pow : (Complex.exp ((θ : ℂ) * I)) ^ (k + 2) =
        Complex.exp (((k + 2 : ℕ) : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_nat_mul]
      congr 1; ring
    have hexp_inv : (Complex.exp (((k + 2 : ℕ) : ℂ) * (θ : ℂ) * I))⁻¹ =
        Complex.exp (-((k + 2 : ℕ) : ℂ) * (θ : ℂ) * I) := by
      rw [← Complex.exp_neg]
      congr 1; ring
    have htr_rpow : (t * D.radius i.1) ^ ((k : ℝ) + 1 / 2) / (t * D.radius i.1) ^ (k + 2) =
        t ^ (-(3 / 2 : ℝ)) * D.radius i.1 ^ (-(3 / 2 : ℝ)) := by
      have h1 : (t * D.radius i.1) ^ ((k : ℝ) + 1 / 2) / (t * D.radius i.1) ^ (k + 2) =
          (t * D.radius i.1) ^ (-(3 / 2 : ℝ)) := by
        rw [← Real.rpow_natCast (t * D.radius i.1) (k + 2), ← Real.rpow_sub htr]
        congr 1; push_cast; ring
      rw [h1, Real.mul_rpow ht.le hr.le]
    rw [mul_pow, hexp_pow, mul_div_assoc, div_mul_eq_div_div, div_eq_mul_inv (_ / _), hexp_inv,
      ← Complex.ofReal_pow, ← Complex.ofReal_div, htr_rpow, Complex.ofReal_mul]
    ring
  · simp only [evalDerivDiagEntry, evalDerivOffDiag_term, hij, ↓reduceIte, mul_zero, zero_add,
      phi_deriv_entry, radialPoint, scaleDiskFamilyGen, add_zero]
    have hsub : D.center j + ((t * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I) - D.center i.1 =
        (D.center j - D.center i.1) + (t : ℂ) * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
      rw [Complex.ofReal_mul]; ring
    have hri : 0 ≤ D.radius i.1 := (D.radius_pos i.1).le
    have hpow : (t * D.radius i.1) ^ ((k : ℝ) + 1 / 2) =
        Real.sqrt t * t ^ k * D.radius i.1 ^ ((k : ℝ) + 1 / 2) := by
      rw [Real.mul_rpow ht.le hri, Real.rpow_add ht, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
      ring
    rw [hsub, hpow]
    push_cast
    ring

/-- Pairing identity connecting `∑' p, a p * c p` with the Hilbert-space inner product of a
`ρ⁻¹`-decayed vector and a `ρ`-boosted vector. -/
lemma tsum_mul_eq_inner_boosted {n : ℕ} {A : Finset (Fin n)} {ρ : ℝ} (hρ : 1 < ρ)
    (e b : DiskHilbert n A) (a c : DiskIdx n A → ℂ)
    (he : ∀ p, e p = ((ρ⁻¹ ^ p.2 : ℝ) : ℂ) * a p)
    (hb : ∀ p, b p = ((ρ ^ p.2 : ℝ) : ℂ) * c p) :
    (∑' p : DiskIdx n A, a p * c p) = ⟪lp2Conj e, b⟫_ℂ := by
  rw [lp2_inner_conj_left]
  refine tsum_congr fun p => ?_
  rw [he p, hb p]
  have hρne : (ρ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
  push_cast
  rw [inv_pow]
  field_simp [hρne]

/-!
## Section 7: Boundary Extensions and Main Real-Analyticity Theorems on `Set.Ioc (0 : ℝ) 1`
-/

/-- Scaled boundary point `ζ_t = z_j + t * r_j * e^{iθ}` as an affine function of `t : ℝ`. -/
def scaledRadialPoint {n : ℕ} (D : DiskFamily n) (j : Fin n) (θ : ℝ) (t : ℝ) : ℂ :=
  D.center j + ((t * D.radius j : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)

lemma analyticAt_scaledRadialPoint {n : ℕ} (D : DiskFamily n) (j : Fin n) (θ : ℝ) (t : ℝ) :
    AnalyticAt ℝ (scaledRadialPoint D j θ) t := by
  have heq : scaledRadialPoint D j θ = fun s : ℝ =>
      D.center j + (Complex.ofRealCLM s) * ((D.radius j : ℂ) * Complex.exp ((θ : ℂ) * I)) := by
    ext s
    simp only [scaledRadialPoint, Complex.ofRealCLM_apply, Complex.ofReal_mul]
    ring
  rw [heq]
  exact analyticAt_const.add ((Complex.ofRealCLM.analyticAt t).fun_mul analyticAt_const)

lemma scaledRadialPoint_eq_radialPoint {n : ℕ} (D : DiskFamily n) {R_max : ℝ}
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (j : Fin n) (θ : ℝ) {t : ℝ} (ht : 0 < t) (htR : t ≤ R_max) :
    scaledRadialPoint D j θ t =
      radialPoint (scaleDiskFamilyGen D hR_sep t ht htR) j θ 0 := by
  simp [scaledRadialPoint, radialPoint, scaleDiskFamilyGen]

lemma scaledRadialPoint_sub_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {w : ℂ} {R_max : ℝ}
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) {t : ℝ} (ht : 0 < t) (htR : t ≤ R_max) :
    scaledRadialPoint D j θ t - w ≠ 0 := by
  rw [scaledRadialPoint_eq_radialPoint D hR_sep j θ ht htR]
  exact sub_ne_zero.mpr (radialPoint_ne_of_notMem_unionSet _ A
    (scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht htR) hj θ)

/-- Real-analytic boundary evaluation extensions on `Set.Ioo 0 ρ`. -/
def H_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : ℂ :=
  ⟪lp2Conj (evalVec_decayed D A j θ ρ hρ t), u_vec_boosted D A ρ hρ t⟫_ℂ

def q_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : ℂ :=
  1 + ⟪lp2Conj (evalVec_decayed D A j θ ρ hρ t), lp2Conj (Ku_vec_boosted D A ρ hρ t)⟫_ℂ

def S_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : ℂ :=
  ⟪lp2Conj (evalVec_decayed D A j θ ρ hρ t), uw_vec_boosted D A w ρ hρ t⟫_ℂ

def L_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : ℂ :=
  (scaledRadialPoint D j θ t - w)⁻¹ -
    ⟪lp2Conj (evalVec_decayed D A j θ ρ hρ t), lp2Conj (Kuw_vec_boosted D A w ρ hρ t)⟫_ℂ

def Fw_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : ℂ :=
  starRingEnd ℂ (q_hl_ext D A w t) * L_hl_bdry_ext D A w j θ ρ hρ t -
    H_hl_ext D A w t * S_hl_bdry_ext D A w j θ ρ hρ t

def Gw_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : ℂ :=
  q_hl_ext D A w t * S_hl_bdry_ext D A w j θ ρ hρ t -
    starRingEnd ℂ (H_hl_ext D A w t) * L_hl_bdry_ext D A w j θ ρ hρ t

def Pw_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : ℂ :=
  q_hl_bdry_ext D A j θ ρ hρ t * Fw_hl_bdry_ext D A w j θ ρ hρ t +
    H_hl_bdry_ext D A j θ ρ hρ t * Gw_hl_bdry_ext D A w j θ ρ hρ t

/-- Real-analytic boundary derivative extensions on `Set.Ioo 0 ρ`. -/
def dq_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : ℂ :=
  ⟪lp2Conj (evalDerivVec_decayed D A j θ ρ hρ t), lp2Conj (Ku_vec_boosted D A ρ hρ t)⟫_ℂ

def dS_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : ℂ :=
  ⟪lp2Conj (evalDerivVec_decayed D A j θ ρ hρ t), uw_vec_boosted D A w ρ hρ t⟫_ℂ

def dL_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : ℂ :=
  -((scaledRadialPoint D j θ t - w) ^ 2)⁻¹ -
    ⟪lp2Conj (evalDerivVec_decayed D A j θ ρ hρ t), lp2Conj (Kuw_vec_boosted D A w ρ hρ t)⟫_ℂ

def dFw_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : ℂ :=
  starRingEnd ℂ (q_hl_ext D A w t) * dL_hl_bdry_ext D A w j θ ρ hρ t -
    H_hl_ext D A w t * dS_hl_bdry_ext D A w j θ ρ hρ t

def Kw_hl_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ) (j : Fin n) (θ : ℝ)
    (ρ : ℝ) (hρ : 1 < ρ) (t : ℝ) : ℝ :=
  let τ := Complex.I * Complex.exp ((θ : ℂ) * Complex.I)
  (-2 : ℝ) * (((q_hl_bdry_ext D A j θ ρ hρ t * dFw_hl_bdry_ext D A w j θ ρ hρ t -
    dq_hl_bdry_ext D A j θ ρ hρ t * Fw_hl_bdry_ext D A w j θ ρ hρ t) * τ ^ 2).re)

lemma analyticOnNhd_H_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    (θ : ℝ) {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    AnalyticOnNhd ℝ (H_hl_bdry_ext D A j θ ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  exact analyticAt_inner_complex
    (analyticAt_lp2Conj (analyticOnNhd_evalVec_decayed D A j θ hR0 hρ hR_sep t ⟨ht.1, htR⟩))
    (analyticOnNhd_u_vec_boosted D A hρ hρsq hR_sep t ht)

lemma analyticOnNhd_q_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    (θ : ℝ) {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    AnalyticOnNhd ℝ (q_hl_bdry_ext D A j θ ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  exact analyticAt_const.add
    (analyticAt_inner_complex
      (analyticAt_lp2Conj (analyticOnNhd_evalVec_decayed D A j θ hR0 hρ hR_sep t ⟨ht.1, htR⟩))
      (analyticAt_lp2Conj (analyticOnNhd_Ku_vec_boosted D A hρ hρsq hR_sep t ht)))

lemma analyticOnNhd_S_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (j : Fin n) (θ : ℝ) {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (S_hl_bdry_ext D A w j θ ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  exact analyticAt_inner_complex
    (analyticAt_lp2Conj (analyticOnNhd_evalVec_decayed D A j θ hR0 hρ hR_sep t ⟨ht.1, htR⟩))
    (analyticOnNhd_uw_vec_boosted D A hρ hρsq hR_sep hR_w t ht)

lemma analyticOnNhd_L_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (L_hl_bdry_ext D A w j θ ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  have hne := scaledRadialPoint_sub_ne_zero D A hR_sep hR_w hj θ ht.1 htR.le
  have hinv : AnalyticAt ℝ (fun s : ℝ => (scaledRadialPoint D j θ s - w)⁻¹) t :=
    ((analyticAt_scaledRadialPoint D j θ t).sub analyticAt_const).inv hne
  exact hinv.sub
    (analyticAt_inner_complex
      (analyticAt_lp2Conj (analyticOnNhd_evalVec_decayed D A j θ hR0 hρ hR_sep t ⟨ht.1, htR⟩))
      (analyticAt_lp2Conj (analyticOnNhd_Kuw_vec_boosted D A hρ hρsq hR_sep hR_w t ht)))

lemma analyticOnNhd_Fw_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (Fw_hl_bdry_ext D A w j θ ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  exact ((analyticAt_complex_conj (analyticOnNhd_q_hl_ext D A hR0 hR_sep hR_w t ⟨ht.1, htR⟩)).fun_mul
      (analyticOnNhd_L_hl_bdry_ext D A hj θ hρ hρsq hR_sep hR_w t ht)).sub
    ((analyticOnNhd_H_hl_ext D A hR0 hR_sep hR_w t ⟨ht.1, htR⟩).fun_mul
      (analyticOnNhd_S_hl_bdry_ext D A j θ hρ hρsq hR_sep hR_w t ht))

lemma analyticOnNhd_Gw_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (Gw_hl_bdry_ext D A w j θ ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  exact ((analyticOnNhd_q_hl_ext D A hR0 hR_sep hR_w t ⟨ht.1, htR⟩).fun_mul
      (analyticOnNhd_S_hl_bdry_ext D A j θ hρ hρsq hR_sep hR_w t ht)).sub
    ((analyticAt_complex_conj (analyticOnNhd_H_hl_ext D A hR0 hR_sep hR_w t ⟨ht.1, htR⟩)).fun_mul
      (analyticOnNhd_L_hl_bdry_ext D A hj θ hρ hρsq hR_sep hR_w t ht))

theorem analyticOnNhd_Pw_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (Pw_hl_bdry_ext D A w j θ ρ hρ) (Set.Ioo 0 ρ) := by
  intro t ht
  exact ((analyticOnNhd_q_hl_bdry_ext D A j θ hρ hρsq hR_sep t ht).fun_mul
      (analyticOnNhd_Fw_hl_bdry_ext D A hj θ hρ hρsq hR_sep hR_w t ht)).add
    ((analyticOnNhd_H_hl_bdry_ext D A j θ hρ hρsq hR_sep t ht).fun_mul
      (analyticOnNhd_Gw_hl_bdry_ext D A hj θ hρ hρsq hR_sep hR_w t ht))

lemma analyticOnNhd_dq_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n)
    (θ : ℝ) {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    AnalyticOnNhd ℝ (dq_hl_bdry_ext D A j θ ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  exact analyticAt_inner_complex
    (analyticAt_lp2Conj (analyticOnNhd_evalDerivVec_decayed D A j θ hR0 hρ hR_sep t ⟨ht.1, htR⟩))
    (analyticAt_lp2Conj (analyticOnNhd_Ku_vec_boosted D A hρ hρsq hR_sep t ht))

lemma analyticOnNhd_dS_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (j : Fin n) (θ : ℝ) {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (dS_hl_bdry_ext D A w j θ ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  exact analyticAt_inner_complex
    (analyticAt_lp2Conj (analyticOnNhd_evalDerivVec_decayed D A j θ hR0 hρ hR_sep t ⟨ht.1, htR⟩))
    (analyticOnNhd_uw_vec_boosted D A hρ hρsq hR_sep hR_w t ht)

lemma analyticOnNhd_dL_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (dL_hl_bdry_ext D A w j θ ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  have hne := pow_ne_zero 2 (scaledRadialPoint_sub_ne_zero D A hR_sep hR_w hj θ ht.1 htR.le)
  have hinv : AnalyticAt ℝ (fun s : ℝ => -((scaledRadialPoint D j θ s - w) ^ 2)⁻¹) t :=
    ((((analyticAt_scaledRadialPoint D j θ t).sub analyticAt_const).fun_pow 2).inv hne).neg
  exact hinv.sub
    (analyticAt_inner_complex
      (analyticAt_lp2Conj (analyticOnNhd_evalDerivVec_decayed D A j θ hR0 hρ hR_sep t ⟨ht.1, htR⟩))
      (analyticAt_lp2Conj (analyticOnNhd_Kuw_vec_boosted D A hρ hρsq hR_sep hR_w t ht)))

lemma analyticOnNhd_dFw_hl_bdry_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (dFw_hl_bdry_ext D A w j θ ρ hρ) (Set.Ioo 0 ρ) := by
  have hR0 : 0 < R_max := by nlinarith
  intro t ht
  have htR : t < R_max := by nlinarith [ht.1, ht.2]
  exact ((analyticAt_complex_conj (analyticOnNhd_q_hl_ext D A hR0 hR_sep hR_w t ⟨ht.1, htR⟩)).fun_mul
      (analyticOnNhd_dL_hl_bdry_ext D A hj θ hρ hρsq hR_sep hR_w t ht)).sub
    ((analyticOnNhd_H_hl_ext D A hR0 hR_sep hR_w t ⟨ht.1, htR⟩).fun_mul
      (analyticOnNhd_dS_hl_bdry_ext D A j θ hρ hρsq hR_sep hR_w t ht))

theorem analyticOnNhd_Kw_hl_ext {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) {R_max ρ : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j)) :
    AnalyticOnNhd ℝ (Kw_hl_ext D A w j θ ρ hρ) (Set.Ioo 0 ρ) := by
  intro t ht
  have hW : AnalyticAt ℝ (fun s =>
      (q_hl_bdry_ext D A j θ ρ hρ s * dFw_hl_bdry_ext D A w j θ ρ hρ s -
        dq_hl_bdry_ext D A j θ ρ hρ s * Fw_hl_bdry_ext D A w j θ ρ hρ s) *
      (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) ^ 2) t :=
    (((analyticOnNhd_q_hl_bdry_ext D A j θ hρ hρsq hR_sep t ht).fun_mul
        (analyticOnNhd_dFw_hl_bdry_ext D A hj θ hρ hρsq hR_sep hR_w t ht)).sub
      ((analyticOnNhd_dq_hl_bdry_ext D A j θ hρ hρsq hR_sep t ht).fun_mul
        (analyticOnNhd_Fw_hl_bdry_ext D A hj θ hρ hρsq hR_sep hR_w t ht))).fun_mul
      analyticAt_const
  exact analyticAt_const.fun_mul (analyticAt_complex_re hW)

/-! Exact agreement of all boundary extensions on `Set.Ioo 0 ρ`. -/

lemma H_hl_bdry_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    let D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
    H_hl_bdry_ext D A j θ ρ hρ t = H_hl D_t A (radialPoint D_t j θ 0) := by
  intro htR D_t
  have hR0 : 0 < R_max := by nlinarith
  exact (tsum_mul_eq_inner_boosted hρ _ _ _ _
    (evalVec_decayed_apply D A j θ hR0 hρ hR_sep ht.1 htR)
    (u_vec_boosted_apply D A hρ hρsq hR_sep ht)).symm

lemma q_hl_bdry_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (θ : ℝ)
    {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    let D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
    q_hl_bdry_ext D A j θ ρ hρ t = q_hl D_t A (radialPoint D_t j θ 0) := by
  intro htR D_t
  have hR0 : 0 < R_max := by nlinarith
  rw [q_hl_bdry_ext, q_hl]
  congr 1
  refine (tsum_mul_eq_inner_boosted hρ _ _ _ _
    (evalVec_decayed_apply D A j θ hR0 hρ hR_sep ht.1 htR) ?_).symm
  intro p
  simp only [lp2Conj_apply, Ku_vec_boosted_apply D A hρ hρsq hR_sep ht p, map_mul,
    Complex.conj_ofReal]
  rfl

lemma S_hl_bdry_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} (j : Fin n) (θ : ℝ)
    {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    let D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
    let hw_t := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le
    S_hl_bdry_ext D A w j θ ρ hρ t = S_hl D_t A (radialPoint D_t j θ 0) w hw_t := by
  intro htR D_t hw_t
  have hR0 : 0 < R_max := by nlinarith
  exact (tsum_mul_eq_inner_boosted hρ _ _ _ _
    (evalVec_decayed_apply D A j θ hR0 hρ hR_sep ht.1 htR)
    (uw_vec_boosted_apply D A hρ hρsq hR_sep hR_w ht)).symm

lemma L_hl_bdry_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} (j : Fin n) (θ : ℝ)
    {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    let D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
    let hw_t := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le
    L_hl_bdry_ext D A w j θ ρ hρ t = L_hl D_t A (radialPoint D_t j θ 0) w hw_t := by
  intro htR D_t hw_t
  have hR0 : 0 < R_max := by nlinarith
  rw [L_hl_bdry_ext, L_hl, scaledRadialPoint_eq_radialPoint D hR_sep j θ ht.1 htR.le]
  congr 1
  refine (tsum_mul_eq_inner_boosted hρ _ _ _ _
    (evalVec_decayed_apply D A j θ hR0 hρ hR_sep ht.1 htR) ?_).symm
  intro p
  simp only [lp2Conj_apply, Kuw_vec_boosted_apply D A hρ hρsq hR_sep hR_w ht p, map_mul,
    Complex.conj_ofReal]
  rfl

lemma Fw_hl_bdry_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} (j : Fin n) (θ : ℝ)
    {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    let D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
    let hw_t := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le
    Fw_hl_bdry_ext D A w j θ ρ hρ t = Fw_hl D_t A w hw_t (radialPoint D_t j θ 0) := by
  intro htR D_t hw_t
  have hR0 : 0 < R_max := by nlinarith
  rw [Fw_hl_bdry_ext, Fw_hl, q_hl_ext_eq D A hR0 hR_sep hR_w ht.1 htR,
    H_hl_ext_eq D A hR0 hR_sep hR_w ht.1 htR,
    L_hl_bdry_ext_eq D A j θ hρ hρsq hR_sep hR_w ht,
    S_hl_bdry_ext_eq D A j θ hρ hρsq hR_sep hR_w ht]

lemma Gw_hl_bdry_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} (j : Fin n) (θ : ℝ)
    {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    let D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
    let hw_t := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le
    Gw_hl_bdry_ext D A w j θ ρ hρ t = Gw_hl D_t A w hw_t (radialPoint D_t j θ 0) := by
  intro htR D_t hw_t
  have hR0 : 0 < R_max := by nlinarith
  rw [Gw_hl_bdry_ext, Gw_hl, q_hl_ext_eq D A hR0 hR_sep hR_w ht.1 htR,
    H_hl_ext_eq D A hR0 hR_sep hR_w ht.1 htR,
    L_hl_bdry_ext_eq D A j θ hρ hρsq hR_sep hR_w ht,
    S_hl_bdry_ext_eq D A j θ hρ hρsq hR_sep hR_w ht]

theorem Pw_hl_bdry_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ} (j : Fin n) (θ : ℝ)
    {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    let D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
    let hw_t := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le
    Pw_hl_bdry_ext D A w j θ ρ hρ t = Pw_hl D_t A w hw_t (radialPoint D_t j θ 0) := by
  intro htR D_t hw_t
  rw [Pw_hl_bdry_ext, Pw_hl, q_hl_bdry_ext_eq D A j θ hρ hρsq hR_sep ht,
    H_hl_bdry_ext_eq D A j θ hρ hρsq hR_sep ht,
    Fw_hl_bdry_ext_eq D A j θ hρ hρsq hR_sep hR_w ht,
    Gw_hl_bdry_ext_eq D A j θ hρ hρsq hR_sep hR_w ht]

lemma dq_hl_bdry_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {j : Fin n} (hj : j ∈ A)
    (θ : ℝ) {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    let D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
    dq_hl_bdry_ext D A j θ ρ hρ t = deriv (q_hl D_t A) (radialPoint D_t j θ 0) := by
  intro htR D_t
  have hR0 : 0 < R_max := by nlinarith
  rw [dq_hl_bdry_ext, deriv_q_hl_eq_tsum D_t A hj θ]
  refine (tsum_mul_eq_inner_boosted hρ _ _ _ _
    (evalDerivVec_decayed_apply D A j θ hR0 hρ hR_sep ht.1 htR) ?_).symm
  intro p
  simp only [lp2Conj_apply, Ku_vec_boosted_apply D A hρ hρsq hR_sep ht p, map_mul,
    Complex.conj_ofReal]
  rfl

lemma dS_hl_bdry_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    let D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
    let hw_t := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le
    dS_hl_bdry_ext D A w j θ ρ hρ t =
      deriv (fun z : ℂ => S_hl D_t A z w hw_t) (radialPoint D_t j θ 0) := by
  intro htR D_t hw_t
  have hR0 : 0 < R_max := by nlinarith
  rw [dS_hl_bdry_ext, deriv_S_hl_eq_tsum D_t A hw_t hj θ]
  exact (tsum_mul_eq_inner_boosted hρ _ _ _ _
    (evalDerivVec_decayed_apply D A j θ hR0 hρ hR_sep ht.1 htR)
    (uw_vec_boosted_apply D A hρ hρsq hR_sep hR_w ht)).symm

lemma dL_hl_bdry_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    let D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
    let hw_t := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le
    dL_hl_bdry_ext D A w j θ ρ hρ t =
      deriv (fun z : ℂ => L_hl D_t A z w hw_t) (radialPoint D_t j θ 0) := by
  intro htR D_t hw_t
  have hR0 : 0 < R_max := by nlinarith
  rw [dL_hl_bdry_ext, deriv_L_hl_eq_tsum D_t A hw_t hj θ,
    scaledRadialPoint_eq_radialPoint D hR_sep j θ ht.1 htR.le]
  congr 1
  refine (tsum_mul_eq_inner_boosted hρ _ _ _ _
    (evalDerivVec_decayed_apply D A j θ hR0 hρ hR_sep ht.1 htR) ?_).symm
  intro p
  simp only [lp2Conj_apply, Kuw_vec_boosted_apply D A hρ hρsq hR_sep hR_w ht p, map_mul,
    Complex.conj_ofReal]
  rfl

lemma dFw_hl_bdry_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    let D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
    let hw_t := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le
    dFw_hl_bdry_ext D A w j θ ρ hρ t =
      deriv (Fw_hl D_t A w hw_t) (radialPoint D_t j θ 0) := by
  intro htR D_t hw_t
  have hR0 : 0 < R_max := by nlinarith
  rw [dFw_hl_bdry_ext, deriv_Fw_hl_eq D_t A hw_t hj θ,
    q_hl_ext_eq D A hR0 hR_sep hR_w ht.1 htR,
    H_hl_ext_eq D A hR0 hR_sep hR_w ht.1 htR,
    dL_hl_bdry_ext_eq D A hj θ hρ hρsq hR_sep hR_w ht,
    dS_hl_bdry_ext_eq D A hj θ hρ hρsq hR_sep hR_w ht]

theorem Kw_hl_ext_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) {R_max ρ t : ℝ} (hρ : 1 < ρ) (hρsq : ρ * ρ ≤ R_max)
    (hR_sep : ∀ i j : Fin n, i ≠ j → R_max * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (hR_w : ∀ j ∈ A, R_max * D.radius j < dist w (D.center j))
    (ht : t ∈ Set.Ioo 0 ρ) :
    let htR : t < R_max := by nlinarith [ht.1, ht.2]
    let D_t := scaleDiskFamilyGen D hR_sep t ht.1 htR.le
    let hw_t := scaleDiskFamilyGen_mem_compl D A hR_sep hR_w ht.1 htR.le
    Kw_hl_ext D A w j θ ρ hρ t = Kw_hl D_t A w hw_t j θ := by
  intro htR D_t hw_t
  rw [Kw_hl_ext, Kw_hl, q_hl_bdry_ext_eq D A j θ hρ hρsq hR_sep ht,
    dFw_hl_bdry_ext_eq D A hj θ hρ hρsq hR_sep hR_w ht,
    dq_hl_bdry_ext_eq D A hj θ hρ hρsq hR_sep ht,
    Fw_hl_bdry_ext_eq D A j θ hρ hρsq hR_sep hR_w ht]

/-!
### Canonical Scaled Functions and Main `AnalyticOnNhd ℝ` Theorems on `Set.Ioc (0 : ℝ) 1`
-/

/-- Canonical radius-scaled `Psi_hl` defined on the open interval `(0, maxScaleFactor D A hw) ⊃ (0, 1]`. -/
def Psi_hl_scaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ)
    (hw : w ∉ D.unionSet A) (t : ℝ) : ℝ :=
  if h : 0 < t ∧ t < maxScaleFactor D A hw then
    Psi_hl (scaleDiskFamilyGen D (maxScaleFactor_sep D A hw) t h.1 h.2.le) A w
  else 0

/-- Canonical radius-scaled boundary `Pw_hl` defined on `(0, maxScaleFactor D A hw) ⊃ (0, 1]`. -/
def Pw_hl_bdry_scaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ)
    (hw : w ∉ D.unionSet A) (j : Fin n) (θ : ℝ) (t : ℝ) : ℂ :=
  if h : 0 < t ∧ t < maxScaleFactor D A hw then
    let D_t := scaleDiskFamilyGen D (maxScaleFactor_sep D A hw) t h.1 h.2.le
    Pw_hl D_t A w
      (scaleDiskFamilyGen_mem_compl D A (maxScaleFactor_sep D A hw) (maxScaleFactor_w D A hw) h.1 h.2.le)
      (radialPoint D_t j θ 0)
  else 0

/-- Canonical radius-scaled boundary `Kw_hl` defined on `(0, maxScaleFactor D A hw) ⊃ (0, 1]`. -/
def Kw_hl_scaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (w : ℂ)
    (hw : w ∉ D.unionSet A) (j : Fin n) (θ : ℝ) (t : ℝ) : ℝ :=
  if h : 0 < t ∧ t < maxScaleFactor D A hw then
    let D_t := scaleDiskFamilyGen D (maxScaleFactor_sep D A hw) t h.1 h.2.le
    Kw_hl D_t A w
      (scaleDiskFamilyGen_mem_compl D A (maxScaleFactor_sep D A hw) (maxScaleFactor_w D A hw) h.1 h.2.le)
      j θ
  else 0

lemma Psi_hl_scaled_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Psi_hl_scaled D A w hw t = Psi_hl (scaleDiskFamily D t ht) A w := by
  have hlt : t < maxScaleFactor D A hw := lt_of_le_of_lt ht.2 (maxScaleFactor_gt_one D A hw)
  simp only [Psi_hl_scaled, ht.1, hlt, and_self, ↓reduceDIte]
  rfl

lemma Psi_hl_scaled_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) :
    Psi_hl_scaled D A w hw 1 = Psi_hl D A w := by
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  rw [Psi_hl_scaled_eq D A hw h1, scaleDiskFamily_one D h1]

lemma Pw_hl_bdry_scaled_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) (j : Fin n) (θ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Pw_hl_bdry_scaled D A w hw j θ t =
      Pw_hl (scaleDiskFamily D t ht) A w (scaleDiskFamily_mem_compl D A hw ht)
        (radialPoint (scaleDiskFamily D t ht) j θ 0) := by
  have hlt : t < maxScaleFactor D A hw := lt_of_le_of_lt ht.2 (maxScaleFactor_gt_one D A hw)
  simp only [Pw_hl_bdry_scaled, ht.1, hlt, and_self, ↓reduceDIte]
  rfl

lemma Pw_hl_bdry_scaled_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) (j : Fin n) (θ : ℝ) :
    Pw_hl_bdry_scaled D A w hw j θ 1 = Pw_hl D A w hw (radialPoint D j θ 0) := by
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  rw [Pw_hl_bdry_scaled_eq D A hw j θ h1]
  simp only [scaleDiskFamily_one D h1]

lemma Kw_hl_scaled_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) (j : Fin n) (θ : ℝ) {t : ℝ} (ht : t ∈ Set.Ioc (0 : ℝ) 1) :
    Kw_hl_scaled D A w hw j θ t =
      Kw_hl (scaleDiskFamily D t ht) A w (scaleDiskFamily_mem_compl D A hw ht) j θ := by
  have hlt : t < maxScaleFactor D A hw := lt_of_le_of_lt ht.2 (maxScaleFactor_gt_one D A hw)
  simp only [Kw_hl_scaled, ht.1, hlt, and_self, ↓reduceDIte]
  rfl

lemma Kw_hl_scaled_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) (j : Fin n) (θ : ℝ) :
    Kw_hl_scaled D A w hw j θ 1 = Kw_hl D A w hw j θ := by
  have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
  rw [Kw_hl_scaled_eq D A hw j θ h1]
  simp only [scaleDiskFamily_one D h1]

theorem Psi_hl_scaled_pos {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) (maxScaleFactor D A hw)) :
    0 < Psi_hl_scaled D A w hw t := by
  simp only [Psi_hl_scaled, ht.1, ht.2, and_self, ↓reduceDIte]
  exact Psi_hl_pos_unconditional _ A
    (scaleDiskFamilyGen_mem_compl D A (maxScaleFactor_sep D A hw) (maxScaleFactor_w D A hw) ht.1 ht.2.le)

/-- **Main Theorem 1**: `t ↦ Psi_hl_scaled D A w hw t` is real-analytic (`AnalyticOnNhd ℝ`)
on `Set.Ioc (0 : ℝ) 1`. -/
theorem analyticOnNhd_Psi_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) :
    AnalyticOnNhd ℝ (Psi_hl_scaled D A w hw) (Set.Ioc (0 : ℝ) 1) := by
  set R_max := maxScaleFactor D A hw
  have hR1 : 1 < R_max := maxScaleFactor_gt_one D A hw
  have hR0 : 0 < R_max := by linarith
  have hsep := maxScaleFactor_sep D A hw
  have hwR := maxScaleFactor_w D A hw
  intro t ht
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) R_max := ⟨ht.1, lt_of_le_of_lt ht.2 hR1⟩
  have hAn := analyticOnNhd_Psi_hl_ext D A hR0 hsep hwR t ht_mem
  refine hAn.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
  have hs_and : 0 < s ∧ s < maxScaleFactor D A hw := ⟨hs.1, hs.2⟩
  simp only [Psi_hl_scaled, hs_and]
  exact Psi_hl_ext_eq D A hR0 hsep hwR hs.1 hs.2

/-- **Main Theorem 2**: `t ↦ Pw_hl_bdry_scaled D A w hw j θ t` is real-analytic (`AnalyticOnNhd ℝ`)
on `Set.Ioc (0 : ℝ) 1` for every `j ∈ A` and `θ : ℝ`. -/
theorem analyticOnNhd_Pw_hl_bdry {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    AnalyticOnNhd ℝ (Pw_hl_bdry_scaled D A w hw j θ) (Set.Ioc (0 : ℝ) 1) := by
  set R_max := maxScaleFactor D A hw
  have hR1 : 1 < R_max := maxScaleFactor_gt_one D A hw
  have hR0 : 0 < R_max := by linarith
  have hsep := maxScaleFactor_sep D A hw
  have hwR := maxScaleFactor_w D A hw
  set ρ := Real.sqrt R_max
  have hρ1 : 1 < ρ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one hR1
  have hρsq : ρ * ρ ≤ R_max := (Real.mul_self_sqrt hR0.le).le
  intro t ht
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) ρ := ⟨ht.1, lt_of_le_of_lt ht.2 hρ1⟩
  have hAn := analyticOnNhd_Pw_hl_bdry_ext D A hj θ hρ1 hρsq hsep hwR t ht_mem
  refine hAn.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
  have hsR : s < R_max := by nlinarith [hs.1, hs.2]
  have hs_and : 0 < s ∧ s < maxScaleFactor D A hw := ⟨hs.1, hsR⟩
  simp only [Pw_hl_bdry_scaled, hs_and]
  exact Pw_hl_bdry_ext_eq D A j θ hρ1 hρsq hsep hwR hs

/-- **Main Theorem 3**: `t ↦ Kw_hl_scaled D A w hw j θ t` is real-analytic (`AnalyticOnNhd ℝ`)
on `Set.Ioc (0 : ℝ) 1` for every `j ∈ A` and `θ : ℝ`. -/
theorem analyticOnNhd_Kw_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    AnalyticOnNhd ℝ (Kw_hl_scaled D A w hw j θ) (Set.Ioc (0 : ℝ) 1) := by
  set R_max := maxScaleFactor D A hw
  have hR1 : 1 < R_max := maxScaleFactor_gt_one D A hw
  have hR0 : 0 < R_max := by linarith
  have hsep := maxScaleFactor_sep D A hw
  have hwR := maxScaleFactor_w D A hw
  set ρ := Real.sqrt R_max
  have hρ1 : 1 < ρ := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt zero_le_one hR1
  have hρsq : ρ * ρ ≤ R_max := (Real.mul_self_sqrt hR0.le).le
  intro t ht
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) ρ := ⟨ht.1, lt_of_le_of_lt ht.2 hρ1⟩
  have hAn := analyticOnNhd_Kw_hl_ext D A hj θ hρ1 hρsq hsep hwR t ht_mem
  refine hAn.congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
  have hsR : s < R_max := by nlinarith [hs.1, hs.2]
  have hs_and : 0 < s ∧ s < maxScaleFactor D A hw := ⟨hs.1, hsR⟩
  simp only [Kw_hl_scaled, hs_and]
  exact Kw_hl_ext_eq D A hj θ hρ1 hρsq hsep hwR hs

/-- Real-analyticity of `t ↦ (Psi_hl_scaled D A w hw t)⁻¹` on `Set.Ioc (0 : ℝ) 1`. -/
theorem analyticOnNhd_inv_Psi_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) :
    AnalyticOnNhd ℝ (fun t : ℝ => (Psi_hl_scaled D A w hw t)⁻¹) (Set.Ioc (0 : ℝ) 1) := by
  intro t ht
  have hpos := Psi_hl_scaled_pos D A hw ⟨ht.1, lt_of_le_of_lt ht.2 (maxScaleFactor_gt_one D A hw)⟩
  exact (analyticOnNhd_Psi_hl D A hw t ht).inv hpos.ne'

/-- Real-analyticity of the normalized Schiffer–Hadamard ratio `Kw_hl / Psi_hl` on `Set.Ioc (0 : ℝ) 1`. -/
theorem analyticOnNhd_Kw_div_Psi_hl {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => Kw_hl_scaled D A w hw j θ t / Psi_hl_scaled D A w hw t)
      (Set.Ioc (0 : ℝ) 1) := by
  intro t ht
  have hpos := Psi_hl_scaled_pos D A hw ⟨ht.1, lt_of_le_of_lt ht.2 (maxScaleFactor_gt_one D A hw)⟩
  exact (analyticOnNhd_Kw_hl D A hw hj θ t ht).div (analyticOnNhd_Psi_hl D A hw t ht) hpos.ne'

/-- Indicator-truncated `AnalyticOn ℝ` versions on `Set.Ioc (0 : ℝ) 1` (and `AnalyticOnNhd ℝ`
on `Set.Ioo (0 : ℝ) 1`). -/
theorem analyticOn_Psi_hl_Ioc {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) :
    AnalyticOn ℝ (fun t : ℝ => if h : t ∈ Set.Ioc (0 : ℝ) 1 then
      Psi_hl (scaleDiskFamily D t h) A w else 0) (Set.Ioc (0 : ℝ) 1) := by
  intro t ht
  refine ((analyticOnNhd_Psi_hl D A hw t ht).analyticWithinAt).congr (fun s hs => ?_) ?_
  · simp only [hs, ↓reduceDIte]
    exact (Psi_hl_scaled_eq D A hw hs).symm
  · simp only [ht, ↓reduceDIte]
    exact (Psi_hl_scaled_eq D A hw ht).symm

theorem analyticOn_Pw_hl_bdry_Ioc {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    AnalyticOn ℝ (fun t : ℝ => if h : t ∈ Set.Ioc (0 : ℝ) 1 then
      Pw_hl (scaleDiskFamily D t h) A w (scaleDiskFamily_mem_compl D A hw h)
        (radialPoint (scaleDiskFamily D t h) j θ 0) else 0) (Set.Ioc (0 : ℝ) 1) := by
  intro t ht
  refine ((analyticOnNhd_Pw_hl_bdry D A hw hj θ t ht).analyticWithinAt).congr (fun s hs => ?_) ?_
  · simp only [hs, ↓reduceDIte]
    exact (Pw_hl_bdry_scaled_eq D A hw j θ hs).symm
  · simp only [ht, ↓reduceDIte]
    exact (Pw_hl_bdry_scaled_eq D A hw j θ ht).symm

theorem analyticOn_Kw_hl_Ioc {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    AnalyticOn ℝ (fun t : ℝ => if h : t ∈ Set.Ioc (0 : ℝ) 1 then
      Kw_hl (scaleDiskFamily D t h) A w (scaleDiskFamily_mem_compl D A hw h) j θ else 0)
      (Set.Ioc (0 : ℝ) 1) := by
  intro t ht
  refine ((analyticOnNhd_Kw_hl D A hw hj θ t ht).analyticWithinAt).congr (fun s hs => ?_) ?_
  · simp only [hs, ↓reduceDIte]
    exact (Kw_hl_scaled_eq D A hw j θ hs).symm
  · simp only [ht, ↓reduceDIte]
    exact (Kw_hl_scaled_eq D A hw j θ ht).symm

theorem analyticOnNhd_Psi_hl_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) :
    AnalyticOnNhd ℝ (fun t : ℝ => if h : t ∈ Set.Ioc (0 : ℝ) 1 then
      Psi_hl (scaleDiskFamily D t h) A w else 0) (Set.Ioo (0 : ℝ) 1) := by
  intro t ht
  refine (analyticOnNhd_Psi_hl D A hw t ⟨ht.1, ht.2.le⟩).congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hsIoc : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  simp only [hsIoc, ↓reduceDIte]
  exact Psi_hl_scaled_eq D A hw hsIoc

theorem analyticOnNhd_Pw_hl_bdry_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => if h : t ∈ Set.Ioc (0 : ℝ) 1 then
      Pw_hl (scaleDiskFamily D t h) A w (scaleDiskFamily_mem_compl D A hw h)
        (radialPoint (scaleDiskFamily D t h) j θ 0) else 0) (Set.Ioo (0 : ℝ) 1) := by
  intro t ht
  refine (analyticOnNhd_Pw_hl_bdry D A hw hj θ t ⟨ht.1, ht.2.le⟩).congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hsIoc : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  simp only [hsIoc, ↓reduceDIte]
  exact Pw_hl_bdry_scaled_eq D A hw j θ hsIoc

theorem analyticOnNhd_Kw_hl_Ioo {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) {w : ℂ}
    (hw : w ∉ D.unionSet A) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    AnalyticOnNhd ℝ (fun t : ℝ => if h : t ∈ Set.Ioc (0 : ℝ) 1 then
      Kw_hl (scaleDiskFamily D t h) A w (scaleDiskFamily_mem_compl D A hw h) j θ else 0)
      (Set.Ioo (0 : ℝ) 1) := by
  intro t ht
  refine (analyticOnNhd_Kw_hl D A hw hj θ t ⟨ht.1, ht.2.le⟩).congr ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  have hsIoc : s ∈ Set.Ioc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
  simp only [hsIoc, ↓reduceDIte]
  exact Kw_hl_scaled_eq D A hw j θ hsIoc

end AnalyticCapacitySubadditivity
