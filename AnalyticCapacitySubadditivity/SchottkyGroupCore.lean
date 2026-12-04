import AnalyticCapacitySubadditivity.ClassicalInterface
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Data.Finset.Sort
import Mathlib.MeasureTheory.Integral.CircleIntegral
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Free Schottky Group Core, Negative-Trace `SL₂(ℂ)` Generators, and Poincaré 1-Forms

This module constructs the canonical free Schottky group `Γ` associated to a finite family
`D : DiskFamily n` and active subset `A : Finset (Fin n)` with `2 ≤ A.card` (`g := A.card - 1`):

1. Canonical enumeration `activeIdx` (`Fin g → Fin n`) and `refIdx` (`Fin n`).
2. Circle inversions `circleInv` (`σ_j`) and negative-trace `SL₂(ℂ)` generators `genSL2` (`θ_k = σ_ref ∘ σ_k`),
   spinor cocycle `MobiusSL2.chi`, boundary cocycle identity, and exact fixed points `attPt`, `repPt`.
3. Free reduced words `SWord g`, `2g` pairwise disjoint Schottky disks `schottkyDisk`,
   separation predicate `IsSchottkySeparated` with `exists_schottkySeparated_scale`,
   Ping-Pong lemma, injectivity of `evalSL2`, and geometric contraction of `‖chi (evalSL2 γ) z‖`.
4. Convergent Burnside–Schottky Poincaré 1-forms `poincareForm` (`v_k`), holomorphicity,
   `O(1/z^2)` decay at `∞`, exact `Γ`-invariance, exact Schwarz symmetry under `σ_ref`,
   boundary reality on every `∂D_j` (`j ∈ A`), and exact `a`-periods `∮_{∂D_j} v_k dz = δ_{jk}`.
-/

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real BigOperators

namespace AnalyticCapacitySubadditivity.Schottky

noncomputable section

/-!
## Part 1: Canonical Enumeration of Active Indices and Reference Disk
-/

/-- Canonical enumeration of the `g = A.card - 1` active disk indices in `A`. -/
def activeIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : Fin n :=
  (A.orderEmbOfFin rfl) ⟨k.1, by omega⟩

/-- The canonical reference disk index (the largest index in `A`). -/
def refIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) : Fin n :=
  (A.orderEmbOfFin rfl) ⟨A.card - 1, by omega⟩

lemma activeIdx_mem {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : activeIdx A hcard k ∈ A :=
  Finset.orderEmbOfFin_mem A rfl ⟨k.1, by omega⟩

lemma refIdx_mem {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    refIdx A hcard ∈ A :=
  Finset.orderEmbOfFin_mem A rfl ⟨A.card - 1, by omega⟩

lemma activeIdx_injective {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    Function.Injective (activeIdx A hcard) := by
  intro j k hjk
  have h1 := (A.orderEmbOfFin rfl).injective hjk
  exact Fin.ext (by simpa using congrArg Fin.val h1)

lemma activeIdx_ne_refIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : activeIdx A hcard k ≠ refIdx A hcard := by
  intro heq
  have h1 := (A.orderEmbOfFin rfl).injective heq
  have hval : k.1 = A.card - 1 := by simpa using congrArg Fin.val h1
  omega

lemma activeIdx_ne_of_ne {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {j k : Fin (A.card - 1)} (hjk : j ≠ k) :
    activeIdx A hcard j ≠ activeIdx A hcard k :=
  fun h => hjk (activeIdx_injective A hcard h)

lemma mem_A_iff_activeIdx_or_refIdx {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {j : Fin n} :
    j ∈ A ↔ (∃ k : Fin (A.card - 1), activeIdx A hcard k = j) ∨ refIdx A hcard = j := by
  constructor
  · intro hj
    have hrange : Set.range (A.orderEmbOfFin rfl) = (A : Set (Fin n)) :=
      Finset.range_orderEmbOfFin A rfl
    have hj' : j ∈ Set.range (A.orderEmbOfFin rfl) := by rw [hrange]; exact hj
    rcases hj' with ⟨m, rfl⟩
    by_cases hm : m.1 < A.card - 1
    · left
      exact ⟨⟨m.1, hm⟩, rfl⟩
    · right
      have hm_eq : m.1 = A.card - 1 := by omega
      simp [refIdx, Fin.ext_iff, hm_eq]
  · rintro (⟨k, rfl⟩ | rfl)
    · exact activeIdx_mem A hcard k
    · exact refIdx_mem A hcard

/-!
## Part 2: Circle Inversions, `MobiusSL2`, Spinor Cocycle `chi`, and Schottky Generators
-/

/-- Antiholomorphic inversion across the circle `∂D(z₀, r)`. -/
def circleInv (z₀ : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  z₀ + ((r ^ 2 : ℝ) : ℂ) / starRingEnd ℂ (z - z₀)

lemma circleInv_sub (z₀ : ℂ) (r : ℝ) (z : ℂ) :
    circleInv z₀ r z - z₀ = ((r ^ 2 : ℝ) : ℂ) / starRingEnd ℂ (z - z₀) := by
  simp [circleInv]

lemma norm_circleInv_sub (z₀ : ℂ) (r : ℝ) (z : ℂ) :
    ‖circleInv z₀ r z - z₀‖ = r ^ 2 / ‖z - z₀‖ := by
  rw [circleInv_sub, norm_div, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r),
    Complex.norm_conj]

lemma circleInv_ne_center {z₀ z : ℂ} {r : ℝ} (hr : r ≠ 0) (hz : z ≠ z₀) :
    circleInv z₀ r z ≠ z₀ := by
  rw [ne_eq, ← sub_eq_zero, circleInv_sub]
  have h1 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hr
  have h2 : starRingEnd ℂ (z - z₀) ≠ 0 := by
    rw [map_ne_zero]
    exact sub_ne_zero.mpr hz
  exact div_ne_zero h1 h2

lemma circleInv_involutive {z₀ z : ℂ} {r : ℝ} (hr : r ≠ 0) (hz : z ≠ z₀) :
    circleInv z₀ r (circleInv z₀ r z) = z := by
  have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hr
  have hz' : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
  simp only [circleInv, add_sub_cancel_left]
  rw [show starRingEnd ℂ (((r ^ 2 : ℝ) : ℂ) / starRingEnd ℂ (z - z₀)) =
      ((r ^ 2 : ℝ) : ℂ) / (z - z₀) by
    rw [map_div₀, Complex.conj_ofReal, Complex.conj_conj]]
  field_simp [hr2, hz']
  ring

lemma circleInv_fix_boundary {z₀ ζ : ℂ} {r : ℝ} (hr : 0 < r) (hζ : ‖ζ - z₀‖ = r) :
    circleInv z₀ r ζ = ζ := by
  have hne : ζ - z₀ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hζ
    linarith
  have hconj_ne : starRingEnd ℂ (ζ - z₀) ≠ 0 := by rwa [map_ne_zero]
  have hmul : (ζ - z₀) * starRingEnd ℂ (ζ - z₀) = ((r ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ]
  rw [circleInv, ← hmul, mul_div_cancel_right₀ _ hconj_ne]
  ring

lemma circleInv_radialPoint_zero {n : ℕ} (D : DiskFamily n) (j : Fin n) (θ : ℝ) :
    circleInv (D.center j) (D.radius j) (radialPoint D j θ 0) = radialPoint D j θ 0 := by
  refine circleInv_fix_boundary (D.radius_pos j) ?_
  simp only [radialPoint, add_zero, add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (D.radius_pos j).le, Complex.norm_exp_ofReal_mul_I, mul_one]

lemma circleInv_maps_ext_to_int {z₀ z : ℂ} {r : ℝ} (hr : 0 < r) (hz : r < ‖z - z₀‖) :
    ‖circleInv z₀ r z - z₀‖ < r := by
  rw [norm_circleInv_sub]
  have hpos : 0 < ‖z - z₀‖ := lt_trans hr hz
  rw [div_lt_iff₀ hpos]
  nlinarith

lemma circleInv_maps_int_to_ext {z₀ z : ℂ} {r : ℝ} (hr : 0 < r) (hne : z ≠ z₀)
    (hz : ‖z - z₀‖ < r) : r < ‖circleInv z₀ r z - z₀‖ := by
  rw [norm_circleInv_sub]
  have hpos : 0 < ‖z - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [lt_div_iff₀ hpos]
  nlinarith

lemma circleInv_sub_circleInv {z₀ z w : ℂ} {r : ℝ} (hz : z ≠ z₀) (hw : w ≠ z₀) :
    circleInv z₀ r z - circleInv z₀ r w =
      -((r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z - w) /
        (starRingEnd ℂ (z - z₀) * starRingEnd ℂ (w - z₀)) := by
  have hz' : starRingEnd ℂ (z - z₀) ≠ 0 := by rw [map_ne_zero]; exact sub_ne_zero.mpr hz
  have hw' : starRingEnd ℂ (w - z₀) ≠ 0 := by rw [map_ne_zero]; exact sub_ne_zero.mpr hw
  simp only [circleInv]
  have hsub : starRingEnd ℂ (z - w) = starRingEnd ℂ (z - z₀) - starRingEnd ℂ (w - z₀) := by
    rw [← map_sub]
    congr 1
    ring
  rw [hsub]
  field_simp [hz', hw']
  ring

/-- Lightweight `SL₂(ℂ)` matrix structure for Möbius transformations and spinor cocycles. -/
@[ext]
structure MobiusSL2 where
  a : ℂ
  b : ℂ
  c : ℂ
  d : ℂ
  det_eq_one : a * d - b * c = 1

namespace MobiusSL2

def one : MobiusSL2 where
  a := 1
  b := 0
  c := 0
  d := 1
  det_eq_one := by ring

def mul (M₁ M₂ : MobiusSL2) : MobiusSL2 where
  a := M₁.a * M₂.a + M₁.b * M₂.c
  b := M₁.a * M₂.b + M₁.b * M₂.d
  c := M₁.c * M₂.a + M₁.d * M₂.c
  d := M₁.c * M₂.b + M₁.d * M₂.d
  det_eq_one := by
    have h1 := M₁.det_eq_one
    have h2 := M₂.det_eq_one
    calc
      (M₁.a * M₂.a + M₁.b * M₂.c) * (M₁.c * M₂.b + M₁.d * M₂.d) -
          (M₁.a * M₂.b + M₁.b * M₂.d) * (M₁.c * M₂.a + M₁.d * M₂.c)
          = (M₁.a * M₁.d - M₁.b * M₁.c) * (M₂.a * M₂.d - M₂.b * M₂.c) := by ring
      _ = 1 * 1 := by rw [h1, h2]
      _ = 1 := one_mul 1

def inv (M : MobiusSL2) : MobiusSL2 where
  a := M.d
  b := -M.b
  c := -M.c
  d := M.a
  det_eq_one := by
    have h := M.det_eq_one
    linear_combination h

private lemma mul_assoc_aux (M₁ M₂ M₃ : MobiusSL2) :
    mul (mul M₁ M₂) M₃ = mul M₁ (mul M₂ M₃) := by
  ext <;> simp only [mul] <;> ring

private lemma one_mul_aux (M : MobiusSL2) : mul one M = M := by
  ext <;> simp only [one, mul] <;> ring

private lemma mul_one_aux (M : MobiusSL2) : mul M one = M := by
  ext <;> simp only [one, mul] <;> ring

private lemma inv_mul_cancel_aux (M : MobiusSL2) : mul (inv M) M = one := by
  have h := M.det_eq_one
  ext <;> simp only [one, mul, inv]
  · linear_combination h
  · ring
  · ring
  · linear_combination h

instance : Group MobiusSL2 where
  mul := MobiusSL2.mul
  one := MobiusSL2.one
  inv := MobiusSL2.inv
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one := mul_one_aux
  inv_mul_cancel := inv_mul_cancel_aux

@[simp] lemma one_a : (1 : MobiusSL2).a = 1 := rfl
@[simp] lemma one_b : (1 : MobiusSL2).b = 0 := rfl
@[simp] lemma one_c : (1 : MobiusSL2).c = 0 := rfl
@[simp] lemma one_d : (1 : MobiusSL2).d = 1 := rfl
@[simp] lemma mul_a (M₁ M₂ : MobiusSL2) : (M₁ * M₂).a = M₁.a * M₂.a + M₁.b * M₂.c := rfl
@[simp] lemma mul_b (M₁ M₂ : MobiusSL2) : (M₁ * M₂).b = M₁.a * M₂.b + M₁.b * M₂.d := rfl
@[simp] lemma mul_c (M₁ M₂ : MobiusSL2) : (M₁ * M₂).c = M₁.c * M₂.a + M₁.d * M₂.c := rfl
@[simp] lemma mul_d (M₁ M₂ : MobiusSL2) : (M₁ * M₂).d = M₁.c * M₂.b + M₁.d * M₂.d := rfl
@[simp] lemma inv_a (M : MobiusSL2) : M⁻¹.a = M.d := rfl
@[simp] lemma inv_b (M : MobiusSL2) : M⁻¹.b = -M.b := rfl
@[simp] lemma inv_c (M : MobiusSL2) : M⁻¹.c = -M.c := rfl
@[simp] lemma inv_d (M : MobiusSL2) : M⁻¹.d = M.a := rfl

/-- The denominator `c z + d` of `M ∈ SL₂(ℂ)` at `z ∈ ℂ`. -/
def denom (M : MobiusSL2) (z : ℂ) : ℂ := M.c * z + M.d

/-- The fractional linear action `(a z + b) / (c z + d)` of `M ∈ SL₂(ℂ)`. -/
def act (M : MobiusSL2) (z : ℂ) : ℂ := (M.a * z + M.b) / (M.c * z + M.d)

/-- The spinor cocycle `χ(M, z) = (c z + d)⁻¹` of `M ∈ SL₂(ℂ)`. -/
def chi (M : MobiusSL2) (z : ℂ) : ℂ := (M.c * z + M.d)⁻¹

@[simp] lemma denom_one (z : ℂ) : (1 : MobiusSL2).denom z = 1 := by simp [denom]
@[simp] lemma act_one (z : ℂ) : (1 : MobiusSL2).act z = z := by simp [act]
@[simp] lemma chi_one (z : ℂ) : (1 : MobiusSL2).chi z = 1 := by simp [chi]

lemma denom_mul (M₁ M₂ : MobiusSL2) {z : ℂ} (h₂ : M₂.denom z ≠ 0) :
    (M₁ * M₂).denom z = M₁.denom (M₂.act z) * M₂.denom z := by
  simp only [denom, act, mul_c, mul_d] at h₂ ⊢
  field_simp [h₂]
  ring

lemma act_mul (M₁ M₂ : MobiusSL2) {z : ℂ} (h₂ : M₂.denom z ≠ 0) :
    (M₁ * M₂).act z = M₁.act (M₂.act z) := by
  have hnum : (M₁ * M₂).a * z + (M₁ * M₂).b = (M₁.a * M₂.act z + M₁.b) * M₂.denom z := by
    simp only [denom, act, mul_a, mul_b] at h₂ ⊢
    field_simp [h₂]
    ring
  have hden := denom_mul M₁ M₂ h₂
  simp only [act]
  change ((M₁ * M₂).a * z + (M₁ * M₂).b) / (M₁ * M₂).denom z =
    (M₁.a * M₂.act z + M₁.b) / M₁.denom (M₂.act z)
  rw [hnum, hden, mul_div_mul_right _ _ h₂]

lemma chi_mul (M₁ M₂ : MobiusSL2) {z : ℂ} (h₂ : M₂.denom z ≠ 0) :
    (M₁ * M₂).chi z = M₁.chi (M₂.act z) * M₂.chi z := by
  change ((M₁ * M₂).denom z)⁻¹ = (M₁.denom (M₂.act z))⁻¹ * (M₂.denom z)⁻¹
  rw [denom_mul M₁ M₂ h₂, mul_inv]

lemma denom_inv_act (M : MobiusSL2) {z : ℂ} (hz : M.denom z ≠ 0) :
    M⁻¹.denom (M.act z) = (M.denom z)⁻¹ := by
  have hdet := M.det_eq_one
  simp only [denom, act, inv_c, inv_d] at hz ⊢
  field_simp [hz]
  linear_combination hdet

lemma denom_inv_act_ne_zero (M : MobiusSL2) {z : ℂ} (hz : M.denom z ≠ 0) :
    M⁻¹.denom (M.act z) ≠ 0 := by
  rw [denom_inv_act M hz]
  exact inv_ne_zero hz

lemma act_inv (M : MobiusSL2) {z : ℂ} (hz : M.denom z ≠ 0) :
    M⁻¹.act (M.act z) = z := by
  rw [← act_mul M⁻¹ M hz, inv_mul_cancel, act_one]

lemma chi_inv (M : MobiusSL2) {z : ℂ} (hz : M.denom z ≠ 0) :
    M⁻¹.chi (M.act z) * M.chi z = 1 := by
  rw [← chi_mul M⁻¹ M hz, inv_mul_cancel, chi_one]

lemma hasDerivAt_act (M : MobiusSL2) {z : ℂ} (hz : M.denom z ≠ 0) :
    HasDerivAt M.act (M.chi z ^ 2) z := by
  have hnum : HasDerivAt (fun w : ℂ => M.a * w + M.b) M.a z := by
    simpa using ((hasDerivAt_id z).const_mul M.a).add_const M.b
  have hden : HasDerivAt (fun w : ℂ => M.c * w + M.d) M.c z := by
    simpa using ((hasDerivAt_id z).const_mul M.c).add_const M.d
  have hdiv := hnum.div hden hz
  have hEq : (M.a * (M.c * z + M.d) - (M.a * z + M.b) * M.c) / (M.c * z + M.d) ^ 2 =
      M.chi z ^ 2 := by
    have hdet := M.det_eq_one
    simp only [chi]
    rw [inv_pow, ← one_div]
    congr 1
    linear_combination hdet
  rw [hEq] at hdiv
  exact hdiv

lemma act_sub_act (M : MobiusSL2) {z w : ℂ} (hz : M.denom z ≠ 0) (hw : M.denom w ≠ 0) :
    M.act z - M.act w = (z - w) * M.chi z * M.chi w := by
  have hdet := M.det_eq_one
  simp only [act, chi, denom] at hz hw ⊢
  rw [div_sub_div _ _ hz hw, div_eq_iff (mul_ne_zero hz hw)]
  have hlhs : (M.a * z + M.b) * (M.c * w + M.d) - (M.c * z + M.d) * (M.a * w + M.b) =
      (z - w) * (M.a * M.d - M.b * M.c) := by ring
  have hrhs : (z - w) * (M.c * z + M.d)⁻¹ * (M.c * w + M.d)⁻¹ *
      ((M.c * z + M.d) * (M.c * w + M.d)) =
      (z - w) * ((M.c * z + M.d)⁻¹ * (M.c * z + M.d)) *
        ((M.c * w + M.d)⁻¹ * (M.c * w + M.d)) := by ring
  rw [hlhs, hdet, hrhs, inv_mul_cancel₀ hz, inv_mul_cancel₀ hw]
  ring

/-- Exact term-by-term `SL₂(ℂ)` invariance of the elementary 1-form `(z - a)⁻¹ - (z - b)⁻¹`. -/
lemma elementary_form_mobius_invariance (M : MobiusSL2) {z a b : ℂ}
    (hz : M.denom z ≠ 0) (ha : M.denom a ≠ 0) (hb : M.denom b ≠ 0)
    (hza : z ≠ a) (hzb : z ≠ b) :
    ((M.act z - M.act a)⁻¹ - (M.act z - M.act b)⁻¹) * M.chi z ^ 2 =
      (z - a)⁻¹ - (z - b)⁻¹ := by
  have hza' : z - a ≠ 0 := sub_ne_zero.mpr hza
  have hzb' : z - b ≠ 0 := sub_ne_zero.mpr hzb
  rw [act_sub_act M hz ha, act_sub_act M hz hb]
  have hstep : ∀ {u : ℂ}, M.denom u ≠ 0 → z - u ≠ 0 →
      ((z - u) * M.chi z * M.chi u)⁻¹ * M.chi z ^ 2 =
        (z - u)⁻¹ - M.c / M.denom z := by
    intro u hu hzu
    simp only [chi, denom] at hz hu ⊢
    rw [mul_inv, mul_inv, inv_inv, inv_inv]
    have hmul : (z - u)⁻¹ * (M.c * z + M.d) * (M.c * u + M.d) * ((M.c * z + M.d)⁻¹) ^ 2 =
        (M.c * u + M.d) / ((z - u) * (M.c * z + M.d)) := by
      rw [eq_div_iff (mul_ne_zero hzu hz)]
      calc
        (z - u)⁻¹ * (M.c * z + M.d) * (M.c * u + M.d) * ((M.c * z + M.d)⁻¹) ^ 2 *
            ((z - u) * (M.c * z + M.d))
            = (M.c * u + M.d) * ((z - u)⁻¹ * (z - u)) *
                ((M.c * z + M.d) * (M.c * z + M.d)⁻¹) ^ 2 := by ring
        _ = M.c * u + M.d := by rw [inv_mul_cancel₀ hzu, mul_inv_cancel₀ hz]; ring
    rw [hmul, eq_sub_iff_add_eq, div_add_div _ _ (mul_ne_zero hzu hz) hz,
      div_eq_iff (mul_ne_zero (mul_ne_zero hzu hz) hz)]
    have : (z - u)⁻¹ * ((z - u) * (M.c * z + M.d) * (M.c * z + M.d)) =
        ((z - u)⁻¹ * (z - u)) * (M.c * z + M.d) * (M.c * z + M.d) := by ring
    rw [this, inv_mul_cancel₀ hzu]
    ring
  rw [sub_mul, hstep ha hza', hstep hb hzb']
  ring

end MobiusSL2

/-- Exact negative-trace `SL₂(ℂ)` Schottky generator `θ_k = σ_ref ∘ σ_k`. -/
def genSL2 {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : MobiusSL2 :=
  let z_k := D.center (activeIdx A hcard k)
  let r_k := D.radius (activeIdx A hcard k)
  let z_n := D.center (refIdx A hcard)
  let r_n := D.radius (refIdx A hcard)
  let C0 := starRingEnd ℂ (z_k - z_n)
  let A0 := z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ)
  let B0 := z_n * ((r_k ^ 2 : ℝ) : ℂ) - z_k * A0
  let D0 := ((r_k ^ 2 : ℝ) : ℂ) - z_k * C0
  let sc := ((r_n * r_k : ℝ) : ℂ)
  { a := A0 / sc
    b := B0 / sc
    c := C0 / sc
    d := D0 / sc
    det_eq_one := by
      have hsc : sc ≠ 0 := by
        change ((r_n * r_k : ℝ) : ℂ) ≠ 0
        exact_mod_cast (mul_pos (D.radius_pos (refIdx A hcard))
          (D.radius_pos (activeIdx A hcard k))).ne'
      have hnum : A0 * D0 - B0 * C0 = sc ^ 2 := by
        simp only [A0, B0, D0, sc]
        push_cast
        ring
      calc
        (A0 / sc) * (D0 / sc) - (B0 / sc) * (C0 / sc)
            = (A0 * D0 - B0 * C0) / sc ^ 2 := by ring
        _ = sc ^ 2 / sc ^ 2 := by rw [hnum]
        _ = 1 := div_self (pow_ne_zero 2 hsc) }

lemma genSL2_det_eq_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k).a * (genSL2 D A hcard k).d -
      (genSL2 D A hcard k).b * (genSL2 D A hcard k).c = 1 :=
  (genSL2 D A hcard k).det_eq_one

/-- Exact real trace formula for `genSL2 D A hcard k`. -/
lemma genSL2_trace {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k).a + (genSL2 D A hcard k).d =
      (((D.radius (refIdx A hcard) ^ 2 + D.radius (activeIdx A hcard k) ^ 2 -
          ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2) /
          (D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k)) : ℝ) : ℂ) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  have hmul_conj : (z_k - z_n) * starRingEnd ℂ (z_k - z_n) = ((‖z_k - z_n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [genSL2, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_add,
    Complex.ofReal_pow, Complex.ofReal_mul]
  rw [← add_div]
  congr 1
  calc
    z_n * starRingEnd ℂ (z_k - z_n) + (r_n : ℂ) ^ 2 +
        ((r_k : ℂ) ^ 2 - z_k * starRingEnd ℂ (z_k - z_n))
        = (r_n : ℂ) ^ 2 + (r_k : ℂ) ^ 2 - (z_k - z_n) * starRingEnd ℂ (z_k - z_n) := by ring
    _ = (r_n : ℂ) ^ 2 + (r_k : ℂ) ^ 2 - (‖z_k - z_n‖ : ℂ) ^ 2 := by
        rw [hmul_conj]; push_cast; rfl

/-- The trace of every Schottky generator `genSL2 D A hcard k` is strictly less than `-2`. -/
lemma genSL2_trace_lt_neg_two {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    (D.radius (refIdx A hcard) ^ 2 + D.radius (activeIdx A hcard k) ^ 2 -
        ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2) /
        (D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k)) < -2 := by
  set r_k := D.radius (activeIdx A hcard k)
  set r_n := D.radius (refIdx A hcard)
  set d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  have hr_k : 0 < r_k := D.radius_pos (activeIdx A hcard k)
  have hr_n : 0 < r_n := D.radius_pos (refIdx A hcard)
  have hsep : r_k + r_n < d := by
    simpa [dist_eq_norm, r_k, r_n, d] using
      D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
  have hsq : (r_k + r_n) ^ 2 < d ^ 2 := by nlinarith
  rw [div_lt_iff₀ (mul_pos hr_n hr_k)]
  nlinarith

/-- Explicit formula for `(genSL2 k).denom z` in terms of `z - z_k`. -/
lemma genSL2_denom_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (z : ℂ) :
    (genSL2 D A hcard k).denom z =
      (starRingEnd ℂ (D.center (activeIdx A hcard k) - D.center (refIdx A hcard)) *
          (z - D.center (activeIdx A hcard k)) + ((D.radius (activeIdx A hcard k) ^ 2 : ℝ) : ℂ)) /
        ((D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k) : ℝ) : ℂ) := by
  simp only [MobiusSL2.denom, genSL2]
  ring

/-- Explicit formula for `(genSL2 k)⁻¹.denom z` in terms of `z - z_n`. -/
lemma genSL2_inv_denom_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (z : ℂ) :
    (genSL2 D A hcard k)⁻¹.denom z =
      (-starRingEnd ℂ (D.center (activeIdx A hcard k) - D.center (refIdx A hcard)) *
          (z - D.center (refIdx A hcard)) + ((D.radius (refIdx A hcard) ^ 2 : ℝ) : ℂ)) /
        ((D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k) : ℝ) : ℂ) := by
  simp only [MobiusSL2.denom, MobiusSL2.inv_c, MobiusSL2.inv_d, genSL2]
  ring

/-- Exact composition identity: `act (genSL2 k) z = σ_ref (σ_k z)` whenever `z ≠ z_k` and
`(genSL2 k).denom z ≠ 0`. -/
lemma act_genSL2 {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) {z : ℂ} (hzk : z ≠ D.center (activeIdx A hcard k))
    (hden : (genSL2 D A hcard k).denom z ≠ 0) :
    (genSL2 D A hcard k).act z =
      circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
        (circleInv (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) z) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set C0 := starRingEnd ℂ (z_k - z_n)
  set sc := ((r_n * r_k : ℝ) : ℂ)
  have hsc : sc ≠ 0 := by
    change ((r_n * r_k : ℝ) : ℂ) ≠ 0
    exact_mod_cast (mul_pos (D.radius_pos (refIdx A hcard))
      (D.radius_pos (activeIdx A hcard k))).ne'
  have hzk' : z - z_k ≠ 0 := sub_ne_zero.mpr hzk
  have hden_num : C0 * (z - z_k) + ((r_k ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    apply hden
    rw [genSL2_denom_eq]
    change (C0 * (z - z_k) + ((r_k ^ 2 : ℝ) : ℂ)) / sc = 0
    rw [h0, zero_div]
  have hconj_inv : starRingEnd ℂ (circleInv z_k r_k z - z_n) =
      (C0 * (z - z_k) + ((r_k ^ 2 : ℝ) : ℂ)) / (z - z_k) := by
    have h1 : circleInv z_k r_k z - z_n =
        (z_k - z_n) + ((r_k ^ 2 : ℝ) : ℂ) / starRingEnd ℂ (z - z_k) := by
      simp only [circleInv]; ring
    rw [h1, map_add, map_div₀, Complex.conj_ofReal, Complex.conj_conj]
    change C0 + ((r_k ^ 2 : ℝ) : ℂ) / (z - z_k) = _
    rw [eq_div_iff hzk', add_mul, div_mul_cancel₀ _ hzk']
  rw [circleInv, hconj_inv, div_div_eq_mul_div]
  have hlhs : (genSL2 D A hcard k).act z =
      (z_n * (C0 * (z - z_k) + ((r_k ^ 2 : ℝ) : ℂ)) + ((r_n ^ 2 : ℝ) : ℂ) * (z - z_k)) /
        (C0 * (z - z_k) + ((r_k ^ 2 : ℝ) : ℂ)) := by
    simp only [MobiusSL2.act, genSL2]
    change ((z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ)) / sc * z +
          (z_n * ((r_k ^ 2 : ℝ) : ℂ) - z_k * (z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ))) / sc) /
        (C0 / sc * z + (((r_k ^ 2 : ℝ) : ℂ) - z_k * C0) / sc) = _
    have hnum_eq : (z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ)) / sc * z +
          (z_n * ((r_k ^ 2 : ℝ) : ℂ) - z_k * (z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ))) / sc =
        (z_n * (C0 * (z - z_k) + ((r_k ^ 2 : ℝ) : ℂ)) + ((r_n ^ 2 : ℝ) : ℂ) * (z - z_k)) / sc := by
      ring
    have hden_eq : C0 / sc * z + (((r_k ^ 2 : ℝ) : ℂ) - z_k * C0) / sc =
        (C0 * (z - z_k) + ((r_k ^ 2 : ℝ) : ℂ)) / sc := by
      ring
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hsc]
  rw [hlhs, div_eq_iff hden_num, add_mul, div_mul_cancel₀ _ hden_num]

/-- At `z = z_k`, `genSL2 k` maps `z_k` to `z_n`. -/
lemma act_genSL2_center {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k).act (D.center (activeIdx A hcard k)) = D.center (refIdx A hcard) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  have hrk : ((r_k ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (D.radius_pos (activeIdx A hcard k)).ne'
  have hsc : ((r_n * r_k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (D.radius_pos (refIdx A hcard))
      (D.radius_pos (activeIdx A hcard k))).ne'
  have hnum : (genSL2 D A hcard k).a * z_k + (genSL2 D A hcard k).b =
      (z_n * ((r_k ^ 2 : ℝ) : ℂ)) / ((r_n * r_k : ℝ) : ℂ) := by
    simp only [genSL2]; ring
  have hden : (genSL2 D A hcard k).c * z_k + (genSL2 D A hcard k).d =
      ((r_k ^ 2 : ℝ) : ℂ) / ((r_n * r_k : ℝ) : ℂ) := by
    simp only [genSL2]; ring
  rw [MobiusSL2.act, hnum, hden, div_div_div_cancel_right₀ hsc, mul_div_cancel_right₀ _ hrk]

/-- At `z = z_n`, `(genSL2 k)⁻¹` maps `z_n` to `z_k`. -/
lemma act_genSL2_inv_refCenter {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k)⁻¹.act (D.center (refIdx A hcard)) = D.center (activeIdx A hcard k) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  have hrn : ((r_n ^ 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast pow_ne_zero 2 (D.radius_pos (refIdx A hcard)).ne'
  have hsc : ((r_n * r_k : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (mul_pos (D.radius_pos (refIdx A hcard))
      (D.radius_pos (activeIdx A hcard k))).ne'
  have hnum : (genSL2 D A hcard k)⁻¹.a * z_n + (genSL2 D A hcard k)⁻¹.b =
      (z_k * ((r_n ^ 2 : ℝ) : ℂ)) / ((r_n * r_k : ℝ) : ℂ) := by
    simp only [MobiusSL2.inv_a, MobiusSL2.inv_b, genSL2]; ring
  have hden : (genSL2 D A hcard k)⁻¹.c * z_n + (genSL2 D A hcard k)⁻¹.d =
      ((r_n ^ 2 : ℝ) : ℂ) / ((r_n * r_k : ℝ) : ℂ) := by
    simp only [MobiusSL2.inv_c, MobiusSL2.inv_d, genSL2]; ring
  rw [MobiusSL2.act, hnum, hden, div_div_div_cancel_right₀ hsc, mul_div_cancel_right₀ _ hrn]

/-- Exact composition identity for `(genSL2 k)⁻¹`: `act (genSL2 k)⁻¹ z = σ_k (σ_ref z)`
whenever `z ≠ z_n` and `(genSL2 k)⁻¹.denom z ≠ 0`. -/
lemma act_genSL2_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) {z : ℂ} (hzn : z ≠ D.center (refIdx A hcard))
    (hden : (genSL2 D A hcard k)⁻¹.denom z ≠ 0) :
    (genSL2 D A hcard k)⁻¹.act z =
      circleInv (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k))
        (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set C0 := starRingEnd ℂ (z_k - z_n)
  set sc := ((r_n * r_k : ℝ) : ℂ)
  have hsc : sc ≠ 0 := by
    change ((r_n * r_k : ℝ) : ℂ) ≠ 0
    exact_mod_cast (mul_pos (D.radius_pos (refIdx A hcard))
      (D.radius_pos (activeIdx A hcard k))).ne'
  have hzn' : z - z_n ≠ 0 := sub_ne_zero.mpr hzn
  have hden_num : -C0 * (z - z_n) + ((r_n ^ 2 : ℝ) : ℂ) ≠ 0 := by
    intro h0
    apply hden
    rw [genSL2_inv_denom_eq]
    change (-C0 * (z - z_n) + ((r_n ^ 2 : ℝ) : ℂ)) / sc = 0
    rw [h0, zero_div]
  have hconj_inv : starRingEnd ℂ (circleInv z_n r_n z - z_k) =
      (-C0 * (z - z_n) + ((r_n ^ 2 : ℝ) : ℂ)) / (z - z_n) := by
    have h1 : circleInv z_n r_n z - z_k =
        -(z_k - z_n) + ((r_n ^ 2 : ℝ) : ℂ) / starRingEnd ℂ (z - z_n) := by
      simp only [circleInv]; ring
    rw [h1, map_add, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_conj]
    change -C0 + ((r_n ^ 2 : ℝ) : ℂ) / (z - z_n) = _
    rw [eq_div_iff hzn', add_mul, div_mul_cancel₀ _ hzn']
  rw [circleInv, hconj_inv, div_div_eq_mul_div]
  have hlhs : (genSL2 D A hcard k)⁻¹.act z =
      (z_k * (-C0 * (z - z_n) + ((r_n ^ 2 : ℝ) : ℂ)) + ((r_k ^ 2 : ℝ) : ℂ) * (z - z_n)) /
        (-C0 * (z - z_n) + ((r_n ^ 2 : ℝ) : ℂ)) := by
    simp only [MobiusSL2.act, MobiusSL2.inv_a, MobiusSL2.inv_b, MobiusSL2.inv_c, MobiusSL2.inv_d,
      genSL2]
    change ((((r_k ^ 2 : ℝ) : ℂ) - z_k * C0) / sc * z +
          -((z_n * ((r_k ^ 2 : ℝ) : ℂ) - z_k * (z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ))) / sc)) /
        (-(C0 / sc) * z + (z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ)) / sc) = _
    have hnum_eq : (((r_k ^ 2 : ℝ) : ℂ) - z_k * C0) / sc * z +
          -((z_n * ((r_k ^ 2 : ℝ) : ℂ) - z_k * (z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ))) / sc) =
        (z_k * (-C0 * (z - z_n) + ((r_n ^ 2 : ℝ) : ℂ)) + ((r_k ^ 2 : ℝ) : ℂ) * (z - z_n)) / sc := by
      ring
    have hden_eq : -(C0 / sc) * z + (z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ)) / sc =
        (-C0 * (z - z_n) + ((r_n ^ 2 : ℝ) : ℂ)) / sc := by
      ring
    rw [hnum_eq, hden_eq, div_div_div_cancel_right₀ hsc]
  rw [hlhs, div_eq_iff hden_num, add_mul, div_mul_cancel₀ _ hden_num]

/-- Boundary cocycle identity: at `ζ = z_k + r_k e^{iθ} ∈ ∂D_k`,
`chi (genSL2 k) ζ = r_n / (e^{iθ} * conj(ζ - z_n))`. -/
lemma chi_genSL2_radialPoint {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (θ : ℝ) :
    (genSL2 D A hcard k).chi (radialPoint D (activeIdx A hcard k) θ 0) =
      (D.radius (refIdx A hcard) : ℂ) /
        (Complex.exp ((θ : ℂ) * Complex.I) *
          starRingEnd ℂ (radialPoint D (activeIdx A hcard k) θ 0 - D.center (refIdx A hcard))) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set ζ := radialPoint D (activeIdx A hcard k) θ 0
  have hrk_pos : 0 < r_k := D.radius_pos (activeIdx A hcard k)
  have hrn_pos : 0 < r_n := D.radius_pos (refIdx A hcard)
  have hζ_sub : ζ - z_k = (r_k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
    simp [ζ, radialPoint, z_k, r_k]
  have hrk_sq : ((r_k ^ 2 : ℝ) : ℂ) =
      (r_k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ (ζ - z_k) := by
    rw [← hζ_sub, Complex.mul_conj, Complex.normSq_eq_norm_sq, hζ_sub, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg hrk_pos.le, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hden : (genSL2 D A hcard k).denom ζ =
      Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ (ζ - z_n) / (r_n : ℂ) := by
    rw [genSL2_denom_eq]
    have hnum : starRingEnd ℂ (z_k - z_n) * (ζ - z_k) + ((r_k ^ 2 : ℝ) : ℂ) =
        (r_k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ (ζ - z_n) := by
      have hconj_sum : starRingEnd ℂ (ζ - z_n) =
          starRingEnd ℂ (z_k - z_n) + starRingEnd ℂ (ζ - z_k) := by
        rw [← map_add]
        congr 1
        ring
      calc
        starRingEnd ℂ (z_k - z_n) * (ζ - z_k) + ((r_k ^ 2 : ℝ) : ℂ)
            = starRingEnd ℂ (z_k - z_n) * ((r_k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) +
                (r_k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ (ζ - z_k) := by
              nth_rw 1 [hζ_sub]; rw [hrk_sq]
        _ = (r_k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) *
              (starRingEnd ℂ (z_k - z_n) + starRingEnd ℂ (ζ - z_k)) := by ring
        _ = (r_k : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) * starRingEnd ℂ (ζ - z_n) := by
              rw [← hconj_sum]
    change (starRingEnd ℂ (z_k - z_n) * (ζ - z_k) + ((r_k ^ 2 : ℝ) : ℂ)) /
        ((r_n * r_k : ℝ) : ℂ) = _
    rw [hnum, Complex.ofReal_mul]
    have hrk_ne : (r_k : ℂ) ≠ 0 := by exact_mod_cast hrk_pos.ne'
    have hrn_ne : (r_n : ℂ) ≠ 0 := by exact_mod_cast hrn_pos.ne'
    field_simp [hrk_ne, hrn_ne]
  change ((genSL2 D A hcard k).denom ζ)⁻¹ = _
  rw [hden, inv_div]

lemma genSL2_denom_radialPoint_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (θ : ℝ) :
    (genSL2 D A hcard k).denom (radialPoint D (activeIdx A hcard k) θ 0) ≠ 0 := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set ζ := radialPoint D (activeIdx A hcard k) θ 0
  have hζ_ne_zn : ζ ≠ z_n := by
    intro hEq
    have hsep := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
    have hnorm : ‖ζ - z_k‖ = r_k := by
      simp [ζ, radialPoint, z_k, r_k, Real.norm_of_nonneg (D.radius_pos _).le]
    have hdist : dist z_k z_n = ‖ζ - z_k‖ := by
      rw [hEq, dist_eq_norm, norm_sub_rev]
    linarith [D.radius_pos (refIdx A hcard)]
  have hchi := chi_genSL2_radialPoint D A hcard k θ
  have hchi_ne : (genSL2 D A hcard k).chi ζ ≠ 0 := by
    rw [hchi]
    refine div_ne_zero (by exact_mod_cast (D.radius_pos (refIdx A hcard)).ne') ?_
    refine mul_ne_zero (Complex.exp_ne_zero _) ?_
    rw [map_ne_zero]
    exact sub_ne_zero.mpr hζ_ne_zn
  intro h0
  apply hchi_ne
  change ((genSL2 D A hcard k).denom ζ)⁻¹ = 0
  rw [h0, inv_zero]

/-- On the boundary circle `∂D_k`, `act (genSL2 k) ζ = σ_ref ζ`. -/
lemma act_genSL2_radialPoint {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (θ : ℝ) :
    (genSL2 D A hcard k).act (radialPoint D (activeIdx A hcard k) θ 0) =
      circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
        (radialPoint D (activeIdx A hcard k) θ 0) := by
  have hne : radialPoint D (activeIdx A hcard k) θ 0 ≠ D.center (activeIdx A hcard k) := by
    intro h0
    have hsub : radialPoint D (activeIdx A hcard k) θ 0 - D.center (activeIdx A hcard k) = 0 :=
      sub_eq_zero.mpr h0
    have hnorm : ‖radialPoint D (activeIdx A hcard k) θ 0 - D.center (activeIdx A hcard k)‖ =
        D.radius (activeIdx A hcard k) := by
      simp [radialPoint, Real.norm_of_nonneg (D.radius_pos _).le]
    rw [hsub, norm_zero] at hnorm
    linarith [D.radius_pos (activeIdx A hcard k)]
  rw [act_genSL2 D A hcard k hne (genSL2_denom_radialPoint_ne_zero D A hcard k θ),
    circleInv_radialPoint_zero]

/-! ### Exact Fixed Points `attPt` and `repPt` of `genSL2 k` -/

/-- Discriminant of the real fixed-point quadratic for `genSL2 D A hcard k`. -/
def fixParamDiscr {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : ℝ :=
  let d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  let r_k := D.radius (activeIdx A hcard k)
  let r_n := D.radius (refIdx A hcard)
  (d ^ 2 - r_k ^ 2 + r_n ^ 2) ^ 2 - 4 * d ^ 2 * r_n ^ 2

lemma fixParamDiscr_eq_trace_form {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    fixParamDiscr D A hcard k =
      (D.radius (refIdx A hcard) ^ 2 + D.radius (activeIdx A hcard k) ^ 2 -
          ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2) ^ 2 -
        4 * D.radius (refIdx A hcard) ^ 2 * D.radius (activeIdx A hcard k) ^ 2 := by
  simp only [fixParamDiscr]
  ring

lemma fixParamDiscr_pos {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : 0 < fixParamDiscr D A hcard k := by
  set d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  set r_k := D.radius (activeIdx A hcard k)
  set r_n := D.radius (refIdx A hcard)
  have hr_k : 0 < r_k := D.radius_pos (activeIdx A hcard k)
  have hr_n : 0 < r_n := D.radius_pos (refIdx A hcard)
  have hsep : r_k + r_n < d := by
    simpa [dist_eq_norm, r_k, r_n, d] using
      D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
  have hfac : fixParamDiscr D A hcard k =
      (d - r_n - r_k) * (d - r_n + r_k) * (d + r_n - r_k) * (d + r_n + r_k) := by
    simp only [fixParamDiscr, d, r_k, r_n]; ring
  rw [hfac]
  have h1 : 0 < d - r_n - r_k := by linarith
  have h2 : 0 < d - r_n + r_k := by linarith
  have h3 : 0 < d + r_n - r_k := by linarith
  have h4 : 0 < d + r_n + r_k := by linarith
  positivity

/-- Real line parameter for the attracting fixed point of `genSL2 k`. -/
def attParam {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : ℝ :=
  let d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  let r_k := D.radius (activeIdx A hcard k)
  let r_n := D.radius (refIdx A hcard)
  ((d ^ 2 - r_k ^ 2 + r_n ^ 2) - Real.sqrt (fixParamDiscr D A hcard k)) / (2 * d ^ 2)

/-- Real line parameter for the repelling fixed point of `genSL2 k`. -/
def repParam {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : ℝ :=
  let d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  let r_k := D.radius (activeIdx A hcard k)
  let r_n := D.radius (refIdx A hcard)
  ((d ^ 2 - r_k ^ 2 + r_n ^ 2) + Real.sqrt (fixParamDiscr D A hcard k)) / (2 * d ^ 2)

/-- Attracting fixed point of `genSL2 D A hcard k` (strictly inside `σ_ref(D_k) ⊂ D_ref`). -/
def attPt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : ℂ :=
  D.center (refIdx A hcard) +
    (attParam D A hcard k : ℂ) * (D.center (activeIdx A hcard k) - D.center (refIdx A hcard))

/-- Repelling fixed point of `genSL2 D A hcard k` (strictly inside `D_k`). -/
def repPt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : ℂ :=
  D.center (refIdx A hcard) +
    (repParam D A hcard k : ℂ) * (D.center (activeIdx A hcard k) - D.center (refIdx A hcard))

lemma center_dist_pos {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    0 < ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ := by
  have hsep := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
  rw [dist_eq_norm] at hsep
  linarith [D.radius_pos (activeIdx A hcard k), D.radius_pos (refIdx A hcard)]

lemma attParam_mul_repParam {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    attParam D A hcard k * repParam D A hcard k =
      D.radius (refIdx A hcard) ^ 2 /
        ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2 := by
  set d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  set r_k := D.radius (activeIdx A hcard k)
  set r_n := D.radius (refIdx A hcard)
  have hd : d ≠ 0 := (center_dist_pos D A hcard k).ne'
  have hΔ : 0 ≤ fixParamDiscr D A hcard k := (fixParamDiscr_pos D A hcard k).le
  simp only [attParam, repParam]
  have hsq : Real.sqrt (fixParamDiscr D A hcard k) ^ 2 = fixParamDiscr D A hcard k :=
    Real.sq_sqrt hΔ
  have hdiff : ((d ^ 2 - r_k ^ 2 + r_n ^ 2) - Real.sqrt (fixParamDiscr D A hcard k)) *
      ((d ^ 2 - r_k ^ 2 + r_n ^ 2) + Real.sqrt (fixParamDiscr D A hcard k)) =
      4 * d ^ 2 * r_n ^ 2 := by
    calc
      ((d ^ 2 - r_k ^ 2 + r_n ^ 2) - Real.sqrt (fixParamDiscr D A hcard k)) *
          ((d ^ 2 - r_k ^ 2 + r_n ^ 2) + Real.sqrt (fixParamDiscr D A hcard k))
          = (d ^ 2 - r_k ^ 2 + r_n ^ 2) ^ 2 - Real.sqrt (fixParamDiscr D A hcard k) ^ 2 := by ring
      _ = (d ^ 2 - r_k ^ 2 + r_n ^ 2) ^ 2 - fixParamDiscr D A hcard k := by rw [hsq]
      _ = 4 * d ^ 2 * r_n ^ 2 := by simp only [fixParamDiscr, d, r_k, r_n]; ring
  calc
    ((d ^ 2 - r_k ^ 2 + r_n ^ 2) - Real.sqrt (fixParamDiscr D A hcard k)) / (2 * d ^ 2) *
        (((d ^ 2 - r_k ^ 2 + r_n ^ 2) + Real.sqrt (fixParamDiscr D A hcard k)) / (2 * d ^ 2))
        = (((d ^ 2 - r_k ^ 2 + r_n ^ 2) - Real.sqrt (fixParamDiscr D A hcard k)) *
            ((d ^ 2 - r_k ^ 2 + r_n ^ 2) + Real.sqrt (fixParamDiscr D A hcard k))) /
            (4 * d ^ 4) := by ring
    _ = (4 * d ^ 2 * r_n ^ 2) / (4 * d ^ 4) := by rw [hdiff]
    _ = r_n ^ 2 / d ^ 2 := by field_simp [hd]

lemma fixParam_quad {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (t : ℝ) :
    let d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
    let r_k := D.radius (activeIdx A hcard k)
    let r_n := D.radius (refIdx A hcard)
    d ^ 2 * t ^ 2 - (d ^ 2 - r_k ^ 2 + r_n ^ 2) * t + r_n ^ 2 =
      d ^ 2 * (t - attParam D A hcard k) * (t - repParam D A hcard k) := by
  set d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  set r_k := D.radius (activeIdx A hcard k)
  set r_n := D.radius (refIdx A hcard)
  have hd : d ≠ 0 := (center_dist_pos D A hcard k).ne'
  have hsum : attParam D A hcard k + repParam D A hcard k =
      (d ^ 2 - r_k ^ 2 + r_n ^ 2) / d ^ 2 := by
    simp only [attParam, repParam, d, r_k, r_n]
    ring
  have hprod := attParam_mul_repParam D A hcard k
  change d ^ 2 * t ^ 2 - (d ^ 2 - r_k ^ 2 + r_n ^ 2) * t + r_n ^ 2 =
    d ^ 2 * (t - attParam D A hcard k) * (t - repParam D A hcard k)
  symm
  calc
    d ^ 2 * (t - attParam D A hcard k) * (t - repParam D A hcard k)
        = d ^ 2 * t ^ 2 - d ^ 2 * (attParam D A hcard k + repParam D A hcard k) * t +
            d ^ 2 * (attParam D A hcard k * repParam D A hcard k) := by ring
    _ = d ^ 2 * t ^ 2 - d ^ 2 * ((d ^ 2 - r_k ^ 2 + r_n ^ 2) / d ^ 2) * t +
            d ^ 2 * (r_n ^ 2 / d ^ 2) := by rw [hsum, hprod]
    _ = d ^ 2 * t ^ 2 - (d ^ 2 - r_k ^ 2 + r_n ^ 2) * t + r_n ^ 2 := by field_simp [hd]

lemma attParam_lt_repParam {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    attParam D A hcard k < repParam D A hcard k := by
  simp only [attParam, repParam]
  have hd2 : 0 < 2 * ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2 :=
    mul_pos two_pos (sq_pos_of_pos (center_dist_pos D A hcard k))
  have hsq : 0 < Real.sqrt (fixParamDiscr D A hcard k) :=
    Real.sqrt_pos.mpr (fixParamDiscr_pos D A hcard k)
  exact div_lt_div_of_pos_right (by linarith) hd2

lemma attParam_pos {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : 0 < attParam D A hcard k := by
  set d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  set r_k := D.radius (activeIdx A hcard k)
  set r_n := D.radius (refIdx A hcard)
  have hsep : r_k + r_n < d := by
    simpa [dist_eq_norm, r_k, r_n, d] using
      D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
  have hB : 0 < d ^ 2 - r_k ^ 2 + r_n ^ 2 := by
    nlinarith [D.radius_pos (activeIdx A hcard k), D.radius_pos (refIdx A hcard)]
  have hlt : Real.sqrt (fixParamDiscr D A hcard k) < d ^ 2 - r_k ^ 2 + r_n ^ 2 := by
    rw [Real.sqrt_lt' hB]
    have hpos : 0 < 4 * d ^ 2 * r_n ^ 2 := by
      have := center_dist_pos D A hcard k
      have := D.radius_pos (refIdx A hcard)
      positivity
    simp only [fixParamDiscr, d, r_k, r_n]
    linarith
  simp only [attParam]
  exact div_pos (by linarith) (mul_pos two_pos (sq_pos_of_pos (center_dist_pos D A hcard k)))

lemma attParam_lt_ratio {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    attParam D A hcard k <
      D.radius (refIdx A hcard) /
        ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ := by
  set d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  set r_k := D.radius (activeIdx A hcard k)
  set r_n := D.radius (refIdx A hcard)
  have hd : 0 < d := center_dist_pos D A hcard k
  have hr_k : 0 < r_k := D.radius_pos (activeIdx A hcard k)
  have hr_n : 0 < r_n := D.radius_pos (refIdx A hcard)
  have hsep : r_k + r_n < d := by
    simpa [dist_eq_norm, r_k, r_n, d] using
      D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
  have hq := fixParam_quad D A hcard k (r_n / d)
  have hneg : d ^ 2 * (r_n / d) ^ 2 - (d ^ 2 - r_k ^ 2 + r_n ^ 2) * (r_n / d) + r_n ^ 2 < 0 := by
    have hEq : d ^ 2 * (r_n / d) ^ 2 - (d ^ 2 - r_k ^ 2 + r_n ^ 2) * (r_n / d) + r_n ^ 2 =
        (r_n / d) * (r_k ^ 2 - (d - r_n) ^ 2) := by field_simp [hd.ne']; ring
    rw [hEq]
    have hfac : r_k ^ 2 - (d - r_n) ^ 2 < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (div_pos hr_n hd) hfac
  rw [hq] at hneg
  have hlt := attParam_lt_repParam D A hcard k
  by_contra hge
  push Not at hge
  have h1 : r_n / d - attParam D A hcard k ≤ 0 := by linarith
  have h2 : r_n / d - repParam D A hcard k < 0 := by linarith
  have hprod : 0 ≤ d ^ 2 * (r_n / d - attParam D A hcard k) * (r_n / d - repParam D A hcard k) :=
    mul_nonneg_of_nonpos_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) h1) h2.le
  linarith

lemma one_sub_ratio_lt_repParam {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    1 - D.radius (activeIdx A hcard k) /
        ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ <
      repParam D A hcard k := by
  set d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  set r_k := D.radius (activeIdx A hcard k)
  set r_n := D.radius (refIdx A hcard)
  have hd : 0 < d := center_dist_pos D A hcard k
  have hr_k : 0 < r_k := D.radius_pos (activeIdx A hcard k)
  have hr_n : 0 < r_n := D.radius_pos (refIdx A hcard)
  have hsep : r_k + r_n < d := by
    simpa [dist_eq_norm, r_k, r_n, d] using
      D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
  have hq := fixParam_quad D A hcard k (1 - r_k / d)
  have hneg : d ^ 2 * (1 - r_k / d) ^ 2 - (d ^ 2 - r_k ^ 2 + r_n ^ 2) * (1 - r_k / d) + r_n ^ 2 < 0 := by
    have hEq : d ^ 2 * (1 - r_k / d) ^ 2 - (d ^ 2 - r_k ^ 2 + r_n ^ 2) * (1 - r_k / d) + r_n ^ 2 =
        (r_k / d) * (r_n ^ 2 - (d - r_k) ^ 2) := by field_simp [hd.ne']; ring
    rw [hEq]
    have hfac : r_n ^ 2 - (d - r_k) ^ 2 < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (div_pos hr_k hd) hfac
  rw [hq] at hneg
  have hlt := attParam_lt_repParam D A hcard k
  by_contra hge
  push Not at hge
  have h1 : 0 ≤ (1 - r_k / d) - repParam D A hcard k := by linarith
  have h2 : 0 < (1 - r_k / d) - attParam D A hcard k := by linarith
  have hprod : 0 ≤ d ^ 2 * ((1 - r_k / d) - attParam D A hcard k) *
      ((1 - r_k / d) - repParam D A hcard k) :=
    mul_nonneg (mul_nonneg (sq_nonneg d) h2.le) h1
  linarith

lemma repParam_lt_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : repParam D A hcard k < 1 := by
  set d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  set r_k := D.radius (activeIdx A hcard k)
  set r_n := D.radius (refIdx A hcard)
  have hd : 0 < d := center_dist_pos D A hcard k
  have hr_k : 0 < r_k := D.radius_pos (activeIdx A hcard k)
  have hr_n : 0 < r_n := D.radius_pos (refIdx A hcard)
  have hsep : r_k + r_n < d := by
    simpa [dist_eq_norm, r_k, r_n, d] using
      D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
  have hpos_rhs : 0 < d ^ 2 + r_k ^ 2 - r_n ^ 2 := by nlinarith
  have hlt : Real.sqrt (fixParamDiscr D A hcard k) < d ^ 2 + r_k ^ 2 - r_n ^ 2 := by
    rw [Real.sqrt_lt' hpos_rhs]
    have hdiff : (d ^ 2 + r_k ^ 2 - r_n ^ 2) ^ 2 - fixParamDiscr D A hcard k = 4 * d ^ 2 * r_k ^ 2 := by
      simp only [fixParamDiscr, d, r_k, r_n]; ring
    have h4 : 0 < 4 * d ^ 2 * r_k ^ 2 := by positivity
    linarith
  simp only [repParam]
  rw [div_lt_one (mul_pos two_pos (sq_pos_of_pos hd))]
  linarith

lemma repPt_mem_ball {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    repPt D A hcard k ∈ ball (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set d := ‖z_k - z_n‖
  have hd : 0 < d := center_dist_pos D A hcard k
  have hlt1 := repParam_lt_one D A hcard k
  have hgt := one_sub_ratio_lt_repParam D A hcard k
  rw [mem_ball, dist_eq_norm]
  have hsub : repPt D A hcard k - z_k = -((1 - repParam D A hcard k : ℝ) : ℂ) * (z_k - z_n) := by
    simp only [repPt, z_k, z_n, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have : (1 - repParam D A hcard k) * d < (r_k / d) * d :=
    mul_lt_mul_of_pos_right (by linarith) hd
  rwa [div_mul_cancel₀ _ hd.ne'] at this

lemma attPt_mem_ball_ref {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    attPt D A hcard k ∈ ball (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) := by
  set z_k := D.center (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set d := ‖z_k - z_n‖
  have hd : 0 < d := center_dist_pos D A hcard k
  have hpos := attParam_pos D A hcard k
  have hlt := attParam_lt_ratio D A hcard k
  rw [mem_ball, dist_eq_norm]
  have hsub : attPt D A hcard k - z_n = (attParam D A hcard k : ℂ) * (z_k - z_n) := by
    simp [attPt, z_k, z_n]
  rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le]
  have : attParam D A hcard k * d < (r_n / d) * d := mul_lt_mul_of_pos_right hlt hd
  rwa [div_mul_cancel₀ _ hd.ne'] at this

lemma circleInv_ref_repPt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) (repPt D A hcard k) =
      attPt D A hcard k := by
  set z_k := D.center (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set u := z_k - z_n
  set d := ‖u‖
  have hd : 0 < d := center_dist_pos D A hcard k
  have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp hd.ne'
  have hrep_pos : 0 < repParam D A hcard k :=
    lt_trans (attParam_pos D A hcard k) (attParam_lt_repParam D A hcard k)
  have hprod := attParam_mul_repParam D A hcard k
  have hu_conj : u * starRingEnd ℂ u = ((d ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj_ne : starRingEnd ℂ u ≠ 0 := by rwa [map_ne_zero]
  have hrep_ne : (repParam D A hcard k : ℂ) ≠ 0 := by exact_mod_cast hrep_pos.ne'
  change z_n + ((r_n ^ 2 : ℝ) : ℂ) / starRingEnd ℂ ((z_n + (repParam D A hcard k : ℂ) * u) - z_n) =
    z_n + (attParam D A hcard k : ℂ) * u
  rw [add_sub_cancel_left, map_mul, Complex.conj_ofReal]
  congr 1
  have hprod_c : (attParam D A hcard k : ℂ) * (repParam D A hcard k : ℂ) * ((d ^ 2 : ℝ) : ℂ) =
      ((r_n ^ 2 : ℝ) : ℂ) := by
    have : attParam D A hcard k * repParam D A hcard k * d ^ 2 = r_n ^ 2 := by
      rw [hprod, div_mul_cancel₀ _ (pow_ne_zero 2 hd.ne')]
    exact_mod_cast this
  rw [div_eq_iff (mul_ne_zero hrep_ne hconj_ne)]
  calc
    ((r_n ^ 2 : ℝ) : ℂ) = (attParam D A hcard k : ℂ) * (repParam D A hcard k : ℂ) * ((d ^ 2 : ℝ) : ℂ) :=
      hprod_c.symm
    _ = (attParam D A hcard k : ℂ) * (repParam D A hcard k : ℂ) * (u * starRingEnd ℂ u) := by
      rw [← hu_conj]
    _ = (attParam D A hcard k : ℂ) * u * ((repParam D A hcard k : ℂ) * starRingEnd ℂ u) := by ring

lemma circleInv_ref_attPt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) (attPt D A hcard k) =
      repPt D A hcard k := by
  have hrep_ne : repPt D A hcard k ≠ D.center (refIdx A hcard) := by
    intro h0
    have hsub : repPt D A hcard k - D.center (refIdx A hcard) = 0 := sub_eq_zero.mpr h0
    simp only [repPt, add_sub_cancel_left, mul_eq_zero] at hsub
    rcases hsub with h1 | h2
    · have : 0 < repParam D A hcard k :=
        lt_trans (attParam_pos D A hcard k) (attParam_lt_repParam D A hcard k)
      exact (by exact_mod_cast this.ne' : (repParam D A hcard k : ℂ) ≠ 0) h1
    · exact (norm_ne_zero_iff.mp (center_dist_pos D A hcard k).ne') h2
  rw [← circleInv_ref_repPt D A hcard k,
    circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hrep_ne]

/-- Exact real value of `(genSL2 k).denom` at `z_n + t (z_k - z_n)`. -/
lemma genSL2_denom_line {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (t : ℝ) :
    (genSL2 D A hcard k).denom
        (D.center (refIdx A hcard) +
          (t : ℂ) * (D.center (activeIdx A hcard k) - D.center (refIdx A hcard))) =
      (((‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2 * (t - 1) +
          D.radius (activeIdx A hcard k) ^ 2) /
          (D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k)) : ℝ) : ℂ) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set u := z_k - z_n
  rw [genSL2_denom_eq]
  have hsub : z_n + (t : ℂ) * u - z_k = ((t - 1 : ℝ) : ℂ) * u := by
    push_cast; simp only [u]; ring
  have hconj : starRingEnd ℂ u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hsub]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow,
    Complex.ofReal_sub, Complex.ofReal_one]
  congr 1
  calc
    starRingEnd ℂ u * (((t : ℂ) - 1) * u) + (r_k : ℂ) ^ 2
        = (starRingEnd ℂ u * u) * ((t : ℂ) - 1) + (r_k : ℂ) ^ 2 := by ring
    _ = (‖u‖ : ℂ) ^ 2 * ((t : ℂ) - 1) + (r_k : ℂ) ^ 2 := by rw [hconj]; push_cast; rfl

lemma genSL2_denom_attPt_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k).denom (attPt D A hcard k) =
      ((((D.radius (refIdx A hcard) ^ 2 + D.radius (activeIdx A hcard k) ^ 2 -
          ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2) -
          Real.sqrt (fixParamDiscr D A hcard k)) /
          (2 * D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k)) : ℝ) : ℂ) := by
  set d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  set r_k := D.radius (activeIdx A hcard k)
  set r_n := D.radius (refIdx A hcard)
  have hd : d ≠ 0 := (center_dist_pos D A hcard k).ne'
  rw [attPt, genSL2_denom_line]
  congr 1
  dsimp only [attParam]
  change (d ^ 2 * (((d ^ 2 - r_k ^ 2 + r_n ^ 2 - Real.sqrt (fixParamDiscr D A hcard k)) /
      (2 * d ^ 2)) - 1) + r_k ^ 2) / (r_n * r_k) =
    (r_n ^ 2 + r_k ^ 2 - d ^ 2 - Real.sqrt (fixParamDiscr D A hcard k)) / (2 * r_n * r_k)
  have hnum : d ^ 2 * ((d ^ 2 - r_k ^ 2 + r_n ^ 2 - Real.sqrt (fixParamDiscr D A hcard k)) /
      (2 * d ^ 2) - 1) + r_k ^ 2 =
      (r_n ^ 2 + r_k ^ 2 - d ^ 2 - Real.sqrt (fixParamDiscr D A hcard k)) / 2 := by
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_comm (2 : ℝ) (d ^ 2), mul_div_mul_left _ _ hd2]
    ring
  rw [hnum]
  ring

lemma genSL2_denom_repPt_eq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k).denom (repPt D A hcard k) =
      ((((D.radius (refIdx A hcard) ^ 2 + D.radius (activeIdx A hcard k) ^ 2 -
          ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2) +
          Real.sqrt (fixParamDiscr D A hcard k)) /
          (2 * D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k)) : ℝ) : ℂ) := by
  set d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  set r_k := D.radius (activeIdx A hcard k)
  set r_n := D.radius (refIdx A hcard)
  have hd : d ≠ 0 := (center_dist_pos D A hcard k).ne'
  rw [repPt, genSL2_denom_line]
  congr 1
  dsimp only [repParam]
  change (d ^ 2 * (((d ^ 2 - r_k ^ 2 + r_n ^ 2 + Real.sqrt (fixParamDiscr D A hcard k)) /
      (2 * d ^ 2)) - 1) + r_k ^ 2) / (r_n * r_k) =
    (r_n ^ 2 + r_k ^ 2 - d ^ 2 + Real.sqrt (fixParamDiscr D A hcard k)) / (2 * r_n * r_k)
  have hnum : d ^ 2 * ((d ^ 2 - r_k ^ 2 + r_n ^ 2 + Real.sqrt (fixParamDiscr D A hcard k)) /
      (2 * d ^ 2) - 1) + r_k ^ 2 =
      (r_n ^ 2 + r_k ^ 2 - d ^ 2 + Real.sqrt (fixParamDiscr D A hcard k)) / 2 := by
    have hd2 : d ^ 2 ≠ 0 := pow_ne_zero 2 hd
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_comm (2 : ℝ) (d ^ 2), mul_div_mul_left _ _ hd2]
    ring
  rw [hnum]
  ring

lemma genSL2_denom_attPt_lt_neg_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    ((D.radius (refIdx A hcard) ^ 2 + D.radius (activeIdx A hcard k) ^ 2 -
        ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2) -
        Real.sqrt (fixParamDiscr D A hcard k)) /
        (2 * D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k)) < -1 := by
  have htr := genSL2_trace_lt_neg_two D A hcard k
  have hr_n := D.radius_pos (refIdx A hcard)
  have hr_k := D.radius_pos (activeIdx A hcard k)
  have hsq : 0 < Real.sqrt (fixParamDiscr D A hcard k) :=
    Real.sqrt_pos.mpr (fixParamDiscr_pos D A hcard k)
  have hden : 0 < 2 * D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k) := by positivity
  rw [div_lt_iff₀ hden]
  rw [div_lt_iff₀ (mul_pos hr_n hr_k)] at htr
  linarith

lemma genSL2_denom_attPt_mul_repPt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    (((D.radius (refIdx A hcard) ^ 2 + D.radius (activeIdx A hcard k) ^ 2 -
        ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2) -
        Real.sqrt (fixParamDiscr D A hcard k)) /
        (2 * D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k))) *
    (((D.radius (refIdx A hcard) ^ 2 + D.radius (activeIdx A hcard k) ^ 2 -
        ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2) +
        Real.sqrt (fixParamDiscr D A hcard k)) /
        (2 * D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k))) = 1 := by
  set d := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  set r_k := D.radius (activeIdx A hcard k)
  set r_n := D.radius (refIdx A hcard)
  have hden : 2 * r_n * r_k ≠ 0 := by
    have := D.radius_pos (refIdx A hcard)
    have := D.radius_pos (activeIdx A hcard k)
    positivity
  have hsq : Real.sqrt (fixParamDiscr D A hcard k) ^ 2 = fixParamDiscr D A hcard k :=
    Real.sq_sqrt (fixParamDiscr_pos D A hcard k).le
  have hnum : ((r_n ^ 2 + r_k ^ 2 - d ^ 2) - Real.sqrt (fixParamDiscr D A hcard k)) *
      ((r_n ^ 2 + r_k ^ 2 - d ^ 2) + Real.sqrt (fixParamDiscr D A hcard k)) =
      (2 * r_n * r_k) ^ 2 := by
    calc
      ((r_n ^ 2 + r_k ^ 2 - d ^ 2) - Real.sqrt (fixParamDiscr D A hcard k)) *
          ((r_n ^ 2 + r_k ^ 2 - d ^ 2) + Real.sqrt (fixParamDiscr D A hcard k))
          = (r_n ^ 2 + r_k ^ 2 - d ^ 2) ^ 2 - Real.sqrt (fixParamDiscr D A hcard k) ^ 2 := by ring
      _ = (r_n ^ 2 + r_k ^ 2 - d ^ 2) ^ 2 - fixParamDiscr D A hcard k := by rw [hsq]
      _ = (2 * r_n * r_k) ^ 2 := by
          rw [fixParamDiscr_eq_trace_form]; dsimp only [d, r_k, r_n]; ring
  calc
    ((r_n ^ 2 + r_k ^ 2 - d ^ 2) - Real.sqrt (fixParamDiscr D A hcard k)) / (2 * r_n * r_k) *
        (((r_n ^ 2 + r_k ^ 2 - d ^ 2) + Real.sqrt (fixParamDiscr D A hcard k)) / (2 * r_n * r_k))
        = (((r_n ^ 2 + r_k ^ 2 - d ^ 2) - Real.sqrt (fixParamDiscr D A hcard k)) *
            ((r_n ^ 2 + r_k ^ 2 - d ^ 2) + Real.sqrt (fixParamDiscr D A hcard k))) /
            (2 * r_n * r_k) ^ 2 := by ring
    _ = (2 * r_n * r_k) ^ 2 / (2 * r_n * r_k) ^ 2 := by rw [hnum]
    _ = 1 := div_self (pow_ne_zero 2 hden)

lemma genSL2_denom_attPt_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k).denom (attPt D A hcard k) ≠ 0 := by
  rw [genSL2_denom_attPt_eq]
  exact_mod_cast (lt_trans (genSL2_denom_attPt_lt_neg_one D A hcard k) (by norm_num)).ne

lemma genSL2_denom_repPt_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k).denom (repPt D A hcard k) ≠ 0 := by
  rw [genSL2_denom_repPt_eq]
  have hprod := genSL2_denom_attPt_mul_repPt D A hcard k
  have hne : (((D.radius (refIdx A hcard) ^ 2 + D.radius (activeIdx A hcard k) ^ 2 -
      ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2) +
      Real.sqrt (fixParamDiscr D A hcard k)) /
      (2 * D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k))) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hprod
    exact zero_ne_one hprod
  exact_mod_cast hne

lemma norm_chi_genSL2_attPt_lt_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    ‖(genSL2 D A hcard k).chi (attPt D A hcard k)‖ < 1 := by
  change ‖((genSL2 D A hcard k).denom (attPt D A hcard k))⁻¹‖ < 1
  rw [genSL2_denom_attPt_eq, norm_inv, Complex.norm_real]
  have hlt := genSL2_denom_attPt_lt_neg_one D A hcard k
  have hnorm : 1 < ‖((D.radius (refIdx A hcard) ^ 2 + D.radius (activeIdx A hcard k) ^ 2 -
      ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2) -
      Real.sqrt (fixParamDiscr D A hcard k)) /
      (2 * D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k))‖ := by
    rw [Real.norm_of_nonpos (by linarith)]
    linarith
  exact inv_lt_one_of_one_lt₀ hnorm

lemma one_lt_norm_chi_genSL2_repPt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    1 < ‖(genSL2 D A hcard k).chi (repPt D A hcard k)‖ := by
  change 1 < ‖((genSL2 D A hcard k).denom (repPt D A hcard k))⁻¹‖
  rw [genSL2_denom_repPt_eq, norm_inv, Complex.norm_real]
  have hprod := genSL2_denom_attPt_mul_repPt D A hcard k
  have hlt := genSL2_denom_attPt_lt_neg_one D A hcard k
  set x := ((D.radius (refIdx A hcard) ^ 2 + D.radius (activeIdx A hcard k) ^ 2 -
      ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2) -
      Real.sqrt (fixParamDiscr D A hcard k)) /
      (2 * D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k))
  set y := ((D.radius (refIdx A hcard) ^ 2 + D.radius (activeIdx A hcard k) ^ 2 -
      ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2) +
      Real.sqrt (fixParamDiscr D A hcard k)) /
      (2 * D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k))
  have hy_eq : y = x⁻¹ := eq_inv_of_mul_eq_one_right hprod
  rw [hy_eq, norm_inv, inv_inv, Real.norm_of_nonpos (by linarith)]
  linarith

private lemma act_genSL2_of_quad_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) {t : ℝ}
    (ht : ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2 * t ^ 2 -
        (‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2 -
          D.radius (activeIdx A hcard k) ^ 2 + D.radius (refIdx A hcard) ^ 2) * t +
        D.radius (refIdx A hcard) ^ 2 = 0)
    (hden : (genSL2 D A hcard k).denom
        (D.center (refIdx A hcard) +
          (t : ℂ) * (D.center (activeIdx A hcard k) - D.center (refIdx A hcard))) ≠ 0) :
    (genSL2 D A hcard k).act
        (D.center (refIdx A hcard) +
          (t : ℂ) * (D.center (activeIdx A hcard k) - D.center (refIdx A hcard))) =
      D.center (refIdx A hcard) +
        (t : ℂ) * (D.center (activeIdx A hcard k) - D.center (refIdx A hcard)) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set u := z_k - z_n
  set z := z_n + (t : ℂ) * u
  set C0 := starRingEnd ℂ u
  set sc := ((r_n * r_k : ℝ) : ℂ)
  have hsc : sc ≠ 0 := by
    change ((r_n * r_k : ℝ) : ℂ) ≠ 0
    exact_mod_cast (mul_pos (D.radius_pos (refIdx A hcard))
      (D.radius_pos (activeIdx A hcard k))).ne'
  have hu_conj : C0 * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hrel : t * (‖u‖ ^ 2 * (t - 1) + r_k ^ 2) = r_n ^ 2 * (t - 1) := by linarith
  have hrel_c : (t : ℂ) * (((‖u‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) - 1) + ((r_k ^ 2 : ℝ) : ℂ)) =
      ((r_n ^ 2 : ℝ) : ℂ) * ((t : ℂ) - 1) := by
    exact_mod_cast hrel
  have hnum_eq : (genSL2 D A hcard k).a * z + (genSL2 D A hcard k).b =
      z * (genSL2 D A hcard k).denom z := by
    rw [genSL2_denom_eq]
    have hzk_sub : z - z_k = ((t : ℂ) - 1) * u := by
      simp only [z, u]; ring
    have hden_simp : C0 * (z - z_k) + ((r_k ^ 2 : ℝ) : ℂ) =
        ((‖u‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) - 1) + ((r_k ^ 2 : ℝ) : ℂ) := by
      rw [hzk_sub]
      calc
        C0 * (((t : ℂ) - 1) * u) + ((r_k ^ 2 : ℝ) : ℂ)
            = (C0 * u) * ((t : ℂ) - 1) + ((r_k ^ 2 : ℝ) : ℂ) := by ring
        _ = ((‖u‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) - 1) + ((r_k ^ 2 : ℝ) : ℂ) := by rw [hu_conj]
    simp only [genSL2]
    change (z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ)) / sc * z +
        (z_n * ((r_k ^ 2 : ℝ) : ℂ) - z_k * (z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ))) / sc =
      z * ((C0 * (z - z_k) + ((r_k ^ 2 : ℝ) : ℂ)) / sc)
    rw [hden_simp]
    have hmul_lhs : (z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ)) / sc * z +
        (z_n * ((r_k ^ 2 : ℝ) : ℂ) - z_k * (z_n * C0 + ((r_n ^ 2 : ℝ) : ℂ))) / sc =
        (z_n * (C0 * (z - z_k) + ((r_k ^ 2 : ℝ) : ℂ)) + ((r_n ^ 2 : ℝ) : ℂ) * (z - z_k)) / sc := by
      ring
    rw [hmul_lhs, mul_div_assoc', hden_simp, hzk_sub]
    congr 1
    calc
      z_n * (((‖u‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) - 1) + ((r_k ^ 2 : ℝ) : ℂ)) +
          ((r_n ^ 2 : ℝ) : ℂ) * (((t : ℂ) - 1) * u)
          = z_n * (((‖u‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) - 1) + ((r_k ^ 2 : ℝ) : ℂ)) +
              (((r_n ^ 2 : ℝ) : ℂ) * ((t : ℂ) - 1)) * u := by ring
      _ = z_n * (((‖u‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) - 1) + ((r_k ^ 2 : ℝ) : ℂ)) +
              ((t : ℂ) * (((‖u‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) - 1) + ((r_k ^ 2 : ℝ) : ℂ))) * u := by
            rw [← hrel_c]
      _ = z * (((‖u‖ ^ 2 : ℝ) : ℂ) * ((t : ℂ) - 1) + ((r_k ^ 2 : ℝ) : ℂ)) := by
            simp only [z]; ring
  change ((genSL2 D A hcard k).a * z + (genSL2 D A hcard k).b) /
      (genSL2 D A hcard k).denom z = z
  rw [hnum_eq, mul_div_cancel_right₀ _ hden]

lemma act_genSL2_attPt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k).act (attPt D A hcard k) = attPt D A hcard k := by
  refine act_genSL2_of_quad_zero D A hcard k ?_ (genSL2_denom_attPt_ne_zero D A hcard k)
  rw [fixParam_quad]
  ring

lemma act_genSL2_repPt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k).act (repPt D A hcard k) = repPt D A hcard k := by
  refine act_genSL2_of_quad_zero D A hcard k ?_ (genSL2_denom_repPt_ne_zero D A hcard k)
  rw [fixParam_quad]
  ring

lemma act_genSL2_inv_attPt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k)⁻¹.act (attPt D A hcard k) = attPt D A hcard k := by
  have h := MobiusSL2.act_inv (genSL2 D A hcard k) (genSL2_denom_attPt_ne_zero D A hcard k)
  rwa [act_genSL2_attPt] at h

lemma act_genSL2_inv_repPt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k)⁻¹.act (repPt D A hcard k) = repPt D A hcard k := by
  have h := MobiusSL2.act_inv (genSL2 D A hcard k) (genSL2_denom_repPt_ne_zero D A hcard k)
  rwa [act_genSL2_repPt] at h

lemma genSL2_inv_denom_attPt_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k)⁻¹.denom (attPt D A hcard k) ≠ 0 := by
  have h := MobiusSL2.denom_inv_act_ne_zero (genSL2 D A hcard k)
    (genSL2_denom_attPt_ne_zero D A hcard k)
  rwa [act_genSL2_attPt] at h

lemma genSL2_inv_denom_repPt_ne_zero {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    (genSL2 D A hcard k)⁻¹.denom (repPt D A hcard k) ≠ 0 := by
  have h := MobiusSL2.denom_inv_act_ne_zero (genSL2 D A hcard k)
    (genSL2_denom_repPt_ne_zero D A hcard k)
  rwa [act_genSL2_repPt] at h

lemma repPt_ne_attPt {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    repPt D A hcard k ≠ attPt D A hcard k := by
  intro hEq
  have hsub : repPt D A hcard k - attPt D A hcard k = 0 := sub_eq_zero.mpr hEq
  have hfac : repPt D A hcard k - attPt D A hcard k =
      ((repParam D A hcard k - attParam D A hcard k : ℝ) : ℂ) *
        (D.center (activeIdx A hcard k) - D.center (refIdx A hcard)) := by
    simp only [repPt, attPt, Complex.ofReal_sub]; ring
  rw [hfac, mul_eq_zero] at hsub
  rcases hsub with h1 | h2
  · have hlt := attParam_lt_repParam D A hcard k
    exact (by exact_mod_cast (sub_pos.mpr hlt).ne' :
      ((repParam D A hcard k - attParam D A hcard k : ℝ) : ℂ) ≠ 0) h1
  · exact (norm_ne_zero_iff.mp (center_dist_pos D A hcard k).ne') h2

/-!
## Part 3: Reduced Words `SWord`, Schottky Disks, Separation, Ping-Pong, and Geometric Contraction
-/

/-- Signed generators of the free Schottky group of rank `g`: `true` is `θ_k`, `false` is `θ_k⁻¹`. -/
abbrev SignedGen (g : ℕ) := Fin g × Bool

namespace SignedGen

/-- Formal inverse of a signed generator: `(k, b)⁻¹ = (k, !b)`. -/
def inv {g : ℕ} (s : SignedGen g) : SignedGen g := (s.1, !s.2)

@[simp] lemma inv_inv {g : ℕ} (s : SignedGen g) : s.inv.inv = s := by
  rcases s with ⟨k, b⟩
  simp [inv]

lemma inv_ne_self {g : ℕ} (s : SignedGen g) : s.inv ≠ s := by
  rcases s with ⟨k, b⟩
  cases b <;> simp [inv]

lemma inv_injective {g : ℕ} : Function.Injective (@SignedGen.inv g) :=
  Function.LeftInverse.injective inv_inv

lemma eq_inv_iff {g : ℕ} {s t : SignedGen g} : s = t.inv ↔ s.inv = t := by
  constructor <;> intro h
  · rw [h, inv_inv]
  · rw [← h, inv_inv]

end SignedGen

/-- A list of signed generators is freely reduced if no two adjacent entries are mutual inverses. -/
def IsReduced {g : ℕ} : List (SignedGen g) → Prop
  | [] => True
  | [_] => True
  | s₁ :: s₂ :: rest => s₁ ≠ s₂.inv ∧ IsReduced (s₂ :: rest)

instance instDecidableIsReduced {g : ℕ} : ∀ l : List (SignedGen g), Decidable (IsReduced l)
  | [] => isTrue trivial
  | [_] => isTrue trivial
  | s₁ :: s₂ :: rest =>
      letI := instDecidableIsReduced (s₂ :: rest)
      inferInstanceAs (Decidable (s₁ ≠ s₂.inv ∧ IsReduced (s₂ :: rest)))

lemma isReduced_tail {g : ℕ} {s : SignedGen g} {l : List (SignedGen g)}
    (h : IsReduced (s :: l)) : IsReduced l := by
  cases l with
  | nil => trivial
  | cons t rest => exact h.2

/-- Prepend a signed generator to a reduced list, cancelling if it is the inverse of the head. -/
def reduceCons {g : ℕ} (s : SignedGen g) : List (SignedGen g) → List (SignedGen g)
  | [] => [s]
  | t :: rest => if s = t.inv then rest else s :: t :: rest

lemma isReduced_reduceCons {g : ℕ} (s : SignedGen g) {l : List (SignedGen g)}
    (hl : IsReduced l) : IsReduced (reduceCons s l) := by
  cases l with
  | nil => trivial
  | cons t rest =>
    simp only [reduceCons]
    split_ifs with h
    · exact isReduced_tail hl
    · exact ⟨h, hl⟩

lemma reduceCons_inv_self {g : ℕ} (s : SignedGen g) {l : List (SignedGen g)}
    (hl : IsReduced l) : reduceCons s.inv (reduceCons s l) = l := by
  cases l with
  | nil =>
    simp [reduceCons]
  | cons t rest =>
    simp only [reduceCons]
    split_ifs with h
    · subst h
      rw [SignedGen.inv_inv]
      cases rest with
      | nil => simp
      | cons u ws => simp [hl.1]
    · simp

/-- Reduced concatenation of two lists of signed generators. -/
def reduceAppend {g : ℕ} : List (SignedGen g) → List (SignedGen g) → List (SignedGen g)
  | [], l₂ => l₂
  | s :: l₁, l₂ => reduceCons s (reduceAppend l₁ l₂)

lemma isReduced_reduceAppend {g : ℕ} (l₁ : List (SignedGen g)) {l₂ : List (SignedGen g)}
    (h₂ : IsReduced l₂) : IsReduced (reduceAppend l₁ l₂) := by
  induction l₁ with
  | nil => exact h₂
  | cons s rest ih => exact isReduced_reduceCons s ih

lemma reduceAppend_nil_right {g : ℕ} {l : List (SignedGen g)} (hl : IsReduced l) :
    reduceAppend l [] = l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    cases rest with
    | nil => rfl
    | cons t ws =>
      change reduceCons s (reduceAppend (t :: ws) []) = s :: t :: ws
      rw [ih hl.2]
      simp [reduceCons, hl.1]

lemma reduceAppend_reduceCons {g : ℕ} (s : SignedGen g) {l₂ l₃ : List (SignedGen g)}
    (h₂ : IsReduced l₂) (h₃ : IsReduced l₃) :
    reduceAppend (reduceCons s l₂) l₃ = reduceCons s (reduceAppend l₂ l₃) := by
  cases l₂ with
  | nil => rfl
  | cons t rest =>
    simp only [reduceCons]
    split_ifs with h
    · subst h
      simp only [reduceAppend]
      exact (reduceCons_inv_self t (isReduced_reduceAppend rest h₃)).symm
    · rfl

lemma reduceAppend_assoc {g : ℕ} (l₁ : List (SignedGen g)) {l₂ l₃ : List (SignedGen g)}
    (h₂ : IsReduced l₂) (h₃ : IsReduced l₃) :
    reduceAppend (reduceAppend l₁ l₂) l₃ = reduceAppend l₁ (reduceAppend l₂ l₃) := by
  induction l₁ with
  | nil => rfl
  | cons s rest ih =>
    simp only [reduceAppend]
    rw [reduceAppend_reduceCons s (isReduced_reduceAppend rest h₂) h₃, ih]

/-- Formal inverse of a list of signed generators. -/
def invList {g : ℕ} (l : List (SignedGen g)) : List (SignedGen g) :=
  (l.map SignedGen.inv).reverse

lemma isReduced_append_singleton {g : ℕ} {l : List (SignedGen g)} {s : SignedGen g}
    (hl : IsReduced l) (hlast : ∀ t, l.getLast? = some t → t ≠ s.inv) :
    IsReduced (l ++ [s]) := by
  induction l with
  | nil => trivial
  | cons a rest ih =>
    cases rest with
    | nil =>
      refine ⟨hlast a rfl, trivial⟩
    | cons b ws =>
      refine ⟨hl.1, ih hl.2 ?_⟩
      intro t ht
      exact hlast t (by simpa using ht)

lemma isReduced_invList {g : ℕ} {l : List (SignedGen g)} (hl : IsReduced l) :
    IsReduced (invList l) := by
  induction l with
  | nil => trivial
  | cons s rest ih =>
    simp only [invList, List.map_cons, List.reverse_cons]
    refine isReduced_append_singleton (ih (isReduced_tail hl)) ?_
    intro t ht
    cases rest with
    | nil => simp at ht
    | cons u ws =>
      simp only [List.map_cons, List.reverse_cons, List.getLast?_append_of_ne_nil _
        (List.cons_ne_nil _ _), List.getLast?_singleton, Option.some.injEq] at ht
      subst ht
      rw [SignedGen.inv_inv]
      intro hEq
      exact hl.1 hEq.symm

lemma reduceAppend_append {g : ℕ} (l₁ l₂ l₃ : List (SignedGen g)) :
    reduceAppend (l₁ ++ l₂) l₃ = reduceAppend l₁ (reduceAppend l₂ l₃) := by
  induction l₁ with
  | nil => rfl
  | cons s rest ih => simp only [List.cons_append, reduceAppend, ih]

lemma reduceAppend_invList_self {g : ℕ} {l : List (SignedGen g)} (hl : IsReduced l) :
    reduceAppend (invList l) l = [] := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [invList, List.map_cons, List.reverse_cons]
    rw [reduceAppend_append]
    simp only [reduceAppend, reduceCons, ↓reduceIte]
    exact ih (isReduced_tail hl)

lemma isReduced_map_inv {g : ℕ} {l : List (SignedGen g)} (hl : IsReduced l) :
    IsReduced (l.map SignedGen.inv) := by
  induction l with
  | nil => trivial
  | cons s rest ih =>
    cases rest with
    | nil => trivial
    | cons t ws =>
      refine ⟨?_, ih hl.2⟩
      rw [SignedGen.inv_inv]
      exact fun h => hl.1 (SignedGen.eq_inv_iff.mpr h)

/-- Free reduced words in `g` generators (`SWord g`). -/
abbrev SWord (g : ℕ) := { l : List (SignedGen g) // IsReduced l }

namespace SWord

def one (g : ℕ) : SWord g := ⟨[], trivial⟩

def mul {g : ℕ} (w₁ w₂ : SWord g) : SWord g :=
  ⟨reduceAppend w₁.1 w₂.1, isReduced_reduceAppend w₁.1 w₂.2⟩

def inv {g : ℕ} (w : SWord g) : SWord g :=
  ⟨invList w.1, isReduced_invList w.2⟩

def length {g : ℕ} (w : SWord g) : ℕ := w.1.length

/-- Single-letter reduced word. -/
def ofGen {g : ℕ} (s : SignedGen g) : SWord g := ⟨[s], trivial⟩

/-- Sign-flipping automorphism `(k, b) ↦ (k, !b)` induced by conjugation with `σ_ref`. -/
def conjWord {g : ℕ} (w : SWord g) : SWord g :=
  ⟨w.1.map SignedGen.inv, isReduced_map_inv w.2⟩

private lemma mul_assoc_aux {g : ℕ} (w₁ w₂ w₃ : SWord g) :
    mul (mul w₁ w₂) w₃ = mul w₁ (mul w₂ w₃) :=
  Subtype.ext (reduceAppend_assoc w₁.1 w₂.2 w₃.2)

private lemma one_mul_aux {g : ℕ} (w : SWord g) : mul (one g) w = w := rfl

private lemma mul_one_aux {g : ℕ} (w : SWord g) : mul w (one g) = w :=
  Subtype.ext (reduceAppend_nil_right w.2)

private lemma inv_mul_cancel_aux {g : ℕ} (w : SWord g) : mul (inv w) w = one g :=
  Subtype.ext (reduceAppend_invList_self w.2)

instance {g : ℕ} : Group (SWord g) where
  mul := SWord.mul
  one := SWord.one g
  inv := SWord.inv
  mul_assoc := mul_assoc_aux
  one_mul := one_mul_aux
  mul_one := mul_one_aux
  inv_mul_cancel := inv_mul_cancel_aux

@[simp] lemma one_val {g : ℕ} : (1 : SWord g).1 = [] := rfl
@[simp] lemma mul_val {g : ℕ} (w₁ w₂ : SWord g) : (w₁ * w₂).1 = reduceAppend w₁.1 w₂.1 := rfl
@[simp] lemma inv_val {g : ℕ} (w : SWord g) : w⁻¹.1 = invList w.1 := rfl
@[simp] lemma ofGen_val {g : ℕ} (s : SignedGen g) : (ofGen s).1 = [s] := rfl
@[simp] lemma length_one {g : ℕ} : (1 : SWord g).length = 0 := rfl
@[simp] lemma length_ofGen {g : ℕ} (s : SignedGen g) : (ofGen s).length = 1 := rfl
@[simp] lemma ofGen_inv {g : ℕ} (s : SignedGen g) : (ofGen s)⁻¹ = ofGen s.inv := by
  apply Subtype.ext; simp [invList]

lemma eq_one_iff_val_nil {g : ℕ} (w : SWord g) : w = 1 ↔ w.1 = [] := by
  constructor
  · intro h; rw [h]; rfl
  · intro h; exact Subtype.ext h

lemma conjWord_conjWord {g : ℕ} (w : SWord g) : w.conjWord.conjWord = w := by
  apply Subtype.ext
  simp [conjWord, List.map_map, Function.comp_def]

lemma conjWord_one {g : ℕ} : (1 : SWord g).conjWord = 1 := by
  apply Subtype.ext; rfl

lemma conjWord_ofGen {g : ℕ} (s : SignedGen g) : (ofGen s).conjWord = ofGen s.inv := by
  apply Subtype.ext; rfl

lemma conjWord_reduceCons {g : ℕ} (s : SignedGen g) (l : List (SignedGen g)) :
    (reduceCons s l).map SignedGen.inv = reduceCons s.inv (l.map SignedGen.inv) := by
  cases l with
  | nil => rfl
  | cons t rest =>
    simp only [List.map_cons, reduceCons]
    by_cases h : s = t.inv
    · subst h; simp
    · have h' : s.inv ≠ t := fun he => h (SignedGen.eq_inv_iff.mpr he)
      simp [h, h']

lemma conjWord_mul {g : ℕ} (w₁ w₂ : SWord g) :
    (w₁ * w₂).conjWord = w₁.conjWord * w₂.conjWord := by
  apply Subtype.ext
  change (reduceAppend w₁.1 w₂.1).map SignedGen.inv =
    reduceAppend (w₁.1.map SignedGen.inv) (w₂.1.map SignedGen.inv)
  induction w₁.1 with
  | nil => rfl
  | cons s rest ih =>
    simp only [reduceAppend, List.map_cons, conjWord_reduceCons, ih]

lemma conjWord_getLast? {g : ℕ} (w : SWord g) :
    w.conjWord.1.getLast? = w.1.getLast?.map SignedGen.inv := by
  simp [conjWord, List.getLast?_map]

/-- Prepending a single letter when it does not cancel with the head. -/
lemma ofGen_mul_val_of_ne {g : ℕ} (s : SignedGen g) (w : SWord g)
    (hne : ∀ t, w.1.head? = some t → s ≠ t.inv) :
    (ofGen s * w).1 = s :: w.1 := by
  cases h : w.1 with
  | nil => simp [mul_val, ofGen_val, reduceAppend, reduceCons, h]
  | cons t rest =>
    have hst : s ≠ t.inv := hne t (by simp [h])
    simp [mul_val, ofGen_val, reduceAppend, reduceCons, h, hst]

/-- Allowed left-extending letters for a reduced word `w`. -/
def allowedNext {g : ℕ} (w : SWord g) : Finset (SignedGen g) :=
  match w.1.head? with
  | none => Finset.univ
  | some t => Finset.univ.erase t.inv

/-- One-step extension of a reduced word by all non-cancelling left letters. -/
def nextWords {g : ℕ} (w : SWord g) : Finset (SWord g) :=
  (allowedNext w).image (fun s => ofGen s * w)

/-- The finite set of all reduced words of exact length `m`. -/
def wordsOfLength (g : ℕ) : ℕ → Finset (SWord g)
  | 0 => {1}
  | m + 1 => (wordsOfLength g m).biUnion nextWords

lemma mem_wordsOfLength_iff {g : ℕ} (m : ℕ) (w : SWord g) :
    w ∈ wordsOfLength g m ↔ w.length = m := by
  induction m generalizing w with
  | zero =>
    simp only [wordsOfLength, Finset.mem_singleton, length, List.length_eq_zero_iff,
      eq_one_iff_val_nil]
  | succ m ih =>
    simp only [wordsOfLength, Finset.mem_biUnion, nextWords, Finset.mem_image]
    constructor
    · rintro ⟨u, hu, s, hs, rfl⟩
      have hulen : u.length = m := (ih u).mp hu
      have hne : ∀ t, u.1.head? = some t → s ≠ t.inv := by
        intro t ht
        simp only [allowedNext, ht, Finset.mem_erase, Finset.mem_univ, and_true] at hs
        exact hs
      rw [length, ofGen_mul_val_of_ne s u hne, List.length_cons]
      exact congrArg Nat.succ hulen
    · intro hlen
      cases hw : w.1 with
      | nil => simp [length, hw] at hlen
      | cons s rest =>
        have hred_rest : IsReduced rest := isReduced_tail (hw ▸ w.2)
        let u : SWord g := ⟨rest, hred_rest⟩
        refine ⟨u, (ih u).mpr ?_, s, ?_, ?_⟩
        · simp only [length, hw, List.length_cons] at hlen
          simp only [u, length]
          omega
        · cases hrest : rest with
          | nil => simp [allowedNext, u, hrest]
          | cons t ws =>
            have hred_w : IsReduced (s :: t :: ws) := by
              have h2 := w.2
              rw [hw, hrest] at h2
              exact h2
            simp [allowedNext, u, hrest, hred_w.1]
        · apply Subtype.ext
          rw [ofGen_mul_val_of_ne s u]
          · exact hw.symm
          · intro t ht
            cases hrest : rest with
            | nil => simp [u, hrest] at ht
            | cons t' ws =>
              simp [u, hrest] at ht
              subst ht
              have h2 := w.2
              rw [hw, hrest] at h2
              exact h2.1

lemma card_nextWords_one {g : ℕ} : (nextWords (1 : SWord g)).card ≤ 2 * g := by
  refine (Finset.card_image_le).trans ?_
  have h1 : allowedNext (1 : SWord g) = Finset.univ := rfl
  rw [h1, Finset.card_univ]
  simp [SignedGen, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

lemma card_nextWords_of_ne_one {g : ℕ} {w : SWord g} (hw : w ≠ 1) :
    (nextWords w).card ≤ 2 * g - 1 := by
  cases h : w.1 with
  | nil => exact absurd ((eq_one_iff_val_nil w).mpr h) hw
  | cons t rest =>
    refine (Finset.card_image_le).trans ?_
    have h1 : allowedNext w = Finset.univ.erase t.inv := by simp [allowedNext, h]
    rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    simp [SignedGen, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

lemma card_wordsOfLength_succ_le {g : ℕ} (m : ℕ) :
    (wordsOfLength g (m + 1)).card ≤ 2 * g * (2 * g - 1) ^ m := by
  induction m with
  | zero =>
    simp only [wordsOfLength, Finset.singleton_biUnion, pow_zero, mul_one]
    exact card_nextWords_one
  | succ m ih =>
    calc
      (wordsOfLength g (m + 2)).card
          = ((wordsOfLength g (m + 1)).biUnion nextWords).card := rfl
      _ ≤ ∑ w ∈ wordsOfLength g (m + 1), (nextWords w).card := Finset.card_biUnion_le
      _ ≤ ∑ _w ∈ wordsOfLength g (m + 1), (2 * g - 1) := by
          refine Finset.sum_le_sum fun w hw => card_nextWords_of_ne_one ?_
          intro h1
          have hlen := (mem_wordsOfLength_iff (m + 1) w).mp hw
          rw [h1, length_one] at hlen
          omega
      _ = (wordsOfLength g (m + 1)).card * (2 * g - 1) := by simp
      _ ≤ (2 * g * (2 * g - 1) ^ m) * (2 * g - 1) := Nat.mul_le_mul_right _ ih
      _ = 2 * g * (2 * g - 1) ^ (m + 1) := by ring

/-- Summability criterion on `SWord g` from a geometric decay bound in word length. -/
lemma summable_of_geom_bound {g : ℕ} {f : SWord g → ℝ} {C q : ℝ}
    (hC : 0 ≤ C) (hq0 : 0 ≤ q) (hq1 : ((2 * g - 1 : ℕ) : ℝ) * q < 1)
    (hf_nonneg : ∀ w, 0 ≤ f w) (hf_le : ∀ w, f w ≤ C * q ^ w.length) :
    Summable f := by
  set r : ℝ := ((2 * g - 1 : ℕ) : ℝ) * q
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := hq1
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  refine summable_of_sum_le (c := C + (2 * (g : ℝ) * C * q) / (1 - r)) hf_nonneg fun s => ?_
  let N : ℕ := s.sup SWord.length
  let U : Finset (SWord g) := (Finset.range (N + 1)).biUnion (wordsOfLength g)
  have hsU : s ⊆ U := by
    intro w hw
    simp only [U, Finset.mem_biUnion, Finset.mem_range]
    refine ⟨w.length, Nat.lt_succ_of_le (Finset.le_sup (f := SWord.length) hw),
      (mem_wordsOfLength_iff w.length w).mpr rfl⟩
  have hstep1 : ∑ w ∈ s, f w ≤ ∑ m ∈ Finset.range (N + 1), ∑ w ∈ wordsOfLength g m, f w := by
    calc
      ∑ w ∈ s, f w ≤ ∑ w ∈ U, f w := Finset.sum_le_sum_of_subset_of_nonneg hsU fun _ _ _ => hf_nonneg _
      _ = ∑ m ∈ Finset.range (N + 1), ∑ w ∈ wordsOfLength g m, f w := by
        refine Finset.sum_biUnion ?_
        intro m₁ _ m₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro w hw₁ hw₂
        exact hne (((mem_wordsOfLength_iff m₁ w).mp hw₁).symm.trans
          ((mem_wordsOfLength_iff m₂ w).mp hw₂))
  have hstep2 : ∑ m ∈ Finset.range (N + 1), ∑ w ∈ wordsOfLength g m, f w ≤
      C + ∑ k ∈ Finset.range N, (2 * (g : ℝ) * C * q) * r ^ k := by
    rw [Finset.sum_range_succ']
    have h0 : ∑ w ∈ wordsOfLength g 0, f w ≤ C := by
      simp only [wordsOfLength, Finset.sum_singleton]
      simpa [length_one] using hf_le 1
    have hrest : ∑ k ∈ Finset.range N, ∑ w ∈ wordsOfLength g (k + 1), f w ≤
        ∑ k ∈ Finset.range N, (2 * (g : ℝ) * C * q) * r ^ k := by
      refine Finset.sum_le_sum fun k _ => ?_
      calc
        ∑ w ∈ wordsOfLength g (k + 1), f w
            ≤ ∑ _w ∈ wordsOfLength g (k + 1), C * q ^ (k + 1) := by
              refine Finset.sum_le_sum fun w hw => ?_
              rw [← (mem_wordsOfLength_iff (k + 1) w).mp hw]
              exact hf_le w
        _ = ((wordsOfLength g (k + 1)).card : ℝ) * (C * q ^ (k + 1)) := by simp
        _ ≤ ((2 * g * (2 * g - 1) ^ k : ℕ) : ℝ) * (C * q ^ (k + 1)) := by
              refine mul_le_mul_of_nonneg_right ?_ (by positivity)
              exact_mod_cast card_wordsOfLength_succ_le k
        _ = (2 * (g : ℝ) * C * q) * r ^ k := by
              push_cast [r]
              rw [mul_pow, pow_succ]
              ring
    linarith
  have hgeom : ∑ k ∈ Finset.range N, (2 * (g : ℝ) * C * q) * r ^ k ≤
      (2 * (g : ℝ) * C * q) / (1 - r) := by
    rw [← Finset.mul_sum, geom_sum_eq hr1.ne]
    have hle1 : (r ^ N - 1) / (r - 1) ≤ 1 / (1 - r) := by
      rw [show (r ^ N - 1) / (r - 1) = (1 - r ^ N) / (1 - r) by
        rw [← neg_div_neg_eq]; congr 1 <;> ring]
      exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr0 N]) h1r.le
    calc
      (2 * (g : ℝ) * C * q) * ((r ^ N - 1) / (r - 1))
          ≤ (2 * (g : ℝ) * C * q) * (1 / (1 - r)) :=
            mul_le_mul_of_nonneg_left hle1 (by positivity)
      _ = (2 * (g : ℝ) * C * q) / (1 - r) := by ring
  linarith

end SWord

/-- Evaluation of a single signed generator in `SL₂(ℂ)`. -/
def evalGen {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (s : SignedGen (A.card - 1)) : MobiusSL2 :=
  if s.2 then genSL2 D A hcard s.1 else (genSL2 D A hcard s.1)⁻¹

lemma evalGen_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (s : SignedGen (A.card - 1)) :
    evalGen D A hcard s.inv = (evalGen D A hcard s)⁻¹ := by
  rcases s with ⟨k, b⟩
  cases b <;> simp [evalGen, SignedGen.inv]

/-- Evaluation of a list of signed generators in `SL₂(ℂ)`. -/
def evalList {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    List (SignedGen (A.card - 1)) → MobiusSL2
  | [] => 1
  | s :: rest => evalGen D A hcard s * evalList D A hcard rest

lemma evalList_reduceCons {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (s : SignedGen (A.card - 1)) (l : List (SignedGen (A.card - 1))) :
    evalList D A hcard (reduceCons s l) = evalGen D A hcard s * evalList D A hcard l := by
  cases l with
  | nil => simp [reduceCons, evalList]
  | cons t rest =>
    simp only [reduceCons]
    split_ifs with h
    · subst h
      rw [evalGen_inv, evalList, ← mul_assoc, inv_mul_cancel, one_mul]
    · rfl

lemma evalList_reduceAppend {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (l₁ l₂ : List (SignedGen (A.card - 1))) :
    evalList D A hcard (reduceAppend l₁ l₂) =
      evalList D A hcard l₁ * evalList D A hcard l₂ := by
  induction l₁ with
  | nil => simp [reduceAppend, evalList]
  | cons s rest ih =>
    simp only [reduceAppend, evalList, evalList_reduceCons, ih, mul_assoc]

/-- Group homomorphism `evalSL2 : SWord g → SL₂(ℂ)` evaluating a reduced Schottky word. -/
def evalSL2 {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (w : SWord (A.card - 1)) : MobiusSL2 :=
  evalList D A hcard w.1

@[simp] lemma evalSL2_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    evalSL2 D A hcard 1 = 1 := rfl

@[simp] lemma evalSL2_ofGen {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (s : SignedGen (A.card - 1)) :
    evalSL2 D A hcard (SWord.ofGen s) = evalGen D A hcard s := by
  simp [evalSL2, evalList]

lemma evalSL2_mul {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (w₁ w₂ : SWord (A.card - 1)) :
    evalSL2 D A hcard (w₁ * w₂) = evalSL2 D A hcard w₁ * evalSL2 D A hcard w₂ :=
  evalList_reduceAppend D A hcard w₁.1 w₂.1

lemma evalSL2_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (w : SWord (A.card - 1)) :
    evalSL2 D A hcard w⁻¹ = (evalSL2 D A hcard w)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← evalSL2_mul, inv_mul_cancel, evalSL2_one]

/-! ### The `2g` Schottky Disks and Exact Circle-Inversion Images `D'_k = σ_ref(D_k)` -/

/-- Center `z'_k` of the reflected disk `D'_k = σ_ref(D_k) ⊂ D_ref`. -/
def refImageCenter {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : ℂ :=
  let z_k := D.center (activeIdx A hcard k)
  let r_k := D.radius (activeIdx A hcard k)
  let z_n := D.center (refIdx A hcard)
  let r_n := D.radius (refIdx A hcard)
  let d := ‖z_k - z_n‖
  z_n + ((r_n ^ 2 / (d ^ 2 - r_k ^ 2) : ℝ) : ℂ) * (z_k - z_n)

/-- Radius `r'_k` of the reflected disk `D'_k = σ_ref(D_k) ⊂ D_ref`. -/
def refImageRadius {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : ℝ :=
  let z_k := D.center (activeIdx A hcard k)
  let r_k := D.radius (activeIdx A hcard k)
  let z_n := D.center (refIdx A hcard)
  let r_n := D.radius (refIdx A hcard)
  let d := ‖z_k - z_n‖
  r_n ^ 2 * r_k / (d ^ 2 - r_k ^ 2)

lemma center_dist_sq_sub_radius_sq_pos {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    0 < ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2 -
      D.radius (activeIdx A hcard k) ^ 2 := by
  have hsep := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
  rw [dist_eq_norm] at hsep
  have hrk := D.radius_pos (activeIdx A hcard k)
  have hrn := D.radius_pos (refIdx A hcard)
  nlinarith

lemma refImageRadius_pos {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) : 0 < refImageRadius D A hcard k := by
  simp only [refImageRadius]
  exact div_pos (mul_pos (sq_pos_of_pos (D.radius_pos _)) (D.radius_pos _))
    (center_dist_sq_sub_radius_sq_pos D A hcard k)

/-- Exact algebraic identity relating `‖σ_ref z - z'_k‖² - (r'_k)²` to `‖z - z_k‖² - r_k²`. -/
lemma norm_circleInv_sub_refImageCenter_sq {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) {z : ℂ} (hz : z ≠ D.center (refIdx A hcard)) :
    ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z -
        refImageCenter D A hcard k‖ ^ 2 - refImageRadius D A hcard k ^ 2 =
      (D.radius (refIdx A hcard) ^ 4 /
        (‖z - D.center (refIdx A hcard)‖ ^ 2 *
          (‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2 -
            D.radius (activeIdx A hcard k) ^ 2))) *
      (‖z - D.center (activeIdx A hcard k)‖ ^ 2 - D.radius (activeIdx A hcard k) ^ 2) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set u := z_k - z_n
  set w := z - z_n
  set d := ‖u‖
  set α := d ^ 2 - r_k ^ 2
  have hα : 0 < α := center_dist_sq_sub_radius_sq_pos D A hcard k
  have hw : w ≠ 0 := sub_ne_zero.mpr hz
  have hwnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hconj_w : starRingEnd ℂ w ≠ 0 := by rwa [map_ne_zero]
  have hα_c : (α : ℂ) ≠ 0 := by exact_mod_cast hα.ne'
  have hdiff_eq : circleInv z_n r_n z - refImageCenter D A hcard k =
      ((r_n ^ 2 : ℝ) : ℂ) * ((α : ℂ) - u * starRingEnd ℂ w) / (starRingEnd ℂ w * (α : ℂ)) := by
    simp only [circleInv, refImageCenter]
    change z_n + ((r_n ^ 2 : ℝ) : ℂ) / starRingEnd ℂ w -
        (z_n + ((r_n ^ 2 / α : ℝ) : ℂ) * u) = _
    rw [Complex.ofReal_div]
    rw [eq_div_iff (mul_ne_zero hconj_w hα_c)]
    have h1 : (z_n + ((r_n ^ 2 : ℝ) : ℂ) / starRingEnd ℂ w -
        (z_n + ((r_n ^ 2 : ℝ) : ℂ) / (α : ℂ) * u)) * (starRingEnd ℂ w * (α : ℂ)) =
        (((r_n ^ 2 : ℝ) : ℂ) / starRingEnd ℂ w * starRingEnd ℂ w) * (α : ℂ) -
        (((r_n ^ 2 : ℝ) : ℂ) / (α : ℂ) * (α : ℂ)) * (u * starRingEnd ℂ w) := by ring
    rw [h1, div_mul_cancel₀ _ hconj_w, div_mul_cancel₀ _ hα_c]
    ring
  have hnorm_sq : ‖circleInv z_n r_n z - refImageCenter D A hcard k‖ ^ 2 =
      (r_n ^ 4 / (‖w‖ ^ 2 * α ^ 2)) * ‖(α : ℂ) - u * starRingEnd ℂ w‖ ^ 2 := by
    rw [hdiff_eq, norm_div, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg r_n), Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hα.le, div_pow, mul_pow, mul_pow]
    ring
  have hexp1 : ‖(α : ℂ) - u * starRingEnd ℂ w‖ ^ 2 =
      α ^ 2 - 2 * α * (u * starRingEnd ℂ w).re + d ^ 2 * ‖w‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_ofReal,
      Complex.normSq_mul, Complex.normSq_conj, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq, map_mul, Complex.conj_conj]
    have hre : ((α : ℂ) * (starRingEnd ℂ u * w)).re = α * (u * starRingEnd ℂ w).re := by
      have hconj_eq : starRingEnd ℂ u * w = starRingEnd ℂ (u * starRingEnd ℂ w) := by
        simp [mul_comm]
      rw [hconj_eq, Complex.re_ofReal_mul, Complex.conj_re]
    rw [hre]
    ring
  have hexp2 : ‖z - z_k‖ ^ 2 = ‖w‖ ^ 2 - 2 * (u * starRingEnd ℂ w).re + d ^ 2 := by
    have hwu : z - z_k = w - u := by simp only [w, u]; ring
    rw [hwu, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    have hre : (w * starRingEnd ℂ u).re = (u * starRingEnd ℂ w).re := by
      have hconj_eq : w * starRingEnd ℂ u = starRingEnd ℂ (u * starRingEnd ℂ w) := by
        simp [mul_comm]
      rw [hconj_eq, Complex.conj_re]
    rw [hre]
    ring
  have hfactor : ‖(α : ℂ) - u * starRingEnd ℂ w‖ ^ 2 - r_k ^ 2 * ‖w‖ ^ 2 =
      α * (‖z - z_k‖ ^ 2 - r_k ^ 2) := by
    rw [hexp1, hexp2]
    dsimp only [α]
    ring
  rw [hnorm_sq]
  change (r_n ^ 4 / (‖w‖ ^ 2 * α ^ 2)) * ‖(α : ℂ) - u * starRingEnd ℂ w‖ ^ 2 -
      (r_n ^ 2 * r_k / α) ^ 2 =
    (r_n ^ 4 / (‖w‖ ^ 2 * α)) * (‖z - z_k‖ ^ 2 - r_k ^ 2)
  have hr_eq : (r_n ^ 2 * r_k / α) ^ 2 = (r_n ^ 4 / (‖w‖ ^ 2 * α ^ 2)) * (r_k ^ 2 * ‖w‖ ^ 2) := by
    have hwn2 : ‖w‖ ^ 2 ≠ 0 := pow_ne_zero 2 hwnorm.ne'
    rw [div_pow, mul_pow, mul_comm (r_k ^ 2) (‖w‖ ^ 2)]
    calc
      (r_n ^ 2) ^ 2 * r_k ^ 2 / α ^ 2
          = (r_n ^ 4 * r_k ^ 2) / α ^ 2 := by ring
      _ = (r_n ^ 4 * (‖w‖ ^ 2 * r_k ^ 2)) / (‖w‖ ^ 2 * α ^ 2) := by
          rw [mul_left_comm, mul_div_mul_left _ _ hwn2]
      _ = (r_n ^ 4 / (‖w‖ ^ 2 * α ^ 2)) * (‖w‖ ^ 2 * r_k ^ 2) := by ring
  rw [hr_eq, ← mul_sub, hfactor]
  have hα_ne : α ≠ 0 := hα.ne'
  calc
    (r_n ^ 4 / (‖w‖ ^ 2 * α ^ 2)) * (α * (‖z - z_k‖ ^ 2 - r_k ^ 2))
        = (r_n ^ 4 * α / (‖w‖ ^ 2 * α * α)) * (‖z - z_k‖ ^ 2 - r_k ^ 2) := by ring
    _ = (r_n ^ 4 / (‖w‖ ^ 2 * α)) * (‖z - z_k‖ ^ 2 - r_k ^ 2) := by
        rw [mul_div_mul_right _ _ hα_ne]

lemma refCenter_notMem_refImage {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    D.center (refIdx A hcard) ∉ closedBall (refImageCenter D A hcard k) (refImageRadius D A hcard k) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set d := ‖z_k - z_n‖
  have hα : 0 < d ^ 2 - r_k ^ 2 := center_dist_sq_sub_radius_sq_pos D A hcard k
  have hsep : r_k + r_n < d := by
    simpa [dist_eq_norm, r_k, r_n, d] using
      D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
  rw [mem_closedBall, not_le, dist_eq_norm, norm_sub_rev]
  change r_n ^ 2 * r_k / (d ^ 2 - r_k ^ 2) <
    ‖z_n + ((r_n ^ 2 / (d ^ 2 - r_k ^ 2) : ℝ) : ℂ) * (z_k - z_n) - z_n‖
  rw [add_sub_cancel_left, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (div_nonneg (sq_nonneg _) hα.le)]
  rw [div_mul_eq_mul_div]
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by linarith [D.radius_pos (refIdx A hcard)])
    (sq_pos_of_pos (D.radius_pos (refIdx A hcard)))) hα

lemma refCenter_notMem_activeDisk {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    D.center (refIdx A hcard) ∉ closedBall (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) := by
  rw [mem_closedBall, not_le, dist_comm]
  have hsep := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
  linarith [D.radius_pos (refIdx A hcard)]

lemma mem_closedBall_iff_circleInv_mem_refImage {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (z : ℂ) :
    z ∈ closedBall (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) ↔
      circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z ∈
        closedBall (refImageCenter D A hcard k) (refImageRadius D A hcard k) := by
  by_cases hz : z = D.center (refIdx A hcard)
  · subst hz
    have h1 := refCenter_notMem_activeDisk D A hcard k
    have h2 := refCenter_notMem_refImage D A hcard k
    have hfix : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
        (D.center (refIdx A hcard)) = D.center (refIdx A hcard) := by
      simp [circleInv]
    rw [hfix]
    exact iff_of_false h1 h2
  · have hEq := norm_circleInv_sub_refImageCenter_sq D A hcard k hz
    have hfac : 0 < D.radius (refIdx A hcard) ^ 4 /
        (‖z - D.center (refIdx A hcard)‖ ^ 2 *
          (‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2 -
            D.radius (activeIdx A hcard k) ^ 2)) := by
      have h1 : 0 < D.radius (refIdx A hcard) := D.radius_pos _
      have h2 : 0 < ‖z - D.center (refIdx A hcard)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      have h3 := center_dist_sq_sub_radius_sq_pos D A hcard k
      positivity
    have hrk := (D.radius_pos (activeIdx A hcard k)).le
    have hr' := (refImageRadius_pos D A hcard k).le
    simp only [mem_closedBall, dist_eq_norm]
    constructor
    · intro hle
      have hsq : ‖z - D.center (activeIdx A hcard k)‖ ^ 2 - D.radius (activeIdx A hcard k) ^ 2 ≤ 0 := by
        nlinarith [norm_nonneg (z - D.center (activeIdx A hcard k))]
      have hsq' : ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z -
          refImageCenter D A hcard k‖ ^ 2 - refImageRadius D A hcard k ^ 2 ≤ 0 := by
        rw [hEq]
        exact mul_nonpos_of_nonneg_of_nonpos hfac.le hsq
      nlinarith [norm_nonneg (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z -
          refImageCenter D A hcard k)]
    · intro hle
      have hsq' : ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z -
          refImageCenter D A hcard k‖ ^ 2 - refImageRadius D A hcard k ^ 2 ≤ 0 := by
        nlinarith [norm_nonneg (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z -
            refImageCenter D A hcard k)]
      rw [hEq] at hsq'
      have hsq : ‖z - D.center (activeIdx A hcard k)‖ ^ 2 - D.radius (activeIdx A hcard k) ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hsq' hfac
      nlinarith [norm_nonneg (z - D.center (activeIdx A hcard k))]

lemma mem_ball_iff_circleInv_mem_refImage {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (z : ℂ) :
    z ∈ ball (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) ↔
      circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z ∈
        ball (refImageCenter D A hcard k) (refImageRadius D A hcard k) := by
  by_cases hz : z = D.center (refIdx A hcard)
  · subst hz
    have h1 : D.center (refIdx A hcard) ∉ ball (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) :=
      fun h => refCenter_notMem_activeDisk D A hcard k (ball_subset_closedBall h)
    have h2 : D.center (refIdx A hcard) ∉ ball (refImageCenter D A hcard k) (refImageRadius D A hcard k) :=
      fun h => refCenter_notMem_refImage D A hcard k (ball_subset_closedBall h)
    have hfix : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
        (D.center (refIdx A hcard)) = D.center (refIdx A hcard) := by
      simp [circleInv]
    rw [hfix]
    exact iff_of_false h1 h2
  · have hEq := norm_circleInv_sub_refImageCenter_sq D A hcard k hz
    have hfac : 0 < D.radius (refIdx A hcard) ^ 4 /
        (‖z - D.center (refIdx A hcard)‖ ^ 2 *
          (‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ ^ 2 -
            D.radius (activeIdx A hcard k) ^ 2)) := by
      have h1 : 0 < D.radius (refIdx A hcard) := D.radius_pos _
      have h2 : 0 < ‖z - D.center (refIdx A hcard)‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
      have h3 := center_dist_sq_sub_radius_sq_pos D A hcard k
      positivity
    have hrk := (D.radius_pos (activeIdx A hcard k)).le
    have hr' := (refImageRadius_pos D A hcard k).le
    simp only [mem_ball, dist_eq_norm]
    constructor
    · intro hlt
      have hsq : ‖z - D.center (activeIdx A hcard k)‖ ^ 2 - D.radius (activeIdx A hcard k) ^ 2 < 0 := by
        nlinarith [norm_nonneg (z - D.center (activeIdx A hcard k))]
      have hsq' : ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z -
          refImageCenter D A hcard k‖ ^ 2 - refImageRadius D A hcard k ^ 2 < 0 := by
        rw [hEq]
        exact mul_neg_of_pos_of_neg hfac hsq
      nlinarith [norm_nonneg (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z -
          refImageCenter D A hcard k)]
    · intro hlt
      have hsq' : ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z -
          refImageCenter D A hcard k‖ ^ 2 - refImageRadius D A hcard k ^ 2 < 0 := by
        nlinarith [norm_nonneg (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z -
            refImageCenter D A hcard k)]
      rw [hEq] at hsq'
      have hsq : ‖z - D.center (activeIdx A hcard k)‖ ^ 2 - D.radius (activeIdx A hcard k) ^ 2 < 0 :=
        neg_of_mul_neg_right hsq' hfac.le
      nlinarith [norm_nonneg (z - D.center (activeIdx A hcard k))]

lemma refImage_subset_ball_ref {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    closedBall (refImageCenter D A hcard k) (refImageRadius D A hcard k) ⊆
      ball (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) := by
  intro w hw
  have hw_ne : w ≠ D.center (refIdx A hcard) := fun h =>
    refCenter_notMem_refImage D A hcard k (h ▸ hw)
  have hinv_mem : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w ∈
      closedBall (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) := by
    rw [mem_closedBall_iff_circleInv_mem_refImage,
      circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hw_ne]
    exact hw
  have hsep := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
  have hdist : D.radius (refIdx A hcard) <
      ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w - D.center (refIdx A hcard)‖ := by
    rw [mem_closedBall] at hinv_mem
    have htri := dist_triangle (D.center (activeIdx A hcard k))
      (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w)
      (D.center (refIdx A hcard))
    rw [dist_comm (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w)
      (D.center (activeIdx A hcard k))] at hinv_mem
    rw [← dist_eq_norm]
    linarith
  rw [mem_ball, dist_eq_norm]
  have hlt := circleInv_maps_ext_to_int (D.radius_pos (refIdx A hcard)) hdist
  rwa [circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hw_ne] at hlt

lemma attPt_mem_ball_refImage {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) :
    attPt D A hcard k ∈ ball (refImageCenter D A hcard k) (refImageRadius D A hcard k) := by
  rw [← circleInv_ref_repPt D A hcard k, ← mem_ball_iff_circleInv_mem_refImage]
  exact repPt_mem_ball D A hcard k

/-- Center of the `s`-th Schottky disk (`D_k` for `(k, false)`, `D'_k` for `(k, true)`). -/
def schottkyCenter {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (s : SignedGen (A.card - 1)) : ℂ :=
  if s.2 then refImageCenter D A hcard s.1 else D.center (activeIdx A hcard s.1)

/-- Radius of the `s`-th Schottky disk (`r_k` for `(k, false)`, `r'_k` for `(k, true)`). -/
def schottkyRadius {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (s : SignedGen (A.card - 1)) : ℝ :=
  if s.2 then refImageRadius D A hcard s.1 else D.radius (activeIdx A hcard s.1)

/-- The `s`-th closed Schottky disk (`D_k` for `(k, false)`, `D'_k = σ_ref(D_k)` for `(k, true)`). -/
def schottkyDisk {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (s : SignedGen (A.card - 1)) : Set ℂ :=
  closedBall (schottkyCenter D A hcard s) (schottkyRadius D A hcard s)

/-- The `s`-th open Schottky disk (interior of `schottkyDisk s`). -/
def schottkyBall {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (s : SignedGen (A.card - 1)) : Set ℂ :=
  ball (schottkyCenter D A hcard s) (schottkyRadius D A hcard s)

lemma schottkyRadius_pos {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (s : SignedGen (A.card - 1)) : 0 < schottkyRadius D A hcard s := by
  rcases s with ⟨k, b⟩
  cases b
  · exact D.radius_pos (activeIdx A hcard k)
  · exact refImageRadius_pos D A hcard k

lemma refCenter_notMem_schottkyDisk {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (s : SignedGen (A.card - 1)) :
    D.center (refIdx A hcard) ∉ schottkyDisk D A hcard s := by
  rcases s with ⟨k, b⟩
  cases b
  · exact refCenter_notMem_activeDisk D A hcard k
  · exact refCenter_notMem_refImage D A hcard k

lemma mem_schottkyDisk_iff_circleInv_mem_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (s : SignedGen (A.card - 1)) (z : ℂ) :
    z ∈ schottkyDisk D A hcard s ↔
      circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z ∈
        schottkyDisk D A hcard s.inv := by
  rcases s with ⟨k, b⟩
  cases b
  · exact mem_closedBall_iff_circleInv_mem_refImage D A hcard k z
  · by_cases hz : z = D.center (refIdx A hcard)
    · subst hz
      have hfix : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
          (D.center (refIdx A hcard)) = D.center (refIdx A hcard) := by simp [circleInv]
      rw [hfix]
      exact iff_of_false (refCenter_notMem_refImage D A hcard k)
        (refCenter_notMem_activeDisk D A hcard k)
    · simp only [schottkyDisk, schottkyCenter, schottkyRadius, SignedGen.inv, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [mem_closedBall_iff_circleInv_mem_refImage D A hcard k,
        circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hz]

lemma schottkyDisk_disjoint {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {s₁ s₂ : SignedGen (A.card - 1)} (hne : s₁ ≠ s₂) :
    Disjoint (schottkyDisk D A hcard s₁) (schottkyDisk D A hcard s₂) := by
  rw [Set.disjoint_left]
  intro z hz₁ hz₂
  rcases s₁ with ⟨k₁, b₁⟩
  rcases s₂ with ⟨k₂, b₂⟩
  cases b₁ <;> cases b₂
  · have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
    have hsep := D.disjoint (activeIdx A hcard k₁) (activeIdx A hcard k₂)
      (activeIdx_ne_of_ne A hcard hk)
    simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
      mem_closedBall] at hz₁ hz₂
    linarith [dist_triangle (D.center (activeIdx A hcard k₁)) z (D.center (activeIdx A hcard k₂)),
      dist_comm z (D.center (activeIdx A hcard k₁))]
  · have hmem_ref : z ∈ ball (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) :=
      refImage_subset_ball_ref D A hcard k₂ hz₂
    have hsep := D.disjoint (activeIdx A hcard k₁) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k₁)
    simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
      mem_closedBall] at hz₁
    rw [mem_ball] at hmem_ref
    linarith [dist_triangle (D.center (activeIdx A hcard k₁)) z (D.center (refIdx A hcard)),
      dist_comm z (D.center (activeIdx A hcard k₁))]
  · have hmem_ref : z ∈ ball (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) :=
      refImage_subset_ball_ref D A hcard k₁ hz₁
    have hsep := D.disjoint (activeIdx A hcard k₂) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k₂)
    simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
      mem_closedBall] at hz₂
    rw [mem_ball] at hmem_ref
    linarith [dist_triangle (D.center (activeIdx A hcard k₂)) z (D.center (refIdx A hcard)),
      dist_comm z (D.center (activeIdx A hcard k₂))]
  · have hk : k₁ ≠ k₂ := fun h => hne (by rw [h])
    have hz₁' := (mem_schottkyDisk_iff_circleInv_mem_inv D A hcard (k₁, true) z).mp hz₁
    have hz₂' := (mem_schottkyDisk_iff_circleInv_mem_inv D A hcard (k₂, true) z).mp hz₂
    have hsep := D.disjoint (activeIdx A hcard k₁) (activeIdx A hcard k₂)
      (activeIdx_ne_of_ne A hcard hk)
    simp only [schottkyDisk, schottkyCenter, schottkyRadius, SignedGen.inv, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, mem_closedBall] at hz₁' hz₂'
    linarith [dist_triangle (D.center (activeIdx A hcard k₁))
        (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z)
        (D.center (activeIdx A hcard k₂)),
      dist_comm (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z)
        (D.center (activeIdx A hcard k₁))]

/-- Fundamental exterior domain `F_ext = (⋃ s, schottkyDisk s)ᶜ` of the Schottky group. -/
def extDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) : Set ℂ :=
  (⋃ s : SignedGen (A.card - 1), schottkyDisk D A hcard s)ᶜ

/-- Slightly enlarged open domain `(⋃ s, closedBall (c_s) (λ * r_s))ᶜ` containing `closure F_ext`
for `0 < λ < 1`. -/
def extDomainScaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (lam : ℝ) : Set ℂ :=
  (⋃ s : SignedGen (A.card - 1),
    closedBall (schottkyCenter D A hcard s) (lam * schottkyRadius D A hcard s))ᶜ

lemma isOpen_extDomainScaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (lam : ℝ) : IsOpen (extDomainScaled D A hcard lam) := by
  refine isOpen_compl_iff.mpr ?_
  exact isClosed_iUnion_of_finite fun _ => isClosed_closedBall

lemma extDomain_subset_extDomainScaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam : ℝ} (hlam : lam ≤ 1) :
    extDomain D A hcard ⊆ extDomainScaled D A hcard lam := by
  intro z hz hmem
  apply hz
  simp only [mem_iUnion] at hmem ⊢
  rcases hmem with ⟨s, hs⟩
  refine ⟨s, closedBall_subset_closedBall ?_ hs⟩
  nlinarith [schottkyRadius_pos D A hcard s]

lemma refCenter_mem_extDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    D.center (refIdx A hcard) ∈ extDomain D A hcard := by
  simp only [extDomain, mem_compl_iff, mem_iUnion, not_exists]
  exact refCenter_notMem_schottkyDisk D A hcard

/-! ### Unconditional Ping-Pong Lemma and Injectivity of `evalSL2` -/

lemma evalGen_denom_ne_zero_of_notMem {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (s : SignedGen (A.card - 1)) {z : ℂ}
    (hz : z ∉ schottkyDisk D A hcard s.inv) :
    (evalGen D A hcard s).denom z ≠ 0 := by
  rcases s with ⟨k, b⟩
  cases b
  · simp only [evalGen, Bool.false_eq_true, ↓reduceIte]
    by_cases hzn : z = D.center (refIdx A hcard)
    · subst hzn
      rw [genSL2_inv_denom_eq]
      simp only [sub_self, mul_zero, zero_add]
      refine div_ne_zero (by exact_mod_cast pow_ne_zero 2 (D.radius_pos _).ne')
        (by exact_mod_cast (mul_pos (D.radius_pos _) (D.radius_pos _)).ne')
    · intro h0
      have hnum0 : -starRingEnd ℂ (D.center (activeIdx A hcard k) - D.center (refIdx A hcard)) *
          (z - D.center (refIdx A hcard)) + ((D.radius (refIdx A hcard) ^ 2 : ℝ) : ℂ) = 0 := by
        rw [genSL2_inv_denom_eq] at h0
        have hsc : ((D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k) : ℝ) : ℂ) ≠ 0 := by
          exact_mod_cast (mul_pos (D.radius_pos _) (D.radius_pos _)).ne'
        exact (div_eq_zero_iff.mp h0).resolve_right hsc
      have hconj_eq : starRingEnd ℂ (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z -
          D.center (activeIdx A hcard k)) = 0 := by
        have hzn' : z - D.center (refIdx A hcard) ≠ 0 := sub_ne_zero.mpr hzn
        have h1 : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z -
            D.center (activeIdx A hcard k) =
            -(D.center (activeIdx A hcard k) - D.center (refIdx A hcard)) +
              ((D.radius (refIdx A hcard) ^ 2 : ℝ) : ℂ) / starRingEnd ℂ (z - D.center (refIdx A hcard)) := by
          simp only [circleInv]; ring
        rw [h1, map_add, map_neg, map_div₀, Complex.conj_ofReal, Complex.conj_conj,
          show -starRingEnd ℂ (D.center (activeIdx A hcard k) - D.center (refIdx A hcard)) +
            ((D.radius (refIdx A hcard) ^ 2 : ℝ) : ℂ) / (z - D.center (refIdx A hcard)) =
            (-starRingEnd ℂ (D.center (activeIdx A hcard k) - D.center (refIdx A hcard)) *
              (z - D.center (refIdx A hcard)) + ((D.radius (refIdx A hcard) ^ 2 : ℝ) : ℂ)) /
              (z - D.center (refIdx A hcard)) by
            rw [eq_div_iff hzn', add_mul, div_mul_cancel₀ _ hzn'],
          hnum0, zero_div]
      have heq_center : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z =
          D.center (activeIdx A hcard k) :=
        sub_eq_zero.mp ((map_eq_zero (starRingEnd ℂ)).mp hconj_eq)
      have hmem : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z ∈
          closedBall (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) := by
        rw [heq_center]
        exact mem_closedBall_self (D.radius_pos _).le
      have hmem' := (mem_closedBall_iff_circleInv_mem_refImage D A hcard k _).mp hmem
      rw [circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hzn] at hmem'
      exact hz hmem'
  · simp only [evalGen, ↓reduceIte]
    simp only [schottkyDisk, schottkyCenter, schottkyRadius, SignedGen.inv, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, mem_closedBall, not_le, dist_eq_norm] at hz
    rw [genSL2_denom_eq]
    refine div_ne_zero ?_ (by exact_mod_cast (mul_pos (D.radius_pos _) (D.radius_pos _)).ne')
    intro h0
    have heq : starRingEnd ℂ (D.center (activeIdx A hcard k) - D.center (refIdx A hcard)) *
        (z - D.center (activeIdx A hcard k)) = -((D.radius (activeIdx A hcard k) ^ 2 : ℝ) : ℂ) :=
      eq_neg_of_add_eq_zero_left h0
    have hnorm := congrArg norm heq
    rw [norm_mul, Complex.norm_conj, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg _)] at hnorm
    have hsep := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
    rw [dist_eq_norm] at hsep
    have hrk := D.radius_pos (activeIdx A hcard k)
    have hrn := D.radius_pos (refIdx A hcard)
    nlinarith

lemma evalGen_maps_compl_to_ball {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (s : SignedGen (A.card - 1)) {z : ℂ}
    (hz : z ∉ schottkyDisk D A hcard s.inv) :
    (evalGen D A hcard s).act z ∈ schottkyBall D A hcard s := by
  have hden := evalGen_denom_ne_zero_of_notMem D A hcard s hz
  rcases s with ⟨k, b⟩
  cases b
  · simp only [evalGen, Bool.false_eq_true, ↓reduceIte] at hden ⊢
    simp only [schottkyBall, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte]
    by_cases hzn : z = D.center (refIdx A hcard)
    · subst hzn
      rw [act_genSL2_inv_refCenter]
      exact mem_ball_self (D.radius_pos _)
    · rw [act_genSL2_inv D A hcard k hzn hden]
      have hnot : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z ∉
          closedBall (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) := by
        intro hmem
        have hmem' := (mem_closedBall_iff_circleInv_mem_refImage D A hcard k _).mp hmem
        rw [circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hzn] at hmem'
        exact hz hmem'
      rw [mem_closedBall, not_le, dist_eq_norm] at hnot
      rw [mem_ball, dist_eq_norm]
      exact circleInv_maps_ext_to_int (D.radius_pos _) hnot
  · simp only [evalGen, ↓reduceIte] at hden ⊢
    simp only [schottkyBall, schottkyCenter, schottkyRadius, ↓reduceIte]
    simp only [schottkyDisk, schottkyCenter, schottkyRadius, SignedGen.inv, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, mem_closedBall, not_le, dist_eq_norm] at hz
    have hzk : z ≠ D.center (activeIdx A hcard k) := by
      intro h0
      rw [h0, sub_self, norm_zero] at hz
      linarith [D.radius_pos (activeIdx A hcard k)]
    rw [act_genSL2 D A hcard k hzk hden, ← mem_ball_iff_circleInv_mem_refImage, mem_ball, dist_eq_norm]
    exact circleInv_maps_ext_to_int (D.radius_pos _) hz

/-- **Ping-Pong Lemma** (unconditional for any `DiskFamily`): every nonempty reduced word `γ` with
first letter `s₁` and last letter `s_last` has nonzero denominator on `(schottkyDisk s_last.inv)ᶜ`
and maps `(schottkyDisk s_last.inv)ᶜ` into the open interior `schottkyBall s₁`. -/
lemma evalList_ping_pong {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    ∀ (l : List (SignedGen (A.card - 1))) (s₁ s_last : SignedGen (A.card - 1)),
      IsReduced l → l.head? = some s₁ → l.getLast? = some s_last →
      ∀ {z : ℂ}, z ∉ schottkyDisk D A hcard s_last.inv →
        (evalList D A hcard l).denom z ≠ 0 ∧
        (evalList D A hcard l).act z ∈ schottkyBall D A hcard s₁
  | [], _, _, _, hhead, _, _, _ => by simp at hhead
  | [s], s₁, s_last, _, hhead, hlast, z, hz => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    simp only [evalList, mul_one]
    exact ⟨evalGen_denom_ne_zero_of_notMem D A hcard s hz,
      evalGen_maps_compl_to_ball D A hcard s hz⟩
  | s :: t :: rest, s₁, s_last, hred, hhead, hlast, z, hz => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hlast_tail : (t :: rest).getLast? = some s_last := by
      simpa using hlast
    have ih := evalList_ping_pong D A hcard (t :: rest) t s_last hred.2 rfl hlast_tail hz
    have hw_notMem : (evalList D A hcard (t :: rest)).act z ∉ schottkyDisk D A hcard s.inv := by
      have hdisj := schottkyDisk_disjoint D A hcard (show t ≠ s.inv from fun h =>
        hred.1 (SignedGen.eq_inv_iff.mpr h.symm))
      exact Set.disjoint_left.mp hdisj (ball_subset_closedBall ih.2)
    have hden_s := evalGen_denom_ne_zero_of_notMem D A hcard s hw_notMem
    have hmem_s := evalGen_maps_compl_to_ball D A hcard s hw_notMem
    refine ⟨?_, ?_⟩
    · change (evalGen D A hcard s * evalList D A hcard (t :: rest)).denom z ≠ 0
      rw [MobiusSL2.denom_mul _ _ ih.1]
      exact mul_ne_zero hden_s ih.1
    · change (evalGen D A hcard s * evalList D A hcard (t :: rest)).act z ∈ schottkyBall D A hcard s
      rw [MobiusSL2.act_mul _ _ ih.1]
      exact hmem_s

lemma evalSL2_ping_pong {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    {γ : SWord (A.card - 1)} {s₁ s_last : SignedGen (A.card - 1)}
    (hhead : γ.1.head? = some s₁) (hlast : γ.1.getLast? = some s_last)
    {z : ℂ} (hz : z ∉ schottkyDisk D A hcard s_last.inv) :
    (evalSL2 D A hcard γ).denom z ≠ 0 ∧
    (evalSL2 D A hcard γ).act z ∈ schottkyBall D A hcard s₁ :=
  evalList_ping_pong D A hcard γ.1 s₁ s_last γ.2 hhead hlast hz

/-- **Injectivity of the Schottky Representation (`evalSL2 γ = 1 ↔ γ = 1`)**. -/
lemma evalSL2_eq_one_iff {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (γ : SWord (A.card - 1)) : evalSL2 D A hcard γ = 1 ↔ γ = 1 := by
  constructor
  · intro h1
    by_contra hne
    have hnil : γ.1 ≠ [] := fun h => hne ((SWord.eq_one_iff_val_nil γ).mpr h)
    obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
    obtain ⟨s_last, hlast⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hnil)
    have hpp := evalSL2_ping_pong D A hcard hhead hlast
      (refCenter_notMem_schottkyDisk D A hcard s_last.inv)
    have hmem : D.center (refIdx A hcard) ∈ schottkyDisk D A hcard s₁ := by
      have hact := hpp.2
      rw [h1, MobiusSL2.act_one] at hact
      exact ball_subset_closedBall hact
    exact refCenter_notMem_schottkyDisk D A hcard s₁ hmem
  · intro h1
    rw [h1, evalSL2_one]

lemma evalSL2_injective {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    Function.Injective (evalSL2 D A hcard) := by
  intro w₁ w₂ heq
  have h1 : evalSL2 D A hcard (w₁⁻¹ * w₂) = 1 := by
    rw [evalSL2_mul, evalSL2_inv, heq, inv_mul_cancel]
  have h2 := (evalSL2_eq_one_iff D A hcard _).mp h1
  exact inv_mul_eq_one.mp h2

/-- Exact `σ_ref`-conjugation of a single generator action: `σ_ref (s · z) = s.inv · (σ_ref z)`. -/
lemma circleInv_ref_evalGen_act {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (s : SignedGen (A.card - 1)) {z : ℂ}
    (hz : z ∉ schottkyDisk D A hcard s.inv) (hzn : z ≠ D.center (refIdx A hcard)) :
    circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
        ((evalGen D A hcard s).act z) =
      (evalGen D A hcard s.inv).act
        (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z) := by
  have hden := evalGen_denom_ne_zero_of_notMem D A hcard s hz
  have hinv_notMem : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z ∉
      schottkyDisk D A hcard s := by
    intro hmem
    have hmem' := (mem_schottkyDisk_iff_circleInv_mem_inv D A hcard s _).mp hmem
    rw [circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hzn] at hmem'
    exact hz hmem'
  have hden_inv : (evalGen D A hcard s.inv).denom
      (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z) ≠ 0 := by
    refine evalGen_denom_ne_zero_of_notMem D A hcard s.inv ?_
    rwa [SignedGen.inv_inv]
  rcases s with ⟨k, b⟩
  cases b
  · simp only [evalGen, SignedGen.inv, Bool.not_false, Bool.false_eq_true, ↓reduceIte] at hden hden_inv ⊢
    have hσz_ne_zk : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z ≠
        D.center (activeIdx A hcard k) := by
      intro hEq
      apply hinv_notMem
      simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte]
      rw [hEq]
      exact mem_closedBall_self (D.radius_pos _).le
    rw [act_genSL2_inv D A hcard k hzn hden, act_genSL2 D A hcard k hσz_ne_zk hden_inv]
  · simp only [evalGen, SignedGen.inv, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hden hden_inv ⊢
    have hz_ne_zk : z ≠ D.center (activeIdx A hcard k) := by
      intro hEq
      apply hz
      simp only [schottkyDisk, schottkyCenter, schottkyRadius, SignedGen.inv, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [hEq]
      exact mem_closedBall_self (D.radius_pos _).le
    have hσz_ne_zn : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z ≠
        D.center (refIdx A hcard) :=
      circleInv_ne_center (D.radius_pos _).ne' hzn
    have hσkz_ne_zn : circleInv (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) z ≠
        D.center (refIdx A hcard) := by
      have hz_gt : D.radius (activeIdx A hcard k) < ‖z - D.center (activeIdx A hcard k)‖ := by
        simpa [schottkyDisk, schottkyCenter, schottkyRadius, SignedGen.inv, mem_closedBall,
          dist_eq_norm, not_le] using hz
      have hin := circleInv_maps_ext_to_int (D.radius_pos (activeIdx A hcard k)) hz_gt
      intro hEq
      rw [hEq] at hin
      have hsep := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
      rw [dist_eq_norm, norm_sub_rev] at hsep
      linarith [D.radius_pos (refIdx A hcard)]
    rw [act_genSL2 D A hcard k hz_ne_zk hden,
      circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hσkz_ne_zn,
      act_genSL2_inv D A hcard k hσz_ne_zn hden_inv,
      circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hzn]

/-- Exact `σ_ref`-conjugation of any reduced word `γ` away from `schottkyDisk s_last.inv` and `z_n`:
`σ_ref (γ · z) = γ.conjWord · (σ_ref z)`. -/
lemma circleInv_ref_evalList_act {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) :
    ∀ (l : List (SignedGen (A.card - 1))), IsReduced l →
      ∀ {z : ℂ}, (∀ s_last, l.getLast? = some s_last → z ∉ schottkyDisk D A hcard s_last.inv) →
        z ≠ D.center (refIdx A hcard) →
        circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
            ((evalList D A hcard l).act z) =
          (evalList D A hcard (l.map SignedGen.inv)).act
            (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z)
  | [], _, z, _, _ => by simp [evalList]
  | [s], _, z, hlast, hzn => by
    simp only [List.map_singleton, evalList, mul_one]
    exact circleInv_ref_evalGen_act D A hcard s (hlast s rfl) hzn
  | s :: t :: rest, hred, z, hlast, hzn => by
    have hlast_tail : ∀ s_last, (t :: rest).getLast? = some s_last →
        z ∉ schottkyDisk D A hcard s_last.inv := fun s_last hs => hlast s_last (by simpa using hs)
    obtain ⟨s_last, hs_last⟩ := Option.ne_none_iff_exists'.mp
      (List.getLast?_eq_none_iff.not.mpr (List.cons_ne_nil t rest))
    have hpp := evalList_ping_pong D A hcard (t :: rest) t s_last hred.2 rfl hs_last
      (hlast_tail s_last hs_last)
    have hpp_conj : (evalList D A hcard ((t :: rest).map SignedGen.inv)).denom
        (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z) ≠ 0 := by
      have hlast_c : ((t :: rest).map SignedGen.inv).getLast? = some s_last.inv := by
        rw [List.getLast?_map, hs_last]; rfl
      have hnot_c : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z ∉
          schottkyDisk D A hcard s_last.inv.inv := by
        rw [SignedGen.inv_inv]
        intro hmem
        have hmem' := (mem_schottkyDisk_iff_circleInv_mem_inv D A hcard s_last _).mp hmem
        rw [circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hzn] at hmem'
        exact hlast_tail s_last hs_last hmem'
      exact (evalList_ping_pong D A hcard ((t :: rest).map SignedGen.inv) t.inv s_last.inv
        (isReduced_map_inv hred.2) rfl hlast_c hnot_c).1
    have hw_notMem : (evalList D A hcard (t :: rest)).act z ∉ schottkyDisk D A hcard s.inv := by
      have hdisj := schottkyDisk_disjoint D A hcard (show t ≠ s.inv from fun h =>
        hred.1 (SignedGen.eq_inv_iff.mpr h.symm))
      exact Set.disjoint_left.mp hdisj (ball_subset_closedBall hpp.2)
    have hw_ne_zn : (evalList D A hcard (t :: rest)).act z ≠ D.center (refIdx A hcard) :=
      fun h => refCenter_notMem_schottkyDisk D A hcard t (h ▸ ball_subset_closedBall hpp.2)
    have ih := circleInv_ref_evalList_act D A hcard (t :: rest) hred.2 hlast_tail hzn
    change circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
        ((evalGen D A hcard s * evalList D A hcard (t :: rest)).act z) =
      (evalGen D A hcard s.inv * evalList D A hcard ((t :: rest).map SignedGen.inv)).act
        (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z)
    rw [MobiusSL2.act_mul _ _ hpp.1, MobiusSL2.act_mul _ _ hpp_conj,
      circleInv_ref_evalGen_act D A hcard s hw_notMem hw_ne_zn, ih]

/-! ### `IsSchottkySeparated`, Scaling Existence, and Exact Weighted Derivative Contraction -/

/-- Explicit small-radius Schottky separation condition ensuring uniform geometric contraction
of the spinor cocycle `χ` and absolute convergence of `∑ |χ|`, `∑ |χ|²`, and Poincaré 1-forms. -/
structure IsSchottkySeparated {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (ρ : ℝ) : Prop where
  rho_pos : 0 < ρ
  rho_small : ((2 * ((A.card - 1 : ℕ) : ℝ) - 1) * Real.sqrt ρ) < 1 / 2
  radius_sep : ∀ i ∈ A, ∀ j ∈ A, ∀ l ∈ A, j ≠ l →
    D.radius i ≤ min (1 / 8) (Real.sqrt ρ / 4) * dist (D.center j) (D.center l)

namespace IsSchottkySeparated

lemma sqrt_rho_lt_half {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)} {hcard : 2 ≤ A.card}
    {ρ : ℝ} (h : IsSchottkySeparated D A hcard ρ) : Real.sqrt ρ < 1 / 2 := by
  have hg : (1 : ℝ) ≤ ((A.card - 1 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ A.card - 1 by omega)
  have h1 : 1 ≤ 2 * ((A.card - 1 : ℕ) : ℝ) - 1 := by linarith
  have hsq : 0 ≤ Real.sqrt ρ := Real.sqrt_nonneg ρ
  nlinarith [h.rho_small]

lemma rho_lt_quarter {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)} {hcard : 2 ≤ A.card}
    {ρ : ℝ} (h : IsSchottkySeparated D A hcard ρ) : ρ < 1 / 4 := by
  have hlt := h.sqrt_rho_lt_half
  have hsq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt h.rho_pos.le
  nlinarith [Real.sqrt_nonneg ρ]

lemma nat_coeff_mul_sqrt_rho_lt_one {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (h : IsSchottkySeparated D A hcard ρ) :
    ((2 * (A.card - 1) - 1 : ℕ) : ℝ) * Real.sqrt ρ < 1 := by
  have hcast : ((2 * (A.card - 1) - 1 : ℕ) : ℝ) = 2 * ((A.card - 1 : ℕ) : ℝ) - 1 := by
    have hge : 1 ≤ 2 * (A.card - 1) := by omega
    rw [Nat.cast_sub hge, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hcast]
  linarith [h.rho_small]

lemma nat_coeff_mul_rho_lt_one {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (h : IsSchottkySeparated D A hcard ρ) :
    ((2 * (A.card - 1) - 1 : ℕ) : ℝ) * ρ < 1 := by
  have hlt := h.sqrt_rho_lt_half
  have hsq : ρ ≤ Real.sqrt ρ := by
    have : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt h.rho_pos.le
    nlinarith [Real.sqrt_nonneg ρ]
  have hnonneg : (0 : ℝ) ≤ ((2 * (A.card - 1) - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc
    ((2 * (A.card - 1) - 1 : ℕ) : ℝ) * ρ
        ≤ ((2 * (A.card - 1) - 1 : ℕ) : ℝ) * Real.sqrt ρ :=
          mul_le_mul_of_nonneg_left hsq hnonneg
    _ < 1 := h.nat_coeff_mul_sqrt_rho_lt_one

lemma radius_le_eighth_dist {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)} {hcard : 2 ≤ A.card}
    {ρ : ℝ} (h : IsSchottkySeparated D A hcard ρ) {i j l : Fin n}
    (hi : i ∈ A) (hj : j ∈ A) (hl : l ∈ A) (hjl : j ≠ l) :
    D.radius i ≤ (1 / 8) * dist (D.center j) (D.center l) :=
  (h.radius_sep i hi j hj l hl hjl).trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) dist_nonneg)

lemma radius_le_sqrt_rho_div_four_dist {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (h : IsSchottkySeparated D A hcard ρ) {i j l : Fin n}
    (hi : i ∈ A) (hj : j ∈ A) (hl : l ∈ A) (hjl : j ≠ l) :
    D.radius i ≤ (Real.sqrt ρ / 4) * dist (D.center j) (D.center l) :=
  (h.radius_sep i hi j hj l hl hjl).trans
    (mul_le_mul_of_nonneg_right (min_le_right _ _) dist_nonneg)

end IsSchottkySeparated

/-- Uniformly scaling all radii of a `DiskFamily` by `t ∈ (0, 1]` preserves pairwise disjointness. -/
def scaleDiskFamily {n : ℕ} (D : DiskFamily n) (t : ℝ) (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    DiskFamily n where
  center := D.center
  radius := fun j => t * D.radius j
  radius_pos j := mul_pos ht_pos (D.radius_pos j)
  disjoint i j hij := by
    have hsep := D.disjoint i j hij
    have hpos := add_pos (D.radius_pos i) (D.radius_pos j)
    nlinarith

/-- For any `DiskFamily n` and `A` with `2 ≤ A.card`, sufficiently small uniform radius scaling
achieves `IsSchottkySeparated` with `ρ = 1 / (64 * A.card²)`. -/
theorem exists_schottkySeparated_scale {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) :
    ∃ (t₀ : ℝ) (ht₀ : t₀ ∈ Set.Ioc (0 : ℝ) 1),
      ∀ (t : ℝ) (ht : t ∈ Set.Ioo (0 : ℝ) t₀),
        IsSchottkySeparated
          (scaleDiskFamily D t ht.1 (ht.2.le.trans ht₀.2))
          A hcard (1 / (64 * (A.card : ℝ) ^ 2)) := by
  set ρ : ℝ := 1 / (64 * (A.card : ℝ) ^ 2)
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast (show 0 < A.card by omega)
  have hρ_pos : 0 < ρ := by positivity
  have hsqrt_ρ : Real.sqrt ρ = 1 / (8 * (A.card : ℝ)) := by
    have hEq : ρ = (1 / (8 * (A.card : ℝ))) ^ 2 := by simp only [ρ]; ring
    rw [hEq, Real.sqrt_sq (by positivity)]
  have hρ_small : (2 * ((A.card - 1 : ℕ) : ℝ) - 1) * Real.sqrt ρ < 1 / 2 := by
    rw [hsqrt_ρ]
    have hcast : ((A.card - 1 : ℕ) : ℝ) = (A.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ A.card), Nat.cast_one]
    rw [hcast]
    have hden : 0 < 8 * (A.card : ℝ) := by positivity
    rw [mul_one_div, div_lt_iff₀ hden]
    linarith
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let R_max : ℝ := A.sup' hA_ne D.radius
  have hR_pos : 0 < R_max := by
    obtain ⟨j₀, hj₀⟩ := hA_ne
    exact lt_of_lt_of_le (D.radius_pos j₀) (Finset.le_sup' D.radius hj₀)
  let P : Finset (Fin n × Fin n) := (A ×ˢ A).filter (fun p => p.1 ≠ p.2)
  have hP_ne : P.Nonempty := by
    let k0 : Fin (A.card - 1) := ⟨0, by omega⟩
    refine ⟨(activeIdx A hcard k0, refIdx A hcard), ?_⟩
    simp only [P, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨activeIdx_mem A hcard k0, refIdx_mem A hcard⟩, activeIdx_ne_refIdx A hcard k0⟩
  let d_min : ℝ := P.inf' hP_ne (fun p => dist (D.center p.1) (D.center p.2))
  have hd_pos : 0 < d_min := by
    rw [Finset.lt_inf'_iff]
    intro p hp
    simp only [P, Finset.mem_filter, Finset.mem_product] at hp
    have hsep := D.disjoint p.1 p.2 hp.2
    linarith [D.radius_pos p.1, D.radius_pos p.2]
  let ε : ℝ := min (1 / 8) (Real.sqrt ρ / 4)
  have hε_pos : 0 < ε := lt_min (by norm_num) (div_pos (Real.sqrt_pos.mpr hρ_pos) (by norm_num))
  let t₀ : ℝ := min 1 (ε * d_min / R_max)
  have ht₀_mem : t₀ ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨lt_min one_pos (div_pos (mul_pos hε_pos hd_pos) hR_pos), min_le_left _ _⟩
  refine ⟨t₀, ht₀_mem, fun t ht => ⟨hρ_pos, hρ_small, ?_⟩⟩
  intro i hi j hj l hl hjl
  have hRi : D.radius i ≤ R_max := Finset.le_sup' D.radius hi
  have hp_mem : (j, l) ∈ P := by
    simp only [P, Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨hj, hl⟩, hjl⟩
  have hdjl : d_min ≤ dist (D.center j) (D.center l) :=
    Finset.inf'_le (f := fun p : Fin n × Fin n => dist (D.center p.1) (D.center p.2)) hp_mem
  have ht_le : t ≤ ε * d_min / R_max := ht.2.le.trans (min_le_right _ _)
  calc
    (scaleDiskFamily D t ht.1 (ht.2.le.trans ht₀_mem.2)).radius i
        = t * D.radius i := rfl
    _ ≤ (ε * d_min / R_max) * R_max :=
        mul_le_mul ht_le hRi (D.radius_pos i).le
          (div_nonneg (mul_nonneg hε_pos.le hd_pos.le) hR_pos.le)
    _ = ε * d_min := div_mul_cancel₀ _ hR_pos.ne'
    _ ≤ ε * dist (D.center j) (D.center l) := mul_le_mul_of_nonneg_left hdjl hε_pos.le

/-! ### Exact `‖chi‖` Formulas and Weighted One-Step Contraction -/

lemma norm_chi_genSL2 {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (z : ℂ) :
    ‖(genSL2 D A hcard k).chi z‖ =
      (D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k)) /
        (‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ *
          ‖z - circleInv (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k))
            (D.center (refIdx A hcard))‖) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set C0 := starRingEnd ℂ (z_k - z_n)
  have hC0_ne : C0 ≠ 0 := by
    rw [map_ne_zero]
    exact norm_ne_zero_iff.mp (center_dist_pos D A hcard k).ne'
  have hpole : z - circleInv z_k r_k z_n = z - z_k + ((r_k ^ 2 : ℝ) : ℂ) / C0 := by
    simp only [circleInv]
    have hneg : starRingEnd ℂ (z_n - z_k) = -C0 := by
      simp only [C0, ← map_neg]; congr 1; ring
    rw [hneg, div_neg]
    ring
  have hden : (genSL2 D A hcard k).denom z =
      C0 * (z - circleInv z_k r_k z_n) / ((r_n * r_k : ℝ) : ℂ) := by
    rw [genSL2_denom_eq, hpole]
    congr 1
    change C0 * (z - z_k) + ((r_k ^ 2 : ℝ) : ℂ) = C0 * (z - z_k + ((r_k ^ 2 : ℝ) : ℂ) / C0)
    rw [mul_add, mul_div_cancel₀ _ hC0_ne]
  change ‖((genSL2 D A hcard k).denom z)⁻¹‖ = _
  rw [hden, inv_div, norm_div, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos (D.radius_pos _) (D.radius_pos _)).le, Complex.norm_conj]

lemma norm_chi_genSL2_inv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (z : ℂ) :
    ‖(genSL2 D A hcard k)⁻¹.chi z‖ =
      (D.radius (refIdx A hcard) * D.radius (activeIdx A hcard k)) /
        (‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ *
          ‖z - circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
            (D.center (activeIdx A hcard k))‖) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set C0 := starRingEnd ℂ (z_k - z_n)
  have hC0_ne : C0 ≠ 0 := by
    rw [map_ne_zero]
    exact norm_ne_zero_iff.mp (center_dist_pos D A hcard k).ne'
  have hpole : z - circleInv z_n r_n z_k = z - z_n - ((r_n ^ 2 : ℝ) : ℂ) / C0 := by
    simp only [circleInv, C0]; ring
  have hden : (genSL2 D A hcard k)⁻¹.denom z =
      (-C0) * (z - circleInv z_n r_n z_k) / ((r_n * r_k : ℝ) : ℂ) := by
    rw [genSL2_inv_denom_eq, hpole]
    congr 1
    change -C0 * (z - z_n) + ((r_n ^ 2 : ℝ) : ℂ) = (-C0) * (z - z_n - ((r_n ^ 2 : ℝ) : ℂ) / C0)
    have h1 : (-C0) * (z - z_n - ((r_n ^ 2 : ℝ) : ℂ) / C0) =
        -C0 * (z - z_n) + C0 * (((r_n ^ 2 : ℝ) : ℂ) / C0) := by ring
    rw [h1, mul_div_cancel₀ _ hC0_ne]
  change ‖((genSL2 D A hcard k)⁻¹.denom z)⁻¹‖ = _
  rw [hden, inv_div, norm_div, norm_mul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg (mul_pos (D.radius_pos _) (D.radius_pos _)).le, Complex.norm_conj]

lemma norm_chi_genSL2_inv_circleInv {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) {w : ℂ}
    (hwn : w ≠ D.center (refIdx A hcard)) :
    ‖(genSL2 D A hcard k)⁻¹.chi
        (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w)‖ =
      (D.radius (activeIdx A hcard k) / D.radius (refIdx A hcard)) *
        (‖w - D.center (refIdx A hcard)‖ / ‖w - D.center (activeIdx A hcard k)‖) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  have hzk_ne : z_k ≠ z_n := sub_ne_zero.mp (norm_ne_zero_iff.mp (center_dist_pos D A hcard k).ne')
  have hd : 0 < ‖z_k - z_n‖ := center_dist_pos D A hcard k
  have hrn : 0 < r_n := D.radius_pos (refIdx A hcard)
  rw [norm_chi_genSL2_inv]
  change (r_n * r_k) / (‖z_k - z_n‖ * ‖circleInv z_n r_n w - circleInv z_n r_n z_k‖) =
    (r_k / r_n) * (‖w - z_n‖ / ‖w - z_k‖)
  rw [circleInv_sub_circleInv hwn hzk_ne, norm_div, norm_mul, norm_neg,
    Complex.norm_real, Real.norm_of_nonneg (sq_nonneg r_n), Complex.norm_conj,
    norm_mul, Complex.norm_conj, Complex.norm_conj]
  have hd_ne : ‖z_k - z_n‖ ≠ 0 := hd.ne'
  have hrn_ne : r_n ≠ 0 := hrn.ne'
  have hwn_ne : ‖w - z_n‖ ≠ 0 := (norm_pos_iff.mpr (sub_ne_zero.mpr hwn)).ne'
  by_cases hwk : ‖w - z_k‖ = 0
  · simp [hwk]
  · field_simp [hd_ne, hrn_ne, hwn_ne, hwk]

private lemma weighted_chi_sq_le_rho_ff {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k j : Fin (A.card - 1)) {z : ℂ}
    (hz : z ∈ closedBall (D.center (activeIdx A hcard j)) (D.radius (activeIdx A hcard j))) :
    ‖(genSL2 D A hcard k)⁻¹.chi z‖ ^ 2 *
        (D.radius (activeIdx A hcard j) / D.radius (activeIdx A hcard k)) ≤ ρ := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_j := D.center (activeIdx A hcard j)
  set r_j := D.radius (activeIdx A hcard j)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set d_k := ‖z_k - z_n‖
  set d_j := ‖z_j - z_n‖
  have hrk_pos : 0 < r_k := D.radius_pos _
  have hrj_pos : 0 < r_j := D.radius_pos _
  have hrn_pos : 0 < r_n := D.radius_pos _
  have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
  have hdj_pos : 0 < d_j := center_dist_pos D A hcard j
  have hsqrt_sq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hsep.rho_pos.le
  rw [mem_closedBall, dist_eq_norm] at hz
  have hrj_8 : r_j ≤ (1 / 8) * d_j := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard j)
      (activeIdx_mem A hcard j) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard j)
  have hrn_8k : r_n ≤ (1 / 8) * d_k := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  have hrn_8j : r_n ≤ (1 / 8) * d_j := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
      (activeIdx_mem A hcard j) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard j)
  have hpole_norm : ‖circleInv z_n r_n z_k - z_n‖ = r_n ^ 2 / d_k := norm_circleInv_sub z_n r_n z_k
  have hpole_le : r_n ^ 2 / d_k ≤ (1 / 64) * d_j := by
    rw [div_le_iff₀ hdk_pos]; nlinarith
  have hdist_ge : d_j / 2 ≤ ‖z - circleInv z_n r_n z_k‖ := by
    have h1 := dist_triangle z_j z (circleInv z_n r_n z_k)
    have h2 := dist_triangle z_j (circleInv z_n r_n z_k) z_n
    rw [dist_comm z_j z] at h1
    simp only [dist_eq_norm] at h1 h2
    linarith
  have hchi_le : ‖(genSL2 D A hcard k)⁻¹.chi z‖ ≤ 2 * r_n * r_k / (d_k * d_j) := by
    rw [norm_chi_genSL2_inv]
    have hden_ge : d_k * (d_j / 2) ≤ d_k * ‖z - circleInv z_n r_n z_k‖ :=
      mul_le_mul_of_nonneg_left hdist_ge hdk_pos.le
    calc
      r_n * r_k / (d_k * ‖z - circleInv z_n r_n z_k‖)
          ≤ r_n * r_k / (d_k * (d_j / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = 2 * r_n * r_k / (d_k * d_j) := by ring
  have hprod_le : ‖(genSL2 D A hcard k)⁻¹.chi z‖ ^ 2 * (r_j / r_k) ≤
      4 * (r_n / d_k) * (r_n / d_j) * (r_k / d_k) * (r_j / d_j) := by
    have hsq : ‖(genSL2 D A hcard k)⁻¹.chi z‖ ^ 2 ≤ (2 * r_n * r_k / (d_k * d_j)) ^ 2 := by
      have hnn := norm_nonneg ((genSL2 D A hcard k)⁻¹.chi z)
      nlinarith
    calc
      ‖(genSL2 D A hcard k)⁻¹.chi z‖ ^ 2 * (r_j / r_k)
          ≤ (2 * r_n * r_k / (d_k * d_j)) ^ 2 * (r_j / r_k) :=
            mul_le_mul_of_nonneg_right hsq (by positivity)
      _ = 4 * (r_n / d_k) * (r_n / d_j) * (r_k / d_k) * (r_j / d_j) := by
            field_simp [hrk_pos.ne', hdk_pos.ne', hdj_pos.ne']
            ring
  have hrk_ρ : r_k / d_k ≤ Real.sqrt ρ / 4 := (div_le_iff₀ hdk_pos).mpr <| by
    simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard k)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  have hrj_ρ : r_j / d_j ≤ Real.sqrt ρ / 4 := (div_le_iff₀ hdj_pos).mpr <| by
    simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard j)
      (activeIdx_mem A hcard j) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard j)
  have hrn_k1 : r_n / d_k ≤ 1 := (div_le_iff₀ hdk_pos).mpr (by linarith)
  have hrn_j1 : r_n / d_j ≤ 1 := (div_le_iff₀ hdj_pos).mpr (by linarith)
  have h4 : 4 * (r_n / d_k) * (r_n / d_j) * (r_k / d_k) * (r_j / d_j) ≤
      4 * 1 * 1 * (Real.sqrt ρ / 4) * (Real.sqrt ρ / 4) := by
    have h1 : 4 * (r_n / d_k) ≤ 4 * 1 := by linarith
    have h2 : 4 * (r_n / d_k) * (r_n / d_j) ≤ 4 * 1 * 1 :=
      mul_le_mul h1 hrn_j1 (by positivity) (by norm_num)
    have h3 : 4 * (r_n / d_k) * (r_n / d_j) * (r_k / d_k) ≤ 4 * 1 * 1 * (Real.sqrt ρ / 4) :=
      mul_le_mul h2 hrk_ρ (by positivity) (by norm_num)
    exact mul_le_mul h3 hrj_ρ (by positivity) (by positivity)
  have hfin : 4 * 1 * 1 * (Real.sqrt ρ / 4) * (Real.sqrt ρ / 4) ≤ ρ := by
    nlinarith [hsqrt_sq, hsep.rho_pos]
  exact hprod_le.trans (h4.trans hfin)

private lemma weighted_chi_sq_le_rho_ft {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {k j : Fin (A.card - 1)} (hjk : j ≠ k) {z : ℂ}
    (hz : z ∈ closedBall (refImageCenter D A hcard j) (refImageRadius D A hcard j)) :
    ‖(genSL2 D A hcard k)⁻¹.chi z‖ ^ 2 *
        (refImageRadius D A hcard j / D.radius (activeIdx A hcard k)) ≤ ρ := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_j := D.center (activeIdx A hcard j)
  set r_j := D.radius (activeIdx A hcard j)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set d_j := ‖z_j - z_n‖
  set d_jk := ‖z_j - z_k‖
  have hrk_pos : 0 < r_k := D.radius_pos _
  have hrj_pos : 0 < r_j := D.radius_pos _
  have hrn_pos : 0 < r_n := D.radius_pos _
  have hdj_pos : 0 < d_j := center_dist_pos D A hcard j
  have hr'_pos : 0 < refImageRadius D A hcard j := refImageRadius_pos D A hcard j
  have hsqrt_sq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hsep.rho_pos.le
  have hdjk_pos : 0 < d_jk := by
    have h1 := D.disjoint (activeIdx A hcard j) (activeIdx A hcard k) (activeIdx_ne_of_ne A hcard hjk)
    rw [dist_eq_norm] at h1; linarith
  have hrj_8j : r_j ≤ (1 / 8) * d_j := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard j)
      (activeIdx_mem A hcard j) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard j)
  have hrj_8jk : r_j ≤ (1 / 8) * d_jk := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard j)
      (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
  have hα_j_ge : d_j ^ 2 / 2 ≤ d_j ^ 2 - r_j ^ 2 := by nlinarith
  have hzn : z ≠ z_n := fun h => by rw [h] at hz; exact refCenter_notMem_refImage D A hcard j hz
  set w := circleInv z_n r_n z
  have hwn : w ≠ z_n := circleInv_ne_center hrn_pos.ne' hzn
  have hw_mem : ‖w - z_j‖ ≤ r_j := by
    have h1 := (mem_closedBall_iff_circleInv_mem_refImage D A hcard j w).mpr
    rw [circleInv_involutive hrn_pos.ne' hzn] at h1
    simpa [mem_closedBall, dist_eq_norm] using h1 hz
  have hchi_eq : ‖(genSL2 D A hcard k)⁻¹.chi z‖ = (r_k / r_n) * (‖w - z_n‖ / ‖w - z_k‖) := by
    have h1 := norm_chi_genSL2_inv_circleInv D A hcard k hwn
    rwa [circleInv_involutive hrn_pos.ne' hzn] at h1
  have hwn_le : ‖w - z_n‖ ≤ (9 / 8) * d_j := by
    have h1 := dist_triangle w z_j z_n
    simp only [dist_eq_norm] at h1
    linarith
  have hwk_ge : d_jk / 2 ≤ ‖w - z_k‖ := by
    have h1 := dist_triangle z_j w z_k
    rw [dist_comm z_j w] at h1
    simp only [dist_eq_norm] at h1
    linarith
  have hsq_le : ‖(genSL2 D A hcard k)⁻¹.chi z‖ ^ 2 ≤ (r_k / r_n) ^ 2 * (8 * d_j ^ 2 / d_jk ^ 2) := by
    rw [hchi_eq, mul_pow]
    have hrat_le : ‖w - z_n‖ / ‖w - z_k‖ ≤ (9 / 4) * d_j / d_jk := by
      calc
        ‖w - z_n‖ / ‖w - z_k‖ ≤ ((9 / 8) * d_j) / (d_jk / 2) :=
          div_le_div₀ (by positivity) hwn_le (by positivity) hwk_ge
        _ = (9 / 4) * d_j / d_jk := by ring
    have hsq_rat : (‖w - z_n‖ / ‖w - z_k‖) ^ 2 ≤ 8 * d_j ^ 2 / d_jk ^ 2 := by
      have h1 : (‖w - z_n‖ / ‖w - z_k‖) ^ 2 ≤ ((9 / 4) * d_j / d_jk) ^ 2 := by
        have hnn : 0 ≤ ‖w - z_n‖ / ‖w - z_k‖ := by positivity
        nlinarith
      have h2 : ((9 / 4) * d_j / d_jk) ^ 2 ≤ 8 * d_j ^ 2 / d_jk ^ 2 := by
        rw [div_pow, mul_pow]
        exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg d_j]) (sq_nonneg _)
      exact h1.trans h2
    exact mul_le_mul_of_nonneg_left hsq_rat (sq_nonneg _)
  have hr'_le : refImageRadius D A hcard j / r_k ≤ 2 * r_n ^ 2 * r_j / (r_k * d_j ^ 2) := by
    simp only [refImageRadius]
    rw [div_div]
    have hmul : d_j ^ 2 / 2 * r_k ≤ (d_j ^ 2 - r_j ^ 2) * r_k :=
      mul_le_mul_of_nonneg_right hα_j_ge hrk_pos.le
    calc
      r_n ^ 2 * r_j / ((d_j ^ 2 - r_j ^ 2) * r_k)
          ≤ r_n ^ 2 * r_j / (d_j ^ 2 / 2 * r_k) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hmul
      _ = 2 * r_n ^ 2 * r_j / (r_k * d_j ^ 2) := by ring
  have hprod_le : ‖(genSL2 D A hcard k)⁻¹.chi z‖ ^ 2 * (refImageRadius D A hcard j / r_k) ≤
      16 * (r_k / d_jk) * (r_j / d_jk) := by
    calc
      ‖(genSL2 D A hcard k)⁻¹.chi z‖ ^ 2 * (refImageRadius D A hcard j / r_k)
          ≤ ((r_k / r_n) ^ 2 * (8 * d_j ^ 2 / d_jk ^ 2)) *
              (2 * r_n ^ 2 * r_j / (r_k * d_j ^ 2)) :=
            mul_le_mul hsq_le hr'_le (by positivity) (by positivity)
      _ = 16 * (r_k / d_jk) * (r_j / d_jk) := by
            field_simp [hrn_pos.ne', hrk_pos.ne', hdj_pos.ne', hdjk_pos.ne']
            ring
  have hrk_ρ : r_k / d_jk ≤ Real.sqrt ρ / 4 := (div_le_iff₀ hdjk_pos).mpr <| by
    simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard k)
      (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
  have hrj_ρ : r_j / d_jk ≤ Real.sqrt ρ / 4 := (div_le_iff₀ hdjk_pos).mpr <| by
    simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard j)
      (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
  have h16 : 16 * (r_k / d_jk) * (r_j / d_jk) ≤ 16 * (Real.sqrt ρ / 4) * (Real.sqrt ρ / 4) :=
    mul_le_mul (by linarith) hrj_ρ (by positivity) (by positivity)
  have hfin : 16 * (Real.sqrt ρ / 4) * (Real.sqrt ρ / 4) = ρ := by
    calc 16 * (Real.sqrt ρ / 4) * (Real.sqrt ρ / 4) = Real.sqrt ρ ^ 2 := by ring
      _ = ρ := hsqrt_sq
  exact hprod_le.trans (h16.trans hfin.le)

private lemma weighted_chi_sq_le_rho_tf {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {k j : Fin (A.card - 1)} (hjk : j ≠ k) {z : ℂ}
    (hz : z ∈ closedBall (D.center (activeIdx A hcard j)) (D.radius (activeIdx A hcard j))) :
    ‖(genSL2 D A hcard k).chi z‖ ^ 2 *
        (D.radius (activeIdx A hcard j) / refImageRadius D A hcard k) ≤ ρ := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_j := D.center (activeIdx A hcard j)
  set r_j := D.radius (activeIdx A hcard j)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set d_k := ‖z_k - z_n‖
  set d_jk := ‖z_j - z_k‖
  have hrk_pos : 0 < r_k := D.radius_pos _
  have hrj_pos : 0 < r_j := D.radius_pos _
  have hrn_pos : 0 < r_n := D.radius_pos _
  have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
  have hr'_pos : 0 < refImageRadius D A hcard k := refImageRadius_pos D A hcard k
  have hsqrt_sq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hsep.rho_pos.le
  rw [mem_closedBall, dist_eq_norm] at hz
  have hdjk_pos : 0 < d_jk := by
    have h1 := D.disjoint (activeIdx A hcard j) (activeIdx A hcard k) (activeIdx_ne_of_ne A hcard hjk)
    rw [dist_eq_norm] at h1; linarith
  have hrk_8 : r_k ≤ (1 / 8) * d_k := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  have hrj_8jk : r_j ≤ (1 / 8) * d_jk := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard j)
      (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
  have hrk_8jk : r_k ≤ (1 / 8) * d_jk := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
      (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
  have hpole_norm : ‖circleInv z_k r_k z_n - z_k‖ = r_k ^ 2 / d_k := by
    rw [norm_circleInv_sub, norm_sub_rev]
  have hpole_le : r_k ^ 2 / d_k ≤ (1 / 64) * d_jk := by
    rw [div_le_iff₀ hdk_pos]; nlinarith
  have hdist_ge : d_jk / 2 ≤ ‖z - circleInv z_k r_k z_n‖ := by
    have h1 := dist_triangle z_j z (circleInv z_k r_k z_n)
    have h2 := dist_triangle z_j (circleInv z_k r_k z_n) z_k
    rw [dist_comm z_j z] at h1
    simp only [dist_eq_norm] at h1 h2
    linarith
  have hchi_le : ‖(genSL2 D A hcard k).chi z‖ ≤ 2 * r_n * r_k / (d_k * d_jk) := by
    rw [norm_chi_genSL2]
    have hden_ge : d_k * (d_jk / 2) ≤ d_k * ‖z - circleInv z_k r_k z_n‖ :=
      mul_le_mul_of_nonneg_left hdist_ge hdk_pos.le
    calc
      r_n * r_k / (d_k * ‖z - circleInv z_k r_k z_n‖)
          ≤ r_n * r_k / (d_k * (d_jk / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = 2 * r_n * r_k / (d_k * d_jk) := by ring
  have hsq_le : ‖(genSL2 D A hcard k).chi z‖ ^ 2 ≤ (2 * r_n * r_k / (d_k * d_jk)) ^ 2 := by
    have hnn := norm_nonneg ((genSL2 D A hcard k).chi z)
    nlinarith
  have hr'_inv : r_j / refImageRadius D A hcard k ≤ r_j * d_k ^ 2 / (r_n ^ 2 * r_k) := by
    simp only [refImageRadius]
    rw [div_div_eq_mul_div]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg r_k]) (by positivity)
  have hprod_le : ‖(genSL2 D A hcard k).chi z‖ ^ 2 * (r_j / refImageRadius D A hcard k) ≤
      4 * (r_k / d_jk) * (r_j / d_jk) := by
    calc
      ‖(genSL2 D A hcard k).chi z‖ ^ 2 * (r_j / refImageRadius D A hcard k)
          ≤ (2 * r_n * r_k / (d_k * d_jk)) ^ 2 * (r_j * d_k ^ 2 / (r_n ^ 2 * r_k)) :=
            mul_le_mul hsq_le hr'_inv (by positivity) (by positivity)
      _ = 4 * (r_k / d_jk) * (r_j / d_jk) := by
            field_simp [hrn_pos.ne', hrk_pos.ne', hdk_pos.ne', hdjk_pos.ne']
            ring
  have hrk_ρ : r_k / d_jk ≤ Real.sqrt ρ / 4 := (div_le_iff₀ hdjk_pos).mpr <| by
    simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard k)
      (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
  have hrj_ρ : r_j / d_jk ≤ Real.sqrt ρ / 4 := (div_le_iff₀ hdjk_pos).mpr <| by
    simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard j)
      (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
  have h4 : 4 * (r_k / d_jk) * (r_j / d_jk) ≤ 4 * (Real.sqrt ρ / 4) * (Real.sqrt ρ / 4) :=
    mul_le_mul (by linarith) hrj_ρ (by positivity) (by positivity)
  have hfin : 4 * (Real.sqrt ρ / 4) * (Real.sqrt ρ / 4) ≤ ρ := by
    nlinarith [hsqrt_sq, hsep.rho_pos]
  exact hprod_le.trans (h4.trans hfin)

private lemma weighted_chi_sq_le_rho_tt {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k j : Fin (A.card - 1)) {z : ℂ}
    (hz : z ∈ closedBall (refImageCenter D A hcard j) (refImageRadius D A hcard j)) :
    ‖(genSL2 D A hcard k).chi z‖ ^ 2 *
        (refImageRadius D A hcard j / refImageRadius D A hcard k) ≤ ρ := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_j := D.center (activeIdx A hcard j)
  set r_j := D.radius (activeIdx A hcard j)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set d_k := ‖z_k - z_n‖
  set d_j := ‖z_j - z_n‖
  have hrk_pos : 0 < r_k := D.radius_pos _
  have hrj_pos : 0 < r_j := D.radius_pos _
  have hrn_pos : 0 < r_n := D.radius_pos _
  have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
  have hdj_pos : 0 < d_j := center_dist_pos D A hcard j
  have hα_k : 0 < d_k ^ 2 - r_k ^ 2 := center_dist_sq_sub_radius_sq_pos D A hcard k
  have hα_j : 0 < d_j ^ 2 - r_j ^ 2 := center_dist_sq_sub_radius_sq_pos D A hcard j
  have hr'_j_pos : 0 < refImageRadius D A hcard j := refImageRadius_pos D A hcard j
  have hr'_k_pos : 0 < refImageRadius D A hcard k := refImageRadius_pos D A hcard k
  have hsqrt_sq : Real.sqrt ρ ^ 2 = ρ := Real.sq_sqrt hsep.rho_pos.le
  have hrk_8 : r_k ≤ (1 / 8) * d_k := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  have hrj_8 : r_j ≤ (1 / 8) * d_j := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard j)
      (activeIdx_mem A hcard j) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard j)
  have hrn_8k : r_n ≤ (1 / 8) * d_k := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  have hrn_8j : r_n ≤ (1 / 8) * d_j := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
      (activeIdx_mem A hcard j) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard j)
  have hα_j_ge : d_j ^ 2 / 2 ≤ d_j ^ 2 - r_j ^ 2 := by nlinarith
  have hz_ref : ‖z - z_n‖ < r_n := by
    have := refImage_subset_ball_ref D A hcard j hz
    rwa [mem_ball, dist_eq_norm] at this
  have hpole_norm : ‖circleInv z_k r_k z_n - z_k‖ = r_k ^ 2 / d_k := by
    rw [norm_circleInv_sub, norm_sub_rev]
  have hpole_le : r_k ^ 2 / d_k ≤ (1 / 64) * d_k := by
    rw [div_le_iff₀ hdk_pos]; nlinarith
  have hdist_ge : d_k / 2 ≤ ‖z - circleInv z_k r_k z_n‖ := by
    have h1 := dist_triangle z_n z (circleInv z_k r_k z_n)
    have h2 := dist_triangle z_n (circleInv z_k r_k z_n) z_k
    rw [dist_comm z_n z] at h1
    rw [dist_comm z_n z_k] at h2
    simp only [dist_eq_norm] at h1 h2
    linarith
  have hchi_le : ‖(genSL2 D A hcard k).chi z‖ ≤ 2 * r_n * r_k / d_k ^ 2 := by
    rw [norm_chi_genSL2]
    have hden_ge : d_k * (d_k / 2) ≤ d_k * ‖z - circleInv z_k r_k z_n‖ :=
      mul_le_mul_of_nonneg_left hdist_ge hdk_pos.le
    calc
      r_n * r_k / (d_k * ‖z - circleInv z_k r_k z_n‖)
          ≤ r_n * r_k / (d_k * (d_k / 2)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ = 2 * r_n * r_k / d_k ^ 2 := by ring
  have hsq_le : ‖(genSL2 D A hcard k).chi z‖ ^ 2 ≤ (2 * r_n * r_k / d_k ^ 2) ^ 2 := by
    have hnn := norm_nonneg ((genSL2 D A hcard k).chi z)
    nlinarith
  have hr'_rat : refImageRadius D A hcard j / refImageRadius D A hcard k ≤
      2 * r_j * d_k ^ 2 / (r_k * d_j ^ 2) := by
    simp only [refImageRadius]
    have hEq : (r_n ^ 2 * r_j / (d_j ^ 2 - r_j ^ 2)) / (r_n ^ 2 * r_k / (d_k ^ 2 - r_k ^ 2)) =
        r_j * (d_k ^ 2 - r_k ^ 2) / (r_k * (d_j ^ 2 - r_j ^ 2)) := by
      field_simp [hrn_pos.ne', hrk_pos.ne', hα_j.ne', hα_k.ne']
    rw [hEq]
    calc
      r_j * (d_k ^ 2 - r_k ^ 2) / (r_k * (d_j ^ 2 - r_j ^ 2))
          ≤ r_j * d_k ^ 2 / (r_k * (d_j ^ 2 / 2)) :=
            div_le_div₀ (by positivity) (by nlinarith [sq_nonneg r_k])
              (by positivity) (mul_le_mul_of_nonneg_left hα_j_ge hrk_pos.le)
      _ = 2 * r_j * d_k ^ 2 / (r_k * d_j ^ 2) := by ring
  have hprod_le : ‖(genSL2 D A hcard k).chi z‖ ^ 2 *
      (refImageRadius D A hcard j / refImageRadius D A hcard k) ≤
      8 * (r_n / d_k) * (r_n / d_j) * (r_k / d_k) * (r_j / d_j) := by
    calc
      ‖(genSL2 D A hcard k).chi z‖ ^ 2 *
          (refImageRadius D A hcard j / refImageRadius D A hcard k)
          ≤ (2 * r_n * r_k / d_k ^ 2) ^ 2 * (2 * r_j * d_k ^ 2 / (r_k * d_j ^ 2)) :=
            mul_le_mul hsq_le hr'_rat (by positivity) (by positivity)
      _ = 8 * (r_n / d_k) * (r_n / d_j) * (r_k / d_k) * (r_j / d_j) := by
            field_simp [hrk_pos.ne', hdk_pos.ne', hdj_pos.ne']
            ring
  have hrk_ρ : r_k / d_k ≤ Real.sqrt ρ / 4 := (div_le_iff₀ hdk_pos).mpr <| by
    simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard k)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  have hrj_ρ : r_j / d_j ≤ Real.sqrt ρ / 4 := (div_le_iff₀ hdj_pos).mpr <| by
    simpa [dist_eq_norm] using hsep.radius_le_sqrt_rho_div_four_dist (activeIdx_mem A hcard j)
      (activeIdx_mem A hcard j) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard j)
  have hrn_k1 : r_n / d_k ≤ 1 := (div_le_iff₀ hdk_pos).mpr (by linarith)
  have hrn_j1 : r_n / d_j ≤ 1 := (div_le_iff₀ hdj_pos).mpr (by linarith)
  have h8 : 8 * (r_n / d_k) * (r_n / d_j) * (r_k / d_k) * (r_j / d_j) ≤
      8 * 1 * 1 * (Real.sqrt ρ / 4) * (Real.sqrt ρ / 4) := by
    have h1 : 8 * (r_n / d_k) ≤ 8 * 1 := by linarith
    have h2 : 8 * (r_n / d_k) * (r_n / d_j) ≤ 8 * 1 * 1 :=
      mul_le_mul h1 hrn_j1 (by positivity) (by norm_num)
    have h3 : 8 * (r_n / d_k) * (r_n / d_j) * (r_k / d_k) ≤ 8 * 1 * 1 * (Real.sqrt ρ / 4) :=
      mul_le_mul h2 hrk_ρ (by positivity) (by norm_num)
    exact mul_le_mul h3 hrj_ρ (by positivity) (by positivity)
  have hfin : 8 * 1 * 1 * (Real.sqrt ρ / 4) * (Real.sqrt ρ / 4) ≤ ρ := by
    nlinarith [hsqrt_sq, hsep.rho_pos]
  exact hprod_le.trans (h8.trans hfin)

/-- **Weighted One-Step Contraction**: under `IsSchottkySeparated D A hcard ρ`, for every
non-cancelling pair `s₂ ≠ s₁.inv` and every `z ∈ schottkyDisk s₂`,
`‖chi (evalGen s₁) z‖² * (schottkyRadius s₂ / schottkyRadius s₁) ≤ ρ`. -/
lemma weighted_chi_sq_le_rho {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {s₁ s₂ : SignedGen (A.card - 1)} (hne : s₂ ≠ s₁.inv) {z : ℂ}
    (hz : z ∈ schottkyDisk D A hcard s₂) :
    ‖(evalGen D A hcard s₁).chi z‖ ^ 2 *
        (schottkyRadius D A hcard s₂ / schottkyRadius D A hcard s₁) ≤ ρ := by
  rcases s₁ with ⟨k, b₁⟩
  rcases s₂ with ⟨j, b₂⟩
  cases b₁ <;> cases b₂
  · exact weighted_chi_sq_le_rho_ff hsep k j hz
  · exact weighted_chi_sq_le_rho_ft hsep (fun h => hne (by subst h; rfl)) hz
  · exact weighted_chi_sq_le_rho_tf hsep (fun h => hne (by subst h; rfl)) hz
  · exact weighted_chi_sq_le_rho_tt hsep k j hz

/-! ### Telescoping Geometric Contraction, Open-Neighborhood Extension, and Summability -/

/-- Weighted telescoping contraction on reduced words starting from any disjoint Schottky disk. -/
lemma evalList_weighted_chi_sq_of_mem_disk {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) :
    ∀ (l : List (SignedGen (A.card - 1))) (s₁ s_last s_prev : SignedGen (A.card - 1)),
      IsReduced l → l.head? = some s₁ → l.getLast? = some s_last → s_prev ≠ s_last.inv →
      ∀ {z : ℂ}, z ∈ schottkyDisk D A hcard s_prev →
        ‖(evalList D A hcard l).chi z‖ ^ 2 *
          (schottkyRadius D A hcard s_prev / schottkyRadius D A hcard s₁) ≤ ρ ^ l.length
  | [], _, _, _, _, hhead, _, _, _, _ => by simp at hhead
  | [s], s₁, s_last, s_prev, _, hhead, hlast, hne, z, hz => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hhead; subst hlast
    simp only [evalList, mul_one, List.length_singleton, pow_one]
    exact weighted_chi_sq_le_rho hsep hne hz
  | s :: t :: rest, s₁, s_last, s_prev, hred, hhead, hlast, hne, z, hz => by
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hlast_tail : (t :: rest).getLast? = some s_last := by simpa using hlast
    have hz_not : z ∉ schottkyDisk D A hcard s_last.inv :=
      Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne) hz
    have hpp := evalList_ping_pong D A hcard (t :: rest) t s_last hred.2 rfl hlast_tail hz_not
    have ih := evalList_weighted_chi_sq_of_mem_disk hsep (t :: rest) t s_last s_prev
      hred.2 rfl hlast_tail hne hz
    have hstep := weighted_chi_sq_le_rho hsep (s₁ := s) (s₂ := t)
      (fun h => hred.1 (SignedGen.eq_inv_iff.mpr h.symm)) (ball_subset_closedBall hpp.2)
    have hchi_mul : (evalList D A hcard (s :: t :: rest)).chi z =
        (evalGen D A hcard s).chi ((evalList D A hcard (t :: rest)).act z) *
          (evalList D A hcard (t :: rest)).chi z := by
      change (evalGen D A hcard s * evalList D A hcard (t :: rest)).chi z = _
      exact MobiusSL2.chi_mul _ _ hpp.1
    have hrt : schottkyRadius D A hcard t ≠ 0 := (schottkyRadius_pos D A hcard t).ne'
    have hrearr :
        ‖(evalList D A hcard (s :: t :: rest)).chi z‖ ^ 2 *
            (schottkyRadius D A hcard s_prev / schottkyRadius D A hcard s) =
          (‖(evalGen D A hcard s).chi ((evalList D A hcard (t :: rest)).act z)‖ ^ 2 *
            (schottkyRadius D A hcard t / schottkyRadius D A hcard s)) *
          (‖(evalList D A hcard (t :: rest)).chi z‖ ^ 2 *
            (schottkyRadius D A hcard s_prev / schottkyRadius D A hcard t)) := by
      rw [hchi_mul, norm_mul, mul_pow]
      field_simp [hrt]
    rw [hrearr, List.length_cons, pow_succ' ρ]
    have hnn1 : 0 ≤ ‖(evalList D A hcard (t :: rest)).chi z‖ ^ 2 *
        (schottkyRadius D A hcard s_prev / schottkyRadius D A hcard t) :=
      mul_nonneg (sq_nonneg _)
        (div_nonneg (schottkyRadius_pos D A hcard s_prev).le (schottkyRadius_pos D A hcard t).le)
    exact mul_le_mul hstep ih hnn1 hsep.rho_pos.le

/-- Distance from the pole `σ_ref(z_k)` of `(genSL2 k)⁻¹` to the center `z'_k` of `D'_k`. -/
lemma norm_refImageCenter_sub_circleInv_center {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    ‖refImageCenter D A hcard k -
        circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
          (D.center (activeIdx A hcard k))‖ =
      refImageRadius D A hcard k *
        (D.radius (activeIdx A hcard k) /
          ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set u := z_k - z_n
  set d := ‖u‖
  have hd : 0 < d := center_dist_pos D A hcard k
  have hα : 0 < d ^ 2 - r_k ^ 2 := center_dist_sq_sub_radius_sq_pos D A hcard k
  have hu_conj : u * starRingEnd ℂ u = ((d ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hconj_ne : starRingEnd ℂ u ≠ 0 := by
    rw [map_ne_zero]
    exact norm_ne_zero_iff.mp hd.ne'
  have hinv_u : ((r_n ^ 2 : ℝ) : ℂ) / starRingEnd ℂ u = ((r_n ^ 2 / d ^ 2 : ℝ) : ℂ) * u := by
    rw [Complex.ofReal_div, div_eq_iff hconj_ne]
    calc
      ((r_n ^ 2 : ℝ) : ℂ) = ((r_n ^ 2 : ℝ) : ℂ) / ((d ^ 2 : ℝ) : ℂ) * ((d ^ 2 : ℝ) : ℂ) := by
        rw [div_mul_cancel₀]
        exact_mod_cast pow_ne_zero 2 hd.ne'
      _ = ((r_n ^ 2 : ℝ) : ℂ) / ((d ^ 2 : ℝ) : ℂ) * (u * starRingEnd ℂ u) := by rw [hu_conj]
      _ = ((r_n ^ 2 : ℝ) : ℂ) / ((d ^ 2 : ℝ) : ℂ) * u * starRingEnd ℂ u := by ring
  have hdiff : refImageCenter D A hcard k - circleInv z_n r_n z_k =
      ((r_n ^ 2 * r_k ^ 2 / (d ^ 2 * (d ^ 2 - r_k ^ 2)) : ℝ) : ℂ) * u := by
    simp only [refImageCenter, circleInv]
    change z_n + ((r_n ^ 2 / (d ^ 2 - r_k ^ 2) : ℝ) : ℂ) * u -
        (z_n + ((r_n ^ 2 : ℝ) : ℂ) / starRingEnd ℂ u) = _
    rw [hinv_u]
    have hcoeff : r_n ^ 2 / (d ^ 2 - r_k ^ 2) - r_n ^ 2 / d ^ 2 =
        r_n ^ 2 * r_k ^ 2 / (d ^ 2 * (d ^ 2 - r_k ^ 2)) := by
      field_simp [hd.ne', hα.ne']
      ring
    calc
      z_n + ((r_n ^ 2 / (d ^ 2 - r_k ^ 2) : ℝ) : ℂ) * u -
          (z_n + ((r_n ^ 2 / d ^ 2 : ℝ) : ℂ) * u)
          = (((r_n ^ 2 / (d ^ 2 - r_k ^ 2) - r_n ^ 2 / d ^ 2 : ℝ) : ℂ)) * u := by
            push_cast; ring
      _ = ((r_n ^ 2 * r_k ^ 2 / (d ^ 2 * (d ^ 2 - r_k ^ 2)) : ℝ) : ℂ) * u := by rw [hcoeff]
  rw [hdiff, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  simp only [refImageRadius]
  change r_n ^ 2 * r_k ^ 2 / (d ^ 2 * (d ^ 2 - r_k ^ 2)) * d =
    r_n ^ 2 * r_k / (d ^ 2 - r_k ^ 2) * (r_k / d)
  field_simp [hd.ne', hα.ne']

/-- Explicit one-step uniform upper bound on `‖chi (evalGen s) z‖` outside the `(7/8)`-disk. -/
def stepChiBound {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (s : SignedGen (A.card - 1)) : ℝ :=
  (4 * D.radius (refIdx A hcard) * D.radius (activeIdx A hcard s.1)) /
    (‖D.center (activeIdx A hcard s.1) - D.center (refIdx A hcard)‖ *
      schottkyRadius D A hcard s.inv)

lemma stepChiBound_pos {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (s : SignedGen (A.card - 1)) : 0 < stepChiBound D A hcard s := by
  simp only [stepChiBound]
  have h1 := D.radius_pos (refIdx A hcard)
  have h2 := D.radius_pos (activeIdx A hcard s.1)
  have h3 := center_dist_pos D A hcard s.1
  have h4 := schottkyRadius_pos D A hcard s.inv
  positivity

/-- Uniform one-step nonvanishing, `‖chi‖` bound, and separation from all other Schottky disks
on the `(7/8)`-enlarged exterior `(closedBall (c(s.inv)) ((7/8) * R(s.inv)))ᶜ`. -/
lemma evalGen_on_scaled_compl {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (s : SignedGen (A.card - 1)) {z : ℂ}
    (hz : z ∉ closedBall (schottkyCenter D A hcard s.inv)
      ((7 / 8) * schottkyRadius D A hcard s.inv)) :
    (evalGen D A hcard s).denom z ≠ 0 ∧
    ‖(evalGen D A hcard s).chi z‖ ≤ stepChiBound D A hcard s ∧
    ∀ s' : SignedGen (A.card - 1), s' ≠ s →
      (evalGen D A hcard s).act z ∉ schottkyDisk D A hcard s' := by
  rcases s with ⟨k, b⟩
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set d_k := ‖z_k - z_n‖
  have hrk_pos : 0 < r_k := D.radius_pos _
  have hrn_pos : 0 < r_n := D.radius_pos _
  have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
  have hα_k : 0 < d_k ^ 2 - r_k ^ 2 := center_dist_sq_sub_radius_sq_pos D A hcard k
  have hrk_8 : r_k ≤ (1 / 8) * d_k := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  have hrn_8 : r_n ≤ (1 / 8) * d_k := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  cases b
  · -- s = (k, false), s.inv = (k, true)
    have hr'_pos : 0 < refImageRadius D A hcard k := refImageRadius_pos D A hcard k
    have hz_gt : (7 / 8) * refImageRadius D A hcard k < ‖z - refImageCenter D A hcard k‖ := by
      simpa [schottkyCenter, schottkyRadius, SignedGen.inv, mem_closedBall, dist_eq_norm,
        not_le] using hz
    have hpole_dist : ‖refImageCenter D A hcard k - circleInv z_n r_n z_k‖ ≤
        (1 / 8) * refImageRadius D A hcard k := by
      rw [norm_refImageCenter_sub_circleInv_center]
      have hrat : r_k / d_k ≤ 1 / 8 := (div_le_iff₀ hdk_pos).mpr (by linarith)
      nlinarith
    have hz_pole : (1 / 4) * refImageRadius D A hcard k ≤ ‖z - circleInv z_n r_n z_k‖ := by
      have htri := dist_triangle z (circleInv z_n r_n z_k) (refImageCenter D A hcard k)
      rw [dist_comm (circleInv z_n r_n z_k) (refImageCenter D A hcard k)] at htri
      simp only [dist_eq_norm] at htri
      linarith
    have hden_ne : (evalGen D A hcard (k, false)).denom z ≠ 0 := by
      simp only [evalGen, Bool.false_eq_true, ↓reduceIte]
      intro h0
      have hchi0 : ‖(genSL2 D A hcard k)⁻¹.chi z‖ = 0 := by
        change ‖((genSL2 D A hcard k)⁻¹.denom z)⁻¹‖ = 0
        rw [h0, inv_zero, norm_zero]
      rw [norm_chi_genSL2_inv] at hchi0
      have hdist_pos : 0 < ‖z - circleInv z_n r_n z_k‖ := by linarith
      have hpos : 0 < r_n * r_k / (d_k * ‖z - circleInv z_n r_n z_k‖) := by positivity
      linarith
    have hchi_le : ‖(evalGen D A hcard (k, false)).chi z‖ ≤ stepChiBound D A hcard (k, false) := by
      simp only [evalGen, stepChiBound, schottkyRadius, SignedGen.inv, Bool.not_false,
        Bool.false_eq_true, ↓reduceIte]
      rw [norm_chi_genSL2_inv]
      have hden_ge : d_k * ((1 / 4) * refImageRadius D A hcard k) ≤
          d_k * ‖z - circleInv z_n r_n z_k‖ :=
        mul_le_mul_of_nonneg_left hz_pole hdk_pos.le
      calc
        r_n * r_k / (d_k * ‖z - circleInv z_n r_n z_k‖)
            ≤ r_n * r_k / (d_k * ((1 / 4) * refImageRadius D A hcard k)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 4 * r_n * r_k / (d_k * refImageRadius D A hcard k) := by ring
    refine ⟨hden_ne, hchi_le, ?_⟩
    intro s' hs' hmem
    have hact_ball : ‖(evalGen D A hcard (k, false)).act z - z_k‖ < 2 * r_k := by
      simp only [evalGen, Bool.false_eq_true, ↓reduceIte] at hden_ne ⊢
      by_cases hzn : z = z_n
      · subst hzn; rw [act_genSL2_inv_refCenter, sub_self, norm_zero]; linarith
      · rw [act_genSL2_inv D A hcard k hzn hden_ne, norm_circleInv_sub]
        set u := circleInv z_n r_n z
        have hun : u ≠ z_n := circleInv_ne_center hrn_pos.ne' hzn
        by_cases huk : r_k ≤ ‖u - z_k‖
        · have hpos : 0 < ‖u - z_k‖ := lt_of_lt_of_le hrk_pos huk
          rw [div_lt_iff₀ hpos]; nlinarith
        · push Not at huk
          -- Use exact circle-inversion identity at u (σ_n u = z)
          have hEq := norm_circleInv_sub_refImageCenter_sq D A hcard k hun
          rw [circleInv_involutive hrn_pos.ne' hzn] at hEq
          have hun_le : ‖u - z_n‖ ≤ (9 / 8) * d_k := by
            have htri := dist_triangle u z_k z_n
            simp only [dist_eq_norm] at htri; linarith
          have hun_pos : 0 < ‖u - z_n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hun)
          have hα_ge : (63 / 64) * d_k ^ 2 ≤ d_k ^ 2 - r_k ^ 2 := by nlinarith
          have hlhs_ge : -(15 / 64) * refImageRadius D A hcard k ^ 2 <
              ‖z - refImageCenter D A hcard k‖ ^ 2 - refImageRadius D A hcard k ^ 2 := by
            nlinarith [norm_nonneg (z - refImageCenter D A hcard k)]
          rw [hEq] at hlhs_ge
          have hdiff_lt : r_k ^ 2 - ‖u - z_k‖ ^ 2 < (1 / 2) * r_k ^ 2 := by
            have hmul : (r_n ^ 4 / (‖u - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2))) * (r_k ^ 2 - ‖u - z_k‖ ^ 2) <
                (15 / 64) * (r_n ^ 2 * r_k / (d_k ^ 2 - r_k ^ 2)) ^ 2 := by
              change _ < (15 / 64) * refImageRadius D A hcard k ^ 2
              linarith
            have hcoef_pos : 0 < r_n ^ 4 / (‖u - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2)) := by positivity
            have hbound : r_k ^ 2 - ‖u - z_k‖ ^ 2 <
                (15 / 64) * r_k ^ 2 * (‖u - z_n‖ ^ 2 / (d_k ^ 2 - r_k ^ 2)) := by
              have hdiv : r_k ^ 2 - ‖u - z_k‖ ^ 2 <
                  ((15 / 64) * (r_n ^ 2 * r_k / (d_k ^ 2 - r_k ^ 2)) ^ 2) /
                    (r_n ^ 4 / (‖u - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2))) :=
                (lt_div_iff₀' hcoef_pos).mpr hmul
              have hsimp : ((15 / 64) * (r_n ^ 2 * r_k / (d_k ^ 2 - r_k ^ 2)) ^ 2) /
                  (r_n ^ 4 / (‖u - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2))) =
                  (15 / 64) * r_k ^ 2 * (‖u - z_n‖ ^ 2 / (d_k ^ 2 - r_k ^ 2)) := by
                field_simp [hrn_pos.ne', hα_k.ne', hun_pos.ne']
              rwa [hsimp] at hdiv
            have hrat_le : ‖u - z_n‖ ^ 2 / (d_k ^ 2 - r_k ^ 2) ≤ (81 / 63 : ℝ) := by
              rw [div_le_iff₀ hα_k]
              have hsq_u : ‖u - z_n‖ ^ 2 ≤ ((9 / 8) * d_k) ^ 2 := by nlinarith
              nlinarith
            nlinarith [sq_pos_of_pos hrk_pos]
          have huk_gt : (1 / 2) * r_k < ‖u - z_k‖ := by
            nlinarith [norm_nonneg (u - z_k)]
          have huk_pos : 0 < ‖u - z_k‖ := by linarith
          rw [div_lt_iff₀ huk_pos]; nlinarith
    -- Now ball z_k (2 * r_k) is disjoint from schottkyDisk s' for every s' ≠ (k, false)
    rcases s' with ⟨j, b'⟩
    cases b'
    · have hjk : j ≠ k := fun h => hs' (by subst h; rfl)
      simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
        mem_closedBall, dist_eq_norm] at hmem
      have hrk_8jk : r_k ≤ (1 / 8) * ‖D.center (activeIdx A hcard j) - z_k‖ := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
          (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
      have hrj_8jk : D.radius (activeIdx A hcard j) ≤ (1 / 8) * ‖D.center (activeIdx A hcard j) - z_k‖ := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard j)
          (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
      have htri := dist_triangle (D.center (activeIdx A hcard j))
        ((evalGen D A hcard (k, false)).act z) z_k
      rw [dist_comm (D.center (activeIdx A hcard j)) ((evalGen D A hcard (k, false)).act z)] at htri
      simp only [dist_eq_norm] at htri
      have hpos_d : 0 < ‖D.center (activeIdx A hcard j) - z_k‖ := by
        have h1 := D.disjoint (activeIdx A hcard j) (activeIdx A hcard k) (activeIdx_ne_of_ne A hcard hjk)
        rw [dist_eq_norm] at h1; linarith [D.radius_pos (activeIdx A hcard j)]
      linarith
    · have hmem_ref : (evalGen D A hcard (k, false)).act z ∈ ball z_n r_n :=
        refImage_subset_ball_ref D A hcard j hmem
      rw [mem_ball, dist_eq_norm] at hmem_ref
      have htri := dist_triangle z_k ((evalGen D A hcard (k, false)).act z) z_n
      rw [dist_comm z_k ((evalGen D A hcard (k, false)).act z)] at htri
      simp only [dist_eq_norm] at htri
      linarith
  · -- s = (k, true), s.inv = (k, false)
    have hz_gt : (7 / 8) * r_k < ‖z - z_k‖ := by
      simpa [schottkyCenter, schottkyRadius, SignedGen.inv, mem_closedBall, dist_eq_norm,
        not_le] using hz
    have hzk : z ≠ z_k := by
      intro h0; rw [h0, sub_self, norm_zero] at hz_gt; linarith
    have hpole_dist : ‖circleInv z_k r_k z_n - z_k‖ ≤ (1 / 8) * r_k := by
      rw [norm_circleInv_sub, norm_sub_rev, div_le_iff₀ hdk_pos]
      nlinarith
    have hz_pole : (1 / 4) * r_k ≤ ‖z - circleInv z_k r_k z_n‖ := by
      have htri := dist_triangle z (circleInv z_k r_k z_n) z_k
      simp only [dist_eq_norm] at htri
      linarith
    have hden_ne : (evalGen D A hcard (k, true)).denom z ≠ 0 := by
      simp only [evalGen, ↓reduceIte]
      intro h0
      have hchi0 : ‖(genSL2 D A hcard k).chi z‖ = 0 := by
        change ‖((genSL2 D A hcard k).denom z)⁻¹‖ = 0
        rw [h0, inv_zero, norm_zero]
      rw [norm_chi_genSL2] at hchi0
      have hdist_pos : 0 < ‖z - circleInv z_k r_k z_n‖ := by linarith
      have hpos : 0 < r_n * r_k / (d_k * ‖z - circleInv z_k r_k z_n‖) := by positivity
      linarith
    have hchi_le : ‖(evalGen D A hcard (k, true)).chi z‖ ≤ stepChiBound D A hcard (k, true) := by
      simp only [evalGen, stepChiBound, schottkyRadius, SignedGen.inv, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte]
      rw [norm_chi_genSL2]
      have hden_ge : d_k * ((1 / 4) * r_k) ≤ d_k * ‖z - circleInv z_k r_k z_n‖ :=
        mul_le_mul_of_nonneg_left hz_pole hdk_pos.le
      calc
        r_n * r_k / (d_k * ‖z - circleInv z_k r_k z_n‖)
            ≤ r_n * r_k / (d_k * ((1 / 4) * r_k)) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
        _ = 4 * r_n * r_k / (d_k * r_k) := by ring
    refine ⟨hden_ne, hchi_le, ?_⟩
    intro s' hs' hmem
    simp only [evalGen, ↓reduceIte] at hden_ne hmem
    rw [act_genSL2 D A hcard k hzk hden_ne] at hmem
    set u := circleInv z_k r_k z
    have hu_lt : ‖u - z_k‖ < 2 * r_k := by
      rw [norm_circleInv_sub, div_lt_iff₀ (by linarith)]
      nlinarith
    have hu_gt_ref : r_n < ‖u - z_n‖ := by
      have htri := dist_triangle z_k u z_n
      rw [dist_comm z_k u] at htri
      simp only [dist_eq_norm] at htri
      linarith
    rcases s' with ⟨j, b'⟩
    cases b'
    · -- s' = (j, false): σ_n u ∈ ball z_n r_n, disjoint from D_j
      have hlt_ref : ‖circleInv z_n r_n u - z_n‖ < r_n := circleInv_maps_ext_to_int hrn_pos hu_gt_ref
      simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
        mem_closedBall, dist_eq_norm] at hmem
      have hsep_j := D.disjoint (activeIdx A hcard j) (refIdx A hcard) (activeIdx_ne_refIdx A hcard j)
      have htri := dist_triangle (D.center (activeIdx A hcard j)) (circleInv z_n r_n u) z_n
      rw [dist_comm (D.center (activeIdx A hcard j)) (circleInv z_n r_n u)] at htri
      simp only [dist_eq_norm] at htri hsep_j
      linarith
    · -- s' = (j, true), j ≠ k: σ_n u ∈ D'_j ↔ u ∈ D_j, impossible since ‖u - z_k‖ < 2 * r_k
      have hjk : j ≠ k := fun h => hs' (by subst h; rfl)
      have hu_mem : u ∈ closedBall (D.center (activeIdx A hcard j)) (D.radius (activeIdx A hcard j)) :=
        (mem_closedBall_iff_circleInv_mem_refImage D A hcard j u).mpr hmem
      rw [mem_closedBall, dist_eq_norm] at hu_mem
      have hrk_8jk : r_k ≤ (1 / 8) * ‖D.center (activeIdx A hcard j) - z_k‖ := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
          (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
      have hrj_8jk : D.radius (activeIdx A hcard j) ≤ (1 / 8) * ‖D.center (activeIdx A hcard j) - z_k‖ := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard j)
          (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
      have htri := dist_triangle (D.center (activeIdx A hcard j)) u z_k
      rw [dist_comm (D.center (activeIdx A hcard j)) u] at htri
      simp only [dist_eq_norm] at htri
      have hpos_d : 0 < ‖D.center (activeIdx A hcard j) - z_k‖ := by
        have h1 := D.disjoint (activeIdx A hcard j) (activeIdx A hcard k) (activeIdx_ne_of_ne A hcard hjk)
        rw [dist_eq_norm] at h1; linarith [D.radius_pos (activeIdx A hcard j)]
      linarith

private lemma evalList_append {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (l₁ l₂ : List (SignedGen (A.card - 1))) :
    evalList D A hcard (l₁ ++ l₂) = evalList D A hcard l₁ * evalList D A hcard l₂ := by
  induction l₁ with
  | nil => simp [evalList]
  | cons s rest ih => simp only [List.cons_append, evalList, ih, mul_assoc]

private lemma isReduced_append_left {g : ℕ} :
    ∀ (l₁ l₂ : List (SignedGen g)), IsReduced (l₁ ++ l₂) → IsReduced l₁
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | _ :: _ :: _, _, h => ⟨h.1, isReduced_append_left _ _ h.2⟩

private lemma isReduced_append_right {g : ℕ} :
    ∀ (l₁ l₂ : List (SignedGen g)), IsReduced (l₁ ++ l₂) → IsReduced l₂
  | [], _, h => h
  | _ :: rest, l₂, h => isReduced_append_right rest l₂ (isReduced_tail h)

private lemma isReduced_append_boundary {g : ℕ} :
    ∀ (l₁ : List (SignedGen g)) (a : SignedGen g) (l₂ : List (SignedGen g)) (s : SignedGen g),
      IsReduced (l₁ ++ a :: l₂) → l₁.getLast? = some s → s ≠ a.inv
  | [], _, _, _, _, hlast => by simp at hlast
  | [x], _, _, s, hred, hlast => by
    simp only [List.getLast?_singleton, Option.some.injEq] at hlast
    subst hlast
    exact hred.1
  | _ :: y :: rest, a, l₂, s, hred, hlast => by
    exact isReduced_append_boundary (y :: rest) a l₂ s hred.2 (by simpa using hlast)

/-- **Uniform Geometric Derivative Contraction** under `IsSchottkySeparated D A hcard ρ`:
there exists `C₀ > 0` such that for every reduced word `γ : SWord (A.card - 1)` and every
`z` outside the `(7/8)`-shrunken disk of `s_last.inv` (in particular every `z ∉ schottkyDisk s_last.inv`,
every `z ∈ F_ext`, every `z ∈ extDomainScaled (7/8)`, and every `∂D_j`),
`(evalSL2 γ).denom z ≠ 0` and `‖chi (evalSL2 γ) z‖² ≤ C₀ * ρ ^ γ.length`. -/
theorem norm_chi_sq_evalSL2_le {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (γ : SWord (A.card - 1)) (z : ℂ),
        (∀ s_last, γ.1.getLast? = some s_last →
          z ∉ closedBall (schottkyCenter D A hcard s_last.inv)
            ((7 / 8) * schottkyRadius D A hcard s_last.inv)) →
        (evalSL2 D A hcard γ).denom z ≠ 0 ∧
        ‖(evalSL2 D A hcard γ).chi z‖ ^ 2 ≤ C₀ * ρ ^ γ.length := by
  have hg_pos : 0 < A.card - 1 := by omega
  let s₀ : SignedGen (A.card - 1) := (⟨0, hg_pos⟩, true)
  have huniv : (Finset.univ : Finset (SignedGen (A.card - 1))).Nonempty := ⟨s₀, Finset.mem_univ _⟩
  let R_max : ℝ := Finset.univ.sup' huniv (schottkyRadius D A hcard)
  let R_min : ℝ := Finset.univ.inf' huniv (schottkyRadius D A hcard)
  let M_step : ℝ := max 1 (Finset.univ.sup' huniv (stepChiBound D A hcard))
  have hR_min_pos : 0 < R_min := by
    rw [Finset.lt_inf'_iff]
    intro s _; exact schottkyRadius_pos D A hcard s
  have hR_le : ∀ s : SignedGen (A.card - 1), schottkyRadius D A hcard s ≤ R_max := fun s =>
    Finset.le_sup' (schottkyRadius D A hcard) (Finset.mem_univ s)
  have hR_ge : ∀ s : SignedGen (A.card - 1), R_min ≤ schottkyRadius D A hcard s := fun s =>
    Finset.inf'_le (schottkyRadius D A hcard) (Finset.mem_univ s)
  have hR_rat_ge_one : 1 ≤ R_max / R_min := by
    rw [one_le_div hR_min_pos]
    exact (hR_ge s₀).trans (hR_le s₀)
  have hM_ge_one : 1 ≤ M_step := le_max_left _ _
  have hM_ge : ∀ s : SignedGen (A.card - 1), stepChiBound D A hcard s ≤ M_step := fun s =>
    (Finset.le_sup' (stepChiBound D A hcard) (Finset.mem_univ s)).trans (le_max_right _ _)
  have hρ_pos : 0 < ρ := hsep.rho_pos
  have hρ_lt1 : ρ < 1 := lt_trans hsep.rho_lt_quarter (by norm_num)
  let C₀ : ℝ := (R_max / R_min) * M_step ^ 4 / ρ ^ 2
  have hC₀_pos : 0 < C₀ := by positivity
  refine ⟨C₀, hC₀_pos, fun γ z hz => ?_⟩
  rcases List.eq_nil_or_concat γ.1 with hnil | ⟨pref, s_last, hγ⟩
  · -- Length 0: γ = 1
    have hγ1 : γ = 1 := (SWord.eq_one_iff_val_nil γ).mpr hnil
    subst hγ1
    simp only [evalSL2_one, MobiusSL2.denom_one, ne_eq, one_ne_zero, not_false_eq_true,
      MobiusSL2.chi_one, norm_one, one_pow, SWord.length_one, pow_zero, mul_one, true_and]
    have hM4 : 1 ≤ M_step ^ 4 := one_le_pow₀ hM_ge_one
    have hnum : 1 ≤ (R_max / R_min) * M_step ^ 4 := by nlinarith
    have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
    rw [le_div_iff₀ (sq_pos_of_pos hρ_pos)]
    linarith
  · -- Nonempty: γ.1 = pref ++ [s_last]
    have hlast : γ.1.getLast? = some s_last := by
      rw [hγ, List.concat_eq_append, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]
      rfl
    have hz_last := hz s_last hlast
    have hstep_last := evalGen_on_scaled_compl hsep s_last hz_last
    have hchi_last_le : ‖(evalGen D A hcard s_last).chi z‖ ≤ M_step :=
      hstep_last.2.1.trans (hM_ge s_last)
    set w₁ := (evalGen D A hcard s_last).act z
    rcases List.eq_nil_or_concat pref with hpref_nil | ⟨pref', s_prev, hpref⟩
    · -- Length 1: γ.1 = [s_last]
      have hγ_eq : γ.1 = [s_last] := by rw [hγ, hpref_nil]; rfl
      have hlen : γ.length = 1 := by simp [SWord.length, hγ_eq]
      have heval : evalSL2 D A hcard γ = evalGen D A hcard s_last := by
        simp [evalSL2, hγ_eq, evalList]
      rw [heval, hlen, pow_one]
      refine ⟨hstep_last.1, ?_⟩
      have hsq : ‖(evalGen D A hcard s_last).chi z‖ ^ 2 ≤ M_step ^ 2 := by
        have hnn := norm_nonneg ((evalGen D A hcard s_last).chi z)
        nlinarith
      have hM_le : M_step ^ 2 ≤ M_step ^ 4 := pow_le_pow_right₀ hM_ge_one (by norm_num)
      have hC_ge : M_step ^ 4 ≤ C₀ * ρ := by
        have hEq : C₀ * ρ = (R_max / R_min) * M_step ^ 4 / ρ := by
          simp only [C₀]; field_simp [hρ_pos.ne']
        rw [hEq, le_div_iff₀ hρ_pos]
        nlinarith [pow_nonneg (show 0 ≤ M_step by linarith) 4]
      exact hsq.trans (hM_le.trans hC_ge)
    · -- Length ≥ 2: γ.1 = pref' ++ [s_prev, s_last]
      have hγ_app : γ.1 = pref' ++ [s_prev, s_last] := by
        rw [hγ, List.concat_eq_append, hpref, List.concat_eq_append, List.append_assoc]
        rfl
      have hred_all : IsReduced (pref' ++ [s_prev, s_last]) := hγ_app ▸ γ.2
      have hred_pair : IsReduced [s_prev, s_last] := isReduced_append_right pref' _ hred_all
      have hsp_ne : s_prev.inv ≠ s_last := fun h => hred_pair.1 (SignedGen.eq_inv_iff.mpr h)
      have hw₁_notDisk : w₁ ∉ schottkyDisk D A hcard s_prev.inv :=
        hstep_last.2.2 s_prev.inv hsp_ne
      have hw₁_notScaled : w₁ ∉ closedBall (schottkyCenter D A hcard s_prev.inv)
          ((7 / 8) * schottkyRadius D A hcard s_prev.inv) := fun h =>
        hw₁_notDisk (closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s_prev.inv]) h)
      have hstep_prev := evalGen_on_scaled_compl hsep s_prev hw₁_notScaled
      have hchi_prev_le : ‖(evalGen D A hcard s_prev).chi w₁‖ ≤ M_step :=
        hstep_prev.2.1.trans (hM_ge s_prev)
      have hpair_den : (evalGen D A hcard s_prev * evalGen D A hcard s_last).denom z ≠ 0 := by
        rw [MobiusSL2.denom_mul _ _ hstep_last.1]
        exact mul_ne_zero hstep_prev.1 hstep_last.1
      have hpair_chi : ‖(evalGen D A hcard s_prev * evalGen D A hcard s_last).chi z‖ ^ 2 ≤ M_step ^ 4 := by
        rw [MobiusSL2.chi_mul _ _ hstep_last.1, norm_mul, mul_pow]
        have h1 : ‖(evalGen D A hcard s_prev).chi w₁‖ ^ 2 ≤ M_step ^ 2 := by
          nlinarith [norm_nonneg ((evalGen D A hcard s_prev).chi w₁)]
        have h2 : ‖(evalGen D A hcard s_last).chi z‖ ^ 2 ≤ M_step ^ 2 := by
          nlinarith [norm_nonneg ((evalGen D A hcard s_last).chi z)]
        nlinarith [sq_nonneg ‖(evalGen D A hcard s_prev).chi w₁‖,
          sq_nonneg ‖(evalGen D A hcard s_last).chi z‖]
      cases hpref'_eq : pref' with
      | nil =>
        -- Length 2: γ.1 = [s_prev, s_last]
        have hγ2 : γ.1 = [s_prev, s_last] := by rw [hγ_app, hpref'_eq]; rfl
        have hlen : γ.length = 2 := by simp [SWord.length, hγ2]
        have heval : evalSL2 D A hcard γ = evalGen D A hcard s_prev * evalGen D A hcard s_last := by
          simp [evalSL2, hγ2, evalList]
        rw [heval, hlen]
        refine ⟨hpair_den, ?_⟩
        have hC2 : C₀ * ρ ^ 2 = (R_max / R_min) * M_step ^ 4 := by
          simp only [C₀]; exact div_mul_cancel₀ _ (pow_ne_zero 2 hρ_pos.ne')
        rw [hC2]
        have hM4_nn : 0 ≤ M_step ^ 4 := by positivity
        nlinarith
      | cons s₁ rest₁ =>
        -- Length ≥ 3: pref' = s₁ :: rest₁ nonempty
        have hpref'_ne : pref' ≠ [] := by rw [hpref'_eq]; exact List.cons_ne_nil _ _
        have hhead_p : pref'.head? = some s₁ := by rw [hpref'_eq]; rfl
        obtain ⟨s_pp, hlast_p⟩ := Option.ne_none_iff_exists'.mp
          (List.getLast?_eq_none_iff.not.mpr hpref'_ne)
        have hred_p : IsReduced pref' := isReduced_append_left pref' _ hred_all
        have hspp_ne : s_prev ≠ s_pp.inv := by
          have h := isReduced_append_boundary pref' s_prev [s_last] s_pp hred_all hlast_p
          exact fun heq => h (SignedGen.eq_inv_iff.mpr heq.symm)
        set w₂ := (evalGen D A hcard s_prev * evalGen D A hcard s_last).act z
        have hw₂_eq : w₂ = (evalGen D A hcard s_prev).act w₁ :=
          MobiusSL2.act_mul _ _ hstep_last.1
        have hw₂_mem : w₂ ∈ schottkyDisk D A hcard s_prev := by
          rw [hw₂_eq]
          exact ball_subset_closedBall (evalGen_maps_compl_to_ball D A hcard s_prev hw₁_notDisk)
        have hw₂_not : w₂ ∉ schottkyDisk D A hcard s_pp.inv :=
          Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hspp_ne) hw₂_mem
        have hpp_p := evalList_ping_pong D A hcard pref' s₁ s_pp hred_p hhead_p hlast_p hw₂_not
        have hw_contr := evalList_weighted_chi_sq_of_mem_disk hsep pref' s₁ s_pp s_prev
          hred_p hhead_p hlast_p hspp_ne hw₂_mem
        have hpref_chi_sq : ‖(evalList D A hcard pref').chi w₂‖ ^ 2 ≤
            (R_max / R_min) * ρ ^ pref'.length := by
          have hrat_pos : 0 < schottkyRadius D A hcard s_prev / schottkyRadius D A hcard s₁ :=
            div_pos (schottkyRadius_pos D A hcard s_prev) (schottkyRadius_pos D A hcard s₁)
          have h1 : ‖(evalList D A hcard pref').chi w₂‖ ^ 2 ≤
              ρ ^ pref'.length * (schottkyRadius D A hcard s₁ / schottkyRadius D A hcard s_prev) := by
            have hle := (le_div_iff₀ hrat_pos).mpr hw_contr
            rwa [div_div_eq_mul_div, mul_div_assoc] at hle
          have hR_max_nn : 0 ≤ R_max := le_trans hR_min_pos.le ((hR_ge s₀).trans (hR_le s₀))
          have hrat_le : schottkyRadius D A hcard s₁ / schottkyRadius D A hcard s_prev ≤
              R_max / R_min :=
            div_le_div₀ hR_max_nn (hR_le s₁) hR_min_pos (hR_ge s_prev)
          calc
            ‖(evalList D A hcard pref').chi w₂‖ ^ 2
                ≤ ρ ^ pref'.length * (schottkyRadius D A hcard s₁ / schottkyRadius D A hcard s_prev) := h1
            _ ≤ ρ ^ pref'.length * (R_max / R_min) :=
                mul_le_mul_of_nonneg_left hrat_le (pow_nonneg hρ_pos.le _)
            _ = (R_max / R_min) * ρ ^ pref'.length := mul_comm _ _
        have heval_γ : evalSL2 D A hcard γ =
            evalList D A hcard pref' * (evalGen D A hcard s_prev * evalGen D A hcard s_last) := by
          rw [evalSL2, hγ_app, evalList_append]
          simp [evalList]
        have hlen_γ : γ.length = pref'.length + 2 := by
          simp [SWord.length, hγ_app]
        rw [heval_γ, hlen_γ]
        refine ⟨?_, ?_⟩
        · rw [MobiusSL2.denom_mul _ _ hpair_den]
          exact mul_ne_zero hpp_p.1 hpair_den
        · rw [MobiusSL2.chi_mul _ _ hpair_den, norm_mul, mul_pow]
          have hmul_le : ‖(evalList D A hcard pref').chi w₂‖ ^ 2 *
              ‖(evalGen D A hcard s_prev * evalGen D A hcard s_last).chi z‖ ^ 2 ≤
              ((R_max / R_min) * ρ ^ pref'.length) * M_step ^ 4 :=
            mul_le_mul hpref_chi_sq hpair_chi (sq_nonneg _) (by positivity)
          have hC_eq : C₀ * ρ ^ (pref'.length + 2) = ((R_max / R_min) * ρ ^ pref'.length) * M_step ^ 4 := by
            simp only [C₀, pow_add]
            field_simp [hρ_pos.ne']
          linarith

/-- Uniform geometric bound for `‖chi (evalSL2 γ) z‖²` on `extDomainScaled (7/8)`. -/
lemma norm_chi_sq_evalSL2_le_on_extDomainScaled {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (γ : SWord (A.card - 1)) (z : ℂ), z ∈ extDomainScaled D A hcard (7 / 8) →
        (evalSL2 D A hcard γ).denom z ≠ 0 ∧
        ‖(evalSL2 D A hcard γ).chi z‖ ^ 2 ≤ C₀ * ρ ^ γ.length := by
  obtain ⟨C₀, hC₀, hbd⟩ := norm_chi_sq_evalSL2_le hsep
  refine ⟨C₀, hC₀, fun γ z hz => hbd γ z fun s_last _ hmem => ?_⟩
  exact hz (mem_iUnion.mpr ⟨s_last.inv, hmem⟩)

/-- Summability of `∑' γ, ‖chi (evalSL2 γ) z‖²` on `extDomainScaled (7/8)`. -/
theorem summable_norm_chi_sq_on_extDomainScaled {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (7 / 8)) :
    Summable (fun γ : SWord (A.card - 1) => ‖(evalSL2 D A hcard γ).chi z‖ ^ 2) := by
  obtain ⟨C₀, hC₀, hbd⟩ := norm_chi_sq_evalSL2_le_on_extDomainScaled hsep
  exact SWord.summable_of_geom_bound hC₀.le hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one
    (fun _ => sq_nonneg _) (fun γ => (hbd γ z hz).2)

/-- Summability of `∑' γ, ‖chi (evalSL2 γ) z‖` on `extDomainScaled (7/8)`. -/
theorem summable_norm_chi_on_extDomainScaled {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (7 / 8)) :
    Summable (fun γ : SWord (A.card - 1) => ‖(evalSL2 D A hcard γ).chi z‖) := by
  obtain ⟨C₀, hC₀, hbd⟩ := norm_chi_sq_evalSL2_le_on_extDomainScaled hsep
  refine SWord.summable_of_geom_bound (Real.sqrt_nonneg C₀) (Real.sqrt_nonneg ρ)
    hsep.nat_coeff_mul_sqrt_rho_lt_one (fun _ => norm_nonneg _) fun γ => ?_
  have hle := (hbd γ z hz).2
  have hsq : ‖(evalSL2 D A hcard γ).chi z‖ ^ 2 ≤ (Real.sqrt C₀ * Real.sqrt ρ ^ γ.length) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hC₀.le, ← pow_mul, mul_comm γ.length 2, pow_mul,
      Real.sq_sqrt hsep.rho_pos.le]
    exact hle
  nlinarith [norm_nonneg ((evalSL2 D A hcard γ).chi z),
    mul_nonneg (Real.sqrt_nonneg C₀) (pow_nonneg (Real.sqrt_nonneg ρ) γ.length)]

theorem summable_norm_chi_sq {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z : ℂ} (hz : z ∈ extDomain D A hcard) :
    Summable (fun γ : SWord (A.card - 1) => ‖(evalSL2 D A hcard γ).chi z‖ ^ 2) :=
  summable_norm_chi_sq_on_extDomainScaled hsep
    (extDomain_subset_extDomainScaled D A hcard (by norm_num) hz)

theorem summable_norm_chi {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z : ℂ} (hz : z ∈ extDomain D A hcard) :
    Summable (fun γ : SWord (A.card - 1) => ‖(evalSL2 D A hcard γ).chi z‖) :=
  summable_norm_chi_on_extDomainScaled hsep
    (extDomain_subset_extDomainScaled D A hcard (by norm_num) hz)

/-- Uniform convergence of `∑' γ, ‖chi (evalSL2 γ) z‖` on `extDomainScaled (7/8)`. -/
theorem tendstoUniformlyOn_tsum_norm_chi {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) :
    TendstoUniformlyOn
      (fun (s : Finset (SWord (A.card - 1))) (z : ℂ) => ∑ γ ∈ s, ‖(evalSL2 D A hcard γ).chi z‖)
      (fun z : ℂ => ∑' γ : SWord (A.card - 1), ‖(evalSL2 D A hcard γ).chi z‖)
      atTop (extDomainScaled D A hcard (7 / 8)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := norm_chi_sq_evalSL2_le_on_extDomainScaled hsep
  let u : SWord (A.card - 1) → ℝ := fun γ => Real.sqrt C₀ * Real.sqrt ρ ^ γ.length
  have hu : Summable u :=
    SWord.summable_of_geom_bound (Real.sqrt_nonneg C₀) (Real.sqrt_nonneg ρ)
      hsep.nat_coeff_mul_sqrt_rho_lt_one (fun _ => by positivity) (fun _ => le_rfl)
  refine tendstoUniformlyOn_tsum hu fun γ z hz => ?_
  rw [Real.norm_of_nonneg (norm_nonneg _)]
  have hsq : ‖(evalSL2 D A hcard γ).chi z‖ ^ 2 ≤ (u γ) ^ 2 := by
    dsimp only [u]
    rw [mul_pow, Real.sq_sqrt hC₀.le, ← pow_mul, mul_comm γ.length 2, pow_mul,
      Real.sq_sqrt hsep.rho_pos.le]
    exact (hbd γ z hz).2
  nlinarith [norm_nonneg ((evalSL2 D A hcard γ).chi z),
    show 0 ≤ u γ by positivity]

/-- Uniform convergence of `∑' γ, ‖chi (evalSL2 γ) z‖²` on `extDomainScaled (7/8)`. -/
theorem tendstoUniformlyOn_tsum_norm_chi_sq {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) :
    TendstoUniformlyOn
      (fun (s : Finset (SWord (A.card - 1))) (z : ℂ) => ∑ γ ∈ s, ‖(evalSL2 D A hcard γ).chi z‖ ^ 2)
      (fun z : ℂ => ∑' γ : SWord (A.card - 1), ‖(evalSL2 D A hcard γ).chi z‖ ^ 2)
      atTop (extDomainScaled D A hcard (7 / 8)) := by
  obtain ⟨C₀, hC₀, hbd⟩ := norm_chi_sq_evalSL2_le_on_extDomainScaled hsep
  let u : SWord (A.card - 1) → ℝ := fun γ => C₀ * ρ ^ γ.length
  have hu : Summable u :=
    SWord.summable_of_geom_bound hC₀.le hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one
      (fun _ => mul_nonneg hC₀.le (pow_nonneg hsep.rho_pos.le _)) (fun _ => le_rfl)
  refine tendstoUniformlyOn_tsum hu fun γ z hz => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (hbd γ z hz).2

/-! ### `(3/4)`-Barrier Bounds for Poles and Domain Inclusions -/

/-- Under `IsSchottkySeparated`, `σ_ref` maps `closedBall z_k ((1/2) * r_k)` into
`closedBall z'_k ((3/4) * r'_k)`. -/
lemma circleInv_ref_maps_half_disk_to_three_quarters {n : ℕ} {D : DiskFamily n}
    {A : Finset (Fin n)} {hcard : 2 ≤ A.card} {ρ : ℝ}
    (hsep : IsSchottkySeparated D A hcard ρ) (k : Fin (A.card - 1)) {u : ℂ}
    (hu : ‖u - D.center (activeIdx A hcard k)‖ ≤ (1 / 2) * D.radius (activeIdx A hcard k)) :
    ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) u -
        refImageCenter D A hcard k‖ ≤ (3 / 4) * refImageRadius D A hcard k := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set d_k := ‖z_k - z_n‖
  have hrk_pos : 0 < r_k := D.radius_pos _
  have hrn_pos : 0 < r_n := D.radius_pos _
  have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
  have hα_k : 0 < d_k ^ 2 - r_k ^ 2 := center_dist_sq_sub_radius_sq_pos D A hcard k
  have hr'_pos : 0 < refImageRadius D A hcard k := refImageRadius_pos D A hcard k
  have hrk_8 : r_k ≤ (1 / 8) * d_k := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  have hu_ne : u ≠ z_n := by
    intro h0
    rw [h0, norm_sub_rev] at hu
    linarith
  have hun_pos : 0 < ‖u - z_n‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hu_ne)
  have hun_le : ‖u - z_n‖ ≤ (9 / 8) * d_k := by
    have htri := dist_triangle u z_k z_n
    simp only [dist_eq_norm] at htri
    linarith
  have hEq := norm_circleInv_sub_refImageCenter_sq D A hcard k hu_ne
  have hα_ge : (63 / 64) * d_k ^ 2 ≤ d_k ^ 2 - r_k ^ 2 := by nlinarith
  have hnum_ge : (3 / 4) * r_k ^ 2 ≤ r_k ^ 2 - ‖u - z_k‖ ^ 2 := by
    nlinarith [norm_nonneg (u - z_k)]
  have hrat_ge : (7 / 12 : ℝ) ≤ (3 / 4) * (d_k ^ 2 - r_k ^ 2) / ‖u - z_n‖ ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hun_pos)]
    have hsq_u : ‖u - z_n‖ ^ 2 ≤ ((9 / 8) * d_k) ^ 2 := by nlinarith
    nlinarith
  have hdiff_ge : (7 / 16) * refImageRadius D A hcard k ^ 2 ≤
      refImageRadius D A hcard k ^ 2 -
        ‖circleInv z_n r_n u - refImageCenter D A hcard k‖ ^ 2 := by
    have h1 : refImageRadius D A hcard k ^ 2 -
        ‖circleInv z_n r_n u - refImageCenter D A hcard k‖ ^ 2 =
        (r_n ^ 4 / (‖u - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2))) * (r_k ^ 2 - ‖u - z_k‖ ^ 2) := by
      linarith
    rw [h1]
    have hstep1 : (r_n ^ 4 / (‖u - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2))) * ((3 / 4) * r_k ^ 2) ≤
        (r_n ^ 4 / (‖u - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2))) * (r_k ^ 2 - ‖u - z_k‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hnum_ge (by positivity)
    have hstep2 : (r_n ^ 4 / (‖u - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2))) * ((3 / 4) * r_k ^ 2) =
        refImageRadius D A hcard k ^ 2 * ((3 / 4) * (d_k ^ 2 - r_k ^ 2) / ‖u - z_n‖ ^ 2) := by
      change (r_n ^ 4 / (‖u - z_n‖ ^ 2 * (d_k ^ 2 - r_k ^ 2))) * ((3 / 4) * r_k ^ 2) =
        (r_n ^ 2 * r_k / (d_k ^ 2 - r_k ^ 2)) ^ 2 * ((3 / 4) * (d_k ^ 2 - r_k ^ 2) / ‖u - z_n‖ ^ 2)
      field_simp [hun_pos.ne', hα_k.ne']
    rw [hstep2] at hstep1
    nlinarith [sq_pos_of_pos hr'_pos]
  nlinarith [norm_nonneg (circleInv z_n r_n u - refImageCenter D A hcard k)]

lemma repPt_mem_half_disk {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)} {hcard : 2 ≤ A.card}
    {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) (k : Fin (A.card - 1)) :
    ‖repPt D A hcard k - D.center (activeIdx A hcard k)‖ ≤
      (1 / 2) * D.radius (activeIdx A hcard k) := by
  set z_k := D.center (activeIdx A hcard k)
  set r_k := D.radius (activeIdx A hcard k)
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set d := ‖z_k - z_n‖
  have hd : 0 < d := center_dist_pos D A hcard k
  have hrk : 0 < r_k := D.radius_pos _
  have hrn : 0 < r_n := D.radius_pos _
  have hrk_8 : r_k ≤ (1 / 8) * d := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  have hrn_8 : r_n ≤ (1 / 8) * d := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  have hq := fixParam_quad D A hcard k (1 - r_k / (2 * d))
  have hneg : d ^ 2 * (1 - r_k / (2 * d)) ^ 2 - (d ^ 2 - r_k ^ 2 + r_n ^ 2) * (1 - r_k / (2 * d)) + r_n ^ 2 < 0 := by
    have hEq : d ^ 2 * (1 - r_k / (2 * d)) ^ 2 - (d ^ 2 - r_k ^ 2 + r_n ^ 2) * (1 - r_k / (2 * d)) + r_n ^ 2 =
        (r_k / (4 * d)) * (-2 * d ^ 2 + 5 * r_k * d - 2 * r_k ^ 2 + 2 * r_n ^ 2) := by
      field_simp [hd.ne']; ring
    rw [hEq]
    have hfac : -2 * d ^ 2 + 5 * r_k * d - 2 * r_k ^ 2 + 2 * r_n ^ 2 < 0 := by nlinarith
    exact mul_neg_of_pos_of_neg (div_pos hrk (by positivity)) hfac
  rw [hq] at hneg
  have hrep_gt : 1 - r_k / (2 * d) < repParam D A hcard k := by
    have hlt := attParam_lt_repParam D A hcard k
    by_contra hge
    push Not at hge
    have h1 : 0 ≤ (1 - r_k / (2 * d)) - repParam D A hcard k := by linarith
    have h2 : 0 < (1 - r_k / (2 * d)) - attParam D A hcard k := by linarith
    have hprod : 0 ≤ d ^ 2 * ((1 - r_k / (2 * d)) - attParam D A hcard k) *
        ((1 - r_k / (2 * d)) - repParam D A hcard k) :=
      mul_nonneg (mul_nonneg (sq_nonneg d) h2.le) h1
    linarith
  have hlt1 := repParam_lt_one D A hcard k
  have hsub : repPt D A hcard k - z_k = -((1 - repParam D A hcard k : ℝ) : ℂ) * (z_k - z_n) := by
    simp only [repPt, z_k, z_n, Complex.ofReal_sub, Complex.ofReal_one]; ring
  rw [hsub, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have h1 : (1 - repParam D A hcard k) * d ≤ (r_k / (2 * d)) * d :=
    mul_le_mul_of_nonneg_right (by linarith) hd.le
  have h2 : (r_k / (2 * d)) * d = (1 / 2) * r_k := by field_simp [hd.ne']
  linarith

lemma repPt_mem_scaled_disk {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)} {hcard : 2 ≤ A.card}
    {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) (k : Fin (A.card - 1)) :
    repPt D A hcard k ∈ closedBall (schottkyCenter D A hcard (k, false))
      ((3 / 4) * schottkyRadius D A hcard (k, false)) := by
  simp only [schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte, mem_closedBall,
    dist_eq_norm]
  linarith [repPt_mem_half_disk hsep k, D.radius_pos (activeIdx A hcard k)]

lemma attPt_mem_scaled_disk {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)} {hcard : 2 ≤ A.card}
    {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) (k : Fin (A.card - 1)) :
    attPt D A hcard k ∈ closedBall (schottkyCenter D A hcard (k, true))
      ((3 / 4) * schottkyRadius D A hcard (k, true)) := by
  simp only [schottkyCenter, schottkyRadius, ↓reduceIte, mem_closedBall, dist_eq_norm]
  rw [← circleInv_ref_repPt D A hcard k]
  exact circleInv_ref_maps_half_disk_to_three_quarters hsep k (repPt_mem_half_disk hsep k)

/-- Under `IsSchottkySeparated`, every generator `evalGen s₁` maps every disjoint Schottky disk
`schottkyDisk s₂` (`s₂ ≠ s₁.inv`) into the `(3/4)`-shrunken disk of `s₁`. -/
lemma evalGen_maps_other_disk_to_scaled {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {s₁ s₂ : SignedGen (A.card - 1)} (hne : s₂ ≠ s₁.inv) {w : ℂ}
    (hw : w ∈ schottkyDisk D A hcard s₂) :
    (evalGen D A hcard s₁).act w ∈
      closedBall (schottkyCenter D A hcard s₁) ((3 / 4) * schottkyRadius D A hcard s₁) := by
  have hw_not : w ∉ schottkyDisk D A hcard s₁.inv :=
    Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne) hw
  have hden := evalGen_denom_ne_zero_of_notMem D A hcard s₁ hw_not
  have hdist_ge_2r : ∀ (k : Fin (A.card - 1)) (s : SignedGen (A.card - 1)),
      s ≠ (k, false) → ∀ u ∈ schottkyDisk D A hcard s,
        2 * D.radius (activeIdx A hcard k) ≤ ‖u - D.center (activeIdx A hcard k)‖ := by
    intro k s hs u hu
    rcases s with ⟨j, b⟩
    cases b
    · have hjk : j ≠ k := fun h => hs (by subst h; rfl)
      simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
        mem_closedBall, dist_eq_norm] at hu
      have hrk_8 : D.radius (activeIdx A hcard k) ≤
          (1 / 8) * ‖D.center (activeIdx A hcard j) - D.center (activeIdx A hcard k)‖ := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
          (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
      have hrj_8 : D.radius (activeIdx A hcard j) ≤
          (1 / 8) * ‖D.center (activeIdx A hcard j) - D.center (activeIdx A hcard k)‖ := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard j)
          (activeIdx_mem A hcard j) (activeIdx_mem A hcard k) (activeIdx_ne_of_ne A hcard hjk)
      have htri := dist_triangle (D.center (activeIdx A hcard j)) u (D.center (activeIdx A hcard k))
      rw [dist_comm (D.center (activeIdx A hcard j)) u] at htri
      simp only [dist_eq_norm] at htri
      linarith [D.radius_pos (activeIdx A hcard k)]
    · have hmem_ref : u ∈ ball (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) :=
        refImage_subset_ball_ref D A hcard j hu
      rw [mem_ball, dist_eq_norm] at hmem_ref
      have hrk_8 : D.radius (activeIdx A hcard k) ≤
          (1 / 8) * ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
          (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
      have hrn_8 : D.radius (refIdx A hcard) ≤
          (1 / 8) * ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖ := by
        simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
          (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
      have htri := dist_triangle (D.center (activeIdx A hcard k)) u (D.center (refIdx A hcard))
      rw [dist_comm (D.center (activeIdx A hcard k)) u] at htri
      simp only [dist_eq_norm] at htri
      linarith [D.radius_pos (activeIdx A hcard k)]
  rcases s₁ with ⟨k, b₁⟩
  cases b₁
  · -- s₁ = (k, false)
    simp only [evalGen, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
      mem_closedBall, dist_eq_norm] at hden ⊢
    have hwn : w ≠ D.center (refIdx A hcard) :=
      fun h => refCenter_notMem_schottkyDisk D A hcard s₂ (h ▸ hw)
    rw [act_genSL2_inv D A hcard k hwn hden, norm_circleInv_sub]
    have hu_mem : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w ∈
        schottkyDisk D A hcard s₂.inv :=
      (mem_schottkyDisk_iff_circleInv_mem_inv D A hcard s₂ w).mp hw
    have hs2_inv_ne : s₂.inv ≠ (k, false) := fun h => hne (SignedGen.eq_inv_iff.mpr h)
    have hge := hdist_ge_2r k s₂.inv hs2_inv_ne _ hu_mem
    have hpos : 0 < ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w -
        D.center (activeIdx A hcard k)‖ := lt_of_lt_of_le (by linarith [D.radius_pos (activeIdx A hcard k)]) hge
    rw [div_le_iff₀ hpos]
    nlinarith [D.radius_pos (activeIdx A hcard k)]
  · -- s₁ = (k, true)
    simp only [evalGen, schottkyCenter, schottkyRadius, ↓reduceIte, mem_closedBall, dist_eq_norm] at hden ⊢
    have hge := hdist_ge_2r k s₂ hne w hw
    have hwk : w ≠ D.center (activeIdx A hcard k) := by
      intro h0; rw [h0, sub_self, norm_zero] at hge; linarith [D.radius_pos (activeIdx A hcard k)]
    rw [act_genSL2 D A hcard k hwk hden]
    refine circleInv_ref_maps_half_disk_to_three_quarters hsep k ?_
    rw [norm_circleInv_sub]
    have hpos : 0 < ‖w - D.center (activeIdx A hcard k)‖ :=
      lt_of_lt_of_le (by linarith [D.radius_pos (activeIdx A hcard k)]) hge
    rw [div_le_iff₀ hpos]
    nlinarith [D.radius_pos (activeIdx A hcard k)]

/-- For any nonempty reduced word `γ` with first letter `s₁` and last letter `s_last`,
and any `w ∈ schottkyDisk s_prev` with `s_prev ≠ s_last.inv`, `(evalSL2 γ).act w` lies in
`closedBall (schottkyCenter s₁) ((3/4) * schottkyRadius s₁)`. -/
lemma evalSL2_maps_other_disk_to_scaled {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {γ : SWord (A.card - 1)} {s₁ s_last s_prev : SignedGen (A.card - 1)}
    (hhead : γ.1.head? = some s₁) (hlast : γ.1.getLast? = some s_last)
    (hne : s_prev ≠ s_last.inv) {w : ℂ} (hw : w ∈ schottkyDisk D A hcard s_prev) :
    (evalSL2 D A hcard γ).act w ∈
      closedBall (schottkyCenter D A hcard s₁) ((3 / 4) * schottkyRadius D A hcard s₁) := by
  cases hγ : γ.1 with
  | nil => simp [hγ] at hhead
  | cons s rest =>
    simp only [hγ, List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    cases hrest : rest with
    | nil =>
      simp only [hγ, hrest, List.getLast?_singleton, Option.some.injEq] at hlast
      subst hlast
      have heval : evalSL2 D A hcard γ = evalGen D A hcard s := by simp [evalSL2, hγ, hrest, evalList]
      rw [heval]
      exact evalGen_maps_other_disk_to_scaled hsep hne hw
    | cons t ws =>
      have hred_all : IsReduced (s :: t :: ws) := by
        have h2 := γ.2; rw [hγ, hrest] at h2; exact h2
      have hlast_tail : (t :: ws).getLast? = some s_last := by
        have h1 := hlast; rw [hγ, hrest] at h1; simpa using h1
      have hw_not : w ∉ schottkyDisk D A hcard s_last.inv :=
        Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne) hw
      have hpp := evalList_ping_pong D A hcard (t :: ws) t s_last hred_all.2 rfl hlast_tail hw_not
      have heval : evalSL2 D A hcard γ = evalGen D A hcard s * evalList D A hcard (t :: ws) := by
        simp [evalSL2, hγ, hrest, evalList]
      rw [heval, MobiusSL2.act_mul _ _ hpp.1]
      exact evalGen_maps_other_disk_to_scaled hsep
        (fun h => hred_all.1 (SignedGen.eq_inv_iff.mpr h.symm)) (ball_subset_closedBall hpp.2)

/-- Slightly enlarged domain `Ω_λ = (⋃ j ∈ A, closedBall (z_j) (λ * r_j))ᶜ`. -/
def shrunkDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (lam : ℝ) : Set ℂ :=
  (⋃ j ∈ A, closedBall (D.center j) (lam * D.radius j))ᶜ

lemma radialPoint_mem_extDomainScaled {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {j : Fin n} (hj : j ∈ A) (θ : ℝ) {lam : ℝ} (hlam : lam < 1) :
    radialPoint D j θ 0 ∈ extDomainScaled D A hcard lam := by
  have hnorm_j : ‖radialPoint D j θ 0 - D.center j‖ = D.radius j := by
    simp [radialPoint, Real.norm_of_nonneg (D.radius_pos j).le]
  intro hmem
  simp only [mem_iUnion] at hmem
  rcases hmem with ⟨s, hs⟩
  have hrad_s : 0 < schottkyRadius D A hcard s := schottkyRadius_pos D A hcard s
  have hlt_s : radialPoint D j θ 0 ∈ schottkyBall D A hcard s := by
    rw [mem_closedBall] at hs
    rw [schottkyBall, mem_ball]
    nlinarith
  rcases (mem_A_iff_activeIdx_or_refIdx A hcard).mp hj with ⟨m, rfl⟩ | rfl
  · by_cases hsm : s = (m, false)
    · subst hsm
      simp only [schottkyBall, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
        mem_ball, dist_eq_norm] at hlt_s
      linarith
    · have hdisj := schottkyDisk_disjoint D A hcard hsm
      have hm_mem : radialPoint D (activeIdx A hcard m) θ 0 ∈ schottkyDisk D A hcard (m, false) := by
        simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
          mem_closedBall, dist_eq_norm]
        exact hnorm_j.le
      exact Set.disjoint_left.mp hdisj (ball_subset_closedBall hlt_s) hm_mem
  · rcases s with ⟨k, b⟩
    cases b
    · have hsep := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
      simp only [schottkyBall, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
        mem_ball] at hlt_s
      have hdist_r : dist (radialPoint D (refIdx A hcard) θ 0) (D.center (refIdx A hcard)) =
          D.radius (refIdx A hcard) := by rwa [dist_eq_norm]
      have htri := dist_triangle (D.center (activeIdx A hcard k))
        (radialPoint D (refIdx A hcard) θ 0) (D.center (refIdx A hcard))
      rw [dist_comm (D.center (activeIdx A hcard k)) (radialPoint D (refIdx A hcard) θ 0)] at htri
      linarith
    · have hmem_ref : radialPoint D (refIdx A hcard) θ 0 ∈
          ball (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) :=
        refImage_subset_ball_ref D A hcard k (ball_subset_closedBall hlt_s)
      rw [mem_ball, dist_eq_norm] at hmem_ref
      linarith

/-- `(D.unionSet A)ᶜ ∪ ∂(D.unionSet A) ∪ σ_ref((D.unionSet A)ᶜ)` is contained in the open
convergence domain `extDomainScaled lam` for every `lam < 1` (in particular `lam = 7/8` and `3/4`). -/
lemma domain_union_boundary_union_refImage_subset_extDomainScaled {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) (hcard : 2 ≤ A.card) {lam : ℝ} (hlam : lam < 1) :
    (D.unionSet A)ᶜ ∪ frontier (D.unionSet A) ∪
        circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) '' (D.unionSet A)ᶜ ⊆
      extDomainScaled D A hcard lam := by
  have hdom_sub : (D.unionSet A)ᶜ ⊆ extDomain D A hcard := by
    intro z hz hmem
    apply hz
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨⟨k, b⟩, hs⟩
    cases b
    · exact mem_biUnion (activeIdx_mem A hcard k) hs
    · exact mem_biUnion (refIdx_mem A hcard) (ball_subset_closedBall (refImage_subset_ball_ref D A hcard k hs))
  have href_sub : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) '' (D.unionSet A)ᶜ ⊆
      extDomain D A hcard := by
    rintro _ ⟨w, hw, rfl⟩ hmem
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨⟨k, b⟩, hs⟩
    have hw_not_ref : w ∉ closedBall (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) :=
      fun h => hw (mem_biUnion (refIdx_mem A hcard) h)
    have hw_not_k : w ∉ closedBall (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) :=
      fun h => hw (mem_biUnion (activeIdx_mem A hcard k) h)
    cases b
    · rw [mem_closedBall, not_le, dist_eq_norm] at hw_not_ref
      have hin := circleInv_maps_ext_to_int (D.radius_pos (refIdx A hcard)) hw_not_ref
      simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
        mem_closedBall, dist_eq_norm] at hs
      have hsep := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
      rw [dist_eq_norm] at hsep
      have htri := dist_triangle (D.center (activeIdx A hcard k))
        (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w)
        (D.center (refIdx A hcard))
      rw [dist_comm (D.center (activeIdx A hcard k))
        (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w)] at htri
      simp only [dist_eq_norm] at htri
      linarith
    · exact hw_not_k ((mem_closedBall_iff_circleInv_mem_refImage D A hcard k w).mpr hs)
  have hfront_sub : frontier (D.unionSet A) ⊆ extDomainScaled D A hcard lam := by
    intro z hz hmem
    have hz_not_int : z ∉ interior (D.unionSet A) := hz.2
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨s, hs⟩
    have hlt_s : z ∈ schottkyBall D A hcard s := by
      rw [mem_closedBall] at hs
      rw [schottkyBall, mem_ball]
      nlinarith [schottkyRadius_pos D A hcard s]
    apply hz_not_int
    rcases s with ⟨k, b⟩
    cases b
    · refine interior_mono (subset_biUnion_of_mem (activeIdx_mem A hcard k)) ?_
      have hsub : ball (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) ⊆
          interior (D.disk (activeIdx A hcard k)) :=
        interior_maximal ball_subset_closedBall isOpen_ball
      exact hsub hlt_s
    · refine interior_mono (subset_biUnion_of_mem (refIdx_mem A hcard)) ?_
      have hsub : ball (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) ⊆
          interior (D.disk (refIdx A hcard)) :=
        interior_maximal ball_subset_closedBall isOpen_ball
      exact hsub (refImage_subset_ball_ref D A hcard k (ball_subset_closedBall hlt_s))
  rintro z ((hz | hz) | hz)
  · exact extDomain_subset_extDomainScaled D A hcard hlam.le (hdom_sub hz)
  · exact hfront_sub hz
  · exact extDomain_subset_extDomainScaled D A hcard hlam.le (href_sub hz)

/-- Under `IsSchottkySeparated`, both `Ω_{7/8}` and `σ_ref(Ω_{7/8})` lie inside the open
convergence domain `extDomainScaled (3/4)`. -/
lemma shrunkDomain_and_refImage_subset_extDomainScaled {n : ℕ} {D : DiskFamily n}
    {A : Finset (Fin n)} {hcard : 2 ≤ A.card} {ρ : ℝ}
    (hsep : IsSchottkySeparated D A hcard ρ) :
    shrunkDomain D A (7 / 8) ∪
        circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) ''
          shrunkDomain D A (7 / 8) ⊆
      extDomainScaled D A hcard (3 / 4) := by
  rintro z (hz | ⟨w, hw, rfl⟩)
  · intro hmem
    apply hz
    simp only [mem_iUnion] at hmem ⊢
    rcases hmem with ⟨⟨k, b⟩, hs⟩
    cases b
    · simp only [schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte] at hs
      refine ⟨activeIdx A hcard k, activeIdx_mem A hcard k, closedBall_subset_closedBall ?_ hs⟩
      nlinarith [D.radius_pos (activeIdx A hcard k)]
    · have hsub : closedBall (refImageCenter D A hcard k) ((3 / 4) * refImageRadius D A hcard k) ⊆
          closedBall (D.center (refIdx A hcard)) ((7 / 8) * D.radius (refIdx A hcard)) := by
        intro u hu
        have hu' : u ∈ closedBall (refImageCenter D A hcard k) (refImageRadius D A hcard k) :=
          closedBall_subset_closedBall (by nlinarith [refImageRadius_pos D A hcard k]) hu
        have hwn : u ≠ D.center (refIdx A hcard) :=
          fun h => refCenter_notMem_refImage D A hcard k (h ▸ hu')
        have hv : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) u ∈
            closedBall (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k)) := by
          rw [mem_closedBall_iff_circleInv_mem_refImage,
            circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hwn]
          exact hu'
        rw [mem_closedBall, dist_eq_norm] at hv ⊢
        set d_k := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
        have hrk_8 : D.radius (activeIdx A hcard k) ≤ (1 / 8) * d_k := by
          simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
            (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
        have hrn_8 : D.radius (refIdx A hcard) ≤ (1 / 8) * d_k := by
          simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
            (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
        have hdist_v : (7 / 8) * d_k ≤
            ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) u -
              D.center (refIdx A hcard)‖ := by
          have htri := dist_triangle (D.center (activeIdx A hcard k))
            (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) u)
            (D.center (refIdx A hcard))
          rw [dist_comm (D.center (activeIdx A hcard k))
            (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) u)] at htri
          simp only [dist_eq_norm] at htri
          linarith
        have hinv_u : ‖u - D.center (refIdx A hcard)‖ =
            D.radius (refIdx A hcard) ^ 2 /
              ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) u -
                D.center (refIdx A hcard)‖ := by
          have := norm_circleInv_sub (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
            (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) u)
          rwa [circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hwn] at this
        rw [hinv_u, div_le_iff₀ (by linarith [center_dist_pos D A hcard k])]
        nlinarith [D.radius_pos (refIdx A hcard), center_dist_pos D A hcard k]
      exact ⟨refIdx A hcard, refIdx_mem A hcard, hsub hs⟩
  · intro hmem
    simp only [mem_iUnion] at hmem
    rcases hmem with ⟨⟨k, b⟩, hs⟩
    have hw_not_ref : (7 / 8) * D.radius (refIdx A hcard) < ‖w - D.center (refIdx A hcard)‖ := by
      have h : w ∉ closedBall (D.center (refIdx A hcard)) ((7 / 8) * D.radius (refIdx A hcard)) :=
        fun h0 => hw (mem_biUnion (refIdx_mem A hcard) h0)
      simpa [mem_closedBall, not_le, dist_eq_norm] using h
    have hw_not_k : (7 / 8) * D.radius (activeIdx A hcard k) <
        ‖w - D.center (activeIdx A hcard k)‖ := by
      have h : w ∉ closedBall (D.center (activeIdx A hcard k))
          ((7 / 8) * D.radius (activeIdx A hcard k)) :=
        fun h0 => hw (mem_biUnion (activeIdx_mem A hcard k) h0)
      simpa [mem_closedBall, not_le, dist_eq_norm] using h
    have hwn : w ≠ D.center (refIdx A hcard) := by
      intro h0; rw [h0, sub_self, norm_zero] at hw_not_ref; linarith [D.radius_pos (refIdx A hcard)]
    set d_k := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
    have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
    have hrk_8 : D.radius (activeIdx A hcard k) ≤ (1 / 8) * d_k := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
        (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
    have hrn_8 : D.radius (refIdx A hcard) ≤ (1 / 8) * d_k := by
      simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (refIdx_mem A hcard)
        (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
    cases b
    · simp only [schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte, mem_closedBall,
        dist_eq_norm] at hs
      have hσ_ref : ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w -
          D.center (refIdx A hcard)‖ < (8 / 7) * D.radius (refIdx A hcard) := by
        rw [norm_circleInv_sub, div_lt_iff₀ (by linarith [D.radius_pos (refIdx A hcard)])]
        nlinarith [D.radius_pos (refIdx A hcard)]
      have htri := dist_triangle (D.center (activeIdx A hcard k))
        (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w)
        (D.center (refIdx A hcard))
      rw [dist_comm (D.center (activeIdx A hcard k))
        (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w)] at htri
      simp only [dist_eq_norm] at htri
      linarith
    · simp only [schottkyCenter, schottkyRadius, ↓reduceIte, mem_closedBall, dist_eq_norm] at hs
      by_cases hwk : D.radius (activeIdx A hcard k) ≤ ‖w - D.center (activeIdx A hcard k)‖
      · have hEq := norm_circleInv_sub_refImageCenter_sq D A hcard k hwn
        have hnn : 0 ≤ ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w -
            refImageCenter D A hcard k‖ ^ 2 - refImageRadius D A hcard k ^ 2 := by
          rw [hEq]
          have h1 : 0 ≤ D.radius (refIdx A hcard) ^ 4 /
              (‖w - D.center (refIdx A hcard)‖ ^ 2 * (d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2)) := by
            have := center_dist_sq_sub_radius_sq_pos D A hcard k
            positivity
          exact mul_nonneg h1 (by nlinarith [D.radius_pos (activeIdx A hcard k)])
        nlinarith [refImageRadius_pos D A hcard k,
          norm_nonneg (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w -
            refImageCenter D A hcard k)]
      · push Not at hwk
        have hEq := norm_circleInv_sub_refImageCenter_sq D A hcard k hwn
        have hwn_ge : (7 / 8) * d_k ≤ ‖w - D.center (refIdx A hcard)‖ := by
          have htri := dist_triangle (D.center (activeIdx A hcard k)) w (D.center (refIdx A hcard))
          rw [dist_comm (D.center (activeIdx A hcard k)) w] at htri
          simp only [dist_eq_norm] at htri
          linarith
        have hα_k : 0 < d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2 :=
          center_dist_sq_sub_radius_sq_pos D A hcard k
        have hwn_pos : 0 < ‖w - D.center (refIdx A hcard)‖ := by linarith
        have hrk_pos : 0 < D.radius (activeIdx A hcard k) := D.radius_pos _
        have hdiff_le : D.radius (activeIdx A hcard k) ^ 2 -
            ‖w - D.center (activeIdx A hcard k)‖ ^ 2 < (15 / 64) * D.radius (activeIdx A hcard k) ^ 2 := by
          nlinarith [norm_nonneg (w - D.center (activeIdx A hcard k))]
        have hrat_le : (d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2) /
            ‖w - D.center (refIdx A hcard)‖ ^ 2 ≤ 64 / 49 := by
          rw [div_le_iff₀ (sq_pos_of_pos hwn_pos)]
          have hsq : ((7 / 8) * d_k) ^ 2 ≤ ‖w - D.center (refIdx A hcard)‖ ^ 2 := by nlinarith
          nlinarith [sq_nonneg (D.radius (activeIdx A hcard k))]
        have hbound : refImageRadius D A hcard k ^ 2 -
            ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w -
              refImageCenter D A hcard k‖ ^ 2 < (7 / 16) * refImageRadius D A hcard k ^ 2 := by
          have h1 : refImageRadius D A hcard k ^ 2 -
              ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w -
                refImageCenter D A hcard k‖ ^ 2 =
              (D.radius (refIdx A hcard) ^ 4 /
                (‖w - D.center (refIdx A hcard)‖ ^ 2 * (d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2))) *
              (D.radius (activeIdx A hcard k) ^ 2 - ‖w - D.center (activeIdx A hcard k)‖ ^ 2) := by
            linarith
          rw [h1]
          have hcoef_pos : 0 < D.radius (refIdx A hcard) ^ 4 /
              (‖w - D.center (refIdx A hcard)‖ ^ 2 * (d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2)) := by
            have := D.radius_pos (refIdx A hcard)
            positivity
          have hlt1 := mul_lt_mul_of_pos_left hdiff_le hcoef_pos
          have hrew : (D.radius (refIdx A hcard) ^ 4 /
              (‖w - D.center (refIdx A hcard)‖ ^ 2 * (d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2))) *
              ((15 / 64) * D.radius (activeIdx A hcard k) ^ 2) =
              refImageRadius D A hcard k ^ 2 *
                ((15 / 64) * ((d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2) /
                  ‖w - D.center (refIdx A hcard)‖ ^ 2)) := by
            change (D.radius (refIdx A hcard) ^ 4 /
                (‖w - D.center (refIdx A hcard)‖ ^ 2 * (d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2))) *
                ((15 / 64) * D.radius (activeIdx A hcard k) ^ 2) =
              (D.radius (refIdx A hcard) ^ 2 * D.radius (activeIdx A hcard k) /
                (d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2)) ^ 2 *
                ((15 / 64) * ((d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2) /
                  ‖w - D.center (refIdx A hcard)‖ ^ 2))
            field_simp [hwn_pos.ne', hα_k.ne']
          rw [hrew] at hlt1
          nlinarith [sq_pos_of_pos (refImageRadius_pos D A hcard k)]
        nlinarith [refImageRadius_pos D A hcard k,
          norm_nonneg (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w -
            refImageCenter D A hcard k)]

/-!
## Part 4: Convergent Burnside–Schottky Poincaré 1-Forms `v_k(z)`
-/

/-- Canonical right-coset representatives `Γ / ⟨θ_k⟩`: reduced words whose last letter is neither
`(k, true)` nor `(k, false)`. -/
abbrev RightCosetRep (g : ℕ) (k : Fin g) :=
  { γ : SWord g // γ.1.getLast? ≠ some (k, true) ∧ γ.1.getLast? ≠ some (k, false) }

namespace RightCosetRep

def one {g : ℕ} (k : Fin g) : RightCosetRep g k :=
  ⟨1, by simp, by simp⟩

lemma last_fst_ne {g : ℕ} {k : Fin g} (γ : RightCosetRep g k) {s : SignedGen g}
    (hs : γ.1.1.getLast? = some s) : s.1 ≠ k := by
  rcases s with ⟨idx, b⟩
  intro hEq
  dsimp only at hEq
  subst hEq
  cases b
  · exact γ.2.2 hs
  · exact γ.2.1 hs

/-- Involution on `RightCosetRep g k` induced by `conjWord` (`σ_ref`-conjugation). -/
def conjEquiv {g : ℕ} (k : Fin g) : RightCosetRep g k ≃ RightCosetRep g k where
  toFun γ := ⟨γ.1.conjWord, by
    rw [SWord.conjWord_getLast?]
    constructor <;> intro h
    · cases hlast : γ.1.1.getLast? with
      | none => simp [hlast] at h
      | some s =>
        simp only [hlast, Option.map_some, Option.some.injEq] at h
        have hs : s = (k, false) := by
          have := congrArg SignedGen.inv h
          simpa [SignedGen.inv] using this
        exact γ.2.2 (by rw [hlast, hs])
    · cases hlast : γ.1.1.getLast? with
      | none => simp [hlast] at h
      | some s =>
        simp only [hlast, Option.map_some, Option.some.injEq] at h
        have hs : s = (k, true) := by
          have := congrArg SignedGen.inv h
          simpa [SignedGen.inv] using this
        exact γ.2.1 (by rw [hlast, hs])⟩
  invFun γ := ⟨γ.1.conjWord, by
    rw [SWord.conjWord_getLast?]
    constructor <;> intro h
    · cases hlast : γ.1.1.getLast? with
      | none => simp [hlast] at h
      | some s =>
        simp only [hlast, Option.map_some, Option.some.injEq] at h
        have hs : s = (k, false) := by
          have := congrArg SignedGen.inv h
          simpa [SignedGen.inv] using this
        exact γ.2.2 (by rw [hlast, hs])
    · cases hlast : γ.1.1.getLast? with
      | none => simp [hlast] at h
      | some s =>
        simp only [hlast, Option.map_some, Option.some.injEq] at h
        have hs : s = (k, true) := by
          have := congrArg SignedGen.inv h
          simpa [SignedGen.inv] using this
        exact γ.2.1 (by rw [hlast, hs])⟩
  left_inv γ := Subtype.ext (SWord.conjWord_conjWord γ.1)
  right_inv γ := Subtype.ext (SWord.conjWord_conjWord γ.1)

end RightCosetRep

/-! ### Right-Coset Projection `Γ → RightCosetRep g k` and Left-Translation Bijection -/

private def stripLeft {g : ℕ} (k : Fin g) : List (SignedGen g) → List (SignedGen g)
  | [] => []
  | s :: rest => if s.1 = k then stripLeft k rest else s :: rest

private def takeLeft {g : ℕ} (k : Fin g) : List (SignedGen g) → List (SignedGen g)
  | [] => []
  | s :: rest => if s.1 = k then s :: takeLeft k rest else []

private lemma takeLeft_append_stripLeft {g : ℕ} (k : Fin g) (l : List (SignedGen g)) :
    takeLeft k l ++ stripLeft k l = l := by
  induction l with
  | nil => rfl
  | cons s rest ih =>
    simp only [takeLeft, stripLeft]
    split_ifs
    · simp [ih]
    · rfl

private lemma takeLeft_mem_fst {g : ℕ} (k : Fin g) (l : List (SignedGen g)) :
    ∀ s ∈ takeLeft k l, s.1 = k := by
  induction l with
  | nil => simp [takeLeft]
  | cons a rest ih =>
    intro s hs
    simp only [takeLeft] at hs
    split_ifs at hs with h
    · rcases List.mem_cons.mp hs with rfl | hmem
      · exact h
      · exact ih s hmem
    · simp at hs

private lemma stripLeft_head_ne {g : ℕ} (k : Fin g) (l : List (SignedGen g)) :
    ∀ s, (stripLeft k l).head? = some s → s.1 ≠ k := by
  induction l with
  | nil => simp [stripLeft]
  | cons a rest ih =>
    intro s hs
    simp only [stripLeft] at hs
    split_ifs at hs with h
    · exact ih s hs
    · simp only [List.head?_cons, Option.some.injEq] at hs
      subst hs
      exact h

private lemma stripLeft_append_of_forall {g : ℕ} (k : Fin g) :
    ∀ (a b : List (SignedGen g)), (∀ s ∈ a, s.1 = k) → stripLeft k (a ++ b) = stripLeft k b
  | [], _, _ => rfl
  | s :: rest, b, ha => by
    have hs : s.1 = k := ha s (List.mem_cons_self ..)
    simp only [List.cons_append, stripLeft, hs, ↓reduceIte]
    exact stripLeft_append_of_forall k rest b fun u hu => ha u (List.mem_cons_of_mem s hu)

private lemma stripLeft_eq_self_of_head_ne {g : ℕ} (k : Fin g) (l : List (SignedGen g))
    (h : ∀ s, l.head? = some s → s.1 ≠ k) : stripLeft k l = l := by
  cases l with
  | nil => rfl
  | cons s rest =>
    have hs : s.1 ≠ k := h s rfl
    simp [stripLeft, hs]

private def stripRight {g : ℕ} (k : Fin g) (l : List (SignedGen g)) : List (SignedGen g) :=
  (stripLeft k l.reverse).reverse

private def takeRight {g : ℕ} (k : Fin g) (l : List (SignedGen g)) : List (SignedGen g) :=
  (takeLeft k l.reverse).reverse

private lemma stripRight_append_takeRight {g : ℕ} (k : Fin g) (l : List (SignedGen g)) :
    stripRight k l ++ takeRight k l = l := by
  simp only [stripRight, takeRight, ← List.reverse_append, takeLeft_append_stripLeft,
    List.reverse_reverse]

private lemma takeRight_mem_fst {g : ℕ} (k : Fin g) (l : List (SignedGen g)) :
    ∀ s ∈ takeRight k l, s.1 = k := by
  intro s hs
  simp only [takeRight, List.mem_reverse] at hs
  exact takeLeft_mem_fst k l.reverse s hs

private lemma stripRight_getLast_ne {g : ℕ} (k : Fin g) (l : List (SignedGen g)) :
    ∀ s, (stripRight k l).getLast? = some s → s.1 ≠ k := by
  intro s hs
  rw [stripRight, List.getLast?_reverse] at hs
  exact stripLeft_head_ne k l.reverse s hs

private lemma isReduced_append {g : ℕ} :
    ∀ (l₁ l₂ : List (SignedGen g)), IsReduced l₁ → IsReduced l₂ →
      (∀ u a, l₁.getLast? = some u → l₂.head? = some a → u ≠ a.inv) →
      IsReduced (l₁ ++ l₂)
  | [], _, _, h₂, _ => h₂
  | [x], [], _, _, _ => trivial
  | [x], a :: rest, _, h₂, hjoin => ⟨hjoin x a rfl rfl, h₂⟩
  | x :: y :: rest, l₂, h₁, h₂, hjoin =>
      ⟨h₁.1, isReduced_append (y :: rest) l₂ h₁.2 h₂ fun u a hu ha =>
        hjoin u a (by simpa using hu) ha⟩

private lemma reduceAppend_of_isReduced_append {g : ℕ} :
    ∀ (l₁ l₂ : List (SignedGen g)), IsReduced (l₁ ++ l₂) → reduceAppend l₁ l₂ = l₁ ++ l₂
  | [], _, _ => rfl
  | s :: rest, l₂, hred => by
    have ih := reduceAppend_of_isReduced_append rest l₂ (isReduced_tail hred)
    simp only [reduceAppend, ih, List.cons_append]
    cases h : rest ++ l₂ with
    | nil => rfl
    | cons t ws =>
      have h1 : s ≠ t.inv := by
        have h2 := hred
        rw [List.cons_append, h] at h2
        exact h2.1
      simp [reduceCons, h1]

private lemma mem_reduceCons_subset {g : ℕ} (s : SignedGen g) (l : List (SignedGen g))
    {u : SignedGen g} (hu : u ∈ reduceCons s l) : u = s ∨ u ∈ l := by
  cases l with
  | nil =>
    simp only [reduceCons, List.mem_singleton] at hu
    exact Or.inl hu
  | cons t rest =>
    simp only [reduceCons] at hu
    split_ifs at hu
    · exact Or.inr (List.mem_cons_of_mem t hu)
    · rcases List.mem_cons.mp hu with rfl | hmem
      · exact Or.inl rfl
      · exact Or.inr hmem

private lemma mem_reduceAppend_subset {g : ℕ} :
    ∀ (l₁ l₂ : List (SignedGen g)) {u : SignedGen g}, u ∈ reduceAppend l₁ l₂ → u ∈ l₁ ∨ u ∈ l₂
  | [], _, _, hu => Or.inr hu
  | s :: rest, l₂, u, hu => by
    rcases mem_reduceCons_subset s (reduceAppend rest l₂) hu with rfl | hmem
    · exact Or.inl (List.mem_cons_self ..)
    · rcases mem_reduceAppend_subset rest l₂ hmem with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem s h1)
      · exact Or.inr h2

/-- Canonical projection `SWord g → RightCosetRep g k` stripping trailing `θ_k^{±1}` letters. -/
def projCoset {g : ℕ} (k : Fin g) (w : SWord g) : RightCosetRep g k :=
  ⟨⟨stripRight k w.1, isReduced_append_left _ _ (by rw [stripRight_append_takeRight]; exact w.2)⟩,
    fun h => stripRight_getLast_ne k w.1 (k, true) h rfl,
    fun h => stripRight_getLast_ne k w.1 (k, false) h rfl⟩

private lemma projCoset_spec {g : ℕ} (k : Fin g) (w : SWord g) :
    ∃ t : SWord g, (∀ s ∈ t.1, s.1 = k) ∧ w = (projCoset k w).1 * t := by
  let t : SWord g :=
    ⟨takeRight k w.1, isReduced_append_right _ _ (by rw [stripRight_append_takeRight]; exact w.2)⟩
  refine ⟨t, takeRight_mem_fst k w.1, Subtype.ext ?_⟩
  simp only [SWord.mul_val, projCoset, t]
  rw [reduceAppend_of_isReduced_append]
  · exact (stripRight_append_takeRight k w.1).symm
  · rw [stripRight_append_takeRight]; exact w.2

private lemma projCoset_mul_tail_eq {g : ℕ} (k : Fin g) (γ : RightCosetRep g k) (t : SWord g)
    (ht : ∀ s ∈ t.1, s.1 = k) : projCoset k (γ.1 * t) = γ := by
  have hred : IsReduced (γ.1.1 ++ t.1) := by
    refine isReduced_append γ.1.1 t.1 γ.1.2 t.2 fun u a hu ha => ?_
    have ha_k : a.1 = k := ht a (List.mem_of_head? ha)
    intro hEq
    exact γ.last_fst_ne hu (by rw [hEq]; simpa [SignedGen.inv] using ha_k)
  have hmul : (γ.1 * t).1 = γ.1.1 ++ t.1 := reduceAppend_of_isReduced_append γ.1.1 t.1 hred
  apply Subtype.ext
  apply Subtype.ext
  change stripRight k (γ.1 * t).1 = γ.1.1
  rw [hmul, stripRight, List.reverse_append,
    stripLeft_append_of_forall k t.1.reverse γ.1.1.reverse (by simpa using ht),
    stripLeft_eq_self_of_head_ne k γ.1.1.reverse, List.reverse_reverse]
  intro s hs
  rw [List.head?_reverse] at hs
  exact γ.last_fst_ne hs

/-- Left-multiplication bijection `γ ↦ projCoset k (η * γ)` on `RightCosetRep g k`. -/
def cosetLeftMulEquiv {g : ℕ} (k : Fin g) (η : SWord g) :
    RightCosetRep g k ≃ RightCosetRep g k where
  toFun γ := projCoset k (η * γ.1)
  invFun γ := projCoset k (η⁻¹ * γ.1)
  left_inv γ := by
    obtain ⟨t, ht, hEq⟩ := projCoset_spec k (η * γ.1)
    have hmul : η⁻¹ * (projCoset k (η * γ.1)).1 = γ.1 * t⁻¹ := by
      have h1 : γ.1 = η⁻¹ * (projCoset k (η * γ.1)).1 * t := by
        have h0 := congrArg (η⁻¹ * ·) hEq
        rw [inv_mul_cancel_left, ← mul_assoc] at h0
        exact h0
      exact eq_mul_inv_of_mul_eq h1.symm
    have ht_inv : ∀ s ∈ t⁻¹.1, s.1 = k := by
      intro s hs
      simp only [SWord.inv_val, invList, List.mem_reverse, List.mem_map] at hs
      rcases hs with ⟨u, hu, rfl⟩
      simpa [SignedGen.inv] using ht u hu
    dsimp only
    rw [hmul]
    exact projCoset_mul_tail_eq k γ t⁻¹ ht_inv
  right_inv γ := by
    obtain ⟨t, ht, hEq⟩ := projCoset_spec k (η⁻¹ * γ.1)
    have hmul : η * (projCoset k (η⁻¹ * γ.1)).1 = γ.1 * t⁻¹ := by
      have h1 : γ.1 = η * (projCoset k (η⁻¹ * γ.1)).1 * t := by
        have h0 := congrArg (η * ·) hEq
        rw [mul_inv_cancel_left, ← mul_assoc] at h0
        exact h0
      exact eq_mul_inv_of_mul_eq h1.symm
    have ht_inv : ∀ s ∈ t⁻¹.1, s.1 = k := by
      intro s hs
      simp only [SWord.inv_val, invList, List.mem_reverse, List.mem_map] at hs
      rcases hs with ⟨u, hu, rfl⟩
      simpa [SignedGen.inv] using ht u hu
    dsimp only
    rw [hmul]
    exact projCoset_mul_tail_eq k γ t⁻¹ ht_inv

/-! ### Action of `evalSL2` on the Fixed Points `repPt k`, `attPt k` -/

private lemma evalList_fix_repPt_attPt_of_all_k {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) :
    ∀ (l : List (SignedGen (A.card - 1))), (∀ s ∈ l, s.1 = k) →
      (evalList D A hcard l).denom (repPt D A hcard k) ≠ 0 ∧
      (evalList D A hcard l).act (repPt D A hcard k) = repPt D A hcard k ∧
      (evalList D A hcard l).denom (attPt D A hcard k) ≠ 0 ∧
      (evalList D A hcard l).act (attPt D A hcard k) = attPt D A hcard k
  | [], _ => by simp [evalList]
  | s :: rest, hall => by
    have ih := evalList_fix_repPt_attPt_of_all_k D A hcard k rest
      fun u hu => hall u (List.mem_cons_of_mem s hu)
    have hs : s.1 = k := hall s (List.mem_cons_self ..)
    rcases s with ⟨idx, b⟩
    dsimp only at hs
    subst hs
    have hstep_rep : (evalGen D A hcard (idx, b)).denom (repPt D A hcard idx) ≠ 0 ∧
        (evalGen D A hcard (idx, b)).act (repPt D A hcard idx) = repPt D A hcard idx := by
      cases b
      · exact ⟨genSL2_inv_denom_repPt_ne_zero D A hcard idx, act_genSL2_inv_repPt D A hcard idx⟩
      · exact ⟨genSL2_denom_repPt_ne_zero D A hcard idx, act_genSL2_repPt D A hcard idx⟩
    have hstep_att : (evalGen D A hcard (idx, b)).denom (attPt D A hcard idx) ≠ 0 ∧
        (evalGen D A hcard (idx, b)).act (attPt D A hcard idx) = attPt D A hcard idx := by
      cases b
      · exact ⟨genSL2_inv_denom_attPt_ne_zero D A hcard idx, act_genSL2_inv_attPt D A hcard idx⟩
      · exact ⟨genSL2_denom_attPt_ne_zero D A hcard idx, act_genSL2_attPt D A hcard idx⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · change (evalGen D A hcard (idx, b) * evalList D A hcard rest).denom _ ≠ 0
      rw [MobiusSL2.denom_mul _ _ ih.1, ih.2.1]
      exact mul_ne_zero hstep_rep.1 ih.1
    · change (evalGen D A hcard (idx, b) * evalList D A hcard rest).act _ = _
      rw [MobiusSL2.act_mul _ _ ih.1, ih.2.1]
      exact hstep_rep.2
    · change (evalGen D A hcard (idx, b) * evalList D A hcard rest).denom _ ≠ 0
      rw [MobiusSL2.denom_mul _ _ ih.2.2.1, ih.2.2.2]
      exact mul_ne_zero hstep_att.1 ih.2.2.1
    · change (evalGen D A hcard (idx, b) * evalList D A hcard rest).act _ = _
      rw [MobiusSL2.act_mul _ _ ih.2.2.1, ih.2.2.2]
      exact hstep_att.2

lemma evalSL2_denom_repPt_attPt_ne_zero_of_coset {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (γ : RightCosetRep (A.card - 1) k) :
    (evalSL2 D A hcard γ.1).denom (repPt D A hcard k) ≠ 0 ∧
    (evalSL2 D A hcard γ.1).denom (attPt D A hcard k) ≠ 0 := by
  by_cases h1 : γ.1 = 1
  · rw [h1, evalSL2_one]; simp
  · have hnil : γ.1.1 ≠ [] := fun h => h1 ((SWord.eq_one_iff_val_nil γ.1).mpr h)
    obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
    obtain ⟨s_last, hlast⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hnil)
    have hrep_not : repPt D A hcard k ∉ schottkyDisk D A hcard s_last.inv := by
      have hne : (k, false) ≠ s_last.inv := fun h =>
        γ.last_fst_ne hlast (by
          have := congrArg SignedGen.inv h
          simpa [SignedGen.inv] using congrArg Prod.fst this.symm)
      exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne)
        (ball_subset_closedBall (repPt_mem_ball D A hcard k))
    have hatt_not : attPt D A hcard k ∉ schottkyDisk D A hcard s_last.inv := by
      have hne : (k, true) ≠ s_last.inv := fun h =>
        γ.last_fst_ne hlast (by
          have := congrArg SignedGen.inv h
          simpa [SignedGen.inv] using congrArg Prod.fst this.symm)
      exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne)
        (ball_subset_closedBall (attPt_mem_ball_refImage D A hcard k))
    exact ⟨(evalSL2_ping_pong D A hcard hhead hlast hrep_not).1,
      (evalSL2_ping_pong D A hcard hhead hlast hatt_not).1⟩

/-- For EVERY `w : SWord g`, `(evalSL2 w).denom` is nonzero at `repPt k` and `attPt k`,
and `(evalSL2 w).act` agrees with `(evalSL2 (projCoset k w).1).act` on both fixed points. -/
lemma evalSL2_act_repPt_attPt_eq_projCoset {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (w : SWord (A.card - 1)) :
    (evalSL2 D A hcard w).denom (repPt D A hcard k) ≠ 0 ∧
    (evalSL2 D A hcard w).act (repPt D A hcard k) =
      (evalSL2 D A hcard (projCoset k w).1).act (repPt D A hcard k) ∧
    (evalSL2 D A hcard w).denom (attPt D A hcard k) ≠ 0 ∧
    (evalSL2 D A hcard w).act (attPt D A hcard k) =
      (evalSL2 D A hcard (projCoset k w).1).act (attPt D A hcard k) := by
  obtain ⟨t, ht, hEq⟩ := projCoset_spec k w
  have hfix : (evalSL2 D A hcard t).denom (repPt D A hcard k) ≠ 0 ∧
      (evalSL2 D A hcard t).act (repPt D A hcard k) = repPt D A hcard k ∧
      (evalSL2 D A hcard t).denom (attPt D A hcard k) ≠ 0 ∧
      (evalSL2 D A hcard t).act (attPt D A hcard k) = attPt D A hcard k :=
    evalList_fix_repPt_attPt_of_all_k D A hcard k t.1 ht
  have hden := evalSL2_denom_repPt_attPt_ne_zero_of_coset D A hcard k (projCoset k w)
  have heval : evalSL2 D A hcard w = evalSL2 D A hcard (projCoset k w).1 * evalSL2 D A hcard t := by
    calc
      evalSL2 D A hcard w = evalSL2 D A hcard ((projCoset k w).1 * t) := congrArg _ hEq
      _ = evalSL2 D A hcard (projCoset k w).1 * evalSL2 D A hcard t := evalSL2_mul D A hcard _ _
  rw [heval]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [MobiusSL2.denom_mul _ _ hfix.1, hfix.2.1]; exact mul_ne_zero hden.1 hfix.1
  · rw [MobiusSL2.act_mul _ _ hfix.1, hfix.2.1]
  · rw [MobiusSL2.denom_mul _ _ hfix.2.2.1, hfix.2.2.2]; exact mul_ne_zero hden.2 hfix.2.2.1
  · rw [MobiusSL2.act_mul _ _ hfix.2.2.1, hfix.2.2.2]

/-- Every generator `η` has nonzero denominator at every pole `(evalSL2 γ.1).act (repPt k)` and
`(evalSL2 γ.1).act (attPt k)` and maps them to the poles of `cosetLeftMulEquiv k η γ`. -/
lemma evalSL2_act_poles_cosetLeftMul {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (η : SWord (A.card - 1))
    (γ : RightCosetRep (A.card - 1) k) :
    (evalSL2 D A hcard η).denom ((evalSL2 D A hcard γ.1).act (repPt D A hcard k)) ≠ 0 ∧
    (evalSL2 D A hcard η).act ((evalSL2 D A hcard γ.1).act (repPt D A hcard k)) =
      (evalSL2 D A hcard (cosetLeftMulEquiv k η γ).1).act (repPt D A hcard k) ∧
    (evalSL2 D A hcard η).denom ((evalSL2 D A hcard γ.1).act (attPt D A hcard k)) ≠ 0 ∧
    (evalSL2 D A hcard η).act ((evalSL2 D A hcard γ.1).act (attPt D A hcard k)) =
      (evalSL2 D A hcard (cosetLeftMulEquiv k η γ).1).act (attPt D A hcard k) := by
  have hγ := evalSL2_denom_repPt_attPt_ne_zero_of_coset D A hcard k γ
  have hprod := evalSL2_act_repPt_attPt_eq_projCoset D A hcard k (η * γ.1)
  have hmul : evalSL2 D A hcard (η * γ.1) = evalSL2 D A hcard η * evalSL2 D A hcard γ.1 :=
    evalSL2_mul D A hcard η γ.1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h0
    apply hprod.1
    rw [hmul, MobiusSL2.denom_mul _ _ hγ.1, h0, zero_mul]
  · rw [← MobiusSL2.act_mul _ _ hγ.1, ← hmul]
    exact hprod.2.1
  · intro h0
    apply hprod.2.2.1
    rw [hmul, MobiusSL2.denom_mul _ _ hγ.2, h0, zero_mul]
  · rw [← MobiusSL2.act_mul _ _ hγ.2, ← hmul]
    exact hprod.2.2.2

/-! ### Definition of `poincareTerm` and `poincareForm`, Convergence, Holomorphicity, and Decay -/

/-- The `γ`-th summand `(z - γ(repPt k))⁻¹ - (z - γ(attPt k))⁻¹` of the Poincaré 1-form `v_k`. -/
def poincareTerm {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (γ : RightCosetRep (A.card - 1) k) (z : ℂ) : ℂ :=
  (z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k))⁻¹ -
    (z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k))⁻¹

/-- Burnside–Schottky Poincaré 1-form `v_k(z)` normalized so `∮_{∂D_j} v_k dz = δ_{jk}`
(exact verified sign: `repPt k` first with `+`, `attPt k` second with `-`). -/
def poincareForm {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (z : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I)⁻¹ *
    ∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z

/-- Under `IsSchottkySeparated`, every pole `γ(repPt k)` and `γ(attPt k)` (`γ ∈ RightCosetRep k`)
lies inside `⋃ s, closedBall (schottkyCenter s) ((3/4) * schottkyRadius s)`. -/
lemma poles_mem_scaled_union {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)} {hcard : 2 ≤ A.card}
    {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) (k : Fin (A.card - 1))
    (γ : RightCosetRep (A.card - 1) k) :
    ((evalSL2 D A hcard γ.1).act (repPt D A hcard k) ∈
        ⋃ s : SignedGen (A.card - 1),
          closedBall (schottkyCenter D A hcard s) ((3 / 4) * schottkyRadius D A hcard s)) ∧
    ((evalSL2 D A hcard γ.1).act (attPt D A hcard k) ∈
        ⋃ s : SignedGen (A.card - 1),
          closedBall (schottkyCenter D A hcard s) ((3 / 4) * schottkyRadius D A hcard s)) := by
  by_cases h1 : γ.1 = 1
  · rw [h1, evalSL2_one, MobiusSL2.act_one, MobiusSL2.act_one]
    exact ⟨mem_iUnion.mpr ⟨(k, false), repPt_mem_scaled_disk hsep k⟩,
      mem_iUnion.mpr ⟨(k, true), attPt_mem_scaled_disk hsep k⟩⟩
  · have hnil : γ.1.1 ≠ [] := fun h => h1 ((SWord.eq_one_iff_val_nil γ.1).mpr h)
    obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
    obtain ⟨s_last, hlast⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hnil)
    have hne_rep : (k, false) ≠ s_last.inv := fun h =>
      γ.last_fst_ne hlast (by
        have := congrArg SignedGen.inv h
        simpa [SignedGen.inv] using congrArg Prod.fst this.symm)
    have hne_att : (k, true) ≠ s_last.inv := fun h =>
      γ.last_fst_ne hlast (by
        have := congrArg SignedGen.inv h
        simpa [SignedGen.inv] using congrArg Prod.fst this.symm)
    have hrep_mem : repPt D A hcard k ∈ schottkyDisk D A hcard (k, false) :=
      ball_subset_closedBall (repPt_mem_ball D A hcard k)
    have hatt_mem : attPt D A hcard k ∈ schottkyDisk D A hcard (k, true) :=
      ball_subset_closedBall (attPt_mem_ball_refImage D A hcard k)
    exact ⟨mem_iUnion.mpr ⟨s₁, evalSL2_maps_other_disk_to_scaled hsep hhead hlast hne_rep hrep_mem⟩,
      mem_iUnion.mpr ⟨s₁, evalSL2_maps_other_disk_to_scaled hsep hhead hlast hne_att hatt_mem⟩⟩

lemma ne_poles_of_mem_extDomainScaled {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) (k : Fin (A.card - 1))
    (γ : RightCosetRep (A.card - 1) k) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    z ≠ (evalSL2 D A hcard γ.1).act (repPt D A hcard k) ∧
    z ≠ (evalSL2 D A hcard γ.1).act (attPt D A hcard k) := by
  have hp := poles_mem_scaled_union hsep k γ
  exact ⟨fun h => hz (h ▸ hp.1), fun h => hz (h ▸ hp.2)⟩

/-- Core geometric numerator bound for `poincareTerm`:
`‖γ(repPt k) - γ(attPt k)‖ ≤ C * ρ ^ γ.1.length`. -/
lemma norm_pole_diff_le {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)} {hcard : 2 ≤ A.card}
    {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) (k : Fin (A.card - 1)) :
    ∃ C : ℝ, 0 < C ∧ ∀ γ : RightCosetRep (A.card - 1) k,
      ‖(evalSL2 D A hcard γ.1).act (repPt D A hcard k) -
        (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ ≤ C * ρ ^ γ.1.length := by
  obtain ⟨C₀, hC₀, hbd⟩ := norm_chi_sq_evalSL2_le hsep
  have hdiff_pos : 0 < ‖repPt D A hcard k - attPt D A hcard k‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (repPt_ne_attPt D A hcard k))
  refine ⟨‖repPt D A hcard k - attPt D A hcard k‖ * C₀, mul_pos hdiff_pos hC₀, fun γ => ?_⟩
  have hrep_out : ∀ s_last, γ.1.1.getLast? = some s_last →
      repPt D A hcard k ∉ closedBall (schottkyCenter D A hcard s_last.inv)
        ((7 / 8) * schottkyRadius D A hcard s_last.inv) := by
    intro s_last hlast hmem
    have hne : (k, false) ≠ s_last.inv := fun h =>
      γ.last_fst_ne hlast (by
        have := congrArg SignedGen.inv h
        simpa [SignedGen.inv] using congrArg Prod.fst this.symm)
    have hmem' : repPt D A hcard k ∈ schottkyDisk D A hcard s_last.inv :=
      closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s_last.inv]) hmem
    exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne)
      (ball_subset_closedBall (repPt_mem_ball D A hcard k)) hmem'
  have hatt_out : ∀ s_last, γ.1.1.getLast? = some s_last →
      attPt D A hcard k ∉ closedBall (schottkyCenter D A hcard s_last.inv)
        ((7 / 8) * schottkyRadius D A hcard s_last.inv) := by
    intro s_last hlast hmem
    have hne : (k, true) ≠ s_last.inv := fun h =>
      γ.last_fst_ne hlast (by
        have := congrArg SignedGen.inv h
        simpa [SignedGen.inv] using congrArg Prod.fst this.symm)
    have hmem' : attPt D A hcard k ∈ schottkyDisk D A hcard s_last.inv :=
      closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s_last.inv]) hmem
    exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne)
      (ball_subset_closedBall (attPt_mem_ball_refImage D A hcard k)) hmem'
  have hrep := hbd γ.1 (repPt D A hcard k) hrep_out
  have hatt := hbd γ.1 (attPt D A hcard k) hatt_out
  rw [MobiusSL2.act_sub_act _ hrep.1 hatt.1, norm_mul, norm_mul]
  have hprod_le : ‖(evalSL2 D A hcard γ.1).chi (repPt D A hcard k)‖ *
      ‖(evalSL2 D A hcard γ.1).chi (attPt D A hcard k)‖ ≤ C₀ * ρ ^ γ.1.length := by
    have h1 := hrep.2
    have h2 := hatt.2
    have hsq_prod : (‖(evalSL2 D A hcard γ.1).chi (repPt D A hcard k)‖ *
        ‖(evalSL2 D A hcard γ.1).chi (attPt D A hcard k)‖) ^ 2 ≤
        (C₀ * ρ ^ γ.1.length) ^ 2 := by
      rw [mul_pow, sq (C₀ * ρ ^ γ.1.length)]
      exact mul_le_mul h1 h2 (sq_nonneg _) (mul_nonneg hC₀.le (pow_nonneg hsep.rho_pos.le _))
    nlinarith [norm_nonneg ((evalSL2 D A hcard γ.1).chi (repPt D A hcard k)),
      norm_nonneg ((evalSL2 D A hcard γ.1).chi (attPt D A hcard k)),
      mul_nonneg hC₀.le (pow_nonneg hsep.rho_pos.le γ.1.length)]
  calc
    ‖repPt D A hcard k - attPt D A hcard k‖ *
        ‖(evalSL2 D A hcard γ.1).chi (repPt D A hcard k)‖ *
        ‖(evalSL2 D A hcard γ.1).chi (attPt D A hcard k)‖
        = ‖repPt D A hcard k - attPt D A hcard k‖ *
            (‖(evalSL2 D A hcard γ.1).chi (repPt D A hcard k)‖ *
              ‖(evalSL2 D A hcard γ.1).chi (attPt D A hcard k)‖) := by ring
    _ ≤ ‖repPt D A hcard k - attPt D A hcard k‖ * (C₀ * ρ ^ γ.1.length) :=
          mul_le_mul_of_nonneg_left hprod_le hdiff_pos.le
    _ = (‖repPt D A hcard k - attPt D A hcard k‖ * C₀) * ρ ^ γ.1.length := by ring

lemma poincareTerm_eq_div {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (γ : RightCosetRep (A.card - 1) k) {z : ℂ}
    (h1 : z ≠ (evalSL2 D A hcard γ.1).act (repPt D A hcard k))
    (h2 : z ≠ (evalSL2 D A hcard γ.1).act (attPt D A hcard k)) :
    poincareTerm D A hcard k γ z =
      ((evalSL2 D A hcard γ.1).act (repPt D A hcard k) -
        (evalSL2 D A hcard γ.1).act (attPt D A hcard k)) /
        ((z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)) *
          (z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k))) := by
  have h1' : z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k) ≠ 0 := sub_ne_zero.mpr h1
  have h2' : z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k) ≠ 0 := sub_ne_zero.mpr h2
  simp only [poincareTerm]
  rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ h1' h2']
  congr 1
  ring

lemma summable_coset_geom {g : ℕ} {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ((2 * g - 1 : ℕ) : ℝ) * ρ < 1)
    (k : Fin g) {M : ℝ} (hM : 0 ≤ M) :
    Summable (fun γ : RightCosetRep g k => M * ρ ^ γ.1.length) := by
  have hfull : Summable (fun w : SWord g => M * ρ ^ w.length) :=
    SWord.summable_of_geom_bound hM hρ0 hρ1 (fun _ => mul_nonneg hM (pow_nonneg hρ0 _))
      (fun _ => le_rfl)
  exact hfull.comp_injective Subtype.val_injective

/-- For any `z₀ ∈ extDomainScaled (3/4)`, there is `δ > 0` such that on `ball z₀ δ` every point
is at distance at least `δ` from every pole `γ(repPt k)` and `γ(attPt k)`. -/
lemma exists_ball_pole_dist_ge {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ extDomainScaled D A hcard (3 / 4)) :
    ∃ δ : ℝ, 0 < δ ∧ ball z₀ δ ⊆ extDomainScaled D A hcard (3 / 4) ∧
      ∀ (k : Fin (A.card - 1)) (γ : RightCosetRep (A.card - 1) k) (z : ℂ),
        z ∈ ball z₀ δ →
          δ ≤ ‖z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)‖ ∧
          δ ≤ ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ := by
  have hopen := isOpen_extDomainScaled D A hcard (3 / 4)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hopen z₀ hz₀
  refine ⟨r / 2, half_pos hr_pos, (ball_subset_ball (by linarith)).trans hr_sub, fun k γ z hz => ?_⟩
  have hdist_ge : ∀ p ∈ ⋃ s : SignedGen (A.card - 1),
      closedBall (schottkyCenter D A hcard s) ((3 / 4) * schottkyRadius D A hcard s),
      r / 2 ≤ ‖z - p‖ := by
    intro p hp
    have hp_not : p ∉ ball z₀ r := fun h => hr_sub h hp
    rw [mem_ball, not_lt] at hp_not
    rw [mem_ball] at hz
    have htri := dist_triangle z₀ z p
    rw [dist_comm z₀ p, dist_comm z₀ z] at htri
    rw [← dist_eq_norm]
    linarith
  have hp := poles_mem_scaled_union hsep k γ
  exact ⟨hdist_ge _ hp.1, hdist_ge _ hp.2⟩

/-- Uniform M-test bound on `ball z₀ δ` around any point `z₀ ∈ extDomainScaled (3/4)`. -/
lemma norm_poincareTerm_le_on_ball {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z₀ : ℂ} (hz₀ : z₀ ∈ extDomainScaled D A hcard (3 / 4)) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ball z₀ δ ⊆ extDomainScaled D A hcard (3 / 4) ∧
      ∀ (γ : RightCosetRep (A.card - 1) k) (z : ℂ), z ∈ ball z₀ δ →
        ‖poincareTerm D A hcard k γ z‖ ≤ M * ρ ^ γ.1.length := by
  obtain ⟨δ, hδ, hsub, hdist⟩ := exists_ball_pole_dist_ge hsep hz₀
  obtain ⟨C, hC, hnum⟩ := norm_pole_diff_le hsep k
  refine ⟨δ, C / δ ^ 2, hδ, div_pos hC (sq_pos_of_pos hδ), hsub, fun γ z hz => ?_⟩
  have hne := ne_poles_of_mem_extDomainScaled hsep k γ (hsub hz)
  have hd := hdist k γ z hz
  rw [poincareTerm_eq_div D A hcard k γ hne.1 hne.2, norm_div, norm_mul]
  have hden : δ ^ 2 ≤ ‖z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)‖ *
      ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ := by
    rw [sq]
    exact mul_le_mul hd.1 hd.2 hδ.le (norm_nonneg _)
  calc
    ‖(evalSL2 D A hcard γ.1).act (repPt D A hcard k) -
        (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ /
      (‖z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)‖ *
        ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖)
        ≤ (C * ρ ^ γ.1.length) / δ ^ 2 :=
          div_le_div₀ (mul_nonneg hC.le (pow_nonneg hsep.rho_pos.le _))
            (hnum γ) (sq_pos_of_pos hδ) hden
    _ = (C / δ ^ 2) * ρ ^ γ.1.length := by ring

/-- **Absolute convergence** of the Poincaré series at every `z ∈ extDomainScaled (3/4)`. -/
theorem summable_poincareTerm {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    Summable (fun γ : RightCosetRep (A.card - 1) k => poincareTerm D A hcard k γ z) := by
  obtain ⟨δ, M, hδ, hM, _, hle⟩ := norm_poincareTerm_le_on_ball hsep k hz
  have hu := summable_coset_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one k hM.le
  exact hu.of_norm_bounded fun γ => hle γ z (mem_ball_self hδ)

theorem summable_norm_poincareTerm {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    Summable (fun γ : RightCosetRep (A.card - 1) k => ‖poincareTerm D A hcard k γ z‖) := by
  obtain ⟨δ, M, hδ, hM, _, hle⟩ := norm_poincareTerm_le_on_ball hsep k hz
  have hu := summable_coset_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one k hM.le
  exact hu.of_nonneg_of_le (fun _ => norm_nonneg _) fun γ => hle γ z (mem_ball_self hδ)

/-- **Locally uniform convergence** of the Poincaré 1-form series on the open domain
`extDomainScaled (3/4)` (which contains `(D.unionSet A)ᶜ ∪ frontier (D.unionSet A) ∪ σ_ref((D.unionSet A)ᶜ)`). -/
theorem tendstoLocallyUniformlyOn_poincareForm {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    TendstoLocallyUniformlyOn
      (fun (s : Finset (RightCosetRep (A.card - 1) k)) (z : ℂ) =>
        (2 * Real.pi * Complex.I)⁻¹ * ∑ γ ∈ s, poincareTerm D A hcard k γ z)
      (poincareForm D A hcard k) atTop (extDomainScaled D A hcard (3 / 4)) := by
  intro u hu z₀ hz₀
  obtain ⟨δ, M, hδ, hM, _, hle⟩ := norm_poincareTerm_le_on_ball hsep k hz₀
  have hu_sum := summable_coset_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one k
    (mul_nonneg (norm_nonneg ((2 * Real.pi * Complex.I)⁻¹)) hM.le)
  have htsum : TendstoUniformlyOn
      (fun (s : Finset (RightCosetRep (A.card - 1) k)) (z : ℂ) =>
        ∑ γ ∈ s, ((2 * Real.pi * Complex.I)⁻¹ * poincareTerm D A hcard k γ z))
      (fun z : ℂ => ∑' γ : RightCosetRep (A.card - 1) k,
        ((2 * Real.pi * Complex.I)⁻¹ * poincareTerm D A hcard k γ z))
      atTop (ball z₀ δ) := by
    refine tendstoUniformlyOn_tsum hu_sum fun γ z hz => ?_
    rw [norm_mul]
    calc
      ‖(2 * Real.pi * Complex.I)⁻¹‖ * ‖poincareTerm D A hcard k γ z‖
          ≤ ‖(2 * Real.pi * Complex.I)⁻¹‖ * (M * ρ ^ γ.1.length) :=
            mul_le_mul_of_nonneg_left (hle γ z hz) (norm_nonneg _)
      _ = (‖(2 * Real.pi * Complex.I)⁻¹‖ * M) * ρ ^ γ.1.length := by ring
  have htsum' : TendstoUniformlyOn
      (fun (s : Finset (RightCosetRep (A.card - 1) k)) (z : ℂ) =>
        (2 * Real.pi * Complex.I)⁻¹ * ∑ γ ∈ s, poincareTerm D A hcard k γ z)
      (poincareForm D A hcard k) atTop (ball z₀ δ) := by
    refine (htsum.congr_right fun z _ => ?_).congr (Eventually.of_forall fun s z _ => ?_)
    · simp only [poincareForm, tsum_mul_left]
    · simp only [Finset.mul_sum]
  exact ⟨ball z₀ δ, nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ hδ), htsum' u hu⟩

/-- **Holomorphicity** of `poincareForm k` on `extDomainScaled (3/4)`. -/
theorem differentiableOn_poincareForm {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    DifferentiableOn ℂ (poincareForm D A hcard k) (extDomainScaled D A hcard (3 / 4)) := by
  intro z₀ hz₀
  obtain ⟨δ, M, hδ, hM, hsub, hle⟩ := norm_poincareTerm_le_on_ball hsep k hz₀
  have hu := summable_coset_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one k hM.le
  have hdiff_terms : ∀ γ : RightCosetRep (A.card - 1) k,
      DifferentiableOn ℂ (poincareTerm D A hcard k γ) (ball z₀ δ) := by
    intro γ
    refine DifferentiableOn.sub ?_ ?_
    · refine DifferentiableOn.inv (differentiableOn_id.sub (differentiableOn_const _)) fun z hz => ?_
      exact sub_ne_zero.mpr (ne_poles_of_mem_extDomainScaled hsep k γ (hsub hz)).1
    · refine DifferentiableOn.inv (differentiableOn_id.sub (differentiableOn_const _)) fun z hz => ?_
      exact sub_ne_zero.mpr (ne_poles_of_mem_extDomainScaled hsep k γ (hsub hz)).2
  have hdiff_sum : DifferentiableOn ℂ
      (fun z : ℂ => ∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z)
      (ball z₀ δ) :=
    Complex.differentiableOn_tsum_of_summable_norm hu hdiff_terms isOpen_ball hle
  have hdiff_at : DifferentiableAt ℂ (poincareForm D A hcard k) z₀ :=
    ((hdiff_sum.differentiableAt (Metric.ball_mem_nhds z₀ hδ)).const_mul _)
  exact hdiff_at.differentiableWithinAt

/-- **Holomorphicity** of `poincareForm k` on `Ω_{7/8} ∪ σ_ref(Ω_{7/8})`. -/
theorem differentiableOn_poincareForm_shrunkDomain {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    DifferentiableOn ℂ (poincareForm D A hcard k)
      (shrunkDomain D A (7 / 8) ∪
        circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) ''
          shrunkDomain D A (7 / 8)) :=
  (differentiableOn_poincareForm hsep k).mono (shrunkDomain_and_refImage_subset_extDomainScaled hsep)

/-- **`O(1/z²)` decay at infinity** for `poincareForm D A hcard k`. -/
theorem poincareForm_decay_at_infty {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    ∃ C R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      ‖poincareForm D A hcard k z‖ ≤ C / ‖z‖ ^ 2 := by
  have hg_pos : 0 < A.card - 1 := by omega
  let s₀ : SignedGen (A.card - 1) := (⟨0, hg_pos⟩, true)
  have huniv : (Finset.univ : Finset (SignedGen (A.card - 1))).Nonempty := ⟨s₀, Finset.mem_univ _⟩
  let R_all : ℝ :=
    Finset.univ.sup' huniv (fun s => ‖schottkyCenter D A hcard s‖ + schottkyRadius D A hcard s) + 1
  have hR_all_pos : 0 < R_all := by
    have h1 := Finset.le_sup' (f := fun s => ‖schottkyCenter D A hcard s‖ + schottkyRadius D A hcard s)
      (Finset.mem_univ s₀)
    have h2 : 0 < ‖schottkyCenter D A hcard s₀‖ + schottkyRadius D A hcard s₀ :=
      add_pos_of_nonneg_of_pos (norm_nonneg _) (schottkyRadius_pos D A hcard s₀)
    linarith
  obtain ⟨C₁, hC₁, hnum⟩ := norm_pole_diff_le hsep k
  have hsum_ρ : Summable (fun γ : RightCosetRep (A.card - 1) k => (1 : ℝ) * ρ ^ γ.1.length) :=
    summable_coset_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one k zero_le_one
  let S_ρ : ℝ := ∑' γ : RightCosetRep (A.card - 1) k, (1 : ℝ) * ρ ^ γ.1.length
  refine ⟨‖(2 * Real.pi * Complex.I)⁻¹‖ * (4 * C₁ * S_ρ), 2 * R_all, by linarith, fun z hz => ?_⟩
  have hz_pos : 0 < ‖z‖ := by linarith
  have hpole_norm : ∀ p ∈ ⋃ s : SignedGen (A.card - 1),
      closedBall (schottkyCenter D A hcard s) ((3 / 4) * schottkyRadius D A hcard s),
      ‖p‖ ≤ R_all := by
    intro p hp
    simp only [mem_iUnion, mem_closedBall, dist_eq_norm] at hp
    rcases hp with ⟨s, hs⟩
    have hsup := Finset.le_sup'
      (f := fun s => ‖schottkyCenter D A hcard s‖ + schottkyRadius D A hcard s)
      (Finset.mem_univ s)
    have htri := norm_add_le (p - schottkyCenter D A hcard s) (schottkyCenter D A hcard s)
    have hsum : p - schottkyCenter D A hcard s + schottkyCenter D A hcard s = p := by ring
    rw [hsum] at htri
    linarith [schottkyRadius_pos D A hcard s]
  have hterm_le : ∀ γ : RightCosetRep (A.card - 1) k,
      ‖poincareTerm D A hcard k γ z‖ ≤ (4 * C₁ / ‖z‖ ^ 2) * ((1 : ℝ) * ρ ^ γ.1.length) := by
    intro γ
    have hp := poles_mem_scaled_union hsep k γ
    have hp1 := hpole_norm _ hp.1
    have hp2 := hpole_norm _ hp.2
    have hd1 : ‖z‖ / 2 ≤ ‖z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)‖ := by
      have htri := norm_add_le (z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k))
        ((evalSL2 D A hcard γ.1).act (repPt D A hcard k))
      have hs : z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k) +
          (evalSL2 D A hcard γ.1).act (repPt D A hcard k) = z := by ring
      rw [hs] at htri
      linarith
    have hd2 : ‖z‖ / 2 ≤ ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ := by
      have htri := norm_add_le (z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k))
        ((evalSL2 D A hcard γ.1).act (attPt D A hcard k))
      have hs : z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k) +
          (evalSL2 D A hcard γ.1).act (attPt D A hcard k) = z := by ring
      rw [hs] at htri
      linarith
    have hne1 : z ≠ (evalSL2 D A hcard γ.1).act (repPt D A hcard k) :=
      sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
    have hne2 : z ≠ (evalSL2 D A hcard γ.1).act (attPt D A hcard k) :=
      sub_ne_zero.mp (norm_pos_iff.mp (by linarith))
    rw [poincareTerm_eq_div D A hcard k γ hne1 hne2, norm_div, norm_mul]
    have hden : (‖z‖ / 2) * (‖z‖ / 2) ≤
        ‖z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)‖ *
        ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ :=
      mul_le_mul hd1 hd2 (by linarith) (norm_nonneg _)
    calc
      ‖(evalSL2 D A hcard γ.1).act (repPt D A hcard k) -
          (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ /
        (‖z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)‖ *
          ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖)
          ≤ (C₁ * ρ ^ γ.1.length) / ((‖z‖ / 2) * (‖z‖ / 2)) :=
            div_le_div₀ (mul_nonneg hC₁.le (pow_nonneg hsep.rho_pos.le _))
              (hnum γ) (by positivity) hden
      _ = (4 * C₁ / ‖z‖ ^ 2) * ((1 : ℝ) * ρ ^ γ.1.length) := by ring
  have hsum_bound : Summable (fun γ : RightCosetRep (A.card - 1) k =>
      (4 * C₁ / ‖z‖ ^ 2) * ((1 : ℝ) * ρ ^ γ.1.length)) :=
    hsum_ρ.mul_left _
  have hsum_norm : Summable (fun γ : RightCosetRep (A.card - 1) k =>
      ‖poincareTerm D A hcard k γ z‖) :=
    hsum_bound.of_nonneg_of_le (fun _ => norm_nonneg _) hterm_le
  rw [poincareForm, norm_mul]
  have htsum_le : ‖∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z‖ ≤
      (4 * C₁ / ‖z‖ ^ 2) * S_ρ := by
    calc
      ‖∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z‖
          ≤ ∑' γ : RightCosetRep (A.card - 1) k, ‖poincareTerm D A hcard k γ z‖ :=
            norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' γ : RightCosetRep (A.card - 1) k,
            (4 * C₁ / ‖z‖ ^ 2) * ((1 : ℝ) * ρ ^ γ.1.length) :=
            hsum_norm.tsum_le_tsum hterm_le hsum_bound
      _ = (4 * C₁ / ‖z‖ ^ 2) * S_ρ := tsum_mul_left
  calc
    ‖(2 * Real.pi * Complex.I)⁻¹‖ *
        ‖∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z‖
        ≤ ‖(2 * Real.pi * Complex.I)⁻¹‖ * ((4 * C₁ / ‖z‖ ^ 2) * S_ρ) :=
          mul_le_mul_of_nonneg_left htsum_le (norm_nonneg _)
    _ = ‖(2 * Real.pi * Complex.I)⁻¹‖ * (4 * C₁ * S_ρ) / ‖z‖ ^ 2 := by ring

/-! ### Exact `Γ`-Invariance, Schwarz Symmetry, and Boundary Reality -/

/-- **Exact `Γ`-Invariance as a 1-Form**: for every `η : SWord (A.card - 1)` and every
`z ∈ extDomainScaled (3/4)` with `(evalSL2 η).denom z ≠ 0`,
`v_k(η · z) * χ(η, z)² = v_k(z)`. -/
theorem poincareForm_gamma_invariant {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) (η : SWord (A.card - 1)) {z : ℂ}
    (hz : z ∈ extDomainScaled D A hcard (3 / 4))
    (hden : (evalSL2 D A hcard η).denom z ≠ 0) :
    poincareForm D A hcard k ((evalSL2 D A hcard η).act z) *
        ((evalSL2 D A hcard η).chi z) ^ 2 =
      poincareForm D A hcard k z := by
  have hterm : ∀ γ : RightCosetRep (A.card - 1) k,
      poincareTerm D A hcard k (cosetLeftMulEquiv k η γ) ((evalSL2 D A hcard η).act z) *
        ((evalSL2 D A hcard η).chi z) ^ 2 = poincareTerm D A hcard k γ z := by
    intro γ
    have hp := evalSL2_act_poles_cosetLeftMul D A hcard k η γ
    have hne := ne_poles_of_mem_extDomainScaled hsep k γ hz
    simp only [poincareTerm, ← hp.2.1, ← hp.2.2.2]
    exact MobiusSL2.elementary_form_mobius_invariance (evalSL2 D A hcard η) hden hp.1 hp.2.2.1
      hne.1 hne.2
  have hsum_rhs : HasSum (fun γ : RightCosetRep (A.card - 1) k => poincareTerm D A hcard k γ z)
      (∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z) :=
    (summable_poincareTerm hsep k hz).hasSum
  have hχ2_ne : ((evalSL2 D A hcard η).chi z) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (inv_ne_zero hden)
  have hsum_lhs : HasSum
      (fun γ : RightCosetRep (A.card - 1) k =>
        poincareTerm D A hcard k (cosetLeftMulEquiv k η γ) ((evalSL2 D A hcard η).act z))
      ((∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z) *
        (((evalSL2 D A hcard η).chi z) ^ 2)⁻¹) := by
    have h1 := hsum_rhs.mul_right (((evalSL2 D A hcard η).chi z) ^ 2)⁻¹
    refine h1.congr_fun fun γ => ?_
    rw [← hterm γ, mul_inv_cancel_right₀ hχ2_ne]
  have htsum_eq : (∑' γ : RightCosetRep (A.card - 1) k,
        poincareTerm D A hcard k γ ((evalSL2 D A hcard η).act z)) *
        ((evalSL2 D A hcard η).chi z) ^ 2 =
      ∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z := by
    rw [← (cosetLeftMulEquiv k η).tsum_eq, hsum_lhs.tsum_eq, inv_mul_cancel_right₀ hχ2_ne]
  simp only [poincareForm, mul_assoc, htsum_eq]

/-- Corollary: `Γ`-invariance on `extDomainScaled (7/8)` (including `F_ext` and all `∂D_j`)
without an explicit denominator hypothesis. -/
theorem poincareForm_gamma_invariant_on_extDomainScaled {n : ℕ} {D : DiskFamily n}
    {A : Finset (Fin n)} {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) (η : SWord (A.card - 1)) {z : ℂ}
    (hz : z ∈ extDomainScaled D A hcard (7 / 8)) :
    poincareForm D A hcard k ((evalSL2 D A hcard η).act z) *
        ((evalSL2 D A hcard η).chi z) ^ 2 =
      poincareForm D A hcard k z := by
  obtain ⟨_, _, hbd⟩ := norm_chi_sq_evalSL2_le_on_extDomainScaled hsep
  have hz34 : z ∈ extDomainScaled D A hcard (3 / 4) := fun hmem => by
    apply hz
    simp only [mem_iUnion] at hmem ⊢
    rcases hmem with ⟨s, hs⟩
    exact ⟨s, closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s]) hs⟩
  exact poincareForm_gamma_invariant hsep k η hz34 (hbd η z hz).1

/-- Exact term-by-term circle-inversion transformation of the elementary 1-form. -/
private lemma elementary_form_circleInv_symmetry {z₀ z a b : ℂ} {r : ℝ}
    (hr : r ≠ 0) (hz : z ≠ z₀) (ha : a ≠ z₀) (hb : b ≠ z₀) (hza : z ≠ a) (hzb : z ≠ b) :
    ((circleInv z₀ r z - circleInv z₀ r b)⁻¹ - (circleInv z₀ r z - circleInv z₀ r a)⁻¹) *
        (-((r ^ 2 : ℝ) : ℂ) / (starRingEnd ℂ (z - z₀)) ^ 2) =
      -starRingEnd ℂ ((z - a)⁻¹ - (z - b)⁻¹) := by
  have hr2 : ((r ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hr
  have hz0 : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
  have hcz : starRingEnd ℂ (z - z₀) ≠ 0 := by rwa [map_ne_zero]
  have hstep : ∀ {u : ℂ}, u ≠ z₀ → z ≠ u →
      (circleInv z₀ r z - circleInv z₀ r u)⁻¹ *
          (-((r ^ 2 : ℝ) : ℂ) / (starRingEnd ℂ (z - z₀)) ^ 2) =
        starRingEnd ℂ ((z - u)⁻¹ - (z - z₀)⁻¹) := by
    intro u hu hzu
    have hzu' : z - u ≠ 0 := sub_ne_zero.mpr hzu
    have hcu : starRingEnd ℂ (u - z₀) ≠ 0 := by rw [map_ne_zero]; exact sub_ne_zero.mpr hu
    have hczu : starRingEnd ℂ (z - u) ≠ 0 := by rwa [map_ne_zero]
    rw [circleInv_sub_circleInv hz hu, inv_div]
    have hpf : (z - u)⁻¹ - (z - z₀)⁻¹ = (u - z₀) / ((z - u) * (z - z₀)) := by
      rw [inv_eq_one_div, inv_eq_one_div, div_sub_div _ _ hzu' hz0]
      congr 1; ring
    rw [hpf, map_div₀, map_mul]
    rw [div_mul_div_comm]
    have hnum_eq : starRingEnd ℂ (z - z₀) * starRingEnd ℂ (u - z₀) * -((r ^ 2 : ℝ) : ℂ) =
        starRingEnd ℂ (u - z₀) * (-((r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z - z₀)) := by ring
    have hden_eq : -((r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z - u) * (starRingEnd ℂ (z - z₀)) ^ 2 =
        (starRingEnd ℂ (z - u) * starRingEnd ℂ (z - z₀)) *
          (-((r ^ 2 : ℝ) : ℂ) * starRingEnd ℂ (z - z₀)) := by ring
    rw [hnum_eq, hden_eq, mul_div_mul_right _ _ (mul_ne_zero (neg_ne_zero.mpr hr2) hcz)]
  rw [sub_mul, hstep hb hzb, hstep ha hza, ← map_sub, ← map_neg]
  congr 1
  ring

private lemma circleInv_ref_poles {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (γ : RightCosetRep (A.card - 1) k) :
    (evalSL2 D A hcard γ.1).act (repPt D A hcard k) ≠ D.center (refIdx A hcard) ∧
    (evalSL2 D A hcard γ.1).act (attPt D A hcard k) ≠ D.center (refIdx A hcard) ∧
    circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
        ((evalSL2 D A hcard γ.1).act (repPt D A hcard k)) =
      (evalSL2 D A hcard (RightCosetRep.conjEquiv k γ).1).act (attPt D A hcard k) ∧
    circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
        ((evalSL2 D A hcard γ.1).act (attPt D A hcard k)) =
      (evalSL2 D A hcard (RightCosetRep.conjEquiv k γ).1).act (repPt D A hcard k) := by
  have hrep_out : ∀ s_last, γ.1.1.getLast? = some s_last →
      repPt D A hcard k ∉ schottkyDisk D A hcard s_last.inv := by
    intro s_last hlast
    have hne : (k, false) ≠ s_last.inv := fun h =>
      γ.last_fst_ne hlast (by
        have := congrArg SignedGen.inv h
        simpa [SignedGen.inv] using congrArg Prod.fst this.symm)
    exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne)
      (ball_subset_closedBall (repPt_mem_ball D A hcard k))
  have hatt_out : ∀ s_last, γ.1.1.getLast? = some s_last →
      attPt D A hcard k ∉ schottkyDisk D A hcard s_last.inv := by
    intro s_last hlast
    have hne : (k, true) ≠ s_last.inv := fun h =>
      γ.last_fst_ne hlast (by
        have := congrArg SignedGen.inv h
        simpa [SignedGen.inv] using congrArg Prod.fst this.symm)
    exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne)
      (ball_subset_closedBall (attPt_mem_ball_refImage D A hcard k))
  have hrep_ne_zn : repPt D A hcard k ≠ D.center (refIdx A hcard) :=
    fun h => refCenter_notMem_activeDisk D A hcard k (h ▸ ball_subset_closedBall (repPt_mem_ball D A hcard k))
  have hatt_ne_zn : attPt D A hcard k ≠ D.center (refIdx A hcard) :=
    fun h => refCenter_notMem_refImage D A hcard k (h ▸ ball_subset_closedBall (attPt_mem_ball_refImage D A hcard k))
  have hne_zn : (evalSL2 D A hcard γ.1).act (repPt D A hcard k) ≠ D.center (refIdx A hcard) ∧
      (evalSL2 D A hcard γ.1).act (attPt D A hcard k) ≠ D.center (refIdx A hcard) := by
    by_cases h1 : γ.1 = 1
    · rw [h1, evalSL2_one, MobiusSL2.act_one, MobiusSL2.act_one]
      exact ⟨hrep_ne_zn, hatt_ne_zn⟩
    · have hnil : γ.1.1 ≠ [] := fun h => h1 ((SWord.eq_one_iff_val_nil γ.1).mpr h)
      obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
      obtain ⟨s_last, hlast⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hnil)
      have hpp_r := evalSL2_ping_pong D A hcard hhead hlast (hrep_out s_last hlast)
      have hpp_a := evalSL2_ping_pong D A hcard hhead hlast (hatt_out s_last hlast)
      exact ⟨fun h => refCenter_notMem_schottkyDisk D A hcard s₁ (h ▸ ball_subset_closedBall hpp_r.2),
        fun h => refCenter_notMem_schottkyDisk D A hcard s₁ (h ▸ ball_subset_closedBall hpp_a.2)⟩
  refine ⟨hne_zn.1, hne_zn.2, ?_, ?_⟩
  · change circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
        ((evalList D A hcard γ.1.1).act (repPt D A hcard k)) =
      (evalList D A hcard (γ.1.1.map SignedGen.inv)).act (attPt D A hcard k)
    rw [circleInv_ref_evalList_act D A hcard γ.1.1 γ.1.2 hrep_out hrep_ne_zn,
      circleInv_ref_repPt D A hcard k]
  · change circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
        ((evalList D A hcard γ.1.1).act (attPt D A hcard k)) =
      (evalList D A hcard (γ.1.1.map SignedGen.inv)).act (repPt D A hcard k)
    rw [circleInv_ref_evalList_act D A hcard γ.1.1 γ.1.2 hatt_out hatt_ne_zn,
      circleInv_ref_attPt D A hcard k]

/-- **Exact Schwarz Symmetry under `σ_ref`**:
`v_k(σ_ref z) * (-r_n² / conj(z - z_n)²) = conj(v_k(z))`. -/
theorem poincareForm_schwarz_symmetry {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (3 / 4))
    (hzn : z ≠ D.center (refIdx A hcard)) :
    poincareForm D A hcard k
        (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z) *
        (-((D.radius (refIdx A hcard) ^ 2 : ℝ) : ℂ) /
          (starRingEnd ℂ (z - D.center (refIdx A hcard))) ^ 2) =
      starRingEnd ℂ (poincareForm D A hcard k z) := by
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  set fac : ℂ := -((r_n ^ 2 : ℝ) : ℂ) / (starRingEnd ℂ (z - z_n)) ^ 2
  have hfac_ne : fac ≠ 0 := by
    refine div_ne_zero (neg_ne_zero.mpr (by exact_mod_cast pow_ne_zero 2 (D.radius_pos _).ne')) ?_
    refine pow_ne_zero 2 ?_
    rw [map_ne_zero]
    exact sub_ne_zero.mpr hzn
  have hterm : ∀ γ : RightCosetRep (A.card - 1) k,
      poincareTerm D A hcard k (RightCosetRep.conjEquiv k γ) (circleInv z_n r_n z) * fac =
        -starRingEnd ℂ (poincareTerm D A hcard k γ z) := by
    intro γ
    have hp := circleInv_ref_poles D A hcard k γ
    have hne := ne_poles_of_mem_extDomainScaled hsep k γ hz
    simp only [poincareTerm, ← hp.2.2.1, ← hp.2.2.2]
    exact elementary_form_circleInv_symmetry (D.radius_pos (refIdx A hcard)).ne'
      hzn hp.1 hp.2.1 hne.1 hne.2
  have hsum_z : HasSum (fun γ : RightCosetRep (A.card - 1) k => poincareTerm D A hcard k γ z)
      (∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z) :=
    (summable_poincareTerm hsep k hz).hasSum
  have hsum_conj : HasSum
      (fun γ : RightCosetRep (A.card - 1) k => -starRingEnd ℂ (poincareTerm D A hcard k γ z))
      (-starRingEnd ℂ (∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z)) := by
    have h1 := hsum_z.map (starRingEnd ℂ) Complex.continuous_conj
    exact h1.neg
  have hsum_lhs : HasSum
      (fun γ : RightCosetRep (A.card - 1) k =>
        poincareTerm D A hcard k (RightCosetRep.conjEquiv k γ) (circleInv z_n r_n z))
      ((-starRingEnd ℂ (∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z)) * fac⁻¹) := by
    have h1 := hsum_conj.mul_right fac⁻¹
    refine h1.congr_fun fun γ => ?_
    rw [← hterm γ, mul_inv_cancel_right₀ hfac_ne]
  have htsum_eq : (∑' γ : RightCosetRep (A.card - 1) k,
        poincareTerm D A hcard k γ (circleInv z_n r_n z)) * fac =
      -starRingEnd ℂ (∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z) := by
    rw [← (RightCosetRep.conjEquiv k).tsum_eq, hsum_lhs.tsum_eq, inv_mul_cancel_right₀ hfac_ne]
  have hconj_pref : starRingEnd ℂ ((2 * Real.pi * Complex.I)⁻¹) = -(2 * Real.pi * Complex.I)⁻¹ := by
    rw [map_inv₀, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    ring
  rw [poincareForm, poincareForm, mul_assoc, htsum_eq, map_mul, hconj_pref]
  ring

/-- **Exact Boundary Reality**: on every boundary circle `∂D_j` (`j ∈ A`),
`Im(v_k(z_j + r_j e^{iθ}) * i e^{iθ}) = 0`. -/
theorem poincareForm_boundary_real {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {j : Fin n} (hj : j ∈ A) (θ : ℝ) :
    (poincareForm D A hcard k (radialPoint D j θ 0) *
      (Complex.I * Complex.exp ((θ : ℂ) * Complex.I))).im = 0 := by
  set e : ℂ := Complex.exp ((θ : ℂ) * Complex.I)
  have he_ne : e ≠ 0 := Complex.exp_ne_zero _
  have hie_ne : Complex.I * e ≠ 0 := mul_ne_zero Complex.I_ne_zero he_ne
  have hconj_e : starRingEnd ℂ e = e⁻¹ := by
    simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, Complex.exp_neg]
  have hconj_ie : starRingEnd ℂ (Complex.I * e) = (Complex.I * e)⁻¹ := by
    rw [map_mul, Complex.conj_I, hconj_e, mul_inv, Complex.inv_I]
  have hmem34 : radialPoint D j θ 0 ∈ extDomainScaled D A hcard (3 / 4) :=
    radialPoint_mem_extDomainScaled D A hcard hj θ (by norm_num)
  rw [← Complex.conj_eq_iff_im]
  rcases (mem_A_iff_activeIdx_or_refIdx A hcard).mp hj with ⟨m, rfl⟩ | rfl
  · -- Active circle ∂D_m
    set ζ := radialPoint D (activeIdx A hcard m) θ 0
    have hζ_ne_zn : ζ ≠ D.center (refIdx A hcard) := by
      intro hEq
      have hsep_m := D.disjoint (activeIdx A hcard m) (refIdx A hcard) (activeIdx_ne_refIdx A hcard m)
      have hnorm : ‖ζ - D.center (activeIdx A hcard m)‖ = D.radius (activeIdx A hcard m) := by
        simp [ζ, radialPoint, Real.norm_of_nonneg (D.radius_pos _).le]
      rw [hEq, norm_sub_rev, ← dist_eq_norm] at hnorm
      linarith [D.radius_pos (refIdx A hcard)]
    have hinv := poincareForm_gamma_invariant hsep k (SWord.ofGen (m, true)) hmem34
      (by simpa [evalSL2_ofGen, evalGen] using genSL2_denom_radialPoint_ne_zero D A hcard m θ)
    simp only [evalSL2_ofGen, evalGen, ↓reduceIte] at hinv
    have hact_ζ : (genSL2 D A hcard m).act ζ =
        circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) ζ :=
      act_genSL2_radialPoint D A hcard m θ
    have hchi_ζ : (genSL2 D A hcard m).chi ζ =
        (D.radius (refIdx A hcard) : ℂ) /
          (e * starRingEnd ℂ (ζ - D.center (refIdx A hcard))) :=
      chi_genSL2_radialPoint D A hcard m θ
    rw [hact_ζ, hchi_ζ] at hinv
    have hschw := poincareForm_schwarz_symmetry hsep k hmem34 hζ_ne_zn
    have hchi_sq : ((D.radius (refIdx A hcard) : ℂ) /
        (e * starRingEnd ℂ (ζ - D.center (refIdx A hcard)))) ^ 2 =
        (Complex.I * e)⁻¹ ^ 2 *
          (-((D.radius (refIdx A hcard) ^ 2 : ℝ) : ℂ) /
            (starRingEnd ℂ (ζ - D.center (refIdx A hcard))) ^ 2) := by
      have hcz : starRingEnd ℂ (ζ - D.center (refIdx A hcard)) ≠ 0 := by
        rw [map_ne_zero]; exact sub_ne_zero.mpr hζ_ne_zn
      push_cast
      rw [div_pow, mul_pow, inv_pow, mul_pow, Complex.I_sq]
      field_simp [he_ne, hcz]
    have hvk_eq : poincareForm D A hcard k ζ =
        (Complex.I * e)⁻¹ ^ 2 * starRingEnd ℂ (poincareForm D A hcard k ζ) := by
      calc
        poincareForm D A hcard k ζ
            = poincareForm D A hcard k
                (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) ζ) *
                ((D.radius (refIdx A hcard) : ℂ) /
                  (e * starRingEnd ℂ (ζ - D.center (refIdx A hcard)))) ^ 2 := hinv.symm
        _ = poincareForm D A hcard k
                (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) ζ) *
                ((Complex.I * e)⁻¹ ^ 2 *
                  (-((D.radius (refIdx A hcard) ^ 2 : ℝ) : ℂ) /
                    (starRingEnd ℂ (ζ - D.center (refIdx A hcard))) ^ 2)) := by rw [hchi_sq]
        _ = (Complex.I * e)⁻¹ ^ 2 *
                (poincareForm D A hcard k
                  (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) ζ) *
                  (-((D.radius (refIdx A hcard) ^ 2 : ℝ) : ℂ) /
                    (starRingEnd ℂ (ζ - D.center (refIdx A hcard))) ^ 2)) := by ring
        _ = (Complex.I * e)⁻¹ ^ 2 * starRingEnd ℂ (poincareForm D A hcard k ζ) := by rw [hschw]
    rw [map_mul, hconj_ie]
    calc
      starRingEnd ℂ (poincareForm D A hcard k ζ) * (Complex.I * e)⁻¹
          = ((Complex.I * e)⁻¹ ^ 2 * starRingEnd ℂ (poincareForm D A hcard k ζ)) *
              (Complex.I * e) := by
            rw [sq]
            calc
              starRingEnd ℂ (poincareForm D A hcard k ζ) * (Complex.I * e)⁻¹
                  = (Complex.I * e)⁻¹ * starRingEnd ℂ (poincareForm D A hcard k ζ) *
                      ((Complex.I * e)⁻¹ * (Complex.I * e)) := by
                    rw [inv_mul_cancel₀ hie_ne]; ring
              _ = (Complex.I * e)⁻¹ * (Complex.I * e)⁻¹ *
                    starRingEnd ℂ (poincareForm D A hcard k ζ) * (Complex.I * e) := by ring
      _ = poincareForm D A hcard k ζ * (Complex.I * e) := by rw [← hvk_eq]
  · -- Reference circle ∂D_ref
    set ζ := radialPoint D (refIdx A hcard) θ 0
    have hrn_ne : (D.radius (refIdx A hcard) : ℂ) ≠ 0 := by
      exact_mod_cast (D.radius_pos (refIdx A hcard)).ne'
    have hζ_sub : ζ - D.center (refIdx A hcard) = (D.radius (refIdx A hcard) : ℂ) * e := by
      simp [ζ, radialPoint, e]
    have hζ_ne_zn : ζ ≠ D.center (refIdx A hcard) :=
      sub_ne_zero.mp (by rw [hζ_sub]; exact mul_ne_zero hrn_ne he_ne)
    have hschw := poincareForm_schwarz_symmetry hsep k hmem34 hζ_ne_zn
    rw [circleInv_radialPoint_zero] at hschw
    have hfac_eq : -((D.radius (refIdx A hcard) ^ 2 : ℝ) : ℂ) /
        (starRingEnd ℂ (ζ - D.center (refIdx A hcard))) ^ 2 = (Complex.I * e) ^ 2 := by
      rw [hζ_sub, map_mul, Complex.conj_ofReal, hconj_e, mul_pow, inv_pow, mul_pow, Complex.I_sq]
      push_cast
      field_simp [hrn_ne, he_ne]
    rw [hfac_eq] at hschw
    rw [map_mul, hconj_ie, ← hschw]
    calc
      poincareForm D A hcard k ζ * (Complex.I * e) ^ 2 * (Complex.I * e)⁻¹
          = poincareForm D A hcard k ζ * (Complex.I * e) *
              ((Complex.I * e) * (Complex.I * e)⁻¹) := by ring
      _ = poincareForm D A hcard k ζ * (Complex.I * e) := by
            rw [mul_inv_cancel₀ hie_ne, mul_one]

/-! ### Exact `a`-Periods `∮_{∂D_j} v_k dz = δ_{jk}` and Reference Period `-1` -/

lemma tendsto_mul_poincareForm_cocompact {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    Tendsto (fun z : ℂ => z * poincareForm D A hcard k z) (cocompact ℂ) (𝓝 0) := by
  obtain ⟨C, R, hR, hbd⟩ := poincareForm_decay_at_infty hsep k
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have h1 : Tendsto (fun z : ℂ => C * ‖z‖⁻¹) (cocompact ℂ) (𝓝 (C * 0)) :=
    (tendsto_const_nhds (x := C)).mul
      (tendsto_inv_atTop_zero.comp tendsto_norm_cocompact_atTop)
  rw [mul_zero] at h1
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ h1
  filter_upwards [eventually_norm_ge_cocompact R] with z hz
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR hz
  rw [norm_mul]
  calc
    ‖z‖ * ‖poincareForm D A hcard k z‖
        ≤ ‖z‖ * (C / ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left (hbd z hz) hz_pos.le
    _ = C * ‖z‖⁻¹ := by field_simp [hz_pos.ne']

private lemma circleIntegral_sub_inv_of_notMem_closedBall {c w : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hw : w ∉ closedBall c r) :
    (∮ z in C(c, r), (z - w)⁻¹) = 0 := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ => (z - w)⁻¹) (closedBall c r) := by
    refine DifferentiableOn.inv (differentiableOn_id.sub (differentiableOn_const w)) ?_
    intro z hz
    exact sub_ne_zero.mpr fun hEq => hw (hEq ▸ hz)
  exact (hdiff.mono Metric.closure_ball_subset_closedBall).diffContOnCl.circleIntegral_eq_zero hr

/-- Term-by-term integration of `poincareForm k` around any boundary circle `∂D_j` (`j ∈ A`). -/
lemma circleIntegral_poincareForm_eq_tsum {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {j : Fin n} (hj : j ∈ A) :
    (∮ z in C(D.center j, D.radius j), poincareForm D A hcard k z) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∑' γ : RightCosetRep (A.card - 1) k,
          (∮ z in C(D.center j, D.radius j), poincareTerm D A hcard k γ z) := by
  have hg_pos : 0 < A.card - 1 := by omega
  let s₀ : SignedGen (A.card - 1) := (⟨0, hg_pos⟩, true)
  have huniv : (Finset.univ : Finset (SignedGen (A.card - 1))).Nonempty := ⟨s₀, Finset.mem_univ _⟩
  let R_min : ℝ := Finset.univ.inf' huniv (schottkyRadius D A hcard)
  have hR_min_pos : 0 < R_min := by
    rw [Finset.lt_inf'_iff]; intro s _; exact schottkyRadius_pos D A hcard s
  let δ_min : ℝ := (1 / 8) * R_min
  have hδ_pos : 0 < δ_min := by positivity
  obtain ⟨C₁, hC₁, hnum⟩ := norm_pole_diff_le hsep k
  have hcm_eq : ∀ θ : ℝ, circleMap (D.center j) (D.radius j) θ = radialPoint D j θ 0 := fun θ => by
    simp [circleMap, radialPoint]
  have hmem78 : ∀ θ : ℝ, circleMap (D.center j) (D.radius j) θ ∈ extDomainScaled D A hcard (7 / 8) :=
    fun θ => by
      rw [hcm_eq]
      exact radialPoint_mem_extDomainScaled D A hcard hj θ (by norm_num)
  have hmem34 : ∀ θ : ℝ, circleMap (D.center j) (D.radius j) θ ∈ extDomainScaled D A hcard (3 / 4) :=
    fun θ => by
      rw [hcm_eq]
      exact radialPoint_mem_extDomainScaled D A hcard hj θ (by norm_num)
  have hpole_dist : ∀ (θ : ℝ) (p : ℂ),
      p ∈ ⋃ s : SignedGen (A.card - 1),
        closedBall (schottkyCenter D A hcard s) ((3 / 4) * schottkyRadius D A hcard s) →
      δ_min ≤ ‖circleMap (D.center j) (D.radius j) θ - p‖ := by
    intro θ p hp
    simp only [mem_iUnion, mem_closedBall, dist_eq_norm] at hp
    rcases hp with ⟨s, hs⟩
    have hnot : circleMap (D.center j) (D.radius j) θ ∉
        closedBall (schottkyCenter D A hcard s) ((7 / 8) * schottkyRadius D A hcard s) :=
      fun h => hmem78 θ (mem_iUnion.mpr ⟨s, h⟩)
    rw [mem_closedBall, not_le, dist_eq_norm] at hnot
    have hRs : R_min ≤ schottkyRadius D A hcard s :=
      Finset.inf'_le (schottkyRadius D A hcard) (Finset.mem_univ s)
    have htri := dist_triangle (circleMap (D.center j) (D.radius j) θ) p
      (schottkyCenter D A hcard s)
    simp only [dist_eq_norm] at htri
    dsimp only [δ_min]
    linarith
  have hterm_bd : ∀ (γ : RightCosetRep (A.card - 1) k) (θ : ℝ),
      ‖deriv (circleMap (D.center j) (D.radius j)) θ •
        poincareTerm D A hcard k γ (circleMap (D.center j) (D.radius j) θ)‖ ≤
      (D.radius j * C₁ / δ_min ^ 2) * ρ ^ γ.1.length := by
    intro γ θ
    have hne := ne_poles_of_mem_extDomainScaled hsep k γ (hmem34 θ)
    have hp := poles_mem_scaled_union hsep k γ
    have hd1 := hpole_dist θ _ hp.1
    have hd2 := hpole_dist θ _ hp.2
    have hderiv_norm : ‖deriv (circleMap (D.center j) (D.radius j)) θ‖ = D.radius j := by
      rw [deriv_circleMap, norm_mul, Complex.norm_I, mul_one, norm_circleMap_zero,
        abs_of_pos (D.radius_pos j)]
    rw [smul_eq_mul, norm_mul, hderiv_norm, poincareTerm_eq_div D A hcard k γ hne.1 hne.2,
      norm_div, norm_mul]
    have hden : δ_min ^ 2 ≤
        ‖circleMap (D.center j) (D.radius j) θ - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)‖ *
        ‖circleMap (D.center j) (D.radius j) θ - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ := by
      rw [sq]; exact mul_le_mul hd1 hd2 hδ_pos.le (norm_nonneg _)
    have hdiv : ‖(evalSL2 D A hcard γ.1).act (repPt D A hcard k) -
          (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ /
        (‖circleMap (D.center j) (D.radius j) θ - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)‖ *
          ‖circleMap (D.center j) (D.radius j) θ - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖) ≤
        (C₁ * ρ ^ γ.1.length) / δ_min ^ 2 :=
      div_le_div₀ (mul_nonneg hC₁.le (pow_nonneg hsep.rho_pos.le _))
        (hnum γ) (sq_pos_of_pos hδ_pos) hden
    calc
      D.radius j * (‖(evalSL2 D A hcard γ.1).act (repPt D A hcard k) -
          (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ /
        (‖circleMap (D.center j) (D.radius j) θ - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)‖ *
          ‖circleMap (D.center j) (D.radius j) θ - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖))
          ≤ D.radius j * ((C₁ * ρ ^ γ.1.length) / δ_min ^ 2) :=
            mul_le_mul_of_nonneg_left hdiv (D.radius_pos j).le
      _ = (D.radius j * C₁ / δ_min ^ 2) * ρ ^ γ.1.length := by ring
  let F : RightCosetRep (A.card - 1) k → ℝ → ℂ := fun γ θ =>
    deriv (circleMap (D.center j) (D.radius j)) θ •
      poincareTerm D A hcard k γ (circleMap (D.center j) (D.radius j) θ)
  have hF_cont : ∀ γ : RightCosetRep (A.card - 1) k, Continuous (F γ) := by
    intro γ
    have hderiv_cont : Continuous (fun θ : ℝ => deriv (circleMap (D.center j) (D.radius j)) θ) := by
      have hEq : (fun θ : ℝ => deriv (circleMap (D.center j) (D.radius j)) θ) =
          fun θ : ℝ => circleMap 0 (D.radius j) θ * Complex.I := by
        ext θ; exact deriv_circleMap _ _ _
      rw [hEq]
      exact (continuous_circleMap 0 (D.radius j)).mul continuous_const
    have hterm_cont : Continuous (fun θ : ℝ => poincareTerm D A hcard k γ (circleMap (D.center j) (D.radius j) θ)) := by
      refine Continuous.sub ?_ ?_
      · refine ((continuous_circleMap _ _).sub continuous_const).inv₀ fun θ => ?_
        exact sub_ne_zero.mpr (ne_poles_of_mem_extDomainScaled hsep k γ (hmem34 θ)).1
      · refine ((continuous_circleMap _ _).sub continuous_const).inv₀ fun θ => ?_
        exact sub_ne_zero.mpr (ne_poles_of_mem_extDomainScaled hsep k γ (hmem34 θ)).2
    exact hderiv_cont.smul hterm_cont
  have hF_int : ∀ γ : RightCosetRep (A.card - 1) k,
      Integrable (F γ) (volume.restrict (Set.Ioc (0 : ℝ) (2 * Real.pi))) := fun γ =>
    (hF_cont γ).integrableOn_Ioc
  have hF_sum : Summable (fun γ : RightCosetRep (A.card - 1) k =>
      ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖F γ θ‖) := by
    have hM_nn : 0 ≤ (2 * Real.pi) * (D.radius j * C₁ / δ_min ^ 2) := by
      have := Real.pi_pos
      have := D.radius_pos j
      positivity
    have hu := summable_coset_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one k hM_nn
    refine hu.of_nonneg_of_le (fun γ => integral_nonneg fun _ => norm_nonneg _) fun γ => ?_
    have hle : ∫ θ in Set.Ioc (0 : ℝ) (2 * Real.pi), ‖F γ θ‖ ≤
        ∫ _θ in Set.Ioc (0 : ℝ) (2 * Real.pi), (D.radius j * C₁ / δ_min ^ 2) * ρ ^ γ.1.length := by
      refine setIntegral_mono_on (hF_int γ).norm (integrableOn_const (hs := measure_Ioc_lt_top.ne))
        measurableSet_Ioc fun θ _ => hterm_bd γ θ
    have hconst : ∫ _θ in Set.Ioc (0 : ℝ) (2 * Real.pi),
        (D.radius j * C₁ / δ_min ^ 2) * ρ ^ γ.1.length =
        ((2 * Real.pi) * (D.radius j * C₁ / δ_min ^ 2)) * ρ ^ γ.1.length := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
        sub_zero]
      ring
    linarith
  have h2pi_nn : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  simp only [circleIntegral, poincareForm]
  have hpull : (∫ θ in (0 : ℝ)..(2 * Real.pi),
        deriv (circleMap (D.center j) (D.radius j)) θ •
          ((2 * Real.pi * Complex.I)⁻¹ *
            ∑' γ : RightCosetRep (A.card - 1) k,
              poincareTerm D A hcard k γ (circleMap (D.center j) (D.radius j) θ))) =
      (2 * Real.pi * Complex.I)⁻¹ *
        ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ∑' γ : RightCosetRep (A.card - 1) k, F γ θ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    simp only [F, smul_eq_mul]
    have hmul : ∑' γ : RightCosetRep (A.card - 1) k,
        deriv (circleMap (D.center j) (D.radius j)) θ *
          poincareTerm D A hcard k γ (circleMap (D.center j) (D.radius j) θ) =
      deriv (circleMap (D.center j) (D.radius j)) θ *
        ∑' γ : RightCosetRep (A.card - 1) k,
          poincareTerm D A hcard k γ (circleMap (D.center j) (D.radius j) θ) := tsum_mul_left
    rw [hmul]
    ring
  rw [hpull]
  congr 1
  rw [intervalIntegral.integral_of_le h2pi_nn,
    ← MeasureTheory.integral_tsum_of_summable_integral_norm hF_int hF_sum]
  congr 1
  ext γ
  rw [intervalIntegral.integral_of_le h2pi_nn]

/-- **Exact `a`-Periods**: for every `j, k : Fin (A.card - 1)`,
`∮_{∂D_{activeIdx j}} poincareForm k z dz = if j = k then 1 else 0`. -/
theorem poincareForm_a_period {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (j k : Fin (A.card - 1)) :
    (∮ z in C(D.center (activeIdx A hcard j), D.radius (activeIdx A hcard j)),
        poincareForm D A hcard k z) =
      if j = k then 1 else 0 := by
  rw [circleIntegral_poincareForm_eq_tsum hsep k (activeIdx_mem A hcard j)]
  set z_j := D.center (activeIdx A hcard j)
  set r_j := D.radius (activeIdx A hcard j)
  have hrj_pos : 0 < r_j := D.radius_pos _
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_pos.ne'
  have hsplit : ∀ γ : RightCosetRep (A.card - 1) k,
      (∮ z in C(z_j, r_j), poincareTerm D A hcard k γ z) =
        (∮ z in C(z_j, r_j), (z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k))⁻¹) -
        (∮ z in C(z_j, r_j), (z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k))⁻¹) := by
    intro γ
    have hci : ∀ p : ℂ,
        p ∈ ⋃ s : SignedGen (A.card - 1),
          closedBall (schottkyCenter D A hcard s) ((3 / 4) * schottkyRadius D A hcard s) →
        CircleIntegrable (fun z : ℂ => (z - p)⁻¹) z_j r_j := by
      intro p hp
      refine ContinuousOn.circleIntegrable hrj_pos.le ?_
      refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_
      have hmem : z ∈ extDomainScaled D A hcard (3 / 4) := by
        rw [Metric.mem_sphere, dist_eq_norm] at hz
        -- Rewrite z as radialPoint via polar form or check directly
        intro hbad
        simp only [mem_iUnion] at hbad
        rcases hbad with ⟨s, hs⟩
        have hlt_s : z ∈ schottkyBall D A hcard s := by
          rw [mem_closedBall] at hs; rw [schottkyBall, mem_ball]
          nlinarith [schottkyRadius_pos D A hcard s]
        by_cases hsj : s = (j, false)
        · subst hsj
          simp only [schottkyBall, schottkyCenter, schottkyRadius, Bool.false_eq_true,
            ↓reduceIte, mem_ball, dist_eq_norm] at hlt_s
          linarith
        · have hdisj := schottkyDisk_disjoint D A hcard hsj
          have hz_disk : z ∈ schottkyDisk D A hcard (j, false) := by
            simp only [schottkyDisk, schottkyCenter, schottkyRadius, Bool.false_eq_true,
              ↓reduceIte, mem_closedBall, dist_eq_norm]
            exact hz.le
          exact Set.disjoint_left.mp hdisj (ball_subset_closedBall hlt_s) hz_disk
      exact sub_ne_zero.mpr fun hEq => hmem (hEq ▸ hp)
    have hp := poles_mem_scaled_union hsep k γ
    exact circleIntegral.integral_sub (hci _ hp.1) (hci _ hp.2)
  have hvanish : ∀ γ : RightCosetRep (A.card - 1) k, γ ≠ RightCosetRep.one k →
      (∮ z in C(z_j, r_j), poincareTerm D A hcard k γ z) = 0 := by
    intro γ hγ_ne
    have hγ1 : γ.1 ≠ 1 := fun h => hγ_ne (Subtype.ext h)
    have hnil : γ.1.1 ≠ [] := fun h => hγ1 ((SWord.eq_one_iff_val_nil γ.1).mpr h)
    obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
    obtain ⟨s_last, hlast⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hnil)
    have hrep_out : repPt D A hcard k ∉ schottkyDisk D A hcard s_last.inv := by
      have hne : (k, false) ≠ s_last.inv := fun h =>
        γ.last_fst_ne hlast (by
          have := congrArg SignedGen.inv h
          simpa [SignedGen.inv] using congrArg Prod.fst this.symm)
      exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne)
        (ball_subset_closedBall (repPt_mem_ball D A hcard k))
    have hatt_out : attPt D A hcard k ∉ schottkyDisk D A hcard s_last.inv := by
      have hne : (k, true) ≠ s_last.inv := fun h =>
        γ.last_fst_ne hlast (by
          have := congrArg SignedGen.inv h
          simpa [SignedGen.inv] using congrArg Prod.fst this.symm)
      exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne)
        (ball_subset_closedBall (attPt_mem_ball_refImage D A hcard k))
    have hp1 := (evalSL2_ping_pong D A hcard hhead hlast hrep_out).2
    have hp2 := (evalSL2_ping_pong D A hcard hhead hlast hatt_out).2
    rw [hsplit γ]
    by_cases hs1 : s₁ = (j, false)
    · subst hs1
      simp only [schottkyBall, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte] at hp1 hp2
      rw [circleIntegral.integral_sub_inv_of_mem_ball hp1,
        circleIntegral.integral_sub_inv_of_mem_ball hp2, sub_self]
    · have hdisj := schottkyDisk_disjoint D A hcard hs1
      have hnot1 : (evalSL2 D A hcard γ.1).act (repPt D A hcard k) ∉ closedBall z_j r_j :=
        Set.disjoint_left.mp hdisj (ball_subset_closedBall hp1)
      have hnot2 : (evalSL2 D A hcard γ.1).act (attPt D A hcard k) ∉ closedBall z_j r_j :=
        Set.disjoint_left.mp hdisj (ball_subset_closedBall hp2)
      rw [circleIntegral_sub_inv_of_notMem_closedBall hrj_pos.le hnot1,
        circleIntegral_sub_inv_of_notMem_closedBall hrj_pos.le hnot2, sub_self]
  rw [tsum_eq_single (RightCosetRep.one k) hvanish, hsplit (RightCosetRep.one k)]
  simp only [RightCosetRep.one, evalSL2_one, MobiusSL2.act_one]
  have hatt_not : attPt D A hcard k ∉ closedBall z_j r_j :=
    Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard (s₁ := (k, true)) (s₂ := (j, false)) (by simp))
      (ball_subset_closedBall (attPt_mem_ball_refImage D A hcard k))
  rw [circleIntegral_sub_inv_of_notMem_closedBall hrj_pos.le hatt_not, sub_zero]
  by_cases hjk : j = k
  · subst hjk
    simp only [↓reduceIte]
    rw [circleIntegral.integral_sub_inv_of_mem_ball (repPt_mem_ball D A hcard j),
      inv_mul_cancel₀ h2piI_ne]
  · simp only [hjk, ↓reduceIte]
    have hrep_not : repPt D A hcard k ∉ closedBall z_j r_j :=
      Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard (s₁ := (k, false)) (s₂ := (j, false))
        (fun h => hjk (congrArg Prod.fst h).symm))
        (ball_subset_closedBall (repPt_mem_ball D A hcard k))
    rw [circleIntegral_sub_inv_of_notMem_closedBall hrj_pos.le hrep_not, mul_zero]

/-- Bonus: exact period around the reference circle `∂D_ref`: `∮_{∂D_ref} v_k dz = -1`. -/
theorem poincareForm_ref_period {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    (∮ z in C(D.center (refIdx A hcard), D.radius (refIdx A hcard)),
        poincareForm D A hcard k z) = -1 := by
  rw [circleIntegral_poincareForm_eq_tsum hsep k (refIdx_mem A hcard)]
  set z_n := D.center (refIdx A hcard)
  set r_n := D.radius (refIdx A hcard)
  have hrn_pos : 0 < r_n := D.radius_pos _
  have h2piI_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
    exact_mod_cast Real.pi_pos.ne'
  have hsplit : ∀ γ : RightCosetRep (A.card - 1) k,
      (∮ z in C(z_n, r_n), poincareTerm D A hcard k γ z) =
        (∮ z in C(z_n, r_n), (z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k))⁻¹) -
        (∮ z in C(z_n, r_n), (z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k))⁻¹) := by
    intro γ
    have hci : ∀ p : ℂ,
        p ∈ ⋃ s : SignedGen (A.card - 1),
          closedBall (schottkyCenter D A hcard s) ((3 / 4) * schottkyRadius D A hcard s) →
        CircleIntegrable (fun z : ℂ => (z - p)⁻¹) z_n r_n := by
      intro p hp
      refine ContinuousOn.circleIntegrable hrn_pos.le ?_
      refine ContinuousOn.inv₀ (continuousOn_id.sub continuousOn_const) fun z hz => ?_
      have hmem : z ∈ extDomainScaled D A hcard (3 / 4) := by
        rw [Metric.mem_sphere, dist_eq_norm] at hz
        intro hbad
        simp only [mem_iUnion] at hbad
        rcases hbad with ⟨⟨m, b⟩, hs⟩
        have hlt_s : z ∈ schottkyBall D A hcard (m, b) := by
          rw [mem_closedBall] at hs; rw [schottkyBall, mem_ball]
          nlinarith [schottkyRadius_pos D A hcard (m, b)]
        cases b
        · simp only [schottkyBall, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
            mem_ball] at hlt_s
          have hsep_m := D.disjoint (activeIdx A hcard m) (refIdx A hcard) (activeIdx_ne_refIdx A hcard m)
          have htri := dist_triangle (D.center (activeIdx A hcard m)) z z_n
          rw [dist_comm (D.center (activeIdx A hcard m)) z] at htri
          rw [← dist_eq_norm] at hz
          linarith
        · have hmem_ref : z ∈ ball z_n r_n :=
            refImage_subset_ball_ref D A hcard m (ball_subset_closedBall hlt_s)
          rw [mem_ball, dist_eq_norm] at hmem_ref
          linarith
      exact sub_ne_zero.mpr fun hEq => hmem (hEq ▸ hp)
    have hp := poles_mem_scaled_union hsep k γ
    exact circleIntegral.integral_sub (hci _ hp.1) (hci _ hp.2)
  have hvanish : ∀ γ : RightCosetRep (A.card - 1) k, γ ≠ RightCosetRep.one k →
      (∮ z in C(z_n, r_n), poincareTerm D A hcard k γ z) = 0 := by
    intro γ hγ_ne
    have hγ1 : γ.1 ≠ 1 := fun h => hγ_ne (Subtype.ext h)
    have hnil : γ.1.1 ≠ [] := fun h => hγ1 ((SWord.eq_one_iff_val_nil γ.1).mpr h)
    obtain ⟨s₁, hhead⟩ := Option.ne_none_iff_exists'.mp (List.head?_eq_none_iff.not.mpr hnil)
    obtain ⟨s_last, hlast⟩ := Option.ne_none_iff_exists'.mp (List.getLast?_eq_none_iff.not.mpr hnil)
    have hrep_out : repPt D A hcard k ∉ schottkyDisk D A hcard s_last.inv := by
      have hne : (k, false) ≠ s_last.inv := fun h =>
        γ.last_fst_ne hlast (by
          have := congrArg SignedGen.inv h
          simpa [SignedGen.inv] using congrArg Prod.fst this.symm)
      exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne)
        (ball_subset_closedBall (repPt_mem_ball D A hcard k))
    have hatt_out : attPt D A hcard k ∉ schottkyDisk D A hcard s_last.inv := by
      have hne : (k, true) ≠ s_last.inv := fun h =>
        γ.last_fst_ne hlast (by
          have := congrArg SignedGen.inv h
          simpa [SignedGen.inv] using congrArg Prod.fst this.symm)
      exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard hne)
        (ball_subset_closedBall (attPt_mem_ball_refImage D A hcard k))
    have hp1 := (evalSL2_ping_pong D A hcard hhead hlast hrep_out).2
    have hp2 := (evalSL2_ping_pong D A hcard hhead hlast hatt_out).2
    rw [hsplit γ]
    rcases s₁ with ⟨m, b⟩
    cases b
    · have hnot : ∀ u ∈ schottkyBall D A hcard (m, false), u ∉ closedBall z_n r_n := by
        intro u hu hmem
        simp only [schottkyBall, schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
          mem_ball] at hu
        rw [mem_closedBall] at hmem
        have hsep_m := D.disjoint (activeIdx A hcard m) (refIdx A hcard) (activeIdx_ne_refIdx A hcard m)
        have htri := dist_triangle (D.center (activeIdx A hcard m)) u z_n
        rw [dist_comm (D.center (activeIdx A hcard m)) u] at htri
        linarith
      rw [circleIntegral_sub_inv_of_notMem_closedBall hrn_pos.le (hnot _ hp1),
        circleIntegral_sub_inv_of_notMem_closedBall hrn_pos.le (hnot _ hp2), sub_self]
    · have hin1 : (evalSL2 D A hcard γ.1).act (repPt D A hcard k) ∈ ball z_n r_n :=
        refImage_subset_ball_ref D A hcard m (ball_subset_closedBall hp1)
      have hin2 : (evalSL2 D A hcard γ.1).act (attPt D A hcard k) ∈ ball z_n r_n :=
        refImage_subset_ball_ref D A hcard m (ball_subset_closedBall hp2)
      rw [circleIntegral.integral_sub_inv_of_mem_ball hin1,
        circleIntegral.integral_sub_inv_of_mem_ball hin2, sub_self]
  rw [tsum_eq_single (RightCosetRep.one k) hvanish, hsplit (RightCosetRep.one k)]
  simp only [RightCosetRep.one, evalSL2_one, MobiusSL2.act_one]
  have hrep_not : repPt D A hcard k ∉ closedBall z_n r_n := by
    intro hmem
    have hrep := repPt_mem_ball D A hcard k
    rw [mem_ball] at hrep; rw [mem_closedBall] at hmem
    have hsep_k := D.disjoint (activeIdx A hcard k) (refIdx A hcard) (activeIdx_ne_refIdx A hcard k)
    have htri := dist_triangle (D.center (activeIdx A hcard k)) (repPt D A hcard k) z_n
    rw [dist_comm (D.center (activeIdx A hcard k)) (repPt D A hcard k)] at htri
    linarith
  rw [circleIntegral_sub_inv_of_notMem_closedBall hrn_pos.le hrep_not,
    circleIntegral.integral_sub_inv_of_mem_ball (attPt_mem_ball_ref D A hcard k),
    zero_sub, mul_neg, inv_mul_cancel₀ h2piI_ne]

end
end AnalyticCapacitySubadditivity.Schottky
