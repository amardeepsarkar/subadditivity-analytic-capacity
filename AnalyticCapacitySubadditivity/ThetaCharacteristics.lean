import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Order.IntermediateValue

/-!
# Riemann Theta Functions with Half-Integer Characteristics

For any genus `g : ℕ` and real symmetric positive definite matrix `T : Matrix (Fin g) (Fin g) ℝ`
(`hT : T.PosDef`), we define the Riemann theta function with half-integer characteristics
`α, β : Fin g → Bool`:
$$\Theta\begin{bmatrix}\alpha \\ \beta\end{bmatrix}(u; iT)
  = \sum_{m \in \mathbb{Z}^g} \exp\Bigl(
      -\pi (m + \alpha)^T T (m + \alpha)
      + 2\pi i (m + \alpha) \cdot (u + \beta)
    \Bigr),$$
and prove (with zero `sorry` and zero axioms):
1. `summable_riemannTheta`: absolute convergence for all `u : Fin g → ℂ`;
2. `continuous_riemannTheta`: continuity on `Fin g → ℂ`;
3. `riemannTheta_im_eq_zero_of_real`: real-valuedness on `ℝ^g` via the exact involution
   `m ↦ fun i => -m i - if α i then 1 else 0`;
4. `riemannTheta_zero_alpha_im_eq_zero_of_imag`: real-valuedness on `i ℝ^g` when `α = 0`;
5. `riemannTheta_shift_a`: quasi-periodicity along `e_j` with sign `(-1)^(α_j)`;
6. `riemannTheta_shift_b_zero_alpha`: quasi-periodicity along `i T e_j` (when `α = 0`) with
   factor `(-1)^(β_j) * exp(π T_{jj})`;
7. `delta_eq_zero_of_nonvanishing_paths`: nonvanishing along real `a`-paths and imaginary
   `b`-paths forces `α = 0` and `β = 0` via the intermediate value theorem.
-/

open Complex Metric Set Filter Topology Matrix
open scoped Real BigOperators

namespace AnalyticCapacitySubadditivity

/-- A half-integer characteristic vector in `{0, 1/2}^g`, encoded as `Fin g → Bool`. -/
abbrev HalfChar (g : ℕ) := Fin g → Bool

/-- Numeric value of a half-integer characteristic bit (`true ↦ 1/2`, `false ↦ 0`). -/
noncomputable def halfVal (b : Bool) : ℝ :=
  if b then (1 / 2 : ℝ) else 0

/-- Complex quadratic form `vᵀ T v` associated to a real matrix `T`. -/
def quadFormC {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℂ) : ℂ :=
  ∑ i : Fin g, ∑ j : Fin g, (T i j : ℂ) * v i * v j

/-- Real quadratic form `vᵀ T v` associated to a real matrix `T`. -/
def quadFormR {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℝ) : ℝ :=
  ∑ i : Fin g, ∑ j : Fin g, T i j * v i * v j

/-- Individual `m`-th summand of the Riemann theta series. -/
noncomputable def thetaTerm {g : ℕ} (α β : HalfChar g) (T : Matrix (Fin g) (Fin g) ℝ)
    (u : Fin g → ℂ) (m : Fin g → ℤ) : ℂ :=
  Complex.exp (-(Real.pi : ℂ) * quadFormC T (fun i => (m i : ℂ) + (halfVal (α i) : ℂ)) +
    2 * (Real.pi : ℂ) * Complex.I *
      ∑ i, ((m i : ℂ) + (halfVal (α i) : ℂ)) * (u i + (halfVal (β i) : ℂ)))

/-- Riemann theta function with half-integer characteristics `α, β` and purely imaginary
period matrix `i T`. -/
noncomputable def riemannTheta {g : ℕ} (α β : HalfChar g) (T : Matrix (Fin g) (Fin g) ℝ)
    (u : Fin g → ℂ) : ℂ :=
  ∑' m : Fin g → ℤ, thetaTerm α β T u m

lemma riemannTheta_eq_tsum {g : ℕ} (α β : HalfChar g) (T : Matrix (Fin g) (Fin g) ℝ)
    (u : Fin g → ℂ) :
    riemannTheta α β T u = ∑' m : Fin g → ℤ,
      Complex.exp (-(Real.pi : ℂ) * quadFormC T (fun i => (m i : ℂ) + (halfVal (α i) : ℂ)) +
        2 * (Real.pi : ℂ) * Complex.I *
          ∑ i, ((m i : ℂ) + (halfVal (α i) : ℂ)) * (u i + (halfVal (β i) : ℂ))) := rfl

lemma quadFormR_eq_dotProduct_mulVec {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℝ) :
    quadFormR T v = v ⬝ᵥ T.mulVec v := by
  simp only [quadFormR, dotProduct, mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quadFormC_ofReal {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℝ) :
    quadFormC T (fun i => (v i : ℂ)) = (quadFormR T v : ℂ) := by
  simp only [quadFormC, quadFormR, Complex.ofReal_sum, Complex.ofReal_mul]

lemma quadFormR_smul {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (r : ℝ) (v : Fin g → ℝ) :
    quadFormR T (r • v) = r ^ 2 * quadFormR T v := by
  simp only [quadFormR, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

lemma quadFormR_neg {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℝ) :
    quadFormR T (-v) = quadFormR T v := by
  simpa [neg_one_smul] using quadFormR_smul T (-1) v

lemma quadFormC_neg {g : ℕ} (T : Matrix (Fin g) (Fin g) ℝ) (v : Fin g → ℂ) :
    quadFormC T (fun i => -v i) = quadFormC T v := by
  simp only [quadFormC]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- Coercivity lower bound for a real symmetric positive definite matrix:
there exists `c > 0` such that `c * ∑ i, (v i)^2 ≤ vᵀ T v` for all `v : Fin g → ℝ`. -/
lemma posDef_exists_lower_bound {g : ℕ} {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : Fin g → ℝ, c * ∑ i, (v i) ^ 2 ≤ quadFormR T v := by
  by_cases hg : g = 0
  · subst hg
    refine ⟨1, one_pos, fun v => ?_⟩
    simp [quadFormR]
  · have hgpos : 0 < g := Nat.pos_of_ne_zero hg
    let S : Set (Fin g → ℝ) := Metric.sphere (0 : Fin g → ℝ) 1
    have hS_comp : IsCompact S := isCompact_sphere (0 : Fin g → ℝ) 1
    let i0 : Fin g := ⟨0, hgpos⟩
    let e0 : Fin g → ℝ := Pi.single i0 1
    have he0_norm : ‖e0‖ = 1 := by
      rw [Pi.norm_def]
      have hsup : Finset.univ.sup (fun i : Fin g => ‖e0 i‖₊) = 1 := by
        refine le_antisymm ?_ ?_
        · refine Finset.sup_le fun i _ => ?_
          by_cases hi : i = i0
          · subst hi; simp [e0]
          · simp [e0, hi]
        · exact le_trans (by simp [e0]) (Finset.le_sup (f := fun i : Fin g => ‖e0 i‖₊)
            (Finset.mem_univ i0))
      simp [hsup]
    have hS_ne : S.Nonempty := ⟨e0, by simp [S, he0_norm]⟩
    have hcont : Continuous (fun v : Fin g → ℝ => quadFormR T v) := by
      unfold quadFormR
      fun_prop
    obtain ⟨x₀, hx₀S, hx₀min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
    have hx₀_norm : ‖x₀‖ = 1 := by simpa [S, Metric.mem_sphere, dist_zero_right] using hx₀S
    have hx₀_ne : x₀ ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hx₀_norm
      norm_num at hx₀_norm
    have hm_pos : 0 < quadFormR T x₀ := by
      have hpos := hT.re_dotProduct_pos hx₀_ne
      simpa [quadFormR_eq_dotProduct_mulVec] using hpos
    let m : ℝ := quadFormR T x₀
    have hgR_pos : (0 : ℝ) < (g : ℝ) := Nat.cast_pos.mpr hgpos
    refine ⟨m / (g : ℝ), div_pos hm_pos hgR_pos, fun v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      simp [quadFormR]
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let y : Fin g → ℝ := (‖v‖⁻¹) • v
      have hyS : y ∈ S := by
        simp only [S, Metric.mem_sphere, dist_zero_right, y, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hv_pos)]
        exact inv_mul_cancel₀ hv_pos.ne'
      have hmy : m ≤ quadFormR T y := hx₀min hyS
      have hqy : quadFormR T y = (‖v‖⁻¹) ^ 2 * quadFormR T v := quadFormR_smul T ‖v‖⁻¹ v
      have hmv : m * ‖v‖ ^ 2 ≤ quadFormR T v := by
        rw [hqy] at hmy
        have hsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos hv_pos
        have hmul := mul_le_mul_of_nonneg_right hmy hsq.le
        have hsimp : (‖v‖⁻¹) ^ 2 * quadFormR T v * ‖v‖ ^ 2 = quadFormR T v := by
          field_simp [hv_pos.ne']
        linarith
      have hsum_le : ∑ i : Fin g, (v i) ^ 2 ≤ (g : ℝ) * ‖v‖ ^ 2 := by
        calc
          ∑ i : Fin g, (v i) ^ 2 ≤ ∑ _i : Fin g, ‖v‖ ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hle : |v i| ≤ ‖v‖ := by
              simpa [Real.norm_eq_abs] using norm_le_pi_norm v i
            nlinarith [sq_abs (v i), abs_nonneg (v i)]
          _ = (g : ℝ) * ‖v‖ ^ 2 := by simp
      calc
        m / (g : ℝ) * ∑ i : Fin g, (v i) ^ 2
            ≤ m / (g : ℝ) * ((g : ℝ) * ‖v‖ ^ 2) := by
              exact mul_le_mul_of_nonneg_left hsum_le (div_pos hm_pos hgR_pos).le
        _ = m * ‖v‖ ^ 2 := by field_simp [hgR_pos.ne']
        _ ≤ quadFormR T v := hmv

/-- 1D exponential decay `k ↦ exp (-|k|)` is summable over `ℤ`. -/
private lemma summable_exp_neg_abs_int :
    Summable (fun k : ℤ => Real.exp (-|(k : ℝ)|)) := by
  have hnat : Summable (fun n : ℕ => Real.exp (-(n : ℝ))) := Real.summable_exp_neg_nat
  refine summable_of_sum_le (c := 2 * ∑' n : ℕ, Real.exp (-(n : ℝ)))
    (fun k => (Real.exp_pos _).le) fun s => ?_
  have hsplit : ∑ k ∈ s, Real.exp (-|(k : ℝ)|) =
      (∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), Real.exp (-|(k : ℝ)|)) +
      (∑ k ∈ s.filter (fun k : ℤ => ¬ (0 ≤ k)), Real.exp (-|(k : ℝ)|)) := by
    rw [Finset.sum_filter_add_sum_filter_not]
  rw [hsplit]
  have h1 : ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), Real.exp (-|(k : ℝ)|) ≤
      ∑' n : ℕ, Real.exp (-(n : ℝ)) := by
    let t := (s.filter (fun k : ℤ => 0 ≤ k)).image Int.toNat
    have hinj : Set.InjOn Int.toNat (s.filter (fun k : ℤ => 0 ≤ k) : Set ℤ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      have ha' := Int.toNat_of_nonneg ha.2
      have hb' := Int.toNat_of_nonneg hb.2
      omega
    have heq : ∑ k ∈ s.filter (fun k : ℤ => 0 ≤ k), Real.exp (-|(k : ℝ)|) =
        ∑ n ∈ t, Real.exp (-(n : ℝ)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter] at hk
      have hcast : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk.2
      have hnn : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.2
      rw [hcast, abs_of_nonneg hnn]
    rw [heq]
    exact hnat.sum_le_tsum t (fun _ _ => (Real.exp_pos _).le)
  have h2 : ∑ k ∈ s.filter (fun k : ℤ => ¬ (0 ≤ k)), Real.exp (-|(k : ℝ)|) ≤
      ∑' n : ℕ, Real.exp (-(n : ℝ)) := by
    let φ : ℤ → ℕ := fun k => (-k).toNat
    let t := (s.filter (fun k : ℤ => ¬ (0 ≤ k))).image φ
    have hinj : Set.InjOn φ (s.filter (fun k : ℤ => ¬ (0 ≤ k)) : Set ℤ) := by
      intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_filter] at ha hb
      have ha' : (0 : ℤ) ≤ -a := by omega
      have hb' : (0 : ℤ) ≤ -b := by omega
      have ha'' := Int.toNat_of_nonneg ha'
      have hb'' := Int.toNat_of_nonneg hb'
      simp only [φ] at hab
      omega
    have heq : ∑ k ∈ s.filter (fun k : ℤ => ¬ (0 ≤ k)), Real.exp (-|(k : ℝ)|) =
        ∑ n ∈ t, Real.exp (-(n : ℝ)) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_filter] at hk
      have hneg : (0 : ℤ) ≤ -k := by omega
      have hcast : ((φ k : ℕ) : ℝ) = -(k : ℝ) := by
        have := Int.toNat_of_nonneg hneg
        simp only [φ]
        exact_mod_cast this
      have hle : (k : ℝ) ≤ 0 := by
        have : k ≤ 0 := by omega
        exact_mod_cast this
      rw [hcast, abs_of_nonpos hle]
    rw [heq]
    exact hnat.sum_le_tsum t (fun _ _ => (Real.exp_pos _).le)
  linarith

/-- Product of a nonnegative summable function over `Fin g → ℤ` is summable. -/
private lemma summable_pi_prod_nonneg {g : ℕ} {f : ℤ → ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hf : Summable f) :
    Summable (fun m : Fin g → ℤ => ∏ i : Fin g, f (m i)) := by
  have hS_nn : 0 ≤ ∑' k : ℤ, f k := tsum_nonneg hf0
  refine summable_of_sum_le (c := (∑' k : ℤ, f k) ^ g)
    (fun m => Finset.prod_nonneg fun i _ => hf0 (m i)) fun s => ?_
  let I : Finset ℤ := s.biUnion fun m => Finset.univ.image m
  let box : Finset (Fin g → ℤ) := Fintype.piFinset fun _ : Fin g => I
  have hsub : s ⊆ box := by
    intro m hm
    rw [Fintype.mem_piFinset]
    intro i
    exact Finset.mem_biUnion.mpr ⟨m, hm, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hbox_eq : ∑ m ∈ box, ∏ i : Fin g, f (m i) = (∑ k ∈ I, f k) ^ g := by
    have h := (Finset.prod_sum (s := (Finset.univ : Finset (Fin g)))
      (t := fun _ : Fin g => I) (f := fun _ k => f k)).symm
    have hbij : ∑ m ∈ box, ∏ i : Fin g, f (m i) =
        ∑ p ∈ (Finset.univ : Finset (Fin g)).pi (fun _ => I),
          ∏ i ∈ (Finset.univ : Finset (Fin g)).attach, f (p i.1 i.2) := by
      refine Finset.sum_bij (fun m _ => fun i _ => m i) ?_ ?_ ?_ ?_
      · intro m hm
        rw [Finset.mem_pi]
        intro i _
        exact (Fintype.mem_piFinset.mp hm) i
      · intro m₁ _ m₂ _ h12
        ext i
        exact congrFun (congrFun h12 i) (Finset.mem_univ i)
      · intro p hp
        refine ⟨fun i => p i (Finset.mem_univ i), ?_, ?_⟩
        · rw [Fintype.mem_piFinset]
          intro i
          exact (Finset.mem_pi.mp hp) i (Finset.mem_univ i)
        · rfl
      · intro m _
        exact (Finset.prod_attach (Finset.univ : Finset (Fin g)) (fun i => f (m i))).symm
    rw [hbij, h]
    simp
  have hI_le : ∑ k ∈ I, f k ≤ ∑' k : ℤ, f k := hf.sum_le_tsum I (fun k _ => hf0 k)
  have hI_nn : 0 ≤ ∑ k ∈ I, f k := Finset.sum_nonneg fun k _ => hf0 k
  calc
    ∑ m ∈ s, ∏ i : Fin g, f (m i)
        ≤ ∑ m ∈ box, ∏ i : Fin g, f (m i) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun m _ _ =>
            Finset.prod_nonneg fun i _ => hf0 (m i)
    _ = (∑ k ∈ I, f k) ^ g := hbox_eq
    _ ≤ (∑' k : ℤ, f k) ^ g := pow_le_pow_left₀ hI_nn hI_le g

/-- Uniform summable majorant for the theta summands whenever `|(u i).im| ≤ B`. -/
private lemma thetaTerm_norm_le {g : ℕ} (α β : HalfChar g) {T : Matrix (Fin g) (Fin g) ℝ}
    (hT : T.PosDef) (B : ℝ) :
    ∃ majorant : (Fin g → ℤ) → ℝ, Summable majorant ∧
      ∀ (u : Fin g → ℂ), (∀ i, |(u i).im| ≤ B) →
        ∀ m : Fin g → ℤ, ‖thetaTerm α β T u m‖ ≤ majorant m := by
  obtain ⟨c, hc, hquad⟩ := posDef_exists_lower_bound hT
  let a : ℝ := Real.pi * c
  have ha : 0 < a := mul_pos Real.pi_pos hc
  let b : ℝ := 2 * Real.pi * B
  let C : ℝ := 1 / 2 + (b + 1) ^ 2 / (4 * a)
  let K : ℝ := Real.exp C
  have hK : 0 ≤ K := (Real.exp_pos C).le
  let f : ℤ → ℝ := fun k => K * Real.exp (-|(k : ℝ)|)
  have hf_sum : Summable f := summable_exp_neg_abs_int.mul_left K
  have hmaj_sum : Summable (fun m : Fin g → ℤ => ∏ i : Fin g, f (m i)) :=
    summable_pi_prod_nonneg (fun k => mul_nonneg hK (Real.exp_pos _).le) hf_sum
  refine ⟨fun m : Fin g → ℤ => ∏ i : Fin g, f (m i), hmaj_sum, fun u hu m => ?_⟩
  let v : Fin g → ℝ := fun i => (m i : ℝ) + halfVal (α i)
  have hnorm : ‖thetaTerm α β T u m‖ =
      Real.exp (-Real.pi * quadFormR T v - 2 * Real.pi * ∑ i : Fin g, v i * (u i).im) := by
    unfold thetaTerm
    rw [Complex.norm_exp]
    congr 1
    have hq : quadFormC T (fun i => (m i : ℂ) + (halfVal (α i) : ℂ)) = (quadFormR T v : ℂ) := by
      simpa [v, Complex.ofReal_add] using quadFormC_ofReal T v
    rw [hq]
    have hre1 : (-(Real.pi : ℂ) * (quadFormR T v : ℂ)).re = -Real.pi * quadFormR T v := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    have hsum_im : (∑ i : Fin g, ((m i : ℂ) + (halfVal (α i) : ℂ)) *
        (u i + (halfVal (β i) : ℂ))).im = ∑ i : Fin g, v i * (u i).im := by
      rw [Complex.im_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hv_eq : ((m i : ℂ) + (halfVal (α i) : ℂ)) = (v i : ℂ) := by
        simp [v, Complex.ofReal_add]
      rw [hv_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        Complex.add_im, Complex.ofReal_im, add_zero]
    have hre2 : (2 * (Real.pi : ℂ) * Complex.I *
        ∑ i : Fin g, ((m i : ℂ) + (halfVal (α i) : ℂ)) * (u i + (halfVal (β i) : ℂ))).re =
        -2 * Real.pi * ∑ i : Fin g, v i * (u i).im := by
      have hcoeff : (2 * (Real.pi : ℂ) * Complex.I) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
        push_cast; ring
      rw [hcoeff, mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, Complex.I_mul_re, hsum_im]
      ring
    rw [Complex.add_re, hre1, hre2]
    ring
  rw [hnorm]
  have hprod : ∏ i : Fin g, f (m i) =
      Real.exp (∑ i : Fin g, (C - |(m i : ℝ)|)) := by
    rw [Real.exp_sum]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [f, K]
    rw [← Real.exp_add, sub_eq_add_neg]
  dsimp only
  rw [hprod]
  apply Real.exp_le_exp.mpr
  have h1 : -Real.pi * quadFormR T v ≤ ∑ i : Fin g, (-a * (v i) ^ 2) := by
    have hq := mul_le_mul_of_nonneg_left (hquad v) Real.pi_pos.le
    calc
      -Real.pi * quadFormR T v ≤ -(Real.pi * (c * ∑ i : Fin g, (v i) ^ 2)) := by linarith
      _ = ∑ i : Fin g, (-a * (v i) ^ 2) := by
        rw [← Finset.mul_sum]
        simp only [a]
        ring
  have h2 : -2 * Real.pi * ∑ i : Fin g, v i * (u i).im ≤ ∑ i : Fin g, (b * |v i|) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hterm : -(v i * (u i).im) ≤ |v i| * B := by
      calc
        -(v i * (u i).im) ≤ |v i * (u i).im| := neg_le_abs _
        _ = |v i| * |(u i).im| := abs_mul _ _
        _ ≤ |v i| * B := mul_le_mul_of_nonneg_left (hu i) (abs_nonneg _)
    have hpi : 0 ≤ 2 * Real.pi := by positivity
    have hmul := mul_le_mul_of_nonneg_left hterm hpi
    simp only [b]
    linarith
  have h3 : ∑ i : Fin g, (-a * (v i) ^ 2 + b * |v i|) ≤ ∑ i : Fin g, (C - |(m i : ℝ)|) := by
    refine Finset.sum_le_sum fun i _ => ?_
    have hsq : 0 ≤ a * (|v i| - (b + 1) / (2 * a)) ^ 2 := by positivity
    have hquad_i : -a * (v i) ^ 2 + (b + 1) * |v i| ≤ (b + 1) ^ 2 / (4 * a) := by
      have habs2 : |v i| ^ 2 = (v i) ^ 2 := sq_abs (v i)
      have hexp : a * (|v i| - (b + 1) / (2 * a)) ^ 2 =
          a * (v i) ^ 2 - (b + 1) * |v i| + (b + 1) ^ 2 / (4 * a) := by
        rw [← habs2]
        field_simp [ha.ne']
        ring
      linarith
    have hα : |halfVal (α i)| ≤ 1 / 2 := by
      cases α i <;> simp [halfVal]
    have hm_le : |(m i : ℝ)| ≤ |v i| + 1 / 2 := by
      have heq : (m i : ℝ) = v i - halfVal (α i) := by simp [v]
      calc
        |(m i : ℝ)| = |v i - halfVal (α i)| := by rw [heq]
        _ ≤ |v i| + |halfVal (α i)| := abs_sub _ _
        _ ≤ |v i| + 1 / 2 := by linarith
    simp only [C]
    linarith
  calc
    -Real.pi * quadFormR T v - 2 * Real.pi * ∑ i : Fin g, v i * (u i).im
        = -Real.pi * quadFormR T v + (-2 * Real.pi * ∑ i : Fin g, v i * (u i).im) := by ring
    _ ≤ (∑ i : Fin g, (-a * (v i) ^ 2)) + ∑ i : Fin g, (b * |v i|) := add_le_add h1 h2
    _ = ∑ i : Fin g, (-a * (v i) ^ 2 + b * |v i|) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ i : Fin g, (C - |(m i : ℝ)|) := h3

/-- **Theorem 1:** The Riemann theta series is absolutely summable for every `u : Fin g → ℂ`. -/
theorem summable_riemannTheta {g : ℕ} (α β : HalfChar g) {T : Matrix (Fin g) (Fin g) ℝ}
    (hT : T.PosDef) (u : Fin g → ℂ) :
    Summable (thetaTerm α β T u) := by
  obtain ⟨majorant, hsum, hbound⟩ := thetaTerm_norm_le α β hT ‖u‖
  have hu : ∀ i : Fin g, |(u i).im| ≤ ‖u‖ := fun i =>
    le_trans (Complex.abs_im_le_norm (u i)) (norm_le_pi_norm u i)
  exact Summable.of_norm_bounded hsum (fun m => hbound u hu m)

/-- **Theorem 2:** The Riemann theta function is continuous on `Fin g → ℂ`. -/
theorem continuous_riemannTheta {g : ℕ} (α β : HalfChar g) {T : Matrix (Fin g) (Fin g) ℝ}
    (hT : T.PosDef) :
    Continuous (riemannTheta α β T) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  let s : Set (Fin g → ℂ) := Metric.closedBall u₀ 1
  obtain ⟨majorant, hsum, hbound⟩ := thetaTerm_norm_le α β hT (‖u₀‖ + 1)
  have hterm_cont : ∀ m : Fin g → ℤ, ContinuousOn (fun u => thetaTerm α β T u m) s := by
    intro m
    refine Continuous.continuousOn ?_
    unfold thetaTerm
    fun_prop
  have hcontOn : ContinuousOn (fun u => ∑' m : Fin g → ℤ, thetaTerm α β T u m) s := by
    refine continuousOn_tsum hterm_cont hsum fun m u hu => ?_
    refine hbound u (fun i => ?_) m
    have hdist : ‖u - u₀‖ ≤ 1 := by simpa [s, Metric.mem_closedBall, dist_eq_norm] using hu
    have hnorm_u : ‖u‖ ≤ ‖u₀‖ + 1 := by
      calc
        ‖u‖ = ‖(u - u₀) + u₀‖ := by abel_nf
        _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
        _ ≤ 1 + ‖u₀‖ := by linarith
        _ = ‖u₀‖ + 1 := by ring
    exact le_trans (Complex.abs_im_le_norm (u i)) (le_trans (norm_le_pi_norm u i) hnorm_u)
  exact hcontOn.continuousAt (Metric.closedBall_mem_nhds u₀ zero_lt_one)

/-- **Theorem 3:** On the real slice `u ∈ ℝ^g`, the Riemann theta function is real-valued,
via the exact lattice involution `m ↦ fun i => -m i - if α i then 1 else 0`. -/
theorem riemannTheta_im_eq_zero_of_real {g : ℕ} (α β : HalfChar g) {T : Matrix (Fin g) (Fin g) ℝ}
    (hT : T.PosDef) (x : Fin g → ℝ) :
    (riemannTheta α β T (fun i => (x i : ℂ))).im = 0 := by
  let σfun : (Fin g → ℤ) → (Fin g → ℤ) := fun m i => -m i - if α i then 1 else 0
  have hinv : Function.Involutive σfun := by
    intro m
    ext i
    cases α i <;> simp [σfun]
  let σ : Equiv.Perm (Fin g → ℤ) := hinv.toPerm
  have hterm_conj : ∀ m : Fin g → ℤ,
      thetaTerm α β T (fun i => (x i : ℂ)) (σ m) =
        starRingEnd ℂ (thetaTerm α β T (fun i => (x i : ℂ)) m) := by
    intro m
    unfold thetaTerm
    rw [← Complex.exp_conj]
    congr 1
    have hshift : ∀ i : Fin g,
        ((σ m i : ℂ) + (halfVal (α i) : ℂ)) = -((m i : ℂ) + (halfVal (α i) : ℂ)) := by
      intro i
      cases hα : α i <;> simp [σ, σfun, halfVal, hα]
      ring
    have hq_eq : quadFormC T (fun i => (σ m i : ℂ) + (halfVal (α i) : ℂ)) =
        quadFormC T (fun i => (m i : ℂ) + (halfVal (α i) : ℂ)) := by
      have : (fun i => (σ m i : ℂ) + (halfVal (α i) : ℂ)) =
          fun i => -((m i : ℂ) + (halfVal (α i) : ℂ)) := funext hshift
      rw [this, quadFormC_neg]
    have hq_real : starRingEnd ℂ (quadFormC T (fun i => (m i : ℂ) + (halfVal (α i) : ℂ))) =
        quadFormC T (fun i => (m i : ℂ) + (halfVal (α i) : ℂ)) := by
      have : (fun i => (m i : ℂ) + (halfVal (α i) : ℂ)) =
          fun i => (((m i : ℝ) + halfVal (α i) : ℝ) : ℂ) := by
        ext i; push_cast; rfl
      rw [this, quadFormC_ofReal, Complex.conj_ofReal]
    have hsum_real : starRingEnd ℂ (∑ i : Fin g, ((m i : ℂ) + (halfVal (α i) : ℂ)) *
        ((x i : ℂ) + (halfVal (β i) : ℂ))) =
        ∑ i : Fin g, ((m i : ℂ) + (halfVal (α i) : ℂ)) * ((x i : ℂ) + (halfVal (β i) : ℂ)) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [map_mul, map_add]
    have hsum_neg : (∑ i : Fin g, ((σ m i : ℂ) + (halfVal (α i) : ℂ)) *
        ((x i : ℂ) + (halfVal (β i) : ℂ))) =
        -(∑ i : Fin g, ((m i : ℂ) + (halfVal (α i) : ℂ)) * ((x i : ℂ) + (halfVal (β i) : ℂ))) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hshift i]
      ring
    rw [hq_eq, hsum_neg, map_add, map_mul, map_neg, Complex.conj_ofReal, hq_real,
      map_mul, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, hsum_real]
    ring
  have hs := summable_riemannTheta α β hT (fun i => (x i : ℂ))
  have him : (riemannTheta α β T (fun i => (x i : ℂ))).im =
      -(riemannTheta α β T (fun i => (x i : ℂ))).im := by
    unfold riemannTheta
    calc
      (∑' m : Fin g → ℤ, thetaTerm α β T (fun i => (x i : ℂ)) m).im
          = ∑' m : Fin g → ℤ, (thetaTerm α β T (fun i => (x i : ℂ)) m).im := Complex.im_tsum hs
      _ = ∑' m : Fin g → ℤ, (thetaTerm α β T (fun i => (x i : ℂ)) (σ m)).im :=
          (Equiv.tsum_eq σ (fun m => (thetaTerm α β T (fun i => (x i : ℂ)) m).im)).symm
      _ = ∑' m : Fin g → ℤ, (starRingEnd ℂ (thetaTerm α β T (fun i => (x i : ℂ)) m)).im := by
          simp_rw [hterm_conj]
      _ = ∑' m : Fin g → ℤ, -(thetaTerm α β T (fun i => (x i : ℂ)) m).im := by
          simp only [Complex.conj_im]
      _ = -(∑' m : Fin g → ℤ, (thetaTerm α β T (fun i => (x i : ℂ)) m).im) := tsum_neg
      _ = -(∑' m : Fin g → ℤ, thetaTerm α β T (fun i => (x i : ℂ)) m).im := by
          rw [Complex.im_tsum hs]
  linarith

/-- **Theorem 4:** When `α = 0`, on the purely imaginary slice `u = i y` (`y ∈ ℝ^g`),
every term is real and hence the Riemann theta function is real-valued. -/
theorem riemannTheta_zero_alpha_im_eq_zero_of_imag {g : ℕ} (β : HalfChar g)
    {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef) (y : Fin g → ℝ) :
    (riemannTheta (fun _ => false) β T (fun i => Complex.I * (y i : ℂ))).im = 0 := by
  have hs := summable_riemannTheta (fun _ => false) β hT (fun i => Complex.I * (y i : ℂ))
  unfold riemannTheta
  rw [Complex.im_tsum hs]
  have hterm_im : ∀ m : Fin g → ℤ,
      (thetaTerm (fun _ => false) β T (fun i => Complex.I * (y i : ℂ)) m).im = 0 := by
    intro m
    unfold thetaTerm
    have hq : quadFormC T (fun i => (m i : ℂ) + (halfVal false : ℂ)) =
        (quadFormR T (fun i => (m i : ℝ)) : ℂ) := by
      have : (fun i : Fin g => (m i : ℂ) + (halfVal false : ℂ)) =
          fun i => ((m i : ℝ) : ℂ) := by
        ext i; simp [halfVal]
      rw [this, quadFormC_ofReal]
    rw [hq]
    have hlin : 2 * (Real.pi : ℂ) * Complex.I *
        ∑ i : Fin g, ((m i : ℂ) + (halfVal false : ℂ)) *
          (Complex.I * (y i : ℂ) + (halfVal (β i) : ℂ)) =
        ((-2 * Real.pi * ∑ i : Fin g, (m i : ℝ) * y i : ℝ) : ℂ) +
        ∑ i : Fin g, ((if β i then m i else 0 : ℤ) : ℂ) * ((Real.pi : ℂ) * Complex.I) := by
      rw [Finset.mul_sum]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hβ : β i
      · simp only [halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero, zero_mul]
        calc
          2 * (Real.pi : ℂ) * Complex.I * ((m i : ℂ) * (Complex.I * (y i : ℂ)))
              = 2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (m i : ℂ) * (y i : ℂ) := by ring
          _ = -2 * (Real.pi : ℂ) * ((m i : ℂ) * (y i : ℂ)) := by rw [Complex.I_mul_I]; ring
      · simp only [halfVal, Bool.false_eq_true, ↓reduceIte, Complex.ofReal_zero, add_zero]
        push_cast
        calc
          2 * (Real.pi : ℂ) * Complex.I * ((m i : ℂ) * (Complex.I * (y i : ℂ) + 1 / 2))
              = 2 * (Real.pi : ℂ) * (Complex.I * Complex.I) * (m i : ℂ) * (y i : ℂ) +
                (m i : ℂ) * ((Real.pi : ℂ) * Complex.I) := by ring
          _ = -2 * (Real.pi : ℂ) * ((m i : ℂ) * (y i : ℂ)) +
              (m i : ℂ) * ((Real.pi : ℂ) * Complex.I) := by rw [Complex.I_mul_I]; ring
    rw [hlin, ← add_assoc, Complex.exp_add, Complex.exp_sum]
    have hreal1 : (Complex.exp (-(Real.pi : ℂ) * (quadFormR T (fun i => (m i : ℝ)) : ℂ) +
        ((-2 * Real.pi * ∑ i : Fin g, (m i : ℝ) * y i : ℝ) : ℂ))) =
        ((Real.exp (-Real.pi * quadFormR T (fun i => (m i : ℝ)) +
          (-2 * Real.pi * ∑ i : Fin g, (m i : ℝ) * y i)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]
      push_cast
      rfl
    have hreal2 : ∏ i : Fin g, Complex.exp (((if β i then m i else 0 : ℤ) : ℂ) *
        ((Real.pi : ℂ) * Complex.I)) =
        ((∏ i : Fin g, ((-1 : ℝ) ^ (if β i then m i else 0 : ℤ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [Complex.exp_int_mul, Complex.exp_pi_mul_I, Complex.ofReal_zpow]
      simp
    rw [hreal1, hreal2, ← Complex.ofReal_mul, Complex.ofReal_im]
  simp [hterm_im]

/-- **Theorem 5:** Quasi-periodicity along the `j`-th standard basis vector `e_j = Pi.single j 1`. -/
theorem riemannTheta_shift_a {g : ℕ} (α β : HalfChar g) (T : Matrix (Fin g) (Fin g) ℝ)
    (u : Fin g → ℂ) (j : Fin g) :
    riemannTheta α β T (u + (Pi.single j 1 : Fin g → ℂ)) =
      (if α j then (-1 : ℂ) else 1) * riemannTheta α β T u := by
  let ej : Fin g → ℂ := Pi.single j 1
  change riemannTheta α β T (u + ej) = (if α j then (-1 : ℂ) else 1) * riemannTheta α β T u
  unfold riemannTheta
  rw [← tsum_mul_left]
  refine tsum_congr fun m => ?_
  unfold thetaTerm
  have hsum : (∑ i : Fin g, ((m i : ℂ) + (halfVal (α i) : ℂ)) *
      ((u + ej) i + (halfVal (β i) : ℂ))) =
      (∑ i : Fin g, ((m i : ℂ) + (halfVal (α i) : ℂ)) * (u i + (halfVal (β i) : ℂ))) +
      ((m j : ℂ) + (halfVal (α j) : ℂ)) := by
    have hsplit : ∀ i : Fin g,
        ((m i : ℂ) + (halfVal (α i) : ℂ)) * ((u + ej) i + (halfVal (β i) : ℂ)) =
        ((m i : ℂ) + (halfVal (α i) : ℂ)) * (u i + (halfVal (β i) : ℂ)) +
        ((m i : ℂ) + (halfVal (α i) : ℂ)) * ej i := fun i => by
      simp only [Pi.add_apply]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [ej]
    · intro i _ hij
      simp [ej, Pi.single_eq_of_ne hij]
    · intro hj
      exact absurd (Finset.mem_univ j) hj
  rw [hsum, mul_add, ← add_assoc, Complex.exp_add, mul_comm]
  congr 1
  have hexp_shift : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((m j : ℂ) + (halfVal (α j) : ℂ))) =
      Complex.exp ((m j : ℂ) * (2 * (Real.pi : ℂ) * Complex.I)) *
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (halfVal (α j) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hexp_shift, Complex.exp_int_mul_two_pi_mul_I, one_mul]
  cases hα : α j
  · simp [halfVal]
  · simp only [halfVal, ↓reduceIte]
    have hpi : 2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
      push_cast; ring
    rw [hpi, Complex.exp_pi_mul_I]

/-- **Theorem 6:** Quasi-periodicity along the `j`-th `b`-period `w_j = i T e_j` when `α = 0`. -/
theorem riemannTheta_shift_b_zero_alpha {g : ℕ} (β : HalfChar g)
    {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef) (j : Fin g) :
    riemannTheta (fun _ => false) β T (fun i => Complex.I * (T i j : ℂ)) =
      (if β j then (-1 : ℂ) else 1) * (Real.exp (Real.pi * T j j) : ℂ) *
        riemannTheta (fun _ => false) β T 0 := by
  have hsymm : ∀ k l : Fin g, T k l = T l k := by
    intro k l
    have hh := congr_fun (congr_fun hT.isHermitian.eq l) k
    simpa [Matrix.conjTranspose_apply] using hh
  let ejZ : Fin g → ℤ := Pi.single j 1
  let ejC : Fin g → ℂ := Pi.single j 1
  let e : (Fin g → ℤ) ≃ (Fin g → ℤ) := Equiv.addRight ejZ
  unfold riemannTheta
  conv_rhs => rw [← tsum_mul_left, ← Equiv.tsum_eq e]
  refine tsum_congr fun m => ?_
  unfold thetaTerm
  have hquad_shift : quadFormC T (fun i => ((e m i : ℂ) + (halfVal false : ℂ))) =
      quadFormC T (fun i => (m i : ℂ) + (halfVal false : ℂ)) +
      2 * (∑ k : Fin g, (T k j : ℂ) * (m k : ℂ)) + (T j j : ℂ) := by
    have he_val : ∀ k : Fin g, ((e m k : ℂ) + (halfVal false : ℂ)) =
        (m k : ℂ) + ejC k := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp [e, ejZ, ejC, halfVal]
      · simp [e, ejZ, ejC, halfVal, Pi.single_eq_of_ne hkj]
    have hm_val : ∀ k : Fin g, ((m k : ℂ) + (halfVal false : ℂ)) = (m k : ℂ) := by
      intro k; simp [halfVal]
    simp only [quadFormC, he_val, hm_val]
    have hexpand : ∀ k l : Fin g,
        (T k l : ℂ) * ((m k : ℂ) + ejC k) * ((m l : ℂ) + ejC l) =
        (T k l : ℂ) * (m k : ℂ) * (m l : ℂ) +
        (T k l : ℂ) * (m k : ℂ) * ejC l +
        (T k l : ℂ) * ejC k * (m l : ℂ) +
        (T k l : ℂ) * ejC k * ejC l := fun k l => by ring
    simp_rw [hexpand, Finset.sum_add_distrib]
    have hterm2 : ∑ k : Fin g, ∑ l : Fin g, (T k l : ℂ) * (m k : ℂ) * ejC l =
        ∑ k : Fin g, (T k j : ℂ) * (m k : ℂ) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single j]
      · simp [ejC]
      · intro l _ hlj; simp [ejC, Pi.single_eq_of_ne hlj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hterm3 : ∑ k : Fin g, ∑ l : Fin g, (T k l : ℂ) * ejC k * (m l : ℂ) =
        ∑ k : Fin g, (T k j : ℂ) * (m k : ℂ) := by
      rw [Finset.sum_eq_single j]
      · refine Finset.sum_congr rfl fun l _ => ?_
        simp [ejC, hsymm j l]
      · intro k _ hkj
        refine Finset.sum_eq_zero fun l _ => ?_
        simp [ejC, Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hterm4 : ∑ k : Fin g, ∑ l : Fin g, (T k l : ℂ) * ejC k * ejC l = (T j j : ℂ) := by
      rw [Finset.sum_eq_single j]
      · rw [Finset.sum_eq_single j]
        · simp [ejC]
        · intro l _ hlj; simp [ejC, Pi.single_eq_of_ne hlj]
        · intro hj; exact absurd (Finset.mem_univ j) hj
      · intro k _ hkj
        refine Finset.sum_eq_zero fun l _ => ?_
        simp [ejC, Pi.single_eq_of_ne hkj]
      · intro hj; exact absurd (Finset.mem_univ j) hj
    rw [hterm2, hterm3, hterm4]
    ring
  have hlin_shift : ∑ i : Fin g, ((e m i : ℂ) + (halfVal false : ℂ)) *
      ((0 : Fin g → ℂ) i + (halfVal (β i) : ℂ)) =
      (∑ i : Fin g, (m i : ℂ) * (halfVal (β i) : ℂ)) + (halfVal (β j) : ℂ) := by
    have he_val : ∀ k : Fin g, ((e m k : ℂ) + (halfVal false : ℂ)) *
        ((0 : Fin g → ℂ) k + (halfVal (β k) : ℂ)) =
        (m k : ℂ) * (halfVal (β k) : ℂ) + ejC k * (halfVal (β k) : ℂ) := by
      intro k
      by_cases hkj : k = j
      · subst hkj; simp [e, ejZ, ejC, halfVal]; ring
      · simp [e, ejZ, ejC, halfVal, Pi.single_eq_of_ne hkj]
    simp_rw [he_val, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [ejC]
    · intro k _ hkj; simp [ejC, Pi.single_eq_of_ne hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hlin_orig : 2 * (Real.pi : ℂ) * Complex.I *
      ∑ i : Fin g, ((m i : ℂ) + (halfVal false : ℂ)) *
        (Complex.I * (T i j : ℂ) + (halfVal (β i) : ℂ)) =
      -2 * (Real.pi : ℂ) * (∑ i : Fin g, (T i j : ℂ) * (m i : ℂ)) +
      2 * (Real.pi : ℂ) * Complex.I * (∑ i : Fin g, (m i : ℂ) * (halfVal (β i) : ℂ)) := by
    have hsplit : ∀ i : Fin g,
        ((m i : ℂ) + (halfVal false : ℂ)) * (Complex.I * (T i j : ℂ) + (halfVal (β i) : ℂ)) =
        Complex.I * ((T i j : ℂ) * (m i : ℂ)) + (m i : ℂ) * (halfVal (β i) : ℂ) := by
      intro i; simp [halfVal]; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    calc
      2 * (Real.pi : ℂ) * Complex.I *
          (Complex.I * ∑ x : Fin g, (T x j : ℂ) * (m x : ℂ) +
            ∑ x : Fin g, (m x : ℂ) * (halfVal (β x) : ℂ))
          = 2 * (Real.pi : ℂ) * (Complex.I * Complex.I) *
              (∑ x : Fin g, (T x j : ℂ) * (m x : ℂ)) +
            2 * (Real.pi : ℂ) * Complex.I *
              (∑ x : Fin g, (m x : ℂ) * (halfVal (β x) : ℂ)) := by ring
      _ = -2 * (Real.pi : ℂ) * (∑ x : Fin g, (T x j : ℂ) * (m x : ℂ)) +
            2 * (Real.pi : ℂ) * Complex.I *
              (∑ x : Fin g, (m x : ℂ) * (halfVal (β x) : ℂ)) := by
        rw [Complex.I_mul_I]; ring
  have hbeta_factor : (if β j then (-1 : ℂ) else 1) =
      Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * (halfVal (β j) : ℂ)) := by
    cases hβ : β j
    · simp [halfVal]
    · simp only [halfVal, ↓reduceIte]
      have harg : -2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) =
          -((Real.pi : ℂ) * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
  rw [hbeta_factor, Complex.ofReal_exp, Complex.ofReal_mul, ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  dsimp only
  rw [hquad_shift, hlin_shift, hlin_orig]
  ring

/-- Helper: if a continuous real function on `[0, 1]` changes sign between `0` and `1`,
it vanishes at some point of `[0, 1]`. -/
private lemma exists_zero_Icc_of_mul_neg {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hsign : φ 0 * φ 1 < 0) : ∃ t ∈ Set.Icc (0 : ℝ) 1, φ t = 0 := by
  rcases lt_or_gt_of_ne (show φ 0 ≠ 0 by intro h0; rw [h0, zero_mul] at hsign; exact lt_irrefl 0 hsign) with
    h0neg | h0pos
  · have h1pos : 0 < φ 1 := by nlinarith
    have h0mem : (0 : ℝ) ∈ Set.Icc (φ 0) (φ 1) := ⟨h0neg.le, h1pos.le⟩
    exact intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn h0mem
  · have h1neg : φ 1 < 0 := by nlinarith
    have h0mem : (0 : ℝ) ∈ Set.Icc (φ 1) (φ 0) := ⟨h1neg.le, h0pos.le⟩
    exact intermediate_value_Icc' (zero_le_one : (0 : ℝ) ≤ 1) hcont.continuousOn h0mem

/-- **Theorem 7 (`delta_eq_zero_of_nonvanishing_paths`):**
If for every `j : Fin g` there exist nonvanishing continuous real `a`-paths (shifted by `e_j`)
and nonvanishing continuous imaginary `b`-paths (from `0` to `i T e_j`), then both
half-integer characteristic vectors vanish: `α = 0` and `β = 0`. -/
theorem delta_eq_zero_of_nonvanishing_paths {g : ℕ} (α β : HalfChar g)
    {T : Matrix (Fin g) (Fin g) ℝ} (hT : T.PosDef)
    (ha : ∀ j : Fin g, ∃ γa : ℝ → (Fin g → ℝ),
      Continuous γa ∧ γa 1 = γa 0 + Pi.single j 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, riemannTheta α β T (fun i => (γa t i : ℂ)) ≠ 0)
    (hb : ∀ j : Fin g, ∃ γb : ℝ → (Fin g → ℝ),
      Continuous γb ∧ γb 0 = 0 ∧ γb 1 = Pi.single j 1 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        riemannTheta α β T (fun i => Complex.I * (T.mulVec (γb t) i : ℂ)) ≠ 0) :
    α = (fun _ => false) ∧ β = (fun _ => false) := by
  have hα : α = fun _ => false := by
    ext j
    cases hαj : α j
    · rfl
    · exfalso
      obtain ⟨γa, hγa_cont, hγa_end, hγa_ne⟩ := ha j
      let φ : ℝ → ℝ := fun t => (riemannTheta α β T (fun i => (γa t i : ℂ))).re
      have hφ_cont : Continuous φ := by
        have hlift : Continuous (fun t : ℝ => (fun i : Fin g => (γa t i : ℂ))) :=
          continuous_pi fun i => Complex.continuous_ofReal.comp ((continuous_apply i).comp hγa_cont)
        exact Complex.continuous_re.comp ((continuous_riemannTheta α β hT).comp hlift)
      have hφ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t ≠ 0 := by
        intro t ht hre0
        apply hγa_ne t ht
        exact Complex.ext hre0 (riemannTheta_im_eq_zero_of_real α β hT (γa t))
      have harg1 : (fun i : Fin g => (γa 1 i : ℂ)) =
          (fun i : Fin g => (γa 0 i : ℂ)) + (Pi.single j 1 : Fin g → ℂ) := by
        ext i
        rw [hγa_end, Pi.add_apply, Pi.add_apply, Complex.ofReal_add]
        by_cases hij : i = j
        · subst hij; simp
        · simp [Pi.single_eq_of_ne hij]
      have hshift := riemannTheta_shift_a α β T (fun i => (γa 0 i : ℂ)) j
      rw [← harg1, hαj] at hshift
      simp only [↓reduceIte, neg_one_mul] at hshift
      have hφ1 : φ 1 = -φ 0 := by
        simp only [φ, hshift, Complex.neg_re]
      have hφ0_ne : φ 0 ≠ 0 := hφ_ne 0 ⟨le_rfl, zero_le_one⟩
      have hsign : φ 0 * φ 1 < 0 := by
        rw [hφ1]
        nlinarith [sq_pos_of_ne_zero hφ0_ne]
      obtain ⟨t, ht, hzt⟩ := exists_zero_Icc_of_mul_neg hφ_cont hsign
      exact hφ_ne t ht hzt
  refine ⟨hα, ?_⟩
  subst hα
  ext j
  cases hβj : β j
  · rfl
  · exfalso
    obtain ⟨γb, hγb_cont, hγb0, hγb1, hγb_ne⟩ := hb j
    let ψ : ℝ → ℝ :=
      fun t => (riemannTheta (fun _ => false) β T
        (fun i => Complex.I * (T.mulVec (γb t) i : ℂ))).re
    have hψ_cont : Continuous ψ := by
      have hmul : Continuous (fun t : ℝ => T.mulVec (γb t)) :=
        continuous_pi fun i => by
          simp only [Matrix.mulVec, dotProduct]
          exact continuous_finsetSum _ fun k _ =>
            continuous_const.mul ((continuous_apply k).comp hγb_cont)
      have hlift : Continuous (fun t : ℝ => fun i : Fin g =>
          Complex.I * (T.mulVec (γb t) i : ℂ)) :=
        continuous_pi fun i =>
          continuous_const.mul (Complex.continuous_ofReal.comp ((continuous_apply i).comp hmul))
      exact Complex.continuous_re.comp
        ((continuous_riemannTheta (fun _ => false) β hT).comp hlift)
    have hψ_ne : ∀ t ∈ Set.Icc (0 : ℝ) 1, ψ t ≠ 0 := by
      intro t ht hre0
      apply hγb_ne t ht
      exact Complex.ext hre0
        (riemannTheta_zero_alpha_im_eq_zero_of_imag β hT (T.mulVec (γb t)))
    have harg0 : (fun i : Fin g => Complex.I * (T.mulVec (γb 0) i : ℂ)) = 0 := by
      ext i
      simp [hγb0]
    have harg1 : (fun i : Fin g => Complex.I * (T.mulVec (γb 1) i : ℂ)) =
        fun i : Fin g => Complex.I * (T i j : ℂ) := by
      ext i
      rw [hγb1, Matrix.mulVec_single]
      simp
    have hshift := riemannTheta_shift_b_zero_alpha β hT j
    rw [hβj] at hshift
    simp only [↓reduceIte] at hshift
    have hψ1 : ψ 1 = -Real.exp (Real.pi * T j j) * ψ 0 := by
      simp only [ψ, harg0, harg1, hshift]
      have hmul : (-1 : ℂ) * (Real.exp (Real.pi * T j j) : ℂ) *
          riemannTheta (fun _ => false) β T 0 =
          ((-Real.exp (Real.pi * T j j) : ℝ) : ℂ) * riemannTheta (fun _ => false) β T 0 := by
        push_cast; ring
      rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hψ0_ne : ψ 0 ≠ 0 := hψ_ne 0 ⟨le_rfl, zero_le_one⟩
    have hexp_pos : 0 < Real.exp (Real.pi * T j j) := Real.exp_pos _
    have hsign : ψ 0 * ψ 1 < 0 := by
      rw [hψ1]
      have hsq : 0 < (ψ 0) ^ 2 := sq_pos_of_ne_zero hψ0_ne
      nlinarith
    obtain ⟨t, ht, hzt⟩ := exists_zero_Icc_of_mul_neg hψ_cont hsign
    exact hψ_ne t ht hzt

end AnalyticCapacitySubadditivity
