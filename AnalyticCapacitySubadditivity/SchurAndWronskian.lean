import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Schur Complement, Boundary Curvature Cancellation, Wronskian Extraction, and Hadamard Identities

This module formally verifies all exact algebraic, differential, and boundary identities from
§§1, 4, 5, and 6 of the proof of subadditivity of analytic capacity (zero `sorry`, zero axioms):

1. `det_U_eq_Psi`: `det U = ‖qw‖^2 - ‖Hw‖^2`.
2. `schur_complement_3x3`: exact 3×3 Schur complement `det M₃ / det U = L12 - (Fw1 * q2 + Gw1 * H2) / Ψ`.
3. `boundary_Fw_Gw_adj` and `boundary_Pw_tau_im_eq_zero`: boundary adjointness of `Fw, Gw` and
   real-valuedness of `Pw * τ = (q * Fw + H * Gw) * τ`.
4. `boundary_curvature_cancellation`: exact cancellation of the boundary curvature `κ` in the
   tangential Wronskian, yielding `(-2 * Re((q Fw' - q' Fw) τ^2) : ℂ) = -(W_q + W_H) τ^2`.
5. `odd_second_deriv_at_zero` (and `odd_log_ratio_second_deriv_at_zero`): the second derivative
   at `0` of any odd function `g : ℝ → ℂ` vanishes identically.
6. `eps_sq_identity_extraction_general`, `eps_sq_identity_extraction`, and
   `eps_sq_identity_extraction_of_wronskian`: exact extraction of the `ε^2` identity
   `-(W + P^2 / Ψ) / Ψ = H_Θ` (`-W - P^2 / Ψ = Ψ * H_Θ`).
7. `boundary_Kw_eq_and_nonneg`: combining boundary realness, curvature cancellation, and
   positive semidefiniteness of the theta Hessian to deduce `Kw = ‖Pw‖^2 / Ψ + Ψ * Q_real ≥ 0`.
8. `genus_zero_unit_disk_Kw`: exact genus-0 unit-disk verification showing `Q_w(ζ) = 0` and
   `K_w(ζ) = 4 (‖w‖^2 - 1) Im(w ζ̄)^2 / (‖w‖^2 ‖w - ζ‖^4) ≥ 0`.
9. `hadamard_cap_pointwise_identity`: exact Lemma 6.1 pointwise boundary identities.
-/

open Complex Metric Set Filter Topology Matrix
open scoped Real BigOperators

namespace AnalyticCapacitySubadditivity

/-! ### Helper lemmas for complex conjugation and unit-modulus tangents -/

private lemma mul_conj_eq_norm_sq (z : ℂ) : z * starRingEnd ℂ z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma conj_mul_eq_norm_sq (z : ℂ) : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, mul_conj_eq_norm_sq]

private lemma mul_conj_eq_one_of_norm_eq_one {τ : ℂ} (hτ : ‖τ‖ = 1) :
    τ * starRingEnd ℂ τ = 1 := by
  rw [mul_conj_eq_norm_sq, hτ]
  norm_num

private lemma conj_eq_inv_of_norm_eq_one {τ : ℂ} (hτ : ‖τ‖ = 1) :
    starRingEnd ℂ τ = τ⁻¹ := by
  have hne : τ ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hτ
    norm_num at hτ
  have h1 := mul_conj_eq_one_of_norm_eq_one hτ
  exact eq_inv_of_mul_eq_one_right h1

private lemma sq_eq_norm_sq_of_im_eq_zero {z : ℂ} (hz : z.im = 0) :
    z ^ 2 = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  have hzre : z = (z.re : ℂ) := Complex.ext rfl (by simp [hz])
  have hnorm : ‖z‖ ^ 2 = z.re ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz]
    ring
  rw [hnorm]
  conv_lhs => rw [hzre]
  push_cast
  rfl

/-! ### 1 & 2: The 2×2 matrix `U` and the 3×3 Schur complement -/

/-- The 2×2 Garabedian/Szegő block matrix `U(w)`. -/
def U (qw Hw : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Complex.I * qw, -starRingEnd ℂ Hw;
     -Hw, -Complex.I * starRingEnd ℂ qw]

/-- **Identity 1 (`det_U_eq_Psi`):** `det U = ‖qw‖^2 - ‖Hw‖^2`. -/
theorem det_U_eq_Psi (qw Hw : ℂ) :
    (U qw Hw).det = ((‖qw‖ ^ 2 - ‖Hw‖ ^ 2 : ℝ) : ℂ) := by
  simp only [U, Matrix.det_fin_two_of]
  have h1 : Complex.I * qw * (-Complex.I * starRingEnd ℂ qw) = qw * starRingEnd ℂ qw := by
    calc
      Complex.I * qw * (-Complex.I * starRingEnd ℂ qw)
          = -(Complex.I * Complex.I) * (qw * starRingEnd ℂ qw) := by ring
      _ = qw * starRingEnd ℂ qw := by rw [Complex.I_mul_I]; ring
  rw [h1, mul_conj_eq_norm_sq]
  have h2 : -starRingEnd ℂ Hw * -Hw = Hw * starRingEnd ℂ Hw := by ring
  rw [h2, mul_conj_eq_norm_sq]
  push_cast
  ring

/-- **Identity 2 (`schur_complement_3x3`):** Exact 3×3 Schur complement formula. -/
theorem schur_complement_3x3 (L12 L1w S1w q2 H2 qw Hw : ℂ)
    (hΨ : ((‖qw‖ ^ 2 - ‖Hw‖ ^ 2 : ℝ) : ℂ) ≠ 0) :
    let M₃ : Matrix (Fin 3) (Fin 3) ℂ :=
      !![L12, L1w, Complex.I * S1w;
         Complex.I * q2, Complex.I * qw, -starRingEnd ℂ Hw;
         -H2, -Hw, -Complex.I * starRingEnd ℂ qw]
    let Fw1 : ℂ := starRingEnd ℂ qw * L1w - Hw * S1w
    let Gw1 : ℂ := qw * S1w - starRingEnd ℂ Hw * L1w
    let Ψ : ℂ := ((‖qw‖ ^ 2 - ‖Hw‖ ^ 2 : ℝ) : ℂ)
    M₃.det / (U qw Hw).det = L12 - (Fw1 * q2 + Gw1 * H2) / Ψ := by
  intro M₃ Fw1 Gw1 Ψ
  have hdetU : (U qw Hw).det = Ψ := det_U_eq_Psi qw Hw
  rw [hdetU]
  have hdetM3 : M₃.det = L12 * Ψ - (Fw1 * q2 + Gw1 * H2) := by
    simp only [M₃, Fw1, Gw1, Ψ, Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    have hq : qw * starRingEnd ℂ qw = ((‖qw‖ ^ 2 : ℝ) : ℂ) := mul_conj_eq_norm_sq qw
    have hH : Hw * starRingEnd ℂ Hw = ((‖Hw‖ ^ 2 : ℝ) : ℂ) := mul_conj_eq_norm_sq Hw
    rw [Complex.ofReal_sub, ← hq, ← hH]
    have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
    calc
      L12 * (Complex.I * qw) * (-Complex.I * starRingEnd ℂ qw) -
          L12 * -starRingEnd ℂ Hw * -Hw -
          L1w * (Complex.I * q2) * (-Complex.I * starRingEnd ℂ qw) +
          L1w * -starRingEnd ℂ Hw * -H2 +
          Complex.I * S1w * (Complex.I * q2) * -Hw -
          Complex.I * S1w * (Complex.I * qw) * -H2
          = L12 * (-(Complex.I ^ 2) * (qw * starRingEnd ℂ qw) - Hw * starRingEnd ℂ Hw) +
            (Complex.I ^ 2) * (L1w * starRingEnd ℂ qw * q2 - S1w * Hw * q2 +
              S1w * qw * H2) + L1w * starRingEnd ℂ Hw * H2 := by ring
      _ = L12 * (qw * starRingEnd ℂ qw - Hw * starRingEnd ℂ Hw) -
            ((starRingEnd ℂ qw * L1w - Hw * S1w) * q2 +
              (qw * S1w - starRingEnd ℂ Hw * L1w) * H2) := by
        rw [hI2]; ring
  rw [hdetM3]
  have hΨ' : Ψ ≠ 0 := hΨ
  field_simp [hΨ']

/-! ### 3: Boundary adjointness of `Fw, Gw` and realness of `Pw * τ` -/

/-- **Identity 3a (`boundary_Fw_Gw_adj`):** Boundary adjoint relations for `Fw` and `Gw`. -/
theorem boundary_Fw_Gw_adj {qw Hw L S τ : ℂ}
    (hS : starRingEnd ℂ S = Complex.I * L * τ)
    (hL : starRingEnd ℂ L = Complex.I * S * τ) :
    let Fw : ℂ := starRingEnd ℂ qw * L - Hw * S
    let Gw : ℂ := qw * S - starRingEnd ℂ Hw * L
    starRingEnd ℂ Fw = Complex.I * Gw * τ ∧ starRingEnd ℂ Gw = Complex.I * Fw * τ := by
  intro Fw Gw
  constructor
  · simp only [Fw, Gw, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hL, hS]
    ring
  · simp only [Fw, Gw, map_sub, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, hL, hS]
    ring

/-- **Identity 3b (`boundary_Pw_tau_im_eq_zero`):** On the boundary, `(q * Fw + H * Gw) * τ`
is purely real. -/
theorem boundary_Pw_tau_im_eq_zero {q H Fw Gw τ : ℂ}
    (hτ : ‖τ‖ = 1)
    (hH : starRingEnd ℂ H = -Complex.I * q * τ)
    (hq : starRingEnd ℂ q = -Complex.I * H * τ)
    (hFw : starRingEnd ℂ Fw = Complex.I * Gw * τ)
    (hGw : starRingEnd ℂ Gw = Complex.I * Fw * τ) :
    ((q * Fw + H * Gw) * τ).im = 0 := by
  have hτ1 : τ * starRingEnd ℂ τ = 1 := mul_conj_eq_one_of_norm_eq_one hτ
  have hconj : starRingEnd ℂ ((q * Fw + H * Gw) * τ) = (q * Fw + H * Gw) * τ := by
    simp only [map_mul, map_add, hq, hH, hFw, hGw]
    calc
      (-Complex.I * H * τ * (Complex.I * Gw * τ) + -Complex.I * q * τ * (Complex.I * Fw * τ)) *
          starRingEnd ℂ τ
          = -(Complex.I * Complex.I) * (q * Fw + H * Gw) * τ * (τ * starRingEnd ℂ τ) := by ring
      _ = (q * Fw + H * Gw) * τ := by rw [Complex.I_mul_I, hτ1]; ring
  have him := congrArg Complex.im hconj
  rw [Complex.conj_im] at him
  linarith

/-- Direct kernel-level version of `boundary_Pw_tau_im_eq_zero`. -/
theorem boundary_Pw_tau_im_eq_zero_of_LS {qw Hw q H L S τ : ℂ}
    (hτ : ‖τ‖ = 1)
    (hH : starRingEnd ℂ H = -Complex.I * q * τ)
    (hq : starRingEnd ℂ q = -Complex.I * H * τ)
    (hS : starRingEnd ℂ S = Complex.I * L * τ)
    (hL : starRingEnd ℂ L = Complex.I * S * τ) :
    let Fw : ℂ := starRingEnd ℂ qw * L - Hw * S
    let Gw : ℂ := qw * S - starRingEnd ℂ Hw * L
    ((q * Fw + H * Gw) * τ).im = 0 := by
  obtain ⟨hFw, hGw⟩ := boundary_Fw_Gw_adj (qw := qw) (Hw := Hw) hS hL
  exact boundary_Pw_tau_im_eq_zero hτ hH hq hFw hGw

/-! ### 4: Boundary curvature cancellation -/

/-- **Identity 4 (`boundary_curvature_cancellation`):**
The boundary curvature `κ` cancels identically in the tangential Wronskian, giving
`conj ((q Fw' - q' Fw) τ^2) = (H Gw' - H' Gw) τ^2` and
`(-2 * Re ((q Fw' - q' Fw) τ^2) : ℂ) = -((q Fw' - q' Fw) + (H Gw' - H' Gw)) * τ^2`. -/
theorem boundary_curvature_cancellation {q H q' H' Fw Gw Fw' Gw' τ : ℂ} {κ : ℝ}
    (hτ : ‖τ‖ = 1)
    (hq : starRingEnd ℂ q = -Complex.I * H * τ)
    (hFw : starRingEnd ℂ Fw = Complex.I * Gw * τ)
    (hq' : starRingEnd ℂ (q' * τ) = -Complex.I * H' * τ ^ 2 + (κ : ℂ) * H * τ)
    (hFw' : starRingEnd ℂ (Fw' * τ) = Complex.I * Gw' * τ ^ 2 - (κ : ℂ) * Gw * τ) :
    starRingEnd ℂ ((q * Fw' - q' * Fw) * τ ^ 2) = (H * Gw' - H' * Gw) * τ ^ 2 ∧
    (-2 * (((q * Fw' - q' * Fw) * τ ^ 2).re) : ℂ) =
      -((q * Fw' - q' * Fw) + (H * Gw' - H' * Gw)) * τ ^ 2 := by
  have hτ1 : τ * starRingEnd ℂ τ = 1 := mul_conj_eq_one_of_norm_eq_one hτ
  have h1 : starRingEnd ℂ ((q * Fw' - q' * Fw) * τ ^ 2) = (H * Gw' - H' * Gw) * τ ^ 2 := by
    have hsplit : (q * Fw' - q' * Fw) * τ ^ 2 = (q * (Fw' * τ) - (q' * τ) * Fw) * τ := by ring
    rw [hsplit, map_mul, map_sub, map_mul (starRingEnd ℂ) q (Fw' * τ),
      map_mul (starRingEnd ℂ) (q' * τ) Fw, hq, hFw, hq', hFw']
    calc
      (-Complex.I * H * τ * (Complex.I * Gw' * τ ^ 2 - (κ : ℂ) * Gw * τ) -
          (-Complex.I * H' * τ ^ 2 + (κ : ℂ) * H * τ) * (Complex.I * Gw * τ)) *
          starRingEnd ℂ τ
          = -(Complex.I * Complex.I) * (H * Gw' - H' * Gw) * τ ^ 2 * (τ * starRingEnd ℂ τ) := by
            ring
      _ = (H * Gw' - H' * Gw) * τ ^ 2 := by rw [Complex.I_mul_I, hτ1]; ring
  refine ⟨h1, ?_⟩
  have hadd : ((q * Fw' - q' * Fw) * τ ^ 2) + starRingEnd ℂ ((q * Fw' - q' * Fw) * τ ^ 2) =
      ((2 * ((q * Fw' - q' * Fw) * τ ^ 2).re : ℝ) : ℂ) := by
    rw [Complex.add_conj]
  rw [h1] at hadd
  have hneg := congrArg Neg.neg hadd
  push_cast at hneg
  linear_combination -hneg

/-! ### 5: Second derivative of an odd function at 0 -/

/-- The derivative of an odd function `g : ℝ → ℂ` is even. -/
lemma deriv_even_of_odd {g : ℝ → ℂ} (hodd : ∀ t : ℝ, g (-t) = -g t) :
    ∀ t : ℝ, deriv g (-t) = deriv g t := by
  have hfun : (fun s : ℝ => -g (-s)) = g := funext fun s => by rw [hodd, neg_neg]
  intro t
  by_cases hd : DifferentiableAt ℝ g (-t)
  · have h1 : HasDerivAt (fun s : ℝ => -g (-s)) (-((-1 : ℝ) • deriv g (-t))) t :=
      (hd.hasDerivAt.scomp t (hasDerivAt_neg t)).neg
    rw [hfun] at h1
    have hval : -((-1 : ℝ) • deriv g (-t)) = deriv g (-t) := by simp
    rw [hval] at h1
    exact h1.deriv.symm
  · have hnd : ¬ DifferentiableAt ℝ g t := by
      intro hdt
      have hcomp : HasDerivAt g (deriv g t) (-(-t)) := by
        simpa [neg_neg] using hdt.hasDerivAt
      have h1 : HasDerivAt (fun s : ℝ => -g (-s)) (-((-1 : ℝ) • deriv g t)) (-t) :=
        (hcomp.scomp (-t) (hasDerivAt_neg (-t))).neg
      rw [hfun] at h1
      exact hd h1.differentiableAt
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hnd]

/-- The derivative of an even function `f : ℝ → ℂ` at `0` vanishes. -/
lemma deriv_zero_of_even {f : ℝ → ℂ} (heven : ∀ t : ℝ, f (-t) = f t) :
    deriv f 0 = 0 := by
  have hfun : (fun s : ℝ => f (-s)) = f := funext heven
  by_cases hd : DifferentiableAt ℝ f 0
  · have hcomp : HasDerivAt f (deriv f 0) (-(0 : ℝ)) := by
      simpa [neg_zero] using hd.hasDerivAt
    have h1 : HasDerivAt (fun s : ℝ => f (-s)) ((-1 : ℝ) • deriv f 0) 0 :=
      hcomp.scomp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))
    rw [hfun] at h1
    have heq : deriv f 0 = -(deriv f 0) := by
      simpa using h1.deriv
    have h2 : (2 : ℂ) * deriv f 0 = 0 := by linear_combination heq
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  · exact deriv_zero_of_not_differentiableAt hd

/-- **Identity 5 (`odd_second_deriv_at_zero`):** For any odd function `g : ℝ → ℂ`,
`deriv (deriv g) 0 = 0`. -/
theorem odd_second_deriv_at_zero {g : ℝ → ℂ} (hodd : ∀ t : ℝ, g (-t) = -g t) :
    deriv (deriv g) 0 = 0 :=
  deriv_zero_of_even (deriv_even_of_odd hodd)

/-- Local version: if `g` is odd in a neighborhood of `0`, then `deriv (deriv g) 0 = 0`. -/
theorem odd_second_deriv_at_zero_nhds {g : ℝ → ℂ}
    (hodd : ∀ᶠ t in 𝓝 (0 : ℝ), g (-t) = -g t) :
    deriv (deriv g) 0 = 0 := by
  rw [Metric.eventually_nhds_iff] at hodd
  obtain ⟨δ, hδ, hodd_ball⟩ := hodd
  let gtilde : ℝ → ℂ := fun t => if |t| < δ then g t else 0
  have hodd_global : ∀ t : ℝ, gtilde (-t) = -gtilde t := by
    intro t
    by_cases ht : |t| < δ
    · have hnt : |-t| < δ := by simpa [abs_neg] using ht
      have hdist : dist t 0 < δ := by simpa [Real.dist_eq, sub_zero] using ht
      simp only [gtilde, hnt, ht, ↓reduceIte]
      exact hodd_ball hdist
    · simp [gtilde, ht]
  have heq : gtilde =ᶠ[𝓝 (0 : ℝ)] g := by
    rw [Filter.EventuallyEq, Metric.eventually_nhds_iff]
    refine ⟨δ, hδ, fun t ht => ?_⟩
    have habs : |t| < δ := by simpa [Real.dist_eq, sub_zero] using ht
    simp [gtilde, habs]
  have hderiv_eq : deriv gtilde =ᶠ[𝓝 (0 : ℝ)] deriv g := heq.deriv
  rw [← hderiv_eq.deriv_eq]
  exact odd_second_deriv_at_zero hodd_global

/-- Corollary for `t ↦ Complex.log (h (t / 2)) - Complex.log (h (-t / 2))`. -/
theorem odd_log_ratio_second_deriv_at_zero (h : ℝ → ℂ) :
    deriv (deriv (fun t : ℝ => Complex.log (h (t / 2)) - Complex.log (h (-t / 2)))) 0 = 0 := by
  refine odd_second_deriv_at_zero fun t => ?_
  have h1 : (-t) / 2 = -(t / 2) := neg_div 2 t
  have h2 : -(-t) / 2 = t / 2 := by ring
  rw [h1, h2]
  ring

/-! ### 6: Exact `ε^2`-coefficient identity extraction -/

/-- Second-order remainder bound for `Complex.log (1 - z)` when `‖z‖ < 1`. -/
private lemma norm_log_one_sub_add_add_sq_div_two_le {z : ℂ} (hz : ‖z‖ < 1) :
    ‖Complex.log (1 - z) + z + z ^ 2 / 2‖ ≤ ‖z‖ ^ 3 * (1 - ‖z‖)⁻¹ / 3 := by
  have h := Complex.norm_log_sub_logTaylor_le 2 (z := -z) (by simpa [norm_neg] using hz)
  have htay : Complex.logTaylor 3 (-z) = -z - z ^ 2 / 2 := by
    simp only [Complex.logTaylor, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
    norm_num
    ring
  rw [htay, norm_neg] at h
  have hsub : 1 + -z = 1 - z := by ring
  have harg : Complex.log (1 - z) - (-z - z ^ 2 / 2) = Complex.log (1 - z) + z + z ^ 2 / 2 := by
    ring
  rw [hsub, harg] at h
  norm_num at h
  exact h

/-- Second-order Taylor limit `f ε / ε^2 → H / 2` for a function `f : ℝ → ℂ` twice
differentiable at `0` with `f 0 = 0`, `f' 0 = 0`, `f'' 0 = H`. -/
private lemma tendsto_div_sq_of_hasDerivAt_deriv {f : ℝ → ℂ} {H : ℂ}
    (hf0 : f 0 = 0)
    (hf'0 : HasDerivAt f 0 0)
    (hdiff : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ f t)
    (hf'' : HasDerivAt (deriv f) H 0) :
    Tendsto (fun ε : ℝ => f ε / ((ε : ℂ) ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 (H / 2)) := by
  let ψ : ℝ → ℂ := fun t => f t - (H / 2) * (t : ℂ) ^ 2
  have hψ0 : ψ 0 = 0 := by simp [ψ, hf0]
  have hψ_tend : Tendsto (fun ε : ℝ => ψ ε / ((ε : ℂ) ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hf'0_val : deriv f 0 = 0 := hf'0.deriv
    have hlo := (hasDerivAt_iff_isLittleO.mp hf'').bound (half_pos hδ)
    have hboth : ∀ᶠ t in 𝓝 (0 : ℝ),
        DifferentiableAt ℝ f t ∧ ‖deriv f t - (t : ℂ) * H‖ ≤ (δ / 2) * |t| := by
      filter_upwards [hdiff, hlo] with t hdt hbt
      refine ⟨hdt, ?_⟩
      simpa [hf'0_val, sub_zero, Complex.real_smul, Real.norm_eq_abs] using hbt
    rw [Metric.eventually_nhds_iff] at hboth
    obtain ⟨r, hr, hball⟩ := hboth
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
    refine ⟨r, hr, fun ε hε hεne => ?_⟩
    have hε_abs : |ε| < r := by simpa [Real.dist_eq, sub_zero] using hε
    have hε_pos : 0 < |ε| := abs_pos.mpr hεne
    have hderiv_ψ : ∀ t ∈ Set.uIcc (0 : ℝ) ε,
        HasDerivWithinAt ψ (deriv f t - (t : ℂ) * H) (Set.uIcc (0 : ℝ) ε) t := by
      intro t ht
      have ht_le : |t| ≤ |ε| := by
        rcases le_total 0 ε with h0ε | hε0
        · rw [Set.uIcc_of_le h0ε] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg h0ε]
          exact ht.2
        · rw [Set.uIcc_of_ge hε0] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos hε0]
          linarith [ht.1]
      have htr : dist t 0 < r := by
        simpa [Real.dist_eq, sub_zero] using lt_of_le_of_lt ht_le hε_abs
      have hft : HasDerivAt f (deriv f t) t := (hball htr).1.hasDerivAt
      have hsq : HasDerivAt (fun x : ℝ => (H / 2) * (x : ℂ) ^ 2) ((t : ℂ) * H) t := by
        have hsqR : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
          simpa using hasDerivAt_pow 2 t
        have hsqC : HasDerivAt (fun x : ℝ => (x : ℂ) ^ 2) ((2 * t : ℝ) : ℂ) t := by
          have hc := Complex.ofRealCLM.hasDerivAt.scomp t hsqR
          have hfun : (Complex.ofRealCLM ∘ fun x : ℝ => x ^ 2) = fun x : ℝ => (x : ℂ) ^ 2 := by
            ext x; simp
          rw [hfun] at hc
          simpa [Complex.real_smul] using hc
        have hm := hsqC.const_mul (H / 2)
        convert hm using 1
        push_cast
        ring
      exact (hft.sub hsq).hasDerivWithinAt
    have hbound_ψ : ∀ t ∈ Set.uIcc (0 : ℝ) ε, ‖deriv f t - (t : ℂ) * H‖ ≤ (δ / 2) * |ε| := by
      intro t ht
      have ht_le : |t| ≤ |ε| := by
        rcases le_total 0 ε with h0ε | hε0
        · rw [Set.uIcc_of_le h0ε] at ht
          rw [abs_of_nonneg ht.1, abs_of_nonneg h0ε]
          exact ht.2
        · rw [Set.uIcc_of_ge hε0] at ht
          rw [abs_of_nonpos ht.2, abs_of_nonpos hε0]
          linarith [ht.1]
      have htr : dist t 0 < r := by
        simpa [Real.dist_eq, sub_zero] using lt_of_le_of_lt ht_le hε_abs
      exact le_trans (hball htr).2 (mul_le_mul_of_nonneg_left ht_le (half_pos hδ).le)
    have hmvt := (convex_uIcc (0 : ℝ) ε).norm_image_sub_le_of_norm_hasDerivWithin_le
      hderiv_ψ hbound_ψ Set.left_mem_uIcc Set.right_mem_uIcc
    rw [hψ0, sub_zero, sub_zero, Real.norm_eq_abs] at hmvt
    rw [dist_zero_right, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hsq_pos : 0 < |ε| ^ 2 := sq_pos_of_pos hε_pos
    calc
      ‖ψ ε‖ / |ε| ^ 2 ≤ ((δ / 2) * |ε| * |ε|) / |ε| ^ 2 :=
        div_le_div_of_nonneg_right hmvt hsq_pos.le
      _ = δ / 2 := by field_simp [hε_pos.ne']
      _ < δ := half_lt_self hδ
  have hadd := hψ_tend.add_const (H / 2)
  rw [zero_add] at hadd
  refine hadd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
  simp only [ψ]
  field_simp [hεC]
  ring

/-- General `ε^2`-coefficient extraction for arbitrary derivative `R'` of `R` at `0`:
if `R 0 = P`, `HasDerivAt R R' 0`, `A 0 = 1`, `HasDerivAt A 0 0`, and
`Complex.log (1 - ε * R ε / (Ψ * A ε))` agrees near `0` with `Φ_odd ε + Φ_Θ ε`, then
`-(2 * R' + P^2 / Ψ) / Ψ = H_Θ` and `-2 * R' - P^2 / Ψ = Ψ * H_Θ`. -/
theorem eps_sq_identity_extraction_general {R A Φ_odd Φ_Θ : ℝ → ℂ} {P R' Ψ H_Θ : ℂ}
    (hΨ : Ψ ≠ 0)
    (hR0 : R 0 = P) (hR' : HasDerivAt R R' 0)
    (hA0 : A 0 = 1) (hA' : HasDerivAt A 0 0)
    (heq : (fun ε : ℝ => Complex.log (1 - (ε : ℂ) * R ε / (Ψ * A ε))) =ᶠ[𝓝 (0 : ℝ)]
      (fun ε : ℝ => Φ_odd ε + Φ_Θ ε))
    (hodd : ∀ᶠ ε in 𝓝 (0 : ℝ), Φ_odd (-ε) = -Φ_odd ε)
    (hΦ_diff : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ Φ_Θ ε)
    (hΦ' : HasDerivAt Φ_Θ 0 0)
    (hΦ'' : HasDerivAt (deriv Φ_Θ) H_Θ 0) :
    -(2 * R' + P ^ 2 / Ψ) / Ψ = H_Θ ∧ -2 * R' - P ^ 2 / Ψ = Ψ * H_Θ := by
  let Φ_LHS : ℝ → ℂ := fun ε => Complex.log (1 - (ε : ℂ) * R ε / (Ψ * A ε))
  have hΦ_odd0 : Φ_odd 0 = 0 := by
    have h0 := hodd.self_of_nhds
    rw [neg_zero] at h0
    have h2 : (2 : ℂ) * Φ_odd 0 = 0 := by linear_combination h0
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hΦ_Θ0 : Φ_Θ 0 = 0 := by
    have h0 := heq.eq_of_nhds
    simp only [Complex.ofReal_zero, zero_mul, zero_div, sub_zero, Complex.log_one, hΦ_odd0,
      zero_add] at h0
    exact h0.symm
  have hneg_tend : Tendsto (fun ε : ℝ => -ε) (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : Tendsto (fun ε : ℝ => -ε) (𝓝 (0 : ℝ)) (𝓝 (-(0 : ℝ))) :=
        (continuous_neg (G := ℝ)).continuousAt.tendsto
      rw [neg_zero] at hc
      exact hc.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact neg_ne_zero.mpr hε
  -- RHS limit: (Φ_LHS ε + Φ_LHS (-ε)) / ε^2 → H_Θ
  have hΘ_pos : Tendsto (fun ε : ℝ => Φ_Θ ε / ((ε : ℂ) ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 (H_Θ / 2)) :=
    tendsto_div_sq_of_hasDerivAt_deriv hΦ_Θ0 hΦ' hΦ_diff hΦ''
  have hΘ_neg : Tendsto (fun ε : ℝ => Φ_Θ (-ε) / ((ε : ℂ) ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 (H_Θ / 2)) := by
    have hcomp := hΘ_pos.comp hneg_tend
    refine hcomp.congr fun ε => ?_
    simp only [Function.comp_apply, Complex.ofReal_neg, neg_sq]
  have hΘ_sum : Tendsto (fun ε : ℝ => (Φ_Θ ε + Φ_Θ (-ε)) / ((ε : ℂ) ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 H_Θ) := by
    have hadd := hΘ_pos.add hΘ_neg
    have hhalf : H_Θ / 2 + H_Θ / 2 = H_Θ := by ring
    rw [hhalf] at hadd
    refine hadd.congr fun ε => by ring
  have hRHS : Tendsto (fun ε : ℝ => (Φ_LHS ε + Φ_LHS (-ε)) / ((ε : ℂ) ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 H_Θ) := by
    refine hΘ_sum.congr' ?_
    have heq_w : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Φ_LHS ε = Φ_odd ε + Φ_Θ ε :=
      heq.filter_mono nhdsWithin_le_nhds
    have heq_neg : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Φ_LHS (-ε) = Φ_odd (-ε) + Φ_Θ (-ε) :=
      hneg_tend.eventually heq_w
    have hodd_w : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), Φ_odd (-ε) = -Φ_odd ε :=
      hodd.filter_mono nhdsWithin_le_nhds
    filter_upwards [heq_w, heq_neg, hodd_w] with ε h1 h2 h3
    rw [h1, h2, h3]
    ring
  -- LHS limit: (Φ_LHS ε + Φ_LHS (-ε)) / ε^2 → -(2 * R' + P^2 / Ψ) / Ψ
  let g : ℝ → ℂ := fun ε => R ε / A ε
  have hg0 : g 0 = P := by simp [g, hR0, hA0]
  have hg' : HasDerivAt g R' 0 := by
    have hd := hR'.div hA' (by rw [hA0]; exact one_ne_zero)
    rw [hR0, hA0] at hd
    convert hd using 1
    ring
  have hg_cont : Tendsto g (𝓝[≠] (0 : ℝ)) (𝓝 P) := by
    rw [← hg0]
    exact hg'.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hg_neg_cont : Tendsto (fun ε : ℝ => g (-ε)) (𝓝[≠] (0 : ℝ)) (𝓝 P) :=
    hg_cont.comp hneg_tend
  have hg_slope_pos : Tendsto (fun ε : ℝ => (g ε - P) / (ε : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 R') := by
    have hs := hasDerivAt_iff_tendsto_slope.mp hg'
    refine hs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε _
    simp only [slope_def_module, sub_zero, hg0, div_eq_inv_mul, Complex.real_smul,
      Complex.ofReal_inv]
  have hg_slope_neg : Tendsto (fun ε : ℝ => (g (-ε) - P) / ((-ε : ℝ) : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 R') :=
    hg_slope_pos.comp hneg_tend
  have hg_symm : Tendsto (fun ε : ℝ => (g ε - g (-ε)) / (ε : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (2 * R')) := by
    have hadd := hg_slope_pos.add hg_slope_neg
    have h2 : R' + R' = 2 * R' := by ring
    rw [h2] at hadd
    refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    simp only [Complex.ofReal_neg]
    field_simp [hεC]
    ring
  let u : ℝ → ℂ := fun ε => (ε : ℂ) * g ε / Ψ
  have hu_eq : ∀ ε : ℝ, (ε : ℂ) * R ε / (Ψ * A ε) = u ε := by
    intro ε
    simp only [u, g]
    ring
  have hu_tend0 : Tendsto u (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcoe : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h : Tendsto (fun ε : ℝ => (ε : ℂ)) (𝓝 (0 : ℝ)) (𝓝 ((0 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.continuousAt.tendsto
      rw [Complex.ofReal_zero] at h
      exact h.mono_left nhdsWithin_le_nhds
    have hm := (hcoe.mul hg_cont).div_const Ψ
    simpa [u] using hm
  have hu_neg_tend0 : Tendsto (fun ε : ℝ => u (-ε)) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
    hu_tend0.comp hneg_tend
  let rem : ℂ → ℂ := fun z => Complex.log (1 - z) + z + z ^ 2 / 2
  have hrem_pos : Tendsto (fun ε : ℝ => rem (u ε) / ((ε : ℂ) ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hupper : Tendsto (fun ε : ℝ => ‖g ε / Ψ‖ ^ 2 * ‖u ε‖) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
      have h1 := ((hg_cont.div_const Ψ).norm.pow 2).mul hu_tend0.norm
      simpa using h1
    refine squeeze_zero_norm' ?_ hupper
    have hu_norm0 : Tendsto (fun ε : ℝ => ‖u ε‖) (𝓝[≠] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
      simpa using hu_tend0.norm
    have hu_small : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ‖u ε‖ < 1 / 2 :=
      hu_norm0.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [hu_small, self_mem_nhdsWithin] with ε hlt hεne
    have hlt1 : ‖u ε‖ < 1 := by linarith
    have hbound := norm_log_one_sub_add_add_sq_div_two_le hlt1
    have hinv_le : (1 - ‖u ε‖)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have hrem_le : ‖rem (u ε)‖ ≤ ‖u ε‖ ^ 3 := by
      have h3 : ‖u ε‖ ^ 3 * (1 - ‖u ε‖)⁻¹ / 3 ≤ ‖u ε‖ ^ 3 * 2 / 3 := by
        gcongr
      have h23 : ‖u ε‖ ^ 3 * 2 / 3 ≤ ‖u ε‖ ^ 3 := by
        nlinarith [pow_nonneg (norm_nonneg (u ε)) 3]
      exact le_trans hbound (le_trans h3 h23)
    rw [norm_norm, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs]
    have hu_norm : ‖u ε‖ = |ε| * ‖g ε / Ψ‖ := by
      have : u ε = (ε : ℂ) * (g ε / Ψ) := by simp only [u]; ring
      rw [this, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hε_pos : 0 < |ε| := abs_pos.mpr hεne
    calc
      ‖rem (u ε)‖ / |ε| ^ 2 ≤ ‖u ε‖ ^ 3 / |ε| ^ 2 :=
        div_le_div_of_nonneg_right hrem_le (sq_nonneg _)
      _ = (|ε| * ‖g ε / Ψ‖) ^ 2 * ‖u ε‖ / |ε| ^ 2 := by
        rw [pow_succ, ← hu_norm]
      _ = ‖g ε / Ψ‖ ^ 2 * ‖u ε‖ := by
        field_simp [hε_pos.ne']
  have hrem_neg : Tendsto (fun ε : ℝ => rem (u (-ε)) / ((ε : ℂ) ^ 2)) (𝓝[≠] (0 : ℝ)) (𝓝 0) := by
    have hcomp := hrem_pos.comp hneg_tend
    refine hcomp.congr fun ε => ?_
    simp only [Function.comp_apply, Complex.ofReal_neg, neg_sq]
  have hterm1 : Tendsto (fun ε : ℝ => -((u ε + u (-ε)) / ((ε : ℂ) ^ 2)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(2 * R' / Ψ))) := by
    have h1 := (hg_symm.div_const Ψ).neg
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    simp only [u, Complex.ofReal_neg]
    field_simp [hεC, hΨ]
    ring
  have hterm2 : Tendsto (fun ε : ℝ => -(u ε ^ 2 / 2 / ((ε : ℂ) ^ 2)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-((P / Ψ) ^ 2 / 2))) := by
    have h1 := (((hg_cont.div_const Ψ).pow 2).div_const 2).neg
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    simp only [u]
    field_simp [hεC, hΨ]
  have hterm3 : Tendsto (fun ε : ℝ => -(u (-ε) ^ 2 / 2 / ((ε : ℂ) ^ 2)))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-((P / Ψ) ^ 2 / 2))) := by
    have hcomp := hterm2.comp hneg_tend
    refine hcomp.congr fun ε => ?_
    simp only [Function.comp_apply, Complex.ofReal_neg, neg_sq]
  have hLHS_raw := (((hterm1.add hterm2).add hterm3).add hrem_pos).add hrem_neg
  have hlim_eq : -(2 * R' / Ψ) + -((P / Ψ) ^ 2 / 2) + -((P / Ψ) ^ 2 / 2) + 0 + 0 =
      -(2 * R' + P ^ 2 / Ψ) / Ψ := by
    field_simp [hΨ]
    ring
  rw [hlim_eq] at hLHS_raw
  have hLHS : Tendsto (fun ε : ℝ => (Φ_LHS ε + Φ_LHS (-ε)) / ((ε : ℂ) ^ 2))
      (𝓝[≠] (0 : ℝ)) (𝓝 (-(2 * R' + P ^ 2 / Ψ) / Ψ)) := by
    refine hLHS_raw.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hεC : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε
    simp only [Φ_LHS, rem, hu_eq]
    field_simp [hεC]
    ring
  have hmain : -(2 * R' + P ^ 2 / Ψ) / Ψ = H_Θ := tendsto_nhds_unique hLHS hRHS
  refine ⟨hmain, ?_⟩
  have hmul : Ψ * (-(2 * R' + P ^ 2 / Ψ) / Ψ) = Ψ * H_Θ := congrArg (fun z => Ψ * z) hmain
  have hcancel : Ψ * (-(2 * R' + P ^ 2 / Ψ) / Ψ) = -2 * R' - P ^ 2 / Ψ := by
    field_simp [hΨ]
    ring
  rw [hcancel] at hmul
  exact hmul

/-- **Identity 6 (`eps_sq_identity_extraction`):**
Exact `ε^2`-coefficient identity when `R` has derivative `W / 2` at `0` (as occurs for
`R ε = Fw(z + ε/2) q(z - ε/2) + Gw(z + ε/2) H(z - ε/2)` where `W` is the Wronskian sum):
`-(W + P^2 / Ψ) / Ψ = H_Θ` and `-W - P^2 / Ψ = Ψ * H_Θ`. -/
theorem eps_sq_identity_extraction {R A Φ_odd Φ_Θ : ℝ → ℂ} {P W Ψ H_Θ : ℂ}
    (hΨ : Ψ ≠ 0)
    (hR0 : R 0 = P) (hR' : HasDerivAt R (W / 2) 0)
    (hA0 : A 0 = 1) (hA' : HasDerivAt A 0 0)
    (heq : (fun ε : ℝ => Complex.log (1 - (ε : ℂ) * R ε / (Ψ * A ε))) =ᶠ[𝓝 (0 : ℝ)]
      (fun ε : ℝ => Φ_odd ε + Φ_Θ ε))
    (hodd : ∀ᶠ ε in 𝓝 (0 : ℝ), Φ_odd (-ε) = -Φ_odd ε)
    (hΦ_diff : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ Φ_Θ ε)
    (hΦ' : HasDerivAt Φ_Θ 0 0)
    (hΦ'' : HasDerivAt (deriv Φ_Θ) H_Θ 0) :
    -(W + P ^ 2 / Ψ) / Ψ = H_Θ ∧ -W - P ^ 2 / Ψ = Ψ * H_Θ := by
  have h := eps_sq_identity_extraction_general hΨ hR0 hR' hA0 hA' heq hodd hΦ_diff hΦ' hΦ''
  have h2 : 2 * (W / 2) = W := by ring
  simpa [h2] using h

/-- Direct Wronskian specialization of `eps_sq_identity_extraction` for
`R ε := Fw (ε / 2) * q (-ε / 2) + Gw (ε / 2) * H (-ε / 2)`. -/
theorem eps_sq_identity_extraction_of_wronskian {q H Fw Gw A Φ_odd Φ_Θ : ℝ → ℂ}
    {q' H' Fw' Gw' Ψ H_Θ : ℂ}
    (hΨ : Ψ ≠ 0)
    (hq' : HasDerivAt q q' 0) (hH' : HasDerivAt H H' 0)
    (hFw' : HasDerivAt Fw Fw' 0) (hGw' : HasDerivAt Gw Gw' 0)
    (hA0 : A 0 = 1) (hA' : HasDerivAt A 0 0)
    (heq : (fun ε : ℝ => Complex.log (1 - (ε : ℂ) *
        (Fw (ε / 2) * q (-ε / 2) + Gw (ε / 2) * H (-ε / 2)) / (Ψ * A ε))) =ᶠ[𝓝 (0 : ℝ)]
      (fun ε : ℝ => Φ_odd ε + Φ_Θ ε))
    (hodd : ∀ᶠ ε in 𝓝 (0 : ℝ), Φ_odd (-ε) = -Φ_odd ε)
    (hΦ_diff : ∀ᶠ ε in 𝓝 (0 : ℝ), DifferentiableAt ℝ Φ_Θ ε)
    (hΦ' : HasDerivAt Φ_Θ 0 0)
    (hΦ'' : HasDerivAt (deriv Φ_Θ) H_Θ 0) :
    let P : ℂ := q 0 * Fw 0 + H 0 * Gw 0
    let W : ℂ := (q 0 * Fw' - q' * Fw 0) + (H 0 * Gw' - H' * Gw 0)
    (-(W + P ^ 2 / Ψ) / Ψ = H_Θ) ∧ (-W - P ^ 2 / Ψ = Ψ * H_Θ) := by
  intro P W
  let R : ℝ → ℂ := fun ε => Fw (ε / 2) * q (-ε / 2) + Gw (ε / 2) * H (-ε / 2)
  have hR0 : R 0 = P := by simp [R, P]; ring
  have hhalf_pos : HasDerivAt (fun ε : ℝ => ε / 2) (1 / 2 : ℝ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).div_const (2 : ℝ)
  have hhalf_neg : HasDerivAt (fun ε : ℝ => -ε / 2) (-1 / 2 : ℝ) 0 := by
    simpa using (hasDerivAt_neg (0 : ℝ)).div_const (2 : ℝ)
  have hFw_c : HasDerivAt (fun ε : ℝ => Fw (ε / 2)) (((1 / 2 : ℝ) : ℂ) * Fw') 0 := by
    have h0 : HasDerivAt Fw Fw' ((0 : ℝ) / 2) := by simpa using hFw'
    have h := h0.scomp (0 : ℝ) hhalf_pos
    rw [Complex.real_smul] at h
    exact h
  have hq_c : HasDerivAt (fun ε : ℝ => q (-ε / 2)) (((-1 / 2 : ℝ) : ℂ) * q') 0 := by
    have h0 : HasDerivAt q q' (-(0 : ℝ) / 2) := by simpa using hq'
    have h := h0.scomp (0 : ℝ) hhalf_neg
    rw [Complex.real_smul] at h
    exact h
  have hGw_c : HasDerivAt (fun ε : ℝ => Gw (ε / 2)) (((1 / 2 : ℝ) : ℂ) * Gw') 0 := by
    have h0 : HasDerivAt Gw Gw' ((0 : ℝ) / 2) := by simpa using hGw'
    have h := h0.scomp (0 : ℝ) hhalf_pos
    rw [Complex.real_smul] at h
    exact h
  have hH_c : HasDerivAt (fun ε : ℝ => H (-ε / 2)) (((-1 / 2 : ℝ) : ℂ) * H') 0 := by
    have h0 : HasDerivAt H H' (-(0 : ℝ) / 2) := by simpa using hH'
    have h := h0.scomp (0 : ℝ) hhalf_neg
    rw [Complex.real_smul] at h
    exact h
  have hR' : HasDerivAt R (W / 2) 0 := by
    have hd := (hFw_c.mul hq_c).add (hGw_c.mul hH_c)
    convert hd using 1
    simp only [W, zero_div, neg_zero]
    push_cast
    ring
  exact eps_sq_identity_extraction hΨ hR0 hR' hA0 hA' heq hodd hΦ_diff hΦ' hΦ''

/-! ### 7: Boundary identity and nonnegativity of `Kw` -/

/-- Helper: pulling a real positive semidefinite Hessian quadratic form along `η_k * τ = -v_k`. -/
lemma quadForm_tau_sq_eq_real {g : ℕ} (M : Matrix (Fin g) (Fin g) ℝ)
    (η : Fin g → ℂ) (v : Fin g → ℝ) (τ : ℂ)
    (hη : ∀ k : Fin g, η k * τ = (-(v k) : ℂ)) :
    (∑ j : Fin g, ∑ k : Fin g, (M j k : ℂ) * η j * η k) * τ ^ 2 =
      ((∑ j : Fin g, ∑ k : Fin g, M j k * v j * v k : ℝ) : ℂ) := by
  rw [Finset.sum_mul]
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc
    (M j k : ℂ) * η j * η k * τ ^ 2
        = (M j k : ℂ) * (η j * τ) * (η k * τ) := by ring
    _ = (M j k : ℂ) * (-(v j : ℂ)) * (-(v k : ℂ)) := by rw [hη j, hη k]
    _ = (M j k : ℂ) * (v j : ℂ) * (v k : ℂ) := by ring

/-- A real positive semidefinite matrix has nonnegative real quadratic form. -/
lemma posSemidef_quadForm_nonneg {g : ℕ} {M : Matrix (Fin g) (Fin g) ℝ}
    (hM : M.PosSemidef) (v : Fin g → ℝ) :
    0 ≤ ∑ j : Fin g, ∑ k : Fin g, M j k * v j * v k := by
  have h := hM.re_dotProduct_nonneg v
  have heq : ∑ j : Fin g, ∑ k : Fin g, M j k * v j * v k = v ⬝ᵥ M.mulVec v := by
    simp only [dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  simpa [heq] using h

/-- **Identity 7 (`boundary_Kw_eq_and_nonneg`):**
Combining `boundary_Pw_tau_im_eq_zero`, `boundary_curvature_cancellation`, and
`Q_w = Ψ * Q_hess` (with `η_k * τ = -v_k ∈ ℝ`, `Q_hess ≥ 0`, `Ψ > 0`), we obtain
`Kw = ‖Pw‖^2 / Ψ + Ψ * Q_real ≥ 0`. -/
theorem boundary_Kw_eq_and_nonneg {g : ℕ}
    {q H q' H' Fw Gw Fw' Gw' τ : ℂ} {κ Ψ : ℝ}
    {M : Matrix (Fin g) (Fin g) ℝ} {η : Fin g → ℂ} {v : Fin g → ℝ}
    (hΨ : 0 < Ψ)
    (hτ : ‖τ‖ = 1)
    (hH : starRingEnd ℂ H = -Complex.I * q * τ)
    (hq : starRingEnd ℂ q = -Complex.I * H * τ)
    (hFw : starRingEnd ℂ Fw = Complex.I * Gw * τ)
    (hGw : starRingEnd ℂ Gw = Complex.I * Fw * τ)
    (hq' : starRingEnd ℂ (q' * τ) = -Complex.I * H' * τ ^ 2 + (κ : ℂ) * H * τ)
    (hFw' : starRingEnd ℂ (Fw' * τ) = Complex.I * Gw' * τ ^ 2 - (κ : ℂ) * Gw * τ)
    (hM : M.PosSemidef)
    (hη : ∀ k : Fin g, η k * τ = (-(v k) : ℂ))
    (hW : -((q * Fw' - q' * Fw) + (H * Gw' - H' * Gw)) - (q * Fw + H * Gw) ^ 2 / (Ψ : ℂ) =
      (Ψ : ℂ) * (∑ j : Fin g, ∑ k : Fin g, (M j k : ℂ) * η j * η k)) :
    let Pw : ℂ := q * Fw + H * Gw
    let Kw : ℝ := -2 * (((q * Fw' - q' * Fw) * τ ^ 2).re)
    let Q_real : ℝ := ∑ j : Fin g, ∑ k : Fin g, M j k * v j * v k
    Kw = ‖Pw‖ ^ 2 / Ψ + Ψ * Q_real ∧ 0 ≤ Kw := by
  intro Pw Kw Q_real
  have hPw_im : (Pw * τ).im = 0 := boundary_Pw_tau_im_eq_zero hτ hH hq hFw hGw
  have hPw_sq : (Pw * τ) ^ 2 = ((‖Pw‖ ^ 2 : ℝ) : ℂ) := by
    rw [sq_eq_norm_sq_of_im_eq_zero hPw_im, norm_mul, hτ, mul_one]
  have hcurv := (boundary_curvature_cancellation hτ hq hFw hq' hFw').2
  have hQ_eq : (∑ j : Fin g, ∑ k : Fin g, (M j k : ℂ) * η j * η k) * τ ^ 2 = (Q_real : ℂ) :=
    quadForm_tau_sq_eq_real M η v τ hη
  have hKwC : (Kw : ℂ) = ((‖Pw‖ ^ 2 / Ψ + Ψ * Q_real : ℝ) : ℂ) := by
    have hKw_cast : (Kw : ℂ) = (-2 * (((q * Fw' - q' * Fw) * τ ^ 2).re) : ℂ) := by
      simp only [Kw]; push_cast; rfl
    rw [hKw_cast, hcurv]
    have hW_tau := congrArg (fun z => z * τ ^ 2) hW
    have hW_rew : -((q * Fw' - q' * Fw) + (H * Gw' - H' * Gw)) * τ ^ 2 =
        (Pw * τ) ^ 2 / (Ψ : ℂ) +
          (Ψ : ℂ) * ((∑ j : Fin g, ∑ k : Fin g, (M j k : ℂ) * η j * η k) * τ ^ 2) := by
      have h1 : (-((q * Fw' - q' * Fw) + (H * Gw' - H' * Gw)) - Pw ^ 2 / (Ψ : ℂ)) * τ ^ 2 =
          -((q * Fw' - q' * Fw) + (H * Gw' - H' * Gw)) * τ ^ 2 - (Pw * τ) ^ 2 / (Ψ : ℂ) := by
        ring
      have h2 : (Ψ : ℂ) * (∑ j : Fin g, ∑ k : Fin g, (M j k : ℂ) * η j * η k) * τ ^ 2 =
          (Ψ : ℂ) * ((∑ j : Fin g, ∑ k : Fin g, (M j k : ℂ) * η j * η k) * τ ^ 2) := by
        ring
      rw [h1, h2] at hW_tau
      linear_combination hW_tau
    rw [hW_rew, hPw_sq, hQ_eq]
    push_cast
    ring
  have hKw_eq : Kw = ‖Pw‖ ^ 2 / Ψ + Ψ * Q_real := Complex.ofReal_injective hKwC
  have hQ_nn : 0 ≤ Q_real := posSemidef_quadForm_nonneg hM v
  refine ⟨hKw_eq, ?_⟩
  rw [hKw_eq]
  have h1 : 0 ≤ ‖Pw‖ ^ 2 / Ψ := div_nonneg (sq_nonneg _) hΨ.le
  have h2 : 0 ≤ Ψ * Q_real := mul_nonneg hΨ.le hQ_nn
  linarith

/-! ### 8: Exact genus-0 unit-disk verification (`n = 1`) -/

/-- **Identity 8 (`genus_zero_unit_disk_Kw`):**
Exact `n = 1` exterior unit-disk verification (`q = 1`, `H(z) = z⁻¹`, `L(z,w) = (z - w)⁻¹`,
`S(z,w) = (z * conj w - 1)⁻¹`, unit tangent `τ = i ζ`). For `‖w‖ > 1` and `‖ζ‖ = 1`:
`Q_w(ζ) = 0` and `K_w(ζ) = 4 * (‖w‖^2 - 1) * Im(w * conj ζ)^2 / (‖w‖^2 * ‖w - ζ‖^4) ≥ 0`. -/
theorem genus_zero_unit_disk_Kw {w ζ : ℂ} (hw : 1 < ‖w‖) (hζ : ‖ζ‖ = 1) :
    let q : ℂ → ℂ := fun _ => 1
    let H : ℂ → ℂ := fun z => z⁻¹
    let L : ℂ → ℂ → ℂ := fun z u => (z - u)⁻¹
    let S : ℂ → ℂ → ℂ := fun z u => (z * starRingEnd ℂ u - 1)⁻¹
    let Ψ : ℝ := ‖q w‖ ^ 2 - ‖H w‖ ^ 2
    let Fw : ℂ → ℂ := fun z => starRingEnd ℂ (q w) * L z w - H w * S z w
    let Gw : ℂ → ℂ := fun z => q w * S z w - starRingEnd ℂ (H w) * L z w
    let Pw : ℂ := q ζ * Fw ζ + H ζ * Gw ζ
    let W : ℂ := (q ζ * deriv Fw ζ - deriv q ζ * Fw ζ) +
      (H ζ * deriv Gw ζ - deriv H ζ * Gw ζ)
    let τ : ℂ := Complex.I * ζ
    let Qw : ℂ := -(W + Pw ^ 2 / (Ψ : ℂ)) * τ ^ 2
    let Kw : ℝ := -2 * (((q ζ * deriv Fw ζ - deriv q ζ * Fw ζ) * τ ^ 2).re)
    Qw = 0 ∧
    Kw = 4 * (‖w‖ ^ 2 - 1) * (w * starRingEnd ℂ ζ).im ^ 2 / (‖w‖ ^ 2 * ‖w - ζ‖ ^ 4) ∧
    0 ≤ Kw := by
  intro q H L S Ψ Fw Gw Pw W τ Qw Kw
  -- Basic nonvanishing facts
  have hw_pos : 0 < ‖w‖ := lt_trans zero_lt_one hw
  have hw_ne : w ≠ 0 := norm_ne_zero_iff.mp hw_pos.ne'
  have hcw_ne : starRingEnd ℂ w ≠ 0 := by simpa using hw_ne
  have hζ_ne : ζ ≠ 0 := by intro h; rw [h, norm_zero] at hζ; norm_num at hζ
  have hζw_ne : ζ - w ≠ 0 := by
    intro h
    have heq : ζ = w := sub_eq_zero.mp h
    rw [heq] at hζ
    linarith
  have hwζ_ne : w - ζ ≠ 0 := fun h => hζw_ne (by rw [sub_eq_zero.mp h, sub_self])
  have hden2_ne : ζ * starRingEnd ℂ w - 1 ≠ 0 := by
    intro h
    have h1 : ζ * starRingEnd ℂ w = 1 := sub_eq_zero.mp h
    have hn := congrArg norm h1
    simp only [norm_mul, hζ, one_mul, Complex.norm_conj, norm_one] at hn
    linarith
  have hw_sq_gt : 1 < ‖w‖ ^ 2 := by nlinarith
  have hΨ_eq : Ψ = (‖w‖ ^ 2 - 1) / ‖w‖ ^ 2 := by
    simp only [Ψ, q, H, norm_one, one_pow, norm_inv, inv_pow]
    field_simp [hw_pos.ne']
  have hΨ_pos : 0 < Ψ := by
    rw [hΨ_eq]
    exact div_pos (by linarith) (sq_pos_of_pos hw_pos)
  have hΨC_ne : (Ψ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΨ_pos.ne'
  have hΨC_eq : (Ψ : ℂ) = (w * starRingEnd ℂ w - 1) / (w * starRingEnd ℂ w) := by
    rw [hΨ_eq, mul_conj_eq_norm_sq]
    push_cast
    rfl
  -- Exact derivatives of q, H, Fw, Gw at ζ
  have hq'_val : deriv q ζ = 0 := by simp [q]
  have hH'_val : deriv H ζ = -(ζ ^ 2)⁻¹ := by
    have hd : HasDerivAt H (-(ζ ^ 2)⁻¹) ζ := hasDerivAt_inv hζ_ne
    exact hd.deriv
  have hL_deriv : HasDerivAt (fun z => L z w) (-((ζ - w) ^ 2)⁻¹) ζ := by
    have h1 : HasDerivAt (fun z => z - w) 1 ζ := (hasDerivAt_id ζ).sub_const w
    have h2 := h1.inv hζw_ne
    convert h2 using 1
    ring
  have hS_deriv : HasDerivAt (fun z => S z w)
      (-(starRingEnd ℂ w / (ζ * starRingEnd ℂ w - 1) ^ 2)) ζ := by
    have h1 : HasDerivAt (fun z => z * starRingEnd ℂ w - 1) (starRingEnd ℂ w) ζ := by
      simpa using ((hasDerivAt_id ζ).mul_const (starRingEnd ℂ w)).sub_const (1 : ℂ)
    have h2 := h1.inv hden2_ne
    convert h2 using 1
    ring
  have hFw_deriv : HasDerivAt Fw
      (-((ζ - w) ^ 2)⁻¹ - w⁻¹ * (-(starRingEnd ℂ w / (ζ * starRingEnd ℂ w - 1) ^ 2))) ζ := by
    have h3 := (hL_deriv.const_mul (starRingEnd ℂ (q w))).sub (hS_deriv.const_mul (H w))
    convert h3 using 1
    simp [q, H]
  have hGw_deriv : HasDerivAt Gw
      (-(starRingEnd ℂ w / (ζ * starRingEnd ℂ w - 1) ^ 2) -
        (starRingEnd ℂ w)⁻¹ * (-((ζ - w) ^ 2)⁻¹)) ζ := by
    have h3 := (hS_deriv.const_mul (q w)).sub (hL_deriv.const_mul (starRingEnd ℂ (H w)))
    convert h3 using 1
    simp [q, H, map_inv₀]
  have hFw'_val : deriv Fw ζ =
      -((ζ - w) ^ 2)⁻¹ + w⁻¹ * (starRingEnd ℂ w / (ζ * starRingEnd ℂ w - 1) ^ 2) := by
    rw [hFw_deriv.deriv]; ring
  have hGw'_val : deriv Gw ζ =
      -(starRingEnd ℂ w / (ζ * starRingEnd ℂ w - 1) ^ 2) +
        (starRingEnd ℂ w)⁻¹ * ((ζ - w) ^ 2)⁻¹ := by
    rw [hGw_deriv.deriv]; ring
  -- Verify W + Pw^2 / Ψ = 0 algebraically!
  have hW_plus : W + Pw ^ 2 / (Ψ : ℂ) = 0 := by
    have hFwζ : Fw ζ = (ζ - w)⁻¹ - w⁻¹ * (ζ * starRingEnd ℂ w - 1)⁻¹ := by
      simp [Fw, q, H, L, S]
    have hGwζ : Gw ζ = (ζ * starRingEnd ℂ w - 1)⁻¹ - (starRingEnd ℂ w)⁻¹ * (ζ - w)⁻¹ := by
      simp [Gw, q, H, L, S, map_inv₀]
    have hwcw_sub_ne : w * starRingEnd ℂ w - 1 ≠ 0 := by
      rw [mul_conj_eq_norm_sq]
      exact_mod_cast (show ‖w‖ ^ 2 - 1 ≠ 0 by linarith)
    simp only [W, Pw, q, H, hq'_val, hH'_val, hFw'_val, hGw'_val, hFwζ, hGwζ, hΨC_eq]
    field_simp [hw_ne, hcw_ne, hζ_ne, hζw_ne, hden2_ne, hwcw_sub_ne]
    ring
  have hQw : Qw = 0 := by simp [Qw, hW_plus]
  -- Boundary identities on the unit circle |ζ| = 1 with τ = i ζ and curvature κ = 1
  have hτ_norm : ‖τ‖ = 1 := by simp [τ, hζ]
  have hζ_conj : starRingEnd ℂ ζ = ζ⁻¹ := conj_eq_inv_of_norm_eq_one hζ
  have hq_adj : starRingEnd ℂ (q ζ) = -Complex.I * H ζ * τ := by
    simp only [q, H, τ, map_one]
    calc
      (1 : ℂ) = -(Complex.I * Complex.I) * (ζ⁻¹ * ζ) := by
        rw [Complex.I_mul_I, inv_mul_cancel₀ hζ_ne]; ring
      _ = -Complex.I * ζ⁻¹ * (Complex.I * ζ) := by ring
  have hH_adj : starRingEnd ℂ (H ζ) = -Complex.I * q ζ * τ := by
    simp only [q, H, τ, map_inv₀, hζ_conj, inv_inv]
    calc
      ζ = -(Complex.I * Complex.I) * ζ := by rw [Complex.I_mul_I]; ring
      _ = -Complex.I * 1 * (Complex.I * ζ) := by ring
  have hS_adj : starRingEnd ℂ (S ζ w) = Complex.I * L ζ w * τ := by
    simp only [S, L, τ, map_inv₀, map_sub, map_mul, map_one, hζ_conj,
      RingHomCompTriple.comp_apply, RingHom.id_apply]
    have h1 : ζ⁻¹ * w - 1 = (w - ζ) / ζ := by field_simp [hζ_ne]
    rw [h1]
    field_simp [hζ_ne, hζw_ne, hwζ_ne]
    rw [Complex.I_sq]
    ring
  have hL_adj : starRingEnd ℂ (L ζ w) = Complex.I * S ζ w * τ := by
    simp only [S, L, τ, map_inv₀, map_sub, hζ_conj]
    have h1 : ζ⁻¹ - starRingEnd ℂ w = (1 - ζ * starRingEnd ℂ w) / ζ := by field_simp [hζ_ne]
    have hden_neg : 1 - ζ * starRingEnd ℂ w ≠ 0 := fun h =>
      hden2_ne (by linear_combination -h)
    rw [h1]
    field_simp [hζ_ne, hden2_ne, hden_neg]
    rw [Complex.I_sq]
    ring
  obtain ⟨hFw_adj, hGw_adj⟩ := boundary_Fw_Gw_adj (qw := q w) (Hw := H w) hS_adj hL_adj
  have hq'_adj : starRingEnd ℂ (deriv q ζ * τ) =
      -Complex.I * deriv H ζ * τ ^ 2 + ((1 : ℝ) : ℂ) * H ζ * τ := by
    simp only [hq'_val, zero_mul, map_zero, hH'_val, H, τ, Complex.ofReal_one, one_mul]
    field_simp [hζ_ne]
    rw [Complex.I_sq]
    ring
  have hFw'_adj : starRingEnd ℂ (deriv Fw ζ * τ) =
      Complex.I * deriv Gw ζ * τ ^ 2 - ((1 : ℝ) : ℂ) * Gw ζ * τ := by
    have hGwζ : Gw ζ = (ζ * starRingEnd ℂ w - 1)⁻¹ - (starRingEnd ℂ w)⁻¹ * (ζ - w)⁻¹ := by
      simp [Gw, q, H, L, S, map_inv₀]
    rw [hFw'_val, hGw'_val, hGwζ]
    simp only [τ, map_mul, map_add, map_neg, map_inv₀, map_pow, map_sub, map_div₀, map_one,
      Complex.conj_I, hζ_conj, RingHomCompTriple.comp_apply, RingHom.id_apply,
      Complex.ofReal_one, one_mul]
    have h1 : ζ⁻¹ - starRingEnd ℂ w = -(ζ * starRingEnd ℂ w - 1) / ζ := by field_simp [hζ_ne]; ring
    have h2 : ζ⁻¹ * w - 1 = -(ζ - w) / ζ := by field_simp [hζ_ne]; ring
    rw [h1, h2]
    field_simp [hw_ne, hcw_ne, hζ_ne, hζw_ne, hden2_ne]
    rw [Complex.I_sq]
    ring
  -- Apply boundary_Kw_eq_and_nonneg (with g = 0, M = 0!)
  have hW_form : -W - Pw ^ 2 / (Ψ : ℂ) =
      (Ψ : ℂ) * (∑ j : Fin 0, ∑ k : Fin 0, ((0 : Matrix (Fin 0) (Fin 0) ℝ) j k : ℂ) *
        (0 : Fin 0 → ℂ) j * (0 : Fin 0 → ℂ) k) := by
    simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero]
    linear_combination -hW_plus
  obtain ⟨hKw_eq, hKw_nn⟩ := boundary_Kw_eq_and_nonneg (g := 0) (M := 0) (η := 0) (v := 0)
    hΨ_pos hτ_norm hH_adj hq_adj hFw_adj hGw_adj hq'_adj hFw'_adj
    Matrix.PosSemidef.zero (fun k => Fin.elim0 k) hW_form
  simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, add_zero] at hKw_eq
  change Kw = ‖Pw‖ ^ 2 / Ψ at hKw_eq
  change 0 ≤ Kw at hKw_nn
  -- Compute ‖Pw‖^2 / Ψ explicitly
  have hPw_formula : Pw =
      ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) * (-2 * Complex.I * ((w * starRingEnd ℂ ζ).im : ℂ)) /
        (ζ * ((‖w‖ ^ 2 : ℝ) : ℂ) * (-(w - ζ) * starRingEnd ℂ (w - ζ))) := by
    have hFwζ : Fw ζ = (ζ - w)⁻¹ - w⁻¹ * (ζ * starRingEnd ℂ w - 1)⁻¹ := by
      simp [Fw, q, H, L, S]
    have hGwζ : Gw ζ = (ζ * starRingEnd ℂ w - 1)⁻¹ - (starRingEnd ℂ w)⁻¹ * (ζ - w)⁻¹ := by
      simp [Gw, q, H, L, S, map_inv₀]
    have him_eq : (-2 * Complex.I * ((w * starRingEnd ℂ ζ).im : ℂ)) =
        ζ * starRingEnd ℂ w - w * starRingEnd ℂ ζ := by
      have hc := Complex.sub_conj (w * starRingEnd ℂ ζ)
      simp only [map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at hc
      push_cast at hc
      linear_combination hc
    have hwcw : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := (mul_conj_eq_norm_sq w).symm
    have hwcw_sub : ((‖w‖ ^ 2 - 1 : ℝ) : ℂ) = w * starRingEnd ℂ w - 1 := by
      rw [Complex.ofReal_sub, hwcw, Complex.ofReal_one]
    have hneg_den_ne : -(w - ζ) * starRingEnd ℂ (w - ζ) ≠ 0 := by
      rw [neg_mul, mul_conj_eq_norm_sq]
      exact neg_ne_zero.mpr (Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hwζ_ne)))
    rw [him_eq, hwcw_sub, hwcw]
    simp only [Pw, q, H, hFwζ, hGwζ, hζ_conj]
    field_simp [hw_ne, hcw_ne, hζ_ne, hζw_ne, hden2_ne, hneg_den_ne]
    have hconj_sub : starRingEnd ℂ (w - ζ) = starRingEnd ℂ w - ζ⁻¹ := by
      simp [map_sub, hζ_conj]
    rw [hconj_sub]
    field_simp [hζ_ne]
    ring
  have hPw_norm : ‖Pw‖ ^ 2 =
      4 * (‖w‖ ^ 2 - 1) ^ 2 * (w * starRingEnd ℂ ζ).im ^ 2 / (‖w‖ ^ 4 * ‖w - ζ‖ ^ 4) := by
    rw [hPw_formula]
    have hneg_conj : -(w - ζ) * starRingEnd ℂ (w - ζ) = -(((‖w - ζ‖ ^ 2 : ℝ) : ℂ)) := by
      rw [neg_mul, mul_conj_eq_norm_sq]
    rw [hneg_conj]
    simp only [norm_div, norm_mul, norm_neg, Complex.norm_real, Complex.norm_ofNat, Complex.norm_I,
      mul_one, hζ, one_mul,
      Real.norm_of_nonneg (by linarith : 0 ≤ ‖w‖ ^ 2 - 1),
      Real.norm_of_nonneg (sq_nonneg ‖w‖),
      Real.norm_of_nonneg (sq_nonneg ‖w - ζ‖),
      Real.norm_eq_abs]
    rw [div_pow, mul_pow, mul_pow, sq_abs]
    ring
  have hKw_formula : Kw =
      4 * (‖w‖ ^ 2 - 1) * (w * starRingEnd ℂ ζ).im ^ 2 / (‖w‖ ^ 2 * ‖w - ζ‖ ^ 4) := by
    rw [hKw_eq, hPw_norm, hΨ_eq]
    have hsub_ne : ‖w‖ ^ 2 - 1 ≠ 0 := by linarith
    have hwζ_pos : 0 < ‖w - ζ‖ := norm_pos_iff.mpr hwζ_ne
    field_simp [hw_pos.ne', hsub_ne, hwζ_pos.ne']
  exact ⟨hQw, hKw_formula, hKw_nn⟩

/-! ### 9: Hadamard capacity pointwise boundary identities (Lemma 6.1) -/

/-- **Identity 9a:** Pointwise boundary algebraic identity `f' * q^2 * τ^2 = ‖q‖^2 * ‖f'‖`. -/
theorem hadamard_cap_boundary_algebra {f f' q τ : ℂ}
    (hτ : ‖τ‖ = 1) (hf : ‖f‖ = 1)
    (hfq : starRingEnd ℂ (f * q) = -Complex.I * q * τ)
    (hf' : (f' / f) * (-Complex.I * τ) = -(‖f'‖ : ℂ)) :
    f' * q ^ 2 * τ ^ 2 = ((‖q‖ ^ 2 * ‖f'‖ : ℝ) : ℂ) := by
  have _ := hτ
  have hf_ne : f ≠ 0 := by intro h; rw [h, norm_zero] at hf; norm_num at hf
  have hff : f * starRingEnd ℂ f = 1 := mul_conj_eq_one_of_norm_eq_one hf
  have hqq : q * starRingEnd ℂ q = ((‖q‖ ^ 2 : ℝ) : ℂ) := mul_conj_eq_norm_sq q
  have hfq_mul : ((‖q‖ ^ 2 : ℝ) : ℂ) = -Complex.I * f * q ^ 2 * τ := by
    have h := congrArg (fun z => f * q * z) hfq
    rw [map_mul] at h
    have hlhs : f * q * (starRingEnd ℂ f * starRingEnd ℂ q) =
        (f * starRingEnd ℂ f) * (q * starRingEnd ℂ q) := by ring
    rw [hlhs, hff, one_mul, hqq] at h
    calc
      ((‖q‖ ^ 2 : ℝ) : ℂ) = f * q * (-Complex.I * q * τ) := h
      _ = -Complex.I * f * q ^ 2 * τ := by ring
  have hfq2τ : f * q ^ 2 * τ = Complex.I * ((‖q‖ ^ 2 : ℝ) : ℂ) := by
    calc
      f * q ^ 2 * τ = Complex.I * (-Complex.I * f * q ^ 2 * τ) := by
        calc
          f * q ^ 2 * τ = -(Complex.I * Complex.I) * (f * q ^ 2 * τ) := by
            rw [Complex.I_mul_I]; ring
          _ = Complex.I * (-Complex.I * f * q ^ 2 * τ) := by ring
      _ = Complex.I * ((‖q‖ ^ 2 : ℝ) : ℂ) := by rw [← hfq_mul]
  calc
    f' * q ^ 2 * τ ^ 2 = (f' / f) * (f * q ^ 2 * τ) * τ := by field_simp [hf_ne]
    _ = (f' / f) * (Complex.I * ((‖q‖ ^ 2 : ℝ) : ℂ)) * τ := by rw [hfq2τ]
    _ = -(((f' / f) * (-Complex.I * τ)) * ((‖q‖ ^ 2 : ℝ) : ℂ)) := by ring
    _ = -((-(‖f'‖ : ℂ)) * ((‖q‖ ^ 2 : ℝ) : ℂ)) := by rw [hf']
    _ = ((‖q‖ ^ 2 * ‖f'‖ : ℝ) : ℂ) := by push_cast; ring

/-- **Identity 9b:** Real 1D radial derivative identity at the boundary (`‖f_t 0‖ = 1`). -/
theorem hadamard_cap_radial_deriv {q_t f_t : ℝ → ℂ} {f' : ℂ}
    (hq_cont : ContinuousAt q_t 0)
    (hf0 : ‖f_t 0‖ = 1)
    (hf_diff : DifferentiableAt ℝ (fun t : ℝ => ‖f_t t‖) 0)
    (hf_deriv : deriv (fun t : ℝ => ‖f_t t‖) 0 = -‖f'‖) :
    deriv (fun t : ℝ => ‖q_t t‖ ^ 2 * (1 - ‖f_t t‖ ^ 2)) 0 = 2 * ‖q_t 0‖ ^ 2 * ‖f'‖ := by
  have hfn : HasDerivAt (fun t : ℝ => ‖f_t t‖) (-‖f'‖) 0 := by
    rw [← hf_deriv]
    exact hf_diff.hasDerivAt
  have h1sub : HasDerivAt (fun t : ℝ => 1 - ‖f_t t‖ ^ 2) (2 * ‖f'‖) 0 := by
    have hsq := hfn.pow 2
    have hsub := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hsq
    convert hsub using 1
    rw [hf0]
    ring
  have h1sub0 : (1 - ‖f_t 0‖ ^ 2 : ℝ) = 0 := by rw [hf0]; norm_num
  have hq_sq_cont : ContinuousAt (fun t : ℝ => ‖q_t t‖ ^ 2) 0 :=
    (hq_cont.norm).pow 2
  have hprod : HasDerivAt (fun t : ℝ => ‖q_t t‖ ^ 2 * (1 - ‖f_t t‖ ^ 2))
      (2 * ‖q_t 0‖ ^ 2 * ‖f'‖) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hslope1 := hasDerivAt_iff_tendsto_slope.mp h1sub
    have hmul := (hq_sq_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hslope1
    have hval : ‖q_t 0‖ ^ 2 * (2 * ‖f'‖) = 2 * ‖q_t 0‖ ^ 2 * ‖f'‖ := by ring
    rw [hval] at hmul
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [slope_def_field, h1sub0, mul_zero, sub_zero]
    ring
  exact hprod.deriv

/-- **Identity 9 (`hadamard_cap_pointwise_identity`):**
Combined Lemma 6.1 pointwise boundary identities. -/
theorem hadamard_cap_pointwise_identity {f f' q τ : ℂ} {q_t f_t : ℝ → ℂ}
    (hτ : ‖τ‖ = 1) (hf : ‖f‖ = 1)
    (hfq : starRingEnd ℂ (f * q) = -Complex.I * q * τ)
    (hf' : (f' / f) * (-Complex.I * τ) = -(‖f'‖ : ℂ))
    (hq_cont : ContinuousAt q_t 0)
    (hf0 : ‖f_t 0‖ = 1)
    (hf_diff : DifferentiableAt ℝ (fun t : ℝ => ‖f_t t‖) 0)
    (hf_deriv : deriv (fun t : ℝ => ‖f_t t‖) 0 = -‖f'‖) :
    f' * q ^ 2 * τ ^ 2 = ((‖q‖ ^ 2 * ‖f'‖ : ℝ) : ℂ) ∧
    deriv (fun t : ℝ => ‖q_t t‖ ^ 2 * (1 - ‖f_t t‖ ^ 2)) 0 = 2 * ‖q_t 0‖ ^ 2 * ‖f'‖ :=
  ⟨hadamard_cap_boundary_algebra hτ hf hfq hf',
   hadamard_cap_radial_deriv hq_cont hf0 hf_diff hf_deriv⟩

end AnalyticCapacitySubadditivity
