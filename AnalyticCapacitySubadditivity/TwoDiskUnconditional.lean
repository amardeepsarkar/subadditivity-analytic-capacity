import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.DiskOperator
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Unconditional Multi-Disk Perimeter Subadditivity, Strict Quantitative Two-Disk Subadditivity,
# and Elementary Weighted Exponential Hardy Inequality (§7.1)

This module proves 100% unconditionally from Mathlib4 (independent of `ClassicalInterface`,
with complete machine-checked proofs and no extra hypotheses):

1. **Multi-Hole Cauchy Theorem & Elementary Perimeter Subadditivity**:
   - `multiHole_cauchy_tendsto_infty`: For any pairwise disjoint finite collection of disks,
     `f'(∞) = ∑_{j ∈ A} (2πi)⁻¹ ∮_{C(z_j, R_j)} f(ζ) dζ`.
   - `analyticCapacity_union_disks_le_sum_radii`: `γ(⋃_{j ∈ A} D_j) ≤ ∑_{j ∈ A} r_j`.

2. **Unconditional Strict Quantitative Two-Disk Subadditivity**:
   - `analyticCapacity_le_garabedian_energy_two_disks`: Exact Garabedian Cauchy energy upper bound
     for the 1-pole test function `Q(z) = 1 + α₁ / (z - z₁) + α₂ / (z - z₂)`.
   - `analyticCapacity_le_garabedian_algebraic_two_disks`: Exact closed-form Parseval evaluation.
   - `two_disk_quantitative_subadditivity_unconditional`: Explicit strictly positive deficit.
   - `two_disk_strict_subadditivity_unconditional`: `γ(D₁ ∪ D₂) < γ(D₁) + γ(D₂)`.

3. **Elementary Weighted Exponential Hardy Inequality & Two-Disk Annulus Proof (Theorem 7.1)**:
   - `hardyPoly_ge_sub_one`: `P_k(y) ≥ y - 1 > 0` for all `k ≥ 1` and `y > 1`.
   - `weighted_exponential_hardy_ineq`: Telescoping weighted exponential Hardy inequality.
   - `theorem_7_1_two_disk_elem`: Exact Mobius-annulus Parseval proof of `∂γ/∂d > 0` and
     `∂γ/∂r_j < 1` for all unequal disjoint two-disk configurations.
-/

open Complex Metric Set Filter Topology MeasureTheory
open scoped Real BigOperators

namespace AnalyticCapacitySubadditivity

noncomputable section

/-!
## Section 1: Multi-Hole Cauchy Theorem and Elementary Perimeter Subadditivity
-/

/-- Cauchy integral formula on a closed annulus `closedBall c R₂ \ ball c R₁`:
for any interior point `w ∈ ball c R₂ \ closedBall c R₁`,
`f w = (2πi)⁻¹ ∮_{C(c, R₂)} (ζ - w)⁻¹ f(ζ) dζ - (2πi)⁻¹ ∮_{C(c, R₁)} (ζ - w)⁻¹ f(ζ) dζ`. -/
theorem cauchyIntegral_annulus {c w : ℂ} {R₁ R₂ : ℝ} {f : ℂ → ℂ}
    (hR₁ : 0 < R₁) (hR₁R₂ : R₁ ≤ R₂) (hw : w ∈ ball c R₂ \ closedBall c R₁)
    (hc : ContinuousOn f (closedBall c R₂ \ ball c R₁))
    (hd : ∀ x ∈ ball c R₂ \ closedBall c R₁, DifferentiableAt ℂ f x) :
    f w = (2 * ↑π * I)⁻¹ • (∮ ζ in C(c, R₂), (ζ - w)⁻¹ • f ζ) -
          (2 * ↑π * I)⁻¹ • (∮ ζ in C(c, R₁), (ζ - w)⁻¹ • f ζ) := by
  have hR₂ : 0 < R₂ := lt_of_lt_of_le hR₁ hR₁R₂
  set F : ℂ → ℂ := dslope f w
  have hopen_ann : IsOpen (ball c R₂ \ closedBall c R₁) :=
    isOpen_ball.sdiff isClosed_closedBall
  have hsub_ann : ball c R₂ \ closedBall c R₁ ⊆ closedBall c R₂ \ ball c R₁ :=
    sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall
  have hnhds : closedBall c R₂ \ ball c R₁ ∈ 𝓝 w :=
    Filter.mem_of_superset (hopen_ann.mem_nhds hw) hsub_ann
  have hcF : ContinuousOn F (closedBall c R₂ \ ball c R₁) :=
    (continuousOn_dslope hnhds).2 ⟨hc, hd w hw⟩
  have hdF : ∀ z ∈ (ball c R₂ \ closedBall c R₁) \ {w}, DifferentiableAt ℂ F z := fun z hz =>
    (differentiableAt_dslope_of_ne hz.2).2 (hd z hz.1)
  have hEqF : (∮ ζ in C(c, R₂), F ζ) = ∮ ζ in C(c, R₁), F ζ :=
    Complex.circleIntegral_eq_of_differentiable_on_annulus_off_countable
      hR₁ hR₁R₂ (countable_singleton w) hcF hdF
  have hsp₂_sub : sphere c R₂ ⊆ closedBall c R₂ \ ball c R₁ := fun ζ hζ =>
    ⟨sphere_subset_closedBall hζ, fun hlt => by
      have h1 : dist ζ c = R₂ := hζ
      have h2 : dist ζ c < R₁ := hlt
      linarith⟩
  have hsp₁_sub : sphere c R₁ ⊆ closedBall c R₂ \ ball c R₁ := fun ζ hζ =>
    ⟨closedBall_subset_closedBall hR₁R₂ (sphere_subset_closedBall hζ), fun hlt => by
      have h1 : dist ζ c = R₁ := hζ
      have h2 : dist ζ c < R₁ := hlt
      linarith⟩
  have hne₂ : ∀ ζ ∈ sphere c R₂, ζ ≠ w := fun ζ hζ heq => by
    have h1 : dist w c < R₂ := hw.1
    have h2 : dist ζ c = R₂ := hζ
    rw [heq] at h2
    linarith
  have hne₁ : ∀ ζ ∈ sphere c R₁, ζ ≠ w := fun ζ hζ heq => by
    have h1 : ¬ dist w c ≤ R₁ := hw.2
    have h2 : dist ζ c = R₁ := hζ
    rw [heq] at h2
    exact h1 h2.le
  have hFeq₂ : EqOn F (fun ζ => (ζ - w)⁻¹ • f ζ - (ζ - w)⁻¹ • f w) (sphere c R₂) := fun ζ hζ => by
    calc
      F ζ = (ζ - w)⁻¹ • (f ζ - f w) := Function.update_of_ne (hne₂ ζ hζ) _ _
      _ = (ζ - w)⁻¹ • f ζ - (ζ - w)⁻¹ • f w := smul_sub _ _ _
  have hFeq₁ : EqOn F (fun ζ => (ζ - w)⁻¹ • f ζ - (ζ - w)⁻¹ • f w) (sphere c R₁) := fun ζ hζ => by
    calc
      F ζ = (ζ - w)⁻¹ • (f ζ - f w) := Function.update_of_ne (hne₁ ζ hζ) _ _
      _ = (ζ - w)⁻¹ • f ζ - (ζ - w)⁻¹ • f w := smul_sub _ _ _
  have hc_inv₂ : ContinuousOn (fun ζ => (ζ - w)⁻¹) (sphere c R₂) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.2 (hne₂ ζ hζ)
  have hc_inv₁ : ContinuousOn (fun ζ => (ζ - w)⁻¹) (sphere c R₁) :=
    (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ => sub_ne_zero.2 (hne₁ ζ hζ)
  have hint₂_a : CircleIntegrable (fun ζ => (ζ - w)⁻¹ • f ζ) c R₂ :=
    (hc_inv₂.smul (hc.mono hsp₂_sub)).circleIntegrable hR₂.le
  have hint₂_b : CircleIntegrable (fun ζ => (ζ - w)⁻¹ • f w) c R₂ :=
    (hc_inv₂.smul continuousOn_const).circleIntegrable hR₂.le
  have hI₂ : (∮ ζ in C(c, R₂), F ζ) =
      (∮ ζ in C(c, R₂), (ζ - w)⁻¹ • f ζ) - (2 * ↑π * I : ℂ) • f w := by
    rw [circleIntegral.integral_congr hR₂.le hFeq₂,
      circleIntegral.integral_sub hint₂_a hint₂_b,
      circleIntegral.integral_smul_const,
      circleIntegral.integral_sub_inv_of_mem_ball hw.1]
  have hzero₁ : (∮ ζ in C(c, R₁), (ζ - w)⁻¹) = 0 := by
    have hc_cb : ContinuousOn (fun ζ => (ζ - w)⁻¹) (closedBall c R₁) :=
      (continuousOn_id.sub continuousOn_const).inv₀ fun ζ hζ heq => by
        dsimp at heq
        exact hw.2 (sub_eq_zero.1 heq ▸ hζ)
    have hd_b : ∀ ζ ∈ ball c R₁ \ (∅ : Set ℂ), DifferentiableAt ℂ (fun ζ => (ζ - w)⁻¹) ζ := by
      intro ζ hζ
      have hne : ζ - w ≠ 0 := sub_ne_zero.2 fun heq =>
        hw.2 (heq ▸ ball_subset_closedBall hζ.1)
      exact (differentiableAt_id.sub (differentiableAt_const w)).inv hne
    exact Complex.circleIntegral_eq_zero_of_differentiable_on_off_countable
      hR₁.le countable_empty hc_cb hd_b
  have hint₁_a : CircleIntegrable (fun ζ => (ζ - w)⁻¹ • f ζ) c R₁ :=
    (hc_inv₁.smul (hc.mono hsp₁_sub)).circleIntegrable hR₁.le
  have hint₁_b : CircleIntegrable (fun ζ => (ζ - w)⁻¹ • f w) c R₁ :=
    (hc_inv₁.smul continuousOn_const).circleIntegrable hR₁.le
  have hI₁ : (∮ ζ in C(c, R₁), F ζ) = ∮ ζ in C(c, R₁), (ζ - w)⁻¹ • f ζ := by
    rw [circleIntegral.integral_congr hR₁.le hFeq₁,
      circleIntegral.integral_sub hint₁_a hint₁_b,
      circleIntegral.integral_smul_const, hzero₁, zero_smul, sub_zero]
  rw [hI₂, hI₁] at hEqF
  have hmul : (2 * ↑π * I : ℂ) • f w =
      (∮ ζ in C(c, R₂), (ζ - w)⁻¹ • f ζ) - (∮ ζ in C(c, R₁), (ζ - w)⁻¹ • f ζ) :=
    eq_sub_of_add_eq' (by linear_combination -hEqF)
  have h2piI : (2 * ↑π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  calc
    f w = (2 * ↑π * I : ℂ)⁻¹ • ((2 * ↑π * I : ℂ) • f w) := by
          rw [smul_smul, inv_mul_cancel₀ h2piI, one_smul]
    _ = (2 * ↑π * I : ℂ)⁻¹ •
          ((∮ ζ in C(c, R₂), (ζ - w)⁻¹ • f ζ) - (∮ ζ in C(c, R₁), (ζ - w)⁻¹ • f ζ)) := by
          rw [hmul]
    _ = (2 * ↑π * I)⁻¹ • (∮ ζ in C(c, R₂), (ζ - w)⁻¹ • f ζ) -
        (2 * ↑π * I)⁻¹ • (∮ ζ in C(c, R₁), (ζ - w)⁻¹ • f ζ) := smul_sub _ _ _

/-- Asymptotic behavior at `∞` of the Cauchy transform of a continuous function on `sphere c R`:
`w * (-(2πi)⁻¹ ∮_{C(c, R)} (ζ - w)⁻¹ f(ζ) dζ) → (2πi)⁻¹ ∮_{C(c, R)} f(ζ) dζ` as `w → ∞`. -/
theorem tendsto_mul_cauchyTransform_cocompact {c : ℂ} {R : ℝ} {f : ℂ → ℂ}
    (hR : 0 < R) (hf : ContinuousOn f (sphere c R)) :
    Tendsto (fun w : ℂ => w * (-((2 * ↑π * I)⁻¹ • ∮ ζ in C(c, R), (ζ - w)⁻¹ • f ζ)))
      (cocompact ℂ) (𝓝 ((2 * ↑π * I)⁻¹ • ∮ ζ in C(c, R), f ζ)) := by
  obtain ⟨M₀, hM₀⟩ := (isCompact_sphere c R).exists_bound_of_continuousOn hf
  set M : ℝ := max M₀ 0
  have hM_nonneg : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ ζ ∈ sphere c R, ‖f ζ‖ ≤ M := fun ζ hζ => le_trans (hM₀ ζ hζ) (le_max_left M₀ 0)
  rw [Metric.tendsto_nhds]
  intro ε hε
  set K₀ : ℝ := ‖c‖ + R
  have hK₀_pos : 0 < K₀ := by positivity
  set B : ℝ := max (2 * K₀ + 1) (2 * R * K₀ * M / (ε / 2) + 1)
  filter_upwards [eventually_norm_ge_cocompact B] with w hw
  have hw_ge₁ : 2 * K₀ + 1 ≤ ‖w‖ := le_trans (le_max_left _ _) hw
  have hw_ge₂ : 2 * R * K₀ * M / (ε / 2) + 1 ≤ ‖w‖ := le_trans (le_max_right _ _) hw
  have hw_pos : 0 < ‖w‖ := by linarith
  have hsp_ne : ∀ ζ ∈ sphere c R, w - ζ ≠ 0 := fun ζ hζ heq => by
    have hζ_le : ‖ζ‖ ≤ K₀ := by
      have h1 : ‖ζ - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hζ
      calc
        ‖ζ‖ = ‖(ζ - c) + c‖ := by ring_nf
        _ ≤ ‖ζ - c‖ + ‖c‖ := norm_add_le _ _
        _ = K₀ := by linarith
    have : ‖w‖ = ‖ζ‖ := by rw [sub_eq_zero.1 heq]
    linarith
  have hcont_sub : ContinuousOn (fun ζ : ℂ => w * (-((ζ - w)⁻¹ • f ζ))) (sphere c R) := by
    refine continuousOn_const.mul (ContinuousOn.neg ?_)
    refine ((continuousOn_id.sub continuousOn_const).inv₀ ?_).smul hf
    intro ζ hζ h0
    dsimp at h0
    exact hsp_ne ζ hζ (by linear_combination -h0)
  have hint1 : CircleIntegrable (fun ζ : ℂ => w * (-((ζ - w)⁻¹ • f ζ))) c R :=
    hcont_sub.circleIntegrable hR.le
  have hint2 : CircleIntegrable f c R := hf.circleIntegrable hR.le
  have hrew : w * (-((2 * ↑π * I)⁻¹ • ∮ ζ in C(c, R), (ζ - w)⁻¹ • f ζ)) -
      (2 * ↑π * I)⁻¹ • ∮ ζ in C(c, R), f ζ =
      (2 * ↑π * I)⁻¹ • ∮ ζ in C(c, R), (w * (-((ζ - w)⁻¹ • f ζ)) - f ζ) := by
    rw [circleIntegral.integral_sub hint1 hint2, smul_sub]
    congr 1
    have hpull : (∮ ζ in C(c, R), w * (-((ζ - w)⁻¹ • f ζ))) =
        w * -(∮ ζ in C(c, R), (ζ - w)⁻¹ • f ζ) := by
      have h1 : (fun ζ : ℂ => w * (-((ζ - w)⁻¹ • f ζ))) =
          fun ζ : ℂ => (-w) * ((ζ - w)⁻¹ • f ζ) := by
        funext ζ; simp [smul_eq_mul]
      rw [h1, circleIntegral.integral_const_mul]
      ring
    rw [hpull, smul_eq_mul, smul_eq_mul]
    ring
  rw [dist_eq_norm, hrew]
  have hbd : ∀ ζ ∈ sphere c R,
      ‖w * (-((ζ - w)⁻¹ • f ζ)) - f ζ‖ ≤ (K₀ * M) / (‖w‖ / 2) := by
    intro ζ hζ
    have hne : w - ζ ≠ 0 := hsp_ne ζ hζ
    have hζ_le : ‖ζ‖ ≤ K₀ := by
      have h1 : ‖ζ - c‖ = R := by simpa [mem_sphere, dist_eq_norm] using hζ
      calc
        ‖ζ‖ = ‖(ζ - c) + c‖ := by ring_nf
        _ ≤ ‖ζ - c‖ + ‖c‖ := norm_add_le _ _
        _ = K₀ := by linarith
    have hdiff_ge : ‖w‖ / 2 ≤ ‖w - ζ‖ := by
      have htri : ‖w‖ - ‖ζ‖ ≤ ‖w - ζ‖ := norm_sub_norm_le w ζ
      linarith
    have halg : w * (-((ζ - w)⁻¹ • f ζ)) - f ζ = (ζ / (w - ζ)) * f ζ := by
      simp only [smul_eq_mul]
      have hneg : ζ - w = -(w - ζ) := by ring
      rw [hneg, inv_neg]
      field_simp [hne]
      ring
    rw [halg, norm_mul, norm_div]
    calc
      ‖ζ‖ / ‖w - ζ‖ * ‖f ζ‖ = (‖ζ‖ * ‖f ζ‖) / ‖w - ζ‖ := by ring
      _ ≤ (K₀ * M) / (‖w‖ / 2) := by
        refine div_le_div₀ (by positivity)
          (mul_le_mul hζ_le (hM ζ hζ) (norm_nonneg _) hK₀_pos.le)
          (by positivity) hdiff_ge
  have hle := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR.le hbd
  have hlt : R * ((K₀ * M) / (‖w‖ / 2)) < ε := by
    have h1 : R * ((K₀ * M) / (‖w‖ / 2)) = (2 * R * K₀ * M) / ‖w‖ := by ring
    rw [h1, div_lt_iff₀ hw_pos]
    have h2 : 2 * R * K₀ * M / (ε / 2) < ‖w‖ := by linarith
    have h3 : 2 * R * K₀ * M < ‖w‖ * (ε / 2) := (div_lt_iff₀ (half_pos hε)).1 h2
    linarith [mul_pos (half_pos hε) hw_pos]
  exact lt_of_le_of_lt hle hlt

private lemma diff_neg_smul {F : ℂ → ℂ} {w a : ℂ} (h : DifferentiableAt ℂ F w) :
    DifferentiableAt ℂ (fun u => -(a • F u)) w :=
  (h.fun_const_smul a).fun_neg

private lemma diff_smul {F : ℂ → ℂ} {w a : ℂ} (h : DifferentiableAt ℂ F w) :
    DifferentiableAt ℂ (fun u => a • F u) w :=
  h.fun_const_smul a

/-- **Multi-Hole Cauchy's Theorem at Infinity**:
For any finite pairwise disjoint family of disks `closedBall (z j) (r j)` (`j ∈ A`) with
strictly separated surrounding circles `C(z j, R j)` (`r j < R j`, `R i + R j < dist (z i) (z j)`),
and any function `f` holomorphic on `Kᶜ` (`K ⊆ ⋃_{j ∈ A} closedBall (z j) (r j)`) with
`w * f w → c` at `∞`:
`c = ∑ j ∈ A, (2πi)⁻¹ ∮_{C(z j, R j)} f(ζ) dζ`. -/
theorem multiHole_cauchy_tendsto_infty {n : ℕ} (A : Finset (Fin n))
    (z : Fin n → ℂ) (r R : Fin n → ℝ) {K : Set ℂ} {f : ℂ → ℂ} {c : ℂ}
    (hr_nonneg : ∀ j ∈ A, 0 ≤ r j)
    (hrR : ∀ j ∈ A, r j < R j)
    (hR_disj : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → R i + R j < dist (z i) (z j))
    (hK : K ⊆ ⋃ j ∈ A, closedBall (z j) (r j))
    (hf : DifferentiableOn ℂ f Kᶜ)
    (htend : Tendsto (fun w : ℂ => w * f w) (cocompact ℂ) (𝓝 c)) :
    c = ∑ j ∈ A, (2 * ↑π * I)⁻¹ • ∮ ζ in C(z j, R j), f ζ := by
  have hR_pos : ∀ j ∈ A, 0 < R j := fun j hj => lt_of_le_of_lt (hr_nonneg j hj) (hrR j hj)
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j → (R i + δ) + (R j + δ) < dist (z i) (z j) := by
    let S := (A ×ˢ A).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
    by_cases hS : S.Nonempty
    · set m := S.inf' hS (fun p => dist (z p.1) (z p.2) - (R p.1 + R p.2))
      have hm_pos : 0 < m := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product] at hp
        linarith [hR_disj p.1 hp.1.1 p.2 hp.1.2 hp.2]
      refine ⟨m / 3, by linarith, fun i hi j hj hij => ?_⟩
      have hp : (i, j) ∈ S := by simp [S, hi, hj, hij]
      have hle : m ≤ dist (z i) (z j) - (R i + R j) := Finset.inf'_le _ hp
      linarith
    · refine ⟨1, zero_lt_one, fun i hi j hj hij => ?_⟩
      exfalso
      exact hS ⟨(i, j), by simp [S, hi, hj, hij]⟩
  obtain ⟨δ, hδ_pos, hδ_disj⟩ := hδ_exists
  let ρ₂ : Fin n → ℝ := fun j => R j + δ
  have hR_lt_ρ₂ : ∀ j, R j < ρ₂ j := fun j => by simp [ρ₂, hδ_pos]
  have hann_sub : ∀ j ∈ A, closedBall (z j) (ρ₂ j) \ ball (z j) (R j) ⊆ Kᶜ := by
    intro j hj w hw hwK
    have hwU := hK hwK
    simp only [mem_iUnion, exists_prop] at hwU
    obtain ⟨i, hi, hwi⟩ := hwU
    by_cases hij : i = j
    · subst hij
      have h1 : dist w (z i) ≤ r i := hwi
      have h2 : R i ≤ dist w (z i) := not_lt.1 hw.2
      linarith [hrR i hi]
    · have h1 : dist w (z i) ≤ r i := hwi
      have h2 : dist w (z j) ≤ ρ₂ j := hw.1
      have htri : dist (z i) (z j) ≤ dist (z i) w + dist w (z j) := dist_triangle _ _ _
      rw [dist_comm (z i) w] at htri
      have hsep := hδ_disj i hi j hj hij
      have hrRi := hrR i hi
      simp only [ρ₂] at h2
      linarith
  have hout_sub : (⋃ j ∈ A, closedBall (z j) (R j))ᶜ ⊆ Kᶜ := by
    intro w hw hwK
    have hwU := hK hwK
    simp only [mem_iUnion, exists_prop] at hwU
    obtain ⟨i, hi, hwi⟩ := hwU
    apply hw
    simp only [mem_iUnion, exists_prop]
    exact ⟨i, hi, closedBall_subset_closedBall (hrR i hi).le hwi⟩
  let g : Fin n → ℂ → ℂ := fun j w =>
    -((2 * ↑π * I)⁻¹ • ∮ ζ in C(z j, R j), (ζ - w)⁻¹ • f ζ)
  let H : Fin n → ℂ → ℂ := fun j w =>
    (2 * ↑π * I)⁻¹ • ∮ ζ in C(z j, ρ₂ j), (ζ - w)⁻¹ • f ζ
  have hf_spR : ∀ j ∈ A, ContinuousOn f (sphere (z j) (R j)) := fun j hj => by
    refine (hf.mono ?_).continuousOn
    refine Subset.trans ?_ (hann_sub j hj)
    intro w hw
    refine ⟨closedBall_subset_closedBall (hR_lt_ρ₂ j).le (sphere_subset_closedBall hw), ?_⟩
    simp only [mem_ball, not_lt]
    exact (mem_sphere.1 hw).ge
  have hf_spρ₂ : ∀ j ∈ A, ContinuousOn f (sphere (z j) (ρ₂ j)) := fun j hj => by
    refine (hf.mono ?_).continuousOn
    refine Subset.trans ?_ (hann_sub j hj)
    intro w hw
    refine ⟨sphere_subset_closedBall hw, ?_⟩
    simp only [mem_ball, not_lt]
    have h1 : dist w (z j) = ρ₂ j := hw
    linarith [hR_lt_ρ₂ j]
  have hg_diff : ∀ j ∈ A, ∀ w : ℂ, w ∉ sphere (z j) (R j) → DifferentiableAt ℂ (g j) w := by
    intro j hj w hw
    have hint : CircleIntegrable f (z j) (R j) := (hf_spR j hj).circleIntegrable (hR_pos j hj).le
    have hw' : w ∉ sphere (z j) |R j| := by rwa [abs_of_pos (hR_pos j hj)]
    exact diff_neg_smul (Complex.hasDerivAt_circleIntegral_sub_inv_smul hint hw').differentiableAt
  have hH_diff : ∀ j ∈ A, ∀ w : ℂ, w ∉ sphere (z j) (ρ₂ j) → DifferentiableAt ℂ (H j) w := by
    intro j hj w hw
    have hρ₂_pos : 0 < ρ₂ j := lt_trans (hR_pos j hj) (hR_lt_ρ₂ j)
    have hint : CircleIntegrable f (z j) (ρ₂ j) := (hf_spρ₂ j hj).circleIntegrable hρ₂_pos.le
    have hw' : w ∉ sphere (z j) |ρ₂ j| := by rwa [abs_of_pos hρ₂_pos]
    exact diff_smul (Complex.hasDerivAt_circleIntegral_sub_inv_smul hint hw').differentiableAt
  have hmatch : ∀ j ∈ A, ∀ w ∈ ball (z j) (ρ₂ j) \ closedBall (z j) (R j),
      f w - g j w = H j w := by
    intro j hj w hw
    have hopen : IsOpen (ball (z j) (ρ₂ j) \ closedBall (z j) (R j)) :=
      isOpen_ball.sdiff isClosed_closedBall
    have hsub_open : ball (z j) (ρ₂ j) \ closedBall (z j) (R j) ⊆ Kᶜ :=
      Subset.trans (sdiff_subset_sdiff ball_subset_closedBall ball_subset_closedBall)
        (hann_sub j hj)
    have hca := cauchyIntegral_annulus (hR_pos j hj) (hR_lt_ρ₂ j).le hw
      (hf.mono (hann_sub j hj)).continuousOn
      (fun x hx => (hf.mono hsub_open).differentiableAt (hopen.mem_nhds hx))
    dsimp only [g, H]
    rw [hca]
    ring
  classical
  let F : ℂ → ℂ := fun w =>
    if h : ∃ j ∈ A, w ∈ closedBall (z j) (R j) then
      let j := Classical.choose h
      H j w - ∑ i ∈ A.erase j, g i w
    else
      f w - ∑ i ∈ A, g i w
  have hF_entire : Differentiable ℂ F := by
    intro w
    by_cases hball : ∃ j ∈ A, w ∈ ball (z j) (ρ₂ j)
    · obtain ⟨j, hj, hwj⟩ := hball
      have hEqOn : ∀ w' ∈ ball (z j) (ρ₂ j),
          F w' = H j w' - ∑ i ∈ A.erase j, g i w' := by
        intro w' hw'
        have hdisj_other : ∀ k ∈ A, k ≠ j → w' ∉ closedBall (z k) (R k) := by
          intro k hk hkj hwk
          have htri : dist (z k) (z j) ≤ dist (z k) w' + dist w' (z j) := dist_triangle _ _ _
          rw [dist_comm (z k) w'] at htri
          have h1 : dist w' (z k) ≤ R k := hwk
          have h2 : dist w' (z j) < ρ₂ j := hw'
          have hsep := hδ_disj k hk j hj hkj
          simp only [ρ₂] at h2
          linarith
        by_cases hcb : w' ∈ closedBall (z j) (R j)
        · have hex : ∃ k ∈ A, w' ∈ closedBall (z k) (R k) := ⟨j, hj, hcb⟩
          simp only [F, hex, ↓reduceDIte]
          have hch_mem : Classical.choose hex ∈ A := (Classical.choose_spec hex).1
          have hch_cb : w' ∈ closedBall (z (Classical.choose hex)) (R (Classical.choose hex)) :=
            (Classical.choose_spec hex).2
          have hch_eq : Classical.choose hex = j := by
            by_contra hne
            exact hdisj_other _ hch_mem hne hch_cb
          rw [hch_eq]
        · have hnot : ¬ ∃ k ∈ A, w' ∈ closedBall (z k) (R k) := by
            rintro ⟨k, hk, hwk⟩
            by_cases hkj : k = j
            · subst hkj; exact hcb hwk
            · exact hdisj_other k hk hkj hwk
          simp only [F, hnot, ↓reduceDIte]
          have hm := hmatch j hj w' ⟨hw', hcb⟩
          have hsum_split : ∑ i ∈ A, g i w' = g j w' + ∑ i ∈ A.erase j, g i w' :=
            (Finset.add_sum_erase A (fun i => g i w') hj).symm
          rw [hsum_split]
          linear_combination hm
      have hdiff_loc : DifferentiableAt ℂ (fun w' => H j w' - ∑ i ∈ A.erase j, g i w') w := by
        refine (hH_diff j hj w ?_).sub (DifferentiableAt.fun_sum fun i hi => ?_)
        · intro hsp
          have h1 : dist w (z j) < ρ₂ j := hwj
          have h2 : dist w (z j) = ρ₂ j := hsp
          linarith
        · have hiA : i ∈ A := Finset.mem_of_mem_erase hi
          have hij : i ≠ j := Finset.ne_of_mem_erase hi
          refine hg_diff i hiA w fun hsp => ?_
          have h1 : dist w (z i) = R i := hsp
          have h2 : dist w (z j) < ρ₂ j := hwj
          have htri : dist (z i) (z j) ≤ dist (z i) w + dist w (z j) := dist_triangle _ _ _
          rw [dist_comm (z i) w] at htri
          have hsep := hδ_disj i hiA j hj hij
          simp only [ρ₂] at h2
          linarith
      exact hdiff_loc.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (isOpen_ball.mem_nhds hwj) hEqOn)
    · push Not at hball
      let U : Set ℂ := (⋃ j ∈ A, closedBall (z j) (R j))ᶜ
      have hU_open : IsOpen U :=
        (A.isCompact_biUnion fun j _ => isCompact_closedBall (z j) (R j)).isClosed.isOpen_compl
      have hwU : w ∈ U := by
        simp only [U, mem_compl_iff, mem_iUnion, exists_prop, not_exists, not_and]
        intro j hj hcb
        exact hball j hj (closedBall_subset_ball (hR_lt_ρ₂ j) hcb)
      have hEqOn : ∀ w' ∈ U, F w' = f w' - ∑ i ∈ A, g i w' := by
        intro w' hw'
        have hnot : ¬ ∃ j ∈ A, w' ∈ closedBall (z j) (R j) := by
          simpa [U, mem_compl_iff, mem_iUnion] using hw'
        simp only [F, hnot, ↓reduceDIte]
      have hdiff_loc : DifferentiableAt ℂ (fun w' => f w' - ∑ i ∈ A, g i w') w := by
        refine ((hf.mono hout_sub).differentiableAt (hU_open.mem_nhds hwU)).sub
          (DifferentiableAt.fun_sum fun i hi => hg_diff i hi w fun hsp => ?_)
        exact hball i hi (closedBall_subset_ball (hR_lt_ρ₂ i) (sphere_subset_closedBall hsp))
      exact hdiff_loc.congr_of_eventuallyEq
        (Filter.eventuallyEq_of_mem (hU_open.mem_nhds hwU) hEqOn)
  have hK_big : IsCompact (⋃ j ∈ A, closedBall (z j) (R j)) :=
    A.isCompact_biUnion fun j _ => isCompact_closedBall (z j) (R j)
  have hev_out : ∀ᶠ w : ℂ in cocompact ℂ, w ∉ ⋃ j ∈ A, closedBall (z j) (R j) :=
    mem_cocompact.2 ⟨⋃ j ∈ A, closedBall (z j) (R j), hK_big, Subset.rfl⟩
  have hg_zero : ∀ j ∈ A, Tendsto (g j) (cocompact ℂ) (𝓝 0) := fun j hj =>
    tendsto_zero_of_tendsto_mul_cocompact
      (tendsto_mul_cauchyTransform_cocompact (hR_pos j hj) (hf_spR j hj))
  have hF_zero : Tendsto F (cocompact ℂ) (𝓝 0) := by
    have hdiff_tend : Tendsto (fun w => f w - ∑ i ∈ A, g i w) (cocompact ℂ)
        (𝓝 (0 - ∑ _i ∈ A, (0 : ℂ))) :=
      (tendsto_zero_of_tendsto_mul_cocompact htend).sub
        (tendsto_finsetSum A fun i hi => hg_zero i hi)
    simp only [Finset.sum_const_zero, sub_zero] at hdiff_tend
    refine hdiff_tend.congr' ?_
    filter_upwards [hev_out] with w hw
    have hnot : ¬ ∃ j ∈ A, w ∈ closedBall (z j) (R j) := by
      simpa [mem_iUnion] using hw
    simp only [F, hnot, ↓reduceDIte]
  have hF_const := hF_entire.eq_const_of_tendsto_cocompact hF_zero
  have hsum_tend : Tendsto (fun w : ℂ => ∑ j ∈ A, w * g j w) (cocompact ℂ)
      (𝓝 (∑ j ∈ A, (2 * ↑π * I)⁻¹ • ∮ ζ in C(z j, R j), f ζ)) :=
    tendsto_finsetSum A fun j hj =>
      tendsto_mul_cauchyTransform_cocompact (hR_pos j hj) (hf_spR j hj)
  have htend_eq : Tendsto (fun w : ℂ => w * f w) (cocompact ℂ)
      (𝓝 (∑ j ∈ A, (2 * ↑π * I)⁻¹ • ∮ ζ in C(z j, R j), f ζ)) := by
    refine hsum_tend.congr' ?_
    filter_upwards [hev_out] with w hw
    have hnot : ¬ ∃ j ∈ A, w ∈ closedBall (z j) (R j) := by
      simpa [mem_iUnion] using hw
    have hFw0 : F w = 0 := congr_fun hF_const w
    simp only [F, hnot, ↓reduceDIte] at hFw0
    have hfeq : f w = ∑ j ∈ A, g j w := sub_eq_zero.1 hFw0
    rw [hfeq, Finset.mul_sum]
  exact tendsto_nhds_unique htend htend_eq

/-- For any finite family of disjoint closed disks, there is a uniform positive margin `δ > 0`
such that inflating all radii by any `ε ∈ (0, δ)` preserves pairwise disjointness. -/
lemma exists_disjoint_inflation {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, 0 < ε → ε < δ →
      ∀ i ∈ A, ∀ j ∈ A, i ≠ j →
        (D.radius i + ε) + (D.radius j + ε) < dist (D.center i) (D.center j) := by
  let S := (A ×ˢ A).filter (fun p : Fin n × Fin n => p.1 ≠ p.2)
  by_cases hS : S.Nonempty
  · set m := S.inf' hS (fun p => dist (D.center p.1) (D.center p.2) - (D.radius p.1 + D.radius p.2))
    have hm_pos : 0 < m := by
      rw [Finset.lt_inf'_iff]
      intro p hp
      simp only [S, Finset.mem_filter, Finset.mem_product] at hp
      linarith [D.disjoint p.1 p.2 hp.2]
    refine ⟨m / 2, by linarith, fun ε _ hεδ i hi j hj hij => ?_⟩
    have hp : (i, j) ∈ S := by simp [S, hi, hj, hij]
    have hle : m ≤ dist (D.center i) (D.center j) - (D.radius i + D.radius j) :=
      Finset.inf'_le _ hp
    linarith
  · refine ⟨1, zero_lt_one, fun ε _ _ i hi j hj hij => ?_⟩
    exfalso
    exact hS ⟨(i, j), by simp [S, hi, hj, hij]⟩

/-- **Exact Elementary Perimeter Subadditivity for Any Finite Family of Disjoint Disks**:
For ANY `DiskFamily n` and `A : Finset (Fin n)`,
`analyticCapacity (D.unionSet A) ≤ ∑ j ∈ A, D.radius j`. -/
theorem analyticCapacity_union_disks_le_sum_radii {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) :
    analyticCapacity (D.unionSet A) ≤ ∑ j ∈ A, D.radius j := by
  refine csSup_le (admissibleValues_nonempty _) ?_
  rintro x ⟨f, c, hf, rfl⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := exists_disjoint_inflation D A
  by_cases hA : A = ∅
  · subst hA
    have hK : D.unionSet ∅ = ∅ := D.unionSet_empty
    rw [hK] at hf
    have hle := norm_le_analyticCapacity Bornology.isBounded_empty hf
    rw [analyticCapacity_empty] at hle
    simpa using hle
  · have hA_pos : (0 : ℝ) < (A.card : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hA))
    refine le_of_forall_pos_le_add fun η hη => ?_
    set ε : ℝ := min (δ / 2) (η / (A.card : ℝ))
    have hε_pos : 0 < ε := lt_min (half_pos hδ_pos) (div_pos hη hA_pos)
    have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ_pos)
    have hε_card : (A.card : ℝ) * ε ≤ η := by
      have h1 : ε ≤ η / (A.card : ℝ) := min_le_right _ _
      exact (le_div_iff₀' hA_pos).1 h1
    have hmc := multiHole_cauchy_tendsto_infty A D.center D.radius (fun j => D.radius j + ε)
      (fun j _ => (D.radius_pos j).le)
      (fun j _ => by linarith)
      (hδ ε hε_pos hε_lt_δ)
      (by
        intro z hz
        simpa [DiskFamily.unionSet, DiskFamily.disk] using hz)
      hf.diff hf.tendsto_infty
    rw [hmc]
    calc
      ‖∑ j ∈ A, (2 * ↑π * I)⁻¹ • ∮ ζ in C(D.center j, D.radius j + ε), f ζ‖
          ≤ ∑ j ∈ A, ‖(2 * ↑π * I)⁻¹ • ∮ ζ in C(D.center j, D.radius j + ε), f ζ‖ :=
            norm_sum_le _ _
      _ ≤ ∑ j ∈ A, (D.radius j + ε) := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hR_pos : 0 < D.radius j + ε := by linarith [D.radius_pos j]
            have hbd : ∀ ζ ∈ sphere (D.center j) (D.radius j + ε), ‖f ζ‖ ≤ 1 := fun ζ hζ => by
              refine hf.norm_le ζ ?_
              intro hmem
              simp only [DiskFamily.unionSet, DiskFamily.disk, mem_iUnion, mem_closedBall,
                exists_prop] at hmem
              obtain ⟨i, hi, hle⟩ := hmem
              by_cases hij : i = j
              · subst hij
                have h1 : dist ζ (D.center i) = D.radius i + ε := hζ
                linarith
              · have h1 : dist ζ (D.center j) = D.radius j + ε := hζ
                have htri : dist (D.center i) (D.center j) ≤
                    dist (D.center i) ζ + dist ζ (D.center j) := dist_triangle _ _ _
                rw [dist_comm (D.center i) ζ] at htri
                have hsep := hδ ε hε_pos hε_lt_δ i hi j hj hij
                linarith
            simpa [mul_one] using
              circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hR_pos.le hbd
      _ = (∑ j ∈ A, D.radius j) + (A.card : ℝ) * ε := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (∑ j ∈ A, D.radius j) + η := by linarith

/-- Corollary: `γ(⋃_{j ∈ A} D_j) ≤ ∑_{j ∈ A} γ(D_j)` unconditionally for any `DiskFamily n`. -/
theorem analyticCapacity_union_disks_le_sum_analyticCapacity {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) :
    analyticCapacity (D.unionSet A) ≤ ∑ j ∈ A, analyticCapacity (D.disk j) := by
  calc
    analyticCapacity (D.unionSet A) ≤ ∑ j ∈ A, D.radius j :=
      analyticCapacity_union_disks_le_sum_radii D A
    _ = ∑ j ∈ A, analyticCapacity (D.disk j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      exact (analyticCapacity_closedBall (D.center j) (D.radius_pos j).le).symm

/-!
## Section 2: Unconditional Strict Quantitative Two-Disk Subadditivity via Garabedian Test Function
-/

/-- Circle-integral Garabedian bound on a single circle `C(z₀, R)`:
if `‖f ζ‖ ≤ 1` on `sphere z₀ R`, then
`‖(2πi)⁻¹ ∮_{C(z₀, R)} f(ζ) Q(ζ)² dζ‖ ≤ (2π)⁻¹ ∫_0^{2π} ‖Q(z₀ + R e^{iθ})‖² * R dθ`. -/
lemma norm_two_pi_i_inv_smul_circleIntegral_mul_sq_le {z₀ : ℂ} {R : ℝ} {f Q : ℂ → ℂ}
    (hR : 0 < R) (hf_cont : ContinuousOn f (sphere z₀ R))
    (hQ_cont : ContinuousOn Q (sphere z₀ R))
    (hf_bd : ∀ ζ ∈ sphere z₀ R, ‖f ζ‖ ≤ 1) :
    ‖(2 * ↑π * I)⁻¹ • ∮ ζ in C(z₀, R), f ζ * (Q ζ) ^ 2‖ ≤
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Q (z₀ + (R : ℂ) * Complex.exp (θ * I))‖ ^ 2 * R := by
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have hnorm_pref : ‖(2 * ↑π * I : ℂ)⁻¹‖ = (2 * Real.pi)⁻¹ := by
    rw [norm_inv, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  rw [norm_smul, hnorm_pref]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 h2pi_pos.le)
  rw [circleIntegral]
  refine le_trans (intervalIntegral.norm_integral_le_integral_norm h2pi_pos.le) ?_
  have hcont_map : Continuous (fun θ : ℝ => circleMap z₀ R θ) := continuous_circleMap z₀ R
  have hmem_sp : ∀ θ : ℝ, circleMap z₀ R θ ∈ sphere z₀ R := fun θ =>
    circleMap_mem_sphere z₀ hR.le θ
  have hcont_L : Continuous (fun θ : ℝ =>
      ‖deriv (circleMap z₀ R) θ • (f (circleMap z₀ R θ) * Q (circleMap z₀ R θ) ^ 2)‖) := by
    have h1 : Continuous (fun θ : ℝ => deriv (circleMap z₀ R) θ) := by
      simp only [deriv_circleMap]
      exact (continuous_circleMap 0 R).mul continuous_const
    have h2 : Continuous (fun θ : ℝ => f (circleMap z₀ R θ)) :=
      hf_cont.comp_continuous hcont_map hmem_sp
    have h3 : Continuous (fun θ : ℝ => Q (circleMap z₀ R θ)) :=
      hQ_cont.comp_continuous hcont_map hmem_sp
    exact (h1.smul (h2.mul (h3.pow 2))).norm
  have hcont_R : Continuous (fun θ : ℝ => ‖Q (z₀ + (R : ℂ) * Complex.exp (θ * I))‖ ^ 2 * R) := by
    have h3 : Continuous (fun θ : ℝ => Q (circleMap z₀ R θ)) :=
      hQ_cont.comp_continuous hcont_map hmem_sp
    have heq : (fun θ : ℝ => ‖Q (z₀ + (R : ℂ) * Complex.exp (θ * I))‖ ^ 2 * R) =
        fun θ : ℝ => ‖Q (circleMap z₀ R θ)‖ ^ 2 * R := by
      funext θ; simp [circleMap]
    rw [heq]
    exact (h3.norm.pow 2).mul continuous_const
  refine intervalIntegral.integral_mono_on h2pi_pos.le
    (hcont_L.intervalIntegrable _ _) (hcont_R.intervalIntegrable _ _) fun θ _ => ?_
  rw [deriv_circleMap, smul_eq_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
    norm_circleMap_zero, abs_of_pos hR, norm_pow]
  have hfb : ‖f (circleMap z₀ R θ)‖ ≤ 1 := hf_bd _ (hmem_sp θ)
  have hcm : circleMap z₀ R θ = z₀ + (R : ℂ) * Complex.exp (θ * I) := rfl
  rw [hcm] at hfb ⊢
  calc
    R * (‖f (z₀ + (R : ℂ) * Complex.exp (θ * I))‖ *
        ‖Q (z₀ + (R : ℂ) * Complex.exp (θ * I))‖ ^ 2)
        ≤ R * (1 * ‖Q (z₀ + (R : ℂ) * Complex.exp (θ * I))‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hfb (sq_nonneg _)) hR.le
    _ = ‖Q (z₀ + (R : ℂ) * Complex.exp (θ * I))‖ ^ 2 * R := by ring

/-- Mean value property on a circle `C(z₀, R)` for functions continuous on `closedBall z₀ R`
and holomorphic on `ball z₀ R`, derived directly from Mathlib's Cauchy integral formula. -/
lemma circleAverage_of_holomorphic {z₀ : ℂ} {R : ℝ} {g : ℂ → ℂ}
    (hR : 0 < R) (hc : ContinuousOn g (closedBall z₀ R))
    (hd : ∀ x ∈ ball z₀ R, DifferentiableAt ℂ g x) :
    (2 * ↑π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g (z₀ + (R : ℂ) * Complex.exp (θ * I)) =
      g z₀ := by
  have hcif := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    countable_empty (mem_ball_self hR) hc (fun x hx => hd x hx.1)
  have hrew : (∮ ζ in C(z₀, R), (ζ - z₀)⁻¹ • g ζ) =
      I * ∫ θ in (0 : ℝ)..2 * Real.pi, g (z₀ + (R : ℂ) * Complex.exp (θ * I)) := by
    rw [circleIntegral, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [deriv_circleMap, smul_eq_mul, smul_eq_mul]
    have hcm : circleMap z₀ R θ - z₀ = circleMap 0 R θ := by
      simp [circleMap]
    have hne : circleMap 0 R θ ≠ 0 := circleMap_ne_center hR.ne'
    rw [hcm]
    have hcm2 : circleMap z₀ R θ = z₀ + (R : ℂ) * Complex.exp (θ * I) := rfl
    rw [hcm2]
    field_simp [hne]
  rw [hrew, smul_eq_mul] at hcif
  have hcancel : (2 * ↑π * I : ℂ)⁻¹ * (I * ∫ θ in (0 : ℝ)..2 * Real.pi,
      g (z₀ + (R : ℂ) * Complex.exp (θ * I))) =
      (2 * ↑π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, g (z₀ + (R : ℂ) * Complex.exp (θ * I)) := by
    have hpi : (2 * ↑π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp [hpi, I_ne_zero]
  rw [← hcancel]
  exact hcif

/-- Exact Poisson-type circle average: for `0 < R < ‖w‖`,
`(2π)⁻¹ ∫_0^{2π} ‖w + R e^{iθ}‖⁻² dθ = (‖w‖² - R²)⁻¹`,
proved directly via Cauchy's integral formula (zero infinite series). -/
lemma circleAverage_inv_norm_sq {w : ℂ} {R : ℝ} (hR : 0 < R) (hRw : R < ‖w‖) :
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, (‖w + (R : ℂ) * Complex.exp (θ * I)‖ ^ 2)⁻¹ =
      (‖w‖ ^ 2 - R ^ 2)⁻¹ := by
  have hw_pos : 0 < ‖w‖ := lt_trans hR hRw
  have hw_ne : w ≠ 0 := norm_pos_iff.1 hw_pos
  have hws_ne : starRingEnd ℂ w ≠ 0 := (map_ne_zero (starRingEnd ℂ)).2 hw_ne
  set u₀ : ℂ := -((R : ℂ) ^ 2 / starRingEnd ℂ w)
  have hu₀_mem : u₀ ∈ ball (0 : ℂ) R := by
    rw [mem_ball_zero_iff]
    simp only [u₀, norm_neg, norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le,
      Complex.norm_conj]
    rw [div_lt_iff₀ hw_pos, sq]
    exact mul_lt_mul_of_pos_left hRw hR
  let g : ℂ → ℂ := fun u => (starRingEnd ℂ w * (w + u))⁻¹
  have hwu_ne : ∀ u ∈ closedBall (0 : ℂ) R, w + u ≠ 0 := fun u hu h0 => by
    have hu_le : ‖u‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hu
    have : w = -u := eq_neg_of_add_eq_zero_left h0
    rw [this, norm_neg] at hRw
    linarith
  have hc_g : ContinuousOn g (closedBall (0 : ℂ) R) := by
    refine (continuousOn_const.mul (continuousOn_const.add continuousOn_id)).inv₀ ?_
    intro u hu
    exact mul_ne_zero hws_ne (hwu_ne u hu)
  have hd_g : ∀ u ∈ ball (0 : ℂ) R \ (∅ : Set ℂ), DifferentiableAt ℂ g u := by
    intro u hu
    refine ((differentiableAt_const _).mul ((differentiableAt_const w).add differentiableAt_id)).inv ?_
    exact mul_ne_zero hws_ne (hwu_ne u (ball_subset_closedBall hu.1))
  have hcif := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
    countable_empty hu₀_mem hc_g hd_g
  have hval : g u₀ = ((((‖w‖ ^ 2 - R ^ 2)⁻¹ : ℝ) : ℂ)) := by
    dsimp only [g, u₀]
    have hmul : starRingEnd ℂ w * (w + -((R : ℂ) ^ 2 / starRingEnd ℂ w)) =
        (((‖w‖ ^ 2 - R ^ 2 : ℝ) : ℂ)) := by
      have hwmul : starRingEnd ℂ w * w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      push_cast at hwmul ⊢
      field_simp [hws_ne]
      linear_combination hwmul
    rw [hmul, Complex.ofReal_inv]
  have hint_eq : (2 * ↑π * I : ℂ)⁻¹ • (∮ u in C(0, R), (u - u₀)⁻¹ • g u) =
      (((2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, (‖w + (R : ℂ) * Complex.exp (θ * I)‖ ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
      ← intervalIntegral.integral_ofReal, circleIntegral, smul_eq_mul,
      ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    set u : ℂ := circleMap 0 R θ
    have hu_eq : u = (R : ℂ) * Complex.exp (θ * I) := by simp [u, circleMap]
    have hu_ne : u ≠ 0 := circleMap_ne_center hR.ne'
    have hu_norm : ‖u‖ = R := by
      simp [u, norm_circleMap_zero, abs_of_pos hR]
    have hu_conj : starRingEnd ℂ u = (R : ℂ) ^ 2 / u := by
      have h1 : u * starRingEnd ℂ u = (R : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
        push_cast; rfl
      exact eq_div_of_mul_eq hu_ne (by linear_combination h1)
    have hwu_normSq : (((‖w + u‖ ^ 2 : ℝ) : ℂ)) =
        (w + u) * (starRingEnd ℂ w * u + (R : ℂ) ^ 2) / u := by
      have h1 : (((‖w + u‖ ^ 2 : ℝ) : ℂ)) = (w + u) * starRingEnd ℂ (w + u) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [h1, map_add, hu_conj]
      field_simp [hu_ne]
    have hwu_ne' : w + u ≠ 0 := hwu_ne u (sphere_subset_closedBall (circleMap_mem_sphere 0 hR.le θ))
    have hden_ne : starRingEnd ℂ w * u + (R : ℂ) ^ 2 ≠ 0 := by
      intro h0
      have h1 : starRingEnd ℂ w * u = -((R : ℂ) ^ 2) := eq_neg_of_add_eq_zero_left h0
      have h2 := congr_arg norm h1
      simp only [norm_mul, Complex.norm_conj, hu_norm, norm_neg, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hR.le] at h2
      nlinarith
    have hsub_ne : u - u₀ ≠ 0 := by
      intro h0
      have : u = u₀ := sub_eq_zero.1 h0
      have h1 : ‖u‖ = ‖u₀‖ := congr_arg norm this
      have h2 : ‖u₀‖ < R := mem_ball_zero_iff.1 hu₀_mem
      linarith
    rw [deriv_circleMap, smul_eq_mul, smul_eq_mul, ← hu_eq]
    dsimp only [g, u₀]
    rw [Complex.ofReal_inv, hwu_normSq]
    have hpi : (2 * ↑π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp [hpi, I_ne_zero, hu_ne, hws_ne, hwu_ne', hden_ne, hsub_ne]
    ring
  rw [hint_eq, hval] at hcif
  exact Complex.ofReal_injective hcif

/-- Exact closed-form Parseval evaluation of the Garabedian circle energy
`(2π)⁻¹ ∫_0^{2π} ‖Q(z₁ + R e^{iθ})‖² * R dθ` for `Q(z) = 1 + α₁ / (z - z₁) + α₂ / (z - z₂)`
and `0 < R < dist z₁ z₂`. -/
theorem garabedian_circle_energy_eval {z₁ z₂ α₁ α₂ : ℂ} {R : ℝ}
    (hR : 0 < R) (hRd : R < dist z₁ z₂) :
    let Q : ℂ → ℂ := fun z => 1 + α₁ / (z - z₁) + α₂ / (z - z₂)
    (2 * Real.pi)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Q (z₁ + (R : ℂ) * Complex.exp (θ * I))‖ ^ 2 * R =
      R + ‖α₁‖ ^ 2 / R + 2 * R * (α₂ / (z₁ - z₂)).re +
        R * ‖α₂‖ ^ 2 / (dist z₁ z₂ ^ 2 - R ^ 2) := by
  intro Q
  set w : ℂ := z₁ - z₂
  have hw_norm : ‖w‖ = dist z₁ z₂ := (dist_eq_norm z₁ z₂).symm
  have hRw : R < ‖w‖ := hw_norm ▸ hRd
  have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
  have h2pi_ne : (2 * Real.pi) ≠ 0 := h2pi_pos.ne'
  rw [intervalIntegral.integral_mul_const]
  suffices havg :
      (2 * Real.pi)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Q (z₁ + (R : ℂ) * Complex.exp (θ * I))‖ ^ 2 =
        1 + ‖α₁‖ ^ 2 / R ^ 2 + 2 * (α₂ / w).re + ‖α₂‖ ^ 2 / (‖w‖ ^ 2 - R ^ 2) by
    have hrew : (2 * Real.pi)⁻¹ *
        ((∫ θ in (0 : ℝ)..2 * Real.pi, ‖Q (z₁ + (R : ℂ) * Complex.exp (θ * I))‖ ^ 2) * R) =
        ((2 * Real.pi)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Q (z₁ + (R : ℂ) * Complex.exp (θ * I))‖ ^ 2) * R := by ring
    rw [hrew, havg, hw_norm]
    have hRne : R ≠ 0 := hR.ne'
    have hden_ne : dist z₁ z₂ ^ 2 - R ^ 2 ≠ 0 := by nlinarith
    field_simp [hRne, hden_ne]
  let B : ℂ → ℂ := fun z => 1 + α₂ / (z - z₂)
  have hsub2_ne : ∀ z ∈ closedBall z₁ R, z - z₂ ≠ 0 := fun z hz h0 => by
    have hz_eq : z = z₂ := sub_eq_zero.1 h0
    have h1 : dist z z₁ ≤ R := hz
    rw [hz_eq, dist_comm] at h1
    linarith
  have hB_cont : ContinuousOn B (closedBall z₁ R) :=
    continuousOn_const.add (continuousOn_const.div
      (continuousOn_id.sub continuousOn_const) hsub2_ne)
  have hB_diff : ∀ z ∈ ball z₁ R, DifferentiableAt ℂ B z := fun z hz =>
    (differentiableAt_const _).add ((differentiableAt_const _).div
      (differentiableAt_id.sub (differentiableAt_const _))
      (hsub2_ne z (ball_subset_closedBall hz)))
  let hcross : ℂ → ℂ := fun z => (starRingEnd ℂ α₁ / (R : ℂ) ^ 2) * (z - z₁) * B z
  let hlin : ℂ → ℂ := fun z => α₂ / (z - z₂)
  have hpw : ∀ θ : ℝ,
      ‖Q (z₁ + (R : ℂ) * Complex.exp (θ * I))‖ ^ 2 =
        (1 + ‖α₁‖ ^ 2 / R ^ 2)
        + 2 * (hcross (z₁ + (R : ℂ) * Complex.exp (θ * I))).re
        + 2 * (hlin (z₁ + (R : ℂ) * Complex.exp (θ * I))).re
        + ‖α₂‖ ^ 2 * (‖w + (R : ℂ) * Complex.exp (θ * I)‖ ^ 2)⁻¹ := by
    intro θ
    set u : ℂ := (R : ℂ) * Complex.exp (θ * I)
    have hu_norm : ‖u‖ = R := by
      simp [u, Complex.norm_real, Real.norm_of_nonneg hR.le,
        Complex.norm_exp_ofReal_mul_I]
    have hu_ne : u ≠ 0 := by
      intro h0; rw [h0, norm_zero] at hu_norm; linarith
    have hu_conj : starRingEnd ℂ u = (R : ℂ) ^ 2 / u := by
      have h1 : u * starRingEnd ℂ u = (R : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]
        push_cast; rfl
      exact eq_div_of_mul_eq hu_ne (by linear_combination h1)
    have hQeq : Q (z₁ + u) = α₁ / u + B (z₁ + u) := by
      simp only [Q, B, add_sub_cancel_left]
      ring
    have hnorm_add : ∀ a b : ℂ, ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (starRingEnd ℂ a * b).re := by
      intro a b
      have h1 : ((‖a + b‖ ^ 2 : ℝ) : ℂ) = (a + b) * starRingEnd ℂ (a + b) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : ((‖a‖ ^ 2 : ℝ) : ℂ) = a * starRingEnd ℂ a := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h3 : ((‖b‖ ^ 2 : ℝ) : ℂ) = b * starRingEnd ℂ b := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h4 : (a + b) * starRingEnd ℂ (a + b) =
          a * starRingEnd ℂ a + b * starRingEnd ℂ b +
            (starRingEnd ℂ a * b + starRingEnd ℂ (starRingEnd ℂ a * b)) := by
        simp only [map_add, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
      have h5 : starRingEnd ℂ a * b + starRingEnd ℂ (starRingEnd ℂ a * b) =
          ((2 * (starRingEnd ℂ a * b).re : ℝ) : ℂ) :=
        Complex.add_conj (starRingEnd ℂ a * b)
      have h6 : ((‖a + b‖ ^ 2 : ℝ) : ℂ) =
          ((‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (starRingEnd ℂ a * b).re : ℝ) : ℂ) := by
        rw [h1, h4, ← h2, ← h3, h5]; push_cast; ring
      exact Complex.ofReal_injective h6
    have hterm_cross : starRingEnd ℂ (α₁ / u) * B (z₁ + u) = hcross (z₁ + u) := by
      simp only [hcross, add_sub_cancel_left, map_div₀, hu_conj]
      have hRne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hR.ne'
      field_simp [hu_ne, hRne]
    have hnormA : ‖α₁ / u‖ ^ 2 = ‖α₁‖ ^ 2 / R ^ 2 := by
      rw [norm_div, hu_norm, div_pow]
    have hnormB : ‖B (z₁ + u)‖ ^ 2 =
        1 + 2 * (hlin (z₁ + u)).re + ‖α₂‖ ^ 2 * (‖w + u‖ ^ 2)⁻¹ := by
      have h1 := hnorm_add 1 (α₂ / (z₁ + u - z₂))
      simp only [norm_one, one_pow, map_one, one_mul] at h1
      have hsub : z₁ + u - z₂ = w + u := by simp only [w]; ring
      rw [show B (z₁ + u) = 1 + α₂ / (z₁ + u - z₂) from rfl, h1]
      simp only [hlin]
      rw [norm_div, div_pow, hsub, div_eq_mul_inv]
      ring
    rw [hQeq, hnorm_add, hterm_cross, hnormA, hnormB]
    ring
  simp_rw [hpw]
  have hmem_cb : ∀ θ : ℝ, z₁ + (R : ℂ) * Complex.exp (θ * I) ∈ closedBall z₁ R := fun θ => by
    have : z₁ + (R : ℂ) * Complex.exp (θ * I) = circleMap z₁ R θ := rfl
    rw [this]
    exact sphere_subset_closedBall (circleMap_mem_sphere z₁ hR.le θ)
  have hcont_map : Continuous (fun θ : ℝ => z₁ + (R : ℂ) * Complex.exp (θ * I)) :=
    continuous_circleMap z₁ R
  have hcross_cont : ContinuousOn hcross (closedBall z₁ R) :=
    (continuousOn_const.mul (continuousOn_id.sub continuousOn_const)).mul hB_cont
  have hcross_diff : ∀ z ∈ ball z₁ R, DifferentiableAt ℂ hcross z := fun z hz =>
    ((differentiableAt_const _).mul (differentiableAt_id.sub (differentiableAt_const _))).mul
      (hB_diff z hz)
  have hlin_cont : ContinuousOn hlin (closedBall z₁ R) :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const) hsub2_ne
  have hlin_diff : ∀ z ∈ ball z₁ R, DifferentiableAt ℂ hlin z := fun z hz =>
    (differentiableAt_const _).div (differentiableAt_id.sub (differentiableAt_const _))
      (hsub2_ne z (ball_subset_closedBall hz))
  have hc1 : Continuous (fun _ : ℝ => (1 + ‖α₁‖ ^ 2 / R ^ 2 : ℝ)) := continuous_const
  have hc2 : Continuous (fun θ : ℝ => 2 * (hcross (z₁ + (R : ℂ) * Complex.exp (θ * I))).re) :=
    continuous_const.mul (Complex.continuous_re.comp (hcross_cont.comp_continuous hcont_map hmem_cb))
  have hc3 : Continuous (fun θ : ℝ => 2 * (hlin (z₁ + (R : ℂ) * Complex.exp (θ * I))).re) :=
    continuous_const.mul (Complex.continuous_re.comp (hlin_cont.comp_continuous hcont_map hmem_cb))
  have hc4 : Continuous (fun θ : ℝ =>
      ‖α₂‖ ^ 2 * (‖w + (R : ℂ) * Complex.exp (θ * I)‖ ^ 2)⁻¹) := by
    refine continuous_const.mul (Continuous.inv₀ ?_ ?_)
    · exact ((continuous_const.add (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).norm).pow 2
    · intro θ
      have hne : w + (R : ℂ) * Complex.exp (θ * I) ≠ 0 := by
        have h1 : z₁ + (R : ℂ) * Complex.exp (θ * I) - z₂ = w + (R : ℂ) * Complex.exp (θ * I) := by
          simp only [w]; ring
        rw [← h1]
        exact hsub2_ne _ (hmem_cb θ)
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
  have hint1 : IntervalIntegrable (fun _ : ℝ => (1 + ‖α₁‖ ^ 2 / R ^ 2 : ℝ))
      volume 0 (2 * Real.pi) := hc1.intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun θ : ℝ => 2 * (hcross (z₁ + (R : ℂ) * Complex.exp (θ * I))).re)
      volume 0 (2 * Real.pi) := hc2.intervalIntegrable _ _
  have hint3 : IntervalIntegrable (fun θ : ℝ => 2 * (hlin (z₁ + (R : ℂ) * Complex.exp (θ * I))).re)
      volume 0 (2 * Real.pi) := hc3.intervalIntegrable _ _
  have hint4 : IntervalIntegrable (fun θ : ℝ =>
      ‖α₂‖ ^ 2 * (‖w + (R : ℂ) * Complex.exp (θ * I)‖ ^ 2)⁻¹)
      volume 0 (2 * Real.pi) := hc4.intervalIntegrable _ _
  have hint12 : IntervalIntegrable (fun θ : ℝ =>
      (1 + ‖α₁‖ ^ 2 / R ^ 2) + 2 * (hcross (z₁ + (R : ℂ) * Complex.exp (θ * I))).re)
      volume 0 (2 * Real.pi) := hint1.add hint2
  have hint123 : IntervalIntegrable (fun θ : ℝ =>
      (1 + ‖α₁‖ ^ 2 / R ^ 2) + 2 * (hcross (z₁ + (R : ℂ) * Complex.exp (θ * I))).re +
      2 * (hlin (z₁ + (R : ℂ) * Complex.exp (θ * I))).re)
      volume 0 (2 * Real.pi) := hint12.add hint3
  rw [intervalIntegral.integral_add hint123 hint4,
      intervalIntegral.integral_add hint12 hint3,
      intervalIntegral.integral_add hint1 hint2]
  have hI1 : ∫ _θ in (0 : ℝ)..2 * Real.pi, (1 + ‖α₁‖ ^ 2 / R ^ 2 : ℝ) =
      (2 * Real.pi) * (1 + ‖α₁‖ ^ 2 / R ^ 2) := by
    simp [intervalIntegral.integral_const]; ring
  have hre_avg : ∀ (g : ℂ → ℂ), ContinuousOn g (closedBall z₁ R) →
      (∀ z ∈ ball z₁ R, DifferentiableAt ℂ g z) →
      ∫ θ in (0 : ℝ)..2 * Real.pi, (g (z₁ + (R : ℂ) * Complex.exp (θ * I))).re =
        (2 * Real.pi) * (g z₁).re := by
    intro g hgc hgd
    have hca := circleAverage_of_holomorphic hR hgc hgd
    have hca' : ∫ θ in (0 : ℝ)..2 * Real.pi, g (z₁ + (R : ℂ) * Complex.exp (θ * I)) =
        (2 * ↑π : ℂ) * g z₁ := by
      have hpi : (2 * ↑π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      exact mul_left_cancel₀ (inv_ne_zero hpi) (by
        rw [hca, ← mul_assoc, inv_mul_cancel₀ hpi, one_mul])
    have hint : IntervalIntegrable (fun θ : ℝ => g (z₁ + (R : ℂ) * Complex.exp (θ * I)))
        volume 0 (2 * Real.pi) :=
      (hgc.comp_continuous hcont_map hmem_cb).intervalIntegrable _ _
    have hcomm : ∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.reCLM (g (z₁ + (R : ℂ) * Complex.exp (θ * I))) =
        Complex.reCLM (∫ θ in (0 : ℝ)..2 * Real.pi,
          g (z₁ + (R : ℂ) * Complex.exp (θ * I))) :=
      Complex.reCLM.intervalIntegral_comp_comm hint
    simp only [Complex.reCLM_apply] at hcomm
    rw [hcomm, hca']
    have : (2 * ↑π : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [this, Complex.re_ofReal_mul]
  have hI2 : ∫ θ in (0 : ℝ)..2 * Real.pi,
      2 * (hcross (z₁ + (R : ℂ) * Complex.exp (θ * I))).re = 0 := by
    rw [intervalIntegral.integral_const_mul, hre_avg hcross hcross_cont hcross_diff]
    simp [hcross]
  have hI3 : ∫ θ in (0 : ℝ)..2 * Real.pi,
      2 * (hlin (z₁ + (R : ℂ) * Complex.exp (θ * I))).re =
      (2 * Real.pi) * (2 * (α₂ / w).re) := by
    rw [intervalIntegral.integral_const_mul, hre_avg hlin hlin_cont hlin_diff]
    simp only [hlin, w]; ring
  have hI4 : ∫ θ in (0 : ℝ)..2 * Real.pi,
      ‖α₂‖ ^ 2 * (‖w + (R : ℂ) * Complex.exp (θ * I)‖ ^ 2)⁻¹ =
      (2 * Real.pi) * (‖α₂‖ ^ 2 / (‖w‖ ^ 2 - R ^ 2)) := by
    rw [intervalIntegral.integral_const_mul]
    have hpo := circleAverage_inv_norm_sq hR hRw
    have hpo' : ∫ θ in (0 : ℝ)..2 * Real.pi,
        (‖w + (R : ℂ) * Complex.exp (θ * I)‖ ^ 2)⁻¹ =
        (2 * Real.pi) * (‖w‖ ^ 2 - R ^ 2)⁻¹ := by
      exact mul_left_cancel₀ (inv_ne_zero h2pi_ne) (by
        rw [hpo, ← mul_assoc, inv_mul_cancel₀ h2pi_ne, one_mul])
    rw [hpo', div_eq_mul_inv]
    ring
  rw [hI1, hI2, hI3, hI4]
  field_simp [h2pi_ne]
  ring

/-- **Unconditional Algebraic Garabedian Upper Bound for Two Disjoint Disks**:
For ANY two disjoint closed disks `closedBall z₁ r₁`, `closedBall z₂ r₂` (`0 < r₁, r₂`,
`r₁ + r₂ < dist z₁ z₂`) and ANY `α₁ α₂ : ℂ`,
`γ(D₁ ∪ D₂) ≤ E₁(r₁, α₁, α₂) + E₂(r₂, α₁, α₂)`. -/
theorem analyticCapacity_le_garabedian_algebraic_two_disks {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < dist z₁ z₂) (α₁ α₂ : ℂ) :
    analyticCapacity (closedBall z₁ r₁ ∪ closedBall z₂ r₂) ≤
      (r₁ + ‖α₁‖ ^ 2 / r₁ + 2 * r₁ * (α₂ / (z₁ - z₂)).re +
        r₁ * ‖α₂‖ ^ 2 / (dist z₁ z₂ ^ 2 - r₁ ^ 2)) +
      (r₂ + ‖α₂‖ ^ 2 / r₂ - 2 * r₂ * (α₁ / (z₁ - z₂)).re +
        r₂ * ‖α₁‖ ^ 2 / (dist z₁ z₂ ^ 2 - r₂ ^ 2)) := by
  let Q : ℂ → ℂ := fun z => 1 + α₁ / (z - z₁) + α₂ / (z - z₂)
  set K : Set ℂ := closedBall z₁ r₁ ∪ closedBall z₂ r₂
  set d : ℝ := dist z₁ z₂
  have hQ_diff : DifferentiableOn ℂ Q Kᶜ := by
    have h1 : DifferentiableOn ℂ (fun z => α₁ / (z - z₁)) Kᶜ :=
      (differentiableOn_const _).div (differentiableOn_id.sub (differentiableOn_const _))
        fun z hz h0 => hz (Or.inl (sub_eq_zero.1 h0 ▸ mem_closedBall_self hr₁.le))
    have h2 : DifferentiableOn ℂ (fun z => α₂ / (z - z₂)) Kᶜ :=
      (differentiableOn_const _).div (differentiableOn_id.sub (differentiableOn_const _))
        fun z hz h0 => hz (Or.inr (sub_eq_zero.1 h0 ▸ mem_closedBall_self hr₂.le))
    exact ((differentiableOn_const 1).add h1).add h2
  have hQ_tend : Tendsto Q (cocompact ℂ) (𝓝 1) := by
    have hinv_sub : ∀ a c₀ : ℂ, Tendsto (fun z : ℂ => a / (z - c₀)) (cocompact ℂ) (𝓝 0) := by
      intro a c₀
      have h1 : Tendsto (fun z : ℂ => (a * z⁻¹) * (1 - c₀ * z⁻¹)⁻¹) (cocompact ℂ)
          (𝓝 ((a * 0) * (1 - c₀ * 0)⁻¹)) :=
        ((tendsto_const_nhds.mul tendsto_inv_cocompact)).mul
          (Tendsto.inv₀ (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_cocompact))
            (by simp))
      simp only [mul_zero, sub_zero, inv_one, mul_one] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_norm_ge_cocompact (‖c₀‖ + 1)] with z hz
      have hz0 : z ≠ 0 := by intro h; rw [h, norm_zero] at hz; linarith [norm_nonneg c₀]
      have hsub0 : z - c₀ ≠ 0 := by
        intro h; have : ‖z‖ = ‖c₀‖ := by rw [sub_eq_zero.1 h]
        linarith
      field_simp [hz0, hsub0]
    have hsum := ((tendsto_const_nhds (x := (1 : ℂ))).add (hinv_sub α₁ z₁)).add (hinv_sub α₂ z₂)
    simpa [Q] using hsum
  let E : ℝ → ℝ := fun ε =>
    ((r₁ + ε) + ‖α₁‖ ^ 2 / (r₁ + ε) + 2 * (r₁ + ε) * (α₂ / (z₁ - z₂)).re +
      (r₁ + ε) * ‖α₂‖ ^ 2 / (d ^ 2 - (r₁ + ε) ^ 2)) +
    ((r₂ + ε) + ‖α₂‖ ^ 2 / (r₂ + ε) - 2 * (r₂ + ε) * (α₁ / (z₁ - z₂)).re +
      (r₂ + ε) * ‖α₁‖ ^ 2 / (d ^ 2 - (r₂ + ε) ^ 2))
  refine csSup_le (admissibleValues_nonempty K) ?_
  rintro x ⟨f, c, hf, rfl⟩
  set δ : ℝ := (d - (r₁ + r₂)) / 2
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith
  have hle_eps : ∀ ε : ℝ, 0 < ε → ε < δ → ‖c‖ ≤ E ε := by
    intro ε hε_pos hε_lt
    set R₁ : ℝ := r₁ + ε
    set R₂ : ℝ := r₂ + ε
    have hR₁_pos : 0 < R₁ := by dsimp only [R₁]; linarith
    have hR₂_pos : 0 < R₂ := by dsimp only [R₂]; linarith
    have hR₁₂_lt : R₁ + R₂ < d := by dsimp only [R₁, R₂, δ] at hε_lt ⊢; linarith
    have hR₁_lt : R₁ < d := by linarith
    have hR₂_lt : R₂ < d := by linarith
    let zf : Fin 2 → ℂ := ![z₁, z₂]
    let rf : Fin 2 → ℝ := ![r₁, r₂]
    let Rf : Fin 2 → ℝ := ![R₁, R₂]
    have hK_sub : K ⊆ ⋃ j ∈ (Finset.univ : Finset (Fin 2)), closedBall (zf j) (rf j) := by
      intro z hz
      simp only [mem_iUnion, Finset.mem_univ, exists_true_left]
      rcases hz with h1 | h2
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
    have hfQ_diff : DifferentiableOn ℂ (fun z => f z * Q z ^ 2) Kᶜ :=
      hf.diff.mul (hQ_diff.pow 2)
    have hfQ_tend : Tendsto (fun z => z * (f z * Q z ^ 2)) (cocompact ℂ) (𝓝 c) := by
      have h1 : Tendsto (fun z => (z * f z) * Q z ^ 2) (cocompact ℂ) (𝓝 (c * 1 ^ 2)) :=
        hf.tendsto_infty.mul (hQ_tend.pow 2)
      simp only [one_pow, mul_one] at h1
      exact h1.congr fun z => by ring
    have hmc := multiHole_cauchy_tendsto_infty (Finset.univ : Finset (Fin 2)) zf rf Rf
      (fun j _ => by fin_cases j <;> simp [rf, hr₁.le, hr₂.le])
      (fun j _ => by fin_cases j <;> simp [rf, Rf, R₁, R₂, hε_pos])
      (fun i _ j _ hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · simpa [zf, Rf, d] using hR₁₂_lt
        · simpa [zf, Rf, dist_comm, add_comm, d] using hR₁₂_lt
        · exact absurd rfl hij)
      hK_sub hfQ_diff hfQ_tend
    rw [Fin.sum_univ_two] at hmc
    simp only [zf, Rf, Matrix.cons_val_zero, Matrix.cons_val_one] at hmc
    have hsp₁_sub : sphere z₁ R₁ ⊆ Kᶜ := fun ζ hζ hKζ => by
      have h1 : dist ζ z₁ = R₁ := hζ
      rcases hKζ with hcb₁ | hcb₂
      · have h2 : dist ζ z₁ ≤ r₁ := hcb₁; linarith
      · have h2 : dist ζ z₂ ≤ r₂ := hcb₂
        have htri : dist z₁ z₂ ≤ dist z₁ ζ + dist ζ z₂ := dist_triangle _ _ _
        rw [dist_comm z₁ ζ] at htri
        linarith
    have hsp₂_sub : sphere z₂ R₂ ⊆ Kᶜ := fun ζ hζ hKζ => by
      have h1 : dist ζ z₂ = R₂ := hζ
      rcases hKζ with hcb₁ | hcb₂
      · have h2 : dist ζ z₁ ≤ r₁ := hcb₁
        have htri : dist z₁ z₂ ≤ dist z₁ ζ + dist ζ z₂ := dist_triangle _ _ _
        rw [dist_comm z₁ ζ] at htri
        linarith
      · have h2 : dist ζ z₂ ≤ r₂ := hcb₂; linarith
    have hb₁ := norm_two_pi_i_inv_smul_circleIntegral_mul_sq_le hR₁_pos
      (hf.diff.mono hsp₁_sub).continuousOn (hQ_diff.mono hsp₁_sub).continuousOn
      (fun ζ hζ => hf.norm_le ζ (hsp₁_sub hζ))
    have hb₂ := norm_two_pi_i_inv_smul_circleIntegral_mul_sq_le hR₂_pos
      (hf.diff.mono hsp₂_sub).continuousOn (hQ_diff.mono hsp₂_sub).continuousOn
      (fun ζ hζ => hf.norm_le ζ (hsp₂_sub hζ))
    have hev₁ := garabedian_circle_energy_eval (z₁ := z₁) (z₂ := z₂) (α₁ := α₁) (α₂ := α₂)
      hR₁_pos hR₁_lt
    have hev₂ := garabedian_circle_energy_eval (z₁ := z₂) (z₂ := z₁) (α₁ := α₂) (α₂ := α₁)
      hR₂_pos (by rwa [dist_comm])
    have hQ_symm : (fun z => 1 + α₂ / (z - z₂) + α₁ / (z - z₁)) = Q := by
      funext z; simp only [Q]; ring
    rw [hQ_symm] at hev₂
    have hre_neg : (α₁ / (z₂ - z₁)).re = -(α₁ / (z₁ - z₂)).re := by
      have : α₁ / (z₂ - z₁) = -(α₁ / (z₁ - z₂)) := by
        rw [show z₂ - z₁ = -(z₁ - z₂) by ring, div_neg]
      rw [this, Complex.neg_re]
    rw [dist_comm z₂ z₁, hre_neg] at hev₂
    rw [hmc]
    calc
      ‖(2 * ↑π * I)⁻¹ • (∮ ζ in C(z₁, R₁), f ζ * Q ζ ^ 2) +
        (2 * ↑π * I)⁻¹ • (∮ ζ in C(z₂, R₂), f ζ * Q ζ ^ 2)‖
          ≤ ‖(2 * ↑π * I)⁻¹ • (∮ ζ in C(z₁, R₁), f ζ * Q ζ ^ 2)‖ +
            ‖(2 * ↑π * I)⁻¹ • (∮ ζ in C(z₂, R₂), f ζ * Q ζ ^ 2)‖ := norm_add_le _ _
      _ ≤ ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Q (z₁ + (R₁ : ℂ) * Complex.exp (θ * I))‖ ^ 2 * R₁) +
          ((2 * Real.pi)⁻¹ *
            ∫ θ in (0 : ℝ)..2 * Real.pi, ‖Q (z₂ + (R₂ : ℂ) * Complex.exp (θ * I))‖ ^ 2 * R₂) :=
            add_le_add hb₁ hb₂
      _ = E ε := by
            rw [hev₁, hev₂]
            simp only [E, R₁, R₂, d]
            ring
  have hE_cont : ContinuousAt E 0 := by
    have h1 : ContinuousAt (fun ε : ℝ => r₁ + ε) 0 := continuousAt_const.add continuousAt_id
    have h2 : ContinuousAt (fun ε : ℝ => r₂ + ε) 0 := continuousAt_const.add continuousAt_id
    have hr₁_ne : r₁ + 0 ≠ 0 := by linarith
    have hr₂_ne : r₂ + 0 ≠ 0 := by linarith
    have hd₁_ne : d ^ 2 - (r₁ + 0) ^ 2 ≠ 0 := by nlinarith
    have hd₂_ne : d ^ 2 - (r₂ + 0) ^ 2 ≠ 0 := by nlinarith
    exact (((h1.add (continuousAt_const.div h1 hr₁_ne)).add
        ((continuousAt_const.mul h1).mul continuousAt_const)).add
        ((h1.mul continuousAt_const).div (continuousAt_const.sub (h1.pow 2)) hd₁_ne)).add
      (((h2.add (continuousAt_const.div h2 hr₂_ne)).sub
        ((continuousAt_const.mul h2).mul continuousAt_const)).add
        ((h2.mul continuousAt_const).div (continuousAt_const.sub (h2.pow 2)) hd₂_ne))
  have hE_tend : Tendsto E (𝓝[>] 0) (𝓝 (E 0)) := hE_cont.tendsto.mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ‖c‖ ≤ E ε := by
    filter_upwards [Ioo_mem_nhdsGT hδ_pos] with ε hε
    exact hle_eps ε hε.1 hε.2
  have hle0 : ‖c‖ ≤ E 0 := ge_of_tendsto hE_tend hev
  simpa only [E, add_zero, d] using hle0

/-- **Unconditional Integral Garabedian Upper Bound for Two Disjoint Disks**:
For ANY two disjoint closed disks `closedBall z₁ r₁`, `closedBall z₂ r₂` and ANY `α₁ α₂ : ℂ`,
setting `Q z := 1 + α₁ / (z - z₁) + α₂ / (z - z₂)`,
`γ(D₁ ∪ D₂) ≤ (2π)⁻¹ * (∫_0^{2π} ‖Q(z₁ + r₁ e^{iθ})‖² r₁ dθ + ∫_0^{2π} ‖Q(z₂ + r₂ e^{iθ})‖² r₂ dθ)`. -/
theorem analyticCapacity_le_garabedian_energy_two_disks {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < dist z₁ z₂) (α₁ α₂ : ℂ) :
    let Q : ℂ → ℂ := fun z => 1 + α₁ / (z - z₁) + α₂ / (z - z₂)
    analyticCapacity (closedBall z₁ r₁ ∪ closedBall z₂ r₂) ≤
      (2 * Real.pi)⁻¹ *
        ((∫ θ in (0 : ℝ)..2 * Real.pi, ‖Q (z₁ + (r₁ : ℂ) * Complex.exp (θ * I))‖ ^ 2 * r₁) +
         (∫ θ in (0 : ℝ)..2 * Real.pi, ‖Q (z₂ + (r₂ : ℂ) * Complex.exp (θ * I))‖ ^ 2 * r₂)) := by
  intro Q
  have h1 := garabedian_circle_energy_eval (z₁ := z₁) (z₂ := z₂) (α₁ := α₁) (α₂ := α₂)
    hr₁ (by linarith)
  have h2 := garabedian_circle_energy_eval (z₁ := z₂) (z₂ := z₁) (α₁ := α₂) (α₂ := α₁)
    hr₂ (by rw [dist_comm]; linarith)
  have hQ_symm : (fun z => 1 + α₂ / (z - z₂) + α₁ / (z - z₁)) = Q := by
    funext z; simp only [Q]; ring
  rw [hQ_symm] at h2
  have hre_neg : (α₁ / (z₂ - z₁)).re = -(α₁ / (z₁ - z₂)).re := by
    have : α₁ / (z₂ - z₁) = -(α₁ / (z₁ - z₂)) := by
      rw [show z₂ - z₁ = -(z₁ - z₂) by ring, div_neg]
    rw [this, Complex.neg_re]
  rw [dist_comm z₂ z₁, hre_neg] at h2
  rw [mul_add, h1, h2]
  have halg := analyticCapacity_le_garabedian_algebraic_two_disks hr₁ hr₂ hdisj α₁ α₂
  linarith

/-- **Unconditional Quantitative Two-Disk Subadditivity**:
For ANY two disjoint closed disks `D₁ = closedBall z₁ r₁`, `D₂ = closedBall z₂ r₂`
(`0 < r₁`, `0 < r₂`, `r₁ + r₂ < d = dist z₁ z₂`),
`γ(D₁ ∪ D₂) ≤ r₁ + r₂ - (r₂² / (d² (r₁⁻¹ + r₂ / (d² - r₂²))) + r₁² / (d² (r₂⁻¹ + r₁ / (d² - r₁²))))`,
capturing the exact leading asymptotic subadditivity deficit `r₁ r₂ (r₁ + r₂) / d²` as `d → ∞`. -/
theorem two_disk_quantitative_subadditivity_unconditional {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < dist z₁ z₂) :
    analyticCapacity (closedBall z₁ r₁ ∪ closedBall z₂ r₂) ≤
      r₁ + r₂ -
        (r₂ ^ 2 / (dist z₁ z₂ ^ 2 * (r₁⁻¹ + r₂ / (dist z₁ z₂ ^ 2 - r₂ ^ 2))) +
         r₁ ^ 2 / (dist z₁ z₂ ^ 2 * (r₂⁻¹ + r₁ / (dist z₁ z₂ ^ 2 - r₁ ^ 2)))) := by
  set d : ℝ := dist z₁ z₂
  set w : ℂ := z₁ - z₂
  have hw_norm : ‖w‖ = d := (dist_eq_norm z₁ z₂).symm
  have hd_pos : 0 < d := by linarith
  have hw_ne : w ≠ 0 := norm_pos_iff.1 (hw_norm ▸ hd_pos)
  have hd₁_pos : 0 < d ^ 2 - r₁ ^ 2 := by nlinarith
  have hd₂_pos : 0 < d ^ 2 - r₂ ^ 2 := by nlinarith
  set A₁ : ℝ := r₁⁻¹ + r₂ / (d ^ 2 - r₂ ^ 2)
  set A₂ : ℝ := r₂⁻¹ + r₁ / (d ^ 2 - r₁ ^ 2)
  have hA₁_pos : 0 < A₁ := by positivity
  have hA₂_pos : 0 < A₂ := by positivity
  set t₁ : ℝ := r₂ / (A₁ * d ^ 2)
  set t₂ : ℝ := -(r₁ / (A₂ * d ^ 2))
  set α₁ : ℂ := (t₁ : ℂ) * w
  set α₂ : ℂ := (t₂ : ℂ) * w
  have hα₁_norm : ‖α₁‖ ^ 2 = t₁ ^ 2 * d ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm, mul_pow, sq_abs]
  have hα₂_norm : ‖α₂‖ ^ 2 = t₂ ^ 2 * d ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hw_norm, mul_pow, sq_abs]
  have hα₁_div : (α₁ / w).re = t₁ := by
    simp [α₁, mul_div_cancel_right₀ _ hw_ne]
  have hα₂_div : (α₂ / w).re = t₂ := by
    simp [α₂, mul_div_cancel_right₀ _ hw_ne]
  have hbd := analyticCapacity_le_garabedian_algebraic_two_disks hr₁ hr₂ hdisj α₁ α₂
  refine le_trans hbd (le_of_eq ?_)
  change (r₁ + ‖α₁‖ ^ 2 / r₁ + 2 * r₁ * (α₂ / w).re + r₁ * ‖α₂‖ ^ 2 / (d ^ 2 - r₁ ^ 2)) +
      (r₂ + ‖α₂‖ ^ 2 / r₂ - 2 * r₂ * (α₁ / w).re + r₂ * ‖α₁‖ ^ 2 / (d ^ 2 - r₂ ^ 2)) =
      r₁ + r₂ - (r₂ ^ 2 / (d ^ 2 * A₁) + r₁ ^ 2 / (d ^ 2 * A₂))
  rw [hα₁_norm, hα₂_norm, hα₁_div, hα₂_div]
  have hq₁ : (t₁ ^ 2 * d ^ 2) / r₁ + r₂ * (t₁ ^ 2 * d ^ 2) / (d ^ 2 - r₂ ^ 2) - 2 * r₂ * t₁ =
      -(r₂ ^ 2 / (d ^ 2 * A₁)) := by
    have hfactor : (t₁ ^ 2 * d ^ 2) / r₁ + r₂ * (t₁ ^ 2 * d ^ 2) / (d ^ 2 - r₂ ^ 2) =
        A₁ * d ^ 2 * t₁ ^ 2 := by
      simp only [A₁, div_eq_mul_inv]; ring
    rw [hfactor]
    simp only [t₁]
    field_simp [hA₁_pos.ne', hd_pos.ne']
    ring
  have hq₂ : (t₂ ^ 2 * d ^ 2) / r₂ + r₁ * (t₂ ^ 2 * d ^ 2) / (d ^ 2 - r₁ ^ 2) + 2 * r₁ * t₂ =
      -(r₁ ^ 2 / (d ^ 2 * A₂)) := by
    have hfactor : (t₂ ^ 2 * d ^ 2) / r₂ + r₁ * (t₂ ^ 2 * d ^ 2) / (d ^ 2 - r₁ ^ 2) =
        A₂ * d ^ 2 * t₂ ^ 2 := by
      simp only [A₂, div_eq_mul_inv]; ring
    rw [hfactor]
    simp only [t₂]
    field_simp [hA₂_pos.ne', hd_pos.ne']
    ring
  linarith

/-- **Unconditional Strict Two-Disk Subadditivity**:
For ANY two disjoint closed disks `D₁ = closedBall z₁ r₁`, `D₂ = closedBall z₂ r₂`
(`0 < r₁`, `0 < r₂`, `r₁ + r₂ < dist z₁ z₂`),
`γ(D₁ ∪ D₂) < γ(D₁) + γ(D₂)`. -/
theorem two_disk_strict_subadditivity_unconditional {z₁ z₂ : ℂ} {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < dist z₁ z₂) :
    analyticCapacity (closedBall z₁ r₁ ∪ closedBall z₂ r₂) <
      analyticCapacity (closedBall z₁ r₁) + analyticCapacity (closedBall z₂ r₂) := by
  rw [analyticCapacity_closedBall z₁ hr₁.le, analyticCapacity_closedBall z₂ hr₂.le]
  have hq := two_disk_quantitative_subadditivity_unconditional hr₁ hr₂ hdisj
  have hd_pos : 0 < dist z₁ z₂ := by linarith
  have hd₁_pos : 0 < dist z₁ z₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hd₂_pos : 0 < dist z₁ z₂ ^ 2 - r₂ ^ 2 := by nlinarith
  have hgap_pos :
      0 < r₂ ^ 2 / (dist z₁ z₂ ^ 2 * (r₁⁻¹ + r₂ / (dist z₁ z₂ ^ 2 - r₂ ^ 2))) +
          r₁ ^ 2 / (dist z₁ z₂ ^ 2 * (r₂⁻¹ + r₁ / (dist z₁ z₂ ^ 2 - r₁ ^ 2))) := by
    positivity
  linarith

/-!
## Section 3: Elementary Weighted Exponential Hardy Inequality (Manuscript §7.1)
-/

/-- The Hardy polynomial `P_k(y) = (k - 1) y^{k+1} - (k + 1) y^k + (k + 2) y - k`
from Manuscript §7.1 (Theorem 7.1). -/
def hardyPoly (k : ℕ) (y : ℝ) : ℝ :=
  ((k : ℝ) - 1) * y ^ (k + 1) - ((k : ℝ) + 1) * y ^ k + ((k : ℝ) + 2) * y - (k : ℝ)

/-- Elementary geometric sum identity `(y - 1) * ∑_{j=1}^{k-1} y^j = y^k - y` for `1 ≤ k`. -/
private lemma sub_one_mul_sum_Ico_pow {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    (y - 1) * ∑ j ∈ Finset.Ico 1 k, y ^ j = y ^ k - y := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top hm, mul_add, ih]
    ring

/-- **Exact Positivity Factorization of `P_k(y)`**:
For every `k ≥ 1` and `y : ℝ`,
`P_k(y) = (y - 1) + (y - 1) * ∑_{j=1}^{k-1} (y^j - 1)(y^{k-j} - 1)`. -/
theorem hardyPoly_eq_sum_pos_factors {k : ℕ} (hk : 1 ≤ k) (y : ℝ) :
    hardyPoly k y =
      (y - 1) + (y - 1) * ∑ j ∈ Finset.Ico 1 k, (y ^ j - 1) * (y ^ (k - j) - 1) := by
  have hrev : ∑ j ∈ Finset.Ico 1 k, y ^ (k - j) = ∑ j ∈ Finset.Ico 1 k, y ^ j := by
    refine Finset.sum_nbij (fun j => k - j) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      omega
    · intro a ha b hb hab
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at hab
      omega
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_Ico] at hj
      exact ⟨k - j, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
    · intro j _
      rfl
  have hexp : ∑ j ∈ Finset.Ico 1 k, (y ^ j - 1) * (y ^ (k - j) - 1) =
      ((k : ℝ) - 1) * (y ^ k + 1) - 2 * ∑ j ∈ Finset.Ico 1 k, y ^ j := by
    have hterm : ∑ j ∈ Finset.Ico 1 k, (y ^ j - 1) * (y ^ (k - j) - 1) =
        ∑ j ∈ Finset.Ico 1 k, ((y ^ k + 1) - y ^ j - y ^ (k - j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_Ico] at hj
      have hpow : y ^ j * y ^ (k - j) = y ^ k := by
        rw [← pow_add, Nat.add_sub_of_le (le_of_lt hj.2)]
      linear_combination hpow
    rw [hterm, Finset.sum_sub_distrib, Finset.sum_sub_distrib, hrev, Finset.sum_const,
      Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hk, Nat.cast_one]
    ring
  rw [hexp, mul_sub,
    show (y - 1) * (2 * ∑ j ∈ Finset.Ico 1 k, y ^ j) =
      2 * ((y - 1) * ∑ j ∈ Finset.Ico 1 k, y ^ j) by ring,
    sub_one_mul_sum_Ico_pow hk y]
  simp only [hardyPoly]
  ring

/-- **Lower Bound `P_k(y) ≥ y - 1`** for all `k ≥ 1` and `y ≥ 1` (Manuscript §7.1). -/
theorem hardyPoly_ge_sub_one {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 1 ≤ y) :
    y - 1 ≤ hardyPoly k y := by
  rw [hardyPoly_eq_sum_pos_factors hk y]
  have hsum_nonneg : 0 ≤ ∑ j ∈ Finset.Ico 1 k, (y ^ j - 1) * (y ^ (k - j) - 1) := by
    refine Finset.sum_nonneg fun j _ => ?_
    have h1 : 0 ≤ y ^ j - 1 := sub_nonneg.2 (one_le_pow₀ hy)
    have h2 : 0 ≤ y ^ (k - j) - 1 := sub_nonneg.2 (one_le_pow₀ hy)
    exact mul_nonneg h1 h2
  nlinarith

/-- **Strict Positivity `P_k(y) > 0`** for all `k ≥ 1` and `y > 1`. -/
theorem hardyPoly_pos {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 1 < y) :
    0 < hardyPoly k y := by
  linarith [hardyPoly_ge_sub_one hk hy.le]

/-- Boundary value `P_k(1) = 0` (Manuscript §7.1). -/
theorem hardyPoly_one (k : ℕ) : hardyPoly k 1 = 0 := by
  simp only [hardyPoly, one_pow, mul_one]
  ring

/-- Explicit first derivative of `P_k` (Manuscript §7.1). -/
theorem hasDerivAt_hardyPoly (k : ℕ) (y : ℝ) :
    HasDerivAt (hardyPoly k)
      (((k : ℝ) - 1) * ((k : ℝ) + 1) * y ^ k - ((k : ℝ) + 1) * (k : ℝ) * y ^ (k - 1) +
        ((k : ℝ) + 2)) y := by
  unfold hardyPoly
  have h1 : HasDerivAt (fun x : ℝ => ((k : ℝ) - 1) * x ^ (k + 1))
      (((k : ℝ) - 1) * (((k + 1 : ℕ) : ℝ) * y ^ k)) y :=
    (hasDerivAt_pow (k + 1) y).const_mul ((k : ℝ) - 1)
  have h2 : HasDerivAt (fun x : ℝ => ((k : ℝ) + 1) * x ^ k)
      (((k : ℝ) + 1) * ((k : ℝ) * y ^ (k - 1))) y :=
    (hasDerivAt_pow k y).const_mul ((k : ℝ) + 1)
  have h3 : HasDerivAt (fun x : ℝ => ((k : ℝ) + 2) * x) (((k : ℝ) + 2) * 1) y :=
    (hasDerivAt_id y).const_mul ((k : ℝ) + 2)
  have h4 : HasDerivAt (fun _ : ℝ => (k : ℝ)) 0 y := hasDerivAt_const y _
  convert ((h1.sub h2).add h3).sub h4 using 1
  push_cast
  ring

/-- Slope at `y = 1`: `P_k'(1) = 1 > 0` for all `k ≥ 1` (Manuscript §7.1). -/
theorem hasDerivAt_hardyPoly_at_one (k : ℕ) :
    HasDerivAt (hardyPoly k) 1 1 := by
  convert hasDerivAt_hardyPoly k 1 using 1
  simp only [one_pow, mul_one]
  ring

/-- Explicit second derivative `P_k''(y) = k (k² - 1) y^{k-2} (y - 1)` for `k ≥ 2`
(Manuscript §7.1), showing convexity on `[1, ∞)`. -/
theorem hasDerivAt_second_hardyPoly {k : ℕ} (hk : 2 ≤ k) (y : ℝ) :
    HasDerivAt (deriv (hardyPoly k))
      ((k : ℝ) * ((k : ℝ) ^ 2 - 1) * y ^ (k - 2) * (y - 1)) y := by
  have hfun : deriv (hardyPoly k) = fun x : ℝ =>
      ((k : ℝ) - 1) * ((k : ℝ) + 1) * x ^ k - ((k : ℝ) + 1) * (k : ℝ) * x ^ (k - 1) +
        ((k : ℝ) + 2) := by
    funext x
    exact (hasDerivAt_hardyPoly k x).deriv
  rw [hfun]
  have h1 : HasDerivAt (fun x : ℝ => ((k : ℝ) - 1) * ((k : ℝ) + 1) * x ^ k)
      (((k : ℝ) - 1) * ((k : ℝ) + 1) * ((k : ℝ) * y ^ (k - 1))) y :=
    (hasDerivAt_pow k y).const_mul _
  have h2 : HasDerivAt (fun x : ℝ => ((k : ℝ) + 1) * (k : ℝ) * x ^ (k - 1))
      (((k : ℝ) + 1) * (k : ℝ) * (((k - 1 : ℕ) : ℝ) * y ^ (k - 1 - 1))) y :=
    (hasDerivAt_pow (k - 1) y).const_mul _
  have h3 : HasDerivAt (fun _ : ℝ => ((k : ℝ) + 2)) 0 y := hasDerivAt_const y _
  convert (h1.sub h2).add h3 using 1
  have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hsub2 : k - 1 - 1 = k - 2 := by omega
  have hpow : y ^ (k - 1) = y ^ (k - 2) * y := by
    rw [← pow_succ, show k - 2 + 1 = k - 1 by omega]
  rw [hsub1, hsub2, hpow]
  ring

/-- Weight `D_k = 2 k (y^k - y^{-k})` in the weighted exponential Hardy inequality. -/
def hardyD (y : ℝ) (k : ℕ) : ℝ :=
  2 * (k : ℝ) * (y ^ k - (y ^ k)⁻¹)

/-- Auxiliary telescoping weight `u_k = 2 (y^k - 1)` (`u_0 = 0`). -/
def hardyU (y : ℝ) (k : ℕ) : ℝ :=
  2 * (y ^ k - 1)

/-- Weight `w_k = y^k - y^{k-1}` in the weighted exponential Hardy inequality. -/
def hardyW (y : ℝ) (k : ℕ) : ℝ :=
  y ^ k - y ^ (k - 1)

/-- Exact positive Hardy weight `y^{k-1} P_k(y) / ((k + 1) y^k + k)`. -/
def hardyCoeff (y : ℝ) (k : ℕ) : ℝ :=
  y ^ (k - 1) * hardyPoly k y / (((k : ℝ) + 1) * y ^ k + (k : ℝ))

lemma hardyD_pos {y : ℝ} (hy : 1 < y) {k : ℕ} (hk : 1 ≤ k) : 0 < hardyD y k := by
  simp only [hardyD]
  have hpow : 1 < y ^ k := one_lt_pow₀ hy (by omega)
  have hinv : (y ^ k)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hpow
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  nlinarith

lemma hardyU_pos {y : ℝ} (hy : 1 < y) {k : ℕ} (hk : 1 ≤ k) : 0 < hardyU y k := by
  simp only [hardyU]
  have hpow : 1 < y ^ k := one_lt_pow₀ hy (by omega)
  linarith

lemma hardyU_zero (y : ℝ) : hardyU y 0 = 0 := by
  simp [hardyU]

lemma hardyW_pos {y : ℝ} (hy : 1 < y) {k : ℕ} (hk : 1 ≤ k) : 0 < hardyW y k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  simp only [hardyW, Nat.succ_sub_one, pow_succ]
  have hpow : 0 < y ^ m := pow_pos (by linarith) m
  nlinarith

lemma hardyCoeff_pos {y : ℝ} (hy : 1 < y) {k : ℕ} (hk : 1 ≤ k) : 0 < hardyCoeff y k := by
  simp only [hardyCoeff]
  have h1 : 0 < y ^ (k - 1) := pow_pos (by linarith) _
  have h2 : 0 < hardyPoly k y := hardyPoly_pos hk hy
  have h3 : 0 < ((k : ℝ) + 1) * y ^ k + (k : ℝ) := by
    have : 0 < y ^ k := pow_pos (by linarith) _
    positivity
  exact div_pos (mul_pos h1 h2) h3

/-- Completing-the-square inequality:
for `D > 0`, `u > 0`, `D u / (D + u) a² - u b² ≤ D (a - b)²`. -/
lemma hardy_completing_square {D u : ℝ} (hD : 0 < D) (hu : 0 < u) (a b : ℝ) :
    D * u / (D + u) * a ^ 2 - u * b ^ 2 ≤ D * (a - b) ^ 2 := by
  have hDu : 0 < D + u := by linarith
  have hid : D * (a - b) ^ 2 - (D * u / (D + u) * a ^ 2 - u * b ^ 2) =
      (D * a - (D + u) * b) ^ 2 / (D + u) := by
    field_simp [hDu.ne']
    ring
  have hnonneg : 0 ≤ (D * a - (D + u) * b) ^ 2 / (D + u) :=
    div_nonneg (sq_nonneg _) hDu.le
  linarith

/-- **Exact Rational Coefficient Identity (Manuscript §7.1)**:
`D_k u_k / (D_k + u_k) - u_{k-1} - w_k = y^{k-1} P_k(y) / ((k + 1) y^k + k)`
for all `k ≥ 1` and `y > 1`. -/
theorem hardy_coeff_identity {k : ℕ} (hk : 1 ≤ k) {y : ℝ} (hy : 1 < y) :
    hardyD y k * hardyU y k / (hardyD y k + hardyU y k) - hardyU y (k - 1) - hardyW y k =
      hardyCoeff y k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Nat.succ_eq_add_one]
  set K : ℝ := ((m + 1 : ℕ) : ℝ)
  set Y : ℝ := y ^ (m + 1)
  have hy_pos : 0 < y := by linarith
  have hY_gt : 1 < Y := one_lt_pow₀ hy (Nat.succ_ne_zero m)
  have hY_ne : Y ≠ 0 := (lt_trans zero_lt_one hY_gt).ne'
  have hY1_ne : Y - 1 ≠ 0 := sub_ne_zero.2 hY_gt.ne'
  have hden_ne : (K + 1) * Y + K ≠ 0 := by positivity
  have hDU_eq : hardyD y (m + 1) + hardyU y (m + 1) =
      2 * (Y - 1) * ((K + 1) * Y + K) / Y := by
    simp only [hardyD, hardyU, K, Y]
    field_simp [hY_ne]
    ring
  have hnum_eq : hardyD y (m + 1) * hardyU y (m + 1) =
      4 * K * (Y - 1) * (Y ^ 2 - 1) / Y := by
    simp only [hardyD, hardyU, K, Y]
    field_simp [hY_ne]
    ring
  have hfrac : hardyD y (m + 1) * hardyU y (m + 1) / (hardyD y (m + 1) + hardyU y (m + 1)) =
      2 * K * (Y ^ 2 - 1) / ((K + 1) * Y + K) := by
    rw [hnum_eq, hDU_eq]
    field_simp [hY_ne, hY1_ne, hden_ne]
    ring
  rw [hfrac]
  simp only [hardyU, hardyW, hardyCoeff, hardyPoly, Nat.add_sub_cancel]
  change 2 * K * (Y ^ 2 - 1) / ((K + 1) * Y + K) - 2 * (y ^ m - 1) - (Y - y ^ m) =
    y ^ m * ((K - 1) * y ^ (m + 1 + 1) - (K + 1) * Y + (K + 2) * y - K) / ((K + 1) * Y + K)
  have hY_pow : Y = y ^ m * y := pow_succ y m
  have hY2_pow : y ^ (m + 1 + 1) = y ^ m * y ^ 2 := by rw [pow_succ, pow_succ]; ring
  rw [eq_div_iff hden_ne, sub_mul, sub_mul, div_mul_cancel₀ _ hden_ne, hY2_pow, hY_pow]
  ring

/-- Finite telescoping weighted exponential Hardy inequality for every `N : ℕ`. -/
theorem weighted_exponential_hardy_finite {y : ℝ} (hy : 1 < y) (S : ℕ → ℝ) (N : ℕ) :
    (∑ k ∈ Finset.range N, hardyCoeff y (k + 1) * (S (k + 1)) ^ 2) -
      hardyU y N * (S (N + 1)) ^ 2 ≤
    (∑ k ∈ Finset.range N, hardyD y (k + 1) * (S (k + 1) - S (k + 2)) ^ 2) -
      (∑ k ∈ Finset.range N, hardyW y (k + 1) * (S (k + 1)) ^ 2) := by
  induction N with
  | zero =>
    simp [hardyU_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
    have hcs := hardy_completing_square (hardyD_pos hy (Nat.succ_pos n))
      (hardyU_pos hy (Nat.succ_pos n)) (S (n + 1)) (S (n + 2))
    have hid := hardy_coeff_identity (k := n + 1) (Nat.succ_pos n) hy
    simp only [Nat.add_sub_cancel] at hid
    have hstep :
        hardyCoeff y (n + 1) * (S (n + 1)) ^ 2 - hardyU y (n + 1) * (S (n + 2)) ^ 2 +
          hardyU y n * (S (n + 1)) ^ 2 ≤
        hardyD y (n + 1) * (S (n + 1) - S (n + 2)) ^ 2 -
          hardyW y (n + 1) * (S (n + 1)) ^ 2 := by
      rw [← hid]
      nlinarith
    linarith

/-- **Weighted Exponential Hardy Inequality (Infinite Series Form, Manuscript §7.1)**:
For any `y > 1` and sequence `S : ℕ → ℝ` with summable `D_{k+1} (S_{k+1} - S_{k+2})²`,
summable `w_{k+1} S_{k+1}²`, and vanishing boundary term `u_N S_{N+1}² → 0`:
1. The weighted series `∑_{k=0}^∞ (y^k P_{k+1}(y) / ((k+2) y^{k+1} + k+1)) S_{k+1}²` is summable.
2. Its sum is bounded above by
   `∑_{k=0}^∞ D_{k+1} (S_{k+1} - S_{k+2})² - ∑_{k=0}^∞ w_{k+1} S_{k+1}²`. -/
theorem weighted_exponential_hardy_ineq {y : ℝ} (hy : 1 < y) {S : ℕ → ℝ}
    (hD_sum : Summable fun k : ℕ => hardyD y (k + 1) * (S (k + 1) - S (k + 2)) ^ 2)
    (hW_sum : Summable fun k : ℕ => hardyW y (k + 1) * (S (k + 1)) ^ 2)
    (hbdry : Tendsto (fun N : ℕ => hardyU y N * (S (N + 1)) ^ 2) atTop (𝓝 0)) :
    Summable (fun k : ℕ => hardyCoeff y (k + 1) * (S (k + 1)) ^ 2) ∧
    (∑' k : ℕ, hardyCoeff y (k + 1) * (S (k + 1)) ^ 2) ≤
      (∑' k : ℕ, hardyD y (k + 1) * (S (k + 1) - S (k + 2)) ^ 2) -
      (∑' k : ℕ, hardyW y (k + 1) * (S (k + 1)) ^ 2) := by
  set T : ℝ := (∑' k : ℕ, hardyD y (k + 1) * (S (k + 1) - S (k + 2)) ^ 2) -
    (∑' k : ℕ, hardyW y (k + 1) * (S (k + 1)) ^ 2)
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ hardyCoeff y (k + 1) * (S (k + 1)) ^ 2 := fun k =>
    mul_nonneg (hardyCoeff_pos hy (Nat.succ_pos k)).le (sq_nonneg _)
  -- Upper bound on every partial sum of `hardyCoeff y (k + 1) * (S (k + 1)) ^ 2` by `T`
  have hpartial_le : ∀ M : ℕ,
      (∑ k ∈ Finset.range M, hardyCoeff y (k + 1) * (S (k + 1)) ^ 2) ≤ T := by
    intro M
    have hRHS_tend : Tendsto (fun N : ℕ =>
        (∑ k ∈ Finset.range N, hardyD y (k + 1) * (S (k + 1) - S (k + 2)) ^ 2) -
        (∑ k ∈ Finset.range N, hardyW y (k + 1) * (S (k + 1)) ^ 2) +
        hardyU y N * (S (N + 1)) ^ 2) atTop (𝓝 (T + 0)) :=
      (hD_sum.hasSum.tendsto_sum_nat.sub hW_sum.hasSum.tendsto_sum_nat).add hbdry
    rw [add_zero] at hRHS_tend
    refine ge_of_tendsto hRHS_tend ?_
    filter_upwards [eventually_ge_atTop M] with N hMN
    have hmono : (∑ k ∈ Finset.range M, hardyCoeff y (k + 1) * (S (k + 1)) ^ 2) ≤
        ∑ k ∈ Finset.range N, hardyCoeff y (k + 1) * (S (k + 1)) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) fun k _ _ => hterm_nonneg k
    have hfin := weighted_exponential_hardy_finite hy S N
    linarith
  have hsum : Summable (fun k : ℕ => hardyCoeff y (k + 1) * (S (k + 1)) ^ 2) :=
    summable_of_sum_range_le hterm_nonneg hpartial_le
  refine ⟨hsum, ?_⟩
  exact le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall hpartial_le)

/-- Strict positivity corollary of the weighted exponential Hardy inequality whenever `S 1 ≠ 0`. -/
theorem weighted_exponential_hardy_strict_pos {y : ℝ} (hy : 1 < y) {S : ℕ → ℝ}
    (hS1 : S 1 ≠ 0)
    (hD_sum : Summable fun k : ℕ => hardyD y (k + 1) * (S (k + 1) - S (k + 2)) ^ 2)
    (hW_sum : Summable fun k : ℕ => hardyW y (k + 1) * (S (k + 1)) ^ 2)
    (hbdry : Tendsto (fun N : ℕ => hardyU y N * (S (N + 1)) ^ 2) atTop (𝓝 0)) :
    0 < (∑' k : ℕ, hardyD y (k + 1) * (S (k + 1) - S (k + 2)) ^ 2) -
        (∑' k : ℕ, hardyW y (k + 1) * (S (k + 1)) ^ 2) := by
  obtain ⟨hsum, hle⟩ := weighted_exponential_hardy_ineq hy hD_sum hW_sum hbdry
  have h0_pos : 0 < hardyCoeff y 1 * (S 1) ^ 2 :=
    mul_pos (hardyCoeff_pos hy le_rfl) (sq_pos_of_ne_zero hS1)
  have h0_le : hardyCoeff y 1 * (S 1) ^ 2 ≤ ∑' k : ℕ, hardyCoeff y (k + 1) * (S (k + 1)) ^ 2 :=
    hsum.le_tsum 0 fun k _ => mul_nonneg (hardyCoeff_pos hy (Nat.succ_pos k)).le (sq_nonneg _)
  linarith

/-!
## Section 4: Two-Disk Coaxal Mobius-Annulus Geometry, Exact Annulus Garabedian Series,
## Parseval Identities, and Elementary Proof of Theorem 7.1 (§7.1)
-/

/-! ### 4A: Coaxal Mobius-Annulus Geometry -/

/-- Radical-axis midpoint `s = (d² + r₁² - r₂²) / (2 d)` for `D₁ = closedBall 0 r₁`,
`D₂ = closedBall d r₂`. -/
def coaxalS (r₁ r₂ d : ℝ) : ℝ :=
  (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d)

/-- Coaxal half-focal distance `c = √(s² - r₁²) > 0`. -/
def coaxalC (r₁ r₂ d : ℝ) : ℝ :=
  Real.sqrt ((coaxalS r₁ r₂ d) ^ 2 - r₁ ^ 2)

/-- First coaxal limiting point `x₁ = s - c`. -/
def coaxalX1 (r₁ r₂ d : ℝ) : ℝ :=
  coaxalS r₁ r₂ d - coaxalC r₁ r₂ d

/-- Second coaxal limiting point `x₂ = s + c`. -/
def coaxalX2 (r₁ r₂ d : ℝ) : ℝ :=
  coaxalS r₁ r₂ d + coaxalC r₁ r₂ d

/-- Inner conformal modulus parameter `α = arsinh(c / r₁) > 0`. -/
def coaxalAlpha (r₁ r₂ d : ℝ) : ℝ :=
  Real.arsinh (coaxalC r₁ r₂ d / r₁)

/-- Outer conformal modulus parameter `β = arsinh(c / r₂) > 0`. -/
def coaxalBeta (r₁ r₂ d : ℝ) : ℝ :=
  Real.arsinh (coaxalC r₁ r₂ d / r₂)

/-- Half-sum parameter `τ = (α + β) / 2 > 0`. -/
def coaxalTau (r₁ r₂ d : ℝ) : ℝ :=
  (coaxalAlpha r₁ r₂ d + coaxalBeta r₁ r₂ d) / 2

/-- The coaxal Mobius map `w(z) = (z - x₁) / (z - x₂)` sending `ℂ̂ \ (D₁ ∪ D₂)` onto
the concentric annulus `{e^{-α} < |w| < e^β}` with `w(∞) = 1`. -/
def coaxalMobius (r₁ r₂ d : ℝ) (z : ℂ) : ℂ :=
  (z - (coaxalX1 r₁ r₂ d : ℂ)) / (z - (coaxalX2 r₁ r₂ d : ℂ))

lemma coaxal_discriminant_eq {r₁ r₂ d : ℝ} (hd : d ≠ 0) :
    (coaxalS r₁ r₂ d) ^ 2 - r₁ ^ 2 =
      (d - r₁ - r₂) * (d - r₁ + r₂) * (d + r₁ - r₂) * (d + r₁ + r₂) / (4 * d ^ 2) := by
  simp only [coaxalS]
  field_simp [hd]
  ring

lemma coaxal_discriminant_pos {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : r₁ + r₂ < d) : 0 < (coaxalS r₁ r₂ d) ^ 2 - r₁ ^ 2 := by
  have hd : 0 < d := by linarith
  rw [coaxal_discriminant_eq hd.ne']
  have h1 : 0 < d - r₁ - r₂ := by linarith
  have h2 : 0 < d - r₁ + r₂ := by linarith
  have h3 : 0 < d + r₁ - r₂ := by linarith
  have h4 : 0 < d + r₁ + r₂ := by linarith
  positivity

lemma coaxalC_pos {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    0 < coaxalC r₁ r₂ d :=
  Real.sqrt_pos.2 (coaxal_discriminant_pos hr₁ hr₂ hdisj)

lemma coaxalC_sq {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    (coaxalC r₁ r₂ d) ^ 2 = (coaxalS r₁ r₂ d) ^ 2 - r₁ ^ 2 :=
  Real.sq_sqrt (coaxal_discriminant_pos hr₁ hr₂ hdisj).le

lemma coaxalS_gt_r1 {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    r₁ < coaxalS r₁ r₂ d := by
  have hd : 0 < d := by linarith
  simp only [coaxalS]
  rw [lt_div_iff₀ (by positivity : 0 < 2 * d)]
  nlinarith

lemma coaxal_d_sub_S_gt_r2 {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    r₂ < d - coaxalS r₁ r₂ d := by
  have hd : 0 < d := by linarith
  simp only [coaxalS]
  have h : d - (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / (2 * d) = (d ^ 2 + r₂ ^ 2 - r₁ ^ 2) / (2 * d) := by
    field_simp [hd.ne']; ring
  rw [h, lt_div_iff₀ (by positivity : 0 < 2 * d)]
  nlinarith

lemma coaxalX1_add_X2 (r₁ r₂ d : ℝ) :
    coaxalX1 r₁ r₂ d + coaxalX2 r₁ r₂ d = (d ^ 2 + r₁ ^ 2 - r₂ ^ 2) / d := by
  simp only [coaxalX1, coaxalX2, coaxalS]
  ring

lemma coaxalX1_mul_X2 {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    coaxalX1 r₁ r₂ d * coaxalX2 r₁ r₂ d = r₁ ^ 2 := by
  simp only [coaxalX1, coaxalX2]
  have hcs := coaxalC_sq hr₁ hr₂ hdisj
  linarith [show (coaxalS r₁ r₂ d - coaxalC r₁ r₂ d) * (coaxalS r₁ r₂ d + coaxalC r₁ r₂ d) =
    (coaxalS r₁ r₂ d) ^ 2 - (coaxalC r₁ r₂ d) ^ 2 by ring]

lemma coaxal_d_sub_X1_mul_d_sub_X2 {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : r₁ + r₂ < d) :
    (d - coaxalX1 r₁ r₂ d) * (d - coaxalX2 r₁ r₂ d) = r₂ ^ 2 := by
  have hd : d ≠ 0 := by linarith
  have hsum := coaxalX1_add_X2 r₁ r₂ d
  have hprod := coaxalX1_mul_X2 hr₁ hr₂ hdisj
  have hexp : (d - coaxalX1 r₁ r₂ d) * (d - coaxalX2 r₁ r₂ d) =
      d ^ 2 - d * (coaxalX1 r₁ r₂ d + coaxalX2 r₁ r₂ d) +
      coaxalX1 r₁ r₂ d * coaxalX2 r₁ r₂ d := by ring
  rw [hexp, hsum, hprod]
  field_simp [hd]
  ring

lemma coaxalX1_pos {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    0 < coaxalX1 r₁ r₂ d := by
  have hs := coaxalS_gt_r1 hr₁ hr₂ hdisj
  have hc := coaxalC_pos hr₁ hr₂ hdisj
  have hcs := coaxalC_sq hr₁ hr₂ hdisj
  have hlt : coaxalC r₁ r₂ d < coaxalS r₁ r₂ d := by nlinarith
  simp only [coaxalX1]; linarith

lemma coaxalX2_pos {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    0 < coaxalX2 r₁ r₂ d := by
  have hs := coaxalS_gt_r1 hr₁ hr₂ hdisj
  have hc := coaxalC_pos hr₁ hr₂ hdisj
  simp only [coaxalX2]; linarith

lemma coaxalAlpha_pos {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    0 < coaxalAlpha r₁ r₂ d := by
  simp only [coaxalAlpha]
  rw [← Real.sinh_strictMono.lt_iff_lt, Real.sinh_zero, Real.sinh_arsinh]
  exact div_pos (coaxalC_pos hr₁ hr₂ hdisj) hr₁

lemma coaxalBeta_pos {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    0 < coaxalBeta r₁ r₂ d := by
  simp only [coaxalBeta]
  rw [← Real.sinh_strictMono.lt_iff_lt, Real.sinh_zero, Real.sinh_arsinh]
  exact div_pos (coaxalC_pos hr₁ hr₂ hdisj) hr₂

lemma coaxalTau_pos {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    0 < coaxalTau r₁ r₂ d := by
  simp only [coaxalTau]
  linarith [coaxalAlpha_pos hr₁ hr₂ hdisj, coaxalBeta_pos hr₁ hr₂ hdisj]

lemma sinh_coaxalAlpha (r₁ r₂ d : ℝ) :
    Real.sinh (coaxalAlpha r₁ r₂ d) = coaxalC r₁ r₂ d / r₁ :=
  Real.sinh_arsinh _

lemma sinh_coaxalBeta (r₁ r₂ d : ℝ) :
    Real.sinh (coaxalBeta r₁ r₂ d) = coaxalC r₁ r₂ d / r₂ :=
  Real.sinh_arsinh _

lemma cosh_coaxalAlpha {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    Real.cosh (coaxalAlpha r₁ r₂ d) = coaxalS r₁ r₂ d / r₁ := by
  simp only [coaxalAlpha, Real.cosh_arsinh]
  have h1 : 1 + (coaxalC r₁ r₂ d / r₁) ^ 2 = (coaxalS r₁ r₂ d / r₁) ^ 2 := by
    rw [div_pow, coaxalC_sq hr₁ hr₂ hdisj, div_pow]
    field_simp [hr₁.ne']
    ring
  rw [h1]
  have hs_pos : 0 < coaxalS r₁ r₂ d / r₁ :=
    div_pos (lt_trans hr₁ (coaxalS_gt_r1 hr₁ hr₂ hdisj)) hr₁
  exact Real.sqrt_sq hs_pos.le

lemma cosh_coaxalBeta {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    Real.cosh (coaxalBeta r₁ r₂ d) = (d - coaxalS r₁ r₂ d) / r₂ := by
  simp only [coaxalBeta, Real.cosh_arsinh]
  have hd : d ≠ 0 := by linarith
  have hcs2 : (d - coaxalS r₁ r₂ d) ^ 2 - r₂ ^ 2 = (coaxalS r₁ r₂ d) ^ 2 - r₁ ^ 2 := by
    simp only [coaxalS]
    field_simp [hd]
    ring
  have h1 : 1 + (coaxalC r₁ r₂ d / r₂) ^ 2 = ((d - coaxalS r₁ r₂ d) / r₂) ^ 2 := by
    rw [div_pow, coaxalC_sq hr₁ hr₂ hdisj, ← hcs2, div_pow]
    field_simp [hr₂.ne']
    ring
  rw [h1]
  have hds_pos : 0 < (d - coaxalS r₁ r₂ d) / r₂ :=
    div_pos (lt_trans hr₂ (coaxal_d_sub_S_gt_r2 hr₁ hr₂ hdisj)) hr₂
  exact Real.sqrt_sq hds_pos.le

lemma exp_neg_coaxalAlpha {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    Real.exp (-coaxalAlpha r₁ r₂ d) = coaxalX1 r₁ r₂ d / r₁ := by
  have h := Real.cosh_sub_sinh (coaxalAlpha r₁ r₂ d)
  rw [cosh_coaxalAlpha hr₁ hr₂ hdisj, sinh_coaxalAlpha] at h
  rw [← h, coaxalX1]
  ring

lemma exp_coaxalBeta {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    Real.exp (coaxalBeta r₁ r₂ d) = (d - coaxalX1 r₁ r₂ d) / r₂ := by
  have h := Real.cosh_add_sinh (coaxalBeta r₁ r₂ d)
  rw [cosh_coaxalBeta hr₁ hr₂ hdisj, sinh_coaxalBeta] at h
  rw [← h, coaxalX1]
  ring

/-- The coaxal Mobius map sends `|z| = r₁` onto the inner circle `|w| = e^{-α}`. -/
theorem coaxalMobius_norm_on_circle1 {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : r₁ + r₂ < d) {z : ℂ} (hz : ‖z‖ = r₁) :
    ‖coaxalMobius r₁ r₂ d z‖ = Real.exp (-coaxalAlpha r₁ r₂ d) := by
  set x₁ := coaxalX1 r₁ r₂ d
  set x₂ := coaxalX2 r₁ r₂ d
  have hnorm_sub_real : ∀ x : ℝ, ‖z - (x : ℂ)‖ ^ 2 = r₁ ^ 2 - 2 * x * z.re + x ^ 2 := by
    intro x
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.sub_im, Complex.ofReal_im, sub_zero]
    have hns : z.re * z.re + z.im * z.im = r₁ ^ 2 := by
      have h := Complex.normSq_eq_norm_sq z
      rw [hz, Complex.normSq_apply] at h
      exact h
    linarith
  have hprod : x₁ * x₂ = r₁ ^ 2 := coaxalX1_mul_X2 hr₁ hr₂ hdisj
  have hre_le : z.re ≤ r₁ := hz ▸ Complex.re_le_norm z
  have hsum_gt : 0 < x₁ + x₂ - 2 * z.re := by
    have hs := coaxalS_gt_r1 hr₁ hr₂ hdisj
    have hx : x₁ + x₂ = 2 * coaxalS r₁ r₂ d := by simp only [x₁, x₂, coaxalX1, coaxalX2]; ring
    linarith
  have hx₂_pos : 0 < x₂ := coaxalX2_pos hr₁ hr₂ hdisj
  have hden_pos : 0 < ‖z - (x₂ : ℂ)‖ ^ 2 := by
    rw [hnorm_sub_real x₂]
    have hfac : r₁ ^ 2 - 2 * x₂ * z.re + x₂ ^ 2 = x₂ * (x₁ + x₂ - 2 * z.re) := by
      rw [← hprod]; ring
    rw [hfac]
    exact mul_pos hx₂_pos hsum_gt
  have hsq : ‖coaxalMobius r₁ r₂ d z‖ ^ 2 = (Real.exp (-coaxalAlpha r₁ r₂ d)) ^ 2 := by
    rw [coaxalMobius, norm_div, div_pow, hnorm_sub_real x₁, hnorm_sub_real x₂,
      exp_neg_coaxalAlpha hr₁ hr₂ hdisj, div_pow]
    have hnum_fac : r₁ ^ 2 - 2 * x₁ * z.re + x₁ ^ 2 = x₁ * (x₁ + x₂ - 2 * z.re) := by
      rw [← hprod]; ring
    have hden_fac : r₁ ^ 2 - 2 * x₂ * z.re + x₂ ^ 2 = x₂ * (x₁ + x₂ - 2 * z.re) := by
      rw [← hprod]; ring
    rw [hnum_fac, hden_fac, mul_div_mul_right _ _ hsum_gt.ne', ← hprod]
    change x₁ / x₂ = x₁ ^ 2 / (x₁ * x₂)
    field_simp [hx₂_pos.ne', (coaxalX1_pos hr₁ hr₂ hdisj).ne']
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).1 hsq

/-- The coaxal Mobius map sends `|z - d| = r₂` onto the outer circle `|w| = e^β`. -/
theorem coaxalMobius_norm_on_circle2 {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : r₁ + r₂ < d) {z : ℂ} (hz : ‖z - (d : ℂ)‖ = r₂) :
    ‖coaxalMobius r₁ r₂ d z‖ = Real.exp (coaxalBeta r₁ r₂ d) := by
  set u : ℂ := z - (d : ℂ)
  set y₁ : ℝ := d - coaxalX1 r₁ r₂ d
  set y₂ : ℝ := d - coaxalX2 r₁ r₂ d
  have hnorm_add_real : ∀ y : ℝ, ‖u + (y : ℂ)‖ ^ 2 = r₂ ^ 2 + 2 * y * u.re + y ^ 2 := by
    intro y
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, add_zero]
    have hns : u.re * u.re + u.im * u.im = r₂ ^ 2 := by
      have h := Complex.normSq_eq_norm_sq u
      rw [hz, Complex.normSq_apply] at h
      exact h
    linarith
  have hprod : y₁ * y₂ = r₂ ^ 2 := coaxal_d_sub_X1_mul_d_sub_X2 hr₁ hr₂ hdisj
  have hds := coaxal_d_sub_S_gt_r2 hr₁ hr₂ hdisj
  have hc := coaxalC_pos hr₁ hr₂ hdisj
  have hcs := coaxalC_sq hr₁ hr₂ hdisj
  have hd : d ≠ 0 := by linarith
  have hds_sq : (d - coaxalS r₁ r₂ d) ^ 2 - r₂ ^ 2 = (coaxalS r₁ r₂ d) ^ 2 - r₁ ^ 2 := by
    simp only [coaxalS]; field_simp [hd]; ring
  have hy₂_pos : 0 < y₂ := by
    have : coaxalC r₁ r₂ d < d - coaxalS r₁ r₂ d := by nlinarith
    simp only [y₂, coaxalX2]; linarith
  have hy₁_pos : 0 < y₁ := by
    simp only [y₁, coaxalX1]; linarith
  have hre_ge : -r₂ ≤ u.re := by
    have h := abs_le.1 (hz ▸ Complex.abs_re_le_norm u)
    exact h.1
  have hsum_gt : 0 < y₁ + y₂ + 2 * u.re := by
    have hy : y₁ + y₂ = 2 * (d - coaxalS r₁ r₂ d) := by simp only [y₁, y₂, coaxalX1, coaxalX2]; ring
    linarith
  have hrew1 : z - (coaxalX1 r₁ r₂ d : ℂ) = u + (y₁ : ℂ) := by
    simp only [u, y₁, Complex.ofReal_sub]; ring
  have hrew2 : z - (coaxalX2 r₁ r₂ d : ℂ) = u + (y₂ : ℂ) := by
    simp only [u, y₂, Complex.ofReal_sub]; ring
  have hsq : ‖coaxalMobius r₁ r₂ d z‖ ^ 2 = (Real.exp (coaxalBeta r₁ r₂ d)) ^ 2 := by
    rw [coaxalMobius, hrew1, hrew2, norm_div, div_pow, hnorm_add_real y₁, hnorm_add_real y₂,
      exp_coaxalBeta hr₁ hr₂ hdisj, div_pow]
    have hnum_fac : r₂ ^ 2 + 2 * y₁ * u.re + y₁ ^ 2 = y₁ * (y₁ + y₂ + 2 * u.re) := by
      rw [← hprod]; ring
    have hden_fac : r₂ ^ 2 + 2 * y₂ * u.re + y₂ ^ 2 = y₂ * (y₁ + y₂ + 2 * u.re) := by
      rw [← hprod]; ring
    rw [hnum_fac, hden_fac, mul_div_mul_right _ _ hsum_gt.ne', ← hprod]
    change y₁ / y₂ = y₁ ^ 2 / (y₁ * y₂)
    field_simp [hy₁_pos.ne', hy₂_pos.ne']
  exact (sq_eq_sq₀ (norm_nonneg _) (Real.exp_pos _).le).1 hsq

/-- Exact derivative and differential identity `2 c |w'(z)| = |w(z) - 1|²`
(i.e. `|w - 1|² |dz| = 2 c |dw|`, Manuscript §7.1). -/
theorem coaxalMobius_deriv_identity {r₁ r₂ d : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hdisj : r₁ + r₂ < d) {z : ℂ} (hz : z ≠ (coaxalX2 r₁ r₂ d : ℂ)) :
    HasDerivAt (coaxalMobius r₁ r₂ d)
      (-(2 * (coaxalC r₁ r₂ d : ℂ)) / (z - (coaxalX2 r₁ r₂ d : ℂ)) ^ 2) z ∧
    2 * coaxalC r₁ r₂ d * ‖deriv (coaxalMobius r₁ r₂ d) z‖ =
      ‖coaxalMobius r₁ r₂ d z - 1‖ ^ 2 := by
  have hsub_ne : z - (coaxalX2 r₁ r₂ d : ℂ) ≠ 0 := sub_ne_zero.2 hz
  have hd_val : HasDerivAt (coaxalMobius r₁ r₂ d)
      (-(2 * (coaxalC r₁ r₂ d : ℂ)) / (z - (coaxalX2 r₁ r₂ d : ℂ)) ^ 2) z := by
    unfold coaxalMobius
    have h1 : HasDerivAt (fun ζ : ℂ => ζ - (coaxalX1 r₁ r₂ d : ℂ)) 1 z :=
      (hasDerivAt_id z).sub_const _
    have h2 : HasDerivAt (fun ζ : ℂ => ζ - (coaxalX2 r₁ r₂ d : ℂ)) 1 z :=
      (hasDerivAt_id z).sub_const _
    convert h1.div h2 hsub_ne using 1
    simp only [coaxalX1, coaxalX2, Complex.ofReal_sub, Complex.ofReal_add]
    ring
  refine ⟨hd_val, ?_⟩
  rw [hd_val.deriv]
  have hsub1 : coaxalMobius r₁ r₂ d z - 1 =
      (2 * (coaxalC r₁ r₂ d : ℂ)) / (z - (coaxalX2 r₁ r₂ d : ℂ)) := by
    have hsub_ne' : z - ((coaxalS r₁ r₂ d : ℂ) + (coaxalC r₁ r₂ d : ℂ)) ≠ 0 := by
      simpa [coaxalX2, Complex.ofReal_add] using hsub_ne
    simp only [coaxalMobius, coaxalX1, coaxalX2, Complex.ofReal_sub, Complex.ofReal_add]
    field_simp [hsub_ne']
    ring
  rw [hsub1, norm_div, norm_div, norm_neg, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg (coaxalC_pos hr₁ hr₂ hdisj).le, norm_pow, div_pow, mul_pow]
  ring

/-- The coaxal Mobius map satisfies `w(z) → 1` as `z → ∞`. -/
theorem coaxalMobius_tendsto_one (r₁ r₂ d : ℝ) :
    Tendsto (coaxalMobius r₁ r₂ d) (cocompact ℂ) (𝓝 1) := by
  have h1 : Tendsto (fun z : ℂ =>
      (1 - (coaxalX1 r₁ r₂ d : ℂ) * z⁻¹) / (1 - (coaxalX2 r₁ r₂ d : ℂ) * z⁻¹))
      (cocompact ℂ) (𝓝 ((1 - (coaxalX1 r₁ r₂ d : ℂ) * 0) / (1 - (coaxalX2 r₁ r₂ d : ℂ) * 0))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_cocompact)).div
      (tendsto_const_nhds.sub (tendsto_const_nhds.mul tendsto_inv_cocompact)) (by simp)
  simp only [mul_zero, sub_zero, div_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_norm_ge_cocompact (‖(coaxalX2 r₁ r₂ d : ℂ)‖ + 1)] with z hz
  have hz0 : z ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hz; linarith [norm_nonneg (coaxalX2 r₁ r₂ d : ℂ)]
  have hsub0 : z - (coaxalX2 r₁ r₂ d : ℂ) ≠ 0 := by
    intro h0; have : ‖z‖ = ‖(coaxalX2 r₁ r₂ d : ℂ)‖ := by rw [sub_eq_zero.1 h0]
    linarith
  simp only [coaxalMobius]
  field_simp [hz0, hsub0]

/-! ### 4B: Exact Annulus Garabedian Laurent Series `Q(w) = ∑_{m ∈ ℤ} a_m w^m` -/

/-- Auxiliary sequence `c_m = (1 + e^{2(2m+1)τ})⁻¹` from Manuscript §7.1. -/
def cSeq (τ : ℝ) (m : ℤ) : ℝ :=
  (1 + Real.exp (2 * (2 * (m : ℝ) + 1) * τ))⁻¹

/-- Exact Laurent coefficients `a_m = c_{m-1} - c_m` of the annulus Garabedian function `Q(w)`. -/
def aCoeff (τ : ℝ) (m : ℤ) : ℝ :=
  cSeq τ (m - 1) - cSeq τ m

/-- The exact annulus Garabedian function `Q(w) = ∑_{m ∈ ℤ} a_m w^m` (Manuscript §7.1). -/
def annulusQ (τ : ℝ) (w : ℂ) : ℂ :=
  ∑' m : ℤ, (aCoeff τ m : ℂ) * w ^ m

/-- Termwise derivative `Q'(w) = ∑_{m ∈ ℤ} m a_m w^{m-1}` of the annulus Garabedian function. -/
def annulusQ' (τ : ℝ) (w : ℂ) : ℂ :=
  ∑' m : ℤ, ((m : ℂ) * (aCoeff τ m : ℂ)) * w ^ (m - 1)

/-- Exact hyperbolic formula `a_m = sinh(2τ) / (2 cosh((2m-1)τ) cosh((2m+1)τ))`. -/
theorem aCoeff_eq_sinh_div_cosh (τ : ℝ) (m : ℤ) :
    aCoeff τ m =
      Real.sinh (2 * τ) /
        (2 * Real.cosh ((2 * (m : ℝ) - 1) * τ) * Real.cosh ((2 * (m : ℝ) + 1) * τ)) := by
  set u : ℝ := (2 * (m : ℝ) - 1) * τ
  set v : ℝ := (2 * (m : ℝ) + 1) * τ
  have huv : v - u = 2 * τ := by simp only [u, v]; ring
  have h1 : 2 * (2 * ((m - 1 : ℤ) : ℝ) + 1) * τ = 2 * u := by
    simp only [Int.cast_sub, Int.cast_one, u]; ring
  have h2 : 2 * (2 * (m : ℝ) + 1) * τ = 2 * v := by
    simp only [v]; ring
  simp only [aCoeff, cSeq, h1, h2]
  rw [← huv, Real.sinh_eq, Real.cosh_eq, Real.cosh_eq]
  have heu : 0 < Real.exp u := Real.exp_pos u
  have hev : 0 < Real.exp v := Real.exp_pos v
  have h2u : Real.exp (2 * u) = Real.exp u ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have h2v : Real.exp (2 * v) = Real.exp v ^ 2 := by rw [two_mul, Real.exp_add, sq]
  have hvu : Real.exp (v - u) = Real.exp v / Real.exp u := Real.exp_sub v u
  have huv' : Real.exp (-(v - u)) = Real.exp u / Real.exp v := by
    rw [neg_sub, Real.exp_sub]
  rw [h2u, h2v, hvu, huv', Real.exp_neg, Real.exp_neg]
  have hd1 : 1 + Real.exp u ^ 2 ≠ 0 := by positivity
  have hd2 : 1 + Real.exp v ^ 2 ≠ 0 := by positivity
  have hc1 : Real.exp u + (Real.exp u)⁻¹ ≠ 0 := by positivity
  have hc2 : Real.exp v + (Real.exp v)⁻¹ ≠ 0 := by positivity
  field_simp [heu.ne', hev.ne', hd1, hd2, hc1, hc2]
  ring

/-- Positivity `a_m > 0` for all `m ∈ ℤ` and `τ > 0`. -/
theorem aCoeff_pos {τ : ℝ} (hτ : 0 < τ) (m : ℤ) : 0 < aCoeff τ m := by
  rw [aCoeff_eq_sinh_div_cosh]
  have h1 : 0 < Real.sinh (2 * τ) := Real.sinh_pos_iff.2 (by linarith)
  have h2 : 0 < Real.cosh ((2 * (m : ℝ) - 1) * τ) := Real.cosh_pos _
  have h3 : 0 < Real.cosh ((2 * (m : ℝ) + 1) * τ) := Real.cosh_pos _
  positivity

/-- Exact even symmetry `a_{-m} = a_m` for all `m ∈ ℤ`. -/
theorem aCoeff_neg (τ : ℝ) (m : ℤ) : aCoeff τ (-m) = aCoeff τ m := by
  rw [aCoeff_eq_sinh_div_cosh, aCoeff_eq_sinh_div_cosh]
  have h1 : (2 * ((-m : ℤ) : ℝ) - 1) * τ = -((2 * (m : ℝ) + 1) * τ) := by push_cast; ring
  have h2 : (2 * ((-m : ℤ) : ℝ) + 1) * τ = -((2 * (m : ℝ) - 1) * τ) := by push_cast; ring
  rw [h1, h2, Real.cosh_neg, Real.cosh_neg]
  ring

private lemma abs_intCast_eq_natAbs (m : ℤ) : |(m : ℝ)| = (m.natAbs : ℝ) := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

private lemma zpow_eq_exp_mul_log {r : ℝ} (hr : 0 < r) (m : ℤ) :
    r ^ m = Real.exp ((m : ℝ) * Real.log r) := by
  rw [← Real.rpow_intCast, Real.rpow_def_of_pos hr, mul_comm]

/-- Exponential decay `a_m ≤ 2 sinh(2τ) e^{-4 |m| τ}` for ALL `m ∈ ℤ` and `τ > 0`. -/
theorem aCoeff_le_exp_decay {τ : ℝ} (hτ : 0 < τ) (m : ℤ) :
    aCoeff τ m ≤ 2 * Real.sinh (2 * τ) * Real.exp (-4 * (m.natAbs : ℝ) * τ) := by
  rw [aCoeff_eq_sinh_div_cosh]
  have hsh : 0 < Real.sinh (2 * τ) := Real.sinh_pos_iff.2 (by linarith)
  have hcosh_ge : ∀ x : ℝ, Real.exp |x| / 2 ≤ Real.cosh x := fun x => by
    rw [Real.cosh_eq]
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]; linarith [Real.exp_pos (-x)]
    · rw [abs_of_nonpos hx]; linarith [Real.exp_pos x]
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, mul_zero, zero_sub, zero_add, neg_one_mul, one_mul,
      Real.cosh_neg, Int.natAbs_zero, Nat.cast_zero, zero_mul, Real.exp_zero, mul_one]
    have hc : 1 ≤ Real.cosh τ := Real.one_le_cosh τ
    have hden : (1 / 2 : ℝ) ≤ 2 * Real.cosh τ * Real.cosh τ := by nlinarith
    have hdiv : Real.sinh (2 * τ) / (2 * Real.cosh τ * Real.cosh τ) ≤
        Real.sinh (2 * τ) / (1 / 2) :=
      div_le_div_of_nonneg_left hsh.le (by positivity) hden
    linarith
  · have hsum_abs : |(2 * (m : ℝ) - 1) * τ| + |(2 * (m : ℝ) + 1) * τ| =
        4 * (m.natAbs : ℝ) * τ := by
      rw [abs_mul, abs_mul, abs_of_pos hτ]
      have habs : |2 * (m : ℝ) - 1| + |2 * (m : ℝ) + 1| = 4 * (m.natAbs : ℝ) := by
        rcases lt_or_gt_of_ne hm with hneg | hpos
        · have hle : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hneg
          rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
          have hna : (m.natAbs : ℝ) = -(m : ℝ) := by
            rw [← abs_intCast_eq_natAbs, abs_of_neg (by exact_mod_cast hneg)]
          linarith
        · have hge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hpos
          rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
          have hna : (m.natAbs : ℝ) = (m : ℝ) := by
            rw [← abs_intCast_eq_natAbs, abs_of_pos (by exact_mod_cast hpos)]
          linarith
      nlinarith
    have hc1 := hcosh_ge ((2 * (m : ℝ) - 1) * τ)
    have hc2 := hcosh_ge ((2 * (m : ℝ) + 1) * τ)
    have hden : Real.exp (4 * (m.natAbs : ℝ) * τ) / 2 ≤
        2 * Real.cosh ((2 * (m : ℝ) - 1) * τ) * Real.cosh ((2 * (m : ℝ) + 1) * τ) := by
      have hmul : (Real.exp |(2 * (m : ℝ) - 1) * τ| / 2) *
          (Real.exp |(2 * (m : ℝ) + 1) * τ| / 2) ≤
          Real.cosh ((2 * (m : ℝ) - 1) * τ) * Real.cosh ((2 * (m : ℝ) + 1) * τ) :=
        mul_le_mul hc1 hc2 (by positivity) (Real.cosh_pos _).le
      have hexp : Real.exp |(2 * (m : ℝ) - 1) * τ| * Real.exp |(2 * (m : ℝ) + 1) * τ| =
          Real.exp (4 * (m.natAbs : ℝ) * τ) := by
        rw [← Real.exp_add, hsum_abs]
      nlinarith
    have hdiv : Real.sinh (2 * τ) /
          (2 * Real.cosh ((2 * (m : ℝ) - 1) * τ) * Real.cosh ((2 * (m : ℝ) + 1) * τ)) ≤
        Real.sinh (2 * τ) / (Real.exp (4 * (m.natAbs : ℝ) * τ) / 2) :=
      div_le_div_of_nonneg_left hsh.le (by positivity) hden
    have heq : Real.sinh (2 * τ) / (Real.exp (4 * (m.natAbs : ℝ) * τ) / 2) =
        2 * Real.sinh (2 * τ) * Real.exp (-4 * (m.natAbs : ℝ) * τ) := by
      rw [show -4 * (m.natAbs : ℝ) * τ = -(4 * (m.natAbs : ℝ) * τ) by ring, Real.exp_neg]
      field_simp [(Real.exp_pos _).ne']
    linarith

lemma cSeq_pos (τ : ℝ) (m : ℤ) : 0 < cSeq τ m := by
  simp only [cSeq]; positivity

lemma cSeq_le_exp (τ : ℝ) (m : ℤ) :
    cSeq τ m ≤ Real.exp (-2 * (2 * (m : ℝ) + 1) * τ) := by
  simp only [cSeq]
  rw [show -2 * (2 * (m : ℝ) + 1) * τ = -(2 * (2 * (m : ℝ) + 1) * τ) by ring, Real.exp_neg]
  exact inv_anti₀ (Real.exp_pos _) (by linarith)

/-- Exact tail sum `∑_{p=0}^∞ a_{k+p} = c_{k-1}` (so `S_k = ∑_{p=k}^∞ a_p = c_{k-1}`). -/
theorem hasSum_aCoeff_tail {τ : ℝ} (hτ : 0 < τ) (k : ℕ) :
    HasSum (fun p : ℕ => aCoeff τ ((k + p : ℕ) : ℤ)) (cSeq τ ((k : ℤ) - 1)) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun p => (aCoeff_pos hτ _).le)]
  have hpart : ∀ N : ℕ, ∑ p ∈ Finset.range N, aCoeff τ ((k + p : ℕ) : ℤ) =
      cSeq τ ((k : ℤ) - 1) - cSeq τ (((k + N : ℕ) : ℤ) - 1) := by
    intro N
    induction N with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, aCoeff]
      have h1 : (((k + n : ℕ) : ℤ) - 1) = (((k + n : ℕ) : ℤ) - 1) := rfl
      have h2 : (((k + (n + 1) : ℕ) : ℤ) - 1) = ((k + n : ℕ) : ℤ) := by push_cast; ring
      rw [h2]
      ring
  simp_rw [hpart]
  have htend0 : Tendsto (fun N : ℕ => cSeq τ (((k + N : ℕ) : ℤ) - 1)) atTop (𝓝 0) := by
    refine squeeze_zero (fun N => (cSeq_pos τ _).le)
      (fun N => cSeq_le_exp τ _) ?_
    have hlin : Tendsto (fun N : ℕ => -2 * (2 * ((((k + N : ℕ) : ℤ) - 1 : ℤ) : ℝ) + 1) * τ)
        atTop atBot := by
      have hrew : (fun N : ℕ => -2 * (2 * ((((k + N : ℕ) : ℤ) - 1 : ℤ) : ℝ) + 1) * τ) =
          fun N : ℕ => (-4 * τ) * (N : ℝ) + (-2 * (2 * (k : ℝ) - 1) * τ) := by
        funext N; push_cast; ring
      rw [hrew]
      exact (Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop).atBot_add
        tendsto_const_nhds
    exact Real.tendsto_exp_atBot.comp hlin
  simpa using tendsto_const_nhds.sub htend0

/-- Exact total sum `∑_{m ∈ ℤ} a_m = 1` (i.e. `Q(1) = 1`, Manuscript §7.1). -/
theorem hasSum_aCoeff_one {τ : ℝ} (hτ : 0 < τ) : HasSum (aCoeff τ) 1 := by
  have hpos : HasSum (fun n : ℕ => aCoeff τ ((n : ℤ) + 1)) (cSeq τ 0) := by
    have h := hasSum_aCoeff_tail hτ 1
    simpa [add_comm] using h
  have hneg : HasSum (fun n : ℕ => aCoeff τ (-((n : ℤ) + 1))) (cSeq τ 0) := by
    refine hpos.congr_fun fun n => ?_
    rw [aCoeff_neg]
  have hall := hpos.of_add_one_of_neg_add_one hneg
  have hval : cSeq τ 0 + aCoeff τ 0 + cSeq τ 0 = 1 := by
    simp only [aCoeff, zero_sub, cSeq, Int.cast_zero, Int.cast_neg, Int.cast_one]
    have h1 : 2 * (2 * (-1 : ℝ) + 1) * τ = -(2 * τ) := by ring
    have h2 : 2 * (2 * (0 : ℝ) + 1) * τ = 2 * τ := by ring
    rw [h1, h2, Real.exp_neg]
    have he : 0 < Real.exp (2 * τ) := Real.exp_pos _
    have hd1 : 1 + (Real.exp (2 * τ))⁻¹ ≠ 0 := by positivity
    have hd2 : 1 + Real.exp (2 * τ) ≠ 0 := by positivity
    field_simp [he.ne', hd1, hd2]
    ring
  rwa [hval] at hall

/-- Normalization `Q(1) = 1` of the annulus Garabedian function. -/
theorem annulusQ_at_one {τ : ℝ} (hτ : 0 < τ) : annulusQ τ 1 = 1 := by
  simp only [annulusQ, one_zpow, mul_one]
  have h := (hasSum_aCoeff_one hτ).tsum_eq
  rw [← Complex.ofReal_tsum, h, Complex.ofReal_one]

/-- Helper: `n * e^{-δ n}` is summable on `ℕ` for any `δ > 0`. -/
lemma summable_nat_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    Summable fun n : ℕ => (n : ℝ) * Real.exp (-δ * (n : ℝ)) := by
  have hgeom : Summable fun n : ℕ => (2 / δ) * (Real.exp (-(δ / 2))) ^ n :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.2 (by linarith))).mul_left (2 / δ)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hlin : (δ / 2) * (n : ℝ) ≤ Real.exp ((δ / 2) * (n : ℝ)) := by
    linarith [Real.add_one_le_exp ((δ / 2) * (n : ℝ))]
  have hpow : (Real.exp (-(δ / 2))) ^ n = Real.exp (-(δ / 2) * (n : ℝ)) := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [hpow]
  have hexp_eq : Real.exp (-δ * (n : ℝ)) =
      Real.exp (-(δ / 2) * (n : ℝ)) * Real.exp (-((δ / 2) * (n : ℝ))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp_eq, Real.exp_neg]
  have hne : (0 : ℝ) < Real.exp ((δ / 2) * (n : ℝ)) := Real.exp_pos _
  have hbound : (n : ℝ) * (Real.exp ((δ / 2) * (n : ℝ)))⁻¹ ≤ 2 / δ := by
    rw [← div_eq_mul_inv, div_le_iff₀ hne]
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ 2 / δ)
    have : 2 / δ * (δ / 2 * (n : ℝ)) = (n : ℝ) := by field_simp [hδ.ne']
    linarith
  calc
    (n : ℝ) * (Real.exp (-(δ / 2) * (n : ℝ)) * (Real.exp ((δ / 2) * (n : ℝ)))⁻¹)
        = ((n : ℝ) * (Real.exp ((δ / 2) * (n : ℝ)))⁻¹) * Real.exp (-(δ / 2) * (n : ℝ)) := by ring
    _ ≤ (2 / δ) * Real.exp (-(δ / 2) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hbound (Real.exp_pos _).le

/-- Helper: `e^{-δ |m|}` is summable on `ℤ` for any `δ > 0`. -/
lemma summable_int_exp_neg_natAbs {δ : ℝ} (hδ : 0 < δ) :
    Summable fun m : ℤ => Real.exp (-δ * (m.natAbs : ℝ)) := by
  have hnat : Summable fun n : ℕ => Real.exp (-δ * ((n + 1 : ℕ) : ℝ)) := by
    have hgeom : Summable fun n : ℕ => Real.exp (-δ) * (Real.exp (-δ)) ^ n :=
      (summable_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (by linarith))).mul_left _
    refine hgeom.congr fun n => ?_
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; push_cast; ring
  refine Summable.of_add_one_of_neg_add_one ?_ ?_
  · refine hnat.congr fun n => ?_
    have hna : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rw [hna]
  · refine hnat.congr fun n => ?_
    have hna : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [hna]

/-- Helper: `|m| * e^{-δ |m|}` is summable on `ℤ` for any `δ > 0`. -/
lemma summable_int_natAbs_mul_exp_neg {δ : ℝ} (hδ : 0 < δ) :
    Summable fun m : ℤ => (m.natAbs : ℝ) * Real.exp (-δ * (m.natAbs : ℝ)) := by
  have hnat : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) * Real.exp (-δ * ((n + 1 : ℕ) : ℝ)) :=
    (summable_nat_mul_exp_neg hδ).comp_injective Nat.succ_injective
  refine Summable.of_add_one_of_neg_add_one ?_ ?_
  · refine hnat.congr fun n => ?_
    have hna : ((n : ℤ) + 1).natAbs = n + 1 := by omega
    rw [hna]
  · refine hnat.congr fun n => ?_
    have hna : (-((n : ℤ) + 1)).natAbs = n + 1 := by omega
    rw [hna]

/-- Absolute summability of `a_m * r^m` for `e^{-4τ} < r < e^{4τ}`. -/
theorem summable_aCoeff_mul_zpow {τ r : ℝ} (hτ : 0 < τ)
    (hr₁ : Real.exp (-4 * τ) < r) (hr₂ : r < Real.exp (4 * τ)) :
    Summable fun m : ℤ => aCoeff τ m * r ^ m := by
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr₁
  set t : ℝ := Real.log r
  have ht_lt : |t| < 4 * τ := by
    rw [abs_lt]
    constructor
    · rw [← Real.exp_lt_exp, Real.exp_log hr_pos]
      simpa [neg_mul] using hr₁
    · rw [← Real.exp_lt_exp, Real.exp_log hr_pos]; exact hr₂
  set δ : ℝ := 4 * τ - |t|
  have hδ : 0 < δ := by linarith
  refine Summable.of_nonneg_of_le (fun m => mul_nonneg (aCoeff_pos hτ m).le (zpow_nonneg hr_pos.le m))
    (fun m => ?_) ((summable_int_exp_neg_natAbs hδ).mul_left (2 * Real.sinh (2 * τ)))
  rw [zpow_eq_exp_mul_log hr_pos m]
  have hmt : (m : ℝ) * t ≤ (m.natAbs : ℝ) * |t| := by
    calc
      (m : ℝ) * t ≤ |(m : ℝ) * t| := le_abs_self _
      _ = |(m : ℝ)| * |t| := abs_mul _ _
      _ = (m.natAbs : ℝ) * |t| := by rw [abs_intCast_eq_natAbs]
  calc
    aCoeff τ m * Real.exp ((m : ℝ) * t)
        ≤ (2 * Real.sinh (2 * τ) * Real.exp (-4 * (m.natAbs : ℝ) * τ)) *
          Real.exp ((m.natAbs : ℝ) * |t|) :=
          mul_le_mul (aCoeff_le_exp_decay hτ m) (Real.exp_le_exp.2 hmt)
            (Real.exp_pos _).le (by positivity)
    _ = 2 * Real.sinh (2 * τ) * Real.exp (-δ * (m.natAbs : ℝ)) := by
          rw [mul_assoc, ← Real.exp_add]
          congr 2; simp only [δ]; ring

/-- Absolute summability of `|m| * a_m * r^m` for `e^{-4τ} < r < e^{4τ}`. -/
theorem summable_natAbs_mul_aCoeff_mul_zpow {τ r : ℝ} (hτ : 0 < τ)
    (hr₁ : Real.exp (-4 * τ) < r) (hr₂ : r < Real.exp (4 * τ)) :
    Summable fun m : ℤ => (m.natAbs : ℝ) * aCoeff τ m * r ^ m := by
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr₁
  set t : ℝ := Real.log r
  have ht_lt : |t| < 4 * τ := by
    rw [abs_lt]
    constructor
    · rw [← Real.exp_lt_exp, Real.exp_log hr_pos]
      simpa [neg_mul] using hr₁
    · rw [← Real.exp_lt_exp, Real.exp_log hr_pos]; exact hr₂
  set δ : ℝ := 4 * τ - |t|
  have hδ : 0 < δ := by linarith
  refine Summable.of_nonneg_of_le
    (fun m => by positivity [aCoeff_pos hτ m, zpow_nonneg hr_pos.le m])
    (fun m => ?_) ((summable_int_natAbs_mul_exp_neg hδ).mul_left (2 * Real.sinh (2 * τ)))
  rw [zpow_eq_exp_mul_log hr_pos m]
  have hmt : (m : ℝ) * t ≤ (m.natAbs : ℝ) * |t| := by
    calc
      (m : ℝ) * t ≤ |(m : ℝ) * t| := le_abs_self _
      _ = |(m : ℝ)| * |t| := abs_mul _ _
      _ = (m.natAbs : ℝ) * |t| := by rw [abs_intCast_eq_natAbs]
  have h1 := aCoeff_le_exp_decay hτ m
  have h2 := Real.exp_le_exp.2 hmt
  have h3 : aCoeff τ m * Real.exp ((m : ℝ) * t) ≤
      2 * Real.sinh (2 * τ) * Real.exp (-δ * (m.natAbs : ℝ)) := by
    calc
      aCoeff τ m * Real.exp ((m : ℝ) * t)
          ≤ (2 * Real.sinh (2 * τ) * Real.exp (-4 * (m.natAbs : ℝ) * τ)) *
            Real.exp ((m.natAbs : ℝ) * |t|) :=
            mul_le_mul h1 h2 (Real.exp_pos _).le (by positivity)
      _ = 2 * Real.sinh (2 * τ) * Real.exp (-δ * (m.natAbs : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; simp only [δ]; ring
  calc
    (m.natAbs : ℝ) * aCoeff τ m * Real.exp ((m : ℝ) * t)
        = (m.natAbs : ℝ) * (aCoeff τ m * Real.exp ((m : ℝ) * t)) := by ring
    _ ≤ (m.natAbs : ℝ) * (2 * Real.sinh (2 * τ) * Real.exp (-δ * (m.natAbs : ℝ))) :=
        mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg _)
    _ = 2 * Real.sinh (2 * τ) * ((m.natAbs : ℝ) * Real.exp (-δ * (m.natAbs : ℝ))) := by ring

/-- Termwise complex differentiability `HasDerivAt (annulusQ τ) (annulusQ' τ w) w`
on the full convergence annulus `{e^{-4τ} < ‖w‖ < e^{4τ}}`. -/
theorem hasDerivAt_annulusQ {τ : ℝ} (hτ : 0 < τ) {w : ℂ}
    (hw₁ : Real.exp (-4 * τ) < ‖w‖) (hw₂ : ‖w‖ < Real.exp (4 * τ)) :
    HasDerivAt (annulusQ τ) (annulusQ' τ w) w := by
  set δ : ℝ := min ((‖w‖ - Real.exp (-4 * τ)) / 2) ((Real.exp (4 * τ) - ‖w‖) / 2)
  have hδ : 0 < δ := lt_min (by linarith) (by linarith)
  set r₁ : ℝ := ‖w‖ - δ
  set r₂ : ℝ := ‖w‖ + δ
  have hr₁_gt : Real.exp (-4 * τ) < r₁ := by
    have : δ ≤ (‖w‖ - Real.exp (-4 * τ)) / 2 := min_le_left _ _
    dsimp only [r₁]; linarith
  have hr₂_lt : r₂ < Real.exp (4 * τ) := by
    have : δ ≤ (Real.exp (4 * τ) - ‖w‖) / 2 := min_le_right _ _
    dsimp only [r₂]; linarith
  have hr₁_pos : 0 < r₁ := lt_trans (Real.exp_pos _) hr₁_gt
  have hr₂_pos : 0 < r₂ := lt_trans hr₁_pos (by dsimp only [r₁, r₂]; linarith)
  -- Uniform summable bound on `ball w δ`: `u m = |m| a_m (r₁^(m-1) + r₂^(m-1))`
  let u : ℤ → ℝ := fun m => (m.natAbs : ℝ) * aCoeff τ m * (r₁ ^ (m - 1) + r₂ ^ (m - 1))
  have hu_sum : Summable u := by
    have h1 : Summable fun m : ℤ => r₁⁻¹ * ((m.natAbs : ℝ) * aCoeff τ m * r₁ ^ m) :=
      (summable_natAbs_mul_aCoeff_mul_zpow hτ hr₁_gt (by linarith [hr₂_lt, hδ])).mul_left r₁⁻¹
    have h2 : Summable fun m : ℤ => r₂⁻¹ * ((m.natAbs : ℝ) * aCoeff τ m * r₂ ^ m) :=
      (summable_natAbs_mul_aCoeff_mul_zpow hτ (by linarith [hr₁_gt, hδ]) hr₂_lt).mul_left r₂⁻¹
    refine (h1.add h2).congr fun m => ?_
    simp only [u, zpow_sub_one₀ hr₁_pos.ne', zpow_sub_one₀ hr₂_pos.ne']
    ring
  have hg0 : Summable fun m : ℤ => (aCoeff τ m : ℂ) * w ^ m := by
    refine Summable.of_norm ?_
    have hsum := summable_aCoeff_mul_zpow hτ hw₁ hw₂
    refine hsum.congr fun m => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (aCoeff_pos hτ m).le, norm_zpow]
  have hderiv := hasDerivAt_tsum_of_isPreconnected (t := ball w δ) hu_sum isOpen_ball
    (convex_ball w δ).isPreconnected
    (g := fun (m : ℤ) (z : ℂ) => (aCoeff τ m : ℂ) * z ^ m)
    (g' := fun (m : ℤ) (z : ℂ) => ((m : ℂ) * (aCoeff τ m : ℂ)) * z ^ (m - 1))
    (fun m z hz => by
      have hz_norm_ge : r₁ ≤ ‖z‖ := by
        have hdist : ‖z - w‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
        have htri : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
        rw [norm_sub_rev] at htri
        dsimp only [r₁]; linarith
      have hz_ne : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le hr₁_pos hz_norm_ge)
      have hpow := hasDerivAt_zpow m z (Or.inl hz_ne)
      convert hpow.const_mul (aCoeff τ m : ℂ) using 1
      ring)
    (fun m z hz => by
      have hdist : ‖z - w‖ < δ := by simpa [mem_ball, dist_eq_norm] using hz
      have hz_ge : r₁ ≤ ‖z‖ := by
        have htri : ‖w‖ - ‖z‖ ≤ ‖w - z‖ := norm_sub_norm_le w z
        rw [norm_sub_rev] at htri
        dsimp only [r₁]; linarith
      have hz_le : ‖z‖ ≤ r₂ := by
        have htri : ‖z‖ ≤ ‖z - w‖ + ‖w‖ := by
          calc ‖z‖ = ‖(z - w) + w‖ := by ring_nf
            _ ≤ ‖z - w‖ + ‖w‖ := norm_add_le _ _
        dsimp only [r₂]; linarith
      rw [norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_real,
        Real.norm_of_nonneg (aCoeff_pos hτ m).le, norm_zpow]
      rw [abs_intCast_eq_natAbs]
      have hzpow_le : ‖z‖ ^ (m - 1) ≤ r₁ ^ (m - 1) + r₂ ^ (m - 1) := by
        rcases le_or_gt 0 (m - 1) with hm | hm
        · have hle : ‖z‖ ^ (m - 1) ≤ r₂ ^ (m - 1) := zpow_le_zpow_left₀ hm (norm_nonneg z) hz_le
          linarith [zpow_nonneg hr₁_pos.le (m - 1)]
        · have hle : ‖z‖ ^ (m - 1) ≤ r₁ ^ (m - 1) := by
            have hneg : 0 ≤ -(m - 1) := by omega
            have hinv : (r₁ ^ (m - 1))⁻¹ ≤ (‖z‖ ^ (m - 1))⁻¹ := by
              rw [← zpow_neg, ← zpow_neg]
              exact zpow_le_zpow_left₀ hneg hr₁_pos.le hz_ge
            exact (inv_le_inv₀ (zpow_pos hr₁_pos _)
              (zpow_pos (lt_of_lt_of_le hr₁_pos hz_ge) _)).1 hinv
          linarith [zpow_nonneg hr₂_pos.le (m - 1)]
      exact mul_le_mul_of_nonneg_left hzpow_le (by positivity [aCoeff_pos hτ m]))
    (mem_ball_self hδ) hg0 (mem_ball_self hδ)
  exact hderiv

/-! ### 4C: Exact Fourier Orthogonality, Poisson Fourier Coefficients, and Parseval Identities -/

/-- Exact Fourier orthogonality on `[0, 2π]`:
`(2π)⁻¹ ∫_0^{2π} e^{i k θ} dθ = δ_{k, 0}` for all `k ∈ ℤ`. -/
lemma fourier_orthogonality (k : ℤ) :
    (2 * ↑π : ℂ)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, Complex.exp ((k : ℂ) * θ * I) =
      if k = 0 then 1 else 0 := by
  have hpi : (2 * ↑π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
  by_cases hk : k = 0
  · subst hk
    simp only [Int.cast_zero, zero_mul, Complex.exp_zero, intervalIntegral.integral_const,
      sub_zero, Complex.real_smul, mul_one, ↓reduceIte]
    push_cast
    exact inv_mul_cancel₀ hpi
  · simp only [hk, ↓reduceIte]
    have hc : ((k : ℂ) * I) ≠ 0 := mul_ne_zero (Int.cast_ne_zero.2 hk) I_ne_zero
    have hrew : (fun θ : ℝ => Complex.exp ((k : ℂ) * θ * I)) =
        fun θ : ℝ => Complex.exp (((k : ℂ) * I) * (θ : ℂ)) := by
      funext θ; congr 1; ring
    rw [hrew, integral_exp_mul_complex hc]
    have hexp1 : Complex.exp (((k : ℂ) * I) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      have : ((k : ℂ) * I) * ((2 * Real.pi : ℝ) : ℂ) = (k : ℂ) * (2 * ↑π * I) := by
        push_cast; ring
      rw [this]
      exact Complex.exp_int_mul_two_pi_mul_I k
    have hexp0 : Complex.exp (((k : ℂ) * I) * ((0 : ℝ) : ℂ)) = 1 := by simp
    rw [hexp1, hexp0, sub_self, zero_div, mul_zero]

/-- Exact Poisson kernel Fourier coefficients for `0 < ρ < 1` and `k ∈ ℤ`:
`(2π)⁻¹ ∫_0^{2π} e^{i k θ} (1 - ρ²) / ‖1 - ρ e^{iθ}‖² dθ = ρ^{|k|}`,
proved directly via Cauchy's integral formula on the unit circle. -/
theorem poisson_fourier_coeff {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (k : ℤ) :
    (2 * ↑π : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.exp ((k : ℂ) * θ * I) *
          (((1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (θ * I)‖ ^ 2 : ℝ) : ℂ) =
      ((ρ ^ k.natAbs : ℝ) : ℂ) := by
  have hnat : ∀ n : ℕ,
      (2 * ↑π : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          Complex.exp ((n : ℂ) * θ * I) *
            (((1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (θ * I)‖ ^ 2 : ℝ) : ℂ) =
        ((ρ ^ n : ℝ) : ℂ) := by
    intro n
    have hρ_mem : (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hρ0.le]
      exact hρ1
    let g : ℂ → ℂ := fun u => ((1 - (ρ : ℂ) ^ 2) * u ^ n) / (1 - (ρ : ℂ) * u)
    have hden_ne : ∀ u ∈ closedBall (0 : ℂ) 1, 1 - (ρ : ℂ) * u ≠ 0 := fun u hu h0 => by
      have hu_le : ‖u‖ ≤ 1 := by simpa [mem_closedBall_zero_iff] using hu
      have h1 : (ρ : ℂ) * u = 1 := (sub_eq_zero.1 h0).symm
      have h2 := congr_arg norm h1
      simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le, norm_one] at h2
      nlinarith
    have hc_g : ContinuousOn g (closedBall (0 : ℂ) 1) :=
      (continuousOn_const.mul (continuousOn_id.pow n)).div
        (continuousOn_const.sub (continuousOn_const.mul continuousOn_id)) hden_ne
    have hd_g : ∀ u ∈ ball (0 : ℂ) 1 \ (∅ : Set ℂ), DifferentiableAt ℂ g u := fun u hu =>
      ((differentiableAt_const _).mul (differentiableAt_id.pow n)).div
        ((differentiableAt_const _).sub ((differentiableAt_const _).mul differentiableAt_id))
        (hden_ne u (ball_subset_closedBall hu.1))
    have hcif := Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      countable_empty hρ_mem hc_g hd_g
    have hval : g (ρ : ℂ) = ((ρ ^ n : ℝ) : ℂ) := by
      dsimp only [g]
      have h1m : (1 : ℂ) - (ρ : ℂ) ^ 2 ≠ 0 := by
        have : (1 - ρ ^ 2 : ℝ) ≠ 0 := by nlinarith
        exact_mod_cast this
      have hsq : (ρ : ℂ) * (ρ : ℂ) = (ρ : ℂ) ^ 2 := (sq _).symm
      rw [hsq, mul_div_cancel_left₀ _ h1m]
      push_cast; rfl
    have hint_eq : (2 * ↑π * I : ℂ)⁻¹ • (∮ u in C(0, 1), (u - (ρ : ℂ))⁻¹ • g u) =
        (2 * ↑π : ℂ)⁻¹ *
          ∫ θ in (0 : ℝ)..2 * Real.pi,
            Complex.exp ((n : ℂ) * θ * I) *
              (((1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (θ * I)‖ ^ 2 : ℝ) : ℂ) := by
      rw [circleIntegral, smul_eq_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun θ _ => ?_
      set u : ℂ := Complex.exp (θ * I)
      have hcm : circleMap 0 1 θ = u := by simp [circleMap, u]
      have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I θ
      have hu_ne : u ≠ 0 := Complex.exp_ne_zero _
      have hu_conj : starRingEnd ℂ u = u⁻¹ := by
        have h1 : u * starRingEnd ℂ u = 1 := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hu_norm]; norm_num
        exact eq_inv_of_mul_eq_one_right h1
      have hupow : u ^ n = Complex.exp ((n : ℂ) * θ * I) := by
        rw [← Complex.exp_nat_mul]
        congr 1; ring
      have hnormSq : ((‖(1 : ℂ) - (ρ : ℂ) * u‖ ^ 2 : ℝ) : ℂ) =
          (1 - (ρ : ℂ) * u) * (u - (ρ : ℂ)) / u := by
        have h1 : ((‖(1 : ℂ) - (ρ : ℂ) * u‖ ^ 2 : ℝ) : ℂ) =
            (1 - (ρ : ℂ) * u) * starRingEnd ℂ (1 - (ρ : ℂ) * u) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1, map_sub, map_one, map_mul, Complex.conj_ofReal, hu_conj]
        field_simp [hu_ne]
      have h1ru_ne : (1 : ℂ) - (ρ : ℂ) * u ≠ 0 :=
        hden_ne u (by rw [mem_closedBall_zero_iff, hu_norm])
      have hur_ne : u - (ρ : ℂ) ≠ 0 := by
        intro h0
        have h1 : ‖u‖ = ‖(ρ : ℂ)‖ := congr_arg norm (sub_eq_zero.1 h0)
        rw [hu_norm, Complex.norm_real, Real.norm_of_nonneg hρ0.le] at h1
        linarith
      rw [deriv_circleMap, hcm, smul_eq_mul, smul_eq_mul]
      dsimp only [g]
      rw [hupow, Complex.ofReal_div, hnormSq]
      push_cast
      have hpi : (2 * ↑π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
      field_simp [hpi, I_ne_zero, hu_ne, h1ru_ne, hur_ne]
    rw [hint_eq, hval] at hcif
    exact hcif
  rcases le_or_gt 0 k with hk | hk
  · have hkeq : (k : ℂ) = (k.natAbs : ℂ) := by
      conv_lhs => rw [show k = (k.natAbs : ℤ) from (Int.natAbs_of_nonneg hk).symm]
      rw [Int.cast_natCast]
    rw [hkeq]
    exact hnat k.natAbs
  · have hkeq : (k : ℂ) = -((k.natAbs : ℂ)) := by
      have : k = -(k.natAbs : ℤ) := by omega
      exact_mod_cast this
    have hpos := hnat k.natAbs
    have hconj := congr_arg (starRingEnd ℂ) hpos
    have hcont : Continuous (fun θ : ℝ =>
        Complex.exp ((k.natAbs : ℂ) * θ * I) *
          (((1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (θ * I)‖ ^ 2 : ℝ) : ℂ)) := by
      refine (Complex.continuous_exp.comp
        ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
        (Complex.continuous_ofReal.comp (continuous_const.div ?_ ?_))
      · exact ((continuous_const.sub (continuous_const.mul
          (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).norm).pow 2
      · intro θ
        have hne : (1 : ℂ) - (ρ : ℂ) * Complex.exp (θ * I) ≠ 0 := by
          intro h0
          have h1 : (ρ : ℂ) * Complex.exp (θ * I) = 1 := (sub_eq_zero.1 h0).symm
          have h2 := congr_arg norm h1
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
            Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at h2
          linarith
        exact pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
    have hcomm : starRingEnd ℂ (∫ θ in (0 : ℝ)..2 * Real.pi,
        Complex.exp ((k.natAbs : ℂ) * θ * I) *
          (((1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (θ * I)‖ ^ 2 : ℝ) : ℂ)) =
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          starRingEnd ℂ (Complex.exp ((k.natAbs : ℂ) * θ * I) *
            (((1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (θ * I)‖ ^ 2 : ℝ) : ℂ)) :=
      ((Complex.conjCLE : ℂ →L[ℝ] ℂ).intervalIntegral_comp_comm (hcont.intervalIntegrable _ _)).symm
    rw [map_mul, map_inv₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_ofReal, hcomm] at hconj
    rw [← hconj]
    congr 1
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
      map_natCast, Complex.conj_ofReal, Complex.conj_I, hkeq]
    congr 2; ring

/-- The normalized boundary energy `m₁ / r₁` expressed as the Poisson integral of
`|Q(e^{-α + iθ})|²` (Manuscript §7.1). -/
def annulusMOverR (α τ : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    ∫ θ in (0 : ℝ)..2 * Real.pi,
      ‖annulusQ τ ((Real.exp (-α) : ℂ) * Complex.exp (θ * I))‖ ^ 2 *
        ((1 - Real.exp (-2 * α)) /
          ‖(1 : ℂ) - (Real.exp (-α) : ℂ) * Complex.exp (θ * I)‖ ^ 2)

/-- The exact boundary curvature-flux integral `I(α, τ) = 2 ∑_{m=1}^∞ m a_m² sinh(2 m α)`
(Manuscript §7.1). -/
def annulusI (α τ : ℝ) : ℝ :=
  2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (aCoeff τ ((m + 1 : ℕ) : ℤ)) ^ 2 *
    Real.sinh (2 * ((m + 1 : ℕ) : ℝ) * α)

/-- Exact two-disk pointwise radius derivative `∂γ/∂r_j = m_j / r_j - 2 I_j` (Manuscript §7.1). -/
def annulusRate (α τ : ℝ) : ℝ :=
  annulusMOverR α τ - 2 * annulusI α τ

/-- Exact two-disk distance derivative `d · ∂γ/∂d = 2 (r₁ I₁ + r₂ I₂)` (Manuscript §7.1). -/
def annulusDistDeriv (r₁ r₂ d : ℝ) : ℝ :=
  2 * (r₁ * annulusI (coaxalAlpha r₁ r₂ d) (coaxalTau r₁ r₂ d) +
       r₂ * annulusI (coaxalBeta r₁ r₂ d) (coaxalTau r₁ r₂ d))

/-- Summability of the double series `a_m a_ℓ e^{-2 max(m, ℓ) α}` on `ℤ × ℤ`
for all `0 < α < 4 τ`. -/
lemma summable_poisson_double_sum {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) :
    Summable fun p : ℤ × ℤ =>
      aCoeff τ p.1 * aCoeff τ p.2 * Real.exp (-2 * (max p.1 p.2 : ℝ) * α) := by
  have hτ : 0 < τ := by linarith
  have hρ_lo : Real.exp (-4 * τ) < Real.exp (-α) := Real.exp_lt_exp.2 (by linarith)
  have hρ_hi : Real.exp (-α) < Real.exp (4 * τ) := Real.exp_lt_exp.2 (by linarith)
  have h1 : Summable fun m : ℤ => aCoeff τ m * (Real.exp (-α)) ^ m :=
    summable_aCoeff_mul_zpow hτ hρ_lo hρ_hi
  have hprod : Summable fun p : ℤ × ℤ =>
      (aCoeff τ p.1 * (Real.exp (-α)) ^ p.1) * (aCoeff τ p.2 * (Real.exp (-α)) ^ p.2) :=
    h1.mul_of_nonneg h1 (fun m => mul_nonneg (aCoeff_pos hτ m).le (zpow_nonneg (Real.exp_pos _).le m))
      (fun m => mul_nonneg (aCoeff_pos hτ m).le (zpow_nonneg (Real.exp_pos _).le m))
  refine Summable.of_nonneg_of_le
    (fun p => mul_nonneg (mul_nonneg (aCoeff_pos hτ p.1).le (aCoeff_pos hτ p.2).le)
      (Real.exp_pos _).le)
    (fun p => ?_) hprod
  have hpow : (Real.exp (-α)) ^ p.1 * (Real.exp (-α)) ^ p.2 =
      Real.exp (-((p.1 : ℝ) + (p.2 : ℝ)) * α) := by
    rw [zpow_eq_exp_mul_log (Real.exp_pos _), zpow_eq_exp_mul_log (Real.exp_pos _),
      Real.log_exp, ← Real.exp_add]
    congr 1; ring
  have hmax_ge : -2 * (max p.1 p.2 : ℝ) * α ≤ -((p.1 : ℝ) + (p.2 : ℝ)) * α := by
    have hm1 : (p.1 : ℝ) ≤ (max p.1 p.2 : ℝ) := by exact_mod_cast le_max_left p.1 p.2
    have hm2 : (p.2 : ℝ) ≤ (max p.1 p.2 : ℝ) := by exact_mod_cast le_max_right p.1 p.2
    nlinarith
  calc
    aCoeff τ p.1 * aCoeff τ p.2 * Real.exp (-2 * (max p.1 p.2 : ℝ) * α)
        ≤ aCoeff τ p.1 * aCoeff τ p.2 * Real.exp (-((p.1 : ℝ) + (p.2 : ℝ)) * α) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hmax_ge)
            (mul_nonneg (aCoeff_pos hτ p.1).le (aCoeff_pos hτ p.2).le)
    _ = (aCoeff τ p.1 * (Real.exp (-α)) ^ p.1) * (aCoeff τ p.2 * (Real.exp (-α)) ^ p.2) := by
          rw [← hpow]; ring

/-- **Exact Poisson-Parseval Identity (Manuscript §7.1)**:
For all `0 < α < 4 τ`,
`m₁ / r₁ = (2π)⁻¹ ∫_0^{2π} |Q(e^{-α + iθ})|² (1 - e^{-2α}) / |1 - e^{-α + iθ}|² dθ`
`        = ∑_{m, ℓ ∈ ℤ} a_m a_ℓ e^{-2 max(m, ℓ) α}`. -/
theorem annulus_poisson_energy_eq_double_sum {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) :
    annulusMOverR α τ =
      ∑' p : ℤ × ℤ, aCoeff τ p.1 * aCoeff τ p.2 * Real.exp (-2 * (max p.1 p.2 : ℝ) * α) := by
  have hτ : 0 < τ := by linarith
  set ρ : ℝ := Real.exp (-α)
  have hρ0 : 0 < ρ := Real.exp_pos _
  have hρ1 : ρ < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hρ_lo : Real.exp (-4 * τ) < ρ := Real.exp_lt_exp.2 (by linarith)
  have hρ_hi : ρ < Real.exp (4 * τ) := Real.exp_lt_exp.2 (by linarith)
  have hρ2 : Real.exp (-2 * α) = ρ ^ 2 := by
    simp only [ρ, sq, ← Real.exp_add]; congr 1; ring
  have hsum_real : Summable fun m : ℤ => aCoeff τ m * ρ ^ m :=
    summable_aCoeff_mul_zpow hτ hρ_lo hρ_hi
  -- Define the Poisson kernel `P(θ)` and bound it uniformly on `ℝ`
  let P : ℝ → ℝ := fun θ => (1 - ρ ^ 2) / ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (θ * I)‖ ^ 2
  have hP_nonneg : ∀ θ : ℝ, 0 ≤ P θ := fun θ =>
    div_nonneg (by nlinarith) (sq_nonneg _)
  have hP_le : ∀ θ : ℝ, P θ ≤ (1 + ρ) / (1 - ρ) := fun θ => by
    have hnorm_ge : 1 - ρ ≤ ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (θ * I)‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) ((ρ : ℂ) * Complex.exp (θ * I))
      simp only [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one] at htri
      exact htri
    have hsq_ge : (1 - ρ) ^ 2 ≤ ‖(1 : ℂ) - (ρ : ℂ) * Complex.exp (θ * I)‖ ^ 2 :=
      pow_le_pow_left₀ (by linarith) hnorm_ge 2
    have h1 : P θ ≤ (1 - ρ ^ 2) / (1 - ρ) ^ 2 :=
      div_le_div_of_nonneg_left (by nlinarith) (by positivity) hsq_ge
    have h2 : (1 - ρ ^ 2) / (1 - ρ) ^ 2 = (1 + ρ) / (1 - ρ) := by
      have hne : 1 - ρ ≠ 0 := by linarith
      field_simp [hne]; ring
    linarith
  -- Work in `ℂ`, expand `‖Q(ρ e^{iθ})‖² * P(θ)` as a `tsum` over `ℤ × ℤ`, and swap `∫` and `∑'`
  apply Complex.ofReal_injective
  simp only [annulusMOverR, hρ2]
  rw [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_ofNat,
    ← intervalIntegral.integral_ofReal]
  -- Define termwise integrand `F : ℤ × ℤ → ℝ → ℂ`
  let F : ℤ × ℤ → ℝ → ℂ := fun p θ =>
    ((aCoeff τ p.1 * aCoeff τ p.2 * ρ ^ (p.1 + p.2) : ℝ) : ℂ) *
      (Complex.exp (((p.1 - p.2 : ℤ) : ℂ) * θ * I) * (P θ : ℂ))
  have hpw : ∀ θ : ℝ,
      (((‖annulusQ τ ((ρ : ℂ) * Complex.exp (θ * I))‖ ^ 2 * P θ : ℝ) : ℂ)) =
        ∑' p : ℤ × ℤ, F p θ := by
    intro θ
    set w : ℂ := (ρ : ℂ) * Complex.exp (θ * I)
    have hnormSq : ((‖annulusQ τ w‖ ^ 2 : ℝ) : ℂ) =
        annulusQ τ w * starRingEnd ℂ (annulusQ τ w) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hf_norm : Summable fun m : ℤ => ‖(aCoeff τ m : ℂ) * w ^ m‖ := by
      refine hsum_real.congr fun m => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (aCoeff_pos hτ m).le, norm_zpow]
      simp only [w, norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hg_norm : Summable fun ℓ : ℤ => ‖starRingEnd ℂ ((aCoeff τ ℓ : ℂ) * w ^ ℓ)‖ := by
      refine hf_norm.congr fun ℓ => ?_
      rw [Complex.norm_conj]
    have hconj_tsum : starRingEnd ℂ (annulusQ τ w) =
        ∑' ℓ : ℤ, starRingEnd ℂ ((aCoeff τ ℓ : ℂ) * w ^ ℓ) :=
      Complex.conjCLE.map_tsum
    rw [Complex.ofReal_mul, hnormSq, hconj_tsum]
    dsimp only [annulusQ]
    rw [tsum_mul_tsum_of_summable_norm hf_norm hg_norm, ← tsum_mul_right]
    refine tsum_congr fun p => ?_
    simp only [F]
    have hw_zpow : ∀ m : ℤ, w ^ m = ((ρ ^ m : ℝ) : ℂ) * Complex.exp ((m : ℂ) * θ * I) := by
      intro m
      simp only [w, mul_zpow]
      congr 1
      · push_cast; rfl
      · rw [← Complex.exp_int_mul]; congr 1; ring
    have hw_conj_zpow : ∀ ℓ : ℤ,
        starRingEnd ℂ (w ^ ℓ) = ((ρ ^ ℓ : ℝ) : ℂ) * Complex.exp ((-(ℓ : ℂ)) * θ * I) := by
      intro ℓ
      rw [hw_zpow ℓ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
        map_intCast, Complex.conj_ofReal, Complex.conj_I]
      congr 2; ring
    rw [map_mul, Complex.conj_ofReal, hw_zpow p.1, hw_conj_zpow p.2]
    have hexp_mul : Complex.exp ((p.1 : ℂ) * θ * I) * Complex.exp (-(p.2 : ℂ) * θ * I) =
        Complex.exp (((p.1 : ℂ) - (p.2 : ℂ)) * θ * I) := by
      rw [← Complex.exp_add]; congr 1; ring
    have hρ_add : ρ ^ (p.1 + p.2) = ρ ^ p.1 * ρ ^ p.2 := zpow_add₀ hρ0.ne' p.1 p.2
    rw [hρ_add]
    push_cast
    calc
      ((aCoeff τ p.1 : ℂ) * ((ρ ^ p.1 : ℂ) * Complex.exp ((p.1 : ℂ) * θ * I))) *
          ((aCoeff τ p.2 : ℂ) * ((ρ ^ p.2 : ℂ) * Complex.exp (-(p.2 : ℂ) * θ * I))) * (P θ : ℂ)
          = (aCoeff τ p.1 : ℂ) * (aCoeff τ p.2 : ℂ) * ((ρ ^ p.1 : ℂ) * (ρ ^ p.2 : ℂ)) *
              ((Complex.exp ((p.1 : ℂ) * θ * I) * Complex.exp (-(p.2 : ℂ) * θ * I)) * (P θ : ℂ)) := by ring
      _ = (aCoeff τ p.1 : ℂ) * (aCoeff τ p.2 : ℂ) * ((ρ ^ p.1 : ℂ) * (ρ ^ p.2 : ℂ)) *
              (Complex.exp (((p.1 : ℂ) - (p.2 : ℂ)) * θ * I) * (P θ : ℂ)) := by rw [hexp_mul]
  change (2 * ↑π : ℂ)⁻¹ *
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        (((‖annulusQ τ ((ρ : ℂ) * Complex.exp (θ * I))‖ ^ 2 * P θ : ℝ) : ℂ)) =
      ((∑' p : ℤ × ℤ, aCoeff τ p.1 * aCoeff τ p.2 * Real.exp (-2 * (max p.1 p.2 : ℝ) * α) : ℝ) : ℂ)
  simp_rw [hpw]
  have hP_cont : Continuous P := by
    refine continuous_const.div ?_ ?_
    · exact ((continuous_const.sub (continuous_const.mul
        (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const)))).norm).pow 2
    · intro θ
      have hne : (1 : ℂ) - (ρ : ℂ) * Complex.exp (θ * I) ≠ 0 := by
        intro h0
        have h1 : (ρ : ℂ) * Complex.exp (θ * I) = 1 := (sub_eq_zero.1 h0).symm
        have h2 := congr_arg norm h1
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ0.le,
          Complex.norm_exp_ofReal_mul_I, mul_one, norm_one] at h2
        linarith
      exact pow_ne_zero 2 (norm_ne_zero_iff.2 hne)
  have hF_cont : ∀ p : ℤ × ℤ, Continuous (F p) := fun p =>
    continuous_const.mul ((Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const)).mul
      (Complex.continuous_ofReal.comp hP_cont))
  set μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hvol : μ.real univ = 2 * Real.pi := by
    simp [μ, Measure.real, Real.volume_Ioc, Real.pi_pos.le]
  have hF_int : ∀ p : ℤ × ℤ, Integrable (F p) μ := fun p =>
    ((hF_cont p).intervalIntegrable 0 (2 * Real.pi)).1
  have hF_norm_sum : Summable fun p : ℤ × ℤ => ∫ θ, ‖F p θ‖ ∂μ := by
    have hdom : Summable fun p : ℤ × ℤ =>
        (2 * Real.pi * ((1 + ρ) / (1 - ρ))) *
          ((aCoeff τ p.1 * ρ ^ p.1) * (aCoeff τ p.2 * ρ ^ p.2)) :=
      (hsum_real.mul_of_nonneg hsum_real
        (fun m => mul_nonneg (aCoeff_pos hτ m).le (zpow_nonneg hρ0.le m))
        (fun m => mul_nonneg (aCoeff_pos hτ m).le (zpow_nonneg hρ0.le m))).mul_left _
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun θ => norm_nonneg _)
      (fun p => ?_) hdom
    have hpt : ∀ θ : ℝ, ‖F p θ‖ ≤
        ((1 + ρ) / (1 - ρ)) * ((aCoeff τ p.1 * ρ ^ p.1) * (aCoeff τ p.2 * ρ ^ p.2)) := by
      intro θ
      have hcoeff_nonneg : 0 ≤ aCoeff τ p.1 * aCoeff τ p.2 * ρ ^ (p.1 + p.2) :=
        mul_nonneg (mul_nonneg (aCoeff_pos hτ p.1).le (aCoeff_pos hτ p.2).le) (zpow_nonneg hρ0.le _)
      have hnorm_exp : ‖Complex.exp (((p.1 - p.2 : ℤ) : ℂ) * θ * I)‖ = 1 := by
        have : (((p.1 - p.2 : ℤ) : ℂ) * θ * I) = ((((p.1 - p.2 : ℤ) : ℝ) * θ : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      simp only [F, norm_mul, Complex.norm_real, Real.norm_of_nonneg hcoeff_nonneg,
        hnorm_exp, one_mul, Real.norm_of_nonneg (hP_nonneg θ)]
      rw [zpow_add₀ hρ0.ne']
      calc
        aCoeff τ p.1 * aCoeff τ p.2 * (ρ ^ p.1 * ρ ^ p.2) * P θ
            = P θ * ((aCoeff τ p.1 * ρ ^ p.1) * (aCoeff τ p.2 * ρ ^ p.2)) := by ring
        _ ≤ ((1 + ρ) / (1 - ρ)) * ((aCoeff τ p.1 * ρ ^ p.1) * (aCoeff τ p.2 * ρ ^ p.2)) :=
            mul_le_mul_of_nonneg_right (hP_le θ)
              (mul_nonneg (mul_nonneg (aCoeff_pos hτ p.1).le (zpow_nonneg hρ0.le p.1))
                (mul_nonneg (aCoeff_pos hτ p.2).le (zpow_nonneg hρ0.le p.2)))
    have hle := integral_mono ((hF_int p).norm)
      (integrable_const _) hpt
    refine le_trans hle ?_
    rw [integral_const, hvol, smul_eq_mul]
    exact le_of_eq (by ring)
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum, ← tsum_mul_left,
    Complex.ofReal_tsum]
  refine tsum_congr fun p => ?_
  rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp only [F]
  rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * ↑π : ℂ)⁻¹, mul_assoc,
    poisson_fourier_coeff hρ0 hρ1 (p.1 - p.2)]
  rw [← Complex.ofReal_mul]
  congr 1
  have hmax_id : (p.1 : ℝ) + (p.2 : ℝ) + ((p.1 - p.2).natAbs : ℝ) = 2 * max (p.1 : ℝ) (p.2 : ℝ) := by
    rw [← abs_intCast_eq_natAbs, Int.cast_sub]
    rcases le_total (p.1 : ℝ) (p.2 : ℝ) with hle | hle
    · rw [max_eq_right hle, abs_of_nonpos (by linarith)]; ring
    · rw [max_eq_left hle, abs_of_nonneg (by linarith)]; ring
  have hρ_eq : ρ ^ (p.1 + p.2) * ρ ^ (p.1 - p.2).natAbs =
      Real.exp (-2 * (max p.1 p.2 : ℝ) * α) := by
    rw [← zpow_natCast, ← zpow_add₀ hρ0.ne', zpow_eq_exp_mul_log hρ0]
    simp only [ρ, Real.log_exp]
    congr 1
    have hcast : (((p.1 + p.2 + ((p.1 - p.2).natAbs : ℤ) : ℤ) : ℝ)) =
        (p.1 : ℝ) + (p.2 : ℝ) + ((p.1 - p.2).natAbs : ℝ) := by
      rw [Int.cast_add, Int.cast_add, Int.cast_natCast]
    rw [hcast, hmax_id]
    ring
  rw [mul_assoc, hρ_eq]

/-- **Exact Circle-Integral Parseval Identity for `∮_{|w| = r} conj(Q(w)) Q'(w) dw`**:
For all `e^{-4τ} < r < e^{4τ}`,
`(2πi)⁻¹ ∮_{C(0, r)} conj(Q(w)) Q'(w) dw = ∑_{m ∈ ℤ} m a_m² r^{2m}`. -/
theorem annulus_circleIntegral_conj_Q_mul_Q' {τ r : ℝ} (hτ : 0 < τ)
    (hr₁ : Real.exp (-4 * τ) < r) (hr₂ : r < Real.exp (4 * τ)) :
    (2 * ↑π * I : ℂ)⁻¹ •
      ∮ w in C(0, r), starRingEnd ℂ (annulusQ τ w) * annulusQ' τ w =
      ((∑' m : ℤ, (m : ℝ) * (aCoeff τ m) ^ 2 * r ^ (2 * m) : ℝ) : ℂ) := by
  have hr_pos : 0 < r := lt_trans (Real.exp_pos _) hr₁
  have hsum1 : Summable fun m : ℤ => aCoeff τ m * r ^ m :=
    summable_aCoeff_mul_zpow hτ hr₁ hr₂
  have hsum2 : Summable fun ℓ : ℤ => (ℓ.natAbs : ℝ) * aCoeff τ ℓ * r ^ ℓ :=
    summable_natAbs_mul_aCoeff_mul_zpow hτ hr₁ hr₂
  -- Rewrite the circle integral as `(2π)⁻¹ ∫_0^{2π} conj(Q(r e^{iθ})) * (r e^{iθ} Q'(r e^{iθ})) dθ`
  have hci : (2 * ↑π * I : ℂ)⁻¹ •
      ∮ w in C(0, r), starRingEnd ℂ (annulusQ τ w) * annulusQ' τ w =
      (2 * ↑π : ℂ)⁻¹ *
        ∫ θ in (0 : ℝ)..2 * Real.pi,
          starRingEnd ℂ (annulusQ τ ((r : ℂ) * Complex.exp (θ * I))) *
            (((r : ℂ) * Complex.exp (θ * I)) * annulusQ' τ ((r : ℂ) * Complex.exp (θ * I))) := by
    rw [circleIntegral, smul_eq_mul, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [deriv_circleMap, smul_eq_mul]
    have hcm : circleMap 0 r θ = (r : ℂ) * Complex.exp (θ * I) := by simp [circleMap]
    rw [hcm]
    have hpi : (2 * ↑π : ℂ) ≠ 0 := by simp [Real.pi_ne_zero]
    field_simp [hpi, I_ne_zero]
  rw [hci]
  let F : ℤ × ℤ → ℝ → ℂ := fun p θ =>
    (((p.2 : ℝ) * aCoeff τ p.1 * aCoeff τ p.2 * r ^ (p.1 + p.2) : ℝ) : ℂ) *
      Complex.exp (((p.2 - p.1 : ℤ) : ℂ) * θ * I)
  have hpw : ∀ θ : ℝ,
      starRingEnd ℂ (annulusQ τ ((r : ℂ) * Complex.exp (θ * I))) *
        (((r : ℂ) * Complex.exp (θ * I)) * annulusQ' τ ((r : ℂ) * Complex.exp (θ * I))) =
      ∑' p : ℤ × ℤ, F p θ := by
    intro θ
    set w : ℂ := (r : ℂ) * Complex.exp (θ * I)
    have hw_ne : w ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 hr_pos.ne') (Complex.exp_ne_zero _)
    have hw_norm : ‖w‖ = r := by
      simp [w, Complex.norm_real, Real.norm_of_nonneg hr_pos.le, Complex.norm_exp_ofReal_mul_I]
    have hf_norm : Summable fun m : ℤ => ‖starRingEnd ℂ ((aCoeff τ m : ℂ) * w ^ m)‖ := by
      refine hsum1.congr fun m => ?_
      rw [Complex.norm_conj, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (aCoeff_pos hτ m).le, norm_zpow, hw_norm]
    have hg_norm : Summable fun ℓ : ℤ => ‖((ℓ : ℂ) * (aCoeff τ ℓ : ℂ)) * w ^ ℓ‖ := by
      refine hsum2.congr fun ℓ => ?_
      rw [norm_mul, norm_mul, Complex.norm_intCast, abs_intCast_eq_natAbs, Complex.norm_real,
        Real.norm_of_nonneg (aCoeff_pos hτ ℓ).le, norm_zpow, hw_norm]
    have hconj_tsum : starRingEnd ℂ (annulusQ τ w) =
        ∑' m : ℤ, starRingEnd ℂ ((aCoeff τ m : ℂ) * w ^ m) :=
      Complex.conjCLE.map_tsum
    have hmul_Q' : w * annulusQ' τ w =
        ∑' ℓ : ℤ, ((ℓ : ℂ) * (aCoeff τ ℓ : ℂ)) * w ^ ℓ := by
      dsimp only [annulusQ']
      rw [← tsum_mul_left]
      refine tsum_congr fun ℓ => ?_
      have hpow : w * w ^ (ℓ - 1) = w ^ ℓ := by
        rw [← zpow_one_add₀ hw_ne, add_sub_cancel]
      calc
        w * ((ℓ : ℂ) * (aCoeff τ ℓ : ℂ) * w ^ (ℓ - 1))
            = ((ℓ : ℂ) * (aCoeff τ ℓ : ℂ)) * (w * w ^ (ℓ - 1)) := by ring
        _ = ((ℓ : ℂ) * (aCoeff τ ℓ : ℂ)) * w ^ ℓ := by rw [hpow]
    rw [hconj_tsum, hmul_Q', tsum_mul_tsum_of_summable_norm hf_norm hg_norm]
    refine tsum_congr fun p => ?_
    simp only [F]
    have hw_zpow : ∀ ℓ : ℤ, w ^ ℓ = ((r ^ ℓ : ℝ) : ℂ) * Complex.exp ((ℓ : ℂ) * θ * I) := by
      intro ℓ
      simp only [w, mul_zpow]
      congr 1
      · push_cast; rfl
      · rw [← Complex.exp_int_mul]; congr 1; ring
    have hw_conj_zpow : ∀ m : ℤ,
        starRingEnd ℂ (w ^ m) = ((r ^ m : ℝ) : ℂ) * Complex.exp ((-(m : ℂ)) * θ * I) := by
      intro m
      rw [hw_zpow m, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul,
        map_intCast, Complex.conj_ofReal, Complex.conj_I]
      congr 2; ring
    rw [map_mul, Complex.conj_ofReal, hw_conj_zpow p.1, hw_zpow p.2]
    have hexp_mul : Complex.exp (-(p.1 : ℂ) * θ * I) * Complex.exp ((p.2 : ℂ) * θ * I) =
        Complex.exp (((p.2 : ℂ) - (p.1 : ℂ)) * θ * I) := by
      rw [← Complex.exp_add]; congr 1; ring
    rw [zpow_add₀ hr_pos.ne']
    push_cast
    calc
      ((aCoeff τ p.1 : ℂ) * ((r ^ p.1 : ℂ) * Complex.exp (-(p.1 : ℂ) * θ * I))) *
          ((p.2 : ℂ) * (aCoeff τ p.2 : ℂ) * ((r ^ p.2 : ℂ) * Complex.exp ((p.2 : ℂ) * θ * I)))
          = (p.2 : ℂ) * (aCoeff τ p.1 : ℂ) * (aCoeff τ p.2 : ℂ) * ((r ^ p.1 : ℂ) * (r ^ p.2 : ℂ)) *
              (Complex.exp (-(p.1 : ℂ) * θ * I) * Complex.exp ((p.2 : ℂ) * θ * I)) := by ring
      _ = (p.2 : ℂ) * (aCoeff τ p.1 : ℂ) * (aCoeff τ p.2 : ℂ) * ((r ^ p.1 : ℂ) * (r ^ p.2 : ℂ)) *
              Complex.exp (((p.2 : ℂ) - (p.1 : ℂ)) * θ * I) := by rw [hexp_mul]
  simp_rw [hpw]
  set μ := volume.restrict (Ioc (0 : ℝ) (2 * Real.pi))
  have hvol : μ.real univ = 2 * Real.pi := by
    simp [μ, Measure.real, Real.volume_Ioc, Real.pi_pos.le]
  have hF_int : ∀ p : ℤ × ℤ, Integrable (F p) μ := fun p => by
    have hc : Continuous (F p) := continuous_const.mul (Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const))
    exact (hc.intervalIntegrable 0 (2 * Real.pi)).1
  have hF_norm_sum : Summable fun p : ℤ × ℤ => ∫ θ, ‖F p θ‖ ∂μ := by
    have hdom : Summable fun p : ℤ × ℤ =>
        (2 * Real.pi) * ((aCoeff τ p.1 * r ^ p.1) * ((p.2.natAbs : ℝ) * aCoeff τ p.2 * r ^ p.2)) :=
      (hsum1.mul_of_nonneg hsum2
        (fun m => mul_nonneg (aCoeff_pos hτ m).le (zpow_nonneg hr_pos.le m))
        (fun ℓ => by positivity [aCoeff_pos hτ ℓ, zpow_nonneg hr_pos.le ℓ])).mul_left _
    refine Summable.of_nonneg_of_le (fun p => integral_nonneg fun θ => norm_nonneg _)
      (fun p => ?_) hdom
    have hpt : ∀ θ : ℝ, ‖F p θ‖ =
        (aCoeff τ p.1 * r ^ p.1) * ((p.2.natAbs : ℝ) * aCoeff τ p.2 * r ^ p.2) := by
      intro θ
      have hnorm_exp : ‖Complex.exp (((p.2 - p.1 : ℤ) : ℂ) * θ * I)‖ = 1 := by
        have : (((p.2 - p.1 : ℤ) : ℂ) * θ * I) = ((((p.2 - p.1 : ℤ) : ℝ) * θ : ℝ) : ℂ) * I := by
          push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      simp only [F, norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_exp, mul_one,
        abs_intCast_eq_natAbs, abs_of_pos (aCoeff_pos hτ p.1),
        abs_of_pos (aCoeff_pos hτ p.2), abs_of_pos (zpow_pos hr_pos _), zpow_add₀ hr_pos.ne']
      ring
    simp_rw [hpt]
    rw [integral_const, hvol, smul_eq_mul]
  rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
    ← integral_tsum_of_summable_integral_norm hF_int hF_norm_sum, ← tsum_mul_left]
  have hdiag : (∑' p : ℤ × ℤ, (2 * ↑π : ℂ)⁻¹ * ∫ θ, F p θ ∂μ) =
      ∑' p : ℤ × ℤ, if p.2 = p.1 then
        (((p.1 : ℝ) * (aCoeff τ p.1) ^ 2 * r ^ (2 * p.1) : ℝ) : ℂ) else 0 := by
    refine tsum_congr fun ⟨m, ℓ⟩ => ?_
    rw [← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    simp only [F]
    rw [intervalIntegral.integral_const_mul, ← mul_assoc, mul_comm (2 * ↑π : ℂ)⁻¹, mul_assoc,
      fourier_orthogonality (ℓ - m)]
    by_cases heq : ℓ = m
    · subst heq
      simp only [sub_self, ↓reduceIte, mul_one]
      congr 1; rw [two_mul, sq]; ring
    · have hne : ℓ - m ≠ 0 := sub_ne_zero.2 heq
      simp [heq, hne]
  rw [hdiag]
  have hsum_diag : Summable fun p : ℤ × ℤ =>
      if p.2 = p.1 then (((p.1 : ℝ) * (aCoeff τ p.1) ^ 2 * r ^ (2 * p.1) : ℝ) : ℂ) else 0 := by
    refine Summable.of_norm_bounded (g := fun p : ℤ × ℤ =>
        (aCoeff τ p.1 * r ^ p.1) * ((p.2.natAbs : ℝ) * aCoeff τ p.2 * r ^ p.2))
      (hsum1.mul_of_nonneg hsum2
        (fun m => mul_nonneg (aCoeff_pos hτ m).le (zpow_nonneg hr_pos.le m))
        (fun ℓ => by positivity [aCoeff_pos hτ ℓ, zpow_nonneg hr_pos.le ℓ])) fun ⟨m, ℓ⟩ => ?_
    by_cases heq : ℓ = m
    · subst heq
      simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_intCast_eq_natAbs,
        abs_pow, abs_of_pos (aCoeff_pos hτ ℓ), abs_of_pos (zpow_pos hr_pos _)]
      rw [two_mul, zpow_add₀ hr_pos.ne', sq]
      exact le_of_eq (by ring)
    · simp only [heq, ↓reduceIte, norm_zero]
      positivity [aCoeff_pos hτ m, aCoeff_pos hτ ℓ, zpow_nonneg hr_pos.le m,
        zpow_nonneg hr_pos.le ℓ]
  rw [hsum_diag.tsum_prod, Complex.ofReal_tsum]
  refine tsum_congr fun m => ?_
  rw [tsum_ite_eq]

/-- General exponential summability of `(m + 1) * a_{m+1}² * e^{c (m + 1)}` for any `c < 8 τ`. -/
lemma summable_nat_mul_aCoeff_sq_exp {c τ : ℝ} (hτ : 0 < τ) (hc : c < 8 * τ) :
    Summable fun m : ℕ =>
      ((m + 1 : ℕ) : ℝ) * (aCoeff τ ((m + 1 : ℕ) : ℤ)) ^ 2 *
        Real.exp (c * ((m + 1 : ℕ) : ℝ)) := by
  have hδ : 0 < 8 * τ - c := by linarith
  have hdom : Summable fun m : ℕ =>
      (2 * Real.sinh (2 * τ)) ^ 2 *
        (((m + 1 : ℕ) : ℝ) * Real.exp (-(8 * τ - c) * ((m + 1 : ℕ) : ℝ))) :=
    ((summable_nat_mul_exp_neg hδ).comp_injective Nat.succ_injective).mul_left _
  refine Summable.of_nonneg_of_le (fun m => by positivity [Real.exp_pos (c * ((m + 1 : ℕ) : ℝ))])
    (fun m => ?_) hdom
  have ha := aCoeff_le_exp_decay hτ ((m + 1 : ℕ) : ℤ)
  have hna : (((m + 1 : ℕ) : ℤ).natAbs : ℝ) = ((m + 1 : ℕ) : ℝ) := by norm_cast
  rw [hna] at ha
  have ha_sq : (aCoeff τ ((m + 1 : ℕ) : ℤ)) ^ 2 ≤
      (2 * Real.sinh (2 * τ)) ^ 2 * Real.exp (-8 * ((m + 1 : ℕ) : ℝ) * τ) := by
    have h1 : (aCoeff τ ((m + 1 : ℕ) : ℤ)) ^ 2 ≤
        (2 * Real.sinh (2 * τ) * Real.exp (-4 * ((m + 1 : ℕ) : ℝ) * τ)) ^ 2 :=
      pow_le_pow_left₀ (aCoeff_pos hτ _).le ha 2
    have h2 : (Real.exp (-4 * ((m + 1 : ℕ) : ℝ) * τ)) ^ 2 =
        Real.exp (-8 * ((m + 1 : ℕ) : ℝ) * τ) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rw [mul_pow, h2] at h1
    exact h1
  have hprod_le : (aCoeff τ ((m + 1 : ℕ) : ℤ)) ^ 2 * Real.exp (c * ((m + 1 : ℕ) : ℝ)) ≤
      (2 * Real.sinh (2 * τ)) ^ 2 * Real.exp (-(8 * τ - c) * ((m + 1 : ℕ) : ℝ)) := by
    calc
      (aCoeff τ ((m + 1 : ℕ) : ℤ)) ^ 2 * Real.exp (c * ((m + 1 : ℕ) : ℝ))
          ≤ ((2 * Real.sinh (2 * τ)) ^ 2 * Real.exp (-8 * ((m + 1 : ℕ) : ℝ) * τ)) *
              Real.exp (c * ((m + 1 : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right ha_sq (Real.exp_pos _).le
      _ = (2 * Real.sinh (2 * τ)) ^ 2 * Real.exp (-(8 * τ - c) * ((m + 1 : ℕ) : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have := mul_le_mul_of_nonneg_left hprod_le (Nat.cast_nonneg (m + 1))
  linarith

/-- Summability of `m * a_m² * sinh(2 m α)` for `0 < α < 4 τ`. -/
lemma summable_annulusI_terms {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) :
    Summable fun m : ℕ =>
      ((m + 1 : ℕ) : ℝ) * (aCoeff τ ((m + 1 : ℕ) : ℤ)) ^ 2 *
        Real.sinh (2 * ((m + 1 : ℕ) : ℝ) * α) := by
  have hτ : 0 < τ := by linarith
  refine Summable.of_nonneg_of_le
    (fun m => by
      have hsh : 0 < Real.sinh (2 * ((m + 1 : ℕ) : ℝ) * α) :=
        Real.sinh_pos_iff.2 (by positivity)
      positivity)
    (fun m => ?_) (summable_nat_mul_aCoeff_sq_exp hτ (c := 2 * α) (by linarith))
  have hsh_le : Real.sinh (2 * ((m + 1 : ℕ) : ℝ) * α) ≤
      Real.exp (2 * α * ((m + 1 : ℕ) : ℝ)) := by
    rw [Real.sinh_eq]
    have h1 : 2 * ((m + 1 : ℕ) : ℝ) * α = 2 * α * ((m + 1 : ℕ) : ℝ) := by ring
    rw [h1]
    have hpos1 := Real.exp_pos (2 * α * ((m + 1 : ℕ) : ℝ))
    have hpos2 := Real.exp_pos (-(2 * α * ((m + 1 : ℕ) : ℝ)))
    linarith
  exact mul_le_mul_of_nonneg_left hsh_le (by positivity)

/-- Helper combining `∑_{m ∈ ℤ} m a_m² e^{2 m s} = 2 ∑_{m=1}^∞ m a_m² sinh(2 m s)`
for any `|s| < 4 τ`. -/
private lemma tsum_int_mul_aCoeff_sq_exp {s τ : ℝ} (hτ : 0 < τ)
    (hs1 : -4 * τ < s) (hs2 : s < 4 * τ) :
    (∑' m : ℤ, (m : ℝ) * (aCoeff τ m) ^ 2 * (Real.exp s) ^ (2 * m)) =
      2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (aCoeff τ ((m + 1 : ℕ) : ℤ)) ^ 2 *
        Real.sinh (2 * ((m + 1 : ℕ) : ℝ) * s) := by
  let g : ℤ → ℝ := fun m => (m : ℝ) * (aCoeff τ m) ^ 2 * (Real.exp s) ^ (2 * m)
  have hpos_sum : Summable fun m : ℕ => g ((m : ℤ) + 1) := by
    refine (summable_nat_mul_aCoeff_sq_exp hτ (c := 2 * s) (by linarith)).congr fun m => ?_
    simp only [g]
    have hpow : (Real.exp s) ^ (2 * ((m : ℤ) + 1)) = Real.exp (2 * s * ((m + 1 : ℕ) : ℝ)) := by
      rw [zpow_eq_exp_mul_log (Real.exp_pos _), Real.log_exp]; congr 1; push_cast; ring
    rw [hpow]; push_cast; rfl
  have hneg_sum : Summable fun m : ℕ => g (-((m : ℤ) + 1)) := by
    refine ((summable_nat_mul_aCoeff_sq_exp hτ (c := -2 * s) (by linarith)).mul_left (-1)).congr fun m => ?_
    simp only [g]
    have hpow : (Real.exp s) ^ (2 * (-((m : ℤ) + 1))) = Real.exp (-2 * s * ((m + 1 : ℕ) : ℝ)) := by
      rw [zpow_eq_exp_mul_log (Real.exp_pos _), Real.log_exp]; congr 1; push_cast; ring
    rw [hpow, aCoeff_neg]; push_cast; ring
  change (∑' m : ℤ, g m) = _
  rw [tsum_of_add_one_of_neg_add_one hpos_sum hneg_sum]
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, add_zero, ← hpos_sum.tsum_add hneg_sum, ← tsum_mul_left]
  refine tsum_congr fun m => ?_
  simp only [g]
  have hpow1 : (Real.exp s) ^ (2 * ((m : ℤ) + 1)) = Real.exp (2 * ((m + 1 : ℕ) : ℝ) * s) := by
    rw [zpow_eq_exp_mul_log (Real.exp_pos _), Real.log_exp]; congr 1; push_cast; ring
  have hpow2 : (Real.exp s) ^ (2 * (-((m : ℤ) + 1))) = Real.exp (-(2 * ((m + 1 : ℕ) : ℝ) * s)) := by
    rw [zpow_eq_exp_mul_log (Real.exp_pos _), Real.log_exp]; congr 1; push_cast; ring
  rw [hpow1, hpow2, aCoeff_neg, Real.sinh_eq]
  push_cast
  ring

/-- Exact inner circle-integral evaluation `I₁ = -(2πi)⁻¹ ∮_{|w| = e^{-α}} conj(Q) Q' dw`
`= 2 ∑_{m=1}^∞ m a_m² sinh(2 m α)` (Manuscript §7.1). -/
theorem annulus_I1_circleIntegral_eq_sum {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) :
    -((2 * ↑π * I : ℂ)⁻¹ •
      ∮ w in C(0, Real.exp (-α)), starRingEnd ℂ (annulusQ τ w) * annulusQ' τ w) =
      ((annulusI α τ : ℝ) : ℂ) := by
  have hτ : 0 < τ := by linarith
  have hci := annulus_circleIntegral_conj_Q_mul_Q' (r := Real.exp (-α)) hτ
    (Real.exp_lt_exp.2 (by linarith)) (Real.exp_lt_exp.2 (by linarith))
  rw [hci, ← Complex.ofReal_neg]
  congr 1
  rw [tsum_int_mul_aCoeff_sq_exp hτ (by linarith) (by linarith)]
  simp only [annulusI]
  rw [← mul_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun m => ?_
  rw [show 2 * ((m + 1 : ℕ) : ℝ) * (-α) = -(2 * ((m + 1 : ℕ) : ℝ) * α) by ring, Real.sinh_neg]
  ring

/-- Exact outer circle-integral evaluation `I₂ = +(2πi)⁻¹ ∮_{|w| = e^β} conj(Q) Q' dw`
`= 2 ∑_{m=1}^∞ m a_m² sinh(2 m β)` (Manuscript §7.1). -/
theorem annulus_I2_circleIntegral_eq_sum {β τ : ℝ} (hβ : 0 < β) (hβτ : β < 4 * τ) :
    (2 * ↑π * I : ℂ)⁻¹ •
      ∮ w in C(0, Real.exp β), starRingEnd ℂ (annulusQ τ w) * annulusQ' τ w =
      ((annulusI β τ : ℝ) : ℂ) := by
  have hτ : 0 < τ := by linarith
  have hci := annulus_circleIntegral_conj_Q_mul_Q' (r := Real.exp β) hτ
    (Real.exp_lt_exp.2 (by linarith)) (Real.exp_lt_exp.2 (by linarith))
  rw [hci]
  congr 1
  rw [tsum_int_mul_aCoeff_sq_exp hτ (by linarith) (by linarith)]
  rfl

/-! ### 4D: Exact Elementary Two-Disk Rate Bound and Distance Monotonicity (Theorem 7.1) -/

/-- Strict positivity `I(α, τ) > 0` for all `0 < α < 4 τ`. -/
theorem annulusI_pos {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) :
    0 < annulusI α τ := by
  have hτ : 0 < τ := by linarith
  have hsum := summable_annulusI_terms hα hατ
  have h0_pos : 0 < ((0 + 1 : ℕ) : ℝ) * (aCoeff τ ((0 + 1 : ℕ) : ℤ)) ^ 2 *
      Real.sinh (2 * ((0 + 1 : ℕ) : ℝ) * α) := by
    have hsh : 0 < Real.sinh (2 * ((0 + 1 : ℕ) : ℝ) * α) :=
      Real.sinh_pos_iff.2 (by positivity)
    have ha := aCoeff_pos hτ ((0 + 1 : ℕ) : ℤ)
    positivity
  have h0_le := hsum.le_tsum 0 fun m _ => by
    have hsh : 0 < Real.sinh (2 * ((m + 1 : ℕ) : ℝ) * α) :=
      Real.sinh_pos_iff.2 (by positivity)
    positivity
  simp only [annulusI]
  linarith

/-- **Theorem 7.1(1) (Strict Distance Monotonicity, Manuscript §7.1)**:
For all `r₁, r₂ > 0` and `d > r₁ + r₂`,
`d · ∂γ/∂d = 2 (r₁ I₁ + r₂ I₂) = 4 ∑_{m=1}^∞ m a_m² (r₁ sinh(2 m α) + r₂ sinh(2 m β)) > 0`. -/
theorem theorem_7_1_distance_monotonicity {r₁ r₂ d : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    annulusDistDeriv r₁ r₂ d =
      4 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (aCoeff (coaxalTau r₁ r₂ d) ((m + 1 : ℕ) : ℤ)) ^ 2 *
        (r₁ * Real.sinh (2 * ((m + 1 : ℕ) : ℝ) * coaxalAlpha r₁ r₂ d) +
         r₂ * Real.sinh (2 * ((m + 1 : ℕ) : ℝ) * coaxalBeta r₁ r₂ d)) ∧
    0 < annulusDistDeriv r₁ r₂ d := by
  set α := coaxalAlpha r₁ r₂ d
  set β := coaxalBeta r₁ r₂ d
  set τ := coaxalTau r₁ r₂ d
  have hα : 0 < α := coaxalAlpha_pos hr₁ hr₂ hdisj
  have hβ : 0 < β := coaxalBeta_pos hr₁ hr₂ hdisj
  have hατ : α < 4 * τ := by simp only [τ, coaxalTau]; linarith
  have hβτ : β < 4 * τ := by simp only [τ, coaxalTau]; linarith
  have hsum1 := (summable_annulusI_terms hα hατ).mul_left r₁
  have hsum2 := (summable_annulusI_terms hβ hβτ).mul_left r₂
  constructor
  · simp only [annulusDistDeriv, annulusI]
    have hrew : 2 * (r₁ * (2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (aCoeff τ ((m + 1 : ℕ) : ℤ)) ^ 2 *
          Real.sinh (2 * ((m + 1 : ℕ) : ℝ) * α)) +
        r₂ * (2 * ∑' m : ℕ, ((m + 1 : ℕ) : ℝ) * (aCoeff τ ((m + 1 : ℕ) : ℤ)) ^ 2 *
          Real.sinh (2 * ((m + 1 : ℕ) : ℝ) * β))) =
        4 * ((∑' m : ℕ, r₁ * (((m + 1 : ℕ) : ℝ) * (aCoeff τ ((m + 1 : ℕ) : ℤ)) ^ 2 *
            Real.sinh (2 * ((m + 1 : ℕ) : ℝ) * α))) +
          (∑' m : ℕ, r₂ * (((m + 1 : ℕ) : ℝ) * (aCoeff τ ((m + 1 : ℕ) : ℤ)) ^ 2 *
            Real.sinh (2 * ((m + 1 : ℕ) : ℝ) * β)))) := by
      rw [tsum_mul_left, tsum_mul_left]
      ring
    rw [hrew, ← hsum1.tsum_add hsum2]
    congr 1
    refine tsum_congr fun m => by ring
  · simp only [annulusDistDeriv]
    have hI1 := annulusI_pos hα hατ
    have hI2 := annulusI_pos hβ hβτ
    positivity

/-- Term `T₁ = 2 a_0 ∑_{p=1}^∞ (1 - e^{-2 p α}) a_p` in Manuscript §7.1. -/
def annulusT1 (α τ : ℝ) : ℝ :=
  2 * aCoeff τ 0 *
    ∑' p : ℕ, (1 - Real.exp (-2 * ((p + 1 : ℕ) : ℝ) * α)) * aCoeff τ ((p + 1 : ℕ) : ℤ)

/-- Term `T₂ = ∑_{p, q ≥ 1} (3 - 2 e^{-2 max(p,q) α} - e^{-2 min(p,q) α}) a_p a_q`
in Manuscript §7.1. -/
def annulusT2 (α τ : ℝ) : ℝ :=
  ∑' p : ℕ × ℕ,
    (3 - 2 * Real.exp (-2 * ((max (p.1 + 1) (p.2 + 1) : ℕ) : ℝ) * α) -
      Real.exp (-2 * ((min (p.1 + 1) (p.2 + 1) : ℕ) : ℝ) * α)) *
      aCoeff τ ((p.1 + 1 : ℕ) : ℤ) * aCoeff τ ((p.2 + 1 : ℕ) : ℤ)

/-- Term `T₃ = ∑_{k=1}^∞ D_k (S_k - S_{k+1})² - ∑_{k=1}^∞ w_k S_k²` in Manuscript §7.1,
where `y = e^{2α}` and `S_k = c_{k-1}`. -/
def annulusT3 (α τ : ℝ) : ℝ :=
  (∑' k : ℕ, hardyD (Real.exp (2 * α)) (k + 1) *
      (cSeq τ (k : ℤ) - cSeq τ ((k + 1 : ℕ) : ℤ)) ^ 2) -
  (∑' k : ℕ, hardyW (Real.exp (2 * α)) (k + 1) * (cSeq τ (k : ℤ)) ^ 2)

/-- Summability of `w_{k+1} S_{k+1}²` for `S_{k+1} = cSeq τ k` and `0 < α < 4 τ`. -/
lemma summable_annulus_hardyW {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) :
    Summable fun k : ℕ => hardyW (Real.exp (2 * α)) (k + 1) * (cSeq τ (k : ℤ)) ^ 2 := by
  have hτ : 0 < τ := by linarith
  have hy : 1 < Real.exp (2 * α) := Real.one_lt_exp_iff.2 (by linarith)
  have hq_lt : Real.exp (2 * α - 8 * τ) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hgeom : Summable fun k : ℕ => Real.exp (2 * α - 4 * τ) * (Real.exp (2 * α - 8 * τ)) ^ k :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le hq_lt).mul_left _
  refine Summable.of_nonneg_of_le
    (fun k => mul_nonneg (hardyW_pos hy (Nat.succ_pos k)).le (sq_nonneg _))
    (fun k => ?_) hgeom
  have hw_le : hardyW (Real.exp (2 * α)) (k + 1) ≤ Real.exp (2 * α * ((k + 1 : ℕ) : ℝ)) := by
    simp only [hardyW, Nat.add_sub_cancel, ← Real.exp_nat_mul]
    have h1 : 0 ≤ Real.exp ((k : ℝ) * (2 * α)) := (Real.exp_pos _).le
    rw [mul_comm ((k + 1 : ℕ) : ℝ) (2 * α)]
    linarith
  have hc_sq : (cSeq τ (k : ℤ)) ^ 2 ≤ Real.exp (-4 * (2 * (k : ℝ) + 1) * τ) := by
    have h1 : (cSeq τ (k : ℤ)) ^ 2 ≤ (Real.exp (-2 * (2 * (k : ℝ) + 1) * τ)) ^ 2 :=
      pow_le_pow_left₀ (cSeq_pos τ _).le (cSeq_le_exp τ _) 2
    have h2 : (Real.exp (-2 * (2 * (k : ℝ) + 1) * τ)) ^ 2 =
        Real.exp (-4 * (2 * (k : ℝ) + 1) * τ) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    rwa [h2] at h1
  calc
    hardyW (Real.exp (2 * α)) (k + 1) * (cSeq τ (k : ℤ)) ^ 2
        ≤ Real.exp (2 * α * ((k + 1 : ℕ) : ℝ)) * Real.exp (-4 * (2 * (k : ℝ) + 1) * τ) :=
          mul_le_mul hw_le hc_sq (sq_nonneg _) (Real.exp_pos _).le
    _ = Real.exp (2 * α - 4 * τ) * (Real.exp (2 * α - 8 * τ)) ^ k := by
          rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
          congr 1; push_cast; ring

/-- Vanishing boundary term `u_N S_{N+1}² → 0` as `N → ∞` for `0 < α < 4 τ`. -/
lemma tendsto_annulus_hardy_bdry {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) :
    Tendsto (fun N : ℕ => hardyU (Real.exp (2 * α)) N * (cSeq τ (N : ℤ)) ^ 2) atTop (𝓝 0) := by
  have hτ : 0 < τ := by linarith
  have hy : 1 ≤ Real.exp (2 * α) := Real.one_le_exp (by linarith)
  refine squeeze_zero
    (fun N => mul_nonneg (by simp only [hardyU]; linarith [one_le_pow₀ hy (n := N)]) (sq_nonneg _))
    (fun N => ?_)
    (show Tendsto (fun N : ℕ => 2 * Real.exp (-4 * τ) * (Real.exp (2 * α - 8 * τ)) ^ N) atTop (𝓝 0) by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.2 (by linarith : 2 * α - 8 * τ < 0))).const_mul (2 * Real.exp (-4 * τ)))
  have hu_le : hardyU (Real.exp (2 * α)) N ≤ 2 * Real.exp (2 * α * (N : ℝ)) := by
    simp only [hardyU, ← Real.exp_nat_mul]
    rw [mul_comm (N : ℝ) (2 * α)]
    linarith
  have hc_sq : (cSeq τ (N : ℤ)) ^ 2 ≤ Real.exp (-4 * (2 * (N : ℝ) + 1) * τ) := by
    have h1 : (cSeq τ (N : ℤ)) ^ 2 ≤ (Real.exp (-2 * (2 * (N : ℝ) + 1) * τ)) ^ 2 :=
      pow_le_pow_left₀ (cSeq_pos τ _).le (cSeq_le_exp τ (N : ℤ)) 2
    have h2 : (Real.exp (-2 * (2 * (N : ℝ) + 1) * τ)) ^ 2 =
        Real.exp (-4 * (2 * (N : ℝ) + 1) * τ) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    exact le_trans h1 h2.le
  calc
    hardyU (Real.exp (2 * α)) N * (cSeq τ (N : ℤ)) ^ 2
        ≤ (2 * Real.exp (2 * α * (N : ℝ))) * Real.exp (-4 * (2 * (N : ℝ) + 1) * τ) :=
          mul_le_mul hu_le hc_sq (sq_nonneg _) (by positivity)
    _ = 2 * Real.exp (-4 * τ) * (Real.exp (2 * α - 8 * τ)) ^ N := by
          rw [← Real.exp_nat_mul]
          have hL : 2 * Real.exp (2 * α * (N : ℝ)) * Real.exp (-4 * (2 * (N : ℝ) + 1) * τ) =
              2 * Real.exp (2 * α * (N : ℝ) + -4 * (2 * (N : ℝ) + 1) * τ) := by
            rw [mul_assoc, ← Real.exp_add]
          have hR : 2 * Real.exp (-4 * τ) * Real.exp ((N : ℝ) * (2 * α - 8 * τ)) =
              2 * Real.exp (-4 * τ + (N : ℝ) * (2 * α - 8 * τ)) := by
            rw [mul_assoc, ← Real.exp_add]
          rw [hL, hR]; congr 2; ring

/-- Exact Tonelli tail-sum swap:
`∑_{p, q ≥ 1} (e^{2 min(p, q) α} - 1) a_p a_q = ∑_{k=1}^∞ w_k S_k²`. -/
lemma annulus_tonelli_tail_swap {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) :
    (∑' p : ℕ × ℕ,
        (Real.exp (2 * ((min p.1 p.2 + 1 : ℕ) : ℝ) * α) - 1) *
          aCoeff τ ((p.1 + 1 : ℕ) : ℤ) * aCoeff τ ((p.2 + 1 : ℕ) : ℤ)) =
      ∑' k : ℕ, hardyW (Real.exp (2 * α)) (k + 1) * (cSeq τ (k : ℤ)) ^ 2 := by
  have hτ : 0 < τ := by linarith
  set y : ℝ := Real.exp (2 * α)
  have hy : 1 < y := Real.one_lt_exp_iff.2 (by linarith)
  have htele_pow : ∀ m : ℕ, y ^ (m + 1) - 1 = ∑ k ∈ Finset.range (m + 1), hardyW y (k + 1) := by
    intro m
    induction m with
    | zero => simp [hardyW]
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
      simp only [hardyW, Nat.add_sub_cancel]
      ring
  have htele : ∀ m : ℕ, Real.exp (2 * ((m + 1 : ℕ) : ℝ) * α) - 1 =
      ∑ k ∈ Finset.range (m + 1), hardyW y (k + 1) := by
    intro m
    have hpow : Real.exp (2 * ((m + 1 : ℕ) : ℝ) * α) = y ^ (m + 1) := by
      simp only [y, ← Real.exp_nat_mul]; congr 1; ring
    rw [hpow, htele_pow]
  let G : (ℕ × ℕ) → ℕ → ℝ := fun pq k =>
    if k ≤ pq.1 ∧ k ≤ pq.2 then
      hardyW y (k + 1) * aCoeff τ ((pq.1 + 1 : ℕ) : ℤ) * aCoeff τ ((pq.2 + 1 : ℕ) : ℤ)
    else 0
  have hG_nonneg : ∀ pq k, 0 ≤ G pq k := fun pq k => by
    simp only [G]
    split_ifs
    · exact mul_nonneg (mul_nonneg (hardyW_pos hy (Nat.succ_pos k)).le
        (aCoeff_pos hτ _).le) (aCoeff_pos hτ _).le
    · exact le_rfl
  have hrow : ∀ pq : ℕ × ℕ, (∑' k : ℕ, G pq k) =
      (Real.exp (2 * ((min pq.1 pq.2 + 1 : ℕ) : ℝ) * α) - 1) *
        aCoeff τ ((pq.1 + 1 : ℕ) : ℤ) * aCoeff τ ((pq.2 + 1 : ℕ) : ℤ) := by
    intro pq
    rw [tsum_eq_sum (s := Finset.range (min pq.1 pq.2 + 1)) fun k hk => by
      simp only [Finset.mem_range, not_lt] at hk
      have hnot : ¬ (k ≤ pq.1 ∧ k ≤ pq.2) := by omega
      simp only [G, hnot, ↓reduceIte]]
    have hcongr : ∑ k ∈ Finset.range (min pq.1 pq.2 + 1), G pq k =
        ∑ k ∈ Finset.range (min pq.1 pq.2 + 1),
          hardyW y (k + 1) * (aCoeff τ ((pq.1 + 1 : ℕ) : ℤ) * aCoeff τ ((pq.2 + 1 : ℕ) : ℤ)) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [Finset.mem_range] at hk
      have hpos : k ≤ pq.1 ∧ k ≤ pq.2 := by omega
      simp only [G, hpos.1, hpos.2, and_self, ↓reduceIte]
      ring
    rw [hcongr, ← Finset.sum_mul, ← htele (min pq.1 pq.2)]
    ring
  have hcol : ∀ k : ℕ, (∑' pq : ℕ × ℕ, G pq k) =
      hardyW y (k + 1) * (cSeq τ (k : ℤ)) ^ 2 := by
    intro k
    have htail : HasSum (fun p : ℕ => if k ≤ p then aCoeff τ ((p + 1 : ℕ) : ℤ) else 0)
        (cSeq τ (k : ℤ)) := by
      have h1 := hasSum_aCoeff_tail hτ (k + 1)
      have hshift : (∑' p : ℕ, aCoeff τ (((k + 1) + p : ℕ) : ℤ)) = cSeq τ (k : ℤ) := by
        simpa [Nat.cast_add, add_sub_cancel_right] using h1.tsum_eq
      have hsum_all : Summable fun p : ℕ => if k ≤ p then aCoeff τ ((p + 1 : ℕ) : ℤ) else 0 := by
        refine Summable.of_nonneg_of_le (fun p => by split_ifs <;> [exact (aCoeff_pos hτ _).le; exact le_rfl])
          (fun p => by split_ifs <;> [exact le_rfl; exact (aCoeff_pos hτ _).le]) ?_
        exact (hasSum_aCoeff_tail hτ 1).summable.congr fun p => by
          congr 1; push_cast; ring
      have heq_tsum : (∑' p : ℕ, if k ≤ p then aCoeff τ ((p + 1 : ℕ) : ℤ) else 0) =
          ∑' m : ℕ, aCoeff τ (((k + 1) + m : ℕ) : ℤ) := by
        rw [← hsum_all.sum_add_tsum_nat_add k]
        have hzero : ∑ p ∈ Finset.range k, (if k ≤ p then aCoeff τ ((p + 1 : ℕ) : ℤ) else 0) = 0 :=
          Finset.sum_eq_zero fun p hp => by
            have hnot : ¬ k ≤ p := by simp only [Finset.mem_range] at hp; omega
            simp [hnot]
        rw [hzero, zero_add]
        refine tsum_congr fun m => ?_
        have hle : k ≤ m + k := by omega
        simp only [hle, ↓reduceIte]
        congr 1; push_cast; ring
      rw [← hshift, ← heq_tsum]
      exact hsum_all.hasSum
    have htail_norm : Summable fun p : ℕ =>
        ‖if k ≤ p then aCoeff τ ((p + 1 : ℕ) : ℤ) else 0‖ :=
      htail.summable.abs
    have hfac : ∀ pq : ℕ × ℕ, G pq k =
        hardyW y (k + 1) *
          ((if k ≤ pq.1 then aCoeff τ ((pq.1 + 1 : ℕ) : ℤ) else 0) *
           (if k ≤ pq.2 then aCoeff τ ((pq.2 + 1 : ℕ) : ℤ) else 0)) := by
      intro pq
      simp only [G]
      by_cases h1 : k ≤ pq.1 <;> by_cases h2 : k ≤ pq.2 <;> simp [h1, h2, mul_assoc]
    simp_rw [hfac]
    rw [tsum_mul_left, ← tsum_mul_tsum_of_summable_norm htail_norm htail_norm,
      htail.tsum_eq, sq]
  have hLHS_sum : Summable fun pq : ℕ × ℕ =>
      (Real.exp (2 * ((min pq.1 pq.2 + 1 : ℕ) : ℝ) * α) - 1) *
        aCoeff τ ((pq.1 + 1 : ℕ) : ℤ) * aCoeff τ ((pq.2 + 1 : ℕ) : ℤ) := by
    have hneg_sub : Summable fun pq : ℕ × ℕ =>
        aCoeff τ (-((pq.1 + 1 : ℕ) : ℤ)) * aCoeff τ (-((pq.2 + 1 : ℕ) : ℤ)) *
          Real.exp (-2 * (max (-((pq.1 + 1 : ℕ) : ℤ)) (-((pq.2 + 1 : ℕ) : ℤ)) : ℝ) * α) := by
      refine ((summable_poisson_double_sum hα hατ).comp_injective
        (i := fun pq : ℕ × ℕ => (-((pq.1 + 1 : ℕ) : ℤ), -((pq.2 + 1 : ℕ) : ℤ)))
        (fun a b hab => by
          simp only [Prod.mk.injEq] at hab
          exact Prod.ext (by omega) (by omega))).congr fun pq => ?_
      simp [Function.comp_apply]
    refine Summable.of_nonneg_of_le
      (fun pq => by
        have hexp : 1 ≤ Real.exp (2 * ((min pq.1 pq.2 + 1 : ℕ) : ℝ) * α) :=
          Real.one_le_exp (by positivity)
        have h1 := aCoeff_pos hτ ((pq.1 + 1 : ℕ) : ℤ)
        have h2 := aCoeff_pos hτ ((pq.2 + 1 : ℕ) : ℤ)
        nlinarith [mul_pos h1 h2])
      (fun pq => ?_) hneg_sub
    rw [aCoeff_neg, aCoeff_neg]
    have hmax : (max (-((pq.1 + 1 : ℕ) : ℤ)) (-((pq.2 + 1 : ℕ) : ℤ)) : ℝ) =
        -((min pq.1 pq.2 + 1 : ℕ) : ℝ) := by
      have : max (-((pq.1 + 1 : ℕ) : ℤ)) (-((pq.2 + 1 : ℕ) : ℤ)) =
          -((min pq.1 pq.2 + 1 : ℕ) : ℤ) := by omega
      exact_mod_cast this
    rw [hmax, show -2 * -((min pq.1 pq.2 + 1 : ℕ) : ℝ) * α =
      2 * ((min pq.1 pq.2 + 1 : ℕ) : ℝ) * α by ring]
    have h1 := aCoeff_pos hτ ((pq.1 + 1 : ℕ) : ℤ)
    have h2 := aCoeff_pos hτ ((pq.2 + 1 : ℕ) : ℤ)
    nlinarith [mul_pos h1 h2]
  have hRHS_sum : Summable fun k : ℕ => hardyW y (k + 1) * (cSeq τ (k : ℤ)) ^ 2 :=
    summable_annulus_hardyW hα hατ
  have henn : ENNReal.ofReal (∑' pq : ℕ × ℕ, ∑' k : ℕ, G pq k) =
      ENNReal.ofReal (∑' k : ℕ, ∑' pq : ℕ × ℕ, G pq k) := by
    have hrow_sum : ∀ pq : ℕ × ℕ, Summable fun k : ℕ => G pq k := fun pq => by
      refine summable_of_ne_finset_zero (s := Finset.range (min pq.1 pq.2 + 1)) fun k hk => ?_
      simp only [Finset.mem_range, not_lt] at hk
      have hnot : ¬ (k ≤ pq.1 ∧ k ≤ pq.2) := by omega
      simp only [G, hnot, ↓reduceIte]
    have hcol_sum : ∀ k : ℕ, Summable fun pq : ℕ × ℕ => G pq k := fun k => by
      have h1 : Summable fun p : ℕ => if k ≤ p then aCoeff τ ((p + 1 : ℕ) : ℤ) else 0 := by
        refine Summable.of_nonneg_of_le
          (fun p => by split_ifs <;> [exact (aCoeff_pos hτ _).le; exact le_rfl])
          (fun p => by split_ifs <;> [exact le_rfl; exact (aCoeff_pos hτ _).le])
          ((hasSum_aCoeff_tail hτ 1).summable.congr fun p => by congr 1; push_cast; ring)
      have hprod := (h1.mul_of_nonneg h1
        (fun p => by split_ifs <;> [exact (aCoeff_pos hτ _).le; exact le_rfl])
        (fun p => by split_ifs <;> [exact (aCoeff_pos hτ _).le; exact le_rfl])).mul_left
        (hardyW y (k + 1))
      refine hprod.congr fun pq => ?_
      simp only [G]
      by_cases h1 : k ≤ pq.1 <;> by_cases h2 : k ≤ pq.2 <;> simp [h1, h2, mul_assoc]
    have hL_s : Summable fun pq : ℕ × ℕ => ∑' k : ℕ, G pq k :=
      hLHS_sum.congr fun pq => (hrow pq).symm
    have hR_s : Summable fun k : ℕ => ∑' pq : ℕ × ℕ, G pq k :=
      hRHS_sum.congr fun k => (hcol k).symm
    rw [ENNReal.ofReal_tsum_of_nonneg (fun pq => tsum_nonneg (hG_nonneg pq)) hL_s,
      ENNReal.ofReal_tsum_of_nonneg (fun k => tsum_nonneg fun pq => hG_nonneg pq k) hR_s]
    simp_rw [fun pq => ENNReal.ofReal_tsum_of_nonneg (hG_nonneg pq) (hrow_sum pq),
      fun k => ENNReal.ofReal_tsum_of_nonneg (fun pq => hG_nonneg pq k) (hcol_sum k)]
    exact ENNReal.tsum_comm
  have heq := (ENNReal.ofReal_eq_ofReal_iff
    (tsum_nonneg fun pq => tsum_nonneg (hG_nonneg pq))
    (tsum_nonneg fun k => tsum_nonneg fun pq => hG_nonneg pq k)).1 henn
  simpa only [hrow, hcol] using heq

/-- **Exact Decomposition `1 - (m₁ / r₁ - 2 I₁) = T₁ + T₂ + T₃` (Manuscript §7.1)**:
For all `0 < α < 4 τ`, `1 - annulusRate α τ = annulusT1 α τ + annulusT2 α τ + annulusT3 α τ`. -/
theorem annulus_rate_one_sub_decomp {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) :
    1 - annulusRate α τ = annulusT1 α τ + annulusT2 α τ + annulusT3 α τ := by
  have hτ : 0 < τ := by linarith
  set y : ℝ := Real.exp (2 * α)
  -- Step 1: Express `1 - m₁/r₁` as `∑_{m, ℓ ∈ ℤ} (1 - e^{-2 max(m, ℓ) α}) a_m a_ℓ`
  have ha_sum : Summable (aCoeff τ) := (hasSum_aCoeff_one hτ).summable
  have h1_eq : (1 : ℝ) = ∑' p : ℤ × ℤ, aCoeff τ p.1 * aCoeff τ p.2 := by
    have h1 := (hasSum_aCoeff_one hτ).tsum_eq
    have ha_norm : Summable fun m : ℤ => ‖aCoeff τ m‖ :=
      ha_sum.congr fun m => (Real.norm_of_nonneg (aCoeff_pos hτ m).le).symm
    rw [← one_mul (1 : ℝ), ← h1, tsum_mul_tsum_of_summable_norm ha_norm ha_norm]
  have hprod_sum : Summable fun p : ℤ × ℤ => aCoeff τ p.1 * aCoeff τ p.2 :=
    ha_sum.mul_of_nonneg ha_sum (fun m => (aCoeff_pos hτ m).le) (fun m => (aCoeff_pos hτ m).le)
  have hpo_sum := summable_poisson_double_sum hα hατ
  let F : ℤ → ℤ → ℝ := fun m ℓ =>
    aCoeff τ m * aCoeff τ ℓ - aCoeff τ m * aCoeff τ ℓ * Real.exp (-2 * (max m ℓ : ℝ) * α)
  have hF_sum : Summable fun p : ℤ × ℤ => F p.1 p.2 := hprod_sum.sub hpo_sum
  have h1_sub_M : 1 - annulusMOverR α τ = ∑' m : ℤ, ∑' ℓ : ℤ, F m ℓ := by
    rw [annulus_poisson_energy_eq_double_sum hα hατ, h1_eq, ← hprod_sum.tsum_sub hpo_sum,
      hF_sum.tsum_prod]
  -- Step 2: Split inner and outer `ℤ` sums via `tsum_of_add_one_of_neg_add_one`
  have hF_row : ∀ m : ℤ, Summable (F m) := fun m => hF_sum.prod_factor m
  have hF_row_split : ∀ m : ℤ, (∑' ℓ : ℤ, F m ℓ) =
      (∑' q : ℕ, F m ((q : ℤ) + 1)) + F m 0 + ∑' q : ℕ, F m (-((q : ℤ) + 1)) := fun m =>
    tsum_of_add_one_of_neg_add_one
      ((hF_row m).comp_injective fun _ _ h => by omega)
      ((hF_row m).comp_injective fun _ _ h => by omega)
  have houter_sum : Summable fun m : ℤ => ∑' ℓ : ℤ, F m ℓ := hF_sum.prod
  have houter_split : (∑' m : ℤ, ∑' ℓ : ℤ, F m ℓ) =
      (∑' p : ℕ, ∑' ℓ : ℤ, F ((p : ℤ) + 1) ℓ) +
      (∑' ℓ : ℤ, F 0 ℓ) +
      (∑' p : ℕ, ∑' ℓ : ℤ, F (-((p : ℤ) + 1)) ℓ) :=
    tsum_of_add_one_of_neg_add_one
      (houter_sum.comp_injective fun _ _ h => by omega)
      (houter_sum.comp_injective fun _ _ h => by omega)
  -- Helper summabilities for each of the 9 blocks
  have ha_nat : Summable fun p : ℕ => aCoeff τ ((p + 1 : ℕ) : ℤ) :=
    (hasSum_aCoeff_tail hτ 1).summable.congr fun p => by congr 1; push_cast; ring
  have hS_0p : Summable fun q : ℕ => F 0 ((q : ℤ) + 1) :=
    (hF_row 0).comp_injective fun _ _ h => by omega
  have hS_p0 : Summable fun p : ℕ => F ((p : ℤ) + 1) 0 :=
    hF_sum.comp_injective (i := fun p : ℕ => (((p : ℤ) + 1), (0 : ℤ)))
      fun _ _ h => by simp only [Prod.mk.injEq] at h; omega
  have hS_pp : Summable fun pq : ℕ × ℕ => F ((pq.1 : ℤ) + 1) ((pq.2 : ℤ) + 1) :=
    hF_sum.comp_injective (i := fun pq : ℕ × ℕ => (((pq.1 : ℤ) + 1), ((pq.2 : ℤ) + 1)))
      fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hS_pn : Summable fun pq : ℕ × ℕ => F ((pq.1 : ℤ) + 1) (-((pq.2 : ℤ) + 1)) :=
    hF_sum.comp_injective (i := fun pq : ℕ × ℕ => (((pq.1 : ℤ) + 1), (-((pq.2 : ℤ) + 1))))
      fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hS_np : Summable fun pq : ℕ × ℕ => F (-((pq.1 : ℤ) + 1)) ((pq.2 : ℤ) + 1) :=
    hF_sum.comp_injective (i := fun pq : ℕ × ℕ => ((-((pq.1 : ℤ) + 1)), ((pq.2 : ℤ) + 1)))
      fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  have hS_nn : Summable fun pq : ℕ × ℕ => F (-((pq.1 : ℤ) + 1)) (-((pq.2 : ℤ) + 1)) :=
    hF_sum.comp_injective (i := fun pq : ℕ × ℕ => ((-((pq.1 : ℤ) + 1)), (-((pq.2 : ℤ) + 1))))
      fun a b h => by simp only [Prod.mk.injEq] at h; exact Prod.ext (by omega) (by omega)
  -- Vanishing blocks: `(0, 0)`, `(0, -q-1)`, `(-p-1, 0)`
  have hF00 : F 0 0 = 0 := by simp [F]
  have hF0n : ∀ q : ℕ, F 0 (-((q : ℤ) + 1)) = 0 := fun q => by
    have hle : (((-((q : ℤ) + 1) : ℤ) : ℝ)) ≤ ((0 : ℤ) : ℝ) := by exact_mod_cast (by omega : -((q : ℤ) + 1) ≤ 0)
    have hmax : max ((0 : ℤ) : ℝ) (((-((q : ℤ) + 1) : ℤ) : ℝ)) = 0 := by
      rw [max_eq_left hle, Int.cast_zero]
    simp only [F, hmax, mul_zero, zero_mul, Real.exp_zero, mul_one, sub_self]
  have hFn0 : ∀ p : ℕ, F (-((p : ℤ) + 1)) 0 = 0 := fun p => by
    have hle : (((-((p : ℤ) + 1) : ℤ) : ℝ)) ≤ ((0 : ℤ) : ℝ) := by exact_mod_cast (by omega : -((p : ℤ) + 1) ≤ 0)
    have hmax : max (((-((p : ℤ) + 1) : ℤ) : ℝ)) ((0 : ℤ) : ℝ) = 0 := by
      rw [max_eq_right hle, Int.cast_zero]
    simp only [F, hmax, mul_zero, zero_mul, Real.exp_zero, mul_one, sub_self]
  -- Evaluate the 3 outer branches
  have hbranch0 : (∑' ℓ : ℤ, F 0 ℓ) = ∑' q : ℕ, F 0 ((q : ℤ) + 1) := by
    rw [hF_row_split 0, hF00, add_zero]
    simp only [hF0n, tsum_zero, add_zero]
  have hbranchP : (∑' p : ℕ, ∑' ℓ : ℤ, F ((p : ℤ) + 1) ℓ) =
      (∑' pq : ℕ × ℕ, F ((pq.1 : ℤ) + 1) ((pq.2 : ℤ) + 1)) +
      (∑' p : ℕ, F ((p : ℤ) + 1) 0) +
      (∑' pq : ℕ × ℕ, F ((pq.1 : ℤ) + 1) (-((pq.2 : ℤ) + 1))) := by
    simp_rw [hF_row_split]
    rw [(hS_pp.prod.add hS_p0).tsum_add hS_pn.prod, hS_pp.prod.tsum_add hS_p0,
      ← hS_pp.tsum_prod, ← hS_pn.tsum_prod]
  have hbranchN : (∑' p : ℕ, ∑' ℓ : ℤ, F (-((p : ℤ) + 1)) ℓ) =
      (∑' pq : ℕ × ℕ, F (-((pq.1 : ℤ) + 1)) ((pq.2 : ℤ) + 1)) +
      (∑' pq : ℕ × ℕ, F (-((pq.1 : ℤ) + 1)) (-((pq.2 : ℤ) + 1))) := by
    simp_rw [hF_row_split, hFn0, add_zero]
    rw [hS_np.prod.tsum_add hS_nn.prod, ← hS_np.tsum_prod, ← hS_nn.tsum_prod]
  -- Identify `T₁`, `T₂`, and the `(-p-1, -q-1)` sum
  have hT1_eq : (∑' p : ℕ, F ((p : ℤ) + 1) 0) + (∑' q : ℕ, F 0 ((q : ℤ) + 1)) = annulusT1 α τ := by
    have h1 : (∑' p : ℕ, F ((p : ℤ) + 1) 0) =
        aCoeff τ 0 * ∑' p : ℕ, (1 - Real.exp (-2 * ((p + 1 : ℕ) : ℝ) * α)) * aCoeff τ ((p + 1 : ℕ) : ℤ) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun p => ?_
      have hmax : max ((((p : ℤ) + 1 : ℤ) : ℝ)) ((0 : ℤ) : ℝ) = ((p + 1 : ℕ) : ℝ) := by
        rw [max_eq_left (by push_cast; linarith)]; push_cast; rfl
      simp only [F, hmax]; push_cast; ring
    have h2 : (∑' q : ℕ, F 0 ((q : ℤ) + 1)) =
        aCoeff τ 0 * ∑' q : ℕ, (1 - Real.exp (-2 * ((q + 1 : ℕ) : ℝ) * α)) * aCoeff τ ((q + 1 : ℕ) : ℤ) := by
      rw [← tsum_mul_left]
      refine tsum_congr fun q => ?_
      have hmax : max ((0 : ℤ) : ℝ) ((((q : ℤ) + 1 : ℤ) : ℝ)) = ((q + 1 : ℕ) : ℝ) := by
        rw [max_eq_right (by push_cast; linarith)]; push_cast; rfl
      simp only [F, hmax]; push_cast; ring
    rw [h1, h2, annulusT1]
    ring
  have hT2_eq : (∑' pq : ℕ × ℕ, F ((pq.1 : ℤ) + 1) ((pq.2 : ℤ) + 1)) +
      (∑' pq : ℕ × ℕ, F ((pq.1 : ℤ) + 1) (-((pq.2 : ℤ) + 1))) +
      (∑' pq : ℕ × ℕ, F (-((pq.1 : ℤ) + 1)) ((pq.2 : ℤ) + 1)) = annulusT2 α τ := by
    rw [← hS_pp.tsum_add hS_pn, ← (hS_pp.add hS_pn).tsum_add hS_np]
    simp only [annulusT2]
    refine tsum_congr fun pq => ?_
    have hmax_pp : max ((((pq.1 : ℤ) + 1 : ℤ) : ℝ)) ((((pq.2 : ℤ) + 1 : ℤ) : ℝ)) =
        ((max (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) := by
      rcases le_total pq.1 pq.2 with hle | hle
      · rw [max_eq_right (Nat.add_le_add_right hle 1),
          max_eq_right (by push_cast; exact_mod_cast Nat.add_le_add_right hle 1)]
        push_cast; rfl
      · rw [max_eq_left (Nat.add_le_add_right hle 1),
          max_eq_left (by push_cast; exact_mod_cast Nat.add_le_add_right hle 1)]
        push_cast; rfl
    have hmax_pn : max ((((pq.1 : ℤ) + 1 : ℤ) : ℝ)) (((-((pq.2 : ℤ) + 1) : ℤ) : ℝ)) =
        ((pq.1 + 1 : ℕ) : ℝ) := by
      rw [max_eq_left (by push_cast; linarith)]; push_cast; rfl
    have hmax_np : max (((-((pq.1 : ℤ) + 1) : ℤ) : ℝ)) ((((pq.2 : ℤ) + 1 : ℤ) : ℝ)) =
        ((pq.2 + 1 : ℕ) : ℝ) := by
      rw [max_eq_right (by push_cast; linarith)]; push_cast; rfl
    simp only [F, hmax_pp, hmax_pn, hmax_np, aCoeff_neg]
    have hminmax : Real.exp (-2 * ((pq.1 + 1 : ℕ) : ℝ) * α) +
        Real.exp (-2 * ((pq.2 + 1 : ℕ) : ℝ) * α) =
        Real.exp (-2 * ((max (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) * α) +
        Real.exp (-2 * ((min (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) * α) := by
      rcases le_total pq.1 pq.2 with hle | hle
      · rw [max_eq_right (Nat.add_le_add_right hle 1), min_eq_left (Nat.add_le_add_right hle 1)]; ring
      · rw [max_eq_left (Nat.add_le_add_right hle 1), min_eq_right (Nat.add_le_add_right hle 1)]
    push_cast at hminmax ⊢
    linear_combination -(aCoeff τ ((pq.1 : ℤ) + 1) * aCoeff τ ((pq.2 : ℤ) + 1)) * hminmax
  have hNN_eq : (∑' pq : ℕ × ℕ, F (-((pq.1 : ℤ) + 1)) (-((pq.2 : ℤ) + 1))) =
      -(∑' k : ℕ, hardyW (Real.exp (2 * α)) (k + 1) * (cSeq τ (k : ℤ)) ^ 2) := by
    rw [← annulus_tonelli_tail_swap hα hατ, ← tsum_neg]
    refine tsum_congr fun pq => ?_
    have hmax_nn : max (((-((pq.1 : ℤ) + 1) : ℤ) : ℝ)) (((-((pq.2 : ℤ) + 1) : ℤ) : ℝ)) =
        -((min pq.1 pq.2 + 1 : ℕ) : ℝ) := by
      rcases le_total pq.1 pq.2 with hle | hle
      · rw [min_eq_left hle, max_eq_left (by
          have : (pq.1 : ℝ) ≤ (pq.2 : ℝ) := Nat.cast_le.2 hle
          push_cast; linarith)]
        push_cast; ring
      · rw [min_eq_right hle, max_eq_right (by
          have : (pq.2 : ℝ) ≤ (pq.1 : ℝ) := Nat.cast_le.2 hle
          push_cast; linarith)]
        push_cast; ring
    simp only [F, hmax_nn, aCoeff_neg]
    have hexp : -2 * -((min pq.1 pq.2 + 1 : ℕ) : ℝ) * α =
        2 * ((min pq.1 pq.2 + 1 : ℕ) : ℝ) * α := by ring
    rw [hexp]
    push_cast
    ring
  have h2I_eq : 2 * annulusI α τ =
      ∑' k : ℕ, hardyD (Real.exp (2 * α)) (k + 1) *
        (cSeq τ (k : ℤ) - cSeq τ ((k + 1 : ℕ) : ℤ)) ^ 2 := by
    simp only [annulusI]
    rw [← mul_assoc, ← tsum_mul_left]
    refine tsum_congr fun k => ?_
    have ha_eq : cSeq τ (k : ℤ) - cSeq τ ((k + 1 : ℕ) : ℤ) = aCoeff τ ((k + 1 : ℕ) : ℤ) := by
      simp only [aCoeff, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    rw [ha_eq]
    simp only [hardyD, ← Real.exp_nat_mul, ← Real.exp_neg, Real.sinh_eq]
    have h1 : ((k + 1 : ℕ) : ℝ) * (2 * α) = 2 * ((k + 1 : ℕ) : ℝ) * α := by ring
    rw [h1]
    ring
  simp only [annulusRate, annulusT3]
  have h1_sub_rate : 1 - (annulusMOverR α τ - 2 * annulusI α τ) =
      (1 - annulusMOverR α τ) + 2 * annulusI α τ := by ring
  rw [h1_sub_rate, h1_sub_M, houter_split, hbranch0, hbranchP, hbranchN, h2I_eq]
  linarith [hT1_eq, hT2_eq, hNN_eq]

/-- Strict positivity `T₁ > 0` for all `0 < α < 4 τ`. -/
lemma annulusT1_pos {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) : 0 < annulusT1 α τ := by
  have hτ : 0 < τ := by linarith
  have hterm_nonneg : ∀ p : ℕ,
      0 ≤ (1 - Real.exp (-2 * ((p + 1 : ℕ) : ℝ) * α)) * aCoeff τ ((p + 1 : ℕ) : ℤ) := fun p => by
    have hneg : -2 * ((p + 1 : ℕ) : ℝ) * α ≤ 0 := by
      have : (0 : ℝ) < ((p + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos p)
      nlinarith
    exact mul_nonneg (sub_nonneg.2 (Real.exp_le_one_iff.2 hneg)) (aCoeff_pos hτ _).le
  have hsum : Summable fun p : ℕ =>
      (1 - Real.exp (-2 * ((p + 1 : ℕ) : ℝ) * α)) * aCoeff τ ((p + 1 : ℕ) : ℤ) := by
    have ha : Summable fun p : ℕ => aCoeff τ ((p + 1 : ℕ) : ℤ) :=
      (hasSum_aCoeff_tail hτ 1).summable.congr fun p => by congr 1; push_cast; ring
    refine Summable.of_nonneg_of_le hterm_nonneg (fun p => ?_) ha
    have h1 : 1 - Real.exp (-2 * ((p + 1 : ℕ) : ℝ) * α) ≤ 1 := by
      linarith [Real.exp_pos (-2 * ((p + 1 : ℕ) : ℝ) * α)]
    nlinarith [aCoeff_pos hτ ((p + 1 : ℕ) : ℤ)]
  have h0_pos : 0 < (1 - Real.exp (-2 * ((0 + 1 : ℕ) : ℝ) * α)) * aCoeff τ ((0 + 1 : ℕ) : ℤ) := by
    have hlt : Real.exp (-2 * ((0 + 1 : ℕ) : ℝ) * α) < 1 :=
      Real.exp_lt_one_iff.2 (by simp; linarith)
    exact mul_pos (by linarith) (aCoeff_pos hτ _)
  have h0_le := hsum.le_tsum 0 fun p _ => hterm_nonneg p
  simp only [annulusT1]
  have ha0 := aCoeff_pos hτ 0
  have htsum_pos : 0 < ∑' p : ℕ, (1 - Real.exp (-2 * ((p + 1 : ℕ) : ℝ) * α)) *
      aCoeff τ ((p + 1 : ℕ) : ℤ) := lt_of_lt_of_le h0_pos h0_le
  positivity

/-- Strict positivity `T₂ > 0` for all `0 < α < 4 τ`. -/
lemma annulusT2_pos {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) : 0 < annulusT2 α τ := by
  have hτ : 0 < τ := by linarith
  have ha : Summable fun p : ℕ => aCoeff τ ((p + 1 : ℕ) : ℤ) :=
    (hasSum_aCoeff_tail hτ 1).summable.congr fun p => by congr 1; push_cast; ring
  have hdom : Summable fun pq : ℕ × ℕ =>
      3 * (aCoeff τ ((pq.1 + 1 : ℕ) : ℤ) * aCoeff τ ((pq.2 + 1 : ℕ) : ℤ)) :=
    (ha.mul_of_nonneg ha (fun p => (aCoeff_pos hτ _).le) (fun p => (aCoeff_pos hτ _).le)).mul_left 3
  have hterm_nonneg : ∀ pq : ℕ × ℕ,
      0 ≤ (3 - 2 * Real.exp (-2 * ((max (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) * α) -
          Real.exp (-2 * ((min (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) * α)) *
          aCoeff τ ((pq.1 + 1 : ℕ) : ℤ) * aCoeff τ ((pq.2 + 1 : ℕ) : ℤ) := fun pq => by
    have h1 : Real.exp (-2 * ((max (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) * α) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        have : (0 : ℝ) ≤ ((max (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith)
    have h2 : Real.exp (-2 * ((min (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) * α) ≤ 1 :=
      Real.exp_le_one_iff.2 (by
        have : (0 : ℝ) ≤ ((min (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) := Nat.cast_nonneg _
        nlinarith)
    have ha1 := aCoeff_pos hτ ((pq.1 + 1 : ℕ) : ℤ)
    have ha2 := aCoeff_pos hτ ((pq.2 + 1 : ℕ) : ℤ)
    nlinarith [mul_pos ha1 ha2]
  have hsum : Summable fun pq : ℕ × ℕ =>
      (3 - 2 * Real.exp (-2 * ((max (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) * α) -
        Real.exp (-2 * ((min (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) * α)) *
        aCoeff τ ((pq.1 + 1 : ℕ) : ℤ) * aCoeff τ ((pq.2 + 1 : ℕ) : ℤ) := by
    refine Summable.of_nonneg_of_le hterm_nonneg (fun pq => ?_) hdom
    have h1 := Real.exp_pos (-2 * ((max (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) * α)
    have h2 := Real.exp_pos (-2 * ((min (pq.1 + 1) (pq.2 + 1) : ℕ) : ℝ) * α)
    have ha1 := aCoeff_pos hτ ((pq.1 + 1 : ℕ) : ℤ)
    have ha2 := aCoeff_pos hτ ((pq.2 + 1 : ℕ) : ℤ)
    nlinarith [mul_pos ha1 ha2]
  have h0_pos : 0 < (3 - 2 * Real.exp (-2 * ((max (0 + 1) (0 + 1) : ℕ) : ℝ) * α) -
      Real.exp (-2 * ((min (0 + 1) (0 + 1) : ℕ) : ℝ) * α)) *
      aCoeff τ ((0 + 1 : ℕ) : ℤ) * aCoeff τ ((0 + 1 : ℕ) : ℤ) := by
    have hlt : Real.exp (-2 * ((1 : ℕ) : ℝ) * α) < 1 :=
      Real.exp_lt_one_iff.2 (by simp; linarith)
    have ha1 := aCoeff_pos hτ ((0 + 1 : ℕ) : ℤ)
    simp only [Nat.zero_add, max_self, min_self]
    nlinarith [mul_pos ha1 ha1]
  have h0_le := hsum.le_tsum (0, 0) fun pq _ => hterm_nonneg pq
  simp only [annulusT2]
  linarith

/-- Strict positivity `T₃ > 0` for all `0 < α < 4 τ`, directly via the Weighted Exponential
Hardy Inequality `weighted_exponential_hardy_strict_pos` (Manuscript §7.1). -/
lemma annulusT3_pos {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) : 0 < annulusT3 α τ := by
  set y : ℝ := Real.exp (2 * α)
  have hy : 1 < y := Real.one_lt_exp_iff.2 (by linarith)
  let S : ℕ → ℝ := fun k => cSeq τ ((k : ℤ) - 1)
  have hS1 : S 1 ≠ 0 := (cSeq_pos τ _).ne'
  have hD_sum : Summable fun k : ℕ => hardyD y (k + 1) * (S (k + 1) - S (k + 2)) ^ 2 := by
    refine ((summable_annulusI_terms hα hατ).mul_left 4).congr fun k => ?_
    have hdiff : S (k + 1) - S (k + 2) = aCoeff τ ((k + 1 : ℕ) : ℤ) := by
      simp only [S, aCoeff, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      ring_nf
    rw [hdiff]
    simp only [hardyD, y, ← Real.exp_nat_mul, ← Real.exp_neg, Real.sinh_eq]
    have h1 : ((k + 1 : ℕ) : ℝ) * (2 * α) = 2 * ((k + 1 : ℕ) : ℝ) * α := by ring
    rw [h1]
    ring
  have hW_sum : Summable fun k : ℕ => hardyW y (k + 1) * (S (k + 1)) ^ 2 := by
    refine (summable_annulus_hardyW hα hατ).congr fun k => ?_
    simp only [S, y, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hbdry : Tendsto (fun N : ℕ => hardyU y N * (S (N + 1)) ^ 2) atTop (𝓝 0) := by
    refine (tendsto_annulus_hardy_bdry hα hατ).congr fun N => ?_
    simp only [S, y, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have hstrict := weighted_exponential_hardy_strict_pos hy hS1 hD_sum hW_sum hbdry
  convert hstrict using 1
  simp only [annulusT3, S, y, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  congr 1
  refine tsum_congr fun k => ?_
  have : ((k : ℤ) + (2 : ℕ) - 1) = (k : ℤ) + 1 := by omega
  rw [this]

/-- **Theorem 7.1(2) (Strict Pointwise Rate Bound, Manuscript §7.1)**:
For ALL `0 < α < 4 τ` (in particular for both `α` and `β` of any disjoint unequal two-disk
configuration with `τ = (α + β) / 2`), `∂γ/∂r_j = m_j / r_j - 2 I_j < 1`. -/
theorem theorem_7_1_rate_lt_one {α τ : ℝ} (hα : 0 < α) (hατ : α < 4 * τ) :
    annulusRate α τ < 1 := by
  have hdec := annulus_rate_one_sub_decomp hα hατ
  have h1 := annulusT1_pos hα hατ
  have h2 := annulusT2_pos hα hατ
  have h3 := annulusT3_pos hα hατ
  linarith

/-- **Theorem 7.1 (Elementary Two-Unequal-Disk Rate and Distance Monotonicity, Manuscript §7.1)**:
For ALL `r₁, r₂ > 0` and `d > r₁ + r₂`:
1. `d · ∂γ/∂d = 2 (r₁ I₁ + r₂ I₂) > 0` (Strict Distance Monotonicity);
2. `∂γ/∂r₁ = m₁ / r₁ - 2 I₁ < 1` and `∂γ/∂r₂ = m₂ / r₂ - 2 I₂ < 1` (Strict Pointwise Rate Bound). -/
theorem theorem_7_1_two_disk_elem {r₁ r₂ d : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hdisj : r₁ + r₂ < d) :
    0 < annulusDistDeriv r₁ r₂ d ∧
    annulusRate (coaxalAlpha r₁ r₂ d) (coaxalTau r₁ r₂ d) < 1 ∧
    annulusRate (coaxalBeta r₁ r₂ d) (coaxalTau r₁ r₂ d) < 1 := by
  have hα : 0 < coaxalAlpha r₁ r₂ d := coaxalAlpha_pos hr₁ hr₂ hdisj
  have hβ : 0 < coaxalBeta r₁ r₂ d := coaxalBeta_pos hr₁ hr₂ hdisj
  have hατ : coaxalAlpha r₁ r₂ d < 4 * coaxalTau r₁ r₂ d := by
    simp only [coaxalTau]; linarith
  have hβτ : coaxalBeta r₁ r₂ d < 4 * coaxalTau r₁ r₂ d := by
    simp only [coaxalTau]; linarith
  exact ⟨(theorem_7_1_distance_monotonicity hr₁ hr₂ hdisj).2,
    theorem_7_1_rate_lt_one hα hατ,
    theorem_7_1_rate_lt_one hβ hβτ⟩

end

end AnalyticCapacitySubadditivity
