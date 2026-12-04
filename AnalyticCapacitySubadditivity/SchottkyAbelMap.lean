import AnalyticCapacitySubadditivity.SchottkyGroupCore
import AnalyticCapacitySubadditivity.CircleHarmonicMeasures
import AnalyticCapacitySubadditivity.ComplexInfiniteProduct
import AnalyticCapacitySubadditivity.SchottkyFayAbstract

/-!
# Schottky–Burnside Abel Map, Exact Identification `poincareForm = nuForm`, and `b`-Period Matrix

This module connects the Burnside–Schottky Poincaré 1-forms `poincareForm` from
`SchottkyGroupCore.lean` to the harmonic-measure 1-forms `nuForm`, period matrix
`periodMatrix_hm`, boundary tangent vector `wVec_hm`, and evaluation vector `eVec_hm_along_path`
from `CircleHarmonicMeasures.lean`, and constructs the concrete Abel map `abelInf_sk`
satisfying all Abel-map axioms of `SchottkyFayData` (`SchottkyFayAbstract.lean`).

## Main Results
1. **Exact Index Agreement & Domain Inclusions**:
   - `activeIdx_eq_hm`, `activeIdx_eq_sfa`, `refIdx_eq_hm`, `refIdx_eq_sfa`, `circleInv_ref_eq_σ_n`.
   - `schottkyLam0`, `doubleScaledDomain_subset_extDomainScaled` (`⊆ extDomainScaled (7 / 8)`),
     and `doubleScaledDomain_subset_extDomainScaled_three_quarters` (`⊆ extDomainScaled (3 / 4)`).
2. **Exact Identification `poincareForm = nuForm`**:
   - `poincareForm_eq_nuForm_compl` and `poincareForm_eq_nuForm_scaled`.
   - `poincareForm_radialPoint_mul_tau`: exact match with `wVec_hm`.
3. **Single-Valued Burnside Exponential `burnsideExp` (`E_k`)**:
   - `burnsideExp_differentiableOn`, `burnsideExp_ne_zero`, `burnsideExp_sub_one_isBigO_inv`.
   - `burnsideExp_logDeriv`: `E_k'(z) / E_k(z) = 2πi v_k(z)`.
   - `burnsideExp_schwarz`: `E_k(σ_n z) * conj(E_k z) = E_k(z_n)`.
   - `burnsideExp_ratio_plPath`: FTC along piecewise-linear paths.
   - `burnsideExp_shift_genSL2`: `E_j(θ_k z) = exp(2π T_{kj}) E_j(z)` with `T = periodMatrix_hm`.
4. **Concrete Abel Map `abelInf_sk`**:
   - `abelInf_sk_exp`, `abelInf_sk_loc_with_deriv`, `abelInf_sk_loc`, `abelInf_sk_shift`,
     `abelInf_sk_decay`, and `abelInf_sk_eVec_mod_int` matching `eVec_hm_along_path` mod `ℤ`.
-/

open Complex Metric Set Filter Topology
open scoped Real Matrix

namespace AnalyticCapacitySubadditivity.Schottky

noncomputable section

/-!
## Section 1: Exact Index Agreement, Scaling Factor, and `doubleScaledDomain ⊆ extDomainScaled`
-/

lemma activeIdx_eq_hm {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    Schottky.activeIdx A hcard = AnalyticCapacitySubadditivity.activeIdx A hcard := rfl

lemma activeIdx_eq_sfa {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    Schottky.activeIdx A hcard = sfaActiveIdx A hcard := rfl

lemma refIdx_eq_hm {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    Schottky.refIdx A hcard = AnalyticCapacitySubadditivity.refIdx A hcard := rfl

lemma refIdx_eq_sfa {n : ℕ} (A : Finset (Fin n)) (hcard : 2 ≤ A.card) :
    Schottky.refIdx A hcard = sfaRefIdx A hcard := rfl

lemma circleInv_ref_eq_σ_n {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (z : ℂ) :
    circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) z = σ_n D A hcard z := by
  simp [circleInv, σ_n, refIdx_eq_sfa]

lemma circleInv_ref_fun_eq_σ_n {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) :
    circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) = σ_n D A hcard := by
  funext z
  exact circleInv_ref_eq_σ_n D A hcard z

lemma extDomainScaled_mono {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam₁ lam₂ : ℝ} (hle : lam₁ ≤ lam₂) :
    extDomainScaled D A hcard lam₂ ⊆ extDomainScaled D A hcard lam₁ := by
  intro z hz hmem
  apply hz
  simp only [mem_iUnion] at hmem ⊢
  rcases hmem with ⟨s, hs⟩
  refine ⟨s, closedBall_subset_closedBall ?_ hs⟩
  nlinarith [schottkyRadius_pos D A hcard s]

lemma scaledDomain_subset_shrunkDomain {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    {lam μ : ℝ} (hlam : 0 < lam) (hprod : μ * lam ≤ 1) :
    scaledDomain D A lam ⊆ shrunkDomain D A μ := by
  intro z hz hmem
  simp only [scaledDomain, Set.mem_iInter, Set.mem_ofPred_eq] at hz
  simp only [mem_iUnion, mem_closedBall] at hmem
  rcases hmem with ⟨j, hj, hle⟩
  have hgt : D.radius j / lam < dist z (D.center j) := hz j hj
  have hμ : μ * D.radius j ≤ D.radius j / lam := by
    rw [le_div_iff₀ hlam]
    nlinarith [D.radius_pos j]
  linarith

/-- Strengthened domain inclusion: under `IsSchottkySeparated`, both `shrunkDomain D A (15 / 16)`
and its `σ_n`-image lie inside the open convergence domain `extDomainScaled D A hcard (7 / 8)`. -/
lemma shrunkDomain_and_refImage_subset_extDomainScaled_seven_eighths {n : ℕ} {D : DiskFamily n}
    {A : Finset (Fin n)} {hcard : 2 ≤ A.card} {ρ : ℝ}
    (hsep : IsSchottkySeparated D A hcard ρ) :
    shrunkDomain D A (15 / 16) ∪
        circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) ''
          shrunkDomain D A (15 / 16) ⊆
      extDomainScaled D A hcard (7 / 8) := by
  rintro z (hz | ⟨w, hw, rfl⟩)
  · intro hmem
    apply hz
    simp only [mem_iUnion] at hmem ⊢
    rcases hmem with ⟨⟨k, b⟩, hs⟩
    cases b
    · simp only [schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte] at hs
      refine ⟨activeIdx A hcard k, activeIdx_mem A hcard k, closedBall_subset_closedBall ?_ hs⟩
      nlinarith [D.radius_pos (activeIdx A hcard k)]
    · have hsub : closedBall (refImageCenter D A hcard k) ((7 / 8) * refImageRadius D A hcard k) ⊆
          closedBall (D.center (refIdx A hcard)) ((15 / 16) * D.radius (refIdx A hcard)) := by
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
    have hw_not_ref : (15 / 16) * D.radius (refIdx A hcard) < ‖w - D.center (refIdx A hcard)‖ := by
      have h : w ∉ closedBall (D.center (refIdx A hcard)) ((15 / 16) * D.radius (refIdx A hcard)) :=
        fun h0 => hw (mem_biUnion (refIdx_mem A hcard) h0)
      simpa [mem_closedBall, not_le, dist_eq_norm] using h
    have hw_not_k : (15 / 16) * D.radius (activeIdx A hcard k) <
        ‖w - D.center (activeIdx A hcard k)‖ := by
      have h : w ∉ closedBall (D.center (activeIdx A hcard k))
          ((15 / 16) * D.radius (activeIdx A hcard k)) :=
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
          D.center (refIdx A hcard)‖ < (16 / 15) * D.radius (refIdx A hcard) := by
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
            ‖w - D.center (activeIdx A hcard k)‖ ^ 2 < (31 / 256) * D.radius (activeIdx A hcard k) ^ 2 := by
          nlinarith [norm_nonneg (w - D.center (activeIdx A hcard k))]
        have hrat_le : (d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2) /
            ‖w - D.center (refIdx A hcard)‖ ^ 2 ≤ 64 / 49 := by
          rw [div_le_iff₀ (sq_pos_of_pos hwn_pos)]
          have hsq : ((7 / 8) * d_k) ^ 2 ≤ ‖w - D.center (refIdx A hcard)‖ ^ 2 := by nlinarith
          nlinarith [sq_nonneg (D.radius (activeIdx A hcard k))]
        have hbound : refImageRadius D A hcard k ^ 2 -
            ‖circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w -
              refImageCenter D A hcard k‖ ^ 2 < (15 / 64) * refImageRadius D A hcard k ^ 2 := by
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
              ((31 / 256) * D.radius (activeIdx A hcard k) ^ 2) =
              refImageRadius D A hcard k ^ 2 *
                ((31 / 256) * ((d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2) /
                  ‖w - D.center (refIdx A hcard)‖ ^ 2)) := by
            change (D.radius (refIdx A hcard) ^ 4 /
                (‖w - D.center (refIdx A hcard)‖ ^ 2 * (d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2))) *
                ((31 / 256) * D.radius (activeIdx A hcard k) ^ 2) =
              (D.radius (refIdx A hcard) ^ 2 * D.radius (activeIdx A hcard k) /
                (d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2)) ^ 2 *
                ((31 / 256) * ((d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2) /
                  ‖w - D.center (refIdx A hcard)‖ ^ 2))
            field_simp [hα_k.ne', hwn_pos.ne']
          have hle2 : (31 / 256 : ℝ) * ((d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2) /
              ‖w - D.center (refIdx A hcard)‖ ^ 2) ≤ 15 / 64 := by
            nlinarith
          have hle3 : refImageRadius D A hcard k ^ 2 *
              ((31 / 256) * ((d_k ^ 2 - D.radius (activeIdx A hcard k) ^ 2) /
                ‖w - D.center (refIdx A hcard)‖ ^ 2)) ≤ (15 / 64) * refImageRadius D A hcard k ^ 2 := by
            nlinarith [sq_pos_of_pos (refImageRadius_pos D A hcard k)]
          linarith
        nlinarith [refImageRadius_pos D A hcard k,
          norm_nonneg (circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard)) w -
            refImageCenter D A hcard k)]

/-- For any `1 < lam ≤ 16 / 15`, `doubleScaledDomain D A hcard lam ⊆ extDomainScaled D A hcard (7 / 8)`. -/
theorem doubleScaledDomain_subset_extDomainScaled {n : ℕ} {D : DiskFamily n}
    {A : Finset (Fin n)} {hcard : 2 ≤ A.card} {ρ : ℝ}
    (hsep : IsSchottkySeparated D A hcard ρ) {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ 16 / 15) :
    doubleScaledDomain D A hcard lam ⊆ extDomainScaled D A hcard (7 / 8) := by
  have hsub_shrunk : scaledDomain D A lam ⊆ shrunkDomain D A (15 / 16) :=
    scaledDomain_subset_shrunkDomain D A (by linarith) (by linarith)
  have hbig := shrunkDomain_and_refImage_subset_extDomainScaled_seven_eighths hsep
  rintro z ((hz | ⟨w, hw, rfl⟩) | rfl)
  · exact hbig (Or.inl (hsub_shrunk hz))
  · rw [← circleInv_ref_eq_σ_n]
    exact hbig (Or.inr ⟨w, hsub_shrunk hw, rfl⟩)
  · exact extDomain_subset_extDomainScaled D A hcard (by norm_num) (refCenter_mem_extDomain D A hcard)

/-- For any `1 < lam ≤ 8 / 7`, `doubleScaledDomain D A hcard lam ⊆ extDomainScaled D A hcard (3 / 4)`. -/
theorem doubleScaledDomain_subset_extDomainScaled_three_quarters {n : ℕ} {D : DiskFamily n}
    {A : Finset (Fin n)} {hcard : 2 ≤ A.card} {ρ : ℝ}
    (hsep : IsSchottkySeparated D A hcard ρ) {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ 8 / 7) :
    doubleScaledDomain D A hcard lam ⊆ extDomainScaled D A hcard (3 / 4) := by
  have hsub_shrunk : scaledDomain D A lam ⊆ shrunkDomain D A (7 / 8) :=
    scaledDomain_subset_shrunkDomain D A (by linarith) (by linarith)
  have hbig := shrunkDomain_and_refImage_subset_extDomainScaled hsep
  rintro z ((hz | ⟨w, hw, rfl⟩) | rfl)
  · exact hbig (Or.inl (hsub_shrunk hz))
  · rw [← circleInv_ref_eq_σ_n]
    exact hbig (Or.inr ⟨w, hsub_shrunk hw, rfl⟩)
  · exact extDomain_subset_extDomainScaled D A hcard (by norm_num) (refCenter_mem_extDomain D A hcard)

/-- Canonical explicit Schottky scaling parameter `lam₀ = min (16 / 15) ρ_D > 1` separating
all disks of `D` and keeping `doubleScaledDomain D A hcard lam₀ ⊆ extDomainScaled D A hcard (7 / 8)`. -/
def schottkyLam0 {n : ℕ} (D : DiskFamily n) : ℝ :=
  min (16 / 15) (exists_scaling_factor D).choose

lemma one_lt_schottkyLam0 {n : ℕ} (D : DiskFamily n) : 1 < schottkyLam0 D :=
  lt_min (by norm_num) (exists_scaling_factor D).choose_spec.1

lemma schottkyLam0_le {n : ℕ} (D : DiskFamily n) : schottkyLam0 D ≤ 16 / 15 :=
  min_le_left _ _

lemma schottkyLam0_sep {n : ℕ} (D : DiskFamily n) :
    ∀ i j : Fin n, i ≠ j →
      schottkyLam0 D * (D.radius i + D.radius j) < dist (D.center i) (D.center j) := by
  intro i j hij
  have hle : schottkyLam0 D ≤ (exists_scaling_factor D).choose := min_le_right _ _
  have hsepD := (exists_scaling_factor D).choose_spec.2 i j hij
  have hpos : 0 < D.radius i + D.radius j := add_pos (D.radius_pos i) (D.radius_pos j)
  nlinarith

lemma doubleScaledDomain_schottkyLam0_subset_extDomainScaled {n : ℕ} {D : DiskFamily n}
    {A : Finset (Fin n)} {hcard : 2 ≤ A.card} {ρ : ℝ}
    (hsep : IsSchottkySeparated D A hcard ρ) :
    doubleScaledDomain D A hcard (schottkyLam0 D) ⊆ extDomainScaled D A hcard (7 / 8) :=
  doubleScaledDomain_subset_extDomainScaled hsep (one_lt_schottkyLam0 D) (schottkyLam0_le D)

lemma exists_schottky_lam0 {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) :
    ∃ lam₀ : ℝ, 1 < lam₀ ∧ lam₀ ≤ 16 / 15 ∧
      (∀ i j : Fin n, i ≠ j → lam₀ * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) ∧
      doubleScaledDomain D A hcard lam₀ ⊆ extDomainScaled D A hcard (7 / 8) :=
  ⟨schottkyLam0 D, one_lt_schottkyLam0 D, schottkyLam0_le D, schottkyLam0_sep D,
    doubleScaledDomain_schottkyLam0_subset_extDomainScaled hsep⟩

/-!
## Section 2: Exact Identification `poincareForm = nuForm`
-/

/-- Under `IsSchottkySeparated`, the Burnside–Schottky Poincaré 1-form `poincareForm k`
agrees identically with the harmonic-measure canonical 1-form `nuForm k` on `(D.unionSet A)ᶜ`. -/
theorem poincareForm_eq_nuForm_compl {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) :
    ∀ (k : Fin (A.card - 1)), ∀ z ∈ (D.unionSet A)ᶜ,
      poincareForm D A hcard k z = nuForm D A hcard k z := by
  have hsub : scaledDomain D A (8 / 7) ⊆ extDomainScaled D A hcard (3 / 4) :=
    (scaledDomain_subset_shrunkDomain D A (by norm_num) (by norm_num)).trans
      (Set.subset_union_left.trans (shrunkDomain_and_refImage_subset_extDomainScaled hsep))
  refine nuForm_eq_of_periods_and_reality D A hcard (lam := 8 / 7) (by norm_num)
    (poincareForm D A hcard) ?_ ?_ ?_ ?_
  · intro k
    exact (differentiableOn_poincareForm hsep k).mono hsub
  · intro k
    obtain ⟨C, R, hR, hbd⟩ := poincareForm_decay_at_infty hsep k
    refine ⟨max C 0, R, le_max_right _ _, hR, fun z hz => ?_⟩
    exact (hbd z hz).trans (div_le_div_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
  · intro k j hj θ
    exact poincareForm_boundary_real hsep k hj θ
  · intro k j
    exact poincareForm_a_period hsep j k

/-- Analytic continuation of `poincareForm k = nuForm k` to the enlarged open connected domain
`scaledDomain D A lam` (for any `1 < lam ≤ 8 / 7` separating all disks of `D`). -/
theorem poincareForm_eq_nuForm_scaled {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ 8 / 7)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j)) :
    ∀ (k : Fin (A.card - 1)), ∀ z ∈ scaledDomain D A lam,
      poincareForm D A hcard k z = nuForm D A hcard k z := by
  intro k
  have hsub : scaledDomain D A lam ⊆ extDomainScaled D A hcard (3 / 4) :=
    (scaledDomain_subset_shrunkDomain D A (by linarith) (by linarith)).trans
      (Set.subset_union_left.trans (shrunkDomain_and_refImage_subset_extDomainScaled hsep))
  have hopen : IsOpen (scaledDomain D A lam) := isOpen_scaledDomain D A lam
  have hconn : IsPreconnected (scaledDomain D A lam) :=
    (isConnected_scaledDomain D A hlam1.le).isPreconnected
  have hana1 : AnalyticOnNhd ℂ (poincareForm D A hcard k) (scaledDomain D A lam) :=
    ((differentiableOn_poincareForm hsep k).mono hsub).analyticOnNhd hopen
  have hana2 : AnalyticOnNhd ℂ (nuForm D A hcard k) (scaledDomain D A lam) :=
    (nuForm_differentiableOn_scaledDomain D A hcard hlam1 hlam_sep k).analyticOnNhd hopen
  let R : ℝ := 1 + ∑ j ∈ A, (‖D.center j‖ + D.radius j)
  have hR_compl : (R : ℂ) ∈ (D.unionSet A)ᶜ := by
    simp only [DiskFamily.unionSet, DiskFamily.disk, mem_compl_iff, mem_iUnion, mem_closedBall, not_exists, not_le]
    intro j hj
    have hle : ‖D.center j‖ + D.radius j ≤ ∑ i ∈ A, (‖D.center i‖ + D.radius i) :=
      Finset.single_le_sum (f := fun i => ‖D.center i‖ + D.radius i)
        (fun i _ => add_nonneg (norm_nonneg _) (D.radius_pos i).le) hj
    have hRnn : 0 ≤ R := by
      have : 0 ≤ ∑ i ∈ A, (‖D.center i‖ + D.radius i) :=
        Finset.sum_nonneg fun i _ => add_nonneg (norm_nonneg _) (D.radius_pos i).le
      linarith
    have htri : ‖(R : ℂ)‖ - ‖D.center j‖ ≤ dist (R : ℂ) (D.center j) := by
      rw [dist_eq_norm]
      linarith [norm_sub_norm_le (R : ℂ) (D.center j)]
    rw [Complex.norm_real, Real.norm_of_nonneg hRnn] at htri
    dsimp only [R] at htri
    linarith
  have hR_mem : (R : ℂ) ∈ scaledDomain D A lam :=
    compl_unionSet_subset_scaledDomain D A hlam1 hR_compl
  have hopen_compl : IsOpen (D.unionSet A)ᶜ := (D.isCompact_unionSet A).isClosed.isOpen_compl
  have hev : poincareForm D A hcard k =ᶠ[𝓝 (R : ℂ)] nuForm D A hcard k := by
    filter_upwards [hopen_compl.mem_nhds hR_compl] with z hz
    exact poincareForm_eq_nuForm_compl hsep k z hz
  exact hana1.eqOn_of_preconnected_of_eventuallyEq hana2 hconn hR_mem hev

/-- Exact boundary tangent evaluation: `poincareForm k (radialPoint j θ 0) * (i e^{iθ}) = wVec_hm j θ k`. -/
theorem poincareForm_radialPoint_mul_tau {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {j : Fin n} (hj : j ∈ A) (θ : ℝ) (k : Fin (A.card - 1)) :
    poincareForm D A hcard k (radialPoint D j θ 0) * (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) =
      (wVec_hm D A hcard j θ k : ℂ) := by
  have hlam1 := one_lt_schottkyLam0 D
  have hlam_le : schottkyLam0 D ≤ 8 / 7 := (schottkyLam0_le D).trans (by norm_num)
  have hmem : radialPoint D j θ 0 ∈ scaledDomain D A (schottkyLam0 D) :=
    radialPoint_mem_scaledDomain D A hlam1 hj θ
  rw [poincareForm_eq_nuForm_scaled hsep hlam1 hlam_le (schottkyLam0_sep D) k _ hmem]
  apply Complex.ext
  · rfl
  · simp [nuForm_boundary_real D A hcard k hj θ]

/-!
## Section 3: Single-Valued Burnside Exponential `burnsideExp` (`E_k`)
-/

/-- The `γ`-th factor `(z - γ(repPt k)) / (z - γ(attPt k))` of the Burnside exponential `E_k(z)`. -/
def burnsideExpTerm {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (z : ℂ) (γ : RightCosetRep (A.card - 1) k) : ℂ :=
  (z - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)) /
    (z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k))

/-- The single-valued Burnside exponential `E_k(z) = ∏_{γ ∈ Γ/⟨θ_k⟩} (z - γ(a_k)) / (z - γ(b_k))`,
holomorphic and nonvanishing on `extDomainScaled D A hcard (3 / 4)` with `E_k(∞) = 1` and
`E_k'(z) / E_k(z) = 2πi v_k(z)`. -/
def burnsideExp {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (k : Fin (A.card - 1)) (z : ℂ) : ℂ :=
  ∏' γ : RightCosetRep (A.card - 1) k, burnsideExpTerm D A hcard k z γ

lemma burnsideExpTerm_sub_one {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) {z : ℂ} (γ : RightCosetRep (A.card - 1) k)
    (hz : z ≠ (evalSL2 D A hcard γ.1).act (attPt D A hcard k)) :
    burnsideExpTerm D A hcard k z γ - 1 =
      ((evalSL2 D A hcard γ.1).act (attPt D A hcard k) -
        (evalSL2 D A hcard γ.1).act (repPt D A hcard k)) /
        (z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)) := by
  have hne : z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k) ≠ 0 := sub_ne_zero.mpr hz
  unfold burnsideExpTerm
  field_simp [hne]
  ring

lemma burnsideExpTerm_ne_zero {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) (γ : RightCosetRep (A.card - 1) k) {z : ℂ}
    (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    burnsideExpTerm D A hcard k z γ ≠ 0 := by
  have hne := ne_poles_of_mem_extDomainScaled hsep k γ hz
  exact div_ne_zero (sub_ne_zero.mpr hne.1) (sub_ne_zero.mpr hne.2)

lemma burnsideExpTerm_differentiableOn {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) (γ : RightCosetRep (A.card - 1) k) :
    DifferentiableOn ℂ (fun z => burnsideExpTerm D A hcard k z γ)
      (extDomainScaled D A hcard (3 / 4)) := by
  intro z hz
  have hne := ne_poles_of_mem_extDomainScaled hsep k γ hz
  have h1 : DifferentiableAt ℂ (fun w : ℂ => w - (evalSL2 D A hcard γ.1).act (repPt D A hcard k)) z :=
    differentiableAt_id.sub (differentiableAt_const _)
  have h2 : DifferentiableAt ℂ (fun w : ℂ => w - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)) z :=
    differentiableAt_id.sub (differentiableAt_const _)
  exact (h1.div h2 (sub_ne_zero.mpr hne.2)).differentiableWithinAt

lemma burnsideExpTerm_logDeriv {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) (γ : RightCosetRep (A.card - 1) k) {z : ℂ}
    (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    deriv (fun w => burnsideExpTerm D A hcard k w γ) z / burnsideExpTerm D A hcard k z γ =
      poincareTerm D A hcard k γ z := by
  have hne := ne_poles_of_mem_extDomainScaled hsep k γ hz
  set a := (evalSL2 D A hcard γ.1).act (repPt D A hcard k)
  set b := (evalSL2 D A hcard γ.1).act (attPt D A hcard k)
  have hza : z - a ≠ 0 := sub_ne_zero.mpr hne.1
  have hzb : z - b ≠ 0 := sub_ne_zero.mpr hne.2
  have h1 : HasDerivAt (fun w : ℂ => w - a) 1 z := (hasDerivAt_id z).sub_const a
  have h2 : HasDerivAt (fun w : ℂ => w - b) 1 z := (hasDerivAt_id z).sub_const b
  have hdiv : HasDerivAt (fun w => (w - a) / (w - b)) ((1 * (z - b) - (z - a) * 1) / (z - b) ^ 2) z :=
    h1.div h2 hzb
  change deriv (fun w => (w - a) / (w - b)) z / ((z - a) / (z - b)) = (z - a)⁻¹ - (z - b)⁻¹
  rw [hdiv.deriv]
  field_simp [hza, hzb]

/-- Local uniform geometric majorant for `‖burnsideExpTerm - 1‖` on `extDomainScaled (3 / 4)`. -/
lemma burnsideExp_loc_bound {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    ∀ z₀ ∈ extDomainScaled D A hcard (3 / 4),
      ∃ V ∈ 𝓝 z₀, ∃ M : RightCosetRep (A.card - 1) k → ℝ,
        Summable M ∧ ∀ γ, ∀ z ∈ V, ‖burnsideExpTerm D A hcard k z γ - 1‖ ≤ M γ := by
  obtain ⟨C, hC, hpole⟩ := norm_pole_diff_le hsep k
  intro z₀ hz₀
  obtain ⟨δ, hδ, hball_sub, hdist⟩ := exists_ball_pole_dist_ge hsep hz₀
  refine ⟨ball z₀ δ, ball_mem_nhds z₀ hδ,
    fun γ => (C / δ) * ρ ^ γ.1.length,
    summable_coset_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one k (div_nonneg hC.le hδ.le),
    fun γ z hz => ?_⟩
  have hz_ext : z ∈ extDomainScaled D A hcard (3 / 4) := hball_sub hz
  have hne := ne_poles_of_mem_extDomainScaled hsep k γ hz_ext
  rw [burnsideExpTerm_sub_one D A hcard k γ hne.2, norm_div, norm_sub_rev]
  have hd : δ ≤ ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ := (hdist k γ z hz).2
  calc
    ‖(evalSL2 D A hcard γ.1).act (repPt D A hcard k) -
        (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ /
        ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖
        ≤ (C * ρ ^ γ.1.length) / δ :=
          div_le_div₀ (mul_nonneg hC.le (pow_nonneg hsep.rho_pos.le _)) (hpole γ) hδ hd
    _ = (C / δ) * ρ ^ γ.1.length := by ring

lemma burnsideExp_summable_sub_one {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    Summable (fun γ : RightCosetRep (A.card - 1) k => ‖burnsideExpTerm D A hcard k z γ - 1‖) := by
  obtain ⟨V, hV, M, hM, hbd⟩ := burnsideExp_loc_bound hsep k z hz
  exact hM.of_nonneg_of_le (fun _ => norm_nonneg _) fun γ => hbd γ z (mem_of_mem_nhds hV)

theorem burnsideExp_differentiableOn {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    DifferentiableOn ℂ (burnsideExp D A hcard k) (extDomainScaled D A hcard (3 / 4)) :=
  differentiableOn_tprod (isOpen_extDomainScaled D A hcard (3 / 4))
    (fun γ => burnsideExpTerm_differentiableOn hsep k γ)
    (burnsideExp_loc_bound hsep k)

theorem burnsideExp_ne_zero {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    burnsideExp D A hcard k z ≠ 0 :=
  tprod_ne_zero_of_summable_sub_one
    (burnsideExp_summable_sub_one hsep k hz)
    (fun γ => burnsideExpTerm_ne_zero hsep k γ hz)

/-- Exact logarithmic derivative: `E_k'(z) / E_k(z) = 2πi v_k(z)` on `extDomainScaled (3 / 4)`. -/
theorem burnsideExp_logDeriv {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    deriv (burnsideExp D A hcard k) z / burnsideExp D A hcard k z =
      2 * (Real.pi : ℂ) * Complex.I * poincareForm D A hcard k z := by
  have hld := logDeriv_tprod_eq_tsum (isOpen_extDomainScaled D A hcard (3 / 4))
    (fun γ => burnsideExpTerm_differentiableOn hsep k γ)
    (fun γ w hw => burnsideExpTerm_ne_zero hsep k γ hw)
    (burnsideExp_loc_bound hsep k) hz
  have hsum : (∑' γ : RightCosetRep (A.card - 1) k,
      deriv (fun w => burnsideExpTerm D A hcard k w γ) z / burnsideExpTerm D A hcard k z γ) =
      ∑' γ : RightCosetRep (A.card - 1) k, poincareTerm D A hcard k γ z :=
    tsum_congr fun γ => burnsideExpTerm_logDeriv hsep k γ hz
  rw [show burnsideExp D A hcard k = fun w => ∏' γ, burnsideExpTerm D A hcard k w γ from rfl]
  rw [hld, hsum]
  unfold poincareForm
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]

lemma burnsideExp_hasDerivAt {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    HasDerivAt (burnsideExp D A hcard k)
      (2 * (Real.pi : ℂ) * Complex.I * poincareForm D A hcard k z * burnsideExp D A hcard k z) z := by
  have hdiff : DifferentiableAt ℂ (burnsideExp D A hcard k) z :=
    (burnsideExp_differentiableOn hsep k).differentiableAt
      ((isOpen_extDomainScaled D A hcard (3 / 4)).mem_nhds hz)
  have hne := burnsideExp_ne_zero hsep k hz
  have hld := burnsideExp_logDeriv hsep k hz
  have hder : deriv (burnsideExp D A hcard k) z =
      2 * (Real.pi : ℂ) * Complex.I * poincareForm D A hcard k z * burnsideExp D A hcard k z := by
    rwa [div_eq_iff hne] at hld
  rw [← hder]
  exact hdiff.hasDerivAt

/-- Quantitative `O(1/‖z‖)` decay of `burnsideExp k z - 1` at `∞`. -/
theorem burnsideExp_sub_one_isBigO_inv {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    ∃ C R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖burnsideExp D A hcard k z - 1‖ ≤ C / ‖z‖ := by
  obtain ⟨C_p, hC_p, hpole⟩ := norm_pole_diff_le hsep k
  let R₀ : ℝ := 1 + ∑ s : SignedGen (A.card - 1),
    (‖schottkyCenter D A hcard s‖ + schottkyRadius D A hcard s)
  have hR₀_pos : 0 < R₀ := by
    have hnn : 0 ≤ ∑ s : SignedGen (A.card - 1),
        (‖schottkyCenter D A hcard s‖ + schottkyRadius D A hcard s) :=
      Finset.sum_nonneg fun s _ => add_nonneg (norm_nonneg _) (schottkyRadius_pos D A hcard s).le
    linarith
  have hpole_le : ∀ γ : RightCosetRep (A.card - 1) k,
      ‖(evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ ≤ R₀ := by
    intro γ
    have hp := (poles_mem_scaled_union hsep k γ).2
    simp only [mem_iUnion, mem_closedBall, dist_eq_norm] at hp
    rcases hp with ⟨s, hs⟩
    have hsingle : ‖schottkyCenter D A hcard s‖ + schottkyRadius D A hcard s ≤
        ∑ t : SignedGen (A.card - 1),
          (‖schottkyCenter D A hcard t‖ + schottkyRadius D A hcard t) :=
      Finset.single_le_sum (f := fun t => ‖schottkyCenter D A hcard t‖ + schottkyRadius D A hcard t)
        (fun t _ => add_nonneg (norm_nonneg _) (schottkyRadius_pos D A hcard t).le) (Finset.mem_univ s)
    have htri := norm_add_le
      ((evalSL2 D A hcard γ.1).act (attPt D A hcard k) - schottkyCenter D A hcard s)
      (schottkyCenter D A hcard s)
    rw [sub_add_cancel] at htri
    nlinarith [schottkyRadius_pos D A hcard s]
  have hsum_geom : Summable (fun γ : RightCosetRep (A.card - 1) k => ρ ^ γ.1.length) := by
    simpa only [one_mul] using
      summable_coset_geom hsep.rho_pos.le hsep.nat_coeff_mul_rho_lt_one k zero_le_one
  let S : ℝ := ∑' γ : RightCosetRep (A.card - 1) k, ρ ^ γ.1.length
  have hS_nn : 0 ≤ S := tsum_nonneg fun γ => pow_nonneg hsep.rho_pos.le _
  let R : ℝ := max (2 * R₀) (4 * C_p * S + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  refine ⟨8 * C_p * S, R, hR_pos, fun z hz => ?_⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le hR_pos hz
  have hz_2R₀ : 2 * R₀ ≤ ‖z‖ := le_trans (le_max_left _ _) hz
  have hz_4CS : 4 * C_p * S + 1 ≤ ‖z‖ := le_trans (le_max_right _ _) hz
  have hterm : ∀ γ : RightCosetRep (A.card - 1) k,
      ‖burnsideExpTerm D A hcard k z γ - 1‖ ≤ (2 * C_p / ‖z‖) * ρ ^ γ.1.length := by
    intro γ
    have hden_ge : ‖z‖ / 2 ≤ ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ := by
      have h1 := norm_sub_norm_le z ((evalSL2 D A hcard γ.1).act (attPt D A hcard k))
      linarith [hpole_le γ]
    have hne : z ≠ (evalSL2 D A hcard γ.1).act (attPt D A hcard k) := by
      intro h0
      have h0' : ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ = 0 := by
        rw [h0, sub_self, norm_zero]
      linarith
    rw [burnsideExpTerm_sub_one D A hcard k γ hne, norm_div, norm_sub_rev]
    calc
      ‖(evalSL2 D A hcard γ.1).act (repPt D A hcard k) -
          (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖ /
          ‖z - (evalSL2 D A hcard γ.1).act (attPt D A hcard k)‖
          ≤ (C_p * ρ ^ γ.1.length) / (‖z‖ / 2) :=
            div_le_div₀ (mul_nonneg hC_p.le (pow_nonneg hsep.rho_pos.le _)) (hpole γ)
              (half_pos hz_pos) hden_ge
      _ = (2 * C_p / ‖z‖) * ρ ^ γ.1.length := by field_simp [hz_pos.ne']
  have hsum_bd : Summable (fun γ : RightCosetRep (A.card - 1) k =>
      (2 * C_p / ‖z‖) * ρ ^ γ.1.length) := hsum_geom.mul_left _
  have hsum_term : Summable (fun γ : RightCosetRep (A.card - 1) k =>
      ‖burnsideExpTerm D A hcard k z γ - 1‖) :=
    hsum_bd.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
  have htsum_le : (∑' γ : RightCosetRep (A.card - 1) k,
      ‖burnsideExpTerm D A hcard k z γ - 1‖) ≤ (2 * C_p * S) / ‖z‖ := by
    have h1 : (∑' γ : RightCosetRep (A.card - 1) k,
        ‖burnsideExpTerm D A hcard k z γ - 1‖) ≤
        ∑' γ : RightCosetRep (A.card - 1) k, (2 * C_p / ‖z‖) * ρ ^ γ.1.length :=
      hsum_term.tsum_le_tsum hterm hsum_bd
    have h2 : (∑' γ : RightCosetRep (A.card - 1) k, (2 * C_p / ‖z‖) * ρ ^ γ.1.length) =
        (2 * C_p / ‖z‖) * S := tsum_mul_left
    rw [h2] at h1
    linarith [show (2 * C_p / ‖z‖) * S = (2 * C_p * S) / ‖z‖ by ring]
  have hhalf : (2 * C_p * S) / ‖z‖ ≤ 1 / 2 := by
    rw [div_le_iff₀ hz_pos]
    linarith
  have hprod : ‖burnsideExp D A hcard k z - 1‖ ≤ 4 * ((2 * C_p * S) / ‖z‖) :=
    norm_tprod_sub_one_le (f := fun γ => burnsideExpTerm D A hcard k z γ) hsum_term htsum_le hhalf
  linarith [show 4 * ((2 * C_p * S) / ‖z‖) = (8 * C_p * S) / ‖z‖ by ring]

lemma burnsideExp_tendsto_one_cocompact {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    Tendsto (burnsideExp D A hcard k) (cocompact ℂ) (𝓝 1) := by
  obtain ⟨C, R, _, hbd⟩ := burnsideExp_sub_one_isBigO_inv hsep k
  have h0 : Tendsto (fun z : ℂ => burnsideExp D A hcard k z - 1) (cocompact ℂ) (𝓝 0) :=
    tendsto_zero_of_isBigO_inv ⟨C, R, hbd⟩
  have h1 := h0.add_const (1 : ℂ)
  simpa using h1

/-- Helper: if `f` has complex derivative `f'` at `conj w₀`, then `w ↦ conj(f(conj w))` has
complex derivative `conj f'` at `w₀`. -/
private lemma hasDerivAt_conj_comp_conj {f : ℂ → ℂ} {w₀ f' : ℂ}
    (hf : HasDerivAt f f' (starRingEnd ℂ w₀)) :
    HasDerivAt (fun w : ℂ => starRingEnd ℂ (f (starRingEnd ℂ w))) (starRingEnd ℂ f') w₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero] at hf ⊢
  have hconj_tendsto : Tendsto (fun t : ℂ => starRingEnd ℂ t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : ContinuousAt (fun t : ℂ => starRingEnd ℂ t) 0 := Complex.continuous_conj.continuousAt
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact (map_ne_zero (starRingEnd ℂ)).mpr ht
  have hcomp := (Complex.continuous_conj.continuousAt.tendsto).comp (hf.comp hconj_tendsto)
  refine hcomp.congr fun t => ?_
  simp only [Function.comp_apply, smul_eq_mul, map_mul, map_inv₀, map_sub, map_add, Complex.conj_conj]

/-- Exact Schwarz reflection identity for `burnsideExp`:
for every `z ∈ scaledDomain D A lam` (`1 < lam ≤ 8 / 7`),
`E_k(σ_n z) * conj(E_k z) = E_k(z_n)`. -/
theorem burnsideExp_schwarz {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ 8 / 7)
    {z : ℂ} (hz : z ∈ scaledDomain D A lam) :
    burnsideExp D A hcard k (σ_n D A hcard z) * starRingEnd ℂ (burnsideExp D A hcard k z) =
      burnsideExp D A hcard k (D.center (refIdx A hcard)) := by
  let U : Set ℂ := scaledDomain D A lam
  have hU_open : IsOpen U := isOpen_scaledDomain D A lam
  have hU_conn : IsPreconnected U := (isConnected_scaledDomain D A hlam1.le).isPreconnected
  have hsub_shrunk : U ⊆ shrunkDomain D A (7 / 8) :=
    scaledDomain_subset_shrunkDomain D A (by linarith) (by linarith)
  have hbig := shrunkDomain_and_refImage_subset_extDomainScaled hsep
  have hU_ext : ∀ w ∈ U, w ∈ extDomainScaled D A hcard (3 / 4) :=
    fun w hw => hbig (Or.inl (hsub_shrunk hw))
  have hσU_ext : ∀ w ∈ U, σ_n D A hcard w ∈ extDomainScaled D A hcard (3 / 4) := fun w hw => by
    rw [← circleInv_ref_eq_σ_n]
    exact hbig (Or.inr ⟨w, hsub_shrunk hw, rfl⟩)
  let z_n : ℂ := D.center (refIdx A hcard)
  let r_n : ℝ := D.radius (refIdx A hcard)
  let F : ℂ → ℂ := fun w => starRingEnd ℂ (burnsideExp D A hcard k (σ_n D A hcard w))
  let G : ℂ → ℂ := fun w => F w * burnsideExp D A hcard k w
  have hF_deriv : ∀ w ∈ U, HasDerivAt F
      (-2 * (Real.pi : ℂ) * Complex.I * poincareForm D A hcard k w * F w) w := by
    intro w hw
    have hw_ne : w ≠ z_n := ne_refCenter_of_mem_scaledDomain D A hcard (by linarith) hw
    have hw_sub_ne : w - z_n ≠ 0 := sub_ne_zero.mpr hw_ne
    have hE_σ := burnsideExp_hasDerivAt hsep k (hσU_ext w hw)
    have h_h : HasDerivAt (fun u : ℂ => starRingEnd ℂ z_n + ((r_n ^ 2 : ℝ) : ℂ) / (u - z_n))
        (-((r_n ^ 2 : ℝ) : ℂ) / (w - z_n) ^ 2) w := by
      have h1 : HasDerivAt (fun u : ℂ => u - z_n) 1 w := (hasDerivAt_id w).sub_const z_n
      have h2 := (hasDerivAt_const w (((r_n ^ 2 : ℝ) : ℂ))).div h1 hw_sub_ne
      have h3 := (hasDerivAt_const w (starRingEnd ℂ z_n)).add h2
      convert h3 using 1
      ring
    have h_g : HasDerivAt (fun u : ℂ => starRingEnd ℂ (burnsideExp D A hcard k (starRingEnd ℂ u)))
        (starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I *
          poincareForm D A hcard k (σ_n D A hcard w) *
          burnsideExp D A hcard k (σ_n D A hcard w)))
        (starRingEnd ℂ (σ_n D A hcard w)) := by
      refine hasDerivAt_conj_comp_conj ?_
      simpa using hE_σ
    have hσ_conj : starRingEnd ℂ (σ_n D A hcard w) =
        starRingEnd ℂ z_n + ((r_n ^ 2 : ℝ) : ℂ) / (w - z_n) := by
      simp [σ_n, z_n, r_n, refIdx_eq_sfa]
    rw [hσ_conj] at h_g
    have hcomp0 := h_g.comp w h_h
    have hfun : ((fun u : ℂ => starRingEnd ℂ (burnsideExp D A hcard k (starRingEnd ℂ u))) ∘
        fun u : ℂ => starRingEnd ℂ z_n + ((r_n ^ 2 : ℝ) : ℂ) / (u - z_n)) = F := by
      funext u
      simp only [Function.comp_apply, F, σ_n, z_n, r_n, refIdx_eq_sfa, map_add, map_div₀,
        map_pow, Complex.conj_ofReal, Complex.conj_conj, Complex.ofReal_pow]
    have hcomp : HasDerivAt F
        (starRingEnd ℂ (2 * (Real.pi : ℂ) * Complex.I *
            poincareForm D A hcard k (σ_n D A hcard w) *
            burnsideExp D A hcard k (σ_n D A hcard w)) *
          (-((r_n ^ 2 : ℝ) : ℂ) / (w - z_n) ^ 2)) w := hfun ▸ hcomp0
    have hsch := poincareForm_schwarz_symmetry hsep k (hU_ext w hw) hw_ne
    rw [circleInv_ref_eq_σ_n] at hsch
    have hsch_conj : starRingEnd ℂ (poincareForm D A hcard k (σ_n D A hcard w)) *
        (-((r_n ^ 2 : ℝ) : ℂ) / (w - z_n) ^ 2) = poincareForm D A hcard k w := by
      have h := congrArg (starRingEnd ℂ) hsch
      simpa [z_n, r_n, map_mul, map_div₀, map_neg, map_pow, Complex.conj_ofReal] using h
    convert hcomp using 1
    simp only [F, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
    calc
      -2 * (Real.pi : ℂ) * Complex.I * poincareForm D A hcard k w *
          starRingEnd ℂ (burnsideExp D A hcard k (σ_n D A hcard w))
          = -2 * (Real.pi : ℂ) * Complex.I *
              (starRingEnd ℂ (poincareForm D A hcard k (σ_n D A hcard w)) *
                (-((r_n ^ 2 : ℝ) : ℂ) / (w - z_n) ^ 2)) *
              starRingEnd ℂ (burnsideExp D A hcard k (σ_n D A hcard w)) := by rw [hsch_conj]
      _ = 2 * (Real.pi : ℂ) * -Complex.I *
            starRingEnd ℂ (poincareForm D A hcard k (σ_n D A hcard w)) *
            starRingEnd ℂ (burnsideExp D A hcard k (σ_n D A hcard w)) *
            (-((r_n ^ 2 : ℝ) : ℂ) / (w - z_n) ^ 2) := by ring
  have hG_deriv : ∀ w ∈ U, HasDerivAt G 0 w := by
    intro w hw
    have hmul := (hF_deriv w hw).mul (burnsideExp_hasDerivAt hsep k (hU_ext w hw))
    convert hmul using 1
    ring
  have hG_diff : DifferentiableOn ℂ G U := fun w hw => (hG_deriv w hw).differentiableAt.differentiableWithinAt
  have hG_ne : ∀ w ∈ U, G w ≠ 0 := fun w hw =>
    mul_ne_zero ((map_ne_zero (starRingEnd ℂ)).mpr (burnsideExp_ne_zero hsep k (hσU_ext w hw)))
      (burnsideExp_ne_zero hsep k (hU_ext w hw))
  have hld : ∀ w ∈ U, deriv G w / G w = deriv (fun _ : ℂ => (1 : ℂ)) w / 1 := by
    intro w hw
    rw [(hG_deriv w hw).deriv, zero_div, deriv_const, zero_div]
  obtain ⟨C, _, hGC⟩ := eq_const_mul_exp_of_logDeriv_eq hU_open hU_conn hG_diff
    (differentiableOn_const 1) hG_ne (fun _ _ => one_ne_zero) hld
  have hG_ev : G =ᶠ[cocompact ℂ] fun _ => C := by
    obtain ⟨R, _, hR⟩ := exists_outer_ball_subset_scaledDomain D A hcard hlam1
    filter_upwards [eventually_norm_ge_cocompact (R + ‖z_n‖ + 1)] with w hw
    have hdist_gt : R < dist w (D.center (sfaRefIdx A hcard)) := by
      have htri : ‖w‖ - ‖z_n‖ ≤ dist w z_n := by
        rw [dist_eq_norm]; linarith [norm_sub_norm_le w z_n]
      change R < dist w z_n
      linarith
    simpa [mul_one] using hGC w (hR w hdist_gt)
  have hσ_lim : Tendsto (σ_n D A hcard) (cocompact ℂ) (𝓝 z_n) := by
    have hnorm : Tendsto (fun w : ℂ => ‖w - z_n‖) (cocompact ℂ) atTop := by
      have h1 : Tendsto (fun w : ℂ => ‖w‖ - ‖z_n‖) (cocompact ℂ) atTop :=
        Filter.Tendsto.atTop_add tendsto_norm_cocompact_atTop tendsto_const_nhds
      refine tendsto_atTop_mono (fun w => ?_) h1
      linarith [norm_sub_norm_le w z_n]
    have hsub_zero : Tendsto (fun w : ℂ => σ_n D A hcard w - z_n) (cocompact ℂ) (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hdom : Tendsto (fun w : ℂ => r_n ^ 2 * ‖w - z_n‖⁻¹) (cocompact ℂ) (𝓝 (r_n ^ 2 * 0)) :=
        tendsto_const_nhds.mul (tendsto_inv_atTop_zero.comp hnorm)
      rw [mul_zero] at hdom
      refine hdom.congr fun w => ?_
      rw [← circleInv_ref_eq_σ_n, norm_circleInv_sub, div_eq_mul_inv]
    simpa using hsub_zero.add_const z_n
  have hzn_ext : z_n ∈ extDomainScaled D A hcard (3 / 4) :=
    extDomain_subset_extDomainScaled D A hcard (by norm_num) (refCenter_mem_extDomain D A hcard)
  have hE_cont_zn : ContinuousAt (burnsideExp D A hcard k) z_n :=
    ((burnsideExp_differentiableOn hsep k).differentiableAt
      ((isOpen_extDomainScaled D A hcard (3 / 4)).mem_nhds hzn_ext)).continuousAt
  have hF_lim : Tendsto F (cocompact ℂ) (𝓝 (starRingEnd ℂ (burnsideExp D A hcard k z_n))) :=
    (Complex.continuous_conj.continuousAt.tendsto).comp (hE_cont_zn.tendsto.comp hσ_lim)
  have hG_lim : Tendsto G (cocompact ℂ) (𝓝 (starRingEnd ℂ (burnsideExp D A hcard k z_n))) := by
    have hmul := hF_lim.mul (burnsideExp_tendsto_one_cocompact hsep k)
    simpa using hmul
  have hC_lim : Tendsto G (cocompact ℂ) (𝓝 C) :=
    tendsto_const_nhds.congr' hG_ev.symm
  have hC_eq : C = starRingEnd ℂ (burnsideExp D A hcard k z_n) :=
    tendsto_nhds_unique hC_lim hG_lim
  have hGz : G z = starRingEnd ℂ (burnsideExp D A hcard k z_n) := by
    simpa [hC_eq, mul_one] using hGC z hz
  have hconj := congrArg (starRingEnd ℂ) hGz
  simpa [G, F, z_n, map_mul] using hconj

/-- FTC for `burnsideExp` along a straight segment inside `extDomainScaled (3 / 4)`. -/
lemma burnsideExp_ratio_seg {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {a b : ℂ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, a + (s : ℂ) * (b - a) ∈ extDomainScaled D A hcard (3 / 4)) :
    burnsideExp D A hcard k b =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * segIntegral (poincareForm D A hcard k) a b) *
        burnsideExp D A hcard k a := by
  let z : ℝ → ℂ := fun s => a + (s : ℂ) * (b - a)
  let clamp : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc (0 : ℝ) 1 := fun s =>
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩
  have hclamp_eq : ∀ s ∈ Set.Icc (0 : ℝ) 1, clamp s = s := fun s hs => by
    simp only [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_const.min continuous_id)
  let g : ℝ → ℂ := fun s => (b - a) * poincareForm D A hcard k (z (clamp s))
  let I : ℝ → ℂ := fun s => ∫ t in (0 : ℝ)..s, g t
  let H : ℝ → ℂ := fun s => burnsideExp D A hcard k (z s) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * I s)
  have hz_cont : Continuous z :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (b - a) s := fun s => by
    simpa [z] using (Complex.ofRealCLM.hasDerivAt (x := s) |>.mul_const (b - a)).const_add a
  have hg_cont : Continuous g := by
    refine continuous_const.mul ?_
    exact (differentiableOn_poincareForm hsep k).continuousOn.comp_continuous
      (hz_cont.comp hclamp_cont) (fun s => hseg (clamp s) (hclamp_mem s))
  have hH_deriv : ∀ s ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt H 0 s := by
    intro s hs
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hE_z0 := (burnsideExp_hasDerivAt hsep k (hseg s hs)).scomp s (hz_deriv s)
    have hE_z : HasDerivAt (fun t : ℝ => burnsideExp D A hcard k (z t))
        ((b - a) * (2 * (Real.pi : ℂ) * Complex.I * poincareForm D A hcard k (z s) *
          burnsideExp D A hcard k (z s))) s :=
      hE_z0.congr_deriv (by simp [z, smul_eq_mul])
    have hI_deriv : HasDerivAt I (g s) s :=
      intervalIntegral.integral_hasDerivAt_right
        (hg_cont.intervalIntegrable 0 s)
        (hg_cont.stronglyMeasurableAtFilter MeasureTheory.volume (𝓝 s))
        hg_cont.continuousAt
    have hexp_deriv : HasDerivAt (fun t : ℝ => Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * I t))
        (Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * I s) *
          (-2 * (Real.pi : ℂ) * Complex.I * g s)) s :=
      (hI_deriv.const_mul (-2 * (Real.pi : ℂ) * Complex.I)).cexp
    have hmul := hE_z.mul hexp_deriv
    refine hmul.congr_deriv ?_
    simp only [g, hclamp_eq s hs]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (f' := fun _ : ℝ => (0 : ℂ))
    hH_deriv intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hftc
  have hH_eq : H 1 = H 0 := by linear_combination -hftc
  have hH0 : H 0 = burnsideExp D A hcard k a := by
    simp [H, z, I]
  have hI1 : I 1 = segIntegral (poincareForm D A hcard k) a b := by
    dsimp only [I, segIntegral]
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_le zero_le_one] at hs
    simp only [g, z, hclamp_eq s hs]
  have hH1 : H 1 = burnsideExp D A hcard k b *
      Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I * segIntegral (poincareForm D A hcard k) a b)) := by
    have hz1 : z 1 = b := by simp [z]
    simp only [H, hz1, hI1]
    congr 2
    ring
  rw [hH1, hH0] at hH_eq
  calc
    burnsideExp D A hcard k b
        = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * segIntegral (poincareForm D A hcard k) a b) *
            (burnsideExp D A hcard k b *
              Complex.exp (-(2 * (Real.pi : ℂ) * Complex.I *
                segIntegral (poincareForm D A hcard k) a b))) := by
            rw [mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * segIntegral (poincareForm D A hcard k) a b) *
          burnsideExp D A hcard k a := by rw [hH_eq]

/-- FTC for `burnsideExp` along any piecewise-linear chain in `extDomainScaled (3 / 4)`. -/
theorem burnsideExp_ratio_plPath {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {a b : ℂ} {γ : List ℂ}
    (hγ : IsPLChainIn (extDomainScaled D A hcard (3 / 4)) a b γ) :
    burnsideExp D A hcard k b =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * plIntegral (poincareForm D A hcard k) γ) *
        burnsideExp D A hcard k a := by
  induction hγ with
  | single _ => simp [plIntegral]
  | cons hseg _ ih =>
    have h1 := burnsideExp_ratio_seg hsep k hseg
    simp only [plIntegral, mul_add, Complex.exp_add]
    rw [ih, h1]
    ring

/-!
### Harmonic-Measure FTC Along PL Paths and PL Path Existence in `scaledDomain`
-/

lemma segIntegral_etaForm_im {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (m : Fin (A.card - 1)) {a b : ℂ}
    (hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1, a + (s : ℂ) * (b - a) ∈ scaledDomain D A lam) :
    (segIntegral (etaForm D A hcard m) a b).im =
      harmMeasure D A hcard m b - harmMeasure D A hcard m a := by
  let z : ℝ → ℂ := fun s => a + (s : ℂ) * (b - a)
  have hz_cont : Continuous z :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hz_deriv : ∀ s : ℝ, HasDerivAt z (b - a) s := fun s => by
    simpa [z] using (Complex.ofRealCLM.hasDerivAt (x := s) |>.mul_const (b - a)).const_add a
  have hx_scaled := solution_scaled_memLp D A (omegaX_eq D A hcard m) hlam1 hlam_sep
  have hderiv : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun t : ℝ => harmMeasure D A hcard m (z t))
        (((b - a) * etaForm D A hcard m (z s)).im) s := by
    intro s hs
    obtain ⟨δ, hδ, _, F, _, hF_re, hF_deriv⟩ :=
      harmPot_local_re_holomorphic D A (omegaA D A hcard m) hlam1 hx_scaled (hseg s hs)
    have hF_s := hF_deriv (z s) (mem_ball_self hδ)
    have hcompC : HasDerivAt (fun t : ℝ => (omegaConst D A hcard m : ℂ) + F (z t))
        (((∑ j : { j : Fin n // j ∈ A }, (omegaA D A hcard m j : ℂ) / (z s - D.center j.1)) -
          ∑' p : DiskIdx n A,
            (((p.2 + 1 : ℝ) : ℂ) * (omegaX D A hcard m p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
              ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z s - D.center p.1.1) ^ (p.2 + 2))) * (b - a)) s := by
      have h1 := (hF_s.scomp s (hz_deriv s)).const_add (omegaConst D A hcard m : ℂ)
      exact h1.congr_deriv (by simp [smul_eq_mul, mul_comm])
    have hre : HasDerivAt (fun t : ℝ => ((omegaConst D A hcard m : ℂ) + F (z t)).re)
        ((((∑ j : { j : Fin n // j ∈ A }, (omegaA D A hcard m j : ℂ) / (z s - D.center j.1)) -
          ∑' p : DiskIdx n A,
            (((p.2 + 1 : ℝ) : ℂ) * (omegaX D A hcard m p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
              ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z s - D.center p.1.1) ^ (p.2 + 2))) * (b - a)).re) s :=
      Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hcompC
    have hev : (fun t : ℝ => harmMeasure D A hcard m (z t)) =ᶠ[𝓝 s]
        (fun t : ℝ => ((omegaConst D A hcard m : ℂ) + F (z t)).re) := by
      have hpre : z ⁻¹' ball (z s) δ ∈ 𝓝 s :=
        hz_cont.continuousAt.preimage_mem_nhds (ball_mem_nhds (z s) hδ)
      filter_upwards [hpre] with t ht
      simp [harmMeasure, hF_re (z t) ht]
    refine (hre.congr_of_eventuallyEq hev).congr_deriv ?_
    unfold etaForm
    have hmul : (b - a) * (Complex.I *
        ((∑ j : { j : Fin n // j ∈ A }, (omegaA D A hcard m j : ℂ) / (z s - D.center j.1)) -
          ∑' p : DiskIdx n A,
            (((p.2 + 1 : ℝ) : ℂ) * (omegaX D A hcard m p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
              ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z s - D.center p.1.1) ^ (p.2 + 2)))) =
        Complex.I *
          (((∑ j : { j : Fin n // j ∈ A }, (omegaA D A hcard m j : ℂ) / (z s - D.center j.1)) -
            ∑' p : DiskIdx n A,
              (((p.2 + 1 : ℝ) : ℂ) * (omegaX D A hcard m p / ((Real.sqrt (p.2 + 1 : ℝ) : ℝ) : ℂ)) *
                ((D.radius p.1.1 : ℂ) ^ (p.2 + 1)) / (z s - D.center p.1.1) ^ (p.2 + 2))) * (b - a)) := by
      ring
    rw [hmul, Complex.mul_im]
    simp
  have heta_cont : ContinuousOn (fun s : ℝ => (b - a) * etaForm D A hcard m (z s)) (Set.Icc 0 1) :=
    continuousOn_const.mul
      ((etaForm_differentiableOn_scaledDomain D A hcard hlam1 hlam_sep m).continuousOn.comp
        hz_cont.continuousOn hseg)
  have hintC : IntervalIntegrable (fun s : ℝ => (b - a) * etaForm D A hcard m (z s))
      MeasureTheory.volume 0 1 :=
    heta_cont.intervalIntegrable_of_Icc zero_le_one
  have hintIm : IntervalIntegrable (fun s : ℝ => ((b - a) * etaForm D A hcard m (z s)).im)
      MeasureTheory.volume 0 1 :=
    (Complex.continuous_im.comp_continuousOn heta_cont).intervalIntegrable_of_Icc zero_le_one
  have him_comm : (segIntegral (etaForm D A hcard m) a b).im =
      ∫ s in (0 : ℝ)..1, ((b - a) * etaForm D A hcard m (z s)).im := by
    unfold segIntegral
    exact (Complex.imCLM.intervalIntegral_comp_comm hintC).symm
  rw [him_comm]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs => hderiv s (by simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs))
    hintIm
  simpa [z] using hftc

lemma plIntegral_etaForm_im {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (m : Fin (A.card - 1)) {a b : ℂ} {γ : List ℂ}
    (hγ : IsPLChainIn (scaledDomain D A lam) a b γ) :
    (plIntegral (etaForm D A hcard m) γ).im =
      harmMeasure D A hcard m b - harmMeasure D A hcard m a := by
  induction hγ with
  | single _ => simp [plIntegral]
  | cons hseg _ ih =>
    have h1 := segIntegral_etaForm_im D A hcard hlam1 hlam_sep m hseg
    simp only [plIntegral, Complex.add_im, h1, ih]
    ring

lemma plIntegral_nuForm_im {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {lam : ℝ} (hlam1 : 1 < lam)
    (hlam_sep : ∀ i j : Fin n, i ≠ j →
      lam * (D.radius i + D.radius j) < dist (D.center i) (D.center j))
    (j : Fin (A.card - 1)) {a b : ℂ} {γ : List ℂ}
    (hγ : IsPLChainIn (scaledDomain D A lam) a b γ) :
    (plIntegral (nuForm D A hcard j) γ).im =
      (2 * Real.pi)⁻¹ * ∑ m : Fin (A.card - 1),
        (capMatrix D A hcard)⁻¹ j m * (harmMeasure D A hcard m b - harmMeasure D A hcard m a) := by
  have heta_cont : ∀ m ∈ (Finset.univ : Finset (Fin (A.card - 1))),
      ContinuousOn (fun z => (((capMatrix D A hcard)⁻¹ j m : ℝ) : ℂ) * etaForm D A hcard m z)
        (scaledDomain D A lam) := fun m _ =>
    continuousOn_const.mul
      (etaForm_differentiableOn_scaledDomain D A hcard hlam1 hlam_sep m).continuousOn
  have hnu_eq : plIntegral (nuForm D A hcard j) γ =
      (((2 * Real.pi : ℝ)⁻¹ : ℂ)) *
        ∑ m : Fin (A.card - 1), (((capMatrix D A hcard)⁻¹ j m : ℝ) : ℂ) *
          plIntegral (etaForm D A hcard m) γ := by
    unfold nuForm
    rw [plIntegral_const_mul, plIntegral_finsetSum Finset.univ _ hγ heta_cont]
    congr 1
    exact Finset.sum_congr rfl fun m _ => plIntegral_const_mul _ _ _
  rw [hnu_eq, ← Complex.ofReal_inv, Complex.mul_im]
  simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, Complex.im_sum,
    Complex.mul_im, plIntegral_etaForm_im D A hcard hlam1 hlam_sep _ hγ]

private lemma isPLChainIn_mono {U V : Set ℂ} (hUV : U ⊆ V) {a b : ℂ} {γ : List ℂ}
    (hγ : IsPLChainIn U a b γ) : IsPLChainIn V a b γ := by
  induction hγ with
  | single ha => exact IsPLChainIn.single (hUV ha)
  | cons hseg _ ih => exact IsPLChainIn.cons (fun s hs => hUV (hseg s hs)) ih

private lemma isPLChainIn_head {U : Set ℂ} {a b : ℂ} {γ : List ℂ}
    (h : IsPLChainIn U a b γ) : ∃ tail : List ℂ, γ = a :: tail := by
  cases h with
  | single _ => exact ⟨[], rfl⟩
  | cons _ _ => exact ⟨_, rfl⟩

private lemma isPLChainIn_append {U : Set ℂ} {a b c : ℂ} {γ₁ γ₂ : List ℂ}
    (h₁ : IsPLChainIn U a b γ₁) (h₂ : IsPLChainIn U b c γ₂) :
    ∃ γ : List ℂ, IsPLChainIn U a c γ := by
  induction h₁ with
  | single _ => exact ⟨γ₂, h₂⟩
  | cons hseg _ ih =>
    obtain ⟨γ, hγ⟩ := ih h₂
    obtain ⟨tail, rfl⟩ := isPLChainIn_head hγ
    exact ⟨_ :: _ :: tail, IsPLChainIn.cons hseg hγ⟩

private lemma isPLChainIn_reverse {U : Set ℂ} {a b : ℂ} {γ : List ℂ}
    (hγ : IsPLChainIn U a b γ) : ∃ γ' : List ℂ, IsPLChainIn U b a γ' := by
  induction hγ with
  | single ha => exact ⟨[_], IsPLChainIn.single ha⟩
  | @cons u v c rest hseg _ ih =>
    obtain ⟨γ', hγ'⟩ := ih
    have hseg_rev : ∀ s ∈ Set.Icc (0 : ℝ) 1, v + (s : ℂ) * (u - v) ∈ U := by
      intro s hs
      have h1s : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hs.2], by linarith [hs.1]⟩
      have heq : v + (s : ℂ) * (u - v) = u + ((1 - s : ℝ) : ℂ) * (v - u) := by
        push_cast; ring
      rw [heq]
      exact hseg (1 - s) h1s
    have hvu : IsPLChainIn U v u [v, u] :=
      IsPLChainIn.cons hseg_rev (IsPLChainIn.single (by simpa using hseg 0 ⟨le_rfl, zero_le_one⟩))
    exact isPLChainIn_append hγ' hvu

/-- Existence of a PL chain inside `scaledDomain D A lam` (`1 < lam`) joining `radialPoint j₁ 0 0`
to `radialPoint j₂ 0 0`. -/
private lemma exists_plPath_in_scaledDomain_radialPoints {n : ℕ} (D : DiskFamily n)
    (A : Finset (Fin n)) {lam : ℝ} (hlam1 : 1 < lam)
    {j₁ j₂ : Fin n} (hj₁ : j₁ ∈ A) (hj₂ : j₂ ∈ A) :
    ∃ γ : List ℂ, IsPLChainIn (scaledDomain D A lam)
      (radialPoint D j₁ 0 0) (radialPoint D j₂ 0 0) γ := by
  have hstep : ∀ j ∈ A, ∃ z' : ℂ, z' ∈ (D.unionSet A)ᶜ ∧
      IsPLChainIn (scaledDomain D A lam) (radialPoint D j 0 0) z' [radialPoint D j 0 0, z'] := by
    intro j hj
    have hζ_mem : radialPoint D j 0 0 ∈ scaledDomain D A lam :=
      radialPoint_mem_scaledDomain D A hlam1 hj 0
    obtain ⟨δ₁, hδ₁, hball⟩ := Metric.isOpen_iff.mp (isOpen_scaledDomain D A lam) _ hζ_mem
    let S : Finset (Fin n) := A.filter (fun i => i ≠ j)
    have hδ₂_ex : ∃ δ₂ : ℝ, 0 < δ₂ ∧
        ∀ i ∈ A, i ≠ j → D.radius j + D.radius i + δ₂ < dist (D.center j) (D.center i) := by
      by_cases hSne : S.Nonempty
      · let m := S.inf' hSne (fun i => dist (D.center j) (D.center i) - (D.radius j + D.radius i))
        have hm_pos : 0 < m := by
          rw [Finset.lt_inf'_iff]
          intro i hi
          have hij : i ≠ j := (Finset.mem_filter.mp hi).2
          linarith [D.disjoint j i hij.symm]
        refine ⟨m / 2, half_pos hm_pos, fun i hi hij => ?_⟩
        have hle : m ≤ dist (D.center j) (D.center i) - (D.radius j + D.radius i) :=
          Finset.inf'_le _ (Finset.mem_filter.mpr ⟨hi, hij⟩)
        linarith
      · refine ⟨1, zero_lt_one, fun i hi hij => ?_⟩
        exact (hSne ⟨i, Finset.mem_filter.mpr ⟨hi, hij⟩⟩).elim
    obtain ⟨δ₂, hδ₂, hsep_j⟩ := hδ₂_ex
    let ε : ℝ := min (δ₁ / 2) (δ₂ / 2)
    have hε_pos : 0 < ε := lt_min (half_pos hδ₁) (half_pos hδ₂)
    refine ⟨radialPoint D j 0 ε, ?_, ?_⟩
    · simp only [DiskFamily.unionSet, DiskFamily.disk, mem_compl_iff, mem_iUnion, mem_closedBall, not_exists, not_le]
      intro i hi
      by_cases hij : i = j
      · subst hij
        rw [dist_eq_norm, radialPoint]
        simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, add_sub_cancel_left]
        rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [D.radius_pos i])]
        linarith
      · have hdist_j : dist (radialPoint D j 0 ε) (D.center j) = D.radius j + ε := by
          rw [dist_eq_norm, radialPoint]
          simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, add_sub_cancel_left]
          rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [D.radius_pos j])]
        have htri := dist_triangle (D.center j) (radialPoint D j 0 ε) (D.center i)
        rw [dist_comm (D.center j) (radialPoint D j 0 ε), hdist_j] at htri
        have hε_lt : ε < δ₂ := lt_of_le_of_lt (min_le_right _ _) (half_lt_self hδ₂)
        linarith [hsep_j i hi hij]
    · have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
          radialPoint D j 0 0 + (s : ℂ) * (radialPoint D j 0 ε - radialPoint D j 0 0) ∈
            scaledDomain D A lam := by
        intro s hs
        apply hball
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg hs.1]
        have hdiff : radialPoint D j 0 ε - radialPoint D j 0 0 = (ε : ℂ) := by
          simp [radialPoint]
        rw [hdiff, Complex.norm_real, Real.norm_of_nonneg hε_pos.le]
        have hε_lt : ε < δ₁ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ₁)
        nlinarith [hs.2]
      exact IsPLChainIn.cons hseg
        (IsPLChainIn.single (by simpa using hseg 1 ⟨zero_le_one, le_rfl⟩))
  obtain ⟨z₁', hz₁'_compl, hγ₁_pre⟩ := hstep j₁ hj₁
  obtain ⟨z₂', hz₂'_compl, hγ₂_pre⟩ := hstep j₂ hj₂
  let R : ℝ := 1 + ∑ i ∈ A, (‖D.center i‖ + D.radius i)
  have hR : ∀ i ∈ A, ‖D.center i‖ + D.radius i < R := fun i hi => by
    have hle : ‖D.center i‖ + D.radius i ≤ ∑ l ∈ A, (‖D.center l‖ + D.radius l) :=
      Finset.single_le_sum (f := fun l => ‖D.center l‖ + D.radius l)
        (fun l _ => add_nonneg (norm_nonneg _) (D.radius_pos l).le) hi
    dsimp only [R]; linarith
  obtain ⟨γ₁, hγ₁⟩ := exists_plPath_in_compl_unionSet D A hz₁'_compl hR
  obtain ⟨γ₂, hγ₂⟩ := exists_plPath_in_compl_unionSet D A hz₂'_compl hR
  have hsub := compl_unionSet_subset_scaledDomain D A hlam1
  obtain ⟨γ₂_rev, hγ₂_rev⟩ := isPLChainIn_reverse (isPLChainIn_mono hsub hγ₂)
  obtain ⟨γ₂_end, hγ₂_end⟩ := isPLChainIn_reverse hγ₂_pre
  obtain ⟨γ_a, hγ_a⟩ := isPLChainIn_append hγ₁_pre (isPLChainIn_mono hsub hγ₁)
  obtain ⟨γ_b, hγ_b⟩ := isPLChainIn_append hγ_a hγ₂_rev
  exact isPLChainIn_append hγ_b hγ₂_end

/-!
### Exact `b`-Period Multiplier Theorem `burnsideExp_shift_genSL2`
-/

/-- Base-point `b`-period multiplier at `ζ₀ = radialPoint (activeIdx k) 0 0`:
`E_j(θ_k ζ₀) = exp(2π T_{kj}) E_j(ζ₀)`. -/
private lemma burnsideExp_shift_genSL2_base {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k j : Fin (A.card - 1)) :
    burnsideExp D A hcard j
        ((genSL2 D A hcard k).act (radialPoint D (activeIdx A hcard k) 0 0)) =
      Complex.exp (2 * (Real.pi : ℂ) * (periodMatrix_hm D A hcard k j : ℂ)) *
        burnsideExp D A hcard j (radialPoint D (activeIdx A hcard k) 0 0) := by
  let lam := schottkyLam0 D
  have hlam1 : 1 < lam := one_lt_schottkyLam0 D
  have hlam_le : lam ≤ 8 / 7 := (schottkyLam0_le D).trans (by norm_num)
  have hlam_sep := schottkyLam0_sep D
  let ζ₀ : ℂ := radialPoint D (activeIdx A hcard k) 0 0
  let ζ_ref : ℂ := radialPoint D (refIdx A hcard) 0 0
  have hζ₀_sc : ζ₀ ∈ scaledDomain D A lam :=
    radialPoint_mem_scaledDomain D A hlam1 (activeIdx_mem A hcard k) 0
  have hζ_ref_sc : ζ_ref ∈ scaledDomain D A lam :=
    radialPoint_mem_scaledDomain D A hlam1 (refIdx_mem A hcard) 0
  have hsub_ext : scaledDomain D A lam ⊆ extDomainScaled D A hcard (3 / 4) :=
    (scaledDomain_subset_shrunkDomain D A (by linarith) (by linarith)).trans
      (Set.subset_union_left.trans (shrunkDomain_and_refImage_subset_extDomainScaled hsep))
  obtain ⟨γ, hγ⟩ := exists_plPath_in_scaledDomain_radialPoints D A hlam1
    (activeIdx_mem A hcard k) (refIdx_mem A hcard)
  have hpl_eq : plIntegral (poincareForm D A hcard j) γ = plIntegral (nuForm D A hcard j) γ := by
    have hfun : ∀ {a b : ℂ} {δ : List ℂ}, IsPLChainIn (scaledDomain D A lam) a b δ →
        plIntegral (poincareForm D A hcard j) δ = plIntegral (nuForm D A hcard j) δ := by
      intro a b δ hδ
      induction hδ with
      | single _ => simp [plIntegral]
      | @cons u v _ _ hseg _ ih =>
        have hseg_eq : segIntegral (poincareForm D A hcard j) u v =
            segIntegral (nuForm D A hcard j) u v := by
          unfold segIntegral
          refine intervalIntegral.integral_congr fun s hs => ?_
          have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
            simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
          rw [poincareForm_eq_nuForm_scaled hsep hlam1 hlam_le hlam_sep j _ (hseg s hs')]
        simp only [plIntegral, hseg_eq, ih]
    exact hfun hγ
  set I : ℂ := plIntegral (nuForm D A hcard j) γ
  have hratio : burnsideExp D A hcard j ζ_ref =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * I) * burnsideExp D A hcard j ζ₀ := by
    rw [← hpl_eq]
    exact burnsideExp_ratio_plPath hsep j (isPLChainIn_mono hsub_ext hγ)
  have hsch_ref := burnsideExp_schwarz hsep j hlam1 hlam_le hζ_ref_sc
  have hσ_ref : σ_n D A hcard ζ_ref = ζ_ref := by
    rw [← circleInv_ref_eq_σ_n]
    exact circleInv_radialPoint_zero D (refIdx A hcard) 0
  rw [hσ_ref] at hsch_ref
  have hsch_0 := burnsideExp_schwarz hsep j hlam1 hlam_le hζ₀_sc
  have hσ_0 : σ_n D A hcard ζ₀ = (genSL2 D A hcard k).act ζ₀ := by
    rw [← circleInv_ref_eq_σ_n]
    exact (act_genSL2_radialPoint D A hcard k 0).symm
  rw [hσ_0] at hsch_0
  have hcomb : burnsideExp D A hcard j ((genSL2 D A hcard k).act ζ₀) *
      starRingEnd ℂ (burnsideExp D A hcard j ζ₀) =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * I) *
        starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * I))) *
        burnsideExp D A hcard j ζ₀ * starRingEnd ℂ (burnsideExp D A hcard j ζ₀) := by
    rw [hsch_0, ← hsch_ref, hratio, map_mul]
    ring
  have hconj_ne : starRingEnd ℂ (burnsideExp D A hcard j ζ₀) ≠ 0 :=
    (map_ne_zero (starRingEnd ℂ)).mpr (burnsideExp_ne_zero hsep j (hsub_ext hζ₀_sc))
  have hshift_I : burnsideExp D A hcard j ((genSL2 D A hcard k).act ζ₀) =
      (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * I) *
        starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * I))) *
        burnsideExp D A hcard j ζ₀ :=
    mul_right_cancel₀ hconj_ne hcomb
  have hexp_simpl : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * I) *
      starRingEnd ℂ (Complex.exp (2 * (Real.pi : ℂ) * Complex.I * I)) =
      Complex.exp ((-4 * Real.pi * I.im : ℝ) : ℂ) := by
    rw [← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    apply Complex.ext
    · simp [Complex.mul_re, Complex.mul_im]; ring
    · simp [Complex.mul_re, Complex.mul_im]
  have hIm : I.im = -(2 * Real.pi)⁻¹ * (capMatrix D A hcard)⁻¹ j k := by
    have h := plIntegral_nuForm_im D A hcard hlam1 hlam_sep j hγ
    have hsum : (∑ m : Fin (A.card - 1), (capMatrix D A hcard)⁻¹ j m *
        (harmMeasure D A hcard m ζ_ref - harmMeasure D A hcard m ζ₀)) =
        -(capMatrix D A hcard)⁻¹ j k := by
      have hterm : ∀ m : Fin (A.card - 1),
          (capMatrix D A hcard)⁻¹ j m *
            (harmMeasure D A hcard m ζ_ref - harmMeasure D A hcard m ζ₀) =
          if m = k then -(capMatrix D A hcard)⁻¹ j k else 0 := by
        intro m
        have href : harmMeasure D A hcard m ζ_ref = 0 := harmMeasure_bdry_ref D A hcard m 0
        have hact : harmMeasure D A hcard m ζ₀ = if k = m then 1 else 0 :=
          harmMeasure_bdry_active D A hcard m k 0
        rw [href, hact]
        by_cases hmk : m = k
        · subst hmk; simp
        · have hkm : k ≠ m := fun h => hmk h.symm
          simp [hmk, hkm]
      simp_rw [hterm]
      simp
    rw [hsum] at h
    dsimp only [I]
    linarith
  have hPinv_symm : (capMatrix D A hcard)⁻¹ j k = (capMatrix D A hcard)⁻¹ k j := by
    have htr : ((capMatrix D A hcard)⁻¹)ᵀ = (capMatrix D A hcard)⁻¹ := by
      rw [Matrix.transpose_nonsing_inv, capMatrix_symm]
    exact congrFun (congrFun htr k) j
  have hT_entry : periodMatrix_hm D A hcard k j = Real.pi⁻¹ * (capMatrix D A hcard)⁻¹ k j := by
    unfold periodMatrix_hm
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hdet_ne : (capMatrix D A hcard).det ≠ 0 := (capMatrix_posDef D A hcard).det_pos.ne'
    have hmul : ((Real.pi : ℝ) • capMatrix D A hcard) * (Real.pi⁻¹ • (capMatrix D A hcard)⁻¹) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hpi, one_smul,
        Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_ne)]
    have hinv : ((Real.pi : ℝ) • capMatrix D A hcard)⁻¹ = Real.pi⁻¹ • (capMatrix D A hcard)⁻¹ :=
      Matrix.inv_eq_right_inv hmul
    rw [hinv, Matrix.smul_apply, smul_eq_mul]
  have hreal_eq : -4 * Real.pi * I.im = 2 * Real.pi * periodMatrix_hm D A hcard k j := by
    rw [hIm, hPinv_symm, hT_entry]
    field_simp [Real.pi_pos.ne']
    ring
  rw [hshift_I, hexp_simpl, hreal_eq]
  push_cast
  rfl

/-- Under `IsSchottkySeparated`, `(genSL2 k).denom` and `(genSL2 k)⁻¹.denom` never vanish on
`extDomainScaled D A hcard (3 / 4)`. -/
lemma genSL2_denom_ne_zero_on_extDomainScaled {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    (genSL2 D A hcard k).denom z ≠ 0 ∧ (genSL2 D A hcard k)⁻¹.denom z ≠ 0 := by
  set d_k := ‖D.center (activeIdx A hcard k) - D.center (refIdx A hcard)‖
  have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
  have hrk_8 : D.radius (activeIdx A hcard k) ≤ (1 / 8) * d_k := by
    simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
      (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
  constructor
  · have hp_mem : circleInv (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k))
        (D.center (refIdx A hcard)) ∈
        closedBall (schottkyCenter D A hcard (k, false))
          ((3 / 4) * schottkyRadius D A hcard (k, false)) := by
      simp only [schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte, mem_closedBall,
        dist_eq_norm]
      rw [norm_circleInv_sub, norm_sub_rev, div_le_iff₀ hdk_pos]
      nlinarith [D.radius_pos (activeIdx A hcard k)]
    have hzp : z ≠ circleInv (D.center (activeIdx A hcard k)) (D.radius (activeIdx A hcard k))
        (D.center (refIdx A hcard)) := fun h => hz (mem_iUnion.mpr ⟨(k, false), h ▸ hp_mem⟩)
    have hchi_pos : 0 < ‖(genSL2 D A hcard k).chi z‖ := by
      rw [norm_chi_genSL2]
      exact div_pos (mul_pos (D.radius_pos _) (D.radius_pos _))
        (mul_pos hdk_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzp)))
    intro h0
    have hchi0 : (genSL2 D A hcard k).chi z = 0 := by
      simp only [MobiusSL2.chi, MobiusSL2.denom] at h0 ⊢
      rw [h0, inv_zero]
    rw [hchi0, norm_zero] at hchi_pos
    exact lt_irrefl 0 hchi_pos
  · have hq_mem : circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
        (D.center (activeIdx A hcard k)) ∈
        closedBall (schottkyCenter D A hcard (k, true))
          ((3 / 4) * schottkyRadius D A hcard (k, true)) := by
      simp only [schottkyCenter, schottkyRadius, ↓reduceIte, mem_closedBall, dist_eq_norm]
      rw [norm_sub_rev, norm_refImageCenter_sub_circleInv_center]
      have hrat : D.radius (activeIdx A hcard k) / d_k ≤ 1 / 8 :=
        (div_le_iff₀ hdk_pos).mpr (by linarith)
      nlinarith [refImageRadius_pos D A hcard k]
    have hzq : z ≠ circleInv (D.center (refIdx A hcard)) (D.radius (refIdx A hcard))
        (D.center (activeIdx A hcard k)) := fun h => hz (mem_iUnion.mpr ⟨(k, true), h ▸ hq_mem⟩)
    have hchi_pos : 0 < ‖(genSL2 D A hcard k)⁻¹.chi z‖ := by
      rw [norm_chi_genSL2_inv]
      exact div_pos (mul_pos (D.radius_pos _) (D.radius_pos _))
        (mul_pos hdk_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hzq)))
    intro h0
    have hchi0 : (genSL2 D A hcard k)⁻¹.chi z = 0 := by
      simp only [MobiusSL2.chi, MobiusSL2.denom] at h0 ⊢
      rw [h0, inv_zero]
    rw [hchi0, norm_zero] at hchi_pos
    exact lt_irrefl 0 hchi_pos

/-- The open transition domain `{z ∈ extDomainScaled (3 / 4) | θ_k z ∈ extDomainScaled (3 / 4)}`
is path-connected (hence connected). -/
private lemma isConnected_genSL2_shiftDomain {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) :
    IsConnected { z : ℂ | z ∈ extDomainScaled D A hcard (3 / 4) ∧
      (genSL2 D A hcard k).act z ∈ extDomainScaled D A hcard (3 / 4) } := by
  let U : Set ℂ := { z : ℂ | z ∈ extDomainScaled D A hcard (3 / 4) ∧
    (genSL2 D A hcard k).act z ∈ extDomainScaled D A hcard (3 / 4) }
  let z_k : ℂ := D.center (activeIdx A hcard k)
  let r_k : ℝ := D.radius (activeIdx A hcard k)
  let z_n : ℂ := D.center (refIdx A hcard)
  let r_n : ℝ := D.radius (refIdx A hcard)
  let c'_k : ℂ := refImageCenter D A hcard k
  let R'_k : ℝ := refImageRadius D A hcard k
  let ζ₀ : ℂ := radialPoint D (activeIdx A hcard k) 0 0
  have hsphere_sub : ∀ θ : ℝ, radialPoint D (activeIdx A hcard k) θ 0 ∈ U := fun θ => by
    refine ⟨radialPoint_mem_extDomainScaled D A hcard (activeIdx_mem A hcard k) θ (by norm_num), ?_⟩
    rw [act_genSL2_radialPoint]
    have hζ_shrunk : radialPoint D (activeIdx A hcard k) θ 0 ∈ shrunkDomain D A (7 / 8) :=
      scaledDomain_subset_shrunkDomain D A (lam := 8 / 7) (by norm_num) (by norm_num)
        (radialPoint_mem_scaledDomain D A (by norm_num) (activeIdx_mem A hcard k) θ)
    exact shrunkDomain_and_refImage_subset_extDomainScaled hsep (Or.inr ⟨_, hζ_shrunk, rfl⟩)
  have hjoined_sphere : ∀ u : ℂ, ‖u - z_k‖ = r_k → JoinedIn U u ζ₀ := fun u hu => by
    let θ := Complex.arg (u - z_k)
    have hu_eq : u = radialPoint D (activeIdx A hcard k) θ 0 := by
      unfold radialPoint
      rw [add_zero]
      have hpolar := Complex.norm_mul_exp_arg_mul_I (u - z_k)
      rw [hu] at hpolar
      linear_combination -hpolar
    let f : unitInterval → ℂ := fun t => radialPoint D (activeIdx A hcard k) ((1 - (t : ℝ)) * θ) 0
    have hf_cont : Continuous f := by
      unfold f radialPoint
      exact continuous_const.add
        (continuous_const.mul
          (Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp
              ((continuous_const.sub continuous_subtype_val).mul continuous_const)).mul
                continuous_const)))
    refine ⟨⟨⟨f, hf_cont⟩, ?_, ?_⟩, fun t => hsphere_sub _⟩
    · change radialPoint D (activeIdx A hcard k) ((1 - 0) * θ) 0 = u
      rw [sub_zero, one_mul]
      exact hu_eq.symm
    · change radialPoint D (activeIdx A hcard k) ((1 - 1) * θ) 0 =
        radialPoint D (activeIdx A hcard k) 0 0
      rw [sub_self, zero_mul]
  have hpath : IsPathConnected U := by
    refine ⟨ζ₀, hsphere_sub 0, fun z hz => ?_⟩
    suffices JoinedIn U z ζ₀ from this.symm
    by_cases hzk : ‖z - z_k‖ ≤ r_k
    · have hz_gt : (3 / 4) * r_k < ‖z - z_k‖ := by
        by_contra hle; push Not at hle
        exact hz.1 (mem_iUnion.mpr ⟨(k, false), by simpa [schottkyCenter, schottkyRadius, dist_eq_norm] using hle⟩)
      have hz_pos : 0 < ‖z - z_k‖ := by linarith [D.radius_pos (activeIdx A hcard k)]
      let α : ℝ → ℝ := fun t => 1 - t + t * (r_k / ‖z - z_k‖)
      let γ : unitInterval → ℂ := fun t => z_k + (α t : ℂ) * (z - z_k)
      have hγ_cont : Continuous γ := by unfold γ α; continuity
      have hγ_norm : ∀ t : unitInterval, (3 / 4) * r_k < ‖γ t - z_k‖ ∧ ‖γ t - z_k‖ ≤ r_k := by
        intro t
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hrat : 1 ≤ r_k / ‖z - z_k‖ := (one_le_div hz_pos).mpr hzk
        have hα1 : 1 ≤ α t := by dsimp only [α]; nlinarith
        have hα2 : α t ≤ r_k / ‖z - z_k‖ := by dsimp only [α]; nlinarith
        have hnorm : ‖γ t - z_k‖ = α t * ‖z - z_k‖ := by
          simp only [γ, add_sub_cancel_left, norm_mul, Complex.norm_real]
          rw [Real.norm_of_nonneg (by linarith)]
        rw [hnorm]
        refine ⟨by nlinarith, ?_⟩
        calc α t * ‖z - z_k‖ ≤ (r_k / ‖z - z_k‖) * ‖z - z_k‖ :=
              mul_le_mul_of_nonneg_right hα2 hz_pos.le
          _ = r_k := div_mul_cancel₀ r_k hz_pos.ne'
      have hγ_mem : ∀ t : unitInterval, γ t ∈ U := by
        intro t
        have hn := hγ_norm t
        have hγ_ext : γ t ∈ extDomainScaled D A hcard (3 / 4) := by
          intro hmem
          rcases mem_iUnion.mp hmem with ⟨s, hs⟩
          by_cases hsk : s = (k, false)
          · subst hsk
            simp only [schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
              mem_closedBall, dist_eq_norm] at hs
            linarith [hn.1]
          · have h1 : γ t ∈ schottkyDisk D A hcard (k, false) := by
              simpa [schottkyDisk, schottkyCenter, schottkyRadius, dist_eq_norm] using hn.2
            have h2 : γ t ∈ schottkyDisk D A hcard s :=
              closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s]) hs
            exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard (Ne.symm hsk)) h1 h2
        refine ⟨hγ_ext, ?_⟩
        have hden := (genSL2_denom_ne_zero_on_extDomainScaled hsep k hγ_ext).1
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨s, hs⟩
        by_cases hsk : s = (k, true)
        · subst hsk
          simp only [schottkyCenter, schottkyRadius, ↓reduceIte, mem_closedBall, dist_eq_norm] at hs
          have hγ_ne : γ t ≠ z_k := fun h0 => by
            rw [h0, sub_self, norm_zero] at hn; linarith [D.radius_pos (activeIdx A hcard k)]
          have hact := act_genSL2 D A hcard k hγ_ne hden
          have hy_ball : (genSL2 D A hcard k).act (γ t) ∈ ball c'_k R'_k := by
            rw [mem_ball, dist_eq_norm]; linarith [refImageRadius_pos D A hcard k]
          rw [hact] at hy_ball
          have hu_ball : circleInv z_k r_k (γ t) ∈ ball z_k r_k :=
            (mem_ball_iff_circleInv_mem_refImage D A hcard k _).mpr hy_ball
          rw [mem_ball, dist_eq_norm, norm_circleInv_sub] at hu_ball
          have hγ_pos : 0 < ‖γ t - z_k‖ := by linarith [D.radius_pos (activeIdx A hcard k)]
          rw [div_lt_iff₀ hγ_pos] at hu_ball
          nlinarith [D.radius_pos (activeIdx A hcard k)]
        · have hs_disk : (genSL2 D A hcard k).act (γ t) ∈ schottkyDisk D A hcard s :=
            closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s]) hs
          have hne_inv : s ≠ SignedGen.inv (k, false) := by simpa [SignedGen.inv] using hsk
          have hback := evalGen_maps_other_disk_to_scaled hsep (s₁ := (k, false)) hne_inv hs_disk
          simp only [evalGen, Bool.false_eq_true, ↓reduceIte] at hback
          rw [← MobiusSL2.act_mul _ _ hden, inv_mul_cancel, MobiusSL2.act_one] at hback
          exact hγ_ext (mem_iUnion.mpr ⟨(k, false), hback⟩)
      have hγ1_norm : ‖γ 1 - z_k‖ = r_k := by
        simp only [γ, α, Set.Icc.coe_one, sub_self, zero_add, one_mul, add_sub_cancel_left,
          norm_mul, Complex.norm_real]
        rw [Real.norm_of_nonneg (div_nonneg (D.radius_pos _).le hz_pos.le)]
        exact div_mul_cancel₀ r_k hz_pos.ne'
      have hjoined1 : JoinedIn U z (γ 1) :=
        ⟨⟨⟨γ, hγ_cont⟩, by simp [γ, α], rfl⟩, hγ_mem⟩
      exact hjoined1.trans (hjoined_sphere (γ 1) hγ1_norm)
    · push Not at hzk
      set w : ℂ := (genSL2 D A hcard k).act z
      have hden_z := (genSL2_denom_ne_zero_on_extDomainScaled hsep k hz.1).1
      have hz_ne_zk : z ≠ z_k := fun h0 => by
        rw [h0, sub_self, norm_zero] at hzk; linarith [D.radius_pos (activeIdx A hcard k)]
      have hw_ball : w ∈ ball c'_k R'_k := by
        change (genSL2 D A hcard k).act z ∈ ball c'_k R'_k
        rw [act_genSL2 D A hcard k hz_ne_zk hden_z, ← mem_ball_iff_circleInv_mem_refImage,
          mem_ball, dist_eq_norm, norm_circleInv_sub]
        rw [div_lt_iff₀ (by linarith [D.radius_pos (activeIdx A hcard k)])]
        nlinarith [D.radius_pos (activeIdx A hcard k)]
      have hw_lt : ‖w - c'_k‖ < R'_k := by simpa [mem_ball, dist_eq_norm] using hw_ball
      have hw_gt : (3 / 4) * R'_k < ‖w - c'_k‖ := by
        by_contra hle; push Not at hle
        exact hz.2 (mem_iUnion.mpr ⟨(k, true), by simpa [schottkyCenter, schottkyRadius, dist_eq_norm] using hle⟩)
      have hw_pos : 0 < ‖w - c'_k‖ := by linarith [refImageRadius_pos D A hcard k]
      let β : ℝ → ℝ := fun t => 1 - t + t * (R'_k / ‖w - c'_k‖)
      let η : unitInterval → ℂ := fun t => c'_k + (β t : ℂ) * (w - c'_k)
      let γ : unitInterval → ℂ := fun t => (genSL2 D A hcard k)⁻¹.act (η t)
      have hη_norm : ∀ t : unitInterval, (3 / 4) * R'_k < ‖η t - c'_k‖ ∧ ‖η t - c'_k‖ ≤ R'_k := by
        intro t
        have ht0 : (0 : ℝ) ≤ t := t.2.1
        have ht1 : (t : ℝ) ≤ 1 := t.2.2
        have hrat : 1 ≤ R'_k / ‖w - c'_k‖ := (one_le_div hw_pos).mpr hw_lt.le
        have hβ1 : 1 ≤ β t := by dsimp only [β]; nlinarith
        have hβ2 : β t ≤ R'_k / ‖w - c'_k‖ := by dsimp only [β]; nlinarith
        have hnorm : ‖η t - c'_k‖ = β t * ‖w - c'_k‖ := by
          simp only [η, add_sub_cancel_left, norm_mul, Complex.norm_real]
          rw [Real.norm_of_nonneg (by linarith)]
        rw [hnorm]
        refine ⟨by nlinarith, ?_⟩
        calc β t * ‖w - c'_k‖ ≤ (R'_k / ‖w - c'_k‖) * ‖w - c'_k‖ :=
              mul_le_mul_of_nonneg_right hβ2 hw_pos.le
          _ = R'_k := div_mul_cancel₀ R'_k hw_pos.ne'
      have hη_ext : ∀ t : unitInterval, η t ∈ extDomainScaled D A hcard (3 / 4) := by
        intro t hmem
        have hn := hη_norm t
        rcases mem_iUnion.mp hmem with ⟨s, hs⟩
        by_cases hsk : s = (k, true)
        · subst hsk
          simp only [schottkyCenter, schottkyRadius, ↓reduceIte, mem_closedBall, dist_eq_norm] at hs
          linarith [hn.1]
        · have h1 : η t ∈ schottkyDisk D A hcard (k, true) := by
            simpa [schottkyDisk, schottkyCenter, schottkyRadius, dist_eq_norm] using hn.2
          have h2 : η t ∈ schottkyDisk D A hcard s :=
            closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s]) hs
          exact Set.disjoint_left.mp (schottkyDisk_disjoint D A hcard (Ne.symm hsk)) h1 h2
      have hγ_cont : Continuous γ := by
        have hη_cont : Continuous η := by unfold η β; continuity
        refine continuous_iff_continuousAt.mpr fun t => ?_
        have hden := (genSL2_denom_ne_zero_on_extDomainScaled hsep k (hη_ext t)).2
        have hact_cont : ContinuousAt (genSL2 D A hcard k)⁻¹.act (η t) :=
          ((genSL2 D A hcard k)⁻¹.hasDerivAt_act hden).continuousAt
        exact hact_cont.comp hη_cont.continuousAt
      have hγ_mem : ∀ t : unitInterval, γ t ∈ U := by
        intro t
        have hden_inv := (genSL2_denom_ne_zero_on_extDomainScaled hsep k (hη_ext t)).2
        have hact_back : (genSL2 D A hcard k).act (γ t) = η t := by
          change (genSL2 D A hcard k).act ((genSL2 D A hcard k)⁻¹.act (η t)) = η t
          rw [← MobiusSL2.act_mul _ _ hden_inv, mul_inv_cancel, MobiusSL2.act_one]
        have hγ_ext : γ t ∈ extDomainScaled D A hcard (3 / 4) := by
          intro hmem
          rcases mem_iUnion.mp hmem with ⟨s, hs⟩
          by_cases hsk : s = (k, false)
          · subst hsk
            simp only [schottkyCenter, schottkyRadius, Bool.false_eq_true, ↓reduceIte,
              mem_closedBall, dist_eq_norm] at hs
            have hη_disk : η t ∈ closedBall c'_k R'_k := by
              simpa [mem_closedBall, dist_eq_norm] using (hη_norm t).2
            have hη_ne_zn : η t ≠ z_n := fun h0 => by
              rw [h0] at hη_disk
              exact refCenter_notMem_refImage D A hcard k hη_disk
            have hact_inv := act_genSL2_inv D A hcard k hη_ne_zn hden_inv
            set v := circleInv z_n r_n (η t)
            have hv_disk : v ∈ closedBall z_k r_k := by
              rw [mem_closedBall_iff_circleInv_mem_refImage,
                circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hη_ne_zn]
              exact hη_disk
            have hv_ne_zk : v ≠ z_k := by
              intro h0
              have hη_q : η t = circleInv z_n r_n z_k := by
                rw [← h0]; exact (circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hη_ne_zn).symm
              have hq_mem : circleInv z_n r_n z_k ∈ closedBall c'_k ((3 / 4) * R'_k) := by
                rw [mem_closedBall, dist_eq_norm, norm_sub_rev, norm_refImageCenter_sub_circleInv_center]
                set d_k := ‖z_k - z_n‖
                have hdk_pos : 0 < d_k := center_dist_pos D A hcard k
                have hrk_8 : r_k ≤ (1 / 8) * d_k := by
                  simpa [dist_eq_norm] using hsep.radius_le_eighth_dist (activeIdx_mem A hcard k)
                    (activeIdx_mem A hcard k) (refIdx_mem A hcard) (activeIdx_ne_refIdx A hcard k)
                have hrat : r_k / d_k ≤ 1 / 8 := (div_le_iff₀ hdk_pos).mpr (by linarith)
                nlinarith [refImageRadius_pos D A hcard k]
              exact hη_ext t (mem_iUnion.mpr ⟨(k, true), hη_q ▸ hq_mem⟩)
            have hγ_norm_ge : r_k ≤ ‖γ t - z_k‖ := by
              change r_k ≤ ‖(genSL2 D A hcard k)⁻¹.act (η t) - z_k‖
              rw [hact_inv, norm_circleInv_sub]
              have hv_pos : 0 < ‖v - z_k‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hv_ne_zk)
              have hv_le : ‖v - z_k‖ ≤ r_k := by simpa [mem_closedBall, dist_eq_norm] using hv_disk
              rw [le_div_iff₀ hv_pos]
              nlinarith [D.radius_pos (activeIdx A hcard k)]
            linarith [D.radius_pos (activeIdx A hcard k)]
          · have hs_disk : γ t ∈ schottkyDisk D A hcard s :=
              closedBall_subset_closedBall (by nlinarith [schottkyRadius_pos D A hcard s]) hs
            have hne_inv : s ≠ SignedGen.inv (k, true) := by simpa [SignedGen.inv] using hsk
            have hfwd := evalGen_maps_other_disk_to_scaled hsep (s₁ := (k, true)) hne_inv hs_disk
            simp only [evalGen, ↓reduceIte] at hfwd
            rw [hact_back] at hfwd
            exact hη_ext t (mem_iUnion.mpr ⟨(k, true), hfwd⟩)
        exact ⟨hγ_ext, hact_back ▸ hη_ext t⟩
      have hγ0 : γ 0 = z := by
        change (genSL2 D A hcard k)⁻¹.act (η 0) = z
        have hη0 : η 0 = (genSL2 D A hcard k).act z := by simp [η, β, w]
        rw [hη0, ← MobiusSL2.act_mul _ _ hden_z, inv_mul_cancel, MobiusSL2.act_one]
      have hγ1_norm : ‖γ 1 - z_k‖ = r_k := by
        have hη1_norm : ‖η 1 - c'_k‖ = R'_k := by
          simp only [η, β, Set.Icc.coe_one, sub_self, zero_add, one_mul, add_sub_cancel_left,
            norm_mul, Complex.norm_real]
          rw [Real.norm_of_nonneg (div_nonneg (refImageRadius_pos D A hcard k).le hw_pos.le)]
          exact div_mul_cancel₀ R'_k hw_pos.ne'
        have hη1_disk : η 1 ∈ closedBall c'_k R'_k := by
          rw [mem_closedBall, dist_eq_norm, hη1_norm]
        have hη1_ne_zn : η 1 ≠ z_n := fun h0 => by
          rw [h0] at hη1_disk
          exact refCenter_notMem_refImage D A hcard k hη1_disk
        have hden1 := (genSL2_denom_ne_zero_on_extDomainScaled hsep k (hη_ext 1)).2
        set v₁ := circleInv z_n r_n (η 1)
        have hv1_ne_zn : v₁ ≠ z_n :=
          circleInv_ne_center (D.radius_pos (refIdx A hcard)).ne' hη1_ne_zn
        have hsq := norm_circleInv_sub_refImageCenter_sq D A hcard k hv1_ne_zn
        rw [circleInv_involutive (D.radius_pos (refIdx A hcard)).ne' hη1_ne_zn, hη1_norm, sub_self] at hsq
        have hcoef_pos : 0 < r_n ^ 4 / (‖v₁ - z_n‖ ^ 2 * (‖z_k - z_n‖ ^ 2 - r_k ^ 2)) := by
          have := D.radius_pos (refIdx A hcard)
          have := norm_pos_iff.mpr (sub_ne_zero.mpr hv1_ne_zn)
          have := center_dist_sq_sub_radius_sq_pos D A hcard k
          positivity
        have hv1_sq : ‖v₁ - z_k‖ ^ 2 - r_k ^ 2 = 0 :=
          (mul_eq_zero.mp hsq.symm).resolve_left hcoef_pos.ne'
        have hv1_norm : ‖v₁ - z_k‖ = r_k := by
          nlinarith [norm_nonneg (v₁ - z_k), D.radius_pos (activeIdx A hcard k)]
        change ‖(genSL2 D A hcard k)⁻¹.act (η 1) - z_k‖ = r_k
        rw [act_genSL2_inv D A hcard k hη1_ne_zn hden1,
          circleInv_fix_boundary (D.radius_pos (activeIdx A hcard k)) hv1_norm, hv1_norm]
      have hjoined1 : JoinedIn U z (γ 1) :=
        ⟨⟨⟨γ, hγ_cont⟩, hγ0, rfl⟩, hγ_mem⟩
      exact hjoined1.trans (hjoined_sphere (γ 1) hγ1_norm)
  exact hpath.isConnected

/-- **Exact `b`-Period Multiplier Theorem** for `burnsideExp`:
for ALL `k j : Fin (A.card - 1)` and ALL `z ∈ extDomainScaled D A hcard (3 / 4)` with
`(genSL2 D A hcard k).act z ∈ extDomainScaled D A hcard (3 / 4)`,
`E_j(θ_k z) = exp(2π T_{kj}) E_j(z)` where `T = periodMatrix_hm D A hcard`. -/
theorem burnsideExp_shift_genSL2 {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k j : Fin (A.card - 1)) {z : ℂ}
    (hz : z ∈ extDomainScaled D A hcard (3 / 4))
    (hθz : (genSL2 D A hcard k).act z ∈ extDomainScaled D A hcard (3 / 4)) :
    burnsideExp D A hcard j ((genSL2 D A hcard k).act z) =
      Complex.exp (2 * (Real.pi : ℂ) * (periodMatrix_hm D A hcard k j : ℂ)) *
        burnsideExp D A hcard j z := by
  let U : Set ℂ := { w : ℂ | w ∈ extDomainScaled D A hcard (3 / 4) ∧
    (genSL2 D A hcard k).act w ∈ extDomainScaled D A hcard (3 / 4) }
  have hU_open : IsOpen U := by
    have h1 := isOpen_extDomainScaled D A hcard (3 / 4)
    refine isOpen_iff_mem_nhds.mpr fun w hw => ?_
    have hden := (genSL2_denom_ne_zero_on_extDomainScaled hsep k hw.1).1
    have hcont : ContinuousAt (genSL2 D A hcard k).act w :=
      ((genSL2 D A hcard k).hasDerivAt_act hden).continuousAt
    have hpre : (genSL2 D A hcard k).act ⁻¹' extDomainScaled D A hcard (3 / 4) ∈ 𝓝 w :=
      hcont.preimage_mem_nhds (h1.mem_nhds hw.2)
    exact Filter.inter_mem (h1.mem_nhds hw.1) hpre
  have hU_conn : IsPreconnected U := (isConnected_genSL2_shiftDomain hsep k).isPreconnected
  let f : ℂ → ℂ := fun w => burnsideExp D A hcard j ((genSL2 D A hcard k).act w)
  let g : ℂ → ℂ := burnsideExp D A hcard j
  have hf_deriv : ∀ w ∈ U, HasDerivAt f
      (2 * (Real.pi : ℂ) * Complex.I * poincareForm D A hcard j w * f w) w := by
    intro w hw
    have hden := (genSL2_denom_ne_zero_on_extDomainScaled hsep k hw.1).1
    have hcomp := (burnsideExp_hasDerivAt hsep j hw.2).comp w ((genSL2 D A hcard k).hasDerivAt_act hden)
    have hword : evalSL2 D A hcard (SWord.ofGen (k, true)) = genSL2 D A hcard k := by
      simp [evalSL2, SWord.ofGen, evalList, evalGen]
    have hinv := poincareForm_gamma_invariant hsep j (SWord.ofGen (k, true)) hw.1 (by rwa [hword])
    rw [hword] at hinv
    refine hcomp.congr_deriv ?_
    calc
      2 * (Real.pi : ℂ) * Complex.I *
          poincareForm D A hcard j ((genSL2 D A hcard k).act w) * f w *
          ((genSL2 D A hcard k).chi w) ^ 2
          = 2 * (Real.pi : ℂ) * Complex.I *
              (poincareForm D A hcard j ((genSL2 D A hcard k).act w) *
                ((genSL2 D A hcard k).chi w) ^ 2) * f w := by ring
      _ = 2 * (Real.pi : ℂ) * Complex.I * poincareForm D A hcard j w * f w := by rw [hinv]
  have hf_diff : DifferentiableOn ℂ f U := fun w hw => (hf_deriv w hw).differentiableAt.differentiableWithinAt
  have hg_diff : DifferentiableOn ℂ g U := (burnsideExp_differentiableOn hsep j).mono (fun _ hw => hw.1)
  have hf_ne : ∀ w ∈ U, f w ≠ 0 := fun w hw => burnsideExp_ne_zero hsep j hw.2
  have hg_ne : ∀ w ∈ U, g w ≠ 0 := fun w hw => burnsideExp_ne_zero hsep j hw.1
  have hld : ∀ w ∈ U, deriv f w / f w = deriv g w / g w := by
    intro w hw
    rw [(hf_deriv w hw).deriv, mul_div_cancel_right₀ _ (hf_ne w hw),
      burnsideExp_logDeriv hsep j hw.1]
  obtain ⟨C, _, hC⟩ := eq_const_mul_exp_of_logDeriv_eq hU_open hU_conn hf_diff hg_diff hf_ne hg_ne hld
  let ζ₀ : ℂ := radialPoint D (activeIdx A hcard k) 0 0
  have hζ₀_U : ζ₀ ∈ U := by
    refine ⟨radialPoint_mem_extDomainScaled D A hcard (activeIdx_mem A hcard k) 0 (by norm_num), ?_⟩
    rw [act_genSL2_radialPoint]
    have hζ_shrunk : ζ₀ ∈ shrunkDomain D A (7 / 8) :=
      scaledDomain_subset_shrunkDomain D A (lam := 8 / 7) (by norm_num) (by norm_num)
        (radialPoint_mem_scaledDomain D A (by norm_num) (activeIdx_mem A hcard k) 0)
    exact shrunkDomain_and_refImage_subset_extDomainScaled hsep (Or.inr ⟨_, hζ_shrunk, rfl⟩)
  have hC_base : C * g ζ₀ =
      Complex.exp (2 * (Real.pi : ℂ) * (periodMatrix_hm D A hcard k j : ℂ)) * g ζ₀ := by
    rw [← hC ζ₀ hζ₀_U]
    exact burnsideExp_shift_genSL2_base hsep k j
  have hC_eq : C = Complex.exp (2 * (Real.pi : ℂ) * (periodMatrix_hm D A hcard k j : ℂ)) :=
    mul_right_cancel₀ (hg_ne ζ₀ hζ₀_U) hC_base
  rw [← hC_eq]
  exact hC z ⟨hz, hθz⟩

/-!
## Section 4: Concrete Abel Map `abelInf_sk` and Verification of All `SchottkyFayData` Abel Axioms
-/

/-- Concrete Burnside–Schottky Abel map from `∞`:
`abelInf_sk z k = (2πi)⁻¹ * log (burnsideExp k z)`. -/
def abelInf_sk {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (hcard : 2 ≤ A.card)
    (z : ℂ) (k : Fin (A.card - 1)) : ℂ :=
  (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * Complex.log (burnsideExp D A hcard k z)

lemma abelInf_sk_exp {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {z : ℂ} (hz : z ∈ extDomainScaled D A hcard (3 / 4)) :
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * abelInf_sk D A hcard z k) =
      burnsideExp D A hcard k z := by
  unfold abelInf_sk
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  rw [← mul_assoc, mul_inv_cancel₀ h2pi, one_mul]
  exact Complex.exp_log (burnsideExp_ne_zero hsep k hz)

/-- Local holomorphic lift of `abelInf_sk` with exact derivative `poincareForm` on
`extDomainScaled D A hcard (3 / 4)`. -/
theorem abelInf_sk_loc_with_deriv_on_extDomainScaled {n : ℕ} {D : DiskFamily n}
    {A : Finset (Fin n)} {hcard : 2 ≤ A.card} {ρ : ℝ}
    (hsep : IsSchottkySeparated D A hcard ρ)
    {z₀ : ℂ} (hz₀ : z₀ ∈ extDomainScaled D A hcard (3 / 4)) :
    ∃ V ∈ 𝓝 z₀, ∃ A_loc : ℂ → (Fin (A.card - 1) → ℂ),
      DifferentiableOn ℂ A_loc V ∧
      (∀ z ∈ V, ∀ k : Fin (A.card - 1),
        HasDerivAt (fun ζ => A_loc ζ k) (poincareForm D A hcard k z) z) ∧
      (∀ z ∈ V, ∀ k : Fin (A.card - 1), ∃ m : ℤ, abelInf_sk D A hcard z k - A_loc z k = (m : ℂ)) := by
  have hopen := isOpen_extDomainScaled D A hcard (3 / 4)
  have hV_ex : ∀ k : Fin (A.card - 1),
      { z : ℂ | ‖burnsideExp D A hcard k z / burnsideExp D A hcard k z₀ - 1‖ < 1 / 2 } ∈ 𝓝 z₀ := by
    intro k
    have hcont : ContinuousAt (fun z => burnsideExp D A hcard k z / burnsideExp D A hcard k z₀ - 1) z₀ :=
      ((((burnsideExp_differentiableOn hsep k).differentiableAt (hopen.mem_nhds hz₀)).continuousAt).div_const _).sub
        continuousAt_const
    have hval : ‖burnsideExp D A hcard k z₀ / burnsideExp D A hcard k z₀ - 1‖ < 1 / 2 := by
      rw [div_self (burnsideExp_ne_zero hsep k hz₀), sub_self, norm_zero]
      norm_num
    exact (hcont.norm.preimage_mem_nhds (Iio_mem_nhds hval))
  let V : Set ℂ := extDomainScaled D A hcard (3 / 4) ∩
    ⋂ k : Fin (A.card - 1),
      { z : ℂ | ‖burnsideExp D A hcard k z / burnsideExp D A hcard k z₀ - 1‖ < 1 / 2 }
  have hV_nhds : V ∈ 𝓝 z₀ :=
    Filter.inter_mem (hopen.mem_nhds hz₀) (Filter.iInter_mem.mpr hV_ex)
  let A_loc : ℂ → (Fin (A.card - 1) → ℂ) := fun z k =>
    abelInf_sk D A hcard z₀ k +
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        Complex.log (burnsideExp D A hcard k z / burnsideExp D A hcard k z₀)
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hderiv : ∀ z ∈ V, ∀ k : Fin (A.card - 1),
      HasDerivAt (fun ζ => A_loc ζ k) (poincareForm D A hcard k z) z := by
    intro z hz k
    have hz_ext : z ∈ extDomainScaled D A hcard (3 / 4) := hz.1
    have hlt : ‖burnsideExp D A hcard k z / burnsideExp D A hcard k z₀ - 1‖ < 1 / 2 :=
      Set.mem_iInter.mp hz.2 k
    have hslit : burnsideExp D A hcard k z / burnsideExp D A hcard k z₀ ∈ Complex.slitPlane := by
      have h1 : ‖burnsideExp D A hcard k z / burnsideExp D A hcard k z₀ - 1‖ < 1 := by linarith
      simpa using Complex.mem_slitPlane_of_norm_lt_one h1
    have hq_deriv : HasDerivAt (fun ζ => burnsideExp D A hcard k ζ / burnsideExp D A hcard k z₀)
        ((2 * (Real.pi : ℂ) * Complex.I * poincareForm D A hcard k z * burnsideExp D A hcard k z) /
          burnsideExp D A hcard k z₀) z :=
      (burnsideExp_hasDerivAt hsep k hz_ext).div_const _
    have hlog := (Complex.hasDerivAt_log hslit).comp z hq_deriv
    have hA := (hlog.const_mul ((2 * (Real.pi : ℂ) * Complex.I)⁻¹)).const_add
      (abelInf_sk D A hcard z₀ k)
    refine hA.congr_deriv ?_
    have hne_z := burnsideExp_ne_zero hsep k hz_ext
    have hne_z0 := burnsideExp_ne_zero hsep k hz₀
    field_simp [h2pi, hne_z, hne_z0]
  refine ⟨V, hV_nhds, A_loc, ?_, hderiv, ?_⟩
  · intro z hz
    exact (differentiableAt_pi.mpr fun k => (hderiv z hz k).differentiableAt).differentiableWithinAt
  · intro z hz k
    have hz_ext : z ∈ extDomainScaled D A hcard (3 / 4) := hz.1
    have hne_z := burnsideExp_ne_zero hsep k hz_ext
    have hne_z0 := burnsideExp_ne_zero hsep k hz₀
    have hexp_A : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * A_loc z k) =
        burnsideExp D A hcard k z := by
      dsimp only [A_loc]
      rw [mul_add, Complex.exp_add, abelInf_sk_exp hsep k hz₀, ← mul_assoc,
        mul_inv_cancel₀ h2pi, one_mul, Complex.exp_log (div_ne_zero hne_z hne_z0)]
      exact mul_div_cancel₀ _ hne_z0
    have hexp_diff : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (abelInf_sk D A hcard z k - A_loc z k)) = 1 := by
      rw [mul_sub, Complex.exp_sub, abelInf_sk_exp hsep k hz_ext, hexp_A, div_self hne_z]
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_diff
    refine ⟨m, ?_⟩
    have hm' : 2 * (Real.pi : ℂ) * Complex.I * (abelInf_sk D A hcard z k - A_loc z k) =
        2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by
      linear_combination hm
    exact mul_left_cancel₀ h2pi hm'

/-- Local holomorphic lift with exact derivative `poincareForm` on `doubleScaledDomain D A hcard lam`
for any `1 < lam ≤ 8 / 7`. -/
theorem abelInf_sk_loc_with_deriv {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ 8 / 7)
    {z₀ : ℂ} (hz₀ : z₀ ∈ doubleScaledDomain D A hcard lam) :
    ∃ V ∈ 𝓝 z₀, ∃ A_loc : ℂ → (Fin (A.card - 1) → ℂ),
      DifferentiableOn ℂ A_loc V ∧
      (∀ z ∈ V, ∀ k : Fin (A.card - 1),
        HasDerivAt (fun ζ => A_loc ζ k) (poincareForm D A hcard k z) z) ∧
      (∀ z ∈ V, ∀ k : Fin (A.card - 1), ∃ m : ℤ, abelInf_sk D A hcard z k - A_loc z k = (m : ℂ)) :=
  abelInf_sk_loc_with_deriv_on_extDomainScaled hsep
    (doubleScaledDomain_subset_extDomainScaled_three_quarters hsep hlam1 hlam_le hz₀)

/-- Exact `SchottkyFayData.habel_inf_loc` axiom for `abelInf_sk`. -/
theorem abelInf_sk_loc {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {lam : ℝ} (hlam1 : 1 < lam) (hlam_le : lam ≤ 8 / 7) :
    ∀ z₀ ∈ doubleScaledDomain D A hcard lam,
      ∃ V ∈ 𝓝 z₀, ∃ A_loc : ℂ → (Fin (A.card - 1) → ℂ),
        DifferentiableOn ℂ A_loc V ∧
        ∀ z ∈ V, ∀ j : Fin (A.card - 1), ∃ m : ℤ, abelInf_sk D A hcard z j - A_loc z j = (m : ℂ) := by
  intro z₀ hz₀
  obtain ⟨V, hV, A_loc, hdiff, _, hint⟩ := abelInf_sk_loc_with_deriv hsep hlam1 hlam_le hz₀
  exact ⟨V, hV, A_loc, hdiff, hint⟩

/-- Exact `SchottkyFayData.habel_inf_shift` axiom for `abelInf_sk` with `T = periodMatrix_hm`. -/
theorem abelInf_sk_shift {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) (θ : ℝ) :
    let ζ := radialPoint D (activeIdx A hcard k) θ 0
    ∀ j : Fin (A.card - 1), ∃ m : ℤ,
      abelInf_sk D A hcard ((genSL2 D A hcard k).act ζ) j -
        (abelInf_sk D A hcard ζ j - Complex.I * (periodMatrix_hm D A hcard k j : ℂ)) = (m : ℂ) := by
  intro ζ j
  have hζ_ext : ζ ∈ extDomainScaled D A hcard (3 / 4) :=
    radialPoint_mem_extDomainScaled D A hcard (activeIdx_mem A hcard k) θ (by norm_num)
  have hθζ_ext : (genSL2 D A hcard k).act ζ ∈ extDomainScaled D A hcard (3 / 4) := by
    rw [act_genSL2_radialPoint]
    have hζ_shrunk : ζ ∈ shrunkDomain D A (7 / 8) :=
      scaledDomain_subset_shrunkDomain D A (lam := 8 / 7) (by norm_num) (by norm_num)
        (radialPoint_mem_scaledDomain D A (by norm_num) (activeIdx_mem A hcard k) θ)
    exact shrunkDomain_and_refImage_subset_extDomainScaled hsep (Or.inr ⟨_, hζ_shrunk, rfl⟩)
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hexp_eq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (abelInf_sk D A hcard ((genSL2 D A hcard k).act ζ) j -
        (abelInf_sk D A hcard ζ j - Complex.I * (periodMatrix_hm D A hcard k j : ℂ)))) = 1 := by
    have h1 : 2 * (Real.pi : ℂ) * Complex.I *
        (abelInf_sk D A hcard ((genSL2 D A hcard k).act ζ) j -
          (abelInf_sk D A hcard ζ j - Complex.I * (periodMatrix_hm D A hcard k j : ℂ))) =
        2 * (Real.pi : ℂ) * Complex.I * abelInf_sk D A hcard ((genSL2 D A hcard k).act ζ) j -
          (2 * (Real.pi : ℂ) * (periodMatrix_hm D A hcard k j : ℂ) +
            2 * (Real.pi : ℂ) * Complex.I * abelInf_sk D A hcard ζ j) := by
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination 2 * (Real.pi : ℂ) * (periodMatrix_hm D A hcard k j : ℂ) * hi2
    rw [h1, Complex.exp_sub, Complex.exp_add, abelInf_sk_exp hsep j hθζ_ext,
      abelInf_sk_exp hsep j hζ_ext, burnsideExp_shift_genSL2 hsep k j hζ_ext hθζ_ext]
    exact div_self (mul_ne_zero (Complex.exp_ne_zero _) (burnsideExp_ne_zero hsep j hζ_ext))
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_eq
  refine ⟨m, ?_⟩
  have hm' : 2 * (Real.pi : ℂ) * Complex.I *
      (abelInf_sk D A hcard ((genSL2 D A hcard k).act ζ) j -
        (abelInf_sk D A hcard ζ j - Complex.I * (periodMatrix_hm D A hcard k j : ℂ))) =
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by
    linear_combination hm
  exact mul_left_cancel₀ h2pi hm'

/-- Exact `SchottkyFayData.habel_inf_decay` axiom for `abelInf_sk`: `‖abelInf_sk z‖ ≤ C / ‖z‖`. -/
theorem abelInf_sk_decay {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ) :
    ∃ C R : ℝ, ∀ z : ℂ, R ≤ ‖z‖ → ‖abelInf_sk D A hcard z‖ ≤ C / ‖z‖ := by
  have hex : ∀ k : Fin (A.card - 1),
      ∃ C R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → ‖burnsideExp D A hcard k z - 1‖ ≤ C / ‖z‖ :=
    fun k => burnsideExp_sub_one_isBigO_inv hsep k
  choose Ck Rk hRk_pos hbd using hex
  let C_max : ℝ := ∑ k : Fin (A.card - 1), max (Ck k) 0
  have hC_nn : 0 ≤ C_max := Finset.sum_nonneg fun k _ => le_max_right _ _
  let R_max : ℝ := max 1 (max (2 * C_max + 1) (∑ k : Fin (A.card - 1), Rk k))
  have hR_ge1 : 1 ≤ R_max := le_max_left _ _
  refine ⟨C_max / Real.pi, R_max, fun z hz => ?_⟩
  have hz_pos : 0 < ‖z‖ := lt_of_lt_of_le zero_lt_one (le_trans hR_ge1 hz)
  have hz_2C : 2 * C_max + 1 ≤ ‖z‖ := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hz
  have hz_sumR : ∑ k : Fin (A.card - 1), Rk k ≤ ‖z‖ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hz
  rw [pi_norm_le_iff_of_nonneg (div_nonneg (div_nonneg hC_nn Real.pi_pos.le) hz_pos.le)]
  intro k
  have hRk_le : Rk k ≤ ‖z‖ :=
    le_trans (Finset.single_le_sum (f := Rk) (fun i _ => (hRk_pos i).le) (Finset.mem_univ k)) hz_sumR
  have hCk_le : Ck k ≤ C_max :=
    le_trans (le_max_left _ _)
      (Finset.single_le_sum (f := fun i => max (Ck i) 0) (fun i _ => le_max_right _ _) (Finset.mem_univ k))
  have hnorm_sub : ‖burnsideExp D A hcard k z - 1‖ ≤ C_max / ‖z‖ :=
    (hbd k z hRk_le).trans (div_le_div_of_nonneg_right hCk_le hz_pos.le)
  have hhalf : ‖burnsideExp D A hcard k z - 1‖ ≤ 1 / 2 :=
    hnorm_sub.trans ((div_le_iff₀ hz_pos).mpr (by linarith))
  have hlog := complex_log_one_add_bound hhalf
  rw [add_sub_cancel] at hlog
  unfold abelInf_sk
  rw [norm_mul, norm_inv, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
  calc
    (2 * Real.pi)⁻¹ * ‖Complex.log (burnsideExp D A hcard k z)‖
        ≤ (2 * Real.pi)⁻¹ * (2 * (C_max / ‖z‖)) := by
          refine mul_le_mul_of_nonneg_left (hlog.trans (by linarith)) (by positivity)
    _ = C_max / Real.pi / ‖z‖ := by field_simp [Real.pi_pos.ne', hz_pos.ne']

/-- Exact tail-antiderivative identification for `burnsideExp` at any large real point `R`:
`burnsideExp k R = exp(2πi * nuTailAntideriv k R)`. -/
lemma burnsideExp_eq_exp_nuTailAntideriv {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    (k : Fin (A.card - 1)) {R : ℝ} (hR : ∀ j ∈ A, ‖D.center j‖ + D.radius j < R) :
    burnsideExp D A hcard k (R : ℂ) =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I * nuTailAntideriv D A hcard k (R : ℂ)) := by
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  have hR_pos : 0 < R := by
    obtain ⟨j₀, hj₀⟩ := hAne
    linarith [hR j₀ hj₀, norm_nonneg (D.center j₀), D.radius_pos j₀]
  have ht_compl : ∀ t : ℝ, R ≤ t → (t : ℂ) ∈ (D.unionSet A)ᶜ := by
    intro t ht
    simp only [DiskFamily.unionSet, DiskFamily.disk, mem_compl_iff, mem_iUnion, mem_closedBall, not_exists, not_le]
    intro j hj
    have ht_pos : 0 < t := lt_of_lt_of_le hR_pos ht
    have htri : ‖(t : ℂ)‖ - ‖D.center j‖ ≤ dist (t : ℂ) (D.center j) := by
      rw [dist_eq_norm]; linarith [norm_sub_norm_le (t : ℂ) (D.center j)]
    rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le] at htri
    linarith [hR j hj]
  have ht_ext : ∀ t : ℝ, R ≤ t → (t : ℂ) ∈ extDomainScaled D A hcard (3 / 4) := fun t ht =>
    domain_union_boundary_union_refImage_subset_extDomainScaled D A hcard (by norm_num)
      (Or.inl (Or.inl (ht_compl t ht)))
  let H : ℝ → ℂ := fun t => burnsideExp D A hcard k (t : ℂ) *
    Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * nuTailAntideriv D A hcard k (t : ℂ))
  have hH_deriv : ∀ t : ℝ, R ≤ t → HasDerivAt H 0 t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le hR_pos ht
    have hnorm_gt : ∀ j ∈ A, ‖D.center j‖ + D.radius j < ‖(t : ℂ)‖ := fun j hj => by
      rw [Complex.norm_real, Real.norm_of_nonneg ht_pos.le]; linarith [hR j hj]
    have hofR : HasDerivAt (fun s : ℝ => (s : ℂ)) (1 : ℂ) t := Complex.ofRealCLM.hasDerivAt
    have hE := (burnsideExp_hasDerivAt hsep k (ht_ext t ht)).scomp t hofR
    have htail := (nuTailAntideriv_hasDerivAt D A hcard k hnorm_gt).scomp t hofR
    have hexp := (htail.const_mul (-2 * (Real.pi : ℂ) * Complex.I)).cexp
    have hmul := hE.mul hexp
    refine hmul.congr_deriv ?_
    simp only [Function.comp_apply, smul_eq_mul, one_mul,
      poincareForm_eq_nuForm_compl hsep k (t : ℂ) (ht_compl t ht)]
    ring
  have hH_eq : ∀ T : ℝ, R ≤ T → H T = H R := by
    intro T hT
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := H) (f' := fun _ : ℝ => (0 : ℂ))
      (fun t ht => hH_deriv t (by rw [Set.uIcc_of_le hT] at ht; exact ht.1))
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    linear_combination -hftc
  have hofR_cocompact : Tendsto (fun T : ℝ => (T : ℂ)) atTop (cocompact ℂ) := by
    rw [Filter.tendsto_def]
    intro S hS
    obtain ⟨K, hK, hKS⟩ := mem_cocompact.mp hS
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
    filter_upwards [eventually_gt_atTop (max B 0)] with T hT
    apply hKS
    intro hTK
    have hle : dist (T : ℂ) 0 ≤ B := mem_closedBall.mp (hB hTK)
    rw [dist_zero_right, Complex.norm_real,
      Real.norm_of_nonneg (le_trans (le_max_right B 0) hT.le)] at hle
    linarith [le_max_left B 0]
  have hH_lim : Tendsto H atTop (𝓝 1) := by
    have h1 := (burnsideExp_tendsto_one_cocompact hsep k).comp hofR_cocompact
    have h2 : Tendsto (fun T : ℝ =>
        Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * nuTailAntideriv D A hcard k (T : ℂ)))
        atTop (𝓝 1) := by
      have h0 := ((nuTailAntideriv_tendsto_zero D A hcard k).comp hofR_cocompact).const_mul
        (-2 * (Real.pi : ℂ) * Complex.I)
      rw [mul_zero] at h0
      have hexp0 : Tendsto (fun T : ℝ =>
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * nuTailAntideriv D A hcard k (T : ℂ)))
          atTop (𝓝 (Complex.exp 0)) :=
        (Complex.continuous_exp.tendsto 0).comp h0
      rwa [Complex.exp_zero] at hexp0
    have hmul := h1.mul h2
    rw [mul_one] at hmul
    exact hmul
  have hH_const : Tendsto H atTop (𝓝 (H R)) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨R, fun T hT => (hH_eq T hT).symm⟩)
  have hHR1 : H R = 1 := tendsto_nhds_unique hH_const hH_lim
  calc
    burnsideExp D A hcard k (R : ℂ)
        = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * nuTailAntideriv D A hcard k (R : ℂ)) * H R := by
            dsimp only [H]
            rw [mul_left_comm, ← Complex.exp_add]
            have h0 : 2 * (Real.pi : ℂ) * Complex.I * nuTailAntideriv D A hcard k (R : ℂ) +
                -2 * (Real.pi : ℂ) * Complex.I * nuTailAntideriv D A hcard k (R : ℂ) = 0 := by ring
            rw [h0, Complex.exp_zero, mul_one]
    _ = Complex.exp (2 * (Real.pi : ℂ) * Complex.I * nuTailAntideriv D A hcard k (R : ℂ)) := by
            rw [hHR1, mul_one]

/-- **Exact Evaluation Vector Match mod `ℤ`**:
for every `w ∉ D.unionSet A`, every `R` with `∀ j ∈ A, ‖D.center j‖ + D.radius j < R`, and every
PL chain `γ` in `(D.unionSet A)ᶜ` from `w` to `(R : ℂ)`,
`abelInf_sk z_n k - abelInf_sk w k - abelInf_sk (σ_n w) k ≡ eVec_hm_along_path γ R k (mod ℤ)`. -/
theorem abelInf_sk_eVec_mod_int {n : ℕ} {D : DiskFamily n} {A : Finset (Fin n)}
    {hcard : 2 ≤ A.card} {ρ : ℝ} (hsep : IsSchottkySeparated D A hcard ρ)
    {w : ℂ} (hw : w ∉ D.unionSet A) {R : ℝ}
    (hR : ∀ j ∈ A, ‖D.center j‖ + D.radius j < R)
    {γ : List ℂ} (hγ : IsPLChainIn (D.unionSet A)ᶜ w (R : ℂ) γ) :
    ∀ k : Fin (A.card - 1), ∃ m : ℤ,
      (abelInf_sk D A hcard (D.center (refIdx A hcard)) k -
        abelInf_sk D A hcard w k -
        abelInf_sk D A hcard (σ_n D A hcard w) k) -
        (eVec_hm_along_path D A hcard γ R k : ℂ) = (m : ℂ) := by
  intro k
  have hw_compl : w ∈ (D.unionSet A)ᶜ := hw
  have hsub_ext : (D.unionSet A)ᶜ ⊆ extDomainScaled D A hcard (3 / 4) := fun u hu =>
    domain_union_boundary_union_refImage_subset_extDomainScaled D A hcard (by norm_num)
      (Or.inl (Or.inl hu))
  have hw_ext : w ∈ extDomainScaled D A hcard (3 / 4) := hsub_ext hw_compl
  have hσw_ext : σ_n D A hcard w ∈ extDomainScaled D A hcard (3 / 4) := by
    rw [← circleInv_ref_eq_σ_n]
    exact domain_union_boundary_union_refImage_subset_extDomainScaled D A hcard (by norm_num)
      (Or.inr ⟨w, hw_compl, rfl⟩)
  have hzn_ext : D.center (refIdx A hcard) ∈ extDomainScaled D A hcard (3 / 4) :=
    extDomain_subset_extDomainScaled D A hcard (by norm_num) (refCenter_mem_extDomain D A hcard)
  have hpl_eq : plIntegral (poincareForm D A hcard k) γ = plIntegral (nuForm D A hcard k) γ := by
    have hfun : ∀ {a b : ℂ} {δ : List ℂ}, IsPLChainIn (D.unionSet A)ᶜ a b δ →
        plIntegral (poincareForm D A hcard k) δ = plIntegral (nuForm D A hcard k) δ := by
      intro a b δ hδ
      induction hδ with
      | single _ => simp [plIntegral]
      | @cons u v _ _ hseg _ ih =>
        have hseg_eq : segIntegral (poincareForm D A hcard k) u v =
            segIntegral (nuForm D A hcard k) u v := by
          unfold segIntegral
          refine intervalIntegral.integral_congr fun s hs => ?_
          have hs' : s ∈ Set.Icc (0 : ℝ) 1 := by
            simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hs
          rw [poincareForm_eq_nuForm_compl hsep k _ (hseg s hs')]
        simp only [plIntegral, hseg_eq, ih]
    exact hfun hγ
  set J : ℂ := plIntegral (nuForm D A hcard k) γ - nuTailAntideriv D A hcard k (R : ℂ)
  have hEw : burnsideExp D A hcard k w = Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * J) := by
    have hpath := burnsideExp_ratio_plPath hsep k (isPLChainIn_mono hsub_ext hγ)
    rw [hpl_eq, burnsideExp_eq_exp_nuTailAntideriv hsep k hR] at hpath
    have hexp_ne : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * plIntegral (nuForm D A hcard k) γ) ≠ 0 :=
      Complex.exp_ne_zero _
    have h1 : Complex.exp (2 * (Real.pi : ℂ) * Complex.I * plIntegral (nuForm D A hcard k) γ) *
        burnsideExp D A hcard k w =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I * plIntegral (nuForm D A hcard k) γ) *
          Complex.exp (-2 * (Real.pi : ℂ) * Complex.I * J) := by
      rw [← hpath, ← Complex.exp_add]
      congr 1
      dsimp only [J]
      ring
    exact mul_left_cancel₀ hexp_ne h1
  have hsch := burnsideExp_schwarz hsep k (lam := 8 / 7) (by norm_num) le_rfl
    (compl_unionSet_subset_scaledDomain D A (by norm_num) hw_compl)
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero
  have hexp_eq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      ((abelInf_sk D A hcard (D.center (refIdx A hcard)) k -
          abelInf_sk D A hcard w k -
          abelInf_sk D A hcard (σ_n D A hcard w) k) -
        (eVec_hm_along_path D A hcard γ R k : ℂ))) = 1 := by
    rw [mul_sub, Complex.exp_sub, mul_sub, Complex.exp_sub, mul_sub, Complex.exp_sub,
      abelInf_sk_exp hsep k hzn_ext, abelInf_sk_exp hsep k hw_ext, abelInf_sk_exp hsep k hσw_ext,
      ← hsch]
    have hσne := burnsideExp_ne_zero hsep k hσw_ext
    have hwne := burnsideExp_ne_zero hsep k hw_ext
    have hquot : burnsideExp D A hcard k (σ_n D A hcard w) *
        starRingEnd ℂ (burnsideExp D A hcard k w) / burnsideExp D A hcard k w /
        burnsideExp D A hcard k (σ_n D A hcard w) =
        starRingEnd ℂ (burnsideExp D A hcard k w) / burnsideExp D A hcard k w := by
      field_simp [hσne, hwne]
    rw [hquot, hEw, ← Complex.exp_conj, ← Complex.exp_sub]
    have hdiff : starRingEnd ℂ (-2 * (Real.pi : ℂ) * Complex.I * J) -
        (-2 * (Real.pi : ℂ) * Complex.I * J) =
        2 * (Real.pi : ℂ) * Complex.I * (eVec_hm_along_path D A hcard γ R k : ℂ) := by
      unfold eVec_hm_along_path
      change starRingEnd ℂ (-2 * (Real.pi : ℂ) * Complex.I * J) -
          (-2 * (Real.pi : ℂ) * Complex.I * J) =
        2 * (Real.pi : ℂ) * Complex.I * ((2 * J.re : ℝ) : ℂ)
      apply Complex.ext
      · simp [Complex.mul_re, Complex.mul_im]
      · simp [Complex.mul_re, Complex.mul_im]; ring
    rw [hdiff, div_self (Complex.exp_ne_zero _)]
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp_eq
  refine ⟨m, ?_⟩
  have hm' : 2 * (Real.pi : ℂ) * Complex.I *
      ((abelInf_sk D A hcard (D.center (refIdx A hcard)) k -
          abelInf_sk D A hcard w k -
          abelInf_sk D A hcard (σ_n D A hcard w) k) -
        (eVec_hm_along_path D A hcard γ R k : ℂ)) =
      2 * (Real.pi : ℂ) * Complex.I * (m : ℂ) := by
    linear_combination hm
  exact mul_left_cancel₀ h2pi hm'

end

end AnalyticCapacitySubadditivity.Schottky
