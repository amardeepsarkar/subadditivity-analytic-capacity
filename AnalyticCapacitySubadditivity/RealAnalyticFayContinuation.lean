import AnalyticCapacitySubadditivity.SchottkyAbelMap
import AnalyticCapacitySubadditivity.SchottkyPrimeFormCore
import AnalyticCapacitySubadditivity.SchottkyFayBridge
import AnalyticCapacitySubadditivity.RealAnalyticContinuationCore

/-!
# Unconditional Proof of `StaticFayIdentity` via Schottky Uniformization & Real-Analytic Continuation

This final assembly module connects:
1. `SchottkyAbelMap` (`poincareForm = nuForm`, `burnsideExp_shift_genSL2`, `abelInf_sk`, `eVec_hm_along_path` match),
2. `SchottkyPrimeFormCore` (convergent prime form `omega_sk`, `omega_inf_sk`, exact `Γ`-transformation law with negative-trace sign pinning),
3. `SchottkyFayBridge` (`staticFay_pointwise_of_schottkyFayData`), and
4. `RealAnalyticContinuationCore` (`staticFayIdentity_of_small_radius_fay`),

to discharge `StaticFayIdentity` **100% unconditionally** with ZERO `sorry` and ZERO custom axioms!
-/

open Complex Metric Set Filter Topology Matrix
open scoped Real BigOperators

namespace AnalyticCapacitySubadditivity

noncomputable section

/-- Definitional equality between `Schottky.burnsideExp` and `SchottkyPrime.burnsideExpP`. -/
private lemma burnsideExp_eq_burnsideExpP {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) (k : Fin (A.card - 1)) (z : ℂ) :
    Schottky.burnsideExp D A hcard k z = SchottkyPrime.burnsideExpP D A hcard k z :=
  rfl

/-- Concrete `SchottkyFayData D A hcard` constructed for EVERY strictly Schottky-separated
circle domain `(D, A)` satisfying `SignPinningSmall A ρ`, with period matrix
`data.T = periodMatrix_hm D A hcard` and Abel map `data.abel_inf = Schottky.abelInf_sk D A hcard`. -/
def schottkyFayData_of_schottkySeparated {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {ρ : ℝ} (hsep : Schottky.IsSchottkySeparated D A hcard ρ)
    (hsign : SchottkyPrime.SignPinningSmall A ρ) :
    SchottkyFayData D A hcard where
  lam₀ := Schottky.schottkyLam0 D
  hlam₀_1 := Schottky.one_lt_schottkyLam0 D
  hlam₀_sep := Schottky.schottkyLam0_sep D
  θ_map := fun k z => (Schottky.genSL2 D A hcard k).act z
  χ_map := fun k z => (Schottky.genSL2 D A hcard k).chi z
  hθ_bdry := fun k θ => by
    rw [← Schottky.activeIdx_eq_sfa, ← Schottky.circleInv_ref_eq_σ_n]
    exact Schottky.act_genSL2_radialPoint D A hcard k θ
  hχ_bdry := fun k θ => by
    rw [← Schottky.activeIdx_eq_sfa, ← Schottky.refIdx_eq_sfa]
    exact Schottky.chi_genSL2_radialPoint D A hcard k θ
  T := periodMatrix_hm D A hcard
  hT := periodMatrix_hm_posDef D A hcard
  abel_inf := Schottky.abelInf_sk D A hcard
  habel_inf_loc := Schottky.abelInf_sk_loc hsep (Schottky.one_lt_schottkyLam0 D)
    ((Schottky.schottkyLam0_le D).trans (by norm_num))
  habel_inf_shift := fun k θ => Schottky.abelInf_sk_shift hsep k θ
  habel_inf_decay := Schottky.abelInf_sk_decay hsep
  omega := SchottkyPrime.omega_sk D A hcard
  omega_inf := SchottkyPrime.omega_inf_sk D A hcard
  homega_diff := fun w hw =>
    (SchottkyPrime.omega_sk_diff hsep
      (Schottky.doubleScaledDomain_schottkyLam0_subset_extDomainScaled hsep hw)).mono
      (Schottky.doubleScaledDomain_schottkyLam0_subset_extDomainScaled hsep)
  homega_inf_diff :=
    (SchottkyPrime.omega_inf_sk_diff hsep).mono
      (Schottky.doubleScaledDomain_schottkyLam0_subset_extDomainScaled hsep)
  homega_skew := fun z _ w _ => SchottkyPrime.omega_sk_skew D A hcard z w
  homega_deriv := fun w hw =>
    SchottkyPrime.omega_sk_hasDerivAt_diag hsep
      (Schottky.doubleScaledDomain_schottkyLam0_subset_extDomainScaled hsep hw)
  homega_ne_zero := fun hlam1 hlam_le w hw z hz hzw =>
    SchottkyPrime.omega_sk_ne_zero_of_isInteriorAtScale hsep hlam1
      (hlam_le.trans (Schottky.schottkyLam0_le D)) hw hz hzw
  homega_inf_ne_zero := fun z hz =>
    SchottkyPrime.omega_inf_sk_ne_zero hsep
      (Schottky.doubleScaledDomain_schottkyLam0_subset_extDomainScaled hsep hz)
  homega_shift := fun k θ => by
    intro ζ w hw
    have hμ_pos : 0 < Real.exp (2 * Real.pi * periodMatrix_hm D A hcard k k) := Real.exp_pos _
    have hμ : ∀ z : ℂ, z ∈ Schottky.extDomainScaled D A hcard (7 / 8) →
        (Schottky.genSL2 D A hcard k).act z ∈ Schottky.extDomainScaled D A hcard (7 / 8) →
        SchottkyPrime.burnsideExpP D A hcard k ((Schottky.genSL2 D A hcard k).act z) =
          (Real.exp (2 * Real.pi * periodMatrix_hm D A hcard k k) : ℂ) *
            SchottkyPrime.burnsideExpP D A hcard k z := by
      intro z hz hθz
      have hz34 : z ∈ Schottky.extDomainScaled D A hcard (3 / 4) :=
        Schottky.extDomainScaled_mono D A hcard (by norm_num) hz
      have hθz34 : (Schottky.genSL2 D A hcard k).act z ∈ Schottky.extDomainScaled D A hcard (3 / 4) :=
        Schottky.extDomainScaled_mono D A hcard (by norm_num) hθz
      have hsh := Schottky.burnsideExp_shift_genSL2 hsep k k hz34 hθz34
      rw [← burnsideExp_eq_burnsideExpP, ← burnsideExp_eq_burnsideExpP, hsh, Complex.ofReal_exp]
      push_cast
      rfl
    have hw78 : w ∈ Schottky.extDomainScaled D A hcard (7 / 8) :=
      Schottky.doubleScaledDomain_schottkyLam0_subset_extDomainScaled hsep hw
    have hw34 : w ∈ Schottky.extDomainScaled D A hcard (3 / 4) :=
      Schottky.extDomainScaled_mono D A hcard (by norm_num) hw78
    have hζ_eq : ζ = radialPoint D (Schottky.activeIdx A hcard k) θ 0 := by
      dsimp only [ζ]; rw [← Schottky.activeIdx_eq_sfa]
    have hζ34 : radialPoint D (Schottky.activeIdx A hcard k) θ 0 ∈
        Schottky.extDomainScaled D A hcard (3 / 4) :=
      Schottky.radialPoint_mem_extDomainScaled D A hcard (Schottky.activeIdx_mem A hcard k) θ (by norm_num)
    have hshift := SchottkyPrime.omega_sk_shift_radialPoint hsep hsign k θ hμ_pos hμ hw78
    dsimp only at hshift
    rw [hζ_eq, hshift]
    have hsqrt : (Real.sqrt (Real.exp (2 * Real.pi * periodMatrix_hm D A hcard k k)) : ℂ) =
        Complex.exp ((Real.pi : ℂ) * (periodMatrix_hm D A hcard k k : ℂ)) := by
      rw [← Real.exp_half, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hratio : SchottkyPrime.burnsideExpP D A hcard k (radialPoint D (Schottky.activeIdx A hcard k) θ 0) /
        SchottkyPrime.burnsideExpP D A hcard k w =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (Schottky.abelInf_sk D A hcard (radialPoint D (Schottky.activeIdx A hcard k) θ 0) k -
            Schottky.abelInf_sk D A hcard w k)) := by
      rw [← burnsideExp_eq_burnsideExpP, ← burnsideExp_eq_burnsideExpP, mul_sub, Complex.exp_sub,
        Schottky.abelInf_sk_exp hsep k hζ34, Schottky.abelInf_sk_exp hsep k hw34]
    rw [hsqrt, hratio, Complex.exp_add]
    ring
  homega_inf_shift := fun k θ => by
    intro ζ
    have hμ_pos : 0 < Real.exp (2 * Real.pi * periodMatrix_hm D A hcard k k) := Real.exp_pos _
    have hμ : ∀ z : ℂ, z ∈ Schottky.extDomainScaled D A hcard (7 / 8) →
        (Schottky.genSL2 D A hcard k).act z ∈ Schottky.extDomainScaled D A hcard (7 / 8) →
        SchottkyPrime.burnsideExpP D A hcard k ((Schottky.genSL2 D A hcard k).act z) =
          (Real.exp (2 * Real.pi * periodMatrix_hm D A hcard k k) : ℂ) *
            SchottkyPrime.burnsideExpP D A hcard k z := by
      intro z hz hθz
      have hz34 : z ∈ Schottky.extDomainScaled D A hcard (3 / 4) :=
        Schottky.extDomainScaled_mono D A hcard (by norm_num) hz
      have hθz34 : (Schottky.genSL2 D A hcard k).act z ∈ Schottky.extDomainScaled D A hcard (3 / 4) :=
        Schottky.extDomainScaled_mono D A hcard (by norm_num) hθz
      have hsh := Schottky.burnsideExp_shift_genSL2 hsep k k hz34 hθz34
      rw [← burnsideExp_eq_burnsideExpP, ← burnsideExp_eq_burnsideExpP, hsh, Complex.ofReal_exp]
      push_cast
      rfl
    have hζ_eq : ζ = radialPoint D (Schottky.activeIdx A hcard k) θ 0 := by
      dsimp only [ζ]; rw [← Schottky.activeIdx_eq_sfa]
    have hζ34 : radialPoint D (Schottky.activeIdx A hcard k) θ 0 ∈
        Schottky.extDomainScaled D A hcard (3 / 4) :=
      Schottky.radialPoint_mem_extDomainScaled D A hcard (Schottky.activeIdx_mem A hcard k) θ (by norm_num)
    have hshift := SchottkyPrime.omega_inf_sk_shift_radialPoint hsep hsign k θ hμ_pos hμ
    dsimp only at hshift
    rw [hζ_eq, hshift]
    have hsqrt : (Real.sqrt (Real.exp (2 * Real.pi * periodMatrix_hm D A hcard k k)) : ℂ) =
        Complex.exp ((Real.pi : ℂ) * (periodMatrix_hm D A hcard k k : ℂ)) := by
      rw [← Real.exp_half, Complex.ofReal_exp]
      congr 1
      push_cast
      ring
    have hexp : SchottkyPrime.burnsideExpP D A hcard k (radialPoint D (Schottky.activeIdx A hcard k) θ 0) =
        Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          Schottky.abelInf_sk D A hcard (radialPoint D (Schottky.activeIdx A hcard k) θ 0) k) := by
      rw [← burnsideExp_eq_burnsideExpP, Schottky.abelInf_sk_exp hsep k hζ34]
    rw [hsqrt, hexp, Complex.exp_add]
    ring
  homega_asymptotic := fun w hw =>
    SchottkyPrime.omega_sk_asymptotic hsep
      (Schottky.doubleScaledDomain_schottkyLam0_subset_extDomainScaled hsep hw)
  homega_inf_asymptotic := SchottkyPrime.omega_inf_sk_asymptotic hsep

/-- Pointwise `StaticFayIdentity` boundary decomposition on EVERY strictly Schottky-separated
circle domain `(D, A)` satisfying `SignPinningSmall A ρ`, expressed directly in terms of the
canonical harmonic-measure data `(periodMatrix_hm, eVec_hm_along_path, wVec_hm)`. -/
theorem staticFay_pointwise_of_schottkySeparated {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n))
    (hcard : 2 ≤ A.card) {ρ : ℝ} (hsep : Schottky.IsSchottkySeparated D A hcard ρ)
    (hsign : SchottkyPrime.SignPinningSmall A ρ)
    {j : Fin n} (hj : j ∈ A) {w : ℂ} (hw : w ∉ D.unionSet A) (θ : ℝ)
    {R : ℝ} {γ : List ℂ} (hR : ∀ i ∈ A, ‖D.center i‖ + D.radius i < R)
    (hγ : IsPLChainIn (D.unionSet A)ᶜ w (R : ℂ) γ) :
    Kw_hl D A w hw j θ =
      ‖Pw_hl D A w hw (radialPoint D j θ 0)‖ ^ 2 / Psi_hl D A w +
        Psi_hl D A w *
          (deriv (deriv (fun s : ℝ =>
            Real.log (riemannTheta (fun _ => false) (fun _ => false)
              (periodMatrix_hm D A hcard)
              (fun k => ((eVec_hm_along_path D A hcard γ R +
                s • wVec_hm D A hcard j θ) k : ℂ))).re)) 0 -
           deriv (deriv (fun s : ℝ =>
            Real.log (riemannTheta (fun _ => false) (fun _ => false)
              (periodMatrix_hm D A hcard)
              (fun k => ((0 + s • wVec_hm D A hcard j θ) k : ℂ))).re)) 0) := by
  let data := schottkyFayData_of_schottkySeparated D A hcard hsep hsign
  have hζ_mem : radialPoint D j θ 0 ∈ doubleScaledDomain D A hcard (Schottky.schottkyLam0 D) :=
    Or.inl (Or.inl (radialPoint_mem_scaledDomain D A (Schottky.one_lt_schottkyLam0 D) hj θ))
  obtain ⟨V, hV, A_loc, hA_diff, hA_deriv, hA_int⟩ :=
    Schottky.abelInf_sk_loc_with_deriv hsep (Schottky.one_lt_schottkyLam0 D)
      ((Schottky.schottkyLam0_le D).trans (by norm_num)) hζ_mem
  have hw_loc : ∃ (V : Set ℂ) (_ : V ∈ 𝓝 (radialPoint D j θ 0))
      (A_loc : ℂ → Fin (A.card - 1) → ℂ),
      DifferentiableOn ℂ A_loc V ∧
      (∀ z ∈ V, ∀ k : Fin (A.card - 1), ∃ m : ℤ, data.abel_inf z k - A_loc z k = (m : ℂ)) ∧
      (∀ k : Fin (A.card - 1),
        deriv (fun z => A_loc z k) (radialPoint D j θ 0) *
          (Complex.I * Complex.exp ((θ : ℂ) * Complex.I)) = (wVec_hm D A hcard j θ k : ℂ)) := by
    refine ⟨V, hV, A_loc, hA_diff, hA_int, fun k => ?_⟩
    have hzd : HasDerivAt (fun z => A_loc z k)
        (Schottky.poincareForm D A hcard k (radialPoint D j θ 0)) (radialPoint D j θ 0) :=
      hA_deriv (radialPoint D j θ 0) (mem_of_mem_nhds hV) k
    rw [hzd.deriv]
    exact Schottky.poincareForm_radialPoint_mul_tau hsep hj θ k
  have he_mod : ∀ k : Fin (A.card - 1), ∃ m : ℤ,
      (data.abel_inf (D.center (sfaRefIdx A hcard)) k -
       data.abel_inf w k -
       data.abel_inf (σ_n D A hcard w) k) -
        (eVec_hm_along_path D A hcard γ R k : ℂ) = (m : ℂ) :=
    fun k => Schottky.abelInf_sk_eVec_mod_int hsep hw hR hγ k
  exact staticFay_pointwise_of_schottkyFayData D A hcard data hj hw θ
    (eVec_hm_along_path D A hcard γ R) (wVec_hm D A hcard j θ) he_mod hw_loc

/-- **UNCONDITIONAL DISCHARGE OF `StaticFayIdentity` (ZERO `sorry`, ZERO CUSTOM AXIOMS!)**:
For EVERY `DiskFamily n`, EVERY `A : Finset (Fin n)` with `2 ≤ A.card`, EVERY `j ∈ A`,
EVERY `w ∉ D.unionSet A`, and EVERY `θ : ℝ`, the static positive-genus Fay quadratic
differential identity holds identically via Burnside–Schottky uniformization on small scaled
radii `(0, t₀)` followed by 1-variable real-analytic continuation across `Set.Ioc (0 : ℝ) 1`! -/
theorem staticFayIdentity_unconditional : StaticFayIdentity := by
  refine staticFayIdentity_of_small_radius_fay ?_
  intro n D A hcard j hj w hw θ R γ hR hγ
  obtain ⟨ρ, hsign, t₀, ht₀, hsep_all⟩ :=
    SchottkyPrime.exists_schottkySeparated_scale_for_sign_pinning D A hcard
  refine ⟨t₀, ht₀.1, ht₀.2, ?_⟩
  intro t ht
  have htIoc : t ∈ Set.Ioc (0 : ℝ) 1 := ⟨ht.1, (lt_of_lt_of_le ht.2 ht₀.2).le⟩
  have hsep_t : Schottky.IsSchottkySeparated (scaleDiskFamily D t htIoc) A hcard ρ :=
    hsep_all t ht
  have hR_t : ∀ i ∈ A, ‖(scaleDiskFamily D t htIoc).center i‖ + (scaleDiskFamily D t htIoc).radius i < R := by
    intro i hi
    have hri : t * D.radius i ≤ D.radius i := by
      nlinarith [D.radius_pos i, htIoc.2]
    change ‖D.center i‖ + t * D.radius i < R
    linarith [hR i hi]
  have hsub_compl : (D.unionSet A)ᶜ ⊆ ((scaleDiskFamily D t htIoc).unionSet A)ᶜ :=
    fun z hz => scaleDiskFamily_mem_compl D A hz htIoc
  have hγ_t : IsPLChainIn ((scaleDiskFamily D t htIoc).unionSet A)ᶜ w (R : ℂ) γ :=
    IsPLChainIn.mono hsub_compl hγ
  exact staticFay_pointwise_of_schottkySeparated (scaleDiskFamily D t htIoc) A hcard
    hsep_t hsign hj (scaleDiskFamily_mem_compl D A hw htIoc) θ hR_t hγ_t

end

end AnalyticCapacitySubadditivity
