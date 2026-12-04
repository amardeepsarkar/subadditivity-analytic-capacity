import AnalyticCapacitySubadditivity.Defs
import AnalyticCapacitySubadditivity.NucleationLimit
import AnalyticCapacitySubadditivity.LatticeGaussianRSD
import AnalyticCapacitySubadditivity.ThetaCharacteristics
import AnalyticCapacitySubadditivity.PoissonSummationMultiDim
import AnalyticCapacitySubadditivity.SchurAndWronskian
import AnalyticCapacitySubadditivity.DiskOperator
import AnalyticCapacitySubadditivity.OuterContinuity
import AnalyticCapacitySubadditivity.TwoDiskUnconditional
import AnalyticCapacitySubadditivity.HilbertHardyLaurent
import AnalyticCapacitySubadditivity.ClassicalInterface
import AnalyticCapacitySubadditivity.MonotonicityAndTelescoping
import AnalyticCapacitySubadditivity.HilbertHadamardBridge
import AnalyticCapacitySubadditivity.CompactExtensions
import AnalyticCapacitySubadditivity.BoundaryHopfWinding
import AnalyticCapacitySubadditivity.YounsiRansfordReduction
import AnalyticCapacitySubadditivity.SchifferHadamardCircle
import AnalyticCapacitySubadditivity.GarabedianNonvanishing
import AnalyticCapacitySubadditivity.SchottkyHarmonicAndFay
import AnalyticCapacitySubadditivity.RealAnalyticFayContinuation

/-!
# Main Theorem Assembly: Constant-One Subadditivity of Analytic Capacity

This top-level module integrates all 19 submodules of `AnalyticCapacitySubadditivity`:

1. **100% Unconditional Mathlib4 Engines (zero `sorry`, zero custom axioms):**
   - `Defs`: analytic capacity `γ(K)`, Cauchy residue at `∞`, `γ(∅) = 0`, `γ(D(z₀, r)) = r`, monotonicity.
   - `NucleationLimit`: Lemma 6.2(2) `lim_{ε→0⁺} γ(X ∪ D(z₀, ε)) = γ(X)` for ALL compact `X ⊆ ℂ`, `z₀ ∉ X`.
   - `OuterContinuity`: Montel's normal-family theorem, existence of an extremal Ahlfors function for every
     compact `K ⊆ ℂ`, and outer continuity `γ(K_m) ↘ γ(⋂_m K_m)`.
   - `CompactExtensions`: affine covariance `γ(a•K + b) = |a| γ(K)`, `γ(S) = 0` for finite `S`,
     topological polynomial-hull invariance `γ(filledHull K) = γ(K)`, outer-boundary invariance
     `γ(frontier (filledHull K)) = γ(K)`, finite subadditivity induction, and outer-limit passage.
   - `YounsiRansfordReduction`: **100% unconditional proof of `YounsiRansfordTheorem71`**
     (`younsiRansfordTheorem71_unconditional`) via `ContDiffBump` smooth cutoffs, polar-coordinate
     Cauchy–Pompeiu representation, square-grid equal-radius disjoint-disk approximation, and outer continuity.
   - `LatticeGaussianRSD`: arbitrary-dimension Regev–Stephens-Davidowitz (2017) lattice Gaussian
     inequality and covariance dominance `Cov_{μ_u}(n) ⪰ Cov_{μ_0}(n)`.
   - `ThetaCharacteristics`: Riemann theta `θ[δ](u | iT)`, reality, quasi-periodicity, and IVT
     elimination forcing `δ = [0; 0]`.
   - `PoissonSummationMultiDim`: arbitrary-dimension Gaussian Poisson summation
     `Θ(x | iT) = (det T)^{-1/2} ρ_{T⁻¹}(x)` directly bridging `ThetaCharacteristics` to `LatticeGaussianRSD`.
   - `SchurAndWronskian`: `det U = Ψ_Ω`, `3×3` Schur complement, boundary reality `P_w τ ∈ ℝ`,
     curvature cancellation, odd-function `ε²`-extraction, exact `n = 1` unit-disk verification,
     and Lemma 6.1 pointwise boundary identities.
   - `DiskOperator`: 3-line self-contained radius-derivative formula, binomial HS bound
     `∑ choose(k+l-1, l)^2 b^{2l} ≤ (1 - b)^{-2k}`, and exact Hardy–Laurent entry radius derivatives.
   - `TwoDiskUnconditional`: unconditional multi-hole Cauchy theorem, multi-disk perimeter subadditivity,
     strict quantitative two-disk subadditivity `γ(D₁ ∪ D₂) < r₁ + r₂`, and the elementary §7.1 weighted
     exponential Hardy inequality + Parseval proof (`∂γ/∂d > 0`, `∂γ/∂r_j < 1`).
   - `HilbertHardyLaurent`: concrete infinite-dimensional Hilbert-space operator `K_op`, coercive inverse
     `B_equiv` of `I + K† K`, concrete `H_hl`, `q_hl`, `Psi_hl`, `gamma_hl`, `D_λ`-scaling holomorphicity
     across `∂E_A`, Garabedian boundary adjointness & `Psi_hl_boundary_zero`, Lemma 6.2(1)
     (`Psi_hl_tendsto_zero`), and Garabedian upper bound `analyticCapacity (D.unionSet A) ≤ gamma_hl D A`.
   - `HilbertHadamardBridge`: set-invariance (`PsiCircle`, `gammaCircle`), unconditional boundary
     normal differentiability & integrability, unconditional infinite-dimensional Parseval +
     Feynman–Hellmann radius-derivative proof of Lemma 6.1 for `gammaCircle` (`hasDerivAt_gammaCircle_radius`).
   - `BoundaryHopfWinding`: exterior-disk boundary Hopf lemma, strict negative integer winding numbers,
     positive-real winding vanishing, exact circle squared-difference identity, finite analytic zero
     factorization, multi-hole Cauchy log-derivative sum, and boundary zero order dominance.
   - `GarabedianNonvanishing`: **100% unconditional proof of Garabedian (1949) nonvanishing**
     (`q_hl_ne_zero_unconditional`) via scaling homotopy on `Ioc 0 1`, immediately yielding
     **unconditional** `Psi_hl_pos_unconditional` (`Ψ > 0`), `analyticCapacity_eq_gamma_hl_unconditional`
     (`γ(E_A) = gamma_hl D A`), `ahlfors_function_circle_unconditional`, and
     `hasDerivAt_analyticCapacity_circle_unconditional` (Lemma 6.1 for `analyticCapacity`).
   - `SchifferHadamardCircle`: concrete Szegő & Garabedian kernels `S_hl`, `L_hl`, `Fw_hl`, `Gw_hl`,
     `Pw_hl`, `Kw_hl`, symmetry/skew-symmetry, `D_λ`-holomorphicity, exact boundary adjointness, and
     **100% unconditional Proposition 4.1 (Schiffer–Hadamard radial variation formula for `PsiCircle`)**
     (`hasDerivAt_PsiCircle_radius_mem`, `hasDerivAt_PsiCircle_radius_unconditional`) via Feynman–Hellmann
     and Parseval.
   - `SchottkyHarmonicAndFay`: **100% unconditional** Genus-0 (`|A| = 1`) kernel positivity
     `Kw_hl_nonneg_of_card_eq_one`, Genus-1 (`n = 2`) concrete harmonic measure `ω₁`, positive-definite
     capacitance & period matrices `P ≻ 0`, `T = (π P)⁻¹ ≻ 0`, `n ≤ 2` strong submodularity
     (`strong_submodularity_le_two_disks`), strictly minimal static Fay interface `StaticFayIdentity`
     (positive genus `2 ≤ A.card` ONLY), and its derivation `staticFayIdentity_of_schottkyDeterminant`
     from `SchottkyFayDeterminantData` + `SchurAndWronskian` + `ThetaCharacteristics`.

2. **End-to-End Main Theorems:**
   - `mkDiskSzegoHadamardData_of_staticFay`: constructs the entire 10-field `DiskSzegoHadamardData`
     from ONLY the single static positive-genus identity `StaticFayIdentity`!
   - `strong_submodularity_disks_from_static_fay`:
     `γ(E_{A ∪ B}) + γ(E_{A ∩ B}) ≤ γ(E_A) + γ(E_B)` for arbitrary finite families of pairwise
     disjoint closed disks, parameterized ONLY over `StaticFayIdentity`.
   - `constant_one_subadditivity_from_static_fay`:
     `γ(E ∪ F) ≤ γ(E) + γ(F)` for **ALL** compact sets `E, F ⊆ ℂ`, parameterized ONLY over the single
     static positive-genus identity `StaticFayIdentity` (with `q_hl ≠ 0`, `Ψ > 0`, Lemma 6.1,
     Proposition 4.1, Genus-0 positivity, and Younsi–Ransford Theorem 7.1 ALL discharged unconditionally!).
   - `constant_one_subadditivity_from_schottky_det`:
     same global theorem directly from `SchottkyFayDeterminantData`.
   - `constant_one_subadditivity_finset_from_static_fay`:
     finite-union constant-one subadditivity `γ(⋃_{i ∈ s} K_i) ≤ ∑_{i ∈ s} γ(K_i)` for arbitrary
     finite collections of compact sets in `ℂ`.
-/

open Complex Metric Set Filter Topology
open scoped Real

namespace AnalyticCapacitySubadditivity

/-- **Integrated All-Genus Boundary Kernel Positivity (`K_w(ζ) ≥ 0`, Theorem 5.1).**
Directly couples `SchurAndWronskian` with `PoissonSummationMultiDim` + `LatticeGaussianRSD`. -/
theorem all_genus_boundary_kernel_nonneg
    {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    (e_vec w_vec : Fin g → ℝ)
    {τ q H q' H' Fw Gw Fw' Gw' : ℂ} {κ Ψ : ℝ}
    (hτ : ‖τ‖ = 1) (hΨ : 0 < Ψ)
    (hq : starRingEnd ℂ q = -Complex.I * H * τ)
    (hH : starRingEnd ℂ H = -Complex.I * q * τ)
    (hF : starRingEnd ℂ Fw = Complex.I * Gw * τ)
    (hG : starRingEnd ℂ Gw = Complex.I * Fw * τ)
    (hq' : starRingEnd ℂ (q' * τ) = -Complex.I * H' * τ ^ 2 + (κ : ℂ) * H * τ)
    (hF' : starRingEnd ℂ (Fw' * τ) = Complex.I * Gw' * τ ^ 2 - (κ : ℂ) * Gw * τ)
    (hQw_eq :
      let Pw := q * Fw + H * Gw
      let Qw := -((q * Fw' - q' * Fw) + (H * Gw' - H' * Gw)) - Pw ^ 2 / (Ψ : ℂ)
      Qw * τ ^ 2 = ((Ψ * (deriv (deriv (fun t : ℝ => Real.log (latticeGaussian A (e_vec + t • w_vec)))) 0 -
                          deriv (deriv (fun t : ℝ => Real.log (latticeGaussian A (0 + t • w_vec)))) 0) : ℝ) : ℂ)) :
    let Pw := q * Fw + H * Gw
    let Kw := -2 * ((q * Fw' - q' * Fw) * τ ^ 2).re
    let ΔHess := deriv (deriv (fun t : ℝ => Real.log (latticeGaussian A (e_vec + t • w_vec)))) 0 -
                 deriv (deriv (fun t : ℝ => Real.log (latticeGaussian A (0 + t • w_vec)))) 0
    Kw = ‖Pw‖ ^ 2 / Ψ + Ψ * ΔHess ∧ 0 ≤ Kw := by
  dsimp only
  set Pw : ℂ := q * Fw + H * Gw
  set Kw : ℝ := -2 * ((q * Fw' - q' * Fw) * τ ^ 2).re
  set ΔHess : ℝ := deriv (deriv (fun t : ℝ => Real.log (latticeGaussian A (e_vec + t • w_vec)))) 0 -
                   deriv (deriv (fun t : ℝ => Real.log (latticeGaussian A (0 + t • w_vec)))) 0
  have hPw_im : (Pw * τ).im = 0 := boundary_Pw_tau_im_eq_zero hτ hH hq hF hG
  have hcurv := boundary_curvature_cancellation hτ hq hF hq' hF'
  have hΔ_nonneg : 0 ≤ ΔHess :=
    sub_nonneg.mpr (hessian_log_latticeGaussian_ge_zero hA e_vec w_vec)
  have hPw_sq : Pw ^ 2 * τ ^ 2 = ((‖Pw‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : Pw ^ 2 * τ ^ 2 = (Pw * τ) ^ 2 := by ring
    rw [h1]
    have hre : Pw * τ = ((Pw * τ).re : ℂ) := by
      apply Complex.ext <;> simp [hPw_im]
    have hnorm : ‖Pw * τ‖ = ‖Pw‖ := by rw [norm_mul, hτ, mul_one]
    have hsq_re : ((Pw * τ).re) ^ 2 = ‖Pw‖ ^ 2 := by
      rw [← hnorm, Complex.norm_eq_sqrt_sq_add_sq]
      rw [hPw_im]
      simp [Real.sq_sqrt (sq_nonneg _)]
    rw [hre, ← Complex.ofReal_pow, hsq_re]
  have hKw_C : (Kw : ℂ) = ((‖Pw‖ ^ 2 / Ψ + Ψ * ΔHess : ℝ) : ℂ) := by
    have hsub_eq : -((q * Fw' - q' * Fw) + (H * Gw' - H' * Gw)) * τ ^ 2 =
        Pw ^ 2 * τ ^ 2 / (Ψ : ℂ) + ((Ψ * ΔHess : ℝ) : ℂ) := by
      have h1 : (-((q * Fw' - q' * Fw) + (H * Gw' - H' * Gw)) - Pw ^ 2 / (Ψ : ℂ)) * τ ^ 2 =
          ((Ψ * ΔHess : ℝ) : ℂ) := hQw_eq
      linear_combination h1
    have hKw_cast : (Kw : ℂ) = (-2 * (((q * Fw' - q' * Fw) * τ ^ 2).re : ℂ)) := by
      simp [Kw]
    rw [hKw_cast, hcurv.2, hsub_eq, hPw_sq]
    push_cast
    rfl
  have hKw_eq : Kw = ‖Pw‖ ^ 2 / Ψ + Ψ * ΔHess := Complex.ofReal_injective hKw_C
  refine ⟨hKw_eq, ?_⟩
  rw [hKw_eq]
  have h1 : 0 ≤ ‖Pw‖ ^ 2 / Ψ := div_nonneg (sq_nonneg _) hΨ.le
  have h2 : 0 ≤ Ψ * ΔHess := mul_nonneg hΨ.le hΔ_nonneg
  linarith

/-! ### Full Construction of `DiskSzegoHadamardData` from ONLY `StaticFayIdentity` -/

/-- **Complete construction of `DiskSzegoHadamardData` from the SINGLE purely static positive-genus
identity `StaticFayIdentity`**, combining:
- Unconditional `GarabedianNonvanishing.q_hl_ne_zero_unconditional` & `Psi_hl_pos_unconditional`,
- Unconditional `GarabedianNonvanishing.hasDerivAt_analyticCapacity_circle_unconditional` (Lemma 6.1),
- Unconditional `SchifferHadamardCircle.hasDerivAt_PsiCircle_radius_unconditional` (Proposition 4.1),
- Unconditional `SchottkyHarmonicAndFay.Kw_hl_nonneg_of_card_eq_one` (Genus 0),
- `StaticFayIdentity` + `PoissonSummationMultiDim` + `LatticeGaussianRSD` (Positive Genus `g ≥ 1`). -/
noncomputable def mkDiskSzegoHadamardData_of_staticFay
    (hFay : StaticFayIdentity) : DiskSzegoHadamardData where
  Psi := PsiCircle
  Psi_empty := PsiCircle_empty
  Psi_single_disk := fun _ _ hr _ hw => PsiCircle_single_disk hr hw
  Psi_boundary_zero := fun D A _ hj θ => PsiCircle_boundary_zero D A hj θ
  Psi_hasDerivAt_radius_nonpos := fun D A i hi R hR hsep w hw =>
    hasDerivAt_PsiCircle_radius_nonpos_of_staticFay hFay
      (fun D' A' _ hz => Psi_hl_pos_unconditional D' A' hz)
      D A i hi R hR hsep w hw
  Psi_tendsto_zero := fun D _ _ hi _ hw hwi => PsiCircle_tendsto_zero D hi hw hwi
  Psi_normalDeriv := fun D A j hj => Psi_hl_normalDeriv D A j hj
  Psi_hasDerivWithinAt_normal := fun D A _ hj θ => PsiCircle_hasDerivWithinAt_normal D A hj θ
  Psi_normalDeriv_integrable := fun D A _ hj => Psi_hl_normalDeriv_integrable D A hj
  hadamard_capacity_deriv := fun D A j hj =>
    hasDerivAt_analyticCapacity_circle_unconditional D A j hj

/-! ### Headline Main Theorems (Single Static Positive-Genus Fay Hypothesis ONLY!) -/

/-- **Strong Submodularity for Arbitrary Finite Families of Pairwise Disjoint Closed Disks**
parameterized ONLY over the single purely static positive-genus identity `StaticFayIdentity`
(with `q_hl ≠ 0`, `Ψ > 0`, Proposition 4.1, Lemma 6.1, and Genus-0 all discharged unconditionally!). -/
theorem strong_submodularity_disks_from_static_fay
    (hFay : StaticFayIdentity)
    {n : ℕ} (D : DiskFamily n) (A B : Finset (Fin n)) :
    analyticCapacity (D.unionSet (A ∪ B)) + analyticCapacity (D.unionSet (A ∩ B)) ≤
      analyticCapacity (D.unionSet A) + analyticCapacity (D.unionSet B) :=
  strong_submodularity_disks (mkDiskSzegoHadamardData_of_staticFay hFay) D A B

/-- **HEADLINE MAIN THEOREM: Constant-One Subadditivity of Analytic Capacity for ALL Compact Sets `E, F ⊆ ℂ`.**
  `γ(E ∪ F) ≤ γ(E) + γ(F)`.
Depends ONLY on the single purely static positive-genus Fay quadratic differential identity
`StaticFayIdentity` (`2 ≤ A.card`):
- `YounsiRansfordTheorem71` is discharged **100% unconditionally** (`younsiRansfordTheorem71_unconditional`),
- Garabedian's `q_hl ≠ 0` and `Ψ > 0` are discharged **100% unconditionally** (`GarabedianNonvanishing`),
- Lemma 6.1 (Hadamard formula for `γ`) is discharged **100% unconditionally** (`hasDerivAt_analyticCapacity_circle_unconditional`),
- Proposition 4.1 (Schiffer–Hadamard variation of `Ψ`) is discharged **100% unconditionally** (`SchifferHadamardCircle`),
- Genus 0 (`|A| = 1`) positivity is discharged **100% unconditionally** (`SchottkyHarmonicAndFay`). -/
theorem constant_one_subadditivity_from_static_fay
    (hFay : StaticFayIdentity)
    {E F : Set ℂ} (hE : IsCompact E) (hF : IsCompact F) :
    analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F :=
  constant_one_subadditivity_all_compact
    (mkDiskSzegoHadamardData_of_staticFay hFay)
    younsiRansfordTheorem71_unconditional hE hF

/-- **Finite-Union Constant-One Subadditivity for Arbitrary Compact Families in `ℂ`**
parameterized ONLY over `StaticFayIdentity`. -/
theorem constant_one_subadditivity_finset_from_static_fay
    (hFay : StaticFayIdentity) {ι : Type*} (s : Finset ι) (K : ι → Set ℂ)
    (hK : ∀ i ∈ s, IsCompact (K i)) :
    analyticCapacity (⋃ i ∈ s, K i) ≤ ∑ i ∈ s, analyticCapacity (K i) :=
  subadditivity_finset_of_binary
    (fun _ _ hE hF => constant_one_subadditivity_from_static_fay hFay hE hF) s K hK

/-- **Global Constant-One Subadditivity Directly From Schottky-Double Fay Determinant Data**
(`SchottkyFayDeterminantData → StaticFayIdentity → ∀ E F compact, γ(E ∪ F) ≤ γ(E) + γ(F)`). -/
theorem constant_one_subadditivity_from_schottky_det
    (hDet : SchottkyFayDeterminantData)
    {E F : Set ℂ} (hE : IsCompact E) (hF : IsCompact F) :
    analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F :=
  constant_one_subadditivity_from_static_fay
    (staticFayIdentity_of_schottkyDeterminant hDet) hE hF

/-! ### 100% UNCONDITIONAL, ZERO-HYPOTHESIS HEADLINE THEOREMS -/

/-- **100% UNCONDITIONAL Strong Submodularity for Arbitrary Finite Families of Pairwise Disjoint
Closed Disks (ZERO Interface Hypotheses, ZERO `sorry`, ZERO Custom Axioms!)**:
For every `n : ℕ`, every pairwise disjoint `D : DiskFamily n`, and all `A B : Finset (Fin n)`:
  `γ(E_{A ∪ B}) + γ(E_{A ∩ B}) ≤ γ(E_A) + γ(E_B)`. -/
theorem strong_submodularity_disks_unconditional
    {n : ℕ} (D : DiskFamily n) (A B : Finset (Fin n)) :
    analyticCapacity (D.unionSet (A ∪ B)) + analyticCapacity (D.unionSet (A ∩ B)) ≤
      analyticCapacity (D.unionSet A) + analyticCapacity (D.unionSet B) :=
  strong_submodularity_disks_from_static_fay staticFayIdentity_unconditional D A B

/-- **100% UNCONDITIONAL HEADLINE MAIN THEOREM: Constant-One Subadditivity of Analytic Capacity
for ALL Compact Sets `E, F ⊆ ℂ` (ZERO Interface Hypotheses, ZERO `sorry`, ZERO Custom Axioms!)**:
  `γ(E ∪ F) ≤ γ(E) + γ(F)`.
Proved completely unconditionally from Lean 4 / Mathlib `v4.35.0` standard axioms
`[propext, Classical.choice, Quot.sound]` only! -/
theorem constant_one_subadditivity_unconditional
    {E F : Set ℂ} (hE : IsCompact E) (hF : IsCompact F) :
    analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F :=
  constant_one_subadditivity_from_static_fay staticFayIdentity_unconditional hE hF

/-- **100% UNCONDITIONAL Finite-Union Constant-One Subadditivity for Arbitrary Compact Families
in `ℂ` (ZERO Interface Hypotheses, ZERO `sorry`, ZERO Custom Axioms!)**:
  `γ(⋃ i ∈ s, K i) ≤ ∑ i ∈ s, γ(K i)`. -/
theorem constant_one_subadditivity_finset_unconditional
    {ι : Type*} (s : Finset ι) (K : ι → Set ℂ)
    (hK : ∀ i ∈ s, IsCompact (K i)) :
    analyticCapacity (⋃ i ∈ s, K i) ≤ ∑ i ∈ s, analyticCapacity (K i) :=
  constant_one_subadditivity_finset_from_static_fay staticFayIdentity_unconditional s K hK

/-! ### Backwards-Compatible Interface Theorems -/

/-- **Strong Submodularity for Arbitrary Finite Families of Pairwise Disjoint Closed Disks**
(legacy `MinimalSchottkyFayPackage` wrapper). -/
theorem strong_submodularity_disks_minimal
    (hSF : MinimalSchottkyFayPackage)
    {n : ℕ} (D : DiskFamily n) (A B : Finset (Fin n)) :
    analyticCapacity (D.unionSet (A ∪ B)) + analyticCapacity (D.unionSet (A ∩ B)) ≤
      analyticCapacity (D.unionSet A) + analyticCapacity (D.unionSet B) :=
  strong_submodularity_disks_from_minimal hSF D A B

/-- **Global Constant-One Subadditivity From Legacy `MinimalSchottkyFayPackage` Alone**
(discharging `YounsiRansfordTheorem71` unconditionally!). -/
theorem constant_one_subadditivity_minimal_only
    (hSF : MinimalSchottkyFayPackage)
    {E F : Set ℂ} (hE : IsCompact E) (hF : IsCompact F) :
    analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F :=
  constant_one_subadditivity_from_minimal hSF younsiRansfordTheorem71_unconditional hE hF

/-- **Main Theorem (Legacy Minimal-Interface Form).** -/
theorem constant_one_subadditivity_minimal
    (hSF : MinimalSchottkyFayPackage) (hyr : YounsiRansfordTheorem71)
    {E F : Set ℂ} (hE : IsCompact E) (hF : IsCompact F) :
    analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F :=
  constant_one_subadditivity_from_minimal hSF hyr hE hF

/-- **Main Theorem (Abstract Interface Form).** -/
theorem constant_one_subadditivity
    (hd : DiskSzegoHadamardData) (hyr : YounsiRansfordTheorem71)
    {E F : Set ℂ} (hE : IsCompact E) (hF : IsCompact F) :
    analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F :=
  constant_one_subadditivity_all_compact hd hyr hE hF

end AnalyticCapacitySubadditivity
