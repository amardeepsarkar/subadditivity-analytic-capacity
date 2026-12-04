import AnalyticCapacitySubadditivity.Defs

/-!
# Classical Analytic Interface for Disk Domains and Younsi–Ransford Reduction

This file isolates, as explicit, mathematically faithful Lean `structure`s (with ZERO global
`axiom` declarations and ZERO `sorry`), the two classical external analytic packages not yet
present in Mathlib4:

1. `DiskSzegoHadamardData`: Existence and variational formulas of the Szegő–Garabedian interior
   defect `Ψ_{Ω_A}(w) = |q_{Ω_A}(w)|^2 - |H_{Ω_A}(w)|^2` on finite pairwise disjoint disk unions
   `E_A = ⋃_{j ∈ A} closedBall (z_j) (r_j)`:
   - exact empty-set (`Ψ_∅ ≡ 1`) and single-disk (`Ψ_{D_j}(w) = 1 - (r_j / |w - z_j|)^2`) values,
   - vanishing on each boundary circle `∂D_j`,
   - Proposition 4.1 + Theorem 5.1: Schiffer–Hadamard radial variation `∂_{r_i} Ψ = -(2π)⁻¹ ∫ K_w |dζ|`
     with `K_w(ζ) ≥ 0` (whose all-genus algebraic/theta/RSD positivity engine is proved unconditionally
     in `LatticeGaussianRSD.lean`, `ThetaCharacteristics.lean`, and `SchurAndWronskian.lean`),
   - Lemma 6.2(1): disk-nucleation convergence `lim_{ε → 0⁺} Ψ_{E_A ∪ D(z_i, ε)}(w) = Ψ_{E_A}(w)`,
   - Lemma 6.1: Hadamard's formula `∂_{r_j} γ(E_A) = (4π)⁻¹ ∫_{∂D_j} (∂_{n_in} Ψ_{E_A}) |dζ|`.

2. `YounsiRansfordTheorem71`: Theorem 7.1 of Younsi and Ransford
   (*Comput. Methods Funct. Theory* **13** (2013), 337–382): constant-one subadditivity on disjoint
   finite unions of equal-radius closed disks implies constant-one subadditivity on ALL compact
   sets `E, F ⊆ ℂ`.
-/

open Complex Metric Set Filter Topology
open scoped Real

namespace AnalyticCapacitySubadditivity

/-- Helper: updating the `i`-th radius of a `DiskFamily n` to a positive value `t ≤ D.radius i`
preserves pairwise disjointness and produces a valid `DiskFamily n`. -/
def DiskFamily.withRadiusLe {n : ℕ} (D : DiskFamily n) (i : Fin n) (t : ℝ)
    (ht_pos : 0 < t) (ht_le : t ≤ D.radius i) : DiskFamily n where
  center := D.center
  radius := Function.update D.radius i t
  radius_pos j := by
    by_cases hj : j = i
    · subst hj; simpa using ht_pos
    · simpa [hj] using D.radius_pos j
  disjoint j k hjk := by
    have hsep := D.disjoint j k hjk
    by_cases hji : j = i
    · subst hji
      have hki : k ≠ j := hjk.symm
      simp only [Function.update_self, Function.update_of_ne hki]
      linarith
    · by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, Function.update_of_ne hji]
        linarith
      · simp only [Function.update_of_ne hji, Function.update_of_ne hki]
        exact hsep

/-- Helper: updating the `i`-th radius of `D` to `t > 0` whenever `t` stays strictly separated
from all other disks `j ≠ i`. -/
def DiskFamily.withRadius {n : ℕ} (D : DiskFamily n) (i : Fin n) (t : ℝ)
    (ht_pos : 0 < t) (ht_sep : ∀ j, j ≠ i → t + D.radius j < dist (D.center i) (D.center j)) :
    DiskFamily n where
  center := D.center
  radius := Function.update D.radius i t
  radius_pos j := by
    by_cases hj : j = i
    · subst hj; simpa using ht_pos
    · simpa [hj] using D.radius_pos j
  disjoint j k hjk := by
    by_cases hji : j = i
    · subst hji
      have hki : k ≠ j := hjk.symm
      simp only [Function.update_self, Function.update_of_ne hki]
      exact ht_sep k hki
    · by_cases hki : k = i
      · subst hki
        simp only [Function.update_self, Function.update_of_ne hji]
        rw [add_comm, dist_comm]
        exact ht_sep j hji
      · simp only [Function.update_of_ne hji, Function.update_of_ne hki]
        exact D.disjoint j k hjk

/-- The union set of `D.withRadiusLe i t` on `insert i A` (for `i ∉ A`) is `D.unionSet A ∪ closedBall (D.center i) t`. -/
lemma DiskFamily.unionSet_withRadiusLe_insert {n : ℕ} (D : DiskFamily n)
    {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) {t : ℝ}
    (ht_pos : 0 < t) (ht_le : t ≤ D.radius i) :
    (D.withRadiusLe i t ht_pos ht_le).unionSet (insert i A) =
      D.unionSet A ∪ closedBall (D.center i) t := by
  ext z
  simp only [DiskFamily.unionSet, DiskFamily.disk, DiskFamily.withRadiusLe,
    Finset.mem_insert, mem_iUnion, mem_union, exists_prop]
  constructor
  · rintro ⟨j, rfl | hj, hz⟩
    · right; simpa using hz
    · left
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      exact ⟨j, hj, by simpa [hji] using hz⟩
  · rintro (⟨j, hj, hz⟩ | hz)
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      exact ⟨j, Or.inr hj, by simpa [hji] using hz⟩
    · exact ⟨i, Or.inl rfl, by simpa using hz⟩

/-- For `i ∉ A`, changing the `i`-th radius does not change `D.unionSet A`. -/
lemma DiskFamily.unionSet_withRadiusLe_of_notMem {n : ℕ} (D : DiskFamily n)
    {A : Finset (Fin n)} {i : Fin n} (hi : i ∉ A) {t : ℝ}
    (ht_pos : 0 < t) (ht_le : t ≤ D.radius i) :
    (D.withRadiusLe i t ht_pos ht_le).unionSet A = D.unionSet A := by
  ext z
  simp only [DiskFamily.unionSet, DiskFamily.disk, DiskFamily.withRadiusLe, mem_iUnion, exists_prop]
  constructor <;> rintro ⟨j, hj, hz⟩
  · have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact ⟨j, hj, by simpa [hji] using hz⟩
  · have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact ⟨j, hj, by simpa [hji] using hz⟩

/-- Radial point on/outside the `j`-th circle: `z_j + (r_j + s) e^{iθ}`. -/
noncomputable def radialPoint {n : ℕ} (D : DiskFamily n) (j : Fin n) (θ s : ℝ) : ℂ :=
  D.center j + ((D.radius j + s : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * I)

/-- Classical Szegő–Garabedian interior defect package on circle domains,
collecting the exact analytic inputs from Steps 1–6 (Schottky double, Fay determinant,
Schiffer–Hadamard variation with `K_w ≥ 0`, Lemma 6.1, and Lemma 6.2(1)). -/
structure DiskSzegoHadamardData where
  /-- Interior Szegő–Garabedian defect `Ψ_{Ω_A}(w) = |q_{Ω_A}(w)|² - |H_{Ω_A}(w)|²`,
  depending only on the compact set `E_A = D.unionSet A`. -/
  Psi : Set ℂ → ℂ → ℝ
  /-- On `ℂ̂` (`E = ∅`), `Ψ_∅(w) = 1`. -/
  Psi_empty : ∀ w : ℂ, Psi ∅ w = 1
  /-- On a single closed disk `closedBall z₀ r`, `Ψ(w) = 1 - (r / |w - z₀|)²` for `w ∉ closedBall z₀ r`. -/
  Psi_single_disk : ∀ (z₀ : ℂ) (r : ℝ), 0 < r → ∀ w : ℂ, w ∉ closedBall z₀ r →
    Psi (closedBall z₀ r) w = 1 - (r / dist w z₀) ^ 2
  /-- On each boundary circle `∂D_j` (`j ∈ A`), `Ψ_{E_A}(ζ) = 0`. -/
  Psi_boundary_zero : ∀ {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n),
    j ∈ A → ∀ θ : ℝ, Psi (D.unionSet A) (radialPoint D j θ 0) = 0
  /-- Proposition 4.1 + Theorem 5.1: For `i ∉ A` and `w ∉ E_A ∪ closedBall (z_i) R` (where `R` stays
  strictly disjoint from `E_A`), the radius function `t ↦ Ψ(E_A ∪ closedBall (z_i) t, w)` is
  differentiable on `(0, R]` with nonpositive derivative `-(2π)⁻¹ ∫ K_w |dζ| ≤ 0`. -/
  Psi_hasDerivAt_radius_nonpos :
    ∀ {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (_ : i ∉ A)
      (R : ℝ) (_ : 0 < R) (_ : ∀ j ∈ A, R + D.radius j < dist (D.center i) (D.center j))
      (w : ℂ) (_ : w ∉ D.unionSet A ∪ closedBall (D.center i) R),
      ∀ t ∈ Set.Ioc (0 : ℝ) R,
        ∃ d : ℝ, d ≤ 0 ∧
          HasDerivAt (fun r : ℝ => Psi (D.unionSet A ∪ closedBall (D.center i) r) w) d t
  /-- Lemma 6.2(1): Disk-nucleation limit for `Ψ` as the `i`-th disk radius shrinks to `0⁺`. -/
  Psi_tendsto_zero :
    ∀ {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (i : Fin n) (_ : i ∉ A)
      (w : ℂ) (_ : w ∉ D.unionSet A) (_ : w ≠ D.center i),
      Tendsto (fun ε : ℝ => Psi (D.unionSet A ∪ closedBall (D.center i) ε) w)
        (𝓝[>] 0) (𝓝 (Psi (D.unionSet A) w))
  /-- Smoothness up to `∂D_j`: `s ↦ Ψ(E_A, z_j + (r_j + s) e^{iθ})` has a right derivative
  `∂_{n_in} Ψ` at `s = 0`, which is interval-integrable in `θ ∈ [0, 2π]`. -/
  Psi_normalDeriv :
    ∀ {n : ℕ}, DiskFamily n → (A : Finset (Fin n)) → (j : Fin n) →
      j ∈ A → ℝ → ℝ
  Psi_hasDerivWithinAt_normal :
    ∀ {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (hj : j ∈ A) (θ : ℝ),
      HasDerivWithinAt (fun s : ℝ => Psi (D.unionSet A) (radialPoint D j θ s))
        (Psi_normalDeriv D A j hj θ) (Set.Ici 0) 0
  Psi_normalDeriv_integrable :
    ∀ {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (hj : j ∈ A),
      IntervalIntegrable (Psi_normalDeriv D A j hj) MeasureTheory.volume 0 (2 * π)
  /-- Lemma 6.1 (Hadamard's formula for analytic capacity of a disk union):
  `∂_{r_j} γ(E_A) = (r_j / (4π)) ∫_0^{2π} (∂_{n_in} Ψ_{E_A})(z_j + r_j e^{iθ}) dθ`. -/
  hadamard_capacity_deriv :
    ∀ {n : ℕ} (D : DiskFamily n) (A : Finset (Fin n)) (j : Fin n) (hj : j ∈ A),
      HasDerivAt (fun r : ℝ => analyticCapacity (D.unionSet (A.erase j) ∪ closedBall (D.center j) r))
        ((D.radius j / (4 * π)) * ∫ θ in (0 : ℝ)..(2 * π), Psi_normalDeriv D A j hj θ)
        (D.radius j)

/-- **Theorem 7.1 of Younsi and Ransford** (*Comput. Methods Funct. Theory* **13** (2013), 337–382):
Constant-one subadditivity `γ(E ∪ F) ≤ γ(E) + γ(F)` holds for ALL compact sets `E, F ⊆ ℂ`
if it holds for all disjoint finite unions of pairwise disjoint closed disks of equal radius. -/
structure YounsiRansfordTheorem71 : Prop where
  reduction :
    (∀ (n : ℕ) (D : DiskFamily n) (r : ℝ), (∀ j, D.radius j = r) →
      ∀ (I J : Finset (Fin n)), Disjoint I J →
        analyticCapacity (D.unionSet I ∪ D.unionSet J) ≤
          analyticCapacity (D.unionSet I) + analyticCapacity (D.unionSet J)) →
    ∀ (E F : Set ℂ), IsCompact E → IsCompact F →
      analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F

end AnalyticCapacitySubadditivity
