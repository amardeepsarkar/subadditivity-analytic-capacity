# Definition Audit Guide

This referee guide indexes every definition appearing in the statement closure of the headline theorems in [`AnalyticCapacitySubadditivity/MainTheorem.lean`](../AnalyticCapacitySubadditivity/MainTheorem.lean), together with non-vacuity and sanity theorems confirming that the formalized notions match the standard textbook definitions in complex analysis.

## 1. Headline Theorem Statements

The three unconditional headline theorems are stated in [`AnalyticCapacitySubadditivity/MainTheorem.lean`](../AnalyticCapacitySubadditivity/MainTheorem.lean):

```lean
-- MainTheorem.lean:252
theorem constant_one_subadditivity_unconditional
    {E F : Set ℂ} (hE : IsCompact E) (hF : IsCompact F) :
    analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F

-- MainTheorem.lean:241
theorem strong_submodularity_disks_unconditional
    {n : ℕ} (D : DiskFamily n) (A B : Finset (Fin n)) :
    analyticCapacity (D.unionSet (A ∪ B)) + analyticCapacity (D.unionSet (A ∩ B)) ≤
      analyticCapacity (D.unionSet A) + analyticCapacity (D.unionSet B)

-- MainTheorem.lean:260
theorem constant_one_subadditivity_finset_unconditional
    {ι : Type*} (s : Finset ι) (K : ι → Set ℂ)
    (hK : ∀ i ∈ s, IsCompact (K i)) :
    analyticCapacity (⋃ i ∈ s, K i) ≤ ∑ i ∈ s, analyticCapacity (K i)
```

Every symbol in these statements comes either from Mathlib (`Set ℂ`, `IsCompact`, `Finset`, `Fin`, `Metric.closedBall`, `ℝ`, `ℂ`, `sSup`) or from the seven short definitions in [`AnalyticCapacitySubadditivity/Defs.lean`](../AnalyticCapacitySubadditivity/Defs.lean) listed below.

## 2. Core Definitions in the Statement Closure

All custom definitions required to read the headline theorems live in [`AnalyticCapacitySubadditivity/Defs.lean`](../AnalyticCapacitySubadditivity/Defs.lean):

| Mathematical Object | Lean Declaration | Location |
|---|---|---|
| Admissible function $f \in \mathcal{O}(\widehat{\mathbb{C}}\setminus K)$, $\|f\| \le 1$, $f(\infty)=0$, $f'(\infty)=c$ | `IsAdmissible` | [`Defs.lean:27-30`](../AnalyticCapacitySubadditivity/Defs.lean#L27-L30) |
| Set of attained residue moduli $\{\|f'(\infty)\|\}$ | `admissibleValues` | [`Defs.lean:33-34`](../AnalyticCapacitySubadditivity/Defs.lean#L33-L34) |
| Analytic capacity $\gamma(K) = \sup \|f'(\infty)\|$ | `analyticCapacity` | [`Defs.lean:37-38`](../AnalyticCapacitySubadditivity/Defs.lean#L37-L38) |
| Pairwise disjoint finite family of closed disks $\overline{D}(z_j, r_j)$ | `DiskFamily` | [`Defs.lean:301-305`](../AnalyticCapacitySubadditivity/Defs.lean#L301-L305) |
| Single closed disk $\overline{D}(z_j, r_j)$ | `DiskFamily.disk` | [`Defs.lean:310-311`](../AnalyticCapacitySubadditivity/Defs.lean#L310-L311) |
| Disk union $K_A = \bigcup_{j \in A} \overline{D}(z_j, r_j)$ | `DiskFamily.unionSet` | [`Defs.lean:314-315`](../AnalyticCapacitySubadditivity/Defs.lean#L314-L315) |
| Exterior circle domain $\Omega_A = \mathbb{C} \setminus K_A$ | `DiskFamily.domain` | [`Defs.lean:318-319`](../AnalyticCapacitySubadditivity/Defs.lean#L318-L319) |

### Exact Lean Definitions (`Defs.lean`)

```lean
structure IsAdmissible (K : Set ℂ) (f : ℂ → ℂ) (c : ℂ) : Prop where
  diff : DifferentiableOn ℂ f Kᶜ
  norm_le : ∀ z ∈ Kᶜ, ‖f z‖ ≤ 1
  tendsto_infty : Tendsto (fun z : ℂ => z * f z) (cocompact ℂ) (𝓝 c)

def admissibleValues (K : Set ℂ) : Set ℝ :=
  { x : ℝ | ∃ (f : ℂ → ℂ) (c : ℂ), IsAdmissible K f c ∧ x = ‖c‖ }

noncomputable def analyticCapacity (K : Set ℂ) : ℝ :=
  sSup (admissibleValues K)

structure DiskFamily (n : ℕ) where
  center : Fin n → ℂ
  radius : Fin n → ℝ
  radius_pos : ∀ j, 0 < radius j
  disjoint : ∀ i j, i ≠ j → radius i + radius j < dist (center i) (center j)
```

### Faithfulness Notes

1. **Holomorphicity at $\infty$ and $f(\infty) = 0$:** The condition `Tendsto (fun z => z * f z) (cocompact ℂ) (𝓝 c)` asserts $\lim_{z \to \infty} z f(z) = c$. In [`Defs.lean:75`](../AnalyticCapacitySubadditivity/Defs.lean#L75) (`tendsto_zero_of_tendsto_mul_cocompact`), this is proved to imply $f(z) \to 0$ as $z \to \infty$, so $f$ extends holomorphically across $\infty$ with $f(\infty) = 0$ and derivative at infinity $f'(\infty) = c$. Conversely, any function holomorphic on $\widehat{\mathbb{C}} \setminus K$ with $f(\infty) = 0$ satisfies $\lim_{z \to \infty} z f(z) = f'(\infty)$.
2. **Well-definedness of `sSup` in Lean/Mathlib:** For any `K : Set ℂ`, `0 ∈ admissibleValues K` via the zero function (`admissibleValues_nonempty`, [`Defs.lean:48`](../AnalyticCapacitySubadditivity/Defs.lean#L48)). Whenever `K` is bounded (in particular compact), `admissibleValues K` is bounded above by the enclosing disk radius (`analyticCapacity_le_radius`, [`Defs.lean:236`](../AnalyticCapacitySubadditivity/Defs.lean#L236)), so Mathlib's `sSup` on `ℝ` returns the genuine least upper bound rather than a junk default value.
3. **Strict pairwise disjointness of closed disks:** In `DiskFamily`, `radius i + radius j < dist (center i) (center j)` ensures $\overline{D}(z_i, r_i) \cap \overline{D}(z_j, r_j) = \emptyset$ for all $i \ne j$, with positive radii `0 < radius j`.

## 3. Non-Vacuity & Sanity Checks

The following proved theorems confirm that `analyticCapacity` exhibits the exact classical values and behavior expected of Ahlfors analytic capacity (and cannot be trivially zero, constant, or degenerate):

| Property | Lean Theorem | Location |
|---|---|---|
| Non-negativity: $0 \le \gamma(K)$ for bounded $K$ | `analyticCapacity_nonneg` | [`Defs.lean:216`](../AnalyticCapacitySubadditivity/Defs.lean#L216) |
| Monotonicity: $K_1 \subseteq K_2 \implies \gamma(K_1) \le \gamma(K_2)$ | `analyticCapacity_mono` | [`Defs.lean:227`](../AnalyticCapacitySubadditivity/Defs.lean#L227) |
| Empty set: $\gamma(\emptyset) = 0$ (via Liouville's theorem) | `analyticCapacity_empty` | [`Defs.lean:244`](../AnalyticCapacitySubadditivity/Defs.lean#L244) |
| Closed disk: $\gamma(\overline{D}(z_0, r)) = r$ for all $r \ge 0$ | `analyticCapacity_closedBall` | [`Defs.lean:260`](../AnalyticCapacitySubadditivity/Defs.lean#L260) |
| Finite sets: $\gamma(S) = 0$ for finite $S \subset \mathbb{C}$ | `analyticCapacity_finite_eq_zero` | [`CompactExtensions.lean:187`](../AnalyticCapacitySubadditivity/CompactExtensions.lean#L187) |
| Ahlfors extremal existence for every compact $K$ | `exists_ahlfors_function` | [`OuterContinuity.lean:633`](../AnalyticCapacitySubadditivity/OuterContinuity.lean#L633) |
| Outer continuity: $\gamma(K_m) \searrow \gamma(\bigcap_m K_m)$ | `analyticCapacity_outer_continuous` | [`OuterContinuity.lean:695`](../AnalyticCapacitySubadditivity/OuterContinuity.lean#L695) |
| Disk nucleation limit: $\lim_{\varepsilon \to 0^+} \gamma(X \cup \overline{D}(z_0, \varepsilon)) = \gamma(X)$ | `tendsto_analyticCapacity_union_closedBall` | [`NucleationLimit.lean:395`](../AnalyticCapacitySubadditivity/NucleationLimit.lean#L395) |
| Strict two-disk subadditivity: $\gamma(\overline{D}_1 \cup \overline{D}_2) < r_1 + r_2$ | `two_disk_strict_subadditivity_unconditional` | [`TwoDiskUnconditional.lean:1188`](../AnalyticCapacitySubadditivity/TwoDiskUnconditional.lean#L1188) |

## 4. Correspondence Between Manuscript and Lean Modules

The Lean 4 formalization proves **every** step of [`subadditivity_analytic_capacity.tex`](../subadditivity_analytic_capacity.tex) from Mathlib `v4.35.0`—including all classical background results cited in the paper (Younsi–Ransford Theorem 7.1, Garabedian's nonvanishing theorem, Schiffer–Hadamard variation, Burnside–Schottky uniformization, Fay's $m = 2, 3$ determinant identities, and the Regev–Stephens-Davidowitz lattice Gaussian inequality):

| Manuscript Component | Primary Lean 4 Module(s) |
|---|---|
| §1–§2: Analytic capacity, Szegő/Garabedian kernels, $\Psi_\Omega$, Garabedian nonvanishing, Hadamard radius derivative of $\gamma$ | `Defs.lean`, `HilbertHardyLaurent.lean`, `HilbertHadamardBridge.lean`, `BoundaryHopfWinding.lean`, `GarabedianNonvanishing.lean`, `DiskOperator.lean` |
| §3: Schiffer–Hadamard variation of $\Psi_\Omega$ and kernel $K_w(\zeta)$ | `SchifferHadamardCircle.lean`, `SchurAndWronskian.lean` |
| §4: Schottky double, harmonic measures, Burnside–Schottky uniformization, prime forms, Fay's determinant formula, real-analytic continuation | `ComplexInfiniteProduct.lean`, `CirclePathAvoidance.lean`, `CircleHarmonicMeasures.lean`, `SchottkyGroupCore.lean`, `SchottkyAbelMap.lean`, `SchottkyPrimeFormCore.lean`, `SchottkyFayAbstract.lean`, `SchottkyFayBridge.lean`, `HardyLaurentRealAnalytic.lean`, `RealAnalyticContinuationCore.lean`, `RealAnalyticFayContinuation.lean`, `SchottkyHarmonicAndFay.lean` |
| §5: Theta characteristics, multi-dimensional Gaussian Poisson summation, Regev–Stephens-Davidowitz inequality, $K_w \ge 0$ | `LatticeGaussianRSD.lean`, `ThetaCharacteristics.lean`, `PoissonSummationMultiDim.lean`, `ThetaHessianRealAnalytic.lean` |
| §6: Monotonicity of $\Psi_\Omega$, disk nucleation, submodularity on disjoint disks, Younsi–Ransford reduction, subadditivity for all compact sets | `NucleationLimit.lean`, `OuterContinuity.lean`, `CompactExtensions.lean`, `YounsiRansfordReduction.lean`, `MonotonicityAndTelescoping.lean`, `ClassicalInterface.lean`, `MainTheorem.lean` |
| Additional unconditional two-disk quantitative & strict subadditivity results | `TwoDiskUnconditional.lean` |

*Note on internal docstring references:* A few module docstrings (e.g., `TwoDiskUnconditional.lean`, `ClassicalInterface.lean`, `MainTheorem.lean`) reference section/lemma numbers (such as "Lemma 6.1", "Proposition 4.1", or "Manuscript §7.1") from an expanded working draft of the paper. All Lean theorem statements and proofs are self-contained and formally verified independently of section numbering.
