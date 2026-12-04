# Subadditivity of Analytic Capacity (Manuscript & Lean 4 Formalization)

A complete, unconditional, axiom-free Lean 4 formalization (**33 files, 62,667 lines**) and accompanying manuscript proving **constant-one subadditivity of analytic capacity** for all compact subsets of $\mathbb{C}$, together with **strong submodularity** on arbitrary finite families of pairwise disjoint closed disks.

**Author:** Amar Deep Sarkar  
School of Basic Sciences, Indian Institute of Technology Bhubaneswar

**Resources:**
- **Manuscript (PDF):** [`subadditivity_analytic_capacity.pdf`](subadditivity_analytic_capacity.pdf)
- **Manuscript (LaTeX source):** [`subadditivity_analytic_capacity.tex`](subadditivity_analytic_capacity.tex)
- **Verification Log & Reproduction:** [`docs/VERIFICATION.md`](docs/VERIFICATION.md)
- **Referee Definition Audit:** [`docs/DEFINITIONS_AUDIT.md`](docs/DEFINITIONS_AUDIT.md)
- **Kernel Axiom Audit Script:** [`scripts/verify.lean`](scripts/verify.lean) · [`scripts/check_axioms.py`](scripts/check_axioms.py)

Every theorem, lemma, and classical foundation used in the proof—including Garabedian's nonvanishing theorem, Schiffer–Hadamard variation, Younsi–Ransford Theorem 7.1, the Regev–Stephens-Davidowitz lattice Gaussian inequality, multi-dimensional Gaussian Poisson summation, weighted Dirichlet-contraction harmonic measures, Burnside–Schottky uniformization, Schottky–Klein prime forms, Fay's $m = 2, 3$ determinant identities, and 1-variable real-analytic continuation—is **unconditionally proved in Lean 4 on top of Mathlib `v4.35.0`**. There are **zero `sorry`s**, **zero `native_decide`**, and **zero custom axioms**: every theorem depends solely on `propext`, `Classical.choice`, and `Quot.sound`.

---

## Verified Headline Theorems

### 1. Constant-One Subadditivity of Analytic Capacity

For all compact sets $E, F \subset \mathbb{C}$, $\gamma(E \cup F) \le \gamma(E) + \gamma(F)$ ([`AnalyticCapacitySubadditivity/MainTheorem.lean:252`](AnalyticCapacitySubadditivity/MainTheorem.lean#L252)):

```lean
theorem constant_one_subadditivity_unconditional
    {E F : Set ℂ} (hE : IsCompact E) (hF : IsCompact F) :
    analyticCapacity (E ∪ F) ≤ analyticCapacity E + analyticCapacity F
```

### 2. Strong Submodularity on Disjoint Closed Disks

For any finite family $\overline{D}_1, \dots, \overline{D}_n \subset \mathbb{C}$ of pairwise disjoint closed disks of arbitrary positive radii and all $A, B \subseteq \{1, \dots, n\}$, $\gamma(K_{A \cup B}) + \gamma(K_{A \cap B}) \le \gamma(K_A) + \gamma(K_B)$ ([`AnalyticCapacitySubadditivity/MainTheorem.lean:241`](AnalyticCapacitySubadditivity/MainTheorem.lean#L241)):

```lean
theorem strong_submodularity_disks_unconditional
    {n : ℕ} (D : DiskFamily n) (A B : Finset (Fin n)) :
    analyticCapacity (D.unionSet (A ∪ B)) + analyticCapacity (D.unionSet (A ∩ B)) ≤
      analyticCapacity (D.unionSet A) + analyticCapacity (D.unionSet B)
```

### 3. Finite-Union Constant-One Subadditivity

For any finite family of compact sets $\{K_i\}_{i \in s}$ in $\mathbb{C}$, $\gamma\!\left(\bigcup_{i \in s} K_i\right) \le \sum_{i \in s} \gamma(K_i)$ ([`AnalyticCapacitySubadditivity/MainTheorem.lean:260`](AnalyticCapacitySubadditivity/MainTheorem.lean#L260)):

```lean
theorem constant_one_subadditivity_finset_unconditional
    {ι : Type*} (s : Finset ι) (K : ι → Set ℂ)
    (hK : ∀ i ∈ s, IsCompact (K i)) :
    analyticCapacity (⋃ i ∈ s, K i) ≤ ∑ i ∈ s, analyticCapacity (K i)
```

---

## Library Scale and Trust Metrics

| Metric | Value |
|---|---|
| Lean / Mathlib toolchain | `leanprover/lean4:v4.35.0` / Mathlib `v4.35.0` (`autoImplicit = false`, `relaxedAutoImplicit = false`) |
| Lean 4 modules | **33** files (`AnalyticCapacitySubadditivity.lean` + 32 modules) |
| Total Lean 4 lines | **62,667** lines |
| Declarations | **1,698** public (+ 465 private) |
| Forbidden tokens (`sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, `debug.skipKernelTC`) | **0** |
| Kernel axiom dependencies (`#print axioms`) | `[propext, Classical.choice, Quot.sound]` only |
| External kernel verification | `lake env leanchecker --fresh AnalyticCapacitySubadditivity` (exit `0`) |

---

## Checking It Yourself

```bash
git clone https://github.com/amardeepsarkar/subadditivity-analytic-capacity.git
cd subadditivity-analytic-capacity
lake exe cache get
lake build
python3 scripts/check_axioms.py
lake env leanchecker --fresh AnalyticCapacitySubadditivity
```

*(Do not run `lake update`; `lakefile.toml` and `lake-manifest.json` are pinned to verified Lean / Mathlib `v4.35.0` commits. See [`docs/VERIFICATION.md`](docs/VERIFICATION.md) for verbatim build, axiom, and `leanchecker` output.)*

---

## Auditing the Definitions

Every custom symbol in the statement of the headline theorems lives in [`AnalyticCapacitySubadditivity/Defs.lean`](AnalyticCapacitySubadditivity/Defs.lean). See [`docs/DEFINITIONS_AUDIT.md`](docs/DEFINITIONS_AUDIT.md) for the complete referee guide and non-vacuity checks.

| Mathematical Object | Lean Declaration | File |
|---|---|---|
| Admissible function $f \in \mathcal{O}(\widehat{\mathbb{C}}\setminus K)$, $\|f\| \le 1$, $f(\infty)=0$, $f'(\infty)=c$ | `IsAdmissible` | [`Defs.lean:27`](AnalyticCapacitySubadditivity/Defs.lean#L27) |
| Set of attained residue moduli $\{\|f'(\infty)\|\}$ | `admissibleValues` | [`Defs.lean:33`](AnalyticCapacitySubadditivity/Defs.lean#L33) |
| Analytic capacity $\gamma(K) = \sup \|f'(\infty)\|$ | `analyticCapacity` | [`Defs.lean:37`](AnalyticCapacitySubadditivity/Defs.lean#L37) |
| Pairwise disjoint finite family of closed disks | `DiskFamily` | [`Defs.lean:301`](AnalyticCapacitySubadditivity/Defs.lean#L301) |
| Disk union $K_A = \bigcup_{j \in A} \overline{D}(z_j, r_j)$ | `DiskFamily.unionSet` | [`Defs.lean:314`](AnalyticCapacitySubadditivity/Defs.lean#L314) |

Basic sanity values verified in `Defs.lean`, `CompactExtensions.lean`, `OuterContinuity.lean`, and `TwoDiskUnconditional.lean`: $\gamma(\emptyset) = 0$ (`analyticCapacity_empty`), $\gamma(\overline{D}(z_0, r)) = r$ (`analyticCapacity_closedBall`), $\gamma(S) = 0$ for finite $S$ (`analyticCapacity_finite_eq_zero`), monotonicity (`analyticCapacity_mono`), Ahlfors function existence (`exists_ahlfors_function`), outer continuity (`analyticCapacity_outer_continuous`), and strict two-disk subadditivity $\gamma(\overline{D}_1 \cup \overline{D}_2) < r_1 + r_2$ (`two_disk_strict_subadditivity_unconditional`).

---

## Architecture & Module Inventory (33 Files, 62,667 Lines)

### 1. Core Analytic Capacity, Montel Compactness & Younsi–Ransford Reduction
| File | Lines | Key Results |
|---|---:|---|
| [`Defs.lean`](AnalyticCapacitySubadditivity/Defs.lean) | 352 | `IsAdmissible`, `analyticCapacity`, `DiskFamily`, $\gamma(\emptyset)=0$, $\gamma(\overline{D}(z_0,r))=r$, monotonicity |
| [`NucleationLimit.lean`](AnalyticCapacitySubadditivity/NucleationLimit.lean) | 427 | $\lim_{\varepsilon\to 0^+} \gamma(X \cup \overline{D}(z_0,\varepsilon)) = \gamma(X)$ for compact $X \subset \mathbb{C}$, $z_0 \notin X$ |
| [`OuterContinuity.lean`](AnalyticCapacitySubadditivity/OuterContinuity.lean) | 776 | Montel normal-family compactness, extremal Ahlfors function existence, outer continuity $\gamma(K_m) \searrow \gamma(\bigcap K_m)$ |
| [`CompactExtensions.lean`](AnalyticCapacitySubadditivity/CompactExtensions.lean) | 815 | Affine covariance, finite sets $\gamma(S)=0$, polynomial hull invariance, finite subadditivity induction |
| [`YounsiRansfordReduction.lean`](AnalyticCapacitySubadditivity/YounsiRansfordReduction.lean) | 1,884 | Unconditional `younsiRansfordTheorem71_unconditional` via `ContDiffBump` Cauchy–Pompeiu and disjoint-disk grids |

### 2. Lattice Gaussians, Riemann Theta & Multi-Dimensional Poisson Summation
| File | Lines | Key Results |
|---|---:|---|
| [`LatticeGaussianRSD.lean`](AnalyticCapacitySubadditivity/LatticeGaussianRSD.lean) | 1,252 | Arbitrary-dimension Regev–Stephens-Davidowitz (2017) lattice Gaussian inequality & covariance dominance $\operatorname{Cov}_{\mu_u} \succeq \operatorname{Cov}_{\mu_0}$ |
| [`ThetaCharacteristics.lean`](AnalyticCapacitySubadditivity/ThetaCharacteristics.lean) | 827 | `riemannTheta α β T u`, reality, quasi-periodicity, IVT elimination forcing $\delta = [0; 0]$ |
| [`PoissonSummationMultiDim.lean`](AnalyticCapacitySubadditivity/PoissonSummationMultiDim.lean) | 598 | Arbitrary-dimension Gaussian Poisson summation $\Theta(x \mid iT) = (\det T)^{-1/2} \rho_{T^{-1}}(x)$ and `theta_log_hessian_sub_zero_nonneg` |
| [`ThetaHessianRealAnalytic.lean`](AnalyticCapacitySubadditivity/ThetaHessianRealAnalytic.lean) | 1,698 | Entire analyticity of $\Theta[0;0](\cdot \mid iT)$, complex 2nd-order chain rule, `analyticOnNhd_theta_log_hessian` |

### 3. Infinite-Dimensional Hardy–Laurent Operator, Garabedian Nonvanishing & Schiffer–Hadamard Variation
| File | Lines | Key Results |
|---|---:|---|
| [`SchurAndWronskian.lean`](AnalyticCapacitySubadditivity/SchurAndWronskian.lean) | 1,051 | $\det U = \Psi$, $3 \times 3$ Schur complement, boundary reality, curvature cancellation, odd-function $\varepsilon^2$-extraction |
| [`DiskOperator.lean`](AnalyticCapacitySubadditivity/DiskOperator.lean) | 518 | Radius-derivative formula, binomial Hilbert–Schmidt bound, `hlEntry` derivatives |
| [`TwoDiskUnconditional.lean`](AnalyticCapacitySubadditivity/TwoDiskUnconditional.lean) | 3,536 | Multi-hole Cauchy theorem, strict two-disk subadditivity $\gamma(\overline{D}_1 \cup \overline{D}_2) < r_1 + r_2$, elementary two-unequal-disk Parseval bounds |
| [`HilbertHardyLaurent.lean`](AnalyticCapacitySubadditivity/HilbertHardyLaurent.lean) | 3,640 | `K_op`, `B_op = 1 + K† K`, `B_equiv`, `H_hl`, `q_hl`, `Psi_hl`, `gamma_hl`, holomorphicity, boundary adjointness |
| [`HilbertHadamardBridge.lean`](AnalyticCapacitySubadditivity/HilbertHadamardBridge.lean) | 2,626 | `PsiCircle`, `gammaCircle`, normal-derivative Parseval bridge, `hasDerivAt_gammaCircle_radius` |
| [`BoundaryHopfWinding.lean`](AnalyticCapacitySubadditivity/BoundaryHopfWinding.lean) | 1,720 | Exterior-disk boundary Hopf lemma, negative winding numbers, analytic zero factorization, multi-hole winding sum |
| [`GarabedianNonvanishing.lean`](AnalyticCapacitySubadditivity/GarabedianNonvanishing.lean) | 2,279 | Unconditional `q_hl_ne_zero_unconditional`, `Psi_hl_pos_unconditional`, `analyticCapacity_eq_gamma_hl_unconditional`, `hasDerivAt_analyticCapacity_circle_unconditional` |
| [`SchifferHadamardCircle.lean`](AnalyticCapacitySubadditivity/SchifferHadamardCircle.lean) | 3,628 | Concrete `S_hl`, `L_hl`, `Fw_hl`, `Gw_hl`, `Pw_hl`, `Kw_hl`, unconditional `hasDerivAt_PsiCircle_radius_unconditional` |
| [`SchottkyHarmonicAndFay.lean`](AnalyticCapacitySubadditivity/SchottkyHarmonicAndFay.lean) | 1,493 | Genus-0 $K_w \ge 0$, genus-1 harmonic measure, `StaticFayIdentity`, `Kw_hl_nonneg_of_staticFay`, `all_genus_boundary_kernel_nonneg` |
| [`HardyLaurentRealAnalytic.lean`](AnalyticCapacitySubadditivity/HardyLaurentRealAnalytic.lean) | 2,864 | Operator power series proving `AnalyticOnNhd ℝ` on $(0, 1]$ for `Psi_hl_scaled`, `Pw_hl_bdry_scaled`, `Kw_hl_scaled` |

### 4. Concrete Harmonic Measures, Burnside–Schottky Uniformization, Fay Identities & Real-Analytic Continuation
| File | Lines | Key Results |
|---|---:|---|
| [`ComplexInfiniteProduct.lean`](AnalyticCapacitySubadditivity/ComplexInfiniteProduct.lean) | 524 | Absolute convergence, nonvanishing, holomorphicity, logarithmic derivative, and dominated limits of $\prod'$ in $\mathbb{C}$ |
| [`CirclePathAvoidance.lean`](AnalyticCapacitySubadditivity/CirclePathAvoidance.lean) | 1,278 | Path-connectedness of circle-domain complements, polygonal disk-avoiding paths, parametric `plIntegral` analyticity |
| [`CircleHarmonicMeasures.lean`](AnalyticCapacitySubadditivity/CircleHarmonicMeasures.lean) | 8,569 | Weighted Dirichlet reflection `R_op`, Fredholm invertibility $(1 + R_{\mathrm{op}})^{-1}$, harmonic measures $\omega_k$, $P \succ 0$, $T = (\pi P)^{-1} \succ 0$, and real-analyticity on $(0, 1]$ |
| [`SchottkyGroupCore.lean`](AnalyticCapacitySubadditivity/SchottkyGroupCore.lean) | 5,798 | Negative-trace $\mathrm{SL}_2(\mathbb{C})$ Schottky generators $\theta_k = \sigma_{\mathrm{ref}} \circ \sigma_k$, ping-pong contraction, convergent Poincaré 1-forms, $\Gamma$-invariance, Schwarz symmetry, $a$-periods |
| [`SchottkyFayAbstract.lean`](AnalyticCapacitySubadditivity/SchottkyFayAbstract.lean) | 4,794 | $h^0(\widehat{\Omega}, L_0) = 0$ vanishing, kernel identification $(L, S, q, H)$, inductive $m = 2, 3$ Fay determinants, boundary ratio identity |
| [`SchottkyAbelMap.lean`](AnalyticCapacitySubadditivity/SchottkyAbelMap.lean) | 2,048 | `poincareForm = nuForm`, single-valued Burnside exponential `burnsideExp`, exact $b$-period multiplier, `abelInf_sk` mod-$\mathbb{Z}$ match |
| [`SchottkyPrimeFormCore.lean`](AnalyticCapacitySubadditivity/SchottkyPrimeFormCore.lean) | 4,981 | Convergent prime forms `omega_sk`, `omega_inf_sk`, cross-ratio identity, right-coset telescoping, conjugation law, negative-trace sign pinning |
| [`SchottkyFayBridge.lean`](AnalyticCapacitySubadditivity/SchottkyFayBridge.lean) | 1,197 | Unconditional `hasDerivAt_A_pf_zero` and pointwise `staticFay_pointwise_of_schottkyFayData` |
| [`RealAnalyticContinuationCore.lean`](AnalyticCapacitySubadditivity/RealAnalyticContinuationCore.lean) | 278 | 1-variable real-analytic identity principle on $(0, 1]$ (`staticFayIdentity_of_small_radius_fay`) |
| [`RealAnalyticFayContinuation.lean`](AnalyticCapacitySubadditivity/RealAnalyticFayContinuation.lean) | 240 | Concrete `schottkyFayData_of_schottkySeparated` and unconditional **`staticFayIdentity_unconditional`** |

### 5. Top-Level Assembly
| File | Lines | Key Results |
|---|---:|---|
| [`ClassicalInterface.lean`](AnalyticCapacitySubadditivity/ClassicalInterface.lean) | 181 | Abstract interface records (`DiskSzegoHadamardData`, `YounsiRansfordTheorem71`), all unconditionally discharged |
| [`MonotonicityAndTelescoping.lean`](AnalyticCapacitySubadditivity/MonotonicityAndTelescoping.lean) | 464 | Monotonicity of $\Psi_\Omega$, marginal capacity diminishing, telescoping strong submodularity, compact passage |
| [`MainTheorem.lean`](AnalyticCapacitySubadditivity/MainTheorem.lean) | 299 | **`strong_submodularity_disks_unconditional`**, **`constant_one_subadditivity_unconditional`**, **`constant_one_subadditivity_finset_unconditional`** |
| [`AnalyticCapacitySubadditivity.lean`](AnalyticCapacitySubadditivity.lean) | 32 | Root library import barrel |

---

## Repository Layout

| Path | Description |
|---|---|
| `AnalyticCapacitySubadditivity.lean` & `AnalyticCapacitySubadditivity/` | Complete Lean 4 formalization (33 files, 62,667 lines) |
| `lakefile.toml`, `lake-manifest.json`, `lean-toolchain` | Pinned Lean 4 / Mathlib `v4.35.0` build configuration |
| `scripts/verify.lean`, `scripts/check_axioms.py` | Automated source-hygiene and `#print axioms` verification |
| `docs/VERIFICATION.md`, `docs/DEFINITIONS_AUDIT.md` | Verbatim build/kernel audit log and referee definition guide |
| `subadditivity_analytic_capacity.tex`, `subadditivity_analytic_capacity.pdf` | Accompanying manuscript (LaTeX source and compiled PDF) |
| `LICENSE`, `CITATION.cff` | Apache-2.0 code license and citation metadata |

---

## Abstract (Manuscript)

For a compact set $K \subset \mathbb{C}$, let $\gamma(K)$ denote its analytic capacity. We prove that $\gamma$ is submodular on finite families of pairwise disjoint closed disks: if $\overline{D}_1,\dots,\overline{D}_N$ are pairwise disjoint closed disks and $K_T := \bigcup_{j\in T}\overline{D}_j$, then

$$\gamma(K_{A\cup B}) + \gamma(K_{A\cap B}) \le \gamma(K_A) + \gamma(K_B) \qquad \text{for all } A, B \subset \{1,\dots,N\}.$$

Together with a theorem of Younsi and Ransford, this gives $\gamma(E\cup F) \le \gamma(E) + \gamma(F)$ for all compact sets $E, F \subset \mathbb{C}$, answering the subadditivity question for analytic capacity. The proof is based on the function $\Psi_\Omega = |q|^2 - |H|^2$ on a circle domain $\Omega$, where $q$ is the Garabedian function and $H$ is the Szegő kernel at infinity. We compute the derivative of $\Psi_\Omega$ with respect to the radii and show, using the Schottky double of $\Omega$, Fay's determinant formula for the Szegő kernel, and an inequality of Regev and Stephens-Davidowitz for Gaussian measures on lattices, that its kernel is nonnegative.

---

## Citation & License

- **Lean 4 formalization, scripts, and documentation:** Apache License 2.0 ([`LICENSE`](LICENSE)).
- **Manuscript (`subadditivity_analytic_capacity.tex`, `subadditivity_analytic_capacity.pdf`):** Copyright © 2026 Amar Deep Sarkar. All rights reserved for the manuscript text (not covered by the Apache 2.0 code license in `LICENSE`).
- See [`CITATION.cff`](CITATION.cff) for machine-readable citation metadata.
