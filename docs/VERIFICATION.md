# Independent Verification Guide

This document explains how to independently build and verify the Lean 4 formalization in `AnalyticCapacitySubadditivity`, and records the verbatim output from a clean-clone verification pass on release `v1.0.0`.

## Prerequisites

- [elan](https://github.com/leanprover/elan) (Lean toolchain manager; automatically installs `leanprover/lean4:v4.35.0` from [`lean-toolchain`](../lean-toolchain))
- Python 3 (3.6 or newer)
- Internet access to fetch precompiled Mathlib `v4.35.0` `.olean` cache files via `lake exe cache get`

> **Important:** Do **not** run `lake update`. Both [`lakefile.toml`](../lakefile.toml) and [`lake-manifest.json`](../lake-manifest.json) are pinned to exact verified commits for Lean / Mathlib `v4.35.0`.

## Verification Commands

```bash
git clone https://github.com/amardeepsarkar/subadditivity-analytic-capacity.git
cd subadditivity-analytic-capacity
lake exe cache get
lake build
python3 scripts/check_axioms.py
lake env leanchecker --fresh AnalyticCapacitySubadditivity
```

What each step checks:

1. **`lake exe cache get`** downloads prebuilt Mathlib `v4.35.0` `.olean` artifacts matching `lake-manifest.json` (9,031 cache files).
2. **`lake build`** type-checks all 33 Lean files (62,667 lines) in `AnalyticCapacitySubadditivity` with `autoImplicit = false` and `relaxedAutoImplicit = false`.
3. **`python3 scripts/check_axioms.py`** performs:
   - a comment- and string-stripped scan of all 33 `.lean` files asserting **0** occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, and `debug.skipKernelTC`;
   - execution of `lake env lean scripts/verify.lean` asserting that every headline theorem, unconditionally discharged classical pillar, and non-vacuity check depends solely on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`.
4. **`lake env leanchecker --fresh AnalyticCapacitySubadditivity`** runs Lean's standalone external kernel checker in fresh mode across the full compiled environment (~8–10 minutes on a multi-core Linux workstation).

---

## Verbatim Clean-Staging Verification Log (`v1.0.0`, 2026-12-04)

Executed from a fresh staged copy with no pre-existing `.lake/` directory, fetching `mathlib4` commit `56a005855ea17e0b0958f73ec801ae140b0a1679` (`v4.35.0`) and its prebuilt cache from `https://cache.mathlib.org/mathlib4-master`.

### 1. `lake build` (3,311 jobs, exit code `0`)

```text
⚠ [3278/3311] Built AnalyticCapacitySubadditivity.Defs (3.5s)
⚠ [3279/3311] Built AnalyticCapacitySubadditivity.DiskOperator (3.8s)
⚠ [3280/3311] Built AnalyticCapacitySubadditivity.ComplexInfiniteProduct (3.9s)
⚠ [3281/3311] Built AnalyticCapacitySubadditivity.ThetaCharacteristics (4.6s)
✔ [3282/3311] Built AnalyticCapacitySubadditivity.ClassicalInterface (2.6s)
✔ [3283/3311] Built AnalyticCapacitySubadditivity.NucleationLimit (4.8s)
⚠ [3284/3311] Built AnalyticCapacitySubadditivity.OuterContinuity (4.9s)
⚠ [3285/3311] Built AnalyticCapacitySubadditivity.CirclePathAvoidance (5.4s)
⚠ [3286/3311] Built AnalyticCapacitySubadditivity.SchurAndWronskian (9.4s)
✔ [3287/3311] Built AnalyticCapacitySubadditivity.MonotonicityAndTelescoping (3.9s)
⚠ [3288/3311] Built AnalyticCapacitySubadditivity.CompactExtensions (3.5s)
⚠ [3289/3311] Built AnalyticCapacitySubadditivity.LatticeGaussianRSD (15s)
⚠ [3290/3311] Built AnalyticCapacitySubadditivity.TwoDiskUnconditional (17s)
⚠ [3291/3311] Built AnalyticCapacitySubadditivity.HilbertHardyLaurent (20s)
⚠ [3292/3311] Built AnalyticCapacitySubadditivity.PoissonSummationMultiDim (14s)
⚠ [3293/3311] Built AnalyticCapacitySubadditivity.BoundaryHopfWinding (4.7s)
⚠ [3294/3311] Built AnalyticCapacitySubadditivity.YounsiRansfordReduction (26s)
⚠ [3295/3311] Built AnalyticCapacitySubadditivity.SchottkyGroupCore (31s)
⚠ [3296/3311] Built AnalyticCapacitySubadditivity.ThetaHessianRealAnalytic (14s)
✔ [3297/3311] Built AnalyticCapacitySubadditivity.HilbertHadamardBridge (24s)
⚠ [3298/3311] Built AnalyticCapacitySubadditivity.GarabedianNonvanishing (19s)
✔ [3299/3311] Built AnalyticCapacitySubadditivity.SchifferHadamardCircle (23s)
⚠ [3300/3311] Built AnalyticCapacitySubadditivity.SchottkyHarmonicAndFay (10s)
⚠ [3301/3311] Built AnalyticCapacitySubadditivity.HardyLaurentRealAnalytic (18s)
⚠ [3302/3311] Built AnalyticCapacitySubadditivity.CircleHarmonicMeasures (29s)
✔ [3303/3311] Built AnalyticCapacitySubadditivity.RealAnalyticContinuationCore (1.9s)
⚠ [3304/3311] Built AnalyticCapacitySubadditivity.SchottkyFayAbstract (19s)
✔ [3305/3311] Built AnalyticCapacitySubadditivity.SchottkyFayBridge (7.3s)
✔ [3306/3311] Built AnalyticCapacitySubadditivity.SchottkyAbelMap (14s)
✔ [3307/3311] Built AnalyticCapacitySubadditivity.SchottkyPrimeFormCore (22s)
✔ [3308/3311] Built AnalyticCapacitySubadditivity.RealAnalyticFayContinuation (1.0s)
✔ [3309/3311] Built AnalyticCapacitySubadditivity.MainTheorem (2.2s)
✔ [3310/3311] Built AnalyticCapacitySubadditivity (1.6s)
Build completed successfully (3311 jobs).
real 138.37
user 1131.29
sys 29.27
```

*(Note: `⚠` indicators are informational Lean 4.35 module-system import notices from Mathlib; there are zero errors and zero `sorry` warnings.)*

### 2. `python3 scripts/check_axioms.py` (exit code `0`)

```text
[1/2] Source hygiene scan: checked 33 Lean files -> 0 forbidden hit(s).
  OK  AnalyticCapacitySubadditivity.constant_one_subadditivity_unconditional: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.strong_submodularity_disks_unconditional: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.constant_one_subadditivity_finset_unconditional: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.staticFayIdentity_unconditional: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.younsiRansfordTheorem71_unconditional: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.q_hl_ne_zero_unconditional: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.Psi_hl_pos_unconditional: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.analyticCapacity_eq_gamma_hl_unconditional: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.hasDerivAt_analyticCapacity_circle_unconditional: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.hasDerivAt_PsiCircle_radius_unconditional: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.Kw_hl_nonneg_of_staticFay: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.all_genus_boundary_kernel_nonneg: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.rsd_inequality: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.theta_log_hessian_sub_zero_nonneg: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.exists_ahlfors_function: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.analyticCapacity_outer_continuous: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.tendsto_analyticCapacity_union_closedBall: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.two_disk_strict_subadditivity_unconditional: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.analyticCapacity_nonneg: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.analyticCapacity_empty: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.analyticCapacity_closedBall: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.analyticCapacity_mono: ['Classical.choice', 'Quot.sound', 'propext']
  OK  AnalyticCapacitySubadditivity.analyticCapacity_finite_eq_zero: ['Classical.choice', 'Quot.sound', 'propext']
[2/2] Kernel axiom audit: verified 23 declarations -> 0 error(s).

ALL CHECKS PASSED: zero sorry, zero custom axioms, zero forbidden constructs.
```

### 3. `lake env leanchecker --fresh AnalyticCapacitySubadditivity` (exit code `0`)

```text
real 516.18
user 508.29
sys 6.87
```
