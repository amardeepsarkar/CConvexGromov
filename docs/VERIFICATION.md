# Independent Verification Guide

This document records the exact commands and expected results to independently verify the `CConvexGromov` Lean 4 library from a clean clone.

## 1. Environment & Pinned Dependencies

- **Lean toolchain:** `leanprover/lean4:v4.34.1` ([`lean-toolchain`](../lean-toolchain))
- **Mathlib:** `v4.34.1` (`d13f23b723b8a846827a245b89c10fc7d3f11612`)

All package revisions are pinned in [`lakefile.toml`](../lakefile.toml) and [`lake-manifest.json`](../lake-manifest.json). **Do not run `lake update`.**

## 2. Clean Build from Scratch

```bash
git clone https://github.com/amardeepsarkar/CConvexGromov.git
cd CConvexGromov
lake exe cache get    # fetches precompiled Mathlib (~2 min)
lake build            # compiles all 498 CConvexGromov modules
```

*Disk & RAM notes:* A clean build with Mathlib cache requires ~9 GB disk space in `.lake/`. On 16–32 GB machines, `lake build -j 4` keeps peak memory comfortably below 16 GB across large analytic files (`Cor_16_6.lean`, `Thm_1_4.lean`, `Prop_12_2.lean`, `Lem_18_27_*.lean`).

## 3. Axiom & Source Hygiene Audit

Run the automated audit script:

```bash
python3 scripts/check_axioms.py
```

This performs two independent checks:
1. Scans all 498 Lean files (`CConvexGromov.lean` + `CConvexGromov/**/*.lean`, stripped of comments and strings) and asserts **0 occurrences** of `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `@[extern]`, `unsafe`, and `debug.skipKernelTC`.
2. Executes `lake env lean scripts/verify.lean` and verifies that every headline theorem, key structural result, all 19 discharged cited pillars, and all sanity checks report only subsets of `[propext, Classical.choice, Quot.sound]`.

## 4. Full Independent Kernel Replay (`leanchecker`)

To replay every compiled `.olean` module (Lean core, Mathlib, and all 498 `CConvexGromov` modules) into a fresh kernel environment without trusting any metaprogramming or build cache:

```bash
lake env leanchecker --fresh CConvexGromov
```

## 5. Verified Release Build & Audit Output (`v1.0.0`)

Verified on a clean build of release `v1.0.0` (Lean `v4.34.1`, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`):

- `lake exe cache get`: restored 8,908 Mathlib cache files (`Completed successfully in 9788 ms!`).
- `lake build`: `Build completed successfully (3970 jobs).` (0 errors across all 498 `CConvexGromov` modules; ~6 min wall time on 32 cores).
- `python3 scripts/check_axioms.py`:

```text
[1/2] Source hygiene scan: checked 498 Lean files -> 0 forbidden hit(s).
  OK  CConvexGromov.Paper.thm_1_1: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.thm_1_4: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.thm_1_5: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.thm_1_6: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.thm_4_1: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.thm_6_1: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.cor_6_14: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.cor_6_15: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.thm_13_1: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.thm_15_5: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.cor_16_3: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.cor_16_6: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.thm_17_3: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.cor_17_8: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Paper.cor_17_10: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.cconvex_hasComplexSupports: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.bergmanKernel_reproducing: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.bgnt_noAffineDisc: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.definingFunction_order_independent: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.gagliardo_equiv: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.hopfRinow: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.hormander_smooth_pseudoconvex_exhaustion: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.hurwitz: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.kohnNirenberg: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.morreyKohnHormander: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.nikolovAndreev_dini: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.npz_bergmanKernel_lower: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.npz_bergmanMetric_equiv: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.npz_caratheodory_lower: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.restriction_zeroExtension: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.signedDist_contDiff: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.wangZimmer_expandingCollar: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.wangZimmer_quadrilaterals: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Cited.gromov_of_biLipschitz: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Sanity.ball_isCConvex: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Sanity.ball_hasSmoothBoundary: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Sanity.ball_oneType: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Sanity.ball_isFiniteType: ['Classical.choice', 'Quot.sound', 'propext']
  OK  CConvexGromov.Sanity.disc_kobayashiDist: ['Classical.choice', 'Quot.sound', 'propext']
[2/2] Kernel axiom audit: verified 39 declarations -> 0 error(s).

ALL CHECKS PASSED: zero sorry, zero custom axioms, zero forbidden constructs.
```
