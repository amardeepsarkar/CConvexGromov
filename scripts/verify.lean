import CConvexGromov

/-!
# CConvexGromov — Independent Axiom Verification Entry Point

Run with:
```bash
lake env lean scripts/verify.lean
```
Every declaration below must report only subsets of the three standard Lean 4 axioms:
`[propext, Classical.choice, Quot.sound]`.
-/

-- Headline theorems (Section 1)
#print axioms CConvexGromov.Paper.thm_1_1
#print axioms CConvexGromov.Paper.thm_1_4
#print axioms CConvexGromov.Paper.thm_1_5
#print axioms CConvexGromov.Paper.thm_1_6

-- Key structural theorems and corollaries across Parts I–III
#print axioms CConvexGromov.Paper.thm_4_1
#print axioms CConvexGromov.Paper.thm_6_1
#print axioms CConvexGromov.Paper.cor_6_14
#print axioms CConvexGromov.Paper.cor_6_15
#print axioms CConvexGromov.Paper.thm_13_1
#print axioms CConvexGromov.Paper.thm_15_5
#print axioms CConvexGromov.Paper.cor_16_3
#print axioms CConvexGromov.Paper.cor_16_6
#print axioms CConvexGromov.Paper.thm_17_3
#print axioms CConvexGromov.Paper.cor_17_8
#print axioms CConvexGromov.Paper.cor_17_10

-- All 19 discharged classical and literature pillars (CConvexGromov/Cited/)
#print axioms CConvexGromov.Cited.cconvex_hasComplexSupports
#print axioms CConvexGromov.Cited.bergmanKernel_reproducing
#print axioms CConvexGromov.Cited.bgnt_noAffineDisc
#print axioms CConvexGromov.Cited.definingFunction_order_independent
#print axioms CConvexGromov.Cited.gagliardo_equiv
#print axioms CConvexGromov.Cited.hopfRinow
#print axioms CConvexGromov.Cited.hormander_smooth_pseudoconvex_exhaustion
#print axioms CConvexGromov.Cited.hurwitz
#print axioms CConvexGromov.Cited.kohnNirenberg
#print axioms CConvexGromov.Cited.morreyKohnHormander
#print axioms CConvexGromov.Cited.nikolovAndreev_dini
#print axioms CConvexGromov.Cited.npz_bergmanKernel_lower
#print axioms CConvexGromov.Cited.npz_bergmanMetric_equiv
#print axioms CConvexGromov.Cited.npz_caratheodory_lower
#print axioms CConvexGromov.Cited.restriction_zeroExtension
#print axioms CConvexGromov.Cited.signedDist_contDiff
#print axioms CConvexGromov.Cited.wangZimmer_expandingCollar
#print axioms CConvexGromov.Cited.wangZimmer_quadrilaterals
#print axioms CConvexGromov.Cited.gromov_of_biLipschitz

-- Non-vacuity sanity checks on the unit ball and unit disc
#print axioms CConvexGromov.Sanity.ball_isCConvex
#print axioms CConvexGromov.Sanity.ball_hasSmoothBoundary
#print axioms CConvexGromov.Sanity.ball_oneType
#print axioms CConvexGromov.Sanity.ball_isFiniteType
#print axioms CConvexGromov.Sanity.disc_kobayashiDist
