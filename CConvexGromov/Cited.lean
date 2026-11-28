import CConvexGromov.Cited.NpzCaratheodory
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Cited.Dangelo
import CConvexGromov.Cited.BgntDiscs
import CConvexGromov.Cited.WzQuadrilaterals
import CConvexGromov.Cited.Hurwitz
import CConvexGromov.Cited.HopfRinow
import CConvexGromov.Cited.WzCollar
import CConvexGromov.Cited.SignedDistance
import CConvexGromov.Cited.NikolovAndreev
import CConvexGromov.Cited.Mkh
import CConvexGromov.Cited.HormanderExhaustion
import CConvexGromov.Cited.Gagliardo
import CConvexGromov.Cited.Restriction
import CConvexGromov.Cited.NpzBergmanKernel
import CConvexGromov.Cited.NpzBergmanMetric
import CConvexGromov.Cited.BergmanReproducing
import CConvexGromov.Cited.KohnNirenberg

/-!
# Cited results (aggregator)

Each external theorem cited in the paper lives in its own module under
`CConvexGromov/Cited/<Name>.lean` so that individual `CConvexGromov/Paper/` files import only
the results they use. Every theorem is proved in Lean 4 from Mathlib in `CConvexGromov/Paper/S18/`
or `CConvexGromov/Standard/` with zero custom axioms.
-/
