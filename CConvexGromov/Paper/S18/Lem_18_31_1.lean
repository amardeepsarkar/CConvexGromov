import CConvexGromov.Foundations.Basic
import CConvexGromov.Standard.BergmanReproducing.SeveralComplex

/-!
# Lemma 18.31.1 (`lem:R-several-complex`)

Holomorphic maps of several complex variables with values in a Banach space are smooth.
The general statements (Cauchy and Taylor estimates, uniform limits, holomorphy of directional
derivatives, weak-to-strong holomorphy of operator families) are in
`CConvexGromov/Standard/BergmanReproducing/SeveralComplex.lean`.
-/

namespace CConvexGromov.Paper

open CConvexGromov
open CConvexGromov.Standard.BergmanReproducing
open scoped ContDiff

/-- [lem:R-several-complex] A holomorphic map from an open subset of `ℂⁿ` to a complex Banach
space is `C^∞`. -/
theorem lem_18_31_1 {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {U : Set (Cn n)} (hU : IsOpen U) {f : Cn n → F} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ ∞ f U :=
  contDiffOn_infty_of_differentiableOn hU hf

end CConvexGromov.Paper

