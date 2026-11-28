import CConvexGromov.Standard.HormanderExhaustion.RegularLevel

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 18.29.1 (`lem:HE-regular-level`): regular level after a small linear perturbation

Helper lemma for `hormander-exhaustion`. The general statement and its proof are in
`CConvexGromov/Standard/HormanderExhaustion/RegularLevel.lean` (`exists_regular_level`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Set
open scoped ContDiff

/-- [lem:HE-regular-level] For a `C²` function `w` on a finite-dimensional real normed space, a
compact set `K`, an interval `(s, t)` and `ε > 0` there are a continuous linear form `ℓ` with
`‖ℓ‖ < ε` and `c ∈ (s, t)` such that `d(w - ℓ) ≠ 0` at every point of `K ∩ {w - ℓ = c}`. -/
theorem lem_18_29_1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {w : E → ℝ} (hw : ContDiff ℝ 2 w) {K : Set E} (hK : IsCompact K)
    {s t ε : ℝ} (hst : s < t) (hε : 0 < ε) :
    ∃ ℓ : E →L[ℝ] ℝ, ‖ℓ‖ < ε ∧ ∃ c ∈ Ioo s t,
      ∀ z ∈ K, w z - ℓ z = c → fderiv ℝ w z ≠ ℓ :=
  Standard.HormanderExhaustion.exists_regular_level hw hK hst hε

end CConvexGromov.Paper
