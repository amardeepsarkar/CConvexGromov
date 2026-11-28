import CConvexGromov.Standard.Restriction.Split

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 18.24.1 (`lem:R-split`): the Gagliardo integral of the zero extension

Helper lemma for `restriction`. The general statement and its proof are in
`CConvexGromov/Standard/Restriction/Split.lean`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped ENNReal

/-- [lem:R-split] For a measurable set `D ⊂ ℂⁿ` and a measurable `F : ℂⁿ → ℂ`, the Gagliardo
double integral of the zero extension `1_D F` is at most that of `F` plus `2 ∫_D |F|² W_D`, where
`W_D(x) = ∫_{x + z ∉ D} ‖z‖^{-(2n+2s)} dz`. -/
theorem lem_18_24_1 {n : ℕ} {D : Set (Cn n)} (hD : MeasurableSet D) (s : ℝ) {F : Cn n → ℂ}
    (hF : Measurable F) :
    Standard.Restriction.gagl s (D.indicator F) ≤
      Standard.Restriction.gagl s F +
        2 * ∫⁻ x in D, ‖F x‖ₑ ^ 2 * Standard.Restriction.Wfun D s x :=
  Standard.Restriction.gagl_indicator_le hD s hF

end CConvexGromov.Paper

