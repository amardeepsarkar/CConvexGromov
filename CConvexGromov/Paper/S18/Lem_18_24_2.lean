import CConvexGromov.Standard.Restriction.Domain

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 18.24.2 (`lem:R-tail`): the weight `W_D` and the distance to the complement

Helper lemma for `restriction`. The general statement and its proof are in
`CConvexGromov/Standard/Restriction/Domain.lean` (`Wfun_le_infDist`, from the tail integral
`lintegral_kern_tail` in `Basic.lean`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped ENNReal

/-- [lem:R-tail] For `s > 0` there is `C > 0`, depending only on `n` and `s`, such that
`W_D(x) ≤ C dist(x, Dᶜ)^{-2s}` for every set `D ⊂ ℂⁿ` and every `x` at positive distance from
`Dᶜ`. -/
theorem lem_18_24_2 (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Cn n)) (x : Cn n), 0 < Metric.infDist x Dᶜ →
      Standard.Restriction.Wfun D s x ≤
        ENNReal.ofReal (C * Metric.infDist x Dᶜ ^ (-(2 * s))) :=
  Standard.Restriction.Wfun_le_infDist n hs

end CConvexGromov.Paper

