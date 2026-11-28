import CConvexGromov.Standard.Restriction.Domain

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 18.24.4 (`lem:R-hardy-domain`): Hardy-type bound for `W_D` on a bounded Lipschitz domain

Helper lemma for `restriction`. The general statement and its proof are in
`CConvexGromov/Standard/Restriction/Domain.lean` (`lintegral_Wfun_le`), which uses
`Wfun_le_infDist` (Lemma 18.24.2) and `hardy_graph` (Lemma 18.24.3).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped ENNReal

/-- [lem:R-hardy-domain] Let `n ≥ 1`, `D ⊂ ℂⁿ` bounded and open with Lipschitz boundary,
`0 < s < 1/2`. There is `C > 0` such that for every measurable `F : ℂⁿ → ℂ`,
`∫_D |F|² W_D ≤ C (∫ |F|² + ∬ |F(x+z) - F(x)|² ‖z‖^{-(2n+2s)} dx dz)`. -/
theorem lem_18_24_4 {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)} (hb : Bornology.IsBounded D)
    (hDo : IsOpen D) (hL : HasLipschitzBoundary D) {s : ℝ} (hs : 0 < s ∧ s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Cn n → ℂ, Measurable F →
      ∫⁻ x in D, ‖F x‖ₑ ^ 2 * Standard.Restriction.Wfun D s x ≤
        ENNReal.ofReal C * ((∫⁻ x, ‖F x‖ₑ ^ 2) + Standard.Restriction.gagl s F) :=
  Standard.Restriction.lintegral_Wfun_le hn hb hDo hL hs

end CConvexGromov.Paper

