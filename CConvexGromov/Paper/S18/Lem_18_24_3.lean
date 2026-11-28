import CConvexGromov.Standard.Restriction.HardyMain

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 18.24.3 (`lem:R-hardy-graph`): fractional Hardy inequality above a Lipschitz graph

Helper lemma for `restriction`. The general statement and its proof are in
`CConvexGromov/Standard/Restriction/HardyMain.lean` (with `Hardy.lean`, `Dyadic.lean`, `Basic.lean`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped ENNReal

/-- [lem:R-hardy-graph] Let `0 < s < 1/2` and `L ≥ 3`. There is `C > 0`, depending only on
`n`, `s`, `L`, such that for every unit vector `e`, every measurable `h : ℂⁿ → ℝ` that is
`L`-Lipschitz and satisfies `h (x + t e) = h x + t`, and every measurable `F : ℂⁿ → ℂ`,
`∫_{h > 0} |F|² h^{-2s} ≤ C (∫ |F|² + ∬ |F(x+z) - F(x)|² ‖z‖^{-(2n+2s)} dx dz)`. -/
theorem lem_18_24_3 (n : ℕ) {s : ℝ} (hs : 0 < s ∧ s < 1 / 2) {L : ℝ} (hL : 3 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : Cn n → ℝ) (e : Cn n), Measurable h → ‖e‖ = 1 →
      (∀ x y, |h x - h y| ≤ L * ‖x - y‖) →
      (∀ (x : Cn n) (t : ℝ), h (x + t • e) = h x + t) →
      ∀ F : Cn n → ℂ, Measurable F →
        ∫⁻ x in {x | 0 < h x}, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s)))
          ≤ ENNReal.ofReal C * ((∫⁻ x, ‖F x‖ₑ ^ 2) + Standard.Restriction.gagl s F) :=
  Standard.Restriction.hardy_graph n hs hL

end CConvexGromov.Paper

