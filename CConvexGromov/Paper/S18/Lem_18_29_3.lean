import CConvexGromov.Standard.HormanderExhaustion.Sublevel

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 18.29.3 (`lem:HE-defining`): regularized plurisubharmonic defining function

Helper lemma for `hormander-exhaustion`. The general statement and its proof are in
`CConvexGromov/Standard/HormanderExhaustion/Sublevel.lean` (`exists_regularized_defining_function`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Set
open scoped ContDiff

/-- [lem:HE-defining] For a continuous plurisubharmonic exhaustion `u` of a bounded open set `D`
and `c ∈ ℝ` there is a smooth `ρ`, negative on `{u ≤ c}`, with `ρ ≤ 0 ⇒ u ≤ c + 3/2` on
`{u < c + 2}`, with nonvanishing differential on `{ρ = 0} ∩ {u ≤ c + 2}`, and plurisubharmonic on
`{u < c + 2, ρ < 0}`. -/
theorem lem_18_29_3 {n : ℕ} {D : Set (Cn n)} {u : Cn n → ℝ} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hu : IsContinuousPSH D u)
    (hc : ∀ c : ℝ, IsCompact {z | z ∈ D ∧ u z ≤ c}) (c : ℝ) :
    ∃ ρ : Cn n → ℝ, ContDiff ℝ ∞ ρ ∧
      (∀ z ∈ D, u z ≤ c → ρ z < 0) ∧
      (∀ z ∈ D, u z < c + 2 → ρ z ≤ 0 → u z ≤ c + 3 / 2) ∧
      (∀ z ∈ D, u z ≤ c + 2 → ρ z = 0 → fderiv ℝ ρ z ≠ 0) ∧
      IsContinuousPSH {z | z ∈ D ∧ u z < c + 2 ∧ ρ z < 0} ρ :=
  Standard.HormanderExhaustion.exists_regularized_defining_function hD hb hu hc c

end CConvexGromov.Paper
