import CConvexGromov.Standard.HormanderExhaustion.Sublevel

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 18.29.4 (`lem:HE-sublevel-set`): sublevel set of a regular plurisubharmonic defining function

Helper lemma for `hormander-exhaustion`. The general statement and its proof are in
`CConvexGromov/Standard/HormanderExhaustion/Sublevel.lean` (`isPseudoconvex_hasSmoothBoundary_of_defining`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Set
open scoped ContDiff

/-- [lem:HE-sublevel-set] If `ρ` is smooth, plurisubharmonic on
`U = {z ∈ D | u z < M, ρ z < 0}`, has nonvanishing differential on its zero set in `{u ≤ M}`, and
`ρ ≤ 0` forces `u ≤ M' < M` on `{u < M}`, then `U` is pseudoconvex with smooth boundary and
`closure U ⊆ {u ≤ M'}`. -/
theorem lem_18_29_4 {n : ℕ} {D : Set (Cn n)} {u : Cn n → ℝ} {M M' : ℝ} (hD : IsOpen D)
    (hu : ContinuousOn u D) (hc : ∀ c : ℝ, IsCompact {z | z ∈ D ∧ u z ≤ c}) (hM : M' < M)
    {ρ : Cn n → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (h2 : ∀ z ∈ D, u z < M → ρ z ≤ 0 → u z ≤ M')
    (h3 : ∀ z ∈ D, u z ≤ M → ρ z = 0 → fderiv ℝ ρ z ≠ 0)
    (h4 : IsContinuousPSH {z | z ∈ D ∧ u z < M ∧ ρ z < 0} ρ) :
    IsPseudoconvex {z | z ∈ D ∧ u z < M ∧ ρ z < 0} ∧
      HasSmoothBoundary {z | z ∈ D ∧ u z < M ∧ ρ z < 0} ∧
      closure {z | z ∈ D ∧ u z < M ∧ ρ z < 0} ⊆ {z | z ∈ D ∧ u z ≤ M'} :=
  Standard.HormanderExhaustion.isPseudoconvex_hasSmoothBoundary_of_defining hD hu hc hM hρ h2 h3 h4

end CConvexGromov.Paper
