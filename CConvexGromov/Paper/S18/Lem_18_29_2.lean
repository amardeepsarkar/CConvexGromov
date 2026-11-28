import CConvexGromov.Standard.HormanderExhaustion.Mollify

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 18.29.2 (`lem:HE-mollify`): mollification keeps averaged inequalities

Helper lemma for `hormander-exhaustion`. The general statement and its proof are in
`CConvexGromov/Standard/HormanderExhaustion/Mollify.lean` (`contDiff_mollify, dist_mollify_le, mollify_le_integral`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Set
open scoped ContDiff

/-- [lem:HE-mollify] The mollification `mollify μ φ v = φ.normed μ ⋆ v` of a continuous function
is smooth, is within `η` of `v` if `v` oscillates at most `η` at scale `φ.rOut`, and inherits
every averaged inequality `v (a - y) ≤ C ∫_α^β v (γ θ - y) dθ` valid for all `‖y‖ < φ.rOut`. -/
theorem lem_18_29_2 {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    {φ : ContDiffBump (0 : G)} {v : G → ℝ} (hv : Continuous v) :
    ContDiff ℝ ∞ (Standard.HormanderExhaustion.mollify μ φ v) ∧
    (∀ η : ℝ, (∀ x y, dist x y < φ.rOut → dist (v x) (v y) ≤ η) →
      ∀ x, dist (Standard.HormanderExhaustion.mollify μ φ v x) (v x) ≤ η) ∧
    (∀ (γ : ℝ → G), Continuous γ → ∀ (a : G) (α β C : ℝ), α ≤ β →
      (∀ y, ‖y‖ < φ.rOut → v (a - y) ≤ C * ∫ θ in α..β, v (γ θ - y)) →
      Standard.HormanderExhaustion.mollify μ φ v a ≤
        C * ∫ θ in α..β, Standard.HormanderExhaustion.mollify μ φ v (γ θ)) :=
  ⟨Standard.HormanderExhaustion.contDiff_mollify hv,
    fun _ h x => Standard.HormanderExhaustion.dist_mollify_le hv h x,
    fun _ hγ _ _ _ _ hαβ h => Standard.HormanderExhaustion.mollify_le_integral hv hγ hαβ h⟩

end CConvexGromov.Paper
