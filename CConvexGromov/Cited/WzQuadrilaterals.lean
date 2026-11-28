import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Paper.S18.Thm_18_21
import CConvexGromov.Standard.GromovHyperbolic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov

/-- [cite:thick-quadrilaterals] Wang–Zimmer (2024, Thm. 1.5, 1.6, 3.1) / Bridson–Haefliger
(1999, Thm. III.H.1.7): in a Gromov hyperbolic space `(S, d)`, for every `L ≥ 1` and
`C ≥ 0` there is a thinness constant `D₀ ≥ 0` such that every `(L, C)`-quasi-geodesic
quadrilateral is `D₀`-thin; consequently, quasi-geodesic quadrilaterals of unbounded
thickness obstruct Gromov hyperbolicity. Used in Proposition 4.8, Proposition 5.6, and
bi-Lipschitz/quasi-isometric invariance. -/
theorem wangZimmer_quadrilaterals {α : Type*} (S : Set α) (d : α → α → ℝ)
    (hG : IsGromovHyperbolicFor d S) (L C : ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧
      ∀ (γ₁ γ₂ γ₃ γ₄ : ℝ → α) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ),
        IsQuasiGeodesicQuadFor d S L C γ₁ γ₂ γ₃ γ₄ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ →
        ∀ t ∈ Set.Icc a₁ b₁,
          (∃ s ∈ Set.Icc a₂ b₂, d (γ₁ t) (γ₂ s) ≤ D₀) ∨
          (∃ s ∈ Set.Icc a₃ b₃, d (γ₁ t) (γ₃ s) ≤ D₀) ∨
          (∃ s ∈ Set.Icc a₄ b₄, d (γ₁ t) (γ₄ s) ≤ D₀) :=
  CConvexGromov.Paper.thm_18_21 S d hG L C hL hC

/-- [cite:qi-invariance] Bridson–Haefliger (1999, Thm. III.H.1.9), now proved directly
from `Standard.gromov_of_biLipschitz_of_quadrilaterals` and `wangZimmer_quadrilaterals`:
Gromov hyperbolicity of a geodesic metric passes to any bi-Lipschitz equivalent geodesic
metric on the same set. -/
theorem gromov_of_biLipschitz {α : Type*} (S : Set α) (d₁ d₂ : α → α → ℝ)
    (h₁ : IsGeodesicFor d₁ S) (h₂ : IsGeodesicFor d₂ S) (hL : BiLipschitzEquivOn d₁ d₂ S)
    (hG : IsGromovHyperbolicFor d₁ S) : IsGromovHyperbolicFor d₂ S :=
  Standard.gromov_of_biLipschitz_of_quadrilaterals S d₁ d₂
    (wangZimmer_quadrilaterals S d₁ hG) h₁ h₂ hL hG

end CConvexGromov.Cited
