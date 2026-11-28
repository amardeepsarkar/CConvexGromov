import CConvexGromov.Standard.WzQuadrilaterals.Basic

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzQuadrilaterals Set

/-- `[lem:R-geodesic-quad-thin]` Every geodesic quadrilateral in a `δ₀`-hyperbolic geodesic
metric space `(S, d)` is `(2 * δ₀)`-thin: every point on the first side `σ₁` lies within `2 * δ₀`
of one of the other three sides `σ₂`, `σ₃`, `σ₄`. -/
lemma lem_18_21_3 {α : Type*} {S : Set α} {d : α → α → ℝ} {δ₀ : ℝ}
    (hδ : IsDeltaHyperbolicFor d S δ₀)
    {x₁ x₂ x₃ x₄ : α} (hx₁ : x₁ ∈ S) (hx₂ : x₂ ∈ S) (hx₃ : x₃ ∈ S) (hx₄ : x₄ ∈ S)
    {σ₁ σ₂ σ₃ σ₄ : ℝ → α}
    (hσ₁ : IsGeodesicSegmentFor d S σ₁ x₁ x₂)
    (hσ₂ : IsGeodesicSegmentFor d S σ₂ x₂ x₃)
    (hσ₃ : IsGeodesicSegmentFor d S σ₃ x₃ x₄)
    (hσ₄ : IsGeodesicSegmentFor d S σ₄ x₄ x₁)
    {u : ℝ} (hu : u ∈ Icc 0 (d x₁ x₂)) :
    (∃ v ∈ Icc 0 (d x₂ x₃), d (σ₁ u) (σ₂ v) ≤ 2 * δ₀) ∨
    (∃ v ∈ Icc 0 (d x₃ x₄), d (σ₁ u) (σ₃ v) ≤ 2 * δ₀) ∨
    (∃ v ∈ Icc 0 (d x₄ x₁), d (σ₁ u) (σ₄ v) ≤ 2 * δ₀) := by
  have hm : IsMetricOn d S := hδ.isMetricOn
  have hδ₀ : 0 ≤ δ₀ := hδ.nonneg
  obtain ⟨τ, hτ⟩ := hδ.1.2 x₃ hx₃ x₁ hx₁
  rcases hδ.2.2 x₁ hx₁ x₂ hx₂ x₃ hx₃ σ₁ σ₂ τ hσ₁ hσ₂ hτ u hu with
    ⟨v, hv, hdv⟩ | ⟨w, hw, hdw⟩
  · exact Or.inl ⟨v, hv, by linarith⟩
  · rcases hδ.thin_midpoint hx₃ hx₄ hx₁ hτ hσ₃ hσ₄ hw with ⟨v, hv, hdv⟩ | ⟨v, hv, hdv⟩
    · have htri := hm.triangle (hσ₁.2.2.1 u hu) (hτ.2.2.1 w hw) (hσ₃.2.2.1 v hv)
      exact Or.inr (Or.inl ⟨v, hv, by linarith⟩)
    · have htri := hm.triangle (hσ₁.2.2.1 u hu) (hτ.2.2.1 w hw) (hσ₄.2.2.1 v hv)
      exact Or.inr (Or.inr ⟨v, hv, by linarith⟩)

end CConvexGromov.Paper
