import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Paper.S18.Lem_18_21_2
import CConvexGromov.Paper.S18.Lem_18_21_3
import CConvexGromov.Standard.GromovHyperbolic
import CConvexGromov.Standard.WzQuadrilaterals.Basic

/-!
# Proof of `CConvexGromov.Cited.wangZimmer_quadrilaterals`

Self-contained proof of `CConvexGromov.Cited.wangZimmer_quadrilaterals`.
-/

namespace CConvexGromov.Paper

open CConvexGromov

/-- [cite:thick-quadrilaterals] Wang–Zimmer (2024, Thm. 1.5, 1.6, 3.1) / Bridson–Haefliger
(1999, Thm. III.H.1.7): in a Gromov hyperbolic space `(S, d)`, for every `L ≥ 1` and
`C ≥ 0` there is a thinness constant `D₀ ≥ 0` such that every `(L, C)`-quasi-geodesic
quadrilateral is `D₀`-thin; consequently, quasi-geodesic quadrilaterals of unbounded
thickness obstruct Gromov hyperbolicity. Used in Proposition 4.8, Proposition 5.6, and
bi-Lipschitz/quasi-isometric invariance. -/
theorem thm_18_21 {α : Type*} (S : Set α) (d : α → α → ℝ)
    (hG : IsGromovHyperbolicFor d S) (L C : ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧
      ∀ (γ₁ γ₂ γ₃ γ₄ : ℝ → α) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ),
        IsQuasiGeodesicQuadFor d S L C γ₁ γ₂ γ₃ γ₄ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ →
        ∀ t ∈ Set.Icc a₁ b₁,
          (∃ s ∈ Set.Icc a₂ b₂, d (γ₁ t) (γ₂ s) ≤ D₀) ∨
          (∃ s ∈ Set.Icc a₃ b₃, d (γ₁ t) (γ₃ s) ≤ D₀) ∨
          (∃ s ∈ Set.Icc a₄ b₄, d (γ₁ t) (γ₄ s) ≤ D₀) := by
  obtain ⟨δ₀, hδ⟩ :=
    CConvexGromov.Standard.WzQuadrilaterals.isDeltaHyperbolicFor_of_isGromovHyperbolicFor hG
  have hm : IsMetricOn d S := hδ.isMetricOn
  have hgeo : IsGeodesicFor d S := hδ.isGeodesicFor
  have hδ₀ : 0 ≤ δ₀ := hδ.nonneg
  obtain ⟨Rstar, hRstar, hmorse⟩ := lem_18_21_2 S d hδ L C hL hC
  refine ⟨2 * Rstar + 2 * δ₀, by positivity, ?_⟩
  intro γ₁ γ₂ γ₃ γ₄ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ hQ t ht
  rcases hQ with ⟨hγ₁, hγ₂, hγ₃, hγ₄, he₁, he₂, he₃, he₄⟩
  have hx₁ : γ₁ a₁ ∈ S := hγ₁.2.2.2.1 a₁ ⟨le_rfl, hγ₁.1⟩
  have hx₂ : γ₂ a₂ ∈ S := hγ₂.2.2.2.1 a₂ ⟨le_rfl, hγ₂.1⟩
  have hx₃ : γ₃ a₃ ∈ S := hγ₃.2.2.2.1 a₃ ⟨le_rfl, hγ₃.1⟩
  have hx₄ : γ₄ a₄ ∈ S := hγ₄.2.2.2.1 a₄ ⟨le_rfl, hγ₄.1⟩
  obtain ⟨σ₁, hσ₁⟩ := hgeo.2 (γ₁ a₁) hx₁ (γ₁ b₁) (he₁.symm ▸ hx₂)
  obtain ⟨σ₂, hσ₂⟩ := hgeo.2 (γ₂ a₂) hx₂ (γ₂ b₂) (he₂.symm ▸ hx₃)
  obtain ⟨σ₃, hσ₃⟩ := hgeo.2 (γ₃ a₃) hx₃ (γ₃ b₃) (he₃.symm ▸ hx₄)
  obtain ⟨σ₄, hσ₄⟩ := hgeo.2 (γ₄ a₄) hx₄ (γ₄ b₄) (he₄.symm ▸ hx₁)
  obtain ⟨u, hu, htu⟩ := (hmorse γ₁ a₁ b₁ hγ₁ σ₁ hσ₁).2 t ht
  have hσ₁' : IsGeodesicSegmentFor d S σ₁ (γ₁ a₁) (γ₂ a₂) := he₁ ▸ hσ₁
  have hσ₂' : IsGeodesicSegmentFor d S σ₂ (γ₂ a₂) (γ₃ a₃) := he₂ ▸ hσ₂
  have hσ₃' : IsGeodesicSegmentFor d S σ₃ (γ₃ a₃) (γ₄ a₄) := he₃ ▸ hσ₃
  have hσ₄' : IsGeodesicSegmentFor d S σ₄ (γ₄ a₄) (γ₁ a₁) := he₄ ▸ hσ₄
  have hu' : u ∈ Set.Icc 0 (d (γ₁ a₁) (γ₂ a₂)) := he₁ ▸ hu
  have htS : γ₁ t ∈ S := hγ₁.2.2.2.1 t ht
  have huS : σ₁ u ∈ S := hσ₁.2.2.1 u hu
  rcases lem_18_21_3 hδ hx₁ hx₂ hx₃ hx₄ hσ₁' hσ₂' hσ₃' hσ₄' hu' with
    ⟨v, hv, huv⟩ | ⟨v, hv, huv⟩ | ⟨v, hv, huv⟩
  · left
    have hv_b : v ∈ Set.Icc 0 (d (γ₂ a₂) (γ₂ b₂)) := he₂.symm ▸ hv
    obtain ⟨s, hs, hvs⟩ := (hmorse γ₂ a₂ b₂ hγ₂ σ₂ hσ₂).1 v hv_b
    have hvS : σ₂ v ∈ S := hσ₂.2.2.1 v hv_b
    have hsS : γ₂ s ∈ S := hγ₂.2.2.2.1 s hs
    refine ⟨s, hs, ?_⟩
    have h1 := hm.triangle htS huS hsS
    have h2 := hm.triangle huS hvS hsS
    linarith
  · right; left
    have hv_b : v ∈ Set.Icc 0 (d (γ₃ a₃) (γ₃ b₃)) := he₃.symm ▸ hv
    obtain ⟨s, hs, hvs⟩ := (hmorse γ₃ a₃ b₃ hγ₃ σ₃ hσ₃).1 v hv_b
    have hvS : σ₃ v ∈ S := hσ₃.2.2.1 v hv_b
    have hsS : γ₃ s ∈ S := hγ₃.2.2.2.1 s hs
    refine ⟨s, hs, ?_⟩
    have h1 := hm.triangle htS huS hsS
    have h2 := hm.triangle huS hvS hsS
    linarith
  · right; right
    have hv_b : v ∈ Set.Icc 0 (d (γ₄ a₄) (γ₄ b₄)) := he₄.symm ▸ hv
    obtain ⟨s, hs, hvs⟩ := (hmorse γ₄ a₄ b₄ hγ₄ σ₄ hσ₄).1 v hv_b
    have hvS : σ₄ v ∈ S := hσ₄.2.2.1 v hv_b
    have hsS : γ₄ s ∈ S := hγ₄.2.2.2.1 s hs
    refine ⟨s, hs, ?_⟩
    have h1 := hm.triangle htS huS hsS
    have h2 := hm.triangle huS hvS hsS
    linarith

end CConvexGromov.Paper
