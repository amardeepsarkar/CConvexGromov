import CConvexGromov.Paper.S18.Lem_18_5
import CConvexGromov.Paper.S18.Lem_18_6_1
import CConvexGromov.Paper.S18.Lem_18_6_2

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzQuadrilaterals Set

/-- `[lem:R-morse]` Morse lemma for bi-Lipschitz paths: in a `δ₀`-hyperbolic geodesic metric
space `(S, d)`, for every `L ≥ 1` there exist `R₁, R₂ ≥ 0` such that for every `L`-bi-Lipschitz
curve `c : [a, b] → S` (`a ≤ b`) and every geodesic segment `σ` from `c a` to `c b`, every
point of `σ` lies within `R₁` of `c '' Icc a b` and every point of `c` on `Icc a b` lies within
`R₂` of `σ '' Icc 0 (d (c a) (c b))`. -/
theorem prop_18_6 {α : Type*} (S : Set α) (d : α → α → ℝ) {δ₀ : ℝ}
    (hδ : IsDeltaHyperbolicFor d S δ₀) (L : ℝ) (hL : 1 ≤ L) :
    ∃ R₁ R₂ : ℝ, 0 ≤ R₁ ∧ 0 ≤ R₂ ∧
      ∀ (c : ℝ → α) (a b : ℝ),
        a ≤ b → (∀ t ∈ Icc a b, c t ∈ S) →
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
          L⁻¹ * |s - t| ≤ d (c s) (c t) ∧ d (c s) (c t) ≤ L * |s - t|) →
        ∀ (σ : ℝ → α), IsGeodesicSegmentFor d S σ (c a) (c b) →
          (∀ u ∈ Icc 0 (d (c a) (c b)), ∃ s ∈ Icc a b, d (σ u) (c s) ≤ R₁) ∧
          (∀ s ∈ Icc a b, ∃ u ∈ Icc 0 (d (c a) (c b)), d (c s) (σ u) ≤ R₂) := by
  have hL₀ : 0 ≤ L := by linarith
  obtain ⟨R₁, hR₁, hnear₁⟩ := lem_18_6_1 S d hδ L L 0 hL₀ hL (le_rfl : (0 : ℝ) ≤ 0)
  refine ⟨R₁, L * L * (2 * R₁ + 0) + R₁, hR₁,
    add_nonneg (mul_nonneg (mul_nonneg hL₀ hL₀) (by linarith)) hR₁, ?_⟩
  intro c a b hab hmem hbilip σ hσ
  have hc : IsLipschitzCurveFor d S L c a b :=
    ⟨hab, hL₀, hmem, fun s hs t ht => (hbilip s hs t ht).2⟩
  have hlow : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, L⁻¹ * |s - t| - 0 ≤ d (c s) (c t) := by
    intro s hs t ht
    simpa only [sub_zero] using (hbilip s hs t ht).1
  have h₁ : ∀ u ∈ Icc 0 (d (c a) (c b)), ∃ s ∈ Icc a b, d (σ u) (c s) ≤ R₁ :=
    hnear₁ c a b hc hlow σ hσ
  exact ⟨h₁, fun s₀ hs₀ =>
    lem_18_6_2 hδ.isMetricOn hc hL (le_rfl : (0 : ℝ) ≤ 0) hR₁ hlow hσ h₁ hs₀⟩

end CConvexGromov.Paper
