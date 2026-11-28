import CConvexGromov.Foundations.MetricGeometry

set_option autoImplicit false

/-!
# Gromov hyperbolicity: Morse lemma and quasi-isometry invariance from quadrilateral thinness

This file derives three standard results in coarse hyperbolic geometry (M. R. Bridson and
A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der Mathematischen
Wissenschaften 319, Springer, 1999, Chapter III.H) directly from thinness of `(L, C)`-quasi-geodesic
quadrilaterals, with zero custom axioms:

* `morse_of_quadrilaterals`: the Morse lemma (Bridson–Haefliger, Theorem III.H.1.7) bounding the
 distance from every point on an `(L, C)`-quasi-geodesic to a geodesic segment with the same
 endpoints, obtained by completing the pair into a quadrilateral with two degenerate zero-length
 sides.
* `gromov_of_quasiIsometricEmbedding`: pullback of Gromov hyperbolicity along any `(L, C)`
 quasi-isometric embedding from a geodesic space `(S₁, d₁)` into a Gromov hyperbolic space
 `(S₂, d₂)` satisfying `(L, C)`-quadrilateral thinness (Bridson–Haefliger, Theorem III.H.1.9).
* `gromov_of_biLipschitz_of_quadrilaterals`: bi-Lipschitz invariance of Gromov hyperbolicity for
 geodesic metrics on the same set `S`, matching `Cited.gromov_of_biLipschitz` once paired with
 `Cited.wangZimmer_quadrilaterals`.
-/

namespace CConvexGromov.Standard

open CConvexGromov Set

private lemma dist_nonneg_of_isMetricOn {α : Type*} {d : α → α → ℝ} {S : Set α}
    (hm : IsMetricOn d S) {x y : α} (hx : x ∈ S) (hy : y ∈ S) : 0 ≤ d x y := by
  rcases hm with ⟨hself, hsymm, _, htri⟩
  have h0 : 0 ≤ d x y + d y x := by
    have := htri x hx y hy x hx
    rwa [hself x hx] at this
  rw [hsymm y hy x hx] at h0
  linarith

/-- The Morse lemma from quasi-geodesic quadrilateral thinness (Bridson–Haefliger 1999,
Theorem III.H.1.7): if every `(L, C)`-quasi-geodesic quadrilateral in `(S, d)` is `D₀`-thin,
then every `(L, C)`-quasi-geodesic `γ : [a, b] → S` from `x` to `y` lies in the closed
`D₀`-neighbourhood of any geodesic segment `σ` from `x` to `y`. -/
theorem morse_of_quadrilaterals {α : Type*} (S : Set α) (d : α → α → ℝ)
    (hG : IsGromovHyperbolicFor d S) (L C : ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hquad : ∃ D₀ : ℝ, 0 ≤ D₀ ∧
      ∀ (γ₁ γ₂ γ₃ γ₄ : ℝ → α) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ),
        IsQuasiGeodesicQuadFor d S L C γ₁ γ₂ γ₃ γ₄ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ →
        ∀ t ∈ Set.Icc a₁ b₁,
          (∃ s ∈ Set.Icc a₂ b₂, d (γ₁ t) (γ₂ s) ≤ D₀) ∨
          (∃ s ∈ Set.Icc a₃ b₃, d (γ₁ t) (γ₃ s) ≤ D₀) ∨
          (∃ s ∈ Set.Icc a₄ b₄, d (γ₁ t) (γ₄ s) ≤ D₀)) :
    ∃ D₀ : ℝ, 0 ≤ D₀ ∧
      ∀ {x y : α}, x ∈ S → y ∈ S →
      ∀ (γ : ℝ → α) (a b : ℝ), IsQuasiGeodesicFor d S L C γ a b → γ a = x → γ b = y →
      ∀ (σ : ℝ → α), IsGeodesicSegmentFor d S σ x y →
      ∀ t ∈ Set.Icc a b, ∃ s ∈ Set.Icc 0 (d x y), d (γ t) (σ s) ≤ D₀ := by
  obtain ⟨D₀, hD₀, hq⟩ := hquad
  refine ⟨D₀, hD₀, ?_⟩
  intro x y hx hy γ a b hγ hγa hγb σ hσ t ht
  have hd_xy : 0 ≤ d x y := dist_nonneg_of_isMetricOn hG.1.1 hx hy
  have hL_inv_le : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  let σ_rev : ℝ → α := fun u => σ (d x y - u)
  have hσ_qg : IsQuasiGeodesicFor d S L C σ_rev 0 (d x y) := by
    refine ⟨hd_xy, hL, hC, ?_, ?_⟩
    · intro u hu
      exact hσ.2.2.1 (d x y - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    · intro u hu v hv
      have hu' : d x y - u ∈ Icc 0 (d x y) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      have hv' : d x y - v ∈ Icc 0 (d x y) := ⟨by linarith [hv.2], by linarith [hv.1]⟩
      have hiso : d (σ_rev u) (σ_rev v) = |u - v| := by
        have h := hσ.2.2.2 _ hu' _ hv'
        have heq : |(d x y - u) - (d x y - v)| = |u - v| := by
          rw [show (d x y - u) - (d x y - v) = -(u - v) by ring, abs_neg]
        dsimp only [σ_rev]
        rwa [heq] at h
      rw [hiso]
      refine ⟨?_, ?_⟩
      · have : L⁻¹ * |u - v| ≤ 1 * |u - v| := mul_le_mul_of_nonneg_right hL_inv_le (abs_nonneg _)
        linarith
      · have : 1 * |u - v| ≤ L * |u - v| := mul_le_mul_of_nonneg_right hL (abs_nonneg _)
        linarith
  have hconst_y : IsQuasiGeodesicFor d S L C (fun _ => y) 0 0 := by
    refine ⟨le_rfl, hL, hC, fun _ _ => hy, ?_⟩
    intro u hu v hv
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    have hv0 : v = 0 := le_antisymm hv.2 hv.1
    subst hu0 hv0
    rw [hG.1.1.1 y hy]
    simp [hC]
  have hconst_x : IsQuasiGeodesicFor d S L C (fun _ => x) 0 0 := by
    refine ⟨le_rfl, hL, hC, fun _ _ => hx, ?_⟩
    intro u hu v hv
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    have hv0 : v = 0 := le_antisymm hv.2 hv.1
    subst hu0 hv0
    rw [hG.1.1.1 x hx]
    simp [hC]
  have hQ : IsQuasiGeodesicQuadFor d S L C γ (fun _ => y) σ_rev (fun _ => x)
      a b 0 0 0 (d x y) 0 0 := by
    refine ⟨hγ, hconst_y, hσ_qg, hconst_x, hγb, ?_, ?_, hγa.symm⟩
    · simp [σ_rev, hσ.2.1]
    · simp [σ_rev, hσ.1]
  rcases hq _ _ _ _ _ _ _ _ _ _ _ _ hQ t ht with
    ⟨s, _, hsD⟩ | ⟨s, hs, hsD⟩ | ⟨s, _, hsD⟩
  · refine ⟨d x y, ⟨hd_xy, le_rfl⟩, ?_⟩
    simpa [hσ.2.1] using hsD
  · refine ⟨d x y - s, ⟨by linarith [hs.2], by linarith [hs.1]⟩, hsD⟩
  · refine ⟨0, ⟨le_rfl, hd_xy⟩, ?_⟩
    simpa [hσ.1] using hsD

/-- Quasi-isometry invariance of Gromov hyperbolicity (Bridson–Haefliger 1999,
Theorem III.H.1.9): if `(S₁, d₁)` is geodesic and `f : S₁ → S₂` is an `(L, C)`-quasi-isometric
embedding into a Gromov hyperbolic space `(S₂, d₂)` in which `(L, C)`-quasi-geodesic
quadrilaterals are uniformly thin, then `(S₁, d₁)` is Gromov hyperbolic. -/
theorem gromov_of_quasiIsometricEmbedding {α β : Type*}
    (S₁ : Set α) (d₁ : α → α → ℝ) (S₂ : Set β) (d₂ : β → β → ℝ)
    (f : α → β) (hf : Set.MapsTo f S₁ S₂)
    (L C : ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C)
    (hqi : ∀ x ∈ S₁, ∀ y ∈ S₁,
      L⁻¹ * d₁ x y - C ≤ d₂ (f x) (f y) ∧ d₂ (f x) (f y) ≤ L * d₁ x y + C)
    (hgeo₁ : IsGeodesicFor d₁ S₁)
    (hG₂ : IsGromovHyperbolicFor d₂ S₂)
    (hquad : ∃ D₀ : ℝ, 0 ≤ D₀ ∧
      ∀ (γ₁ γ₂ γ₃ γ₄ : ℝ → β) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ),
        IsQuasiGeodesicQuadFor d₂ S₂ L C γ₁ γ₂ γ₃ γ₄ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ →
        ∀ t ∈ Set.Icc a₁ b₁,
          (∃ s ∈ Set.Icc a₂ b₂, d₂ (γ₁ t) (γ₂ s) ≤ D₀) ∨
          (∃ s ∈ Set.Icc a₃ b₃, d₂ (γ₁ t) (γ₃ s) ≤ D₀) ∨
          (∃ s ∈ Set.Icc a₄ b₄, d₂ (γ₁ t) (γ₄ s) ≤ D₀)) :
    IsGromovHyperbolicFor d₁ S₁ := by
  obtain ⟨D₀, hD₀, hq⟩ := hquad
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  refine ⟨hgeo₁, L * (D₀ + C), by positivity, ?_⟩
  intro x hx y hy z hz γ₁ γ₂ γ₃ hγ₁ hγ₂ hγ₃ t ht
  have hd_zx : 0 ≤ d₁ z x := dist_nonneg_of_isMetricOn hgeo₁.1 hz hx
  have mk_qg : ∀ {u v : α} {γ : ℝ → α}, u ∈ S₁ → v ∈ S₁ → IsGeodesicSegmentFor d₁ S₁ γ u v →
      IsQuasiGeodesicFor d₂ S₂ L C (f ∘ γ) 0 (d₁ u v) := by
    intro u v γ hu hv ⟨_, _, hmem, hiso⟩
    refine ⟨dist_nonneg_of_isMetricOn hgeo₁.1 hu hv, hL, hC, ?_, ?_⟩
    · intro r hr
      exact hf (hmem r hr)
    · intro r hr s hs
      have hds := hiso r hr s hs
      have hqr := hqi (γ r) (hmem r hr) (γ s) (hmem s hs)
      simpa [Function.comp, hds] using hqr
  have hqg₄ : IsQuasiGeodesicFor d₂ S₂ L C (fun _ => f x) 0 0 := by
    refine ⟨le_rfl, hL, hC, fun _ _ => hf hx, ?_⟩
    intro r hr s hs
    have hr0 : r = 0 := le_antisymm hr.2 hr.1
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    subst hr0 hs0
    rw [hG₂.1.1.1 (f x) (hf hx)]
    simp [hC]
  have hQ : IsQuasiGeodesicQuadFor d₂ S₂ L C (f ∘ γ₁) (f ∘ γ₂) (f ∘ γ₃) (fun _ => f x)
      0 (d₁ x y) 0 (d₁ y z) 0 (d₁ z x) 0 0 := by
    refine ⟨mk_qg hx hy hγ₁, mk_qg hy hz hγ₂, mk_qg hz hx hγ₃, hqg₄, ?_, ?_, ?_, ?_⟩
    · simp [Function.comp, hγ₁.2.1, hγ₂.1]
    · simp [Function.comp, hγ₂.2.1, hγ₃.1]
    · simp [Function.comp, hγ₃.2.1]
    · simp [Function.comp, hγ₁.1]
  rcases hq _ _ _ _ _ _ _ _ _ _ _ _ hQ t ht with
    ⟨s, hs, hsD⟩ | ⟨s, hs, hsD⟩ | ⟨_, _, hsD⟩
  · left
    refine ⟨s, hs, ?_⟩
    dsimp only [Function.comp] at hsD
    have hlow := (hqi (γ₁ t) (hγ₁.2.2.1 t ht) (γ₂ s) (hγ₂.2.2.1 s hs)).1
    have h1 : L⁻¹ * d₁ (γ₁ t) (γ₂ s) ≤ D₀ + C := by linarith
    calc d₁ (γ₁ t) (γ₂ s) = L * (L⁻¹ * d₁ (γ₁ t) (γ₂ s)) := by field_simp
      _ ≤ L * (D₀ + C) := mul_le_mul_of_nonneg_left h1 hLpos.le
  · right
    refine ⟨s, hs, ?_⟩
    dsimp only [Function.comp] at hsD
    have hlow := (hqi (γ₁ t) (hγ₁.2.2.1 t ht) (γ₃ s) (hγ₃.2.2.1 s hs)).1
    have h1 : L⁻¹ * d₁ (γ₁ t) (γ₃ s) ≤ D₀ + C := by linarith
    calc d₁ (γ₁ t) (γ₃ s) = L * (L⁻¹ * d₁ (γ₁ t) (γ₃ s)) := by field_simp
      _ ≤ L * (D₀ + C) := mul_le_mul_of_nonneg_left h1 hLpos.le
  · right
    refine ⟨d₁ z x, ⟨hd_zx, le_rfl⟩, ?_⟩
    dsimp only [Function.comp] at hsD
    rw [hγ₃.2.1]
    have hlow := (hqi (γ₁ t) (hγ₁.2.2.1 t ht) x hx).1
    have h1 : L⁻¹ * d₁ (γ₁ t) x ≤ D₀ + C := by linarith
    calc d₁ (γ₁ t) x = L * (L⁻¹ * d₁ (γ₁ t) x) := by field_simp
      _ ≤ L * (D₀ + C) := mul_le_mul_of_nonneg_left h1 hLpos.le

/-- Bi-Lipschitz invariance of Gromov hyperbolicity (Bridson–Haefliger 1999, Theorem III.H.1.9;
blueprint Theorem `cite:qi-invariance`): Gromov hyperbolicity of a geodesic metric `d₁` on `S`
with thin quasi-geodesic quadrilaterals transfers to any bi-Lipschitz equivalent geodesic metric
`d₂` on `S`. -/
theorem gromov_of_biLipschitz_of_quadrilaterals {α : Type*} (S : Set α) (d₁ d₂ : α → α → ℝ)
    (hquad : ∀ (L C : ℝ), 1 ≤ L → 0 ≤ C →
      ∃ D₀ : ℝ, 0 ≤ D₀ ∧
        ∀ (γ₁ γ₂ γ₃ γ₄ : ℝ → α) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ),
          IsQuasiGeodesicQuadFor d₁ S L C γ₁ γ₂ γ₃ γ₄ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ →
          ∀ t ∈ Set.Icc a₁ b₁,
            (∃ s ∈ Set.Icc a₂ b₂, d₁ (γ₁ t) (γ₂ s) ≤ D₀) ∨
            (∃ s ∈ Set.Icc a₃ b₃, d₁ (γ₁ t) (γ₃ s) ≤ D₀) ∨
            (∃ s ∈ Set.Icc a₄ b₄, d₁ (γ₁ t) (γ₄ s) ≤ D₀))
    (h₁ : IsGeodesicFor d₁ S) (h₂ : IsGeodesicFor d₂ S) (hL : BiLipschitzEquivOn d₁ d₂ S)
    (hG : IsGromovHyperbolicFor d₁ S) : IsGromovHyperbolicFor d₂ S := by
  obtain ⟨L, hL1, hLb⟩ := hL
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  refine gromov_of_quasiIsometricEmbedding S d₂ S d₁ id (mapsTo_id S) L 0 hL1 le_rfl ?_ h₂
    ⟨h₁, hG.2⟩ (hquad L 0 hL1 le_rfl)
  intro x hx y hy
  obtain ⟨h21, h12⟩ := hLb x hx y hy
  refine ⟨?_, by simpa using h12⟩
  have : L⁻¹ * d₂ x y ≤ L⁻¹ * (L * d₁ x y) :=
    mul_le_mul_of_nonneg_left h21 (inv_nonneg.mpr hLpos.le)
  simpa [inv_mul_cancel_left₀ hLpos.ne'] using this

end CConvexGromov.Standard
