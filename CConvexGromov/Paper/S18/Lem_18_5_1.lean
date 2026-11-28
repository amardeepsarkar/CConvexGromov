import CConvexGromov.Standard.WzQuadrilaterals.Basic

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzQuadrilaterals Set

/-- `[lem:R-dyadic-path]` Dyadic midpoint-tree path divergence: in a `δ₀`-hyperbolic geodesic
metric space `(S, d)`, for any `K`-Lipschitz curve `c : [a, b] → S`, any geodesic segment `σ`
from `c a` to `c b`, and any `N : ℕ` with `K * (b - a) ≤ 2 * (2 : ℝ) ^ N`, every point on `σ`
lies within `δ₀ * N + 1` of `c '' Icc a b`. -/
lemma lem_18_5_1 {α : Type*} {S : Set α} {d : α → α → ℝ} {δ₀ : ℝ}
    (hδ : IsDeltaHyperbolicFor d S δ₀) {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) {N : ℕ}
    (hlen : K * (b - a) ≤ 2 * (2 : ℝ) ^ N)
    {σ : ℝ → α} (hσ : IsGeodesicSegmentFor d S σ (c a) (c b))
    {t : ℝ} (ht : t ∈ Icc 0 (d (c a) (c b))) :
    ∃ s ∈ Icc a b, d (σ t) (c s) ≤ δ₀ * (N : ℝ) + 1 := by
  have hm : IsMetricOn d S := hδ.isMetricOn
  have hg : IsGeodesicFor d S := hδ.isGeodesicFor
  induction N generalizing a b σ t with
  | zero =>
    have hlen0 : K * (b - a) ≤ 2 := by simpa using hlen
    have hd2 : d (c a) (c b) ≤ 2 := hc.dist_endpoints_le.trans hlen0
    have hσt : σ t ∈ S := hσ.2.2.1 t ht
    rcases le_or_gt t 1 with ht1 | ht1
    · refine ⟨a, ⟨le_rfl, hc.1⟩, ?_⟩
      rw [hm.symm hσt hc.start_mem, hσ.dist_start ht]
      push_cast
      linarith
    · refine ⟨b, ⟨hc.1, le_rfl⟩, ?_⟩
      rw [hσ.dist_end ht]
      push_cast
      linarith
  | succ n ih =>
    let m : ℝ := (a + b) / 2
    have ham : a ≤ m := by dsimp [m]; linarith [hc.1]
    have hmb : m ≤ b := by dsimp [m]; linarith [hc.1]
    have hca : c a ∈ S := hc.start_mem
    have hcm : c m ∈ S := hc.2.2.1 m ⟨ham, hmb⟩
    have hcb : c b ∈ S := hc.end_mem
    have hσt : σ t ∈ S := hσ.2.2.1 t ht
    obtain ⟨σ₁, hσ₁⟩ := hg.2 (c a) hca (c m) hcm
    obtain ⟨σ₂, hσ₂⟩ := hg.2 (c m) hcm (c b) hcb
    rcases hδ.thin_midpoint hca hcm hcb hσ hσ₁ hσ₂ ht with ⟨u, hu, hdu⟩ | ⟨u, hu, hdu⟩
    · have hc₁ : IsLipschitzCurveFor d S K c a m := hc.subinterval le_rfl ham hmb
      have hlen₁ : K * (m - a) ≤ 2 * (2 : ℝ) ^ n := by
        have h1 : K * (b - a) = 2 * (K * (m - a)) := by dsimp [m]; ring
        have h2 : 2 * (2 : ℝ) ^ (n + 1) = 2 * (2 * (2 : ℝ) ^ n) := by rw [pow_succ]; ring
        linarith
      obtain ⟨s, hs, hds⟩ := ih hc₁ hlen₁ hσ₁ hu
      refine ⟨s, ⟨hs.1, hs.2.trans hmb⟩, ?_⟩
      have htri := hm.triangle hσt (hσ₁.2.2.1 u hu) (hc₁.2.2.1 s hs)
      push_cast
      linarith
    · have hc₂ : IsLipschitzCurveFor d S K c m b := hc.subinterval ham hmb le_rfl
      have hlen₂ : K * (b - m) ≤ 2 * (2 : ℝ) ^ n := by
        have h1 : K * (b - a) = 2 * (K * (b - m)) := by dsimp [m]; ring
        have h2 : 2 * (2 : ℝ) ^ (n + 1) = 2 * (2 * (2 : ℝ) ^ n) := by rw [pow_succ]; ring
        linarith
      obtain ⟨s, hs, hds⟩ := ih hc₂ hlen₂ hσ₂ hu
      refine ⟨s, ⟨ham.trans hs.1, hs.2⟩, ?_⟩
      have htri := hm.triangle hσt (hσ₂.2.2.1 u hu) (hc₂.2.2.1 s hs)
      push_cast
      linarith

end CConvexGromov.Paper
