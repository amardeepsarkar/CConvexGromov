import CConvexGromov.Paper.S18.Lem_18_6_1
import CConvexGromov.Paper.S18.Lem_18_6_2
import CConvexGromov.Paper.S18.Lem_18_21_1

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzQuadrilaterals Set

/-- `[lem:R-qg-morse]` Two-sided Morse stability for rough `(L, C)`-quasi-geodesics
(Bridson–Haefliger 1999, Theorem III.H.1.7): in a `δ₀`-hyperbolic geodesic metric space `(S, d)`,
for every `L ≥ 1` and `C ≥ 0` there is `R_* ≥ 0` such that every `(L, C)`-quasi-geodesic `γ` on
`[a, b]` and every geodesic segment `σ` from `γ a` to `γ b` lie within Hausdorff distance `R_*`
of each other. -/
lemma lem_18_21_2 {α : Type*} (S : Set α) (d : α → α → ℝ) {δ₀ : ℝ}
    (hδ : IsDeltaHyperbolicFor d S δ₀) (L C : ℝ) (hL : 1 ≤ L) (hC : 0 ≤ C) :
    ∃ Rstar : ℝ, 0 ≤ Rstar ∧
      ∀ (γ : ℝ → α) (a b : ℝ),
        IsQuasiGeodesicFor d S L C γ a b →
        ∀ (σ : ℝ → α), IsGeodesicSegmentFor d S σ (γ a) (γ b) →
          (∀ u ∈ Icc 0 (d (γ a) (γ b)), ∃ s ∈ Icc a b, d (σ u) (γ s) ≤ Rstar) ∧
          (∀ s ∈ Icc a b, ∃ u ∈ Icc 0 (d (γ a) (γ b)), d (γ s) (σ u) ≤ Rstar) := by
  have hgeo : IsGeodesicFor d S := hδ.isGeodesicFor
  have hm : IsMetricOn d S := hδ.isMetricOn
  set K : ℝ := L + C
  set B : ℝ := 8 * L + 7 * C
  have hK : 0 ≤ K := by linarith
  have hB : 0 ≤ B := by linarith
  obtain ⟨R₁, hR₁, hmorse₁⟩ := lem_18_6_1 S d hδ K L B hK hL hB
  set R₂ : ℝ := K * L * (2 * R₁ + B) + R₁
  set Rstar : ℝ := max (L + C) (max R₁ R₂ + (4 * L + 3 * C))
  have hRstar : 0 ≤ Rstar := le_trans hK (le_max_left _ _)
  have hLC_le : L + C ≤ Rstar := le_max_left _ _
  have hR₁_le : R₁ + (4 * L + 3 * C) ≤ Rstar := by
    have h1 : R₁ ≤ max R₁ R₂ := le_max_left R₁ R₂
    have h2 : max R₁ R₂ + (4 * L + 3 * C) ≤ Rstar := le_max_right _ _
    linarith
  have hR₂_le : R₂ + (4 * L + 3 * C) ≤ Rstar := by
    have h1 : R₂ ≤ max R₁ R₂ := le_max_right R₁ R₂
    have h2 : max R₁ R₂ + (4 * L + 3 * C) ≤ Rstar := le_max_right _ _
    linarith
  refine ⟨Rstar, hRstar, fun γ a b hγ σ hσ => ?_⟩
  rcases lt_or_ge (b - a) 1 with hshort | hlong
  · have hab : a ≤ b := hγ.1
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
    have haS : γ a ∈ S := hγ.2.2.2.1 a ha_mem
    have hbS : γ b ∈ S := hγ.2.2.2.1 b hb_mem
    have hd_ab : d (γ a) (γ b) ≤ L + C := by
      have h := (hγ.2.2.2.2 a ha_mem b hb_mem).2
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at h
      have hL_mul : L * (b - a) ≤ L * 1 := mul_le_mul_of_nonneg_left hshort.le (by linarith)
      linarith
    refine ⟨fun u hu => ?_, fun s hs => ?_⟩
    · have huS : σ u ∈ S := hσ.2.2.1 u hu
      refine ⟨a, ha_mem, ?_⟩
      rw [hm.symm huS haS, IsGeodesicSegmentFor.dist_start hσ hu]
      exact hu.2.trans (hd_ab.trans hLC_le)
    · have h0_mem : (0 : ℝ) ∈ Icc 0 (d (γ a) (γ b)) := ⟨le_rfl, hm.nonneg haS hbS⟩
      refine ⟨0, h0_mem, ?_⟩
      rw [hσ.1]
      have h := (hγ.2.2.2.2 s hs a ha_mem).2
      rw [abs_of_nonneg (sub_nonneg.mpr hs.1)] at h
      have hsa_le : s - a ≤ 1 := by linarith [hs.2]
      have hL_mul : L * (s - a) ≤ L * 1 := mul_le_mul_of_nonneg_left hsa_le (by linarith)
      linarith
  · obtain ⟨c, hca, hcb, hclip, hd_tame, hlow⟩ := lem_18_21_1 hgeo hγ hlong
    have hσ_c : IsGeodesicSegmentFor d S σ (c a) (c b) := by rwa [hca, hcb]
    have hnear₁ : ∀ u ∈ Icc 0 (d (c a) (c b)), ∃ s ∈ Icc a b, d (σ u) (c s) ≤ R₁ :=
      hmorse₁ c a b hclip hlow σ hσ_c
    refine ⟨fun u hu => ?_, fun s hs => ?_⟩
    · have hu_c : u ∈ Icc 0 (d (c a) (c b)) := by rwa [hca, hcb]
      obtain ⟨s, hs, hus⟩ := hnear₁ u hu_c
      refine ⟨s, hs, ?_⟩
      have huS : σ u ∈ S := hσ.2.2.1 u hu
      have hcsS : c s ∈ S := hclip.2.2.1 s hs
      have hγsS : γ s ∈ S := hγ.2.2.2.1 s hs
      have htri : d (σ u) (γ s) ≤ d (σ u) (c s) + d (c s) (γ s) := hm.triangle huS hcsS hγsS
      have hsym : d (c s) (γ s) = d (γ s) (c s) := hm.symm hcsS hγsS
      have hds : d (γ s) (c s) ≤ 4 * L + 3 * C := hd_tame s hs
      linarith
    · obtain ⟨u, hu_c, hsu⟩ := lem_18_6_2 hm hclip hL hB hR₁ hlow hσ_c hnear₁ hs
      have hu : u ∈ Icc 0 (d (γ a) (γ b)) := by rwa [← hca, ← hcb]
      refine ⟨u, hu, ?_⟩
      have hγsS : γ s ∈ S := hγ.2.2.2.1 s hs
      have hcsS : c s ∈ S := hclip.2.2.1 s hs
      have huS : σ u ∈ S := hσ.2.2.1 u hu
      have htri : d (γ s) (σ u) ≤ d (γ s) (c s) + d (c s) (σ u) := hm.triangle hγsS hcsS huS
      have hds : d (γ s) (c s) ≤ 4 * L + 3 * C := hd_tame s hs
      have hsu' : d (c s) (σ u) ≤ R₂ := hsu
      linarith

end CConvexGromov.Paper
