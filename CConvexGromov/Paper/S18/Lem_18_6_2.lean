import CConvexGromov.Standard.WzQuadrilaterals.Basic

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzQuadrilaterals Set

/-- `[lem:R-morse-path]` Coarse Lipschitz Morse lemma, Part 2 (path near geodesic): if `(S, d)`
is a metric space, `c : [a, b] → S` is `K`-Lipschitz and satisfies
`L⁻¹ * |s - t| - B ≤ d (c s) (c t)` on `Icc a b` (`1 ≤ L`, `0 ≤ B`), and `σ` is a geodesic
segment from `c a` to `c b` whose points all lie within `R₁ ≥ 0` of `c '' Icc a b`, then every
point of `c` on `Icc a b` lies within `K * L * (2 * R₁ + B) + R₁` of `σ`. -/
lemma lem_18_6_2 {α : Type*} {S : Set α} {d : α → α → ℝ}
    (hm : IsMetricOn d S) {K L B R₁ a b : ℝ} {c σ : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) (hL : 1 ≤ L) (hB : 0 ≤ B) (hR₁ : 0 ≤ R₁)
    (hlow : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, L⁻¹ * |s - t| - B ≤ d (c s) (c t))
    (hσ : IsGeodesicSegmentFor d S σ (c a) (c b))
    (hnear : ∀ u ∈ Icc 0 (d (c a) (c b)), ∃ s ∈ Icc a b, d (σ u) (c s) ≤ R₁)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Icc a b) :
    ∃ u ∈ Icc 0 (d (c a) (c b)), d (c s₀) (σ u) ≤ K * L * (2 * R₁ + B) + R₁ := by
  have hK : 0 ≤ K := hc.2.1
  have hL_pos : 0 < L := by linarith
  have hca : c a ∈ S := hc.start_mem
  have hcb : c b ∈ S := hc.end_mem
  have hT_nn : 0 ≤ d (c a) (c b) := hm.nonneg hca hcb
  have hσ_lip : IsLipschitzCurveFor d S 1 σ 0 (d (c a) (c b)) :=
    IsGeodesicSegmentFor.isLipschitzCurveFor hm hca hcb hσ
  let g : ℝ → ℝ := fun s => minDistToCurve d σ 0 (d (c a) (c b)) (c s)
  have hg_cont : ContinuousOn g (Icc a b) :=
    continuousOn_minDistToCurve_comp hm hσ_lip hc
  rcases le_or_gt (g s₀) R₁ with hg0 | hg0
  · obtain ⟨u, hu, hdu⟩ := (minDistToCurve_le_iff hm hσ_lip (hc.2.2.1 s₀ hs₀)).mp hg0
    have hKLB_nn : 0 ≤ K * L * (2 * R₁ + B) :=
      mul_nonneg (mul_nonneg hK hL_pos.le) (by linarith)
    exact ⟨u, hu, by linarith⟩
  · have hga : g a ≤ R₁ := by
      refine (minDistToCurve_le hm hσ_lip hca ⟨le_rfl, hT_nn⟩).trans ?_
      rw [hσ.1, hm.self hca]
      exact hR₁
    have hgb : g b ≤ R₁ := by
      refine (minDistToCurve_le hm hσ_lip hcb ⟨hT_nn, le_rfl⟩).trans ?_
      rw [hσ.2.1, hm.self hcb]
      exact hR₁
    let A₁ : Set ℝ := Icc a s₀ ∩ g ⁻¹' Iic R₁
    have hA₁_cl : IsClosed A₁ :=
      (hg_cont.mono (Icc_subset_Icc_right hs₀.2)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hA₁_comp : IsCompact A₁ := isCompact_Icc.of_isClosed_subset hA₁_cl inter_subset_left
    obtain ⟨a', ⟨ha'_mem, hga'⟩, ha'_max⟩ :=
      hA₁_comp.exists_isGreatest ⟨a, ⟨le_rfl, hs₀.1⟩, hga⟩
    let A₂ : Set ℝ := Icc s₀ b ∩ g ⁻¹' Iic R₁
    have hA₂_cl : IsClosed A₂ :=
      (hg_cont.mono (Icc_subset_Icc_left hs₀.1)).preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Iic
    have hA₂_comp : IsCompact A₂ := isCompact_Icc.of_isClosed_subset hA₂_cl inter_subset_left
    obtain ⟨b', ⟨hb'_mem, hgb'⟩, hb'_min⟩ :=
      hA₂_comp.exists_isLeast ⟨b, ⟨hs₀.2, le_rfl⟩, hgb⟩
    have hg_gt : ∀ s ∈ Ioo a' b', R₁ < g s := by
      intro s hs
      by_contra hle
      push Not at hle
      rcases le_total s s₀ with hss₀ | hs₀s
      · have hle_a' : s ≤ a' := ha'_max ⟨⟨ha'_mem.1.trans hs.1.le, hss₀⟩, hle⟩
        linarith [hs.1]
      · have hge_b' : b' ≤ s := hb'_min ⟨⟨hs₀s, hs.2.le.trans hb'_mem.2⟩, hle⟩
        linarith [hs.2]
    have ha'_ab : a' ∈ Icc a b := ⟨ha'_mem.1, ha'_mem.2.trans hs₀.2⟩
    have hb'_ab : b' ∈ Icc a b := ⟨hs₀.1.trans hb'_mem.1, hb'_mem.2⟩
    obtain ⟨u₁, hu₁, hdu₁⟩ := (minDistToCurve_le_iff hm hσ_lip (hc.2.2.1 a' ha'_ab)).mp hga'
    obtain ⟨u₂, hu₂, hdu₂⟩ := (minDistToCurve_le_iff hm hσ_lip (hc.2.2.1 b' hb'_ab)).mp hgb'
    have hc₁ : IsLipschitzCurveFor d S K c a a' :=
      hc.subinterval le_rfl ha'_mem.1 ha'_ab.2
    have hc₂ : IsLipschitzCurveFor d S K c b' b :=
      hc.subinterval hb'_ab.1 hb'_mem.2 le_rfl
    let f₁ : ℝ → ℝ := fun u => minDistToCurve d c a a' (σ u)
    let f₂ : ℝ → ℝ := fun u => minDistToCurve d c b' b (σ u)
    have hf₁_cont : ContinuousOn f₁ (Icc 0 (d (c a) (c b))) :=
      continuousOn_minDistToCurve_comp hm hc₁ hσ_lip
    have hf₂_cont : ContinuousOn f₂ (Icc 0 (d (c a) (c b))) :=
      continuousOn_minDistToCurve_comp hm hc₂ hσ_lip
    have hf₁_u₁ : f₁ u₁ ≤ R₁ := by
      have hle : f₁ u₁ ≤ d (σ u₁) (c a') :=
        minDistToCurve_le hm hc₁ (hσ.2.2.1 u₁ hu₁) ⟨ha'_mem.1, le_rfl⟩
      rw [hm.symm (hσ.2.2.1 u₁ hu₁) (hc.2.2.1 a' ha'_ab)] at hle
      exact hle.trans hdu₁
    have hf₂_u₂ : f₂ u₂ ≤ R₁ := by
      have hle : f₂ u₂ ≤ d (σ u₂) (c b') :=
        minDistToCurve_le hm hc₂ (hσ.2.2.1 u₂ hu₂) ⟨le_rfl, hb'_mem.2⟩
      rw [hm.symm (hσ.2.2.1 u₂ hu₂) (hc.2.2.1 b' hb'_ab)] at hle
      exact hle.trans hdu₂
    have hcover : ∀ u ∈ Icc 0 (d (c a) (c b)), f₁ u ≤ R₁ ∨ f₂ u ≤ R₁ := by
      intro u hu
      obtain ⟨s, hs, hds⟩ := hnear u hu
      have hσu : σ u ∈ S := hσ.2.2.1 u hu
      have hcs : c s ∈ S := hc.2.2.1 s hs
      by_cases hsa' : s ≤ a'
      · exact Or.inl ((minDistToCurve_le hm hc₁ hσu ⟨hs.1, hsa'⟩).trans hds)
      · refine Or.inr ((minDistToCurve_le hm hc₂ hσu ⟨?_, hs.2⟩).trans hds)
        by_contra hlt
        push Not at hsa' hlt
        have hgt := hg_gt s ⟨hsa', hlt⟩
        have hgs_le : g s ≤ d (c s) (σ u) := minDistToCurve_le hm hσ_lip hcs hu
        rw [hm.symm hcs hσu] at hgs_le
        linarith
    have hex_u : ∃ u ∈ Icc 0 (d (c a) (c b)), f₁ u ≤ R₁ ∧ f₂ u ≤ R₁ := by
      by_cases h1 : f₂ u₁ ≤ R₁
      · exact ⟨u₁, hu₁, hf₁_u₁, h1⟩
      · by_cases h2 : f₁ u₂ ≤ R₁
        · exact ⟨u₂, hu₂, h2, hf₂_u₂⟩
        · push Not at h1 h2
          obtain ⟨u, hu, heq⟩ := isPreconnected_Icc.intermediate_value₂ hu₁ hu₂
            hf₁_cont hf₂_cont (by linarith) (by linarith)
          rcases hcover u hu with hle | hle
          · exact ⟨u, hu, hle, heq ▸ hle⟩
          · exact ⟨u, hu, heq.symm ▸ hle, hle⟩
    obtain ⟨u_star, hu_star, hf₁_star, hf₂_star⟩ := hex_u
    have hσ_star : σ u_star ∈ S := hσ.2.2.1 u_star hu_star
    obtain ⟨s₁, hs₁, hds₁⟩ := (minDistToCurve_le_iff hm hc₁ hσ_star).mp hf₁_star
    obtain ⟨s₂, hs₂, hds₂⟩ := (minDistToCurve_le_iff hm hc₂ hσ_star).mp hf₂_star
    have hs₁_ab : s₁ ∈ Icc a b := ⟨hs₁.1, hs₁.2.trans ha'_ab.2⟩
    have hs₂_ab : s₂ ∈ Icc a b := ⟨hb'_ab.1.trans hs₂.1, hs₂.2⟩
    have hcs₁ : c s₁ ∈ S := hc.2.2.1 s₁ hs₁_ab
    have hcs₂ : c s₂ ∈ S := hc.2.2.1 s₂ hs₂_ab
    have hd_s₁s₂ : d (c s₁) (c s₂) ≤ 2 * R₁ := by
      have htri := hm.triangle hcs₁ hσ_star hcs₂
      rw [hm.symm hcs₁ hσ_star] at htri
      linarith
    have hs₁_le_s₂ : s₁ ≤ s₂ := by linarith [hs₁.2, ha'_mem.2, hb'_mem.1, hs₂.1]
    have hlow_s₁s₂ := hlow s₁ hs₁_ab s₂ hs₂_ab
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hs₁_le_s₂)] at hlow_s₁s₂
    have hgap_inv : L⁻¹ * (s₂ - s₁) ≤ 2 * R₁ + B := by linarith
    have hgap : s₂ - s₁ ≤ L * (2 * R₁ + B) := by
      calc s₂ - s₁ = L * (L⁻¹ * (s₂ - s₁)) := (mul_inv_cancel_left₀ hL_pos.ne' (s₂ - s₁)).symm
        _ ≤ L * (2 * R₁ + B) := mul_le_mul_of_nonneg_left hgap_inv hL_pos.le
    have hs₀_gap : s₀ - a' ≤ L * (2 * R₁ + B) := by
      linarith [hs₁.2, ha'_mem.2, hb'_mem.1, hs₂.1]
    have hd_s₀a' : d (c s₀) (c a') ≤ K * L * (2 * R₁ + B) := by
      have hlip := hc.2.2.2 s₀ hs₀ a' ha'_ab
      rw [abs_of_nonneg (sub_nonneg.mpr ha'_mem.2)] at hlip
      calc d (c s₀) (c a') ≤ K * (s₀ - a') := hlip
        _ ≤ K * (L * (2 * R₁ + B)) := mul_le_mul_of_nonneg_left hs₀_gap hK
        _ = K * L * (2 * R₁ + B) := (mul_assoc K L _).symm
    have htri₀ := hm.triangle (hc.2.2.1 s₀ hs₀) (hc.2.2.1 a' ha'_ab) (hσ.2.2.1 u₁ hu₁)
    exact ⟨u₁, hu₁, by linarith⟩

end CConvexGromov.Paper
