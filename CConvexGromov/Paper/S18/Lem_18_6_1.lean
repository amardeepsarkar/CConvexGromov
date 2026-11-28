import CConvexGromov.Paper.S18.Lem_18_5_1
import CConvexGromov.Standard.WzQuadrilaterals.Basic

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzQuadrilaterals Set

private lemma nat_cast_le_two_pow (n : ℕ) : (n : ℝ) ≤ (2 : ℝ) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    rw [pow_succ]
    push_cast
    linarith

private lemma sq_le_two_mul_two_pow (n : ℕ) : (n : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num
  | succ m ih =>
    rcases m with _ | _ | _ | k
    · norm_num
    · norm_num
    · norm_num
    · have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hpow : (2 : ℝ) ^ (k + 1 + 1 + 1 + 1) = (2 : ℝ) ^ (k + 1 + 1 + 1) * 2 :=
        pow_succ (2 : ℝ) _
      push_cast at ih ⊢
      rw [hpow]
      have hquad : ((k : ℝ) + 1 + 1 + 1 + 1) ^ 2 ≤ 2 * ((k : ℝ) + 1 + 1 + 1) ^ 2 := by
        nlinarith [hk, sq_nonneg (k : ℝ)]
      linarith

private lemma exists_pow_sandwiched {X : ℝ} (hX : 8 ≤ X) :
    ∃ N : ℕ, 1 ≤ N ∧ X ≤ 2 * (2 : ℝ) ^ N ∧ (2 : ℝ) ^ N < X := by
  classical
  have hex : ∃ N : ℕ, X ≤ 2 * (2 : ℝ) ^ N := by
    refine ⟨⌈X⌉₊, ?_⟩
    have h1 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : (⌈X⌉₊ : ℝ) ≤ (2 : ℝ) ^ ⌈X⌉₊ := nat_cast_le_two_pow ⌈X⌉₊
    have h3 : (0 : ℝ) ≤ (2 : ℝ) ^ ⌈X⌉₊ := by positivity
    linarith
  let N := Nat.find hex
  have hspec : X ≤ 2 * (2 : ℝ) ^ N := Nat.find_spec hex
  have hN0 : N ≠ 0 := by
    intro h0
    rw [h0] at hspec
    norm_num at hspec
    linarith
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hN0
  have hlt : m < N := by omega
  have hmin : 2 * (2 : ℝ) ^ m < X := lt_of_not_ge (Nat.find_min hex hlt)
  have hpow : 2 * (2 : ℝ) ^ m = (2 : ℝ) ^ N := by
    rw [hm, pow_succ]
    ring
  exact ⟨N, by omega, hspec, hpow ▸ hmin⟩

private lemma shift_zero {α : Type*} {d : α → α → ℝ} {S : Set α} {K L t₀ : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c 0 L) :
    IsLipschitzCurveFor d S K (fun t => c (t - t₀)) t₀ (t₀ + L) := by
  have h := hc.shift t₀
  rwa [zero_add, add_comm L t₀] at h

/-- `[lem:R-morse-geodesic]` Coarse Lipschitz Morse lemma, Part 1 (geodesic near path): in a
`δ₀`-hyperbolic geodesic metric space `(S, d)`, for any `K ≥ 0`, `L ≥ 1`, and `B ≥ 0`, there is
`R₁ ≥ 0` such that for every `K`-Lipschitz curve `c : [a, b] → S` satisfying the coarse lower
bound `L⁻¹ * |s - t| - B ≤ d (c s) (c t)` on `Icc a b` and every geodesic segment `σ` from
`c a` to `c b`, every point of `σ` lies within `R₁` of `c '' Icc a b`. -/
lemma lem_18_6_1 {α : Type*} (S : Set α) (d : α → α → ℝ) {δ₀ : ℝ}
    (hδ : IsDeltaHyperbolicFor d S δ₀) (K L B : ℝ)
    (hK : 0 ≤ K) (hL : 1 ≤ L) (hB : 0 ≤ B) :
    ∃ R₁ : ℝ, 0 ≤ R₁ ∧
      ∀ (c : ℝ → α) (a b : ℝ),
        IsLipschitzCurveFor d S K c a b →
        (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, L⁻¹ * |s - t| - B ≤ d (c s) (c t)) →
        ∀ (σ : ℝ → α), IsGeodesicSegmentFor d S σ (c a) (c b) →
        ∀ u ∈ Icc 0 (d (c a) (c b)), ∃ s ∈ Icc a b, d (σ u) (c s) ≤ R₁ := by
  have hm : IsMetricOn d S := hδ.isMetricOn
  have hg : IsGeodesicFor d S := hδ.isGeodesicFor
  have hδ_nn : 0 ≤ δ₀ := hδ.nonneg
  let K' : ℝ := max 1 K
  have hK'1 : 1 ≤ K' := le_max_left 1 K
  have hKK' : K ≤ K' := le_max_right 1 K
  let M : ℝ := K' * (2 + L * (6 + B))
  have hM8 : 8 ≤ M := by
    have h6B : 6 ≤ 6 + B := by linarith
    have hL6B : 6 ≤ L * (6 + B) := by nlinarith
    have h2L : 8 ≤ 2 + L * (6 + B) := by linarith
    dsimp [M]
    nlinarith
  have _ := hK
  let R₁ : ℝ := δ₀ * (2 * M * δ₀ + 2 * M) + 1
  have hR₁_ge_one : 1 ≤ R₁ := by
    dsimp [R₁]
    have hM_nn : 0 ≤ M := by linarith
    have hA_nn : 0 ≤ 2 * M * δ₀ + 2 * M := add_nonneg (mul_nonneg (by linarith) hδ_nn) (by linarith)
    have hprod_nn : 0 ≤ δ₀ * (2 * M * δ₀ + 2 * M) := mul_nonneg hδ_nn hA_nn
    linarith
  refine ⟨R₁, by linarith, ?_⟩
  intro c a b hc hlow σ hσ u hu
  have hca : c a ∈ S := hc.start_mem
  have hcb : c b ∈ S := hc.end_mem
  let Lσ : ℝ := d (c a) (c b)
  have hLσ_nn : 0 ≤ Lσ := hm.nonneg hca hcb
  have hσ_lip : IsLipschitzCurveFor d S 1 σ 0 Lσ :=
    IsGeodesicSegmentFor.isLipschitzCurveFor hm hca hcb hσ
  have hcont : ContinuousOn (fun v => minDistToCurve d c a b (σ v)) (Icc 0 Lσ) :=
    continuousOn_minDistToCurve_comp hm hc hσ_lip
  obtain ⟨u₀, hu₀, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr hLσ_nn⟩ hcont
  let D : ℝ := minDistToCurve d c a b (σ u₀)
  have hσu₀ : σ u₀ ∈ S := hσ.2.2.1 u₀ hu₀
  have hσu : σ u ∈ S := hσ.2.2.1 u hu
  obtain ⟨su, hsu, hdsu, _⟩ := exists_eq_minDistToCurve hm hc hσu
  have hu_le_D : d (σ u) (c su) ≤ D := by
    rw [hdsu]
    exact hmax hu
  suffices hD_R₁ : D ≤ R₁ from ⟨su, hsu, hu_le_D.trans hD_R₁⟩
  rcases lt_or_ge D 1 with hD1 | hD1
  · linarith
  · let u₁ : ℝ := max 0 (u₀ - 2 * D)
    let u₂ : ℝ := min Lσ (u₀ + 2 * D)
    have hu₁_le_u₀ : u₁ ≤ u₀ := max_le hu₀.1 (by linarith)
    have hu₀_le_u₂ : u₀ ≤ u₂ := le_min hu₀.2 (by linarith)
    have hu₁ : u₁ ∈ Icc 0 Lσ := ⟨le_max_left _ _, hu₁_le_u₀.trans hu₀.2⟩
    have hu₂ : u₂ ∈ Icc 0 Lσ := ⟨hu₀.1.trans hu₀_le_u₂, min_le_left _ _⟩
    have hu₁₂ : u₁ ≤ u₂ := hu₁_le_u₀.trans hu₀_le_u₂
    have hu₂_sub_u₁ : u₂ - u₁ ≤ 4 * D := by
      have h1 : u₀ - 2 * D ≤ u₁ := le_max_right _ _
      have h2 : u₂ ≤ u₀ + 2 * D := min_le_right _ _
      linarith
    have hσu₁ : σ u₁ ∈ S := hσ.2.2.1 u₁ hu₁
    have hσu₂ : σ u₂ ∈ S := hσ.2.2.1 u₂ hu₂
    obtain ⟨s₁, hs₁, hds₁, _⟩ := exists_eq_minDistToCurve hm hc hσu₁
    obtain ⟨s₂, hs₂, hds₂, _⟩ := exists_eq_minDistToCurve hm hc hσu₂
    have hcs₁ : c s₁ ∈ S := hc.2.2.1 s₁ hs₁
    have hcs₂ : c s₂ ∈ S := hc.2.2.1 s₂ hs₂
    let T₁ : ℝ := d (σ u₁) (c s₁)
    let T₂ : ℝ := |s₁ - s₂|
    let T₃ : ℝ := d (c s₂) (σ u₂)
    have hT₁_nn : 0 ≤ T₁ := hm.nonneg hσu₁ hcs₁
    have hT₂_nn : 0 ≤ T₂ := abs_nonneg _
    have hT₃_nn : 0 ≤ T₃ := hm.nonneg hcs₂ hσu₂
    have hT₁_le : T₁ ≤ D := by
      dsimp [T₁]
      rw [hds₁]
      exact hmax hu₁
    have hds₂_le : d (σ u₂) (c s₂) ≤ D := by
      rw [hds₂]
      exact hmax hu₂
    have hT₃_le : T₃ ≤ D := by
      dsimp [T₃]
      rw [hm.symm hcs₂ hσu₂]
      exact hds₂_le
    obtain ⟨hdu₁₂, hτ_seg⟩ := IsGeodesicSegmentFor.subsegment hσ hu₁ hu₂ hu₁₂
    have hcs₁₂_le : d (c s₁) (c s₂) ≤ 6 * D := by
      have htri₁ := hm.triangle hcs₁ hσu₁ hcs₂
      have htri₂ := hm.triangle hσu₁ hσu₂ hcs₂
      rw [hm.symm hcs₁ hσu₁] at htri₁
      linarith
    have hT₂_le : T₂ ≤ L * (6 + B) * D := by
      have hlo := hlow s₁ hs₁ s₂ hs₂
      have hL_pos : 0 < L := by linarith
      have h1 : L⁻¹ * T₂ ≤ 6 * D + B := by dsimp [T₂]; linarith
      have h2 : L * (L⁻¹ * T₂) ≤ L * (6 * D + B) :=
        mul_le_mul_of_nonneg_left h1 hL_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hL_pos.ne', one_mul] at h2
      have hBD : B ≤ B * D := by
        calc B = B * 1 := (mul_one B).symm
          _ ≤ B * D := mul_le_mul_of_nonneg_left hD1 hB
      calc T₂ ≤ L * (6 * D + B) := h2
        _ ≤ L * (6 * D + B * D) := mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
        _ = L * (6 + B) * D := by ring
    obtain ⟨β₁, hβ₁⟩ := hg.2 (σ u₁) hσu₁ (c s₁) hcs₁
    obtain ⟨β₃, hβ₃⟩ := hg.2 (c s₂) hcs₂ (σ u₂) hσu₂
    let β₂ : ℝ → α := curveBetween c s₁ s₂
    have hβ₁_lip : IsLipschitzCurveFor d S K' β₁ 0 T₁ :=
      (IsGeodesicSegmentFor.isLipschitzCurveFor hm hσu₁ hcs₁ hβ₁).mono_K hK'1
    have hβ₂_lip : IsLipschitzCurveFor d S K' β₂ 0 T₂ :=
      (hc.curveBetween hs₁ hs₂).mono_K hKK'
    have hβ₃_lip : IsLipschitzCurveFor d S K' β₃ 0 T₃ :=
      (IsGeodesicSegmentFor.isLipschitzCurveFor hm hcs₂ hσu₂ hβ₃).mono_K hK'1
    let β₂' : ℝ → α := fun t => β₂ (t - T₁)
    let β₃' : ℝ → α := fun t => β₃ (t - (T₁ + T₂))
    have hβ₂'_lip : IsLipschitzCurveFor d S K' β₂' T₁ (T₁ + T₂) := shift_zero hβ₂_lip
    have hjoin₁ : β₁ T₁ = β₂' T₁ := by
      dsimp [β₂', β₂, T₁]
      rw [sub_self, curveBetween_zero, hβ₁.2.1]
    let π₁₂ : ℝ → α := Standard.WzQuadrilaterals.concatCurve T₁ β₁ β₂'
    have hπ₁₂_lip : IsLipschitzCurveFor d S K' π₁₂ 0 (T₁ + T₂) :=
      hβ₁_lip.concat hm hβ₂'_lip hjoin₁
    have hβ₃'_lip : IsLipschitzCurveFor d S K' β₃' (T₁ + T₂) (T₁ + T₂ + T₃) :=
      shift_zero hβ₃_lip
    have hjoin₂ : π₁₂ (T₁ + T₂) = β₃' (T₁ + T₂) := by
      have hend₁₂ : π₁₂ (T₁ + T₂) = β₂' (T₁ + T₂) :=
        concatCurve_end (m := T₁) (b := T₁ + T₂) β₁ β₂' (by linarith) hjoin₁
      rw [hend₁₂]
      dsimp [β₂', β₂, T₂, β₃']
      rw [add_sub_cancel_left, curveBetween_end, sub_self, hβ₃.1]
    let T : ℝ := T₁ + T₂ + T₃
    let π : ℝ → α := Standard.WzQuadrilaterals.concatCurve (T₁ + T₂) π₁₂ β₃'
    have hπ_lip : IsLipschitzCurveFor d S K' π 0 T :=
      hπ₁₂_lip.concat hm hβ₃'_lip hjoin₂
    have hπ0 : π 0 = σ u₁ := by
      dsimp [π, π₁₂]
      rw [concatCurve_start (a := 0) (m := T₁ + T₂) _ _ (by linarith),
        concatCurve_start (a := 0) (m := T₁) _ _ hT₁_nn, hβ₁.1]
    have hπT : π T = σ u₂ := by
      dsimp [π, T]
      rw [concatCurve_end (m := T₁ + T₂) (b := T₁ + T₂ + T₃) _ _ (by linarith) hjoin₂]
      dsimp [β₃']
      have hsub : T₁ + T₂ + T₃ - (T₁ + T₂) = T₃ := by ring
      rw [hsub, hβ₃.2.1]
    have havoid₁ : ∀ t ∈ Icc 0 T₁, D ≤ d (σ u₀) (β₁ t) := by
      intro t ht
      rcases le_or_gt u₀ (2 * D) with hu₀_le | hu₀_gt
      · have hu₁_eq : u₁ = 0 := max_eq_left (by linarith)
        have hσu₁_eq : σ u₁ = c a := by rw [hu₁_eq, hσ.1]
        have hT₁_le0 : T₁ ≤ 0 := by
          dsimp [T₁]
          rw [hds₁, hσu₁_eq]
          have hle := minDistToCurve_le hm hc hca ⟨le_rfl, hc.1⟩
          rwa [hm.self hca] at hle
        have ht0 : t = 0 := le_antisymm (ht.2.trans hT₁_le0) ht.1
        rw [ht0, hβ₁.1, hσu₁_eq]
        exact minDistToCurve_le hm hc hσu₀ ⟨le_rfl, hc.1⟩
      · have hu₁_eq : u₁ = u₀ - 2 * D := max_eq_right (by linarith)
        have hdu₀₁ : d (σ u₀) (σ u₁) = 2 * D := by
          rw [hσ.2.2.2 u₀ hu₀ u₁ hu₁, hu₁_eq]
          have hsub : u₀ - (u₀ - 2 * D) = 2 * D := by ring
          rw [hsub, abs_of_nonneg (by linarith)]
        have hβ₁t_mem : β₁ t ∈ S := hβ₁.2.2.1 t ht
        have htri := hm.triangle hσu₀ hβ₁t_mem hσu₁
        rw [hm.symm hβ₁t_mem hσu₁, hβ₁.dist_start ht] at htri
        have ht_le_D : t ≤ D := ht.2.trans hT₁_le
        linarith
    have havoid₂ : ∀ t ∈ Icc 0 T₂, D ≤ d (σ u₀) (β₂ t) := by
      intro t ht
      obtain ⟨s, hs, heq⟩ := curveBetween_mem_Icc c hs₁ hs₂ ht
      dsimp [β₂]
      rw [heq]
      exact minDistToCurve_le hm hc hσu₀ hs
    have havoid₃ : ∀ t ∈ Icc 0 T₃, D ≤ d (σ u₀) (β₃ t) := by
      intro t ht
      rcases le_or_gt Lσ (u₀ + 2 * D) with hLσ_le | hLσ_gt
      · have hu₂_eq : u₂ = Lσ := min_eq_left hLσ_le
        have hσu₂_eq : σ u₂ = c b := by rw [hu₂_eq, hσ.2.1]
        have hT₃_le0 : T₃ ≤ 0 := by
          dsimp [T₃]
          rw [hm.symm hcs₂ hσu₂, hds₂, hσu₂_eq]
          have hle := minDistToCurve_le hm hc hcb ⟨hc.1, le_rfl⟩
          rwa [hm.self hcb] at hle
        have htT₃ : t = T₃ := le_antisymm ht.2 (by linarith [ht.1])
        rw [htT₃]
        dsimp [T₃]
        rw [hβ₃.2.1, hσu₂_eq]
        exact minDistToCurve_le hm hc hσu₀ ⟨hc.1, le_rfl⟩
      · have hu₂_eq : u₂ = u₀ + 2 * D := min_eq_right hLσ_gt.le
        have hdu₀₂ : d (σ u₀) (σ u₂) = 2 * D := by
          rw [hσ.2.2.2 u₀ hu₀ u₂ hu₂, hu₂_eq]
          have hsub : u₀ - (u₀ + 2 * D) = -(2 * D) := by ring
          rw [hsub, abs_neg, abs_of_nonneg (by linarith)]
        have hβ₃t_mem : β₃ t ∈ S := hβ₃.2.2.1 t ht
        have htri := hm.triangle hσu₀ hβ₃t_mem hσu₂
        rw [hβ₃.dist_end ht] at htri
        have hrem_le_D : d (c s₂) (σ u₂) - t ≤ D := by
          have : d (c s₂) (σ u₂) ≤ D := hT₃_le
          linarith [ht.1]
        linarith
    have havoid : ∀ t ∈ Icc 0 T, D ≤ d (σ u₀) (π t) := by
      intro t ht
      dsimp only [π]
      rcases concatCurve_cases (m := T₁ + T₂) π₁₂ β₃' ht with ⟨ht₁₂, heq₁₂⟩ | ⟨ht₃, heq₃⟩
      · rw [heq₁₂]
        dsimp only [π₁₂]
        rcases concatCurve_cases (m := T₁) β₁ β₂' ht₁₂ with ⟨ht₁, heq₁⟩ | ⟨ht₂, heq₂⟩
        · rw [heq₁]
          exact havoid₁ t ht₁
        · rw [heq₂]
          exact havoid₂ (t - T₁) ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
      · rw [heq₃]
        exact havoid₃ (t - (T₁ + T₂)) ⟨by linarith [ht₃.1], by linarith [ht₃.2]⟩
    have hKT_le : K' * (T - 0) ≤ M * D := by
      have hT_le : T ≤ (2 + L * (6 + B)) * D := by
        dsimp [T]
        linarith
      have hK'_nn : 0 ≤ K' := by linarith
      calc K' * (T - 0) = K' * T := by ring
        _ ≤ K' * ((2 + L * (6 + B)) * D) := mul_le_mul_of_nonneg_left hT_le hK'_nn
        _ = M * D := by dsimp [M]; ring
    have hMD8 : 8 ≤ M * D := by nlinarith
    obtain ⟨N, hN1, hMD_le, hpow_lt⟩ := exists_pow_sandwiched hMD8
    have hlen_N : K' * (T - 0) ≤ 2 * (2 : ℝ) ^ N := hKT_le.trans hMD_le
    have hτ : IsGeodesicSegmentFor d S (fun t => σ (u₁ + t)) (π 0) (π T) := by
      rw [hπ0, hπT]
      exact hτ_seg
    have ht₀_mem : u₀ - u₁ ∈ Icc 0 (d (π 0) (π T)) := by
      rw [hπ0, hπT, hdu₁₂]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨t_star, ht_star, hdist_star⟩ := lem_18_5_1 hδ hπ_lip hlen_N hτ ht₀_mem
    have hadd_u₀ : u₁ + (u₀ - u₁) = u₀ := by ring
    rw [hadd_u₀] at hdist_star
    have hD_le_N : D ≤ δ₀ * (N : ℝ) + 1 :=
      (havoid t_star ht_star).trans hdist_star
    have hsq : (N : ℝ) ^ 2 ≤ 2 * (2 : ℝ) ^ N := sq_le_two_mul_two_pow N
    have hN_real_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have hM_pos : 0 < M := by linarith
    let A : ℝ := 2 * M * δ₀ + 2 * M
    have hN_lt : (N : ℝ) < A := by
      have h1 : (N : ℝ) * (N : ℝ) < 2 * (M * D) := by
        have heq_sq : (N : ℝ) * (N : ℝ) = (N : ℝ) ^ 2 := by ring
        linarith
      have h2 : M * D ≤ M * (δ₀ * (N : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hD_le_N hM_pos.le
      have h3 : 2 * M ≤ (2 * M) * (N : ℝ) := by
        calc 2 * M = (2 * M) * 1 := (mul_one _).symm
          _ ≤ (2 * M) * (N : ℝ) := mul_le_mul_of_nonneg_left hN_real_ge1 (by linarith)
      have h4 : 2 * (M * (δ₀ * (N : ℝ) + 1)) ≤ A * (N : ℝ) := by
        have heq1 : 2 * (M * (δ₀ * (N : ℝ) + 1)) = (2 * M * δ₀) * (N : ℝ) + 2 * M := by ring
        have heq2 : A * (N : ℝ) = (2 * M * δ₀) * (N : ℝ) + (2 * M) * (N : ℝ) := by dsimp [A]; ring
        linarith
      have h5 : (N : ℝ) * (N : ℝ) < A * (N : ℝ) := by linarith
      exact lt_of_mul_lt_mul_right h5 (by linarith)
    have hδN_le : δ₀ * (N : ℝ) ≤ δ₀ * A :=
      mul_le_mul_of_nonneg_left hN_lt.le hδ_nn
    dsimp [R₁, A] at hδN_le ⊢
    linarith

end CConvexGromov.Paper
