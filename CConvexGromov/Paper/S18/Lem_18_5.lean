import CConvexGromov.Paper.S18.Lem_18_5_1
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzQuadrilaterals Set

/-- `[lem:R-log-path]` Logarithmic path divergence from a geodesic: in a `δ₀`-hyperbolic
geodesic metric space `(S, d)`, for any `K`-Lipschitz curve `c : [a, b] → S` and any geodesic
segment `σ` from `c a` to `c b`, every point on `σ` lies within
`δ₀ * max 0 (Real.log (K * (b - a)) / Real.log 2) + 1` of `c '' Icc a b`. -/
lemma lem_18_5 {α : Type*} {S : Set α} {d : α → α → ℝ} {δ₀ : ℝ}
    (hδ : IsDeltaHyperbolicFor d S δ₀) {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b)
    {σ : ℝ → α} (hσ : IsGeodesicSegmentFor d S σ (c a) (c b))
    {t : ℝ} (ht : t ∈ Icc 0 (d (c a) (c b))) :
    ∃ s ∈ Icc a b,
      d (σ t) (c s) ≤ δ₀ * max 0 (Real.log (K * (b - a)) / Real.log 2) + 1 := by
  have hδ_nn : 0 ≤ δ₀ := hδ.nonneg
  let X : ℝ := K * (b - a)
  rcases le_or_gt X 2 with hX | hX
  · have hlen0 : K * (b - a) ≤ 2 * (2 : ℝ) ^ (0 : ℕ) := by
      dsimp [X] at hX
      linarith [show (2 : ℝ) * (2 : ℝ) ^ (0 : ℕ) = 2 by norm_num]
    obtain ⟨s, hs, hds⟩ := lem_18_5_1 hδ hc hlen0 hσ ht
    refine ⟨s, hs, ?_⟩
    have hmax_nn : 0 ≤ max 0 (Real.log (K * (b - a)) / Real.log 2) := le_max_left 0 _
    have hprod_nn : 0 ≤ δ₀ * max 0 (Real.log (K * (b - a)) / Real.log 2) :=
      mul_nonneg hδ_nn hmax_nn
    push_cast at hds
    linarith
  · have hX_pos : 0 < X := by linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    let y : ℝ := Real.log X / Real.log 2
    have hy_nn : 0 ≤ y := div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
    let N : ℕ := ⌊y⌋₊
    have hN_le_y : (N : ℝ) ≤ y := Nat.floor_le hy_nn
    have hN_le_max : (N : ℝ) ≤ max 0 (Real.log (K * (b - a)) / Real.log 2) :=
      hN_le_y.trans (le_max_right 0 y)
    have hy_lt : y < (N : ℝ) + 1 := Nat.lt_floor_add_one y
    have hlog_lt : Real.log X < Real.log ((2 : ℝ) ^ (N + 1)) := by
      have hmul : y * Real.log 2 < ((N : ℝ) + 1) * Real.log 2 :=
        mul_lt_mul_of_pos_right hy_lt hlog2_pos
      have hy_mul : y * Real.log 2 = Real.log X := div_mul_cancel₀ (Real.log X) hlog2_pos.ne'
      rw [Real.log_pow, Nat.cast_add, Nat.cast_one]
      linarith
    have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (N + 1) := by positivity
    have hX_lt : X < (2 : ℝ) ^ (N + 1) := (Real.log_lt_log_iff hX_pos hpow_pos).mp hlog_lt
    have hlenN : K * (b - a) ≤ 2 * (2 : ℝ) ^ N := by
      have hpow_eq : (2 : ℝ) ^ (N + 1) = 2 * (2 : ℝ) ^ N := by
        rw [pow_succ]
        ring
      dsimp [X] at hX_lt
      linarith
    obtain ⟨s, hs, hds⟩ := lem_18_5_1 hδ hc hlenN hσ ht
    refine ⟨s, hs, ?_⟩
    have hδ_le : δ₀ * (N : ℝ) ≤ δ₀ * max 0 (Real.log (K * (b - a)) / Real.log 2) :=
      mul_le_mul_of_nonneg_left hN_le_max hδ_nn
    linarith

end CConvexGromov.Paper
