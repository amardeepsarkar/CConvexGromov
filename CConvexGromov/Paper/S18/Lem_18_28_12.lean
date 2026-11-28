import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Paper.S18.Lem_18_28_11
import CConvexGromov.Foundations.API.Kobayashi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- Numerical step of 18.28.12: `13/5 < log 15`, i.e. `exp 13 < 15⁵`. -/
private lemma lem_18_28_12_log15 : (13 / 5 : ℝ) < Real.log 15 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h13 : Real.exp (13 / 5) ^ 5 = Real.exp 1 ^ 13 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  have he : Real.exp 1 ^ 13 < (2.7182818286 : ℝ) ^ 13 :=
    pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have hpow : Real.exp (13 / 5) ^ 5 < (15 : ℝ) ^ 5 := by
    rw [h13]
    exact he.trans (by norm_num)
  exact lt_of_pow_lt_pow_left₀ 5 (by norm_num) hpow

/-- Concavity step of 18.28.12: `u log 15 ≤ log (1 + 14 u)` for `u ∈ [0,1]` (chord of `log`
between `1` and `15`). -/
private lemma lem_18_28_12_chord {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    u * Real.log 15 ≤ Real.log (1 + 14 * u) := by
  have hc := strictConcaveOn_log_Ioi.concaveOn.2 (x := 1) (y := 15)
    (by norm_num : (1 : ℝ) ∈ Set.Ioi 0) (by norm_num : (15 : ℝ) ∈ Set.Ioi 0)
    (sub_nonneg.2 hu1) hu0 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at hc
  have harg : 1 - u + u * 15 = 1 + 14 * u := by ring
  rw [harg] at hc
  exact hc

/-- `[lem:N-case-interior]` (18.28.12) Nearby points, one of them deep: if `t = ‖x - y‖` and
`δ(x) ≥ 2t`, then `k_Ω(x,y) ≤ log(1 + 14 t/√(δ(x)δ(y)))` (via `k_Ω(x,y) ≤ 2t/δ(x)`, node 18.28.11 (i)). -/
theorem lem_18_28_12 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n)) (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω)
    {x y : Cn n} (hx : x ∈ Ω) (hy : y ∈ Ω) (h : 2 * ‖x - y‖ ≤ bdist Ω x) :
    kobayashiDist Ω x y ≤ Real.log (1 + 14 * ‖x - y‖ / Real.sqrt (bdist Ω x * bdist Ω y)) := by
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with h0 | htpos
  · -- `x = y`: both sides vanish.
    have hxy : x = y := sub_eq_zero.1 (norm_eq_zero.1 h0.symm)
    subst hxy
    simp [kobayashiDist_self hx]
  · set t := ‖x - y‖ with ht
    set a := bdist Ω x with ha_def
    set b := bdist Ω y with hb_def
    have ha : 0 < a := by linarith
    -- `bdist Ω = infDist · (frontier Ω)` is 1-Lipschitz.
    have hlip1 : a ≤ b + t := by
      have := Metric.infDist_le_infDist_add_dist (x := x) (y := y) (s := frontier Ω)
      rwa [dist_eq_norm] at this
    have hlip2 : b ≤ a + t := by
      have := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := frontier Ω)
      rwa [dist_eq_norm, norm_sub_rev] at this
    have htb : t ≤ b := by linarith
    have hbpos : 0 < b := by linarith
    -- Node 18.28.11 (i) with `R = δ(x)`.
    have h11 := (lem_18_28_11 Ω hD hb).1 x y a ha (ball_bdist_subset hx)
      (by rw [norm_sub_rev, ← ht]; linarith)
    have hk : kobayashiDist Ω x y ≤ 2 * t / a := by
      have := h11.1
      rwa [norm_sub_rev, ← ht] at this
    -- Real-variable estimates with `u = t / √(δ(x) δ(y))`.
    set s := Real.sqrt (a * b) with hs_def
    have hs : 0 < s := Real.sqrt_pos.2 (mul_pos ha hbpos)
    have hss : s * s = a * b := Real.mul_self_sqrt (mul_pos ha hbpos).le
    have hts : t ≤ s := by nlinarith
    have hsa : s ≤ 13 / 10 * a := by nlinarith
    have hu0 : 0 ≤ t / s := div_nonneg htpos.le hs.le
    have hu1 : t / s ≤ 1 := (div_le_one hs).2 hts
    have h1 : 2 * t / a ≤ 13 / 5 * (t / s) := by
      rw [div_le_iff₀ ha]
      have : 13 / 5 * (t / s) * a = t * (13 / 5 * a / s) := by field_simp
      rw [this]
      have h2 : 2 ≤ 13 / 5 * a / s := by
        rw [le_div_iff₀ hs]; linarith
      nlinarith
    have h2 : 13 / 5 * (t / s) ≤ t / s * Real.log 15 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left lem_18_28_12_log15.le hu0
    have h3 := lem_18_28_12_chord hu0 hu1
    have h4 : 14 * t / s = 14 * (t / s) := mul_div_assoc _ _ _
    rw [h4]
    linarith

end CConvexGromov.Paper
