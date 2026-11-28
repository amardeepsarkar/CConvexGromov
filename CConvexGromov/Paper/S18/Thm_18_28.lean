import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.Sobolev
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Paper.S18.Prop_18_28_10
import CConvexGromov.Paper.S18.Lem_18_28_11
import CConvexGromov.Paper.S18.Lem_18_28_12
import CConvexGromov.Paper.S18.Lem_18_28_13
import CConvexGromov.Paper.S18.Lem_18_28_14

/-!
# Proof of `CConvexGromov.Cited.nikolovAndreev_dini`

Self-contained proof of `CConvexGromov.Cited.nikolovAndreev_dini`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory

/-- [cite:nikolov-andreev] Nikolov–Andreev (2017, Cor. 8; paper eq. `(6.23)`): on a
bounded `C¹` Dini-smooth domain `Ω ⊂ ℂⁿ` (`n ≥ 1`), there exists `C_* > 0` such that
`k_Ω(x, y) ≤ log (1 + C_* ‖x - y‖ / √(δ_Ω(x) δ_Ω(y)))` for all `x, y ∈ Ω`. Used in Corollary 6.9
(off the main path to Theorem 1.1). -/
theorem thm_18_28 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω)
    (hdini : ∀ p ∈ frontier Ω, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsLocalDefiningFunction 1 Ω p ρ ∧
      w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
      (∀ q ∈ frontier Ω ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
      (∀ q₁ ∈ frontier Ω ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r,
        ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖)) :
    ∃ C_star : ℝ, 0 < C_star ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        kobayashiDist Ω x y ≤
          Real.log (1 + C_star * ‖x - y‖ / Real.sqrt (bdist Ω x * bdist Ω y)) := by
  have hΩ : IsOpen Ω := hD.1
  -- the uniform collar (node 10) and the interior bound (node 11 (iii)) at depth `s₀/2`
  obtain ⟨s₀, A, nhat, hC⟩ := prop_18_28_10 hn Ω hD hb hdini
  have hs₀ : 0 < s₀ := hC.s₀_pos
  obtain ⟨-, -, h11⟩ := lem_18_28_11 Ω hD hb
  obtain ⟨M, -, hM⟩ := h11 (s₀ / 2) (by linarith)
  -- `δ > 0` on `Ω` and an upper bound `Δ ≥ s₀` for `δ` on `Ω`
  have hδpos : ∀ x ∈ Ω, 0 < bdist Ω x := by
    intro x hx
    have hfr : (frontier Ω).Nonempty := frontier_nonempty_of_bounded_nonempty hn hb ⟨x, hx⟩
    have hxfr : x ∉ frontier Ω := fun h => (hΩ.frontier_eq ▸ h).2 hx
    exact (isClosed_frontier.notMem_iff_infDist_pos hfr).mp hxfr
  set Δ : ℝ := max s₀ (Metric.diam (closure Ω)) with hΔdef
  have hΔ : s₀ ≤ Δ := le_max_left _ _
  have hΔpos : 0 < Δ := hs₀.trans_le hΔ
  have hΔΩ : ∀ x ∈ Ω, bdist Ω x ≤ Δ := by
    intro x hx
    obtain ⟨p, hp⟩ := frontier_nonempty_of_bounded_nonempty hn hb ⟨x, hx⟩
    calc bdist Ω x ≤ dist x p := Metric.infDist_le_dist_of_mem hp
      _ ≤ Metric.diam (closure Ω) :=
        Metric.dist_le_diam_of_mem hb.closure (subset_closure hx) (frontier_subset_closure hp)
      _ ≤ Δ := le_max_right _ _
  have h14 := lem_18_28_14 hn Ω hD hb hC hM hΔ hΔΩ
  have hsymm : ∀ x y : Cn n, kobayashiDist Ω x y = kobayashiDist Ω y x := fun x y =>
    integratedDist_symm (fun z hz v => kobayashiRoyden_neg hΩ hz v) x y
  -- the constant
  set K : ℝ := max 14 (max (32 * Real.exp (2 * A + 1)) (32 * Real.exp (2 * A + M) * Δ / s₀))
    with hKdef
  have hK14 : 14 ≤ K := le_max_left _ _
  have hK13 : 32 * Real.exp (2 * A + 1) ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have hKfar : 32 * Real.exp (2 * A + M) * Δ / s₀ ≤ K :=
    (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, by linarith, fun x hx y hy => ?_⟩
  have hδx := hδpos x hx
  have hδy := hδpos y hy
  have hsq : 0 < Real.sqrt (bdist Ω x * bdist Ω y) := Real.sqrt_pos.mpr (mul_pos hδx hδy)
  -- `log a ≤ log (1 + K t / √(δ(x)δ(y)))` once `0 < a ≤ c t / √(δ(x)δ(y))` and `c ≤ K`
  have key : ∀ a c : ℝ, 0 < a → a ≤ c * ‖x - y‖ / Real.sqrt (bdist Ω x * bdist Ω y) →
      c ≤ K → Real.log a ≤ Real.log (1 + K * ‖x - y‖ / Real.sqrt (bdist Ω x * bdist Ω y)) := by
    intro a c ha hac hcK
    refine Real.log_le_log ha (hac.trans ?_)
    have : c * ‖x - y‖ / Real.sqrt (bdist Ω x * bdist Ω y) ≤
        K * ‖x - y‖ / Real.sqrt (bdist Ω x * bdist Ω y) := by
      gcongr
    linarith
  have key12 : Real.log (1 + 14 * ‖x - y‖ / Real.sqrt (bdist Ω x * bdist Ω y)) ≤
      Real.log (1 + K * ‖x - y‖ / Real.sqrt (bdist Ω x * bdist Ω y)) := by
    refine Real.log_le_log (by positivity) ?_
    gcongr
  rcases eq_or_lt_of_le (norm_nonneg (x - y)) with ht0 | htpos
  · -- `x = y`
    have hxy : x = y := sub_eq_zero.mp (norm_eq_zero.mp ht0.symm)
    subst hxy
    have h0 : kobayashiDist Ω x x = 0 :=
      integratedDist_self hx (by rw [kobayashiRoyden_zero hx])
    rw [h0, ← ht0]
    simp
  by_cases hfar : s₀ < 32 * ‖x - y‖
  · -- points far apart: node 14
    refine (h14 x hx y hy).trans (key _ _ (by positivity) ?_ hKfar)
    rw [div_le_div_iff_of_pos_right hsq, div_mul_eq_mul_div, le_div_iff₀ hs₀]
    nlinarith [mul_pos (mul_pos (Real.exp_pos (2 * A + M)) hΔpos) (sub_pos.mpr hfar)]
  push Not at hfar
  by_cases hdx : 2 * ‖x - y‖ ≤ bdist Ω x
  · -- `x` deep: node 12
    exact (lem_18_28_12 hn Ω hD hb hx hy hdx).trans key12
  by_cases hdy : 2 * ‖x - y‖ ≤ bdist Ω y
  · -- `y` deep: node 12 and symmetry
    have h12 := lem_18_28_12 hn Ω hD hb hy hx (by rwa [norm_sub_rev])
    rw [norm_sub_rev, mul_comm (bdist Ω y)] at h12
    rw [hsymm]
    exact h12.trans key12
  -- both near the boundary: node 13
  push Not at hdx hdy
  exact (lem_18_28_13 hn Ω hD hb hC hx hy htpos hfar hdx hdy).trans
    (key _ _ (by positivity) le_rfl hK13)

end CConvexGromov.Paper
