import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Paper.S05.Prop_5_7
import CConvexGromov.Paper.S05.Prop_5_8

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 1.6: Directional power law on Lipschitz `ℂ`-convex domains

On a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` with Lipschitz boundary whose Kobayashi distance is Gromov
hyperbolic, fixing Lipschitz boundary chart parameters `(r_chart, K)` (`r_chart > 0`) yields a
single exponent `0 < α < 1 / 2` together with constants `C > 0`, `A ≥ 1`, and `t₁ > 0` (depending
only on `Ω` and `(r_chart, K)`) such that both the global directional radius bound
`dirRadius Ω z v ≤ C * bdist Ω z ^ α` (`z ∈ Ω`, `v ≠ 0`) and the relative two-depth estimate
`dirRadius Ω (p + s • e) v ≤ A * (s / t) ^ α * dirRadius Ω (p + t • e) v` (`0 < s ≤ t ≤ t₁`) along
every `(r_chart, K)`-admissible frame hold simultaneously.
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped NNReal

/-- First part of Theorem 1.6 (atlas-free global directional power bound): on a bounded `ℂ`-convex
domain `Ω ⋐ ℂⁿ` with Lipschitz boundary whose Kobayashi distance is Gromov hyperbolic, there exist
`C > 0` and `0 < α < 1 / 2` (depending only on `Ω`, chosen before `z` and `v`) such that
`dirRadius Ω z v ≤ C * bdist Ω z ^ α` for all `z ∈ Ω` and `v ≠ 0`. -/
theorem thm_1_6_1 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ α < 1 / 2 ∧
      ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C * bdist Ω z ^ α := by
  by_cases hn : 1 ≤ n
  · obtain ⟨α, c, δ₀, hα0, hα1, hc_pos, hδ₀_pos, hcara⟩ := prop_5_8 Ω hb hc hL hG
    let C : ℝ := max c⁻¹ ((Metric.diam Ω + 1) / δ₀ ^ α)
    have hC_pos : 0 < C := lt_max_of_lt_left (inv_pos.mpr hc_pos)
    refine ⟨C, α, hC_pos, hα0, hα1, ?_⟩
    intro z hz v hv
    have hΩ : IsOpen Ω := hc.isOpen
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
    have hr_pos : 0 < dirRadius Ω z v := dirRadius_pos hΩ hb hz hv
    have hr_diam : dirRadius Ω z v ≤ Metric.diam Ω := dirRadius_le_diam_of_bounded hb hz hv
    by_cases hδ : bdist Ω z < δ₀
    · have hle : c * bdist Ω z ^ (-α) * ‖v‖ ≤ ‖v‖ / dirRadius Ω z v :=
        (hcara z hz hδ v).trans
          ((caratheodoryReiffen_le_kobayashiRoyden hΩ hz v).trans
            (kobayashiRoyden_le_dirSupportGauge hΩ hb hz v))
      have hmul_r : (c * bdist Ω z ^ (-α) * ‖v‖) * dirRadius Ω z v ≤ ‖v‖ :=
        (le_div_iff₀ hr_pos).mp hle
      have hmul_v : ‖v‖ * (c * bdist Ω z ^ (-α) * dirRadius Ω z v) ≤ ‖v‖ * 1 := by
        linarith
      have hc_mul : c * bdist Ω z ^ (-α) * dirRadius Ω z v ≤ 1 :=
        le_of_mul_le_mul_left hmul_v hv_pos
      have hrpow_mul : bdist Ω z ^ α * bdist Ω z ^ (-α) = 1 := by
        rw [← Real.rpow_add hbd_pos, add_neg_cancel, Real.rpow_zero]
      calc dirRadius Ω z v
          = (c⁻¹ * c) * (bdist Ω z ^ α * bdist Ω z ^ (-α)) * dirRadius Ω z v := by
            rw [inv_mul_cancel₀ hc_pos.ne', hrpow_mul, one_mul, one_mul]
        _ = (c⁻¹ * bdist Ω z ^ α) * (c * bdist Ω z ^ (-α) * dirRadius Ω z v) := by ring
        _ ≤ (c⁻¹ * bdist Ω z ^ α) * 1 :=
            mul_le_mul_of_nonneg_left hc_mul
              (mul_nonneg (inv_nonneg.mpr hc_pos.le) (Real.rpow_nonneg hbd_pos.le α))
        _ = c⁻¹ * bdist Ω z ^ α := mul_one _
        _ ≤ C * bdist Ω z ^ α :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hbd_pos.le α)
    · push Not at hδ
      have hδ_rpow_pos : 0 < δ₀ ^ α := Real.rpow_pos_of_pos hδ₀_pos α
      have hrpow_le : δ₀ ^ α ≤ bdist Ω z ^ α := Real.rpow_le_rpow hδ₀_pos.le hδ hα0.le
      have hdiam_pos : 0 ≤ Metric.diam Ω + 1 := by linarith [Metric.diam_nonneg (s := Ω)]
      calc dirRadius Ω z v
          ≤ Metric.diam Ω := hr_diam
        _ ≤ Metric.diam Ω + 1 := le_add_of_nonneg_right zero_le_one
        _ = ((Metric.diam Ω + 1) / δ₀ ^ α) * δ₀ ^ α :=
            (div_mul_cancel₀ _ hδ_rpow_pos.ne').symm
        _ ≤ ((Metric.diam Ω + 1) / δ₀ ^ α) * bdist Ω z ^ α :=
            mul_le_mul_of_nonneg_left hrpow_le (div_nonneg hdiam_pos hδ_rpow_pos.le)
        _ ≤ C * bdist Ω z ^ α :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hbd_pos.le α)
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨1, 1 / 4, by norm_num, by norm_num, by norm_num, ?_⟩
    intro _ _ v hv
    exfalso
    apply hv
    ext k
    exact Fin.elim0 k

/-- Second part of Theorem 1.6 (relative two-depth power estimate along admissible frames): for any
fixed Lipschitz boundary chart parameters `r_chart > 0` and `K : ℝ≥0`, there exist `A ≥ 1`,
`t₁ > 0`, and `0 < α < 1 / 2` (depending only on `Ω` and `(r_chart, K)`, chosen before the frame
`(p, e, ℓ, v)` and depths `s, t`) such that
`dirRadius Ω (p + s • e) v ≤ A * (s / t) ^ α * dirRadius Ω (p + t • e) v` for every
`(r_chart, K)`-admissible frame and all `0 < s ≤ t ≤ t₁`. -/
theorem thm_1_6_2 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart) :
    ∃ A t₁ α : ℝ, 1 ≤ A ∧ 0 < t₁ ∧ 0 < α ∧ α < 1 / 2 ∧
      ∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ t₁ →
          dirRadius Ω (p + (s : ℂ) • e) v ≤
            A * (s / t) ^ α * dirRadius Ω (p + (t : ℂ) • e) v := by
  obtain ⟨α, r₀, A, hα0, hα1, hr₀, hA, hbound⟩ := prop_5_7_1 Ω hb hc hL hG r_chart K hr_chart
  exact ⟨A, r₀, α, hA, hr₀, hα0, hα1, hbound⟩

/-- `[thm:lipschitz]` **Theorem 1.6** (Directional power law on Lipschitz domains). Let `Ω ⋐ ℂⁿ` be
a bounded `ℂ`-convex domain with Lipschitz boundary (`HasLipschitzBoundary Ω`), suppose that
`(Ω, k_Ω)` is Gromov hyperbolic (`IsGromovHyperbolicFor (kobayashiDist Ω) Ω`), and fix Lipschitz
boundary atlas parameters `r_chart > 0` and `K : ℝ≥0`. There exist constants `C > 0`,
`A ≥ 1`, `t₁ > 0`, and `0 < α < 1 / 2`, depending only on `Ω` and `(r_chart, K)` (chosen before
points `z`, directions `v`, frames `(p, e, ℓ, v)`, and depths `s, t`), such that:
1. `dirRadius Ω z v ≤ C * bdist Ω z ^ α` for all `z ∈ Ω` and `v ≠ 0`; and
2. for every admissible frame `(p, e, ℓ, v)` of this atlas (`IsAdmissibleFrame Ω r_chart K p e ℓ v`)
 and all `0 < s ≤ t ≤ t₁`,
 `dirRadius Ω (p + s • e) v ≤ A * (s / t) ^ α * dirRadius Ω (p + t • e) v`. -/
theorem thm_1_6 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart) :
    ∃ C A t₁ α : ℝ, 0 < C ∧ 1 ≤ A ∧ 0 < t₁ ∧ 0 < α ∧ α < 1 / 2 ∧
      (∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C * bdist Ω z ^ α) ∧
      (∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ t₁ →
          dirRadius Ω (p + (s : ℂ) • e) v ≤
            A * (s / t) ^ α * dirRadius Ω (p + (t : ℂ) • e) v) := by
  obtain ⟨C₁, α₁, hC₁, hα₁_pos, hα₁_lt, hbound₁⟩ := thm_1_6_1 Ω hb hc hL hG
  obtain ⟨A, t₁, α₂, hA, ht₁, hα₂_pos, hα₂_lt, hbound₂⟩ :=
    thm_1_6_2 Ω hb hc hL hG r_chart K hr_chart
  let α : ℝ := min α₁ α₂
  have hα_pos : 0 < α := lt_min hα₁_pos hα₂_pos
  have hα_lt : α < 1 / 2 := (min_le_left α₁ α₂).trans_lt hα₁_lt
  have hα_le₁ : α ≤ α₁ := min_le_left α₁ α₂
  have hα_le₂ : α ≤ α₂ := min_le_right α₁ α₂
  let M : ℝ := max 1 ((Metric.diam Ω + 1) ^ (α₁ - α))
  have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  let C : ℝ := C₁ * M
  have hC_pos : 0 < C := mul_pos hC₁ hM_pos
  refine ⟨C, A, t₁, α, hC_pos, hA, ht₁, hα_pos, hα_lt, ?_, ?_⟩
  · intro z hz v hv
    have hn : 1 ≤ n := by
      by_contra hn0
      have h0 : n = 0 := by omega
      subst h0
      apply hv
      ext k
      exact Fin.elim0 k
    have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hc.isOpen hb hz
    have hbd_diam : bdist Ω z ≤ Metric.diam Ω :=
      bdist_le_diam_of_isBounded hn ⟨z, hz⟩ hb (subset_closure hz)
    by_cases hbd1 : bdist Ω z ≤ 1
    · have hrpow_le : bdist Ω z ^ α₁ ≤ M * bdist Ω z ^ α := by
        calc bdist Ω z ^ α₁
            ≤ 1 * bdist Ω z ^ α := by
              rw [one_mul]
              exact Real.rpow_le_rpow_of_exponent_ge hbd_pos hbd1 hα_le₁
          _ ≤ M * bdist Ω z ^ α :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hbd_pos.le α)
      calc dirRadius Ω z v
          ≤ C₁ * bdist Ω z ^ α₁ := hbound₁ z hz v hv
        _ ≤ C₁ * (M * bdist Ω z ^ α) := mul_le_mul_of_nonneg_left hrpow_le hC₁.le
        _ = C * bdist Ω z ^ α := by dsimp [C]; ring
    · push Not at hbd1
      have hbd_le_diam1 : bdist Ω z ≤ Metric.diam Ω + 1 :=
        hbd_diam.trans (le_add_of_nonneg_right zero_le_one)
      have hrpow_split : bdist Ω z ^ α₁ = bdist Ω z ^ (α₁ - α) * bdist Ω z ^ α := by
        rw [← Real.rpow_add hbd_pos, sub_add_cancel]
      have hrpow_le : bdist Ω z ^ (α₁ - α) ≤ M :=
        (Real.rpow_le_rpow hbd_pos.le hbd_le_diam1 (sub_nonneg.mpr hα_le₁)).trans
          (le_max_right _ _)
      calc dirRadius Ω z v
          ≤ C₁ * bdist Ω z ^ α₁ := hbound₁ z hz v hv
        _ = C₁ * (bdist Ω z ^ (α₁ - α) * bdist Ω z ^ α) := by rw [hrpow_split]
        _ ≤ C₁ * (M * bdist Ω z ^ α) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_right hrpow_le (Real.rpow_nonneg hbd_pos.le α))
              hC₁.le
        _ = C * bdist Ω z ^ α := by dsimp [C]; ring
  · intro p e ℓ v hframe s t hs hst ht
    have ht_pos : 0 < t := hs.trans_le hst
    have hq_pos : 0 < s / t := div_pos hs ht_pos
    have hq_le_one : s / t ≤ 1 := by
      calc s / t ≤ t / t := div_le_div_of_nonneg_right hst ht_pos.le
        _ = 1 := div_self ht_pos.ne'
    have hrpow_le : (s / t) ^ α₂ ≤ (s / t) ^ α :=
      Real.rpow_le_rpow_of_exponent_ge hq_pos hq_le_one hα_le₂
    calc dirRadius Ω (p + (s : ℂ) • e) v
        ≤ A * (s / t) ^ α₂ * dirRadius Ω (p + (t : ℂ) • e) v :=
          hbound₂ p e ℓ v hframe s t hs hst ht
      _ ≤ A * (s / t) ^ α * dirRadius Ω (p + (t : ℂ) • e) v :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hrpow_le (zero_le_one.trans hA))
            (dirRadius_nonneg Ω (p + (t : ℂ) • e) v)

end CConvexGromov.Paper
