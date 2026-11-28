import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.NikolovAndreev
import CConvexGromov.Paper.S06.Thm_6_1

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Corollary 6.9: Quantitative boundary comparison for Dini-smooth boundaries

Paper reference: Section 6.5, Corollary 6.9 (`[cor:dini]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped Topology

/-- [cor:dini] **Corollary 6.9, Part 1** (Logarithmic upper bound with `B = 1 / 2` on Dini-smooth
domains). Let `Ω ⋐ ℂⁿ` (`n ≥ 1`) be a bounded domain whose boundary is `C¹` Dini-smooth (around
each `p ∈ frontier Ω`, there is a `C¹` local defining function `ρ` whose unit normal on
`frontier Ω ∩ B(p, r)` has a monotone modulus of continuity `w` with `w 0 = 0` and
`∫₀¹ (w t / t) dt < ∞`). Fix `o ∈ Ω` and `R > max 1 (3 * Metric.diam Ω)`. Then there exists
`A ≥ 0` such that `kobayashiDist Ω o z ≤ A + (1 / 2) * log (R / bdist Ω z)` for all `z ∈ Ω`
(derived in the paper from Nikolov–Andreev `(6.23)`). -/
theorem cor_6_9_log_upper {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω)
    (hdini : ∀ p ∈ frontier Ω, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsLocalDefiningFunction 1 Ω p ρ ∧
      w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
      (∀ q ∈ frontier Ω ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
      (∀ q₁ ∈ frontier Ω ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r,
        ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖))
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + (1 / 2 : ℝ) * Real.log (R / bdist Ω z) := by
  obtain ⟨C_star, hC_star, hna⟩ := Cited.nikolovAndreev_dini hn Ω hD hb hdini
  have hbo_pos : 0 < bdist Ω o := bdist_pos_of_isBounded hn hD.isOpen hb ho
  have hsbo_pos : 0 < Real.sqrt (bdist Ω o) := Real.sqrt_pos.mpr hbo_pos
  have hbo_le_diam : bdist Ω o ≤ Metric.diam Ω :=
    bdist_le_diam_of_isBounded hn ⟨o, ho⟩ hb (subset_closure ho)
  have hdiam_pos : 0 < Metric.diam Ω := lt_of_lt_of_le hbo_pos hbo_le_diam
  have hsdiam_pos : 0 < Real.sqrt (Metric.diam Ω) := Real.sqrt_pos.mpr hdiam_pos
  have hR_pos : 0 < R := lt_trans zero_lt_one (lt_of_le_of_lt (le_max_left _ _) hR)
  have hsR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR_pos
  let C₂ : ℝ := C_star * Metric.diam Ω / Real.sqrt (bdist Ω o)
  have hC₂_pos : 0 < C₂ := div_pos (mul_pos hC_star hdiam_pos) hsbo_pos
  let K₀ : ℝ := (Real.sqrt (Metric.diam Ω) + C₂) / Real.sqrt R
  have hK₀_pos : 0 < K₀ := div_pos (add_pos hsdiam_pos hC₂_pos) hsR_pos
  refine ⟨max 0 (Real.log K₀), le_max_left _ _, fun z hz => ?_⟩
  let T : ℝ := bdist Ω z
  have hT_pos : 0 < T := bdist_pos_of_isBounded hn hD.isOpen hb hz
  have hsT_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT_pos
  have hT_le_diam : T ≤ Metric.diam Ω :=
    bdist_le_diam_of_isBounded hn ⟨o, ho⟩ hb (subset_closure hz)
  have hsT_le : Real.sqrt T ≤ Real.sqrt (Metric.diam Ω) := Real.sqrt_le_sqrt hT_le_diam
  have hdist_le : ‖o - z‖ ≤ Metric.diam Ω := by
    rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hb ho hz
  have hRT_pos : 0 < R / T := div_pos hR_pos hT_pos
  have hsRT_pos : 0 < Real.sqrt (R / T) := Real.sqrt_pos.mpr hRT_pos
  have harg_pos : 0 < 1 + C_star * ‖o - z‖ / Real.sqrt (bdist Ω o * T) := by
    have hnn : 0 ≤ C_star * ‖o - z‖ / Real.sqrt (bdist Ω o * T) :=
      div_nonneg (mul_nonneg hC_star.le (norm_nonneg _)) (Real.sqrt_nonneg _)
    linarith
  have harg_le : 1 + C_star * ‖o - z‖ / Real.sqrt (bdist Ω o * T) ≤ K₀ * Real.sqrt (R / T) := by
    calc 1 + C_star * ‖o - z‖ / Real.sqrt (bdist Ω o * T)
        = 1 + (C_star * ‖o - z‖ / Real.sqrt (bdist Ω o)) / Real.sqrt T := by
          rw [Real.sqrt_mul hbo_pos.le T, div_mul_eq_div_div]
      _ ≤ 1 + C₂ / Real.sqrt T := by
          have hnum : C_star * ‖o - z‖ / Real.sqrt (bdist Ω o) ≤ C₂ :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdist_le hC_star.le) hsbo_pos.le
          exact add_le_add_right (div_le_div_of_nonneg_right hnum hsT_pos.le) 1
      _ = ((Real.sqrt T + C₂) / Real.sqrt R) * Real.sqrt (R / T) := by
          rw [Real.sqrt_div hR_pos.le T]
          field_simp [hsR_pos.ne', hsT_pos.ne']
      _ ≤ K₀ * Real.sqrt (R / T) := by
          refine mul_le_mul_of_nonneg_right ?_ hsRT_pos.le
          exact div_le_div_of_nonneg_right (add_le_add hsT_le le_rfl) hsR_pos.le
  calc kobayashiDist Ω o z
      ≤ Real.log (1 + C_star * ‖o - z‖ / Real.sqrt (bdist Ω o * T)) := hna o ho z hz
    _ ≤ Real.log (K₀ * Real.sqrt (R / T)) := Real.log_le_log harg_pos harg_le
    _ = Real.log K₀ + Real.log (Real.sqrt (R / T)) := Real.log_mul hK₀_pos.ne' hsRT_pos.ne'
    _ = Real.log K₀ + (1 / 2 : ℝ) * Real.log (R / T) := by
        rw [Real.log_sqrt hRT_pos.le]
        ring
    _ ≤ max 0 (Real.log K₀) + (1 / 2 : ℝ) * Real.log (R / T) :=
        add_le_add (le_max_right 0 (Real.log K₀)) le_rfl

/-- [cor:dini] **Corollary 6.9, Part 2** (Two-sided interior Gromov-product bound with `B = 1 / 2`).
Under the hypotheses of Theorem 6.1 together with `C¹` Dini-smoothness of `∂Ω`, there exists
`C₀ ≥ 0` such that for all `x, y ∈ Ω`,
`(1 / 4) * log (R / boundarySep Ω x y) - C₀ ≤ (x | y)_o ≤ (1 / 2) * m * log (R / boundarySep Ω x y) + C₀`. -/
theorem cor_6_9_gromov_product {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (hdini : ∀ p ∈ frontier Ω, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsLocalDefiningFunction 1 Ω p ρ ∧
      w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
      (∀ q ∈ frontier Ω ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
      (∀ q₁ ∈ frontier Ω ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r,
        ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖))
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        (1 / 4 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
          gromovProductAt (kobayashiDist Ω) o x y ∧
        gromovProductAt (kobayashiDist Ω) o x y ≤
          (1 / 2 : ℝ) * m * Real.log (R / boundarySep Ω x y) + C₀ := by
  obtain ⟨A, hA, hlog⟩ := cor_6_9_log_upper hn Ω hc.isDomain hb hdini o ho R hR
  exact thm_6_1_gromov_product hn Ω hb hc hL hG m C_r hm hCr hmc o ho R A (1 / 2) hR hA
    (by norm_num) hlog

/-- [cor:dini] **Corollary 6.9, Part 3** (Sequential Gromov-boundary identification and visual
exponents `(1 / 4, m / 2)`, paper `(6.21)`–`(6.22)`). Under the hypotheses of Corollary 6.9,
Gromov sequences and equivalence classes in `Ω` correspond topologically to `frontier Ω`, and
there exists `C₀ ≥ 0` such that for all distinct `p, q ∈ frontier Ω`, all sequences `x, y` in `Ω`
converging to `p, q`, and every `η > 0`, eventually
`(1 / 4) * log (R / ‖p - q‖) - C₀ - η ≤ (x j | y j)_o ≤ (1 / 2) * m * log (R / ‖p - q‖) + C₀ + η`. -/
theorem cor_6_9_boundary_seq {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (hdini : ∀ p ∈ frontier Ω, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsLocalDefiningFunction 1 Ω p ρ ∧
      w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
      (∀ q ∈ frontier Ω ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
      (∀ q₁ ∈ frontier Ω ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r,
        ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖))
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    (∀ x : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) →
      (Filter.Tendsto
        (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (x jk.2))
        (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
        ∃ p ∈ frontier Ω, Filter.Tendsto x Filter.atTop (𝓝 p))) ∧
    (∀ p ∈ frontier Ω, ∀ x y : ℕ → Cn n,
      (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
      Filter.Tendsto x Filter.atTop (𝓝 p) →
        (Filter.Tendsto
          (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (y jk.2))
          (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
          Filter.Tendsto y Filter.atTop (𝓝 p))) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, p ≠ q →
        ∀ x y : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
          Filter.Tendsto x Filter.atTop (𝓝 p) → Filter.Tendsto y Filter.atTop (𝓝 q) →
          ∀ η : ℝ, 0 < η →
            ∀ᶠ j in Filter.atTop,
              (1 / 4 : ℝ) * Real.log (R / ‖p - q‖) - C₀ - η ≤
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
              gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                (1 / 2 : ℝ) * m * Real.log (R / ‖p - q‖) + C₀ + η) := by
  obtain ⟨A, hA, hlog⟩ := cor_6_9_log_upper hn Ω hc.isDomain hb hdini o ho R hR
  exact thm_6_1_boundary_seq hn Ω hb hc hL hG m C_r hm hCr hmc o ho R A (1 / 2) hR hA
    (by norm_num) hlog

/-- [cor:dini] **Corollary 6.9** (Dini-smooth boundary). Under the hypotheses of Theorem 6.1,
suppose in addition that `∂Ω` is `C¹` Dini-smooth (its unit normal in local `C¹` defining charts
admits a modulus of continuity `w` satisfying `∫₀¹ (w t / t) dt < ∞`). Fix `o ∈ Ω` and
`R > max 1 (3 * Metric.diam Ω)`. Then:
1. *(Logarithmic upper bound with `B = 1 / 2`)* `(6.3)` holds with `B = 1 / 2` and some `A ≥ 0`.
2. *(Interior Gromov-product bound)* There exists `C₀ ≥ 0` such that
 `(1 / 4) * log (R / boundarySep Ω x y) - C₀ ≤ (x | y)_o ≤ (1 / 2) * m * log (R / boundarySep Ω x y) + C₀`
 for all `x, y ∈ Ω`.
3. *(Sequential Gromov-boundary comparison `(6.21)`–`(6.22)`)* Gromov sequences and equivalence
 classes in `Ω` correspond topologically to `frontier Ω`, and distinct boundary points
 `p ≠ q ∈ frontier Ω` satisfy the two-sided asymptotic Gromov-product estimate `(6.20)` with
 coefficients `(1 / 4, m / 2)` (corresponding to visual exponents `(ε / 4, ε m / 2)` and inverse
 Hölder exponent `2 / (ε m)`).

Encoding notes:
- Constant dependency: `A` and `C₀` depend only on `(Ω, m, C_r, o, R)` (and the Lipschitz,
 Dini-smooth, and Gromov-hyperbolicity data of `Ω`), and are chosen before `(z, x, y, p, q, η)`.
- Dini-smoothness is expressed directly in `Foundations/` vocabulary via `IsLocalDefiningFunction 1`,
 `realGrad`, and `MeasureTheory.IntegrableOn` without introducing a local definition.
- Gromov boundary & visual metrics: encoded sequentially via `gromovProductAt` and
 `(6.20)` on `frontier Ω`, matching `thm_6_1_boundary_seq`.
- Multi-part split: conjunction of `cor_6_9_log_upper`, `cor_6_9_gromov_product`, and
 `cor_6_9_boundary_seq`. -/
theorem cor_6_9 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (hdini : ∀ p ∈ frontier Ω, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsLocalDefiningFunction 1 Ω p ρ ∧
      w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
      (∀ q ∈ frontier Ω ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
      (∀ q₁ ∈ frontier Ω ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r,
        ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖))
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    (∃ A : ℝ, 0 ≤ A ∧
      ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + (1 / 2 : ℝ) * Real.log (R / bdist Ω z)) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        (1 / 4 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
          gromovProductAt (kobayashiDist Ω) o x y ∧
        gromovProductAt (kobayashiDist Ω) o x y ≤
          (1 / 2 : ℝ) * m * Real.log (R / boundarySep Ω x y) + C₀) ∧
    ((∀ x : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) →
      (Filter.Tendsto
        (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (x jk.2))
        (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
        ∃ p ∈ frontier Ω, Filter.Tendsto x Filter.atTop (𝓝 p))) ∧
    (∀ p ∈ frontier Ω, ∀ x y : ℕ → Cn n,
      (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
      Filter.Tendsto x Filter.atTop (𝓝 p) →
        (Filter.Tendsto
          (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (y jk.2))
          (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
          Filter.Tendsto y Filter.atTop (𝓝 p))) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, p ≠ q →
        ∀ x y : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
          Filter.Tendsto x Filter.atTop (𝓝 p) → Filter.Tendsto y Filter.atTop (𝓝 q) →
          ∀ η : ℝ, 0 < η →
            ∀ᶠ j in Filter.atTop,
              (1 / 4 : ℝ) * Real.log (R / ‖p - q‖) - C₀ - η ≤
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
              gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                (1 / 2 : ℝ) * m * Real.log (R / ‖p - q‖) + C₀ + η)) := by
  exact ⟨cor_6_9_log_upper hn Ω hc.isDomain hb hdini o ho R hR,
    cor_6_9_gromov_product hn Ω hb hc hL hG m C_r hm hCr hmc hdini o ho R hR,
    cor_6_9_boundary_seq hn Ω hb hc hL hG m C_r hm hCr hmc hdini o ho R hR⟩

end CConvexGromov.Paper
