import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Paper.S01.Thm_1_6
import CConvexGromov.Paper.S06.Thm_6_1

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Corollary 6.13: Bi-Hölder boundary comparison on Lipschitz domains

Paper reference: Section 6.6, Corollary 6.13 (`[cor:lipschitz]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped Topology

/-- [cor:lipschitz] **Corollary 6.13, Part 1** (Directional power bound exponent `0 < α < 1 / 2`
supplied by Theorem 1.6). Let `Ω ⋐ ℂⁿ` (`n ≥ 2`) be a bounded `ℂ`-convex domain with Lipschitz
boundary such that `(Ω, kobayashiDist Ω)` is Gromov hyperbolic. Then there exist `C_r > 0` and
`0 < α < 1 / 2` depending only on `Ω` such that `dirRadius Ω z v ≤ C_r * bdist Ω z ^ α` for all
`z ∈ Ω` and `v ≠ 0`. -/
theorem cor_6_13_power {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω) :
    ∃ C_r α : ℝ, 0 < C_r ∧ 0 < α ∧ α < 1 / 2 ∧
      ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ α := by
  let _ := hn
  exact thm_1_6_1 Ω hb hc hL hG

/-- [cor:lipschitz] **Corollary 6.13, Part 2** (Two-sided interior Gromov-product bound with
upper coefficient `B / α`). For any `0 < α < 1 / 2` and `C_r > 0` satisfying
`dirRadius Ω z v ≤ C_r * bdist Ω z ^ α` on `Ω`, any `o ∈ Ω`, `R > max 1 (3 * Metric.diam Ω)`, and
any `A ≥ 0`, `B > 0` satisfying `(6.3)`, there exists `C₀ ≥ 0` such that
`(1 / 4) * log (R / boundarySep Ω x y) - C₀ ≤ (x | y)_o ≤ (B / α) * log (R / boundarySep Ω x y) + C₀`
for all `x, y ∈ Ω`. -/
theorem cor_6_13_gromov_product {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (C_r α : ℝ) (hCr : 0 < C_r) (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrad : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ α)
    (o : Cn n) (ho : o ∈ Ω) (R A B : ℝ)
    (hR : max 1 (3 * Metric.diam Ω) < R) (hA : 0 ≤ A) (hB : 0 < B)
    (hlog : ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        (1 / 4 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
          gromovProductAt (kobayashiDist Ω) o x y ∧
        gromovProductAt (kobayashiDist Ω) o x y ≤
          (B / α) * Real.log (R / boundarySep Ω x y) + C₀ := by
  have hm : 1 ≤ 1 / α := one_le_one_div hα (by linarith [hα2])
  have hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / (1 / α)) := by
    intro z hz v hv
    rw [one_div_one_div]
    exact hrad z hz v hv
  obtain ⟨C₀, hC₀, hgp⟩ :=
    thm_6_1_gromov_product (by omega) Ω hb hc hL hG (1 / α) C_r hm hCr hmc o ho R A B hR hA hB hlog
  refine ⟨C₀, hC₀, fun x hx y hy => ?_⟩
  rw [← mul_one_div B α]
  exact hgp x hx y hy

/-- [cor:lipschitz] **Corollary 6.13, Part 3** (Sequential Gromov-boundary identification and
visual comparison `(6.26)` with exponents `(ε / 4, ε B / α)`). Under the hypotheses of
`cor_6_13_gromov_product`, Gromov sequences and equivalence classes in `Ω` correspond topologically
to `frontier Ω`, and distinct boundary points `p ≠ q ∈ frontier Ω` satisfy the two-sided asymptotic
Gromov-product estimate `(6.20)` with coefficients `(1 / 4, B / α)`. -/
theorem cor_6_13_boundary_seq {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (C_r α : ℝ) (hCr : 0 < C_r) (hα : 0 < α) (hα2 : α < 1 / 2)
    (hrad : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ α)
    (o : Cn n) (ho : o ∈ Ω) (R A B : ℝ)
    (hR : max 1 (3 * Metric.diam Ω) < R) (hA : 0 ≤ A) (hB : 0 < B)
    (hlog : ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) :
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
                (B / α) * Real.log (R / ‖p - q‖) + C₀ + η) := by
  have hm : 1 ≤ 1 / α := one_le_one_div hα (by linarith [hα2])
  have hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / (1 / α)) := by
    intro z hz v hv
    rw [one_div_one_div]
    exact hrad z hz v hv
  obtain ⟨h1, h2, C₀, hC₀, h3⟩ :=
    thm_6_1_boundary_seq (by omega) Ω hb hc hL hG (1 / α) C_r hm hCr hmc o ho R A B hR hA hB hlog
  refine ⟨h1, h2, C₀, hC₀, fun p hp q hq hpq x y hx hy hxp hyq η hη => ?_⟩
  refine (h3 p hp q hq hpq x y hx hy hxp hyq η hη).mono fun j hj => ?_
  rw [← mul_one_div B α]
  exact hj

/-- [cor:lipschitz] **Corollary 6.13** (Bi-Hölder boundary comparison on Lipschitz domains). Let
`Ω ⋐ ℂⁿ`, `n ≥ 2`, be a bounded `ℂ`-convex domain with Lipschitz boundary such that
`(Ω, kobayashiDist Ω)` is Gromov hyperbolic. Then there exist `C_r > 0` and `0 < α < 1 / 2`
(from Theorem 1.6, depending only on `Ω`) such that `dirRadius Ω z v ≤ C_r * bdist Ω z ^ α` on `Ω`,
and for every `o ∈ Ω` and `R > max 1 (3 * Metric.diam Ω)`:
1. `(6.3)` holds for some `A ≥ 0` and `B > 0`; and
2. for every `A ≥ 0` and `B > 0` satisfying `(6.3)`, both the two-sided interior Gromov-product
 estimate `(6.4)` and the sequential Gromov-boundary identification and asymptotic boundary
 Gromov-product bounds `(6.20)` hold with coefficients `(1 / 4, B / α)` (corresponding to visual
 exponents `(ε / 4, ε B / α)` in `(6.26)`).

Encoding notes:
- Constant dependency: `C_r` and `α` are chosen before `(o, R, A, B)` so they depend only on `Ω`;
 `C₀` is chosen after `(o, R, A, B)` and before `(x, y)` or `(p, q, η)`.
- Gromov boundary & visual metrics: encoded sequentially via `gromovProductAt` and
 `(6.20)` on `frontier Ω`, matching `thm_6_1_boundary_seq`.
- Multi-part split: combines `cor_6_13_power`, `thm_6_1_log_upper`, `cor_6_13_gromov_product`, and
 `cor_6_13_boundary_seq`. -/
theorem cor_6_13 {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω) :
    ∃ C_r α : ℝ, 0 < C_r ∧ 0 < α ∧ α < 1 / 2 ∧
      (∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ α) ∧
      ∀ o ∈ Ω, ∀ R : ℝ, max 1 (3 * Metric.diam Ω) < R →
        (∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
          ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) ∧
        ∀ A B : ℝ, 0 ≤ A → 0 < B →
          (∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) →
          (∃ C₀ : ℝ, 0 ≤ C₀ ∧
            ∀ x ∈ Ω, ∀ y ∈ Ω,
              (1 / 4 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
                gromovProductAt (kobayashiDist Ω) o x y ∧
              gromovProductAt (kobayashiDist Ω) o x y ≤
                (B / α) * Real.log (R / boundarySep Ω x y) + C₀) ∧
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
                      (B / α) * Real.log (R / ‖p - q‖) + C₀ + η) := by
  obtain ⟨C_r, α, hCr, hα, hα2, hrad⟩ := cor_6_13_power hn Ω hb hc hL hG
  refine ⟨C_r, α, hCr, hα, hα2, hrad, fun o ho R hR => ⟨?_, ?_⟩⟩
  · exact thm_6_1_log_upper (by omega) Ω hb hc hL o ho R hR
  · intro A B hA hB hlog
    exact ⟨cor_6_13_gromov_product hn Ω hb hc hL hG C_r α hCr hα hα2 hrad o ho R A B hR hA hB hlog,
      cor_6_13_boundary_seq hn Ω hb hc hL hG C_r α hCr hα hα2 hrad o ho R A B hR hA hB hlog⟩

end CConvexGromov.Paper
