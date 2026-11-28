import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Domains

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 5.2: Oblique chart on the support-adapted two-plane

In the complex affine two-plane `Π(ξ, ζ) = p + ξ • e + ζ • v` attached to an admissible frame
`(p, e, ℓ, v)` with uniform Lipschitz boundary chart parameters `(r_chart, K)`, the domain `Ω`
is the epigraph `{ξ.re > F ξ.im ζ}` on a uniform bidisc `D(0, ρ₁) × D(0, ρ₂)` independent of the
frame, where `F(0, 0) = 0`, `F(0, ζ) ≥ 0` on `‖ζ‖ < ρ₂`, and `y ↦ F(y, ζ)` is `K`-Lipschitz.
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped NNReal

/-- `[lem:oblique-chart]` **Lemma 5.2** (Oblique chart on the support-adapted two-plane). Let
`Ω ⋐ ℂⁿ` be a bounded `ℂ`-convex domain with Lipschitz boundary (`HasLipschitzBoundary Ω`), and
fix chart parameters `r_chart > 0` and `K : ℝ≥0`. There exist bidisc radii `ρ₁ > 0` and `ρ₂ > 0`,
depending only on `Ω` and `(r_chart, K)` (hence chosen before the frame `(p, e, ℓ, v)`), such that
for every admissible frame `(p, e, ℓ, v)` (`IsAdmissibleFrame Ω r_chart K p e ℓ v`) there is a
function `F : ℝ → ℂ → ℝ` satisfying `F 0 0 = 0`, `0 ≤ F 0 ζ` for `‖ζ‖ < ρ₂`,
`|F y₁ ζ - F y₂ ζ| ≤ K * |y₁ - y₂|` for all `y₁, y₂ ∈ ℝ` and `ζ ∈ ℂ`, and
`p + ξ • e + ζ • v ∈ Ω ↔ F ξ.im ζ < ξ.re` whenever `‖ξ‖ < ρ₁` and `‖ζ‖ < ρ₂`. -/
theorem lem_5_2 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart) :
    ∃ ρ₁ ρ₂ : ℝ, 0 < ρ₁ ∧ 0 < ρ₂ ∧
      ∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        ∃ F : ℝ → ℂ → ℝ,
          F 0 0 = 0 ∧
          (∀ ζ : ℂ, ‖ζ‖ < ρ₂ → 0 ≤ F 0 ζ) ∧
          (∀ y₁ y₂ : ℝ, ∀ ζ : ℂ, |F y₁ ζ - F y₂ ζ| ≤ (K : ℝ) * |y₁ - y₂|) ∧
          (∀ ξ ζ : ℂ, ‖ξ‖ < ρ₁ → ‖ζ‖ < ρ₂ →
            (p + ξ • e + ζ • v ∈ Ω ↔ F ξ.im ζ < ξ.re)) := by
  have _ := hb
  have _ := hc
  have _ := hL
  refine ⟨r_chart / 2, r_chart / 2, half_pos hr_chart, half_pos hr_chart, ?_⟩
  intro p e ℓ v hframe
  rcases hframe with ⟨hp, ⟨hr, he, g, hLip, hinv, hchart⟩, hsupp, hv, hℓv⟩
  have hgp : g p = 0 := lipschitzChart_apply_eq_zero hp hr he hLip hinv hchart
  let F : ℝ → ℂ → ℝ := fun y ζ =>
    g (p + ((y : ℂ) * Complex.I) • e + ζ • v) - (inner ℂ e (ζ • v)).re
  refine ⟨F, ?_, ?_, ?_, ?_⟩
  · dsimp [F]
    simp [hgp]
  · intro ζ hζ
    have hx_ball : p + ζ • v ∈ Metric.ball p r_chart := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hv, mul_one]
      linarith
    have hx_not_mem : p + ζ • v ∉ Ω := by
      intro hxΩ
      apply hsupp.apply_ne_of_mem hxΩ
      simp [map_add, map_smul, hℓv]
    have hle : (inner ℂ e ((p + ζ • v) - p)).re ≤ g (p + ζ • v) :=
      not_lt.mp (hx_not_mem ∘ (hchart (p + ζ • v) hx_ball).mpr)
    rw [add_sub_cancel_left] at hle
    dsimp [F]
    simp only [zero_mul, zero_smul, add_zero]
    linarith
  · intro y₁ y₂ ζ
    let x₁ : Cn n := p + ((y₁ : ℂ) * Complex.I) • e + ζ • v
    let x₂ : Cn n := p + ((y₂ : ℂ) * Complex.I) • e + ζ • v
    have hsubF : F y₁ ζ - F y₂ ζ = g x₁ - g x₂ := by
      dsimp [F, x₁, x₂]
      ring
    have hdiff : x₁ - x₂ = (((y₁ - y₂ : ℝ) : ℂ) * Complex.I) • e := by
      dsimp [x₁, x₂]
      rw [Complex.ofReal_sub, sub_mul, sub_smul]
      abel
    have hdist_x : dist x₁ x₂ = |y₁ - y₂| := by
      rw [dist_eq_norm, hdiff, norm_smul, norm_mul, Complex.norm_real, Complex.norm_I,
        Real.norm_eq_abs, he, mul_one, mul_one]
    calc |F y₁ ζ - F y₂ ζ|
        = dist (g x₁) (g x₂) := by rw [hsubF, Real.dist_eq]
      _ ≤ (K : ℝ) * dist x₁ x₂ := hLip.dist_le_mul x₁ x₂
      _ = (K : ℝ) * |y₁ - y₂| := by rw [hdist_x]
  · intro ξ ζ hξ hζ
    let x : Cn n := p + ξ • e + ζ • v
    have hx_ball : x ∈ Metric.ball p r_chart := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hx_sub : x - p = ξ • e + ζ • v := by dsimp [x]; abel
      rw [hx_sub]
      calc ‖ξ • e + ζ • v‖
          ≤ ‖ξ • e‖ + ‖ζ • v‖ := norm_add_le _ _
        _ = ‖ξ‖ + ‖ζ‖ := by rw [norm_smul, norm_smul, he, hv, mul_one, mul_one]
        _ < r_chart := by linarith
    have hg_eq : g x = g (p + ((ξ.im : ℂ) * Complex.I) • e + ζ • v) := by
      have hξ_eq : ξ • e = (ξ.re : ℂ) • e + ((ξ.im : ℂ) * Complex.I) • e := by
        rw [← add_smul, Complex.re_add_im]
      have hx_decomp :
          x = (p + ((ξ.im : ℂ) * Complex.I) • e + ζ • v) + (ξ.re : ℂ) • e := by
        change p + ξ • e + ζ • v = _
        rw [hξ_eq]
        abel
      rw [hx_decomp, hinv]
    have hre_eq : (inner ℂ e (x - p)).re = ξ.re + (inner ℂ e (ζ • v)).re := by
      have hx_sub : x - p = ξ • e + ζ • v := by dsimp [x]; abel
      rw [hx_sub, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he]
      simp [Complex.add_re]
    rw [hchart x hx_ball, hg_eq, hre_eq]
    dsimp [F]
    exact ⟨fun h => by linarith, fun h => by linarith⟩

end CConvexGromov.Paper
