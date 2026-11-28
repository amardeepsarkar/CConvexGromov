import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.BgntDiscs
import CConvexGromov.Paper.S02.Lem_2_5
import CConvexGromov.Paper.S05.Lem_5_2

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 5.3: Uniform shrinking and small-depth monotonicity of slice radii

Along admissible frames `(p, e, ℓ, v)` with uniform Lipschitz boundary chart parameters
`(r_chart, K)` on a bounded Gromov hyperbolic `ℂ`-convex domain `Ω` with Lipschitz boundary, the
directional radii `R_{p,e,v}(r) = dirRadius Ω (p + r • e) v` tend to `0` as `r ↓ 0` uniformly in
the frame, and are nondecreasing in `r` on a uniform small-depth interval `(0, r₀]`.
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped NNReal

private lemma false_of_isAdmissibleFrame_of_lt_two {n : ℕ} (hn : ¬ 2 ≤ n)
    {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) : False := by
  have hv_ne : v ≠ 0 := by
    intro hv0
    have := h.norm_v
    simp [hv0] at this
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · apply hv_ne
    ext k
    exact Fin.elim0 k
  · have hv0 : v.ofLp 0 ≠ 0 := by
      intro h0
      apply hv_ne
      ext k
      rw [Subsingleton.elim k 0]
      simpa using h0
    have he_eq : e = (e.ofLp 0 / v.ofLp 0) • v := by
      ext k
      rw [Subsingleton.elim k 0]
      simp [div_mul_cancel₀ _ hv0]
    apply h.ell_e_ne_zero
    rw [he_eq, map_smul, h.apply_v, smul_zero]

/-- First part of Lemma 5.3 (`[lem:uniform-shrinking]`): `dirRadius Ω (p + r • e) v → 0` as
`r ↓ 0` uniformly over all admissible frames with chart parameters `(r_chart, K)`. Here `η > 0` is
chosen after `ε > 0` and before the frame `(p, e, ℓ, v)` and depth `r`. -/
theorem lem_5_3_1 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        ∀ r : ℝ, 0 < r → r < η →
          dirRadius Ω (p + (r : ℂ) • e) v < ε := by
  intro ε hε
  by_cases hn : 2 ≤ n
  · have hd : HasNoAffineDiscInBoundary Ω := Cited.bgnt_noAffineDisc Ω hb hc hL hG
    obtain ⟨η₀, hη₀_pos, hη₀⟩ := lem_2_5 hn Ω hb hc hd ε hε
    refine ⟨min r_chart η₀, lt_min hr_chart hη₀_pos, ?_⟩
    intro p e ℓ v hframe r hr_pos hr_lt
    have hr_chart' : r < r_chart := lt_of_lt_of_le hr_lt (min_le_left _ _)
    have hr_η₀ : r < η₀ := lt_of_lt_of_le hr_lt (min_le_right _ _)
    have hr_abs : |r| < r_chart := by rwa [abs_of_pos hr_pos]
    set z : Cn n := p + (r : ℂ) • e
    have hz : z ∈ Ω := (hframe.line_mem_iff hr_abs).mpr hr_pos
    have hdist : dist z p = r := by
      dsimp [z]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hr_pos.le, hframe.norm_e, mul_one]
    have hbdist : bdist Ω z < η₀ :=
      calc bdist Ω z
          ≤ dist z p := bdist_le_dist_of_mem_frontier z hframe.mem_frontier
        _ = r := hdist
        _ < η₀ := hr_η₀
    have hv_ne : v ≠ 0 := by
      intro hv0
      have := hframe.norm_v
      simp [hv0] at this
    calc dirRadius Ω z v
        ≤ maxDirRadius Ω z := dirRadius_le_maxDirRadius hc.isOpen hb hz hv_ne
      _ < ε := hη₀ z hz hbdist
  · refine ⟨1, zero_lt_one, fun p e ℓ v hframe => ?_⟩
    exact False.elim (false_of_isAdmissibleFrame_of_lt_two hn hframe)

/-- Second part of Lemma 5.3 (`[lem:uniform-shrinking]`): there exists a threshold `r₀ > 0`,
depending only on `Ω` and `(r_chart, K)` (chosen before `(p, e, ℓ, v)`), on which
`r ↦ dirRadius Ω (p + r • e) v` is nondecreasing over `(0, r₀]` for every admissible frame. -/
theorem lem_5_3_2 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        MonotoneOn (fun r : ℝ => dirRadius Ω (p + (r : ℂ) • e) v) (Set.Ioc 0 r₀) := by
  obtain ⟨ρ₁, ρ₂, hρ₁_pos, hρ₂_pos, hchart2⟩ := lem_5_2 Ω hb hc hL r_chart K hr_chart
  obtain ⟨η, hη_pos, hshrink⟩ :=
    lem_5_3_1 Ω hb hc hL hG r_chart K hr_chart (ρ₂ / 2) (half_pos hρ₂_pos)
  let r₀ : ℝ := min (r_chart / 2) (min (ρ₁ / 2) (η / 2))
  have hr₀_pos : 0 < r₀ :=
    lt_min (half_pos hr_chart) (lt_min (half_pos hρ₁_pos) (half_pos hη_pos))
  have hr₀_lt_chart : r₀ < r_chart :=
    (min_le_left _ _).trans_lt (half_lt_self hr_chart)
  have hr₀_lt_ρ₁ : r₀ < ρ₁ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hρ₁_pos)
  have hr₀_lt_η : r₀ < η :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη_pos)
  refine ⟨r₀, hr₀_pos, ?_⟩
  intro p e ℓ v hframe r₁ hr₁ r₂ hr₂ hle
  obtain ⟨F, _, _, _, hF_mem⟩ := hchart2 p e ℓ v hframe
  set z₁ : Cn n := p + (r₁ : ℂ) • e
  set z₂ : Cn n := p + (r₂ : ℂ) • e
  have hr₁_chart : |r₁| < r_chart := by
    rw [abs_of_pos hr₁.1]
    exact hr₁.2.trans_lt hr₀_lt_chart
  have hz₁ : z₁ ∈ Ω := (hframe.line_mem_iff hr₁_chart).mpr hr₁.1
  have hv_ne : v ≠ 0 := by
    intro hv0
    have := hframe.norm_v
    simp [hv0] at this
  have hR₁_pos : 0 < dirRadius Ω z₁ v := dirRadius_pos hc.isOpen hb hz₁ hv_ne
  have hR₁_lt_ρ₂ : dirRadius Ω z₁ v < ρ₂ :=
    (hshrink p e ℓ v hframe r₁ hr₁.1 (hr₁.2.trans_lt hr₀_lt_η)).trans (half_lt_self hρ₂_pos)
  refine le_dirRadius_of_isBounded hb hv_ne hR₁_pos fun ζ hζ => ?_
  have hz₁_ζ : z₁ + (ζ / (‖v‖ : ℂ)) • v ∈ Ω := mem_of_lt_dirRadius hζ
  have hv_div : (ζ / (‖v‖ : ℂ)) • v = ζ • v := by
    rw [hframe.norm_v, Complex.ofReal_one, div_one]
  rw [hv_div] at hz₁_ζ ⊢
  have hζ_ρ₂ : ‖ζ‖ < ρ₂ := hζ.trans hR₁_lt_ρ₂
  have hξ₁ : ‖(r₁ : ℂ)‖ < ρ₁ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr₁.1.le]
    exact hr₁.2.trans_lt hr₀_lt_ρ₁
  have hξ₂ : ‖(r₂ : ℂ)‖ < ρ₁ := by
    rw [Complex.norm_real, Real.norm_of_nonneg hr₂.1.le]
    exact hr₂.2.trans_lt hr₀_lt_ρ₁
  have hF_lt₁ : F 0 ζ < r₁ := by
    have hiff := hF_mem (r₁ : ℂ) ζ hξ₁ hζ_ρ₂
    simp only [Complex.ofReal_im, Complex.ofReal_re] at hiff
    exact hiff.mp hz₁_ζ
  have hF_lt₂ : F 0 ζ < r₂ := hF_lt₁.trans_le hle
  have hiff₂ := hF_mem (r₂ : ℂ) ζ hξ₂ hζ_ρ₂
  simp only [Complex.ofReal_im, Complex.ofReal_re] at hiff₂
  exact hiff₂.mpr hF_lt₂

/-- `[lem:uniform-shrinking]` **Lemma 5.3** (Uniform shrinking and small-depth monotonicity). Let
`Ω ⋐ ℂⁿ` be a bounded `ℂ`-convex domain with Lipschitz boundary (`HasLipschitzBoundary Ω`) such
that `(Ω, k_Ω)` is Gromov hyperbolic (`IsGromovHyperbolicFor (kobayashiDist Ω) Ω`), and fix chart
parameters `r_chart > 0` and `K : ℝ≥0`.
1. For every `ε > 0` there is `η > 0` (independent of the frame) such that
 `dirRadius Ω (p + r • e) v < ε` for every admissible frame `(p, e, ℓ, v)` with chart parameters
 `(r_chart, K)` and every `0 < r < η`.
2. There is `r₀ > 0` (independent of the frame) such that `r ↦ dirRadius Ω (p + r • e) v` is
 nondecreasing on `(0, r₀]` for every admissible frame `(p, e, ℓ, v)` with chart parameters
 `(r_chart, K)`. -/
theorem lem_5_3 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart) :
    (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧
      ∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        ∀ r : ℝ, 0 < r → r < η →
          dirRadius Ω (p + (r : ℂ) • e) v < ε) ∧
    (∃ r₀ : ℝ, 0 < r₀ ∧
      ∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        MonotoneOn (fun r : ℝ => dirRadius Ω (p + (r : ℂ) • e) v) (Set.Ioc 0 r₀)) := by
  exact ⟨lem_5_3_1 Ω hb hc hL hG r_chart K hr_chart,
    lem_5_3_2 Ω hb hc hL hG r_chart K hr_chart⟩

end CConvexGromov.Paper
