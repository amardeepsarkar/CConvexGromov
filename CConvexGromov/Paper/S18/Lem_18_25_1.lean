import CConvexGromov.Standard.NpzCaratheodory.Basic

set_option autoImplicit false

namespace CConvexGromov.Paper

open Metric Set

/-- `[lem:R-bk-sqrt-bound]` If `G ⊇ 𝔻` and `g` is a continuous branch of `√(1 - ζ)` on `G` with
`g 0 = 1`, then `|g + 1| ≥ 1/3` on `G`. -/
theorem lem_18_25_1 {G : Set ℂ} (hsub : ball (0 : ℂ) 1 ⊆ G) {g : ℂ → ℂ} (hg : ContinuousOn g G)
    (hsq : ∀ ζ ∈ G, g ζ ^ 2 = 1 - ζ) (h0 : g 0 = 1) :
    ∀ ζ ∈ G, 1 / 3 ≤ ‖g ζ + 1‖ := by
  have hre : ∀ ζ ∈ ball (0 : ℂ) 1, 0 < (g ζ).re := by
    intro ζ hζ
    by_contra hneg
    push Not at hneg
    have hpc : IsPreconnected ((fun w => (g w).re) '' ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).isPreconnected.image _
        (Complex.continuous_re.comp_continuousOn (hg.mono hsub))
    have h0mem : (0 : ℝ) ∈ (fun w => (g w).re) '' ball (0 : ℂ) 1 := by
      have hI := hpc.Icc_subset (mem_image_of_mem _ hζ)
        (mem_image_of_mem (fun w => (g w).re) (mem_ball_self (x := (0 : ℂ)) one_pos))
      exact hI ⟨hneg, by simp [h0]⟩
    obtain ⟨w, hw, hw0⟩ := h0mem
    have hw0' : (g w).re = 0 := hw0
    have hsqw := hsq w (hsub hw)
    have h1 : g w = ((g w).im : ℂ) * Complex.I := by
      apply Complex.ext <;> simp [hw0']
    have h2 : w = ((1 + (g w).im ^ 2 : ℝ) : ℂ) := by
      have h3 : g w ^ 2 = -(((g w).im : ℂ) ^ 2) := by
        conv_lhs => rw [h1]
        rw [mul_pow, Complex.I_sq]
        ring
      push_cast
      linear_combination hsqw - h3
    rw [h2, mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hw
    nlinarith [sq_nonneg (g w).im]
  intro ζ hζ
  by_contra hlt
  push Not at hlt
  have hfac : ζ = (1 + g ζ) * (1 - g ζ) := by
    linear_combination hsq ζ hζ
  have hn1 : ‖1 + g ζ‖ < 1 / 3 := by rwa [add_comm]
  have hn2 : ‖1 - g ζ‖ ≤ 2 + 1 / 3 := by
    have : (1 : ℂ) - g ζ = 2 - (g ζ + 1) := by ring
    rw [this]
    refine (norm_sub_le _ _).trans ?_
    have : ‖(2 : ℂ)‖ = 2 := by simp
    linarith
  have hball : ζ ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, hfac, norm_mul]
    nlinarith [norm_nonneg (1 + g ζ), norm_nonneg (1 - g ζ)]
  have hpos := hre ζ hball
  have hle : (g ζ + 1).re ≤ ‖g ζ + 1‖ := Complex.re_le_norm _
  simp only [Complex.add_re, Complex.one_re] at hle
  linarith

end CConvexGromov.Paper
