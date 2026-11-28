import CConvexGromov.Standard.NpzCaratheodory.Basic

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

private lemma norm_neg_add_sq (a b : ℂ) :
    ‖-a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * ((starRingEnd ℂ) a * b).re := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

private lemma norm_sq_ge (b b0 : ℂ) :
    ‖b0‖ ^ 2 + 2 * ((starRingEnd ℂ) b0 * (b - b0)).re ≤ ‖b‖ ^ 2 := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.conj_re, Complex.conj_im]
  nlinarith [sq_nonneg (b.re - b0.re), sq_nonneg (b.im - b0.im)]

/-- `[lem:R-circle]` For `φ` holomorphic on the unit disc and `0 < s < 1`,
`∫_{-π}^{π} |-(s e^{iθ})⁻² + φ'(s e^{iθ})|² dθ ≥ 2π (s⁻⁴ + |φ'(0)|²)`. -/
theorem lem_18_15_2 {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) {s : ℝ} (hs : 0 < s)
    (hs1 : s < 1) :
    2 * π * (1 / s ^ 4 + ‖deriv φ 0‖ ^ 2) ≤
      ∫ θ in (-π)..π, ‖-(circleMap 0 s θ ^ 2)⁻¹ + deriv φ (circleMap 0 s θ)‖ ^ 2 := by
  set B := deriv φ with hB
  have hBd : DifferentiableOn ℂ B (ball 0 1) := hφ.deriv isOpen_ball
  set K : ℂ → ℂ := fun z =>
    (starRingEnd ℂ) (B 0) * (B z - B 0) - ((s : ℂ) ^ 4)⁻¹ * (z ^ 2 * B z) with hK
  have hKd : DifferentiableOn ℂ K (ball 0 1) := by
    intro z hz
    have h1 : DifferentiableAt ℂ B z := hBd.differentiableAt (isOpen_ball.mem_nhds hz)
    exact (((h1.sub_const _).const_mul _).sub
      (((differentiableAt_id.pow 2).mul h1).const_mul _)).differentiableWithinAt
  have hsub : closedBall (0 : ℂ) s ⊆ ball 0 1 := closedBall_subset_ball hs1
  have hsub2 : closedBall (0 : ℂ) |s| ⊆ ball 0 1 :=
    closedBall_subset_ball (by rw [abs_of_pos hs]; exact hs1)
  have hmem : ∀ θ : ℝ, circleMap 0 s θ ∈ ball (0 : ℂ) 1 := fun θ =>
    hsub (circleMap_mem_closedBall 0 hs.le θ)
  have havg : circleAverage K 0 s = K 0 := (hKd.diffContOnCl_ball hsub2).circleAverage
  have hK0 : K 0 = 0 := by simp [hK]
  have hKc : Continuous fun θ : ℝ => K (circleMap 0 s θ) :=
    hKd.continuousOn.comp_continuous (continuous_circleMap 0 s) hmem
  have hBc : Continuous fun θ : ℝ => B (circleMap 0 s θ) :=
    hBd.continuousOn.comp_continuous (continuous_circleMap 0 s) hmem
  have hint : ∫ θ in (-π)..π, K (circleMap 0 s θ) = 0 := by
    have hper : Function.Periodic (fun θ : ℝ => K (circleMap 0 s θ)) (2 * π) := fun θ => by
      simp only
      rw [periodic_circleMap 0 s θ]
    have h1 := hper.intervalIntegral_add_eq (-π) 0
    rw [circleAverage_def, hK0] at havg
    have h2 : ∫ θ in (0 : ℝ)..2 * π, K (circleMap 0 s θ) = 0 := by
      rcases smul_eq_zero.mp havg with h | h
      · exact absurd h (by positivity)
      · exact h
    have e1 : -π + 2 * π = π := by ring
    rw [e1, zero_add, h2] at h1
    exact h1
  have hpt : ∀ θ : ℝ, 1 / s ^ 4 + ‖B 0‖ ^ 2 + 2 * (K (circleMap 0 s θ)).re ≤
      ‖-(circleMap 0 s θ ^ 2)⁻¹ + B (circleMap 0 s θ)‖ ^ 2 := by
    intro θ
    have hz : ‖circleMap 0 s θ‖ = s := by simp [abs_of_pos hs]
    generalize circleMap 0 s θ = z at hz
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
    have hz0 : z ≠ 0 := by
      rw [← norm_pos_iff, hz]
      exact hs
    have hcz : (starRingEnd ℂ) z * z = (s : ℂ) ^ 2 := by
      rw [Complex.conj_mul', hz]
    have hw : (starRingEnd ℂ) ((z ^ 2)⁻¹) = ((s : ℂ) ^ 4)⁻¹ * z ^ 2 := by
      have hcz0 : (starRingEnd ℂ) z ≠ 0 := by
        simpa using hz0
      rw [map_inv₀, map_pow]
      field_simp
      rw [← mul_pow, hcz]
      ring
    have hn : ‖(z ^ 2)⁻¹‖ ^ 2 = 1 / s ^ 4 := by
      rw [norm_inv, norm_pow, hz]
      field_simp
    rw [norm_neg_add_sq, hw, hn]
    have h3 := norm_sq_ge (B z) (B 0)
    have h4 : (K z).re = ((starRingEnd ℂ) (B 0) * (B z - B 0)).re -
        (((s : ℂ) ^ 4)⁻¹ * z ^ 2 * B z).re := by
      simp only [hK, Complex.sub_re, mul_assoc]
    rw [h4]
    linarith
  have hcont : Continuous fun θ : ℝ =>
      ‖-(circleMap 0 s θ ^ 2)⁻¹ + B (circleMap 0 s θ)‖ ^ 2 := by
    have h1 : Continuous fun θ : ℝ => (circleMap 0 s θ ^ 2)⁻¹ :=
      ((continuous_circleMap 0 s).pow 2).inv₀ fun θ =>
        pow_ne_zero 2 (circleMap_ne_center hs.ne')
    exact ((h1.neg.add hBc).norm).pow 2
  have hre : ∫ θ in (-π)..π, (K (circleMap 0 s θ)).re = 0 := by
    have h := Complex.reCLM.intervalIntegral_comp_comm (μ := volume) (hKc.intervalIntegrable (-π) π)
    simp only [Complex.reCLM_apply] at h
    rw [h, hint, Complex.zero_re]
  calc 2 * π * (1 / s ^ 4 + ‖B 0‖ ^ 2)
      = ∫ θ in (-π)..π, (1 / s ^ 4 + ‖B 0‖ ^ 2 + 2 * (K (circleMap 0 s θ)).re) := by
        have hI2 : IntervalIntegrable (fun θ : ℝ => 2 * (K (circleMap 0 s θ)).re) volume (-π) π :=
          ((Complex.continuous_re.comp hKc).const_mul 2).intervalIntegrable _ _
        rw [intervalIntegral.integral_add intervalIntegrable_const hI2,
          intervalIntegral.integral_const, intervalIntegral.integral_const_mul, hre]
        simp only [sub_neg_eq_add, smul_eq_mul, mul_zero, add_zero]
        ring
    _ ≤ _ := by
        refine intervalIntegral.integral_mono_on (by linarith [pi_pos]) ?_
          (hcont.intervalIntegrable _ _) fun θ _ => hpt θ
        exact (continuous_const.add
          ((Complex.continuous_re.comp hKc).const_mul 2)).intervalIntegrable _ _

end CConvexGromov.Paper
