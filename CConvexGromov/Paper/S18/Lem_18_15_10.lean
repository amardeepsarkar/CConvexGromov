import CConvexGromov.Standard.NpzCaratheodory.Basic
import CConvexGromov.Paper.S18.Lem_18_15_9

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-koebe-quarter]` Koebe's quarter theorem on a disc of radius `R`. -/
theorem lem_18_15_10 {R : ℝ} (hR : 0 < R) {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 R))
    (hinj : InjOn ψ (ball 0 R)) {c : ℂ} (hc : c ∉ ψ '' ball 0 R) :
    R * ‖deriv ψ 0‖ ≤ 4 * ‖c - ψ 0‖ := by
  by_cases hd : deriv ψ 0 = 0
  · rw [hd, norm_zero, mul_zero]
    positivity
  have h0R : (0 : ℂ) ∈ ball (0 : ℂ) R := mem_ball_self hR
  have hψ0 : HasDerivAt ψ (deriv ψ 0) 0 :=
    (hψ.differentiableAt (isOpen_ball.mem_nhds h0R)).hasDerivAt
  have hRc : (R : ℂ) ≠ 0 := by exact_mod_cast hR.ne'
  have hA0 : (R : ℂ) * deriv ψ 0 ≠ 0 := mul_ne_zero hRc hd
  have hmap : ∀ z ∈ ball (0 : ℂ) 1, (R : ℂ) * z ∈ ball (0 : ℂ) R := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    nlinarith
  have hχd : DifferentiableOn ℂ
      (fun z : ℂ => (ψ ((R : ℂ) * z) - ψ 0) / ((R : ℂ) * deriv ψ 0)) (ball 0 1) := by
    intro z hz
    have h1 : DifferentiableAt ℂ ψ ((R : ℂ) * z) :=
      hψ.differentiableAt (isOpen_ball.mem_nhds (hmap z hz))
    have h2 : DifferentiableAt ℂ (fun z : ℂ => (R : ℂ) * z) z :=
      differentiableAt_id.const_mul _
    exact (((h1.comp z h2).sub_const _).div_const _).differentiableWithinAt
  have hχi : InjOn (fun z : ℂ => (ψ ((R : ℂ) * z) - ψ 0) / ((R : ℂ) * deriv ψ 0)) (ball 0 1) := by
    intro z1 h1 z2 h2 h
    simp only at h
    have h3 := (div_left_inj' hA0).mp h
    have h4 : ψ ((R : ℂ) * z1) = ψ ((R : ℂ) * z2) := by linear_combination h3
    exact mul_left_cancel₀ hRc (hinj (hmap z1 h1) (hmap z2 h2) h4)
  have hχ0 : (fun z : ℂ => (ψ ((R : ℂ) * z) - ψ 0) / ((R : ℂ) * deriv ψ 0)) 0 = 0 := by
    simp
  have hχ1 : deriv (fun z : ℂ => (ψ ((R : ℂ) * z) - ψ 0) / ((R : ℂ) * deriv ψ 0)) 0 = 1 := by
    have h2 : HasDerivAt (fun z : ℂ => (R : ℂ) * z) (R : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_mul (R : ℂ)
    have h1 : HasDerivAt ψ (deriv ψ 0) ((R : ℂ) * 0) := by
      rw [mul_zero]
      exact hψ0
    have h3 := ((h1.comp 0 h2).sub_const (ψ 0)).div_const ((R : ℂ) * deriv ψ 0)
    have h4 : deriv (fun z : ℂ => (ψ ((R : ℂ) * z) - ψ 0) / ((R : ℂ) * deriv ψ 0)) 0 =
        deriv ψ 0 * (R : ℂ) / ((R : ℂ) * deriv ψ 0) := h3.deriv
    rw [h4]
    field_simp
  have hcc : (c - ψ 0) / ((R : ℂ) * deriv ψ 0) ∉
      (fun z : ℂ => (ψ ((R : ℂ) * z) - ψ 0) / ((R : ℂ) * deriv ψ 0)) '' ball 0 1 := by
    rintro ⟨z, hz, hzc⟩
    apply hc
    refine ⟨(R : ℂ) * z, hmap z hz, ?_⟩
    simp only at hzc
    have h3 := (div_left_inj' hA0).mp hzc
    linear_combination h3
  have h := lem_18_15_9 hχd hχi hχ0 hχ1 hcc
  rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le] at h
  have hpos : 0 < R * ‖deriv ψ 0‖ := mul_pos hR (norm_pos_iff.mpr hd)
  rw [← mul_div_assoc, le_div_iff₀ hpos] at h
  linarith

end CConvexGromov.Paper

