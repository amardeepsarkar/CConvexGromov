import CConvexGromov.Standard.NpzCaratheodory.Basic

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-ellipse-area]` The ellipse `{u + β ū : |u| < R}` (`|β| < 1`) has area `π R² (1 - |β|²)`. -/
theorem lem_18_15_4 {β : ℂ} (hβ : ‖β‖ < 1) {R : ℝ} (hR : 0 < R) :
    volume ((fun u : ℂ => u + β * (starRingEnd ℂ) u) '' ball 0 R) =
      ENNReal.ofReal (π * R ^ 2 * (1 - ‖β‖ ^ 2)) := by
  let L : ℂ →ₗ[ℝ] ℂ := LinearMap.id + (LinearMap.mulLeft ℝ β) ∘ₗ Complex.conjAe.toLinearMap
  have hL : (fun u : ℂ => u + β * (starRingEnd ℂ) u) = L := by
    funext u
    simp [L]
  have hdet : LinearMap.det L = 1 - ‖β‖ ^ 2 := by
    rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
    simp [L, LinearMap.toMatrix_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hpos : 0 ≤ 1 - ‖β‖ ^ 2 := by nlinarith [norm_nonneg β]
  rw [hL, Measure.addHaar_image_linearMap, hdet, abs_of_nonneg hpos, Complex.volume_ball,
    ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_pow hR.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hpos]
  congr 1
  simp [NNReal.coe_real_pi]
  ring

end CConvexGromov.Paper
