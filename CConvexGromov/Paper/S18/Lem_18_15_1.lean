import CConvexGromov.Standard.NpzCaratheodory.Basic
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-area-image]` The area of the image of an open set under an injective holomorphic map
is the integral of `|G'|²`. -/
theorem lem_18_15_1 {S : Set ℂ} (hS : IsOpen S) {G : ℂ → ℂ} (hG : DifferentiableOn ℂ G S)
    (hinj : InjOn G S) :
    volume (G '' S) = ∫⁻ z in S, ENNReal.ofReal (‖deriv G z‖ ^ 2) := by
  have hf' : ∀ x ∈ S, HasFDerivWithinAt G
      ((ContinuousLinearMap.toSpanSingleton ℂ (deriv G x)).restrictScalars ℝ) S x := by
    intro x hx
    have h := (hG.differentiableAt (hS.mem_nhds hx)).hasDerivAt
    exact (h.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hS.measurableSet hf' hinj]
  refine lintegral_congr fun x => ?_
  congr 1
  simp [ContinuousLinearMap.det, LinearMap.det_restrictScalars,
      Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]

end CConvexGromov.Paper
