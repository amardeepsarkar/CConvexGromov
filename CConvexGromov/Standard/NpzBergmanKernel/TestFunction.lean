import CConvexGromov.Foundations.API.Bergman
import Mathlib.MeasureTheory.Function.L2Space

set_option autoImplicit false

/-!
# Testing the Bergman kernel with one function

`norm_sq_le_bergmanKernelDiag`: a holomorphic `f` on an open `D` with `∫_D |f|² ≤ 1` (stated as a
lower Lebesgue integral) satisfies `|f z|² ≤ K_D(z)`.
-/

namespace CConvexGromov.Standard.NpzBergmanKernel

open CConvexGromov MeasureTheory
open scoped ENNReal

theorem norm_sq_le_bergmanKernelDiag {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D) {z : Cn n}
    (hz : z ∈ D) {f : Cn n → ℂ} (hf : DifferentiableOn ℂ f D)
    (hint : (∫⁻ w in D, ENNReal.ofReal (‖f w‖ ^ 2)) ≤ 1) :
    ‖f z‖ ^ 2 ≤ bergmanKernelDiag D z := by
  have hmeas : AEStronglyMeasurable f (volume.restrict D) :=
    hf.continuousOn.aestronglyMeasurable hD.measurableSet
  have hmeas2 : AEStronglyMeasurable (fun w => ‖f w‖ ^ 2) (volume.restrict D) :=
    (hf.continuousOn.norm.pow 2).aestronglyMeasurable hD.measurableSet
  have hnn : 0 ≤ᵐ[volume.restrict D] fun w => ‖f w‖ ^ 2 :=
    Filter.Eventually.of_forall fun _ => sq_nonneg _
  have hintg : Integrable (fun w => ‖f w‖ ^ 2) (volume.restrict D) := by
    refine ⟨hmeas2, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn]
    exact lt_of_le_of_lt hint ENNReal.one_lt_top
  have hLp : MemLp f 2 (volume.restrict D) := (memLp_two_iff_integrable_sq_norm hmeas).mpr hintg
  have hle : (∫ w in D, ‖f w‖ ^ 2) ≤ 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas2]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hint)
  exact le_csSup (bergmanKernelDiag_bddAbove_of_isOpen hD hz) ⟨f, hf, hLp, hle, rfl⟩

end CConvexGromov.Standard.NpzBergmanKernel
