import CConvexGromov.Paper.S18.Lem_18_31_4
import CConvexGromov.Paper.S18.Lem_18_31_6
import CConvexGromov.Paper.S18.Lem_18_31_8
import CConvexGromov.Paper.S18.Lem_18_31_9

/-!
# Lemma 18.31.10 (`lem:R-dform`)

`∂ log K_D (z) = K_D(z)⁻¹ ∂K_z(z)`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Filter Topology
open CConvexGromov.Standard.BergmanReproducing
open scoped InnerProductSpace

/-- [lem:R-dform] The `(1,0)`-differential of `log K_D` at `z` is `K_D(z)⁻¹` times the complex
derivative of the kernel function `K_z` at `z`. -/
theorem lem_18_31_10 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    [CompleteSpace (holSubmodule (volume : Measure (Cn n)) D)] {z : Cn n} (hz : z ∈ D) (v : Cn n) :
    dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v =
      ((bergmanKernelDiag D z : ℂ))⁻¹ * fderiv ℂ (rep (kv (volume : Measure (Cn n)) D z)) z v := by
  obtain ⟨-, h6⟩ := lem_18_31_6 D hD
  obtain ⟨hk, hanti, hinner, -⟩ := h6 z hz
  have hK := lem_18_31_4 D hD hz
  have hpos := bergmanKernelDiag_pos hD hb hz
  have hk0 : kv (volume : Measure (Cn n)) D z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hK
    norm_num at hK
    linarith
  have heq : (fun y => ((Real.log (bergmanKernelDiag D y) : ℝ) : ℂ)) =ᶠ[𝓝 z]
      fun y => ((Real.log (‖kv (volume : Measure (Cn n)) D y‖ ^ 2) : ℝ) : ℂ) := by
    filter_upwards [hD.mem_nhds hz] with y hy
    rw [lem_18_31_4 D hD hy]
  have e1 : wirt (fun y => ((Real.log (bergmanKernelDiag D y) : ℝ) : ℂ)) z v =
      wirt (fun y => ((Real.log (‖kv (volume : Measure (Cn n)) D y‖ ^ 2) : ℝ) : ℂ)) z v := by
    unfold wirt
    rw [heq.fderiv_eq]
  have hden : ⟪kv (volume : Measure (Cn n)) D z, kv (volume : Measure (Cn n)) D z⟫_ℂ = ((bergmanKernelDiag D z : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K, hK]
    norm_cast
  rw [(lem_18_31_8 _ z v).1, e1, wirt_log_norm_sq hk hanti hk0 v, hinner, hden, div_eq_inv_mul]

end CConvexGromov.Paper

