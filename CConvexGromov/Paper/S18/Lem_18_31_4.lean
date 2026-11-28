import CConvexGromov.Paper.S18.Lem_18_31_3

/-!
# Lemma 18.31.4 (`lem:R-kernel-sup`)

The Bergman kernel on the diagonal is the squared norm of the Riesz vector of the evaluation
functional.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open CConvexGromov.Standard.BergmanReproducing

/-- [lem:R-kernel-sup] `K_D(z) = ‖k_z‖²`, where `k_z` is the Riesz vector of evaluation at `z` on
the Bergman space. -/
theorem lem_18_31_4 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D)
    [CompleteSpace (holSubmodule (volume : Measure (Cn n)) D)] {z : Cn n} (hz : z ∈ D) :
    bergmanKernelDiag D z = ‖kv (volume : Measure (Cn n)) D z‖ ^ 2 := by
  unfold bergmanKernelDiag
  exact (isGreatest_norm_kv_sq hD (lem_18_31_2 D hD) hz).csSup_eq

end CConvexGromov.Paper

