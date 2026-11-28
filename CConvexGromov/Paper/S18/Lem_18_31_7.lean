import CConvexGromov.Paper.S18.Lem_18_31_4
import CConvexGromov.Paper.S18.Lem_18_31_6
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Lemma 18.31.7 (`lem:R-log-smooth`)

`log K_D` is smooth on a bounded open set.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open CConvexGromov.Standard.BergmanReproducing
open scoped ContDiff

/-- [lem:R-log-smooth] On a bounded open set `D ⊆ ℂⁿ`, `log K_D` is `C^∞`. -/
theorem lem_18_31_7 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D) (hb : Bornology.IsBounded D) :
    ContDiffOn ℝ ∞ (fun z => Real.log (bergmanKernelDiag D z)) D := by
  haveI := completeSpace_holSubmodule D hD
  have hk := (lem_18_31_6 D hD).1
  have h2 : ContDiffOn ℝ ∞ (fun z => ‖kv (volume : Measure (Cn n)) D z‖ ^ 2) D := hk.norm_sq ℂ
  have h3 := h2.log (fun z hz => by
    rw [← lem_18_31_4 D hD hz]; exact (bergmanKernelDiag_pos hD hb hz).ne')
  exact h3.congr fun z hz => by rw [lem_18_31_4 D hD hz]

end CConvexGromov.Paper

