import CConvexGromov.Foundations.Bergman
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S18.Lem_18_31_5
import CConvexGromov.Paper.S18.Lem_18_31_7
import CConvexGromov.Paper.S18.Lem_18_31_10
import CConvexGromov.Paper.S18.Lem_18_31_11
import CConvexGromov.Paper.S18.Lem_18_31_12

/-!
# Proof of `CConvexGromov.Cited.bergmanKernel_reproducing`

Self-contained proof of `CConvexGromov.Cited.bergmanKernel_reproducing`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped ContDiff

/-- [cite:bergman-reproducing] Classical Bergman reproducing kernel, smoothness, PSH, and
Levi-form properties on arbitrary bounded open sets `D ⊂ ℂⁿ` (Bergman 1970; Krantz 2001, Ch. 1;
Jarnicki–Pflug 2013, Ch. 12 — note no `IsCConvex D` is assumed, and the `n`-D polydisc
mean-value upper bound is proved in `Foundations/API/Bergman.lean`). Used in Corollary 15.1,
Lemma 15.4 (`sbg_of_npz_and_reproducing'`), Theorem 15.5, and Corollary 17.10. -/
theorem thm_18_31 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D)
    (hb : Bornology.IsBounded D) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => Real.log (bergmanKernelDiag D z)) D ∧
    IsContinuousPSH D (fun z => Real.log (bergmanKernelDiag D z)) ∧
    (∀ z ∈ D, ∀ v : Cn n,
      leviFormVec (fun w => Real.log (bergmanKernelDiag D w)) z v = bergmanMetricSq D z v) ∧
    (∀ z ∈ D, ∃ K_z : Cn n → ℂ,
      DifferentiableOn ℂ K_z D ∧
      MemLp K_z 2 (volume.restrict D) ∧
      (∫ w in D, ‖K_z w‖ ^ 2) = bergmanKernelDiag D z ∧
      K_z z = (bergmanKernelDiag D z : ℂ) ∧
      (∀ w ∈ D, ‖K_z w‖ ^ 2 ≤ bergmanKernelDiag D w * bergmanKernelDiag D z) ∧
      (∀ f : Cn n → ℂ, DifferentiableOn ℂ f D → MemLp f 2 (volume.restrict D) →
        f z = ∫ w in D, f w * star (K_z w)) ∧
      (∀ v : Cn n,
        dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v =
          ((bergmanKernelDiag D z : ℂ))⁻¹ * fderiv ℂ K_z z v)) := by
  haveI := completeSpace_holSubmodule D hD
  refine ⟨lem_18_31_7 D hD hb, lem_18_31_12 D hD hb,
    fun z hz v => lem_18_31_11 D hD hb hz v, fun z hz => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := lem_18_31_5 D hD hz
  exact ⟨CConvexGromov.Standard.BergmanReproducing.rep
    (CConvexGromov.Standard.BergmanReproducing.kv (volume : Measure (Cn n)) D z),
    h1, h2, h3, h4, h5, h6, fun v => lem_18_31_10 D hD hb hz v⟩

end CConvexGromov.Paper
