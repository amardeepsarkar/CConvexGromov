import CConvexGromov.Paper.S18.Lem_18_31_4

/-!
# Lemma 18.31.5 (`lem:R-kernel-props`)

The kernel function `K_z = K_D(·, z)`: the holomorphic representative of the Riesz vector `k_z`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open CConvexGromov.Standard.BergmanReproducing
open scoped InnerProductSpace

/-- [lem:R-kernel-props] The kernel function `K_z` is holomorphic and square integrable, has
`∫_D |K_z|² = K_z(z) = K_D(z)`, satisfies `|K_z(w)|² ≤ K_D(w) K_D(z)` and reproduces the Bergman
space. -/
theorem lem_18_31_5 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D)
    [CompleteSpace (holSubmodule (volume : Measure (Cn n)) D)] {z : Cn n} (hz : z ∈ D) :
    DifferentiableOn ℂ (rep (kv (volume : Measure (Cn n)) D z)) D ∧
    MemLp (rep (kv (volume : Measure (Cn n)) D z)) 2 (volume.restrict D) ∧
    (∫ w in D, ‖rep (kv (volume : Measure (Cn n)) D z) w‖ ^ 2) = bergmanKernelDiag D z ∧
    rep (kv (volume : Measure (Cn n)) D z) z = (bergmanKernelDiag D z : ℂ) ∧
    (∀ w ∈ D, ‖rep (kv (volume : Measure (Cn n)) D z) w‖ ^ 2 ≤
      bergmanKernelDiag D w * bergmanKernelDiag D z) ∧
    (∀ f : Cn n → ℂ, DifferentiableOn ℂ f D → MemLp f 2 (volume.restrict D) →
      f z = ∫ w in D, f w * star (rep (kv (volume : Measure (Cn n)) D z) w)) := by
  have hB := lem_18_31_2 D hD
  refine ⟨rep_differentiableOn _, rep_memLp _, ?_, ?_, ?_, ?_⟩
  · rw [← norm_sq_eq, lem_18_31_4 D hD hz]
  · rw [rep_kv_self hD hB hz, lem_18_31_4 D hD hz]
  · intro w hw
    rw [lem_18_31_4 D hD hw, lem_18_31_4 D hD hz]
    exact norm_rep_kv_sq_le hD hB hw
  · intro f hf hm
    rw [← rep_ofFun hD hf hm hz, ← inner_kv hD hB hz, inner_eq]
    refine setIntegral_congr_fun hD.measurableSet fun w hw => ?_
    simp only [rep_ofFun hD hf hm hw]
    rfl

end CConvexGromov.Paper

