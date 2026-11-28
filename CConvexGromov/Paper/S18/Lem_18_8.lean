import Mathlib.Analysis.Calculus.ContDiff.Bounds

namespace CConvexGromov.Paper

open scoped ContDiff Topology

/-- `[lem:R-order-product]` If all derivatives of `u` of order `< m` vanish at `x`, then so do those
of `w * u`, for `u`, `w` of class `C^m` at `x`. -/
theorem lem_18_8 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (u w : X → ℝ) (x : X)
    (m : ℕ) (hu : ContDiffAt ℝ m u x) (hw : ContDiffAt ℝ m w x)
    (h0 : ∀ j < m, iteratedFDeriv ℝ j u x = 0) :
    ∀ j < m, iteratedFDeriv ℝ j (fun y => w y * u y) x = 0 := by
  obtain ⟨s₁, hs₁, hu'⟩ := hu.contDiffOn le_rfl (by simp)
  obtain ⟨s₂, hs₂, hw'⟩ := hw.contDiffOn le_rfl (by simp)
  obtain ⟨t, hts, ht, hxt⟩ := mem_nhds_iff.mp (Filter.inter_mem hs₁ hs₂)
  have hut : ContDiffOn ℝ m u t := hu'.mono fun y hy => (hts hy).1
  have hwt : ContDiffOn ℝ m w t := hw'.mono fun y hy => (hts hy).2
  intro j hj
  have hjm : ((j : ℕ) : WithTop ℕ∞) ≤ m := by exact_mod_cast hj.le
  have hb := norm_iteratedFDerivWithin_mul_le hwt hut ht.uniqueDiffOn hxt hjm
  rw [iteratedFDerivWithin_of_isOpen j ht hxt] at hb
  have hz : ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDerivWithin ℝ i w t x‖ *
      ‖iteratedFDerivWithin ℝ (j - i) u t x‖ = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [iteratedFDerivWithin_of_isOpen (j - i) ht hxt,
      h0 (j - i) (lt_of_le_of_lt (Nat.sub_le j i) hj), norm_zero, mul_zero]
  rw [hz] at hb
  exact norm_le_zero_iff.mp hb

end CConvexGromov.Paper
