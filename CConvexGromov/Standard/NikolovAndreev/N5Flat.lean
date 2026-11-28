import CConvexGromov.Standard.NikolovAndreev.Defs
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Helpers for node 18.28.5 (`lem:N-flat`)

A one-variable mean value bound for `t ↦ ⟨γ(t) - q, v⟩`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.NikolovAndreev

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Derivative of `t ↦ ⟨γ(t) - q, v⟩`. -/
theorem n5_hasDerivAt_inner_sub {γ : ℝ → E} {γ' : E} {t : ℝ} (q v : E)
    (h : HasDerivAt γ γ' t) :
    HasDerivAt (fun s => inner ℝ (γ s - q) v) (inner ℝ γ' v) t := by
  have := HasDerivAt.inner ℝ (h.sub_const q) (hasDerivAt_const t v)
  simpa using this

/-- Mean value theorem for `G(t) = ⟨γ(t) - γ(0), v⟩` on `[0,1]`: `⟨γ(1) - γ(0), v⟩ = ⟨γ'(c), v⟩`
for some `c ∈ (0,1)`. -/
theorem n5_exists_inner_eq {γ : ℝ → E} (v : E) (hc : ContinuousOn γ (Set.Icc 0 1))
    (hd : ∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ t) :
    ∃ c ∈ Set.Ioo (0 : ℝ) 1, inner ℝ (γ 1 - γ 0) v = inner ℝ (deriv γ c) v := by
  have hGc : ContinuousOn (fun s => inner ℝ (γ s - γ 0) v) (Set.Icc 0 1) := by
    have hcont : Continuous fun x : E => inner ℝ (x - γ 0) v :=
      (continuous_id.sub continuous_const).inner continuous_const
    exact hcont.comp_continuousOn hc
  obtain ⟨c, hcI, hcG⟩ := exists_hasDerivAt_eq_slope (fun s => inner ℝ (γ s - γ 0) v)
    (fun s => inner ℝ (deriv γ s) v) zero_lt_one hGc
    (fun t ht => n5_hasDerivAt_inner_sub (γ 0) v (hd t ht).hasDerivAt)
  refine ⟨c, hcI, ?_⟩
  simp only [sub_self, inner_zero_left, sub_zero, div_one] at hcG
  exact hcG.symm

end CConvexGromov.Standard.NikolovAndreev
