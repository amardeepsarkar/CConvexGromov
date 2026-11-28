import CConvexGromov.Standard.KohnNirenberg.K4Interior


set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Interior H1 estimate for dbar on functions, node 18.27.4
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace

/-- Interior ellipticity of `∂̄` on functions: if `∂̄g = f` weakly on the open set `D` and `χ` is a
test function in `D`, then `χ g ∈ H¹(ℂⁿ)` with `‖χ g‖²_{H¹} ≤ C (‖g‖² + ‖f‖²)`. -/
theorem lem_18_27_4 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D) (χ : Cn n → ℂ)
    (hχ : IsTestFn D χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : L2Form n 0) (f : L2Form n 1), SupportedIn D g → IsDbar D g f →
      sobolevNormSq 1 0 (mulForm χ g) ≤ ENNReal.ofReal (C * (‖g‖ ^ 2 + ‖f‖ ^ 2)) := by
  -- openness of `D` is not needed: `χ φ` is a test function on `D` for every Schwartz `φ`
  obtain ⟨C, hC, h⟩ := interior_H1_estimate (D := D) hχ
  exact ⟨C, hC, fun g f _ hgf => h g f hgf⟩

end CConvexGromov.Paper
