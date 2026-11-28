import CConvexGromov.Standard.KohnNirenberg.WeakDeriv

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Fourier transform of a weak directional derivative in L2, node 18.27.9
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace ContDiff

/-- If `F ∈ L²` is the weak derivative of `v ∈ L²` in the real direction `a`
(`∫ v ∂_a φ = -∫ F φ` for all smooth compactly supported `φ`), then
`𝓕F(ξ) = 2πi ⟨a, ξ⟩_ℝ 𝓕v(ξ)` almost everywhere. -/
theorem lem_18_27_9 {n : ℕ} (a : Cn n) (v F : L2Fn n)
    (h : ∀ φ : Cn n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (v : Cn n → ℂ) x * fderiv ℝ φ x a = -∫ x, (F : Cn n → ℂ) x * φ x) :
    ((𝓕 F : L2Fn n) : Cn n → ℂ) =ᵐ[volume] fun ξ =>
      (2 * Real.pi * Complex.I * ((⟪a, ξ⟫_ℂ).re : ℂ)) * ((𝓕 v : L2Fn n) : Cn n → ℂ) ξ :=
  IsWeakDeriv.fourier_ae_eq h

end CConvexGromov.Paper
