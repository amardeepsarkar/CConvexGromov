import CConvexGromov.Standard.KohnNirenberg.K27Conj

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The tangential Bessel operators commute with complex conjugation, node 18.27.27
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory

/-- `[lem:K-multiplier-conj]` The symbol of `Λ_δ` is real and even, so `Λ_δ` commutes with complex
conjugation on `L²`; consequently `Λ_δ` is symmetric for the bilinear pairing `∫ u v`:
`∫ (Λ_δ w) φ = ∫ w (Λ_δ φ)`. (Node 15 gives the symmetry for the Hermitian inner product only; the
weak `∂̄` of `IsDbar` is tested bilinearly.) -/
theorem lem_18_27_27 {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    (∀ w : L2Fn n, tanBessel e s δ (star w) = star (tanBessel e s δ w)) ∧
    (∀ w φ : L2Fn n,
      ∫ x, ((tanBessel e s δ w : L2Fn n) : Cn n → ℂ) x * (φ : Cn n → ℂ) x =
        ∫ x, (w : Cn n → ℂ) x * ((tanBessel e s δ φ : L2Fn n) : Cn n → ℂ) x) :=
  ⟨fun w => k27_star e hs1 hδ w, fun w φ => k27_bilinear e hs1 hδ w φ⟩

end CConvexGromov.Paper
