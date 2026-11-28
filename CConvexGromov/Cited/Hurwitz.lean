import CConvexGromov.Standard.Hurwitz
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov

/-- [cite:hurwitz] Hurwitz's theorem, now proved in `CConvexGromov.Standard.Hurwitz`
with zero custom axioms: a locally uniform limit of zero-free holomorphic functions on a
connected open set is zero-free or identically zero. Used in Lemma 2.5. -/
theorem hurwitz (U : Set ℂ) (hU : IsOpen U) (hc : IsConnected U) (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (hf : ∀ k, DifferentiableOn ℂ (f k) U)
    (hlim : TendstoLocallyUniformlyOn f g Filter.atTop U)
    (hz : ∀ k, ∀ z ∈ U, f k z ≠ 0) :
    (∀ z ∈ U, g z ≠ 0) ∨ ∀ z ∈ U, g z = 0 :=
  Standard.hurwitz U hU hc f g hf hlim hz

end CConvexGromov.Cited
