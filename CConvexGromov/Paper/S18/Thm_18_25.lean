import CConvexGromov.Foundations.Bergman
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Paper.S18.Lem_18_25_6

/-!
# Proof of `CConvexGromov.Cited.npz_bergmanKernel_lower`

Self-contained proof of `CConvexGromov.Cited.npz_bergmanKernel_lower`.
-/

namespace CConvexGromov.Paper

open CConvexGromov

/-- [cite:npz-bergman] Nikolov–Pflug–Zwonek (2011, Thm. 13), Result 15.3 `(15.6)`:
on a bounded ℂ-convex domain `D ⊂ ℂⁿ` (`n ≥ 1`), there is a dimensional constant `a_n > 0`
such that `K_D(z) ≥ a_n ∏_j τ_j(z)⁻²` for every minimal orthonormal basis `u` at `z ∈ D`.
(Minimal-basis existence `exists_isMinimalBasisAt`, `τ₀ = bdist D z`, diamond inclusion, and
directional-radius bounds are proved in `Foundations/API/Bergman.lean`.) -/
theorem thm_18_25 (n : ℕ) (hn : 1 ≤ n) :
    ∃ a_n : ℝ, 0 < a_n ∧
      ∀ (D : Set (Cn n)), Bornology.IsBounded D → IsCConvex D →
        ∀ z ∈ D, ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u →
          a_n * (∏ j : Fin n, (minimalBasisRadii D z u j) ^ (-2 : ℝ)) ≤
            bergmanKernelDiag D z := by
  refine ⟨(1 / 2304 : ℝ) ^ n, by positivity, ?_⟩
  intro D hb hc z hz u hu
  exact lem_18_25_6 hn hb hc hz hu

end CConvexGromov.Paper
