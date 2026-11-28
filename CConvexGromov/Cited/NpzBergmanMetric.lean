import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Bergman
import CConvexGromov.Paper.S18.Thm_18_30

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov
open scoped InnerProductSpace

/-- [cite:npz-bergman-metric] Nikolov–Pflug–Zwonek (2011, Thm. 12 & Prop. 14), Result 15.3 `(15.7)`: on a bounded ℂ-convex domain `D ⊂ ℂⁿ` (`n ≥ 1`), there are dimensional constants
`c_n, C_n > 0` such that `β_D(z;v) ≍ ∑_j |⟨u_j, v⟩| / τ_j(z)` for every minimal orthonormal
basis `u` at `z ∈ D`. -/
theorem npz_bergmanMetric_equiv (n : ℕ) (hn : 1 ≤ n) :
    ∃ c_n C_n : ℝ, 0 < c_n ∧ 0 < C_n ∧
      ∀ (D : Set (Cn n)), Bornology.IsBounded D → IsCConvex D →
        ∀ z ∈ D, ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u → ∀ v : Cn n,
          c_n * (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) ≤
            bergmanMetric D z v ∧
          bergmanMetric D z v ≤
            C_n * (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) :=
  CConvexGromov.Paper.thm_18_30 n hn

end CConvexGromov.Cited
