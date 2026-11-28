import CConvexGromov.Foundations.Bergman
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Paper.S18.Lem_18_30_1
import CConvexGromov.Paper.S18.Lem_18_30_4

/-!
# Proof of `CConvexGromov.Cited.npz_bergmanMetric_equiv`

Self-contained proof of `CConvexGromov.Cited.npz_bergmanMetric_equiv`.
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped InnerProductSpace

/-- [cite:npz-bergman-metric] Nikolov–Pflug–Zwonek (2011, Thm. 12 & Prop. 14), Result 15.3 `(15.7)`: on a bounded ℂ-convex domain `D ⊂ ℂⁿ` (`n ≥ 1`), there are dimensional constants
`c_n, C_n > 0` such that `β_D(z;v) ≍ ∑_j |⟨u_j, v⟩| / τ_j(z)` for every minimal orthonormal
basis `u` at `z ∈ D`. -/
theorem thm_18_30 (n : ℕ) (hn : 1 ≤ n) :
    ∃ c_n C_n : ℝ, 0 < c_n ∧ 0 < C_n ∧
      ∀ (D : Set (Cn n)), Bornology.IsBounded D → IsCConvex D →
        ∀ z ∈ D, ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u → ∀ v : Cn n,
          c_n * (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) ≤
            bergmanMetric D z v ∧
          bergmanMetric D z v ≤
            C_n * (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨1 / (4 * 2 ^ n), 4 * n * Real.sqrt ((4 * (n : ℝ) ^ 2 / Real.pi) ^ n * 2304 ^ n),
    by positivity, mul_pos (mul_pos four_pos hn0) (Real.sqrt_pos.mpr (by positivity)), ?_⟩
  intro D hb hc z hz u hu v
  exact ⟨lem_18_30_1 hn hb hc hz hu v, lem_18_30_4 hn hb hc hz hu v⟩

end CConvexGromov.Paper
