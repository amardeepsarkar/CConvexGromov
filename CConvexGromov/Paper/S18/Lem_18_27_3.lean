import CConvexGromov.Standard.KohnNirenberg.K3Bump


set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# A subelliptic gain is at most one, node 18.27.3
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace

/-- On a nonempty open set of `ℂⁿ`, `n ≥ 1`, a subelliptic estimate in degree one has gain
`ε ≤ 1` (interior scaling of a bump form). -/
theorem lem_18_27_3 {n : ℕ} (hn : 1 ≤ n) (D : Set (Cn n)) (hD : IsOpen D) (hne : D.Nonempty)
    (ε : ℝ) (hsub : SubellipticEstimate D 0 ε) : ε ≤ 1 :=
  k3_gain_le_one hn D hD hne ε hsub

end CConvexGromov.Paper
