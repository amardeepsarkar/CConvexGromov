import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Paper.S18.Thm_18_20

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov

/-- [cite:bgnt-discs] Bracci–Gaussier–Nikolov–Thomas (2024, Prop. 4.2), Result 5.1: a
bounded ℂ-convex domain with Lipschitz boundary whose Kobayashi distance is Gromov
hyperbolic has no nontrivial affine complex disc in its boundary. -/
theorem bgnt_noAffineDisc {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hL : HasLipschitzBoundary Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω) : HasNoAffineDiscInBoundary Ω :=
  CConvexGromov.Paper.thm_18_20 Ω hb hc hL hG

end CConvexGromov.Cited
