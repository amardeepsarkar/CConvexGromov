import CConvexGromov.Foundations.CConvex
import CConvexGromov.Paper.S18.Thm_18_19

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov

/-- [cite:aps-supports] Andersson–Passare–Sigurdsson (2004, Thm. 2.3.9), Hörmander
(1994): a ℂ-convex domain is linearly convex, so every boundary point of a bounded
ℂ-convex domain lies on a complex affine hyperplane disjoint from the domain. Used in §2
("support condition") and Proposition 5.10. -/
theorem cconvex_hasComplexSupports {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) : HasComplexSupports Ω :=
  CConvexGromov.Paper.thm_18_19 Ω hb hc

end CConvexGromov.Cited
