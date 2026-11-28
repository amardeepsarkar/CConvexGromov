import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Paper.S18.Thm_18_15

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov

/-- [cite:npz-comparison] Nikolov–Pflug–Zwonek (Trans. AMS 2011, Prop. 1) and Nikolov
(Ann. Mat. Pura Appl. 2014, Prop. 2): on a bounded ℂ-convex domain,
`γ_Ω(z;v) ≥ |v| / (4 r_Ω(z;v))`. Used in Lemma 2.2, (2.6),
Proposition 5.8, and Corollary 17.10. -/
theorem npz_caratheodory_lower {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (z : Cn n) (hz : z ∈ Ω) (v : Cn n) (hv : v ≠ 0) :
    ‖v‖ / (4 * dirRadius Ω z v) ≤ caratheodoryReiffen Ω z v :=
  CConvexGromov.Paper.thm_18_15 Ω hb hc z hz v hv

/-- Corollary of `npz_caratheodory_lower` and Schwarz's lemma (`caratheodoryReiffen_le_kobayashiRoyden`):
on a bounded ℂ-convex domain, `κ_Ω(z;v) ≥ |v| / (4 r_Ω(z;v))`. -/
theorem npz_kobayashi_lower {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (z : Cn n) (hz : z ∈ Ω) (v : Cn n) (hv : v ≠ 0) :
    ‖v‖ / (4 * dirRadius Ω z v) ≤ kobayashiRoyden Ω z v :=
  (npz_caratheodory_lower Ω hb hc z hz v hv).trans
    (caratheodoryReiffen_le_kobayashiRoyden hc.1.1 hz v)

end CConvexGromov.Cited
