import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.Spectral
import CConvexGromov.Paper.S18.Thm_18_27

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov
open scoped ENNReal

/-- [cite:kohn-nirenberg] Kohn–Nirenberg canonical-solution regularity (1965; Result 17.1 / eq. (17.1)): on a smoothly bounded pseudoconvex domain `D`, a subelliptic estimate of gain `ε > 0`
on `(0,1)`-forms (`q = 0`) implies that `S₁ = canonicalSolOp D 0` maps `∂̄`-closed forms in
`L²_{(0,1)}(D)` boundedly into `H^ε_{(0,0)}(D)`. Used in Theorem 17.3. -/
theorem kohnNirenberg {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) (hs : HasSmoothBoundary D) (ε : ℝ) (hε : 0 < ε)
    (hsub : SubellipticEstimate D 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : L2Form n 1, IsDbarClosed D f →
      restrSobolevNormSq D ε (canonicalSolOp D 0 f) ≤
        ENNReal.ofReal C * restrSobolevNormSq D 0 f ∧
      SupportedIn D (canonicalSolOp D 0 f) ∧
      IsDbar D (canonicalSolOp D 0 f) f :=
  CConvexGromov.Paper.thm_18_27 D hb hpc hs ε hε hsub

end CConvexGromov.Cited
