import CConvexGromov.Foundations.Domains
import CConvexGromov.Paper.S18.Thm_18_18

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov
open scoped ContDiff

-- `cleanup.letToHave false` keeps the `let p := …` of the locked statement in the theorem's type
-- exactly as it was in the axiom's (theorems otherwise elaborate it to `have`, changing the lock hash).
set_option cleanup.letToHave false in
/-- [cite:signed-distance] Gilbarg–Trudinger (2001, Lemma 14.16; blueprint Theorem
`cite:signed-distance`): for `n ≥ 1` and a bounded domain `Ω ⊂ ℂⁿ` with `C^k` boundary
(`k : ℕ∞`, `k ≥ 2`), there is `r₀ > 0` such that `signedDist Ω` is `C^k` on `tubularNbhd Ω r₀`,
its real gradient has unit norm there, `signedDist Ω (p + t ν(p)) = t` for `p ∈ ∂Ω` and `|t| < r₀`,
and `x ↦ x - signedDist Ω x • realGrad (signedDist Ω) x` retracts `tubularNbhd Ω r₀` onto `∂Ω`. -/
theorem signedDist_contDiff {n : ℕ} (hn : 1 ≤ n) (k : ℕ∞) (hk : 2 ≤ k)
    (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hCk : HasCkBoundary (k : WithTop ℕ∞) Ω) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ContDiffOn ℝ (k : WithTop ℕ∞) (signedDist Ω) (tubularNbhd Ω r₀) ∧
      (∀ x ∈ tubularNbhd Ω r₀, ‖realGrad (signedDist Ω) x‖ = 1) ∧
      (∀ p ∈ frontier Ω, ∀ t : ℝ, |t| < r₀ →
        signedDist Ω (p + (t : ℂ) • outwardUnitNormal Ω p) = t) ∧
      (∀ x ∈ tubularNbhd Ω r₀,
        let p := x - (signedDist Ω x : ℂ) • realGrad (signedDist Ω) x
        p ∈ frontier Ω ∧ outwardUnitNormal Ω p = realGrad (signedDist Ω) x) :=
  CConvexGromov.Paper.thm_18_18 hn k hk Ω hb hD hCk

end CConvexGromov.Cited
