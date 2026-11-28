import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Paper.S18.Thm_18_24

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov MeasureTheory
open scoped ENNReal

/-- [cite:restriction-extension] McLean (2000, Thm. 3.33, 3.40) and Hewett–Moiola (2017,
Lemma 2.1), blueprint Theorem `cite:restriction-extension`: on a bounded Lipschitz
domain `D`, for `0 < s < 1/2`, the zero-extension norm `‖E₀u‖_{H^s(ℝ²ⁿ)}` is bounded by a
constant multiple of the restriction norm `‖u‖_{H^s(D)}` on forms supported in `D`.
Used in Lemma 17.2. -/
theorem restriction_zeroExtension {n q : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hD : IsDomain D) (hL : HasLipschitzBoundary D) (s : ℝ) (hs : 0 < s ∧ s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : L2Form n q, SupportedIn D u →
      sobolevNormSq s 0 u ≤ ENNReal.ofReal C * restrSobolevNormSq D s u :=
  CConvexGromov.Paper.thm_18_24 D hb hD hL s hs

/-- Two-sided restriction/zero-extension equivalence combining `restriction_zeroExtension` with
the unconditional lower bound `restrSobolevNormSq_le_sobolevNormSq`. -/
theorem restriction_zeroExtension_equiv {n q : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hD : IsDomain D) (hL : HasLipschitzBoundary D) (s : ℝ) (hs : 0 < s ∧ s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : L2Form n q, SupportedIn D u →
      restrSobolevNormSq D s u ≤ sobolevNormSq s 0 u ∧
      sobolevNormSq s 0 u ≤ ENNReal.ofReal C * restrSobolevNormSq D s u :=
  restriction_zeroExtension_of_upper (restriction_zeroExtension D hb hD hL s hs)

end CConvexGromov.Cited
