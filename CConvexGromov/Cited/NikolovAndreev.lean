import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.Sobolev
import CConvexGromov.Paper.S18.Thm_18_28

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov MeasureTheory

/-- [cite:nikolov-andreev] Nikolov–Andreev (2017, Cor. 8; paper eq. `(6.23)`): on a
bounded `C¹` Dini-smooth domain `Ω ⊂ ℂⁿ` (`n ≥ 1`), there exists `C_* > 0` such that
`k_Ω(x, y) ≤ log (1 + C_* ‖x - y‖ / √(δ_Ω(x) δ_Ω(y)))` for all `x, y ∈ Ω`. Used in Corollary 6.9
(off the main path to Theorem 1.1). -/
theorem nikolovAndreev_dini {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω)
    (hdini : ∀ p ∈ frontier Ω, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsLocalDefiningFunction 1 Ω p ρ ∧
      w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
      (∀ q ∈ frontier Ω ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
      (∀ q₁ ∈ frontier Ω ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r,
        ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖)) :
    ∃ C_star : ℝ, 0 < C_star ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        kobayashiDist Ω x y ≤
          Real.log (1 + C_star * ‖x - y‖ / Real.sqrt (bdist Ω x * bdist Ω y)) :=
  CConvexGromov.Paper.thm_18_28 hn Ω hD hb hdini

end CConvexGromov.Cited
