import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Standard.NikolovAndreev.N10Collar

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- `[prop:N-uniform]` (18.28.10) A uniform collar: under the hypotheses of Theorem 18.28 there
are `s₀ ∈ (0,1)`, `A ≥ 0` and `n̂ : ℂⁿ → ℂⁿ` with the properties (a)–(e) of `IsUniformCollar`
(unit inward normals on `∂Ω`, depth and distance along the normals up to depth `s₀`, `n̂` varies by
at most `1/16` over distances `≤ s₀`, and every point at depth `< s₀` lies on the normal through a
nearest boundary point). -/
theorem prop_18_28_10 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n)) (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω)
    (hdini : ∀ p ∈ frontier Ω, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsLocalDefiningFunction 1 Ω p ρ ∧
      w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
      (∀ q ∈ frontier Ω ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
      (∀ q₁ ∈ frontier Ω ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r,
        ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖)) :
    ∃ (s₀ A : ℝ) (nhat : Cn n → Cn n), IsUniformCollar Ω s₀ A nhat :=
  n10_collar hn hD hb (exists_diniChart hdini)

end CConvexGromov.Paper
