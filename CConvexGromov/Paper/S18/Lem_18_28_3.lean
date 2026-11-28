import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Standard.NikolovAndreev.N3Normal

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- `[lem:N-normal]` (18.28.3) An interior ball touches along the normal: if `Ω = {ρ < 0}` near
`q ∈ ∂Ω`, `ρ` is differentiable at `q` with `∇ρ(q) ≠ 0`, `x ∈ Ω` and `B(x, ‖x - q‖) ⊂ Ω`, then
`x - q = -‖x - q‖ ν(q)`. -/
theorem lem_18_28_3 {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {q : Cn n} {ρ : Cn n → ℝ}
    {U : Set (Cn n)} (hU : U ∈ 𝓝 q) (hiff : ∀ y ∈ U, y ∈ Ω ↔ ρ y < 0) (hq : q ∈ frontier Ω)
    (hρ : DifferentiableAt ℝ ρ q) (hgrad : realGrad ρ q ≠ 0)
    {x : Cn n} (hx : x ∈ Ω) (hball : Metric.ball x ‖x - q‖ ⊆ Ω) :
    x - q = -‖x - q‖ • unitNormal ρ q := by
  exact N3_normal hΩ hU hiff hq hρ hgrad hx hball

end CConvexGromov.Paper
