import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Standard.NikolovAndreev.N1Modulus

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- `[lem:N-modulus]` (18.28.1) The Dini modulus. If `w 0 = 0`, `w` is monotone on `[0,1]` and
`w(t)/t` is integrable on `(0,1]`, then (i) `w ≥ 0` on `[0,1]`; (ii) `w ≤ ε` on some `[0,a]`,
`a ∈ (0,1]`; (iii) `θ(s) = max (w̃(√s)) (√s)` is monotone on `[0,1/16]`, tends to `0` as `s → 0⁺`, and
`θ(s)/s` is integrable on `(0,1/16]`. -/
theorem lem_18_28_1 (w : ℝ → ℝ) (hw0 : w 0 = 0) (hmono : MonotoneOn w (Set.Icc 0 1))
    (hint : IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) volume) :
    (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t) ∧
    (∀ ε : ℝ, 0 < ε → ∃ a ∈ Set.Ioc (0 : ℝ) 1, ∀ t ∈ Set.Icc 0 a, w t ≤ ε) ∧
    MonotoneOn (theta w) (Set.Icc 0 (1 / 16)) ∧
    Tendsto (theta w) (𝓝[>] 0) (𝓝 0) ∧
    IntegrableOn (fun s : ℝ => theta w s / s) (Set.Ioc 0 (1 / 16)) volume :=
  ⟨N1_nonneg w hw0 hmono, N1_small w hmono hint, N1_theta_mono w hmono,
    N1_theta_tendsto w hw0 hmono hint, N1_theta_integrable w hint⟩

end CConvexGromov.Paper
