import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Standard.NikolovAndreev.N11Interior

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- `[lem:N-interior]` (18.28.11) `k_Ω` is bounded on compact subsets: (i) if `B(x, R) ⊂ Ω` and
`‖y - x‖ ≤ R/2` then `k_Ω(x,y) ≤ 2‖y - x‖/R` (and the segment has finite length); (ii) any two points
of `Ω` are joined by an admissible curve of finite `κ_Ω`-length; (iii) for every `δ₀ > 0`,
`k_Ω` is bounded on `{δ ≥ δ₀}`. -/
theorem lem_18_28_11 {n : ℕ} (Ω : Set (Cn n)) (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω) :
    (∀ x y : Cn n, ∀ R : ℝ, 0 < R → Metric.ball x R ⊆ Ω → ‖y - x‖ ≤ R / 2 →
      kobayashiDist Ω x y ≤ 2 * ‖y - x‖ / R ∧
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω x y σ ∧ gaugeLength (kobayashiRoyden Ω) σ ≠ ⊤) ∧
    (∀ x ∈ Ω, ∀ y ∈ Ω,
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω x y σ ∧ gaugeLength (kobayashiRoyden Ω) σ ≠ ⊤) ∧
    (∀ δ₀ : ℝ, 0 < δ₀ → ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
      δ₀ ≤ bdist Ω x → δ₀ ≤ bdist Ω y → kobayashiDist Ω x y ≤ M) := by
  refine ⟨fun x y R hR hsub hy => ?_, n11_reach hD, fun δ₀ hδ => n11_bounded hD hb hδ⟩
  obtain ⟨h1, h2⟩ := n11_segment hR hsub hy
  exact ⟨n11_kobayashiDist_le hR hsub hy, _, h1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2⟩

end CConvexGromov.Paper
