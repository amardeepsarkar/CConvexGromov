import CConvexGromov.Foundations.API.Bergman
import CConvexGromov.Paper.S18.Thm_18_15
import CConvexGromov.Paper.S18.Thm_18_19

/-!
# Lemma 18.30.1 (`lem:R-bm-lower`): lower bound for the Bergman metric

`β_D ≥ γ_D` (Hahn), `γ_D(z;v) ≥ |v| / (4 r_D(z;v))` (Theorem 18.15) and the gauge comparison
`∑_j |⟨u_j,v⟩| / τ_j ≤ 2ⁿ |v| / r_D(z;v)` give the lower bound with constant `1 / (4·2ⁿ)`.
-/

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov
open scoped InnerProductSpace

/-- `[lem:R-bm-lower]` Lower bound for the Bergman metric of a bounded ℂ-convex domain by the
minimal-basis gauge, with the explicit constant `1 / (4·2ⁿ)`. -/
theorem lem_18_30_1 {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)} (hb : Bornology.IsBounded D)
    (hc : IsCConvex D) {z : Cn n} (hz : z ∈ D) {u : Fin n → Cn n}
    (hu : IsMinimalBasisAt D z u) (v : Cn n) :
    1 / (4 * 2 ^ n) * (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) ≤
      bergmanMetric D z v := by
  have hD : IsOpen D := hc.1.1
  have hsupp : HasComplexSupports D := thm_18_19 D hb hc
  have hsum := minimalBasis_sum_le_two_pow_mul_dirSupportGauge hn hD hb hsupp hz hu v
  rcases eq_or_ne v 0 with rfl | hv
  · simp [bergmanMetric_zero_right]
  have h1 := thm_18_15 D hb hc z hz v hv
  have h2 := caratheodoryReiffen_le_bergmanMetric hD hb hz v
  have hg : dirSupportGauge D z v = 4 * (‖v‖ / (4 * dirRadius D z v)) := by
    unfold dirSupportGauge
    rw [mul_comm 4 (dirRadius D z v), ← div_div]
    ring
  have hp : (0 : ℝ) < 4 * 2 ^ n := by positivity
  rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hp]
  calc (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j)
      ≤ 2 ^ n * (4 * (‖v‖ / (4 * dirRadius D z v))) := by rw [← hg]; exact hsum
    _ ≤ 2 ^ n * (4 * bergmanMetric D z v) := by
        have := h1.trans h2
        gcongr
    _ = bergmanMetric D z v * (4 * 2 ^ n) := by ring

end CConvexGromov.Paper
