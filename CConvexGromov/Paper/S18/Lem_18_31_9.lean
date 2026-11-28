import CConvexGromov.Foundations.RealStructure
import CConvexGromov.Standard.BergmanReproducing.LogNorm

/-!
# Lemma 18.31.9 (`lem:R-lognorm`)

Wirtinger derivatives of `log ‖κ‖²` for an anti-holomorphic Hilbert-space valued map on `ℂⁿ`.
The general statements (`wirt_log_norm_sq`, `wirtBar_log_norm_sq`, `wirt_wirtBar_log_norm_sq`,
`isGreatest_orth_sup`) are in `CConvexGromov/Standard/BergmanReproducing/LogNorm.lean`.
-/

namespace CConvexGromov.Paper

open CConvexGromov Filter Topology
open CConvexGromov.Standard.BergmanReproducing
open scoped InnerProductSpace

/-- [lem:R-lognorm] The mixed second Wirtinger derivative of `log ‖κ‖²`:
`∂_v ∂̄_v log ‖κ‖² = ‖a‖²/‖κ‖² - |⟪κ, a⟫|²/‖κ‖⁴` with `a = dκ(v)`. -/
theorem lem_18_31_9 {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {κ : Cn n → H} {κ' : Cn n → Cn n →L[ℝ] H} {z v : Cn n}
    (hκ : ∀ᶠ y in 𝓝 z, HasFDerivAt κ (κ' y) y)
    (hanti : ∀ y h, κ' y (Complex.I • h) = -(Complex.I • κ' y h)) (h0 : κ z ≠ 0)
    {b : Cn n →L[ℝ] H} (hb : HasFDerivAt (fun y => κ' y v) b z)
    (hbanti : ∀ h, b (Complex.I • h) = -(Complex.I • b h)) :
    wirt (fun y => wirtBar (fun w => ((Real.log (‖κ w‖ ^ 2) : ℝ) : ℂ)) y v) z v =
      ⟪κ' z v, κ' z v⟫_ℂ / ⟪κ z, κ z⟫_ℂ -
        ⟪κ z, κ' z v⟫_ℂ * ⟪κ' z v, κ z⟫_ℂ / ⟪κ z, κ z⟫_ℂ ^ 2 :=
  wirt_wirtBar_log_norm_sq hκ hanti h0 hb hbanti

end CConvexGromov.Paper

