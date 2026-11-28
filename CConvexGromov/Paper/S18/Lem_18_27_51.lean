import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Paper.S18.Lem_18_27_40
import CConvexGromov.Paper.S18.Lem_18_27_47
import CConvexGromov.Paper.S18.Lem_18_27_48

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The degree-0 Schwartz identity, node 18.27.51,(c))
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal SchwartzMap
open scoped LineDeriv

/-- `[lem:K2-S-id]` For `δ > 0` and `Ψ ∈ 𝓢ⁿ`:
`div̄_S (T̃^c_cl Ψ) − Λ_S (div̄_S Ψ) = Σ_k P^S_k ((E^c_cl Ψ)_k)`. -/
theorem lem_18_27_51 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ Ψ : Fin n → 𝓢(Cn n, ℂ),
      divbarYS S (k2TcCl S s δ Ψ) - tanBesselSchwartz S.e s δ (divbarYS S Ψ) =
        ∑ k, tanDbarS S.e k (k2EcCl S s δ Ψ k) := by
  intro Ψ
  obtain ⟨-, ⟨hΛd, hΛP, -, -, -, -, hinv⟩, -, -, -⟩ := lem_18_27_40 S hs0 hs1 hδ
  have h47 := (lem_18_27_47 S s δ).1 Ψ
  have h48 := (lem_18_27_48 S s δ).1 Ψ
  -- `Σ_k c_k • ∂_e φ_k = ∂_e (c · Φ)` (`c_k` is `e`-invariant)
  have hce : ∀ Φ : Fin n → 𝓢(Cn n, ℂ),
      ∑ k, SchwartzMap.smulLeftCLM ℂ (S.coeffC k) (∂_{S.e} (Φ k)) =
        ∂_{S.e} (k2DotS S.coeffC Φ) := by
    intro Φ
    rw [k2d_dotS_apply, LineDeriv.lineDerivOp_sum]
    exact Finset.sum_congr rfl fun k _ => (hinv _ (S.isTanCoeffInv_coeffC k) _).symm
  -- `div̄_S Φ = Σ_k P^S_k φ_k + ∂_e (c · Φ)`
  have hsplit : ∀ Φ : Fin n → 𝓢(Cn n, ℂ),
      divbarYS S Φ = ∑ k, tanDbarS S.e k (Φ k) + ∂_{S.e} (k2DotS S.coeffC Φ) := by
    intro Φ
    rw [k2d_divbarYS_apply, ← hce, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => k2d_dbarYS_apply S k (Φ k)
  -- `ψ'_k − Λ_S ψ_k = (E^c_cl Ψ)_k`
  have hE : ∀ k, k2EcCl S s δ Ψ k =
      k2TcCl S s δ Ψ k - tanBesselSchwartz S.e s δ (Ψ k) := by
    intro k
    rw [h48, Pi.add_apply, k2d_lamS_apply, add_sub_cancel_left]
  rw [hsplit, hsplit, h47, map_add, map_sum, hΛd]
  simp_rw [hΛP, hE, map_sub, Finset.sum_sub_distrib]
  abel

end CConvexGromov.Paper
