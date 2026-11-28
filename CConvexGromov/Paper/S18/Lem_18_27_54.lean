import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Paper.S18.Lem_18_27_40
import CConvexGromov.Paper.S18.Lem_18_27_48
import CConvexGromov.Paper.S18.Lem_18_27_50
import CConvexGromov.Paper.S18.Lem_18_27_53

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The degree-1 Schwartz identity, node 18.27.54 identity)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal SchwartzMap LineDeriv

/-- `[lem:K2-S2-id]` In the setting of node 53 (`δ > 0`, `Θ` an antisymmetric Schwartz 2-form,
`γ = γ(Θ)`, `Θ' = Θ'(Θ)`): `T̃^t_cl (δ̃_S Θ) − δ̃_S Θ' = E^t_cl (P⌟Θ) − P⌟(b ∧ γ)`. -/
theorem lem_18_27_54 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (hΘ : ∀ j k, Θ k j = -Θ j k) :
    k2TtCl S s δ (deltaTildeYS S Θ) - deltaTildeYS S (k2ThetaPrimeS S s δ Θ) =
      k2EtCl S s δ (k2PContrS S.e Θ) - k2PContrS S.e (k2WedgeS S.bcoef (k2GammaS S s δ Θ)) := by
  have h40 := lem_18_27_40 S hs0 hs1 hδ
  -- `∂_e (c_j • φ) = c_j • ∂_e φ` (`c_j` is `e`-invariant, 40(b))
  have hinv : ∀ (j : Fin n) (φ : 𝓢(Cn n, ℂ)),
      ∂_{S.e} (SchwartzMap.smulLeftCLM ℂ (S.coeffC j) φ) =
        SchwartzMap.smulLeftCLM ℂ (S.coeffC j) (∂_{S.e} φ) :=
    fun j φ => h40.2.1.2.2.2.2.2.2 (S.coeffC j) (S.isTanCoeffInv_coeffC j) φ
  -- `δ̃_S Θ = P⌟Θ + ∂_e (c⌟Θ)`
  have hsplit : ∀ Θ₀ : Fin n → Fin n → 𝓢(Cn n, ℂ),
      deltaTildeYS S Θ₀ =
        k2PContrS S.e Θ₀ + fun k => ∂_{S.e} (k2ContrS S.coeffC Θ₀ k) := by
    intro Θ₀
    funext k
    rw [Pi.add_apply, k2d_deltaTildeYS_apply, k2d_PContrS_apply, k2d_contrS_apply,
      LineDeriv.lineDerivOp_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [k2d_dbarYS_apply, hinv]
  -- `T̃^t_cl (∂_e α) = ∂_e (T̃^t_cl α)` (50(b))
  have h50 := ((lem_18_27_50 S 0 hs0 hs1 hδ).2 (k2ContrS S.coeffC Θ)).2.1
  -- `c⌟Θ' = T̃^t_cl (c⌟Θ)` (53(b))
  have h53 := (lem_18_27_53 S 0 hs0 hs1 hδ Θ hΘ).2.1.2
  -- `P⌟(Λ_S Θ) = Λ_S (P⌟Θ)` (40(b))
  have hPL : k2PContrS S.e (k2LamS2 S.e s δ Θ) = k2LamS S.e s δ (k2PContrS S.e Θ) := by
    funext k
    rw [k2d_lamS_apply, k2d_PContrS_apply, k2d_PContrS_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [k2d_lamS2_apply, h40.2.1.2.1]
  -- `T̃^t_cl = Λ_S + E^t_cl` (48)
  have h48 := (lem_18_27_48 S s δ).2 (k2PContrS S.e Θ)
  rw [hsplit, hsplit, h53, map_add, ← h50, k2d_thetaPrimeS_apply, map_add, hPL, h48]
  abel
