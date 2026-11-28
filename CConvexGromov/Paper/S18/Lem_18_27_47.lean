import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Paper.S18.Lem_18_27_32

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Exact identities for `c · T̃^c_cl` and `c · T̃^t_cl`, node 18.27.47)

Pure pointwise algebra of the shear coefficients (node 32); no hypothesis on `s`, `δ` is needed
(`Λ_S = tanBesselSchwartz e s δ` is a continuous linear map for all `s`, `δ`).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal SchwartzMap

/-- `[lem:K2-T-exact]` (a) `c · (T̃^c_cl Ψ) = Λ_S (c · Ψ)`; (b) `c · (T̃^t_cl α) = |c|² • Λ_S (β · α)`,
in particular `c · (T̃^t_cl α) = 0` whenever `β · α = 0`. -/
theorem lem_18_27_47 {n : ℕ} (S : ShearData n) (s δ : ℝ) :
    -- (a)
    (∀ Ψ : Fin n → 𝓢(Cn n, ℂ),
      k2DotS S.coeffC (k2TcCl S s δ Ψ) = tanBesselSchwartz S.e s δ (k2DotS S.coeffC Ψ)) ∧
    -- (b)
    (∀ α : Fin n → 𝓢(Cn n, ℂ),
      k2DotS S.coeffC (k2TtCl S s δ α) =
        SchwartzMap.smulLeftCLM ℂ (fun x => (S.cNormSq x : ℂ))
          (tanBesselSchwartz S.e s δ (k2DotS S.beta α))) ∧
    -- (b), in particular
    (∀ α : Fin n → 𝓢(Cn n, ℂ),
      k2DotS S.beta α = 0 → k2DotS S.coeffC (k2TtCl S s δ α) = 0) := by
  have hc : ∀ k, (S.coeffC k).HasTemperateGrowth :=
    fun k => (S.isTanCoeffInv_coeffC k).hasTemperateGrowth
  have hcs : ∀ k, (fun x => star (S.coeffC k x)).HasTemperateGrowth :=
    fun k => (S.isTanCoeffInv_star_coeffC k).hasTemperateGrowth
  have hN : ∀ k j, (S.IsubNbar k j).HasTemperateGrowth :=
    fun k j => (k2d_isTanCoeffInv_IsubNbar S k j).hasTemperateGrowth
  have hb : ∀ k, (S.bcoef k).HasTemperateGrowth :=
    fun k => (S.isTanCoeffInv_bcoef k).hasTemperateGrowth
  have hn2 : (fun x => (S.cNormSq x : ℂ)).HasTemperateGrowth :=
    S.isTanCoeffInv_cNormSq.hasTemperateGrowth
  obtain ⟨⟨ha1, -, ha3, -, -, -⟩, -, ⟨-, -, hc3, -, -⟩⟩ := lem_18_27_32 S
  have hB : ∀ α : Fin n → 𝓢(Cn n, ℂ),
      k2DotS S.coeffC (k2TtCl S s δ α) =
        SchwartzMap.smulLeftCLM ℂ (fun x => (S.cNormSq x : ℂ))
          (tanBesselSchwartz S.e s δ (k2DotS S.beta α)) := by
    intro α
    ext x
    simp only [k2d_dotS_apply, k2d_TtCl_apply, sum_apply, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hc _), SchwartzMap.smulLeftCLM_apply_apply (hN _ _),
      SchwartzMap.smulLeftCLM_apply_apply (hcs _), SchwartzMap.smulLeftCLM_apply_apply hn2,
      smul_eq_mul]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hc3, zero_mul, Finset.sum_const_zero, zero_add, ha3]
  refine ⟨fun Ψ => ?_, hB, fun α hα => ?_⟩
  · ext x
    simp only [k2d_dotS_apply, k2d_TcCl_apply, sum_apply, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hc _), SchwartzMap.smulLeftCLM_apply_apply (hN _ _),
      SchwartzMap.smulLeftCLM_apply_apply (hb _), smul_eq_mul]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hc3, ha1, zero_mul, Finset.sum_const_zero, zero_add,
      one_mul]
  · rw [hB, hα, map_zero, map_zero]

end CConvexGromov.Paper
