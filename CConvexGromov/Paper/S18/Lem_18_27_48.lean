import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Paper.S18.Lem_18_27_32

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Commutator decomposition of `T̃^c_cl`, `T̃^t_cl`, node 18.27.48 algebra)

Pure algebra (node 32 and the definitions); no hypothesis on `s`, `δ` is needed.

Both identities are instances of `k48_decomp`: for coefficient lists `p, q` with `N̄_{kl} = p_k q_l`
(`p = b, q = c` for `T̃^c_cl`; `p = conj c, q = β` for `T̃^t_cl`, node 32(b)),
`Σ_j (I−N̄)_{kj} Λ(Σ_l (I−N̄)_{jl} ψ_l) + p_k Λ(Σ_l q_l ψ_l)
 = Λ ψ_k + Σ_l τ₀(p_k, q_l, 1) ψ_l + Σ_{j,l} τ₀(m_{kj}, N̄_{jl}, 1) ψ_l`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal SchwartzMap

/-- The common algebra of both clauses of node 48 (componentwise). -/
theorem k48_decomp {n : ℕ} (S : ShearData n) (s δ : ℝ) (p q : Fin n → Cn n → ℂ)
    (hp : ∀ k, (p k).HasTemperateGrowth) (hq : ∀ l, (q l).HasTemperateGrowth)
    (hN : ∀ (k l : Fin n) (x : Cn n), star (S.Ncoef k l x) = p k x * q l x)
    (Ψ : Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    ∑ j, SchwartzMap.smulLeftCLM ℂ (S.IsubNbar k j) (tanBesselSchwartz S.e s δ
          (∑ l, SchwartzMap.smulLeftCLM ℂ (S.IsubNbar j l) (Ψ l))) +
        SchwartzMap.smulLeftCLM ℂ (p k) (tanBesselSchwartz S.e s δ
          (∑ l, SchwartzMap.smulLeftCLM ℂ (q l) (Ψ l))) =
      tanBesselSchwartz S.e s δ (Ψ k) +
        (∑ l, k2Tau0 S.e s δ (p k) (q l) (fun _ => 1) (Ψ l) +
          ∑ j, ∑ l, k2Tau0 S.e s δ (S.mcoef k j) (fun x => star (S.Ncoef j l x)) (fun _ => 1)
            (Ψ l)) := by
  set L := tanBesselSchwartz S.e s δ with hL
  have hA : ∀ k j : Fin n, (S.IsubNbar k j).HasTemperateGrowth := fun k j =>
    (k2d_isTanCoeffInv_IsubNbar S k j).hasTemperateGrowth
  have hm : ∀ k j : Fin n, (S.mcoef k j).HasTemperateGrowth := fun k j =>
    (k2d_isTanCoeffInv_mcoef S k j).hasTemperateGrowth
  have hNb : ∀ j l : Fin n, (fun x => star (S.Ncoef j l x)).HasTemperateGrowth := fun j l =>
    (S.isTanCoeffInv_star_Ncoef j l).hasTemperateGrowth
  -- 32(c): `Σ_j (I−N̄)_{kj} N̄_{jl} = 0`
  have h32c := (lem_18_27_32 S).2.2.2.1
  -- `Σ_l (I−N̄)_{jl} ψ_l = ψ_j − Σ_l N̄_{jl} ψ_l`
  have hinner : ∀ j, ∑ l, SchwartzMap.smulLeftCLM ℂ (S.IsubNbar j l) (Ψ l) =
      Ψ j - ∑ l, SchwartzMap.smulLeftCLM ℂ (fun x => star (S.Ncoef j l x)) (Ψ l) := by
    intro j
    ext x
    simp only [sum_apply, sub_apply, SchwartzMap.smulLeftCLM_apply_apply (hA _ _),
      SchwartzMap.smulLeftCLM_apply_apply (hNb _ _), smul_eq_mul, ShearData.IsubNbar, sub_mul,
      Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  simp_rw [hinner, map_sub, map_sum, k2d_tau0_apply, k2d_commS_apply, SchwartzMap.smulLeftCLM_const,
    smul_apply, ContinuousLinearMap.id_apply, one_smul]
  ext x
  simp only [add_apply, sub_apply, sum_apply, SchwartzMap.smulLeftCLM_apply_apply (hA _ _),
    SchwartzMap.smulLeftCLM_apply_apply (hm _ _), SchwartzMap.smulLeftCLM_apply_apply (hNb _ _),
    SchwartzMap.smulLeftCLM_apply_apply (hp _), SchwartzMap.smulLeftCLM_apply_apply (hq _),
    smul_eq_mul]
  -- the pointwise algebra
  have hmA : ∀ j, S.mcoef k j x = -S.IsubNbar k j x := fun j => by
    simp only [ShearData.mcoef, ShearData.IsubNbar]; ring
  have h1 : ∑ j, ∑ l, S.mcoef k j x *
        ((L (SchwartzMap.smulLeftCLM ℂ (fun x => star (S.Ncoef j l x)) (Ψ l))) x -
          star (S.Ncoef j l x) * (L (Ψ l)) x) =
      -∑ j, S.IsubNbar k j x *
        ∑ l, (L (SchwartzMap.smulLeftCLM ℂ (fun x => star (S.Ncoef j l x)) (Ψ l))) x := by
    have h0 : ∑ j, ∑ l, S.mcoef k j x * (star (S.Ncoef j l x) * (L (Ψ l)) x) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      have := h32c k l x
      calc ∑ j, S.mcoef k j x * (star (S.Ncoef j l x) * (L (Ψ l)) x)
          = -(∑ j, S.IsubNbar k j x * star (S.Ncoef j l x)) * (L (Ψ l)) x := by
            rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [hmA]; ring
        _ = 0 := by rw [this]; ring
    simp_rw [mul_sub, Finset.sum_sub_distrib, h0, sub_zero, Finset.mul_sum,
      ← Finset.sum_neg_distrib, hmA, neg_mul]
  have h2 : ∑ l, p k x * ((L (SchwartzMap.smulLeftCLM ℂ (q l) (Ψ l))) x - q l x * (L (Ψ l)) x) =
      p k x * ∑ l, (L (SchwartzMap.smulLeftCLM ℂ (q l) (Ψ l))) x -
        ∑ l, star (S.Ncoef k l x) * (L (Ψ l)) x := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, Finset.mul_sum, hN, mul_assoc]
  have h3 : ∑ j, S.IsubNbar k j x * ((L (Ψ j)) x -
        ∑ l, (L (SchwartzMap.smulLeftCLM ℂ (fun x => star (S.Ncoef j l x)) (Ψ l))) x) =
      (L (Ψ k)) x - ∑ j, star (S.Ncoef k j x) * (L (Ψ j)) x -
        ∑ j, S.IsubNbar k j x *
          ∑ l, (L (SchwartzMap.smulLeftCLM ℂ (fun x => star (S.Ncoef j l x)) (Ψ l))) x := by
    simp only [mul_sub, Finset.sum_sub_distrib, ShearData.IsubNbar, sub_mul, ite_mul, one_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp only [mul_sub, Finset.mul_sum, Finset.sum_sub_distrib] at h1 h2 h3 ⊢
  linear_combination h3 - h2 - h1

/-- `[lem:K2-T-decomp]` `T̃^c_cl Ψ = Λ_S Ψ + E^c_cl Ψ` and `T̃^t_cl α = Λ_S α + E^t_cl α`
(componentwise on `𝓢ⁿ`). -/
theorem lem_18_27_48 {n : ℕ} (S : ShearData n) (s δ : ℝ) :
    -- `T̃^c_cl = Λ_S + E^c_cl`
    (∀ Ψ : Fin n → 𝓢(Cn n, ℂ), k2TcCl S s δ Ψ = k2LamS S.e s δ Ψ + k2EcCl S s δ Ψ) ∧
    -- `T̃^t_cl = Λ_S + E^t_cl`
    (∀ α : Fin n → 𝓢(Cn n, ℂ), k2TtCl S s δ α = k2LamS S.e s δ α + k2EtCl S s δ α) := by
  have h32b := (lem_18_27_32 S).2.1
  have hc : ∀ Ψ : Fin n → 𝓢(Cn n, ℂ), k2TcCl S s δ Ψ = k2LamS S.e s δ Ψ + k2EcCl S s δ Ψ := by
    intro Ψ
    funext k
    rw [Pi.add_apply, k2d_TcCl_apply, k2d_lamS_apply, k2d_EcCl_apply]
    exact k48_decomp S s δ S.bcoef S.coeffC
      (fun k => (S.isTanCoeffInv_bcoef k).hasTemperateGrowth)
      (fun l => (S.isTanCoeffInv_coeffC l).hasTemperateGrowth) h32b.2.2.1 Ψ k
  have ht : ∀ α : Fin n → 𝓢(Cn n, ℂ), k2TtCl S s δ α = k2LamS S.e s δ α + k2EtCl S s δ α := by
    intro α
    funext k
    rw [Pi.add_apply, k2d_TtCl_apply, k2d_lamS_apply, k2d_EtCl_apply]
    exact k48_decomp S s δ (fun k x => star (S.coeffC k x)) S.beta
      (fun k => (S.isTanCoeffInv_star_coeffC k).hasTemperateGrowth)
      (fun l => (S.isTanCoeffInv_beta l).hasTemperateGrowth) h32b.2.2.2.1 α k
  exact ⟨hc, ht⟩

end CConvexGromov.Paper
