import CConvexGromov.Paper.S18.Lem_18_27_40
import CConvexGromov.Paper.S18.Lem_18_27_47
import CConvexGromov.Paper.S18.Lem_18_27_48
import CConvexGromov.Paper.S18.Lem_18_27_50
import CConvexGromov.Standard.KohnNirenberg.K2CoordsAlg

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The 2-form test construction, node 18.27.53,(d))

`α := c⌟Θ = k2ContrS S.coeffC Θ`, `γ := γ(Θ) = k2GammaS S s δ Θ`, `Θ' := Θ'(Θ) = k2ThetaPrimeS S s δ Θ`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal SchwartzMap

/-- Pointwise evaluation of multiplication by an `𝒜_e` coefficient. -/
theorem k53_smul_apply {n : ℕ} {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeffInv e a)
    (φ : 𝓢(Cn n, ℂ)) (x : Cn n) : SchwartzMap.smulLeftCLM ℂ a φ x = a x * φ x := by
  rw [SchwartzMap.smulLeftCLM_apply_apply ha.hasTemperateGrowth, smul_eq_mul]

/-- `τ₀(a₁,a₂,1)(a • φ) = τ₀(a₁,a₂,a) φ`. -/
theorem k53_tau0_one_smul {n : ℕ} (e : Cn n) (s δ : ℝ) (a₁ a₂ a : Cn n → ℂ)
    (φ : 𝓢(Cn n, ℂ)) :
    k2Tau0 e s δ a₁ a₂ (fun _ => 1) (SchwartzMap.smulLeftCLM ℂ a φ) = k2Tau0 e s δ a₁ a₂ a φ := by
  rw [k2d_tau0_apply, k2d_tau0_apply, SchwartzMap.smulLeftCLM_const]
  simp

/-- Rotating a triple finite sum. -/
theorem k53_sum_rot {M : Type*} [AddCommMonoid M] {n : ℕ} (F : Fin n → Fin n → Fin n → M) :
    ∑ j, ∑ l, ∑ i, F j l i = ∑ i, ∑ l, ∑ j, F j l i :=
  calc ∑ j, ∑ l, ∑ i, F j l i = ∑ l, ∑ j, ∑ i, F j l i := Finset.sum_comm
    _ = ∑ l, ∑ i, ∑ j, F j l i := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ j, F j l i := Finset.sum_comm

/-- `τ₀(1,a,1) = [Λ_S, a]`. -/
theorem k53_tau0_one_one {n : ℕ} (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (φ : 𝓢(Cn n, ℂ)) :
    k2Tau0 e s δ (fun _ => 1) a (fun _ => 1) φ = k2CommS e s δ a φ := by
  rw [k2d_tau0_apply, SchwartzMap.smulLeftCLM_const]
  simp

/-- `[lem:K2-Theta]` Let `δ > 0` and `Θ` an antisymmetric Schwartz 2-form. Then
(a) `Θ'` is antisymmetric; (b) `c · γ = 0` and `c ⌟ Θ' = T̃^t_cl α`;
(c) `γ = E^t_cl α + [Λ_S, c⌟] Θ`, i.e. `γ_k = Σ_{i,l} G_{k,il} Θ_{il}` with
`G_{k,il} = τ₀(conj c_k, β_l, c_i) + Σ_j τ₀(m_{kj}, N̄_{jl}, c_i) + [l = k] τ₀(1, c_i, 1)`;
(d) if every `Θ_{jk}` vanishes everywhere outside `H_η`, so does every `Θ'_{jk}`. -/
theorem lem_18_27_53 {n : ℕ} (S : ShearData n) (p : Cn n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (hΘ : ∀ j k, Θ k j = -Θ j k) :
    -- (a)
    (∀ j k, k2ThetaPrimeS S s δ Θ k j = -k2ThetaPrimeS S s δ Θ j k) ∧
    -- (b)
    (k2DotS S.coeffC (k2GammaS S s δ Θ) = 0 ∧
      k2ContrS S.coeffC (k2ThetaPrimeS S s δ Θ) = k2TtCl S s δ (k2ContrS S.coeffC Θ)) ∧
    -- (c)
    (k2GammaS S s δ Θ =
        k2EtCl S s δ (k2ContrS S.coeffC Θ) + k2CommContrS S.e s δ S.coeffC Θ ∧
      ∀ k, k2GammaS S s δ Θ k = ∑ i, ∑ l,
        (k2Tau0 S.e s δ (fun x => star (S.coeffC k x)) (S.beta l) (S.coeffC i) (Θ i l) +
          ∑ j, k2Tau0 S.e s δ (S.mcoef k j) (fun x => star (S.Ncoef j l x)) (S.coeffC i)
            (Θ i l) +
          (if l = k then k2Tau0 S.e s δ (fun _ => 1) (S.coeffC i) (fun _ => 1) (Θ i l)
            else 0))) ∧
    -- (d)
    (∀ η : ℝ, 0 < η → (∀ j k, ∀ y ∉ k2Heta S p η, Θ j k y = 0) →
      ∀ j k, ∀ y ∉ k2Heta S p η, k2ThetaPrimeS S s δ Θ j k y = 0) := by
  have ha : ∀ j k, k2ThetaPrimeS S s δ Θ k j = -k2ThetaPrimeS S s δ Θ j k := by
    intro j k
    simp only [k2d_thetaPrimeS_apply, Pi.add_apply, k2d_lamS2_apply, k2d_wedgeS_apply, hΘ j k,
      map_neg]
    abel
  have hcγ : k2DotS S.coeffC (k2GammaS S s δ Θ) = 0 := by
    have hβα : k2DotS S.beta (k2ContrS S.coeffC Θ) = 0 := by
      ext x
      simp only [k2d_dotS_apply, sum_apply, k53_smul_apply (S.isTanCoeffInv_beta _),
        k2d_contrS_apply, k53_smul_apply (S.isTanCoeffInv_coeffC _), zero_apply]
      rw [S.sum_beta_mul x (fun k => ∑ j, S.coeffC j x * Θ j k x),
        S.sum_coeffC_mul_contract x (fun j k => Θ j k x) (fun j k => by simp [hΘ j k]),
        zero_div]
    rw [k2d_gammaS_apply, map_sub, (lem_18_27_47 S s δ).2.2 _ hβα, zero_sub, neg_eq_zero]
    ext x
    simp only [k2d_dotS_apply, sum_apply, k53_smul_apply (S.isTanCoeffInv_coeffC _),
      k2d_contrS_apply, k2d_lamS2_apply, zero_apply]
    exact S.sum_coeffC_mul_contract x (fun j k => tanBesselSchwartz S.e s δ (Θ j k) x)
      (fun j k => by simp [hΘ j k])
  have hcb : k2ContrS S.coeffC (k2ThetaPrimeS S s δ Θ) = k2TtCl S s δ (k2ContrS S.coeffC Θ) := by
    have hw : k2ContrS S.coeffC (k2WedgeS S.bcoef (k2GammaS S s δ Θ)) = k2GammaS S s δ Θ := by
      funext k
      ext x
      have h0 := congrArg (fun φ : 𝓢(Cn n, ℂ) => φ x) hcγ
      simp only [k2d_dotS_apply, sum_apply, k53_smul_apply (S.isTanCoeffInv_coeffC _),
        zero_apply] at h0
      simp only [k2d_contrS_apply, k2d_wedgeS_apply, sum_apply, sub_apply,
        k53_smul_apply (S.isTanCoeffInv_coeffC _), k53_smul_apply (S.isTanCoeffInv_bcoef _)]
      have hx := k2Contr_wedge (fun j => S.coeffC j x) (fun j => S.bcoef j x)
        (fun j => k2GammaS S s δ Θ j x) k
      simp only [k2Contr, k2Wedge] at hx
      rw [hx, S.sum_coeffC_mul_bcoef x, h0]
      ring
    rw [k2d_thetaPrimeS_apply, map_add, hw, k2d_gammaS_apply]
    abel
  have hc1 : k2GammaS S s δ Θ =
      k2EtCl S s δ (k2ContrS S.coeffC Θ) + k2CommContrS S.e s δ S.coeffC Θ := by
    rw [k2d_gammaS_apply, (lem_18_27_48 S s δ).2]
    funext k
    simp only [Pi.sub_apply, Pi.add_apply, k2d_lamS_apply, k2d_contrS_apply, k2d_lamS2_apply,
      k2d_commContrS_apply, k2d_commS_apply, map_sum, Finset.sum_sub_distrib]
    abel
  have hc2 : ∀ k, k2GammaS S s δ Θ k = ∑ i, ∑ l,
      (k2Tau0 S.e s δ (fun x => star (S.coeffC k x)) (S.beta l) (S.coeffC i) (Θ i l) +
        ∑ j, k2Tau0 S.e s δ (S.mcoef k j) (fun x => star (S.Ncoef j l x)) (S.coeffC i)
          (Θ i l) +
        (if l = k then k2Tau0 S.e s δ (fun _ => 1) (S.coeffC i) (fun _ => 1) (Θ i l)
          else 0)) := by
    intro k
    rw [hc1, Pi.add_apply, k2d_EtCl_apply, k2d_commContrS_apply]
    simp only [k2d_contrS_apply, map_sum, k53_tau0_one_smul,
      k53_tau0_one_one, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun l i => k2Tau0 S.e s δ (fun x => star (S.coeffC k x)) (S.beta l) (S.coeffC i) (Θ i l))]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl (k53_sum_rot _)) rfl
  have hd : ∀ η : ℝ, 0 < η → (∀ j k, ∀ y ∉ k2Heta S p η, Θ j k y = 0) →
      ∀ j k, ∀ y ∉ k2Heta S p η, k2ThetaPrimeS S s δ Θ j k y = 0 := by
    intro η hη hΘη
    have h40 := (lem_18_27_40 S hs0 hs1 hδ).2.2.2.1 p η
    have hΛ : ∀ j k, ∀ y ∉ k2Heta S p η, tanBesselSchwartz S.e s δ (Θ j k) y = 0 :=
      fun j k => (h40 _ (hΘη j k)).1
    have hα : ∀ k, ∀ y ∉ k2Heta S p η, k2ContrS S.coeffC Θ k y = 0 := by
      intro k y hy
      rw [k2d_contrS_apply, sum_apply]
      exact Finset.sum_eq_zero fun j _ =>
        ((h40 _ (hΘη j k)).2 _ (S.isTanCoeffInv_coeffC j).isTanCoeff).1 y hy
    have hcΛ : ∀ k, ∀ y ∉ k2Heta S p η, k2ContrS S.coeffC (k2LamS2 S.e s δ Θ) k y = 0 := by
      intro k y hy
      rw [k2d_contrS_apply, sum_apply]
      exact Finset.sum_eq_zero fun j _ =>
        ((h40 _ (hΛ j k)).2 _ (S.isTanCoeffInv_coeffC j).isTanCoeff).1 y hy
    have hγ : ∀ k, ∀ y ∉ k2Heta S p η, k2GammaS S s δ Θ k y = 0 := by
      intro k y hy
      rw [k2d_gammaS_apply, Pi.sub_apply, sub_apply,
        ((lem_18_27_50 S p hs0 hs1 hδ).1 η hη _ hα k y hy).2.1, hcΛ k y hy, sub_zero]
    intro j k y hy
    rw [k2d_thetaPrimeS_apply, Pi.add_apply, Pi.add_apply, add_apply, k2d_lamS2_apply,
      k2d_wedgeS_apply, sub_apply, hΛ j k y hy,
      ((h40 _ (hγ k)).2 _ (S.isTanCoeffInv_bcoef j).isTanCoeff).1 y hy,
      ((h40 _ (hγ j)).2 _ (S.isTanCoeffInv_bcoef k).isTanCoeff).1 y hy]
    simp
  exact ⟨ha, ⟨hcγ, hcb⟩, ⟨hc1, hc2⟩, hd⟩

end CConvexGromov.Paper
