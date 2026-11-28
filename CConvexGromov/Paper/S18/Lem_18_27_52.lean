import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Standard.KohnNirenberg.K52Assemble
import CConvexGromov.Paper.S18.Lem_18_27_14
import CConvexGromov.Paper.S18.Lem_18_27_43
import CConvexGromov.Paper.S18.Lem_18_27_44
import CConvexGromov.Paper.S18.Lem_18_27_45
import CConvexGromov.Paper.S18.Lem_18_27_51

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Existence of `R = S_δᵗ`, node 18.27.52

`S_δ Ψ := div̄_S(T̃^c_cl Ψ) − Λ_S div̄_S Ψ` is not a Lean definition; its transpose is stated
existentially. The pairing identity (i) is written in the form consumed by node 60, step (4):
`(∫ W · div̄_S(T̃^c_cl Ψ)) = (∫ W · Λ_S(div̄_S Ψ)) + pair1 (R W) Ψ`, which is v2's
`(∫ W · (div̄_S(T̃^c_cl Ψ) − Λ_S(div̄_S Ψ))) = pair1 (R W) Ψ` after `integral_sub`
(`L² × 𝓢` products are integrable, `k2b_integrable_l2Fn_mul_schwartz`).

Proof (v2): by 51, `S_δ Ψ = Σ_k P^S_k (E^c_cl Ψ)_k`, a sum of terms `P^S_k τ₀(a₁, a₂, 1) ψ_l`.
For each such term, `k52_term` gives the transpose `T = Y(1, a₂, P_k, a₁) − Z(1, a₂, P_k a₁)`
(45(a), 43(b)), a CLM for fixed `δ` (44(d)), with `ofReal ‖T† z‖² ≤ ofReal C · tanNormSq z`, `C`
independent of `δ` (44(a): `‖T†‖ = ‖T‖`; 44(b): `Y† = Y'(ā₁, ā₂, P̄_k, 1)`; 44(c); 14.2).
`k52_assemble` (helper file `K52Assemble`) puts the terms together.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap

/-- One term of `S_δ`: the transpose of `φ ↦ P^S_k (τ₀(a₁, a₂, 1) φ)` is
`T = Y(1, a₂, P_k, a₁) − Z(1, a₂, P_k a₁)`, with a `δ`-uniform tangential bound on `T†`. -/
theorem k52_term {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {a₁ a₂ : Cn n → ℂ} (ha₁ : IsTanCoeff S.e a₁) (ha₂ : IsTanCoeff S.e a₂) (k : Fin n) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ T : L2Fn n →L[ℂ] L2Fn n,
      (∀ (W : L2Fn n) (φ : 𝓢(Cn n, ℂ)),
        (∫ x, (W : Cn n → ℂ) x * (tanDbarS S.e k ∘L k2Tau0 S.e s δ a₁ a₂ (fun _ => 1)) φ x) =
          ∫ x, (T W : Cn n → ℂ) x * φ x) ∧
      ∀ z : L2Fn n, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint T) z‖ ^ 2) ≤
        ENNReal.ofReal C * tanNormSq S.e s z := by
  have h1 := IsTanCoeff.const S.e (1 : ℂ)
  have ha₁' := k2b_isTanCoeff_tanDbar ha₁ S.e k
  have hZ := lem_18_27_44 S hs0 hs1 h1 ha₂ ha₁'
  have hY := lem_18_27_44 S hs0 hs1 h1 ha₂ ha₁
  have hY' := lem_18_27_44 S hs0 hs1 ha₁.star ha₂.star h1.star
  obtain ⟨CZ, hCZ0, hCZ⟩ := hZ.1.1
  obtain ⟨CY, hCY1, hCY⟩ := hY'.2.2.1 (.Pbar k) trivial
  refine ⟨2 * CY + 2 * CZ ^ 2, by positivity, fun δ hδ => ?_⟩
  obtain ⟨hZadd, hZsmul, -⟩ := hZ.2.2.2 δ hδ
  obtain ⟨hYadd, hYsmul, -, -, CYb, -, hCYb⟩ := (hY.2.2.2 δ hδ).2.2 (.P k) trivial
  let ZL : L2Fn n →ₗ[ℂ] L2Fn n :=
    { toFun := k2Z S.e s δ (fun _ => 1) a₂ (tanDbar S.e k a₁)
      map_add' := hZadd
      map_smul' := hZsmul }
  let ZC : L2Fn n →L[ℂ] L2Fn n := ZL.mkContinuous CZ (fun w => hCZ δ hδ w)
  let YL : L2Fn n →ₗ[ℂ] L2Fn n :=
    { toFun := k2Y S.e s δ (fun _ => 1) a₂ (.P k) a₁
      map_add' := hYadd
      map_smul' := hYsmul }
  let YC : L2Fn n →L[ℂ] L2Fn n := YL.mkContinuous CYb (fun w => (hCYb w).1)
  have hZC : ∀ w, ZC w = k2Z S.e s δ (fun _ => 1) a₂ (tanDbar S.e k a₁) w := fun _ => rfl
  have hYC : ∀ w, YC w = k2Y S.e s δ (fun _ => 1) a₂ (.P k) a₁ w := fun _ => rfl
  refine ⟨YC - ZC, fun W φ => ?_, fun z => ?_⟩
  · -- (i): 45(a) with `X = P_k`, then 43(b) for both terms
    have h45 := (lem_18_27_45 S 0 hs0 hs1 ha₁ ha₂ h1).1 δ hδ (.P k) φ
    have h43a := ((lem_18_27_43 S hs0 hs1 ha₁' ha₂ h1).2 δ hδ W φ).1
    have h43b := ((lem_18_27_43 S hs0 hs1 ha₁ ha₂ h1).2 δ hδ W φ).2 (.P k) trivial
    have hL : (∫ x, (W : Cn n → ℂ) x *
        (tanDbarS S.e k ∘L k2Tau0 S.e s δ a₁ a₂ (fun _ => 1)) φ x) =
        (∫ x, (W : Cn n → ℂ) x * k2Tau0 S.e s δ (tanDbar S.e k a₁) a₂ (fun _ => 1) φ x) +
          ∫ x, (W : Cn n → ℂ) x * k2Tau1 S.e s δ a₁ a₂ (.P k) (fun _ => 1) φ x := by
      rw [← integral_add (k2b_integrable_l2Fn_mul_schwartz _ _)
        (k2b_integrable_l2Fn_mul_schwartz _ _)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      have hx := congrArg (fun f : 𝓢(Cn n, ℂ) => f x) h45
      simp only [add_apply] at hx
      simp only [ContinuousLinearMap.comp_apply]
      rw [← mul_add]
      exact congrArg _ hx
    have hR : (∫ x, (((YC - ZC) W : L2Fn n) : Cn n → ℂ) x * φ x) =
        (∫ x, (YC W : Cn n → ℂ) x * φ x) - ∫ x, (ZC W : Cn n → ℂ) x * φ x := by
      rw [← integral_sub (k2b_integrable_l2Fn_mul_schwartz _ _)
        (k2b_integrable_l2Fn_mul_schwartz _ _)]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (YC W) (ZC W)] with x hx
      rw [sub_apply, hx, Pi.sub_apply, sub_mul]
    rw [hL, hR, hYC, hZC, h43a, h43b]
    ring
  · -- (ii)
    have hYadj : ContinuousLinearMap.adjoint YC z =
        k2Y' S.e s δ (fun x => star (a₁ x)) (fun x => star (a₂ x)) (.Pbar k)
          (fun x => star ((fun _ => (1 : ℂ)) x)) z := by
      refine ext_inner_right ℂ fun v => ?_
      have hb := (hY.2.1 (.P k) trivial).2 δ hδ v z
      calc ⟪ContinuousLinearMap.adjoint YC z, v⟫_ℂ = ⟪z, YC v⟫_ℂ :=
            ContinuousLinearMap.adjoint_inner_left _ _ _
        _ = (starRingEnd ℂ) ⟪YC v, z⟫_ℂ := (inner_conj_symm _ _).symm
        _ = (starRingEnd ℂ) ⟪v, k2Y' S.e s δ (fun x => star (a₁ x)) (fun x => star (a₂ x))
              (.Pbar k) (fun x => star ((fun _ => (1 : ℂ)) x)) z⟫_ℂ := by
            rw [hYC]; exact congrArg _ hb
        _ = _ := inner_conj_symm _ _
    have hZn : ‖ContinuousLinearMap.adjoint ZC z‖ ≤ CZ * ‖z‖ := by
      refine ((ContinuousLinearMap.adjoint ZC).le_opNorm z).trans ?_
      rw [LinearIsometryEquiv.norm_map]
      gcongr
      exact LinearMap.mkContinuous_norm_le _ hCZ0 _
    have hTn : ‖ContinuousLinearMap.adjoint (YC - ZC) z‖ ≤
        ‖ContinuousLinearMap.adjoint YC z‖ + CZ * ‖z‖ := by
      rw [map_sub, sub_apply]
      exact (norm_sub_le _ _).trans (by gcongr)
    have hsq : ‖ContinuousLinearMap.adjoint (YC - ZC) z‖ ^ 2 ≤
        2 * ‖ContinuousLinearMap.adjoint YC z‖ ^ 2 + 2 * CZ ^ 2 * ‖z‖ ^ 2 := by
      have h0 := norm_nonneg (ContinuousLinearMap.adjoint (YC - ZC) z)
      nlinarith [sq_nonneg (‖ContinuousLinearMap.adjoint YC z‖ - CZ * ‖z‖)]
    have h14 := (lem_18_27_14 S.norm_e).2.1 s hs0.le z
    have hY'b := hCY δ hδ z
    rw [← hYadj] at hY'b
    calc ENNReal.ofReal (‖ContinuousLinearMap.adjoint (YC - ZC) z‖ ^ 2)
        ≤ ENNReal.ofReal (2 * ‖ContinuousLinearMap.adjoint YC z‖ ^ 2 + 2 * CZ ^ 2 * ‖z‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal 2 * ENNReal.ofReal (‖ContinuousLinearMap.adjoint YC z‖ ^ 2) +
            ENNReal.ofReal (2 * CZ ^ 2) * ENNReal.ofReal (‖z‖ ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal CY * tanNormSq S.e s z) +
            ENNReal.ofReal (2 * CZ ^ 2) * tanNormSq S.e s z := by
          gcongr
      _ = ENNReal.ofReal (2 * CY + 2 * CZ ^ 2) * tanNormSq S.e s z := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (q := CY) (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_mul (q := CZ ^ 2) (by norm_num : (0 : ℝ) ≤ 2)]
          ring

/-- `[lem:K2-S]` There is `C ≥ 0` (independent of `δ`) such that for every `δ > 0` there is
`R : L2Fn n →L[ℂ] L2Form n 1` (depending on `δ`) with
(i) `(∫ W · div̄_S (T̃^c_cl Ψ)) = (∫ W · Λ_S (div̄_S Ψ)) + pair1 (R W) Ψ` for all `W ∈ L²`, `Ψ ∈ 𝓢ⁿ`;
(ii) `ofReal ‖R† z‖² ≤ ofReal C · tanNormSqForm e s z` for all `z ∈ L2Form n 1`. -/
theorem lem_18_27_52 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ R : L2Fn n →L[ℂ] L2Form n 1,
      -- (i)
      (∀ (W : L2Fn n) (Ψ : Fin n → 𝓢(Cn n, ℂ)),
        (∫ x, (W : Cn n → ℂ) x * (divbarYS S (k2TcCl S s δ Ψ)) x) =
          (∫ x, (W : Cn n → ℂ) x * (tanBesselSchwartz S.e s δ (divbarYS S Ψ)) x) +
            pair1 (R W) (fun k => ⇑(Ψ k))) ∧
      -- (ii)
      (∀ z : L2Form n 1,
        ENNReal.ofReal (‖(ContinuousLinearMap.adjoint R) z‖ ^ 2) ≤
          ENNReal.ofReal C * tanNormSqForm S.e s z) := by
  classical
  let F : ℝ → Fin n → (Fin n ⊕ Fin n × Fin n) → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ) :=
    fun δ l i => Sum.elim
      (fun k => tanDbarS S.e k ∘L k2Tau0 S.e s δ (S.bcoef k) (S.coeffC l) (fun _ => 1))
      (fun kj => tanDbarS S.e kj.1 ∘L
        k2Tau0 S.e s δ (S.mcoef kj.1 kj.2) (fun x => star (S.Ncoef kj.2 l x)) (fun _ => 1)) i
  have hF : ∀ l i, ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ T : L2Fn n →L[ℂ] L2Fn n,
      (∀ (W : L2Fn n) (φ : 𝓢(Cn n, ℂ)),
        (∫ x, (W : Cn n → ℂ) x * F δ l i φ x) = ∫ x, (T W : Cn n → ℂ) x * φ x) ∧
      ∀ z : L2Fn n, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint T) z‖ ^ 2) ≤
        ENNReal.ofReal C * tanNormSq S.e s z := by
    intro l i
    rcases i with k | ⟨k, j⟩
    · exact k52_term S hs0 hs1 (S.isTanCoeffInv_bcoef k).isTanCoeff
        (S.isTanCoeffInv_coeffC l).isTanCoeff k
    · exact k52_term S hs0 hs1 (k2d_isTanCoeffInv_mcoef S k j).isTanCoeff
        (S.isTanCoeffInv_star_Ncoef j l).isTanCoeff k
  obtain ⟨C, hC0, hC⟩ := k52_assemble F hF
  refine ⟨C, hC0, fun δ hδ => ?_⟩
  obtain ⟨R, hRi, hRii⟩ := hC δ hδ
  refine ⟨R, fun W Ψ => ?_, hRii⟩
  have h51 := lem_18_27_51 S hs0 hs1 hδ Ψ
  have hF' : ∀ l, ∑ i, F δ l i (Ψ l) =
      ∑ k, tanDbarS S.e k (k2Tau0 S.e s δ (S.bcoef k) (S.coeffC l) (fun _ => 1) (Ψ l)) +
        ∑ k, ∑ j, tanDbarS S.e k (k2Tau0 S.e s δ (S.mcoef k j) (fun x => star (S.Ncoef j l x))
          (fun _ => 1) (Ψ l)) := by
    intro l
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    rfl
  have hsum : ∑ k, tanDbarS S.e k (k2EcCl S s δ Ψ k) = ∑ l, ∑ i, F δ l i (Ψ l) := by
    simp only [hF', k2d_EcCl_apply, map_add, map_sum, Finset.sum_add_distrib]
    exact congrArg₂ (· + ·) Finset.sum_comm
      ((Finset.sum_congr rfl fun k _ => Finset.sum_comm).trans Finset.sum_comm)
  rw [← hRi W Ψ, ← hsum, ← h51,
    ← integral_add (k2b_integrable_l2Fn_mul_schwartz _ _) (k2b_integrable_l2Fn_mul_schwartz _ _)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  simp only [sub_apply]
  ring

end CConvexGromov.Paper
