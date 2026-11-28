import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Paper.S18.Lem_18_27_40
import CConvexGromov.Paper.S18.Lem_18_27_45

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Supports and `∂_e` on the Schwartz side of `T̃`, node 18.27.50 on `𝓢`)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal SchwartzMap LineDeriv

/-- Vanishing outside a set is preserved by finite sums of Schwartz functions. -/
lemma k50_vanish_sum {n : ℕ} {H : Set (Cn n)} {ι : Type*} (s : Finset ι)
    (f : ι → 𝓢(Cn n, ℂ)) (hf : ∀ i ∈ s, ∀ y ∉ H, f i y = 0) :
    ∀ y ∉ H, (∑ i ∈ s, f i) y = 0 := by
  refine Finset.sum_induction f (fun g : 𝓢(Cn n, ℂ) => ∀ y ∉ H, g y = 0) ?_ ?_ hf
  · intro g h hg hh y hy
    simp [hg y hy, hh y hy]
  · intro y _
    rfl

/-- Vanishing outside a set is preserved by sums of two Schwartz functions. -/
lemma k50_vanish_add {n : ℕ} {H : Set (Cn n)} {f g : 𝓢(Cn n, ℂ)}
    (hf : ∀ y ∉ H, f y = 0) (hg : ∀ y ∉ H, g y = 0) : ∀ y ∉ H, (f + g) y = 0 := by
  intro y hy
  simp [hf y hy, hg y hy]

/-- `[lem:K2-T-schwartz]` For `δ > 0`, `Ψ ∈ 𝓢ⁿ`: (a) if every `ψ_k` vanishes everywhere outside `H_η`,
so does every component of `T̃^c_cl Ψ`, `T̃^t_cl Ψ`, `E^c_cl Ψ`, `E^t_cl Ψ`;
(b) `∂_e` (componentwise) commutes with `T̃^c_cl`, `T̃^t_cl`, `E^c_cl`, `E^t_cl`. -/
theorem lem_18_27_50 {n : ℕ} (S : ShearData n) (p : Cn n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    -- (a)
    (∀ η : ℝ, 0 < η → ∀ Ψ : Fin n → 𝓢(Cn n, ℂ), (∀ k, ∀ y ∉ k2Heta S p η, Ψ k y = 0) →
      ∀ k, ∀ y ∉ k2Heta S p η,
        k2TcCl S s δ Ψ k y = 0 ∧ k2TtCl S s δ Ψ k y = 0 ∧
          k2EcCl S s δ Ψ k y = 0 ∧ k2EtCl S s δ Ψ k y = 0) ∧
    -- (b)
    (∀ Ψ : Fin n → 𝓢(Cn n, ℂ),
      (fun k => ∂_{S.e} (k2TcCl S s δ Ψ k)) = k2TcCl S s δ (fun k => ∂_{S.e} (Ψ k)) ∧
        (fun k => ∂_{S.e} (k2TtCl S s δ Ψ k)) = k2TtCl S s δ (fun k => ∂_{S.e} (Ψ k)) ∧
        (fun k => ∂_{S.e} (k2EcCl S s δ Ψ k)) = k2EcCl S s δ (fun k => ∂_{S.e} (Ψ k)) ∧
        (fun k => ∂_{S.e} (k2EtCl S s δ Ψ k)) = k2EtCl S s δ (fun k => ∂_{S.e} (Ψ k))) := by
  have h40 := lem_18_27_40 S hs0 hs1 hδ
  -- the coefficients
  have iA : ∀ k j, IsTanCoeffInv S.e (S.IsubNbar k j) := k2d_isTanCoeffInv_IsubNbar S
  have ib : ∀ k, IsTanCoeffInv S.e (S.bcoef k) := S.isTanCoeffInv_bcoef
  have ic : ∀ k, IsTanCoeffInv S.e (S.coeffC k) := S.isTanCoeffInv_coeffC
  have icc : ∀ k, IsTanCoeffInv S.e (fun x => star (S.coeffC k x)) := S.isTanCoeffInv_star_coeffC
  have iβ : ∀ k, IsTanCoeffInv S.e (S.beta k) := S.isTanCoeffInv_beta
  have im : ∀ k j, IsTanCoeffInv S.e (S.mcoef k j) := k2d_isTanCoeffInv_mcoef S
  have iN : ∀ j l, IsTanCoeffInv S.e (fun x => star (S.Ncoef j l x)) := S.isTanCoeffInv_star_Ncoef
  have i1 : IsTanCoeffInv S.e (fun _ : Cn n => (1 : ℂ)) := IsTanCoeffInv.const S.e 1
  -- (a): the elementary operations preserve vanishing outside `H_η`
  have hA : ∀ η : ℝ, 0 < η → ∀ Ψ : Fin n → 𝓢(Cn n, ℂ), (∀ k, ∀ y ∉ k2Heta S p η, Ψ k y = 0) →
      ∀ k, ∀ y ∉ k2Heta S p η,
        k2TcCl S s δ Ψ k y = 0 ∧ k2TtCl S s δ Ψ k y = 0 ∧
          k2EcCl S s δ Ψ k y = 0 ∧ k2EtCl S s δ Ψ k y = 0 := by
    intro η hη Ψ hΨ k
    set H := k2Heta S p η
    have hsm : ∀ a : Cn n → ℂ, IsTanCoeffInv S.e a → ∀ φ : 𝓢(Cn n, ℂ), (∀ y ∉ H, φ y = 0) →
        ∀ y ∉ H, SchwartzMap.smulLeftCLM ℂ a φ y = 0 :=
      fun a ha φ hφ => ((h40.2.2.2.1 p η φ hφ).2 a ha.isTanCoeff).1
    have hΛ : ∀ φ : 𝓢(Cn n, ℂ), (∀ y ∉ H, φ y = 0) →
        ∀ y ∉ H, tanBesselSchwartz S.e s δ φ y = 0 :=
      fun φ hφ => (h40.2.2.2.1 p η φ hφ).1
    have hτ : ∀ a₁ a₂ a₃ : Cn n → ℂ, IsTanCoeffInv S.e a₁ → IsTanCoeffInv S.e a₂ →
        IsTanCoeffInv S.e a₃ → ∀ φ : 𝓢(Cn n, ℂ), (∀ y ∉ H, φ y = 0) →
        ∀ y ∉ H, k2Tau0 S.e s δ a₁ a₂ a₃ φ y = 0 :=
      fun a₁ a₂ a₃ h₁ h₂ h₃ φ hφ =>
        (lem_18_27_45 S p hs0 hs1 h₁.isTanCoeff h₂.isTanCoeff h₃.isTanCoeff).2.2.2.2
          δ hδ η hη φ hφ
    have hMat : ∀ (A : Fin n → Fin n → Cn n → ℂ), (∀ j l, IsTanCoeffInv S.e (A j l)) →
        ∀ j, ∀ y ∉ H, (∑ l, SchwartzMap.smulLeftCLM ℂ (A j l) (Ψ l)) y = 0 :=
      fun A hA j => k50_vanish_sum _ _ fun l _ => hsm _ (hA j l) _ (hΨ l)
    have hDot : ∀ (a : Fin n → Cn n → ℂ), (∀ l, IsTanCoeffInv S.e (a l)) →
        ∀ y ∉ H, (∑ l, SchwartzMap.smulLeftCLM ℂ (a l) (Ψ l)) y = 0 :=
      fun a ha => hMat (fun _ => a) (fun _ l => ha l) k
    have hMain : ∀ y ∉ H, (∑ j, SchwartzMap.smulLeftCLM ℂ (S.IsubNbar k j)
        (tanBesselSchwartz S.e s δ (∑ l, SchwartzMap.smulLeftCLM ℂ (S.IsubNbar j l) (Ψ l)))) y
          = 0 :=
      k50_vanish_sum _ _ fun j _ => hsm _ (iA k j) _ (hΛ _ (hMat _ iA j))
    have hEm : ∀ y ∉ H, (∑ j, ∑ l, k2Tau0 S.e s δ (S.mcoef k j) (fun x => star (S.Ncoef j l x))
        (fun _ => 1) (Ψ l)) y = 0 :=
      k50_vanish_sum _ _ fun j _ => k50_vanish_sum _ _ fun l _ =>
        hτ _ _ _ (im k j) (iN j l) i1 _ (hΨ l)
    intro y hy
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [k2d_TcCl_apply]
      exact k50_vanish_add hMain (hsm _ (ib k) _ (hΛ _ (hDot _ ic))) y hy
    · rw [k2d_TtCl_apply]
      exact k50_vanish_add hMain (hsm _ (icc k) _ (hΛ _ (hDot _ iβ))) y hy
    · rw [k2d_EcCl_apply]
      exact k50_vanish_add (k50_vanish_sum _ _ fun l _ =>
        hτ _ _ _ (ib k) (ic l) i1 _ (hΨ l)) hEm y hy
    · rw [k2d_EtCl_apply]
      exact k50_vanish_add (k50_vanish_sum _ _ fun l _ =>
        hτ _ _ _ (icc k) (iβ l) i1 _ (hΨ l)) hEm y hy
  -- (b): `∂_e` commutes with `Λ_S`, with multiplication by `e`-invariant coefficients and with `τ₀`
  have hB : ∀ Ψ : Fin n → 𝓢(Cn n, ℂ),
      (fun k => ∂_{S.e} (k2TcCl S s δ Ψ k)) = k2TcCl S s δ (fun k => ∂_{S.e} (Ψ k)) ∧
        (fun k => ∂_{S.e} (k2TtCl S s δ Ψ k)) = k2TtCl S s δ (fun k => ∂_{S.e} (Ψ k)) ∧
        (fun k => ∂_{S.e} (k2EcCl S s δ Ψ k)) = k2EcCl S s δ (fun k => ∂_{S.e} (Ψ k)) ∧
        (fun k => ∂_{S.e} (k2EtCl S s δ Ψ k)) = k2EtCl S s δ (fun k => ∂_{S.e} (Ψ k)) := by
    intro Ψ
    have hΛ : ∀ φ : 𝓢(Cn n, ℂ),
        ∂_{S.e} (tanBesselSchwartz S.e s δ φ) = tanBesselSchwartz S.e s δ (∂_{S.e} φ) :=
      fun φ => (h40.2.1.1 S.e φ).symm
    have hsm : ∀ a : Cn n → ℂ, IsTanCoeffInv S.e a → ∀ φ : 𝓢(Cn n, ℂ),
        ∂_{S.e} (SchwartzMap.smulLeftCLM ℂ a φ) = SchwartzMap.smulLeftCLM ℂ a (∂_{S.e} φ) :=
      h40.2.1.2.2.2.2.2.2
    have hτ : ∀ a₁ a₂ a₃ : Cn n → ℂ, IsTanCoeffInv S.e a₁ → IsTanCoeffInv S.e a₂ →
        IsTanCoeffInv S.e a₃ → ∀ φ : 𝓢(Cn n, ℂ),
        ∂_{S.e} (k2Tau0 S.e s δ a₁ a₂ a₃ φ) = k2Tau0 S.e s δ a₁ a₂ a₃ (∂_{S.e} φ) :=
      fun a₁ a₂ a₃ h₁ h₂ h₃ φ =>
        (lem_18_27_45 S p hs0 hs1 h₁.isTanCoeff h₂.isTanCoeff h₃.isTanCoeff).2.2.2.1
          δ hδ h₁ h₂ h₃ φ
    refine ⟨?_, ?_, ?_, ?_⟩ <;> funext k
    · rw [k2d_TcCl_apply, k2d_TcCl_apply]
      simp only [LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_sum, hsm _ (iA _ _),
        hsm _ (ib _), hsm _ (ic _), hΛ]
    · rw [k2d_TtCl_apply, k2d_TtCl_apply]
      simp only [LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_sum, hsm _ (iA _ _),
        hsm _ (icc _), hsm _ (iβ _), hΛ]
    · rw [k2d_EcCl_apply, k2d_EcCl_apply]
      simp only [LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_sum,
        hτ _ _ _ (ib _) (ic _) i1, hτ _ _ _ (im _ _) (iN _ _) i1]
    · rw [k2d_EtCl_apply, k2d_EtCl_apply]
      simp only [LineDeriv.lineDerivOp_add, LineDeriv.lineDerivOp_sum,
        hτ _ _ _ (icc _) (iβ _) i1, hτ _ _ _ (im _ _) (iN _ _) i1]
  exact ⟨hA, hB⟩

end CConvexGromov.Paper
