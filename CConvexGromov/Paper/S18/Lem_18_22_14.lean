import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_3
import CConvexGromov.Paper.S18.Lem_18_22_6

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Approximate midpoints (Lemma 18.22.14)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

open MeasureTheory Filter

/-- The collar distance has approximate midpoints. -/
theorem lem_18_22_14 (hc : CollarHyp M H c₀ C₀ C lam) :
    HasApproxMidpoints (collarDist M H) (M ×ˢ Set.Ici (0 : ℝ)) := by
  have hreach := (lem_18_22_6 hc).1
  have hF0 : ∀ z ∈ M ×ˢ Set.Ici (0 : ℝ), collarGauge H z 0 ≤ 0 := by
    intro z hz
    have h := hc.hom z.2 hz.2 z.1 hz.1 0 0
    simp at h
    simp [collarGauge, h]
  have hF_pos_hom : ∀ z ∈ M ×ˢ Set.Ici (0 : ℝ), ∀ (r : ℝ), 0 ≤ r → ∀ v : Cn n × ℝ,
      collarGauge H z (r • v) = r * collarGauge H z v := by
    intro z hz r hr v
    have h := hc.hom z.2 hz.2 z.1 hz.1 r v.1
    rw [Complex.coe_smul, abs_of_nonneg hr] at h
    simp only [collarGauge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h, abs_mul,
      abs_of_nonneg hr]
    ring
  intro x hx y hy ε hε
  show ∃ m ∈ M ×ˢ Set.Ici (0 : ℝ),
    integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x m ≤
      integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y / 2 + ε ∧
    integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) m y ≤
      integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y / 2 + ε
  obtain ⟨σ₀, hσ₀, hfin₀⟩ := hreach x hx y hy
  have hed_ne_top : integratedEdist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y ≠ ⊤ :=
    ne_top_of_le_ne_top hfin₀ (integratedEdist_le_gaugeLength hσ₀)
  have hed_lt : integratedEdist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y <
      ENNReal.ofReal (integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y + ε) := by
    rw [ENNReal.ofReal_add (integratedDist_nonneg _ _ x y) hε.le,
      integratedDist_eq_toReal, ENNReal.ofReal_toReal hed_ne_top]
    exact ENNReal.lt_add_right hed_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨σ, hσ_lt⟩ := iInf_lt_iff.mp hed_lt
  obtain ⟨hσ, hlen_lt⟩ := iInf_lt_iff.mp hσ_lt
  obtain ⟨Mb, hM_nn, hF_le_M⟩ := lem_18_22_3 hc hσ
  obtain ⟨⟨K, hK⟩, hσ0, hσ1, hσ_mem⟩ := hσ
  have hsub_upper : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      gaugeLength (collarGauge H) (subCurve σ a b) ≤ ENNReal.ofReal (Mb * (b - a)) := by
    intro a b ha hab hb
    rw [gaugeLength_subCurve_eq hF0 hF_pos_hom hσ_mem ha hab hb]
    have hae : ∀ᵐ u ∂(volume.restrict (Icc a b)),
        ENNReal.ofReal ((collarGauge H) (σ u) (deriv σ u)) ≤ ENNReal.ofReal Mb := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun u hu =>
        ENNReal.ofReal_le_ofReal (hF_le_M u ⟨ha.trans hu.1, hu.2.trans hb⟩)
    calc ∫⁻ u in Icc a b, ENNReal.ofReal ((collarGauge H) (σ u) (deriv σ u))
        ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal Mb := lintegral_mono_ae hae
      _ = ENNReal.ofReal Mb * ENNReal.ofReal (b - a) := by
          simp [Real.volume_Icc, mul_comm]
      _ = ENNReal.ofReal (Mb * (b - a)) := (ENNReal.ofReal_mul hM_nn).symm
  let L : ℝ → ℝ := fun s => (gaugeLength (collarGauge H) (subCurve σ 0 s)).toReal
  let K_L : ℝ≥0 := ⟨Mb, hM_nn⟩
  have hL_cont : ContinuousOn L (Icc (0 : ℝ) 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := K_L) fun s₁ hs₁ s₂ hs₂ => ?_).continuousOn
    have haux : ∀ u₁ u₂ : ℝ, u₁ ∈ Icc (0 : ℝ) 1 → u₂ ∈ Icc (0 : ℝ) 1 → u₁ ≤ u₂ →
        |L u₂ - L u₁| ≤ Mb * (u₂ - u₁) := by
      intro u₁ u₂ hu₁ hu₂ h12
      have hadd := gaugeLength_subCurve_add hF0 hF_pos_hom hσ_mem le_rfl hu₁.1 h12 hu₂.2
      have hfin1 : gaugeLength (collarGauge H) (subCurve σ 0 u₁) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub_upper le_rfl hu₁.1 hu₁.2)
      have hfin12 : gaugeLength (collarGauge H) (subCurve σ u₁ u₂) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub_upper hu₁.1 h12 hu₂.2)
      have hto : L u₂ = L u₁ + (gaugeLength (collarGauge H) (subCurve σ u₁ u₂)).toReal := by
        dsimp [L]
        rw [← hadd, ENNReal.toReal_add hfin1 hfin12]
      have hdiff_nn : 0 ≤ L u₂ - L u₁ := by rw [hto]; simp [ENNReal.toReal_nonneg]
      have hdiff_le : L u₂ - L u₁ ≤ Mb * (u₂ - u₁) := by
        rw [hto, add_sub_cancel_left,
          ← ENNReal.toReal_ofReal (mul_nonneg hM_nn (sub_nonneg.mpr h12))]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsub_upper hu₁.1 h12 hu₂.2)
      rwa [abs_of_nonneg hdiff_nn]
    change |L s₁ - L s₂| ≤ Mb * |s₁ - s₂|
    rcases le_total s₁ s₂ with h12 | h21
    · rw [abs_sub_comm (L s₁), abs_sub_comm s₁, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact haux s₁ s₂ hs₁ hs₂ h12
    · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      exact haux s₂ s₁ hs₂ hs₁ h21
  have hL0 : L 0 = 0 := by
    dsimp [L]
    rw [gaugeLength_subCurve_eq hF0 hF_pos_hom hσ_mem le_rfl le_rfl zero_le_one, Icc_self]
    simp
  have hL1_eq : gaugeLength (collarGauge H) (subCurve σ 0 1) = gaugeLength (collarGauge H) σ :=
    gaugeLength_subCurve_eq hF0 hF_pos_hom hσ_mem le_rfl zero_le_one le_rfl
  have hL1_le : L 1 ≤ integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y + ε := by
    dsimp [L]
    rw [hL1_eq, ← ENNReal.toReal_ofReal (add_nonneg (integratedDist_nonneg (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y) hε.le)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen_lt.le
  have hL1_nn : 0 ≤ L 1 := ENNReal.toReal_nonneg
  have htarget : L 1 / 2 ∈ Icc (L 0) (L 1) := by rw [hL0]; exact ⟨by linarith, by linarith⟩
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := intermediate_value_Icc zero_le_one hL_cont htarget
  refine ⟨σ s₀, hσ_mem s₀ hs₀, ?_, ?_⟩
  · have hadm₁ := isAdmissibleCurve_subCurve ⟨⟨K, hK⟩, hσ0, hσ1, hσ_mem⟩ le_rfl hs₀.1 hs₀.2
    rw [hσ0] at hadm₁
    have hfin₁ : gaugeLength (collarGauge H) (subCurve σ 0 s₀) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub_upper le_rfl hs₀.1 hs₀.2)
    have hd₁ : integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x (σ s₀) ≤ L s₀ := by
      refine integratedDist_le_of_isAdmissibleCurve hadm₁ ENNReal.toReal_nonneg ?_
      dsimp [L]; rw [ENNReal.ofReal_toReal hfin₁]
    linarith
  · have hadm₂ := isAdmissibleCurve_subCurve ⟨⟨K, hK⟩, hσ0, hσ1, hσ_mem⟩ hs₀.1 hs₀.2 le_rfl
    rw [hσ1] at hadm₂
    have hfin₁ : gaugeLength (collarGauge H) (subCurve σ 0 s₀) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub_upper le_rfl hs₀.1 hs₀.2)
    have hfin₂ : gaugeLength (collarGauge H) (subCurve σ s₀ 1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub_upper hs₀.1 hs₀.2 le_rfl)
    have hsum_L : L 1 = L s₀ + (gaugeLength (collarGauge H) (subCurve σ s₀ 1)).toReal := by
      dsimp [L]
      rw [← gaugeLength_subCurve_add hF0 hF_pos_hom hσ_mem le_rfl hs₀.1 hs₀.2 le_rfl,
        ENNReal.toReal_add hfin₁ hfin₂]
    have hd₂ : integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) (σ s₀) y ≤ (gaugeLength (collarGauge H) (subCurve σ s₀ 1)).toReal := by
      refine integratedDist_le_of_isAdmissibleCurve hadm₂ ENNReal.toReal_nonneg ?_
      rw [ENNReal.ofReal_toReal hfin₂]
    linarith

end CConvexGromov.Paper
