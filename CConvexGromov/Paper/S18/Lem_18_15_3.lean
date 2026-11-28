import CConvexGromov.Standard.NpzCaratheodory.Basic
import CConvexGromov.Paper.S18.Lem_18_15_2

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-annulus]` Lower bound for `∫ |-(z²)⁻¹ + φ'(z)|²` over the round annulus `ρ < |z| < r`. -/
theorem lem_18_15_3 {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) {ρ r : ℝ} (hρ : 0 < ρ)
    (hρr : ρ < r) (hr : r < 1) :
    ENNReal.ofReal (π * (1 / ρ ^ 2 - 1 / r ^ 2) + π * ‖deriv φ 0‖ ^ 2 * (r ^ 2 - ρ ^ 2)) ≤
      ∫⁻ z in {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < r}, ENNReal.ofReal (‖-(z ^ 2)⁻¹ + deriv φ z‖ ^ 2) := by
  have hBd : DifferentiableOn ℂ (deriv φ) (ball 0 1) := hφ.deriv isOpen_ball
  let cm : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) * Complex.exp (p.2 * Complex.I)
  have hcm : ∀ s θ, circleMap 0 s θ = cm (s, θ) := fun s θ => by simp [circleMap, cm]
  have hcmc : Continuous cm := by fun_prop
  let g : ℝ × ℝ → ℝ := fun p => p.1 * ‖-(cm p ^ 2)⁻¹ + deriv φ (cm p)‖ ^ 2
  let T : Set (ℝ × ℝ) := Ioo ρ r ×ˢ Ioo (-π) π
  let T' : Set (ℝ × ℝ) := Ioo ρ r ×ˢ univ
  have hTT' : T ⊆ T' := prod_mono subset_rfl (subset_univ _)
  have hTm : MeasurableSet T := measurableSet_Ioo.prod measurableSet_Ioo
  have hnorm : ∀ p ∈ T', ‖cm p‖ = p.1 := by
    intro p hp
    simp [cm, Complex.norm_exp_ofReal_mul_I, abs_of_pos (hρ.trans hp.1.1)]
  have hgc : ContinuousOn g T' := by
    intro p hp
    have hn := hnorm p hp
    have h0 : cm p ≠ 0 := by
      rw [← norm_pos_iff, hn]
      exact hρ.trans hp.1.1
    have hb : cm p ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, hn]
      exact hp.1.2.trans hr
    have h1 : ContinuousAt (fun p => (cm p ^ 2)⁻¹) p :=
      ((hcmc.continuousAt).pow 2).inv₀ (pow_ne_zero 2 h0)
    have h2 : ContinuousAt (fun p => deriv φ (cm p)) p :=
      ContinuousAt.comp (g := deriv φ)
        (hBd.continuousOn.continuousAt (isOpen_ball.mem_nhds hb)) hcmc.continuousAt
    exact (continuousAt_fst.mul ((h1.neg.add h2).norm.pow 2)).continuousWithinAt
  have hg0 : ∀ p ∈ T', 0 ≤ g p := fun p hp =>
    mul_nonneg (hρ.trans hp.1.1).le (by positivity)
  have hA : MeasurableSet {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < r} :=
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)).measurableSet
  set f : ℂ → ENNReal := fun z => ENNReal.ofReal (‖-(z ^ 2)⁻¹ + deriv φ z‖ ^ 2) with hf
  set h : ℝ → ℝ := fun s => 2 * π * (1 / s ^ 3 + ‖deriv φ 0‖ ^ 2 * s) with hh
  have hhc : ContinuousOn h (uIcc ρ r) := by
    rw [uIcc_of_le hρr.le]
    refine continuousOn_const.mul ((continuousOn_const.div (continuousOn_id.pow 3) ?_).add
      (continuousOn_const.mul continuousOn_id))
    intro x hx
    exact pow_ne_zero 3 (hρ.trans_le hx.1).ne'
  have hhi : IntervalIntegrable h volume ρ r := hhc.intervalIntegrable
  have hT : (volume : Measure (ℝ × ℝ)).restrict T =
      (volume.restrict (Ioo ρ r)).prod (volume.restrict (Ioo (-π) π)) := by
    rw [Measure.prod_restrict]
    rfl
  have haem : AEMeasurable (fun p => ENNReal.ofReal (g p))
      ((volume.restrict (Ioo ρ r)).prod (volume.restrict (Ioo (-π) π))) := by
    rw [← hT]
    exact (ENNReal.continuous_ofReal.comp_continuousOn (hgc.mono hTT')).aemeasurable hTm
  calc ENNReal.ofReal (π * (1 / ρ ^ 2 - 1 / r ^ 2) + π * ‖deriv φ 0‖ ^ 2 * (r ^ 2 - ρ ^ 2))
      = ENNReal.ofReal (∫ s in ρ..r, h s) := by
        congr 1
        have hder : ∀ x ∈ uIcc ρ r,
            HasDerivAt (fun s : ℝ => -π * (s ^ 2)⁻¹ + π * ‖deriv φ 0‖ ^ 2 * s ^ 2) (h x) x := by
          intro x hx
          rw [uIcc_of_le hρr.le] at hx
          have hx0 : x ≠ 0 := (hρ.trans_le hx.1).ne'
          have h1 := ((hasDerivAt_pow 2 x).inv (pow_ne_zero 2 hx0)).const_mul (-π)
          have h2 := (hasDerivAt_pow 2 x).const_mul (π * ‖deriv φ 0‖ ^ 2)
          convert h1.add h2 using 1
          simp only [hh]
          field_simp
          ring
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hder hhi]
        have := hρ.ne'
        have := (hρ.trans hρr).ne'
        field_simp
        ring
    _ = ∫⁻ s in Ioo ρ r, ENNReal.ofReal (h s) := by
        rw [intervalIntegral.integral_of_le hρr.le, integral_Ioc_eq_integral_Ioo]
        refine ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hρr.le).mp hhi) ?_
        refine (ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun s hs => ?_)
        have hs0 : 0 < s := hρ.trans hs.1
        simp only [hh, Pi.zero_apply]
        positivity
    _ ≤ ∫⁻ s in Ioo ρ r, ∫⁻ θ in Ioo (-π) π, ENNReal.ofReal (g (s, θ)) := by
        refine setLIntegral_mono' measurableSet_Ioo fun s hs => ?_
        have hs0 : 0 < s := hρ.trans hs.1
        have hc : Continuous fun θ : ℝ => g (s, θ) :=
          hgc.comp_continuous (by fun_prop) fun θ => ⟨hs, mem_univ _⟩
        have hi : IntervalIntegrable (fun θ : ℝ => g (s, θ)) volume (-π) π :=
          hc.intervalIntegrable _ _
        have hpi : -π ≤ π := by linarith [pi_pos]
        rw [← ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hpi).mp hi)
          (ae_of_all _ fun θ => hg0 (s, θ) ⟨hs, mem_univ _⟩),
          ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hpi]
        apply ENNReal.ofReal_le_ofReal
        have h2 := lem_18_15_2 hφ hs0 (hs.2.trans hr)
        have h3 : ∫ θ in (-π)..π, g (s, θ) =
            s * ∫ θ in (-π)..π, ‖-(circleMap 0 s θ ^ 2)⁻¹ + deriv φ (circleMap 0 s θ)‖ ^ 2 := by
          rw [← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun θ _ => ?_
          simp only [g, hcm]
        rw [h3]
        refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h2 hs0.le)
        simp only [hh]
        field_simp
    _ = ∫⁻ p in T, ENNReal.ofReal (g p) := by
        rw [hT, lintegral_prod _ haem]
    _ = ∫⁻ p in T, ENNReal.ofReal p.1 •
          (indicator {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < r} f) (Complex.polarCoord.symm p) := by
        refine setLIntegral_congr_fun hTm fun p hp => ?_
        have hp0 : 0 < p.1 := hρ.trans hp.1.1
        have he : Complex.polarCoord.symm p = cm p := by
          simp [cm, Complex.polarCoord_symm_apply, Complex.exp_mul_I]
        have hn := hnorm p (hTT' hp)
        have hmem : cm p ∈ {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < r} := by
          simp only [mem_ofPred_eq, hn]
          exact hp.1
        simp only [he, indicator_of_mem hmem, smul_eq_mul, hf, g]
        rw [ENNReal.ofReal_mul hp0.le]
    _ ≤ ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 •
          (indicator {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < r} f) (Complex.polarCoord.symm p) := by
        refine lintegral_mono_set ?_
        rw [polarCoord_target]
        exact prod_mono (fun s hs => hρ.trans hs.1) subset_rfl
    _ = ∫⁻ z, indicator {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < r} f z :=
        Complex.lintegral_comp_polarCoord_symm _
    _ = ∫⁻ z in {z : ℂ | ρ < ‖z‖ ∧ ‖z‖ < r}, f z := lintegral_indicator hA _

end CConvexGromov.Paper
