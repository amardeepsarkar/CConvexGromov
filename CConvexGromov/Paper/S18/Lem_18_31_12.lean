import CConvexGromov.Paper.S18.Lem_18_31_5
import CConvexGromov.Paper.S18.Lem_18_31_7
import CConvexGromov.Foundations.API.Psh
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Lemma 18.31.12 (`lem:R-psh`)

`log K_D` is continuous plurisubharmonic on a bounded open set: the sub-mean-value inequality on
a disc centred at `a` follows from Jensen's formula applied to the kernel function `K_a`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Metric
open CConvexGromov.Standard.BergmanReproducing

/-- [lem:R-psh] On a bounded open set `D ⊆ ℂⁿ`, `log K_D` is continuous plurisubharmonic. -/
theorem lem_18_31_12 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D) (hb : Bornology.IsBounded D) :
    IsContinuousPSH D (fun z => Real.log (bergmanKernelDiag D z)) := by
  haveI := completeSpace_holSubmodule D hD
  have hcont : ContinuousOn (fun z => Real.log (bergmanKernelDiag D z)) D :=
    (lem_18_31_7 D hD hb).continuousOn
  refine ⟨hcont, fun a b hab => ?_⟩
  have haD : a ∈ D := by simpa using hab 0 (by simp)
  obtain ⟨hKd, -, -, hKa, hKle, -⟩ := lem_18_31_5 D hD haD
  have hposa := bergmanKernelDiag_pos hD hb haD
  have hφc : Continuous (fun ζ : ℂ => a + ζ • b) := by fun_prop
  have hU : IsOpen ((fun ζ : ℂ => a + ζ • b) ⁻¹' D) := hD.preimage hφc
  have hsubU : closedBall (0 : ℂ) 1 ⊆ (fun ζ : ℂ => a + ζ • b) ⁻¹' D := fun ζ hζ =>
    hab ζ (by simpa using hζ)
  have hgd : DifferentiableOn ℂ (fun ζ : ℂ => rep (kv (volume : Measure (Cn n)) D a) (a + ζ • b))
      ((fun ζ : ℂ => a + ζ • b) ⁻¹' D) :=
    hKd.comp (by fun_prop : Differentiable ℂ (fun ζ : ℂ => a + ζ • b)).differentiableOn
      (fun ζ hζ => hζ)
  have hga : AnalyticOnNhd ℂ (fun ζ : ℂ => rep (kv (volume : Measure (Cn n)) D a) (a + ζ • b))
      (closedBall 0 |1|) := by
    rw [abs_one]
    exact (hgd.analyticOnNhd hU).mono hsubU
  -- a lower bound for `log K` on the closed disc
  obtain ⟨m, hm⟩ : ∃ m : ℝ, ∀ ζ : ℂ, ‖ζ‖ ≤ 1 →
      m ≤ Real.log (bergmanKernelDiag D (a + ζ • b)) := by
    have hcompact : IsCompact ((fun ζ : ℂ => a + ζ • b) '' closedBall (0 : ℂ) 1) :=
      (isCompact_closedBall 0 1).image hφc
    have hsubD : (fun ζ : ℂ => a + ζ • b) '' closedBall (0 : ℂ) 1 ⊆ D := by
      rintro _ ⟨ζ, hζ, rfl⟩
      exact hsubU hζ
    obtain ⟨m, hm⟩ := hcompact.bddBelow_image (hcont.mono hsubD)
    exact ⟨m, fun ζ hζ => hm ⟨_, ⟨ζ, by simpa using hζ, rfl⟩, rfl⟩⟩
  obtain ⟨La, hLa⟩ : ∃ La : ℝ, La = Real.log (bergmanKernelDiag D a) := ⟨_, rfl⟩
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = Real.exp ((m + La) / 2) := ⟨_, rfl⟩
  have hC : 0 < C := by rw [hCdef]; exact Real.exp_pos _
  have hlogC : 2 * Real.log C = m + La := by rw [hCdef, Real.log_exp]; ring
  have hha : AnalyticOnNhd ℂ (fun ζ : ℂ => rep (kv (volume : Measure (Cn n)) D a) (a + ζ • b) / (C : ℂ))
      (closedBall 0 |1|) := hga.div_const
  have hh0 : (fun ζ : ℂ => rep (kv (volume : Measure (Cn n)) D a) (a + ζ • b) / (C : ℂ)) 0 ≠ 0 := by
    have hC' : (C : ℂ) ≠ 0 := by exact_mod_cast hC.ne'
    have hK' : (bergmanKernelDiag D a : ℂ) ≠ 0 := by exact_mod_cast hposa.ne'
    simp [hKa, hC', hK']
  have hJ := AnalyticOnNhd.circleAverage_log_norm (c := 0) (R := 1) one_ne_zero hha hh0
  have hsum : 0 ≤ ∑ᶠ u, (MeromorphicOn.divisor
      (fun ζ : ℂ => rep (kv (volume : Measure (Cn n)) D a) (a + ζ • b) / (C : ℂ)) (closedBall 0 |1|) u : ℝ) *
      Real.log (1 * ‖(0 : ℂ) - u‖⁻¹) := by
    refine finsum_nonneg fun u => ?_
    by_cases hu : u ∈ closedBall (0 : ℂ) |1|
    · refine mul_nonneg (mod_cast MeromorphicOn.AnalyticOnNhd.divisor_nonneg hha u) ?_
      rcases eq_or_ne u 0 with rfl | hu0
      · simp
      · apply Real.log_nonneg
        rw [one_mul, zero_sub, norm_neg]
        rw [abs_one, mem_closedBall, dist_zero_right] at hu
        exact (one_le_inv₀ (norm_pos_iff.mpr hu0)).mpr hu
    · simp [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hu]
  have hJ' : Real.log ‖rep (kv (volume : Measure (Cn n)) D a) (a + (0 : ℂ) • b) / (C : ℂ)‖ ≤
      (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Real.log ‖rep (kv (volume : Measure (Cn n)) D a) (a + circleMap 0 1 θ • b) / (C : ℂ)‖ := by
    have h := hJ
    rw [Real.circleAverage_def, smul_eq_mul] at h
    linarith
  have hlhs : Real.log ‖rep (kv (volume : Measure (Cn n)) D a) (a + (0 : ℂ) • b) / (C : ℂ)‖ = La - Real.log C := by
    rw [zero_smul, add_zero, hKa, norm_div, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg hposa.le, Real.norm_of_nonneg hC.le,
      Real.log_div hposa.ne' hC.ne', hLa]
  -- pointwise comparison on the circle
  have hpt : ∀ θ : ℝ, 2 * Real.log ‖rep (kv (volume : Measure (Cn n)) D a) (a + circleMap 0 1 θ • b) / (C : ℂ)‖ ≤
      Real.log (bergmanKernelDiag D (a + Complex.exp ((θ : ℂ) * Complex.I) • b)) - m := by
    intro θ
    have hcm : circleMap 0 1 θ = Complex.exp ((θ : ℂ) * Complex.I) := by simp [circleMap]
    rw [hcm]
    have hnorm : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ ≤ 1 := by
      rw [Complex.norm_exp_ofReal_mul_I]
    have hwD : a + Complex.exp ((θ : ℂ) * Complex.I) • b ∈ D := hab _ hnorm
    have hmw := hm _ hnorm
    have hposw := bergmanKernelDiag_pos hD hb hwD
    by_cases hz0 : rep (kv (volume : Measure (Cn n)) D a) (a + Complex.exp ((θ : ℂ) * Complex.I) • b) = 0
    · rw [hz0, zero_div, norm_zero, Real.log_zero]
      linarith
    · have hgpos : 0 < ‖rep (kv (volume : Measure (Cn n)) D a) (a + Complex.exp ((θ : ℂ) * Complex.I) • b)‖ :=
        norm_pos_iff.mpr hz0
      have h1 := hKle _ hwD
      have h2 : Real.log (‖rep (kv (volume : Measure (Cn n)) D a) (a + Complex.exp ((θ : ℂ) * Complex.I) • b)‖ ^ 2) ≤
          Real.log (bergmanKernelDiag D (a + Complex.exp ((θ : ℂ) * Complex.I) • b) *
            bergmanKernelDiag D a) := Real.log_le_log (by positivity) h1
      rw [Real.log_pow, Real.log_mul hposw.ne' hposa.ne', ← hLa] at h2
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hC.le,
        Real.log_div hgpos.ne' hC.ne']
      push_cast at h2
      linarith
  have hint1 : IntervalIntegrable (fun θ : ℝ =>
      Real.log ‖rep (kv (volume : Measure (Cn n)) D a) (a + circleMap 0 1 θ • b) / (C : ℂ)‖) volume 0 (2 * Real.pi) := by
    have h := (hha.mono (sphere_subset_closedBall)).meromorphicOn.circleIntegrable_log_norm
    exact h
  have hint2 := intervalIntegrable_comp_circleDiscMap hcont hab
  have hmono : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      2 * Real.log ‖rep (kv (volume : Measure (Cn n)) D a) (a + circleMap 0 1 θ • b) / (C : ℂ)‖) ≤
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        (Real.log (bergmanKernelDiag D (a + Complex.exp ((θ : ℂ) * Complex.I) • b)) - m) :=
    intervalIntegral.integral_mono_on (by positivity) (hint1.const_mul 2)
      (hint2.sub intervalIntegrable_const) fun θ _ => hpt θ
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hint2
    intervalIntegrable_const, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
  rw [hlhs] at hJ'
  have hp : 0 < (2 * Real.pi)⁻¹ := by positivity
  have hp1 : (2 * Real.pi)⁻¹ * (2 * Real.pi) = 1 := inv_mul_cancel₀ (by positivity)
  have h3 := mul_le_mul_of_nonneg_left hmono hp.le
  rw [mul_sub, ← mul_assoc _ (2 * Real.pi) m, hp1, one_mul] at h3
  show Real.log (bergmanKernelDiag D a) ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
    Real.log (bergmanKernelDiag D (a + Complex.exp ((θ : ℂ) * Complex.I) • b))
  rw [← hLa]
  linarith

end CConvexGromov.Paper

