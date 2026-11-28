import CConvexGromov.Standard.KohnNirenberg.K1Defs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Tangential Sobolev norm and the anisotropic inequality, node 18.27.14
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory FourierTransform
open scoped ENNReal

section K14Helpers

variable {n : ℕ}

/-- Pythagoras: `‖ξ‖² = ‖ξ'‖² + ⟨ξ, e⟩²` for a real unit vector `e`. -/
lemma k14_norm_sq_eq {e : Cn n} (he : ‖e‖ = 1) (ξ : Cn n) :
    ‖ξ‖ ^ 2 = ‖tanPart e ξ‖ ^ 2 + inner ℝ ξ e ^ 2 := by
  unfold tanPart
  rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, he, Real.norm_eq_abs, mul_one, sq_abs]
  ring

lemma k14_norm_tanPart_le {e : Cn n} (he : ‖e‖ = 1) (ξ : Cn n) :
    ‖tanPart e ξ‖ ≤ ‖ξ‖ := by
  have h := k14_norm_sq_eq he ξ
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
    (by nlinarith [sq_nonneg (inner ℝ ξ e)])

lemma k14_one_le_base (e ξ : Cn n) : (1 : ℝ) ≤ 1 + ‖tanPart e ξ‖ ^ 2 := by
  nlinarith [sq_nonneg ‖tanPart e ξ‖]

lemma k14_continuous_tanWeight (e : Cn n) (s : ℝ) : Continuous (tanWeight e s) := by
  unfold tanWeight
  have hc : Continuous fun ξ : Cn n => 1 + ‖tanPart e ξ‖ ^ 2 :=
    continuous_const.add ((continuous_tanPart e).norm.pow 2)
  exact hc.rpow_const fun ξ => Or.inl (ne_of_gt (by linarith [k14_one_le_base e ξ]))

lemma k14_tanWeight_mono (e : Cn n) {s₁ s₂ : ℝ} (hs : s₁ ≤ s₂) (ξ : Cn n) :
    tanWeight e s₁ ξ ≤ tanWeight e s₂ ξ :=
  Real.rpow_le_rpow_of_exponent_le (k14_one_le_base e ξ) hs

lemma k14_tanWeight_zero (e ξ : Cn n) : tanWeight e 0 ξ = 1 := by
  simp [tanWeight]

lemma k14_one_le_tanWeight (e : Cn n) {s : ℝ} (hs : 0 ≤ s) (ξ : Cn n) :
    1 ≤ tanWeight e s ξ :=
  Real.one_le_rpow (k14_one_le_base e ξ) hs

lemma k14_tanWeight_le_sobolevWeight {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs : 0 ≤ s)
    (ξ : Cn n) : tanWeight e s ξ ≤ sobolevWeight s 0 ξ := by
  rw [sobolevWeight_zero_right]
  unfold tanWeight
  have h := k14_norm_tanPart_le he ξ
  exact Real.rpow_le_rpow (by positivity)
    (by nlinarith [norm_nonneg (tanPart e ξ)]) hs

/-- `B^s ≤ A^s + B A^{s-1}` for `A ≥ 1`, `B ≥ 0`, `s ≤ 1` (also `s = 0`). -/
lemma k14_rpow_le (A B s : ℝ) (hA : 1 ≤ A) (hB : 0 ≤ B) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    B ^ s ≤ A ^ s + B * A ^ (s - 1) := by
  have hA0 : 0 < A := by linarith
  have hBA1 : 0 ≤ B * A ^ (s - 1) := mul_nonneg hB (Real.rpow_nonneg hA0.le _)
  rcases le_or_gt B A with hBA | hBA
  · have := Real.rpow_le_rpow hB hBA hs0
    linarith
  · have hB0 : 0 < B := hA0.trans hBA
    have h1 : B ^ s = B * B ^ (s - 1) := by
      rw [Real.rpow_sub_one hB0.ne', mul_div_cancel₀ _ hB0.ne']
    have h2 : B ^ (s - 1) ≤ A ^ (s - 1) := Real.rpow_le_rpow_of_nonpos hA0 hBA.le (by linarith)
    have h3 : B * B ^ (s - 1) ≤ B * A ^ (s - 1) := mul_le_mul_of_nonneg_left h2 hB
    have := Real.rpow_nonneg hA0.le s
    linarith

/-- The pointwise anisotropic inequality
`(1 + ‖ξ‖²)^s ≤ 2 (1 + ‖ξ'‖²)^s + 2 ⟨ξ, e⟩² (1 + ‖ξ'‖²)^{s-1}` for `0 ≤ s ≤ 1`. -/
lemma k14_sobolevWeight_le {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (ξ : Cn n) :
    sobolevWeight s 0 ξ ≤ 2 * tanWeight e s ξ + 2 * (inner ℝ ξ e ^ 2 * tanWeight e (s - 1) ξ) := by
  rw [sobolevWeight_zero_right]
  unfold tanWeight
  set A : ℝ := 1 + ‖tanPart e ξ‖ ^ 2 with hAdef
  set B : ℝ := inner ℝ ξ e ^ 2 with hBdef
  have hA : 1 ≤ A := k14_one_le_base e ξ
  have hB : 0 ≤ B := sq_nonneg _
  have hAB : 1 + ‖ξ‖ ^ 2 = A + B := by rw [k14_norm_sq_eq he ξ, hAdef, hBdef]; ring
  rw [hAB]
  have h1 : (A + B) ^ s ≤ A ^ s + B ^ s :=
    Real.rpow_add_le_add_rpow (by linarith) hB hs0 hs1
  have h2 := k14_rpow_le A B s hA hB hs0 hs1
  have h3 : 0 ≤ A ^ s := Real.rpow_nonneg (by linarith) s
  have h4 : 0 ≤ B * A ^ (s - 1) := mul_nonneg hB (Real.rpow_nonneg (by linarith) _)
  linarith

/-- Plancherel: `∫ |ŵ|² = ‖w‖²`. -/
lemma k14_plancherel (w : L2Fn n) :
    ∫⁻ ξ, ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
  rw [L2Fn.lintegral_enorm_sq (𝓕 w : L2Fn n), MeasureTheory.Lp.norm_fourier_eq]

end K14Helpers

/-- `[lem:K-tan-norm]` For a real unit vector `e` and `|||w|||_s² = ∫ (1+|ξ'|²)^s |ŵ|²`
(`tanNormSq e s w`):
(a) `|||w|||_s² ≤ ‖w‖²_{H^s}` for `s ≥ 0`;
(b) `‖w‖² ≤ |||w|||_s²` for `s ≥ 0`, `|||w|||_0² = ‖w‖²`, and `|||w|||_s` is monotone in `s`;
(c) for `0 ≤ s ≤ 1`: `‖w‖²_{H^s} ≤ 2 |||w|||_s² + 2 ∫ ⟨ξ, e⟩² (1+|ξ'|²)^{s-1} |ŵ|²`. -/
theorem lem_18_27_14 {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) :
    (∀ s : ℝ, 0 ≤ s → ∀ w : L2Fn n, tanNormSq e s w ≤ sobolevNormSqFn s 0 w) ∧
    (∀ s : ℝ, 0 ≤ s → ∀ w : L2Fn n, ENNReal.ofReal (‖w‖ ^ 2) ≤ tanNormSq e s w) ∧
    (∀ w : L2Fn n, tanNormSq e 0 w = ENNReal.ofReal (‖w‖ ^ 2)) ∧
    (∀ s₁ s₂ : ℝ, s₁ ≤ s₂ → ∀ w : L2Fn n, tanNormSq e s₁ w ≤ tanNormSq e s₂ w) ∧
    (∀ s : ℝ, 0 ≤ s → s ≤ 1 → ∀ w : L2Fn n,
      sobolevNormSqFn s 0 w ≤ 2 * tanNormSq e s w +
        2 * ∫⁻ ξ, ENNReal.ofReal (inner ℝ ξ e ^ 2 * tanWeight e (s - 1) ξ) *
          ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro s hs w
    unfold tanNormSq sobolevNormSqFn
    refine lintegral_mono fun ξ => ?_
    gcongr
    exact k14_tanWeight_le_sobolevWeight he hs ξ
  · intro s hs w
    rw [← k14_plancherel w]
    unfold tanNormSq
    refine lintegral_mono fun ξ => ?_
    calc ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
        = ENNReal.ofReal 1 * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by simp
      _ ≤ _ := by
        gcongr
        exact k14_one_le_tanWeight e hs ξ
  · intro w
    unfold tanNormSq
    simp_rw [k14_tanWeight_zero, ENNReal.ofReal_one, one_mul]
    exact k14_plancherel w
  · intro s₁ s₂ hs w
    unfold tanNormSq
    refine lintegral_mono fun ξ => ?_
    gcongr
    exact k14_tanWeight_mono e hs ξ
  · intro s hs0 hs1 w
    set F : Cn n → ℝ≥0∞ := fun ξ => ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 with hF
    have hFm : AEMeasurable F volume :=
      (Lp.aestronglyMeasurable (𝓕 w : L2Fn n)).enorm.pow_const 2
    have hTm : AEMeasurable (fun ξ => 2 * (ENNReal.ofReal (tanWeight e s ξ) * F ξ)) volume :=
      ((ENNReal.measurable_ofReal.comp
        (k14_continuous_tanWeight e s).measurable).aemeasurable.mul hFm).const_mul 2
    unfold tanNormSq sobolevNormSqFn
    rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top,
      ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left' hTm]
    refine lintegral_mono fun ξ => ?_
    have hT0 : 0 ≤ tanWeight e s ξ := (zero_le_one.trans (k14_one_le_tanWeight e hs0 ξ))
    have hT1 : 0 ≤ inner ℝ ξ e ^ 2 * tanWeight e (s - 1) ξ :=
      mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by linarith [k14_one_le_base e ξ]) _)
    calc ENNReal.ofReal (sobolevWeight s 0 ξ) * F ξ
        ≤ ENNReal.ofReal (2 * tanWeight e s ξ +
            2 * (inner ℝ ξ e ^ 2 * tanWeight e (s - 1) ξ)) * F ξ := by
          gcongr
          exact k14_sobolevWeight_le he hs0 hs1 ξ
      _ = 2 * (ENNReal.ofReal (tanWeight e s ξ) * F ξ) +
            2 * (ENNReal.ofReal (inner ℝ ξ e ^ 2 * tanWeight e (s - 1) ξ) * F ξ) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
            ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
          ring

end CConvexGromov.Paper
