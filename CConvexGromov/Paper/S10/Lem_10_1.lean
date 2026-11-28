import CConvexGromov.Foundations.Sobolev
import CConvexGromov.Foundations.API.Sobolev

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 10.1: A logarithmic Gagliardo kernel (`[lem:gagliardo-log]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped ENNReal

section Helpers

open MeasureTheory FourierTransform
open scoped Real InnerProductSpace

/-! ### 1. Fourier–Plancherel multiplier representation of `logGagliardoSeminormSqFn` -/

private noncomputable def fourierPhase {n : ℕ} (y ξ : Cn n) : ℂ :=
  (Real.fourierChar (@inner ℝ (Cn n) _ y ξ) : ℂ)

private lemma continuous_fourierPhase_uncurry {n : ℕ} :
    Continuous (fun p : Cn n × Cn n => fourierPhase p.1 p.2) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp
      (Complex.continuous_re.comp (continuous_fst.inner continuous_snd)))

private lemma continuous_fourierPhase_swap {n : ℕ} :
    Continuous (fun p : Cn n × Cn n => fourierPhase p.2 p.1) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp
      (Complex.continuous_re.comp (continuous_snd.inner continuous_fst)))

private lemma continuous_fourierPhase {n : ℕ} (y : Cn n) :
    Continuous (fourierPhase y) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp
      (Complex.continuous_re.comp (continuous_const.inner continuous_id)))

private lemma continuous_fourierPhase_left {n : ℕ} (ξ : Cn n) :
    Continuous (fun y : Cn n => fourierPhase y ξ) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp
      (Complex.continuous_re.comp (continuous_id.inner continuous_const)))

private lemma norm_fourierPhase {n : ℕ} (y ξ : Cn n) :
    ‖fourierPhase y ξ‖ = 1 :=
  Circle.norm_coe _

private noncomputable def translateL2 {n : ℕ} (y : Cn n) : L2Fn n →ₗᵢ[ℂ] L2Fn n :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Cn n => x + y) (measurePreserving_add_right volume y)

private lemma coeFn_translateL2 {n : ℕ} (y : Cn n) (f : L2Fn n) :
    ((translateL2 y f : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun x : Cn n => ((f : L2Fn n) : Cn n → ℂ) (x + y) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume y)

private lemma memLp_fourierPhase_mul {n : ℕ} (y : Cn n) (g : L2Fn n) :
    MemLp (fun ξ : Cn n => fourierPhase y ξ * ((g : L2Fn n) : Cn n → ℂ) ξ) 2 volume := by
  have hbound : ∀ ξ : Cn n,
      ‖fourierPhase y ξ * ((g : L2Fn n) : Cn n → ℂ) ξ‖ ≤
        1 * ‖((g : L2Fn n) : Cn n → ℂ) ξ‖ := fun ξ => by
    rw [norm_mul, norm_fourierPhase]
  exact (Lp.memLp g).of_le_mul
    ((continuous_fourierPhase y).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Filter.Eventually.of_forall hbound)

private noncomputable def phaseMulL2 {n : ℕ} (y : Cn n) : L2Fn n →ₗᵢ[ℂ] L2Fn n where
  toFun g := (memLp_fourierPhase_mul y g).toLp _
  map_add' g₁ g₂ := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_fourierPhase_mul y (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_fourierPhase_mul y g₁).toLp _) ((memLp_fourierPhase_mul y g₂).toLp _),
      (memLp_fourierPhase_mul y g₁).coeFn_toLp,
      (memLp_fourierPhase_mul y g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂] with ξ h12 hadd hg1 hg2 hg12
    rw [h12, hadd, Pi.add_apply, hg1, hg2, hg12, Pi.add_apply, mul_add]
  map_smul' c g := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_fourierPhase_mul y (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_fourierPhase_mul y g).toLp _),
      (memLp_fourierPhase_mul y g).coeFn_toLp,
      Lp.coeFn_smul c g] with ξ hcg hsmul hg hcg0
    simp only [RingHom.id_apply]
    rw [hcg, hsmul, Pi.smul_apply, hg, hcg0, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' g := by
    have hsq : ‖((memLp_fourierPhase_mul y g).toLp _ : L2Fn n)‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [← ENNReal.toReal_ofReal (sq_nonneg ‖((memLp_fourierPhase_mul y g).toLp _ : L2Fn n)‖),
        ← ENNReal.toReal_ofReal (sq_nonneg ‖g‖),
        ← L2Fn.lintegral_enorm_sq, ← L2Fn.lintegral_enorm_sq]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [(memLp_fourierPhase_mul y g).coeFn_toLp] with ξ hξ
      have hn : ‖fourierPhase y ξ‖ₑ = 1 := by
        rw [← ofReal_norm, norm_fourierPhase, ENNReal.ofReal_one]
      rw [hξ, enorm_mul, hn, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma coeFn_phaseMulL2 {n : ℕ} (y : Cn n) (g : L2Fn n) :
    ((phaseMulL2 y g : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun ξ : Cn n => fourierPhase y ξ * ((g : L2Fn n) : Cn n → ℂ) ξ :=
  (memLp_fourierPhase_mul y g).coeFn_toLp

private lemma fourier_translateL2 {n : ℕ} (y : Cn n) (f : L2Fn n) :
    (FourierTransform.fourier (translateL2 y f) : L2Fn n) =
      phaseMulL2 y (FourierTransform.fourier f : L2Fn n) := by
  let p : L2Fn n → Prop := fun g =>
    (FourierTransform.fourier (translateL2 y g) : L2Fn n) =
      phaseMulL2 y (FourierTransform.fourier g : L2Fn n)
  refine DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := Cn n) (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top)
    f ?_ ?_
  · refine isClosed_eq ?_ ?_
    · exact (Lp.fourierTransformₗᵢ (Cn n) ℂ).continuous.comp (translateL2 y).continuous
    · exact (phaseMulL2 y).continuous.comp (Lp.fourierTransformₗᵢ (Cn n) ℂ).continuous
  · intro φ
    dsimp only [p, SchwartzMap.toLpCLM_apply]
    let φ_y : SchwartzMap (Cn n) ℂ := φ.compSubConstCLM ℝ (-y)
    have h_trans : translateL2 y (φ.toLp 2 volume) = φ_y.toLp 2 volume := by
      rw [Lp.ext_iff]
      have h_shift : (fun x : Cn n => ((φ.toLp 2 volume : L2Fn n) : Cn n → ℂ) (x + y)) =ᵐ[volume]
          (fun x : Cn n => φ (x + y)) :=
        (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp
          (φ.coeFn_toLp 2 volume)
      filter_upwards [coeFn_translateL2 y (φ.toLp 2 volume), h_shift,
        φ_y.coeFn_toLp 2 volume] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      simp [φ_y, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
    rw [h_trans, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, Lp.ext_iff]
    filter_upwards [(FourierTransform.fourier φ_y).coeFn_toLp 2 volume,
      coeFn_phaseMulL2 y ((FourierTransform.fourier φ).toLp 2 volume),
      (FourierTransform.fourier φ).coeFn_toLp 2 volume] with ξ hξ1 hξ2 hξ3
    rw [hξ1, hξ2, hξ3]
    have h_comp : (φ_y : Cn n → ℂ) = (φ : Cn n → ℂ) ∘ fun x : Cn n => x + y := by
      funext x
      simp [φ_y, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
    have h_four := congr_fun (VectorFourier.fourierIntegral_comp_add_right
      Real.fourierChar volume (innerₗ (Cn n)) (φ : Cn n → ℂ) y) ξ
    change (FourierTransform.fourier (φ_y : Cn n → ℂ)) ξ =
      fourierPhase y ξ * (FourierTransform.fourier (φ : Cn n → ℂ)) ξ
    rw [h_comp]
    simpa [Real.fourier_eq, VectorFourier.fourierIntegral, fourierPhase, Circle.smul_def]
      using h_four

private lemma lintegral_enorm_sub_translate_sq {n : ℕ} (y : Cn n) (f : L2Fn n) :
    (∫⁻ x : Cn n,
      ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
    ∫⁻ ξ : Cn n,
      ‖fourierPhase y ξ - 1‖ₑ ^ 2 *
        ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
  have h_lhs : (∫⁻ x : Cn n,
        ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
      ∫⁻ x : Cn n, ‖((translateL2 y f - f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_translateL2 y f, Lp.coeFn_sub (translateL2 y f) f] with x hx1 hx2
    rw [hx2, Pi.sub_apply, hx1]
  have h_planch : ‖translateL2 y f - f‖ =
      ‖(FourierTransform.fourier (translateL2 y f) : L2Fn n) -
        (FourierTransform.fourier f : L2Fn n)‖ := by
    rw [← MeasureTheory.Lp.norm_fourier_eq (translateL2 y f - f),
      sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      ← sub_eq_add_neg]
  rw [h_lhs, L2Fn.lintegral_enorm_sq, h_planch, ← L2Fn.lintegral_enorm_sq, fourier_translateL2]
  refine lintegral_congr_ae ?_
  filter_upwards [
      Lp.coeFn_sub (phaseMulL2 y (FourierTransform.fourier f)) (FourierTransform.fourier f),
      coeFn_phaseMulL2 y (FourierTransform.fourier f)] with ξ hsub hmul
  rw [hsub, Pi.sub_apply, hmul]
  have h_alg : fourierPhase y ξ * ((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ -
      ((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ =
      (fourierPhase y ξ - 1) * ((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ := by ring
  rw [h_alg, enorm_mul, mul_pow]

private noncomputable def logGagliardoMultiplier (n : ℕ) (s b : ℝ) (ξ : Cn n) : ℝ≥0∞ :=
  ∫⁻ y : Cn n, ‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y)

private lemma measurable_logGagliardoMultiplier (n : ℕ) (s b : ℝ) :
    Measurable (logGagliardoMultiplier n s b) := by
  have h_joint : Measurable (Function.uncurry fun ξ y : Cn n =>
      ‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y)) :=
    (((continuous_fourierPhase_swap.sub continuous_const).measurable.enorm.pow_const 2).mul
      ((measurable_logGagliardoKernel n s b).ennreal_ofReal.comp measurable_snd))
  exact h_joint.lintegral_prod_right'

private lemma logGagliardoSeminormSqFn_eq_multiplier {n : ℕ} (s b : ℝ) (f : L2Fn n) :
    logGagliardoSeminormSqFn s b f =
      ∫⁻ ξ : Cn n,
        logGagliardoMultiplier n s b ξ *
          ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
  unfold logGagliardoSeminormSqFn
  let F : Cn n → ℝ≥0∞ := fun ξ => ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
  have hF_meas : AEMeasurable F volume :=
    (Lp.aestronglyMeasurable (FourierTransform.fourier f : L2Fn n)).enorm.pow_const 2
  have h_step1 : ∀ y : Cn n,
      (∫⁻ x : Cn n,
        ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (logGagliardoKernel n s b y)) =
      ∫⁻ ξ : Cn n,
        (‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y)) * F ξ := by
    intro y
    have h_fx_meas : AEMeasurable (fun x : Cn n =>
        ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) volume := by
      have hf_shift : AEStronglyMeasurable
          (fun x : Cn n => ((f : L2Fn n) : Cn n → ℂ) (x + y)) volume :=
        (Lp.aestronglyMeasurable f).comp_quasiMeasurePreserving
          (measurePreserving_add_right volume y).quasiMeasurePreserving
      exact (hf_shift.sub (Lp.aestronglyMeasurable f)).enorm.pow_const 2
    have h_fxi_meas : AEMeasurable (fun ξ : Cn n => ‖fourierPhase y ξ - 1‖ₑ ^ 2 * F ξ) volume :=
      (((continuous_fourierPhase y).sub continuous_const).measurable.enorm.pow_const 2).aemeasurable.mul
        hF_meas
    rw [lintegral_mul_const'' _ h_fx_meas, lintegral_enorm_sub_translate_sq y f,
      ← lintegral_mul_const'' _ h_fxi_meas]
    refine lintegral_congr fun ξ => ?_
    ring
  simp_rw [h_step1]
  have h_joint_meas : AEMeasurable (Function.uncurry fun y ξ : Cn n =>
      (‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y)) * F ξ)
      (volume.prod volume) := by
    have h1 : Measurable (fun p : Cn n × Cn n =>
        ‖fourierPhase p.1 p.2 - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b p.1)) :=
      (((continuous_fourierPhase_uncurry.sub continuous_const).measurable.enorm.pow_const 2).mul
        ((measurable_logGagliardoKernel n s b).ennreal_ofReal.comp measurable_fst))
    exact h1.aemeasurable.mul hF_meas.comp_snd
  rw [lintegral_lintegral_swap h_joint_meas]
  refine lintegral_congr fun ξ => ?_
  have h_y_meas : Measurable (fun y : Cn n =>
      ‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y)) :=
    (((continuous_fourierPhase_left ξ).sub continuous_const).measurable.enorm.pow_const 2).mul
      (measurable_logGagliardoKernel n s b).ennreal_ofReal
  rw [lintegral_mul_const (F ξ) h_y_meas]
  rfl

private lemma norm_sq_add_logGagliardoSeminormSqFn_eq {n : ℕ} (s b : ℝ) (f : L2Fn n) :
    ENNReal.ofReal (‖f‖ ^ 2) + logGagliardoSeminormSqFn s b f =
      ∫⁻ ξ : Cn n,
        (1 + logGagliardoMultiplier n s b ξ) *
          ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
  let F : Cn n → ℝ≥0∞ := fun ξ => ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
  have hF_meas : AEMeasurable F volume :=
    (Lp.aestronglyMeasurable (FourierTransform.fourier f : L2Fn n)).enorm.pow_const 2
  have hnorm : ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ ξ : Cn n, F ξ := by
    rw [← MeasureTheory.Lp.norm_fourier_eq f, ← L2Fn.lintegral_enorm_sq]
  rw [hnorm, logGagliardoSeminormSqFn_eq_multiplier s b f, ← lintegral_add_left' hF_meas]
  refine lintegral_congr fun ξ => ?_
  change F ξ + logGagliardoMultiplier n s b ξ * F ξ = (1 + logGagliardoMultiplier n s b ξ) * F ξ
  rw [right_distrib, one_mul]

/-! ### 2. Phase inequalities, Haar ball volume, and geometric series helper -/

private lemma norm_fourierPhase_sub_one_sq {n : ℕ} (y ξ : Cn n) :
    ‖fourierPhase y ξ - 1‖ ^ 2 = 4 * Real.sin (Real.pi * @inner ℝ (Cn n) _ y ξ) ^ 2 := by
  have h1 : fourierPhase y ξ =
      Complex.exp (Complex.I * ((2 * Real.pi * @inner ℝ (Cn n) _ y ξ : ℝ) : ℂ)) := by
    simp only [fourierPhase, Real.fourierChar_apply, mul_comm Complex.I]
  have h2 : (2 * Real.pi * @inner ℝ (Cn n) _ y ξ) / 2 = Real.pi * @inner ℝ (Cn n) _ y ξ := by
    ring
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, h2, Real.norm_eq_abs, sq_abs]
  ring

private lemma enorm_fourierPhase_sub_one_sq_eq_ofReal {n : ℕ} (y ξ : Cn n) :
    ‖fourierPhase y ξ - 1‖ₑ ^ 2 = ENNReal.ofReal (‖fourierPhase y ξ - 1‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma norm_fourierPhase_sub_one_sq_le_four {n : ℕ} (y ξ : Cn n) :
    ‖fourierPhase y ξ - 1‖ ^ 2 ≤ 4 := by
  rw [norm_fourierPhase_sub_one_sq]
  have hsc := Real.sin_sq_add_cos_sq (Real.pi * @inner ℝ (Cn n) _ y ξ)
  have hc0 := sq_nonneg (Real.cos (Real.pi * @inner ℝ (Cn n) _ y ξ))
  nlinarith

private lemma norm_fourierPhase_sub_one_sq_le_quad {n : ℕ} (y ξ : Cn n) :
    ‖fourierPhase y ξ - 1‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ‖y‖ ^ 2 := by
  rw [norm_fourierPhase_sub_one_sq]
  set t : ℝ := @inner ℝ (Cn n) _ y ξ
  have h1 : |Real.sin (Real.pi * t)| ≤ Real.pi * (‖y‖ * ‖ξ‖) := by
    calc |Real.sin (Real.pi * t)|
        ≤ |Real.pi * t| := Real.abs_sin_le_abs
      _ = Real.pi * |t| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      _ ≤ Real.pi * (‖y‖ * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm y ξ) Real.pi_pos.le
  have hsq : Real.sin (Real.pi * t) ^ 2 ≤ (Real.pi * (‖y‖ * ‖ξ‖)) ^ 2 := by
    rw [← sq_abs (Real.sin (Real.pi * t))]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith

private lemma two_le_norm_fourierPhase_sub_one_sq {n : ℕ} {y ξ : Cn n}
    (hlo : 1 / 4 ≤ @inner ℝ (Cn n) _ y ξ) (hhi : @inner ℝ (Cn n) _ y ξ ≤ 3 / 4) :
    2 ≤ ‖fourierPhase y ξ - 1‖ ^ 2 := by
  rw [norm_fourierPhase_sub_one_sq]
  set x : ℝ := Real.pi * @inner ℝ (Cn n) _ y ξ
  have h_double : 4 * Real.sin x ^ 2 = 2 * (1 - Real.cos (2 * x)) := by
    have hcos : Real.cos (2 * x) = Real.cos x * Real.cos x - Real.sin x * Real.sin x := by
      rw [two_mul, Real.cos_add]
    have hpyth := Real.sin_sq_add_cos_sq x
    nlinarith
  have h_cos_nonpos : Real.cos (2 * x) ≤ 0 := by
    have hx_lo : Real.pi * (1 / 4) ≤ x :=
      mul_le_mul_of_nonneg_left hlo Real.pi_pos.le
    have hx_hi : x ≤ Real.pi * (3 / 4) :=
      mul_le_mul_of_nonneg_left hhi Real.pi_pos.le
    have h_nonneg : 0 ≤ Real.cos (2 * x - Real.pi) :=
      Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith)
    have h_eq2 : Real.cos (2 * x) = -Real.cos (2 * x - Real.pi) := by
      have h_eq : 2 * x = (2 * x - Real.pi) + Real.pi := by ring
      conv_lhs => rw [h_eq, Real.cos_add_pi]
    linarith
  linarith

private noncomputable def unitBallVol (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Cn n) 1)).toReal

private lemma unitBallVol_pos (n : ℕ) : 0 < unitBallVol n :=
  ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Cn n) zero_lt_one).ne'
    measure_ball_lt_top.ne

private lemma volume_ball_eq {n : ℕ} (x : Cn n) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ (2 * n) * unitBallVol n) := by
  rw [volume.addHaar_ball_of_pos x hr, finrank_real_cn,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Cn n)) (r := 1)).ne,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  rfl

private lemma tsum_ofReal_mul_geom {A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' m : ℕ, ENNReal.ofReal (A * q ^ m)) = ENNReal.ofReal (A * (1 - q)⁻¹) := by
  have h1 : ∀ m : ℕ, ENNReal.ofReal (A * q ^ m) = ENNReal.ofReal A * (ENNReal.ofReal q) ^ m :=
    fun m => by rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_pow hq0]
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 hq0, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq1),
    ← ENNReal.ofReal_mul hA]

/-! ### 3. Pointwise lower bound on `1 + logGagliardoMultiplier` (`lem_10_1_1`) -/

private lemma exists_sobolevWeight_le_one_add_multiplier {n : ℕ} (hn : 1 ≤ n)
    (s b : ℝ) (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ ξ : Cn n,
      ENNReal.ofReal (sobolevWeight s b ξ) ≤
        ENNReal.ofReal C₁ * (1 + logGagliardoMultiplier n s b ξ) := by
  have h_dim_pos : (0 : ℝ) < 2 * (n : ℝ) + 2 * s := by
    have hn_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
    linarith [hs.1]
  let L₀ : ℝ := 1 + Real.log (4 * Real.exp 1)
  have h4e_gt_one : (1 : ℝ) < 4 * Real.exp 1 := by
    have he1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    linarith
  have hL₀_pos : 0 < L₀ := by
    dsimp [L₀]
    linarith [Real.log_pos h4e_gt_one]
  let c_lo : ℝ := 2 * (4⁻¹ : ℝ) ^ (2 * n) * L₀ ^ (-2 * b) * unitBallVol n
  have hc_lo_pos : 0 < c_lo := by
    dsimp [c_lo]
    exact mul_pos (mul_pos (mul_pos zero_lt_two (by positivity))
      (Real.rpow_pos_of_pos hL₀_pos _)) (unitBallVol_pos n)
  let C₁ : ℝ := max ((5 : ℝ) ^ s) ((2 : ℝ) ^ s / c_lo)
  have hC₁_pos : 0 < C₁ :=
    lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) s) (le_max_left _ _)
  refine ⟨C₁, hC₁_pos, fun ξ => ?_⟩
  set R : ℝ := ‖ξ‖
  by_cases hR : R < 2
  · have hR0 : 0 ≤ R := norm_nonneg ξ
    have h1R2 : 1 + R ^ 2 ≤ 5 := by nlinarith
    have hnum : (1 + R ^ 2) ^ s ≤ (5 : ℝ) ^ s :=
      Real.rpow_le_rpow (by positivity) h1R2 hs.1.le
    have hden : (1 : ℝ) ≤ Real.log (Real.exp 1 + R) ^ (2 * b) :=
      Real.one_le_rpow (one_le_log_exp_one_add_norm ξ) (by positivity)
    have hw_le : sobolevWeight s b ξ ≤ C₁ := by
      calc sobolevWeight s b ξ
          = (1 + R ^ 2) ^ s / Real.log (Real.exp 1 + R) ^ (2 * b) := rfl
        _ ≤ (1 + R ^ 2) ^ s := div_le_self (by positivity) hden
        _ ≤ (5 : ℝ) ^ s := hnum
        _ ≤ C₁ := le_max_left _ _
    calc ENNReal.ofReal (sobolevWeight s b ξ)
        ≤ ENNReal.ofReal C₁ * 1 := by
          rw [mul_one]
          exact ENNReal.ofReal_le_ofReal hw_le
      _ ≤ ENNReal.ofReal C₁ * (1 + logGagliardoMultiplier n s b ξ) := by
          gcongr
          exact le_self_add
  · push Not at hR
    have hR_pos : 0 < R := by linarith
    let y₀ : Cn n := ((1 / (2 * R ^ 2)) : ℝ) • ξ
    let ρ : ℝ := 1 / (4 * R)
    have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
    have hy₀_norm : ‖y₀‖ = 1 / (2 * R) := by
      dsimp [y₀, R]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      field_simp [hR_pos.ne']
    have hy₀_inner : @inner ℝ (Cn n) _ y₀ ξ = 1 / 2 := by
      change @inner ℝ (Cn n) _ (((1 / (2 * R ^ 2)) : ℝ) • ξ) ξ = 1 / 2
      rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
      change (1 / (2 * R ^ 2)) * R ^ 2 = 1 / 2
      field_simp [hR_pos.ne']
    have h_logR_pos : 0 < Real.log (Real.exp 1 + R) := log_exp_one_add_norm_pos ξ
    set W_hi : ℝ := R ^ (2 * s) / Real.log (Real.exp 1 + R) ^ (2 * b)
    have hW_hi_pos : 0 < W_hi :=
      div_pos (Real.rpow_pos_of_pos hR_pos _) (Real.rpow_pos_of_pos h_logR_pos _)
    have h_ball_pt : ∀ y ∈ Metric.ball y₀ ρ,
        ENNReal.ofReal (2 * R ^ (2 * (n : ℝ) + 2 * s) *
          (L₀ ^ (-2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b))) ≤
        ‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y) := by
      intro y hy
      rw [Metric.mem_ball, dist_eq_norm] at hy
      have h_rad2 : 1 / (2 * R) = 2 * ρ := by
        dsimp [ρ]
        field_simp [hR_pos.ne']
        ring
      have h_rad3 : 3 / (4 * R) = 3 * ρ := by
        dsimp [ρ]
        ring
      have hy_lo : 1 / (4 * R) < ‖y‖ := by
        have htri : ‖y₀‖ - ‖y - y₀‖ ≤ ‖y‖ := by
          have := norm_sub_norm_le y₀ (y₀ - y)
          rw [sub_sub_cancel, norm_sub_rev] at this
          linarith
        change ρ < ‖y‖
        linarith [hy₀_norm, h_rad2]
      have hy_hi : ‖y‖ < 3 / (4 * R) := by
        have htri : ‖y‖ ≤ ‖y₀‖ + ‖y - y₀‖ := by
          have := norm_add_le y₀ (y - y₀)
          rw [add_sub_cancel] at this
          exact this
        linarith [hy₀_norm, h_rad2, h_rad3]
      have hy_pos : 0 < ‖y‖ := lt_trans hρ_pos hy_lo
      have hy_le_inv : ‖y‖ ≤ R⁻¹ := by
        have h_inv4 : R⁻¹ = 4 * ρ := by
          dsimp [ρ]
          field_simp [hR_pos.ne']
        linarith [hy_hi, h_rad3, h_inv4, hρ_pos]
      have hy_lt_one : ‖y‖ < 1 := by
        have hR_inv : R⁻¹ ≤ 1 / 2 := by
          rw [← one_div]
          exact div_le_div_of_nonneg_left zero_le_one zero_lt_two hR
        linarith
      have h_inner_diff : |@inner ℝ (Cn n) _ y ξ - 1 / 2| < 1 / 4 := by
        have hsub : @inner ℝ (Cn n) _ y ξ - 1 / 2 = @inner ℝ (Cn n) _ (y - y₀) ξ := by
          rw [inner_sub_left, hy₀_inner]
        rw [hsub]
        calc |@inner ℝ (Cn n) _ (y - y₀) ξ|
            ≤ ‖y - y₀‖ * R := abs_real_inner_le_norm (y - y₀) ξ
          _ < ρ * R := mul_lt_mul_of_pos_right hy hR_pos
          _ = 1 / 4 := by dsimp [ρ]; field_simp [hR_pos.ne']
      have h_phase_lo : 2 ≤ ‖fourierPhase y ξ - 1‖ ^ 2 := by
        rw [abs_lt] at h_inner_diff
        exact two_le_norm_fourierPhase_sub_one_sq (by linarith) (by linarith)
      have h_pow_lo : R ^ (2 * (n : ℝ) + 2 * s) ≤ ‖y‖ ^ (-(2 * (n : ℝ) + 2 * s)) := by
        have h1 : ‖y‖ ^ (2 * (n : ℝ) + 2 * s) ≤ (R⁻¹) ^ (2 * (n : ℝ) + 2 * s) :=
          Real.rpow_le_rpow hy_pos.le hy_le_inv h_dim_pos.le
        have h2 : ((R⁻¹) ^ (2 * (n : ℝ) + 2 * s))⁻¹ = R ^ (2 * (n : ℝ) + 2 * s) := by
          rw [Real.inv_rpow hR_pos.le, inv_inv]
        rw [Real.rpow_neg hy_pos.le, ← h2]
        exact inv_anti₀ (Real.rpow_pos_of_pos hy_pos _) h1
      have h_ell_hi : ell ‖y‖ ≤ L₀ * Real.log (Real.exp 1 + R) := by
        have h_div : Real.exp 1 / ‖y‖ ≤ 4 * Real.exp 1 * (Real.exp 1 + R) := by
          have h1 : Real.exp 1 / ‖y‖ ≤ Real.exp 1 / (1 / (4 * R)) :=
            div_le_div_of_nonneg_left (Real.exp_pos 1).le hρ_pos hy_lo.le
          have h2 : Real.exp 1 / (1 / (4 * R)) = 4 * Real.exp 1 * R := by
            field_simp [hR_pos.ne']
          rw [h2] at h1
          exact h1.trans (by nlinarith [Real.exp_pos 1])
        have h_log1 := one_le_log_exp_one_add_norm ξ
        have h_log4e : 0 < Real.log (4 * Real.exp 1) := Real.log_pos h4e_gt_one
        unfold ell
        calc Real.log (Real.exp 1 / ‖y‖)
            ≤ Real.log (4 * Real.exp 1 * (Real.exp 1 + R)) :=
              Real.log_le_log (div_pos (Real.exp_pos 1) hy_pos) h_div
          _ = Real.log (4 * Real.exp 1) + Real.log (Real.exp 1 + R) :=
              Real.log_mul (by positivity) (exp_one_add_norm_pos ξ).ne'
          _ ≤ Real.log (4 * Real.exp 1) * Real.log (Real.exp 1 + R) +
                Real.log (Real.exp 1 + R) := by nlinarith
          _ = L₀ * Real.log (Real.exp 1 + R) := by dsimp [L₀]; ring
      have h_ell_pos : 0 < ell ‖y‖ :=
        zero_lt_one.trans (one_lt_ell_of_pos_of_lt_one hy_pos hy_lt_one)
      have h_log_lo : L₀ ^ (-2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b) ≤
          ell ‖y‖ ^ (-2 * b) := by
        have h1 : ell ‖y‖ ^ (2 * b) ≤
            (L₀ * Real.log (Real.exp 1 + R)) ^ (2 * b) :=
          Real.rpow_le_rpow h_ell_pos.le h_ell_hi (by positivity)
        rw [Real.mul_rpow hL₀_pos.le h_logR_pos.le] at h1
        have h2 : (L₀ ^ (2 * b) * Real.log (Real.exp 1 + R) ^ (2 * b))⁻¹ ≤
            (ell ‖y‖ ^ (2 * b))⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos h_ell_pos _) h1
        rw [neg_mul, Real.rpow_neg h_ell_pos.le, Real.rpow_neg hL₀_pos.le, div_eq_mul_inv,
          ← mul_inv]
        exact h2
      have h_ker_eq : logGagliardoKernel n s b y =
          ‖y‖ ^ (-(2 * (n : ℝ) + 2 * s)) * ell ‖y‖ ^ (-2 * b) := by
        unfold logGagliardoKernel
        simp [hy_pos, hy_lt_one]
      rw [enorm_fourierPhase_sub_one_sq_eq_ofReal, h_ker_eq,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_log_lo_nn : 0 ≤ L₀ ^ (-2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b) :=
        div_nonneg (Real.rpow_nonneg hL₀_pos.le _) (Real.rpow_nonneg h_logR_pos.le _)
      have h_prod : R ^ (2 * (n : ℝ) + 2 * s) *
          (L₀ ^ (-2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b)) ≤
          ‖y‖ ^ (-(2 * (n : ℝ) + 2 * s)) * ell ‖y‖ ^ (-2 * b) :=
        mul_le_mul h_pow_lo h_log_lo h_log_lo_nn (Real.rpow_pos_of_pos hy_pos _).le
      calc 2 * R ^ (2 * (n : ℝ) + 2 * s) *
              (L₀ ^ (-2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b))
          = 2 * (R ^ (2 * (n : ℝ) + 2 * s) *
              (L₀ ^ (-2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b))) := by ring
        _ ≤ ‖fourierPhase y ξ - 1‖ ^ 2 *
              (‖y‖ ^ (-(2 * (n : ℝ) + 2 * s)) * ell ‖y‖ ^ (-2 * b)) :=
            mul_le_mul h_phase_lo h_prod
              (mul_nonneg (Real.rpow_nonneg hR_pos.le _) h_log_lo_nn) (sq_nonneg _)
    have h_mult_lo : ENNReal.ofReal (c_lo * W_hi) ≤ logGagliardoMultiplier n s b ξ := by
      have h_int : ∫⁻ _ in Metric.ball y₀ ρ,
            ENNReal.ofReal (2 * R ^ (2 * (n : ℝ) + 2 * s) *
              (L₀ ^ (-2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b))) ≤
          logGagliardoMultiplier n s b ξ := by
        refine (setLIntegral_mono' measurableSet_ball h_ball_pt).trans ?_
        exact setLIntegral_le_lintegral (Metric.ball y₀ ρ) _
      have h_c_pt_nn : 0 ≤ 2 * R ^ (2 * (n : ℝ) + 2 * s) *
          (L₀ ^ (-2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b)) :=
        mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hR_pos.le _))
          (div_nonneg (Real.rpow_nonneg hL₀_pos.le _) (Real.rpow_nonneg h_logR_pos.le _))
      rw [setLIntegral_const, volume_ball_eq y₀ hρ_pos,
        ← ENNReal.ofReal_mul h_c_pt_nn] at h_int
      have h_alg : 2 * R ^ (2 * (n : ℝ) + 2 * s) *
          (L₀ ^ (-2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b)) *
          (ρ ^ (2 * n) * unitBallVol n) = c_lo * W_hi := by
        have hR_split : R ^ (2 * (n : ℝ) + 2 * s) = R ^ (2 * n) * R ^ (2 * s) := by
          have hcast : 2 * (n : ℝ) = ((2 * n : ℕ) : ℝ) := by push_cast; ring
          rw [hcast, Real.rpow_add hR_pos, Real.rpow_natCast]
        have hρ_pow : ρ ^ (2 * n) = (4⁻¹ : ℝ) ^ (2 * n) * (R ^ (2 * n))⁻¹ := by
          dsimp [ρ]
          rw [one_div, mul_inv, mul_pow, inv_pow R (2 * n)]
        have hR_pow_ne : R ^ (2 * n) ≠ 0 := pow_ne_zero _ hR_pos.ne'
        rw [hR_split, hρ_pow]
        dsimp [c_lo, W_hi]
        field_simp [hR_pow_ne]
      rwa [h_alg] at h_int
    have hw_le : sobolevWeight s b ξ ≤ C₁ * (c_lo * W_hi) := by
      have h1R2 : 1 + R ^ 2 ≤ 2 * R ^ 2 := by nlinarith
      have hnum : (1 + R ^ 2) ^ s ≤ (2 : ℝ) ^ s * R ^ (2 * s) := by
        calc (1 + R ^ 2) ^ s
            ≤ (2 * R ^ 2) ^ s := Real.rpow_le_rpow (by positivity) h1R2 hs.1.le
          _ = (2 : ℝ) ^ s * (R ^ 2) ^ s := Real.mul_rpow zero_le_two (sq_nonneg R)
          _ = (2 : ℝ) ^ s * R ^ (2 * s) := by
              rw [← Real.rpow_two, ← Real.rpow_mul hR_pos.le]
      have hc1_ge : (2 : ℝ) ^ s / c_lo ≤ C₁ := le_max_right _ _
      calc sobolevWeight s b ξ
          = (1 + R ^ 2) ^ s / Real.log (Real.exp 1 + R) ^ (2 * b) := rfl
        _ ≤ ((2 : ℝ) ^ s * R ^ (2 * s)) / Real.log (Real.exp 1 + R) ^ (2 * b) :=
            div_le_div_of_nonneg_right hnum (Real.rpow_nonneg h_logR_pos.le _)
        _ = ((2 : ℝ) ^ s / c_lo) * (c_lo * W_hi) := by
            dsimp [W_hi]
            field_simp [hc_lo_pos.ne']
        _ ≤ C₁ * (c_lo * W_hi) :=
            mul_le_mul_of_nonneg_right hc1_ge (mul_pos hc_lo_pos hW_hi_pos).le
    calc ENNReal.ofReal (sobolevWeight s b ξ)
        ≤ ENNReal.ofReal (C₁ * (c_lo * W_hi)) := ENNReal.ofReal_le_ofReal hw_le
      _ = ENNReal.ofReal C₁ * ENNReal.ofReal (c_lo * W_hi) := ENNReal.ofReal_mul hC₁_pos.le
      _ ≤ ENNReal.ofReal C₁ * logGagliardoMultiplier n s b ξ := by gcongr
      _ ≤ ENNReal.ofReal C₁ * (1 + logGagliardoMultiplier n s b ξ) := by
          gcongr
          exact le_add_self

/-! ### 4. Pointwise upper bound on `1 + logGagliardoMultiplier` (`lem_10_1_2`) -/

private def dyadicShell (n : ℕ) (k : ℕ) : Set (Cn n) :=
  {y : Cn n | (2⁻¹ : ℝ) ^ (k + 1) ≤ ‖y‖ ∧ ‖y‖ < (2⁻¹ : ℝ) ^ k}

private lemma measurableSet_dyadicShell (n : ℕ) (k : ℕ) :
    MeasurableSet (dyadicShell n k) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

private lemma mem_iUnion_dyadicShell {n : ℕ} {y : Cn n}
    (hy0 : 0 < ‖y‖) (hy1 : ‖y‖ < 1) :
    y ∈ ⋃ k : ℕ, dyadicShell n k := by
  classical
  have hex : ∃ k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) ≤ ‖y‖ := by
    refine ⟨⌈‖y‖⁻¹⌉₊, ?_⟩
    have h1 : ‖y‖⁻¹ < (((⌈‖y‖⁻¹⌉₊ + 1 : ℕ) : ℝ)) := by
      push_cast
      linarith [Nat.le_ceil ‖y‖⁻¹]
    have h2 : (((⌈‖y‖⁻¹⌉₊ + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (⌈‖y‖⁻¹⌉₊ + 1) := by
      have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (⌈‖y‖⁻¹⌉₊ + 1)
      linarith
    have h3 : ‖y‖⁻¹ ≤ (2 : ℝ) ^ (⌈‖y‖⁻¹⌉₊ + 1) := h1.le.trans h2
    rw [inv_pow]
    exact inv_le_of_inv_le₀ hy0 h3
  let k₀ : ℕ := Nat.find hex
  refine Set.mem_iUnion.mpr ⟨k₀, Nat.find_spec hex, ?_⟩
  cases h : k₀ with
  | zero => simpa using hy1
  | succ m =>
    change Nat.find hex = m + 1 at h
    have hm_lt : m < Nat.find hex := by omega
    exact lt_of_not_ge (Nat.find_min hex hm_lt)

private lemma shell_kernel_vol_bounds {n : ℕ} (s b : ℝ) (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b)
    (ξ : Cn n) (k : ℕ) :
    let C_ker : ℝ := (2 : ℝ) ^ (2 * (n : ℝ) + 2 * s) * unitBallVol n
    (∫⁻ y in dyadicShell n k,
      ‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y)) ≤
        ENNReal.ofReal (C_ker * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 *
          (2 : ℝ) ^ (-2 * (1 - s) * (k : ℝ)) * (1 + (k : ℝ) * Real.log 2) ^ (-2 * b)) ∧
    (∫⁻ y in dyadicShell n k,
      ‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y)) ≤
        ENNReal.ofReal (C_ker * 4 *
          (2 : ℝ) ^ (2 * s * (k : ℝ)) * (1 + (k : ℝ) * Real.log 2) ^ (-2 * b)) := by
  intro C_ker
  have hs_pos : 0 < s := hs.1
  set α : ℝ := 2 * (n : ℝ) + 2 * s
  have hα_pos : 0 < α := by dsimp [α]; positivity
  have h_logk_ge_one : 1 ≤ 1 + (k : ℝ) * Real.log 2 :=
    le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) (Real.log_nonneg one_le_two))
  have h_ker_on_shell : ∀ y ∈ dyadicShell n k,
      logGagliardoKernel n s b y ≤
        ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) * (1 + (k : ℝ) * Real.log 2) ^ (-2 * b) := by
    intro y hy
    rcases hy with ⟨hy_lo, hy_hi⟩
    have hk1_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
    have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le hk1_pos hy_lo
    have hk_le_one : (2⁻¹ : ℝ) ^ k ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
    have hy_lt_one : ‖y‖ < 1 := lt_of_lt_of_le hy_hi hk_le_one
    have h_ker_eq : logGagliardoKernel n s b y = ‖y‖ ^ (-α) * ell ‖y‖ ^ (-2 * b) := by
      unfold logGagliardoKernel
      simp [hy_pos, hy_lt_one, α]
    have h_pow : ‖y‖ ^ (-α) ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) := by
      have h1 : ((2⁻¹ : ℝ) ^ (k + 1)) ^ α ≤ ‖y‖ ^ α :=
        Real.rpow_le_rpow hk1_pos.le hy_lo hα_pos.le
      have h2 : (‖y‖ ^ α)⁻¹ ≤ (((2⁻¹ : ℝ) ^ (k + 1)) ^ α)⁻¹ :=
        inv_anti₀ (Real.rpow_pos_of_pos hk1_pos α) h1
      have h3 : (((2⁻¹ : ℝ) ^ (k + 1)) ^ α)⁻¹ = (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) := by
        rw [inv_pow, Real.inv_rpow (by positivity), inv_inv, ← Real.rpow_natCast,
          ← Real.rpow_mul zero_le_two]
      rw [Real.rpow_neg hy_pos.le, ← h3]
      exact h2
    have h_ell_ge : 1 + (k : ℝ) * Real.log 2 ≤ ell ‖y‖ := by
      have h_div : Real.exp 1 * (2 : ℝ) ^ k ≤ Real.exp 1 / ‖y‖ := by
        have h_eq : Real.exp 1 * (2 : ℝ) ^ k = Real.exp 1 / (2⁻¹ : ℝ) ^ k := by
          rw [inv_pow, div_inv_eq_mul]
        rw [h_eq]
        exact div_le_div_of_nonneg_left (Real.exp_pos 1).le hy_pos hy_hi.le
      unfold ell
      calc 1 + (k : ℝ) * Real.log 2
          = Real.log (Real.exp 1) + Real.log ((2 : ℝ) ^ k) := by
              rw [Real.log_exp, Real.log_pow]
        _ = Real.log (Real.exp 1 * (2 : ℝ) ^ k) :=
              (Real.log_mul (Real.exp_pos 1).ne' (by positivity)).symm
        _ ≤ Real.log (Real.exp 1 / ‖y‖) := Real.log_le_log (by positivity) h_div
    have h_ell_pos : 0 < ell ‖y‖ := lt_of_lt_of_le zero_lt_one (h_logk_ge_one.trans h_ell_ge)
    have h_ell_pow : ell ‖y‖ ^ (-2 * b) ≤ (1 + (k : ℝ) * Real.log 2) ^ (-2 * b) := by
      have h1 : (1 + (k : ℝ) * Real.log 2) ^ (2 * b) ≤ ell ‖y‖ ^ (2 * b) :=
        Real.rpow_le_rpow (zero_lt_one.trans_le h_logk_ge_one).le h_ell_ge (by positivity)
      rw [neg_mul, Real.rpow_neg h_ell_pos.le,
        Real.rpow_neg (zero_lt_one.trans_le h_logk_ge_one).le]
      exact inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le h_logk_ge_one) _) h1
    rw [h_ker_eq]
    exact mul_le_mul h_pow h_ell_pow (Real.rpow_nonneg h_ell_pos.le _) (by positivity)
  have h_vol : volume (dyadicShell n k) ≤
      ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (2 * n) * unitBallVol n) := by
    have hsub : dyadicShell n k ⊆ Metric.ball (0 : Cn n) ((2⁻¹ : ℝ) ^ k) := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right]
      exact hy.2
    exact (measure_mono hsub).trans (volume_ball_eq (0 : Cn n) (by positivity)).le
  have h_exp_cancel : ((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) * (((2⁻¹ : ℝ) ^ k) ^ (2 * n)) =
      (2 : ℝ) ^ α * (2 : ℝ) ^ (2 * s * (k : ℝ)) := by
    have h_inv : ((2⁻¹ : ℝ) ^ k) ^ (2 * n) = (2 : ℝ) ^ (-(((k * (2 * n) : ℕ) : ℝ))) := by
      rw [← pow_mul, inv_pow, ← Real.rpow_natCast, Real.rpow_neg zero_le_two]
    rw [h_inv, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
    congr 1
    push_cast
    dsimp [α]
    ring
  constructor
  · have h_pt : ∀ y ∈ dyadicShell n k,
        ‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y) ≤
          ENNReal.ofReal ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ((2⁻¹ : ℝ) ^ k) ^ 2 *
            (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) * (1 + (k : ℝ) * Real.log 2) ^ (-2 * b))) := by
      intro y hy
      rw [enorm_fourierPhase_sub_one_sq_eq_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h_ph : ‖fourierPhase y ξ - 1‖ ^ 2 ≤
          (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ((2⁻¹ : ℝ) ^ k) ^ 2 := by
        have h1 := norm_fourierPhase_sub_one_sq_le_quad y ξ
        have h2 : ‖y‖ ^ 2 ≤ ((2⁻¹ : ℝ) ^ k) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg y) hy.2.le 2
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
      exact mul_le_mul h_ph (h_ker_on_shell y hy)
        (logGagliardoKernel_nonneg n s b y) (by positivity)
    calc (∫⁻ y in dyadicShell n k,
            ‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y))
        ≤ ∫⁻ _ in dyadicShell n k,
            ENNReal.ofReal ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ((2⁻¹ : ℝ) ^ k) ^ 2 *
              (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
                (1 + (k : ℝ) * Real.log 2) ^ (-2 * b))) :=
          setLIntegral_mono' (measurableSet_dyadicShell n k) h_pt
      _ ≤ ENNReal.ofReal ((2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ((2⁻¹ : ℝ) ^ k) ^ 2 *
              (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
                (1 + (k : ℝ) * Real.log 2) ^ (-2 * b))) *
            ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (2 * n) * unitBallVol n) := by
          rw [setLIntegral_const]
          gcongr
      _ = ENNReal.ofReal (C_ker * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 *
            (2 : ℝ) ^ (-2 * (1 - s) * (k : ℝ)) *
            (1 + (k : ℝ) * Real.log 2) ^ (-2 * b)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h_sq : ((2⁻¹ : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ (2 * s * (k : ℝ)) =
              (2 : ℝ) ^ (-2 * (1 - s) * (k : ℝ)) := by
            have h_inv2 : ((2⁻¹ : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (-(((k * 2 : ℕ) : ℝ))) := by
              rw [← pow_mul, inv_pow, ← Real.rpow_natCast, Real.rpow_neg zero_le_two]
            rw [h_inv2, ← Real.rpow_add zero_lt_two]
            congr 1
            push_cast
            ring
          calc (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 * ((2⁻¹ : ℝ) ^ k) ^ 2 *
                  (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
                    (1 + (k : ℝ) * Real.log 2) ^ (-2 * b)) *
                  (((2⁻¹ : ℝ) ^ k) ^ (2 * n) * unitBallVol n)
              = (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) * (((2⁻¹ : ℝ) ^ k) ^ (2 * n))) *
                  unitBallVol n * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 *
                  (((2⁻¹ : ℝ) ^ k) ^ 2) *
                  (1 + (k : ℝ) * Real.log 2) ^ (-2 * b) := by ring
            _ = C_ker * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 *
                  (((2⁻¹ : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ (2 * s * (k : ℝ))) *
                  (1 + (k : ℝ) * Real.log 2) ^ (-2 * b) := by
                  rw [h_exp_cancel]
                  dsimp [C_ker, α]
                  ring
            _ = C_ker * (2 * Real.pi) ^ 2 * ‖ξ‖ ^ 2 *
                  (2 : ℝ) ^ (-2 * (1 - s) * (k : ℝ)) *
                  (1 + (k : ℝ) * Real.log 2) ^ (-2 * b) := by rw [h_sq]
  · have h_pt : ∀ y ∈ dyadicShell n k,
        ‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y) ≤
          ENNReal.ofReal (4 *
            (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) * (1 + (k : ℝ) * Real.log 2) ^ (-2 * b))) := by
      intro y hy
      rw [enorm_fourierPhase_sub_one_sq_eq_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      exact mul_le_mul (norm_fourierPhase_sub_one_sq_le_four y ξ) (h_ker_on_shell y hy)
        (logGagliardoKernel_nonneg n s b y) (by positivity)
    calc (∫⁻ y in dyadicShell n k,
            ‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y))
        ≤ ∫⁻ _ in dyadicShell n k,
            ENNReal.ofReal (4 *
              (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
                (1 + (k : ℝ) * Real.log 2) ^ (-2 * b))) :=
          setLIntegral_mono' (measurableSet_dyadicShell n k) h_pt
      _ ≤ ENNReal.ofReal (4 *
              (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
                (1 + (k : ℝ) * Real.log 2) ^ (-2 * b))) *
            ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (2 * n) * unitBallVol n) := by
          rw [setLIntegral_const]
          gcongr
      _ = ENNReal.ofReal (C_ker * 4 *
            (2 : ℝ) ^ (2 * s * (k : ℝ)) * (1 + (k : ℝ) * Real.log 2) ^ (-2 * b)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          calc 4 * (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
                    (1 + (k : ℝ) * Real.log 2) ^ (-2 * b)) *
                  (((2⁻¹ : ℝ) ^ k) ^ (2 * n) * unitBallVol n)
              = (((2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) * (((2⁻¹ : ℝ) ^ k) ^ (2 * n))) *
                  unitBallVol n * 4 * (1 + (k : ℝ) * Real.log 2) ^ (-2 * b) := by ring
            _ = C_ker * 4 * (2 : ℝ) ^ (2 * s * (k : ℝ)) *
                  (1 + (k : ℝ) * Real.log 2) ^ (-2 * b) := by
                  rw [h_exp_cancel]
                  dsimp [C_ker, α]
                  ring

private noncomputable def shellIntegral {n : ℕ} (s b : ℝ) (ξ : Cn n) (k : ℕ) : ℝ≥0∞ :=
  ∫⁻ y in dyadicShell n k,
    ‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y)

private lemma multiplier_le_tsum_shells {n : ℕ} (s b : ℝ) (ξ : Cn n) :
    logGagliardoMultiplier n s b ξ ≤ ∑' k : ℕ, shellIntegral s b ξ k := by
  let g : Cn n → ℝ≥0∞ := fun y =>
    ‖fourierPhase y ξ - 1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y)
  let U : Set (Cn n) := {y : Cn n | 0 < ‖y‖ ∧ ‖y‖ < 1}
  have hU_meas : MeasurableSet U :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have h_compl : ∫⁻ y in Uᶜ, g y = 0 := by
    have hae : ∀ y ∈ Uᶜ, g y = 0 := by
      intro y hy
      dsimp [g]
      have hker : logGagliardoKernel n s b y = 0 := by
        unfold logGagliardoKernel
        split_ifs with h
        · exact False.elim (hy h)
        · rfl
      simp [hker]
    rw [setLIntegral_congr_fun hU_meas.compl hae]
    simp
  have h_eq_U : logGagliardoMultiplier n s b ξ = ∫⁻ y in U, g y := by
    unfold logGagliardoMultiplier
    have hsplit := lintegral_add_compl (μ := volume (α := Cn n)) g hU_meas
    rw [h_compl, add_zero] at hsplit
    exact hsplit.symm
  have h_sub : U ⊆ ⋃ k : ℕ, dyadicShell n k :=
    fun y hy => mem_iUnion_dyadicShell hy.1 hy.2
  calc logGagliardoMultiplier n s b ξ
      = ∫⁻ y in U, g y := h_eq_U
    _ ≤ ∫⁻ y in (⋃ k : ℕ, dyadicShell n k), g y :=
        lintegral_mono' (Measure.restrict_mono h_sub le_rfl) le_rfl
    _ ≤ ∑' k : ℕ, ∫⁻ y in dyadicShell n k, g y := lintegral_iUnion_le _ _

private lemma exists_multiplier_le_low_freq {n : ℕ} (s b : ℝ) (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) :
    ∃ C_low : ℝ, 0 < C_low ∧ ∀ ξ : Cn n, ‖ξ‖ ≤ 2 →
      logGagliardoMultiplier n s b ξ ≤ ENNReal.ofReal (C_low * sobolevWeight s b ξ) := by
  let C_ker : ℝ := (2 : ℝ) ^ (2 * (n : ℝ) + 2 * s) * unitBallVol n
  have hC_ker_pos : 0 < C_ker :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (unitBallVol_pos n)
  let q_hi : ℝ := (2 : ℝ) ^ (-2 * (1 - s))
  have hq_hi_pos : 0 < q_hi := Real.rpow_pos_of_pos zero_lt_two _
  have hq_hi_lt : q_hi < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hs.2])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_low : ℝ := C_ker * (2 * Real.pi) ^ 2 * 4 * (1 - q_hi)⁻¹ *
    Real.log (Real.exp 1 + 2) ^ (2 * b)
  have hC_low_pos : 0 < C_low := by
    dsimp [C_low]
    have hlog_pos : 0 < Real.log (Real.exp 1 + 2) :=
      Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])
    exact mul_pos (mul_pos (mul_pos (mul_pos hC_ker_pos (by positivity)) zero_lt_four)
      (inv_pos.mpr (sub_pos.mpr hq_hi_lt))) (Real.rpow_pos_of_pos hlog_pos _)
  refine ⟨C_low, hC_low_pos, fun ξ hR => ?_⟩
  set R : ℝ := ‖ξ‖
  have h_term : ∀ k : ℕ,
      shellIntegral s b ξ k ≤
        ENNReal.ofReal ((C_ker * (2 * Real.pi) ^ 2 * 4) * q_hi ^ k) := by
    intro k
    refine (shell_kernel_vol_bounds s b hs hb ξ k).1.trans (ENNReal.ofReal_le_ofReal ?_)
    have hR2 : R ^ 2 ≤ 4 := by nlinarith [norm_nonneg ξ]
    have h_logk : (1 + (k : ℝ) * Real.log 2) ^ (-2 * b) ≤ 1 := by
      have h1 : 1 ≤ 1 + (k : ℝ) * Real.log 2 :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg k) hlog2_pos.le)
      exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by linarith)
    have h_qk : (2 : ℝ) ^ (-2 * (1 - s) * (k : ℝ)) = q_hi ^ k := by
      dsimp [q_hi]
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
    rw [h_qk]
    have h_prod1 : C_ker * (2 * Real.pi) ^ 2 * R ^ 2 ≤
        C_ker * (2 * Real.pi) ^ 2 * 4 :=
      mul_le_mul_of_nonneg_left hR2 (by positivity)
    calc C_ker * (2 * Real.pi) ^ 2 * R ^ 2 * q_hi ^ k *
            (1 + (k : ℝ) * Real.log 2) ^ (-2 * b)
        ≤ C_ker * (2 * Real.pi) ^ 2 * R ^ 2 * q_hi ^ k * 1 :=
          mul_le_mul_of_nonneg_left h_logk (by positivity)
      _ = (C_ker * (2 * Real.pi) ^ 2 * R ^ 2) * q_hi ^ k := by ring
      _ ≤ (C_ker * (2 * Real.pi) ^ 2 * 4) * q_hi ^ k :=
          mul_le_mul_of_nonneg_right h_prod1 (pow_nonneg hq_hi_pos.le k)
  have h_sum_le : logGagliardoMultiplier n s b ξ ≤
      ENNReal.ofReal (C_ker * (2 * Real.pi) ^ 2 * 4 * (1 - q_hi)⁻¹) := by
    calc logGagliardoMultiplier n s b ξ
        ≤ ∑' k : ℕ, ENNReal.ofReal ((C_ker * (2 * Real.pi) ^ 2 * 4) * q_hi ^ k) :=
          (multiplier_le_tsum_shells s b ξ).trans (ENNReal.tsum_le_tsum h_term)
      _ = ENNReal.ofReal (C_ker * (2 * Real.pi) ^ 2 * 4 * (1 - q_hi)⁻¹) :=
          tsum_ofReal_mul_geom (by positivity) hq_hi_pos.le hq_hi_lt
  have hw_lo : (Real.log (Real.exp 1 + 2) ^ (2 * b))⁻¹ ≤ sobolevWeight s b ξ := by
    have hnum : (1 : ℝ) ≤ (1 + R ^ 2) ^ s :=
      Real.one_le_rpow (one_le_one_add_norm_sq ξ) hs.1.le
    have hlog_le : Real.log (Real.exp 1 + R) ≤ Real.log (Real.exp 1 + 2) :=
      Real.log_le_log (exp_one_add_norm_pos ξ) (by linarith)
    have hden : Real.log (Real.exp 1 + R) ^ (2 * b) ≤
        Real.log (Real.exp 1 + 2) ^ (2 * b) :=
      Real.rpow_le_rpow (log_exp_one_add_norm_pos ξ).le hlog_le (by positivity)
    unfold sobolevWeight
    rw [← one_div]
    exact div_le_div₀ (by positivity) hnum
      (Real.rpow_pos_of_pos (log_exp_one_add_norm_pos ξ) _) hden
  refine h_sum_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have hlog2_pos' : 0 < Real.log (Real.exp 1 + 2) ^ (2 * b) :=
    Real.rpow_pos_of_pos
      (Real.log_pos (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one])) _
  calc C_ker * (2 * Real.pi) ^ 2 * 4 * (1 - q_hi)⁻¹
      = C_low * (Real.log (Real.exp 1 + 2) ^ (2 * b))⁻¹ := by
          dsimp [C_low]
          field_simp [hlog2_pos'.ne']
    _ ≤ C_low * sobolevWeight s b ξ := mul_le_mul_of_nonneg_left hw_lo hC_low_pos.le

private lemma dyadicCutoff_bounds {n : ℕ} (s b : ℝ) (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b)
    {ξ : Cn n} (hR : 2 < ‖ξ‖) :
    let K : ℕ := ⌊Real.log ‖ξ‖ / Real.log 2⌋₊
    (2 : ℝ) ^ (K : ℝ) ≤ ‖ξ‖ ∧
    ‖ξ‖ ≤ 2 * (2 : ℝ) ^ (K : ℝ) ∧
    (1 + (K : ℝ) * Real.log 2) ^ (-2 * b) ≤
      (2 : ℝ) ^ (2 * b) / Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b) ∧
    ‖ξ‖ ^ (2 * s) / Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b) ≤ sobolevWeight s b ξ := by
  intro K
  set R : ℝ := ‖ξ‖
  have hR_pos : 0 < R := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h_div_gt_one : 1 < Real.log R / Real.log 2 :=
    (one_lt_div hlog2_pos).mpr (Real.log_lt_log zero_lt_two hR)
  have hK_le : (K : ℝ) ≤ Real.log R / Real.log 2 := Nat.floor_le (by positivity)
  have hlt_K1 : Real.log R / Real.log 2 < (K : ℝ) + 1 := Nat.lt_floor_add_one _
  have h2K_le_R : (2 : ℝ) ^ (K : ℝ) ≤ R := by
    have h1 : Real.log 2 * (K : ℝ) ≤ Real.log R := by
      have := (le_div_iff₀ hlog2_pos).mp hK_le
      linarith
    rw [Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log hR_pos]
    exact Real.exp_le_exp.mpr h1
  have hR_le_2K1 : R ≤ 2 * (2 : ℝ) ^ (K : ℝ) := by
    have h1 : Real.log R ≤ Real.log 2 * ((K : ℝ) + 1) := by
      have := (div_lt_iff₀ hlog2_pos).mp hlt_K1
      linarith
    have h2 : 2 * (2 : ℝ) ^ (K : ℝ) = (2 : ℝ) ^ ((K : ℝ) + 1) := by
      rw [Real.rpow_add zero_lt_two, Real.rpow_one]
      ring
    rw [h2, Real.rpow_def_of_pos zero_lt_two, ← Real.exp_log hR_pos]
    exact Real.exp_le_exp.mpr h1
  have h_logR_pos : 0 < Real.log (Real.exp 1 + R) := log_exp_one_add_norm_pos ξ
  have h_logK_bound : (1 + (K : ℝ) * Real.log 2) ^ (-2 * b) ≤
      (2 : ℝ) ^ (2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b) := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have heR : Real.exp 1 + R ≤ Real.exp 1 * R := by nlinarith
    have hlog_eR : Real.log (Real.exp 1 + R) ≤ 1 + Real.log R := by
      calc Real.log (Real.exp 1 + R)
          ≤ Real.log (Real.exp 1 * R) :=
            Real.log_le_log (exp_one_add_norm_pos ξ) heR
        _ = 1 + Real.log R := by
            rw [Real.log_mul (Real.exp_pos 1).ne' hR_pos.ne', Real.log_exp]
    have hlogR_le : Real.log R ≤ 1 + (K : ℝ) * Real.log 2 := by
      have hlog2_le_one : Real.log 2 ≤ 1 := by
        calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log zero_lt_two h2_lt_e.le
          _ = 1 := Real.log_exp 1
      have h1 : Real.log R < ((K : ℝ) + 1) * Real.log 2 := (div_lt_iff₀ hlog2_pos).mp hlt_K1
      linarith
    have h_half : Real.log (Real.exp 1 + R) ≤ 2 * (1 + (K : ℝ) * Real.log 2) := by
      have h1 : 1 ≤ 1 + (K : ℝ) * Real.log 2 :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg K) hlog2_pos.le)
      linarith
    have hK_pos : 0 < 1 + (K : ℝ) * Real.log 2 :=
      lt_of_lt_of_le zero_lt_one
        (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg K) hlog2_pos.le))
    have hrp : Real.log (Real.exp 1 + R) ^ (2 * b) ≤
        (2 : ℝ) ^ (2 * b) * (1 + (K : ℝ) * Real.log 2) ^ (2 * b) := by
      calc Real.log (Real.exp 1 + R) ^ (2 * b)
          ≤ (2 * (1 + (K : ℝ) * Real.log 2)) ^ (2 * b) :=
            Real.rpow_le_rpow h_logR_pos.le h_half (by positivity)
        _ = (2 : ℝ) ^ (2 * b) * (1 + (K : ℝ) * Real.log 2) ^ (2 * b) :=
            Real.mul_rpow zero_le_two hK_pos.le
    rw [neg_mul, Real.rpow_neg hK_pos.le, inv_le_comm₀ (Real.rpow_pos_of_pos hK_pos _)
      (div_pos (Real.rpow_pos_of_pos zero_lt_two _)
        (Real.rpow_pos_of_pos h_logR_pos _)), inv_div]
    exact (div_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)).mpr (by linarith)
  have hW_hi_le : R ^ (2 * s) / Real.log (Real.exp 1 + R) ^ (2 * b) ≤ sobolevWeight s b ξ := by
    unfold sobolevWeight
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg h_logR_pos.le _)
    calc R ^ (2 * s)
        = (R ^ 2) ^ s := by rw [← Real.rpow_two, ← Real.rpow_mul hR_pos.le]
      _ ≤ (1 + R ^ 2) ^ s :=
          Real.rpow_le_rpow (sq_nonneg R) (le_add_of_nonneg_left zero_le_one) hs.1.le
  exact ⟨h2K_le_R, hR_le_2K1, h_logK_bound, hW_hi_le⟩

private lemma exists_tail_shells_le {n : ℕ} (s b : ℝ) (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) :
    ∃ C_tail : ℝ, 0 < C_tail ∧ ∀ ξ : Cn n, 2 < ‖ξ‖ →
      (∑' m : ℕ, shellIntegral s b ξ (m + ⌊Real.log ‖ξ‖ / Real.log 2⌋₊)) ≤
        ENNReal.ofReal (C_tail * (‖ξ‖ ^ (2 * s) / Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b))) := by
  have hs_pos : 0 < s := hs.1
  let C_ker : ℝ := (2 : ℝ) ^ (2 * (n : ℝ) + 2 * s) * unitBallVol n
  have hC_ker_pos : 0 < C_ker :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (unitBallVol_pos n)
  let q_hi : ℝ := (2 : ℝ) ^ (-2 * (1 - s))
  have hq_hi_pos : 0 < q_hi := Real.rpow_pos_of_pos zero_lt_two _
  have hq_hi_lt : q_hi < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hs.2])
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  let C_tail : ℝ := C_ker * (2 * Real.pi) ^ 2 * 4 * (2 : ℝ) ^ (2 * b) * (1 - q_hi)⁻¹
  have hC_tail_pos : 0 < C_tail := by
    dsimp [C_tail]
    exact mul_pos (mul_pos (mul_pos (mul_pos hC_ker_pos (by positivity)) zero_lt_four)
      (Real.rpow_pos_of_pos zero_lt_two _)) (inv_pos.mpr (sub_pos.mpr hq_hi_lt))
  refine ⟨C_tail, hC_tail_pos, fun ξ hR => ?_⟩
  rcases dyadicCutoff_bounds s b hs hb hR with ⟨h2K_le_R, hR_le_2K1, h_logK_bound, _⟩
  set R : ℝ := ‖ξ‖
  have hR_pos : 0 < R := by linarith
  set K : ℕ := ⌊Real.log R / Real.log 2⌋₊
  have h_logR_pos : 0 < Real.log (Real.exp 1 + R) := log_exp_one_add_norm_pos ξ
  set W_hi : ℝ := R ^ (2 * s) / Real.log (Real.exp 1 + R) ^ (2 * b)
  have hW_hi_pos : 0 < W_hi :=
    div_pos (Real.rpow_pos_of_pos hR_pos _) (Real.rpow_pos_of_pos h_logR_pos _)
  have h_m : ∀ m : ℕ, shellIntegral s b ξ (m + K) ≤
      ENNReal.ofReal ((C_ker * (2 * Real.pi) ^ 2 * 4 * (2 : ℝ) ^ (2 * b) * W_hi) *
        q_hi ^ m) := by
    intro m
    refine (shell_kernel_vol_bounds s b hs hb ξ (m + K)).1.trans
      (ENNReal.ofReal_le_ofReal ?_)
    have h_R2 : R ^ 2 * (2 : ℝ) ^ (-2 * (1 - s) * ((m + K : ℕ) : ℝ)) ≤
        4 * R ^ (2 * s) * q_hi ^ m := by
      have h_r2 : R ^ 2 ≤ 4 * (2 : ℝ) ^ (2 * (K : ℝ)) := by
        calc R ^ 2 ≤ (2 * (2 : ℝ) ^ (K : ℝ)) ^ 2 := pow_le_pow_left₀ hR_pos.le hR_le_2K1 2
          _ = 4 * ((2 : ℝ) ^ (K : ℝ)) ^ 2 := by ring
          _ = 4 * (2 : ℝ) ^ (2 * (K : ℝ)) := by
              rw [← Real.rpow_two, ← Real.rpow_mul zero_le_two]
              ring_nf
      have h_exp : (2 : ℝ) ^ (2 * (K : ℝ)) *
          (2 : ℝ) ^ (-2 * (1 - s) * ((m + K : ℕ) : ℝ)) =
          ((2 : ℝ) ^ (K : ℝ)) ^ (2 * s) * q_hi ^ m := by
        have hq : q_hi ^ m = (2 : ℝ) ^ (-2 * (1 - s) * (m : ℝ)) := by
          dsimp [q_hi]
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        rw [hq, ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two,
          ← Real.rpow_add zero_lt_two]
        congr 1
        push_cast
        ring
      have h_2Ks : ((2 : ℝ) ^ (K : ℝ)) ^ (2 * s) ≤ R ^ (2 * s) :=
        Real.rpow_le_rpow (by positivity) h2K_le_R (by positivity)
      calc R ^ 2 * (2 : ℝ) ^ (-2 * (1 - s) * ((m + K : ℕ) : ℝ))
          ≤ (4 * (2 : ℝ) ^ (2 * (K : ℝ))) *
              (2 : ℝ) ^ (-2 * (1 - s) * ((m + K : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_right h_r2 (by positivity)
        _ = 4 * (((2 : ℝ) ^ (K : ℝ)) ^ (2 * s) * q_hi ^ m) := by
            rw [mul_assoc, h_exp]
        _ ≤ 4 * (R ^ (2 * s) * q_hi ^ m) := by
            gcongr
        _ = 4 * R ^ (2 * s) * q_hi ^ m := by ring
    have h_log_mK : (1 + ((m + K : ℕ) : ℝ) * Real.log 2) ^ (-2 * b) ≤
        (2 : ℝ) ^ (2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b) := by
      have h_le : 1 + (K : ℝ) * Real.log 2 ≤ 1 + ((m + K : ℕ) : ℝ) * Real.log 2 := by
        have hmK : (K : ℝ) ≤ ((m + K : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left K m
        nlinarith [hlog2_pos]
      have hK_pos : 1 ≤ 1 + (K : ℝ) * Real.log 2 :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg K) hlog2_pos.le)
      have h_anti : (1 + ((m + K : ℕ) : ℝ) * Real.log 2) ^ (-2 * b) ≤
          (1 + (K : ℝ) * Real.log 2) ^ (-2 * b) := by
        have h1 : (1 + (K : ℝ) * Real.log 2) ^ (2 * b) ≤
            (1 + ((m + K : ℕ) : ℝ) * Real.log 2) ^ (2 * b) :=
          Real.rpow_le_rpow (zero_lt_one.trans_le hK_pos).le h_le (by positivity)
        rw [neg_mul, Real.rpow_neg (zero_lt_one.trans_le (hK_pos.trans h_le)).le,
          Real.rpow_neg (zero_lt_one.trans_le hK_pos).le]
        exact inv_anti₀ (Real.rpow_pos_of_pos (zero_lt_one.trans_le hK_pos) _) h1
      exact h_anti.trans h_logK_bound
    calc C_ker * (2 * Real.pi) ^ 2 * R ^ 2 *
            (2 : ℝ) ^ (-2 * (1 - s) * ((m + K : ℕ) : ℝ)) *
            (1 + ((m + K : ℕ) : ℝ) * Real.log 2) ^ (-2 * b)
        = C_ker * (2 * Real.pi) ^ 2 *
            (R ^ 2 * (2 : ℝ) ^ (-2 * (1 - s) * ((m + K : ℕ) : ℝ))) *
            (1 + ((m + K : ℕ) : ℝ) * Real.log 2) ^ (-2 * b) := by ring
      _ ≤ C_ker * (2 * Real.pi) ^ 2 * (4 * R ^ (2 * s) * q_hi ^ m) *
            ((2 : ℝ) ^ (2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b)) := by
          refine mul_le_mul ?_ h_log_mK (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left h_R2 (by positivity)
      _ = (C_ker * (2 * Real.pi) ^ 2 * 4 * (2 : ℝ) ^ (2 * b) * W_hi) * q_hi ^ m := by
          dsimp [W_hi]
          ring
  calc (∑' m : ℕ, shellIntegral s b ξ (m + K))
      ≤ ∑' m : ℕ, ENNReal.ofReal
          ((C_ker * (2 * Real.pi) ^ 2 * 4 * (2 : ℝ) ^ (2 * b) * W_hi) * q_hi ^ m) :=
        ENNReal.tsum_le_tsum h_m
    _ = ENNReal.ofReal ((C_ker * (2 * Real.pi) ^ 2 * 4 * (2 : ℝ) ^ (2 * b) * W_hi) *
          (1 - q_hi)⁻¹) :=
        tsum_ofReal_mul_geom (by positivity) hq_hi_pos.le hq_hi_lt
    _ = ENNReal.ofReal (C_tail * W_hi) := by
        congr 1
        dsimp [C_tail]
        ring

private lemma exists_head_shells_le {n : ℕ} (s b : ℝ) (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) :
    ∃ C_head : ℝ, 0 < C_head ∧ ∀ ξ : Cn n, 2 < ‖ξ‖ →
      (∑ k ∈ Finset.range ⌊Real.log ‖ξ‖ / Real.log 2⌋₊, shellIntegral s b ξ k) ≤
        ENNReal.ofReal (C_head * (‖ξ‖ ^ (2 * s) / Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b))) := by
  have hs_pos : 0 < s := hs.1
  let C_ker : ℝ := (2 : ℝ) ^ (2 * (n : ℝ) + 2 * s) * unitBallVol n
  have hC_ker_pos : 0 < C_ker :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _) (unitBallVol_pos n)
  let r_mid : ℝ := (2 : ℝ) ^ (-s)
  have hr_mid_pos : 0 < r_mid := Real.rpow_pos_of_pos zero_lt_two _
  have hr_mid_lt : r_mid < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hs.1])
  let M : ℕ := ⌈2 * b⌉₊
  let η : ℝ := s * Real.log 2
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le_one : Real.log 2 ≤ 1 := by
    have h2_lt_e : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log zero_lt_two h2_lt_e.le
      _ = 1 := Real.log_exp 1
  have hη_pos : 0 < η := mul_pos hs.1 hlog2_pos
  let C_poly : ℝ := (M.factorial : ℝ) * Real.exp (2 * η) / η ^ M
  have hC_poly_pos : 0 < C_poly :=
    div_pos (mul_pos (Nat.cast_pos.mpr M.factorial_pos) (Real.exp_pos _)) (pow_pos hη_pos M)
  let C_head : ℝ := C_ker * 4 * (2 : ℝ) ^ (2 * b) * C_poly * (1 - r_mid)⁻¹
  have hC_head_pos : 0 < C_head := by
    dsimp [C_head]
    exact mul_pos (mul_pos (mul_pos (mul_pos hC_ker_pos zero_lt_four)
      (Real.rpow_pos_of_pos zero_lt_two _)) hC_poly_pos) (inv_pos.mpr (sub_pos.mpr hr_mid_lt))
  refine ⟨C_head, hC_head_pos, fun ξ hR => ?_⟩
  rcases dyadicCutoff_bounds s b hs hb hR with ⟨h2K_le_R, _, h_logK_bound, _⟩
  set R : ℝ := ‖ξ‖
  have hR_pos : 0 < R := by linarith
  set K : ℕ := ⌊Real.log R / Real.log 2⌋₊
  have h_logR_pos : 0 < Real.log (Real.exp 1 + R) := log_exp_one_add_norm_pos ξ
  set W_hi : ℝ := R ^ (2 * s) / Real.log (Real.exp 1 + R) ^ (2 * b)
  have hW_hi_pos : 0 < W_hi :=
    div_pos (Real.rpow_pos_of_pos hR_pos _) (Real.rpow_pos_of_pos h_logR_pos _)
  rw [← Finset.sum_range_reflect]
  have h_j : ∀ j ∈ Finset.range K, shellIntegral s b ξ (K - 1 - j) ≤
      ENNReal.ofReal ((C_ker * 4 * (2 : ℝ) ^ (2 * b) * C_poly * W_hi) * r_mid ^ j) := by
    intro j hj
    rw [Finset.mem_range] at hj
    set k : ℕ := K - 1 - j
    have hk_add : k + (j + 1) = K := by dsimp [k]; omega
    refine (shell_kernel_vol_bounds s b hs hb ξ k).2.trans (ENNReal.ofReal_le_ofReal ?_)
    have h_pow_k : (2 : ℝ) ^ (2 * s * (k : ℝ)) ≤
        R ^ (2 * s) * ((2 : ℝ) ^ (-2 * s)) ^ j := by
      have hk_le_sub : 2 * s * (k : ℝ) ≤ 2 * s * (K : ℝ) + (-2 * s) * (j : ℝ) := by
        have hcast : (k : ℝ) + ((j : ℝ) + 1) = (K : ℝ) := by exact_mod_cast hk_add
        nlinarith [hs.1]
      calc (2 : ℝ) ^ (2 * s * (k : ℝ))
          ≤ (2 : ℝ) ^ (2 * s * (K : ℝ) + (-2 * s) * (j : ℝ)) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two hk_le_sub
        _ = ((2 : ℝ) ^ (K : ℝ)) ^ (2 * s) * ((2 : ℝ) ^ (-2 * s)) ^ j := by
            rw [Real.rpow_add zero_lt_two, ← Real.rpow_mul zero_le_two,
              ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            ring_nf
        _ ≤ R ^ (2 * s) * ((2 : ℝ) ^ (-2 * s)) ^ j :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (by positivity) h2K_le_R (by positivity)) (by positivity)
    have h_log_k : (1 + (k : ℝ) * Real.log 2) ^ (-2 * b) ≤
        ((j : ℝ) + 2) ^ M * ((2 : ℝ) ^ (2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b)) := by
      have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hj0 : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
      have h_ratio : 1 + (K : ℝ) * Real.log 2 ≤
          ((j : ℝ) + 2) * (1 + (k : ℝ) * Real.log 2) := by
        have hcast : (K : ℝ) = (k : ℝ) + (j : ℝ) + 1 := by
          have : (k : ℝ) + ((j : ℝ) + 1) = (K : ℝ) := by exact_mod_cast hk_add
          linarith
        have h_diff_eq : ((j : ℝ) + 2) * (1 + (k : ℝ) * Real.log 2) -
            (1 + ((k : ℝ) + (j : ℝ) + 1) * Real.log 2) =
            ((j : ℝ) + 1) * (1 - Real.log 2) +
              ((j : ℝ) + 1) * ((k : ℝ) * Real.log 2) := by ring
        have h_diff_nn : 0 ≤ ((j : ℝ) + 1) * (1 - Real.log 2) +
            ((j : ℝ) + 1) * ((k : ℝ) * Real.log 2) :=
          add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hlog2_le_one))
            (mul_nonneg (by positivity) (mul_nonneg hk0 hlog2_pos.le))
        rw [hcast]
        linarith
      have hk_pos : 0 < 1 + (k : ℝ) * Real.log 2 :=
        lt_of_lt_of_le zero_lt_one
          (le_add_of_nonneg_right (mul_nonneg hk0 hlog2_pos.le))
      have hK_pos : 0 < 1 + (K : ℝ) * Real.log 2 :=
        lt_of_lt_of_le zero_lt_one
          (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg K) hlog2_pos.le))
      have hj2_ge : (1 : ℝ) ≤ (j : ℝ) + 2 := by linarith [hj0]
      have h1 : (1 + (K : ℝ) * Real.log 2) ^ (2 * b) ≤
          ((j : ℝ) + 2) ^ (2 * b) * (1 + (k : ℝ) * Real.log 2) ^ (2 * b) := by
        calc (1 + (K : ℝ) * Real.log 2) ^ (2 * b)
            ≤ (((j : ℝ) + 2) * (1 + (k : ℝ) * Real.log 2)) ^ (2 * b) :=
              Real.rpow_le_rpow hK_pos.le h_ratio (by positivity)
          _ = ((j : ℝ) + 2) ^ (2 * b) * (1 + (k : ℝ) * Real.log 2) ^ (2 * b) :=
              Real.mul_rpow (by positivity) hk_pos.le
      have h2 : (1 + (k : ℝ) * Real.log 2) ^ (-2 * b) ≤
          ((j : ℝ) + 2) ^ (2 * b) * (1 + (K : ℝ) * Real.log 2) ^ (-2 * b) := by
        rw [neg_mul, Real.rpow_neg hk_pos.le, Real.rpow_neg hK_pos.le]
        exact (inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hk_pos _)).mpr <| by
          calc (1 : ℝ)
              = (1 + (K : ℝ) * Real.log 2) ^ (2 * b) *
                  ((1 + (K : ℝ) * Real.log 2) ^ (2 * b))⁻¹ :=
                (mul_inv_cancel₀ (Real.rpow_pos_of_pos hK_pos _).ne').symm
            _ ≤ (((j : ℝ) + 2) ^ (2 * b) * (1 + (k : ℝ) * Real.log 2) ^ (2 * b)) *
                  ((1 + (K : ℝ) * Real.log 2) ^ (2 * b))⁻¹ :=
                mul_le_mul_of_nonneg_right h1 (by positivity)
            _ = (1 + (k : ℝ) * Real.log 2) ^ (2 * b) *
                  (((j : ℝ) + 2) ^ (2 * b) *
                    ((1 + (K : ℝ) * Real.log 2) ^ (2 * b))⁻¹) := by ring
      have hM : ((j : ℝ) + 2) ^ (2 * b) ≤ ((j : ℝ) + 2) ^ M := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hj2_ge (Nat.le_ceil (2 * b))
      calc (1 + (k : ℝ) * Real.log 2) ^ (-2 * b)
          ≤ ((j : ℝ) + 2) ^ (2 * b) * (1 + (K : ℝ) * Real.log 2) ^ (-2 * b) := h2
        _ ≤ ((j : ℝ) + 2) ^ M *
              ((2 : ℝ) ^ (2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b)) :=
            mul_le_mul hM h_logK_bound (by positivity) (pow_nonneg (by positivity) M)
    have h_poly_geom : ((j : ℝ) + 2) ^ M * ((2 : ℝ) ^ (-2 * s)) ^ j ≤
        C_poly * r_mid ^ j := by
      have h_fac := Real.pow_div_factorial_le_exp (η * ((j : ℝ) + 2))
        (by positivity) M
      have h_j2_M : ((j : ℝ) + 2) ^ M ≤ C_poly * Real.exp (η * (j : ℝ)) := by
        have h_exp_split : Real.exp (η * ((j : ℝ) + 2)) =
            Real.exp (2 * η) * Real.exp (η * (j : ℝ)) := by
          rw [← Real.exp_add]
          congr 1
          ring
        have h_pow_mul : (η * ((j : ℝ) + 2)) ^ M = η ^ M * ((j : ℝ) + 2) ^ M :=
          mul_pow _ _ M
        rw [h_pow_mul, h_exp_split, div_le_iff₀ (Nat.cast_pos.mpr M.factorial_pos)] at h_fac
        dsimp [C_poly]
        rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos hη_pos M)]
        linarith
      have h_prod_exp : Real.exp (η * (j : ℝ)) * ((2 : ℝ) ^ (-2 * s)) ^ j = r_mid ^ j := by
        have h_lhs_p : ((2 : ℝ) ^ (-2 * s)) ^ j =
            Real.exp (-2 * s * (j : ℝ) * Real.log 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            Real.rpow_def_of_pos zero_lt_two]
          congr 1
          ring
        have h_rhs_p : r_mid ^ j = Real.exp (-s * (j : ℝ) * Real.log 2) := by
          dsimp [r_mid]
          rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
            Real.rpow_def_of_pos zero_lt_two]
          congr 1
          ring
        rw [h_lhs_p, h_rhs_p, ← Real.exp_add]
        congr 1
        dsimp [η]
        ring
      calc ((j : ℝ) + 2) ^ M * ((2 : ℝ) ^ (-2 * s)) ^ j
          ≤ (C_poly * Real.exp (η * (j : ℝ))) * ((2 : ℝ) ^ (-2 * s)) ^ j :=
            mul_le_mul_of_nonneg_right h_j2_M (by positivity)
        _ = C_poly * (Real.exp (η * (j : ℝ)) * ((2 : ℝ) ^ (-2 * s)) ^ j) := by ring
        _ = C_poly * r_mid ^ j := by rw [h_prod_exp]
    calc C_ker * 4 * (2 : ℝ) ^ (2 * s * (k : ℝ)) *
            (1 + (k : ℝ) * Real.log 2) ^ (-2 * b)
        ≤ C_ker * 4 * (R ^ (2 * s) * ((2 : ℝ) ^ (-2 * s)) ^ j) *
            (((j : ℝ) + 2) ^ M *
              ((2 : ℝ) ^ (2 * b) / Real.log (Real.exp 1 + R) ^ (2 * b))) := by
          refine mul_le_mul ?_ h_log_k (by positivity)
            (mul_nonneg (mul_nonneg hC_ker_pos.le zero_le_four)
              (mul_nonneg (Real.rpow_nonneg hR_pos.le _) (by positivity)))
          exact mul_le_mul_of_nonneg_left h_pow_k (mul_nonneg hC_ker_pos.le zero_le_four)
      _ = C_ker * 4 * (2 : ℝ) ^ (2 * b) * W_hi *
            (((j : ℝ) + 2) ^ M * ((2 : ℝ) ^ (-2 * s)) ^ j) := by
          dsimp [W_hi]
          ring
      _ ≤ C_ker * 4 * (2 : ℝ) ^ (2 * b) * W_hi * (C_poly * r_mid ^ j) :=
          mul_le_mul_of_nonneg_left h_poly_geom
            (mul_nonneg (mul_nonneg (mul_nonneg hC_ker_pos.le zero_le_four)
              (Real.rpow_nonneg zero_le_two _)) hW_hi_pos.le)
      _ = (C_ker * 4 * (2 : ℝ) ^ (2 * b) * C_poly * W_hi) * r_mid ^ j := by ring
  calc (∑ j ∈ Finset.range K, shellIntegral s b ξ (K - 1 - j))
      ≤ ∑ j ∈ Finset.range K, ENNReal.ofReal
          ((C_ker * 4 * (2 : ℝ) ^ (2 * b) * C_poly * W_hi) * r_mid ^ j) :=
        Finset.sum_le_sum h_j
    _ ≤ ∑' j : ℕ, ENNReal.ofReal
          ((C_ker * 4 * (2 : ℝ) ^ (2 * b) * C_poly * W_hi) * r_mid ^ j) :=
        ENNReal.sum_le_tsum (Finset.range K)
    _ = ENNReal.ofReal ((C_ker * 4 * (2 : ℝ) ^ (2 * b) * C_poly * W_hi) *
          (1 - r_mid)⁻¹) :=
        tsum_ofReal_mul_geom
          (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hC_ker_pos.le zero_le_four)
            (Real.rpow_nonneg zero_le_two _)) hC_poly_pos.le) hW_hi_pos.le)
          hr_mid_pos.le hr_mid_lt
    _ = ENNReal.ofReal (C_head * W_hi) := by
        congr 1
        dsimp [C_head]
        ring

private lemma exists_one_add_multiplier_le_sobolevWeight {n : ℕ} (_hn : 1 ≤ n)
    (s b : ℝ) (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ ξ : Cn n,
      1 + logGagliardoMultiplier n s b ξ ≤
        ENNReal.ofReal C₂ * ENNReal.ofReal (sobolevWeight s b ξ) := by
  rcases exists_sobolevWeight_le_of_lt hs.1 0 b with ⟨C₀, hC₀_pos, hC₀_bound⟩
  rcases exists_multiplier_le_low_freq (n := n) s b hs hb with ⟨C_low, hC_low_pos, h_low⟩
  rcases exists_tail_shells_le (n := n) s b hs hb with ⟨C_tail, hC_tail_pos, h_tail⟩
  rcases exists_head_shells_le (n := n) s b hs hb with ⟨C_head, hC_head_pos, h_head⟩
  let C_mult : ℝ := max C_low (C_tail + C_head)
  have hC_mult_pos : 0 < C_mult := lt_of_lt_of_le hC_low_pos (le_max_left _ _)
  let C₂ : ℝ := C₀ + C_mult
  have hC₂_pos : 0 < C₂ := add_pos hC₀_pos hC_mult_pos
  refine ⟨C₂, hC₂_pos, fun ξ => ?_⟩
  have h_one_le : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (C₀ * sobolevWeight s b ξ) := by
    have h := hC₀_bound ξ
    rw [sobolevWeight_zero_zero] at h
    simpa using ENNReal.ofReal_le_ofReal h
  have h_mult_le : logGagliardoMultiplier n s b ξ ≤
      ENNReal.ofReal (C_mult * sobolevWeight s b ξ) := by
    by_cases hR : ‖ξ‖ ≤ 2
    · refine (h_low ξ hR).trans (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (sobolevWeight_nonneg s b ξ)
    · push Not at hR
      rcases dyadicCutoff_bounds s b hs hb hR with ⟨_, _, _, hW_hi_le⟩
      set K : ℕ := ⌊Real.log ‖ξ‖ / Real.log 2⌋₊
      set W_hi : ℝ := ‖ξ‖ ^ (2 * s) / Real.log (Real.exp 1 + ‖ξ‖) ^ (2 * b)
      have hW_hi_nn : 0 ≤ W_hi :=
        div_nonneg (Real.rpow_nonneg (norm_nonneg ξ) _)
          (Real.rpow_nonneg (log_exp_one_add_norm_pos ξ).le _)
      have h_split : (∑' k : ℕ, shellIntegral s b ξ k) =
          (∑ k ∈ Finset.range K, shellIntegral s b ξ k) +
            ∑' m : ℕ, shellIntegral s b ξ (m + K) :=
        ((@ENNReal.summable ℕ (fun m => shellIntegral s b ξ (m + K))).hasSum.sum_range_add
          (k := K)).tsum_eq
      calc logGagliardoMultiplier n s b ξ
          ≤ (∑ k ∈ Finset.range K, shellIntegral s b ξ k) +
              ∑' m : ℕ, shellIntegral s b ξ (m + K) := by
            rw [← h_split]
            exact multiplier_le_tsum_shells s b ξ
        _ ≤ ENNReal.ofReal (C_head * W_hi) + ENNReal.ofReal (C_tail * W_hi) :=
            add_le_add (h_head ξ hR) (h_tail ξ hR)
        _ = ENNReal.ofReal ((C_tail + C_head) * W_hi) := by
            rw [← ENNReal.ofReal_add (mul_nonneg hC_head_pos.le hW_hi_nn)
              (mul_nonneg hC_tail_pos.le hW_hi_nn)]
            congr 1
            ring
        _ ≤ ENNReal.ofReal (C_mult * sobolevWeight s b ξ) := by
            refine ENNReal.ofReal_le_ofReal ?_
            exact mul_le_mul (le_max_right _ _) hW_hi_le hW_hi_nn hC_mult_pos.le
  calc 1 + logGagliardoMultiplier n s b ξ
      ≤ ENNReal.ofReal (C₀ * sobolevWeight s b ξ) +
          ENNReal.ofReal (C_mult * sobolevWeight s b ξ) :=
        add_le_add h_one_le h_mult_le
    _ = ENNReal.ofReal (C₂ * sobolevWeight s b ξ) := by
        rw [← ENNReal.ofReal_add (mul_nonneg hC₀_pos.le (sobolevWeight_nonneg s b ξ))
          (mul_nonneg hC_mult_pos.le (sobolevWeight_nonneg s b ξ))]
        dsimp [C₂]
        congr 1
        ring
    _ = ENNReal.ofReal C₂ * ENNReal.ofReal (sobolevWeight s b ξ) :=
        ENNReal.ofReal_mul hC₂_pos.le

end Helpers

/-- Upper bound half of Lemma 10.1 (paper, (10.1)): on `ℂⁿ = ℝ²ⁿ` (`1 ≤ n`), for `0 < s < 1` and
`0 ≤ b`, there is `C₁ > 0` depending only on `n, s, b` such that for every degree `q` and every
`u ∈ L²_{(0,q)}(ℂⁿ)`,
`‖u‖²_{H^{s,-b}} ≤ C₁ (‖u‖²_{L²} + ∬ |u(x+y) - u(x)|² κ_{s,b}(y) dx dy)` in `ℝ≥0∞`. -/
theorem lem_10_1_1 {n : ℕ} (hn : 1 ≤ n) (s b : ℝ) (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {q : ℕ} (u : L2Form n q),
      sobolevNormSq s b u ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal (‖u‖ ^ 2) + logGagliardoSeminormSq s b u) := by
  rcases exists_sobolevWeight_le_one_add_multiplier hn s b hs hb with ⟨C₁, hC₁, hpt⟩
  refine ⟨C₁, hC₁, fun {q} u => ?_⟩
  have hfn : ∀ f : L2Fn n,
      sobolevNormSqFn s b f ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal (‖f‖ ^ 2) + logGagliardoSeminormSqFn s b f) := by
    intro f
    rw [norm_sq_add_logGagliardoSeminormSqFn_eq s b f]
    unfold sobolevNormSqFn
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.lintegral_mono fun ξ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpt ξ) zero_le
  have hsum_norm : ENNReal.ofReal (‖u‖ ^ 2) =
      ∑ I : MultiIdx n q, ENNReal.ofReal (‖u.ofLp I‖ ^ 2) := by
    rw [L2Form.norm_sq_eq_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  rw [hsum_norm]
  unfold sobolevNormSq logGagliardoSeminormSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun I _ => hfn (u.ofLp I)

/-- Lower bound half of Lemma 10.1 (paper, (10.1)): on `ℂⁿ = ℝ²ⁿ` (`1 ≤ n`), for `0 < s < 1` and
`0 ≤ b`, there is `C₂ > 0` depending only on `n, s, b` such that for every degree `q` and every
`u ∈ L²_{(0,q)}(ℂⁿ)`,
`‖u‖²_{L²} + ∬ |u(x+y) - u(x)|² κ_{s,b}(y) dx dy ≤ C₂ ‖u‖²_{H^{s,-b}}` in `ℝ≥0∞`. -/
theorem lem_10_1_2 {n : ℕ} (hn : 1 ≤ n) (s b : ℝ) (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {q : ℕ} (u : L2Form n q),
      ENNReal.ofReal (‖u‖ ^ 2) + logGagliardoSeminormSq s b u ≤
        ENNReal.ofReal C₂ * sobolevNormSq s b u := by
  rcases exists_one_add_multiplier_le_sobolevWeight hn s b hs hb with ⟨C₂, hC₂, hpt⟩
  refine ⟨C₂, hC₂, fun {q} u => ?_⟩
  have hfn : ∀ f : L2Fn n,
      ENNReal.ofReal (‖f‖ ^ 2) + logGagliardoSeminormSqFn s b f ≤
        ENNReal.ofReal C₂ * sobolevNormSqFn s b f := by
    intro f
    rw [norm_sq_add_logGagliardoSeminormSqFn_eq s b f]
    unfold sobolevNormSqFn
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.lintegral_mono fun ξ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hpt ξ) zero_le
  have hsum_norm : ENNReal.ofReal (‖u‖ ^ 2) =
      ∑ I : MultiIdx n q, ENNReal.ofReal (‖u.ofLp I‖ ^ 2) := by
    rw [L2Form.norm_sq_eq_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  rw [hsum_norm]
  unfold sobolevNormSq logGagliardoSeminormSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun I _ => hfn (u.ofLp I)

/-- [lem:gagliardo-log] **Lemma 10.1** (A logarithmic Gagliardo kernel). On `ℂⁿ = ℝ²ⁿ` with
`1 ≤ n`, let `0 < s < 1` and `0 ≤ b`, and let `κ_{s,b}` be `logGagliardoKernel n s b`
(`‖y‖^{-(2n+2s)} ℓ(‖y‖)^{-2b}` on `0 < ‖y‖ < 1` and `0` otherwise). Then there exist constants
`C₁, C₂ > 0` depending only on `n, s, b` (chosen before `q` and `u`) such that for every degree
`q : ℕ` (including `q = 0`, scalar `L²` functions via `instUniqueMultiIdxZero`) and every
`u : L2Form n q`,
`‖u‖²_{H^{s,-b}} ≍ ‖u‖²_{L²} + ∬ |u(x+y) - u(x)|² κ_{s,b}(y) dx dy` in `ℝ≥0∞`
(where both sides may be `⊤`). -/
theorem lem_10_1 {n : ℕ} (hn : 1 ≤ n) (s b : ℝ) (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) :
    (∃ C₁ : ℝ, 0 < C₁ ∧ ∀ {q : ℕ} (u : L2Form n q),
      sobolevNormSq s b u ≤
        ENNReal.ofReal C₁ * (ENNReal.ofReal (‖u‖ ^ 2) + logGagliardoSeminormSq s b u)) ∧
    (∃ C₂ : ℝ, 0 < C₂ ∧ ∀ {q : ℕ} (u : L2Form n q),
      ENNReal.ofReal (‖u‖ ^ 2) + logGagliardoSeminormSq s b u ≤
        ENNReal.ofReal C₂ * sobolevNormSq s b u) :=
  ⟨lem_10_1_1 hn s b hs hb, lem_10_1_2 hn s b hs hb⟩

end CConvexGromov.Paper
