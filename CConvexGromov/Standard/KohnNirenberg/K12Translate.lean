import CConvexGromov.Foundations.Sobolev
import CConvexGromov.Foundations.API.Sobolev
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Helpers for node 18.27.12: translations on the Fourier side and a radial kernel integral

* `lintegral_enorm_sub_translate_sq`: `∫ |f(x+h) - f(x)|² dx = ∫ |e^{2πi⟨h,ξ⟩} - 1|² |𝓕f(ξ)|² dξ`.
 The construction (`translateL2`, `phaseMulL2`, `fourier_translateL2`) is copied from the
 private part of `CConvexGromov/Standard/Gagliardo.lean`, where it is not exported.
* Bounds on `|e^{2πi t} - 1|²`: `≤ (2π)² t²`, and `≥ 16 t²` for `|t| ≤ 1/2`.
* `lintegral_kernel_lt_top`: `∫ φ(h) |h|^{-(2n+2s)} dh < ∞` for `0 < s < 1` when
 `φ(h) ≤ c₁ |h|²` and `φ(h) ≤ c₂` (dyadic shells, adapted from `gagliardoMultiplier_lt_top`).
-/

namespace CConvexGromov.Standard.KohnNirenberg.K12

open CConvexGromov MeasureTheory FourierTransform
open scoped ENNReal Real InnerProductSpace


noncomputable def fourierPhase {n : ℕ} (h ξ : Cn n) : ℂ :=
  (Real.fourierChar (@inner ℝ (Cn n) _ h ξ) : ℂ)

lemma fourierPhase_zero_left {n : ℕ} (ξ : Cn n) :
    fourierPhase 0 ξ = 1 := by
  simp [fourierPhase]

lemma fourierPhase_zero_right {n : ℕ} (h : Cn n) :
    fourierPhase h 0 = 1 := by
  simp [fourierPhase]

lemma continuous_fourierPhase_uncurry {n : ℕ} :
    Continuous (fun p : Cn n × Cn n => fourierPhase p.1 p.2) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp
      (Complex.continuous_re.comp (continuous_fst.inner continuous_snd)))

lemma continuous_fourierPhase {n : ℕ} (h : Cn n) :
    Continuous (fourierPhase h) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp
      (Complex.continuous_re.comp (continuous_const.inner continuous_id)))

lemma continuous_fourierPhase_left {n : ℕ} (ξ : Cn n) :
    Continuous (fun h : Cn n => fourierPhase h ξ) :=
  continuous_subtype_val.comp
    (Real.continuous_fourierChar.comp
      (Complex.continuous_re.comp (continuous_id.inner continuous_const)))

lemma norm_fourierPhase {n : ℕ} (h ξ : Cn n) :
    ‖fourierPhase h ξ‖ = 1 :=
  Circle.norm_coe _

noncomputable def translateL2 {n : ℕ} (h : Cn n) : L2Fn n →ₗᵢ[ℂ] L2Fn n :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : Cn n => x + h) (measurePreserving_add_right volume h)

lemma coeFn_translateL2 {n : ℕ} (h : Cn n) (f : L2Fn n) :
    ((translateL2 h f : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun x : Cn n => ((f : L2Fn n) : Cn n → ℂ) (x + h) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume h)

lemma memLp_fourierPhase_mul {n : ℕ} (h : Cn n) (g : L2Fn n) :
    MemLp (fun ξ : Cn n => fourierPhase h ξ * ((g : L2Fn n) : Cn n → ℂ) ξ) 2 volume := by
  have hbound : ∀ ξ : Cn n,
      ‖fourierPhase h ξ * ((g : L2Fn n) : Cn n → ℂ) ξ‖ ≤
        1 * ‖((g : L2Fn n) : Cn n → ℂ) ξ‖ := fun ξ => by
    rw [norm_mul, norm_fourierPhase]
  exact (Lp.memLp g).of_le_mul
    ((continuous_fourierPhase h).aestronglyMeasurable.mul (Lp.aestronglyMeasurable g))
    (Filter.Eventually.of_forall hbound)

noncomputable def phaseMulL2 {n : ℕ} (h : Cn n) : L2Fn n →ₗᵢ[ℂ] L2Fn n where
  toFun g := (memLp_fourierPhase_mul h g).toLp _
  map_add' g₁ g₂ := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_fourierPhase_mul h (g₁ + g₂)).coeFn_toLp,
      Lp.coeFn_add ((memLp_fourierPhase_mul h g₁).toLp _) ((memLp_fourierPhase_mul h g₂).toLp _),
      (memLp_fourierPhase_mul h g₁).coeFn_toLp,
      (memLp_fourierPhase_mul h g₂).coeFn_toLp,
      Lp.coeFn_add g₁ g₂] with ξ h12 hadd hg1 hg2 hg12
    rw [h12, hadd, Pi.add_apply, hg1, hg2, hg12, Pi.add_apply, mul_add]
  map_smul' c g := by
    rw [Lp.ext_iff]
    filter_upwards [(memLp_fourierPhase_mul h (c • g)).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_fourierPhase_mul h g).toLp _),
      (memLp_fourierPhase_mul h g).coeFn_toLp,
      Lp.coeFn_smul c g] with ξ hcg hsmul hg hcg0
    simp only [RingHom.id_apply]
    rw [hcg, hsmul, Pi.smul_apply, hg, hcg0, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' g := by
    have hsq : ‖((memLp_fourierPhase_mul h g).toLp _ : L2Fn n)‖ ^ 2 = ‖g‖ ^ 2 := by
      rw [← ENNReal.toReal_ofReal (sq_nonneg ‖((memLp_fourierPhase_mul h g).toLp _ : L2Fn n)‖),
        ← ENNReal.toReal_ofReal (sq_nonneg ‖g‖),
        ← L2Fn.lintegral_enorm_sq, ← L2Fn.lintegral_enorm_sq]
      congr 1
      refine lintegral_congr_ae ?_
      filter_upwards [(memLp_fourierPhase_mul h g).coeFn_toLp] with ξ hξ
      have hn : ‖fourierPhase h ξ‖ₑ = 1 := by
        rw [← ofReal_norm, norm_fourierPhase, ENNReal.ofReal_one]
      rw [hξ, enorm_mul, hn, one_mul]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

lemma coeFn_phaseMulL2 {n : ℕ} (h : Cn n) (g : L2Fn n) :
    ((phaseMulL2 h g : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun ξ : Cn n => fourierPhase h ξ * ((g : L2Fn n) : Cn n → ℂ) ξ :=
  (memLp_fourierPhase_mul h g).coeFn_toLp

lemma fourier_translateL2 {n : ℕ} (h : Cn n) (f : L2Fn n) :
    (FourierTransform.fourier (translateL2 h f) : L2Fn n) =
      phaseMulL2 h (FourierTransform.fourier f : L2Fn n) := by
  let p : L2Fn n → Prop := fun g =>
    (FourierTransform.fourier (translateL2 h g) : L2Fn n) =
      phaseMulL2 h (FourierTransform.fourier g : L2Fn n)
  refine DenseRange.induction_on (p := p)
    (SchwartzMap.denseRange_toLpCLM (E := Cn n) (F := ℂ) (μ := volume) (p := 2) ENNReal.ofNat_ne_top)
    f ?_ ?_
  · refine isClosed_eq ?_ ?_
    · exact (Lp.fourierTransformₗᵢ (Cn n) ℂ).continuous.comp (translateL2 h).continuous
    · exact (phaseMulL2 h).continuous.comp (Lp.fourierTransformₗᵢ (Cn n) ℂ).continuous
  · intro φ
    dsimp only [p, SchwartzMap.toLpCLM_apply]
    let φ_h : SchwartzMap (Cn n) ℂ := φ.compSubConstCLM ℝ (-h)
    have h_trans : translateL2 h (φ.toLp 2 volume) = φ_h.toLp 2 volume := by
      rw [Lp.ext_iff]
      have h_shift : (fun x : Cn n => ((φ.toLp 2 volume : L2Fn n) : Cn n → ℂ) (x + h)) =ᵐ[volume]
          (fun x : Cn n => φ (x + h)) :=
        (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp
          (φ.coeFn_toLp 2 volume)
      filter_upwards [coeFn_translateL2 h (φ.toLp 2 volume), h_shift,
        φ_h.coeFn_toLp 2 volume] with x hx1 hx2 hx3
      rw [hx1, hx2, hx3]
      simp [φ_h, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
    rw [h_trans, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, Lp.ext_iff]
    filter_upwards [(FourierTransform.fourier φ_h).coeFn_toLp 2 volume,
      coeFn_phaseMulL2 h ((FourierTransform.fourier φ).toLp 2 volume),
      (FourierTransform.fourier φ).coeFn_toLp 2 volume] with ξ hξ1 hξ2 hξ3
    rw [hξ1, hξ2, hξ3]
    have h_comp : (φ_h : Cn n → ℂ) = (φ : Cn n → ℂ) ∘ fun x : Cn n => x + h := by
      funext x
      simp [φ_h, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
    have h_four := congr_fun (VectorFourier.fourierIntegral_comp_add_right
      Real.fourierChar volume (innerₗ (Cn n)) (φ : Cn n → ℂ) h) ξ
    change (FourierTransform.fourier (φ_h : Cn n → ℂ)) ξ =
      fourierPhase h ξ * (FourierTransform.fourier (φ : Cn n → ℂ)) ξ
    rw [h_comp]
    simpa [Real.fourier_eq, VectorFourier.fourierIntegral, fourierPhase, Circle.smul_def]
      using h_four

lemma lintegral_enorm_sub_translate_sq {n : ℕ} (h : Cn n) (f : L2Fn n) :
    (∫⁻ x : Cn n,
      ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
    ∫⁻ ξ : Cn n,
      ‖fourierPhase h ξ - 1‖ₑ ^ 2 *
        ‖((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
  have h_lhs : (∫⁻ x : Cn n,
        ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
      ∫⁻ x : Cn n, ‖((translateL2 h f - f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_translateL2 h f, Lp.coeFn_sub (translateL2 h f) f] with x hx1 hx2
    rw [hx2, Pi.sub_apply, hx1]
  have h_planch : ‖translateL2 h f - f‖ =
      ‖(FourierTransform.fourier (translateL2 h f) : L2Fn n) -
        (FourierTransform.fourier f : L2Fn n)‖ := by
    rw [← MeasureTheory.Lp.norm_fourier_eq (translateL2 h f - f),
      sub_eq_add_neg, FourierTransform.fourier_add, FourierTransform.fourier_neg,
      ← sub_eq_add_neg]
  rw [h_lhs, L2Fn.lintegral_enorm_sq, h_planch, ← L2Fn.lintegral_enorm_sq, fourier_translateL2]
  refine lintegral_congr_ae ?_
  filter_upwards [
      Lp.coeFn_sub (phaseMulL2 h (FourierTransform.fourier f)) (FourierTransform.fourier f),
      coeFn_phaseMulL2 h (FourierTransform.fourier f)] with ξ hsub hmul
  rw [hsub, Pi.sub_apply, hmul]
  have h_alg : fourierPhase h ξ * ((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ -
      ((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ =
      (fourierPhase h ξ - 1) * ((FourierTransform.fourier f : L2Fn n) : Cn n → ℂ) ξ := by ring
  rw [h_alg, enorm_mul, mul_pow]

lemma norm_fourierPhase_sub_one_sq {n : ℕ} (h ξ : Cn n) :
    ‖fourierPhase h ξ - 1‖ ^ 2 = 4 * Real.sin (Real.pi * @inner ℝ (Cn n) _ h ξ) ^ 2 := by
  have h1 : fourierPhase h ξ =
      Complex.exp (Complex.I * ((2 * Real.pi * @inner ℝ (Cn n) _ h ξ : ℝ) : ℂ)) := by
    simp only [fourierPhase, Real.fourierChar_apply, mul_comm Complex.I]
  have h2 : (2 * Real.pi * @inner ℝ (Cn n) _ h ξ) / 2 = Real.pi * @inner ℝ (Cn n) _ h ξ := by
    ring
  rw [h1, Complex.norm_exp_I_mul_ofReal_sub_one, h2, Real.norm_eq_abs, sq_abs]
  ring

lemma enorm_fourierPhase_sub_one_sq_eq_ofReal {n : ℕ} (h ξ : Cn n) :
    ‖fourierPhase h ξ - 1‖ₑ ^ 2 = ENNReal.ofReal (‖fourierPhase h ξ - 1‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

noncomputable def unitBallVol (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Cn n) 1)).toReal

lemma unitBallVol_pos (n : ℕ) : 0 < unitBallVol n :=
  ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Cn n) zero_lt_one).ne'
    measure_ball_lt_top.ne

lemma volume_ball_eq {n : ℕ} (x : Cn n) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ (2 * n) * unitBallVol n) := by
  rw [volume.addHaar_ball_of_pos x hr, finrank_real_cn,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Cn n)) (r := 1)).ne,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  rfl

lemma tsum_ofReal_mul_geom {A q : ℝ} (hA : 0 ≤ A) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    (∑' m : ℕ, ENNReal.ofReal (A * q ^ m)) = ENNReal.ofReal (A * (1 - q)⁻¹) := by
  have h1 : ∀ m : ℕ, ENNReal.ofReal (A * q ^ m) = ENNReal.ofReal A * (ENNReal.ofReal q) ^ m :=
    fun m => by rw [ENNReal.ofReal_mul hA, ENNReal.ofReal_pow hq0]
  simp_rw [h1]
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub 1 hq0, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq1),
    ← ENNReal.ofReal_mul hA]

def innerShell (n : ℕ) (k : ℕ) : Set (Cn n) :=
  {h : Cn n | (2⁻¹ : ℝ) ^ (k + 1) ≤ ‖h‖ ∧ ‖h‖ < (2⁻¹ : ℝ) ^ k}

def outerShell (n : ℕ) (k : ℕ) : Set (Cn n) :=
  {h : Cn n | (2 : ℝ) ^ k ≤ ‖h‖ ∧ ‖h‖ < (2 : ℝ) ^ (k + 1)}

lemma measurableSet_innerShell (n : ℕ) (k : ℕ) :
    MeasurableSet (innerShell n k) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

lemma measurableSet_outerShell (n : ℕ) (k : ℕ) :
    MeasurableSet (outerShell n k) :=
  (measurableSet_le measurable_const measurable_norm).inter
    (measurableSet_lt measurable_norm measurable_const)

lemma mem_iUnion_innerShell {n : ℕ} {h : Cn n}
    (hh0 : 0 < ‖h‖) (hh1 : ‖h‖ < 1) :
    h ∈ ⋃ k : ℕ, innerShell n k := by
  classical
  have hex : ∃ k : ℕ, (2⁻¹ : ℝ) ^ (k + 1) ≤ ‖h‖ := by
    refine ⟨⌈‖h‖⁻¹⌉₊, ?_⟩
    have h1 : ‖h‖⁻¹ < (((⌈‖h‖⁻¹⌉₊ + 1 : ℕ) : ℝ)) := by
      push_cast
      linarith [Nat.le_ceil ‖h‖⁻¹]
    have h2 : (((⌈‖h‖⁻¹⌉₊ + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (⌈‖h‖⁻¹⌉₊ + 1) := by
      have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (⌈‖h‖⁻¹⌉₊ + 1)
      linarith
    rw [inv_pow]
    exact inv_le_of_inv_le₀ hh0 (h1.le.trans h2)
  let k₀ : ℕ := Nat.find hex
  refine Set.mem_iUnion.mpr ⟨k₀, Nat.find_spec hex, ?_⟩
  cases hk : k₀ with
  | zero => simpa using hh1
  | succ m =>
    change Nat.find hex = m + 1 at hk
    have hm_lt : m < Nat.find hex := by omega
    exact lt_of_not_ge (Nat.find_min hex hm_lt)

lemma mem_iUnion_outerShell {n : ℕ} {h : Cn n} (hh1 : 1 ≤ ‖h‖) :
    h ∈ ⋃ k : ℕ, outerShell n k := by
  classical
  have hex : ∃ k : ℕ, ‖h‖ < (2 : ℝ) ^ (k + 1) := by
    refine ⟨⌊‖h‖⌋₊, ?_⟩
    have h1 : ‖h‖ < (((⌊‖h‖⌋₊ + 1 : ℕ) : ℝ)) := by
      push_cast
      exact Nat.lt_floor_add_one ‖h‖
    have h2 : (((⌊‖h‖⌋₊ + 1 : ℕ) : ℝ)) ≤ (2 : ℝ) ^ (⌊‖h‖⌋₊ + 1) := by
      have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) (⌊‖h‖⌋₊ + 1)
      norm_num at hbern
      push_cast
      linarith
    exact h1.trans_le h2
  let k₀ : ℕ := Nat.find hex
  refine Set.mem_iUnion.mpr ⟨k₀, ?_, Nat.find_spec hex⟩
  cases hk : k₀ with
  | zero => simpa using hh1
  | succ m =>
    change Nat.find hex = m + 1 at hk
    have hm_lt : m < Nat.find hex := by omega
    exact le_of_not_gt (Nat.find_min hex hm_lt)


/-! ### Bounds on the phase -/

lemma norm_fourierPhase_sub_one_sq_le_inner {n : ℕ} (h ξ : Cn n) :
    ‖fourierPhase h ξ - 1‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * (@inner ℝ (Cn n) _ h ξ) ^ 2 := by
  rw [norm_fourierPhase_sub_one_sq]
  set t : ℝ := @inner ℝ (Cn n) _ h ξ
  have h1 : |Real.sin (Real.pi * t)| ≤ |Real.pi * t| := Real.abs_sin_le_abs
  have hsq : Real.sin (Real.pi * t) ^ 2 ≤ (Real.pi * t) ^ 2 := by
    rw [← sq_abs (Real.sin _), ← sq_abs (Real.pi * t)]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 2
  have he : (2 * Real.pi) ^ 2 * t ^ 2 = 4 * (Real.pi * t) ^ 2 := by ring
  rw [he]
  linarith

lemma sixteen_mul_sq_le_norm_fourierPhase_sub_one_sq {n : ℕ} {h ξ : Cn n}
    (ht : |@inner ℝ (Cn n) _ h ξ| ≤ 1 / 2) :
    16 * (@inner ℝ (Cn n) _ h ξ) ^ 2 ≤ ‖fourierPhase h ξ - 1‖ ^ 2 := by
  rw [norm_fourierPhase_sub_one_sq]
  set t : ℝ := @inner ℝ (Cn n) _ h ξ
  have hx0 : 0 ≤ Real.pi * |t| := by positivity
  have hx1 : Real.pi * |t| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos]
  have hj := Real.mul_le_sin hx0 hx1
  have h2 : 2 / Real.pi * (Real.pi * |t|) = 2 * |t| := by
    field_simp
  rw [h2] at hj
  have hsq : Real.sin (Real.pi * t) ^ 2 = Real.sin (Real.pi * |t|) ^ 2 := by
    rcases abs_choice t with h | h <;> rw [h]
    rw [mul_neg, Real.sin_neg, neg_sq]
  have h3 : (2 * |t|) ^ 2 ≤ Real.sin (Real.pi * |t|) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hj 2
  have h4 : (2 * |t|) ^ 2 = 4 * t ^ 2 := by rw [mul_pow, sq_abs]; ring
  rw [hsq]
  linarith

/-! ### A radial kernel integral -/

/-- `∫ φ(h) ‖h‖^{-(2n+2s)} dh < ∞` for `0 < s < 1`, if `φ(h) ≤ c₁ ‖h‖²` and `φ(h) ≤ c₂`. -/
lemma lintegral_kernel_lt_top {n : ℕ} {s : ℝ} (hs : 0 < s ∧ s < 1) {φ : Cn n → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (h1 : ∀ h, φ h ≤ c₁ * ‖h‖ ^ 2) (h2 : ∀ h, φ h ≤ c₂) :
    ∫⁻ h : Cn n, ENNReal.ofReal (φ h) * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) < ⊤ := by
  have hs_pos : 0 < s := hs.1
  have hvol_pos : 0 < unitBallVol n := unitBallVol_pos n
  set α : ℝ := 2 * (n : ℝ) + 2 * s
  have hα_pos : 0 < α := by dsimp [α]; positivity
  let g : Cn n → ℝ≥0∞ := fun h => ENNReal.ofReal (φ h) * ENNReal.ofReal (‖h‖ ^ (-α))
  let S₀ : Set (Cn n) := {h : Cn n | 0 < ‖h‖}
  have hS₀_meas : MeasurableSet S₀ := measurableSet_lt measurable_const measurable_norm
  have h_compl : ∫⁻ h in S₀ᶜ, g h = 0 := by
    have hae : ∀ h ∈ S₀ᶜ, g h = 0 := by
      intro h hh
      have hh0 : h = 0 := norm_le_zero_iff.mp (not_lt.mp hh)
      have hφ : φ h ≤ 0 := by
        have := h1 h
        rw [hh0, norm_zero] at this
        rw [hh0]; simpa using this
      simp [g, ENNReal.ofReal_of_nonpos hφ]
    rw [setLIntegral_congr_fun hS₀_meas.compl hae]
    simp
  have h_eq_S₀ : (∫⁻ h : Cn n, g h) = ∫⁻ h in S₀, g h := by
    have hsplit := lintegral_add_compl (μ := volume (α := Cn n)) g hS₀_meas
    rw [h_compl, add_zero] at hsplit
    exact hsplit.symm
  have h_sub : S₀ ⊆ (⋃ k : ℕ, innerShell n k) ∪ (⋃ k : ℕ, outerShell n k) := by
    intro h hh
    by_cases hh1 : ‖h‖ < 1
    · exact Set.mem_union_left _ (mem_iUnion_innerShell hh hh1)
    · exact Set.mem_union_right _ (mem_iUnion_outerShell (not_lt.mp hh1))
  let A₁ : ℝ := (2 : ℝ) ^ α * unitBallVol n * c₁
  let q₁ : ℝ := (2 : ℝ) ^ (-2 * (1 - s))
  have hq₁_pos : 0 < q₁ := Real.rpow_pos_of_pos zero_lt_two _
  have hq₁_lt : q₁ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hs.2])
  have h_inner_shell : ∀ k : ℕ,
      (∫⁻ h in innerShell n k, g h) ≤ ENNReal.ofReal (A₁ * q₁ ^ k) := by
    intro k
    have h_pt : ∀ h ∈ innerShell n k,
        g h ≤ ENNReal.ofReal (c₁ * ((2⁻¹ : ℝ) ^ k) ^ 2 *
          (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) := by
      intro h hh
      have hk1_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 1) := by positivity
      have hh_pos : 0 < ‖h‖ := lt_of_lt_of_le hk1_pos hh.1
      have h_ph : φ h ≤ c₁ * ((2⁻¹ : ℝ) ^ k) ^ 2 :=
        (h1 h).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg h) hh.2.le 2) hc₁)
      have h_pow : ‖h‖ ^ (-α) ≤ (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) := by
        have h1 : ((2⁻¹ : ℝ) ^ (k + 1)) ^ α ≤ ‖h‖ ^ α :=
          Real.rpow_le_rpow hk1_pos.le hh.1 hα_pos.le
        have h2 : (‖h‖ ^ α)⁻¹ ≤ (((2⁻¹ : ℝ) ^ (k + 1)) ^ α)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hk1_pos α) h1
        have h3 : (((2⁻¹ : ℝ) ^ (k + 1)) ^ α)⁻¹ = (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) := by
          rw [inv_pow, Real.inv_rpow (by positivity), inv_inv, ← Real.rpow_natCast,
            ← Real.rpow_mul zero_le_two]
        rw [Real.rpow_neg hh_pos.le, ← h3]
        exact h2
      dsimp only [g]
      rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg hh_pos.le _)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul h_ph h_pow (Real.rpow_nonneg hh_pos.le _) (by positivity))
    have h_vol : volume (innerShell n k) ≤
        ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (2 * n) * unitBallVol n) := by
      have hsub : innerShell n k ⊆ Metric.ball (0 : Cn n) ((2⁻¹ : ℝ) ^ k) := fun h hh => by
        rw [Metric.mem_ball, dist_zero_right]; exact hh.2
      exact (measure_mono hsub).trans (volume_ball_eq (0 : Cn n) (by positivity)).le
    calc (∫⁻ h in innerShell n k, g h)
        ≤ ∫⁻ _ in innerShell n k,
            ENNReal.ofReal (c₁ * ((2⁻¹ : ℝ) ^ k) ^ 2 *
              (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) :=
          setLIntegral_mono' (measurableSet_innerShell n k) h_pt
      _ ≤ ENNReal.ofReal (c₁ * ((2⁻¹ : ℝ) ^ k) ^ 2 *
              (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α)) *
            ENNReal.ofReal (((2⁻¹ : ℝ) ^ k) ^ (2 * n) * unitBallVol n) := by
          rw [setLIntegral_const]; gcongr
      _ = ENNReal.ofReal (A₁ * q₁ ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h_exp : ((2⁻¹ : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) *
              ((2⁻¹ : ℝ) ^ k) ^ (2 * n) = (2 : ℝ) ^ α * q₁ ^ k := by
            have hi1 : ((2⁻¹ : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (-(((k * 2 : ℕ) : ℝ))) := by
              rw [← pow_mul, inv_pow, ← Real.rpow_natCast, Real.rpow_neg zero_le_two]
            have hi2 : ((2⁻¹ : ℝ) ^ k) ^ (2 * n) = (2 : ℝ) ^ (-(((k * (2 * n) : ℕ) : ℝ))) := by
              rw [← pow_mul, inv_pow, ← Real.rpow_natCast, Real.rpow_neg zero_le_two]
            have hqk : q₁ ^ k = (2 : ℝ) ^ (-2 * (1 - s) * (k : ℝ)) := by
              dsimp [q₁]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            rw [hi1, hi2, hqk, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two,
              ← Real.rpow_add zero_lt_two]
            congr 1; push_cast; dsimp [α]; ring
          calc c₁ * ((2⁻¹ : ℝ) ^ k) ^ 2 *
                  (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) * (((2⁻¹ : ℝ) ^ k) ^ (2 * n) * unitBallVol n)
              = (((2⁻¹ : ℝ) ^ k) ^ 2 * (2 : ℝ) ^ (((k + 1 : ℕ) : ℝ) * α) *
                  ((2⁻¹ : ℝ) ^ k) ^ (2 * n)) * (unitBallVol n * c₁) := by ring
            _ = A₁ * q₁ ^ k := by rw [h_exp]; dsimp [A₁]; ring
  let A₂ : ℝ := (2 : ℝ) ^ (2 * (n : ℝ)) * unitBallVol n * c₂
  let q₂ : ℝ := (2 : ℝ) ^ (-2 * s)
  have hq₂_pos : 0 < q₂ := Real.rpow_pos_of_pos zero_lt_two _
  have hq₂_lt : q₂ < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hs.1])
  have h_outer_shell : ∀ k : ℕ,
      (∫⁻ h in outerShell n k, g h) ≤ ENNReal.ofReal (A₂ * q₂ ^ k) := by
    intro k
    have h_pt : ∀ h ∈ outerShell n k,
        g h ≤ ENNReal.ofReal (c₂ * (2 : ℝ) ^ (-((k : ℝ) * α))) := by
      intro h hh
      have hk_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hh_pos : 0 < ‖h‖ := lt_of_lt_of_le hk_pos hh.1
      have h_pow : ‖h‖ ^ (-α) ≤ (2 : ℝ) ^ (-((k : ℝ) * α)) := by
        have h1 : ((2 : ℝ) ^ k) ^ α ≤ ‖h‖ ^ α :=
          Real.rpow_le_rpow hk_pos.le hh.1 hα_pos.le
        have h2 : (‖h‖ ^ α)⁻¹ ≤ (((2 : ℝ) ^ k) ^ α)⁻¹ :=
          inv_anti₀ (Real.rpow_pos_of_pos hk_pos α) h1
        have h3 : (((2 : ℝ) ^ k) ^ α)⁻¹ = (2 : ℝ) ^ (-((k : ℝ) * α)) := by
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul zero_le_two,
            ← Real.rpow_neg zero_le_two]
        rw [Real.rpow_neg hh_pos.le, ← h3]
        exact h2
      dsimp only [g]
      rw [← ENNReal.ofReal_mul' (Real.rpow_nonneg hh_pos.le _)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul (h2 h) h_pow (Real.rpow_nonneg hh_pos.le _) hc₂)
    have h_vol : volume (outerShell n k) ≤
        ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (2 * n) * unitBallVol n) := by
      have hsub : outerShell n k ⊆ Metric.ball (0 : Cn n) ((2 : ℝ) ^ (k + 1)) := fun h hh => by
        rw [Metric.mem_ball, dist_zero_right]; exact hh.2
      exact (measure_mono hsub).trans (volume_ball_eq (0 : Cn n) (by positivity)).le
    calc (∫⁻ h in outerShell n k, g h)
        ≤ ∫⁻ _ in outerShell n k, ENNReal.ofReal (c₂ * (2 : ℝ) ^ (-((k : ℝ) * α))) :=
          setLIntegral_mono' (measurableSet_outerShell n k) h_pt
      _ ≤ ENNReal.ofReal (c₂ * (2 : ℝ) ^ (-((k : ℝ) * α))) *
            ENNReal.ofReal (((2 : ℝ) ^ (k + 1)) ^ (2 * n) * unitBallVol n) := by
          rw [setLIntegral_const]; gcongr
      _ = ENNReal.ofReal (A₂ * q₂ ^ k) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h_exp : (2 : ℝ) ^ (-((k : ℝ) * α)) * ((2 : ℝ) ^ (k + 1)) ^ (2 * n) =
              (2 : ℝ) ^ (2 * (n : ℝ)) * q₂ ^ k := by
            have ho : ((2 : ℝ) ^ (k + 1)) ^ (2 * n) =
                (2 : ℝ) ^ ((((k + 1) * (2 * n) : ℕ) : ℝ)) := by
              rw [← pow_mul, ← Real.rpow_natCast]
            have hqk : q₂ ^ k = (2 : ℝ) ^ (-2 * s * (k : ℝ)) := by
              dsimp [q₂]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
            rw [ho, hqk, ← Real.rpow_add zero_lt_two, ← Real.rpow_add zero_lt_two]
            congr 1; push_cast; dsimp [α]; ring
          calc c₂ * (2 : ℝ) ^ (-((k : ℝ) * α)) * (((2 : ℝ) ^ (k + 1)) ^ (2 * n) * unitBallVol n)
              = ((2 : ℝ) ^ (-((k : ℝ) * α)) * ((2 : ℝ) ^ (k + 1)) ^ (2 * n)) *
                  (unitBallVol n * c₂) := by ring
            _ = A₂ * q₂ ^ k := by rw [h_exp]; dsimp [A₂]; ring
  calc (∫⁻ h : Cn n, g h)
      = ∫⁻ h in S₀, g h := h_eq_S₀
    _ ≤ ∫⁻ h in (⋃ k : ℕ, innerShell n k) ∪ (⋃ k : ℕ, outerShell n k), g h :=
        lintegral_mono' (Measure.restrict_mono h_sub le_rfl) le_rfl
    _ ≤ (∫⁻ h in ⋃ k : ℕ, innerShell n k, g h) + (∫⁻ h in ⋃ k : ℕ, outerShell n k, g h) :=
        lintegral_union_le _ _ _
    _ ≤ (∑' k : ℕ, ∫⁻ h in innerShell n k, g h) + (∑' k : ℕ, ∫⁻ h in outerShell n k, g h) :=
        add_le_add (lintegral_iUnion_le _ _) (lintegral_iUnion_le _ _)
    _ ≤ (∑' k : ℕ, ENNReal.ofReal (A₁ * q₁ ^ k)) + (∑' k : ℕ, ENNReal.ofReal (A₂ * q₂ ^ k)) :=
        add_le_add (ENNReal.tsum_le_tsum h_inner_shell) (ENNReal.tsum_le_tsum h_outer_shell)
    _ = ENNReal.ofReal (A₁ * (1 - q₁)⁻¹) + ENNReal.ofReal (A₂ * (1 - q₂)⁻¹) := by
        have hA₁_nn : 0 ≤ A₁ := by dsimp [A₁]; positivity
        have hA₂_nn : 0 ≤ A₂ := by dsimp [A₂]; positivity
        rw [tsum_ofReal_mul_geom hA₁_nn hq₁_pos.le hq₁_lt,
          tsum_ofReal_mul_geom hA₂_nn hq₂_pos.le hq₂_lt]
    _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, ENNReal.ofReal_lt_top⟩

end CConvexGromov.Standard.KohnNirenberg.K12
