import CConvexGromov.Standard.KohnNirenberg.K25Weak
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The Fourier side of the reflected equation (helper for node 18.27.25)

* `fourier_normal_eq`: if `∫ U ∂_e φ = -(∫ F₀ φ) + ∑_j ∫ F_j ∂_{v_j} φ` for all Schwartz `φ`,
 then `2πi⟨ξ,e⟩ 𝓕U = 𝓕F₀ + ∑_j 2πi⟨ξ,v_j⟩ 𝓕F_j` a.e. (in tempered distributions; the terms
 `∂_{v_j} F_j` need not be in `L²`).
* `lintegral_normal_le`: then `∫ ⟨ξ,e⟩² (1+|ξ'|²)^{s-1} |𝓕U|² ≤ 2‖F₀‖² + ∑_j 2m‖v_j‖² |||F_j|||_s²`
 for `s ≤ 1` and `v_j ⊥ e`.
* `tanNormSq_add_le`, `tanNormSq_sub_le`: `|||u ± w|||² ≤ 2|||u|||² + 2|||w|||²`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform Filter Topology
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap LineDeriv

variable {n : ℕ}

lemma k25_enorm_sq (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]

lemma measurable_tanWeight (e : Cn n) (s : ℝ) : Measurable (tanWeight e s) := by
  have hc : Continuous fun ξ : Cn n => 1 + ‖tanPart e ξ‖ ^ 2 :=
    continuous_const.add ((continuous_tanPart e).norm.pow 2)
  exact hc.measurable.pow_const _

lemma aemeasurable_weighted (e : Cn n) (s : ℝ) (w : L2Fn n) :
    AEMeasurable (fun ξ => ENNReal.ofReal (tanWeight e s ξ) *
      ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) volume :=
  (measurable_tanWeight e s).ennreal_ofReal.aemeasurable.mul
    ((Lp.aestronglyMeasurable _).enorm.pow_const 2)

lemma tanNormSq_zero (e : Cn n) (s : ℝ) : tanNormSq e s 0 = 0 := by
  unfold tanNormSq
  have h : (𝓕 (0 : L2Fn n) : L2Fn n) = 0 := map_zero (Lp.fourierTransformₗᵢ (Cn n) ℂ)
  rw [h]
  have h2 : (fun ξ => ENNReal.ofReal (tanWeight e s ξ) * ‖((0 : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2)
      =ᵐ[volume] fun _ => 0 :=
    (Lp.coeFn_zero ℂ 2 (MeasureSpace.volume (α := Cn n))).mono fun ξ hξ => by simp [hξ]
  rw [lintegral_congr_ae h2, lintegral_zero]

lemma enorm_add_sq_le (a c : ℂ) : ‖a + c‖ₑ ^ 2 ≤ 2 * ‖a‖ₑ ^ 2 + 2 * ‖c‖ₑ ^ 2 := by
  have h : ‖a + c‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2 := by
    nlinarith [norm_add_le a c, norm_nonneg (a + c), norm_nonneg a, norm_nonneg c,
      sq_nonneg (‖a‖ - ‖c‖)]
  rw [k25_enorm_sq, k25_enorm_sq, k25_enorm_sq]
  calc ENNReal.ofReal (‖a + c‖ ^ 2) ≤ ENNReal.ofReal (2 * ‖a‖ ^ 2 + 2 * ‖c‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal (‖a‖ ^ 2) + 2 * ENNReal.ofReal (‖c‖ ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num)]
        norm_num

lemma tanNormSq_le_of_ae {e : Cn n} {s : ℝ} {u w z : L2Fn n}
    (h : ((𝓕 z : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun ξ => ((𝓕 u : L2Fn n) : Cn n → ℂ) ξ + ((𝓕 w : L2Fn n) : Cn n → ℂ) ξ) :
    tanNormSq e s z ≤ 2 * tanNormSq e s u + 2 * tanNormSq e s w := by
  unfold tanNormSq
  calc ∫⁻ ξ, ENNReal.ofReal (tanWeight e s ξ) * ‖((𝓕 z : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
      ≤ ∫⁻ ξ, 2 * (ENNReal.ofReal (tanWeight e s ξ) * ‖((𝓕 u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) +
          2 * (ENNReal.ofReal (tanWeight e s ξ) * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) := by
        refine lintegral_mono_ae (h.mono fun ξ hξ => ?_)
        rw [hξ]
        calc ENNReal.ofReal (tanWeight e s ξ) *
              ‖((𝓕 u : L2Fn n) : Cn n → ℂ) ξ + ((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
            ≤ ENNReal.ofReal (tanWeight e s ξ) * (2 * ‖((𝓕 u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 +
                2 * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) := by
              gcongr; exact enorm_add_sq_le _ _
          _ = _ := by ring
    _ = _ := by
        rw [lintegral_add_left' ((aemeasurable_weighted e s u).const_mul 2),
          lintegral_const_mul' _ _ (by norm_num), lintegral_const_mul' _ _ (by norm_num)]

lemma tanNormSq_add_le (e : Cn n) (s : ℝ) (u w : L2Fn n) :
    tanNormSq e s (u + w) ≤ 2 * tanNormSq e s u + 2 * tanNormSq e s w := by
  refine tanNormSq_le_of_ae ?_
  have h : (𝓕 (u + w) : L2Fn n) = 𝓕 u + 𝓕 w := map_add (Lp.fourierTransformₗᵢ (Cn n) ℂ) u w
  rw [h]
  exact Lp.coeFn_add _ _

lemma tanNormSq_neg (e : Cn n) (s : ℝ) (w : L2Fn n) : tanNormSq e s (-w) = tanNormSq e s w := by
  unfold tanNormSq
  have h : (𝓕 (-w) : L2Fn n) = -𝓕 w := map_neg (Lp.fourierTransformₗᵢ (Cn n) ℂ) w
  rw [h]
  refine lintegral_congr_ae ((Lp.coeFn_neg (𝓕 w : L2Fn n)).mono fun ξ hξ => ?_)
  simp only [hξ, Pi.neg_apply, enorm_neg]

lemma tanNormSq_sub_le (e : Cn n) (s : ℝ) (u w : L2Fn n) :
    tanNormSq e s (u - w) ≤ 2 * tanNormSq e s u + 2 * tanNormSq e s w := by
  rw [sub_eq_add_neg, ← tanNormSq_neg e s w]
  exact tanNormSq_add_le e s u (-w)

/-- The Fourier transform of the equation `∂_e U = F₀ + ∑_j ∂_{v_j} F_j`. -/
theorem fourier_normal_eq {e : Cn n} {m : ℕ} (v : Fin m → Cn n) (U F₀ : L2Fn n)
    (F : Fin m → L2Fn n)
    (h : ∀ φ : 𝓢(Cn n, ℂ), ∫ x, (U : Cn n → ℂ) x * fderiv ℝ φ x e =
      -(∫ x, (F₀ : Cn n → ℂ) x * φ x) +
        ∑ j, ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x (v j)) :
    (fun ξ => (2 * Real.pi * Complex.I * (inner ℝ ξ e : ℂ)) * ((𝓕 U : L2Fn n) : Cn n → ℂ) ξ)
      =ᵐ[volume] fun ξ => ((𝓕 F₀ : L2Fn n) : Cn n → ℂ) ξ +
        ∑ j, (2 * Real.pi * Complex.I * (inner ℝ ξ (v j) : ℂ)) *
          ((𝓕 (F j) : L2Fn n) : Cn n → ℂ) ξ := by
  -- the equation in `𝓢'`
  have hD : ∂_{e} ((U : L2Fn n) : 𝓢'(Cn n, ℂ)) =
      ((F₀ : L2Fn n) : 𝓢'(Cn n, ℂ)) + ∑ j, ∂_{v j} ((F j : L2Fn n) : 𝓢'(Cn n, ℂ)) := by
    ext ψ
    have hF₀ψ : ((F₀ : L2Fn n) : 𝓢'(Cn n, ℂ)) ψ = ∫ x, (F₀ : Cn n → ℂ) x * ψ x := by
      rw [Lp.toTemperedDistribution_apply]
      congr 1
      ext x
      simp [mul_comm]
    have hsum : (∑ j, ∂_{v j} ((F j : L2Fn n) : 𝓢'(Cn n, ℂ))) ψ =
        ∑ j, -∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ ψ x (v j) := by
      have h1 : (∑ j, ∂_{v j} ((F j : L2Fn n) : 𝓢'(Cn n, ℂ))) ψ =
          ∑ j, (∂_{v j} ((F j : L2Fn n) : 𝓢'(Cn n, ℂ))) ψ := by simp
      rw [h1]
      simp only [TemperedDistribution.lineDerivOp_apply_apply,
        toTemperedDistribution_neg_lineDeriv]
    have hadd : (((F₀ : L2Fn n) : 𝓢'(Cn n, ℂ)) + ∑ j, ∂_{v j} ((F j : L2Fn n) : 𝓢'(Cn n, ℂ))) ψ =
        ((F₀ : L2Fn n) : 𝓢'(Cn n, ℂ)) ψ + (∑ j, ∂_{v j} ((F j : L2Fn n) : 𝓢'(Cn n, ℂ))) ψ := rfl
    rw [hadd, hsum, hF₀ψ, TemperedDistribution.lineDerivOp_apply_apply,
      toTemperedDistribution_neg_lineDeriv, h ψ, Finset.sum_neg_distrib]
    ring
  have hF := congrArg 𝓕 hD
  rw [FourierTransform.fourier_add, FourierTransform.fourier_sum,
    TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
    Lp.fourier_toTemperedDistribution_eq] at hF
  simp only [TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq] at hF
  have hm : ∀ a : Cn n, Continuous fun ξ : Cn n => (2 * Real.pi * Complex.I * (inner ℝ ξ a : ℂ)) :=
    fun a => by fun_prop
  have hloc : ∀ (u : L2Fn n) (a : Cn n), LocallyIntegrable
      (fun ξ => (2 * Real.pi * Complex.I * (inner ℝ ξ a : ℂ)) * (u : Cn n → ℂ) ξ) volume :=
    fun u a => (((Lp.memLp u).locallyIntegrable (by norm_num)).mul_continuous (hm a)).congr
      (Filter.Eventually.of_forall fun ξ => mul_comm _ _)
  have hint : ∀ (u : L2Fn n) (a : Cn n) (g : Cn n → ℝ), ContDiff ℝ ∞ g → HasCompactSupport g →
      Integrable (fun ξ => g ξ • ((2 * Real.pi * Complex.I * (inner ℝ ξ a : ℂ)) *
        (u : Cn n → ℂ) ξ)) volume := by
    intro u a g hg hgc
    have hφc : Continuous fun ξ : Cn n => (g ξ : ℂ) * (2 * Real.pi * Complex.I * (inner ℝ ξ a : ℂ)) :=
      (Complex.continuous_ofReal.comp hg.continuous).mul (hm a)
    have hφs : HasCompactSupport fun ξ : Cn n =>
        (g ξ : ℂ) * (2 * Real.pi * Complex.I * (inner ℝ ξ a : ℂ)) :=
      (hgc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero).mul_right
    refine (integrable_l2Fn_mul_compactSupport u hφc hφs).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Complex.real_smul]
    ring
  refine ae_eq_of_integral_contDiff_smul_eq (hloc (𝓕 U) e)
    (((Lp.memLp (𝓕 F₀ : L2Fn n)).locallyIntegrable (by norm_num)).add
      (locallyIntegrable_finset_sum _ fun j _ => hloc (𝓕 (F j)) (v j))) ?_
  intro g hg hgc
  have hG1 : HasCompactSupport (Complex.ofRealCLM ∘ g) := hgc.comp_left rfl
  have hG2 : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := Complex.ofRealCLM.contDiff.comp hg
  have hGF := congrArg (fun T : 𝓢'(Cn n, ℂ) => T (hG1.toSchwartzMap hG2)) hF
  have hev : ∀ (u : L2Fn n) (a : Cn n),
      ((2 * Real.pi * Complex.I) • TemperedDistribution.smulLeftCLM ℂ
        (fun x : Cn n => ((inner ℝ x a : ℝ) : ℂ)) ((u : L2Fn n) : 𝓢'(Cn n, ℂ)))
          (hG1.toSchwartzMap hG2) =
        ∫ ξ, g ξ • ((2 * Real.pi * Complex.I * (inner ℝ ξ a : ℂ)) * (u : Cn n → ℂ) ξ) := by
    intro u a
    have htg : Function.HasTemperateGrowth fun x : Cn n => ((inner ℝ x a : ℝ) : ℂ) := by
      fun_prop
    change (2 * Real.pi * Complex.I) • (TemperedDistribution.smulLeftCLM ℂ
        (fun x : Cn n => ((inner ℝ x a : ℝ) : ℂ)) ((u : L2Fn n) : 𝓢'(Cn n, ℂ))
          (hG1.toSchwartzMap hG2)) = _
    rw [TemperedDistribution.smulLeftCLM_apply_apply, Lp.toTemperedDistribution_apply,
      smul_eq_mul, ← integral_const_mul]
    congr 1
    ext ξ
    rw [SchwartzMap.smulLeftCLM_apply_apply htg, HasCompactSupport.toSchwartzMap_toFun]
    simp only [Function.comp_apply, Complex.ofRealCLM_apply, smul_eq_mul, Complex.real_smul]
    ring
  have e1 : ∀ (A S : 𝓢'(Cn n, ℂ)) (ψ : 𝓢(Cn n, ℂ)), (A + S) ψ = A ψ + S ψ :=
    fun _ _ _ => rfl
  have e2 : ∀ (T : Fin m → 𝓢'(Cn n, ℂ)) (ψ : 𝓢(Cn n, ℂ)), (∑ j, T j) ψ = ∑ j, T j ψ :=
    fun T ψ => by simp
  have hA : ((𝓕 F₀ : L2Fn n) : 𝓢'(Cn n, ℂ)) (hG1.toSchwartzMap hG2) =
      ∫ ξ, g ξ • ((𝓕 F₀ : L2Fn n) : Cn n → ℂ) ξ := by
    rw [Lp.toTemperedDistribution_apply]
    congr 1
  rw [hev, e1, e2, hA] at hGF
  simp only [hev] at hGF
  have hint0 : Integrable (fun ξ => g ξ • ((𝓕 F₀ : L2Fn n) : Cn n → ℂ) ξ) volume := by
    refine (integrable_l2Fn_mul_compactSupport (𝓕 F₀) (Complex.continuous_ofReal.comp hg.continuous)
      (hgc.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero)).congr
      (Filter.Eventually.of_forall fun ξ => ?_)
    simp only [Function.comp_apply, Complex.real_smul]
    ring
  rw [hGF, ← integral_finset_sum _ (fun j _ => hint (𝓕 (F j)) (v j) g hg hgc),
    ← integral_add hint0 (integrable_finset_sum _ fun j _ => hint (𝓕 (F j)) (v j) g hg hgc)]
  congr 1
  ext ξ
  rw [smul_add, Finset.smul_sum]

lemma inner_tanPart_of_perp {e : Cn n} (ξ : Cn n) {v : Cn n} (hv : inner ℝ v e = 0) :
    inner ℝ (tanPart e ξ) v = inner ℝ ξ v := by
  rw [tanPart, inner_sub_left, inner_smul_left, real_inner_comm v e, hv]
  simp

/-- The pointwise form of the estimate. -/
lemma normal_pointwise {e : Cn n} {s : ℝ} (hs1 : s ≤ 1) {m : ℕ} (v : Fin m → Cn n)
    (hv : ∀ j, inner ℝ (v j) e = 0) (ξ : Cn n) (X Y₀ : ℂ) (Y : Fin m → ℂ)
    (hξ : (2 * Real.pi * Complex.I * (inner ℝ ξ e : ℂ)) * X =
      Y₀ + ∑ j, (2 * Real.pi * Complex.I * (inner ℝ ξ (v j) : ℂ)) * Y j) :
    ENNReal.ofReal (inner ℝ ξ e ^ 2 * tanWeight e (s - 1) ξ) * ‖X‖ₑ ^ 2 ≤
      2 * ‖Y₀‖ₑ ^ 2 + ∑ j, ENNReal.ofReal (2 * m * ‖v j‖ ^ 2) *
        (ENNReal.ofReal (tanWeight e s ξ) * ‖Y j‖ₑ ^ 2) := by
  set a : ℝ := inner ℝ ξ e with ha
  set p : ℝ := ‖tanPart e ξ‖ ^ 2 with hp
  set W : ℝ := tanWeight e (s - 1) ξ with hW
  set Ws : ℝ := tanWeight e s ξ with hWs
  have hp0 : 0 ≤ p := by positivity
  have h1p : 0 < 1 + p := by linarith
  have hW0 : 0 ≤ W := Real.rpow_nonneg h1p.le _
  have hW1 : W ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hWs0 : 0 ≤ Ws := Real.rpow_nonneg h1p.le _
  have hWWs : W * p ≤ Ws := by
    have : Ws = W * (1 + p) := by
      rw [hWs, hW, tanWeight, tanWeight, ← hp, ← Real.rpow_add_one h1p.ne']
      ring_nf
    rw [this]
    nlinarith
  clear_value W Ws
  have hπ : (1 : ℝ) ≤ (2 * Real.pi) ^ 2 := by nlinarith [Real.pi_gt_three]
  have hπ0 : (0 : ℝ) < (2 * Real.pi) ^ 2 := by positivity
  have hnorm : ∀ r : ℝ, ‖(2 * Real.pi * Complex.I * (r : ℂ))‖ = 2 * Real.pi * |r| := by
    intro r
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    norm_num
  -- the terms `b_j`
  set b : Fin m → ℂ := fun j => (2 * Real.pi * Complex.I * (inner ℝ ξ (v j) : ℂ)) * Y j with hb
  have hbj : ∀ j, ‖b j‖ ^ 2 ≤ (2 * Real.pi) ^ 2 * (‖v j‖ ^ 2 * p) * ‖Y j‖ ^ 2 := by
    intro j
    have hr : |inner ℝ ξ (v j)| ≤ ‖tanPart e ξ‖ * ‖v j‖ := by
      rw [← inner_tanPart_of_perp ξ (hv j)]
      exact abs_real_inner_le_norm _ _
    have hr2 : inner ℝ ξ (v j) ^ 2 ≤ ‖v j‖ ^ 2 * p := by
      rw [hp, ← sq_abs]
      nlinarith [abs_nonneg (inner ℝ ξ (v j)), norm_nonneg (tanPart e ξ), norm_nonneg (v j)]
    rw [hb]
    simp only
    rw [norm_mul, hnorm, mul_pow, mul_pow, sq_abs]
    have := mul_le_mul_of_nonneg_left hr2 (sq_nonneg (2 * Real.pi))
    nlinarith [sq_nonneg ‖Y j‖]
  have hS : ‖Y₀ + ∑ j, b j‖ ^ 2 ≤ 2 * ‖Y₀‖ ^ 2 + 2 * m * ∑ j, ‖b j‖ ^ 2 := by
    have h1 : ‖Y₀ + ∑ j, b j‖ ≤ ‖Y₀‖ + ∑ j, ‖b j‖ :=
      (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
    have h2 : (∑ j, ‖b j‖) ^ 2 ≤ m * ∑ j, ‖b j‖ ^ 2 := by
      have := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun j => ‖b j‖)
      simpa using this
    have h3 : 0 ≤ ∑ j, ‖b j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
    nlinarith [norm_nonneg (Y₀ + ∑ j, b j), norm_nonneg Y₀, sq_nonneg (‖Y₀‖ - ∑ j, ‖b j‖)]
  have hL : ‖(2 * Real.pi * Complex.I * (a : ℂ)) * X‖ ^ 2 = (2 * Real.pi) ^ 2 * a ^ 2 * ‖X‖ ^ 2 := by
    rw [norm_mul, hnorm, mul_pow, mul_pow, sq_abs]
  have hmain : (2 * Real.pi) ^ 2 * a ^ 2 * ‖X‖ ^ 2 ≤
      2 * ‖Y₀‖ ^ 2 + 2 * m * ((2 * Real.pi) ^ 2 * ∑ j, ‖v j‖ ^ 2 * p * ‖Y j‖ ^ 2) := by
    rw [← hL, hξ]
    refine hS.trans ?_
    gcongr
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have := hbj j
    nlinarith
  set Q : ℝ := ∑ j, ‖v j‖ ^ 2 * p * ‖Y j‖ ^ 2 with hQ
  set Q' : ℝ := ∑ j, ‖v j‖ ^ 2 * Ws * ‖Y j‖ ^ 2 with hQ'
  have hQQ : W * Q ≤ Q' := by
    rw [hQ, hQ', Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    have h0 : 0 ≤ ‖v j‖ ^ 2 * ‖Y j‖ ^ 2 := by positivity
    nlinarith
  have hQ0 : 0 ≤ Q := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) hp0) (sq_nonneg _)
  have hQ'0 : 0 ≤ Q' := Finset.sum_nonneg fun j _ =>
    mul_nonneg (mul_nonneg (sq_nonneg _) hWs0) (sq_nonneg _)
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hreal : a ^ 2 * W * ‖X‖ ^ 2 ≤ 2 * ‖Y₀‖ ^ 2 + 2 * m * Q' := by
    have h1 : (2 * Real.pi) ^ 2 * (a ^ 2 * W * ‖X‖ ^ 2) ≤
        (2 * Real.pi) ^ 2 * (2 * ‖Y₀‖ ^ 2 + 2 * m * Q') := by
      have hWm := mul_le_mul_of_nonneg_left hmain hW0
      have hy : W * (2 * ‖Y₀‖ ^ 2) ≤ (2 * Real.pi) ^ 2 * (2 * ‖Y₀‖ ^ 2) := by
        have : 0 ≤ 2 * ‖Y₀‖ ^ 2 := by positivity
        nlinarith
      have hq : W * (2 * m * ((2 * Real.pi) ^ 2 * Q)) ≤ (2 * Real.pi) ^ 2 * (2 * m * Q') := by
        have : 0 ≤ 2 * m * (2 * Real.pi) ^ 2 := by positivity
        nlinarith
      nlinarith
    exact le_of_mul_le_mul_left h1 hπ0
  -- back to `ℝ≥0∞`
  have hlhs : ENNReal.ofReal (a ^ 2 * W) * ‖X‖ₑ ^ 2 = ENNReal.ofReal (a ^ 2 * W * ‖X‖ ^ 2) := by
    rw [k25_enorm_sq, ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg a) hW0)]
  have hrhs : 2 * ‖Y₀‖ₑ ^ 2 + ∑ j, ENNReal.ofReal (2 * m * ‖v j‖ ^ 2) *
      (ENNReal.ofReal Ws * ‖Y j‖ₑ ^ 2) = ENNReal.ofReal (2 * ‖Y₀‖ ^ 2 + 2 * m * Q') := by
    rw [ENNReal.ofReal_add (by positivity) (mul_nonneg (by positivity) hQ'0),
      ENNReal.ofReal_mul (by norm_num), hQ', Finset.mul_sum,
      ENNReal.ofReal_sum_of_nonneg (fun j _ => mul_nonneg (by positivity)
        (mul_nonneg (mul_nonneg (sq_nonneg _) hWs0) (sq_nonneg _))),
      k25_enorm_sq]
    congr 1
    · norm_num
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [k25_enorm_sq, ← ENNReal.ofReal_mul hWs0, ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      ring
  rw [hlhs, hrhs]
  exact ENNReal.ofReal_le_ofReal hreal

/-- The normal-derivative part of the `H^s` norm. -/
theorem lintegral_normal_le {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs1 : s ≤ 1) {m : ℕ}
    (v : Fin m → Cn n) (hv : ∀ j, inner ℝ (v j) e = 0) (U F₀ : L2Fn n) (F : Fin m → L2Fn n)
    (h : ∀ φ : 𝓢(Cn n, ℂ), ∫ x, (U : Cn n → ℂ) x * fderiv ℝ φ x e =
      -(∫ x, (F₀ : Cn n → ℂ) x * φ x) +
        ∑ j, ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x (v j)) :
    ∫⁻ ξ, ENNReal.ofReal (inner ℝ ξ e ^ 2 * tanWeight e (s - 1) ξ) *
        ‖((𝓕 U : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 ≤
      2 * ENNReal.ofReal (‖F₀‖ ^ 2) +
        ∑ j, ENNReal.ofReal (2 * m * ‖v j‖ ^ 2) * tanNormSq e s (F j) := by
  have hae := fourier_normal_eq v U F₀ F h
  have hpt : ∀ᵐ ξ ∂volume, ENNReal.ofReal (inner ℝ ξ e ^ 2 * tanWeight e (s - 1) ξ) *
        ‖((𝓕 U : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 ≤
      2 * ‖((𝓕 F₀ : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 +
        ∑ j, ENNReal.ofReal (2 * m * ‖v j‖ ^ 2) *
          (ENNReal.ofReal (tanWeight e s ξ) * ‖((𝓕 (F j) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) := by
    filter_upwards [hae] with ξ hξ
    exact normal_pointwise hs1 v hv ξ _ _ _ hξ
  refine (lintegral_mono_ae hpt).trans (le_of_eq ?_)
  rw [lintegral_add_left' (((Lp.aestronglyMeasurable _).enorm.pow_const 2).const_mul 2),
    lintegral_const_mul' _ _ (by norm_num),
    lintegral_finset_sum' _ (fun j _ => (aemeasurable_weighted e s (F j)).const_mul _),
    L2Fn.lintegral_enorm_sq, Lp.norm_fourier_eq]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rfl

end CConvexGromov.Standard.KohnNirenberg
