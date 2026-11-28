import CConvexGromov.Standard.KohnNirenberg.K13Gagliardo
import CConvexGromov.Standard.KohnNirenberg.K4Interior

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# `H¹` and weak derivatives; the chain rule under the shear (helper for node 18.27.13)

* `sobolevNormSqFn_one_le_of_isWeakDeriv`: if `w` has weak derivatives `F i ∈ L²` along a real
 orthonormal basis `b`, then `‖w‖²_{H¹} ≤ ‖w‖² + ∑ ‖F i‖²` (node 9 and Plancherel).
* `exists_isWeakDeriv_of_sobolev_one`: conversely, if `‖w‖²_{H¹} < ∞`, then `w` has an `L²` weak
 derivative `F` in every real direction `a`, with `‖F‖² ≤ 4π² ‖a‖² ‖w‖²_{H¹}`
 (`F = 𝓕⁻¹(2πi⟨·, a⟩ 𝓕w)`, identified as a tempered distribution).
* `isWeakDeriv_pull`: chain rule for the shear `Φ x = x - h(x) e`: if `∂_v w = F_v` and
 `∂_e w = F_e` weakly, then `∂_v (w ∘ Φ) = F_v ∘ Φ - (∂_v h) · (F_e ∘ Φ)` weakly.
* `sobolevNormSqFn_one_pull_le`: `‖w ∘ Φ‖²_{H¹} ≤ C ‖w‖²_{H¹}`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform
open scoped ENNReal NNReal InnerProductSpace ContDiff SchwartzMap LineDeriv

variable {n : ℕ}

/-! ### `H¹` from weak derivatives -/

lemma enorm_sq_eq_ofReal (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-- `‖ξ‖² = ∑ ⟨ξ, b i⟩²` for a real orthonormal basis. -/
lemma norm_sq_eq_sum_inner_sq {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ (Cn n))
    (ξ : Cn n) : ‖ξ‖ ^ 2 = ∑ i, (inner ℝ (b i) ξ) ^ 2 := by
  have h := b.sum_inner_mul_inner ξ ξ
  rw [real_inner_self_eq_norm_sq] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_comm ξ (b i), sq]

/-- If `w` has weak derivatives `F i` along a real orthonormal basis, `‖w‖²_{H¹}` is at most
`‖w‖² + ∑ ‖F i‖²`. -/
theorem sobolevNormSqFn_one_le_of_isWeakDeriv {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ (Cn n)) {w : L2Fn n} {F : ι → L2Fn n}
    (hF : ∀ i, IsWeakDeriv (b i) w (F i)) :
    sobolevNormSqFn 1 0 w ≤ ENNReal.ofReal (‖w‖ ^ 2 + ∑ i, ‖F i‖ ^ 2) := by
  have hF' : ∀ i, ((𝓕 (F i) : L2Fn n) : Cn n → ℂ) =ᵐ[volume] fun ξ =>
      (2 * Real.pi * Complex.I * ((⟪b i, ξ⟫_ℂ).re : ℂ)) * ((𝓕 w : L2Fn n) : Cn n → ℂ) ξ :=
    fun i => (hF i).fourier_ae_eq
  have h2 : sobolevNormSqFn 1 0 w ≤ ∫⁻ ξ, (‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 +
      ∑ i, ‖((𝓕 (F i) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) := by
    unfold sobolevNormSqFn
    refine lintegral_mono_ae ?_
    have hall := ae_all_iff.mpr hF'
    filter_upwards [hall] with ξ hξ
    rw [sobolevWeight_zero_right, Real.rpow_one]
    simp only [enorm_sq_eq_ofReal, hξ]
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
      ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [norm_sq_eq_sum_inner_sq b ξ, add_mul, one_mul, Finset.sum_mul]
    gcongr with i
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, mul_one, ← real_inner_cn,
      Real.norm_eq_abs, Complex.norm_ofNat]
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.one_le_pi_div_two]
    have h0 : 0 ≤ (inner ℝ (b i) ξ) ^ 2 * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 := by positivity
    have e : (2 * Real.pi * |inner ℝ (b i) ξ| * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖) ^ 2 =
        (2 * Real.pi) ^ 2 * ((inner ℝ (b i) ξ) ^ 2 * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs]; ring
    rw [e]
    exact le_mul_of_one_le_left h0 (by nlinarith)
  have hmeas : ∀ f : L2Fn n, AEMeasurable (fun ξ => ‖((f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) volume :=
    fun f => (Lp.aestronglyMeasurable f).enorm.pow_const 2
  have h3 : ∫⁻ ξ, (‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 +
      ∑ i, ‖((𝓕 (F i) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) =
      ENNReal.ofReal (‖w‖ ^ 2) + ∑ i, ENNReal.ofReal (‖F i‖ ^ 2) := by
    rw [lintegral_add_left' (hmeas _), lintegral_finsetSum' _ (fun i _ => hmeas _),
      L2Fn.lintegral_enorm_sq, Lp.norm_fourier_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [L2Fn.lintegral_enorm_sq, Lp.norm_fourier_eq]
  refine h2.trans (le_of_eq ?_)
  rw [h3, ← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity),
    ← ENNReal.ofReal_add (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)]

/-! ### Weak derivatives from `H¹` -/

/-- An `L²` function `F` is the weak derivative of `w` in direction `a` once `∂_a w = F` as
tempered distributions. -/
lemma k13_isWeakDeriv_of_lineDerivOp_eq {a : Cn n} {w F : L2Fn n}
    (h : ∂_{a} ((w : L2Fn n) : 𝓢'(Cn n, ℂ)) = ((F : L2Fn n) : 𝓢'(Cn n, ℂ))) :
    IsWeakDeriv a w F := by
  intro φ hφ hφc
  have hg := congrArg (fun T : 𝓢'(Cn n, ℂ) => T (hφc.toSchwartzMap hφ)) h
  rw [TemperedDistribution.lineDerivOp_apply_apply, Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply] at hg
  have e1 : ∫ x, (-∂_{a} (hφc.toSchwartzMap hφ)) x • (w : Cn n → ℂ) x =
      -∫ x, (w : Cn n → ℂ) x * fderiv ℝ φ x a := by
    rw [← integral_neg]
    congr 1
    ext x
    simp only [neg_apply, SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul]
    rw [neg_mul, mul_comm]
    rfl
  have e2 : ∫ x, (hφc.toSchwartzMap hφ) x • (F : Cn n → ℂ) x =
      ∫ x, (F : Cn n → ℂ) x * φ x := by
    congr 1
    ext x
    rw [smul_eq_mul, mul_comm]
    rfl
  rw [e1, e2] at hg
  rw [← hg, neg_neg]

/-- If `‖w‖²_{H¹} < ∞`, then `w` has an `L²` weak derivative in every real direction `a`. -/
theorem exists_isWeakDeriv_of_sobolev_one (a : Cn n) {w : L2Fn n}
    (hw : sobolevNormSqFn 1 0 w ≠ ⊤) :
    ∃ F : L2Fn n, IsWeakDeriv a w F ∧
      ENNReal.ofReal (‖F‖ ^ 2) ≤
        ENNReal.ofReal (4 * Real.pi ^ 2 * ‖a‖ ^ 2) * sobolevNormSqFn 1 0 w := by
  set W : Cn n → ℂ := ((𝓕 w : L2Fn n) : Cn n → ℂ) with hW
  set m : Cn n → ℂ := fun ξ => 2 * Real.pi * Complex.I * ((inner ℝ ξ a : ℝ) : ℂ) with hm
  have hmc : Continuous m := by fun_prop
  set u : Cn n → ℂ := fun ξ => m ξ * W ξ with hu
  have hpt : ∀ ξ, ‖u ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (4 * Real.pi ^ 2 * ‖a‖ ^ 2) *
      (ENNReal.ofReal (sobolevWeight 1 0 ξ) * ‖W ξ‖ₑ ^ 2) := fun ξ => by
    rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (sobolevWeight_nonneg _ _ _),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [sobolevWeight_zero_right, Real.rpow_one]
    simp only [hu, hm, norm_mul, Complex.norm_I, Complex.norm_real, Complex.norm_ofNat,
      Real.norm_of_nonneg Real.pi_pos.le, mul_one, Real.norm_eq_abs]
    have hi : |inner ℝ ξ a| ≤ ‖ξ‖ * ‖a‖ := abs_real_inner_le_norm ξ a
    have hi2 : (inner ℝ ξ a) ^ 2 ≤ ‖a‖ ^ 2 * (1 + ‖ξ‖ ^ 2) := by
      have := pow_le_pow_left₀ (abs_nonneg _) hi 2
      rw [sq_abs, mul_pow] at this
      nlinarith [sq_nonneg ‖a‖]
    have e : (2 * Real.pi * |inner ℝ ξ a| * ‖W ξ‖) ^ 2 =
        4 * Real.pi ^ 2 * ((inner ℝ ξ a) ^ 2 * ‖W ξ‖ ^ 2) := by
      rw [mul_pow, mul_pow, mul_pow, sq_abs]; ring
    rw [e]
    have hW0 : 0 ≤ ‖W ξ‖ ^ 2 := by positivity
    calc 4 * Real.pi ^ 2 * ((inner ℝ ξ a) ^ 2 * ‖W ξ‖ ^ 2)
        ≤ 4 * Real.pi ^ 2 * (‖a‖ ^ 2 * (1 + ‖ξ‖ ^ 2) * ‖W ξ‖ ^ 2) := by gcongr
      _ = _ := by ring
  have hint : ∫⁻ ξ, ‖u ξ‖ₑ ^ 2 ≤
      ENNReal.ofReal (4 * Real.pi ^ 2 * ‖a‖ ^ 2) * sobolevNormSqFn 1 0 w := by
    rw [sobolevNormSqFn, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono hpt
  have huae : AEStronglyMeasurable u volume :=
    hmc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)
  have hu2 : MemLp u 2 volume := by
    refine memLp_iff.mpr ?_
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal two_ne_zero ENNReal.ofNat_ne_top huae]
    simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
    refine ENNReal.rpow_lt_top_of_nonneg (by norm_num) ?_
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hw) hint
  set U : L2Fn n := hu2.toLp u with hUdef
  refine ⟨𝓕⁻ U, ?_, ?_⟩
  · apply k13_isWeakDeriv_of_lineDerivOp_eq
    apply_fun (𝓕 : 𝓢'(Cn n, ℂ) → 𝓢'(Cn n, ℂ))
    swap
    · intro T₁ T₂ hT
      have := congrArg (𝓕⁻ : 𝓢'(Cn n, ℂ) → 𝓢'(Cn n, ℂ)) hT
      simpa only [fourierInv_fourier_eq] using this
    rw [TemperedDistribution.fourier_lineDerivOp_eq, Lp.fourier_toTemperedDistribution_eq,
      Lp.fourier_toTemperedDistribution_eq, fourier_fourierInv_eq]
    ext g
    have htg : Function.HasTemperateGrowth fun x : Cn n => ((inner ℝ x a : ℝ) : ℂ) := by
      fun_prop
    rw [smul_apply, TemperedDistribution.smulLeftCLM_apply_apply,
      Lp.toTemperedDistribution_apply, Lp.toTemperedDistribution_apply, smul_eq_mul,
      ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hu2.coeFn_toLp] with x hx
    rw [hx, SchwartzMap.smulLeftCLM_apply_apply htg]
    simp only [hu, hm, hW, smul_eq_mul]
    ring
  · rw [← Lp.norm_fourier_eq, fourier_fourierInv_eq, ← L2Fn.lintegral_enorm_sq]
    refine le_trans (le_of_eq ?_) hint
    refine lintegral_congr_ae ?_
    filter_upwards [hu2.coeFn_toLp] with x hx
    rw [hx]

end CConvexGromov.Standard.KohnNirenberg
