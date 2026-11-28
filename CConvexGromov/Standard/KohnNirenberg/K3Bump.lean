import CConvexGromov.Standard.KohnNirenberg.K3Fourier
import CConvexGromov.Standard.KohnNirenberg.K3Forms
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Complex.OperatorNorm

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The modulated bump forms of node 18.27.3

For a bump `ψ` supported in a ball inside `D` and `a ∈ ℂⁿ`, the test function
`φ_a(x) = 𝐞 ⟪x, a⟫ ψ(x)` satisfies `|φ_a| ≤ 1`, `‖Dφ_a‖ ≤ 2π‖a‖ + sup ‖Dψ‖`,
`‖φ_a‖_{L²} = ‖ψ‖_{L²}` and `𝓕φ_a = 𝓕ψ(· - a)`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform Filter Topology
open scoped ENNReal InnerProductSpace ContDiff Real

variable {n : ℕ}

lemma k3Char_eq (a x : Cn n) :
    k3Char a x = Complex.exp (((2 * π * ⟪x, a⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
  unfold k3Char
  rw [Real.fourierChar_apply]

lemma k3_norm_char (a x : Cn n) : ‖k3Char a x‖ = 1 := by
  unfold k3Char
  exact Circle.norm_coe _

lemma k3_hasFDerivAt_char (a x : Cn n) :
    HasFDerivAt (k3Char a)
      (k3Char a x • (Complex.I • (Complex.ofRealCLM.comp ((2 * π) • innerSL ℝ a)))) x := by
  have hL : HasFDerivAt (fun y : Cn n => 2 * π * ⟪y, a⟫_ℝ) ((2 * π) • innerSL ℝ a) x := by
    have h1 : (fun y : Cn n => 2 * π * ⟪y, a⟫_ℝ) = fun y => ((2 * π) • innerSL ℝ a) y := by
      ext y
      simp [real_inner_comm]
    rw [h1]
    exact ContinuousLinearMap.hasFDerivAt _
  have hg : HasFDerivAt (fun y : Cn n => ((2 * π * ⟪y, a⟫_ℝ : ℝ) : ℂ) * Complex.I)
      (Complex.I • (Complex.ofRealCLM.comp ((2 * π) • innerSL ℝ a))) x := by
    have h2 := (Complex.ofRealCLM.hasFDerivAt.comp x hL).mul_const Complex.I
    convert h2 using 1
    ext v
    simp [mul_comm]
  have h3 := hg.cexp
  have h4 : k3Char a = fun y : Cn n => Complex.exp (((2 * π * ⟪y, a⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
    ext y; exact k3Char_eq a y
  rw [h4]
  convert h3 using 2

lemma k3_norm_fderiv_char_le (a x : Cn n) : ‖fderiv ℝ (k3Char a) x‖ ≤ 2 * π * ‖a‖ := by
  rw [(k3_hasFDerivAt_char a x).fderiv, norm_smul, k3_norm_char, one_mul, norm_smul,
    Complex.norm_I, one_mul]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  rw [Complex.ofRealCLM_norm, one_mul, norm_smul, innerSL_apply_norm, Real.norm_eq_abs,
    abs_of_pos (by positivity)]

lemma k3_contDiff_char (a : Cn n) : ContDiff ℝ ∞ (k3Char a) := by
  have h4 : k3Char a = fun y : Cn n => Complex.exp (((2 * π * ⟪y, a⟫_ℝ : ℝ) : ℂ) * Complex.I) := by
    ext y; exact k3Char_eq a y
  rw [h4]
  refine Complex.contDiff_exp.comp ?_
  refine ContDiff.mul ?_ contDiff_const
  refine Complex.ofRealCLM.contDiff.comp ?_
  exact contDiff_const.mul (contDiff_id.inner ℝ contDiff_const)

/-- **Node 18.27.3, core.** On a nonempty open set of `ℂⁿ`, `n ≥ 1`, a subelliptic estimate in
degree one has gain `ε ≤ 1`. The test forms are `u_a = 𝐞⟪x, a⟫ ψ(x) dz̄₁` with a fixed bump `ψ`:
`Q_D(u_a) + ‖u_a‖² ≲ 1 + |a|²`, `‖u_a‖ = ‖ψ‖`, `‖u_a‖²_{H^{-ε}} ≲ (1 + |a|²)^{-ε}`, and the
duality bound `‖u_a‖⁴ ≤ ‖u_a‖²_{H^ε(D)} ‖u_a‖²_{H^{-ε}}` gives `‖ψ‖⁴ ≲ (1 + |a|²)^{1-ε}`. -/
theorem k3_gain_le_one (hn : 1 ≤ n) (D : Set (Cn n)) (hD : IsOpen D) (hne : D.Nonempty)
    (ε : ℝ) (hsub : SubellipticEstimate D 0 ε) : ε ≤ 1 := by
  by_contra hε
  rw [not_le] at hε
  have hε0 : 0 ≤ ε := by linarith
  obtain ⟨C, hC0, hC⟩ := hsub
  obtain ⟨z₀, hz₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
  -- the bump
  let β : ContDiffBump z₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  let ψ : Cn n → ℂ := fun x => ((β x : ℝ) : ℂ)
  have hψs : ContDiff ℝ ∞ ψ := Complex.ofRealCLM.contDiff.comp β.contDiff
  have hψc : HasCompactSupport ψ :=
    β.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  set K : Set (Cn n) := Metric.closedBall z₀ (r / 2)
  have hψK : tsupport ψ ⊆ K := by
    refine (tsupport_comp_subset (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero β).trans ?_
    rw [β.tsupport_eq]
  have hKD : K ⊆ D := (Metric.closedBall_subset_ball (by linarith)).trans hball
  have hK : MeasurableSet K := measurableSet_closedBall
  have hKfin : volume K ≠ ⊤ := measure_closedBall_lt_top.ne
  have hψ1 : ∀ x, ‖ψ x‖ ≤ 1 := by
    intro x
    simp only [ψ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (β.nonneg)]
    exact β.le_one
  obtain ⟨Cψ, hCψ⟩ : ∃ Cψ, ∀ x, ‖fderiv ℝ ψ x‖ ≤ Cψ :=
    (hψs.continuous_fderiv (by simp)).bounded_above_of_compact_support (hψc.fderiv ℝ)
  have hCψ0 : 0 ≤ Cψ := (norm_nonneg _).trans (hCψ z₀)
  -- the modulated bumps
  let φ : Cn n → Cn n → ℂ := fun a x => k3Char a x * ψ x
  have hφs : ∀ a, ContDiff ℝ ∞ (φ a) := fun a => (k3_contDiff_char a).mul hψs
  have hφc : ∀ a, HasCompactSupport (φ a) := fun a => hψc.mul_left
  have hφK : ∀ a, tsupport (φ a) ⊆ K := fun a => (tsupport_mul_subset_right).trans hψK
  have hφD : ∀ a, IsTestFn D (φ a) := fun a => ⟨hφs a, hφc a, (hφK a).trans hKD⟩
  have hφ1 : ∀ a x, ‖φ a x‖ ≤ 1 := by
    intro a x
    simp only [φ]
    rw [norm_mul, k3_norm_char, one_mul]
    exact hψ1 x
  have hφM : ∀ a x, ‖fderiv ℝ (φ a) x‖ ≤ 2 * π * ‖a‖ + Cψ := by
    intro a x
    have hd := (k3_contDiff_char a).differentiable (by simp) x
    have hd2 := hψs.differentiable (by simp) x
    have hfd : fderiv ℝ (φ a) x = k3Char a x • fderiv ℝ ψ x + ψ x • fderiv ℝ (k3Char a) x :=
      fderiv_mul hd hd2
    rw [hfd]
    calc ‖k3Char a x • fderiv ℝ ψ x + ψ x • fderiv ℝ (k3Char a) x‖
        ≤ ‖k3Char a x‖ * ‖fderiv ℝ ψ x‖ + ‖ψ x‖ * ‖fderiv ℝ (k3Char a) x‖ :=
          norm_add_le_of_le (norm_smul _ _).le (norm_smul _ _).le
      _ ≤ 1 * Cψ + 1 * (2 * π * ‖a‖) := by
          rw [k3_norm_char]
          gcongr
          · exact hCψ x
          · exact hψ1 x
          · exact k3_norm_fderiv_char_le a x
      _ = 2 * π * ‖a‖ + Cψ := by ring
  -- `‖φ_a‖_{L²} = ‖ψ‖_{L²}`, and it is positive
  set P : ℝ := ‖testFnToL2 hψs.continuous hψc‖ ^ 2 with hPdef
  have hP : ∀ a, ‖testFnToL2 (hφs a).continuous (hφc a)‖ ^ 2 = P := by
    intro a
    rw [hPdef, ← L2Fn.integral_norm_sq, ← L2Fn.integral_norm_sq]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_testFnToL2 (hφs a).continuous (hφc a),
      coeFn_testFnToL2 hψs.continuous hψc] with x h1 h2
    rw [h1, h2]
    simp only [φ]
    rw [norm_mul, k3_norm_char, one_mul]
  have hPpos : 0 < P := by
    have hP' : P = ∫ x, ‖ψ x‖ ^ 2 := by
      rw [hPdef, ← L2Fn.integral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 hψs.continuous hψc] with x h1
      rw [h1]
    rw [hP']
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := z₀)
      (hψs.continuous.norm.pow 2) (hψc.norm.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)) (fun x => sq_nonneg _) ?_
    have : β z₀ = 1 := β.one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity))
    simp [ψ, this]
  -- the `H^ε` norm of `ψ`
  set H : ℝ≥0∞ := ∫⁻ ξ, ENNReal.ofReal ((1 + ‖ξ‖ ^ 2) ^ ε) * ‖𝓕 ψ ξ‖ₑ ^ 2
  have hH : H < ⊤ := k3_lintegral_weight_fourier_lt_top hψs hψc ε
  set Hr : ℝ := H.toReal
  have hHr : H = ENNReal.ofReal Hr := (ENNReal.ofReal_toReal hH.ne).symm
  have hHr0 : 0 ≤ Hr := ENNReal.toReal_nonneg
  -- constants
  let j₀ : Fin n := ⟨0, hn⟩
  set c₁ : ℝ := (((4 * Fintype.card (MultiIdx n (1 + 1)) + n ^ 2 : ℕ) : ℝ))
  have hc₁ : 0 ≤ c₁ := Nat.cast_nonneg _
  set V : ℝ := (volume K).toReal
  have hV : 0 ≤ V := ENNReal.toReal_nonneg
  set c₃ : ℝ := (c₁ * (8 * π ^ 2 + 2 * Cψ ^ 2) + 1) * V
  -- the inequality for each frequency `a`
  have hmain : ∀ a : Cn n,
      P ^ 2 ≤ C * c₃ * 2 ^ ε * Hr * ((1 + ‖a‖ ^ 2) * (1 + ‖a‖ ^ 2) ^ (-ε)) := by
    intro a
    set X : ℝ := 1 + ‖a‖ ^ 2
    have hX : 1 ≤ X := by simp only [X]; nlinarith [sq_nonneg ‖a‖]
    obtain ⟨hinv, hQ⟩ := k3_inV_and_Qform_le hD j₀ (hφD a) hK hKfin (hφK a) (hφM a) (hφ1 a)
    have h1 := hC (k3Form j₀ (hφD a)) hinv
    have hsing := k3Form_ofLp_single j₀ (hφD a)
    have h3 := k3_sobolevNormSqFn_neg_le (hφs a) (hφc a) a (fun ξ => k3_fourier_char_mul a ψ ξ)
      hε0
    have hfin : sobolevNormSqFn (-ε) 0 ((k3Form j₀ (hφD a)).ofLp (k3SingleIdx j₀)) ≠ ⊤ := by
      rw [hsing]
      exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH.ne) h3
    have h2 := k3_restr_lower hinv.1 (k3SingleIdx j₀) ε hfin
    rw [hsing] at h2
    have hQ0 : 0 ≤ Qform D (k3Form j₀ (hφD a)) + ‖k3Form j₀ (hφD a)‖ ^ 2 :=
      add_nonneg (Qform_nonneg _ _) (sq_nonneg _)
    have hchain : ENNReal.ofReal (P ^ 2) ≤ ENNReal.ofReal
        (C * (Qform D (k3Form j₀ (hφD a)) + ‖k3Form j₀ (hφD a)‖ ^ 2) *
          (2 ^ ε * X ^ (-ε) * Hr)) := by
      calc ENNReal.ofReal (P ^ 2)
          = ENNReal.ofReal (‖testFnToL2 (hφs a).continuous (hφc a)‖ ^ 4) := by
            rw [← hP a]; ring_nf
        _ ≤ restrSobolevNormSq D ε (k3Form j₀ (hφD a)) *
              sobolevNormSqFn (-ε) 0 (testFnToL2 (hφs a).continuous (hφc a)) := h2
        _ ≤ ENNReal.ofReal (C * (Qform D (k3Form j₀ (hφD a)) + ‖k3Form j₀ (hφD a)‖ ^ 2)) *
              (ENNReal.ofReal (2 ^ ε * X ^ (-ε)) * ENNReal.ofReal Hr) := by
            rw [← hHr]
            exact mul_le_mul' h1 h3
        _ = _ := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hchain
    -- `Q + ‖u‖² ≤ c₃ X`
    have hM2 : (2 * π * ‖a‖ + Cψ) ^ 2 ≤ (8 * π ^ 2 + 2 * Cψ ^ 2) * X := by
      simp only [X]
      nlinarith [sq_nonneg (2 * π * ‖a‖ - Cψ), sq_nonneg ‖a‖, sq_nonneg Cψ, sq_nonneg π]
    have hQX : Qform D (k3Form j₀ (hφD a)) + ‖k3Form j₀ (hφD a)‖ ^ 2 ≤ c₃ * X := by
      refine hQ.trans ?_
      simp only [c₃]
      have h12 : (1 : ℝ) ^ 2 = 1 := by norm_num
      rw [h12]
      have : c₁ * (2 * π * ‖a‖ + Cψ) ^ 2 + 1 ≤ (c₁ * (8 * π ^ 2 + 2 * Cψ ^ 2) + 1) * X := by
        have := mul_le_mul_of_nonneg_left hM2 hc₁
        nlinarith
      calc (c₁ * (2 * π * ‖a‖ + Cψ) ^ 2 + 1) * V
          ≤ (c₁ * (8 * π ^ 2 + 2 * Cψ ^ 2) + 1) * X * V := by gcongr
        _ = (c₁ * (8 * π ^ 2 + 2 * Cψ ^ 2) + 1) * V * X := by ring
    have hXε : 0 ≤ 2 ^ ε * X ^ (-ε) * Hr := by positivity
    calc P ^ 2 ≤ C * (Qform D (k3Form j₀ (hφD a)) + ‖k3Form j₀ (hφD a)‖ ^ 2) *
          (2 ^ ε * X ^ (-ε) * Hr) := hreal
      _ ≤ C * (c₃ * X) * (2 ^ ε * X ^ (-ε) * Hr) := by gcongr
      _ = C * c₃ * 2 ^ ε * Hr * (X * X ^ (-ε)) := by ring
  -- let `|a| → ∞`
  set e : Cn n := EuclideanSpace.single j₀ (1 : ℂ)
  have he : ‖e‖ = 1 := by simp [e]
  set Kc : ℝ := C * c₃ * 2 ^ ε * Hr
  have hlim : Tendsto (fun R : ℝ => Kc * ((1 + R ^ 2) ^ (-(ε - 1)))) atTop (𝓝 (Kc * 0)) := by
    refine Tendsto.const_mul Kc ?_
    refine (tendsto_rpow_neg_atTop (by linarith : 0 < ε - 1)).comp ?_
    exact tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero)
  have hev : ∀ᶠ R : ℝ in atTop, P ^ 2 ≤ Kc * ((1 + R ^ 2) ^ (-(ε - 1))) := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    have h := hmain (R • e)
    have hnorm : ‖R • e‖ = R := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hR]
    rw [hnorm] at h
    have hX : 0 < 1 + R ^ 2 := by positivity
    have hpow : (1 + R ^ 2) * (1 + R ^ 2) ^ (-ε) = (1 + R ^ 2) ^ (-(ε - 1)) := by
      rw [show -(ε - 1) = 1 + -ε by ring, Real.rpow_add hX, Real.rpow_one]
    rw [hpow] at h
    exact h
  have hfinal := ge_of_tendsto hlim hev
  rw [mul_zero] at hfinal
  nlinarith

end CConvexGromov.Standard.KohnNirenberg
