import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Complex.Basic

/-!
# Wirtinger derivatives of `log ‖κ‖²` for an anti-holomorphic Hilbert-space valued map

`wirt φ x v = ½ (Dφ_x(v) - i Dφ_x(iv))` and `wirtBar φ x v = ½ (Dφ_x(v) + i Dφ_x(iv))` are the
directional Wirtinger derivatives of `φ : V → ℂ` (real Fréchet derivative `D`).

For `κ : V → H` real differentiable with `κ'(ih) = -i κ'(h)`:

* `wirt_log_norm_sq`, `wirtBar_log_norm_sq`: first derivatives of `log ‖κ‖²`;
* `wirt_wirtBar_log_norm_sq`: the mixed second derivative;
* `isGreatest_orth_sup`: `max {|⟪a, g⟫|² : g ⟂ κ, ‖g‖ ≤ 1} = ‖a‖² - |⟪κ, a⟫|² / ‖κ‖²`.
-/

namespace CConvexGromov.Standard.BergmanReproducing

open Filter Topology
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

/-- Directional Wirtinger derivative `∂_v φ (x) = ½ (Dφ_x(v) - i Dφ_x(iv))`. -/
noncomputable def wirt (φ : V → ℂ) (x v : V) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ x v - Complex.I * fderiv ℝ φ x (Complex.I • v))

/-- Directional Wirtinger derivative `∂̄_v φ (x) = ½ (Dφ_x(v) + i Dφ_x(iv))`. -/
noncomputable def wirtBar (φ : V → ℂ) (x v : V) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ x v + Complex.I * fderiv ℝ φ x (Complex.I • v))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real derivative of `log ‖κ‖²` (as a complex-valued function). -/
lemma fderiv_log_norm_sq {κ : V → H} {κ' : V →L[ℝ] H} {x : V} (hκ : HasFDerivAt κ κ' x)
    (h0 : κ x ≠ 0) (h : V) :
    fderiv ℝ (fun y => ((Real.log (‖κ y‖ ^ 2) : ℝ) : ℂ)) x h =
      (⟪κ x, κ' h⟫_ℂ + ⟪κ' h, κ x⟫_ℂ) / ⟪κ x, κ x⟫_ℂ := by
  have hP := hκ.inner ℂ hκ
  have hre : HasFDerivAt (fun y => ‖κ y‖ ^ 2)
      (Complex.reCLM.comp ((fderivInnerCLM ℂ (κ x, κ x)).comp (κ'.prod κ'))) x := by
    have h1 := Complex.reCLM.hasFDerivAt.comp x hP
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
    simp only [Function.comp_apply, Complex.reCLM_apply]
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    rfl
  have hx0 : ‖κ x‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hlog := hre.log hx0
  have hC : HasFDerivAt (fun y => ((Real.log (‖κ y‖ ^ 2) : ℝ) : ℂ)) _ x :=
    Complex.ofRealCLM.hasFDerivAt.comp x hlog
  rw [hC.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
    fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, Complex.ofRealCLM_apply,
    Complex.reCLM_apply, smul_eq_mul]
  have hreal : (((⟪κ x, κ' h⟫_ℂ + ⟪κ' h, κ x⟫_ℂ).re : ℝ) : ℂ) =
      ⟪κ x, κ' h⟫_ℂ + ⟪κ' h, κ x⟫_ℂ := by
    have hc : ⟪κ' h, κ x⟫_ℂ = conj ⟪κ x, κ' h⟫_ℂ := (inner_conj_symm _ _).symm
    rw [hc]
    generalize ⟪κ x, κ' h⟫_ℂ = w
    apply Complex.ext <;> simp
  rw [Complex.ofReal_mul, hreal, inner_self_eq_norm_sq_to_K, div_eq_inv_mul]
  push_cast
  rfl

lemma wirtBar_log_norm_sq {κ : V → H} {κ' : V →L[ℝ] H} {x : V} (hκ : HasFDerivAt κ κ' x)
    (hanti : ∀ h, κ' (Complex.I • h) = -(Complex.I • κ' h)) (h0 : κ x ≠ 0) (v : V) :
    wirtBar (fun y => ((Real.log (‖κ y‖ ^ 2) : ℝ) : ℂ)) x v =
      ⟪κ x, κ' v⟫_ℂ / ⟪κ x, κ x⟫_ℂ := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have e3 : ⟪κ x, κ' (Complex.I • v)⟫_ℂ = -(Complex.I * ⟪κ x, κ' v⟫_ℂ) := by
    rw [hanti, inner_neg_right, inner_smul_right]
  have e4 : ⟪κ' (Complex.I • v), κ x⟫_ℂ = Complex.I * ⟪κ' v, κ x⟫_ℂ := by
    rw [hanti, inner_neg_left, inner_smul_left, Complex.conj_I]; ring
  rw [wirtBar, fderiv_log_norm_sq hκ h0, fderiv_log_norm_sq hκ h0, e3, e4]
  linear_combination (1 / 2 * (⟪κ' v, κ x⟫_ℂ - ⟪κ x, κ' v⟫_ℂ) / ⟪κ x, κ x⟫_ℂ) * hI

lemma wirt_log_norm_sq {κ : V → H} {κ' : V →L[ℝ] H} {x : V} (hκ : HasFDerivAt κ κ' x)
    (hanti : ∀ h, κ' (Complex.I • h) = -(Complex.I • κ' h)) (h0 : κ x ≠ 0) (v : V) :
    wirt (fun y => ((Real.log (‖κ y‖ ^ 2) : ℝ) : ℂ)) x v =
      ⟪κ' v, κ x⟫_ℂ / ⟪κ x, κ x⟫_ℂ := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have e3 : ⟪κ x, κ' (Complex.I • v)⟫_ℂ = -(Complex.I * ⟪κ x, κ' v⟫_ℂ) := by
    rw [hanti, inner_neg_right, inner_smul_right]
  have e4 : ⟪κ' (Complex.I • v), κ x⟫_ℂ = Complex.I * ⟪κ' v, κ x⟫_ℂ := by
    rw [hanti, inner_neg_left, inner_smul_left, Complex.conj_I]; ring
  rw [wirt, fderiv_log_norm_sq hκ h0, fderiv_log_norm_sq hκ h0, e3, e4]
  linear_combination (1 / 2 * (⟪κ x, κ' v⟫_ℂ - ⟪κ' v, κ x⟫_ℂ) / ⟪κ x, κ x⟫_ℂ) * hI

/-- The mixed second Wirtinger derivative of `log ‖κ‖²`. -/
theorem wirt_wirtBar_log_norm_sq {κ : V → H} {κ' : V → V →L[ℝ] H} {z v : V}
    (hκ : ∀ᶠ y in 𝓝 z, HasFDerivAt κ (κ' y) y)
    (hanti : ∀ y h, κ' y (Complex.I • h) = -(Complex.I • κ' y h)) (h0 : κ z ≠ 0)
    {b : V →L[ℝ] H} (hb : HasFDerivAt (fun y => κ' y v) b z)
    (hbanti : ∀ h, b (Complex.I • h) = -(Complex.I • b h)) :
    wirt (fun y => wirtBar (fun w => ((Real.log (‖κ w‖ ^ 2) : ℝ) : ℂ)) y v) z v =
      ⟪κ' z v, κ' z v⟫_ℂ / ⟪κ z, κ z⟫_ℂ -
        ⟪κ z, κ' z v⟫_ℂ * ⟪κ' z v, κ z⟫_ℂ / ⟪κ z, κ z⟫_ℂ ^ 2 := by
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hz : HasFDerivAt κ (κ' z) z := hκ.self_of_nhds
  have hne : ∀ᶠ y in 𝓝 z, κ y ≠ 0 := hz.continuousAt.eventually_ne h0
  have hq : (fun y => wirtBar (fun w => ((Real.log (‖κ w‖ ^ 2) : ℝ) : ℂ)) y v) =ᶠ[𝓝 z]
      fun y => ⟪κ y, κ' y v⟫_ℂ * (⟪κ y, κ y⟫_ℂ)⁻¹ := by
    filter_upwards [hκ, hne] with y hy hy0
    rw [wirtBar_log_norm_sq hy (hanti y) hy0, div_eq_mul_inv]
  have hnum : HasFDerivAt (fun y => ⟪κ y, κ' y v⟫_ℂ)
      ((fderivInnerCLM ℂ (κ z, κ' z v)).comp ((κ' z).prod b)) z := hz.inner ℂ hb
  have hden : HasFDerivAt (fun y => ⟪κ y, κ y⟫_ℂ)
      ((fderivInnerCLM ℂ (κ z, κ z)).comp ((κ' z).prod (κ' z))) z := hz.inner ℂ hz
  have hp0 : ⟪κ z, κ z⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr h0
  have hinv := (hasFDerivAt_inv' (𝕜 := ℝ) hp0).comp z hden
  have hquot := hnum.mul hinv
  have e1 : ⟪κ' z (Complex.I • v), κ' z v⟫_ℂ = Complex.I * ⟪κ' z v, κ' z v⟫_ℂ := by
    rw [hanti, inner_neg_left, inner_smul_left, Complex.conj_I]; ring
  have e2 : ⟪κ z, b (Complex.I • v)⟫_ℂ = -(Complex.I * ⟪κ z, b v⟫_ℂ) := by
    rw [hbanti, inner_neg_right, inner_smul_right]
  have e3 : ⟪κ z, κ' z (Complex.I • v)⟫_ℂ = -(Complex.I * ⟪κ z, κ' z v⟫_ℂ) := by
    rw [hanti, inner_neg_right, inner_smul_right]
  have e4 : ⟪κ' z (Complex.I • v), κ z⟫_ℂ = Complex.I * ⟪κ' z v, κ z⟫_ℂ := by
    rw [hanti, inner_neg_left, inner_smul_left, Complex.conj_I]; ring
  have hquot' : HasFDerivAt (fun y => ⟪κ y, κ' y v⟫_ℂ * (⟪κ y, κ y⟫_ℂ)⁻¹) _ z := hquot
  rw [wirt, hq.fderiv_eq, hquot'.fderiv]
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.mulLeftRight_apply, smul_eq_mul,
    Function.comp_apply, e1, e2, e3, e4]
  linear_combination (1 / 2 * (⟪κ z, b v⟫_ℂ * (⟪κ z, κ z⟫_ℂ)⁻¹ -
    ⟪κ' z v, κ' z v⟫_ℂ * (⟪κ z, κ z⟫_ℂ)⁻¹ -
    ⟪κ z, κ' z v⟫_ℂ ^ 2 * (⟪κ z, κ z⟫_ℂ)⁻¹ ^ 2 +
    ⟪κ z, κ' z v⟫_ℂ * ⟪κ' z v, κ z⟫_ℂ * (⟪κ z, κ z⟫_ℂ)⁻¹ ^ 2)) * hI

/-- The real part of the right side of `wirt_wirtBar_log_norm_sq` in terms of norms. -/
theorem re_levi_formula (κ a : H) :
    (⟪a, a⟫_ℂ / ⟪κ, κ⟫_ℂ - ⟪κ, a⟫_ℂ * ⟪a, κ⟫_ℂ / ⟪κ, κ⟫_ℂ ^ 2).re =
      ‖a‖ ^ 2 / ‖κ‖ ^ 2 - ‖⟪κ, a⟫_ℂ‖ ^ 2 / (‖κ‖ ^ 2) ^ 2 := by
  have h1 : ⟪a, a⟫_ℂ = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h2 : ⟪κ, κ⟫_ℂ = ((‖κ‖ ^ 2 : ℝ) : ℂ) := by
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  have h3 : ⟪κ, a⟫_ℂ * ⟪a, κ⟫_ℂ = ((‖⟪κ, a⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    rw [← inner_conj_symm a κ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [h1, h2, h3]
  norm_cast

/-- `max {|⟪a, g⟫|² : g ⟂ κ, ‖g‖ ≤ 1} = ‖a‖² - |⟪κ, a⟫|² / ‖κ‖²`. -/
theorem isGreatest_orth_sup {κ a : H} (h0 : κ ≠ 0) :
    IsGreatest {r : ℝ | ∃ g : H, ⟪κ, g⟫_ℂ = 0 ∧ ‖g‖ ≤ 1 ∧ r = ‖⟪a, g⟫_ℂ‖ ^ 2}
      (‖a‖ ^ 2 - ‖⟪κ, a⟫_ℂ‖ ^ 2 / ‖κ‖ ^ 2) := by
  have hp : ⟪κ, κ⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr h0
  have hκn : ‖κ‖ ≠ 0 := norm_ne_zero_iff.mpr h0
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = ⟪κ, a⟫_ℂ / ⟪κ, κ⟫_ℂ := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ a' : H, a' = a - c • κ := ⟨_, rfl⟩
  have h1 : ⟪κ, a'⟫_ℂ = 0 := by
    rw [ha', inner_sub_right, inner_smul_right, hc, div_mul_cancel₀ _ hp, sub_self]
  have h1' : ⟪a', κ⟫_ℂ = 0 := by rw [← inner_conj_symm, h1, map_zero]
  have h2 : ∀ g : H, ⟪κ, g⟫_ℂ = 0 → ⟪a, g⟫_ℂ = ⟪a', g⟫_ℂ := by
    intro g hg
    rw [ha', inner_sub_left, inner_smul_left, hg, mul_zero, sub_zero]
  have h3 : ‖a'‖ ^ 2 = ‖a‖ ^ 2 - ‖⟪κ, a⟫_ℂ‖ ^ 2 / ‖κ‖ ^ 2 := by
    have hsum : a = a' + c • κ := by rw [ha']; abel
    have horth : ⟪a', c • κ⟫_ℂ = 0 := by rw [inner_smul_right, h1', mul_zero]
    have hpyth : ‖a‖ ^ 2 = ‖a'‖ ^ 2 + ‖c • κ‖ ^ 2 := by
      have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a' (c • κ) horth
      rw [← hsum] at h
      simpa [sq] using h
    have hcn : ‖c • κ‖ ^ 2 = ‖⟪κ, a⟫_ℂ‖ ^ 2 / ‖κ‖ ^ 2 := by
      have hpn : ‖⟪κ, κ⟫_ℂ‖ = ‖κ‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
      rw [norm_smul, hc, norm_div, hpn]
      field_simp
    rw [hpyth, hcn]; ring
  rw [← h3]
  constructor
  · by_cases ha0 : a' = 0
    · exact ⟨0, by simp, by simp, by simp [ha0]⟩
    · have hpos : 0 < ‖a'‖ := norm_pos_iff.mpr ha0
      have horth : ⟪κ, ((‖a'‖ : ℂ))⁻¹ • a'⟫_ℂ = 0 := by rw [inner_smul_right, h1, mul_zero]
      refine ⟨((‖a'‖ : ℂ))⁻¹ • a', horth, ?_, ?_⟩
      · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne']
      · have hpn : ‖⟪a', a'⟫_ℂ‖ = ‖a'‖ ^ 2 := by rw [inner_self_eq_norm_sq_to_K]; simp
        rw [h2 _ horth, inner_smul_right, norm_mul, norm_inv, hpn, Complex.norm_real,
          Real.norm_of_nonneg hpos.le]
        field_simp
  · rintro _ ⟨g, hg, hg1, rfl⟩
    rw [h2 g hg]
    calc ‖⟪a', g⟫_ℂ‖ ^ 2 ≤ (‖a'‖ * ‖g‖) ^ 2 := by
          gcongr; exact norm_inner_le_norm _ _
      _ ≤ (‖a'‖ * 1) ^ 2 := by gcongr
      _ = ‖a'‖ ^ 2 := by ring

end CConvexGromov.Standard.BergmanReproducing

