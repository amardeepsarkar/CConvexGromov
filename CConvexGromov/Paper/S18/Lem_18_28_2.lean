import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Foundations.API.Kobayashi

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

open ComplexConjugate in
/-- `‖1 + ā ζ‖² − ‖ζ + a‖² = (1 − ‖a‖²)(1 − ‖ζ‖²)` (helper for `lem_18_28_2`). -/
private lemma lem_18_28_2_mobius_identity (a ζ : ℂ) :
    ‖1 + conj a * ζ‖ ^ 2 - ‖ζ + a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

open ComplexConjugate in
/-- For `‖a‖ < 1` and `‖ζ‖ < 1`: `1 + ā ζ ≠ 0` and `‖(ζ + a)/(1 + ā ζ)‖ < 1`
(helper for `lem_18_28_2`). -/
private lemma lem_18_28_2_mobius_lt_one {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) :
    1 + conj a * ζ ≠ 0 ∧ ‖(ζ + a) / (1 + conj a * ζ)‖ < 1 := by
  have h_pos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖ζ‖ ^ 2) :=
    mul_pos (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr ha))
      (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hζ))
  have h_id := lem_18_28_2_mobius_identity a ζ
  have h_denom_pos : 0 < ‖1 + conj a * ζ‖ := by
    by_contra hle
    push Not at hle
    have h0 : ‖1 + conj a * ζ‖ = 0 := le_antisymm hle (norm_nonneg _)
    nlinarith [sq_nonneg ‖ζ + a‖]
  refine ⟨norm_pos_iff.mp h_denom_pos, ?_⟩
  rw [norm_div, div_lt_one h_denom_pos, ← sq_lt_sq₀ (norm_nonneg _) h_denom_pos.le]
  linarith

open ComplexConjugate in
/-- `[lem:N-disc]` (18.28.2) The metric in a flat disc: if `c + ζ e ∈ Ω` for all `|ζ| < R`, then
`κ_Ω(c + λ e; e) ≤ R / (R² - |λ|²)` for `|λ| < R` (Möbius map of the unit disc onto the disc). -/
theorem lem_18_28_2 {n : ℕ} {Ω : Set (Cn n)} {c e : Cn n} (he : ‖e‖ = 1) {R : ℝ} (hR : 0 < R)
    (hdisc : ∀ ζ : ℂ, ‖ζ‖ < R → c + ζ • e ∈ Ω) {lam : ℂ} (hlam : ‖lam‖ < R) :
    kobayashiRoyden Ω (c + lam • e) e ≤ R / (R ^ 2 - ‖lam‖ ^ 2) := by
  -- the Möbius parameter `a = λ / R`, with `‖a‖ < 1`
  set a : ℂ := lam / (R : ℂ) with ha_def
  have hRC : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have ha_norm : ‖a‖ = ‖lam‖ / R := by
    rw [ha_def, norm_div, Complex.norm_real, Real.norm_of_nonneg hR.le]
  have ha : ‖a‖ < 1 := by rw [ha_norm, div_lt_one hR]; exact hlam
  have hden : 0 < R ^ 2 - ‖lam‖ ^ 2 := by
    nlinarith [norm_nonneg lam]
  -- the scalar Möbius map and the disc map
  set m : ℂ → ℂ := fun ζ => (ζ + a) / (1 + conj a * ζ) with hm_def
  set f : ℂ → Cn n := fun ζ => c + ((R : ℂ) * m ζ) • e with hf_def
  have hm_diff : ∀ ζ ∈ Metric.ball (0 : ℂ) 1, DifferentiableAt ℂ m ζ := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    exact (differentiableAt_id.add (differentiableAt_const _)).div
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
      (lem_18_28_2_mobius_lt_one ha hζ).1
  have hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1) := by
    intro ζ hζ
    exact ((differentiableAt_const c).add
      (((differentiableAt_const (R : ℂ)).mul (hm_diff ζ hζ)).smul_const e)).differentiableWithinAt
  have hmaps : Set.MapsTo f (Metric.ball 0 1) Ω := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    apply hdisc
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR.le]
    have := (lem_18_28_2_mobius_lt_one ha hζ).2
    calc R * ‖m ζ‖ < R * 1 := mul_lt_mul_of_pos_left this hR
      _ = R := mul_one R
  have hf0 : f 0 = c + lam • e := by
    simp only [hf_def, hm_def, zero_add, mul_zero, add_zero, div_one, ha_def]
    rw [mul_div_cancel₀ _ hRC]
  -- derivative of `m` at `0`
  have hm_deriv : HasDerivAt m (1 - conj a * a) 0 := by
    have hd1 : HasDerivAt (fun z : ℂ => z + a) 1 0 := (hasDerivAt_id 0).add_const a
    have hd2 : HasDerivAt (fun z : ℂ => 1 + conj a * z) (conj a) 0 := by
      simpa using ((hasDerivAt_id 0).const_mul (conj a)).const_add 1
    have hdiv := hd1.div hd2 (by simp)
    convert hdiv using 1
    simp [mul_comm]
  have hf_deriv : HasDerivAt f (((R : ℂ) * (1 - conj a * a)) • e) 0 :=
    ((hm_deriv.const_mul (R : ℂ)).smul_const e).const_add c
  -- the scalar
  set s : ℂ := ((R / (R ^ 2 - ‖lam‖ ^ 2) : ℝ) : ℂ) with hs_def
  have hs_mul : s * ((R : ℂ) * (1 - conj a * a)) = 1 := by
    have hdenC : (R : ℂ) ^ 2 - (‖lam‖ : ℂ) ^ 2 ≠ 0 := by exact_mod_cast hden.ne'
    rw [Complex.conj_mul', ha_norm, hs_def]
    push_cast
    field_simp
  have hs : s • deriv f 0 = e := by
    rw [hf_deriv.deriv, smul_smul, hs_mul, one_smul]
  have hs_norm : ‖s‖ = R / (R ^ 2 - ‖lam‖ ^ 2) := by
    rw [hs_def, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR.le hden.le)]
  have := kobayashiRoyden_le_of_disc f s hf_diff hmaps hf0 hs
  rwa [hs_norm] at this

end CConvexGromov.Paper
