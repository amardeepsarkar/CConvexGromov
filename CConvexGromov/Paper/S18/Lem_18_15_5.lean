import CConvexGromov.Standard.NpzCaratheodory.Basic

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

private lemma ellipse_real {B M N ρ s : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hN : N = 2 * B ^ 2 + (1 + B) * M) (hρ : 0 < ρ) (h1 : 4 * B * ρ ≤ 1)
    (h2 : (17 * N + 1) * ρ ≤ 1) (hs : ρ * (1 + (17 * N + 1) * ρ ^ 3) ≤ s) (hs1 : s < 1) :
    1 / s + B * s * (1 - ρ ^ 2 / s ^ 2) + M * s ^ 2 + B ^ 2 * ρ ^ 2 * s + B * ρ ^ 2 * (M * s ^ 2) <
      (1 - (B * ρ ^ 2) ^ 2) / ρ := by
  have hN0 : 0 ≤ N := by
    rw [hN]
    positivity
  have hρ1 : ρ ≤ 1 := by nlinarith [mul_nonneg hN0 hρ.le]
  have hρ3 : 0 < ρ ^ 3 := by positivity
  have hρ4 : 0 < ρ ^ 4 := by positivity
  have hgap : (17 * N + 1) * ρ ^ 4 ≤ s - ρ := by nlinarith
  have hρs : ρ < s := by nlinarith [mul_nonneg hN0 hρ4.le]
  have hs0 : 0 < s := hρ.trans hρs
  have hNρ : N * ρ < 1 / 17 := by nlinarith
  have hBρ : 0 ≤ B * ρ := mul_nonneg hB hρ.le
  -- the three steps
  have ha : 1 / 2 ≤ 1 - B * ρ * (s + ρ) := by nlinarith
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have hρs2 : ρ ^ 2 ≤ s ^ 2 := by nlinarith
  have hb : M * s ^ 2 * (1 + B * ρ ^ 2) + B ^ 2 * ρ ^ 2 * (s + ρ) ≤ N * s ^ 2 := by
    have e1 : M * s ^ 2 * (B * ρ ^ 2) ≤ M * s ^ 2 * B := by
      have : 0 ≤ M * s ^ 2 * B := by positivity
      nlinarith
    have e2 : B ^ 2 * ρ ^ 2 * (s + ρ) ≤ B ^ 2 * s ^ 2 * 2 := by
      have h3 : 0 ≤ B ^ 2 := by positivity
      have h4 : B ^ 2 * ρ ^ 2 ≤ B ^ 2 * s ^ 2 := mul_le_mul_of_nonneg_left hρs2 h3
      have h5 : 0 ≤ B ^ 2 * ρ ^ 2 := by positivity
      nlinarith
    rw [hN]
    nlinarith
  have hc : N * ρ * s ^ 3 < (s - ρ) / 2 := by
    rcases le_or_gt (2 * ρ) s with h | h
    · have hs3 : s ^ 3 ≤ s := by nlinarith [sq_nonneg s]
      have h3 : N * ρ * s ^ 3 ≤ N * ρ * s := mul_le_mul_of_nonneg_left hs3 (by positivity)
      have h4 : N * ρ * s ≤ 1 / 17 * s := mul_le_mul_of_nonneg_right hNρ.le hs0.le
      linarith
    · have hs3 : s ^ 3 < (2 * ρ) ^ 3 := pow_lt_pow_left₀ h hs0.le (by norm_num)
      have h3 : N * ρ * s ^ 3 ≤ N * ρ * (2 * ρ) ^ 3 :=
        mul_le_mul_of_nonneg_left hs3.le (by positivity)
      have h4 : N * ρ * (2 * ρ) ^ 3 = 8 * N * ρ ^ 4 := by ring
      nlinarith
  have key : ρ + B * ρ * (s ^ 2 - ρ ^ 2) +
      ρ * s * (M * s ^ 2 + B ^ 2 * ρ ^ 2 * s + B * ρ ^ 2 * (M * s ^ 2)) <
      s * (1 - (B * ρ ^ 2) ^ 2) := by
    have h3 : ρ * s * (M * s ^ 2 * (1 + B * ρ ^ 2) + B ^ 2 * ρ ^ 2 * (s + ρ)) ≤
        ρ * s * (N * s ^ 2) := mul_le_mul_of_nonneg_left hb (by positivity)
    have h4 : (s - ρ) * (1 / 2) ≤ (s - ρ) * (1 - B * ρ * (s + ρ)) :=
      mul_le_mul_of_nonneg_left ha (by linarith)
    nlinarith
  rw [lt_div_iff₀ hρ]
  have e : (1 / s + B * s * (1 - ρ ^ 2 / s ^ 2) + M * s ^ 2 + B ^ 2 * ρ ^ 2 * s +
      B * ρ ^ 2 * (M * s ^ 2)) * ρ =
      (ρ + B * ρ * (s ^ 2 - ρ ^ 2) +
        ρ * s * (M * s ^ 2 + B ^ 2 * ρ ^ 2 * s + B * ρ ^ 2 * (M * s ^ 2))) / s := by
    field_simp
    ring
  rw [e, div_lt_iff₀ hs0]
  linarith

/-- `[lem:R-ellipse-contain]` If `ρ' ≤ |z| < 1` and `|e| ≤ M |z|²` then `z⁻¹ + b z + e` lies in the
ellipse `{u + b ρ² ū : |u| < 1/ρ}`, where `ρ' = ρ (1 + (17 N + 1) ρ³)` and `ρ` is small. -/
theorem lem_18_15_5 {b : ℂ} {M N ρ ρ' : ℝ} (hM : 0 ≤ M) (hN : N = 2 * ‖b‖ ^ 2 + (1 + ‖b‖) * M)
    (hρ : 0 < ρ) (h1 : 4 * ‖b‖ * ρ ≤ 1) (h2 : (17 * N + 1) * ρ ≤ 1)
    (hρ' : ρ' = ρ * (1 + (17 * N + 1) * ρ ^ 3)) {z e : ℂ} (hz : ρ' ≤ ‖z‖) (hz1 : ‖z‖ < 1)
    (he : ‖e‖ ≤ M * ‖z‖ ^ 2) :
    z⁻¹ + b * z + e ∈
      (fun u : ℂ => u + (b * (ρ : ℂ) ^ 2) * (starRingEnd ℂ) u) '' ball 0 (1 / ρ) := by
  have hN0 : 0 ≤ N := by
    rw [hN]
    positivity
  have hρ1 : ρ ≤ 1 := by nlinarith [mul_nonneg hN0 hρ.le]
  have hρ3 : 0 < ρ ^ 3 := by positivity
  have hρs : ρ < ‖z‖ := by
    have : ρ ≤ ρ' := by
      rw [hρ']
      nlinarith [mul_nonneg hN0 hρ3.le]
    have hρ4 : 0 < ρ ^ 4 := by positivity
    have : ρ < ρ' := by
      rw [hρ']
      nlinarith [mul_nonneg hN0 hρ4.le]
    linarith
  have hs0 : 0 < ‖z‖ := hρ.trans hρs
  have hz0 : z ≠ 0 := norm_pos_iff.mp hs0
  have hkey := ellipse_real (norm_nonneg b) hM hN hρ h1 h2 (hρ' ▸ hz) hz1
  set s := ‖z‖ with hs
  set B := ‖b‖ with hBdef
  set β : ℂ := b * (ρ : ℂ) ^ 2 with hβ
  have hβn : ‖β‖ = B * ρ ^ 2 := by
    rw [hβ, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
  have hD : 0 < 1 - (B * ρ ^ 2) ^ 2 := by
    have h3 : B * ρ ^ 2 ≤ 1 / 4 := by
      have : B * ρ * ρ ≤ 1 / 4 * 1 :=
        mul_le_mul (by linarith) hρ1 hρ.le (by norm_num)
      nlinarith
    have h4 : 0 ≤ B * ρ ^ 2 := by positivity
    nlinarith
  set D : ℝ := 1 - (B * ρ ^ 2) ^ 2 with hDdef
  set W : ℂ := z⁻¹ + b * z + e with hW
  have hββ : β * (starRingEnd ℂ) β = ((B * ρ ^ 2 : ℝ) : ℂ) ^ 2 := by
    rw [Complex.mul_conj', hβn]
  have hDc : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  refine ⟨(D : ℂ)⁻¹ * (W - β * (starRingEnd ℂ) W), ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hD.le,
      inv_mul_lt_iff₀ hD]
    have hzz : z * (starRingEnd ℂ) z = (s : ℂ) ^ 2 := by
      rw [Complex.mul_conj']
    have hsC : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    have hcz : (starRingEnd ℂ) z = (s : ℂ) ^ 2 / z := eq_div_of_mul_eq hz0 (by rw [mul_comm, hzz])
    have hci : (starRingEnd ℂ) z⁻¹ = z / (s : ℂ) ^ 2 := by
      rw [map_inv₀, hcz, inv_div]
    have hbb : b * (starRingEnd ℂ) b = (B : ℂ) ^ 2 := by
      rw [Complex.mul_conj']
    have hid : W - β * (starRingEnd ℂ) W =
        z⁻¹ + b * z * (((1 - ρ ^ 2 / s ^ 2 : ℝ)) : ℂ) + e -
          ((B ^ 2 * ρ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) z - β * (starRingEnd ℂ) e := by
      rw [hW, map_add, map_add, map_mul, hci, hβ]
      push_cast
      linear_combination (-(ρ : ℂ) ^ 2 * (starRingEnd ℂ) z) * hbb
    have n1 : ‖z⁻¹‖ = 1 / s := by rw [norm_inv, one_div]
    have n2 : ‖b * z * (((1 - ρ ^ 2 / s ^ 2 : ℝ)) : ℂ)‖ = B * s * (1 - ρ ^ 2 / s ^ 2) := by
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg]
      rw [sub_nonneg, div_le_one (by positivity)]
      nlinarith
    have n4 : ‖((B ^ 2 * ρ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) z‖ = B ^ 2 * ρ ^ 2 * s := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), RCLike.norm_conj]
    have n5 : ‖β * (starRingEnd ℂ) e‖ ≤ B * ρ ^ 2 * (M * s ^ 2) := by
      rw [norm_mul, hβn, RCLike.norm_conj]
      exact mul_le_mul_of_nonneg_left he (by positivity)
    have t1 := norm_sub_le (z⁻¹ + b * z * (((1 - ρ ^ 2 / s ^ 2 : ℝ)) : ℂ) + e -
          ((B ^ 2 * ρ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) z) (β * (starRingEnd ℂ) e)
    have t2 := norm_sub_le (z⁻¹ + b * z * (((1 - ρ ^ 2 / s ^ 2 : ℝ)) : ℂ) + e)
          (((B ^ 2 * ρ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) z)
    have t3 := norm_add_le (z⁻¹ + b * z * (((1 - ρ ^ 2 / s ^ 2 : ℝ)) : ℂ)) e
    have t4 := norm_add_le (z⁻¹) (b * z * (((1 - ρ ^ 2 / s ^ 2 : ℝ)) : ℂ))
    rw [hid]
    have hD2 : D * (1 / ρ) = (1 - (B * ρ ^ 2) ^ 2) / ρ := by
      rw [hDdef]
      ring
    rw [hD2]
    linarith
  · simp only [map_mul, map_inv₀, map_sub, Complex.conj_ofReal, Complex.conj_conj]
    have h3 : (D : ℂ) = 1 - β * (starRingEnd ℂ) β := by
      rw [hββ, hDdef]
      push_cast
      ring
    field_simp
    rw [h3]
    ring

end CConvexGromov.Paper
