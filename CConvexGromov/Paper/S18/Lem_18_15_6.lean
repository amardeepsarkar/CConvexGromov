import CConvexGromov.Standard.NpzCaratheodory.Basic
import CConvexGromov.Paper.S18.Lem_18_15_1
import CConvexGromov.Paper.S18.Lem_18_15_3
import CConvexGromov.Paper.S18.Lem_18_15_4
import CConvexGromov.Paper.S18.Lem_18_15_5

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-area-rho]` Area comparison for `G(z) = z⁻¹ + φ(z)` injective on the punctured disc:
the Dirichlet integral over `ρ' < |z| < r` is at most the area of the ellipse of size `1/ρ`. -/
theorem lem_18_15_6 {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn (fun z : ℂ => z⁻¹ + φ z) (ball 0 1 \ {0})) {r M N ρ ρ' : ℝ} (hr : r < 1)
    (hM : 0 ≤ M)
    (hbound : ∀ z : ℂ, ‖z‖ < r → ‖φ z - φ 0 - deriv φ 0 * z‖ ≤ M * ‖z‖ ^ 2)
    (hN : N = 2 * ‖deriv φ 0‖ ^ 2 + (1 + ‖deriv φ 0‖) * M)
    (hρ : 0 < ρ) (h1 : 4 * ‖deriv φ 0‖ * ρ ≤ 1) (h2 : (17 * N + 1) * ρ ≤ 1)
    (hρ' : ρ' = ρ * (1 + (17 * N + 1) * ρ ^ 3)) (hρr : ρ' < r) :
    π * (1 / ρ' ^ 2 - 1 / r ^ 2) + π * ‖deriv φ 0‖ ^ 2 * (r ^ 2 - ρ' ^ 2) ≤
      π * (1 / ρ) ^ 2 * (1 - ‖deriv φ 0 * (ρ : ℂ) ^ 2‖ ^ 2) := by
  have hN0 : 0 ≤ N := by
    rw [hN]
    positivity
  have hρ1 : ρ ≤ 1 := by nlinarith [mul_nonneg hN0 hρ.le]
  have hρ3 : 0 < ρ ^ 3 := by positivity
  have hρ'0 : 0 < ρ' := by
    rw [hρ']
    positivity
  set A : Set ℂ := {z : ℂ | ρ' < ‖z‖ ∧ ‖z‖ < r} with hA
  have hAo : IsOpen A :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hA0 : ∀ z ∈ A, z ≠ 0 := fun z hz => norm_pos_iff.mp (hρ'0.trans hz.1)
  have hAb : ∀ z ∈ A, z ∈ ball (0 : ℂ) 1 := fun z hz =>
    mem_ball_zero_iff.mpr (hz.2.trans hr)
  have hder : ∀ z ∈ A, HasDerivAt (fun z : ℂ => z⁻¹ + φ z - φ 0)
      (-(z ^ 2)⁻¹ + deriv φ z) z := by
    intro z hz
    have h3 := (hφ.differentiableAt (isOpen_ball.mem_nhds (hAb z hz))).hasDerivAt
    exact ((hasDerivAt_inv (hA0 z hz)).add h3).sub_const _
  have hGd : DifferentiableOn ℂ (fun z : ℂ => z⁻¹ + φ z - φ 0) A := fun z hz =>
    (hder z hz).differentiableAt.differentiableWithinAt
  have hGi : InjOn (fun z : ℂ => z⁻¹ + φ z - φ 0) A := by
    intro z1 hz1 z2 hz2 h
    simp only at h
    exact hinj ⟨hAb z1 hz1, hA0 z1 hz1⟩ ⟨hAb z2 hz2, hA0 z2 hz2⟩ (by simpa using h)
  have hβ : ‖deriv φ 0 * (ρ : ℂ) ^ 2‖ < 1 := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ.le]
    have h3 : ‖deriv φ 0‖ * ρ * ρ ≤ 1 / 4 * 1 :=
      mul_le_mul (by linarith) hρ1 hρ.le (by norm_num)
    nlinarith
  have hsub : (fun z : ℂ => z⁻¹ + φ z - φ 0) '' A ⊆
      (fun u : ℂ => u + (deriv φ 0 * (ρ : ℂ) ^ 2) * (starRingEnd ℂ) u) '' ball 0 (1 / ρ) := by
    rintro _ ⟨z, hz, rfl⟩
    have h3 := lem_18_15_5 (b := deriv φ 0) hM hN hρ h1 h2 hρ' hz.1.le (hz.2.trans hr)
      (hbound z hz.2)
    have h4 : z⁻¹ + φ z - φ 0 = z⁻¹ + deriv φ 0 * z + (φ z - φ 0 - deriv φ 0 * z) := by ring
    simp only
    rw [h4]
    exact h3
  have h5 := lem_18_15_3 hφ hρ'0 hρr hr
  have h6 : ∫⁻ z in A, ENNReal.ofReal (‖-(z ^ 2)⁻¹ + deriv φ z‖ ^ 2) =
      volume ((fun z : ℂ => z⁻¹ + φ z - φ 0) '' A) := by
    rw [lem_18_15_1 hAo hGd hGi]
    refine setLIntegral_congr_fun hAo.measurableSet fun z hz => ?_
    rw [(hder z hz).deriv]
  have h7 := measure_mono (μ := volume) hsub
  rw [lem_18_15_4 hβ (by positivity : (0 : ℝ) < 1 / ρ)] at h7
  rw [h6] at h5
  have h8 := h5.trans h7
  refine (ENNReal.ofReal_le_ofReal_iff ?_).mp h8
  have : 0 ≤ 1 - ‖deriv φ 0 * (ρ : ℂ) ^ 2‖ ^ 2 := by
    nlinarith [norm_nonneg (deriv φ 0 * (ρ : ℂ) ^ 2)]
  positivity

end CConvexGromov.Paper
