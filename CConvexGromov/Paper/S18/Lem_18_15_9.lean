import CConvexGromov.Standard.NpzCaratheodory.Basic
import CConvexGromov.Paper.S18.Lem_18_15_8

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-koebe-normal]` Koebe's quarter theorem, normalised form. -/
theorem lem_18_15_9 {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hinj : InjOn ψ (ball 0 1))
    (h0 : ψ 0 = 0) (h1 : deriv ψ 0 = 1) {c : ℂ} (hc : c ∉ ψ '' ball 0 1) :
    1 ≤ 4 * ‖c‖ := by
  have hmem0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnhds : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds hmem0
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact hc ⟨0, hmem0, h0⟩
  have hcne : ∀ z ∈ ball (0 : ℂ) 1, c - ψ z ≠ 0 :=
    fun z hz h => hc ⟨z, hz, (sub_eq_zero.mp h).symm⟩
  have hψz : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt ψ (deriv ψ z) z :=
    fun z hz => (hψ.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt
  have hχder : ∀ z ∈ ball (0 : ℂ) 1, HasDerivAt (fun z => c * ψ z / (c - ψ z))
      ((c * deriv ψ z * (c - ψ z) - c * ψ z * (-(deriv ψ z))) / (c - ψ z) ^ 2) z := by
    intro z hz
    exact ((hψz z hz).const_mul c).div ((hψz z hz).const_sub c) (hcne z hz)
  have hχd : DifferentiableOn ℂ (fun z => c * ψ z / (c - ψ z)) (ball 0 1) :=
    fun z hz => (hχder z hz).differentiableAt.differentiableWithinAt
  have hχi : InjOn (fun z => c * ψ z / (c - ψ z)) (ball 0 1) := by
    intro z1 hz1 z2 hz2 h
    simp only at h
    rw [div_eq_div_iff (hcne z1 hz1) (hcne z2 hz2)] at h
    have h3 : c * c * (ψ z1 - ψ z2) = 0 := by linear_combination h
    have h4 : ψ z1 = ψ z2 := by
      rcases mul_eq_zero.mp h3 with h5 | h5
      · exact absurd h5 (mul_ne_zero hc0 hc0)
      · exact sub_eq_zero.mp h5
    exact hinj hz1 hz2 h4
  have hχ0 : (fun z => c * ψ z / (c - ψ z)) 0 = 0 := by simp [h0]
  have hχ1 : deriv (fun z => c * ψ z / (c - ψ z)) 0 = 1 := by
    rw [(hχder 0 hmem0).deriv, h0, h1]
    field_simp
    ring
  have hB1 := lem_18_15_8 hψ hinj h0 h1
  have hB2 := lem_18_15_8 hχd hχi hχ0 hχ1
  have hud : DifferentiableAt ℂ (dslope ψ 0) 0 :=
    ((Complex.differentiableOn_dslope hnhds).mpr hψ).differentiableAt hnhds
  have hu0 : dslope ψ 0 0 = 1 := by rw [dslope_same, h1]
  have hv : HasDerivAt (fun z => c * dslope ψ 0 z / (c - ψ z))
      ((c * deriv (dslope ψ 0) 0 * (c - ψ 0) - c * dslope ψ 0 0 * (-(deriv ψ 0))) /
        (c - ψ 0) ^ 2) 0 :=
    (hud.hasDerivAt.const_mul c).div ((hψz 0 hmem0).const_sub c) (hcne 0 hmem0)
  have heq : dslope (fun z => c * ψ z / (c - ψ z)) 0 =ᶠ[nhds 0]
      fun z => c * dslope ψ 0 z / (c - ψ z) := by
    filter_upwards [hnhds] with z hz
    by_cases hz0 : z = 0
    · subst hz0
      rw [dslope_same, hχ1, hu0, h0, sub_zero, mul_one, div_self hc0]
    · rw [dslope_of_ne _ hz0, dslope_of_ne _ hz0, slope_def_field, slope_def_field, h0]
      simp only [mul_zero, sub_zero, zero_div]
      ring
  have hderiv : deriv (dslope (fun z => c * ψ z / (c - ψ z)) 0) 0 =
      deriv (dslope ψ 0) 0 + 1 / c := by
    rw [heq.deriv_eq, hv.deriv, hu0, h0, h1]
    field_simp
    ring
  have h5 : ‖(1 : ℂ) / c‖ ≤ 4 := by
    have h6 : (1 : ℂ) / c = deriv (dslope (fun z => c * ψ z / (c - ψ z)) 0) 0 -
        deriv (dslope ψ 0) 0 := by
      rw [hderiv]
      ring
    rw [h6]
    exact (norm_sub_le _ _).trans (by linarith)
  rw [norm_div, norm_one, div_le_iff₀ (norm_pos_iff.mpr hc0)] at h5
  exact h5

end CConvexGromov.Paper

