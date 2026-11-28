import CConvexGromov.Paper.S18.Lem_18_25_1
import CConvexGromov.Paper.S18.Lem_18_11
import CConvexGromov.Paper.S18.Lem_18_15_1
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

set_option autoImplicit false

namespace CConvexGromov.Paper

open Metric Set MeasureTheory Real Topology

/-- `[lem:R-bk-test-1d]` One-variable test function: on a simply connected planar domain `G`
containing the unit disc and omitting `1` there is a holomorphic `h` with `∫_G |h|² ≤ 1` and
`|h(0)|² ≥ 1/2304`. -/
theorem lem_18_25_5 {G : Set ℂ} (hGo : IsOpen G) (hGc : IsSimplyConnected G)
    (hsub : ball (0 : ℂ) 1 ⊆ G) (h1 : (1 : ℂ) ∉ G) :
    ∃ h : ℂ → ℂ, DifferentiableOn ℂ h G ∧
      (∫⁻ ζ in G, ENNReal.ofReal (‖h ζ‖ ^ 2)) ≤ 1 ∧ 1 / 2304 ≤ ‖h 0‖ ^ 2 := by
  obtain ⟨g₀, hg₀d, hg₀sq⟩ := lem_18_11 hGo hGc (g := fun ζ => 1 - ζ)
    ((differentiable_const _).sub differentiable_id).differentiableOn
    (fun ζ hζ h => h1 (by rw [sub_eq_zero.mp h]; exact hζ))
  have h0G : (0 : ℂ) ∈ G := hsub (mem_ball_self one_pos)
  set g : ℂ → ℂ := fun ζ => g₀ 0 * g₀ ζ with hgdef
  have hgd : DifferentiableOn ℂ g G := hg₀d.const_mul _
  have hg00 : g₀ 0 ^ 2 = 1 := by simpa using hg₀sq 0 h0G
  have hgsq : ∀ ζ ∈ G, g ζ ^ 2 = 1 - ζ := by
    intro ζ hζ
    simp only [hgdef]
    rw [mul_pow, hg00, one_mul, hg₀sq ζ hζ]
  have hg0 : g 0 = 1 := by
    simp only [hgdef]
    rw [← sq]
    exact hg00
  have hlow := lem_18_25_1 hsub hgd.continuousOn hgsq hg0
  have hne : ∀ ζ ∈ G, g ζ + 1 ≠ 0 := fun ζ hζ h => by
    have := hlow ζ hζ
    rw [h, norm_zero] at this
    linarith
  set ψ : ℂ → ℂ := fun ζ => (g ζ + 1)⁻¹ with hψdef
  have hψd : DifferentiableOn ℂ ψ G := (hgd.add_const 1).inv hne
  have hψinj : InjOn ψ G := by
    intro a ha b hb hab
    simp only [hψdef] at hab
    have h1 : g a = g b := add_right_cancel (inv_injective hab)
    have h2 := hgsq a ha
    rw [h1, hgsq b hb] at h2
    linear_combination h2
  have hψimg : ψ '' G ⊆ closedBall 0 3 := by
    rintro _ ⟨ζ, hζ, rfl⟩
    rw [mem_closedBall_zero_iff]
    simp only [hψdef]
    rw [norm_inv]
    calc ‖g ζ + 1‖⁻¹ ≤ (1 / 3 : ℝ)⁻¹ := inv_anti₀ (by norm_num) (hlow ζ hζ)
      _ = 3 := by norm_num
  have harea : (∫⁻ ζ in G, ENNReal.ofReal (‖deriv ψ ζ‖ ^ 2)) ≤ ENNReal.ofReal (9 * π) := by
    rw [← lem_18_15_1 hGo hψd hψinj]
    refine (measure_mono hψimg).trans ?_
    rw [Complex.volume_closedBall]
    apply le_of_eq
    rw [ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_pow (by norm_num)]
    congr 1
    · norm_num
    · rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
  refine ⟨fun ζ => (1 / 6 : ℂ) * deriv ψ ζ, (hψd.deriv hGo).const_mul _, ?_, ?_⟩
  · have hpt : ∀ ζ, ENNReal.ofReal (‖(1 / 6 : ℂ) * deriv ψ ζ‖ ^ 2) =
        ENNReal.ofReal (1 / 36) * ENNReal.ofReal (‖deriv ψ ζ‖ ^ 2) := by
      intro ζ
      rw [← ENNReal.ofReal_mul (by norm_num)]
      congr 1
      rw [norm_mul, mul_pow]
      norm_num
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal (1 / 36) * ∫⁻ ζ in G, ENNReal.ofReal (‖deriv ψ ζ‖ ^ 2)
        ≤ ENNReal.ofReal (1 / 36) * ENNReal.ofReal (9 * π) := by gcongr
      _ = ENNReal.ofReal (1 / 36 * (9 * π)) := (ENNReal.ofReal_mul (by norm_num)).symm
      _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal (by nlinarith [Real.pi_le_four])
      _ = 1 := ENNReal.ofReal_one
  · have hG0 : G ∈ 𝓝 (0 : ℂ) := hGo.mem_nhds h0G
    have hgda : HasDerivAt g (deriv g 0) 0 := (hgd.differentiableAt hG0).hasDerivAt
    have h2 : HasDerivAt (fun ζ => g ζ ^ 2) (2 * g 0 * deriv g 0) 0 := by
      have h := hgda.mul hgda
      convert h using 1
      · ext ζ
        simp [sq]
      · ring
    have h3 : HasDerivAt (fun ζ : ℂ => 1 - ζ) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).const_sub 1
    have heq : (fun ζ => g ζ ^ 2) =ᶠ[𝓝 0] fun ζ => 1 - ζ := by
      filter_upwards [hG0] with ζ hζ using hgsq ζ hζ
    have h4 := h2.unique (h3.congr_of_eventuallyEq heq)
    rw [hg0] at h4
    have hg' : deriv g 0 = -1 / 2 := by linear_combination h4 / 2
    have hψda : HasDerivAt ψ (-(deriv g 0) / (g 0 + 1) ^ 2) 0 :=
      (hgda.add_const 1).inv (hne 0 h0G)
    have hval : (1 / 6 : ℂ) * deriv ψ 0 = ((1 / 48 : ℝ) : ℂ) := by
      rw [hψda.deriv, hg', hg0]
      push_cast
      norm_num
    simp only [hval, Complex.norm_real]
    norm_num

end CConvexGromov.Paper
