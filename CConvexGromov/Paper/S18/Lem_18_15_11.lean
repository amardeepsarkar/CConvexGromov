import CConvexGromov.Standard.NpzCaratheodory.Basic
import CConvexGromov.Paper.S18.Lem_18_11
import CConvexGromov.Standard.NpzCaratheodory.Mobius

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-koebe-step]` Koebe's square-root step: an embedding into the disc that omits `w₀` can
be improved by the factor `(1 + |w₀|) / (2 √|w₀|)`. -/
theorem lem_18_15_11 {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U) {p : ℂ} (hp : p ∈ U)
    {F : ℂ → ℂ} (hF : IsDiscEmbedding U p F) {w₀ : ℂ} (hw₀ : w₀ ∈ ball (0 : ℂ) 1)
    (hw₀' : w₀ ∉ F '' U) :
    ∃ F' : ℂ → ℂ, IsDiscEmbedding U p F' ∧
      ‖deriv F' p‖ * (2 * √‖w₀‖) = ‖deriv F p‖ * (1 + ‖w₀‖) := by
  obtain ⟨hFd, hFm, hFi, hFp, hFder⟩ := hF
  have ha : ‖w₀‖ < 1 := mem_ball_zero_iff.mp hw₀
  have hd0 : (1 : ℂ) - (starRingEnd ℂ) w₀ * w₀ ≠ 0 := mob_den_ne ha ha
  -- the map `g = mob w₀ ∘ F`
  have hgder : ∀ z ∈ U, HasDerivAt (fun z => mob w₀ (F z))
      ((1 - (starRingEnd ℂ) w₀ * w₀) / (1 - (starRingEnd ℂ) w₀ * F z) ^ 2 * deriv F z) z := by
    intro z hz
    have hFz : HasDerivAt F (deriv F z) z :=
      (hFd.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    exact (mob_hasDerivAt (mob_den_ne ha (mem_ball_zero_iff.mp (hFm hz)))).comp z hFz
  have hg : DifferentiableOn ℂ (fun z => mob w₀ (F z)) U :=
    fun z hz => (hgder z hz).differentiableAt.differentiableWithinAt
  have hg0 : ∀ z ∈ U, mob w₀ (F z) ≠ 0 := by
    intro z hz h
    rw [mob_eq_zero_iff ha (mem_ball_zero_iff.mp (hFm hz))] at h
    exact hw₀' ⟨z, hz, h⟩
  obtain ⟨q, hq, hq2⟩ := lem_18_11 hUo hUc hg hg0
  have hqm : MapsTo q U (ball 0 1) := by
    intro z hz
    have h1 : ‖q z‖ ^ 2 < 1 := by
      rw [← norm_pow, hq2 z hz]
      exact mem_ball_zero_iff.mp (mob_mem_ball ha (mem_ball_zero_iff.mp (hFm hz)))
    rw [mem_ball_zero_iff]
    nlinarith [norm_nonneg (q z)]
  have hqi : InjOn q U := by
    intro z1 h1 z2 h2 h
    have h3 : mob w₀ (F z1) = mob w₀ (F z2) := by rw [← hq2 z1 h1, ← hq2 z2 h2, h]
    exact hFi h1 h2 (mob_injOn ha (hFm h1) (hFm h2) h3)
  have hq0 : ∀ z ∈ U, q z ≠ 0 := by
    intro z hz h
    apply hg0 z hz
    rw [← hq2 z hz, h]
    simp
  -- `2 q q' = g'`
  have hqq : ∀ z ∈ U, 2 * q z * deriv q z =
      (1 - (starRingEnd ℂ) w₀ * w₀) / (1 - (starRingEnd ℂ) w₀ * F z) ^ 2 * deriv F z := by
    intro z hz
    have hqz : HasDerivAt q (deriv q z) z :=
      (hq.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    have h1 : HasDerivAt (fun z => q z * q z) (deriv q z * q z + q z * deriv q z) z :=
      hqz.mul hqz
    have h2 : (fun z => q z * q z) =ᶠ[nhds z] fun z => mob w₀ (F z) := by
      filter_upwards [hUo.mem_nhds hz] with y hy
      rw [← sq]
      exact hq2 y hy
    have h3 := (h2.hasDerivAt_iff.mp h1).unique (hgder z hz)
    linear_combination h3
  have hqd : ∀ z ∈ U, deriv q z ≠ 0 := by
    intro z hz h
    have h1 := hqq z hz
    rw [h, mul_zero] at h1
    have h2 : (1 - (starRingEnd ℂ) w₀ * w₀) / (1 - (starRingEnd ℂ) w₀ * F z) ^ 2 * deriv F z ≠ 0 :=
      mul_ne_zero (div_ne_zero hd0
        (pow_ne_zero 2 (mob_den_ne ha (mem_ball_zero_iff.mp (hFm hz))))) (hFder z hz)
    exact h2 h1.symm
  obtain ⟨hE, hEd⟩ := isDiscEmbedding_mob_comp hUo hq hqm hqi hqd hp
  refine ⟨_, hE, ?_⟩
  -- norms at `p`
  have hqp2 : ‖q p‖ ^ 2 = ‖w₀‖ := by
    rw [← norm_pow, hq2 p hp, hFp, mob]
    simp
  have hsq : ‖q p‖ = √‖w₀‖ := by
    rw [← hqp2, Real.sqrt_sq (norm_nonneg _)]
  have h1 := congrArg norm (hqq p hp)
  rw [hFp] at h1
  simp only [mul_zero, sub_zero, one_pow, div_one] at h1
  rw [norm_mul, norm_mul, norm_mul, one_sub_conj_mul_self, Complex.norm_real,
    Real.norm_of_nonneg (by nlinarith [norm_nonneg w₀] : (0 : ℝ) ≤ 1 - ‖w₀‖ ^ 2)] at h1
  simp only [Complex.norm_ofNat] at h1
  rw [hqp2] at hEd
  rw [hsq] at h1
  have hpos : 0 < 1 - ‖w₀‖ := by linarith
  have h5 : ‖deriv (fun z => mob (q p) (q z)) p‖ * (2 * √‖w₀‖) * (1 - ‖w₀‖) =
      ‖deriv F p‖ * (1 + ‖w₀‖) * (1 - ‖w₀‖) := by
    calc ‖deriv (fun z => mob (q p) (q z)) p‖ * (2 * √‖w₀‖) * (1 - ‖w₀‖)
        = 2 * √‖w₀‖ * (‖deriv (fun z => mob (q p) (q z)) p‖ * (1 - ‖w₀‖)) := by ring
      _ = 2 * √‖w₀‖ * ‖deriv q p‖ := by rw [hEd]
      _ = (1 - ‖w₀‖ ^ 2) * ‖deriv F p‖ := h1
      _ = ‖deriv F p‖ * (1 + ‖w₀‖) * (1 - ‖w₀‖) := by ring
  exact mul_right_cancel₀ hpos.ne' h5

end CConvexGromov.Paper

