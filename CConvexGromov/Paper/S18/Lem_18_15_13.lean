import CConvexGromov.Standard.NpzCaratheodory.Basic
import CConvexGromov.Standard.NpzCaratheodory.Mobius
import CConvexGromov.Paper.S18.Lem_18_11

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-embed-exists]` A proper open simply connected subset of `ℂ` has a disc embedding.
(Steps 1 and 2 of the classical proof of the Riemann mapping theorem; Mathlib has them only as
private lemmas in `Mathlib/Analysis/Complex/RiemannMapping.lean`.) -/
theorem lem_18_15_13 {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U) (hU : U ≠ univ)
    {p : ℂ} (hp : p ∈ U) :
    ∃ F : ℂ → ℂ, IsDiscEmbedding U p F := by
  obtain ⟨c, hc⟩ : ∃ c, c ∉ U := by
    by_contra h
    push Not at h
    exact hU (eq_univ_of_forall h)
  have hg : DifferentiableOn ℂ (fun z : ℂ => z - c) U :=
    (differentiable_id.sub_const c).differentiableOn
  have hg0 : ∀ z ∈ U, z - c ≠ 0 := fun z hz h => hc (by rwa [sub_eq_zero.mp h] at hz)
  obtain ⟨q, hq, hq2⟩ := lem_18_11 hUo hUc hg hg0
  have hq0 : ∀ z ∈ U, q z ≠ 0 := by
    intro z hz h
    apply hg0 z hz
    rw [← hq2 z hz, h]
    simp
  have hqi : InjOn q U := by
    intro z1 h1 z2 h2 h
    have h3 : z1 - c = z2 - c := by rw [← hq2 z1 h1, ← hq2 z2 h2, h]
    linear_combination h3
  have hqq : ∀ z ∈ U, 2 * q z * deriv q z = 1 := by
    intro z hz
    have hqz : HasDerivAt q (deriv q z) z :=
      (hq.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    have h1 : HasDerivAt (fun z => q z * q z) (deriv q z * q z + q z * deriv q z) z :=
      hqz.mul hqz
    have h2 : (fun z => q z * q z) =ᶠ[nhds z] fun z => z - c := by
      filter_upwards [hUo.mem_nhds hz] with y hy
      rw [← sq]
      exact hq2 y hy
    have h3 := (h2.hasDerivAt_iff.mp h1).unique ((hasDerivAt_id z).sub_const c)
    linear_combination h3
  have hqd : ∀ z ∈ U, deriv q z ≠ 0 := by
    intro z hz h
    have h1 := hqq z hz
    rw [h, mul_zero] at h1
    exact zero_ne_one h1
  have hnhds : q '' U ∈ nhds (q p) := by
    have hs : HasStrictDerivAt q (deriv q p) p :=
      (hq.analyticAt (hUo.mem_nhds hp)).hasStrictDerivAt
    rw [← hs.map_nhds_eq (hqd p hp)]
    exact Filter.image_mem_map (hUo.mem_nhds hp)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  have hfar : ∀ z ∈ U, ε ≤ ‖q z + q p‖ := by
    intro z hz
    by_contra hlt
    push Not at hlt
    have hmem : -q z ∈ ball (q p) ε := by
      rw [mem_ball, dist_eq_norm, show -q z - q p = -(q z + q p) by ring, norm_neg]
      exact hlt
    obtain ⟨y, hy, hyq⟩ := hball hmem
    have h3 : y - c = z - c := by
      rw [← hq2 y hy, ← hq2 z hz, hyq]
      ring
    have h4 : y = z := by linear_combination h3
    rw [h4] at hyq
    have h5 : q z = 0 := by linear_combination hyq / 2
    exact hq0 z hz h5
  have hne : ∀ z ∈ U, q z + q p ≠ 0 := by
    intro z hz h
    have h1 := hfar z hz
    rw [h, norm_zero] at h1
    linarith
  have hc2 : ((ε / 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (ε / 2 : ℝ) ≠ 0)
  have hfder : ∀ z ∈ U, HasDerivAt (fun z => ((ε / 2 : ℝ) : ℂ) / (q z + q p))
      (-(((ε / 2 : ℝ) : ℂ) * deriv q z) / (q z + q p) ^ 2) z := by
    intro z hz
    have hqz : HasDerivAt q (deriv q z) z :=
      (hq.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    have h1 := (hasDerivAt_const z (((ε / 2 : ℝ) : ℂ))).div (hqz.add_const (q p)) (hne z hz)
    have h2 : (0 * (q z + q p) - ((ε / 2 : ℝ) : ℂ) * deriv q z) / (q z + q p) ^ 2 =
        -(((ε / 2 : ℝ) : ℂ) * deriv q z) / (q z + q p) ^ 2 := by
      congr 1
      ring
    rw [h2] at h1
    exact h1
  have hf : DifferentiableOn ℂ (fun z => ((ε / 2 : ℝ) : ℂ) / (q z + q p)) U :=
    fun z hz => (hfder z hz).differentiableAt.differentiableWithinAt
  have hfm : MapsTo (fun z => ((ε / 2 : ℝ) : ℂ) / (q z + q p)) U (ball 0 1) := by
    intro z hz
    have h1 := hfar z hz
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      div_lt_one (lt_of_lt_of_le hε h1)]
    linarith
  have hfi : InjOn (fun z => ((ε / 2 : ℝ) : ℂ) / (q z + q p)) U := by
    intro z1 h1 z2 h2 h
    simp only at h
    rw [div_eq_div_iff (hne z1 h1) (hne z2 h2)] at h
    have h3 := mul_left_cancel₀ hc2 h
    exact hqi h1 h2 (by linear_combination -h3)
  have hfd : ∀ z ∈ U, deriv (fun z => ((ε / 2 : ℝ) : ℂ) / (q z + q p)) z ≠ 0 := by
    intro z hz
    rw [(hfder z hz).deriv]
    exact div_ne_zero (neg_ne_zero.mpr (mul_ne_zero hc2 (hqd z hz))) (pow_ne_zero 2 (hne z hz))
  exact ⟨_, (isDiscEmbedding_mob_comp hUo hf hfm hfi hfd hp).1⟩

end CConvexGromov.Paper

