import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Standard.NikolovAndreev.N6Paraboloid
import CConvexGromov.Paper.S18.Lem_18_28_1

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- `[lem:N-paraboloid]` (18.28.6) The Dini paraboloid lies in `Ω`: given `r₁` as in node
18.28.4 and the flatness of node 18.28.5, there is `r₂ ∈ (0, r₁/8]` with `w(4r₂) < 1/4` such that
`G(q) = {q + s n + τ : ⟨τ, n⟩ = 0, ‖τ‖ < r₂, ‖τ‖ w̃(‖τ‖) < s < r₂} ⊂ Ω` for every
`q ∈ ∂Ω ∩ B(p, r₁/2)`, `n = -ν(q)`. -/
theorem lem_18_28_6 {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} (C : DiniChart Ω p) (hΩ : IsOpen Ω)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁' : r₁ ≤ 1 / 10)
    (hsub : Metric.ball p (5 * r₁) ⊆ C.V ∩ Metric.ball p C.r)
    (hflat : ∀ q₁ ∈ frontier Ω ∩ Metric.ball p r₁, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r₁,
        |inner ℝ (q₂ - q₁) (unitNormal C.ρ q₁)| ≤ 2 * ‖q₂ - q₁‖ * C.w (2 * ‖q₂ - q₁‖)) :
    ∃ r₂ : ℝ, 0 < r₂ ∧ r₂ ≤ r₁ / 8 ∧ C.w (4 * r₂) < 1 / 4 ∧
      ∀ q ∈ frontier Ω ∩ Metric.ball p (r₁ / 2),
        diniParaboloid C.w q (-unitNormal C.ρ q) r₂ ⊆ Ω := by
  obtain ⟨hw0, hsmall, -, -, -⟩ := lem_18_28_1 C.w C.w_zero C.w_mono C.w_integrable
  obtain ⟨a, ⟨ha0, ha1⟩, ha⟩ := hsmall (1 / 8) (by norm_num)
  have hr₂ : 0 < min (r₁ / 8) (a / 4) := lt_min (by linarith) (by linarith)
  have hr₂a : 4 * min (r₁ / 8) (a / 4) ≤ a := by
    have := min_le_right (r₁ / 8) (a / 4); linarith
  have hr₂r : min (r₁ / 8) (a / 4) ≤ r₁ / 8 := min_le_left _ _
  set r₂ := min (r₁ / 8) (a / 4) with hr₂def
  have hw4 : C.w (4 * r₂) ≤ 1 / 8 := ha _ ⟨by linarith, hr₂a⟩
  refine ⟨r₂, hr₂, hr₂r, by linarith, ?_⟩
  rintro q ⟨hqΩ, hqp⟩
  have hq5 : q ∈ Metric.ball p (5 * r₁) := Metric.ball_subset_ball (by linarith) hqp
  have hqV : q ∈ C.V := (hsub hq5).1
  have hqr : q ∈ Metric.ball p C.r := (hsub hq5).2
  have hgrad : realGrad C.ρ q ≠ 0 := C.grad_ne q ⟨hqΩ, hqr⟩
  have hν : ‖unitNormal C.ρ q‖ = 1 := norm_unitNormal hgrad
  have hqp' : ‖q - p‖ < r₁ / 2 := by rw [← dist_eq_norm]; exact hqp
  set ν := unitNormal C.ρ q with hνdef
  -- (b) the paraboloid is preconnected
  have hconn : IsPreconnected (diniParaboloid C.w q (-ν) r₂) :=
    isPreconnected_diniParaboloid hw0 C.w_mono hr₂ (by linarith) q (-ν)
  -- (a) the paraboloid does not meet the boundary
  have hfr : ∀ x ∈ diniParaboloid C.w q (-ν) r₂, x ∉ frontier Ω := by
    rintro x ⟨s, τ, hτe, hτ, hs, hsr, rfl⟩ hx
    have hτν : inner ℝ τ ν = 0 := by rw [inner_neg_right] at hτe; linarith
    have hwτ0 : 0 ≤ C.w (4 * ‖τ‖) := hw0 _ ⟨by positivity, by linarith⟩
    have hs0 : 0 < s := by
      have : 0 ≤ ‖τ‖ * wTilde C.w ‖τ‖ := by
        unfold wTilde; exact mul_nonneg (norm_nonneg _) (by linarith)
      linarith
    have hdiff : q + s • -ν + τ - q = -(s • ν) + τ := by rw [smul_neg]; abel
    have hd : ‖q + s • -ν + τ - q‖ ≤ s + ‖τ‖ := by
      rw [hdiff]
      calc ‖-(s • ν) + τ‖ ≤ ‖-(s • ν)‖ + ‖τ‖ := norm_add_le _ _
        _ = s + ‖τ‖ := by rw [norm_neg, norm_smul, hν, Real.norm_of_nonneg hs0.le, mul_one]
    have hxball : q + s • -ν + τ ∈ Metric.ball p r₁ := by
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖q + s • -ν + τ - p‖ ≤ ‖q + s • -ν + τ - q‖ + ‖q - p‖ := by
            have := norm_add_le (q + s • -ν + τ - q) (q - p)
            rwa [sub_add_sub_cancel] at this
        _ < r₁ := by linarith
    have hfl := hflat q ⟨hqΩ, Metric.ball_subset_ball (by linarith) hqp⟩ _ ⟨hx, hxball⟩
    have hin : inner ℝ (q + s • -ν + τ - q) ν = -s := by
      rw [hdiff, inner_add_left, inner_neg_left, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hν, hτν]
      ring
    rw [hin, abs_neg, abs_of_pos hs0] at hfl
    have hd0 : 0 ≤ ‖q + s • -ν + τ - q‖ := norm_nonneg _
    set d := ‖q + s • -ν + τ - q‖ with hddef
    have h2 : 0 ≤ C.w (2 * d) := hw0 _ ⟨by linarith, by linarith⟩
    rcases le_or_gt s ‖τ‖ with h | h
    · have h1 : C.w (2 * d) ≤ C.w (4 * ‖τ‖) :=
        C.w_mono ⟨by linarith, by linarith⟩ ⟨by positivity, by linarith⟩ (by linarith)
      have : s ≤ ‖τ‖ * wTilde C.w ‖τ‖ := by
        unfold wTilde
        nlinarith [mul_le_mul_of_nonneg_left h1 hd0, mul_le_mul_of_nonneg_right
          (show d ≤ 2 * ‖τ‖ by linarith) hwτ0]
      linarith
    · have h1 : C.w (2 * d) ≤ C.w (4 * r₂) :=
        C.w_mono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      nlinarith [mul_le_mul_of_nonneg_left h1 hd0]
  -- (c) the paraboloid meets `Ω`
  have hmeet : (diniParaboloid C.w q (-ν) r₂ ∩ Ω).Nonempty := by
    have hdiff : DifferentiableAt ℝ C.ρ q :=
      (C.contDiffOn.differentiableOn one_ne_zero q hqV).differentiableAt (C.isOpen_V.mem_nhds hqV)
    have hfd : fderiv ℝ C.ρ q (-ν) < 0 := by
      have he : fderiv ℝ C.ρ q (-ν) = inner ℝ (realGrad C.ρ q) (-ν) := by
        rw [← re_inner_realGrad]; rfl
      have hg : 0 < ‖realGrad C.ρ q‖ := norm_pos_iff.2 hgrad
      rw [he, hνdef, unitNormal, inner_neg_right, real_inner_smul_right,
        real_inner_self_eq_norm_sq]
      have : ‖realGrad C.ρ q‖⁻¹ * ‖realGrad C.ρ q‖ ^ 2 = ‖realGrad C.ρ q‖ := by
        field_simp
      rw [this]; linarith
    obtain ⟨s, hs0, hsr, hneg⟩ := exists_pos_lt_neg_of_fderiv_neg hdiff
      (C.eq_zero_of_mem_frontier q hqV hqΩ) hfd hr₂
    have hmemG : q + s • -ν ∈ diniParaboloid C.w q (-ν) r₂ :=
      ⟨s, 0, by simp, by simpa using hr₂, by rw [norm_zero, zero_mul]; exact hs0, hsr,
        by simp⟩
    have hmemV : q + s • -ν ∈ C.V := by
      refine (hsub ?_).1
      rw [Metric.mem_ball, dist_eq_norm]
      calc ‖q + s • -ν - p‖ ≤ ‖s • -ν‖ + ‖q - p‖ := by
            rw [show q + s • -ν - p = s • -ν + (q - p) by abel]; exact norm_add_le _ _
        _ = s + ‖q - p‖ := by rw [norm_smul, norm_neg, hν, Real.norm_of_nonneg hs0.le, mul_one]
        _ < 5 * r₁ := by linarith
    exact ⟨_, hmemG, (C.mem_iff _ hmemV).2 hneg⟩
  -- (d) a preconnected set meeting `Ω` and not `∂Ω` lies in `Ω`
  refine hconn.subset_of_closure_inter_subset hΩ hmeet ?_
  rintro x ⟨hxc, hxG⟩
  rw [closure_eq_self_union_frontier] at hxc
  rcases hxc with h | h
  · exact h
  · exact absurd h (hfr x hxG)

end CConvexGromov.Paper
