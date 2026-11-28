import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Standard.NikolovAndreev.N4Curve

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- The real inner product on `Cn n` is the real part of the Hermitian one. -/
private theorem N4_inner_eq_re {n : ℕ} (x y : Cn n) : inner ℝ x y = (inner ℂ x y).re := rfl

/-- Choice of `r₁` (step (1) of node 18.28.4): the standing hypothesis `N4Hyp` holds on
`B(p, 5r₁)` for `e = ν(p)`, `a = ‖∇ρ(p)‖`. -/
private theorem N4_choose_r {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} (C : DiniChart Ω p) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 / 10 ∧ Metric.ball p (5 * r₁) ⊆ C.V ∩ Metric.ball p C.r ∧
      N4Hyp C.ρ p (5 * r₁) (unitNormal C.ρ p) ‖realGrad C.ρ p‖ := by
  have hpV := C.mem_V
  have hG : realGrad C.ρ p ≠ 0 := C.grad_ne p ⟨C.mem_frontier, Metric.mem_ball_self C.r_pos⟩
  have ha : 0 < ‖realGrad C.ρ p‖ := norm_pos_iff.2 hG
  have hcont : ContinuousOn (fderiv ℝ C.ρ) C.V :=
    C.contDiffOn.continuousOn_fderiv_of_isOpen C.isOpen_V le_rfl
  have hcp : ContinuousAt (fderiv ℝ C.ρ) p := hcont.continuousAt (C.isOpen_V.mem_nhds hpV)
  obtain ⟨δ, hδ, hδc⟩ := Metric.continuousAt_iff.1 hcp (‖realGrad C.ρ p‖ / 4) (by positivity)
  obtain ⟨δ', hδ'0, hδ'V⟩ := Metric.isOpen_iff.1 C.isOpen_V p hpV
  set m := min (min δ δ') (min C.r (1 / 2)) with hm
  have hm0 : 0 < m := lt_min (lt_min hδ hδ'0) (lt_min C.r_pos (by norm_num))
  have hmδ : m ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hmδ' : m ≤ δ' := (min_le_left _ _).trans (min_le_right _ _)
  have hmr : m ≤ C.r := (min_le_right _ _).trans (min_le_left _ _)
  have hmh : m ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hball : ∀ x ∈ Metric.ball p (5 * (m / 5)), dist x p < m := by
    intro x hx
    rw [Metric.mem_ball] at hx
    linarith
  have hV : ∀ x ∈ Metric.ball p (5 * (m / 5)), x ∈ C.V := fun x hx =>
    hδ'V (Metric.mem_ball.2 (lt_of_lt_of_le (hball x hx) hmδ'))
  refine ⟨m / 5, by positivity, by linarith, fun x hx => ⟨hV x hx, ?_⟩, ?_⟩
  · exact Metric.mem_ball.2 (lt_of_lt_of_le (hball x hx) hmr)
  refine ⟨ha, norm_unitNormal hG, fun x hx => ?_, fun x hx v => ?_⟩
  · exact (C.contDiffOn.contDiffAt (C.isOpen_V.mem_nhds (hV x hx))).differentiableAt
      (by norm_num)
  · have hclose : ‖fderiv ℝ C.ρ x - fderiv ℝ C.ρ p‖ < ‖realGrad C.ρ p‖ / 4 := by
      rw [← dist_eq_norm]
      exact hδc (lt_of_lt_of_le (hball x hx) hmδ)
    have hp_eq : ‖realGrad C.ρ p‖ * inner ℝ (unitNormal C.ρ p) v = fderiv ℝ C.ρ p v := by
      rw [unitNormal, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul,
        N4_inner_eq_re, re_inner_realGrad]
    rw [hp_eq, ← sub_apply, ← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ v).trans
      (mul_le_mul_of_nonneg_right hclose.le (norm_nonneg v))

/-- `[lem:N-curve]` (18.28.4) A short curve in the boundary: in a chart there is `r₁ ∈ (0, 1/10]`
with `B(p, 5r₁) ⊂ V ∩ B(p, r)` such that any `q₁, q₂ ∈ ∂Ω ∩ B(p, r₁)` are joined by a curve `γ` in
`∂Ω`, continuous on `[0,1]` and differentiable on `(0,1)`, with `‖γ - q₁‖ ≤ 2‖q₂ - q₁‖`,
`‖γ'‖ ≤ 2‖q₂ - q₁‖` and `⟨γ', ν(γ)⟩ = 0`. -/
theorem lem_18_28_4 {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} (C : DiniChart Ω p) (hΩ : IsOpen Ω) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ r₁ ≤ 1 / 10 ∧ Metric.ball p (5 * r₁) ⊆ C.V ∩ Metric.ball p C.r ∧
      ∀ q₁ ∈ frontier Ω ∩ Metric.ball p r₁, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r₁,
        ∃ γ : ℝ → Cn n, γ 0 = q₁ ∧ γ 1 = q₂ ∧ ContinuousOn γ (Set.Icc 0 1) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frontier Ω ∧ ‖γ t - q₁‖ ≤ 2 * ‖q₂ - q₁‖) ∧
          (∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ 2 * ‖q₂ - q₁‖ ∧
            inner ℝ (deriv γ t) (unitNormal C.ρ (γ t)) = 0) := by
  obtain ⟨r₁, hr₁, hr₁', hsub, H⟩ := N4_choose_r C
  refine ⟨r₁, hr₁, hr₁', hsub, ?_⟩
  rintro q₁ ⟨hq₁f, hq₁⟩ q₂ ⟨hq₂f, hq₂⟩
  have hball : Metric.ball p r₁ ⊆ Metric.ball p (5 * r₁) :=
    Metric.ball_subset_ball (by linarith)
  have hz₁ : C.ρ q₁ = 0 := C.eq_zero_of_mem_frontier q₁ (hsub (hball hq₁)).1 hq₁f
  have hz₂ : C.ρ q₂ = 0 := C.eq_zero_of_mem_frontier q₂ (hsub (hball hq₂)).1 hq₂f
  obtain ⟨γ, h0, h1, hcont, hI, hD⟩ := H.exists_curve hq₁ hq₂ hz₁ hz₂
  refine ⟨γ, h0, h1, hcont, fun t ht => ⟨?_, (hI t ht).2.2⟩, fun t ht => ?_⟩
  · -- `γ t ∈ ∂Ω`
    obtain ⟨hγB, hγ0, -⟩ := hI t ht
    have hγV : γ t ∈ C.V := (hsub hγB).1
    have hnot : γ t ∉ Ω := fun h => by
      have := (C.mem_iff _ hγV).1 h
      linarith
    have hcl : γ t ∈ closure Ω := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      have hη : 0 < 5 * r₁ - dist (γ t) p := by
        have := Metric.mem_ball.1 hγB
        linarith
      set s := min ε (5 * r₁ - dist (γ t) p) / 2 with hs_def
      have hs : 0 < s := by positivity
      have hdist : dist (γ t) (γ t - s • unitNormal C.ρ p) = s := by
        rw [dist_eq_norm, sub_sub_cancel, norm_smul, H.norm_e, mul_one, Real.norm_eq_abs,
          abs_of_pos hs]
      have hsle : s < 5 * r₁ - dist (γ t) p := by
        have := min_le_right ε (5 * r₁ - dist (γ t) p)
        linarith
      have hmem : γ t - s • unitNormal C.ρ p ∈ Metric.ball p (5 * r₁) := by
        rw [Metric.mem_ball]
        have := dist_triangle (γ t - s • unitNormal C.ρ p) (γ t) p
        rw [dist_comm] at hdist
        linarith
      refine ⟨γ t - s • unitNormal C.ρ p, ?_, ?_⟩
      · refine (C.mem_iff _ (hsub hmem).1).2 ?_
        have := H.sub_smul_lt hγB hs hmem
        linarith
      · rw [hdist]
        have := min_le_left ε (5 * r₁ - dist (γ t) p)
        linarith
    rw [frontier, hΩ.interior_eq]
    exact ⟨hcl, hnot⟩
  · obtain ⟨hdiff, hnorm, horth⟩ := hD t ht
    refine ⟨hdiff, hnorm, ?_⟩
    rw [unitNormal, real_inner_smul_right, real_inner_comm, N4_inner_eq_re, re_inner_realGrad,
      horth, mul_zero]

end CConvexGromov.Paper
