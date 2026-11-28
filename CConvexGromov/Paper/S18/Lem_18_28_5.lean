import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Standard.NikolovAndreev.N5Flat

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- `[lem:N-flat]` (18.28.5) Dini flatness of the boundary: with `r₁` and the boundary curves of
node 18.28.4, `|⟨q₂ - q₁, ν(q₁)⟩| ≤ 2‖q₂ - q₁‖ w(2‖q₂ - q₁‖)` for `q₁, q₂ ∈ ∂Ω ∩ B(p, r₁)`. -/
theorem lem_18_28_5 {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} (C : DiniChart Ω p) (hΩ : IsOpen Ω)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁' : r₁ ≤ 1 / 10)
    (hsub : Metric.ball p (5 * r₁) ⊆ C.V ∩ Metric.ball p C.r)
    (hcurve : ∀ q₁ ∈ frontier Ω ∩ Metric.ball p r₁, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r₁,
        ∃ γ : ℝ → Cn n, γ 0 = q₁ ∧ γ 1 = q₂ ∧ ContinuousOn γ (Set.Icc 0 1) ∧
          (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frontier Ω ∧ ‖γ t - q₁‖ ≤ 2 * ‖q₂ - q₁‖) ∧
          (∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ 2 * ‖q₂ - q₁‖ ∧
            inner ℝ (deriv γ t) (unitNormal C.ρ (γ t)) = 0)) :
    ∀ q₁ ∈ frontier Ω ∩ Metric.ball p r₁, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r₁,
        |inner ℝ (q₂ - q₁) (unitNormal C.ρ q₁)| ≤ 2 * ‖q₂ - q₁‖ * C.w (2 * ‖q₂ - q₁‖) := by
  intro q₁ hq₁ q₂ hq₂
  obtain ⟨γ, hγ0, hγ1, hγc, hγb, hγd⟩ := hcurve q₁ hq₁ q₂ hq₂
  set v : Cn n := unitNormal C.ρ q₁ with hv
  set d : ℝ := ‖q₂ - q₁‖ with hd
  -- sizes: `‖q₂ - q₁‖ < 2 r₁`, so `2‖q₂ - q₁‖ ≤ 1`
  have hd_lt : d < 2 * r₁ := by
    have h1 : dist q₂ p < r₁ := hq₂.2
    have h2 : dist q₁ p < r₁ := hq₁.2
    calc d = dist q₂ q₁ := (dist_eq_norm q₂ q₁).symm
      _ ≤ dist q₂ p + dist q₁ p := dist_triangle_right q₂ q₁ p
      _ < 2 * r₁ := by linarith
  have hd0 : 0 ≤ d := norm_nonneg _
  have h2d_le : 2 * d ≤ 1 := by linarith
  -- `q₁` and the curve lie in `∂Ω ∩ B(p, r)`
  have hq₁r : q₁ ∈ frontier Ω ∩ Metric.ball p C.r := by
    refine ⟨hq₁.1, (hsub ?_).2⟩
    exact Metric.ball_subset_ball (by linarith) hq₁.2
  have hγr : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ frontier Ω ∩ Metric.ball p C.r := by
    intro t ht
    refine ⟨(hγb t ht).1, (hsub ?_).2⟩
    rw [Metric.mem_ball]
    have h1 : dist (γ t) q₁ ≤ 2 * d := by rw [dist_eq_norm]; exact (hγb t ht).2
    have h2 : dist q₁ p < r₁ := hq₁.2
    calc dist (γ t) p ≤ dist (γ t) q₁ + dist q₁ p := dist_triangle _ _ _
      _ < 5 * r₁ := by linarith
  -- mean value theorem for `G(t) = ⟨γ(t) - q₁, ν(q₁)⟩`
  obtain ⟨c, hc, hcG⟩ := n5_exists_inner_eq v hγc (fun t ht => (hγd t ht).1)
  rw [hγ0, hγ1] at hcG
  rw [hcG]
  -- bound on `G'(c) = ⟨γ'(c), ν(q₁) - ν(γ(c))⟩`
  have hcI : c ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hc
  obtain ⟨-, hγ'c, horth⟩ := hγd c hc
  have hrew : inner ℝ (deriv γ c) v =
      inner ℝ (deriv γ c) (v - unitNormal C.ρ (γ c)) := by
    rw [inner_sub_right, horth, sub_zero]
  rw [hrew]
  have hdini : ‖v - unitNormal C.ρ (γ c)‖ ≤ C.w ‖q₁ - γ c‖ := C.dini q₁ hq₁r (γ c) (hγr c hcI)
  have hdist : ‖q₁ - γ c‖ ≤ 2 * d := by rw [norm_sub_rev]; exact (hγb c hcI).2
  have hwle : C.w ‖q₁ - γ c‖ ≤ C.w (2 * d) :=
    C.w_mono ⟨norm_nonneg _, hdist.trans h2d_le⟩ ⟨by linarith, h2d_le⟩ hdist
  calc |inner ℝ (deriv γ c) (v - unitNormal C.ρ (γ c))|
      ≤ ‖deriv γ c‖ * ‖v - unitNormal C.ρ (γ c)‖ := abs_real_inner_le_norm _ _
    _ ≤ (2 * d) * C.w (2 * d) := by
        apply mul_le_mul hγ'c (hdini.trans hwle) (norm_nonneg _) (by linarith)

end CConvexGromov.Paper
