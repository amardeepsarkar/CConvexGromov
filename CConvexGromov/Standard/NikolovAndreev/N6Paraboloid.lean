import CConvexGromov.Standard.NikolovAndreev.Defs
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Helpers for node 18.28.6 (`lem:N-paraboloid`)

* `mul_wTilde_le`: `t ↦ t · w̃(t)` is monotone on `[0, 1/4]` for a nonnegative monotone `w`.
* `isPreconnected_diniParaboloid`: the Dini paraboloid is preconnected (step (b) of the plan).
* `exists_pos_lt_neg_of_fderiv_neg`: a function vanishing at `q` with negative derivative in the
 direction `e` is negative at `q + s e` for some small `s > 0` (step (c) of the plan).
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.NikolovAndreev

open CConvexGromov Filter Topology

variable {n : ℕ}

/-- `t ↦ t · w̃(t)` is monotone on `[0, 1/4]` when `w` is nonnegative and monotone on `[0,1]`. -/
theorem mul_wTilde_le {w : ℝ → ℝ} (hw0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hm : MonotoneOn w (Set.Icc 0 1)) {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 4 * b ≤ 1) :
    a * wTilde w a ≤ b * wTilde w b := by
  unfold wTilde
  have h1 : w (4 * a) ≤ w (4 * b) :=
    hm ⟨by linarith, by linarith⟩ ⟨by linarith, hb⟩ (by linarith)
  have h2 : 0 ≤ w (4 * a) := hw0 _ ⟨by linarith, by linarith⟩
  nlinarith [mul_nonneg (sub_nonneg.2 hab) h2, mul_nonneg (ha.trans hab) (sub_nonneg.2 h1)]

/-- The Dini paraboloid is preconnected: every point `q + s e + τ` is joined inside it to
`q + s e` by shrinking `τ`, and then along the axis to the base point `q + (r₂/2) e`. -/
theorem isPreconnected_diniParaboloid {w : ℝ → ℝ} (hw0 : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w t)
    (hm : MonotoneOn w (Set.Icc 0 1)) {r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂' : 4 * r₂ ≤ 1) (q e : Cn n) :
    IsPreconnected (diniParaboloid w q e r₂) := by
  refine isPreconnected_of_forall (q + (r₂ / 2) • e) ?_
  rintro y ⟨s, τ, hτe, hτ, hs, hsr, rfl⟩
  have hwτ : 0 ≤ ‖τ‖ * wTilde w ‖τ‖ := by
    refine mul_nonneg (norm_nonneg _) ?_
    unfold wTilde
    have := hw0 (4 * ‖τ‖) ⟨by positivity, by linarith [norm_nonneg τ]⟩
    linarith
  have hs0 : 0 < s := lt_of_le_of_lt hwτ hs
  refine ⟨(fun t : ℝ => q + s • e + t • τ) '' Set.Icc 0 1 ∪
    (fun u : ℝ => q + u • e) '' Set.uIcc s (r₂ / 2), ?_, ?_, ?_, ?_⟩
  · rintro x (⟨t, ⟨ht0, ht1⟩, rfl⟩ | ⟨u, hu, rfl⟩)
    · refine ⟨s, t • τ, ?_, ?_, ?_, hsr, rfl⟩
      · rw [real_inner_smul_left, hτe, mul_zero]
      · rw [norm_smul, Real.norm_of_nonneg ht0]
        nlinarith [norm_nonneg τ]
      · rw [norm_smul, Real.norm_of_nonneg ht0]
        calc t * ‖τ‖ * wTilde w (t * ‖τ‖) ≤ ‖τ‖ * wTilde w ‖τ‖ :=
              mul_wTilde_le hw0 hm (by positivity) (by nlinarith [norm_nonneg τ]) (by linarith)
          _ < s := hs
    · have hu' : u ∈ Set.Icc (min s (r₂ / 2)) (max s (r₂ / 2)) := hu
      refine ⟨u, 0, by simp, by simpa using hr₂, ?_, ?_, by simp⟩
      · rw [norm_zero, zero_mul]
        exact lt_of_lt_of_le (lt_min hs0 (by linarith)) hu'.1
      · exact lt_of_le_of_lt hu'.2 (max_lt hsr (by linarith))
  · exact Or.inr ⟨r₂ / 2, Set.right_mem_uIcc, rfl⟩
  · exact Or.inl ⟨1, ⟨zero_le_one, le_refl _⟩, by simp⟩
  · refine IsPreconnected.union (q + s • e) ?_ ?_ ?_ ?_
    · exact ⟨0, ⟨le_refl _, zero_le_one⟩, by simp⟩
    · exact ⟨s, Set.left_mem_uIcc, rfl⟩
    · exact isPreconnected_Icc.image _ (by fun_prop)
    · exact isPreconnected_uIcc.image _ (by fun_prop)

/-- If `ρ(q) = 0` and `dρ_q(e) < 0`, then `ρ(q + s e) < 0` for some `s ∈ (0, r)`. -/
theorem exists_pos_lt_neg_of_fderiv_neg {ρ : Cn n → ℝ} {q e : Cn n}
    (hd : DifferentiableAt ℝ ρ q) (hq : ρ q = 0) (hneg : fderiv ℝ ρ q e < 0) {r : ℝ}
    (hr : 0 < r) : ∃ s : ℝ, 0 < s ∧ s < r ∧ ρ (q + s • e) < 0 := by
  have h1 : HasDerivAt (fun u : ℝ => q + u • e) e 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add q
  have h2 : HasFDerivAt ρ (fderiv ℝ ρ q) (q + (0 : ℝ) • e) := by
    simpa using hd.hasFDerivAt
  have hD : HasDerivAt (fun u : ℝ => ρ (q + u • e)) (fderiv ℝ ρ q e) 0 :=
    h2.comp_hasDerivAt (0 : ℝ) h1
  have ht : Tendsto (slope (fun u : ℝ => ρ (q + u • e)) 0) (𝓝[>] (0 : ℝ))
      (𝓝 (fderiv ℝ ρ q e)) :=
    hD.tendsto_slope.mono_left (nhdsWithin_mono _ fun x hx => ne_of_gt hx)
  have hev : ∀ᶠ u in 𝓝[>] (0 : ℝ), slope (fun u : ℝ => ρ (q + u • e)) 0 u < 0 :=
    ht.eventually (gt_mem_nhds hneg)
  obtain ⟨u, hu1, hu2⟩ := (hev.and (Ioo_mem_nhdsGT hr)).exists
  refine ⟨u, hu2.1, hu2.2, ?_⟩
  rw [slope_def_field, zero_smul, add_zero, hq, sub_zero, sub_zero] at hu1
  by_contra h
  exact absurd hu1 (not_lt.2 (div_nonneg (not_lt.1 h) hu2.1.le))

end CConvexGromov.Standard.NikolovAndreev
