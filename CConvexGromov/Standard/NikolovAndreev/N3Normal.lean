import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Paper.S18.Lem_18_23_12

/-!
# Helpers for node 18.28.3 (`lem:N-normal`)

An interior ball touching the boundary at `q` lies along the inward normal at `q`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.NikolovAndreev

open CConvexGromov Filter Topology

variable {n : ℕ}

/-- `dρ(q) v = ⟨∇ρ(q), v⟩` for the real inner product `⟨a, b⟩ = Re⟪a, b⟫_ℂ`. -/
theorem N3_fderiv_apply_eq_inner_realGrad (ρ : Cn n → ℝ) (q v : Cn n) :
    fderiv ℝ ρ q v = inner ℝ (realGrad ρ q) v := by
  rw [← re_inner_realGrad]
  rfl

/-- If `⟨q - x, v⟩ < 0`, then `q + s v ∈ B(x, ‖x - q‖)` for all small `s > 0`. -/
theorem N3_eventually_mem_ball {x q v : Cn n} (hv : inner ℝ (q - x) v < 0) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), q + s • v ∈ Metric.ball x ‖x - q‖ := by
  have hvne : 0 < ‖v‖ ^ 2 + 1 := by positivity
  have hpos : 0 < -2 * inner ℝ (q - x) v / (‖v‖ ^ 2 + 1) := div_pos (by linarith) hvne
  filter_upwards [Ioo_mem_nhdsGT hpos] with s hs
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev x q]
  have h1 : q + s • v - x = (q - x) + s • v := by abel
  have h2 : ‖q + s • v - x‖ ^ 2 < ‖q - x‖ ^ 2 := by
    rw [h1, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos hs.1, mul_pow]
    have hs2 : s * (‖v‖ ^ 2 + 1) < -2 * inner ℝ (q - x) v := (lt_div_iff₀ hvne).1 hs.2
    nlinarith [hs.1, sq_nonneg ‖v‖, mul_lt_mul_of_pos_left hs2 hs.1]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) h2

/-- Node 18.28.3: an interior ball touching the boundary at `q` lies along the inward normal. -/
theorem N3_normal {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {q : Cn n} {ρ : Cn n → ℝ}
    {U : Set (Cn n)} (hU : U ∈ 𝓝 q) (hiff : ∀ y ∈ U, y ∈ Ω ↔ ρ y < 0) (hq : q ∈ frontier Ω)
    (hρ : DifferentiableAt ℝ ρ q) (hgrad : realGrad ρ q ≠ 0)
    {x : Cn n} (hx : x ∈ Ω) (hball : Metric.ball x ‖x - q‖ ⊆ Ω) :
    x - q = -‖x - q‖ • unitNormal ρ q := by
  have hqΩ : q ∉ Ω := by
    rw [hΩ.frontier_eq] at hq
    exact hq.2
  have hxq : x - q ≠ 0 := sub_ne_zero.2 fun h => hqΩ (h ▸ hx)
  -- `ρ(q) = 0`
  have hρq : ρ q = 0 :=
    CConvexGromov.Paper.apply_eq_zero_of_local_defining hΩ isOpen_interior
      (mem_interior_iff_mem_nhds.2 hU) hq (fun y hy => hiff y (interior_subset hy))
      hρ.continuousAt
  -- `dρ(q) v ≤ 0` whenever `⟨q - x, v⟩ < 0`
  have key : ∀ v : Cn n, inner ℝ (q - x) v < 0 → fderiv ℝ ρ q v ≤ 0 := by
    intro v hv
    have hg : HasDerivAt (fun s : ℝ => ρ (q + s • v)) (fderiv ℝ ρ q v) 0 :=
      hρ.hasFDerivAt.hasLineDerivAt v
    have ht := (hasDerivAt_iff_tendsto_slope.1 hg).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    have hU' : ∀ᶠ s in 𝓝[>] (0 : ℝ), q + s • v ∈ U := by
      have hc : ContinuousAt (fun s : ℝ => q + s • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have : U ∈ 𝓝 ((fun s : ℝ => q + s • v) 0) := by simpa using hU
      exact (hc.eventually this).filter_mono nhdsWithin_le_nhds
    have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope (fun s : ℝ => ρ (q + s • v)) 0 s ≤ 0 := by
      filter_upwards [N3_eventually_mem_ball hv, hU', self_mem_nhdsWithin] with s hsB hsU hspos
      have hspos' : (0 : ℝ) < s := hspos
      have hneg : ρ (q + s • v) < 0 := (hiff _ hsU).1 (hball hsB)
      simp only [slope, vsub_eq_sub, sub_zero, zero_smul, add_zero, smul_eq_mul, hρq]
      exact (mul_neg_of_pos_of_neg (inv_pos.2 hspos') hneg).le
    exact le_of_tendsto ht hev
  have hfd : fderiv ℝ ρ q ≠ 0 := fun h => hgrad (by
    apply ext_inner_right ℝ
    intro v
    rw [← N3_fderiv_apply_eq_inner_realGrad, h]
    simp)
  -- `q - x` is a positive multiple of `∇ρ(q)`
  obtain ⟨c, hc, hEq⟩ := CConvexGromov.Paper.exists_pos_smul_of_neg_imp
    ((innerSL ℝ (q - x) : Cn n →L[ℝ] ℝ) : Cn n →ₗ[ℝ] ℝ) (fderiv ℝ ρ q : Cn n →ₗ[ℝ] ℝ)
    (fun h0 => hxq (by
      have h : inner ℝ (q - x) (q - x) = 0 := by
        have h1 := LinearMap.congr_fun h0 (q - x)
        simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.zero_apply] at h1
        exact h1
      rw [inner_self_eq_zero] at h
      rw [← neg_sub, h, neg_zero]))
    (fun h0 => hfd (ContinuousLinearMap.ext fun w => by
      simpa using LinearMap.congr_fun h0 w))
    (fun v hv => key v (by
      simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply] at hv
      exact hv))
  have hqx : q - x = c • realGrad ρ q := by
    apply ext_inner_right ℝ
    intro v
    have h := LinearMap.congr_fun hEq v
    simp only [ContinuousLinearMap.coe_coe, innerSL_apply_apply, LinearMap.smul_apply,
      smul_eq_mul] at h
    rw [real_inner_smul_left, ← N3_fderiv_apply_eq_inner_realGrad, h]
  have hxq' : x - q = -(c • realGrad ρ q) := by rw [← hqx, neg_sub]
  have hn : ‖x - q‖ = c * ‖realGrad ρ q‖ := by
    rw [hxq', norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hc]
  rw [hn, hxq', unitNormal, smul_smul, neg_mul, neg_smul, mul_assoc,
    mul_inv_cancel₀ (norm_ne_zero_iff.2 hgrad), mul_one]

end CConvexGromov.Standard.NikolovAndreev
