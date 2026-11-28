import CConvexGromov.Standard.NikolovAndreev.Defs

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- If an open ball around `z` lies in the open set `Ω` and `∂Ω ≠ ∅`, its radius is at most
`δ(z)`. -/
private lemma lem_18_28_7_le_bdist {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hfr : (frontier Ω).Nonempty) {z : Cn n} {r : ℝ} (hball : Metric.ball z r ⊆ Ω) :
    r ≤ bdist Ω z := by
  by_contra h
  obtain ⟨y, hy, hyd⟩ := (Metric.infDist_lt_iff hfr).1 (not_le.1 h)
  have hyΩ : y ∈ Ω := hball (by rw [Metric.mem_ball, dist_comm]; exact hyd)
  have : y ∈ Ω ∩ frontier Ω := ⟨hyΩ, hy⟩
  rw [hΩ.inter_frontier_eq] at this
  exact this

/-- The ball `B(q + s e, s/2)` lies in the Dini paraboloid around the unit vector `e`, when
`0 < s ≤ r₂/2` and `0 ≤ w̃ ≤ 1` on `[0, r₂]`. -/
private lemma lem_18_28_7_ball_subset {n : ℕ} {w : ℝ → ℝ} {q e : Cn n} {r₂ s : ℝ}
    (he : ‖e‖ = 1) (hs : 0 < s) (hsr : s ≤ r₂ / 2)
    (hwt : ∀ t : ℝ, 0 ≤ t → t ≤ r₂ → 0 ≤ wTilde w t ∧ wTilde w t ≤ 1) :
    Metric.ball (q + s • e) (s / 2) ⊆ diniParaboloid w q e r₂ := by
  intro x hx
  rw [Metric.mem_ball, dist_eq_norm] at hx
  set v : Cn n := x - (q + s • e) with hv
  set a : ℝ := inner ℝ v e with ha
  set τ : Cn n := v - a • e with hτ
  have hee : inner ℝ e e = (1 : ℝ) := by
    rw [real_inner_self_eq_norm_sq, he]; norm_num
  have hτe : inner ℝ τ e = 0 := by
    rw [hτ, inner_sub_left, real_inner_smul_left, hee, ← ha]; ring
  have hvdecomp : v = a • e + τ := by rw [hτ]; abel
  have h0 : inner ℝ (a • e) τ = 0 := by
    rw [real_inner_smul_left, real_inner_comm, hτe, mul_zero]
  have hp : ‖v‖ * ‖v‖ = |a| * |a| + ‖τ‖ * ‖τ‖ := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_real h0
    rw [norm_smul, Real.norm_eq_abs, he, mul_one, ← hvdecomp] at this
    exact this
  have hτv : ‖τ‖ ≤ ‖v‖ := by
    nlinarith [norm_nonneg τ, norm_nonneg v, abs_nonneg a]
  have hav : |a| ≤ ‖v‖ := by
    have := abs_real_inner_le_norm v e
    rw [he, mul_one] at this
    exact this
  have ha1 := (abs_le.1 hav).1
  have ha2 := (abs_le.1 hav).2
  obtain ⟨_, hw1⟩ := hwt ‖τ‖ (norm_nonneg _) (by linarith)
  refine ⟨s + a, τ, hτe, by linarith, ?_, by linarith, ?_⟩
  · calc ‖τ‖ * wTilde w ‖τ‖ ≤ ‖τ‖ * 1 := mul_le_mul_of_nonneg_left hw1 (norm_nonneg _)
      _ < s + a := by linarith
  · rw [add_smul, hτ, hv]; abel

/-- `[lem:N-depth]` (18.28.7) Depth along the normal: in the setting of node 18.28.6, for
`q ∈ ∂Ω ∩ B(p, r₁/2)`, `n = -ν(q)` and `0 < s ≤ r₂/2`: `q + s n ∈ Ω` and
`s/2 ≤ δ(q + s n) ≤ s`. -/
theorem lem_18_28_7 {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} (C : DiniChart Ω p) (hΩ : IsOpen Ω)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁' : r₁ ≤ 1 / 10)
    (hsub : Metric.ball p (5 * r₁) ⊆ C.V ∩ Metric.ball p C.r)
    {r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂' : r₂ ≤ r₁ / 8) (hw : C.w (4 * r₂) < 1 / 4)
    (hG : ∀ q ∈ frontier Ω ∩ Metric.ball p (r₁ / 2),
      diniParaboloid C.w q (-unitNormal C.ρ q) r₂ ⊆ Ω) :
    ∀ q ∈ frontier Ω ∩ Metric.ball p (r₁ / 2), ∀ s : ℝ, 0 < s → s ≤ r₂ / 2 →
      q + s • (-unitNormal C.ρ q) ∈ Ω ∧
      s / 2 ≤ bdist Ω (q + s • (-unitNormal C.ρ q)) ∧
      bdist Ω (q + s • (-unitNormal C.ρ q)) ≤ s := by
  intro q hq s hs hsr
  have hqr : q ∈ Metric.ball p C.r :=
    (hsub (Metric.ball_subset_ball (by linarith) hq.2)).2
  have hgrad : realGrad C.ρ q ≠ 0 := C.grad_ne q ⟨hq.1, hqr⟩
  have he : ‖-unitNormal C.ρ q‖ = 1 := by rw [norm_neg]; exact norm_unitNormal hgrad
  have hwt : ∀ t : ℝ, 0 ≤ t → t ≤ r₂ → 0 ≤ wTilde C.w t ∧ wTilde C.w t ≤ 1 := by
    intro t ht0 ht1
    have hmem : 4 * t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hmem' : 4 * r₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have h1 := C.w_nonneg hmem
    have h2 := C.w_mono hmem hmem' (by linarith)
    unfold wTilde
    constructor <;> linarith
  have hball := (lem_18_28_7_ball_subset (q := q) he hs hsr hwt).trans (hG q hq)
  have hmem : q + s • (-unitNormal C.ρ q) ∈ Ω := hball (Metric.mem_ball_self (by linarith))
  refine ⟨hmem, lem_18_28_7_le_bdist hΩ ⟨q, hq.1⟩ hball, ?_⟩
  calc bdist Ω (q + s • (-unitNormal C.ρ q)) ≤ dist (q + s • (-unitNormal C.ρ q)) q :=
        Metric.infDist_le_dist_of_mem hq.1
    _ = s := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, he, Real.norm_of_nonneg hs.le, mul_one]

end CConvexGromov.Paper
