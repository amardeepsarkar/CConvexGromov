import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# A curve in a level set of a function whose differential is close to a fixed functional

Helper file for Lemma 18.28.4 (`lem:N-curve`).

Setting: `E` a real inner product space, `e ∈ E` a unit vector, `a > 0`, `ρ : E → ℝ`
differentiable on the ball `B(c, 5r)` with `|dρ(x) v - a ⟨e, v⟩| ≤ (a/4) ‖v‖` there. Then the
zero set of `ρ` in `B(c, 5r)` is a graph over `e^⊥` of slope `≤ 1/3`, and any two zeros
`q₁, q₂ ∈ B(c, r)` are joined by a curve `γ(t) = q₁ + t τ + g(t) e` in the zero set, with
`‖γ - q₁‖ ≤ 2‖q₂ - q₁‖`, `‖γ'‖ ≤ 2‖q₂ - q₁‖` and `dρ(γ)(γ') = 0`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.NikolovAndreev

open Filter Topology Asymptotics

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Standing hypothesis: `ρ` is differentiable on `B(c, R)` and `dρ` is within `a/4` of
`a ⟨e, ·⟩` there. -/
structure N4Hyp (ρ : E → ℝ) (c : E) (R : ℝ) (e : E) (a : ℝ) : Prop where
  a_pos : 0 < a
  norm_e : ‖e‖ = 1
  diff : ∀ x ∈ Metric.ball c R, DifferentiableAt ℝ ρ x
  approx : ∀ x ∈ Metric.ball c R, ∀ v : E,
    |fderiv ℝ ρ x v - a * inner ℝ e v| ≤ a / 4 * ‖v‖

namespace N4Hyp

variable {ρ : E → ℝ} {c : E} {R : ℝ} {e : E} {a : ℝ}

/-- Mean value estimate: `|ρ y - ρ x - a ⟨e, y - x⟩| ≤ (a/4) ‖y - x‖` on the ball. -/
theorem sub_approx (H : N4Hyp ρ c R e a) {x y : E} (hx : x ∈ Metric.ball c R)
    (hy : y ∈ Metric.ball c R) :
    |ρ y - ρ x - a * inner ℝ e (y - x)| ≤ a / 4 * ‖y - x‖ := by
  have hconv : Convex ℝ (Metric.ball c R) := convex_ball c R
  have hf : ∀ z ∈ Metric.ball c R, HasFDerivWithinAt (fun z => ρ z - a * inner ℝ e z)
      (fderiv ℝ ρ z - a • innerSL ℝ e) (Metric.ball c R) z := by
    intro z hz
    have h1 : HasFDerivAt (fun z => a * inner ℝ e z) (a • innerSL ℝ e) z := by
      have := ((innerSL ℝ e).hasFDerivAt (x := z)).const_mul a
      convert this using 1
      funext y
      rw [innerSL_apply_apply]
    exact ((H.diff z hz).hasFDerivAt.sub h1).hasFDerivWithinAt
  have hb : ∀ z ∈ Metric.ball c R, ‖fderiv ℝ ρ z - a • innerSL ℝ e‖ ≤ a / 4 := by
    intro z hz
    refine ContinuousLinearMap.opNorm_le_bound _ (by linarith [H.a_pos]) fun v => ?_
    rw [Real.norm_eq_abs]
    simpa [innerSL_apply_apply] using H.approx z hz v
  have h := hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hf hb hx hy
  rw [Real.norm_eq_abs] at h
  calc |ρ y - ρ x - a * inner ℝ e (y - x)|
      = |ρ y - a * inner ℝ e y - (ρ x - a * inner ℝ e x)| := by
        rw [inner_sub_right]; congr 1; ring
    _ ≤ a / 4 * ‖y - x‖ := h

/-- The estimate in coordinates `y - x = w + σ e`, `w ⟂ e`. -/
theorem sub_approx' (H : N4Hyp ρ c R e a) {x y w : E} {σ : ℝ} (hx : x ∈ Metric.ball c R)
    (hy : y ∈ Metric.ball c R) (hw : inner ℝ e w = 0) (hxy : y - x = w + σ • e) :
    |ρ y - ρ x - a * σ| ≤ a / 4 * (‖w‖ + |σ|) := by
  have h := H.sub_approx hx hy
  rw [hxy, inner_add_right, hw, real_inner_smul_right, real_inner_self_eq_norm_sq, H.norm_e]
    at h
  have hn : ‖w + σ • e‖ ≤ ‖w‖ + |σ| := by
    calc ‖w + σ • e‖ ≤ ‖w‖ + ‖σ • e‖ := norm_add_le _ _
      _ = ‖w‖ + |σ| := by rw [norm_smul, H.norm_e, mul_one, Real.norm_eq_abs]
  have ha : 0 ≤ a / 4 := by linarith [H.a_pos]
  calc |ρ y - ρ x - a * σ| = |ρ y - ρ x - a * (0 + σ * 1 ^ 2)| := by norm_num
    _ ≤ a / 4 * ‖w + σ • e‖ := h
    _ ≤ _ := mul_le_mul_of_nonneg_left hn ha

/-- Two points of the ball with equal values of `ρ`: the normal component of their difference is
at most a third of the tangential one. -/
theorem abs_le_of_eq (H : N4Hyp ρ c R e a) {x y w : E} {σ : ℝ} (hx : x ∈ Metric.ball c R)
    (hy : y ∈ Metric.ball c R) (hw : inner ℝ e w = 0) (hxy : y - x = w + σ • e)
    (hρ : ρ y = ρ x) : |σ| ≤ ‖w‖ / 3 := by
  have h := H.sub_approx' hx hy hw hxy
  rw [hρ, sub_self, zero_sub, abs_neg, abs_mul, abs_of_pos H.a_pos] at h
  have ha := H.a_pos
  have h3 : a * (3 * |σ|) ≤ a * ‖w‖ := by nlinarith
  have := le_of_mul_le_mul_left h3 ha
  linarith

/-- `ρ` strictly increases along `e` inside the ball. -/
theorem sub_smul_lt (H : N4Hyp ρ c R e a) {x : E} {s : ℝ} (hx : x ∈ Metric.ball c R)
    (hs : 0 < s) (hxs : x - s • e ∈ Metric.ball c R) : ρ (x - s • e) < ρ x := by
  have h := H.sub_approx' (w := 0) (σ := -s) hx hxs (inner_zero_right e)
    (by rw [zero_add, neg_smul]; abel)
  rw [norm_zero, abs_neg, abs_of_pos hs] at h
  have := (abs_le.1 h).2
  nlinarith [H.a_pos]

/-- The differential in the direction `e`. -/
theorem fderiv_e (H : N4Hyp ρ c R e a) {x : E} (hx : x ∈ Metric.ball c R) :
    3 * a / 4 ≤ fderiv ℝ ρ x e := by
  have h := H.approx x hx e
  rw [real_inner_self_eq_norm_sq, H.norm_e] at h
  have := (abs_le.1 h).1
  norm_num at this
  linarith

/-- The differential in a direction `w ⟂ e`. -/
theorem abs_fderiv_perp (H : N4Hyp ρ c R e a) {x w : E} (hx : x ∈ Metric.ball c R)
    (hw : inner ℝ e w = 0) : |fderiv ℝ ρ x w| ≤ a / 4 * ‖w‖ := by
  have h := H.approx x hx w
  rwa [hw, mul_zero, sub_zero] at h

end N4Hyp

/-- The tangential part `τ = d - ⟨e, d⟩ e`. -/
theorem inner_tangential {e : E} (he : ‖e‖ = 1) (d : E) :
    inner ℝ e (d - inner ℝ e d • e) = 0 := by
  rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
  ring

theorem norm_tangential_le {e : E} (he : ‖e‖ = 1) (d : E) :
    ‖d - inner ℝ e d • e‖ ≤ ‖d‖ := by
  have hτ : inner ℝ (d - inner ℝ e d • e) (inner ℝ e d • e) = 0 := by
    rw [real_inner_smul_right, real_inner_comm e, inner_tangential he d, mul_zero]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_real hτ
  rw [sub_add_cancel] at h
  nlinarith [norm_nonneg (d - inner ℝ e d • e), norm_nonneg d,
    mul_self_nonneg ‖inner ℝ e d • e‖]

/-- The point `q + t τ + s e`. -/
def N4P (q τ e : E) (t s : ℝ) : E := q + t • τ + s • e

theorem N4P_sub (q τ e : E) (t s t' s' : ℝ) :
    N4P q τ e t' s' - N4P q τ e t s = (t' - t) • τ + (s' - s) • e := by
  simp only [N4P, sub_smul]; abel

/-- **The curve** (abstract form of node 18.28.4). -/
theorem N4Hyp.exists_curve {ρ : E → ℝ} {c e : E} {r a : ℝ} (H : N4Hyp ρ c (5 * r) e a)
    {q₁ q₂ : E} (hq₁ : q₁ ∈ Metric.ball c r) (hq₂ : q₂ ∈ Metric.ball c r)
    (h₁ : ρ q₁ = 0) (h₂ : ρ q₂ = 0) :
    ∃ γ : ℝ → E, γ 0 = q₁ ∧ γ 1 = q₂ ∧ ContinuousOn γ (Set.Icc 0 1) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ Metric.ball c (5 * r) ∧ ρ (γ t) = 0 ∧
        ‖γ t - q₁‖ ≤ 2 * ‖q₂ - q₁‖) ∧
      (∀ t ∈ Set.Ioo (0 : ℝ) 1, DifferentiableAt ℝ γ t ∧ ‖deriv γ t‖ ≤ 2 * ‖q₂ - q₁‖ ∧
        fderiv ℝ ρ (γ t) (deriv γ t) = 0) := by
  classical
  have ha := H.a_pos
  have he := H.norm_e
  have hr : 0 < r := lt_of_le_of_lt dist_nonneg (Metric.mem_ball.1 hq₁)
  have hsub : Metric.ball c r ⊆ Metric.ball c (5 * r) := Metric.ball_subset_ball (by linarith)
  set d := q₂ - q₁ with hd_def
  set τ := d - inner ℝ e d • e with hτ_def
  have hτe : inner ℝ e τ = 0 := inner_tangential he d
  have hτd : ‖τ‖ ≤ ‖d‖ := norm_tangential_le he d
  have hq₁c : ‖q₁ - c‖ < r := by rw [← dist_eq_norm]; exact hq₁
  have hq₂c : ‖q₂ - c‖ < r := by rw [← dist_eq_norm]; exact hq₂
  have hdr : ‖d‖ < 2 * r := by
    calc ‖d‖ = ‖(q₂ - c) - (q₁ - c)‖ := by rw [hd_def]; congr 1; abel
      _ ≤ ‖q₂ - c‖ + ‖q₁ - c‖ := norm_sub_le _ _
      _ < 2 * r := by linarith
  set P := N4P q₁ τ e with hP_def
  have hPmem : ∀ t s : ℝ, |t| ≤ 1 → |s| ≤ ‖d‖ → P t s ∈ Metric.ball c (5 * r) := by
    intro t s ht hs
    rw [Metric.mem_ball, dist_eq_norm]
    have htτ : |t| * ‖τ‖ ≤ 1 * ‖τ‖ := mul_le_mul_of_nonneg_right ht (norm_nonneg τ)
    calc ‖P t s - c‖ = ‖(q₁ - c) + t • τ + s • e‖ := by
          rw [hP_def, N4P]; congr 1; abel
      _ ≤ ‖q₁ - c‖ + ‖t • τ‖ + ‖s • e‖ := norm_add₃_le
      _ = ‖q₁ - c‖ + |t| * ‖τ‖ + |s| := by
          rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
      _ < 5 * r := by linarith
  have hP00 : P 0 0 = q₁ := by rw [hP_def, N4P]; simp
  have hq₁B : q₁ ∈ Metric.ball c (5 * r) := hsub hq₁
  -- existence of a zero on each vertical segment
  have hexists : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ s, |s| ≤ t * ‖τ‖ ∧ ρ (P t s) = 0 := by
    intro t ht
    have hb : 0 ≤ t * ‖τ‖ := mul_nonneg ht.1 (norm_nonneg τ)
    have hb' : t * ‖τ‖ ≤ ‖d‖ := by nlinarith [ht.2, norm_nonneg τ]
    have htabs : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hmem : ∀ s ∈ Set.Icc (-(t * ‖τ‖)) (t * ‖τ‖), P t s ∈ Metric.ball c (5 * r) := by
      intro s hs
      exact hPmem t s htabs (by rw [abs_le]; constructor <;> linarith [hs.1, hs.2])
    have hcont : ContinuousOn (fun s => ρ (P t s)) (Set.Icc (-(t * ‖τ‖)) (t * ‖τ‖)) := by
      intro s hs
      have h1 : ContinuousAt ρ (P t s) := (H.diff _ (hmem s hs)).continuousAt
      have h2 : Continuous fun s : ℝ => P t s := by
        rw [hP_def]; unfold N4P
        exact continuous_const.add (continuous_id.smul continuous_const)
      exact (h1.comp h2.continuousAt).continuousWithinAt
    have htnorm : ‖t • τ‖ = t * ‖τ‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    have hw : inner ℝ e (t • τ) = 0 := by rw [real_inner_smul_right, hτe, mul_zero]
    have hhi : 0 ≤ ρ (P t (t * ‖τ‖)) := by
      have h := H.sub_approx' (σ := t * ‖τ‖) hq₁B (hmem _ ⟨by linarith, le_rfl⟩) hw
        (by rw [← hP00, hP_def, N4P_sub]; simp)
      rw [h₁, htnorm, abs_of_nonneg hb] at h
      have := (abs_le.1 h).1
      nlinarith
    have hlo : ρ (P t (-(t * ‖τ‖))) ≤ 0 := by
      have h := H.sub_approx' (σ := -(t * ‖τ‖)) hq₁B (hmem _ ⟨le_rfl, by linarith⟩) hw
        (by rw [← hP00, hP_def, N4P_sub]; simp)
      rw [h₁, htnorm, abs_neg, abs_of_nonneg hb] at h
      have := (abs_le.1 h).2
      nlinarith
    obtain ⟨s, hs, hs0⟩ := intermediate_value_Icc (by linarith) hcont ⟨hlo, hhi⟩
    exact ⟨s, abs_le.2 ⟨hs.1, hs.2⟩, hs0⟩
  -- uniqueness
  have huniq : ∀ t s s', P t s ∈ Metric.ball c (5 * r) → P t s' ∈ Metric.ball c (5 * r) →
      ρ (P t s) = 0 → ρ (P t s') = 0 → s = s' := by
    intro t s s' hm hm' hz hz'
    have h := H.abs_le_of_eq (σ := s' - s) hm hm' (inner_zero_right e)
      (by rw [hP_def, N4P_sub]; simp) (hz'.trans hz.symm)
    rw [norm_zero, zero_div] at h
    have := abs_nonpos_iff.1 h
    linarith
  -- the graph function
  let g : ℝ → ℝ := fun t =>
    if h : ∃ s, P t s ∈ Metric.ball c (5 * r) ∧ ρ (P t s) = 0 then h.choose else 0
  have hg_eq : ∀ t s, P t s ∈ Metric.ball c (5 * r) → ρ (P t s) = 0 → g t = s := by
    intro t s hm hz
    have h : ∃ s, P t s ∈ Metric.ball c (5 * r) ∧ ρ (P t s) = 0 := ⟨s, hm, hz⟩
    show (if h : ∃ s, P t s ∈ Metric.ball c (5 * r) ∧ ρ (P t s) = 0 then h.choose else 0) = s
    have key : ∀ hh : ∃ s, P t s ∈ Metric.ball c (5 * r) ∧ ρ (P t s) = 0, hh.choose = s :=
      fun hh => huniq t _ _ hh.choose_spec.1 hm hh.choose_spec.2 hz
    split
    · exact key _
    · contradiction
  have hg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      |g t| ≤ t * ‖τ‖ ∧ P t (g t) ∈ Metric.ball c (5 * r) ∧ ρ (P t (g t)) = 0 := by
    intro t ht
    obtain ⟨s, hs, hz⟩ := hexists t ht
    have hm : P t s ∈ Metric.ball c (5 * r) :=
      hPmem t s (by rw [abs_of_nonneg ht.1]; exact ht.2)
        (hs.trans (by nlinarith [ht.2, ht.1, norm_nonneg τ]))
    rw [hg_eq t s hm hz]
    exact ⟨hs, hm, hz⟩
  have hlip : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ t' ∈ Set.Icc (0 : ℝ) 1,
      |g t' - g t| ≤ ‖τ‖ / 3 * |t' - t| := by
    intro t ht t' ht'
    have hw : inner ℝ e ((t' - t) • τ) = 0 := by rw [real_inner_smul_right, hτe, mul_zero]
    have h := H.abs_le_of_eq (hg t ht).2.1 (hg t' ht').2.1 hw (N4P_sub _ _ _ _ _ _ _)
      ((hg t' ht').2.2.trans (hg t ht).2.2.symm)
    rw [norm_smul, Real.norm_eq_abs] at h
    linarith
  have hgc : ContinuousOn g (Set.Icc 0 1) := by
    have : LipschitzOnWith (Real.toNNReal (‖τ‖ / 3)) g (Set.Icc 0 1) := by
      refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
      rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal _ (by positivity)]
      exact hlip y hy x hx
    exact this.continuousOn
  -- the curve
  refine ⟨fun t => P t (g t), ?_, ?_, ?_, ?_, ?_⟩
  · show P 0 (g 0) = q₁
    rw [hg_eq 0 0 (hP00 ▸ hq₁B) (hP00 ▸ h₁), hP00]
  · show P 1 (g 1) = q₂
    have hP1 : P 1 (inner ℝ e d) = q₂ := by
      rw [hP_def, N4P, one_smul, hτ_def, hd_def]; abel
    rw [hg_eq 1 (inner ℝ e d) (hP1 ▸ hsub hq₂) (hP1 ▸ h₂), hP1]
  · show ContinuousOn (fun t => N4P q₁ τ e t (g t)) (Set.Icc 0 1)
    unfold N4P
    exact (continuousOn_const.add (continuousOn_id.smul continuousOn_const)).add
      (hgc.smul continuousOn_const)
  · intro t ht
    obtain ⟨hgt, hm, hz⟩ := hg t ht
    refine ⟨hm, hz, ?_⟩
    have h0 : P 0 0 = q₁ := hP00
    calc ‖P t (g t) - q₁‖ = ‖(t - 0) • τ + (g t - 0) • e‖ := by
          rw [← N4P_sub, ← hP_def, h0]
      _ ≤ ‖(t - 0) • τ‖ + ‖(g t - 0) • e‖ := norm_add_le _ _
      _ = t * ‖τ‖ + |g t| := by
          rw [sub_zero, sub_zero, norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs,
            Real.norm_eq_abs, abs_of_nonneg ht.1]
      _ ≤ 2 * ‖q₂ - q₁‖ := by nlinarith [ht.2, norm_nonneg τ]
  · intro t ht
    have htI : t ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self ht
    have hIcc : Set.Icc (0 : ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
    set γ : ℝ → E := fun t => P t (g t) with hγ_def
    have hγcont : ContinuousOn γ (Set.Icc 0 1) := by
      show ContinuousOn (fun t => N4P q₁ τ e t (g t)) (Set.Icc 0 1)
      unfold N4P
      exact (continuousOn_const.add (continuousOn_id.smul continuousOn_const)).add
        (hgc.smul continuousOn_const)
    have hγc : ContinuousAt γ t := hγcont.continuousAt hIcc
    obtain ⟨-, hγB, hγz⟩ := hg t htI
    set L := fderiv ℝ ρ (γ t) with hL_def
    have hL : HasFDerivAt ρ L (γ t) := (H.diff _ hγB).hasFDerivAt
    have hLe : 3 * a / 4 ≤ L e := H.fderiv_e hγB
    have hLe0 : 0 < L e := by linarith
    have hLτ : |L τ| ≤ a / 4 * ‖τ‖ := H.abs_fderiv_perp hγB hτe
    set g' : ℝ := -(L τ) / L e with hg'_def
    have hγsub : ∀ t', γ t' - γ t = (t' - t) • τ + (g t' - g t) • e := fun t' =>
      N4P_sub _ _ _ _ _ _ _
    -- the derivative of `g`
    have hgd : HasDerivAt g g' t := by
      rw [hasDerivAt_iff_isLittleO]
      have h1 := hL.isLittleO.comp_tendsto hγc
      have hbig : (fun t' => γ t' - γ t) =O[𝓝 t] (fun t' => t' - t) := by
        refine Asymptotics.IsBigO.of_bound (2 * ‖τ‖) ?_
        filter_upwards [hIcc] with t' ht'
        rw [hγsub, Real.norm_eq_abs]
        have hl := hlip t htI t' ht'
        calc ‖(t' - t) • τ + (g t' - g t) • e‖
            ≤ ‖(t' - t) • τ‖ + ‖(g t' - g t) • e‖ := norm_add_le _ _
          _ = |t' - t| * ‖τ‖ + |g t' - g t| := by
              rw [norm_smul, norm_smul, he, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ 2 * ‖τ‖ * |t' - t| := by nlinarith [abs_nonneg (t' - t), norm_nonneg τ]
      have h2 := (h1.trans_isBigO hbig).const_mul_left (-(L e)⁻¹)
      refine h2.congr' ?_ (Eventually.of_forall fun _ => rfl)
      filter_upwards [hIcc] with t' ht'
      have hz' := (hg t' ht').2.2
      simp only [Function.comp_apply]
      rw [hγsub t', map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      change -(L e)⁻¹ * (ρ (P t' (g t')) - ρ (P t (g t)) - _) = _
      rw [hz', hγz, hg'_def]
      field_simp
      ring
    have hγd : HasDerivAt γ (τ + g' • e) t := by
      have h1 : HasDerivAt (fun t' : ℝ => t' • τ) τ t := by
        simpa using (hasDerivAt_id t).smul_const τ
      have h2 : HasDerivAt (fun t' => g t' • e) (g' • e) t := hgd.smul_const e
      have h3 := (h1.const_add q₁).add h2
      exact h3
    refine ⟨hγd.differentiableAt, ?_, ?_⟩
    · rw [hγd.deriv]
      have hg'abs : |g'| ≤ ‖τ‖ / 3 := by
        rw [hg'_def, abs_div, abs_neg, abs_of_pos hLe0, div_le_iff₀ hLe0]
        nlinarith [norm_nonneg τ]
      calc ‖τ + g' • e‖ ≤ ‖τ‖ + ‖g' • e‖ := norm_add_le _ _
        _ = ‖τ‖ + |g'| := by rw [norm_smul, he, mul_one, Real.norm_eq_abs]
        _ ≤ 2 * ‖q₂ - q₁‖ := by linarith [norm_nonneg τ]
    · rw [hγd.deriv, map_add, map_smul, smul_eq_mul, hg'_def]
      field_simp
      ring

end CConvexGromov.Standard.NikolovAndreev
