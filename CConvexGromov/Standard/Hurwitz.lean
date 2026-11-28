import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Complex.CauchyIntegral

set_option autoImplicit false

/-!
# Hurwitz's theorem for zero-free holomorphic sequences

This file proves two standard complex-analytic results absent as packaged theorems in
Mathlib v4.34.1:

* `differentiableOn_of_tendstoLocallyUniformlyOn`: Weierstrass's locally uniform convergence
 theorem (J. B. Conway, *Functions of One Complex Variable I*, 2nd ed., Springer, 1978,
 Theorem VII.2.1; L. V. Ahlfors, *Complex Analysis*, 3rd ed., §5.3.1): a locally uniform limit of
 holomorphic functions on an open set `U ⊆ ℂ` is holomorphic on `U`.
* `hurwitz_of_isPreconnected` and `hurwitz`: Hurwitz's theorem for zero-free holomorphic sequences
 (Conway, Corollary VII.2.6; Ahlfors, §5.3.2; self-contained blueprint §R.1 `cite:hurwitz`):
 if `f_k : ℂ → ℂ` are holomorphic and zero-free on a (pre)connected open set `U ⊆ ℂ` and converge
 locally uniformly on `U` to `g`, then either `g` is zero-free on `U` or `g` vanishes identically
 on `U`.

All proofs rely solely on prebuilt Mathlib modules (`CauchyIntegral`, `IsolatedZeros`,
`UniformLimitsDeriv`) and zero custom axioms, avoiding winding numbers via isolated zeros of
analytic functions and the Cauchy minimum-modulus bound applied to `(f k)⁻¹`.
-/

namespace CConvexGromov.Standard

open Set Filter Metric Complex
open scoped Topology Real

/-- Auxiliary Cauchy derivative integral `(2πi)⁻¹ ∮_{|w - z| = r} (w - z)⁻² h(w) dw`. -/
private noncomputable def cderivAux (r : ℝ) (h : ℂ → ℂ) (z : ℂ) : ℂ :=
  (2 * Real.pi * I : ℂ)⁻¹ • ∮ w in C(z, r), ((w - z) ^ 2)⁻¹ • h w

private lemma cderivAux_eq_deriv {U : Set ℂ} {h : ℂ → ℂ} {z : ℂ} {r : ℝ}
    (hh : DifferentiableOn ℂ h U) (hr : 0 < r) (hzr : closedBall z r ⊆ U) :
    cderivAux r h z = deriv h z := by
  have h1 := (hh.mono hzr).deriv_eq_smul_circleIntegral hr
  simp only [one_div] at h1
  unfold cderivAux
  rw [h1, inv_smul_smul₀ two_pi_I_ne_zero]

private lemma norm_cderivAux_le {h : ℂ → ℂ} {z : ℂ} {r M : ℝ}
    (hr : 0 < r) (hM : 0 ≤ M) (hh : ∀ w ∈ sphere z r, ‖h w‖ ≤ M) :
    ‖cderivAux r h z‖ ≤ M / r := by
  have h1 : ∀ w ∈ sphere z r, ‖((w - z) ^ 2)⁻¹ • h w‖ ≤ M / r ^ 2 := by
    intro w hw
    rw [mem_sphere_iff_norm] at hw
    simp only [norm_smul, inv_mul_eq_div, hw, norm_inv, norm_pow]
    exact div_le_div₀ hM (hh w (by rwa [mem_sphere_iff_norm])) (sq_pos_of_pos hr) le_rfl
  have h2 := circleIntegral.norm_integral_le_of_norm_le_const hr.le h1
  simp only [cderivAux, norm_smul]
  refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq ?_
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  simp [norm_inv, Complex.norm_real, abs_of_pos hpi]
  field_simp [hpi.ne', hr.ne']

/-- Weierstrass's convergence theorem (Conway, *Functions of One Complex Variable I*,
Theorem VII.2.1): a locally uniform limit of holomorphic functions on an open set `U ⊆ ℂ`
is holomorphic on `U`. -/
theorem differentiableOn_of_tendstoLocallyUniformlyOn {U : Set ℂ} {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hU : IsOpen U) (hf : ∀ k, DifferentiableOn ℂ (f k) U)
    (hlim : TendstoLocallyUniformlyOn f g atTop U) :
    DifferentiableOn ℂ g U := by
  intro x hx
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hU x hx
  let r : ℝ := R / 3
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have h2r_lt : 2 * r < R := by dsimp [r]; linarith
  have h2r_sub : closedBall x (2 * r) ⊆ U :=
    (closedBall_subset_ball h2r_lt).trans hR_sub
  have h_unif : TendstoUniformlyOn f g atTop (closedBall x (2 * r)) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim
      (closedBall x (2 * r)) h2r_sub (isCompact_closedBall x (2 * r))
  have hg_cont : ContinuousOn g (closedBall x (2 * r)) :=
    h_unif.continuousOn (Eventually.of_forall fun k => (hf k).continuousOn.mono h2r_sub).frequently
  have h_ball_sub : ball x r ⊆ U :=
    (ball_subset_closedBall.trans (closedBall_subset_closedBall (by linarith : r ≤ 2 * r))).trans
      h2r_sub
  have h_deriv_unif :
      TendstoUniformlyOn (fun k z => deriv (f k) z) (cderivAux r g) atTop (ball x r) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have h_ev :=
      (Metric.tendstoUniformlyOn_iff.mp h_unif) (ε / 2 * r) (mul_pos (half_pos hε) hr_pos)
    filter_upwards [h_ev] with k hk z hz
    have hzr_sub_2r : closedBall z r ⊆ closedBall x (2 * r) := by
      intro w hw
      rw [mem_closedBall] at hw ⊢
      rw [mem_ball] at hz
      linarith [dist_triangle w z x]
    have h_eq : deriv (f k) z = cderivAux r (f k) z :=
      (cderivAux_eq_deriv (hf k) hr_pos (hzr_sub_2r.trans h2r_sub)).symm
    have h_sub_cderiv : cderivAux r g z - cderivAux r (f k) z = cderivAux r (g - f k) z := by
      have h_inv_cont : ContinuousOn (fun w : ℂ => ((w - z) ^ 2)⁻¹) (sphere z r) := by
        refine ((continuous_id.sub continuous_const).pow 2).continuousOn.inv₀ ?_
        intro w hw h0
        rw [mem_sphere_iff_norm] at hw
        have hwz : w - z = 0 := sq_eq_zero_iff.mp h0
        rw [hwz, norm_zero] at hw
        exact hr_pos.ne hw
      have hgk_cont : ContinuousOn (f k) (sphere z r) :=
        (hf k).continuousOn.mono (sphere_subset_closedBall.trans (hzr_sub_2r.trans h2r_sub))
      have hgg_cont : ContinuousOn g (sphere z r) :=
        hg_cont.mono (sphere_subset_closedBall.trans hzr_sub_2r)
      unfold cderivAux
      rw [← smul_sub]
      congr 1
      simpa only [Pi.sub_apply, smul_sub] using
        (circleIntegral.integral_sub ((h_inv_cont.fun_smul hgg_cont).circleIntegrable hr_pos.le)
          ((h_inv_cont.fun_smul hgk_cont).circleIntegrable hr_pos.le)).symm
    rw [dist_eq_norm, h_eq, h_sub_cderiv]
    have h_bd : ‖cderivAux r (g - f k) z‖ ≤ (ε / 2 * r) / r := by
      refine norm_cderivAux_le hr_pos (mul_nonneg (half_pos hε).le hr_pos.le) ?_
      intro w hw
      have hw2r : w ∈ closedBall x (2 * r) := hzr_sub_2r (sphere_subset_closedBall hw)
      simpa [Pi.sub_apply, dist_eq_norm] using (hk w hw2r).le
    have h_cancel : (ε / 2 * r) / r = ε / 2 := mul_div_cancel_right₀ (ε / 2) hr_pos.ne'
    linarith
  have h_pt : ∀ z ∈ ball x r, Tendsto (fun k => f k z) atTop (𝓝 (g z)) :=
    fun z hz => hlim.tendsto_at (h_ball_sub hz)
  have h_has : HasDerivAt g (cderivAux r g x) x :=
    hasDerivAt_of_tendsto_locally_uniformly_on' isOpen_ball
      h_deriv_unif.tendstoLocallyUniformlyOn
      (Eventually.of_forall fun k => (hf k).mono h_ball_sub)
      h_pt (mem_ball_self hr_pos)
  exact h_has.differentiableAt.differentiableWithinAt

/-- Cauchy circle-integral bound at the center: if `h` is holomorphic on `U ⊇ closedBall z₀ r`
(`r > 0`) and bounded by `C ≥ 0` on `sphere z₀ r`, then `‖h z₀‖ ≤ C`. -/
private lemma norm_center_le_of_sphere {U : Set ℂ} (h : ℂ → ℂ) {z₀ : ℂ} {r C : ℝ}
    (hU : IsOpen U) (hh : DifferentiableOn ℂ h U) (hr : 0 < r) (hC : 0 ≤ C)
    (hsub : closedBall z₀ r ⊆ U) (hsp : ∀ w ∈ sphere z₀ r, ‖h w‖ ≤ C) :
    ‖h z₀‖ ≤ C := by
  have h_cauchy : (2 * Real.pi * I : ℂ)⁻¹ • (∮ w in C(z₀, r), (w - z₀)⁻¹ • h w) = h z₀ :=
    Complex.two_pi_I_inv_smul_circleIntegral_sub_inv_smul_of_differentiable_on_off_countable
      Set.countable_empty (mem_ball_self hr) (hh.continuousOn.mono hsub)
      (fun x hx => (hh x (hsub (ball_subset_closedBall hx.1))).differentiableAt
        (hU.mem_nhds (hsub (ball_subset_closedBall hx.1))))
  rw [← h_cauchy, norm_smul]
  have h1 : ∀ w ∈ sphere z₀ r, ‖(w - z₀)⁻¹ • h w‖ ≤ C / r := by
    intro w hw
    have hspw := hsp w hw
    rw [mem_sphere_iff_norm] at hw
    simp only [norm_smul, norm_inv, hw, inv_mul_eq_div]
    exact div_le_div₀ hC hspw hr le_rfl
  have h2 := circleIntegral.norm_integral_le_of_norm_le_const hr.le h1
  refine (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)).trans_eq ?_
  have hpi : (0 : ℝ) < Real.pi := Real.pi_pos
  simp [norm_inv, Complex.norm_real, abs_of_pos hpi]
  field_simp [hpi.ne', hr.ne']

/-- Hurwitz's theorem on a preconnected open set `U ⊆ ℂ` (Conway, *Functions of One Complex
Variable I*, Corollary VII.2.6; Ahlfors, *Complex Analysis*, §5.3.2): a locally uniform limit of
zero-free holomorphic functions on `U` is either zero-free on `U` or identically zero on `U`. -/
theorem hurwitz_of_isPreconnected (U : Set ℂ) (hU : IsOpen U) (hc : IsPreconnected U)
    (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (hf : ∀ k, DifferentiableOn ℂ (f k) U)
    (hlim : TendstoLocallyUniformlyOn f g Filter.atTop U)
    (hz : ∀ k, ∀ z ∈ U, f k z ≠ 0) :
    (∀ z ∈ U, g z ≠ 0) ∨ ∀ z ∈ U, g z = 0 := by
  have hg_diff : DifferentiableOn ℂ g U :=
    differentiableOn_of_tendstoLocallyUniformlyOn hU hf hlim
  have hg_an : AnalyticOnNhd ℂ g U := hg_diff.analyticOnNhd hU
  by_contra h_not
  push Not at h_not
  obtain ⟨⟨z₀, hz₀U, hgz₀⟩, ⟨z₁, hz₁U, hgz₁⟩⟩ := h_not
  have h_not_ev_zero : ¬ ∀ᶠ z in 𝓝 z₀, g z = 0 := by
    intro hev
    have hzero : EqOn g 0 U :=
      hg_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hc hz₀U hev
    exact hgz₁ (hzero hz₁U)
  have h_punct : ∀ᶠ z in 𝓝[≠] z₀, g z ≠ 0 :=
    ((hg_an z₀ hz₀U).eventually_eq_zero_or_eventually_ne_zero).resolve_left h_not_ev_zero
  rw [eventually_nhdsWithin_iff] at h_punct
  have h_nhds : ∀ᶠ z in 𝓝 z₀, z ∈ U ∧ (z ≠ z₀ → g z ≠ 0) :=
    Filter.inter_mem (hU.mem_nhds hz₀U) h_punct
  obtain ⟨R, hR_pos, hR⟩ := Metric.eventually_nhds_iff_ball.mp h_nhds
  let r : ℝ := R / 2
  have hr_pos : 0 < r := half_pos hR_pos
  have hcb_sub_ball : closedBall z₀ r ⊆ ball z₀ R := closedBall_subset_ball (half_lt_self hR_pos)
  have hcb_sub_U : closedBall z₀ r ⊆ U := fun z hz_cb => (hR z (hcb_sub_ball hz_cb)).1
  have h_sphere_ne : ∀ z ∈ sphere z₀ r, g z ≠ 0 := by
    intro z hz_sp
    have hz_ne : z ≠ z₀ := by
      intro h_eq
      rw [h_eq, mem_sphere, dist_self] at hz_sp
      linarith
    exact (hR z (hcb_sub_ball (sphere_subset_closedBall hz_sp))).2 hz_ne
  have h_sp_nonempty : (sphere z₀ r).Nonempty := by
    refine ⟨z₀ + (r : ℂ), ?_⟩
    rw [mem_sphere, dist_self_add_left, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
  have hg_cont_sp : ContinuousOn (fun z => ‖g z‖) (sphere z₀ r) :=
    (hg_diff.continuousOn.mono (sphere_subset_closedBall.trans hcb_sub_U)).norm
  obtain ⟨w_min, hw_sp, hw_min⟩ :=
    (isCompact_sphere z₀ r).exists_isMinOn h_sp_nonempty hg_cont_sp
  let m : ℝ := ‖g w_min‖
  have hm_pos : 0 < m := norm_pos_iff.mpr (h_sphere_ne w_min hw_sp)
  have h_unif : TendstoUniformlyOn f g atTop (closedBall z₀ r) :=
    (tendstoLocallyUniformlyOn_iff_forall_isCompact hU).mp hlim (closedBall z₀ r)
      hcb_sub_U (isCompact_closedBall z₀ r)
  obtain ⟨k, hk⟩ := ((Metric.tendstoUniformlyOn_iff.mp h_unif) (m / 2) (half_pos hm_pos)).exists
  have hfk_z₀_lt : ‖f k z₀‖ < m / 2 := by
    simpa [hgz₀, dist_zero_left] using hk z₀ (mem_closedBall_self hr_pos.le)
  have hfk_z₀_pos : 0 < ‖f k z₀‖ := norm_pos_iff.mpr (hz k z₀ hz₀U)
  have hfk_sp_gt : ∀ z ∈ sphere z₀ r, m / 2 < ‖f k z‖ := by
    intro z hz_sp
    have hm_le : m ≤ ‖g z‖ := hw_min hz_sp
    have hd_lt : dist (g z) (f k z) < m / 2 := hk z (sphere_subset_closedBall hz_sp)
    have htri : ‖g z‖ - ‖f k z‖ ≤ dist (g z) (f k z) := by
      rw [dist_eq_norm]; exact norm_sub_norm_le (g z) (f k z)
    linarith
  have h_inv_diff : DifferentiableOn ℂ (fun z => (f k z)⁻¹) U :=
    fun z hzU => (hf k z hzU).inv (hz k z hzU)
  have h_mmp : ‖(f k z₀)⁻¹‖ ≤ (m / 2)⁻¹ :=
    norm_center_le_of_sphere (fun z => (f k z)⁻¹) hU h_inv_diff hr_pos
      (inv_nonneg.mpr (half_pos hm_pos).le) hcb_sub_U
      (fun z hz_sp => by
        rw [norm_inv]
        exact inv_anti₀ (half_pos hm_pos) (hfk_sp_gt z hz_sp).le)
  rw [norm_inv] at h_mmp
  have h_gt : (m / 2)⁻¹ < (‖f k z₀‖)⁻¹ := inv_strictAnti₀ hfk_z₀_pos hfk_z₀_lt
  linarith

/-- Hurwitz's theorem (Conway, *Functions of One Complex Variable I*, Corollary VII.2.6;
blueprint Theorem `cite:hurwitz`): a locally uniform limit of zero-free holomorphic functions on a
connected open set `U ⊆ ℂ` is either zero-free or identically zero on `U`. -/
theorem hurwitz (U : Set ℂ) (hU : IsOpen U) (hc : IsConnected U) (f : ℕ → ℂ → ℂ) (g : ℂ → ℂ)
    (hf : ∀ k, DifferentiableOn ℂ (f k) U)
    (hlim : TendstoLocallyUniformlyOn f g Filter.atTop U)
    (hz : ∀ k, ∀ z ∈ U, f k z ≠ 0) :
    (∀ z ∈ U, g z ≠ 0) ∨ ∀ z ∈ U, g z = 0 :=
  hurwitz_of_isPreconnected U hU hc.isPreconnected f g hf hlim hz

end CConvexGromov.Standard
