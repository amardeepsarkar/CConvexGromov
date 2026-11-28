import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.NpzCaratheodory
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Cited.WzQuadrilaterals
import CConvexGromov.Paper.S05.Lem_5_2
import CConvexGromov.Paper.S05.Lem_5_3
import CConvexGromov.Paper.S05.Lem_5_5
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Proposition 5.6: One-step contraction of slice radii

On a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` with Lipschitz boundary whose Kobayashi distance is Gromov
hyperbolic, for any fixed Lipschitz boundary chart parameters `(r_chart, K)` (`r_chart > 0`), there
exist a fixed logarithmic-scale ratio `θ ∈ (0, 1)` with `√θ < 1 - θ` (encoding paper (5.10), where
`h = √θ < 1/20 < 1 - θ`) and a uniform small-depth threshold `r₀ > 0`, both independent of the
frame, such that `dirRadius Ω (p + (θ * r) • e) v ≤ (1 - θ) * dirRadius Ω (p + r • e) v` for every
admissible frame `(p, e, ℓ, v)` and every `0 < r ≤ r₀`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Private analytical and metric helpers -/

private lemma false_of_isAdmissibleFrame_of_lt_two {n : ℕ} (hn : ¬ 2 ≤ n)
    {Ω : Set (Cn n)} {r_chart : ℝ} {K : ℝ≥0} {p e : Cn n}
    {ℓ : Cn n →L[ℂ] ℂ} {v : Cn n} (h : IsAdmissibleFrame Ω r_chart K p e ℓ v) : False := by
  have hv_ne : v ≠ 0 := by
    intro hv0
    have := h.norm_v
    simp [hv0] at this
  rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
  · apply hv_ne
    ext k
    exact Fin.elim0 k
  · have hv0 : v.ofLp 0 ≠ 0 := by
      intro h0
      apply hv_ne
      ext k
      rw [Subsingleton.elim k 0]
      simpa using h0
    have he_eq : e = (e.ofLp 0 / v.ofLp 0) • v := by
      ext k
      rw [Subsingleton.elim k 0]
      simp [div_mul_cancel₀ _ hv0]
    apply h.ell_e_ne_zero
    rw [he_eq, map_smul, h.apply_v, smul_zero]

private lemma lipschitzWith_ae_hasDerivAt_and_sub {K : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith K g) :
    ∃ dg : ℝ → ℝ, IntegrableOn dg (Ioc (0 : ℝ) 1) volume ∧
      (∀ᵐ x : ℝ, HasDerivAt g (dg x) x) ∧
      g 1 - g 0 = ∫ t in Ioc (0 : ℝ) 1, dg t := by
  let p : ℝ → ℝ := fun x => g x + (K : ℝ) * x
  let q : ℝ → ℝ := fun x => (K : ℝ) * x - g x
  have hp_mono : Monotone p := by
    intro x y hxy
    have hdist := hg.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    have hneg : -(g y - g x) ≤ |g x - g y| := by
      rw [abs_sub_comm]; exact neg_le_abs _
    dsimp [p]; linarith
  have hq_mono : Monotone q := by
    intro x y hxy
    have hdist := hg.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm x y,
      abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    have hle : g y - g x ≤ |g x - g y| := by
      rw [abs_sub_comm]; exact le_abs_self _
    dsimp [q]; linarith
  have hp_cont : Continuous p := hg.continuous.add (continuous_const.mul continuous_id)
  have hq_cont : Continuous q := (continuous_const.mul continuous_id).sub hg.continuous
  let P : StieltjesFunction ℝ := ⟨p, hp_mono, fun _ => hp_cont.continuousAt.continuousWithinAt⟩
  let Q : StieltjesFunction ℝ := ⟨q, hq_mono, fun _ => hq_cont.continuousAt.continuousWithinAt⟩
  have hPQ : P + Q = (2 * K) • StieltjesFunction.id := by
    ext x
    change (g x + (K : ℝ) * x) + ((K : ℝ) * x - g x) = ((2 * K : ℝ≥0) : ℝ) * x
    push_cast
    ring
  have habs : P.measure ≪ volume := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs0 => ?_
    have hm := congrArg (fun F : StieltjesFunction ℝ => F.measure s) hPQ
    simp only [StieltjesFunction.measure_add, StieltjesFunction.measure_smul,
      ← Real.volume_eq_stieltjes_id, Measure.coe_add, Pi.add_apply, Measure.smul_apply,
      hs0, smul_zero] at hm
    exact nonpos_iff_eq_zero.mp (le_self_add.trans hm.le)
  let fp : ℝ → ℝ := fun t => (P.measure.rnDeriv volume t).toReal
  have hfp_loc : LocallyIntegrable fp volume := by
    rw [locallyIntegrable_iff]
    intro s hs
    exact Measure.integrableOn_toReal_rnDeriv hs.measure_lt_top.ne
  have hfp_int_Ioc : ∀ a b : ℝ, IntegrableOn fp (Ioc a b) volume :=
    fun a b => Measure.integrableOn_toReal_rnDeriv (by simp)
  have hp_sub : ∀ a b : ℝ, a ≤ b → p b - p a = ∫ t in Ioc a b, fp t := by
    intro a b hab
    rw [Measure.setIntegral_toReal_rnDeriv habs (Ioc a b), measureReal_def,
      StieltjesFunction.measure_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hp_mono hab))]
  let dg : ℝ → ℝ := fun t => fp t - (K : ℝ)
  have hdg_int : IntegrableOn dg (Ioc (0 : ℝ) 1) volume :=
    (hfp_int_Ioc 0 1).sub (integrableOn_const (by simp [Real.volume_Ioc]))
  have hg10 : g 1 - g 0 = ∫ t in Ioc (0 : ℝ) 1, dg t := by
    dsimp [dg]
    rw [integral_sub (hfp_int_Ioc 0 1) (integrableOn_const (by simp [Real.volume_Ioc])),
      ← hp_sub 0 1 zero_le_one, setIntegral_const, measureReal_def, Real.volume_Ioc]
    simp [p]
    ring
  refine ⟨dg, hdg_int, ?_, hg10⟩
  let vf := Besicovitch.vitaliFamily (volume : Measure ℝ)
  have herr_bound : ∀ (x a b : ℝ), a < b → Ioc a b ⊆ Metric.closedBall x (b - a) →
      ‖(p b - p a) / (b - a) - fp x‖ ≤
        2 * ⨍ t in Metric.closedBall x (b - a), ‖fp t - fp x‖ ∂volume := by
    intro x a b hab hsub
    set r : ℝ := b - a
    have hr_pos : 0 < r := sub_pos.mpr hab
    have hdiff_eq : (p b - p a) / r - fp x = r⁻¹ * ∫ t in Ioc a b, (fp t - fp x) := by
      have hint_sub : ∫ t in Ioc a b, (fp t - fp x) = (p b - p a) - r * fp x := by
        rw [integral_sub (hfp_int_Ioc a b) (integrableOn_const (by simp [Real.volume_Ioc])),
          ← hp_sub a b hab.le, setIntegral_const, measureReal_def, Real.volume_Ioc,
          ENNReal.toReal_ofReal hr_pos.le, smul_eq_mul]
      rw [hint_sub]
      field_simp [hr_pos.ne']
    have hint_ball : IntegrableOn (fun t => ‖fp t - fp x‖) (Metric.closedBall x r) volume :=
      ((hfp_loc.integrableOn_isCompact (isCompact_closedBall x r)).sub
        (integrableOn_const (by rw [Real.closedBall_eq_Icc]; simp [Real.volume_Icc]))).norm
    have hvol_ball : volume.real (Metric.closedBall x r) = 2 * r := by
      rw [measureReal_def, Real.closedBall_eq_Icc, Real.volume_Icc]
      have h2r : (x + r) - (x - r) = 2 * r := by ring
      rw [h2r, ENNReal.toReal_ofReal (by linarith)]
    rw [hdiff_eq, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    calc r⁻¹ * ‖∫ t in Ioc a b, (fp t - fp x)‖
        ≤ r⁻¹ * ∫ t in Ioc a b, ‖fp t - fp x‖ :=
          mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hr_pos.le)
      _ ≤ r⁻¹ * ∫ t in Metric.closedBall x r, ‖fp t - fp x‖ :=
          mul_le_mul_of_nonneg_left
            (setIntegral_mono_set hint_ball (Eventually.of_forall fun _ => norm_nonneg _)
              hsub.eventuallySubset)
            (inv_nonneg.mpr hr_pos.le)
      _ = 2 * ⨍ t in Metric.closedBall x r, ‖fp t - fp x‖ ∂volume := by
          rw [setAverage_eq, hvol_ball, smul_eq_mul]
          field_simp [hr_pos.ne']
  filter_upwards [VitaliFamily.ae_tendsto_average_norm_sub vf hfp_loc] with x hx
  have hball0 : Tendsto (fun r : ℝ => 2 * ⨍ t in Metric.closedBall x r, ‖fp t - fp x‖ ∂volume)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa using (hx.comp (Besicovitch.tendsto_filterAt volume x)).const_mul 2
  have hp_deriv : HasDerivAt p (fp x) x := by
    rw [hasDerivAt_iff_tendsto_slope_left_right]
    constructor
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsub_left : Tendsto (fun y : ℝ => x - y) (𝓝[<] x) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hcont : ContinuousAt (fun y : ℝ => x - y) x :=
            continuousAt_const.sub continuousAt_id
          simpa [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
          exact sub_pos.mpr hy
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (hball0.comp hsub_left)
      filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
      have hslope_eq : slope p x y = (p x - p y) / (x - y) := by
        rw [slope_def_field]
        have h1 : p y - p x = -(p x - p y) := by ring
        have h2 : y - x = -(x - y) := by ring
        rw [h1, h2, neg_div_neg_eq]
      rw [hslope_eq]
      refine herr_bound x y x hy ?_
      rw [Real.closedBall_eq_Icc]
      intro z hz
      exact ⟨by linarith [hz.1], by linarith [hz.2, hy]⟩
    · rw [tendsto_iff_norm_sub_tendsto_zero]
      have hsub_right : Tendsto (fun y : ℝ => y - x) (𝓝[>] x) (𝓝[>] (0 : ℝ)) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have hcont : ContinuousAt (fun y : ℝ => y - x) x :=
            continuousAt_id.sub continuousAt_const
          simpa [sub_self] using hcont.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
          exact sub_pos.mpr hy
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
        (hball0.comp hsub_right)
      filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
      rw [slope_def_field]
      refine herr_bound x x y hy ?_
      rw [Real.closedBall_eq_Icc]
      intro z hz
      exact ⟨by linarith [hz.1, hy], by linarith [hz.2]⟩
  have heq : g = fun y : ℝ => p y - (K : ℝ) * y := by
    ext y; dsimp [p]; ring
  rw [heq]
  exact hp_deriv.fun_sub (hasDerivAt_const_mul (K : ℝ))

private lemma lipschitzWith_ae_differentiableAt_real {K : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith K g) :
    ∀ᵐ x : ℝ, DifferentiableAt ℝ g x := by
  obtain ⟨_, _, hae, _⟩ := lipschitzWith_ae_hasDerivAt_and_sub hg
  exact hae.mono fun _ hx => hx.differentiableAt

private lemma lipschitzWith_ae_differentiableAt_cn {n : ℕ} {K : ℝ≥0} {σ : ℝ → Cn n}
    (hσ : LipschitzWith K σ) :
    ∀ᵐ t : ℝ, DifferentiableAt ℝ σ t := by
  have hcoord : ∀ i : Fin n, ∀ᵐ t : ℝ, DifferentiableAt ℝ (fun s => (σ s).ofLp i) t := by
    intro i
    have hre_lip : LipschitzWith K (fun s => ((σ s).ofLp i).re) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro s t
      rw [Real.dist_eq, ← Complex.sub_re]
      calc |((σ s).ofLp i - (σ t).ofLp i).re|
          ≤ ‖(σ s).ofLp i - (σ t).ofLp i‖ := Complex.abs_re_le_norm _
        _ = ‖(σ s - σ t).ofLp i‖ := rfl
        _ ≤ ‖σ s - σ t‖ := PiLp.norm_apply_le (σ s - σ t) i
        _ = dist (σ s) (σ t) := (dist_eq_norm _ _).symm
        _ ≤ K * dist s t := hσ.dist_le_mul s t
    have him_lip : LipschitzWith K (fun s => ((σ s).ofLp i).im) := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro s t
      rw [Real.dist_eq, ← Complex.sub_im]
      calc |((σ s).ofLp i - (σ t).ofLp i).im|
          ≤ ‖(σ s).ofLp i - (σ t).ofLp i‖ := Complex.abs_im_le_norm _
        _ = ‖(σ s - σ t).ofLp i‖ := rfl
        _ ≤ ‖σ s - σ t‖ := PiLp.norm_apply_le (σ s - σ t) i
        _ = dist (σ s) (σ t) := (dist_eq_norm _ _).symm
        _ ≤ K * dist s t := hσ.dist_le_mul s t
    filter_upwards [lipschitzWith_ae_differentiableAt_real hre_lip,
      lipschitzWith_ae_differentiableAt_real him_lip] with t hre him
    have hc1 : DifferentiableAt ℝ (fun s => (((σ s).ofLp i).re : ℂ)) t :=
      Complex.ofRealCLM.differentiableAt.comp t hre
    have hc2 : DifferentiableAt ℝ (fun s => (((σ s).ofLp i).im : ℂ) * Complex.I) t :=
      (Complex.ofRealCLM.differentiableAt.comp t him).mul_const Complex.I
    have heq : (fun s => (σ s).ofLp i) =
        fun s => (((σ s).ofLp i).re : ℂ) + (((σ s).ofLp i).im : ℂ) * Complex.I := by
      ext s
      exact (Complex.re_add_im ((σ s).ofLp i)).symm
    rw [heq]
    exact hc1.add hc2
  filter_upwards [ae_all_iff.mpr hcoord] with t ht
  have hpi : DifferentiableAt ℝ (fun s => (σ s).ofLp) t :=
    differentiableAt_pi.mpr ht
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n => ℂ)).symm.differentiableAt.comp t hpi

private lemma lipschitzWith_abs_sub_le_lintegral {K : ℝ≥0} {g : ℝ → ℝ}
    (hg : LipschitzWith K g) :
    ENNReal.ofReal |g 1 - g 0| ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv g t| := by
  obtain ⟨dg, _, hae, hg10⟩ := lipschitzWith_ae_hasDerivAt_and_sub hg
  have hae_eq : dg =ᵐ[volume.restrict (Ioc (0 : ℝ) 1)] deriv g :=
    ae_restrict_of_ae (hae.mono fun _ hx => hx.deriv.symm)
  rw [hg10, integral_congr_ae hae_eq, ← Real.norm_eq_abs, ofReal_norm]
  calc ‖∫ t in Ioc (0 : ℝ) 1, deriv g t‖ₑ
      ≤ ∫⁻ t in Ioc (0 : ℝ) 1, ‖deriv g t‖ₑ := enorm_integral_le_lintegral_enorm _
    _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv g t| := by
        rw [Measure.restrict_congr_set Ioc_ae_eq_Icc]
        refine lintegral_congr fun t => ?_
        rw [← ofReal_norm, Real.norm_eq_abs]

private lemma abs_log_sub_le_of_ge {δ x y : ℝ} (hδ : 0 < δ) (hx : δ ≤ x) (hy : δ ≤ y) :
    |Real.log x - Real.log y| ≤ δ⁻¹ * |x - y| := by
  have haux : ∀ u v : ℝ, δ ≤ u → u ≤ v → Real.log v - Real.log u ≤ δ⁻¹ * (v - u) := by
    intro u v hu huv
    have hu_pos : 0 < u := hδ.trans_le hu
    have hv_pos : 0 < v := hu_pos.trans_le huv
    have hdiv_pos : 0 < v / u := div_pos hv_pos hu_pos
    calc Real.log v - Real.log u
        = Real.log (v / u) := (Real.log_div hv_pos.ne' hu_pos.ne').symm
      _ ≤ v / u - 1 := Real.log_le_sub_one_of_pos hdiv_pos
      _ = u⁻¹ * (v - u) := by field_simp [hu_pos.ne']
      _ ≤ δ⁻¹ * (v - u) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hδ hu) (sub_nonneg.mpr huv)
  rcases le_total x y with hxy | hyx
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hδ.trans_le hx) hxy)),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy)]
    exact haux x y hx hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (hδ.trans_le hy) hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact haux y x hy hyx

private lemma abs_deriv_log_norm_complex_le {w : ℝ → ℂ} {w' : ℂ} {t : ℝ}
    (hw : HasDerivAt w w' t) (hwt : w t ≠ 0) :
    |deriv (fun s => Real.log ‖w s‖) t| ≤ ‖w'‖ / ‖w t‖ := by
  let q : ℝ → ℝ := fun s => (w s).re ^ 2 + (w s).im ^ 2
  have hq_eq : ∀ s : ℝ, q s = ‖w s‖ ^ 2 := by
    intro s
    rw [Complex.sq_norm, Complex.normSq_apply]
    dsimp [q]
    ring
  have hwt_pos : 0 < ‖w t‖ := norm_pos_iff.mpr hwt
  have hqt_pos : 0 < q t := by
    rw [hq_eq]
    exact sq_pos_of_pos hwt_pos
  have hw_cont : ContinuousAt w t := hw.continuousAt
  have hev_ne : ∀ᶠ s in 𝓝 t, w s ≠ 0 :=
    hw_cont.eventually_ne hwt
  have heq : (fun s => Real.log ‖w s‖) =ᶠ[𝓝 t] fun s => (1 / 2 : ℝ) * Real.log (q s) := by
    filter_upwards [hev_ne] with s hws
    have hws_pos : 0 < ‖w s‖ := norm_pos_iff.mpr hws
    rw [hq_eq, Real.log_pow]
    push_cast
    ring
  have hre : HasDerivAt (fun s => (w s).re) w'.re t :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hw)
  have him : HasDerivAt (fun s => (w s).im) w'.im t :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hw)
  have hq_deriv : HasDerivAt q (2 * (w t).re * w'.re + 2 * (w t).im * w'.im) t := by
    have h1 : HasDerivAt (fun s => (w s).re ^ 2) (2 * (w t).re * w'.re) t :=
      (hre.pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun s => (w s).im ^ 2) (2 * (w t).im * w'.im) t :=
      (him.pow 2).congr_deriv (by ring)
    exact h1.fun_add h2
  have hlog_deriv : HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log (q s))
      (((w t).re * w'.re + (w t).im * w'.im) / q t) t := by
    have hd := (hq_deriv.log hqt_pos.ne').const_mul (1 / 2 : ℝ)
    refine hd.congr_deriv ?_
    field_simp [hqt_pos.ne']
  rw [heq.deriv_eq, hlog_deriv.deriv, hq_eq, abs_div, abs_of_pos (sq_pos_of_pos hwt_pos)]
  have hcs : ((w t).re * w'.re + (w t).im * w'.im) ^ 2 ≤ ‖w t‖ ^ 2 * ‖w'‖ ^ 2 := by
    have hw1 : ‖w t‖ ^ 2 = (w t).re ^ 2 + (w t).im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hw2 : ‖w'‖ ^ 2 = w'.re ^ 2 + w'.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    rw [hw1, hw2]
    have hlag : ((w t).re ^ 2 + (w t).im ^ 2) * (w'.re ^ 2 + w'.im ^ 2) -
        ((w t).re * w'.re + (w t).im * w'.im) ^ 2 =
        ((w t).re * w'.im - (w t).im * w'.re) ^ 2 := by ring
    linarith [sq_nonneg ((w t).re * w'.im - (w t).im * w'.re)]
  have habs_le : |(w t).re * w'.re + (w t).im * w'.im| ≤ ‖w t‖ * ‖w'‖ := by
    have hnn : 0 ≤ ‖w t‖ * ‖w'‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
    rw [← sq_le_sq₀ (abs_nonneg _) hnn, sq_abs, mul_pow]
    exact hcs
  calc |(w t).re * w'.re + (w t).im * w'.im| / ‖w t‖ ^ 2
      ≤ (‖w t‖ * ‖w'‖) / ‖w t‖ ^ 2 :=
        div_le_div_of_nonneg_right habs_le (sq_nonneg _)
    _ = ‖w'‖ / ‖w t‖ := by
        rw [sq, mul_div_mul_left _ _ hwt_pos.ne']

private lemma kobayashiRoyden_ge_quarter_support {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ} (hdisj : ∀ w ∈ Ω, ℓ w ≠ c)
    {u : Cn n} (hu : u ∈ Ω) (v : Cn n) :
    (1 / 4 : ℝ) * (‖ℓ v‖ / ‖ℓ u - c‖) ≤ kobayashiRoyden Ω u v := by
  rcases eq_or_ne (ℓ v) 0 with hℓv0 | hℓv
  · rw [hℓv0, norm_zero, zero_div, mul_zero]
    exact kobayashiRoyden_nonneg Ω u v
  · have hv : v ≠ 0 := by
      intro hv0
      exact hℓv (by simp [hv0])
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hR_pos : 0 < dirRadius Ω u v := dirRadius_pos hc.isOpen hb hu hv
    have huc_pos : 0 < ‖ℓ u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj u hu))
    have hℓv_pos : 0 < ‖ℓ v‖ := norm_pos_iff.mpr hℓv
    let ζ : ℂ := -((ℓ u - c) / ℓ v) * (‖v‖ : ℂ)
    have hw_not_mem : u + (ζ / (‖v‖ : ℂ)) • v ∉ Ω := by
      intro hw
      apply hdisj _ hw
      have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      have hζ_div : ζ / (‖v‖ : ℂ) = -((ℓ u - c) / ℓ v) := by
        dsimp [ζ]
        exact mul_div_cancel_right₀ _ hvn
      rw [hζ_div, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hℓv]
      ring
    have hR_le : dirRadius Ω u v ≤ ‖ζ‖ := by
      by_contra hlt
      push Not at hlt
      exact hw_not_mem (mem_of_lt_dirRadius hlt)
    have hζ_norm : ‖ζ‖ = ‖ℓ u - c‖ / ‖ℓ v‖ * ‖v‖ := by
      dsimp [ζ]
      rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
    rw [hζ_norm] at hR_le
    have hgauge : ‖ℓ v‖ / ‖ℓ u - c‖ ≤ ‖v‖ / dirRadius Ω u v := by
      rw [div_le_div_iff₀ huc_pos hR_pos]
      have h1 := mul_le_mul_of_nonneg_left hR_le hℓv_pos.le
      calc ‖ℓ v‖ * dirRadius Ω u v
          ≤ ‖ℓ v‖ * (‖ℓ u - c‖ / ‖ℓ v‖ * ‖v‖) := h1
        _ = ‖v‖ * ‖ℓ u - c‖ := by field_simp [hℓv_pos.ne']
    have hnpz := Cited.npz_kobayashi_lower Ω hb hc u hu v hv
    calc (1 / 4 : ℝ) * (‖ℓ v‖ / ‖ℓ u - c‖)
        ≤ (1 / 4 : ℝ) * (‖v‖ / dirRadius Ω u v) :=
          mul_le_mul_of_nonneg_left hgauge (by norm_num)
      _ = ‖v‖ / (4 * dirRadius Ω u v) := by ring
      _ ≤ kobayashiRoyden Ω u v := hnpz

/-- Self-contained global complex-support lower bound on `kobayashiDist` (Proposition 5.6, (2.3)):
for any complex affine hyperplane `{ℓ = c}` disjoint from `Ω` and any `z, w ∈ Ω`,
`kobayashiDist Ω z w ≥ (1 / 4) * |log (‖ℓ z - c‖ / ‖ℓ w - c‖)|`. -/
private lemma kobayashiDist_ge_quarter_abs_log {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ} (hdisj : ∀ u ∈ Ω, ℓ u ≠ c)
    {z w : Cn n} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    (1 / 4 : ℝ) * |Real.log (‖ℓ z - c‖ / ‖ℓ w - c‖)| ≤ kobayashiDist Ω z w := by
  rcases eq_or_ne z w with rfl | hzw
  · have hzc_pos : 0 < ‖ℓ z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj z hz))
    rw [div_self hzc_pos.ne', Real.log_one, abs_zero, mul_zero]
    exact kobayashiDist_nonneg Ω z z
  · set m : ℝ := (1 / 4 : ℝ) * |Real.log (‖ℓ z - c‖ / ‖ℓ w - c‖)|
    have hm_nonneg : 0 ≤ m := by positivity
    have hcurve : ∀ σ : ℝ → Cn n, IsAdmissibleCurve Ω z w σ →
        ENNReal.ofReal m ≤ gaugeLength (kobayashiRoyden Ω) σ := by
      intro σ hσ
      obtain ⟨⟨Kσ, hlip_σ⟩, hσ0, hσ1, hσ_mem⟩ := hσ
      let σ₀ : ℝ → Cn n := fun t => σ (clampUnit t)
      have hσ₀_lip : LipschitzWith Kσ σ₀ := by
        have hcomp : LipschitzWith (Kσ * 1) (σ ∘ clampUnit) :=
          hlip_σ.comp lipschitzWith_clampUnit
        rwa [mul_one] at hcomp
      have hσ₀_mem : ∀ t : ℝ, σ₀ t ∈ Ω := fun t => hσ_mem _ (clampUnit_mem_Icc t)
      let f_ell : ℝ → ℂ := fun t => ℓ (σ₀ t) - c
      have hf_cont : Continuous (fun t : ℝ => ‖f_ell t‖) :=
        (ℓ.continuous.comp hσ₀_lip.continuous).sub continuous_const |>.norm
      obtain ⟨t_min, ht_min_mem, ht_min⟩ :=
        isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hf_cont.continuousOn
      set δ : ℝ := ‖f_ell t_min‖
      have hδ_pos : 0 < δ :=
        norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj _ (hσ₀_mem t_min)))
      have hδ_le : ∀ t : ℝ, δ ≤ ‖f_ell t‖ := by
        intro t
        have hclamp : ‖f_ell (clampUnit t)‖ = ‖f_ell t‖ := by
          simp [f_ell, σ₀, clampUnit_eq_self (clampUnit_mem_Icc t)]
        rw [← hclamp]
        exact ht_min (clampUnit_mem_Icc t)
      let g : ℝ → ℝ := fun t => Real.log ‖f_ell t‖
      let Kg : ℝ≥0 := ⟨δ⁻¹ * (‖ℓ‖ * (Kσ : ℝ)), by positivity⟩
      have hg_lip : LipschitzWith Kg g := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro s t
        rw [Real.dist_eq, Real.dist_eq]
        calc |Real.log ‖f_ell s‖ - Real.log ‖f_ell t‖|
            ≤ δ⁻¹ * |‖f_ell s‖ - ‖f_ell t‖| :=
              abs_log_sub_le_of_ge hδ_pos (hδ_le s) (hδ_le t)
          _ ≤ δ⁻¹ * ‖f_ell s - f_ell t‖ :=
              mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le _ _) (inv_nonneg.mpr hδ_pos.le)
          _ = δ⁻¹ * ‖ℓ (σ₀ s - σ₀ t)‖ := by
              congr 2
              dsimp [f_ell]
              rw [sub_sub_sub_cancel_right, ← map_sub]
          _ ≤ δ⁻¹ * (‖ℓ‖ * ‖σ₀ s - σ₀ t‖) :=
              mul_le_mul_of_nonneg_left (ℓ.le_opNorm _) (inv_nonneg.mpr hδ_pos.le)
          _ ≤ δ⁻¹ * (‖ℓ‖ * ((Kσ : ℝ) * |s - t|)) := by
              gcongr
              simpa [dist_eq_norm, Real.dist_eq] using hσ₀_lip.dist_le_mul s t
          _ = (Kg : ℝ) * |s - t| := by
              rw [show (Kg : ℝ) = δ⁻¹ * (‖ℓ‖ * (Kσ : ℝ)) from rfl]
              ring
      have hg10 : |g 1 - g 0| = |Real.log (‖ℓ z - c‖ / ‖ℓ w - c‖)| := by
        have hzw_pos1 : 0 < ‖ℓ z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj z hz))
        have hzw_pos2 : 0 < ‖ℓ w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj w hw))
        have hg0 : g 0 = Real.log ‖ℓ z - c‖ := by simp [g, f_ell, σ₀, clampUnit, hσ0]
        have hg1 : g 1 = Real.log ‖ℓ w - c‖ := by simp [g, f_ell, σ₀, clampUnit, hσ1]
        rw [hg1, hg0, abs_sub_comm, ← Real.log_div hzw_pos1.ne' hzw_pos2.ne']
      have hae_le : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
          ENNReal.ofReal ((1 / 4 : ℝ) * |deriv g t|) ≤
            ENNReal.ofReal (kobayashiRoyden Ω (σ₀ t) (deriv σ₀ t)) := by
        refine ae_restrict_of_ae ?_
        filter_upwards [lipschitzWith_ae_differentiableAt_cn hσ₀_lip] with t ht
        apply ENNReal.ofReal_le_ofReal
        have hf_deriv : HasDerivAt f_ell (ℓ (deriv σ₀ t)) t := by
          have h1 : HasDerivAt (fun s => ℓ (σ₀ s)) (ℓ (deriv σ₀ t)) t :=
            (ℓ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t ht.hasDerivAt
          simpa [f_ell] using h1.sub_const c
        have hf_ne : f_ell t ≠ 0 := sub_ne_zero.mpr (hdisj _ (hσ₀_mem t))
        have hlog_bd : |deriv g t| ≤ ‖ℓ (deriv σ₀ t)‖ / ‖f_ell t‖ :=
          abs_deriv_log_norm_complex_le hf_deriv hf_ne
        calc (1 / 4 : ℝ) * |deriv g t|
            ≤ (1 / 4 : ℝ) * (‖ℓ (deriv σ₀ t)‖ / ‖f_ell t‖) :=
              mul_le_mul_of_nonneg_left hlog_bd (by norm_num)
          _ ≤ kobayashiRoyden Ω (σ₀ t) (deriv σ₀ t) :=
              kobayashiRoyden_ge_quarter_support hb hc hdisj (hσ₀_mem t) (deriv σ₀ t)
      calc ENNReal.ofReal m
          = ENNReal.ofReal (1 / 4 : ℝ) * ENNReal.ofReal |g 1 - g 0| := by
              rw [hg10, ← ENNReal.ofReal_mul (by norm_num)]
        _ ≤ ENNReal.ofReal (1 / 4 : ℝ) *
              ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv g t| := by
              gcongr
              exact lipschitzWith_abs_sub_le_lintegral hg_lip
        _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 / 4 : ℝ) * |deriv g t|) := by
              rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
              refine lintegral_congr fun t => ?_
              rw [ENNReal.ofReal_mul (by norm_num)]
        _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (kobayashiRoyden Ω (σ₀ t) (deriv σ₀ t)) :=
              lintegral_mono_ae hae_le
        _ = gaugeLength (kobayashiRoyden Ω) σ₀ := rfl
        _ = gaugeLength (kobayashiRoyden Ω) σ := gaugeLength_comp_clampUnit _ _
    have hpos : 0 < kobayashiDist Ω z w := hG.isMetricOn.pos_of_ne hz hw hzw
    have hne_top : integratedEdist Ω (kobayashiRoyden Ω) z w ≠ ⊤ := by
      intro htop
      rw [kobayashiDist, integratedDist_eq_toReal, htop, ENNReal.toReal_top] at hpos
      exact lt_irrefl 0 hpos
    rw [kobayashiDist, integratedDist_eq_toReal, ← ENNReal.toReal_ofReal hm_nonneg]
    exact ENNReal.toReal_mono hne_top (le_iInf₂ hcurve)

/-- Integrating a pointwise `kobayashiRoyden` bound `≤ M` along a `C¹` curve `γ : [a, b] → Ω`
with bounded derivative gives `kobayashiDist Ω (γ s) (γ t) ≤ M * |s - t|` for all `s, t ∈ [a, b]`. -/
private lemma kobayashiDist_curve_le {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {a b M : ℝ} (hM : 0 ≤ M) {γ γ' : ℝ → Cn n} {B : ℝ≥0}
    (hmem : ∀ u ∈ Icc a b, γ u ∈ Ω)
    (hderiv : ∀ u : ℝ, HasDerivAt γ (γ' u) u)
    (hnorm : ∀ u ∈ Icc a b, ‖γ' u‖₊ ≤ B)
    (hroyden : ∀ u ∈ Icc a b, kobayashiRoyden Ω (γ u) (γ' u) ≤ M)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    kobayashiDist Ω (γ s) (γ t) ≤ M * |s - t| := by
  let φ : ℝ → ℝ := fun τ => s + τ * (t - s)
  let σ_raw : ℝ → Cn n := fun τ => γ (φ τ)
  have hφ_mem : ∀ τ ∈ Icc (0 : ℝ) 1, φ τ ∈ Icc a b := by
    intro τ hτ
    dsimp [φ]
    constructor <;> nlinarith [hs.1, hs.2, ht.1, ht.2, hτ.1, hτ.2]
  have hσ_deriv : ∀ τ : ℝ, HasDerivAt σ_raw ((t - s) • γ' (φ τ)) τ := by
    intro τ
    have hφ_d : HasDerivAt φ (t - s) τ := by
      simpa [φ, one_mul] using ((hasDerivAt_id τ).mul_const (t - s)).const_add s
    exact (hderiv (φ τ)).scomp τ hφ_d
  let Kσ : ℝ≥0 := ‖t - s‖₊ * B
  have hσ_lip : LipschitzOnWith Kσ σ_raw (Icc (0 : ℝ) 1) := by
    refine (convex_Icc (0 : ℝ) 1).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
      (fun τ _ => (hσ_deriv τ).hasDerivWithinAt) fun τ hτ => ?_
    rw [nnnorm_smul]
    exact mul_le_mul' le_rfl (hnorm (φ τ) (hφ_mem τ hτ))
  have hadm : IsAdmissibleCurve Ω (γ s) (γ t) (fun τ => σ_raw (clampUnit τ)) :=
    isAdmissibleCurve_comp_clampUnit hσ_lip
      (by simp [σ_raw, φ])
      (by dsimp [σ_raw, φ]; congr 1; ring)
      (fun τ hτ => hmem (φ τ) (hφ_mem τ hτ))
  have hlen : gaugeLength (kobayashiRoyden Ω) (fun τ => σ_raw (clampUnit τ)) ≤
      ENNReal.ofReal (M * |s - t|) := by
    rw [gaugeLength_comp_clampUnit]
    unfold gaugeLength
    have hae : ∀ᵐ τ ∂(volume.restrict (Icc (0 : ℝ) 1)),
        ENNReal.ofReal (kobayashiRoyden Ω (σ_raw τ) (deriv σ_raw τ)) ≤
          ENNReal.ofReal (M * |s - t|) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun τ hτ => ?_
      apply ENNReal.ofReal_le_ofReal
      rw [(hσ_deriv τ).deriv,
        kobayashiRoyden_real_smul hΩ (hmem (φ τ) (hφ_mem τ hτ)) (t - s) (γ' (φ τ)),
        abs_sub_comm t s, mul_comm]
      exact mul_le_mul_of_nonneg_right (hroyden (φ τ) (hφ_mem τ hτ)) (abs_nonneg _)
    calc ∫⁻ τ in Icc (0 : ℝ) 1, ENNReal.ofReal (kobayashiRoyden Ω (σ_raw τ) (deriv σ_raw τ))
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (M * |s - t|) := lintegral_mono_ae hae
      _ = ENNReal.ofReal (M * |s - t|) := by simp [Real.volume_Icc]
  exact integratedDist_le_of_isAdmissibleCurve hadm (mul_nonneg hM (abs_nonneg _)) hlen

private lemma exists_frontier_on_unit_dirRadius_sphere {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) {z : Cn n} (hz : z ∈ Ω)
    {v : Cn n} (hv_norm : ‖v‖ = 1) :
    ∃ ζ₀ : ℂ, ‖ζ₀‖ = dirRadius Ω z v ∧ z + ζ₀ • v ∈ frontier Ω := by
  have hv : v ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hv_norm
    norm_num at hv_norm
  set R := dirRadius Ω z v
  have hR_pos : 0 < R := dirRadius_pos hΩ hb hz hv
  let φ : ℂ → Cn n := fun ζ => z + ζ • v
  have hφ_cont : Continuous φ :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hφ_dist : ∀ ζ₁ ζ₂ : ℂ, dist (φ ζ₁) (φ ζ₂) = ‖ζ₁ - ζ₂‖ := by
    intro ζ₁ ζ₂
    dsimp [φ]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul, hv_norm, mul_one]
  have hφ_in : ∀ ζ : ℂ, ‖ζ‖ < R → φ ζ ∈ Ω := by
    intro ζ hζ
    have hmem := mem_of_lt_dirRadius hζ
    rwa [hv_norm, Complex.ofReal_one, div_one] at hmem
  have hφ_cl : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, φ ζ ∈ closure Ω := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R := by simpa using hζ
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := max 0 (1 - ε / (2 * R))
    have ht_nonneg : 0 ≤ t := le_max_left _ _
    have ht_lt : t < 1 :=
      max_lt zero_lt_one (sub_lt_self 1 (div_pos hε (mul_pos two_pos hR_pos)))
    have h1_sub_t : 1 - t ≤ ε / (2 * R) := by
      have : 1 - ε / (2 * R) ≤ t := le_max_right _ _
      linarith
    have hw_lt : ‖(t : ℂ) * ζ‖ < R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nonneg, hζ_norm]
      exact mul_lt_of_lt_one_left hR_pos ht_lt
    refine ⟨φ ((t : ℂ) * ζ), hφ_in _ hw_lt, ?_⟩
    rw [hφ_dist]
    have hsub : ζ - (t : ℂ) * ζ = ((1 - t : ℝ) : ℂ) * ζ := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hζ_norm]
    calc (1 - t) * R
        ≤ (ε / (2 * R)) * R := mul_le_mul_of_nonneg_right h1_sub_t hR_pos.le
      _ = ε / 2 := by rw [← div_div, div_mul_cancel₀ _ hR_pos.ne']
      _ < ε := half_lt_self hε
  by_contra hno
  push Not at hno
  have hφ_mem : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, φ ζ ∈ Ω := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R := by simpa using hζ
    have hnot_fr : φ ζ ∉ frontier Ω := hno ζ hζ_norm
    have hcl : φ ζ ∈ closure Ω := hφ_cl ζ hζ
    by_contra hnot_mem
    apply hnot_fr
    rw [frontier, hΩ.interior_eq]
    exact ⟨hcl, hnot_mem⟩
  have hS_comp : IsCompact (Metric.sphere (0 : ℂ) R) := isCompact_sphere (0 : ℂ) R
  have hS_ne : (Metric.sphere (0 : ℂ) R).Nonempty := by
    refine ⟨(R : ℂ), ?_⟩
    simp [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  obtain ⟨ζ₁, hζ₁, hmin⟩ :=
    hS_comp.exists_isMinOn hS_ne (((continuous_bdist Ω).comp hφ_cont).continuousOn)
  set δ := bdist Ω (φ ζ₁)
  have hδ_pos : 0 < δ := bdist_pos_of_isBounded hn hΩ hb (hφ_mem ζ₁ hζ₁)
  have hRδ : R + δ ≤ R := by
    refine le_dirRadius_of_isBounded hb hv (by linarith) ?_
    intro w hw
    rw [hv_norm, Complex.ofReal_one, div_one]
    by_cases hwR : ‖w‖ < R
    · exact hφ_in w hwR
    · push Not at hwR
      have hw_pos : 0 < ‖w‖ := hR_pos.trans_le hwR
      let ζ : ℂ := ((R / ‖w‖ : ℝ) : ℂ) * w
      have hζ_mem : ζ ∈ Metric.sphere (0 : ℂ) R := by
        simp only [Metric.mem_sphere, dist_zero_right, ζ, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hR_pos.le hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']
      have hδ_le : δ ≤ bdist Ω (φ ζ) := hmin hζ_mem
      apply ball_bdist_subset_of_isOpen hΩ (hφ_mem ζ hζ_mem)
      rw [Metric.mem_ball, hφ_dist]
      have hw_sub : w - ζ = (((‖w‖ - R) / ‖w‖ : ℝ) : ℂ) * w := by
        dsimp [ζ]
        have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
        apply mul_right_cancel₀ hwn
        push_cast
        calc (w - ↑R / ↑‖w‖ * w) * ↑‖w‖
            = w * ↑‖w‖ - (↑R / ↑‖w‖ * ↑‖w‖) * w := by ring
          _ = w * ↑‖w‖ - ↑R * w := by rw [div_mul_cancel₀ _ hwn]
          _ = (↑‖w‖ - ↑R) / ↑‖w‖ * ↑‖w‖ * w := by rw [div_mul_cancel₀ _ hwn]; ring
          _ = (↑‖w‖ - ↑R) / ↑‖w‖ * w * ↑‖w‖ := by ring
      rw [hw_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hwR) hw_pos.le),
        div_mul_cancel₀ _ hw_pos.ne']
      linarith
  linarith

/-! ### Two-plane curves and quasi-geodesic quadrilateral helpers -/

private def planePt {n : ℕ} (p e v : Cn n) (ξ ζ : ℂ) : Cn n :=
  p + ξ • e + ζ • v

private lemma planePt_add_e {n : ℕ} (p e v : Cn n) (ξ ζ w : ℂ) :
    planePt p e v ξ ζ + w • e = planePt p e v (ξ + w) ζ := by
  unfold planePt
  rw [add_smul]
  abel

private lemma planePt_add_v {n : ℕ} (p e v : Cn n) (ξ ζ w : ℂ) :
    planePt p e v ξ ζ + w • v = planePt p e v ξ (ζ + w) := by
  unfold planePt
  rw [add_smul, add_assoc]

private noncomputable def vertCurve {n : ℕ} (p e v : Cn n) (r : ℝ) (ζ : ℂ) (s : ℝ) : Cn n :=
  planePt p e v ((r * Real.exp (-s) : ℝ) : ℂ) ζ

private noncomputable def horizCurve {n : ℕ} (p e v : Cn n) (R u s : ℝ) : Cn n :=
  planePt p e v (u : ℂ) ((R * (1 - Real.exp (-s)) : ℝ) : ℂ)

private lemma hasDerivAt_vertCurve {n : ℕ} (p e v : Cn n) (r : ℝ) (ζ : ℂ) (s : ℝ) :
    HasDerivAt (vertCurve p e v r ζ) ((-(r * Real.exp (-s))) • e) s := by
  have heq : vertCurve p e v r ζ = fun τ : ℝ => p + (r * Real.exp (-τ)) • e + ζ • v := by
    funext τ
    simp only [vertCurve, planePt, Complex.coe_smul]
  rw [heq]
  have hd1 : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (-Real.exp (-s)) s :=
    ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by ring)
  have hd_scalar : HasDerivAt (fun τ : ℝ => r * Real.exp (-τ)) (-(r * Real.exp (-s))) s :=
    (hd1.const_mul r).congr_deriv (by ring)
  exact ((hd_scalar.smul_const e).const_add p).add_const (ζ • v)

private lemma hasDerivAt_horizCurve {n : ℕ} (p e v : Cn n) (R u s : ℝ) :
    HasDerivAt (horizCurve p e v R u) ((R * Real.exp (-s)) • v) s := by
  have heq : horizCurve p e v R u =
      fun τ : ℝ => p + (u : ℂ) • e + (R * (1 - Real.exp (-τ))) • v := by
    funext τ
    simp only [horizCurve, planePt, Complex.coe_smul]
  rw [heq]
  have hd1 : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (-Real.exp (-s)) s :=
    ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_id s).neg).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun τ : ℝ => 1 - Real.exp (-τ)) (Real.exp (-s)) s :=
    (hd1.const_sub 1).congr_deriv (by ring)
  exact ((hd2.const_mul R).smul_const v).const_add (p + (u : ℂ) • e)

private lemma vertCurve_u_mem {b r T s : ℝ} (hr_pos : 0 < r)
    (hexp_negT : r * Real.exp (-T) = b) (hs : s ∈ Icc 0 T) :
    r * Real.exp (-s) ∈ Icc b r := by
  constructor
  · rw [← hexp_negT]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.2])) hr_pos.le
  · calc r * Real.exp (-s)
        ≤ r * Real.exp 0 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [hs.1])) hr_pos.le
      _ = r := by simp

private lemma vertCurve_isQuasiGeodesicFor {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    {p e v' : Cn n} {ℓ : Cn n →L[ℂ] ℂ}
    (he_norm : ‖e‖ = 1) (hℓe_ne : ℓ e ≠ 0)
    (hsupp_p : ∀ w ∈ Ω, ℓ w ≠ ℓ p)
    (hℓp_norm : ∀ ξ ζ : ℂ, ‖ℓ (planePt p e v' ξ ζ) - ℓ p‖ = ‖ℓ e‖ * ‖ξ‖)
    {c₀ Λ b r R_minus T : ℝ}
    (hc₀_pos : 0 < c₀) (hb_pos : 0 < b) (hr_pos : 0 < r) (hT_pos : 0 < T)
    (hexp_negT : r * Real.exp (-T) = b)
    (hΛ_ge_one : 1 ≤ Λ) (hΛ_ge_c₀_inv : c₀⁻¹ ≤ Λ) (hΛ_inv_le_quarter : Λ⁻¹ ≤ 1 / 4)
    (hpoly_u : ∀ u ∈ Icc b r, ∀ ξ ζ : ℂ,
      ‖ξ - (u : ℂ)‖ < c₀ * u → ‖ζ‖ < R_minus → planePt p e v' ξ ζ ∈ Ω)
    {ζ : ℂ} (hζ : ‖ζ‖ < R_minus) :
    IsQuasiGeodesicFor (kobayashiDist Ω) Ω Λ 1 (vertCurve p e v' r ζ) 0 T := by
  have he_ne : e ≠ 0 := by
    intro h0; rw [h0, norm_zero] at he_norm; norm_num at he_norm
  have hℓe_norm_ne : ‖ℓ e‖ ≠ 0 := norm_ne_zero_iff.mpr hℓe_ne
  have hΛ_pos : 0 < Λ := by linarith
  have hv_mem : ∀ s ∈ Icc 0 T, vertCurve p e v' r ζ s ∈ Ω := fun s hs =>
    hpoly_u (r * Real.exp (-s)) (vertCurve_u_mem hr_pos hexp_negT hs) _ ζ
      (by simp [mul_pos hc₀_pos (hb_pos.trans_le (vertCurve_u_mem hr_pos hexp_negT hs).1)]) hζ
  let vert' : ℝ → Cn n := fun s => (-(r * Real.exp (-s))) • e
  have hv_deriv : ∀ s : ℝ, HasDerivAt (vertCurve p e v' r ζ) (vert' s) s :=
    hasDerivAt_vertCurve p e v' r ζ
  let Bv : ℝ≥0 := ⟨r, hr_pos.le⟩
  have hv_norm_bd : ∀ s ∈ Icc 0 T, ‖vert' s‖₊ ≤ Bv := by
    intro s hs
    rw [← NNReal.coe_le_coe]
    change ‖vert' s‖ ≤ r
    dsimp [vert']
    rw [norm_smul, Real.norm_eq_abs, abs_neg,
      abs_of_pos (mul_pos hr_pos (Real.exp_pos _)), he_norm, mul_one]
    exact (vertCurve_u_mem hr_pos hexp_negT hs).2
  have hv_royden : ∀ s ∈ Icc 0 T, kobayashiRoyden Ω (vertCurve p e v' r ζ s) (vert' s) ≤ Λ := by
    intro s hs
    set u_s := r * Real.exp (-s)
    have hu_s_mem : u_s ∈ Icc b r := vertCurve_u_mem hr_pos hexp_negT hs
    have hu_s_pos : 0 < u_s := hb_pos.trans_le hu_s_mem.1
    have hrad_ge : c₀ * u_s ≤ dirRadius Ω (vertCurve p e v' r ζ s) e := by
      refine le_dirRadius_of_isBounded hb he_ne (mul_pos hc₀_pos hu_s_pos) fun w hw => ?_
      rw [he_norm, Complex.ofReal_one, div_one]
      have hshift : vertCurve p e v' r ζ s + w • e = planePt p e v' ((u_s : ℂ) + w) ζ :=
        planePt_add_e p e v' (u_s : ℂ) ζ w
      rw [hshift]
      exact hpoly_u u_s hu_s_mem ((u_s : ℂ) + w) ζ (by simpa using hw) hζ
    calc kobayashiRoyden Ω (vertCurve p e v' r ζ s) (vert' s)
        = |-u_s| * kobayashiRoyden Ω (vertCurve p e v' r ζ s) e :=
          kobayashiRoyden_real_smul hc.isOpen (hv_mem s hs) (-u_s) e
      _ = u_s * kobayashiRoyden Ω (vertCurve p e v' r ζ s) e := by
          rw [abs_neg, abs_of_pos hu_s_pos]
      _ ≤ u_s * dirSupportGauge Ω (vertCurve p e v' r ζ s) e :=
          mul_le_mul_of_nonneg_left
            (kobayashiRoyden_le_dirSupportGauge hc.isOpen hb (hv_mem s hs) e) hu_s_pos.le
      _ = u_s * (1 / dirRadius Ω (vertCurve p e v' r ζ s) e) := by
          rw [dirSupportGauge, he_norm]
      _ ≤ u_s * (1 / (c₀ * u_s)) :=
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (mul_pos hc₀_pos hu_s_pos) hrad_ge) hu_s_pos.le
      _ = c₀⁻¹ := by field_simp [hc₀_pos.ne', hu_s_pos.ne']
      _ ≤ Λ := hΛ_ge_c₀_inv
  refine ⟨hT_pos.le, hΛ_ge_one, zero_le_one, hv_mem, fun s hs t ht => ⟨?_, ?_⟩⟩
  · have hlo := kobayashiDist_ge_quarter_abs_log hb hc hG hsupp_p (hv_mem s hs) (hv_mem t ht)
    have hratio : ‖ℓ (vertCurve p e v' r ζ s) - ℓ p‖ /
        ‖ℓ (vertCurve p e v' r ζ t) - ℓ p‖ = Real.exp (t - s) := by
      dsimp [vertCurve]
      rw [hℓp_norm, hℓp_norm, mul_div_mul_left _ _ hℓe_norm_ne,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos hr_pos (Real.exp_pos _)).le,
        Real.norm_of_nonneg (mul_pos hr_pos (Real.exp_pos _)).le,
        mul_div_mul_left _ _ hr_pos.ne', ← Real.exp_sub]
      congr 1
      ring
    rw [hratio, Real.log_exp, abs_sub_comm t s] at hlo
    have h1 : Λ⁻¹ * |s - t| ≤ (1 / 4 : ℝ) * |s - t| :=
      mul_le_mul_of_nonneg_right hΛ_inv_le_quarter (abs_nonneg _)
    linarith
  · have hhi := kobayashiDist_curve_le hc.isOpen hΛ_pos.le hv_mem hv_deriv
      hv_norm_bd hv_royden hs ht
    linarith

private lemma horizCurve_isQuasiGeodesicFor {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    {p e v' : Cn n} (hv'_norm : ‖v'‖ = 1)
    {c₀ Λ L h θ b r R R_minus : ℝ}
    {ℓ_q : Cn n →L[ℂ] ℂ} {c_q A : ℂ}
    (hsupp_q_disj : ∀ w ∈ Ω, ℓ_q w ≠ c_q) (hℓ_q_v' : ℓ_q v' ≠ 0)
    (hℓ_q_norm : ∀ ξ ζ : ℂ,
      ‖ℓ_q (planePt p e v' ξ ζ) - c_q‖ = ‖ℓ_q v'‖ * ‖ζ - (R : ℂ) - A * (ξ - (r : ℂ))‖)
    (hc₀_pos : 0 < c₀) (hb_pos : 0 < b) (hR_pos : 0 < R) (hL_pos : 0 < L)
    (hh_eq : h = Real.exp (-L)) (hθ_lt_h_half : θ < h / 2) (hθ_lt_h : θ < h)
    (hR_minus_eq : R_minus = (1 - θ) * R)
    (hΛ_ge_eight : 8 ≤ Λ) (hΛ_inv_le_quarter : Λ⁻¹ ≤ 1 / 4)
    (hlog53_lt_one : Real.log (5 / 3) < 1)
    (hA_term_lt : ∀ u ∈ Icc b r, ‖A * ((u : ℂ) - (r : ℂ))‖ < (h / 4) * R)
    (hpoly_u : ∀ u ∈ Icc b r, ∀ ξ ζ : ℂ,
      ‖ξ - (u : ℂ)‖ < c₀ * u → ‖ζ‖ < R_minus → planePt p e v' ξ ζ ∈ Ω)
    {u : ℝ} (hu : u ∈ Icc b r) :
    IsQuasiGeodesicFor (kobayashiDist Ω) Ω Λ 1 (horizCurve p e v' R u) 0 L := by
  have hv'_ne : v' ≠ 0 := by
    intro h0; rw [h0, norm_zero] at hv'_norm; norm_num at hv'_norm
  have hℓ_q_v'_norm_ne : ‖ℓ_q v'‖ ≠ 0 := norm_ne_zero_iff.mpr hℓ_q_v'
  have hΛ_ge_one : 1 ≤ Λ := by linarith
  have hΛ_pos : 0 < Λ := by linarith
  have hu_pos : 0 < u := hb_pos.trans_le hu.1
  have hζ_norm_le : ∀ s ∈ Icc 0 L,
      ‖((R * (1 - Real.exp (-s)) : ℝ) : ℂ)‖ ≤ (1 - h) * R := by
    intro s hs
    have hexp_le : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have hh_le_exp : h ≤ Real.exp (-s) := by
      rw [hh_eq]
      exact Real.exp_le_exp.mpr (by linarith [hs.2])
    rw [Complex.norm_real,
      Real.norm_of_nonneg (mul_nonneg hR_pos.le (sub_nonneg.mpr hexp_le)), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith [hh_le_exp]) hR_pos.le
  have hh_mem : ∀ s ∈ Icc 0 L, horizCurve p e v' R u s ∈ Ω := by
    intro s hs
    refine hpoly_u u hu (u : ℂ) _ (by simp [mul_pos hc₀_pos hu_pos]) ?_
    calc ‖((R * (1 - Real.exp (-s)) : ℝ) : ℂ)‖
        ≤ (1 - h) * R := hζ_norm_le s hs
      _ < R_minus := by
          rw [hR_minus_eq]
          exact mul_lt_mul_of_pos_right (by linarith [hθ_lt_h]) hR_pos
  let horiz' : ℝ → Cn n := fun s => (R * Real.exp (-s)) • v'
  have hh_deriv : ∀ s : ℝ, HasDerivAt (horizCurve p e v' R u) (horiz' s) s :=
    hasDerivAt_horizCurve p e v' R u
  let Bh : ℝ≥0 := ⟨R, hR_pos.le⟩
  have hh_norm_bd : ∀ s ∈ Icc 0 L, ‖horiz' s‖₊ ≤ Bh := by
    intro s hs
    rw [← NNReal.coe_le_coe]
    change ‖horiz' s‖ ≤ R
    dsimp [horiz']
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (mul_pos hR_pos (Real.exp_pos _)),
      hv'_norm, mul_one]
    exact mul_le_of_le_one_right hR_pos.le (Real.exp_le_one_iff.mpr (by linarith [hs.1]))
  have hh_royden : ∀ s ∈ Icc 0 L, kobayashiRoyden Ω (horizCurve p e v' R u s) (horiz' s) ≤ Λ := by
    intro s hs
    have hh_le_exp : h ≤ Real.exp (-s) := by
      rw [hh_eq]
      exact Real.exp_le_exp.mpr (by linarith [hs.2])
    have hexp_le_one : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hs.1])
    have hgap_half : Real.exp (-s) / 2 ≤ Real.exp (-s) - θ := by
      linarith [hh_le_exp, hθ_lt_h_half]
    have hgap_pos : 0 < Real.exp (-s) - θ := by
      linarith [Real.exp_pos (-s), hgap_half]
    have hrad_ge : R * (Real.exp (-s) - θ) ≤ dirRadius Ω (horizCurve p e v' R u s) v' := by
      refine le_dirRadius_of_isBounded hb hv'_ne (mul_pos hR_pos hgap_pos) fun w hw => ?_
      rw [hv'_norm, Complex.ofReal_one, div_one]
      have hshift : horizCurve p e v' R u s + w • v' =
          planePt p e v' (u : ℂ) (((R * (1 - Real.exp (-s)) : ℝ) : ℂ) + w) :=
        planePt_add_v p e v' (u : ℂ) ((R * (1 - Real.exp (-s)) : ℝ) : ℂ) w
      rw [hshift]
      refine hpoly_u u hu (u : ℂ) _ (by simp [mul_pos hc₀_pos hu_pos]) ?_
      have h1 : ‖((R * (1 - Real.exp (-s)) : ℝ) : ℂ)‖ = R * (1 - Real.exp (-s)) := by
        rw [Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg hR_pos.le (sub_nonneg.mpr hexp_le_one))]
      calc ‖((R * (1 - Real.exp (-s)) : ℝ) : ℂ) + w‖
          ≤ ‖((R * (1 - Real.exp (-s)) : ℝ) : ℂ)‖ + ‖w‖ := norm_add_le _ _
        _ < R * (1 - Real.exp (-s)) + R * (Real.exp (-s) - θ) := by linarith [h1, hw]
        _ = R_minus := by rw [hR_minus_eq]; ring
    have hspeed_pos : 0 < R * Real.exp (-s) := mul_pos hR_pos (Real.exp_pos _)
    calc kobayashiRoyden Ω (horizCurve p e v' R u s) (horiz' s)
        = |R * Real.exp (-s)| * kobayashiRoyden Ω (horizCurve p e v' R u s) v' :=
          kobayashiRoyden_real_smul hc.isOpen (hh_mem s hs) _ v'
      _ = (R * Real.exp (-s)) * kobayashiRoyden Ω (horizCurve p e v' R u s) v' := by
          rw [abs_of_pos hspeed_pos]
      _ ≤ (R * Real.exp (-s)) * dirSupportGauge Ω (horizCurve p e v' R u s) v' :=
          mul_le_mul_of_nonneg_left
            (kobayashiRoyden_le_dirSupportGauge hc.isOpen hb (hh_mem s hs) v') hspeed_pos.le
      _ = (R * Real.exp (-s)) * (1 / dirRadius Ω (horizCurve p e v' R u s) v') := by
          rw [dirSupportGauge, hv'_norm]
      _ ≤ (R * Real.exp (-s)) * (1 / (R * (Real.exp (-s) - θ))) :=
          mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (mul_pos hR_pos hgap_pos) hrad_ge) hspeed_pos.le
      _ = Real.exp (-s) / (Real.exp (-s) - θ) := by
          field_simp [hR_pos.ne', hgap_pos.ne']
      _ ≤ Real.exp (-s) / (Real.exp (-s) / 2) :=
          div_le_div_of_nonneg_left (Real.exp_pos _).le (half_pos (Real.exp_pos _)) hgap_half
      _ = 2 := by field_simp [(Real.exp_pos (-s)).ne']
      _ ≤ Λ := by linarith
  have hh_lo_ord : ∀ s ∈ Icc 0 L, ∀ t ∈ Icc 0 L, s ≤ t →
      Λ⁻¹ * (t - s) - 1 ≤
        kobayashiDist Ω (horizCurve p e v' R u s) (horizCurve p e v' R u t) := by
    intro s hs t ht hst
    have hlo := kobayashiDist_ge_quarter_abs_log hb hc hG
      hsupp_q_disj (hh_mem s hs) (hh_mem t ht)
    set ws : ℂ := ((R * (1 - Real.exp (-s)) : ℝ) : ℂ) - (R : ℂ) - A * ((u : ℂ) - (r : ℂ))
    set wt : ℂ := ((R * (1 - Real.exp (-t)) : ℝ) : ℂ) - (R : ℂ) - A * ((u : ℂ) - (r : ℂ))
    have hh_le_exps : h ≤ Real.exp (-s) := by
      rw [hh_eq]; exact Real.exp_le_exp.mpr (by linarith [hs.2])
    have hh_le_expt : h ≤ Real.exp (-t) := by
      rw [hh_eq]; exact Real.exp_le_exp.mpr (by linarith [ht.2])
    have hAt := hA_term_lt u hu
    have hws_ge : (3 / 4 : ℝ) * R * Real.exp (-s) ≤ ‖ws‖ := by
      have hrew : -((R * Real.exp (-s) : ℝ) : ℂ) = ws + A * ((u : ℂ) - (r : ℂ)) := by
        dsimp [ws]; push_cast; ring
      have htri : R * Real.exp (-s) ≤ ‖ws‖ + ‖A * ((u : ℂ) - (r : ℂ))‖ := by
        calc R * Real.exp (-s)
            = ‖-((R * Real.exp (-s) : ℝ) : ℂ)‖ := by
                rw [norm_neg, Complex.norm_real,
                  Real.norm_of_nonneg (mul_pos hR_pos (Real.exp_pos _)).le]
          _ = ‖ws + A * ((u : ℂ) - (r : ℂ))‖ := by rw [hrew]
          _ ≤ ‖ws‖ + ‖A * ((u : ℂ) - (r : ℂ))‖ := norm_add_le _ _
      have hAt_exp : ‖A * ((u : ℂ) - (r : ℂ))‖ ≤ (1 / 4 : ℝ) * (R * Real.exp (-s)) := by
        have hle : (h / 4) * R ≤ (1 / 4 : ℝ) * (R * Real.exp (-s)) := by
          rw [show (h / 4) * R = (1 / 4 : ℝ) * (R * h) by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hh_le_exps hR_pos.le) (by norm_num)
        linarith [hAt]
      have h34 : R * Real.exp (-s) - (1 / 4 : ℝ) * (R * Real.exp (-s)) =
          (3 / 4 : ℝ) * R * Real.exp (-s) := by ring
      linarith [htri, hAt_exp, h34]
    have hwt_le : ‖wt‖ ≤ (5 / 4 : ℝ) * R * Real.exp (-t) := by
      have hrew : wt = -((R * Real.exp (-t) : ℝ) : ℂ) - A * ((u : ℂ) - (r : ℂ)) := by
        dsimp [wt]; push_cast; ring
      have htri : ‖wt‖ ≤ R * Real.exp (-t) + ‖A * ((u : ℂ) - (r : ℂ))‖ := by
        calc ‖wt‖
            = ‖-((R * Real.exp (-t) : ℝ) : ℂ) - A * ((u : ℂ) - (r : ℂ))‖ := by rw [hrew]
          _ ≤ ‖-((R * Real.exp (-t) : ℝ) : ℂ)‖ + ‖A * ((u : ℂ) - (r : ℂ))‖ := norm_sub_le _ _
          _ = R * Real.exp (-t) + ‖A * ((u : ℂ) - (r : ℂ))‖ := by
              rw [norm_neg, Complex.norm_real,
                Real.norm_of_nonneg (mul_pos hR_pos (Real.exp_pos _)).le]
      have hAt_exp : ‖A * ((u : ℂ) - (r : ℂ))‖ ≤ (1 / 4 : ℝ) * (R * Real.exp (-t)) := by
        have hle : (h / 4) * R ≤ (1 / 4 : ℝ) * (R * Real.exp (-t)) := by
          rw [show (h / 4) * R = (1 / 4 : ℝ) * (R * h) by ring]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hh_le_expt hR_pos.le) (by norm_num)
        linarith [hAt]
      have h54 : R * Real.exp (-t) + (1 / 4 : ℝ) * (R * Real.exp (-t)) =
          (5 / 4 : ℝ) * R * Real.exp (-t) := by ring
      linarith [htri, hAt_exp, h54]
    have hwt_pos : 0 < ‖wt‖ := by
      have hne_c : ℓ_q (horizCurve p e v' R u t) - c_q ≠ 0 :=
        sub_ne_zero.mpr (hsupp_q_disj _ (hh_mem t ht))
      have hn_pos : 0 < ‖ℓ_q (horizCurve p e v' R u t) - c_q‖ := norm_pos_iff.mpr hne_c
      dsimp [horizCurve] at hn_pos
      rw [hℓ_q_norm] at hn_pos
      exact pos_of_mul_pos_right hn_pos (norm_nonneg _)
    have hrat_ge : (3 / 5 : ℝ) * Real.exp (t - s) ≤
        ‖ℓ_q (horizCurve p e v' R u s) - c_q‖ /
          ‖ℓ_q (horizCurve p e v' R u t) - c_q‖ := by
      dsimp [horizCurve]
      rw [hℓ_q_norm, hℓ_q_norm, mul_div_mul_left _ _ hℓ_q_v'_norm_ne]
      calc (3 / 5 : ℝ) * Real.exp (t - s)
          = ((3 / 4 : ℝ) * R * Real.exp (-s)) / ((5 / 4 : ℝ) * R * Real.exp (-t)) := by
              have hsub_eq : t - s = (-s) - (-t) := by ring
              rw [hsub_eq, Real.exp_sub]
              field_simp [hR_pos.ne', (Real.exp_pos (-t)).ne']
        _ ≤ ‖ws‖ / ((5 / 4 : ℝ) * R * Real.exp (-t)) :=
            div_le_div_of_nonneg_right hws_ge (by positivity)
        _ ≤ ‖ws‖ / ‖wt‖ :=
            div_le_div_of_nonneg_left (by positivity) hwt_pos hwt_le
    have hlog_ge : (t - s) - Real.log (5 / 3) ≤
        |Real.log (‖ℓ_q (horizCurve p e v' R u s) - c_q‖ /
          ‖ℓ_q (horizCurve p e v' R u t) - c_q‖)| := by
      calc (t - s) - Real.log (5 / 3)
          = Real.log ((3 / 5 : ℝ) * Real.exp (t - s)) := by
              have h35 : (3 / 5 : ℝ) = (5 / 3 : ℝ)⁻¹ := by norm_num
              rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp,
                h35, Real.log_inv]
              ring
        _ ≤ Real.log (‖ℓ_q (horizCurve p e v' R u s) - c_q‖ /
              ‖ℓ_q (horizCurve p e v' R u t) - c_q‖) :=
            Real.log_le_log (by positivity) hrat_ge
        _ ≤ |Real.log (‖ℓ_q (horizCurve p e v' R u s) - c_q‖ /
              ‖ℓ_q (horizCurve p e v' R u t) - c_q‖)| := le_abs_self _
    have h1 : Λ⁻¹ * (t - s) ≤ (1 / 4 : ℝ) * (t - s) :=
      mul_le_mul_of_nonneg_right hΛ_inv_le_quarter (sub_nonneg.mpr hst)
    linarith [hlo, hlog_ge, h1, hlog53_lt_one]
  refine ⟨hL_pos.le, hΛ_ge_one, zero_le_one, hh_mem, fun s hs t ht => ⟨?_, ?_⟩⟩
  · rcases le_total s t with hst | hts
    · rw [abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hh_lo_ord s hs t ht hst
    · rw [abs_of_nonneg (sub_nonneg.mpr hts),
        hG.isMetricOn.symm (hh_mem s hs) (hh_mem t ht)]
      exact hh_lo_ord t ht s hs hts
  · have hhi := kobayashiDist_curve_le hc.isOpen hΛ_pos.le hh_mem hh_deriv
      hh_norm_bd hh_royden hs ht
    linarith

private lemma quad_midpoint_contradiction {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    {Λ D₀ L h θ b r R R_minus T : ℝ}
    (hthin : ∀ (γ₁ γ₂ γ₃ γ₄ : ℝ → Cn n) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ),
      IsQuasiGeodesicQuadFor (kobayashiDist Ω) Ω Λ 1 γ₁ γ₂ γ₃ γ₄ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ →
      ∀ t ∈ Icc a₁ b₁,
        (∃ s ∈ Icc a₂ b₂, kobayashiDist Ω (γ₁ t) (γ₂ s) ≤ D₀) ∨
        (∃ s ∈ Icc a₃ b₃, kobayashiDist Ω (γ₁ t) (γ₃ s) ≤ D₀) ∨
        (∃ s ∈ Icc a₄ b₄, kobayashiDist Ω (γ₁ t) (γ₄ s) ≤ D₀))
    {p e v' : Cn n} {ℓ ℓ_q : Cn n →L[ℂ] ℂ} {c_q A : ℂ}
    (hℓe_ne : ℓ e ≠ 0) (hsupp_p : ∀ w ∈ Ω, ℓ w ≠ ℓ p)
    (hℓp_norm : ∀ ξ ζ : ℂ, ‖ℓ (planePt p e v' ξ ζ) - ℓ p‖ = ‖ℓ e‖ * ‖ξ‖)
    (hsupp_q_disj : ∀ w ∈ Ω, ℓ_q w ≠ c_q) (hℓ_q_v' : ℓ_q v' ≠ 0)
    (hℓ_q_norm : ∀ ξ ζ : ℂ,
      ‖ℓ_q (planePt p e v' ξ ζ) - c_q‖ = ‖ℓ_q v'‖ * ‖ζ - (R : ℂ) - A * (ξ - (r : ℂ))‖)
    (hb_pos : 0 < b) (hr_pos : 0 < r) (hb_lt_r : b < r) (hR_pos : 0 < R)
    (hh_pos : 0 < h) (hh_lt_20 : h < 1 / 20) (hθ_lt_h : θ < h)
    (hh_eq : h = Real.exp (-L)) (hR_minus_pos : 0 < R_minus)
    (hR_minus_eq : R_minus = (1 - θ) * R)
    (hT_pos : 0 < T) (hT_eq : T = 2 * L - Real.log 2) (hexp_negT : r * Real.exp (-T) = b)
    (hD₀_lt_mid_horiz : D₀ < (1 / 4 : ℝ) * (L - (1 / 2 : ℝ) * Real.log 2))
    (hD₀_lt_mid_vert : D₀ < (L - 1) / 4)
    (hexp_L_sub_one_le : Real.exp (L - 1) ≤ (1 - h / 4) / ((5 / 4 : ℝ) * h))
    (hA_term_lt : ∀ u ∈ Icc b r, ‖A * ((u : ℂ) - (r : ℂ))‖ < (h / 4) * R)
    (hvert_qg : ∀ ζ : ℂ, ‖ζ‖ < R_minus →
      IsQuasiGeodesicFor (kobayashiDist Ω) Ω Λ 1 (vertCurve p e v' r ζ) 0 T)
    (hhoriz_qg : ∀ u ∈ Icc b r,
      IsQuasiGeodesicFor (kobayashiDist Ω) Ω Λ 1 (horizCurve p e v' R u) 0 L) :
    False := by
  have hℓe_norm_ne : ‖ℓ e‖ ≠ 0 := norm_ne_zero_iff.mpr hℓe_ne
  have hℓ_q_v'_norm_ne : ‖ℓ_q v'‖ ≠ 0 := norm_ne_zero_iff.mpr hℓ_q_v'
  let ζ_top : ℂ := (((1 - h) * R : ℝ) : ℂ)
  have hζ_top_lt : ‖ζ_top‖ < R_minus := by
    have h1h_nonneg : 0 ≤ (1 - h) * R :=
      mul_nonneg (by linarith [hh_lt_20]) hR_pos.le
    dsimp [ζ_top]
    rw [Complex.norm_real, Real.norm_of_nonneg h1h_nonneg, hR_minus_eq]
    exact mul_lt_mul_of_pos_right (by linarith [hθ_lt_h]) hR_pos
  let γ₁ : ℝ → Cn n := vertCurve p e v' r 0
  let γ₂ : ℝ → Cn n := horizCurve p e v' R b
  let γ₃ : ℝ → Cn n := fun s => vertCurve p e v' r ζ_top (0 + T - s)
  let γ₄ : ℝ → Cn n := fun s => horizCurve p e v' R r (0 + L - s)
  have hqg₁ : IsQuasiGeodesicFor (kobayashiDist Ω) Ω Λ 1 γ₁ 0 T :=
    hvert_qg 0 (by simpa using hR_minus_pos)
  have hqg₂ : IsQuasiGeodesicFor (kobayashiDist Ω) Ω Λ 1 γ₂ 0 L :=
    hhoriz_qg b ⟨le_rfl, hb_lt_r.le⟩
  have hqg₃ : IsQuasiGeodesicFor (kobayashiDist Ω) Ω Λ 1 γ₃ 0 T :=
    (hvert_qg ζ_top hζ_top_lt).reverse
  have hqg₄ : IsQuasiGeodesicFor (kobayashiDist Ω) Ω Λ 1 γ₄ 0 L :=
    (hhoriz_qg r ⟨hb_lt_r.le, le_rfl⟩).reverse
  have hend₁₂ : γ₁ T = γ₂ 0 := by
    dsimp [γ₁, γ₂, vertCurve, horizCurve]
    rw [hexp_negT]
    simp
  have hend₂₃ : γ₂ L = γ₃ 0 := by
    dsimp [γ₂, γ₃, vertCurve, horizCurve, ζ_top]
    rw [zero_add, sub_zero, hexp_negT, ← hh_eq]
    apply congrArg (planePt p e v' (b : ℂ))
    apply congrArg Complex.ofReal
    ring
  have hend₃₄ : γ₃ T = γ₄ 0 := by
    dsimp [γ₃, γ₄, vertCurve, horizCurve, ζ_top]
    rw [zero_add, sub_self, neg_zero, Real.exp_zero, mul_one, zero_add, sub_zero, ← hh_eq]
    apply congrArg (planePt p e v' (r : ℂ))
    apply congrArg Complex.ofReal
    ring
  have hend₄₁ : γ₄ L = γ₁ 0 := by
    dsimp [γ₄, γ₁, vertCurve, horizCurve]
    simp
  have hquad : IsQuasiGeodesicQuadFor (kobayashiDist Ω) Ω Λ 1
      γ₁ γ₂ γ₃ γ₄ 0 T 0 L 0 T 0 L :=
    ⟨hqg₁, hqg₂, hqg₃, hqg₄, hend₁₂, hend₂₃, hend₃₄, hend₄₁⟩

  let s_mid : ℝ := T / 2
  have hs_mid_pos : 0 < s_mid := half_pos hT_pos
  have hs_mid_mem : s_mid ∈ Icc 0 T := ⟨hs_mid_pos.le, by dsimp [s_mid]; linarith [hT_pos]⟩
  have hs_mid_eq : s_mid = L - (1 / 2 : ℝ) * Real.log 2 := by
    dsimp [s_mid]
    linarith [hT_eq]
  have hz_mid_mem : γ₁ s_mid ∈ Ω := hqg₁.2.2.2.1 s_mid hs_mid_mem
  have hmid_gt_D₀_2 : ∀ s ∈ Icc 0 L, D₀ < kobayashiDist Ω (γ₁ s_mid) (γ₂ s) := by
    intro s hs
    have hlo := kobayashiDist_ge_quarter_abs_log hb hc hG
      hsupp_p hz_mid_mem (hqg₂.2.2.2.1 s hs)
    have hrat : ‖ℓ (γ₁ s_mid) - ℓ p‖ / ‖ℓ (γ₂ s) - ℓ p‖ = Real.exp s_mid := by
      dsimp [γ₁, γ₂, vertCurve, horizCurve]
      rw [hℓp_norm, hℓp_norm, mul_div_mul_left _ _ hℓe_norm_ne,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos hr_pos (Real.exp_pos _)).le,
        Real.norm_of_nonneg hb_pos.le]
      conv_lhs => rw [← hexp_negT]
      rw [mul_div_mul_left _ _ hr_pos.ne', ← Real.exp_sub]
      congr 1
      dsimp [s_mid]
      ring
    rw [hrat, Real.log_exp, abs_of_pos hs_mid_pos] at hlo
    linarith [hlo, hs_mid_eq, hD₀_lt_mid_horiz]
  have hmid_gt_D₀_4 : ∀ s ∈ Icc 0 L, D₀ < kobayashiDist Ω (γ₁ s_mid) (γ₄ s) := by
    intro s hs
    have hlo := kobayashiDist_ge_quarter_abs_log hb hc hG
      hsupp_p hz_mid_mem (hqg₄.2.2.2.1 s hs)
    have hrat : ‖ℓ (γ₁ s_mid) - ℓ p‖ / ‖ℓ (γ₄ s) - ℓ p‖ = Real.exp (-s_mid) := by
      dsimp [γ₁, γ₄, vertCurve, horizCurve]
      rw [hℓp_norm, hℓp_norm, mul_div_mul_left _ _ hℓe_norm_ne,
        Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (mul_pos hr_pos (Real.exp_pos _)).le,
        Real.norm_of_nonneg hr_pos.le, mul_div_cancel_left₀ _ hr_pos.ne']
    rw [hrat, Real.log_exp, abs_neg, abs_of_pos hs_mid_pos] at hlo
    linarith [hlo, hs_mid_eq, hD₀_lt_mid_horiz]
  have hmid_gt_D₀_3 : ∀ s ∈ Icc 0 T, D₀ < kobayashiDist Ω (γ₁ s_mid) (γ₃ s) := by
    intro s hs
    have hγ₃_mem : γ₃ s ∈ Ω := hqg₃.2.2.2.1 s hs
    have hlo := kobayashiDist_ge_quarter_abs_log hb hc hG
      hsupp_q_disj hz_mid_mem hγ₃_mem
    let u_mid : ℝ := r * Real.exp (-s_mid)
    let u_opp : ℝ := r * Real.exp (-(0 + T - s))
    have hγ₁_mid : γ₁ s_mid = planePt p e v' (u_mid : ℂ) 0 := rfl
    have hγ₃_eq : γ₃ s = planePt p e v' (u_opp : ℂ) ζ_top := rfl
    have hu_mid_mem : u_mid ∈ Icc b r := vertCurve_u_mem hr_pos hexp_negT hs_mid_mem
    have hu_opp_mem : u_opp ∈ Icc b r :=
      vertCurve_u_mem hr_pos hexp_negT ⟨by linarith [hs.2], by linarith [hs.1]⟩
    let w_mid : ℂ := (0 : ℂ) - (R : ℂ) - A * ((u_mid : ℂ) - (r : ℂ))
    let w_opp : ℂ := ζ_top - (R : ℂ) - A * ((u_opp : ℂ) - (r : ℂ))
    have hAmid := hA_term_lt u_mid hu_mid_mem
    have hAopp := hA_term_lt u_opp hu_opp_mem
    have hw_mid_ge : R * (1 - h / 4) ≤ ‖w_mid‖ := by
      have hrew : -(R : ℂ) = w_mid + A * ((u_mid : ℂ) - (r : ℂ)) := by
        dsimp [w_mid]; ring
      have htri : R ≤ ‖w_mid‖ + ‖A * ((u_mid : ℂ) - (r : ℂ))‖ := by
        calc R = ‖-(R : ℂ)‖ := by
                rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
          _ = ‖w_mid + A * ((u_mid : ℂ) - (r : ℂ))‖ := by rw [hrew]
          _ ≤ ‖w_mid‖ + ‖A * ((u_mid : ℂ) - (r : ℂ))‖ := norm_add_le _ _
      have hlin_R : R - (h / 4) * R = R * (1 - h / 4) := by ring
      linarith [htri, hAmid, hlin_R]
    have hw_opp_le : ‖w_opp‖ ≤ R * ((5 / 4 : ℝ) * h) := by
      have hrew : w_opp = -((h * R : ℝ) : ℂ) - A * ((u_opp : ℂ) - (r : ℂ)) := by
        dsimp [w_opp, ζ_top]
        push_cast
        ring
      have htri : ‖w_opp‖ ≤ h * R + ‖A * ((u_opp : ℂ) - (r : ℂ))‖ := by
        calc ‖w_opp‖
            = ‖-((h * R : ℝ) : ℂ) - A * ((u_opp : ℂ) - (r : ℂ))‖ := by rw [hrew]
          _ ≤ ‖-((h * R : ℝ) : ℂ)‖ + ‖A * ((u_opp : ℂ) - (r : ℂ))‖ := norm_sub_le _ _
          _ = h * R + ‖A * ((u_opp : ℂ) - (r : ℂ))‖ := by
              rw [norm_neg, Complex.norm_real,
                Real.norm_of_nonneg (mul_pos hh_pos hR_pos).le]
      have hlin_R : h * R + (h / 4) * R = R * ((5 / 4 : ℝ) * h) := by ring
      linarith [htri, hAopp, hlin_R]
    have hw_opp_pos : 0 < ‖w_opp‖ := by
      have hne_c : ℓ_q (γ₃ s) - c_q ≠ 0 := sub_ne_zero.mpr (hsupp_q_disj _ hγ₃_mem)
      have hn_pos : 0 < ‖ℓ_q (γ₃ s) - c_q‖ := norm_pos_iff.mpr hne_c
      rw [hγ₃_eq, hℓ_q_norm] at hn_pos
      exact pos_of_mul_pos_right hn_pos (norm_nonneg _)
    have hrat_ge : Real.exp (L - 1) ≤ ‖ℓ_q (γ₁ s_mid) - c_q‖ / ‖ℓ_q (γ₃ s) - c_q‖ := by
      rw [hγ₁_mid, hγ₃_eq, hℓ_q_norm, hℓ_q_norm, mul_div_mul_left _ _ hℓ_q_v'_norm_ne]
      calc Real.exp (L - 1)
          ≤ (1 - h / 4) / ((5 / 4 : ℝ) * h) := hexp_L_sub_one_le
        _ = (R * (1 - h / 4)) / (R * ((5 / 4 : ℝ) * h)) := by
            rw [mul_div_mul_left _ _ hR_pos.ne']
        _ ≤ ‖w_mid‖ / (R * ((5 / 4 : ℝ) * h)) :=
            div_le_div_of_nonneg_right hw_mid_ge (by positivity)
        _ ≤ ‖w_mid‖ / ‖w_opp‖ :=
            div_le_div_of_nonneg_left (norm_nonneg _) hw_opp_pos hw_opp_le
    have hlog_ge : L - 1 ≤ |Real.log (‖ℓ_q (γ₁ s_mid) - c_q‖ / ‖ℓ_q (γ₃ s) - c_q‖)| := by
      calc L - 1 = Real.log (Real.exp (L - 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (‖ℓ_q (γ₁ s_mid) - c_q‖ / ‖ℓ_q (γ₃ s) - c_q‖) :=
            Real.log_le_log (Real.exp_pos _) hrat_ge
        _ ≤ |Real.log (‖ℓ_q (γ₁ s_mid) - c_q‖ / ‖ℓ_q (γ₃ s) - c_q‖)| := le_abs_self _
    linarith [hlo, hlog_ge, hD₀_lt_mid_vert]

  rcases hthin γ₁ γ₂ γ₃ γ₄ 0 T 0 L 0 T 0 L hquad s_mid hs_mid_mem with
      ⟨s, hs, hle⟩ | ⟨s, hs, hle⟩ | ⟨s, hs, hle⟩
  · exact (hmid_gt_D₀_2 s hs).not_ge hle
  · exact (hmid_gt_D₀_3 s hs).not_ge hle
  · exact (hmid_gt_D₀_4 s hs).not_ge hle

/-! ### Main Theorem -/

/-- `[prop:one-step]` **Proposition 5.6** (One-step contraction). Let `Ω ⋐ ℂⁿ` be a bounded
`ℂ`-convex domain with Lipschitz boundary (`HasLipschitzBoundary Ω`) such that `(Ω, k_Ω)` is Gromov
hyperbolic (`IsGromovHyperbolicFor (kobayashiDist Ω) Ω`), and fix chart parameters `r_chart > 0`
and `K : ℝ≥0`. There exist constants `θ ∈ (0, 1)` satisfying `Real.sqrt θ < 1 - θ` (as in paper
(5.10)) and `r₀ > 0`, both depending only on `Ω` and `(r_chart, K)` (chosen before `(p, e, ℓ, v)`
and `r`), such that for every admissible frame `(p, e, ℓ, v)` with chart parameters `(r_chart, K)`
(`IsAdmissibleFrame Ω r_chart K p e ℓ v`) and every `0 < r ≤ r₀`,
`dirRadius Ω (p + (θ * r) • e) v ≤ (1 - θ) * dirRadius Ω (p + r • e) v`. -/
theorem prop_5_6 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart) :
    ∃ θ r₀ : ℝ, 0 < θ ∧ θ < 1 ∧ Real.sqrt θ < 1 - θ ∧ 0 < r₀ ∧
      ∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        ∀ r : ℝ, 0 < r → r ≤ r₀ →
          dirRadius Ω (p + ((θ * r : ℝ) : ℂ) • e) v ≤
            (1 - θ) * dirRadius Ω (p + (r : ℂ) • e) v := by
  by_cases hn : 2 ≤ n
  · -- Step 1: Uniform constants `c₀`, `Λ`, `D₀`, `L`, `h`, `θ` independent of frame and `r`.
    let K' : ℝ := max (K : ℝ) 1
    have hK'_ge_one : 1 ≤ K' := le_max_right _ _
    have hK_le_K' : (K : ℝ) ≤ K' := le_max_left _ _
    let c₀ : ℝ := 1 / (4 * (1 + K'))
    have hc₀_denom_pos : 0 < 4 * (1 + K') := by linarith
    have hc₀_pos : 0 < c₀ := div_pos one_pos hc₀_denom_pos
    have hc₀_mul : c₀ * (4 * (1 + K')) = 1 := one_div_mul_cancel hc₀_denom_pos.ne'
    have hc₀_le_eighth : c₀ ≤ 1 / 8 := by
      dsimp [c₀]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have hc₀_inv_ge_eight : 8 ≤ c₀⁻¹ := by
      dsimp [c₀]
      rw [one_div, inv_inv]
      linarith
    have hc₀_budget : 1 / 2 + K' * c₀ < 1 - c₀ := by nlinarith
    let Λ : ℝ := max 8 c₀⁻¹
    have hΛ_ge_eight : 8 ≤ Λ := le_max_left _ _
    have hΛ_ge_c₀_inv : c₀⁻¹ ≤ Λ := le_max_right _ _
    have hΛ_ge_one : 1 ≤ Λ := by linarith
    have hΛ_pos : 0 < Λ := by linarith
    have hΛ_inv_le_quarter : Λ⁻¹ ≤ 1 / 4 := by
      have h4 : (4 : ℝ) ≤ Λ := by linarith
      simpa [one_div] using inv_anti₀ (by norm_num : (0 : ℝ) < 4) h4
    obtain ⟨D₀, hD₀_nonneg, hthin⟩ :=
      Cited.wangZimmer_quadrilaterals Ω (kobayashiDist Ω) hG Λ 1 hΛ_ge_one zero_le_one
    have hexp1_gt_two : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlog2_lt_one : Real.log 2 < 1 := by
      calc Real.log 2 < Real.log (Real.exp 1) := Real.log_lt_log (by norm_num) hexp1_gt_two
        _ = 1 := Real.log_exp 1
    have hlog53_lt_one : Real.log (5 / 3) < 1 :=
      (Real.log_lt_log (by norm_num) (by norm_num : (5 / 3 : ℝ) < 2)).trans hlog2_lt_one
    have hexp_neg1_lt : Real.exp (-1) < 1 / 2 := by
      rw [Real.exp_neg]
      have := (inv_lt_inv₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 2)).mpr hexp1_gt_two
      linarith
    let L : ℝ := max (Real.log 25) (max (Real.log (5 / c₀)) (4 * D₀ + 6))
    have hL_ge_log25 : Real.log 25 ≤ L := le_max_left _ _
    have hL_ge_log5c₀ : Real.log (5 / c₀) ≤ L :=
      (le_max_left _ _).trans (le_max_right _ _)
    have hL_ge_D₀ : 4 * D₀ + 6 ≤ L :=
      (le_max_right _ _).trans (le_max_right _ _)
    have hL_pos : 0 < L := by linarith
    let h : ℝ := Real.exp (-L)
    let θ : ℝ := Real.exp (-2 * L)
    have hh_pos : 0 < h := Real.exp_pos _
    have hθ_pos : 0 < θ := Real.exp_pos _
    have hθ_eq_sq : θ = h ^ 2 := by
      dsimp [θ, h]
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    have hexpL_mul_h : Real.exp L * h = 1 := by
      dsimp [h]
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hh_lt_20 : h < 1 / 20 := by
      have h25 : (25 : ℝ) ≤ Real.exp L := by
        calc (25 : ℝ) = Real.exp (Real.log 25) := (Real.exp_log (by norm_num)).symm
          _ ≤ Real.exp L := Real.exp_le_exp.mpr hL_ge_log25
      have h25h : 25 * h ≤ 1 := by
        calc 25 * h ≤ Real.exp L * h := mul_le_mul_of_nonneg_right h25 hh_pos.le
          _ = 1 := hexpL_mul_h
      linarith
    have hθ_lt_h_half : θ < h / 2 := by
      rw [hθ_eq_sq, sq]
      calc h * h < (1 / 20 : ℝ) * h := mul_lt_mul_of_pos_right hh_lt_20 hh_pos
        _ < h / 2 := by linarith
    have hθ_lt_h : θ < h := by linarith
    have hθ_lt_one : θ < 1 := by linarith [hθ_lt_h, hh_lt_20]
    have hsqrt_θ : Real.sqrt θ = h := by
      rw [hθ_eq_sq, Real.sqrt_sq hh_pos.le]
    have hsqrt_θ_lt : Real.sqrt θ < 1 - θ := by
      rw [hsqrt_θ]
      linarith [hθ_lt_h, hh_lt_20]
    have hc₀_inv_h_lt : c₀⁻¹ * h < 1 / 4 := by
      have h5c₀_pos : 0 < 5 / c₀ := div_pos (by norm_num) hc₀_pos
      have h5c₀ : 5 / c₀ ≤ Real.exp L := by
        calc 5 / c₀ = Real.exp (Real.log (5 / c₀)) := (Real.exp_log h5c₀_pos).symm
          _ ≤ Real.exp L := Real.exp_le_exp.mpr hL_ge_log5c₀
      have hprod : (5 / c₀) * h ≤ 1 := by
        calc (5 / c₀) * h ≤ Real.exp L * h := mul_le_mul_of_nonneg_right h5c₀ hh_pos.le
          _ = 1 := hexpL_mul_h
      have hdiv : (5 / c₀) * h = 5 * (c₀⁻¹ * h) := by ring
      linarith
    have hc₀_inv_θ_lt : c₀⁻¹ * θ < h / 4 := by
      rw [hθ_eq_sq, sq, ← mul_assoc]
      calc (c₀⁻¹ * h) * h < (1 / 4 : ℝ) * h := mul_lt_mul_of_pos_right hc₀_inv_h_lt hh_pos
        _ = h / 4 := by ring
    have hD₀_lt_mid_horiz : D₀ < (1 / 4 : ℝ) * (L - (1 / 2 : ℝ) * Real.log 2) := by
      linarith
    have hD₀_lt_mid_vert : D₀ < (L - 1) / 4 := by
      linarith
    have hexp_L_sub_one_le : Real.exp (L - 1) ≤ (1 - h / 4) / ((5 / 4 : ℝ) * h) := by
      have hexp_eq : Real.exp (L - 1) * h = Real.exp (-1) := by
        have hsplit : L - 1 = L + (-1) := by ring
        rw [hsplit, Real.exp_add, mul_right_comm, hexpL_mul_h, one_mul]
      have hden_pos : 0 < (5 / 4 : ℝ) * h := by positivity
      rw [le_div_iff₀ hden_pos]
      have hmul : Real.exp (L - 1) * ((5 / 4 : ℝ) * h) = (5 / 4 : ℝ) * Real.exp (-1) := by
        calc Real.exp (L - 1) * ((5 / 4 : ℝ) * h)
            = (5 / 4 : ℝ) * (Real.exp (L - 1) * h) := by ring
          _ = (5 / 4 : ℝ) * Real.exp (-1) := by rw [hexp_eq]
      rw [hmul]
      linarith

    -- Step 2: Uniform depth threshold `r₀ > 0` from Lemmas 5.2 and 5.3.
    obtain ⟨ρ₁, ρ₂, hρ₁_pos, hρ₂_pos, hchart2⟩ := lem_5_2 Ω hb hc hL r_chart K hr_chart
    obtain ⟨η, hη_pos, hshrink⟩ :=
      lem_5_3_1 Ω hb hc hL hG r_chart K hr_chart (ρ₂ / 2) (half_pos hρ₂_pos)
    let r₀ : ℝ := min (r_chart / 4) (min (ρ₁ / 4) (η / 2))
    have hr₀_pos : 0 < r₀ :=
      lt_min (by positivity) (lt_min (by positivity) (by positivity))
    have hr₀_le_chart4 : r₀ ≤ r_chart / 4 := min_le_left _ _
    have hr₀_le_ρ₁4 : r₀ ≤ ρ₁ / 4 := (min_le_right _ _).trans (min_le_left _ _)
    have hr₀_lt_η : r₀ < η :=
      ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hη_pos)

    refine ⟨θ, r₀, hθ_pos, hθ_lt_one, hsqrt_θ_lt, hr₀_pos, ?_⟩
    intro p e ℓ v hframe r hr_pos hr_le
    by_contra! hcontra

    -- Step 3: Rotate `v` by a unit complex scalar so `q = emb r R ∈ frontier Ω`.
    let a : ℝ := θ * r
    let b : ℝ := 2 * a
    have ha_pos : 0 < a := mul_pos hθ_pos hr_pos
    have hb_pos : 0 < b := mul_pos two_pos ha_pos
    have h2θ_lt_one : 2 * θ < 1 := by linarith [hθ_lt_h, hh_lt_20]
    have hb_lt_r : b < r := by
      calc b = (2 * θ) * r := by dsimp [b, a]; ring
        _ < 1 * r := mul_lt_mul_of_pos_right h2θ_lt_one hr_pos
        _ = r := one_mul r
    set z_r : Cn n := p + (r : ℂ) • e
    set z_a : Cn n := p + (a : ℂ) • e
    have hr_lt_chart : |r| < r_chart := by
      rw [abs_of_pos hr_pos]
      linarith [hr_le, hr₀_le_chart4, hr_chart]
    have ha_lt_chart : |a| < r_chart := by
      rw [abs_of_pos ha_pos]
      have ha_lt_r : a < r := by linarith [ha_pos, hb_lt_r]
      linarith [hr_le, hr₀_le_chart4, hr_chart]
    have hz_r_mem : z_r ∈ Ω := (hframe.line_mem_iff hr_lt_chart).mpr hr_pos
    set R : ℝ := dirRadius Ω z_r v
    have hv_ne : v ≠ 0 := by
      intro hv0
      have := hframe.norm_v
      simp [hv0] at this
    have hR_pos : 0 < R := dirRadius_pos hc.isOpen hb hz_r_mem hv_ne
    have hR_lt_ρ₂ : R < ρ₂ :=
      (hshrink p e ℓ v hframe r hr_pos (hr_le.trans_lt hr₀_lt_η)).trans (half_lt_self hρ₂_pos)
    obtain ⟨ζ₀, hζ₀_norm, hq_raw⟩ :=
      exists_frontier_on_unit_dirRadius_sphere (by omega) hb hc.isOpen hz_r_mem hframe.norm_v
    let ω : ℂ := ζ₀ / (R : ℂ)
    have hR_c_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR_pos.ne'
    have hω_norm : ‖ω‖ = 1 := by
      dsimp [ω]
      rw [norm_div, hζ₀_norm, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
        div_self hR_pos.ne']
    have hω_ne : ω ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hω_norm
      norm_num at hω_norm
    let v' : Cn n := ω • v
    have hv'_norm : ‖v'‖ = 1 := by
      dsimp [v']
      rw [norm_smul, hω_norm, hframe.norm_v, mul_one]
    have hv'_ne : v' ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hv'_norm
      norm_num at hv'_norm
    have hv'_ell : ℓ v' = 0 := by
      dsimp [v']
      rw [map_smul, hframe.apply_v, smul_zero]
    have hframe' : IsAdmissibleFrame Ω r_chart K p e ℓ v' :=
      ⟨hframe.1, hframe.2.1, hframe.2.2.1, hv'_norm, hv'_ell⟩
    have hq : p + (r : ℂ) • e + (R : ℂ) • v' ∈ frontier Ω := by
      have hsmul : (R : ℂ) • v' = ζ₀ • v := by
        rw [show v' = ω • v from rfl, smul_smul, show ω = ζ₀ / (R : ℂ) from rfl,
          mul_div_cancel₀ _ hR_c_ne]
      rw [hsmul]
      exact hq_raw
    let R_minus : ℝ := (1 - θ) * R
    have hR_minus_pos : 0 < R_minus := mul_pos (sub_pos.mpr hθ_lt_one) hR_pos
    have hR_minus_le_R : R_minus ≤ R :=
      mul_le_of_le_one_left hR_pos.le (by linarith [hθ_pos])
    have hR_minus_lt_za : R_minus < dirRadius Ω z_a v' := by
      dsimp [v', R_minus, R, z_a, a]
      rw [dirRadius_smul _ hω_ne]
      exact hcontra

    -- Step 4: Polydisc family `planePt p e v' (D(u, c₀ * u) × D(0, R_minus)) ⊆ Ω` for `u ∈ [b, r]`.
    obtain ⟨F, _, _, hF_lip, hF_mem⟩ := hchart2 p e ℓ v' hframe'
    have hF_lt_a : ∀ ζ : ℂ, ‖ζ‖ < R_minus → F 0 ζ < a := by
      intro ζ hζ
      have hmem_za : z_a + ζ • v' ∈ Ω := by
        have hm := mem_of_lt_dirRadius (hζ.trans hR_minus_lt_za)
        rwa [hv'_norm, Complex.ofReal_one, div_one] at hm
      have ha_ρ₁ : ‖(a : ℂ)‖ < ρ₁ := by
        rw [Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
        have ha_lt_r : a < r := by linarith [ha_pos, hb_lt_r]
        linarith [hr_le, hr₀_le_ρ₁4, hρ₁_pos]
      have hζ_ρ₂ : ‖ζ‖ < ρ₂ := hζ.trans (hR_minus_le_R.trans_lt hR_lt_ρ₂)
      have hiff := hF_mem (a : ℂ) ζ ha_ρ₁ hζ_ρ₂
      simp only [Complex.ofReal_im, Complex.ofReal_re] at hiff
      exact hiff.mp hmem_za
    have hpoly_u : ∀ u ∈ Icc b r, ∀ ξ ζ : ℂ,
        ‖ξ - (u : ℂ)‖ < c₀ * u → ‖ζ‖ < R_minus → planePt p e v' ξ ζ ∈ Ω := by
      intro u hu ξ ζ hξ hζ
      have hu_pos : 0 < u := hb_pos.trans_le hu.1
      have hξ_ρ₁ : ‖ξ‖ < ρ₁ := by
        have hu_norm : ‖(u : ℂ)‖ = u := by
          rw [Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
        have hcu : c₀ * u ≤ (1 / 8 : ℝ) * r :=
          mul_le_mul hc₀_le_eighth hu.2 hu_pos.le (by norm_num)
        calc ‖ξ‖ = ‖(ξ - (u : ℂ)) + (u : ℂ)‖ := by ring_nf
          _ ≤ ‖ξ - (u : ℂ)‖ + ‖(u : ℂ)‖ := norm_add_le _ _
          _ < c₀ * u + u := by linarith [hu_norm]
          _ ≤ (1 / 8) * r + r := by linarith [hu.2, hcu]
          _ < ρ₁ := by linarith [hr₀_le_ρ₁4, hr_le, hρ₁_pos]
      have hζ_ρ₂ : ‖ζ‖ < ρ₂ := hζ.trans (hR_minus_le_R.trans_lt hR_lt_ρ₂)
      unfold planePt
      refine (hF_mem ξ ζ hξ_ρ₁ hζ_ρ₂).mpr ?_
      have him_lt : |ξ.im| < c₀ * u := by
        have him_eq : ξ.im = (ξ - (u : ℂ)).im := by simp
        rw [him_eq]
        exact (Complex.abs_im_le_norm _).trans_lt hξ
      have hre_gt : (1 - c₀) * u < ξ.re := by
        have hre_abs : |ξ.re - u| < c₀ * u := by
          have hre_eq : ξ.re - u = (ξ - (u : ℂ)).re := by simp
          rw [hre_eq]
          exact (Complex.abs_re_le_norm _).trans_lt hξ
        have hneg : -(ξ.re - u) ≤ |ξ.re - u| := neg_le_abs _
        have h1 : (1 - c₀) * u = u - c₀ * u := by ring
        linarith
      have hFlip0 := hF_lip ξ.im 0 ζ
      rw [sub_zero] at hFlip0
      have hF_step : F ξ.im ζ ≤ F 0 ζ + K' * |ξ.im| := by
        have h1 : F ξ.im ζ - F 0 ζ ≤ |F ξ.im ζ - F 0 ζ| := le_abs_self _
        have h2 : (K : ℝ) * |ξ.im| ≤ K' * |ξ.im| :=
          mul_le_mul_of_nonneg_right hK_le_K' (abs_nonneg _)
        linarith
      have hFa : F 0 ζ < a := hF_lt_a ζ hζ
      have ha_half : a ≤ (1 / 2 : ℝ) * u := by
        have : 2 * a ≤ u := hu.1
        linarith
      calc F ξ.im ζ
          ≤ F 0 ζ + K' * |ξ.im| := hF_step
        _ < a + K' * (c₀ * u) := by
            have hK'_nonneg : 0 ≤ K' := by linarith [hK'_ge_one]
            have : K' * |ξ.im| ≤ K' * (c₀ * u) :=
              mul_le_mul_of_nonneg_left him_lt.le hK'_nonneg
            linarith
        _ ≤ (1 / 2 + K' * c₀) * u := by
            have hlin_u : (1 / 2 + K' * c₀) * u = (1 / 2 : ℝ) * u + K' * (c₀ * u) := by ring
            linarith [ha_half, hlin_u]
        _ < (1 - c₀) * u := mul_lt_mul_of_pos_right hc₀_budget hu_pos
        _ < ξ.re := hre_gt

    -- Step 5: Complex support at `q` and Lemma 5.5 slope bound `‖A‖ * r ≤ c₀⁻¹ * θ * R`.
    have hℓe_ne : ℓ e ≠ 0 := hframe'.ell_e_ne_zero
    have he_norm : ‖e‖ = 1 := hframe'.lipschitzBoundaryChart.norm_e
    have hlin : ∀ α β : ℂ, α • e + β • v' = 0 → α = 0 ∧ β = 0 := by
      intro α β hαβ
      have h1 : ℓ (α • e + β • v') = 0 := by rw [hαβ, map_zero]
      simp only [map_add, map_smul, hv'_ell, smul_eq_mul, mul_zero, add_zero] at h1
      have hα : α = 0 := (mul_eq_zero.mp h1).resolve_right hℓe_ne
      subst hα
      simp only [zero_smul, zero_add, smul_eq_zero] at hαβ
      exact ⟨rfl, hαβ.resolve_right hv'_ne⟩
    obtain ⟨ℓ_q, c_q, hsupp_q, hqc⟩ := Cited.cconvex_hasComplexSupports Ω hb hc _ hq
    have hpoly_r : ∀ ξ ζ : ℂ, ‖ξ - (r : ℂ)‖ < c₀ * r → ‖ζ‖ < R_minus →
        p + ξ • e + ζ • v' ∈ Ω :=
      hpoly_u r ⟨hb_lt_r.le, le_rfl⟩
    obtain ⟨hℓ_q_v', A, hA_ineq, hA_eq⟩ :=
      lem_5_5 Ω hc.1 p e v' hlin (r : ℂ) (c₀ * r) R_minus R
        (mul_pos hc₀_pos hr_pos) hR_minus_pos hR_minus_le_R
        hpoly_r hq ℓ_q c_q hsupp_q hqc
    have hAr_le : ‖A‖ * r ≤ c₀⁻¹ * θ * R := by
      have h1 : ‖A‖ * (c₀ * r) ≤ θ * R := by
        have hsub : R - R_minus = θ * R := by dsimp [R_minus]; ring
        linarith [hA_ineq, hsub]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc₀_pos.le)
      have hcancel : c₀⁻¹ * (‖A‖ * (c₀ * r)) = ‖A‖ * r := by
        calc c₀⁻¹ * (‖A‖ * (c₀ * r)) = (c₀⁻¹ * c₀) * (‖A‖ * r) := by ring
          _ = ‖A‖ * r := by rw [inv_mul_cancel₀ hc₀_pos.ne', one_mul]
      have hassoc : c₀⁻¹ * (θ * R) = c₀⁻¹ * θ * R := by ring
      linarith
    have hAr_lt : ‖A‖ * r < (h / 4) * R :=
      lt_of_le_of_lt hAr_le (mul_lt_mul_of_pos_right hc₀_inv_θ_lt hR_pos)

    -- Norm identities on `planePt p e v' ξ ζ` for `(ℓ, ℓ p)` and `(ℓ_q, c_q)`.
    have hℓp_norm : ∀ ξ ζ : ℂ, ‖ℓ (planePt p e v' ξ ζ) - ℓ p‖ = ‖ℓ e‖ * ‖ξ‖ := by
      intro ξ ζ
      have heq : ℓ (planePt p e v' ξ ζ) - ℓ p = ℓ e * ξ := by
        unfold planePt
        simp only [map_add, map_smul, hv'_ell, smul_eq_mul, mul_zero, add_zero]
        ring
      rw [heq, norm_mul]
    have hℓ_q_norm : ∀ ξ ζ : ℂ,
        ‖ℓ_q (planePt p e v' ξ ζ) - c_q‖ = ‖ℓ_q v'‖ * ‖ζ - (R : ℂ) - A * (ξ - (r : ℂ))‖ := by
      intro ξ ζ
      have heq : ℓ_q (planePt p e v' ξ ζ) - c_q = ℓ_q v' * (ζ - (R : ℂ) - A * (ξ - (r : ℂ))) := by
        have hnorm_eq := hA_eq ξ ζ
        unfold planePt
        calc ℓ_q (p + ξ • e + ζ • v') - c_q
            = ℓ_q v' * ((ℓ_q v')⁻¹ * (ℓ_q (p + ξ • e + ζ • v') - c_q)) := by
                rw [← mul_assoc, mul_inv_cancel₀ hℓ_q_v', one_mul]
          _ = ℓ_q v' * (ζ - (R : ℂ) - A * (ξ - (r : ℂ))) := by rw [hnorm_eq]
      rw [heq, norm_mul]
    have hA_term_lt : ∀ u ∈ Icc b r, ‖A * ((u : ℂ) - (r : ℂ))‖ < (h / 4) * R := by
      intro u hu
      have hu_sub : ‖(u : ℂ) - (r : ℂ)‖ ≤ r := by
        rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonpos (sub_nonpos.mpr hu.2)]
        linarith [hb_pos, hu.1]
      calc ‖A * ((u : ℂ) - (r : ℂ))‖
          = ‖A‖ * ‖(u : ℂ) - (r : ℂ)‖ := norm_mul _ _
        _ ≤ ‖A‖ * r := mul_le_mul_of_nonneg_left hu_sub (norm_nonneg A)
        _ < (h / 4) * R := hAr_lt

    -- Step 6: `(Λ, 1)`-quasi-geodesic quadrilateral and midpoint contradiction.
    let T : ℝ := Real.log (r / b)
    have hrb_eq : r / b = Real.exp (2 * L) / 2 := by
      have h1 : r / (2 * (Real.exp (-2 * L) * r)) = (2 * Real.exp (-2 * L))⁻¹ := by
        field_simp [hr_pos.ne']
      have hneg : -2 * L = -(2 * L) := by ring
      change r / (2 * (Real.exp (-2 * L) * r)) = Real.exp (2 * L) / 2
      rw [h1, mul_inv, hneg, Real.exp_neg, inv_inv, div_eq_mul_inv, mul_comm]
    have hT_eq : T = 2 * L - Real.log 2 := by
      dsimp [T]
      rw [hrb_eq, Real.log_div (Real.exp_pos _).ne' two_ne_zero, Real.log_exp]
    have hT_pos : 0 < T := by linarith [hT_eq, hL_pos, hlog2_lt_one, hL_ge_D₀, hD₀_nonneg]
    have hexp_negT : r * Real.exp (-T) = b := by
      dsimp [T]
      rw [Real.exp_neg, Real.exp_log (div_pos hr_pos hb_pos), inv_div,
        mul_div_cancel₀ _ hr_pos.ne']
    have hvert_qg : ∀ ζ : ℂ, ‖ζ‖ < R_minus →
        IsQuasiGeodesicFor (kobayashiDist Ω) Ω Λ 1 (vertCurve p e v' r ζ) 0 T :=
      fun _ hζ => vertCurve_isQuasiGeodesicFor hb hc hG he_norm hℓe_ne
        hframe'.complexSupport.2.1 hℓp_norm hc₀_pos hb_pos hr_pos hT_pos hexp_negT
        hΛ_ge_one hΛ_ge_c₀_inv hΛ_inv_le_quarter hpoly_u hζ
    have hhoriz_qg : ∀ u ∈ Icc b r,
        IsQuasiGeodesicFor (kobayashiDist Ω) Ω Λ 1 (horizCurve p e v' R u) 0 L :=
      fun _ hu => horizCurve_isQuasiGeodesicFor hb hc hG hv'_norm
        hsupp_q.2.1 hℓ_q_v' hℓ_q_norm hc₀_pos hb_pos hR_pos hL_pos
        rfl hθ_lt_h_half hθ_lt_h rfl hΛ_ge_eight hΛ_inv_le_quarter
        hlog53_lt_one hA_term_lt hpoly_u hu
    exact quad_midpoint_contradiction hb hc hG hthin hℓe_ne
      hframe'.complexSupport.2.1 hℓp_norm hsupp_q.2.1 hℓ_q_v' hℓ_q_norm
      hb_pos hr_pos hb_lt_r hR_pos hh_pos hh_lt_20 hθ_lt_h rfl
      hR_minus_pos rfl hT_pos hT_eq hexp_negT
      hD₀_lt_mid_horiz hD₀_lt_mid_vert hexp_L_sub_one_le
      hA_term_lt hvert_qg hhoriz_qg

  · -- Degenerate dimension `n < 2`: no admissible frame exists.
    have hsqrt16 : Real.sqrt (1 / 16 : ℝ) < 1 - (1 / 16 : ℝ) := by
      have heq : (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ 2 := by norm_num
      rw [heq, Real.sqrt_sq (by norm_num)]
      norm_num
    refine ⟨1 / 16, 1, by norm_num, by norm_num, hsqrt16, zero_lt_one,
      fun p e ℓ v hframe => ?_⟩
    exact False.elim (false_of_isAdmissibleFrame_of_lt_two hn hframe)

end CConvexGromov.Paper
