import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.NpzCaratheodory
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 6.3: Euclidean speed of Kobayashi geodesics

Paper reference: Section 6.1, Lemma 6.3 (`[lem:speed]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped NNReal

section SpeedAux

open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal InnerProductSpace Topology

/-! ### 1D Rademacher and Euclidean Curve-Length Lower Bound -/

private lemma stieltjesId_measure_eq_volume :
    StieltjesFunction.id.measure = (volume : Measure ℝ) := by
  refine Measure.ext_of_Icc _ _ fun a b _ => ?_
  simp [StieltjesFunction.measure_Icc, StieltjesFunction.id_leftLim, Real.volume_Icc]

private lemma monotone_lipschitz_ae_hasDerivAt_and_lintegral {f : ℝ → ℝ} {C : ℝ≥0}
    (hf_mono : Monotone f) (hf_lip : LipschitzWith C f) :
    (∀ᵐ x : ℝ, HasDerivAt f (deriv f x) x) ∧
      ∀ {u v : ℝ}, u ≤ v →
        ∫⁻ x in Icc u v, ENNReal.ofReal (deriv f x) = ENNReal.ofReal (f v - f u) := by
  have hf_cont : Continuous f := hf_lip.continuous
  have hf_leftLim : ∀ x : ℝ, Function.leftLim f x = f x :=
    fun x => hf_cont.continuousWithinAt.leftLim_eq
  let F₁ : StieltjesFunction ℝ :=
    { toFun := f
      mono' := hf_mono
      right_continuous' := fun x => hf_cont.continuousWithinAt }
  have hg_mono : Monotone (fun x : ℝ => (C : ℝ) * x - f x) := by
    intro x y hxy
    have hdist : dist (f y) (f x) ≤ (C : ℝ) * dist y x := hf_lip.dist_le_mul y x
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf_mono hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    dsimp only
    linarith
  have hg_cont : Continuous (fun x : ℝ => (C : ℝ) * x - f x) :=
    (continuous_const.mul continuous_id).sub hf_cont
  let F₂ : StieltjesFunction ℝ :=
    { toFun := fun x => (C : ℝ) * x - f x
      mono' := hg_mono
      right_continuous' := fun x => hg_cont.continuousWithinAt }
  have hF_sum : F₁ + F₂ = C • StieltjesFunction.id := by
    ext x
    change f x + ((C : ℝ) * x - f x) = (C : ℝ) * x
    ring
  have hmeas_sum : F₁.measure + F₂.measure = C • (volume : Measure ℝ) := by
    rw [← StieltjesFunction.measure_add, hF_sum, StieltjesFunction.measure_smul,
      stieltjesId_measure_eq_volume]
  have hF₁_ac : F₁.measure ≪ (volume : Measure ℝ) := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => nonpos_iff_eq_zero.mp ?_
    calc F₁.measure s
        ≤ F₁.measure s + F₂.measure s := le_self_add
      _ = (F₁.measure + F₂.measure) s := rfl
      _ = (C • (volume : Measure ℝ)) s := by rw [hmeas_sum]
      _ = 0 := by simp [hs]
  let φ : ℝ → ℝ := fun x => (rnDeriv F₁.measure volume x).toReal
  have hφ_loc : LocallyIntegrable φ volume :=
    locallyIntegrable_iff.mpr fun K hK =>
      Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne
  have h_wd : volume.withDensity (rnDeriv F₁.measure volume) = F₁.measure :=
    Measure.withDensity_rnDeriv_eq F₁.measure volume hF₁_ac
  have h_int_Icc : ∀ {a b : ℝ}, a ≤ b → ∫ t in Icc a b, φ t = f b - f a := by
    intro a b hab
    rw [Measure.setIntegral_toReal_rnDeriv_eq_withDensity' measurableSet_Icc, h_wd,
      measureReal_def, StieltjesFunction.measure_Icc]
    change (ENNReal.ofReal (f b - Function.leftLim f a)).toReal = f b - f a
    rw [hf_leftLim a, ENNReal.toReal_ofReal (sub_nonneg.mpr (hf_mono hab))]
  have h_ae_rn : ∀ᵐ x : ℝ, HasDerivAt f (φ x) x ∧ rnDeriv F₁.measure volume x < ⊤ := by
    filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average_norm_sub
      hφ_loc, rnDeriv_lt_top F₁.measure volume] with x hx hlt
    refine ⟨?_, hlt⟩
    have h_avg_r : Tendsto (fun r : ℝ => ⨍ t in closedBall x r, ‖φ t - φ x‖) (𝓝[>] 0) (𝓝 0) :=
      hx.comp (Besicovitch.tendsto_filterAt (volume : Measure ℝ) x)
    have h_ball_zero : Tendsto (fun r : ℝ => r⁻¹ * ∫ t in closedBall x r, ‖φ t - φ x‖)
        (𝓝[>] 0) (𝓝 0) := by
      have h2 := h_avg_r.const_mul 2
      rw [mul_zero] at h2
      refine Tendsto.congr' ?_ h2
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [setAverage_eq, smul_eq_mul, Real.closedBall_eq_Icc, measureReal_def, Real.volume_Icc]
      have h2r : (x + r) - (x - r) = 2 * r := by ring
      rw [h2r, ENNReal.toReal_ofReal (by positivity)]
      field_simp [hr.ne']
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field, tendsto_iff_norm_sub_tendsto_zero]
    have h_dist_pos : Tendsto (fun y : ℝ => |y - x|) (𝓝[≠] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun y : ℝ => |y - x|) := (continuous_id.sub continuous_const).abs
        simpa using hcont.tendsto x |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact abs_pos.mpr (sub_ne_zero.mpr hy)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (h_ball_zero.comp h_dist_pos)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x)
    dsimp only [Function.comp_apply]
    let a : ℝ := min x y
    let b : ℝ := max x y
    let r : ℝ := |y - x|
    have hr_pos : 0 < r := abs_pos.mpr (sub_ne_zero.mpr hy)
    have hab : a ≤ b := min_le_max
    have hba : b - a = r := by
      rcases lt_or_gt_of_ne hy with hlt_yx | hgt_yx
      · simp [a, b, r, min_eq_right hlt_yx.le, max_eq_left hlt_yx.le,
          abs_of_neg (sub_neg.mpr hlt_yx)]
      · simp [a, b, r, min_eq_left hgt_yx.le, max_eq_right hgt_yx.le,
          abs_of_pos (sub_pos.mpr hgt_yx)]
    have hslope_eq : (f y - f x) / (y - x) = (f b - f a) / r := by
      rcases lt_or_gt_of_ne hy with hlt_yx | hgt_yx
      · simp only [a, b, r, min_eq_right hlt_yx.le, max_eq_left hlt_yx.le,
          abs_of_neg (sub_neg.mpr hlt_yx)]
        have h1 : y - x ≠ 0 := sub_ne_zero.mpr hlt_yx.ne
        have h2 : -(y - x) ≠ 0 := neg_ne_zero.mpr h1
        field_simp [h1, h2]
        ring
      · simp [a, b, r, min_eq_left hgt_yx.le, max_eq_right hgt_yx.le,
          abs_of_pos (sub_pos.mpr hgt_yx)]
    have hsub_ball : Icc a b ⊆ closedBall x r := by
      rw [Real.closedBall_eq_Icc]
      refine Icc_subset_Icc ?_ ?_
      · have h1 : -(y - x) ≤ r := neg_le_abs (y - x)
        exact le_min (by linarith) (by linarith)
      · have h1 : y - x ≤ r := le_abs_self (y - x)
        exact max_le (by linarith) (by linarith)
    have hK_ball : IsCompact (closedBall x r) := isCompact_closedBall x r
    have hK_Icc : IsCompact (Icc a b) := isCompact_Icc
    have hint_ball : IntegrableOn (fun t => ‖φ t - φ x‖) (closedBall x r) volume :=
      ((hφ_loc.integrableOn_isCompact hK_ball).sub
        (integrableOn_const hK_ball.measure_lt_top.ne)).norm
    have hint_Icc_φ : IntegrableOn φ (Icc a b) volume :=
      (hφ_loc.integrableOn_isCompact hK_ball).mono_set hsub_ball
    have hint_Icc_c : IntegrableOn (fun _ => φ x) (Icc a b) volume :=
      integrableOn_const hK_Icc.measure_lt_top.ne
    have h_const_int : ∫ t in Icc a b, φ x = r * φ x := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, hba,
        ENNReal.toReal_ofReal hr_pos.le]
    rw [hslope_eq, ← h_int_Icc hab]
    have h_rewrite : (∫ t in Icc a b, φ t) / r - φ x =
        r⁻¹ * ∫ t in Icc a b, (φ t - φ x) := by
      rw [integral_sub hint_Icc_φ hint_Icc_c, h_const_int]
      field_simp [hr_pos.ne']
    rw [h_rewrite, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr_pos.le)
    calc ‖∫ t in Icc a b, (φ t - φ x)‖
        ≤ ∫ t in Icc a b, ‖φ t - φ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in closedBall x r, ‖φ t - φ x‖ :=
          setIntegral_mono_set hint_ball (ae_of_all _ fun _ => norm_nonneg _)
            hsub_ball.eventuallyLE
  refine ⟨?_, ?_⟩
  · filter_upwards [h_ae_rn] with x ⟨hd, _⟩
    rwa [hd.deriv]
  · intro u v huv
    have h_congr : ∀ᵐ x : ℝ ∂volume.restrict (Icc u v),
        ENNReal.ofReal (deriv f x) = rnDeriv F₁.measure volume x := by
      refine ae_restrict_of_ae ?_
      filter_upwards [h_ae_rn] with x ⟨hd, hlt⟩
      rw [hd.deriv, ENNReal.ofReal_toReal hlt.ne]
    rw [lintegral_congr_ae h_congr, Measure.setLIntegral_rnDeriv' hF₁_ac measurableSet_Icc,
      StieltjesFunction.measure_Icc]
    change ENNReal.ofReal (f v - Function.leftLim f u) = ENNReal.ofReal (f v - f u)
    rw [hf_leftLim u]

private lemma lipschitz_ae_differentiableAt {u : ℝ → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) :
    ∀ᵐ x : ℝ, DifferentiableAt ℝ u x := by
  let f : ℝ → ℝ := fun x => u x + (C : ℝ) * x
  have hf_mono : Monotone f := by
    intro x y hxy
    have hdist := hu.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hdist
    have hle : u x - u y ≤ (C : ℝ) * (y - x) := (le_abs_self _).trans hdist
    dsimp [f]; linarith
  have hf_lip : LipschitzWith (C + C) f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    push_cast
    calc dist (f x) (f y)
        = |(u x - u y) + (C : ℝ) * (x - y)| := by
          rw [Real.dist_eq]; dsimp [f]; ring_nf
      _ ≤ |u x - u y| + |(C : ℝ) * (x - y)| := abs_add_le _ _
      _ = dist (u x) (u y) + (C : ℝ) * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, abs_mul, abs_of_nonneg (NNReal.coe_nonneg C)]
      _ ≤ (C : ℝ) * dist x y + (C : ℝ) * dist x y := add_le_add (hu.dist_le_mul x y) le_rfl
      _ = ((C : ℝ) + (C : ℝ)) * dist x y := by ring
  filter_upwards [(monotone_lipschitz_ae_hasDerivAt_and_lintegral hf_mono hf_lip).1] with x hx
  have heq : u = fun y => f y - (C : ℝ) * y := by ext y; simp [f]
  rw [heq]
  exact hx.differentiableAt.sub (differentiableAt_id.const_mul (C : ℝ))

private lemma ofReal_sub_le_lintegral_abs_deriv_Icc {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (g b - g a) ≤ ∫⁻ t in Icc a b, ENNReal.ofReal |deriv g t| := by
  rcases le_or_gt (g b - g a) 0 with hnp | hpos
  · rw [ENNReal.ofReal_of_nonpos hnp]
    exact zero_le
  · let F : ℝ → ℝ := fun t => g t + (L : ℝ) * t
    have hF_mono : Monotone F := by
      intro x y hxy
      have hdist := hg.dist_le_mul x y
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hdist
      have hle : g x - g y ≤ (L : ℝ) * (y - x) := (le_abs_self _).trans hdist
      dsimp [F]; linarith
    have hF_lip : LipschitzWith (L + L) F := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      push_cast
      calc dist (F x) (F y)
          = |(g x - g y) + (L : ℝ) * (x - y)| := by rw [Real.dist_eq]; dsimp [F]; ring_nf
        _ ≤ |g x - g y| + |(L : ℝ) * (x - y)| := abs_add_le _ _
        _ = dist (g x) (g y) + (L : ℝ) * dist x y := by
            rw [Real.dist_eq, Real.dist_eq, abs_mul, abs_of_nonneg (NNReal.coe_nonneg L)]
        _ ≤ (L : ℝ) * dist x y + (L : ℝ) * dist x y := add_le_add (hg.dist_le_mul x y) le_rfl
        _ = ((L : ℝ) + (L : ℝ)) * dist x y := by ring
    have hF_ftc := (monotone_lipschitz_ae_hasDerivAt_and_lintegral hF_mono hF_lip).2 hab
    have h_ae : ∀ᵐ t ∂volume.restrict (Icc a b),
        ENNReal.ofReal (deriv F t) ≤ ENNReal.ofReal |deriv g t| + ENNReal.ofReal (L : ℝ) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [lipschitz_ae_differentiableAt hg] with t hg_diff
      have hF_deriv : deriv F t = deriv g t + (L : ℝ) :=
        (hg_diff.hasDerivAt.add
          ((hasDerivAt_id t).const_mul (L : ℝ) |>.congr_deriv (mul_one _))).deriv
      have hle : deriv F t ≤ |deriv g t| + (L : ℝ) := by
        rw [hF_deriv]
        exact add_le_add (le_abs_self _) le_rfl
      calc ENNReal.ofReal (deriv F t)
          ≤ ENNReal.ofReal (|deriv g t| + (L : ℝ)) := ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal |deriv g t| + ENNReal.ofReal (L : ℝ) :=
            ENNReal.ofReal_add (abs_nonneg _) (NNReal.coe_nonneg L)
    have h_int_le := lintegral_mono_ae h_ae
    rw [hF_ftc, lintegral_add_right _ measurable_const, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc] at h_int_le
    have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
    have hLba_nn : 0 ≤ (L : ℝ) * (b - a) := mul_nonneg (NNReal.coe_nonneg L) hba_nn
    have hF_diff : F b - F a = (g b - g a) + (L : ℝ) * (b - a) := by dsimp [F]; ring
    rw [hF_diff, ENNReal.ofReal_add hpos.le hLba_nn,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg L)] at h_int_le
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_int_le

private lemma differentiableAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {x : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
      have h2 : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x :=
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun y => ∑ i ∈ insert a s, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
        ext y
        exact Finset.sum_insert ha
      rw [heq]
      exact h1.add h2

private lemma ofLp_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cn n) (k : Fin n) :
    (∑ j ∈ s, f j).ofLp k = ∑ j ∈ s, (f j).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Every Lipschitz curve `σ : ℝ → Cn n` is `ℝ`-differentiable almost everywhere. -/
private lemma lipschitz_cnn_ae_differentiableAt {n : ℕ} {σ : ℝ → Cn n} {C : ℝ≥0}
    (hσ : LipschitzWith C σ) : ∀ᵐ x : ℝ, DifferentiableAt ℝ σ x := by
  have hnorm_apply : ∀ (v : Cn n) (j : Fin n), ‖v.ofLp j‖ ≤ ‖v‖ := by
    intro v j
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (v.ofLp j))]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun i _ => sq_nonneg ‖v.ofLp i‖) (Finset.mem_univ j))
  have hcoord : ∀ j : Fin n, ∀ᵐ x : ℝ,
      DifferentiableAt ℝ (fun y => ((σ y).ofLp j).re) x ∧
        DifferentiableAt ℝ (fun y => ((σ y).ofLp j).im) x := by
    intro j
    have hu_lip : LipschitzWith C (fun x => ((σ x).ofLp j).re) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      calc dist (((σ x).ofLp j).re) (((σ y).ofLp j).re)
          = |((σ x - σ y).ofLp j).re| := by simp [Real.dist_eq]
        _ ≤ ‖(σ x - σ y).ofLp j‖ := Complex.abs_re_le_norm _
        _ ≤ ‖σ x - σ y‖ := hnorm_apply (σ x - σ y) j
        _ = dist (σ x) (σ y) := (dist_eq_norm _ _).symm
        _ ≤ (C : ℝ) * dist x y := hσ.dist_le_mul x y
    have hw_lip : LipschitzWith C (fun x => ((σ x).ofLp j).im) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      calc dist (((σ x).ofLp j).im) (((σ y).ofLp j).im)
          = |((σ x - σ y).ofLp j).im| := by simp [Real.dist_eq]
        _ ≤ ‖(σ x - σ y).ofLp j‖ := Complex.abs_im_le_norm _
        _ ≤ ‖σ x - σ y‖ := hnorm_apply (σ x - σ y) j
        _ = dist (σ x) (σ y) := (dist_eq_norm _ _).symm
        _ ≤ (C : ℝ) * dist x y := hσ.dist_le_mul x y
    filter_upwards [lipschitz_ae_differentiableAt hu_lip,
      lipschitz_ae_differentiableAt hw_lip] with x hux hwx
    exact ⟨hux, hwx⟩
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  have hσ_eq : σ = fun y => ∑ j : Fin n,
      ((((σ y).ofLp j).re : ℝ) • EuclideanSpace.single j (1 : ℂ) +
        (((σ y).ofLp j).im : ℝ) • EuclideanSpace.single j Complex.I) := by
    ext y k
    rw [eq_comm, ofLp_sum]
    simp [Finset.sum_add_distrib]
  rw [hσ_eq]
  refine differentiableAt_finset_sum Finset.univ fun j _ => ?_
  exact ((hx j).1.smul_const (EuclideanSpace.single j (1 : ℂ))).add
    ((hx j).2.smul_const (EuclideanSpace.single j Complex.I))

/-- Euclidean displacement along any Lipschitz curve `σ : ℝ → Cn n` on `[a, b]` is bounded by the
Lebesgue integral of `‖deriv σ t‖` over `[a, b]`. -/
private lemma ofReal_norm_sub_le_lintegral_norm_deriv_Icc {n : ℕ} {σ : ℝ → Cn n} {K : ℝ≥0}
    (hσ : LipschitzWith K σ) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal ‖σ b - σ a‖ ≤ ∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv σ t‖ := by
  let u : Cn n := σ b - σ a
  rcases eq_or_ne u 0 with hu0 | hu
  · have h0 : σ b - σ a = 0 := hu0
    simp [h0]
  · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    let g : ℝ → ℝ := fun t => (⟪u, σ t⟫_ℂ).re / ‖u‖
    have hg_sub : ∀ s t : ℝ, |g s - g t| ≤ ‖σ s - σ t‖ := by
      intro s t
      have hdiff_re : g s - g t = (⟪u, σ s - σ t⟫_ℂ).re / ‖u‖ := by
        dsimp [g]
        rw [← sub_div, ← Complex.sub_re, ← inner_sub_right]
      rw [hdiff_re, abs_div, abs_of_pos hu_pos]
      calc |(⟪u, σ s - σ t⟫_ℂ).re| / ‖u‖
          ≤ ‖⟪u, σ s - σ t⟫_ℂ‖ / ‖u‖ :=
            div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) hu_pos.le
        _ ≤ (‖u‖ * ‖σ s - σ t‖) / ‖u‖ :=
            div_le_div_of_nonneg_right (norm_inner_le_norm u _) hu_pos.le
        _ = ‖σ s - σ t‖ := mul_div_cancel_left₀ _ hu_pos.ne'
    have hg_lip : LipschitzWith K g := by
      refine LipschitzWith.of_dist_le_mul fun s t => ?_
      calc dist (g s) (g t)
          = |g s - g t| := Real.dist_eq _ _
        _ ≤ ‖σ s - σ t‖ := hg_sub s t
        _ = dist (σ s) (σ t) := (dist_eq_norm _ _).symm
        _ ≤ (K : ℝ) * dist s t := hσ.dist_le_mul s t
    have hg_ends : g b - g a = ‖σ b - σ a‖ := by
      have h1 : g b - g a = (⟪u, u⟫_ℂ).re / ‖u‖ := by
        dsimp [g, u]
        rw [← sub_div, ← Complex.sub_re, ← inner_sub_right]
      have h2 : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
        simpa using inner_self_eq_norm_sq (𝕜 := ℂ) u
      rw [h1, h2, sq, mul_div_cancel_left₀ _ hu_pos.ne']
    have h_ae : ∀ᵐ t ∂volume.restrict (Icc a b),
        ENNReal.ofReal |deriv g t| ≤ ENNReal.ofReal ‖deriv σ t‖ := by
      refine ae_restrict_of_ae ?_
      filter_upwards [lipschitz_ae_differentiableAt hg_lip,
        lipschitz_cnn_ae_differentiableAt hσ] with t hg_diff hσ_diff
      refine ENNReal.ofReal_le_ofReal ?_
      have h_lhs : Tendsto (fun s => |(g s - g t) / (s - t)|) (𝓝[>] t) (𝓝 |deriv g t|) := by
        have h1 := hg_diff.hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field] at h1
        exact (continuous_abs.continuousAt.tendsto.comp h1).mono_left (nhdsGT_le_nhdsNE t)
      have h_rhs : Tendsto (fun s => ‖(s - t)⁻¹ • (σ s - σ t)‖) (𝓝[>] t) (𝓝 ‖deriv σ t‖) := by
        have h1 := hσ_diff.hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope] at h1
        exact (continuous_norm.continuousAt.tendsto.comp h1).mono_left (nhdsGT_le_nhdsNE t)
      refine le_of_tendsto_of_tendsto h_lhs h_rhs ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      have hst : 0 < s - t := sub_pos.mpr hs
      rw [abs_div, abs_of_pos hst, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hst,
        inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (hg_sub s t) hst.le
    rw [← hg_ends]
    exact (ofReal_sub_le_lintegral_abs_deriv_Icc hg_lip hab).trans (lintegral_mono_ae h_ae)

/-! ### Weighted Euclidean Gauge and Comparison with `kobayashiDist` -/

/-- The scalar weight `w(z) = (4 C_r δ_Ω(z)^{1/m})⁻¹` of the proof of Lemma 6.3. -/
private noncomputable def speedWeight {n : ℕ} (Ω : Set (Cn n)) (m C_r : ℝ) (z : Cn n) : ℝ :=
  (4 * C_r * bdist Ω z ^ (1 / m))⁻¹

/-- The weighted Euclidean gauge `F(z; v) = w(z) ‖v‖` of the proof of Lemma 6.3. -/
private noncomputable def speedGauge {n : ℕ} (Ω : Set (Cn n)) (m C_r : ℝ) (z v : Cn n) : ℝ :=
  speedWeight Ω m C_r z * ‖v‖

private lemma speedWeight_pos {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {m C_r : ℝ} (hCr : 0 < C_r)
    {z : Cn n} (hz : z ∈ Ω) :
    0 < speedWeight Ω m C_r z := by
  have hbd : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
  have hrpow : 0 < bdist Ω z ^ (1 / m) := Real.rpow_pos_of_pos hbd (1 / m)
  unfold speedWeight
  positivity

private lemma continuousAt_speedWeight {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {m C_r : ℝ} (hm : 1 ≤ m) (hCr : 0 < C_r)
    {z : Cn n} (hz : z ∈ Ω) :
    ContinuousAt (speedWeight Ω m C_r) z := by
  have hm_nn : 0 ≤ 1 / m := by positivity
  have hcont_denom : Continuous (fun x : Cn n => 4 * C_r * bdist Ω x ^ (1 / m)) :=
    continuous_const.mul ((continuous_bdist Ω).rpow_const fun _ => Or.inr hm_nn)
  have hbd : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
  have hrpow : 0 < bdist Ω z ^ (1 / m) := Real.rpow_pos_of_pos hbd (1 / m)
  have hne : 4 * C_r * bdist Ω z ^ (1 / m) ≠ 0 := by positivity
  exact hcont_denom.continuousAt.inv₀ hne

private lemma ofReal_mul_norm_sub_le_gaugeLength_speedGauge {n : ℕ} {Ω : Set (Cn n)}
    {m C_r : ℝ} {σ : ℝ → Cn n} {K : ℝ≥0} (hσ : LipschitzWith K σ)
    {u₀ : ℝ} (hu₀ : u₀ ∈ Icc (0 : ℝ) 1) {c : ℝ} (hc : 0 ≤ c)
    (hc_le : ∀ t ∈ Icc 0 u₀, c ≤ speedWeight Ω m C_r (σ t)) :
    ENNReal.ofReal (c * ‖σ u₀ - σ 0‖) ≤ gaugeLength (speedGauge Ω m C_r) σ := by
  calc ENNReal.ofReal (c * ‖σ u₀ - σ 0‖)
      = ENNReal.ofReal c * ENNReal.ofReal ‖σ u₀ - σ 0‖ := ENNReal.ofReal_mul hc
    _ ≤ ENNReal.ofReal c * ∫⁻ t in Icc 0 u₀, ENNReal.ofReal ‖deriv σ t‖ := by
        gcongr
        exact ofReal_norm_sub_le_lintegral_norm_deriv_Icc hσ hu₀.1
    _ = ∫⁻ t in Icc 0 u₀, ENNReal.ofReal c * ENNReal.ofReal ‖deriv σ t‖ :=
        (lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top).symm
    _ = ∫⁻ t in Icc 0 u₀, ENNReal.ofReal (c * ‖deriv σ t‖) := by
        simp_rw [← ENNReal.ofReal_mul hc]
    _ ≤ ∫⁻ t in Icc 0 u₀, ENNReal.ofReal (speedGauge Ω m C_r (σ t) (deriv σ t)) := by
        refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
        exact Eventually.of_forall fun t ht =>
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hc_le t ht) (norm_nonneg _))
    _ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (speedGauge Ω m C_r (σ t) (deriv σ t)) :=
        lintegral_mono_set (Icc_subset_Icc_right hu₀.2)

/-- Any two points of a domain `Ω ⊆ ℂⁿ` can be joined by an admissible Lipschitz curve in `Ω`. -/
private lemma exists_isAdmissibleCurve_of_isDomain {n : ℕ} {Ω : Set (Cn n)} (hD : IsDomain Ω)
    {z w : Cn n} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω z w σ := by
  let U : Set (Cn n) := {x | x ∈ Ω ∧ ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω z x σ}
  have hseg_ball : ∀ {x y : Cn n} {ε : ℝ}, y ∈ ball x ε → ball x ε ⊆ Ω →
      IsAdmissibleCurve Ω x y (segmentCurve x y) := by
    intro x y ε hy hball
    refine isAdmissibleCurve_segmentCurve fun t ht => hball ?_
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    have hx_mem : x ∈ ball x ε := mem_ball_self (dist_nonneg.trans_lt (mem_ball.mp hy))
    exact convex_ball x ε hx_mem hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxΩ, σ₁, hσ₁⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD.isOpen x hxΩ
    exact ⟨ε, hε, fun y hy => ⟨hball hy, _, hσ₁.concat (hseg_ball hy hball)⟩⟩
  have hV_open : IsOpen (Ω \ U) := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxΩ, hxU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD.isOpen x hxΩ
    refine ⟨ε, hε, fun y hy => ⟨hball hy, ?_⟩⟩
    rintro ⟨_, σ₁, hσ₁⟩
    have hseg_yx : IsAdmissibleCurve Ω y x (segmentCurve y x) := by
      refine isAdmissibleCurve_segmentCurve fun t ht => hball ?_
      have heq : y + t • (x - y) = (1 - t) • y + t • x := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq]
      exact convex_ball x ε hy (mem_ball_self hε) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact hxU ⟨hxΩ, _, hσ₁.concat hseg_yx⟩
  have hzU : z ∈ U := ⟨hz, _, IsAdmissibleCurve.const hz⟩
  by_contra hnw
  have hwV : w ∈ Ω \ U := ⟨hw, fun hwU => hnw hwU.2⟩
  have hsub : Ω ⊆ U ∪ (Ω \ U) := fun x hx => by
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr ⟨hx, hxU⟩
  obtain ⟨x, _, hxU, hxV⟩ :=
    hD.isConnected.isPreconnected U (Ω \ U) hU_open hV_open hsub ⟨z, hz, hzU⟩ ⟨w, hw, hwV⟩
  exact hxV.2 hxU

private lemma norm_deriv_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ → E} {K : ℝ≥0} (hσ : LipschitzWith K σ) (t : ℝ) :
    ‖deriv σ t‖ ≤ K := by
  by_cases hd : DifferentiableAt ℝ σ t
  · have h := hd.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at h
    have h_norm : Tendsto (fun s => ‖(s - t)⁻¹ • (σ s - σ t)‖) (𝓝[>] t) (𝓝 ‖deriv σ t‖) :=
      (continuous_norm.continuousAt.tendsto.comp h).mono_left (nhdsGT_le_nhdsNE t)
    refine le_of_tendsto h_norm ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    have hst : 0 < s - t := sub_pos.mpr hs
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hst, ← dist_eq_norm, inv_mul_le_iff₀ hst]
    simpa [Real.dist_eq, abs_of_pos hst, mul_comm] using hσ.dist_le_mul s t
  · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]
    exact NNReal.coe_nonneg K

private lemma gaugeLength_kobayashiRoyden_ne_top {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    {z w : Cn n} {σ : ℝ → Cn n} (hσ : IsAdmissibleCurve Ω z w σ) :
    gaugeLength (kobayashiRoyden Ω) σ ≠ ⊤ := by
  rcases hσ with ⟨⟨K, hσ_lip⟩, _, _, hσ_mem⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (((continuous_bdist Ω).comp hσ_lip.continuous).continuousOn)
  set δ := bdist Ω (σ t₀)
  have hδ_pos : 0 < δ := bdist_pos_of_isBounded hn hD.isOpen hb (hσ_mem t₀ ht₀)
  have hle : gaugeLength (kobayashiRoyden Ω) σ ≤ ENNReal.ofReal ((K : ℝ) / δ) := by
    unfold gaugeLength
    have hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ENNReal.ofReal (kobayashiRoyden Ω (σ t) (deriv σ t)) ≤ ENNReal.ofReal ((K : ℝ) / δ) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal ?_
      have hbd_ge : δ ≤ bdist Ω (σ t) := hmin ht
      have hbd_pos : 0 < bdist Ω (σ t) := hδ_pos.trans_le hbd_ge
      have hball : ball (σ t) (bdist Ω (σ t)) ⊆ Ω :=
        ball_bdist_subset_of_isOpen hD.isOpen (hσ_mem t ht)
      calc kobayashiRoyden Ω (σ t) (deriv σ t)
          ≤ ‖deriv σ t‖ / bdist Ω (σ t) :=
            kobayashiRoyden_le_div_of_ball_subset hbd_pos hball (deriv σ t)
        _ ≤ ‖deriv σ t‖ / δ := div_le_div_of_nonneg_left (norm_nonneg _) hδ_pos hbd_ge
        _ ≤ (K : ℝ) / δ :=
            div_le_div_of_nonneg_right (norm_deriv_le_of_lipschitzWith hσ_lip t) hδ_pos.le
    calc ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (kobayashiRoyden Ω (σ t) (deriv σ t))
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((K : ℝ) / δ) := lintegral_mono_ae hae
      _ = ENNReal.ofReal ((K : ℝ) / δ) := by simp [Real.volume_Icc]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-- Pointwise bound `F(z; v) ≤ κ_Ω(z; v)` from `(6.1)` and the NPZ lower bound. -/
private lemma speedGauge_le_kobayashiRoyden {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    {m C_r : ℝ}
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    {z : Cn n} (hz : z ∈ Ω) (v : Cn n) :
    speedGauge Ω m C_r z v ≤ kobayashiRoyden Ω z v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [speedGauge, kobayashiRoyden_zero hz]
  · have hR_pos : 0 < dirRadius Ω z v := dirRadius_pos hc.isOpen hb hz hv
    have hR_le : dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m) := hmc z hz v hv
    have h4R_pos : 0 < 4 * dirRadius Ω z v := by positivity
    calc speedGauge Ω m C_r z v
        = ‖v‖ / (4 * C_r * bdist Ω z ^ (1 / m)) := by
          unfold speedGauge speedWeight
          rw [inv_mul_eq_div]
      _ ≤ ‖v‖ / (4 * dirRadius Ω z v) :=
          div_le_div_of_nonneg_left (norm_nonneg v) h4R_pos (by linarith)
      _ ≤ kobayashiRoyden Ω z v := Cited.npz_kobayashi_lower Ω hb hc z hz v hv

/-- Integrated comparison `d_F(x, y) ≤ k_Ω(x, y)` together with finite `F`-length reachability. -/
private lemma integratedDist_speedGauge_le_kobayashiDist {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    {m C_r : ℝ}
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    {x y : Cn n} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (∃ σ, IsAdmissibleCurve Ω x y σ ∧ gaugeLength (speedGauge Ω m C_r) σ ≠ ⊤) ∧
      integratedDist Ω (speedGauge Ω m C_r) x y ≤ kobayashiDist Ω x y := by
  obtain ⟨σ₀, hσ₀⟩ := exists_isAdmissibleCurve_of_isDomain hc.isDomain hx hy
  have hfin_kr : gaugeLength (kobayashiRoyden Ω) σ₀ ≠ ⊤ :=
    gaugeLength_kobayashiRoyden_ne_top hn hb hc.isDomain hσ₀
  have hfin_F : gaugeLength (speedGauge Ω m C_r) σ₀ ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_kr
      (gaugeLength_mono_on hσ₀.2.2.2 fun z hz v =>
        speedGauge_le_kobayashiRoyden hb hc hmc hz v)
  refine ⟨⟨σ₀, hσ₀, hfin_F⟩, ?_⟩
  exact integratedDist_mono
    (fun z hz v => speedGauge_le_kobayashiRoyden hb hc hmc hz v)
    ⟨σ₀, hσ₀, hfin_kr⟩

/-- Local lower bound: for any `z ∈ Ω` and `0 < c < w(z)`, there is `r > 0` such that
`c * ‖z' - z‖ ≤ kobayashiDist Ω z z'` for all `z' ∈ B(z, r)`. -/
private lemma local_lower_bound_kobayashiDist {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    {m C_r : ℝ} (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    {z : Cn n} (hz : z ∈ Ω) {c : ℝ} (hc_pos : 0 < c) (hc_lt : c < speedWeight Ω m C_r z) :
    ∃ r : ℝ, 0 < r ∧ ∀ z' ∈ ball z r, c * ‖z' - z‖ ≤ kobayashiDist Ω z z' := by
  have hcont_w : ContinuousAt (speedWeight Ω m C_r) z :=
    continuousAt_speedWeight hn hc.isOpen hb hm hCr hz
  have hnhds : {u : Cn n | u ∈ Ω ∧ c < speedWeight Ω m C_r u} ∈ 𝓝 z :=
    Filter.inter_mem (hc.isOpen.mem_nhds hz) (hcont_w.eventually (Ioi_mem_nhds hc_lt))
  obtain ⟨ε, hε_pos, hball_ε⟩ := Metric.mem_nhds_iff.mp hnhds
  let r : ℝ := ε / 2
  have hr_pos : 0 < r := half_pos hε_pos
  have hcl_sub : ∀ u ∈ closedBall z r, u ∈ Ω ∧ c ≤ speedWeight Ω m C_r u := by
    intro u hu
    obtain ⟨huΩ, hcu⟩ := hball_ε (closedBall_subset_ball (half_lt_self hε_pos) hu)
    exact ⟨huΩ, hcu.le⟩
  refine ⟨r, hr_pos, fun z' hz'_ball => ?_⟩
  have hz'_mem : z' ∈ Ω := (hcl_sub z' (ball_subset_closedBall hz'_ball)).1
  have hz'_norm : ‖z' - z‖ ≤ r := by
    simpa [dist_eq_norm] using (mem_ball.mp hz'_ball).le
  obtain ⟨hex_F, hle_kob⟩ :=
    integratedDist_speedGauge_le_kobayashiDist hn hb hc hmc hz hz'_mem
  refine (le_integratedDist_of_forall hex_F fun σ hσ => ?_).trans hle_kob
  rcases hσ with ⟨⟨K, hσ_lip⟩, hσ0, hσ1, _⟩
  by_cases hstay : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ closedBall z r
  · have h1 := ofReal_mul_norm_sub_le_gaugeLength_speedGauge (Ω := Ω) (m := m) (C_r := C_r)
      hσ_lip ⟨zero_le_one, le_rfl⟩ hc_pos.le (fun t ht => (hcl_sub (σ t) (hstay t ht)).2)
    rwa [hσ0, hσ1] at h1
  · push Not at hstay
    obtain ⟨t₁, ht₁_mem, ht₁_out⟩ := hstay
    have ht₁_gt : r < dist (σ t₁) z := not_le.mp (by rwa [mem_closedBall] at ht₁_out)
    let E : Set ℝ := Icc (0 : ℝ) 1 ∩ {t : ℝ | r ≤ dist (σ t) z}
    have hE_ne : E.Nonempty := ⟨t₁, ht₁_mem, ht₁_gt.le⟩
    have hE_closed : IsClosed E :=
      isClosed_Icc.inter (isClosed_le continuous_const (hσ_lip.continuous.dist continuous_const))
    have hE_bdd : BddBelow E := ⟨0, fun _ ht => ht.1.1⟩
    let u₀ : ℝ := sInf E
    have hu₀_E : u₀ ∈ E := hE_closed.csInf_mem hE_ne hE_bdd
    have hu₀_icc : u₀ ∈ Icc (0 : ℝ) 1 := hu₀_E.1
    have hu₀_ge : r ≤ dist (σ u₀) z := hu₀_E.2
    have hu₀_pos : 0 < u₀ := by
      refine lt_of_le_of_ne hu₀_icc.1 fun h0 => ?_
      have h0E : (0 : ℝ) ∈ E := h0 ▸ hu₀_E
      have hr_le0 : r ≤ dist (σ 0) z := h0E.2
      have hd0 : dist (σ 0) z = 0 := by simp [hσ0]
      linarith
    have hu₀_le_r : dist (σ u₀) z ≤ r := by
      by_contra hgt
      push Not at hgt
      have hcont_d : Continuous (fun t : ℝ => dist (σ t) z) :=
        hσ_lip.continuous.dist continuous_const
      obtain ⟨δ, hδ_pos, hδ⟩ :=
        Metric.mem_nhds_iff.mp (hcont_d.continuousAt.eventually (Ioi_mem_nhds hgt))
      let t' : ℝ := max 0 (u₀ - δ / 2)
      have ht'_lt : t' < u₀ := max_lt hu₀_pos (by linarith)
      have ht'_icc : t' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, ht'_lt.le.trans hu₀_icc.2⟩
      have ht'_dist : dist t' u₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr ht'_lt)]
        have : u₀ - δ / 2 ≤ t' := le_max_right _ _
        linarith
      have hr_lt_t' : r < dist (σ t') z := hδ (mem_ball.mpr ht'_dist)
      have ht'_E : t' ∈ E := ⟨ht'_icc, hr_lt_t'.le⟩
      exact not_lt_of_ge (csInf_le hE_bdd ht'_E) ht'_lt
    have hu₀_eq_r : ‖σ u₀ - z‖ = r := by
      rw [← dist_eq_norm]
      exact le_antisymm hu₀_le_r hu₀_ge
    have hsub_cl : ∀ t ∈ Icc 0 u₀, σ t ∈ closedBall z r := by
      intro t ht
      rw [mem_closedBall]
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact hu₀_le_r
      · by_contra hgt
        push Not at hgt
        have ht_E : t ∈ E := ⟨⟨ht.1, hlt.le.trans hu₀_icc.2⟩, hgt.le⟩
        exact not_lt_of_ge (csInf_le hE_bdd ht_E) hlt
    have h1 := ofReal_mul_norm_sub_le_gaugeLength_speedGauge (Ω := Ω) (m := m) (C_r := C_r)
      hσ_lip hu₀_icc hc_pos.le (fun t ht => (hcl_sub (σ t) (hsub_cl t ht)).2)
    rw [hσ0, hu₀_eq_r] at h1
    exact (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hz'_norm hc_pos.le)).trans h1

end SpeedAux

/-- [lem:speed] **Lemma 6.3, Part 1** (Euclidean Lipschitz regularity of Kobayashi geodesics).
Every `kobayashiDist Ω`-unit-speed distance geodesic `γ : [a, b] → Ω` on a bounded `ℂ`-convex
domain `Ω ⋐ ℂⁿ` (`n ≥ 1`) satisfying `(6.1)` is Euclidean Lipschitz on `[a, b]`. -/
theorem lem_6_3_lipschitz {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (a b : ℝ) (hab : a ≤ b) (γ : ℝ → Cn n)
    (hγ_mem : ∀ t ∈ Set.Icc a b, γ t ∈ Ω)
    (hγ_iso : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, kobayashiDist Ω (γ s) (γ t) = |s - t|) :
    ∃ K : ℝ≥0, LipschitzOnWith K γ (Set.Icc a b) := by
  have _ := hab
  let D₀ : ℝ := max (Metric.diam Ω) 1
  have hD₀_pos : 0 < D₀ := zero_lt_one.trans_le (le_max_right _ _)
  have hD₀_rpow_pos : 0 < D₀ ^ (1 / m) := Real.rpow_pos_of_pos hD₀_pos (1 / m)
  let w_min : ℝ := (4 * C_r * D₀ ^ (1 / m))⁻¹
  have hw_min_pos : 0 < w_min := by
    dsimp [w_min]
    positivity
  have hw_min_le : ∀ z ∈ Ω, w_min ≤ speedWeight Ω m C_r z := by
    intro z hz
    have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hc.isOpen hb hz
    have hbd_le : bdist Ω z ≤ D₀ :=
      (bdist_le_diam_of_isBounded hn hc.nonempty hb (subset_closure hz)).trans (le_max_left _ _)
    have hrpow_le : bdist Ω z ^ (1 / m) ≤ D₀ ^ (1 / m) :=
      Real.rpow_le_rpow (bdist_nonneg Ω z) hbd_le (by positivity)
    have hbd_rpow_pos : 0 < bdist Ω z ^ (1 / m) := Real.rpow_pos_of_pos hbd_pos (1 / m)
    exact inv_anti₀ (by positivity) (by linarith [mul_le_mul_of_nonneg_left hrpow_le (by positivity : 0 ≤ 4 * C_r)])
  have hdist_lower : ∀ x ∈ Ω, ∀ y ∈ Ω, w_min * ‖y - x‖ ≤ kobayashiDist Ω x y := by
    intro x hx y hy
    obtain ⟨hex_F, hle_kob⟩ :=
      integratedDist_speedGauge_le_kobayashiDist hn hb hc hmc hx hy
    refine (le_integratedDist_of_forall hex_F fun σ hσ => ?_).trans hle_kob
    rcases hσ with ⟨⟨K_σ, hσ_lip⟩, hσ0, hσ1, hσ_mem⟩
    have h1 := ofReal_mul_norm_sub_le_gaugeLength_speedGauge (Ω := Ω) (m := m) (C_r := C_r)
      hσ_lip ⟨zero_le_one, le_rfl⟩ hw_min_pos.le (fun t ht => hw_min_le (σ t) (hσ_mem t ht))
    rwa [hσ0, hσ1] at h1
  let K : ℝ≥0 := ⟨w_min⁻¹, inv_nonneg.mpr hw_min_pos.le⟩
  refine ⟨K, lipschitzOnWith_iff_dist_le_mul.mpr fun s hs t ht => ?_⟩
  have hle : w_min * ‖γ s - γ t‖ ≤ kobayashiDist Ω (γ t) (γ s) :=
    hdist_lower (γ t) (hγ_mem t ht) (γ s) (hγ_mem s hs)
  rw [hγ_iso t ht s hs, abs_sub_comm, ← Real.dist_eq, ← dist_eq_norm] at hle
  calc dist (γ s) (γ t)
      = w_min⁻¹ * (w_min * dist (γ s) (γ t)) := by
        rw [inv_mul_cancel_left₀ hw_min_pos.ne']
    _ ≤ w_min⁻¹ * dist s t := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hw_min_pos.le)
    _ = (K : ℝ) * dist s t := rfl

/-- [lem:speed] **Lemma 6.3, Part 2** (Almost-everywhere Euclidean speed bound `(6.8)`).
Every `kobayashiDist Ω`-unit-speed distance geodesic `γ : [a, b] → Ω` on a bounded `ℂ`-convex
domain `Ω ⋐ ℂⁿ` (`n ≥ 1`) satisfying `(6.1)` with constants `m ≥ 1` and `C_r > 0` satisfies
`‖deriv γ t‖ ≤ 4 * C_r * bdist Ω (γ t) ^ (1 / m)` for Lebesgue-almost every `t ∈ [a, b]`. -/
theorem lem_6_3_speed {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (a b : ℝ) (hab : a ≤ b) (γ : ℝ → Cn n)
    (hγ_mem : ∀ t ∈ Set.Icc a b, γ t ∈ Ω)
    (hγ_iso : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, kobayashiDist Ω (γ s) (γ t) = |s - t|) :
    ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc a b)),
      ‖deriv γ t‖ ≤ 4 * C_r * bdist Ω (γ t) ^ (1 / m) := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [Set.Icc_self, MeasureTheory.ae_restrict_iff' (measurableSet_singleton a)]
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume a] with t hne ht_mem
    exact False.elim (hne ht_mem)
  · have _ := hab_lt
    obtain ⟨K, hγ_lip_on⟩ :=
      lem_6_3_lipschitz hn Ω hb hc m C_r hm hCr hmc a b hab γ hγ_mem hγ_iso
    let clampIcc : ℝ → ℝ := fun t => max a (min t b)
    have hclamp_mem : ∀ t : ℝ, clampIcc t ∈ Set.Icc a b :=
      fun t => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hclamp_self : ∀ {t : ℝ}, t ∈ Set.Icc a b → clampIcc t = t := by
      intro t ht
      dsimp [clampIcc]
      rw [min_eq_left ht.2, max_eq_right ht.1]
    have hclamp_lip : LipschitzWith 1 clampIcc := by
      simpa [clampIcc] using (LipschitzWith.id.min (LipschitzWith.const b)).const_max a
    let γ_ext : ℝ → Cn n := fun t => γ (clampIcc t)
    have hγ_ext_lip : LipschitzWith K γ_ext := by
      intro s t
      calc edist (γ (clampIcc s)) (γ (clampIcc t))
          ≤ K * edist (clampIcc s) (clampIcc t) := hγ_lip_on (hclamp_mem s) (hclamp_mem t)
        _ ≤ K * (1 * edist s t) := by gcongr; exact hclamp_lip s t
        _ = K * edist s t := by rw [one_mul]
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [MeasureTheory.Measure.ae_ne MeasureTheory.volume a,
      MeasureTheory.Measure.ae_ne MeasureTheory.volume b,
      lipschitz_cnn_ae_differentiableAt hγ_ext_lip] with t hta htb hdiff_ext ht_icc
    have ht_ioo : t ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_ne ht_icc.1 hta.symm, lt_of_le_of_ne ht_icc.2 htb⟩
    have hγ_nhds : γ_ext =ᶠ[nhds t] γ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_ioo] with s hs
      exact congrArg γ (hclamp_self ⟨hs.1.le, hs.2.le⟩)
    have hγ_diff : DifferentiableAt ℝ γ t :=
      (hdiff_ext.hasDerivAt.congr_of_eventuallyEq hγ_nhds.symm).differentiableAt
    have hγ_deriv : HasDerivAt γ (deriv γ t) t := hγ_diff.hasDerivAt
    have hγt_mem : γ t ∈ Ω := hγ_mem t ht_icc
    let w₀ : ℝ := speedWeight Ω m C_r (γ t)
    have hw₀_pos : 0 < w₀ := speedWeight_pos hn hc.isOpen hb hCr hγt_mem
    have hc_bound : ∀ c : ℝ, 0 < c → c < w₀ → c * ‖deriv γ t‖ ≤ 1 := by
      intro c hc_pos hc_lt
      obtain ⟨r, hr_pos, hloc⟩ :=
        local_lower_bound_kobayashiDist hn hb hc hm hCr hmc hγt_mem hc_pos hc_lt
      have h_slope : Filter.Tendsto (fun s => c * ‖(s - t)⁻¹ • (γ s - γ t)‖)
          (nhdsWithin t (Set.Ioi t)) (nhds (c * ‖deriv γ t‖)) := by
        have h1 := hγ_deriv
        rw [hasDerivAt_iff_tendsto_slope] at h1
        exact ((continuous_norm.continuousAt.tendsto.comp h1).mono_left
          (nhdsGT_le_nhdsNE t)).const_mul c
      refine le_of_tendsto h_slope ?_
      have hev_ioo : ∀ᶠ s in nhdsWithin t (Set.Ioi t), s ∈ Set.Ioo a b :=
        mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ht_ioo)
      have hev_ball : ∀ᶠ s in nhdsWithin t (Set.Ioi t), γ s ∈ Metric.ball (γ t) r :=
        mem_nhdsWithin_of_mem_nhds
          (hγ_diff.continuousAt.eventually (Metric.ball_mem_nhds (γ t) hr_pos))
      filter_upwards [self_mem_nhdsWithin, hev_ioo, hev_ball] with s (hs_gt : t < s) hs_ioo hs_ball
      have hst_pos : 0 < s - t := sub_pos.mpr hs_gt
      have hs_icc : s ∈ Set.Icc a b := ⟨hs_ioo.1.le, hs_ioo.2.le⟩
      calc c * ‖(s - t)⁻¹ • (γ s - γ t)‖
          = (s - t)⁻¹ * (c * ‖γ s - γ t‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hst_pos]
            ring
        _ ≤ (s - t)⁻¹ * kobayashiDist Ω (γ t) (γ s) :=
            mul_le_mul_of_nonneg_left (hloc (γ s) hs_ball) (inv_nonneg.mpr hst_pos.le)
        _ = (s - t)⁻¹ * |t - s| := by rw [hγ_iso t ht_icc s hs_icc]
        _ = (s - t)⁻¹ * (s - t) := by rw [abs_sub_comm, abs_of_pos hst_pos]
        _ = 1 := inv_mul_cancel₀ hst_pos.ne'
    have hw₀_mul_le : w₀ * ‖deriv γ t‖ ≤ 1 := by
      by_contra! hgt
      have hv_pos : 0 < ‖deriv γ t‖ := by
        by_contra! hv_np
        have hv0 : ‖deriv γ t‖ = 0 := le_antisymm hv_np (norm_nonneg _)
        rw [hv0, mul_zero] at hgt
        linarith
      have hdiv_lt : 1 / ‖deriv γ t‖ < w₀ := (div_lt_iff₀ hv_pos).mpr hgt
      let c : ℝ := (1 / ‖deriv γ t‖ + w₀) / 2
      have hc_pos : 0 < c := by
        have : 0 < 1 / ‖deriv γ t‖ := div_pos one_pos hv_pos
        dsimp [c]; linarith
      have hc_lt : c < w₀ := by dsimp [c]; linarith
      have hc_gt : 1 / ‖deriv γ t‖ < c := by dsimp [c]; linarith
      have h1 : 1 < c * ‖deriv γ t‖ := (div_lt_iff₀ hv_pos).mp hc_gt
      linarith [hc_bound c hc_pos hc_lt]
    have hbd_pos : 0 < bdist Ω (γ t) := bdist_pos_of_isBounded hn hc.isOpen hb hγt_mem
    have hrpow_pos : 0 < bdist Ω (γ t) ^ (1 / m) := Real.rpow_pos_of_pos hbd_pos (1 / m)
    have hdenom_pos : 0 < 4 * C_r * bdist Ω (γ t) ^ (1 / m) := by positivity
    have hle := (inv_mul_le_iff₀ hdenom_pos).mp hw₀_mul_le
    rwa [mul_one] at hle

/-- [lem:speed] **Lemma 6.3** (Euclidean speed of Kobayashi geodesics). Let `Ω ⋐ ℂⁿ` (`n ≥ 1`) be
a bounded `ℂ`-convex domain satisfying the global `m`-`ℂ`-convexity estimate `(6.1)`, namely
`dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m)` for all `z ∈ Ω` and `v ≠ 0`, with `m ≥ 1` and
`C_r > 0`. Every `kobayashiDist Ω`-unit-speed distance geodesic `γ : [a, b] → Ω` (`a ≤ b`) is
Euclidean Lipschitz on `[a, b]` and satisfies
`‖deriv γ t‖ ≤ 4 * C_r * bdist Ω (γ t) ^ (1 / m)` for Lebesgue-almost every `t ∈ [a, b]`.

Encoding notes:
- Constant dependency: `m ≥ 1` and `C_r > 0` from `(6.1)` are fixed as inputs before `a, b, γ`,
 so the factor `4 * C_r` in the speed bound uses the exact constant `C_r` of `(6.1)`.
- Multi-part split: conjunction of `lem_6_3_lipschitz` and `lem_6_3_speed`. -/
theorem lem_6_3 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (a b : ℝ) (hab : a ≤ b) (γ : ℝ → Cn n)
    (hγ_mem : ∀ t ∈ Set.Icc a b, γ t ∈ Ω)
    (hγ_iso : ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b, kobayashiDist Ω (γ s) (γ t) = |s - t|) :
    (∃ K : ℝ≥0, LipschitzOnWith K γ (Set.Icc a b)) ∧
    (∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc a b)),
      ‖deriv γ t‖ ≤ 4 * C_r * bdist Ω (γ t) ^ (1 / m)) :=
  ⟨lem_6_3_lipschitz hn Ω hb hc m C_r hm hCr hmc a b hab γ hγ_mem hγ_iso,
   lem_6_3_speed hn Ω hb hc m C_r hm hCr hmc a b hab γ hγ_mem hγ_iso⟩

end CConvexGromov.Paper
