import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Paper.S06.Lem_6_3
import CConvexGromov.Paper.S02.Lem_2_4

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 6.6: Euclidean geodesic length and upper Gromov-product estimate

Paper reference: Section 6.3.1, Lemma 6.6 (`[lem:length]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov

section LengthAux

open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### 1D Lipschitz FTC and Euclidean Displacement Bound -/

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

/-- Euclidean displacement along a curve `γ` that is Lipschitz on `[a, b]` is bounded above by the
Bochner integral `∫ t in Icc a b, ‖deriv γ t‖`. -/
private lemma norm_sub_le_integral_norm_deriv_Icc {n : ℕ} {γ : ℝ → Cn n} {K : ℝ≥0}
    {a b : ℝ} (hab : a ≤ b) (hγ : LipschitzOnWith K γ (Icc a b)) :
    ‖γ b - γ a‖ ≤ ∫ t in Icc a b, ‖deriv γ t‖ := by
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · rw [sub_self, norm_zero]
    exact setIntegral_nonneg measurableSet_Icc (fun _ _ => norm_nonneg _)
  · have _ := hab_lt
    let clampIcc : ℝ → ℝ := fun t => max a (min t b)
    have hclamp_mem : ∀ t : ℝ, clampIcc t ∈ Icc a b :=
      fun t => ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hclamp_self : ∀ {t : ℝ}, t ∈ Icc a b → clampIcc t = t := by
      intro t ht
      dsimp [clampIcc]
      rw [min_eq_left ht.2, max_eq_right ht.1]
    have hclamp_lip : LipschitzWith 1 clampIcc := by
      simpa [clampIcc] using (LipschitzWith.id.min (LipschitzWith.const b)).const_max a
    let σ : ℝ → Cn n := fun t => γ (clampIcc t)
    have hσ_lip : LipschitzWith K σ := by
      intro s t
      calc edist (γ (clampIcc s)) (γ (clampIcc t))
          ≤ K * edist (clampIcc s) (clampIcc t) := hγ (hclamp_mem s) (hclamp_mem t)
        _ ≤ K * (1 * edist s t) := by gcongr; exact hclamp_lip s t
        _ = K * edist s t := by rw [one_mul]
    have h_ae_eq :
        (fun t => ‖deriv σ t‖) =ᵐ[volume.restrict (Icc a b)] (fun t => ‖deriv γ t‖) := by
      rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [Measure.ae_ne volume a, Measure.ae_ne volume b] with t hta htb ht_icc
      have ht_ioo : t ∈ Ioo a b :=
        ⟨lt_of_le_of_ne ht_icc.1 hta.symm, lt_of_le_of_ne ht_icc.2 htb⟩
      have h_nhds : σ =ᶠ[𝓝 t] γ := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_ioo] with s hs
        exact congrArg γ (hclamp_self ⟨hs.1.le, hs.2.le⟩)
      exact congrArg norm h_nhds.deriv_eq
    have hK_Icc : IsCompact (Icc a b) := isCompact_Icc
    have hint_c : IntegrableOn (fun _ : ℝ => (K : ℝ)) (Icc a b) volume :=
      integrableOn_const hK_Icc.measure_lt_top.ne
    have h_int_σ : IntegrableOn (fun t => ‖deriv σ t‖) (Icc a b) volume :=
      hint_c.mono' (aestronglyMeasurable_deriv σ _).norm
        (Eventually.of_forall fun t => by
          rw [Real.norm_of_nonneg (norm_nonneg _)]
          exact norm_deriv_le_of_lipschitzWith hσ_lip t)
    have h_lint :
        ∫⁻ t in Icc a b, ENNReal.ofReal ‖deriv σ t‖ =
          ENNReal.ofReal (∫ t in Icc a b, ‖deriv σ t‖) :=
      (ofReal_integral_eq_lintegral_ofReal h_int_σ
        (Eventually.of_forall fun _ => norm_nonneg _)).symm
    have h_int_nn : 0 ≤ ∫ t in Icc a b, ‖deriv σ t‖ :=
      setIntegral_nonneg measurableSet_Icc (fun _ _ => norm_nonneg _)
    have h_le :
        ENNReal.ofReal ‖σ b - σ a‖ ≤ ENNReal.ofReal (∫ t in Icc a b, ‖deriv σ t‖) :=
      h_lint ▸ ofReal_norm_sub_le_lintegral_norm_deriv_Icc hσ_lip hab
    have h_real : ‖σ b - σ a‖ ≤ ∫ t in Icc a b, ‖deriv σ t‖ :=
      (ENNReal.ofReal_le_ofReal_iff h_int_nn).mp h_le
    have hσa : σ a = γ a := congrArg γ (hclamp_self ⟨le_rfl, hab⟩)
    have hσb : σ b = γ b := congrArg γ (hclamp_self ⟨hab, le_rfl⟩)
    rw [← hσa, ← hσb, ← integral_congr_ae h_ae_eq]
    exact h_real

/-! ### Exponential Integral and Geodesic Growth Helpers -/

private lemma integral_exp_neg_abs_div_le (a b t₀ c : ℝ) (hab : a ≤ b) (hc : 0 < c) :
    (∫ t in Icc a b, Real.exp (-|t - t₀| / c)) ≤ 2 * c := by
  have _ := hab
  let f : ℝ → ℝ := fun t => Real.exp (-|t - t₀| / c)
  have hf_cont : Continuous f :=
    Real.continuous_exp.comp (((continuous_id.sub continuous_const).abs.neg).div_const c)
  let u : ℝ := min a t₀
  let v : ℝ := max b t₀
  have hu_le : u ≤ t₀ := min_le_right a t₀
  have hv_ge : t₀ ≤ v := le_max_right b t₀
  have huv : u ≤ v := hu_le.trans hv_ge
  have hsub : Icc a b ⊆ Icc u v := Icc_subset_Icc (min_le_left a t₀) (le_max_left b t₀)
  have h_mono : (∫ t in Icc a b, f t) ≤ ∫ t in Icc u v, f t :=
    setIntegral_mono_set hf_cont.integrableOn_Icc
      (Eventually.of_forall fun _ => (Real.exp_pos _).le) hsub.eventuallyLE
  have h_split : (∫ t in Icc u v, f t) = (∫ t in u..t₀, f t) + (∫ t in t₀..v, f t) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le huv]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hf_cont.intervalIntegrable u t₀) (hf_cont.intervalIntegrable t₀ v)).symm
  have h_left : (∫ t in u..t₀, f t) ≤ c := by
    have h_congr : ∫ t in u..t₀, f t = ∫ t in u..t₀, Real.exp ((t - t₀) / c) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hu_le] at ht
      dsimp [f]
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), neg_neg]
    let F₁ : ℝ → ℝ := fun t => c * Real.exp ((t - t₀) / c)
    have hF₁_deriv : ∀ t ∈ Set.uIcc u t₀, HasDerivAt F₁ (Real.exp ((t - t₀) / c)) t := by
      intro t _
      let φ₁ : ℝ → ℝ := fun s => (s - t₀) / c
      have h1 : HasDerivAt φ₁ (1 / c) t :=
        ((hasDerivAt_id t).sub_const t₀).div_const c
      have h2 : HasDerivAt (Real.exp ∘ φ₁) (Real.exp (φ₁ t) * (1 / c)) t :=
        (Real.hasDerivAt_exp (φ₁ t)).comp t h1
      have h3 : HasDerivAt F₁ (c * (Real.exp ((t - t₀) / c) * (1 / c))) t :=
        h2.const_mul c
      have hsimp : c * (Real.exp ((t - t₀) / c) * (1 / c)) = Real.exp ((t - t₀) / c) := by
        field_simp [hc.ne']
      rwa [hsimp] at h3
    have h_cont₁ : Continuous (fun t : ℝ => Real.exp ((t - t₀) / c)) :=
      Real.continuous_exp.comp (((continuous_id.sub continuous_const)).div_const c)
    have h_ftc₁ := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₁_deriv
      (h_cont₁.intervalIntegrable u t₀)
    rw [h_congr, h_ftc₁]
    dsimp [F₁]
    rw [sub_self, zero_div, Real.exp_zero, mul_one]
    have hpos : 0 ≤ c * Real.exp ((u - t₀) / c) := by positivity
    linarith
  have h_right : (∫ t in t₀..v, f t) ≤ c := by
    have h_congr : ∫ t in t₀..v, f t = ∫ t in t₀..v, Real.exp (-(t - t₀) / c) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hv_ge] at ht
      dsimp [f]
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
    let F₂ : ℝ → ℝ := fun t => -c * Real.exp (-(t - t₀) / c)
    have hF₂_deriv : ∀ t ∈ Set.uIcc t₀ v, HasDerivAt F₂ (Real.exp (-(t - t₀) / c)) t := by
      intro t _
      let φ₂ : ℝ → ℝ := fun s => -(s - t₀) / c
      have h1 : HasDerivAt φ₂ (-1 / c) t := by
        simpa [φ₂, neg_div] using (((hasDerivAt_id t).sub_const t₀).neg).div_const c
      have h2 : HasDerivAt (Real.exp ∘ φ₂) (Real.exp (φ₂ t) * (-1 / c)) t :=
        (Real.hasDerivAt_exp (φ₂ t)).comp t h1
      have h3 : HasDerivAt F₂ (-c * (Real.exp (-(t - t₀) / c) * (-1 / c))) t :=
        h2.const_mul (-c)
      have hsimp : -c * (Real.exp (-(t - t₀) / c) * (-1 / c)) = Real.exp (-(t - t₀) / c) := by
        field_simp [hc.ne']
      rwa [hsimp] at h3
    have h_cont₂ : Continuous (fun t : ℝ => Real.exp (-(t - t₀) / c)) :=
      Real.continuous_exp.comp ((((continuous_id.sub continuous_const)).neg).div_const c)
    have h_ftc₂ := intervalIntegral.integral_eq_sub_of_hasDerivAt hF₂_deriv
      (h_cont₂.intervalIntegrable t₀ v)
    rw [h_congr, h_ftc₂]
    dsimp [F₂]
    rw [sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
    have hpos : 0 ≤ c * Real.exp (-(v - t₀) / c) := by positivity
    linarith
  linarith

private lemma gromovProduct_add_abs_le_dist_geodesic {α : Type*} {d : α → α → ℝ} {S : Set α}
    (hm : IsMetricOn d S) {o x y : α} (ho : o ∈ S) (hx : x ∈ S) (hy : y ∈ S)
    {γ : ℝ → α} (hγ : IsGeodesicSegmentFor d S γ x y)
    {t : ℝ} (ht : t ∈ Icc 0 (d x y)) :
    gromovProductAt d o x y + |t - (d o x - d o y + d x y) / 2| ≤ d o (γ t) := by
  have hγt : γ t ∈ S := hγ.2.2.1 t ht
  have h1 : d o x ≤ d o (γ t) + t := by
    calc d o x ≤ d o (γ t) + d (γ t) x := hm.triangle ho hγt hx
      _ = d o (γ t) + d x (γ t) := by rw [hm.symm hγt hx]
      _ = d o (γ t) + t := by rw [hγ.dist_start ht]
  have h2 : d o y ≤ d o (γ t) + (d x y - t) := by
    calc d o y ≤ d o (γ t) + d (γ t) y := hm.triangle ho hγt hy
      _ = d o (γ t) + (d x y - t) := by rw [hγ.dist_end ht]
  unfold gromovProductAt
  rcases le_total t ((d o x - d o y + d x y) / 2) with hle | hge
  · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)]
    linarith

private lemma bdist_rpow_le_of_log_upper {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {m R A B : ℝ} (hm : 1 ≤ m) (hR_pos : 0 < R) (hB : 0 < B)
    {d_oz : ℝ} {z : Cn n} (hz : z ∈ Ω)
    (hlog_z : d_oz ≤ A + B * Real.log (R / bdist Ω z)) :
    bdist Ω z ^ (1 / m) ≤
      (R * Real.exp (A / B)) ^ (1 / m) * Real.exp (-d_oz / (B * m)) := by
  have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have _ := hm_pos
  have hdiv_pos : 0 < R / bdist Ω z := div_pos hR_pos hbd_pos
  have hlog_ge : (d_oz - A) / B ≤ Real.log (R / bdist Ω z) := by
    rw [div_le_iff₀ hB]
    linarith
  have hexp_le : Real.exp ((d_oz - A) / B) ≤ R / bdist Ω z := by
    simpa [Real.exp_log hdiv_pos] using Real.exp_le_exp.mpr hlog_ge
  have hmul_le : Real.exp ((d_oz - A) / B) * bdist Ω z ≤ R :=
    (le_div_iff₀ hbd_pos).mp hexp_le
  have hbd_le : bdist Ω z ≤ (R * Real.exp (A / B)) * Real.exp (-d_oz / B) := by
    have h1 := mul_le_mul_of_nonneg_left hmul_le (Real.exp_pos (-((d_oz - A) / B))).le
    have h_lhs : Real.exp (-((d_oz - A) / B)) * (Real.exp ((d_oz - A) / B) * bdist Ω z) =
        bdist Ω z := by
      have h_arg0 : -((d_oz - A) / B) + (d_oz - A) / B = 0 := by ring
      rw [← mul_assoc, ← Real.exp_add, h_arg0, Real.exp_zero, one_mul]
    have h_rhs : Real.exp (-((d_oz - A) / B)) * R =
        (R * Real.exp (A / B)) * Real.exp (-d_oz / B) := by
      have h_arg : -((d_oz - A) / B) = A / B + (-d_oz / B) := by ring
      rw [h_arg, Real.exp_add]
      ring
    linarith
  have hbase_pos : 0 < R * Real.exp (A / B) := mul_pos hR_pos (Real.exp_pos _)
  calc bdist Ω z ^ (1 / m)
      ≤ ((R * Real.exp (A / B)) * Real.exp (-d_oz / B)) ^ (1 / m) :=
        Real.rpow_le_rpow hbd_pos.le hbd_le (by positivity)
    _ = (R * Real.exp (A / B)) ^ (1 / m) * (Real.exp (-d_oz / B)) ^ (1 / m) :=
        Real.mul_rpow hbase_pos.le (Real.exp_pos _).le
    _ = (R * Real.exp (A / B)) ^ (1 / m) * Real.exp (-d_oz / (B * m)) := by
        congr 1
        rw [Real.rpow_def_of_pos (Real.exp_pos (-d_oz / B)) (1 / m), Real.log_exp]
        congr 1
        ring

end LengthAux

/-- [lem:length] **Lemma 6.6, Part 1** (Exponential decay of Euclidean geodesic length `(6.11)`).
Let `Ω ⋐ ℂⁿ` (`n ≥ 1`) be a bounded `ℂ`-convex domain satisfying `(6.1)` with `m ≥ 1` and
`C_r > 0`, fix `o ∈ Ω` and `R > max 1 (3 * Metric.diam Ω)`, and suppose `A ≥ 0` and `B > 0`
satisfy `(6.3)`. Then there exists `C₂ > 0` such that every `kobayashiDist Ω`-geodesic segment `γ`
from `x ∈ Ω` to `y ∈ Ω` satisfies
`∫ t in [0, kobayashiDist Ω x y], ‖deriv γ t‖ ≤ C₂ * exp (-(x | y)_o / (B * m))`. -/
theorem lem_6_6_length {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (o : Cn n) (ho : o ∈ Ω) (R A B : ℝ)
    (hR : max 1 (3 * Metric.diam Ω) < R) (hA : 0 ≤ A) (hB : 0 < B)
    (hlog : ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) :
    ∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ γ : ℝ → Cn n,
        IsGeodesicSegmentFor (kobayashiDist Ω) Ω γ x y →
          (∫ t in Set.Icc 0 (kobayashiDist Ω x y), ‖deriv γ t‖) ≤
            C₂ * Real.exp (-gromovProductAt (kobayashiDist Ω) o x y / (B * m)) := by
  have _ := hA
  have hR_pos : 0 < R := (zero_lt_one.trans_le (le_max_left 1 (3 * Metric.diam Ω))).trans hR
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hBm_pos : 0 < B * m := mul_pos hB hm_pos
  have hm_kob : IsMetricOn (kobayashiDist Ω) Ω := (lem_2_4_2 Ω hb hc).2.1
  let K_base : ℝ := 4 * C_r * (R * Real.exp (A / B)) ^ (1 / m)
  have hK_base_pos : 0 < K_base := by
    have hRE_pos : 0 < R * Real.exp (A / B) := mul_pos hR_pos (Real.exp_pos _)
    exact mul_pos (mul_pos (by norm_num) hCr) (Real.rpow_pos_of_pos hRE_pos (1 / m))
  let C₂ : ℝ := 2 * (B * m) * K_base
  refine ⟨C₂, mul_pos (mul_pos (by norm_num) hBm_pos) hK_base_pos, ?_⟩
  intro x hx y hy γ hγ
  set ℓ : ℝ := kobayashiDist Ω x y
  have hℓ_nn : 0 ≤ ℓ := hm_kob.nonneg hx hy
  set P : ℝ := gromovProductAt (kobayashiDist Ω) o x y
  set t₀ : ℝ := (kobayashiDist Ω o x - kobayashiDist Ω o y + ℓ) / 2
  let M : ℝ := K_base * Real.exp (-P / (B * m))
  have hM_nn : 0 ≤ M := mul_nonneg hK_base_pos.le (Real.exp_pos _).le
  have hspeed : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 ℓ)),
      ‖deriv γ t‖ ≤ 4 * C_r * bdist Ω (γ t) ^ (1 / m) :=
    lem_6_3_speed hn Ω hb hc m C_r hm hCr hmc 0 ℓ hℓ_nn γ hγ.2.2.1 hγ.2.2.2
  have hae_bound : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 ℓ)),
      ‖deriv γ t‖ ≤ M * Real.exp (-|t - t₀| / (B * m)) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc] at hspeed ⊢
    filter_upwards [hspeed] with t ht_sp ht_mem
    have hγt_mem : γ t ∈ Ω := hγ.2.2.1 t ht_mem
    have hbd_rpow : bdist Ω (γ t) ^ (1 / m) ≤
        (R * Real.exp (A / B)) ^ (1 / m) * Real.exp (-kobayashiDist Ω o (γ t) / (B * m)) :=
      bdist_rpow_le_of_log_upper hn hc.isOpen hb hm hR_pos hB hγt_mem (hlog (γ t) hγt_mem)
    have hdist_lo : P + |t - t₀| ≤ kobayashiDist Ω o (γ t) :=
      gromovProduct_add_abs_le_dist_geodesic hm_kob ho hx hy hγ ht_mem
    have hexp_le : Real.exp (-kobayashiDist Ω o (γ t) / (B * m)) ≤
        Real.exp (-P / (B * m)) * Real.exp (-|t - t₀| / (B * m)) := by
      rw [← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have hdiv : -(P + |t - t₀|) / (B * m) = -P / (B * m) + -|t - t₀| / (B * m) := by ring
      rw [← hdiv]
      exact div_le_div_of_nonneg_right (neg_le_neg hdist_lo) hBm_pos.le
    calc ‖deriv γ t‖
        ≤ 4 * C_r * bdist Ω (γ t) ^ (1 / m) := ht_sp ht_mem
      _ ≤ 4 * C_r * ((R * Real.exp (A / B)) ^ (1 / m) *
            Real.exp (-kobayashiDist Ω o (γ t) / (B * m))) :=
          mul_le_mul_of_nonneg_left hbd_rpow (by positivity)
      _ ≤ 4 * C_r * ((R * Real.exp (A / B)) ^ (1 / m) *
            (Real.exp (-P / (B * m)) * Real.exp (-|t - t₀| / (B * m)))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hexp_le (by positivity)) (by positivity)
      _ = M * Real.exp (-|t - t₀| / (B * m)) := by dsimp [M, K_base]; ring
  have hg_cont : Continuous (fun t : ℝ => M * Real.exp (-|t - t₀| / (B * m))) :=
    continuous_const.mul
      (Real.continuous_exp.comp (((continuous_id.sub continuous_const).abs.neg).div_const (B * m)))
  have hint_rhs : MeasureTheory.IntegrableOn
      (fun t : ℝ => M * Real.exp (-|t - t₀| / (B * m))) (Set.Icc 0 ℓ) MeasureTheory.volume :=
    hg_cont.integrableOn_Icc
  have hint_lhs :
      MeasureTheory.IntegrableOn (fun t : ℝ => ‖deriv γ t‖) (Set.Icc 0 ℓ) MeasureTheory.volume := by
    refine hint_rhs.mono' (aestronglyMeasurable_deriv γ _).norm ?_
    filter_upwards [hae_bound] with t ht
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact ht
  calc (∫ t in Set.Icc 0 ℓ, ‖deriv γ t‖)
      ≤ ∫ t in Set.Icc 0 ℓ, M * Real.exp (-|t - t₀| / (B * m)) :=
        MeasureTheory.integral_mono_ae hint_lhs hint_rhs hae_bound
    _ = M * ∫ t in Set.Icc 0 ℓ, Real.exp (-|t - t₀| / (B * m)) :=
        MeasureTheory.integral_const_mul M _
    _ ≤ M * (2 * (B * m)) :=
        mul_le_mul_of_nonneg_left (integral_exp_neg_abs_div_le 0 ℓ t₀ (B * m) hℓ_nn hBm_pos) hM_nn
    _ = C₂ * Real.exp (-P / (B * m)) := by dsimp [M, C₂]; ring

/-- [lem:length] **Lemma 6.6, Part 2** (Upper Gromov-product bound `(6.12)`).
Under the hypotheses of Lemma 6.6, there exists `C₃ ≥ 0` such that
`gromovProductAt (kobayashiDist Ω) o x y ≤ B * m * log (R / boundarySep Ω x y) + C₃`
for all `x, y ∈ Ω`. -/
theorem lem_6_6_upper {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (o : Cn n) (ho : o ∈ Ω) (R A B : ℝ)
    (hR : max 1 (3 * Metric.diam Ω) < R) (hA : 0 ≤ A) (hB : 0 < B)
    (hlog : ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        gromovProductAt (kobayashiDist Ω) o x y ≤
          B * m * Real.log (R / boundarySep Ω x y) + C₃ := by
  obtain ⟨C₂, hC₂_pos, hlen⟩ :=
    lem_6_6_length hn Ω hb hc m C_r hm hCr hmc o ho R A B hR hA hB hlog
  have hgeo : IsGeodesicFor (kobayashiDist Ω) Ω := (lem_2_4_2 Ω hb hc).2
  have hm_kob : IsMetricOn (kobayashiDist Ω) Ω := hgeo.1
  have hR_pos : 0 < R := (zero_lt_one.trans_le (le_max_left 1 (3 * Metric.diam Ω))).trans hR
  have hR_gt_diam : Metric.diam Ω < R := by
    have hdiam_nn : 0 ≤ Metric.diam Ω := Metric.diam_nonneg
    have hR3 : 3 * Metric.diam Ω < R := (le_max_right 1 (3 * Metric.diam Ω)).trans_lt hR
    linarith
  have hm_pos : 0 < m := zero_lt_one.trans_le hm
  have hBm_pos : 0 < B * m := mul_pos hB hm_pos
  let C₃ : ℝ := max (A + B * m * Real.log 3) (B * m * Real.log 3 + B * m * Real.log (C₂ / R))
  have hC₃_nn : 0 ≤ C₃ := by
    have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h1 : 0 ≤ A + B * m * Real.log 3 := add_nonneg hA (mul_nonneg hBm_pos.le hlog3_nn)
    exact h1.trans (le_max_left _ _)
  refine ⟨C₃, hC₃_nn, fun x hx y hy => ?_⟩
  have hbx_pos : 0 < bdist Ω x := bdist_pos_of_isBounded hn hc.isOpen hb hx
  have hby_pos : 0 < bdist Ω y := bdist_pos_of_isBounded hn hc.isOpen hb hy
  have hsep_pos : 0 < boundarySep Ω x y := by
    unfold boundarySep
    linarith [norm_nonneg (x - y)]
  have h_pt : ∀ z ∈ Ω, kobayashiDist Ω o z ≤ B * m * Real.log (R / bdist Ω z) + A := by
    intro z hz
    have hbz_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hc.isOpen hb hz
    have hbz_le : bdist Ω z ≤ Metric.diam Ω :=
      bdist_le_diam_of_isBounded hn ⟨z, hz⟩ hb (subset_closure hz)
    have hbz_lt_R : bdist Ω z < R := hbz_le.trans_lt hR_gt_diam
    have hlog_nn : 0 ≤ Real.log (R / bdist Ω z) :=
      Real.log_nonneg ((le_div_iff₀ hbz_pos).mpr (by linarith))
    have hB_le_Bm : B ≤ B * m := le_mul_of_one_le_right hB.le hm
    calc kobayashiDist Ω o z
        ≤ A + B * Real.log (R / bdist Ω z) := hlog z hz
      _ ≤ A + (B * m) * Real.log (R / bdist Ω z) :=
          add_le_add_right (mul_le_mul_of_nonneg_right hB_le_Bm hlog_nn) A
      _ = B * m * Real.log (R / bdist Ω z) + A := add_comm _ _
  have h_log_mono : ∀ t : ℝ, 0 < t → boundarySep Ω x y ≤ 3 * t →
      Real.log (R / t) ≤ Real.log (R / boundarySep Ω x y) + Real.log 3 := by
    intro t ht_pos hsep_le
    have hRt_pos : 0 < R / t := div_pos hR_pos ht_pos
    have hRsep_pos : 0 < R / boundarySep Ω x y := div_pos hR_pos hsep_pos
    have hdiv_le : R / t ≤ (R / boundarySep Ω x y) * 3 := by
      rw [div_le_iff₀ ht_pos]
      have heq : (R / boundarySep Ω x y) * 3 * t = (R * (3 * t)) / boundarySep Ω x y := by ring
      rw [heq, le_div_iff₀ hsep_pos]
      exact mul_le_mul_of_nonneg_left hsep_le hR_pos.le
    calc Real.log (R / t)
        ≤ Real.log ((R / boundarySep Ω x y) * 3) := Real.log_le_log hRt_pos hdiv_le
      _ = Real.log (R / boundarySep Ω x y) + Real.log 3 :=
          Real.log_mul hRsep_pos.ne' (by norm_num)
  set P : ℝ := gromovProductAt (kobayashiDist Ω) o x y
  have hP_min : P ≤ min (kobayashiDist Ω o x) (kobayashiDist Ω o y) :=
    gromovProductAt_le_min hm_kob ho hx hy
  rcases le_total (max (bdist Ω x) (bdist Ω y)) ‖x - y‖ with hnorm_max | hbdist_max
  · have hbx_le_norm : bdist Ω x ≤ ‖x - y‖ := (le_max_left _ _).trans hnorm_max
    have hby_le_norm : bdist Ω y ≤ ‖x - y‖ := (le_max_right _ _).trans hnorm_max
    have hnorm_pos : 0 < ‖x - y‖ := hbx_pos.trans_le hbx_le_norm
    have hsep_le : boundarySep Ω x y ≤ 3 * ‖x - y‖ := by
      unfold boundarySep
      linarith
    obtain ⟨γ, hγ⟩ := hgeo.2 x hx y hy
    set ℓ : ℝ := kobayashiDist Ω x y
    have hℓ_nn : 0 ≤ ℓ := hm_kob.nonneg hx hy
    obtain ⟨K, hγ_lip⟩ :=
      lem_6_3_lipschitz hn Ω hb hc m C_r hm hCr hmc 0 ℓ hℓ_nn γ hγ.2.2.1 hγ.2.2.2
    have hnorm_le_int : ‖x - y‖ ≤ ∫ t in Set.Icc 0 ℓ, ‖deriv γ t‖ := by
      rw [norm_sub_rev, ← hγ.1, ← hγ.2.1]
      exact norm_sub_le_integral_norm_deriv_Icc hℓ_nn hγ_lip
    have hnorm_le_exp : ‖x - y‖ ≤ C₂ * Real.exp (-P / (B * m)) :=
      hnorm_le_int.trans (hlen x hx y hy γ hγ)
    have hmul : Real.exp (P / (B * m)) * ‖x - y‖ ≤ C₂ := by
      calc Real.exp (P / (B * m)) * ‖x - y‖
          ≤ Real.exp (P / (B * m)) * (C₂ * Real.exp (-P / (B * m))) :=
            mul_le_mul_of_nonneg_left hnorm_le_exp (Real.exp_pos _).le
        _ = C₂ * (Real.exp (P / (B * m)) * Real.exp (-P / (B * m))) := by ring
        _ = C₂ := by
            rw [← Real.exp_add]
            have h0 : P / (B * m) + (-P / (B * m)) = 0 := by ring
            rw [h0, Real.exp_zero, mul_one]
    have hexp_le : Real.exp (P / (B * m)) ≤ C₂ / ‖x - y‖ := (le_div_iff₀ hnorm_pos).mpr hmul
    have hdiv_P_le : P / (B * m) ≤ Real.log (R / ‖x - y‖) + Real.log (C₂ / R) := by
      have h1 := Real.log_le_log (Real.exp_pos (P / (B * m))) hexp_le
      rw [Real.log_exp] at h1
      have heq : C₂ / ‖x - y‖ = (R / ‖x - y‖) * (C₂ / R) := by field_simp [hR_pos.ne']
      rwa [heq, Real.log_mul (div_pos hR_pos hnorm_pos).ne' (div_pos hC₂_pos hR_pos).ne'] at h1
    have hP_le : P ≤ B * m * Real.log (R / ‖x - y‖) + B * m * Real.log (C₂ / R) := by
      have h1 : P ≤ (Real.log (R / ‖x - y‖) + Real.log (C₂ / R)) * (B * m) :=
        (div_le_iff₀ hBm_pos).mp hdiv_P_le
      linarith
    have hlog_step := h_log_mono ‖x - y‖ hnorm_pos hsep_le
    calc P
        ≤ B * m * Real.log (R / ‖x - y‖) + B * m * Real.log (C₂ / R) := hP_le
      _ ≤ B * m * (Real.log (R / boundarySep Ω x y) + Real.log 3) + B * m * Real.log (C₂ / R) :=
          add_le_add_left (mul_le_mul_of_nonneg_left hlog_step hBm_pos.le) _
      _ = B * m * Real.log (R / boundarySep Ω x y) +
            (B * m * Real.log 3 + B * m * Real.log (C₂ / R)) := by ring
      _ ≤ B * m * Real.log (R / boundarySep Ω x y) + C₃ :=
          add_le_add_right (le_max_right _ _) _
  · rcases le_total (bdist Ω y) (bdist Ω x) with hby_le_bx | hbx_le_by
    · have hnorm_le_bx : ‖x - y‖ ≤ bdist Ω x := by
        rwa [max_eq_left hby_le_bx] at hbdist_max
      have hsep_le : boundarySep Ω x y ≤ 3 * bdist Ω x := by
        unfold boundarySep
        linarith
      have hlog_step := h_log_mono (bdist Ω x) hbx_pos hsep_le
      calc P
          ≤ kobayashiDist Ω o x := hP_min.trans (min_le_left _ _)
        _ ≤ B * m * Real.log (R / bdist Ω x) + A := h_pt x hx
        _ ≤ B * m * (Real.log (R / boundarySep Ω x y) + Real.log 3) + A :=
            add_le_add_left (mul_le_mul_of_nonneg_left hlog_step hBm_pos.le) A
        _ = B * m * Real.log (R / boundarySep Ω x y) + (A + B * m * Real.log 3) := by ring
        _ ≤ B * m * Real.log (R / boundarySep Ω x y) + C₃ :=
            add_le_add_right (le_max_left _ _) _
    · have hnorm_le_by : ‖x - y‖ ≤ bdist Ω y := by
        rwa [max_eq_right hbx_le_by] at hbdist_max
      have hsep_le : boundarySep Ω x y ≤ 3 * bdist Ω y := by
        unfold boundarySep
        linarith
      have hlog_step := h_log_mono (bdist Ω y) hby_pos hsep_le
      calc P
          ≤ kobayashiDist Ω o y := hP_min.trans (min_le_right _ _)
        _ ≤ B * m * Real.log (R / bdist Ω y) + A := h_pt y hy
        _ ≤ B * m * (Real.log (R / boundarySep Ω x y) + Real.log 3) + A :=
            add_le_add_left (mul_le_mul_of_nonneg_left hlog_step hBm_pos.le) A
        _ = B * m * Real.log (R / boundarySep Ω x y) + (A + B * m * Real.log 3) := by ring
        _ ≤ B * m * Real.log (R / boundarySep Ω x y) + C₃ :=
            add_le_add_right (le_max_left _ _) _

/-- [lem:length] **Lemma 6.6** (Euclidean geodesic length and upper Gromov-product bound).
Let `Ω ⋐ ℂⁿ` (`n ≥ 1`) be a bounded `ℂ`-convex domain satisfying `(6.1)` with `m ≥ 1` and
`C_r > 0`. Fix `o ∈ Ω` and `R > max 1 (3 * Metric.diam Ω)`, and suppose `A ≥ 0` and `B > 0`
satisfy `(6.3)`, i.e. `kobayashiDist Ω o z ≤ A + B * log (R / bdist Ω z)` for all `z ∈ Ω`. Then:
1. There exists `C₂ > 0` such that every `kobayashiDist Ω`-geodesic segment `γ` from `x ∈ Ω` to
 `y ∈ Ω` has Euclidean length at most `C₂ * exp (-(x | y)_o / (B * m))`.
2. There exists `C₃ ≥ 0` such that `(x | y)_o ≤ B * m * log (R / boundarySep Ω x y) + C₃` for all
 `x, y ∈ Ω`.

Encoding notes:
- Constant dependency: `C₂` and `C₃` are chosen after `(Ω, m, C_r, o, R, A, B)` and before `(x, y, γ)`.
- Neither `HasLipschitzBoundary Ω` nor `IsGromovHyperbolicFor` is assumed, matching the paper.
- Multi-part split: conjunction of `lem_6_6_length` and `lem_6_6_upper`. -/
theorem lem_6_6 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (o : Cn n) (ho : o ∈ Ω) (R A B : ℝ)
    (hR : max 1 (3 * Metric.diam Ω) < R) (hA : 0 ≤ A) (hB : 0 < B)
    (hlog : ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) :
    (∃ C₂ : ℝ, 0 < C₂ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω, ∀ γ : ℝ → Cn n,
        IsGeodesicSegmentFor (kobayashiDist Ω) Ω γ x y →
          (∫ t in Set.Icc 0 (kobayashiDist Ω x y), ‖deriv γ t‖) ≤
            C₂ * Real.exp (-gromovProductAt (kobayashiDist Ω) o x y / (B * m))) ∧
    (∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        gromovProductAt (kobayashiDist Ω) o x y ≤
          B * m * Real.log (R / boundarySep Ω x y) + C₃) := by
  exact ⟨lem_6_6_length hn Ω hb hc m C_r hm hCr hmc o ho R A B hR hA hB hlog,
    lem_6_6_upper hn Ω hb hc m C_r hm hCr hmc o ho R A B hR hA hB hlog⟩

end CConvexGromov.Paper
