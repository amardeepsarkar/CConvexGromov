import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Standard.GromovHyperbolic
import CConvexGromov.Cited.WzQuadrilaterals
import CConvexGromov.Cited.HopfRinow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Stieltjes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 3: Lemma 3.3 (Compact interior)

Formalizes `[lem:compact-interior]` from Section 3.1 of A. D. Sarkar,
*ℂ-convexity, Gromov hyperbolicity, finite type, and subelliptic estimates*.
-/

namespace CConvexGromov.Paper

open CConvexGromov Set
open scoped ContDiff InnerProductSpace

section Helpers

open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology

/-! ### Subsection A: 1D Lipschitz Rademacher, FTC, and subcurve reparametrization -/

private lemma stieltjesId_measure_eq_volume :
    StieltjesFunction.id.measure = (volume : Measure ℝ) := by
  refine Measure.ext_of_Icc _ _ fun a b _ => ?_
  simp [StieltjesFunction.measure_Icc, StieltjesFunction.id_leftLim, Real.volume_Icc]

private lemma monotone_lipschitz_ae_hasDerivAt_and_lintegral {f : ℝ → ℝ} {C : ℝ≥0}
    (hf_mono : Monotone f) (hf_lip : LipschitzWith C f) :
    (∀ᵐ x : ℝ, HasDerivAt f (deriv f x) x) ∧
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (deriv f x) = ENNReal.ofReal (f 1 - f 0) := by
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
    have h_avg_r : Tendsto (fun r : ℝ => ⨍ t in Metric.closedBall x r, ‖φ t - φ x‖)
        (𝓝[>] 0) (𝓝 0) :=
      hx.comp (Besicovitch.tendsto_filterAt (volume : Measure ℝ) x)
    have h_ball_zero : Tendsto (fun r : ℝ => r⁻¹ * ∫ t in Metric.closedBall x r, ‖φ t - φ x‖)
        (𝓝[>] 0) (𝓝 0) := by
      have h2 := h_avg_r.const_mul 2
      rw [mul_zero] at h2
      refine Tendsto.congr' ?_ h2
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [setAverage_eq, smul_eq_mul, Real.closedBall_eq_Icc, measureReal_def, Real.volume_Icc]
      have h2r : (x + r) - (x - r) = 2 * r := by ring
      rw [h2r, ENNReal.toReal_ofReal (by positivity)]
      field_simp [hr.ne']
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field, Metric.tendsto_nhds]
    have h_dist_pos : Tendsto (fun y : ℝ => |y - x|) (𝓝[≠] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun y : ℝ => |y - x|) := (continuous_id.sub continuous_const).abs
        simpa using hcont.tendsto x |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact abs_pos.mpr (sub_ne_zero.mpr hy)
    rw [← Metric.tendsto_nhds, tendsto_iff_norm_sub_tendsto_zero]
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
    have hsub_ball : Icc a b ⊆ Metric.closedBall x r := by
      rw [Real.closedBall_eq_Icc]
      refine Icc_subset_Icc ?_ ?_
      · have h1 : -(y - x) ≤ r := neg_le_abs (y - x)
        exact le_min (by linarith) (by linarith)
      · have h1 : y - x ≤ r := le_abs_self (y - x)
        exact max_le (by linarith) (by linarith)
    have hK_ball : IsCompact (Metric.closedBall x r) := isCompact_closedBall x r
    have hK_Icc : IsCompact (Icc a b) := isCompact_Icc
    have hint_ball : IntegrableOn (fun t => ‖φ t - φ x‖) (Metric.closedBall x r) volume := by
      have h1 : IntegrableOn φ (Metric.closedBall x r) volume := hφ_loc.integrableOn_isCompact hK_ball
      have h2 : IntegrableOn (fun _ => φ x) (Metric.closedBall x r) volume :=
        integrableOn_const hK_ball.measure_lt_top.ne
      exact (h1.sub h2).norm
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
      _ ≤ ∫ t in Metric.closedBall x r, ‖φ t - φ x‖ :=
          setIntegral_mono_set hint_ball (ae_of_all _ fun _ => norm_nonneg _)
            hsub_ball.eventuallyLE
  refine ⟨?_, ?_⟩
  · filter_upwards [h_ae_rn] with x ⟨hd, _⟩
    rwa [hd.deriv]
  · have h_congr : ∀ᵐ x : ℝ ∂volume.restrict (Icc (0 : ℝ) 1),
        ENNReal.ofReal (deriv f x) = rnDeriv F₁.measure volume x := by
      refine ae_restrict_of_ae ?_
      filter_upwards [h_ae_rn] with x ⟨hd, hlt⟩
      rw [hd.deriv, ENNReal.ofReal_toReal hlt.ne]
    rw [lintegral_congr_ae h_congr, Measure.setLIntegral_rnDeriv' hF₁_ac measurableSet_Icc,
      StieltjesFunction.measure_Icc]
    change ENNReal.ofReal (f 1 - Function.leftLim f 0) = ENNReal.ofReal (f 1 - f 0)
    rw [hf_leftLim 0]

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

private lemma lipschitz_sub_le_lintegral_deriv {u : ℝ → ℝ} {C : ℝ≥0}
    (hu : LipschitzWith C u) :
    ENNReal.ofReal (u 1 - u 0) ≤ ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv u x| := by
  rcases le_or_gt (u 1 - u 0) 0 with hle | hpos
  · rw [ENNReal.ofReal_of_nonpos hle]
    exact bot_le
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
  obtain ⟨_, h_ftc⟩ := monotone_lipschitz_ae_hasDerivAt_and_lintegral hf_mono hf_lip
  have hae : ∀ᵐ x : ℝ ∂volume.restrict (Icc (0 : ℝ) 1),
      ENNReal.ofReal (deriv f x) ≤ ENNReal.ofReal |deriv u x| + ENNReal.ofReal (C : ℝ) := by
    refine ae_restrict_of_ae ?_
    filter_upwards [lipschitz_ae_differentiableAt hu] with x hux
    have hdf : HasDerivAt f (deriv u x + (C : ℝ) * 1) x :=
      hux.hasDerivAt.add ((hasDerivAt_id x).const_mul (C : ℝ))
    have heq_d : deriv f x = deriv u x + (C : ℝ) := by
      rw [hdf.deriv, mul_one]
    rw [heq_d, ← ENNReal.ofReal_add (abs_nonneg _) (NNReal.coe_nonneg C)]
    exact ENNReal.ofReal_le_ofReal (add_le_add (le_abs_self _) le_rfl)
  have hsum : ENNReal.ofReal (u 1 - u 0) + ENNReal.ofReal (C : ℝ) ≤
      (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv u x|) + ENNReal.ofReal (C : ℝ) := by
    calc ENNReal.ofReal (u 1 - u 0) + ENNReal.ofReal (C : ℝ)
        = ENNReal.ofReal ((u 1 - u 0) + (C : ℝ)) :=
          (ENNReal.ofReal_add hpos.le (NNReal.coe_nonneg C)).symm
      _ = ENNReal.ofReal (f 1 - f 0) := by congr 1; dsimp [f]; ring
      _ = ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (deriv f x) := h_ftc.symm
      _ ≤ ∫⁻ x in Icc (0 : ℝ) 1, (ENNReal.ofReal |deriv u x| + ENNReal.ofReal (C : ℝ)) :=
          lintegral_mono_ae hae
      _ = (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv u x|) +
            ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (C : ℝ) :=
          lintegral_add_right _ measurable_const
      _ = (∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv u x|) + ENNReal.ofReal (C : ℝ) := by
          simp [Real.volume_Icc]
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp hsum

private lemma lipschitz_abs_sub_le_lintegral_deriv {u : ℝ → ℝ} {C : ℝ≥0}
    (hu : LipschitzWith C u) :
    ENNReal.ofReal |u 1 - u 0| ≤ ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv u x| := by
  rcases le_or_gt 0 (u 1 - u 0) with h0 | hneg
  · rw [abs_of_nonneg h0]
    exact lipschitz_sub_le_lintegral_deriv hu
  · have hneg_lip : LipschitzWith C (-u) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simpa [Real.dist_eq, abs_sub_comm] using hu.dist_le_mul x y
    have h1 := lipschitz_sub_le_lintegral_deriv hneg_lip
    have habs : |u 1 - u 0| = (-u) 1 - (-u) 0 := by
      simp [abs_of_neg hneg]; ring
    rw [habs]
    refine h1.trans_eq (lintegral_congr_ae (ae_of_all _ fun x => ?_))
    dsimp only
    rw [deriv.neg, abs_neg]

private lemma ofLp_sum_cn {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cn n) (k : Fin n) :
    (∑ j ∈ s, f j).ofLp k = ∑ j ∈ s, (f j).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma cn_eq_sum_re_im {n : ℕ} (w : Cn n) :
    w = ∑ j : Fin n,
      (((w.ofLp j).re : ℝ) • EuclideanSpace.single j (1 : ℂ) +
        ((w.ofLp j).im : ℝ) • EuclideanSpace.single j Complex.I) := by
  ext k
  rw [eq_comm, ofLp_sum_cn]
  simp [Finset.sum_add_distrib]

private lemma norm_ofLp_le_norm {n : ℕ} (w : Cn n) (j : Fin n) :
    ‖w.ofLp j‖ ≤ ‖w‖ := by
  have heq : w.ofLp j = ⟪EuclideanSpace.single j (1 : ℂ), w⟫_ℂ := by
    simp [PiLp.inner_apply]
  calc ‖w.ofLp j‖ = ‖⟪EuclideanSpace.single j (1 : ℂ), w⟫_ℂ‖ := by rw [heq]
    _ ≤ ‖EuclideanSpace.single j (1 : ℂ)‖ * ‖w‖ := norm_inner_le_norm _ _
    _ = ‖w‖ := by simp

private lemma lipschitz_cn_ae_differentiableAt {n : ℕ} {σ : ℝ → Cn n} {C : ℝ≥0}
    (hσ : LipschitzWith C σ) : ∀ᵐ x : ℝ, DifferentiableAt ℝ σ x := by
  let u : Fin n → ℝ → ℝ := fun j x => ((σ x).ofLp j).re
  let w : Fin n → ℝ → ℝ := fun j x => ((σ x).ofLp j).im
  have hu_lip : ∀ j : Fin n, LipschitzWith C (u j) := by
    intro j
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    calc dist (u j x) (u j y)
        = |((σ x - σ y).ofLp j).re| := by simp [u, Real.dist_eq]
      _ ≤ ‖(σ x - σ y).ofLp j‖ := Complex.abs_re_le_norm _
      _ ≤ ‖σ x - σ y‖ := norm_ofLp_le_norm (σ x - σ y) j
      _ = dist (σ x) (σ y) := (dist_eq_norm _ _).symm
      _ ≤ (C : ℝ) * dist x y := hσ.dist_le_mul x y
  have hw_lip : ∀ j : Fin n, LipschitzWith C (w j) := by
    intro j
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    calc dist (w j x) (w j y)
        = |((σ x - σ y).ofLp j).im| := by simp [w, Real.dist_eq]
      _ ≤ ‖(σ x - σ y).ofLp j‖ := Complex.abs_im_le_norm _
      _ ≤ ‖σ x - σ y‖ := norm_ofLp_le_norm (σ x - σ y) j
      _ = dist (σ x) (σ y) := (dist_eq_norm _ _).symm
      _ ≤ (C : ℝ) * dist x y := hσ.dist_le_mul x y
  have hae_u : ∀ᵐ x : ℝ, ∀ j : Fin n, DifferentiableAt ℝ (u j) x :=
    ae_all_iff.mpr fun j => lipschitz_ae_differentiableAt (hu_lip j)
  have hae_w : ∀ᵐ x : ℝ, ∀ j : Fin n, DifferentiableAt ℝ (w j) x :=
    ae_all_iff.mpr fun j => lipschitz_ae_differentiableAt (hw_lip j)
  filter_upwards [hae_u, hae_w] with x hux hwx
  have hσ_eq : σ = fun y => ∑ j : Fin n,
      (u j y • (EuclideanSpace.single j (1 : ℂ) : Cn n) +
        w j y • (EuclideanSpace.single j Complex.I : Cn n)) := by
    ext y k
    exact congr_arg (fun v : Cn n => v.ofLp k) (cn_eq_sum_re_im (σ y))
  rw [hσ_eq]
  have hsum : ∀ s : Finset (Fin n), DifferentiableAt ℝ
      (fun y => ∑ j ∈ s, (u j y • (EuclideanSpace.single j (1 : ℂ) : Cn n) +
        w j y • (EuclideanSpace.single j Complex.I : Cn n))) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      simp only [Finset.sum_insert hj]
      exact (((hux j).smul_const (EuclideanSpace.single j (1 : ℂ) : Cn n)).add
        ((hwx j).smul_const (EuclideanSpace.single j Complex.I : Cn n))).add ih
  exact hsum Finset.univ

private lemma lipschitz_norm_sub_le_lintegral_deriv {n : ℕ} {σ : ℝ → Cn n} {C : ℝ≥0}
    (hσ : LipschitzWith C σ) :
    ENNReal.ofReal ‖σ 1 - σ 0‖ ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ‖deriv σ t‖ := by
  by_cases h0 : σ 1 - σ 0 = 0
  · simp [h0]
  set d := ‖σ 1 - σ 0‖
  have hd_pos : 0 < d := norm_pos_iff.mpr h0
  let e : Cn n := (d⁻¹ : ℝ) • (σ 1 - σ 0)
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hd_pos.le), inv_mul_cancel₀ hd_pos.ne']
  let u : ℝ → ℝ := fun t => (⟪e, σ t⟫_ℂ).re
  have hu_diff : u 1 - u 0 = d := by
    have he_c : e = ((d⁻¹ : ℝ) : ℂ) • (σ 1 - σ 0) := (Complex.coe_smul _ _).symm
    calc u 1 - u 0
        = (⟪e, σ 1 - σ 0⟫_ℂ).re := by rw [← Complex.sub_re, ← inner_sub_right]
      _ = (⟪((d⁻¹ : ℝ) : ℂ) • (σ 1 - σ 0), σ 1 - σ 0⟫_ℂ).re := by rw [he_c]
      _ = d := by
          rw [inner_smul_left, inner_self_eq_norm_sq_to_K]
          refine Eq.trans ?_ (inv_mul_cancel_left₀ hd_pos.ne' d)
          simp [d, sq]
  have hu_lip : LipschitzWith C u := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    calc dist (u s) (u t)
        = |(⟪e, σ s - σ t⟫_ℂ).re| := by
          rw [Real.dist_eq]; dsimp [u]; rw [← Complex.sub_re, ← inner_sub_right]
      _ ≤ ‖⟪e, σ s - σ t⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖e‖ * ‖σ s - σ t‖ := norm_inner_le_norm _ _
      _ = dist (σ s) (σ t) := by rw [he_norm, one_mul, dist_eq_norm]
      _ ≤ (C : ℝ) * dist s t := hσ.dist_le_mul s t
  have hae : ∀ᵐ t : ℝ ∂volume.restrict (Icc (0 : ℝ) 1),
      ENNReal.ofReal |deriv u t| ≤ ENNReal.ofReal ‖deriv σ t‖ := by
    refine ae_restrict_of_ae ?_
    filter_upwards [lipschitz_cn_ae_differentiableAt hσ] with t hdt
    have hdu : HasDerivAt u ((⟪e, deriv σ t⟫_ℂ).re) t := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hcont_proj : Continuous (fun v : Cn n => (⟪e, v⟫_ℂ).re) :=
        Complex.continuous_re.comp (continuous_const.inner continuous_id)
      have hsl : slope u t = (fun v : Cn n => (⟪e, v⟫_ℂ).re) ∘ slope σ t := by
        ext s
        simp only [slope_fun_def, Function.comp_apply, vsub_eq_sub, smul_eq_mul]
        rw [← Complex.sub_re, ← inner_sub_right, ← Complex.coe_smul, inner_smul_right]
        simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      rw [hsl]
      exact (hcont_proj.tendsto (deriv σ t)).comp (hasDerivAt_iff_tendsto_slope.mp hdt.hasDerivAt)
    rw [hdu.deriv]
    refine ENNReal.ofReal_le_ofReal ?_
    calc |(⟪e, deriv σ t⟫_ℂ).re|
        ≤ ‖⟪e, deriv σ t⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖e‖ * ‖deriv σ t‖ := norm_inner_le_norm _ _
      _ = ‖deriv σ t‖ := by rw [he_norm, one_mul]
  rw [← hu_diff]
  exact (lipschitz_sub_le_lintegral_deriv hu_lip).trans (lintegral_mono_ae hae)

private lemma norm_deriv_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ → E} {K : ℝ≥0} (hσ : LipschitzWith K σ) (t : ℝ) :
    ‖deriv σ t‖ ≤ (K : ℝ) := by
  by_cases hd : DifferentiableAt ℝ σ t
  · let sk : ℕ → ℝ := fun k => t + ((k : ℝ) + 1)⁻¹
    have hsk_pos : ∀ k : ℕ, 0 < ((k : ℝ) + 1)⁻¹ := fun k => inv_pos.mpr (by positivity)
    have hsk_ne : ∀ k : ℕ, sk k ≠ t := fun k => by
      dsimp [sk]; linarith [hsk_pos k]
    have hsk_tend : Tendsto sk atTop (𝓝[≠] t) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
        (Eventually.of_forall hsk_ne)
      have h0 : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa [sk] using tendsto_const_nhds.add h0
    have hsl_tend : Tendsto (fun k : ℕ => ‖slope σ t (sk k)‖) atTop (𝓝 ‖deriv σ t‖) :=
      ((hasDerivAt_iff_tendsto_slope.mp hd.hasDerivAt).comp hsk_tend).norm
    refine le_of_tendsto hsl_tend (Eventually.of_forall fun k => ?_)
    have hsub : sk k - t = ((k : ℝ) + 1)⁻¹ := by dsimp [sk]; ring
    have hlip := hσ.dist_le_mul (sk k) t
    rw [dist_eq_norm, Real.dist_eq, hsub, abs_of_pos (hsk_pos k)] at hlip
    simp only [slope_fun_def, vsub_eq_sub, hsub, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (hsk_pos k).le)]
    calc (((k : ℝ) + 1)⁻¹)⁻¹ * ‖σ (sk k) - σ t‖
        ≤ (((k : ℝ) + 1)⁻¹)⁻¹ * ((K : ℝ) * ((k : ℝ) + 1)⁻¹) :=
          mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (hsk_pos k).le)
      _ = (K : ℝ) := by field_simp [(hsk_pos k).ne']
  · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]
    exact NNReal.coe_nonneg K

private noncomputable def subCurve {E : Type*} (σ : ℝ → E) (a b : ℝ) (s : ℝ) : E :=
  σ (a + (b - a) * clampUnit s)

private lemma subCurve_mem_Icc {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    a + (b - a) * clampUnit s ∈ Icc a b := by
  have hs := clampUnit_mem_Icc s
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨?_, ?_⟩
  · linarith [mul_nonneg hba hs.1]
  · have : (b - a) * clampUnit s ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left hs.2 hba
    linarith

private lemma isAdmissibleCurve_subCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {x y : E} {σ : ℝ → E} (hσ : IsAdmissibleCurve Ω x y σ)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    IsAdmissibleCurve Ω (σ a) (σ b) (subCurve σ a b) := by
  obtain ⟨⟨K, hK⟩, _, _, hmem⟩ := hσ
  let R : ℝ≥0 := ⟨b - a, sub_nonneg.mpr hab⟩
  refine ⟨⟨K * R, ?_⟩, ?_, ?_, ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    have hK' := lipschitzWith_iff_dist_le_mul.mp hK
    have hcl := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_clampUnit) s t
    rw [NNReal.coe_one, one_mul] at hcl
    calc dist (subCurve σ a b s) (subCurve σ a b t)
        ≤ (K : ℝ) * dist (a + (b - a) * clampUnit s) (a + (b - a) * clampUnit t) := hK' _ _
      _ = (K : ℝ) * ((b - a) * dist (clampUnit s) (clampUnit t)) := by
          congr 1
          rw [Real.dist_eq, Real.dist_eq]
          have : (a + (b - a) * clampUnit s) - (a + (b - a) * clampUnit t) =
              (b - a) * (clampUnit s - clampUnit t) := by ring
          rw [this, abs_mul, abs_of_nonneg (sub_nonneg.mpr hab)]
      _ ≤ (K : ℝ) * ((b - a) * dist s t) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hcl (sub_nonneg.mpr hab)) (NNReal.coe_nonneg K)
      _ = ((K * R : ℝ≥0) : ℝ) * dist s t := by
          change (K : ℝ) * ((b - a) * dist s t) = ((K : ℝ) * (b - a)) * dist s t
          ring
  · simp [subCurve, clampUnit]
  · simp [subCurve, clampUnit]
  · intro s _
    have h_ab := subCurve_mem_Icc hab s
    exact hmem _ ⟨ha.trans h_ab.1, h_ab.2.trans hb⟩

private lemma deriv_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ → E) (a r s : ℝ) (hr : r ≠ 0) :
    deriv (fun t : ℝ => σ (a + r * t)) s = r • deriv σ (a + r * s) := by
  by_cases hd : DifferentiableAt ℝ σ (a + r * s)
  · have hcomp : HasDerivAt (σ ∘ fun t : ℝ => a + r * t) (r • deriv σ (a + r * s)) s := by
      simpa using hd.hasDerivAt.scomp s (((hasDerivAt_id s).const_mul r).const_add a)
    exact hcomp.deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun t : ℝ => σ (a + r * t)) s := by
      intro hc
      apply hd
      have harg : (fun u : ℝ => r⁻¹ * (u - a)) (a + r * s) = s := by field_simp [hr]; ring
      have hc' : DifferentiableAt ℝ (fun t : ℝ => σ (a + r * t))
          ((fun u : ℝ => r⁻¹ * (u - a)) (a + r * s)) := harg.symm ▸ hc
      have hin : DifferentiableAt ℝ (fun u : ℝ => r⁻¹ * (u - a)) (a + r * s) :=
        (differentiableAt_id.sub_const a).const_mul r⁻¹
      have hcomp := DifferentiableAt.comp (a + r * s) hc' hin
      have heq : ((fun t : ℝ => σ (a + r * t)) ∘ fun u : ℝ => r⁻¹ * (u - a)) = σ := by
        ext u; dsimp [Function.comp]; congr 1; field_simp [hr]; ring
      rwa [heq] at hcomp
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', smul_zero]

private lemma gaugeLength_subCurve_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : E → E → ℝ}
    (hF0 : ∀ z ∈ Ω, F z 0 ≤ 0)
    (hF_hom : ∀ z ∈ Ω, ∀ (r : ℝ), 0 ≤ r → ∀ v : E, F z (r • v) = r * F z v)
    {σ : ℝ → E} (hmem : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaugeLength F (subCurve σ a b) =
      ∫⁻ u in Icc a b, ENNReal.ofReal (F (σ u) (deriv σ u)) := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · have hconst : subCurve σ a a = fun _ => σ a := by
      ext s; simp [subCurve]
    rw [hconst, gaugeLength_const_eq_zero (hF0 (σ a) (hmem a ⟨ha, hb⟩)), Icc_self,
      Measure.restrict_singleton, Real.volume_singleton, zero_smul, lintegral_zero_measure]
  · set r : ℝ := b - a
    have hr : 0 < r := sub_pos.mpr hlt
    unfold gaugeLength
    have hab_ae : (Icc a b : Set ℝ) =ᵐ[volume] Ioo a b := Ioo_ae_eq_Icc.symm
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      Measure.restrict_congr_set hab_ae]
    have hae : ∀ᵐ s ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        ENNReal.ofReal (F (subCurve σ a b s) (deriv (subCurve σ a b) s)) =
          ENNReal.ofReal r *
            ENNReal.ofReal (F (σ (a + r * s)) (deriv σ (a + r * s))) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun s hs => ?_
      have heq : subCurve σ a b =ᶠ[𝓝 s] fun t : ℝ => σ (a + r * t) := by
        filter_upwards [isOpen_Ioo.mem_nhds hs] with t ht
        simp [subCurve, r, clampUnit_eq_self ⟨ht.1.le, ht.2.le⟩]
      have hcs : subCurve σ a b s = σ (a + r * s) := by
        simp [subCurve, r, clampUnit_eq_self ⟨hs.1.le, hs.2.le⟩]
      have hds : deriv (subCurve σ a b) s = r • deriv σ (a + r * s) := by
        rw [heq.deriv_eq, deriv_comp_affine σ a r s hr.ne']
      have h_in : a + r * s ∈ Icc (0 : ℝ) 1 := by
        have h1 : 0 < r * s := mul_pos hr hs.1
        have h2 : r * s < r * 1 := mul_lt_mul_of_pos_left hs.2 hr
        exact ⟨by linarith, by dsimp [r] at h2; linarith⟩
      rw [hcs, hds, hF_hom _ (hmem _ h_in) r hr.le _, ENNReal.ofReal_mul hr.le]
    rw [lintegral_congr_ae hae, lintegral_const_mul' (ENNReal.ofReal r) _ ENNReal.ofReal_ne_top]
    rw [← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
    let f : ℝ → ℝ≥0∞ := (Ioo a b).indicator fun u => ENNReal.ofReal (F (σ u) (deriv σ u))
    have hind : ((Ioo (0 : ℝ) 1).indicator fun s =>
        ENNReal.ofReal (F (σ (a + r * s)) (deriv σ (a + r * s)))) =
        fun s => f (r * s + a) := by
      ext s
      have hcomm : a + r * s = r * s + a := add_comm _ _
      by_cases hs : s ∈ Ioo (0 : ℝ) 1
      · have hs' : r * s + a ∈ Ioo a b := by
          have h1 : 0 < r * s := mul_pos hr hs.1
          have h2 : r * s < r * 1 := mul_lt_mul_of_pos_left hs.2 hr
          exact ⟨by linarith, by dsimp [r] at h2; linarith⟩
        simp only [f, indicator_of_mem hs, indicator_of_mem hs', hcomm]
      · have hs' : r * s + a ∉ Ioo a b := by
          rintro ⟨h1, h2⟩
          apply hs
          have h1' : 0 < r * s := by linarith
          have h2' : r * s < r * 1 := by dsimp [r]; linarith
          exact ⟨(mul_pos_iff_of_pos_left hr).mp h1', lt_of_mul_lt_mul_left h2' hr.le⟩
        simp [f, indicator_of_notMem hs, indicator_of_notMem hs']
    have hmap_mul : ENNReal.ofReal r • Measure.map (r * ·) volume = (volume : Measure ℝ) := by
      have := Real.smul_map_volume_mul_left (a := r) hr.ne'
      simpa [abs_of_pos hr] using this
    have hemb_mul : MeasurableEmbedding (fun s : ℝ => r * s) :=
      (Homeomorph.mulLeft₀ r hr.ne').measurableEmbedding
    have hemb_add : MeasurableEmbedding (fun v : ℝ => v + a) :=
      (Homeomorph.addRight a).measurableEmbedding
    symm
    calc ∫⁻ u, f u ∂volume
        = ∫⁻ u, f u ∂(Measure.map (fun v : ℝ => v + a) volume) := by
            rw [map_add_right_eq_self volume a]
      _ = ∫⁻ v, f (v + a) ∂volume := hemb_add.lintegral_map f
      _ = ∫⁻ v, f (v + a) ∂(ENNReal.ofReal r • Measure.map (r * ·) volume) := by
            rw [hmap_mul]
      _ = ENNReal.ofReal r * ∫⁻ s, f (r * s + a) ∂volume := by
            rw [lintegral_smul_measure, smul_eq_mul,
              hemb_mul.lintegral_map (fun v : ℝ => f (v + a))]
      _ = ENNReal.ofReal r * ∫⁻ s, (Ioo (0 : ℝ) 1).indicator
            (fun s => ENNReal.ofReal (F (σ (a + r * s)) (deriv σ (a + r * s)))) s ∂volume := by
            rw [hind]

private lemma gaugeLength_subCurve_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : E → E → ℝ}
    (hF0 : ∀ z ∈ Ω, F z 0 ≤ 0)
    (hF_hom : ∀ z ∈ Ω, ∀ (r : ℝ), 0 ≤ r → ∀ v : E, F z (r • v) = r * F z v)
    {σ : ℝ → E} (hmem : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaugeLength F (subCurve σ a b) ≤ gaugeLength F σ := by
  rw [gaugeLength_subCurve_eq hF0 hF_hom hmem ha hab hb]
  exact lintegral_mono' (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl) le_rfl

private lemma gaugeLength_subCurve_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : E → E → ℝ}
    (hF0 : ∀ z ∈ Ω, F z 0 ≤ 0)
    (hF_hom : ∀ z ∈ Ω, ∀ (r : ℝ), 0 ≤ r → ∀ v : E, F z (r • v) = r * F z v)
    {σ : ℝ → E} (hmem : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω)
    {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 1) :
    gaugeLength F (subCurve σ a b) + gaugeLength F (subCurve σ b c) =
      gaugeLength F (subCurve σ a c) := by
  rw [gaugeLength_subCurve_eq hF0 hF_hom hmem ha hab (hbc.trans hc),
    gaugeLength_subCurve_eq hF0 hF_hom hmem (ha.trans hab) hbc hc,
    gaugeLength_subCurve_eq hF0 hF_hom hmem ha (hab.trans hbc) hc]
  have hsplit_set : Icc a c = Icc a b ∪ Ioc b c := by
    ext t
    simp only [mem_Icc, mem_union, mem_Ioc]
    refine ⟨fun ⟨h1, h2⟩ => ?_, ?_⟩
    · rcases le_or_gt t b with hle | hgt
      · exact Or.inl ⟨h1, hle⟩
      · exact Or.inr ⟨hgt, h2⟩
    · rintro (⟨h1, hle⟩ | ⟨hgt, h2⟩)
      · exact ⟨h1, hle.trans hbc⟩
      · exact ⟨hab.trans hgt.le, h2⟩
  have hdisj : Disjoint (Icc a b) (Ioc b c) :=
    disjoint_left.mpr fun _ ht₁ ht₂ => ht₁.2.not_gt ht₂.1
  rw [Measure.restrict_congr_set (s := Icc b c) Ioc_ae_eq_Icc.symm,
    ← lintegral_add_measure, ← Measure.restrict_union hdisj measurableSet_Ioc, ← hsplit_set]

/-! ### Subsection B: Domain metric, topology, and approximate midpoints -/

private lemma gauge_basic_props {n : ℕ} {U : Set (Cn n)} {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v) :
    (∀ z ∈ U, F z 0 ≤ 0) ∧
    (∀ z ∈ U, ∀ v : Cn n, F z (-v) = F z v) ∧
    (∀ z ∈ U, ∀ (r : ℝ), 0 ≤ r → ∀ v : Cn n, F z (r • v) = r * F z v) ∧
    (∀ z ∈ U, ∀ v : Cn n, F z ((2 : ℝ) • v) ≤ 2 * F z v) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    have h := hF_hom z hz 0 0
    simp at h
    exact h.le
  · intro z hz v
    have h := hF_hom z hz (-1) v
    simpa using h
  · intro z hz r hr v
    rw [← Complex.coe_smul, hF_hom z hz r v, abs_of_nonneg hr]
  · intro z hz v
    rw [← Complex.coe_smul, hF_hom z hz 2 v]
    norm_num

private lemma exists_local_ball_bounds {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {F : Cn n → Cn n → ℝ}
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖)
    {z₀ : Cn n} (hz₀ : z₀ ∈ U) :
    ∃ r > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧ Metric.ball z₀ r ⊆ U ∧
      ∀ z ∈ Metric.ball z₀ r, ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖ := by
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.isOpen_iff.mp hU z₀ hz₀
  obtain ⟨δ, hδ, c₀, C₀, hc₀, hC₀, hbd⟩ := hF_loc z₀ hz₀
  refine ⟨min r₁ δ, lt_min hr₁ hδ, c₀, C₀, hc₀, hC₀, ?_, ?_⟩
  · exact (Metric.ball_subset_ball (min_le_left _ _)).trans hball₁
  · intro z hz v
    have hzU : z ∈ U := hball₁ (Metric.ball_subset_ball (min_le_left _ _) hz)
    have hlt : ‖z - z₀‖ < δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using Metric.ball_subset_ball (min_le_right _ _) hz
    exact hbd z hzU hlt v

private lemma domain_reachable_finite_length {n : ℕ} {U : Set (Cn n)} (hD : IsDomain U)
    {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v)
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖) :
    ∀ x ∈ U, ∀ y ∈ U, ∃ σ, IsAdmissibleCurve U x y σ ∧ gaugeLength F σ ≠ ⊤ := by
  obtain ⟨hF0, _, _, hF2⟩ := gauge_basic_props hF_hom
  have hseg_ball : ∀ {z₀ w₁ w₂ : Cn n} {r C₀ : ℝ}, 0 < C₀ → Metric.ball z₀ r ⊆ U →
      (∀ z ∈ Metric.ball z₀ r, ∀ v : Cn n, F z v ≤ C₀ * ‖v‖) →
      w₁ ∈ Metric.ball z₀ r → w₂ ∈ Metric.ball z₀ r →
      ∃ τ, IsAdmissibleCurve U w₁ w₂ τ ∧ gaugeLength F τ ≠ ⊤ := by
    intro z₀ w₁ w₂ r C₀ _ hsub hbd hw₁ hw₂
    have hseg_in : ∀ t ∈ Icc (0 : ℝ) 1, w₁ + t • (w₂ - w₁) ∈ Metric.ball z₀ r := by
      intro t ht
      have heq : w₁ + t • (w₂ - w₁) = (1 - t) • w₁ + t • w₂ := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]
      exact (convex_ball z₀ r) hw₁ hw₂ (sub_nonneg.mpr ht.2) ht.1 (by ring)
    refine ⟨segmentCurve w₁ w₂,
      isAdmissibleCurve_segmentCurve (fun t ht => hsub (hseg_in t ht)), ?_⟩
    have hle : gaugeLength F (segmentCurve w₁ w₂) ≤ ENNReal.ofReal (C₀ * ‖w₂ - w₁‖) :=
      gaugeLength_segmentCurve_le fun t ht => hbd _ (hseg_in t ⟨ht.1.le, ht.2.le⟩) _
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  intro x hx
  let S : Set (Cn n) := {y | y ∈ U ∧ ∃ σ, IsAdmissibleCurve U x y σ ∧ gaugeLength F σ ≠ ⊤}
  have hxS : x ∈ S := ⟨hx, fun _ => x, IsAdmissibleCurve.const hx,
    by simp [gaugeLength_const_eq_zero (hF0 x hx)]⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, σ₁, hσ₁, hfin₁⟩
    obtain ⟨r, hr, c₀, C₀, hc₀, hcC, hsub, hbd⟩ := exists_local_ball_bounds hD.isOpen hF_loc hyU
    refine ⟨r, hr, fun w hw => ⟨hsub hw, ?_⟩⟩
    obtain ⟨τ, hτ, hfin₂⟩ := hseg_ball (hc₀.trans_le hcC) hsub (fun z hz v => (hbd z hz v).2)
      (Metric.mem_ball_self hr) hw
    refine ⟨concatCurve σ₁ τ, hσ₁.concat hτ, ?_⟩
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩)
      (gaugeLength_concatCurve_le hF2 hσ₁ hτ)
  have hUS_open : IsOpen (U \ S) := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyU, hy_not⟩
    obtain ⟨r, hr, c₀, C₀, hc₀, hcC, hsub, hbd⟩ := exists_local_ball_bounds hD.isOpen hF_loc hyU
    refine ⟨r, hr, fun w hw => ⟨hsub hw, fun ⟨_, σ₁, hσ₁, hfin₁⟩ => hy_not ⟨hyU, ?_⟩⟩⟩
    obtain ⟨τ, hτ, hfin₂⟩ := hseg_ball (hc₀.trans_le hcC) hsub (fun z hz v => (hbd z hz v).2)
      hw (Metric.mem_ball_self hr)
    refine ⟨concatCurve σ₁ τ, hσ₁.concat hτ, ?_⟩
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩)
      (gaugeLength_concatCurve_le hF2 hσ₁ hτ)
  have hcov : U ⊆ S ∪ (U \ S) := fun z hz => by
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hall : U ⊆ S :=
    hD.isConnected.isPreconnected.subset_left_of_subset_union hS_open hUS_open
      disjoint_sdiff_self_right hcov ⟨x, hx, hxS⟩
  exact fun y hy => (hall hy).2

private lemma local_lower_integratedDist {n : ℕ} {U : Set (Cn n)} (hD : IsDomain U)
    {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v)
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖)
    {x : Cn n} (hx : x ∈ U) :
    ∃ ρ > 0, ∃ c₀ > 0, ∀ y ∈ U, c₀ * min (dist x y) ρ ≤ integratedDist U F x y := by
  obtain ⟨hF0, _, hF_pos_hom, _⟩ := gauge_basic_props hF_hom
  have hreach := domain_reachable_finite_length hD hF_hom hF_loc
  obtain ⟨r, hr, c₀, _, hc₀, _, _, hbd⟩ := exists_local_ball_bounds hD.isOpen hF_loc hx
  let ρ : ℝ := r / 2
  have hρ_pos : 0 < ρ := half_pos hr
  have hρ_lt : ρ < r := half_lt_self hr
  refine ⟨ρ, hρ_pos, c₀, hc₀, fun y hy => ?_⟩
  refine le_integratedDist_of_forall (hreach x hx y hy) fun σ hσ => ?_
  obtain ⟨⟨K, hK⟩, hσ0, hσ1, hσ_mem⟩ := hσ
  have h_in_ball : ∀ {γ : ℝ → Cn n} {K' : ℝ≥0}, LipschitzWith K' γ →
      (∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.ball x r) →
      ENNReal.ofReal (c₀ * ‖γ 1 - γ 0‖) ≤ gaugeLength F γ := by
    intro γ K' hK' hγ_ball
    calc ENNReal.ofReal (c₀ * ‖γ 1 - γ 0‖)
        = ENNReal.ofReal c₀ * ENNReal.ofReal ‖γ 1 - γ 0‖ := ENNReal.ofReal_mul hc₀.le
      _ ≤ ENNReal.ofReal c₀ * ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal ‖deriv γ t‖ :=
          mul_le_mul_right (lipschitz_norm_sub_le_lintegral_deriv hK') _
      _ = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (c₀ * ‖deriv γ t‖) := by
          rw [← lintegral_const_mul' (ENNReal.ofReal c₀) _ ENNReal.ofReal_ne_top]
          refine lintegral_congr_ae (ae_of_all _ fun t => (ENNReal.ofReal_mul hc₀.le).symm)
      _ ≤ gaugeLength F γ := by
          unfold gaugeLength
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Icc).mpr
            (Eventually.of_forall fun t ht => ?_))
          exact ENNReal.ofReal_le_ofReal (hbd (γ t) (hγ_ball t ht) (deriv γ t)).1
  by_cases hall : ∀ t ∈ Icc (0 : ℝ) 1, ‖σ t - x‖ ≤ ρ
  · have h_ball : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Metric.ball x r := fun t ht => by
      rw [Metric.mem_ball, dist_eq_norm]
      exact (hall t ht).trans_lt hρ_lt
    have hle : c₀ * min (dist x y) ρ ≤ c₀ * ‖σ 1 - σ 0‖ := by
      rw [hσ0, hσ1, dist_comm, dist_eq_norm]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) hc₀.le
    exact (ENNReal.ofReal_le_ofReal hle).trans (h_in_ball hK h_ball)
  · push Not at hall
    obtain ⟨t₁, ht₁, ht₁_gt⟩ := hall
    let A : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | ρ ≤ ‖σ t - x‖}
    have hA_ne : A.Nonempty := ⟨t₁, ht₁, ht₁_gt.le⟩
    have hA_bdd : BddBelow A := ⟨0, fun _ ht => ht.1.1⟩
    have hA_cl : IsClosed A :=
      isClosed_Icc.inter (isClosed_le continuous_const (hK.continuous.sub continuous_const).norm)
    let t₀ : ℝ := sInf A
    have ht₀_mem : t₀ ∈ A := hA_cl.csInf_mem hA_ne hA_bdd
    have ht₀_pos : 0 < t₀ := by
      rcases eq_or_lt_of_le ht₀_mem.1.1 with h0 | hpos
      · exfalso
        have hmem0 : (0 : ℝ) ∈ A := h0 ▸ ht₀_mem
        have : ρ ≤ 0 := by simpa [A, hσ0] using hmem0.2
        linarith
      · exact hpos
    have h_before : ∀ u, 0 ≤ u → u < t₀ → ‖σ u - x‖ < ρ := by
      intro u hu0 hut
      have hnot : u ∉ A := notMem_of_lt_csInf hut hA_bdd
      by_contra hge
      push Not at hge
      exact hnot ⟨⟨hu0, hut.le.trans ht₀_mem.1.2⟩, hge⟩
    have ht₀_le : ‖σ t₀ - x‖ ≤ ρ := by
      by_contra hgt
      push Not at hgt
      have hcont : ContinuousAt (fun u : ℝ => ‖σ u - x‖) t₀ :=
        ((hK.continuous.sub continuous_const).norm).continuousAt
      have hev := hcont.eventually (Ioi_mem_nhds hgt)
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hev
      let u : ℝ := max (t₀ / 2) (t₀ - δ / 2)
      have hu_lt : u < t₀ := max_lt (half_lt_self ht₀_pos) (by linarith)
      have hu_nn : 0 ≤ u := (half_pos ht₀_pos).le.trans (le_max_left _ _)
      have hu_ball : u ∈ Metric.ball t₀ δ := by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (sub_neg.mpr hu_lt)]
        have : t₀ - δ / 2 ≤ u := le_max_right _ _
        linarith
      exact (h_before u hu_nn hu_lt).not_gt (hsub hu_ball)
    have h_sub_ball : ∀ s ∈ Icc (0 : ℝ) 1, subCurve σ 0 t₀ s ∈ Metric.ball x r := by
      intro s _
      have hu := subCurve_mem_Icc ht₀_mem.1.1 s
      dsimp [subCurve]
      rw [Metric.mem_ball, dist_eq_norm]
      rcases eq_or_lt_of_le hu.2 with heq | hlt
      · rw [heq]
        exact ht₀_le.trans_lt hρ_lt
      · exact (h_before _ hu.1 hlt).trans hρ_lt
    have hsub_adm := isAdmissibleCurve_subCurve ⟨⟨K, hK⟩, hσ0, hσ1, hσ_mem⟩
      le_rfl ht₀_mem.1.1 ht₀_mem.1.2
    obtain ⟨K', hK'⟩ := hsub_adm.1
    have hlen_lo : ENNReal.ofReal (c₀ * ρ) ≤ gaugeLength F (subCurve σ 0 t₀) := by
      have hle : c₀ * ρ ≤ c₀ * ‖subCurve σ 0 t₀ 1 - subCurve σ 0 t₀ 0‖ := by
        rw [hsub_adm.2.2.1, hsub_adm.2.1, hσ0]
        exact mul_le_mul_of_nonneg_left ht₀_mem.2 hc₀.le
      exact (ENNReal.ofReal_le_ofReal hle).trans (h_in_ball hK' h_sub_ball)
    have hlen_le : gaugeLength F (subCurve σ 0 t₀) ≤ gaugeLength F σ :=
      gaugeLength_subCurve_le hF0 hF_pos_hom hσ_mem le_rfl ht₀_mem.1.1 ht₀_mem.1.2
    have hmin_le : ENNReal.ofReal (c₀ * min (dist x y) ρ) ≤ ENNReal.ofReal (c₀ * ρ) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (min_le_right _ _) hc₀.le)
    exact hmin_le.trans (hlen_lo.trans hlen_le)

private lemma domain_metric_and_topology {n : ℕ} {U : Set (Cn n)} (hD : IsDomain U)
    {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v)
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖) :
    IsMetricOn (integratedDist U F) U ∧ InducesTopologyOn (integratedDist U F) U := by
  obtain ⟨hF0, hF_symm, _, hF2⟩ := gauge_basic_props hF_hom
  have hreach := domain_reachable_finite_length hD hF_hom hF_loc
  have hsep : ∀ x ∈ U, ∀ y ∈ U, integratedDist U F x y = 0 → x = y := by
    intro x hx y hy h0
    obtain ⟨ρ, hρ, c₀, hc₀, hlo⟩ := local_lower_integratedDist hD hF_hom hF_loc hx
    have hle := hlo y hy
    rw [h0] at hle
    have hmin_le : min (dist x y) ρ ≤ 0 := nonpos_of_mul_nonpos_right hle hc₀
    rcases le_total (dist x y) ρ with h1 | h2
    · rw [min_eq_left h1] at hmin_le
      exact dist_le_zero.mp hmin_le
    · rw [min_eq_right h2] at hmin_le
      linarith
  refine ⟨isMetricOn_integratedDist hF0 hF_symm hF2 hreach hsep, ?_⟩
  refine inducesTopologyOn_of_locallyBiLipschitz ?_
    (fun x hx => local_lower_integratedDist hD hF_hom hF_loc hx)
  intro x hx
  obtain ⟨r, hr, c₀, C₀, hc₀, hcC, hsub, hbd⟩ := exists_local_ball_bounds hD.isOpen hF_loc hx
  have hC₀_pos : 0 < C₀ := hc₀.trans_le hcC
  refine ⟨r, hr, C₀, hC₀_pos, fun y _ hdist => ?_⟩
  have hy_ball : y ∈ Metric.ball x r := by rwa [Metric.mem_ball, dist_comm]
  have hseg_in : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Metric.ball x r := by
    intro t ht
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]
    exact (convex_ball x r) (Metric.mem_ball_self hr) hy_ball (sub_nonneg.mpr ht.2) ht.1 (by ring)
  calc integratedDist U F x y
      ≤ C₀ * ‖y - x‖ :=
        integratedDist_le_of_segment (fun t ht => hsub (hseg_in t ht))
          (mul_nonneg hC₀_pos.le (norm_nonneg _))
          fun t ht => (hbd _ (hseg_in t ⟨ht.1.le, ht.2.le⟩) (y - x)).2
    _ = C₀ * dist x y := by rw [dist_comm, dist_eq_norm]

private lemma domain_hasApproxMidpoints {n : ℕ} {U : Set (Cn n)} (hD : IsDomain U)
    {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v)
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖) :
    HasApproxMidpoints (integratedDist U F) U := by
  obtain ⟨hF0, _, hF_pos_hom, _⟩ := gauge_basic_props hF_hom
  have hreach := domain_reachable_finite_length hD hF_hom hF_loc
  intro x hx y hy ε hε
  obtain ⟨σ₀, hσ₀, hfin₀⟩ := hreach x hx y hy
  have hed_ne_top : integratedEdist U F x y ≠ ⊤ :=
    ne_top_of_le_ne_top hfin₀ (integratedEdist_le_gaugeLength hσ₀)
  have hed_lt : integratedEdist U F x y < ENNReal.ofReal (integratedDist U F x y + ε) := by
    rw [ENNReal.ofReal_add (integratedDist_nonneg U F x y) hε.le,
      integratedDist_eq_toReal, ENNReal.ofReal_toReal hed_ne_top]
    exact ENNReal.lt_add_right hed_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨σ, hσ_lt⟩ := iInf_lt_iff.mp hed_lt
  obtain ⟨hσ, hlen_lt⟩ := iInf_lt_iff.mp hσ_lt
  obtain ⟨⟨K, hK⟩, hσ0, hσ1, hσ_mem⟩ := hσ
  let K_img : Set (Cn n) := σ '' Icc (0 : ℝ) 1
  have hK_comp : IsCompact K_img := isCompact_Icc.image hK.continuous
  have hK_sub : K_img ⊆ U := by rintro _ ⟨t, ht, rfl⟩; exact hσ_mem t ht
  choose! δOf hδOf cOf COf hcOf hcCOf hbdOf using hF_loc
  have hnhds : ∀ z ∈ K_img, Metric.ball z (δOf z) ∈ 𝓝 z :=
    fun z hz => Metric.ball_mem_nhds z (hδOf z (hK_sub hz))
  obtain ⟨t_fin, ht_sub, ht_cov⟩ := hK_comp.elim_nhds_subcover (fun z => Metric.ball z (δOf z)) hnhds
  have ht_ne : t_fin.Nonempty := by
    have hx_img : x ∈ K_img := ⟨0, left_mem_Icc.mpr zero_le_one, hσ0⟩
    rcases mem_iUnion₂.mp (ht_cov hx_img) with ⟨z, hzt, _⟩
    exact ⟨z, hzt⟩
  let C_max : ℝ := t_fin.sup' ht_ne COf
  have hC_max_pos : 0 < C_max := by
    obtain ⟨z, hzt⟩ := ht_ne
    exact (hcOf z (hK_sub (ht_sub z hzt))).trans_le
      ((hcCOf z (hK_sub (ht_sub z hzt))).trans (Finset.le_sup' COf hzt))
  let M : ℝ := C_max * (K : ℝ)
  have hM_nn : 0 ≤ M := mul_nonneg hC_max_pos.le (NNReal.coe_nonneg K)
  have hF_le_M : ∀ u ∈ Icc (0 : ℝ) 1, F (σ u) (deriv σ u) ≤ M := by
    intro u hu
    have hσu_img : σ u ∈ K_img := ⟨u, hu, rfl⟩
    rcases mem_iUnion₂.mp (ht_cov hσu_img) with ⟨z, hzt, hball⟩
    have hzU : z ∈ U := hK_sub (ht_sub z hzt)
    have hlt_δ : ‖σ u - z‖ < δOf z := by simpa [Metric.mem_ball, dist_eq_norm] using hball
    calc F (σ u) (deriv σ u)
        ≤ COf z * ‖deriv σ u‖ := (hbdOf z hzU (σ u) (hσ_mem u hu) hlt_δ (deriv σ u)).2
      _ ≤ C_max * ‖deriv σ u‖ :=
          mul_le_mul_of_nonneg_right (Finset.le_sup' COf hzt) (norm_nonneg _)
      _ ≤ C_max * (K : ℝ) :=
          mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hK u) hC_max_pos.le
  have hsub_upper : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b → b ≤ 1 →
      gaugeLength F (subCurve σ a b) ≤ ENNReal.ofReal (M * (b - a)) := by
    intro a b ha hab hb
    rw [gaugeLength_subCurve_eq hF0 hF_pos_hom hσ_mem ha hab hb]
    have hae : ∀ᵐ u ∂(volume.restrict (Icc a b)),
        ENNReal.ofReal (F (σ u) (deriv σ u)) ≤ ENNReal.ofReal M := by
      rw [ae_restrict_iff' measurableSet_Icc]
      exact Eventually.of_forall fun u hu =>
        ENNReal.ofReal_le_ofReal (hF_le_M u ⟨ha.trans hu.1, hu.2.trans hb⟩)
    calc ∫⁻ u in Icc a b, ENNReal.ofReal (F (σ u) (deriv σ u))
        ≤ ∫⁻ _ in Icc a b, ENNReal.ofReal M := lintegral_mono_ae hae
      _ = ENNReal.ofReal M * ENNReal.ofReal (b - a) := by
          simp [Real.volume_Icc, mul_comm]
      _ = ENNReal.ofReal (M * (b - a)) := (ENNReal.ofReal_mul hM_nn).symm
  let L : ℝ → ℝ := fun s => (gaugeLength F (subCurve σ 0 s)).toReal
  let K_L : ℝ≥0 := ⟨M, hM_nn⟩
  have hL_cont : ContinuousOn L (Icc (0 : ℝ) 1) := by
    refine (LipschitzOnWith.of_dist_le_mul (K := K_L) fun s₁ hs₁ s₂ hs₂ => ?_).continuousOn
    have haux : ∀ u₁ u₂ : ℝ, u₁ ∈ Icc (0 : ℝ) 1 → u₂ ∈ Icc (0 : ℝ) 1 → u₁ ≤ u₂ →
        |L u₂ - L u₁| ≤ M * (u₂ - u₁) := by
      intro u₁ u₂ hu₁ hu₂ h12
      have hadd := gaugeLength_subCurve_add hF0 hF_pos_hom hσ_mem le_rfl hu₁.1 h12 hu₂.2
      have hfin1 : gaugeLength F (subCurve σ 0 u₁) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub_upper le_rfl hu₁.1 hu₁.2)
      have hfin12 : gaugeLength F (subCurve σ u₁ u₂) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub_upper hu₁.1 h12 hu₂.2)
      have hto : L u₂ = L u₁ + (gaugeLength F (subCurve σ u₁ u₂)).toReal := by
        dsimp [L]
        rw [← hadd, ENNReal.toReal_add hfin1 hfin12]
      have hdiff_nn : 0 ≤ L u₂ - L u₁ := by rw [hto]; simp [ENNReal.toReal_nonneg]
      have hdiff_le : L u₂ - L u₁ ≤ M * (u₂ - u₁) := by
        rw [hto, add_sub_cancel_left,
          ← ENNReal.toReal_ofReal (mul_nonneg hM_nn (sub_nonneg.mpr h12))]
        exact ENNReal.toReal_mono ENNReal.ofReal_ne_top (hsub_upper hu₁.1 h12 hu₂.2)
      rwa [abs_of_nonneg hdiff_nn]
    change |L s₁ - L s₂| ≤ M * |s₁ - s₂|
    rcases le_total s₁ s₂ with h12 | h21
    · rw [abs_sub_comm (L s₁), abs_sub_comm s₁, abs_of_nonneg (sub_nonneg.mpr h12)]
      exact haux s₁ s₂ hs₁ hs₂ h12
    · rw [abs_of_nonneg (sub_nonneg.mpr h21)]
      exact haux s₂ s₁ hs₂ hs₁ h21
  have hL0 : L 0 = 0 := by
    dsimp [L]
    rw [gaugeLength_subCurve_eq hF0 hF_pos_hom hσ_mem le_rfl le_rfl zero_le_one, Icc_self]
    simp
  have hL1_eq : gaugeLength F (subCurve σ 0 1) = gaugeLength F σ :=
    gaugeLength_subCurve_eq hF0 hF_pos_hom hσ_mem le_rfl zero_le_one le_rfl
  have hL1_le : L 1 ≤ integratedDist U F x y + ε := by
    dsimp [L]
    rw [hL1_eq, ← ENNReal.toReal_ofReal (add_nonneg (integratedDist_nonneg U F x y) hε.le)]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen_lt.le
  have hL1_nn : 0 ≤ L 1 := ENNReal.toReal_nonneg
  have htarget : L 1 / 2 ∈ Icc (L 0) (L 1) := by rw [hL0]; exact ⟨by linarith, by linarith⟩
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := intermediate_value_Icc zero_le_one hL_cont htarget
  refine ⟨σ s₀, hσ_mem s₀ hs₀, ?_, ?_⟩
  · have hadm₁ := isAdmissibleCurve_subCurve ⟨⟨K, hK⟩, hσ0, hσ1, hσ_mem⟩ le_rfl hs₀.1 hs₀.2
    rw [hσ0] at hadm₁
    have hfin₁ : gaugeLength F (subCurve σ 0 s₀) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub_upper le_rfl hs₀.1 hs₀.2)
    have hd₁ : integratedDist U F x (σ s₀) ≤ L s₀ := by
      refine integratedDist_le_of_isAdmissibleCurve hadm₁ ENNReal.toReal_nonneg ?_
      dsimp [L]; rw [ENNReal.ofReal_toReal hfin₁]
    linarith
  · have hadm₂ := isAdmissibleCurve_subCurve ⟨⟨K, hK⟩, hσ0, hσ1, hσ_mem⟩ hs₀.1 hs₀.2 le_rfl
    rw [hσ1] at hadm₂
    have hfin₁ : gaugeLength F (subCurve σ 0 s₀) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub_upper le_rfl hs₀.1 hs₀.2)
    have hfin₂ : gaugeLength F (subCurve σ s₀ 1) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hsub_upper hs₀.1 hs₀.2 le_rfl)
    have hsum_L : L 1 = L s₀ + (gaugeLength F (subCurve σ s₀ 1)).toReal := by
      dsimp [L]
      rw [← gaugeLength_subCurve_add hF0 hF_pos_hom hσ_mem le_rfl hs₀.1 hs₀.2 le_rfl,
        ENNReal.toReal_add hfin₁ hfin₂]
    have hd₂ : integratedDist U F (σ s₀) y ≤ (gaugeLength F (subCurve σ s₀ 1)).toReal := by
      refine integratedDist_le_of_isAdmissibleCurve hadm₂ ENNReal.toReal_nonneg ?_
      rw [ENNReal.ofReal_toReal hfin₂]
    linarith

/-! ### Subsection C: Tubular collar coordinates, inverse identities, and gauge comparison -/

private noncomputable def collarProj {n : ℕ} (U : Set (Cn n)) (x : Cn n) : Cn n :=
  x - (signedDist U x : ℂ) • realGrad (signedDist U) x

private noncomputable def collarDepth {n : ℕ} (U : Set (Cn n)) (r₀ : ℝ) (x : Cn n) : ℝ :=
  -Real.log (bdist U x / r₀)

private lemma contDiffOn_collarProj {n : ℕ} {U : Set (Cn n)} {r_tub : ℝ}
    (hcd : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub)) :
    ContDiffOn ℝ 1 (collarProj U) (tubularNbhd U r_tub) := by
  have hsd1 : ContDiffOn ℝ 1 (signedDist U) (tubularNbhd U r_tub) := hcd.of_le (by norm_num)
  have hnu1 : ContDiffOn ℝ 1 (outwardUnitNormal U) (tubularNbhd U r_tub) :=
    contDiffOn_outwardUnitNormal le_rfl hcd
  have heq : collarProj U = fun x => x - signedDist U x • outwardUnitNormal U x := by
    ext x k
    simp [collarProj, outwardUnitNormal, Complex.coe_smul]
  rw [heq]
  exact contDiffOn_id.sub (hsd1.smul hnu1)

private lemma local_lipschitz_of_contDiffOn_one {E F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {V : Set E} (hV : IsOpen V) {g : E → F'} (hg : ContDiffOn ℝ 1 g V)
    {x : E} (hx : x ∈ V) :
    ∃ r > 0, ∃ L : ℝ≥0, Metric.ball x r ⊆ V ∧ LipschitzOnWith L g (Metric.ball x r) := by
  let L : ℝ≥0 := ‖fderiv ℝ g x‖₊ + 1
  have hlt : ‖fderiv ℝ g x‖₊ < L := lt_add_one _
  have hcont_fd : ContinuousAt (fderiv ℝ g) x :=
    (hg.continuousOn_fderiv_of_isOpen hV le_rfl).continuousAt (hV.mem_nhds hx)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ V ∧ ‖fderiv ℝ g y‖₊ < L :=
    Filter.inter_mem (hV.mem_nhds hx) (hcont_fd.nnnorm.eventually (gt_mem_nhds hlt))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r, hr, L, fun y hy => (hsub hy).1, ?_⟩
  exact (convex_ball x r).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun y hy => (hg.contDiffAt (hV.mem_nhds (hsub hy).1)).differentiableAt one_ne_zero)
    (fun y hy => (hsub hy).2.le)

private lemma exists_lipschitzOnWith_of_isCompact_contDiffOn_one {E F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {V K : Set E} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {g : E → F'} (hg : ContDiffOn ℝ 1 g V) :
    ∃ L : ℝ≥0, LipschitzOnWith L g K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, by simp⟩
  have hloc : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r) := by
    intro x hx
    obtain ⟨r, hr, L, _, hlip⟩ := local_lipschitz_of_contDiffOn_one hV hg (hKV hx)
    exact ⟨r, hr, L, hlip⟩
  choose! rOf hrOf LOf hLipOf using hloc
  have hnhds : ∀ x ∈ K, Metric.ball x (rOf x / 2) ∈ 𝓝 x :=
    fun x hx => Metric.ball_mem_nhds x (half_pos (hrOf x hx))
  obtain ⟨t, htK, ht_cov⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (rOf x / 2)) hnhds
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    rcases mem_iUnion₂.mp (ht_cov hx₀) with ⟨x, hxt, _⟩
    exact ⟨x, hxt⟩
  let δ : ℝ := t.inf' ht_ne (fun x => rOf x / 2)
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff ht_ne).mpr fun x hxt => half_pos (hrOf x (htK x hxt))
  let L₁ : ℝ≥0 := t.sup LOf
  have hgK_bdd : Bornology.IsBounded (g '' K) :=
    (hK.image_of_continuousOn (hg.continuousOn.mono hKV)).isBounded
  let D : ℝ := max 0 (Metric.diam (g '' K))
  have hD_nn : 0 ≤ D := le_max_left _ _
  let L₂ : ℝ≥0 := ⟨D / δ, div_nonneg hD_nn hδ_pos.le⟩
  refine ⟨max L₁ L₂, LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  rcases lt_or_ge (dist y z) δ with hlt | hge
  · rcases mem_iUnion₂.mp (ht_cov hy) with ⟨x, hxt, hy_ball⟩
    have hxK : x ∈ K := htK x hxt
    have hδ_le : δ ≤ rOf x / 2 := Finset.inf'_le _ hxt
    have hy_full : y ∈ Metric.ball x (rOf x) :=
      Metric.ball_subset_ball (half_le_self (hrOf x hxK).le) hy_ball
    have hz_full : z ∈ Metric.ball x (rOf x) := by
      rw [Metric.mem_ball] at hy_ball ⊢
      rw [dist_comm] at hlt
      linarith [dist_triangle z y x]
    have hlip_yz := (lipschitzOnWith_iff_dist_le_mul.mp (hLipOf x hxK)) y hy_full z hz_full
    have hL_le : (LOf x : ℝ) ≤ ((max L₁ L₂ : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr ((Finset.le_sup hxt).trans (le_max_left L₁ L₂))
    exact hlip_yz.trans (mul_le_mul_of_nonneg_right hL_le dist_nonneg)
  · have hdiam : dist (g y) (g z) ≤ D :=
      (Metric.dist_le_diam_of_mem hgK_bdd (mem_image_of_mem g hy) (mem_image_of_mem g hz)).trans
        (le_max_right _ _)
    have hL₂_le : D / δ ≤ ((max L₁ L₂ : ℝ≥0) : ℝ) := by
      change (L₂ : ℝ) ≤ ((max L₁ L₂ : ℝ≥0) : ℝ)
      exact NNReal.coe_le_coe.mpr (le_max_right L₁ L₂)
    calc dist (g y) (g z) ≤ D := hdiam
      _ = (D / δ) * δ := by field_simp [hδ_pos.ne']
      _ ≤ (D / δ) * dist y z := mul_le_mul_of_nonneg_left hge (div_nonneg hD_nn hδ_pos.le)
      _ ≤ ((max L₁ L₂ : ℝ≥0) : ℝ) * dist y z := mul_le_mul_of_nonneg_right hL₂_le dist_nonneg

private lemma lipschitzOnWith_collarDepth {n : ℕ} (U : Set (Cn n)) {r₀ ε : ℝ}
    (hr₀ : 0 < r₀) (hε : 0 < ε) :
    LipschitzOnWith ⟨1 / ε, div_nonneg zero_le_one hε.le⟩
      (collarDepth U r₀) {x : Cn n | ε ≤ bdist U x} := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have haux : ∀ u v : Cn n, ε ≤ bdist U u → bdist U u ≤ bdist U v →
      |collarDepth U r₀ u - collarDepth U r₀ v| ≤ (1 / ε) * dist u v := by
    intro u v hu huv
    have hbu : 0 < bdist U u := hε.trans_le hu
    have hbv : 0 < bdist U v := hbu.trans_le huv
    have hlog_le : Real.log (bdist U u / r₀) ≤ Real.log (bdist U v / r₀) :=
      Real.log_le_log (div_pos hbu hr₀) (div_le_div_of_nonneg_right huv hr₀.le)
    have hdiff_eq : collarDepth U r₀ u - collarDepth U r₀ v =
        Real.log (bdist U v / bdist U u) := by
      unfold collarDepth
      rw [neg_sub_neg, ← Real.log_div (div_pos hbv hr₀).ne' (div_pos hbu hr₀).ne']
      congr 1
      field_simp [hr₀.ne']
    have hdiff_nn : 0 ≤ collarDepth U r₀ u - collarDepth U r₀ v := by
      unfold collarDepth; linarith
    have hlog_sub_one : Real.log (bdist U v / bdist U u) ≤ bdist U v / bdist U u - 1 := by
      have h := Real.add_one_le_exp (Real.log (bdist U v / bdist U u))
      rw [Real.exp_log (div_pos hbv hbu)] at h
      linarith
    rw [abs_of_nonneg hdiff_nn, hdiff_eq]
    calc Real.log (bdist U v / bdist U u)
        ≤ bdist U v / bdist U u - 1 := hlog_sub_one
      _ = (bdist U v - bdist U u) / bdist U u := by field_simp [hbu.ne']
      _ ≤ (bdist U v - bdist U u) / ε :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr huv) hε hu
      _ ≤ |bdist U v - bdist U u| / ε :=
          div_le_div_of_nonneg_right (le_abs_self _) hε.le
      _ ≤ dist u v / ε := by
          refine div_le_div_of_nonneg_right ?_ hε.le
          rw [abs_sub_comm]
          exact abs_bdist_sub_bdist_le U u v
      _ = (1 / ε) * dist u v := by ring
  rw [Real.dist_eq]
  rcases le_total (bdist U x) (bdist U y) with hxy | hyx
  · exact haux x y hx hxy
  · rw [abs_sub_comm, dist_comm]
    exact haux y x hy hyx

private lemma collar_forward_inverse {n : ℕ} {U : Set (Cn n)} {r₀ r_tub : ℝ}
    (hr₀ : 0 < r₀) (hr_tub : r₀ < r_tub)
    (hcd : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub))
    (hunit : ∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1)
    (hray : ∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
      signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s)
    {p : Cn n} (hp : p ∈ frontier U) {t : ℝ} (ht : 0 ≤ t) :
    collarProj U (normalCollarMap U r₀ p t) = p ∧
      collarDepth U r₀ (normalCollarMap U r₀ p t) = t := by
  have hr_tub_pos : 0 < r_tub := hr₀.trans hr_tub
  set z := normalCollarMap U r₀ p t
  set r := r₀ * Real.exp (-t)
  have hr_pos : 0 < r := mul_pos hr₀ (Real.exp_pos _)
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hr_lt : r < r_tub := (mul_le_of_le_one_right hr₀.le hexp_le).trans_lt hr_tub
  have hb_z : bdist U z = r := bdist_normalCollarMap hray hp hr₀.le hr_tub ht
  have hdepth : collarDepth U r₀ z = t := by
    unfold collarDepth
    rw [hb_z, mul_div_cancel_left₀ _ hr₀.ne', Real.log_exp, neg_neg]
  have hz_tub : z ∈ tubularNbhd U r_tub := (mem_tubularNbhd_iff U r_tub z).mpr ⟨⟨p, hp⟩, hb_z ▸ hr_lt⟩
  have hp_tub : p ∈ tubularNbhd U r_tub := frontier_subset_tubularNbhd hr_tub_pos hp
  have hsd_z : signedDist U z = -r :=
    signedDist_normalCollarPt hray hp (by rwa [abs_of_pos hr_pos])
  let φ : ℝ → Cn n := fun u => p + (u : ℂ) • outwardUnitNormal U p
  have hφ_at : φ (-r) = z := by
    change p + ((-r : ℝ) : ℂ) • outwardUnitNormal U p = p - (r : ℂ) • outwardUnitNormal U p
    rw [Complex.coe_smul, Complex.coe_smul, neg_smul, ← sub_eq_add_neg]
  have h_ev : (signedDist U ∘ φ) =ᶠ[𝓝 (-r)] id := by
    have hnhds : Ioo (-r_tub) r_tub ∈ 𝓝 (-r) :=
      isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
    filter_upwards [hnhds] with u hu
    exact hray p hp u (abs_lt.mpr hu)
  have hd_id : HasDerivAt (signedDist U ∘ φ) 1 (-r) :=
    (hasDerivAt_id (-r)).congr_of_eventuallyEq h_ev
  have hd_sd : DifferentiableAt ℝ (signedDist U) z :=
    (hcd.contDiffAt ((isOpen_tubularNbhd U r_tub).mem_nhds hz_tub)).differentiableAt (by norm_num)
  have hd_φ : HasDerivAt φ (outwardUnitNormal U p) (-r) := by
    have heq : φ = fun u : ℝ => p + u • outwardUnitNormal U p := by
      ext u k; simp [φ]
    rw [heq]
    simpa using ((hasDerivAt_id (-r)).smul_const (outwardUnitNormal U p)).const_add p
  have hd_sd' : HasFDerivAt (signedDist U) (fderiv ℝ (signedDist U) z) (φ (-r)) := by
    rw [hφ_at]; exact hd_sd.hasFDerivAt
  have hd_comp : HasDerivAt (signedDist U ∘ φ)
      (fderiv ℝ (signedDist U) z (outwardUnitNormal U p)) (-r) :=
    hd_sd'.comp_hasDerivAt (-r) hd_φ
  have hinner_eq : (⟪realGrad (signedDist U) z, outwardUnitNormal U p⟫_ℂ).re = 1 := by
    rw [re_inner_realGrad]
    exact hd_comp.unique hd_id
  have hnorm_z : ‖realGrad (signedDist U) z‖ = 1 := hunit z hz_tub
  have hnorm_p : ‖outwardUnitNormal U p‖ = 1 := hunit p hp_tub
  have hsq_zero : ‖realGrad (signedDist U) z - outwardUnitNormal U p‖ ^ 2 = 0 := by
    set g₁ := realGrad (signedDist U) z
    set g₂ := outwardUnitNormal U p
    have hself : ∀ w : Cn n, (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := fun w => by
      rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    have hsym : (⟪g₂, g₁⟫_ℂ).re = (⟪g₁, g₂⟫_ℂ).re := by
      rw [← inner_conj_symm g₂ g₁, Complex.conj_re]
    calc ‖g₁ - g₂‖ ^ 2
        = (⟪g₁ - g₂, g₁ - g₂⟫_ℂ).re := (hself _).symm
      _ = (⟪g₁, g₁⟫_ℂ).re - (⟪g₁, g₂⟫_ℂ).re - ((⟪g₂, g₁⟫_ℂ).re - (⟪g₂, g₂⟫_ℂ).re) := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right]
          simp only [Complex.sub_re]
      _ = ‖g₁‖ ^ 2 - 2 * (⟪g₁, g₂⟫_ℂ).re + ‖g₂‖ ^ 2 := by
          rw [hself g₁, hself g₂, hsym]; ring
      _ = 0 := by rw [hnorm_z, hnorm_p, hinner_eq]; ring
  have hgrad_eq : realGrad (signedDist U) z = outwardUnitNormal U p :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
  refine ⟨?_, hdepth⟩
  unfold collarProj
  rw [hsd_z, hgrad_eq]
  change (p - (r : ℂ) • outwardUnitNormal U p) - ((-r : ℝ) : ℂ) • outwardUnitNormal U p = p
  simp

private lemma collar_backward_inverse {n : ℕ} (hn : 1 ≤ n) {U : Set (Cn n)}
    (hb : Bornology.IsBounded U) (hD : IsDomain U) {r₀ r_tub : ℝ}
    (hr₀ : 0 < r₀) (hr_tub : r₀ < r_tub)
    (hret : ∀ x ∈ tubularNbhd U r_tub,
      x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
        outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
          realGrad (signedDist U) x)
    {x : Cn n} (hxU : x ∈ U) (hxb : bdist U x ≤ r₀) :
    collarProj U x ∈ frontier U ∧
      0 ≤ collarDepth U r₀ x ∧
      normalCollarMap U r₀ (collarProj U x) (collarDepth U r₀ x) = x := by
  have hfr_ne : (frontier U).Nonempty := frontier_nonempty_of_isBounded hn hD.nonempty hb
  have hbx_pos : 0 < bdist U x := bdist_pos_of_isBounded hn hD.isOpen hb hxU
  have hx_tub : x ∈ tubularNbhd U r_tub :=
    (mem_tubularNbhd_iff U r_tub x).mpr ⟨hfr_ne, hxb.trans_lt hr_tub⟩
  obtain ⟨hproj_fr, hnu_eq⟩ := hret x hx_tub
  have hsd_x : signedDist U x = -bdist U x := by
    simp [signedDist, subset_closure hxU]
  have hdepth_nn : 0 ≤ collarDepth U r₀ x := by
    unfold collarDepth
    rw [neg_nonneg]
    exact Real.log_nonpos (div_pos hbx_pos hr₀).le ((div_le_one hr₀).mpr hxb)
  refine ⟨hproj_fr, hdepth_nn, ?_⟩
  unfold normalCollarMap normalCollarPt collarDepth collarProj
  rw [neg_neg, Real.exp_log (div_pos hbx_pos hr₀), mul_div_cancel₀ _ hr₀.ne', hnu_eq, hsd_x]
  simp

private lemma collar_curve_chain_rule {n : ℕ} {U : Set (Cn n)} {r₀ r_tub : ℝ}
    (hr_tub_pos : 0 < r_tub)
    (hcd : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub))
    {p_curve : ℝ → Cn n} {t_curve : ℝ → ℝ} {vp : Cn n} {vt s : ℝ}
    (hp_s : p_curve s ∈ frontier U)
    (hp_ev : ∀ᶠ u in 𝓝 s, p_curve u ∈ frontier U)
    (hdp : HasDerivAt p_curve vp s)
    (hdt : HasDerivAt t_curve vt s) :
    (⟪outwardUnitNormal U (p_curve s), vp⟫_ℂ).re = 0 ∧
      HasDerivAt (fun u => normalCollarMap U r₀ (p_curve u) (t_curve u))
        (fderiv ℝ (fun q => normalCollarMap U r₀ q (t_curve s)) (p_curve s) vp +
          (vt : ℂ) • fderiv ℝ (normalCollarMap U r₀ (p_curve s)) (t_curve s) 1) s := by
  set p := p_curve s
  set t := t_curve s
  have hp_tub : p ∈ tubularNbhd U r_tub := frontier_subset_tubularNbhd hr_tub_pos hp_s
  have hd_sd : DifferentiableAt ℝ (signedDist U) p :=
    (hcd.contDiffAt ((isOpen_tubularNbhd U r_tub).mem_nhds hp_tub)).differentiableAt (by norm_num)
  have hsd_zero_ev : (signedDist U ∘ p_curve) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
    filter_upwards [hp_ev] with u hu
    exact signedDist_eq_zero_of_mem_frontier hu
  have hd_zero : HasDerivAt (signedDist U ∘ p_curve) 0 s :=
    (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hsd_zero_ev
  have hd_sd_comp : HasDerivAt (signedDist U ∘ p_curve) (fderiv ℝ (signedDist U) p vp) s :=
    hd_sd.hasFDerivAt.comp_hasDerivAt s hdp
  have htan : (⟪outwardUnitNormal U p, vp⟫_ℂ).re = 0 := by
    rw [outwardUnitNormal, re_inner_realGrad]
    exact hd_sd_comp.unique hd_zero
  have hd_nu : DifferentiableAt ℝ (outwardUnitNormal U) p :=
    differentiableAt_outwardUnitNormal le_rfl hr_tub_pos hcd hp_s
  let L_nu : Cn n →L[ℝ] Cn n := fderiv ℝ (outwardUnitNormal U) p
  set r := r₀ * Real.exp (-t)
  have hfd_q : fderiv ℝ (fun q => normalCollarMap U r₀ q t) p vp = vp - r • L_nu vp := by
    have heq_q : (fun q => normalCollarMap U r₀ q t) =
        fun q => q - r • outwardUnitNormal U q := by
      ext q k; simp [normalCollarMap, normalCollarPt, r]
    have hfd : HasFDerivAt (fun q => q - r • outwardUnitNormal U q)
        (ContinuousLinearMap.id ℝ (Cn n) - r • L_nu) p :=
      (hasFDerivAt_id p).sub (hd_nu.hasFDerivAt.const_smul r)
    rw [heq_q, hfd.fderiv]
    simp
  have hfd_t : fderiv ℝ (normalCollarMap U r₀ p) t 1 = r • outwardUnitNormal U p := by
    have heq_t : normalCollarMap U r₀ p =
        fun τ : ℝ => p - (r₀ * Real.exp (-τ)) • outwardUnitNormal U p := by
      ext τ k; simp [normalCollarMap, normalCollarPt]
    have hd_r : HasDerivAt (fun τ : ℝ => r₀ * Real.exp (-τ)) (-r) t := by
      have h1 : HasDerivAt (fun τ : ℝ => Real.exp (-τ)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have h2 := h1.const_mul r₀
      simpa [r] using h2
    have hd_pt : HasDerivAt (normalCollarMap U r₀ p) (r • outwardUnitNormal U p) t := by
      rw [heq_t]
      have h3 := (hd_r.smul_const (outwardUnitNormal U p)).const_sub p
      simpa [neg_smul] using h3
    simpa using congr_arg (fun L : ℝ →L[ℝ] Cn n => L 1) hd_pt.hasFDerivAt.fderiv
  have hd_curve_r : HasDerivAt (fun u : ℝ => r₀ * Real.exp (-t_curve u)) (-r * vt) s := by
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (-t_curve u)) (Real.exp (-t) * (-vt)) s :=
      hdt.neg.exp
    have h2 := h1.const_mul r₀
    convert h2 using 1
    dsimp [r]; ring
  have hd_curve_nu : HasDerivAt (fun u : ℝ => outwardUnitNormal U (p_curve u)) (L_nu vp) s :=
    hd_nu.hasFDerivAt.comp_hasDerivAt s hdp
  have hd_total : HasDerivAt (fun u => normalCollarMap U r₀ (p_curve u) (t_curve u))
      (vp - (r • L_nu vp + (-r * vt) • outwardUnitNormal U p)) s := by
    have heq : (fun u => normalCollarMap U r₀ (p_curve u) (t_curve u)) =
        fun u => p_curve u - (r₀ * Real.exp (-t_curve u)) • outwardUnitNormal U (p_curve u) := by
      ext u k; simp [normalCollarMap, normalCollarPt]
    rw [heq]
    exact hdp.sub (hd_curve_r.smul hd_curve_nu)
  refine ⟨htan, ?_⟩
  rw [hfd_q, hfd_t, Complex.coe_smul]
  convert hd_total using 1
  rw [smul_smul, neg_mul, neg_smul, sub_add_eq_sub_sub, sub_neg_eq_add, mul_comm vt r]

private lemma H_zero_and_nonneg {n : ℕ} {U : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v) :
    (∀ t ≥ 0, ∀ p ∈ frontier U, H t p 0 = 0) ∧
    (∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → 0 ≤ H t p v) := by
  have h0 : ∀ t ≥ 0, ∀ p ∈ frontier U, H t p 0 = 0 := by
    intro t ht p hp
    have h := hhom t ht p hp 0 (by simp) 0
    simpa using h
  refine ⟨h0, fun t ht p hp v htan => ?_⟩
  by_cases hv : v = 0
  · rw [hv, h0 t ht p hp]
  · exact (hpos t ht p hp v htan hv).le

private lemma backward_collar_curve_bounds {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Cn n)} (hb : Bornology.IsBounded U) (hD : IsDomain U)
    {r₀ r_tub : ℝ} (hr₀ : 0 < r₀) (hr_tub : r₀ < r_tub)
    (hcd : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub))
    (hret : ∀ x ∈ tubularNbhd U r_tub,
      x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
        outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
          realGrad (signedDist U) x)
    {F : Cn n → Cn n → ℝ} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    {c C : ℝ} (hc : 0 < c)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
      F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
        C * (|a| + H t p v))
    {x y : Cn n} {γ : ℝ → Cn n} (hγ : IsAdmissibleCurve U x y γ)
    (hγ_col : ∀ s ∈ Icc (0 : ℝ) 1, bdist U (γ s) ≤ r₀) :
    collarProj U y ∈ connectedComponentIn (frontier U) (collarProj U x) ∧
      ENNReal.ofReal (c * |collarDepth U r₀ y - collarDepth U r₀ x|) ≤ gaugeLength F γ ∧
      ∃ σ_col : ℝ → Cn n × ℝ,
        IsAdmissibleCurve
          (connectedComponentIn (frontier U) (collarProj U x) ×ˢ Ici (0 : ℝ))
          (collarProj U x, collarDepth U r₀ x) (collarProj U y, collarDepth U r₀ y) σ_col ∧
        ENNReal.ofReal c * gaugeLength (collarGauge H) σ_col ≤ gaugeLength F γ := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  rcases hb.subset_closedBall (0 : Cn n) with ⟨R_ball, hR_ball⟩
  have hfr_ne : (frontier U).Nonempty := frontier_nonempty_of_isBounded hn hD.nonempty hb
  have hr_tub_pos : 0 < r_tub := hr₀.trans hr_tub
  obtain ⟨_, hH_nn⟩ := H_zero_and_nonneg hhom hpos
  obtain ⟨⟨K_γ, hK_γ⟩, hγ0, hγ1, hγ_mem⟩ := hγ
  let K_col : Set (Cn n) := {z ∈ closure U | bdist U z ≤ r₀}
  have hK_col_cl : IsClosed K_col :=
    isClosed_closure.inter (isClosed_le (continuous_bdist U) continuous_const)
  have hK_col_comp : IsCompact K_col :=
    (isCompact_closedBall (0 : Cn n) R_ball).of_isClosed_subset hK_col_cl
      (inter_subset_left.trans (closure_minimal hR_ball Metric.isClosed_closedBall))
  have hK_col_tub : K_col ⊆ tubularNbhd U r_tub :=
    fun z hz => (mem_tubularNbhd_iff U r_tub z).mpr ⟨hfr_ne, hz.2.trans_lt hr_tub⟩
  obtain ⟨L_π, hLip_π⟩ := exists_lipschitzOnWith_of_isCompact_contDiffOn_one
    (isOpen_tubularNbhd U r_tub) hK_col_comp hK_col_tub (contDiffOn_collarProj hcd)
  have hcont_bdist_γ : ContinuousOn (fun s => bdist U (γ s)) (Icc (0 : ℝ) 1) :=
    ((continuous_bdist U).comp hK_γ.continuous).continuousOn
  obtain ⟨s_min, hs_min, hmin_bdist⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hcont_bdist_γ
  let ε : ℝ := bdist U (γ s_min)
  have hε_pos : 0 < ε := bdist_pos_of_isBounded hn hD.isOpen hb (hγ_mem s_min hs_min)
  have hLip_τ := lipschitzOnWith_collarDepth U hr₀ hε_pos
  let p_c : ℝ → Cn n := fun s => collarProj U (γ (clampUnit s))
  let t_c : ℝ → ℝ := fun s => collarDepth U r₀ (γ (clampUnit s))
  have hγ_cl_in_K : ∀ s : ℝ, γ (clampUnit s) ∈ K_col := fun s =>
    ⟨subset_closure (hγ_mem _ (clampUnit_mem_Icc s)), hγ_col _ (clampUnit_mem_Icc s)⟩
  have hγ_cl_ge_ε : ∀ s : ℝ, ε ≤ bdist U (γ (clampUnit s)) :=
    fun s => hmin_bdist (clampUnit_mem_Icc s)
  have hp_lip : LipschitzWith (L_π * K_γ) p_c := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ => ?_
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hLip_π)
      _ (hγ_cl_in_K s₁) _ (hγ_cl_in_K s₂)
    have h2 := hK_γ.dist_le_mul (clampUnit s₁) (clampUnit s₂)
    have h3 := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_clampUnit) s₁ s₂
    rw [NNReal.coe_one, one_mul] at h3
    calc dist (p_c s₁) (p_c s₂)
        ≤ (L_π : ℝ) * dist (γ (clampUnit s₁)) (γ (clampUnit s₂)) := h1
      _ ≤ (L_π : ℝ) * ((K_γ : ℝ) * dist (clampUnit s₁) (clampUnit s₂)) :=
          mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L_π)
      _ ≤ (L_π : ℝ) * ((K_γ : ℝ) * dist s₁ s₂) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg K_γ)) (NNReal.coe_nonneg L_π)
      _ = ((L_π * K_γ : ℝ≥0) : ℝ) * dist s₁ s₂ := by push_cast; ring
  let L_τ : ℝ≥0 := ⟨1 / ε, div_nonneg zero_le_one hε_pos.le⟩
  have ht_lip : LipschitzWith (L_τ * K_γ) t_c := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ => ?_
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hLip_τ)
      _ (hγ_cl_ge_ε s₁) _ (hγ_cl_ge_ε s₂)
    have h2 := hK_γ.dist_le_mul (clampUnit s₁) (clampUnit s₂)
    have h3 := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_clampUnit) s₁ s₂
    rw [NNReal.coe_one, one_mul] at h3
    calc dist (t_c s₁) (t_c s₂)
        ≤ (L_τ : ℝ) * dist (γ (clampUnit s₁)) (γ (clampUnit s₂)) := h1
      _ ≤ (L_τ : ℝ) * ((K_γ : ℝ) * dist (clampUnit s₁) (clampUnit s₂)) :=
          mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg L_τ)
      _ ≤ (L_τ : ℝ) * ((K_γ : ℝ) * dist s₁ s₂) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h3 (NNReal.coe_nonneg K_γ)) (NNReal.coe_nonneg L_τ)
      _ = ((L_τ * K_γ : ℝ≥0) : ℝ) * dist s₁ s₂ := by push_cast; ring
  have hp_mem_fr : ∀ s : ℝ, p_c s ∈ frontier U := fun s =>
    (collar_backward_inverse hn hb hD hr₀ hr_tub hret
      (hγ_mem _ (clampUnit_mem_Icc s)) (hγ_col _ (clampUnit_mem_Icc s))).1
  have ht_nonneg : ∀ s : ℝ, 0 ≤ t_c s := fun s =>
    (collar_backward_inverse hn hb hD hr₀ hr_tub hret
      (hγ_mem _ (clampUnit_mem_Icc s)) (hγ_col _ (clampUnit_mem_Icc s))).2.1
  have hp_in_comp : ∀ s ∈ Icc (0 : ℝ) 1,
      p_c s ∈ connectedComponentIn (frontier U) (collarProj U x) := by
    have himg_pre : IsPreconnected (p_c '' Icc (0 : ℝ) 1) :=
      (isConnected_Icc zero_le_one).isPreconnected.image _ hp_lip.continuous.continuousOn
    have hx_img : collarProj U x ∈ p_c '' Icc (0 : ℝ) 1 :=
      ⟨0, left_mem_Icc.mpr zero_le_one, by simp [p_c, clampUnit, hγ0]⟩
    have himg_sub : p_c '' Icc (0 : ℝ) 1 ⊆ frontier U := by
      rintro _ ⟨s, _, rfl⟩; exact hp_mem_fr s
    have hcomp := himg_pre.subset_connectedComponentIn hx_img himg_sub
    exact fun s hs => hcomp ⟨s, hs, rfl⟩
  have hy_comp : collarProj U y ∈ connectedComponentIn (frontier U) (collarProj U x) := by
    have h1 := hp_in_comp 1 (right_mem_Icc.mpr zero_le_one)
    simpa [p_c, clampUnit, hγ1] using h1
  let σ_col : ℝ → Cn n × ℝ := fun s => (p_c s, t_c s)
  have hσ_col_adm : IsAdmissibleCurve
      (connectedComponentIn (frontier U) (collarProj U x) ×ˢ Ici (0 : ℝ))
      (collarProj U x, collarDepth U r₀ x) (collarProj U y, collarDepth U r₀ y) σ_col := by
    refine ⟨⟨max (L_π * K_γ) (L_τ * K_γ), ?_⟩, ?_, ?_, ?_⟩
    · refine LipschitzWith.of_dist_le_mul fun s₁ s₂ => ?_
      rw [Prod.dist_eq]
      exact max_le
        ((hp_lip.dist_le_mul s₁ s₂).trans (mul_le_mul_of_nonneg_right
          (NNReal.coe_le_coe.mpr (le_max_left _ _)) dist_nonneg))
        ((ht_lip.dist_le_mul s₁ s₂).trans (mul_le_mul_of_nonneg_right
          (NNReal.coe_le_coe.mpr (le_max_right _ _)) dist_nonneg))
    · simp [σ_col, p_c, t_c, clampUnit, hγ0]
    · simp [σ_col, p_c, t_c, clampUnit, hγ1]
    · exact fun s hs => ⟨hp_in_comp s hs, ht_nonneg s⟩
  have hae_diff : ∀ᵐ s : ℝ,
      DifferentiableAt ℝ p_c s ∧ DifferentiableAt ℝ t_c s := by
    filter_upwards [lipschitz_cn_ae_differentiableAt hp_lip,
      lipschitz_ae_differentiableAt ht_lip] with s h1 h2
    exact ⟨h1, h2⟩
  have hae_split : ∀ᵐ s : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1),
      c * (|deriv t_c s| + H (t_c s) (p_c s) (deriv p_c s)) ≤ F (γ s) (deriv γ s) ∧
      c * |deriv t_c s| ≤ F (γ s) (deriv γ s) ∧
      deriv σ_col s = (deriv p_c s, deriv t_c s) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_diff] with s ⟨hd_p, hd_t⟩ hs
    have hd_σ : HasDerivAt σ_col (deriv p_c s, deriv t_c s) s := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hsl : slope σ_col s = fun u => (slope p_c s u, slope t_c s u) := by
        ext u <;> simp [σ_col, slope_fun_def]
      rw [hsl]
      exact (hasDerivAt_iff_tendsto_slope.mp hd_p.hasDerivAt).prodMk_nhds
        (hasDerivAt_iff_tendsto_slope.mp hd_t.hasDerivAt)
    obtain ⟨htan, hd_map⟩ := collar_curve_chain_rule (r₀ := r₀) hr_tub_pos hcd
      (hp_mem_fr s) (Eventually.of_forall hp_mem_fr) hd_p.hasDerivAt hd_t.hasDerivAt
    have heq_γ : (fun u => normalCollarMap U r₀ (p_c u) (t_c u)) =ᶠ[𝓝 s] γ := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      have hcl : clampUnit u = u := clampUnit_eq_self ⟨hu.1.le, hu.2.le⟩
      dsimp [p_c, t_c]
      rw [hcl]
      exact (collar_backward_inverse hn hb hD hr₀ hr_tub hret
        (hγ_mem u ⟨hu.1.le, hu.2.le⟩) (hγ_col u ⟨hu.1.le, hu.2.le⟩)).2.2
    have hd_γ_eq : deriv γ s =
        fderiv ℝ (fun q => normalCollarMap U r₀ q (t_c s)) (p_c s) (deriv p_c s) +
          ((deriv t_c s : ℝ) : ℂ) • fderiv ℝ (normalCollarMap U r₀ (p_c s)) (t_c s) 1 :=
      (hd_map.congr_of_eventuallyEq heq_γ.symm).deriv
    have hγs_eq : γ s = normalCollarMap U r₀ (p_c s) (t_c s) := by
      have hcl : clampUnit s = s := clampUnit_eq_self ⟨hs.1.le, hs.2.le⟩
      dsimp [p_c, t_c]; rw [hcl]
      exact (collar_backward_inverse hn hb hD hr₀ hr_tub hret
        (hγ_mem s ⟨hs.1.le, hs.2.le⟩) (hγ_col s ⟨hs.1.le, hs.2.le⟩)).2.2.symm
    have hlo := (hsplit (p_c s) (hp_mem_fr s) (t_c s) (ht_nonneg s)
      (deriv p_c s) htan (deriv t_c s)).1
    rw [← hd_γ_eq, ← hγs_eq] at hlo
    have hH_pos0 : 0 ≤ H (t_c s) (p_c s) (deriv p_c s) :=
      hH_nn (t_c s) (ht_nonneg s) (p_c s) (hp_mem_fr s) (deriv p_c s) htan
    exact ⟨hlo, (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH_pos0) hc.le).trans hlo,
      hd_σ.deriv⟩
  have hdepth_bound : ENNReal.ofReal (c * |collarDepth U r₀ y - collarDepth U r₀ x|) ≤
      gaugeLength F γ := by
    have htc_diff : t_c 1 - t_c 0 = collarDepth U r₀ y - collarDepth U r₀ x := by
      simp [t_c, clampUnit, hγ0, hγ1]
    calc ENNReal.ofReal (c * |collarDepth U r₀ y - collarDepth U r₀ x|)
        = ENNReal.ofReal c * ENNReal.ofReal |t_c 1 - t_c 0| := by
            rw [htc_diff, ENNReal.ofReal_mul hc.le]
      _ ≤ ENNReal.ofReal c * ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv t_c s| :=
            mul_le_mul_right (lipschitz_abs_sub_le_lintegral_deriv ht_lip) _
      _ = ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (c * |deriv t_c s|) := by
            rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
              ← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
            exact lintegral_congr_ae (ae_of_all _ fun s => (ENNReal.ofReal_mul hc.le).symm)
      _ ≤ ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (F (γ s) (deriv γ s)) := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae_split] with s hs using ENNReal.ofReal_le_ofReal hs.2.1
      _ = gaugeLength F γ := by
            unfold gaugeLength
            rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hcol_bound : ENNReal.ofReal c * gaugeLength (collarGauge H) σ_col ≤ gaugeLength F γ := by
    unfold gaugeLength
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
      ← lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top]
    refine lintegral_mono_ae ?_
    filter_upwards [hae_split] with s ⟨hlo, _, hd_eq⟩
    rw [← ENNReal.ofReal_mul hc.le]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [σ_col, collarGauge, hd_eq] using hlo
  exact ⟨hy_comp, hdepth_bound, σ_col, hσ_col_adm, hcol_bound⟩

private lemma forward_collar_dist_le {n : ℕ}
    {U : Set (Cn n)} (hb : Bornology.IsBounded U) (hD : IsDomain U)
    {r₀ r_tub : ℝ} (hr₀ : 0 < r₀) (hr_tub : r₀ < r_tub)
    (hcd : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub))
    (hunit : ∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1)
    (hray : ∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
      signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s)
    {F : Cn n → Cn n → ℝ} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
      F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
        C * (|a| + H t p v))
    {p : Cn n} (_hp : p ∈ frontier U)
    (hm_arm : IsMetricOn
      (integratedDist (connectedComponentIn (frontier U) p ×ˢ Ici (0 : ℝ)) (collarGauge H))
      (connectedComponentIn (frontier U) p ×ˢ Ici (0 : ℝ)))
    {pt₁ pt₂ : Cn n × ℝ}
    (hpt₁ : pt₁ ∈ connectedComponentIn (frontier U) p ×ˢ Ici (0 : ℝ))
    (hpt₂ : pt₂ ∈ connectedComponentIn (frontier U) p ×ˢ Ici (0 : ℝ)) :
    integratedDist U F (normalCollarMap U r₀ pt₁.1 pt₁.2) (normalCollarMap U r₀ pt₂.1 pt₂.2) ≤
      C * integratedDist (connectedComponentIn (frontier U) p ×ˢ Ici (0 : ℝ))
            (collarGauge H) pt₁ pt₂ := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  rcases hb.subset_closedBall (0 : Cn n) with ⟨R_ball, hR_ball⟩
  have hr_tub_pos : 0 < r_tub := hr₀.trans hr_tub
  have hC_pos : 0 < C := hc.trans_le hC
  obtain ⟨hH0, _⟩ := H_zero_and_nonneg hhom hpos
  let X_p : Set (Cn n × ℝ) := connectedComponentIn (frontier U) p ×ˢ Ici (0 : ℝ)
  have hX_sub : ∀ qt ∈ X_p, qt.1 ∈ frontier U ∧ 0 ≤ qt.2 :=
    fun qt hqt => ⟨connectedComponentIn_subset (frontier U) p hqt.1, hqt.2⟩
  have hed_ne_top : integratedEdist X_p (collarGauge H) pt₁ pt₂ ≠ ⊤ := by
    by_cases heq : pt₁ = pt₂
    · subst heq
      have h0 : gaugeLength (collarGauge H) (fun _ => pt₁) = 0 := by
        refine gaugeLength_const_eq_zero ?_
        have h := hX_sub pt₁ hpt₁
        simp [collarGauge, hH0 pt₁.2 h.2 pt₁.1 h.1]
      exact ne_top_of_le_ne_top (by simp [h0])
        (integratedEdist_le_gaugeLength (IsAdmissibleCurve.const hpt₁))
    · have hpos_d : 0 < integratedDist X_p (collarGauge H) pt₁ pt₂ :=
        hm_arm.pos_of_ne hpt₁ hpt₂ heq
      rw [integratedDist_eq_toReal] at hpos_d
      intro htop
      rw [htop] at hpos_d
      simp at hpos_d
  have hfr_comp : IsCompact (frontier U) :=
    (isCompact_closedBall (0 : Cn n) R_ball).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hR_ball Metric.isClosed_closedBall))
  obtain ⟨L_ν, hLip_ν⟩ := exists_lipschitzOnWith_of_isCompact_contDiffOn_one
    (isOpen_tubularNbhd U r_tub) hfr_comp (frontier_subset_tubularNbhd hr_tub_pos)
    (contDiffOn_outwardUnitNormal le_rfl hcd)
  let Ψ : Cn n × ℝ → Cn n := fun qt => normalCollarMap U r₀ qt.1 qt.2
  let K_Ψ : ℝ≥0 := ⟨1 + r₀ * (L_ν : ℝ) + r₀, by positivity⟩
  have hLip_Ψ : LipschitzOnWith K_Ψ Ψ (frontier U ×ˢ Ici (0 : ℝ)) := by
    refine LipschitzOnWith.of_dist_le_mul fun qt₁ h₁ qt₂ h₂ => ?_
    have hqt₁_nn : 0 ≤ qt₁.2 := h₁.2
    have hqt₂_nn : 0 ≤ qt₂.2 := h₂.2
    have hexp_lip : |Real.exp (-qt₁.2) - Real.exp (-qt₂.2)| ≤ |qt₁.2 - qt₂.2| := by
      have haux : ∀ a b : ℝ, 0 ≤ a → a ≤ b → Real.exp (-a) - Real.exp (-b) ≤ b - a := by
        intro a b ha hab
        have hexp_a : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
        have h1 : 1 - Real.exp (-(b - a)) ≤ b - a := by
          have := Real.add_one_le_exp (-(b - a))
          linarith
        have h2 : 0 ≤ 1 - Real.exp (-(b - a)) := by
          have : Real.exp (-(b - a)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          linarith
        calc Real.exp (-a) - Real.exp (-b)
            = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by
                rw [mul_sub, mul_one, ← Real.exp_add]; ring_nf
          _ ≤ 1 * (1 - Real.exp (-(b - a))) := mul_le_mul_of_nonneg_right hexp_a h2
          _ ≤ b - a := by linarith
      rcases le_total qt₁.2 qt₂.2 with hle | hge
      · have hpos_diff : 0 ≤ Real.exp (-qt₁.2) - Real.exp (-qt₂.2) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
        rw [abs_of_nonneg hpos_diff, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact haux qt₁.2 qt₂.2 hqt₁_nn hle
      · rw [abs_sub_comm (Real.exp (-qt₁.2))]
        have hpos_diff : 0 ≤ Real.exp (-qt₂.2) - Real.exp (-qt₁.2) :=
          sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))
        rw [abs_of_nonneg hpos_diff, abs_of_nonneg (sub_nonneg.mpr hge)]
        exact haux qt₂.2 qt₁.2 hqt₂_nn hge
    have hdecomp : Ψ qt₁ - Ψ qt₂ =
        (qt₁.1 - qt₂.1) -
          (r₀ * Real.exp (-qt₁.2)) • (outwardUnitNormal U qt₁.1 - outwardUnitNormal U qt₂.1) -
          (r₀ * (Real.exp (-qt₁.2) - Real.exp (-qt₂.2))) • outwardUnitNormal U qt₂.1 := by
      dsimp only [Ψ, normalCollarMap, normalCollarPt]
      simp only [Complex.coe_smul]
      rw [smul_sub, mul_sub, sub_smul]
      abel
    have hnu_lip := (lipschitzOnWith_iff_dist_le_mul.mp hLip_ν) qt₁.1 h₁.1 qt₂.1 h₂.1
    rw [dist_eq_norm, dist_eq_norm] at hnu_lip
    have hnu_unit : ‖outwardUnitNormal U qt₂.1‖ = 1 :=
      hunit qt₂.1 (frontier_subset_tubularNbhd hr_tub_pos h₂.1)
    have hexp_le1 : r₀ * Real.exp (-qt₁.2) ≤ r₀ :=
      mul_le_of_le_one_right hr₀.le (Real.exp_le_one_iff.mpr (by linarith))
    have hd_fst : ‖qt₁.1 - qt₂.1‖ ≤ dist qt₁ qt₂ := by
      rw [← dist_eq_norm, Prod.dist_eq]; exact le_max_left _ _
    have hd_snd : |qt₁.2 - qt₂.2| ≤ dist qt₁ qt₂ := by
      rw [← Real.dist_eq, Prod.dist_eq]; exact le_max_right _ _
    rw [dist_eq_norm, hdecomp]
    calc ‖(qt₁.1 - qt₂.1) -
            (r₀ * Real.exp (-qt₁.2)) •
              (outwardUnitNormal U qt₁.1 - outwardUnitNormal U qt₂.1) -
            (r₀ * (Real.exp (-qt₁.2) - Real.exp (-qt₂.2))) •
              outwardUnitNormal U qt₂.1‖
        ≤ ‖qt₁.1 - qt₂.1‖ +
            ‖(r₀ * Real.exp (-qt₁.2)) •
              (outwardUnitNormal U qt₁.1 - outwardUnitNormal U qt₂.1)‖ +
            ‖(r₀ * (Real.exp (-qt₁.2) - Real.exp (-qt₂.2))) •
              outwardUnitNormal U qt₂.1‖ :=
            (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _ = ‖qt₁.1 - qt₂.1‖ +
            (r₀ * Real.exp (-qt₁.2)) * ‖outwardUnitNormal U qt₁.1 - outwardUnitNormal U qt₂.1‖ +
            (r₀ * |Real.exp (-qt₁.2) - Real.exp (-qt₂.2)|) * ‖outwardUnitNormal U qt₂.1‖ := by
            rw [norm_smul, norm_smul,
              Real.norm_of_nonneg (mul_nonneg hr₀.le (Real.exp_pos _).le),
              Real.norm_eq_abs, abs_mul, abs_of_pos hr₀]
      _ ≤ dist qt₁ qt₂ + r₀ * ((L_ν : ℝ) * dist qt₁ qt₂) + r₀ * dist qt₁ qt₂ := by
            rw [hnu_unit, mul_one]
            refine add_le_add (add_le_add hd_fst ?_)
              (mul_le_mul_of_nonneg_left (hexp_lip.trans hd_snd) hr₀.le)
            exact (mul_le_mul hexp_le1 hnu_lip (norm_nonneg _) hr₀.le).trans
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hd_fst (NNReal.coe_nonneg L_ν)) hr₀.le)
      _ = (K_Ψ : ℝ) * dist qt₁ qt₂ := by
            change _ = (1 + r₀ * (L_ν : ℝ) + r₀) * dist qt₁ qt₂
            ring
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  let ε : ℝ := δ / C
  have hε : 0 < ε := div_pos hδ hC_pos
  have hed_lt : integratedEdist X_p (collarGauge H) pt₁ pt₂ <
      ENNReal.ofReal (integratedDist X_p (collarGauge H) pt₁ pt₂ + ε) := by
    rw [ENNReal.ofReal_add (integratedDist_nonneg X_p (collarGauge H) pt₁ pt₂) hε.le,
      integratedDist_eq_toReal, ENNReal.ofReal_toReal hed_ne_top]
    exact ENNReal.lt_add_right hed_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
  obtain ⟨σ, hσ_lt⟩ := iInf_lt_iff.mp hed_lt
  obtain ⟨hσ, hlen_lt⟩ := iInf_lt_iff.mp hσ_lt
  obtain ⟨⟨K_σ, hK_σ⟩, hσ0, hσ1, hσ_mem⟩ := hσ
  have hΨσ_lip : LipschitzOnWith (K_Ψ * K_σ) (Ψ ∘ σ) (Icc (0 : ℝ) 1) := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hLip_Ψ)
      (σ s₁) (hX_sub _ (hσ_mem s₁ hs₁)) (σ s₂) (hX_sub _ (hσ_mem s₂ hs₂))
    have h2 := hK_σ.dist_le_mul s₁ s₂
    calc dist ((Ψ ∘ σ) s₁) ((Ψ ∘ σ) s₂)
        ≤ (K_Ψ : ℝ) * dist (σ s₁) (σ s₂) := h1
      _ ≤ (K_Ψ : ℝ) * ((K_σ : ℝ) * dist s₁ s₂) :=
          mul_le_mul_of_nonneg_left h2 (NNReal.coe_nonneg K_Ψ)
      _ = ((K_Ψ * K_σ : ℝ≥0) : ℝ) * dist s₁ s₂ := by push_cast; ring
  have hΨσ_mem : ∀ s ∈ Icc (0 : ℝ) 1, (Ψ ∘ σ) s ∈ U := fun s hs => by
    obtain ⟨hp_s, ht_s⟩ := hX_sub (σ s) (hσ_mem s hs)
    exact normalCollarMap_mem hD.isOpen hray hp_s hr₀ hr_tub ht_s
  have hγ_adm : IsAdmissibleCurve U (Ψ pt₁) (Ψ pt₂) (fun s => (Ψ ∘ σ) (clampUnit s)) :=
    isAdmissibleCurve_comp_clampUnit hΨσ_lip (by simp [hσ0]) (by simp [hσ1]) hΨσ_mem
  let p_s : ℝ → Cn n := fun u => (σ u).1
  let t_s : ℝ → ℝ := fun u => (σ u).2
  have hp_s_lip : LipschitzWith K_σ p_s := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_
    exact (le_max_left _ _).trans (by rw [← Prod.dist_eq]; exact hK_σ.dist_le_mul u₁ u₂)
  have ht_s_lip : LipschitzWith K_σ t_s := by
    refine LipschitzWith.of_dist_le_mul fun u₁ u₂ => ?_
    exact (le_max_right _ _).trans (by rw [← Prod.dist_eq]; exact hK_σ.dist_le_mul u₁ u₂)
  have hae_diff : ∀ᵐ s : ℝ, DifferentiableAt ℝ p_s s ∧ DifferentiableAt ℝ t_s s := by
    filter_upwards [lipschitz_cn_ae_differentiableAt hp_s_lip,
      lipschitz_ae_differentiableAt ht_s_lip] with s h1 h2
    exact ⟨h1, h2⟩
  have hae_up : ∀ᵐ s : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1),
      ENNReal.ofReal (F ((Ψ ∘ σ) s) (deriv (Ψ ∘ σ) s)) ≤
        ENNReal.ofReal C * ENNReal.ofReal (collarGauge H (σ s) (deriv σ s)) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_diff] with s ⟨hd_p, hd_t⟩ hs
    have hd_σ : HasDerivAt σ (deriv p_s s, deriv t_s s) s := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hsl : slope σ s = fun u => (slope p_s s u, slope t_s s u) := by
        ext u <;> simp [p_s, t_s, slope_fun_def]
      rw [hsl]
      exact (hasDerivAt_iff_tendsto_slope.mp hd_p.hasDerivAt).prodMk_nhds
        (hasDerivAt_iff_tendsto_slope.mp hd_t.hasDerivAt)
    have hp_ev : ∀ᶠ u in 𝓝 s, p_s u ∈ frontier U := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact (hX_sub (σ u) (hσ_mem u ⟨hu.1.le, hu.2.le⟩)).1
    obtain ⟨hp_at, ht_at⟩ := hX_sub (σ s) (hσ_mem s ⟨hs.1.le, hs.2.le⟩)
    obtain ⟨htan, hd_map⟩ := collar_curve_chain_rule (r₀ := r₀) hr_tub_pos hcd
      hp_at hp_ev hd_p.hasDerivAt hd_t.hasDerivAt
    have hd_Ψσ : deriv (Ψ ∘ σ) s =
        fderiv ℝ (fun q => normalCollarMap U r₀ q (t_s s)) (p_s s) (deriv p_s s) +
          ((deriv t_s s : ℝ) : ℂ) • fderiv ℝ (normalCollarMap U r₀ (p_s s)) (t_s s) 1 :=
      hd_map.deriv
    have hhi := (hsplit (p_s s) hp_at (t_s s) ht_at (deriv p_s s) htan (deriv t_s s)).2
    rw [← hd_Ψσ] at hhi
    rw [← ENNReal.ofReal_mul hC_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    simpa [Ψ, p_s, t_s, collarGauge, hd_σ.deriv] using hhi
  have hlen_γ : gaugeLength F (fun s => (Ψ ∘ σ) (clampUnit s)) ≤
      ENNReal.ofReal (C * integratedDist X_p (collarGauge H) pt₁ pt₂ + δ) := by
    rw [gaugeLength_comp_clampUnit]
    unfold gaugeLength
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    calc ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (F ((Ψ ∘ σ) s) (deriv (Ψ ∘ σ) s))
        ≤ ∫⁻ s in Ioo (0 : ℝ) 1,
            ENNReal.ofReal C * ENNReal.ofReal (collarGauge H (σ s) (deriv σ s)) :=
          lintegral_mono_ae hae_up
      _ = ENNReal.ofReal C * gaugeLength (collarGauge H) σ := by
          rw [lintegral_const_mul' (ENNReal.ofReal C) _ ENNReal.ofReal_ne_top]
          unfold gaugeLength
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      _ ≤ ENNReal.ofReal C *
            ENNReal.ofReal (integratedDist X_p (collarGauge H) pt₁ pt₂ + ε) :=
          mul_le_mul_right hlen_lt.le _
      _ = ENNReal.ofReal (C * integratedDist X_p (collarGauge H) pt₁ pt₂ + δ) := by
          rw [← ENNReal.ofReal_mul hC_pos.le]
          congr 1
          dsimp [ε]
          field_simp [hC_pos.ne']
  exact integratedDist_le_of_isAdmissibleCurve hγ_adm
    (add_nonneg (mul_nonneg hC_pos.le (integratedDist_nonneg _ _ _ _)) hδ.le) hlen_γ

/-! ### Subsection D: Properness of `(U, integratedDist U F)` -/

private lemma domain_proper {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Cn n)} (hb : Bornology.IsBounded U) (hD : IsDomain U)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀_tub : ∃ r_tub : ℝ, r₀ < r_tub ∧
      ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub) ∧
      (∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1) ∧
      (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
        signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
      (∀ x ∈ tubularNbhd U r_tub,
        x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
          outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
            realGrad (signedDist U) x))
    {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v)
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖)
    {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    {c C : ℝ} (hc : 0 < c)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
      F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
        C * (|a| + H t p v)) :
    IsProperFor (integratedDist U F) U := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  rcases hb.subset_closedBall (0 : Cn n) with ⟨R_ball, hR_ball⟩
  obtain ⟨hm, htop⟩ := domain_metric_and_topology hD hF_hom hF_loc
  obtain ⟨hF0, _, hF_pos_hom, _⟩ := gauge_basic_props hF_hom
  have hreach := domain_reachable_finite_length hD hF_hom hF_loc
  obtain ⟨r_tub, hr_tub, hcd, _, _, hret⟩ := hr₀_tub
  refine ⟨htop, fun x₀ hx₀ R => ?_⟩
  set B : Set (Cn n) := {y | y ∈ U ∧ integratedDist U F x₀ y ≤ R}
  rcases lt_or_ge R 0 with hR_neg | hR_nn
  · have hB_empty : B = ∅ :=
      eq_empty_of_forall_notMem fun y hy =>
        (integratedDist_nonneg U F x₀ y).not_gt (hy.2.trans_lt hR_neg)
    rw [hB_empty]
    exact isCompact_empty
  · have hB_rel_cl : U ∩ closure B ⊆ B := by
      rintro z ⟨hzU, hzcl⟩
      refine ⟨hzU, ?_⟩
      by_contra hgt
      push Not at hgt
      have hε : 0 < integratedDist U F x₀ z - R := sub_pos.mpr hgt
      have hnhds : {y | y ∈ U ∧ integratedDist U F z y < integratedDist U F x₀ z - R} ∈ 𝓝[U] z :=
        Filter.inter_mem self_mem_nhdsWithin ((inducesTopologyOn_iff.mp htop z hzU).1 _ hε)
      obtain ⟨V, hV_open, hzV, hVU⟩ := mem_nhdsWithin.mp hnhds
      obtain ⟨y, hyV, hyB⟩ := mem_closure_iff.mp hzcl V hV_open hzV
      have hd_zy : integratedDist U F z y < integratedDist U F x₀ z - R := (hVU ⟨hyV, hyB.1⟩).2
      have htri : integratedDist U F x₀ z ≤ integratedDist U F x₀ y + integratedDist U F z y := by
        rw [hm.symm hzU hyB.1]
        exact hm.triangle hx₀ hyB.1 hzU
      linarith [hyB.2]
    have hbx₀ : 0 < bdist U x₀ := bdist_pos_of_isBounded hn hD.isOpen hb hx₀
    let r₁ : ℝ := min r₀ (bdist U x₀ / 2)
    have hr₁_pos : 0 < r₁ := lt_min hr₀ (half_pos hbx₀)
    have hr₁_le_r₀ : r₁ ≤ r₀ := min_le_left _ _
    have hr₁_lt_x₀ : r₁ < bdist U x₀ := (min_le_right _ _).trans_lt (half_lt_self hbx₀)
    let η : ℝ := r₁ * Real.exp (-(R + 1) / c)
    have hη_pos : 0 < η := mul_pos hr₁_pos (Real.exp_pos _)
    have hη_lt_r₁ : η < r₁ := by
      dsimp [η]
      refine mul_lt_of_lt_one_right hr₁_pos ?_
      rw [Real.exp_lt_one_iff]
      exact div_neg_of_neg_of_pos (by linarith) hc
    have hη_bd : ∀ y ∈ B, η ≤ bdist U y := by
      intro y hyB
      by_contra hlt_η
      push Not at hlt_η
      have hyU : y ∈ U := hyB.1
      have hy_pos : 0 < bdist U y := bdist_pos_of_isBounded hn hD.isOpen hb hyU
      obtain ⟨σ₀, hσ₀, hfin₀⟩ := hreach x₀ hx₀ y hyU
      have hed_ne_top : integratedEdist U F x₀ y ≠ ⊤ :=
        ne_top_of_le_ne_top hfin₀ (integratedEdist_le_gaugeLength hσ₀)
      have hed_lt : integratedEdist U F x₀ y < ENNReal.ofReal (R + 1) := by
        have hle_d : integratedDist U F x₀ y + 1 ≤ R + 1 := by linarith [hyB.2]
        calc integratedEdist U F x₀ y
            < ENNReal.ofReal (integratedDist U F x₀ y + 1) := by
                rw [ENNReal.ofReal_add (integratedDist_nonneg U F x₀ y) zero_le_one,
                  integratedDist_eq_toReal, ENNReal.ofReal_toReal hed_ne_top]
                exact ENNReal.lt_add_right hed_ne_top (by simp)
          _ ≤ ENNReal.ofReal (R + 1) := ENNReal.ofReal_le_ofReal hle_d
      obtain ⟨γ, hγ_lt⟩ := iInf_lt_iff.mp hed_lt
      obtain ⟨hγ, hlen_lt⟩ := iInf_lt_iff.mp hγ_lt
      obtain ⟨⟨K_γ, hK_γ⟩, hγ0, hγ1, hγ_mem⟩ := hγ
      let A : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | r₁ ≤ bdist U (γ s)}
      have hA_ne : A.Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one, by rw [hγ0]; exact hr₁_lt_x₀.le⟩
      have hA_bdd : BddAbove A := ⟨1, fun _ hs => hs.1.2⟩
      have hA_cl : IsClosed A :=
        isClosed_Icc.inter (isClosed_le continuous_const ((continuous_bdist U).comp hK_γ.continuous))
      let s₀ : ℝ := sSup A
      have hs₀_mem : s₀ ∈ A := hA_cl.csSup_mem hA_ne hA_bdd
      have h_after : ∀ u, s₀ < u → u ≤ 1 → bdist U (γ u) < r₁ := by
        intro u hus hu1
        have hnot : u ∉ A := notMem_of_csSup_lt hus hA_bdd
        by_contra hge
        push Not at hge
        exact hnot ⟨⟨hs₀_mem.1.1.trans hus.le, hu1⟩, hge⟩
      have hs₀_lt1 : s₀ < 1 := by
        rcases eq_or_lt_of_le hs₀_mem.1.2 with heq | hlt
        · exfalso
          have h1A : (1 : ℝ) ∈ A := heq ▸ hs₀_mem
          have : r₁ ≤ bdist U y := by simpa [A, hγ1] using h1A.2
          linarith
        · exact hlt
      have hs₀_eq : bdist U (γ s₀) = r₁ := by
        refine le_antisymm ?_ hs₀_mem.2
        by_contra hgt
        push Not at hgt
        have hcont : ContinuousAt (fun u : ℝ => bdist U (γ u)) s₀ :=
          ((continuous_bdist U).comp hK_γ.continuous).continuousAt
        obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp (hcont.eventually (Ioi_mem_nhds hgt))
        let u : ℝ := min ((s₀ + 1) / 2) (s₀ + δ / 2)
        have hu_gt : s₀ < u := lt_min (by linarith) (by linarith)
        have hu_le1 : u ≤ 1 := (min_le_left _ _).trans (by linarith)
        have hu_ball : u ∈ Metric.ball s₀ δ := by
          rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
          have : u ≤ s₀ + δ / 2 := min_le_right _ _
          linarith
        exact (h_after u hu_gt hu_le1).not_gt (hsub hu_ball)
      have hsub_col : ∀ s ∈ Icc (0 : ℝ) 1, bdist U (subCurve γ s₀ 1 s) ≤ r₀ := by
        intro s _
        have hu := subCurve_mem_Icc hs₀_mem.1.2 s
        dsimp [subCurve]
        rcases eq_or_lt_of_le hu.1 with heq | hgt
        · rw [← heq, hs₀_eq]
          exact hr₁_le_r₀
        · exact (h_after _ hgt hu.2).le.trans hr₁_le_r₀
      have hsub_adm : IsAdmissibleCurve U (γ s₀) y (subCurve γ s₀ 1) := by
        have h := isAdmissibleCurve_subCurve ⟨⟨K_γ, hK_γ⟩, hγ0, hγ1, hγ_mem⟩
          hs₀_mem.1.1 hs₀_mem.1.2 le_rfl
        rwa [hγ1] at h
      have hdepth_lo := (backward_collar_curve_bounds hn hb hD hr₀ hr_tub hcd hret hhom hpos
        hc hsplit hsub_adm hsub_col).2.1
      have hlen_sub_le : gaugeLength F (subCurve γ s₀ 1) ≤ gaugeLength F γ :=
        gaugeLength_subCurve_le hF0 hF_pos_hom hγ_mem hs₀_mem.1.1 hs₀_mem.1.2 le_rfl
      have h_ofReal_lt : ENNReal.ofReal (c * |collarDepth U r₀ y - collarDepth U r₀ (γ s₀)|) <
          ENNReal.ofReal (R + 1) :=
        (hdepth_lo.trans hlen_sub_le).trans_lt hlen_lt
      have hreal_lt : c * |collarDepth U r₀ y - collarDepth U r₀ (γ s₀)| < R + 1 :=
        (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp h_ofReal_lt
      have hdepth_diff : collarDepth U r₀ y - collarDepth U r₀ (γ s₀) =
          Real.log (r₁ / bdist U y) := by
        unfold collarDepth
        rw [hs₀_eq, neg_sub_neg, ← Real.log_div (div_pos hr₁_pos hr₀).ne' (div_pos hy_pos hr₀).ne']
        congr 1
        field_simp [hr₀.ne']
      have hdiv_gt : Real.exp ((R + 1) / c) < r₁ / bdist U y := by
        rw [lt_div_iff₀ hy_pos]
        have h1 : Real.exp ((R + 1) / c) * bdist U y <
            Real.exp ((R + 1) / c) * (r₁ * Real.exp (-(R + 1) / c)) :=
          mul_lt_mul_of_pos_left hlt_η (Real.exp_pos _)
        have h2 : Real.exp ((R + 1) / c) * (r₁ * Real.exp (-(R + 1) / c)) = r₁ := by
          calc Real.exp ((R + 1) / c) * (r₁ * Real.exp (-(R + 1) / c))
              = r₁ * (Real.exp ((R + 1) / c) * Real.exp (-(R + 1) / c)) := by ring
            _ = r₁ * Real.exp (((R + 1) / c) + (-(R + 1) / c)) := by rw [← Real.exp_add]
            _ = r₁ := by
                have hz : ((R + 1) / c) + (-(R + 1) / c) = 0 := by ring
                rw [hz, Real.exp_zero, mul_one]
        linarith
      have hlog_gt : (R + 1) / c < Real.log (r₁ / bdist U y) := by
        have := Real.log_lt_log (Real.exp_pos _) hdiv_gt
        rwa [Real.log_exp] at this
      have hpos_diff : 0 < collarDepth U r₀ y - collarDepth U r₀ (γ s₀) := by
        rw [hdepth_diff]
        exact (div_pos (by linarith) hc).trans hlog_gt
      rw [abs_of_pos hpos_diff, hdepth_diff] at hreal_lt
      have hmul_gt : R + 1 < c * Real.log (r₁ / bdist U y) := by
        have := mul_lt_mul_of_pos_left hlog_gt hc
        rwa [mul_div_cancel₀ _ hc.ne'] at this
      linarith
    have hcl_sub_U : closure B ⊆ U := by
      intro z hzcl
      have hz_clU : z ∈ closure U := closure_mono (fun _ hy => hy.1) hzcl
      have hz_bdist : η ≤ bdist U z :=
        closure_minimal hη_bd (isClosed_le continuous_const (continuous_bdist U)) hzcl
      have hz_not_fr : z ∉ frontier U := fun hzfr => by
        rw [bdist_eq_zero_of_mem_frontier hzfr] at hz_bdist
        linarith
      rw [closure_eq_interior_union_frontier, hD.isOpen.interior_eq] at hz_clU
      exact hz_clU.resolve_right hz_not_fr
    have hB_closed : IsClosed B :=
      isClosed_of_closure_subset fun z hz => hB_rel_cl ⟨hcl_sub_U hz, hz⟩
    exact (isCompact_closedBall (0 : Cn n) R_ball).of_isClosed_subset hB_closed
      fun y hy => hR_ball hy.1

/-! ### Subsection E: Metric wedge of Gromov hyperbolic arms and quasi-isometry -/

private abbrev WedgePt (ι α : Type*) := Option (ι × α)

private def wedgeSet {ι α : Type*} (X : ι → Set α) (b : ι → α) : Set (WedgePt ι α) :=
  {u | match u with
    | none => True
    | some (i, x) => x ∈ X i ∧ x ≠ b i}

private def wedgeArm {ι α : Type*} [DecidableEq α] (b : ι → α) (i : ι) (x : α) : WedgePt ι α :=
  if x = b i then none else some (i, x)

private def wedgeRetr {ι α : Type*} [DecidableEq ι] (b : ι → α) (i : ι) : WedgePt ι α → α
  | none => b i
  | some (j, x) => if j = i then x else b i

private def wedgeInArm {ι α : Type*} (i : ι) : WedgePt ι α → Prop
  | none => True
  | some (j, _) => j = i

private def wedgeDist {ι α : Type*} [DecidableEq ι] (d : ι → α → α → ℝ) (b : ι → α) :
    WedgePt ι α → WedgePt ι α → ℝ
  | none, none => 0
  | none, some (j, y) => d j (b j) y
  | some (i, x), none => d i x (b i)
  | some (i, x), some (j, y) => if i = j then d i x y else d i x (b i) + d j (b j) y

private lemma wedgeArm_mem {ι α : Type*} [DecidableEq α] {X : ι → Set α} {b : ι → α}
    {i : ι} {x : α} (hx : x ∈ X i) : wedgeArm b i x ∈ wedgeSet X b := by
  unfold wedgeArm
  split_ifs with h
  · trivial
  · exact ⟨hx, h⟩

private lemma wedgeInArm_arm {ι α : Type*} [DecidableEq α] (b : ι → α) (i : ι) (x : α) :
    wedgeInArm i (wedgeArm b i x) := by
  unfold wedgeArm
  split_ifs <;> simp [wedgeInArm]

private lemma wedgeRetr_mem {ι α : Type*} [DecidableEq ι] {X : ι → Set α} {b : ι → α}
    (hb : ∀ i, b i ∈ X i) (i : ι) {u : WedgePt ι α} (hu : u ∈ wedgeSet X b) :
    wedgeRetr b i u ∈ X i := by
  cases u with
  | none => exact hb i
  | some jx =>
    rcases jx with ⟨j, x⟩
    dsimp [wedgeRetr]
    split_ifs with hji
    · subst hji; exact hu.1
    · exact hb i

private lemma wedgeRetr_arm {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (b : ι → α) (i : ι) (x : α) :
    wedgeRetr b i (wedgeArm b i x) = x := by
  unfold wedgeArm
  split_ifs with hx
  · subst hx; rfl
  · simp [wedgeRetr]

private lemma wedgeArm_retr_of_inArm {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {X : ι → Set α} {b : ι → α} {i : ι} {u : WedgePt ι α}
    (hu : u ∈ wedgeSet X b) (hi : wedgeInArm i u) :
    wedgeArm b i (wedgeRetr b i u) = u := by
  cases u with
  | none =>
    change wedgeArm b i (b i) = none
    unfold wedgeArm
    split_ifs with h
    · rfl
    · exact (h rfl).elim
  | some jx =>
    rcases jx with ⟨j, x⟩
    dsimp [wedgeInArm] at hi
    subst hi
    have hr : wedgeRetr b j (some (j, x)) = x := by simp [wedgeRetr]
    rw [hr]
    unfold wedgeArm
    split_ifs with h
    · exact (hu.2 h).elim
    · rfl

private lemma wedgeDist_arm_same {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {X : ι → Set α} {d : ι → α → α → ℝ} {b : ι → α}
    (hb : ∀ i, b i ∈ X i) (hm : ∀ i, IsMetricOn (d i) (X i))
    (i : ι) (x y : α) :
    wedgeDist d b (wedgeArm b i x) (wedgeArm b i y) = d i x y := by
  unfold wedgeArm
  split_ifs with hx0 hy0 hy0'
  · subst hx0 hy0; exact ((hm i).self (hb i)).symm
  · subst hx0; rfl
  · subst hy0'; rfl
  · simp [wedgeDist]

private lemma wedgeDist_arm_diff {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {X : ι → Set α} {d : ι → α → α → ℝ} {b : ι → α}
    (hb : ∀ i, b i ∈ X i) (hm : ∀ i, IsMetricOn (d i) (X i))
    {i j : ι} (hij : i ≠ j) (x y : α) :
    wedgeDist d b (wedgeArm b i x) (wedgeArm b j y) = d i x (b i) + d j (b j) y := by
  unfold wedgeArm
  split_ifs with hx0 hy0 hy0'
  · subst hx0 hy0
    rw [(hm i).self (hb i), (hm j).self (hb j), add_zero]
    rfl
  · subst hx0
    rw [(hm i).self (hb i), zero_add]
    rfl
  · subst hy0'
    rw [(hm j).self (hb j), add_zero]
    rfl
  · simp [wedgeDist, hij]

private lemma wedgeDist_retr_le {ι α : Type*} [DecidableEq ι]
    {X : ι → Set α} {d : ι → α → α → ℝ} {b : ι → α}
    (hb : ∀ i, b i ∈ X i) (hm : ∀ i, IsMetricOn (d i) (X i))
    (i : ι) {u v : WedgePt ι α} (hu : u ∈ wedgeSet X b) (hv : v ∈ wedgeSet X b) :
    d i (wedgeRetr b i u) (wedgeRetr b i v) ≤ wedgeDist d b u v := by
  cases u with
  | none =>
    cases v with
    | none => simp [wedgeRetr, wedgeDist, (hm i).self (hb i)]
    | some jy =>
      rcases jy with ⟨j, y⟩
      dsimp [wedgeRetr, wedgeDist]
      split_ifs with hji
      · subst hji; exact le_rfl
      · rw [(hm i).self (hb i)]
        exact (hm j).nonneg (hb j) hv.1
  | some j₁x =>
    rcases j₁x with ⟨j₁, x⟩
    cases v with
    | none =>
      dsimp [wedgeRetr, wedgeDist]
      split_ifs with hj₁i
      · subst hj₁i; exact le_rfl
      · rw [(hm i).self (hb i)]
        exact (hm j₁).nonneg hu.1 (hb j₁)
    | some j₂y =>
      rcases j₂y with ⟨j₂, y⟩
      by_cases h12 : j₁ = j₂
      · subst h12
        by_cases hji : j₁ = i
        · subst hji; simp [wedgeRetr, wedgeDist]
        · simp [wedgeRetr, wedgeDist, hji, (hm i).self (hb i)]
          exact (hm j₁).nonneg hu.1 hv.1
      · have hd_eq : wedgeDist d b (some (j₁, x)) (some (j₂, y)) =
            d j₁ x (b j₁) + d j₂ (b j₂) y := by simp [wedgeDist, h12]
        rw [hd_eq]
        by_cases hj₁ : j₁ = i
        · subst hj₁
          have hj₂ : j₂ ≠ j₁ := Ne.symm h12
          simp [wedgeRetr, hj₂]
          exact (hm j₂).nonneg (hb j₂) hv.1
        · by_cases hj₂ : j₂ = i
          · subst hj₂
            simp [wedgeRetr, hj₁]
            exact (hm j₁).nonneg hu.1 (hb j₁)
          · simp [wedgeRetr, hj₁, hj₂, (hm i).self (hb i)]
            exact add_nonneg ((hm j₁).nonneg hu.1 (hb j₁)) ((hm j₂).nonneg (hb j₂) hv.1)

private lemma wedge_exists_common_arm_or_diff {ι α : Type*}
    (i₀ : ι) (u v : WedgePt ι α) :
    (∃ i : ι, wedgeInArm i u ∧ wedgeInArm i v) ∨
      ∃ (i j : ι) (x y : α), i ≠ j ∧ u = some (i, x) ∧ v = some (j, y) := by
  cases u with
  | none =>
    cases v with
    | none => exact Or.inl ⟨i₀, trivial, trivial⟩
    | some jy => exact Or.inl ⟨jy.1, trivial, rfl⟩
  | some ix =>
    cases v with
    | none => exact Or.inl ⟨ix.1, rfl, trivial⟩
    | some jy =>
      by_cases hij : ix.1 = jy.1
      · exact Or.inl ⟨ix.1, rfl, hij.symm⟩
      · exact Or.inr ⟨ix.1, jy.1, ix.2, jy.2, hij, rfl, rfl⟩

private lemma wedge_isMetricOn {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {X : ι → Set α} {d : ι → α → α → ℝ} {b : ι → α}
    (i₀ : ι) (hb : ∀ i, b i ∈ X i) (hm : ∀ i, IsMetricOn (d i) (X i)) :
    IsMetricOn (wedgeDist d b) (wedgeSet X b) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu
    cases u with
    | none => rfl
    | some ix =>
      rcases ix with ⟨i, x⟩
      simp [wedgeDist, (hm i).self hu.1]
  · intro u hu v hv
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some jy => exact (hm jy.1).symm (hb jy.1) hv.1
    | some ix =>
      cases v with
      | none => exact (hm ix.1).symm hu.1 (hb ix.1)
      | some jy =>
        rcases ix with ⟨i, x⟩
        rcases jy with ⟨j, y⟩
        by_cases hij : i = j
        · subst hij
          simpa [wedgeDist] using (hm i).symm hu.1 hv.1
        · have hji : j ≠ i := Ne.symm hij
          simp [wedgeDist, hij, hji, (hm i).symm hu.1 (hb i), (hm j).symm (hb j) hv.1, add_comm]
  · intro u hu v hv h0
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some jy =>
        exfalso
        exact hv.2 (((hm jy.1).eq_of_dist_eq_zero (hb jy.1) hv.1 h0).symm)
    | some ix =>
      cases v with
      | none =>
        exfalso
        exact hu.2 ((hm ix.1).eq_of_dist_eq_zero hu.1 (hb ix.1) h0)
      | some jy =>
        rcases ix with ⟨i, x⟩
        rcases jy with ⟨j, y⟩
        by_cases hij : i = j
        · subst hij
          have hd0 : d i x y = 0 := by simpa [wedgeDist] using h0
          rw [(hm i).eq_of_dist_eq_zero hu.1 hv.1 hd0]
        · exfalso
          have hd0 : d i x (b i) + d j (b j) y = 0 := by simpa [wedgeDist, hij] using h0
          have hpos : 0 < d i x (b i) := (hm i).pos_of_ne hu.1 (hb i) hu.2
          have hnn : 0 ≤ d j (b j) y := (hm j).nonneg (hb j) hv.1
          linarith [hd0]
  · intro u hu v hv w hw
    rcases wedge_exists_common_arm_or_diff i₀ u w with ⟨i, hiu, hiw⟩ | ⟨i, k, x, z, hik, rfl, rfl⟩
    · have hu_eq := wedgeArm_retr_of_inArm hu hiu
      have hw_eq := wedgeArm_retr_of_inArm hw hiw
      calc wedgeDist d b u w
          = wedgeDist d b (wedgeArm b i (wedgeRetr b i u)) (wedgeArm b i (wedgeRetr b i w)) := by
              rw [hu_eq, hw_eq]
        _ = d i (wedgeRetr b i u) (wedgeRetr b i w) := wedgeDist_arm_same hb hm i _ _
        _ ≤ d i (wedgeRetr b i u) (wedgeRetr b i v) + d i (wedgeRetr b i v) (wedgeRetr b i w) :=
              (hm i).triangle (wedgeRetr_mem hb i hu) (wedgeRetr_mem hb i hv)
                (wedgeRetr_mem hb i hw)
        _ ≤ wedgeDist d b u v + wedgeDist d b v w :=
              add_le_add (wedgeDist_retr_le hb hm i hu hv) (wedgeDist_retr_le hb hm i hv hw)
    · have huw : wedgeDist d b (some (i, x)) (some (k, z)) = d i x (b i) + d k (b k) z := by
        simp [wedgeDist, hik]
      rw [huw]
      cases v with
      | none =>
        simp [wedgeDist]
      | some jy =>
        rcases jy with ⟨j, y⟩
        by_cases hji : j = i
        · subst hji
          simp [wedgeDist, hik]
          linarith [(hm j).triangle hu.1 hv.1 (hb j)]
        · by_cases hjk : j = k
          · subst hjk
            have hij : i ≠ j := Ne.symm hji
            simp [wedgeDist, hij]
            linarith [(hm j).triangle (hb j) hv.1 hw.1]
          · have hij : i ≠ j := Ne.symm hji
            simp [wedgeDist, hij, hjk]
            linarith [(hm j).nonneg (hb j) hv.1, (hm j).nonneg hv.1 (hb j)]

private lemma wedge_isGeodesicFor {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {X : ι → Set α} {d : ι → α → α → ℝ} {b : ι → α}
    (i₀ : ι) (hb : ∀ i, b i ∈ X i) (hgeo : ∀ i, IsGeodesicFor (d i) (X i)) :
    IsGeodesicFor (wedgeDist d b) (wedgeSet X b) := by
  have hm : ∀ i, IsMetricOn (d i) (X i) := fun i => (hgeo i).1
  have hmW := wedge_isMetricOn i₀ hb hm
  refine ⟨hmW, fun u hu v hv => ?_⟩
  rcases wedge_exists_common_arm_or_diff i₀ u v with ⟨i, hiu, hiv⟩ | ⟨i, j, x, y, hij, rfl, rfl⟩
  · let x := wedgeRetr b i u
    let y := wedgeRetr b i v
    have hx : x ∈ X i := wedgeRetr_mem hb i hu
    have hy : y ∈ X i := wedgeRetr_mem hb i hv
    have hu_eq : wedgeArm b i x = u := wedgeArm_retr_of_inArm hu hiu
    have hv_eq : wedgeArm b i y = v := wedgeArm_retr_of_inArm hv hiv
    have hd_eq : wedgeDist d b u v = d i x y := by
      rw [← hu_eq, ← hv_eq, wedgeDist_arm_same hb hm i x y]
    obtain ⟨γ, hγ⟩ := (hgeo i).2 x hx y hy
    refine ⟨fun t => wedgeArm b i (γ t), ?_, ?_, ?_, ?_⟩
    · simp [hγ.1, hu_eq]
    · simp [hd_eq, hγ.2.1, hv_eq]
    · intro t ht
      rw [hd_eq] at ht
      exact wedgeArm_mem (hγ.2.2.1 t ht)
    · intro s hs t ht
      rw [hd_eq] at hs ht
      rw [wedgeDist_arm_same hb hm i, hγ.2.2.2 s hs t ht]
  · have hx : x ∈ X i := hu.1
    have hy : y ∈ X j := hv.1
    set d₁ := d i x (b i)
    set d₂ := d j (b j) y
    have hd₁_nn : 0 ≤ d₁ := (hm i).nonneg hx (hb i)
    have hd₂_pos : 0 < d₂ := (hm j).pos_of_ne (hb j) hy hv.2.symm
    have hu_arm : wedgeArm b i x = some (i, x) := by simp [wedgeArm, hu.2]
    have hv_arm : wedgeArm b j y = some (j, y) := by simp [wedgeArm, hv.2]
    have hd_uv : wedgeDist d b (some (i, x)) (some (j, y)) = d₁ + d₂ := by
      simp [wedgeDist, hij, d₁, d₂]
    obtain ⟨γ₁, hγ₁⟩ := (hgeo i).2 x hx (b i) (hb i)
    obtain ⟨γ₂, hγ₂⟩ := (hgeo j).2 (b j) (hb j) y hy
    let γ : ℝ → WedgePt ι α := fun t =>
      if t ≤ d₁ then wedgeArm b i (γ₁ t) else wedgeArm b j (γ₂ (t - d₁))
    refine ⟨γ, ?_, ?_, ?_, ?_⟩
    · dsimp [γ]
      rw [ite_eq_left_iff.mpr fun h => (h hd₁_nn).elim, hγ₁.1, hu_arm]
    · dsimp [γ]
      rw [hd_uv]
      split_ifs with hle
      · linarith [hd₂_pos]
      · have hsub : d₁ + d₂ - d₁ = d₂ := by ring
        rw [hsub, hγ₂.2.1, hv_arm]
    · intro t ht
      rw [hd_uv] at ht
      dsimp [γ]
      split_ifs with hle
      · exact wedgeArm_mem (hγ₁.2.2.1 t ⟨ht.1, hle⟩)
      · exact wedgeArm_mem (hγ₂.2.2.1 (t - d₁) ⟨by linarith, by linarith [ht.2]⟩)
    · have hiso_le : ∀ {s t : ℝ}, s ∈ Icc 0 (d₁ + d₂) → t ∈ Icc 0 (d₁ + d₂) → s ≤ t →
          wedgeDist d b (γ s) (γ t) = |s - t| := by
        intro s t hs ht hst
        dsimp [γ]
        split_ifs with hs₁ ht₁ ht₁'
        · rw [wedgeDist_arm_same hb hm i]
          exact hγ₁.2.2.2 s ⟨hs.1, hs₁⟩ t ⟨ht.1, ht₁⟩
        · rw [wedgeDist_arm_diff hb hm hij]
          have h1 : d i (γ₁ s) (b i) = d₁ - s := hγ₁.dist_end ⟨hs.1, hs₁⟩
          have h2 : d j (b j) (γ₂ (t - d₁)) = t - d₁ :=
            hγ₂.dist_start ⟨by linarith, by linarith [ht.2]⟩
          rw [h1, h2, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
          ring
        · linarith
        · rw [wedgeDist_arm_same hb hm j,
            hγ₂.2.2.2 (s - d₁) ⟨by linarith, by linarith [hs.2]⟩
              (t - d₁) ⟨by linarith, by linarith [ht.2]⟩]
          congr 1
          ring
      intro s hs t ht
      rw [hd_uv] at hs ht
      rcases le_total s t with hst | hts
      · exact hiso_le hs ht hst
      · have hmem_s : γ s ∈ wedgeSet X b := by
          dsimp [γ]
          split_ifs with hle
          · exact wedgeArm_mem (hγ₁.2.2.1 s ⟨hs.1, hle⟩)
          · exact wedgeArm_mem (hγ₂.2.2.1 (s - d₁) ⟨by linarith, by linarith [hs.2]⟩)
        have hmem_t : γ t ∈ wedgeSet X b := by
          dsimp [γ]
          split_ifs with hle
          · exact wedgeArm_mem (hγ₁.2.2.1 t ⟨ht.1, hle⟩)
          · exact wedgeArm_mem (hγ₂.2.2.1 (t - d₁) ⟨by linarith, by linarith [ht.2]⟩)
        rw [hmW.symm hmem_s hmem_t, hiso_le ht hs hts, abs_sub_comm]

private lemma wedgeGeod_stays_inArm {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {X : ι → Set α} {d : ι → α → α → ℝ} {b : ι → α}
    (hb : ∀ i, b i ∈ X i) (hm : ∀ i, IsMetricOn (d i) (X i))
    {i : ι} {u v : WedgePt ι α} (hu : u ∈ wedgeSet X b) (hv : v ∈ wedgeSet X b)
    (hiu : wedgeInArm i u) (hiv : wedgeInArm i v)
    {γ : ℝ → WedgePt ι α} (hγ : IsGeodesicSegmentFor (wedgeDist d b) (wedgeSet X b) γ u v) :
    (∀ t ∈ Icc 0 (wedgeDist d b u v), γ t = wedgeArm b i (wedgeRetr b i (γ t))) ∧
      IsGeodesicSegmentFor (d i) (X i) (fun t => wedgeRetr b i (γ t))
        (wedgeRetr b i u) (wedgeRetr b i v) := by
  let x := wedgeRetr b i u
  let y := wedgeRetr b i v
  have hx : x ∈ X i := wedgeRetr_mem hb i hu
  have hy : y ∈ X i := wedgeRetr_mem hb i hv
  have hu_eq : wedgeArm b i x = u := wedgeArm_retr_of_inArm hu hiu
  have hv_eq : wedgeArm b i y = v := wedgeArm_retr_of_inArm hv hiv
  have hd_eq : wedgeDist d b u v = d i x y := by
    rw [← hu_eq, ← hv_eq, wedgeDist_arm_same hb hm i x y]
  have hin : ∀ t ∈ Icc 0 (wedgeDist d b u v), wedgeInArm i (γ t) := by
    intro t ht
    have hmem_t : γ t ∈ wedgeSet X b := hγ.2.2.1 t ht
    cases hγt : γ t with
    | none => trivial
    | some kz =>
      rcases kz with ⟨k, z⟩
      dsimp [wedgeInArm]
      by_contra hki
      rw [hγt] at hmem_t
      have hz_arm : wedgeArm b k z = some (k, z) := by simp [wedgeArm, hmem_t.2]
      have hz_pos : 0 < d k (b k) z := (hm k).pos_of_ne (hb k) hmem_t.1 hmem_t.2.symm
      have hd₁ : wedgeDist d b u (γ t) = d i x (b i) + d k (b k) z := by
        rw [hγt, ← hu_eq, ← hz_arm, wedgeDist_arm_diff hb hm (Ne.symm hki)]
      have hd₂ : wedgeDist d b (γ t) v = d k (b k) z + d i (b i) y := by
        rw [hγt, ← hv_eq, ← hz_arm, wedgeDist_arm_diff hb hm hki, (hm k).symm hmem_t.1 (hb k)]
      have hsum : wedgeDist d b u (γ t) + wedgeDist d b (γ t) v = wedgeDist d b u v := by
        rw [hγ.dist_start ht, hγ.dist_end ht]; ring
      have htri : d i x y ≤ d i x (b i) + d i (b i) y := (hm i).triangle hx (hb i) hy
      linarith
  have h_arm_eq : ∀ t ∈ Icc 0 (wedgeDist d b u v), γ t = wedgeArm b i (wedgeRetr b i (γ t)) :=
    fun t ht => (wedgeArm_retr_of_inArm (hγ.2.2.1 t ht) (hin t ht)).symm
  refine ⟨h_arm_eq, ?_, ?_, ?_, ?_⟩
  · dsimp only
    rw [hγ.1]
  · change wedgeRetr b i (γ (d i x y)) = wedgeRetr b i v
    rw [← hd_eq, hγ.2.1]
  · intro t ht
    rw [← hd_eq] at ht
    exact wedgeRetr_mem hb i (hγ.2.2.1 t ht)
  · intro s hs t ht
    rw [← hd_eq] at hs ht
    rw [← wedgeDist_arm_same hb hm i, ← h_arm_eq s hs, ← h_arm_eq t ht]
    exact hγ.2.2.2 s hs t ht

private lemma wedgeGeod_splits_at_base {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {X : ι → Set α} {d : ι → α → α → ℝ} {b : ι → α}
    (hb : ∀ i, b i ∈ X i) (hm : ∀ i, IsMetricOn (d i) (X i))
    {i j : ι} (hij : i ≠ j) {x y : α}
    (hu : some (i, x) ∈ wedgeSet X b) (hv : some (j, y) ∈ wedgeSet X b)
    {γ : ℝ → WedgePt ι α}
    (hγ : IsGeodesicSegmentFor (wedgeDist d b) (wedgeSet X b) γ (some (i, x)) (some (j, y))) :
    γ (d i x (b i)) = none := by
  set t₀ := d i x (b i)
  set d₂ := d j (b j) y
  have hd_uv : wedgeDist d b (some (i, x)) (some (j, y)) = t₀ + d₂ := by
    simp [wedgeDist, hij, t₀, d₂]
  have ht₀_mem : t₀ ∈ Icc 0 (wedgeDist d b (some (i, x)) (some (j, y))) := by
    rw [hd_uv]
    exact ⟨(hm i).nonneg hu.1 (hb i), le_add_of_nonneg_right ((hm j).nonneg (hb j) hv.1)⟩
  have hmem_t₀ : γ t₀ ∈ wedgeSet X b := hγ.2.2.1 t₀ ht₀_mem
  cases hγt : γ t₀ with
  | none => rfl
  | some kz =>
    exfalso
    rcases kz with ⟨k, z⟩
    rw [hγt] at hmem_t₀
    by_cases hki : k = i
    · subst hki
      have hd_end : wedgeDist d b (γ t₀) (some (j, y)) = d₂ := by
        rw [hγ.dist_end ht₀_mem, hd_uv]; ring
      have hd_val : wedgeDist d b (γ t₀) (some (j, y)) = d k z (b k) + d₂ := by
        rw [hγt]; simp [wedgeDist, hij, d₂]
      have hz_pos : 0 < d k z (b k) := (hm k).pos_of_ne hmem_t₀.1 (hb k) hmem_t₀.2
      linarith
    · have hd_start : wedgeDist d b (some (i, x)) (γ t₀) = t₀ := hγ.dist_start ht₀_mem
      have hik : i ≠ k := Ne.symm hki
      have hd_val : wedgeDist d b (some (i, x)) (γ t₀) = t₀ + d k (b k) z := by
        rw [hγt]; simp [wedgeDist, hik, t₀]
      have hz_pos : 0 < d k (b k) z := (hm k).pos_of_ne (hb k) hmem_t₀.1 hmem_t₀.2.symm
      linarith

private lemma wedgeGeod_prefix_to_base {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {X : ι → Set α} {d : ι → α → α → ℝ} {b : ι → α}
    (hb : ∀ i, b i ∈ X i) (hm : ∀ i, IsMetricOn (d i) (X i))
    {i k : ι} (hik : i ≠ k) {x z : α} (hx : x ∈ X i) (hw : some (k, z) ∈ wedgeSet X b)
    {γ : ℝ → WedgePt ι α}
    (hγ : IsGeodesicSegmentFor (wedgeDist d b) (wedgeSet X b) γ (wedgeArm b i x) (some (k, z))) :
    d i x (b i) ≤ wedgeDist d b (wedgeArm b i x) (some (k, z)) ∧
      (∀ s ∈ Icc 0 (d i x (b i)), γ s = wedgeArm b i (wedgeRetr b i (γ s))) ∧
      IsGeodesicSegmentFor (d i) (X i) (fun s => wedgeRetr b i (γ s)) x (b i) := by
  have hw_arm : wedgeArm b k z = some (k, z) := by simp [wedgeArm, hw.2]
  have hd_uw : wedgeDist d b (wedgeArm b i x) (some (k, z)) = d i x (b i) + d k (b k) z := by
    rw [← hw_arm, wedgeDist_arm_diff hb hm hik]
  have hle : d i x (b i) ≤ wedgeDist d b (wedgeArm b i x) (some (k, z)) := by
    rw [hd_uw]
    exact le_add_of_nonneg_right ((hm k).nonneg (hb k) hw.1)
  have hγ_t₀ : γ (d i x (b i)) = none := by
    by_cases hx0 : x = b i
    · subst hx0
      rw [(hm i).self (hb i), hγ.1]
      simp [wedgeArm]
    · have hu_some : wedgeArm b i x = some (i, x) := by simp [wedgeArm, hx0]
      rw [hu_some] at hγ
      exact wedgeGeod_splits_at_base hb hm hik ⟨hx, hx0⟩ hw hγ
  have hd_u_none : wedgeDist d b (wedgeArm b i x) none = d i x (b i) := by
    have hnone : (none : WedgePt ι α) = wedgeArm b i (b i) := by simp [wedgeArm]
    rw [hnone, wedgeDist_arm_same hb hm i]
  have hγ_pre : IsGeodesicSegmentFor (wedgeDist d b) (wedgeSet X b) γ (wedgeArm b i x) none := by
    refine ⟨hγ.1, ?_, ?_, ?_⟩
    · rwa [hd_u_none]
    · intro s hs
      rw [hd_u_none] at hs
      exact hγ.2.2.1 s ⟨hs.1, hs.2.trans hle⟩
    · intro s₁ hs₁ s₂ hs₂
      rw [hd_u_none] at hs₁ hs₂
      exact hγ.2.2.2 s₁ ⟨hs₁.1, hs₁.2.trans hle⟩ s₂ ⟨hs₂.1, hs₂.2.trans hle⟩
  obtain ⟨h_arm, h_geod⟩ := wedgeGeod_stays_inArm (v := none) hb hm (wedgeArm_mem hx) trivial
    (wedgeInArm_arm b i x) trivial hγ_pre
  rw [hd_u_none] at h_arm
  rw [wedgeRetr_arm] at h_geod
  exact ⟨hle, h_arm, h_geod⟩

private lemma wedgeGeod_suffix_from_base {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {X : ι → Set α} {d : ι → α → α → ℝ} {b : ι → α}
    (hb : ∀ i, b i ∈ X i) (hm : ∀ i, IsMetricOn (d i) (X i))
    {k i : ι} (hki : k ≠ i) {z x : α} (hw : some (k, z) ∈ wedgeSet X b) (hx : x ∈ X i)
    {γ : ℝ → WedgePt ι α}
    (hγ : IsGeodesicSegmentFor (wedgeDist d b) (wedgeSet X b) γ (some (k, z)) (wedgeArm b i x)) :
    wedgeDist d b (some (k, z)) (wedgeArm b i x) = d k z (b k) + d i (b i) x ∧
      (∀ s ∈ Icc 0 (d i (b i) x),
        γ (d k z (b k) + s) = wedgeArm b i (wedgeRetr b i (γ (d k z (b k) + s)))) ∧
      IsGeodesicSegmentFor (d i) (X i)
        (fun s => wedgeRetr b i (γ (d k z (b k) + s))) (b i) x := by
  have hmW := wedge_isMetricOn i hb hm
  have hw_arm : wedgeArm b k z = some (k, z) := by simp [wedgeArm, hw.2]
  have hd_wu : wedgeDist d b (some (k, z)) (wedgeArm b i x) = d k z (b k) + d i (b i) x := by
    rw [← hw_arm, wedgeDist_arm_diff hb hm hki]
  have hγ_rev := hγ.symm hmW hw (wedgeArm_mem hx)
  have hγ_tz : γ (d k z (b k)) = none := by
    have hrev_at : (fun t => γ (wedgeDist d b (some (k, z)) (wedgeArm b i x) - t))
        (d i x (b i)) = none := by
      by_cases hx0 : x = b i
      · subst hx0
        dsimp only
        rw [(hm i).self (hb i), sub_zero, hγ.2.1]
        simp [wedgeArm]
      · have hu_some : wedgeArm b i x = some (i, x) := by simp [wedgeArm, hx0]
        dsimp only
        rw [hu_some]
        rw [hu_some] at hγ_rev
        exact wedgeGeod_splits_at_base hb hm (Ne.symm hki) ⟨hx, hx0⟩ hw hγ_rev
    have hsub : wedgeDist d b (some (k, z)) (wedgeArm b i x) - d i x (b i) = d k z (b k) := by
      rw [hd_wu, (hm i).symm (hb i) hx]; ring
    simpa [hsub] using hrev_at
  set t_z := d k z (b k)
  have htz_nn : 0 ≤ t_z := (hm k).nonneg hw.1 (hb k)
  have hd_none_u : wedgeDist d b none (wedgeArm b i x) = d i (b i) x := by
    have hnone : (none : WedgePt ι α) = wedgeArm b i (b i) := by simp [wedgeArm]
    rw [hnone, wedgeDist_arm_same hb hm i]
  let γ_suf : ℝ → WedgePt ι α := fun s => γ (t_z + s)
  have hγ_suf : IsGeodesicSegmentFor (wedgeDist d b) (wedgeSet X b) γ_suf none (wedgeArm b i x) := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp [γ_suf, hγ_tz]
    · dsimp [γ_suf]
      rw [hd_none_u, ← hd_wu]
      exact hγ.2.1
    · intro s hs
      rw [hd_none_u] at hs
      exact hγ.2.2.1 (t_z + s) ⟨by linarith [hs.1, htz_nn], by rw [hd_wu]; linarith [hs.2]⟩
    · intro s₁ hs₁ s₂ hs₂
      rw [hd_none_u] at hs₁ hs₂
      have h1 : t_z + s₁ ∈ Icc 0 (wedgeDist d b (some (k, z)) (wedgeArm b i x)) :=
        ⟨by linarith [hs₁.1, htz_nn], by rw [hd_wu]; linarith [hs₁.2]⟩
      have h2 : t_z + s₂ ∈ Icc 0 (wedgeDist d b (some (k, z)) (wedgeArm b i x)) :=
        ⟨by linarith [hs₂.1, htz_nn], by rw [hd_wu]; linarith [hs₂.2]⟩
      rw [hγ.2.2.2 _ h1 _ h2]
      congr 1
      ring
  obtain ⟨h_arm, h_geod⟩ := wedgeGeod_stays_inArm (u := none) hb hm trivial (wedgeArm_mem hx)
    trivial (wedgeInArm_arm b i x) hγ_suf
  rw [hd_none_u] at h_arm
  rw [wedgeRetr_arm] at h_geod
  exact ⟨hd_wu, h_arm, h_geod⟩

private lemma wedge_thin_inArm {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {X : ι → Set α} {d : ι → α → α → ℝ} {b : ι → α}
    (hb : ∀ i, b i ∈ X i) (hm : ∀ i, IsMetricOn (d i) (X i))
    {δOf : ι → ℝ} {δ_W : ℝ} (hδ_le : ∀ i, δOf i ≤ δ_W)
    (hδ_thin : ∀ (i : ι), ∀ x ∈ X i, ∀ y ∈ X i, ∀ z ∈ X i,
      ∀ γ₁ γ₂ γ₃ : ℝ → α,
        IsGeodesicSegmentFor (d i) (X i) γ₁ x y →
        IsGeodesicSegmentFor (d i) (X i) γ₂ y z →
        IsGeodesicSegmentFor (d i) (X i) γ₃ z x →
        ∀ t ∈ Icc 0 (d i x y),
          (∃ s ∈ Icc 0 (d i y z), d i (γ₁ t) (γ₂ s) ≤ δOf i) ∨
          (∃ s ∈ Icc 0 (d i z x), d i (γ₁ t) (γ₃ s) ≤ δOf i))
    {i : ι} {u v w : WedgePt ι α}
    (hu : u ∈ wedgeSet X b) (hv : v ∈ wedgeSet X b) (hw : w ∈ wedgeSet X b)
    (hiu : wedgeInArm i u) (hiv : wedgeInArm i v)
    {γ₁ γ₂ γ₃ : ℝ → WedgePt ι α}
    (hγ₁ : IsGeodesicSegmentFor (wedgeDist d b) (wedgeSet X b) γ₁ u v)
    (hγ₂ : IsGeodesicSegmentFor (wedgeDist d b) (wedgeSet X b) γ₂ v w)
    (hγ₃ : IsGeodesicSegmentFor (wedgeDist d b) (wedgeSet X b) γ₃ w u)
    {t : ℝ} (ht : t ∈ Icc 0 (wedgeDist d b u v)) :
    (∃ s ∈ Icc 0 (wedgeDist d b v w), wedgeDist d b (γ₁ t) (γ₂ s) ≤ δ_W) ∨
      (∃ s ∈ Icc 0 (wedgeDist d b w u), wedgeDist d b (γ₁ t) (γ₃ s) ≤ δ_W) := by
  let x := wedgeRetr b i u
  let y := wedgeRetr b i v
  have hx : x ∈ X i := wedgeRetr_mem hb i hu
  have hy : y ∈ X i := wedgeRetr_mem hb i hv
  have hu_eq : wedgeArm b i x = u := wedgeArm_retr_of_inArm hu hiu
  have hv_eq : wedgeArm b i y = v := wedgeArm_retr_of_inArm hv hiv
  have hd_uv : wedgeDist d b u v = d i x y := by
    rw [← hu_eq, ← hv_eq, wedgeDist_arm_same hb hm i]
  obtain ⟨hγ₁_arm, hσ₁⟩ := wedgeGeod_stays_inArm hb hm hu hv hiu hiv hγ₁
  have ht_xy : t ∈ Icc 0 (d i x y) := by rwa [← hd_uv]
  by_cases hiw : wedgeInArm i w
  · let z := wedgeRetr b i w
    have hz : z ∈ X i := wedgeRetr_mem hb i hw
    have hw_eq : wedgeArm b i z = w := wedgeArm_retr_of_inArm hw hiw
    have hd_vw : wedgeDist d b v w = d i y z := by
      rw [← hv_eq, ← hw_eq, wedgeDist_arm_same hb hm i]
    have hd_wu : wedgeDist d b w u = d i z x := by
      rw [← hw_eq, ← hu_eq, wedgeDist_arm_same hb hm i]
    obtain ⟨hγ₂_arm, hσ₂⟩ := wedgeGeod_stays_inArm hb hm hv hw hiv hiw hγ₂
    obtain ⟨hγ₃_arm, hσ₃⟩ := wedgeGeod_stays_inArm hb hm hw hu hiw hiu hγ₃
    rcases hδ_thin i x hx y hy z hz _ _ _ hσ₁ hσ₂ hσ₃ t ht_xy with
      ⟨s, hs, hle⟩ | ⟨s, hs, hle⟩
    · left
      have hs' : s ∈ Icc 0 (wedgeDist d b v w) := by rwa [hd_vw]
      refine ⟨s, hs', ?_⟩
      rw [hγ₁_arm t ht, hγ₂_arm s hs', wedgeDist_arm_same hb hm i]
      exact hle.trans (hδ_le i)
    · right
      have hs' : s ∈ Icc 0 (wedgeDist d b w u) := by rwa [hd_wu]
      refine ⟨s, hs', ?_⟩
      rw [hγ₁_arm t ht, hγ₃_arm s hs', wedgeDist_arm_same hb hm i]
      exact hle.trans (hδ_le i)
  · cases w with
    | none =>
      exact (hiw trivial).elim
    | some kz =>
      rcases kz with ⟨k, z⟩
      have hki : k ≠ i := hiw
      rw [← hv_eq] at hγ₂
      rw [← hu_eq] at hγ₃
      obtain ⟨hle_vw, hγ₂_arm, hσ₂⟩ := wedgeGeod_prefix_to_base hb hm (Ne.symm hki) hy hw hγ₂
      obtain ⟨hd_wu, hγ₃_arm, hσ₃⟩ := wedgeGeod_suffix_from_base hb hm hki hw hx hγ₃
      rcases hδ_thin i x hx y hy (b i) (hb i) _ _ _ hσ₁ hσ₂ hσ₃ t ht_xy with
        ⟨s, hs, hle⟩ | ⟨s, hs, hle⟩
      · left
        have hs_vw : s ∈ Icc 0 (wedgeDist d b v (some (k, z))) := by
          rw [← hv_eq]
          exact ⟨hs.1, hs.2.trans hle_vw⟩
        refine ⟨s, hs_vw, ?_⟩
        rw [hγ₁_arm t ht, hγ₂_arm s hs, wedgeDist_arm_same hb hm i]
        exact hle.trans (hδ_le i)
      · right
        have htz_nn : 0 ≤ d k z (b k) := (hm k).nonneg hw.1 (hb k)
        have hs_wu : d k z (b k) + s ∈ Icc 0 (wedgeDist d b (some (k, z)) u) := by
          rw [← hu_eq, hd_wu]
          exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
        refine ⟨d k z (b k) + s, hs_wu, ?_⟩
        rw [hγ₁_arm t ht, hγ₃_arm s hs, wedgeDist_arm_same hb hm i]
        exact hle.trans (hδ_le i)

private lemma wedge_thin_cross_left {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {X : ι → Set α} {d : ι → α → α → ℝ} {b : ι → α}
    (hb : ∀ i, b i ∈ X i) (hm : ∀ i, IsMetricOn (d i) (X i))
    {δOf : ι → ℝ} {δ_W : ℝ} (hδ_le : ∀ i, δOf i ≤ δ_W)
    (hδ_thin : ∀ (i : ι), ∀ x ∈ X i, ∀ y ∈ X i, ∀ z ∈ X i,
      ∀ γ₁ γ₂ γ₃ : ℝ → α,
        IsGeodesicSegmentFor (d i) (X i) γ₁ x y →
        IsGeodesicSegmentFor (d i) (X i) γ₂ y z →
        IsGeodesicSegmentFor (d i) (X i) γ₃ z x →
        ∀ t ∈ Icc 0 (d i x y),
          (∃ s ∈ Icc 0 (d i y z), d i (γ₁ t) (γ₂ s) ≤ δOf i) ∨
          (∃ s ∈ Icc 0 (d i z x), d i (γ₁ t) (γ₃ s) ≤ δOf i))
    {i j : ι} (hij : i ≠ j) {x y : α} {w : WedgePt ι α}
    (hu : some (i, x) ∈ wedgeSet X b) (hv : some (j, y) ∈ wedgeSet X b) (hw : w ∈ wedgeSet X b)
    {γ₁ γ₂ γ₃ : ℝ → WedgePt ι α}
    (hγ₁ : IsGeodesicSegmentFor (wedgeDist d b) (wedgeSet X b) γ₁ (some (i, x)) (some (j, y)))
    (hγ₂ : IsGeodesicSegmentFor (wedgeDist d b) (wedgeSet X b) γ₂ (some (j, y)) w)
    (hγ₃ : IsGeodesicSegmentFor (wedgeDist d b) (wedgeSet X b) γ₃ w (some (i, x)))
    {t : ℝ} (ht : t ∈ Icc 0 (d i x (b i))) :
    (∃ s ∈ Icc 0 (wedgeDist d b (some (j, y)) w), wedgeDist d b (γ₁ t) (γ₂ s) ≤ δ_W) ∨
      (∃ s ∈ Icc 0 (wedgeDist d b w (some (i, x))), wedgeDist d b (γ₁ t) (γ₃ s) ≤ δ_W) := by
  have hu_arm : wedgeArm b i x = some (i, x) := by simp [wedgeArm, hu.2]
  rw [← hu_arm] at hγ₁ hγ₃
  obtain ⟨_, hγ₁_arm, hσ₁⟩ := wedgeGeod_prefix_to_base hb hm hij hu.1 hv hγ₁
  by_cases hiw : wedgeInArm i w
  · let z := wedgeRetr b i w
    have hz : z ∈ X i := wedgeRetr_mem hb i hw
    have hw_eq : wedgeArm b i z = w := wedgeArm_retr_of_inArm hw hiw
    rw [← hw_eq] at hγ₂
    obtain ⟨hd_vw, hγ₂_arm, hσ₂⟩ := wedgeGeod_suffix_from_base hb hm (Ne.symm hij) hv hz hγ₂
    obtain ⟨hγ₃_arm, hσ₃⟩ := wedgeGeod_stays_inArm hb hm hw (wedgeArm_mem hu.1)
      hiw (wedgeInArm_arm b i x) hγ₃
    rw [wedgeRetr_arm] at hσ₃
    rcases hδ_thin i x hu.1 (b i) (hb i) z hz _ _ _ hσ₁ hσ₂ hσ₃ t ht with
      ⟨s, hs, hle⟩ | ⟨s, hs, hle⟩
    · left
      have hty_nn : 0 ≤ d j y (b j) := (hm j).nonneg hv.1 (hb j)
      have hs_vw : d j y (b j) + s ∈ Icc 0 (wedgeDist d b (some (j, y)) w) := by
        rw [← hw_eq, hd_vw]
        exact ⟨by linarith [hs.1, hty_nn], by linarith [hs.2]⟩
      refine ⟨d j y (b j) + s, hs_vw, ?_⟩
      rw [hγ₁_arm t ht, hγ₂_arm s hs, wedgeDist_arm_same hb hm i]
      exact hle.trans (hδ_le i)
    · right
      have hd_wu : wedgeDist d b w (wedgeArm b i x) = d i z x := by
        rw [← hw_eq, wedgeDist_arm_same hb hm i]
      have hs_arm : s ∈ Icc 0 (wedgeDist d b w (wedgeArm b i x)) := by rwa [hd_wu]
      have hs' : s ∈ Icc 0 (wedgeDist d b w (some (i, x))) := by rwa [← hu_arm]
      refine ⟨s, hs', ?_⟩
      rw [hγ₁_arm t ht, hγ₃_arm s hs_arm, wedgeDist_arm_same hb hm i]
      exact hle.trans (hδ_le i)
  · cases w with
    | none =>
      exact (hiw trivial).elim
    | some kz =>
      rcases kz with ⟨k, z⟩
      have hki : k ≠ i := hiw
      obtain ⟨hd_wu, hγ₃_arm, hσ₃⟩ := wedgeGeod_suffix_from_base hb hm hki hw hu.1 hγ₃
      have hconst_bi : IsGeodesicSegmentFor (d i) (X i) (fun _ => b i) (b i) (b i) := by
        refine ⟨rfl, rfl, fun _ _ => hb i, fun s₁ hs₁ s₂ hs₂ => ?_⟩
        rw [(hm i).self (hb i)] at hs₁ hs₂
        have h1 : s₁ = 0 := le_antisymm hs₁.2 hs₁.1
        have h2 : s₂ = 0 := le_antisymm hs₂.2 hs₂.1
        subst h1 h2
        simp [(hm i).self (hb i)]
      have htz_nn : 0 ≤ d k z (b k) := (hm k).nonneg hw.1 (hb k)
      have hbi_nn : 0 ≤ d i (b i) x := (hm i).nonneg (hb i) hu.1
      rcases hδ_thin i x hu.1 (b i) (hb i) (b i) (hb i) _ _ _ hσ₁ hconst_bi hσ₃ t ht with
        ⟨_, _, hle⟩ | ⟨s, hs, hle⟩
      · right
        have hs0 : (0 : ℝ) ∈ Icc 0 (d i (b i) x) := ⟨le_rfl, hbi_nn⟩
        have hs_wu : d k z (b k) + 0 ∈ Icc 0 (wedgeDist d b (some (k, z)) (some (i, x))) := by
          rw [← hu_arm, hd_wu]
          exact ⟨by linarith [htz_nn], by linarith [hbi_nn]⟩
        refine ⟨d k z (b k) + 0, hs_wu, ?_⟩
        have hσ₃_0 : wedgeRetr b i (γ₃ (d k z (b k) + 0)) = b i := hσ₃.1
        rw [hγ₁_arm t ht, hγ₃_arm 0 hs0, wedgeDist_arm_same hb hm i, hσ₃_0]
        exact hle.trans (hδ_le i)
      · right
        have hs_wu : d k z (b k) + s ∈ Icc 0 (wedgeDist d b (some (k, z)) (some (i, x))) := by
          rw [← hu_arm, hd_wu]
          exact ⟨by linarith [hs.1, htz_nn], by linarith [hs.2]⟩
        refine ⟨d k z (b k) + s, hs_wu, ?_⟩
        rw [hγ₁_arm t ht, hγ₃_arm s hs, wedgeDist_arm_same hb hm i]
        exact hle.trans (hδ_le i)

private lemma wedge_isGromovHyperbolic {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    {X : ι → Set α} {d : ι → α → α → ℝ} {b : ι → α}
    (i₀ : ι) (s_ι : Finset ι) (hs_all : ∀ i : ι, i ∈ s_ι)
    (hb : ∀ i, b i ∈ X i)
    (hgh : ∀ i, IsGromovHyperbolicFor (d i) (X i)) :
    IsGromovHyperbolicFor (wedgeDist d b) (wedgeSet X b) := by
  have hgeo : ∀ i, IsGeodesicFor (d i) (X i) := fun i => (hgh i).1
  have hm : ∀ i, IsMetricOn (d i) (X i) := fun i => (hgeo i).1
  have hmW := wedge_isMetricOn i₀ hb hm
  choose δOf hδOf_nn hδOf_thin using fun i => (hgh i).2
  have hs_ne : s_ι.Nonempty := ⟨i₀, hs_all i₀⟩
  let δ_W : ℝ := s_ι.sup' hs_ne δOf
  have hδ_W_nn : 0 ≤ δ_W := (hδOf_nn i₀).trans (Finset.le_sup' δOf (hs_all i₀))
  have hδ_le : ∀ i, δOf i ≤ δ_W := fun i => Finset.le_sup' δOf (hs_all i)
  refine ⟨wedge_isGeodesicFor i₀ hb hgeo, δ_W, hδ_W_nn, ?_⟩
  intro u hu v hv w hw γ₁ γ₂ γ₃ hγ₁ hγ₂ hγ₃ t ht
  rcases wedge_exists_common_arm_or_diff i₀ u v with ⟨i, hiu, hiv⟩ | ⟨i, j, x, y, hij, rfl, rfl⟩
  · exact wedge_thin_inArm hb hm hδ_le hδOf_thin hu hv hw hiu hiv hγ₁ hγ₂ hγ₃ ht
  · rcases le_or_gt t (d i x (b i)) with hle | hgt
    · exact wedge_thin_cross_left hb hm hδ_le hδOf_thin hij hu hv hw hγ₁ hγ₂ hγ₃ ⟨ht.1, hle⟩
    · set L₁ := wedgeDist d b (some (i, x)) (some (j, y))
      set L₂ := wedgeDist d b (some (j, y)) w
      set L₃ := wedgeDist d b w (some (i, x))
      have hL₁_eq : L₁ = d i x (b i) + d j y (b j) := by
        dsimp [L₁]; simp [wedgeDist, hij, (hm j).symm (hb j) hv.1]
      have ht' : L₁ - t ∈ Icc 0 (d j y (b j)) := ⟨by linarith [ht.2], by linarith [hL₁_eq]⟩
      have hγ₁' := hγ₁.symm hmW hu hv
      have hγ₂' := hγ₃.symm hmW hw hu
      have hγ₃' := hγ₂.symm hmW hv hw
      rcases wedge_thin_cross_left hb hm hδ_le hδOf_thin (Ne.symm hij) hv hu hw
          hγ₁' hγ₂' hγ₃' ht' with ⟨s', hs', hle⟩ | ⟨s', hs', hle⟩
      · right
        have hs'_L₃ : s' ∈ Icc 0 L₃ := by rwa [hmW.symm hu hw] at hs'
        refine ⟨L₃ - s', ⟨by linarith [hs'_L₃.2], by linarith [hs'_L₃.1]⟩, ?_⟩
        have h1 : wedgeDist d b (some (i, x)) (some (j, y)) - (L₁ - t) = t := by
          dsimp [L₁]; ring
        simpa [h1, L₃] using hle
      · left
        have hs'_L₂ : s' ∈ Icc 0 L₂ := by rwa [hmW.symm hw hv] at hs'
        refine ⟨L₂ - s', ⟨by linarith [hs'_L₂.2], by linarith [hs'_L₂.1]⟩, ?_⟩
        have h1 : wedgeDist d b (some (i, x)) (some (j, y)) - (L₁ - t) = t := by
          dsimp [L₁]; ring
        simpa [h1, L₂] using hle

private lemma frontier_ball_subset_connectedComponentIn {n : ℕ} {U : Set (Cn n)} {r_tub : ℝ}
    (hr_tub_pos : 0 < r_tub)
    (hcd : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub))
    (hret : ∀ x ∈ tubularNbhd U r_tub,
      x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
        outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
          realGrad (signedDist U) x)
    {p q : Cn n} (hp : p ∈ frontier U) (hq : q ∈ frontier U)
    (hq_ball : q ∈ Metric.ball p (r_tub / 2)) :
    q ∈ connectedComponentIn (frontier U) p := by
  have hball_tub : Metric.ball p (r_tub / 2) ⊆ tubularNbhd U r_tub := by
    intro z hz
    refine (mem_tubularNbhd_iff U r_tub z).mpr ⟨⟨p, hp⟩, ?_⟩
    have h1 := (le_abs_self _).trans (abs_bdist_sub_bdist_le U z p)
    rw [bdist_eq_zero_of_mem_frontier hp, sub_zero] at h1
    exact h1.trans_lt ((Metric.mem_ball.mp hz).trans (half_lt_self hr_tub_pos))
  let seg : ℝ → Cn n := fun s => (1 - s) • p + s • q
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_id).smul continuous_const).add
      (continuous_id.smul continuous_const)
  have hseg_in_tub : ∀ s ∈ Icc (0 : ℝ) 1, seg s ∈ tubularNbhd U r_tub := by
    intro s hs
    exact hball_tub ((convex_ball p (r_tub / 2))
      (Metric.mem_ball_self (half_pos hr_tub_pos)) hq_ball
      (sub_nonneg.mpr hs.2) hs.1 (by ring))
  let γ_fr : ℝ → Cn n := fun s => collarProj U (seg s)
  have hγ_cont : ContinuousOn γ_fr (Icc (0 : ℝ) 1) :=
    (contDiffOn_collarProj hcd).continuousOn.comp hseg_cont.continuousOn hseg_in_tub
  have hγ_fr : ∀ s ∈ Icc (0 : ℝ) 1, γ_fr s ∈ frontier U :=
    fun s hs => (hret (seg s) (hseg_in_tub s hs)).1
  have hγ0 : γ_fr 0 = p := by
    simp [γ_fr, seg, collarProj, signedDist_eq_zero_of_mem_frontier hp]
  have hγ1 : γ_fr 1 = q := by
    simp [γ_fr, seg, collarProj, signedDist_eq_zero_of_mem_frontier hq]
  have himg_pre : IsPreconnected (γ_fr '' Icc (0 : ℝ) 1) :=
    (isConnected_Icc zero_le_one).isPreconnected.image _ hγ_cont
  have hp_img : p ∈ γ_fr '' Icc (0 : ℝ) 1 := ⟨0, left_mem_Icc.mpr zero_le_one, hγ0⟩
  have himg_sub : γ_fr '' Icc (0 : ℝ) 1 ⊆ frontier U := by
    rintro _ ⟨s, hs, rfl⟩; exact hγ_fr s hs
  exact himg_pre.subset_connectedComponentIn hp_img himg_sub
    ⟨1, right_mem_Icc.mpr zero_le_one, hγ1⟩

private lemma isClosed_connectedComponentIn_frontier {n : ℕ} {U : Set (Cn n)} {p : Cn n}
    (hp : p ∈ frontier U) :
    IsClosed (connectedComponentIn (frontier U) p) := by
  have hpM : p ∈ connectedComponentIn (frontier U) p := mem_connectedComponentIn hp
  have hcl_sub_fr : closure (connectedComponentIn (frontier U) p) ⊆ frontier U :=
    closure_minimal (connectedComponentIn_subset (frontier U) p) isClosed_frontier
  have hcl_pre : IsPreconnected (closure (connectedComponentIn (frontier U) p)) :=
    isPreconnected_connectedComponentIn.closure
  exact isClosed_of_closure_subset
    (hcl_pre.subset_connectedComponentIn (subset_closure hpM) hcl_sub_fr)

private lemma continuousOn_dist_from {α : Type*} [TopologicalSpace α]
    {S : Set α} {d : α → α → ℝ} (hm : IsMetricOn d S) (htop : InducesTopologyOn d S)
    {x₀ : α} (hx₀ : x₀ ∈ S) :
    ContinuousOn (fun x => d x₀ x) S := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hnhds : {y | y ∈ S ∧ d x y < ε} ∈ 𝓝[S] x :=
    Filter.inter_mem self_mem_nhdsWithin ((inducesTopologyOn_iff.mp htop x hx).1 ε hε)
  filter_upwards [hnhds] with y ⟨hy, hxy⟩
  rw [Real.dist_eq, hm.symm hx₀ hy, hm.symm hx₀ hx, hm.symm hx hy] at *
  exact (hm.abs_sub_le hy hx hx₀).trans_lt hxy

private lemma domain_gromov {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Cn n)} (hb : Bornology.IsBounded U) (hD : IsDomain U)
    {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hr₀_tub : ∃ r_tub : ℝ, r₀ < r_tub ∧
      ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub) ∧
      (∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1) ∧
      (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
        signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
      (∀ x ∈ tubularNbhd U r_tub,
        x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
          outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
            realGrad (signedDist U) x))
    {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v)
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖)
    {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    {c C : ℝ} (hc : 0 < c) (hC : c ≤ C)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
      F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
        C * (|a| + H t p v))
    (hprop : ∀ p ∈ frontier U,
      IsProperFor
        (integratedDist (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
        (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)))
    (hgh : ∀ p ∈ frontier U,
      IsGromovHyperbolicFor
        (integratedDist (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
        (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ))) :
    IsGromovHyperbolicFor (integratedDist U F) U := by
  classical
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  rcases hb.subset_closedBall (0 : Cn n) with ⟨R_ball, hR_ball⟩
  obtain ⟨hm, htop⟩ := domain_metric_and_topology hD hF_hom hF_loc
  obtain ⟨hF0, _, hF_pos_hom, _⟩ := gauge_basic_props hF_hom
  have hreach := domain_reachable_finite_length hD hF_hom hF_loc
  have hprop_U := domain_proper hn hb hD hr₀ hr₀_tub hF_hom hF_loc hhom hpos hc hsplit
  have hgeo_U : IsGeodesicFor (integratedDist U F) U :=
    Cited.hopfRinow U (integratedDist U F) hm (domain_hasApproxMidpoints hD hF_hom hF_loc) hprop_U
  obtain ⟨r_tub, hr_tub, hcd, hunit, hray, hret⟩ := hr₀_tub
  have hr_tub_pos : 0 < r_tub := hr₀.trans hr_tub
  have hfr_ne : (frontier U).Nonempty := frontier_nonempty_of_isBounded hn hD.nonempty hb
  have hfr_comp : IsCompact (frontier U) :=
    (isCompact_closedBall (0 : Cn n) R_ball).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hR_ball Metric.isClosed_closedBall))
  -- Step 1: Finite set of boundary connected components
  have hnhds_fr : ∀ p ∈ frontier U, Metric.ball p (r_tub / 2) ∈ 𝓝 p :=
    fun p _ => Metric.ball_mem_nhds p (half_pos hr_tub_pos)
  obtain ⟨T₀, hT₀_sub, hT₀_cov⟩ :=
    hfr_comp.elim_nhds_subcover (fun p => Metric.ball p (r_tub / 2)) hnhds_fr
  have hT₀_ne : T₀.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hfr_ne
    rcases mem_iUnion₂.mp (hT₀_cov hp₀) with ⟨p, hpT, _⟩
    exact ⟨p, hpT⟩
  let comps : Finset (Set (Cn n)) := T₀.image (connectedComponentIn (frontier U))
  have hcomps_ne : comps.Nonempty := hT₀_ne.image _
  have hcomp_mem : ∀ q ∈ frontier U, connectedComponentIn (frontier U) q ∈ comps := by
    intro q hq
    rcases mem_iUnion₂.mp (hT₀_cov hq) with ⟨p, hpT, hq_ball⟩
    have hp_fr : p ∈ frontier U := hT₀_sub p hpT
    have hq_in_p : q ∈ connectedComponentIn (frontier U) p :=
      frontier_ball_subset_connectedComponentIn hr_tub_pos hcd hret hp_fr hq hq_ball
    rw [← connectedComponentIn_eq hq_in_p]
    exact Finset.mem_image_of_mem _ hpT
  let Idx := {M : Set (Cn n) // M ∈ comps}
  let i₀ : Idx := ⟨hcomps_ne.choose, hcomps_ne.choose_spec⟩
  let rep : Idx → Cn n := fun i => (Finset.mem_image.mp i.2).choose
  have hrep_fr : ∀ i : Idx, rep i ∈ frontier U :=
    fun i => hT₀_sub (rep i) (Finset.mem_image.mp i.2).choose_spec.1
  have hrep_eq : ∀ i : Idx, connectedComponentIn (frontier U) (rep i) = i.1 :=
    fun i => (Finset.mem_image.mp i.2).choose_spec.2
  -- Step 2: Collar arms and uniform bound on M_i × {0}
  let X : Idx → Set (Cn n × ℝ) := fun i => i.1 ×ˢ Ici (0 : ℝ)
  let d_arm : Idx → (Cn n × ℝ) → (Cn n × ℝ) → ℝ :=
    fun i => integratedDist (X i) (collarGauge H)
  let b : Idx → Cn n × ℝ := fun i => (rep i, 0)
  have hrep_in : ∀ i : Idx, rep i ∈ i.1 := fun i => by
    rw [← hrep_eq i]; exact mem_connectedComponentIn (hrep_fr i)
  have hb_mem : ∀ i : Idx, b i ∈ X i := fun i => ⟨hrep_in i, mem_Ici.mpr le_rfl⟩
  have hprop_i : ∀ i : Idx, IsProperFor (d_arm i) (X i) := fun i => by
    dsimp [d_arm, X]
    rw [← hrep_eq i]
    exact hprop (rep i) (hrep_fr i)
  have hgh_i : ∀ i : Idx, IsGromovHyperbolicFor (d_arm i) (X i) := fun i => by
    dsimp [d_arm, X]
    rw [← hrep_eq i]
    exact hgh (rep i) (hrep_fr i)
  have hm_i : ∀ i : Idx, IsMetricOn (d_arm i) (X i) := fun i => (hgh_i i).1.1
  have hM_comp : ∀ i : Idx, IsCompact i.1 := fun i => by
    rw [← hrep_eq i]
    exact hfr_comp.of_isClosed_subset (isClosed_connectedComponentIn_frontier (hrep_fr i))
      (connectedComponentIn_subset (frontier U) (rep i))
  have hD_exists : ∀ i : Idx, ∃ D_i : ℝ, 0 ≤ D_i ∧ ∀ q ∈ i.1, d_arm i (b i) (q, 0) ≤ D_i := by
    intro i
    let K_i : Set (Cn n × ℝ) := (fun q : Cn n => (q, (0 : ℝ))) '' i.1
    have hK_comp : IsCompact K_i := (hM_comp i).image (continuous_id.prodMk continuous_const)
    have hK_ne : K_i.Nonempty := ⟨b i, rep i, hrep_in i, rfl⟩
    have hK_sub : K_i ⊆ X i := by rintro _ ⟨q, hq, rfl⟩; exact ⟨hq, mem_Ici.mpr le_rfl⟩
    have hcont_d : ContinuousOn (fun pt => d_arm i (b i) pt) K_i :=
      (continuousOn_dist_from (hm_i i) (hprop_i i).inducesTopologyOn (hb_mem i)).mono hK_sub
    obtain ⟨pt_max, hpt_max, hmax⟩ := hK_comp.exists_isMaxOn hK_ne hcont_d
    refine ⟨d_arm i (b i) pt_max, (hm_i i).nonneg (hb_mem i) (hK_sub hpt_max), fun q hq => ?_⟩
    exact hmax ⟨q, hq, rfl⟩
  choose D_of hD_of_nn hD_of_bd using hD_exists
  let s_Idx : Finset Idx := comps.attach
  have hs_Idx_all : ∀ i : Idx, i ∈ s_Idx := fun i => Finset.mem_attach comps i
  have hs_Idx_ne : s_Idx.Nonempty := ⟨i₀, hs_Idx_all i₀⟩
  let D_base : ℝ := s_Idx.sup' hs_Idx_ne D_of
  have hD_base_nn : 0 ≤ D_base := (hD_of_nn i₀).trans (Finset.le_sup' D_of (hs_Idx_all i₀))
  have hD_base_bd : ∀ (i : Idx), ∀ q ∈ i.1, d_arm i (b i) (q, 0) ≤ D_base :=
    fun i q hq => (hD_of_bd i q hq).trans (Finset.le_sup' D_of (hs_Idx_all i))
  -- Step 3: Metric wedge (W, d_W) and Gromov hyperbolicity
  let W : Set (WedgePt Idx (Cn n × ℝ)) := wedgeSet X b
  let d_W : WedgePt Idx (Cn n × ℝ) → WedgePt Idx (Cn n × ℝ) → ℝ := wedgeDist d_arm b
  have hnone_W : (none : WedgePt Idx (Cn n × ℝ)) ∈ W := trivial
  have hm_W : IsMetricOn d_W W := wedge_isMetricOn i₀ hb_mem hm_i
  have hGW : IsGromovHyperbolicFor d_W W :=
    wedge_isGromovHyperbolic i₀ s_Idx hs_Idx_all hb_mem hgh_i
  -- Step 4: Map f : U → W and collar helper lemmas
  let compOf : Cn n → Idx := fun q =>
    if hq : q ∈ frontier U then ⟨connectedComponentIn (frontier U) q, hcomp_mem q hq⟩ else i₀
  have hcompOf_val : ∀ {q : Cn n}, q ∈ frontier U →
      (compOf q).1 = connectedComponentIn (frontier U) q := by
    intro q hq
    simp [compOf, hq]
  let armPt : Cn n → WedgePt Idx (Cn n × ℝ) := fun z =>
    wedgeArm b (compOf (collarProj U z)) (collarProj U z, collarDepth U r₀ z)
  have harmPt_mem : ∀ {z : Cn n}, z ∈ U → bdist U z ≤ r₀ → armPt z ∈ W := by
    intro z hzU hzb
    obtain ⟨hz_fr, hz_nn, _⟩ := collar_backward_inverse hn hb hD hr₀ hr_tub hret hzU hzb
    refine wedgeArm_mem ⟨?_, hz_nn⟩
    rw [hcompOf_val hz_fr]
    exact mem_connectedComponentIn hz_fr
  have harmPt_r₀_bd : ∀ {z : Cn n}, z ∈ U → bdist U z = r₀ →
      d_W none (armPt z) ≤ D_base ∧ d_W (armPt z) none ≤ D_base := by
    intro z hzU hzb
    obtain ⟨hz_fr, _, _⟩ := collar_backward_inverse hn hb hD hr₀ hr_tub hret hzU hzb.le
    have hdepth0 : collarDepth U r₀ z = 0 := by
      unfold collarDepth
      rw [hzb, div_self hr₀.ne', Real.log_one, neg_zero]
    let i := compOf (collarProj U z)
    have hq_in : collarProj U z ∈ i.1 := by
      rw [hcompOf_val hz_fr]
      exact mem_connectedComponentIn hz_fr
    have hnone_eq : (none : WedgePt Idx (Cn n × ℝ)) = wedgeArm b i (b i) := by simp [wedgeArm]
    have hd1 : d_W none (armPt z) ≤ D_base := by
      dsimp [armPt]
      rw [hdepth0, hnone_eq]
      change wedgeDist d_arm b (wedgeArm b i (b i)) (wedgeArm b i (collarProj U z, 0)) ≤ D_base
      rw [wedgeDist_arm_same hb_mem hm_i i]
      exact hD_base_bd i (collarProj U z) hq_in
    refine ⟨hd1, ?_⟩
    rw [hm_W.symm (harmPt_mem hzU hzb.le) hnone_W]
    exact hd1
  have harmPt_curve_le : ∀ {z₁ z₂ : Cn n} {γ : ℝ → Cn n},
      IsAdmissibleCurve U z₁ z₂ γ →
      (∀ s ∈ Icc (0 : ℝ) 1, bdist U (γ s) ≤ r₀) →
      gaugeLength F γ ≠ ⊤ →
      d_W (armPt z₁) (armPt z₂) ≤ c⁻¹ * (gaugeLength F γ).toReal := by
    intro z₁ z₂ γ hγ hγ_col hfin
    have hz₁U : z₁ ∈ U := hγ.2.1 ▸ hγ.2.2.2 0 (left_mem_Icc.mpr zero_le_one)
    have hz₂U : z₂ ∈ U := hγ.2.2.1 ▸ hγ.2.2.2 1 (right_mem_Icc.mpr zero_le_one)
    have hz₁b : bdist U z₁ ≤ r₀ := hγ.2.1 ▸ hγ_col 0 (left_mem_Icc.mpr zero_le_one)
    have hz₂b : bdist U z₂ ≤ r₀ := hγ.2.2.1 ▸ hγ_col 1 (right_mem_Icc.mpr zero_le_one)
    have hz₁_fr : collarProj U z₁ ∈ frontier U :=
      (collar_backward_inverse hn hb hD hr₀ hr_tub hret hz₁U hz₁b).1
    have hz₂_fr : collarProj U z₂ ∈ frontier U :=
      (collar_backward_inverse hn hb hD hr₀ hr_tub hret hz₂U hz₂b).1
    obtain ⟨hz₂_comp, _, σ_col, hσ_col_adm, hcol_bound⟩ :=
      backward_collar_curve_bounds hn hb hD hr₀ hr_tub hcd hret hhom hpos hc hsplit hγ hγ_col
    let i := compOf (collarProj U z₁)
    have hcomp_eq : compOf (collarProj U z₂) = i := by
      refine Subtype.ext ?_
      rw [hcompOf_val hz₂_fr, hcompOf_val hz₁_fr]
      exact (connectedComponentIn_eq hz₂_comp).symm
    have hσ_adm' : IsAdmissibleCurve (X i)
        (collarProj U z₁, collarDepth U r₀ z₁)
        (collarProj U z₂, collarDepth U r₀ z₂) σ_col := by
      dsimp [X]
      rw [hcompOf_val hz₁_fr]
      exact hσ_col_adm
    have hσ_fin : gaugeLength (collarGauge H) σ_col ≠ ⊤ := by
      intro htop
      rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne'] at hcol_bound
      exact hfin (top_unique hcol_bound)
    have hto : c * (gaugeLength (collarGauge H) σ_col).toReal ≤ (gaugeLength F γ).toReal := by
      have h1 := ENNReal.toReal_mono hfin hcol_bound
      rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hc.le] at h1
    have hd_arm_le : d_arm i (collarProj U z₁, collarDepth U r₀ z₁)
        (collarProj U z₂, collarDepth U r₀ z₂) ≤ (gaugeLength (collarGauge H) σ_col).toReal :=
      integratedDist_le_of_isAdmissibleCurve hσ_adm' ENNReal.toReal_nonneg
        (by rw [ENNReal.ofReal_toReal hσ_fin])
    have hd_eq : d_W (armPt z₁) (armPt z₂) =
        d_arm i (collarProj U z₁, collarDepth U r₀ z₁)
          (collarProj U z₂, collarDepth U r₀ z₂) := by
      dsimp [armPt, d_W]
      rw [hcomp_eq, wedgeDist_arm_same hb_mem hm_i i]
    rw [hd_eq]
    calc d_arm i (collarProj U z₁, collarDepth U r₀ z₁) (collarProj U z₂, collarDepth U r₀ z₂)
        ≤ (gaugeLength (collarGauge H) σ_col).toReal := hd_arm_le
      _ = c⁻¹ * (c * (gaugeLength (collarGauge H) σ_col).toReal) :=
          (inv_mul_cancel_left₀ hc.ne' _).symm
      _ ≤ c⁻¹ * (gaugeLength F γ).toReal :=
          mul_le_mul_of_nonneg_left hto (inv_nonneg.mpr hc.le)
  let f : Cn n → WedgePt Idx (Cn n × ℝ) := fun x =>
    if x ∈ U ∧ bdist U x < r₀ then armPt x else none
  have hf_pos : ∀ {z : Cn n}, z ∈ U → bdist U z < r₀ → f z = armPt z :=
    fun hzU hzb => ite_eq_left_iff.mpr fun h => (h ⟨hzU, hzb⟩).elim
  have hf_neg : ∀ {z : Cn n}, ¬ bdist U z < r₀ → f z = none :=
    fun hzb => ite_eq_right_iff.mpr fun h => (hzb h.2).elim
  have hf_maps : MapsTo f U W := by
    intro x hxU
    by_cases hxb : bdist U x < r₀
    · rw [hf_pos hxU hxb]
      exact harmPt_mem hxU hxb.le
    · rw [hf_neg hxb]
      exact hnone_W
  -- Step 5: Upper bound d_W (f x) (f y) ≤ c⁻¹ * integratedDist U F x y + 2 * D_base
  have hqi_upper : ∀ x ∈ U, ∀ y ∈ U,
      d_W (f x) (f y) ≤ c⁻¹ * integratedDist U F x y + 2 * D_base := by
    intro x hxU y hyU
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    let ε : ℝ := c * δ
    have hε : 0 < ε := mul_pos hc hδ
    obtain ⟨σ₀, hσ₀, hfin₀⟩ := hreach x hxU y hyU
    have hed_ne_top : integratedEdist U F x y ≠ ⊤ :=
      ne_top_of_le_ne_top hfin₀ (integratedEdist_le_gaugeLength hσ₀)
    have hed_lt : integratedEdist U F x y < ENNReal.ofReal (integratedDist U F x y + ε) := by
      rw [ENNReal.ofReal_add (integratedDist_nonneg U F x y) hε.le,
        integratedDist_eq_toReal, ENNReal.ofReal_toReal hed_ne_top]
      exact ENNReal.lt_add_right hed_ne_top (ENNReal.ofReal_pos.mpr hε).ne'
    obtain ⟨γ, hγ_lt⟩ := iInf_lt_iff.mp hed_lt
    obtain ⟨hγ, hlen_lt⟩ := iInf_lt_iff.mp hγ_lt
    have hγ_fin : gaugeLength F γ ≠ ⊤ := ne_top_of_lt hlen_lt
    have hγ_toReal_le : (gaugeLength F γ).toReal ≤ integratedDist U F x y + ε := by
      rw [← ENNReal.toReal_ofReal (add_nonneg (integratedDist_nonneg U F x y) hε.le)]
      exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hlen_lt.le
    obtain ⟨⟨K_γ, hK_γ⟩, hγ0, hγ1, hγ_mem⟩ := hγ
    have hγ_adm : IsAdmissibleCurve U x y γ := ⟨⟨K_γ, hK_γ⟩, hγ0, hγ1, hγ_mem⟩
    let A : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | r₀ ≤ bdist U (γ s)}
    have h_curve_bd : d_W (f x) (f y) ≤ c⁻¹ * (gaugeLength F γ).toReal + 2 * D_base := by
      rcases A.eq_empty_or_nonempty with hA_empty | hA_ne
      · have hall_lt : ∀ s ∈ Icc (0 : ℝ) 1, bdist U (γ s) < r₀ := by
          intro s hs
          by_contra hge
          push Not at hge
          have hsA : s ∈ A := ⟨hs, hge⟩
          rw [hA_empty] at hsA
          exact hsA
        have hxb : bdist U x < r₀ := hγ0 ▸ hall_lt 0 (left_mem_Icc.mpr zero_le_one)
        have hyb : bdist U y < r₀ := hγ1 ▸ hall_lt 1 (right_mem_Icc.mpr zero_le_one)
        have hfx : f x = armPt x := hf_pos hxU hxb
        have hfy : f y = armPt y := hf_pos hyU hyb
        rw [hfx, hfy]
        have h1 := harmPt_curve_le hγ_adm (fun s hs => (hall_lt s hs).le) hγ_fin
        linarith [h1, hD_base_nn]
      · have hA_bdd_lo : BddBelow A := ⟨0, fun _ hs => hs.1.1⟩
        have hA_bdd_hi : BddAbove A := ⟨1, fun _ hs => hs.1.2⟩
        have hA_cl : IsClosed A :=
          isClosed_Icc.inter
            (isClosed_le continuous_const ((continuous_bdist U).comp hK_γ.continuous))
        let s₁ : ℝ := sInf A
        let s₂ : ℝ := sSup A
        have hs₁_mem : s₁ ∈ A := hA_cl.csInf_mem hA_ne hA_bdd_lo
        have hs₂_mem : s₂ ∈ A := hA_cl.csSup_mem hA_ne hA_bdd_hi
        have hs₁₂ : s₁ ≤ s₂ := le_csSup hA_bdd_hi hs₁_mem
        have hsub₁_fin : gaugeLength F (subCurve γ 0 s₁) ≠ ⊤ :=
          ne_top_of_le_ne_top hγ_fin
            (gaugeLength_subCurve_le hF0 hF_pos_hom hγ_mem le_rfl hs₁_mem.1.1 hs₁_mem.1.2)
        have hsub₂_fin : gaugeLength F (subCurve γ s₂ 1) ≠ ⊤ :=
          ne_top_of_le_ne_top hγ_fin
            (gaugeLength_subCurve_le hF0 hF_pos_hom hγ_mem hs₂_mem.1.1 hs₂_mem.1.2 le_rfl)
        have hfx_none : d_W (f x) none ≤
            c⁻¹ * (gaugeLength F (subCurve γ 0 s₁)).toReal + D_base := by
          rcases lt_or_ge (bdist U x) r₀ with hxb | hxb
          · have hfx : f x = armPt x := hf_pos hxU hxb
            have hs₁_pos : 0 < s₁ := by
              rcases eq_or_lt_of_le hs₁_mem.1.1 with h0 | hpos
              · exfalso
                have h0A : (0 : ℝ) ∈ A := h0 ▸ hs₁_mem
                have h_ge : r₀ ≤ bdist U x := by simpa [A, hγ0] using h0A.2
                linarith [h_ge, hxb]
              · exact hpos
            have h_before : ∀ u, 0 ≤ u → u < s₁ → bdist U (γ u) < r₀ := by
              intro u hu0 hus
              have hnot : u ∉ A := notMem_of_lt_csInf hus hA_bdd_lo
              by_contra hge
              push Not at hge
              exact hnot ⟨⟨hu0, hus.le.trans hs₁_mem.1.2⟩, hge⟩
            have hs₁_eq : bdist U (γ s₁) = r₀ := by
              refine le_antisymm ?_ hs₁_mem.2
              by_contra hgt
              push Not at hgt
              have hcont_b : ContinuousAt (fun u : ℝ => bdist U (γ u)) s₁ :=
                ((continuous_bdist U).comp hK_γ.continuous).continuousAt
              obtain ⟨η_s, hη_s, hsub_s⟩ :=
                Metric.mem_nhds_iff.mp (hcont_b.eventually (Ioi_mem_nhds hgt))
              let u : ℝ := max (s₁ / 2) (s₁ - η_s / 2)
              have hu_lt : u < s₁ := max_lt (half_lt_self hs₁_pos) (by linarith [hη_s])
              have hu_nn : 0 ≤ u := (half_pos hs₁_pos).le.trans (le_max_left _ _)
              have hu_ball : u ∈ Metric.ball s₁ η_s := by
                rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hu_lt)]
                have hu_ge : s₁ - η_s / 2 ≤ u := le_max_right _ _
                linarith [hu_ge, hη_s]
              exact (h_before u hu_nn hu_lt).not_gt (hsub_s hu_ball)
            have hsub₁_col : ∀ s ∈ Icc (0 : ℝ) 1, bdist U (subCurve γ 0 s₁ s) ≤ r₀ := by
              intro s _
              have hu := subCurve_mem_Icc hs₁_mem.1.1 s
              dsimp [subCurve]
              rcases eq_or_lt_of_le hu.2 with heq | hlt
              · rw [heq, hs₁_eq]
              · exact (h_before _ hu.1 hlt).le
            have hsub₁_adm : IsAdmissibleCurve U x (γ s₁) (subCurve γ 0 s₁) := by
              have h := isAdmissibleCurve_subCurve hγ_adm le_rfl hs₁_mem.1.1 hs₁_mem.1.2
              rwa [hγ0] at h
            have hγs₁_U : γ s₁ ∈ U := hγ_mem s₁ hs₁_mem.1
            rw [hfx]
            calc d_W (armPt x) none
                ≤ d_W (armPt x) (armPt (γ s₁)) + d_W (armPt (γ s₁)) none :=
                  hm_W.triangle (harmPt_mem hxU hxb.le) (harmPt_mem hγs₁_U hs₁_eq.le) hnone_W
              _ ≤ c⁻¹ * (gaugeLength F (subCurve γ 0 s₁)).toReal + D_base :=
                  add_le_add (harmPt_curve_le hsub₁_adm hsub₁_col hsub₁_fin)
                    (harmPt_r₀_bd hγs₁_U hs₁_eq).2
          · have hfx : f x = none := hf_neg (not_lt_of_ge hxb)
            rw [hfx, hm_W.self hnone_W]
            exact add_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) ENNReal.toReal_nonneg) hD_base_nn
        have hfy_none : d_W none (f y) ≤
            c⁻¹ * (gaugeLength F (subCurve γ s₂ 1)).toReal + D_base := by
          rcases lt_or_ge (bdist U y) r₀ with hyb | hyb
          · have hfy : f y = armPt y := hf_pos hyU hyb
            have hs₂_lt1 : s₂ < 1 := by
              rcases eq_or_lt_of_le hs₂_mem.1.2 with h1 | hlt
              · exfalso
                have h1A : (1 : ℝ) ∈ A := h1 ▸ hs₂_mem
                have h_ge : r₀ ≤ bdist U y := by simpa [A, hγ1] using h1A.2
                linarith [h_ge, hyb]
              · exact hlt
            have h_after : ∀ u, s₂ < u → u ≤ 1 → bdist U (γ u) < r₀ := by
              intro u hus hu1
              have hnot : u ∉ A := notMem_of_csSup_lt hus hA_bdd_hi
              by_contra hge
              push Not at hge
              exact hnot ⟨⟨hs₂_mem.1.1.trans hus.le, hu1⟩, hge⟩
            have hs₂_eq : bdist U (γ s₂) = r₀ := by
              refine le_antisymm ?_ hs₂_mem.2
              by_contra hgt
              push Not at hgt
              have hcont_b : ContinuousAt (fun u : ℝ => bdist U (γ u)) s₂ :=
                ((continuous_bdist U).comp hK_γ.continuous).continuousAt
              obtain ⟨η_s, hη_s, hsub_s⟩ :=
                Metric.mem_nhds_iff.mp (hcont_b.eventually (Ioi_mem_nhds hgt))
              let u : ℝ := min ((s₂ + 1) / 2) (s₂ + η_s / 2)
              have hu_gt : s₂ < u := lt_min (by linarith [hs₂_lt1]) (by linarith [hη_s])
              have hu_le1 : u ≤ 1 := (min_le_left _ _).trans (by linarith [hs₂_lt1])
              have hu_ball : u ∈ Metric.ball s₂ η_s := by
                rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hu_gt)]
                have hu_le : u ≤ s₂ + η_s / 2 := min_le_right _ _
                linarith [hu_le, hη_s]
              exact (h_after u hu_gt hu_le1).not_gt (hsub_s hu_ball)
            have hsub₂_col : ∀ s ∈ Icc (0 : ℝ) 1, bdist U (subCurve γ s₂ 1 s) ≤ r₀ := by
              intro s _
              have hu := subCurve_mem_Icc hs₂_mem.1.2 s
              dsimp [subCurve]
              rcases eq_or_lt_of_le hu.1 with heq | hgt
              · rw [← heq, hs₂_eq]
              · exact (h_after _ hgt hu.2).le
            have hsub₂_adm : IsAdmissibleCurve U (γ s₂) y (subCurve γ s₂ 1) := by
              have h := isAdmissibleCurve_subCurve hγ_adm hs₂_mem.1.1 hs₂_mem.1.2 le_rfl
              rwa [hγ1] at h
            have hγs₂_U : γ s₂ ∈ U := hγ_mem s₂ hs₂_mem.1
            rw [hfy]
            calc d_W none (armPt y)
                ≤ d_W none (armPt (γ s₂)) + d_W (armPt (γ s₂)) (armPt y) :=
                  hm_W.triangle hnone_W (harmPt_mem hγs₂_U hs₂_eq.le) (harmPt_mem hyU hyb.le)
              _ ≤ D_base + c⁻¹ * (gaugeLength F (subCurve γ s₂ 1)).toReal :=
                  add_le_add (harmPt_r₀_bd hγs₂_U hs₂_eq).1
                    (harmPt_curve_le hsub₂_adm hsub₂_col hsub₂_fin)
              _ = c⁻¹ * (gaugeLength F (subCurve γ s₂ 1)).toReal + D_base := add_comm _ _
          · have hfy : f y = none := hf_neg (not_lt_of_ge hyb)
            rw [hfy, hm_W.self hnone_W]
            exact add_nonneg (mul_nonneg (inv_nonneg.mpr hc.le) ENNReal.toReal_nonneg) hD_base_nn
        have hsum_len : gaugeLength F (subCurve γ 0 s₁) + gaugeLength F (subCurve γ s₂ 1) ≤
            gaugeLength F γ := by
          have h12 := gaugeLength_subCurve_add hF0 hF_pos_hom hγ_mem
            le_rfl hs₁_mem.1.1 hs₁₂ hs₂_mem.1.2
          have h23 := gaugeLength_subCurve_add hF0 hF_pos_hom hγ_mem
            le_rfl hs₂_mem.1.1 hs₂_mem.1.2 le_rfl
          have h01 := gaugeLength_subCurve_eq hF0 hF_pos_hom hγ_mem le_rfl zero_le_one le_rfl
          calc gaugeLength F (subCurve γ 0 s₁) + gaugeLength F (subCurve γ s₂ 1)
              ≤ (gaugeLength F (subCurve γ 0 s₁) + gaugeLength F (subCurve γ s₁ s₂)) +
                  gaugeLength F (subCurve γ s₂ 1) :=
                add_le_add le_self_add le_rfl
            _ = gaugeLength F γ := by rw [h12, h23, h01]; rfl
        have hsum_toReal :
            (gaugeLength F (subCurve γ 0 s₁)).toReal + (gaugeLength F (subCurve γ s₂ 1)).toReal ≤
              (gaugeLength F γ).toReal := by
          rw [← ENNReal.toReal_add hsub₁_fin hsub₂_fin]
          exact ENNReal.toReal_mono hγ_fin hsum_len
        have hmul_sum :
            c⁻¹ * ((gaugeLength F (subCurve γ 0 s₁)).toReal +
              (gaugeLength F (subCurve γ s₂ 1)).toReal) ≤
                c⁻¹ * (gaugeLength F γ).toReal :=
          mul_le_mul_of_nonneg_left hsum_toReal (inv_nonneg.mpr hc.le)
        calc d_W (f x) (f y)
            ≤ d_W (f x) none + d_W none (f y) := hm_W.triangle (hf_maps hxU) hnone_W (hf_maps hyU)
          _ ≤ (c⁻¹ * (gaugeLength F (subCurve γ 0 s₁)).toReal + D_base) +
                (c⁻¹ * (gaugeLength F (subCurve γ s₂ 1)).toReal + D_base) :=
              add_le_add hfx_none hfy_none
          _ ≤ c⁻¹ * (gaugeLength F γ).toReal + 2 * D_base := by linarith [hmul_sum]
    have hc_mul : c⁻¹ * (gaugeLength F γ).toReal ≤ c⁻¹ * integratedDist U F x y + δ := by
      calc c⁻¹ * (gaugeLength F γ).toReal
          ≤ c⁻¹ * (integratedDist U F x y + ε) :=
            mul_le_mul_of_nonneg_left hγ_toReal_le (inv_nonneg.mpr hc.le)
        _ = c⁻¹ * integratedDist U F x y + δ := by
            dsimp [ε]; rw [mul_add, inv_mul_cancel_left₀ hc.ne']
    linarith [h_curve_bd, hc_mul]
  -- Step 6: Compact interior core and lower bound
  let K_core : Set (Cn n) := {z ∈ closure U | r₀ ≤ bdist U z}
  have hK_core_sub : K_core ⊆ U := by
    rintro z ⟨hz_cl, hzb⟩
    have hz_not_fr : z ∉ frontier U := fun hzfr => by
      rw [bdist_eq_zero_of_mem_frontier hzfr] at hzb
      linarith [hr₀]
    rw [closure_eq_interior_union_frontier, hD.isOpen.interior_eq] at hz_cl
    exact hz_cl.resolve_right hz_not_fr
  have hK_core_cl : IsClosed K_core :=
    isClosed_closure.inter (isClosed_le continuous_const (continuous_bdist U))
  have hK_core_comp : IsCompact K_core :=
    (isCompact_closedBall (0 : Cn n) R_ball).of_isClosed_subset hK_core_cl
      (inter_subset_left.trans (closure_minimal hR_ball Metric.isClosed_closedBall))
  have hcollar0_core : ∀ {p : Cn n}, p ∈ frontier U → normalCollarMap U r₀ p 0 ∈ K_core := by
    intro p hp
    have hmemU := normalCollarMap_mem hD.isOpen hray hp hr₀ hr_tub (t := 0) le_rfl
    have hb0 := bdist_normalCollarMap hray hp hr₀.le hr_tub (t := 0) le_rfl
    rw [neg_zero, Real.exp_zero, mul_one] at hb0
    exact ⟨subset_closure hmemU, hb0.symm.le⟩
  let z_base : Cn n := normalCollarMap U r₀ (rep i₀) 0
  have hz_base_core : z_base ∈ K_core := hcollar0_core (hrep_fr i₀)
  have hz_base_U : z_base ∈ U := hK_core_sub hz_base_core
  have hcont_zbase : ContinuousOn (fun z => integratedDist U F z_base z) K_core :=
    (continuousOn_dist_from hm htop hz_base_U).mono hK_core_sub
  obtain ⟨z_max, _, hz_max_bd⟩ :=
    hK_core_comp.exists_isMaxOn ⟨z_base, hz_base_core⟩ hcont_zbase
  let R_core : ℝ := integratedDist U F z_base z_max
  have hR_core_nn : 0 ≤ R_core := integratedDist_nonneg U F z_base z_max
  have hcore_bd : ∀ {z : Cn n}, z ∈ K_core → integratedDist U F z z_base ≤ R_core := by
    intro z hz
    rw [hm.symm (hK_core_sub hz) hz_base_U]
    exact hz_max_bd hz
  have hdist_to_base : ∀ {x : Cn n}, x ∈ U →
      integratedDist U F x z_base ≤ C * d_W (f x) none + R_core := by
    intro x hxU
    rcases lt_or_ge (bdist U x) r₀ with hxb | hxb
    · obtain ⟨hx_fr, hx_nn, hx_inv⟩ := collar_backward_inverse hn hb hD hr₀ hr_tub hret hxU hxb.le
      let i := compOf (collarProj U x)
      have hfx : f x = armPt x := hf_pos hxU hxb
      have hd_fx_none : d_W (f x) none =
          d_arm i (collarProj U x, collarDepth U r₀ x) (b i) := by
        have hnone_eq : (none : WedgePt Idx (Cn n × ℝ)) = wedgeArm b i (b i) := by simp [wedgeArm]
        rw [hfx, hnone_eq]
        exact wedgeDist_arm_same hb_mem hm_i i _ _
      let z_i : Cn n := normalCollarMap U r₀ (rep i) 0
      have hz_i_core : z_i ∈ K_core := hcollar0_core (hrep_fr i)
      have hz_i_U : z_i ∈ U := hK_core_sub hz_i_core
      have hpt₁ : (collarProj U x, collarDepth U r₀ x) ∈
          connectedComponentIn (frontier U) (rep i) ×ˢ Ici (0 : ℝ) := by
        rw [hrep_eq i, hcompOf_val hx_fr]
        exact ⟨mem_connectedComponentIn hx_fr, hx_nn⟩
      have hpt₂ : (rep i, (0 : ℝ)) ∈
          connectedComponentIn (frontier U) (rep i) ×ˢ Ici (0 : ℝ) :=
        ⟨mem_connectedComponentIn (hrep_fr i), mem_Ici.mpr le_rfl⟩
      have hm_rep : IsMetricOn
          (integratedDist (connectedComponentIn (frontier U) (rep i) ×ˢ Ici (0 : ℝ))
            (collarGauge H))
          (connectedComponentIn (frontier U) (rep i) ×ˢ Ici (0 : ℝ)) :=
        (hgh (rep i) (hrep_fr i)).1.1
      have hfw := forward_collar_dist_le hb hD hr₀ hr_tub hcd hunit hray
        hhom hpos hc hC hsplit (hrep_fr i) hm_rep hpt₁ hpt₂
      dsimp only at hfw
      rw [hx_inv, hrep_eq i] at hfw
      calc integratedDist U F x z_base
          ≤ integratedDist U F x z_i + integratedDist U F z_i z_base :=
            hm.triangle hxU hz_i_U hz_base_U
        _ ≤ C * d_W (f x) none + R_core := by
            rw [hd_fx_none]
            exact add_le_add hfw (hcore_bd hz_i_core)
    · have hfx : f x = none := hf_neg (not_lt_of_ge hxb)
      rw [hfx, hm_W.self hnone_W, mul_zero, zero_add]
      exact hcore_bd ⟨subset_closure hxU, hxb⟩
  have hqi_lower : ∀ x ∈ U, ∀ y ∈ U,
      integratedDist U F x y ≤ C * d_W (f x) (f y) + 2 * R_core := by
    intro x hxU y hyU
    by_cases hsame : bdist U x < r₀ ∧ bdist U y < r₀ ∧
        compOf (collarProj U x) = compOf (collarProj U y)
    · rcases hsame with ⟨hxb, hyb, hcomp_eq⟩
      obtain ⟨hx_fr, hx_nn, hx_inv⟩ := collar_backward_inverse hn hb hD hr₀ hr_tub hret hxU hxb.le
      obtain ⟨hy_fr, hy_nn, hy_inv⟩ := collar_backward_inverse hn hb hD hr₀ hr_tub hret hyU hyb.le
      let i := compOf (collarProj U x)
      have hfx : f x = armPt x := hf_pos hxU hxb
      have hfy : f y = armPt y := hf_pos hyU hyb
      have hd_fxy : d_W (f x) (f y) =
          d_arm i (collarProj U x, collarDepth U r₀ x)
            (collarProj U y, collarDepth U r₀ y) := by
        rw [hfx, hfy]
        dsimp [armPt, d_W]
        rw [← hcomp_eq, wedgeDist_arm_same hb_mem hm_i i]
      have hpt₁ : (collarProj U x, collarDepth U r₀ x) ∈
          connectedComponentIn (frontier U) (rep i) ×ˢ Ici (0 : ℝ) := by
        rw [hrep_eq i, hcompOf_val hx_fr]
        exact ⟨mem_connectedComponentIn hx_fr, hx_nn⟩
      have hpt₂ : (collarProj U y, collarDepth U r₀ y) ∈
          connectedComponentIn (frontier U) (rep i) ×ˢ Ici (0 : ℝ) := by
        rw [hrep_eq i]
        change (collarProj U y, collarDepth U r₀ y) ∈ (compOf (collarProj U x)).1 ×ˢ Ici (0 : ℝ)
        rw [hcomp_eq, hcompOf_val hy_fr]
        exact ⟨mem_connectedComponentIn hy_fr, hy_nn⟩
      have hm_rep : IsMetricOn
          (integratedDist (connectedComponentIn (frontier U) (rep i) ×ˢ Ici (0 : ℝ))
            (collarGauge H))
          (connectedComponentIn (frontier U) (rep i) ×ˢ Ici (0 : ℝ)) :=
        (hgh (rep i) (hrep_fr i)).1.1
      have hfw := forward_collar_dist_le hb hD hr₀ hr_tub hcd hunit hray
        hhom hpos hc hC hsplit (hrep_fr i) hm_rep hpt₁ hpt₂
      dsimp only at hfw
      rw [hx_inv, hy_inv, hrep_eq i] at hfw
      rw [hd_fxy]
      linarith [hfw, hR_core_nn]
    · have hd_sum : d_W (f x) none + d_W none (f y) = d_W (f x) (f y) := by
        by_cases hxb : bdist U x < r₀
        · by_cases hyb : bdist U y < r₀
          · have hcomp_ne : compOf (collarProj U x) ≠ compOf (collarProj U y) :=
              fun heq => hsame ⟨hxb, hyb, heq⟩
            have hfx : f x = armPt x := hf_pos hxU hxb
            have hfy : f y = armPt y := hf_pos hyU hyb
            let i := compOf (collarProj U x)
            let j := compOf (collarProj U y)
            have hnone_i : (none : WedgePt Idx (Cn n × ℝ)) = wedgeArm b i (b i) := by
              simp [wedgeArm]
            have hnone_j : (none : WedgePt Idx (Cn n × ℝ)) = wedgeArm b j (b j) := by
              simp [wedgeArm]
            rw [hfx, hfy]
            calc d_W (armPt x) none + d_W none (armPt y)
                = wedgeDist d_arm b (armPt x) (wedgeArm b i (b i)) +
                    wedgeDist d_arm b (wedgeArm b j (b j)) (armPt y) := by
                  rw [← hnone_i, ← hnone_j]
              _ = d_arm i (collarProj U x, collarDepth U r₀ x) (b i) +
                    d_arm j (b j) (collarProj U y, collarDepth U r₀ y) := by
                  dsimp [armPt]
                  rw [wedgeDist_arm_same hb_mem hm_i i, wedgeDist_arm_same hb_mem hm_i j]
              _ = d_W (armPt x) (armPt y) := by
                  dsimp [armPt, d_W]
                  exact (wedgeDist_arm_diff hb_mem hm_i hcomp_ne _ _).symm
          · have hfy : f y = none := hf_neg hyb
            rw [hfy, hm_W.self hnone_W, add_zero]
        · have hfx : f x = none := hf_neg hxb
          rw [hfx, hm_W.self hnone_W, zero_add]
      calc integratedDist U F x y
          ≤ integratedDist U F x z_base + integratedDist U F z_base y :=
            hm.triangle hxU hz_base_U hyU
        _ = integratedDist U F x z_base + integratedDist U F y z_base := by
            rw [hm.symm hz_base_U hyU]
        _ ≤ (C * d_W (f x) none + R_core) + (C * d_W (f y) none + R_core) :=
            add_le_add (hdist_to_base hxU) (hdist_to_base hyU)
        _ = C * (d_W (f x) none + d_W none (f y)) + 2 * R_core := by
            rw [hm_W.symm (hf_maps hyU) hnone_W]; ring
        _ = C * d_W (f x) (f y) + 2 * R_core := by rw [hd_sum]
  -- Step 7: Pull back Gromov hyperbolicity along the quasi-isometric embedding f
  let L_qi : ℝ := max 1 (max c⁻¹ C)
  have hL_qi : 1 ≤ L_qi := le_max_left _ _
  have hL_pos : 0 < L_qi := zero_lt_one.trans_le hL_qi
  have hc_inv_le_L : c⁻¹ ≤ L_qi := (le_max_left _ _).trans (le_max_right _ _)
  have hC_le_L : C ≤ L_qi := (le_max_right _ _).trans (le_max_right _ _)
  let C_qi : ℝ := max (2 * D_base) (L_qi⁻¹ * (2 * R_core))
  have hC_qi : 0 ≤ C_qi := (mul_nonneg zero_le_two hD_base_nn).trans (le_max_left _ _)
  have hqi : ∀ x ∈ U, ∀ y ∈ U,
      L_qi⁻¹ * integratedDist U F x y - C_qi ≤ d_W (f x) (f y) ∧
        d_W (f x) (f y) ≤ L_qi * integratedDist U F x y + C_qi := by
    intro x hxU y hyU
    refine ⟨?_, ?_⟩
    · have hd_W_nn : 0 ≤ d_W (f x) (f y) := hm_W.nonneg (hf_maps hxU) (hf_maps hyU)
      have h1 : integratedDist U F x y ≤ L_qi * d_W (f x) (f y) + 2 * R_core :=
        (hqi_lower x hxU y hyU).trans
          (add_le_add (mul_le_mul_of_nonneg_right hC_le_L hd_W_nn) le_rfl)
      have h2 : L_qi⁻¹ * integratedDist U F x y ≤
          d_W (f x) (f y) + L_qi⁻¹ * (2 * R_core) := by
        have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hL_pos.le)
        rwa [mul_add, inv_mul_cancel_left₀ hL_pos.ne'] at hmul
      have h3 : L_qi⁻¹ * (2 * R_core) ≤ C_qi := le_max_right _ _
      linarith [h2, h3]
    · have h1 := hqi_upper x hxU y hyU
      have h2 : c⁻¹ * integratedDist U F x y ≤ L_qi * integratedDist U F x y :=
        mul_le_mul_of_nonneg_right hc_inv_le_L (integratedDist_nonneg U F x y)
      have h3 : 2 * D_base ≤ C_qi := le_max_left _ _
      linarith [h1, h2, h3]
  have hquad := Cited.wangZimmer_quadrilaterals W d_W hGW L_qi C_qi hL_qi hC_qi
  exact Standard.gromov_of_quasiIsometricEmbedding U (integratedDist U F) W d_W f hf_maps
    L_qi C_qi hL_qi hC_qi hqi hgeo_U hGW hquad

end Helpers

/-- Properness of `(U, integratedDist U F)` in `[lem:compact-interior]` (**Lemma 3.3**). -/
lemma lem_3_3_proper {n : ℕ} (hn : 1 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hC2 : HasCkBoundary 2 U) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀_tub : ∃ r_tub : ℝ, r₀ < r_tub ∧
      ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub) ∧
      (∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1) ∧
      (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
        signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
      (∀ x ∈ tubularNbhd U r_tub,
        x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
          outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
            realGrad (signedDist U) x))
    (F : Cn n → Cn n → ℝ)
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v)
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    (c C : ℝ) (hc : 0 < c) (hC : c ≤ C)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
      F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
        C * (|a| + H t p v))
    (hprop : ∀ p ∈ frontier U,
      IsProperFor
        (integratedDist (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
        (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ))) :
    IsProperFor (integratedDist U F) U := by
  have _ := hC2
  have _ := hcont
  have _ := hC
  have _ := hprop
  exact domain_proper hn hb hD hr₀ hr₀_tub hF_hom hF_loc hhom hpos hc hsplit

/-- Geodesicity of `(U, integratedDist U F)` in `[lem:compact-interior]` (**Lemma 3.3**). -/
lemma lem_3_3_geodesic {n : ℕ} (hn : 1 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hC2 : HasCkBoundary 2 U) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀_tub : ∃ r_tub : ℝ, r₀ < r_tub ∧
      ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub) ∧
      (∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1) ∧
      (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
        signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
      (∀ x ∈ tubularNbhd U r_tub,
        x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
          outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
            realGrad (signedDist U) x))
    (F : Cn n → Cn n → ℝ)
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v)
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    (c C : ℝ) (hc : 0 < c) (hC : c ≤ C)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
      F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
        C * (|a| + H t p v))
    (hprop : ∀ p ∈ frontier U,
      IsProperFor
        (integratedDist (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
        (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ))) :
    IsGeodesicFor (integratedDist U F) U := by
  exact Cited.hopfRinow U (integratedDist U F)
    (domain_metric_and_topology hD hF_hom hF_loc).1
    (domain_hasApproxMidpoints hD hF_hom hF_loc)
    (lem_3_3_proper hn U hb hD hC2 r₀ hr₀ hr₀_tub F hF_hom hF_loc
      H hcont hhom hpos c C hc hC hsplit hprop)

/-- Gromov hyperbolicity of `(U, integratedDist U F)` in `[lem:compact-interior]`
(**Lemma 3.3**), assembling the collars over the connected components of `frontier U` into a
metric wedge quasi-isometric to `(U, integratedDist U F)`. -/
lemma lem_3_3_gromov {n : ℕ} (hn : 1 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hC2 : HasCkBoundary 2 U) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀_tub : ∃ r_tub : ℝ, r₀ < r_tub ∧
      ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub) ∧
      (∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1) ∧
      (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
        signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
      (∀ x ∈ tubularNbhd U r_tub,
        x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
          outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
            realGrad (signedDist U) x))
    (F : Cn n → Cn n → ℝ)
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v)
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    (c C : ℝ) (hc : 0 < c) (hC : c ≤ C)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
      F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
        C * (|a| + H t p v))
    (hprop : ∀ p ∈ frontier U,
      IsProperFor
        (integratedDist (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
        (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)))
    (hgh : ∀ p ∈ frontier U,
      IsGromovHyperbolicFor
        (integratedDist (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
        (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ))) :
    IsGromovHyperbolicFor (integratedDist U F) U := by
  have _ := hC2
  have _ := hcont
  exact domain_gromov hn hb hD hr₀ hr₀_tub hF_hom hF_loc hhom hpos hc hC hsplit hprop hgh

/-- [lem:compact-interior] **Lemma 3.3** (Compact interior). Let `U ⊂ ℂⁿ` (`n ≥ 1`) be a bounded
domain with `C²` boundary (`HasCkBoundary 2 U`), let `r₀ > 0` be chosen below a `C²`
tubular-neighborhood radius `r_tub` of `∂U` (`hr₀_tub`, paper `(2.1)`), and let
`d_F = integratedDist U F` be obtained by integrating a real-homogeneous gauge `F` on `U` locally
uniformly comparable to the Euclidean norm. Suppose that on tangent vectors `v ∈ T_p ∂U`
(`(⟪outwardUnitNormal U p, v⟫_ℂ).re = 0`), the pullback of `F` by `normalCollarMap U r₀`
is uniformly comparable to `|a| + H_t(p; v)` for a continuous, positive,
real-homogeneous transverse gauge `H` on `T ∂U`. If for each connected component
`M_p = connectedComponentIn (frontier U) p` (`p ∈ frontier U`), the collar space
`(M_p × [0, ∞), integratedDist (M_p × [0, ∞)) (collarGauge H))` is proper and Gromov hyperbolic,
then `(U, integratedDist U F)` is proper, geodesic, and Gromov hyperbolic. -/
theorem lem_3_3 {n : ℕ} (hn : 1 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hC2 : HasCkBoundary 2 U) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀_tub : ∃ r_tub : ℝ, r₀ < r_tub ∧
      ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub) ∧
      (∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1) ∧
      (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
        signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
      (∀ x ∈ tubularNbhd U r_tub,
        x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
          outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
            realGrad (signedDist U) x))
    (F : Cn n → Cn n → ℝ)
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v)
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    (c C : ℝ) (hc : 0 < c) (hC : c ≤ C)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
      F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
        C * (|a| + H t p v))
    (hprop : ∀ p ∈ frontier U,
      IsProperFor
        (integratedDist (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
        (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)))
    (hgh : ∀ p ∈ frontier U,
      IsGromovHyperbolicFor
        (integratedDist (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
        (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ))) :
    IsProperFor (integratedDist U F) U ∧
    IsGeodesicFor (integratedDist U F) U ∧
    IsGromovHyperbolicFor (integratedDist U F) U := by
  exact ⟨lem_3_3_proper hn U hb hD hC2 r₀ hr₀ hr₀_tub F hF_hom hF_loc
      H hcont hhom hpos c C hc hC hsplit hprop,
    lem_3_3_geodesic hn U hb hD hC2 r₀ hr₀ hr₀_tub F hF_hom hF_loc
      H hcont hhom hpos c C hc hC hsplit hprop,
    lem_3_3_gromov hn U hb hD hC2 r₀ hr₀ hr₀_tub F hF_hom hF_loc
      H hcont hhom hpos c C hc hC hsplit hprop hgh⟩

end CConvexGromov.Paper
