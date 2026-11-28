import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Paper.S03.Lem_3_1
import CConvexGromov.Paper.S03.Lem_3_4
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Stieltjes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 3: Theorem 3.5 (A Hardy collar detects full curve type)

Formalizes `[thm:curve-type]` from Section 3.2 of A. D. Sarkar,
*ℂ-convexity, Gromov hyperbolicity, finite type, and subelliptic estimates*.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

section Helpers

open Filter MeasureTheory.Measure
open scoped NNReal Topology

/-! ### Subsection A: 1D Lipschitz Rademacher, FTC, and subcurves -/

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

private lemma lipschitz_cnn_ae_differentiableAt {n : ℕ} {σ : ℝ → Cn n} {C : ℝ≥0}
    (hσ : LipschitzWith C σ) : ∀ᵐ x : ℝ, DifferentiableAt ℝ σ x := by
  let proj : Fin n → Cn n →L[ℂ] ℂ := fun i => EuclideanSpace.proj i
  have hre_ae : ∀ i : Fin n, ∀ᵐ x : ℝ, DifferentiableAt ℝ (fun y => ((proj i) (σ y)).re) x :=
    fun i => lipschitz_ae_differentiableAt
      (Complex.reCLM.lipschitzWith.comp (((proj i).restrictScalars ℝ).lipschitzWith.comp hσ))
  have him_ae : ∀ i : Fin n, ∀ᵐ x : ℝ, DifferentiableAt ℝ (fun y => ((proj i) (σ y)).im) x :=
    fun i => lipschitz_ae_differentiableAt
      (Complex.imCLM.lipschitzWith.comp (((proj i).restrictScalars ℝ).lipschitzWith.comp hσ))
  filter_upwards [ae_all_iff.mpr hre_ae, ae_all_iff.mpr him_ae] with x hre him
  have hcoord : ∀ i : Fin n,
      DifferentiableAt ℝ (fun y => ((σ y).ofLp i) • EuclideanSpace.single i (1 : ℂ)) x := by
    intro i
    have hc : DifferentiableAt ℝ (fun y => (σ y).ofLp i) x := by
      have heq : (fun y => (σ y).ofLp i) =
          fun y => ((((proj i) (σ y)).re : ℂ) + (((proj i) (σ y)).im : ℂ) * Complex.I) := by
        ext y
        exact (Complex.re_add_im ((σ y).ofLp i)).symm
      rw [heq]
      exact (Complex.ofRealCLM.differentiableAt.comp x (hre i)).add
        ((Complex.ofRealCLM.differentiableAt.comp x (him i)).mul_const Complex.I)
    exact hc.smul_const (EuclideanSpace.single i (1 : ℂ))
  have hσ_eq : σ = fun y => ∑ i : Fin n, ((σ y).ofLp i) • EuclideanSpace.single i (1 : ℂ) := by
    ext y j
    simp [Pi.single_apply]
  rw [hσ_eq]
  exact DifferentiableAt.fun_sum fun i _ => hcoord i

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
    filter_upwards [lipschitz_cnn_ae_differentiableAt hσ] with t hdt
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

/-! ### Subsection B: Domain reachability and near-minimal curves -/

private lemma gauge_basic_props {n : ℕ} {U : Set (Cn n)} {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v) :
    (∀ z ∈ U, F z 0 ≤ 0) ∧
    (∀ z ∈ U, ∀ (r : ℝ), 0 ≤ r → ∀ v : Cn n, F z (r • v) = r * F z v) ∧
    (∀ z ∈ U, ∀ v : Cn n, F z ((2 : ℝ) • v) ≤ 2 * F z v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz
    have h := hF_hom z hz 0 0
    simp at h
    exact h.le
  · intro z hz r hr v
    rw [← Complex.coe_smul, hF_hom z hz r v, abs_of_nonneg hr]
  · intro z hz v
    rw [← Complex.coe_smul, hF_hom z hz 2 v]
    norm_num

private lemma gauge_nonneg {n : ℕ} {U : Set (Cn n)} {F : Cn n → Cn n → ℝ}
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖)
    {z : Cn n} (hz : z ∈ U) (v : Cn n) :
    0 ≤ F z v := by
  obtain ⟨δ, hδ, c₀, _, hc₀, _, hbd⟩ := hF_loc z hz
  exact (mul_nonneg hc₀.le (norm_nonneg v)).trans (hbd z hz (by simpa using hδ) v).1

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
  obtain ⟨hF0, _, hF2⟩ := gauge_basic_props hF_hom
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

private lemma exists_admissibleCurve_lt_of_integratedDist_le {n : ℕ} {U : Set (Cn n)}
    (hD : IsDomain U) {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v)
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖)
    {x y : Cn n} (hx : x ∈ U) (hy : y ∈ U) {Kstar : ℝ} (hKstar : 0 < Kstar)
    (hd : integratedDist U F x y ≤ Kstar) :
    ∃ σ : ℝ → Cn n, IsAdmissibleCurve U x y σ ∧
      gaugeLength F σ < ENNReal.ofReal (Kstar + 1) := by
  obtain ⟨σ₀, hσ₀, hfin₀⟩ := domain_reachable_finite_length hD hF_hom hF_loc x hx y hy
  have hed_ne_top : integratedEdist U F x y ≠ ⊤ :=
    ne_top_of_le_ne_top hfin₀ (integratedEdist_le_gaugeLength hσ₀)
  have hed_lt : integratedEdist U F x y < ENNReal.ofReal (Kstar + 1) := by
    rw [← ENNReal.ofReal_toReal hed_ne_top, ← integratedDist_eq_toReal]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨σ, hσ_lt⟩ := iInf_lt_iff.mp hed_lt
  obtain ⟨hσ, hlen_lt⟩ := iInf_lt_iff.mp hσ_lt
  exact ⟨σ, hσ, hlen_lt⟩

/-! ### Subsection C: Normal collar coordinates, chain rule, and curve depth bounds -/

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

private lemma exists_dpsi_norm_le_F {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Cn n)} (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hC2 : HasCkBoundary 2 U) {r₀ r_tub : ℝ} (hr₀ : 0 < r₀) (hr_tub : r₀ < r_tub)
    (hcd : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub))
    (hunit : ∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1)
    {F : Cn n → Cn n → ℝ} {H : ℝ → Cn n → Cn n → ℝ}
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    {A c : ℝ} (hA : 0 < A) (hc : 0 < c)
    (hhardy : ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1)) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      ‖fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
        (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1‖ ≤
      C₁ * Real.exp (-(min 1 (1 / A)) * t) *
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) := by
  obtain ⟨b, _, hb_pos, _, hgrowth⟩ :=
    lem_3_4_hardy_growth hn U hb hD hC2 H hcont hhom hpos A hA hhardy
  obtain ⟨_, hH_nn⟩ := H_zero_and_nonneg hhom hpos
  have hr_tub_pos : 0 < r_tub := hr₀.trans hr_tub
  have hfr_comp : IsCompact (frontier U) := isCompact_frontier_of_isBounded hb
  have hnu_cd : ContDiffOn ℝ 1 (outwardUnitNormal U) (tubularNbhd U r_tub) :=
    contDiffOn_outwardUnitNormal le_rfl hcd
  have hfd_cont : ContinuousOn (fun p => ‖fderiv ℝ (outwardUnitNormal U) p‖) (frontier U) :=
    ((hnu_cd.continuousOn_fderiv_of_isOpen (isOpen_tubularNbhd U r_tub) le_rfl).mono
      (frontier_subset_tubularNbhd hr_tub_pos)).norm
  obtain ⟨M_ν₀, hM_ν₀⟩ := hfr_comp.exists_bound_of_continuousOn hfd_cont
  let M_ν : ℝ := max 0 M_ν₀
  have hM_ν_nn : 0 ≤ M_ν := le_max_left _ _
  have hM_ν_bd : ∀ p ∈ frontier U, ‖fderiv ℝ (outwardUnitNormal U) p‖ ≤ M_ν := by
    intro p hp
    have h1 := hM_ν₀ p hp
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_right _ _)
  let C₀ : ℝ := max ((1 + r₀ * M_ν) / b) r₀
  have hC₀_pos : 0 < C₀ := hr₀.trans_le (le_max_right _ _)
  refine ⟨C₀ / c, div_pos hC₀_pos hc, fun p hp t ht v htan a => ?_⟩
  set ε : ℝ := min 1 (1 / A)
  have hε1 : ε ≤ 1 := min_le_left _ _
  have hεA : ε ≤ 1 / A := min_le_right _ _
  have hd_nu : DifferentiableAt ℝ (outwardUnitNormal U) p :=
    differentiableAt_outwardUnitNormal le_rfl hr_tub_pos hcd hp
  let L_nu : Cn n →L[ℝ] Cn n := fderiv ℝ (outwardUnitNormal U) p
  set r := r₀ * Real.exp (-t)
  have hr_pos : 0 < r := mul_pos hr₀ (Real.exp_pos _)
  have hr_le : r ≤ r₀ :=
    mul_le_of_le_one_right hr₀.le (Real.exp_le_one_iff.mpr (by linarith))
  have hfd_q : fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v = v - r • L_nu v := by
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
  set W := fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
      (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1
  have hnu_unit : ‖outwardUnitNormal U p‖ = 1 :=
    hunit p (frontier_subset_tubularNbhd hr_tub_pos hp)
  have hW_eucl : ‖W‖ ≤ (1 + r₀ * M_ν) * ‖v‖ + r₀ * Real.exp (-t) * |a| := by
    have hL_le : ‖L_nu v‖ ≤ M_ν * ‖v‖ :=
      (L_nu.le_opNorm v).trans (mul_le_mul_of_nonneg_right (hM_ν_bd p hp) (norm_nonneg v))
    have hq_norm : ‖v - r • L_nu v‖ ≤ (1 + r₀ * M_ν) * ‖v‖ := by
      calc ‖v - r • L_nu v‖
          ≤ ‖v‖ + ‖r • L_nu v‖ := norm_sub_le _ _
        _ = ‖v‖ + r * ‖L_nu v‖ := by rw [norm_smul, Real.norm_of_nonneg hr_pos.le]
        _ ≤ ‖v‖ + r₀ * (M_ν * ‖v‖) := add_le_add le_rfl (mul_le_mul hr_le hL_le (norm_nonneg _) hr₀.le)
        _ = (1 + r₀ * M_ν) * ‖v‖ := by ring
    have ht_norm : ‖(a : ℂ) • (r • outwardUnitNormal U p)‖ = r₀ * Real.exp (-t) * |a| := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, norm_smul,
        Real.norm_of_nonneg hr_pos.le, hnu_unit, mul_one]
      dsimp [r]; ring
    calc ‖W‖
        = ‖(v - r • L_nu v) + (a : ℂ) • (r • outwardUnitNormal U p)‖ := by
            dsimp [W]; rw [hfd_q, hfd_t]
      _ ≤ ‖v - r • L_nu v‖ + ‖(a : ℂ) • (r • outwardUnitNormal U p)‖ := norm_add_le _ _
      _ ≤ (1 + r₀ * M_ν) * ‖v‖ + r₀ * Real.exp (-t) * |a| := by linarith
  have hexp_A : Real.exp (-(t / A)) ≤ Real.exp (-ε * t) := by
    apply Real.exp_le_exp.mpr
    have h1 : ε * t ≤ (1 / A) * t := mul_le_mul_of_nonneg_right hεA ht
    rw [one_div_mul_eq_div] at h1
    linarith
  have hexp_1 : Real.exp (-t) ≤ Real.exp (-ε * t) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have hv_le : ‖v‖ ≤ b⁻¹ * Real.exp (-ε * t) * H t p v := by
    have h1 : b * Real.exp (t / A) * ‖v‖ ≤ H t p v := (hgrowth t ht p hp v htan).1
    have h2 : ‖v‖ = b⁻¹ * Real.exp (-(t / A)) * (b * Real.exp (t / A) * ‖v‖) := by
      have hexp : Real.exp (-(t / A)) * Real.exp (t / A) = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc ‖v‖ = 1 * 1 * ‖v‖ := by ring
        _ = (b⁻¹ * b) * (Real.exp (-(t / A)) * Real.exp (t / A)) * ‖v‖ := by
            rw [inv_mul_cancel₀ hb_pos.ne', hexp]
        _ = b⁻¹ * Real.exp (-(t / A)) * (b * Real.exp (t / A) * ‖v‖) := by ring
    calc ‖v‖
        = b⁻¹ * Real.exp (-(t / A)) * (b * Real.exp (t / A) * ‖v‖) := h2
      _ ≤ b⁻¹ * Real.exp (-(t / A)) * H t p v :=
          mul_le_mul_of_nonneg_left h1 (mul_nonneg (inv_nonneg.mpr hb_pos.le) (Real.exp_nonneg _))
      _ ≤ b⁻¹ * Real.exp (-ε * t) * H t p v :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hexp_A (inv_nonneg.mpr hb_pos.le))
            (hH_nn t ht p hp v htan)
  have hH_nonneg : 0 ≤ H t p v := hH_nn t ht p hp v htan
  have h1_pos : 0 ≤ 1 + r₀ * M_ν := by positivity
  have hC₀_left : (1 + r₀ * M_ν) / b ≤ C₀ := le_max_left _ _
  have hC₀_right : r₀ ≤ C₀ := le_max_right _ _
  have hW_gauge : ‖W‖ ≤ C₀ * Real.exp (-ε * t) * (|a| + H t p v) := by
    have hterm1 : (1 + r₀ * M_ν) * ‖v‖ ≤ C₀ * Real.exp (-ε * t) * H t p v := by
      calc (1 + r₀ * M_ν) * ‖v‖
          ≤ (1 + r₀ * M_ν) * (b⁻¹ * Real.exp (-ε * t) * H t p v) :=
            mul_le_mul_of_nonneg_left hv_le h1_pos
        _ = ((1 + r₀ * M_ν) / b) * Real.exp (-ε * t) * H t p v := by
            rw [div_eq_mul_inv]; ring
        _ ≤ C₀ * Real.exp (-ε * t) * H t p v :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right hC₀_left (Real.exp_nonneg _)) hH_nonneg
    have hterm2 : r₀ * Real.exp (-t) * |a| ≤ C₀ * Real.exp (-ε * t) * |a| := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg a)
      exact mul_le_mul hC₀_right hexp_1 (Real.exp_nonneg _) hC₀_pos.le
    calc ‖W‖ ≤ (1 + r₀ * M_ν) * ‖v‖ + r₀ * Real.exp (-t) * |a| := hW_eucl
      _ ≤ C₀ * Real.exp (-ε * t) * H t p v + C₀ * Real.exp (-ε * t) * |a| :=
          add_le_add hterm1 hterm2
      _ = C₀ * Real.exp (-ε * t) * (|a| + H t p v) := by ring
  have hsp : c * (|a| + H t p v) ≤ F (normalCollarMap U r₀ p t) W :=
    hsplit p hp t ht v htan a
  calc ‖W‖
      ≤ C₀ * Real.exp (-ε * t) * (|a| + H t p v) := hW_gauge
    _ = (C₀ / c) * Real.exp (-ε * t) * (c * (|a| + H t p v)) := by
          field_simp [hc.ne']
    _ ≤ (C₀ / c) * Real.exp (-ε * t) * F (normalCollarMap U r₀ p t) W :=
          mul_le_mul_of_nonneg_left hsp
            (mul_nonneg (div_pos hC₀_pos hc).le (Real.exp_nonneg _))

private lemma collar_curve_depth_and_ae_deriv {n : ℕ} (hn : 1 ≤ n)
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
    {c C₁ ε : ℝ} (hc : 0 < c)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1))
    (hdpsi : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      ‖fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
        (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1‖ ≤
      C₁ * Real.exp (-ε * t) *
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1))
    {x y : Cn n} {γ : ℝ → Cn n} (hγ : IsAdmissibleCurve U x y γ)
    (hγ_col : ∀ s ∈ Icc (0 : ℝ) 1, bdist U (γ s) ≤ r₀) :
    ENNReal.ofReal (c * |collarDepth U r₀ y - collarDepth U r₀ x|) ≤ gaugeLength F γ ∧
      ∀ᵐ s : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1),
        ‖deriv γ s‖ ≤ C₁ * Real.exp (-ε * collarDepth U r₀ (γ s)) * F (γ s) (deriv γ s) := by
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
  let δ_min : ℝ := bdist U (γ s_min)
  have hδ_pos : 0 < δ_min := bdist_pos_of_isBounded hn hD.isOpen hb (hγ_mem s_min hs_min)
  have hLip_τ := lipschitzOnWith_collarDepth U hr₀ hδ_pos
  let p_c : ℝ → Cn n := fun s => collarProj U (γ (clampUnit s))
  let t_c : ℝ → ℝ := fun s => collarDepth U r₀ (γ (clampUnit s))
  have hγ_cl_in_K : ∀ s : ℝ, γ (clampUnit s) ∈ K_col := fun s =>
    ⟨subset_closure (hγ_mem _ (clampUnit_mem_Icc s)), hγ_col _ (clampUnit_mem_Icc s)⟩
  have hγ_cl_ge_δ : ∀ s : ℝ, δ_min ≤ bdist U (γ (clampUnit s)) :=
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
  let L_τ : ℝ≥0 := ⟨1 / δ_min, div_nonneg zero_le_one hδ_pos.le⟩
  have ht_lip : LipschitzWith (L_τ * K_γ) t_c := by
    refine LipschitzWith.of_dist_le_mul fun s₁ s₂ => ?_
    have h1 := (lipschitzOnWith_iff_dist_le_mul.mp hLip_τ)
      _ (hγ_cl_ge_δ s₁) _ (hγ_cl_ge_δ s₂)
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
  have hae_diff : ∀ᵐ s : ℝ,
      DifferentiableAt ℝ p_c s ∧ DifferentiableAt ℝ t_c s := by
    filter_upwards [lipschitz_cnn_ae_differentiableAt hp_lip,
      lipschitz_ae_differentiableAt ht_lip] with s h1 h2
    exact ⟨h1, h2⟩
  have hae_both : ∀ᵐ s : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1),
      c * |deriv t_c s| ≤ F (γ s) (deriv γ s) ∧
        ‖deriv γ s‖ ≤ C₁ * Real.exp (-ε * collarDepth U r₀ (γ s)) * F (γ s) (deriv γ s) := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hae_diff] with s ⟨hd_p, hd_t⟩ hs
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
    have hcl_s : clampUnit s = s := clampUnit_eq_self ⟨hs.1.le, hs.2.le⟩
    have htc_eq : t_c s = collarDepth U r₀ (γ s) := by
      dsimp [t_c]; rw [hcl_s]
    have hγs_eq : γ s = normalCollarMap U r₀ (p_c s) (t_c s) := by
      dsimp [p_c, t_c]; rw [hcl_s]
      exact (collar_backward_inverse hn hb hD hr₀ hr_tub hret
        (hγ_mem s ⟨hs.1.le, hs.2.le⟩) (hγ_col s ⟨hs.1.le, hs.2.le⟩)).2.2.symm
    have hlo := hsplit (p_c s) (hp_mem_fr s) (t_c s) (ht_nonneg s)
      (deriv p_c s) htan (deriv t_c s)
    rw [← hd_γ_eq, ← hγs_eq] at hlo
    have hH_pos0 : 0 ≤ H (t_c s) (p_c s) (deriv p_c s) :=
      hH_nn (t_c s) (ht_nonneg s) (p_c s) (hp_mem_fr s) (deriv p_c s) htan
    have hnorm_le := hdpsi (p_c s) (hp_mem_fr s) (t_c s) (ht_nonneg s)
      (deriv p_c s) htan (deriv t_c s)
    rw [← hd_γ_eq, ← hγs_eq, htc_eq] at hnorm_le
    exact ⟨(mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH_pos0) hc.le).trans hlo,
      hnorm_le⟩
  refine ⟨?_, ?_⟩
  · have htc_diff : t_c 1 - t_c 0 = collarDepth U r₀ y - collarDepth U r₀ x := by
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
            filter_upwards [hae_both] with s hs using ENNReal.ofReal_le_ofReal hs.1
      _ = gaugeLength F γ := by
            unfold gaugeLength
            rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  · filter_upwards [hae_both] with s hs using hs.2

/-! ### Subsection D: Taylor vanishing bound and perturbed holomorphic discs -/

private lemma iteratedDeriv_comp_ray {F : ℂ → ℝ} {O : Set ℂ} (hO : IsOpen O)
    {N : ℕ} (hcd : ContDiffOn ℝ N F O) {w : ℂ} {t : ℝ} (ht : (t : ℂ) * w ∈ O)
    {k : ℕ} (hk : k ≤ N) :
    iteratedDeriv k (fun s : ℝ => F ((s : ℂ) * w)) t =
      iteratedFDeriv ℝ k F ((t : ℂ) * w) (fun _ => w) := by
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  have hcomp_eq : (fun s : ℝ => F ((s : ℂ) * w)) = F ∘ L := by
    ext s
    simp [L, Complex.real_smul]
  let V : Set ℝ := L ⁻¹' O
  have hV_open : IsOpen V := hO.preimage L.continuous
  have htV : t ∈ V := by simpa [V, L, Complex.real_smul] using ht
  rw [hcomp_eq, iteratedDeriv, ← iteratedFDerivWithin_of_isOpen k hV_open htV,
    L.iteratedFDerivWithin_comp_right hcd hO.uniqueDiffOn hV_open.uniqueDiffOn htV (mod_cast hk)]
  have hLt : L t = (t : ℂ) * w := by simp [L, Complex.real_smul]
  rw [hLt, iteratedFDerivWithin_of_isOpen k hO ht]
  simp [L, ContinuousMultilinearMap.compContinuousLinearMap_apply]

private lemma abs_le_mul_pow_of_iteratedDeriv_eq_zero :
    ∀ (m : ℕ) {g : ℝ → ℝ} {V : Set ℝ}, IsOpen V → Icc (0 : ℝ) 1 ⊆ V →
      ContDiffOn ℝ m g V → (∀ k < m, iteratedDeriv k g 0 = 0) →
      ∀ {B : ℝ}, 0 ≤ B → (∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv m g t| ≤ B) →
      ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ B * t ^ m
  | 0, g, _, _, _, _, _, _, _, hB_bd, t, ht => by
      simpa [iteratedDeriv_zero] using hB_bd t ht
  | m + 1, g, V, hV_open, hsub, hcd, hzero, B, hB_nn, hB_bd, t, ht => by
      have hcd_deriv : ContDiffOn ℝ m (deriv g) V := by
        have h1 : ContDiffOn ℝ ((m : WithTop ℕ∞) + 1) g V := by simpa using hcd
        exact h1.deriv_of_isOpen hV_open le_rfl
      have hzero_deriv : ∀ k < m, iteratedDeriv k (deriv g) 0 = 0 := by
        intro k hk
        rw [← iteratedDeriv_succ']
        exact hzero (k + 1) (Nat.add_lt_add_right hk 1)
      have hbd_deriv : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDeriv m (deriv g) s| ≤ B := by
        intro s hs
        rw [← iteratedDeriv_succ']
        exact hB_bd s hs
      have hih := abs_le_mul_pow_of_iteratedDeriv_eq_zero m hV_open hsub hcd_deriv
        hzero_deriv hB_nn hbd_deriv
      have hg0 : g 0 = 0 := by simpa [iteratedDeriv_zero] using hzero 0 (Nat.zero_lt_succ m)
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [hg0]
      · have hdiff_on : ∀ s ∈ Icc (0 : ℝ) t, HasDerivAt g (deriv g s) s := by
          intro s hs
          have hsV : s ∈ V := hsub ⟨hs.1, hs.2.trans ht.2⟩
          exact ((hcd.contDiffAt (hV_open.mem_nhds hsV)).differentiableAt
            (by simp)).hasDerivAt
        have hcont_on : ContinuousOn g (Icc (0 : ℝ) t) :=
          fun s hs => (hdiff_on s hs).continuousAt.continuousWithinAt
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (deriv g) ht_pos hcont_on
          (fun s hs => hdiff_on s ⟨hs.1.le, hs.2.le⟩)
        have hgt : g t = deriv g c * t := by
          rw [hg0, sub_zero, sub_zero] at hc_eq
          exact ((eq_div_iff ht_pos.ne').mp hc_eq).symm
        have hc_Icc : c ∈ Icc (0 : ℝ) 1 := ⟨hc_mem.1.le, hc_mem.2.le.trans ht.2⟩
        rw [hgt, abs_mul, abs_of_pos ht_pos]
        calc |deriv g c| * t
            ≤ (B * c ^ m) * t := mul_le_mul_of_nonneg_right (hih c hc_Icc) ht_pos.le
          _ ≤ (B * t ^ m) * t :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_mem.1.le hc_mem.2.le m) hB_nn)
                ht_pos.le
          _ = B * t ^ (m + 1) := by rw [pow_succ, mul_assoc]

private lemma exists_taylor_bound_of_realVanishingOrder {F : ℂ → ℝ} (hF : ContDiffAt ℝ ∞ F 0)
    {N : ℕ} (_hN : 1 ≤ N) (hvan : (N : ℕ∞) ≤ realVanishingOrder F 0) :
    ∃ (δ₁ C₂ : ℝ), 0 < δ₁ ∧ 0 ≤ C₂ ∧ ∀ w : ℂ, ‖w‖ ≤ δ₁ → |F w| ≤ C₂ * ‖w‖ ^ N := by
  have hzero : ∀ k < N, iteratedFDeriv ℝ k F 0 = 0 :=
    natCast_le_realVanishingOrder_iff.mp hvan
  have hcd_within : ContDiffWithinAt ℝ ∞ F Set.univ 0 := hF.contDiffWithinAt
  obtain ⟨O₀, hO₀_open, h0O₀, hcd₀'⟩ :=
    hcd_within.contDiffOn' (m := ((N : ℕ) : WithTop ℕ∞)) (by simp) (by simp)
  have hcd₀ : ContDiffOn ℝ N F O₀ := by simpa using hcd₀'
  obtain ⟨ε, hε, hball_O₀⟩ := Metric.isOpen_iff.mp hO₀_open 0 h0O₀
  let δ₁ : ℝ := ε / 2
  have hδ₁_pos : 0 < δ₁ := half_pos hε
  let O : Set ℂ := Metric.ball 0 ε
  have hcd : ContDiffOn ℝ N F O := hcd₀.mono hball_O₀
  have hcl_sub : Metric.closedBall (0 : ℂ) δ₁ ⊆ O :=
    Metric.closedBall_subset_ball (half_lt_self hε)
  have hcont_norm : ContinuousOn (fun z : ℂ => ‖iteratedFDeriv ℝ N F z‖)
      (Metric.closedBall 0 δ₁) := fun z hz =>
    ((hcd.contDiffAt (Metric.isOpen_ball.mem_nhds (hcl_sub hz))).continuousAt_iteratedFDeriv
      le_rfl).norm.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) δ₁).exists_bound_of_continuousOn hcont_norm
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  refine ⟨δ₁, M, hδ₁_pos, hM_nn, fun w hw => ?_⟩
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight w
  let f : ℝ → ℝ := fun s => F ((s : ℂ) * w)
  have hf_eq : f = F ∘ L := by
    ext s
    simp [f, L, Complex.real_smul]
  let V : Set ℝ := L ⁻¹' O
  have hV_open : IsOpen V := Metric.isOpen_ball.preimage L.continuous
  have hw_cl : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ Metric.closedBall (0 : ℂ) δ₁ := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg ht.1]
    calc t * ‖w‖ ≤ 1 * δ₁ := mul_le_mul ht.2 hw (norm_nonneg w) zero_le_one
      _ = δ₁ := one_mul δ₁
  have hw_O : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * w ∈ O := fun t ht => hcl_sub (hw_cl t ht)
  have hsub_V : Icc (0 : ℝ) 1 ⊆ V := fun t ht => by
    simpa [V, L, Complex.real_smul] using hw_O t ht
  have hf_cd : ContDiffOn ℝ N f V := by
    rw [hf_eq]
    exact hcd.comp L.contDiff.contDiffOn fun t ht => ht
  have hf_zero : ∀ k < N, iteratedDeriv k f 0 = 0 := by
    intro k hk_lt
    have hd0 := iteratedDeriv_comp_ray Metric.isOpen_ball hcd
      (hw_O 0 (left_mem_Icc.mpr zero_le_one)) hk_lt.le
    simp only [Complex.ofReal_zero, zero_mul, hzero k hk_lt, zero_apply] at hd0
    exact hd0
  have hrem_bd : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv N f t| ≤ M * ‖w‖ ^ N := by
    intro t ht
    rw [iteratedDeriv_comp_ray Metric.isOpen_ball hcd (hw_O t ht) le_rfl]
    have hM_t : ‖iteratedFDeriv ℝ N F ((t : ℂ) * w)‖ ≤ M := by
      have h1 := hM₀ ((t : ℂ) * w) (hw_cl t ht)
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    calc |iteratedFDeriv ℝ N F ((t : ℂ) * w) (fun _ => w)|
        = ‖iteratedFDeriv ℝ N F ((t : ℂ) * w) (fun _ => w)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ N F ((t : ℂ) * w)‖ * ∏ _ : Fin N, ‖w‖ :=
          (iteratedFDeriv ℝ N F ((t : ℂ) * w)).le_opNorm (fun _ => w)
      _ ≤ M * ‖w‖ ^ N := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_right hM_t (pow_nonneg (norm_nonneg w) N)
  have hbound := abs_le_mul_pow_of_iteratedDeriv_eq_zero N hV_open hsub_V hf_cd hf_zero
    (mul_nonneg hM_nn (pow_nonneg (norm_nonneg w) N)) hrem_bd 1 (right_mem_Icc.mpr zero_le_one)
  have hf1 : f 1 = F w := by simp [f]
  simpa [hf1] using hbound

private lemma kobayashiDist_disc_theta_le {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {θ Rstar : ℝ} (hθ_pos : 0 < θ) (hθ_half : θ ≤ 1 / 2)
    (hRstar : 0 < Rstar) (hθ_Rstar : θ ≤ Rstar / 2)
    {f : ℂ → Cn n} (hf_cd : ContDiffOn ℝ 1 (fun t : ℝ => f ((t * θ : ℝ) : ℂ)) (Icc (0 : ℝ) 1))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf_maps : MapsTo f (Metric.ball 0 1) U) :
    kobayashiDist U (f 0) (f (θ : ℂ)) ≤ Rstar := by
  let σ₀ : ℝ → Cn n := fun t => f ((t * θ : ℝ) : ℂ)
  obtain ⟨K, hK⟩ := hf_cd.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  have hθ_ball : ∀ t ∈ Icc (0 : ℝ) 1, ((t * θ : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht.1 hθ_pos.le)]
    nlinarith [ht.2, hθ_half]
  have hσ_adm : IsAdmissibleCurve U (f 0) (f (θ : ℂ)) (fun t => σ₀ (clampUnit t)) :=
    isAdmissibleCurve_comp_clampUnit hK (by simp [σ₀]) (by simp [σ₀])
      fun t ht => hf_maps (hθ_ball t ht)
  refine integratedDist_le_of_isAdmissibleCurve hσ_adm hRstar.le ?_
  rw [gaugeLength_comp_clampUnit]
  unfold gaugeLength
  have hae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      ENNReal.ofReal (kobayashiRoyden U (σ₀ t) (deriv σ₀ t)) ≤ ENNReal.ofReal Rstar := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal ?_
    let ζ : ℂ := ((t * θ : ℝ) : ℂ)
    have hζ_mem : ζ ∈ Metric.ball (0 : ℂ) 1 := hθ_ball t ht
    have hζ_norm : ‖ζ‖ = t * θ := by
      dsimp [ζ]
      rw [Complex.norm_real, Real.norm_of_nonneg (mul_nonneg ht.1 hθ_pos.le)]
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ_mem
    have hf_at : DifferentiableAt ℂ f ζ :=
      hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_mem)
    let L_θ : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight (θ : ℂ)
    have hσ₀_eq : σ₀ = f ∘ L_θ := by
      funext s
      simp [σ₀, L_θ, Complex.real_smul]
    have hL_t : L_θ t = ζ := by
      simp [L_θ, ζ, Complex.real_smul]
    have hσ₀_deriv : HasDerivAt σ₀ ((θ : ℂ) • deriv f ζ) t := by
      rw [hσ₀_eq]
      have hf_fderivR : HasFDerivAt f
          (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv f ζ)).restrictScalars ℝ) (L_θ t) := by
        rw [hL_t]
        exact hf_at.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have hcomp := hf_fderivR.comp_hasDerivAt t (L_θ.hasFDerivAt (x := t)).hasDerivAt
      have hderiv_val :
          (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv f ζ)).restrictScalars ℝ) (L_θ 1) =
            (θ : ℂ) • deriv f ζ := by
        simp [L_θ]
      exact hderiv_val ▸ hcomp
    rw [hσ₀_deriv.deriv, kobayashiRoyden_smul hU (hf_maps hζ_mem)]
    have hdisc := kobayashiRoyden_holomorphic_disc_le hf_diff hf_maps hζ_lt
    have hθ_norm : ‖(θ : ℂ)‖ = θ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hθ_pos.le]
    rw [hθ_norm]
    have hden_ge : 3 / 4 ≤ 1 - ‖ζ‖ ^ 2 := by
      rw [hζ_norm]
      have hle_half : t * θ ≤ 1 / 2 := by nlinarith [ht.1, ht.2, hθ_half]
      have hnn : 0 ≤ t * θ := mul_nonneg ht.1 hθ_pos.le
      nlinarith
    calc θ * kobayashiRoyden U (f ζ) (deriv f ζ)
        ≤ θ * (1 / (1 - ‖ζ‖ ^ 2)) := mul_le_mul_of_nonneg_left hdisc hθ_pos.le
      _ ≤ θ * (1 / (3 / 4)) := by gcongr
      _ = (4 / 3) * θ := by ring
      _ ≤ Rstar := by linarith
  calc ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (kobayashiRoyden U (σ₀ t) (deriv σ₀ t))
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal Rstar := lintegral_mono_ae hae
    _ = ENNReal.ofReal Rstar := by simp [Real.volume_Icc]

private lemma exists_vanishing_gt_of_lt_contactRatio {n : ℕ} {Ω : Set (Cn n)} {p : Cn n}
    (hp : p ∈ frontier Ω) {ρ : Cn n → ℝ} (hρ : IsLocalDefiningFunction ∞ Ω p ρ)
    {γ : ℂ → Cn n} (hγ : IsHolCurveGerm p γ) {m : ℕ} (hm_pos : 0 < m)
    (hm_eq : analyticOrderAt (fun ζ => γ ζ - p) 0 = ↑m) {α : ℝ} (hα : 0 < α)
    (hgt : ENNReal.ofReal (1 / α) < contactRatio ρ p γ) :
    ∃ N : ℕ, 1 ≤ N ∧ (m : ℝ) < (N : ℝ) * α ∧ (N : ℕ∞) ≤ realVanishingOrder (ρ ∘ γ) 0 := by
  unfold contactRatio at hgt
  rw [hm_eq, ENat.toENNReal_coe] at hgt
  rcases eq_or_ne (realVanishingOrder (ρ ∘ γ) 0) ⊤ with htop | hne_top
  · obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((m : ℝ) / α)
    let N : ℕ := max N₀ 1
    refine ⟨N, le_max_right _ _, ?_, htop ▸ le_top⟩
    have h1 : (m : ℝ) / α < (N : ℝ) := hN₀.trans_le (Nat.cast_le.mpr (le_max_left _ _))
    rwa [div_lt_iff₀ hα] at h1
  · obtain ⟨N, hN_eq⟩ := ENat.ne_top_iff_exists.mp hne_top
    have hN1 : 1 ≤ N := by
      have h1 : (1 : ℕ∞) ≤ realVanishingOrder (ρ ∘ γ) 0 := by
        rw [one_le_realVanishingOrder_iff]
        simpa [hγ.2.1] using hρ.eval_eq_zero hp
      rw [← hN_eq] at h1
      exact ENat.natCast_le_natCast.mp h1
    rw [← hN_eq, ENat.toENNReal_coe] at hgt
    have hm_pos_R : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hdiv : ((N : ℝ≥0∞) / (m : ℝ≥0∞)) = ENNReal.ofReal ((N : ℝ) / (m : ℝ)) := by
      rw [ENNReal.ofReal_div_of_pos hm_pos_R, ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    rw [hdiv] at hgt
    have hreal_lt : 1 / α < (N : ℝ) / (m : ℝ) :=
      (ENNReal.ofReal_lt_ofReal_iff (div_pos (Nat.cast_pos.mpr hN1) hm_pos_R)).mp hgt
    have hmN : (m : ℝ) < (N : ℝ) * α := by
      rw [div_lt_div_iff₀ hα hm_pos_R, one_mul] at hreal_lt
      linarith
    exact ⟨N, hN1, hmN, hN_eq.le⟩

private lemma exists_inward_unit_dir {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} {ρ : Cn n → ℝ}
    (hρ : IsLocalDefiningFunction ∞ Ω p ρ) :
    ∃ (V : Set (Cn n)) (ν : Cn n) (b δ₂ : ℝ),
      IsOpen V ∧ ContDiffOn ℝ ∞ ρ V ∧ (∀ x ∈ V, x ∈ Ω ↔ ρ x < 0) ∧
      ‖ν‖ = 1 ∧ 0 < b ∧ 0 < δ₂ ∧ Metric.ball p δ₂ ⊆ V ∧
      ∀ z ∈ Metric.ball p δ₂, fderiv ℝ ρ z ν < -b / 2 := by
  obtain ⟨V, hV_open, hpV, hρ_cdV, hρ_iff, _⟩ := hρ.exists_open_nhds
  have hρ_cd_p : ContDiffAt ℝ ∞ ρ p := hρ.contDiffAt
  obtain ⟨_, _, _, _, hdf_ne⟩ := hρ
  obtain ⟨w₀, hw₀_ne⟩ : ∃ w₀ : Cn n, fderiv ℝ ρ p w₀ ≠ 0 := by
    by_contra! hall
    exact hdf_ne (ContinuousLinearMap.ext hall)
  let w₁ : Cn n := if 0 < fderiv ℝ ρ p w₀ then -w₀ else w₀
  have hw₁_neg : fderiv ℝ ρ p w₁ < 0 := by
    dsimp [w₁]
    split_ifs with hpos
    · rw [map_neg]
      linarith
    · exact lt_of_le_of_ne (not_lt.mp hpos) hw₀_ne
  have hw₁_ne : w₁ ≠ 0 := fun h0 => by simp [h0] at hw₁_neg
  have hw₁_pos : 0 < ‖w₁‖ := norm_pos_iff.mpr hw₁_ne
  let ν : Cn n := ‖w₁‖⁻¹ • w₁
  have hν_norm : ‖ν‖ = 1 := by
    dsimp [ν]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw₁_pos.le), inv_mul_cancel₀ hw₁_pos.ne']
  let b : ℝ := -fderiv ℝ ρ p ν
  have hb_pos : 0 < b := by
    dsimp [b, ν]
    rw [map_smul, smul_eq_mul]
    exact neg_pos.mpr (mul_neg_of_pos_of_neg (inv_pos.mpr hw₁_pos) hw₁_neg)
  have hb_def : fderiv ℝ ρ p ν = -b := by simp [b]
  have hcont_df : ContinuousAt (fun z : Cn n => fderiv ℝ ρ z ν) p := by
    have heq : (fun z : Cn n => fderiv ℝ ρ z ν) =
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Cn n) ℝ (fun _ => ν)) ∘
          iteratedFDeriv ℝ 1 ρ := by
      ext z
      simp [iteratedFDeriv_one_apply]
    rw [heq]
    exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 => Cn n) ℝ
      (fun _ => ν)).continuous.continuousAt.comp (hρ_cd_p.continuousAt_iteratedFDeriv (by simp))
  have hnhds_df : (V ∩ {z : Cn n | fderiv ℝ ρ z ν < -b / 2}) ∈ 𝓝 p := by
    refine Filter.inter_mem (hV_open.mem_nhds hpV) ?_
    refine hcont_df.preimage_mem_nhds (isOpen_Iio.mem_nhds ?_)
    change fderiv ℝ ρ p ν < -b / 2
    rw [hb_def]
    linarith
  obtain ⟨δ₂, hδ₂_pos, hball_δ₂⟩ := Metric.mem_nhds_iff.mp hnhds_df
  exact ⟨V, ν, b, δ₂, hV_open, hρ_cdV, hρ_iff, hν_norm, hb_pos, hδ₂_pos,
    fun z hz => (hball_δ₂ hz).1, fun z hz => (hball_δ₂ hz).2⟩

private lemma perturbed_disc_holomorphic_into {n : ℕ} {Ω V : Set (Cn n)} {p ν : Cn n}
    {ρ : Cn n → ℝ} {γ : ℂ → Cn n} {N : ℕ} {b δ₁ δ₂ δ₃ C₂ D R θ : ℝ}
    (hV_open : IsOpen V) (hρ_cdV : ContDiffOn ℝ ∞ ρ V) (hρ_iff : ∀ x ∈ V, x ∈ Ω ↔ ρ x < 0)
    (hν_norm : ‖ν‖ = 1) (hball_V : Metric.ball p δ₂ ⊆ V)
    (hball_df : ∀ z ∈ Metric.ball p δ₂, fderiv ℝ ρ z ν < -b / 2)
    (hC₂_nn : 0 ≤ C₂) (hC₂_taylor : ∀ w : ℂ, ‖w‖ ≤ δ₁ → |(ρ ∘ γ) w| ≤ C₂ * ‖w‖ ^ N)
    (hγ_an : ∀ w : ℂ, ‖w‖ < δ₃ → AnalyticAt ℂ γ w)
    (hγ_ball : ∀ w : ℂ, ‖w‖ < δ₃ → γ w ∈ Metric.ball p (δ₂ / 2))
    (hD_pos : 0 < D) (hCD_neg : C₂ - b * D / 2 < 0)
    (hR_pos : 0 < R) (hR_le_δ₁ : R ≤ δ₁) (hR_lt_δ₃ : R < δ₃) (hDRN_lt : D * R ^ N < δ₂ / 2)
    (hθ_pos : 0 < θ) (hθ_le : θ ≤ 1 / 2) :
    let f_R : ℂ → Cn n := fun ζ => γ ((R : ℂ) * ζ) + ((D * R ^ N : ℝ) : ℂ) • ν
    ContDiffOn ℝ 1 (fun t : ℝ => f_R ((t * θ : ℝ) : ℂ)) (Icc (0 : ℝ) 1) ∧
      DifferentiableOn ℂ f_R (Metric.ball 0 1) ∧
      MapsTo f_R (Metric.ball 0 1) Ω := by
  intro f_R
  have hT_pos : 0 < D * R ^ N := mul_pos hD_pos (pow_pos hR_pos N)
  refine ⟨?_, ?_, ?_⟩
  · have hγ_cdOn : ContDiffOn ℝ 1 γ (Metric.ball 0 δ₃) := by
      intro z hz
      have hz_an : AnalyticAt ℂ γ z := hγ_an z (mem_ball_zero_iff.mp hz)
      exact (((hz_an.restrictScalars (𝕜 := ℝ)).contDiffAt).of_le le_top).contDiffWithinAt
    have hin_cd : ContDiff ℝ 1 (fun t : ℝ => (R : ℂ) * ((t * θ : ℝ) : ℂ)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_id.mul contDiff_const))
    have hin_maps : MapsTo (fun t : ℝ => (R : ℂ) * ((t * θ : ℝ) : ℂ))
        (Icc (0 : ℝ) 1) (Metric.ball 0 δ₃) := by
      intro t ht
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, Real.norm_of_nonneg (mul_nonneg ht.1 hθ_pos.le)]
      have htθ_le : t * θ ≤ 1 / 2 := by nlinarith [ht.1, ht.2, hθ_le]
      nlinarith
    exact (hγ_cdOn.comp hin_cd.contDiffOn hin_maps).add contDiffOn_const
  · intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    have hRζ_lt : ‖(R : ℂ) * ζ‖ < δ₃ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      nlinarith [norm_nonneg ζ]
    exact (((hγ_an _ hRζ_lt).differentiableAt.comp ζ
      (differentiableAt_id.const_mul (R : ℂ))).add
      (differentiableAt_const _)).differentiableWithinAt
  · intro ζ hζ
    rw [mem_ball_zero_iff] at hζ
    have hRζ_norm : ‖(R : ℂ) * ζ‖ < R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      nlinarith [norm_nonneg ζ]
    have hz₀_ball : γ ((R : ℂ) * ζ) ∈ Metric.ball p (δ₂ / 2) :=
      hγ_ball _ (hRζ_norm.trans hR_lt_δ₃)
    let z₀ : Cn n := γ ((R : ℂ) * ζ)
    let T : ℝ := D * R ^ N
    have hseg_ball : ∀ t ∈ Icc (0 : ℝ) T, z₀ + (t : ℂ) • ν ∈ Metric.ball p δ₂ := by
      intro t ht
      rw [Metric.mem_ball] at hz₀_ball ⊢
      calc dist (z₀ + (t : ℂ) • ν) p
          ≤ dist (z₀ + (t : ℂ) • ν) z₀ + dist z₀ p := dist_triangle _ _ _
        _ = t + dist z₀ p := by
            rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg ht.1, hν_norm, mul_one]
        _ < δ₂ / 2 + δ₂ / 2 := by
            have ht_lt : t < δ₂ / 2 := ht.2.trans_lt hDRN_lt
            linarith
        _ = δ₂ := add_halves δ₂
    let φ_seg : ℝ → ℝ := fun t => ρ (z₀ + (t : ℂ) • ν)
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) T,
        HasDerivAt φ_seg (fderiv ℝ ρ (z₀ + (t : ℂ) • ν) ν) t := by
      intro t ht
      have hzt_V : z₀ + (t : ℂ) • ν ∈ V := hball_V (hseg_ball t ht)
      have hρ_diff : DifferentiableAt ℝ ρ (z₀ + (t : ℂ) • ν) :=
        (hρ_cdV.contDiffAt (hV_open.mem_nhds hzt_V)).differentiableAt (by simp)
      have hstep : HasDerivAt (fun s : ℝ => z₀ + (s : ℂ) • ν) ν t := by
        have hsmul_eq : (fun s : ℝ => z₀ + (s : ℂ) • ν) = fun s : ℝ => z₀ + s • ν := by
          funext s
          have hs : (s : ℂ) = s • (1 : ℂ) := by rw [Complex.real_smul, mul_one]
          rw [hs, smul_assoc, one_smul]
        rw [hsmul_eq]
        simpa using ((hasDerivAt_id t).smul_const ν).const_add z₀
      exact hρ_diff.hasFDerivAt.comp_hasDerivAt t hstep
    have hφ_cont : ContinuousOn φ_seg (Icc (0 : ℝ) T) :=
      fun t ht => (hφ_deriv t ht).continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ_seg
      (fun t => fderiv ℝ ρ (z₀ + (t : ℂ) • ν) ν) hT_pos hφ_cont
      (fun t ht => hφ_deriv t ⟨ht.1.le, ht.2.le⟩)
    have hdf_c : fderiv ℝ ρ (z₀ + (c : ℂ) • ν) ν < -b / 2 :=
      hball_df _ (hseg_ball c ⟨hc_mem.1.le, hc_mem.2.le⟩)
    have hdiff_le : φ_seg T - φ_seg 0 ≤ (-b / 2) * T := by
      have hslope : φ_seg T - φ_seg 0 = fderiv ℝ ρ (z₀ + (c : ℂ) • ν) ν * T := by
        rw [sub_zero] at hc_eq
        exact ((eq_div_iff hT_pos.ne').mp hc_eq).symm
      rw [hslope]
      nlinarith
    have hρ0_le : φ_seg 0 ≤ C₂ * R ^ N := by
      have h0_eq : φ_seg 0 = (ρ ∘ γ) ((R : ℂ) * ζ) := by simp [φ_seg, z₀]
      rw [h0_eq]
      calc (ρ ∘ γ) ((R : ℂ) * ζ)
          ≤ |(ρ ∘ γ) ((R : ℂ) * ζ)| := le_abs_self _
        _ ≤ C₂ * ‖(R : ℂ) * ζ‖ ^ N := hC₂_taylor _ (hRζ_norm.le.trans hR_le_δ₁)
        _ ≤ C₂ * R ^ N :=
            mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (norm_nonneg _) hRζ_norm.le N) hC₂_nn
    have hρT_neg : ρ (f_R ζ) < 0 := by
      have hT_eq : ρ (f_R ζ) = φ_seg T := rfl
      rw [hT_eq]
      have hcomb : φ_seg T ≤ (C₂ - b * D / 2) * R ^ N := by
        dsimp [T] at hdiff_le
        linarith
      exact hcomb.trans_lt (mul_neg_of_neg_of_pos hCD_neg (pow_pos hR_pos N))
    exact (hρ_iff (f_R ζ) (hball_V (hseg_ball T ⟨hT_pos.le, le_rfl⟩))).mpr hρT_neg

private lemma oneType_le_of_ball_euclidean {n : ℕ} {U : Set (Cn n)}
    (hD : IsDomain U) (hs : HasSmoothBoundary U)
    {ε Rstar Cstar η' : ℝ} (hε0 : 0 < ε)
    (hRstar : 0 < Rstar) (hCstar : 0 < Cstar) (hη' : 0 < η')
    (hball_eucl : ∀ x ∈ U, bdist U x < η' → ∀ y ∈ U,
      kobayashiDist U x y ≤ Rstar → ‖x - y‖ ≤ Cstar * bdist U x ^ ε) :
    ∀ p ∈ frontier U, oneType U p ≤ ENNReal.ofReal (1 / ε) := by
  intro p hp
  obtain ⟨ρ, hρ⟩ := hs p hp
  refine (oneType_le_oneTypeWith hρ).trans (oneTypeWith_le_iff.mpr fun γ hγ => ?_)
  by_contra! hgt
  obtain ⟨m, hm_pos, hm_eq⟩ := hγ.exists_pos_analyticOrderAt
  obtain ⟨N, hN_pos, hmNε, hN_van⟩ :=
    exists_vanishing_gt_of_lt_contactRatio hp hρ hγ hm_pos hm_eq hε0 hgt
  have hF_cd0 : ContDiffAt ℝ ∞ (ρ ∘ γ) 0 :=
    (hγ.2.1 ▸ hρ.contDiffAt).comp 0 (hγ.1.restrictScalars (𝕜 := ℝ)).contDiffAt
  obtain ⟨δ₁, C₂, hδ₁_pos, hC₂_nn, hC₂_taylor⟩ :=
    exists_taylor_bound_of_realVanishingOrder hF_cd0 hN_pos hN_van
  obtain ⟨V, ν, b, δ₂, hV_open, hρ_cdV, hρ_iff, hν_norm, hb_pos, hδ₂_pos, hball_V, hball_df⟩ :=
    exists_inward_unit_dir hρ
  obtain ⟨h, hh_an, hh0_ne, hγ_fac⟩ :=
    (hγ.1.sub analyticAt_const).analyticOrderAt_eq_natCast.mp hm_eq
  have hh0_pos : 0 < ‖h 0‖ := norm_pos_iff.mpr hh0_ne
  have hcont_γ0 : Tendsto γ (𝓝 0) (𝓝 p) := hγ.2.1 ▸ hγ.1.continuousAt
  have hγ_fac' : ∀ᶠ ζ in 𝓝 (0 : ℂ), γ ζ - p = ζ ^ m • h ζ :=
    hγ_fac.mono fun ζ hζ => by simpa using hζ
  have h_ev : ∀ᶠ ζ in 𝓝 (0 : ℂ), AnalyticAt ℂ γ ζ ∧ γ ζ ∈ Metric.ball p (δ₂ / 2) ∧
      (γ ζ - p = ζ ^ m • h ζ ∧ ‖h 0‖ / 2 ≤ ‖h ζ‖) :=
    hγ.1.eventually_analyticAt.and
      ((hcont_γ0.eventually (Metric.ball_mem_nhds p (half_pos hδ₂_pos))).and
        (hγ_fac'.and (hh_an.continuousAt.norm.eventually (Ici_mem_nhds (half_lt_self hh0_pos)))))
  obtain ⟨δ₃, hδ₃_pos, hball_δ₃⟩ := Metric.eventually_nhds_iff.mp h_ev
  let θ : ℝ := min (1 / 2) (Rstar / 2)
  have hθ_pos : 0 < θ := lt_min (by norm_num) (half_pos hRstar)
  have hθ_half : θ ≤ 1 / 2 := min_le_left _ _
  have hθ_Rstar : θ ≤ Rstar / 2 := min_le_right _ _
  obtain ⟨D₀, hD₀_def⟩ : ∃ D₀ : ℝ, D₀ = 2 * C₂ / b + 1 := ⟨_, rfl⟩
  have hD_pos : 0 < D₀ := by
    rw [hD₀_def]
    have : 0 ≤ 2 * C₂ / b := div_nonneg (by linarith) hb_pos.le
    linarith
  have hCD_neg : C₂ - b * D₀ / 2 < 0 := by
    rw [hD₀_def]
    have : b * (2 * C₂ / b + 1) = 2 * C₂ + b := by field_simp [hb_pos.ne']
    linarith
  obtain ⟨c₃, hc₃_def⟩ : ∃ c₃ : ℝ, c₃ = ‖h 0‖ * θ ^ m / 2 := ⟨_, rfl⟩
  have hc₃_pos : 0 < c₃ := by
    rw [hc₃_def]
    exact half_pos (mul_pos hh0_pos (pow_pos hθ_pos m))
  let δ_in : ℝ := min (δ₂ / 2) η'
  have hδ_in_pos : 0 < δ_in := lt_min (half_pos hδ₂_pos) hη'
  have hexp_pos : 0 < (N : ℝ) * ε - (m : ℝ) := sub_pos.mpr hmNε
  obtain ⟨R₁, hR₁_def⟩ : ∃ R₁ : ℝ,
      R₁ = min 1 (min δ₁ (min (δ₃ / 2) ((δ_in / D₀) ^ (1 / (N : ℝ))))) :=
    ⟨_, rfl⟩
  have hR₁_pos : 0 < R₁ := by
    rw [hR₁_def]
    refine lt_min zero_lt_one (lt_min hδ₁_pos (lt_min (half_pos hδ₃_pos) ?_))
    exact Real.rpow_pos_of_pos (div_pos hδ_in_pos hD_pos) _
  obtain ⟨R₂, hR₂_def⟩ : ∃ R₂ : ℝ,
      R₂ = (c₃ / (2 * Cstar * D₀ ^ ε)) ^ (1 / ((N : ℝ) * ε - (m : ℝ))) := ⟨_, rfl⟩
  have hR₂_pos : 0 < R₂ := by
    rw [hR₂_def]
    exact Real.rpow_pos_of_pos
      (div_pos hc₃_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hD_pos ε))) _
  obtain ⟨R, hR_def⟩ : ∃ R : ℝ, R = min R₁ R₂ / 2 := ⟨_, rfl⟩
  have hR_pos : 0 < R := by rw [hR_def]; exact half_pos (lt_min hR₁_pos hR₂_pos)
  have hR_lt_R₁ : R < R₁ := by
    rw [hR_def]
    exact (half_lt_self (lt_min hR₁_pos hR₂_pos)).trans_le (min_le_left _ _)
  have hR_lt_R₂ : R < R₂ := by
    rw [hR_def]
    exact (half_lt_self (lt_min hR₁_pos hR₂_pos)).trans_le (min_le_right _ _)
  have hR_le_δ₁ : R ≤ δ₁ := by
    have := hR_lt_R₁.le
    rw [hR₁_def] at this
    exact this.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hR_lt_δ₃ : R < δ₃ := by
    have := hR_lt_R₁
    rw [hR₁_def] at this
    have hhalf : R < δ₃ / 2 :=
      this.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
    linarith
  have hDRN_lt_in : D₀ * R ^ N < δ_in := by
    have hR_pow_lt : R < (δ_in / D₀) ^ (1 / (N : ℝ)) := by
      have := hR_lt_R₁
      rw [hR₁_def] at this
      exact this.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hN_pos_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hrpow : R ^ (N : ℝ) < δ_in / D₀ := by
      calc R ^ (N : ℝ)
          < ((δ_in / D₀) ^ (1 / (N : ℝ))) ^ (N : ℝ) :=
            Real.rpow_lt_rpow hR_pos.le hR_pow_lt hN_pos_R
        _ = (δ_in / D₀) ^ ((1 : ℝ)) := by
            rw [← Real.rpow_mul (div_nonneg hδ_in_pos.le hD_pos.le)]
            congr 1
            field_simp [hN_pos_R.ne']
        _ = δ_in / D₀ := Real.rpow_one _
    rw [Real.rpow_natCast] at hrpow
    have hmul := mul_lt_mul_of_pos_left hrpow hD_pos
    have heq : D₀ * (δ_in / D₀) = δ_in := by
      field_simp [hD_pos.ne']
    rwa [heq] at hmul
  have hDRN_lt : D₀ * R ^ N < δ₂ / 2 := hDRN_lt_in.trans_le (min_le_left _ _)
  have hDRN_lt_η' : D₀ * R ^ N < η' := hDRN_lt_in.trans_le (min_le_right _ _)
  obtain ⟨hf_cd, hf_diff, hf_maps⟩ := perturbed_disc_holomorphic_into
    hV_open hρ_cdV hρ_iff hν_norm hball_V hball_df hC₂_nn hC₂_taylor
    (fun w hw => (hball_δ₃ (by simpa [dist_zero_right] using hw)).1)
    (fun w hw => (hball_δ₃ (by simpa [dist_zero_right] using hw)).2.1)
    hD_pos hCD_neg hR_pos hR_le_δ₁ hR_lt_δ₃ hDRN_lt hθ_pos hθ_half
  let f_R : ℂ → Cn n := fun ζ => γ ((R : ℂ) * ζ) + ((D₀ * R ^ N : ℝ) : ℂ) • ν
  have hx_U : f_R 0 ∈ U := hf_maps (Metric.mem_ball_self zero_lt_one)
  have hy_U : f_R (θ : ℂ) ∈ U := hf_maps (by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hθ_pos.le]
    linarith)
  have hkob_le : kobayashiDist U (f_R 0) (f_R (θ : ℂ)) ≤ Rstar :=
    kobayashiDist_disc_theta_le hD.isOpen hθ_pos hθ_half hRstar hθ_Rstar hf_cd hf_diff hf_maps
  have hT_pos : 0 < D₀ * R ^ N := mul_pos hD_pos (pow_pos hR_pos N)
  have hxy_upper : ‖f_R 0 - f_R (θ : ℂ)‖ ≤ Cstar * D₀ ^ ε * R ^ ((N : ℝ) * ε) := by
    have hbdist_le : bdist U (f_R 0) ≤ D₀ * R ^ N := by
      have hx_eq : f_R 0 = p + ((D₀ * R ^ N : ℝ) : ℂ) • ν := by simp [f_R, hγ.2.1]
      calc bdist U (f_R 0) ≤ dist (f_R 0) p := bdist_le_dist_of_mem_frontier (f_R 0) hp
        _ = D₀ * R ^ N := by
            rw [hx_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg hT_pos.le, hν_norm, mul_one]
    have hbdist_lt : bdist U (f_R 0) < η' := hbdist_le.trans_lt hDRN_lt_η'
    calc ‖f_R 0 - f_R (θ : ℂ)‖
        ≤ Cstar * bdist U (f_R 0) ^ ε := hball_eucl _ hx_U hbdist_lt _ hy_U hkob_le
      _ ≤ Cstar * (D₀ * R ^ N) ^ ε :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (bdist_nonneg U _) hbdist_le hε0.le) hCstar.le
      _ = Cstar * D₀ ^ ε * R ^ ((N : ℝ) * ε) := by
          rw [Real.mul_rpow hD_pos.le (pow_nonneg hR_pos.le N), ← Real.rpow_natCast R N,
            ← Real.rpow_mul hR_pos.le]
          ring
  have hxy_lower : c₃ * R ^ (m : ℝ) ≤ ‖f_R 0 - f_R (θ : ℂ)‖ := by
    have hsub_eq : f_R (θ : ℂ) - f_R 0 = γ ((R : ℂ) * (θ : ℂ)) - p := by
      dsimp [f_R]
      rw [mul_zero, hγ.2.1]
      abel
    have hRθ_δ₃ : dist ((R : ℂ) * (θ : ℂ)) 0 < δ₃ := by
      rw [dist_zero_right, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, Real.norm_of_nonneg hθ_pos.le]
      nlinarith [hθ_half]
    obtain ⟨hfac_Rθ, hh_Rθ⟩ := (hball_δ₃ hRθ_δ₃).2.2
    rw [Real.rpow_natCast, norm_sub_rev, hsub_eq, hfac_Rθ, norm_smul, norm_pow, norm_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hR_pos.le,
      Real.norm_of_nonneg hθ_pos.le, mul_pow]
    calc c₃ * R ^ m
        = R ^ m * θ ^ m * (‖h 0‖ / 2) := by rw [hc₃_def]; ring
      _ ≤ R ^ m * θ ^ m * ‖h ((R : ℂ) * (θ : ℂ))‖ :=
          mul_le_mul_of_nonneg_left hh_Rθ
            (mul_nonneg (pow_nonneg hR_pos.le m) (pow_nonneg hθ_pos.le m))
  have h_ineq : c₃ * R ^ (m : ℝ) ≤ Cstar * D₀ ^ ε * R ^ ((N : ℝ) * ε) :=
    hxy_lower.trans hxy_upper
  have hCD_pos : 0 < Cstar * D₀ ^ ε := mul_pos hCstar (Real.rpow_pos_of_pos hD_pos ε)
  have hRm_pos : 0 < R ^ (m : ℝ) := Real.rpow_pos_of_pos hR_pos (m : ℝ)
  have hrpow_split : R ^ ((N : ℝ) * ε) = R ^ (m : ℝ) * R ^ ((N : ℝ) * ε - (m : ℝ)) := by
    rw [← Real.rpow_add hR_pos]
    ring_nf
  have h_div_le : c₃ / (Cstar * D₀ ^ ε) ≤ R ^ ((N : ℝ) * ε - (m : ℝ)) := by
    rw [div_le_iff₀ hCD_pos]
    have hmul :
        R ^ (m : ℝ) * c₃ ≤ R ^ (m : ℝ) * (Cstar * D₀ ^ ε * R ^ ((N : ℝ) * ε - (m : ℝ))) := by
      calc R ^ (m : ℝ) * c₃ = c₃ * R ^ (m : ℝ) := mul_comm _ _
        _ ≤ Cstar * D₀ ^ ε * R ^ ((N : ℝ) * ε) := h_ineq
        _ = R ^ (m : ℝ) * (Cstar * D₀ ^ ε * R ^ ((N : ℝ) * ε - (m : ℝ))) := by
            rw [hrpow_split]; ring
    linarith [le_of_mul_le_mul_left hmul hRm_pos]
  have h_rpow_lt : R ^ ((N : ℝ) * ε - (m : ℝ)) < c₃ / (2 * Cstar * D₀ ^ ε) := by
    calc R ^ ((N : ℝ) * ε - (m : ℝ))
        < R₂ ^ ((N : ℝ) * ε - (m : ℝ)) :=
          Real.rpow_lt_rpow hR_pos.le hR_lt_R₂ hexp_pos
      _ = (c₃ / (2 * Cstar * D₀ ^ ε)) ^ ((1 : ℝ)) := by
          rw [hR₂_def, ← Real.rpow_mul (div_nonneg hc₃_pos.le (by positivity))]
          congr 1
          field_simp [hexp_pos.ne']
      _ = c₃ / (2 * Cstar * D₀ ^ ε) := Real.rpow_one _
  have hhalf_lt : c₃ / (2 * Cstar * D₀ ^ ε) < c₃ / (Cstar * D₀ ^ ε) := by
    have h1 : Cstar * D₀ ^ ε < 2 * Cstar * D₀ ^ ε := by linarith
    exact div_lt_div_of_pos_left hc₃_pos hCD_pos h1
  linarith

end Helpers

/-- Euclidean diameter contraction `(3.11)` of fixed-radius Kobayashi balls near `∂U` in
`[thm:curve-type]` (**Theorem 3.5**): with `ε = min 1 (1 / A)`, there exist `C_* > 0` and
`η' > 0` such that `‖x - y‖ ≤ C_* * (bdist U x) ^ (min 1 (1 / A))` whenever `x, y ∈ U`,
`bdist U x < η'`, and `kobayashiDist U x y ≤ Rstar`. -/
lemma thm_3_5_ball_euclidean {n : ℕ} (hn : 2 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hs : HasSmoothBoundary U) (r₀ : ℝ) (hr₀ : 0 < r₀)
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
    (A c Rstar Kstar η : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hRstar : 0 < Rstar) (hKstar : 0 < Kstar) (hη : 0 < η)
    (hhardy : ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1))
    (hball : ∀ x ∈ U, bdist U x < η → ∀ y ∈ U,
      kobayashiDist U x y ≤ Rstar → integratedDist U F x y ≤ Kstar) :
    ∃ Cstar η' : ℝ, 0 < Cstar ∧ 0 < η' ∧
      ∀ x ∈ U, bdist U x < η' → ∀ y ∈ U,
        kobayashiDist U x y ≤ Rstar →
        ‖x - y‖ ≤ Cstar * bdist U x ^ (min 1 (1 / A)) := by
  have _ := hRstar
  have hn1 : 1 ≤ n := by omega
  have hC2 : HasCkBoundary 2 U := hs.hasCkBoundary 2
  obtain ⟨r_tub, hr_tub, hcd, hunit, _hray, hret⟩ := hr₀_tub
  obtain ⟨hF0, hF_pos_hom, _⟩ := gauge_basic_props hF_hom
  obtain ⟨C₁, hC₁_pos, hdpsi⟩ := exists_dpsi_norm_le_F hn1 hb hD hC2 hr₀ hr_tub hcd hunit
    hcont hhom hpos hA hc hhardy hsplit
  set ε : ℝ := min 1 (1 / A)
  have hε_pos : 0 < ε := lt_min zero_lt_one (one_div_pos.mpr hA)
  let L_shift : ℝ := (Kstar + 1) / c
  have hL_pos : 0 < L_shift := div_pos (by linarith) hc
  let Cstar : ℝ := C₁ * Real.exp (ε * L_shift) * (Kstar + 1) / r₀ ^ ε
  have hCstar_pos : 0 < Cstar :=
    div_pos (mul_pos (mul_pos hC₁_pos (Real.exp_pos _)) (by linarith))
      (Real.rpow_pos_of_pos hr₀ ε)
  let η' : ℝ := min η (r₀ * Real.exp (-(L_shift + 1)))
  have hη'_pos : 0 < η' := lt_min hη (mul_pos hr₀ (Real.exp_pos _))
  refine ⟨Cstar, η', hCstar_pos, hη'_pos, fun x hx hbx y hy hkob => ?_⟩
  have hbx_η : bdist U x < η := hbx.trans_le (min_le_left _ _)
  have hbx_exp : bdist U x < r₀ * Real.exp (-(L_shift + 1)) := hbx.trans_le (min_le_right _ _)
  have hbx_pos : 0 < bdist U x := bdist_pos_of_isBounded hn1 hD.isOpen hb hx
  have hbx_lt_r₀ : bdist U x < r₀ := by
    have hexp_lt : Real.exp (-(L_shift + 1)) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    exact hbx_exp.trans (mul_lt_of_lt_one_right hr₀ hexp_lt)
  set T : ℝ := collarDepth U r₀ x
  have hT_gt : L_shift + 1 < T := by
    have hdiv : bdist U x / r₀ < Real.exp (-(L_shift + 1)) :=
      (div_lt_iff₀ hr₀).mpr (by linarith [hbx_exp])
    have hlog : Real.log (bdist U x / r₀) < -(L_shift + 1) := by
      calc Real.log (bdist U x / r₀)
          < Real.log (Real.exp (-(L_shift + 1))) := Real.log_lt_log (div_pos hbx_pos hr₀) hdiv
        _ = -(L_shift + 1) := Real.log_exp _
    dsimp [T, collarDepth]
    linarith
  have hd_le : integratedDist U F x y ≤ Kstar := hball x hx hbx_η y hy hkob
  obtain ⟨σ, hσ, hlen_lt⟩ :=
    exists_admissibleCurve_lt_of_integratedDist_le hD hF_hom hF_loc hx hy hKstar hd_le
  obtain ⟨⟨K_σ, hK_σ⟩, hσ0, hσ1, hσ_mem⟩ := hσ
  have hσ_adm : IsAdmissibleCurve U x y σ := ⟨⟨K_σ, hK_σ⟩, hσ0, hσ1, hσ_mem⟩
  have hσ_col : ∀ s ∈ Icc (0 : ℝ) 1, bdist U (σ s) ≤ r₀ := by
    by_contra hnot
    push Not at hnot
    obtain ⟨s₁, hs₁, hs₁_gt⟩ := hnot
    let S : Set ℝ := {s ∈ Icc (0 : ℝ) 1 | r₀ ≤ bdist U (σ s)}
    have hS_ne : S.Nonempty := ⟨s₁, hs₁, hs₁_gt.le⟩
    have hS_bdd : BddBelow S := ⟨0, fun _ hs => hs.1.1⟩
    have hcont_bd : Continuous (fun s => bdist U (σ s)) :=
      (continuous_bdist U).comp hK_σ.continuous
    have hS_cl : IsClosed S :=
      isClosed_Icc.inter (isClosed_le continuous_const hcont_bd)
    let s₀ : ℝ := sInf S
    have hs₀_mem : s₀ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
    have hs₀_pos : 0 < s₀ := by
      rcases eq_or_lt_of_le hs₀_mem.1.1 with h0 | hpos
      · exfalso
        have h0_mem : (0 : ℝ) ∈ S := h0 ▸ hs₀_mem
        have : r₀ ≤ bdist U x := by simpa [S, hσ0] using h0_mem.2
        linarith
      · exact hpos
    have h_before : ∀ u, 0 ≤ u → u < s₀ → bdist U (σ u) < r₀ := by
      intro u hu0 hus₀
      have hnot_mem : u ∉ S := notMem_of_lt_csInf hus₀ hS_bdd
      by_contra hge
      push Not at hge
      exact hnot_mem ⟨⟨hu0, hus₀.le.trans hs₀_mem.1.2⟩, hge⟩
    have hs₀_le : bdist U (σ s₀) ≤ r₀ := by
      by_contra hgt
      push Not at hgt
      have hev : {u : ℝ | r₀ < bdist U (σ u)} ∈ nhds s₀ :=
        hcont_bd.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)
      obtain ⟨δ, hδ_pos, hball_δ⟩ := Metric.mem_nhds_iff.mp hev
      let u : ℝ := max 0 (s₀ - δ / 2)
      have hu0 : 0 ≤ u := le_max_left _ _
      have hus₀ : u < s₀ := max_lt hs₀_pos (by linarith)
      have hdist_u : dist u s₀ < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hus₀), neg_sub]
        have : s₀ - δ / 2 ≤ u := le_max_right _ _
        linarith
      exact (h_before u hu0 hus₀).not_gt (hball_δ hdist_u)
    have hs₀_eq : bdist U (σ s₀) = r₀ := le_antisymm hs₀_le hs₀_mem.2
    have hsub_adm : IsAdmissibleCurve U x (σ s₀) (subCurve σ 0 s₀) := by
      have h := isAdmissibleCurve_subCurve hσ_adm le_rfl hs₀_mem.1.1 hs₀_mem.1.2
      rwa [hσ0] at h
    have hsub_col : ∀ v ∈ Icc (0 : ℝ) 1, bdist U (subCurve σ 0 s₀ v) ≤ r₀ := by
      intro v _
      have hm := subCurve_mem_Icc hs₀_mem.1.1 v
      rcases eq_or_lt_of_le hm.2 with heq | hlt
      · change bdist U (σ (0 + (s₀ - 0) * clampUnit v)) ≤ r₀
        rw [heq, hs₀_eq]
      · exact (h_before _ hm.1 hlt).le
    have hdepth_le := (collar_curve_depth_and_ae_deriv hn1 hb hD hr₀ hr_tub hcd hret
      hhom hpos hc hsplit hdpsi hsub_adm hsub_col).1
    have hlen_sub_le : gaugeLength F (subCurve σ 0 s₀) ≤ gaugeLength F σ :=
      gaugeLength_subCurve_le hF0 hF_pos_hom hσ_mem le_rfl hs₀_mem.1.1 hs₀_mem.1.2
    have hdepth_s₀ : collarDepth U r₀ (σ s₀) = 0 := by
      simp [collarDepth, hs₀_eq, hr₀.ne']
    have hT_pos : 0 < T := by linarith
    have habs_T : |collarDepth U r₀ (σ s₀) - collarDepth U r₀ x| = T := by
      rw [hdepth_s₀, zero_sub, abs_neg]
      exact abs_of_pos hT_pos
    rw [habs_T] at hdepth_le
    have hlt_tot : ENNReal.ofReal (c * T) < ENNReal.ofReal (Kstar + 1) :=
      (hdepth_le.trans hlen_sub_le).trans_lt hlen_lt
    have hcT_lt : c * T < Kstar + 1 :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt_tot
    have hT_lt : T < L_shift := (lt_div_iff₀ hc).mpr (by linarith [hcT_lt])
    linarith
  have hdepth_pointwise : ∀ u ∈ Icc (0 : ℝ) 1, T - L_shift ≤ collarDepth U r₀ (σ u) := by
    intro u hu
    have hsub_adm : IsAdmissibleCurve U x (σ u) (subCurve σ 0 u) := by
      have h := isAdmissibleCurve_subCurve hσ_adm le_rfl hu.1 hu.2
      rwa [hσ0] at h
    have hsub_col : ∀ v ∈ Icc (0 : ℝ) 1, bdist U (subCurve σ 0 u v) ≤ r₀ := by
      intro v _
      have hm := subCurve_mem_Icc hu.1 v
      exact hσ_col _ ⟨hm.1, hm.2.trans hu.2⟩
    have hdepth_le := (collar_curve_depth_and_ae_deriv hn1 hb hD hr₀ hr_tub hcd hret
      hhom hpos hc hsplit hdpsi hsub_adm hsub_col).1
    have hlen_sub_le : gaugeLength F (subCurve σ 0 u) ≤ gaugeLength F σ :=
      gaugeLength_subCurve_le hF0 hF_pos_hom hσ_mem le_rfl hu.1 hu.2
    have hlt_tot : ENNReal.ofReal (c * |collarDepth U r₀ (σ u) - T|) <
        ENNReal.ofReal (Kstar + 1) :=
      (hdepth_le.trans hlen_sub_le).trans_lt hlen_lt
    have hreal_lt : c * |collarDepth U r₀ (σ u) - T| < Kstar + 1 :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlt_tot
    have habs_lt : |collarDepth U r₀ (σ u) - T| < L_shift :=
      (lt_div_iff₀ hc).mpr (by linarith [hreal_lt])
    have h1 : T - collarDepth U r₀ (σ u) ≤ |collarDepth U r₀ (σ u) - T| := by
      rw [abs_sub_comm]; exact le_abs_self _
    linarith
  have hexp_T : Real.exp (-ε * T) = bdist U x ^ ε / r₀ ^ ε := by
    have hdiv_pos : 0 < bdist U x / r₀ := div_pos hbx_pos hr₀
    have h1 : -ε * T = Real.log (bdist U x / r₀) * ε := by
      dsimp [T, collarDepth]; ring
    rw [h1, ← Real.rpow_def_of_pos hdiv_pos ε, Real.div_rpow hbx_pos.le hr₀.le]
  let M_x : ℝ := C₁ * Real.exp (ε * L_shift) * (bdist U x ^ ε / r₀ ^ ε)
  have hMx_nn : 0 ≤ M_x := by
    dsimp [M_x]
    exact mul_nonneg (mul_nonneg hC₁_pos.le (Real.exp_nonneg _))
      (div_nonneg (Real.rpow_nonneg hbx_pos.le ε) (Real.rpow_nonneg hr₀.le ε))
  have hae_deriv := (collar_curve_depth_and_ae_deriv hn1 hb hD hr₀ hr_tub hcd hret
    hhom hpos hc hsplit hdpsi hσ_adm hσ_col).2
  have hae_Mx : ∀ᵐ u : ℝ ∂volume.restrict (Ioo (0 : ℝ) 1),
      ENNReal.ofReal ‖deriv σ u‖ ≤ ENNReal.ofReal M_x * ENNReal.ofReal (F (σ u) (deriv σ u)) := by
    rw [ae_restrict_iff' measurableSet_Ioo] at hae_deriv ⊢
    filter_upwards [hae_deriv] with u hdu hu
    have hu_icc : u ∈ Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.le⟩
    have hd_lo : T - L_shift ≤ collarDepth U r₀ (σ u) := hdepth_pointwise u hu_icc
    have hexp_u : Real.exp (-ε * collarDepth U r₀ (σ u)) ≤
        Real.exp (ε * L_shift) * (bdist U x ^ ε / r₀ ^ ε) := by
      calc Real.exp (-ε * collarDepth U r₀ (σ u))
          ≤ Real.exp (ε * L_shift + (-ε * T)) := by
            apply Real.exp_le_exp.mpr
            nlinarith
        _ = Real.exp (ε * L_shift) * Real.exp (-ε * T) := Real.exp_add _ _
        _ = Real.exp (ε * L_shift) * (bdist U x ^ ε / r₀ ^ ε) := by rw [hexp_T]
    have hF_nn : 0 ≤ F (σ u) (deriv σ u) := gauge_nonneg hF_loc (hσ_mem u hu_icc) (deriv σ u)
    have hreal_bd : ‖deriv σ u‖ ≤ M_x * F (σ u) (deriv σ u) := by
      calc ‖deriv σ u‖
          ≤ C₁ * Real.exp (-ε * collarDepth U r₀ (σ u)) * F (σ u) (deriv σ u) := hdu hu
        _ ≤ C₁ * (Real.exp (ε * L_shift) * (bdist U x ^ ε / r₀ ^ ε)) * F (σ u) (deriv σ u) := by
            refine mul_le_mul_of_nonneg_right ?_ hF_nn
            exact mul_le_mul_of_nonneg_left hexp_u hC₁_pos.le
        _ = M_x * F (σ u) (deriv σ u) := by dsimp [M_x]; ring
    rw [← ENNReal.ofReal_mul hMx_nn]
    exact ENNReal.ofReal_le_ofReal hreal_bd
  have hnorm_enn : ENNReal.ofReal ‖x - y‖ ≤ ENNReal.ofReal (Cstar * bdist U x ^ ε) := by
    calc ENNReal.ofReal ‖x - y‖
        = ENNReal.ofReal ‖σ 1 - σ 0‖ := by rw [hσ0, hσ1, norm_sub_rev]
      _ ≤ ∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal ‖deriv σ u‖ :=
          lipschitz_norm_sub_le_lintegral_deriv hK_σ
      _ = ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal ‖deriv σ u‖ := by
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      _ ≤ ∫⁻ u in Ioo (0 : ℝ) 1, ENNReal.ofReal M_x * ENNReal.ofReal (F (σ u) (deriv σ u)) :=
          lintegral_mono_ae hae_Mx
      _ = ENNReal.ofReal M_x * gaugeLength F σ := by
          rw [lintegral_const_mul' (ENNReal.ofReal M_x) _ ENNReal.ofReal_ne_top]
          unfold gaugeLength
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      _ ≤ ENNReal.ofReal M_x * ENNReal.ofReal (Kstar + 1) :=
          mul_le_mul_right hlen_lt.le _
      _ = ENNReal.ofReal (M_x * (Kstar + 1)) := (ENNReal.ofReal_mul hMx_nn).symm
      _ = ENNReal.ofReal (Cstar * bdist U x ^ ε) := by
          congr 1
          dsimp [M_x, Cstar]
          ring
  exact (ENNReal.ofReal_le_ofReal_iff
    (mul_nonneg hCstar_pos.le (Real.rpow_nonneg hbx_pos.le ε))).mp hnorm_enn

/-- Holomorphic curve-germ obstruction in `[thm:curve-type]` (**Theorem 3.5**): if a fixed-radius
Kobayashi ball near `∂U` has Euclidean diameter `O(bdist U x ^ ε)` (`0 < ε ≤ 1`), then
`2 ≤ 1 / ε` and `oneType U p ≤ ENNReal.ofReal (1 / ε)` for every `p ∈ frontier U`. -/
lemma thm_3_5_type_of_ball_euclidean {n : ℕ} (hn : 2 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hs : HasSmoothBoundary U)
    (ε Rstar Cstar η' : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hRstar : 0 < Rstar) (hCstar : 0 < Cstar) (hη' : 0 < η')
    (hball_eucl : ∀ x ∈ U, bdist U x < η' → ∀ y ∈ U,
      kobayashiDist U x y ≤ Rstar → ‖x - y‖ ≤ Cstar * bdist U x ^ ε) :
    2 ≤ 1 / ε ∧ IsFiniteType U ∧
      ∀ p ∈ frontier U, oneType U p ≤ ENNReal.ofReal (1 / ε) := by
  have _ := hε1
  have hone : ∀ p ∈ frontier U, oneType U p ≤ ENNReal.ofReal (1 / ε) :=
    oneType_le_of_ball_euclidean hD hs hε0 hRstar hCstar hη' hball_eucl
  have hfin : IsFiniteType U := isFiniteType_of_forall_oneType_le ENNReal.ofReal_lt_top hone
  have h2_enn : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (1 / ε) :=
    (two_le_maxType hn hb hD).trans (maxType_le_iff.mpr hone)
  have h2 : 2 ≤ 1 / ε := by
    have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top h2_enn
    rw [ENNReal.toReal_ofReal (one_div_pos.mpr hε0).le] at htr
    norm_num at htr
    rwa [← one_div] at htr
  exact ⟨h2, hfin, hone⟩

/-- [thm:curve-type] **Theorem 3.5.** Let `U ⋐ ℂⁿ`, `n ≥ 2`, be a bounded domain with `C^∞`
boundary (`HasSmoothBoundary U`), and let `normalCollarMap U r₀` (`r₀ > 0` below a `C²`
tubular-neighborhood radius `r_tub`, paper `(2.1)`) be its Euclidean normal collar. Let
`d_F = integratedDist U F` be induced by a real-homogeneous gauge `F` on `U` locally uniformly
comparable to the Euclidean norm. Suppose that a transverse gauge `H` on `T ∂U` satisfies the
hypotheses of Lemma 3.1 on tangent vectors `v ∈ T_p ∂U` with Hardy constant `A > 0`,
and satisfies the lower splitting `c * (|a| + H_t(p; v)) ≤ F(Ψ(p,t); DΨ(p,t)(v,a))` for all
`p ∈ frontier U`, `t ≥ 0`, `v ∈ T_p ∂U` (`(⟪outwardUnitNormal U p, v⟫_ℂ).re = 0`), and
`a ∈ ℝ`. Suppose also there are `Rstar > 0`, `Kstar > 0`, and `η > 0` such that for all `x ∈ U`
with `bdist U x < η` and all `y ∈ U`, `kobayashiDist U x y ≤ Rstar → integratedDist U F x y ≤ Kstar`.
Then `2 ≤ A`, `∂U` is of finite type (`IsFiniteType U`), and `oneType U p ≤ ENNReal.ofReal A` for
all `p ∈ frontier U`. -/
theorem thm_3_5 {n : ℕ} (hn : 2 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hs : HasSmoothBoundary U) (r₀ : ℝ) (hr₀ : 0 < r₀)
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
    (A c Rstar Kstar η : ℝ) (hA : 0 < A) (hc : 0 < c)
    (hRstar : 0 < Rstar) (hKstar : 0 < Kstar) (hη : 0 < η)
    (hhardy : ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1))
    (hball : ∀ x ∈ U, bdist U x < η → ∀ y ∈ U,
      kobayashiDist U x y ≤ Rstar → integratedDist U F x y ≤ Kstar) :
    2 ≤ A ∧ IsFiniteType U ∧ ∀ p ∈ frontier U, oneType U p ≤ ENNReal.ofReal A := by
  obtain ⟨Cstar, η', hCstar, hη', hball_eucl⟩ :=
    thm_3_5_ball_euclidean hn U hb hD hs r₀ hr₀ hr₀_tub F hF_hom hF_loc H hcont hhom hpos
      A c Rstar Kstar η hA hc hRstar hKstar hη hhardy hsplit hball
  set ε : ℝ := min 1 (1 / A)
  have hε0 : 0 < ε := lt_min zero_lt_one (one_div_pos.mpr hA)
  have hε1 : ε ≤ 1 := min_le_left _ _
  obtain ⟨h2_inv, hfin, hone⟩ :=
    thm_3_5_type_of_ball_euclidean hn U hb hD hs ε Rstar Cstar η'
      hε0 hε1 hRstar hCstar hη' hball_eucl
  have h1_le_A : 1 / A ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have hε_one : ε = 1 := min_eq_left hgt.le
    rw [hε_one] at h2_inv
    norm_num at h2_inv
  have hε_eq : ε = 1 / A := min_eq_right h1_le_A
  have hinv_eq : 1 / ε = A := by
    rw [hε_eq, one_div_one_div]
  rw [hinv_eq] at h2_inv hone
  exact ⟨h2_inv, hfin, hone⟩

end CConvexGromov.Paper
