import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Metric
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Stieltjes

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Curve calculus for integrated distances (Wang–Zimmer expanding collar)

Public copies of the general helper lemmas that are `private` in
`CConvexGromov/Paper/S03/Lem_3_3.lean` (one-dimensional Rademacher and the fundamental theorem of
calculus for Lipschitz functions, sub-curves and their gauge length, continuity of a distance
function that induces the topology). The proofs are main's own, copied verbatim.
-/

namespace CConvexGromov.Standard.WzCollar

open CConvexGromov Set
open scoped ContDiff InnerProductSpace

open Filter MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology

/-! ### Subsection A: 1D Lipschitz Rademacher, FTC, and subcurve reparametrization -/

theorem stieltjesId_measure_eq_volume :
    StieltjesFunction.id.measure = (volume : Measure ℝ) := by
  refine Measure.ext_of_Icc _ _ fun a b _ => ?_
  simp [StieltjesFunction.measure_Icc, StieltjesFunction.id_leftLim, Real.volume_Icc]

theorem monotone_lipschitz_ae_hasDerivAt_and_lintegral {f : ℝ → ℝ} {C : ℝ≥0}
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

theorem lipschitz_ae_differentiableAt {u : ℝ → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) :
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

theorem lipschitz_sub_le_lintegral_deriv {u : ℝ → ℝ} {C : ℝ≥0}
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

theorem lipschitz_abs_sub_le_lintegral_deriv {u : ℝ → ℝ} {C : ℝ≥0}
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

theorem ofLp_sum_cn {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cn n) (k : Fin n) :
    (∑ j ∈ s, f j).ofLp k = ∑ j ∈ s, (f j).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

theorem cn_eq_sum_re_im {n : ℕ} (w : Cn n) :
    w = ∑ j : Fin n,
      (((w.ofLp j).re : ℝ) • EuclideanSpace.single j (1 : ℂ) +
        ((w.ofLp j).im : ℝ) • EuclideanSpace.single j Complex.I) := by
  ext k
  rw [eq_comm, ofLp_sum_cn]
  simp [Finset.sum_add_distrib]

theorem norm_ofLp_le_norm {n : ℕ} (w : Cn n) (j : Fin n) :
    ‖w.ofLp j‖ ≤ ‖w‖ := by
  have heq : w.ofLp j = ⟪EuclideanSpace.single j (1 : ℂ), w⟫_ℂ := by
    simp [PiLp.inner_apply]
  calc ‖w.ofLp j‖ = ‖⟪EuclideanSpace.single j (1 : ℂ), w⟫_ℂ‖ := by rw [heq]
    _ ≤ ‖EuclideanSpace.single j (1 : ℂ)‖ * ‖w‖ := norm_inner_le_norm _ _
    _ = ‖w‖ := by simp

theorem lipschitz_cn_ae_differentiableAt {n : ℕ} {σ : ℝ → Cn n} {C : ℝ≥0}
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

theorem lipschitz_norm_sub_le_lintegral_deriv {n : ℕ} {σ : ℝ → Cn n} {C : ℝ≥0}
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

theorem norm_deriv_le_of_lipschitz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

noncomputable def subCurve {E : Type*} (σ : ℝ → E) (a b : ℝ) (s : ℝ) : E :=
  σ (a + (b - a) * clampUnit s)

theorem subCurve_mem_Icc {a b : ℝ} (hab : a ≤ b) (s : ℝ) :
    a + (b - a) * clampUnit s ∈ Icc a b := by
  have hs := clampUnit_mem_Icc s
  have hba : 0 ≤ b - a := sub_nonneg.mpr hab
  refine ⟨?_, ?_⟩
  · linarith [mul_nonneg hba hs.1]
  · have : (b - a) * clampUnit s ≤ (b - a) * 1 := mul_le_mul_of_nonneg_left hs.2 hba
    linarith

theorem isAdmissibleCurve_subCurve {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

theorem deriv_comp_affine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

theorem gaugeLength_subCurve_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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

theorem gaugeLength_subCurve_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {F : E → E → ℝ}
    (hF0 : ∀ z ∈ Ω, F z 0 ≤ 0)
    (hF_hom : ∀ z ∈ Ω, ∀ (r : ℝ), 0 ≤ r → ∀ v : E, F z (r • v) = r * F z v)
    {σ : ℝ → E} (hmem : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    gaugeLength F (subCurve σ a b) ≤ gaugeLength F σ := by
  rw [gaugeLength_subCurve_eq hF0 hF_hom hmem ha hab hb]
  exact lintegral_mono' (Measure.restrict_mono (Icc_subset_Icc ha hb) le_rfl) le_rfl

theorem gaugeLength_subCurve_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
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


theorem continuousOn_dist_from {α : Type*} [TopologicalSpace α]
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


end CConvexGromov.Standard.WzCollar
