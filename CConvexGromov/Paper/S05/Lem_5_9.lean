import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Cited.NpzCaratheodory
import CConvexGromov.Cited.ApsSupports
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 5.9: Directional power bounds and full curve type

On a smoothly bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 2`), a global directional radius power bound
`dirRadius Ω z v ≤ C * bdist Ω z ^ α` (`C > 0`, `α > 0`) forces Kobayashi balls of fixed radius
`τ > 0` around `x ∈ Ω` to have Euclidean radius `O(bdist Ω x ^ α)`, and hence bounds the D'Angelo
one-type `Δ₁(∂Ω, p)` (singular holomorphic curve germs included) above by `1 / α` at every
`p ∈ ∂Ω`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory MeasureTheory.Measure Set Filter Metric
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

/-! ### Section 1: Kobayashi curve reachability and integral bounds -/

private lemma kobayashi_local_segment {n : ℕ} {Ω : Set (Cn n)} {z u w : Cn n} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball z (2 * r) ⊆ Ω)
    (hu : u ∈ Metric.ball z r) (hw : w ∈ Metric.ball z r) :
    ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω u w σ ∧ gaugeLength (kobayashiRoyden Ω) σ < ⊤ := by
  have hq_ball : ∀ t ∈ Icc (0 : ℝ) 1, Metric.ball (u + t • (w - u)) r ⊆ Ω := by
    intro t ht y hy
    have hconv : u + t • (w - u) ∈ Metric.ball z r := by
      have heq : u + t • (w - u) = (1 - t) • u + t • w := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq]
      exact (convex_ball z r) hu hw (sub_nonneg.mpr ht.2) ht.1 (by ring)
    apply hball
    rw [Metric.mem_ball] at hy hconv ⊢
    calc dist y z ≤ dist y (u + t • (w - u)) + dist (u + t • (w - u)) z := dist_triangle _ _ _
      _ < r + r := add_lt_add hy hconv
      _ = 2 * r := (two_mul r).symm
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, u + t • (w - u) ∈ Ω :=
    fun t ht => hq_ball t ht (Metric.mem_ball_self hr)
  refine ⟨segmentCurve u w, isAdmissibleCurve_segmentCurve hseg, ?_⟩
  have hle : gaugeLength (kobayashiRoyden Ω) (segmentCurve u w) ≤
      ENNReal.ofReal (‖w - u‖ / r) :=
    gaugeLength_segmentCurve_le fun t ht =>
      kobayashiRoyden_le_div_of_ball_subset hr (hq_ball t ⟨ht.1.le, ht.2.le⟩) (w - u)
  exact hle.trans_lt ENNReal.ofReal_lt_top

private lemma kobayashi_exists_finite_curve {n : ℕ} {Ω : Set (Cn n)} (hD : IsDomain Ω)
    {x y : Cn n} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω x y σ ∧ gaugeLength (kobayashiRoyden Ω) σ < ⊤ := by
  have hhom : ∀ z ∈ Ω, ∀ v : Cn n,
      kobayashiRoyden Ω z ((2 : ℝ) • v) ≤ 2 * kobayashiRoyden Ω z v := by
    intro z hz v
    rw [kobayashiRoyden_real_smul hD.isOpen hz 2 v]
    norm_num
  let S : Set (Cn n) := {w ∈ Ω | ∃ σ, IsAdmissibleCurve Ω x w σ ∧
    gaugeLength (kobayashiRoyden Ω) σ < ⊤}
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro w ⟨hwΩ, σ₁, hσ₁, hlen₁⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD.isOpen w hwΩ
    have hr : 0 < ε / 2 := half_pos hε
    have hball2 : Metric.ball w (2 * (ε / 2)) ⊆ Ω := by
      rwa [mul_div_cancel₀ _ two_ne_zero]
    refine ⟨ε / 2, hr, fun w' hw' => ?_⟩
    have hw'_Ω : w' ∈ Ω := hball2 (Metric.ball_subset_ball (by linarith) hw')
    obtain ⟨σ₂, hσ₂, hlen₂⟩ :=
      kobayashi_local_segment hr hball2 (Metric.mem_ball_self hr) hw'
    exact ⟨hw'_Ω, concatCurve σ₁ σ₂, hσ₁.concat hσ₂,
      (gaugeLength_concatCurve_le hhom hσ₁ hσ₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hlen₁, hlen₂⟩)⟩
  have hcompl_open : IsOpen (Ω \ S) := by
    rw [Metric.isOpen_iff]
    rintro w ⟨hwΩ, hwS⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD.isOpen w hwΩ
    have hr : 0 < ε / 2 := half_pos hε
    have hball2 : Metric.ball w (2 * (ε / 2)) ⊆ Ω := by
      rwa [mul_div_cancel₀ _ two_ne_zero]
    refine ⟨ε / 2, hr, fun w' hw' => ?_⟩
    have hw'_Ω : w' ∈ Ω := hball2 (Metric.ball_subset_ball (by linarith) hw')
    refine ⟨hw'_Ω, fun ⟨_, σ₁, hσ₁, hlen₁⟩ => hwS ?_⟩
    obtain ⟨σ₂, hσ₂, hlen₂⟩ :=
      kobayashi_local_segment hr hball2 hw' (Metric.mem_ball_self hr)
    exact ⟨hwΩ, concatCurve σ₁ σ₂, hσ₁.concat hσ₂,
      (gaugeLength_concatCurve_le hhom hσ₁ hσ₂).trans_lt (ENNReal.add_lt_top.mpr ⟨hlen₁, hlen₂⟩)⟩
  have hxS : x ∈ S := by
    refine ⟨hx, fun _ => x, IsAdmissibleCurve.const hx, ?_⟩
    rw [gaugeLength_const_eq_zero (kobayashiRoyden_zero hx).le]
    exact ENNReal.zero_lt_top
  by_contra hyS_not
  have hy_mem : y ∈ Ω \ S := ⟨hy, fun h => hyS_not h.2⟩
  have hsub : Ω ⊆ S ∪ (Ω \ S) := fun z hz => by
    by_cases hzS : z ∈ S
    · exact Or.inl hzS
    · exact Or.inr ⟨hz, hzS⟩
  obtain ⟨z, _, hzS, hz_notS⟩ :=
    hD.isConnected.isPreconnected S (Ω \ S) hS_open hcompl_open hsub ⟨x, hx, hxS⟩ ⟨y, hy, hy_mem⟩
  exact hz_notS.2 hzS

private lemma kobayashi_exists_curve_lt {n : ℕ} {Ω : Set (Cn n)} (hD : IsDomain Ω)
    {x y : Cn n} (hx : x ∈ Ω) (hy : y ∈ Ω) {τ : ℝ} (hτ : 0 < τ)
    (hdist : kobayashiDist Ω x y ≤ τ) :
    ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω x y σ ∧
      gaugeLength (kobayashiRoyden Ω) σ < ENNReal.ofReal (τ + 1) := by
  obtain ⟨σ₀, hσ₀, hfin₀⟩ := kobayashi_exists_finite_curve hD hx hy
  have hne_top : integratedEdist Ω (kobayashiRoyden Ω) x y ≠ ⊤ :=
    ne_top_of_le_ne_top hfin₀.ne (integratedEdist_le_gaugeLength hσ₀)
  have hed_lt : integratedEdist Ω (kobayashiRoyden Ω) x y < ENNReal.ofReal (τ + 1) := by
    rw [← ENNReal.ofReal_toReal hne_top]
    have hto : (integratedEdist Ω (kobayashiRoyden Ω) x y).toReal = kobayashiDist Ω x y := rfl
    rw [hto]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  by_contra! hall
  exact hed_lt.not_ge (le_iInf₂ hall)

private lemma stieltjesId_measure_eq_volume :
    StieltjesFunction.id.measure = (volume : Measure ℝ) := by
  refine Measure.ext_of_Icc _ _ fun a b _ => ?_
  simp [StieltjesFunction.measure_Icc, StieltjesFunction.id_leftLim, Real.volume_Icc]

private lemma monotone_lipschitz_ae_hasDerivAt_and_lintegral {f : ℝ → ℝ} {C : ℝ≥0}
    (hf_mono : Monotone f) (hf_lip : LipschitzWith C f) :
    (∀ᵐ x : ℝ, HasDerivAt f (deriv f x) x) ∧
      ∀ {a b : ℝ}, a ≤ b →
        ∫⁻ x in Icc a b, ENNReal.ofReal (deriv f x) = ENNReal.ofReal (f b - f a) := by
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
        have h2 : x - r ≤ y := by linarith
        have h3 : x - r ≤ x := by linarith
        exact le_min h3 h2
      · have h1 : y - x ≤ r := le_abs_self (y - x)
        have h2 : y ≤ x + r := by linarith
        have h3 : x ≤ x + r := by linarith
        exact max_le h3 h2
    have hK_ball : IsCompact (closedBall x r) := isCompact_closedBall x r
    have hK_Icc : IsCompact (Icc a b) := isCompact_Icc
    have hint_ball : IntegrableOn (fun t => ‖φ t - φ x‖) (closedBall x r) volume := by
      have h1 : IntegrableOn φ (closedBall x r) volume := hφ_loc.integrableOn_isCompact hK_ball
      have h2 : IntegrableOn (fun _ => φ x) (closedBall x r) volume :=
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
      _ ≤ ∫ t in closedBall x r, ‖φ t - φ x‖ :=
          setIntegral_mono_set hint_ball (ae_of_all _ fun _ => norm_nonneg _)
            hsub_ball.eventuallyLE
  refine ⟨?_, ?_⟩
  · filter_upwards [h_ae_rn] with x ⟨hd, _⟩
    rwa [hd.deriv]
  · intro a b _
    have h_congr : ∀ᵐ x : ℝ ∂volume.restrict (Icc a b),
        ENNReal.ofReal (deriv f x) = rnDeriv F₁.measure volume x := by
      refine ae_restrict_of_ae ?_
      filter_upwards [h_ae_rn] with x ⟨hd, hlt⟩
      rw [hd.deriv, ENNReal.ofReal_toReal hlt.ne]
    rw [lintegral_congr_ae h_congr, Measure.setLIntegral_rnDeriv' hF₁_ac measurableSet_Icc,
      StieltjesFunction.measure_Icc]
    change ENNReal.ofReal (f b - Function.leftLim f a) = ENNReal.ofReal (f b - f a)
    rw [hf_leftLim a]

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

private lemma lipschitz_sub_le_of_ae_deriv_le {n : ℕ} {Ω : Set (Cn n)} {σ : ℝ → Cn n}
    {g : ℝ → ℝ} {L : ℝ≥0} (hg_lip : LipschitzWith L g) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {M B : ℝ} (hM : 0 ≤ M) (hB : 0 < B)
    (hlen : gaugeLength (kobayashiRoyden Ω) σ < ENNReal.ofReal B)
    (hbd : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) s →
      deriv g t ≤ M * kobayashiRoyden Ω (σ t) (deriv σ t)) :
    g s - g 0 ≤ M * B := by
  let F : ℝ → ℝ := fun t => g t + (L : ℝ) * t
  have hF_mono : Monotone F := by
    intro x y hxy
    have hdist := hg_lip.dist_le_mul x y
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
      _ ≤ (L : ℝ) * dist x y + (L : ℝ) * dist x y := add_le_add (hg_lip.dist_le_mul x y) le_rfl
      _ = ((L : ℝ) + (L : ℝ)) * dist x y := by ring
  have hF_ftc : ∫⁻ t in Icc (0 : ℝ) s, ENNReal.ofReal (deriv F t) = ENNReal.ofReal (F s - F 0) :=
    (monotone_lipschitz_ae_hasDerivAt_and_lintegral hF_mono hF_lip).2 hs.1
  have h_ae_le : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) s),
      ENNReal.ofReal (deriv F t) ≤
        ENNReal.ofReal M * ENNReal.ofReal (kobayashiRoyden Ω (σ t) (deriv σ t)) +
          ENNReal.ofReal (L : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne volume (0 : ℝ), ae_ne volume s,
      lipschitz_ae_differentiableAt hg_lip, hbd] with t ht0 hts hg_diff ht_bd ht_icc
    have ht_ioo : t ∈ Ioo (0 : ℝ) s :=
      ⟨lt_of_le_of_ne ht_icc.1 ht0.symm, lt_of_le_of_ne ht_icc.2 hts⟩
    have hF_d : deriv F t = deriv g t + (L : ℝ) :=
      (hg_diff.hasDerivAt.add (((hasDerivAt_id t).const_mul (L : ℝ)).congr_deriv (mul_one _))).deriv
    have h_kr_nn : 0 ≤ kobayashiRoyden Ω (σ t) (deriv σ t) :=
      kobayashiRoyden_nonneg Ω (σ t) (deriv σ t)
    rw [hF_d]
    calc ENNReal.ofReal (deriv g t + (L : ℝ))
        ≤ ENNReal.ofReal (M * kobayashiRoyden Ω (σ t) (deriv σ t) + (L : ℝ)) :=
          ENNReal.ofReal_le_ofReal (add_le_add (ht_bd ht_ioo) le_rfl)
      _ = ENNReal.ofReal (M * kobayashiRoyden Ω (σ t) (deriv σ t)) + ENNReal.ofReal (L : ℝ) :=
          ENNReal.ofReal_add (mul_nonneg hM h_kr_nn) (NNReal.coe_nonneg L)
      _ = ENNReal.ofReal M * ENNReal.ofReal (kobayashiRoyden Ω (σ t) (deriv σ t)) +
            ENNReal.ofReal (L : ℝ) := by rw [ENNReal.ofReal_mul hM]
  have h_int_le := lintegral_mono_ae h_ae_le
  rw [hF_ftc, lintegral_add_right _ measurable_const, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Icc, sub_zero] at h_int_le
  have h1 : ∫⁻ t in Icc (0 : ℝ) s,
      ENNReal.ofReal M * ENNReal.ofReal (kobayashiRoyden Ω (σ t) (deriv σ t)) ≤
        ENNReal.ofReal (M * B) := by
    calc ∫⁻ t in Icc (0 : ℝ) s,
          ENNReal.ofReal M * ENNReal.ofReal (kobayashiRoyden Ω (σ t) (deriv σ t))
        ≤ ∫⁻ t in Icc (0 : ℝ) 1,
            ENNReal.ofReal M * ENNReal.ofReal (kobayashiRoyden Ω (σ t) (deriv σ t)) :=
          lintegral_mono_set (Icc_subset_Icc_right hs.2)
      _ = ENNReal.ofReal M * gaugeLength (kobayashiRoyden Ω) σ :=
          lintegral_const_mul' (ENNReal.ofReal M) _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal B :=
          mul_le_mul_of_nonneg_left hlen.le (zero_le : 0 ≤ ENNReal.ofReal M)
      _ = ENNReal.ofReal (M * B) := (ENNReal.ofReal_mul hM).symm
  have h_tot : ENNReal.ofReal (F s - F 0) ≤ ENNReal.ofReal (M * B + (L : ℝ) * s) := by
    calc ENNReal.ofReal (F s - F 0)
        ≤ (∫⁻ t in Icc (0 : ℝ) s,
            ENNReal.ofReal M * ENNReal.ofReal (kobayashiRoyden Ω (σ t) (deriv σ t))) +
            ENNReal.ofReal (L : ℝ) * ENNReal.ofReal s := h_int_le
      _ ≤ ENNReal.ofReal (M * B) + ENNReal.ofReal ((L : ℝ) * s) := by
          rw [← ENNReal.ofReal_mul (NNReal.coe_nonneg L)]
          exact add_le_add h1 le_rfl
      _ = ENNReal.ofReal (M * B + (L : ℝ) * s) :=
          (ENNReal.ofReal_add (mul_nonneg hM hB.le)
            (mul_nonneg (NNReal.coe_nonneg L) hs.1)).symm
  have h_real : F s - F 0 ≤ M * B + (L : ℝ) * s :=
    (ENNReal.ofReal_le_ofReal_iff
      (add_nonneg (mul_nonneg hM hB.le) (mul_nonneg (NNReal.coe_nonneg L) hs.1))).mp h_tot
  dsimp [F] at h_real
  linarith

/-! ### Section 2: Support hyperplane estimates and Part 1 (`lem_5_9_1`) -/

private lemma norm_le_kobayashiRoyden_of_dirPower {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) {C α : ℝ} (hC : 0 < C)
    (hr : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C * bdist Ω z ^ α)
    {z : Cn n} (hz : z ∈ Ω) (v : Cn n) :
    ‖v‖ ≤ 4 * C * bdist Ω z ^ α * kobayashiRoyden Ω z v := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (bdist_nonneg Ω z) α))
      (kobayashiRoyden_nonneg Ω z 0)
  · have hdr_pos : 0 < dirRadius Ω z v := dirRadius_pos hc.isOpen hb hz hv
    have h4dr_pos : 0 < 4 * dirRadius Ω z v := by linarith
    have hnpz := Cited.npz_kobayashi_lower Ω hb hc z hz v hv
    have h1 : ‖v‖ ≤ kobayashiRoyden Ω z v * (4 * dirRadius Ω z v) :=
      (div_le_iff₀ h4dr_pos).mp hnpz
    have h2 : dirRadius Ω z v ≤ C * bdist Ω z ^ α := hr z hz v hv
    have hk_nn : 0 ≤ kobayashiRoyden Ω z v := kobayashiRoyden_nonneg Ω z v
    nlinarith

private lemma hyperplane_kobayashiRoyden_lower {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ}
    (hdisj : ∀ u ∈ Ω, ℓ u ≠ c) {z : Cn n} (hz : z ∈ Ω) (v : Cn n) :
    ‖ℓ v‖ / ‖ℓ z - c‖ ≤ 4 * kobayashiRoyden Ω z v := by
  rcases eq_or_ne (ℓ v) 0 with hℓv0 | hℓv
  · rw [hℓv0, norm_zero, zero_div]
    exact mul_nonneg (by norm_num) (kobayashiRoyden_nonneg Ω z v)
  · have hv : v ≠ 0 := fun hv0 => hℓv (by simp [hv0])
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hℓv_pos : 0 < ‖ℓ v‖ := norm_pos_iff.mpr hℓv
    have hzc_ne : ℓ z - c ≠ 0 := sub_ne_zero.mpr (hdisj z hz)
    have hzc_pos : 0 < ‖ℓ z - c‖ := norm_pos_iff.mpr hzc_ne
    have hdr_le : dirRadius Ω z v ≤ ‖ℓ z - c‖ * ‖v‖ / ‖ℓ v‖ := by
      by_contra! hlt
      let ζ : ℂ := -((ℓ z - c) / ℓ v) * (‖v‖ : ℂ)
      have hζ_norm : ‖ζ‖ = ‖ℓ z - c‖ * ‖v‖ / ‖ℓ v‖ := by
        dsimp [ζ]
        rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
          div_mul_eq_mul_div]
      have hmem : z + (ζ / (‖v‖ : ℂ)) • v ∈ Ω :=
        mem_of_lt_dirRadius (hζ_norm ▸ hlt)
      have hvn_ne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      have hstep : ζ / (‖v‖ : ℂ) = -((ℓ z - c) / ℓ v) := by
        dsimp [ζ]
        exact mul_div_cancel_right₀ _ hvn_ne
      apply hdisj _ hmem
      rw [hstep, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hℓv]
      ring
    have hdr_pos : 0 < dirRadius Ω z v := dirRadius_pos hc.isOpen hb hz hv
    have hnpz := Cited.npz_kobayashi_lower Ω hb hc z hz v hv
    have h1 : ‖v‖ ≤ kobayashiRoyden Ω z v * (4 * dirRadius Ω z v) :=
      (div_le_iff₀ (by positivity)).mp hnpz
    have hk_nn : 0 ≤ kobayashiRoyden Ω z v := kobayashiRoyden_nonneg Ω z v
    have h2 : ‖v‖ ≤ kobayashiRoyden Ω z v * (4 * (‖ℓ z - c‖ * ‖v‖ / ‖ℓ v‖)) :=
      h1.trans (mul_le_mul_of_nonneg_left (by linarith) hk_nn)
    rw [div_le_iff₀ hzc_pos]
    have h3 : ‖ℓ v‖ * ‖v‖ ≤ 4 * kobayashiRoyden Ω z v * ‖ℓ z - c‖ * ‖v‖ := by
      have := mul_le_mul_of_nonneg_right h2 hℓv_pos.le
      calc ‖ℓ v‖ * ‖v‖
          = ‖v‖ * ‖ℓ v‖ := mul_comm _ _
        _ ≤ kobayashiRoyden Ω z v * (4 * (‖ℓ z - c‖ * ‖v‖ / ‖ℓ v‖)) * ‖ℓ v‖ := this
        _ = 4 * kobayashiRoyden Ω z v * ‖ℓ z - c‖ * ‖v‖ := by field_simp [hℓv_pos.ne']
    exact le_of_mul_le_mul_right h3 hv_pos

private lemma opNorm_mul_bdist_le_apply_sub {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ}
    (hdisj : ∀ u ∈ Ω, ℓ u ≠ c) {w : Cn n} (hw : w ∈ Ω) :
    ‖ℓ‖ * bdist Ω w ≤ ‖ℓ w - c‖ := by
  have hbw : 0 < bdist Ω w := bdist_pos_of_isBounded hn hc.isOpen hb hw
  rw [← le_div_iff₀ hbw]
  refine ℓ.opNorm_le_bound (div_nonneg (norm_nonneg _) hbw.le) fun v => ?_
  rcases eq_or_ne (ℓ v) 0 with hℓv0 | hℓv
  · rw [hℓv0, norm_zero]
    positivity
  · have hℓv_pos : 0 < ‖ℓ v‖ := norm_pos_iff.mpr hℓv
    let q : Cn n := w - ((ℓ w - c) / ℓ v) • v
    have hq_notMem : q ∉ Ω := by
      intro hq
      apply hdisj q hq
      dsimp [q]
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓv]
      ring
    have hq_not_ball : q ∉ Metric.ball w (bdist Ω w) :=
      fun hqb => hq_notMem (ball_bdist_subset_of_isOpen hc.isOpen hw hqb)
    have hdist_le : bdist Ω w ≤ dist q w := not_lt.mp (Metric.mem_ball.not.mp hq_not_ball)
    have hdist_eq : dist q w = ‖ℓ w - c‖ / ‖ℓ v‖ * ‖v‖ := by
      dsimp [q]
      rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, norm_div]
    rw [hdist_eq, div_mul_eq_mul_div, le_div_iff₀ hℓv_pos] at hdist_le
    rw [div_mul_eq_mul_div, le_div_iff₀ hbw]
    linarith

private lemma dist_log_le_of_le {m x y : ℝ} (hm : 0 < m) (hx : m ≤ x) (hy : m ≤ y) :
    dist (Real.log x) (Real.log y) ≤ m⁻¹ * dist x y := by
  have haux : ∀ a b : ℝ, m ≤ a → a ≤ b → dist (Real.log a) (Real.log b) ≤ m⁻¹ * dist a b := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have ha_pos : 0 < a := hm.trans_le ha
      have hcd : ContinuousOn Real.log (Icc a b) :=
        Real.continuousOn_log.mono fun z hz => (ha_pos.trans_le hz.1).ne'
      have hd : ∀ z ∈ Ioo a b, HasDerivAt Real.log z⁻¹ z :=
        fun z hz => Real.hasDerivAt_log (ha_pos.trans hz.1).ne'
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope Real.log (·⁻¹) hlt hcd hd
      have hc_pos : 0 < c := ha_pos.trans hc_mem.1
      have hlog_sub : Real.log b - Real.log a = c⁻¹ * (b - a) := by
        have hne : b - a ≠ 0 := sub_ne_zero.mpr hlt.ne'
        exact ((eq_div_iff hne).mp hc_eq).symm
      have hinv_le : c⁻¹ ≤ m⁻¹ := inv_anti₀ hm (ha.trans hc_mem.1.le)
      have hsub_nn : 0 ≤ Real.log b - Real.log a := by
        rw [hlog_sub]
        exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (sub_pos.mpr hlt).le
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsub_nn, Real.dist_eq, abs_sub_comm,
        abs_of_nonneg (sub_pos.mpr hlt).le, hlog_sub]
      exact mul_le_mul_of_nonneg_right hinv_le (sub_pos.mpr hlt).le
  rcases le_total x y with hxy | hyx
  · exact haux x y hx hxy
  · rw [dist_comm (Real.log x), dist_comm x y]
    exact haux y x hy hyx

private lemma hasDerivAt_log_norm_complex {u : ℝ → ℂ} {u' : ℂ} {t : ℝ}
    (hu : HasDerivAt u u' t) (hne : u t ≠ 0) :
    HasDerivAt (fun s => Real.log ‖u s‖)
      (((u t).re * u'.re + (u t).im * u'.im) / ‖u t‖ ^ 2) t ∧
      |((u t).re * u'.re + (u t).im * u'.im) / ‖u t‖ ^ 2| ≤ ‖u'‖ / ‖u t‖ := by
  have hnorm_pos : 0 < ‖u t‖ := norm_pos_iff.mpr hne
  have hsq_eq : ∀ z : ℂ, ‖z‖ ^ 2 = z.re * z.re + z.im * z.im := fun z => by
    rw [Complex.sq_norm, Complex.normSq_apply]
  have hfun_eq : (fun s => Real.log ‖u s‖) =
      fun s => (1 / 2 : ℝ) * Real.log ((u s).re * (u s).re + (u s).im * (u s).im) := by
    ext s
    rw [← hsq_eq (u s), Real.log_pow]
    ring
  have hre : HasDerivAt (fun s => (u s).re) u'.re t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hu
  have him : HasDerivAt (fun s => (u s).im) u'.im t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hu
  have hre2 : HasDerivAt (fun s => (u s).re * (u s).re) (u'.re * (u t).re + (u t).re * u'.re) t :=
    hre.mul hre
  have him2 : HasDerivAt (fun s => (u s).im * (u s).im) (u'.im * (u t).im + (u t).im * u'.im) t :=
    him.mul him
  have hpos_t : (u t).re * (u t).re + (u t).im * (u t).im ≠ 0 := by
    rw [← hsq_eq (u t)]
    exact (sq_pos_of_pos hnorm_pos).ne'
  have hlog : HasDerivAt
      (fun s => (1 / 2 : ℝ) * Real.log ((u s).re * (u s).re + (u s).im * (u s).im))
      ((1 / 2 : ℝ) * (((u'.re * (u t).re + (u t).re * u'.re) +
        (u'.im * (u t).im + (u t).im * u'.im)) /
        ((u t).re * (u t).re + (u t).im * (u t).im))) t :=
    ((hre2.add him2).log hpos_t).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (((u'.re * (u t).re + (u t).re * u'.re) +
      (u'.im * (u t).im + (u t).im * u'.im)) /
      ((u t).re * (u t).re + (u t).im * (u t).im)) =
      ((u t).re * u'.re + (u t).im * u'.im) / ‖u t‖ ^ 2 := by
    rw [← hsq_eq (u t)]
    ring
  refine ⟨hfun_eq ▸ hval ▸ hlog, ?_⟩
  have hcs_sq : ((u t).re * u'.re + (u t).im * u'.im) ^ 2 ≤ (‖u t‖ * ‖u'‖) ^ 2 := by
    rw [mul_pow, hsq_eq (u t), hsq_eq u']
    nlinarith [sq_nonneg ((u t).re * u'.im - (u t).im * u'.re)]
  have hcs : |(u t).re * u'.re + (u t).im * u'.im| ≤ ‖u t‖ * ‖u'‖ := by
    have := sq_le_sq.mp hcs_sq
    rwa [abs_of_nonneg (mul_nonneg hnorm_pos.le (norm_nonneg u'))] at this
  rw [abs_div, abs_of_pos (sq_pos_of_pos hnorm_pos)]
  calc |(u t).re * u'.re + (u t).im * u'.im| / ‖u t‖ ^ 2
      ≤ (‖u t‖ * ‖u'‖) / ‖u t‖ ^ 2 := div_le_div_of_nonneg_right hcs (sq_nonneg _)
    _ = ‖u'‖ / ‖u t‖ := by field_simp [hnorm_pos.ne']

private lemma hyperplane_dist_growth_along_curve {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) {x y : Cn n} {σ : ℝ → Cn n}
    (hσ : IsAdmissibleCurve Ω x y σ) {τ : ℝ} (hτ : 0 < τ)
    (hlen : gaugeLength (kobayashiRoyden Ω) σ < ENNReal.ofReal (τ + 1))
    {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ} (hdisj : ∀ z ∈ Ω, ℓ z ≠ c)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    ‖ℓ (σ s) - c‖ ≤ Real.exp (4 * (τ + 1)) * ‖ℓ x - c‖ := by
  obtain ⟨⟨K, hσ_lip⟩, hσ0, _, hσ_mem⟩ := hσ
  let u : ℝ → ℂ := fun t => ℓ (σ t) - c
  let ν : ℝ → ℝ := fun t => ‖u t‖
  have hu_lip : LipschitzWith (‖ℓ‖₊ * K) u := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
    dsimp [u]
    rw [dist_sub_right]
    exact (ℓ.lipschitzWith.comp hσ_lip).dist_le_mul t₁ t₂
  have hν_lip : LipschitzWith (1 * (‖ℓ‖₊ * K)) ν := lipschitzWith_one_norm.comp hu_lip
  have hIcc_ne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, left_mem_Icc.mpr zero_le_one⟩
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn hIcc_ne hν_lip.continuous.continuousOn
  have hm_pos : 0 < ν t₀ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj (σ t₀) (hσ_mem t₀ ht₀_mem)))
  let u₁ : ℝ → ℂ := fun t => u (clampUnit t)
  let ν₁ : ℝ → ℝ := fun t => ν (clampUnit t)
  let Lν : ℝ≥0 := (1 * (‖ℓ‖₊ * K)) * 1
  have hν₁_lip : LipschitzWith Lν ν₁ := hν_lip.comp lipschitzWith_clampUnit
  let Lφ : ℝ≥0 := Real.toNNReal ((ν t₀)⁻¹ * (Lν : ℝ))
  let φ : ℝ → ℝ := fun t => Real.log (ν₁ t)
  have hφ_lip : LipschitzWith Lφ φ := by
    refine LipschitzWith.of_dist_le_mul fun t₁ t₂ => ?_
    have h1 : ν t₀ ≤ ν₁ t₁ := ht₀_min (clampUnit_mem_Icc t₁)
    have h2 : ν t₀ ≤ ν₁ t₂ := ht₀_min (clampUnit_mem_Icc t₂)
    calc dist (φ t₁) (φ t₂)
        ≤ (ν t₀)⁻¹ * dist (ν₁ t₁) (ν₁ t₂) := dist_log_le_of_le hm_pos h1 h2
      _ ≤ (ν t₀)⁻¹ * ((Lν : ℝ) * dist t₁ t₂) :=
          mul_le_mul_of_nonneg_left (hν₁_lip.dist_le_mul t₁ t₂) (inv_nonneg.mpr hm_pos.le)
      _ = (Lφ : ℝ) * dist t₁ t₂ := by
          rw [show (Lφ : ℝ) = (ν t₀)⁻¹ * (Lν : ℝ) from
            Real.coe_toNNReal _ (mul_nonneg (inv_nonneg.mpr hm_pos.le) (NNReal.coe_nonneg Lν))]
          ring
  have h_ae_bd : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) s →
      deriv φ t ≤ 4 * kobayashiRoyden Ω (σ t) (deriv σ t) := by
    filter_upwards [lipschitz_cnn_ae_differentiableAt hσ_lip] with t hd ht_ioo
    have ht_01 : t ∈ Ioo (0 : ℝ) 1 := ⟨ht_ioo.1, ht_ioo.2.trans_le hs.2⟩
    have ht_icc : t ∈ Icc (0 : ℝ) 1 := ⟨ht_01.1.le, ht_01.2.le⟩
    have hu_deriv : HasDerivAt u (ℓ (deriv σ t)) t := by
      simpa [u] using ((ℓ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt).sub_const c
    have hu₁_eq : u₁ =ᶠ[𝓝 t] u := by
      filter_upwards [Ioo_mem_nhds ht_01.1 ht_01.2] with r hr
      simp [u₁, clampUnit_eq_self ⟨hr.1.le, hr.2.le⟩]
    have hu₁_deriv : HasDerivAt u₁ (ℓ (deriv σ t)) t := hu_deriv.congr_of_eventuallyEq hu₁_eq
    have hu₁_t : u₁ t = u t := by simp [u₁, clampUnit_eq_self ht_icc]
    have hut_ne : u₁ t ≠ 0 := by
      rw [hu₁_t]
      exact sub_ne_zero.mpr (hdisj (σ t) (hσ_mem t ht_icc))
    obtain ⟨hφ_deriv, hφ_bound⟩ := hasDerivAt_log_norm_complex hu₁_deriv hut_ne
    have hφ_eq : φ = fun r => Real.log ‖u₁ r‖ := rfl
    rw [hφ_eq, hφ_deriv.deriv]
    refine (le_abs_self _).trans (hφ_bound.trans ?_)
    rw [hu₁_t]
    exact hyperplane_kobayashiRoyden_lower hb hc hdisj (hσ_mem t ht_icc) (deriv σ t)
  have h_int_s : φ s - φ 0 ≤ 4 * (τ + 1) :=
    lipschitz_sub_le_of_ae_deriv_le hφ_lip hs (by norm_num) (by linarith) hlen h_ae_bd
  have hx_pos : 0 < ‖ℓ x - c‖ := by
    rw [← hσ0]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj (σ 0) (hσ_mem 0 ⟨le_rfl, zero_le_one⟩)))
  have hs_pos : 0 < ‖ℓ (σ s) - c‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj (σ s) (hσ_mem s hs)))
  have hφ_s : φ s = Real.log ‖ℓ (σ s) - c‖ := by
    simp [φ, ν₁, ν, u, clampUnit_eq_self hs]
  have hφ_0 : φ 0 = Real.log ‖ℓ x - c‖ := by
    simp [φ, ν₁, ν, u, clampUnit, hσ0]
  have hlog_le : Real.log ‖ℓ (σ s) - c‖ ≤ 4 * (τ + 1) + Real.log ‖ℓ x - c‖ := by
    rw [hφ_s, hφ_0] at h_int_s
    linarith
  calc ‖ℓ (σ s) - c‖
      = Real.exp (Real.log ‖ℓ (σ s) - c‖) := (Real.exp_log hs_pos).symm
    _ ≤ Real.exp (4 * (τ + 1) + Real.log ‖ℓ x - c‖) := Real.exp_le_exp.mpr hlog_le
    _ = Real.exp (4 * (τ + 1)) * ‖ℓ x - c‖ := by rw [Real.exp_add, Real.exp_log hx_pos]

/-- First part of Lemma 5.9 (Euclidean diameter bound on Kobayashi balls of fixed radius): for each
`τ > 0` there is `Cτ > 0` (depending only on `Ω, C, α, τ`, chosen before `x, y ∈ Ω`) such that
`kobayashiDist Ω x y ≤ τ` implies `‖x - y‖ ≤ Cτ * bdist Ω x ^ α`. -/
theorem lem_5_9_1 {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) (C α : ℝ) (hC : 0 < C) (hα : 0 < α)
    (hr : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C * bdist Ω z ^ α) :
    ∀ τ : ℝ, 0 < τ → ∃ Cτ : ℝ, 0 < Cτ ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
      kobayashiDist Ω x y ≤ τ → ‖x - y‖ ≤ Cτ * bdist Ω x ^ α := by
  let _ := hs
  have hn1 : 1 ≤ n := by omega
  intro τ hτ
  let Cτ : ℝ := 4 * C * Real.exp (4 * α * (τ + 1)) * (τ + 1)
  refine ⟨Cτ, by positivity, fun x hx y hy hkob => ?_⟩
  rcases eq_or_ne x y with rfl | hxy
  · rw [sub_self, norm_zero]
    exact mul_nonneg (by positivity) (Real.rpow_nonneg (bdist_nonneg Ω x) α)
  · obtain ⟨σ, hσ, hlen⟩ := kobayashi_exists_curve_lt hc.isDomain hx hy hτ hkob
    have hfr_ne : (frontier Ω).Nonempty :=
      frontier_nonempty_of_isBounded_isDomain hn1 hb hc.isDomain
    obtain ⟨p, hp_fr, hp_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
    have hxp_norm : ‖x - p‖ = bdist Ω x := by
      rw [bdist, hp_dist, dist_eq_norm]
    obtain ⟨ℓ, hsupp⟩ := (Cited.cconvex_hasComplexSupports Ω hb hc).exists_at hp_fr
    have hℓ_pos : 0 < ‖ℓ‖ := norm_pos_iff.mpr hsupp.ne_zero
    have hdisj : ∀ u ∈ Ω, ℓ u ≠ ℓ p := fun u hu => hsupp.apply_ne_of_mem hu
    have h_bdist_curve : ∀ s ∈ Icc (0 : ℝ) 1,
        bdist Ω (σ s) ≤ Real.exp (4 * (τ + 1)) * bdist Ω x := by
      intro s hs
      have hlo : ‖ℓ‖ * bdist Ω (σ s) ≤ ‖ℓ (σ s) - ℓ p‖ :=
        opNorm_mul_bdist_le_apply_sub hn1 hb hc hdisj (hσ.2.2.2 s hs)
      have hgrowth : ‖ℓ (σ s) - ℓ p‖ ≤ Real.exp (4 * (τ + 1)) * ‖ℓ x - ℓ p‖ :=
        hyperplane_dist_growth_along_curve hb hc hσ hτ hlen hdisj hs
      have hup : ‖ℓ x - ℓ p‖ ≤ ‖ℓ‖ * bdist Ω x := by
        calc ‖ℓ x - ℓ p‖ = ‖ℓ (x - p)‖ := by rw [map_sub]
          _ ≤ ‖ℓ‖ * ‖x - p‖ := ℓ.le_opNorm (x - p)
          _ = ‖ℓ‖ * bdist Ω x := by rw [hxp_norm]
      have hcomb : ‖ℓ‖ * bdist Ω (σ s) ≤ ‖ℓ‖ * (Real.exp (4 * (τ + 1)) * bdist Ω x) := by
        calc ‖ℓ‖ * bdist Ω (σ s)
            ≤ ‖ℓ (σ s) - ℓ p‖ := hlo
          _ ≤ Real.exp (4 * (τ + 1)) * ‖ℓ x - ℓ p‖ := hgrowth
          _ ≤ Real.exp (4 * (τ + 1)) * (‖ℓ‖ * bdist Ω x) :=
              mul_le_mul_of_nonneg_left hup (Real.exp_nonneg _)
          _ = ‖ℓ‖ * (Real.exp (4 * (τ + 1)) * bdist Ω x) := by ring
      exact le_of_mul_le_mul_left hcomb hℓ_pos
    obtain ⟨⟨K, hσ_lip⟩, hσ0, hσ1, hσ_mem⟩ := hσ
    let w : Cn n := y - x
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
    let Λ : Cn n →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ w).restrictScalars ℝ)
    let ψ : ℝ → ℝ := fun t => Λ (σ t)
    have hψ_lip : LipschitzWith (‖Λ‖₊ * K) ψ := Λ.lipschitzWith.comp hσ_lip
    let M : ℝ := ‖w‖ * (4 * C * Real.exp (4 * α * (τ + 1)) * bdist Ω x ^ α)
    have hM_nn : 0 ≤ M :=
      mul_nonneg hw_pos.le (mul_nonneg (by positivity) (Real.rpow_nonneg (bdist_nonneg Ω x) α))
    have h_ae_ψ : ∀ᵐ t ∂volume, t ∈ Ioo (0 : ℝ) 1 →
        deriv ψ t ≤ M * kobayashiRoyden Ω (σ t) (deriv σ t) := by
      filter_upwards [lipschitz_cnn_ae_differentiableAt hσ_lip] with t hd ht_ioo
      have ht : t ∈ Icc (0 : ℝ) 1 := ⟨ht_ioo.1.le, ht_ioo.2.le⟩
      have hψ_d : HasDerivAt ψ (Λ (deriv σ t)) t :=
        Λ.hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
      rw [hψ_d.deriv]
      have hΛ_le : |Λ (deriv σ t)| ≤ ‖w‖ * ‖deriv σ t‖ := by
        dsimp [Λ]
        exact (Complex.abs_re_le_norm _).trans (norm_inner_le_norm w (deriv σ t))
      have hv_le : ‖deriv σ t‖ ≤
          4 * C * bdist Ω (σ t) ^ α * kobayashiRoyden Ω (σ t) (deriv σ t) :=
        norm_le_kobayashiRoyden_of_dirPower hb hc hC hr (hσ_mem t ht) (deriv σ t)
      have hrpow_le : bdist Ω (σ t) ^ α ≤ Real.exp (4 * α * (τ + 1)) * bdist Ω x ^ α := by
        calc bdist Ω (σ t) ^ α
            ≤ (Real.exp (4 * (τ + 1)) * bdist Ω x) ^ α :=
              Real.rpow_le_rpow (bdist_nonneg Ω (σ t)) (h_bdist_curve t ht) hα.le
          _ = Real.exp (4 * (τ + 1)) ^ α * bdist Ω x ^ α :=
              Real.mul_rpow (Real.exp_nonneg _) (bdist_nonneg Ω x)
          _ = Real.exp (4 * α * (τ + 1)) * bdist Ω x ^ α := by
              rw [← Real.exp_mul]
              ring_nf
      have hk_nn : 0 ≤ kobayashiRoyden Ω (σ t) (deriv σ t) :=
        kobayashiRoyden_nonneg Ω (σ t) (deriv σ t)
      calc Λ (deriv σ t)
          ≤ |Λ (deriv σ t)| := le_abs_self _
        _ ≤ ‖w‖ * ‖deriv σ t‖ := hΛ_le
        _ ≤ ‖w‖ * (4 * C * bdist Ω (σ t) ^ α * kobayashiRoyden Ω (σ t) (deriv σ t)) :=
            mul_le_mul_of_nonneg_left hv_le hw_pos.le
        _ ≤ ‖w‖ * (4 * C * (Real.exp (4 * α * (τ + 1)) * bdist Ω x ^ α) *
              kobayashiRoyden Ω (σ t) (deriv σ t)) := by
            gcongr
        _ = M * kobayashiRoyden Ω (σ t) (deriv σ t) := by dsimp [M]; ring
    have h_sub_le : ψ 1 - ψ 0 ≤ M * (τ + 1) :=
      lipschitz_sub_le_of_ae_deriv_le hψ_lip ⟨zero_le_one, le_rfl⟩ hM_nn (by linarith) hlen h_ae_ψ
    have hψ_diff : ψ 1 - ψ 0 = ‖w‖ ^ 2 := by
      change Λ (σ 1) - Λ (σ 0) = ‖w‖ ^ 2
      rw [hσ1, hσ0, ← map_sub]
      dsimp [Λ, w]
      simp [← RCLike.re_eq_complex_re]
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hw_sq_le : ‖w‖ * ‖w‖ ≤ ‖w‖ * (Cτ * bdist Ω x ^ α) := by
      calc ‖w‖ * ‖w‖
          = ‖w‖ ^ 2 := (sq ‖w‖).symm
        _ = ψ 1 - ψ 0 := hψ_diff.symm
        _ ≤ M * (τ + 1) := h_sub_le
        _ = ‖w‖ * (Cτ * bdist Ω x ^ α) := by dsimp [M, Cτ]; ring
    rw [norm_sub_rev]
    exact le_of_mul_le_mul_left hw_sq_le hw_pos

/-! ### Section 3: Taylor vanishing bound, perturbed holomorphic discs, and Part 2 (`lem_5_9_2`) -/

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

private lemma kobayashiDist_disc_half_le_one {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    {f : ℂ → Cn n} (hf_cd : ContDiffOn ℝ 1 (fun t : ℝ => f ((t : ℂ) / 2)) (Icc (0 : ℝ) 1))
    (hf_diff : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf_maps : MapsTo f (Metric.ball 0 1) Ω) :
    kobayashiDist Ω (f 0) (f (1 / 2)) ≤ 1 := by
  let σ₀ : ℝ → Cn n := fun t => f ((t : ℂ) / 2)
  obtain ⟨K, hK⟩ := hf_cd.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 1) isCompact_Icc
  have hhalf_ball : ∀ t ∈ Icc (0 : ℝ) 1, ((t : ℂ) / 2) ∈ Metric.ball (0 : ℂ) 1 := by
    intro t ht
    rw [mem_ball_zero_iff, norm_div, Complex.norm_real, Real.norm_of_nonneg ht.1]
    norm_num
    linarith [ht.2]
  have hσ_adm : IsAdmissibleCurve Ω (f 0) (f (1 / 2)) (fun t => σ₀ (clampUnit t)) :=
    isAdmissibleCurve_comp_clampUnit hK (by simp [σ₀]) (by simp [σ₀])
      fun t ht => hf_maps (hhalf_ball t ht)
  refine integratedDist_le_of_isAdmissibleCurve hσ_adm zero_le_one ?_
  rw [gaugeLength_comp_clampUnit]
  unfold gaugeLength
  have hae : ∀ᵐ t ∂(volume.restrict (Icc (0 : ℝ) 1)),
      ENNReal.ofReal (kobayashiRoyden Ω (σ₀ t) (deriv σ₀ t)) ≤ ENNReal.ofReal 1 := by
    rw [ae_restrict_iff' measurableSet_Icc]
    refine Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal ?_
    let ζ : ℂ := (t : ℂ) / 2
    have hζ_mem : ζ ∈ Metric.ball (0 : ℂ) 1 := hhalf_ball t ht
    have hζ_norm : ‖ζ‖ = t / 2 := by
      dsimp [ζ]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht.1]
      norm_num
    have hζ_lt : ‖ζ‖ < 1 := mem_ball_zero_iff.mp hζ_mem
    have hf_at : DifferentiableAt ℂ f ζ :=
      hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ_mem)
    let L_half : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight ((1 / 2 : ℝ) : ℂ)
    have hσ₀_eq : σ₀ = f ∘ L_half := by
      funext s
      dsimp [σ₀, L_half]
      congr 1
      push_cast
      ring
    have hL_t : L_half t = ζ := by
      dsimp [L_half, ζ]
      push_cast
      ring
    have hσ₀_deriv : HasDerivAt σ₀ (((1 / 2 : ℝ) : ℂ) • deriv f ζ) t := by
      rw [hσ₀_eq]
      have hf_fderivR : HasFDerivAt f
          (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv f ζ)).restrictScalars ℝ) (L_half t) := by
        rw [hL_t]
        exact hf_at.hasDerivAt.hasFDerivAt.restrictScalars ℝ
      have hcomp := hf_fderivR.comp_hasDerivAt t (L_half.hasFDerivAt (x := t)).hasDerivAt
      have hderiv_val :
          (((ContinuousLinearMap.id ℂ ℂ).smulRight (deriv f ζ)).restrictScalars ℝ) (L_half 1) =
            ((1 / 2 : ℝ) : ℂ) • deriv f ζ := by
        simp [L_half]
      exact hderiv_val ▸ hcomp
    rw [hσ₀_deriv.deriv, kobayashiRoyden_smul hc.isOpen (hf_maps hζ_mem)]
    have hdisc := kobayashiRoyden_holomorphic_disc_le hf_diff hf_maps hζ_lt
    have hhalf_norm : ‖((1 / 2 : ℝ) : ℂ)‖ = 1 / 2 := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    rw [hhalf_norm]
    have hden_ge : 3 / 4 ≤ 1 - ‖ζ‖ ^ 2 := by
      rw [hζ_norm]
      nlinarith [ht.1, ht.2]
    calc (1 / 2 : ℝ) * kobayashiRoyden Ω (f ζ) (deriv f ζ)
        ≤ (1 / 2) * (1 / (1 - ‖ζ‖ ^ 2)) := mul_le_mul_of_nonneg_left hdisc (by norm_num)
      _ ≤ (1 / 2) * (1 / (3 / 4)) := by gcongr
      _ ≤ 1 := by norm_num
  calc ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (kobayashiRoyden Ω (σ₀ t) (deriv σ₀ t))
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal 1 := lintegral_mono_ae hae
    _ = ENNReal.ofReal 1 := by simp [Real.volume_Icc]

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
    {ρ : Cn n → ℝ} {γ : ℂ → Cn n} {N : ℕ} {b δ₁ δ₂ δ₃ C₂ D R : ℝ}
    (hV_open : IsOpen V) (hρ_cdV : ContDiffOn ℝ ∞ ρ V) (hρ_iff : ∀ x ∈ V, x ∈ Ω ↔ ρ x < 0)
    (hν_norm : ‖ν‖ = 1) (hball_V : Metric.ball p δ₂ ⊆ V)
    (hball_df : ∀ z ∈ Metric.ball p δ₂, fderiv ℝ ρ z ν < -b / 2)
    (hC₂_nn : 0 ≤ C₂) (hC₂_taylor : ∀ w : ℂ, ‖w‖ ≤ δ₁ → |(ρ ∘ γ) w| ≤ C₂ * ‖w‖ ^ N)
    (hγ_an : ∀ w : ℂ, ‖w‖ < δ₃ → AnalyticAt ℂ γ w)
    (hγ_ball : ∀ w : ℂ, ‖w‖ < δ₃ → γ w ∈ Metric.ball p (δ₂ / 2))
    (hD_pos : 0 < D) (hCD_neg : C₂ - b * D / 2 < 0)
    (hR_pos : 0 < R) (hR_le_δ₁ : R ≤ δ₁) (hR_lt_δ₃ : R < δ₃) (hDRN_lt : D * R ^ N < δ₂ / 2) :
    let f_R : ℂ → Cn n := fun ζ => γ ((R : ℂ) * ζ) + ((D * R ^ N : ℝ) : ℂ) • ν
    ContDiffOn ℝ 1 (fun t : ℝ => f_R ((t : ℂ) / 2)) (Icc (0 : ℝ) 1) ∧
      DifferentiableOn ℂ f_R (Metric.ball 0 1) ∧
      MapsTo f_R (Metric.ball 0 1) Ω := by
  intro f_R
  have hT_pos : 0 < D * R ^ N := mul_pos hD_pos (pow_pos hR_pos N)
  refine ⟨?_, ?_, ?_⟩
  · have hγ_cdOn : ContDiffOn ℝ 1 γ (Metric.ball 0 δ₃) := by
      intro z hz
      have hz_an : AnalyticAt ℂ γ z := hγ_an z (mem_ball_zero_iff.mp hz)
      exact (((hz_an.restrictScalars (𝕜 := ℝ)).contDiffAt).of_le le_top).contDiffWithinAt
    have hin_cd : ContDiff ℝ 1 (fun t : ℝ => (R : ℂ) * ((t : ℂ) / 2)) :=
      contDiff_const.mul (Complex.ofRealCLM.contDiff.div_const 2)
    have hin_maps : MapsTo (fun t : ℝ => (R : ℂ) * ((t : ℂ) / 2))
        (Icc (0 : ℝ) 1) (Metric.ball 0 δ₃) := by
      intro t ht
      rw [mem_ball_zero_iff, norm_mul, norm_div, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg hR_pos.le, Real.norm_of_nonneg ht.1]
      norm_num
      nlinarith [ht.2]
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

/-- Second part of Lemma 5.9 (D'Angelo one-type upper bound): under the global directional power
bound `dirRadius Ω z v ≤ C * bdist Ω z ^ α` (`C > 0`, `α > 0`), every boundary point
`p ∈ frontier Ω` satisfies `oneType Ω p ≤ ENNReal.ofReal (1 / α)`. -/
theorem lem_5_9_2 {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) (C α : ℝ) (hC : 0 < C) (hα : 0 < α)
    (hr : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C * bdist Ω z ^ α) :
    ∀ p ∈ frontier Ω, oneType Ω p ≤ ENNReal.ofReal (1 / α) := by
  obtain ⟨C₁, hC₁_pos, hC₁_kob⟩ := lem_5_9_1 hn Ω hb hc hs C α hC hα hr 1 zero_lt_one
  intro p hp
  obtain ⟨ρ, hρ⟩ := hs p hp
  refine (oneType_le_oneTypeWith hρ).trans (oneTypeWith_le_iff.mpr fun γ hγ => ?_)
  by_contra! hgt
  obtain ⟨m, hm_pos, hm_eq⟩ := hγ.exists_pos_analyticOrderAt
  obtain ⟨N, hN_pos, hmNα, hN_van⟩ :=
    exists_vanishing_gt_of_lt_contactRatio hp hρ hγ hm_pos hm_eq hα hgt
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
  obtain ⟨D₀, hD₀_def⟩ : ∃ D₀ : ℝ, D₀ = 2 * C₂ / b + 1 := ⟨_, rfl⟩
  have hD_pos : 0 < D₀ := by
    rw [hD₀_def]
    have : 0 ≤ 2 * C₂ / b := div_nonneg (by linarith) hb_pos.le
    linarith
  have hCD_neg : C₂ - b * D₀ / 2 < 0 := by
    rw [hD₀_def]
    have : b * (2 * C₂ / b + 1) = 2 * C₂ + b := by field_simp [hb_pos.ne']
    linarith
  obtain ⟨c₃, hc₃_def⟩ : ∃ c₃ : ℝ, c₃ = ‖h 0‖ / (2 * (2 : ℝ) ^ m) := ⟨_, rfl⟩
  have hc₃_pos : 0 < c₃ := by rw [hc₃_def]; exact div_pos hh0_pos (by positivity)
  have hexp_pos : 0 < (N : ℝ) * α - (m : ℝ) := sub_pos.mpr hmNα
  obtain ⟨R₁, hR₁_def⟩ : ∃ R₁ : ℝ,
      R₁ = min 1 (min δ₁ (min (δ₃ / 2) ((δ₂ / (2 * D₀)) ^ (1 / (N : ℝ))))) :=
    ⟨_, rfl⟩
  have hR₁_pos : 0 < R₁ := by
    rw [hR₁_def]
    refine lt_min zero_lt_one (lt_min hδ₁_pos (lt_min (half_pos hδ₃_pos) ?_))
    exact Real.rpow_pos_of_pos (div_pos hδ₂_pos (mul_pos two_pos hD_pos)) _
  obtain ⟨R₂, hR₂_def⟩ : ∃ R₂ : ℝ,
      R₂ = (c₃ / (2 * C₁ * D₀ ^ α)) ^ (1 / ((N : ℝ) * α - (m : ℝ))) := ⟨_, rfl⟩
  have hR₂_pos : 0 < R₂ := by
    rw [hR₂_def]
    exact Real.rpow_pos_of_pos
      (div_pos hc₃_pos (mul_pos (by positivity) (Real.rpow_pos_of_pos hD_pos α))) _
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
  have hDRN_lt : D₀ * R ^ N < δ₂ / 2 := by
    have hR_pow_lt : R < (δ₂ / (2 * D₀)) ^ (1 / (N : ℝ)) := by
      have := hR_lt_R₁
      rw [hR₁_def] at this
      exact this.trans_le ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
    have hN_pos_R : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    have hrpow : R ^ (N : ℝ) < δ₂ / (2 * D₀) := by
      calc R ^ (N : ℝ)
          < ((δ₂ / (2 * D₀)) ^ (1 / (N : ℝ))) ^ (N : ℝ) :=
            Real.rpow_lt_rpow hR_pos.le hR_pow_lt hN_pos_R
        _ = (δ₂ / (2 * D₀)) ^ ((1 : ℝ)) := by
            rw [← Real.rpow_mul (div_nonneg hδ₂_pos.le (mul_nonneg zero_le_two hD_pos.le))]
            congr 1
            field_simp [hN_pos_R.ne']
        _ = δ₂ / (2 * D₀) := Real.rpow_one _
    rw [Real.rpow_natCast] at hrpow
    have hmul := mul_lt_mul_of_pos_left hrpow hD_pos
    have heq : D₀ * (δ₂ / (2 * D₀)) = δ₂ / 2 := by
      field_simp [hD_pos.ne']
    rwa [heq] at hmul
  obtain ⟨hf_cd, hf_diff, hf_maps⟩ := perturbed_disc_holomorphic_into
    hV_open hρ_cdV hρ_iff hν_norm hball_V hball_df hC₂_nn hC₂_taylor
    (fun w hw => (hball_δ₃ (by simpa [dist_zero_right] using hw)).1)
    (fun w hw => (hball_δ₃ (by simpa [dist_zero_right] using hw)).2.1)
    hD_pos hCD_neg hR_pos hR_le_δ₁ hR_lt_δ₃ hDRN_lt
  let f_R : ℂ → Cn n := fun ζ => γ ((R : ℂ) * ζ) + ((D₀ * R ^ N : ℝ) : ℂ) • ν
  have hx_Ω : f_R 0 ∈ Ω := hf_maps (Metric.mem_ball_self zero_lt_one)
  have hy_Ω : f_R (1 / 2) ∈ Ω := hf_maps (by rw [mem_ball_zero_iff]; norm_num)
  have hkob_le : kobayashiDist Ω (f_R 0) (f_R (1 / 2)) ≤ 1 :=
    kobayashiDist_disc_half_le_one hc hf_cd hf_diff hf_maps
  have hT_pos : 0 < D₀ * R ^ N := mul_pos hD_pos (pow_pos hR_pos N)
  have hxy_upper : ‖f_R 0 - f_R (1 / 2)‖ ≤ C₁ * D₀ ^ α * R ^ ((N : ℝ) * α) := by
    have hbdist_le : bdist Ω (f_R 0) ≤ D₀ * R ^ N := by
      have hx_eq : f_R 0 = p + ((D₀ * R ^ N : ℝ) : ℂ) • ν := by simp [f_R, hγ.2.1]
      calc bdist Ω (f_R 0) ≤ dist (f_R 0) p := bdist_le_dist_of_mem_frontier (f_R 0) hp
        _ = D₀ * R ^ N := by
            rw [hx_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
              Real.norm_of_nonneg hT_pos.le, hν_norm, mul_one]
    calc ‖f_R 0 - f_R (1 / 2)‖
        ≤ C₁ * bdist Ω (f_R 0) ^ α := hC₁_kob _ hx_Ω _ hy_Ω hkob_le
      _ ≤ C₁ * (D₀ * R ^ N) ^ α :=
          mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow (bdist_nonneg Ω _) hbdist_le hα.le) hC₁_pos.le
      _ = C₁ * D₀ ^ α * R ^ ((N : ℝ) * α) := by
          rw [Real.mul_rpow hD_pos.le (pow_nonneg hR_pos.le N), ← Real.rpow_natCast R N,
            ← Real.rpow_mul hR_pos.le]
          ring
  have hxy_lower : c₃ * R ^ (m : ℝ) ≤ ‖f_R 0 - f_R (1 / 2)‖ := by
    have hsub_eq : f_R (1 / 2) - f_R 0 = γ ((R : ℂ) / 2) - p := by
      dsimp [f_R]
      rw [mul_zero, hγ.2.1, mul_one_div]
      abel
    have hR2_δ₃ : dist ((R : ℂ) / 2) 0 < δ₃ := by
      rw [dist_zero_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
      norm_num
      linarith
    obtain ⟨hfac_R2, hh_R2⟩ := (hball_δ₃ hR2_δ₃).2.2
    rw [norm_sub_rev, hsub_eq, hfac_R2, norm_smul, norm_pow, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hR_pos.le]
    norm_num
    rw [div_pow]
    calc c₃ * R ^ m
        = R ^ m / (2 : ℝ) ^ m * (‖h 0‖ / 2) := by rw [hc₃_def]; ring
      _ ≤ R ^ m / (2 : ℝ) ^ m * ‖h ((R : ℂ) / 2)‖ :=
          mul_le_mul_of_nonneg_left hh_R2 (by positivity)
  have h_ineq : c₃ * R ^ (m : ℝ) ≤ C₁ * D₀ ^ α * R ^ ((N : ℝ) * α) :=
    hxy_lower.trans hxy_upper
  have hCD_pos : 0 < C₁ * D₀ ^ α := mul_pos hC₁_pos (Real.rpow_pos_of_pos hD_pos α)
  have hRm_pos : 0 < R ^ (m : ℝ) := Real.rpow_pos_of_pos hR_pos (m : ℝ)
  have hrpow_split : R ^ ((N : ℝ) * α) = R ^ (m : ℝ) * R ^ ((N : ℝ) * α - (m : ℝ)) := by
    rw [← Real.rpow_add hR_pos]
    ring_nf
  have h_div_le : c₃ / (C₁ * D₀ ^ α) ≤ R ^ ((N : ℝ) * α - (m : ℝ)) := by
    rw [div_le_iff₀ hCD_pos]
    have hmul : R ^ (m : ℝ) * c₃ ≤ R ^ (m : ℝ) * (C₁ * D₀ ^ α * R ^ ((N : ℝ) * α - (m : ℝ))) := by
      calc R ^ (m : ℝ) * c₃ = c₃ * R ^ (m : ℝ) := mul_comm _ _
        _ ≤ C₁ * D₀ ^ α * R ^ ((N : ℝ) * α) := h_ineq
        _ = R ^ (m : ℝ) * (C₁ * D₀ ^ α * R ^ ((N : ℝ) * α - (m : ℝ))) := by
            rw [hrpow_split]; ring
    linarith [le_of_mul_le_mul_left hmul hRm_pos]
  have h_rpow_lt : R ^ ((N : ℝ) * α - (m : ℝ)) < c₃ / (2 * C₁ * D₀ ^ α) := by
    calc R ^ ((N : ℝ) * α - (m : ℝ))
        < R₂ ^ ((N : ℝ) * α - (m : ℝ)) :=
          Real.rpow_lt_rpow hR_pos.le hR_lt_R₂ hexp_pos
      _ = (c₃ / (2 * C₁ * D₀ ^ α)) ^ ((1 : ℝ)) := by
          rw [hR₂_def, ← Real.rpow_mul (div_nonneg hc₃_pos.le (by positivity))]
          congr 1
          field_simp [hexp_pos.ne']
      _ = c₃ / (2 * C₁ * D₀ ^ α) := Real.rpow_one _
  have hhalf_lt : c₃ / (2 * C₁ * D₀ ^ α) < c₃ / (C₁ * D₀ ^ α) := by
    have h1 : C₁ * D₀ ^ α < 2 * C₁ * D₀ ^ α := by linarith
    exact div_lt_div_of_pos_left hc₃_pos hCD_pos h1
  linarith

/-- `[lem:full-curve-type]` **Lemma 5.9** (Directional power bounds and full curve type). Let
`Ω ⋐ ℂⁿ`, `n ≥ 2`, be a bounded `ℂ`-convex domain with `C^∞` boundary (`HasSmoothBoundary Ω`).
Suppose that `dirRadius Ω z v ≤ C * bdist Ω z ^ α` for all `z ∈ Ω` and `v ≠ 0`, for some `C > 0`
and `α > 0`. Then:
1. For each `τ > 0` there exists `Cτ > 0` (chosen before `x, y ∈ Ω`) such that for all `x, y ∈ Ω`,
 `kobayashiDist Ω x y ≤ τ → ‖x - y‖ ≤ Cτ * bdist Ω x ^ α`; and
2. For every `p ∈ frontier Ω`, `oneType Ω p ≤ ENNReal.ofReal (1 / α)`. -/
theorem lem_5_9 {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) (C α : ℝ) (hC : 0 < C) (hα : 0 < α)
    (hr : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C * bdist Ω z ^ α) :
    (∀ τ : ℝ, 0 < τ → ∃ Cτ : ℝ, 0 < Cτ ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
      kobayashiDist Ω x y ≤ τ → ‖x - y‖ ≤ Cτ * bdist Ω x ^ α) ∧
    (∀ p ∈ frontier Ω, oneType Ω p ≤ ENNReal.ofReal (1 / α)) :=
  ⟨lem_5_9_1 hn Ω hb hc hs C α hC hα hr, lem_5_9_2 hn Ω hb hc hs C α hC hα hr⟩

end CConvexGromov.Paper
