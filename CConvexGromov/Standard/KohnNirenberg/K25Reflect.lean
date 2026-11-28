import CConvexGromov.Standard.KohnNirenberg.K1Defs
import CConvexGromov.Foundations.API.Sobolev

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The reflection in a hyperplane (helper for node 18.27.25)

For a real unit vector `e` and `b ∈ ℝ`, `R = halfReflect e b : y ↦ y - 2(⟨y,e⟩ - b) e`.

* `reflLin e`: the linear reflection `y ↦ y - 2⟨y,e⟩ e` as a linear isometry equivalence;
 `halfReflect e b y = reflLin e y + (2b) e`.
* `R` is an involution, `⟨R y, e⟩ = 2b - ⟨y, e⟩`, `R` is measure preserving.
* `compL2 R w =ᵐ w ∘ R`, `‖compL2 R w‖ = ‖w‖`, `∫ f ∘ R = ∫ f`.
* `fourier_compL2_halfReflect`: `𝓕(w ∘ R)(ξ) = c(ξ) 𝓕w(R₀ ξ)` with `|c| = 1`;
 `tanNormSq_compL2_halfReflect`: `|||w ∘ R|||_s = |||w|||_s`.
* `volume_hyperplane`: the hyperplane `{⟨y,e⟩ = b}` is a null set.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform Filter Topology
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap

variable {n : ℕ}

lemma k25_inner_self {e : Cn n} (he : ‖e‖ = 1) : inner ℝ e e = (1 : ℝ) := by
  rw [real_inner_self_eq_norm_sq, he]; norm_num

/-- The linear reflection `y ↦ y - 2⟨y, e⟩ e` (for `‖e‖ = 1`). -/
noncomputable def reflLin (e : Cn n) : Cn n ≃ₗᵢ[ℝ] Cn n :=
  (ℝ ∙ e).reflection.trans (LinearIsometryEquiv.neg ℝ)

lemma reflLin_apply {e : Cn n} (he : ‖e‖ = 1) (y : Cn n) :
    reflLin e y = y - (2 * inner ℝ y e) • e := by
  simp only [reflLin, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.coe_neg,
    Submodule.reflection_singleton_apply, he]
  rw [real_inner_comm]
  simp only [RCLike.ofReal_real_eq_id, id_eq, one_pow, div_one, neg_sub]
  rw [two_smul, two_mul, add_smul]

lemma inner_reflLin {e : Cn n} (he : ‖e‖ = 1) (y : Cn n) :
    inner ℝ (reflLin e y) e = -inner ℝ y e := by
  rw [reflLin_apply he, inner_sub_left, inner_smul_left, k25_inner_self he]
  simp only [RCLike.conj_to_real]
  ring

lemma reflLin_e {e : Cn n} (he : ‖e‖ = 1) : reflLin e e = -e := by
  rw [reflLin_apply he, k25_inner_self he]
  module

lemma reflLin_of_perp {e : Cn n} (he : ‖e‖ = 1) {v : Cn n} (hv : inner ℝ v e = 0) :
    reflLin e v = v := by
  rw [reflLin_apply he, hv]
  simp

lemma halfReflect_eq {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) (y : Cn n) :
    halfReflect e b y = reflLin e y + (2 * b) • e := by
  rw [halfReflect, reflLin_apply he]
  module

lemma inner_halfReflect {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) (y : Cn n) :
    inner ℝ (halfReflect e b y) e = 2 * b - inner ℝ y e := by
  rw [halfReflect, inner_sub_left, inner_smul_left, k25_inner_self he]
  simp only [RCLike.conj_to_real]
  ring

lemma halfReflect_halfReflect {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) (y : Cn n) :
    halfReflect e b (halfReflect e b y) = y := by
  conv_lhs => rw [halfReflect, inner_halfReflect he]
  rw [halfReflect]
  module

lemma halfReflect_of_inner_eq {e : Cn n} (b : ℝ) {y : Cn n} (hy : inner ℝ y e = b) :
    halfReflect e b y = y := by
  rw [halfReflect, hy]
  simp

lemma continuous_halfReflect (e : Cn n) (b : ℝ) : Continuous (halfReflect e b) := by
  unfold halfReflect
  fun_prop

lemma contDiff_halfReflect (e : Cn n) (b : ℝ) : ContDiff ℝ ∞ (halfReflect e b) := by
  unfold halfReflect
  exact contDiff_id.sub ((contDiff_const.mul ((contDiff_id.inner ℝ contDiff_const).sub
    contDiff_const)).smul contDiff_const)

/-- `R` as a homeomorphism (it is an involution). -/
noncomputable def halfReflectHomeo {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) : Cn n ≃ₜ Cn n where
  toFun := halfReflect e b
  invFun := halfReflect e b
  left_inv := halfReflect_halfReflect he b
  right_inv := halfReflect_halfReflect he b
  continuous_toFun := continuous_halfReflect e b
  continuous_invFun := continuous_halfReflect e b

lemma measurableEmbedding_halfReflect {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) :
    MeasurableEmbedding (halfReflect e b) :=
  (halfReflectHomeo he b).measurableEmbedding

lemma measurePreserving_halfReflect {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) :
    MeasurePreserving (halfReflect e b) volume volume := by
  have h0 : MeasurePreserving (reflLin e) volume volume :=
    (reflLin e).measurePreserving
  have h := (measurePreserving_add_right (MeasureSpace.volume (α := Cn n)) ((2 * b) • e)).comp h0
  convert h using 1
  funext y
  simp [halfReflect_eq he]

lemma halfReflect_preimage_slab_Ioi {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) :
    halfReflect e b ⁻¹' slab e (Set.Ioi b) = slab e (Set.Iio b) := by
  ext y
  simp only [Set.mem_preimage, slab, Set.mem_setOf_eq, Set.mem_Ioi, Set.mem_Iio,
    inner_halfReflect he]
  constructor <;> intro h <;> linarith

lemma coeFn_compL2_halfReflect {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) (w : L2Fn n) :
    ((compL2 (halfReflect e b) w : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      (w : Cn n → ℂ) ∘ halfReflect e b := by
  unfold compL2
  rw [dif_pos (measurePreserving_halfReflect he b)]
  exact Lp.coeFn_compMeasurePreserving _ _

lemma norm_compL2_halfReflect {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) (w : L2Fn n) :
    ‖compL2 (halfReflect e b) w‖ = ‖w‖ := by
  unfold compL2
  rw [dif_pos (measurePreserving_halfReflect he b)]
  exact Lp.norm_compMeasurePreserving _ _

lemma integral_comp_halfReflect {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) (f : Cn n → ℂ) :
    ∫ x, f (halfReflect e b x) = ∫ x, f x :=
  (measurePreserving_halfReflect he b).integral_comp (measurableEmbedding_halfReflect he b) f

/-- The hyperplane `{⟨y, e⟩ = b}` is a null set. -/
lemma volume_hyperplane {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) :
    volume {y : Cn n | inner ℝ y e = b} = 0 := by
  let s : AffineSubspace ℝ (Cn n) :=
    AffineSubspace.mk' (b • e) (LinearMap.ker (innerₛₗ ℝ e))
  have hs : (s : Set (Cn n)) = {y : Cn n | inner ℝ y e = b} := by
    ext y
    simp only [SetLike.mem_coe, s, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker,
      Set.mem_setOf_eq]
    rw [innerₛₗ_apply_apply, inner_sub_right, inner_smul_right, real_inner_comm e y,
      k25_inner_self he]
    constructor <;> intro h <;> linarith
  have hne : s ≠ ⊤ := by
    intro htop
    have h1 : (b + 1) • e ∈ s := by rw [htop]; exact AffineSubspace.mem_top ℝ _ _
    rw [← SetLike.mem_coe, hs, Set.mem_setOf_eq, inner_smul_left, k25_inner_self he] at h1
    simp at h1
  rw [← hs]
  exact Measure.addHaar_affineSubspace _ s hne

/-- `tanPart` is invariant under the linear reflection. -/
lemma tanPart_reflLin {e : Cn n} (he : ‖e‖ = 1) (ξ : Cn n) :
    tanPart e (reflLin e ξ) = tanPart e ξ := by
  rw [tanPart, tanPart, inner_reflLin he, reflLin_apply he]
  module

/-- The unimodular factor in `𝓕(w ∘ R)`. -/
noncomputable def reflPhase (e : Cn n) (b : ℝ) (ξ : Cn n) : ℂ :=
  (Real.fourierChar (inner ℝ ((2 * b) • e) (reflLin e ξ)) : ℂ)

lemma norm_reflPhase (e : Cn n) (b : ℝ) (ξ : Cn n) : ‖reflPhase e b ξ‖ = 1 :=
  Circle.norm_coe _

lemma continuous_reflPhase (e : Cn n) (b : ℝ) : Continuous (reflPhase e b) := by
  unfold reflPhase
  exact continuous_subtype_val.comp (Real.continuous_fourierChar.comp
    (continuous_const.inner (reflLin e).continuous))

lemma memLp_reflPhase (e : Cn n) (b : ℝ) : MemLp (reflPhase e b) ∞ volume :=
  memLp_top_of_bound (continuous_reflPhase e b).aestronglyMeasurable 1
    (Eventually.of_forall fun ξ => (norm_reflPhase e b ξ).le)

lemma coeFn_mulLinf {m : Cn n → ℂ} (hm : MemLp m ∞ volume) (w : L2Fn n) :
    ((mulLinf m w : L2Fn n) : Cn n → ℂ) =ᵐ[volume] fun ξ => m ξ * (w : Cn n → ℂ) ξ := by
  unfold mulLinf
  simp only [hm, ↓reduceDIte]
  filter_upwards [ContinuousLinearMap.coeFn_holder (ContinuousLinearMap.mul ℂ ℂ) (r := 2)
    (hm.toLp m) w, hm.coeFn_toLp] with ξ h2 h3
  rw [ContinuousLinearMap.holderL_apply_apply, h2, ContinuousLinearMap.mul_apply', h3]

lemma isometry_halfReflect {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) : Isometry (halfReflect e b) := by
  refine Isometry.of_dist_eq fun x y => ?_
  rw [halfReflect_eq he, halfReflect_eq he, dist_add_right, LinearIsometryEquiv.dist_map]

lemma hasTemperateGrowth_halfReflect (e : Cn n) (b : ℝ) :
    (halfReflect e b).HasTemperateGrowth := by
  unfold halfReflect
  fun_prop

/-- The Fourier integral of `f ∘ R`. -/
lemma fourier_comp_halfReflect {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) (f : Cn n → ℂ) (ξ : Cn n) :
    𝓕 (f ∘ halfReflect e b) ξ = reflPhase e b ξ * 𝓕 f (reflLin e ξ) := by
  have h1 : f ∘ halfReflect e b = (f ∘ fun y => y + (2 * b) • e) ∘ reflLin e := by
    funext y
    simp [halfReflect_eq he]
  rw [h1, Real.fourier_comp_linearIsometry]
  have h2 := VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ (Cn n)) f ((2 * b) • e)
  change VectorFourier.fourierIntegral _ _ _ _ _ = _
  rw [h2]
  simp only [Circle.smul_def, reflPhase]
  rfl

lemma coeFn_compL2_reflLin (e : Cn n) (w : L2Fn n) :
    ((compL2 (reflLin e) w : L2Fn n) : Cn n → ℂ) =ᵐ[volume] (w : Cn n → ℂ) ∘ reflLin e := by
  have h0 : MeasurePreserving (reflLin e) volume volume := (reflLin e).measurePreserving
  unfold compL2
  rw [dif_pos h0]
  exact Lp.coeFn_compMeasurePreserving _ _

/-- The Fourier transform of `w ∘ R`. -/
theorem fourier_compL2_halfReflect {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) (w : L2Fn n) :
    ((𝓕 (compL2 (halfReflect e b) w) : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      fun ξ => reflPhase e b ξ * ((𝓕 w : L2Fn n) : Cn n → ℂ) (reflLin e ξ) := by
  have h0 : MeasurePreserving (reflLin e) volume volume := (reflLin e).measurePreserving
  let FL : L2Fn n →L[ℂ] L2Fn n :=
    (Lp.fourierTransformₗᵢ (Cn n) ℂ).toLinearIsometry.toContinuousLinearMap
  let A : L2Fn n →L[ℂ] L2Fn n := FL ∘L compL2 (halfReflect e b)
  let B : L2Fn n →L[ℂ] L2Fn n := mulLinf (reflPhase e b) ∘L compL2 (reflLin e) ∘L FL
  have hAB : (A : L2Fn n → L2Fn n) = B := by
    refine (SchwartzMap.denseRange_toLpCLM (E := Cn n) (F := ℂ) (μ := volume) (p := 2)
      ENNReal.ofNat_ne_top).equalizer A.continuous B.continuous (funext fun f => ?_)
    simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply]
    let fR : 𝓢(Cn n, ℂ) := SchwartzMap.compCLMOfAntilipschitz ℂ
      (hasTemperateGrowth_halfReflect e b) (isometry_halfReflect he b).antilipschitz f
    have hfR : compL2 (halfReflect e b) (f.toLp 2 (MeasureSpace.volume (α := Cn n))) =
        fR.toLp 2 (MeasureSpace.volume (α := Cn n)) := by
      apply Lp.ext
      filter_upwards [coeFn_compL2_halfReflect he b (f.toLp 2 (MeasureSpace.volume (α := Cn n))),
        (measurePreserving_halfReflect he b).quasiMeasurePreserving.ae_eq_comp
          (SchwartzMap.coeFn_toLp f 2 (MeasureSpace.volume (α := Cn n))),
        SchwartzMap.coeFn_toLp fR 2 volume] with y h1 h2 h3
      rw [h1, h2, h3]
      rfl
    change 𝓕 (compL2 (halfReflect e b) (f.toLp 2 (MeasureSpace.volume (α := Cn n)))) =
      mulLinf (reflPhase e b) (compL2 (reflLin e) (𝓕 (f.toLp 2 (MeasureSpace.volume (α := Cn n)))))
    rw [hfR, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq]
    apply Lp.ext
    filter_upwards [SchwartzMap.coeFn_toLp (𝓕 fR) 2 volume,
      coeFn_mulLinf (memLp_reflPhase e b) (compL2 (reflLin e) ((𝓕 f).toLp 2 (MeasureSpace.volume (α := Cn n)))),
      coeFn_compL2_reflLin e ((𝓕 f).toLp 2 (MeasureSpace.volume (α := Cn n))),
      h0.quasiMeasurePreserving.ae_eq_comp (SchwartzMap.coeFn_toLp (𝓕 f) 2 (MeasureSpace.volume (α := Cn n)))]
      with ξ h1 h2 h3 h4
    rw [h1, h2, h3]
    simp only [Function.comp_apply] at h4 ⊢
    rw [h4, SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
    exact fourier_comp_halfReflect he b f ξ
  have hw : 𝓕 (compL2 (halfReflect e b) w) =
      mulLinf (reflPhase e b) (compL2 (reflLin e) (𝓕 w)) := congrFun hAB w
  rw [hw]
  filter_upwards [coeFn_mulLinf (memLp_reflPhase e b) (compL2 (reflLin e) (𝓕 w)),
    coeFn_compL2_reflLin e (𝓕 w)] with ξ h1 h2
  rw [h1, h2]
  rfl

/-- `|||w ∘ R|||_s = |||w|||_s`. -/
theorem tanNormSq_compL2_halfReflect {e : Cn n} (he : ‖e‖ = 1) (b s : ℝ) (w : L2Fn n) :
    tanNormSq e s (compL2 (halfReflect e b) w) = tanNormSq e s w := by
  unfold tanNormSq
  have h1 : (fun ξ => ENNReal.ofReal (tanWeight e s ξ) *
      ‖((𝓕 (compL2 (halfReflect e b) w) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) =ᵐ[volume]
      fun ξ => (fun ζ => ENNReal.ofReal (tanWeight e s ζ) *
        ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ζ‖ₑ ^ 2) (reflLin e ξ) := by
    filter_upwards [fourier_compL2_halfReflect he b w] with ξ hξ
    rw [hξ, enorm_mul, ← ofReal_norm_eq_enorm (reflPhase e b ξ), norm_reflPhase,
      ENNReal.ofReal_one, one_mul, tanWeight, tanWeight, tanPart_reflLin he]
  rw [lintegral_congr_ae h1]
  have h0 : MeasurePreserving (reflLin e) volume volume :=
    (reflLin e).measurePreserving
  exact h0.lintegral_comp_emb (reflLin e).toHomeomorph.measurableEmbedding
    (fun ζ => ENNReal.ofReal (tanWeight e s ζ) * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ζ‖ₑ ^ 2)

end CConvexGromov.Standard.KohnNirenberg
