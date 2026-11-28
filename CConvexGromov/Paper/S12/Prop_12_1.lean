import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Sobolev

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Proposition 12.1: First-order zero-extension estimate in top degree

Paper reference: Section 12, Proposition 12.1 (`[prop:top-degree]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped ENNReal

section TopDegreeHelpers

open MeasureTheory FourierTransform Filter Set Topology
open scoped ContDiff InnerProductSpace SchwartzMap

/-- An `L²` function vanishing a.e. outside a closed ball `closedBall z₀ r` is integrable on `ℂⁿ`. -/
private lemma integrable_of_ae_zero_compl_closedBall {n : ℕ} (z₀ : Cn n) (r : ℝ) (f : L2Fn n)
    (hf : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (Metric.closedBall z₀ r)ᶜ] 0) :
    Integrable ((f : L2Fn n) : Cn n → ℂ) volume := by
  let B : Set (Cn n) := Metric.closedBall z₀ r
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_cpt : IsCompact B := isCompact_closedBall z₀ r
  have hloc : LocallyIntegrable ((f : L2Fn n) : Cn n → ℂ) volume :=
    (Lp.memLp f).locallyIntegrable one_le_two
  have hint_ind : Integrable (B.indicator ((f : L2Fn n) : Cn n → ℂ)) volume :=
    (integrable_indicator_iff hB_meas).mpr ((hloc.locallyIntegrableOn B).integrableOn_isCompact hB_cpt)
  have hout : ∀ᵐ x ∂volume, x ∉ B → ((f : L2Fn n) : Cn n → ℂ) x = 0 :=
    (ae_restrict_iff' hB_meas.compl).mp (hf.mono fun _ hx => hx)
  refine hint_ind.congr ?_
  filter_upwards [hout] with x hx
  by_cases hxB : x ∈ B
  · exact indicator_of_mem hxB _
  · rw [indicator_of_notMem hxB, hx hxB]

/-- For `f ∈ L¹ ∩ L²`, the `L²` Fourier transform `𝓕 f : L2Fn n` agrees a.e. with the classical
pointwise Fourier integral `𝓕 (f : Cn n → ℂ)`. -/
private lemma coeFn_fourier_eq_of_integrable {n : ℕ} (f : L2Fn n)
    (hf : Integrable ((f : L2Fn n) : Cn n → ℂ) volume) :
    ((𝓕 f : L2Fn n) : Cn n → ℂ) =ᵐ[volume] 𝓕 ((f : L2Fn n) : Cn n → ℂ) := by
  have hloc₁ : LocallyIntegrable ((𝓕 f : L2Fn n) : Cn n → ℂ) volume :=
    (Lp.memLp (𝓕 f : L2Fn n)).locallyIntegrable one_le_two
  have hcont₂ : Continuous (𝓕 ((f : L2Fn n) : Cn n → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  refine ae_eq_of_integral_contDiff_smul_eq hloc₁ hcont₂.locallyIntegrable fun χ hχ hχc => ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ χ) := hχc.comp_left rfl
  have hg₂ : ContDiff ℝ (∞ : ℕ∞ω) (Complex.ofRealCLM ∘ χ) := Complex.ofRealCLM.contDiff.comp hχ
  let φ : 𝓢(Cn n, ℂ) := hg₁.toSchwartzMap hg₂
  have hlhs : (∫ ξ, χ ξ • ((𝓕 f : L2Fn n) : Cn n → ℂ) ξ) =
      ((𝓕 f : L2Fn n) : 𝓢'(Cn n, ℂ)) φ := by
    simp [φ, Complex.real_smul]
  have htd : ((𝓕 f : L2Fn n) : 𝓢'(Cn n, ℂ)) φ = (f : 𝓢'(Cn n, ℂ)) (𝓕 φ) := by
    rw [← MeasureTheory.Lp.fourier_toTemperedDistribution_eq f]
    rfl
  have hmid : (f : 𝓢'(Cn n, ℂ)) (𝓕 φ) =
      ∫ x, (𝓕 (φ : Cn n → ℂ) x) • ((f : L2Fn n) : Cn n → ℂ) x := by
    simp [SchwartzMap.fourier_coe]
  have hflip : (innerₗ (Cn n)).flip = innerₗ (Cn n) := by
    ext x y
    exact real_inner_comm x y
  have hfub : (∫ x, (𝓕 (φ : Cn n → ℂ) x) • ((f : L2Fn n) : Cn n → ℂ) x) =
      ∫ ξ, (φ : Cn n → ℂ) ξ • 𝓕 ((f : L2Fn n) : Cn n → ℂ) ξ := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Cn n))
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ (φ.integrable (μ := volume)) hf
    rw [hflip] at h
    exact h
  rw [hlhs, htd, hmid, hfub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp [φ, Complex.real_smul]

/-- Smoothness of the Fourier character `y ↦ 𝐞 (-⟪y, ξ⟫_ℝ)` on `ℂⁿ`. -/
private lemma contDiff_fourierChar_neg_inner {n : ℕ} (ξ : Cn n) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun y : Cn n => (Real.fourierChar (-@inner ℝ (Cn n) _ y ξ) : ℂ)) := by
  have heq : (fun y : Cn n => (Real.fourierChar (-@inner ℝ (Cn n) _ y ξ) : ℂ)) =
      fun y : Cn n =>
        Complex.exp (((2 * Real.pi : ℝ) : ℂ) * ((-@inner ℝ (Cn n) _ y ξ : ℝ) : ℂ) * Complex.I) := by
    ext y
    rw [Real.fourierChar_apply]
    push_cast
    ring_nf
  rw [heq]
  have hlin : ContDiff ℝ (∞ : ℕ∞ω) (fun y : Cn n => -@inner ℝ (Cn n) _ y ξ) :=
    (((innerSL ℝ).flip ξ : Cn n →L[ℝ] ℝ).contDiff).neg
  exact Complex.contDiff_exp.comp
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hlin)).mul contDiff_const)

/-- Cauchy–Schwarz pointwise bound on the Fourier integral of an `L²` function supported in a
closed ball `closedBall z₀ r`. -/
private lemma norm_fourier_sq_le_vol_mul_norm_sq {n : ℕ} (z₀ : Cn n) (r : ℝ) (f : L2Fn n)
    (hf : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (Metric.closedBall z₀ r)ᶜ] 0)
    (ξ : Cn n) :
    ‖𝓕 ((f : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 ≤
      (volume (Metric.closedBall (0 : Cn n) r)).toReal * ‖f‖ ^ 2 := by
  let B : Set (Cn n) := Metric.closedBall z₀ r
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_cpt : IsCompact B := isCompact_closedBall z₀ r
  let E : Cn n → ℂ := fun x => (Real.fourierChar (-@inner ℝ (Cn n) _ x ξ) : ℂ)
  have hE_cont : Continuous E := (contDiff_fourierChar_neg_inner ξ).continuous
  let φ : Cn n → ℂ := B.indicator (fun x => star (E x))
  have hφ_meas : AEStronglyMeasurable φ volume :=
    ((continuous_star.comp hE_cont).aestronglyMeasurable).indicator hB_meas
  have hφ_sq_eq : (fun x => ‖φ x‖ ^ 2) = B.indicator (fun _ => (1 : ℝ)) := by
    ext x
    by_cases hx : x ∈ B
    · simp [φ, E, hx]
    · simp [φ, hx]
  have hφ_sq_int : Integrable (fun x => ‖φ x‖ ^ 2) volume := by
    rw [hφ_sq_eq, integrable_indicator_iff hB_meas]
    exact integrableOn_const hB_cpt.measure_lt_top.ne
  have hφ_lp : MemLp φ 2 volume := (memLp_two_iff_integrable_sq_norm hφ_meas).mpr hφ_sq_int
  let k : L2Fn n := hφ_lp.toLp φ
  have hk_norm_sq : ‖k‖ ^ 2 = (volume (Metric.closedBall (0 : Cn n) r)).toReal := by
    rw [← L2Fn.integral_norm_sq k]
    have hcongr : (fun x => ‖((k : L2Fn n) : Cn n → ℂ) x‖ ^ 2) =ᵐ[volume]
        B.indicator (fun _ => (1 : ℝ)) := by
      filter_upwards [hφ_lp.coeFn_toLp] with x hx
      rw [hx, ← hφ_sq_eq]
    rw [integral_congr_ae hcongr, integral_indicator hB_meas, setIntegral_const, smul_eq_mul,
      mul_one]
    change (volume B).toReal = _
    rw [Measure.addHaar_closedBall_center volume z₀ r]
  have hout : ∀ᵐ x ∂volume, x ∉ B → ((f : L2Fn n) : Cn n → ℂ) x = 0 :=
    (ae_restrict_iff' hB_meas.compl).mp (hf.mono fun _ hx => hx)
  have hinner : ⟪k, f⟫_ℂ = 𝓕 ((f : L2Fn n) : Cn n → ℂ) ξ := by
    rw [L2.inner_def, Real.fourier_eq]
    refine integral_congr_ae ?_
    filter_upwards [hφ_lp.coeFn_toLp, hout] with x hkx hfx
    rw [hkx]
    by_cases hxB : x ∈ B
    · simp [φ, E, hxB, RCLike.inner_apply, Circle.smul_def, mul_comm]
    · simp [φ, hxB, hfx hxB]
  have hcs : ‖𝓕 ((f : L2Fn n) : Cn n → ℂ) ξ‖ ≤ ‖k‖ * ‖f‖ := by
    rw [← hinner]
    exact norm_inner_le_norm k f
  calc ‖𝓕 ((f : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2
      ≤ (‖k‖ * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hcs 2
    _ = ‖k‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
    _ = (volume (Metric.closedBall (0 : Cn n) r)).toReal * ‖f‖ ^ 2 := by rw [hk_norm_sq]

/-- Holomorphic Wirtinger derivative `∂/∂z_j` of the Fourier character `y ↦ 𝐞 (-⟪y, ξ⟫_ℝ)`. -/
private lemma dPartial_fourierChar_neg_inner {n : ℕ} (j : Fin n) (ξ x : Cn n) :
    dPartial j (fun y : Cn n => (Real.fourierChar (-@inner ℝ (Cn n) _ y ξ) : ℂ)) x =
      (-Real.pi * Complex.I * star (ξ j)) *
        (Real.fourierChar (-@inner ℝ (Cn n) _ x ξ) : ℂ) := by
  have hi1 : @inner ℝ (Cn n) _ (EuclideanSpace.single j (1 : ℂ)) ξ = (ξ j).re := by
    rw [real_inner_cn, EuclideanSpace.inner_single_left]
    simp
  have hi2 : @inner ℝ (Cn n) _ (EuclideanSpace.single j Complex.I) ξ = (ξ j).im := by
    rw [real_inner_cn, EuclideanSpace.inner_single_left]
    simp [Complex.mul_re]
  have hf1 : fderiv ℝ (fun y : Cn n => (Real.fourierChar (-@inner ℝ (Cn n) _ y ξ) : ℂ)) x
        (EuclideanSpace.single j (1 : ℂ)) =
      -2 * (Real.pi : ℂ) * Complex.I * (((ξ j).re : ℝ) : ℂ) *
        (Real.fourierChar (-@inner ℝ (Cn n) _ x ξ) : ℂ) := by
    have h := Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ)
      x (EuclideanSpace.single j (1 : ℂ)) ξ
    rwa [innerSL_apply_apply ℝ, hi1] at h
  have hf2 : fderiv ℝ (fun y : Cn n => (Real.fourierChar (-@inner ℝ (Cn n) _ y ξ) : ℂ)) x
        (EuclideanSpace.single j Complex.I) =
      -2 * (Real.pi : ℂ) * Complex.I * (((ξ j).im : ℝ) : ℂ) *
        (Real.fourierChar (-@inner ℝ (Cn n) _ x ξ) : ℂ) := by
    have h := Real.fderiv_fourierChar_neg_bilinear_left_apply (innerSL ℝ)
      x (EuclideanSpace.single j Complex.I) ξ
    rwa [innerSL_apply_apply ℝ, hi2] at h
  unfold dPartial
  rw [hf1, hf2]
  have hconj : star (ξ j) = ((ξ j).re : ℂ) - Complex.I * ((ξ j).im : ℂ) := by
    apply Complex.ext <;> simp
  rw [hconj]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc (1 / 2 : ℂ) *
        (-2 * (Real.pi : ℂ) * Complex.I * ((ξ j).re : ℂ) *
            (Real.fourierChar (-@inner ℝ (Cn n) _ x ξ) : ℂ) -
          Complex.I *
            (-2 * (Real.pi : ℂ) * Complex.I * ((ξ j).im : ℂ) *
              (Real.fourierChar (-@inner ℝ (Cn n) _ x ξ) : ℂ)))
      = (-(Real.pi : ℂ) * Complex.I * ((ξ j).re : ℂ) +
          (Real.pi : ℂ) * (Complex.I * Complex.I) * ((ξ j).im : ℂ)) *
            (Real.fourierChar (-@inner ℝ (Cn n) _ x ξ) : ℂ) := by ring
    _ = (-(Real.pi : ℂ) * Complex.I * (((ξ j).re : ℂ) - Complex.I * ((ξ j).im : ℂ))) *
            (Real.fourierChar (-@inner ℝ (Cn n) _ x ξ) : ℂ) := by
        rw [hI2]
        ring_nf
        rw [Complex.I_sq]
        ring

/-- Conjugate relation between `dbarPartial` of `star ∘ ψ` and `dPartial` of `ψ`. -/
private lemma star_dbarPartial_conj {n : ℕ} (j : Fin n) {ψ : Cn n → ℂ}
    (hψ : Differentiable ℝ ψ) (x : Cn n) :
    star (dbarPartial j (fun y => star (ψ y)) x) = dPartial j ψ x := by
  have hconj_fderiv : ∀ v : Cn n,
      fderiv ℝ (fun y => star (ψ y)) x v = star (fderiv ℝ ψ x v) := by
    intro v
    have hc : HasFDerivAt (fun y => (Complex.conjCLE : ℂ →L[ℝ] ℂ) (ψ y))
        ((Complex.conjCLE : ℂ →L[ℝ] ℂ).comp (fderiv ℝ ψ x)) x :=
      (Complex.conjCLE : ℂ →L[ℝ] ℂ).hasFDerivAt.comp x (hψ x).hasFDerivAt
    exact congrArg (fun L : Cn n →L[ℝ] ℂ => L v) hc.fderiv
  unfold dbarPartial dPartial
  rw [hconj_fderiv (EuclideanSpace.single j 1), hconj_fderiv (EuclideanSpace.single j Complex.I)]
  rw [star_mul', star_add, star_star, star_mul', star_star]
  simp only [star_div₀, star_one, star_ofNat, RCLike.star_def, Complex.conj_I]
  ring

/-- Global weak `∂/∂z_j` identity on `ℂⁿ` for a top-degree form `u` (`q + 1 = n`) in `dom ∂̄*`
extended by zero outside `D`. -/
private lemma topDegree_weak_dPartial {n q : ℕ} (hq : q + 1 = n)
    {u : L2Form n (q + 1)} {g : L2Form n q} (hug_univ : IsDbarStar Set.univ u g)
    (j : Fin n) {ψ : Cn n → ℂ} (hψ : IsTestFn Set.univ ψ) :
    let topIdx : MultiIdx n (q + 1) := ⟨Finset.univ, by simp [hq]⟩
    let eraseTop : Fin n → MultiIdx n q := fun i => topIdx.erase i (Finset.mem_univ i)
    wedgeSign Finset.univ j *
        ∫ x, dPartial j ψ x * ((u.ofLp topIdx : L2Fn n) : Cn n → ℂ) x =
      ∫ x, ψ x * ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) x := by
  classical
  intro topIdx eraseTop
  have hJ_eq : ∀ J : MultiIdx n (q + 1), J = topIdx := fun J =>
    Subtype.ext (Finset.eq_univ_of_card J.1 (J.2.trans (hq.trans (Fintype.card_fin n).symm)))
  have herase_inj : Function.Injective eraseTop := by
    intro i₁ i₂ h
    by_contra hne
    have hmem : i₁ ∈ (eraseTop i₂).1 := by
      change i₁ ∈ (Finset.univ : Finset (Fin n)).erase i₂
      exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
    have hnot : i₁ ∉ (eraseTop i₁).1 := by
      change i₁ ∉ (Finset.univ : Finset (Fin n)).erase i₁
      simp
    rw [h] at hnot
    exact hnot hmem
  let ψ_conj : Cn n → ℂ := fun x => star (ψ x)
  have hψ_conj : IsTestFn Set.univ ψ_conj :=
    ⟨Complex.conjCLE.contDiff.comp hψ.1, hψ.2.1.comp_left (star_zero ℂ), Set.subset_univ _⟩
  let w : MultiIdx n q → Cn n → ℂ := fun K => if K = eraseTop j then ψ_conj else 0
  have hw : ∀ K, IsTestFn Set.univ (w K) := by
    intro K
    dsimp only [w]
    split_ifs
    · exact hψ_conj
    · exact isTestFn_zero Set.univ
  have hid := hug_univ.2 (testFormToL2 w hw)
    (testFormToL2 (classicalDbarCoeff w) (isTestFn_classicalDbarCoeff hw))
    (supportedIn_testFormToL2 w hw) (isDbar_testForm w hw)
  have hrhs : ⟪testFormToL2 w hw, g⟫_ℂ =
      ∫ x, ψ x * ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) x := by
    rw [PiLp.inner_apply, Finset.sum_eq_single (eraseTop j)]
    · rw [L2.inner_def, testFormToL2_ofLp]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 (hw (eraseTop j)).1.continuous (hw (eraseTop j)).2.1]
        with x hx
      rw [hx]
      simp [w, ψ_conj, RCLike.inner_apply, mul_comm]
    · intro K _ hKne
      have hw0 : (testFormToL2 w hw).ofLp K = 0 := by
        have hz0 : (((0 : L2Fn n) : Cn n → ℂ)) =ᵐ[volume] 0 := Lp.coeFn_zero ℂ 2 _
        rw [testFormToL2_ofLp, Lp.ext_iff]
        filter_upwards [coeFn_testFnToL2 (hw K).1.continuous (hw K).2.1, hz0] with x hx hz
        rw [hx, hz, Pi.zero_apply]
        simp [w, hKne]
      rw [hw0, inner_zero_left]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hcoeff_top : ∀ x : Cn n,
      classicalDbarCoeff w topIdx x = wedgeSign Finset.univ j * dbarPartial j ψ_conj x := by
    intro x
    unfold classicalDbarCoeff
    have hj_mem : (⟨j, Finset.mem_univ j⟩ : {i // i ∈ topIdx.1}) ∈ topIdx.1.attach :=
      Finset.mem_attach _ _
    rw [Finset.sum_eq_single ⟨j, Finset.mem_univ j⟩]
    · have h_er : topIdx.erase j (Finset.mem_univ j) = eraseTop j := rfl
      rw [h_er]
      simp [w, topIdx]
    · intro i _ hine
      have hij : i.1 ≠ j := fun h => hine (Subtype.ext h)
      have her_ne : topIdx.erase i.1 i.2 ≠ eraseTop j := fun h => hij (herase_inj h)
      have hw_i : w (topIdx.erase i.1 i.2) = 0 := by simp [w, her_ne]
      rw [hw_i]
      simp [dbarPartial]
    · intro hnot
      exact (hnot hj_mem).elim
  have hwedge_star : star (wedgeSign (Finset.univ : Finset (Fin n)) j) =
      wedgeSign (Finset.univ : Finset (Fin n)) j := by
    unfold wedgeSign
    simp
  have hψ_diff : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  have hlhs : ⟪testFormToL2 (classicalDbarCoeff w) (isTestFn_classicalDbarCoeff hw), u⟫_ℂ =
      wedgeSign Finset.univ j *
        ∫ x, dPartial j ψ x * ((u.ofLp topIdx : L2Fn n) : Cn n → ℂ) x := by
    rw [PiLp.inner_apply, Finset.sum_eq_single topIdx]
    · rw [L2.inner_def, testFormToL2_ofLp, ← integral_const_mul]
      have htest_top := isTestFn_classicalDbarCoeff hw topIdx
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 htest_top.1.continuous htest_top.2.1] with x hx
      rw [hx, hcoeff_top x, RCLike.inner_apply, ← RCLike.star_def, star_mul', hwedge_star,
        show star (dbarPartial j ψ_conj x) = dPartial j ψ x from star_dbarPartial_conj j hψ_diff x]
      ring
    · intro J _ hJne
      exact (hJne (hJ_eq J)).elim
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  rw [← hlhs, ← hrhs]
  exact hid

/-- Pointwise Fourier multiplier identity in top degree (`q + 1 = n`) for `u` supported in `D ⊆ B`:
`π² ‖ξ‖² ‖𝓕 f_u ξ‖² = ∑_j ‖𝓕 g_j ξ‖²`. -/
private lemma topDegree_fourier_norm_sq_eq {n q : ℕ} (hq : q + 1 = n)
    (z₀ : Cn n) (r : ℝ) {D : Set (Cn n)} (hD_open : IsOpen D)
    (hDB : D ⊆ Metric.closedBall z₀ r)
    {u : L2Form n (q + 1)} {g : L2Form n q}
    (hu : SupportedIn D u) (hug : IsDbarStar D u g) (ξ : Cn n) :
    let topIdx : MultiIdx n (q + 1) := ⟨Finset.univ, by simp [hq]⟩
    let eraseTop : Fin n → MultiIdx n q := fun i => topIdx.erase i (Finset.mem_univ i)
    Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 ((u.ofLp topIdx : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 =
      ∑ j : Fin n, ‖𝓕 ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 := by
  intro topIdx eraseTop
  let B : Set (Cn n) := Metric.closedBall z₀ r
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hug_univ : IsDbarStar Set.univ u g :=
    hug.zeroExt (Set.subset_univ D) hD_open.measurableSet hu
  have hts_sub : Metric.closedBall z₀ (r + 1) ⊆ Metric.ball z₀ (r + 2) :=
    Metric.closedBall_subset_ball (by linarith)
  obtain ⟨χ, hχ_smooth_top, _, hχ_supp, hχ_one⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := (⊤ : ℕ∞))
      Metric.isOpen_ball Metric.isClosed_closedBall hts_sub
  have hχ_smooth : ContDiff ℝ (∞ : ℕ∞ω) χ := by simpa using hχ_smooth_top
  have hχ_cs : HasCompactSupport χ := by
    refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall z₀ (r + 2)) ?_
    rw [hχ_supp]
    exact Metric.ball_subset_closedBall
  have hχ_nhds : ∀ x ∈ B, χ =ᶠ[𝓝 x] (fun _ => (1 : ℝ)) := by
    intro x hx
    have hball_sub : Metric.ball x 1 ⊆ Metric.closedBall z₀ (r + 1) := by
      intro y hy
      rw [Metric.mem_closedBall]
      have hyx : dist y x < 1 := Metric.mem_ball.mp hy
      have hxz : dist x z₀ ≤ r := Metric.mem_closedBall.mp hx
      linarith [dist_triangle y x z₀]
    filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
    exact (hχ_one y).mp (hball_sub hy)
  let E : Cn n → ℂ := fun y => (Real.fourierChar (-@inner ℝ (Cn n) _ y ξ) : ℂ)
  have hE_smooth : ContDiff ℝ (∞ : ℕ∞ω) E := contDiff_fourierChar_neg_inner ξ
  let ψ : Cn n → ℂ := fun y => (χ y : ℂ) * E y
  have hχ_test : IsTestFn Set.univ (fun y => (χ y : ℂ)) :=
    isTestFn_ofReal_comp hχ_smooth hχ_cs (Set.subset_univ _)
  have hψ_test : IsTestFn Set.univ ψ :=
    ⟨hχ_test.1.mul hE_smooth, hχ_test.2.1.mul_right, Set.subset_univ _⟩
  have hψ_nhds : ∀ x ∈ B, ψ =ᶠ[𝓝 x] E := by
    intro x hx
    filter_upwards [hχ_nhds x hx] with y hy
    simp [ψ, hy]
  have hu_B : SupportedIn B u := hu.mono hDB
  have hg_B : SupportedIn B g := hug.1.mono hDB
  have h_each : ∀ j : Fin n,
      wedgeSign Finset.univ j *
          ((-Real.pi * Complex.I * star (ξ j)) *
            𝓕 ((u.ofLp topIdx : L2Fn n) : Cn n → ℂ) ξ) =
        𝓕 ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) ξ := by
    intro j
    have hweak := topDegree_weak_dPartial hq hug_univ j hψ_test
    have hu_out : ∀ᵐ x ∂volume, x ∉ B → ((u.ofLp topIdx : L2Fn n) : Cn n → ℂ) x = 0 :=
      (ae_restrict_iff' hB_meas.compl).mp ((hu_B topIdx).mono fun _ hx => hx)
    have hg_out : ∀ᵐ x ∂volume, x ∉ B → ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) x = 0 :=
      (ae_restrict_iff' hB_meas.compl).mp ((hg_B (eraseTop j)).mono fun _ hx => hx)
    have hint_u :
        (∫ x, dPartial j ψ x * ((u.ofLp topIdx : L2Fn n) : Cn n → ℂ) x) =
          (-Real.pi * Complex.I * star (ξ j)) *
            𝓕 ((u.ofLp topIdx : L2Fn n) : Cn n → ℂ) ξ := by
      rw [Real.fourier_eq, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [hu_out] with x hx_out
      by_cases hxB : x ∈ B
      · have hfd : fderiv ℝ ψ x = fderiv ℝ E x := (hψ_nhds x hxB).fderiv_eq
        have hdp : dPartial j ψ x = dPartial j E x := by
          unfold dPartial
          rw [hfd]
        rw [hdp, dPartial_fourierChar_neg_inner j ξ x, Circle.smul_def]
        dsimp only [E]
        ring
      · simp [hx_out hxB]
    have hint_g :
        (∫ x, ψ x * ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) x) =
          𝓕 ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) ξ := by
      rw [Real.fourier_eq]
      refine integral_congr_ae ?_
      filter_upwards [hg_out] with x hx_out
      by_cases hxB : x ∈ B
      · have hval : ψ x = E x := (hψ_nhds x hxB).eq_of_nhds
        rw [hval, Circle.smul_def]
        dsimp only [E]
        rw [smul_eq_mul]
      · simp [hx_out hxB]
    dsimp only at hweak
    rwa [hint_u, hint_g] at hweak
  have h_norm_sq : ∀ j : Fin n,
      ‖𝓕 ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 =
        Real.pi ^ 2 * ‖ξ j‖ ^ 2 * ‖𝓕 ((u.ofLp topIdx : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 := by
    intro j
    rw [← h_each j]
    have hw_norm : ‖wedgeSign (Finset.univ : Finset (Fin n)) j‖ = 1 := by
      unfold wedgeSign
      simp
    simp only [norm_mul, hw_norm, one_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, norm_star]
    ring
  calc Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 ((u.ofLp topIdx : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2
      = Real.pi ^ 2 * (∑ j : Fin n, ‖ξ j‖ ^ 2) *
          ‖𝓕 ((u.ofLp topIdx : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
    _ = ∑ j : Fin n,
          Real.pi ^ 2 * ‖ξ j‖ ^ 2 * ‖𝓕 ((u.ofLp topIdx : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ j : Fin n, ‖𝓕 ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 := by
        refine Finset.sum_congr rfl fun j _ => (h_norm_sq j).symm

end TopDegreeHelpers

/-- [prop:top-degree] **Proposition 12.1** (Top degree). Let `D ⊂ ℂⁿ` be a bounded open set and
`q + 1 = n` (top degree `(0, n)`). There is a constant `C > 0`, depending only on `n` and an upper
bound `R` on `diam D`, such that `‖E₀ u‖²_{H¹(ℝ²ⁿ)} ≤ C ‖∂̄* u‖²₂` for every
`u ∈ dom ∂̄*_{n-1} ⊂ L²_{(0,n)}(D)`.

Constant dependency encoding: `C` is chosen after `n`, `q` (`q + 1 = n`), and `R`, before `D`
(subject to `Metric.diam D ≤ R`), `u`, and `g`. -/
theorem prop_12_1 {n q : ℕ} (hq : q + 1 = n) (R : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ D : Set (Cn n), IsOpen D → Bornology.IsBounded D → Metric.diam D ≤ R →
        ∀ (u : L2Form n (q + 1)) (g : L2Form n q),
          SupportedIn D u → IsDbarStar D u g →
            sobolevNormSq 1 0 u ≤ ENNReal.ofReal (C * ‖g‖ ^ 2) := by
  classical
  open MeasureTheory FourierTransform in
  have h2n_pos : 1 ≤ 2 * n := by omega
  let R' : ℝ := max R 1
  let V : ℝ := (volume (Metric.closedBall (0 : Cn n) R')).toReal
  let V₁ : ℝ := (volume (Metric.ball (0 : Cn n) 1)).toReal
  have hV_nonneg : 0 ≤ V := ENNReal.toReal_nonneg
  have hV₁_nonneg : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let ρ : ℝ := min 1 (1 / (2 * (V * V₁ + 1)))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (div_pos zero_lt_one (by positivity))
  have hρ_le_one : ρ ≤ 1 := min_le_left _ _
  have hρ_le_inv : ρ ≤ 1 / (2 * (V * V₁ + 1)) := min_le_right _ _
  let C : ℝ := (2 / ρ ^ 2 + 1) / Real.pi ^ 2
  have hC_pos : 0 < C := div_pos (by positivity) (sq_pos_of_pos Real.pi_pos)
  refine ⟨C, hC_pos, fun D hD_open hD_bdd hD_diam u g hu hug => ?_⟩
  rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · have hu0 : u = 0 := (supportedIn_empty_iff u).mp hu
    rw [hu0, sobolevNormSq_zero]
    exact zero_le
  · let B : Set (Cn n) := Metric.closedBall z₀ R'
    have hDB : D ⊆ B := by
      intro x hx
      rw [Metric.mem_closedBall]
      exact (Metric.dist_le_diam_of_mem hD_bdd hx hz₀).trans (hD_diam.trans (le_max_left R 1))
    have hu_B : SupportedIn B u := hu.mono hDB
    have hg_B : SupportedIn B g := hug.1.mono hDB
    let topIdx : MultiIdx n (q + 1) := ⟨Finset.univ, by simp [hq]⟩
    let eraseTop : Fin n → MultiIdx n q := fun i => topIdx.erase i (Finset.mem_univ i)
    have hJ_eq : ∀ J : MultiIdx n (q + 1), J = topIdx := fun J =>
      Subtype.ext (Finset.eq_univ_of_card J.1 (J.2.trans (hq.trans (Fintype.card_fin n).symm)))
    have herase_inj : Function.Injective eraseTop := by
      intro i₁ i₂ h
      by_contra hne
      have hmem : i₁ ∈ (eraseTop i₂).1 := by
        change i₁ ∈ (Finset.univ : Finset (Fin n)).erase i₂
        exact Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i₁⟩
      have hnot : i₁ ∉ (eraseTop i₁).1 := by
        change i₁ ∉ (Finset.univ : Finset (Fin n)).erase i₁
        simp
      rw [h] at hnot
      exact hnot hmem
    let f_u : L2Fn n := u.ofLp topIdx
    have hsob_eq : sobolevNormSq 1 0 u = sobolevNormSqFn 1 0 f_u := by
      unfold sobolevNormSq
      refine Finset.sum_eq_single topIdx (fun J _ hJne => (hJne (hJ_eq J)).elim) ?_
      intro hnot
      exact (hnot (Finset.mem_univ _)).elim
    have hf_u_meas : AEMeasurable
        (fun ξ : Cn n => ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) volume :=
      (Lp.aestronglyMeasurable (𝓕 f_u : L2Fn n)).enorm.pow_const 2
    have hsob_split : sobolevNormSqFn 1 0 f_u =
        ENNReal.ofReal (‖f_u‖ ^ 2) +
          ∫⁻ ξ : Cn n, ENNReal.ofReal (‖ξ‖ ^ 2) * ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
      unfold sobolevNormSqFn
      have hcongr : (fun ξ : Cn n =>
          ENNReal.ofReal (sobolevWeight 1 0 ξ) * ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) =
          fun ξ : Cn n =>
            ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 +
              ENNReal.ofReal (‖ξ‖ ^ 2) * ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
        ext ξ
        rw [sobolevWeight_zero_right, Real.rpow_one,
          ENNReal.ofReal_add zero_le_one (sq_nonneg ‖ξ‖), ENNReal.ofReal_one, add_mul, one_mul]
      rw [hcongr, lintegral_add_left' hf_u_meas, L2Fn.lintegral_enorm_sq (𝓕 f_u : L2Fn n),
        MeasureTheory.Lp.norm_fourier_eq]
    -- `L¹ ∩ L²` bridge for `f_u` and `g_j`
    have hf_u_int : Integrable ((f_u : L2Fn n) : Cn n → ℂ) volume :=
      integrable_of_ae_zero_compl_closedBall z₀ R' f_u (hu_B topIdx)
    have hf_u_fourier : ((𝓕 f_u : L2Fn n) : Cn n → ℂ) =ᵐ[volume] 𝓕 ((f_u : L2Fn n) : Cn n → ℂ) :=
      coeFn_fourier_eq_of_integrable f_u hf_u_int
    have hg_fourier : ∀ j : Fin n,
        ((𝓕 (g.ofLp (eraseTop j)) : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
          𝓕 ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) := fun j =>
      coeFn_fourier_eq_of_integrable (g.ofLp (eraseTop j))
        (integrable_of_ae_zero_compl_closedBall z₀ R' (g.ofLp (eraseTop j)) (hg_B (eraseTop j)))
    -- Sum of `‖g_{eraseTop j}‖²` bounded by `‖g‖²`
    have hg_sum_le : (∑ j : Fin n, ‖g.ofLp (eraseTop j)‖ ^ 2) ≤ ‖g‖ ^ 2 := by
      rw [L2Form.norm_sq_eq_sum]
      calc (∑ j : Fin n, ‖g.ofLp (eraseTop j)‖ ^ 2)
          = ∑ K ∈ Finset.univ.image eraseTop, ‖g.ofLp K‖ ^ 2 :=
            (Finset.sum_image (f := fun K => ‖g.ofLp K‖ ^ 2) (s := Finset.univ)
              fun _ _ _ _ h => herase_inj h).symm
        _ ≤ ∑ K : MultiIdx n q, ‖g.ofLp K‖ ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
    -- Homogeneous `Ḣ¹` integral bound
    let I_deriv : ℝ≥0∞ :=
      ∫⁻ ξ : Cn n, ENNReal.ofReal (‖ξ‖ ^ 2) * ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
    have hI_deriv_le : I_deriv ≤ ENNReal.ofReal ((1 / Real.pi ^ 2) * ‖g‖ ^ 2) := by
      have hg_all : ∀ᵐ ξ ∂volume, ∀ j : Fin n,
          ((𝓕 (g.ofLp (eraseTop j)) : L2Fn n) : Cn n → ℂ) ξ =
            𝓕 ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) ξ :=
        Filter.eventually_all.mpr hg_fourier
      have hae_eq : (fun ξ : Cn n =>
          ENNReal.ofReal (‖ξ‖ ^ 2) * ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) =ᵐ[volume]
          fun ξ : Cn n =>
            ENNReal.ofReal (1 / Real.pi ^ 2) *
              ∑ j : Fin n, ‖((𝓕 (g.ofLp (eraseTop j)) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
        filter_upwards [hf_u_fourier, hg_all] with ξ hfu hgj
        have hpt := topDegree_fourier_norm_sq_eq hq z₀ R' hD_open hDB hu hug ξ
        have hpi_ne : Real.pi ^ 2 ≠ 0 := (sq_pos_of_pos Real.pi_pos).ne'
        have hpt_div : ‖ξ‖ ^ 2 * ‖𝓕 ((f_u : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 =
            (1 / Real.pi ^ 2) *
              ∑ j : Fin n, ‖𝓕 ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 := by
          calc ‖ξ‖ ^ 2 * ‖𝓕 ((f_u : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2
              = (1 / Real.pi ^ 2) *
                  (Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖𝓕 ((f_u : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2) := by
                field_simp [hpi_ne]
            _ = (1 / Real.pi ^ 2) *
                  ∑ j : Fin n, ‖𝓕 ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2 := by
                rw [hpt]
        have hl : ENNReal.ofReal (‖ξ‖ ^ 2) * ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 =
            ENNReal.ofReal (‖ξ‖ ^ 2 * ‖𝓕 ((f_u : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2) := by
          rw [hfu, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
            ← ENNReal.ofReal_mul (sq_nonneg ‖ξ‖)]
        have hr : ENNReal.ofReal (1 / Real.pi ^ 2) *
              (∑ j : Fin n, ‖((𝓕 (g.ofLp (eraseTop j)) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) =
            ENNReal.ofReal ((1 / Real.pi ^ 2) *
              ∑ j : Fin n, ‖𝓕 ((g.ofLp (eraseTop j) : L2Fn n) : Cn n → ℂ) ξ‖ ^ 2) := by
          rw [ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
          congr 1
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hgj j, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        rw [hl, hr, hpt_div]
      have h_sum_meas : AEMeasurable
          (fun ξ : Cn n =>
            ∑ j : Fin n, ‖((𝓕 (g.ofLp (eraseTop j)) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) volume := by
        have hfn : (fun ξ : Cn n =>
            ∑ j : Fin n, ‖((𝓕 (g.ofLp (eraseTop j)) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) =
            ∑ j : Fin n, fun ξ : Cn n =>
              ‖((𝓕 (g.ofLp (eraseTop j)) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
          ext ξ
          simp
        rw [hfn]
        exact Finset.aemeasurable_sum Finset.univ fun j _ =>
          (Lp.aestronglyMeasurable (𝓕 (g.ofLp (eraseTop j)) : L2Fn n)).enorm.pow_const 2
      dsimp only [I_deriv]
      rw [lintegral_congr_ae hae_eq, lintegral_const_mul'' _ h_sum_meas,
        lintegral_finsetSum' Finset.univ (fun j _ =>
          (Lp.aestronglyMeasurable (𝓕 (g.ofLp (eraseTop j)) : L2Fn n)).enorm.pow_const 2)]
      have h_each_planch : (∑ j : Fin n,
          ∫⁻ ξ : Cn n, ‖((𝓕 (g.ofLp (eraseTop j)) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) =
          ENNReal.ofReal (∑ j : Fin n, ‖g.ofLp (eraseTop j)‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [L2Fn.lintegral_enorm_sq (𝓕 (g.ofLp (eraseTop j)) : L2Fn n),
          MeasureTheory.Lp.norm_fourier_eq]
      rw [h_each_planch, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hg_sum_le (by positivity))
    -- Low/high-frequency Poincaré bound on `S = ball 0 ρ`
    let S : Set (Cn n) := Metric.ball (0 : Cn n) ρ
    have hlow : (∫⁻ ξ in S, ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖f_u‖ ^ 2) := by
      have hae_bound : ∀ᵐ ξ ∂(volume.restrict S),
          ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (V * ‖f_u‖ ^ 2) := by
        filter_upwards [ae_restrict_of_ae hf_u_fourier] with ξ hξ
        rw [hξ, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        exact ENNReal.ofReal_le_ofReal
          (norm_fourier_sq_le_vol_mul_norm_sq z₀ R' f_u (hu_B topIdx) ξ)
      have hS_vol : volume S = ENNReal.ofReal (ρ ^ (2 * n) * V₁) := by
        rw [Measure.addHaar_ball_of_pos volume (0 : Cn n) hρ_pos, finrank_real_cn n]
        have hb1_lt : volume (Metric.ball (0 : Cn n) 1) < ⊤ := measure_ball_lt_top
        rw [← ENNReal.ofReal_toReal hb1_lt.ne, ← ENNReal.ofReal_mul (pow_nonneg hρ_pos.le _)]
      have h_pow_le : ρ ^ (2 * n) ≤ ρ := by
        simpa using pow_le_pow_of_le_one hρ_pos.le hρ_le_one h2n_pos
      have h_prod_le : V * V₁ * ρ ^ (2 * n) ≤ (1 / 2 : ℝ) := by
        have h1 : V * V₁ * ρ ^ (2 * n) ≤ V * V₁ * ρ :=
          mul_le_mul_of_nonneg_left h_pow_le (mul_nonneg hV_nonneg hV₁_nonneg)
        have h2 : V * V₁ * ρ ≤ V * V₁ * (1 / (2 * (V * V₁ + 1))) :=
          mul_le_mul_of_nonneg_left hρ_le_inv (mul_nonneg hV_nonneg hV₁_nonneg)
        have h3 : V * V₁ * (1 / (2 * (V * V₁ + 1))) ≤ 1 / 2 := by
          have hden : 0 < 2 * (V * V₁ + 1) := by positivity
          rw [mul_one_div, div_le_div_iff₀ hden zero_lt_two]
          linarith
        exact h1.trans (h2.trans h3)
      calc (∫⁻ ξ in S, ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2)
          ≤ ∫⁻ _ in S, ENNReal.ofReal (V * ‖f_u‖ ^ 2) := lintegral_mono_ae hae_bound
        _ = ENNReal.ofReal (V * ‖f_u‖ ^ 2) * volume S := by simp
        _ = ENNReal.ofReal ((V * V₁ * ρ ^ (2 * n)) * ‖f_u‖ ^ 2) := by
            rw [hS_vol, ← ENNReal.ofReal_mul (mul_nonneg hV_nonneg (sq_nonneg _))]
            congr 1
            ring
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ‖f_u‖ ^ 2) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h_prod_le (sq_nonneg _))
    have hhigh : (∫⁻ ξ in Sᶜ, ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) ≤
        ENNReal.ofReal ((1 / (ρ ^ 2 * Real.pi ^ 2)) * ‖g‖ ^ 2) := by
      have hae_sc : ∀ᵐ ξ ∂(volume.restrict Sᶜ),
          ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 ≤
            ENNReal.ofReal (1 / ρ ^ 2) *
              (ENNReal.ofReal (‖ξ‖ ^ 2) * ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) := by
        filter_upwards [ae_restrict_mem measurableSet_ball.compl] with ξ hξ
        have hρ_le_norm : ρ ≤ ‖ξ‖ := by
          have hnot : ξ ∉ Metric.ball (0 : Cn n) ρ := hξ
          rw [Metric.mem_ball, dist_zero_right] at hnot
          exact not_lt.mp hnot
        have h_one_le : (1 : ℝ) ≤ (1 / ρ ^ 2) * ‖ξ‖ ^ 2 := by
          rw [one_div_mul_eq_div, one_le_div (sq_pos_of_pos hρ_pos)]
          exact pow_le_pow_left₀ hρ_pos.le hρ_le_norm 2
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        calc ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
            = ENNReal.ofReal 1 * ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by simp
          _ ≤ ENNReal.ofReal ((1 / ρ ^ 2) * ‖ξ‖ ^ 2) *
                ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
              gcongr
      have h_int_meas : AEMeasurable
          (fun ξ : Cn n =>
            ENNReal.ofReal (‖ξ‖ ^ 2) * ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2)
          (volume.restrict Sᶜ) :=
        ((continuous_norm.pow 2).measurable.ennreal_ofReal.aemeasurable.mul hf_u_meas).restrict
      calc (∫⁻ ξ in Sᶜ, ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2)
          ≤ ∫⁻ ξ in Sᶜ, ENNReal.ofReal (1 / ρ ^ 2) *
              (ENNReal.ofReal (‖ξ‖ ^ 2) * ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) :=
            lintegral_mono_ae hae_sc
        _ = ENNReal.ofReal (1 / ρ ^ 2) *
              ∫⁻ ξ in Sᶜ, ENNReal.ofReal (‖ξ‖ ^ 2) * ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 :=
            lintegral_const_mul'' _ h_int_meas
        _ ≤ ENNReal.ofReal (1 / ρ ^ 2) * I_deriv := by
            gcongr
            exact setLIntegral_le_lintegral _ _
        _ ≤ ENNReal.ofReal (1 / ρ ^ 2) * ENNReal.ofReal ((1 / Real.pi ^ 2) * ‖g‖ ^ 2) := by
            gcongr
        _ = ENNReal.ofReal ((1 / (ρ ^ 2 * Real.pi ^ 2)) * ‖g‖ ^ 2) := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            ring
    have hfu_bound_enn : ENNReal.ofReal (‖f_u‖ ^ 2) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ‖f_u‖ ^ 2 + (1 / (ρ ^ 2 * Real.pi ^ 2)) * ‖g‖ ^ 2) := by
      have hplanch : ENNReal.ofReal (‖f_u‖ ^ 2) =
          (∫⁻ ξ in S, ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) +
            ∫⁻ ξ in Sᶜ, ‖((𝓕 f_u : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
        rw [lintegral_add_compl _ measurableSet_ball, L2Fn.lintegral_enorm_sq (𝓕 f_u : L2Fn n),
          MeasureTheory.Lp.norm_fourier_eq]
      rw [hplanch, ENNReal.ofReal_add (by positivity) (by positivity)]
      exact add_le_add hlow hhigh
    have hfu_bound_real : ‖f_u‖ ^ 2 ≤ (2 / (ρ ^ 2 * Real.pi ^ 2)) * ‖g‖ ^ 2 := by
      have hineq := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hfu_bound_enn
      have h2 : (2 / (ρ ^ 2 * Real.pi ^ 2)) * ‖g‖ ^ 2 =
          2 * ((1 / (ρ ^ 2 * Real.pi ^ 2)) * ‖g‖ ^ 2) := by ring
      linarith
    rw [hsob_eq, hsob_split]
    calc ENNReal.ofReal (‖f_u‖ ^ 2) + I_deriv
        ≤ ENNReal.ofReal ((2 / (ρ ^ 2 * Real.pi ^ 2)) * ‖g‖ ^ 2) +
            ENNReal.ofReal ((1 / Real.pi ^ 2) * ‖g‖ ^ 2) :=
          add_le_add (ENNReal.ofReal_le_ofReal hfu_bound_real) hI_deriv_le
      _ = ENNReal.ofReal (C * ‖g‖ ^ 2) := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          dsimp only [C]
          ring

end CConvexGromov.Paper
