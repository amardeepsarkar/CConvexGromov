import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Cited.Mkh
import CConvexGromov.Cited.HormanderExhaustion
import CConvexGromov.Paper.S08.Lem_8_3
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 9.1: Matrix-weighted estimate (`[thm:matrix]`)
-/

namespace CConvexGromov.Paper

section Aux

open CConvexGromov MeasureTheory Filter Set ContinuousLinearMap
open scoped ContDiff ENNReal InnerProductSpace Topology Convolution

/-! ### Section 1: Differential-operator regularity, translation, and exponential chain rule -/

private lemma continuous_dPartial_of_contDiff2 {n : ℕ} {ψ : Cn n → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (j : Fin n) :
    Continuous (dPartial j (fun y => (ψ y : ℂ))) :=
  (contDiff_dPartial (Complex.ofRealCLM.contDiff.comp hψ) (m := 1) (by norm_num) j).continuous

private lemma continuous_ddbarTest_of_contDiff2 {n : ℕ} {ψ : Cn n → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (j k : Fin n) :
    Continuous (ddbarTest ψ j k) := by
  unfold ddbarTest
  exact (contDiff_dPartial
    (contDiff_dbarPartial (Complex.ofRealCLM.contDiff.comp hψ) (m := 1) (by norm_num) k)
    (m := 0) (by norm_num) j).continuous

private lemma fderiv_comp_add_right {n : ℕ} {g : Cn n → ℂ}
    (hg : Differentiable ℝ g) (y z : Cn n) :
    fderiv ℝ (fun w => g (w + y)) z = fderiv ℝ g (z + y) :=
  ((hg (z + y)).hasFDerivAt.comp z ((hasFDerivAt_id z).add_const y)).fderiv

private lemma ddbarTest_comp_add_right {n : ℕ} {χ : Cn n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (j k : Fin n) (y z : Cn n) :
    ddbarTest (fun w => χ (w + y)) j k z = ddbarTest χ j k (z + y) := by
  let χc : Cn n → ℂ := fun w => (χ w : ℂ)
  have hχc : ContDiff ℝ ∞ χc := Complex.ofRealCLM.contDiff.comp hχ
  have hχc_diff : Differentiable ℝ χc := hχc.differentiable (by simp)
  have hdbar_eq : dbarPartial k (fun w => (χ (w + y) : ℂ)) =
      fun w => dbarPartial k χc (w + y) := by
    ext w
    unfold dbarPartial
    change (1 / 2 : ℂ) * (fderiv ℝ (fun u => χc (u + y)) w (EuclideanSpace.single k 1) +
        Complex.I * fderiv ℝ (fun u => χc (u + y)) w (EuclideanSpace.single k Complex.I)) = _
    rw [fderiv_comp_add_right hχc_diff y w]
  have hdbar_smooth : ContDiff ℝ ∞ (dbarPartial k χc) :=
    contDiff_dbarPartial hχc (m := ∞) (by simp) k
  have hdbar_diff : Differentiable ℝ (dbarPartial k χc) :=
    hdbar_smooth.differentiable (by simp)
  unfold ddbarTest
  rw [hdbar_eq]
  unfold dPartial
  rw [fderiv_comp_add_right hdbar_diff y z]

private lemma dPartial_fun_mul {n : ℕ} {A B : Cn n → ℂ} {x : Cn n}
    (hA : DifferentiableAt ℝ A x) (hB : DifferentiableAt ℝ B x) (j : Fin n) :
    dPartial j (fun y => A y * B y) x =
      dPartial j A x * B x + A x * dPartial j B x := by
  have hfd : fderiv ℝ (fun y => A y * B y) x = A x • fderiv ℝ B x + B x • fderiv ℝ A x :=
    (hA.hasFDerivAt.fun_mul hB.hasFDerivAt).fderiv
  unfold dPartial
  rw [hfd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma dPartial_const_mul_exp {n : ℕ} {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (t : ℝ) (j : Fin n) (x : Cn n) :
    dPartial j (fun y => ((t * Real.exp (ψ y) : ℝ) : ℂ)) x =
      ((t * Real.exp (ψ x) : ℝ) : ℂ) * dPartial j (fun y => (ψ y : ℂ)) x := by
  have hdψ : DifferentiableAt ℝ ψ x := (hψ.differentiable (by decide)) x
  have hφ_fd : fderiv ℝ (fun y => t * Real.exp (ψ y)) x =
      (t * Real.exp (ψ x)) • fderiv ℝ ψ x := by
    have h1 : HasFDerivAt (fun y => t * Real.exp (ψ y))
        (t • (Real.exp (ψ x) • fderiv ℝ ψ x)) x :=
      (hdψ.hasFDerivAt.exp).const_mul t
    simpa [smul_smul] using h1.fderiv
  unfold dPartial
  rw [fderiv_ofReal_comp (fun y => t * Real.exp (ψ y)) x, fderiv_ofReal_comp ψ x, hφ_fd]
  simp only [ContinuousLinearMap.comp_apply, smul_apply,
    Complex.ofRealCLM_apply, smul_eq_mul, Complex.ofReal_mul]
  ring

private lemma dPhiContract_const_mul_exp {n q : ℕ} {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (t : ℝ) (v : L2Form n (q + 1)) (K : MultiIdx n q) (x : Cn n) :
    dPhiContract (fun y => t * Real.exp (ψ y)) v K x =
      ((t * Real.exp (ψ x) : ℝ) : ℂ) * dPhiContract ψ v K x := by
  unfold dPhiContract
  simp only [dPartial_const_mul_exp hψ t _ x]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

private lemma ddbarTest_const_mul_exp {n : ℕ} {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (t : ℝ) (j k : Fin n) (x : Cn n) :
    ddbarTest (fun y => t * Real.exp (ψ y)) j k x =
      ((t * Real.exp (ψ x) : ℝ) : ℂ) *
        (ddbarTest ψ j k x +
          dPartial j (fun y => (ψ y : ℂ)) x * star (dPartial k (fun y => (ψ y : ℂ)) x)) := by
  let φ : Cn n → ℝ := fun y => t * Real.exp (ψ y)
  let g : Cn n → ℂ := fun y => ((φ y : ℝ) : ℂ)
  let h : Cn n → ℂ := dbarPartial k (fun y => (ψ y : ℂ))
  have hdbar_φ : dbarPartial k g = fun y => g y * h y := by
    ext y
    rw [← star_dPartial_ofReal φ k y, dPartial_const_mul_exp hψ t k y, star_mul,
      star_dPartial_ofReal ψ k y]
    have hg_self : star (g y) = g y := by simp [g]
    rw [hg_self]
    exact mul_comm _ _
  have hg_diff : DifferentiableAt ℝ g x := by
    have hφ_c2 : ContDiff ℝ 2 φ := contDiff_const.mul hψ.exp
    exact ((Complex.ofRealCLM.contDiff.comp hφ_c2).differentiable (by decide)) x
  have hh_diff : DifferentiableAt ℝ h x := by
    have hh_c1 : ContDiff ℝ 1 h :=
      contDiff_dbarPartial (Complex.ofRealCLM.contDiff.comp hψ) (m := 1) (by norm_num) k
    exact (hh_c1.differentiable one_ne_zero) x
  change dPartial j (dbarPartial k g) x = _
  rw [hdbar_φ, dPartial_fun_mul hg_diff hh_diff j]
  have hdg : dPartial j g x = g x * dPartial j (fun y => (ψ y : ℂ)) x :=
    dPartial_const_mul_exp hψ t j x
  have hdh : dPartial j h x = ddbarTest ψ j k x := rfl
  have hh_star : h x = star (dPartial k (fun y => (ψ y : ℂ)) x) :=
    (star_dPartial_ofReal ψ k x).symm
  rw [hdg, hdh, hh_star]
  dsimp [g, φ]
  ring

private lemma leviFormForm_const_mul_exp {n q : ℕ} {ψ : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ)
    (t : ℝ) (v : L2Form n (q + 1)) (x : Cn n) :
    leviFormForm (fun y => t * Real.exp (ψ y)) v x =
      (t * Real.exp (ψ x)) *
        (leviFormForm ψ v x + ∑ K : MultiIdx n q, ‖dPhiContract ψ v K x‖ ^ 2) := by
  let η : MultiIdx n (q + 1) → ℂ := fun I => ((v.ofLp I : L2Fn n) : Cn n → ℂ) x
  let w : Fin n → ℂ := fun j => dPartial j (fun y => (ψ y : ℂ)) x
  have ofReal_mul_re : ∀ (r : ℝ) (z : ℂ), ((r : ℂ) * z).re = r * z.re :=
    fun r z => by simp [Complex.mul_re]
  unfold leviFormForm
  dsimp only
  simp_rw [ddbarTest_const_mul_exp hψ t _ _ x]
  have hK : ∀ K : MultiIdx n q,
      (∑ j : Fin n, ∑ k : Fin n,
        (((t * Real.exp (ψ x) : ℝ) : ℂ) * (ddbarTest ψ j k x + w j * star (w k)) *
          formCoeffExt η j K * star (formCoeffExt η k K)).re) =
      (t * Real.exp (ψ x)) *
        ((∑ j : Fin n, ∑ k : Fin n,
          (ddbarTest ψ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) +
          ‖dPhiContract ψ v K x‖ ^ 2) := by
    intro K
    have hsplit : ∀ j k : Fin n,
        (((t * Real.exp (ψ x) : ℝ) : ℂ) * (ddbarTest ψ j k x + w j * star (w k)) *
          formCoeffExt η j K * star (formCoeffExt η k K)).re =
        (t * Real.exp (ψ x)) *
          ((ddbarTest ψ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re +
            ((w j * formCoeffExt η j K) * star (w k * formCoeffExt η k K)).re) := by
      intro j k
      have halg :
          ((t * Real.exp (ψ x) : ℝ) : ℂ) * (ddbarTest ψ j k x + w j * star (w k)) *
            formCoeffExt η j K * star (formCoeffExt η k K) =
          ((t * Real.exp (ψ x) : ℝ) : ℂ) *
            (ddbarTest ψ j k x * formCoeffExt η j K * star (formCoeffExt η k K) +
              (w j * formCoeffExt η j K) * star (w k * formCoeffExt η k K)) := by
        simp only [star_mul]
        ring
      rw [halg, ofReal_mul_re, Complex.add_re]
    simp_rw [hsplit, ← Finset.mul_sum, Finset.sum_add_distrib]
    congr 2
    have hsum_re :
        (∑ j : Fin n, ∑ k : Fin n,
          ((w j * formCoeffExt η j K) * star (w k * formCoeffExt η k K)).re) =
        ((∑ j : Fin n, w j * formCoeffExt η j K) *
          star (∑ k : Fin n, w k * formCoeffExt η k K)).re := by
      simp_rw [← Complex.re_sum]
      congr 1
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_sum, Finset.mul_sum]
    rw [hsum_re]
    have hcontract : (∑ j : Fin n, w j * formCoeffExt η j K) = dPhiContract ψ v K x := rfl
    rw [hcontract, Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  calc (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
          (((t * Real.exp (ψ x) : ℝ) : ℂ) * (ddbarTest ψ j k x + w j * star (w k)) *
            formCoeffExt η j K * star (formCoeffExt η k K)).re)
      = ∑ K : MultiIdx n q, (t * Real.exp (ψ x)) *
          ((∑ j : Fin n, ∑ k : Fin n,
            (ddbarTest ψ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) +
            ‖dPhiContract ψ v K x‖ ^ 2) := Finset.sum_congr rfl fun K _ => hK K
    _ = (t * Real.exp (ψ x)) *
          ((∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
            (ddbarTest ψ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) +
            ∑ K : MultiIdx n q, ‖dPhiContract ψ v K x‖ ^ 2) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]

/-! ### Section 2: Pointwise Hessian inequality and smooth-weight subdomain MKH estimate -/

private lemma hess_pointwise_of_contDiff2 {n q : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {ψ b : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ) (hb : ContinuousOn b U)
    (hhess : HessGeOn (q := q) U ψ b) {x₀ : Cn n} (hx₀ : x₀ ∈ U)
    (η : MultiIdx n (q + 1) → ℂ) :
    b x₀ * (∑ I, ‖η I‖ ^ 2) ≤
      (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
        ddbarTest ψ j k x₀ * formCoeffExt η j K * star (formCoeffExt η k K)).re := by
  let H : Cn n → ℝ := fun x =>
    (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest ψ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re
  let S : ℝ := ∑ I, ‖η I‖ ^ 2
  let F : Cn n → ℝ := fun x => H x - b x * S
  suffices hF0 : 0 ≤ F x₀ from sub_nonneg.mp hF0
  by_contra hlt
  push Not at hlt
  have hH_cont : Continuous H :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun K _ =>
      continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        (((continuous_ddbarTest_of_contDiff2 hψ j k).mul continuous_const).mul continuous_const))
  have hF_cont : ContinuousOn F U :=
    hH_cont.continuousOn.sub (hb.mul continuousOn_const)
  let c : ℝ := -F x₀ / 2
  have hc_pos : 0 < c := by dsimp [c]; linarith
  have hlt_c : F x₀ < -c := by dsimp [c]; linarith
  have hF_at : ContinuousAt F x₀ := hF_cont.continuousAt (hU.mem_nhds hx₀)
  have hnhds : U ∩ {x | F x < -c} ∈ 𝓝 x₀ :=
    Filter.inter_mem (hU.mem_nhds hx₀) (hF_at.preimage_mem_nhds (Iio_mem_nhds hlt_c))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
  obtain ⟨χ, htsupp_B, hsupp, hχ, hrange, hχ_x₀⟩ :=
    exists_contDiff_tsupport_subset (n := (⊤ : ℕ∞)) (Metric.ball_mem_nhds x₀ hδ_pos)
  have htsupp_U : tsupport χ ⊆ U :=
    htsupp_B.trans (hball.trans Set.inter_subset_left)
  have hχ_nonneg : ∀ x, 0 ≤ χ x := fun x => (hrange (mem_range_self x)).1
  have hχ_int : Integrable χ volume := hχ.continuous.integrable_of_hasCompactSupport hsupp
  have hχ_int_pos : 0 < ∫ x, χ x := by
    refine (integral_pos_iff_support_of_nonneg hχ_nonneg hχ_int).mpr ?_
    exact hχ.continuous.isOpen_support.measure_pos volume
      ⟨x₀, by simp [Function.mem_support, hχ_x₀]⟩
  have h_pair := hhess η χ hχ hsupp htsupp_U hχ_nonneg
  rw [hessPairing_eq_of_contDiffOn hU hψ.contDiffOn hχ hsupp htsupp_U η] at h_pair
  change (∫ x, b x * χ x * S) ≤ ∫ x, χ x * H x at h_pair
  have hint_b : Integrable (fun x => b x * χ x * S) volume := by
    have hcont_bχ : Continuous (fun x => b x * χ x * S) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ U
      · exact ((hb.continuousAt (hU.mem_nhds hx)).mul hχ.continuous.continuousAt).mul
          continuousAt_const
      · have hx_not : x ∉ tsupport χ := fun hm => hx (htsupp_U hm)
        have h0 : (fun y => b y * χ y * S) =ᶠ[𝓝 x] 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hx_not).mono fun y hy => by simp [hy]
        exact continuousAt_const.congr h0.symm
    have hcs_bχ : HasCompactSupport (fun x => b x * χ x * S) :=
      HasCompactSupport.of_support_subset_isCompact hsupp fun x hx => by
        rw [Function.mem_support] at hx
        exact subset_tsupport χ fun h0 => hx (by simp [h0])
    exact hcont_bχ.integrable_of_hasCompactSupport hcs_bχ
  have hint_H : Integrable (fun x => χ x * H x) volume :=
    (hχ.continuous.mul hH_cont).integrable_of_hasCompactSupport hsupp.mul_right
  have hpwise : ∀ x, χ x * H x ≤ b x * χ x * S - c * χ x := by
    intro x
    by_cases hx : x ∈ tsupport χ
    · have hxB := hball (htsupp_B hx)
      have hFx : H x - b x * S ≤ -c := le_of_lt hxB.2
      have hmul := mul_le_mul_of_nonneg_left hFx (hχ_nonneg x)
      linarith
    · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport hx
      simp [h0]
  have hint_upper : Integrable (fun x => b x * χ x * S - c * χ x) volume :=
    hint_b.sub (hχ_int.const_mul c)
  have hle_int : (∫ x, χ x * H x) ≤ ∫ x, (b x * χ x * S - c * χ x) :=
    integral_mono hint_H hint_upper hpwise
  rw [integral_sub hint_b (hχ_int.const_mul c), integral_const_mul] at hle_int
  linarith [mul_pos hc_pos hχ_int_pos]

private lemma norm_formCoeffExt_sq_le_sum {n q : ℕ}
    (η : MultiIdx n (q + 1) → ℂ) (j : Fin n) (K : MultiIdx n q) :
    ‖formCoeffExt η j K‖ ^ 2 ≤ ∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2 := by
  rw [norm_formCoeffExt]
  split_ifs
  · rw [zero_pow two_ne_zero]
    exact Finset.sum_nonneg fun I _ => sq_nonneg ‖η I‖
  · exact Finset.single_le_sum (f := fun I : MultiIdx n (q + 1) => ‖η I‖ ^ 2)
      (fun I _ => sq_nonneg ‖η I‖) (Finset.mem_univ _)

private lemma norm_formCoeffExt_mul_le_sum {n q : ℕ}
    (η : MultiIdx n (q + 1) → ℂ) (j k : Fin n) (K : MultiIdx n q) :
    ‖formCoeffExt η j K‖ * ‖formCoeffExt η k K‖ ≤ ∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2 := by
  have hj := norm_formCoeffExt_sq_le_sum η j K
  have hk := norm_formCoeffExt_sq_le_sum η k K
  have h2 : 2 * (‖formCoeffExt η j K‖ * ‖formCoeffExt η k K‖) ≤
      ‖formCoeffExt η j K‖ ^ 2 + ‖formCoeffExt η k K‖ ^ 2 := by
    linarith [sq_nonneg (‖formCoeffExt η j K‖ - ‖formCoeffExt η k K‖)]
  linarith

private lemma integrableOn_continuousOn_closure_mul {n : ℕ} {U : Set (Cn n)}
    (hbU : Bornology.IsBounded U) (hU_meas : MeasurableSet U)
    {B W : Cn n → ℝ} (hB : ContinuousOn B (closure U)) (hW : Integrable W volume) :
    IntegrableOn (fun x => B x * W x) U volume := by
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · exact integrableOn_empty
  have hcl_ne : (closure U).Nonempty := hU_ne.mono subset_closure
  have hcl_comp : IsCompact (closure U) := hbU.isCompact_closure
  obtain ⟨x₀, _, hx₀⟩ := hcl_comp.exists_isMaxOn hcl_ne hB.norm
  have hmeas : AEStronglyMeasurable (fun x => B x * W x) (volume.restrict U) :=
    ((hB.mono subset_closure).aestronglyMeasurable hU_meas).mul hW.integrableOn.aestronglyMeasurable
  refine Integrable.mono' (hW.integrableOn.norm.const_mul ‖B x₀‖) hmeas ?_
  filter_upwards [ae_restrict_mem hU_meas] with x hx
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_right (hx₀ (subset_closure hx)) (norm_nonneg _)

private lemma integrableOn_leviFormForm_exp {n q : ℕ} {U : Set (Cn n)}
    (hbU : Bornology.IsBounded U) (hU_meas : MeasurableSet U)
    {φ : Cn n → ℝ} (hφ : ContDiff ℝ 2 φ) (v : L2Form n (q + 1)) :
    IntegrableOn (fun x => leviFormForm φ v x * Real.exp (-φ x)) U volume := by
  have hS_int : Integrable (fun x : Cn n =>
      ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) volume :=
    integrable_finsetSum _ fun I _ => L2Fn.integrable_norm_sq (v.ofLp I)
  have hcoeff_meas : ∀ (j : Fin n) (K : MultiIdx n q),
      AEStronglyMeasurable (fun x : Cn n =>
        formCoeffExt (fun I => ((v.ofLp I : L2Fn n) : Cn n → ℂ) x) j K) volume := by
    intro j K
    by_cases hj : j ∈ K.1
    · have h0 : (fun x : Cn n =>
          formCoeffExt (fun I => ((v.ofLp I : L2Fn n) : Cn n → ℂ) x) j K) = fun _ => 0 := by
        ext x; exact formCoeffExt_of_mem _ hj
      rw [h0]; exact aestronglyMeasurable_const
    · have heq : (fun x : Cn n =>
          formCoeffExt (fun I => ((v.ofLp I : L2Fn n) : Cn n → ℂ) x) j K) =
          fun x => wedgeSign K.1 j *
            ((v.ofLp ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩ : L2Fn n) :
              Cn n → ℂ) x := by
        ext x; exact formCoeffExt_of_notMem _ hj
      rw [heq]
      exact aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable _)
  have hlevi_meas : AEStronglyMeasurable (leviFormForm φ v) volume := by
    have hsum := Finset.aestronglyMeasurable_sum (Finset.univ : Finset (MultiIdx n q)) fun K _ =>
      Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin n)) fun j _ =>
      Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin n)) fun k _ =>
        Complex.continuous_re.comp_aestronglyMeasurable
          (((continuous_ddbarTest_of_contDiff2 hφ j k).aestronglyMeasurable.mul
            (hcoeff_meas j K)).mul (continuous_star.comp_aestronglyMeasurable (hcoeff_meas k K)))
    refine hsum.congr (Eventually.of_forall fun x => ?_)
    simp [leviFormForm, Finset.sum_apply]
  have hexp_cont : Continuous (fun x => Real.exp (-φ x)) :=
    Real.continuous_exp.comp hφ.continuous.neg
  have hprod_meas : AEStronglyMeasurable (fun x => leviFormForm φ v x * Real.exp (-φ x))
      (volume.restrict U) :=
    (hlevi_meas.mul hexp_cont.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  let B : Cn n → ℝ := fun x =>
    (∑ _K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n, ‖ddbarTest φ j k x‖) * Real.exp (-φ x)
  have hB_cont : Continuous B :=
    (continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun j _ =>
      continuous_finsetSum _ fun k _ => (continuous_ddbarTest_of_contDiff2 hφ j k).norm).mul
      hexp_cont
  have hdom : IntegrableOn (fun x => B x *
      (∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)) U volume :=
    integrableOn_continuousOn_closure_mul hbU hU_meas hB_cont.continuousOn hS_int
  refine Integrable.mono' hdom hprod_meas ?_
  filter_upwards [ae_restrict_mem hU_meas] with x _
  let η : MultiIdx n (q + 1) → ℂ := fun I => ((v.ofLp I : L2Fn n) : Cn n → ℂ) x
  have hexp_pos : 0 ≤ Real.exp (-φ x) := (Real.exp_pos _).le
  have hlevi_le : ‖leviFormForm φ v x‖ ≤
      (∑ _K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n, ‖ddbarTest φ j k x‖) *
        (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2) := by
    unfold leviFormForm
    calc ‖∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
            (ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re‖
        ≤ ∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
            ‖(ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun K _ => ?_)
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
          exact norm_sum_le _ _
      _ ≤ ∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
            ‖ddbarTest φ j k x‖ * (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2) := by
          refine Finset.sum_le_sum fun K _ => Finset.sum_le_sum fun j _ =>
            Finset.sum_le_sum fun k _ => ?_
          calc ‖(ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re‖
              ≤ ‖ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)‖ := by
                rw [Real.norm_eq_abs]
                exact Complex.abs_re_le_norm _
            _ = ‖ddbarTest φ j k x‖ * (‖formCoeffExt η j K‖ * ‖formCoeffExt η k K‖) := by
                simp [mul_assoc]
            _ ≤ ‖ddbarTest φ j k x‖ * (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2) :=
                mul_le_mul_of_nonneg_left (norm_formCoeffExt_mul_le_sum η j k K) (norm_nonneg _)
      _ = (∑ _K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n, ‖ddbarTest φ j k x‖) *
            (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2) := by
          simp_rw [Finset.sum_mul]
  rw [norm_mul, Real.norm_of_nonneg hexp_pos]
  calc ‖leviFormForm φ v x‖ * Real.exp (-φ x)
      ≤ ((∑ _K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n, ‖ddbarTest φ j k x‖) *
          (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2)) * Real.exp (-φ x) :=
        mul_le_mul_of_nonneg_right hlevi_le hexp_pos
    _ = B x * (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2) := by dsimp [B]; ring

private lemma integrableOn_dsu_add_contract_exp {n q : ℕ} {U : Set (Cn n)}
    (hbU : Bornology.IsBounded U) (hU_meas : MeasurableSet U)
    {φ : Cn n → ℝ} (hφ : ContDiff ℝ 2 φ)
    (v : L2Form n (q + 1)) (dsu : L2Form n q) :
    IntegrableOn (fun x =>
      (∑ K : MultiIdx n q,
        ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ v K x‖ ^ 2) *
        Real.exp (-φ x)) U volume := by
  have hcoeff_meas : ∀ (j : Fin n) (K : MultiIdx n q),
      AEStronglyMeasurable (fun x : Cn n =>
        formCoeffExt (fun I => ((v.ofLp I : L2Fn n) : Cn n → ℂ) x) j K) volume := by
    intro j K
    by_cases hj : j ∈ K.1
    · have h0 : (fun x : Cn n =>
          formCoeffExt (fun I => ((v.ofLp I : L2Fn n) : Cn n → ℂ) x) j K) = fun _ => 0 := by
        ext x; exact formCoeffExt_of_mem _ hj
      rw [h0]; exact aestronglyMeasurable_const
    · have heq : (fun x : Cn n =>
          formCoeffExt (fun I => ((v.ofLp I : L2Fn n) : Cn n → ℂ) x) j K) =
          fun x => wedgeSign K.1 j *
            ((v.ofLp ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩ : L2Fn n) :
              Cn n → ℂ) x := by
        ext x; exact formCoeffExt_of_notMem _ hj
      rw [heq]
      exact aestronglyMeasurable_const.mul (Lp.aestronglyMeasurable _)
  have hcontract_meas : ∀ K : MultiIdx n q, AEStronglyMeasurable (dPhiContract φ v K) volume := by
    intro K
    have hsum := Finset.aestronglyMeasurable_sum (Finset.univ : Finset (Fin n)) fun j _ =>
      (continuous_dPartial_of_contDiff2 hφ j).aestronglyMeasurable.mul (hcoeff_meas j K)
    exact hsum.congr (Eventually.of_forall fun x => by simp [dPhiContract, Finset.sum_apply])
  have hexp_cont : Continuous (fun x => Real.exp (-φ x)) :=
    Real.continuous_exp.comp hφ.continuous.neg
  have hmeas : AEStronglyMeasurable (fun x =>
      (∑ K : MultiIdx n q,
        ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ v K x‖ ^ 2) *
        Real.exp (-φ x)) (volume.restrict U) := by
    have hsum := Finset.aestronglyMeasurable_sum (Finset.univ : Finset (MultiIdx n q)) fun K _ =>
      (((Lp.aestronglyMeasurable (dsu.ofLp K)).add (hcontract_meas K)).norm.pow 2)
    exact ((hsum.congr (Eventually.of_forall fun x => by simp [Finset.sum_apply])).mul
      hexp_cont.aestronglyMeasurable).mono_measure Measure.restrict_le_self
  have hdsu_int : Integrable (fun x : Cn n =>
      ∑ K : MultiIdx n q, ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2) volume :=
    integrable_finsetSum _ fun K _ => L2Fn.integrable_norm_sq (dsu.ofLp K)
  have hv_int : Integrable (fun x : Cn n =>
      ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) volume :=
    integrable_finsetSum _ fun I _ => L2Fn.integrable_norm_sq (v.ofLp I)
  let B₁ : Cn n → ℝ := fun x => 2 * Real.exp (-φ x)
  let B₂ : Cn n → ℝ := fun x =>
    2 * (∑ _K : MultiIdx n q, (∑ j : Fin n, ‖dPartial j (fun y => (φ y : ℂ)) x‖) ^ 2) *
      Real.exp (-φ x)
  have hB₂_cont : Continuous B₂ :=
    ((continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      (continuous_finsetSum _ fun j _ =>
        (continuous_dPartial_of_contDiff2 hφ j).norm).pow 2)).mul hexp_cont)
  have hdom : IntegrableOn (fun x =>
      B₁ x * (∑ K : MultiIdx n q, ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2) +
      B₂ x * (∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)) U volume :=
    (integrableOn_continuousOn_closure_mul hbU hU_meas
      (continuous_const.mul hexp_cont).continuousOn hdsu_int).add
      (integrableOn_continuousOn_closure_mul hbU hU_meas hB₂_cont.continuousOn hv_int)
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards [ae_restrict_mem hU_meas] with x _
  let η : MultiIdx n (q + 1) → ℂ := fun I => ((v.ofLp I : L2Fn n) : Cn n → ℂ) x
  have hexp_pos : 0 ≤ Real.exp (-φ x) := (Real.exp_pos _).le
  have hsum_nonneg : 0 ≤ (∑ K : MultiIdx n q,
      ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ v K x‖ ^ 2) * Real.exp (-φ x) :=
    mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) hexp_pos
  rw [Real.norm_of_nonneg hsum_nonneg]
  have hK_bound : ∀ K : MultiIdx n q,
      ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ v K x‖ ^ 2 ≤
      2 * ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2 +
      2 * ((∑ j : Fin n, ‖dPartial j (fun y => (φ y : ℂ)) x‖) ^ 2 *
        (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2)) := by
    intro K
    let aK := ((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x
    let bK := dPhiContract φ v K x
    have hpara := parallelogram_law_with_norm (𝕜 := ℂ) aK bK
    have htwo : ‖aK + bK‖ ^ 2 ≤ 2 * ‖aK‖ ^ 2 + 2 * ‖bK‖ ^ 2 := by
      linarith [sq_nonneg ‖aK - bK‖, hpara]
    have hbK_le : ‖bK‖ ≤ (∑ j : Fin n, ‖dPartial j (fun y => (φ y : ℂ)) x‖) *
        Real.sqrt (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2) := by
      dsimp [bK, dPhiContract]
      calc ‖∑ j : Fin n, dPartial j (fun y => (φ y : ℂ)) x * formCoeffExt η j K‖
          ≤ ∑ j : Fin n, ‖dPartial j (fun y => (φ y : ℂ)) x * formCoeffExt η j K‖ :=
            norm_sum_le _ _
        _ ≤ ∑ j : Fin n, ‖dPartial j (fun y => (φ y : ℂ)) x‖ *
            Real.sqrt (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left
              (Real.le_sqrt_of_sq_le (norm_formCoeffExt_sq_le_sum η j K)) (norm_nonneg _)
        _ = (∑ j : Fin n, ‖dPartial j (fun y => (φ y : ℂ)) x‖) *
            Real.sqrt (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2) := (Finset.sum_mul _ _ _).symm
    have hbK_sq : ‖bK‖ ^ 2 ≤
        (∑ j : Fin n, ‖dPartial j (fun y => (φ y : ℂ)) x‖) ^ 2 *
          (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2) := by
      calc ‖bK‖ ^ 2
          ≤ ((∑ j : Fin n, ‖dPartial j (fun y => (φ y : ℂ)) x‖) *
              Real.sqrt (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2)) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hbK_le 2
        _ = (∑ j : Fin n, ‖dPartial j (fun y => (φ y : ℂ)) x‖) ^ 2 *
              (Real.sqrt (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2)) ^ 2 := mul_pow _ _ 2
        _ = (∑ j : Fin n, ‖dPartial j (fun y => (φ y : ℂ)) x‖) ^ 2 *
              (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2) := by
            rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    linarith
  have hsum_le := Finset.sum_le_sum fun K (_ : K ∈ Finset.univ) => hK_bound K
  have hmul := mul_le_mul_of_nonneg_right hsum_le hexp_pos
  refine hmul.trans_eq ?_
  dsimp only [B₁, B₂, η]
  simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
  ring

/-- **Step 2 of Theorem 9.1**: Smooth weight `ψ ∈ C²(ℂⁿ)` with `0 ≤ ψ ≤ 1` on a smoothly bounded
pseudoconvex open set `U`. -/
private lemma smooth_subdomain_estimate {n q : ℕ} {U : Set (Cn n)}
    (hbU : Bornology.IsBounded U) (hpcU : IsPseudoconvex U) (hsU : HasSmoothBoundary U)
    {ψ b : Cn n → ℝ} (hψ : ContDiff ℝ 2 ψ) (hψ_bound : ∀ x ∈ U, 0 ≤ ψ x ∧ ψ x ≤ 1)
    (hb_cont : ContinuousOn b (closure U)) (hb_nonneg : ∀ x ∈ U, 0 ≤ b x)
    (hhess : HessGeOn (q := q) U ψ b)
    (v : L2Form n (q + 1)) (hv : InV U v) :
    (∫ x in U, b x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) ≤
      16 * Real.exp (5 / 4) * Qform U v := by
  have hU_open : IsOpen U := hpcU.isOpen
  have hU_meas : MeasurableSet U := hU_open.measurableSet
  rcases hv with ⟨hv_supp, ⟨dv, hdv⟩, ⟨dsv, hdsv⟩⟩
  let t : ℝ := (4 * Real.exp 1)⁻¹
  have ht_pos : 0 < t := by positivity
  let φ : Cn n → ℝ := fun x => t * Real.exp (ψ x)
  have hφ_c2 : ContDiff ℝ 2 φ := contDiff_const.mul hψ.exp
  have hmkh := Cited.morreyKohnHormander U hbU hpcU hsU φ hφ_c2 v dv dsv
    ⟨hv_supp, ⟨dv, hdv⟩, ⟨dsv, hdsv⟩⟩ hdv hdsv
  -- Pointwise bounds on `U`
  have hφ_bounds : ∀ x ∈ U, t ≤ φ x ∧ φ x ≤ 1 / 4 := by
    intro x hx
    have h01 := hψ_bound x hx
    constructor
    · dsimp [φ]
      exact le_mul_of_one_le_right ht_pos.le (Real.one_le_exp h01.1)
    · dsimp [φ, t]
      have hexp_le : Real.exp (ψ x) ≤ Real.exp 1 := Real.exp_le_exp.mpr h01.2
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hmul := mul_le_mul_of_nonneg_left hexp_le ht_pos.le
      have h14 : (4 * Real.exp 1)⁻¹ * Real.exp 1 = (1 / 4 : ℝ) := by
        field_simp [he_pos.ne']
      dsimp [t] at hmul
      linarith
  have hexp_bounds : ∀ x ∈ U, Real.exp (-1 / 4) ≤ Real.exp (-φ x) ∧ Real.exp (-φ x) ≤ 1 := by
    intro x hx
    have hφx := hφ_bounds x hx
    refine ⟨Real.exp_le_exp.mpr (by linarith), ?_⟩
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hψ_levi_ge : ∀ x ∈ U,
      b x * (∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) ≤
        leviFormForm ψ v x := by
    intro x hx
    have hp := hess_pointwise_of_contDiff2 hU_open hψ (hb_cont.mono subset_closure) hhess hx
      (fun I => ((v.ofLp I : L2Fn n) : Cn n → ℂ) x)
    simpa [leviFormForm, Complex.re_sum] using hp
  have hφ_levi_ge : ∀ x ∈ U,
      t * (b x * (∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)) ≤
        leviFormForm φ v x ∧ 0 ≤ leviFormForm φ v x := by
    intro x hx
    have h0_bv : 0 ≤ b x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2 :=
      mul_nonneg (hb_nonneg x hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h0_levi : 0 ≤ leviFormForm ψ v x := h0_bv.trans (hψ_levi_ge x hx)
    have h0_contract : 0 ≤ ∑ K : MultiIdx n q, ‖dPhiContract ψ v K x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hchain := leviFormForm_const_mul_exp hψ t v x
    change leviFormForm φ v x = φ x * (leviFormForm ψ v x +
      ∑ K : MultiIdx n q, ‖dPhiContract ψ v K x‖ ^ 2) at hchain
    have hφx_ge_t : t ≤ φ x := (hφ_bounds x hx).1
    have hφx_nonneg : 0 ≤ φ x := ht_pos.le.trans hφx_ge_t
    have h_lower :
        t * (b x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) ≤
          leviFormForm φ v x := by
      rw [hchain]
      calc t * (b x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)
          ≤ φ x * (b x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) :=
            mul_le_mul_of_nonneg_right hφx_ge_t h0_bv
        _ ≤ φ x * leviFormForm ψ v x :=
            mul_le_mul_of_nonneg_left (hψ_levi_ge x hx) hφx_nonneg
        _ ≤ φ x * (leviFormForm ψ v x + ∑ K : MultiIdx n q, ‖dPhiContract ψ v K x‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right h0_contract) hφx_nonneg
    exact ⟨h_lower, (mul_nonneg ht_pos.le h0_bv).trans h_lower⟩
  have hcontract_le : ∀ x ∈ U,
      (∑ K : MultiIdx n q, ‖dPhiContract φ v K x‖ ^ 2) ≤ (1 / 4) * leviFormForm φ v x := by
    intro x hx
    have hφx := hφ_bounds x hx
    have hφx_nonneg : 0 ≤ φ x := ht_pos.le.trans hφx.1
    have h0_bv : 0 ≤ b x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2 :=
      mul_nonneg (hb_nonneg x hx) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have h0_levi : 0 ≤ leviFormForm ψ v x := h0_bv.trans (hψ_levi_ge x hx)
    have hchain := leviFormForm_const_mul_exp hψ t v x
    change leviFormForm φ v x = φ x * (leviFormForm ψ v x +
      ∑ K : MultiIdx n q, ‖dPhiContract ψ v K x‖ ^ 2) at hchain
    have hsum_eq : (∑ K : MultiIdx n q, ‖dPhiContract φ v K x‖ ^ 2) =
        (φ x) ^ 2 * ∑ K : MultiIdx n q, ‖dPhiContract ψ v K x‖ ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun K _ => ?_
      have hc := dPhiContract_const_mul_exp hψ t v K x
      change dPhiContract φ v K x = ((φ x : ℝ) : ℂ) * dPhiContract ψ v K x at hc
      rw [hc, norm_mul, Complex.norm_of_nonneg hφx_nonneg, mul_pow]
    rw [hsum_eq, hchain]
    have hsq : (φ x) ^ 2 ≤ (1 / 4) * φ x := by nlinarith [hφx.2, hφx_nonneg]
    have h0_c : 0 ≤ ∑ K : MultiIdx n q, ‖dPhiContract ψ v K x‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc (φ x) ^ 2 * ∑ K : MultiIdx n q, ‖dPhiContract ψ v K x‖ ^ 2
        ≤ ((1 / 4) * φ x) * ∑ K : MultiIdx n q, ‖dPhiContract ψ v K x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hsq h0_c
      _ ≤ (1 / 4) * (φ x * (leviFormForm ψ v x +
            ∑ K : MultiIdx n q, ‖dPhiContract ψ v K x‖ ^ 2)) := by
          nlinarith [mul_nonneg hφx_nonneg h0_levi]
  -- Integrability of all terms on `U`
  have hint_levi : IntegrableOn (fun x => leviFormForm φ v x * Real.exp (-φ x)) U volume :=
    integrableOn_leviFormForm_exp hbU hU_meas hφ_c2 v
  have hint_bv : IntegrableOn (fun x =>
      b x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) U volume :=
    integrableOn_continuousOn_closure_mul hbU hU_meas hb_cont
      (integrable_finsetSum _ fun I _ => L2Fn.integrable_norm_sq (v.ofLp I))
  have hint_dv : Integrable (fun x : Cn n =>
      ∑ J : MultiIdx n (q + 1 + 1), ‖((dv.ofLp J : L2Fn n) : Cn n → ℂ) x‖ ^ 2) volume :=
    integrable_finsetSum _ fun J _ => L2Fn.integrable_norm_sq (dv.ofLp J)
  have hint_dv_exp : IntegrableOn (fun x =>
      (∑ J : MultiIdx n (q + 1 + 1), ‖((dv.ofLp J : L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
        Real.exp (-φ x)) U volume := by
    simpa [mul_comm] using
      integrableOn_continuousOn_closure_mul hbU hU_meas
        (Real.continuous_exp.comp hφ_c2.continuous.neg).continuousOn hint_dv
  have hint_dsv : Integrable (fun x : Cn n =>
      ∑ K : MultiIdx n q, ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2) volume :=
    integrable_finsetSum _ fun K _ => L2Fn.integrable_norm_sq (dsv.ofLp K)
  have hint_dsv_contract : IntegrableOn (fun x =>
      (∑ K : MultiIdx n q,
        ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ v K x‖ ^ 2) *
        Real.exp (-φ x)) U volume :=
    integrableOn_dsu_add_contract_exp hbU hU_meas hφ_c2 v dsv
  -- Upper bounds on the two RHS integrals in `morreyKohnHormander`
  have hrhs1 :
      (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
        ‖((dv.ofLp J : L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x)) ≤ ‖dv‖ ^ 2 := by
    calc (∫ x in U, (∑ J : MultiIdx n (q + 1 + 1),
            ‖((dv.ofLp J : L2Fn n) : Cn n → ℂ) x‖ ^ 2) * Real.exp (-φ x))
        ≤ ∫ x in U, ∑ J : MultiIdx n (q + 1 + 1),
            ‖((dv.ofLp J : L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by
          refine setIntegral_mono_on hint_dv_exp hint_dv.integrableOn hU_meas fun x hx => ?_
          have h0 : 0 ≤ ∑ J : MultiIdx n (q + 1 + 1),
              ‖((dv.ofLp J : L2Fn n) : Cn n → ℂ) x‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ => sq_nonneg _
          exact mul_le_of_le_one_right h0 (hexp_bounds x hx).2
      _ = ‖dv‖ ^ 2 := hdv.1.setIntegral_sum_norm_sq hU_meas
  have hrhs2 :
      (∫ x in U, (∑ K : MultiIdx n q,
        ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ v K x‖ ^ 2) *
        Real.exp (-φ x)) ≤
      2 * ‖dsv‖ ^ 2 + (1 / 2) * (∫ x in U, leviFormForm φ v x * Real.exp (-φ x)) := by
    have hint_upper : IntegrableOn (fun x =>
        2 * (∑ K : MultiIdx n q, ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2) +
        (1 / 2) * (leviFormForm φ v x * Real.exp (-φ x))) U volume :=
      (hint_dsv.integrableOn.const_mul 2).add (hint_levi.const_mul (1 / 2))
    calc (∫ x in U, (∑ K : MultiIdx n q,
            ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ v K x‖ ^ 2) *
            Real.exp (-φ x))
        ≤ ∫ x in U, (2 * (∑ K : MultiIdx n q, ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2) +
            (1 / 2) * (leviFormForm φ v x * Real.exp (-φ x))) := by
          refine setIntegral_mono_on hint_dsv_contract hint_upper hU_meas fun x hx => ?_
          have hexp_pos : 0 ≤ Real.exp (-φ x) := (Real.exp_pos _).le
          have hexp_le1 : Real.exp (-φ x) ≤ 1 := (hexp_bounds x hx).2
          have hsum_two : (∑ K : MultiIdx n q,
              ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ v K x‖ ^ 2) ≤
              2 * (∑ K : MultiIdx n q, ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2) +
              2 * (∑ K : MultiIdx n q, ‖dPhiContract φ v K x‖ ^ 2) := by
            have hK : ∀ K : MultiIdx n q,
                ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ v K x‖ ^ 2 ≤
                2 * ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2 +
                2 * ‖dPhiContract φ v K x‖ ^ 2 := fun K => by
              have hp := parallelogram_law_with_norm (𝕜 := ℂ)
                (((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x) (dPhiContract φ v K x)
              linarith [sq_nonneg ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x - dPhiContract φ v K x‖, hp]
            calc (∑ K : MultiIdx n q,
                    ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ v K x‖ ^ 2)
                ≤ ∑ K : MultiIdx n q, (2 * ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2 +
                    2 * ‖dPhiContract φ v K x‖ ^ 2) := Finset.sum_le_sum fun K _ => hK K
              _ = 2 * (∑ K : MultiIdx n q, ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2) +
                  2 * (∑ K : MultiIdx n q, ‖dPhiContract φ v K x‖ ^ 2) := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          have hc_le := hcontract_le x hx
          calc (∑ K : MultiIdx n q,
                  ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ v K x‖ ^ 2) *
                  Real.exp (-φ x)
              ≤ (2 * (∑ K : MultiIdx n q, ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2) +
                  2 * (∑ K : MultiIdx n q, ‖dPhiContract φ v K x‖ ^ 2)) * Real.exp (-φ x) :=
                mul_le_mul_of_nonneg_right hsum_two hexp_pos
            _ ≤ 2 * (∑ K : MultiIdx n q, ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2) * 1 +
                2 * ((1 / 4) * leviFormForm φ v x) * Real.exp (-φ x) := by
                have h1 : 2 * (∑ K : MultiIdx n q, ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
                    Real.exp (-φ x) ≤
                    2 * (∑ K : MultiIdx n q, ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2) * 1 :=
                  mul_le_mul_of_nonneg_left hexp_le1 (by positivity)
                have h2 : 2 * (∑ K : MultiIdx n q, ‖dPhiContract φ v K x‖ ^ 2) * Real.exp (-φ x) ≤
                    2 * ((1 / 4) * leviFormForm φ v x) * Real.exp (-φ x) :=
                  mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc_le zero_le_two) hexp_pos
                linarith
            _ = 2 * (∑ K : MultiIdx n q, ‖((dsv.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2) +
                (1 / 2) * (leviFormForm φ v x * Real.exp (-φ x)) := by ring
      _ = 2 * ‖dsv‖ ^ 2 + (1 / 2) * (∫ x in U, leviFormForm φ v x * Real.exp (-φ x)) := by
          rw [integral_add (hint_dsv.integrableOn.const_mul 2) (hint_levi.const_mul (1 / 2)),
            integral_const_mul, integral_const_mul, hdsv.1.setIntegral_sum_norm_sq hU_meas]
  have hQ_eq : Qform U v = ‖dv‖ ^ 2 + ‖dsv‖ ^ 2 := Qform_eq hU_open hdv hdsv
  have hlevi_int_le : (∫ x in U, leviFormForm φ v x * Real.exp (-φ x)) ≤ 4 * Qform U v := by
    rw [hQ_eq]
    linarith [hmkh, hrhs1, hrhs2, sq_nonneg ‖dv‖, sq_nonneg ‖dsv‖]
  have hlhs_le :
      (t * Real.exp (-1 / 4)) *
        (∫ x in U, b x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) ≤
      ∫ x in U, leviFormForm φ v x * Real.exp (-φ x) := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hint_bv.const_mul _) hint_levi hU_meas fun x hx => ?_
    calc (t * Real.exp (-1 / 4)) *
            (b x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)
        = (t * (b x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)) *
            Real.exp (-1 / 4) := by ring
      _ ≤ leviFormForm φ v x * Real.exp (-φ x) :=
          mul_le_mul (hφ_levi_ge x hx).1 (hexp_bounds x hx).1
            (Real.exp_pos _).le (hφ_levi_ge x hx).2
  have hcomb :
      (t * Real.exp (-1 / 4)) *
        (∫ x in U, b x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) ≤
      4 * Qform U v := hlhs_le.trans hlevi_int_le
  have hmul := mul_le_mul_of_nonneg_left hcomb
    (show (0 : ℝ) ≤ 4 * Real.exp (5 / 4) by positivity)
  have hcoeff : (4 * Real.exp (5 / 4)) * (t * Real.exp (-1 / 4)) = 1 := by
    dsimp [t]
    have hexp_prod : Real.exp (5 / 4) * Real.exp (-1 / 4) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    calc (4 * Real.exp (5 / 4)) * ((4 * Real.exp 1)⁻¹ * Real.exp (-1 / 4))
        = (4 * Real.exp 1)⁻¹ * (4 * (Real.exp (5 / 4) * Real.exp (-1 / 4))) := by ring
      _ = (4 * Real.exp 1)⁻¹ * (4 * Real.exp 1) := by rw [hexp_prod]
      _ = 1 := inv_mul_cancel₀ (by positivity)
  rw [← mul_assoc, hcoeff, one_mul] at hmul
  linarith

/-! ### Section 3: Mollification on compactly contained smooth subdomains `U ⋐ D` -/

private lemma exists_cutoff_extension {n : ℕ} {D K : Set (Cn n)}
    (hD_open : IsOpen D) (hK_ne : K.Nonempty) (hK_comp : IsCompact K)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hthick_D : Metric.thickening δ₀ K ⊆ D)
    {a₁ : Cn n → ℝ} (ha₁_cont : ContinuousOn a₁ D) (ha₁_nonneg : ∀ x ∈ D, 0 ≤ a₁ x) :
    ∃ a_ext : Cn n → ℝ,
      Continuous a_ext ∧
      (∀ x, 0 ≤ a_ext x) ∧
      Integrable a_ext volume ∧
      (∀ x, Metric.infDist x K ≤ δ₀ / 2 → a_ext x = a₁ x) ∧
      ∃ M_a : ℝ, ∀ z : Cn n, ‖a_ext z‖ ≤ M_a := by
  obtain ⟨R, hK_ball⟩ := hK_comp.isBounded.subset_closedBall (0 : Cn n)
  let θ : Cn n → ℝ := fun x => max 0 (min 1 (3 - (4 / δ₀) * Metric.infDist x K))
  have hθ_cont : Continuous θ :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub (continuous_const.mul (Metric.continuous_infDist_pt K))))
  have hθ_nonneg : ∀ x, 0 ≤ θ x := fun x => le_max_left _ _
  let S_cut : Set (Cn n) := {x : Cn n | Metric.infDist x K ≤ 3 * δ₀ / 4}
  have hS_closed : IsClosed S_cut :=
    isClosed_le (Metric.continuous_infDist_pt K) continuous_const
  have hS_sub_thick : S_cut ⊆ Metric.thickening δ₀ K := by
    intro x hx
    rw [Metric.mem_thickening_iff_infDist_lt hK_ne]
    have hx' : Metric.infDist x K ≤ 3 * δ₀ / 4 := hx
    linarith
  have hS_sub_D : S_cut ⊆ D := hS_sub_thick.trans hthick_D
  have hS_bdd : Bornology.IsBounded S_cut := by
    have hsub : S_cut ⊆ Metric.closedBall (0 : Cn n) (|R| + δ₀) := by
      intro x hx
      obtain ⟨z, hzK, hxz⟩ := Metric.mem_thickening_iff.mp (hS_sub_thick hx)
      have hzR : dist z 0 ≤ R := hK_ball hzK
      rw [Metric.mem_closedBall]
      calc dist x 0 ≤ dist x z + dist z 0 := dist_triangle x z 0
        _ ≤ δ₀ + |R| := add_le_add hxz.le (hzR.trans (le_abs_self R))
        _ = |R| + δ₀ := add_comm _ _
    exact Metric.isBounded_closedBall.subset hsub
  have hθ_supp_S : Function.support θ ⊆ S_cut := by
    intro x hx
    by_contra hnot
    have hgt : 3 * δ₀ / 4 < Metric.infDist x K := not_le.mp hnot
    have hmul : 3 < (4 / δ₀) * Metric.infDist x K := by
      have h4 : 3 * δ₀ < 4 * Metric.infDist x K := by linarith
      have hd : 3 < (4 * Metric.infDist x K) / δ₀ := (lt_div_iff₀ hδ₀_pos).mpr h4
      linarith [show (4 / δ₀) * Metric.infDist x K = (4 * Metric.infDist x K) / δ₀ by ring]
    have hθ0 : θ x = 0 := by
      dsimp [θ]
      rw [min_eq_right (by linarith), max_eq_left (by linarith)]
    exact hx hθ0
  have hθ_tsupp_S : tsupport θ ⊆ S_cut := closure_minimal hθ_supp_S hS_closed
  have hθ_tsupp_D : tsupport θ ⊆ D := hθ_tsupp_S.trans hS_sub_D
  have hθ_cs : HasCompactSupport θ :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport θ) (hS_bdd.subset hθ_tsupp_S)
  have hθ_eq_one : ∀ x, Metric.infDist x K ≤ δ₀ / 2 → θ x = 1 := by
    intro x hx
    have hmul : (4 / δ₀) * Metric.infDist x K ≤ 2 := by
      have h4 : 4 * Metric.infDist x K ≤ 2 * δ₀ := by linarith
      have hd : (4 * Metric.infDist x K) / δ₀ ≤ 2 := (div_le_iff₀ hδ₀_pos).mpr h4
      linarith [show (4 / δ₀) * Metric.infDist x K = (4 * Metric.infDist x K) / δ₀ by ring]
    dsimp [θ]
    rw [min_eq_left (by linarith), max_eq_right zero_le_one]
  let a_ext : Cn n → ℝ := D.indicator (fun x => θ x * a₁ x)
  have ha_ext_cont : Continuous a_ext := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ D
    · have heq : a_ext =ᶠ[𝓝 x] fun y => θ y * a₁ y :=
        Filter.Eventually.mono (hD_open.mem_nhds hx) fun y hy => Set.indicator_of_mem hy _
      exact (hθ_cont.continuousAt.mul (ha₁_cont.continuousAt (hD_open.mem_nhds hx))).congr
        heq.symm
    · have hx_not : x ∉ tsupport θ := fun hm => hx (hθ_tsupp_D hm)
      have h0 : a_ext =ᶠ[𝓝 x] 0 :=
        (notMem_tsupport_iff_eventuallyEq.mp hx_not).mono fun y hy => by
          dsimp [a_ext]
          by_cases hyD : y ∈ D
          · rw [Set.indicator_of_mem hyD]
            simp [hy]
          · rw [Set.indicator_of_notMem hyD]
      exact continuousAt_const.congr h0.symm
  have ha_ext_nonneg : ∀ x, 0 ≤ a_ext x := by
    intro x
    dsimp [a_ext]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      exact mul_nonneg (hθ_nonneg x) (ha₁_nonneg x hx)
    · rw [Set.indicator_of_notMem hx]
  have ha_ext_cs : HasCompactSupport a_ext :=
    HasCompactSupport.of_support_subset_isCompact hθ_cs fun x hx => by
      rw [Function.mem_support] at hx
      refine subset_tsupport θ fun h0 => hx ?_
      dsimp [a_ext]
      by_cases hxD : x ∈ D
      · simp [Set.indicator_of_mem hxD, h0]
      · simp [Set.indicator_of_notMem hxD]
  have ha_ext_int : Integrable a_ext volume :=
    ha_ext_cont.integrable_of_hasCompactSupport ha_ext_cs
  have ha_ext_eq : ∀ x, Metric.infDist x K ≤ δ₀ / 2 → a_ext x = a₁ x := by
    intro x hx
    have hxS : x ∈ S_cut := by
      show Metric.infDist x K ≤ 3 * δ₀ / 4
      linarith
    have hxD : x ∈ D := hS_sub_D hxS
    dsimp [a_ext]
    rw [Set.indicator_of_mem hxD, hθ_eq_one x hx, one_mul]
  have ha_ext_bdd : ∃ M_a : ℝ, ∀ z : Cn n, ‖a_ext z‖ ≤ M_a := by
    rcases (tsupport a_ext).eq_empty_or_nonempty with h_emp | h_ne
    · refine ⟨0, fun z => ?_⟩
      have hz : z ∉ tsupport a_ext := by simp [h_emp]
      simp [image_eq_zero_of_notMem_tsupport hz]
    · obtain ⟨z₀, _, hz₀⟩ := ha_ext_cs.exists_isMaxOn h_ne ha_ext_cont.continuousOn.norm
      refine ⟨‖a_ext z₀‖, fun z => ?_⟩
      by_cases hz : z ∈ tsupport a_ext
      · exact hz₀ hz
      · simp [image_eq_zero_of_notMem_tsupport hz]
  exact ⟨a_ext, ha_ext_cont, ha_ext_nonneg, ha_ext_int, ha_ext_eq, ha_ext_bdd⟩

private lemma exists_mollifier_kernel {n : ℕ} {r : ℝ} (hr_pos : 0 < r) :
    ∃ ρ : Cn n → ℝ,
      (∀ y, 0 ≤ ρ y) ∧
      ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) ρ ∧
      Continuous ρ ∧
      HasCompactSupport ρ ∧
      Integrable ρ volume ∧
      (∫ y, ρ y = 1) ∧
      Function.support ρ = Metric.ball (0 : Cn n) r := by
  let φ_r : ContDiffBump (0 : Cn n) :=
    { rIn := r / 2
      rOut := r
      rIn_pos := half_pos hr_pos
      rIn_lt_rOut := half_lt_self hr_pos }
  let vol := MeasureSpace.volume (α := Cn n)
  exact ⟨φ_r.normed vol, φ_r.nonneg_normed, φ_r.contDiff_normed (n := 2),
    φ_r.continuous_normed, φ_r.hasCompactSupport_normed, φ_r.integrable_normed,
    φ_r.integral_normed, φ_r.support_normed_eq⟩

private lemma continuous_integrable_hessKernel {n q : ℕ}
    (η : MultiIdx n (q + 1) → ℂ) {χ : Cn n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ) :
    Continuous (fun x : Cn n =>
      (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
        ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) ∧
    Integrable (fun x : Cn n =>
      (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
        ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re) volume := by
  let H : Cn n → ℝ := fun x =>
    (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re
  have hχc : ContDiff ℝ ∞ (fun y => (χ y : ℂ)) := Complex.ofRealCLM.contDiff.comp hχ
  have hH_cont : Continuous H :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun K _ =>
      continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        (((contDiff_dPartial (contDiff_dbarPartial hχc (m := ∞) (by simp) k)
          (m := ∞) (by simp) j).continuous.mul continuous_const).mul continuous_const))
  have hH_supp_χ : Function.support H ⊆ tsupport χ := by
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hχ0 : χ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hχc0 : (fun y => (χ y : ℂ)) =ᶠ[𝓝 x] 0 := hχ0.mono fun y hy => by simp [hy]
    have hdbar0 : ∀ k : Fin n, dbarPartial k (fun y => (χ y : ℂ)) =ᶠ[𝓝 x] 0 := by
      intro k
      have hnhds : {y : Cn n | (fun w => (χ w : ℂ)) =ᶠ[𝓝 y] 0} ∈ 𝓝 x :=
        eventually_eventually_nhds.mpr hχc0
      filter_upwards [hnhds] with y hy
      unfold dbarPartial
      rw [hy.fderiv_eq]
      simp
    have hdd0 : ∀ j k : Fin n, ddbarTest χ j k x = 0 := by
      intro j k
      unfold ddbarTest dPartial
      rw [(hdbar0 k).fderiv_eq]
      simp
    exact hx (by simp [H, hdd0])
  have hH_cs : HasCompactSupport H :=
    HasCompactSupport.of_support_subset_isCompact hsupp hH_supp_χ
  exact ⟨hH_cont, hH_cont.integrable_of_hasCompactSupport hH_cs⟩

private lemma fubini_kernel_mul {α : Type*} [MeasurableSpace α] [Sub α] [MeasurableSub₂ α]
    {μ : Measure α} [SFinite μ] {ρ g ψ : α → ℝ} {M : ℝ}
    (hρ_meas : Measurable ρ) (hρ_int : Integrable ρ μ)
    (hg_meas : Measurable g) (hg_bdd : ∀ z, ‖g z‖ ≤ M)
    (hψ_meas : Measurable ψ) (hψ_int : Integrable ψ μ) :
    Integrable (fun y => ∫ x, ρ y * g (x - y) * ψ x ∂μ) μ ∧
      (∫ y, (∫ x, ρ y * g (x - y) * ψ x ∂μ) ∂μ) =
        ∫ x, (∫ y, ρ y * g (x - y) ∂μ) * ψ x ∂μ := by
  let F : α × α → ℝ := fun p => ρ p.2 * g (p.1 - p.2) * ψ p.1
  have hF_meas : Measurable F :=
    ((hρ_meas.comp measurable_snd).mul
      (hg_meas.comp (measurable_fst.sub measurable_snd))).mul
      (hψ_meas.comp measurable_fst)
  have hdom : Integrable (fun p : α × α => (M * ‖ψ p.1‖) * ‖ρ p.2‖) (μ.prod μ) :=
    (hψ_int.norm.const_mul M).mul_prod hρ_int.norm
  have hF_int : Integrable F (μ.prod μ) := by
    refine Integrable.mono' hdom hF_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    dsimp only [F]
    rw [norm_mul, norm_mul]
    calc ‖ρ p.2‖ * ‖g (p.1 - p.2)‖ * ‖ψ p.1‖
        ≤ ‖ρ p.2‖ * M * ‖ψ p.1‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hg_bdd _) (norm_nonneg _)) (norm_nonneg _)
      _ = (M * ‖ψ p.1‖) * ‖ρ p.2‖ := by ring
  refine ⟨hF_int.integral_prod_right, ?_⟩
  rw [← integral_integral_swap hF_int]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [F]
  rw [integral_mul_const]

private lemma shifted_testFunction_props {n : ℕ} {D U : Set (Cn n)}
    (hK_ne : (closure U).Nonempty)
    {δ₀ r : ℝ} (hδ₀_pos : 0 < δ₀) (hr_le_δ₀4 : r ≤ δ₀ / 4)
    (hthick_D : Metric.thickening δ₀ (closure U) ⊆ D)
    {χ : Cn n → ℝ} (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ)
    (htsupp : tsupport χ ⊆ U) (hχ_nonneg : ∀ x, 0 ≤ χ x)
    {y : Cn n} (hy_norm : ‖y‖ < r) :
    ContDiff ℝ ∞ (fun z => χ (z + y)) ∧
      HasCompactSupport (fun z => χ (z + y)) ∧
      tsupport (fun z => χ (z + y)) ⊆ D ∧
      (∀ z, 0 ≤ χ (z + y)) ∧
      (∀ z ∈ tsupport (fun z => χ (z + y)), Metric.infDist z (closure U) ≤ δ₀ / 2) := by
  let χ_y : Cn n → ℝ := fun z => χ (z + y)
  have hχ_y_smooth : ContDiff ℝ ∞ χ_y := hχ.comp (contDiff_id.add contDiff_const)
  have hχ_y_nonneg : ∀ z, 0 ≤ χ_y z := fun z => hχ_nonneg (z + y)
  let T_y : Set (Cn n) := {z : Cn n | z + y ∈ tsupport χ}
  have hTy_closed : IsClosed T_y :=
    (isClosed_tsupport χ).preimage (continuous_id.add continuous_const)
  have hχ_y_tsupp_Ty : tsupport χ_y ⊆ T_y :=
    closure_minimal (fun z hz => subset_tsupport χ hz) hTy_closed
  have hTy_bdd : Bornology.IsBounded T_y := by
    obtain ⟨R_χ, hR_χ⟩ := hsupp.isBounded.subset_closedBall (0 : Cn n)
    have hsub : T_y ⊆ Metric.closedBall (0 : Cn n) (|R_χ| + ‖y‖) := by
      intro z hz
      have hzy : dist (z + y) 0 ≤ R_χ := hR_χ hz
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖z‖ = ‖(z + y) - y‖ := by congr 1; abel
        _ ≤ ‖z + y‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ |R_χ| + ‖y‖ := by
            have : ‖z + y‖ ≤ R_χ := by simpa [dist_zero_right] using hzy
            linarith [le_abs_self R_χ]
    exact Metric.isBounded_closedBall.subset hsub
  have hχ_y_cs : HasCompactSupport χ_y :=
    Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport χ_y)
      (hTy_bdd.subset hχ_y_tsupp_Ty)
  have hTy_infDist : ∀ z ∈ T_y, Metric.infDist z (closure U) ≤ r := by
    intro z hz
    have hzyK : z + y ∈ closure U := subset_closure (htsupp hz)
    calc Metric.infDist z (closure U) ≤ dist z (z + y) := Metric.infDist_le_dist_of_mem hzyK
      _ = ‖y‖ := by simp [dist_eq_norm]
      _ ≤ r := hy_norm.le
  have hχ_y_tsupp_D : tsupport χ_y ⊆ D := by
    intro z hz
    have hinf : Metric.infDist z (closure U) ≤ r := hTy_infDist z (hχ_y_tsupp_Ty hz)
    have hlt : Metric.infDist z (closure U) < δ₀ := by linarith
    exact hthick_D ((Metric.mem_thickening_iff_infDist_lt hK_ne).mpr hlt)
  have hχ_y_infDist : ∀ z ∈ tsupport χ_y, Metric.infDist z (closure U) ≤ δ₀ / 2 := by
    intro z hz
    have hinf : Metric.infDist z (closure U) ≤ r := hTy_infDist z (hχ_y_tsupp_Ty hz)
    linarith
  exact ⟨hχ_y_smooth, hχ_y_cs, hχ_y_tsupp_D, hχ_y_nonneg, hχ_y_infDist⟩

private lemma shifted_hess_ineq {n q : ℕ} {D U : Set (Cn n)}
    (hK_ne : (closure U).Nonempty)
    {δ₀ r : ℝ} (hδ₀_pos : 0 < δ₀) (hr_le_δ₀4 : r ≤ δ₀ / 4)
    (hthick_D : Metric.thickening δ₀ (closure U) ⊆ D)
    {ρ : Cn n → ℝ} (hρ_nonneg : ∀ y, 0 ≤ ρ y)
    (hρ_supp : Function.support ρ = Metric.ball (0 : Cn n) r)
    {lam₂ a₁ a_ext : Cn n → ℝ}
    (ha_ext_eq : ∀ x, Metric.infDist x (closure U) ≤ δ₀ / 2 → a_ext x = a₁ x)
    (hhess : HessGeOn (q := q) D lam₂ a₁)
    (η : MultiIdx n (q + 1) → ℂ) {χ : Cn n → ℝ}
    (hχ : ContDiff ℝ ∞ χ) (hsupp : HasCompactSupport χ)
    (htsupp : tsupport χ ⊆ U) (hχ_nonneg : ∀ x, 0 ≤ χ x) (y : Cn n) :
    (∫ x, ρ y * a_ext (x - y) * (χ x * ∑ I, ‖η I‖ ^ 2)) ≤
      ∫ x, ρ y * lam₂ (x - y) *
        (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
          ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re := by
  by_cases hy_supp : y ∈ Function.support ρ
  · have hy_ball : y ∈ Metric.ball (0 : Cn n) r := hρ_supp ▸ hy_supp
    have hy_norm : ‖y‖ < r := by simpa [Metric.mem_ball, dist_zero_right] using hy_ball
    obtain ⟨hχ_y_smooth, hχ_y_cs, hχ_y_tsupp_D, hχ_y_nonneg, hχ_y_infDist⟩ :=
      shifted_testFunction_props hK_ne hδ₀_pos hr_le_δ₀4 hthick_D hχ hsupp htsupp hχ_nonneg hy_norm
    let χ_y : Cn n → ℝ := fun z => χ (z + y)
    let S : ℝ := ∑ I, ‖η I‖ ^ 2
    let H : Cn n → ℝ := fun x =>
      (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
        ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re
    have h_shifted : (∫ z, a₁ z * χ_y z * S) ≤ hessPairing (q := q) lam₂ χ_y η :=
      hhess η χ_y hχ_y_smooth hχ_y_cs hχ_y_tsupp_D hχ_y_nonneg
    have hl_shift : (∫ x, a_ext (x - y) * (χ x * S)) = ∫ z, a₁ z * χ_y z * S := by
      rw [← integral_add_right_eq_self (fun x => a_ext (x - y) * (χ x * S)) y]
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only [χ_y]
      rw [add_sub_cancel_right]
      by_cases hz : z ∈ tsupport χ_y
      · rw [ha_ext_eq z (hχ_y_infDist z hz), mul_assoc]
      · have h0 : χ_y z = 0 := image_eq_zero_of_notMem_tsupport hz
        change a_ext z * (χ_y z * S) = a₁ z * χ_y z * S
        simp [h0]
    have hr_shift : (∫ x, lam₂ (x - y) * H x) = hessPairing (q := q) lam₂ χ_y η := by
      rw [← integral_add_right_eq_self (fun x => lam₂ (x - y) * H x) y]
      unfold hessPairing
      refine integral_congr_ae (Eventually.of_forall fun z => ?_)
      dsimp only
      rw [add_sub_cancel_right]
      congr 1
      simp only [H, χ_y, ddbarTest_comp_add_right hχ _ _ y z]
    have hmul_ρ := mul_le_mul_of_nonneg_left
      (hl_shift.trans_le (h_shifted.trans_eq hr_shift.symm)) (hρ_nonneg y)
    simpa only [S, H, mul_assoc, integral_const_mul] using hmul_ρ
  · have hρ0 : ρ y = 0 := Function.notMem_support.mp hy_supp
    simp [hρ0]

private lemma hessGeOn_convolution {n q : ℕ} {D U : Set (Cn n)}
    (hK_ne : (closure U).Nonempty)
    {δ₀ r : ℝ} (hδ₀_pos : 0 < δ₀) (hr_le_δ₀4 : r ≤ δ₀ / 4)
    (hthick_D : Metric.thickening δ₀ (closure U) ⊆ D)
    {ρ : Cn n → ℝ} (hρ_nonneg : ∀ y, 0 ≤ ρ y) (hρ_cont : Continuous ρ)
    (hρ_int : Integrable ρ volume) (hρ_supp : Function.support ρ = Metric.ball (0 : Cn n) r)
    {lam₂ a₁ a_ext lam_r a_r : Cn n → ℝ} (hlam₂_meas : Measurable lam₂)
    (hlam₂_bound : ∀ x, 0 ≤ lam₂ x ∧ lam₂ x ≤ 1)
    (ha_ext_cont : Continuous a_ext)
    (ha_ext_eq : ∀ x, Metric.infDist x (closure U) ≤ δ₀ / 2 → a_ext x = a₁ x)
    {M_a : ℝ} (hM_a : ∀ z : Cn n, ‖a_ext z‖ ≤ M_a)
    (hlam_r_eq : ∀ x, lam_r x = ∫ y, ρ y * lam₂ (x - y))
    (ha_r_eq : ∀ x, a_r x = ∫ y, ρ y * a_ext (x - y))
    (hhess : HessGeOn (q := q) D lam₂ a₁) :
    HessGeOn (q := q) U lam_r a_r := by
  intro η χ hχ hsupp htsupp hχ_nonneg
  let S : ℝ := ∑ I, ‖η I‖ ^ 2
  let H : Cn n → ℝ := fun x =>
    (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re
  obtain ⟨hH_cont, hH_int⟩ := continuous_integrable_hessKernel η hχ hsupp
  have hχS_meas : Measurable (fun x => χ x * S) := hχ.continuous.measurable.mul measurable_const
  have hχS_int : Integrable (fun x => χ x * S) volume :=
    (hχ.continuous.mul continuous_const).integrable_of_hasCompactSupport hsupp.mul_right
  have hlam₂_norm : ∀ z, ‖lam₂ z‖ ≤ 1 := fun z => by
    rw [Real.norm_of_nonneg (hlam₂_bound z).1]
    exact (hlam₂_bound z).2
  obtain ⟨hFL_int_y, hswap_L⟩ :=
    fubini_kernel_mul hρ_cont.measurable hρ_int ha_ext_cont.measurable hM_a hχS_meas hχS_int
  obtain ⟨hFR_int_y, hswap_R⟩ :=
    fubini_kernel_mul hρ_cont.measurable hρ_int hlam₂_meas hlam₂_norm hH_cont.measurable hH_int
  have hy_ineq : ∀ y : Cn n,
      (∫ x, ρ y * a_ext (x - y) * (χ x * S)) ≤ ∫ x, ρ y * lam₂ (x - y) * H x :=
    shifted_hess_ineq hK_ne hδ₀_pos hr_le_δ₀4 hthick_D hρ_nonneg hρ_supp ha_ext_eq hhess
      η hχ hsupp htsupp hχ_nonneg
  have h_int_y := integral_mono hFL_int_y hFR_int_y hy_ineq
  rw [hswap_L, hswap_R] at h_int_y
  unfold hessPairing
  calc (∫ x, a_r x * χ x * S)
      = ∫ x, (∫ y, ρ y * a_ext (x - y)) * (χ x * S) := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          change a_r x * χ x * S = (∫ y, ρ y * a_ext (x - y)) * (χ x * S)
          rw [ha_r_eq x, mul_assoc]
    _ ≤ ∫ x, (∫ y, ρ y * lam₂ (x - y)) * H x := h_int_y
    _ = ∫ x, lam_r x * H x := by
          refine integral_congr_ae (Eventually.of_forall fun x => ?_)
          change (∫ y, ρ y * lam₂ (x - y)) * H x = lam_r x * H x
          rw [hlam_r_eq x]

/-- **Step 3 of Theorem 9.1**: Nonsmooth normalized weight `0 ≤ lam₂ ≤ 1` on `D` restricted to a
smoothly bounded pseudoconvex open subset `U` with `closure U ⊆ D`. -/
private lemma mollified_subdomain_estimate {n q : ℕ} {D : Set (Cn n)}
    (hpc : IsPseudoconvex D)
    {lam₂ a₁ : Cn n → ℝ} (hlam₂_meas : Measurable lam₂) (hlam₂_int : Integrable lam₂ volume)
    (hlam₂_bound : ∀ x, 0 ≤ lam₂ x ∧ lam₂ x ≤ 1)
    (ha₁_cont : ContinuousOn a₁ D) (ha₁_nonneg : ∀ x ∈ D, 0 ≤ a₁ x)
    (hhess : HessGeOn (q := q) D lam₂ a₁)
    {U : Set (Cn n)} (hbU : Bornology.IsBounded U) (hpcU : IsPseudoconvex U)
    (hsU : HasSmoothBoundary U) (hUD : closure U ⊆ D)
    (v : L2Form n (q + 1)) (hv : InV U v) :
    (∫ x in U, a₁ x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) ≤
      16 * Real.exp (5 / 4) * Qform U v := by
  have hD_open : IsOpen D := hpc.isOpen
  have hU_meas : MeasurableSet U := hpcU.isOpen.measurableSet
  rcases U.eq_empty_or_nonempty with rfl | hU_ne
  · simp only [Measure.restrict_empty, integral_zero_measure]
    exact mul_nonneg (by positivity) (Qform_nonneg _ v)
  have hK_ne : (closure U).Nonempty := hU_ne.mono subset_closure
  have hK_comp : IsCompact (closure U) := hbU.isCompact_closure
  obtain ⟨δ₀, hδ₀_pos, hthick_D⟩ := hK_comp.exists_thickening_subset_open hD_open hUD
  obtain ⟨R, hK_ball⟩ := hK_comp.isBounded.subset_closedBall (0 : Cn n)
  obtain ⟨a_ext, ha_ext_cont, ha_ext_nonneg, ha_ext_int, ha_ext_eq, M_a, hM_a⟩ :=
    exists_cutoff_extension hD_open hK_ne hK_comp hδ₀_pos hthick_D ha₁_cont ha₁_nonneg
  let B₀ : Set (Cn n) := Metric.closedBall (0 : Cn n) (|R| + δ₀ + 1)
  have hB₀_uc : UniformContinuousOn a_ext B₀ :=
    (isCompact_closedBall (0 : Cn n) (|R| + δ₀ + 1)).uniformContinuousOn_of_continuous
      ha_ext_cont.continuousOn
  have hv_sum_int : Integrable (fun x : Cn n =>
      ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) volume :=
    integrable_finsetSum _ fun I _ => L2Fn.integrable_norm_sq (v.ofLp I)
  have hint_a₁v : IntegrableOn (fun x =>
      a₁ x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) U volume :=
    integrableOn_continuousOn_closure_mul hbU hU_meas (ha₁_cont.mono hUD) hv_sum_int
  suffices h_eps : ∀ ε : ℝ, 0 < ε →
      (∫ x in U, a₁ x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) ≤
        16 * Real.exp (5 / 4) * Qform U v + ε * ‖v‖ ^ 2 by
    by_contra hnot
    push Not at hnot
    set diff := (∫ x in U, a₁ x *
      ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) -
      16 * Real.exp (5 / 4) * Qform U v
    have hdiff_pos : 0 < diff := sub_pos.mpr hnot
    let ε₀ : ℝ := (diff / 2) / (‖v‖ ^ 2 + 1)
    have hdenom_pos : 0 < ‖v‖ ^ 2 + 1 := by positivity
    have hε₀_pos : 0 < ε₀ := div_pos (half_pos hdiff_pos) hdenom_pos
    have h1 := h_eps ε₀ hε₀_pos
    have h2 : ε₀ * ‖v‖ ^ 2 < diff := by
      calc ε₀ * ‖v‖ ^ 2
          ≤ ε₀ * (‖v‖ ^ 2 + 1) := mul_le_mul_of_nonneg_left (by linarith) hε₀_pos.le
        _ = diff / 2 := div_mul_cancel₀ (diff / 2) hdenom_pos.ne'
        _ < diff := half_lt_self hdiff_pos
    linarith
  intro ε hε
  obtain ⟨δ₁, hδ₁_pos, hδ₁_uc⟩ := Metric.uniformContinuousOn_iff.mp hB₀_uc ε hε
  let r : ℝ := min (δ₀ / 4) (min (δ₁ / 2) (1 / 2))
  have hr_pos : 0 < r := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hr_le_δ₀4 : r ≤ δ₀ / 4 := min_le_left _ _
  have hr_lt_δ₁ : r < δ₁ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ₁_pos)
  have hr_le_half : r ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨ρ, hρ_nonneg, hρ_c2, hρ_cont, hρ_cs, hρ_int, hρ_one, hρ_supp⟩ :=
    exists_mollifier_kernel (n := n) hr_pos
  let lam_r : Cn n → ℝ := ρ ⋆[lsmul ℝ ℝ, volume] lam₂
  let a_r : Cn n → ℝ := ρ ⋆[lsmul ℝ ℝ, volume] a_ext
  have hlam_r_eq : ∀ x, lam_r x = ∫ y, ρ y * lam₂ (x - y) := fun x => by
    simp only [lam_r, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have ha_r_eq : ∀ x, a_r x = ∫ y, ρ y * a_ext (x - y) := fun x => by
    simp only [a_r, convolution_def, ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  have hlam_r_c2 : ContDiff ℝ 2 lam_r := by
    simpa using hρ_cs.contDiff_convolution_left (lsmul ℝ ℝ) hρ_c2 hlam₂_int.locallyIntegrable
  have ha_r_cont : Continuous a_r :=
    hρ_cs.continuous_convolution_left (lsmul ℝ ℝ) hρ_cont ha_ext_int.locallyIntegrable
  have hlam_r_bound : ∀ x ∈ U, 0 ≤ lam_r x ∧ lam_r x ≤ 1 := by
    intro x _
    rw [hlam_r_eq x]
    have hmeas_y : AEStronglyMeasurable (fun y => ρ y * lam₂ (x - y)) volume :=
      (hρ_cont.measurable.mul (hlam₂_meas.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
    have hint_y : Integrable (fun y => ρ y * lam₂ (x - y)) volume := by
      refine Integrable.mono' hρ_int.norm hmeas_y (Eventually.of_forall fun y => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hρ_nonneg y), Real.norm_of_nonneg (hlam₂_bound _).1]
      exact mul_le_of_le_one_right (hρ_nonneg y) (hlam₂_bound _).2
    refine ⟨integral_nonneg fun y => mul_nonneg (hρ_nonneg y) (hlam₂_bound _).1, ?_⟩
    calc (∫ y, ρ y * lam₂ (x - y))
        ≤ ∫ y, ρ y := integral_mono hint_y hρ_int fun y =>
            mul_le_of_le_one_right (hρ_nonneg y) (hlam₂_bound _).2
      _ = 1 := hρ_one
  have ha_r_nonneg : ∀ x ∈ U, 0 ≤ a_r x := by
    intro x _
    rw [ha_r_eq x]
    exact integral_nonneg fun y => mul_nonneg (hρ_nonneg y) (ha_ext_nonneg _)
  have ha_r_approx : ∀ x ∈ U, a₁ x ≤ a_r x + ε := by
    intro x₀ hx₀U
    have hx₀K : x₀ ∈ closure U := subset_closure hx₀U
    have hx₀_eq : a_ext x₀ = a₁ x₀ :=
      ha_ext_eq x₀ ((Metric.infDist_zero_of_mem hx₀K).le.trans (by positivity))
    have hx₀_B₀ : x₀ ∈ B₀ := by
      rw [Metric.mem_closedBall]
      exact (hK_ball hx₀K).trans ((le_abs_self R).trans (by linarith))
    have hball_near : ∀ x ∈ Metric.ball x₀ r, dist (a_ext x) (a₁ x₀) ≤ ε := by
      intro x hx
      have hx_B₀ : x ∈ B₀ := by
        rw [Metric.mem_closedBall]
        have h1 : dist x x₀ < r := hx
        have h2 : dist x₀ 0 ≤ R := hK_ball hx₀K
        calc dist x 0 ≤ dist x x₀ + dist x₀ 0 := dist_triangle x x₀ 0
          _ ≤ r + |R| := add_le_add h1.le (h2.trans (le_abs_self R))
          _ ≤ |R| + δ₀ + 1 := by linarith
      rw [← hx₀_eq]
      exact (hδ₁_uc x hx_B₀ x₀ hx₀_B₀ (lt_trans hx hr_lt_δ₁)).le
    have hdist_le : dist (a_r x₀) (a₁ x₀) ≤ ε :=
      MeasureTheory.dist_convolution_le hε.le hρ_supp.le hρ_nonneg hρ_one
        ha_ext_cont.aestronglyMeasurable hball_near
    rw [Real.dist_eq] at hdist_le
    linarith [(abs_le.mp hdist_le).1]
  have hhess_r : HessGeOn (q := q) U lam_r a_r :=
    hessGeOn_convolution hK_ne hδ₀_pos hr_le_δ₀4 hthick_D hρ_nonneg hρ_cont hρ_int hρ_supp
      hlam₂_meas hlam₂_bound ha_ext_cont ha_ext_eq hM_a hlam_r_eq ha_r_eq hhess
  have h_smooth_est := smooth_subdomain_estimate hbU hpcU hsU hlam_r_c2 hlam_r_bound
    ha_r_cont.continuousOn ha_r_nonneg hhess_r v hv
  have hint_arv : IntegrableOn (fun x =>
      a_r x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) U volume :=
    integrableOn_continuousOn_closure_mul hbU hU_meas ha_r_cont.continuousOn hv_sum_int
  have hint_epsv : IntegrableOn (fun x =>
      ε * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) U volume :=
    hv_sum_int.integrableOn.const_mul ε
  calc (∫ x in U, a₁ x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)
      ≤ ∫ x in U, (a_r x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2 +
          ε * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) := by
        refine setIntegral_mono_on hint_a₁v (hint_arv.add hint_epsv) hU_meas fun x hx => ?_
        have h0 : 0 ≤ ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_right (ha_r_approx x hx) h0
        linarith
    _ = (∫ x in U, a_r x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) +
          ε * (∫ x in U, ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) := by
        rw [integral_add hint_arv hint_epsv, integral_const_mul]
    _ = (∫ x in U, a_r x * ∑ I : MultiIdx n (q + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) +
          ε * ‖v‖ ^ 2 := by
        rw [hv.1.setIntegral_sum_norm_sq hU_meas]
    _ ≤ 16 * Real.exp (5 / 4) * Qform U v + ε * ‖v‖ ^ 2 :=
        add_le_add h_smooth_est le_rfl

/-! ### Section 4: Exhaustion, truncation, weak LSC, and monotone convergence on `D` -/

/-- **Step 4 of Theorem 9.1**: Full-domain estimate for a normalized globally bounded weight
`0 ≤ lam₂ ≤ 1` via Hörmander exhaustion (`Cited.hormander_smooth_pseudoconvex_exhaustion`) and
Lemma 8.3 (`lem_8_3`). -/
private lemma normalized_domain_estimate {n q : ℕ} (hq : q < n) {D : Set (Cn n)}
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D)
    {lam₂ a₁ : Cn n → ℝ} (hlam₂_meas : Measurable lam₂) (hlam₂_int : Integrable lam₂ volume)
    (hlam₂_bound : ∀ x, 0 ≤ lam₂ x ∧ lam₂ x ≤ 1)
    (ha₁_cont : ContinuousOn a₁ D) (ha₁_nonneg : ∀ x ∈ D, 0 ≤ a₁ x)
    (hhess : HessGeOn (q := q) D lam₂ a₁)
    (u : L2Form n (q + 1)) (hu : InV D u) :
    (∫⁻ x in D, ENNReal.ofReal (a₁ x) *
      (∑ I : MultiIdx n (q + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) ≤
      ENNReal.ofReal (16 * Real.exp (5 / 4) * Qform D u) := by
  have hD_open : IsOpen D := hpc.isOpen
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  obtain ⟨U, hU_sub, hU_pc, hU_union⟩ :=
    Cited.hormander_smooth_pseudoconvex_exhaustion D hb hpc
  obtain ⟨u_seq, dsu_seq, dsu, _, hu_seq_props, hQ_le, hweak, _⟩ :=
    lem_8_3 D hb hpc U hU_sub hU_pc hU_union q hq u hu
  let C₀ : ℝ := 16 * Real.exp (5 / 4)
  have hC₀_pos : 0 < C₀ := by positivity
  let S : Cn n → ℝ := fun x =>
    ∑ I : MultiIdx n (q + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2
  let Sₑ : Cn n → ℝ≥0∞ := fun x =>
    ∑ I : MultiIdx n (q + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2
  have hS_int : Integrable S volume :=
    integrable_finsetSum _ fun I _ => L2Fn.integrable_norm_sq (u.ofLp I)
  have hS_nonneg : ∀ x, 0 ≤ S x := fun x => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS_ofReal : ∀ x, ENNReal.ofReal (S x) = Sₑ x := by
    intro x
    dsimp [S, Sₑ]
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  -- Truncated estimate for each `k : ℕ` via weak lower semicontinuity
  have htrunc : ∀ k : ℕ,
      (∫⁻ x in D, ENNReal.ofReal (min (a₁ x) (k : ℝ)) * Sₑ x) ≤
        ENNReal.ofReal (C₀ * Qform D u) := by
    intro k
    let b_k : Cn n → ℝ := D.indicator (fun x => min (a₁ x) (k : ℝ))
    have hbk_bounds : ∀ x, 0 ≤ b_k x ∧ b_k x ≤ (k : ℝ) := by
      intro x
      dsimp [b_k]
      by_cases hx : x ∈ D
      · rw [Set.indicator_of_mem hx]
        exact ⟨le_min (ha₁_nonneg x hx) (Nat.cast_nonneg k), min_le_right _ _⟩
      · rw [Set.indicator_of_notMem hx]
        exact ⟨le_rfl, Nat.cast_nonneg k⟩
    have hbk_meas : AEStronglyMeasurable b_k volume := by
      rw [aestronglyMeasurable_indicator_iff hD_meas]
      exact (ha₁_cont.inf continuousOn_const).aestronglyMeasurable hD_meas
    have hbk_mul_int : ∀ g : L2Form n (q + 1),
        Integrable (fun x => b_k x *
          ∑ I : MultiIdx n (q + 1), ‖((g.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) volume := by
      intro g
      have hg_int : Integrable (fun x : Cn n =>
          ∑ I : MultiIdx n (q + 1), ‖((g.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) volume :=
        integrable_finsetSum _ fun I _ => L2Fn.integrable_norm_sq (g.ofLp I)
      refine Integrable.mono' (hg_int.const_mul (k : ℝ))
        (hbk_meas.mul hg_int.aestronglyMeasurable) (Eventually.of_forall fun x => ?_)
      have h0g : 0 ≤ ∑ I : MultiIdx n (q + 1), ‖((g.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      rw [Real.norm_of_nonneg (mul_nonneg (hbk_bounds x).1 h0g)]
      exact mul_le_mul_of_nonneg_right (hbk_bounds x).2 h0g
    -- Uniform bound on `u_seq ν` for all `ν : ℕ`
    have hseq_bound : ∀ ν : ℕ,
        (∫ x, b_k x * ∑ I : MultiIdx n (q + 1),
          ‖(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) ≤ C₀ * Qform D u := by
      intro ν
      have hbU : Bornology.IsBounded (U ν) :=
        hb.subset (subset_closure.trans (hU_sub ν).2)
      have hpcU : IsPseudoconvex (U ν) := (hU_pc ν).1
      have hsU : HasSmoothBoundary (U ν) := (hU_pc ν).2
      have hU_meas : MeasurableSet (U ν) := hpcU.isOpen.measurableSet
      have hu_ν : InV (U ν) (u_seq ν) := (hu_seq_props ν).1
      have hmoll := mollified_subdomain_estimate hpc hlam₂_meas hlam₂_int hlam₂_bound
        ha₁_cont ha₁_nonneg hhess hbU hpcU hsU (hU_sub ν).2 (u_seq ν) hu_ν
      have hcompl_zero : (∫ x in (U ν)ᶜ, b_k x * ∑ I : MultiIdx n (q + 1),
          ‖(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) = 0 := by
        have hae : (fun x => b_k x * ∑ I : MultiIdx n (q + 1),
            ‖(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) =ᵐ[volume.restrict (U ν)ᶜ] 0 := by
          have hall : ∀ᵐ x ∂(volume.restrict (U ν)ᶜ), ∀ I : MultiIdx n (q + 1),
              (((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x = 0 :=
            Filter.eventually_all.mpr hu_ν.1
          filter_upwards [hall] with x hx
          simp [hx]
        rw [integral_congr_ae hae]
        simp
      have hsplit := integral_add_compl hU_meas (hbk_mul_int (u_seq ν))
      rw [hcompl_zero, add_zero] at hsplit
      have hint_a₁_ν : IntegrableOn (fun x => a₁ x * ∑ I : MultiIdx n (q + 1),
          ‖(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) (U ν) volume :=
        integrableOn_continuousOn_closure_mul hbU hU_meas (ha₁_cont.mono (hU_sub ν).2)
          (integrable_finsetSum _ fun I _ => L2Fn.integrable_norm_sq ((u_seq ν).ofLp I))
      calc (∫ x, b_k x * ∑ I : MultiIdx n (q + 1),
              ‖(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)
          = ∫ x in U ν, b_k x * ∑ I : MultiIdx n (q + 1),
              ‖(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2 := hsplit.symm
        _ ≤ ∫ x in U ν, a₁ x * ∑ I : MultiIdx n (q + 1),
              ‖(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by
            refine setIntegral_mono_on (hbk_mul_int (u_seq ν)).integrableOn hint_a₁_ν hU_meas
              fun x hx => ?_
            have hxD : x ∈ D := (hU_sub ν).2 (subset_closure hx)
            have hbk_le_a₁ : b_k x ≤ a₁ x := by
              dsimp [b_k]
              rw [Set.indicator_of_mem hxD]
              exact min_le_left _ _
            exact mul_le_mul_of_nonneg_right hbk_le_a₁
              (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        _ ≤ C₀ * Qform (U ν) (u_seq ν) := hmoll
        _ ≤ C₀ * Qform D u := mul_le_mul_of_nonneg_left (hQ_le ν) hC₀_pos.le
    -- Test vector `w = b_k • u` in `L2Form n (q + 1)`
    have hw_mem : ∀ I : MultiIdx n (q + 1),
        MemLp (fun x => (b_k x : ℂ) * ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) 2 volume := by
      intro I
      have hmeas : AEStronglyMeasurable
          (fun x => (b_k x : ℂ) * ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) volume :=
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hbk_meas).mul
          (Lp.aestronglyMeasurable (u.ofLp I))
      rw [memLp_two_iff_integrable_sq_norm hmeas]
      refine Integrable.mono' ((L2Fn.integrable_norm_sq (u.ofLp I)).const_mul ((k : ℝ) ^ 2))
        (hmeas.norm.pow 2) (Eventually.of_forall fun x => ?_)
      have h0 : 0 ≤ ‖(b_k x : ℂ) * ((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2 := sq_nonneg _
      rw [Real.norm_of_nonneg h0, norm_mul, Complex.norm_of_nonneg (hbk_bounds x).1, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (hbk_bounds x).1 (hbk_bounds x).2 2) (sq_nonneg _)
    let w : L2Form n (q + 1) :=
      WithLp.toLp 2 (fun I => (hw_mem I).toLp
        (fun x => (b_k x : ℂ) * ((u.ofLp I : L2Fn n) : Cn n → ℂ) x))
    have hinner_re : ∀ f : L2Form n (q + 1),
        (⟪f, w⟫_ℂ).re =
          ∫ x, b_k x * ∑ I : MultiIdx n (q + 1),
            (⟪((f.ofLp I : L2Fn n) : Cn n → ℂ) x,
              ((u.ofLp I : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re := by
      intro f
      rw [PiLp.inner_apply, Complex.re_sum]
      have hI_int : ∀ I : MultiIdx n (q + 1),
          Integrable (fun x => b_k x *
            (⟪((f.ofLp I : L2Fn n) : Cn n → ℂ) x,
              ((u.ofLp I : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re) volume := by
        intro I
        have h_ae : (fun x => b_k x *
            (⟪((f.ofLp I : L2Fn n) : Cn n → ℂ) x,
              ((u.ofLp I : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re) =ᵐ[volume]
            fun x => (⟪((f.ofLp I : L2Fn n) : Cn n → ℂ) x,
              ((w.ofLp I : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re := by
          filter_upwards [(hw_mem I).coeFn_toLp] with x hx
          change b_k x * _ = (⟪_, (((hw_mem I).toLp _) : Cn n → ℂ) x⟫_ℂ).re
          rw [hx, RCLike.inner_apply, RCLike.inner_apply]
          simp [Complex.mul_re]
          ring
        exact (Complex.reCLM.integrable_comp (L2.integrable_inner (f.ofLp I) (w.ofLp I))).congr
          h_ae.symm
      have hsum_eq :
          (∑ I : MultiIdx n (q + 1), (⟪f.ofLp I, w.ofLp I⟫_ℂ).re) =
          ∑ I : MultiIdx n (q + 1), ∫ x, b_k x *
            (⟪((f.ofLp I : L2Fn n) : Cn n → ℂ) x,
              ((u.ofLp I : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [L2.inner_def]
        have hre_int := Complex.reCLM.integral_comp_comm (L2.integrable_inner (f.ofLp I) (w.ofLp I))
        dsimp only [Complex.reCLM_apply] at hre_int
        rw [← hre_int]
        refine integral_congr_ae ?_
        filter_upwards [(hw_mem I).coeFn_toLp] with x hx
        change (⟪_, (((hw_mem I).toLp _) : Cn n → ℂ) x⟫_ℂ).re = _
        rw [hx, RCLike.inner_apply, RCLike.inner_apply]
        simp [Complex.mul_re]
        ring
      rw [hsum_eq, ← integral_finsetSum _ fun I _ => hI_int I]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only
      rw [Finset.mul_sum]
    let A_k : ℝ := ∫ x, b_k x * S x
    have hinner_u : (⟪u, w⟫_ℂ).re = A_k := by
      rw [hinner_re u]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp [S]
      congr 1
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hinner_seq_le : ∀ ν : ℕ, 2 * (⟪u_seq ν, w⟫_ℂ).re ≤ C₀ * Qform D u + A_k := by
      intro ν
      rw [hinner_re (u_seq ν), ← integral_const_mul]
      have hint_lhs : Integrable (fun x => 2 * (b_k x * ∑ I : MultiIdx n (q + 1),
          (⟪(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x,
            ((u.ofLp I : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re)) volume := by
        have h_eq : (fun x => b_k x * ∑ I : MultiIdx n (q + 1),
            (⟪(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x,
              ((u.ofLp I : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re) =ᵐ[volume]
            fun x => ∑ I : MultiIdx n (q + 1),
              (⟪(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x,
                ((w.ofLp I : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re := by
          have hall := Filter.eventually_all.mpr fun I => (hw_mem I).coeFn_toLp
          filter_upwards [hall] with x hx
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun I _ => ?_
          change b_k x * _ = (⟪_, (((hw_mem I).toLp _) : Cn n → ℂ) x⟫_ℂ).re
          rw [hx I, RCLike.inner_apply, RCLike.inner_apply]
          simp [Complex.mul_re]
          ring
        exact ((integrable_finsetSum _ fun I _ =>
          Complex.reCLM.integrable_comp (L2.integrable_inner ((u_seq ν).ofLp I) (w.ofLp I))).congr
          h_eq.symm).const_mul 2
      have hint_rhs : Integrable (fun x =>
          b_k x * (∑ I : MultiIdx n (q + 1),
            ‖(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) +
          b_k x * S x) volume :=
        (hbk_mul_int (u_seq ν)).add (hbk_mul_int u)
      calc (∫ x, 2 * (b_k x * ∑ I : MultiIdx n (q + 1),
              (⟪(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x,
                ((u.ofLp I : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re))
          ≤ ∫ x, (b_k x * (∑ I : MultiIdx n (q + 1),
              ‖(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) + b_k x * S x) := by
            refine integral_mono hint_lhs hint_rhs fun x => ?_
            have hsum_cauchy :
                2 * (∑ I : MultiIdx n (q + 1),
                  (⟪(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x,
                    ((u.ofLp I : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re) ≤
                (∑ I : MultiIdx n (q + 1),
                  ‖(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) + S x := by
              dsimp only [S]
              rw [Finset.mul_sum, ← Finset.sum_add_distrib]
              refine Finset.sum_le_sum fun I _ => ?_
              set z₁ := (((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x
              set z₂ := ((u.ofLp I : L2Fn n) : Cn n → ℂ) x
              have hre_le : (⟪z₁, z₂⟫_ℂ).re ≤ ‖z₁‖ * ‖z₂‖ :=
                (Complex.re_le_norm _).trans (norm_inner_le_norm z₁ z₂)
              have hsq : 2 * (‖z₁‖ * ‖z₂‖) ≤ ‖z₁‖ ^ 2 + ‖z₂‖ ^ 2 := by
                linarith [sq_nonneg (‖z₁‖ - ‖z₂‖)]
              linarith
            have hmul := mul_le_mul_of_nonneg_left hsum_cauchy (hbk_bounds x).1
            linarith
        _ = (∫ x, b_k x * ∑ I : MultiIdx n (q + 1),
              ‖(((u_seq ν).ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) + A_k :=
            integral_add (hbk_mul_int (u_seq ν)) (hbk_mul_int u)
        _ ≤ C₀ * Qform D u + A_k := add_le_add (hseq_bound ν) le_rfl
    have htend : Tendsto (fun ν : ℕ => 2 * (⟪u_seq ν, w⟫_ℂ).re) atTop (𝓝 (2 * A_k)) := by
      rw [← hinner_u]
      exact (Complex.continuous_re.tendsto _).comp (hweak w) |>.const_mul 2
    have h2Ak_le : 2 * A_k ≤ C₀ * Qform D u + A_k :=
      le_of_tendsto htend (Eventually.of_forall hinner_seq_le)
    have hAk_le : A_k ≤ C₀ * Qform D u := by linarith
    -- Convert `A_k ≤ C₀ * Qform D u` to `lintegral` on `D`
    have hAk_lintegral :
        ENNReal.ofReal A_k = ∫⁻ x in D, ENNReal.ofReal (min (a₁ x) (k : ℝ)) * Sₑ x := by
      dsimp [A_k]
      rw [ofReal_integral_eq_lintegral_ofReal (hbk_mul_int u)
        (Eventually.of_forall fun x => mul_nonneg (hbk_bounds x).1 (hS_nonneg x))]
      have hind_eq : (fun x => ENNReal.ofReal (b_k x * S x)) =
          D.indicator (fun x => ENNReal.ofReal (min (a₁ x) (k : ℝ)) * Sₑ x) := by
        ext x
        dsimp [b_k]
        by_cases hx : x ∈ D
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
            ENNReal.ofReal_mul (le_min (ha₁_nonneg x hx) (Nat.cast_nonneg k)), hS_ofReal x]
        · simp [Set.indicator_of_notMem hx]
      rw [hind_eq, lintegral_indicator hD_meas]
    rw [← hAk_lintegral]
    exact ENNReal.ofReal_le_ofReal hAk_le
  -- Monotone convergence `k → ∞` on `volume.restrict D`
  let F : ℕ → Cn n → ℝ≥0∞ := fun k x => ENNReal.ofReal (min (a₁ x) (k : ℝ)) * Sₑ x
  have hSₑ_meas : AEMeasurable Sₑ (volume.restrict D) := by
    have h_eq : Sₑ = fun x => ENNReal.ofReal (S x) := funext fun x => (hS_ofReal x).symm
    rw [h_eq]
    exact ENNReal.measurable_ofReal.comp_aemeasurable
      (hS_int.aestronglyMeasurable.aemeasurable.mono_measure Measure.restrict_le_self)
  have hF_meas : ∀ k : ℕ, AEMeasurable (F k) (volume.restrict D) := by
    intro k
    have hmin_meas : AEMeasurable (fun x => min (a₁ x) (k : ℝ)) (volume.restrict D) :=
      ((ha₁_cont.inf continuousOn_const).aestronglyMeasurable hD_meas).aemeasurable
    exact (ENNReal.measurable_ofReal.comp_aemeasurable hmin_meas).mul hSₑ_meas
  have hF_mono : ∀ᵐ x ∂(volume.restrict D), Monotone (fun k : ℕ => F k x) := by
    refine Eventually.of_forall fun x k₁ k₂ hk => ?_
    dsimp [F]
    exact mul_le_mul_of_nonneg_right
      (ENNReal.ofReal_le_ofReal (min_le_min_left (a₁ x) (Nat.cast_le.mpr hk))) zero_le
  have hF_sup : ∀ᵐ x ∂(volume.restrict D),
      (⨆ k : ℕ, F k x) = ENNReal.ofReal (a₁ x) * Sₑ x := by
    refine Eventually.of_forall fun x => ?_
    apply le_antisymm
    · refine iSup_le fun k => ?_
      dsimp [F]
      exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (min_le_left _ _)) zero_le
    · let K₀ : ℕ := ⌈a₁ x⌉₊
      have hmin_eq : min (a₁ x) (K₀ : ℝ) = a₁ x := min_eq_left (Nat.le_ceil (a₁ x))
      calc ENNReal.ofReal (a₁ x) * Sₑ x
          = F K₀ x := by dsimp [F]; rw [hmin_eq]
        _ ≤ ⨆ k : ℕ, F k x := le_iSup (fun k : ℕ => F k x) K₀
  calc (∫⁻ x in D, ENNReal.ofReal (a₁ x) * Sₑ x)
      = ∫⁻ x in D, ⨆ k : ℕ, F k x := (lintegral_congr_ae hF_sup).symm
    _ = ⨆ k : ℕ, ∫⁻ x in D, F k x := lintegral_iSup' hF_meas hF_mono
    _ ≤ ENNReal.ofReal (C₀ * Qform D u) := iSup_le htrunc

end Aux

open CConvexGromov MeasureTheory
open scoped ENNReal

/-- [thm:matrix] **Theorem 9.1** (Matrix-weighted estimate). Let `D ⋐ ℂⁿ` be pseudoconvex
(`Bornology.IsBounded D`, `IsPseudoconvex D`) and `1 ≤ q_paper ≤ n` (`q < n`, degree `q + 1`).
Suppose `lam ∈ L^∞(D; ℝ)` (`MemLp lam ⊤ (volume.restrict D)`) and `a : ℂⁿ → ℝ` is continuous and
nonnegative on `D` satisfying `H^{[q+1]}_lam ≥ a · Id` in distributions on `D`
(`HessGeOn (q := q) D lam a`, specialized to scalar endomorphism fields `A(z) = a(z) Id`; paper §9). Then for an absolute constant `C > 0` (chosen before
`n, q, D, lam, a, u`) and every `u ∈ 𝒱_{q+1}(D)`,
`∫⁻_{z ∈ D} a(z) |u(z)|² dV(z) ≤ C max(1, osc_D lam) Q_D(u)`.

Stated using `lintegral` (`∫⁻` in `ℝ≥0∞`) so that `≤ ENNReal.ofReal (...)` simultaneously asserts
integrability of `z ↦ a(z) |u(z)|²` on `D` and the numerical upper bound, avoiding Mathlib's
Bochner-integral `0` junk value on non-integrable functions. -/
theorem thm_9_1 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n q : ℕ}, q < n →
      ∀ (D : Set (Cn n)) (lam a : Cn n → ℝ),
        Bornology.IsBounded D → IsPseudoconvex D →
        MemLp lam ⊤ (volume.restrict D) →
        ContinuousOn a D → (∀ x ∈ D, 0 ≤ a x) →
        HessGeOn (q := q) D lam a →
        ∀ u : L2Form n (q + 1), InV D u →
          (∫⁻ x in D, ENNReal.ofReal (a x) *
            (∑ I : MultiIdx n (q + 1),
              ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) ≤
            ENNReal.ofReal (C * max 1 (essOsc D lam) * Qform D u) := by
  refine ⟨16 * Real.exp (5 / 4), by positivity, ?_⟩
  intro n q hq D lam a hb hpc hlam ha_cont ha_nonneg hhess u hu
  have hD_meas : MeasurableSet D := hpc.isOpen.measurableSet
  let Θ : ℝ := max 1 (essOsc D lam)
  have hΘ_ge_one : 1 ≤ Θ := le_max_left 1 _
  have hΘ_pos : 0 < Θ := zero_lt_one.trans_le hΘ_ge_one
  have hΘ_inv_nonneg : 0 ≤ Θ⁻¹ := inv_nonneg.mpr hΘ_pos.le
  let m₀ : ℝ := essInf lam (volume.restrict D)
  let lam_mk : Cn n → ℝ := hlam.aestronglyMeasurable.mk lam
  have hlam_mk_meas : Measurable lam_mk :=
    hlam.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hlam_ae_mk : lam =ᵐ[volume.restrict D] lam_mk := hlam.aestronglyMeasurable.ae_eq_mk
  let lam₁ : Cn n → ℝ := fun x => Θ⁻¹ * (lam x - m₀)
  let a₁ : Cn n → ℝ := fun x => Θ⁻¹ * a x
  let lam₂ : Cn n → ℝ := D.indicator (fun x => max 0 (min 1 (Θ⁻¹ * (lam_mk x - m₀))))
  have hlam₂_meas : Measurable lam₂ :=
    (measurable_const.max (measurable_const.min
      (measurable_const.mul (hlam_mk_meas.sub measurable_const)))).indicator hD_meas
  have hlam₂_bound : ∀ x, 0 ≤ lam₂ x ∧ lam₂ x ≤ 1 := by
    intro x
    dsimp [lam₂]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
    · rw [Set.indicator_of_notMem hx]
      exact ⟨le_rfl, zero_le_one⟩
  have hlam₂_int : Integrable lam₂ volume := by
    have hind_const : Integrable (D.indicator (fun _ : Cn n => (1 : ℝ))) volume :=
      (integrable_indicator_iff hD_meas).mpr (integrableOn_const hb.measure_lt_top.ne)
    refine Integrable.mono' hind_const hlam₂_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun x => ?_)
    dsimp [lam₂]
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (min_le_left _ _)
    · simp [Set.indicator_of_notMem hx]
  have hlam₁_ae_lam₂ : lam₁ =ᵐ[volume.restrict D] lam₂ := by
    filter_upwards [essInf_le_ae_and_ae_le_essSup hlam, hlam_ae_mk, ae_restrict_mem hD_meas]
      with x hx_bounds hx_mk hxD
    have hsub_nonneg : 0 ≤ lam x - m₀ := sub_nonneg.mpr hx_bounds.1
    have hsub_le_osc : lam x - m₀ ≤ Θ := by
      have h1 : lam x - m₀ ≤ essOsc D lam := sub_le_sub_right hx_bounds.2 m₀
      exact h1.trans (le_max_right 1 _)
    have hv_nonneg : 0 ≤ Θ⁻¹ * (lam_mk x - m₀) := by
      rw [← hx_mk]
      exact mul_nonneg hΘ_inv_nonneg hsub_nonneg
    have hv_le_one : Θ⁻¹ * (lam_mk x - m₀) ≤ 1 := by
      rw [← hx_mk]
      calc Θ⁻¹ * (lam x - m₀) ≤ Θ⁻¹ * Θ := mul_le_mul_of_nonneg_left hsub_le_osc hΘ_inv_nonneg
        _ = 1 := inv_mul_cancel₀ hΘ_pos.ne'
    dsimp [lam₁, lam₂]
    rw [Set.indicator_of_mem hxD, min_eq_right hv_le_one, max_eq_right hv_nonneg, hx_mk]
  have hhess₂ : HessGeOn (q := q) D lam₂ a₁ := by
    have hlam_loc : LocallyIntegrableOn lam D volume :=
      locallyIntegrableOn_of_memLp_top hD_meas hlam
    have hhess_shift : HessGeOn (q := q) D (fun x => lam x - m₀) a := by
      simpa only [sub_eq_add_neg] using hhess.add_const hlam_loc (-m₀)
    have hhess₁ : HessGeOn (q := q) D lam₁ a₁ :=
      hhess_shift.const_mul_of_nonneg hΘ_inv_nonneg
    exact hhess₁.congr_ae hD_meas hlam₁_ae_lam₂ Filter.EventuallyEq.rfl
  have ha₁_cont : ContinuousOn a₁ D := continuousOn_const.mul ha_cont
  have ha₁_nonneg : ∀ x ∈ D, 0 ≤ a₁ x := fun x hx => mul_nonneg hΘ_inv_nonneg (ha_nonneg x hx)
  have hnorm_est := normalized_domain_estimate hq hb hpc hlam₂_meas hlam₂_int hlam₂_bound
    ha₁_cont ha₁_nonneg hhess₂ u hu
  have hcongr :
      (∫⁻ x in D, ENNReal.ofReal (a x) *
        (∑ I : MultiIdx n (q + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) =
      ENNReal.ofReal Θ *
        (∫⁻ x in D, ENNReal.ofReal (a₁ x) *
          (∑ I : MultiIdx n (q + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) := by
    rw [← lintegral_const_mul' (ENNReal.ofReal Θ) _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun x => ?_
    rw [← mul_assoc, ← ENNReal.ofReal_mul hΘ_pos.le]
    dsimp [a₁]
    rw [mul_inv_cancel_left₀ hΘ_pos.ne']
  rw [hcongr]
  calc ENNReal.ofReal Θ *
          (∫⁻ x in D, ENNReal.ofReal (a₁ x) *
            (∑ I : MultiIdx n (q + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2))
      ≤ ENNReal.ofReal Θ * ENNReal.ofReal (16 * Real.exp (5 / 4) * Qform D u) :=
        mul_le_mul_of_nonneg_left hnorm_est zero_le
    _ = ENNReal.ofReal (16 * Real.exp (5 / 4) * Θ * Qform D u) := by
        rw [← ENNReal.ofReal_mul hΘ_pos.le]
        congr 1
        ring

end CConvexGromov.Paper
