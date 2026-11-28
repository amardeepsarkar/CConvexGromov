import CConvexGromov.Foundations.Spectral
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Foundations.API.Spectral
import CConvexGromov.Cited.Mkh
import CConvexGromov.Cited.HormanderExhaustion
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 8.1: Uniform `L²` estimates (`[lem:uniform-L2]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov Set
open scoped InnerProductSpace

section

open MeasureTheory Filter
open scoped Topology ContDiff

private lemma aestronglyMeasurable_finset_sum {α β ι : Type*} [MeasurableSpace α]
    {μ : Measure α} [TopologicalSpace β] [AddCommMonoid β] [ContinuousAdd β]
    (s : Finset ι) {f : ι → α → β}
    (hf : ∀ i ∈ s, AEStronglyMeasurable (f i) μ) :
    AEStronglyMeasurable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [aestronglyMeasurable_const]
  | @insert a s ha ih =>
      have h_eq : (fun x => ∑ i ∈ insert a s, f i x) =
          fun x => f a x + ∑ i ∈ s, f i x := by
        ext x
        exact Finset.sum_insert ha
      rw [h_eq]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma dPartial_const_mul_norm_sq {n : ℕ} (t : ℝ) (j : Fin n) (x : Cn n) :
    dPartial j (fun y : Cn n => ((t * ‖y‖ ^ 2 : ℝ) : ℂ)) x =
      (t : ℂ) * dPartial j (fun y : Cn n => ((‖y‖ ^ 2 : ℝ) : ℂ)) x := by
  have hdiff : DifferentiableAt ℝ (fun y : Cn n => ((‖y‖ ^ 2 : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.differentiableAt.comp x
      (((contDiff_norm_sq ℝ : ContDiff ℝ 2 (fun y : Cn n => ‖y‖ ^ 2)).differentiable
        (by norm_num)) x)
  have hfun : (fun y : Cn n => ((t * ‖y‖ ^ 2 : ℝ) : ℂ)) =
      fun y : Cn n => (t : ℂ) * ((‖y‖ ^ 2 : ℝ) : ℂ) := by
    ext y
    push_cast
    rfl
  rw [hfun]
  unfold dPartial
  rw [fderiv_const_mul_apply (t : ℂ) hdiff, fderiv_const_mul_apply (t : ℂ) hdiff]
  ring

private lemma dbarPartial_const_mul_norm_sq {n : ℕ} (t : ℝ) (k : Fin n) (x : Cn n) :
    dbarPartial k (fun y : Cn n => ((t * ‖y‖ ^ 2 : ℝ) : ℂ)) x =
      (t : ℂ) * dbarPartial k (fun y : Cn n => ((‖y‖ ^ 2 : ℝ) : ℂ)) x := by
  have hstar_t : star (t : ℂ) = (t : ℂ) := by simp
  rw [← star_dPartial_ofReal (fun y : Cn n => t * ‖y‖ ^ 2) k x,
    dPartial_const_mul_norm_sq t k x, star_mul, hstar_t,
    star_dPartial_ofReal (fun y : Cn n => ‖y‖ ^ 2) k x, mul_comm]

private lemma ddbarTest_const_mul_norm_sq {n : ℕ} (t : ℝ) (j k : Fin n) (x : Cn n) :
    ddbarTest (fun z : Cn n => t * ‖z‖ ^ 2) j k x =
      (t : ℂ) * ddbarTest (fun z : Cn n => ‖z‖ ^ 2) j k x := by
  unfold ddbarTest
  have hinner : dbarPartial k (fun y : Cn n => ((t * ‖y‖ ^ 2 : ℝ) : ℂ)) =
      fun y => (t : ℂ) * dbarPartial k (fun z : Cn n => ((‖z‖ ^ 2 : ℝ) : ℂ)) y := by
    ext y
    exact dbarPartial_const_mul_norm_sq t k y
  have hdiff : DifferentiableAt ℝ
      (dbarPartial k (fun z : Cn n => ((‖z‖ ^ 2 : ℝ) : ℂ))) x := by
    have heq : dbarPartial k (fun z : Cn n => ((‖z‖ ^ 2 : ℝ) : ℂ)) =
        ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ) := by
      ext y
      exact dbarPartial_norm_sq k y
    rw [heq]
    exact ((EuclideanSpace.proj k : Cn n →L[ℂ] ℂ).restrictScalars ℝ).differentiableAt
  rw [hinner]
  unfold dPartial
  rw [fderiv_const_mul_apply (t : ℂ) hdiff, fderiv_const_mul_apply (t : ℂ) hdiff]
  ring

private lemma leviFormForm_const_mul_norm_sq {n q : ℕ} (t : ℝ) (u : L2Form n (q + 1))
    (x : Cn n) :
    leviFormForm (fun z : Cn n => t * ‖z‖ ^ 2) u x =
      t * leviFormForm (fun z : Cn n => ‖z‖ ^ 2) u x := by
  unfold leviFormForm
  dsimp only
  simp_rw [ddbarTest_const_mul_norm_sq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun K _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hmul : ((t : ℂ) * ddbarTest (fun z : Cn n => ‖z‖ ^ 2) j k x *
      formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K *
      star (formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) k K)) =
      (t : ℂ) * (ddbarTest (fun z : Cn n => ‖z‖ ^ 2) j k x *
        formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K *
        star (formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) k K)) := by
    ring
  rw [hmul]
  simp [Complex.mul_re]

private lemma dPhiContract_const_mul_norm_sq {n q : ℕ} (t : ℝ) (u : L2Form n (q + 1))
    (K : MultiIdx n q) (x : Cn n) :
    dPhiContract (fun z : Cn n => t * ‖z‖ ^ 2) u K x =
      (t : ℂ) * dFormReal (fun z : Cn n => ‖z‖ ^ 2) x
        (WithLp.toLp 2 (fun j =>
          formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K)) := by
  unfold dPhiContract dFormReal
  dsimp only
  simp_rw [dPartial_const_mul_norm_sq]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change (t : ℂ) * dPartial j (fun y : Cn n => ((‖y‖ ^ 2 : ℝ) : ℂ)) x *
      formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K =
    (t : ℂ) * (dPartial j (fun y : Cn n => ((‖y‖ ^ 2 : ℝ) : ℂ)) x *
      formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K)
  ring

private lemma smooth_coercive_of_pos {n q : ℕ} {R : ℝ} (hR : 0 < R)
    {U : Set (Cn n)} (hU : U ⊆ Metric.ball 0 R) (hpc : IsPseudoconvex U)
    (hs : HasSmoothBoundary U) (u : L2Form n (q + 1)) (hu : InV U u) :
    ‖u‖ ^ 2 ≤ (16 * Real.exp (1 / 4) * R ^ 2) * Qform U u := by
  rcases hu with ⟨hu_supp, ⟨du, hdu⟩, ⟨dsu, hdsu⟩⟩
  have hu_inV : InV U u := ⟨hu_supp, ⟨du, hdu⟩, ⟨dsu, hdsu⟩⟩
  have hb : Bornology.IsBounded U := Metric.isBounded_ball.subset hU
  have hU_meas : MeasurableSet U := hpc.isOpen.measurableSet
  let t : ℝ := 1 / (4 * R ^ 2)
  have ht_pos : 0 < t := by positivity
  have htR : t * R ^ 2 = 1 / 4 := by
    dsimp [t]
    field_simp [hR.ne']
  let φ : Cn n → ℝ := fun z => t * ‖z‖ ^ 2
  have hφ : ContDiff ℝ 2 φ := contDiff_const.mul (contDiff_norm_sq ℝ)
  have hφ_nonneg : ∀ x : Cn n, 0 ≤ φ x := fun x => by dsimp [φ]; positivity
  have hexp_pos : ∀ x : Cn n, 0 < Real.exp (-φ x) := fun x => Real.exp_pos _
  have hexp_le_one : ∀ x : Cn n, Real.exp (-φ x) ≤ 1 := by
    intro x
    rw [Real.exp_le_one_iff]
    linarith [hφ_nonneg x]
  have hexp_cont : Continuous (fun x : Cn n => Real.exp (-φ x)) :=
    Real.continuous_exp.comp ((continuous_const.mul (continuous_norm.pow 2)).neg)
  have weight_int : ∀ {F : Cn n → ℝ}, Integrable F volume → (∀ x, 0 ≤ F x) →
      IntegrableOn (fun x => F x * Real.exp (-φ x)) U volume := by
    intro F hF hF_nn
    refine (hF.mono' (hF.aestronglyMeasurable.mul hexp_cont.aestronglyMeasurable) ?_).integrableOn
    filter_upwards with x
    change ‖F x * Real.exp (-φ x)‖ ≤ F x
    rw [Real.norm_of_nonneg (mul_nonneg (hF_nn x) (hexp_pos x).le)]
    exact mul_le_of_le_one_right (hF_nn x) (hexp_le_one x)
  let Fu : Cn n → ℝ := fun x =>
    ∑ I : MultiIdx n (q + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2
  let Fdu : Cn n → ℝ := fun x =>
    ∑ J : MultiIdx n (q + 1 + 1), ‖((du.ofLp J : L2Fn n) : Cn n → ℂ) x‖ ^ 2
  let Fdsu : Cn n → ℝ := fun x =>
    ∑ K : MultiIdx n q, ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2
  let Fcomb : Cn n → ℝ := fun x =>
    ∑ K : MultiIdx n q, ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ u K x‖ ^ 2
  have hFu_int : Integrable Fu volume :=
    integrable_finsetSum _ fun I _ => L2Fn.integrable_norm_sq (u.ofLp I)
  have hFdu_int : Integrable Fdu volume :=
    integrable_finsetSum _ fun J _ => L2Fn.integrable_norm_sq (du.ofLp J)
  have hFdsu_int : Integrable Fdsu volume :=
    integrable_finsetSum _ fun K _ => L2Fn.integrable_norm_sq (dsu.ofLp K)
  have hFu_nn : ∀ x, 0 ≤ Fu x := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFdu_nn : ∀ x, 0 ≤ Fdu x := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hFdsu_nn : ∀ x, 0 ≤ Fdsu x := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hlevi_eq : ∀ x : Cn n, leviFormForm φ u x = t * ((q : ℝ) + 1) * Fu x := by
    intro x
    rw [leviFormForm_const_mul_norm_sq, leviFormForm_norm_sq]
    ring
  have hlevi_nn : ∀ x : Cn n, 0 ≤ leviFormForm φ u x := by
    intro x
    rw [hlevi_eq x]
    exact mul_nonneg (by positivity) (hFu_nn x)
  have hlevi_int : Integrable (fun x => leviFormForm φ u x) volume := by
    have hfun : (fun x => leviFormForm φ u x) = fun x => (t * ((q : ℝ) + 1)) * Fu x := by
      ext x
      exact hlevi_eq x
    rw [hfun]
    exact hFu_int.const_mul _
  have hlevi_w_int : IntegrableOn (fun x => leviFormForm φ u x * Real.exp (-φ x)) U volume :=
    weight_int hlevi_int hlevi_nn
  have hFdu_w_int : IntegrableOn (fun x => Fdu x * Real.exp (-φ x)) U volume :=
    weight_int hFdu_int hFdu_nn
  have hFdsu_w_int : IntegrableOn (fun x => Fdsu x * Real.exp (-φ x)) U volume :=
    weight_int hFdsu_int hFdsu_nn
  have hdphi_bound : ∀ x ∈ U,
      (∑ K : MultiIdx n q, ‖dPhiContract φ u K x‖ ^ 2) ≤ (1 / 4) * leviFormForm φ u x := by
    intro x hx
    have hx_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hU hx
    have hx_sq : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_lt.le 2
    have hK_le : ∀ K : MultiIdx n q,
        ‖dPhiContract φ u K x‖ ^ 2 ≤
          t ^ 2 * R ^ 2 *
            leviFormVec (fun z : Cn n => ‖z‖ ^ 2) x
              (WithLp.toLp 2 (fun j =>
                formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K)) := by
      intro K
      let vK : Cn n := WithLp.toLp 2 (fun j =>
        formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K)
      have h1 : ‖dPhiContract φ u K x‖ ^ 2 =
          t ^ 2 * ‖dFormReal (fun z : Cn n => ‖z‖ ^ 2) x vK‖ ^ 2 := by
        rw [dPhiContract_const_mul_norm_sq, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg ht_pos.le, mul_pow]
      have h2 := norm_dFormReal_norm_sq_le x vK
      have hvK_nn : 0 ≤ leviFormVec (fun z : Cn n => ‖z‖ ^ 2) x vK := by
        rw [leviFormVec_norm_sq]
        exact sq_nonneg _
      have h3 : ‖x‖ ^ 2 * leviFormVec (fun z : Cn n => ‖z‖ ^ 2) x vK ≤
          R ^ 2 * leviFormVec (fun z : Cn n => ‖z‖ ^ 2) x vK :=
        mul_le_mul_of_nonneg_right hx_sq hvK_nn
      calc ‖dPhiContract φ u K x‖ ^ 2
          = t ^ 2 * ‖dFormReal (fun z : Cn n => ‖z‖ ^ 2) x vK‖ ^ 2 := h1
        _ ≤ t ^ 2 * (‖x‖ ^ 2 * leviFormVec (fun z : Cn n => ‖z‖ ^ 2) x vK) :=
            mul_le_mul_of_nonneg_left h2 (sq_nonneg t)
        _ ≤ t ^ 2 * (R ^ 2 * leviFormVec (fun z : Cn n => ‖z‖ ^ 2) x vK) :=
            mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
        _ = t ^ 2 * R ^ 2 * leviFormVec (fun z : Cn n => ‖z‖ ^ 2) x vK := by ring
    calc (∑ K : MultiIdx n q, ‖dPhiContract φ u K x‖ ^ 2)
        ≤ ∑ K : MultiIdx n q, t ^ 2 * R ^ 2 *
            leviFormVec (fun z : Cn n => ‖z‖ ^ 2) x
              (WithLp.toLp 2 (fun j =>
                formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K)) :=
          Finset.sum_le_sum fun K _ => hK_le K
      _ = t ^ 2 * R ^ 2 * leviFormForm (fun z : Cn n => ‖z‖ ^ 2) u x := by
          rw [← Finset.mul_sum, leviFormForm_eq_sum_leviFormVec]
      _ = (t * R ^ 2) * leviFormForm φ u x := by
          rw [leviFormForm_const_mul_norm_sq]
          ring
      _ = (1 / 4) * leviFormForm φ u x := by rw [htR]
  have hcomb_bound : ∀ x ∈ U,
      Fcomb x * Real.exp (-φ x) ≤
        2 * (Fdsu x * Real.exp (-φ x)) + (1 / 2) * (leviFormForm φ u x * Real.exp (-φ x)) := by
    intro x hx
    have hsum : Fcomb x ≤ 2 * Fdsu x + 2 * ∑ K : MultiIdx n q, ‖dPhiContract φ u K x‖ ^ 2 := by
      have hterm : ∀ K : MultiIdx n q,
          ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x + dPhiContract φ u K x‖ ^ 2 ≤
            2 * ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2 + 2 * ‖dPhiContract φ u K x‖ ^ 2 := by
        intro K
        let a := ((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x
        let b := dPhiContract φ u K x
        have htri : ‖a + b‖ ^ 2 ≤ (‖a‖ + ‖b‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2
        nlinarith [sq_nonneg (‖a‖ - ‖b‖)]
      calc Fcomb x
          ≤ ∑ K : MultiIdx n q,
              (2 * ‖((dsu.ofLp K : L2Fn n) : Cn n → ℂ) x‖ ^ 2 +
                2 * ‖dPhiContract φ u K x‖ ^ 2) :=
            Finset.sum_le_sum fun K _ => hterm K
        _ = 2 * Fdsu x + 2 * ∑ K : MultiIdx n q, ‖dPhiContract φ u K x‖ ^ 2 := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have h1 : Fcomb x ≤ 2 * Fdsu x + (1 / 2) * leviFormForm φ u x := by
      linarith [hdphi_bound x hx]
    have hmul := mul_le_mul_of_nonneg_right h1 (hexp_pos x).le
    linarith
  have hdphi_meas : ∀ K : MultiIdx n q, AEStronglyMeasurable (dPhiContract φ u K) volume := by
    intro K
    refine aestronglyMeasurable_finset_sum Finset.univ fun j _ => ?_
    have hdp_eq : (fun x : Cn n => dPartial j (fun y => (φ y : ℂ)) x) =
        fun x : Cn n => (t : ℂ) * star (x.ofLp j) := by
      ext x
      rw [dPartial_const_mul_norm_sq, dPartial_norm_sq]
    have hdp_cont : Continuous (fun x : Cn n => dPartial j (fun y => (φ y : ℂ)) x) := by
      rw [hdp_eq]
      exact continuous_const.mul (continuous_star.comp (PiLp.continuous_apply 2 _ j))
    have hfc_meas : AEStronglyMeasurable
        (fun x : Cn n =>
          formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K) volume := by
      by_cases hj : j ∈ K.1
      · have h0 : (fun x : Cn n =>
            formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K) = fun _ => 0 := by
          ext x
          exact formCoeffExt_of_mem _ hj
        rw [h0]
        exact aestronglyMeasurable_const
      · let I' : MultiIdx n (q + 1) :=
          ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩
        have heq : (fun x : Cn n =>
            formCoeffExt (fun I => ((u.ofLp I : L2Fn n) : Cn n → ℂ) x) j K) =
            fun x => wedgeSign K.1 j * ((u.ofLp I' : L2Fn n) : Cn n → ℂ) x := by
          ext x
          exact formCoeffExt_of_notMem _ hj
        rw [heq]
        exact (Lp.aestronglyMeasurable (u.ofLp I')).const_mul _
    exact hdp_cont.aestronglyMeasurable.mul hfc_meas
  have hFcomb_meas : AEStronglyMeasurable Fcomb volume := by
    refine aestronglyMeasurable_finset_sum Finset.univ fun K _ => ?_
    exact (((Lp.aestronglyMeasurable (dsu.ofLp K)).add (hdphi_meas K)).norm.pow 2)
  have hFcomb_w_int : IntegrableOn (fun x => Fcomb x * Real.exp (-φ x)) U volume := by
    have hrhs_int : IntegrableOn
        (fun x => 2 * (Fdsu x * Real.exp (-φ x)) +
          (1 / 2) * (leviFormForm φ u x * Real.exp (-φ x))) U volume :=
      (hFdsu_w_int.const_mul 2).add (hlevi_w_int.const_mul (1 / 2))
    refine hrhs_int.mono'
      (hFcomb_meas.mul hexp_cont.aestronglyMeasurable).restrict ?_
    filter_upwards [ae_restrict_mem hU_meas] with x hx
    have hnn : 0 ≤ Fcomb x * Real.exp (-φ x) :=
      mul_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (hexp_pos x).le
    rw [Real.norm_of_nonneg hnn]
    exact hcomb_bound x hx
  have hmkh := Cited.morreyKohnHormander U hb hpc hs φ hφ u du dsu hu_inV hdu hdsu
  change (∫ x in U, leviFormForm φ u x * Real.exp (-φ x)) ≤
    (∫ x in U, Fdu x * Real.exp (-φ x)) + (∫ x in U, Fcomb x * Real.exp (-φ x)) at hmkh
  have hcomb_int_le : (∫ x in U, Fcomb x * Real.exp (-φ x)) ≤
      2 * (∫ x in U, Fdsu x * Real.exp (-φ x)) +
        (1 / 2) * (∫ x in U, leviFormForm φ u x * Real.exp (-φ x)) := by
    calc (∫ x in U, Fcomb x * Real.exp (-φ x))
        ≤ ∫ x in U, (2 * (Fdsu x * Real.exp (-φ x)) +
            (1 / 2) * (leviFormForm φ u x * Real.exp (-φ x))) :=
          setIntegral_mono_on hFcomb_w_int
            ((hFdsu_w_int.const_mul 2).add (hlevi_w_int.const_mul (1 / 2))) hU_meas hcomb_bound
      _ = 2 * (∫ x in U, Fdsu x * Real.exp (-φ x)) +
            (1 / 2) * (∫ x in U, leviFormForm φ u x * Real.exp (-φ x)) := by
          rw [integral_add (hFdsu_w_int.const_mul 2) (hlevi_w_int.const_mul (1 / 2)),
            integral_const_mul, integral_const_mul]
  have hdu_int_le : (∫ x in U, Fdu x * Real.exp (-φ x)) ≤ ‖du‖ ^ 2 := by
    calc (∫ x in U, Fdu x * Real.exp (-φ x))
        ≤ ∫ x in U, Fdu x :=
          setIntegral_mono_on hFdu_w_int hFdu_int.integrableOn hU_meas fun x _ =>
            mul_le_of_le_one_right (hFdu_nn x) (hexp_le_one x)
      _ = ‖du‖ ^ 2 := hdu.1.setIntegral_sum_norm_sq hU_meas
  have hdsu_int_le : (∫ x in U, Fdsu x * Real.exp (-φ x)) ≤ ‖dsu‖ ^ 2 := by
    calc (∫ x in U, Fdsu x * Real.exp (-φ x))
        ≤ ∫ x in U, Fdsu x :=
          setIntegral_mono_on hFdsu_w_int hFdsu_int.integrableOn hU_meas fun x _ =>
            mul_le_of_le_one_right (hFdsu_nn x) (hexp_le_one x)
      _ = ‖dsu‖ ^ 2 := hdsu.1.setIntegral_sum_norm_sq hU_meas
  have hqform : Qform U u = ‖du‖ ^ 2 + ‖dsu‖ ^ 2 := Qform_eq hpc.isOpen hdu hdsu
  have hI_upper : (∫ x in U, leviFormForm φ u x * Real.exp (-φ x)) ≤ 4 * Qform U u := by
    have hdu_sq_nn : 0 ≤ ‖du‖ ^ 2 := sq_nonneg _
    linarith
  have hI_lower : (t * Real.exp (-(1 / 4 : ℝ))) * ‖u‖ ^ 2 ≤
      ∫ x in U, leviFormForm φ u x * Real.exp (-φ x) := by
    have hpt : ∀ x ∈ U, (t * Real.exp (-(1 / 4 : ℝ))) * Fu x ≤
        leviFormForm φ u x * Real.exp (-φ x) := by
      intro x hx
      have hx_lt : ‖x‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hU hx
      have hx_sq : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx_lt.le 2
      have hφ_le : φ x ≤ 1 / 4 := by
        calc φ x = t * ‖x‖ ^ 2 := rfl
          _ ≤ t * R ^ 2 := mul_le_mul_of_nonneg_left hx_sq ht_pos.le
          _ = 1 / 4 := htR
      have hexp_ge : Real.exp (-(1 / 4 : ℝ)) ≤ Real.exp (-φ x) :=
        Real.exp_le_exp.mpr (by linarith)
      have hq1 : (1 : ℝ) ≤ (q : ℝ) + 1 := by
        linarith [Nat.cast_nonneg (α := ℝ) q]
      have hlevi_ge : t * Fu x ≤ leviFormForm φ u x := by
        rw [hlevi_eq x]
        calc t * Fu x = t * 1 * Fu x := by ring
          _ ≤ t * ((q : ℝ) + 1) * Fu x :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq1 ht_pos.le) (hFu_nn x)
      calc (t * Real.exp (-(1 / 4 : ℝ))) * Fu x
          = (t * Fu x) * Real.exp (-(1 / 4 : ℝ)) := by ring
        _ ≤ leviFormForm φ u x * Real.exp (-φ x) :=
            mul_le_mul hlevi_ge hexp_ge (Real.exp_pos _).le (hlevi_nn x)
    calc (t * Real.exp (-(1 / 4 : ℝ))) * ‖u‖ ^ 2
        = (t * Real.exp (-(1 / 4 : ℝ))) * (∫ x in U, Fu x) := by
            rw [hu_supp.setIntegral_sum_norm_sq hU_meas]
      _ = ∫ x in U, (t * Real.exp (-(1 / 4 : ℝ))) * Fu x :=
            (integral_const_mul _ _).symm
      _ ≤ ∫ x in U, leviFormForm φ u x * Real.exp (-φ x) :=
            setIntegral_mono_on (hFu_int.integrableOn.const_mul _) hlevi_w_int hU_meas hpt
  have hcomb_final : (t * Real.exp (-(1 / 4 : ℝ))) * ‖u‖ ^ 2 ≤ 4 * Qform U u :=
    hI_lower.trans hI_upper
  have hmul_pos : 0 ≤ 4 * R ^ 2 * Real.exp (1 / 4) := by positivity
  have hprod : (4 * R ^ 2 * Real.exp (1 / 4)) * (t * Real.exp (-(1 / 4 : ℝ))) = 1 := by
    have hexp_mul : Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ)) = 1 := by
      rw [← Real.exp_add]
      norm_num
    have ht_mul : 4 * R ^ 2 * t = 1 := by
      dsimp [t]
      field_simp [hR.ne']
    calc (4 * R ^ 2 * Real.exp (1 / 4)) * (t * Real.exp (-(1 / 4 : ℝ)))
        = (4 * R ^ 2 * t) * (Real.exp (1 / 4 : ℝ) * Real.exp (-(1 / 4 : ℝ))) := by ring
      _ = 1 * 1 := by rw [ht_mul, hexp_mul]
      _ = 1 := one_mul 1
  have hscaled := mul_le_mul_of_nonneg_left hcomb_final hmul_pos
  calc ‖u‖ ^ 2
      = ((4 * R ^ 2 * Real.exp (1 / 4)) * (t * Real.exp (-(1 / 4 : ℝ)))) * ‖u‖ ^ 2 := by
          rw [hprod, one_mul]
    _ = (4 * R ^ 2 * Real.exp (1 / 4)) * ((t * Real.exp (-(1 / 4 : ℝ))) * ‖u‖ ^ 2) := by ring
    _ ≤ (4 * R ^ 2 * Real.exp (1 / 4)) * (4 * Qform U u) := hscaled
    _ = (16 * Real.exp (1 / 4) * R ^ 2) * Qform U u := by ring

private lemma smooth_sol_of_pos {n q : ℕ} {R : ℝ} (hR : 0 < R)
    {U : Set (Cn n)} (hU : U ⊆ Metric.ball 0 R) (hpc : IsPseudoconvex U)
    (hs : HasSmoothBoundary U) {g : L2Form n (q + 1)} (hg : IsDbarClosed U g) :
    ∃ a : L2Form n q, SupportedIn U a ∧ IsDbar U a g ∧
      ‖a‖ ≤ Real.sqrt (16 * Real.exp (1 / 4) * R ^ 2) * ‖g‖ := by
  let A : ℝ := 16 * Real.exp (1 / 4) * R ^ 2
  have hA : 0 ≤ A := by positivity
  let C := dbarHilbertComplex U hpc.isOpen
  let g_sub : C.H (q + 1) := ⟨g, hg.1⟩
  have hg_ker : g_sub ∈ (C.T (q + 1)).ker := hg.2
  have hcoer : ∀ u ∈ C.inV q, ‖u‖ ^ 2 ≤ A * C.qForm q u := by
    intro u hu
    rw [dbar_qForm_eq hpc.isOpen u]
    exact smooth_coercive_of_pos hR hU hpc hs u.1 ((mem_dbar_inV_iff hpc.isOpen).mp hu)
  obtain ⟨a_sub, _, ha_graph, ha_sq⟩ := C.exists_preimage_of_coercive q hA hcoer hg_ker
  have ha_le : ‖a_sub.1‖ ≤ Real.sqrt A * ‖g‖ := by
    have hrhs_nn : 0 ≤ Real.sqrt A * ‖g‖ := by positivity
    have hsq : ‖a_sub.1‖ ^ 2 ≤ (Real.sqrt A * ‖g‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hA]
      exact ha_sq
    by_contra hlt
    push Not at hlt
    nlinarith
  exact ⟨a_sub.1, a_sub.2, ha_graph, ha_le⟩

private lemma restrictForm_zero_eq {n q : ℕ} {U : Set (Cn n)} (hU : MeasurableSet U) :
    restrictForm U hU (0 : L2Form n q) = 0 := by
  ext I : 1
  rw [restrictForm_ofLp, WithLp.ofLp_zero, Pi.zero_apply, Lp.ext_iff]
  filter_upwards [coeFn_restrictFn hU (0 : L2Fn n), l2Fn_coeFn_zero] with x hx hz
  rw [hx]
  by_cases hxU : x ∈ U
  · rw [Set.indicator_of_mem hxU, hz]
  · rw [Set.indicator_of_notMem hxU, hz, Pi.zero_apply]

private lemma re_le_norm_complex (z : ℂ) : RCLike.re z ≤ ‖z‖ := by
  have h := RCLike.norm_sq_eq_def (z := z)
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg z]

private lemma norm_restrictForm_le_self {n q : ℕ} {U : Set (Cn n)} (hU : MeasurableSet U)
    (g : L2Form n q) :
    ‖restrictForm U hU g‖ ≤ ‖g‖ := by
  let r := restrictForm U hU g
  have hinner : ⟪r, r⟫_ℂ = ⟪g, r⟫_ℂ :=
    inner_restrictForm_of_supportedIn hU g r (supportedIn_restrictForm hU g)
  have hsq : ‖r‖ ^ 2 ≤ ‖g‖ * ‖r‖ := by
    calc ‖r‖ ^ 2
        = RCLike.re ⟪r, r⟫_ℂ := norm_sq_eq_re_inner r
      _ = RCLike.re ⟪g, r⟫_ℂ := by rw [hinner]
      _ ≤ ‖⟪g, r⟫_ℂ‖ := re_le_norm_complex _
      _ ≤ ‖g‖ * ‖r‖ := norm_inner_le_norm g r
  by_contra hlt
  push Not at hlt
  have hr_pos : 0 < ‖r‖ := lt_of_le_of_lt (norm_nonneg g) hlt
  nlinarith

private lemma exists_ultrafilter_weak_limit {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (x : ℕ → H) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ ν, ‖x ν‖ ≤ M) :
    ∃ (𝒰 : Ultrafilter ℕ), (𝒰 : Filter ℕ) ≤ atTop ∧
      ∃ a : H, ‖a‖ ≤ M ∧
        (∀ w : H, Tendsto (fun ν => ⟪x ν, w⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪a, w⟫_ℂ)) ∧
        (∀ w : H, Tendsto (fun ν => ⟪w, x ν⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w, a⟫_ℂ)) := by
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of atTop
  have h𝒰_top : (𝒰 : Filter ℕ) ≤ atTop := Ultrafilter.of_le atTop
  have hex : ∀ w : H, ∃ z ∈ Metric.closedBall (0 : ℂ) (M * ‖w‖),
      Tendsto (fun ν => ⟪x ν, w⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 z) := by
    intro w
    let f : ℕ → ℂ := fun ν => ⟪x ν, w⟫_ℂ
    have hmem : ∀ ν, f ν ∈ Metric.closedBall (0 : ℂ) (M * ‖w‖) := by
      intro ν
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖⟪x ν, w⟫_ℂ‖
          ≤ ‖x ν‖ * ‖w‖ := norm_inner_le_norm (x ν) w
        _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right (hbdd ν) (norm_nonneg w)
    have hs_mem : Metric.closedBall (0 : ℂ) (M * ‖w‖) ∈ 𝒰.map f :=
      Ultrafilter.mem_map.mpr (Ultrafilter.mem_coe.mp (Eventually.of_forall hmem))
    exact (isCompact_closedBall (0 : ℂ) (M * ‖w‖)).ultrafilter_le_nhds' (𝒰.map f) hs_mem
  let ℓ_fn : H → ℂ := fun w => Classical.choose (hex w)
  have hℓ_norm : ∀ w : H, ‖ℓ_fn w‖ ≤ M * ‖w‖ := fun w => by
    dsimp only [ℓ_fn]
    simpa only [Metric.mem_closedBall, dist_zero_right] using (Classical.choose_spec (hex w)).1
  have hℓ_tend : ∀ w : H, Tendsto (fun ν => ⟪x ν, w⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 (ℓ_fn w)) :=
    fun w => (Classical.choose_spec (hex w)).2
  have hℓ_add : ∀ w₁ w₂ : H, ℓ_fn (w₁ + w₂) = ℓ_fn w₁ + ℓ_fn w₂ := by
    intro w₁ w₂
    have hsum : Tendsto (fun ν => ⟪x ν, w₁ + w₂⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 (ℓ_fn w₁ + ℓ_fn w₂)) := by
      simpa only [inner_add_right] using (hℓ_tend w₁).add (hℓ_tend w₂)
    exact tendsto_nhds_unique (hℓ_tend (w₁ + w₂)) hsum
  have hℓ_smul : ∀ (c : ℂ) (w : H), ℓ_fn (c • w) = c • ℓ_fn w := by
    intro c w
    have hsm : Tendsto (fun ν => ⟪x ν, c • w⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 (c • ℓ_fn w)) := by
      simpa only [inner_smul_right, smul_eq_mul] using (hℓ_tend w).const_mul c
    exact tendsto_nhds_unique (hℓ_tend (c • w)) hsm
  let ℓ_lin : H →ₗ[ℂ] ℂ :=
    { toFun := ℓ_fn
      map_add' := hℓ_add
      map_smul' := fun c w => by simp [hℓ_smul c w] }
  let L : StrongDual ℂ H := ℓ_lin.mkContinuous M hℓ_norm
  have hL_norm : ‖L‖ ≤ M := L.opNorm_le_bound hM hℓ_norm
  let a : H := (InnerProductSpace.toDual ℂ H).symm L
  have ha_norm : ‖a‖ ≤ M := by
    calc ‖a‖ = ‖L‖ := LinearIsometryEquiv.norm_map _ L
      _ ≤ M := hL_norm
  have ha_inner : ∀ w : H, ⟪a, w⟫_ℂ = ℓ_fn w := fun w => InnerProductSpace.toDual_symm_apply
  have hleft : ∀ w : H, Tendsto (fun ν => ⟪x ν, w⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪a, w⟫_ℂ) := by
    intro w
    rw [ha_inner w]
    exact hℓ_tend w
  have hright : ∀ w : H, Tendsto (fun ν => ⟪w, x ν⟫_ℂ) (𝒰 : Filter ℕ) (𝓝 ⟪w, a⟫_ℂ) := by
    intro w
    have hst := (continuous_star.tendsto ⟪a, w⟫_ℂ).comp (hleft w)
    refine hst.congr' (Eventually.of_forall fun ν => ?_) |>.trans_eq ?_
    · change star ⟪x ν, w⟫_ℂ = ⟪w, x ν⟫_ℂ
      rw [Complex.star_def, inner_conj_symm]
    · rw [Complex.star_def, inner_conj_symm]
  exact ⟨𝒰, h𝒰_top, a, ha_norm, hleft, hright⟩

private lemma integral_ofLp_mul_eq_inner {n q : ℕ} (I : MultiIdx n q) {ψ : Cn n → ℂ}
    (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ) :
    ∃ W : L2Form n q, ∀ u : L2Form n q,
      (∫ x, ((u.ofLp I : L2Fn n) : Cn n → ℂ) x * ψ x) = ⟪W, u⟫_ℂ := by
  classical
  have hstar_cont : Continuous (fun x => star (ψ x)) := continuous_star.comp hψ_cont
  have hstar_cs : HasCompactSupport (fun x => star (ψ x)) :=
    hψ_cs.comp_left (by simp : star (0 : ℂ) = 0)
  let ψ_lp : L2Fn n := testFnToL2 hstar_cont hstar_cs
  let W : L2Form n q := WithLp.toLp 2 (fun I' => if I' = I then ψ_lp else 0)
  refine ⟨W, fun u => ?_⟩
  rw [PiLp.inner_apply, Finset.sum_eq_single I
    (fun I' _ hne => by simp [W, hne])
    (fun hnot => (hnot (Finset.mem_univ I)).elim)]
  simp only [W, ↓reduceIte, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testFnToL2 hstar_cont hstar_cs] with x hx
  rw [hx]
  simp [RCLike.inner_apply, mul_comm]

end

/-- Part 1 of Lemma 8.1: for every `n : ℕ` and `R : ℝ`, there exists `C_R > 0` (chosen before
`D`, `q`, and `g`, hence depending only on `n` and `R`) such that on every pseudoconvex open set
`D ⊆ B(0, R) ⊂ ℂⁿ` and in every degree `q + 1` with `q < n` (`1 ≤ j ≤ n` in paper indexing),
every `∂̄`-closed `(0, q + 1)`-form `g` on `D` admits `a ∈ dom ∂̄_q` solving `∂̄a = g` with
`‖a‖ ≤ C_R * ‖g‖`. -/
theorem lem_8_1_sol (n : ℕ) (R : ℝ) :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ (D : Set (Cn n)), D ⊆ Metric.ball 0 R → IsPseudoconvex D →
        ∀ q : ℕ, q < n →
          ∀ g : L2Form n (q + 1), IsDbarClosed D g →
            ∃ a : L2Form n q, SupportedIn D a ∧ IsDbar D a g ∧ ‖a‖ ≤ C_R * ‖g‖ := by
  let R' : ℝ := max R 1
  have hR' : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  let A : ℝ := 16 * Real.exp (1 / 4) * R' ^ 2
  have hA_pos : 0 < A := by positivity
  let C_R : ℝ := Real.sqrt A
  have hC_pos : 0 < C_R := Real.sqrt_pos.mpr hA_pos
  refine ⟨C_R, hC_pos, fun D hD hpc q _hq g hg => ?_⟩
  have hD' : D ⊆ Metric.ball 0 R' := hD.trans (Metric.ball_subset_ball (le_max_left R 1))
  have hbD : Bornology.IsBounded D := Metric.isBounded_ball.subset hD'
  obtain ⟨U, hU_cl, hU_reg, hU_union⟩ :=
    Cited.hormander_smooth_pseudoconvex_exhaustion D hbD hpc
  have hU_sub_D : ∀ ν, U ν ⊆ D := fun ν => subset_closure.trans (hU_cl ν).2
  have hU_sub_ball : ∀ ν, U ν ⊆ Metric.ball 0 R' := fun ν => (hU_sub_D ν).trans hD'
  have hU_mono : Monotone U :=
    monotone_nat_of_le_succ fun ν => subset_closure.trans (hU_cl ν).1
  have hU_open : ∀ ν, IsOpen (U ν) := fun ν => (hU_reg ν).1.isOpen
  have hU_meas : ∀ ν, MeasurableSet (U ν) := fun ν => (hU_open ν).measurableSet
  let g_seq : ℕ → L2Form n (q + 1) := fun ν => restrictForm (U ν) (hU_meas ν) g
  have hex_ν : ∀ ν, ∃ a : L2Form n q,
      SupportedIn (U ν) a ∧ IsDbar (U ν) a (g_seq ν) ∧ ‖a‖ ≤ C_R * ‖g_seq ν‖ := by
    intro ν
    have hg_ν : IsDbarClosed (U ν) (g_seq ν) :=
      ⟨supportedIn_restrictForm (hU_meas ν) g, by
        simpa [g_seq, restrictForm_zero_eq (hU_meas ν)] using
          hg.2.restrict (hU_sub_D ν) (hU_meas ν)⟩
    exact smooth_sol_of_pos hR' (hU_sub_ball ν) (hU_reg ν).1 (hU_reg ν).2 hg_ν
  let a_seq : ℕ → L2Form n q := fun ν => Classical.choose (hex_ν ν)
  have ha_supp_D : ∀ ν, SupportedIn D (a_seq ν) :=
    fun ν => (Classical.choose_spec (hex_ν ν)).1.mono (hU_sub_D ν)
  have ha_dbar : ∀ ν, IsDbar (U ν) (a_seq ν) (g_seq ν) :=
    fun ν => (Classical.choose_spec (hex_ν ν)).2.1
  have ha_bdd : ∀ ν, ‖a_seq ν‖ ≤ C_R * ‖g‖ := fun ν =>
    ((Classical.choose_spec (hex_ν ν)).2.2).trans
      (mul_le_mul_of_nonneg_left (norm_restrictForm_le_self (hU_meas ν) g) hC_pos.le)
  obtain ⟨𝒰, h𝒰_top, a, ha_norm, ha_left, ha_right⟩ :=
    exists_ultrafilter_weak_limit a_seq (by positivity) ha_bdd
  have ha_supp : SupportedIn D a := by
    let M_D := supportedInSubmodule D q
    suffices ha_mem : a ∈ M_D from ha_mem
    rw [← M_D.orthogonal_orthogonal, Submodule.mem_orthogonal]
    intro w hw
    have h0 : ∀ ν, ⟪a_seq ν, w⟫_ℂ = 0 :=
      fun ν => (M_D.mem_orthogonal w).mp hw (a_seq ν) (ha_supp_D ν)
    have hlim0 : ⟪a, w⟫_ℂ = 0 :=
      tendsto_nhds_unique (ha_left w)
        ((tendsto_const_nhds (x := (0 : ℂ))).congr fun ν => (h0 ν).symm)
    exact inner_eq_zero_symm.mp hlim0
  have ha_sol : IsDbar D a g := by
    refine ⟨hg.1, fun J φ hφ => ?_⟩
    obtain ⟨ν₀, hν₀⟩ :=
      hφ.2.1.elim_directed_cover U hU_open (hU_union.symm ▸ hφ.2.2) hU_mono.directed_le
    have hev_eq : ∀ᶠ ν in (𝒰 : Filter ℕ),
        (-∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
          ∫ x, (((a_seq ν).ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
            dbarPartial j.1 φ x) =
        ∫ x, ((g.ofLp J : L2Fn n) : Cn n → ℂ) x * φ x := by
      refine (Filter.eventually_ge_atTop ν₀).filter_mono h𝒰_top |>.mono fun ν hν => ?_
      have hφ_ν : IsTestFn (U ν) φ := ⟨hφ.1, hφ.2.1, hν₀.trans (hU_mono hν)⟩
      rw [← (ha_dbar ν).2 J φ hφ_ν]
      dsimp only [g_seq]
      rw [restrictForm_ofLp]
      refine MeasureTheory.integral_congr_ae ?_
      filter_upwards [coeFn_restrictFn (hU_meas ν) (g.ofLp J)] with x hx
      rw [hx]
      by_cases hxU : x ∈ U ν
      · rw [Set.indicator_of_mem hxU]
      · have hφ0 : φ x = 0 :=
          image_eq_zero_of_notMem_tsupport fun hm => hxU (hφ_ν.2.2 hm)
        simp [hφ0]
    have hrhs_tend : Filter.Tendsto
        (fun ν => -∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
          ∫ x, (((a_seq ν).ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
            dbarPartial j.1 φ x)
        (𝒰 : Filter ℕ)
        (nhds (-∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
          ∫ x, ((a.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
            dbarPartial j.1 φ x)) := by
      refine Filter.Tendsto.neg (tendsto_finsetSum _ fun j _ => ?_)
      have hφj := hφ.dbarPartial j.1
      obtain ⟨W, hW⟩ :=
        integral_ofLp_mul_eq_inner (J.erase j.1 j.2) hφj.1.continuous hφj.2.1
      simp_rw [hW]
      exact (ha_right W).const_mul _
    have hconst_tend : Filter.Tendsto
        (fun ν => -∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
          ∫ x, (((a_seq ν).ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
            dbarPartial j.1 φ x)
        (𝒰 : Filter ℕ)
        (nhds (∫ x, ((g.ofLp J : L2Fn n) : Cn n → ℂ) x * φ x)) :=
      tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hev_eq)
    exact tendsto_nhds_unique hconst_tend hrhs_tend
  exact ⟨a, ha_supp, ha_sol, ha_norm⟩

/-- Part 2 of Lemma 8.1: on any pseudoconvex open set `D ⊆ B(0, R) ⊂ ℂⁿ`, for every `q < n`,
`Ran ∂̄_q = ker ∂̄_{q+1}` and `Ran ∂̄_q` is closed in `L2Form n (q + 1)`. -/
theorem lem_8_1_closed_range {n : ℕ} (R : ℝ) (D : Set (Cn n))
    (hD : D ⊆ Metric.ball 0 R) (hpc : IsPseudoconvex D) (q : ℕ) (hq : q < n) :
    {g : L2Form n (q + 1) | ∃ a : L2Form n q, SupportedIn D a ∧ IsDbar D a g} =
      {g : L2Form n (q + 1) | IsDbarClosed D g} ∧
    IsClosed {g : L2Form n (q + 1) | ∃ a : L2Form n q, SupportedIn D a ∧ IsDbar D a g} := by
  obtain ⟨_, _, hsol⟩ := lem_8_1_sol n R
  have heq : {g : L2Form n (q + 1) | ∃ a : L2Form n q, SupportedIn D a ∧ IsDbar D a g} =
      {g : L2Form n (q + 1) | IsDbarClosed D g} := by
    ext g
    constructor
    · rintro ⟨_, _, hag⟩
      exact hag.isDbarClosed
    · intro hg
      obtain ⟨a, ha_supp, hag, _⟩ := hsol D hD hpc q hq g hg
      exact ⟨a, ha_supp, hag⟩
  refine ⟨heq, ?_⟩
  rw [heq]
  exact isClosed_isDbarClosed D (q + 1)

/-- Part 3 of Lemma 8.1 (paper, (8.1)): for every `n : ℕ` and `R : ℝ`, there exists `C_R > 0`
(chosen before `D`, `q`, and `u`, hence depending only on `n` and `R`) such that on every
pseudoconvex open set `D ⊆ B(0, R) ⊂ ℂⁿ` and every `q < n`, `‖u‖² ≤ C_R * Q_D(u)` holds for all
`u ∈ 𝒱_{q+1}(D)`. -/
theorem lem_8_1_coercive (n : ℕ) (R : ℝ) :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ (D : Set (Cn n)), D ⊆ Metric.ball 0 R → IsPseudoconvex D →
        ∀ q : ℕ, q < n →
          ∀ u : L2Form n (q + 1), InV D u → ‖u‖ ^ 2 ≤ C_R * Qform D u := by
  obtain ⟨C₁, hC₁_pos, hsol⟩ := lem_8_1_sol n R
  refine ⟨C₁ ^ 2, sq_pos_of_pos hC₁_pos, fun D hD hpc q hq u hu => ?_⟩
  rcases hu with ⟨hu_supp, ⟨du, hdu⟩, ⟨dsu, hdsu⟩⟩
  let C := dbarHilbertComplex D hpc.isOpen
  let K := (C.T (q + 1)).ker
  let u_sub : C.H (q + 1) := ⟨u, hu_supp⟩
  let h_sub : C.H (q + 1) := K.starProjection u_sub
  let b_sub : C.H (q + 1) := u_sub - h_sub
  have hh_ker : h_sub ∈ K := K.starProjection_apply_mem u_sub
  have hb_orth : b_sub ∈ Kᗮ := K.sub_starProjection_mem_orthogonal u_sub
  have horth_hb : ⟪h_sub.1, b_sub.1⟫_ℂ = 0 :=
    (K.mem_orthogonal b_sub).mp hb_orth h_sub hh_ker
  have hu_decomp : u = h_sub.1 + b_sub.1 := (add_sub_cancel h_sub.1 u).symm
  have hpyth : ‖u‖ ^ 2 = ‖h_sub.1‖ ^ 2 + ‖b_sub.1‖ ^ 2 := by
    rw [hu_decomp, norm_add_sq (𝕜 := ℂ), horth_hb]
    simp
  have hh_bound : ‖h_sub.1‖ ^ 2 ≤ C₁ ^ 2 * ‖dsu‖ ^ 2 := by
    have hh_closed : IsDbarClosed D h_sub.1 := ⟨h_sub.2, hh_ker⟩
    obtain ⟨a, ha_supp, ha_dbar, ha_norm⟩ := hsol D hD hpc q hq h_sub.1 hh_closed
    have hpair1 : ⟪h_sub.1, u⟫_ℂ = ⟪h_sub.1, h_sub.1⟫_ℂ := by
      rw [hu_decomp, inner_add_right, horth_hb, add_zero]
    have hpair2 : ⟪h_sub.1, u⟫_ℂ = ⟪a, dsu⟫_ℂ := hdsu.2 a h_sub.1 ha_supp ha_dbar
    have hnorm_sq : ‖h_sub.1‖ ^ 2 ≤ (C₁ * ‖dsu‖) * ‖h_sub.1‖ := by
      calc ‖h_sub.1‖ ^ 2
          = RCLike.re ⟪h_sub.1, h_sub.1⟫_ℂ := norm_sq_eq_re_inner h_sub.1
        _ = RCLike.re ⟪a, dsu⟫_ℂ := by rw [← hpair1, hpair2]
        _ ≤ ‖⟪a, dsu⟫_ℂ‖ := re_le_norm_complex _
        _ ≤ ‖a‖ * ‖dsu‖ := norm_inner_le_norm a dsu
        _ ≤ (C₁ * ‖h_sub.1‖) * ‖dsu‖ := mul_le_mul_of_nonneg_right ha_norm (norm_nonneg dsu)
        _ = (C₁ * ‖dsu‖) * ‖h_sub.1‖ := by ring
    have hh_le : ‖h_sub.1‖ ≤ C₁ * ‖dsu‖ := by
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ‖h_sub.1‖ := lt_of_le_of_lt (by positivity) hlt
      nlinarith
    calc ‖h_sub.1‖ ^ 2
        ≤ (C₁ * ‖dsu‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hh_le 2
      _ = C₁ ^ 2 * ‖dsu‖ ^ 2 := mul_pow _ _ 2
  have hb_bound : ‖b_sub.1‖ ^ 2 ≤ C₁ ^ 2 * ‖du‖ ^ 2 := by
    by_cases hq1 : q + 1 < n
    · obtain ⟨w, hw_supp, hw_dbar, hw_norm⟩ :=
        hsol D hD hpc (q + 1) hq1 du hdu.isDbarClosed
      let w_sub : C.H (q + 1) := ⟨w, hw_supp⟩
      have hb_dbar : IsDbar D b_sub.1 du := by
        have hh0 : IsDbar D h_sub.1 0 := hh_ker
        have hsub := hdu.sub hh0
        rwa [sub_zero] at hsub
      have hw_diff_ker : w_sub - b_sub ∈ K := by
        change IsDbar D (w - b_sub.1) 0
        simpa using hw_dbar.sub hb_dbar
      have horth_wb : ⟪(w_sub - b_sub).1, b_sub.1⟫_ℂ = 0 :=
        (K.mem_orthogonal b_sub).mp hb_orth (w_sub - b_sub) hw_diff_ker
      have hw_decomp : w = (w_sub - b_sub).1 + b_sub.1 := (sub_add_cancel w b_sub.1).symm
      have hw_pyth : ‖w‖ ^ 2 = ‖(w_sub - b_sub).1‖ ^ 2 + ‖b_sub.1‖ ^ 2 := by
        rw [hw_decomp, norm_add_sq (𝕜 := ℂ), horth_wb]
        simp
      calc ‖b_sub.1‖ ^ 2
          ≤ ‖w‖ ^ 2 := by linarith [sq_nonneg ‖(w_sub - b_sub).1‖]
        _ ≤ (C₁ * ‖du‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) hw_norm 2
        _ = C₁ ^ 2 * ‖du‖ ^ 2 := mul_pow _ _ 2
    · have hu_ker : u_sub ∈ K := isDbar_zero_of_le D (Nat.le_of_not_lt hq1) u
      have hb_ker : b_sub ∈ K := K.sub_mem hu_ker hh_ker
      have hb_zero_inner : ⟪b_sub, b_sub⟫_ℂ = 0 :=
        (K.mem_orthogonal b_sub).mp hb_orth b_sub hb_ker
      have hb_zero : b_sub = 0 := inner_self_eq_zero.mp hb_zero_inner
      have hb1_zero : b_sub.1 = 0 := congrArg Subtype.val hb_zero
      rw [hb1_zero, norm_zero, sq, mul_zero]
      positivity
  rw [Qform_eq hpc.isOpen hdu hdsu, hpyth]
  linarith

section

private lemma exists_submodule_riesz_adjoint {E H : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (W : Submodule ℂ E) [CompleteSpace W] (ι : W →L[ℂ] H) :
    ∃ adj : H →L[ℂ] W,
      ‖adj‖ ≤ ‖ι‖ ∧
      (∀ (w : W) (f : H), ⟪adj f, w⟫_ℂ = ⟪f, ι w⟫_ℂ) ∧
      (∀ (w : W) (f : H), ⟪w, adj f⟫_ℂ = ⟪ι w, f⟫_ℂ) := by
  let adj_op := ContinuousLinearMap.adjoint (𝕜 := ℂ) (E := W) (F := H)
  exact ⟨adj_op ι,
    (LinearIsometryEquiv.norm_map adj_op ι).le,
    ContinuousLinearMap.adjoint_inner_left (𝕜 := ℂ) (E := W) (F := H) ι,
    ContinuousLinearMap.adjoint_inner_right (𝕜 := ℂ) (E := W) (F := H) ι⟩

private abbrev GraphPair (n q : ℕ) : Type :=
  WithLp 2 (L2Form n (q + 1 + 1) × L2Form n q)

private lemma norm_graphPair_sq {n q : ℕ} (p : GraphPair n q) :
    ‖p‖ ^ 2 = ‖(WithLp.ofLp p).1‖ ^ 2 + ‖(WithLp.ofLp p).2‖ ^ 2 := by
  rw [norm_sq_eq_re_inner (𝕜 := ℂ) p, WithLp.prod_inner_apply, map_add,
    ← norm_sq_eq_re_inner (𝕜 := ℂ), ← norm_sq_eq_re_inner (𝕜 := ℂ)]

private def graphSubmodule {n : ℕ} (D : Set (Cn n)) (q : ℕ) :
    Submodule ℂ (GraphPair n q) where
  carrier := {p : GraphPair n q | ∃ u : L2Form n (q + 1),
    SupportedIn D u ∧ IsDbar D u (WithLp.ofLp p).1 ∧ IsDbarStar D u (WithLp.ofLp p).2}
  zero_mem' := ⟨0, supportedIn_zero D, isDbar_zero D, isDbarStar_zero D⟩
  add_mem' := fun ⟨u₁, hs₁, hd₁, hds₁⟩ ⟨u₂, hs₂, hd₂, hds₂⟩ =>
    ⟨u₁ + u₂, hs₁.add hs₂, hd₁.add hd₂, hds₁.add hds₂⟩
  smul_mem' := fun c _ ⟨u, hs, hd, hds⟩ =>
    ⟨c • u, hs.smul c, hd.smul c, hds.smul c⟩

private lemma graph_norm_le {n q : ℕ} {D : Set (Cn n)} (hpc : IsPseudoconvex D)
    {A : ℝ} (hA_pos : 0 < A)
    (hcoer : ∀ u : L2Form n (q + 1), InV D u → ‖u‖ ^ 2 ≤ A * Qform D u)
    (u : L2Form n (q + 1)) (p : GraphPair n q)
    (hs : SupportedIn D u) (hd : IsDbar D u (WithLp.ofLp p).1)
    (hds : IsDbarStar D u (WithLp.ofLp p).2) :
    ‖u‖ ≤ Real.sqrt A * ‖p‖ := by
  have hsq : ‖u‖ ^ 2 ≤ (Real.sqrt A * ‖p‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hA_pos.le, norm_graphPair_sq p, ← Qform_eq hpc.isOpen hd hds]
    exact hcoer u ⟨hs, ⟨_, hd⟩, ⟨_, hds⟩⟩
  have hrhs_nn : 0 ≤ Real.sqrt A * ‖p‖ := by positivity
  by_contra hlt
  push Not at hlt
  nlinarith

private lemma graph_u_unique {n q : ℕ} {D : Set (Cn n)} (hpc : IsPseudoconvex D)
    {A : ℝ} (hA_pos : 0 < A)
    (hcoer : ∀ u : L2Form n (q + 1), InV D u → ‖u‖ ^ 2 ≤ A * Qform D u)
    (u₁ u₂ : L2Form n (q + 1)) (p : GraphPair n q)
    (hs₁ : SupportedIn D u₁) (hd₁ : IsDbar D u₁ (WithLp.ofLp p).1)
    (hds₁ : IsDbarStar D u₁ (WithLp.ofLp p).2)
    (hs₂ : SupportedIn D u₂) (hd₂ : IsDbar D u₂ (WithLp.ofLp p).1)
    (hds₂ : IsDbarStar D u₂ (WithLp.ofLp p).2) :
    u₁ = u₂ := by
  have h0 := graph_norm_le hpc hA_pos hcoer (u₁ - u₂) 0 (hs₁.sub hs₂)
    (by simpa using hd₁.sub hd₂) (by simpa using hds₁.sub hds₂)
  simp only [norm_zero, mul_zero, norm_le_zero_iff, sub_eq_zero] at h0
  exact h0

private lemma isClosed_graphSubmodule {n q : ℕ} {D : Set (Cn n)} (hpc : IsPseudoconvex D)
    {A : ℝ} (hA_pos : 0 < A)
    (hcoer : ∀ u : L2Form n (q + 1), InV D u → ‖u‖ ^ 2 ≤ A * Qform D u) :
    IsClosed (graphSubmodule D q : Set (GraphPair n q)) := by
  rw [← isSeqClosed_iff_isClosed]
  intro pseq p hmem hlim
  have hmem' : ∀ m, ∃ u : L2Form n (q + 1),
      SupportedIn D u ∧ IsDbar D u (WithLp.ofLp (pseq m)).1 ∧
      IsDbarStar D u (WithLp.ofLp (pseq m)).2 := hmem
  let useq : ℕ → L2Form n (q + 1) := fun m => Classical.choose (hmem' m)
  have huseq : ∀ m, SupportedIn D (useq m) ∧
      IsDbar D (useq m) (WithLp.ofLp (pseq m)).1 ∧
      IsDbarStar D (useq m) (WithLp.ofLp (pseq m)).2 :=
    fun m => Classical.choose_spec (hmem' m)
  have hp_cauchy : CauchySeq pseq := hlim.cauchySeq
  have hu_cauchy : CauchySeq useq := by
    rw [Metric.cauchySeq_iff] at hp_cauchy ⊢
    intro ε hε
    have hsqrt_pos : 0 < Real.sqrt A := Real.sqrt_pos.mpr hA_pos
    obtain ⟨N₀, hN₀⟩ := hp_cauchy (ε / Real.sqrt A) (div_pos hε hsqrt_pos)
    refine ⟨N₀, fun m hm k hk => ?_⟩
    rw [dist_eq_norm]
    have hle := graph_norm_le hpc hA_pos hcoer (useq m - useq k) (pseq m - pseq k)
      ((huseq m).1.sub (huseq k).1)
      ((huseq m).2.1.sub (huseq k).2.1)
      ((huseq m).2.2.sub (huseq k).2.2)
    have hp_dist : ‖pseq m - pseq k‖ < ε / Real.sqrt A := by
      rw [← dist_eq_norm]
      exact hN₀ m hm k hk
    calc ‖useq m - useq k‖
        ≤ Real.sqrt A * ‖pseq m - pseq k‖ := hle
      _ < Real.sqrt A * (ε / Real.sqrt A) := mul_lt_mul_of_pos_left hp_dist hsqrt_pos
      _ = ε := mul_div_cancel₀ ε hsqrt_pos.ne'
  obtain ⟨u, hu_lim⟩ := cauchySeq_tendsto_of_complete hu_cauchy
  let e_prod := WithLp.prodContinuousLinearEquiv 2 ℂ (L2Form n (q + 1 + 1)) (L2Form n q)
  have hp1_lim : Filter.Tendsto (fun m => (WithLp.ofLp (pseq m)).1) Filter.atTop
      (nhds (WithLp.ofLp p).1) :=
    ((continuous_fst.comp e_prod.continuous).tendsto p).comp hlim
  have hp2_lim : Filter.Tendsto (fun m => (WithLp.ofLp (pseq m)).2) Filter.atTop
      (nhds (WithLp.ofLp p).2) :=
    ((continuous_snd.comp e_prod.continuous).tendsto p).comp hlim
  change ∃ u : L2Form n (q + 1),
    SupportedIn D u ∧ IsDbar D u (WithLp.ofLp p).1 ∧ IsDbarStar D u (WithLp.ofLp p).2
  exact ⟨u,
    (isClosed_supportedIn D (q + 1)).isSeqClosed (fun m => (huseq m).1) hu_lim,
    (isClosed_isDbar D (q + 1)).isSeqClosed (fun m => (huseq m).2.1)
      (hu_lim.prodMk_nhds hp1_lim),
    (isClosed_isDbarStar D q).isSeqClosed (fun m => (huseq m).2.2)
      (hu_lim.prodMk_nhds hp2_lim)⟩

private lemma exists_graph_embedding_and_proj {n q : ℕ} {D : Set (Cn n)}
    (hpc : IsPseudoconvex D) {A : ℝ} (hA_pos : 0 < A)
    (hcoer : ∀ u : L2Form n (q + 1), InV D u → ‖u‖ ^ 2 ≤ A * Qform D u) :
    ∃ (ι_u : graphSubmodule D q →L[ℂ] L2Form n (q + 1))
      (π₂ : graphSubmodule D q →L[ℂ] L2Form n q),
      ‖ι_u‖ ≤ Real.sqrt A ∧
      ‖π₂‖ ≤ 1 ∧
      (∀ w : graphSubmodule D q,
        SupportedIn D (ι_u w) ∧
        IsDbar D (ι_u w) (WithLp.ofLp w.1).1 ∧
        IsDbarStar D (ι_u w) (WithLp.ofLp w.1).2) ∧
      (∀ w : graphSubmodule D q, π₂ w = (WithLp.ofLp w.1).2) ∧
      (∀ (w : graphSubmodule D q) (v : L2Form n (q + 1)),
        SupportedIn D v → IsDbar D v (WithLp.ofLp w.1).1 →
        IsDbarStar D v (WithLp.ofLp w.1).2 → ι_u w = v) := by
  have hw_ex : ∀ w : graphSubmodule D q, ∃ u : L2Form n (q + 1),
      SupportedIn D u ∧ IsDbar D u (WithLp.ofLp w.1).1 ∧ IsDbarStar D u (WithLp.ofLp w.1).2 :=
    fun w => w.2
  let u_of : graphSubmodule D q → L2Form n (q + 1) := fun w => Classical.choose (hw_ex w)
  have hu_of_spec : ∀ w : graphSubmodule D q, SupportedIn D (u_of w) ∧
      IsDbar D (u_of w) (WithLp.ofLp w.1).1 ∧ IsDbarStar D (u_of w) (WithLp.ofLp w.1).2 :=
    fun w => Classical.choose_spec (hw_ex w)
  let ι_lin : graphSubmodule D q →ₗ[ℂ] L2Form n (q + 1) :=
    { toFun := u_of
      map_add' := fun w₁ w₂ =>
        graph_u_unique hpc hA_pos hcoer _ _ (w₁ + w₂).1
          (hu_of_spec (w₁ + w₂)).1 (hu_of_spec (w₁ + w₂)).2.1 (hu_of_spec (w₁ + w₂)).2.2
          ((hu_of_spec w₁).1.add (hu_of_spec w₂).1)
          ((hu_of_spec w₁).2.1.add (hu_of_spec w₂).2.1)
          ((hu_of_spec w₁).2.2.add (hu_of_spec w₂).2.2)
      map_smul' := fun c w => by
        simp only [RingHom.id_apply]
        exact graph_u_unique hpc hA_pos hcoer _ _ (c • w).1
          (hu_of_spec (c • w)).1 (hu_of_spec (c • w)).2.1 (hu_of_spec (c • w)).2.2
          ((hu_of_spec w).1.smul c) ((hu_of_spec w).2.1.smul c) ((hu_of_spec w).2.2.smul c) }
  have hι_bound : ∀ w : graphSubmodule D q, ‖ι_lin w‖ ≤ Real.sqrt A * ‖w‖ :=
    fun w => graph_norm_le hpc hA_pos hcoer (u_of w) w.1
      (hu_of_spec w).1 (hu_of_spec w).2.1 (hu_of_spec w).2.2
  let ι_u : graphSubmodule D q →L[ℂ] L2Form n (q + 1) :=
    ι_lin.mkContinuous (Real.sqrt A) hι_bound
  have hι_norm : ‖ι_u‖ ≤ Real.sqrt A := ι_u.opNorm_le_bound (Real.sqrt_nonneg A) hι_bound
  let π₂_lin : graphSubmodule D q →ₗ[ℂ] L2Form n q :=
    { toFun := fun w => (WithLp.ofLp w.1).2
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hπ₂_bound : ∀ w : graphSubmodule D q, ‖π₂_lin w‖ ≤ 1 * ‖w‖ := by
    intro w
    change ‖(WithLp.ofLp w.1).2‖ ≤ 1 * ‖w‖
    rw [one_mul]
    have hsq : ‖(WithLp.ofLp w.1).2‖ ^ 2 ≤ ‖w‖ ^ 2 := by
      have hn : ‖w‖ ^ 2 = ‖(WithLp.ofLp w.1).1‖ ^ 2 + ‖(WithLp.ofLp w.1).2‖ ^ 2 :=
        norm_graphPair_sq w.1
      linarith [sq_nonneg ‖(WithLp.ofLp w.1).1‖]
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg w]
  let π₂ : graphSubmodule D q →L[ℂ] L2Form n q := π₂_lin.mkContinuous 1 hπ₂_bound
  have hπ₂_norm : ‖π₂‖ ≤ 1 := π₂.opNorm_le_bound zero_le_one hπ₂_bound
  exact ⟨ι_u, π₂, hι_norm, hπ₂_norm, hu_of_spec, fun _ => rfl,
    fun w v hsv hdv hdsv => graph_u_unique hpc hA_pos hcoer _ _ w.1
      (hu_of_spec w).1 (hu_of_spec w).2.1 (hu_of_spec w).2.2 hsv hdv hdsv⟩

private lemma graph_sol_zero_of_orth_dbarClosed {n q : ℕ} {D : Set (Cn n)}
    (hpc : IsPseudoconvex D)
    (ι_u : graphSubmodule D q →L[ℂ] L2Form n (q + 1))
    (π₂ : graphSubmodule D q →L[ℂ] L2Form n q)
    (adj_u : L2Form n (q + 1) →L[ℂ] graphSubmodule D q)
    (hι_spec : ∀ w : graphSubmodule D q,
      SupportedIn D (ι_u w) ∧
      IsDbar D (ι_u w) (WithLp.ofLp w.1).1 ∧
      IsDbarStar D (ι_u w) (WithLp.ofLp w.1).2)
    (hπ₂_apply : ∀ w : graphSubmodule D q, π₂ w = (WithLp.ofLp w.1).2)
    (hι_eq : ∀ (w : graphSubmodule D q) (v : L2Form n (q + 1)),
      SupportedIn D v → IsDbar D v (WithLp.ofLp w.1).1 →
      IsDbarStar D v (WithLp.ofLp w.1).2 → ι_u w = v)
    (hadj_left : ∀ (w : graphSubmodule D q) (f : L2Form n (q + 1)),
      ⟪adj_u f, w⟫_ℂ = ⟪f, ι_u w⟫_ℂ)
    (f : L2Form n (q + 1))
    (horth : ∀ h : L2Form n (q + 1), IsDbarClosed D h → ⟪h, f⟫_ℂ = 0) :
    π₂ (adj_u f) = 0 := by
  let wf : graphSubmodule D q := adj_u f
  rw [hπ₂_apply wf]
  let s : L2Form n q := (WithLp.ofLp wf.1).2
  change s = 0
  have hwf := hι_spec wf
  let C := dbarHilbertComplex D hpc.isOpen
  let b : C.H (q + 1) := ⟨ι_u wf, hwf.1⟩
  let g_sub : C.H q := ⟨s, hwf.2.2.1⟩
  have hbg : (b, g_sub) ∈ (C.T q).adjoint.graph :=
    (mem_dbar_adjoint_iff hpc.isOpen).mpr hwf.2.2
  obtain ⟨hPb_ker, hPb_adj, _, _⟩ := C.proj_ker_mem_adjoint q hbg
  let Pb := ((C.T (q + 1)).ker).starProjection b
  have hPb_closed : IsDbarClosed D Pb.1 := ⟨Pb.2, hPb_ker⟩
  have hPb_star : IsDbarStar D Pb.1 s := (mem_dbar_adjoint_iff hpc.isOpen).mp hPb_adj
  let p_Pb : GraphPair n q := WithLp.toLp 2 ((0 : L2Form n (q + 1 + 1)), s)
  let w_Pb : graphSubmodule D q := ⟨p_Pb, ⟨Pb.1, Pb.2, hPb_ker, hPb_star⟩⟩
  have hι_Pb : ι_u w_Pb = Pb.1 := hι_eq w_Pb Pb.1 Pb.2 hPb_ker hPb_star
  have hadj := hadj_left w_Pb f
  rw [hι_Pb] at hadj
  change ⟪wf, w_Pb⟫_ℂ = ⟪f, Pb.1⟫_ℂ at hadj
  have hprod_inner : ⟪wf, w_Pb⟫_ℂ = ⟪s, s⟫_ℂ := by
    change ⟪wf.1, p_Pb⟫_ℂ = ⟪s, s⟫_ℂ
    rw [WithLp.prod_inner_apply]
    simp [p_Pb, s]
  have hfPb : ⟪f, Pb.1⟫_ℂ = 0 := inner_eq_zero_symm.mp (horth Pb.1 hPb_closed)
  rw [hprod_inner, hfPb] at hadj
  exact inner_self_eq_zero.mp hadj

end

/-- Operator realization of Lemma 8.1 (paper, §1.3 line 180 and §8.1 lines 2155, 2170): for every
`n : ℕ` and `R : ℝ`, there exists `C_R > 0` (depending only on `n` and `R`) such that on every
pseudoconvex open set `D ⊆ B(0, R) ⊂ ℂⁿ` and every `q < n`, the `∂̄`-Neumann operator
`dbarNeumannOp D q` and canonical solution operator `canonicalSolOp D q` satisfy their defining
specifications on `SupportedIn D`, have operator norms at most `C_R`, vanish on `(ker ∂̄_{q+1})ᗮ`
in the case of `canonicalSolOp D q`, and realize the minimum-norm `∂̄`-solution on `ker ∂̄_{q+1}`. -/
theorem lem_8_1_operators (n : ℕ) (R : ℝ) :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ (D : Set (Cn n)), D ⊆ Metric.ball 0 R → IsPseudoconvex D →
        ∀ q : ℕ, q < n →
          (∀ f : L2Form n (q + 1), SupportedIn D f →
            IsDbarNeumannSol D f (dbarNeumannOp D q f) ∧
            IsDbarStar D (dbarNeumannOp D q f) (canonicalSolOp D q f)) ∧
          ‖dbarNeumannOp D q‖ ≤ C_R ∧
          ‖canonicalSolOp D q‖ ≤ C_R ∧
          (∀ f : L2Form n (q + 1),
            (∀ h : L2Form n (q + 1), IsDbarClosed D h → ⟪h, f⟫_ℂ = 0) →
              canonicalSolOp D q f = 0) ∧
          (∀ g : L2Form n (q + 1), IsDbarClosed D g →
            IsDbar D (canonicalSolOp D q g) g ∧
            ∀ a : L2Form n q, SupportedIn D a → IsDbar D a g →
              ‖canonicalSolOp D q g‖ ≤ ‖a‖) := by
  obtain ⟨A, hA_pos, hcoer⟩ := lem_8_1_coercive n R
  let C_R : ℝ := max A (Real.sqrt A)
  have hC_pos : 0 < C_R := lt_of_lt_of_le hA_pos (le_max_left A (Real.sqrt A))
  refine ⟨C_R, hC_pos, fun D hD hpc q hq => ?_⟩
  have hcoer_Dq : ∀ u : L2Form n (q + 1), InV D u → ‖u‖ ^ 2 ≤ A * Qform D u :=
    hcoer D hD hpc q hq
  have hW_closed : IsClosed (graphSubmodule D q : Set (GraphPair n q)) :=
    isClosed_graphSubmodule hpc hA_pos hcoer_Dq
  have : CompleteSpace (graphSubmodule D q) := hW_closed.completeSpace_coe
  obtain ⟨ι_u, π₂, hι_norm, hπ₂_norm, hι_spec, hπ₂_apply, hι_eq⟩ :=
    exists_graph_embedding_and_proj hpc hA_pos hcoer_Dq
  obtain ⟨adj_u, hadj_norm, hadj_left, hadj_right⟩ :=
    exists_submodule_riesz_adjoint (graphSubmodule D q) ι_u
  let N : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1) := ι_u.comp adj_u
  let S : L2Form n (q + 1) →L[ℂ] L2Form n q := π₂.comp adj_u
  have hadj_orth : ∀ f : L2Form n (q + 1),
      (∀ g : L2Form n (q + 1), SupportedIn D g → ⟪g, f⟫_ℂ = 0) → adj_u f = 0 := by
    intro f horth
    have h0 : ⟪adj_u f, adj_u f⟫_ℂ = 0 := by
      rw [hadj_right (adj_u f) f]
      exact horth (ι_u (adj_u f)) (hι_spec (adj_u f)).1
    exact inner_self_eq_zero.mp h0
  have hN_orth : ∀ f : L2Form n (q + 1),
      (∀ g : L2Form n (q + 1), SupportedIn D g → ⟪g, f⟫_ℂ = 0) → N f = 0 := by
    intro f horth
    simp [N, hadj_orth f horth]
  have hS_orth : ∀ f : L2Form n (q + 1),
      (∀ g : L2Form n (q + 1), SupportedIn D g → ⟪g, f⟫_ℂ = 0) → S f = 0 := by
    intro f horth
    simp [S, hadj_orth f horth]
  have hN_sol : ∀ f : L2Form n (q + 1), SupportedIn D f → IsDbarNeumannSol D f (N f) := by
    intro f _hf
    let wf : graphSubmodule D q := adj_u f
    have hwf := hι_spec wf
    refine ⟨⟨hwf.1, ⟨_, hwf.2.1⟩, ⟨_, hwf.2.2⟩⟩,
      fun v du dv dsu dsv hv hdu hdv hdsu hdsv => ?_⟩
    let pv : GraphPair n q := WithLp.toLp 2 (dv, dsv)
    let wv : graphSubmodule D q := ⟨pv, ⟨v, hv.1, hdv, hdsv⟩⟩
    have hι_wv : ι_u wv = v := hι_eq wv v hv.1 hdv hdsv
    have hdu_eq : du = (WithLp.ofLp wf.1).1 := hdu.unique hpc.isOpen hwf.2.1
    have hdsu_eq : dsu = (WithLp.ofLp wf.1).2 := hdsu.unique hpc.isOpen hwf.2.2
    have hadj := hadj_left wv f
    rw [hι_wv] at hadj
    change ⟪wf, wv⟫_ℂ = ⟪f, v⟫_ℂ at hadj
    rw [hdu_eq, hdsu_eq, ← hadj]
    exact WithLp.prod_inner_apply wf.1 pv
  have hN_eq : dbarNeumannOp D q = N := dbarNeumannOp_unique D q N hN_sol hN_orth
  have hS_star : ∀ f : L2Form n (q + 1), SupportedIn D f →
      IsDbarStar D (dbarNeumannOp D q f) (S f) := by
    intro f _hf
    rw [hN_eq]
    change IsDbarStar D (ι_u (adj_u f)) (π₂ (adj_u f))
    rw [hπ₂_apply]
    exact (hι_spec (adj_u f)).2.2
  have hS_eq : canonicalSolOp D q = S := canonicalSolOp_unique hpc.isOpen q S hS_star hS_orth
  have hexN : ∃ N' : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1),
      (∀ f, SupportedIn D f → IsDbarNeumannSol D f (N' f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → N' f = 0) :=
    ⟨N, hN_sol, hN_orth⟩
  have hexS : ∃ S' : L2Form n (q + 1) →L[ℂ] L2Form n q,
      (∀ f, SupportedIn D f → IsDbarStar D (dbarNeumannOp D q f) (S' f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → S' f = 0) :=
    ⟨S, hS_star, hS_orth⟩
  have hN_norm : ‖dbarNeumannOp D q‖ ≤ C_R := by
    rw [hN_eq]
    calc ‖ι_u.comp adj_u‖
        ≤ ‖ι_u‖ * ‖adj_u‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ Real.sqrt A * Real.sqrt A :=
          mul_le_mul hι_norm (hadj_norm.trans hι_norm)
            (ContinuousLinearMap.opNorm_nonneg adj_u) (Real.sqrt_nonneg A)
      _ = A := Real.mul_self_sqrt hA_pos.le
      _ ≤ C_R := le_max_left _ _
  have hS_norm : ‖canonicalSolOp D q‖ ≤ C_R := by
    rw [hS_eq]
    calc ‖π₂.comp adj_u‖
        ≤ ‖π₂‖ * ‖adj_u‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ 1 * Real.sqrt A :=
          mul_le_mul hπ₂_norm (hadj_norm.trans hι_norm)
            (ContinuousLinearMap.opNorm_nonneg adj_u) zero_le_one
      _ = Real.sqrt A := one_mul _
      _ ≤ C_R := le_max_right _ _
  have hS_ker_orth : ∀ f : L2Form n (q + 1),
      (∀ h : L2Form n (q + 1), IsDbarClosed D h → ⟪h, f⟫_ℂ = 0) →
        canonicalSolOp D q f = 0 := by
    intro f horth
    rw [hS_eq]
    exact graph_sol_zero_of_orth_dbarClosed hpc ι_u π₂ adj_u
      hι_spec hπ₂_apply hι_eq hadj_left f horth
  refine ⟨fun f hf => ⟨hN_eq ▸ hN_sol f hf, hS_eq ▸ hS_star f hf⟩,
    hN_norm, hS_norm, hS_ker_orth,
    fun g hg => canonicalSolOp_isDbar_of_isDbarClosed hpc.isOpen hexN hexS hg⟩

/-- [lem:uniform-L2] **Lemma 8.1** (Uniform `L²` estimates). For every dimension `n : ℕ` and
radius `R : ℝ`, there exists a constant `C_R > 0` — chosen before `D`, `q`, `g`, and `u`, so
depending only on `n` and `R` — such that for every pseudoconvex open set `D ⊆ B(0, R) ⊂ ℂⁿ`
(`hpc : IsPseudoconvex D`, which includes `IsOpen D`) and every degree `q + 1` with `q < n`
(`1 ≤ j ≤ n` in paper indexing):
1. For every `g ∈ ker ∂̄_{q+1}` (`IsDbarClosed D g`), there exists `a ∈ dom ∂̄_q` (`SupportedIn D a`)
 with `∂̄a = g` (`IsDbar D a g`) and `‖a‖ ≤ C_R * ‖g‖`.
2. In particular, `Ran ∂̄_q = ker ∂̄_{q+1}` and `Ran ∂̄_q` is closed in `L2Form n (q + 1)`.
3. Moreover (`(8.1)`), `‖u‖² ≤ C_R * Q_D(u)` for all `u ∈ 𝒱_{q+1}(D)` (`InV D u`).

See `lem_8_1_operators` for the induced uniform specification and operator-norm bounds of
`dbarNeumannOp D q` and `canonicalSolOp D q`. -/
theorem lem_8_1 (n : ℕ) (R : ℝ) :
    ∃ C_R : ℝ, 0 < C_R ∧
      ∀ (D : Set (Cn n)), D ⊆ Metric.ball 0 R → IsPseudoconvex D →
        ∀ q : ℕ, q < n →
          (∀ g : L2Form n (q + 1), IsDbarClosed D g →
            ∃ a : L2Form n q, SupportedIn D a ∧ IsDbar D a g ∧ ‖a‖ ≤ C_R * ‖g‖) ∧
          ({g : L2Form n (q + 1) | ∃ a : L2Form n q, SupportedIn D a ∧ IsDbar D a g} =
            {g : L2Form n (q + 1) | IsDbarClosed D g} ∧
            IsClosed {g : L2Form n (q + 1) |
              ∃ a : L2Form n q, SupportedIn D a ∧ IsDbar D a g}) ∧
          (∀ u : L2Form n (q + 1), InV D u → ‖u‖ ^ 2 ≤ C_R * Qform D u) := by
  obtain ⟨C₁, hC₁_pos, hsol⟩ := lem_8_1_sol n R
  obtain ⟨C₂, _, hcoer⟩ := lem_8_1_coercive n R
  refine ⟨max C₁ C₂, lt_of_lt_of_le hC₁_pos (le_max_left C₁ C₂), fun D hD hpc q hq => ?_⟩
  refine ⟨fun g hg => ?_, lem_8_1_closed_range R D hD hpc q hq, fun u hu => ?_⟩
  · obtain ⟨a, ha_supp, hag, ha_norm⟩ := hsol D hD hpc q hq g hg
    exact ⟨a, ha_supp, hag,
      ha_norm.trans (mul_le_mul_of_nonneg_right (le_max_left C₁ C₂) (norm_nonneg g))⟩
  · exact (hcoer D hD hpc q hq u hu).trans
      (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) (Qform_nonneg D u))

end CConvexGromov.Paper
