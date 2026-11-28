import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Paper.S09.Cor_9_2
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 14.1: Integrable attenuation of interior potentials

Paper reference: Section 14, Theorem 14.1 (`[thm:attenuation]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped ContDiff ENNReal

section Helpers

open Filter Set
open scoped Topology

/-! ### 1. Global `C¹` extension `gExt` and `C²` attenuation profile `chiExt` -/

private noncomputable def gExt (L₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if L₀ ≤ t then g t else g L₀ + derivWithin g (Set.Ici L₀) L₀ * (t - L₀)

private noncomputable def g'Ext (L₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  if L₀ ≤ t then derivWithin g (Set.Ici L₀) t else derivWithin g (Set.Ici L₀) L₀

private lemma gExt_of_ge {L₀ : ℝ} {g : ℝ → ℝ} {t : ℝ} (ht : L₀ ≤ t) :
    gExt L₀ g t = g t := by
  simp [gExt, ht]

private lemma gExt_eq_affine_of_le {L₀ : ℝ} {g : ℝ → ℝ} {t : ℝ} (ht : t ≤ L₀) :
    gExt L₀ g t = g L₀ + derivWithin g (Set.Ici L₀) L₀ * (t - L₀) := by
  unfold gExt
  split_ifs with h
  · have h_eq : t = L₀ := le_antisymm ht h
    subst h_eq
    ring
  · rfl

private lemma g'Ext_eq_comp_max (L₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    g'Ext L₀ g t = derivWithin g (Set.Ici L₀) (max L₀ t) := by
  unfold g'Ext
  split_ifs with h
  · rw [max_eq_right h]
  · rw [max_eq_left (le_of_not_ge h)]

private lemma continuous_g'Ext {L₀ : ℝ} {g : ℝ → ℝ} (hg_c1 : ContDiffOn ℝ 1 g (Set.Ici L₀)) :
    Continuous (g'Ext L₀ g) := by
  have h_eq : g'Ext L₀ g = fun t => derivWithin g (Set.Ici L₀) (max L₀ t) :=
    funext (g'Ext_eq_comp_max L₀ g)
  rw [h_eq]
  exact (hg_c1.continuousOn_derivWithin (uniqueDiffOn_Ici L₀) le_rfl).comp_continuous
    (continuous_const.max continuous_id) (fun t => le_max_left L₀ t)

private lemma hasDerivAt_gExt {L₀ : ℝ} {g : ℝ → ℝ} (hg_c1 : ContDiffOn ℝ 1 g (Set.Ici L₀))
    (t : ℝ) : HasDerivAt (gExt L₀ g) (g'Ext L₀ g t) t := by
  let d₀ : ℝ := derivWithin g (Set.Ici L₀) L₀
  let aff : ℝ → ℝ := fun s => g L₀ + d₀ * (s - L₀)
  have h_aff_deriv : ∀ s : ℝ, HasDerivAt aff d₀ s := fun s => by
    simpa [aff] using (((hasDerivAt_id s).sub_const L₀).const_mul d₀).const_add (g L₀)
  rcases lt_trichotomy L₀ t with ht | rfl | ht
  · have hmem : Set.Ici L₀ ∈ 𝓝 t := Ici_mem_nhds ht
    have hev : gExt L₀ g =ᶠ[𝓝 t] g := by
      filter_upwards [hmem] with s hs
      exact gExt_of_ge hs
    have hgd : DifferentiableAt ℝ g t := (hg_c1.contDiffAt hmem).differentiableAt one_ne_zero
    have hd_eq : g'Ext L₀ g t = deriv g t := by
      have h1 : g'Ext L₀ g t = derivWithin g (Set.Ici L₀) t := by simp [g'Ext, ht.le]
      rw [h1, derivWithin_of_mem_nhds hmem]
    rw [hd_eq]
    exact hgd.hasDerivAt.congr_of_eventuallyEq hev
  · have hd_eq : g'Ext L₀ g L₀ = d₀ := by simp [g'Ext, d₀]
    rw [hd_eq]
    have h_right : HasDerivWithinAt (gExt L₀ g) d₀ (Set.Ici L₀) L₀ := by
      have hg_w : HasDerivWithinAt g d₀ (Set.Ici L₀) L₀ :=
        (hg_c1.differentiableOn one_ne_zero L₀ self_mem_Ici).hasDerivWithinAt
      exact hg_w.congr (fun s hs => gExt_of_ge hs) (gExt_of_ge le_rfl)
    have h_left : HasDerivWithinAt (gExt L₀ g) d₀ (Set.Iic L₀) L₀ :=
      (h_aff_deriv L₀).hasDerivWithinAt.congr
        (fun s hs => gExt_eq_affine_of_le hs) (gExt_eq_affine_of_le le_rfl)
    have h_union : Set.Ici L₀ ∪ Set.Iic L₀ = Set.univ := Ici_union_Iic
    exact hasDerivWithinAt_univ.mp (h_union ▸ h_right.union h_left)
  · have hmem : Set.Iio L₀ ∈ 𝓝 t := Iio_mem_nhds ht
    have hev : gExt L₀ g =ᶠ[𝓝 t] aff := by
      filter_upwards [hmem] with s hs
      exact gExt_eq_affine_of_le hs.le
    have hd_eq : g'Ext L₀ g t = d₀ := by simp [g'Ext, not_le.mpr ht, d₀]
    rw [hd_eq]
    exact (h_aff_deriv t).congr_of_eventuallyEq hev

private lemma contDiff_gExt {L₀ : ℝ} {g : ℝ → ℝ} (hg_c1 : ContDiffOn ℝ 1 g (Set.Ici L₀)) :
    ContDiff ℝ 1 (gExt L₀ g) := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_gExt hg_c1 t).differentiableAt, ?_⟩
  have hderiv : deriv (gExt L₀ g) = g'Ext L₀ g := funext fun t => (hasDerivAt_gExt hg_c1 t).deriv
  rw [hderiv]
  exact continuous_g'Ext hg_c1

private noncomputable def chiExt (L₀ : ℝ) (g : ℝ → ℝ) (t : ℝ) : ℝ :=
  (∫ s in L₀..t, gExt L₀ g s) - (∫ s in Set.Ici L₀, g s)

private lemma hasDerivAt_chiExt {L₀ : ℝ} {g : ℝ → ℝ} (hg_c1 : ContDiffOn ℝ 1 g (Set.Ici L₀))
    (t : ℝ) : HasDerivAt (chiExt L₀ g) (gExt L₀ g t) t :=
  (((contDiff_gExt hg_c1).continuous.integral_hasStrictDerivAt L₀ t).hasDerivAt).sub_const _

private lemma deriv_chiExt {L₀ : ℝ} {g : ℝ → ℝ} (hg_c1 : ContDiffOn ℝ 1 g (Set.Ici L₀)) :
    deriv (chiExt L₀ g) = gExt L₀ g :=
  funext fun t => (hasDerivAt_chiExt hg_c1 t).deriv

private lemma contDiff_chiExt {L₀ : ℝ} {g : ℝ → ℝ} (hg_c1 : ContDiffOn ℝ 1 g (Set.Ici L₀)) :
    ContDiff ℝ 2 (chiExt L₀ g) := by
  rw [show (2 : ℕ∞ω) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨fun t => (hasDerivAt_chiExt hg_c1 t).differentiableAt, by simp, ?_⟩
  rw [deriv_chiExt hg_c1]
  exact contDiff_gExt hg_c1

private lemma deriv_chiExt_of_ge {L₀ : ℝ} {g : ℝ → ℝ} (hg_c1 : ContDiffOn ℝ 1 g (Set.Ici L₀))
    {t : ℝ} (ht : L₀ ≤ t) : deriv (chiExt L₀ g) t = g t := by
  rw [deriv_chiExt hg_c1, gExt_of_ge ht]

private lemma deriv_deriv_chiExt_of_ge {L₀ : ℝ} {g : ℝ → ℝ}
    (hg_c1 : ContDiffOn ℝ 1 g (Set.Ici L₀)) {t : ℝ} (ht : L₀ ≤ t) :
    deriv (deriv (chiExt L₀ g)) t = derivWithin g (Set.Ici L₀) t := by
  rw [deriv_chiExt hg_c1, (hasDerivAt_gExt hg_c1 t).deriv]
  simp [g'Ext, ht]

private lemma norm_chiExt_le {L₀ : ℝ} {g : ℝ → ℝ}
    (hg_pos : ∀ t ∈ Set.Ici L₀, 0 < g t)
    (hg_int : IntegrableOn g (Set.Ici L₀) volume)
    {t : ℝ} (ht : L₀ ≤ t) :
    ‖chiExt L₀ g t‖ ≤ ∫ s in Set.Ici L₀, g s := by
  have hint_eq : (∫ s in L₀..t, gExt L₀ g s) = ∫ s in Set.Ioc L₀ t, g s := by
    rw [intervalIntegral.integral_of_le ht]
    exact setIntegral_congr_fun measurableSet_Ioc fun s hs => gExt_of_ge hs.1.le
  have hsub : Set.Ioc L₀ t ⊆ Set.Ici L₀ := fun s hs => hs.1.le
  have h_nonneg : 0 ≤ ∫ s in Set.Ioc L₀ t, g s :=
    setIntegral_nonneg measurableSet_Ioc fun s hs => (hg_pos s (hsub hs)).le
  have h_upper : (∫ s in Set.Ioc L₀ t, g s) ≤ ∫ s in Set.Ici L₀, g s := by
    rw [← integral_indicator measurableSet_Ioc, ← integral_indicator measurableSet_Ici]
    refine integral_mono
      ((integrable_indicator_iff measurableSet_Ioc).mpr (hg_int.mono_set hsub))
      ((integrable_indicator_iff measurableSet_Ici).mpr hg_int) fun s => ?_
    by_cases hs : s ∈ Set.Ioc L₀ t
    · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hsub hs)]
    · rw [Set.indicator_of_notMem hs]
      by_cases hs' : s ∈ Set.Ici L₀
      · rw [Set.indicator_of_mem hs']
        exact (hg_pos s hs').le
      · rw [Set.indicator_of_notMem hs']
  rw [chiExt, hint_eq, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 2. Coordinate-free `dFormReal`, `leviFormVec`, and `C²` chain rule -/

private lemma cn_basis_expand {n : ℕ} (v : Cn n) :
    v = ∑ j : Fin n, ((v.ofLp j).re • EuclideanSpace.single j (1 : ℂ) +
      (v.ofLp j).im • EuclideanSpace.single j Complex.I) := by
  ext k
  simp only [WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, EuclideanSpace.single, PiLp.single_apply]
  rw [Finset.sum_eq_single k (fun j _ hjk => by simp [Ne.symm hjk])
    (fun hk => (hk (Finset.mem_univ k)).elim)]
  simp only [↓reduceIte, Complex.real_smul, mul_one]
  exact (Complex.re_add_im (v.ofLp k)).symm

private lemma cn_I_smul_expand {n : ℕ} (v : Cn n) :
    Complex.I • v = ∑ j : Fin n, (-(v.ofLp j).im • EuclideanSpace.single j (1 : ℂ) +
      (v.ofLp j).re • EuclideanSpace.single j Complex.I) := by
  ext k
  simp only [WithLp.ofLp_sum, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
    Finset.sum_apply, EuclideanSpace.single, PiLp.single_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k (fun j _ hjk => by simp [Ne.symm hjk])
    (fun hk => (hk (Finset.mem_univ k)).elim)]
  simp only [↓reduceIte, Complex.real_smul, Complex.ofReal_neg]
  have hvk : v.ofLp k = ((v.ofLp k).re : ℂ) + ((v.ofLp k).im : ℂ) * Complex.I :=
    (Complex.re_add_im (v.ofLp k)).symm
  conv_lhs => rw [hvk]
  calc Complex.I * (((v.ofLp k).re : ℂ) + ((v.ofLp k).im : ℂ) * Complex.I)
      = ((v.ofLp k).im : ℂ) * (Complex.I * Complex.I) + ((v.ofLp k).re : ℂ) * Complex.I := by ring
    _ = -((v.ofLp k).im : ℂ) * 1 + ((v.ofLp k).re : ℂ) * Complex.I := by
        rw [Complex.I_mul_I]; ring

private lemma sum_dPartial_mul_eq {n : ℕ} (ψ : Cn n → ℂ) (z v : Cn n) :
    (∑ j : Fin n, dPartial j ψ z * v.ofLp j) =
      (1 / 2 : ℂ) * (fderiv ℝ ψ z v - Complex.I * fderiv ℝ ψ z (Complex.I • v)) := by
  let L : Cn n →L[ℝ] ℂ := fderiv ℝ ψ z
  have hLv : L v = ∑ j : Fin n, (((v.ofLp j).re : ℂ) * L (EuclideanSpace.single j 1) +
      ((v.ofLp j).im : ℂ) * L (EuclideanSpace.single j Complex.I)) := by
    conv_lhs => rw [cn_basis_expand v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hLIv : L (Complex.I • v) = ∑ j : Fin n,
      (-((v.ofLp j).im : ℂ) * L (EuclideanSpace.single j 1) +
        ((v.ofLp j).re : ℂ) * L (EuclideanSpace.single j Complex.I)) := by
    conv_lhs => rw [cn_I_smul_expand v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul, Complex.ofReal_neg]
  change (∑ j : Fin n, dPartial j ψ z * v.ofLp j) = (1 / 2 : ℂ) * (L v - Complex.I * L (Complex.I • v))
  rw [hLv, hLIv, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold dPartial
  change (1 / 2 : ℂ) * (L (EuclideanSpace.single j 1) - Complex.I * L (EuclideanSpace.single j Complex.I)) *
      v.ofLp j = _
  have hvj : v.ofLp j = ((v.ofLp j).re : ℂ) + ((v.ofLp j).im : ℂ) * Complex.I :=
    (Complex.re_add_im (v.ofLp j)).symm
  conv_lhs => rw [hvj]
  have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc (1 / 2 : ℂ) *
        (L (EuclideanSpace.single j 1) - Complex.I * L (EuclideanSpace.single j Complex.I)) *
        (((v.ofLp j).re : ℂ) + ((v.ofLp j).im : ℂ) * Complex.I)
      = (1 / 2 : ℂ) * (((v.ofLp j).re : ℂ) * L (EuclideanSpace.single j 1) +
          ((v.ofLp j).im : ℂ) * Complex.I * L (EuclideanSpace.single j 1) -
          ((v.ofLp j).re : ℂ) * Complex.I * L (EuclideanSpace.single j Complex.I) -
          ((v.ofLp j).im : ℂ) * (Complex.I * Complex.I) * L (EuclideanSpace.single j Complex.I)) := by
        ring
    _ = (1 / 2 : ℂ) * ((((v.ofLp j).re : ℂ) * L (EuclideanSpace.single j 1) +
          ((v.ofLp j).im : ℂ) * L (EuclideanSpace.single j Complex.I)) -
        Complex.I * (-((v.ofLp j).im : ℂ) * L (EuclideanSpace.single j 1) +
          ((v.ofLp j).re : ℂ) * L (EuclideanSpace.single j Complex.I))) := by
        rw [hI2]; ring

private lemma dFormReal_eq_fderiv {n : ℕ} (φ : Cn n → ℝ) (z v : Cn n) :
    dFormReal φ z v =
      (1 / 2 : ℂ) * ((fderiv ℝ φ z v : ℂ) - Complex.I * (fderiv ℝ φ z (Complex.I • v) : ℂ)) := by
  unfold dFormReal
  rw [sum_dPartial_mul_eq (fun y => (φ y : ℂ)) z v, fderiv_ofReal_comp φ z]
  rfl

private lemma norm_sq_dFormReal_eq {n : ℕ} (φ : Cn n → ℝ) (z v : Cn n) :
    ‖dFormReal φ z v‖ ^ 2 =
      (1 / 4 : ℝ) * ((fderiv ℝ φ z v) ^ 2 + (fderiv ℝ φ z (Complex.I • v)) ^ 2) := by
  rw [dFormReal_eq_fderiv, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.one_re, Complex.one_im, Complex.div_ofNat]
  ring

private lemma sum_dbarPartial_mul_star_eq {n : ℕ} (φ : Cn n → ℝ) (y v : Cn n) :
    (∑ k : Fin n, dbarPartial k (fun w => (φ w : ℂ)) y * star (v.ofLp k)) =
      (1 / 2 : ℂ) * ((fderiv ℝ φ y v : ℂ) + Complex.I * (fderiv ℝ φ y (Complex.I • v) : ℂ)) := by
  have hstar : star (dFormReal φ y v) =
      ∑ k : Fin n, dbarPartial k (fun w => (φ w : ℂ)) y * star (v.ofLp k) := by
    unfold dFormReal
    rw [star_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [star_mul', star_dPartial_ofReal]
  rw [← hstar, dFormReal_eq_fderiv]
  simp only [Complex.star_def, map_mul, map_sub, map_div₀, map_one, map_ofNat,
    Complex.conj_ofReal, Complex.conj_I]
  ring

private lemma contDiffOn_fderiv_apply_real {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {k : ℕ} {f : Cn n → ℝ} (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f U) (v : Cn n) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => fderiv ℝ f x v) U := by
  have h_within : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => fderivWithin ℝ f U x v) U :=
    (hf.fderivWithin hU.uniqueDiffOn (m := (k : WithTop ℕ∞))
      (by norm_cast)).clm_apply contDiffOn_const
  refine h_within.congr fun x hx => ?_
  rw [fderivWithin_of_isOpen hU hx]

private lemma contDiffOn_fderiv_apply_complex {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {k : ℕ} {f : Cn n → ℂ} (hf : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) f U) (v : Cn n) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => fderiv ℝ f x v) U := by
  have h_within : ContDiffOn ℝ (k : WithTop ℕ∞) (fun x => fderivWithin ℝ f U x v) U :=
    (hf.fderivWithin hU.uniqueDiffOn (m := (k : WithTop ℕ∞))
      (by norm_cast)).clm_apply contDiffOn_const
  refine h_within.congr fun x hx => ?_
  rw [fderivWithin_of_isOpen hU hx]

private lemma leviFormVec_eq_fderiv {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    {φ : Cn n → ℝ} (hφ : ContDiffOn ℝ 2 φ D) {z : Cn n} (hz : z ∈ D) (v : Cn n) :
    leviFormVec φ z v =
      (1 / 4 : ℝ) * (fderiv ℝ (fun y => fderiv ℝ φ y v) z v +
        fderiv ℝ (fun y => fderiv ℝ φ y (Complex.I • v)) z (Complex.I • v)) := by
  let φc : Cn n → ℂ := fun w => (φ w : ℂ)
  have hφc : ContDiffOn ℝ 2 φc D := hφ.continuousLinearMap_comp Complex.ofRealCLM
  let G : Cn n → ℂ := fun y => ∑ k : Fin n, dbarPartial k φc y * star (v.ofLp k)
  have hdbar_diff : ∀ k : Fin n, DifferentiableAt ℝ (fun y => dbarPartial k φc y * star (v.ofLp k)) z := by
    intro k
    have hdbar_c1 : ContDiffOn ℝ 1 (dbarPartial k φc) D := by
      unfold dbarPartial
      exact contDiffOn_const.mul ((contDiffOn_fderiv_apply_complex hD (k := 1) hφc _).add
        (contDiffOn_const.mul (contDiffOn_fderiv_apply_complex hD (k := 1) hφc _)))
    exact ((hdbar_c1.contDiffAt (hD.mem_nhds hz)).differentiableAt one_ne_zero).mul_const _
  have hdG : ∀ j : Fin n, dPartial j G z = ∑ k : Fin n, ddbarTest φ j k z * star (v.ofLp k) := by
    intro j
    have hsum_fderiv : fderiv ℝ G z =
        ∑ k : Fin n, fderiv ℝ (fun y => dbarPartial k φc y * star (v.ofLp k)) z :=
      (HasFDerivAt.fun_sum fun k _ => (hdbar_diff k).hasFDerivAt).fderiv
    have hterm_fderiv : ∀ k : Fin n,
        fderiv ℝ (fun y => dbarPartial k φc y * star (v.ofLp k)) z =
          star (v.ofLp k) • fderiv ℝ (dbarPartial k φc) z := by
      intro k
      have hd : DifferentiableAt ℝ (dbarPartial k φc) z := by
        have hdbar_c1 : ContDiffOn ℝ 1 (dbarPartial k φc) D := by
          unfold dbarPartial
          exact contDiffOn_const.mul ((contDiffOn_fderiv_apply_complex hD (k := 1) hφc _).add
            (contDiffOn_const.mul (contDiffOn_fderiv_apply_complex hD (k := 1) hφc _)))
        exact (hdbar_c1.contDiffAt (hD.mem_nhds hz)).differentiableAt one_ne_zero
      have hmul : (fun y => dbarPartial k φc y * star (v.ofLp k)) =
          fun y => star (v.ofLp k) * dbarPartial k φc y := by ext y; ring
      rw [hmul]
      exact (hd.hasFDerivAt.const_mul (star (v.ofLp k))).fderiv
    unfold dPartial ddbarTest
    change (1 / 2 : ℂ) * (fderiv ℝ G z (EuclideanSpace.single j 1) -
        Complex.I * fderiv ℝ G z (EuclideanSpace.single j Complex.I)) =
      ∑ k : Fin n, (1 / 2 : ℂ) * (fderiv ℝ (dbarPartial k φc) z (EuclideanSpace.single j 1) -
        Complex.I * fderiv ℝ (dbarPartial k φc) z (EuclideanSpace.single j Complex.I)) * star (v.ofLp k)
    rw [hsum_fderiv, sum_apply, sum_apply, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [hterm_fderiv k]
    simp only [smul_apply, smul_eq_mul]
    ring
  have hlevi_G : leviFormVec φ z v = (∑ j : Fin n, dPartial j G z * v.ofLp j).re := by
    unfold leviFormVec
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hdG j, Finset.sum_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ring
  have hG_eq : G = fun y =>
      (1 / 2 : ℂ) * ((fderiv ℝ φ y v : ℂ) + Complex.I * (fderiv ℝ φ y (Complex.I • v) : ℂ)) :=
    funext fun y => sum_dbarPartial_mul_star_eq φ y v
  have hdf_v : DifferentiableAt ℝ (fun y => fderiv ℝ φ y v) z :=
    ((contDiffOn_fderiv_apply_real hD (k := 1) hφ v).contDiffAt
      (hD.mem_nhds hz)).differentiableAt one_ne_zero
  have hdf_Iv : DifferentiableAt ℝ (fun y => fderiv ℝ φ y (Complex.I • v)) z :=
    ((contDiffOn_fderiv_apply_real hD (k := 1) hφ (Complex.I • v)).contDiffAt
      (hD.mem_nhds hz)).differentiableAt one_ne_zero
  have hfG : ∀ w : Cn n, fderiv ℝ G z w =
      (1 / 2 : ℂ) * ((fderiv ℝ (fun y => fderiv ℝ φ y v) z w : ℂ) +
        Complex.I * (fderiv ℝ (fun y => fderiv ℝ φ y (Complex.I • v)) z w : ℂ)) := by
    intro w
    rw [hG_eq]
    have h1 : HasFDerivAt (fun y => (fderiv ℝ φ y v : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun y => fderiv ℝ φ y v) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hdf_v.hasFDerivAt
    have h2 : HasFDerivAt (fun y => (fderiv ℝ φ y (Complex.I • v) : ℂ))
        (Complex.ofRealCLM.comp (fderiv ℝ (fun y => fderiv ℝ φ y (Complex.I • v)) z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z hdf_Iv.hasFDerivAt
    have hcomb := (h1.add (h2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)
    exact congrArg (fun L : Cn n →L[ℝ] ℂ => L w) hcomb.fderiv
  rw [hlevi_G, sum_dPartial_mul_eq G z v, hfG v, hfG (Complex.I • v)]
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im, Complex.div_ofNat]
  ring

private lemma leviFormVec_comp_add {n : ℕ} {D : Set (Cn n)} {χ : ℝ → ℝ}
    (hχ : ContDiff ℝ 2 χ) (hD : IsOpen D) (B : ℝ) {Ψ : Cn n → ℝ}
    (hΨ : ContDiffOn ℝ 2 Ψ D) {z : Cn n} (hz : z ∈ D) (v : Cn n) :
    leviFormVec (fun y => χ (B + Ψ y)) z v =
      deriv χ (B + Ψ z) * leviFormVec Ψ z v +
        deriv (deriv χ) (B + Ψ z) * ‖dFormReal Ψ z v‖ ^ 2 := by
  have hcomp_c2 : ContDiffOn ℝ 2 (fun y => χ (B + Ψ y)) D :=
    hχ.comp_contDiffOn (contDiffOn_const.add hΨ)
  have hχ_diff : Differentiable ℝ χ := hχ.differentiable (by norm_num)
  have hχ'_diff : Differentiable ℝ (deriv χ) := hχ.differentiable_deriv_two
  have h_first : ∀ y ∈ D, ∀ u : Cn n,
      fderiv ℝ (fun w => χ (B + Ψ w)) y u = deriv χ (B + Ψ y) * fderiv ℝ Ψ y u := by
    intro y hy u
    have hΨ_diff : DifferentiableAt ℝ Ψ y :=
      (hΨ.contDiffAt (hD.mem_nhds hy)).differentiableAt (by norm_num)
    have hF : HasFDerivAt (fun w => χ (B + Ψ w)) (deriv χ (B + Ψ y) • fderiv ℝ Ψ y) y :=
      HasDerivAt.comp_hasFDerivAt (h₂ := χ) y
        (hχ_diff (B + Ψ y)).hasDerivAt (hΨ_diff.hasFDerivAt.const_add B)
    simpa [smul_apply, smul_eq_mul] using
      congrArg (fun L : Cn n →L[ℝ] ℝ => L u) hF.fderiv
  have h_second : ∀ u : Cn n,
      fderiv ℝ (fun y => fderiv ℝ (fun w => χ (B + Ψ w)) y u) z u =
        deriv (deriv χ) (B + Ψ z) * (fderiv ℝ Ψ z u) ^ 2 +
          deriv χ (B + Ψ z) * fderiv ℝ (fun y => fderiv ℝ Ψ y u) z u := by
    intro u
    have hev : (fun y => fderiv ℝ (fun w => χ (B + Ψ w)) y u) =ᶠ[𝓝 z]
        fun y => deriv χ (B + Ψ y) * fderiv ℝ Ψ y u := by
      filter_upwards [hD.mem_nhds hz] with y hy
      exact h_first y hy u
    have hΨ_diff_z : DifferentiableAt ℝ Ψ z :=
      (hΨ.contDiffAt (hD.mem_nhds hz)).differentiableAt (by norm_num)
    have hd1 : HasFDerivAt (fun y => deriv χ (B + Ψ y))
        (deriv (deriv χ) (B + Ψ z) • fderiv ℝ Ψ z) z :=
      HasDerivAt.comp_hasFDerivAt (h₂ := deriv χ) z
        (hχ'_diff (B + Ψ z)).hasDerivAt (hΨ_diff_z.hasFDerivAt.const_add B)
    have hd2 : HasFDerivAt (fun y => fderiv ℝ Ψ y u)
        (fderiv ℝ (fun y => fderiv ℝ Ψ y u) z) z :=
      (((contDiffOn_fderiv_apply_real hD (k := 1) hΨ u).contDiffAt
        (hD.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    have hmul : HasFDerivAt (fun y => deriv χ (B + Ψ y) * fderiv ℝ Ψ y u) _ z := hd1.mul hd2
    rw [hev.fderiv_eq, hmul.fderiv]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  rw [leviFormVec_eq_fderiv hD hcomp_c2 hz v, leviFormVec_eq_fderiv hD hΨ hz v,
    norm_sq_dFormReal_eq Ψ z v, h_second v, h_second (Complex.I • v)]
  ring

/-! ### 3. `C²` Levi-nonnegative functions are continuous PSH -/

private lemma submean_of_polar_laplacian_nonneg
    (c₀ : ℝ) (F P B G_r G_θ : ℝ → ℝ → ℝ)
    (hF0 : ∀ θ : ℝ, F 0 θ = c₀)
    (hF1_int : IntervalIntegrable (F 1) volume 0 (2 * Real.pi))
    (hB_per : ∀ s ∈ Set.Ioc (0 : ℝ) 1, B s (2 * Real.pi) = B s 0)
    (hP_cont : ContinuousOn P.uncurry (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hGr_cont : ContinuousOn G_r.uncurry (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ))
    (hGθ_cont_θ : ∀ r ∈ Set.Icc (0 : ℝ) 1, Continuous (G_θ r))
    (hF_deriv_r : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → ∀ θ : ℝ,
      HasDerivAt (fun s => F s θ) (P r θ) r)
    (hA_deriv_r : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → ∀ θ : ℝ,
      HasDerivAt (fun s => s * P s θ) (G_r r θ) r)
    (hB_deriv_θ : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → ∀ θ : ℝ,
      HasDerivAt (B r) (G_θ r θ) θ)
    (hlap_nonneg : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → ∀ θ : ℝ,
      0 ≤ r * G_r r θ + G_θ r θ) :
    c₀ ≤ (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi), F 1 θ := by
  have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  have hGr_int_θ : ∀ r ∈ Set.Icc (0 : ℝ) 1,
      IntervalIntegrable (G_r r) volume 0 (2 * Real.pi) := by
    intro r hr
    have hsub : Continuous (fun θ : ℝ => (r, θ)) := continuous_const.prodMk continuous_id
    exact (hGr_cont.comp_continuous hsub (fun _ => ⟨hr, trivial⟩)).intervalIntegrable _ _
  have h_step1 : ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), G_r s θ := by
    intro s hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hs
    have hB_int_zero : ∫ θ in (0 : ℝ)..(2 * Real.pi), G_θ s θ = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hB_deriv_θ hs_Icc θ)
        ((hGθ_cont_θ s hs_Icc).intervalIntegrable _ _), hB_per s hs, sub_self]
    have h_nonneg_sum : 0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), (s * G_r s θ + G_θ s θ) :=
      intervalIntegral.integral_nonneg hpi_pos.le fun θ _ => hlap_nonneg hs_Icc θ
    rw [intervalIntegral.integral_add ((hGr_int_θ s hs_Icc).const_mul s)
      ((hGθ_cont_θ s hs_Icc).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, hB_int_zero, add_zero] at h_nonneg_sum
    have hs_pos : 0 < s := hs.1
    nlinarith
  have h_step2 : ∀ ρ ∈ Set.Ioc (0 : ℝ) 1,
      0 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), P ρ θ := by
    intro ρ hρ
    have hρ_Icc : ρ ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hρ
    have h_iter_nonneg : 0 ≤ ∫ s in (0 : ℝ)..ρ, (∫ θ in (0 : ℝ)..(2 * Real.pi), G_r s θ) := by
      rw [intervalIntegral.integral_of_le hρ_Icc.1]
      exact setIntegral_nonneg measurableSet_Ioc fun s hs =>
        h_step1 s ⟨hs.1, hs.2.trans hρ_Icc.2⟩
    have hGr_prod : IntegrableOn G_r.uncurry
        (Set.uIoc 0 ρ ×ˢ Set.uIoc 0 (2 * Real.pi)) volume := by
      have hcomp_rect : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        isCompact_Icc.prod isCompact_Icc
      refine ((hGr_cont.mono (Set.prod_mono subset_rfl (subset_univ _))).integrableOn_compact
        hcomp_rect).mono_set ?_
      refine Set.prod_mono ?_ ?_
      · rw [Set.uIoc_of_le hρ_Icc.1]
        exact fun s hs => ⟨hs.1.le, hs.2.trans hρ_Icc.2⟩
      · rw [Set.uIoc_of_le hpi_pos.le]
        exact Set.Ioc_subset_Icc_self
    rw [intervalIntegral_intervalIntegral_swap hGr_prod] at h_iter_nonneg
    have h_inner_eq : ∀ θ : ℝ, (∫ s in (0 : ℝ)..ρ, G_r s θ) = ρ * P ρ θ := by
      intro θ
      have hGr_s_cont : ContinuousOn (fun s => G_r s θ) (Set.Icc 0 ρ) := by
        have hsub : Continuous (fun s : ℝ => (s, θ)) := continuous_id.prodMk continuous_const
        exact hGr_cont.comp hsub.continuousOn fun s hs => ⟨⟨hs.1, hs.2.trans hρ_Icc.2⟩, trivial⟩
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => hA_deriv_r
          (by rw [Set.uIcc_of_le hρ_Icc.1] at hs; exact ⟨hs.1, hs.2.trans hρ_Icc.2⟩) θ)
        (hGr_s_cont.intervalIntegrable_of_Icc hρ_Icc.1)]
      ring
    simp_rw [h_inner_eq] at h_iter_nonneg
    rw [intervalIntegral.integral_const_mul] at h_iter_nonneg
    have hρ_pos : 0 < ρ := hρ.1
    nlinarith
  have h_step3 : 0 ≤ ∫ ρ in (0 : ℝ)..1, (∫ θ in (0 : ℝ)..(2 * Real.pi), P ρ θ) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact setIntegral_nonneg measurableSet_Ioc h_step2
  have hP_prod : IntegrableOn P.uncurry
      (Set.uIoc 0 1 ×ˢ Set.uIoc 0 (2 * Real.pi)) volume := by
    have hcomp_rect : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isCompact_Icc.prod isCompact_Icc
    refine ((hP_cont.mono (Set.prod_mono subset_rfl (subset_univ _))).integrableOn_compact
      hcomp_rect).mono_set ?_
    refine Set.prod_mono ?_ ?_
    · rw [Set.uIoc_of_le zero_le_one]
      exact Set.Ioc_subset_Icc_self
    · rw [Set.uIoc_of_le hpi_pos.le]
      exact Set.Ioc_subset_Icc_self
  rw [intervalIntegral_intervalIntegral_swap hP_prod] at h_step3
  have h_inner_F : ∀ θ : ℝ, (∫ ρ in (0 : ℝ)..1, P ρ θ) = F 1 θ - c₀ := by
    intro θ
    have hP_ρ_cont : ContinuousOn (fun ρ => P ρ θ) (Set.Icc 0 1) := by
      have hsub : Continuous (fun ρ : ℝ => (ρ, θ)) := continuous_id.prodMk continuous_const
      exact hP_cont.comp hsub.continuousOn fun ρ hρ => ⟨hρ, trivial⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ρ hρ => hF_deriv_r (by rwa [Set.uIcc_of_le zero_le_one] at hρ) θ)
      (hP_ρ_cont.intervalIntegrable_of_Icc zero_le_one), hF0 θ]
  simp_rw [h_inner_F] at h_step3
  rw [intervalIntegral.integral_sub hF1_int intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul] at h_step3
  have hmul := mul_le_mul_of_nonneg_left h_step3 (inv_nonneg.mpr hpi_pos.le)
  rw [mul_zero, mul_sub, inv_mul_cancel_left₀ hpi_pos.ne'] at hmul
  linarith

private lemma isContinuousPSH_of_leviFormVec_nonneg {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    {φ : Cn n → ℝ} (hφ : ContDiffOn ℝ 2 φ D)
    (hlevi : ∀ z ∈ D, ∀ v : Cn n, 0 ≤ leviFormVec φ z v) :
    IsContinuousPSH D φ := by
  have clm_lin : ∀ (L : Cn n →L[ℝ] ℝ) (c₁ c₂ : ℝ) (u₁ u₂ : Cn n),
      L (c₁ • u₁ + c₂ • u₂) = c₁ * L u₁ + c₂ * L u₂ := fun L c₁ c₂ u₁ u₂ => by
    rw [L.map_add, L.map_smul, L.map_smul, smul_eq_mul, smul_eq_mul]
  have clm_smul_lin : ∀ (L : Cn n →L[ℝ] ℝ) (r c₁ c₂ : ℝ) (u₁ u₂ : Cn n),
      L (r • (c₁ • u₁ + c₂ • u₂)) = r * (c₁ * L u₁ + c₂ * L u₂) := fun L r c₁ c₂ u₁ u₂ => by
    rw [L.map_smul, smul_eq_mul, clm_lin]
  refine ⟨hφ.continuousOn, fun a b hdisc => ?_⟩
  let b₁ : Cn n := b
  let b₂ : Cn n := Complex.I • b
  let v : ℝ → Cn n := fun θ => Real.cos θ • b₁ + Real.sin θ • b₂
  let w : ℝ → Cn n := fun θ => -Real.sin θ • b₁ + Real.cos θ • b₂
  let γ : ℝ → ℝ → Cn n := fun r θ => a + r • v θ
  have hv_exp : ∀ θ : ℝ, v θ = Complex.exp ((θ : ℂ) * Complex.I) • b := by
    intro θ
    rw [Complex.exp_ofReal_mul_I]
    ext k
    simp only [v, b₁, b₂, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
      Complex.real_smul, smul_eq_mul]
    ring
  have hγ_mem : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → ∀ θ : ℝ, γ r θ ∈ D := by
    intro r hr θ
    have h_eq : γ r θ = a + ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) • b := by
      ext k
      simp only [γ, hv_exp θ, WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul, mul_assoc]
    rw [h_eq]
    refine hdisc _ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1, Complex.norm_exp_ofReal_mul_I, mul_one]
    exact hr.2
  have hγ_cont : Continuous (fun p : ℝ × ℝ => γ p.1 p.2) := by
    dsimp only [γ, v]
    fun_prop
  let D₁ : Cn n → ℝ := fun y => fderiv ℝ φ y b₁
  let D₂ : Cn n → ℝ := fun y => fderiv ℝ φ y b₂
  let H₁₁ : Cn n → ℝ := fun y => fderiv ℝ D₁ y b₁
  let H₁₂ : Cn n → ℝ := fun y => fderiv ℝ D₁ y b₂
  let H₂₁ : Cn n → ℝ := fun y => fderiv ℝ D₂ y b₁
  let H₂₂ : Cn n → ℝ := fun y => fderiv ℝ D₂ y b₂
  have hD₁_c1 : ContDiffOn ℝ 1 D₁ D := contDiffOn_fderiv_apply_real hD (k := 1) hφ b₁
  have hD₂_c1 : ContDiffOn ℝ 1 D₂ D := contDiffOn_fderiv_apply_real hD (k := 1) hφ b₂
  have hH₁₁_cont : ContinuousOn H₁₁ D :=
    (contDiffOn_fderiv_apply_real hD (k := 0) (by simpa using hD₁_c1) b₁).continuousOn
  have hH₁₂_cont : ContinuousOn H₁₂ D :=
    (contDiffOn_fderiv_apply_real hD (k := 0) (by simpa using hD₁_c1) b₂).continuousOn
  have hH₂₁_cont : ContinuousOn H₂₁ D :=
    (contDiffOn_fderiv_apply_real hD (k := 0) (by simpa using hD₂_c1) b₁).continuousOn
  have hH₂₂_cont : ContinuousOn H₂₂ D :=
    (contDiffOn_fderiv_apply_real hD (k := 0) (by simpa using hD₂_c1) b₂).continuousOn
  let F : ℝ → ℝ → ℝ := fun r θ => φ (γ r θ)
  let P : ℝ → ℝ → ℝ := fun r θ => Real.cos θ * D₁ (γ r θ) + Real.sin θ * D₂ (γ r θ)
  let B : ℝ → ℝ → ℝ := fun r θ => r * (-Real.sin θ * D₁ (γ r θ) + Real.cos θ * D₂ (γ r θ))
  let G_r : ℝ → ℝ → ℝ := fun r θ =>
    P r θ + r * ((Real.cos θ) ^ 2 * H₁₁ (γ r θ) +
      Real.cos θ * Real.sin θ * (H₁₂ (γ r θ) + H₂₁ (γ r θ)) +
      (Real.sin θ) ^ 2 * H₂₂ (γ r θ))
  let G_θ : ℝ → ℝ → ℝ := fun r θ =>
    -(r * P r θ) + r ^ 2 * ((Real.sin θ) ^ 2 * H₁₁ (γ r θ) -
      Real.sin θ * Real.cos θ * (H₁₂ (γ r θ) + H₂₁ (γ r θ)) +
      (Real.cos θ) ^ 2 * H₂₂ (γ r θ))
  let S2 : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.univ
  have hγ_maps : MapsTo (fun p : ℝ × ℝ => γ p.1 p.2) S2 D := fun p hp => hγ_mem hp.1 p.2
  have hD₁_S2 : ContinuousOn (fun p : ℝ × ℝ => D₁ (γ p.1 p.2)) S2 :=
    hD₁_c1.continuousOn.comp hγ_cont.continuousOn hγ_maps
  have hD₂_S2 : ContinuousOn (fun p : ℝ × ℝ => D₂ (γ p.1 p.2)) S2 :=
    hD₂_c1.continuousOn.comp hγ_cont.continuousOn hγ_maps
  have hH₁₁_S2 : ContinuousOn (fun p : ℝ × ℝ => H₁₁ (γ p.1 p.2)) S2 :=
    hH₁₁_cont.comp hγ_cont.continuousOn hγ_maps
  have hH₁₂_S2 : ContinuousOn (fun p : ℝ × ℝ => H₁₂ (γ p.1 p.2)) S2 :=
    hH₁₂_cont.comp hγ_cont.continuousOn hγ_maps
  have hH₂₁_S2 : ContinuousOn (fun p : ℝ × ℝ => H₂₁ (γ p.1 p.2)) S2 :=
    hH₂₁_cont.comp hγ_cont.continuousOn hγ_maps
  have hH₂₂_S2 : ContinuousOn (fun p : ℝ × ℝ => H₂₂ (γ p.1 p.2)) S2 :=
    hH₂₂_cont.comp hγ_cont.continuousOn hγ_maps
  have hcos_S2 : ContinuousOn (fun p : ℝ × ℝ => Real.cos p.2) S2 :=
    (Real.continuous_cos.comp continuous_snd).continuousOn
  have hsin_S2 : ContinuousOn (fun p : ℝ × ℝ => Real.sin p.2) S2 :=
    (Real.continuous_sin.comp continuous_snd).continuousOn
  have hP_cont : ContinuousOn P.uncurry S2 :=
    (hcos_S2.mul hD₁_S2).add (hsin_S2.mul hD₂_S2)
  have hGr_cont : ContinuousOn G_r.uncurry S2 :=
    hP_cont.add <| continuousOn_fst.mul <|
      (((hcos_S2.pow 2).mul hH₁₁_S2).add
        ((hcos_S2.mul hsin_S2).mul (hH₁₂_S2.add hH₂₁_S2))).add
        ((hsin_S2.pow 2).mul hH₂₂_S2)
  have hGθ_cont_θ : ∀ r ∈ Set.Icc (0 : ℝ) 1, Continuous (G_θ r) := by
    intro r hr
    have hsub : Continuous (fun θ : ℝ => (r, θ)) := continuous_const.prodMk continuous_id
    have hmem : ∀ θ : ℝ, (r, θ) ∈ S2 := fun _ => ⟨hr, trivial⟩
    have hA_c : Continuous (fun θ : ℝ => r * P r θ) :=
      continuous_const.mul (hP_cont.comp_continuous hsub hmem)
    have hH_c : Continuous (fun θ : ℝ =>
        (Real.sin θ) ^ 2 * H₁₁ (γ r θ) -
          Real.sin θ * Real.cos θ * (H₁₂ (γ r θ) + H₂₁ (γ r θ)) +
          (Real.cos θ) ^ 2 * H₂₂ (γ r θ)) := by
      have hc1 := hH₁₁_S2.comp_continuous hsub hmem
      have hc2 := hH₁₂_S2.comp_continuous hsub hmem
      have hc3 := hH₂₁_S2.comp_continuous hsub hmem
      have hc4 := hH₂₂_S2.comp_continuous hsub hmem
      exact (((Real.continuous_sin.pow 2).mul hc1).sub
        ((Real.continuous_sin.mul Real.continuous_cos).mul (hc2.add hc3))).add
        ((Real.continuous_cos.pow 2).mul hc4)
    exact hA_c.neg.add (continuous_const.mul hH_c)
  have hγ_deriv_r : ∀ r θ : ℝ, HasDerivAt (fun s => γ s θ) (v θ) r := fun r θ => by
    simpa [γ] using ((hasDerivAt_id r).smul_const (v θ)).const_add a
  have hγ_deriv_θ : ∀ r θ : ℝ, HasDerivAt (fun t => γ r t) (r • w θ) θ := by
    intro r θ
    have hv_d : HasDerivAt v (w θ) θ :=
      ((Real.hasDerivAt_cos θ).smul_const b₁).add ((Real.hasDerivAt_sin θ).smul_const b₂)
    exact (hv_d.const_smul r).const_add a
  have hF_deriv_r : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → ∀ θ : ℝ,
      HasDerivAt (fun s => F s θ) (P r θ) r := by
    intro r hr θ
    have hφ_d : DifferentiableAt ℝ φ (γ r θ) :=
      (hφ.contDiffAt (hD.mem_nhds (hγ_mem hr θ))).differentiableAt (by norm_num)
    have hcomp : HasDerivAt (fun s => F s θ) (fderiv ℝ φ (γ r θ) (v θ)) r :=
      hφ_d.hasFDerivAt.comp_hasDerivAt r (hγ_deriv_r r θ)
    have hval : fderiv ℝ φ (γ r θ) (v θ) = P r θ := by
      dsimp only [v]
      rw [clm_lin (fderiv ℝ φ (γ r θ))]
    rwa [hval] at hcomp
  have hA_deriv_r : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → ∀ θ : ℝ,
      HasDerivAt (fun s => s * P s θ) (G_r r θ) r := by
    intro r hr θ
    have hD₁_d : DifferentiableAt ℝ D₁ (γ r θ) :=
      (hD₁_c1.contDiffAt (hD.mem_nhds (hγ_mem hr θ))).differentiableAt one_ne_zero
    have hD₂_d : DifferentiableAt ℝ D₂ (γ r θ) :=
      (hD₂_c1.contDiffAt (hD.mem_nhds (hγ_mem hr θ))).differentiableAt one_ne_zero
    have hd1 : HasDerivAt (fun s => D₁ (γ s θ)) (fderiv ℝ D₁ (γ r θ) (v θ)) r :=
      (hD₁_d.hasFDerivAt.comp_hasDerivAt r (hγ_deriv_r r θ) :
        HasDerivAt (D₁ ∘ fun s => γ s θ) _ r)
    have hd2 : HasDerivAt (fun s => D₂ (γ s θ)) (fderiv ℝ D₂ (γ r θ) (v θ)) r :=
      (hD₂_d.hasFDerivAt.comp_hasDerivAt r (hγ_deriv_r r θ) :
        HasDerivAt (D₂ ∘ fun s => γ s θ) _ r)
    have hP_d : HasDerivAt (fun s => P s θ)
        (Real.cos θ * fderiv ℝ D₁ (γ r θ) (v θ) + Real.sin θ * fderiv ℝ D₂ (γ r θ) (v θ)) r :=
      (hd1.const_mul (Real.cos θ)).add (hd2.const_mul (Real.sin θ))
    have hA_d : HasDerivAt (fun s => s * P s θ)
        (1 * P r θ + r * (Real.cos θ * fderiv ℝ D₁ (γ r θ) (v θ) +
          Real.sin θ * fderiv ℝ D₂ (γ r θ) (v θ))) r :=
      (hasDerivAt_id r).mul hP_d
    refine hA_d.congr_deriv ?_
    dsimp only [v]
    rw [clm_lin (fderiv ℝ D₁ (γ r θ)), clm_lin (fderiv ℝ D₂ (γ r θ))]
    dsimp only [G_r, H₁₁, H₁₂, H₂₁, H₂₂]
    ring
  have hB_deriv_θ : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → ∀ θ : ℝ,
      HasDerivAt (B r) (G_θ r θ) θ := by
    intro r hr θ
    have hD₁_d : DifferentiableAt ℝ D₁ (γ r θ) :=
      (hD₁_c1.contDiffAt (hD.mem_nhds (hγ_mem hr θ))).differentiableAt one_ne_zero
    have hD₂_d : DifferentiableAt ℝ D₂ (γ r θ) :=
      (hD₂_c1.contDiffAt (hD.mem_nhds (hγ_mem hr θ))).differentiableAt one_ne_zero
    have hD₁_t : HasDerivAt (fun t => D₁ (γ r t)) (fderiv ℝ D₁ (γ r θ) (r • w θ)) θ :=
      hD₁_d.hasFDerivAt.comp_hasDerivAt θ (hγ_deriv_θ r θ)
    have hD₂_t : HasDerivAt (fun t => D₂ (γ r t)) (fderiv ℝ D₂ (γ r θ) (r • w θ)) θ :=
      hD₂_d.hasFDerivAt.comp_hasDerivAt θ (hγ_deriv_θ r θ)
    have hnsin_t : HasDerivAt (fun t => -Real.sin t) (-Real.cos θ) θ :=
      (Real.hasDerivAt_sin θ).neg
    have hd1 : HasDerivAt (fun t => -Real.sin t * D₁ (γ r t))
        (-Real.cos θ * D₁ (γ r θ) + (-Real.sin θ) * fderiv ℝ D₁ (γ r θ) (r • w θ)) θ :=
      hnsin_t.mul hD₁_t
    have hd2 : HasDerivAt (fun t => Real.cos t * D₂ (γ r t))
        (-Real.sin θ * D₂ (γ r θ) + Real.cos θ * fderiv ℝ D₂ (γ r θ) (r • w θ)) θ :=
      (Real.hasDerivAt_cos θ).mul hD₂_t
    have hB_d : HasDerivAt (B r)
        (r * ((-Real.cos θ * D₁ (γ r θ) + (-Real.sin θ) * fderiv ℝ D₁ (γ r θ) (r • w θ)) +
          (-Real.sin θ * D₂ (γ r θ) + Real.cos θ * fderiv ℝ D₂ (γ r θ) (r • w θ)))) θ :=
      (hd1.add hd2).const_mul r
    refine hB_d.congr_deriv ?_
    dsimp only [w]
    rw [clm_smul_lin (fderiv ℝ D₁ (γ r θ)), clm_smul_lin (fderiv ℝ D₂ (γ r θ))]
    dsimp only [G_θ, P, H₁₁, H₁₂, H₂₁, H₂₂]
    ring
  have h_lap : ∀ {r : ℝ}, r ∈ Set.Icc (0 : ℝ) 1 → ∀ θ : ℝ,
      r * G_r r θ + G_θ r θ = 4 * r ^ 2 * leviFormVec φ (γ r θ) b := by
    intro r hr θ
    rw [leviFormVec_eq_fderiv hD hφ (hγ_mem hr θ) b]
    dsimp only [G_r, G_θ, P, H₁₁, H₁₂, H₂₁, H₂₂, b₁, b₂]
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc r * ((Real.cos θ * D₁ (γ r θ) + Real.sin θ * D₂ (γ r θ)) +
            r * (Real.cos θ ^ 2 * fderiv ℝ D₁ (γ r θ) b +
              Real.cos θ * Real.sin θ * (fderiv ℝ D₁ (γ r θ) (Complex.I • b) +
                fderiv ℝ D₂ (γ r θ) b) +
              Real.sin θ ^ 2 * fderiv ℝ D₂ (γ r θ) (Complex.I • b))) +
          (-(r * (Real.cos θ * D₁ (γ r θ) + Real.sin θ * D₂ (γ r θ))) +
            r ^ 2 * (Real.sin θ ^ 2 * fderiv ℝ D₁ (γ r θ) b -
              Real.sin θ * Real.cos θ * (fderiv ℝ D₁ (γ r θ) (Complex.I • b) +
                fderiv ℝ D₂ (γ r θ) b) +
              Real.cos θ ^ 2 * fderiv ℝ D₂ (γ r θ) (Complex.I • b)))
        = r ^ 2 * ((Real.cos θ ^ 2 + Real.sin θ ^ 2) * fderiv ℝ D₁ (γ r θ) b +
            (Real.cos θ ^ 2 + Real.sin θ ^ 2) * fderiv ℝ D₂ (γ r θ) (Complex.I • b)) := by
          ring
      _ = 4 * r ^ 2 * ((1 / 4 : ℝ) * (fderiv ℝ D₁ (γ r θ) b +
            fderiv ℝ D₂ (γ r θ) (Complex.I • b))) := by
          rw [hsc]; ring
  have hF0 : ∀ θ : ℝ, F 0 θ = φ a := fun θ => by
    simp only [F, γ, zero_smul, add_zero]
  have hF1_eq : F 1 = fun θ : ℝ => φ (a + Complex.exp ((θ : ℂ) * Complex.I) • b) := by
    ext θ
    simp only [F, γ, one_smul, hv_exp]
  have hF1_int : IntervalIntegrable (F 1) volume 0 (2 * Real.pi) := by
    rw [hF1_eq]
    exact intervalIntegrable_comp_circleDiscMap hφ.continuousOn hdisc
  have hB_per : ∀ s ∈ Set.Ioc (0 : ℝ) 1, B s (2 * Real.pi) = B s 0 := by
    intro s _
    have hγ_per : γ s (2 * Real.pi) = γ s 0 := by
      dsimp only [γ, v]
      rw [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
    dsimp only [B]
    rw [hγ_per, Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero]
  have hres := submean_of_polar_laplacian_nonneg (φ a) F P B G_r G_θ
    hF0 hF1_int hB_per hP_cont hGr_cont hGθ_cont_θ
    (fun hr θ => hF_deriv_r hr θ)
    (fun hr θ => hA_deriv_r hr θ)
    (fun hr θ => hB_deriv_θ hr θ)
    (fun hr θ => by
      rw [h_lap hr θ]
      exact mul_nonneg (by positivity) (hlevi (γ _ θ) (hγ_mem hr θ) b))
  rwa [hF1_eq] at hres

/-! ### 4. Pointwise `(q+1)`-form Hessian lower bound from `HessGeOn` for `C²` weights -/

private lemma pointwise_hess_of_hessGeOn {n q : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {φ a : Cn n → ℝ} (hφ : ContDiffOn ℝ 2 φ U) (ha : ContinuousOn a U)
    (hhess : HessGeOn (q := q) U φ a) :
    ∀ x ∈ U, ∀ η : MultiIdx n (q + 1) → ℂ,
      a x * (∑ I, ‖η I‖ ^ 2) ≤
        (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
          ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re := by
  intro x₀ hx₀ η
  let H : Cn n → ℝ := fun x =>
    (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
      ddbarTest φ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re
  let F : Cn n → ℝ := fun x => H x - a x * (∑ I, ‖η I‖ ^ 2)
  change a x₀ * (∑ I, ‖η I‖ ^ 2) ≤ H x₀
  by_contra hlt
  push Not at hlt
  let ε : ℝ := (a x₀ * (∑ I, ‖η I‖ ^ 2) - H x₀) / 2
  have hε_pos : 0 < ε := by dsimp [ε]; linarith
  have hFx₀ : F x₀ < -ε := by dsimp [F, ε]; linarith
  have hφc_c2 : ContDiffOn ℝ 2 (fun y => (φ y : ℂ)) U :=
    hφ.continuousLinearMap_comp Complex.ofRealCLM
  have hdd_cont : ∀ j k : Fin n, ContinuousOn (ddbarTest φ j k) U := by
    intro j k
    have hdbar_φ : ContDiffOn ℝ 1 (dbarPartial k (fun y => (φ y : ℂ))) U := by
      unfold dbarPartial
      exact contDiffOn_const.mul ((contDiffOn_fderiv_apply_complex hU (k := 1) hφc_c2 _).add
        (contDiffOn_const.mul (contDiffOn_fderiv_apply_complex hU (k := 1) hφc_c2 _)))
    unfold ddbarTest dPartial
    exact (contDiffOn_const.mul ((contDiffOn_fderiv_apply_complex hU (k := 0)
      (by simpa using hdbar_φ) _).sub (contDiffOn_const.mul
        (contDiffOn_fderiv_apply_complex hU (k := 0) (by simpa using hdbar_φ) _)))).continuousOn
  have hH_cont : ContinuousOn H U :=
    Complex.continuous_re.comp_continuousOn (continuousOn_finsetSum _ fun K _ =>
      continuousOn_finsetSum _ fun j _ => continuousOn_finsetSum _ fun k _ =>
        ((hdd_cont j k).mul continuousOn_const).mul continuousOn_const)
  have hF_cont : ContinuousOn F U := hH_cont.sub (ha.mul continuousOn_const)
  have hmem_nhds : {x : Cn n | x ∈ U ∧ F x < -ε} ∈ 𝓝 x₀ :=
    Filter.inter_mem (hU.mem_nhds hx₀)
      ((hF_cont.continuousAt (hU.mem_nhds hx₀)).preimage_mem_nhds (Iio_mem_nhds hFx₀))
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hmem_nhds
  let b : ContDiffBump x₀ := ⟨r / 2, r, by positivity, by linarith⟩
  let χ : Cn n → ℝ := b
  have hχ_smooth : ContDiff ℝ (∞ : WithTop ℕ∞) χ := b.contDiff (n := (⊤ : ℕ∞))
  have hχ_supp : HasCompactSupport χ := b.hasCompactSupport
  have hχ_tsupp : tsupport χ ⊆ U := by
    rw [b.tsupport_eq]
    exact fun x hx => (hr_sub hx).1
  have hχ_nonneg : ∀ x, 0 ≤ χ x := b.nonneg'
  have h_pair := hhess η χ hχ_smooth hχ_supp hχ_tsupp hχ_nonneg
  rw [hessPairing_eq_of_contDiffOn hU hφ hχ_smooth hχ_supp hχ_tsupp η] at h_pair
  have hint_prod : ∀ {G : Cn n → ℝ}, ContinuousOn G U → Integrable (fun x => χ x * G x) volume := by
    intro G hG
    have hcont : Continuous (fun x => χ x * G x) := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : x ∈ U
      · exact hχ_smooth.continuous.continuousAt.mul (hG.continuousAt (hU.mem_nhds hx))
      · have hx_not : x ∉ tsupport χ := fun hm => hx (hχ_tsupp hm)
        have h0 : (fun y => χ y * G y) =ᶠ[𝓝 x] 0 :=
          (notMem_tsupport_iff_eventuallyEq.mp hx_not).mono fun y hy => by simp [hy]
        exact continuousAt_const.congr h0.symm
    exact hcont.integrable_of_hasCompactSupport hχ_supp.mul_right
  have hint_H : Integrable (fun x => χ x * H x) volume := hint_prod hH_cont
  have hint_a : Integrable (fun x => χ x * (a x * (∑ I, ‖η I‖ ^ 2))) volume :=
    hint_prod (ha.mul continuousOn_const)
  have hint_a' : Integrable (fun x => a x * χ x * (∑ I, ‖η I‖ ^ 2)) volume :=
    hint_a.congr (Eventually.of_forall fun x => by ring)
  have h_int_nonneg : 0 ≤ ∫ x, χ x * F x := by
    have h_eq : (fun x => χ x * F x) =
        fun x => χ x * H x - a x * χ x * (∑ I, ‖η I‖ ^ 2) := by
      ext x; dsimp [F]; ring
    rw [h_eq, integral_sub hint_H hint_a']
    linarith
  let K : Set (Cn n) := Metric.closedBall x₀ (r / 2)
  let g_ind : Cn n → ℝ := K.indicator (fun _ => -ε)
  have hg_int : Integrable g_ind volume :=
    (integrable_indicator_iff measurableSet_closedBall).mpr
      (continuousOn_const.integrableOn_compact (isCompact_closedBall x₀ (r / 2)))
  have h_ptwise : ∀ x : Cn n, χ x * F x ≤ g_ind x := by
    intro x
    by_cases hxK : x ∈ K
    · have hχ1 : χ x = 1 := b.one_of_mem_closedBall hxK
      have hx_r : x ∈ Metric.closedBall x₀ r :=
        Metric.closedBall_subset_closedBall (by linarith) hxK
      have hFx : F x < -ε := (hr_sub hx_r).2
      simp only [g_ind, Set.indicator_of_mem hxK, hχ1, one_mul]
      exact hFx.le
    · simp only [g_ind, Set.indicator_of_notMem hxK]
      by_cases hx_r : x ∈ Metric.closedBall x₀ r
      · have hFx : F x < 0 := (hr_sub hx_r).2.trans (by linarith)
        exact mul_nonpos_of_nonneg_of_nonpos (hχ_nonneg x) hFx.le
      · have hx_not : x ∉ tsupport χ := by rwa [b.tsupport_eq]
        simp [image_eq_zero_of_notMem_tsupport hx_not]
  have h_le : (∫ x, χ x * F x) ≤ ∫ x, g_ind x :=
    integral_mono (hint_prod hF_cont) hg_int h_ptwise
  have hvol_pos : 0 < volume.real K := by
    rw [measureReal_def]
    have hball_pos : 0 < volume (Metric.ball x₀ (r / 2)) :=
      Metric.measure_ball_pos volume x₀ (by positivity)
    have hK_pos : 0 < volume K := hball_pos.trans_le (measure_mono Metric.ball_subset_closedBall)
    exact ENNReal.toReal_pos hK_pos.ne' (isCompact_closedBall x₀ (r / 2)).measure_lt_top.ne
  have hg_val : ∫ x, g_ind x = volume.real K * (-ε) := by
    rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul]
  have hg_neg : ∫ x, g_ind x < 0 := by
    rw [hg_val]
    nlinarith
  linarith

end Helpers

/-- [thm:attenuation] **Theorem 14.1 (Bounded weight construction)** (Paper §14, proof of Theorem 14.1,
`(14.3)`). Under the hypotheses of Theorem 14.1, the attenuated transform
`λ(z) = -∫_{B + Ψ(z)}^∞ g(t) dt` defines a `C²` bounded plurisubharmonic weight `lam` on `D`
satisfying `(1 / 2) g(B + Ψ z) ℒ^Ψ(z; v) ≤ ℒ^λ(z; v)` on `D`, `H^{[q+1]}_λ ≥ 0` on `D`, and
`H^{[q+1]}_λ ≥ (c / 2) ρ(δ_D)⁻² g(C h(δ_D)) Id` on `{x ∈ D : δ_D(x) < t₀}`.

Exposed separately because downstream results (`cor_14_2` and `cor_16_6`) invoke the bounded weight
`λ` constructed in the proof of Theorem 14.1 directly. -/
theorem thm_14_1_weight {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D)
    (Ψ : Cn n → ℝ) (hΨ_c2 : ContDiffOn ℝ 2 Ψ D) (hΨ_psh : IsContinuousPSH D Ψ)
    (A : ℝ) (hA : 0 < A)
    (hsbg : ∀ z ∈ D, ∀ v : Cn n, ‖dFormReal Ψ z v‖ ^ 2 ≤ A * leviFormVec Ψ z v)
    (q : ℕ) (hq : q < n)
    (B L₀ c C t₀ : ℝ) (hc : 0 < c) (ht₀ : 0 < t₀)
    (hL_lower : ∀ z ∈ D, L₀ ≤ B + Ψ z)
    (h ρ : ℝ → ℝ) (hh_cont : ContinuousOn h (Set.Ioo 0 t₀))
    (hh_ge : ∀ t ∈ Set.Ioo 0 t₀, 1 ≤ h t)
    (hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀))
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (hΨ_hess : HessGeOn (q := q) {x | x ∈ D ∧ bdist D x < t₀} Ψ
      (fun x => c * (ρ (bdist D x)) ^ (-2 : ℝ)))
    (hL_upper : ∀ x ∈ {x | x ∈ D ∧ bdist D x < t₀}, B + Ψ x ≤ C * h (bdist D x))
    (g : ℝ → ℝ) (hg_c1 : ContDiffOn ℝ 1 g (Set.Ici L₀))
    (hg_pos : ∀ t ∈ Set.Ici L₀, 0 < g t)
    (hg_anti : AntitoneOn g (Set.Ici L₀))
    (hg_int : MeasureTheory.IntegrableOn g (Set.Ici L₀) MeasureTheory.volume)
    (hg_deriv : ∀ t ∈ Set.Ici L₀, -derivWithin g (Set.Ici L₀) t ≤ g t / (2 * A)) :
    ∃ lam : Cn n → ℝ,
      ContDiffOn ℝ 2 lam D ∧
      IsContinuousPSH D lam ∧
      MeasureTheory.MemLp lam ⊤ (MeasureTheory.volume.restrict D) ∧
      (∀ z ∈ D, ∀ v : Cn n, (1 / 2 : ℝ) * g (B + Ψ z) * leviFormVec Ψ z v ≤ leviFormVec lam z v) ∧
      HessGeOn (q := q) D lam (fun _ => 0) ∧
      HessGeOn (q := q) {x | x ∈ D ∧ bdist D x < t₀} lam
        (fun x => (c / 2) * (ρ (bdist D x)) ^ (-2 : ℝ) * g (C * h (bdist D x))) := by
  have _ := hΨ_psh
  have _ := ht₀
  have _ := hh_ge
  have hD_open : IsOpen D := hpc.isOpen
  have hn : 1 ≤ n := by omega
  let lam : Cn n → ℝ := fun z => chiExt L₀ g (B + Ψ z)
  have hlam_c2 : ContDiffOn ℝ 2 lam D :=
    (contDiff_chiExt hg_c1).comp_contDiffOn (contDiffOn_const.add hΨ_c2)
  have hΨ_levi_nonneg : ∀ z ∈ D, ∀ v : Cn n, 0 ≤ leviFormVec Ψ z v := by
    intro z hz v
    have h1 := hsbg z hz v
    have h2 : 0 ≤ ‖dFormReal Ψ z v‖ ^ 2 := sq_nonneg _
    nlinarith
  have hlam_levi : ∀ z ∈ D, ∀ v : Cn n,
      (1 / 2 : ℝ) * g (B + Ψ z) * leviFormVec Ψ z v ≤ leviFormVec lam z v := by
    intro z hz v
    have ht : L₀ ≤ B + Ψ z := hL_lower z hz
    have h_chain := leviFormVec_comp_add (contDiff_chiExt hg_c1) hD_open B hΨ_c2 hz v
    change leviFormVec lam z v = _ at h_chain
    rw [h_chain, deriv_chiExt_of_ge hg_c1 ht, deriv_deriv_chiExt_of_ge hg_c1 ht]
    have hg_pos_z : 0 < g (B + Ψ z) := hg_pos _ ht
    have hlevi_nn : 0 ≤ leviFormVec Ψ z v := hΨ_levi_nonneg z hz v
    have hd_bound := hg_deriv (B + Ψ z) ht
    have hsbg_z := hsbg z hz v
    have hd_term : -(1 / 2 : ℝ) * g (B + Ψ z) * leviFormVec Ψ z v ≤
        derivWithin g (Set.Ici L₀) (B + Ψ z) * ‖dFormReal Ψ z v‖ ^ 2 := by
      have h_cancel : -(g (B + Ψ z) / (2 * A)) * (A * leviFormVec Ψ z v) =
          -(1 / 2 : ℝ) * g (B + Ψ z) * leviFormVec Ψ z v := by
        field_simp [hA.ne']
      rw [← h_cancel]
      rcases le_or_gt 0 (derivWithin g (Set.Ici L₀) (B + Ψ z)) with hd_nn | hd_neg
      · have h_lhs_le : -(g (B + Ψ z) / (2 * A)) * (A * leviFormVec Ψ z v) ≤ 0 := by
          have hpos1 : 0 ≤ g (B + Ψ z) / (2 * A) := by positivity
          have hpos2 : 0 ≤ A * leviFormVec Ψ z v := mul_nonneg hA.le hlevi_nn
          nlinarith
        exact h_lhs_le.trans (mul_nonneg hd_nn (sq_nonneg _))
      · have h1 : derivWithin g (Set.Ici L₀) (B + Ψ z) * (A * leviFormVec Ψ z v) ≤
            derivWithin g (Set.Ici L₀) (B + Ψ z) * ‖dFormReal Ψ z v‖ ^ 2 :=
          mul_le_mul_of_nonpos_left hsbg_z hd_neg.le
        have h2 : -(g (B + Ψ z) / (2 * A)) * (A * leviFormVec Ψ z v) ≤
            derivWithin g (Set.Ici L₀) (B + Ψ z) * (A * leviFormVec Ψ z v) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hA.le hlevi_nn)
        exact h2.trans h1
    linarith
  have hlam_levi_nonneg : ∀ z ∈ D, ∀ v : Cn n, 0 ≤ leviFormVec lam z v := by
    intro z hz v
    exact (mul_nonneg (mul_nonneg (by positivity) (hg_pos _ (hL_lower z hz)).le)
      (hΨ_levi_nonneg z hz v)).trans (hlam_levi z hz v)
  have hlam_psh : IsContinuousPSH D lam :=
    isContinuousPSH_of_leviFormVec_nonneg hD_open hlam_c2 hlam_levi_nonneg
  have hlam_bdd : MemLp lam ⊤ (volume.restrict D) := by
    refine memLp_top_of_bound (hlam_c2.continuousOn.aestronglyMeasurable hD_open.measurableSet)
      (∫ s in Set.Ici L₀, g s) ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with z hz
    exact norm_chiExt_le hg_pos hg_int (hL_lower z hz)
  have hlam_hess_D : HessGeOn (q := q) D lam (fun _ => 0) := by
    have h0 := hessGeOn_of_leviFormVec_ge (q := q) hD_open hlam_c2 (a := fun _ : Cn n => (0 : ℝ))
      continuousOn_const (fun z hz v => by simpa using hlam_levi_nonneg z hz v)
    simpa only [mul_zero] using h0
  let U₀ : Set (Cn n) := {x | x ∈ D ∧ bdist D x < t₀}
  have hU₀_open : IsOpen U₀ :=
    hD_open.inter (isOpen_lt (continuous_bdist D) continuous_const)
  have hbdist_Ioo : ∀ x ∈ U₀, bdist D x ∈ Set.Ioo 0 t₀ := fun x hx =>
    ⟨bdist_pos_of_isBounded hn hD_open hb hx.1, hx.2⟩
  have hCh_Ici : ∀ x ∈ U₀, C * h (bdist D x) ∈ Set.Ici L₀ := fun x hx =>
    (hL_lower x hx.1).trans (hL_upper x hx)
  have hρ_U₀_cont : ContinuousOn (fun x : Cn n => (ρ (bdist D x)) ^ (-2 : ℝ)) U₀ :=
    (hρ_cont.comp (continuous_bdist D).continuousOn hbdist_Ioo).rpow_const fun x hx =>
      Or.inl (hρ_pos _ (hbdist_Ioo x hx)).ne'
  have hg_U₀_cont : ContinuousOn (fun x : Cn n => g (C * h (bdist D x))) U₀ :=
    hg_c1.continuousOn.comp
      (continuousOn_const.mul (hh_cont.comp (continuous_bdist D).continuousOn hbdist_Ioo))
      hCh_Ici
  have haΨ_cont : ContinuousOn (fun x : Cn n => c * (ρ (bdist D x)) ^ (-2 : ℝ)) U₀ :=
    continuousOn_const.mul hρ_U₀_cont
  have hw₀_cont : ContinuousOn
      (fun x : Cn n => (c / 2) * (ρ (bdist D x)) ^ (-2 : ℝ) * g (C * h (bdist D x))) U₀ :=
    (continuousOn_const.mul hρ_U₀_cont).mul hg_U₀_cont
  have hΨ_ptwise := pointwise_hess_of_hessGeOn hU₀_open (hΨ_c2.mono fun _ hx => hx.1)
    haΨ_cont hΨ_hess
  have hlam_hess_U₀ : HessGeOn (q := q) U₀ lam
      (fun x => (c / 2) * (ρ (bdist D x)) ^ (-2 : ℝ) * g (C * h (bdist D x))) := by
    refine hessGeOn_of_contDiffOn hU₀_open (hlam_c2.mono fun _ hx => hx.1) hw₀_cont fun x hx η => ?_
    have hsum_lam : (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
        ddbarTest lam j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re =
        ∑ K : MultiIdx n q, leviFormVec lam x (WithLp.toLp 2 (fun j => formCoeffExt η j K)) := by
      simp only [Complex.re_sum, leviFormVec]
    have hsum_Ψ : (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
        ddbarTest Ψ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re =
        ∑ K : MultiIdx n q, leviFormVec Ψ x (WithLp.toLp 2 (fun j => formCoeffExt η j K)) := by
      simp only [Complex.re_sum, leviFormVec]
    have hg_mono : g (C * h (bdist D x)) ≤ g (B + Ψ x) :=
      hg_anti (hL_lower x hx.1) (hCh_Ici x hx) (hL_upper x hx)
    have hρ_nn : 0 ≤ (ρ (bdist D x)) ^ (-2 : ℝ) :=
      Real.rpow_nonneg (hρ_pos _ (hbdist_Ioo x hx)).le _
    have hη_nn : 0 ≤ ∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    rw [hsum_lam]
    calc (c / 2) * (ρ (bdist D x)) ^ (-2 : ℝ) * g (C * h (bdist D x)) * ∑ I, ‖η I‖ ^ 2
        = (1 / 2 : ℝ) * g (C * h (bdist D x)) *
            (c * (ρ (bdist D x)) ^ (-2 : ℝ) * ∑ I, ‖η I‖ ^ 2) := by ring
      _ ≤ (1 / 2 : ℝ) * g (B + Ψ x) *
            (c * (ρ (bdist D x)) ^ (-2 : ℝ) * ∑ I, ‖η I‖ ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (mul_nonneg hc.le hρ_nn) hη_nn)
          linarith
      _ ≤ (1 / 2 : ℝ) * g (B + Ψ x) *
            ∑ K : MultiIdx n q, leviFormVec Ψ x (WithLp.toLp 2 (fun j => formCoeffExt η j K)) := by
          refine mul_le_mul_of_nonneg_left ?_
            (mul_nonneg (by positivity) (hg_pos _ (hL_lower x hx.1)).le)
          rw [← hsum_Ψ]
          exact hΨ_ptwise x hx η
      _ = ∑ K : MultiIdx n q,
            (1 / 2 : ℝ) * g (B + Ψ x) *
              leviFormVec Ψ x (WithLp.toLp 2 (fun j => formCoeffExt η j K)) := by
          rw [Finset.mul_sum]
      _ ≤ ∑ K : MultiIdx n q, leviFormVec lam x (WithLp.toLp 2 (fun j => formCoeffExt η j K)) :=
          Finset.sum_le_sum fun K _ => hlam_levi x hx.1 _
  exact ⟨lam, hlam_c2, hlam_psh, hlam_bdd, hlam_levi, hlam_hess_D, hlam_hess_U₀⟩

/-- [thm:attenuation] **Theorem 14.1** (Integrable attenuation). Let `D ⋐ ℂⁿ` be pseudoconvex and
`Ψ ∈ C²(D)` be plurisubharmonic and satisfy `|∂Ψ(z)(v)|² ≤ A ℒ^Ψ(z; v)` on `D` for some `A > 0`.
Fix `q < n` (paper degree `q + 1`), constants `B, L₀ ∈ ℝ` with `L := B + Ψ ≥ L₀` on `D`, and
continuous functions `h ≥ 1` and `ρ > 0` on `(0, t₀)`. Suppose that on `{z ∈ D : δ_D(z) < t₀}`,
`H^{[q+1]}_Ψ ≥ c ρ(δ_D)⁻² Id` (`c > 0`) and `B + Ψ ≤ C h(δ_D)`. Let `g ∈ C¹([L₀, ∞))` be positive,
nonincreasing, integrable on `[L₀, ∞)`, and satisfy `-g'(t) ≤ g(t) / (2A)` on `[L₀, ∞)` (via the
one-sided derivative `derivWithin g (Set.Ici L₀) t`). Then for every `0 < t₁ < t₀` and every degree
`q'` with `q ≤ q' < n`, there exists `C' > 0` such that for every `u ∈ 𝒱_{q'+1}(D)`, the weighted
collar integrand `ρ(δ_D)⁻² g(C h(δ_D)) |u|²` is integrable on `{z ∈ D : δ_D(z) < t₁}` and its
integral is bounded by `C' Q_D(u)`. -/
theorem thm_14_1 {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D)
    (Ψ : Cn n → ℝ) (hΨ_c2 : ContDiffOn ℝ 2 Ψ D) (hΨ_psh : IsContinuousPSH D Ψ)
    (A : ℝ) (hA : 0 < A)
    (hsbg : ∀ z ∈ D, ∀ v : Cn n, ‖dFormReal Ψ z v‖ ^ 2 ≤ A * leviFormVec Ψ z v)
    (q : ℕ) (hq : q < n)
    (B L₀ c C t₀ : ℝ) (hc : 0 < c) (ht₀ : 0 < t₀)
    (hL_lower : ∀ z ∈ D, L₀ ≤ B + Ψ z)
    (h ρ : ℝ → ℝ) (hh_cont : ContinuousOn h (Set.Ioo 0 t₀))
    (hh_ge : ∀ t ∈ Set.Ioo 0 t₀, 1 ≤ h t)
    (hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀))
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (hΨ_hess : HessGeOn (q := q) {x | x ∈ D ∧ bdist D x < t₀} Ψ
      (fun x => c * (ρ (bdist D x)) ^ (-2 : ℝ)))
    (hL_upper : ∀ x ∈ {x | x ∈ D ∧ bdist D x < t₀}, B + Ψ x ≤ C * h (bdist D x))
    (g : ℝ → ℝ) (hg_c1 : ContDiffOn ℝ 1 g (Set.Ici L₀))
    (hg_pos : ∀ t ∈ Set.Ici L₀, 0 < g t)
    (hg_anti : AntitoneOn g (Set.Ici L₀))
    (hg_int : MeasureTheory.IntegrableOn g (Set.Ici L₀) MeasureTheory.volume)
    (hg_deriv : ∀ t ∈ Set.Ici L₀, -derivWithin g (Set.Ici L₀) t ≤ g t / (2 * A)) :
    ∀ (t₁ : ℝ), 0 < t₁ ∧ t₁ < t₀ → ∀ (q' : ℕ), q ≤ q' → q' < n →
      ∃ C' : ℝ, 0 < C' ∧ ∀ u : L2Form n (q' + 1), InV D u →
        MeasureTheory.IntegrableOn
          (fun x => (ρ (bdist D x)) ^ (-2 : ℝ) * g (C * h (bdist D x)) *
            (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2))
          {x | x ∈ D ∧ bdist D x < t₁} MeasureTheory.volume ∧
        (∫ x in {x | x ∈ D ∧ bdist D x < t₁},
          (ρ (bdist D x)) ^ (-2 : ℝ) * g (C * h (bdist D x)) *
            (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)) ≤
          C' * Qform D u := by
  obtain ⟨lam, _, _, hlam_bdd, _, hlam_hess_D, hlam_hess_U₀⟩ :=
    thm_14_1_weight D hb hpc Ψ hΨ_c2 hΨ_psh A hA hsbg q hq B L₀ c C t₀ hc ht₀
      hL_lower h ρ hh_cont hh_ge hρ_cont hρ_pos hΨ_hess hL_upper g hg_c1 hg_pos hg_anti
      hg_int hg_deriv
  obtain ⟨C₉, hC₉_pos, hcor₉⟩ := cor_9_2
  intro t₁ ⟨ht₁_pos, ht₁_lt⟩ q' hqq' hq'n
  have hD_open : IsOpen D := hpc.isOpen
  have hn : 1 ≤ n := by omega
  let U₀ : Set (Cn n) := {x | x ∈ D ∧ bdist D x < t₀}
  let U₁ : Set (Cn n) := {x | x ∈ D ∧ bdist D x < t₁}
  have hU₁_open : IsOpen U₁ :=
    hD_open.inter (isOpen_lt (continuous_bdist D) continuous_const)
  have hU₁_sub : U₁ ⊆ U₀ := fun x hx => ⟨hx.1, hx.2.trans ht₁_lt⟩
  have hbdist_Ioo : ∀ x ∈ U₀, bdist D x ∈ Set.Ioo 0 t₀ := fun x hx =>
    ⟨bdist_pos_of_isBounded hn hD_open hb hx.1, hx.2⟩
  have hCh_Ici : ∀ x ∈ U₀, C * h (bdist D x) ∈ Set.Ici L₀ := fun x hx =>
    (hL_lower x hx.1).trans (hL_upper x hx)
  let α : Cn n → ℝ := fun x => (ρ (bdist D x)) ^ (-2 : ℝ) * g (C * h (bdist D x))
  let w₀ : Cn n → ℝ := fun x => (c / 2) * (ρ (bdist D x)) ^ (-2 : ℝ) * g (C * h (bdist D x))
  have hρ_U₀_cont : ContinuousOn (fun x : Cn n => (ρ (bdist D x)) ^ (-2 : ℝ)) U₀ :=
    (hρ_cont.comp (continuous_bdist D).continuousOn hbdist_Ioo).rpow_const fun x hx =>
      Or.inl (hρ_pos _ (hbdist_Ioo x hx)).ne'
  have hg_U₀_cont : ContinuousOn (fun x : Cn n => g (C * h (bdist D x))) U₀ :=
    hg_c1.continuousOn.comp
      (continuousOn_const.mul (hh_cont.comp (continuous_bdist D).continuousOn hbdist_Ioo))
      hCh_Ici
  have hα_cont : ContinuousOn α U₀ := hρ_U₀_cont.mul hg_U₀_cont
  have hw₀_cont : ContinuousOn w₀ U₀ :=
    (continuousOn_const.mul hρ_U₀_cont).mul hg_U₀_cont
  have hα_nonneg : ∀ x ∈ U₀, 0 ≤ α x := fun x hx =>
    mul_nonneg (Real.rpow_nonneg (hρ_pos _ (hbdist_Ioo x hx)).le _)
      (hg_pos _ (hCh_Ici x hx)).le
  have hw₀_nonneg : ∀ x ∈ U₀, 0 ≤ w₀ x := fun x hx => by
    have h_eq : w₀ x = (c / 2) * α x := by dsimp [w₀, α]; ring
    rw [h_eq]
    exact mul_nonneg (by positivity) (hα_nonneg x hx)
  let C' : ℝ := (2 / c) * (C₉ * max 1 (essOsc D lam))
  have hmax_pos : 0 < max (1 : ℝ) (essOsc D lam) :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hC'_pos : 0 < C' := by dsimp [C']; positivity
  refine ⟨C', hC'_pos, fun u hu => ?_⟩
  have hcor := hcor₉ hqq' hq'n D t₀ t₁ hb hpc ⟨ht₁_pos, ht₁_lt⟩ lam w₀
    hlam_bdd hw₀_cont hw₀_nonneg hlam_hess_D hlam_hess_U₀ u hu
  let S_u : Cn n → ℝ := fun x =>
    ∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2
  let f_u : Cn n → ℝ := fun x => α x * S_u x
  have hS_int : Integrable S_u volume :=
    integrable_finsetSum _ fun I _ => L2Fn.integrable_norm_sq (u.ofLp I)
  have hf_aesm : AEStronglyMeasurable f_u (volume.restrict U₁) :=
    ((hα_cont.mono hU₁_sub).aestronglyMeasurable hU₁_open.measurableSet).mul
      hS_int.aestronglyMeasurable.restrict
  have hf_nonneg : ∀ x ∈ U₁, 0 ≤ f_u x := fun x hx =>
    mul_nonneg (hα_nonneg x (hU₁_sub hx)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h_integrand_eq : ∀ x ∈ U₁,
      ENNReal.ofReal (w₀ x) *
          (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
        ENNReal.ofReal (c / 2) * ‖f_u x‖ₑ := by
    intro x hx
    have hS_ofReal : ENNReal.ofReal (S_u x) =
        ∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
      dsimp [S_u]
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    have hw₀_split : ENNReal.ofReal (w₀ x) = ENNReal.ofReal (c / 2) * ENNReal.ofReal (α x) := by
      have h_eq : w₀ x = (c / 2) * α x := by dsimp [w₀, α]; ring
      rw [h_eq, ENNReal.ofReal_mul (by positivity)]
    have hf_enorm : ‖f_u x‖ₑ = ENNReal.ofReal (α x) * ENNReal.ofReal (S_u x) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hf_nonneg x hx),
        ENNReal.ofReal_mul (hα_nonneg x (hU₁_sub hx))]
    rw [hw₀_split, ← hS_ofReal, hf_enorm, mul_assoc]
  have h_lint_w₀ : ENNReal.ofReal (c / 2) * (∫⁻ x in U₁, ‖f_u x‖ₑ) ≤
      ENNReal.ofReal (C₉ * max 1 (essOsc D lam) * Qform D u) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (setLIntegral_congr_fun hU₁_open.measurableSet
      fun x hx => (h_integrand_eq x hx).symm).trans_le hcor
  have h_lint : (∫⁻ x in U₁, ‖f_u x‖ₑ) ≤ ENNReal.ofReal (C' * Qform D u) := by
    have hmul : ENNReal.ofReal (2 / c) *
          (ENNReal.ofReal (c / 2) * (∫⁻ x in U₁, ‖f_u x‖ₑ)) ≤
        ENNReal.ofReal (2 / c) *
          ENNReal.ofReal (C₉ * max 1 (essOsc D lam) * Qform D u) :=
      mul_le_mul_of_nonneg_left h_lint_w₀ zero_le
    have hc_cancel : ENNReal.ofReal (2 / c) * ENNReal.ofReal (c / 2) = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      have h1 : (2 / c) * (c / 2) = 1 := by field_simp [hc.ne']
      rw [h1, ENNReal.ofReal_one]
    have hrhs_eq : ENNReal.ofReal (2 / c) *
          ENNReal.ofReal (C₉ * max 1 (essOsc D lam) * Qform D u) =
        ENNReal.ofReal (C' * Qform D u) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      dsimp [C']
      ring_nf
    rwa [← mul_assoc, hc_cancel, one_mul, hrhs_eq] at hmul
  have hf_int : IntegrableOn f_u U₁ volume :=
    ⟨hf_aesm, h_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have h_bochner : (∫ x in U₁, f_u x) ≤ C' * Qform D u := by
    have hae_nn : 0 ≤ᵐ[volume.restrict U₁] f_u :=
      (ae_restrict_mem hU₁_open.measurableSet).mono fun x hx => hf_nonneg x hx
    rw [integral_eq_lintegral_of_nonneg_ae hae_nn hf_aesm]
    have h_eq_enorm : (∫⁻ x in U₁, ENNReal.ofReal (f_u x)) = ∫⁻ x in U₁, ‖f_u x‖ₑ := by
      refine setLIntegral_congr_fun hU₁_open.measurableSet fun x hx => ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (hf_nonneg x hx)]
    rw [h_eq_enorm]
    have hQ_nn : 0 ≤ C' * Qform D u := mul_nonneg hC'_pos.le (Qform_nonneg D u)
    calc (∫⁻ x in U₁, ‖f_u x‖ₑ).toReal
        ≤ (ENNReal.ofReal (C' * Qform D u)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint
      _ = C' * Qform D u := ENNReal.toReal_ofReal hQ_nn
  exact ⟨hf_int, h_bochner⟩

end CConvexGromov.Paper
