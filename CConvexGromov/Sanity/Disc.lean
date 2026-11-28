import CConvexGromov.Foundations.Kobayashi
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-!
# Sanity instances on the unit disc: Poincaré metric and Kobayashi distance

This file verifies the foundational definitions `kobayashiRoyden`, `kobayashiDist`,
`integratedDist`, `gaugeLength`, and `IsAdmissibleCurve` on the unit disc
`𝔻 = Metric.ball (0 : Cn 1) 1`:

* `disc_kobayashiRoyden`: `kobayashiRoyden (Metric.ball (0 : Cn 1) 1) z v = ‖v‖ / (1 - ‖z‖ ^ 2)`.
* `disc_kobayashiDist`: `kobayashiDist (Metric.ball (0 : Cn 1) 1) 0 z =
 (1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))`.
* `disc_kobayashiDist_norm_half` and `disc_kobayashiDist_norm_half_lt_one`: at `‖z‖ = 1 / 2`,
 `kobayashiDist (Metric.ball (0 : Cn 1) 1) 0 z = (1 / 2) * Real.log 3 < 1` (used in Lemma 5.9).
-/

namespace CConvexGromov.Sanity

open CConvexGromov Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology

/-! ### Part 1: Infinitesimal Kobayashi–Royden metric on the unit disc -/

/-- Standard basis vector of `Cn 1 = EuclideanSpace ℂ (Fin 1)`. -/
private noncomputable def cn1Basis : Cn 1 :=
  EuclideanSpace.single 0 1

private lemma cn1Basis_norm : ‖cn1Basis‖ = 1 := by
  simp [cn1Basis]

private lemma cn1_eq_ofLp_smul_basis (w : Cn 1) : w = (w.ofLp 0) • cn1Basis := by
  ext i
  fin_cases i
  simp [cn1Basis]

/-- In `Cn 1`, the Euclidean norm coincides with the complex modulus of the single coordinate. -/
private lemma cn1_norm_eq_norm_apply (w : Cn 1) : ‖w‖ = ‖w.ofLp 0‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq (norm_nonneg _)]

/-- Cauchy–Schwarz derivative bound at `0` for holomorphic self-maps of the unit disc,
proved directly from Cauchy's integral formula (`Mathlib.Analysis.Complex.CauchyIntegral`). -/
private lemma cauchy_norm_deriv_le_one_of_mapsTo_unitDisc {g : ℂ → ℂ}
    (hd : DifferentiableOn ℂ g (ball 0 1)) (hmaps : MapsTo g (ball 0 1) (ball 0 1)) :
    ‖deriv g 0‖ ≤ 1 := by
  have h_circle : ∀ r : ℝ, 0 < r → r < 1 → ‖deriv g 0‖ ≤ 1 / r := by
    intro r hr hr1
    have hg_diff : DifferentiableOn ℂ g (closedBall 0 r) :=
      hd.mono (closedBall_subset_ball hr1)
    have h_eq : ∮ z in C(0, r), (1 / (z - 0) ^ 2) • g z =
        (2 * Real.pi * Complex.I) • deriv g 0 :=
      hg_diff.deriv_eq_smul_circleIntegral hr
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h_inv : deriv g 0 =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(0, r), (1 / (z - 0) ^ 2) • g z := by
      rw [h_eq, inv_smul_smul₀ h2pi_ne]
    rw [h_inv]
    have h_est := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (f := fun z => (1 / (z - 0) ^ 2) • g z) (c := 0) (R := r) (C := 1 / r ^ 2) hr.le ?_
    · refine h_est.trans_eq ?_
      field_simp [hr.ne']
    · intro z hz
      have hzr : ‖z - 0‖ = r := by simpa [dist_eq_norm] using mem_sphere.mp hz
      have hzb : z ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 (sphere_subset_closedBall hz)
      have hgz : ‖g z‖ ≤ 1 := (mem_ball_zero_iff.mp (hmaps hzb)).le
      rw [norm_smul, one_div, norm_inv, norm_pow, hzr, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hgz (sq_nonneg r)
  by_contra! hgt
  have hd_pos : 0 < ‖deriv g 0‖ := zero_lt_one.trans hgt
  have hlt : 1 / ‖deriv g 0‖ < 1 := (div_lt_one hd_pos).mpr hgt
  let r : ℝ := (1 / ‖deriv g 0‖ + 1) / 2
  have hr_pos : 0 < r := by
    have : 0 ≤ 1 / ‖deriv g 0‖ := div_nonneg zero_le_one hd_pos.le
    dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hle := h_circle r hr_pos hr_lt
  have hr_le : r ≤ 1 / ‖deriv g 0‖ := by
    rw [le_div_iff₀ hd_pos, mul_comm]
    exact (le_div_iff₀ hr_pos).mp hle
  dsimp [r] at hr_le
  linarith

/-- Basic complex Möbius identity `|1 + w̄ ζ|² - |ζ + w|² = (1 - |w|²)(1 - |ζ|²)`. -/
private lemma complex_mobius_norm_sq_sub (w₀ ζ : ℂ) :
    ‖1 + star w₀ * ζ‖ ^ 2 - ‖ζ + w₀‖ ^ 2 = (1 - ‖w₀‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
  rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- The Möbius automorphism `ζ ↦ ((ζ + w₀) / (1 + w̄₀ ζ)) • e₀` of `𝔻 = ball (0 : Cn 1) 1`
sending `0` to `w`. -/
private noncomputable def discMobiusMap (w : Cn 1) (ζ : ℂ) : Cn 1 :=
  ((ζ + w.ofLp 0) / (1 + star (w.ofLp 0) * ζ)) • cn1Basis

private lemma discMobiusMap_zero (w : Cn 1) : discMobiusMap w 0 = w := by
  simp [discMobiusMap, ← cn1_eq_ofLp_smul_basis w]

private lemma discMobiusMap_mapsTo {w : Cn 1} (hw : ‖w‖ < 1) :
    MapsTo (discMobiusMap w) (ball 0 1) (ball (0 : Cn 1) 1) := by
  intro ζ hζ
  rw [mem_ball_zero_iff] at hζ ⊢
  rw [discMobiusMap, norm_smul, cn1Basis_norm, mul_one, norm_div]
  have hw0 : ‖w.ofLp 0‖ < 1 := (cn1_norm_eq_norm_apply w) ▸ hw
  have h_pos : 0 < (1 - ‖w.ofLp 0‖ ^ 2) * (1 - ‖ζ‖ ^ 2) :=
    mul_pos (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hw0))
      (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hζ))
  have h_diff := complex_mobius_norm_sq_sub (w.ofLp 0) ζ
  have h_denom_pos : 0 < ‖1 + star (w.ofLp 0) * ζ‖ := by
    by_contra! hle
    have h0 : ‖1 + star (w.ofLp 0) * ζ‖ = 0 := le_antisymm hle (norm_nonneg _)
    nlinarith [sq_nonneg ‖ζ + w.ofLp 0‖]
  rw [div_lt_one h_denom_pos, ← sq_lt_sq₀ (norm_nonneg _) h_denom_pos.le]
  linarith

private lemma discMobiusMap_differentiableOn {w : Cn 1} (hw : ‖w‖ < 1) :
    DifferentiableOn ℂ (discMobiusMap w) (ball 0 1) := by
  intro ζ hζ
  rw [mem_ball_zero_iff] at hζ
  have hw0 : ‖w.ofLp 0‖ < 1 := (cn1_norm_eq_norm_apply w) ▸ hw
  have h_denom_ne : 1 + star (w.ofLp 0) * ζ ≠ 0 := by
    intro h0
    have h_mul : ‖star (w.ofLp 0) * ζ‖ < 1 := by
      rw [norm_mul, norm_star]
      nlinarith [norm_nonneg (w.ofLp 0), norm_nonneg ζ]
    have h1 : (1 : ℝ) ≤ ‖1 + star (w.ofLp 0) * ζ‖ + ‖star (w.ofLp 0) * ζ‖ := by
      simpa using norm_sub_le (1 + star (w.ofLp 0) * ζ) (star (w.ofLp 0) * ζ)
    rw [h0, norm_zero, zero_add] at h1
    linarith
  have h_coord : DifferentiableAt ℂ
      (fun z : ℂ => (z + w.ofLp 0) / (1 + star (w.ofLp 0) * z)) ζ :=
    (differentiableAt_id.add (differentiableAt_const _)).div
      ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
      h_denom_ne
  exact (h_coord.smul_const cn1Basis).differentiableWithinAt

private lemma discMobiusMap_deriv_zero (w : Cn 1) :
    deriv (discMobiusMap w) 0 = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) • cn1Basis := by
  have hd1 : HasDerivAt (fun z : ℂ => z + w.ofLp 0) 1 0 :=
    (hasDerivAt_id 0).add_const (w.ofLp 0)
  have hd2 : HasDerivAt (fun z : ℂ => 1 + star (w.ofLp 0) * z) (star (w.ofLp 0)) 0 := by
    simpa using ((hasDerivAt_id 0).const_mul (star (w.ofLp 0))).const_add 1
  have hdiv := hd1.div hd2 (by simp)
  have hval : (1 * (1 + star (w.ofLp 0) * 0) - (0 + w.ofLp 0) * star (w.ofLp 0)) /
      (1 + star (w.ofLp 0) * 0) ^ 2 = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
    simp only [mul_zero, add_zero, mul_one, zero_add, one_pow, div_one,
      Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, sub_right_inj]
    rw [cn1_norm_eq_norm_apply w, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have h_smul : HasDerivAt (discMobiusMap w) (((1 - ‖w‖ ^ 2 : ℝ) : ℂ) • cn1Basis) 0 := by
    unfold discMobiusMap
    exact (hval ▸ hdiv).smul_const cn1Basis
  exact h_smul.deriv

private lemma disc_kobayashiRoyden_le (w : Cn 1) (hw : ‖w‖ < 1) (v : Cn 1) :
    kobayashiRoyden (ball (0 : Cn 1) 1) w v ≤ ‖v‖ / (1 - ‖w‖ ^ 2) := by
  have hw_sq : 0 < 1 - ‖w‖ ^ 2 := sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg w)).mpr hw)
  have hbdd : BddBelow {r : ℝ | ∃ (f : ℂ → Cn 1) (a : ℂ),
      DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (ball (0 : Cn 1) 1) ∧
      f 0 = w ∧ a • deriv f 0 = v ∧ r = ‖a‖} := by
    refine ⟨0, ?_⟩
    rintro r ⟨_, a, _, _, _, _, rfl⟩
    exact norm_nonneg a
  let a₀ : ℂ := v.ofLp 0 / ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)
  have ha₀_norm : ‖a₀‖ = ‖v‖ / (1 - ‖w‖ ^ 2) := by
    dsimp [a₀]
    rw [norm_div, ← cn1_norm_eq_norm_apply v, Complex.norm_real, Real.norm_of_nonneg hw_sq.le]
  have hderiv : a₀ • deriv (discMobiusMap w) 0 = v := by
    rw [discMobiusMap_deriv_zero, smul_smul]
    have hmul : a₀ * ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) = v.ofLp 0 :=
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw_sq.ne')
    rw [hmul, ← cn1_eq_ofLp_smul_basis v]
  exact csInf_le hbdd ⟨discMobiusMap w, a₀, discMobiusMap_differentiableOn hw,
    discMobiusMap_mapsTo hw, discMobiusMap_zero w, hderiv, ha₀_norm.symm⟩

private lemma disc_kobayashiRoyden_ge (w : Cn 1) (hw : ‖w‖ < 1) (v : Cn 1) :
    ‖v‖ / (1 - ‖w‖ ^ 2) ≤ kobayashiRoyden (ball (0 : Cn 1) 1) w v := by
  have hw_sq : 0 < 1 - ‖w‖ ^ 2 := sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg w)).mpr hw)
  let a₀ : ℂ := v.ofLp 0 / ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)
  have hne : {r : ℝ | ∃ (f : ℂ → Cn 1) (a : ℂ),
      DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) (ball (0 : Cn 1) 1) ∧
      f 0 = w ∧ a • deriv f 0 = v ∧ r = ‖a‖}.Nonempty := by
    refine ⟨‖a₀‖, discMobiusMap w, a₀, discMobiusMap_differentiableOn hw, discMobiusMap_mapsTo hw,
      discMobiusMap_zero w, ?_, rfl⟩
    rw [discMobiusMap_deriv_zero, smul_smul,
      div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw_sq.ne'), ← cn1_eq_ofLp_smul_basis v]
  refine le_csInf hne ?_
  rintro r ⟨f, a, hf_diff, hf_maps, hf0, ha_deriv, rfl⟩
  have h_pick : ‖deriv f 0‖ ≤ 1 - ‖w‖ ^ 2 := by
    let proj0 : Cn 1 →L[ℂ] ℂ := EuclideanSpace.proj (0 : Fin 1)
    let f₀ : ℂ → ℂ := fun ζ => proj0 (f ζ)
    have hf₀_eq : ∀ ζ, f₀ ζ = (f ζ).ofLp 0 := fun _ => rfl
    let g : ℂ → ℂ := fun ζ =>
      (f₀ ζ - w.ofLp 0) / (1 - star (w.ofLp 0) * f₀ ζ)
    have hw0 : ‖w.ofLp 0‖ < 1 := (cn1_norm_eq_norm_apply w) ▸ hw
    have hg_maps : MapsTo g (ball 0 1) (ball 0 1) := by
      intro ζ hζ
      have hfz := hf_maps hζ
      rw [mem_ball_zero_iff] at hζ hfz ⊢
      rw [cn1_norm_eq_norm_apply, ← hf₀_eq] at hfz
      have h_pos : 0 < (1 - ‖w.ofLp 0‖ ^ 2) * (1 - ‖f₀ ζ‖ ^ 2) :=
        mul_pos (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hw0))
          (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hfz))
      have h_id := complex_mobius_norm_sq_sub (-w.ofLp 0) (f₀ ζ)
      rw [star_neg, neg_mul, ← sub_eq_add_neg, ← sub_eq_add_neg, norm_neg] at h_id
      have h_den : 0 < ‖1 - star (w.ofLp 0) * f₀ ζ‖ := by
        by_contra! hle
        have h0 : ‖1 - star (w.ofLp 0) * f₀ ζ‖ = 0 := le_antisymm hle (norm_nonneg _)
        nlinarith [sq_nonneg ‖f₀ ζ - w.ofLp 0‖]
      change ‖(f₀ ζ - w.ofLp 0) / (1 - star (w.ofLp 0) * f₀ ζ)‖ < 1
      rw [norm_div, div_lt_one h_den, ← sq_lt_sq₀ (norm_nonneg _) h_den.le]
      linarith
    have hg_diff : DifferentiableOn ℂ g (ball 0 1) := by
      intro ζ hζ
      have hfz := hf_maps hζ
      rw [mem_ball_zero_iff, cn1_norm_eq_norm_apply, ← hf₀_eq] at hfz
      have h_den_ne : 1 - star (w.ofLp 0) * f₀ ζ ≠ 0 := by
        intro h0
        have h_mul : ‖star (w.ofLp 0) * f₀ ζ‖ < 1 := by
          rw [norm_mul, norm_star]
          nlinarith [norm_nonneg (w.ofLp 0), norm_nonneg (f₀ ζ)]
        have h1 : (1 : ℝ) ≤ ‖1 - star (w.ofLp 0) * f₀ ζ‖ + ‖star (w.ofLp 0) * f₀ ζ‖ := by
          simpa using norm_add_le (1 - star (w.ofLp 0) * f₀ ζ) (star (w.ofLp 0) * f₀ ζ)
        rw [h0, norm_zero, zero_add] at h1
        linarith
      have hf_at : DifferentiableAt ℂ f₀ ζ :=
        proj0.differentiableAt.comp ζ (hf_diff.differentiableAt (isOpen_ball.mem_nhds hζ))
      exact ((hf_at.sub (differentiableAt_const _)).div
        ((differentiableAt_const _).sub ((differentiableAt_const _).mul hf_at))
        h_den_ne).differentiableWithinAt
    have hg_d0 : ‖deriv g 0‖ ≤ 1 :=
      cauchy_norm_deriv_le_one_of_mapsTo_unitDisc hg_diff hg_maps
    have hf0_at : DifferentiableAt ℂ f 0 :=
      hf_diff.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
    have hf₀_at : DifferentiableAt ℂ f₀ 0 := proj0.differentiableAt.comp 0 hf0_at
    have hf₀_zero : f₀ 0 = w.ofLp 0 := by rw [hf₀_eq, hf0]
    have hg_deriv_eq : deriv g 0 = deriv f₀ 0 / ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
      have hd1 : HasDerivAt (fun z => f₀ z - w.ofLp 0) (deriv f₀ 0) 0 :=
        hf₀_at.hasDerivAt.sub_const (w.ofLp 0)
      have hd2 : HasDerivAt (fun z => 1 - star (w.ofLp 0) * f₀ z)
          (-(star (w.ofLp 0) * deriv f₀ 0)) 0 := by
        simpa using (hf₀_at.hasDerivAt.const_mul (star (w.ofLp 0))).const_sub 1
      have h_den0 : 1 - star (w.ofLp 0) * f₀ 0 = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [hf₀_zero, cn1_norm_eq_norm_apply w, Complex.star_def, mul_comm, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow]
      have h_den0_ne : 1 - star (w.ofLp 0) * f₀ 0 ≠ 0 := by
        rw [h_den0]
        exact Complex.ofReal_ne_zero.mpr hw_sq.ne'
      have hdiv : deriv g 0 =
          (deriv f₀ 0 * (1 - star (w.ofLp 0) * f₀ 0) -
            (f₀ 0 - w.ofLp 0) * -(star (w.ofLp 0) * deriv f₀ 0)) /
            (1 - star (w.ofLp 0) * f₀ 0) ^ 2 :=
        (hd1.div hd2 h_den0_ne).deriv
      rw [hdiv, h_den0, hf₀_zero, sub_self, zero_mul, sub_zero]
      field_simp [Complex.ofReal_ne_zero.mpr hw_sq.ne']
    have hf_d0_ofLp : (deriv f 0).ofLp 0 = deriv f₀ 0 := by
      have h1 : HasDerivAt f₀ (proj0 (deriv f 0)) 0 :=
        proj0.hasFDerivAt.comp_hasDerivAt 0 hf0_at.hasDerivAt
      exact h1.deriv.symm
    rw [hg_deriv_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hw_sq.le,
      div_le_one hw_sq] at hg_d0
    rw [cn1_norm_eq_norm_apply (deriv f 0), hf_d0_ofLp]
    exact hg_d0
  rw [div_le_iff₀ hw_sq]
  calc ‖v‖ = ‖a • deriv f 0‖ := by rw [ha_deriv]
    _ = ‖a‖ * ‖deriv f 0‖ := norm_smul a (deriv f 0)
    _ ≤ ‖a‖ * (1 - ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left h_pick (norm_nonneg a)

/-- Norm-form variant of `disc_kobayashiRoyden` testing `kobayashiRoyden` for `‖z‖ < 1`. -/
theorem disc_kobayashiRoyden_of_norm_lt_one (z : Cn 1) (hz : ‖z‖ < 1) (v : Cn 1) :
    kobayashiRoyden (ball (0 : Cn 1) 1) z v = ‖v‖ / (1 - ‖z‖ ^ 2) :=
  le_antisymm (disc_kobayashiRoyden_le z hz v) (disc_kobayashiRoyden_ge z hz v)

/-- Sanity test for `kobayashiRoyden`: at any point `z` of the unit disc
`𝔻 = Metric.ball (0 : Cn 1) 1`, the infinitesimal Kobayashi–Royden metric coincides with the
Poincaré metric: `κ_𝔻(z; v) = ‖v‖ / (1 - ‖z‖ ^ 2)`. -/
theorem disc_kobayashiRoyden {z : Cn 1} (hz : z ∈ ball (0 : Cn 1) 1) (v : Cn 1) :
    kobayashiRoyden (ball (0 : Cn 1) 1) z v = ‖v‖ / (1 - ‖z‖ ^ 2) :=
  disc_kobayashiRoyden_of_norm_lt_one z (mem_ball_zero_iff.mp hz) v

/-! ### Part 2: 1D Lipschitz a.e.-differentiability and Fundamental Theorem of Calculus -/

/-- The Stieltjes measure of the identity function on `ℝ` is Lebesgue `volume`. -/
private lemma stieltjesId_measure_eq_volume :
    StieltjesFunction.id.measure = (volume : Measure ℝ) := by
  refine Measure.ext_of_Icc _ _ fun a b _ => ?_
  simp [StieltjesFunction.measure_Icc, StieltjesFunction.id_leftLim, Real.volume_Icc]

/-- Fundamental Theorem of Calculus and a.e.-differentiability for monotone Lipschitz functions
`f : ℝ → ℝ`: `f` has a derivative a.e. and `∫⁻ x in Icc 0 1, ENNReal.ofReal (deriv f x) =
ENNReal.ofReal (f 1 - f 0)`. Proved via the Stieltjes measure of `f` and Radon–Nikodym / Besicovitch
differentiation (`Besicovitch.vitaliFamily`). -/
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
  · have h_congr : ∀ᵐ x : ℝ ∂volume.restrict (Icc (0 : ℝ) 1),
        ENNReal.ofReal (deriv f x) = rnDeriv F₁.measure volume x := by
      refine ae_restrict_of_ae ?_
      filter_upwards [h_ae_rn] with x ⟨hd, hlt⟩
      rw [hd.deriv, ENNReal.ofReal_toReal hlt.ne]
    rw [lintegral_congr_ae h_congr, Measure.setLIntegral_rnDeriv' hF₁_ac measurableSet_Icc,
      StieltjesFunction.measure_Icc]
    change ENNReal.ofReal (f 1 - Function.leftLim f 0) = ENNReal.ofReal (f 1 - f 0)
    rw [hf_leftLim 0]

/-- Every Lipschitz function `u : ℝ → ℝ` is differentiable almost everywhere (1D Rademacher). -/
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

/-- Every Lipschitz curve `σ : ℝ → Cn 1` is `ℝ`-differentiable almost everywhere. -/
private lemma lipschitz_cn1_ae_differentiableAt {σ : ℝ → Cn 1} {C : ℝ≥0}
    (hσ : LipschitzWith C σ) : ∀ᵐ x : ℝ, DifferentiableAt ℝ σ x := by
  let u : ℝ → ℝ := fun x => ((σ x).ofLp 0).re
  let w : ℝ → ℝ := fun x => ((σ x).ofLp 0).im
  have hu_lip : LipschitzWith C u := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    calc dist (u x) (u y)
        = |((σ x - σ y).ofLp 0).re| := by simp [u, Real.dist_eq]
      _ ≤ ‖(σ x - σ y).ofLp 0‖ := Complex.abs_re_le_norm _
      _ = dist (σ x) (σ y) := by rw [← cn1_norm_eq_norm_apply, dist_eq_norm]
      _ ≤ (C : ℝ) * dist x y := hσ.dist_le_mul x y
  have hw_lip : LipschitzWith C w := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    calc dist (w x) (w y)
        = |((σ x - σ y).ofLp 0).im| := by simp [w, Real.dist_eq]
      _ ≤ ‖(σ x - σ y).ofLp 0‖ := Complex.abs_im_le_norm _
      _ = dist (σ x) (σ y) := by rw [← cn1_norm_eq_norm_apply, dist_eq_norm]
      _ ≤ (C : ℝ) * dist x y := hσ.dist_le_mul x y
  filter_upwards [lipschitz_ae_differentiableAt hu_lip,
    lipschitz_ae_differentiableAt hw_lip] with x hux hwx
  have hc : DifferentiableAt ℝ (fun y => (σ y).ofLp 0) x := by
    have heq : (fun y => (σ y).ofLp 0) =
        fun y => ((u y : ℂ) + (w y : ℂ) * Complex.I) := by
      ext y; exact (Complex.re_add_im ((σ y).ofLp 0)).symm
    rw [heq]
    exact (Complex.ofRealCLM.differentiableAt.comp x hux).add
      ((Complex.ofRealCLM.differentiableAt.comp x hwx).mul_const Complex.I)
  have hσ_eq : σ = fun y => ((σ y).ofLp 0) • cn1Basis := by
    ext y i
    exact congr_arg (fun v : Cn 1 => v.ofLp i) (cn1_eq_ofLp_smul_basis (σ y))
  rw [hσ_eq]
  exact hc.smul_const cn1Basis

/-! ### Part 3: Radial curve upper bound and general Lipschitz curve lower bound -/

/-- Auxiliary function `artanhFn r = (1 / 2) * log ((1 + r) / (1 - r))`. -/
private noncomputable def artanhFn (r : ℝ) : ℝ :=
  (1 / 2) * Real.log ((1 + r) / (1 - r))

private lemma artanhFn_zero : artanhFn 0 = 0 := by
  simp [artanhFn]

private lemma artanhFn_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) : 0 ≤ artanhFn r := by
  unfold artanhFn
  have hsub : 0 < 1 - r := sub_pos.mpr hr1
  have hdiv : 1 ≤ (1 + r) / (1 - r) := by
    rw [le_div_iff₀ hsub]; linarith
  exact mul_nonneg (by positivity) (Real.log_nonneg hdiv)

private lemma hasDerivAt_artanhFn {r : ℝ} (hr_low : -1 < r) (hr_high : r < 1) :
    HasDerivAt artanhFn (1 / (1 - r ^ 2)) r := by
  have hadd : 0 < 1 + r := by linarith
  have hsub : 0 < 1 - r := by linarith
  have hsq : 1 - r ^ 2 ≠ 0 := by nlinarith
  have hd1 : HasDerivAt (fun s : ℝ => 1 + s) 1 r := (hasDerivAt_id r).const_add 1
  have hd2 : HasDerivAt (fun s : ℝ => 1 - s) (-1) r := (hasDerivAt_id r).const_sub 1
  have hlog : HasDerivAt artanhFn
      ((1 / 2 : ℝ) * (((1 * (1 - r) - (1 + r) * (-1)) / (1 - r) ^ 2) / ((1 + r) / (1 - r)))) r :=
    ((hd1.div hd2 hsub.ne').log (div_pos hadd hsub).ne').const_mul (1 / 2 : ℝ)
  refine hlog.congr_deriv ?_
  field_simp [hadd.ne', hsub.ne', hsq]
  ring

/-- Elementary Lipschitz bound for `artanhFn` on `[0, R]` (`0 ≤ R < 1`), proved directly from
`Real.log_le_sub_one_of_pos`. -/
private lemma artanhFn_sub_le_of_le {u v R : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hvR : v ≤ R)
    (hR : R < 1) :
    0 ≤ artanhFn v - artanhFn u ∧ artanhFn v - artanhFn u ≤ (v - u) / (1 - R) := by
  have h1R : 0 < 1 - R := sub_pos.mpr hR
  have h1u_add : 0 < 1 + u := by linarith
  have h1v_add : 0 < 1 + v := by linarith
  have h1u_sub : 0 < 1 - u := by linarith
  have h1v_sub : 0 < 1 - v := by linarith
  have hdiff : artanhFn v - artanhFn u =
      (1 / 2) * (Real.log ((1 + v) / (1 + u)) + Real.log ((1 - u) / (1 - v))) := by
    unfold artanhFn
    rw [Real.log_div h1v_add.ne' h1v_sub.ne', Real.log_div h1u_add.ne' h1u_sub.ne',
      Real.log_div h1v_add.ne' h1u_add.ne', Real.log_div h1u_sub.ne' h1v_sub.ne']
    ring
  have h_log1_nn : 0 ≤ Real.log ((1 + v) / (1 + u)) :=
    Real.log_nonneg ((le_div_iff₀ h1u_add).mpr (by linarith))
  have h_log2_nn : 0 ≤ Real.log ((1 - u) / (1 - v)) :=
    Real.log_nonneg ((le_div_iff₀ h1v_sub).mpr (by linarith))
  have h_log1_le : Real.log ((1 + v) / (1 + u)) ≤ (v - u) / (1 - R) := by
    calc Real.log ((1 + v) / (1 + u))
        ≤ (1 + v) / (1 + u) - 1 := Real.log_le_sub_one_of_pos (div_pos h1v_add h1u_add)
      _ = (v - u) / (1 + u) := by field_simp [h1u_add.ne']; ring
      _ ≤ (v - u) / (1 - R) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr huv) h1R (by linarith)
  have h_log2_le : Real.log ((1 - u) / (1 - v)) ≤ (v - u) / (1 - R) := by
    calc Real.log ((1 - u) / (1 - v))
        ≤ (1 - u) / (1 - v) - 1 := Real.log_le_sub_one_of_pos (div_pos h1u_sub h1v_sub)
      _ = (v - u) / (1 - v) := by field_simp [h1v_sub.ne']; ring
      _ ≤ (v - u) / (1 - R) :=
          div_le_div_of_nonneg_left (sub_nonneg.mpr huv) h1R (by linarith)
  rw [hdiff]
  exact ⟨by positivity, by linarith⟩

/-- Clamping map `t ↦ max 0 (min t 1)` onto `[0, 1]`. -/
private def clamp01 (t : ℝ) : ℝ :=
  max 0 (min t 1)

private lemma clamp01_mono : Monotone clamp01 :=
  fun _ _ hab => max_le_max_left 0 (min_le_min_right 1 hab)

private lemma clamp01_lipschitz : LipschitzWith 1 clamp01 := by
  unfold clamp01
  simpa using (LipschitzWith.id.min (LipschitzWith.const 1)).const_max 0

private lemma clamp01_mem_Icc (t : ℝ) : clamp01 t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left 0 _, max_le zero_le_one (min_le_right t 1)⟩

private lemma clamp01_eq_of_mem_Icc {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clamp01 t = t := by
  simp [clamp01, min_eq_left ht.2, max_eq_right ht.1]

/-- The clamped radial curve `t ↦ (clamp01 t : ℂ) • z` from `0` to `z` in `Cn 1`. -/
noncomputable def discRadialCurve (z : Cn 1) (t : ℝ) : Cn 1 :=
  ((clamp01 t : ℝ) : ℂ) • z

/-- Sanity test for `IsAdmissibleCurve`: for any `z ∈ Metric.ball (0 : Cn 1) 1`, the clamped
radial segment `discRadialCurve z` is an admissible Lipschitz curve from `0` to `z` in the unit
disc. -/
theorem disc_radialCurve_isAdmissible {z : Cn 1} (hz : z ∈ ball (0 : Cn 1) 1) :
    IsAdmissibleCurve (ball (0 : Cn 1) 1) 0 z (discRadialCurve z) := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  refine ⟨⟨Real.toNNReal ‖z‖, ?_⟩, ?_, ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, discRadialCurve, discRadialCurve, ← sub_smul, norm_smul,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← Real.dist_eq,
      Real.coe_toNNReal ‖z‖ (norm_nonneg z), mul_comm]
    exact mul_le_mul_of_nonneg_left (by simpa using clamp01_lipschitz.dist_le_mul s t)
      (norm_nonneg z)
  · simp [discRadialCurve, clamp01]
  · simp [discRadialCurve, clamp01]
  · intro t ht
    rw [mem_ball_zero_iff, discRadialCurve, clamp01_eq_of_mem_Icc ht, norm_smul,
      Complex.norm_real, Real.norm_of_nonneg ht.1]
    calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
      _ = ‖z‖ := one_mul ‖z‖
      _ < 1 := hzn

/-- Sanity test for `gaugeLength` and `kobayashiRoyden`: the `kobayashiRoyden` length of the radial
segment `discRadialCurve z` (`z ∈ Metric.ball (0 : Cn 1) 1`) equals
`ENNReal.ofReal ((1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)))`. -/
theorem disc_radialCurve_gaugeLength {z : Cn 1} (hz : z ∈ ball (0 : Cn 1) 1) :
    gaugeLength (kobayashiRoyden (ball (0 : Cn 1) 1)) (discRadialCurve z) =
      ENNReal.ofReal ((1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let F : ℝ → ℝ := fun t => artanhFn (clamp01 t * ‖z‖)
  have hF_mono : Monotone F := by
    intro x y hxy
    have hcx : 0 ≤ clamp01 x * ‖z‖ := mul_nonneg (clamp01_mem_Icc x).1 (norm_nonneg z)
    have hcy_le : clamp01 y * ‖z‖ ≤ ‖z‖ := by
      calc clamp01 y * ‖z‖ ≤ 1 * ‖z‖ :=
          mul_le_mul_of_nonneg_right (clamp01_mem_Icc y).2 (norm_nonneg z)
        _ = ‖z‖ := one_mul ‖z‖
    have hc_le : clamp01 x * ‖z‖ ≤ clamp01 y * ‖z‖ :=
      mul_le_mul_of_nonneg_right (clamp01_mono hxy) (norm_nonneg z)
    exact sub_nonneg.mp (artanhFn_sub_le_of_le hcx hc_le hcy_le hzn).1
  have h1z_pos : 0 < 1 - ‖z‖ := sub_pos.mpr hzn
  let L : ℝ≥0 := ⟨‖z‖ / (1 - ‖z‖), div_nonneg (norm_nonneg z) h1z_pos.le⟩
  have hF_lip : LipschitzWith L F := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    wlog hle : clamp01 x ≤ clamp01 y generalizing x y
    · rw [dist_comm, dist_comm x y]
      exact this y x (le_of_not_ge hle)
    have hux : 0 ≤ clamp01 x * ‖z‖ := mul_nonneg (clamp01_mem_Icc x).1 (norm_nonneg z)
    have huv : clamp01 x * ‖z‖ ≤ clamp01 y * ‖z‖ :=
      mul_le_mul_of_nonneg_right hle (norm_nonneg z)
    have hvR : clamp01 y * ‖z‖ ≤ ‖z‖ := by
      calc clamp01 y * ‖z‖ ≤ 1 * ‖z‖ :=
          mul_le_mul_of_nonneg_right (clamp01_mem_Icc y).2 (norm_nonneg z)
        _ = ‖z‖ := one_mul ‖z‖
    rcases artanhFn_sub_le_of_le hux huv hvR hzn with ⟨h_nn, h_ub⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h_nn]
    calc F y - F x
        ≤ (clamp01 y * ‖z‖ - clamp01 x * ‖z‖) / (1 - ‖z‖) := h_ub
      _ = (‖z‖ / (1 - ‖z‖)) * (clamp01 y - clamp01 x) := by ring
      _ ≤ (L : ℝ) * dist x y := by
          refine mul_le_mul_of_nonneg_left ?_ (NNReal.coe_nonneg L)
          calc clamp01 y - clamp01 x
              ≤ |clamp01 x - clamp01 y| := by rw [abs_sub_comm]; exact le_abs_self _
            _ ≤ 1 * dist x y := by simpa [Real.dist_eq] using clamp01_lipschitz.dist_le_mul x y
            _ = dist x y := one_mul _
  have h_ftc := (monotone_lipschitz_ae_hasDerivAt_and_lintegral hF_mono hF_lip).2
  have h_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ENNReal.ofReal (kobayashiRoyden (ball (0 : Cn 1) 1)
        (discRadialCurve z t) (deriv (discRadialCurve z) t)) =
        ENNReal.ofReal (deriv F t) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne volume (0 : ℝ), ae_ne volume (1 : ℝ)] with t ht0 ht1 ht_icc
    have ht_ioo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht_icc.1 ht0.symm, lt_of_le_of_ne ht_icc.2 ht1⟩
    have hσ_t : discRadialCurve z t = (t : ℂ) • z := by
      simp [discRadialCurve, clamp01_eq_of_mem_Icc ht_icc]
    have hσ_nhds : discRadialCurve z =ᶠ[𝓝 t] fun s : ℝ => (s : ℂ) • z := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_ioo] with s hs
      simp [discRadialCurve, clamp01_eq_of_mem_Icc ⟨hs.1.le, hs.2.le⟩]
    have hderiv_σ : deriv (discRadialCurve z) t = z := by
      rw [hσ_nhds.deriv_eq]
      have hd : HasDerivAt (fun s : ℝ => (s : ℂ) • z) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const z
      exact hd.deriv
    have htz_lt : t * ‖z‖ < 1 := by
      calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht_icc.2 (norm_nonneg z)
        _ = ‖z‖ := one_mul ‖z‖
        _ < 1 := hzn
    have htz_gt : -1 < t * ‖z‖ := by
      have : 0 ≤ t * ‖z‖ := mul_nonneg ht_icc.1 (norm_nonneg z)
      linarith
    have hσ_mem : discRadialCurve z t ∈ ball (0 : Cn 1) 1 :=
      (disc_radialCurve_isAdmissible hz).2.2.2 t ht_icc
    have hF_nhds : F =ᶠ[𝓝 t] fun s : ℝ => artanhFn (s * ‖z‖) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_ioo] with s hs
      simp [F, clamp01_eq_of_mem_Icc ⟨hs.1.le, hs.2.le⟩]
    have hderiv_F : deriv F t = ‖z‖ / (1 - (t * ‖z‖) ^ 2) := by
      rw [hF_nhds.deriv_eq]
      have hd_in : HasDerivAt (fun s : ℝ => s * ‖z‖) ‖z‖ t := by
        simpa using (hasDerivAt_id t).mul_const ‖z‖
      have hd_comp := (hasDerivAt_artanhFn htz_gt htz_lt).comp t hd_in
      change HasDerivAt (fun s : ℝ => artanhFn (s * ‖z‖))
        ((1 / (1 - (t * ‖z‖) ^ 2)) * ‖z‖) t at hd_comp
      rw [hd_comp.deriv, one_div_mul_eq_div]
    rw [disc_kobayashiRoyden hσ_mem, hderiv_σ, hσ_t, norm_smul, Complex.norm_real,
      Real.norm_of_nonneg ht_icc.1, hderiv_F]
  unfold gaugeLength
  rw [lintegral_congr_ae h_ae, h_ftc]
  have hF0 : F 0 = 0 := by simp [F, clamp01, artanhFn_zero]
  have hF1 : F 1 = (1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
    simp [F, clamp01, artanhFn]
  rw [hF0, hF1, sub_zero]

/-- Lower bound for any admissible Lipschitz curve `σ` from `0` to `z` in the unit disc:
its `kobayashiRoyden` length is at least the Poincaré distance from `0` to `z`. -/
private lemma poincare_le_gaugeLength_of_isAdmissible {z : Cn 1} (hz : z ∈ ball (0 : Cn 1) 1)
    {σ : ℝ → Cn 1} (hσ : IsAdmissibleCurve (ball (0 : Cn 1) 1) 0 z σ) :
    ENNReal.ofReal ((1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) ≤
      gaugeLength (kobayashiRoyden (ball (0 : Cn 1) 1)) σ := by
  rcases hσ with ⟨⟨K, hσ_lip⟩, hσ0, hσ1, hσ_mem⟩
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let σ₁ : ℝ → Cn 1 := fun t => σ (clamp01 t)
  have hσ₁_lip : LipschitzWith K σ₁ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    calc dist (σ₁ x) (σ₁ y)
        ≤ (K : ℝ) * dist (clamp01 x) (clamp01 y) := hσ_lip.dist_le_mul _ _
      _ ≤ (K : ℝ) * (1 * dist x y) :=
          mul_le_mul_of_nonneg_left (clamp01_lipschitz.dist_le_mul x y) (NNReal.coe_nonneg K)
      _ = (K : ℝ) * dist x y := by ring
  -- Compactness of `[0, 1]` bounds `‖σ₁ t‖ ≤ R < 1` globally on `ℝ`.
  have h_max : ∃ s₀ ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ‖σ s‖ ≤ ‖σ s₀‖ :=
    isCompact_Icc.exists_isMaxOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (continuous_norm.comp hσ_lip.continuous).continuousOn
  rcases h_max with ⟨s₀, hs₀_mem, hs₀_max⟩
  let R : ℝ := ‖σ s₀‖
  have hR_lt : R < 1 := mem_ball_zero_iff.mp (hσ_mem s₀ hs₀_mem)
  have h1R_pos : 0 < 1 - R := sub_pos.mpr hR_lt
  let r : ℝ → ℝ := fun t => ‖σ₁ t‖
  have hr_lip : LipschitzWith K r := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq]
    calc |‖σ₁ x‖ - ‖σ₁ y‖| ≤ ‖σ₁ x - σ₁ y‖ := abs_norm_sub_norm_le (σ₁ x) (σ₁ y)
      _ = dist (σ₁ x) (σ₁ y) := (dist_eq_norm _ _).symm
      _ ≤ (K : ℝ) * dist x y := hσ₁_lip.dist_le_mul x y
  have hr_mem : ∀ t : ℝ, 0 ≤ r t ∧ r t ≤ R :=
    fun t => ⟨norm_nonneg _, hs₀_max (clamp01 t) (clamp01_mem_Icc t)⟩
  let g : ℝ → ℝ := fun t => artanhFn (r t)
  let L : ℝ≥0 := Real.toNNReal ((K : ℝ) / (1 - R))
  have hg_lip : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    wlog hle : r x ≤ r y generalizing x y
    · rw [dist_comm, dist_comm x y]
      exact this y x (le_of_not_ge hle)
    rcases artanhFn_sub_le_of_le (hr_mem x).1 hle (hr_mem y).2 hR_lt with ⟨h_nn, h_ub⟩
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg h_nn]
    calc g y - g x
        ≤ (r y - r x) / (1 - R) := h_ub
      _ ≤ ((K : ℝ) * dist x y) / (1 - R) := by
          refine div_le_div_of_nonneg_right ?_ h1R_pos.le
          calc r y - r x ≤ |r x - r y| := by rw [abs_sub_comm]; exact le_abs_self _
            _ ≤ (K : ℝ) * dist x y := by simpa [Real.dist_eq] using hr_lip.dist_le_mul x y
      _ = (L : ℝ) * dist x y := by
          rw [show (L : ℝ) = (K : ℝ) / (1 - R) from
            Real.coe_toNNReal _ (div_nonneg (NNReal.coe_nonneg K) h1R_pos.le)]
          ring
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
  have hF_ftc := (monotone_lipschitz_ae_hasDerivAt_and_lintegral hF_mono hF_lip).2
  -- Pointwise a.e. inequality on `[0, 1]`.
  have h_ae_le : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ENNReal.ofReal (deriv F t) ≤
        ENNReal.ofReal (kobayashiRoyden (ball (0 : Cn 1) 1) (σ t) (deriv σ t)) +
          ENNReal.ofReal (L : ℝ) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne volume (0 : ℝ), ae_ne volume (1 : ℝ),
      lipschitz_ae_differentiableAt hr_lip,
      lipschitz_cn1_ae_differentiableAt hσ_lip] with t ht0 ht1 hr_diff hσ_diff ht_icc
    have ht_ioo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht_icc.1 ht0.symm, lt_of_le_of_ne ht_icc.2 ht1⟩
    have hrt_eq : r t = ‖σ t‖ := by simp [r, σ₁, clamp01_eq_of_mem_Icc ht_icc]
    have hrt_lt : r t < 1 := by linarith [(hr_mem t).2]
    have hrt_gt : -1 < r t := by linarith [(hr_mem t).1]
    have hg_deriv : HasDerivAt g ((1 / (1 - (r t) ^ 2)) * deriv r t) t :=
      (hasDerivAt_artanhFn hrt_gt hrt_lt).comp t hr_diff.hasDerivAt
    have hF_deriv : deriv F t = (1 / (1 - (r t) ^ 2)) * deriv r t + (L : ℝ) :=
      (hg_deriv.add ((hasDerivAt_id t).const_mul (L : ℝ) |>.congr_deriv (mul_one _))).deriv
    -- Bound `deriv r t ≤ ‖deriv σ t‖` via right-hand difference quotients at `t ∈ (0, 1)`.
    have hdr_le : deriv r t ≤ ‖deriv σ t‖ := by
      have h_lhs : Tendsto (fun s => (r s - r t) / (s - t)) (𝓝[>] t) (𝓝 (deriv r t)) := by
        have h := hr_diff.hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field] at h
        exact h.mono_left (nhdsGT_le_nhdsNE t)
      have h_rhs : Tendsto (fun s => ‖(s - t)⁻¹ • (σ s - σ t)‖) (𝓝[>] t) (𝓝 ‖deriv σ t‖) := by
        have h := hσ_diff.hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope] at h
        exact (continuous_norm.continuousAt.tendsto.comp h).mono_left (nhdsGT_le_nhdsNE t)
      refine le_of_tendsto_of_tendsto h_lhs h_rhs ?_
      filter_upwards [Ioo_mem_nhdsGT ht_ioo.2] with s hs
      have hst_pos : 0 < s - t := sub_pos.mpr hs.1
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := ⟨(ht_ioo.1.trans hs.1).le, hs.2.le⟩
      have hrs_eq : r s = ‖σ s‖ := by simp [r, σ₁, clamp01_eq_of_mem_Icc hs_icc]
      rw [hrs_eq, hrt_eq, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hst_pos, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right ((le_abs_self _).trans (abs_norm_sub_norm_le _ _))
        hst_pos.le
    have h1_sq_pos : 0 < 1 - ‖σ t‖ ^ 2 :=
      sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr (mem_ball_zero_iff.mp (hσ_mem t ht_icc)))
    have h_kr_eq : kobayashiRoyden (ball (0 : Cn 1) 1) (σ t) (deriv σ t) =
        ‖deriv σ t‖ / (1 - ‖σ t‖ ^ 2) :=
      disc_kobayashiRoyden (hσ_mem t ht_icc) (deriv σ t)
    have h_kr_nn : 0 ≤ kobayashiRoyden (ball (0 : Cn 1) 1) (σ t) (deriv σ t) := by
      rw [h_kr_eq]
      exact div_nonneg (norm_nonneg _) h1_sq_pos.le
    have h_main_le : deriv F t ≤ kobayashiRoyden (ball (0 : Cn 1) 1) (σ t) (deriv σ t) + (L : ℝ) := by
      rw [hF_deriv, hrt_eq, h_kr_eq, one_div_mul_eq_div]
      exact add_le_add (div_le_div_of_nonneg_right hdr_le h1_sq_pos.le) le_rfl
    calc ENNReal.ofReal (deriv F t)
        ≤ ENNReal.ofReal (kobayashiRoyden (ball (0 : Cn 1) 1) (σ t) (deriv σ t) + (L : ℝ)) :=
          ENNReal.ofReal_le_ofReal h_main_le
      _ = ENNReal.ofReal (kobayashiRoyden (ball (0 : Cn 1) 1) (σ t) (deriv σ t)) +
            ENNReal.ofReal (L : ℝ) :=
          ENNReal.ofReal_add h_kr_nn (NNReal.coe_nonneg L)
  -- Integrate over `[0, 1]` and cancel `+ ENNReal.ofReal L`.
  have h_int_le := lintegral_mono_ae h_ae_le
  rw [hF_ftc, lintegral_add_right _ measurable_const, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Icc] at h_int_le
  have hg0 : g 0 = 0 := by simp [g, r, σ₁, clamp01, hσ0, artanhFn_zero]
  have hg1 : g 1 = artanhFn ‖z‖ := by simp [g, r, σ₁, clamp01, hσ1]
  have hF_diff : F 1 - F 0 = artanhFn ‖z‖ + (L : ℝ) := by
    dsimp [F]
    rw [hg0, hg1]
    ring
  rw [hF_diff, ENNReal.ofReal_add (artanhFn_nonneg (norm_nonneg z) hzn) (NNReal.coe_nonneg L)]
    at h_int_le
  have h_const_one : ENNReal.ofReal (L : ℝ) * ENNReal.ofReal (1 - 0) = ENNReal.ofReal (L : ℝ) := by
    simp
  rw [h_const_one] at h_int_le
  exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_int_le

/-! ### Part 4: Main Poincaré–Kobayashi distance theorems and Lemma 5.9 corollaries -/

/-- Sanity test for `integratedDist`, `gaugeLength`, and `IsAdmissibleCurve` with
`kobayashiRoyden`: the integrated Poincaré–Royden distance on `𝔻 = Metric.ball (0 : Cn 1) 1`
from `0` to `z` is `(1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))`. -/
theorem disc_integratedDist_kobayashiRoyden {z : Cn 1} (hz : z ∈ ball (0 : Cn 1) 1) :
    integratedDist (ball (0 : Cn 1) 1) (kobayashiRoyden (ball (0 : Cn 1) 1)) 0 z =
      (1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  have hzn : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h_nn : 0 ≤ (1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) :=
    artanhFn_nonneg (norm_nonneg z) hzn
  have h_inf : (⨅ (σ : ℝ → Cn 1) (_ : IsAdmissibleCurve (ball (0 : Cn 1) 1) 0 z σ),
      gaugeLength (kobayashiRoyden (ball (0 : Cn 1) 1)) σ) =
        ENNReal.ofReal ((1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))) := by
    apply le_antisymm
    · exact (disc_radialCurve_gaugeLength hz) ▸
        iInf₂_le (discRadialCurve z) (disc_radialCurve_isAdmissible hz)
    · exact le_iInf₂ fun σ hσ => poincare_le_gaugeLength_of_isAdmissible hz hσ
  unfold integratedDist
  rw [h_inf, ENNReal.toReal_ofReal h_nn]

/-- Sanity test for `kobayashiDist` (together with `kobayashiRoyden`, `integratedDist`,
`gaugeLength`, and `IsAdmissibleCurve`): the Kobayashi distance on the unit disc
`𝔻 = Metric.ball (0 : Cn 1) 1` from `0` to `z` equals the Poincaré distance
`(1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖))`. -/
theorem disc_kobayashiDist {z : Cn 1} (hz : z ∈ ball (0 : Cn 1) 1) :
    kobayashiDist (ball (0 : Cn 1) 1) 0 z =
      (1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) := by
  unfold kobayashiDist
  exact disc_integratedDist_kobayashiRoyden hz

/-- Norm-form variant of `disc_kobayashiDist` for `‖z‖ < 1`. -/
theorem disc_kobayashiDist_of_norm_lt_one (z : Cn 1) (hz : ‖z‖ < 1) :
    kobayashiDist (ball (0 : Cn 1) 1) 0 z =
      (1 / 2) * Real.log ((1 + ‖z‖) / (1 - ‖z‖)) :=
  disc_kobayashiDist (mem_ball_zero_iff.mpr hz)

/-- Evaluated corollary of `disc_kobayashiDist` at radius `1 / 2` (used in Lemma 5.9 of the
paper): for `z : Cn 1` with `‖z‖ = 1 / 2`, `kobayashiDist 𝔻 0 z = (1 / 2) * Real.log 3`. -/
theorem disc_kobayashiDist_norm_half {z : Cn 1} (hz : ‖z‖ = 1 / 2) :
    kobayashiDist (ball (0 : Cn 1) 1) 0 z = (1 / 2) * Real.log 3 := by
  have hz_mem : z ∈ ball (0 : Cn 1) 1 := by
    rw [mem_ball_zero_iff, hz]
    norm_num
  rw [disc_kobayashiDist hz_mem, hz]
  norm_num

/-- Numerical corollary of `disc_kobayashiDist_norm_half` (paper, Lemma 5.9:
`k_𝔻(0, 1/2) = ½ log 3 < 1`): for `z : Cn 1` with `‖z‖ = 1 / 2`,
`kobayashiDist 𝔻 0 z < 1`. -/
theorem disc_kobayashiDist_norm_half_lt_one {z : Cn 1} (hz : ‖z‖ = 1 / 2) :
    kobayashiDist (ball (0 : Cn 1) 1) 0 z < 1 := by
  rw [disc_kobayashiDist_norm_half hz]
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hexp2 : (3 : ℝ) < Real.exp 2 := by
    have h4 : (4 : ℝ) ≤ Real.exp 1 * Real.exp 1 := by nlinarith
    have hsum : Real.exp 1 * Real.exp 1 = Real.exp 2 := by
      rw [← Real.exp_add]
      norm_num
    linarith
  have hlog3 : Real.log 3 < 2 := (Real.log_lt_iff_lt_exp (by positivity)).mpr hexp2
  linarith

end CConvexGromov.Sanity
