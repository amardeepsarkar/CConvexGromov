import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Standard.BergmanReproducing.LogNorm
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Lemma 18.31.8 (`lem:R-wirtinger`)

The project's `dFormReal` and `leviFormVec` as directional Wirtinger derivatives
(`wirt`, `wirtBar` of `CConvexGromov/Standard/BergmanReproducing/LogNorm.lean`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open CConvexGromov.Standard.BergmanReproducing

private lemma clm_apply_eq_sum {n : ℕ} (L : Cn n →L[ℝ] ℂ) (v : Cn n) :
    L v = ∑ j : Fin n, (((v.ofLp j).re : ℂ) * L (EuclideanSpace.single j 1) +
      ((v.ofLp j).im : ℂ) * L (EuclideanSpace.single j Complex.I)) := by
  have hv : v = ∑ j : Fin n, ((v.ofLp j).re • (EuclideanSpace.single j (1 : ℂ) : Cn n) +
      (v.ofLp j).im • (EuclideanSpace.single j Complex.I : Cn n)) := by
    apply PiLp.ext
    intro k
    simp [Pi.single_apply, Finset.sum_add_distrib, Complex.real_smul]
  conv_lhs => rw [hv]
  simp only [map_sum, map_add, map_smul, Complex.real_smul]

/-- `∑_j (∂φ/∂z_j)(z) v_j = ∂_v φ(z)`. -/
theorem sum_dPartial_mul {n : ℕ} (φ : Cn n → ℂ) (z v : Cn n) :
    ∑ j : Fin n, dPartial j φ z * v.ofLp j = wirt φ z v := by
  have hv := clm_apply_eq_sum (fderiv ℝ φ z) v
  have hIv := clm_apply_eq_sum (fderiv ℝ φ z) (Complex.I • v)
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at hIv
  rw [wirt, hv, hIv, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [dPartial]
  have h := Complex.re_add_im (v.ofLp j)
  conv_lhs => rw [← h]
  push_cast
  linear_combination (-(1 / 2) * fderiv ℝ φ z (EuclideanSpace.single j Complex.I) *
    ((v.ofLp j).im : ℂ)) * Complex.I_mul_I

/-- `∑_k (∂φ/∂z̄_k)(z) v̄_k = ∂̄_v φ(z)`. -/
theorem sum_dbarPartial_mul_conj {n : ℕ} (φ : Cn n → ℂ) (z v : Cn n) :
    ∑ k : Fin n, dbarPartial k φ z * star (v.ofLp k) = wirtBar φ z v := by
  have hv := clm_apply_eq_sum (fderiv ℝ φ z) v
  have hIv := clm_apply_eq_sum (fderiv ℝ φ z) (Complex.I • v)
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.mul_re, Complex.mul_im, Complex.I_re,
    Complex.I_im, zero_mul, one_mul, zero_sub, zero_add] at hIv
  rw [wirtBar, hv, hIv, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [dbarPartial]
  have h : star (v.ofLp k) = ((v.ofLp k).re : ℂ) - ((v.ofLp k).im : ℂ) * Complex.I := by
    apply Complex.ext <;> simp
  rw [h]
  push_cast
  linear_combination (-(1 / 2) * fderiv ℝ φ z (EuclideanSpace.single k Complex.I) *
    ((v.ofLp k).im : ℂ)) * Complex.I_mul_I

/-- [lem:R-wirtinger] `dFormReal Ψ z v = ∂_v Ψ(z)`, and for `Ψ` of class `C²` at `z`,
`leviFormVec Ψ z v = Re ∂_v ∂̄_v Ψ (z)`. -/
theorem lem_18_31_8 {n : ℕ} (Ψ : Cn n → ℝ) (z v : Cn n) :
    dFormReal Ψ z v = wirt (fun y => (Ψ y : ℂ)) z v ∧
    (ContDiffAt ℝ 2 Ψ z →
      leviFormVec Ψ z v = (wirt (fun y => wirtBar (fun w => (Ψ w : ℂ)) y v) z v).re) := by
  refine ⟨sum_dPartial_mul _ z v, fun hΨ => ?_⟩
  have hΦ : ContDiffAt ℝ 2 (fun w => (Ψ w : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z hΨ
  have hd : DifferentiableAt ℝ (fderiv ℝ (fun w => (Ψ w : ℂ))) z :=
    (hΦ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hg : ∀ k : Fin n, DifferentiableAt ℝ (dbarPartial k (fun w => (Ψ w : ℂ))) z := by
    intro k
    unfold dbarPartial
    exact ((hd.clm_apply (differentiableAt_const _)).add
      ((hd.clm_apply (differentiableAt_const _)).const_mul _)).const_mul _
  have hG : (fun y => wirtBar (fun w => (Ψ w : ℂ)) y v) =
      fun y => ∑ k : Fin n, dbarPartial k (fun w => (Ψ w : ℂ)) y * star (v.ofLp k) := by
    funext y
    exact (sum_dbarPartial_mul_conj _ y v).symm
  have hGd := HasFDerivAt.fun_sum (u := Finset.univ) fun (k : Fin n) _ =>
    (hg k).hasFDerivAt.mul_const (star (v.ofLp k))
  rw [← sum_dPartial_mul, hG]
  unfold leviFormVec ddbarTest
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Complex.re_sum]
  congr 1
  simp only [dPartial]
  rw [hGd.fderiv]
  simp only [ContinuousLinearMap.sum_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => by ring

end CConvexGromov.Paper

