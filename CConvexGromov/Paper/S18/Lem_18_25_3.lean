import CConvexGromov.Standard.NpzBergmanKernel.CnMeasure
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Block

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzBergmanKernel MeasureTheory
open scoped ENNReal InnerProductSpace

/-- The complex-linear map `w ↦ (L_j w)_j` of `ℂⁿ`. -/
noncomputable def frameMap {n : ℕ} (L : Fin n → (Cn n →L[ℂ] ℂ)) : Cn n →ₗ[ℂ] Cn n where
  toFun w := WithLp.toLp 2 (fun j => L j w)
  map_add' x y := by
    apply PiLp.ext
    intro j
    simp
  map_smul' c x := by
    apply PiLp.ext
    intro j
    simp

@[simp] lemma frameMap_apply {n : ℕ} (L : Fin n → (Cn n →L[ℂ] ℂ)) (w : Cn n) (j : Fin n) :
    frameMap L w j = L j w := rfl

/-- `[lem:R-bk-frame-det]` For functionals `L j` that are lower triangular in an orthonormal basis
`u`, the map `w ↦ (L_j w)_j` has `|det| = ∏ |L j (u j)|`. -/
theorem lem_18_25_3 {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (L : Fin n → (Cn n →L[ℂ] ℂ)) (htri : ∀ j k, j < k → L j (u k) = 0) :
    ‖LinearMap.det (frameMap L)‖ = ∏ j, ‖L j (u j)‖ := by
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hid : frameMap L = LinearMap.id := by
      ext w j
      exact Fin.elim0 j
    simp [hid]
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let bas := basisOfOrthonormalOfCardEqFinrank hu (by simp [Cn])
  let b : OrthonormalBasis (Fin n) ℂ (Cn n) :=
    bas.toOrthonormalBasis (by simpa [bas] using hu)
  have hb : ∀ k, b k = u k := by
    intro k
    simp [b, bas]
  let e : OrthonormalBasis (Fin n) ℂ (Cn n) := EuclideanSpace.basisFun (Fin n) ℂ
  let M : Matrix (Fin n) (Fin n) ℂ := LinearMap.toMatrix b.toBasis e.toBasis (frameMap L)
  have hM : ∀ j k, M j k = L j (u k) := by
    intro j k
    simp [M, LinearMap.toMatrix_apply, e, hb]
  have hmul : M * b.toBasis.toMatrix e.toBasis =
      LinearMap.toMatrix e.toBasis e.toBasis (frameMap L) :=
    linearMap_toMatrix_mul_basis_toMatrix _ _ _ _
  have hdetM : M.det = ∏ j, M j j := by
    apply Matrix.det_of_isLowerTriangular
    intro i j hij
    rw [hM]
    exact htri i j hij
  have h1 : LinearMap.det (frameMap L) = M.det * b.toBasis.det e := by
    rw [← LinearMap.det_toMatrix e.toBasis, ← hmul, Matrix.det_mul, Module.Basis.det_apply,
      OrthonormalBasis.coe_toBasis]
  rw [h1, norm_mul, b.det_to_matrix_orthonormalBasis e, mul_one, hdetM, norm_prod]
  simp_rw [hM]

end CConvexGromov.Paper
