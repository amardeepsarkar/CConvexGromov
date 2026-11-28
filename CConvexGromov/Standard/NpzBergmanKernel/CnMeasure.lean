import CConvexGromov.Foundations.Bergman
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.RingTheory.Complex

set_option autoImplicit false

/-!
# Lebesgue measure on `ℂⁿ = EuclideanSpace ℂ (Fin n)`: products and complex-linear maps

* `volume_cn0_eq_dirac`, `snocCnMeasEquiv`, `measurePreserving_snocCnMeasEquiv`: the splitting
 `ℂ^{m+1} ≅ ℂ^m × ℂ` is measure preserving (same construction as the private one in
 `Foundations/API/Bergman.lean`).
* `lintegral_cn_prod`: Tonelli for product integrands on `ℂⁿ`.
* `lintegral_comp_clinear`: a complex-linear change of variables scales Lebesgue measure by
 `|det_ℂ|⁻²`.
-/

namespace CConvexGromov.Standard.NpzBergmanKernel

open CConvexGromov MeasureTheory
open scoped ENNReal

lemma volume_cn0_eq_dirac : (volume : Measure (Cn 0)) = Measure.dirac 0 := by
  let e0 : Cn 0 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_smul' := fun _ _ => Subsingleton.elim _ _
      norm_map' := fun x => by simp [Subsingleton.elim x 0] }
  rw [← e0.symm.measurePreserving.map_eq, volume_euclideanSpace_eq_dirac (Fin 0)]
  ext s hs
  rw [Measure.map_apply e0.symm.continuous.measurable hs,
    Measure.dirac_apply' 0 (hs.preimage e0.symm.continuous.measurable),
    Measure.dirac_apply' 0 hs]
  by_cases h0 : (0 : Cn 0) ∈ s <;> simp [h0]

noncomputable def splitCn (m : ℕ) : Cn (m + 1) ≃ₗᵢ[ℂ] WithLp 2 (Cn m × ℂ) where
  toFun ξ := WithLp.toLp 2 (WithLp.toLp 2 (Fin.init ξ.ofLp), ξ.ofLp (Fin.last m))
  invFun p := WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) p.ofLp.1.ofLp p.ofLp.2)
  left_inv ξ := by
    apply PiLp.ext
    intro j
    exact congrFun (Fin.snoc_init_self ξ.ofLp) j
  right_inv p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply PiLp.ext
      intro i
      simp [Fin.init]
    · simp
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply PiLp.ext
      intro i
      rfl
    · rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply PiLp.ext
      intro i
      rfl
    · rfl
  norm_map' ξ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp only [PiLp.norm_sq_eq_of_L2]
    exact (Fin.sum_univ_castSucc (fun j : Fin (m + 1) => ‖ξ.ofLp j‖ ^ 2)).symm

noncomputable def splitCnReal (m : ℕ) : Cn (m + 1) ≃ₗᵢ[ℝ] WithLp 2 (Cn m × ℂ) :=
  { (splitCn m).toLinearEquiv.restrictScalars ℝ with
    norm_map' := (splitCn m).norm_map }

noncomputable def snocCnMeasEquiv (m : ℕ) : (Cn m × ℂ) ≃ᵐ Cn (m + 1) :=
  (MeasurableEquiv.toLp 2 (Cn m × ℂ)).trans (splitCnReal m).symm.toMeasurableEquiv

lemma measurePreserving_snocCnMeasEquiv (m : ℕ) :
    MeasurePreserving (snocCnMeasEquiv m) (volume.prod volume) volume := by
  have : FiniteDimensional ℝ (WithLp 2 (Cn m × ℂ)) :=
    (splitCnReal m).toLinearEquiv.finiteDimensional
  exact (WithLp.volume_preserving_toLp (Cn m) ℂ).trans (splitCnReal m).symm.measurePreserving

lemma snocCnMeasEquiv_apply_castSucc (m : ℕ) (y : Cn m) (ζ : ℂ) (i : Fin m) :
    (snocCnMeasEquiv m (y, ζ)) i.castSucc = y i := by
  change (Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) y.ofLp ζ) i.castSucc = y i
  simp

lemma snocCnMeasEquiv_apply_last (m : ℕ) (y : Cn m) (ζ : ℂ) :
    (snocCnMeasEquiv m (y, ζ)) (Fin.last m) = ζ := by
  change (Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) y.ofLp ζ) (Fin.last m) = ζ
  simp

lemma measurable_cn_apply {n : ℕ} (i : Fin n) : Measurable (fun ξ : Cn n => ξ i) :=
  (EuclideanSpace.proj i : Cn n →L[ℂ] ℂ).continuous.measurable

/-- Tonelli on `ℂⁿ` for product integrands. -/
theorem lintegral_cn_prod : ∀ (n : ℕ) (H : Fin n → ℂ → ℝ≥0∞), (∀ j, Measurable (H j)) →
    ∫⁻ ξ : Cn n, ∏ j, H j (ξ j) = ∏ j, ∫⁻ t, H j t
  | 0, H, _ => by
      rw [volume_cn0_eq_dirac, lintegral_dirac]
      simp
  | m + 1, H, hH => by
      rw [← (measurePreserving_snocCnMeasEquiv m).lintegral_comp_emb
        (snocCnMeasEquiv m).measurableEmbedding]
      have hpt : ∀ p : Cn m × ℂ, (∏ j, H j ((snocCnMeasEquiv m p) j)) =
          (∏ i : Fin m, H i.castSucc (p.1 i)) * H (Fin.last m) p.2 := by
        rintro ⟨y, ζ⟩
        rw [Fin.prod_univ_castSucc]
        simp only [snocCnMeasEquiv_apply_castSucc, snocCnMeasEquiv_apply_last]
      simp_rw [hpt]
      have hmeas : Measurable (fun y : Cn m => ∏ i : Fin m, H i.castSucc (y i)) :=
        Finset.measurable_prod _ fun i _ => (hH i.castSucc).comp (measurable_cn_apply i)
      rw [lintegral_prod_mul hmeas.aemeasurable (hH (Fin.last m)).aemeasurable,
        lintegral_cn_prod m (fun i => H i.castSucc) (fun i => hH i.castSucc),
        Fin.prod_univ_castSucc]

/-- A complex-linear change of variables on `ℂⁿ` scales Lebesgue measure by `|det_ℂ A|⁻²`. -/
theorem lintegral_comp_clinear {n : ℕ} (A : Cn n →ₗ[ℂ] Cn n) (hA : LinearMap.det A ≠ 0)
    (F : Cn n → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w, F (A w) = ENNReal.ofReal ((‖LinearMap.det A‖ ^ 2)⁻¹) * ∫⁻ ξ, F ξ := by
  set f : Cn n →ₗ[ℝ] Cn n := A.restrictScalars ℝ with hf
  have hdet : LinearMap.det f = ‖LinearMap.det A‖ ^ 2 := by
    simp [hf, LinearMap.det_restrictScalars, Algebra.norm_complex_eq, Complex.normSq_eq_norm_sq]
  have hpos : 0 < ‖LinearMap.det A‖ ^ 2 := by positivity
  have hdet0 : LinearMap.det f ≠ 0 := by rw [hdet]; exact hpos.ne'
  have hmap : Measure.map f (MeasureSpace.volume (α := Cn n)) =
      ENNReal.ofReal |(LinearMap.det f)⁻¹| • (MeasureSpace.volume (α := Cn n)) :=
    Measure.map_linearMap_addHaar_eq_smul_addHaar _ hdet0
  have hfm : Measurable f := (LinearMap.continuous_of_finiteDimensional f).measurable
  have h1 : ∫⁻ w, F (A w) = ∫⁻ ξ, F ξ ∂(Measure.map f volume) := by
    rw [lintegral_map hF hfm]
    rfl
  rw [h1, hmap, lintegral_smul_measure, hdet, abs_of_pos (inv_pos.mpr hpos)]
  rfl

end CConvexGromov.Standard.NpzBergmanKernel
