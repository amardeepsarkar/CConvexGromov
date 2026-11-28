import CConvexGromov.Paper.S18.Lem_18_25_3

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzBergmanKernel MeasureTheory Set
open scoped ENNReal

/-- `[lem:R-bk-product-integral]` `L²` bound for a product test function `∏_j h_j(L_j(w - z))`
built from a triangular frame of functionals: its square integral over `D` is at most
`∏_j |L_j(u_j)|⁻²` when every `h_j` has square integral `≤ 1` over an open `G_j ⊇ L_j(D - z)`. -/
theorem lem_18_25_4 {n : ℕ} {D : Set (Cn n)} (hD : MeasurableSet D) (z : Cn n)
    {u : Fin n → Cn n} (hu : Orthonormal ℂ u) (L : Fin n → (Cn n →L[ℂ] ℂ))
    (htri : ∀ j k, j < k → L j (u k) = 0) (hdiag : ∀ j, L j (u j) ≠ 0)
    (G : Fin n → Set ℂ) (hG : ∀ j, IsOpen (G j)) (hmap : ∀ j, ∀ w ∈ D, L j (w - z) ∈ G j)
    (h : Fin n → ℂ → ℂ) (hh : ∀ j, ContinuousOn (h j) (G j))
    (hint : ∀ j, (∫⁻ ζ in G j, ENNReal.ofReal (‖h j ζ‖ ^ 2)) ≤ 1) :
    (∫⁻ w in D, ENNReal.ofReal (‖∏ j, h j (L j (w - z))‖ ^ 2)) ≤
      ENNReal.ofReal ((∏ j, ‖L j (u j)‖ ^ 2)⁻¹) := by
  classical
  set ht : Fin n → ℂ → ℂ := fun j => (G j).piecewise (h j) 0 with hht
  have hhtm : ∀ j, Measurable (ht j) := fun j =>
    (hh j).measurable_piecewise continuousOn_const (hG j).measurableSet
  set H : Fin n → ℂ → ℝ≥0∞ := fun j t => ENNReal.ofReal (‖ht j t‖ ^ 2) with hH
  have hHm : ∀ j, Measurable (H j) := fun j =>
    ENNReal.measurable_ofReal.comp ((hhtm j).norm.pow_const 2)
  have hHint : ∀ j, (∫⁻ t, H j t) ≤ 1 := by
    intro j
    have hEq : (fun t => H j t) = (G j).indicator (fun t => ENNReal.ofReal (‖h j t‖ ^ 2)) := by
      ext t
      by_cases ht' : t ∈ G j <;> simp [hH, hht, ht']
    rw [hEq, lintegral_indicator (hG j).measurableSet]
    exact hint j
  set F : Cn n → ℝ≥0∞ := fun ξ => ∏ j, H j (ξ j) with hF
  have hFm : Measurable F :=
    Finset.measurable_prod _ fun j _ => (hHm j).comp (measurable_cn_apply j)
  have hdet := lem_18_25_3 hu L htri
  have hdet0 : LinearMap.det (frameMap L) ≠ 0 := by
    rw [← norm_ne_zero_iff, hdet]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => norm_ne_zero_iff.mpr (hdiag j)
  calc (∫⁻ w in D, ENNReal.ofReal (‖∏ j, h j (L j (w - z))‖ ^ 2))
      ≤ ∫⁻ w, F (frameMap L (w - z)) := by
        rw [← lintegral_indicator hD]
        refine lintegral_mono fun w => ?_
        by_cases hw : w ∈ D
        · rw [indicator_of_mem hw]
          apply le_of_eq
          simp only [hF, frameMap_apply, hH, hht]
          rw [norm_prod, ← Finset.prod_pow,
            ENNReal.ofReal_prod_of_nonneg (fun j _ => by positivity)]
          refine Finset.prod_congr rfl fun j _ => ?_
          rw [piecewise_eq_of_mem _ _ _ (hmap j w hw)]
        · rw [indicator_of_notMem hw]
          exact zero_le
    _ = ∫⁻ w, F (frameMap L w) := lintegral_sub_right_eq_self (fun w => F (frameMap L w)) z
    _ = ENNReal.ofReal ((‖LinearMap.det (frameMap L)‖ ^ 2)⁻¹) * ∫⁻ ξ, F ξ :=
        lintegral_comp_clinear _ hdet0 F hFm
    _ = ENNReal.ofReal ((∏ j, ‖L j (u j)‖ ^ 2)⁻¹) * ∏ j, ∫⁻ t, H j t := by
        rw [hdet, Finset.prod_pow, lintegral_cn_prod n H hHm]
    _ ≤ ENNReal.ofReal ((∏ j, ‖L j (u j)‖ ^ 2)⁻¹) * 1 := by
        gcongr
        exact Finset.prod_le_one fun j _ => hHint j
    _ = ENNReal.ofReal ((∏ j, ‖L j (u j)‖ ^ 2)⁻¹) := mul_one _

end CConvexGromov.Paper
