import CConvexGromov.Foundations.API.Bergman
import CConvexGromov.Standard.BergmanReproducing.Space

/-!
# Lemma 18.31.2 (`lem:R-local-bound`)

Point evaluations of holomorphic `L²` functions on an open set of `ℂⁿ` are locally uniformly
bounded by the `L²` norm. This is the polydisc mean value inequality of
`Foundations/API/Bergman.lean`, rewritten without the supremum.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Metric
open CConvexGromov.Standard.BergmanReproducing

private lemma polydisc_mem_ball {n : ℕ} {z₀ z : Cn n} {R : ℝ} (hR : 0 < R)
    (hz : z ∈ ball z₀ (R / 2)) {ξ : Fin n → ℂ}
    (hξ : ∀ j, ‖ξ j‖ < (R / 2) / (Real.sqrt n + 1)) :
    z + ∑ j : Fin n, ξ j • (EuclideanSpace.single j (1 : ℂ) : Cn n) ∈ ball z₀ R := by
  have hw : ‖∑ j : Fin n, ξ j • (EuclideanSpace.single j (1 : ℂ) : Cn n)‖ < R / 2 := by
    have heq : (∑ j : Fin n, ξ j • (EuclideanSpace.single j (1 : ℂ) : Cn n)) = WithLp.toLp 2 ξ := by
      apply PiLp.ext
      intro k
      simp [Pi.single_apply]
    rw [heq]
    have hsq : ‖(WithLp.toLp 2 ξ : Cn n)‖ ^ 2 < (R / 2) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      have hs0 : 0 < Real.sqrt n + 1 := by positivity
      calc ∑ j : Fin n, ‖ξ j‖ ^ 2 ≤ ∑ _j : Fin n, ((R / 2) / (Real.sqrt n + 1)) ^ 2 :=
            Finset.sum_le_sum fun j _ => pow_le_pow_left₀ (norm_nonneg _) (hξ j).le 2
        _ = n * ((R / 2) / (Real.sqrt n + 1)) ^ 2 := by simp
        _ < (R / 2) ^ 2 := by
            have hsn := Real.sq_sqrt (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
            have h1 : (n : ℝ) < (Real.sqrt n + 1) ^ 2 := by nlinarith [Real.sqrt_nonneg (n : ℝ)]
            have h2 : 0 < (R / 2) ^ 2 := by positivity
            rw [div_pow, ← mul_div_assoc, div_lt_iff₀ (by positivity)]
            nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq
  rw [mem_ball_iff_norm] at hz ⊢
  calc ‖z + ∑ j : Fin n, ξ j • (EuclideanSpace.single j (1 : ℂ) : Cn n) - z₀‖
      = ‖(z - z₀) + ∑ j : Fin n, ξ j • (EuclideanSpace.single j (1 : ℂ) : Cn n)‖ := by
        congr 1; abel
    _ ≤ ‖z - z₀‖ + ‖∑ j : Fin n, ξ j • (EuclideanSpace.single j (1 : ℂ) : Cn n)‖ :=
        norm_add_le _ _
    _ < R := by linarith

/-- [lem:R-local-bound] On an open set `D ⊆ ℂⁿ`, point evaluations of holomorphic `L²` functions
are locally uniformly bounded by the `L²` norm. -/
theorem lem_18_31_2 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D) :
    HolL2Bound (volume : Measure (Cn n)) D := by
  intro z₀ hz₀
  obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hD z₀ hz₀
  have hs0 : 0 < (R / 2) / (Real.sqrt n + 1) := by positivity
  refine ⟨R / 2, by positivity,
    (∏ _j : Fin n, (Real.pi * ((R / 2) / (Real.sqrt n + 1)) ^ 2))⁻¹,
    (ball_subset_ball (by linarith)).trans hball, ?_⟩
  intro f hf hm z hz
  have hzD : z ∈ D := hball (ball_subset_ball (by linarith) hz)
  have hK : bergmanKernelDiag D z ≤
      (∏ _j : Fin n, (Real.pi * ((R / 2) / (Real.sqrt n + 1)) ^ 2))⁻¹ :=
    bergmanKernelDiag_le_of_polydisc_subset (u := fun j => EuclideanSpace.single j (1 : ℂ))
      EuclideanSpace.orthonormal_single (fun _ => hs0)
      (fun ξ hξ => hball (polydisc_mem_ball hR hz hξ))
  have hK0 := bergmanKernelDiag_nonneg D z
  have hI0 : 0 ≤ ∫ x in D, ‖f x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hbdd := bergmanKernelDiag_bddAbove_of_isOpen hD hzD
  have key : ∀ t : ℝ, 0 < t → t ^ 2 * (∫ x in D, ‖f x‖ ^ 2) ≤ 1 →
      t ^ 2 * ‖f z‖ ^ 2 ≤ bergmanKernelDiag D z := by
    intro t ht hle
    have e : ∀ x, ‖(t : ℂ) * f x‖ ^ 2 = t ^ 2 * ‖f x‖ ^ 2 := fun x => by
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    refine le_csSup hbdd ⟨fun x => (t : ℂ) * f x, hf.const_mul _, hm.const_mul _, ?_, ?_⟩
    · simp_rw [e]
      rw [integral_const_mul]
      exact hle
    · exact (e z).symm
  rcases hI0.eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero]
    by_contra hne
    have hfz : 0 < ‖f z‖ ^ 2 := lt_of_not_ge hne
    have hq : 0 < (bergmanKernelDiag D z + 1) / ‖f z‖ ^ 2 := by positivity
    have h1 := key (Real.sqrt ((bergmanKernelDiag D z + 1) / ‖f z‖ ^ 2)) (Real.sqrt_pos.mpr hq)
      (by rw [← h0]; simp)
    rw [Real.sq_sqrt hq.le, div_mul_cancel₀ _ hfz.ne'] at h1
    linarith
  · have hq : 0 < (∫ x in D, ‖f x‖ ^ 2)⁻¹ := inv_pos.mpr hpos
    have h1 := key (Real.sqrt (∫ x in D, ‖f x‖ ^ 2)⁻¹) (Real.sqrt_pos.mpr hq)
      (by rw [Real.sq_sqrt hq.le, inv_mul_cancel₀ hpos.ne'])
    rw [Real.sq_sqrt hq.le] at h1
    calc ‖f z‖ ^ 2 = (∫ x in D, ‖f x‖ ^ 2) * ((∫ x in D, ‖f x‖ ^ 2)⁻¹ * ‖f z‖ ^ 2) := by
          rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      _ ≤ (∫ x in D, ‖f x‖ ^ 2) * bergmanKernelDiag D z := by gcongr
      _ ≤ (∫ x in D, ‖f x‖ ^ 2) *
          (∏ _j : Fin n, (Real.pi * ((R / 2) / (Real.sqrt n + 1)) ^ 2))⁻¹ := by gcongr
      _ = _ := mul_comm _ _

end CConvexGromov.Paper

