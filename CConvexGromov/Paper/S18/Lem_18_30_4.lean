import CConvexGromov.Paper.S18.Lem_18_30_3
import CConvexGromov.Paper.S18.Lem_18_25_6

/-!
# Lemma 18.30.4 (`lem:R-bm-upper`): upper bound for the Bergman metric

The Cauchy estimate of Lemma 18.30.3 for the numerator and the kernel lower bound of
Lemma 18.25.6 for the denominator of the extremal quotient defining `β_D(z;v)²`.
-/

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped InnerProductSpace

/-- `[lem:R-bm-upper]` Upper bound for the Bergman metric of a bounded ℂ-convex domain by the
minimal-basis gauge, with the explicit constant `4 n ((4n²/π)ⁿ 2304ⁿ)^{1/2}`. -/
theorem lem_18_30_4 {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)} (hb : Bornology.IsBounded D)
    (hc : IsCConvex D) {z : Cn n} (hz : z ∈ D) {u : Fin n → Cn n}
    (hu : IsMinimalBasisAt D z u) (v : Cn n) :
    bergmanMetric D z v ≤
      4 * n * Real.sqrt ((4 * (n : ℝ) ^ 2 / Real.pi) ^ n * 2304 ^ n) *
        (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) := by
  have hD : IsOpen D := hc.1.1
  have hτ := minimalBasisRadii_pos hn hD hb hz hu
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set S : ℝ := ∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => div_nonneg (norm_nonneg _) (hτ j).le
  set P : ℝ := ∏ k : Fin n, (minimalBasisRadii D z u k) ^ (-2 : ℝ) with hP
  have hP0 : 0 < P := Finset.prod_pos fun k _ => Real.rpow_pos_of_pos (hτ k) _
  set A : ℝ := (4 * (n : ℝ) ^ 2 / Real.pi) ^ n with hA
  have hA0 : 0 < A := by positivity
  have hKlow : (1 / 2304 : ℝ) ^ n * P ≤ bergmanKernelDiag D z := lem_18_25_6 hn hb hc hz hu
  have hKpos : 0 < bergmanKernelDiag D z := lt_of_lt_of_le (by positivity) hKlow
  have hC0 : 0 ≤ 4 * n * Real.sqrt (A * 2304 ^ n) * S := by positivity
  unfold bergmanMetric
  rw [Real.sqrt_le_iff]
  refine ⟨hC0, ?_⟩
  unfold bergmanMetricSq
  refine Real.sSup_le ?_ (sq_nonneg _)
  rintro r ⟨f, hfd, hf2, hfi, -, rfl⟩
  have h3 := lem_18_30_3 hn hb hc hz hu hfd hf2 hfi v
  rw [← hP, ← hA, ← hS] at h3
  rw [div_le_iff₀ hKpos]
  have hsq : ‖fderiv ℂ f z v‖ ^ 2 ≤ (4 * n * Real.sqrt (A * P) * S) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h3 2
  have e1 : (4 * n * Real.sqrt (A * P) * S) ^ 2 = 16 * (n : ℝ) ^ 2 * (A * P) * S ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have e2 : (4 * n * Real.sqrt (A * 2304 ^ n) * S) ^ 2 =
      16 * (n : ℝ) ^ 2 * (A * 2304 ^ n) * S ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    ring
  have e3 : (2304 : ℝ) ^ n * (1 / 2304 : ℝ) ^ n = 1 := by
    rw [← mul_pow]
    norm_num
  calc ‖fderiv ℂ f z v‖ ^ 2 ≤ 16 * (n : ℝ) ^ 2 * (A * P) * S ^ 2 := hsq.trans_eq e1
    _ = 16 * (n : ℝ) ^ 2 * (A * 2304 ^ n) * S ^ 2 * ((1 / 2304 : ℝ) ^ n * P) := by
        linear_combination (-(16 * (n : ℝ) ^ 2 * A * P * S ^ 2)) * e3
    _ ≤ 16 * (n : ℝ) ^ 2 * (A * 2304 ^ n) * S ^ 2 * bergmanKernelDiag D z :=
        mul_le_mul_of_nonneg_left hKlow (by positivity)
    _ = (4 * n * Real.sqrt (A * 2304 ^ n) * S) ^ 2 * bergmanKernelDiag D z := by rw [e2]

end CConvexGromov.Paper
