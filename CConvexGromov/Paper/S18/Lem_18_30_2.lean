import CConvexGromov.Foundations.API.Bergman
import CConvexGromov.Paper.S02.Lem_2_1
import CConvexGromov.Paper.S18.Thm_18_19

/-!
# Lemma 18.30.2 (`lem:R-bm-pointwise`): pointwise bound near the centre

A function in the unit ball of `A²(D)` is bounded by `(4n²/π)ⁿ ∏ τ_k⁻²` (in square) on each disc
`z + ζ u_j`, `|ζ| < τ_j / (2n)`: the polydisc of radii `τ_k / (2n)` around such a point lies in the
diamond, hence in `D`, and the polydisc mean value inequality applies.
-/

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped InnerProductSpace

/-- `[lem:R-bm-pointwise]` Pointwise bound for functions of the unit ball of the Bergman space on
the discs `z + ζ u_j`, `|ζ| < τ_j / (2n)`, of a minimal basis. -/
theorem lem_18_30_2 {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)} (hb : Bornology.IsBounded D)
    (hc : IsCConvex D) {z : Cn n} (hz : z ∈ D) {u : Fin n → Cn n}
    (hu : IsMinimalBasisAt D z u) {f : Cn n → ℂ} (hfd : DifferentiableOn ℂ f D)
    (hf2 : MemLp f 2 (volume.restrict D)) (hfi : (∫ x in D, ‖f x‖ ^ 2) ≤ 1) (j : Fin n) {ζ : ℂ}
    (hζ : ‖ζ‖ < minimalBasisRadii D z u j / (2 * n)) :
    z + ζ • u j ∈ D ∧
      ‖f (z + ζ • u j)‖ ^ 2 ≤
        (4 * (n : ℝ) ^ 2 / Real.pi) ^ n * ∏ k : Fin n, (minimalBasisRadii D z u k) ^ (-2 : ℝ) := by
  have hD : IsOpen D := hc.1.1
  have hsupp : HasComplexSupports D := thm_18_19 D hb hc
  obtain ⟨-, hsub, hhom, -, -⟩ := lem_2_1 D hb hc.1 hsupp
  have hτ := minimalBasisRadii_pos hn hD hb hz hu
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiam : ∀ w : Fin n → ℂ, (∑ k : Fin n, ‖w k‖ / minimalBasisRadii D z u k) < 1 →
      z + ∑ k : Fin n, w k • u k ∈ D := fun w hw =>
    diamond_inclusion_minimalBasis_of_support_norm hD hz (hsub z hz) (hhom z hz) hu hw
  have hpoly : ∀ ξ : Fin n → ℂ, (∀ k : Fin n, ‖ξ k‖ < minimalBasisRadii D z u k / (2 * n)) →
      (z + ζ • u j) + ∑ k : Fin n, ξ k • u k ∈ D := by
    intro ξ hξ
    have hsingle : ∑ k : Fin n, (Pi.single j ζ : Fin n → ℂ) k • u k = ζ • u j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        simp [Pi.single_eq_of_ne hbj]
      · intro h
        exact absurd (Finset.mem_univ j) h
    have e : (z + ζ • u j) + ∑ k : Fin n, ξ k • u k =
        z + ∑ k : Fin n, (ξ k + (Pi.single j ζ : Fin n → ℂ) k) • u k := by
      simp_rw [add_smul]
      rw [Finset.sum_add_distrib, hsingle]
      abel
    rw [e]
    apply hdiam
    have hsingle' : ∑ k : Fin n, ‖(Pi.single j ζ : Fin n → ℂ) k‖ / minimalBasisRadii D z u k =
        ‖ζ‖ / minimalBasisRadii D z u j := by
      rw [Finset.sum_eq_single j]
      · simp
      · intro b _ hbj
        simp [Pi.single_eq_of_ne hbj]
      · intro h
        exact absurd (Finset.mem_univ j) h
    have hA : ∑ k : Fin n, ‖ξ k‖ / minimalBasisRadii D z u k ≤ 1 / 2 := by
      calc ∑ k : Fin n, ‖ξ k‖ / minimalBasisRadii D z u k
          ≤ ∑ _k : Fin n, 1 / (2 * (n : ℝ)) := by
            refine Finset.sum_le_sum fun k _ => ?_
            rw [div_le_iff₀ (hτ k)]
            exact (hξ k).le.trans_eq (by ring)
        _ = 1 / 2 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp
    have hB : ‖ζ‖ / minimalBasisRadii D z u j < 1 / 2 := by
      rw [div_lt_iff₀ (hτ j)]
      calc ‖ζ‖ < minimalBasisRadii D z u j / (2 * n) := hζ
        _ ≤ minimalBasisRadii D z u j / 2 := by
            apply div_le_div_of_nonneg_left (hτ j).le (by norm_num) (by linarith)
        _ = 1 / 2 * minimalBasisRadii D z u j := by ring
    calc ∑ k : Fin n, ‖ξ k + (Pi.single j ζ : Fin n → ℂ) k‖ / minimalBasisRadii D z u k
        ≤ ∑ k : Fin n, (‖ξ k‖ / minimalBasisRadii D z u k +
            ‖(Pi.single j ζ : Fin n → ℂ) k‖ / minimalBasisRadii D z u k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [← add_div]
          exact div_le_div_of_nonneg_right (norm_add_le _ _) (hτ k).le
      _ = ∑ k : Fin n, ‖ξ k‖ / minimalBasisRadii D z u k + ‖ζ‖ / minimalBasisRadii D z u j := by
          rw [Finset.sum_add_distrib, hsingle']
      _ < 1 := by linarith
  have hs : ∀ k : Fin n, 0 < minimalBasisRadii D z u k / (2 * n) := fun k =>
    div_pos (hτ k) (by positivity)
  have hx : z + ζ • u j ∈ D := by
    have := hpoly 0 (fun k => by simpa using hs k)
    simpa using this
  have hK := bergmanKernelDiag_le_of_polydisc_subset (D := D) (x := z + ζ • u j) hu.1
    (s := fun k => minimalBasisRadii D z u k / (2 * n)) hs hpoly
  have hle : ‖f (z + ζ • u j)‖ ^ 2 ≤ bergmanKernelDiag D (z + ζ • u j) :=
    le_csSup (bergmanKernelDiag_bddAbove_of_isOpen hD hx) ⟨f, hfd, hf2, hfi, rfl⟩
  refine ⟨hx, hle.trans (hK.trans_eq ?_)⟩
  have hrpow : ∀ k : Fin n, (minimalBasisRadii D z u k) ^ (-2 : ℝ) =
      ((minimalBasisRadii D z u k) ^ 2)⁻¹ := fun k => by
    rw [Real.rpow_neg (hτ k).le, Real.rpow_two]
  simp_rw [hrpow]
  rw [← Finset.prod_inv_distrib]
  have hconst : (4 * (n : ℝ) ^ 2 / Real.pi) ^ n = ∏ _k : Fin n, (4 * (n : ℝ) ^ 2 / Real.pi) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hconst, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h1 := (hτ k).ne'
  have h2 := Real.pi_ne_zero
  field_simp
  norm_num

end CConvexGromov.Paper
