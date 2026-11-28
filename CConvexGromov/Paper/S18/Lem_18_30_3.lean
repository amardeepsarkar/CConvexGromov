import CConvexGromov.Paper.S18.Lem_18_30_2
import CConvexGromov.Standard.BergmanReproducing.SeveralComplex

/-!
# Lemma 18.30.3 (`lem:R-bm-cauchy`): anisotropic Cauchy estimate at the centre

For `f` in the unit ball of `A²(D)`, the one-variable Cauchy estimate on the discs
`z + ζ u_j`, `|ζ| < τ_j / (2n)`, and Lemma 18.30.2 give
`|df(z) v| ≤ 4 n M ∑_j |⟨u_j,v⟩| / τ_j` with `M² = (4n²/π)ⁿ ∏ τ_k⁻²`.
-/

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped InnerProductSpace

/-- `[lem:R-bm-cauchy]` Cauchy estimate for the derivative at `z` of a function of the unit ball of
the Bergman space, in terms of the minimal-basis gauge. -/
theorem lem_18_30_3 {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)} (hb : Bornology.IsBounded D)
    (hc : IsCConvex D) {z : Cn n} (hz : z ∈ D) {u : Fin n → Cn n}
    (hu : IsMinimalBasisAt D z u) {f : Cn n → ℂ} (hfd : DifferentiableOn ℂ f D)
    (hf2 : MemLp f 2 (volume.restrict D)) (hfi : (∫ x in D, ‖f x‖ ^ 2) ≤ 1) (v : Cn n) :
    ‖fderiv ℂ f z v‖ ≤
      4 * n * Real.sqrt ((4 * (n : ℝ) ^ 2 / Real.pi) ^ n *
        ∏ k : Fin n, (minimalBasisRadii D z u k) ^ (-2 : ℝ)) *
        (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) := by
  have hD : IsOpen D := hc.1.1
  have hτ := minimalBasisRadii_pos hn hD hb hz hu
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set M : ℝ := Real.sqrt ((4 * (n : ℝ) ^ 2 / Real.pi) ^ n *
    ∏ k : Fin n, (minimalBasisRadii D z u k) ^ (-2 : ℝ)) with hM
  have hdir : ∀ j : Fin n, ‖fderiv ℂ f z (u j)‖ ≤ 4 * n * M / minimalBasisRadii D z u j := by
    intro j
    have hR : 0 < minimalBasisRadii D z u j / (2 * n) := div_pos (hτ j) (by positivity)
    have hmem : ∀ ζ ∈ Metric.ball (0 : ℂ) (minimalBasisRadii D z u j / (2 * n)),
        z + ζ • u j ∈ D ∧ ‖f (z + ζ • u j)‖ ^ 2 ≤ (4 * (n : ℝ) ^ 2 / Real.pi) ^ n *
          ∏ k : Fin n, (minimalBasisRadii D z u k) ^ (-2 : ℝ) := fun ζ hζ =>
      lem_18_30_2 hn hb hc hz hu hfd hf2 hfi j (mem_ball_zero_iff.mp hζ)
    have hgd : DifferentiableOn ℂ (fun ζ : ℂ => f (z + ζ • u j))
        (Metric.ball (0 : ℂ) (minimalBasisRadii D z u j / (2 * n))) := by
      intro ζ hζ
      have hfz : DifferentiableAt ℂ f (z + ζ • u j) :=
        (hfd _ (hmem ζ hζ).1).differentiableAt (hD.mem_nhds (hmem ζ hζ).1)
      have hin : DifferentiableAt ℂ (fun ζ : ℂ => z + ζ • u j) ζ :=
        (differentiableAt_id.smul_const (u j)).const_add z
      exact (hfz.comp ζ hin).differentiableWithinAt
    have hgM : ∀ ζ ∈ Metric.ball (0 : ℂ) (minimalBasisRadii D z u j / (2 * n)),
        ‖f (z + ζ • u j)‖ ≤ M := fun ζ hζ => Real.le_sqrt_of_sq_le (hmem ζ hζ).2
    have hC := Standard.BergmanReproducing.norm_fderiv_le_of_norm_le hR hgd hgM
    have hchain : fderiv ℂ (fun ζ : ℂ => f (z + ζ • u j)) 0 1 = fderiv ℂ f z (u j) := by
      have hfz : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • u j) := by
        simpa using ((hfd z hz).differentiableAt (hD.mem_nhds hz)).hasFDerivAt
      have hin : HasFDerivAt (fun ζ : ℂ => z + ζ • u j)
          ((ContinuousLinearMap.id ℂ ℂ).smulRight (u j)) 0 :=
        ((hasFDerivAt_id (0 : ℂ)).smul_const (u j)).const_add z
      have h := (hfz.comp 0 hin).fderiv
      have e : (fun ζ : ℂ => f (z + ζ • u j)) = f ∘ fun ζ : ℂ => z + ζ • u j := rfl
      rw [e, h]
      simp
    calc ‖fderiv ℂ f z (u j)‖ = ‖fderiv ℂ (fun ζ : ℂ => f (z + ζ • u j)) 0 1‖ := by rw [hchain]
      _ ≤ ‖fderiv ℂ (fun ζ : ℂ => f (z + ζ • u j)) 0‖ * ‖(1 : ℂ)‖ :=
          ContinuousLinearMap.le_opNorm _ _
      _ = ‖fderiv ℂ (fun ζ : ℂ => f (z + ζ • u j)) 0‖ := by rw [norm_one, mul_one]
      _ ≤ 2 * M / (minimalBasisRadii D z u j / (2 * n)) := hC
      _ = 4 * n * M / minimalBasisRadii D z u j := by
          have h1 := (hτ j).ne'
          field_simp
          ring
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let bas := basisOfOrthonormalOfCardEqFinrank hu.1 (by simp [Cn])
  let b : OrthonormalBasis (Fin n) ℂ (Cn n) :=
    bas.toOrthonormalBasis (by simpa [bas] using hu.1)
  have hv_repr : v = ∑ j : Fin n, ⟪u j, v⟫_ℂ • u j := by
    simpa [b, bas] using (b.sum_repr' v).symm
  have hM0 : 0 ≤ M := Real.sqrt_nonneg _
  calc ‖fderiv ℂ f z v‖ = ‖∑ j : Fin n, ⟪u j, v⟫_ℂ • fderiv ℂ f z (u j)‖ := by
        conv_lhs => rw [hv_repr]
        rw [map_sum]
        simp_rw [map_smul]
    _ ≤ ∑ j : Fin n, ‖⟪u j, v⟫_ℂ • fderiv ℂ f z (u j)‖ := norm_sum_le _ _
    _ ≤ ∑ j : Fin n, 4 * n * M * (‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [norm_smul]
        calc ‖⟪u j, v⟫_ℂ‖ * ‖fderiv ℂ f z (u j)‖
            ≤ ‖⟪u j, v⟫_ℂ‖ * (4 * n * M / minimalBasisRadii D z u j) :=
              mul_le_mul_of_nonneg_left (hdir j) (norm_nonneg _)
          _ = 4 * n * M * (‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) := by ring
    _ = 4 * n * M * (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) := by
        rw [Finset.mul_sum]

end CConvexGromov.Paper
