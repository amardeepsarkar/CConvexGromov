import CConvexGromov.Paper.S18.Lem_18_25_5
import CConvexGromov.Paper.S18.Lem_18_25_2
import CConvexGromov.Paper.S18.Lem_18_25_4
import CConvexGromov.Paper.S18.Thm_18_14
import CConvexGromov.Paper.S18.Thm_18_19
import CConvexGromov.Standard.NpzBergmanKernel.TestFunction

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzBergmanKernel MeasureTheory Set Metric
open scoped ENNReal

/-- `[lem:R-bk-kernel-lower]` The Bergman kernel lower bound with the explicit constant
`2304⁻ⁿ`, at one point and one minimal basis. -/
theorem lem_18_25_6 {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)} (hb : Bornology.IsBounded D)
    (hc : IsCConvex D) {z : Cn n} (hz : z ∈ D) {u : Fin n → Cn n}
    (hu : IsMinimalBasisAt D z u) :
    (1 / 2304 : ℝ) ^ n * (∏ j : Fin n, (minimalBasisRadii D z u j) ^ (-2 : ℝ)) ≤
      bergmanKernelDiag D z := by
  have hD : IsOpen D := hc.1.1
  have hsupp : HasComplexSupports D := thm_18_19 D hb hc
  have hτ := minimalBasisRadii_pos hn hD hb hz hu
  obtain ⟨L, hL1, hL2, hL3⟩ := lem_18_25_2 hn hD hb hsupp hz hu
  have hdiag : ∀ j, L j (u j) ≠ 0 := fun j =>
    norm_ne_zero_iff.mp (by rw [hL2 j]; exact (inv_pos.mpr (hτ j)).ne')
  have hL0 : ∀ j, L j ≠ 0 := fun j h0 => hdiag j (by rw [h0]; rfl)
  let G : Fin n → Set ℂ := fun j => (fun w : Cn n => L j w + (-(L j z))) '' D
  have hGmem : ∀ j, ∀ w ∈ D, L j (w - z) ∈ G j := by
    intro j w hw
    refine ⟨w, hw, ?_⟩
    simp [sub_eq_add_neg]
  have hGprop : ∀ j, IsOpen (G j) ∧ IsConnected (G j) ∧ SimplyConnectedSpace (G j) :=
    fun j => (thm_18_14 hc).1 (hL0 j) (-(L j z))
  have hGsub : ∀ j, ball (0 : ℂ) 1 ⊆ G j := by
    intro j t ht
    have hτj : 0 < minimalBasisRadii D z u j := hτ j
    have hlt : ‖t / L j (u j)‖ < dirRadius D z (u j) := by
      rw [norm_div, hL2 j, div_inv_eq_mul]
      have ht1 : ‖t‖ < 1 := mem_ball_zero_iff.mp ht
      calc ‖t‖ * minimalBasisRadii D z u j < 1 * minimalBasisRadii D z u j :=
            mul_lt_mul_of_pos_right ht1 hτj
        _ = dirRadius D z (u j) := one_mul _
    have hmem := mem_of_lt_dirRadius hlt
    rw [hu.1.1 j, Complex.ofReal_one, div_one] at hmem
    have hin := hGmem j _ hmem
    have e : L j (z + (t / L j (u j)) • u j - z) = t := by
      rw [add_sub_cancel_left, map_smul, smul_eq_mul, div_mul_cancel₀ _ (hdiag j)]
    rwa [e] at hin
  have hG1 : ∀ j, (1 : ℂ) ∉ G j := by
    rintro j ⟨w, hw, hw1⟩
    exact hL1 j w hw (by rw [map_sub, sub_eq_add_neg]; exact hw1)
  have hex : ∀ j, ∃ h : ℂ → ℂ, DifferentiableOn ℂ h (G j) ∧
      (∫⁻ ζ in G j, ENNReal.ofReal (‖h ζ‖ ^ 2)) ≤ 1 ∧ 1 / 2304 ≤ ‖h 0‖ ^ 2 := fun j =>
    lem_18_25_5 (hGprop j).1 (hGprop j).2.2 (hGsub j) (hG1 j)
  choose h hhd hhint hh0 using hex
  set c : ℝ := ∏ j, ‖L j (u j)‖ with hcdef
  have hcpos : 0 < c := Finset.prod_pos fun j _ => norm_pos_iff.mpr (hdiag j)
  set f : Cn n → ℂ := fun w => (c : ℂ) * ∏ j, h j (L j (w - z)) with hfdef
  have hfd : DifferentiableOn ℂ f D := by
    classical
    have hprodd : ∀ s : Finset (Fin n),
        DifferentiableOn ℂ (fun w => ∏ j ∈ s, h j (L j (w - z))) D := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.prod_insert ha]
        exact ((hhd a).comp
          (((L a).differentiable.comp (differentiable_id.sub_const z)).differentiableOn)
          (fun w hw => hGmem a w hw)).mul ih
    exact (hprodd Finset.univ).const_mul _
  have hfint : (∫⁻ w in D, ENNReal.ofReal (‖f w‖ ^ 2)) ≤ 1 := by
    have hpt : ∀ w, ENNReal.ofReal (‖f w‖ ^ 2) =
        ENNReal.ofReal (c ^ 2) * ENNReal.ofReal (‖∏ j, h j (L j (w - z))‖ ^ 2) := by
      intro w
      rw [← ENNReal.ofReal_mul (sq_nonneg c)]
      congr 1
      simp only [hfdef]
      rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hcpos.le]
    simp_rw [hpt]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have h5 := lem_18_25_4 hD.measurableSet z hu.1 L hL3 hdiag G (fun j => (hGprop j).1) hGmem h
      (fun j => (hhd j).continuousOn) hhint
    calc ENNReal.ofReal (c ^ 2) * ∫⁻ w in D, ENNReal.ofReal (‖∏ j, h j (L j (w - z))‖ ^ 2)
        ≤ ENNReal.ofReal (c ^ 2) * ENNReal.ofReal ((∏ j, ‖L j (u j)‖ ^ 2)⁻¹) :=
          mul_le_mul' le_rfl h5
      _ = ENNReal.ofReal (c ^ 2 * (∏ j, ‖L j (u j)‖ ^ 2)⁻¹) :=
          (ENNReal.ofReal_mul (sq_nonneg c)).symm
      _ = 1 := by
          rw [Finset.prod_pow, ← hcdef, mul_inv_cancel₀ (pow_pos hcpos 2).ne', ENNReal.ofReal_one]
  have hK := norm_sq_le_bergmanKernelDiag hD hz hfd hfint
  refine le_trans ?_ hK
  have hfz : ‖f z‖ ^ 2 = c ^ 2 * ∏ j, ‖h j 0‖ ^ 2 := by
    simp only [hfdef, sub_self, map_zero]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg hcpos.le, norm_prod,
      Finset.prod_pow]
  have hc2 : c ^ 2 = ∏ j, (minimalBasisRadii D z u j) ^ (-2 : ℝ) := by
    rw [hcdef, ← Finset.prod_pow]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hL2 j, Real.rpow_neg (hτ j).le, Real.rpow_two, inv_pow]
  have hprod : (1 / 2304 : ℝ) ^ n ≤ ∏ j, ‖h j 0‖ ^ 2 := by
    calc (1 / 2304 : ℝ) ^ n = ∏ _j : Fin n, (1 / 2304 : ℝ) := by simp
      _ ≤ ∏ j, ‖h j 0‖ ^ 2 :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun j _ => hh0 j)
  rw [hfz, ← hc2, mul_comm]
  exact mul_le_mul_of_nonneg_left hprod (sq_nonneg c)

end CConvexGromov.Paper
