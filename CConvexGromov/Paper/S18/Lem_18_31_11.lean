import CConvexGromov.Paper.S18.Lem_18_31_4
import CConvexGromov.Paper.S18.Lem_18_31_6
import CConvexGromov.Paper.S18.Lem_18_31_7
import CConvexGromov.Paper.S18.Lem_18_31_8
import CConvexGromov.Paper.S18.Lem_18_31_9

/-!
# Lemma 18.31.11 (`lem:R-levi`)

The Levi form of `log K_D` is the Bergman metric.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Filter Topology
open CConvexGromov.Standard.BergmanReproducing
open scoped InnerProductSpace

set_option maxHeartbeats 1000000 in
/-- [lem:R-levi] On a bounded open set, the Levi form of `log K_D` at `z` in the direction `v`
equals `bergmanMetricSq D z v`. -/
theorem lem_18_31_11 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {z : Cn n} (hz : z ∈ D) (v : Cn n) :
    leviFormVec (fun w => Real.log (bergmanKernelDiag D w)) z v = bergmanMetricSq D z v := by
  haveI := completeSpace_holSubmodule D hD
  have hB := lem_18_31_2 D hD
  obtain ⟨-, h6⟩ := lem_18_31_6 D hD
  obtain ⟨hk, hanti, hinner, hb2⟩ := h6 z hz
  obtain ⟨hbd, hbanti⟩ := hb2 v
  have hK := lem_18_31_4 D hD hz
  have hpos := bergmanKernelDiag_pos hD hb hz
  have hk0 : kv (volume : Measure (Cn n)) D z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hK
    norm_num at hK
    linarith
  have hκn : ‖kv (volume : Measure (Cn n)) D z‖ ≠ 0 := norm_ne_zero_iff.mpr hk0
  -- the left side
  have hsm : ContDiffAt ℝ 2 (fun w => Real.log (bergmanKernelDiag D w)) z := by
    have h := (contDiffOn_infty.mp (lem_18_31_7 D hD hb) 2).contDiffAt (hD.mem_nhds hz)
    exact_mod_cast h
  have heq : ∀ y ∈ D, (fun w => ((Real.log (bergmanKernelDiag D w) : ℝ) : ℂ)) =ᶠ[𝓝 y]
      fun w => ((Real.log (‖kv (volume : Measure (Cn n)) D w‖ ^ 2) : ℝ) : ℂ) := fun y hy => by
    filter_upwards [hD.mem_nhds hy] with w hw
    rw [lem_18_31_4 D hD hw]
  have heq2 : (fun y => wirtBar (fun w => ((Real.log (bergmanKernelDiag D w) : ℝ) : ℂ)) y v)
      =ᶠ[𝓝 z] fun y => wirtBar (fun w => ((Real.log (‖kv (volume : Measure (Cn n)) D w‖ ^ 2) : ℝ) : ℂ)) y v := by
    filter_upwards [hD.mem_nhds hz] with y hy
    unfold wirtBar
    rw [(heq y hy).fderiv_eq]
  have e1 : wirt (fun y => wirtBar (fun w => ((Real.log (bergmanKernelDiag D w) : ℝ) : ℂ)) y v)
      z v = wirt (fun y => wirtBar (fun w => ((Real.log (‖kv (volume : Measure (Cn n)) D w‖ ^ 2) : ℝ) : ℂ)) y v)
      z v := by
    unfold wirt
    rw [heq2.fderiv_eq]
  have hκ : ∀ᶠ y in 𝓝 z, HasFDerivAt (𝕜 := ℝ) (kv (volume : Measure (Cn n)) D) (dkv (volume : Measure (Cn n)) D y) y := by
    filter_upwards [hD.mem_nhds hz] with y hy using (h6 y hy).1
  have hL : leviFormVec (fun w => Real.log (bergmanKernelDiag D w)) z v =
      ‖dkv (volume : Measure (Cn n)) D z v‖ ^ 2 / ‖kv (volume : Measure (Cn n)) D z‖ ^ 2 -
        ‖⟪kv (volume : Measure (Cn n)) D z, dkv (volume : Measure (Cn n)) D z v⟫_ℂ‖ ^ 2 / (‖kv (volume : Measure (Cn n)) D z‖ ^ 2) ^ 2 := by
    rw [(lem_18_31_8 _ z v).2 hsm, e1,
      lem_18_31_9 (κ' := dkv (volume : Measure (Cn n)) D) hκ (fun y h => dkv_I_smul y h) hk0 hbd hbanti,
      re_levi_formula]
  -- the right side
  have hgreat := isGreatest_orth_sup (κ := kv (volume : Measure (Cn n)) D z) (a := dkv (volume : Measure (Cn n)) D z v) hk0
  have hM : IsGreatest {r : ℝ | ∃ f : Cn n → ℂ, DifferentiableOn ℂ f D ∧
      MemLp f 2 (volume.restrict D) ∧ (∫ x in D, ‖f x‖ ^ 2) ≤ 1 ∧ f z = 0 ∧
      r = ‖fderiv ℂ f z v‖ ^ 2 / bergmanKernelDiag D z}
      ((‖dkv (volume : Measure (Cn n)) D z v‖ ^ 2 - ‖⟪kv (volume : Measure (Cn n)) D z, dkv (volume : Measure (Cn n)) D z v⟫_ℂ‖ ^ 2 / ‖kv (volume : Measure (Cn n)) D z‖ ^ 2) /
        bergmanKernelDiag D z) := by
    constructor
    · obtain ⟨g, hg0, hg1, hgM⟩ := hgreat.1
      refine ⟨rep g, rep_differentiableOn g, rep_memLp g, ?_, ?_, ?_⟩
      · rw [← norm_sq_eq]
        exact pow_le_one₀ (norm_nonneg _) hg1
      · rw [← inner_kv hD hB hz]
        exact hg0
      · rw [hgM, ← hinner]
    · rintro _ ⟨f, hf, hm, hint, hfz, rfl⟩
      have hg1 : ‖ofFun f hf hm‖ ≤ 1 := by
        have h := norm_ofFun_sq hD hf hm
        rw [← h] at hint
        exact (sq_le_one_iff₀ (norm_nonneg _)).mp hint
      have hg0 : ⟪kv (volume : Measure (Cn n)) D z, ofFun f hf hm⟫_ℂ = 0 := by
        rw [inner_kv hD hB hz, rep_ofFun hD hf hm hz, hfz]
      have hder : fderiv ℂ f z v = ⟪dkv (volume : Measure (Cn n)) D z v, ofFun f hf hm⟫_ℂ := by
        rw [hinner]
        have he : rep (ofFun f hf hm) =ᶠ[𝓝 z] f :=
          (rep_ofFun hD hf hm).eventuallyEq_of_mem (hD.mem_nhds hz)
        rw [he.fderiv_eq]
      rw [hder]
      exact div_le_div_of_nonneg_right (hgreat.2 ⟨ofFun f hf hm, hg0, hg1, rfl⟩) hpos.le
  rw [hL]
  unfold bergmanMetricSq
  rw [hM.csSup_eq, hK]
  field_simp

end CConvexGromov.Paper

