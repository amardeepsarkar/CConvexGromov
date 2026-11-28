import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_1

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Horizontal length above height m (Lemma 18.22.9)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The horizontal length of a collar curve staying above height `m` is at least `C⁻¹` times the level-`m` distance of the base points of its endpoints. -/
theorem lem_18_22_9 (hc : CollarHyp M H c₀ C₀ C lam) {x y : Cn n × ℝ} {σ : ℝ → Cn n × ℝ}
    (hσ : IsAdmissibleCurve (M ×ˢ Set.Ici (0 : ℝ)) x y σ)
    {m : ℝ} (hm : 0 ≤ m) (hlow : ∀ u ∈ Set.Icc (0 : ℝ) 1, m ≤ (σ u).2) :
    ENNReal.ofReal (C⁻¹ * levelDist M H m x.1 y.1) ≤
      ∫⁻ u in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (H (σ u).2 (σ u).1 (deriv (fun u => (σ u).1) u)) := by
  obtain ⟨⟨K, hK⟩, h0, h1, hmem⟩ := hσ
  have hα : LipschitzWith K (fun u => (σ u).1) := LipschitzWith.of_dist_le_mul fun a b =>
    (le_max_left _ _).trans (by rw [← Prod.dist_eq]; exact hK.dist_le_mul a b)
  have hadm : IsAdmissibleCurve M x.1 y.1 (fun u => (σ u).1) :=
    ⟨⟨K, hα⟩, by simp [h0], by simp [h1], fun u hu => (hmem u hu).1⟩
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hc.one_le_C
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1, H m (σ u).1 (deriv (fun u => (σ u).1) u) ≤
      C * H (σ u).2 (σ u).1 (deriv (fun u => (σ u).1) u) := by
    intro u hu
    have hHnn : 0 ≤ H (σ u).2 (σ u).1 (deriv (fun u => (σ u).1) u) :=
      (mul_nonneg (div_nonneg hc.c₀_pos.le hCpos.le) (norm_nonneg _)).trans
        ((lem_18_22_1 hc).1 _ (hmem u hu).2 _ (hmem u hu).1 _)
    have h2 := hc.expand m (σ u).2 hm (hlow u hu) (σ u).1 (hmem u hu).1
      (deriv (fun u => (σ u).1) u)
    have he : Real.exp (-lam * ((σ u).2 - m)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have e : -lam * ((σ u).2 - m) = -(lam * ((σ u).2 - m)) := by ring
      rw [e]
      linarith [mul_nonneg hc.lam_pos.le (sub_nonneg.mpr (hlow u hu))]
    calc H m (σ u).1 (deriv (fun u => (σ u).1) u)
        ≤ C * Real.exp (-lam * ((σ u).2 - m)) * H (σ u).2 (σ u).1 (deriv (fun u => (σ u).1) u) := h2
      _ ≤ C * 1 * H (σ u).2 (σ u).1 (deriv (fun u => (σ u).1) u) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hCpos.le) hHnn
      _ = C * H (σ u).2 (σ u).1 (deriv (fun u => (σ u).1) u) := by ring
  have hlen : gaugeLength (H m) (fun u => (σ u).1) ≤ ENNReal.ofReal C *
      ∫⁻ u in Icc (0 : ℝ) 1,
        ENNReal.ofReal (H (σ u).2 (σ u).1 (deriv (fun u => (σ u).1) u)) := by
    unfold gaugeLength
    rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine MeasureTheory.lintegral_mono_ae ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
      (Filter.Eventually.of_forall fun u hu => ?_))
    rw [← ENNReal.ofReal_mul hCpos.le]
    exact ENNReal.ofReal_le_ofReal (hpt u hu)
  have hd : ENNReal.ofReal (levelDist M H m x.1 y.1) ≤ gaugeLength (H m) (fun u => (σ u).1) := by
    unfold levelDist
    rw [integratedDist_eq_toReal]
    exact ENNReal.ofReal_toReal_le.trans (integratedEdist_le_gaugeLength hadm)
  have hmul : ENNReal.ofReal C⁻¹ * ENNReal.ofReal (levelDist M H m x.1 y.1) ≤
      ENNReal.ofReal C⁻¹ * (ENNReal.ofReal C * ∫⁻ u in Icc (0 : ℝ) 1,
        ENNReal.ofReal (H (σ u).2 (σ u).1 (deriv (fun u => (σ u).1) u))) := by
    gcongr
    exact hd.trans hlen
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr hCpos.le)]
  refine hmul.trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hCpos.le), inv_mul_cancel₀ hCpos.ne',
    ENNReal.ofReal_one, one_mul]

end CConvexGromov.Paper
