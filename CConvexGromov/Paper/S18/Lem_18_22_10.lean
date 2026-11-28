import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_1
import CConvexGromov.Paper.S18.Lem_18_22_7

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Euclidean lower bounds for the collar length (Lemma 18.22.10)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The collar length of an admissible curve dominates a multiple of the Euclidean distance of its endpoints and the difference of their heights. -/
theorem lem_18_22_10 (hc : CollarHyp M H c₀ C₀ C lam) {x y : Cn n × ℝ} {σ : ℝ → Cn n × ℝ}
    (hσ : IsAdmissibleCurve (M ×ˢ Set.Ici (0 : ℝ)) x y σ) :
    ENNReal.ofReal (min 1 (c₀ / C) * ‖x - y‖) ≤ gaugeLength (collarGauge H) σ ∧
    ENNReal.ofReal |x.2 - y.2| ≤ gaugeLength (collarGauge H) σ := by
  have hsplit := lem_18_22_7 hc hσ
  obtain ⟨⟨K, hK⟩, h0, h1, hmem⟩ := hσ
  have hα : LipschitzWith K (fun u => (σ u).1) := LipschitzWith.of_dist_le_mul fun a b =>
    (le_max_left _ _).trans (by rw [← Prod.dist_eq]; exact hK.dist_le_mul a b)
  have hτ : LipschitzWith K (fun u => (σ u).2) := LipschitzWith.of_dist_le_mul fun a b =>
    (le_max_right _ _).trans (by rw [← Prod.dist_eq]; exact hK.dist_le_mul a b)
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hc.one_le_C
  have hc' : 0 ≤ c₀ / C := div_nonneg hc.c₀_pos.le hCpos.le
  have hV : ENNReal.ofReal |x.2 - y.2| ≤
      ∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv (fun u => (σ u).2) u| := by
    have h3 : ENNReal.ofReal |(σ 1).2 - (σ 0).2| ≤
        ∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv (fun u => (σ u).2) u| :=
      lipschitz_abs_sub_le_lintegral_deriv hτ
    rw [h0, h1, abs_sub_comm] at h3
    exact h3
  have hHh : ENNReal.ofReal (c₀ / C * ‖x.1 - y.1‖) ≤
      ∫⁻ u in Icc (0 : ℝ) 1,
        ENNReal.ofReal (H (σ u).2 (σ u).1 (deriv (fun u => (σ u).1) u)) := by
    have h3 := lipschitz_norm_sub_le_lintegral_deriv hα
    beta_reduce at h3
    rw [h0, h1, norm_sub_rev] at h3
    calc ENNReal.ofReal (c₀ / C * ‖x.1 - y.1‖)
        = ENNReal.ofReal (c₀ / C) * ENNReal.ofReal ‖x.1 - y.1‖ := ENNReal.ofReal_mul hc'
      _ ≤ ENNReal.ofReal (c₀ / C) *
            ∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal ‖deriv (fun u => (σ u).1) u‖ := by
          gcongr
      _ = ∫⁻ u in Icc (0 : ℝ) 1,
            ENNReal.ofReal (c₀ / C * ‖deriv (fun u => (σ u).1) u‖) := by
          rw [← MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact MeasureTheory.lintegral_congr fun u => (ENNReal.ofReal_mul hc').symm
      _ ≤ ∫⁻ u in Icc (0 : ℝ) 1,
            ENNReal.ofReal (H (σ u).2 (σ u).1 (deriv (fun u => (σ u).1) u)) :=
          MeasureTheory.lintegral_mono_ae
            ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
              (Filter.Eventually.of_forall fun u hu => ENNReal.ofReal_le_ofReal
                ((lem_18_22_1 hc).1 _ (hmem u hu).2 _ (hmem u hu).1 _)))
  rw [hsplit]
  refine ⟨?_, hV.trans le_self_add⟩
  have hnorm : min 1 (c₀ / C) * ‖x - y‖ ≤ |x.2 - y.2| + c₀ / C * ‖x.1 - y.1‖ := by
    rw [Prod.norm_def, Prod.fst_sub, Prod.snd_sub, Real.norm_eq_abs]
    rcases le_total ‖x.1 - y.1‖ |x.2 - y.2| with h | h
    · rw [max_eq_right h]
      have h5 : min 1 (c₀ / C) * |x.2 - y.2| ≤ 1 * |x.2 - y.2| :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      linarith [mul_nonneg hc' (norm_nonneg (x.1 - y.1))]
    · rw [max_eq_left h]
      have h5 : min 1 (c₀ / C) * ‖x.1 - y.1‖ ≤ c₀ / C * ‖x.1 - y.1‖ :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg _)
      linarith [abs_nonneg (x.2 - y.2)]
  calc ENNReal.ofReal (min 1 (c₀ / C) * ‖x - y‖)
      ≤ ENNReal.ofReal (|x.2 - y.2| + c₀ / C * ‖x.1 - y.1‖) := ENNReal.ofReal_le_ofReal hnorm
    _ = ENNReal.ofReal |x.2 - y.2| + ENNReal.ofReal (c₀ / C * ‖x.1 - y.1‖) :=
        ENNReal.ofReal_add (abs_nonneg _) (mul_nonneg hc' (norm_nonneg _))
    _ ≤ _ := add_le_add hV hHh

end CConvexGromov.Paper
