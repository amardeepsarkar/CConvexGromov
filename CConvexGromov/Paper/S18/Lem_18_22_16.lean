import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_6
import CConvexGromov.Paper.S18.Lem_18_22_15
import CConvexGromov.Standard.WzCollar.Local

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The level-0 diameter is finite (Lemma 18.22.16)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The level-`0` distance is bounded on `M`. -/
theorem lem_18_22_16 (hc : CollarHyp M H c₀ C₀ C lam) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p ∈ M, ∀ q ∈ M, levelDist M H 0 p q ≤ D := by
  obtain ⟨δ, hδ, K, hK, hlip⟩ := hc.lip
  obtain ⟨hsymm, htri, -⟩ := lem_18_22_15 hc
  have hloc : ∀ a ∈ M, ∀ b ∈ M, ‖a - b‖ < δ →
      levelDist M H 0 a b ≤ |C₀| * (K * ‖a - b‖) := by
    intro a ha b hb hab
    obtain ⟨β, hβ, hlen⟩ := exists_short_curve (G := H 0) (abs_nonneg C₀) hK hlip
      (fun p hp v => ((hc.bound₀ p hp v).2).trans
        (mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _))) ha hb hab
    exact integratedDist_le_of_isAdmissibleCurve hβ
      (mul_nonneg (abs_nonneg _) (mul_nonneg hK (norm_nonneg _))) hlen
  obtain ⟨p₀, hp₀⟩ := hc.isConnected.nonempty
  have hcont : ContinuousOn (fun q => levelDist M H 0 p₀ q) M := by
    rw [Metric.continuousOn_iff]
    intro b hb ε hε
    have hAK : 0 < |C₀| * K + 1 := by nlinarith [mul_nonneg (abs_nonneg C₀) hK]
    refine ⟨min δ (ε / (|C₀| * K + 1)), lt_min hδ (div_pos hε hAK), fun a ha hab => ?_⟩
    have hab1 : ‖a - b‖ < δ := by
      rw [← dist_eq_norm]
      exact hab.trans_le (min_le_left _ _)
    have hab2 : ‖a - b‖ < ε / (|C₀| * K + 1) := by
      rw [← dist_eq_norm]
      exact hab.trans_le (min_le_right _ _)
    have h1 := hloc a ha b hb hab1
    have h2 := htri 0 le_rfl p₀ hp₀ a ha b hb
    have h3 := htri 0 le_rfl p₀ hp₀ b hb a ha
    rw [hsymm 0 le_rfl b a] at h3
    have h4 : |C₀| * (K * ‖a - b‖) < ε := by
      have h5 := (lt_div_iff₀ hAK).mp hab2
      nlinarith [norm_nonneg (a - b), mul_nonneg (abs_nonneg C₀) hK,
        mul_nonneg (mul_nonneg (abs_nonneg C₀) hK) (norm_nonneg (a - b))]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  obtain ⟨D, hD⟩ := hc.isCompact.exists_bound_of_continuousOn hcont
  refine ⟨2 * D, ?_, fun p hp q hq => ?_⟩
  · have h1 := (norm_nonneg _).trans (hD p₀ hp₀)
    linarith
  · have h1 := htri 0 le_rfl p hp p₀ hp₀ q hq
    rw [hsymm 0 le_rfl p p₀] at h1
    have h2 : levelDist M H 0 p₀ p ≤ D := (le_abs_self _).trans (hD p hp)
    have h3 : levelDist M H 0 p₀ q ≤ D := (le_abs_self _).trans (hD q hq)
    linarith

end CConvexGromov.Paper
