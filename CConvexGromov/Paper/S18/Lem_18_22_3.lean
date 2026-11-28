import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_1

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The collar gauge is bounded along an admissible curve (Lemma 18.22.3)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- Along an admissible curve of the collar the integrand of the collar length is bounded. -/
theorem lem_18_22_3 (hc : CollarHyp M H c₀ C₀ C lam) {x y : Cn n × ℝ} {σ : ℝ → Cn n × ℝ}
    (hσ : IsAdmissibleCurve (M ×ˢ Set.Ici (0 : ℝ)) x y σ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ Set.Icc (0 : ℝ) 1, collarGauge H (σ u) (deriv σ u) ≤ B := by
  obtain ⟨⟨K, hK⟩, -, -, hmem⟩ := hσ
  have hbdd : BddAbove ((fun u => (σ u).2) '' Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image (continuous_snd.comp hK.continuous)).bddAbove
  obtain ⟨T, hT⟩ := hbdd
  obtain ⟨A, hA0, hA⟩ := (lem_18_22_1 hc).2 T
  refine ⟨K + A * K, add_nonneg K.coe_nonneg (mul_nonneg hA0 K.coe_nonneg), fun u hu => ?_⟩
  have hd := norm_deriv_le_of_lipschitz hK u
  have h1 : |(deriv σ u).2| ≤ K :=
    (by simpa [Real.norm_eq_abs] using norm_snd_le (deriv σ u) :
      |(deriv σ u).2| ≤ ‖deriv σ u‖).trans hd
  have h2 : ‖(deriv σ u).1‖ ≤ K := (norm_fst_le _).trans hd
  have h3 := hA (σ u).2 ⟨(hmem u hu).2, hT ⟨u, hu, rfl⟩⟩ (σ u).1 (hmem u hu).1 (deriv σ u).1
  unfold collarGauge
  linarith [mul_le_mul_of_nonneg_left h2 hA0]

end CConvexGromov.Paper
