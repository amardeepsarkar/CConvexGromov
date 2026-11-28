import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Horizontal lift of a base curve (Lemma 18.22.4)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The lift of an admissible curve of `M` to height `h ≥ 0` is admissible in the collar and has collar length equal to the `H h`-length. -/
theorem lem_18_22_4 (H : ℝ → Cn n → Cn n → ℝ) {p q : Cn n} {α : ℝ → Cn n}
    (hα : IsAdmissibleCurve M p q α) {h : ℝ} (hh : 0 ≤ h) :
    IsAdmissibleCurve (M ×ˢ Set.Ici (0 : ℝ)) (p, h) (q, h) (fun u => (α u, h)) ∧
    gaugeLength (collarGauge H) (fun u => (α u, h)) = gaugeLength (H h) α := by
  obtain ⟨⟨K, hK⟩, h0, h1, hmem⟩ := hα
  refine ⟨⟨⟨K, ?_⟩, by simp [h0], by simp [h1], fun u hu => ⟨hmem u hu, hh⟩⟩, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun a b => ?_
    rw [Prod.dist_eq]
    simp only [dist_self]
    exact max_le (hK.dist_le_mul a b) (by positivity)
  · unfold gaugeLength
    refine MeasureTheory.lintegral_congr fun u => ?_
    have hd : deriv (fun u => (α u, h)) u = (deriv α u, 0) := by
      by_cases hdα : DifferentiableAt ℝ α u
      · exact (hdα.hasDerivAt.prodMk (hasDerivAt_const u h)).deriv
      · have hn : ¬ DifferentiableAt ℝ (fun u => (α u, h)) u := fun hc => hdα hc.fst
        rw [deriv_zero_of_not_differentiableAt hn, deriv_zero_of_not_differentiableAt hdα]
        rfl
    simp only [hd, collarGauge, abs_zero, zero_add]

end CConvexGromov.Paper
