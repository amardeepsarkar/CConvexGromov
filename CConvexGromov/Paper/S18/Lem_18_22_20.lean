import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_17
import CConvexGromov.Paper.S18.Lem_18_22_19

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Distance formula, upper half (Lemma 18.22.20)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The collar distance is at most `x.2 + y.2 - 2 h_*(x, y) + C * B`. -/
theorem lem_18_22_20 (hc : CollarHyp M H c₀ C₀ C lam) {B : ℝ}
    (hB : ∀ p ∈ M, ∀ q ∈ M, levelDist M H 0 p q ≤ B) :
    ∀ x ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∀ y ∈ (M ×ˢ Set.Ici (0 : ℝ)),
      collarDist M H x y ≤ x.2 + y.2 - 2 * bridgeHeight M H B x y + C * B := by
  intro x hx y hy
  obtain ⟨h0, hle, -, hbelow, -⟩ := lem_18_22_19 hc hB x hx y hy
  have hup := lem_18_22_17 hc x hx y hy
  have hx2 : (0 : ℝ) ≤ x.2 := hx.2
  have hy2 : (0 : ℝ) ≤ y.2 := hy.2
  have hB0 : 0 ≤ B := (integratedDist_nonneg _ _ _ _).trans (hB x.1 hx.1 y.1 hy.1)
  have hCB : B ≤ C * B := by nlinarith [hc.one_le_C]
  have hminx : min x.2 y.2 ≤ x.2 := min_le_left _ _
  have hminy : min x.2 y.2 ≤ y.2 := min_le_right _ _
  have key : ∀ h : ℝ, 0 ≤ h → h < bridgeHeight M H B x y →
      collarDist M H x y ≤ x.2 + y.2 - 2 * h + C * B := by
    intro h hh hlt
    have h1 := hup h hh
    have h2 := hbelow h hh hlt
    rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at h1
    linarith
  rcases eq_or_lt_of_le h0 with heq | hpos
  · have h1 := hup 0 le_rfl
    have h2 := hB x.1 hx.1 y.1 hy.1
    rw [sub_zero, sub_zero, abs_of_nonneg hx2, abs_of_nonneg hy2] at h1
    rw [← heq]
    linarith
  · by_contra hcon
    push_neg at hcon
    have h5 := key (max 0 (bridgeHeight M H B x y -
        (collarDist M H x y - (x.2 + y.2 - 2 * bridgeHeight M H B x y + C * B)) / 4))
      (le_max_left _ _) (max_lt hpos (by linarith))
    rcases le_total 0 (bridgeHeight M H B x y -
        (collarDist M H x y - (x.2 + y.2 - 2 * bridgeHeight M H B x y + C * B)) / 4) with h | h
    · rw [max_eq_right h] at h5
      linarith
    · rw [max_eq_left h] at h5
      linarith

end CConvexGromov.Paper
