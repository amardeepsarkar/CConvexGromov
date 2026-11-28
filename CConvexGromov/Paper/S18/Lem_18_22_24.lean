import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_11
import CConvexGromov.Paper.S18.Lem_18_22_16
import CConvexGromov.Paper.S18.Lem_18_22_20
import CConvexGromov.Paper.S18.Lem_18_22_21
import CConvexGromov.Paper.S18.Lem_18_22_22
import CConvexGromov.Paper.S18.Lem_18_22_23

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Gromov's inequality at every base point (Lemma 18.22.24)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- Gromov's four-point inequality for the collar distance, at every base point. -/
theorem lem_18_22_24 (hc : CollarHyp M H c₀ C₀ C lam) :
    ∃ δ : ℝ, 0 ≤ δ ∧ ∀ w ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∀ x ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∀ y ∈ (M ×ˢ Set.Ici (0 : ℝ)),
      ∀ z ∈ (M ×ˢ Set.Ici (0 : ℝ)),
        min (gromovProductAt (collarDist M H) w x y) (gromovProductAt (collarDist M H) w y z) - δ ≤
          gromovProductAt (collarDist M H) w x z := by
  obtain ⟨D, hD0, hD⟩ := lem_18_22_16 hc
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = max D 1 := ⟨_, rfl⟩
  have hBpos : 0 < B := by
    rw [hBdef]
    exact lt_of_lt_of_le one_pos (le_max_right _ _)
  have hB : ∀ p ∈ M, ∀ q ∈ M, levelDist M H 0 p q ≤ B := fun p hp q hq =>
    (hD p hp q hq).trans (by rw [hBdef]; exact le_max_left _ _)
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hc.one_le_C
  have hlam : 0 < lam := hc.lam_pos
  have hup := lem_18_22_20 hc hB
  have hlo := lem_18_22_21 hc hB hBpos
  have hult := lem_18_22_22 hc hB hBpos
  have hsym : ∀ x ∈ M ×ˢ Set.Ici (0 : ℝ), ∀ y ∈ M ×ˢ Set.Ici (0 : ℝ),
      bridgeHeight M H B x y = bridgeHeight M H B y x := fun x hx y hy =>
    (lem_18_22_19 hc hB x hx y hy).2.2.1
  have h4 := lem_18_22_23 (M ×ˢ Set.Ici (0 : ℝ)) (bridgeHeight M H B)
    (1 + lam⁻¹ * Real.log (2 * C ^ 2)) hsym hult
  have hlog : 0 ≤ Real.log (2 * C ^ 2) := Real.log_nonneg (by nlinarith [hc.one_le_C])
  have hc1 : 0 ≤ 1 + lam⁻¹ * Real.log (2 * C ^ 2) := by
    have h2 := mul_nonneg (inv_nonneg.mpr hlam.le) hlog
    linarith
  obtain ⟨K₀, hK₀⟩ : ∃ K₀ : ℝ,
      K₀ = max (C * B) (2 * C ^ 2 * Real.exp lam / (B * lam ^ 2)) := ⟨_, rfl⟩
  have hK1 : C * B ≤ K₀ := by rw [hK₀]; exact le_max_left _ _
  have hK2 : 2 * C ^ 2 * Real.exp lam / (B * lam ^ 2) ≤ K₀ := by
    rw [hK₀]; exact le_max_right _ _
  have hK₀nn : 0 ≤ K₀ := (mul_nonneg hCpos.le hBpos.le).trans hK1
  have key : ∀ a ∈ M ×ˢ Set.Ici (0 : ℝ), ∀ b ∈ M ×ˢ Set.Ici (0 : ℝ),
      collarDist M H a b ≤ a.2 + b.2 - 2 * bridgeHeight M H B a b + K₀ ∧
      a.2 + b.2 - 2 * bridgeHeight M H B a b - K₀ ≤ collarDist M H a b := by
    intro a ha b hb
    have h1 := hup a ha b hb
    have h2 := hlo a ha b hb
    constructor <;> linarith
  refine ⟨3 * K₀ + 2 * (1 + lam⁻¹ * Real.log (2 * C ^ 2)), by linarith, ?_⟩
  intro w hw x hx y hy z hz
  have e := h4 x hx z hz y hy w hw
  rw [hsym z hz w hw, hsym z hz y hy, hsym x hx w hw, hsym y hy w hw] at e
  obtain ⟨a1, b1⟩ := key w hw x hx
  obtain ⟨a2, b2⟩ := key w hw y hy
  obtain ⟨a3, b3⟩ := key w hw z hz
  obtain ⟨a4, b4⟩ := key x hx y hy
  obtain ⟨a5, b5⟩ := key y hy z hz
  obtain ⟨a6, b6⟩ := key x hx z hz
  unfold gromovProductAt
  rcases min_le_iff.mp (sub_le_iff_le_add.mp e) with e' | e'
  · refine (sub_le_sub_right (min_le_left _ _) _).trans ?_
    linarith
  · refine (sub_le_sub_right (min_le_right _ _) _).trans ?_
    linarith

end CConvexGromov.Paper
