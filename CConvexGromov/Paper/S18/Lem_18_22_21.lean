import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_6
import CConvexGromov.Paper.S18.Lem_18_22_15
import CConvexGromov.Paper.S18.Lem_18_22_18
import CConvexGromov.Paper.S18.Lem_18_22_19
import Mathlib.Analysis.SpecialFunctions.Exponential

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Distance formula, lower half (Lemma 18.22.21)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The collar distance is at least `x.2 + y.2 - 2 h_*(x, y) - 2 C² e^lam / (B lam²)`. -/
theorem lem_18_22_21 (hc : CollarHyp M H c₀ C₀ C lam) {B : ℝ}
    (hB : ∀ p ∈ M, ∀ q ∈ M, levelDist M H 0 p q ≤ B) (hBpos : 0 < B) :
    ∀ x ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∀ y ∈ (M ×ˢ Set.Ici (0 : ℝ)),
      x.2 + y.2 - 2 * bridgeHeight M H B x y - 2 * C ^ 2 * Real.exp lam / (B * lam ^ 2) ≤
        collarDist M H x y := by
  obtain ⟨-, -, hmono⟩ := lem_18_22_15 hc
  intro x hx y hy
  obtain ⟨hbh0, hbhle, -, -, habove⟩ := lem_18_22_19 hc hB x hx y hy
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hc.one_le_C
  have hC0 : C ≠ 0 := hCpos.ne'
  have hlam : 0 < lam := hc.lam_pos
  refine le_integratedDist_of_forall ((lem_18_22_6 hc).1 x hx y hy) fun σ hσ => ?_
  have hσ' := hσ
  obtain ⟨⟨K, hK⟩, h0, h1, hmem⟩ := hσ
  obtain ⟨u₀, hu₀, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one)
    (continuous_snd.comp hK.continuous).continuousOn
  obtain ⟨m, hmdef⟩ : ∃ m : ℝ, (σ u₀).2 = m := ⟨_, rfl⟩
  have hm0 : 0 ≤ m := hmdef ▸ (hmem u₀ hu₀).2
  have hlow : ∀ u ∈ Icc (0 : ℝ) 1, m ≤ (σ u).2 := fun u hu =>
    hmdef ▸ isMinOn_iff.mp hmin u hu
  have hlb := lem_18_22_18 hc hσ' hm0 hu₀ hmdef hlow
  refine le_trans (ENNReal.ofReal_le_ofReal ?_) hlb
  have hLnn : 0 ≤ levelDist M H m x.1 y.1 := integratedDist_nonneg _ _ _ _
  have hmx : m ≤ x.2 := by
    have h2 := hlow 0 ⟨le_rfl, zero_le_one⟩
    rwa [h0] at h2
  have hmy : m ≤ y.2 := by
    have h2 := hlow 1 ⟨zero_le_one, le_rfl⟩
    rwa [h1] at h2
  have hK₁0 : 0 ≤ 2 * C ^ 2 * Real.exp lam / (B * lam ^ 2) := by positivity
  have hCL : 0 ≤ C⁻¹ * levelDist M H m x.1 y.1 := mul_nonneg (inv_nonneg.mpr hCpos.le) hLnn
  rcases le_or_gt m (bridgeHeight M H B x y) with hle | hgt
  · linarith
  · obtain ⟨s, hs⟩ : ∃ s : ℝ, s = m - bridgeHeight M H B x y := ⟨_, rfl⟩
    have hs0 : 0 < s := by linarith
    have hh'gt : bridgeHeight M H B x y < min m (bridgeHeight M H B x y + 1) :=
      lt_min hgt (by linarith)
    have hh'le : min m (bridgeHeight M H B x y + 1) ≤ m := min_le_left _ _
    have hB' := habove _ hh'gt (hh'le.trans (le_min hmx hmy))
    have hmo := hmono _ m (hbh0.trans hh'gt.le) hh'le x.1 hx.1 y.1 hy.1
    have he : Real.exp (lam * (s - 1)) * B ≤ C * levelDist M H m x.1 y.1 := by
      have h2 : B ≤ C * Real.exp (-lam * (m - min m (bridgeHeight M H B x y + 1))) *
          levelDist M H m x.1 y.1 := hB'.le.trans hmo
      have h3 : Real.exp (lam * (s - 1)) *
          Real.exp (-lam * (m - min m (bridgeHeight M H B x y + 1))) ≤ 1 := by
        rw [← Real.exp_add, Real.exp_le_one_iff]
        have h4 : s - 1 ≤ m - min m (bridgeHeight M H B x y + 1) := by
          have h5 := min_le_right m (bridgeHeight M H B x y + 1)
          linarith
        nlinarith
      calc Real.exp (lam * (s - 1)) * B
          ≤ Real.exp (lam * (s - 1)) *
              (C * Real.exp (-lam * (m - min m (bridgeHeight M H B x y + 1))) *
                levelDist M H m x.1 y.1) :=
            mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
        _ = (Real.exp (lam * (s - 1)) *
              Real.exp (-lam * (m - min m (bridgeHeight M H B x y + 1)))) *
              (C * levelDist M H m x.1 y.1) := by ring
        _ ≤ 1 * (C * levelDist M H m x.1 y.1) :=
            mul_le_mul_of_nonneg_right h3 (mul_nonneg hCpos.le hLnn)
        _ = C * levelDist M H m x.1 y.1 := one_mul _
    have hexp : Real.exp (lam * (s - 1)) = Real.exp (lam * s) * Real.exp (-lam) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hq : (lam * s) ^ 2 / 2 ≤ Real.exp (lam * s) := by
      have h2 := Real.quadratic_le_exp_of_nonneg (x := lam * s) (mul_pos hlam hs0).le
      nlinarith [mul_pos hlam hs0]
    have hEE : Real.exp lam * Real.exp (-lam) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    obtain ⟨a, ha⟩ : ∃ a : ℝ, a = B * Real.exp (-lam) * C⁻¹ ^ 2 := ⟨_, rfl⟩
    have ha0 : 0 < a := by
      rw [ha]
      exact mul_pos (mul_pos hBpos (Real.exp_pos _)) (pow_pos (inv_pos.mpr hCpos) 2)
    have h5 : a * Real.exp (lam * s) ≤ C⁻¹ * levelDist M H m x.1 y.1 := by
      have h6 : a * Real.exp (lam * s) = C⁻¹ * (C⁻¹ * (Real.exp (lam * (s - 1)) * B)) := by
        rw [hexp, ha]
        ring
      rw [h6]
      exact mul_le_mul_of_nonneg_left (by rw [inv_mul_le_iff₀ hCpos]; exact he)
        (inv_nonneg.mpr hCpos.le)
    obtain ⟨w, hw⟩ : ∃ w : ℝ, w = a * lam ^ 2 := ⟨_, rfl⟩
    have hw0 : 0 < w := by
      rw [hw]
      exact mul_pos ha0 (pow_pos hlam 2)
    have hKw : 2 * C ^ 2 * Real.exp lam / (B * lam ^ 2) * w = 2 := by
      rw [hw, ha]
      have hCC : C * C⁻¹ = 1 := mul_inv_cancel₀ hC0
      rw [div_mul_eq_mul_div, div_eq_iff (mul_pos hBpos (pow_pos hlam 2)).ne']
      linear_combination (2 * B * lam ^ 2 * (C * C⁻¹) ^ 2) * hEE +
        (2 * B * lam ^ 2 * (C * C⁻¹ + 1)) * hCC
    have h7 : 0 ≤ w * s ^ 2 / 2 - 2 * s + 2 * C ^ 2 * Real.exp lam / (B * lam ^ 2) := by
      have e : (w * s ^ 2 / 2 - 2 * s + 2 * C ^ 2 * Real.exp lam / (B * lam ^ 2)) * (2 * w) =
          (w * s - 2) ^ 2 := by
        linear_combination (2 : ℝ) * hKw
      have h8 : 0 ≤ (w * s ^ 2 / 2 - 2 * s + 2 * C ^ 2 * Real.exp lam / (B * lam ^ 2)) *
          (2 * w) := by
        rw [e]
        exact sq_nonneg _
      exact (mul_nonneg_iff_of_pos_right (by linarith : (0 : ℝ) < 2 * w)).mp h8
    have h9 : w * s ^ 2 / 2 ≤ a * Real.exp (lam * s) := by
      have h10 : a * ((lam * s) ^ 2 / 2) ≤ a * Real.exp (lam * s) :=
        mul_le_mul_of_nonneg_left hq ha0.le
      have h11 : w * s ^ 2 / 2 = a * ((lam * s) ^ 2 / 2) := by
        rw [hw]
        ring
      linarith
    linarith

end CConvexGromov.Paper
