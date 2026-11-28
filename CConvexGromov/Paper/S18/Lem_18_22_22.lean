import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_15
import CConvexGromov.Paper.S18.Lem_18_22_19

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The bridge height is an ultrametric kernel up to a constant (Lemma 18.22.22)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The bridge height satisfies `min (h_*(x, y), h_*(y, z)) - c₁ ≤ h_*(x, z)` with `c₁ = 1 + lam⁻¹ log (2 C²)`. -/
theorem lem_18_22_22 (hc : CollarHyp M H c₀ C₀ C lam) {B : ℝ}
    (hB : ∀ p ∈ M, ∀ q ∈ M, levelDist M H 0 p q ≤ B) (hBpos : 0 < B) :
    ∀ x ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∀ y ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∀ z ∈ (M ×ˢ Set.Ici (0 : ℝ)),
      min (bridgeHeight M H B x y) (bridgeHeight M H B y z) -
          (1 + lam⁻¹ * Real.log (2 * C ^ 2)) ≤ bridgeHeight M H B x z := by
  obtain ⟨-, htri, hmono⟩ := lem_18_22_15 hc
  intro x hx y hy z hz
  obtain ⟨hxy0, hxyle, -, hxyb, -⟩ := lem_18_22_19 hc hB x hx y hy
  obtain ⟨hyz0, hyzle, -, hyzb, -⟩ := lem_18_22_19 hc hB y hy z hz
  obtain ⟨hxz0, hxzle, -, -, hxza⟩ := lem_18_22_19 hc hB x hx z hz
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hc.one_le_C
  have hC0 : C ≠ 0 := hCpos.ne'
  have hlam : 0 < lam := hc.lam_pos
  have h2C : 0 < 2 * C ^ 2 := mul_pos two_pos (pow_pos hCpos 2)
  have hlog : 0 ≤ Real.log (2 * C ^ 2) := Real.log_nonneg (by nlinarith [hc.one_le_C])
  by_contra hcon
  push_neg at hcon
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = 1 + lam⁻¹ * Real.log (2 * C ^ 2) := ⟨_, rfl⟩
  rw [← hc1] at hcon
  have hc1' : 1 ≤ c1 := by
    rw [hc1]
    have h2 := mul_nonneg (inv_nonneg.mpr hlam.le) hlog
    linarith
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = bridgeHeight M H B x z + c1 := ⟨_, rfl⟩
  have hlt1 : h < bridgeHeight M H B x y := by
    have h2 := min_le_left (bridgeHeight M H B x y) (bridgeHeight M H B y z)
    linarith
  have hlt2 : h < bridgeHeight M H B y z := by
    have h2 := min_le_right (bridgeHeight M H B x y) (bridgeHeight M H B y z)
    linarith
  have hh0 : 0 ≤ h := by linarith
  have d1 := hxyb h hh0 hlt1
  have d2 := hyzb h hh0 hlt2
  have d3 := htri h hh0 x.1 hx.1 y.1 hy.1 z.1 hz.1
  have hle_min : h ≤ min x.2 z.2 :=
    le_min (by have h2 := min_le_left x.2 y.2; linarith)
      (by have h2 := min_le_right y.2 z.2; linarith)
  have d4 := hxza (bridgeHeight M H B x z + 1) (by linarith) (by linarith)
  have d5 := hmono (bridgeHeight M H B x z + 1) h (by linarith) (by linarith)
    x.1 hx.1 z.1 hz.1
  have hexp : Real.exp (-lam * (h - (bridgeHeight M H B x z + 1))) = (2 * C ^ 2)⁻¹ := by
    have h2 : h - (bridgeHeight M H B x z + 1) = lam⁻¹ * Real.log (2 * C ^ 2) := by
      rw [hh, hc1]
      ring
    have h3 : -lam * (lam⁻¹ * Real.log (2 * C ^ 2)) = -Real.log (2 * C ^ 2) := by
      have hlne : lam ≠ 0 := hlam.ne'
      field_simp
    rw [h2, h3, Real.exp_neg, Real.exp_log h2C]
  rw [hexp] at d5
  have h6 : levelDist M H h x.1 z.1 ≤ 2 * C * B := by linarith
  have h7 : C * (2 * C ^ 2)⁻¹ * (2 * C * B) = B := by
    field_simp
  have h8 : C * (2 * C ^ 2)⁻¹ * levelDist M H h x.1 z.1 ≤ C * (2 * C ^ 2)⁻¹ * (2 * C * B) :=
    mul_le_mul_of_nonneg_left h6 (mul_nonneg hCpos.le (inv_nonneg.mpr h2C.le))
  linarith

end CConvexGromov.Paper
