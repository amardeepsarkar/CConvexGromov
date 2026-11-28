import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_15

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Basic properties of the bridge height (Lemma 18.22.19)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The bridge height lies in `[0, min (x.2, y.2)]`, is symmetric, the level distance is at most `C * B` below it and larger than `B` above it. -/
theorem lem_18_22_19 (hc : CollarHyp M H c₀ C₀ C lam) {B : ℝ}
    (hB : ∀ p ∈ M, ∀ q ∈ M, levelDist M H 0 p q ≤ B) :
    ∀ x ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∀ y ∈ (M ×ˢ Set.Ici (0 : ℝ)),
      0 ≤ bridgeHeight M H B x y ∧ bridgeHeight M H B x y ≤ min x.2 y.2 ∧
      bridgeHeight M H B x y = bridgeHeight M H B y x ∧
      (∀ h : ℝ, 0 ≤ h → h < bridgeHeight M H B x y → levelDist M H h x.1 y.1 ≤ C * B) ∧
      (∀ h : ℝ, bridgeHeight M H B x y < h → h ≤ min x.2 y.2 →
        B < levelDist M H h x.1 y.1) := by
  obtain ⟨hsymm, -, hmono⟩ := lem_18_22_15 hc
  rintro x ⟨hx1, hx2⟩ y ⟨hy1, hy2⟩
  have hx2' : (0 : ℝ) ≤ x.2 := hx2
  have hy2' : (0 : ℝ) ≤ y.2 := hy2
  have hmin0 : 0 ≤ min x.2 y.2 := le_min hx2' hy2'
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hc.one_le_C
  have hLnn : ∀ h : ℝ, 0 ≤ levelDist M H h x.1 y.1 := fun h => integratedDist_nonneg _ _ _ _
  have hB0 : 0 ≤ B := (hLnn 0).trans (hB _ hx1 _ hy1)
  have h0S : (0 : ℝ) ∈ {h : ℝ | 0 ≤ h ∧ h ≤ min x.2 y.2 ∧ levelDist M H h x.1 y.1 ≤ B} :=
    ⟨le_rfl, hmin0, hB _ hx1 _ hy1⟩
  have hbdd : BddAbove {h : ℝ | 0 ≤ h ∧ h ≤ min x.2 y.2 ∧ levelDist M H h x.1 y.1 ≤ B} :=
    ⟨min x.2 y.2, fun h hh => hh.2.1⟩
  have hdef : bridgeHeight M H B x y =
      sSup {h : ℝ | 0 ≤ h ∧ h ≤ min x.2 y.2 ∧ levelDist M H h x.1 y.1 ≤ B} := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hdef]
    exact le_csSup hbdd h0S
  · rw [hdef]
    exact csSup_le ⟨0, h0S⟩ fun h hh => hh.2.1
  · unfold bridgeHeight
    congr 1
    ext h
    constructor
    · rintro ⟨a, b, c⟩
      refine ⟨a, by rwa [min_comm], ?_⟩
      rw [hsymm h a y.1 x.1]
      exact c
    · rintro ⟨a, b, c⟩
      refine ⟨a, by rwa [min_comm], ?_⟩
      rw [hsymm h a x.1 y.1]
      exact c
  · intro h hh0 hlt
    rw [hdef] at hlt
    obtain ⟨h1, h1S, hlt1⟩ := exists_lt_of_lt_csSup ⟨0, h0S⟩ hlt
    have h2 := hmono h h1 hh0 hlt1.le x.1 hx1 y.1 hy1
    have he1 : Real.exp (-lam * (h1 - h)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have e : -lam * (h1 - h) = -(lam * (h1 - h)) := by ring
      rw [e]
      linarith [mul_nonneg hc.lam_pos.le (sub_nonneg.mpr hlt1.le)]
    calc levelDist M H h x.1 y.1
        ≤ C * Real.exp (-lam * (h1 - h)) * levelDist M H h1 x.1 y.1 := h2
      _ ≤ C * 1 * B :=
          mul_le_mul (mul_le_mul_of_nonneg_left he1 hCpos.le) h1S.2.2 (hLnn h1)
            (by linarith)
      _ = C * B := by ring
  · intro h hlt hle
    by_contra hcon
    push_neg at hcon
    rw [hdef] at hlt
    have h0h : 0 ≤ h := (le_csSup hbdd h0S).trans hlt.le
    have hmem : h ∈ {h : ℝ | 0 ≤ h ∧ h ≤ min x.2 y.2 ∧ levelDist M H h x.1 y.1 ≤ B} :=
      ⟨h0h, hle, hcon⟩
    exact absurd (le_csSup hbdd hmem) (not_le.mpr hlt)

end CConvexGromov.Paper
