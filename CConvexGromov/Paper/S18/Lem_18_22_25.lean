import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Four-point inequality implies thin triangles (Lemma 18.22.25)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- In a geodesic space, Gromov's inequality at every base point implies that geodesic triangles are `4 δ`-thin. -/
theorem lem_18_22_25 {α : Type*} (S : Set α) (d : α → α → ℝ) (hg : IsGeodesicFor d S)
    (δ : ℝ) (hδ : 0 ≤ δ)
    (h4 : ∀ w ∈ S, ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S,
      min (gromovProductAt d w x y) (gromovProductAt d w y z) - δ ≤ gromovProductAt d w x z) :
    IsGromovHyperbolicFor d S := by
  have hm := hg.1
  obtain ⟨hself, hsymm, hsep, htri⟩ := hm
  refine ⟨hg, 4 * δ, by linarith, ?_⟩
  intro x hx y hy z hz γ₁ γ₂ γ₃ h1 h2 h3 t ht
  obtain ⟨h10, h11, h1m, h1i⟩ := h1
  obtain ⟨h20, h21, h2m, h2i⟩ := h2
  obtain ⟨h30, h31, h3m, h3i⟩ := h3
  have hpS : γ₁ t ∈ S := h1m t ht
  have l0 : (0 : ℝ) ∈ Icc 0 (d x y) := ⟨le_rfl, ht.1.trans ht.2⟩
  have lxy : d x y ∈ Icc 0 (d x y) := ⟨ht.1.trans ht.2, le_rfl⟩
  have dxp : d x (γ₁ t) = t := by
    have := h1i 0 l0 t ht
    rw [h10] at this
    rw [this, zero_sub, abs_neg, abs_of_nonneg ht.1]
  have dpy : d (γ₁ t) y = d x y - t := by
    have := h1i t ht (d x y) lxy
    rw [h11] at this
    rw [this, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)]
  have sxz : d z x = d x z := hsymm z hz x hx
  have syx : d y x = d x y := hsymm y hy x hx
  have szy : d z y = d y z := hsymm z hz y hy
  have t1 : d x y ≤ d x z + d z y := htri x hx z hz y hy
  rcases le_or_gt t (gromovProductAt d x y z) with hc | hc
  · right
    unfold gromovProductAt at hc
    have hs : d z x - t ∈ Icc 0 (d z x) := ⟨by linarith, by linarith [ht.1]⟩
    refine ⟨d z x - t, hs, ?_⟩
    have hp'S : γ₃ (d z x - t) ∈ S := h3m _ hs
    have lzx : d z x ∈ Icc 0 (d z x) := ⟨by linarith [ht.1, hs.1], le_rfl⟩
    have l0' : (0 : ℝ) ∈ Icc 0 (d z x) := ⟨le_rfl, lzx.1⟩
    have dxp' : d x (γ₃ (d z x - t)) = t := by
      have := h3i (d z x) lzx (d z x - t) hs
      rw [h31] at this
      rw [this, show d z x - (d z x - t) = t by ring, abs_of_nonneg ht.1]
    have dzp' : d z (γ₃ (d z x - t)) = d z x - t := by
      have := h3i 0 l0' (d z x - t) hs
      rw [h30] at this
      rw [this, zero_sub, abs_neg, abs_of_nonneg hs.1]
    have e1 := h4 x hx (γ₁ t) hpS y hy z hz
    have e2 := h4 x hx (γ₁ t) hpS z hz (γ₃ (d z x - t)) hp'S
    unfold gromovProductAt at e1 e2
    rw [dxp, dpy] at e1
    rw [dxp, dxp', dzp'] at e2
    have m1 : min ((t + d x y - (d x y - t)) / 2) ((d x y + d x z - d y z) / 2) = t := by
      rw [min_eq_left (by linarith)]; ring
    rw [m1] at e1
    rcases min_le_iff.mp (sub_le_iff_le_add.mp e2) with k | k <;> linarith
  · left
    unfold gromovProductAt at hc
    have hr : d x y - t ∈ Icc 0 (d y z) := ⟨by linarith [ht.2], by linarith⟩
    refine ⟨d x y - t, hr, ?_⟩
    have hp'S : γ₂ (d x y - t) ∈ S := h2m _ hr
    have lyz : d y z ∈ Icc 0 (d y z) := ⟨hr.1.trans hr.2, le_rfl⟩
    have l0' : (0 : ℝ) ∈ Icc 0 (d y z) := ⟨le_rfl, lyz.1⟩
    have dyp' : d y (γ₂ (d x y - t)) = d x y - t := by
      have := h2i 0 l0' (d x y - t) hr
      rw [h20] at this
      rw [this, zero_sub, abs_neg, abs_of_nonneg hr.1]
    have dzp' : d z (γ₂ (d x y - t)) = d y z - (d x y - t) := by
      have := h2i (d y z) lyz (d x y - t) hr
      rw [h21] at this
      rw [this, abs_of_nonneg (by linarith [hr.2])]
    have dyp : d y (γ₁ t) = d x y - t := by rw [hsymm y hy _ hpS, dpy]
    have dpx : d (γ₁ t) x = t := by rw [hsymm _ hpS x hx, dxp]
    have e1 := h4 y hy (γ₁ t) hpS x hx z hz
    have e2 := h4 y hy (γ₁ t) hpS z hz (γ₂ (d x y - t)) hp'S
    unfold gromovProductAt at e1 e2
    rw [dyp, dpx, syx] at e1
    rw [dyp, dyp', dzp'] at e2
    have m1 : min ((d x y - t + d x y - t) / 2) ((d x y + d y z - d x z) / 2) = d x y - t := by
      rw [min_eq_left (by linarith)]; ring
    rw [m1] at e1
    rcases min_le_iff.mp (sub_le_iff_le_add.mp e2) with k | k <;> linarith

end CConvexGromov.Paper
