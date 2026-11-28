import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Four-term inequality for an almost ultrametric kernel (Lemma 18.22.23)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- A symmetric kernel with `min (h x y, h y z) - c ≤ h x z` satisfies the four-term inequality with `2 c`. -/
theorem lem_18_22_23 {α : Type*} (S : Set α) (h : α → α → ℝ) (c : ℝ)
    (hsymm : ∀ x ∈ S, ∀ y ∈ S, h x y = h y x)
    (hult : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, min (h x y) (h y z) - c ≤ h x z) :
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ w ∈ S,
      min (h x z + h y w) (h y z + h x w) - 2 * c ≤ h x y + h z w := by
  intro x hx y hy z hz w hw
  have h1 := hult x hx z hz y hy
  have h2 := hult x hx w hw y hy
  have h3 := hult z hz x hx w hw
  have h4 := hult z hz y hy w hw
  rw [hsymm z hz y hy] at h1 h4
  rw [hsymm w hw y hy] at h2
  rw [hsymm z hz x hx] at h3
  simp only [min_def] at h1 h2 h3 h4 ⊢
  split_ifs at h1 h2 h3 h4 ⊢ <;> linarith

end CConvexGromov.Paper
