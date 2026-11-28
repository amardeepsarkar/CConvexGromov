import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Vertical segments (Lemma 18.22.5)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- Two points on the same vertical ray are at collar distance at most the difference of heights. -/
theorem lem_18_22_5 (hc : CollarHyp M H c₀ C₀ C lam) :
    ∀ p ∈ M, ∀ s t : ℝ, 0 ≤ s → 0 ≤ t → collarDist M H (p, s) (p, t) ≤ |s - t| := by
  intro p hp s t hs ht
  have key : ∀ u : ℝ, ((p, s) : Cn n × ℝ) + u • ((p, t) - (p, s)) = (p, s + u * (t - s)) := by
    intro u
    exact Prod.ext (by simp) (by simp)
  have hnn : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 ≤ s + u * (t - s) := by
    intro u hu0 hu1
    have e : s + u * (t - s) = (1 - u) * s + u * t := by ring
    rw [e]
    exact add_nonneg (mul_nonneg (by linarith) hs) (mul_nonneg hu0 ht)
  refine integratedDist_le_of_segment (fun u hu => ?_) (abs_nonneg _) (fun u hu => ?_)
  · rw [key]
    exact ⟨hp, hnn u hu.1 hu.2⟩
  · rw [key]
    have h0 : H (s + u * (t - s)) p 0 = 0 := by
      have := hc.hom _ (hnn u hu.1.le hu.2.le) p hp 0 0
      simpa using this
    simp only [collarGauge, Prod.snd_sub, Prod.fst_sub, sub_self, h0, add_zero]
    rw [abs_sub_comm]

end CConvexGromov.Paper
