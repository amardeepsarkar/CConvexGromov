import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_6

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Level distances (Lemma 18.22.15)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The level distances are symmetric, satisfy the triangle inequality on `M`, and are almost monotone in the height. -/
theorem lem_18_22_15 (hc : CollarHyp M H c₀ C₀ C lam) :
    (∀ h : ℝ, 0 ≤ h → ∀ p q : Cn n, levelDist M H h p q = levelDist M H h q p) ∧
    (∀ h : ℝ, 0 ≤ h → ∀ p ∈ M, ∀ q ∈ M, ∀ r ∈ M,
      levelDist M H h p r ≤ levelDist M H h p q + levelDist M H h q r) ∧
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ p ∈ M, ∀ q ∈ M,
      levelDist M H s p q ≤ C * Real.exp (-lam * (t - s)) * levelDist M H t p q) := by
  refine ⟨fun h hh p q => ?_, fun h hh p hp q hq r hr => ?_, fun s t hs hst p hp q hq => ?_⟩
  · unfold levelDist
    exact integratedDist_symm (fun z hz v => by simpa using hc.hom h hh z hz (-1) v) p q
  · unfold levelDist
    refine integratedDist_triangle (fun w hw v => ?_) ((lem_18_22_6 hc).2 h hh p hp q hq)
      ((lem_18_22_6 hc).2 h hh q hq r hr)
    have h2 := hc.hom h hh w hw 2 v
    rw [Complex.coe_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
    exact h2.le
  · unfold levelDist
    have ht : 0 ≤ t := hs.trans hst
    have hc0 : 0 ≤ C * Real.exp (-lam * (t - s)) :=
      mul_nonneg (zero_le_one.trans hc.one_le_C) (Real.exp_pos _).le
    obtain ⟨α, hα, hfin⟩ := (lem_18_22_6 hc).2 t ht p hp q hq
    have h1 : integratedDist M (H s) p q ≤
        integratedDist M (fun z v => C * Real.exp (-lam * (t - s)) * H t z v) p q :=
      integratedDist_mono (fun z hz v => hc.expand s t hs hst z hz v)
        ⟨α, hα, by
          rw [gaugeLength_const_mul hc0]
          exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin⟩
    rwa [integratedDist_const_mul hc0] at h1

end CConvexGromov.Paper
