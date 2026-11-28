import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_2
import CConvexGromov.Paper.S18.Lem_18_22_3
import CConvexGromov.Paper.S18.Lem_18_22_4
import CConvexGromov.Standard.WzCollar.Local

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Finite-length curves exist (Lemma 18.22.6)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- Any two points of the collar, and any two points of `M` at any level, are joined by an admissible curve of finite length. -/
theorem lem_18_22_6 (hc : CollarHyp M H c₀ C₀ C lam) :
    (∀ x ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∀ y ∈ (M ×ˢ Set.Ici (0 : ℝ)),
      ∃ σ : ℝ → Cn n × ℝ, IsAdmissibleCurve (M ×ˢ Set.Ici (0 : ℝ)) x y σ ∧
        gaugeLength (collarGauge H) σ ≠ ⊤) ∧
    (∀ h : ℝ, 0 ≤ h → ∀ p ∈ M, ∀ q ∈ M,
      ∃ α : ℝ → Cn n, IsAdmissibleCurve M p q α ∧ gaugeLength (H h) α ≠ ⊤) := by
  have part2 : ∀ h : ℝ, 0 ≤ h → ∀ p ∈ M, ∀ q ∈ M,
      ∃ α : ℝ → Cn n, IsAdmissibleCurve M p q α ∧ gaugeLength (H h) α ≠ ⊤ := by
    intro h hh p hp q hq
    obtain ⟨α, hα⟩ := lem_18_22_2 hc p hp q hq
    obtain ⟨hadm, hlen⟩ := lem_18_22_4 H hα hh
    obtain ⟨B, -, hB⟩ := lem_18_22_3 hc hadm
    refine ⟨α, hα, ?_⟩
    rw [← hlen]
    exact gaugeLength_ne_top_of_le hB
  refine ⟨?_, part2⟩
  rintro ⟨p, s⟩ ⟨hp, hs⟩ ⟨q, t⟩ ⟨hq, ht⟩
  have hs' : (0 : ℝ) ≤ s := hs
  have ht' : (0 : ℝ) ≤ t := ht
  obtain ⟨α, hα⟩ := lem_18_22_2 hc p hp q hq
  obtain ⟨hadm, -⟩ := lem_18_22_4 H hα ht'
  have hseg : IsAdmissibleCurve (M ×ˢ Set.Ici (0 : ℝ)) ((p, s) : Cn n × ℝ) (p, t)
      (segmentCurve (p, s) (p, t)) := by
    refine isAdmissibleCurve_segmentCurve fun u hu => ?_
    have key : ((p, s) : Cn n × ℝ) + u • ((p, t) - (p, s)) = (p, s + u * (t - s)) :=
      Prod.ext (by simp) (by simp)
    rw [key]
    have e : s + u * (t - s) = (1 - u) * s + u * t := by ring
    refine ⟨hp, ?_⟩
    show (0 : ℝ) ≤ s + u * (t - s)
    rw [e]
    exact add_nonneg (mul_nonneg (by linarith [hu.2]) hs') (mul_nonneg hu.1 ht')
  have hcat := hseg.concat hadm
  obtain ⟨B, -, hB⟩ := lem_18_22_3 hc hcat
  exact ⟨_, hcat, gaugeLength_ne_top_of_le hB⟩

end CConvexGromov.Paper
