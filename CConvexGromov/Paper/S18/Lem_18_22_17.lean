import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_4
import CConvexGromov.Paper.S18.Lem_18_22_5
import CConvexGromov.Paper.S18.Lem_18_22_6
import CConvexGromov.Paper.S18.Lem_18_22_11

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Upper bound: bridge at height h (Lemma 18.22.17)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- Going to height `h`, crossing at level `h` and coming back. -/
theorem lem_18_22_17 (hc : CollarHyp M H c₀ C₀ C lam) :
    ∀ x ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∀ y ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∀ h : ℝ, 0 ≤ h →
      collarDist M H x y ≤ |x.2 - h| + levelDist M H h x.1 y.1 + |y.2 - h| := by
  obtain ⟨hm, -, -⟩ := lem_18_22_11 hc
  rintro ⟨p, s⟩ ⟨hp, hs⟩ ⟨q, t⟩ ⟨hq, ht⟩ h hh
  have hs' : (0 : ℝ) ≤ s := hs
  have ht' : (0 : ℝ) ≤ t := ht
  have hh' : h ∈ Set.Ici (0 : ℝ) := hh
  have h1 := lem_18_22_5 hc p hp s h hs' hh
  have h3 := lem_18_22_5 hc q hq h t hh ht'
  have h2 : collarDist M H (p, h) (q, h) ≤ levelDist M H h p q := by
    obtain ⟨α₀, hα₀, hfin⟩ := (lem_18_22_6 hc).2 h hh p hp q hq
    unfold levelDist
    refine le_integratedDist_of_forall ⟨α₀, hα₀, hfin⟩ fun α hα => ?_
    obtain ⟨hadm, hlen⟩ := lem_18_22_4 H hα hh
    rw [← hlen]
    exact ENNReal.ofReal_toReal_le.trans (integratedEdist_le_gaugeLength hadm)
  have t1 := hm.triangle (x := ((p, s) : Cn n × ℝ)) (y := (p, h)) (z := (q, t))
    ⟨hp, hs⟩ ⟨hp, hh'⟩ ⟨hq, ht⟩
  have t2 := hm.triangle (x := ((p, h) : Cn n × ℝ)) (y := (q, h)) (z := (q, t))
    ⟨hp, hh'⟩ ⟨hq, hh'⟩ ⟨hq, ht⟩
  rw [abs_sub_comm h t] at h3
  show collarDist M H (p, s) (q, t) ≤ |s - h| + levelDist M H h p q + |t - h|
  linarith

end CConvexGromov.Paper
