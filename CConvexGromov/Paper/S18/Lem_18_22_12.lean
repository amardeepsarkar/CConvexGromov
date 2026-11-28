import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_1
import CConvexGromov.Paper.S18.Lem_18_22_4
import CConvexGromov.Paper.S18.Lem_18_22_5
import CConvexGromov.Paper.S18.Lem_18_22_6
import CConvexGromov.Paper.S18.Lem_18_22_11
import CConvexGromov.Standard.WzCollar.Local

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Local upper bound for the collar distance (Lemma 18.22.12)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- Near every point the collar distance is bounded by a multiple of the product distance. -/
theorem lem_18_22_12 (hc : CollarHyp M H c₀ C₀ C lam) :
    ∀ x ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∃ δ > 0, ∃ A > 0, ∀ y ∈ (M ×ˢ Set.Ici (0 : ℝ)),
      dist x y < δ → collarDist M H x y ≤ A * dist x y := by
  obtain ⟨δ, hδ, K, hK, hlip⟩ := hc.lip
  obtain ⟨hm, -, -⟩ := lem_18_22_11 hc
  rintro ⟨p, s⟩ ⟨hp, hs⟩
  have hs' : (0 : ℝ) ≤ s := hs
  obtain ⟨A, hA0, hA⟩ := (lem_18_22_1 hc).2 s
  refine ⟨δ, hδ, A * K + 1, by nlinarith [mul_nonneg hA0 hK], ?_⟩
  rintro ⟨q, t⟩ ⟨hq, ht⟩ hd
  have ht' : (0 : ℝ) ≤ t := ht
  have hpq' : dist p q ≤ dist ((p, s) : Cn n × ℝ) (q, t) := le_max_left _ _
  have hst' : dist s t ≤ dist ((p, s) : Cn n × ℝ) (q, t) := le_max_right _ _
  have hpq : ‖p - q‖ < δ := by
    rw [← dist_eq_norm]
    exact hpq'.trans_lt hd
  obtain ⟨β, hβ, hlen⟩ := exists_short_curve hA0 hK hlip
    (fun p' hp' v => hA s ⟨hs', le_rfl⟩ p' hp' v) hp hq hpq
  obtain ⟨hadm, hlen'⟩ := lem_18_22_4 H hβ hs'
  have h1 : collarDist M H (p, s) (q, s) ≤ A * (K * ‖p - q‖) :=
    integratedDist_le_of_isAdmissibleCurve hadm
      (mul_nonneg hA0 (mul_nonneg hK (norm_nonneg _))) (by rw [hlen']; exact hlen)
  have h2 := lem_18_22_5 hc q hq s t hs' ht'
  have h3 := hm.triangle (x := ((p, s) : Cn n × ℝ)) (y := (q, s)) (z := (q, t))
    ⟨hp, hs⟩ ⟨hq, hs⟩ ⟨hq, ht⟩
  rw [← dist_eq_norm] at h1
  rw [← Real.dist_eq] at h2
  have h4 : A * (K * dist p q) ≤ A * (K * dist ((p, s) : Cn n × ℝ) (q, t)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpq' hK) hA0
  calc collarDist M H (p, s) (q, t)
      ≤ A * (K * dist ((p, s) : Cn n × ℝ) (q, t)) + dist ((p, s) : Cn n × ℝ) (q, t) := by
        linarith
    _ = (A * K + 1) * dist ((p, s) : Cn n × ℝ) (q, t) := by ring

end CConvexGromov.Paper
