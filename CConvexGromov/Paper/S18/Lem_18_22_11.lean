import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_6
import CConvexGromov.Paper.S18.Lem_18_22_10

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The collar distance is a metric (Lemma 18.22.11)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The collar distance is a metric on the collar, bounded below by a multiple of the norm and by the difference of heights. -/
theorem lem_18_22_11 (hc : CollarHyp M H c₀ C₀ C lam) :
    IsMetricOn (collarDist M H) (M ×ˢ Set.Ici (0 : ℝ)) ∧
    (∀ x ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∀ y ∈ (M ×ˢ Set.Ici (0 : ℝ)),
      min 1 (c₀ / C) * ‖x - y‖ ≤ collarDist M H x y) ∧
    (∀ x ∈ (M ×ˢ Set.Ici (0 : ℝ)), ∀ y ∈ (M ×ˢ Set.Ici (0 : ℝ)), |x.2 - y.2| ≤ collarDist M H x y) := by
  have hreach := (lem_18_22_6 hc).1
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hc.one_le_C
  have hF0 : ∀ z ∈ M ×ˢ Set.Ici (0 : ℝ), collarGauge H z 0 ≤ 0 := by
    intro z hz
    have h := hc.hom z.2 hz.2 z.1 hz.1 0 0
    simp at h
    simp [collarGauge, h]
  have hFs : ∀ z ∈ M ×ˢ Set.Ici (0 : ℝ), ∀ v : Cn n × ℝ,
      collarGauge H z (-v) = collarGauge H z v := by
    intro z hz v
    have h := hc.hom z.2 hz.2 z.1 hz.1 (-1) v.1
    simp at h
    simp [collarGauge, h]
  have hFh : ∀ z ∈ M ×ˢ Set.Ici (0 : ℝ), ∀ v : Cn n × ℝ,
      collarGauge H z ((2 : ℝ) • v) ≤ 2 * collarGauge H z v := by
    intro z hz v
    have h := hc.hom z.2 hz.2 z.1 hz.1 2 v.1
    rw [Complex.coe_smul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
    simp only [collarGauge, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hlb1 : ∀ x ∈ M ×ˢ Set.Ici (0 : ℝ), ∀ y ∈ M ×ˢ Set.Ici (0 : ℝ),
      min 1 (c₀ / C) * ‖x - y‖ ≤ collarDist M H x y := fun x hx y hy =>
    le_integratedDist_of_forall (hreach x hx y hy) fun σ hσ => (lem_18_22_10 hc hσ).1
  have hlb2 : ∀ x ∈ M ×ˢ Set.Ici (0 : ℝ), ∀ y ∈ M ×ˢ Set.Ici (0 : ℝ),
      |x.2 - y.2| ≤ collarDist M H x y := fun x hx y hy =>
    le_integratedDist_of_forall (hreach x hx y hy) fun σ hσ => (lem_18_22_10 hc hσ).2
  refine ⟨isMetricOn_integratedDist hF0 hFs hFh hreach ?_, hlb1, hlb2⟩
  intro x hx y hy hxy
  have h := hlb1 x hx y hy
  rw [show collarDist M H x y = 0 from hxy] at h
  have hpos : 0 < min 1 (c₀ / C) := lt_min one_pos (div_pos hc.c₀_pos hCpos)
  have h6 : ‖x - y‖ ≤ 0 :=
    le_of_mul_le_mul_left (a := min 1 (c₀ / C)) (by rw [mul_zero]; exact h) hpos
  exact sub_eq_zero.mp (norm_le_zero_iff.mp h6)

end CConvexGromov.Paper
