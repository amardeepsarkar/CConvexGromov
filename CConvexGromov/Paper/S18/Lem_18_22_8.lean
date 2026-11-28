import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Variation of a Lipschitz function through an intermediate point (Lemma 18.22.8)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The total variation of a Lipschitz function on `[0, 1]` is at least `(τ 0 - τ u₀) + (τ 1 - τ u₀)`. -/
theorem lem_18_22_8 {τ : ℝ → ℝ} {K : ℝ≥0} (hτ : LipschitzWith K τ) {u₀ : ℝ}
    (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) :
    ENNReal.ofReal ((τ 0 - τ u₀) + (τ 1 - τ u₀)) ≤
      ∫⁻ u in Set.Icc (0 : ℝ) 1, ENNReal.ofReal |deriv τ u| := by
  let F : ℝ → ℝ → ℝ := fun _ v => |v|
  have hF0 : ∀ z ∈ (univ : Set ℝ), F z 0 ≤ 0 := fun z _ => by simp [F]
  have hFh : ∀ z ∈ (univ : Set ℝ), ∀ r : ℝ, 0 ≤ r → ∀ v : ℝ, F z (r • v) = r * F z v :=
    fun z _ r hr v => by simp [F, abs_mul, abs_of_nonneg hr]
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, τ t ∈ (univ : Set ℝ) := fun _ _ => mem_univ _
  have hadm : IsAdmissibleCurve (univ : Set ℝ) (τ 0) (τ 1) τ := ⟨⟨K, hτ⟩, rfl, rfl, hmem⟩
  obtain ⟨⟨K1, hK1⟩, e10, e11, -⟩ := isAdmissibleCurve_subCurve hadm le_rfl hu₀.1 hu₀.2
  obtain ⟨⟨K2, hK2⟩, e20, e21, -⟩ := isAdmissibleCurve_subCurve hadm hu₀.1 hu₀.2 le_rfl
  have b1 := lipschitz_abs_sub_le_lintegral_deriv hK1
  have b2 := lipschitz_abs_sub_le_lintegral_deriv hK2
  rw [e10, e11] at b1
  rw [e20, e21] at b2
  have hadd := gaugeLength_subCurve_add hF0 hFh hmem le_rfl hu₀.1 hu₀.2 le_rfl
  have h01 := gaugeLength_subCurve_eq hF0 hFh hmem le_rfl zero_le_one le_rfl
  have b1' : ENNReal.ofReal |τ u₀ - τ 0| ≤ gaugeLength F (subCurve τ 0 u₀) := b1
  have b2' : ENNReal.ofReal |τ 1 - τ u₀| ≤ gaugeLength F (subCurve τ u₀ 1) := b2
  calc ENNReal.ofReal ((τ 0 - τ u₀) + (τ 1 - τ u₀))
      ≤ ENNReal.ofReal (|τ u₀ - τ 0| + |τ 1 - τ u₀|) := ENNReal.ofReal_le_ofReal (by
          have := neg_abs_le (τ u₀ - τ 0)
          have := le_abs_self (τ 1 - τ u₀)
          linarith)
    _ = ENNReal.ofReal |τ u₀ - τ 0| + ENNReal.ofReal |τ 1 - τ u₀| :=
          ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)
    _ ≤ gaugeLength F (subCurve τ 0 u₀) + gaugeLength F (subCurve τ u₀ 1) :=
          add_le_add b1' b2'
    _ = gaugeLength F (subCurve τ 0 1) := hadd
    _ = ∫⁻ u in Set.Icc (0 : ℝ) 1, ENNReal.ofReal |deriv τ u| := h01

end CConvexGromov.Paper
