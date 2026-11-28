import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_1
import Mathlib.Analysis.Calculus.Deriv.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Vertical and horizontal parts of the collar length (Lemma 18.22.7)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The collar length of an admissible curve is the sum of its vertical variation and its horizontal length. -/
theorem lem_18_22_7 (hc : CollarHyp M H c₀ C₀ C lam) {x y : Cn n × ℝ} {σ : ℝ → Cn n × ℝ}
    (hσ : IsAdmissibleCurve (M ×ˢ Set.Ici (0 : ℝ)) x y σ) :
    gaugeLength (collarGauge H) σ =
      (∫⁻ u in Set.Icc (0 : ℝ) 1, ENNReal.ofReal |deriv (fun u => (σ u).2) u|) +
      ∫⁻ u in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (H (σ u).2 (σ u).1 (deriv (fun u => (σ u).1) u)) := by
  obtain ⟨⟨K, hK⟩, -, -, hmem⟩ := hσ
  have hα : LipschitzWith K (fun u => (σ u).1) := LipschitzWith.of_dist_le_mul fun a b =>
    (le_max_left _ _).trans (by rw [← Prod.dist_eq]; exact hK.dist_le_mul a b)
  have hτ : LipschitzWith K (fun u => (σ u).2) := LipschitzWith.of_dist_le_mul fun a b =>
    (le_max_right _ _).trans (by rw [← Prod.dist_eq]; exact hK.dist_le_mul a b)
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hc.one_le_C
  have hHnn : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v : Cn n, 0 ≤ H (σ u).2 (σ u).1 v := fun u hu v =>
    (mul_nonneg (div_nonneg hc.c₀_pos.le hCpos.le) (norm_nonneg v)).trans
      ((lem_18_22_1 hc).1 _ (hmem u hu).2 _ (hmem u hu).1 v)
  have hae : ∀ᵐ u ∂(MeasureTheory.volume.restrict (Icc (0 : ℝ) 1)),
      ENNReal.ofReal (collarGauge H (σ u) (deriv σ u)) =
        ENNReal.ofReal |deriv (fun u => (σ u).2) u| +
          ENNReal.ofReal (H (σ u).2 (σ u).1 (deriv (fun u => (σ u).1) u)) := by
    rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
    filter_upwards [lipschitz_cn_ae_differentiableAt hα, lipschitz_ae_differentiableAt hτ]
      with u h1 h2 hu
    have hd : deriv σ u = (deriv (fun u => (σ u).1) u, deriv (fun u => (σ u).2) u) :=
      (h1.hasDerivAt.prodMk h2.hasDerivAt).deriv
    rw [hd]
    unfold collarGauge
    exact ENNReal.ofReal_add (abs_nonneg _) (hHnn u hu _)
  have hmeas : Measurable fun u => ENNReal.ofReal |deriv (fun u => (σ u).2) u| :=
    ENNReal.measurable_ofReal.comp (measurable_deriv fun u => (σ u).2).norm
  unfold gaugeLength
  rw [MeasureTheory.lintegral_congr_ae hae]
  exact MeasureTheory.lintegral_add_left hmeas _

end CConvexGromov.Paper
