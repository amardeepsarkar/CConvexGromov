import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_7
import CConvexGromov.Paper.S18.Lem_18_22_8
import CConvexGromov.Paper.S18.Lem_18_22_9

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lower bound through the minimal height (Lemma 18.22.18)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- A collar curve with minimal height `m` has length at least `(x.2 - m) + (y.2 - m) + C⁻¹ d_m(x.1, y.1)`. -/
theorem lem_18_22_18 (hc : CollarHyp M H c₀ C₀ C lam) {x y : Cn n × ℝ} {σ : ℝ → Cn n × ℝ}
    (hσ : IsAdmissibleCurve (M ×ˢ Set.Ici (0 : ℝ)) x y σ)
    {m u₀ : ℝ} (hm : 0 ≤ m) (hu₀ : u₀ ∈ Set.Icc (0 : ℝ) 1) (hmin : (σ u₀).2 = m)
    (hlow : ∀ u ∈ Set.Icc (0 : ℝ) 1, m ≤ (σ u).2) :
    ENNReal.ofReal ((x.2 - m) + (y.2 - m) + C⁻¹ * levelDist M H m x.1 y.1) ≤
      gaugeLength (collarGauge H) σ := by
  have hsplit := lem_18_22_7 hc hσ
  have hhor := lem_18_22_9 hc hσ hm hlow
  obtain ⟨⟨K, hK⟩, h0, h1, hmem⟩ := hσ
  have hτ : LipschitzWith K (fun u => (σ u).2) := LipschitzWith.of_dist_le_mul fun a b =>
    (le_max_right _ _).trans (by rw [← Prod.dist_eq]; exact hK.dist_le_mul a b)
  have hvar : ENNReal.ofReal (((σ 0).2 - (σ u₀).2) + ((σ 1).2 - (σ u₀).2)) ≤
      ∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv (fun u => (σ u).2) u| :=
    lem_18_22_8 hτ hu₀
  rw [h0, h1, hmin] at hvar
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hc.one_le_C
  have hnn1 : 0 ≤ (x.2 - m) + (y.2 - m) := by
    have a := hlow 0 ⟨le_rfl, zero_le_one⟩
    have b := hlow 1 ⟨zero_le_one, le_rfl⟩
    rw [h0] at a
    rw [h1] at b
    linarith
  have hnn2 : 0 ≤ C⁻¹ * levelDist M H m x.1 y.1 :=
    mul_nonneg (inv_nonneg.mpr hCpos.le) (integratedDist_nonneg _ _ _ _)
  rw [hsplit, ENNReal.ofReal_add hnn1 hnn2]
  exact add_le_add hvar hhor

end CConvexGromov.Paper
