import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Gauge bounds (Lemma 18.22.1)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- Lower bound `H t p v ≥ (c₀ / C) ‖v‖` at every height and, for each `T`, an upper bound `H t p v ≤ A ‖v‖` for `t ∈ [0, T]`. -/
theorem lem_18_22_1 (hc : CollarHyp M H c₀ C₀ C lam) :
    (∀ t : ℝ, 0 ≤ t → ∀ p ∈ M, ∀ v : Cn n, c₀ / C * ‖v‖ ≤ H t p v) ∧
    ∀ T : ℝ, ∃ A : ℝ, 0 ≤ A ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ p ∈ M, ∀ v : Cn n,
      H t p v ≤ A * ‖v‖ := by
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hc.one_le_C
  have hlow : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ M, ∀ v : Cn n, c₀ / C * ‖v‖ ≤ H t p v := by
    intro t ht p hp v
    have h1 := hc.expand 0 t le_rfl ht p hp v
    have h2 := (hc.bound₀ p hp v).1
    have he : 0 < Real.exp (-lam * (t - 0)) := Real.exp_pos _
    have he1 : Real.exp (-lam * (t - 0)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have : -lam * (t - 0) = -(lam * t) := by ring
      rw [this]
      linarith [mul_nonneg hc.lam_pos.le ht]
    have hn : 0 ≤ c₀ * ‖v‖ := mul_nonneg hc.c₀_pos.le (norm_nonneg _)
    have hH : 0 ≤ H t p v := by
      by_contra hneg
      push_neg at hneg
      have : C * Real.exp (-lam * (t - 0)) * H t p v < 0 :=
        mul_neg_of_pos_of_neg (mul_pos hCpos he) hneg
      linarith
    have h3 : C * Real.exp (-lam * (t - 0)) * H t p v ≤ C * H t p v := by
      have h4 : C * Real.exp (-lam * (t - 0)) ≤ C * 1 := mul_le_mul_of_nonneg_left he1 hCpos.le
      calc C * Real.exp (-lam * (t - 0)) * H t p v ≤ C * 1 * H t p v :=
            mul_le_mul_of_nonneg_right h4 hH
        _ = C * H t p v := by ring
    rw [div_mul_eq_mul_div, div_le_iff₀ hCpos]
    linarith
  refine ⟨hlow, fun T => ?_⟩
  have hK : IsCompact (Icc (0 : ℝ) T ×ˢ M ×ˢ Metric.sphere (0 : Cn n) 1) :=
    isCompact_Icc.prod (hc.isCompact.prod (isCompact_sphere 0 1))
  have hsub : Icc (0 : ℝ) T ×ˢ M ×ˢ Metric.sphere (0 : Cn n) 1 ⊆
      Ici (0 : ℝ) ×ˢ M ×ˢ (univ : Set (Cn n)) :=
    fun x hx => ⟨hx.1.1, hx.2.1, mem_univ _⟩
  obtain ⟨A, hA⟩ := hK.exists_bound_of_continuousOn (hc.cont.mono hsub)
  refine ⟨max A 0, le_max_right _ _, fun t ht p hp v => ?_⟩
  by_cases hv : v = 0
  · have h0 : H t p 0 = 0 := by simpa using hc.hom t ht.1 p hp 0 0
    rw [hv, h0, norm_zero, mul_zero]
  · have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
    obtain ⟨u, hu1, hvu⟩ : ∃ u : Cn n, ‖u‖ = 1 ∧ ((‖v‖ : ℝ) : ℂ) • u = v := by
      refine ⟨(‖v‖⁻¹ : ℝ) • v, ?_, ?_⟩
      · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hvn.le), inv_mul_cancel₀ hvn.ne']
      · rw [Complex.coe_smul, smul_smul, mul_inv_cancel₀ hvn.ne', one_smul]
    have hb : H t p u ≤ A :=
      le_trans (le_abs_self _) (hA (t, p, u) ⟨ht, hp, mem_sphere_zero_iff_norm.mpr hu1⟩)
    have hH : H t p v = ‖v‖ * H t p u := by
      have h5 := hc.hom t ht.1 p hp ‖v‖ u
      rw [hvu, abs_of_nonneg hvn.le] at h5
      exact h5
    rw [hH]
    calc ‖v‖ * H t p u ≤ ‖v‖ * max A 0 :=
          mul_le_mul_of_nonneg_left (hb.trans (le_max_left _ _)) hvn.le
      _ = max A 0 * ‖v‖ := mul_comm _ _

end CConvexGromov.Paper
