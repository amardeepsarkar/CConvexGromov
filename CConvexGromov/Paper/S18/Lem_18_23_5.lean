import CConvexGromov.Standard.Mkh.PartAIbp

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory
open scoped ContDiff

/-- `[lem:R-weighted-ibp]` Weighted integration by parts for a weight `φ ∈ C²(ℂⁿ)`, with
`δ_j = deltaW φ j` and `e^{-φ} = wE φ`:
(i) `∫ δ_j A · conj B · e^{-φ} = -∫ A · conj(∂̄_j B) · e^{-φ}`;
(ii) `∫ ∂̄_j A · conj B · e^{-φ} = -∫ A · conj(δ_j B) · e^{-φ}`;
(iii) `δ_k ∂̄_j B - ∂̄_j δ_k B = φ_{k j̄} B`, and `conj φ_{k j̄} = φ_{j k̄}`. -/
theorem lem_18_23_5 {n : ℕ} (φ : Cn n → ℝ) (hφ : ContDiff ℝ 2 φ) :
    (∀ (A B : Cn n → ℂ) (j : Fin n), ContDiff ℝ 1 A → ContDiff ℝ 1 B → HasCompactSupport B →
      (∫ x, deltaW φ j A x * star (B x) * wE φ x) =
        -∫ x, A x * star (dbarPartial j B x) * wE φ x) ∧
    (∀ (A B : Cn n → ℂ) (j : Fin n), ContDiff ℝ 1 A → ContDiff ℝ 1 B → HasCompactSupport A →
      (∫ x, dbarPartial j A x * star (B x) * wE φ x) =
        -∫ x, A x * star (deltaW φ j B x) * wE φ x) ∧
    (∀ (B : Cn n → ℂ) (j k : Fin n) (x : Cn n), ContDiff ℝ 2 B →
      deltaW φ k (dbarPartial j B) x - dbarPartial j (deltaW φ k B) x = ddbarTest φ k j x * B x) ∧
    (∀ (j k : Fin n) (x : Cn n), star (ddbarTest φ k j x) = ddbarTest φ j k x) := by
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by norm_num)
  exact ⟨fun A B j hA hB hBc => integral_deltaW_mul_star hφ1 hA hB hBc j,
    fun A B j hA hB hAc => integral_dbarPartial_mul_star hφ1 hA hB hAc j,
    fun B j k x hB => deltaW_dbarPartial_sub φ hφ B hB j k x,
    fun j k x => star_ddbarTest φ hφ k j x⟩

end CConvexGromov.Paper
