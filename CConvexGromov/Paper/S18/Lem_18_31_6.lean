import CConvexGromov.Paper.S18.Lem_18_31_3
import CConvexGromov.Standard.BergmanReproducing.KernelSmooth

/-!
# Lemma 18.31.6 (`lem:R-kv-smooth`)

The kernel vector `z ↦ k_z` is real-smooth on `D` with anti-holomorphic derivative. The general
statements are in `CConvexGromov/Standard/BergmanReproducing/KernelSmooth.lean`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open CConvexGromov.Standard.BergmanReproducing
open scoped InnerProductSpace ContDiff

/-- [lem:R-kv-smooth] `z ↦ k_z` is `C^∞` on `D`; its real derivative `dk_z` is conjugate-linear,
pairs with `g` to the derivative of `g` at `z`, and is itself differentiable in `z` with
conjugate-linear derivative. -/
theorem lem_18_31_6 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D)
    [CompleteSpace (holSubmodule (volume : Measure (Cn n)) D)] :
    ContDiffOn ℝ ∞ (kv (volume : Measure (Cn n)) D) D ∧
    ∀ z ∈ D,
      HasFDerivAt (𝕜 := ℝ) (kv (volume : Measure (Cn n)) D) (dkv volume D z) z ∧
      (∀ h : Cn n, dkv (volume : Measure (Cn n)) D z (Complex.I • h) =
        -(Complex.I • dkv volume D z h)) ∧
      (∀ (h : Cn n) (g : holSubmodule (volume : Measure (Cn n)) D),
        ⟪dkv volume D z h, g⟫_ℂ = fderiv ℂ (rep g) z h) ∧
      ∀ v : Cn n,
        HasFDerivAt (𝕜 := ℝ) (fun x => dkv (volume : Measure (Cn n)) D x v) (d2kv volume D z v) z ∧
        ∀ h : Cn n, d2kv (volume : Measure (Cn n)) D z v (Complex.I • h) =
          -(Complex.I • d2kv volume D z v h) := by
  have hB := lem_18_31_2 D hD
  exact ⟨contDiffOn_kv hD hB, fun z hz => ⟨hasFDerivAt_kv hD hB hz, dkv_I_smul z,
    inner_dkv hD hB hz, fun v => ⟨hasFDerivAt_dkv_apply hD hB hz v, d2kv_I_smul z v⟩⟩⟩

end CConvexGromov.Paper

