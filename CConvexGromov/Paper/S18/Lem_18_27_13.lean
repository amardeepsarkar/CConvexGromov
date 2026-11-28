import CConvexGromov.Standard.KohnNirenberg.K1Defs
import CConvexGromov.Standard.KohnNirenberg.K13Shear
import CConvexGromov.Paper.S18.Lem_18_27_11

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Invariance of `H^s` under the shear, `0 ≤ s ≤ 1`, node 18.27.13

Proof: `S.pull w = w ∘ Φ` is bounded on `H^s` for any shear data, by
`sobolevNormSqFn_pull_le` (`s = 0`: isometry; `0 < s < 1`: Gagliardo seminorm and the change of
variables `(x, y) ↦ (Φ x, Φ y)`; `s = 1`: chain rule for weak derivatives and node 9), using the
measure preservation and the Lipschitz bound of node 18.27.11. Since `S.push = S.neg.pull`, where
`S.neg` is the shear data `(e, -h)`, the same bound applies to `S.push`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal

/-- `[lem:K-shear-Hs]` For `0 ≤ s ≤ 1`, composition with the shear and with its inverse is bounded
on `H^s(ℝ²ⁿ)`: `‖C_Φ w‖²_{H^s} ≤ C ‖w‖²_{H^s}` and `‖C_Φ⁻¹ w‖²_{H^s} ≤ C ‖w‖²_{H^s}`, where
`C_Φ w = w ∘ Φ⁻¹` (`S.push`) and `C_Φ⁻¹ w = w ∘ Φ` (`S.pull`). -/
theorem lem_18_27_13 {n : ℕ} (hn : 1 ≤ n) (S : ShearData n) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : L2Fn n,
      sobolevNormSqFn s 0 (S.push w) ≤ ENNReal.ofReal C * sobolevNormSqFn s 0 w ∧
      sobolevNormSqFn s 0 (S.pull w) ≤ ENNReal.ofReal C * sobolevNormSqFn s 0 w := by
  obtain ⟨-, -, ⟨K₁, hK₁, -⟩, hmp₁, -⟩ := lem_18_27_11 S
  obtain ⟨-, -, ⟨K₂, hK₂, -⟩, hmp₂, -⟩ := lem_18_27_11 S.neg
  obtain ⟨C₁, hC₁, h₁⟩ := sobolevNormSqFn_pull_le hn S hmp₁ hK₁ hs0 hs1
  obtain ⟨C₂, hC₂, h₂⟩ := sobolevNormSqFn_pull_le hn S.neg hmp₂ hK₂ hs0 hs1
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁, fun w => ⟨?_, ?_⟩⟩
  · rw [S.push_eq_neg_pull]
    refine (h₂ w).trans ?_
    gcongr
    exact le_max_right _ _
  · refine (h₁ w).trans ?_
    gcongr
    exact le_max_left _ _

end CConvexGromov.Paper
