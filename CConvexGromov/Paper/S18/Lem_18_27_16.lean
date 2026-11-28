import CConvexGromov.Standard.KohnNirenberg.K16Slab
import CConvexGromov.Paper.S18.Lem_18_27_15

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Tangential multipliers commute with restriction to slabs, node 18.27.16
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal

/-- `[lem:K-halfspace]` For a real unit vector `e`, `0 ≤ s ≤ 1`, `δ > 0` and a measurable
`A ⊆ ℝ`, `Λ_δ` commutes with multiplication by the indicator of the slab `{⟨y, e⟩ ∈ A}`; hence it
preserves "vanishes a.e. outside the slab", `‖Λ_δ (1_{slab} W)‖² ≤ |||W|||_s²` for every `W`, and
(letting `δ ↓ 0`, node 18.27.15) `|||1_{slab} W|||_s ≤ |||W|||_s`: the cut is in the normal variable
only, which the tangential norm does not see. (The full norm `‖1_{slab} W‖_{H^s}` is of course not
controlled.) -/
theorem lem_18_27_16 {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) {A : Set ℝ} (hA : MeasurableSet A) :
    (∀ w : L2Fn n, tanBessel e s δ (slabMul e A w) = slabMul e A (tanBessel e s δ w)) ∧
    (∀ w : L2Fn n, (w : Cn n → ℂ) =ᵐ[volume.restrict (slab e A)ᶜ] 0 →
      ((tanBessel e s δ w : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (slab e A)ᶜ] 0) ∧
    (∀ W : L2Fn n,
      ENNReal.ofReal (‖tanBessel e s δ (slabMul e A W)‖ ^ 2) ≤ tanNormSq e s W) ∧
    (∀ W : L2Fn n, tanNormSq e s (slabMul e A W) ≤ tanNormSq e s W) := by
  obtain ⟨h15, -, -, h15sup⟩ := lem_18_27_15 he hs0 hs1
  -- (a) for every `δ' > 0`: symmetry and commutation with the characters (node 18.27.15)
  have hcomm : ∀ δ' : ℝ, 0 < δ' → ∀ w : L2Fn n,
      tanBessel e s δ' (slabMul e A w) = slabMul e A (tanBessel e s δ' w) := by
    intro δ' hδ' w
    obtain ⟨-, -, hsym, -, -, -, -, -, hchar⟩ := h15 δ' hδ'
    exact commute_slabMul_of_commute_char _ e hsym hchar hA w
  -- (c) for every `δ' > 0`: `‖Λ(1_S W)‖ = ‖1_S Λ W‖ ≤ ‖Λ W‖`
  have hc : ∀ δ' : ℝ, 0 < δ' → ∀ W : L2Fn n,
      ENNReal.ofReal (‖tanBessel e s δ' (slabMul e A W)‖ ^ 2) ≤ tanNormSq e s W := by
    intro δ' hδ' W
    obtain ⟨-, -, -, -, hle, -⟩ := h15 δ' hδ'
    refine le_trans ?_ (hle W)
    rw [hcomm δ' hδ' W]
    exact ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (norm_nonneg _) (norm_slabMul_le e hA _) 2)
  refine ⟨hcomm δ hδ, ?_, hc δ hδ, ?_⟩
  · -- (b) `w = 1_S w`, so `Λ w = 1_S Λ w`
    intro w hw
    rw [← slabMul_eq_self_of_ae e hA hw, hcomm δ hδ]
    exact slabMul_ae_eq_zero_compl e hA _
  · -- (d) supremum over `δ' ∈ (0, 1]` of (c)
    intro W
    rw [h15sup (slabMul e A W)]
    exact iSup₂_le fun δ' hδ' => hc δ' hδ'.1 W

end CConvexGromov.Paper
