import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves
import CConvexGromov.Paper.S18.Lem_18_22_11
import CConvexGromov.Paper.S18.Lem_18_22_12

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The collar is proper (Lemma 18.22.13)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- The collar distance induces the topology and its closed balls are compact. -/
theorem lem_18_22_13 (hc : CollarHyp M H c₀ C₀ C lam) :
    IsProperFor (collarDist M H) (M ×ˢ Set.Ici (0 : ℝ)) := by
  obtain ⟨hm, hlb1, hlb2⟩ := lem_18_22_11 hc
  have hCpos : 0 < C := lt_of_lt_of_le one_pos hc.one_le_C
  have hpos : 0 < min 1 (c₀ / C) := lt_min one_pos (div_pos hc.c₀_pos hCpos)
  have htop : InducesTopologyOn (collarDist M H) (M ×ˢ Set.Ici (0 : ℝ)) := by
    refine inducesTopologyOn_of_locallyBiLipschitz (lem_18_22_12 hc)
      fun x hx => ⟨1, one_pos, min 1 (c₀ / C), hpos, fun y hy => ?_⟩
    calc min 1 (c₀ / C) * min (dist x y) 1
        ≤ min 1 (c₀ / C) * dist x y := mul_le_mul_of_nonneg_left (min_le_left _ _) hpos.le
      _ = min 1 (c₀ / C) * ‖x - y‖ := by rw [dist_eq_norm]
      _ ≤ collarDist M H x y := hlb1 x hx y hy
  refine ⟨htop, fun x hx r => ?_⟩
  have hXclosed : IsClosed (M ×ˢ Set.Ici (0 : ℝ)) := hc.isCompact.isClosed.prod isClosed_Ici
  have hsub : {y | y ∈ M ×ˢ Set.Ici (0 : ℝ) ∧ collarDist M H x y ≤ r} ⊆
      M ×ˢ Icc (0 : ℝ) (x.2 + r) := by
    rintro y ⟨hy, hyr⟩
    refine ⟨hy.1, hy.2, ?_⟩
    have h1 := abs_le.mp ((hlb2 x hx y hy).trans hyr)
    linarith [h1.1]
  have hcompact : IsCompact (M ×ˢ Icc (0 : ℝ) (x.2 + r)) := hc.isCompact.prod isCompact_Icc
  refine hcompact.of_isClosed_subset ?_ hsub
  have hcont := continuousOn_dist_from hm htop hx
  have hset : {y | y ∈ M ×ˢ Set.Ici (0 : ℝ) ∧ collarDist M H x y ≤ r} =
      (M ×ˢ Set.Ici (0 : ℝ)) ∩ (fun y => collarDist M H x y) ⁻¹' Iic r := by
    ext y
    rfl
  rw [hset]
  exact hcont.preimage_isClosed_of_isClosed hXclosed isClosed_Iic

end CConvexGromov.Paper
