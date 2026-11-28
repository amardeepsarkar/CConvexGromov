import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Standard.KohnNirenberg.K55Wedge
import CConvexGromov.Paper.S18.Lem_18_27_54

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Existence of `R₂ = (S^{(2)}_δ)ᵗ`, node 18.27.55 transpose)

`S^{(2)}_δ Θ := T̃^t_cl(δ̃_S Θ) − δ̃_S(Θ'(Θ))` is not a Lean definition; its transpose is stated
existentially. The pairing identity (i) is written in the form consumed by node 61, step (4):
`pair1 z (T̃^t_cl(δ̃_S Θ)) = pair1 z (δ̃_S Θ'(Θ)) + pair2 (R₂ z) Θ`, which is v2's
`pair1 z (T̃^t_cl(δ̃_S Θ) − δ̃_S Θ'(Θ)) = pair2 (R₂ z) Θ` after `integral_sub` in each component.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal SchwartzMap

/-- `pair1` is additive in its Schwartz argument. -/
theorem k55_pair1_add {n : ℕ} (z : L2Form n 1) (f g : Fin n → 𝓢(Cn n, ℂ)) :
    pair1 z (fun k => ⇑((f + g) k)) = pair1 z (fun k => ⇑(f k)) + pair1 z (fun k => ⇑(g k)) := by
  unfold pair1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_add (k2b_integrable_l2Fn_mul_schwartz _ _)
    (k2b_integrable_l2Fn_mul_schwartz _ _)]
  congr 1
  funext x
  rw [← mul_add]
  rfl

/-- `[lem:K2-S2]` There is `C ≥ 0` (independent of `δ`) such that for every `δ > 0` there is
`R₂ : L2Form n 1 →L[ℂ] L2Form n 2` (depending on `δ`) with
(i) `pair1 z (T̃^t_cl (δ̃_S Θ)) = pair1 z (δ̃_S (Θ'(Θ))) + pair2 (R₂ z) Θ` for all `z ∈ L2Form n 1` and
antisymmetric Schwartz 2-forms `Θ`;
(ii) `ofReal ‖R₂ z‖² ≤ ofReal C · tanNormSqForm e s z` for all `z`. -/
theorem lem_18_27_55 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ R₂ : L2Form n 1 →L[ℂ] L2Form n 2,
      -- (i)
      (∀ (z : L2Form n 1) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)), (∀ j k, Θ k j = -Θ j k) →
        pair1 z (fun k => ⇑(k2TtCl S s δ (deltaTildeYS S Θ) k)) =
          pair1 z (fun k => ⇑(deltaTildeYS S (k2ThetaPrimeS S s δ Θ) k)) +
            pair2 (R₂ z) (fun j k => ⇑(Θ j k))) ∧
      -- (ii)
      (∀ z : L2Form n 1,
        ENNReal.ofReal (‖R₂ z‖ ^ 2) ≤ ENNReal.ofReal C * tanNormSqForm S.e s z) := by
  obtain ⟨C, hC, h⟩ := k55_assemble S (fun δ k i l => k55TE S s δ k i l - k55TW S s δ k i l)
    (fun k i l => k55Adm_sub (k55TE_adm S hs0 hs1 k i l) (k55TW_adm S hs0 hs1 k i l))
  refine ⟨C, hC, fun δ hδ => ?_⟩
  obtain ⟨R₂, hpair, hbd⟩ := h δ hδ
  refine ⟨R₂, fun z Θ hΘ => ?_, hbd⟩
  have hid : k2TtCl S s δ (deltaTildeYS S Θ) = deltaTildeYS S (k2ThetaPrimeS S s δ Θ) +
      fun k => ∑ i, ∑ l, (k55TE S s δ k i l - k55TW S s δ k i l) (Θ i l) := by
    rw [← sub_eq_iff_eq_add', lem_18_27_54 S hs0 hs1 hδ Θ hΘ]
    funext k
    rw [Pi.sub_apply, k55TE_expand, k55TW_expand S hs0 hs1 hδ Θ hΘ, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    rfl
  have hp := hpair z Θ hΘ
  beta_reduce at hp
  rw [hid, k55_pair1_add]
  beta_reduce
  rw [hp]

end CConvexGromov.Paper
