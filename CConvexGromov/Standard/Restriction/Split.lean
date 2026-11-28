import CConvexGromov.Standard.Restriction.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Restriction / zero extension: the Gagliardo difference inequality

For a measurable set `D` and a measurable `F`, the Gagliardo integral of `1_D F` is at most the
Gagliardo integral of `F` plus twice `∫_D |F|² W_D`, where
`W_D(x) = ∫_{x + z ∉ D} ‖z‖^{-(2n+2s)} dz`.
-/

namespace CConvexGromov.Standard.Restriction

open CConvexGromov MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- The weight `W_D(x) = ∫_{x + z ∉ D} ‖z‖^{-(2n+2s)} dz`. -/
noncomputable def Wfun (D : Set (Cn n)) (s : ℝ) (x : Cn n) : ℝ≥0∞ :=
  ∫⁻ z : Cn n, Set.indicator {z : Cn n | x + z ∉ D} (kern n s) z

/-- Step 1 of the route (as an inequality): the Gagliardo integral of the zero extension. -/
theorem gagl_indicator_le {D : Set (Cn n)} (hD : MeasurableSet D) (s : ℝ) {F : Cn n → ℂ}
    (hF : Measurable F) :
    gagl s (D.indicator F) ≤
      gagl s F + 2 * ∫⁻ x in D, ‖F x‖ₑ ^ 2 * Wfun D s x := by
  let fP : Cn n → Cn n → ℝ≥0∞ := fun x z =>
    D.indicator (fun x => ‖F x‖ₑ ^ 2) x * Set.indicator {z : Cn n | x + z ∉ D} (kern n s) z
  have hfPm : Measurable (Function.uncurry fP) := by
    have hrw : Function.uncurry fP = fun p : Cn n × Cn n =>
        D.indicator (fun x => ‖F x‖ₑ ^ 2) p.1 *
          Set.indicator {p : Cn n × Cn n | p.1 + p.2 ∉ D} (fun p => kern n s p.2) p := by
      funext p
      rfl
    rw [hrw]
    have hset : MeasurableSet {p : Cn n × Cn n | p.1 + p.2 ∉ D} :=
      (measurable_fst.add measurable_snd) hD.compl
    exact (((hF.enorm.pow_const 2).indicator hD).comp measurable_fst).mul
      (((measurable_kern n s).comp measurable_snd).indicator hset)
  have key : ∀ x z : Cn n, ‖D.indicator F (x + z) - D.indicator F x‖ₑ ^ 2 * kern n s z ≤
      ‖F (x + z) - F x‖ₑ ^ 2 * kern n s z + fP x z + fP (x + z) (-z) := by
    intro x z
    have hxz : x + z + -z = x := by abel
    by_cases hx : x ∈ D <;> by_cases hz : x + z ∈ D
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hz]
      exact le_add_right (le_add_right le_rfl)
    · have hP : fP x z = ‖F x‖ₑ ^ 2 * kern n s z := by
        simp [fP, Set.indicator, hx, hz]
      rw [Set.indicator_of_mem hx, Set.indicator_of_notMem hz, zero_sub, enorm_neg, hP]
      exact le_add_right (le_add_left le_rfl)
    · have hP : fP (x + z) (-z) = ‖F (x + z)‖ₑ ^ 2 * kern n s z := by
        simp [fP, Set.indicator, hx, hz, hxz, kern_neg]
      rw [Set.indicator_of_notMem hx, Set.indicator_of_mem hz, sub_zero, hP]
      exact le_add_left le_rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hz, sub_zero, enorm_zero]
      simp
  -- the function `Φ z = ∫ fP y z dy`
  let Φ : Cn n → ℝ≥0∞ := fun z => ∫⁻ y : Cn n, fP y z
  have hΦm : Measurable Φ := hfPm.lintegral_prod_left'
  have hslice : ∀ z : Cn n, Measurable fun x : Cn n => fP x z := fun z =>
    hfPm.comp (measurable_id.prodMk measurable_const)
  have hshift : ∀ z : Cn n, ∫⁻ x : Cn n, fP (x + z) (-z) = Φ (-z) := fun z =>
    lintegral_add_right_eq_self (fun y => fP y (-z)) z
  have hinner : ∀ z : Cn n,
      ∫⁻ x : Cn n, (‖F (x + z) - F x‖ₑ ^ 2 * kern n s z + fP x z + fP (x + z) (-z)) =
        (∫⁻ x : Cn n, ‖F (x + z) - F x‖ₑ ^ 2 * kern n s z) + Φ z + Φ (-z) := by
    intro z
    have hm2 : Measurable fun x : Cn n => fP (x + z) (-z) :=
      hfPm.comp ((measurable_id.add_const z).prodMk measurable_const)
    rw [lintegral_add_right _ hm2, lintegral_add_right _ (hslice z), hshift]
  have hΦ : ∫⁻ z : Cn n, Φ z = ∫⁻ x in D, ‖F x‖ₑ ^ 2 * Wfun D s x := by
    have hswap : ∫⁻ z : Cn n, Φ z = ∫⁻ y : Cn n, ∫⁻ z : Cn n, fP y z :=
      (lintegral_lintegral_swap hfPm.aemeasurable).symm
    rw [hswap, ← lintegral_indicator hD]
    refine lintegral_congr fun y => ?_
    have h1 : ∫⁻ z : Cn n, fP y z =
        D.indicator (fun x => ‖F x‖ₑ ^ 2) y * Wfun D s y := by
      refine lintegral_const_mul' _ _ ?_
      by_cases hy : y ∈ D
      · rw [Set.indicator_of_mem hy]
        exact ENNReal.pow_ne_top enorm_ne_top
      · rw [Set.indicator_of_notMem hy]
        exact ENNReal.zero_ne_top
    rw [h1]
    by_cases hy : y ∈ D
    · rw [Set.indicator_of_mem hy, Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy, Set.indicator_of_notMem hy, zero_mul]
  have hΦneg : ∫⁻ z : Cn n, Φ (-z) = ∫⁻ z : Cn n, Φ z := lintegral_neg_eq_self Φ
  calc gagl s (D.indicator F)
      ≤ ∫⁻ z : Cn n, ∫⁻ x : Cn n,
          (‖F (x + z) - F x‖ₑ ^ 2 * kern n s z + fP x z + fP (x + z) (-z)) :=
        lintegral_mono fun z => lintegral_mono fun x => key x z
    _ = ∫⁻ z : Cn n, ((∫⁻ x : Cn n, ‖F (x + z) - F x‖ₑ ^ 2 * kern n s z) + Φ z + Φ (-z)) :=
        lintegral_congr hinner
    _ = gagl s F + (∫⁻ z : Cn n, Φ z) + ∫⁻ z : Cn n, Φ (-z) := by
        have hmn : Measurable fun z : Cn n => Φ (-z) := hΦm.comp measurable_neg
        rw [lintegral_add_right _ hmn, lintegral_add_right _ hΦm]
        rfl
    _ = gagl s F + 2 * ∫⁻ x in D, ‖F x‖ₑ ^ 2 * Wfun D s x := by
        rw [hΦneg, hΦ, add_assoc, two_mul]

end CConvexGromov.Standard.Restriction

