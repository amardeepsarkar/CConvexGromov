import CConvexGromov.Foundations.Sobolev
import CConvexGromov.Foundations.API.Sobolev
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Prod

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Restriction / zero extension: basic objects

The Gagliardo kernel `kern`, the function-level Gagliardo double integral `gagl`, the volume of
balls of `ℂⁿ`, a scaling rule for `∫⁻`, the tail integral of the kernel and the measure of a
slab inside a ball.
-/

namespace CConvexGromov.Standard.Restriction

open CConvexGromov MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- The Gagliardo kernel `‖z‖^{-(2n+2s)}` as an extended nonnegative real. -/
noncomputable def kern (n : ℕ) (s : ℝ) (z : Cn n) : ℝ≥0∞ :=
  ENNReal.ofReal (‖z‖ ^ (-(2 * (n : ℝ) + 2 * s)))

lemma measurable_kern (n : ℕ) (s : ℝ) : Measurable (kern n s) := by
  unfold kern
  fun_prop

lemma kern_neg (s : ℝ) (z : Cn n) : kern n s (-z) = kern n s z := by
  simp [kern]

lemma kern_ne_top (s : ℝ) (z : Cn n) : kern n s z ≠ ⊤ := ENNReal.ofReal_ne_top

/-- The Gagliardo double integral of a function `F : ℂⁿ → ℂ`. -/
noncomputable def gagl (s : ℝ) (F : Cn n → ℂ) : ℝ≥0∞ :=
  ∫⁻ z : Cn n, ∫⁻ x : Cn n, ‖F (x + z) - F x‖ₑ ^ 2 * kern n s z

lemma gagliardoSeminormSqFn_eq_gagl (s : ℝ) (f : L2Fn n) :
    gagliardoSeminormSqFn s f = gagl s ((f : L2Fn n) : Cn n → ℂ) := rfl

/-- `|a|² ≤ 2|b|² + 2|b - a|²` in `ℝ≥0∞`. -/
lemma enorm_sq_le_two_mul (a b : ℂ) : ‖a‖ₑ ^ 2 ≤ 2 * ‖b‖ₑ ^ 2 + 2 * ‖b - a‖ₑ ^ 2 := by
  have h : ‖a‖ ^ 2 ≤ 2 * ‖b‖ ^ 2 + 2 * ‖b - a‖ ^ 2 := by
    have h1 := norm_sub_le b (b - a)
    rw [sub_sub_cancel] at h1
    nlinarith [sq_nonneg (‖b‖ - ‖b - a‖), norm_nonneg a, norm_nonneg b, norm_nonneg (b - a)]
  calc ‖a‖ₑ ^ 2 = ENNReal.ofReal (‖a‖ ^ 2) := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal (2 * ‖b‖ ^ 2 + 2 * ‖b - a‖ ^ 2) := ENNReal.ofReal_le_ofReal h
    _ = 2 * ‖b‖ₑ ^ 2 + 2 * ‖b - a‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm, ofReal_norm, ENNReal.ofReal_ofNat]

/-- The volume of the unit ball of `ℂⁿ` as a real number. -/
noncomputable def ballVol (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Cn n) 1)).toReal

lemma ballVol_pos (n : ℕ) : 0 < ballVol n :=
  ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Cn n) zero_lt_one).ne'
    measure_ball_lt_top.ne

lemma volume_ball_eq (x : Cn n) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ (2 * n) * ballVol n) := by
  rw [volume.addHaar_ball_of_pos x hr, finrank_real_cn,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Cn n)) (r := 1)).ne,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  rfl

/-- Scaling rule for the Lebesgue integral on `ℂⁿ = ℝ²ⁿ`. -/
lemma lintegral_comp_smul_cn (G : Cn n → ℝ≥0∞) {r : ℝ} (hr : 0 < r) :
    ∫⁻ w : Cn n, G (r • w) = ENNReal.ofReal ((r ^ (2 * n))⁻¹) * ∫⁻ w : Cn n, G w := by
  let e : Cn n ≃ᵐ Cn n := (Homeomorph.smul (Units.mk0 r hr.ne')).toMeasurableEquiv
  calc (∫⁻ h : Cn n, G (r • h)) = ∫⁻ h : Cn n, G (e h) := rfl
    _ = ∫⁻ k : Cn n, G k ∂(Measure.map e volume) := (lintegral_map_equiv G e).symm
    _ = ENNReal.ofReal ((r ^ (2 * n))⁻¹) * ∫⁻ w : Cn n, G w := by
        change (∫⁻ k : Cn n, G k ∂(Measure.map (r • ·) volume)) = _
        rw [Measure.map_addHaar_smul volume hr.ne', lintegral_smul_measure, smul_eq_mul,
          finrank_real_cn, abs_of_pos (inv_pos.mpr (pow_pos hr (2 * n)))]

/-- Tail integral of the Gagliardo kernel: `∫_{‖z‖ ≥ m} ‖z‖^{-(2n+2s)} dz ≤ C m^{-2s}`. -/
theorem lintegral_kern_tail (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ m : ℝ, 0 < m →
      ∫⁻ z : Cn n, Set.indicator {z : Cn n | m ≤ ‖z‖} (kern n s) z
        ≤ ENNReal.ofReal (C * m ^ (-(2 * s))) := by
  obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 2 * (n : ℝ) + 2 * s := ⟨_, rfl⟩
  have hk : ∀ z : Cn n, kern n s z = ENNReal.ofReal (‖z‖ ^ (-α)) := fun z => by rw [hα]; rfl
  have hαpos : 0 < α := by
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  obtain ⟨T1, hT1⟩ : ∃ T1 : ℝ≥0∞,
      T1 = ∫⁻ z : Cn n, Set.indicator {z : Cn n | 1 ≤ ‖z‖} (kern n s) z := ⟨_, rfl⟩
  have hT1_fin : T1 ≠ ⊤ := by
    have hint : Integrable (fun x : Cn n => (2 : ℝ) ^ α * (1 + ‖x‖) ^ (-α)) volume :=
      (integrable_one_add_norm (by rw [finrank_real_cn]; push_cast; linarith)).const_mul _
    rw [hT1]
    refine ne_top_of_le_ne_top hint.lintegral_lt_top.ne (lintegral_mono fun z => ?_)
    by_cases hz : 1 ≤ ‖z‖
    · have hmem : z ∈ {z : Cn n | 1 ≤ ‖z‖} := hz
      rw [Set.indicator_of_mem hmem, hk]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : (1 + ‖z‖) ≤ 2 * ‖z‖ := by linarith
      have hzpos : 0 < ‖z‖ := by linarith
      calc ‖z‖ ^ (-α) = (2 : ℝ) ^ α * (2 * ‖z‖) ^ (-α) := by
            rw [Real.mul_rpow (by norm_num) hzpos.le, ← mul_assoc,
              ← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero, one_mul]
        _ ≤ (2 : ℝ) ^ α * (1 + ‖z‖) ^ (-α) :=
            mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_nonpos (by positivity) h1 (by linarith)) (by positivity)
    · have hmem : z ∉ {z : Cn n | 1 ≤ ‖z‖} := hz
      rw [Set.indicator_of_notMem hmem]
      exact zero_le
  refine ⟨T1.toReal + 1, by positivity, fun m hm => ?_⟩
  obtain ⟨Gm, hGm⟩ : ∃ Gm : Cn n → ℝ≥0∞,
      Gm = Set.indicator {z : Cn n | m ≤ ‖z‖} (kern n s) := ⟨_, rfl⟩
  have hpt : ∀ w : Cn n, Gm (m • w) =
      ENNReal.ofReal (m ^ (-α)) * Set.indicator {z : Cn n | 1 ≤ ‖z‖} (kern n s) w := by
    intro w
    have hnorm : ‖m • w‖ = m * ‖w‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm]
    by_cases hw : 1 ≤ ‖w‖
    · have hmem : m • w ∈ {z : Cn n | m ≤ ‖z‖} := by
        show m ≤ ‖m • w‖
        rw [hnorm]
        exact le_mul_of_one_le_right hm.le hw
      have hmem1 : w ∈ {z : Cn n | 1 ≤ ‖z‖} := hw
      rw [hGm, Set.indicator_of_mem hmem, Set.indicator_of_mem hmem1, hk, hk, hnorm,
        Real.mul_rpow hm.le (norm_nonneg _), ENNReal.ofReal_mul (Real.rpow_nonneg hm.le _)]
    · have hmem : m • w ∉ {z : Cn n | m ≤ ‖z‖} := by
        show ¬ m ≤ ‖m • w‖
        rw [hnorm, not_le]
        exact mul_lt_of_lt_one_right hm (not_le.mp hw)
      have hmem1 : w ∉ {z : Cn n | 1 ≤ ‖z‖} := hw
      rw [hGm, Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem1, mul_zero]
  have hscale := lintegral_comp_smul_cn Gm hm
  have h2 : ∫⁻ w : Cn n, Gm (m • w) = ENNReal.ofReal (m ^ (-α)) * T1 := by
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hT1]
  have hmpow : 0 < m ^ (2 * n) := pow_pos hm _
  have h3 : ∫⁻ w, Gm w = ENNReal.ofReal (m ^ (2 * n)) *
      (ENNReal.ofReal ((m ^ (2 * n))⁻¹) * ∫⁻ w, Gm w) := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul hmpow.le, mul_inv_cancel₀ hmpow.ne',
      ENNReal.ofReal_one, one_mul]
  have hexp : m ^ (2 * n) * m ^ (-α) = m ^ (-(2 * s)) := by
    have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
    rw [← Real.rpow_natCast m (2 * n), ← Real.rpow_add hm, hcast, hα]
    congr 1
    ring
  rw [← hGm, h3, ← hscale, h2, ← mul_assoc, ← ENNReal.ofReal_mul hmpow.le, hexp,
    mul_comm (T1.toReal + 1), ENNReal.ofReal_mul (Real.rpow_nonneg hm.le _)]
  gcongr
  calc T1 = ENNReal.ofReal T1.toReal := (ENNReal.ofReal_toReal hT1_fin).symm
    _ ≤ ENNReal.ofReal (T1.toReal + 1) := ENNReal.ofReal_le_ofReal (by linarith)

/-- Measure of a slab `{α < h ≤ β}` of a function increasing at unit speed along `e`, inside a
ball: `J + 1` disjoint translates fit in the ball of radius `R + J τ`. -/
theorem slab_measure_le {h : Cn n → ℝ} (hm : Measurable h) {e : Cn n} (he : ‖e‖ = 1)
    (hinv : ∀ (x : Cn n) (t : ℝ), h (x + t • e) = h x + t) {α β τ : ℝ} (hτ : 0 < τ)
    (hαβ : β ≤ α + τ) (c : Cn n) (R : ℝ) (J : ℕ) :
    ((J : ℝ≥0∞) + 1) * volume ({x | α < h x ∧ h x ≤ β} ∩ Metric.ball c R)
      ≤ volume (Metric.ball c (R + J * τ)) := by
  obtain ⟨A, hA⟩ : ∃ A : Set (Cn n), A = {x | α < h x ∧ h x ≤ β} ∩ Metric.ball c R := ⟨_, rfl⟩
  have hAm : MeasurableSet A := by
    rw [hA]
    exact ((measurableSet_lt measurable_const hm).inter
      (measurableSet_le hm measurable_const)).inter Metric.isOpen_ball.measurableSet
  let T : ℕ → Set (Cn n) := fun j => (fun x => x + (-((j : ℝ) * τ)) • e) ⁻¹' A
  have hT : ∀ j, volume (T j) = volume A := fun j => measure_preimage_add_right volume _ A
  have hTm : ∀ j, MeasurableSet (T j) := fun j => (measurable_add_const _) hAm
  have hmemT : ∀ j x, x ∈ T j → (α + j * τ < h x ∧ h x ≤ β + j * τ) ∧
      x + (-((j : ℝ) * τ)) • e ∈ Metric.ball c R := by
    intro j x hx
    have hx' : x + (-((j : ℝ) * τ)) • e ∈ A := hx
    rw [hA] at hx'
    have h1 : α < h (x + (-((j : ℝ) * τ)) • e) ∧ h (x + (-((j : ℝ) * τ)) • e) ≤ β := hx'.1
    rw [hinv] at h1
    exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hx'.2⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (J + 1))) T := by
    intro i _ j _ hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hxi hxj
    have h1 := (hmemT i x hxi).1
    have h2 := (hmemT j x hxj).1
    rcases Nat.lt_or_gt_of_ne hij with hlt | hlt
    · have hc : (i : ℝ) + 1 ≤ j := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right hc hτ.le
      linarith [h1.2, h2.1]
    · have hc : (j : ℝ) + 1 ≤ i := by exact_mod_cast hlt
      have := mul_le_mul_of_nonneg_right hc hτ.le
      linarith [h1.1, h2.2]
  have hsub : (⋃ j ∈ Finset.range (J + 1), T j) ⊆ Metric.ball c (R + J * τ) := by
    intro x hx
    simp only [Set.mem_iUnion, Finset.mem_range, exists_prop] at hx
    obtain ⟨j, hj, hxj⟩ := hx
    have hb := (hmemT j x hxj).2
    rw [Metric.mem_ball, dist_eq_norm] at hb ⊢
    have hjJ : (j : ℝ) ≤ J := by exact_mod_cast Nat.lt_succ_iff.mp hj
    have hjτ : (j : ℝ) * τ ≤ J * τ := mul_le_mul_of_nonneg_right hjJ hτ.le
    have hnn : (0 : ℝ) ≤ j * τ := by positivity
    calc ‖x - c‖ = ‖(x + (-((j : ℝ) * τ)) • e - c) + ((j : ℝ) * τ) • e‖ := by
          congr 1
          rw [neg_smul]
          abel
      _ ≤ ‖x + (-((j : ℝ) * τ)) • e - c‖ + ‖((j : ℝ) * τ) • e‖ := norm_add_le _ _
      _ < R + J * τ := by
          rw [norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hnn]
          linarith
  calc ((J : ℝ≥0∞) + 1) * volume ({x | α < h x ∧ h x ≤ β} ∩ Metric.ball c R)
      = ∑ j ∈ Finset.range (J + 1), volume (T j) := by
        rw [← hA]
        simp only [hT, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rfl
    _ = volume (⋃ j ∈ Finset.range (J + 1), T j) :=
        (measure_biUnion_finset hdisj (fun j _ => hTm j)).symm
    _ ≤ volume (Metric.ball c (R + J * τ)) := measure_mono hsub

end CConvexGromov.Standard.Restriction

