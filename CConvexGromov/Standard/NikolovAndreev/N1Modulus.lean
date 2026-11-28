import CConvexGromov.Standard.NikolovAndreev.Defs
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Helpers for node 18.28.1 (`lem:N-modulus`, the Dini modulus)

Helper for Lemma 18.28.1. Integrability of `θ(s)/s` on `(0,1/16]` is obtained from the
change of variables `s = u²/16` (`integrableOn_image_iff_integrableOn_abs_deriv_smul`), which turns
`w̃(√s)/s = 4 w(4√s)/s` into `8 w(u)/u` on `(0,1]`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.NikolovAndreev

open MeasureTheory Filter Topology Set

/-- A monotone function on `[0,1]` vanishing at `0` is nonnegative there. -/
theorem N1_nonneg (w : ℝ → ℝ) (hw0 : w 0 = 0) (hmono : MonotoneOn w (Icc 0 1)) :
    ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ w t := fun t ht => by
  have := hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
  rwa [hw0] at this

/-- `t⁻¹` is not integrable on `(0,1]`. -/
theorem N1_not_integrableOn_inv : ¬ IntegrableOn (fun t : ℝ => t⁻¹) (Ioc 0 1) volume := by
  intro h
  have h' : IntervalIntegrable (fun t : ℝ => t⁻¹) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 h
  rw [intervalIntegrable_inv_iff] at h'
  rcases h' with h' | h'
  · exact zero_ne_one h'
  · exact h' Set.left_mem_uIcc

/-- A Dini modulus is small near `0`. -/
theorem N1_small (w : ℝ → ℝ) (hmono : MonotoneOn w (Icc 0 1))
    (hint : IntegrableOn (fun t : ℝ => w t / t) (Ioc 0 1) volume) (ε : ℝ) (hε : 0 < ε) :
    ∃ a ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc 0 a, w t ≤ ε := by
  by_contra hcon
  push Not at hcon
  have hbig : ∀ t ∈ Ioc (0 : ℝ) 1, ε < w t := by
    intro a ha
    obtain ⟨t, ht, hwt⟩ := hcon a ha
    exact hwt.trans_le (hmono ⟨ht.1, ht.2.trans ha.2⟩ ⟨ha.1.le, ha.2⟩ ht.2)
  apply N1_not_integrableOn_inv
  refine Integrable.mono' (hint.const_mul ε⁻¹) measurable_inv.aestronglyMeasurable ?_
  refine ae_restrict_of_forall_mem measurableSet_Ioc (fun t ht => ?_)
  have ht0 : 0 < t := ht.1
  have hwt : ε < w t := hbig t ht
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht0)]
  have h1 : 1 ≤ w t / ε := (one_le_div hε).2 hwt.le
  calc t⁻¹ = 1 * t⁻¹ := (one_mul _).symm
    _ ≤ (w t / ε) * t⁻¹ := mul_le_mul_of_nonneg_right h1 (inv_nonneg.2 ht0.le)
    _ = ε⁻¹ * (w t / t) := by ring

/-- `4 √x ∈ [0,1]` for `x ∈ [0,1/16]`. -/
theorem N1_four_sqrt_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 16)) :
    4 * Real.sqrt x ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, ?_⟩
  have : Real.sqrt x ≤ 1 / 4 := (Real.sqrt_le_left (by norm_num)).2 (by linarith [hx.2])
  linarith

/-- `θ` is monotone on `[0,1/16]`. -/
theorem N1_theta_mono (w : ℝ → ℝ) (hmono : MonotoneOn w (Icc 0 1)) :
    MonotoneOn (theta w) (Icc 0 (1 / 16)) := by
  intro s hs t ht hst
  unfold theta wTilde
  have hsq : Real.sqrt s ≤ Real.sqrt t := Real.sqrt_le_sqrt hst
  exact max_le_max (mul_le_mul_of_nonneg_left
    (hmono (N1_four_sqrt_mem hs) (N1_four_sqrt_mem ht) (by linarith)) (by norm_num)) hsq

/-- `θ(s) → 0` as `s → 0⁺`. -/
theorem N1_theta_tendsto (w : ℝ → ℝ) (hw0 : w 0 = 0) (hmono : MonotoneOn w (Icc 0 1))
    (hint : IntegrableOn (fun t : ℝ => w t / t) (Ioc 0 1) volume) :
    Tendsto (theta w) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨a, ha, hwa⟩ := N1_small w hmono hint (ε / 8) (by positivity)
  have ha0 : 0 < a := ha.1
  refine ⟨min ((a / 4) ^ 2) ((ε / 2) ^ 2), by positivity, fun s hs hsd => ?_⟩
  have hs0 : 0 < s := hs
  rw [Real.dist_eq, sub_zero, abs_of_pos hs0] at hsd
  rw [Real.dist_eq, sub_zero]
  have hsq0 : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have h1 : Real.sqrt s < a / 4 :=
    (Real.sqrt_lt' (by positivity)).2 (hsd.trans_le (min_le_left _ _))
  have h2 : Real.sqrt s < ε / 2 :=
    (Real.sqrt_lt' (by positivity)).2 (hsd.trans_le (min_le_right _ _))
  have hwle : w (4 * Real.sqrt s) ≤ ε / 8 := hwa _ ⟨by positivity, by linarith⟩
  have hwge : 0 ≤ w (4 * Real.sqrt s) :=
    N1_nonneg w hw0 hmono _ ⟨by positivity, by linarith [ha.2]⟩
  have hth0 : 0 ≤ theta w s := le_max_of_le_right hsq0
  rw [abs_of_nonneg hth0]
  unfold theta wTilde
  apply max_lt <;> linarith

/-- Change of variables: `w̃(√s)/s` is integrable on `(0,1/16]`. -/
theorem N1_integrable_comp (w : ℝ → ℝ)
    (hint : IntegrableOn (fun t : ℝ => w t / t) (Ioc 0 1) volume) :
    IntegrableOn (fun s : ℝ => wTilde w (Real.sqrt s) / s) (Ioc 0 (1 / 16)) volume := by
  set f : ℝ → ℝ := fun u => u ^ 2 / 16 with hf
  have himage : f '' Ioc 0 1 = Ioc 0 (1 / 16) := by
    ext s
    constructor
    · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
      refine ⟨by positivity, ?_⟩
      simp only [f]
      nlinarith
    · rintro ⟨hs0, hs1⟩
      refine ⟨4 * Real.sqrt s, ⟨by positivity, (N1_four_sqrt_mem ⟨hs0.le, hs1⟩).2⟩, ?_⟩
      simp only [f]
      rw [mul_pow, Real.sq_sqrt hs0.le]
      ring
  have hderiv : ∀ x ∈ Ioc (0 : ℝ) 1, HasDerivWithinAt f (x / 8) (Ioc 0 1) x := by
    intro x _
    have h := ((hasDerivAt_pow 2 x).div_const 16).hasDerivWithinAt (s := Ioc (0 : ℝ) 1)
    convert h using 1
    push_cast
    ring
  have hinj : InjOn f (Ioc 0 1) := by
    intro x hx y hy hxy
    simp only [f] at hxy
    have hx0 : 0 < x := hx.1
    have hy0 : 0 < y := hy.1
    have hsq : x ^ 2 = y ^ 2 := by linarith
    exact le_antisymm (by nlinarith) (by nlinarith)
  have key := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioc hderiv hinj
    (fun s : ℝ => wTilde w (Real.sqrt s) / s)).2 ?_
  · rwa [himage] at key
  · refine IntegrableOn.congr_fun (f := fun u : ℝ => 8 * (w u / u)) (hint.const_mul 8)
      (fun u hu => ?_) measurableSet_Ioc
    have hu0 : 0 < u := hu.1
    simp only [f, smul_eq_mul, wTilde]
    rw [abs_of_pos (by positivity : (0 : ℝ) < u / 8)]
    have hs : Real.sqrt (u ^ 2 / 16) = u / 4 := by
      rw [show u ^ 2 / 16 = (u / 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
    rw [hs, show 4 * (u / 4) = u by ring]
    field_simp
    ring

/-- `θ(s)/s` is integrable on `(0,1/16]`. -/
theorem N1_theta_integrable (w : ℝ → ℝ)
    (hint : IntegrableOn (fun t : ℝ => w t / t) (Ioc 0 1) volume) :
    IntegrableOn (fun s : ℝ => theta w s / s) (Ioc 0 (1 / 16)) volume := by
  have h1 := N1_integrable_comp w hint
  have h2 : IntegrableOn (fun s : ℝ => Real.sqrt s / s) (Ioc 0 (1 / 16)) volume := by
    have h : IntegrableOn (fun s : ℝ => s ^ (-(1 / 2 : ℝ))) (Ioc 0 (1 / 16)) volume := by
      rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
      exact intervalIntegral.intervalIntegrable_rpow' (by norm_num)
    refine h.congr_fun (fun s hs => ?_) measurableSet_Ioc
    show s ^ (-(1 / 2 : ℝ)) = Real.sqrt s / s
    rw [Real.sqrt_div_self, Real.sqrt_eq_rpow, Real.rpow_neg hs.1.le]
  have h3 : IntegrableOn (fun s : ℝ => max (wTilde w (Real.sqrt s) / s) (Real.sqrt s / s))
      (Ioc 0 (1 / 16)) volume := Integrable.sup h1 h2
  refine h3.congr_fun (fun s hs => ?_) measurableSet_Ioc
  exact max_div_div_right hs.1.le _ _

end CConvexGromov.Standard.NikolovAndreev
