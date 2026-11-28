import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Paper.S10.Lem_10_1
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 10.2: Harmonic coefficients on arbitrary open sets (`[lem:harmonic]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped ENNReal ContDiff

/-! ### Part A: Properties of the boundary-distance weight `t^{-2s} ℓ(t)^{-2b}` -/

private noncomputable def bdistWeight (s b t : ℝ) : ℝ :=
  t ^ (-2 * s) * ell t ^ (-2 * b)

private lemma bdistWeight_pos {s b t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    0 < bdistWeight s b t :=
  mul_pos (Real.rpow_pos_of_pos ht0 _)
    (Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_ell ht0 ht1)) _)

private lemma exists_bdistWeight_lower_bound {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) :
    ∃ m : ℝ, 0 < m ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 → m ≤ bdistWeight s b t := by
  let p : ℝ := s / (2 * b + 1)
  have hp_denom : 0 < 2 * b + 1 := by positivity
  have hp : 0 < p := div_pos hs hp_denom
  let m : ℝ := (1 + 1 / p) ^ (-2 * b)
  have hm_base : 0 < 1 + 1 / p := by positivity
  have hm : 0 < m := Real.rpow_pos_of_pos hm_base _
  refine ⟨m, hm, fun {t} ht0 ht1 => ?_⟩
  have htp_pos : 0 < t ^ (-p) := Real.rpow_pos_of_pos ht0 _
  have htp_ge : 1 ≤ t ^ (-p) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 (by linarith)
  have hlog : -Real.log t ≤ (1 / p) * t ^ (-p) := by
    have h1 : Real.log (t ^ (-p)) ≤ t ^ (-p) - 1 := Real.log_le_sub_one_of_pos htp_pos
    rw [Real.log_rpow ht0] at h1
    have h2 : p * (-Real.log t) ≤ t ^ (-p) := by linarith
    exact ((le_div_iff₀' hp).mpr h2).trans_eq (by ring)
  have hell_pos : 0 < ell t := zero_lt_one.trans_le (one_le_ell ht0 ht1)
  have hell_le : ell t ≤ (1 + 1 / p) * t ^ (-p) := by
    rw [ell_eq_one_sub_log ht0]
    linarith
  have hell_rpow : m * t ^ (2 * b * p) ≤ ell t ^ (-2 * b) := by
    calc m * t ^ (2 * b * p)
        = (1 + 1 / p) ^ (-2 * b) * (t ^ (-p)) ^ (-2 * b) := by
            rw [← Real.rpow_mul ht0.le]
            congr 2; ring
      _ = ((1 + 1 / p) * t ^ (-p)) ^ (-2 * b) :=
            (Real.mul_rpow hm_base.le htp_pos.le).symm
      _ ≤ ell t ^ (-2 * b) :=
            Real.rpow_le_rpow_of_nonpos hell_pos hell_le (by linarith)
  have hexp_le : -2 * s + 2 * b * p ≤ 0 := by
    have hbp : 2 * b * p ≤ s := by
      dsimp [p]
      rw [← mul_div_assoc, div_le_iff₀ hp_denom]
      nlinarith
    linarith
  have ht_comb : 1 ≤ t ^ (-2 * s + 2 * b * p) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht0 ht1 hexp_le
  calc m = m * 1 := (mul_one m).symm
    _ ≤ m * t ^ (-2 * s + 2 * b * p) := mul_le_mul_of_nonneg_left ht_comb hm.le
    _ = t ^ (-2 * s) * (m * t ^ (2 * b * p)) := by
        rw [Real.rpow_add ht0]
        ring
    _ ≤ t ^ (-2 * s) * ell t ^ (-2 * b) :=
        mul_le_mul_of_nonneg_left hell_rpow (Real.rpow_pos_of_pos ht0 _).le

private lemma bdistWeight_le_of_comparable {s b c t₁ t₂ : ℝ}
    (hs : 0 ≤ s) (hb : 0 ≤ b) (hc : 1 ≤ c)
    (ht₁0 : 0 < t₁) (ht₁1 : t₁ ≤ 1) (ht₂0 : 0 < t₂) (ht₂1 : t₂ ≤ 1)
    (h12 : t₁ ≤ c * t₂) (h21 : t₂ ≤ c * t₁) :
    bdistWeight s b t₁ ≤ (c ^ (2 * s) * (1 + Real.log c) ^ (2 * b)) * bdistWeight s b t₂ := by
  have hc_pos : 0 < c := zero_lt_one.trans_le hc
  have ht_div : t₂ / c ≤ t₁ := (div_le_iff₀ hc_pos).mpr (by linarith)
  have hrpow1 : t₁ ^ (-2 * s) ≤ c ^ (2 * s) * t₂ ^ (-2 * s) := by
    calc t₁ ^ (-2 * s)
        ≤ (t₂ / c) ^ (-2 * s) :=
            Real.rpow_le_rpow_of_nonpos (div_pos ht₂0 hc_pos) ht_div (by linarith)
      _ = t₂ ^ (-2 * s) / c ^ (-2 * s) := Real.div_rpow ht₂0.le hc_pos.le _
      _ = c ^ (2 * s) * t₂ ^ (-2 * s) := by
            rw [div_eq_mul_inv, ← Real.rpow_neg hc_pos.le, show -(-2 * s) = 2 * s by ring, mul_comm]
  have hlogc_nn : 0 ≤ Real.log c := Real.log_nonneg hc
  have hbase_pos : 0 < 1 + Real.log c := by linarith
  have hell1_ge : 1 ≤ ell t₁ := one_le_ell ht₁0 ht₁1
  have hell2_pos : 0 < ell t₂ := zero_lt_one.trans_le (one_le_ell ht₂0 ht₂1)
  have hell_cmp : (1 + Real.log c)⁻¹ * ell t₂ ≤ ell t₁ := by
    rw [inv_mul_le_iff₀ hbase_pos]
    have hlog_div : Real.log (t₁ / t₂) ≤ Real.log c :=
      Real.log_le_log (div_pos ht₁0 ht₂0) ((div_le_iff₀ ht₂0).mpr h12)
    have hmul_ell : Real.log c ≤ Real.log c * ell t₁ :=
      le_mul_of_one_le_right hlogc_nn hell1_ge
    rw [ell_eq_one_sub_log ht₁0] at hmul_ell
    rw [ell_eq_one_sub_log ht₂0, ell_eq_one_sub_log ht₁0]
    have hlog_sub : Real.log t₁ - Real.log t₂ = Real.log (t₁ / t₂) :=
      (Real.log_div ht₁0.ne' ht₂0.ne').symm
    have hexp : (1 + Real.log c) * (1 - Real.log t₁) =
        1 - Real.log t₁ + Real.log c * (1 - Real.log t₁) := by ring
    linarith
  have hrpow2 : ell t₁ ^ (-2 * b) ≤ (1 + Real.log c) ^ (2 * b) * ell t₂ ^ (-2 * b) := by
    calc ell t₁ ^ (-2 * b)
        ≤ ((1 + Real.log c)⁻¹ * ell t₂) ^ (-2 * b) :=
            Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hbase_pos) hell2_pos)
              hell_cmp (by linarith)
      _ = ((1 + Real.log c)⁻¹) ^ (-2 * b) * ell t₂ ^ (-2 * b) :=
            Real.mul_rpow (inv_nonneg.mpr hbase_pos.le) hell2_pos.le
      _ = (1 + Real.log c) ^ (2 * b) * ell t₂ ^ (-2 * b) := by
            rw [Real.inv_rpow hbase_pos.le, ← Real.rpow_neg hbase_pos.le,
              show -(-2 * b) = 2 * b by ring]
  unfold bdistWeight
  calc t₁ ^ (-2 * s) * ell t₁ ^ (-2 * b)
      ≤ (c ^ (2 * s) * t₂ ^ (-2 * s)) * ((1 + Real.log c) ^ (2 * b) * ell t₂ ^ (-2 * b)) :=
          mul_le_mul hrpow1 hrpow2 (Real.rpow_nonneg ( zero_lt_one.trans_le hell1_ge).le _)
            (mul_nonneg (Real.rpow_nonneg hc_pos.le _) (Real.rpow_nonneg ht₂0.le _))
    _ = (c ^ (2 * s) * (1 + Real.log c) ^ (2 * b)) * (t₂ ^ (-2 * s) * ell t₂ ^ (-2 * b)) := by ring

/-! ### Part B: Dyadic kernel integral estimates on `ℂⁿ` (`1 ≤ n`) -/

private lemma volume_ball_cn {n : ℕ} (x : Cn n) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) =
      ENNReal.ofReal (volume.real (Metric.ball (0 : Cn n) 1) * r ^ (2 * n)) := by
  have hb1 : volume (Metric.ball (0 : Cn n) 1) =
      ENNReal.ofReal (volume.real (Metric.ball (0 : Cn n) 1)) := by
    rw [measureReal_def,
      ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Cn n)) (r := 1)).ne]
  rw [Measure.addHaar_ball_of_pos volume x hr, finrank_real_cn n, hb1,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _), mul_comm]

private lemma lintegral_logGagliardoKernel_far_le {n : ℕ} (s b : ℝ)
    (hs : 0 < s) (hb : 0 ≤ b) :
    ∃ C_far : ℝ, 0 < C_far ∧ ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      (∫⁻ y in {y : Cn n | a ≤ ‖y‖}, ENNReal.ofReal (logGagliardoKernel n s b y)) ≤
        ENNReal.ofReal (C_far * bdistWeight s b a) := by
  let V₁ : ℝ := volume.real (Metric.ball (0 : Cn n) 1)
  have hV₁_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
  let α : ℝ := (s * Real.log 2) / (2 * b + 1)
  have hα_pos : 0 < α := div_pos (mul_pos hs (Real.log_pos one_lt_two)) (by positivity)
  let M : ℝ := α ^ (-2 * b) * (2 : ℝ) ^ (2 * s)
  have hM_pos : 0 < M := mul_pos (Real.rpow_pos_of_pos hα_pos _) (Real.rpow_pos_of_pos zero_lt_two _)
  let q : ℝ := (2 : ℝ) ^ (-s)
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  let C_far : ℝ := (V₁ + 1) * (2 : ℝ) ^ (2 * n) * M * (1 - q)⁻¹
  have hC_far_pos : 0 < C_far :=
    mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) hM_pos)
      (inv_pos.mpr (sub_pos.mpr hq_lt1))
  refine ⟨C_far, hC_far_pos, fun {a} ha0 ha1 => ?_⟩
  let S : Set (Cn n) := {y : Cn n | a ≤ ‖y‖ ∧ ‖y‖ < 1}
  have hS_meas : MeasurableSet S :=
    (measurableSet_le measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hS_eq : (∫⁻ y in {y : Cn n | a ≤ ‖y‖}, ENNReal.ofReal (logGagliardoKernel n s b y)) =
      ∫⁻ y in S, ENNReal.ofReal (logGagliardoKernel n s b y) := by
    rw [← lintegral_indicator (measurableSet_le measurable_const measurable_norm),
      ← lintegral_indicator hS_meas]
    refine lintegral_congr fun y => ?_
    by_cases h1 : ‖y‖ < 1
    · by_cases ha : a ≤ ‖y‖
      · have hm1 : y ∈ {z : Cn n | a ≤ ‖z‖} := ha
        have hm2 : y ∈ S := ⟨ha, h1⟩
        simp [hm1, hm2]
      · have hm1 : y ∉ {z : Cn n | a ≤ ‖z‖} := ha
        have hm2 : y ∉ S := fun h => ha h.1
        simp [hm1, hm2]
    · push Not at h1
      have hm2 : y ∉ S := fun h => not_lt_of_ge h1 h.2
      simp [Set.indicator_apply, hm2, logGagliardoKernel_of_one_le_norm h1]
  rw [hS_eq]
  let B : ℕ → Set (Cn n) := fun k =>
    {y : Cn n | (2 : ℝ) ^ k * a ≤ ‖y‖ ∧ ‖y‖ < min 1 ((2 : ℝ) ^ (k + 1) * a)}
  have hS_sub : S ⊆ ⋃ k : ℕ, B k := by
    intro y ⟨hya, hy1⟩
    have hex : ∃ k : ℕ, ‖y‖ < (2 : ℝ) ^ (k + 1) * a := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (‖y‖ / a) one_lt_two
      refine ⟨k, ?_⟩
      have hk' : ‖y‖ < (2 : ℝ) ^ k * a := (div_lt_iff₀ ha0).mp hk
      exact hk'.trans (mul_lt_mul_of_pos_right
        (pow_lt_pow_right₀ one_lt_two (Nat.lt_succ_self k)) ha0)
    classical
    let k := Nat.find hex
    refine Set.mem_iUnion.mpr ⟨k, ?_, lt_min hy1 (Nat.find_spec hex)⟩
    cases hkz : k with
    | zero => simpa using hya
    | succ m =>
      have hmin := Nat.find_min hex (by omega : m < k)
      exact not_lt.mp hmin
  have hshell : ∀ k : ℕ,
      (∫⁻ y in B k, ENNReal.ofReal (logGagliardoKernel n s b y)) ≤
        ENNReal.ofReal ((V₁ + 1) * (2 : ℝ) ^ (2 * n) * M * bdistWeight s b a * q ^ k) := by
    intro k
    let rk : ℝ := (2 : ℝ) ^ k * a
    let Rk : ℝ := min 1 ((2 : ℝ) ^ (k + 1) * a)
    have hrk_pos : 0 < rk := mul_pos (by positivity) ha0
    have hRk_pos : 0 < Rk := lt_min zero_lt_one (mul_pos (by positivity) ha0)
    have hRk_le1 : Rk ≤ 1 := min_le_left _ _
    have hRk_le2 : Rk ≤ (2 : ℝ) ^ (k + 1) * a := min_le_right _ _
    have hBk_meas : MeasurableSet (B k) :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    have hBk_sub : B k ⊆ Metric.ball (0 : Cn n) (2 * rk) := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right]
      exact hy.2.trans_le (hRk_le2.trans_eq (by dsimp [rk]; ring))
    have hpoly_exp : ((k : ℝ) + 2) ^ (2 * b) * ((2 : ℝ) ^ (-2 * s)) ^ k ≤ M * q ^ k := by
      have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
      have h1 : α * ((k : ℝ) + 2) ≤ Real.exp (α * ((k : ℝ) + 2)) :=
        (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
      have h2 : (α * ((k : ℝ) + 2)) ^ (2 * b) ≤ (Real.exp (α * ((k : ℝ) + 2))) ^ (2 * b) :=
        Real.rpow_le_rpow (mul_nonneg hα_pos.le hk2_pos.le) h1 (by positivity)
      rw [Real.mul_rpow hα_pos.le hk2_pos.le, ← Real.exp_mul] at h2
      have hexp_le : α * ((k : ℝ) + 2) * (2 * b) ≤ s * Real.log 2 * ((k : ℝ) + 2) := by
        dsimp [α]
        have h2b : 2 * b / (2 * b + 1) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith)
        have hprod_nn : 0 ≤ s * Real.log 2 * ((k : ℝ) + 2) :=
          mul_nonneg (mul_nonneg hs.le (Real.log_nonneg one_le_two)) hk2_pos.le
        calc (s * Real.log 2 / (2 * b + 1)) * ((k : ℝ) + 2) * (2 * b)
            = (2 * b / (2 * b + 1)) * (s * Real.log 2 * ((k : ℝ) + 2)) := by ring
          _ ≤ 1 * (s * Real.log 2 * ((k : ℝ) + 2)) := mul_le_mul_of_nonneg_right h2b hprod_nn
          _ = s * Real.log 2 * ((k : ℝ) + 2) := one_mul _
      have h3 : α ^ (2 * b) * ((k : ℝ) + 2) ^ (2 * b) ≤ (2 : ℝ) ^ (2 * s) * ((2 : ℝ) ^ s) ^ k := by
        calc α ^ (2 * b) * ((k : ℝ) + 2) ^ (2 * b)
            ≤ Real.exp (s * Real.log 2 * ((k : ℝ) + 2)) :=
                h2.trans (Real.exp_le_exp.mpr hexp_le)
          _ = Real.exp (Real.log 2 * (2 * s)) * Real.exp (Real.log 2 * (s * (k : ℝ))) := by
                rw [← Real.exp_add]; congr 1; ring
          _ = (2 : ℝ) ^ (2 * s) * ((2 : ℝ) ^ s) ^ k := by
                have he1 : Real.exp (Real.log 2 * (2 * s)) = (2 : ℝ) ^ (2 * s) :=
                  (Real.rpow_def_of_pos zero_lt_two (2 * s)).symm
                have he2 : Real.exp (Real.log 2 * (s * (k : ℝ))) = ((2 : ℝ) ^ s) ^ k := by
                  rw [← Real.rpow_def_of_pos zero_lt_two (s * (k : ℝ)),
                    Real.rpow_mul zero_le_two s (k : ℝ), Real.rpow_natCast]
                rw [he1, he2]
      have h3' : ((k : ℝ) + 2) ^ (2 * b) ≤ M * ((2 : ℝ) ^ s) ^ k := by
        have hα_rpow_pos : 0 < α ^ (2 * b) := Real.rpow_pos_of_pos hα_pos _
        calc ((k : ℝ) + 2) ^ (2 * b)
            = (α ^ (2 * b))⁻¹ * (α ^ (2 * b) * ((k : ℝ) + 2) ^ (2 * b)) := by
                rw [inv_mul_cancel_left₀ hα_rpow_pos.ne']
          _ ≤ (α ^ (2 * b))⁻¹ * ((2 : ℝ) ^ (2 * s) * ((2 : ℝ) ^ s) ^ k) :=
                mul_le_mul_of_nonneg_left h3 (inv_nonneg.mpr hα_rpow_pos.le)
          _ = M * ((2 : ℝ) ^ s) ^ k := by
                dsimp [M]
                rw [← Real.rpow_neg hα_pos.le, show -(2 * b) = -2 * b by ring, mul_assoc]
      calc ((k : ℝ) + 2) ^ (2 * b) * ((2 : ℝ) ^ (-2 * s)) ^ k
          ≤ (M * ((2 : ℝ) ^ s) ^ k) * ((2 : ℝ) ^ (-2 * s)) ^ k :=
              mul_le_mul_of_nonneg_right h3' (by positivity)
        _ = M * (((2 : ℝ) ^ s * (2 : ℝ) ^ (-2 * s)) ^ k) := by rw [mul_assoc, ← mul_pow]
        _ = M * q ^ k := by
              congr 2
              rw [← Real.rpow_add zero_lt_two]
              dsimp [q]; congr 1; ring
    have hpt : ∀ y ∈ B k, logGagliardoKernel n s b y ≤
        rk ^ (-(2 * (n : ℝ) + 2 * s)) * (((k : ℝ) + 2) ^ (2 * b) * ell a ^ (-2 * b)) := by
      intro y hy
      have hy_pos : 0 < ‖y‖ := hrk_pos.trans_le hy.1
      have hy_lt1 : ‖y‖ < 1 := hy.2.trans_le hRk_le1
      have hkern_eq : logGagliardoKernel n s b y =
          ‖y‖ ^ (-(2 * (n : ℝ) + 2 * s)) * ell ‖y‖ ^ (-2 * b) := by
        simp [logGagliardoKernel, hy_pos, hy_lt1]
      rw [hkern_eq]
      have hr1 : ‖y‖ ^ (-(2 * (n : ℝ) + 2 * s)) ≤ rk ^ (-(2 * (n : ℝ) + 2 * s)) :=
        Real.rpow_le_rpow_of_nonpos hrk_pos hy.1
          (by have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n; linarith)
      have hell_Rk_ge1 : 1 ≤ ell Rk := one_le_ell hRk_pos hRk_le1
      have hell_y_ge : ell Rk ≤ ell ‖y‖ := ell_antiOn hy_pos hRk_pos hy.2.le
      have hell_a_le : ell a ≤ ((k : ℝ) + 2) * ell ‖y‖ := by
        have hdiv : Rk / a ≤ (2 : ℝ) ^ (k + 1) := (div_le_iff₀ ha0).mpr hRk_le2
        have hlog2 : Real.log 2 ≤ 1 := by
          have := Real.log_le_sub_one_of_pos zero_lt_two
          linarith
        have hlog_div : Real.log (Rk / a) ≤ (k : ℝ) + 1 := by
          calc Real.log (Rk / a)
              ≤ Real.log ((2 : ℝ) ^ (k + 1)) := Real.log_le_log (div_pos hRk_pos ha0) hdiv
            _ = ((k : ℝ) + 1) * Real.log 2 := by rw [Real.log_pow]; push_cast; rfl
            _ ≤ ((k : ℝ) + 1) * 1 := mul_le_mul_of_nonneg_left hlog2 (by positivity)
            _ = (k : ℝ) + 1 := mul_one _
        have h1 : ell a = ell Rk + Real.log (Rk / a) := by
          rw [ell_eq_one_sub_log ha0, ell_eq_one_sub_log hRk_pos,
            Real.log_div hRk_pos.ne' ha0.ne']
          ring
        have h2 : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) * ell Rk :=
          le_mul_of_one_le_right (by positivity) hell_Rk_ge1
        have h3 : ell a ≤ ((k : ℝ) + 2) * ell Rk := by linarith
        exact h3.trans (mul_le_mul_of_nonneg_left hell_y_ge (by positivity))
      have hr2 : ell ‖y‖ ^ (-2 * b) ≤ ((k : ℝ) + 2) ^ (2 * b) * ell a ^ (-2 * b) := by
        have hk2_pos : 0 < (k : ℝ) + 2 := by positivity
        have hella_pos : 0 < ell a := zero_lt_one.trans_le (one_le_ell ha0 ha1)
        have hinv : ((k : ℝ) + 2)⁻¹ * ell a ≤ ell ‖y‖ :=
          (inv_mul_le_iff₀ hk2_pos).mpr hell_a_le
        calc ell ‖y‖ ^ (-2 * b)
            ≤ (((k : ℝ) + 2)⁻¹ * ell a) ^ (-2 * b) :=
                Real.rpow_le_rpow_of_nonpos (mul_pos (inv_pos.mpr hk2_pos) hella_pos) hinv
                  (by linarith)
          _ = (((k : ℝ) + 2)⁻¹) ^ (-2 * b) * ell a ^ (-2 * b) :=
                Real.mul_rpow (inv_nonneg.mpr hk2_pos.le) hella_pos.le
          _ = ((k : ℝ) + 2) ^ (2 * b) * ell a ^ (-2 * b) := by
                rw [Real.inv_rpow hk2_pos.le, ← Real.rpow_neg hk2_pos.le,
                  show -(-2 * b) = 2 * b by ring]
      exact mul_le_mul hr1 hr2
        (Real.rpow_nonneg (zero_lt_one.trans_le (hell_Rk_ge1.trans hell_y_ge)).le _)
        (Real.rpow_nonneg hrk_pos.le _)
    let U_k : ℝ := rk ^ (-(2 * (n : ℝ) + 2 * s)) * (((k : ℝ) + 2) ^ (2 * b) * ell a ^ (-2 * b))
    have hUk_nn : 0 ≤ U_k := by
      dsimp [U_k]
      exact mul_nonneg (Real.rpow_nonneg hrk_pos.le _)
        (mul_nonneg (by positivity)
          (Real.rpow_nonneg (zero_lt_one.trans_le (one_le_ell ha0 ha1)).le _))
    calc (∫⁻ y in B k, ENNReal.ofReal (logGagliardoKernel n s b y))
        ≤ ∫⁻ _ in B k, ENNReal.ofReal U_k :=
            setLIntegral_mono' hBk_meas fun y hy => ENNReal.ofReal_le_ofReal (hpt y hy)
      _ = ENNReal.ofReal U_k * volume (B k) := by simp
      _ ≤ ENNReal.ofReal U_k * volume (Metric.ball (0 : Cn n) (2 * rk)) :=
            mul_le_mul_of_nonneg_left (measure_mono hBk_sub) zero_le
      _ = ENNReal.ofReal (U_k * (V₁ * (2 * rk) ^ (2 * n))) := by
            rw [volume_ball_cn (0 : Cn n) (mul_pos zero_lt_two hrk_pos),
              ← ENNReal.ofReal_mul hUk_nn]
      _ ≤ ENNReal.ofReal ((V₁ + 1) * (2 : ℝ) ^ (2 * n) * M * bdistWeight s b a * q ^ k) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hrk_cancel : rk ^ (-(2 * (n : ℝ) + 2 * s)) * (2 * rk) ^ (2 * n) =
                (2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (-2 * s)) ^ k * a ^ (-2 * s) := by
              have h1 : (2 * rk) ^ (2 * n) = (2 : ℝ) ^ (2 * n) * rk ^ (2 * (n : ℝ)) := by
                rw [mul_pow, ← Real.rpow_natCast rk (2 * n), Nat.cast_mul, Nat.cast_ofNat]
              have h2 : rk ^ (-(2 * (n : ℝ) + 2 * s)) * rk ^ (2 * (n : ℝ)) = rk ^ (-2 * s) := by
                rw [← Real.rpow_add hrk_pos]; congr 1; ring
              have h3 : rk ^ (-2 * s) = ((2 : ℝ) ^ (-2 * s)) ^ k * a ^ (-2 * s) := by
                dsimp [rk]
                rw [Real.mul_rpow (by positivity) ha0.le, ← Real.rpow_natCast 2 k,
                  ← Real.rpow_mul zero_le_two, mul_comm (k : ℝ) (-2 * s),
                  Real.rpow_mul zero_le_two, Real.rpow_natCast]
              calc rk ^ (-(2 * (n : ℝ) + 2 * s)) * (2 * rk) ^ (2 * n)
                  = (2 : ℝ) ^ (2 * n) * (rk ^ (-(2 * (n : ℝ) + 2 * s)) * rk ^ (2 * (n : ℝ))) := by
                      rw [h1]; ring
                _ = (2 : ℝ) ^ (2 * n) * rk ^ (-2 * s) := by rw [h2]
                _ = (2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (-2 * s)) ^ k * a ^ (-2 * s) := by
                      rw [h3]; ring
            have hU_simp : U_k * (V₁ * (2 * rk) ^ (2 * n)) =
                V₁ * (2 : ℝ) ^ (2 * n) * bdistWeight s b a *
                  (((k : ℝ) + 2) ^ (2 * b) * ((2 : ℝ) ^ (-2 * s)) ^ k) := by
              calc U_k * (V₁ * (2 * rk) ^ (2 * n))
                  = V₁ * (rk ^ (-(2 * (n : ℝ) + 2 * s)) * (2 * rk) ^ (2 * n)) *
                      (((k : ℝ) + 2) ^ (2 * b) * ell a ^ (-2 * b)) := by dsimp [U_k]; ring
                _ = V₁ * ((2 : ℝ) ^ (2 * n) * ((2 : ℝ) ^ (-2 * s)) ^ k * a ^ (-2 * s)) *
                      (((k : ℝ) + 2) ^ (2 * b) * ell a ^ (-2 * b)) := by rw [hrk_cancel]
                _ = V₁ * (2 : ℝ) ^ (2 * n) * bdistWeight s b a *
                      (((k : ℝ) + 2) ^ (2 * b) * ((2 : ℝ) ^ (-2 * s)) ^ k) := by
                      unfold bdistWeight; ring
            rw [hU_simp]
            have hw_pos : 0 < bdistWeight s b a := bdistWeight_pos ha0 ha1
            have hV_le : V₁ ≤ V₁ + 1 := le_add_of_nonneg_right zero_le_one
            calc V₁ * (2 : ℝ) ^ (2 * n) * bdistWeight s b a *
                    (((k : ℝ) + 2) ^ (2 * b) * ((2 : ℝ) ^ (-2 * s)) ^ k)
                ≤ (V₁ + 1) * (2 : ℝ) ^ (2 * n) * bdistWeight s b a * (M * q ^ k) := by
                    refine mul_le_mul ?_ hpoly_exp (by positivity) (by positivity)
                    exact mul_le_mul_of_nonneg_right
                      (mul_le_mul_of_nonneg_right hV_le (by positivity)) hw_pos.le
              _ = (V₁ + 1) * (2 : ℝ) ^ (2 * n) * M * bdistWeight s b a * q ^ k := by ring
  let A_const : ℝ := (V₁ + 1) * (2 : ℝ) ^ (2 * n) * M * bdistWeight s b a
  have hA_nn : 0 ≤ A_const := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (by positivity))
    hM_pos.le) (bdistWeight_pos ha0 ha1).le
  calc (∫⁻ y in S, ENNReal.ofReal (logGagliardoKernel n s b y))
      ≤ ∫⁻ y in ⋃ k : ℕ, B k, ENNReal.ofReal (logGagliardoKernel n s b y) :=
          lintegral_mono_set hS_sub
    _ ≤ ∑' k : ℕ, ∫⁻ y in B k, ENNReal.ofReal (logGagliardoKernel n s b y) :=
          lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (A_const * q ^ k) := ENNReal.tsum_le_tsum hshell
    _ = ENNReal.ofReal A_const * ∑' k : ℕ, (ENNReal.ofReal q) ^ k := by
          simp_rw [ENNReal.ofReal_mul hA_nn, ENNReal.ofReal_pow hq_pos.le, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal A_const * (1 - ENNReal.ofReal q)⁻¹ := by rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (C_far * bdistWeight s b a) := by
          have hsub : 1 - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
            rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hq_pos.le]
          rw [hsub, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt1), ← ENNReal.ofReal_mul hA_nn]
          congr 1; dsimp [A_const, C_far]; ring

private lemma lintegral_norm_sq_mul_logGagliardoKernel_near_le {n : ℕ} (hn : 1 ≤ n) (s b : ℝ)
    (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) :
    ∃ C_near : ℝ, 0 < C_near ∧ ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      (∫⁻ y in Metric.ball (0 : Cn n) a,
        ENNReal.ofReal (‖y‖ ^ 2) * ENNReal.ofReal (logGagliardoKernel n s b y)) ≤
        ENNReal.ofReal (C_near * a ^ 2 * bdistWeight s b a) := by
  let V₁ : ℝ := volume.real (Metric.ball (0 : Cn n) 1)
  let q : ℝ := (2 : ℝ) ^ (-(2 - 2 * s))
  have hq_pos : 0 < q := Real.rpow_pos_of_pos zero_lt_two _
  have hq_lt1 : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith [hs.2])
  let C_near : ℝ := (V₁ + 1) * (2 : ℝ) ^ (2 * n) * q * (1 - q)⁻¹
  have hC_near_pos : 0 < C_near :=
    mul_pos (mul_pos (mul_pos (by positivity) (by positivity)) hq_pos)
      (inv_pos.mpr (sub_pos.mpr hq_lt1))
  refine ⟨C_near, hC_near_pos, fun {a} ha0 ha1 => ?_⟩
  let S : Set (Cn n) := {y : Cn n | 0 < ‖y‖ ∧ ‖y‖ < a}
  have hS_meas : MeasurableSet S :=
    (measurableSet_lt measurable_const measurable_norm).inter
      (measurableSet_lt measurable_norm measurable_const)
  have hS_eq : (∫⁻ y in Metric.ball (0 : Cn n) a,
      ENNReal.ofReal (‖y‖ ^ 2) * ENNReal.ofReal (logGagliardoKernel n s b y)) =
      ∫⁻ y in S, ENNReal.ofReal (‖y‖ ^ 2 * logGagliardoKernel n s b y) := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator hS_meas]
    refine lintegral_congr fun y => ?_
    by_cases hy0 : y = 0
    · subst hy0
      have hmS : (0 : Cn n) ∉ S := fun h => lt_irrefl 0 (by simpa using h.1)
      simp [hmS]
    · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
      by_cases hya : ‖y‖ < a
      · have hm1 : y ∈ Metric.ball (0 : Cn n) a := by simpa using hya
        have hm2 : y ∈ S := ⟨hy_pos, hya⟩
        rw [Set.indicator_of_mem hm1, Set.indicator_of_mem hm2,
          ← ENNReal.ofReal_mul (sq_nonneg ‖y‖)]
      · have hm1 : y ∉ Metric.ball (0 : Cn n) a := by simpa using hya
        have hm2 : y ∉ S := fun h => hya h.2
        simp [hm1, hm2]
  rw [hS_eq]
  let A : ℕ → Set (Cn n) := fun k =>
    {y : Cn n | a / (2 : ℝ) ^ (k + 1) ≤ ‖y‖ ∧ ‖y‖ < a / (2 : ℝ) ^ k}
  have hS_sub : S ⊆ ⋃ k : ℕ, A k := by
    intro y ⟨hy0, hya⟩
    have hex : ∃ k : ℕ, a / (2 : ℝ) ^ (k + 1) ≤ ‖y‖ := by
      obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (a / ‖y‖) one_lt_two
      refine ⟨k, ?_⟩
      have hk1 : a / ‖y‖ ≤ (2 : ℝ) ^ (k + 1) :=
        hk.le.trans (pow_le_pow_right₀ one_le_two (Nat.le_succ k))
      exact (div_le_iff₀ (by positivity)).mpr ((div_le_iff₀ hy0).mp hk1 |>.trans_eq (mul_comm _ _))
    classical
    let k := Nat.find hex
    refine Set.mem_iUnion.mpr ⟨k, Nat.find_spec hex, ?_⟩
    cases hkz : k with
    | zero => simpa using hya
    | succ m =>
      have hmin := Nat.find_min hex (by omega : m < k)
      exact not_le.mp hmin
  have hshell : ∀ k : ℕ,
      (∫⁻ y in A k, ENNReal.ofReal (‖y‖ ^ 2 * logGagliardoKernel n s b y)) ≤
        ENNReal.ofReal ((V₁ + 1) * (2 : ℝ) ^ (2 * n) * q * a ^ 2 * bdistWeight s b a * q ^ k) := by
    intro k
    let rk : ℝ := a / (2 : ℝ) ^ (k + 1)
    have hrk_pos : 0 < rk := div_pos ha0 (by positivity)
    have h2rk_eq : 2 * rk = a / (2 : ℝ) ^ k := by
      dsimp [rk]; rw [pow_succ']; field_simp
    have hAk_meas : MeasurableSet (A k) :=
      (measurableSet_le measurable_const measurable_norm).inter
        (measurableSet_lt measurable_norm measurable_const)
    have hAk_sub : A k ⊆ Metric.ball (0 : Cn n) (2 * rk) := by
      intro y hy
      rw [Metric.mem_ball, dist_zero_right, h2rk_eq]
      exact hy.2
    have hpt : ∀ y ∈ A k, ‖y‖ ^ 2 * logGagliardoKernel n s b y ≤
        rk ^ (2 - 2 * (n : ℝ) - 2 * s) * ell a ^ (-2 * b) := by
      intro y hy
      have hy_pos : 0 < ‖y‖ := hrk_pos.trans_le hy.1
      have hy_lta : ‖y‖ < a := hy.2.trans_le (div_le_self ha0.le (one_le_pow₀ one_le_two))
      have hy_lt1 : ‖y‖ < 1 := hy_lta.trans_le ha1
      have hkern_eq : logGagliardoKernel n s b y =
          ‖y‖ ^ (-(2 * (n : ℝ) + 2 * s)) * ell ‖y‖ ^ (-2 * b) := by
        simp [logGagliardoKernel, hy_pos, hy_lt1]
      rw [hkern_eq, ← mul_assoc, ← Real.rpow_two ‖y‖, ← Real.rpow_add hy_pos,
        show (2 : ℝ) + -(2 * (n : ℝ) + 2 * s) = 2 - 2 * (n : ℝ) - 2 * s by ring]
      have hexp_neg : 2 - 2 * (n : ℝ) - 2 * s ≤ 0 := by
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        linarith [hs.1]
      have hr1 : ‖y‖ ^ (2 - 2 * (n : ℝ) - 2 * s) ≤ rk ^ (2 - 2 * (n : ℝ) - 2 * s) :=
        Real.rpow_le_rpow_of_nonpos hrk_pos hy.1 hexp_neg
      have hella_pos : 0 < ell a := zero_lt_one.trans_le (one_le_ell ha0 ha1)
      have hr2 : ell ‖y‖ ^ (-2 * b) ≤ ell a ^ (-2 * b) :=
        Real.rpow_le_rpow_of_nonpos hella_pos (ell_antiOn hy_pos ha0 hy_lta.le) (by linarith)
      exact mul_le_mul hr1 hr2
        (Real.rpow_nonneg (ell_pos hy_pos (hy_lt1.trans (by linarith [Real.one_lt_exp_iff.mpr zero_lt_one]))).le _)
        (Real.rpow_nonneg hrk_pos.le _)
    let U_k : ℝ := rk ^ (2 - 2 * (n : ℝ) - 2 * s) * ell a ^ (-2 * b)
    have hUk_nn : 0 ≤ U_k := mul_nonneg (Real.rpow_nonneg hrk_pos.le _)
      (Real.rpow_nonneg (zero_lt_one.trans_le (one_le_ell ha0 ha1)).le _)
    calc (∫⁻ y in A k, ENNReal.ofReal (‖y‖ ^ 2 * logGagliardoKernel n s b y))
        ≤ ∫⁻ _ in A k, ENNReal.ofReal U_k :=
            setLIntegral_mono' hAk_meas fun y hy => ENNReal.ofReal_le_ofReal (hpt y hy)
      _ = ENNReal.ofReal U_k * volume (A k) := by simp
      _ ≤ ENNReal.ofReal U_k * volume (Metric.ball (0 : Cn n) (2 * rk)) :=
            mul_le_mul_of_nonneg_left (measure_mono hAk_sub) zero_le
      _ = ENNReal.ofReal (U_k * (V₁ * (2 * rk) ^ (2 * n))) := by
            rw [volume_ball_cn (0 : Cn n) (mul_pos zero_lt_two hrk_pos),
              ← ENNReal.ofReal_mul hUk_nn]
      _ ≤ ENNReal.ofReal ((V₁ + 1) * (2 : ℝ) ^ (2 * n) * q * a ^ 2 * bdistWeight s b a * q ^ k) := by
            refine ENNReal.ofReal_le_ofReal ?_
            have hrk_cancel : rk ^ (2 - 2 * (n : ℝ) - 2 * s) * (2 * rk) ^ (2 * n) =
                (2 : ℝ) ^ (2 * n) * q * a ^ 2 * a ^ (-2 * s) * q ^ k := by
              have h1 : (2 * rk) ^ (2 * n) = (2 : ℝ) ^ (2 * n) * rk ^ (2 * (n : ℝ)) := by
                rw [mul_pow, ← Real.rpow_natCast rk (2 * n), Nat.cast_mul, Nat.cast_ofNat]
              have h2 : rk ^ (2 - 2 * (n : ℝ) - 2 * s) * rk ^ (2 * (n : ℝ)) = rk ^ (2 - 2 * s) := by
                rw [← Real.rpow_add hrk_pos]; congr 1; ring
              have h3 : rk ^ (2 - 2 * s) = a ^ 2 * a ^ (-2 * s) * (q * q ^ k) := by
                have ha_split : a ^ (2 - 2 * s) = a ^ 2 * a ^ (-2 * s) := by
                  rw [show 2 - 2 * s = 2 + (-2 * s) by ring, Real.rpow_add ha0, Real.rpow_two]
                have h2_pow : (((2 : ℝ) ^ (k + 1)) ^ (2 - 2 * s))⁻¹ = q * q ^ k := by
                  rw [← Real.rpow_neg (by positivity), ← Real.rpow_natCast 2 (k + 1),
                    ← Real.rpow_mul zero_le_two,
                    show ((k + 1 : ℕ) : ℝ) * -(2 - 2 * s) = (-(2 - 2 * s)) * (1 + (k : ℝ)) by
                      push_cast; ring,
                    Real.rpow_mul zero_le_two (-(2 - 2 * s)) (1 + (k : ℝ))]
                  change q ^ (1 + (k : ℝ)) = q * q ^ k
                  rw [Real.rpow_add hq_pos, Real.rpow_one, Real.rpow_natCast]
                dsimp [rk]
                rw [Real.div_rpow ha0.le (by positivity), div_eq_mul_inv, ha_split, h2_pow]
              calc rk ^ (2 - 2 * (n : ℝ) - 2 * s) * (2 * rk) ^ (2 * n)
                  = (2 : ℝ) ^ (2 * n) * (rk ^ (2 - 2 * (n : ℝ) - 2 * s) * rk ^ (2 * (n : ℝ))) := by
                      rw [h1]; ring
                _ = (2 : ℝ) ^ (2 * n) * rk ^ (2 - 2 * s) := by rw [h2]
                _ = (2 : ℝ) ^ (2 * n) * q * a ^ 2 * a ^ (-2 * s) * q ^ k := by
                      rw [h3]; ring
            have hU_simp : U_k * (V₁ * (2 * rk) ^ (2 * n)) =
                V₁ * (2 : ℝ) ^ (2 * n) * q * a ^ 2 * bdistWeight s b a * q ^ k := by
              calc U_k * (V₁ * (2 * rk) ^ (2 * n))
                  = V₁ * (rk ^ (2 - 2 * (n : ℝ) - 2 * s) * (2 * rk) ^ (2 * n)) *
                      ell a ^ (-2 * b) := by dsimp [U_k]; ring
                _ = V₁ * ((2 : ℝ) ^ (2 * n) * q * a ^ 2 * a ^ (-2 * s) * q ^ k) *
                      ell a ^ (-2 * b) := by rw [hrk_cancel]
                _ = V₁ * (2 : ℝ) ^ (2 * n) * q * a ^ 2 * bdistWeight s b a * q ^ k := by
                      unfold bdistWeight; ring
            rw [hU_simp]
            have hw_pos : 0 < bdistWeight s b a := bdistWeight_pos ha0 ha1
            have hV_le : V₁ ≤ V₁ + 1 := le_add_of_nonneg_right zero_le_one
            gcongr
  let A_const : ℝ := (V₁ + 1) * (2 : ℝ) ^ (2 * n) * q * a ^ 2 * bdistWeight s b a
  have hA_nn : 0 ≤ A_const := mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
    (by positivity)) hq_pos.le) (sq_nonneg a)) (bdistWeight_pos ha0 ha1).le
  calc (∫⁻ y in S, ENNReal.ofReal (‖y‖ ^ 2 * logGagliardoKernel n s b y))
      ≤ ∫⁻ y in ⋃ k : ℕ, A k, ENNReal.ofReal (‖y‖ ^ 2 * logGagliardoKernel n s b y) :=
          lintegral_mono_set hS_sub
    _ ≤ ∑' k : ℕ, ∫⁻ y in A k, ENNReal.ofReal (‖y‖ ^ 2 * logGagliardoKernel n s b y) :=
          lintegral_iUnion_le _ _
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (A_const * q ^ k) := ENNReal.tsum_le_tsum hshell
    _ = ENNReal.ofReal A_const * ∑' k : ℕ, (ENNReal.ofReal q) ^ k := by
          simp_rw [ENNReal.ofReal_mul hA_nn, ENNReal.ofReal_pow hq_pos.le, ENNReal.tsum_mul_left]
    _ = ENNReal.ofReal A_const * (1 - ENNReal.ofReal q)⁻¹ := by rw [ENNReal.tsum_geometric]
    _ = ENNReal.ofReal (C_near * a ^ 2 * bdistWeight s b a) := by
          have hsub : 1 - ENNReal.ofReal q = ENNReal.ofReal (1 - q) := by
            rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hq_pos.le]
          rw [hsub, ← ENNReal.ofReal_inv_of_pos (sub_pos.mpr hq_lt1), ← ENNReal.ofReal_mul hA_nn]
          congr 1; dsimp [A_const, C_near]; ring

/-! ### Part C: Smooth radial mollifier invariance and interior difference estimate -/

private noncomputable def radialProfile (t : ℝ) : ℝ :=
  Real.smoothTransition (8 * (t - 1 / 4)) * Real.smoothTransition (8 * (3 / 4 - t))

private lemma contDiff_radialProfile : ContDiff ℝ ∞ radialProfile :=
  ((Real.smoothTransition.contDiff (n := ⊤)).comp
    (contDiff_const.mul (contDiff_id.sub contDiff_const))).mul
    ((Real.smoothTransition.contDiff (n := ⊤)).comp
      (contDiff_const.mul (contDiff_const.sub contDiff_id)))

private lemma radialProfile_nonneg (t : ℝ) : 0 ≤ radialProfile t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

private lemma radialProfile_eq_zero_of_le {t : ℝ} (ht : t ≤ 1 / 4) : radialProfile t = 0 := by
  unfold radialProfile
  have h0 : Real.smoothTransition (8 * (t - 1 / 4)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [h0, zero_mul]

private lemma radialProfile_eq_zero_of_ge {t : ℝ} (ht : 3 / 4 ≤ t) : radialProfile t = 0 := by
  unfold radialProfile
  have h0 : Real.smoothTransition (8 * (3 / 4 - t)) = 0 :=
    Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [h0, mul_zero]

private lemma radialProfile_eq_one {t : ℝ} (ht1 : 3 / 8 ≤ t) (ht2 : t ≤ 5 / 8) :
    radialProfile t = 1 := by
  unfold radialProfile
  have h1 : Real.smoothTransition (8 * (t - 1 / 4)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  have h2 : Real.smoothTransition (8 * (3 / 4 - t)) = 1 :=
    Real.smoothTransition.one_of_one_le (by linarith)
  rw [h1, h2, mul_one]

private noncomputable def rawKernel (n : ℕ) (y : Cn n) : ℝ :=
  radialProfile (‖y‖ ^ 2)

private lemma contDiff_rawKernel (n : ℕ) : ContDiff ℝ ∞ (rawKernel n) :=
  contDiff_radialProfile.comp (contDiff_norm_sq ℝ)

private lemma rawKernel_nonneg (n : ℕ) (y : Cn n) : 0 ≤ rawKernel n y :=
  radialProfile_nonneg _

private lemma rawKernel_eq_zero_of_ge {n : ℕ} {y : Cn n} (hy : 7 / 8 ≤ ‖y‖) :
    rawKernel n y = 0 :=
  radialProfile_eq_zero_of_ge (by nlinarith)

private lemma hasCompactSupport_rawKernel (n : ℕ) : HasCompactSupport (rawKernel n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cn n) 1) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hy (rawKernel_eq_zero_of_ge (by linarith))

private lemma rawKernel_integral_pos {n : ℕ} (hn : 1 ≤ n) :
    0 < ∫ y : Cn n, rawKernel n y := by
  let e₀ : Cn n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let y₀ : Cn n := (7 / 10 : ℝ) • e₀
  have hy₀ : ‖y₀‖ = 7 / 10 := by
    dsimp [y₀]
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), he₀, mul_one]
  let B₀ : Set (Cn n) := Metric.ball y₀ (1 / 20)
  have hB₀_one : ∀ y ∈ B₀, rawKernel n y = 1 := by
    intro y hy
    rw [Metric.mem_ball, dist_eq_norm] at hy
    have habs : |‖y‖ - ‖y₀‖| < 1 / 20 := (abs_norm_sub_norm_le y y₀).trans_lt hy
    rw [hy₀] at habs
    obtain ⟨h1, h2⟩ := abs_lt.mp habs
    exact radialProfile_eq_one (by nlinarith) (by nlinarith)
  have hint : Integrable (rawKernel n) volume :=
    (contDiff_rawKernel n).continuous.integrable_of_hasCompactSupport (hasCompactSupport_rawKernel n)
  have hB₀_pos : 0 < volume.real B₀ :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (by norm_num))).ne'
      measure_ball_lt_top.ne
  have hB₀_eq : ∫ y in B₀, rawKernel n y = volume.real B₀ := by
    calc ∫ y in B₀, rawKernel n y
        = ∫ _ in B₀, (1 : ℝ) := setIntegral_congr_fun measurableSet_ball hB₀_one
      _ = volume.real B₀ := by simp
  exact hB₀_pos.trans_le (hB₀_eq ▸ setIntegral_le_integral hint
    (Filter.Eventually.of_forall (rawKernel_nonneg n)))

private noncomputable def mollifierProfile (n : ℕ) (t : ℝ) : ℝ :=
  (∫ y : Cn n, rawKernel n y)⁻¹ * radialProfile t

private lemma contDiff_mollifierProfile (n : ℕ) : ContDiff ℝ ∞ (mollifierProfile n) :=
  contDiff_const.mul contDiff_radialProfile

private lemma mollifierProfile_nonneg {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    0 ≤ mollifierProfile n t :=
  mul_nonneg (inv_nonneg.mpr (rawKernel_integral_pos hn).le) (radialProfile_nonneg t)

private lemma mollifierProfile_eq_zero_of_le (n : ℕ) {t : ℝ} (ht : t ≤ 1 / 4) :
    mollifierProfile n t = 0 := by
  simp [mollifierProfile, radialProfile_eq_zero_of_le ht]

private lemma mollifierProfile_eq_zero_of_ge (n : ℕ) {t : ℝ} (ht : 3 / 4 ≤ t) :
    mollifierProfile n t = 0 := by
  simp [mollifierProfile, radialProfile_eq_zero_of_ge ht]

private noncomputable def unitMollifier (n : ℕ) (y : Cn n) : ℝ :=
  mollifierProfile n (‖y‖ ^ 2)

private lemma contDiff_unitMollifier (n : ℕ) : ContDiff ℝ ∞ (unitMollifier n) :=
  (contDiff_mollifierProfile n).comp (contDiff_norm_sq ℝ)

private lemma hasCompactSupport_unitMollifier (n : ℕ) : HasCompactSupport (unitMollifier n) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cn n) 1) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hy (mollifierProfile_eq_zero_of_ge n (by nlinarith))

private lemma integral_unitMollifier {n : ℕ} (hn : 1 ≤ n) :
    ∫ y : Cn n, unitMollifier n y = 1 := by
  unfold unitMollifier mollifierProfile
  change ∫ y : Cn n, (∫ z : Cn n, rawKernel n z)⁻¹ * rawKernel n y = 1
  rw [integral_const_mul, inv_mul_cancel₀ (rawKernel_integral_pos hn).ne']

private noncomputable def mollifier (n : ℕ) (r : ℝ) (y : Cn n) : ℝ :=
  (r ^ (2 * n))⁻¹ * mollifierProfile n (‖y‖ ^ 2 / r ^ 2)

private lemma mollifier_eq_scale (n : ℕ) {r : ℝ} (hr : 0 < r) (y : Cn n) :
    mollifier n r y = (r ^ (2 * n))⁻¹ * unitMollifier n (r⁻¹ • y) := by
  unfold mollifier unitMollifier
  congr 2
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), mul_pow, inv_pow, div_eq_inv_mul]

private lemma contDiff_mollifier (n : ℕ) {r : ℝ} (_hr : 0 < r) :
    ContDiff ℝ ∞ (mollifier n r) :=
  contDiff_const.mul ((contDiff_mollifierProfile n).comp ((contDiff_norm_sq ℝ).div_const _))

private lemma mollifier_nonneg {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) (y : Cn n) :
    0 ≤ mollifier n r y :=
  mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _)) (mollifierProfile_nonneg hn _)

private lemma mollifier_eq_zero_of_le_norm (n : ℕ) {r : ℝ} (hr : 0 < r) {y : Cn n}
    (hy : (7 / 8) * r ≤ ‖y‖) : mollifier n r y = 0 := by
  unfold mollifier
  have hge : 3 / 4 ≤ ‖y‖ ^ 2 / r ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hr)]
    nlinarith
  rw [mollifierProfile_eq_zero_of_ge n hge, mul_zero]

private lemma hasCompactSupport_mollifier (n : ℕ) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (mollifier n r) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Cn n) r) ?_
  intro y hy
  rw [Function.mem_support] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra hlt
  push Not at hlt
  exact hy (mollifier_eq_zero_of_le_norm n hr (by linarith))

private lemma integral_mollifier {n : ℕ} (hn : 1 ≤ n) {r : ℝ} (hr : 0 < r) :
    ∫ y : Cn n, mollifier n r y = 1 := by
  simp_rw [mollifier_eq_scale n hr]
  rw [integral_const_mul, Measure.integral_comp_inv_smul_of_nonneg volume (unitMollifier n) hr.le,
    finrank_real_cn n, integral_unitMollifier hn, smul_eq_mul, mul_one,
    inv_mul_cancel₀ (pow_ne_zero _ hr.ne')]

private lemma exists_lipschitz_of_contDiff_compactSupport {n : ℕ} {g : Cn n → ℝ}
    (hg : ContDiff ℝ ∞ g) (hc : HasCompactSupport g) :
    ∃ L : ℝ, 0 < L ∧ ∀ x y : Cn n, |g x - g y| ≤ L * ‖x - y‖ := by
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  have hg_diff : Differentiable ℝ g := hg1.differentiable one_ne_zero
  have hdf_cont : Continuous (fun y => ‖fderiv ℝ g y‖) :=
    (hg1.continuous_fderiv one_ne_zero).norm
  have hdf_cs : HasCompactSupport (fun y => ‖fderiv ℝ g y‖) := by
    refine HasCompactSupport.of_support_subset_isCompact hc ?_
    intro x hx
    rw [Function.mem_support] at hx
    by_contra hnot
    have hzero : g =ᶠ[nhds x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hdf0 : fderiv ℝ g x = 0 :=
      ((hasFDerivAt_const (0 : ℝ) x).congr_of_eventuallyEq hzero).fderiv
    exact hx (by simp [hdf0])
  obtain ⟨M, hM_raw⟩ := hdf_cont.bounded_above_of_compact_support hdf_cs
  let L : ℝ := max M 0 + 1
  have hL_pos : 0 < L := by dsimp [L]; positivity
  have hM : ∀ y, ‖fderiv ℝ g y‖ ≤ L := fun y => by
    have h1 : ‖fderiv ℝ g y‖ ≤ M := by simpa using hM_raw y
    have h2 : M ≤ max M 0 := le_max_left M 0
    dsimp [L]; linarith
  refine ⟨L, hL_pos, fun x y => ?_⟩
  simpa [Real.norm_eq_abs] using
    Convex.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hg_diff z)
      (fun z _ => hM z) convex_univ (Set.mem_univ y) (Set.mem_univ x)

private lemma exists_mollifier_lipschitz (n : ℕ) :
    ∃ L_moll : ℝ, 0 < L_moll ∧
      ∀ {r : ℝ}, 0 < r → ∀ w₁ w₂ : Cn n,
        |mollifier n r w₁ - mollifier n r w₂| ≤
          L_moll * (r ^ (2 * n + 1))⁻¹ * ‖w₁ - w₂‖ := by
  obtain ⟨L, hL, hLip⟩ := exists_lipschitz_of_contDiff_compactSupport
    (contDiff_unitMollifier n) (hasCompactSupport_unitMollifier n)
  refine ⟨L, hL, fun {r} hr w₁ w₂ => ?_⟩
  rw [mollifier_eq_scale n hr w₁, mollifier_eq_scale n hr w₂, ← mul_sub, abs_mul,
    abs_of_pos (inv_pos.mpr (pow_pos hr _))]
  calc (r ^ (2 * n))⁻¹ * |unitMollifier n (r⁻¹ • w₁) - unitMollifier n (r⁻¹ • w₂)|
      ≤ (r ^ (2 * n))⁻¹ * (L * ‖r⁻¹ • w₁ - r⁻¹ • w₂‖) :=
          mul_le_mul_of_nonneg_left (hLip _ _) (inv_nonneg.mpr (pow_nonneg hr.le _))
    _ = L * (r ^ (2 * n + 1))⁻¹ * ‖w₁ - w₂‖ := by
          rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
            pow_succ, mul_inv]
          ring

private lemma contDiff_infty_antideriv {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (a : ℝ) :
    ContDiff ℝ ∞ (fun t => ∫ s in a..t, g s) ∧ deriv (fun t => ∫ s in a..t, g s) = g := by
  have hderiv : deriv (fun t => ∫ s in a..t, g s) = g := by
    ext t
    exact intervalIntegral.deriv_integral_right (hg.continuous.intervalIntegrable a t)
      hg.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter hg.continuous.continuousAt
  refine ⟨contDiff_infty_iff_deriv.mpr
    ⟨intervalIntegral.differentiable_integral_of_continuous hg.continuous, ?_⟩, hderiv⟩
  rwa [hderiv]

private lemma fderiv_radial_apply {n : ℕ} {H : ℝ → ℝ} (hH : Differentiable ℝ H)
    (x z v : Cn n) :
    fderiv ℝ (fun w : Cn n => (H (‖w - x‖ ^ 2) : ℂ)) z v =
      ((2 * @inner ℝ (Cn n) _ (z - x) v : ℝ) : ℂ) * Complex.ofReal (deriv H (‖z - x‖ ^ 2)) := by
  let S : Cn n → ℝ := fun w => ‖w - x‖ ^ 2
  have hS : HasFDerivAt S (2 • (innerSL ℝ (z - x)).comp (ContinuousLinearMap.id ℝ (Cn n))) z :=
    ((hasFDerivAt_id z).sub_const x).norm_sq
  have hH_fd : HasFDerivAt H
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv H (S z))) (S z) :=
    (hH (S z)).hasDerivAt.hasFDerivAt
  have h_comp : HasFDerivAt (fun w : Cn n => (H (S w) : ℂ))
      (Complex.ofRealCLM.comp
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv H (S z))).comp
          (2 • (innerSL ℝ (z - x)).comp (ContinuousLinearMap.id ℝ (Cn n))))) z :=
    Complex.ofRealCLM.hasFDerivAt.comp z (hH_fd.comp z hS)
  have hval := congrArg (fun L : Cn n →L[ℝ] ℂ => L v) h_comp.fderiv
  dsimp only [S] at hval ⊢
  rw [hval]
  have hlhs : (Complex.ofRealCLM.comp
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv H (‖z - x‖ ^ 2))).comp
        (2 • (innerSL ℝ (z - x)).comp (ContinuousLinearMap.id ℝ (Cn n))))) v =
      2 * (((inner ℂ z v).re : ℂ) * Complex.ofReal (deriv H (‖z - x‖ ^ 2)) -
        ((inner ℂ x v).re : ℂ) * Complex.ofReal (deriv H (‖z - x‖ ^ 2))) := by simp
  have hrhs : ((2 * @inner ℝ (Cn n) _ (z - x) v : ℝ) : ℂ) *
      Complex.ofReal (deriv H (‖z - x‖ ^ 2)) =
      2 * (((inner ℂ z v).re : ℂ) - ((inner ℂ x v).re : ℂ)) *
        Complex.ofReal (deriv H (‖z - x‖ ^ 2)) := by simp [inner_sub_left]
  rw [hlhs, hrhs]
  ring

private lemma dbarPartial_radial {n : ℕ} {H : ℝ → ℝ} (hH : Differentiable ℝ H)
    (j : Fin n) (x z : Cn n) :
    dbarPartial j (fun w : Cn n => (H (‖w - x‖ ^ 2) : ℂ)) z =
      (z j - x j) * Complex.ofReal (deriv H (‖z - x‖ ^ 2)) := by
  unfold dbarPartial
  rw [fderiv_radial_apply hH x z (EuclideanSpace.single j 1),
    fderiv_radial_apply hH x z (EuclideanSpace.single j Complex.I)]
  have hre : @inner ℝ (Cn n) _ (z - x) (EuclideanSpace.single j (1 : ℂ)) = (z j - x j).re := by
    simp [real_inner_cn, EuclideanSpace.inner_single_right]
  have him : @inner ℝ (Cn n) _ (z - x) (EuclideanSpace.single j Complex.I) = (z j - x j).im := by
    simp [real_inner_cn, EuclideanSpace.inner_single_right]; ring
  rw [hre, him]
  have hcx : ((z j - x j).re : ℂ) + Complex.I * ((z j - x j).im : ℂ) = z j - x j := by
    simpa [mul_comm Complex.I] using Complex.re_add_im (z j - x j)
  calc (1 / 2 : ℂ) * (((2 * (z j - x j).re : ℝ) : ℂ) * Complex.ofReal (deriv H (‖z - x‖ ^ 2)) +
          Complex.I * (((2 * (z j - x j).im : ℝ) : ℂ) * Complex.ofReal (deriv H (‖z - x‖ ^ 2))))
      = (((z j - x j).re : ℂ) + Complex.I * ((z j - x j).im : ℂ)) *
          Complex.ofReal (deriv H (‖z - x‖ ^ 2)) := by push_cast; ring
    _ = (z j - x j) * Complex.ofReal (deriv H (‖z - x‖ ^ 2)) := by rw [hcx]

private lemma dPartial_radial {n : ℕ} {H : ℝ → ℝ} (hH : Differentiable ℝ H)
    (j : Fin n) (x z : Cn n) :
    dPartial j (fun w : Cn n => (H (‖w - x‖ ^ 2) : ℂ)) z =
      starRingEnd ℂ (z j - x j) * Complex.ofReal (deriv H (‖z - x‖ ^ 2)) := by
  unfold dPartial
  rw [fderiv_radial_apply hH x z (EuclideanSpace.single j 1),
    fderiv_radial_apply hH x z (EuclideanSpace.single j Complex.I)]
  have hre : @inner ℝ (Cn n) _ (z - x) (EuclideanSpace.single j (1 : ℂ)) = (z j - x j).re := by
    simp [real_inner_cn, EuclideanSpace.inner_single_right]
  have him : @inner ℝ (Cn n) _ (z - x) (EuclideanSpace.single j Complex.I) = (z j - x j).im := by
    simp [real_inner_cn, EuclideanSpace.inner_single_right]; ring
  rw [hre, him]
  have hcx : ((z j - x j).re : ℂ) - Complex.I * ((z j - x j).im : ℂ) =
      starRingEnd ℂ (z j - x j) := by
    apply Complex.ext
    · simp
    · simp; ring
  calc (1 / 2 : ℂ) * (((2 * (z j - x j).re : ℝ) : ℂ) * Complex.ofReal (deriv H (‖z - x‖ ^ 2)) -
          Complex.I * (((2 * (z j - x j).im : ℝ) : ℂ) * Complex.ofReal (deriv H (‖z - x‖ ^ 2))))
      = (((z j - x j).re : ℂ) - Complex.I * ((z j - x j).im : ℂ)) *
          Complex.ofReal (deriv H (‖z - x‖ ^ 2)) := by push_cast; ring
    _ = starRingEnd ℂ (z j - x j) * Complex.ofReal (deriv H (‖z - x‖ ^ 2)) := by rw [hcx]

private lemma dPartial_mul {n : ℕ} {f₁ f₂ : Cn n → ℂ} {z : Cn n}
    (hf₁ : DifferentiableAt ℝ f₁ z) (hf₂ : DifferentiableAt ℝ f₂ z) (j : Fin n) :
    dPartial j (fun w => f₁ w * f₂ w) z =
      dPartial j f₁ z * f₂ z + f₁ z * dPartial j f₂ z := by
  have hmul : HasFDerivAt (fun w => f₁ w * f₂ w)
      (f₁ z • fderiv ℝ f₂ z + f₂ z • fderiv ℝ f₁ z) z := hf₁.hasFDerivAt.mul hf₂.hasFDerivAt
  have hv : ∀ v : Cn n, fderiv ℝ (fun w => f₁ w * f₂ w) z v =
      f₁ z * fderiv ℝ f₂ z v + f₂ z * fderiv ℝ f₁ z v := fun v => by
    simpa using congrArg (fun L : Cn n →L[ℝ] ℂ => L v) hmul.fderiv
  unfold dPartial
  rw [hv (EuclideanSpace.single j 1), hv (EuclideanSpace.single j Complex.I)]
  ring

private lemma dPartial_coord_sub {n : ℕ} (j : Fin n) (x z : Cn n) :
    dPartial j (fun w : Cn n => w j - x j) z = 1 := by
  let P : Cn n →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ
  have hfd : HasFDerivAt (fun w : Cn n => w j - x j) P z := (P.hasFDerivAt).sub_const (x j)
  have hv : ∀ v : Cn n, fderiv ℝ (fun w : Cn n => w j - x j) z v = v j := fun v => by
    simpa [P] using congrArg (fun L : Cn n →L[ℝ] ℂ => L v) hfd.fderiv
  unfold dPartial
  rw [hv (EuclideanSpace.single j 1), hv (EuclideanSpace.single j Complex.I)]
  simp
  norm_num

private lemma sum_dPartial_dbarPartial_radial {n : ℕ} {G : ℝ → ℝ} (hG : ContDiff ℝ ∞ G)
    (x z : Cn n) :
    ∑ j : Fin n, dPartial j (dbarPartial j (fun w : Cn n => (G (‖w - x‖ ^ 2) : ℂ))) z =
      ((deriv (deriv G) (‖z - x‖ ^ 2) * ‖z - x‖ ^ 2 +
        (n : ℝ) * deriv G (‖z - x‖ ^ 2) : ℝ) : ℂ) := by
  have hG_diff : Differentiable ℝ G := hG.differentiable (by simp)
  have hG'_cd : ContDiff ℝ ∞ (deriv G) := (contDiff_infty_iff_deriv.mp hG).2
  have hG'_diff : Differentiable ℝ (deriv G) := hG'_cd.differentiable (by simp)
  have hterm : ∀ j : Fin n,
      dPartial j (dbarPartial j (fun w : Cn n => (G (‖w - x‖ ^ 2) : ℂ))) z =
        Complex.ofReal (deriv G (‖z - x‖ ^ 2)) +
          ((‖z j - x j‖ ^ 2 : ℝ) : ℂ) * Complex.ofReal (deriv (deriv G) (‖z - x‖ ^ 2)) := by
    intro j
    have hdbar : dbarPartial j (fun w : Cn n => (G (‖w - x‖ ^ 2) : ℂ)) =
        fun w : Cn n => (w j - x j) * Complex.ofReal (deriv G (‖w - x‖ ^ 2)) := by
      ext w; exact dbarPartial_radial hG_diff j x w
    let P : Cn n →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) j).restrictScalars ℝ
    have hf₁_diff : DifferentiableAt ℝ (fun w : Cn n => w j - x j) z :=
      ((P.hasFDerivAt).sub_const (x j)).differentiableAt
    have hf₂_diff : DifferentiableAt ℝ (fun w : Cn n => Complex.ofReal (deriv G (‖w - x‖ ^ 2))) z :=
      (Complex.ofRealCLM.contDiff.comp (hG'_cd.comp (contDiff_norm_sq ℝ
        |>.comp (contDiff_id.sub contDiff_const)))).differentiable (by simp) z
    rw [hdbar, dPartial_mul hf₁_diff hf₂_diff j, dPartial_coord_sub j x z,
      dPartial_radial hG'_diff j x z, one_mul, ← mul_assoc, Complex.mul_conj']
    push_cast; rfl
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.sum_mul]
  have hnorm_sum : ∑ j : Fin n, ((‖z j - x j‖ ^ 2 : ℝ) : ℂ) = ((‖z - x‖ ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_sum, PiLp.norm_sq_eq_of_L2]
    rfl
  rw [hnorm_sum]
  push_cast
  ring

private lemma exists_radial_potential {n : ℕ} (hn : 1 ≤ n) {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ G : ℝ → ℝ, ContDiff ℝ ∞ G ∧
      (∀ t : ℝ, (3 / 4) * r₂ ^ 2 ≤ t → G t = 0) ∧
      ∀ t : ℝ, deriv (deriv G) t * t + (n : ℝ) * deriv G t =
        (r₁ ^ (2 * n))⁻¹ * mollifierProfile n (t / r₁ ^ 2) -
          (r₂ ^ (2 * n))⁻¹ * mollifierProfile n (t / r₂ ^ 2) := by
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  let g₀ : ℝ → ℝ := fun u => u ^ (n - 1) * mollifierProfile n u
  let f : ℝ → ℝ := fun t =>
    (r₁ ^ (2 * n))⁻¹ * mollifierProfile n (t / r₁ ^ 2) -
      (r₂ ^ (2 * n))⁻¹ * mollifierProfile n (t / r₂ ^ 2)
  have hf_cd : ContDiff ℝ ∞ f :=
    (contDiff_const.mul ((contDiff_mollifierProfile n).comp (contDiff_id.div_const _))).sub
      (contDiff_const.mul ((contDiff_mollifierProfile n).comp (contDiff_id.div_const _)))
  have hf_zero_low : ∀ s : ℝ, s ≤ r₁ ^ 2 / 4 → f s = 0 := by
    intro s hs
    have hs1 : s / r₁ ^ 2 ≤ 1 / 4 := (div_le_iff₀ (sq_pos_of_pos hr₁)).mpr (by linarith)
    have hr12_sq : r₁ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr₁.le hr₁₂.le 2
    have hs2 : s / r₂ ^ 2 ≤ 1 / 4 := (div_le_iff₀ (sq_pos_of_pos hr₂)).mpr (by linarith)
    dsimp [f]
    rw [mollifierProfile_eq_zero_of_le n hs1, mollifierProfile_eq_zero_of_le n hs2]
    ring
  let H : ℝ → ℝ := fun t => ∫ s in (0 : ℝ)..t, s ^ (n - 1) * f s
  have h_integrand_cd : ContDiff ℝ ∞ (fun s : ℝ => s ^ (n - 1) * f s) :=
    (contDiff_id.pow (n - 1)).mul hf_cd
  obtain ⟨hH_cd, hH_deriv⟩ := contDiff_infty_antideriv h_integrand_cd 0
  have hH_low : ∀ t : ℝ, t < r₁ ^ 2 / 4 → H t = 0 := by
    intro t ht
    dsimp [H]
    have hcongr : Set.EqOn (fun s : ℝ => s ^ (n - 1) * f s) (fun _ => 0) (Set.uIcc 0 t) := by
      intro s hs
      have hs_le : s ≤ max 0 t := hs.2
      have hmax : max 0 t ≤ r₁ ^ 2 / 4 := max_le (by positivity) ht.le
      simp [hf_zero_low s (hs_le.trans hmax)]
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  have h_scale_int : ∀ {r : ℝ}, 0 < r → ∀ {t : ℝ}, (3 / 4) * r ^ 2 ≤ t →
      (∫ s in (0 : ℝ)..t, s ^ (n - 1) * ((r ^ (2 * n))⁻¹ * mollifierProfile n (s / r ^ 2))) =
        ∫ u : ℝ, g₀ u := by
    intro r hr t ht
    have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr
    have ht_nn : 0 ≤ t := le_trans (by positivity) ht
    have hpt : ∀ s : ℝ,
        s ^ (n - 1) * ((r ^ (2 * n))⁻¹ * mollifierProfile n (s / r ^ 2)) =
          (r ^ 2)⁻¹ * g₀ (s / r ^ 2) := by
      intro s
      have hpow_r : (r ^ 2) ^ (n - 1) * r ^ 2 = r ^ (2 * n) := by
        rw [← pow_succ, Nat.sub_add_cancel hn, ← pow_mul]
      dsimp [g₀]
      rw [div_pow, ← hpow_r]
      have hr2_ne : r ^ 2 ≠ 0 := hr2_pos.ne'
      have hr2n_ne : (r ^ 2) ^ (n - 1) ≠ 0 := pow_ne_zero _ hr2_ne
      field_simp [hr2_ne, hr2n_ne]
    rw [intervalIntegral.integral_of_le ht_nn,
      setIntegral_eq_integral_of_forall_compl_eq_zero fun s hs => by
        rw [Set.mem_Ioc, not_and_or, not_lt, not_le] at hs
        rcases hs with hs0 | hts
        · have hle : s / r ^ 2 ≤ 1 / 4 :=
            (div_le_iff₀ hr2_pos).mpr (hs0.trans (by positivity))
          simp [mollifierProfile_eq_zero_of_le n hle]
        · have hge : 3 / 4 ≤ s / r ^ 2 :=
            (le_div_iff₀ hr2_pos).mpr (ht.trans hts.le)
          simp [mollifierProfile_eq_zero_of_ge n hge]]
    simp_rw [hpt]
    rw [integral_const_mul, Measure.integral_comp_div g₀ (r ^ 2), abs_of_pos hr2_pos,
      smul_eq_mul, inv_mul_cancel_left₀ hr2_pos.ne']
  have hH_high : ∀ t : ℝ, (3 / 4) * r₂ ^ 2 ≤ t → H t = 0 := by
    intro t ht
    have hr12_sq : r₁ ^ 2 ≤ r₂ ^ 2 := pow_le_pow_left₀ hr₁.le hr₁₂.le 2
    have ht1 : (3 / 4) * r₁ ^ 2 ≤ t := by linarith
    have hc1 : Continuous (fun s : ℝ =>
        s ^ (n - 1) * ((r₁ ^ (2 * n))⁻¹ * mollifierProfile n (s / r₁ ^ 2))) :=
      (continuous_id.pow (n - 1)).mul
        (continuous_const.mul (((contDiff_mollifierProfile n).continuous).comp
          (continuous_id.div_const _)))
    have hc2 : Continuous (fun s : ℝ =>
        s ^ (n - 1) * ((r₂ ^ (2 * n))⁻¹ * mollifierProfile n (s / r₂ ^ 2))) :=
      (continuous_id.pow (n - 1)).mul
        (continuous_const.mul (((contDiff_mollifierProfile n).continuous).comp
          (continuous_id.div_const _)))
    have hsplit : (fun s : ℝ => s ^ (n - 1) * f s) = fun s =>
        s ^ (n - 1) * ((r₁ ^ (2 * n))⁻¹ * mollifierProfile n (s / r₁ ^ 2)) -
          s ^ (n - 1) * ((r₂ ^ (2 * n))⁻¹ * mollifierProfile n (s / r₂ ^ 2)) := by
      ext s; dsimp [f]; ring
    dsimp [H]
    rw [hsplit, intervalIntegral.integral_sub (hc1.intervalIntegrable 0 t)
      (hc2.intervalIntegrable 0 t), h_scale_int hr₁ ht1, h_scale_int hr₂ ht, sub_self]
  let K : ℝ → ℝ := fun t => if t ≤ r₁ ^ 2 / 8 then 0 else (t ^ n)⁻¹ * H t
  have hK_low : ∀ t : ℝ, t < r₁ ^ 2 / 4 → K t = 0 := by
    intro t ht
    dsimp [K]
    split_ifs with hle
    · rfl
    · rw [hH_low t ht, mul_zero]
  have hK_cd : ContDiff ℝ ∞ K := by
    rw [contDiff_iff_contDiffAt]
    intro t₀
    by_cases ht₀ : t₀ < r₁ ^ 2 / 4
    · have hev : K =ᶠ[nhds t₀] 0 := by
        filter_upwards [gt_mem_nhds ht₀] with t ht
        exact hK_low t ht
      exact contDiffAt_const.congr_of_eventuallyEq hev
    · push Not at ht₀
      have ht₀_gt : r₁ ^ 2 / 8 < t₀ := by
        have : 0 < r₁ ^ 2 := sq_pos_of_pos hr₁
        linarith
      have ht₀_pos : 0 < t₀ := lt_trans (by positivity) ht₀_gt
      have hev : K =ᶠ[nhds t₀] fun t => (t ^ n)⁻¹ * H t := by
        filter_upwards [lt_mem_nhds ht₀_gt] with t ht
        simp [K, not_le.mpr ht]
      exact (((contDiffAt_id.pow n).inv (pow_ne_zero n ht₀_pos.ne')).mul
        hH_cd.contDiffAt).congr_of_eventuallyEq hev
  have hK_high : ∀ t : ℝ, (3 / 4) * r₂ ^ 2 ≤ t → K t = 0 := by
    intro t ht
    dsimp [K]
    split_ifs with hle
    · rfl
    · rw [hH_high t ht, mul_zero]
  have hK_ode : ∀ t : ℝ, deriv K t * t + (n : ℝ) * K t = f t := by
    intro t
    by_cases ht : t < r₁ ^ 2 / 4
    · have hev : K =ᶠ[nhds t] 0 := by
        filter_upwards [gt_mem_nhds ht] with u hu
        exact hK_low u hu
      have hd0 : deriv K t = 0 := ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev).deriv
      rw [hd0, hK_low t ht, hf_zero_low t ht.le]
      ring
    · push Not at ht
      have ht_gt : r₁ ^ 2 / 8 < t := by
        have : 0 < r₁ ^ 2 := sq_pos_of_pos hr₁
        linarith
      have ht_pos : 0 < t := lt_trans (by positivity) ht_gt
      have hev_prod : (fun u : ℝ => u ^ n * K u) =ᶠ[nhds t] H := by
        filter_upwards [lt_mem_nhds ht_gt] with u hu
        have hu_pos : 0 < u := lt_trans (by positivity) hu
        have hnot : ¬ u ≤ r₁ ^ 2 / 8 := not_le.mpr hu
        simp [K, hnot, mul_inv_cancel_left₀ (pow_ne_zero n hu_pos.ne')]
      have hd_lhs : HasDerivAt (fun u : ℝ => u ^ n * K u)
          ((n : ℝ) * t ^ (n - 1) * K t + t ^ n * deriv K t) t :=
        (hasDerivAt_pow n t).mul ((hK_cd.differentiable (by simp)) t).hasDerivAt
      have hd_rhs : HasDerivAt (fun u : ℝ => u ^ n * K u) (t ^ (n - 1) * f t) t := by
        have hdH : HasDerivAt H (deriv H t) t := ((hH_cd.differentiable (by simp)) t).hasDerivAt
        rw [hH_deriv] at hdH
        exact hdH.congr_of_eventuallyEq hev_prod
      have heq := hd_lhs.unique hd_rhs
      have hpow_n : t ^ n = t ^ (n - 1) * t := by
        conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
      have hfac : t ^ (n - 1) * (deriv K t * t + (n : ℝ) * K t) = t ^ (n - 1) * f t := by
        calc t ^ (n - 1) * (deriv K t * t + (n : ℝ) * K t)
            = (n : ℝ) * t ^ (n - 1) * K t + (t ^ (n - 1) * t) * deriv K t := by ring
          _ = (n : ℝ) * t ^ (n - 1) * K t + t ^ n * deriv K t := by rw [← hpow_n]
          _ = t ^ (n - 1) * f t := heq
      exact mul_left_cancel₀ (pow_ne_zero (n - 1) ht_pos.ne') hfac
  let G : ℝ → ℝ := fun t => ∫ τ in r₂ ^ 2..t, K τ
  obtain ⟨hG_cd, hG_deriv⟩ := contDiff_infty_antideriv hK_cd (r₂ ^ 2)
  refine ⟨G, hG_cd, ?_, ?_⟩
  · intro t ht
    dsimp [G]
    have hcongr : Set.EqOn K (fun _ => 0) (Set.uIcc (r₂ ^ 2) t) := by
      intro τ hτ
      have hmin : (3 / 4) * r₂ ^ 2 ≤ min (r₂ ^ 2) t :=
        le_min (by nlinarith [sq_pos_of_pos hr₂]) ht
      exact hK_high τ (hmin.trans hτ.1)
    rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_zero]
  · intro t
    rw [hG_deriv]
    exact hK_ode t

private lemma mollifier_integral_eq_of_isHarmonicOn {n : ℕ} (hn : 1 ≤ n) {U : Set (Cn n)}
    (f : L2Fn n) (hf_harm : IsHarmonicOn U ((f : L2Fn n) : Cn n → ℂ))
    {x : Cn n} {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hb₁ : Metric.ball x r₁ ⊆ U) (hb₂ : Metric.ball x r₂ ⊆ U) :
    (∫ z, ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n r₁ (z - x) : ℂ)) =
      ∫ z, ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n r₂ (z - x) : ℂ) := by
  have hlt : ∀ {a b : ℝ}, 0 < a → a < b → Metric.ball x b ⊆ U →
      (∫ z, ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n a (z - x) : ℂ)) =
        ∫ z, ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n b (z - x) : ℂ) := by
    intro a b ha hab hbb
    have hb_pos : 0 < b := ha.trans hab
    obtain ⟨G, hG_cd, hG_high, hG_ode⟩ := exists_radial_potential hn ha hab
    let χ : Cn n → ℝ := fun z => G (‖z - x‖ ^ 2)
    have hχ_cd : ContDiff ℝ ∞ χ :=
      hG_cd.comp ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
    have hχ_supp : Function.support χ ⊆ Metric.closedBall x ((7 / 8) * b) := by
      intro z hz
      rw [Function.mem_support] at hz
      rw [Metric.mem_closedBall, dist_eq_norm]
      by_contra hgt
      push Not at hgt
      exact hz (hG_high (‖z - x‖ ^ 2) (by nlinarith))
    have hχ_cs : HasCompactSupport χ :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x ((7 / 8) * b)) hχ_supp
    have hχ_tsupp : tsupport χ ⊆ U :=
      (closure_minimal hχ_supp Metric.isClosed_closedBall).trans
        ((Metric.closedBall_subset_ball (by linarith)).trans hbb)
    have htest : IsTestFn U (fun z => (χ z : ℂ)) := isTestFn_ofReal_comp hχ_cd hχ_cs hχ_tsupp
    have hzero := hf_harm (fun z => (χ z : ℂ)) htest
    have hlap : ∀ z : Cn n,
        ∑ j : Fin n, dPartial j (dbarPartial j (fun w => (χ w : ℂ))) z =
          (mollifier n a (z - x) : ℂ) - (mollifier n b (z - x) : ℂ) := by
      intro z
      rw [sum_dPartial_dbarPartial_radial hG_cd x z, hG_ode (‖z - x‖ ^ 2)]
      unfold mollifier
      push_cast
      rfl
    have hi1 : Integrable (fun z => ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n a (z - x) : ℂ))
        volume := by
      refine integrable_l2Fn_mul_compactSupport f ?_ ?_
      · exact Complex.ofRealCLM.continuous.comp
          ((contDiff_mollifier n ha).continuous.comp (continuous_id.sub continuous_const))
      · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x a) ?_
        intro z hz
        rw [Function.mem_support] at hz
        rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hgt
        push Not at hgt
        have h0 := mollifier_eq_zero_of_le_norm n ha (y := z - x) (by linarith)
        exact hz (by simp [h0])
    have hi2 : Integrable (fun z => ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n b (z - x) : ℂ))
        volume := by
      refine integrable_l2Fn_mul_compactSupport f ?_ ?_
      · exact Complex.ofRealCLM.continuous.comp
          ((contDiff_mollifier n hb_pos).continuous.comp (continuous_id.sub continuous_const))
      · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x b) ?_
        intro z hz
        rw [Function.mem_support] at hz
        rw [Metric.mem_closedBall, dist_eq_norm]
        by_contra hgt
        push Not at hgt
        have h0 := mollifier_eq_zero_of_le_norm n hb_pos (y := z - x) (by linarith)
        exact hz (by simp [h0])
    simp_rw [hlap, mul_sub] at hzero
    rw [integral_sub hi1 hi2] at hzero
    exact sub_eq_zero.mp hzero
  rcases lt_trichotomy r₁ r₂ with h12 | rfl | h21
  · exact hlt hr₁ h12 hb₂
  · rfl
  · exact (hlt hr₂ h21 hb₁).symm

private lemma integrable_l2Fn_mul_mollifier_shift {n : ℕ} (f : L2Fn n) (x : Cn n)
    {r : ℝ} (hr : 0 < r) :
    Integrable (fun z => ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n r (z - x) : ℂ)) volume := by
  refine integrable_l2Fn_mul_compactSupport f ?_ ?_
  · exact Complex.ofRealCLM.continuous.comp
      ((contDiff_mollifier n hr).continuous.comp (continuous_id.sub continuous_const))
  · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall x r) ?_
    intro z hz
    rw [Function.mem_support] at hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    by_contra hgt
    push Not at hgt
    have h0 := mollifier_eq_zero_of_le_norm n hr (y := z - x) (by linarith)
    exact hz (by simp [h0])

private noncomputable def harmonicReg {n : ℕ} (U : Set (Cn n)) (f : L2Fn n) (x : Cn n) : ℂ :=
  ∫ z, ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n (truncBdist U x / 2) (z - x) : ℂ)

private lemma harmonicReg_eq_of_ball_subset {n : ℕ} (hn : 1 ≤ n) {U : Set (Cn n)}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (f : L2Fn n)
    (hf_harm : IsHarmonicOn U ((f : L2Fn n) : Cn n → ℂ))
    {x : Cn n} (hx : x ∈ U) {r : ℝ} (hr : 0 < r) (hball : Metric.ball x r ⊆ U) :
    harmonicReg U f x =
      ∫ z, ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n r (z - x) : ℂ) := by
  have hδ : 0 < truncBdist U x :=
    truncBdist_pos_of_isOpen hU (compl_nonempty_of_isBounded hn hb) hx
  have hsub : Metric.ball x (truncBdist U x / 2) ⊆ U :=
    (Metric.ball_subset_ball ((half_lt_self hδ).le.trans (truncBdist_le_bdist U x))).trans
      (ball_bdist_subset_of_isOpen hU hx)
  exact mollifier_integral_eq_of_isHarmonicOn hn f hf_harm (half_pos hδ) hr hsub hball

private lemma continuousOn_harmonicReg {n : ℕ} (hn : 1 ≤ n) {U : Set (Cn n)}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (f : L2Fn n)
    (hf_harm : IsHarmonicOn U ((f : L2Fn n) : Cn n → ℂ)) :
    ContinuousOn (harmonicReg U f) U := by
  obtain ⟨L_moll, hL_pos, hLip_moll⟩ := exists_mollifier_lipschitz n
  intro x₀ hx₀
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  let δ₀ : ℝ := truncBdist U x₀
  have hδ₀ : 0 < δ₀ := truncBdist_pos_of_isOpen hU (compl_nonempty_of_isBounded hn hb) hx₀
  let r : ℝ := δ₀ / 4
  have hr : 0 < r := by dsimp [r]; positivity
  let K : Set (Cn n) := Metric.closedBall x₀ δ₀
  have hK_int : IntegrableOn (fun z => ‖((f : L2Fn n) : Cn n → ℂ) z‖) K volume :=
    (((Lp.memLp f).locallyIntegrable one_le_two).integrableOn_isCompact
      (isCompact_closedBall x₀ δ₀)).norm
  let C_loc : ℝ := L_moll * (r ^ (2 * n + 1))⁻¹ * ((∫ z in K, ‖((f : L2Fn n) : Cn n → ℂ) z‖) + 1)
  have hint_nn : 0 ≤ ∫ z in K, ‖((f : L2Fn n) : Cn n → ℂ) z‖ :=
    integral_nonneg fun _ => norm_nonneg _
  have hC_pos : 0 < C_loc := by dsimp [C_loc]; positivity
  let η : ℝ := min r (ε / C_loc)
  refine ⟨η, lt_min hr (div_pos hε hC_pos), fun {x} hx_dist => ?_⟩
  have hx_lt_r : dist x x₀ < r := hx_dist.trans_le (min_le_left _ _)
  have hx_lt_eps : dist x x₀ < ε / C_loc := hx_dist.trans_le (min_le_right _ _)
  have hx_ball_U : Metric.ball x r ⊆ U := by
    refine (?_ : Metric.ball x r ⊆ Metric.ball x₀ (bdist U x₀)).trans
      (ball_bdist_subset_of_isOpen hU hx₀)
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have hd1 : dist z x₀ ≤ dist z x + dist x x₀ := dist_triangle z x x₀
    have hd2 : δ₀ ≤ bdist U x₀ := truncBdist_le_bdist U x₀
    dsimp [r] at hz hx_lt_r
    linarith
  have hx₀_ball_U : Metric.ball x₀ r ⊆ U := by
    refine (Metric.ball_subset_ball ?_).trans (ball_bdist_subset_of_isOpen hU hx₀)
    have hd2 : δ₀ ≤ bdist U x₀ := truncBdist_le_bdist U x₀
    dsimp [r]; linarith
  have hx_in_U : x ∈ U := hx_ball_U (Metric.mem_ball_self hr)
  have heq_x := harmonicReg_eq_of_ball_subset hn hU hb f hf_harm hx_in_U hr hx_ball_U
  have heq_x₀ := harmonicReg_eq_of_ball_subset hn hU hb f hf_harm hx₀ hr hx₀_ball_U
  rw [dist_eq_norm, heq_x, heq_x₀,
    ← integral_sub (integrable_l2Fn_mul_mollifier_shift f x hr)
      (integrable_l2Fn_mul_mollifier_shift f x₀ hr)]
  have hsupp_K : ∀ z ∉ K,
      ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n r (z - x) : ℂ) -
        ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n r (z - x₀) : ℂ) = 0 := by
    intro z hzK
    rw [Metric.mem_closedBall, not_le, dist_eq_norm] at hzK
    have hm1 : mollifier n r (z - x) = 0 := by
      refine mollifier_eq_zero_of_le_norm n hr ?_
      have htri : ‖z - x₀‖ ≤ ‖z - x‖ + ‖x - x₀‖ := by
        simpa using norm_add_le (z - x) (x - x₀)
      rw [dist_eq_norm] at hx_lt_r
      dsimp [r] at hx_lt_r ⊢
      linarith
    have hm2 : mollifier n r (z - x₀) = 0 :=
      mollifier_eq_zero_of_le_norm n hr (by dsimp [r]; linarith)
    simp [hm1, hm2]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_K]
  have hpt : ∀ z : Cn n,
      ‖((f : L2Fn n) : Cn n → ℂ) z * (mollifier n r (z - x) : ℂ) -
          ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n r (z - x₀) : ℂ)‖ ≤
        (L_moll * (r ^ (2 * n + 1))⁻¹ * dist x x₀) * ‖((f : L2Fn n) : Cn n → ℂ) z‖ := by
    intro z
    rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hsub_w : (z - x) - (z - x₀) = -(x - x₀) := by abel
    have hlip := hLip_moll hr (z - x) (z - x₀)
    rw [hsub_w, norm_neg, ← dist_eq_norm] at hlip
    calc ‖((f : L2Fn n) : Cn n → ℂ) z‖ * |mollifier n r (z - x) - mollifier n r (z - x₀)|
        ≤ ‖((f : L2Fn n) : Cn n → ℂ) z‖ * (L_moll * (r ^ (2 * n + 1))⁻¹ * dist x x₀) :=
            mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
      _ = (L_moll * (r ^ (2 * n + 1))⁻¹ * dist x x₀) * ‖((f : L2Fn n) : Cn n → ℂ) z‖ :=
            mul_comm _ _
  calc ‖∫ z in K, (((f : L2Fn n) : Cn n → ℂ) z * (mollifier n r (z - x) : ℂ) -
          ((f : L2Fn n) : Cn n → ℂ) z * (mollifier n r (z - x₀) : ℂ))‖
      ≤ ∫ z in K, (L_moll * (r ^ (2 * n + 1))⁻¹ * dist x x₀) *
          ‖((f : L2Fn n) : Cn n → ℂ) z‖ :=
          norm_integral_le_of_norm_le (hK_int.const_mul _) (Filter.Eventually.of_forall hpt)
    _ = (L_moll * (r ^ (2 * n + 1))⁻¹ * dist x x₀) *
          ∫ z in K, ‖((f : L2Fn n) : Cn n → ℂ) z‖ := integral_const_mul _ _
    _ ≤ C_loc * dist x x₀ := by
          dsimp [C_loc]
          have hdist_nn : 0 ≤ dist x x₀ := dist_nonneg
          have hfac_pos : 0 < L_moll * (r ^ (2 * n + 1))⁻¹ :=
            mul_pos hL_pos (inv_pos.mpr (pow_pos hr (2 * n + 1)))
          nlinarith
    _ < C_loc * (ε / C_loc) := mul_lt_mul_of_pos_left hx_lt_eps hC_pos
    _ = ε := mul_div_cancel₀ ε hC_pos.ne'

private lemma harmonicReg_ae_eq {n : ℕ} (hn : 1 ≤ n) {U : Set (Cn n)}
    (hU : IsOpen U) (hb : Bornology.IsBounded U) (f : L2Fn n)
    (hf_harm : IsHarmonicOn U ((f : L2Fn n) : Cn n → ℂ)) :
    harmonicReg U f =ᵐ[volume.restrict U] ((f : L2Fn n) : Cn n → ℂ) := by
  let f₀ : Cn n → ℂ := ((f : L2Fn n) : Cn n → ℂ)
  have hloc : LocallyIntegrableOn (fun x => harmonicReg U f x - f₀ x) U volume :=
    ((continuousOn_harmonicReg hn hU hb f hf_harm).locallyIntegrableOn hU.measurableSet).sub
      (((Lp.memLp f).locallyIntegrable one_le_two).locallyIntegrableOn U)
  have hae_sub : ∀ᵐ x ∂volume, x ∈ U → harmonicReg U f x - f₀ x = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc ?_
    intro g hg_cd hg_cs hg_sub
    rcases (tsupport g).eq_empty_or_nonempty with h_empty | h_ne
    · have hg0 : ∀ x, g x = 0 := fun x =>
        image_eq_zero_of_notMem_tsupport (by simp [h_empty])
      simp [hg0]
    · obtain ⟨x_min, hx_min_mem, hx_min⟩ :=
        hg_cs.exists_isMinOn h_ne (lipschitzWith_truncBdist U).continuous.continuousOn
      let δ₀ : ℝ := truncBdist U x_min
      have hδ₀ : 0 < δ₀ :=
        truncBdist_pos_of_isOpen hU (compl_nonempty_of_isBounded hn hb) (hg_sub hx_min_mem)
      obtain ⟨L_g, hLg_pos, hLip_g⟩ := exists_lipschitz_of_contDiff_compactSupport hg_cd hg_cs
      obtain ⟨R, hR⟩ := hg_cs.isBounded.subset_closedBall (0 : Cn n)
      let B_Z : Set (Cn n) := Metric.closedBall 0 (|R| + δ₀ + 1)
      have hBZ_compact : IsCompact B_Z := isCompact_closedBall 0 (|R| + δ₀ + 1)
      let f_Z : Cn n → ℂ := B_Z.indicator f₀
      have hfZ_int : Integrable f_Z volume :=
        (integrable_indicator_iff hBZ_compact.measurableSet).mpr
          (((Lp.memLp f).locallyIntegrable one_le_two).integrableOn_isCompact hBZ_compact)
      have hgC_int : Integrable (fun x => (g x : ℂ)) volume :=
        (Complex.ofRealCLM.continuous.comp hg_cd.continuous).integrable_of_hasCompactSupport
          (hg_cs.comp_left Complex.ofReal_zero)
      let D_val : ℂ := ∫ x, g x • (harmonicReg U f x - f₀ x)
      have hbound_r : ∀ {r : ℝ}, 0 < r → r ≤ δ₀ / 2 →
          ‖D_val‖ ≤ (∫ z, ‖f_Z z‖) * L_g * r := by
        intro r hr hr_le
        have hreg_eq : ∀ x, g x • harmonicReg U f x =
            (g x : ℂ) * ∫ z, f_Z z * (mollifier n r (z - x) : ℂ) := by
          intro x
          by_cases hxK : x ∈ tsupport g
          · have hxU : x ∈ U := hg_sub hxK
            have hδx : δ₀ ≤ truncBdist U x := hx_min hxK
            have hball : Metric.ball x r ⊆ U := by
              refine (Metric.ball_subset_ball ?_).trans (ball_bdist_subset_of_isOpen hU hxU)
              have := truncBdist_le_bdist U x
              linarith
            rw [harmonicReg_eq_of_ball_subset hn hU hb f hf_harm hxU hr hball, Complex.real_smul]
            congr 1
            refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
            by_cases hzB : z ∈ B_Z
            · simp [f_Z, f₀, Set.indicator_of_mem hzB]
            · have hm0 : mollifier n r (z - x) = 0 := by
                refine mollifier_eq_zero_of_le_norm n hr ?_
                have hxR : ‖x‖ ≤ R := by
                  simpa [Metric.mem_closedBall, dist_zero_right] using hR hxK
                have hzR : |R| + δ₀ + 1 < ‖z‖ := by
                  simpa [B_Z, Metric.mem_closedBall, dist_zero_right] using hzB
                have htri : ‖z‖ ≤ ‖z - x‖ + ‖x‖ := by
                  simpa using norm_add_le (z - x) x
                linarith [le_abs_self R]
              simp [hm0]
          · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hxK
            simp [hg0]
        have hf0_eq : ∀ x, g x • f₀ x = (g x : ℂ) * f_Z x := by
          intro x
          by_cases hxK : x ∈ tsupport g
          · have hxB : x ∈ B_Z := by
              have hxR : ‖x‖ ≤ R := by
                simpa [Metric.mem_closedBall, dist_zero_right] using hR hxK
              rw [Metric.mem_closedBall, dist_zero_right]
              linarith [le_abs_self R]
            simp [f_Z, Set.indicator_of_mem hxB, Complex.real_smul]
          · have hg0 : g x = 0 := image_eq_zero_of_notMem_tsupport hxK
            simp [hg0]
        let M_r : ℝ := (r ^ (2 * n))⁻¹ * (∫ y : Cn n, rawKernel n y)⁻¹
        have hMr_nn : 0 ≤ M_r :=
          mul_nonneg (inv_nonneg.mpr (pow_nonneg hr.le _))
            (inv_nonneg.mpr (rawKernel_integral_pos hn).le)
        have hmoll_le : ∀ w : Cn n, |mollifier n r w| ≤ M_r := by
          intro w
          rw [abs_of_nonneg (mollifier_nonneg hn hr w)]
          unfold mollifier mollifierProfile radialProfile
          dsimp [M_r]
          rw [← mul_assoc]
          refine mul_le_of_le_one_right hMr_nn ?_
          exact (mul_le_of_le_one_right (Real.smoothTransition.nonneg _)
            (Real.smoothTransition.le_one _)).trans (Real.smoothTransition.le_one _)
        let P : Cn n → Cn n → ℂ := fun x z => (g x : ℂ) * (f_Z z * (mollifier n r (z - x) : ℂ))
        have hP_int : Integrable (Function.uncurry P) (volume.prod volume) := by
          have hbase : Integrable (fun p : Cn n × Cn n => (g p.1 : ℂ) * f_Z p.2)
              (volume.prod volume) := hgC_int.mul_prod hfZ_int
          have hdom : Integrable (fun p : Cn n × Cn n => M_r * (‖(g p.1 : ℂ)‖ * ‖f_Z p.2‖))
              (volume.prod volume) := (hgC_int.norm.mul_prod hfZ_int.norm).const_mul M_r
          have hmoll_cont : Continuous (fun p : Cn n × Cn n => (mollifier n r (p.2 - p.1) : ℂ)) :=
            Complex.ofRealCLM.continuous.comp
              ((contDiff_mollifier n hr).continuous.comp (continuous_snd.sub continuous_fst))
          have haesm : AEStronglyMeasurable (Function.uncurry P) (volume.prod volume) := by
            have heq : Function.uncurry P =
                fun p : Cn n × Cn n => ((g p.1 : ℂ) * f_Z p.2) * (mollifier n r (p.2 - p.1) : ℂ) := by
              ext p; dsimp [Function.uncurry, P]; ring
            rw [heq]
            exact hbase.aestronglyMeasurable.mul hmoll_cont.aestronglyMeasurable
          refine hdom.mono' haesm (Filter.Eventually.of_forall fun p => ?_)
          dsimp [Function.uncurry, P]
          rw [norm_mul, norm_mul,
            show ‖(mollifier n r (p.2 - p.1) : ℂ)‖ = |mollifier n r (p.2 - p.1)| by
              rw [Complex.norm_real, Real.norm_eq_abs]]
          calc ‖(g p.1 : ℂ)‖ * (‖f_Z p.2‖ * |mollifier n r (p.2 - p.1)|)
              ≤ ‖(g p.1 : ℂ)‖ * (‖f_Z p.2‖ * M_r) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hmoll_le _) (norm_nonneg _)) (norm_nonneg _)
            _ = M_r * (‖(g p.1 : ℂ)‖ * ‖f_Z p.2‖) := by ring
        have hint_reg : Integrable (fun x => g x • harmonicReg U f x) volume := by
          have heq : (fun x => g x • harmonicReg U f x) =
              fun x => ∫ z, P x z := by
            ext x
            rw [hreg_eq x, ← integral_const_mul]
          rw [heq]
          exact hP_int.integral_prod_left
        have hint_f0 : Integrable (fun x => g x • f₀ x) volume := by
          have heq : (fun x => g x • f₀ x) = fun x => f₀ x * (g x : ℂ) := by
            ext x; simp [Complex.real_smul, mul_comm]
          rw [heq]
          exact integrable_l2Fn_mul_compactSupport f
            (Complex.ofRealCLM.continuous.comp hg_cd.continuous)
            (hg_cs.comp_left Complex.ofReal_zero)
        have hswap1 : ∫ x, g x • harmonicReg U f x =
            ∫ z, f_Z z * ∫ y, (g (z - y) : ℂ) * (mollifier n r y : ℂ) := by
          calc ∫ x, g x • harmonicReg U f x
              = ∫ x, ∫ z, P x z := by
                  refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
                  dsimp only
                  rw [hreg_eq x, ← integral_const_mul]
            _ = ∫ z, ∫ x, P x z := integral_integral_swap hP_int
            _ = ∫ z, f_Z z * ∫ x, (g x : ℂ) * (mollifier n r (z - x) : ℂ) := by
                  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
                  dsimp only
                  simp_rw [P, mul_left_comm (g _ : ℂ) (f_Z z)]
                  rw [integral_const_mul]
            _ = ∫ z, f_Z z * ∫ y, (g (z - y) : ℂ) * (mollifier n r y : ℂ) := by
                  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
                  dsimp only
                  congr 1
                  have hsub := integral_sub_left_eq_self
                    (fun y : Cn n => (g (z - y) : ℂ) * (mollifier n r y : ℂ)) volume z
                  simpa [sub_sub_cancel] using hsub
        have hmoll_int : Integrable (mollifier n r) volume :=
          (contDiff_mollifier n hr).continuous.integrable_of_hasCompactSupport
            (hasCompactSupport_mollifier n hr)
        have hmollC_int : Integrable (fun y => (mollifier n r y : ℂ)) volume :=
          Complex.ofRealCLM.integrable_comp hmoll_int
        have hmollC_eq : ∫ y : Cn n, (mollifier n r y : ℂ) = 1 := by
          have hc := Complex.ofRealCLM.integral_comp_comm hmoll_int
          simpa [integral_mollifier hn hr] using hc
        have hD_eq : D_val =
            ∫ z, f_Z z * ∫ y, ((g (z - y) - g z : ℝ) : ℂ) * (mollifier n r y : ℂ) := by
          dsimp only [D_val]
          have hsub_smul : (fun x => g x • (harmonicReg U f x - f₀ x)) =
              fun x => g x • harmonicReg U f x - g x • f₀ x := by
            ext x; simp [Complex.real_smul, mul_sub]
          rw [hsub_smul, integral_sub hint_reg hint_f0, hswap1]
          have hf0_int_eq : ∫ x, g x • f₀ x =
              ∫ z, f_Z z * ∫ y, (g z : ℂ) * (mollifier n r y : ℂ) := by
            refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
            dsimp only
            rw [hf0_eq z, integral_const_mul, hmollC_eq, mul_one, mul_comm]
          rw [hf0_int_eq]
          have hi_rhs1 : Integrable (fun z =>
              f_Z z * ∫ y, (g (z - y) : ℂ) * (mollifier n r y : ℂ)) volume := by
            have heq : (fun z => f_Z z * ∫ y, (g (z - y) : ℂ) * (mollifier n r y : ℂ)) =
                fun z => ∫ x, P x z := by
              ext z
              have hsub := integral_sub_left_eq_self
                (fun y : Cn n => (g (z - y) : ℂ) * (mollifier n r y : ℂ)) volume z
              simp_rw [P, mul_left_comm (g _ : ℂ) (f_Z z)]
              rw [integral_const_mul]
              congr 1
              simpa [sub_sub_cancel] using hsub.symm
            rw [heq]
            exact hP_int.swap.integral_prod_left
          have hi_rhs2 : Integrable (fun z =>
              f_Z z * ∫ y, (g z : ℂ) * (mollifier n r y : ℂ)) volume := by
            have heq : (fun z => f_Z z * ∫ y, (g z : ℂ) * (mollifier n r y : ℂ)) =
                fun z => g z • f₀ z := by
              ext z
              rw [hf0_eq z, integral_const_mul, hmollC_eq, mul_one, mul_comm]
            rw [heq]
            exact hint_f0
          rw [← integral_sub hi_rhs1 hi_rhs2]
          refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
          dsimp only
          have hi_y1 : Integrable (fun y => (g (z - y) : ℂ) * (mollifier n r y : ℂ)) volume :=
            ((Complex.ofRealCLM.continuous.comp
              (hg_cd.continuous.comp (continuous_const.sub continuous_id))).mul
              (Complex.ofRealCLM.continuous.comp (contDiff_mollifier n hr).continuous))
              |>.integrable_of_hasCompactSupport
              (HasCompactSupport.mul_left (f := fun y => (g (z - y) : ℂ))
                ((hasCompactSupport_mollifier n hr).comp_left Complex.ofReal_zero))
          have hi_y2 : Integrable (fun y => (g z : ℂ) * (mollifier n r y : ℂ)) volume :=
            hmollC_int.const_mul (g z : ℂ)
          rw [← mul_sub, ← integral_sub hi_y1 hi_y2]
          congr 1
          refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
          dsimp only
          push_cast; ring
        rw [hD_eq]
        have hinner_bd : ∀ z : Cn n,
            ‖f_Z z * ∫ y, ((g (z - y) - g z : ℝ) : ℂ) * (mollifier n r y : ℂ)‖ ≤
              (L_g * r) * ‖f_Z z‖ := by
          intro z
          rw [norm_mul]
          have hy_bd : ∀ y : Cn n,
              ‖((g (z - y) - g z : ℝ) : ℂ) * (mollifier n r y : ℂ)‖ ≤
                (L_g * r) * mollifier n r y := by
            intro y
            by_cases hyr : ‖y‖ ≤ r
            · rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
                Real.norm_of_nonneg (mollifier_nonneg hn hr y)]
              have hlg := hLip_g (z - y) z
              have hsub_y : (z - y) - z = -y := by abel
              rw [hsub_y, norm_neg] at hlg
              exact mul_le_mul_of_nonneg_right
                (hlg.trans (mul_le_mul_of_nonneg_left hyr hLg_pos.le))
                (mollifier_nonneg hn hr y)
            · push Not at hyr
              have hm0 : mollifier n r y = 0 :=
                mollifier_eq_zero_of_le_norm n hr (by linarith)
              simp [hm0]
          have hy_int_bd : ‖∫ y, ((g (z - y) - g z : ℝ) : ℂ) * (mollifier n r y : ℂ)‖ ≤ L_g * r := by
            calc ‖∫ y, ((g (z - y) - g z : ℝ) : ℂ) * (mollifier n r y : ℂ)‖
                ≤ ∫ y, (L_g * r) * mollifier n r y :=
                    norm_integral_le_of_norm_le (hmoll_int.const_mul (L_g * r))
                      (Filter.Eventually.of_forall hy_bd)
              _ = (L_g * r) * ∫ y, mollifier n r y := integral_const_mul _ _
              _ = L_g * r := by rw [integral_mollifier hn hr, mul_one]
          calc ‖f_Z z‖ * ‖∫ y, ((g (z - y) - g z : ℝ) : ℂ) * (mollifier n r y : ℂ)‖
              ≤ ‖f_Z z‖ * (L_g * r) := mul_le_mul_of_nonneg_left hy_int_bd (norm_nonneg _)
            _ = (L_g * r) * ‖f_Z z‖ := mul_comm _ _
        calc ‖∫ z, f_Z z * ∫ y, ((g (z - y) - g z : ℝ) : ℂ) * (mollifier n r y : ℂ)‖
            ≤ ∫ z, (L_g * r) * ‖f_Z z‖ :=
                norm_integral_le_of_norm_le (hfZ_int.norm.const_mul (L_g * r))
                  (Filter.Eventually.of_forall hinner_bd)
          _ = (∫ z, ‖f_Z z‖) * L_g * r := by rw [integral_const_mul]; ring
      by_contra hne
      have hD_pos : 0 < ‖D_val‖ := norm_pos_iff.mpr hne
      let K_const : ℝ := (∫ z, ‖f_Z z‖) * L_g + 1
      have hint_nn : 0 ≤ ∫ z, ‖f_Z z‖ := integral_nonneg fun _ => norm_nonneg _
      have hK_pos : 0 < K_const := by dsimp [K_const]; positivity
      let r₀ : ℝ := min (δ₀ / 2) (‖D_val‖ / (2 * K_const))
      have hr₀_pos : 0 < r₀ := lt_min (half_pos hδ₀) (div_pos hD_pos (by positivity))
      have hr₀_le1 : r₀ ≤ δ₀ / 2 := min_le_left _ _
      have hr₀_le2 : r₀ ≤ ‖D_val‖ / (2 * K_const) := min_le_right _ _
      have hbd := hbound_r hr₀_pos hr₀_le1
      have hlt_half : (∫ z, ‖f_Z z‖) * L_g * r₀ ≤ ‖D_val‖ / 2 := by
        calc (∫ z, ‖f_Z z‖) * L_g * r₀
            ≤ K_const * r₀ := by dsimp [K_const]; nlinarith [hr₀_pos]
          _ ≤ K_const * (‖D_val‖ / (2 * K_const)) := mul_le_mul_of_nonneg_left hr₀_le2 hK_pos.le
          _ = ‖D_val‖ / 2 := by field_simp [hK_pos.ne']
      linarith
  rw [Filter.EventuallyEq, ae_restrict_iff' hU.measurableSet]
  filter_upwards [hae_sub] with x hx hxU
  exact sub_eq_zero.mp (hx hxU)

private lemma setIntegral_norm_sq_cauchy_schwarz {n : ℕ} (f : L2Fn n)
    {B : Set (Cn n)} (_hB_meas : MeasurableSet B) (hB_pos : 0 < volume.real B)
    (hB_fin : volume B ≠ ⊤) :
    (∫ z in B, ‖((f : L2Fn n) : Cn n → ℂ) z‖) ^ 2 ≤
      volume.real B * ∫ z in B, ‖((f : L2Fn n) : Cn n → ℂ) z‖ ^ 2 := by
  let f₀ : Cn n → ℂ := ((f : L2Fn n) : Cn n → ℂ)
  let I₁ : ℝ := ∫ z in B, ‖f₀ z‖
  let V : ℝ := volume.real B
  let c : ℝ := I₁ / V
  have h1_int : IntegrableOn (fun z => ‖f₀ z‖) B volume := by
    have : Fact (volume B < ⊤) := ⟨hB_fin.lt_top⟩
    exact ((Lp.memLp f).restrict B).integrable one_le_two |>.norm
  have h2_int : IntegrableOn (fun z => ‖f₀ z‖ ^ 2) B volume :=
    (L2Fn.integrable_norm_sq f).integrableOn
  have hc_int : IntegrableOn (fun _ : Cn n => c ^ 2) B volume := integrableOn_const hB_fin
  have hpt : ∀ z : Cn n, 2 * c * ‖f₀ z‖ - c ^ 2 ≤ ‖f₀ z‖ ^ 2 := fun z => by
    nlinarith [sq_nonneg (‖f₀ z‖ - c)]
  have hint_le : ∫ z in B, (2 * c * ‖f₀ z‖ - c ^ 2) ≤ ∫ z in B, ‖f₀ z‖ ^ 2 :=
    integral_mono ((h1_int.const_mul (2 * c)).sub hc_int) h2_int hpt
  have hlhs : ∫ z in B, (2 * c * ‖f₀ z‖ - c ^ 2) = I₁ ^ 2 / V := by
    rw [integral_sub (h1_int.const_mul (2 * c)) hc_int, integral_const_mul, setIntegral_const,
      smul_eq_mul]
    change 2 * (I₁ / V) * I₁ - V * (I₁ / V) ^ 2 = I₁ ^ 2 / V
    field_simp [hB_pos.ne']
    ring
  rw [hlhs, div_le_iff₀ hB_pos] at hint_le
  linarith [mul_comm (∫ z in B, ‖f₀ z‖ ^ 2) V]

private lemma exists_harmonicReg_sub_sq_le {n : ℕ} (hn : 1 ≤ n) :
    ∃ C_grad : ℝ, 0 < C_grad ∧
      ∀ {U : Set (Cn n)}, IsOpen U → Bornology.IsBounded U →
        ∀ (f : L2Fn n), IsHarmonicOn U ((f : L2Fn n) : Cn n → ℂ) →
          ∀ {x : Cn n}, x ∈ U → ∀ {y : Cn n}, ‖y‖ < truncBdist U x / 4 →
            ‖harmonicReg U f (x + y) - harmonicReg U f x‖ ^ 2 ≤
              C_grad * ‖y‖ ^ 2 * (truncBdist U x ^ (2 * n + 2))⁻¹ *
                ∫ z in Metric.ball x (truncBdist U x / 2),
                  ‖((f : L2Fn n) : Cn n → ℂ) z‖ ^ 2 := by
  obtain ⟨L_moll, hL_pos, hLip_moll⟩ := exists_mollifier_lipschitz n
  let V₁ : ℝ := volume.real (Metric.ball (0 : Cn n) 1)
  let C_grad : ℝ := L_moll ^ 2 * (4 : ℝ) ^ (4 * n + 2) * (V₁ + 1)
  have hC_pos : 0 < C_grad := by
    dsimp [C_grad]
    have hV_nn : 0 ≤ V₁ := ENNReal.toReal_nonneg
    positivity
  refine ⟨C_grad, hC_pos, fun {U} hU hb f hf_harm {x} hx {y} hy => ?_⟩
  let f₀ : Cn n → ℂ := ((f : L2Fn n) : Cn n → ℂ)
  let δ : ℝ := truncBdist U x
  have hδ_pos : 0 < δ := truncBdist_pos_of_isOpen hU (compl_nonempty_of_isBounded hn hb) hx
  let r : ℝ := δ / 4
  have hr_pos : 0 < r := by dsimp [r]; positivity
  let B : Set (Cn n) := Metric.ball x (δ / 2)
  have hB_sub_U : B ⊆ U := by
    refine (Metric.ball_subset_ball ?_).trans (ball_bdist_subset_of_isOpen hU hx)
    have := truncBdist_le_bdist U x
    dsimp [δ]; linarith
  have hxy_sub_B : Metric.ball (x + y) r ⊆ B := by
    intro z hz
    rw [Metric.mem_ball] at hz ⊢
    have h1 : dist z x ≤ dist z (x + y) + dist (x + y) x := dist_triangle z (x + y) x
    have h2 : dist (x + y) x = ‖y‖ := by simp [dist_eq_norm]
    dsimp [r, δ] at hz hy ⊢
    linarith
  have hx_sub_B : Metric.ball x r ⊆ B :=
    Metric.ball_subset_ball (by dsimp [r]; linarith)
  have hxy_U : x + y ∈ U := hB_sub_U (hxy_sub_B (Metric.mem_ball_self hr_pos))
  have heq1 := harmonicReg_eq_of_ball_subset hn hU hb f hf_harm hxy_U hr_pos
    (hxy_sub_B.trans hB_sub_U)
  have heq2 := harmonicReg_eq_of_ball_subset hn hU hb f hf_harm hx hr_pos
    (hx_sub_B.trans hB_sub_U)
  have hsupp_B : ∀ z ∉ B,
      f₀ z * (mollifier n r (z - (x + y)) : ℂ) - f₀ z * (mollifier n r (z - x) : ℂ) = 0 := by
    intro z hzB
    rw [Metric.mem_ball, not_lt, dist_eq_norm] at hzB
    have hm1 : mollifier n r (z - (x + y)) = 0 := by
      refine mollifier_eq_zero_of_le_norm n hr_pos ?_
      have htri : ‖z - x‖ ≤ ‖z - (x + y)‖ + ‖y‖ := by
        have : z - x = (z - (x + y)) + y := by abel
        rw [this]; exact norm_add_le _ _
      dsimp [r, δ] at hy hzB ⊢
      linarith
    have hm2 : mollifier n r (z - x) = 0 :=
      mollifier_eq_zero_of_le_norm n hr_pos (by dsimp [r]; linarith)
    simp [hm1, hm2]
  have hdiff_eq : harmonicReg U f (x + y) - harmonicReg U f x =
      ∫ z in B, (f₀ z * (mollifier n r (z - (x + y)) : ℂ) -
        f₀ z * (mollifier n r (z - x) : ℂ)) := by
    rw [heq1, heq2, ← integral_sub (integrable_l2Fn_mul_mollifier_shift f (x + y) hr_pos)
      (integrable_l2Fn_mul_mollifier_shift f x hr_pos),
      setIntegral_eq_integral_of_forall_compl_eq_zero hsupp_B]
  let K_lip : ℝ := L_moll * (r ^ (2 * n + 1))⁻¹ * ‖y‖
  have hK_nn : 0 ≤ K_lip := by
    dsimp [K_lip]
    exact mul_nonneg (mul_nonneg hL_pos.le (inv_nonneg.mpr (pow_nonneg hr_pos.le _))) (norm_nonneg y)
  have hB_fin : volume B ≠ ⊤ := measure_ball_lt_top.ne
  have h1_int : IntegrableOn (fun z => ‖f₀ z‖) B volume := by
    have : Fact (volume B < ⊤) := ⟨measure_ball_lt_top⟩
    exact ((Lp.memLp f).restrict B).integrable one_le_two |>.norm
  have hnorm_le : ‖harmonicReg U f (x + y) - harmonicReg U f x‖ ≤
      K_lip * ∫ z in B, ‖f₀ z‖ := by
    rw [hdiff_eq]
    have hpt : ∀ z : Cn n,
        ‖f₀ z * (mollifier n r (z - (x + y)) : ℂ) - f₀ z * (mollifier n r (z - x) : ℂ)‖ ≤
          K_lip * ‖f₀ z‖ := by
      intro z
      rw [← mul_sub, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      have hsub_w : (z - (x + y)) - (z - x) = -y := by abel
      have hlip := hLip_moll hr_pos (z - (x + y)) (z - x)
      rw [hsub_w, norm_neg] at hlip
      calc ‖f₀ z‖ * |mollifier n r (z - (x + y)) - mollifier n r (z - x)|
          ≤ ‖f₀ z‖ * K_lip := mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
        _ = K_lip * ‖f₀ z‖ := mul_comm _ _
    exact (norm_integral_le_of_norm_le (h1_int.const_mul K_lip)
      (Filter.Eventually.of_forall hpt)).trans_eq (integral_const_mul _ _)
  have hB_pos : 0 < volume.real B :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr (half_pos hδ_pos))).ne'
      hB_fin
  have hB_vol : volume.real B ≤ (V₁ + 1) * δ ^ (2 * n) := by
    have hveq : volume.real B = V₁ * (δ / 2) ^ (2 * n) := by
      have hV1_nn : 0 ≤ volume.real (Metric.ball (0 : Cn n) 1) := by
        rw [measureReal_def]; exact ENNReal.toReal_nonneg
      rw [measureReal_def, volume_ball_cn x (half_pos hδ_pos),
        ENNReal.toReal_ofReal (mul_nonneg hV1_nn (pow_nonneg (half_pos hδ_pos).le _))]
    rw [hveq]
    have hp : (δ / 2) ^ (2 * n) ≤ δ ^ (2 * n) :=
      pow_le_pow_left₀ (half_pos hδ_pos).le (half_lt_self hδ_pos).le (2 * n)
    have hv1 : V₁ ≤ V₁ + 1 := le_add_of_nonneg_right zero_le_one
    exact mul_le_mul hv1 hp (pow_nonneg (half_pos hδ_pos).le _) (by positivity)
  have hcs := setIntegral_norm_sq_cauchy_schwarz f measurableSet_ball hB_pos hB_fin
  have hsq_le : ‖harmonicReg U f (x + y) - harmonicReg U f x‖ ^ 2 ≤
      K_lip ^ 2 * ((V₁ + 1) * δ ^ (2 * n) * ∫ z in B, ‖f₀ z‖ ^ 2) := by
    have hsq1 : ‖harmonicReg U f (x + y) - harmonicReg U f x‖ ^ 2 ≤
        K_lip ^ 2 * (∫ z in B, ‖f₀ z‖) ^ 2 := by
      calc ‖harmonicReg U f (x + y) - harmonicReg U f x‖ ^ 2
          ≤ (K_lip * ∫ z in B, ‖f₀ z‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
        _ = K_lip ^ 2 * (∫ z in B, ‖f₀ z‖) ^ 2 := mul_pow _ _ 2
    have h2_nn : 0 ≤ ∫ z in B, ‖f₀ z‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
    exact hsq1.trans (mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_right hB_vol h2_nn)) (sq_nonneg K_lip))
  refine hsq_le.trans_eq ?_
  have hr_inv_sq : ((r ^ (2 * n + 1))⁻¹) ^ 2 * δ ^ (2 * n) =
      (4 : ℝ) ^ (4 * n + 2) * (δ ^ (2 * n + 2))⁻¹ := by
    have hr_pow : r ^ (2 * n + 1) = δ ^ (2 * n + 1) * ((4 : ℝ) ^ (2 * n + 1))⁻¹ := by
      dsimp [r]; rw [div_pow, div_eq_mul_inv]
    have hsq_pow : (δ ^ (2 * n + 1)) ^ 2 = δ ^ (2 * n) * δ ^ (2 * n + 2) := by
      rw [← pow_mul, ← pow_add]
      congr 1; omega
    have h4_sq : ((4 : ℝ) ^ (2 * n + 1)) ^ 2 = (4 : ℝ) ^ (4 * n + 2) := by
      rw [← pow_mul]
      congr 1; omega
    rw [hr_pow, mul_inv, inv_inv, mul_pow, inv_pow, hsq_pow, h4_sq, mul_inv]
    have hδ2n_ne : δ ^ (2 * n) ≠ 0 := pow_ne_zero _ hδ_pos.ne'
    field_simp [hδ2n_ne]
  calc K_lip ^ 2 * ((V₁ + 1) * δ ^ (2 * n) * ∫ z in B, ‖f₀ z‖ ^ 2)
      = L_moll ^ 2 * (((r ^ (2 * n + 1))⁻¹) ^ 2 * δ ^ (2 * n)) * (V₁ + 1) * ‖y‖ ^ 2 *
          ∫ z in B, ‖f₀ z‖ ^ 2 := by dsimp [K_lip]; ring
    _ = C_grad * ‖y‖ ^ 2 * (δ ^ (2 * n + 2))⁻¹ * ∫ z in B, ‖f₀ z‖ ^ 2 := by
          rw [hr_inv_sq]; dsimp [C_grad]; ring

/-! ### Part D: Scalar `L²` harmonic bound and `(0, q)`-form assembly -/

private lemma measurable_indicator_of_continuousOn_isOpen {n : ℕ} {U : Set (Cn n)}
    (hU : IsOpen U) {g : Cn n → ℂ} (hg : ContinuousOn g U) :
    Measurable (U.indicator g) := by
  refine measurable_of_isOpen fun V hV => ?_
  have h1 : IsOpen (U ∩ g ⁻¹' V) := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨hxU, hxgV⟩
    exact Filter.inter_mem (hU.mem_nhds hxU)
      (((hg x hxU).continuousAt (hU.mem_nhds hxU)).preimage_mem_nhds (hV.mem_nhds hxgV))
  by_cases h0 : (0 : ℂ) ∈ V
  · have heq : (U.indicator g) ⁻¹' V = (U ∩ g ⁻¹' V) ∪ Uᶜ := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx, h0]
    rw [heq]
    exact h1.measurableSet.union hU.measurableSet.compl
  · have heq : (U.indicator g) ⁻¹' V = U ∩ g ⁻¹' V := by
      ext x
      by_cases hx : x ∈ U <;> simp [hx, h0]
    rw [heq]
    exact h1.measurableSet

private lemma measurable_bdistWeight (s b : ℝ) : Measurable (bdistWeight s b) := by
  unfold bdistWeight ell
  exact (measurable_id.pow_const _).mul (((measurable_const.div measurable_id).log).pow_const _)

private lemma enorm_sub_sq_le (z w : ℂ) :
    ‖z - w‖ₑ ^ 2 ≤ 2 * ‖z‖ₑ ^ 2 + 2 * ‖w‖ₑ ^ 2 := by
  have hreal : ‖z - w‖ ^ 2 ≤ 2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    have h1 : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
    have h2 : ‖z - w‖ ^ 2 ≤ (‖z‖ + ‖w‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
    nlinarith [sq_nonneg (‖z‖ - ‖w‖)]
  calc ‖z - w‖ₑ ^ 2
      = ENNReal.ofReal (‖z - w‖ ^ 2) := by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ ≤ ENNReal.ofReal (2 * ‖z‖ ^ 2 + 2 * ‖w‖ ^ 2) := ENNReal.ofReal_le_ofReal hreal
    _ = 2 * ‖z‖ₑ ^ 2 + 2 * ‖w‖ₑ ^ 2 := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul zero_le_two,
          ENNReal.ofReal_ofNat, ENNReal.ofReal_pow (norm_nonneg _),
          ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm]

private lemma measurable_uncurry_slice {n : ℕ} {F : Cn n → Cn n → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) (x : Cn n) :
    Measurable (fun y : Cn n => F x y) := by
  change Measurable ((Function.uncurry F) ∘ fun y : Cn n => (x, y))
  exact hF.comp (Continuous.measurable (by continuity))

private lemma lintegral_shift_neg_eq {n : ℕ} {F : Cn n → Cn n → ℝ≥0∞}
    (hF : Measurable (Function.uncurry F)) :
    (∫⁻ x : Cn n, ∫⁻ y : Cn n, F (x + y) (-y)) = ∫⁻ x : Cn n, ∫⁻ y : Cn n, F x y := by
  have h1 : Measurable (Function.uncurry fun x y : Cn n => F (x + y) (-y)) := by
    change Measurable ((Function.uncurry F) ∘ fun p : Cn n × Cn n => (p.1 + p.2, -p.2))
    exact hF.comp (Continuous.measurable (by continuity))
  have h2 : Measurable (Function.uncurry fun y x : Cn n => F x (-y)) := by
    change Measurable ((Function.uncurry F) ∘ fun p : Cn n × Cn n => (p.2, -p.1))
    exact hF.comp (Continuous.measurable (by continuity))
  calc (∫⁻ x : Cn n, ∫⁻ y : Cn n, F (x + y) (-y))
      = ∫⁻ y : Cn n, ∫⁻ x : Cn n, F (x + y) (-y) := lintegral_lintegral_swap h1.aemeasurable
    _ = ∫⁻ y : Cn n, ∫⁻ x : Cn n, F x (-y) := by
        refine lintegral_congr fun y => ?_
        exact lintegral_add_right_eq_self (fun x => F x (-y)) y
    _ = ∫⁻ x : Cn n, ∫⁻ y : Cn n, F x (-y) := lintegral_lintegral_swap h2.aemeasurable
    _ = ∫⁻ x : Cn n, ∫⁻ y : Cn n, F x y := by
        refine lintegral_congr fun x => ?_
        exact lintegral_neg_eq_self (fun y => F x y)

private lemma measurable_uncurry_swap {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {F : α → β → γ} (hF : Measurable (Function.uncurry F)) :
    Measurable (Function.uncurry fun y x => F x y) := by
  change Measurable ((Function.uncurry F) ∘ Prod.swap)
  exact hF.comp measurable_swap

private lemma lintegral_le_two_mul_of_symm_bound {n : ℕ} {Φ G : Cn n → Cn n → ℝ≥0∞}
    (hG : Measurable (Function.uncurry G))
    (hle : ∀ x y : Cn n, Φ x y ≤ G x y + G (x + y) (-y)) :
    (∫⁻ x : Cn n, ∫⁻ y : Cn n, Φ x y) ≤ 2 * ∫⁻ x : Cn n, ∫⁻ y : Cn n, G x y := by
  calc (∫⁻ x : Cn n, ∫⁻ y : Cn n, Φ x y)
      ≤ ∫⁻ x : Cn n, ∫⁻ y : Cn n, (G x y + G (x + y) (-y)) :=
        lintegral_mono fun x => lintegral_mono fun y => hle x y
    _ = ∫⁻ x : Cn n, ((∫⁻ y : Cn n, G x y) + (∫⁻ y : Cn n, G (x + y) (-y))) := by
        refine lintegral_congr fun x => ?_
        exact lintegral_add_left (measurable_uncurry_slice hG x) _
    _ = (∫⁻ x : Cn n, ∫⁻ y : Cn n, G x y) +
          (∫⁻ x : Cn n, ∫⁻ y : Cn n, G (x + y) (-y)) :=
        lintegral_add_left hG.lintegral_prod_right _
    _ = 2 * ∫⁻ x : Cn n, ∫⁻ y : Cn n, G x y := by
        rw [lintegral_shift_neg_eq hG, ← two_mul]

private lemma lintegral_le_add_two_mul_of_split {n : ℕ} {G N F : Cn n → Cn n → ℝ≥0∞}
    (hN : Measurable (Function.uncurry N)) (hF : Measurable (Function.uncurry F))
    (hle : ∀ x y : Cn n, G x y ≤ N x y + F x y + F (x + y) (-y)) :
    (∫⁻ x : Cn n, ∫⁻ y : Cn n, G x y) ≤
      (∫⁻ x : Cn n, ∫⁻ y : Cn n, N x y) + 2 * ∫⁻ x : Cn n, ∫⁻ y : Cn n, F x y := by
  calc (∫⁻ x : Cn n, ∫⁻ y : Cn n, G x y)
      ≤ ∫⁻ x : Cn n, ∫⁻ y : Cn n, (N x y + (F x y + F (x + y) (-y))) := by
        refine lintegral_mono fun x => lintegral_mono fun y => ?_
        rw [← add_assoc]
        exact hle x y
    _ = ∫⁻ x : Cn n, ((∫⁻ y : Cn n, N x y) +
          ((∫⁻ y : Cn n, F x y) + (∫⁻ y : Cn n, F (x + y) (-y)))) := by
        refine lintegral_congr fun x => ?_
        rw [lintegral_add_left (measurable_uncurry_slice hN x),
          lintegral_add_left (measurable_uncurry_slice hF x)]
    _ = (∫⁻ x : Cn n, ∫⁻ y : Cn n, N x y) +
          ((∫⁻ x : Cn n, ∫⁻ y : Cn n, F x y) +
            (∫⁻ x : Cn n, ∫⁻ y : Cn n, F (x + y) (-y))) := by
        rw [lintegral_add_left hN.lintegral_prod_right,
          lintegral_add_left hF.lintegral_prod_right]
    _ = (∫⁻ x : Cn n, ∫⁻ y : Cn n, N x y) + 2 * ∫⁻ x : Cn n, ∫⁻ y : Cn n, F x y := by
        rw [lintegral_shift_neg_eq hF, ← two_mul]

private lemma measurable_diff_sq_mul_kernel {n : ℕ} (s b : ℝ) {h : Cn n → ℂ}
    (hh : Measurable h) :
    Measurable (Function.uncurry fun x y : Cn n =>
      ‖h (x + y) - h x‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y)) := by
  change Measurable (fun p : Cn n × Cn n =>
    ‖h (p.1 + p.2) - h p.1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b p.2))
  exact (((hh.comp (measurable_fst.add measurable_snd)).sub
    (hh.comp measurable_fst)).enorm.pow_const 2).mul
    ((measurable_logGagliardoKernel n s b).ennreal_ofReal.comp measurable_snd)

private lemma measurable_two_norm_sq_mul_kernel_indicator {n : ℕ} (s b : ℝ)
    {S : Set (Cn n × Cn n)} (hS : MeasurableSet S) {h : Cn n → ℂ} (hh : Measurable h) :
    Measurable (Function.uncurry fun x y : Cn n =>
      S.indicator (fun p =>
        2 * ‖h p.1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b p.2)) (x, y)) := by
  change Measurable (S.indicator fun p : Cn n × Cn n =>
    2 * ‖h p.1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b p.2))
  exact ((measurable_const.mul ((hh.comp measurable_fst).enorm.pow_const 2)).mul
    ((measurable_logGagliardoKernel n s b).ennreal_ofReal.comp measurable_snd)).indicator hS

private lemma sum_lintegral_le {ι α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ι) (g : ι → α → ℝ≥0∞) :
    (∑ i ∈ s, ∫⁻ x, g i x ∂μ) ≤ ∫⁻ x, ∑ i ∈ s, g i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (add_le_add le_rfl ih).trans (le_lintegral_add _ _)

private lemma harmonic_l2_norm_le {n : ℕ} (hn : 1 ≤ n) {s b m : ℝ} (hm_pos : 0 < m)
    (hm_le : ∀ {t : ℝ}, 0 < t → t ≤ 1 → m ≤ bdistWeight s b t)
    {U : Set (Cn n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (f : L2Fn n) (hf_supp : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Uᶜ] 0) :
    ENNReal.ofReal (‖f‖ ^ 2) ≤
      ENNReal.ofReal m⁻¹ *
        ∫⁻ x in U,
          ENNReal.ofReal (bdistWeight s b (truncBdist U x)) *
            ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
  let f₀ : Cn n → ℂ := ((f : L2Fn n) : Cn n → ℂ)
  have hc_ne : Uᶜ.Nonempty := compl_nonempty_of_isBounded hn hUb
  have h_compl : (∫⁻ x in Uᶜ, ‖f₀ x‖ₑ ^ 2) = 0 := by
    have hae : (fun x : Cn n => ‖f₀ x‖ₑ ^ 2) =ᵐ[volume.restrict Uᶜ] 0 := by
      filter_upwards [hf_supp] with x hx
      simp [f₀, hx]
    rw [lintegral_congr_ae hae]
    simp
  have h_split := lintegral_add_compl (μ := volume (α := Cn n))
    (fun x => ‖f₀ x‖ₑ ^ 2) hU.measurableSet
  rw [h_compl, add_zero, L2Fn.lintegral_enorm_sq] at h_split
  rw [← h_split]
  calc (∫⁻ x in U, ‖f₀ x‖ₑ ^ 2)
      ≤ ∫⁻ x in U, ENNReal.ofReal m⁻¹ *
          (ENNReal.ofReal (bdistWeight s b (truncBdist U x)) * ‖f₀ x‖ₑ ^ 2) := by
        refine setLIntegral_mono' hU.measurableSet fun x hx => ?_
        have hδ0 : 0 < truncBdist U x := truncBdist_pos_of_isOpen hU hc_ne hx
        have hδ1 : truncBdist U x ≤ 1 := (truncBdist_le_half U x).trans (by norm_num)
        have h1_le : 1 ≤ m⁻¹ * bdistWeight s b (truncBdist U x) :=
          (le_inv_mul_iff₀ hm_pos).mpr (by simpa using hm_le hδ0 hδ1)
        calc ‖f₀ x‖ₑ ^ 2
            = ENNReal.ofReal 1 * ‖f₀ x‖ₑ ^ 2 := by simp
          _ ≤ ENNReal.ofReal (m⁻¹ * bdistWeight s b (truncBdist U x)) * ‖f₀ x‖ₑ ^ 2 :=
              mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal h1_le) zero_le
          _ = ENNReal.ofReal m⁻¹ *
                (ENNReal.ofReal (bdistWeight s b (truncBdist U x)) * ‖f₀ x‖ₑ ^ 2) := by
              rw [ENNReal.ofReal_mul (inv_nonneg.mpr hm_pos.le), mul_assoc]
    _ = ENNReal.ofReal m⁻¹ *
          ∫⁻ x in U, ENNReal.ofReal (bdistWeight s b (truncBdist U x)) * ‖f₀ x‖ₑ ^ 2 :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

private lemma harmonic_far_lintegral_le {n : ℕ} (hn : 1 ≤ n) {s b C_far : ℝ}
    (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) (hC_far_pos : 0 < C_far)
    (hfar_le : ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      (∫⁻ y in {y : Cn n | a ≤ ‖y‖}, ENNReal.ofReal (logGagliardoKernel n s b y)) ≤
        ENNReal.ofReal (C_far * bdistWeight s b a))
    {U : Set (Cn n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    {h : Cn n → ℂ} (f : L2Fn n) (hf_ae_h : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume] h) :
    (∫⁻ x : Cn n, ∫⁻ y : Cn n,
        {p : Cn n × Cn n | p.1 ∈ U ∧ truncBdist U p.1 / 4 ≤ ‖p.2‖}.indicator
          (fun p => 2 * ‖h p.1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b p.2)) (x, y)) ≤
      ENNReal.ofReal (2 * C_far * ((4 : ℝ) ^ (2 * s) * (1 + Real.log 4) ^ (2 * b))) *
        ∫⁻ x in U,
          ENNReal.ofReal (bdistWeight s b (truncBdist U x)) *
            ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
  let K₄ : ℝ := (4 : ℝ) ^ (2 * s) * (1 + Real.log 4) ^ (2 * b)
  have hK₄_pos : 0 < K₄ :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]) _)
  have hc_ne : Uᶜ.Nonempty := compl_nonempty_of_isBounded hn hUb
  let S_far : Set (Cn n × Cn n) :=
    {p : Cn n × Cn n | p.1 ∈ U ∧ truncBdist U p.1 / 4 ≤ ‖p.2‖}
  let F_far : Cn n → Cn n → ℝ≥0∞ := fun x y =>
    S_far.indicator (fun p =>
      2 * ‖h p.1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b p.2)) (x, y)
  have hpt_x : ∀ x : Cn n, (∫⁻ y : Cn n, F_far x y) ≤
      U.indicator (fun x =>
        ENNReal.ofReal (2 * C_far * K₄) *
          (ENNReal.ofReal (bdistWeight s b (truncBdist U x)) * ‖h x‖ₑ ^ 2)) x := by
    intro x
    by_cases hxU : x ∈ U
    · rw [Set.indicator_of_mem hxU]
      let δ_x : ℝ := truncBdist U x
      have hδ0 : 0 < δ_x := truncBdist_pos_of_isOpen hU hc_ne hxU
      have hδ1 : δ_x ≤ 1 := (truncBdist_le_half U x).trans (by norm_num)
      have ha0 : 0 < δ_x / 4 := by positivity
      have ha1 : δ_x / 4 ≤ 1 := by linarith
      have hF_eq : (fun y : Cn n => F_far x y) =
          {y : Cn n | δ_x / 4 ≤ ‖y‖}.indicator (fun y =>
            (2 * ‖h x‖ₑ ^ 2) * ENNReal.ofReal (logGagliardoKernel n s b y)) := by
        ext y
        by_cases hy : δ_x / 4 ≤ ‖y‖
        · have hm : (x, y) ∈ S_far := ⟨hxU, hy⟩
          have hm' : y ∈ {z : Cn n | δ_x / 4 ≤ ‖z‖} := hy
          simp [F_far, Set.indicator_of_mem hm, Set.indicator_of_mem hm']
        · have hm : (x, y) ∉ S_far := fun hh => hy hh.2
          have hm' : y ∉ {z : Cn n | δ_x / 4 ≤ ‖z‖} := hy
          simp [F_far, Set.indicator_of_notMem hm, Set.indicator_of_notMem hm']
      have hw_cmp : bdistWeight s b (δ_x / 4) ≤ K₄ * bdistWeight s b δ_x :=
        bdistWeight_le_of_comparable hs.1.le hb (by norm_num) ha0 ha1 hδ0 hδ1
          (by linarith) (by linarith)
      rw [hF_eq, lintegral_indicator (measurableSet_le measurable_const measurable_norm),
        lintegral_const_mul _ (measurable_logGagliardoKernel n s b).ennreal_ofReal]
      calc (2 * ‖h x‖ₑ ^ 2) *
              (∫⁻ y in {y : Cn n | δ_x / 4 ≤ ‖y‖},
                ENNReal.ofReal (logGagliardoKernel n s b y))
          ≤ (2 * ‖h x‖ₑ ^ 2) * ENNReal.ofReal (C_far * bdistWeight s b (δ_x / 4)) :=
            mul_le_mul_of_nonneg_left (hfar_le ha0 ha1) zero_le
        _ ≤ (2 * ‖h x‖ₑ ^ 2) * ENNReal.ofReal (C_far * (K₄ * bdistWeight s b δ_x)) :=
            mul_le_mul_of_nonneg_left
              (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hw_cmp hC_far_pos.le))
              zero_le
        _ = ENNReal.ofReal (2 * C_far * K₄) *
              (ENNReal.ofReal (bdistWeight s b δ_x) * ‖h x‖ₑ ^ 2) := by
            have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
            rw [h2_eq, show C_far * (K₄ * bdistWeight s b δ_x) =
                (C_far * K₄) * bdistWeight s b δ_x by ring,
              ENNReal.ofReal_mul (mul_nonneg hC_far_pos.le hK₄_pos.le),
              show 2 * C_far * K₄ = 2 * (C_far * K₄) by ring,
              ENNReal.ofReal_mul zero_le_two]
            ring
    · have h0 : ∀ y : Cn n, F_far x y = 0 := fun y =>
        Set.indicator_of_notMem (fun hm => hxU hm.1) _
      simp [h0, Set.indicator_of_notMem hxU]
  have hW_eq_h :
      (∫⁻ x in U, ENNReal.ofReal (bdistWeight s b (truncBdist U x)) * ‖h x‖ₑ ^ 2) =
        ∫⁻ x in U,
          ENNReal.ofReal (bdistWeight s b (truncBdist U x)) *
            ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hf_ae_h] with x hx
    rw [hx]
  calc (∫⁻ x : Cn n, ∫⁻ y : Cn n, F_far x y)
      ≤ ∫⁻ x : Cn n, U.indicator (fun x =>
          ENNReal.ofReal (2 * C_far * K₄) *
            (ENNReal.ofReal (bdistWeight s b (truncBdist U x)) * ‖h x‖ₑ ^ 2)) x :=
        lintegral_mono hpt_x
    _ = ENNReal.ofReal (2 * C_far * K₄) *
          ∫⁻ x in U, ENNReal.ofReal (bdistWeight s b (truncBdist U x)) * ‖h x‖ₑ ^ 2 := by
        rw [lintegral_indicator hU.measurableSet, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (2 * C_far * K₄) *
          ∫⁻ x in U,
            ENNReal.ofReal (bdistWeight s b (truncBdist U x)) *
              ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by rw [hW_eq_h]

private lemma harmonic_near_lintegral_le {n : ℕ} (hn : 1 ≤ n) {s b C_near C_grad : ℝ}
    (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) (hC_near_pos : 0 < C_near) (hC_grad_pos : 0 < C_grad)
    (hnear_le : ∀ {a : ℝ}, 0 < a → a ≤ 1 →
      (∫⁻ y in Metric.ball (0 : Cn n) a,
        ENNReal.ofReal (‖y‖ ^ 2) * ENNReal.ofReal (logGagliardoKernel n s b y)) ≤
        ENNReal.ofReal (C_near * a ^ 2 * bdistWeight s b a))
    (hgrad_le : ∀ {U : Set (Cn n)}, IsOpen U → Bornology.IsBounded U →
      ∀ (f : L2Fn n), IsHarmonicOn U ((f : L2Fn n) : Cn n → ℂ) →
        ∀ {x : Cn n}, x ∈ U → ∀ {y : Cn n}, ‖y‖ < truncBdist U x / 4 →
          ‖harmonicReg U f (x + y) - harmonicReg U f x‖ ^ 2 ≤
            C_grad * ‖y‖ ^ 2 * (truncBdist U x ^ (2 * n + 2))⁻¹ *
              ∫ z in Metric.ball x (truncBdist U x / 2),
                ‖((f : L2Fn n) : Cn n → ℂ) z‖ ^ 2)
    {U : Set (Cn n)} (hU : IsOpen U) (hUb : Bornology.IsBounded U)
    (f : L2Fn n) (hf_harm : IsHarmonicOn U ((f : L2Fn n) : Cn n → ℂ)) :
    let h := U.indicator (harmonicReg U f)
    let K₄ := (4 : ℝ) ^ (2 * s) * (1 + Real.log 4) ^ (2 * b)
    let K₂ := (2 : ℝ) ^ (2 * s) * (1 + Real.log 2) ^ (2 * b)
    let C_N := C_grad * C_near * K₄ * K₂ * (2 : ℝ) ^ (2 * n) *
      (volume.real (Metric.ball (0 : Cn n) 1) + 1)
    (∫⁻ x : Cn n, ∫⁻ y : Cn n,
        {p : Cn n × Cn n | p.1 ∈ U ∧ ‖p.2‖ < truncBdist U p.1 / 4}.indicator
          (fun p => ‖h (p.1 + p.2) - h p.1‖ₑ ^ 2 *
            ENNReal.ofReal (logGagliardoKernel n s b p.2)) (x, y)) ≤
      ENNReal.ofReal C_N *
        ∫⁻ x in U,
          ENNReal.ofReal (bdistWeight s b (truncBdist U x)) *
            ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
  intro h K₄ K₂ C_N
  let V₁ : ℝ := volume.real (Metric.ball (0 : Cn n) 1)
  have hK₄_pos : 0 < K₄ :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]) _)
  have hK₂_pos : 0 < K₂ :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.rpow_pos_of_pos (by linarith [Real.log_nonneg one_le_two]) _)
  let L_const : ℝ := C_grad * C_near * K₄ * K₂ * (2 : ℝ) ^ (2 * n)
  have hL_pos : 0 < L_const :=
    mul_pos (mul_pos (mul_pos (mul_pos hC_grad_pos hC_near_pos) hK₄_pos) hK₂_pos) (by positivity)
  have hCN_pos : 0 < C_N :=
    mul_pos hL_pos (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)
  let f₀ : Cn n → ℂ := ((f : L2Fn n) : Cn n → ℂ)
  have hc_ne : Uᶜ.Nonempty := compl_nonempty_of_isBounded hn hUb
  let S_near : Set (Cn n × Cn n) :=
    {p : Cn n × Cn n | p.1 ∈ U ∧ ‖p.2‖ < truncBdist U p.1 / 4}
  let N_pt : Cn n → Cn n → ℝ≥0∞ := fun x y =>
    S_near.indicator (fun p =>
      ‖h (p.1 + p.2) - h p.1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b p.2)) (x, y)
  let f_m : Cn n → ℂ := (Lp.aestronglyMeasurable f).mk f₀
  have hf_m_meas : Measurable f_m := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  have hf_m_ae : f₀ =ᵐ[volume] f_m := (Lp.aestronglyMeasurable f).ae_eq_mk
  let E_zx : Set (Cn n × Cn n) :=
    {p : Cn n × Cn n | p.2 ∈ U ∧ p.1 ∈ Metric.ball p.2 (truncBdist U p.2)}
  have hE_zx_meas : MeasurableSet E_zx :=
    ((hU.preimage continuous_snd).inter
      (isOpen_lt (continuous_fst.dist continuous_snd)
        ((lipschitzWith_truncBdist U).continuous.comp continuous_snd))).measurableSet
  let Ψ : Cn n → Cn n → ℝ≥0∞ := fun x z =>
    E_zx.indicator (fun p =>
      ENNReal.ofReal (L_const * (truncBdist U p.2 ^ (2 * n))⁻¹ *
        bdistWeight s b (truncBdist U p.2)) * ‖f_m p.2‖ₑ ^ 2) (x, z)
  have hΨ_meas : Measurable (Function.uncurry Ψ) := by
    have hδ2 : Measurable fun p : Cn n × Cn n => truncBdist U p.2 :=
      (lipschitzWith_truncBdist U).continuous.measurable.comp measurable_snd
    have hw2 : Measurable fun p : Cn n × Cn n =>
        L_const * (truncBdist U p.2 ^ (2 * n))⁻¹ * bdistWeight s b (truncBdist U p.2) :=
      ((measurable_const.mul ((hδ2.pow_const (2 * n)).inv)).mul
        ((measurable_bdistWeight s b).comp hδ2))
    exact (hw2.ennreal_ofReal.mul ((hf_m_meas.comp measurable_snd).enorm.pow_const 2)).indicator
      hE_zx_meas
  have hnear_pt_x : ∀ x : Cn n, (∫⁻ y : Cn n, N_pt x y) ≤ ∫⁻ z : Cn n, Ψ x z := by
    intro x
    by_cases hxU : x ∈ U
    · let δ_x : ℝ := truncBdist U x
      have hδx_pos : 0 < δ_x := truncBdist_pos_of_isOpen hU hc_ne hxU
      have hδx_le1 : δ_x ≤ 1 := (truncBdist_le_half U x).trans (by norm_num)
      have ha0 : 0 < δ_x / 4 := by positivity
      have ha1 : δ_x / 4 ≤ 1 := by linarith
      let B_x : Set (Cn n) := Metric.ball x (δ_x / 2)
      let I_ball : ℝ≥0∞ := ∫⁻ z in B_x, ‖f_m z‖ₑ ^ 2
      have hboch_le : ENNReal.ofReal (∫ z in B_x, ‖f₀ z‖ ^ 2) ≤ I_ball := by
        have h2_int : IntegrableOn (fun z => ‖f₀ z‖ ^ 2) B_x volume :=
          (L2Fn.integrable_norm_sq f).integrableOn
        rw [integral_eq_lintegral_of_nonneg_ae
          (Filter.Eventually.of_forall fun _ => sq_nonneg _) h2_int.aestronglyMeasurable]
        have htoReal_le : ∀ q : ℝ≥0∞, ENNReal.ofReal q.toReal ≤ q := fun q => by
          rcases eq_or_ne q ⊤ with rfl | hq
          · simp
          · rw [ENNReal.ofReal_toReal hq]
        refine (htoReal_le _).trans (le_of_eq ?_)
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hf_m_ae] with z hz
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, hz]
      have hN_y_le : ∀ y : Cn n, N_pt x y ≤
          (Metric.ball (0 : Cn n) (δ_x / 4)).indicator (fun y =>
            (ENNReal.ofReal (C_grad * (δ_x ^ (2 * n + 2))⁻¹) * I_ball) *
              (ENNReal.ofReal (‖y‖ ^ 2) * ENNReal.ofReal (logGagliardoKernel n s b y))) y := by
        intro y
        by_cases hy : ‖y‖ < δ_x / 4
        · have hmS : (x, y) ∈ S_near := ⟨hxU, hy⟩
          have hmB : y ∈ Metric.ball (0 : Cn n) (δ_x / 4) := by simpa using hy
          rw [show N_pt x y = ‖h (x + y) - h x‖ₑ ^ 2 *
              ENNReal.ofReal (logGagliardoKernel n s b y) by
            simp [N_pt, Set.indicator_of_mem hmS], Set.indicator_of_mem hmB]
          have hxyU : x + y ∈ U := by
            refine ball_bdist_subset_of_isOpen hU hxU ?_
            rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
            have := truncBdist_le_bdist U x
            dsimp [δ_x] at hy
            linarith
          have hhx : h x = harmonicReg U f x := Set.indicator_of_mem hxU _
          have hhxy : h (x + y) = harmonicReg U f (x + y) := Set.indicator_of_mem hxyU _
          have hgrad := hgrad_le hU hUb f hf_harm hxU hy
          have hsq_eq : ‖h (x + y) - h x‖ₑ ^ 2 =
              ENNReal.ofReal (‖harmonicReg U f (x + y) - harmonicReg U f x‖ ^ 2) := by
            rw [hhxy, hhx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
          rw [hsq_eq]
          have hc_nn : 0 ≤ C_grad * (δ_x ^ (2 * n + 2))⁻¹ :=
            mul_nonneg hC_grad_pos.le (inv_nonneg.mpr (pow_nonneg hδx_pos.le _))
          have hdiff_enn : ENNReal.ofReal (‖harmonicReg U f (x + y) - harmonicReg U f x‖ ^ 2) ≤
              (ENNReal.ofReal (C_grad * (δ_x ^ (2 * n + 2))⁻¹) * I_ball) *
                ENNReal.ofReal (‖y‖ ^ 2) := by
            calc ENNReal.ofReal (‖harmonicReg U f (x + y) - harmonicReg U f x‖ ^ 2)
                ≤ ENNReal.ofReal ((C_grad * (δ_x ^ (2 * n + 2))⁻¹) * ‖y‖ ^ 2 *
                    ∫ z in B_x, ‖f₀ z‖ ^ 2) := by
                  refine ENNReal.ofReal_le_ofReal (hgrad.trans_eq ?_)
                  dsimp [δ_x, B_x]; ring
              _ = ENNReal.ofReal (C_grad * (δ_x ^ (2 * n + 2))⁻¹) * ENNReal.ofReal (‖y‖ ^ 2) *
                    ENNReal.ofReal (∫ z in B_x, ‖f₀ z‖ ^ 2) := by
                  rw [ENNReal.ofReal_mul (mul_nonneg hc_nn (sq_nonneg ‖y‖)),
                    ENNReal.ofReal_mul hc_nn]
              _ ≤ ENNReal.ofReal (C_grad * (δ_x ^ (2 * n + 2))⁻¹) * ENNReal.ofReal (‖y‖ ^ 2) *
                    I_ball := mul_le_mul_of_nonneg_left hboch_le zero_le
              _ = (ENNReal.ofReal (C_grad * (δ_x ^ (2 * n + 2))⁻¹) * I_ball) *
                    ENNReal.ofReal (‖y‖ ^ 2) := by ring
          exact (mul_le_mul_of_nonneg_right hdiff_enn zero_le).trans_eq (mul_assoc _ _ _)
        · have hmS : (x, y) ∉ S_near := fun hm => hy hm.2
          have hmB : y ∉ Metric.ball (0 : Cn n) (δ_x / 4) := by simpa using hy
          simp [N_pt, Set.indicator_of_notMem hmS, Set.indicator_of_notMem hmB]
      have hw4_cmp : bdistWeight s b (δ_x / 4) ≤ K₄ * bdistWeight s b δ_x :=
        bdistWeight_le_of_comparable hs.1.le hb (by norm_num) ha0 ha1 hδx_pos hδx_le1
          (by linarith) (by linarith)
      have hy_int_le : (∫⁻ y : Cn n, N_pt x y) ≤
          ENNReal.ofReal ((C_grad * C_near * K₄) * (δ_x ^ (2 * n))⁻¹ * bdistWeight s b δ_x) *
            I_ball := by
        have hkern_meas : Measurable fun y : Cn n =>
            ENNReal.ofReal (‖y‖ ^ 2) * ENNReal.ofReal (logGagliardoKernel n s b y) :=
          ((measurable_norm.pow_const 2).ennreal_ofReal).mul
            (measurable_logGagliardoKernel n s b).ennreal_ofReal
        have hc_nn : 0 ≤ C_grad * (δ_x ^ (2 * n + 2))⁻¹ :=
          mul_nonneg hC_grad_pos.le (inv_nonneg.mpr (pow_nonneg hδx_pos.le _))
        have hreal_le : (C_grad * (δ_x ^ (2 * n + 2))⁻¹) *
              (C_near * (δ_x / 4) ^ 2 * bdistWeight s b (δ_x / 4)) ≤
            (C_grad * C_near * K₄) * (δ_x ^ (2 * n))⁻¹ * bdistWeight s b δ_x := by
          have hsq4 : (δ_x / 4) ^ 2 ≤ δ_x ^ 2 :=
            pow_le_pow_left₀ (by positivity) (by linarith) 2
          have hcancel : (δ_x ^ (2 * n + 2))⁻¹ * δ_x ^ 2 = (δ_x ^ (2 * n))⁻¹ := by
            rw [pow_add, mul_inv, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hδx_pos.ne'), mul_one]
          calc (C_grad * (δ_x ^ (2 * n + 2))⁻¹) *
                  (C_near * (δ_x / 4) ^ 2 * bdistWeight s b (δ_x / 4))
              ≤ (C_grad * (δ_x ^ (2 * n + 2))⁻¹) *
                  (C_near * δ_x ^ 2 * (K₄ * bdistWeight s b δ_x)) := by
                refine mul_le_mul_of_nonneg_left ?_ hc_nn
                exact mul_le_mul (mul_le_mul_of_nonneg_left hsq4 hC_near_pos.le) hw4_cmp
                  (bdistWeight_pos ha0 ha1).le (by positivity)
            _ = (C_grad * C_near * K₄) * ((δ_x ^ (2 * n + 2))⁻¹ * δ_x ^ 2) *
                  bdistWeight s b δ_x := by ring
            _ = (C_grad * C_near * K₄) * (δ_x ^ (2 * n))⁻¹ * bdistWeight s b δ_x := by
                rw [hcancel]
        calc (∫⁻ y : Cn n, N_pt x y)
            ≤ ∫⁻ y : Cn n, (Metric.ball (0 : Cn n) (δ_x / 4)).indicator (fun y =>
                (ENNReal.ofReal (C_grad * (δ_x ^ (2 * n + 2))⁻¹) * I_ball) *
                  (ENNReal.ofReal (‖y‖ ^ 2) * ENNReal.ofReal (logGagliardoKernel n s b y))) y :=
              lintegral_mono hN_y_le
          _ = (ENNReal.ofReal (C_grad * (δ_x ^ (2 * n + 2))⁻¹) * I_ball) *
                ∫⁻ y in Metric.ball (0 : Cn n) (δ_x / 4),
                  ENNReal.ofReal (‖y‖ ^ 2) * ENNReal.ofReal (logGagliardoKernel n s b y) := by
              rw [lintegral_indicator measurableSet_ball, lintegral_const_mul _ hkern_meas]
          _ ≤ (ENNReal.ofReal (C_grad * (δ_x ^ (2 * n + 2))⁻¹) * I_ball) *
                ENNReal.ofReal (C_near * (δ_x / 4) ^ 2 * bdistWeight s b (δ_x / 4)) :=
              mul_le_mul_of_nonneg_left (hnear_le ha0 ha1) zero_le
          _ = ENNReal.ofReal ((C_grad * (δ_x ^ (2 * n + 2))⁻¹) *
                (C_near * (δ_x / 4) ^ 2 * bdistWeight s b (δ_x / 4))) * I_ball := by
              rw [mul_right_comm, ← ENNReal.ofReal_mul hc_nn]
          _ ≤ ENNReal.ofReal ((C_grad * C_near * K₄) * (δ_x ^ (2 * n))⁻¹ * bdistWeight s b δ_x) *
                I_ball := mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hreal_le) zero_le
      refine hy_int_le.trans ?_
      dsimp [I_ball]
      rw [← lintegral_const_mul _ (hf_m_meas.enorm.pow_const 2),
        ← lintegral_indicator measurableSet_ball]
      refine lintegral_mono fun z => ?_
      by_cases hzB : z ∈ B_x
      · rw [Set.indicator_of_mem hzB]
        have hdist_zx : dist z x < δ_x / 2 := Metric.mem_ball.mp hzB
        have hzU : z ∈ U := by
          refine ball_bdist_subset_of_isOpen hU hxU ?_
          rw [Metric.mem_ball]
          have := truncBdist_le_bdist U x
          dsimp [δ_x] at hdist_zx
          linarith
        let δ_z : ℝ := truncBdist U z
        have hlip_zx : |δ_z - δ_x| ≤ dist z x := by
          simpa [δ_z, δ_x, Real.dist_eq] using (lipschitzWith_truncBdist U).dist_le_mul z x
        have hsub1 : δ_x - δ_z ≤ |δ_z - δ_x| := by
          rw [abs_sub_comm]; exact le_abs_self _
        have hsub2 : δ_z - δ_x ≤ |δ_z - δ_x| := le_abs_self _
        have hδx_lt_2δz : δ_x < 2 * δ_z := by linarith
        have hδz_lt_2δx : δ_z < 2 * δ_x := by linarith
        have hδz_pos : 0 < δ_z := by linarith
        have hδz_le1 : δ_z ≤ 1 := (truncBdist_le_half U z).trans (by norm_num)
        have hx_in_Bz : x ∈ Metric.ball z δ_z := by
          rw [Metric.mem_ball, dist_comm]
          linarith
        have hmE : (x, z) ∈ E_zx := ⟨hzU, hx_in_Bz⟩
        rw [show Ψ x z = ENNReal.ofReal (L_const * (δ_z ^ (2 * n))⁻¹ * bdistWeight s b δ_z) *
            ‖f_m z‖ₑ ^ 2 by simp [Ψ, δ_z, Set.indicator_of_mem hmE]]
        refine mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal ?_) zero_le
        have hinv_le : (δ_x ^ (2 * n))⁻¹ ≤ (2 : ℝ) ^ (2 * n) * (δ_z ^ (2 * n))⁻¹ := by
          have hpow_le : (δ_z / 2) ^ (2 * n) ≤ δ_x ^ (2 * n) :=
            pow_le_pow_left₀ (by positivity) (by linarith) (2 * n)
          calc (δ_x ^ (2 * n))⁻¹
              ≤ ((δ_z / 2) ^ (2 * n))⁻¹ :=
                inv_anti₀ (pow_pos (half_pos hδz_pos) _) hpow_le
            _ = (2 : ℝ) ^ (2 * n) * (δ_z ^ (2 * n))⁻¹ := by
                rw [div_pow, inv_div, div_eq_mul_inv, mul_comm]
        have hw2_cmp : bdistWeight s b δ_x ≤ K₂ * bdistWeight s b δ_z :=
          bdistWeight_le_of_comparable hs.1.le hb one_le_two hδx_pos hδx_le1 hδz_pos hδz_le1
            hδx_lt_2δz.le hδz_lt_2δx.le
        calc (C_grad * C_near * K₄) * (δ_x ^ (2 * n))⁻¹ * bdistWeight s b δ_x
            = (C_grad * C_near * K₄) * ((δ_x ^ (2 * n))⁻¹ * bdistWeight s b δ_x) := by ring
          _ ≤ (C_grad * C_near * K₄) *
                (((2 : ℝ) ^ (2 * n) * (δ_z ^ (2 * n))⁻¹) * (K₂ * bdistWeight s b δ_z)) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul hinv_le hw2_cmp (bdistWeight_pos hδx_pos hδx_le1).le (by positivity)
          _ = L_const * (δ_z ^ (2 * n))⁻¹ * bdistWeight s b δ_z := by dsimp [L_const]; ring
      · have hzB' : z ∉ Metric.ball x (δ_x / 2) := hzB
        simp [Set.indicator_of_notMem hzB']
    · have h0 : ∀ y : Cn n, N_pt x y = 0 := fun y =>
        Set.indicator_of_notMem (fun hm => hxU hm.1) _
      simp [h0]
  have hΨ_z_le : ∀ z : Cn n, (∫⁻ x : Cn n, Ψ x z) ≤
      U.indicator (fun z =>
        ENNReal.ofReal C_N *
          (ENNReal.ofReal (bdistWeight s b (truncBdist U z)) * ‖f_m z‖ₑ ^ 2)) z := by
    intro z
    by_cases hzU : z ∈ U
    · rw [Set.indicator_of_mem hzU]
      let δ_z : ℝ := truncBdist U z
      have hδz_pos : 0 < δ_z := truncBdist_pos_of_isOpen hU hc_ne hzU
      have hδz_le1 : δ_z ≤ 1 := (truncBdist_le_half U z).trans (by norm_num)
      let c_z : ℝ≥0∞ :=
        ENNReal.ofReal (L_const * (δ_z ^ (2 * n))⁻¹ * bdistWeight s b δ_z) * ‖f_m z‖ₑ ^ 2
      have hΨ_eq : (fun x : Cn n => Ψ x z) =
          (Metric.ball z δ_z).indicator (fun _ => c_z) := by
        ext x
        by_cases hxB : x ∈ Metric.ball z δ_z
        · have hm : (x, z) ∈ E_zx := ⟨hzU, hxB⟩
          simp [Ψ, c_z, δ_z, Set.indicator_of_mem hm, Set.indicator_of_mem hxB]
        · have hm : (x, z) ∉ E_zx := fun hh => hxB hh.2
          simp [Ψ, Set.indicator_of_notMem hm, Set.indicator_of_notMem hxB]
      have hc_nn : 0 ≤ L_const * (δ_z ^ (2 * n))⁻¹ * bdistWeight s b δ_z :=
        mul_nonneg (mul_nonneg hL_pos.le (inv_nonneg.mpr (pow_nonneg hδz_pos.le _)))
          (bdistWeight_pos hδz_pos hδz_le1).le
      have hcancel_vol :
          (L_const * (δ_z ^ (2 * n))⁻¹ * bdistWeight s b δ_z) * (V₁ * δ_z ^ (2 * n)) ≤
            C_N * bdistWeight s b δ_z := by
        have h1 : (L_const * (δ_z ^ (2 * n))⁻¹ * bdistWeight s b δ_z) * (V₁ * δ_z ^ (2 * n)) =
            L_const * V₁ * bdistWeight s b δ_z := by
          calc (L_const * (δ_z ^ (2 * n))⁻¹ * bdistWeight s b δ_z) * (V₁ * δ_z ^ (2 * n))
              = L_const * V₁ * bdistWeight s b δ_z * ((δ_z ^ (2 * n))⁻¹ * δ_z ^ (2 * n)) := by ring
            _ = L_const * V₁ * bdistWeight s b δ_z := by
                rw [inv_mul_cancel₀ (pow_ne_zero _ hδz_pos.ne'), mul_one]
        rw [h1]
        have hw_pos : 0 < bdistWeight s b δ_z := bdistWeight_pos hδz_pos hδz_le1
        have hV_le : V₁ ≤ V₁ + 1 := le_add_of_nonneg_right zero_le_one
        dsimp [C_N, L_const, V₁]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hV_le hL_pos.le) hw_pos.le
      rw [hΨ_eq, lintegral_indicator_const measurableSet_ball c_z,
        volume_ball_cn z hδz_pos]
      dsimp [c_z]
      calc (ENNReal.ofReal (L_const * (δ_z ^ (2 * n))⁻¹ * bdistWeight s b δ_z) * ‖f_m z‖ₑ ^ 2) *
              ENNReal.ofReal (V₁ * δ_z ^ (2 * n))
          = ENNReal.ofReal ((L_const * (δ_z ^ (2 * n))⁻¹ * bdistWeight s b δ_z) *
              (V₁ * δ_z ^ (2 * n))) * ‖f_m z‖ₑ ^ 2 := by
            rw [mul_right_comm, ← ENNReal.ofReal_mul hc_nn]
        _ ≤ ENNReal.ofReal (C_N * bdistWeight s b δ_z) * ‖f_m z‖ₑ ^ 2 :=
            mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hcancel_vol) zero_le
        _ = ENNReal.ofReal C_N * (ENNReal.ofReal (bdistWeight s b δ_z) * ‖f_m z‖ₑ ^ 2) := by
            rw [ENNReal.ofReal_mul hCN_pos.le, mul_assoc]
    · have h0 : ∀ x : Cn n, Ψ x z = 0 := fun x =>
        Set.indicator_of_notMem (fun hm => hzU hm.1) _
      simp [h0, Set.indicator_of_notMem hzU]
  have hW_eq_fm :
      (∫⁻ z in U, ENNReal.ofReal (bdistWeight s b (truncBdist U z)) * ‖f_m z‖ₑ ^ 2) =
        ∫⁻ z in U, ENNReal.ofReal (bdistWeight s b (truncBdist U z)) * ‖f₀ z‖ₑ ^ 2 := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hf_m_ae] with z hz
    rw [hz]
  calc (∫⁻ x : Cn n, ∫⁻ y : Cn n, N_pt x y)
      ≤ ∫⁻ x : Cn n, ∫⁻ z : Cn n, Ψ x z := lintegral_mono hnear_pt_x
    _ = ∫⁻ z : Cn n, ∫⁻ x : Cn n, Ψ x z := lintegral_lintegral_swap hΨ_meas.aemeasurable
    _ ≤ ∫⁻ z : Cn n, U.indicator (fun z =>
          ENNReal.ofReal C_N *
            (ENNReal.ofReal (bdistWeight s b (truncBdist U z)) * ‖f_m z‖ₑ ^ 2)) z :=
        lintegral_mono hΨ_z_le
    _ = ENNReal.ofReal C_N *
          ∫⁻ z in U, ENNReal.ofReal (bdistWeight s b (truncBdist U z)) * ‖f_m z‖ₑ ^ 2 := by
        rw [lintegral_indicator hU.measurableSet, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal C_N *
          ∫⁻ z in U, ENNReal.ofReal (bdistWeight s b (truncBdist U z)) * ‖f₀ z‖ₑ ^ 2 := by
        rw [hW_eq_fm]

private lemma harmonic_l2Fn_bound {n : ℕ} (hn : 1 ≤ n) (s b : ℝ)
    (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ (U : Set (Cn n)), IsOpen U → Bornology.IsBounded U →
        ∀ (f : L2Fn n),
          ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Uᶜ] 0 →
          IsHarmonicOn U ((f : L2Fn n) : Cn n → ℂ) →
          ENNReal.ofReal (‖f‖ ^ 2) + logGagliardoSeminormSqFn s b f ≤
            ENNReal.ofReal C₀ *
              ∫⁻ x in U,
                ENNReal.ofReal (bdistWeight s b (truncBdist U x)) *
                  ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
  obtain ⟨m, hm_pos, hm_le⟩ := exists_bdistWeight_lower_bound hs.1 hb
  obtain ⟨C_far, hC_far_pos, hfar_le⟩ := lintegral_logGagliardoKernel_far_le (n := n) s b hs.1 hb
  obtain ⟨C_near, hC_near_pos, hnear_le⟩ :=
    lintegral_norm_sq_mul_logGagliardoKernel_near_le hn s b hs hb
  obtain ⟨C_grad, hC_grad_pos, hgrad_le⟩ := exists_harmonicReg_sub_sq_le hn
  let K₄ : ℝ := (4 : ℝ) ^ (2 * s) * (1 + Real.log 4) ^ (2 * b)
  have hK₄_pos : 0 < K₄ :=
    mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.rpow_pos_of_pos (by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]) _)
  let K₂ : ℝ := (2 : ℝ) ^ (2 * s) * (1 + Real.log 2) ^ (2 * b)
  have hK₂_pos : 0 < K₂ :=
    mul_pos (Real.rpow_pos_of_pos zero_lt_two _)
      (Real.rpow_pos_of_pos (by linarith [Real.log_nonneg one_le_two]) _)
  let C_N : ℝ := C_grad * C_near * K₄ * K₂ * (2 : ℝ) ^ (2 * n) *
    (volume.real (Metric.ball (0 : Cn n) 1) + 1)
  have hCN_pos : 0 < C_N :=
    mul_pos
      (mul_pos (mul_pos (mul_pos (mul_pos hC_grad_pos hC_near_pos) hK₄_pos) hK₂_pos)
        (by positivity))
      (add_pos_of_nonneg_of_pos ENNReal.toReal_nonneg zero_lt_one)
  let C₀ : ℝ := m⁻¹ + 2 * C_N + 8 * C_far * K₄
  have hC₀_pos : 0 < C₀ := by
    dsimp [C₀]
    have : 0 < m⁻¹ := inv_pos.mpr hm_pos
    positivity
  refine ⟨C₀, hC₀_pos, fun U hU hUb f hf_supp hf_harm => ?_⟩
  let f₀ : Cn n → ℂ := ((f : L2Fn n) : Cn n → ℂ)
  let W_int : ℝ≥0∞ :=
    ∫⁻ x in U, ENNReal.ofReal (bdistWeight s b (truncBdist U x)) * ‖f₀ x‖ₑ ^ 2
  have hc_ne : Uᶜ.Nonempty := compl_nonempty_of_isBounded hn hUb
  have hl2_le : ENNReal.ofReal (‖f‖ ^ 2) ≤ ENNReal.ofReal m⁻¹ * W_int :=
    harmonic_l2_norm_le hn hm_pos hm_le hU hUb f hf_supp
  let h : Cn n → ℂ := U.indicator (harmonicReg U f)
  have hh_meas : Measurable h :=
    measurable_indicator_of_continuousOn_isOpen hU (continuousOn_harmonicReg hn hU hUb f hf_harm)
  have hf_ae_h : f₀ =ᵐ[volume] h := by
    have hae_U := (ae_restrict_iff' hU.measurableSet).mp (harmonicReg_ae_eq hn hU hUb f hf_harm)
    have hae_Uc := (ae_restrict_iff' hU.measurableSet.compl).mp hf_supp
    filter_upwards [hae_U, hae_Uc] with x hxU hxUc
    by_cases hx : x ∈ U
    · simp [h, f₀, Set.indicator_of_mem hx, (hxU hx).symm]
    · simp [h, f₀, Set.indicator_of_notMem hx, hxUc hx]
  let Φ : Cn n → Cn n → ℝ≥0∞ := fun x y =>
    ‖h (x + y) - h x‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y)
  have hΦ_meas : Measurable (Function.uncurry Φ) := measurable_diff_sq_mul_kernel s b hh_meas
  have hΦ_symm : ∀ x y : Cn n, Φ (x + y) (-y) = Φ x y := by
    intro x y
    dsimp [Φ]
    have h1 : ‖h x - h (x + y)‖ₑ = ‖h (x + y) - h x‖ₑ := by
      rw [← neg_sub, enorm_neg]
    have h2 : logGagliardoKernel n s b (-y) = logGagliardoKernel n s b y := by
      unfold logGagliardoKernel; simp [norm_neg]
    rw [add_neg_cancel_right, h1, h2]
  have hsem_eq : logGagliardoSeminormSqFn s b f = ∫⁻ x : Cn n, ∫⁻ y : Cn n, Φ x y := by
    unfold logGagliardoSeminormSqFn
    have h1 : (∫⁻ y : Cn n, ∫⁻ x : Cn n,
          ‖f₀ (x + y) - f₀ x‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y)) =
        ∫⁻ y : Cn n, ∫⁻ x : Cn n, Φ x y := by
      refine lintegral_congr fun y => lintegral_congr_ae ?_
      have h_shift : (fun x : Cn n => f₀ (x + y)) =ᵐ[volume] (fun x : Cn n => h (x + y)) :=
        (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp hf_ae_h
      filter_upwards [h_shift, hf_ae_h] with x hxy hx
      dsimp [Φ]; rw [hxy, hx]
    exact h1.trans (lintegral_lintegral_swap (measurable_uncurry_swap hΦ_meas).aemeasurable)
  let d : Cn n → ℝ := U.indicator (truncBdist U)
  have hd_meas : Measurable d :=
    (lipschitzWith_truncBdist U).continuous.measurable.indicator hU.measurableSet
  let D_le : Set (Cn n × Cn n) := {p : Cn n × Cn n | d (p.1 + p.2) ≤ d p.1}
  have hD_le_meas : MeasurableSet D_le :=
    measurableSet_le (hd_meas.comp (measurable_fst.add measurable_snd))
      (hd_meas.comp measurable_fst)
  let G : Cn n → Cn n → ℝ≥0∞ := fun x y => D_le.indicator (Function.uncurry Φ) (x, y)
  have hG_meas : Measurable (Function.uncurry G) := hΦ_meas.indicator hD_le_meas
  have hΦ_le_G : ∀ x y : Cn n, Φ x y ≤ G x y + G (x + y) (-y) := by
    intro x y
    rcases le_total (d (x + y)) (d x) with hle | hge
    · have hm : (x, y) ∈ D_le := hle
      simp [G, Set.indicator_of_mem hm]
    · have hm : (x + y, -y) ∈ D_le := by
        show d ((x + y) + (-y)) ≤ d (x + y)
        simpa [add_neg_cancel_right] using hge
      have hG2 : G (x + y) (-y) = Φ x y := by
        simp [G, Set.indicator_of_mem hm, Function.uncurry, hΦ_symm x y]
      rw [hG2]
      exact le_add_self
  have hsem_le_G : logGagliardoSeminormSqFn s b f ≤ 2 * ∫⁻ x : Cn n, ∫⁻ y : Cn n, G x y := by
    rw [hsem_eq]
    exact lintegral_le_two_mul_of_symm_bound hG_meas hΦ_le_G
  let S_near : Set (Cn n × Cn n) :=
    {p : Cn n × Cn n | p.1 ∈ U ∧ ‖p.2‖ < truncBdist U p.1 / 4}
  have hS_near_meas : MeasurableSet S_near :=
    (hU.measurableSet.preimage measurable_fst).inter
      (measurableSet_lt (measurable_norm.comp measurable_snd)
        (((lipschitzWith_truncBdist U).continuous.measurable.comp measurable_fst).div_const 4))
  let S_far : Set (Cn n × Cn n) :=
    {p : Cn n × Cn n | p.1 ∈ U ∧ truncBdist U p.1 / 4 ≤ ‖p.2‖}
  have hS_far_meas : MeasurableSet S_far :=
    (hU.measurableSet.preimage measurable_fst).inter
      (measurableSet_le
        (((lipschitzWith_truncBdist U).continuous.measurable.comp measurable_fst).div_const 4)
        (measurable_norm.comp measurable_snd))
  let N_pt : Cn n → Cn n → ℝ≥0∞ := fun x y => S_near.indicator (Function.uncurry Φ) (x, y)
  have hN_pt_meas : Measurable (Function.uncurry N_pt) := hΦ_meas.indicator hS_near_meas
  let F_far : Cn n → Cn n → ℝ≥0∞ := fun x y =>
    S_far.indicator (fun p =>
      2 * ‖h p.1‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b p.2)) (x, y)
  have hF_far_meas : Measurable (Function.uncurry F_far) :=
    measurable_two_norm_sq_mul_kernel_indicator s b hS_far_meas hh_meas
  have hG_split : ∀ x y : Cn n, G x y ≤ N_pt x y + F_far x y + F_far (x + y) (-y) := by
    intro x y
    by_cases hd_mem : (x, y) ∈ D_le
    · rw [show G x y = Φ x y by simp [G, Set.indicator_of_mem hd_mem, Function.uncurry]]
      by_cases hxU : x ∈ U
      · rcases lt_or_ge ‖y‖ (truncBdist U x / 4) with hy_lt | hy_ge
        · have hm : (x, y) ∈ S_near := ⟨hxU, hy_lt⟩
          have hN : N_pt x y = Φ x y := by simp [N_pt, Set.indicator_of_mem hm, Function.uncurry]
          rw [hN]
          exact le_self_add.trans le_self_add
        · have hm1 : (x, y) ∈ S_far := ⟨hxU, hy_ge⟩
          have hF1 : F_far x y =
              2 * ‖h x‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y) := by
            simp [F_far, Set.indicator_of_mem hm1]
          have hF2 : 2 * ‖h (x + y)‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y) ≤
              F_far (x + y) (-y) := by
            by_cases hxyU : x + y ∈ U
            · have hd_cmp : truncBdist U (x + y) ≤ truncBdist U x := by
                have hle : d (x + y) ≤ d x := hd_mem
                simpa [d, Set.indicator_of_mem hxyU, Set.indicator_of_mem hxU] using hle
              have hm2 : (x + y, -y) ∈ S_far := by
                refine ⟨hxyU, ?_⟩
                simp only [norm_neg]
                linarith
              have hk_neg : logGagliardoKernel n s b (-y) = logGagliardoKernel n s b y := by
                unfold logGagliardoKernel; simp [norm_neg]
              simp [F_far, Set.indicator_of_mem hm2, hk_neg]
            · have hh0 : h (x + y) = 0 := Set.indicator_of_notMem hxyU _
              simp [hh0]
          calc Φ x y
              ≤ (2 * ‖h (x + y)‖ₑ ^ 2 + 2 * ‖h x‖ₑ ^ 2) *
                  ENNReal.ofReal (logGagliardoKernel n s b y) :=
                mul_le_mul_of_nonneg_right (enorm_sub_sq_le _ _) zero_le
            _ = 2 * ‖h x‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y) +
                  2 * ‖h (x + y)‖ₑ ^ 2 * ENNReal.ofReal (logGagliardoKernel n s b y) := by
                rw [add_mul, add_comm]
            _ ≤ F_far x y + F_far (x + y) (-y) := by
                rw [← hF1]
                exact add_le_add le_rfl hF2
            _ ≤ N_pt x y + F_far x y + F_far (x + y) (-y) := by
                rw [add_assoc]
                exact le_add_self
      · have hxy_notU : x + y ∉ U := by
          intro hxyU
          have hle : d (x + y) ≤ d x := hd_mem
          rw [show d x = 0 from Set.indicator_of_notMem hxU _,
            show d (x + y) = truncBdist U (x + y) from Set.indicator_of_mem hxyU _] at hle
          linarith [truncBdist_pos_of_isOpen hU hc_ne hxyU]
        have hhx : h x = 0 := Set.indicator_of_notMem hxU _
        have hhxy : h (x + y) = 0 := Set.indicator_of_notMem hxy_notU _
        simp [Φ, hhx, hhxy]
    · simp [G, Set.indicator_of_notMem hd_mem]
  have hG_int_le : (∫⁻ x : Cn n, ∫⁻ y : Cn n, G x y) ≤
      (∫⁻ x : Cn n, ∫⁻ y : Cn n, N_pt x y) + 2 * ∫⁻ x : Cn n, ∫⁻ y : Cn n, F_far x y :=
    lintegral_le_add_two_mul_of_split hN_pt_meas hF_far_meas hG_split
  have hfar_int_le : (∫⁻ x : Cn n, ∫⁻ y : Cn n, F_far x y) ≤
      ENNReal.ofReal (2 * C_far * K₄) * W_int :=
    harmonic_far_lintegral_le hn hs hb hC_far_pos hfar_le hU hUb f hf_ae_h
  have hnear_int_le : (∫⁻ x : Cn n, ∫⁻ y : Cn n, N_pt x y) ≤ ENNReal.ofReal C_N * W_int :=
    harmonic_near_lintegral_le hn hs hb hC_near_pos hC_grad_pos hnear_le hgrad_le hU hUb f hf_harm
  have hsem_le : logGagliardoSeminormSqFn s b f ≤
      (ENNReal.ofReal (2 * C_N) + ENNReal.ofReal (8 * C_far * K₄)) * W_int := by
    have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    have h4_eq : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := by simp
    calc logGagliardoSeminormSqFn s b f
        ≤ 2 * ((∫⁻ x : Cn n, ∫⁻ y : Cn n, N_pt x y) +
            2 * ∫⁻ x : Cn n, ∫⁻ y : Cn n, F_far x y) :=
          hsem_le_G.trans (mul_le_mul_of_nonneg_left hG_int_le zero_le)
      _ = 2 * (∫⁻ x : Cn n, ∫⁻ y : Cn n, N_pt x y) +
            4 * ∫⁻ x : Cn n, ∫⁻ y : Cn n, F_far x y := by ring
      _ ≤ 2 * (ENNReal.ofReal C_N * W_int) +
            4 * (ENNReal.ofReal (2 * C_far * K₄) * W_int) :=
          add_le_add (mul_le_mul_of_nonneg_left hnear_int_le zero_le)
            (mul_le_mul_of_nonneg_left hfar_int_le zero_le)
      _ = (ENNReal.ofReal (2 * C_N) + ENNReal.ofReal (8 * C_far * K₄)) * W_int := by
          rw [h2_eq, h4_eq, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul (by norm_num),
            show (4 : ℝ) * (2 * C_far * K₄) = 8 * C_far * K₄ by ring, add_mul]
  calc ENNReal.ofReal (‖f‖ ^ 2) + logGagliardoSeminormSqFn s b f
      ≤ ENNReal.ofReal m⁻¹ * W_int +
          (ENNReal.ofReal (2 * C_N) + ENNReal.ofReal (8 * C_far * K₄)) * W_int :=
        add_le_add hl2_le hsem_le
    _ = (ENNReal.ofReal m⁻¹ + ENNReal.ofReal (2 * C_N) + ENNReal.ofReal (8 * C_far * K₄)) *
          W_int := by rw [← add_mul, add_assoc]
    _ = ENNReal.ofReal C₀ * W_int := by
        dsimp [C₀]
        rw [ENNReal.ofReal_add (add_nonneg (inv_nonneg.mpr hm_pos.le) (by positivity))
            (by positivity),
          ENNReal.ofReal_add (inv_nonneg.mpr hm_pos.le) (by positivity)]

/-- [lem:harmonic] **Lemma 10.2** (Harmonic coefficients on arbitrary open sets). On `ℂⁿ = ℝ²ⁿ`
with `1 ≤ n`, let `0 < s < 1` and `0 ≤ b`. There exists `C > 0`, depending only on `n, s, b`
(chosen before `q, U, u`), such that for every bounded open set `U ⊂ ℂⁿ`, every degree `q : ℕ`
(including `q = 0`, scalar `L²` functions), and every `u : L2Form n q` supported in `U`
(`SupportedIn U u`, so `E₀u = u`) whose coefficients are distributionally harmonic on `U`
(`IsHarmonicOn U`),
`‖E₀u‖²_{H^{s,-b}(ℝ²ⁿ)} ≤ C ∫⁻_{x ∈ U} δ_*(x)^{-2s} ℓ(δ_*(x))^{-2b} |u(x)|² dx`,
where `δ_*(x) = truncBdist U x = min(bdist U x, 1/2)`.

Encoding notes:
* Stated in `ℝ≥0∞` using `lintegral`: since `0 < C` implies `ENNReal.ofReal C ≠ 0`, when the
 right-hand `lintegral` is `⊤` the product `ENNReal.ofReal C * ⊤` is `⊤` and the inequality holds
 automatically, whereas when the right-hand side is finite (`< ⊤`) it asserts both
 `sobolevNormSq s b u < ⊤` and the exact bound (capturing "provided the right side is finite"
 without an extra `IntegrableOn` hypothesis or Bochner `0`-junk).
* The dimension hypothesis `1 ≤ n` (matching §10's `d ≥ 1`) is mathematically essential: at `n = 0`,
 `U = Set.univ = {0}` is open and bounded with `frontier U = ∅`, so `truncBdist U 0 = 0` and
 `0 ^ (-2 * s) = 0` would make the RHS `0` while `sobolevNormSq s b 1 = 1`. For `1 ≤ n`, every
 `x ∈ U` satisfies `0 < truncBdist U x ≤ 1/2 < 1` and `ell (truncBdist U x) > 1`. -/
theorem lem_10_2 {n : ℕ} (hn : 1 ≤ n) (s b : ℝ) (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {q : ℕ} (U : Set (Cn n)),
        IsOpen U → Bornology.IsBounded U →
        ∀ u : L2Form n q, SupportedIn U u →
          (∀ I : MultiIdx n q, IsHarmonicOn U ((u.ofLp I : L2Fn n) : Cn n → ℂ)) →
          sobolevNormSq s b u ≤
            ENNReal.ofReal C *
              ∫⁻ x in U,
                ENNReal.ofReal (truncBdist U x ^ (-2 * s) * ell (truncBdist U x) ^ (-2 * b)) *
                  (∑ I : MultiIdx n q, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) := by
  obtain ⟨C₁, hC₁_pos, hC₁_le⟩ := lem_10_1_1 hn s b hs hb
  obtain ⟨C₀, hC₀_pos, hC₀_le⟩ := harmonic_l2Fn_bound hn s b hs hb
  refine ⟨C₁ * C₀, mul_pos hC₁_pos hC₀_pos, fun {q} U hU hUb u hu_supp hu_harm => ?_⟩
  have hsum_norm : ENNReal.ofReal (‖u‖ ^ 2) =
      ∑ I : MultiIdx n q, ENNReal.ofReal (‖u.ofLp I‖ ^ 2) := by
    rw [L2Form.norm_sq_eq_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  have hsum_bound : ENNReal.ofReal (‖u‖ ^ 2) + logGagliardoSeminormSq s b u ≤
      ENNReal.ofReal C₀ *
        ∫⁻ x in U,
          ENNReal.ofReal (truncBdist U x ^ (-2 * s) * ell (truncBdist U x) ^ (-2 * b)) *
            (∑ I : MultiIdx n q, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) := by
    rw [hsum_norm]
    unfold logGagliardoSeminormSq
    rw [← Finset.sum_add_distrib]
    calc (∑ I : MultiIdx n q,
            (ENNReal.ofReal (‖u.ofLp I‖ ^ 2) + logGagliardoSeminormSqFn s b (u.ofLp I)))
        ≤ ∑ I : MultiIdx n q,
            ENNReal.ofReal C₀ *
              ∫⁻ x in U, ENNReal.ofReal (bdistWeight s b (truncBdist U x)) *
                ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 :=
          Finset.sum_le_sum fun I _ => hC₀_le U hU hUb (u.ofLp I) (hu_supp I) (hu_harm I)
      _ = ENNReal.ofReal C₀ *
            ∑ I : MultiIdx n q,
              ∫⁻ x in U, ENNReal.ofReal (bdistWeight s b (truncBdist U x)) *
                ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal C₀ *
            ∫⁻ x in U,
              ∑ I : MultiIdx n q, ENNReal.ofReal (bdistWeight s b (truncBdist U x)) *
                ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 :=
          mul_le_mul_of_nonneg_left (sum_lintegral_le (volume.restrict U) _ _) zero_le
      _ = ENNReal.ofReal C₀ *
            ∫⁻ x in U,
              ENNReal.ofReal (truncBdist U x ^ (-2 * s) * ell (truncBdist U x) ^ (-2 * b)) *
                (∑ I : MultiIdx n q, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) := by
          congr 1
          refine lintegral_congr fun x => ?_
          rw [← Finset.mul_sum]
          rfl
  calc sobolevNormSq s b u
      ≤ ENNReal.ofReal C₁ * (ENNReal.ofReal (‖u‖ ^ 2) + logGagliardoSeminormSq s b u) :=
        hC₁_le u
    _ ≤ ENNReal.ofReal C₁ *
          (ENNReal.ofReal C₀ *
            ∫⁻ x in U,
              ENNReal.ofReal (truncBdist U x ^ (-2 * s) * ell (truncBdist U x) ^ (-2 * b)) *
                (∑ I : MultiIdx n q, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) :=
        mul_le_mul_of_nonneg_left hsum_bound zero_le
    _ = ENNReal.ofReal (C₁ * C₀) *
          ∫⁻ x in U,
            ENNReal.ofReal (truncBdist U x ^ (-2 * s) * ell (truncBdist U x) ^ (-2 * b)) *
              (∑ I : MultiIdx n q, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul hC₁_pos.le]

end CConvexGromov.Paper
