import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Paper.S05.Lem_5_3
import CConvexGromov.Paper.S05.Prop_5_6

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Proposition 5.7: Two-depth power contraction and one-depth slice-radius bound

Iterating the one-step contraction of Proposition 5.6 together with the small-depth monotonicity of
Lemma 5.3 yields an exponent `0 < α < 1 / 2` (paper (5.16), `α = log(1 - θ) / log θ` from
`√θ < 1 - θ`), a uniform depth threshold `r₀ > 0`, a constant `A ≥ 1` (`A = (1 - θ)⁻¹`), and a
constant `Cα > 0` (`Cα = (1 - θ)⁻¹ r₀^{-α} diam Ω` for `n ≥ 1`), all independent of the frame,
controlling `dirRadius Ω (p + s • e) v` across two depths `0 < s ≤ r ≤ r₀` and at a single depth
`0 < r ≤ r₀` for every `(r_chart, K)`-admissible frame.
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped NNReal

private lemma exp_nat_mul_log {b : ℝ} (hb : 0 < b) (k : ℕ) :
    Real.exp ((k : ℝ) * Real.log b) = b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    push_cast
    rw [add_mul, one_mul, Real.exp_add, ih, Real.exp_log hb, pow_succ]

private lemma prop_5_7_core {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hL : HasLipschitzBoundary Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart) :
    ∃ α r₀ A Cα : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < r₀ ∧ 1 ≤ A ∧ 0 < Cα ∧
      ∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        (∀ s r : ℝ, 0 < s → s ≤ r → r ≤ r₀ →
          dirRadius Ω (p + (s : ℂ) • e) v ≤
            A * (s / r) ^ α * dirRadius Ω (p + (r : ℂ) • e) v) ∧
        (∀ r : ℝ, 0 < r → r ≤ r₀ →
          dirRadius Ω (p + (r : ℂ) • e) v ≤ Cα * r ^ α) := by
  obtain ⟨θ, r₁, hθ0, hθ1, hsqrt, hr₁, hstep⟩ := prop_5_6 Ω hb hc hL hG r_chart K hr_chart
  obtain ⟨r₂, hr₂, hmono⟩ := lem_5_3_2 Ω hb hc hL hG r_chart K hr_chart
  let r₀ : ℝ := min (min r₁ r₂) (r_chart / 2)
  have hr₀_pos : 0 < r₀ := lt_min (lt_min hr₁ hr₂) (half_pos hr_chart)
  have hr₀_le_r₁ : r₀ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hr₀_le_r₂ : r₀ ≤ r₂ := (min_le_left _ _).trans (min_le_right _ _)
  have hr₀_lt_chart : r₀ < r_chart := (min_le_right _ _).trans_lt (half_lt_self hr_chart)
  have h1θ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  have h1θ_lt_one : 1 - θ < 1 := sub_lt_self 1 hθ0
  have hlogθ_neg : Real.log θ < 0 := Real.log_neg hθ0 hθ1
  have hlog1θ_neg : Real.log (1 - θ) < 0 := Real.log_neg h1θ_pos h1θ_lt_one
  have hneg_logθ_pos : 0 < -Real.log θ := neg_pos.mpr hlogθ_neg
  let α : ℝ := Real.log (1 - θ) / Real.log θ
  have hα_pos : 0 < α := div_pos_of_neg_of_neg hlog1θ_neg hlogθ_neg
  have hlogθ_mul_α : Real.log θ * α = Real.log (1 - θ) := by
    dsimp [α]
    field_simp [hlogθ_neg.ne]
  have hα_lt_half : α < 1 / 2 := by
    have hsq : Real.sqrt θ ^ 2 = θ := Real.sq_sqrt hθ0.le
    have hlog_sq : Real.log θ = 2 * Real.log (Real.sqrt θ) := by
      calc Real.log θ = Real.log (Real.sqrt θ ^ 2) := congrArg Real.log hsq.symm
        _ = 2 * Real.log (Real.sqrt θ) := by rw [Real.log_pow]; push_cast; ring
    have hlt_log : Real.log (Real.sqrt θ) < Real.log (1 - θ) :=
      Real.log_lt_log (Real.sqrt_pos.mpr hθ0) hsqrt
    have hprod : α * (-Real.log θ) < (1 / 2 : ℝ) * (-Real.log θ) := by
      have h1 : α * (-Real.log θ) = -Real.log (1 - θ) := by linarith [hlogθ_mul_α]
      rw [h1, hlog_sq]
      linarith
    exact lt_of_mul_lt_mul_right hprod hneg_logθ_pos.le
  let A : ℝ := (1 - θ)⁻¹
  have hA_pos : 0 < A := inv_pos.mpr h1θ_pos
  have hA_ge_one : 1 ≤ A := by
    have hmul : (1 - θ) * 1 ≤ (1 - θ) * A := by
      dsimp [A]
      rw [mul_one, mul_inv_cancel₀ h1θ_pos.ne']
      exact h1θ_lt_one.le
    exact le_of_mul_le_mul_left hmul h1θ_pos
  let Cα : ℝ := A * r₀ ^ (-α) * (Metric.diam Ω + 1)
  have hCα_pos : 0 < Cα := by
    have hr₀_rpow : 0 < r₀ ^ (-α) := Real.rpow_pos_of_pos hr₀_pos (-α)
    have hdiam : 0 < Metric.diam Ω + 1 := by linarith [Metric.diam_nonneg (s := Ω)]
    exact mul_pos (mul_pos hA_pos hr₀_rpow) hdiam
  have hθ_pow_le_one : ∀ k : ℕ, θ ^ k ≤ 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k hk =>
      calc θ ^ (k + 1) = θ ^ k * θ := pow_succ θ k
        _ ≤ 1 * 1 := mul_le_mul hk hθ1.le hθ0.le zero_le_one
        _ = 1 := one_mul 1
  refine ⟨α, r₀, A, Cα, hα_pos, hα_lt_half, hr₀_pos, hA_ge_one, hCα_pos, ?_⟩
  intro p e ℓ v hframe
  have hiter : ∀ (j : ℕ) {r : ℝ}, 0 < r → r ≤ r₀ →
      dirRadius Ω (p + ((θ ^ j * r : ℝ) : ℂ) • e) v ≤
        (1 - θ) ^ j * dirRadius Ω (p + (r : ℂ) • e) v := by
    intro j
    induction j with
    | zero =>
      intro _ _ _
      simp
    | succ j ih =>
      intro r hr_pos hr_le
      have hrj_pos : 0 < θ ^ j * r := mul_pos (pow_pos hθ0 j) hr_pos
      have hrj_le_r₁ : θ ^ j * r ≤ r₁ :=
        (mul_le_of_le_one_left hr_pos.le (hθ_pow_le_one j)).trans (hr_le.trans hr₀_le_r₁)
      have hmul_eq : θ ^ (j + 1) * r = θ * (θ ^ j * r) := by rw [pow_succ]; ring
      calc dirRadius Ω (p + ((θ ^ (j + 1) * r : ℝ) : ℂ) • e) v
          = dirRadius Ω (p + ((θ * (θ ^ j * r) : ℝ) : ℂ) • e) v := by rw [hmul_eq]
        _ ≤ (1 - θ) * dirRadius Ω (p + ((θ ^ j * r : ℝ) : ℂ) • e) v :=
            hstep p e ℓ v hframe (θ ^ j * r) hrj_pos hrj_le_r₁
        _ ≤ (1 - θ) * ((1 - θ) ^ j * dirRadius Ω (p + (r : ℂ) • e) v) :=
            mul_le_mul_of_nonneg_left (ih hr_pos hr_le) h1θ_pos.le
        _ = (1 - θ) ^ (j + 1) * dirRadius Ω (p + (r : ℂ) • e) v := by rw [pow_succ]; ring
  have htwo : ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ r₀ →
      dirRadius Ω (p + (s : ℂ) • e) v ≤
        A * (s / r) ^ α * dirRadius Ω (p + (r : ℂ) • e) v := by
    intro s r hs_pos hsr hr_le
    have hr_pos : 0 < r := hs_pos.trans_le hsr
    let q : ℝ := s / r
    have hq_pos : 0 < q := div_pos hs_pos hr_pos
    have hq_le_one : q ≤ 1 := by
      calc s / r ≤ r / r := div_le_div_of_nonneg_right hsr hr_pos.le
        _ = 1 := div_self hr_pos.ne'
    have hlog_q_nonpos : Real.log q ≤ 0 := Real.log_nonpos hq_pos.le hq_le_one
    let x : ℝ := Real.log q / Real.log θ
    have hx_nonneg : 0 ≤ x := by
      have hx_eq : x = (-Real.log q) / (-Real.log θ) := (neg_div_neg_eq _ _).symm
      rw [hx_eq]
      exact div_nonneg (by linarith) hneg_logθ_pos.le
    have hx_mul : x * (-Real.log θ) = -Real.log q := by
      dsimp [x]
      field_simp [hlogθ_neg.ne]
    let j : ℕ := ⌊x⌋₊
    have hj_le : (j : ℝ) ≤ x := Nat.floor_le hx_nonneg
    have hx_lt : x < (j : ℝ) + 1 := Nat.lt_floor_add_one x
    have hq_le_pow : q ≤ θ ^ j := by
      have hmul : (j : ℝ) * (-Real.log θ) ≤ x * (-Real.log θ) :=
        mul_le_mul_of_nonneg_right hj_le hneg_logθ_pos.le
      have hlog_le : Real.log q ≤ (j : ℝ) * Real.log θ := by linarith [hmul, hx_mul]
      calc q = Real.exp (Real.log q) := (Real.exp_log hq_pos).symm
        _ ≤ Real.exp ((j : ℝ) * Real.log θ) := Real.exp_le_exp.mpr hlog_le
        _ = θ ^ j := exp_nat_mul_log hθ0 j
    have hs_le_rj : s ≤ θ ^ j * r := by
      calc s = q * r := (div_mul_cancel₀ s hr_pos.ne').symm
        _ ≤ θ ^ j * r := mul_le_mul_of_nonneg_right hq_le_pow hr_pos.le
    have hpow_lt_q : θ ^ (j + 1) < q := by
      have hmul : x * (-Real.log θ) < ((j : ℝ) + 1) * (-Real.log θ) :=
        mul_lt_mul_of_pos_right hx_lt hneg_logθ_pos
      have hlog_lt : (((j + 1 : ℕ) : ℝ)) * Real.log θ < Real.log q := by
        push_cast
        linarith [hmul, hx_mul]
      calc θ ^ (j + 1) = Real.exp (((j + 1 : ℕ) : ℝ) * Real.log θ) :=
            (exp_nat_mul_log hθ0 (j + 1)).symm
        _ < Real.exp (Real.log q) := Real.exp_lt_exp.mpr hlog_lt
        _ = q := Real.exp_log hq_pos
    have hs_Ioc : s ∈ Set.Ioc 0 r₂ := ⟨hs_pos, hsr.trans (hr_le.trans hr₀_le_r₂)⟩
    have hrj_pos : 0 < θ ^ j * r := mul_pos (pow_pos hθ0 j) hr_pos
    have hrj_le_r : θ ^ j * r ≤ r := mul_le_of_le_one_left hr_pos.le (hθ_pow_le_one j)
    have hrj_Ioc : θ ^ j * r ∈ Set.Ioc 0 r₂ :=
      ⟨hrj_pos, hrj_le_r.trans (hr_le.trans hr₀_le_r₂)⟩
    have h1θ_j1_eq : (1 - θ) ^ (j + 1) = (θ ^ (j + 1)) ^ α := by
      rw [Real.rpow_def_of_pos (pow_pos hθ0 (j + 1)), Real.log_pow]
      have hlin : ((j + 1 : ℕ) : ℝ) * Real.log θ * α =
          ((j + 1 : ℕ) : ℝ) * Real.log (1 - θ) := by
        rw [mul_assoc, hlogθ_mul_α]
      rw [hlin, exp_nat_mul_log h1θ_pos (j + 1)]
    have h1θ_j1_le : (1 - θ) ^ (j + 1) ≤ q ^ α := by
      rw [h1θ_j1_eq]
      exact Real.rpow_le_rpow (pow_pos hθ0 (j + 1)).le hpow_lt_q.le hα_pos.le
    have hpow_le : (1 - θ) ^ j ≤ A * q ^ α := by
      calc (1 - θ) ^ j
          = A * ((1 - θ) * (1 - θ) ^ j) := by
            dsimp [A]
            rw [← mul_assoc, inv_mul_cancel₀ h1θ_pos.ne', one_mul]
        _ = A * (1 - θ) ^ (j + 1) := by rw [pow_succ]; ring
        _ ≤ A * q ^ α := mul_le_mul_of_nonneg_left h1θ_j1_le hA_pos.le
    calc dirRadius Ω (p + (s : ℂ) • e) v
        ≤ dirRadius Ω (p + ((θ ^ j * r : ℝ) : ℂ) • e) v :=
          hmono p e ℓ v hframe hs_Ioc hrj_Ioc hs_le_rj
      _ ≤ (1 - θ) ^ j * dirRadius Ω (p + (r : ℂ) • e) v :=
          hiter j hr_pos hr_le
      _ ≤ (A * q ^ α) * dirRadius Ω (p + (r : ℂ) • e) v :=
          mul_le_mul_of_nonneg_right hpow_le (dirRadius_nonneg Ω (p + (r : ℂ) • e) v)
  refine ⟨htwo, ?_⟩
  intro r hr_pos hr_le
  have hr₀_abs : |r₀| < r_chart := by
    rw [abs_of_pos hr₀_pos]
    exact hr₀_lt_chart
  have hz₀_mem : p + (r₀ : ℂ) • e ∈ Ω := (hframe.line_mem_iff hr₀_abs).mpr hr₀_pos
  have hv_ne : v ≠ 0 := by
    intro hv0
    have := hframe.norm_v
    simp [hv0] at this
  have hrad_r₀ : dirRadius Ω (p + (r₀ : ℂ) • e) v ≤ Metric.diam Ω + 1 :=
    (dirRadius_le_diam_of_bounded hb hz₀_mem hv_ne).trans (by linarith)
  have hdiv_rpow : (r / r₀) ^ α = r ^ α * r₀ ^ (-α) := by
    rw [Real.rpow_def_of_pos (div_pos hr_pos hr₀_pos),
      Real.rpow_def_of_pos hr_pos, Real.rpow_def_of_pos hr₀_pos,
      Real.log_div hr_pos.ne' hr₀_pos.ne']
    have hlin : (Real.log r - Real.log r₀) * α = Real.log r * α + Real.log r₀ * (-α) := by
      ring
    rw [hlin, Real.exp_add]
  calc dirRadius Ω (p + (r : ℂ) • e) v
      ≤ A * (r / r₀) ^ α * dirRadius Ω (p + (r₀ : ℂ) • e) v :=
        htwo r r₀ hr_pos hr_le le_rfl
    _ ≤ A * (r / r₀) ^ α * (Metric.diam Ω + 1) :=
        mul_le_mul_of_nonneg_left hrad_r₀
          (mul_nonneg hA_pos.le (Real.rpow_pos_of_pos (div_pos hr_pos hr₀_pos) α).le)
    _ = Cα * r ^ α := by
        dsimp [Cα]
        rw [hdiv_rpow]
        ring

/-- First part of Proposition 5.7 (two-depth power contraction along admissible frames): there exist
`0 < α < 1 / 2`, `r₀ > 0`, and `A ≥ 1`, depending only on `Ω` and `(r_chart, K)` (chosen before
the frame `(p, e, ℓ, v)` and depths `s, r`), such that
`dirRadius Ω (p + s • e) v ≤ A * (s / r) ^ α * dirRadius Ω (p + r • e) v` for every admissible
frame with chart parameters `(r_chart, K)` and all `0 < s ≤ r ≤ r₀`. -/
theorem prop_5_7_1 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hL : HasLipschitzBoundary Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart) :
    ∃ α r₀ A : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < r₀ ∧ 1 ≤ A ∧
      ∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        ∀ s r : ℝ, 0 < s → s ≤ r → r ≤ r₀ →
          dirRadius Ω (p + (s : ℂ) • e) v ≤
            A * (s / r) ^ α * dirRadius Ω (p + (r : ℂ) • e) v := by
  obtain ⟨α, r₀, A, _, hα0, hα1, hr₀, hA, _, hboth⟩ :=
    prop_5_7_core Ω hb hc hL hG r_chart K hr_chart
  exact ⟨α, r₀, A, hα0, hα1, hr₀, hA, fun p e ℓ v hf => (hboth p e ℓ v hf).1⟩

/-- Second part of Proposition 5.7 (one-depth power bound along admissible frames): there exist
`0 < α < 1 / 2`, `r₀ > 0`, and `Cα > 0`, depending only on `Ω` and `(r_chart, K)` (chosen before
`(p, e, ℓ, v)` and `r`), such that `dirRadius Ω (p + r • e) v ≤ Cα * r ^ α` for every admissible
frame with chart parameters `(r_chart, K)` and every `0 < r ≤ r₀`. -/
theorem prop_5_7_2 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hL : HasLipschitzBoundary Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart) :
    ∃ α r₀ Cα : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < r₀ ∧ 0 < Cα ∧
      ∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        ∀ r : ℝ, 0 < r → r ≤ r₀ →
          dirRadius Ω (p + (r : ℂ) • e) v ≤ Cα * r ^ α := by
  obtain ⟨α, r₀, _, Cα, hα0, hα1, hr₀, _, hCα, hboth⟩ :=
    prop_5_7_core Ω hb hc hL hG r_chart K hr_chart
  exact ⟨α, r₀, Cα, hα0, hα1, hr₀, hCα, fun p e ℓ v hf => (hboth p e ℓ v hf).2⟩

/-- `[prop:power-contraction]` **Proposition 5.7** (Two-depth power contraction). Let `Ω ⋐ ℂⁿ` be a
bounded `ℂ`-convex domain with Lipschitz boundary (`HasLipschitzBoundary Ω`) such that `(Ω, k_Ω)` is
Gromov hyperbolic (`IsGromovHyperbolicFor (kobayashiDist Ω) Ω`), and fix chart parameters
`r_chart > 0` and `K : ℝ≥0`. There exist constants `0 < α < 1 / 2`, `r₀ > 0`, `A ≥ 1`, and `Cα > 0`,
all depending only on `Ω` and `(r_chart, K)` (chosen before the frame `(p, e, ℓ, v)` and depths
`s, r`, abstracting `(1 - θ)⁻¹`, `log(1 - θ) / log θ`, and `(1 - θ)⁻¹ r₀^{-α} diam Ω` from
Proposition 5.6), such that for every admissible frame `(p, e, ℓ, v)` with chart parameters
`(r_chart, K)` (`IsAdmissibleFrame Ω r_chart K p e ℓ v`):
1. `dirRadius Ω (p + s • e) v ≤ A * (s / r) ^ α * dirRadius Ω (p + r • e) v` for `0 < s ≤ r ≤ r₀`;
2. `dirRadius Ω (p + r • e) v ≤ Cα * r ^ α` for `0 < r ≤ r₀`. -/
theorem prop_5_7 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hL : HasLipschitzBoundary Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart) :
    ∃ α r₀ A Cα : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < r₀ ∧ 1 ≤ A ∧ 0 < Cα ∧
      ∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        (∀ s r : ℝ, 0 < s → s ≤ r → r ≤ r₀ →
          dirRadius Ω (p + (s : ℂ) • e) v ≤
            A * (s / r) ^ α * dirRadius Ω (p + (r : ℂ) • e) v) ∧
        (∀ r : ℝ, 0 < r → r ≤ r₀ →
          dirRadius Ω (p + (r : ℂ) • e) v ≤ Cα * r ^ α) :=
  prop_5_7_core Ω hb hc hL hG r_chart K hr_chart

end CConvexGromov.Paper
