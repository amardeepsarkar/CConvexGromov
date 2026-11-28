import CConvexGromov.Standard.Restriction.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Restriction / zero extension: dyadic scales and elementary real lemmas

The scales `tk k = 2^{-k}`, geometric sums of `tk k ^ (-p)`, the choice of the elongation
parameter `J`, and the absorption step in `ℝ≥0∞`.
-/

namespace CConvexGromov.Standard.Restriction

open scoped ENNReal

/-- The dyadic scale `2^{-k}`. -/
noncomputable def tk (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ k

lemma tk_pos (k : ℕ) : 0 < tk k := by
  unfold tk
  positivity

lemma tk_zero : tk 0 = 1 := by
  unfold tk
  simp

lemma tk_succ (k : ℕ) : tk (k + 1) = tk k / 2 := by
  unfold tk
  rw [pow_succ]
  ring

lemma tk_le_one (k : ℕ) : tk k ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

lemma tk_anti {k k' : ℕ} (h : k ≤ k') : tk k' ≤ tk k :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) h

lemma tk_lt {k k' : ℕ} (h : k < k') : tk k' ≤ tk k / 2 := by
  rw [← tk_succ]
  exact tk_anti h

/-- Full geometric sum. -/
lemma geom_full {p : ℝ} (hp : 0 < p) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), tk k ^ (-p) ≤ (1 - (2 : ℝ) ^ (-p))⁻¹ * tk N ^ (-p) := by
  have hq : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc : 0 < 1 - (2 : ℝ) ^ (-p) := by linarith
  have hc1 : 1 ≤ (1 - (2 : ℝ) ^ (-p))⁻¹ := by
    have hq0 : 0 < (2 : ℝ) ^ (-p) := by positivity
    exact (one_le_inv₀ hc).mpr (by linarith)
  induction N with
  | zero =>
    simp only [zero_add, Finset.sum_range_one]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (tk_pos _).le _) hc1
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hrel : tk N ^ (-p) = (2 : ℝ) ^ (-p) * tk (N + 1) ^ (-p) := by
      have h2 : tk N = 2 * tk (N + 1) := by rw [tk_succ]; ring
      rw [h2, Real.mul_rpow (by norm_num) (tk_pos _).le]
    have hid : (1 - (2 : ℝ) ^ (-p))⁻¹ * ((2 : ℝ) ^ (-p) * tk (N + 1) ^ (-p)) + tk (N + 1) ^ (-p)
        = (1 - (2 : ℝ) ^ (-p))⁻¹ * tk (N + 1) ^ (-p) := by
      have h1 : tk (N + 1) ^ (-p) =
          (1 - (2 : ℝ) ^ (-p))⁻¹ * ((1 - (2 : ℝ) ^ (-p)) * tk (N + 1) ^ (-p)) := by
        rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
      calc (1 - (2 : ℝ) ^ (-p))⁻¹ * ((2 : ℝ) ^ (-p) * tk (N + 1) ^ (-p)) + tk (N + 1) ^ (-p)
          = (1 - (2 : ℝ) ^ (-p))⁻¹ * ((2 : ℝ) ^ (-p) * tk (N + 1) ^ (-p)) +
            (1 - (2 : ℝ) ^ (-p))⁻¹ * ((1 - (2 : ℝ) ^ (-p)) * tk (N + 1) ^ (-p)) := by
            rw [← h1]
        _ = (1 - (2 : ℝ) ^ (-p))⁻¹ * tk (N + 1) ^ (-p) := by ring
    rw [hrel] at ih
    linarith

/-- Geometric sum over the scales above a threshold. -/
lemma geom_ind {p : ℝ} (hp : 0 < p) {u : ℝ} (hu : 0 < u) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (if u ≤ tk k then tk k ^ (-p) else 0)
      ≤ (1 - (2 : ℝ) ^ (-p))⁻¹ * u ^ (-p) := by
  have hq : (2 : ℝ) ^ (-p) < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hc : 0 < 1 - (2 : ℝ) ^ (-p) := by linarith
  have hc1 : 1 ≤ (1 - (2 : ℝ) ^ (-p))⁻¹ := by
    have hq0 : 0 < (2 : ℝ) ^ (-p) := by positivity
    exact (one_le_inv₀ hc).mpr (by linarith)
  have h0 : 0 ≤ u ^ (-p) := Real.rpow_nonneg hu.le _
  induction N with
  | zero =>
    simp only [zero_add, Finset.sum_range_one]
    by_cases h : u ≤ tk 0
    · rw [if_pos h]
      exact (Real.rpow_le_rpow_of_nonpos hu h (by linarith)).trans
        (le_mul_of_one_le_left h0 hc1)
    · rw [if_neg h]
      exact mul_nonneg (inv_nonneg.mpr hc.le) h0
  | succ N ih =>
    by_cases h : u ≤ tk (N + 1)
    · have hall : ∀ k ∈ Finset.range (N + 1 + 1),
          (if u ≤ tk k then tk k ^ (-p) else 0) = tk k ^ (-p) := by
        intro k hk
        rw [if_pos (h.trans (tk_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))]
      rw [Finset.sum_congr rfl hall]
      exact (geom_full hp (N + 1)).trans
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hu h (by linarith))
          (inv_nonneg.mpr hc.le))
    · rw [Finset.sum_range_succ, if_neg h, add_zero]
      exact ih

/-- The sum over the scales `k ≤ N` with `tk k < τ ≤ Γ tk k`. -/
lemma sum_Y_le {p : ℝ} (hp : 0 < p) {Γ : ℝ} (hΓ : 0 < Γ) {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1), (if tk k < τ ∧ τ ≤ Γ * tk k then tk k ^ (-p) else 0)
      ≤ (if tk N < τ then (1 - (2 : ℝ) ^ (-p))⁻¹ * Γ ^ p * τ ^ (-p) else 0) := by
  by_cases hN : tk N < τ
  · rw [if_pos hN]
    have hrw : (1 - (2 : ℝ) ^ (-p))⁻¹ * Γ ^ p * τ ^ (-p) =
        (1 - (2 : ℝ) ^ (-p))⁻¹ * (τ / Γ) ^ (-p) := by
      rw [Real.div_rpow hτ.le hΓ.le, Real.rpow_neg hΓ.le, div_inv_eq_mul]
      ring
    rw [hrw]
    refine (Finset.sum_le_sum fun k _ => ?_).trans (geom_ind hp (div_pos hτ hΓ) N)
    by_cases h1 : tk k < τ ∧ τ ≤ Γ * tk k
    · rw [if_pos h1, if_pos ((div_le_iff₀ hΓ).mpr (by linarith [h1.2]))]
    · rw [if_neg h1]
      split_ifs
      · exact Real.rpow_nonneg (tk_pos k).le _
      · exact le_rfl
  · rw [if_neg hN]
    refine Finset.sum_nonpos fun k hk => ?_
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hN ((tk_anti (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).trans_lt h1)

/-- Every `τ ∈ (tk N / 2, 1]` lies in a dyadic layer of index `≤ N`. -/
lemma layer_cover (N : ℕ) {τ : ℝ} (h1 : tk N / 2 < τ) (h2 : τ ≤ 1) :
    ∃ k ∈ Finset.range (N + 1), tk k / 2 < τ ∧ τ ≤ tk k := by
  induction N with
  | zero =>
    exact ⟨0, by simp, h1, by rw [tk_zero]; exact h2⟩
  | succ N ih =>
    by_cases h : τ ≤ tk (N + 1)
    · exact ⟨N + 1, by simp, h1, h⟩
    · have h' : tk N / 2 < τ := by
        rw [← tk_succ]
        exact not_le.mp h
      obtain ⟨k, hk, hk2⟩ := ih h'
      exact ⟨k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), hk2⟩

/-- Choice of the elongation parameter. -/
lemma exists_J {s : ℝ} (hs : 0 < s ∧ s < 1 / 2) {L B : ℝ} (hL : 0 < L) (hB : 0 < B) :
    ∃ J : ℕ, 1 ≤ J ∧ B * (L * J + 2) ^ (2 * s) ≤ (J : ℝ) + 1 := by
  have hs0 : 0 < s := hs.1
  have hB' : 0 < B * (L + 2) ^ (2 * s) := by positivity
  obtain ⟨B', hB'def⟩ : ∃ B' : ℝ, B' = B * (L + 2) ^ (2 * s) := ⟨_, rfl⟩
  rw [← hB'def] at hB'
  obtain ⟨J, hJ⟩ := exists_nat_ge (max (B' ^ (1 / (1 - 2 * s))) 1)
  have hJ1 : (1 : ℝ) ≤ J := (le_max_right _ _).trans hJ
  refine ⟨J, by exact_mod_cast hJ1, ?_⟩
  have hJpos : (0 : ℝ) < (J : ℝ) + 1 := by linarith
  have hx : B' ^ (1 / (1 - 2 * s)) ≤ (J : ℝ) + 1 := by
    linarith [le_max_left (B' ^ (1 / (1 - 2 * s))) 1]
  have h1 : B' ≤ ((J : ℝ) + 1) ^ (1 - 2 * s) := by
    calc B' = (B' ^ (1 / (1 - 2 * s))) ^ (1 - 2 * s) := by
          rw [← Real.rpow_mul hB'.le, one_div, inv_mul_cancel₀ (by linarith), Real.rpow_one]
      _ ≤ ((J : ℝ) + 1) ^ (1 - 2 * s) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hB'.le _) hx (by linarith)
  have h2 : L * J + 2 ≤ (L + 2) * ((J : ℝ) + 1) := by nlinarith
  have hLJ : 0 ≤ L * J + 2 := by positivity
  calc B * (L * J + 2) ^ (2 * s) ≤ B * ((L + 2) * ((J : ℝ) + 1)) ^ (2 * s) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hLJ h2 (by linarith)) hB.le
    _ = B' * ((J : ℝ) + 1) ^ (2 * s) := by
        rw [Real.mul_rpow (by positivity) hJpos.le, hB'def]
        ring
    _ ≤ ((J : ℝ) + 1) ^ (1 - 2 * s) * ((J : ℝ) + 1) ^ (2 * s) :=
        mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hJpos.le _)
    _ = (J : ℝ) + 1 := by
        rw [← Real.rpow_add hJpos, sub_add_cancel, Real.rpow_one]

/-- Absorption in `ℝ≥0∞`. -/
lemma absorb {X B R : ℝ≥0∞} (hX : X ≠ ⊤)
    (h : X ≤ ENNReal.ofReal (1 / 2) * (X + B) + R) : X ≤ B + 2 * R := by
  have hh : ENNReal.ofReal (1 / 2) + ENNReal.ofReal (1 / 2) = 1 := by
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  obtain ⟨a, ha⟩ : ∃ a : ℝ≥0∞, a = ENNReal.ofReal (1 / 2) := ⟨_, rfl⟩
  rw [← ha] at h hh
  have hatop : a ≠ ⊤ := by rw [ha]; exact ENNReal.ofReal_ne_top
  have hXX : X = a * X + a * X := by rw [← add_mul, hh, one_mul]
  have h1 : a * X + a * X ≤ a * X + (a * B + R) := by
    calc a * X + a * X = X := hXX.symm
      _ ≤ a * (X + B) + R := h
      _ = a * X + (a * B + R) := by ring
  have h2 : a * X ≤ a * B + R :=
    ENNReal.le_of_add_le_add_left (ENNReal.mul_ne_top hatop hX) h1
  calc X = a * X + a * X := hXX
    _ ≤ (a * B + R) + (a * B + R) := add_le_add h2 h2
    _ = (a + a) * B + 2 * R := by ring
    _ = B + 2 * R := by rw [hh, one_mul]

end CConvexGromov.Standard.Restriction

