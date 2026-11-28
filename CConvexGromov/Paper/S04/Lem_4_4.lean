import CConvexGromov.Foundations.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 4, Lemma 4.4: Two-depth and scaling bounds for the inverse of a majorant polynomial

Paper, §4.1 (`[lem:inverse-polynomial]`): elementary inequalities for the inverse `σ = J⁻¹` on
`[0, ∞)` of a nonzero polynomial `J(R) = ∑_{j=1}^M a_j R^j` with nonnegative coefficients.
-/

namespace CConvexGromov.Paper

private lemma exists_pos_of_sum_pos {M : ℕ} (a : Fin M → ℝ) (hapos : 0 < ∑ j : Fin M, a j) :
    ∃ j₀ : Fin M, 0 < a j₀ := by
  by_contra! h
  have hle : ∑ j : Fin M, a j ≤ 0 := Finset.sum_nonpos (fun j _ => h j)
  linarith

private lemma poly_strictMonoOn {M : ℕ} (a : Fin M → ℝ)
    (ha : ∀ j : Fin M, 0 ≤ a j) (hapos : 0 < ∑ j : Fin M, a j)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∑ j : Fin M, a j * x ^ (j.1 + 1) < ∑ j : Fin M, a j * y ^ (j.1 + 1) := by
  obtain ⟨j₀, hj₀⟩ := exists_pos_of_sum_pos a hapos
  apply Finset.sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le (j.1 + 1)) (ha j)
  · exact ⟨j₀, Finset.mem_univ j₀,
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by omega)) hj₀⟩

private lemma le_of_poly_le {M : ℕ} (a : Fin M → ℝ)
    (ha : ∀ j : Fin M, 0 ≤ a j) (hapos : 0 < ∑ j : Fin M, a j)
    {x y : ℝ} (hy : 0 ≤ y)
    (hJ : ∑ j : Fin M, a j * x ^ (j.1 + 1) ≤ ∑ j : Fin M, a j * y ^ (j.1 + 1)) :
    x ≤ y := by
  by_contra! hlt
  have hJlt := poly_strictMonoOn a ha hapos hy hlt
  linarith

private lemma poly_zero {M : ℕ} (a : Fin M → ℝ) :
    (∑ j : Fin M, a j * (0 : ℝ) ^ (j.1 + 1)) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [zero_pow (by omega), mul_zero]

private lemma sigma_pos_of_pos {M : ℕ} (a : Fin M → ℝ) (σ : ℝ → ℝ)
    (hσ_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ σ r)
    (hJσ : ∀ r : ℝ, 0 ≤ r → (∑ j : Fin M, a j * (σ r) ^ (j.1 + 1)) = r)
    {u : ℝ} (hu : 0 < u) : 0 < σ u := by
  have hnonneg : 0 ≤ σ u := hσ_nonneg u hu.le
  rcases eq_or_lt_of_le hnonneg with hzero | hpos
  · exfalso
    have hJ := hJσ u hu.le
    rw [← hzero, poly_zero a] at hJ
    linarith
  · exact hpos

private lemma pow_le_pow_of_le_one_aux {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) : c ^ n ≤ c ^ m := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [pow_succ]
    calc c ^ k * c ≤ c ^ k * 1 := mul_le_mul_of_nonneg_left hc1 (pow_nonneg hc0 k)
      _ = c ^ k := mul_one _
      _ ≤ c ^ m := ih

private lemma le_pow_succ_of_one_le {b : ℝ} (hb : 1 ≤ b) (k : ℕ) :
    b ≤ b ^ (k + 1) := by
  have hb0 : 0 ≤ b := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc b ≤ b ^ (k + 1) := ih
      _ = b ^ (k + 1) * 1 := (mul_one _).symm
      _ ≤ b ^ (k + 1) * b := mul_le_mul_of_nonneg_left hb (pow_nonneg hb0 (k + 1))

/-- Two-depth ratio part of `[lem:inverse-polynomial]`: for `J(R) = ∑_{j=0}^{M-1} a_j R^{j+1}` with
`M ≥ 1`, `a_j ≥ 0`, `∑ a_j > 0`, and `σ : ℝ → ℝ` satisfying `σ(r) ≥ 0` and `J(σ(r)) = r` on
`[0, ∞)`, one has `σ(r) / σ(u) ≤ (r / u)^{1/M}` for all `0 < r ≤ u`. -/
theorem lem_4_4_div (M : ℕ) (hM : 1 ≤ M) (a : Fin M → ℝ)
    (ha : ∀ j : Fin M, 0 ≤ a j)
    (hapos : 0 < ∑ j : Fin M, a j)
    (σ : ℝ → ℝ)
    (hσ_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ σ r)
    (hJσ : ∀ r : ℝ, 0 ≤ r → (∑ j : Fin M, a j * (σ r) ^ (j.1 + 1)) = r) :
    ∀ r u : ℝ, 0 < r → r ≤ u → σ r / σ u ≤ (r / u) ^ (1 / (M : ℝ)) := by
  intro r u hr hru
  have hu : 0 < u := lt_of_lt_of_le hr hru
  have hσu_pos : 0 < σ u := sigma_pos_of_pos a σ hσ_nonneg hJσ hu
  have hσu_nonneg : 0 ≤ σ u := hσu_pos.le
  let c : ℝ := (r / u) ^ (1 / (M : ℝ))
  have hru_pos : 0 < r / u := div_pos hr hu
  have hru_nonneg : 0 ≤ r / u := hru_pos.le
  have hru_le1 : r / u ≤ 1 := (div_le_one hu).mpr hru
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := hM_pos.ne'
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hru_pos (1 / (M : ℝ))
  have hc_nonneg : 0 ≤ c := hc_pos.le
  have hc_le1 : c ≤ 1 := Real.rpow_le_one hru_nonneg hru_le1 (one_div_nonneg.mpr hM_pos.le)
  have hc_pow : c ^ M = r / u := by
    rw [← Real.rpow_natCast c M, ← Real.rpow_mul hru_nonneg]
    have hmul : (1 / (M : ℝ)) * (M : ℝ) = 1 := one_div_mul_cancel hM_ne
    rw [hmul, Real.rpow_one]
  have hscale : c ^ M * (∑ j : Fin M, a j * (σ u) ^ (j.1 + 1)) ≤
      ∑ j : Fin M, a j * (c * σ u) ^ (j.1 + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hjM : j.1 + 1 ≤ M := by omega
    have hcpow : c ^ M ≤ c ^ (j.1 + 1) := pow_le_pow_of_le_one_aux hc_nonneg hc_le1 hjM
    have hterm : c ^ M * (σ u) ^ (j.1 + 1) ≤ (c * σ u) ^ (j.1 + 1) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hcpow (pow_nonneg hσu_nonneg (j.1 + 1))
    calc c ^ M * (a j * (σ u) ^ (j.1 + 1))
        = a j * (c ^ M * (σ u) ^ (j.1 + 1)) := by ring
      _ ≤ a j * (c * σ u) ^ (j.1 + 1) := mul_le_mul_of_nonneg_left hterm (ha j)
  have hJr : ∑ j : Fin M, a j * (σ r) ^ (j.1 + 1) =
      c ^ M * (∑ j : Fin M, a j * (σ u) ^ (j.1 + 1)) := by
    rw [hJσ r hr.le, hJσ u hu.le, hc_pow, div_mul_cancel₀ r hu.ne']
  have hle : σ r ≤ c * σ u :=
    le_of_poly_le a ha hapos (mul_nonneg hc_nonneg hσu_nonneg) (hJr.trans_le hscale)
  exact (div_le_iff₀ hσu_pos).mpr hle

/-- Subhomogeneity part of `[lem:inverse-polynomial]`: for `J(R) = ∑_{j=0}^{M-1} a_j R^{j+1}` with
`M ≥ 1`, `a_j ≥ 0`, `∑ a_j > 0`, and `σ : ℝ → ℝ` satisfying `σ(r) ≥ 0` and `J(σ(r)) = r` on
`[0, ∞)`, one has `σ(b r) ≤ b σ(r)` for all `r ≥ 0` and `b ≥ 1`. -/
theorem lem_4_4_mul (M : ℕ) (hM : 1 ≤ M) (a : Fin M → ℝ)
    (ha : ∀ j : Fin M, 0 ≤ a j)
    (hapos : 0 < ∑ j : Fin M, a j)
    (σ : ℝ → ℝ)
    (hσ_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ σ r)
    (hJσ : ∀ r : ℝ, 0 ≤ r → (∑ j : Fin M, a j * (σ r) ^ (j.1 + 1)) = r) :
    ∀ r b : ℝ, 0 ≤ r → 1 ≤ b → σ (b * r) ≤ b * σ r := by
  let _ := hM
  intro r b hr hb
  have hb_nonneg : 0 ≤ b := by linarith
  have hbr_nonneg : 0 ≤ b * r := mul_nonneg hb_nonneg hr
  have hσr_nonneg : 0 ≤ σ r := hσ_nonneg r hr
  have hscale : b * (∑ j : Fin M, a j * (σ r) ^ (j.1 + 1)) ≤
      ∑ j : Fin M, a j * (b * σ r) ^ (j.1 + 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    have hbpow : b ≤ b ^ (j.1 + 1) := le_pow_succ_of_one_le hb j.1
    have hterm : b * (σ r) ^ (j.1 + 1) ≤ (b * σ r) ^ (j.1 + 1) := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right hbpow (pow_nonneg hσr_nonneg (j.1 + 1))
    calc b * (a j * (σ r) ^ (j.1 + 1))
        = a j * (b * (σ r) ^ (j.1 + 1)) := by ring
      _ ≤ a j * (b * σ r) ^ (j.1 + 1) := mul_le_mul_of_nonneg_left hterm (ha j)
  have hJbr : ∑ j : Fin M, a j * (σ (b * r)) ^ (j.1 + 1) =
      b * (∑ j : Fin M, a j * (σ r) ^ (j.1 + 1)) := by
    rw [hJσ (b * r) hbr_nonneg, hJσ r hr]
  exact le_of_poly_le a ha hapos (mul_nonneg hb_nonneg hσr_nonneg) (hJbr.trans_le hscale)

/-- [lem:inverse-polynomial] **Lemma 4.4** (Inverse of a majorant polynomial). Let
`J(R) = ∑_{j=0}^{M-1} a_j R^{j+1}`, where `M ≥ 1`, `a_j ≥ 0`, and `∑_j a_j > 0`, and let
`σ : ℝ → ℝ` be the inverse of `J` on `[0, ∞)` (`σ(r) ≥ 0` and `J(σ(r)) = r` for all `r ≥ 0`). Then:
1. `σ(r) / σ(u) ≤ (r / u)^{1/M}` for all `0 < r ≤ u`,
2. `σ(b r) ≤ b σ(r)` for all `r ≥ 0` and `b ≥ 1`. -/
theorem lem_4_4 (M : ℕ) (hM : 1 ≤ M) (a : Fin M → ℝ)
    (ha : ∀ j : Fin M, 0 ≤ a j)
    (hapos : 0 < ∑ j : Fin M, a j)
    (σ : ℝ → ℝ)
    (hσ_nonneg : ∀ r : ℝ, 0 ≤ r → 0 ≤ σ r)
    (hJσ : ∀ r : ℝ, 0 ≤ r → (∑ j : Fin M, a j * (σ r) ^ (j.1 + 1)) = r) :
    (∀ r u : ℝ, 0 < r → r ≤ u → σ r / σ u ≤ (r / u) ^ (1 / (M : ℝ))) ∧
    (∀ r b : ℝ, 0 ≤ r → 1 ≤ b → σ (b * r) ≤ b * σ r) :=
  ⟨lem_4_4_div M hM a ha hapos σ hσ_nonneg hJσ,
    lem_4_4_mul M hM a ha hapos σ hσ_nonneg hJσ⟩

end CConvexGromov.Paper
