import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Paper.S04.Lem_4_6

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 4, Lemma 4.7: Slow-expansion logarithmic intervals

Paper, §4.2 (`[lem:slow-interval]`): sub-exponential decay `(4.10)` of `τ(r) = R_Ω(p_r; V)` forces
intervals `[a, a + L]` at arbitrarily large logarithmic depths `a ≥ T` on which `τ(r_* e^{-t})`
drops by at most a prescribed factor `1 - η`.
-/

namespace CConvexGromov.Paper

open CConvexGromov Set

/-- [lem:slow-interval] **Lemma 4.7** (Slow-expansion intervals). Let `p ∈ frontier Ω`,
`V : Submodule ℂ (Cn n)`, and `r_* > 0` satisfy the slice-radius conclusions of Lemma 4.6 (`τ(r) =
planeRadius Ω (normalCollarPt Ω p r) V` is positive and nondecreasing on `(0, r_*]`, tends to `0`
as `r → 0⁺`, and satisfies `c_N r^{1/N} ≤ τ(r)` on `(0, r_N]` for every `N ≥ 1`). Then for every
`L > 0`, `0 < η < 1`, and `T > 0`, there exists `a ≥ T` (chosen after `L`, `η`, `T`) such that
`(1 - η) * τ(r_* e^{-a}) ≤ τ(r_* e^{-(a + L)})`. -/
theorem lem_4_7 {n : ℕ} (Ω : Set (Cn n)) (p : Cn n) (V : Submodule ℂ (Cn n)) (rstar : ℝ)
    (hrstar : 0 < rstar)
    (hpos : ∀ r : ℝ, 0 < r → r ≤ rstar → 0 < planeRadius Ω (normalCollarPt Ω p r) V)
    (hmono : MonotoneOn (fun r => planeRadius Ω (normalCollarPt Ω p r) V) (Set.Ioc 0 rstar))
    (htend : ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 < r → r < η →
      planeRadius Ω (normalCollarPt Ω p r) V < ε)
    (hflat : ∀ N : ℕ, 1 ≤ N → ∃ c_N r_N : ℝ, 0 < c_N ∧ 0 < r_N ∧ r_N ≤ rstar ∧
      ∀ r : ℝ, 0 < r → r ≤ r_N →
        c_N * r ^ (1 / (N : ℝ)) ≤ planeRadius Ω (normalCollarPt Ω p r) V) :
    ∀ L η T : ℝ, 0 < L → 0 < η → η < 1 → 0 < T →
      ∃ a : ℝ, T ≤ a ∧
        (1 - η) * planeRadius Ω (normalCollarPt Ω p (rstar * Real.exp (-a))) V ≤
          planeRadius Ω (normalCollarPt Ω p (rstar * Real.exp (-(a + L)))) V := by
  have _ := hmono
  have _ := htend
  intro L η T hL hη0 hη1 hT
  let τ : ℝ → ℝ := fun r => planeRadius Ω (normalCollarPt Ω p r) V
  by_contra h_not_exists
  have hcontra : ∀ a : ℝ, T ≤ a →
      τ (rstar * Real.exp (-(a + L))) < (1 - η) * τ (rstar * Real.exp (-a)) := by
    intro a ha
    by_contra hge
    exact h_not_exists ⟨a, ha, not_lt.mp hge⟩
  have h1η_pos : 0 < 1 - η := by linarith
  have h1η_lt1 : 1 - η < 1 := by linarith
  have hind : ∀ j : ℕ,
      τ (rstar * Real.exp (-(T + (j : ℝ) * L))) ≤ (1 - η) ^ j * τ (rstar * Real.exp (-T)) := by
    intro j
    induction j with
    | zero =>
      simp
    | succ j ih =>
      have ha : T ≤ T + (j : ℝ) * L :=
        le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg j) hL.le)
      have hstep : τ (rstar * Real.exp (-((T + (j : ℝ) * L) + L))) ≤
          (1 - η) * τ (rstar * Real.exp (-(T + (j : ℝ) * L))) :=
        (hcontra (T + (j : ℝ) * L) ha).le
      have heq : -(T + ((j + 1 : ℕ) : ℝ) * L) = -((T + (j : ℝ) * L) + L) := by
        push_cast
        ring
      rw [heq]
      calc τ (rstar * Real.exp (-((T + (j : ℝ) * L) + L)))
          ≤ (1 - η) * τ (rstar * Real.exp (-(T + (j : ℝ) * L))) := hstep
        _ ≤ (1 - η) * ((1 - η) ^ j * τ (rstar * Real.exp (-T))) :=
            mul_le_mul_of_nonneg_left ih h1η_pos.le
        _ = (1 - η) ^ (j + 1) * τ (rstar * Real.exp (-T)) := by ring
  have hexpT_le : Real.exp (-T) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (by linarith)
  have hrT_le : rstar * Real.exp (-T) ≤ rstar := by
    calc rstar * Real.exp (-T) ≤ rstar * 1 := mul_le_mul_of_nonneg_left hexpT_le hrstar.le
      _ = rstar := mul_one rstar
  have hτ₀_pos : 0 < τ (rstar * Real.exp (-T)) :=
    hpos (rstar * Real.exp (-T)) (mul_pos hrstar (Real.exp_pos (-T))) hrT_le
  let δ : ℝ := -Real.log (1 - η)
  have hδ_pos : 0 < δ := neg_pos.mpr (Real.log_neg h1η_pos h1η_lt1)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (L / δ)
  have hN_pos : 0 < (N : ℝ) := lt_trans (div_pos hL hδ_pos) hN_gt
  have hN1 : 1 ≤ N := Nat.succ_le_of_lt (Nat.cast_pos.mp hN_pos)
  have hL_lt : L < (N : ℝ) * δ := by
    have h1 := mul_lt_mul_of_pos_right hN_gt hδ_pos
    rwa [div_mul_cancel₀ L hδ_pos.ne'] at h1
  have hLN_lt : L / (N : ℝ) < δ := by
    have h1 := mul_lt_mul_of_pos_right hL_lt (inv_pos.mpr hN_pos)
    have h2 : ((N : ℝ) * δ) * (N : ℝ)⁻¹ = δ := by
      rw [mul_comm (N : ℝ) δ, mul_assoc, mul_inv_cancel₀ hN_pos.ne', mul_one]
    rw [← div_eq_mul_inv, h2] at h1
    exact h1
  have hgap_pos : 0 < δ - L / (N : ℝ) := sub_pos.mpr hLN_lt
  obtain ⟨c_N, r_N, hc_pos, hr_pos, _, hflat_N⟩ := hflat N hN1
  let B₁ : ℝ := (Real.log (rstar / r_N) - T) / L
  let K : ℝ :=
    Real.log (τ (rstar * Real.exp (-T))) - Real.log c_N - (Real.log rstar - T) * (1 / (N : ℝ))
  let B₂ : ℝ := K / (δ - L / (N : ℝ))
  obtain ⟨j, hj_gt⟩ := exists_nat_gt (max B₁ B₂)
  have hj1 : B₁ < (j : ℝ) := lt_of_le_of_lt (le_max_left B₁ B₂) hj_gt
  have hj2 : B₂ < (j : ℝ) := lt_of_le_of_lt (le_max_right B₁ B₂) hj_gt
  have hlog_le : Real.log (rstar / r_N) ≤ T + (j : ℝ) * L := by
    have h1 := mul_lt_mul_of_pos_right hj1 hL
    dsimp [B₁] at h1
    rw [div_mul_cancel₀ _ hL.ne'] at h1
    linarith
  have hdiv_le : rstar / r_N ≤ Real.exp (T + (j : ℝ) * L) := by
    rw [← Real.exp_log (div_pos hrstar hr_pos)]
    exact Real.exp_le_exp.mpr hlog_le
  have hrstar_le : rstar ≤ r_N * Real.exp (T + (j : ℝ) * L) := by
    have h1 := mul_le_mul_of_nonneg_right hdiv_le hr_pos.le
    rwa [div_mul_cancel₀ rstar hr_pos.ne', mul_comm _ r_N] at h1
  have hrj_le : rstar * Real.exp (-(T + (j : ℝ) * L)) ≤ r_N := by
    have h1 := mul_le_mul_of_nonneg_right hrstar_le (Real.exp_pos (-(T + (j : ℝ) * L))).le
    rwa [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h1
  have hrj_pos : 0 < rstar * Real.exp (-(T + (j : ℝ) * L)) :=
    mul_pos hrstar (Real.exp_pos _)
  have hbound :
      c_N * (rstar * Real.exp (-(T + (j : ℝ) * L))) ^ (1 / (N : ℝ)) ≤
        (1 - η) ^ j * τ (rstar * Real.exp (-T)) :=
    le_trans (hflat_N _ hrj_pos hrj_le) (hind j)
  have hrj_exp : rstar * Real.exp (-(T + (j : ℝ) * L)) =
      Real.exp (Real.log rstar - (T + (j : ℝ) * L)) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hrstar]
  have hlhs_exp : c_N * (rstar * Real.exp (-(T + (j : ℝ) * L))) ^ (1 / (N : ℝ)) =
      Real.exp (Real.log c_N + (Real.log rstar - (T + (j : ℝ) * L)) * (1 / (N : ℝ))) := by
    rw [Real.exp_add, Real.exp_log hc_pos, Real.exp_mul, ← hrj_exp]
  have h1η_exp : Real.exp (-δ) = 1 - η := by
    dsimp [δ]
    rw [neg_neg, Real.exp_log h1η_pos]
  have hrhs_exp : (1 - η) ^ j * τ (rstar * Real.exp (-T)) =
      Real.exp ((j : ℝ) * (-δ) + Real.log (τ (rstar * Real.exp (-T)))) := by
    rw [Real.exp_add, Real.exp_nat_mul, h1η_exp, Real.exp_log hτ₀_pos]
  rw [hlhs_exp, hrhs_exp] at hbound
  have hexp_ineq :
      Real.log c_N + (Real.log rstar - (T + (j : ℝ) * L)) * (1 / (N : ℝ)) ≤
        (j : ℝ) * (-δ) + Real.log (τ (rstar * Real.exp (-T))) :=
    Real.exp_le_exp.mp hbound
  have hsplit : (Real.log rstar - (T + (j : ℝ) * L)) * (1 / (N : ℝ)) =
      (Real.log rstar - T) * (1 / (N : ℝ)) - (j : ℝ) * (L / (N : ℝ)) := by
    rw [one_div, div_eq_mul_inv]
    ring
  have hexpand : (j : ℝ) * (δ - L / (N : ℝ)) =
      -((j : ℝ) * (-δ)) - (j : ℝ) * (L / (N : ℝ)) := by
    ring
  have hlin : (j : ℝ) * (δ - L / (N : ℝ)) ≤ K := by
    dsimp [K]
    linarith [hexp_ineq, hsplit, hexpand]
  have hK_lt : K < (j : ℝ) * (δ - L / (N : ℝ)) := by
    have h1 := mul_lt_mul_of_pos_right hj2 hgap_pos
    dsimp [B₂] at h1
    rwa [div_mul_cancel₀ K hgap_pos.ne'] at h1
  exact absurd hlin (not_le_of_gt hK_lt)

end CConvexGromov.Paper
