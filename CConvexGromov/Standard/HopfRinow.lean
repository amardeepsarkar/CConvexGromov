import CConvexGromov.Foundations.MetricGeometry
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The Hopf–Rinow–Cohn-Vossen theorem for proper spaces with approximate midpoints

This file proves the metric Hopf–Rinow–Cohn-Vossen midpoint criterion
(M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Grundlehren der
Mathematischen Wissenschaften 319, Springer, 1999, Proposition I.3.7; self-contained blueprint
Theorem `cite:hopf-rinow`) with zero custom axioms:

* `exists_midpoint_of_approx`: in a proper metric space with approximate midpoints, every pair of
 points admits an exact metric midpoint, obtained as a subsequential limit in a compact closed
 ball.
* `exists_geodesic_of_properSpace`: in a proper metric space with approximate midpoints, every pair
 of points `x, y` is joined by an isometric map `γ : [0, dist x y] → X`, constructed by
 iterated bisection on the dyadic grid and extended to `[0, dist x y]` via Cauchy limits.
* `hopfRinow`: subset-metric formulation matching `CConvexGromov.Cited.hopfRinow`, transferring
 `(S, d)` with `IsMetricOn d S`, `HasApproxMidpoints d S`, and `IsProperFor d S` to a
 `MetricSpace ↥S` and `ProperSpace ↥S` via `MetricSpace.ofDistTopology`.
-/

namespace CConvexGromov.Standard

open CConvexGromov Set Filter Metric
open scoped Topology

section ProperMetricSpace

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- Step 1 of `cite:hopf-rinow`: in a proper metric space with approximate midpoints, every pair of
points `u, v` admits an exact midpoint `m` satisfying `dist u m = dist u v / 2` and
`dist m v = dist u v / 2`. -/
theorem exists_midpoint_of_approx
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (u v : X) :
    ∃ m : X, dist u m = dist u v / 2 ∧ dist m v = dist u v / 2 := by
  have hex : ∀ k : ℕ, ∃ m : X,
      dist u m ≤ dist u v / 2 + 1 / ((k : ℝ) + 1) ∧
      dist m v ≤ dist u v / 2 + 1 / ((k : ℝ) + 1) :=
    fun k => hmid u v (1 / ((k : ℝ) + 1)) (by positivity)
  choose seq hseq₁ hseq₂ using hex
  have hmem : ∀ k : ℕ, seq k ∈ closedBall u (dist u v / 2 + 1) := by
    intro k
    rw [mem_closedBall, dist_comm]
    have hk : 1 / ((k : ℝ) + 1) ≤ 1 :=
      div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity)
    linarith [hseq₁ k]
  obtain ⟨m, -, φ, hφ, hlim⟩ := (isCompact_closedBall u (dist u v / 2 + 1)).tendsto_subseq hmem
  have hzero : Tendsto (fun k : ℕ => 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ.tendsto_atTop
  have hrhs : Tendsto (fun k : ℕ => dist u v / 2 + 1 / ((φ k : ℝ) + 1))
      atTop (𝓝 (dist u v / 2 + 0)) :=
    tendsto_const_nhds.add hzero
  have hl₁ : Tendsto (fun k : ℕ => dist u (seq (φ k))) atTop (𝓝 (dist u m)) :=
    ((continuous_const.dist continuous_id).tendsto m).comp hlim
  have hl₂ : Tendsto (fun k : ℕ => dist (seq (φ k)) v) atTop (𝓝 (dist m v)) :=
    ((continuous_id.dist continuous_const).tendsto m).comp hlim
  have hle₁ : dist u m ≤ dist u v / 2 + 0 :=
    le_of_tendsto_of_tendsto hl₁ hrhs (Eventually.of_forall fun k => hseq₁ (φ k))
  have hle₂ : dist m v ≤ dist u v / 2 + 0 :=
    le_of_tendsto_of_tendsto hl₂ hrhs (Eventually.of_forall fun k => hseq₂ (φ k))
  have htri : dist u v ≤ dist u m + dist m v := dist_triangle u m v
  exact ⟨m, by linarith, by linarith⟩

private noncomputable def chooseMidpoint
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (u v : X) : X :=
  (exists_midpoint_of_approx hmid u v).choose

private lemma dist_left_chooseMidpoint
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (u v : X) :
    dist u (chooseMidpoint hmid u v) = dist u v / 2 :=
  (exists_midpoint_of_approx hmid u v).choose_spec.1

private lemma dist_chooseMidpoint_right
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (u v : X) :
    dist (chooseMidpoint hmid u v) v = dist u v / 2 :=
  (exists_midpoint_of_approx hmid u v).choose_spec.2

/-- Iterated midpoint map on the level-`j` dyadic grid `{0, 1, ..., 2 ^ j}`. -/
private noncomputable def dyadicGrid
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (x y : X) : ∀ j : ℕ, Fin (2 ^ j + 1) → X
  | 0, i => if i.1 = 0 then x else y
  | j + 1, i =>
    if h : i.1 % 2 = 0 then
      dyadicGrid hmid x y j ⟨i.1 / 2, by have := Nat.pow_succ 2 j; omega⟩
    else
      chooseMidpoint hmid
        (dyadicGrid hmid x y j ⟨i.1 / 2, by have := Nat.pow_succ 2 j; omega⟩)
        (dyadicGrid hmid x y j ⟨i.1 / 2 + 1, by have := Nat.pow_succ 2 j; omega⟩)

private lemma dyadicGrid_succ_two_mul
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (x y : X) (j k : ℕ) (hk : k ≤ 2 ^ j) :
    dyadicGrid hmid x y (j + 1) ⟨2 * k, by have := Nat.pow_succ 2 j; omega⟩ =
      dyadicGrid hmid x y j ⟨k, by omega⟩ := by
  have hev : (2 * k) % 2 = 0 := by omega
  simp only [dyadicGrid, hev, ↓reduceDIte]
  congr 1
  exact Fin.ext (by dsimp; omega)

private lemma dyadicGrid_succ_two_mul_add_one
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (x y : X) (j q : ℕ) (hq : q < 2 ^ j) :
    dyadicGrid hmid x y (j + 1) ⟨2 * q + 1, by have := Nat.pow_succ 2 j; omega⟩ =
      chooseMidpoint hmid
        (dyadicGrid hmid x y j ⟨q, by omega⟩)
        (dyadicGrid hmid x y j ⟨q + 1, by omega⟩) := by
  have hodd : ¬ (2 * q + 1) % 2 = 0 := by omega
  simp only [dyadicGrid, hodd, ↓reduceDIte]
  refine congrArg₂ (chooseMidpoint hmid) ?_ ?_ <;> exact congrArg _ (Fin.ext (by dsimp; omega))

private lemma dyadicGrid_add_pow_mul
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (x y : X) (j : ℕ) :
    ∀ (d k : ℕ) (hk : k ≤ 2 ^ j),
      dyadicGrid hmid x y (j + d)
        ⟨k * 2 ^ d, Nat.lt_succ_of_le (by rw [Nat.pow_add 2 j d]; exact Nat.mul_le_mul_right _ hk)⟩ =
      dyadicGrid hmid x y j ⟨k, Nat.lt_succ_of_le hk⟩
  | 0, k, hk => by
    congr 2
    simp
  | d + 1, k, hk => by
    have hk' : k * 2 ^ d ≤ 2 ^ (j + d) := by
      rw [Nat.pow_add 2 j d]
      exact Nat.mul_le_mul_right _ hk
    have hstep := dyadicGrid_succ_two_mul hmid x y (j + d) (k * 2 ^ d) hk'
    have h2 : k * 2 ^ (d + 1) = 2 * (k * 2 ^ d) := by rw [Nat.pow_succ 2 d]; ring
    have heq : dyadicGrid hmid x y (j + (d + 1))
        ⟨k * 2 ^ (d + 1),
          Nat.lt_succ_of_le (by rw [Nat.pow_add 2 j (d + 1)]; exact Nat.mul_le_mul_right _ hk)⟩ =
        dyadicGrid hmid x y ((j + d) + 1)
          ⟨2 * (k * 2 ^ d), by have := Nat.pow_succ 2 (j + d); omega⟩ :=
      congrArg (dyadicGrid hmid x y ((j + d) + 1)) (Fin.ext h2)
    rw [heq, hstep, dyadicGrid_add_pow_mul hmid x y j d k hk]

private lemma dyadicGrid_zero
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (x y : X) :
    ∀ j : ℕ, dyadicGrid hmid x y j ⟨0, by positivity⟩ = x
  | 0 => rfl
  | j + 1 => by
    have h := dyadicGrid_succ_two_mul hmid x y j 0 (Nat.zero_le _)
    simpa using h.trans (dyadicGrid_zero hmid x y j)

private lemma dyadicGrid_last
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (x y : X) :
    ∀ j : ℕ, dyadicGrid hmid x y j ⟨2 ^ j, Nat.lt_succ_self _⟩ = y
  | 0 => rfl
  | j + 1 => by
    have h := dyadicGrid_succ_two_mul hmid x y j (2 ^ j) le_rfl
    have heq : (⟨2 ^ (j + 1), Nat.lt_succ_self _⟩ : Fin (2 ^ (j + 1) + 1)) =
        ⟨2 * 2 ^ j, by have := Nat.pow_succ 2 j; omega⟩ :=
      Fin.ext (by dsimp; rw [Nat.pow_succ 2 j]; ring)
    rw [heq, h, dyadicGrid_last hmid x y j]

private lemma dist_dyadicGrid_succ
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (x y : X) :
    ∀ (j q : ℕ) (hq : q < 2 ^ j),
      dist (dyadicGrid hmid x y j ⟨q, by omega⟩) (dyadicGrid hmid x y j ⟨q + 1, by omega⟩) =
        dist x y / (2 : ℝ) ^ j
  | 0, q, hq => by
    have hq0 : q = 0 := by omega
    subst hq0
    simp [dyadicGrid]
  | j + 1, q, hq => by
    have hpow : 2 ^ (j + 1) = 2 ^ j * 2 := Nat.pow_succ 2 j
    let r : ℕ := q / 2
    have hr : r < 2 ^ j := by omega
    have ih := dist_dyadicGrid_succ hmid x y j r hr
    by_cases hpar : q % 2 = 0
    · have hq_eq : q = 2 * r := by omega
      have hl : dyadicGrid hmid x y (j + 1) ⟨q, by omega⟩ =
          dyadicGrid hmid x y j ⟨r, by omega⟩ := by
        convert dyadicGrid_succ_two_mul hmid x y j r (Nat.le_of_lt hr) using 2
        exact Fin.ext hq_eq
      have hr_eq : dyadicGrid hmid x y (j + 1) ⟨q + 1, by omega⟩ =
          chooseMidpoint hmid (dyadicGrid hmid x y j ⟨r, by omega⟩)
            (dyadicGrid hmid x y j ⟨r + 1, by omega⟩) := by
        convert dyadicGrid_succ_two_mul_add_one hmid x y j r hr using 2
        exact Fin.ext (by dsimp; omega)
      rw [hl, hr_eq, dist_left_chooseMidpoint, ih, pow_succ]
      ring
    · have hq_eq : q = 2 * r + 1 := by omega
      have hl : dyadicGrid hmid x y (j + 1) ⟨q, by omega⟩ =
          chooseMidpoint hmid (dyadicGrid hmid x y j ⟨r, by omega⟩)
            (dyadicGrid hmid x y j ⟨r + 1, by omega⟩) := by
        convert dyadicGrid_succ_two_mul_add_one hmid x y j r hr using 2
        exact Fin.ext hq_eq
      have hr_eq : dyadicGrid hmid x y (j + 1) ⟨q + 1, by omega⟩ =
          dyadicGrid hmid x y j ⟨r + 1, by omega⟩ := by
        convert dyadicGrid_succ_two_mul hmid x y j (r + 1) hr using 2
        exact Fin.ext (by dsimp; omega)
      rw [hl, hr_eq, dist_chooseMidpoint_right, ih, pow_succ]
      ring

private lemma dist_dyadicGrid_add_le
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (x y : X) (j a : ℕ) :
    ∀ (k : ℕ) (hak : a + k ≤ 2 ^ j),
      dist (dyadicGrid hmid x y j ⟨a, by omega⟩) (dyadicGrid hmid x y j ⟨a + k, by omega⟩) ≤
        (k : ℝ) * (dist x y / (2 : ℝ) ^ j)
  | 0, _ => by simp
  | k + 1, hak => by
    have hak' : a + k < 2 ^ j := by omega
    have ih := dist_dyadicGrid_add_le hmid x y j a k (Nat.le_of_lt hak')
    have hstep := dist_dyadicGrid_succ hmid x y j (a + k) hak'
    have htri := dist_triangle
      (dyadicGrid hmid x y j ⟨a, by omega⟩)
      (dyadicGrid hmid x y j ⟨a + k, by omega⟩)
      (dyadicGrid hmid x y j ⟨a + k + 1, by omega⟩)
    have hfin : (⟨a + (k + 1), by omega⟩ : Fin (2 ^ j + 1)) = ⟨a + k + 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    rw [hfin]
    rw [hstep] at htri
    push_cast
    linarith

private lemma dist_dyadicGrid_le
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (x y : X) (j a b : ℕ) (hab : a ≤ b) (hb : b ≤ 2 ^ j) :
    dist (dyadicGrid hmid x y j ⟨a, by omega⟩) (dyadicGrid hmid x y j ⟨b, by omega⟩) ≤
      ((b : ℝ) - (a : ℝ)) * (dist x y / (2 : ℝ) ^ j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  simpa using dist_dyadicGrid_add_le hmid x y j a k hb

private lemma dist_dyadicGrid_eq
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (x y : X) (j a b : ℕ) (ha : a ≤ 2 ^ j) (hb : b ≤ 2 ^ j) :
    dist (dyadicGrid hmid x y j ⟨a, by omega⟩) (dyadicGrid hmid x y j ⟨b, by omega⟩) =
      |(a : ℝ) - (b : ℝ)| * (dist x y / (2 : ℝ) ^ j) := by
  have key : ∀ (u v : ℕ) (huv : u ≤ v) (hv : v ≤ 2 ^ j),
      dist (dyadicGrid hmid x y j ⟨u, by omega⟩) (dyadicGrid hmid x y j ⟨v, by omega⟩) =
        ((v : ℝ) - (u : ℝ)) * (dist x y / (2 : ℝ) ^ j) := by
    intro u v huv hv
    have h1 := dist_dyadicGrid_le hmid x y j 0 u (Nat.zero_le u) (huv.trans hv)
    have h2 := dist_dyadicGrid_le hmid x y j u v huv hv
    have h3 := dist_dyadicGrid_le hmid x y j v (2 ^ j) hv le_rfl
    have htri₁ := dist_triangle
      (dyadicGrid hmid x y j ⟨0, by positivity⟩)
      (dyadicGrid hmid x y j ⟨u, by omega⟩)
      (dyadicGrid hmid x y j ⟨2 ^ j, Nat.lt_succ_self _⟩)
    have htri₂ := dist_triangle
      (dyadicGrid hmid x y j ⟨u, by omega⟩)
      (dyadicGrid hmid x y j ⟨v, by omega⟩)
      (dyadicGrid hmid x y j ⟨2 ^ j, Nat.lt_succ_self _⟩)
    have hz : dyadicGrid hmid x y j ⟨0, by positivity⟩ = x := dyadicGrid_zero hmid x y j
    have hl : dyadicGrid hmid x y j ⟨2 ^ j, Nat.lt_succ_self _⟩ = y := dyadicGrid_last hmid x y j
    rw [hz] at h1 htri₁
    rw [hl] at h3 htri₁ htri₂
    push_cast at h1
    have hpow_ne : ((2 : ℝ) ^ j) ≠ 0 := by positivity
    have hsum : ((u : ℝ) - 0) * (dist x y / (2 : ℝ) ^ j) +
        ((v : ℝ) - (u : ℝ)) * (dist x y / (2 : ℝ) ^ j) +
        (((2 ^ j : ℕ) : ℝ) - (v : ℝ)) * (dist x y / (2 : ℝ) ^ j) = dist x y := by
      push_cast
      field_simp [hpow_ne]
      ring
    linarith
  rcases le_total a b with hab | hba
  · rw [key a b hab hb, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hab))]
  · rw [dist_comm, key b a hba ha, abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hba))]

private noncomputable def dyadicIdx (D : ℝ) (j : ℕ) (t : ℝ) : ℕ :=
  min (2 ^ j) ⌊t * (2 : ℝ) ^ j / D⌋₊

private lemma dyadicIdx_approx {D : ℝ} (hD : 0 < D) (j : ℕ) {t : ℝ} (ht : t ∈ Icc 0 D) :
    |(dyadicIdx D j t : ℝ) * (D / (2 : ℝ) ^ j) - t| ≤ D / (2 : ℝ) ^ j := by
  let u : ℝ := t * (2 : ℝ) ^ j / D
  have hu0 : 0 ≤ u := div_nonneg (mul_nonneg ht.1 (by positivity)) hD.le
  have hu_hi : u ≤ ((2 ^ j : ℕ) : ℝ) := by
    have h1 : t * (2 : ℝ) ^ j / D ≤ D * (2 : ℝ) ^ j / D :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ht.2 (by positivity)) hD.le
    rw [mul_div_cancel_left₀ _ hD.ne'] at h1
    simpa using h1
  have hfl_le : ⌊u⌋₊ ≤ 2 ^ j :=
    (Nat.floor_mono hu_hi).trans_eq (Nat.floor_natCast (2 ^ j))
  have hidx : dyadicIdx D j t = ⌊u⌋₊ := Nat.min_eq_right hfl_le
  let step : ℝ := D / (2 : ℝ) ^ j
  have hstep : 0 ≤ step := by positivity
  have hustep : u * step = t := by
    dsimp [u, step]
    field_simp [hD.ne']
  have hlo : (⌊u⌋₊ : ℝ) * step ≤ t :=
    (mul_le_mul_of_nonneg_right (Nat.floor_le hu0) hstep).trans_eq hustep
  have hhi : t ≤ (⌊u⌋₊ : ℝ) * step + step := by
    have := mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one u).le hstep
    rw [hustep, add_one_mul] at this
    exact this
  rw [hidx, abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Steps 2–3 of `cite:hopf-rinow`: in a proper metric space with approximate midpoints, every pair
of points `x, y` is joined by an isometric segment `γ : [0, dist x y] → X`. -/
theorem exists_geodesic_of_properSpace
    (hmid : ∀ x y : X, ∀ ε : ℝ, 0 < ε →
      ∃ m : X, dist x m ≤ dist x y / 2 + ε ∧ dist m y ≤ dist x y / 2 + ε)
    (x y : X) :
    ∃ γ : ℝ → X, γ 0 = x ∧ γ (dist x y) = y ∧
      ∀ s ∈ Icc 0 (dist x y), ∀ t ∈ Icc 0 (dist x y), dist (γ s) (γ t) = |s - t| := by
  let D : ℝ := dist x y
  rcases le_or_gt D 0 with hD_le | hD
  · have hD0 : D = 0 := le_antisymm hD_le dist_nonneg
    have hxy : x = y := dist_eq_zero.mp hD0
    refine ⟨fun _ => x, rfl, hxy, fun s hs t ht => ?_⟩
    have hs0 : s = 0 := le_antisymm (hs.2.trans_eq hD0) hs.1
    have ht0 : t = 0 := le_antisymm (ht.2.trans_eq hD0) ht.1
    subst hs0 ht0
    simp
  · let seq : ℕ → ℝ → X := fun j t =>
      dyadicGrid hmid x y j ⟨dyadicIdx D j t, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩
    have hhalf : Tendsto (fun j : ℕ => (1 / 2 : ℝ) ^ j) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have hrate : Tendsto (fun j : ℕ => 2 * D * (1 / 2 : ℝ) ^ j) atTop (𝓝 0) := by
      simpa using tendsto_const_nhds.mul hhalf
    have hcauchy : ∀ {t : ℝ}, t ∈ Icc 0 D → CauchySeq (fun j => seq j t) := by
      intro t ht
      refine cauchySeq_of_le_tendsto_0' (fun j => 2 * D * (1 / 2 : ℝ) ^ j) (fun j m hjm => ?_) hrate
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjm
      let a : ℕ := dyadicIdx D j t
      let b : ℕ := dyadicIdx D (j + d) t
      have ha : a ≤ 2 ^ j := Nat.min_le_left _ _
      have hb : b ≤ 2 ^ (j + d) := Nat.min_le_left _ _
      have had : a * 2 ^ d ≤ 2 ^ (j + d) := by
        rw [Nat.pow_add 2 j d]
        exact Nat.mul_le_mul_right _ ha
      have hcompat : seq j t =
          dyadicGrid hmid x y (j + d) ⟨a * 2 ^ d, Nat.lt_succ_of_le had⟩ :=
        (dyadicGrid_add_pow_mul hmid x y j d a ha).symm
      have hdist : dist (seq j t) (seq (j + d) t) =
          |((a * 2 ^ d : ℕ) : ℝ) - (b : ℝ)| * (D / (2 : ℝ) ^ (j + d)) := by
        rw [hcompat]
        exact dist_dyadicGrid_eq hmid x y (j + d) (a * 2 ^ d) b had hb
      have hc_nn : 0 ≤ D / (2 : ℝ) ^ (j + d) := by positivity
      have hscale : ((a * 2 ^ d : ℕ) : ℝ) * (D / (2 : ℝ) ^ (j + d)) =
          (a : ℝ) * (D / (2 : ℝ) ^ j) := by
        push_cast
        rw [pow_add]
        have h2j : ((2 : ℝ) ^ j) ≠ 0 := by positivity
        have h2d : ((2 : ℝ) ^ d) ≠ 0 := by positivity
        field_simp [h2j, h2d]
      have habs : |((a * 2 ^ d : ℕ) : ℝ) - (b : ℝ)| * (D / (2 : ℝ) ^ (j + d)) =
          |(a : ℝ) * (D / (2 : ℝ) ^ j) - (b : ℝ) * (D / (2 : ℝ) ^ (j + d))| := by
        rw [← hscale, ← sub_mul, abs_mul, abs_of_nonneg hc_nn]
      have hdist' : dist (seq j t) (seq (j + d) t) =
          |(a : ℝ) * (D / (2 : ℝ) ^ j) - (b : ℝ) * (D / (2 : ℝ) ^ (j + d))| :=
        hdist.trans habs
      have herr₁ : |(a : ℝ) * (D / (2 : ℝ) ^ j) - t| ≤ D / (2 : ℝ) ^ j :=
        dyadicIdx_approx hD j ht
      have herr₂ : |(b : ℝ) * (D / (2 : ℝ) ^ (j + d)) - t| ≤ D / (2 : ℝ) ^ (j + d) :=
        dyadicIdx_approx hD (j + d) ht
      have hstep_le : D / (2 : ℝ) ^ (j + d) ≤ D / (2 : ℝ) ^ j := by
        refine div_le_div_of_nonneg_left hD.le (by positivity) ?_
        exact pow_le_pow_right₀ (by norm_num) (Nat.le_add_right j d)
      have htri_abs : |(a : ℝ) * (D / (2 : ℝ) ^ j) - (b : ℝ) * (D / (2 : ℝ) ^ (j + d))| ≤
          |(a : ℝ) * (D / (2 : ℝ) ^ j) - t| + |(b : ℝ) * (D / (2 : ℝ) ^ (j + d)) - t| := by
        calc |(a : ℝ) * (D / (2 : ℝ) ^ j) - (b : ℝ) * (D / (2 : ℝ) ^ (j + d))|
            = |((a : ℝ) * (D / (2 : ℝ) ^ j) - t) - ((b : ℝ) * (D / (2 : ℝ) ^ (j + d)) - t)| := by
                ring_nf
          _ ≤ |(a : ℝ) * (D / (2 : ℝ) ^ j) - t| + |(b : ℝ) * (D / (2 : ℝ) ^ (j + d)) - t| :=
                abs_sub _ _
      have h2eq : D / (2 : ℝ) ^ j + D / (2 : ℝ) ^ j = 2 * D * (1 / 2 : ℝ) ^ j := by
        rw [one_div, inv_pow]
        ring
      linarith
    let γ : ℝ → X := fun t =>
      if ht : t ∈ Icc 0 D then (cauchySeq_tendsto_of_complete (hcauchy ht)).choose else x
    have hlim : ∀ {t : ℝ} (ht : t ∈ Icc 0 D), Tendsto (fun j => seq j t) atTop (𝓝 (γ t)) := by
      intro t ht
      simp only [γ, ht, ↓reduceDIte]
      exact (cauchySeq_tendsto_of_complete (hcauchy ht)).choose_spec
    refine ⟨γ, ?_, ?_, ?_⟩
    · have h0 : (0 : ℝ) ∈ Icc 0 D := ⟨le_rfl, hD.le⟩
      have hseq0 : (fun j => seq j 0) = fun _ => x := by
        ext j
        have hidx0 : dyadicIdx D j 0 = 0 := by simp [dyadicIdx]
        dsimp only [seq]
        convert dyadicGrid_zero hmid x y j using 2
        exact Fin.ext hidx0
      have hl0 := hlim h0
      rw [hseq0] at hl0
      exact tendsto_nhds_unique hl0 tendsto_const_nhds
    · have hD_mem : D ∈ Icc 0 D := ⟨hD.le, le_rfl⟩
      have hseqD : (fun j => seq j D) = fun _ => y := by
        ext j
        have hidxD : dyadicIdx D j D = 2 ^ j := by
          dsimp [dyadicIdx]
          rw [mul_div_cancel_left₀ _ hD.ne']
          have : (2 : ℝ) ^ j = ((2 ^ j : ℕ) : ℝ) := by norm_cast
          rw [this, Nat.floor_natCast, min_self]
        dsimp only [seq]
        convert dyadicGrid_last hmid x y j using 2
        exact Fin.ext hidxD
      have hlD := hlim hD_mem
      rw [hseqD] at hlD
      exact tendsto_nhds_unique hlD tendsto_const_nhds
    · intro s hs t ht
      have hlim_dist : Tendsto (fun j => dist (seq j s) (seq j t)) atTop (𝓝 (dist (γ s) (γ t))) :=
        (continuous_dist.tendsto (γ s, γ t)).comp ((hlim hs).prodMk_nhds (hlim ht))
      have hlim_abs : Tendsto (fun j => dist (seq j s) (seq j t)) atTop (𝓝 |s - t|) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) hrate
        rw [Real.dist_eq]
        let sj : ℝ := (dyadicIdx D j s : ℝ) * (D / (2 : ℝ) ^ j)
        let tj : ℝ := (dyadicIdx D j t : ℝ) * (D / (2 : ℝ) ^ j)
        have hdj : dist (seq j s) (seq j t) = |sj - tj| := by
          have h1 := dist_dyadicGrid_eq hmid x y j (dyadicIdx D j s) (dyadicIdx D j t)
            (Nat.min_le_left _ _) (Nat.min_le_left _ _)
          have hc_nn : 0 ≤ D / (2 : ℝ) ^ j := by positivity
          have h2 : |(dyadicIdx D j s : ℝ) - (dyadicIdx D j t : ℝ)| * (D / (2 : ℝ) ^ j) =
              |sj - tj| := by
            dsimp [sj, tj]
            rw [← sub_mul, abs_mul, abs_of_nonneg hc_nn]
          exact h1.trans h2
        rw [hdj]
        have hs_err : |sj - s| ≤ D / (2 : ℝ) ^ j := dyadicIdx_approx hD j hs
        have ht_err : |tj - t| ≤ D / (2 : ℝ) ^ j := dyadicIdx_approx hD j ht
        have hdiff : |(|sj - tj| - |s - t|)| ≤ |sj - s| + |tj - t| := by
          calc |(|sj - tj| - |s - t|)|
              ≤ |(sj - tj) - (s - t)| := abs_abs_sub_abs_le_abs_sub _ _
            _ = |(sj - s) - (tj - t)| := by ring_nf
            _ ≤ |sj - s| + |tj - t| := abs_sub _ _
        have h2eq : D / (2 : ℝ) ^ j + D / (2 : ℝ) ^ j = 2 * D * (1 / 2 : ℝ) ^ j := by
          rw [one_div, inv_pow]
          ring
        linarith
      exact tendsto_nhds_unique hlim_dist hlim_abs

end ProperMetricSpace

/-- `[cite:hopf-rinow]` Hopf–Rinow–Cohn-Vossen (Bridson–Haefliger 1999, Prop. I.3.7;
self-contained blueprint Theorem `cite:hopf-rinow`): a proper metric space `(S, d)` with
approximate midpoints is geodesic. -/
theorem hopfRinow {α : Type*} [TopologicalSpace α] (S : Set α) (d : α → α → ℝ)
    (hm : IsMetricOn d S) (hmid : HasApproxMidpoints d S) (hp : IsProperFor d S) :
    IsGeodesicFor d S := by
  let : MetricSpace ↥S := MetricSpace.ofDistTopology
    (fun u v : ↥S => d u.1 v.1)
    (fun u => hm.1 u.1 u.2)
    (fun u v => hm.2.1 u.1 u.2 v.1 v.2)
    (fun u v w => hm.2.2.2 u.1 u.2 v.1 v.2 w.1 w.2)
    (fun s => by
      constructor
      · intro hs x hx
        obtain ⟨U, hU_open, rfl⟩ := isOpen_induced_iff.mp hs
        have hU_nhds : U ∈ 𝓝[S] x.1 := mem_nhdsWithin_of_mem_nhds (hU_open.mem_nhds hx)
        obtain ⟨ε, hε, hsub⟩ := (hp.1 x.1 x.2).mem_iff.mp hU_nhds
        exact ⟨ε, hε, fun y hy => hsub ⟨y.2, hy⟩⟩
      · intro h
        rw [isOpen_iff_mem_nhds]
        intro x hx
        obtain ⟨ε, hε, hball⟩ := h x hx
        have hnhds : {y : α | y ∈ S ∧ d x.1 y < ε} ∈ 𝓝[S] x.1 :=
          (hp.1 x.1 x.2).mem_iff.mpr ⟨ε, hε, Subset.rfl⟩
        obtain ⟨U, hU_open, hxU, hUS⟩ := mem_nhdsWithin.mp hnhds
        exact mem_nhds_iff.mpr
          ⟨Subtype.val ⁻¹' U, fun y hy => hball y (hUS ⟨hy, y.2⟩).2,
            hU_open.preimage continuous_subtype_val, hxU⟩)
    (fun u v h0 => Subtype.ext (hm.2.2.1 u.1 u.2 v.1 v.2 h0))
  have : ProperSpace ↥S := ⟨fun x r => by
    refine Topology.IsEmbedding.subtypeVal.isCompact_iff.mpr ?_
    have heq : Subtype.val '' closedBall x r = {y : α | y ∈ S ∧ d x.1 y ≤ r} := by
      ext y
      simp only [mem_image, mem_closedBall]
      constructor
      · rintro ⟨u, hu, rfl⟩
        change d u.1 x.1 ≤ r at hu
        exact ⟨u.2, by rwa [hm.2.1 x.1 x.2 u.1 u.2]⟩
      · rintro ⟨hyS, hdy⟩
        refine ⟨⟨y, hyS⟩, ?_, rfl⟩
        change d y x.1 ≤ r
        rwa [hm.2.1 y hyS x.1 x.2]
    rw [heq]
    exact hp.2 x.1 x.2 r⟩
  have hmidS : ∀ u v : ↥S, ∀ ε : ℝ, 0 < ε →
      ∃ m : ↥S, dist u m ≤ dist u v / 2 + ε ∧ dist m v ≤ dist u v / 2 + ε := by
    intro u v ε hε
    obtain ⟨m, hmS, h1, h2⟩ := hmid u.1 u.2 v.1 v.2 ε hε
    exact ⟨⟨m, hmS⟩, h1, h2⟩
  refine ⟨hm, fun x hx y hy => ?_⟩
  obtain ⟨γ, hγ0, hγD, hγiso⟩ := exists_geodesic_of_properSpace hmidS ⟨x, hx⟩ ⟨y, hy⟩
  refine ⟨fun t => (γ t).1, congrArg Subtype.val hγ0, congrArg Subtype.val hγD,
    fun t _ => (γ t).2, fun s hs t ht => hγiso s hs t ht⟩

end CConvexGromov.Standard
