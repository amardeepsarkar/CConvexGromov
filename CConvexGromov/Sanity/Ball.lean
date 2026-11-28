import CConvexGromov.Foundations.CConvex
import Mathlib.Analysis.Convex.Contractible

/-!
# Sanity instances on the unit ball and unit disc

This file verifies that the basic geometric definitions in `Foundations/Basic.lean` and
`Foundations/CConvex.lean` evaluate to their textbook values on the unit ball
`Metric.ball (0 : Cn n) 1` in `ℂⁿ` and the unit disc `Metric.ball (0 : Cn 1) 1` in `ℂ¹`:

* `ball_isDomain`: tests `CConvexGromov.IsDomain` and `CConvexGromov.Cn` (`Foundations/Basic.lean`).
* `ball_isBounded`: tests `Bornology.IsBounded` on `CConvexGromov.Cn` (`Foundations/Basic.lean`,
 used in `CConvexGromov.IsMCConvex` in `Foundations/CConvex.lean`).
* `ball_isCConvex`: tests `CConvexGromov.IsCConvex`, `CConvexGromov.IsDomain`, and
 `CConvexGromov.lineSlice` (`Foundations/CConvex.lean`, `Foundations/Basic.lean`).
* `ball_bdist` (and `ball_bdist_zero`): tests `CConvexGromov.bdist` (`Foundations/Basic.lean`),
 showing `bdist (Metric.ball (0 : Cn n) 1) z = 1 - ‖z‖` for `1 ≤ n` and `z ∈ B(0, 1)`, and
 showing `1 ≤ n` is sharp (`bdist = 0` at `n = 0`).
* `disc_dirRadius` and `disc_maxDirRadius`: test `CConvexGromov.dirRadius` and
 `CConvexGromov.maxDirRadius` (`Foundations/Basic.lean`), showing both equal `1 - ‖z‖` on the
 unit disc `Metric.ball (0 : Cn 1) 1` for every `z ∈ B(0, 1)` and `v ≠ 0`.
-/

namespace CConvexGromov.Sanity

open CConvexGromov

/-! ### Domain, boundedness, and `ℂ`-convexity of the unit ball -/

/-- Sanity check for `CConvexGromov.IsDomain` and `CConvexGromov.Cn` (`Foundations/Basic.lean`):
the unit ball `Metric.ball (0 : Cn n) 1` in `ℂⁿ` is a domain (open and connected) for every
`n : ℕ`. -/
theorem ball_isDomain (n : ℕ) : IsDomain (Metric.ball (0 : Cn n) 1) :=
  ⟨Metric.isOpen_ball,
    (convex_ball (0 : Cn n) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one)⟩

/-- Sanity check for `Bornology.IsBounded` on `CConvexGromov.Cn` (`Foundations/Basic.lean`,
used in `CConvexGromov.IsMCConvex` in `Foundations/CConvex.lean`):
the unit ball `Metric.ball (0 : Cn n) 1` in `ℂⁿ` is bounded for every `n : ℕ`. -/
theorem ball_isBounded (n : ℕ) : Bornology.IsBounded (Metric.ball (0 : Cn n) 1) :=
  Metric.isBounded_ball

/-- Any complex affine line slice of a real-convex set in `ℂⁿ` is convex in `ℂ`. -/
private lemma lineSlice_convex {n : ℕ} {Ω : Set (Cn n)} (hΩ : Convex ℝ Ω) (a v : Cn n) :
    Convex ℝ (lineSlice Ω a v) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ t₁ t₂ ht₁ ht₂ ht
  show a + (t₁ • ζ₁ + t₂ • ζ₂) • v ∈ Ω
  have h_aff : a + (t₁ • ζ₁ + t₂ • ζ₂) • v = t₁ • (a + ζ₁ • v) + t₂ • (a + ζ₂ • v) := by
    calc a + (t₁ • ζ₁ + t₂ • ζ₂) • v
        = (t₁ + t₂) • a + (t₁ • (ζ₁ • v) + t₂ • (ζ₂ • v)) := by
          rw [ht, one_smul, add_smul, smul_assoc, smul_assoc]
      _ = t₁ • (a + ζ₁ • v) + t₂ • (a + ζ₂ • v) := by
          rw [add_smul, smul_add, smul_add]
          abel
  rw [h_aff]
  exact hΩ hζ₁ hζ₂ ht₁ ht₂ ht

/-- Sanity check for `CConvexGromov.IsCConvex`, `CConvexGromov.IsDomain`, and
`CConvexGromov.lineSlice` (`Foundations/CConvex.lean`, `Foundations/Basic.lean`):
the unit ball `Metric.ball (0 : Cn n) 1` in `ℂⁿ` is `ℂ`-convex for every `n : ℕ`. -/
theorem ball_isCConvex (n : ℕ) : IsCConvex (Metric.ball (0 : Cn n) 1) := by
  refine ⟨ball_isDomain n, fun a v _ => ?_⟩
  by_cases hne : (lineSlice (Metric.ball (0 : Cn n) 1) a v).Nonempty
  · right
    have hconv : Convex ℝ (lineSlice (Metric.ball (0 : Cn n) 1) a v) :=
      lineSlice_convex (convex_ball (0 : Cn n) 1) a v
    have : ContractibleSpace (lineSlice (Metric.ball (0 : Cn n) 1) a v) :=
      hconv.contractibleSpace hne
    exact ⟨hconv.isConnected hne, inferInstance⟩
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-! ### Boundary distance `bdist` on the unit ball -/

/-- For `1 ≤ n`, the frontier of the unit ball `Metric.ball (0 : Cn n) 1` in `ℂⁿ`
(`CConvexGromov.Cn`, `Foundations/Basic.lean`) is the unit sphere `Metric.sphere (0 : Cn n) 1`. -/
theorem ball_frontier {n : ℕ} (hn : 1 ≤ n) :
    frontier (Metric.ball (0 : Cn n) 1) = Metric.sphere (0 : Cn n) 1 := by
  have : Nontrivial (Cn n) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ), ?_⟩
    intro h
    have h0 : ‖(EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ) : Cn n)‖ = 0 := by simp [← h]
    simp at h0
  exact frontier_ball (0 : Cn n) one_ne_zero

/-- Sanity check for `CConvexGromov.bdist` (`Foundations/Basic.lean`):
for `1 ≤ n` and `z ∈ Metric.ball (0 : Cn n) 1`, the boundary distance `bdist` to the frontier of
the unit ball is `1 - ‖z‖`. The dimension hypothesis `1 ≤ n` is sharp: at `n = 0`,
`frontier (Metric.ball (0 : Cn 0) 1) = ∅` so `bdist` evaluates to `0` (`ball_bdist_zero`). -/
theorem ball_bdist {n : ℕ} (hn : 1 ≤ n) {z : Cn n} (hz : z ∈ Metric.ball (0 : Cn n) 1) :
    bdist (Metric.ball (0 : Cn n) 1) z = 1 - ‖z‖ := by
  have hz_norm : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
  unfold bdist
  rw [ball_frontier hn]
  let e₀ : Cn n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)
  have he₀_norm : ‖e₀‖ = 1 := by simp [e₀]
  have he₀_mem : e₀ ∈ Metric.sphere (0 : Cn n) 1 := by simp [he₀_norm]
  refine le_antisymm ?_ ?_
  · by_cases hz0 : z = 0
    · subst hz0
      calc Metric.infDist (0 : Cn n) (Metric.sphere (0 : Cn n) 1)
          ≤ dist (0 : Cn n) e₀ := Metric.infDist_le_dist_of_mem he₀_mem
        _ = 1 - ‖(0 : Cn n)‖ := by simp [dist_zero_left, he₀_norm]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      let p : Cn n := (‖z‖⁻¹ : ℝ) • z
      have hp_norm : ‖p‖ = 1 := by
        dsimp [p]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hz_pos.le), inv_mul_cancel₀ hz_pos.ne']
      have hp_mem : p ∈ Metric.sphere (0 : Cn n) 1 := by simp [hp_norm]
      have hdist : dist z p = 1 - ‖z‖ := by
        have hsub : z - p = (‖z‖ - 1 : ℝ) • p := by
          have hz_eq : z = ‖z‖ • p := by
            dsimp [p]
            rw [smul_smul, mul_inv_cancel₀ hz_pos.ne', one_smul]
          conv_lhs => rw [hz_eq]
          rw [sub_smul, one_smul]
        rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, hp_norm, mul_one,
          abs_of_neg (sub_neg.mpr hz_norm), neg_sub]
      exact (Metric.infDist_le_dist_of_mem hp_mem).trans_eq hdist
  · rw [Metric.le_infDist ⟨e₀, he₀_mem⟩]
    intro y hy
    have hy_norm : ‖y‖ = 1 := by simpa [Metric.mem_sphere] using hy
    calc 1 - ‖z‖ = ‖y‖ - ‖z‖ := by rw [hy_norm]
      _ ≤ ‖y - z‖ := norm_sub_norm_le y z
      _ = dist z y := by rw [dist_comm, dist_eq_norm]

/-- Degenerate `n = 0` counterpart for `CConvexGromov.bdist` (`Foundations/Basic.lean`), showing
that `1 ≤ n` in `ball_bdist` is sharp: `Metric.ball (0 : Cn 0) 1 = Set.univ` has empty frontier,
so `bdist (Metric.ball (0 : Cn 0) 1) z = 0`. -/
theorem ball_bdist_zero (z : Cn 0) : bdist (Metric.ball (0 : Cn 0) 1) z = 0 := by
  have huniv : Metric.ball (0 : Cn 0) 1 = Set.univ := by
    ext x
    simp [Subsingleton.elim x 0]
  rw [bdist, huniv, frontier_univ, Metric.infDist_empty]

/-! ### Directional radius `dirRadius` and `maxDirRadius` on the unit disc -/

/-- In `Cn 1`, the Hermitian norm of a vector equals the complex modulus of its `0`-th
coordinate. -/
private lemma cn1_norm_eq_norm_apply (w : Cn 1) : ‖w‖ = ‖w.ofLp 0‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq (norm_nonneg _)]

/-- Lower bound `1 - ‖z‖ ≤ dirRadius B(0, 1) z v` on the unit disc. -/
private lemma disc_dirRadius_ge {z : Cn 1} (hz : ‖z‖ < 1) {v : Cn 1} (hv : v ≠ 0) :
    1 - ‖z‖ ≤ dirRadius (Metric.ball (0 : Cn 1) 1) z v := by
  have hslice : ∀ ζ : ℂ, ‖ζ‖ < 1 - ‖z‖ →
      z + (ζ / (‖v‖ : ℂ)) • v ∈ Metric.ball (0 : Cn 1) 1 := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    calc ‖z + (ζ / (‖v‖ : ℂ)) • v‖
        ≤ ‖z‖ + ‖(ζ / (‖v‖ : ℂ)) • v‖ := norm_add_le _ _
      _ = ‖z‖ + ‖ζ‖ / ‖v‖ * ‖v‖ := by
          rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      _ = ‖z‖ + ‖ζ‖ := by rw [div_mul_cancel₀ _ hv_pos.ne']
      _ < 1 := by linarith
  have hbdd : BddAbove {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r →
      z + (ζ / (‖v‖ : ℂ)) • v ∈ Metric.ball (0 : Cn 1) 1} := by
    refine ⟨2, ?_⟩
    rintro r ⟨_, hr⟩
    by_contra hlt
    push Not at hlt
    have hmem := hr (2 : ℂ) (by simpa using hlt)
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h_rev : (2 : ℝ) - ‖z‖ ≤ ‖z + ((2 : ℂ) / (‖v‖ : ℂ)) • v‖ := by
      calc (2 : ℝ) - ‖z‖
          = ‖((2 : ℂ) / (‖v‖ : ℂ)) • v‖ - ‖z‖ := by
            rw [norm_smul, norm_div, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg hv_pos.le, div_mul_cancel₀ _ hv_pos.ne']
        _ ≤ ‖z + ((2 : ℂ) / (‖v‖ : ℂ)) • v‖ := by
            simpa [add_comm] using norm_sub_norm_le (((2 : ℂ) / (‖v‖ : ℂ)) • v) (-z)
    linarith
  exact le_csSup hbdd ⟨sub_pos.mpr hz, hslice⟩

/-- Upper bound `dirRadius B(0, 1) z v ≤ 1 - ‖z‖` on the unit disc. -/
private lemma disc_dirRadius_le {z : Cn 1} (hz : ‖z‖ < 1) {v : Cn 1} (hv : v ≠ 0) :
    dirRadius (Metric.ball (0 : Cn 1) 1) z v ≤ 1 - ‖z‖ := by
  have hne : {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r →
      z + (ζ / (‖v‖ : ℂ)) • v ∈ Metric.ball (0 : Cn 1) 1}.Nonempty := by
    refine ⟨1 - ‖z‖, sub_pos.mpr hz, ?_⟩
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    calc ‖z + (ζ / (‖v‖ : ℂ)) • v‖
        ≤ ‖z‖ + ‖(ζ / (‖v‖ : ℂ)) • v‖ := norm_add_le _ _
      _ = ‖z‖ + ‖ζ‖ := by
          rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
            div_mul_cancel₀ _ hv_pos.ne']
      _ < 1 := by linarith
  refine csSup_le hne ?_
  rintro r ⟨_, hr⟩
  by_contra hgt
  push Not at hgt
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv0_norm : ‖v.ofLp 0‖ = ‖v‖ := (cn1_norm_eq_norm_apply v).symm
  let t : ℝ := (1 - ‖z‖ + min r 2) / 2
  have ht_gt : 1 - ‖z‖ < t := by
    dsimp [t]
    have : 1 - ‖z‖ < min r 2 := lt_min hgt (by linarith [norm_nonneg z])
    linarith
  have ht_lt : t < r := by
    dsimp [t]
    have : min r 2 ≤ r := min_le_left r 2
    linarith
  have ht_pos : 0 < t := (sub_pos.mpr hz).trans ht_gt
  let dir : ℂ := if z.ofLp 0 = 0 then 1 else z.ofLp 0 / (‖z.ofLp 0‖ : ℂ)
  have hdir_norm : ‖dir‖ = 1 := by
    dsimp [dir]
    split_ifs with hz0
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz0)]
  have hz0_eq : z.ofLp 0 = (‖z‖ : ℂ) * dir := by
    dsimp [dir]
    rw [cn1_norm_eq_norm_apply z]
    split_ifs with hz0
    · simp [hz0]
    · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))]
  let u₀ : ℂ := v.ofLp 0 / (‖v‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]
    rw [norm_div, hv0_norm, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      div_self hv_pos.ne']
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (hu₀_norm ▸ one_ne_zero)
  let ζ : ℂ := (t : ℂ) * dir / u₀
  have hζ_norm : ‖ζ‖ = t := by
    dsimp [ζ]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      hdir_norm, hu₀_norm, mul_one, div_one]
  have hmem := hr ζ (hζ_norm.symm ▸ ht_lt)
  rw [Metric.mem_ball, dist_zero_right, cn1_norm_eq_norm_apply] at hmem
  have hcoord : (z + (ζ / (‖v‖ : ℂ)) • v).ofLp 0 = ((‖z‖ + t : ℝ) : ℂ) * dir := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hmul : (ζ / (‖v‖ : ℂ)) * v.ofLp 0 = (t : ℂ) * dir := by
      calc (ζ / (‖v‖ : ℂ)) * v.ofLp 0
          = ζ * u₀ := by dsimp [u₀]; ring
        _ = (t : ℂ) * dir := div_mul_cancel₀ ((t : ℂ) * dir) hu₀_ne
    rw [hmul, hz0_eq, Complex.ofReal_add, add_mul]
  rw [hcoord, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg z) ht_pos.le), hdir_norm, mul_one] at hmem
  linarith

/-- Sanity check for `CConvexGromov.dirRadius` (`Foundations/Basic.lean`):
on the unit disc `Metric.ball (0 : Cn 1) 1` in `ℂ¹`, the directional radius at every
`z ∈ Metric.ball (0 : Cn 1) 1` in every nonzero direction `v ≠ 0` is `1 - ‖z‖` (because every
nonzero `v ∈ Cn 1` spans `Cn 1` over `ℂ`, so `{ζ ∈ ℂ : z + (ζ / ‖v‖) • v ∈ B(0, 1)}` has
inradius `1 - ‖z‖` around `0`). -/
theorem disc_dirRadius {z : Cn 1} (hz : z ∈ Metric.ball (0 : Cn 1) 1)
    {v : Cn 1} (hv : v ≠ 0) :
    dirRadius (Metric.ball (0 : Cn 1) 1) z v = 1 - ‖z‖ := by
  have hz_norm : ‖z‖ < 1 := by rwa [Metric.mem_ball, dist_zero_right] at hz
  exact le_antisymm (disc_dirRadius_le hz_norm hv) (disc_dirRadius_ge hz_norm hv)

/-- Sanity check for `CConvexGromov.maxDirRadius` (`Foundations/Basic.lean`):
on the unit disc `Metric.ball (0 : Cn 1) 1` in `ℂ¹`, the maximal directional radius at every
`z ∈ Metric.ball (0 : Cn 1) 1` is `1 - ‖z‖`. -/
theorem disc_maxDirRadius {z : Cn 1} (hz : z ∈ Metric.ball (0 : Cn 1) 1) :
    maxDirRadius (Metric.ball (0 : Cn 1) 1) z = 1 - ‖z‖ := by
  have : Nonempty {v : Cn 1 // ‖v‖ = 1} := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  unfold maxDirRadius
  have hconst : (fun v : {v : Cn 1 // ‖v‖ = 1} => dirRadius (Metric.ball (0 : Cn 1) 1) z v.1) =
      fun _ => 1 - ‖z‖ := by
    ext v
    have hv_ne : v.1 ≠ 0 := norm_ne_zero_iff.mp (v.2.symm ▸ one_ne_zero)
    exact disc_dirRadius hz hv_ne
  rw [hconst, ciSup_const]

end CConvexGromov.Sanity
