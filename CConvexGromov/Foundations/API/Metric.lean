import CConvexGromov.Foundations.Basic
import CConvexGromov.Foundations.MetricGeometry
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Convex.Contractible
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Reusable API for `Foundations/Basic.lean` and `Foundations/MetricGeometry.lean`

This file provides unfolding-free lemmas for all definitions in `Basic.lean` and
`MetricGeometry.lean`:
* Boundary distance (`bdist`), boundary separation (`boundarySep`), truncated boundary distance
 (`truncBdist`), logarithmic weight (`ell`), domains (`IsDomain`), complex line slices
 (`lineSlice`), directional radius (`dirRadius`), and maximal directional radius (`maxDirRadius`).
* Subset metric geometry: `IsMetricOn`, `IsGeodesicSegmentFor`, `IsGeodesicFor`,
 `InducesTopologyOn`, `IsProperFor`, `IsGromovHyperbolicFor`, `BiLipschitzEquivOn`,
 `HasApproxMidpoints`, `IsQuasiGeodesicFor`, `IsQuasiGeodesicQuadFor`, and `gromovProductAt`.
* Admissible Lipschitz curves (`IsAdmissibleCurve`), gauge length (`gaugeLength`), and integrated
 distances (`integratedDist`): nonnegativity, self-distance zero, monotonicity and scaling in the
 gauge, anti-monotonicity in the domain, symmetry, triangle inequality, linear-segment upper
 bounds, `IsMetricOn` criterion, and bi-Lipschitz equivalence of integrated distances.
-/

namespace CConvexGromov

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ## 1. Frontier, `bdist`, `boundarySep`, `truncBdist`, `ell`, `IsDomain`, `lineSlice` -/

section BasicAPI

variable {n : ℕ}

/-- Standard unit coordinate vector `e₀` in `Cn n` when `1 ≤ n`. -/
private noncomputable def stdUnitVec {n : ℕ} (hn : 1 ≤ n) : Cn n :=
  EuclideanSpace.single (⟨0, by omega⟩ : Fin n) (1 : ℂ)

private theorem norm_stdUnitVec {n : ℕ} (hn : 1 ≤ n) : ‖stdUnitVec hn‖ = 1 := by
  simp [stdUnitVec]

private theorem stdUnitVec_ne_zero {n : ℕ} (hn : 1 ≤ n) : stdUnitVec hn ≠ 0 :=
  norm_ne_zero_iff.mp ((norm_stdUnitVec hn).symm ▸ one_ne_zero)

/-- When `1 ≤ n`, `Cn n` is nontrivial. -/
theorem nontrivial_cn_of_one_le (hn : 1 ≤ n) : Nontrivial (Cn n) :=
  ⟨0, stdUnitVec hn, (stdUnitVec_ne_zero hn).symm⟩

/-- A bounded subset of `Cn n` (`1 ≤ n`) has nonempty complement. -/
theorem compl_nonempty_of_isBounded (hn : 1 ≤ n) {D : Set (Cn n)}
    (hb : Bornology.IsBounded D) : Dᶜ.Nonempty := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨z, hz⟩
  · exact ⟨0, by simp⟩
  · let R : ℝ := Metric.diam D + 1
    have hR : 0 < R := by linarith [Metric.diam_nonneg (s := D)]
    let w : Cn n := z + R • stdUnitVec hn
    refine ⟨w, fun hw => ?_⟩
    have hle : dist w z ≤ Metric.diam D := Metric.dist_le_diam_of_mem hb hw hz
    have heq : dist w z = R := by
      dsimp [w]
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
        Real.norm_of_nonneg hR.le, norm_stdUnitVec hn, mul_one]
    linarith

/-- A nonempty subset of `Cn n` with nonempty complement has nonempty frontier. -/
theorem frontier_nonempty_of_nonempty_compl {D : Set (Cn n)}
    (hD : D.Nonempty) (hc : Dᶜ.Nonempty) : (frontier D).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty] at h
  have huniv : D = univ := h.eq_univ hD
  subst huniv
  simp at hc

/-- A nonempty bounded subset of `Cn n` (`1 ≤ n`) has nonempty frontier. -/
theorem frontier_nonempty_of_isBounded (hn : 1 ≤ n) {D : Set (Cn n)}
    (hD : D.Nonempty) (hb : Bornology.IsBounded D) : (frontier D).Nonempty :=
  frontier_nonempty_of_nonempty_compl hD (compl_nonempty_of_isBounded hn hb)

/-! ### `bdist` -/

/-- `bdist` is always nonnegative. -/
theorem bdist_nonneg (D : Set (Cn n)) (z : Cn n) : 0 ≤ bdist D z :=
  Metric.infDist_nonneg

/-- `bdist D` is `1`-Lipschitz on `Cn n`. -/
theorem lipschitzWith_bdist (D : Set (Cn n)) : LipschitzWith 1 (bdist D) :=
  Metric.lipschitz_infDist_pt (frontier D)

/-- `bdist D` is continuous on `Cn n`. -/
@[continuity, fun_prop]
theorem continuous_bdist (D : Set (Cn n)) : Continuous (bdist D) :=
  Metric.continuous_infDist_pt (frontier D)

/-- `1`-Lipschitz bound for `bdist` in `dist` form. -/
theorem abs_bdist_sub_bdist_le (D : Set (Cn n)) (x y : Cn n) :
    |bdist D x - bdist D y| ≤ dist x y := by
  simpa [Real.dist_eq] using (lipschitzWith_bdist D).dist_le_mul x y

/-- `1`-Lipschitz bound for `bdist` in norm form. -/
theorem abs_bdist_sub_bdist_le_norm (D : Set (Cn n)) (x y : Cn n) :
    |bdist D x - bdist D y| ≤ ‖x - y‖ := by
  simpa [dist_eq_norm] using abs_bdist_sub_bdist_le D x y

/-- `bdist` vanishes on `frontier D`. -/
theorem bdist_eq_zero_of_mem_frontier {D : Set (Cn n)} {p : Cn n} (hp : p ∈ frontier D) :
    bdist D p = 0 :=
  Metric.infDist_zero_of_mem hp

/-- `bdist` is bounded above by the distance to any frontier point. -/
theorem bdist_le_dist_of_mem_frontier {D : Set (Cn n)} (z : Cn n) {p : Cn n}
    (hp : p ∈ frontier D) : bdist D z ≤ dist z p :=
  Metric.infDist_le_dist_of_mem hp

/-- `bdist` is strictly positive at every point of an open set with nonempty complement. -/
theorem bdist_pos_of_isOpen {D : Set (Cn n)} (hD : IsOpen D) (hc : Dᶜ.Nonempty)
    {z : Cn n} (hz : z ∈ D) : 0 < bdist D z := by
  have hfr : (frontier D).Nonempty := frontier_nonempty_of_nonempty_compl ⟨z, hz⟩ hc
  have hz_not_fr : z ∉ frontier D := fun h => h.2 (by rwa [hD.interior_eq])
  exact (isClosed_frontier.notMem_iff_infDist_pos hfr).mp hz_not_fr

/-- `bdist` is strictly positive on a bounded open set in `Cn n` (`1 ≤ n`). -/
theorem bdist_pos_of_isBounded {D : Set (Cn n)} (hn : 1 ≤ n) (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D) : 0 < bdist D z :=
  bdist_pos_of_isOpen hD (compl_nonempty_of_isBounded hn hb) hz

/-- For `z` in an open set `D`, the open ball `Metric.ball z (bdist D z)` lies inside `D`. -/
theorem ball_bdist_subset_of_isOpen {D : Set (Cn n)} (hD : IsOpen D) {z : Cn n} (hz : z ∈ D) :
    Metric.ball z (bdist D z) ⊆ D := by
  rcases le_or_gt (bdist D z) 0 with hle | hpos
  · rw [Metric.ball_eq_empty.mpr hle]
    exact empty_subset D
  · have hsub : Metric.ball z (bdist D z) ⊆ D ∪ interior Dᶜ := by
      calc Metric.ball z (bdist D z)
          ⊆ (frontier D)ᶜ := Metric.ball_infDist_subset_compl
        _ = interior D ∪ interior Dᶜ := compl_frontier_eq_union_interior
        _ = D ∪ interior Dᶜ := by rw [hD.interior_eq]
    have hdisj : Disjoint D (interior Dᶜ) :=
      disjoint_of_subset_right interior_subset disjoint_compl_right
    exact (convex_ball z (bdist D z)).isPreconnected.subset_left_of_subset_union
      hD isOpen_interior hdisj hsub ⟨z, Metric.mem_ball_self hpos, hz⟩

/-- On the closure of a nonempty bounded set in `Cn n` (`1 ≤ n`), `bdist` is at most `diam D`. -/
theorem bdist_le_diam_of_isBounded (hn : 1 ≤ n) {D : Set (Cn n)} (hD : D.Nonempty)
    (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ closure D) :
    bdist D z ≤ Metric.diam D := by
  obtain ⟨p, hp⟩ := frontier_nonempty_of_isBounded hn hD hb
  have hd : Metric.diam (closure D) = Metric.diam D := by convert Metric.diam_closure (s := D)
  calc bdist D z ≤ dist z p := bdist_le_dist_of_mem_frontier z hp
    _ ≤ Metric.diam (closure D) :=
        Metric.dist_le_diam_of_mem hb.closure hz (frontier_subset_closure hp)
    _ = Metric.diam D := hd

/-! ### `boundarySep` and `truncBdist` -/

theorem boundarySep_symm (Ω : Set (Cn n)) (x y : Cn n) :
    boundarySep Ω x y = boundarySep Ω y x := by
  unfold boundarySep
  rw [norm_sub_rev]
  ring

theorem boundarySep_nonneg (Ω : Set (Cn n)) (x y : Cn n) :
    0 ≤ boundarySep Ω x y := by
  unfold boundarySep
  linarith [norm_nonneg (x - y), bdist_nonneg Ω x, bdist_nonneg Ω y]

theorem bdist_add_bdist_le_boundarySep (Ω : Set (Cn n)) (x y : Cn n) :
    bdist Ω x + bdist Ω y ≤ boundarySep Ω x y := by
  unfold boundarySep
  linarith [norm_nonneg (x - y)]

theorem norm_sub_le_boundarySep (Ω : Set (Cn n)) (x y : Cn n) :
    ‖x - y‖ ≤ boundarySep Ω x y := by
  unfold boundarySep
  linarith [bdist_nonneg Ω x, bdist_nonneg Ω y]

theorem boundarySep_pos_of_isOpen {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hc : Ωᶜ.Nonempty)
    {x : Cn n} (hx : x ∈ Ω) (y : Cn n) : 0 < boundarySep Ω x y := by
  have hxpos := bdist_pos_of_isOpen hΩ hc hx
  unfold boundarySep
  linarith [norm_nonneg (x - y), bdist_nonneg Ω y]

theorem truncBdist_nonneg (U : Set (Cn n)) (x : Cn n) : 0 ≤ truncBdist U x :=
  le_min (bdist_nonneg U x) (by norm_num)

theorem truncBdist_le_bdist (U : Set (Cn n)) (x : Cn n) : truncBdist U x ≤ bdist U x :=
  min_le_left _ _

theorem truncBdist_le_half (U : Set (Cn n)) (x : Cn n) : truncBdist U x ≤ 1 / 2 :=
  min_le_right _ _

theorem truncBdist_pos_of_isOpen {U : Set (Cn n)} (hU : IsOpen U) (hc : Uᶜ.Nonempty)
    {x : Cn n} (hx : x ∈ U) : 0 < truncBdist U x :=
  lt_min (bdist_pos_of_isOpen hU hc hx) (by norm_num)

theorem lipschitzWith_truncBdist (U : Set (Cn n)) : LipschitzWith 1 (truncBdist U) := by
  have h := (lipschitzWith_bdist U).min (LipschitzWith.const (1 / 2 : ℝ))
  rwa [max_eq_left zero_le_one] at h

/-! ### `ell` -/

/-- For `t > 0`, `ell t = 1 - log t`. -/
theorem ell_eq_one_sub_log {t : ℝ} (ht : 0 < t) : ell t = 1 - Real.log t := by
  unfold ell
  rw [Real.log_div (Real.exp_pos 1).ne' ht.ne', Real.log_exp]

/-- For `0 < t ≤ 1`, `1 ≤ ell t`. -/
theorem one_le_ell {t : ℝ} (ht₀ : 0 < t) (ht₁ : t ≤ 1) : 1 ≤ ell t := by
  rw [ell_eq_one_sub_log ht₀]
  linarith [Real.log_nonpos ht₀.le ht₁]

/-- For `0 < t < e`, `0 < ell t`. -/
theorem ell_pos {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < Real.exp 1) : 0 < ell t := by
  rw [ell_eq_one_sub_log ht₀]
  have hlog : Real.log t < 1 := by
    calc Real.log t < Real.log (Real.exp 1) := Real.log_lt_log ht₀ ht₁
      _ = 1 := Real.log_exp 1
  linarith

/-- `ell` is antitone on `(0, ∞)`. -/
theorem ell_antiOn : AntitoneOn ell (Ioi (0 : ℝ)) := by
  intro s hs t ht hst
  rw [ell_eq_one_sub_log hs, ell_eq_one_sub_log ht]
  linarith [Real.log_le_log hs hst]

/-! ### `IsDomain` and `lineSlice` -/

theorem IsDomain.isOpen {D : Set (Cn n)} (hD : IsDomain D) : IsOpen D := hD.1

theorem IsDomain.isConnected {D : Set (Cn n)} (hD : IsDomain D) : IsConnected D := hD.2

theorem IsDomain.nonempty {D : Set (Cn n)} (hD : IsDomain D) : D.Nonempty := hD.2.nonempty

@[simp]
theorem mem_lineSlice_iff {D : Set (Cn n)} {a v : Cn n} {ζ : ℂ} :
    ζ ∈ lineSlice D a v ↔ a + ζ • v ∈ D := Iff.rfl

@[simp]
theorem zero_mem_lineSlice_iff {D : Set (Cn n)} {a : Cn n} (v : Cn n) :
    (0 : ℂ) ∈ lineSlice D a v ↔ a ∈ D := by
  simp [lineSlice]

theorem isOpen_lineSlice {D : Set (Cn n)} (hD : IsOpen D) (a v : Cn n) :
    IsOpen (lineSlice D a v) :=
  hD.preimage (continuous_const.add (continuous_id.smul continuous_const))

/-! ### `dirRadius` and `maxDirRadius` -/

/-- Norm identity for the normalized direction step `(ζ / ‖v‖) • v`. -/
private theorem norm_div_norm_smul {v : Cn n} (hv : v ≠ 0) (ζ : ℂ) :
    ‖(ζ / (‖v‖ : ℂ)) • v‖ = ‖ζ‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
    div_mul_cancel₀ _ hv_pos.ne']

/-- When `z + w • v ∉ D`, the defining set of `dirRadius D z v` (`v ≠ 0`) is bounded above
by `‖w‖ * ‖v‖`. -/
theorem bddAbove_dirRadius_set_of_exists_notMem {D : Set (Cn n)} {z v : Cn n} (hv : v ≠ 0)
    (hne : ∃ w : ℂ, z + w • v ∉ D) :
    BddAbove {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ D} := by
  obtain ⟨w, hw⟩ := hne
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨‖w‖ * ‖v‖, ?_⟩
  rintro r ⟨_, hr⟩
  by_contra hlt
  push Not at hlt
  have hζ : ‖w * (‖v‖ : ℂ)‖ < r := by
    simpa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le] using hlt
  have hmem := hr (w * (‖v‖ : ℂ)) hζ
  have hsimp : (w * (‖v‖ : ℂ)) / (‖v‖ : ℂ) = w :=
    mul_div_cancel_right₀ w (Complex.ofReal_ne_zero.mpr hv_pos.ne')
  rw [hsimp] at hmem
  exact hw hmem

/-- On a bounded set `D`, every admissible radius in `dirRadius D z v` (`v ≠ 0`)
satisfies `2 * r ≤ Metric.diam D`. -/
theorem bddAbove_dirRadius_set_of_isBounded {D : Set (Cn n)} (hb : Bornology.IsBounded D)
    {z v : Cn n} (hv : v ≠ 0) :
    BddAbove {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ D} := by
  refine ⟨Metric.diam D / 2, ?_⟩
  rintro r ⟨hr_pos, hr⟩
  by_contra hlt
  push Not at hlt
  let s : ℝ := (max 0 (Metric.diam D / 2) + r) / 2
  have hs_lt : s < r := by
    dsimp [s]
    have : max 0 (Metric.diam D / 2) < r := max_lt hr_pos hlt
    linarith
  have hs_pos : 0 < s := by
    dsimp [s]
    have : 0 ≤ max 0 (Metric.diam D / 2) := le_max_left _ _
    linarith
  have hs_gt : Metric.diam D / 2 < s := by
    dsimp [s]
    have : Metric.diam D / 2 ≤ max 0 (Metric.diam D / 2) := le_max_right _ _
    linarith
  have hp : z + ((s : ℂ) / (‖v‖ : ℂ)) • v ∈ D :=
    hr (s : ℂ) (by simpa [Complex.norm_real, Real.norm_of_nonneg hs_pos.le] using hs_lt)
  have hm : z + ((-(s : ℂ)) / (‖v‖ : ℂ)) • v ∈ D :=
    hr (-(s : ℂ)) (by simpa [Complex.norm_real, Real.norm_of_nonneg hs_pos.le] using hs_lt)
  have hdist : dist (z + ((s : ℂ) / (‖v‖ : ℂ)) • v) (z + ((-(s : ℂ)) / (‖v‖ : ℂ)) • v) ≤
      Metric.diam D := Metric.dist_le_diam_of_mem hb hp hm
  have heq : dist (z + ((s : ℂ) / (‖v‖ : ℂ)) • v) (z + ((-(s : ℂ)) / (‖v‖ : ℂ)) • v) = 2 * s := by
    rw [dist_eq_norm]
    have hsub : (z + ((s : ℂ) / (‖v‖ : ℂ)) • v) - (z + ((-(s : ℂ)) / (‖v‖ : ℂ)) • v) =
        (((2 * s : ℝ) : ℂ) / (‖v‖ : ℂ)) • v := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      ring
    rw [hsub, norm_div_norm_smul hv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- Lower-bound introduction rule for `dirRadius` on a bounded set. -/
theorem le_dirRadius_of_isBounded {D : Set (Cn n)} (hb : Bornology.IsBounded D)
    {z v : Cn n} (hv : v ≠ 0) {r : ℝ} (hr : 0 < r)
    (h : ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ D) :
    r ≤ dirRadius D z v :=
  le_csSup (bddAbove_dirRadius_set_of_isBounded hb hv) ⟨hr, h⟩

/-- Elimination rule for `dirRadius`: any `ζ` with `‖ζ‖ < dirRadius D z v` steps inside `D`. -/
theorem mem_of_lt_dirRadius {D : Set (Cn n)} {z v : Cn n} {ζ : ℂ}
    (hζ : ‖ζ‖ < dirRadius D z v) :
    z + (ζ / (‖v‖ : ℂ)) • v ∈ D := by
  have hpos : 0 < dirRadius D z v := (norm_nonneg ζ).trans_lt hζ
  unfold dirRadius at hζ hpos
  set S := {r : ℝ | 0 < r ∧ ∀ w : ℂ, ‖w‖ < r → z + (w / (‖v‖ : ℂ)) • v ∈ D}
  have hne : S.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    simp [S, hempty] at hpos
  have hbdd : BddAbove S := by
    by_contra hnb
    simp [csSup_of_not_bddAbove hnb] at hpos
  obtain ⟨r, hrS, hlt⟩ := (lt_csSup_iff hbdd hne).mp hζ
  exact hrS.2 ζ hlt

/-- `dirRadius` is nonnegative for all arguments. -/
theorem dirRadius_nonneg (D : Set (Cn n)) (z v : Cn n) : 0 ≤ dirRadius D z v := by
  unfold dirRadius
  exact Real.sSup_nonneg fun _ hr => hr.1.le

/-- `dirRadius` is strictly positive at any interior point `z ∈ D` (`IsOpen D`, `v ≠ 0`)
whenever the complex line `z + ℂ • v` is not wholly contained in `D`. -/
theorem dirRadius_pos_of_exists_notMem {D : Set (Cn n)} (hD : IsOpen D)
    {z : Cn n} (hz : z ∈ D) {v : Cn n} (hv : v ≠ 0)
    (hne : ∃ w : ℂ, z + w • v ∉ D) : 0 < dirRadius D z v := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD z hz
  have hmem : ∀ ζ : ℂ, ‖ζ‖ < ε → z + (ζ / (‖v‖ : ℂ)) • v ∈ D := by
    intro ζ hζ
    apply hball
    rw [Metric.mem_ball, dist_self_add_left, norm_div_norm_smul hv]
    exact hζ
  exact hε.trans_le (le_csSup (bddAbove_dirRadius_set_of_exists_notMem hv hne) ⟨hε, hmem⟩)

/-- On an open bounded set `D`, `dirRadius D z v > 0` for `z ∈ D` and `v ≠ 0`. -/
theorem dirRadius_pos {D : Set (Cn n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {z : Cn n} (hz : z ∈ D) {v : Cn n} (hv : v ≠ 0) : 0 < dirRadius D z v := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD z hz
  refine hε.trans_le (le_dirRadius_of_isBounded hb hv hε fun ζ hζ => hball ?_)
  rw [Metric.mem_ball, dist_self_add_left, norm_div_norm_smul hv]
  exact hζ

/-- On an open bounded set `D`, `bdist D z ≤ dirRadius D z v` for `z ∈ D` and `v ≠ 0`
(paper, §2 (2.2) and §6). -/
theorem bdist_le_dirRadius {D : Set (Cn n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {z : Cn n} (hz : z ∈ D) {v : Cn n} (hv : v ≠ 0) :
    bdist D z ≤ dirRadius D z v := by
  have hn : 1 ≤ n := by
    by_contra hn0
    have : n = 0 := by omega
    subst this
    exact hv (Subsingleton.elim v 0)
  have hpos : 0 < bdist D z := bdist_pos_of_isBounded hn hD hb hz
  refine le_dirRadius_of_isBounded hb hv hpos fun ζ hζ => ?_
  apply ball_bdist_subset_of_isOpen hD hz
  rw [Metric.mem_ball, dist_self_add_left, norm_div_norm_smul hv]
  exact hζ

/-- On a bounded open set `D`, `dirRadius D z v ≤ Metric.diam D / 2` for `z ∈ D`, `v ≠ 0`. -/
theorem dirRadius_le_half_diam {D : Set (Cn n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {z : Cn n} (hz : z ∈ D) {v : Cn n} (hv : v ≠ 0) :
    dirRadius D z v ≤ Metric.diam D / 2 := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD z hz
  have hne : {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ D}.Nonempty := by
    refine ⟨ε, hε, fun ζ hζ => hball ?_⟩
    rw [Metric.mem_ball, dist_self_add_left, norm_div_norm_smul hv]
    exact hζ
  refine csSup_le hne fun r ⟨hr_pos, hr⟩ => ?_
  by_contra hlt
  push Not at hlt
  let s : ℝ := (max 0 (Metric.diam D / 2) + r) / 2
  have hs_lt : s < r := by
    dsimp [s]
    have : max 0 (Metric.diam D / 2) < r := max_lt hr_pos hlt
    linarith
  have hs_pos : 0 < s := by
    dsimp [s]
    have : 0 ≤ max 0 (Metric.diam D / 2) := le_max_left _ _
    linarith
  have hs_gt : Metric.diam D / 2 < s := by
    dsimp [s]
    have : Metric.diam D / 2 ≤ max 0 (Metric.diam D / 2) := le_max_right _ _
    linarith
  have hp : z + ((s : ℂ) / (‖v‖ : ℂ)) • v ∈ D :=
    hr (s : ℂ) (by simpa [Complex.norm_real, Real.norm_of_nonneg hs_pos.le] using hs_lt)
  have hm : z + ((-(s : ℂ)) / (‖v‖ : ℂ)) • v ∈ D :=
    hr (-(s : ℂ)) (by simpa [Complex.norm_real, Real.norm_of_nonneg hs_pos.le] using hs_lt)
  have hdist : dist (z + ((s : ℂ) / (‖v‖ : ℂ)) • v) (z + ((-(s : ℂ)) / (‖v‖ : ℂ)) • v) ≤
      Metric.diam D := Metric.dist_le_diam_of_mem hb hp hm
  have heq : dist (z + ((s : ℂ) / (‖v‖ : ℂ)) • v) (z + ((-(s : ℂ)) / (‖v‖ : ℂ)) • v) = 2 * s := by
    rw [dist_eq_norm]
    have hsub : (z + ((s : ℂ) / (‖v‖ : ℂ)) • v) - (z + ((-(s : ℂ)) / (‖v‖ : ℂ)) • v) =
        (((2 * s : ℝ) : ℂ) / (‖v‖ : ℂ)) • v := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      ring
    rw [hsub, norm_div_norm_smul hv, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  linarith

/-- On a bounded open set `D`, `2 * dirRadius D z v ≤ Metric.diam D` for `z ∈ D`, `v ≠ 0`. -/
theorem two_mul_dirRadius_le_diam {D : Set (Cn n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {z : Cn n} (hz : z ∈ D) {v : Cn n} (hv : v ≠ 0) :
    2 * dirRadius D z v ≤ Metric.diam D := by
  linarith [dirRadius_le_half_diam hD hb hz hv]

/-- On a bounded open set `D`, `dirRadius D z v ≤ Metric.diam D` for `z ∈ D`, `v ≠ 0`. -/
theorem dirRadius_le_diam {D : Set (Cn n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {z : Cn n} (hz : z ∈ D) {v : Cn n} (hv : v ≠ 0) :
    dirRadius D z v ≤ Metric.diam D := by
  have h := dirRadius_le_half_diam hD hb hz hv
  linarith [Metric.diam_nonneg (s := D)]

/-- Monotonicity of `dirRadius` in the domain (when the larger domain is bounded). -/
theorem dirRadius_mono {D₁ D₂ : Set (Cn n)} (hsub : D₁ ⊆ D₂)
    (hD₁ : IsOpen D₁) (hb₂ : Bornology.IsBounded D₂)
    {z : Cn n} (hz : z ∈ D₁) {v : Cn n} (hv : v ≠ 0) :
    dirRadius D₁ z v ≤ dirRadius D₂ z v := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD₁ z hz
  have hne₁ : {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ D₁}.Nonempty := by
    refine ⟨ε, hε, fun ζ hζ => hball ?_⟩
    rw [Metric.mem_ball, dist_self_add_left, norm_div_norm_smul hv]
    exact hζ
  exact csSup_le_csSup (bddAbove_dirRadius_set_of_isBounded hb₂ hv) hne₁
    fun _ ⟨hr_pos, hr⟩ => ⟨hr_pos, fun ζ hζ => hsub (hr ζ hζ)⟩

/-- `dirRadius` is invariant under nonzero complex scaling of `v`. -/
theorem dirRadius_smul {D : Set (Cn n)} (z : Cn n) {v : Cn n} {c : ℂ} (hc : c ≠ 0) :
    dirRadius D z (c • v) = dirRadius D z v := by
  by_cases hv : v = 0
  · simp [hv]
  unfold dirRadius
  congr 1
  ext r
  constructor <;> rintro ⟨hr, h⟩ <;> refine ⟨hr, fun ζ hζ => ?_⟩
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let u : ℂ := c / (‖c‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_self hc_pos.ne']
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu_norm ▸ one_ne_zero)
    have hmem := h (ζ / u) (by rwa [norm_div, hu_norm, div_one])
    have heq : ((ζ / u) / (‖c • v‖ : ℂ)) • (c • v) = (ζ / (‖v‖ : ℂ)) • v := by
      rw [norm_smul, Complex.ofReal_mul, smul_smul]
      congr 1
      dsimp [u]
      have hcn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
      field_simp [hc, hcn, hvn]
    rwa [heq] at hmem
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    let u : ℂ := c / (‖c‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_self hc_pos.ne']
    have hmem := h (ζ * u) (by rwa [norm_mul, hu_norm, mul_one])
    have heq : ((ζ * u) / (‖v‖ : ℂ)) • v = (ζ / (‖c • v‖ : ℂ)) • (c • v) := by
      rw [norm_smul, Complex.ofReal_mul, smul_smul]
      congr 1
      dsimp [u]
      have hcn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
      field_simp [hc, hcn, hvn]
    rwa [← heq]

/-- Every directional radius (`v ≠ 0`) is bounded above by `maxDirRadius D z` on a bounded
open set `D`. -/
theorem dirRadius_le_maxDirRadius {D : Set (Cn n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {z : Cn n} (hz : z ∈ D) {v : Cn n} (hv : v ≠ 0) :
    dirRadius D z v ≤ maxDirRadius D z := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  let u : Cn n := ((‖v‖ : ℂ)⁻¹) • v
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      inv_mul_cancel₀ hv_pos.ne']
  have hbdd : BddAbove (range fun w : {w : Cn n // ‖w‖ = 1} => dirRadius D z w.1) := by
    refine ⟨Metric.diam D, ?_⟩
    rintro _ ⟨w, rfl⟩
    have hw_ne : w.1 ≠ 0 := norm_ne_zero_iff.mp (w.2.symm ▸ one_ne_zero)
    exact dirRadius_le_diam hD hb hz hw_ne
  calc dirRadius D z v
      = dirRadius D z u :=
        (dirRadius_smul z (inv_ne_zero (Complex.ofReal_ne_zero.mpr hv_pos.ne'))).symm
    _ ≤ maxDirRadius D z := le_ciSup hbdd ⟨u, hu_norm⟩

/-- `maxDirRadius D z > 0` on a bounded open set `D` in `Cn n` (`1 ≤ n`). -/
theorem maxDirRadius_pos (hn : 1 ≤ n) {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D) :
    0 < maxDirRadius D z :=
  (dirRadius_pos hD hb hz (stdUnitVec_ne_zero hn)).trans_le
    (dirRadius_le_maxDirRadius hD hb hz (stdUnitVec_ne_zero hn))

/-- `maxDirRadius D z ≤ Metric.diam D` on a bounded open set `D` in `Cn n` (`1 ≤ n`). -/
theorem maxDirRadius_le_diam (hn : 1 ≤ n) {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D) :
    maxDirRadius D z ≤ Metric.diam D := by
  have : Nonempty {w : Cn n // ‖w‖ = 1} := ⟨⟨stdUnitVec hn, norm_stdUnitVec hn⟩⟩
  refine ciSup_le fun w => ?_
  have hw_ne : w.1 ≠ 0 := norm_ne_zero_iff.mp (w.2.symm ▸ one_ne_zero)
  exact dirRadius_le_diam hD hb hz hw_ne

end BasicAPI

/-! ## 2. Subset metric geometry (`IsMetricOn`, `IsGeodesicFor`, `IsProperFor`,
 `IsGromovHyperbolicFor`, `BiLipschitzEquivOn`, `HasApproxMidpoints`,
 `IsQuasiGeodesicFor`, `gromovProductAt`) -/

section SubsetMetricAPI

variable {α : Type*}

/-! ### `IsMetricOn` -/

theorem IsMetricOn.self {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S)
    {x : α} (hx : x ∈ S) : d x x = 0 :=
  hm.1 x hx

theorem IsMetricOn.symm {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) : d x y = d y x :=
  hm.2.1 x hx y hy

theorem IsMetricOn.eq_of_dist_eq_zero {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (h0 : d x y = 0) : x = y :=
  hm.2.2.1 x hx y hy h0

theorem IsMetricOn.triangle {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S)
    {x y z : α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    d x z ≤ d x y + d y z :=
  hm.2.2.2 x hx y hy z hz

/-- Every metric on `S` is nonnegative on `S × S`. -/
theorem IsMetricOn.nonneg {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) : 0 ≤ d x y := by
  have h1 : d x x ≤ d x y + d y x := hm.triangle hx hy hx
  rw [hm.self hx, hm.symm hy hx] at h1
  linarith

/-- Distinct points in `S` have strictly positive `d`-distance. -/
theorem IsMetricOn.pos_of_ne {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) (hne : x ≠ y) : 0 < d x y :=
  lt_of_le_of_ne (hm.nonneg hx hy) fun h => hne (hm.eq_of_dist_eq_zero hx hy h.symm)

/-- Reverse triangle inequality on `S`. -/
theorem IsMetricOn.abs_sub_le {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S)
    {x y z : α} (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) :
    |d x z - d y z| ≤ d x y := by
  rw [abs_sub_le_iff]
  refine ⟨by linarith [hm.triangle hx hy hz], ?_⟩
  have := hm.triangle hy hx hz
  rw [hm.symm hy hx] at this
  linarith

/-- Restriction of a metric to a subset. -/
theorem IsMetricOn.mono {d : α → α → ℝ} {S T : Set α} (hTS : T ⊆ S) (hm : IsMetricOn d S) :
    IsMetricOn d T :=
  ⟨fun _ hx => hm.self (hTS hx),
   fun _ hx _ hy => hm.symm (hTS hx) (hTS hy),
   fun _ hx _ hy => hm.eq_of_dist_eq_zero (hTS hx) (hTS hy),
   fun _ hx _ hy _ hz => hm.triangle (hTS hx) (hTS hy) (hTS hz)⟩

/-! ### `IsGeodesicSegmentFor` and `IsGeodesicFor` -/

theorem IsGeodesicSegmentFor.dist_start {d : α → α → ℝ} {S : Set α} {γ : ℝ → α} {x y : α}
    (hγ : IsGeodesicSegmentFor d S γ x y) {t : ℝ} (ht : t ∈ Icc 0 (d x y)) :
    d x (γ t) = t := by
  have h0 : (0 : ℝ) ∈ Icc 0 (d x y) := ⟨le_rfl, ht.1.trans ht.2⟩
  have h := hγ.2.2.2 0 h0 t ht
  rw [hγ.1, zero_sub, abs_neg, abs_of_nonneg ht.1] at h
  exact h

theorem IsGeodesicSegmentFor.dist_end {d : α → α → ℝ} {S : Set α} {γ : ℝ → α} {x y : α}
    (hγ : IsGeodesicSegmentFor d S γ x y) {t : ℝ} (ht : t ∈ Icc 0 (d x y)) :
    d (γ t) y = d x y - t := by
  have hd : d x y ∈ Icc 0 (d x y) := ⟨ht.1.trans ht.2, le_rfl⟩
  have h := hγ.2.2.2 t ht (d x y) hd
  rw [hγ.2.1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ht.2)] at h
  exact h

/-- Reversing the orientation of a geodesic segment from `x` to `y` yields a geodesic segment
from `y` to `x`. -/
theorem IsGeodesicSegmentFor.symm {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) {γ : ℝ → α}
    (hγ : IsGeodesicSegmentFor d S γ x y) :
    IsGeodesicSegmentFor d S (fun t => γ (d x y - t)) y x := by
  have hsymm : d y x = d x y := hm.symm hy hx
  refine ⟨by simp [hγ.2.1], by simp [hsymm, hγ.1], ?_, ?_⟩
  · intro t ht
    rw [hsymm] at ht
    exact hγ.2.2.1 (d x y - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
  · intro s hs t ht
    rw [hsymm] at hs ht
    have hs' : d x y - s ∈ Icc 0 (d x y) := ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩
    have ht' : d x y - t ∈ Icc 0 (d x y) := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
    rw [hγ.2.2.2 _ hs' _ ht']
    have : (d x y - s) - (d x y - t) = -(s - t) := by ring
    rw [this, abs_neg]

/-- Every geodesic segment is a `(1, 0)`-quasi-geodesic. -/
theorem IsGeodesicSegmentFor.isQuasiGeodesicFor {d : α → α → ℝ} {S : Set α}
    (hm : IsMetricOn d S) {x y : α} (hx : x ∈ S) (hy : y ∈ S) {γ : ℝ → α}
    (hγ : IsGeodesicSegmentFor d S γ x y) :
    IsQuasiGeodesicFor d S 1 0 γ 0 (d x y) := by
  refine ⟨hm.nonneg hx hy, le_rfl, le_rfl, hγ.2.2.1, fun s hs t ht => ?_⟩
  rw [hγ.2.2.2 s hs t ht]
  simp

/-- Every geodesic metric space has approximate (indeed exact) midpoints. -/
theorem IsGeodesicFor.hasApproxMidpoints {d : α → α → ℝ} {S : Set α}
    (hg : IsGeodesicFor d S) : HasApproxMidpoints d S := by
  intro x hx y hy ε hε
  obtain ⟨γ, hγ⟩ := hg.2 x hx y hy
  have hd : 0 ≤ d x y := hg.1.nonneg hx hy
  have hm_mem : d x y / 2 ∈ Icc 0 (d x y) := ⟨by linarith, by linarith⟩
  refine ⟨γ (d x y / 2), hγ.2.2.1 _ hm_mem, ?_, ?_⟩
  · rw [hγ.dist_start hm_mem]
    linarith
  · rw [hγ.dist_end hm_mem]
    linarith

/-! ### `InducesTopologyOn` and `IsProperFor` -/

theorem InducesTopologyOn.hasBasis [TopologicalSpace α] {d : α → α → ℝ} {S : Set α}
    (h : InducesTopologyOn d S) {x : α} (hx : x ∈ S) :
    (𝓝[S] x).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | y ∈ S ∧ d x y < r}) :=
  h x hx

theorem inducesTopologyOn_iff [TopologicalSpace α] {d : α → α → ℝ} {S : Set α} :
    InducesTopologyOn d S ↔
      ∀ x ∈ S, (∀ r : ℝ, 0 < r → ∀ᶠ y in 𝓝[S] x, d x y < r) ∧
        (∀ V ∈ 𝓝[S] x, ∃ r : ℝ, 0 < r ∧ ∀ y ∈ S, d x y < r → y ∈ V) := by
  refine forall₂_congr fun x _ => ?_
  rw [Filter.hasBasis_iff]
  constructor
  · intro hb
    refine ⟨fun r hr => ?_, fun V hV => ?_⟩
    · have hmem : {y | y ∈ S ∧ d x y < r} ∈ 𝓝[S] x :=
        (hb _).mpr ⟨r, hr, Subset.rfl⟩
      exact Filter.mem_of_superset hmem fun _ hy => hy.2
    · obtain ⟨r, hr, hsub⟩ := (hb V).mp hV
      exact ⟨r, hr, fun y hyS hd => hsub ⟨hyS, hd⟩⟩
  · rintro ⟨hup, hlo⟩ V
    constructor
    · exact fun hV =>
        let ⟨r, hr, hsub⟩ := hlo V hV
        ⟨r, hr, fun y ⟨hyS, hd⟩ => hsub y hyS hd⟩
    · rintro ⟨r, hr, hsub⟩
      exact Filter.mem_of_superset (Filter.inter_mem self_mem_nhdsWithin (hup r hr)) hsub

theorem InducesTopologyOn.mono [TopologicalSpace α] {d : α → α → ℝ} {S T : Set α}
    (hTS : T ⊆ S) (h : InducesTopologyOn d S) : InducesTopologyOn d T := by
  rw [inducesTopologyOn_iff] at h ⊢
  intro x hxT
  obtain ⟨hup, hlo⟩ := h x (hTS hxT)
  refine ⟨fun r hr => nhdsWithin_mono x hTS (hup r hr), fun V hV => ?_⟩
  rw [mem_nhdsWithin] at hV
  obtain ⟨U, hU_open, hxU, hUT⟩ := hV
  have hUS : U ∩ S ∈ 𝓝[S] x := mem_nhdsWithin.mpr ⟨U, hU_open, hxU, Subset.rfl⟩
  obtain ⟨r, hr, hsub⟩ := hlo (U ∩ S) hUS
  exact ⟨r, hr, fun y hyT hd => hUT ⟨(hsub y (hTS hyT) hd).1, hyT⟩⟩

theorem inducesTopologyOn_dist [PseudoMetricSpace α] (S : Set α) :
    InducesTopologyOn dist S := by
  rw [inducesTopologyOn_iff]
  intro x _
  refine ⟨fun r hr => ?_, fun V hV => ?_⟩
  · refine mem_nhdsWithin_of_mem_nhds ?_
    filter_upwards [Metric.ball_mem_nhds x hr] with y hy
    rwa [Metric.mem_ball, dist_comm] at hy
  · obtain ⟨r, hr, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hV
    refine ⟨r, hr, fun y hyS hd => hsub ⟨?_, hyS⟩⟩
    rwa [Metric.mem_ball, dist_comm]

/-- Sufficient criterion for `InducesTopologyOn d S` on a pseudometric space: at each `x ∈ S`,
`d x y` is locally bounded above by `C * dist x y` and bounded below on `S` by
`c * min (dist x y) δ` (which holds automatically for any integrated distance whose gauge is
locally comparable to the norm around `x`, as well as under global bi-Lipschitz bounds). -/
theorem inducesTopologyOn_of_locallyBiLipschitz [PseudoMetricSpace α] {d : α → α → ℝ}
    {S : Set α}
    (hup : ∀ x ∈ S, ∃ δ > 0, ∃ C > 0, ∀ y ∈ S, dist x y < δ → d x y ≤ C * dist x y)
    (hlo : ∀ x ∈ S, ∃ δ > 0, ∃ c > 0, ∀ y ∈ S, c * min (dist x y) δ ≤ d x y) :
    InducesTopologyOn d S := by
  rw [inducesTopologyOn_iff]
  intro x hx
  obtain ⟨δ₁, hδ₁, C, hC, hC_bd⟩ := hup x hx
  obtain ⟨δ₂, hδ₂, c, hc, hc_bd⟩ := hlo x hx
  refine ⟨fun r hr => ?_, fun V hV => ?_⟩
  · set η := min δ₁ (r / C)
    have hη : 0 < η := lt_min hδ₁ (div_pos hr hC)
    refine Metric.mem_nhdsWithin_iff.mpr ⟨η, hη, fun y ⟨hy_ball, hyS⟩ => ?_⟩
    rw [Metric.mem_ball, dist_comm] at hy_ball
    calc d x y
        ≤ C * dist x y := hC_bd y hyS (hy_ball.trans_le (min_le_left _ _))
      _ < C * (r / C) := mul_lt_mul_of_pos_left (hy_ball.trans_le (min_le_right _ _)) hC
      _ = r := mul_div_cancel₀ r hC.ne'
  · obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhdsWithin_iff.mp hV
    set η := min ε δ₂
    have hη : 0 < η := lt_min hε hδ₂
    refine ⟨c * η, mul_pos hc hη, fun y hyS hd => hsub ⟨?_, hyS⟩⟩
    rw [Metric.mem_ball, dist_comm]
    have hmin_lt : min (dist x y) δ₂ < η :=
      lt_of_mul_lt_mul_left ((hc_bd y hyS).trans_lt hd) hc.le
    rcases le_total (dist x y) δ₂ with hle | hge
    · rw [min_eq_left hle] at hmin_lt
      exact hmin_lt.trans_le (min_le_left _ _)
    · rw [min_eq_right hge] at hmin_lt
      exact False.elim (not_lt_of_ge (min_le_right ε δ₂) hmin_lt)

theorem isProperFor_iff [TopologicalSpace α] {d : α → α → ℝ} {S : Set α} :
    IsProperFor d S ↔
      InducesTopologyOn d S ∧ ∀ x ∈ S, ∀ r : ℝ, IsCompact {y | y ∈ S ∧ d x y ≤ r} :=
  Iff.rfl

theorem IsProperFor.inducesTopologyOn [TopologicalSpace α] {d : α → α → ℝ} {S : Set α}
    (hp : IsProperFor d S) : InducesTopologyOn d S :=
  hp.1

theorem IsProperFor.isCompact_closedBall [TopologicalSpace α] {d : α → α → ℝ} {S : Set α}
    (hp : IsProperFor d S) {x : α} (hx : x ∈ S) (r : ℝ) :
    IsCompact {y | y ∈ S ∧ d x y ≤ r} :=
  hp.2 x hx r

theorem IsProperFor.mono_isClosed [TopologicalSpace α] {d : α → α → ℝ} {S T : Set α}
    (hT : IsClosed T) (hTS : T ⊆ S) (hp : IsProperFor d S) : IsProperFor d T := by
  refine ⟨hp.1.mono hTS, fun x hx r => ?_⟩
  have heq : {y | y ∈ T ∧ d x y ≤ r} = {y | y ∈ S ∧ d x y ≤ r} ∩ T := by
    ext y
    exact ⟨fun ⟨hyT, hd⟩ => ⟨⟨hTS hyT, hd⟩, hyT⟩, fun ⟨⟨_, hd⟩, hyT⟩ => ⟨hyT, hd⟩⟩
  rw [heq]
  exact (hp.2 x (hTS hx) r).inter_right hT

theorem IsProperFor.isCompact_of_isClosed_subset [TopologicalSpace α] {d : α → α → ℝ} {S K : Set α}
    (hp : IsProperFor d S) (hK : IsClosed K) (hKS : K ⊆ S) {x : α} (hx : x ∈ S)
    {r : ℝ} (hbdd : ∀ y ∈ K, d x y ≤ r) : IsCompact K :=
  (hp.2 x hx r).of_isClosed_subset hK fun y hy => ⟨hKS hy, hbdd y hy⟩

/-! ### `IsGromovHyperbolicFor` -/

theorem IsGromovHyperbolicFor.isGeodesicFor {d : α → α → ℝ} {S : Set α}
    (hG : IsGromovHyperbolicFor d S) : IsGeodesicFor d S := hG.1

theorem IsGromovHyperbolicFor.isMetricOn {d : α → α → ℝ} {S : Set α}
    (hG : IsGromovHyperbolicFor d S) : IsMetricOn d S := hG.1.1

/-- Thinness of the second side `γ₂` of a geodesic triangle, deduced by cyclic relabelling. -/
theorem IsGromovHyperbolicFor.thin_side₂ {d : α → α → ℝ} {S : Set α}
    (hG : IsGromovHyperbolicFor d S) :
    ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ γ₁ γ₂ γ₃ : ℝ → α,
        IsGeodesicSegmentFor d S γ₁ x y → IsGeodesicSegmentFor d S γ₂ y z →
        IsGeodesicSegmentFor d S γ₃ z x →
        ∀ t ∈ Icc 0 (d y z),
          (∃ s ∈ Icc 0 (d z x), d (γ₂ t) (γ₃ s) ≤ δ₀) ∨
          (∃ s ∈ Icc 0 (d x y), d (γ₂ t) (γ₁ s) ≤ δ₀) := by
  obtain ⟨δ₀, hδ₀, hthin⟩ := hG.2
  exact ⟨δ₀, hδ₀, fun x hx y hy z hz γ₁ γ₂ γ₃ h₁ h₂ h₃ => hthin y hy z hz x hx γ₂ γ₃ γ₁ h₂ h₃ h₁⟩

/-- Thinness of the third side `γ₃` of a geodesic triangle, deduced by cyclic relabelling. -/
theorem IsGromovHyperbolicFor.thin_side₃ {d : α → α → ℝ} {S : Set α}
    (hG : IsGromovHyperbolicFor d S) :
    ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧
      ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ γ₁ γ₂ γ₃ : ℝ → α,
        IsGeodesicSegmentFor d S γ₁ x y → IsGeodesicSegmentFor d S γ₂ y z →
        IsGeodesicSegmentFor d S γ₃ z x →
        ∀ t ∈ Icc 0 (d z x),
          (∃ s ∈ Icc 0 (d x y), d (γ₃ t) (γ₁ s) ≤ δ₀) ∨
          (∃ s ∈ Icc 0 (d y z), d (γ₃ t) (γ₂ s) ≤ δ₀) := by
  obtain ⟨δ₀, hδ₀, hthin⟩ := hG.2
  exact ⟨δ₀, hδ₀, fun x hx y hy z hz γ₁ γ₂ γ₃ h₁ h₂ h₃ => hthin z hz x hx y hy γ₃ γ₁ γ₂ h₃ h₁ h₂⟩

/-! ### `BiLipschitzEquivOn` -/

theorem BiLipschitzEquivOn.refl (d : α → α → ℝ) (S : Set α) : BiLipschitzEquivOn d d S :=
  ⟨1, le_rfl, fun _ _ _ _ => ⟨by simp, by simp⟩⟩

theorem BiLipschitzEquivOn.symm {d₁ d₂ : α → α → ℝ} {S : Set α}
    (h : BiLipschitzEquivOn d₁ d₂ S) : BiLipschitzEquivOn d₂ d₁ S := by
  obtain ⟨L, hL, hbd⟩ := h
  exact ⟨L, hL, fun x hx y hy => (hbd x hx y hy).symm⟩

theorem BiLipschitzEquivOn.trans {d₁ d₂ d₃ : α → α → ℝ} {S : Set α}
    (h₁₂ : BiLipschitzEquivOn d₁ d₂ S) (h₂₃ : BiLipschitzEquivOn d₂ d₃ S) :
    BiLipschitzEquivOn d₁ d₃ S := by
  obtain ⟨L₁, hL₁, hb₁⟩ := h₁₂
  obtain ⟨L₂, hL₂, hb₂⟩ := h₂₃
  refine ⟨L₁ * L₂, one_le_mul_of_one_le_of_one_le hL₁ hL₂, fun x hx y hy => ?_⟩
  obtain ⟨h21, h12⟩ := hb₁ x hx y hy
  obtain ⟨h32, h23⟩ := hb₂ x hx y hy
  have hL₁_nn : 0 ≤ L₁ := zero_le_one.trans hL₁
  have hL₂_nn : 0 ≤ L₂ := zero_le_one.trans hL₂
  refine ⟨?_, ?_⟩
  · calc d₃ x y ≤ L₂ * d₂ x y := h32
      _ ≤ L₂ * (L₁ * d₁ x y) := mul_le_mul_of_nonneg_left h21 hL₂_nn
      _ = (L₁ * L₂) * d₁ x y := by ring
  · calc d₁ x y ≤ L₁ * d₂ x y := h12
      _ ≤ L₁ * (L₂ * d₃ x y) := mul_le_mul_of_nonneg_left h23 hL₁_nn
      _ = (L₁ * L₂) * d₃ x y := by ring

theorem BiLipschitzEquivOn.inducesTopologyOn [TopologicalSpace α] {d₁ d₂ : α → α → ℝ}
    {S : Set α} (hbi : BiLipschitzEquivOn d₁ d₂ S) (h₁ : InducesTopologyOn d₁ S) :
    InducesTopologyOn d₂ S := by
  obtain ⟨L, hL, hbd⟩ := hbi
  have hL_pos : 0 < L := zero_lt_one.trans_le hL
  rw [inducesTopologyOn_iff] at h₁ ⊢
  intro x hx
  obtain ⟨hup, hlo⟩ := h₁ x hx
  refine ⟨fun r hr => ?_, fun V hV => ?_⟩
  · filter_upwards [self_mem_nhdsWithin, hup (r / L) (div_pos hr hL_pos)] with y hyS hd₁
    calc d₂ x y ≤ L * d₁ x y := (hbd x hx y hyS).1
      _ < L * (r / L) := mul_lt_mul_of_pos_left hd₁ hL_pos
      _ = r := mul_div_cancel₀ r hL_pos.ne'
  · obtain ⟨r, hr, hsub⟩ := hlo V hV
    refine ⟨r / L, div_pos hr hL_pos, fun y hyS hd₂ => hsub y hyS ?_⟩
    calc d₁ x y ≤ L * d₂ x y := (hbd x hx y hyS).2
      _ < L * (r / L) := mul_lt_mul_of_pos_left hd₂ hL_pos
      _ = r := mul_div_cancel₀ r hL_pos.ne'

/-- Properness transfers across bi-Lipschitz equivalent metrics on `S`. -/
theorem IsProperFor.of_biLipschitzEquivOn [TopologicalSpace α] {d₁ d₂ : α → α → ℝ}
    {S : Set α} (hbi : BiLipschitzEquivOn d₁ d₂ S) (hm₂ : IsMetricOn d₂ S)
    (hp₁ : IsProperFor d₁ S) : IsProperFor d₂ S := by
  have htop₂ : InducesTopologyOn d₂ S := hbi.inducesTopologyOn hp₁.1
  refine ⟨htop₂, fun x hx r => ?_⟩
  obtain ⟨L, hL, hbd⟩ := hbi
  set B₂ := {y | y ∈ S ∧ d₂ x y ≤ r}
  set B₁ := {y | y ∈ S ∧ d₁ x y ≤ L * r}
  have hsub : B₂ ⊆ B₁ := fun y ⟨hyS, hd₂⟩ =>
    ⟨hyS, (hbd x hx y hyS).2.trans (mul_le_mul_of_nonneg_left hd₂ (zero_le_one.trans hL))⟩
  have heq : B₂ = B₁ ∩ closure B₂ := by
    ext z
    refine ⟨fun hz => ⟨hsub hz, subset_closure hz⟩, fun ⟨hzB₁, hzcl⟩ => ?_⟩
    have hzS : z ∈ S := hzB₁.1
    refine ⟨hzS, ?_⟩
    by_contra hgt
    push Not at hgt
    have hε : 0 < d₂ x z - r := sub_pos.mpr hgt
    have hnhds : {y | y ∈ S ∧ d₂ z y < d₂ x z - r} ∈ 𝓝[S] z :=
      Filter.inter_mem self_mem_nhdsWithin ((inducesTopologyOn_iff.mp htop₂ z hzS).1 _ hε)
    obtain ⟨U, hU_open, hzU, hUS⟩ := mem_nhdsWithin.mp hnhds
    obtain ⟨y, hyU, hyB₂⟩ := mem_closure_iff.mp hzcl U hU_open hzU
    have hd_zy : d₂ z y < d₂ x z - r := (hUS ⟨hyU, hyB₂.1⟩).2
    have htri : d₂ x z ≤ d₂ x y + d₂ z y := by
      rw [hm₂.symm hzS hyB₂.1]
      exact hm₂.triangle hx hyB₂.1 hzS
    linarith [hyB₂.2]
  rw [heq]
  exact (hp₁.2 x hx (L * r)).inter_right isClosed_closure

/-- Asymmetric two-sided bounds `c₁ * d₁ ≤ d₂ ≤ c₂ * d₁` (`0 < c₁, c₂`) on nonnegative distances
give `BiLipschitzEquivOn d₁ d₂ S`. -/
theorem biLipschitzEquivOn_of_bounds {d₁ d₂ : α → α → ℝ} {S : Set α}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hd₁ : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ d₁ x y)
    (hd₂ : ∀ x ∈ S, ∀ y ∈ S, 0 ≤ d₂ x y)
    (hlo : ∀ x ∈ S, ∀ y ∈ S, c₁ * d₁ x y ≤ d₂ x y)
    (hhi : ∀ x ∈ S, ∀ y ∈ S, d₂ x y ≤ c₂ * d₁ x y) :
    BiLipschitzEquivOn d₁ d₂ S := by
  refine ⟨max 1 (max c₂ c₁⁻¹), le_max_left _ _, fun x hx y hy => ⟨?_, ?_⟩⟩
  · calc d₂ x y ≤ c₂ * d₁ x y := hhi x hx y hy
      _ ≤ max 1 (max c₂ c₁⁻¹) * d₁ x y :=
          mul_le_mul_of_nonneg_right ((le_max_left c₂ c₁⁻¹).trans (le_max_right 1 _)) (hd₁ x hx y hy)
  · have h1 : d₁ x y ≤ c₁⁻¹ * d₂ x y := by
      have := mul_le_mul_of_nonneg_left (hlo x hx y hy) (inv_pos.mpr hc₁).le
      rwa [inv_mul_cancel_left₀ hc₁.ne'] at this
    calc d₁ x y ≤ c₁⁻¹ * d₂ x y := h1
      _ ≤ max 1 (max c₂ c₁⁻¹) * d₂ x y :=
          mul_le_mul_of_nonneg_right ((le_max_right c₂ c₁⁻¹).trans (le_max_right 1 _)) (hd₂ x hx y hy)

/-! ### `IsQuasiGeodesicFor` and `IsQuasiGeodesicQuadFor` -/

theorem IsQuasiGeodesicFor.mono_params {d : α → α → ℝ} {S : Set α} {L L' C C' : ℝ}
    {γ : ℝ → α} {a b : ℝ} (h : IsQuasiGeodesicFor d S L C γ a b)
    (hL : L ≤ L') (hC : C ≤ C') :
    IsQuasiGeodesicFor d S L' C' γ a b := by
  obtain ⟨hab, h1L, h0C, himg, hbd⟩ := h
  have hL_pos : 0 < L := zero_lt_one.trans_le h1L
  refine ⟨hab, h1L.trans hL, h0C.trans hC, himg, fun s hs t ht => ?_⟩
  obtain ⟨hlo, hhi⟩ := hbd s hs t ht
  have hinv : L'⁻¹ ≤ L⁻¹ := inv_anti₀ hL_pos hL
  refine ⟨?_, ?_⟩
  · calc L'⁻¹ * |s - t| - C'
        ≤ L⁻¹ * |s - t| - C' := sub_le_sub_right (mul_le_mul_of_nonneg_right hinv (abs_nonneg _)) _
      _ ≤ L⁻¹ * |s - t| - C := sub_le_sub_left hC _
      _ ≤ d (γ s) (γ t) := hlo
  · calc d (γ s) (γ t) ≤ L * |s - t| + C := hhi
      _ ≤ L' * |s - t| + C' := add_le_add (mul_le_mul_of_nonneg_right hL (abs_nonneg _)) hC

theorem IsQuasiGeodesicFor.subinterval {d : α → α → ℝ} {S : Set α} {L C : ℝ}
    {γ : ℝ → α} {a b a' b' : ℝ} (h : IsQuasiGeodesicFor d S L C γ a b)
    (ha : a ≤ a') (hab' : a' ≤ b') (hb : b' ≤ b) :
    IsQuasiGeodesicFor d S L C γ a' b' := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact ⟨hab', h.2.1, h.2.2.1, fun t ht => h.2.2.2.1 t (hsub ht),
    fun s hs t ht => h.2.2.2.2 s (hsub hs) t (hsub ht)⟩

theorem IsQuasiGeodesicFor.reverse {d : α → α → ℝ} {S : Set α} {L C : ℝ}
    {γ : ℝ → α} {a b : ℝ} (h : IsQuasiGeodesicFor d S L C γ a b) :
    IsQuasiGeodesicFor d S L C (fun t => γ (a + b - t)) a b := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_, ?_⟩
  · intro t ht
    exact h.2.2.2.1 (a + b - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  · intro s hs t ht
    have hs' : a + b - s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1]⟩
    have ht' : a + b - t ∈ Icc a b := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have habs : |(a + b - s) - (a + b - t)| = |s - t| := by
      have : (a + b - s) - (a + b - t) = -(s - t) := by ring
      rw [this, abs_neg]
    have hbd := h.2.2.2.2 (a + b - s) hs' (a + b - t) ht'
    rwa [habs] at hbd

/-- Cyclic rotation of the sides of a quasi-geodesic quadrilateral. -/
theorem IsQuasiGeodesicQuadFor.rot {d : α → α → ℝ} {S : Set α} {L C : ℝ}
    {γ₁ γ₂ γ₃ γ₄ : ℝ → α} {a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ}
    (hq : IsQuasiGeodesicQuadFor d S L C γ₁ γ₂ γ₃ γ₄ a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄) :
    IsQuasiGeodesicQuadFor d S L C γ₂ γ₃ γ₄ γ₁ a₂ b₂ a₃ b₃ a₄ b₄ a₁ b₁ := by
  rcases hq with ⟨h₁, h₂, h₃, h₄, e₁, e₂, e₃, e₄⟩
  exact ⟨h₂, h₃, h₄, h₁, e₂, e₃, e₄, e₁⟩

/-! ### `gromovProductAt` -/

theorem gromovProductAt_symm {d : α → α → ℝ} {o x y : α} (hsymm : d x y = d y x) :
    gromovProductAt d o x y = gromovProductAt d o y x := by
  unfold gromovProductAt
  rw [hsymm]
  ring

theorem gromovProductAt_self {d : α → α → ℝ} (o : α) {x : α} (hx : d x x = 0) :
    gromovProductAt d o x x = d o x := by
  unfold gromovProductAt
  rw [hx]
  ring

theorem gromovProductAt_nonneg {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S)
    {o x y : α} (ho : o ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    0 ≤ gromovProductAt d o x y := by
  unfold gromovProductAt
  have htri : d x y ≤ d x o + d o y := hm.triangle hx ho hy
  rw [hm.symm hx ho] at htri
  linarith

theorem gromovProductAt_le_min {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S)
    {o x y : α} (ho : o ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    gromovProductAt d o x y ≤ min (d o x) (d o y) := by
  unfold gromovProductAt
  refine le_min ?_ ?_
  · have htri : d o y ≤ d o x + d x y := hm.triangle ho hx hy
    linarith
  · have htri : d o x ≤ d o y + d y x := hm.triangle ho hy hx
    rw [hm.symm hy hx] at htri
    linarith

theorem abs_gromovProductAt_sub_le_basepoint {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S)
    {o₁ o₂ x y : α} (ho₁ : o₁ ∈ S) (ho₂ : o₂ ∈ S) (hx : x ∈ S) (hy : y ∈ S) :
    |gromovProductAt d o₁ x y - gromovProductAt d o₂ x y| ≤ d o₁ o₂ := by
  have heq : gromovProductAt d o₁ x y - gromovProductAt d o₂ x y =
      ((d o₁ x - d o₂ x) + (d o₁ y - d o₂ y)) / 2 := by
    unfold gromovProductAt
    ring
  rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hx_bd := hm.abs_sub_le ho₁ ho₂ hx
  have hy_bd := hm.abs_sub_le ho₁ ho₂ hy
  have hsum := (abs_add_le (d o₁ x - d o₂ x) (d o₁ y - d o₂ y)).trans (add_le_add hx_bd hy_bd)
  linarith

end SubsetMetricAPI

/-! ## 3. Admissible curves, `gaugeLength`, and `integratedDist` -/

section IntegratedAPI

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Extended-real companion to `integratedDist`, avoiding `.toReal` truncation until the end. -/
noncomputable def integratedEdist (Ω : Set E) (F : E → E → ℝ) (x y : E) : ℝ≥0∞ :=
  ⨅ (σ : ℝ → E) (_ : IsAdmissibleCurve Ω x y σ), gaugeLength F σ

theorem integratedDist_eq_toReal (Ω : Set E) (F : E → E → ℝ) (x y : E) :
    integratedDist Ω F x y = (integratedEdist Ω F x y).toReal := rfl

/-- `integratedDist` is nonnegative for all sets, gauges, and points. -/
theorem integratedDist_nonneg (Ω : Set E) (F : E → E → ℝ) (x y : E) :
    0 ≤ integratedDist Ω F x y :=
  ENNReal.toReal_nonneg

theorem integratedEdist_le_gaugeLength {Ω : Set E} {F : E → E → ℝ} {x y : E} {σ : ℝ → E}
    (hσ : IsAdmissibleCurve Ω x y σ) :
    integratedEdist Ω F x y ≤ gaugeLength F σ :=
  iInf₂_le σ hσ

/-- Upper-bound introduction rule for `integratedDist` from a single admissible curve. -/
theorem integratedDist_le_of_isAdmissibleCurve {Ω : Set E} {F : E → E → ℝ} {x y : E}
    {σ : ℝ → E} (hσ : IsAdmissibleCurve Ω x y σ) {M : ℝ} (hM : 0 ≤ M)
    (hlen : gaugeLength F σ ≤ ENNReal.ofReal M) :
    integratedDist Ω F x y ≤ M := by
  rw [integratedDist_eq_toReal, ← ENNReal.toReal_ofReal hM]
  exact ENNReal.toReal_mono ENNReal.ofReal_ne_top
    ((integratedEdist_le_gaugeLength hσ).trans hlen)

/-- Lower-bound introduction rule for `integratedDist`: if at least one admissible curve has
finite `F`-length and every admissible curve has `F`-length at least `ofReal m`, then
`m ≤ integratedDist Ω F x y`. -/
theorem le_integratedDist_of_forall {Ω : Set E} {F : E → E → ℝ} {x y : E} {m : ℝ}
    (hex : ∃ σ, IsAdmissibleCurve Ω x y σ ∧ gaugeLength F σ ≠ ⊤)
    (h : ∀ σ, IsAdmissibleCurve Ω x y σ → ENNReal.ofReal m ≤ gaugeLength F σ) :
    m ≤ integratedDist Ω F x y := by
  rcases le_or_gt m 0 with hm | hm
  · exact hm.trans (integratedDist_nonneg Ω F x y)
  · obtain ⟨σ₀, hσ₀, hfin⟩ := hex
    have hne_top : integratedEdist Ω F x y ≠ ⊤ :=
      ne_top_of_le_ne_top hfin (integratedEdist_le_gaugeLength hσ₀)
    rw [integratedDist_eq_toReal, ← ENNReal.toReal_ofReal hm.le]
    exact ENNReal.toReal_mono hne_top (le_iInf₂ h)

/-! ### Constant curve, clamping, and linear segments -/

omit [NormedSpace ℝ E] in
/-- The constant curve at `x ∈ Ω` is admissible from `x` to `x`. -/
theorem IsAdmissibleCurve.const {Ω : Set E} {x : E} (hx : x ∈ Ω) :
    IsAdmissibleCurve Ω x x (fun _ => x) :=
  ⟨⟨0, LipschitzWith.const' x⟩, rfl, rfl, fun _ _ => hx⟩

theorem gaugeLength_const_eq_zero {F : E → E → ℝ} {x : E} (hF0 : F x 0 ≤ 0) :
    gaugeLength F (fun _ => x) = 0 := by
  unfold gaugeLength
  have h0 : (fun t : ℝ => ENNReal.ofReal (F x (deriv (fun _ : ℝ => x) t))) = fun _ => 0 := by
    ext t
    rw [deriv_const t x, ENNReal.ofReal_eq_zero]
    exact hF0
  rw [h0]
  simp

/-- Self-distance is `0` at every `x ∈ Ω` whenever `F x 0 ≤ 0`. -/
theorem integratedDist_self {Ω : Set E} {F : E → E → ℝ} {x : E}
    (hx : x ∈ Ω) (hF0 : F x 0 ≤ 0) :
    integratedDist Ω F x x = 0 := by
  refine le_antisymm ?_ (integratedDist_nonneg Ω F x x)
  refine integratedDist_le_of_isAdmissibleCurve (IsAdmissibleCurve.const hx) le_rfl ?_
  simp [gaugeLength_const_eq_zero hF0]

/-- Clamping `ℝ` onto `[0, 1]`. -/
def clampUnit (t : ℝ) : ℝ := max 0 (min t 1)

theorem lipschitzWith_clampUnit : LipschitzWith 1 clampUnit := by
  unfold clampUnit
  simpa using (LipschitzWith.id.min (LipschitzWith.const 1)).const_max 0

theorem clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

@[simp]
theorem clampUnit_eq_self {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : clampUnit t = t := by
  unfold clampUnit
  rw [min_eq_left ht.2, max_eq_right ht.1]

omit [NormedSpace ℝ E] in
/-- Any curve `σ` that is Lipschitz on `[0, 1]` becomes globally admissible after precomposing
with `clampUnit`, without changing `gaugeLength`. -/
theorem isAdmissibleCurve_comp_clampUnit {Ω : Set E} {x y : E} {σ : ℝ → E} {K : ℝ≥0}
    (hlip : LipschitzOnWith K σ (Icc 0 1)) (h0 : σ 0 = x) (h1 : σ 1 = y)
    (hmem : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω) :
    IsAdmissibleCurve Ω x y (fun t => σ (clampUnit t)) := by
  refine ⟨⟨K, ?_⟩, ?_, ?_, fun t _ => hmem _ (clampUnit_mem_Icc t)⟩
  · intro s t
    calc edist (σ (clampUnit s)) (σ (clampUnit t))
        ≤ K * edist (clampUnit s) (clampUnit t) :=
          hlip (clampUnit_mem_Icc s) (clampUnit_mem_Icc t)
      _ ≤ K * (1 * edist s t) := by gcongr; exact lipschitzWith_clampUnit s t
      _ = K * edist s t := by rw [one_mul]
  · simp [clampUnit, h0]
  · simp [clampUnit, h1]

theorem gaugeLength_comp_clampUnit (F : E → E → ℝ) (σ : ℝ → E) :
    gaugeLength F (fun t => σ (clampUnit t)) = gaugeLength F σ := by
  unfold gaugeLength
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun t ht => ?_))
  have heq : (fun s => σ (clampUnit s)) =ᶠ[𝓝 t] σ := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact congrArg σ (clampUnit_eq_self ⟨hs.1.le, hs.2.le⟩)
  dsimp only
  rw [clampUnit_eq_self ⟨ht.1.le, ht.2.le⟩, heq.deriv_eq]

/-- Clamped affine segment from `x` to `y`. -/
def segmentCurve (x y : E) (t : ℝ) : E := x + clampUnit t • (y - x)

theorem isAdmissibleCurve_segmentCurve {Ω : Set E} {x y : E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω) :
    IsAdmissibleCurve Ω x y (segmentCurve x y) := by
  let K : ℝ≥0 := ⟨‖y - x‖, norm_nonneg _⟩
  refine ⟨⟨K, ?_⟩, ?_, ?_, fun t _ => hseg _ (clampUnit_mem_Icc t)⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    intro s t
    have hclamp := (lipschitzWith_iff_dist_le_mul.mp lipschitzWith_clampUnit) s t
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at hclamp
    simp only [segmentCurve, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs, K]
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hclamp (norm_nonneg _)
  · simp [segmentCurve, clampUnit]
  · simp [segmentCurve, clampUnit]

theorem gaugeLength_segmentCurve_le {F : E → E → ℝ} {x y : E} {M : ℝ}
    (hM : ∀ t ∈ Ioo (0 : ℝ) 1, F (x + t • (y - x)) (y - x) ≤ M) :
    gaugeLength F (segmentCurve x y) ≤ ENNReal.ofReal M := by
  unfold gaugeLength
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
      ENNReal.ofReal (F (segmentCurve x y t) (deriv (segmentCurve x y) t)) ≤
        ENNReal.ofReal M := by
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht => ?_
    have heq : segmentCurve x y =ᶠ[𝓝 t] fun s : ℝ => x + s • (y - x) := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      simp [segmentCurve, clampUnit_eq_self ⟨hs.1.le, hs.2.le⟩]
    have hderiv : deriv (segmentCurve x y) t = y - x := by
      rw [heq.deriv_eq]
      have hd : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) t := by
        simpa using ((hasDerivAt_id t).smul_const (y - x)).const_add x
      exact hd.deriv
    simp only [segmentCurve, clampUnit_eq_self ⟨ht.1.le, ht.2.le⟩, hderiv]
    exact ENNReal.ofReal_le_ofReal (hM t ht)
  calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (F (segmentCurve x y t) (deriv (segmentCurve x y) t))
      ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal M := lintegral_mono_ae hae
    _ = ENNReal.ofReal M := by simp [Real.volume_Ioo]

/-- Upper bound on `integratedDist` along a straight line segment contained in `Ω`. -/
theorem integratedDist_le_of_segment {Ω : Set E} {F : E → E → ℝ} {x y : E}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω)
    {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ t ∈ Ioo (0 : ℝ) 1, F (x + t • (y - x)) (y - x) ≤ M) :
    integratedDist Ω F x y ≤ M :=
  integratedDist_le_of_isAdmissibleCurve (isAdmissibleCurve_segmentCurve hseg) hM0
    (gaugeLength_segmentCurve_le hM)

/-- On a convex set `Ω` (such as a ball) where `F z v ≤ C * ‖v‖`, `integratedDist` is at most
`C * ‖y - x‖`. -/
theorem integratedDist_le_mul_norm_of_convex {Ω : Set E} (hconv : Convex ℝ Ω)
    {F : E → E → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : ∀ z ∈ Ω, ∀ v : E, F z v ≤ C * ‖v‖)
    {x y : E} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    integratedDist Ω F x y ≤ C * ‖y - x‖ := by
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := by
    intro t ht
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    exact hconv hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  exact integratedDist_le_of_segment hseg (mul_nonneg hC (norm_nonneg _))
    fun t ht => hF _ (hseg t ⟨ht.1.le, ht.2.le⟩) (y - x)

/-! ### Monotonicity in the gauge, anti-monotonicity in the set, and scaling -/

/-- Monotonicity of `gaugeLength` in the gauge along a curve in `Ω`. -/
theorem gaugeLength_mono_on {Ω : Set E} {F₁ F₂ : E → E → ℝ} {σ : ℝ → E}
    (hσ : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω)
    (hF : ∀ z ∈ Ω, ∀ v : E, F₁ z v ≤ F₂ z v) :
    gaugeLength F₁ σ ≤ gaugeLength F₂ σ := by
  unfold gaugeLength
  refine lintegral_mono_ae ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  exact Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal (hF (σ t) (hσ t ht) (deriv σ t))

theorem integratedEdist_mono {Ω : Set E} {F₁ F₂ : E → E → ℝ}
    (hF : ∀ z ∈ Ω, ∀ v : E, F₁ z v ≤ F₂ z v) (x y : E) :
    integratedEdist Ω F₁ x y ≤ integratedEdist Ω F₂ x y :=
  le_iInf₂ fun _ hσ => (integratedEdist_le_gaugeLength hσ).trans (gaugeLength_mono_on hσ.2.2.2 hF)

/-- Monotonicity of `integratedDist` in the gauge, assuming at least one admissible curve has
finite `F₂`-length (excluding the `⊤.toReal = 0` junk value on the right-hand side). -/
theorem integratedDist_mono {Ω : Set E} {F₁ F₂ : E → E → ℝ}
    (hF : ∀ z ∈ Ω, ∀ v : E, F₁ z v ≤ F₂ z v) {x y : E}
    (hex : ∃ σ, IsAdmissibleCurve Ω x y σ ∧ gaugeLength F₂ σ ≠ ⊤) :
    integratedDist Ω F₁ x y ≤ integratedDist Ω F₂ x y := by
  obtain ⟨σ₀, hσ₀, hfin⟩ := hex
  have hne_top : integratedEdist Ω F₂ x y ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (integratedEdist_le_gaugeLength hσ₀)
  exact ENNReal.toReal_mono hne_top (integratedEdist_mono hF x y)

theorem integratedEdist_anti_set {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂) (F : E → E → ℝ) (x y : E) :
    integratedEdist Ω₂ F x y ≤ integratedEdist Ω₁ F x y :=
  le_iInf₂ fun _ hσ =>
    integratedEdist_le_gaugeLength ⟨hσ.1, hσ.2.1, hσ.2.2.1, fun t ht => hsub (hσ.2.2.2 t ht)⟩

/-- Anti-monotonicity of `integratedDist` in the domain `Ω` (larger domains admit more curves),
assuming an admissible curve in `Ω₁` has finite `F`-length. -/
theorem integratedDist_anti_set {Ω₁ Ω₂ : Set E} (hsub : Ω₁ ⊆ Ω₂) {F : E → E → ℝ} {x y : E}
    (hex : ∃ σ, IsAdmissibleCurve Ω₁ x y σ ∧ gaugeLength F σ ≠ ⊤) :
    integratedDist Ω₂ F x y ≤ integratedDist Ω₁ F x y := by
  obtain ⟨σ₀, hσ₀, hfin⟩ := hex
  have hne_top : integratedEdist Ω₁ F x y ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (integratedEdist_le_gaugeLength hσ₀)
  exact ENNReal.toReal_mono hne_top (integratedEdist_anti_set hsub F x y)

/-- Nonnegative scalar multiplication of a gauge pulls out of `gaugeLength`. -/
theorem gaugeLength_const_mul {c : ℝ} (hc : 0 ≤ c) (F : E → E → ℝ) (σ : ℝ → E) :
    gaugeLength (fun z v => c * F z v) σ = ENNReal.ofReal c * gaugeLength F σ := by
  unfold gaugeLength
  simp_rw [ENNReal.ofReal_mul hc]
  exact lintegral_const_mul' (ENNReal.ofReal c) _ ENNReal.ofReal_ne_top

/-- Nonnegative scalar multiplication of a gauge pulls out of `integratedDist` unconditionally. -/
theorem integratedDist_const_mul {c : ℝ} (hc : 0 ≤ c) (Ω : Set E) (F : E → E → ℝ) (x y : E) :
    integratedDist Ω (fun z v => c * F z v) x y = c * integratedDist Ω F x y := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · simp only [zero_mul]
    by_cases hex : ∃ σ, IsAdmissibleCurve Ω x y σ
    · obtain ⟨σ, hσ⟩ := hex
      have h0 : integratedEdist Ω (fun _ _ => (0 : ℝ)) x y = 0 :=
        le_antisymm ((integratedEdist_le_gaugeLength hσ).trans (by simp [gaugeLength])) zero_le
      simp [integratedDist_eq_toReal, h0]
    · have htop : integratedEdist Ω (fun _ _ => (0 : ℝ)) x y = ⊤ := by
        unfold integratedEdist
        refine le_antisymm le_top (le_iInf₂ fun σ hσ => False.elim (hex ⟨σ, hσ⟩))
      simp [integratedDist_eq_toReal, htop]
  · simp only [integratedDist_eq_toReal, integratedEdist, gaugeLength_const_mul hc]
    let a : ℝ≥0∞ := ENNReal.ofReal c
    have ha0 : a ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    have hatop : a ≠ ⊤ := ENNReal.ofReal_ne_top
    have hpull : (⨅ (σ : ℝ → E) (_ : IsAdmissibleCurve Ω x y σ), a * gaugeLength F σ) =
        a * ⨅ (σ : ℝ → E) (_ : IsAdmissibleCurve Ω x y σ), gaugeLength F σ := by
      refine le_antisymm ?_ (le_iInf₂ fun σ hσ => by gcongr; exact iInf₂_le σ hσ)
      let L : ℝ≥0∞ := ⨅ (σ : ℝ → E) (_ : IsAdmissibleCurve Ω x y σ), a * gaugeLength F σ
      have hinv : a⁻¹ * L ≤ ⨅ (σ : ℝ → E) (_ : IsAdmissibleCurve Ω x y σ), gaugeLength F σ := by
        refine le_iInf₂ fun σ hσ => ?_
        calc a⁻¹ * L ≤ a⁻¹ * (a * gaugeLength F σ) := by gcongr; exact iInf₂_le σ hσ
          _ = (a⁻¹ * a) * gaugeLength F σ := (mul_assoc _ _ _).symm
          _ = gaugeLength F σ := by rw [ENNReal.inv_mul_cancel ha0 hatop, one_mul]
      calc L = (a * a⁻¹) * L := by rw [ENNReal.mul_inv_cancel ha0 hatop, one_mul]
        _ = a * (a⁻¹ * L) := mul_assoc _ _ _
        _ ≤ a * ⨅ (σ : ℝ → E) (_ : IsAdmissibleCurve Ω x y σ), gaugeLength F σ := by gcongr
    rw [hpull, ENNReal.toReal_mul, ENNReal.toReal_ofReal hc]

/-- Pointwise bi-Lipschitz equivalence of gauges on `Ω` implies `BiLipschitzEquivOn` of their
integrated distances on `Ω`. -/
theorem biLipschitzEquivOn_integratedDist {Ω : Set E} {F₁ F₂ : E → E → ℝ} {L : ℝ} (hL : 1 ≤ L)
    (hF : ∀ z ∈ Ω, ∀ v : E, F₂ z v ≤ L * F₁ z v ∧ F₁ z v ≤ L * F₂ z v) :
    BiLipschitzEquivOn (integratedDist Ω F₁) (integratedDist Ω F₂) Ω := by
  have hL_nn : 0 ≤ L := zero_le_one.trans hL
  refine ⟨L, hL, fun x _ y _ => ?_⟩
  by_cases htop : integratedEdist Ω F₁ x y = ⊤
  · have htop₂ : integratedEdist Ω F₂ x y = ⊤ := by
      have hle : integratedEdist Ω F₁ x y ≤
          integratedEdist Ω (fun z v => L * F₂ z v) x y :=
        integratedEdist_mono (fun z hz v => (hF z hz v).2) x y
      rw [htop] at hle
      have htop_L : integratedEdist Ω (fun z v => L * F₂ z v) x y = ⊤ := top_unique hle
      by_contra hne₂
      obtain ⟨σ₂, hσ₂, hfin₂⟩ : ∃ σ, IsAdmissibleCurve Ω x y σ ∧ gaugeLength F₂ σ ≠ ⊤ := by
        by_contra hall
        push Not at hall
        exact hne₂ (top_unique (le_iInf₂ fun σ hσ => (hall σ hσ).symm ▸ le_rfl))
      have hle₂ : integratedEdist Ω (fun z v => L * F₂ z v) x y ≤
          ENNReal.ofReal L * gaugeLength F₂ σ₂ := by
        rw [← gaugeLength_const_mul hL_nn]
        exact integratedEdist_le_gaugeLength hσ₂
      have hlt : ENNReal.ofReal L * gaugeLength F₂ σ₂ < ⊤ :=
        ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hfin₂)
      exact hlt.ne (top_unique (htop_L ▸ hle₂))
    simp [integratedDist_eq_toReal, htop, htop₂]
  · obtain ⟨σ₁, hσ₁, hfin₁⟩ : ∃ σ, IsAdmissibleCurve Ω x y σ ∧ gaugeLength F₁ σ ≠ ⊤ := by
      by_contra hall
      push Not at hall
      apply htop
      exact le_antisymm le_top (le_iInf₂ fun σ hσ => hall σ hσ ▸ le_rfl)
    have hfin_L₁ : gaugeLength (fun z v => L * F₁ z v) σ₁ ≠ ⊤ := by
      rw [gaugeLength_const_mul hL_nn]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₁
    have hfin₂ : gaugeLength F₂ σ₁ ≠ ⊤ :=
      ne_top_of_le_ne_top hfin_L₁ (gaugeLength_mono_on hσ₁.2.2.2 fun z hz v => (hF z hz v).1)
    have hfin_L₂ : gaugeLength (fun z v => L * F₂ z v) σ₁ ≠ ⊤ := by
      rw [gaugeLength_const_mul hL_nn]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₂
    refine ⟨?_, ?_⟩
    · calc integratedDist Ω F₂ x y
          ≤ integratedDist Ω (fun z v => L * F₁ z v) x y :=
            integratedDist_mono (fun z hz v => (hF z hz v).1) ⟨σ₁, hσ₁, hfin_L₁⟩
        _ = L * integratedDist Ω F₁ x y := integratedDist_const_mul hL_nn Ω F₁ x y
    · calc integratedDist Ω F₁ x y
          ≤ integratedDist Ω (fun z v => L * F₂ z v) x y :=
            integratedDist_mono (fun z hz v => (hF z hz v).2) ⟨σ₁, hσ₁, hfin_L₂⟩
        _ = L * integratedDist Ω F₂ x y := integratedDist_const_mul hL_nn Ω F₂ x y

/-! ### Time reversal and symmetry of `integratedDist` -/

/-- Time reversal `t ↦ σ (1 - t)` of a curve on `[0, 1]`. -/
def reverseCurve (σ : ℝ → E) (t : ℝ) : E := σ (1 - t)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
@[simp]
theorem reverseCurve_reverseCurve (σ : ℝ → E) : reverseCurve (reverseCurve σ) = σ := by
  ext t
  simp [reverseCurve]

omit [NormedSpace ℝ E] in
theorem IsAdmissibleCurve.reverse {Ω : Set E} {x y : E} {σ : ℝ → E}
    (hσ : IsAdmissibleCurve Ω x y σ) :
    IsAdmissibleCurve Ω y x (reverseCurve σ) := by
  obtain ⟨⟨K, hlip⟩, h0, h1, hmem⟩ := hσ
  refine ⟨⟨K, ?_⟩, ?_, ?_, ?_⟩
  · intro s t
    have heq : edist (1 - s) (1 - t) = edist s t := by
      simp only [edist_dist, Real.dist_eq]
      congr 1
      have : (1 - s) - (1 - t) = -(s - t) := by ring
      rw [this, abs_neg]
    exact (hlip (1 - s) (1 - t)).trans_eq (by rw [heq])
  · simp [reverseCurve, h1]
  · simp [reverseCurve, h0]
  · intro t ht
    exact hmem (1 - t) ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

theorem deriv_reverseCurve (σ : ℝ → E) (t : ℝ) :
    deriv (reverseCurve σ) t = - deriv σ (1 - t) := by
  by_cases hd : DifferentiableAt ℝ σ (1 - t)
  · have hcomp : HasDerivAt (σ ∘ fun s : ℝ => 1 - s) (- deriv σ (1 - t)) t := by
      simpa using hd.hasDerivAt.scomp t ((hasDerivAt_id t).const_sub 1)
    exact hcomp.deriv
  · have hd' : ¬ DifferentiableAt ℝ (reverseCurve σ) t := by
      intro hc
      apply hd
      have hc' : DifferentiableAt ℝ (reverseCurve σ) ((fun u : ℝ => 1 - u) (1 - t)) := by
        simpa using hc
      have hcomp := DifferentiableAt.comp (1 - t) hc' (differentiableAt_id.const_sub 1)
      have heq : (reverseCurve σ ∘ fun u : ℝ => 1 - u) = σ := by
        ext u
        simp [reverseCurve]
      rwa [heq] at hcomp
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', neg_zero]

private theorem map_sub_left_one_volume : Measure.map (fun t : ℝ => (1 : ℝ) - t) volume = volume := by
  have heq : (fun t : ℝ => (1 : ℝ) - t) = (fun u : ℝ => u + (1 : ℝ)) ∘ fun t : ℝ => (-1 : ℝ) * t := by
    ext t; dsimp [Function.comp]; ring
  have hm_add : Measurable (fun u : ℝ => u + (1 : ℝ)) := measurable_id.add measurable_const
  have hm_mul : Measurable (fun t : ℝ => (-1 : ℝ) * t) := measurable_const.mul measurable_id
  have hm1 : Measure.map (fun t : ℝ => (-1 : ℝ) * t) volume = volume := by
    have := Real.smul_map_volume_mul_left (a := (-1 : ℝ)) (by norm_num)
    simpa using this
  rw [heq, ← Measure.map_map hm_add hm_mul, hm1, map_add_right_eq_self volume (1 : ℝ)]

/-- Reversing a curve preserves `gaugeLength` for any even gauge `F z (-v) = F z v` on `Ω`
(without any measurability requirement on `F`). -/
theorem gaugeLength_reverseCurve {Ω : Set E} {F : E → E → ℝ}
    (hF_symm : ∀ z ∈ Ω, ∀ v : E, F z (-v) = F z v)
    {σ : ℝ → E} (hσ : ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω) :
    gaugeLength F (reverseCurve σ) = gaugeLength F σ := by
  unfold gaugeLength
  let g : ℝ → ℝ≥0∞ := (Icc (0 : ℝ) 1).indicator fun u => ENNReal.ofReal (F (σ u) (deriv σ u))
  rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc]
  have hind : ((Icc (0 : ℝ) 1).indicator fun t =>
      ENNReal.ofReal (F (reverseCurve σ t) (deriv (reverseCurve σ) t))) =
      fun t => g (1 - t) := by
    ext t
    by_cases ht : t ∈ Icc (0 : ℝ) 1
    · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩
      simp only [g, indicator_of_mem ht, indicator_of_mem ht', reverseCurve, deriv_reverseCurve,
        hF_symm (σ (1 - t)) (hσ (1 - t) ht')]
    · have ht' : 1 - t ∉ Icc (0 : ℝ) 1 := by
        intro hc
        exact ht ⟨by linarith [hc.2], by linarith [hc.1]⟩
      simp [g, indicator_of_notMem ht, indicator_of_notMem ht']
  rw [hind]
  have hemb : MeasurableEmbedding (fun t : ℝ => (1 : ℝ) - t) :=
    (Homeomorph.subLeft (1 : ℝ)).measurableEmbedding
  rw [← hemb.lintegral_map g, map_sub_left_one_volume]

/-- Symmetry of `integratedEdist` for any symmetric gauge `F z (-v) = F z v` on `Ω`. -/
theorem integratedEdist_symm {Ω : Set E} {F : E → E → ℝ}
    (hF_symm : ∀ z ∈ Ω, ∀ v : E, F z (-v) = F z v) (x y : E) :
    integratedEdist Ω F x y = integratedEdist Ω F y x := by
  refine le_antisymm ?_ ?_
  · refine le_iInf₂ fun _ hσ => ?_
    rw [← gaugeLength_reverseCurve hF_symm hσ.2.2.2]
    exact integratedEdist_le_gaugeLength hσ.reverse
  · refine le_iInf₂ fun _ hσ => ?_
    rw [← gaugeLength_reverseCurve hF_symm hσ.2.2.2]
    exact integratedEdist_le_gaugeLength hσ.reverse

/-- Symmetry of `integratedDist` for any symmetric gauge `F z (-v) = F z v` on `Ω`. -/
theorem integratedDist_symm {Ω : Set E} {F : E → E → ℝ}
    (hF_symm : ∀ z ∈ Ω, ∀ v : E, F z (-v) = F z v) (x y : E) :
    integratedDist Ω F x y = integratedDist Ω F y x := by
  simp [integratedDist_eq_toReal, integratedEdist_symm hF_symm]

/-! ### Concatenation and the triangle inequality for `integratedDist` -/

/-- Concatenation of two curves on `[0, 1]` at speed `2`. -/
noncomputable def concatCurve (σ₁ σ₂ : ℝ → E) (t : ℝ) : E :=
  if t ≤ (1 / 2 : ℝ) then σ₁ (2 * t) else σ₂ (2 * t - 1)

omit [NormedSpace ℝ E] in
theorem IsAdmissibleCurve.concat {Ω : Set E} {x y z : E} {σ₁ σ₂ : ℝ → E}
    (h₁ : IsAdmissibleCurve Ω x y σ₁) (h₂ : IsAdmissibleCurve Ω y z σ₂) :
    IsAdmissibleCurve Ω x z (concatCurve σ₁ σ₂) := by
  obtain ⟨⟨K₁, hlip₁⟩, h₁0, h₁1, hmem₁⟩ := h₁
  obtain ⟨⟨K₂, hlip₂⟩, h₂0, h₂1, hmem₂⟩ := h₂
  let K : ℝ≥0 := 2 * max K₁ K₂
  have hK₁ : (K₁ : ℝ) ≤ max K₁ K₂ := NNReal.coe_le_coe.mpr (le_max_left K₁ K₂)
  have hK₂ : (K₂ : ℝ) ≤ max K₁ K₂ := NNReal.coe_le_coe.mpr (le_max_right K₁ K₂)
  refine ⟨⟨K, ?_⟩, ?_, ?_, ?_⟩
  · rw [lipschitzWith_iff_dist_le_mul]
    have haux : ∀ s t : ℝ, s ≤ t →
        dist (concatCurve σ₁ σ₂ s) (concatCurve σ₁ σ₂ t) ≤ (K : ℝ) * (t - s) := by
      intro s t hst
      have hlip₁' := lipschitzWith_iff_dist_le_mul.mp hlip₁
      have hlip₂' := lipschitzWith_iff_dist_le_mul.mp hlip₂
      unfold concatCurve
      split_ifs with hs ht ht'
      · calc dist (σ₁ (2 * s)) (σ₁ (2 * t))
            ≤ K₁ * dist (2 * s) (2 * t) := hlip₁' _ _
          _ = K₁ * (2 * (t - s)) := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith)]
              ring
          _ ≤ (max K₁ K₂ : ℝ) * (2 * (t - s)) :=
              mul_le_mul_of_nonneg_right hK₁ (by linarith)
          _ = (K : ℝ) * (t - s) := by push_cast [K]; ring
      · push Not at ht
        calc dist (σ₁ (2 * s)) (σ₂ (2 * t - 1))
            ≤ dist (σ₁ (2 * s)) y + dist y (σ₂ (2 * t - 1)) := dist_triangle _ y _
          _ = dist (σ₁ (2 * s)) (σ₁ 1) + dist (σ₂ 0) (σ₂ (2 * t - 1)) := by rw [h₁1, h₂0]
          _ ≤ K₁ * dist (2 * s) 1 + K₂ * dist 0 (2 * t - 1) :=
              add_le_add (hlip₁' _ _) (hlip₂' _ _)
          _ = K₁ * (1 - 2 * s) + K₂ * (2 * t - 1) := by
              rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (by linarith),
                abs_of_neg (by linarith)]
              ring
          _ ≤ (max K₁ K₂ : ℝ) * (1 - 2 * s) + (max K₁ K₂ : ℝ) * (2 * t - 1) :=
              add_le_add (mul_le_mul_of_nonneg_right hK₁ (by linarith))
                (mul_le_mul_of_nonneg_right hK₂ (by linarith))
          _ = (K : ℝ) * (t - s) := by push_cast [K]; ring
      · linarith
      · push Not at hs ht'
        calc dist (σ₂ (2 * s - 1)) (σ₂ (2 * t - 1))
            ≤ K₂ * dist (2 * s - 1) (2 * t - 1) := hlip₂' _ _
          _ = K₂ * (2 * (t - s)) := by
              rw [Real.dist_eq, abs_of_nonpos (by linarith)]
              ring
          _ ≤ (max K₁ K₂ : ℝ) * (2 * (t - s)) :=
              mul_le_mul_of_nonneg_right hK₂ (by linarith)
          _ = (K : ℝ) * (t - s) := by push_cast [K]; ring
    intro s t
    rcases le_total s t with hst | hts
    · simpa [Real.dist_eq, abs_sub_comm s t, abs_of_nonneg (sub_nonneg.mpr hst)] using haux s t hst
    · rw [dist_comm, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact haux t s hts
  · simp [concatCurve, h₁0]
  · norm_num [concatCurve, h₂1]
  · intro t ht
    unfold concatCurve
    split_ifs with hle
    · exact hmem₁ (2 * t) ⟨by linarith [ht.1], by linarith⟩
    · exact hmem₂ (2 * t - 1) ⟨by linarith, by linarith [ht.2]⟩

private theorem deriv_comp_two_mul (σ : ℝ → E) (t : ℝ) :
    deriv (fun s : ℝ => σ (2 * s)) t = (2 : ℝ) • deriv σ (2 * t) := by
  by_cases hd : DifferentiableAt ℝ σ (2 * t)
  · have hcomp : HasDerivAt (σ ∘ fun s : ℝ => (2 : ℝ) * s) ((2 : ℝ) • deriv σ (2 * t)) t := by
      simpa using hd.hasDerivAt.scomp t ((hasDerivAt_id t).const_mul (2 : ℝ))
    exact hcomp.deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun s : ℝ => σ (2 * s)) t := by
      intro hc
      apply hd
      have hc' : DifferentiableAt ℝ (fun s : ℝ => σ (2 * s))
          ((fun u : ℝ => (2 : ℝ)⁻¹ * u) (2 * t)) := by
        simpa using hc
      have hcomp := DifferentiableAt.comp (2 * t) hc' (differentiableAt_id.const_mul (2⁻¹ : ℝ))
      have heq : ((fun s : ℝ => σ (2 * s)) ∘ fun u : ℝ => (2 : ℝ)⁻¹ * u) = σ := by
        ext u; simp
      rwa [heq] at hcomp
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', smul_zero]

private theorem deriv_comp_two_mul_sub_one (σ : ℝ → E) (t : ℝ) :
    deriv (fun s : ℝ => σ (2 * s - 1)) t = (2 : ℝ) • deriv σ (2 * t - 1) := by
  by_cases hd : DifferentiableAt ℝ σ (2 * t - 1)
  · have hcomp : HasDerivAt (σ ∘ fun s : ℝ => (2 : ℝ) * s - 1)
        ((2 : ℝ) • deriv σ (2 * t - 1)) t := by
      simpa using hd.hasDerivAt.scomp t (((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const (1 : ℝ))
    exact hcomp.deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun s : ℝ => σ (2 * s - 1)) t := by
      intro hc
      apply hd
      have harg : (fun u : ℝ => (2 : ℝ)⁻¹ * (u + 1)) (2 * t - 1) = t := by ring
      have hc' : DifferentiableAt ℝ (fun s : ℝ => σ (2 * s - 1))
          ((fun u : ℝ => (2 : ℝ)⁻¹ * (u + 1)) (2 * t - 1)) := harg.symm ▸ hc
      have hin : DifferentiableAt ℝ (fun u : ℝ => (2 : ℝ)⁻¹ * (u + 1)) (2 * t - 1) :=
        (differentiableAt_id.add_const (1 : ℝ)).const_mul (2⁻¹ : ℝ)
      have hcomp := DifferentiableAt.comp (2 * t - 1) hc' hin
      have heq : ((fun s : ℝ => σ (2 * s - 1)) ∘ fun u : ℝ => (2 : ℝ)⁻¹ * (u + 1)) = σ := by
        ext u
        dsimp only [Function.comp]
        congr 1
        ring
      rwa [heq] at hcomp
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', smul_zero]

/-- Subadditivity of `gaugeLength` under `concatCurve` for any gauge satisfying
`F z ((2 : ℝ) • v) ≤ 2 * F z v` on `Ω` (without any measurability hypothesis on `F`). -/
theorem gaugeLength_concatCurve_le {Ω : Set E} {F : E → E → ℝ}
    (hF_hom : ∀ w ∈ Ω, ∀ v : E, F w ((2 : ℝ) • v) ≤ 2 * F w v)
    {x y z : E} {σ₁ σ₂ : ℝ → E}
    (h₁ : IsAdmissibleCurve Ω x y σ₁) (h₂ : IsAdmissibleCurve Ω y z σ₂) :
    gaugeLength F (concatCurve σ₁ σ₂) ≤ gaugeLength F σ₁ + gaugeLength F σ₂ := by
  let g : ℝ → ℝ≥0∞ := fun t =>
    ENNReal.ofReal (F (concatCurve σ₁ σ₂ t) (deriv (concatCurve σ₁ σ₂) t))
  have hmap₁ : (2 : ℝ≥0∞) • Measure.map ((2 : ℝ) * ·) volume = volume := by
    have := Real.smul_map_volume_mul_left (a := (2 : ℝ)) two_ne_zero
    simpa [abs_of_pos (zero_lt_two' ℝ)] using this
  have hlen₁ : (∫⁻ t in Icc (0 : ℝ) (1 / 2), g t) ≤ gaugeLength F σ₁ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hae₁ : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) (1 / 2))),
        g t ≤ 2 * ENNReal.ofReal (F (σ₁ (2 * t)) (deriv σ₁ (2 * t))) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht => ?_
      have heq : concatCurve σ₁ σ₂ =ᶠ[𝓝 t] fun s : ℝ => σ₁ (2 * s) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        unfold concatCurve
        split_ifs with h
        · rfl
        · exfalso; exact h hs.2.le
      have hd : deriv (concatCurve σ₁ σ₂) t = (2 : ℝ) • deriv σ₁ (2 * t) := by
        rw [heq.deriv_eq, deriv_comp_two_mul]
      have hct : concatCurve σ₁ σ₂ t = σ₁ (2 * t) := by
        unfold concatCurve
        split_ifs with h
        · rfl
        · exfalso; exact h ht.2.le
      have hmem : σ₁ (2 * t) ∈ Ω := h₁.2.2.2 (2 * t) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      dsimp [g]
      rw [hct, hd, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (hF_hom _ hmem _)
    calc ∫⁻ t in Ioo (0 : ℝ) (1 / 2), g t
        ≤ ∫⁻ t in Ioo (0 : ℝ) (1 / 2),
            2 * ENNReal.ofReal (F (σ₁ (2 * t)) (deriv σ₁ (2 * t))) := lintegral_mono_ae hae₁
      _ = 2 * ∫⁻ t in Ioo (0 : ℝ) (1 / 2),
            ENNReal.ofReal (F (σ₁ (2 * t)) (deriv σ₁ (2 * t))) :=
          lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top
      _ = gaugeLength F σ₁ := by
          unfold gaugeLength
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
            ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
          let f₁ : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator
            fun u => ENNReal.ofReal (F (σ₁ u) (deriv σ₁ u))
          have hind₁ : ((Ioo (0 : ℝ) (1 / 2)).indicator fun t =>
              ENNReal.ofReal (F (σ₁ (2 * t)) (deriv σ₁ (2 * t)))) = fun t => f₁ (2 * t) := by
            ext t
            by_cases ht : t ∈ Ioo (0 : ℝ) (1 / 2)
            · have ht2 : 2 * t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
              rw [indicator_of_mem ht]
              dsimp only [f₁]
              rw [indicator_of_mem ht2]
            · have ht2 : 2 * t ∉ Ioo (0 : ℝ) 1 := fun hc =>
                ht ⟨by linarith [hc.1], by linarith [hc.2]⟩
              rw [indicator_of_notMem ht]
              dsimp only [f₁]
              rw [indicator_of_notMem ht2]
          have hemb₁ : MeasurableEmbedding (fun t : ℝ => (2 : ℝ) * t) :=
            (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).measurableEmbedding
          symm
          calc ∫⁻ u, f₁ u ∂volume
              = ∫⁻ u, f₁ u ∂((2 : ℝ≥0∞) • Measure.map ((2 : ℝ) * ·) volume) := by rw [hmap₁]
            _ = 2 * ∫⁻ t, f₁ (2 * t) ∂volume := by
                rw [lintegral_smul_measure, smul_eq_mul, hemb₁.lintegral_map f₁]
            _ = 2 * ∫⁻ t, (Ioo (0 : ℝ) (1 / 2)).indicator
                  (fun t => ENNReal.ofReal (F (σ₁ (2 * t)) (deriv σ₁ (2 * t)))) t ∂volume := by
                rw [hind₁]
  have hlen₂ : (∫⁻ t in Ioc (1 / 2 : ℝ) 1, g t) ≤ gaugeLength F σ₂ := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
    have hae₂ : ∀ᵐ t ∂(volume.restrict (Ioo (1 / 2 : ℝ) 1)),
        g t ≤ 2 * ENNReal.ofReal (F (σ₂ (2 * t - 1)) (deriv σ₂ (2 * t - 1))) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht => ?_
      have heq : concatCurve σ₁ σ₂ =ᶠ[𝓝 t] fun s : ℝ => σ₂ (2 * s - 1) := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        unfold concatCurve
        split_ifs with h
        · exfalso; linarith [hs.1]
        · rfl
      have hd : deriv (concatCurve σ₁ σ₂) t = (2 : ℝ) • deriv σ₂ (2 * t - 1) := by
        rw [heq.deriv_eq, deriv_comp_two_mul_sub_one]
      have hct : concatCurve σ₁ σ₂ t = σ₂ (2 * t - 1) := by
        unfold concatCurve
        split_ifs with h
        · exfalso; linarith [ht.1]
        · rfl
      have hmem : σ₂ (2 * t - 1) ∈ Ω :=
        h₂.2.2.2 (2 * t - 1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      dsimp [g]
      rw [hct, hd, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]
      exact ENNReal.ofReal_le_ofReal (hF_hom _ hmem _)
    calc ∫⁻ t in Ioo (1 / 2 : ℝ) 1, g t
        ≤ ∫⁻ t in Ioo (1 / 2 : ℝ) 1,
            2 * ENNReal.ofReal (F (σ₂ (2 * t - 1)) (deriv σ₂ (2 * t - 1))) :=
          lintegral_mono_ae hae₂
      _ = 2 * ∫⁻ t in Ioo (1 / 2 : ℝ) 1,
            ENNReal.ofReal (F (σ₂ (2 * t - 1)) (deriv σ₂ (2 * t - 1))) :=
          lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top
      _ = gaugeLength F σ₂ := by
          unfold gaugeLength
          rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm,
            ← lintegral_indicator measurableSet_Ioo, ← lintegral_indicator measurableSet_Ioo]
          let f₂ : ℝ → ℝ≥0∞ := (Ioo (0 : ℝ) 1).indicator
            fun u => ENNReal.ofReal (F (σ₂ u) (deriv σ₂ u))
          have hind₂ : ((Ioo (1 / 2 : ℝ) 1).indicator fun t =>
              ENNReal.ofReal (F (σ₂ (2 * t - 1)) (deriv σ₂ (2 * t - 1)))) =
              fun t => f₂ (2 * t - 1) := by
            ext t
            by_cases ht : t ∈ Ioo (1 / 2 : ℝ) 1
            · have ht2 : 2 * t - 1 ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
              rw [indicator_of_mem ht]
              dsimp only [f₂]
              rw [indicator_of_mem ht2]
            · have ht2 : 2 * t - 1 ∉ Ioo (0 : ℝ) 1 := fun hc =>
                ht ⟨by linarith [hc.1], by linarith [hc.2]⟩
              rw [indicator_of_notMem ht]
              dsimp only [f₂]
              rw [indicator_of_notMem ht2]
          have hemb_mul : MeasurableEmbedding (fun t : ℝ => (2 : ℝ) * t) :=
            (Homeomorph.mulLeft₀ (2 : ℝ) two_ne_zero).measurableEmbedding
          have hemb_sub : MeasurableEmbedding (fun u : ℝ => u - (1 : ℝ)) :=
            (Homeomorph.subRight (1 : ℝ)).measurableEmbedding
          have heq_sub : (fun u : ℝ => u - (1 : ℝ)) = (fun u : ℝ => u + (-1 : ℝ)) := by
            ext u; ring
          symm
          calc ∫⁻ u, f₂ u ∂volume
              = ∫⁻ u, f₂ u ∂(Measure.map (fun u : ℝ => u + (-1 : ℝ)) volume) := by
                rw [map_add_right_eq_self volume (-1 : ℝ)]
            _ = ∫⁻ v, f₂ (v - 1) ∂volume := by
                rw [← heq_sub, hemb_sub.lintegral_map f₂]
            _ = ∫⁻ v, f₂ (v - 1) ∂((2 : ℝ≥0∞) • Measure.map ((2 : ℝ) * ·) volume) := by
                rw [hmap₁]
            _ = 2 * ∫⁻ t, f₂ (2 * t - 1) ∂volume := by
                rw [lintegral_smul_measure, smul_eq_mul,
                  hemb_mul.lintegral_map (fun v : ℝ => f₂ (v - 1))]
            _ = 2 * ∫⁻ t, (Ioo (1 / 2 : ℝ) 1).indicator
                  (fun t => ENNReal.ofReal (F (σ₂ (2 * t - 1)) (deriv σ₂ (2 * t - 1)))) t ∂volume := by
                rw [hind₂]
  have hsplit_set : Icc (0 : ℝ) 1 = Icc 0 (1 / 2) ∪ Ioc (1 / 2) 1 := by
    ext t
    simp only [mem_Icc, mem_union, mem_Ioc]
    constructor
    · intro ⟨h0, h1⟩
      rcases le_or_gt t (1 / 2) with hle | hgt
      · exact Or.inl ⟨h0, hle⟩
      · exact Or.inr ⟨hgt, h1⟩
    · rintro (⟨h0, hle⟩ | ⟨hgt, h1⟩)
      · exact ⟨h0, hle.trans (by norm_num)⟩
      · exact ⟨by linarith, h1⟩
  have hdisj : Disjoint (Icc (0 : ℝ) (1 / 2)) (Ioc (1 / 2) 1) :=
    disjoint_left.mpr fun _ ht₁ ht₂ => ht₁.2.not_gt ht₂.1
  have hmeas_union : volume.restrict (Icc (0 : ℝ) 1) =
      volume.restrict (Icc (0 : ℝ) (1 / 2)) + volume.restrict (Ioc (1 / 2) 1) := by
    rw [hsplit_set, Measure.restrict_union hdisj measurableSet_Ioc]
  calc gaugeLength F (concatCurve σ₁ σ₂)
      = ∫⁻ t, g t ∂(volume.restrict (Icc (0 : ℝ) 1)) := rfl
    _ = (∫⁻ t in Icc (0 : ℝ) (1 / 2), g t) + (∫⁻ t in Ioc (1 / 2 : ℝ) 1, g t) := by
        rw [hmeas_union, lintegral_add_measure]
    _ ≤ gaugeLength F σ₁ + gaugeLength F σ₂ := add_le_add hlen₁ hlen₂

/-- Triangle inequality for `integratedEdist` in `ℝ≥0∞` (unconditional for any gauge satisfying
`F z ((2 : ℝ) • v) ≤ 2 * F z v` on `Ω`). -/
theorem integratedEdist_triangle {Ω : Set E} {F : E → E → ℝ}
    (hF_hom : ∀ w ∈ Ω, ∀ v : E, F w ((2 : ℝ) • v) ≤ 2 * F w v) (x y z : E) :
    integratedEdist Ω F x z ≤ integratedEdist Ω F x y + integratedEdist Ω F y z := by
  have h1 : integratedEdist Ω F x y + integratedEdist Ω F y z =
      ⨅ σ₁ : ℝ → E, ⨅ (_ : IsAdmissibleCurve Ω x y σ₁),
        ⨅ σ₂ : ℝ → E, ⨅ (_ : IsAdmissibleCurve Ω y z σ₂),
          (gaugeLength F σ₁ + gaugeLength F σ₂) := by
    simp only [integratedEdist]
    rw [ENNReal.iInf_add]
    congr 1; ext σ₁
    by_cases h₁ : IsAdmissibleCurve Ω x y σ₁
    · simp only [iInf_pos h₁, ENNReal.add_iInf]
    · simp [h₁]
  rw [h1]
  refine le_iInf₂ fun _ h₁ => le_iInf₂ fun _ h₂ => ?_
  exact (integratedEdist_le_gaugeLength (h₁.concat h₂)).trans
    (gaugeLength_concatCurve_le hF_hom h₁ h₂)

/-- Triangle inequality for `integratedDist`, assuming finite-length admissible curves exist from
`x` to `y` and from `y` to `z` (excluding the `⊤.toReal = 0` junk value). -/
theorem integratedDist_triangle {Ω : Set E} {F : E → E → ℝ}
    (hF_hom : ∀ w ∈ Ω, ∀ v : E, F w ((2 : ℝ) • v) ≤ 2 * F w v)
    {x y z : E}
    (hxy : ∃ σ, IsAdmissibleCurve Ω x y σ ∧ gaugeLength F σ ≠ ⊤)
    (hyz : ∃ σ, IsAdmissibleCurve Ω y z σ ∧ gaugeLength F σ ≠ ⊤) :
    integratedDist Ω F x z ≤ integratedDist Ω F x y + integratedDist Ω F y z := by
  obtain ⟨σ₁, h₁, hfin₁⟩ := hxy
  obtain ⟨σ₂, h₂, hfin₂⟩ := hyz
  have hne₁ : integratedEdist Ω F x y ≠ ⊤ :=
    ne_top_of_le_ne_top hfin₁ (integratedEdist_le_gaugeLength h₁)
  have hne₂ : integratedEdist Ω F y z ≠ ⊤ :=
    ne_top_of_le_ne_top hfin₂ (integratedEdist_le_gaugeLength h₂)
  have hne_sum : integratedEdist Ω F x y + integratedEdist Ω F y z ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨hne₁, hne₂⟩
  rw [integratedDist_eq_toReal, integratedDist_eq_toReal, integratedDist_eq_toReal,
    ← ENNReal.toReal_add hne₁ hne₂]
  exact ENNReal.toReal_mono hne_sum (integratedEdist_triangle hF_hom x y z)

/-- Criterion for `integratedDist Ω F` to satisfy `IsMetricOn` on `Ω`: zero at zero vector,
even symmetry, positive `2`-homogeneity, finite-length curve reachability on `Ω`, and positivity on
distinct points. -/
theorem isMetricOn_integratedDist {Ω : Set E} {F : E → E → ℝ}
    (hF0 : ∀ z ∈ Ω, F z 0 ≤ 0)
    (hF_symm : ∀ z ∈ Ω, ∀ v : E, F z (-v) = F z v)
    (hF_hom : ∀ z ∈ Ω, ∀ v : E, F z ((2 : ℝ) • v) ≤ 2 * F z v)
    (hreach : ∀ x ∈ Ω, ∀ y ∈ Ω, ∃ σ, IsAdmissibleCurve Ω x y σ ∧ gaugeLength F σ ≠ ⊤)
    (hsep : ∀ x ∈ Ω, ∀ y ∈ Ω, integratedDist Ω F x y = 0 → x = y) :
    IsMetricOn (integratedDist Ω F) Ω :=
  ⟨fun _ hx => integratedDist_self hx (hF0 _ hx),
   fun x _ y _ => integratedDist_symm hF_symm x y,
   hsep,
   fun x hx y hy z hz => integratedDist_triangle hF_hom (hreach x hx y hy) (hreach y hy z hz)⟩

end IntegratedAPI

end CConvexGromov
