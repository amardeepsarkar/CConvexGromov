import CConvexGromov.Standard.Mkh.Defs
import CConvexGromov.Standard.SignedDistance.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Analysis.Calculus.MeanValue

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- The tubular neighbourhood is the set where the distance to the (nonempty) boundary is `< r`. -/
theorem mem_tubularNbhd_iff {n : ℕ} (U : Set (Cn n)) (r : ℝ) (x : Cn n) :
    x ∈ tubularNbhd U r ↔ (frontier U).Nonempty ∧ infDist x (frontier U) < r := by
  have h : |signedDist U x| = infDist x (frontier U) :=
    CConvexGromov.Standard.SignedDistance.abs_sdist U x
  simp only [tubularNbhd, Set.mem_setOf_eq, h]

theorem isOpen_tubularNbhd {n : ℕ} (U : Set (Cn n)) (r : ℝ) : IsOpen (tubularNbhd U r) := by
  by_cases hne : (frontier U).Nonempty
  · have : tubularNbhd U r = (fun x => infDist x (frontier U)) ⁻¹' Set.Iio r := by
      ext x; simp [mem_tubularNbhd_iff, hne]
    rw [this]
    exact isOpen_Iio.preimage (continuous_infDist_pt _)
  · have : tubularNbhd U r = ∅ := by
      ext x; simp [mem_tubularNbhd_iff, hne]
    rw [this]; exact isOpen_empty

/-- `[lem:mkh-nearest-lipschitz]` A `C¹` function on the tubular neighbourhood of radius `r` is
Lipschitz from boundary points to points at distance at most `r/2`, with a uniform constant. -/
theorem lipschitz_from_frontier {n : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (r : ℝ) (hr : 0 < r) (f : Cn n → F)
    (hf : ContDiffOn ℝ 1 f (tubularNbhd U r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x p : Cn n, p ∈ frontier U → dist x p ≤ r / 2 →
      ‖f x - f p‖ ≤ C * dist x p := by
  have hopen := isOpen_tubularNbhd U r
  have hKc : IsCompact (cthickening (r / 2) (frontier U)) := by
    have hfc : IsCompact (frontier U) :=
      (hb.closure.isCompact_closure).of_isClosed_subset isClosed_frontier
        (by rw [closure_closure]; exact frontier_subset_closure)
    exact hfc.cthickening
  have hsub : ∀ y p : Cn n, p ∈ frontier U → dist y p ≤ r / 2 → y ∈ tubularNbhd U r := by
    intro y p hp hy
    rw [mem_tubularNbhd_iff]
    exact ⟨⟨p, hp⟩, lt_of_le_of_lt ((infDist_le_dist_of_mem hp).trans hy) (by linarith)⟩
  have hcont : ContinuousOn (fun y => fderiv ℝ f y) (tubularNbhd U r) :=
    hf.continuousOn_fderiv_of_isOpen hopen le_rfl
  by_cases hne : (frontier U).Nonempty
  swap
  · exact ⟨0, le_rfl, fun x p hp _ => (hne ⟨p, hp⟩).elim⟩
  have hKsub : cthickening (r / 2) (frontier U) ⊆ tubularNbhd U r := by
    intro y hy
    rw [mem_tubularNbhd_iff]
    refine ⟨hne, lt_of_le_of_lt ?_ (by linarith : r / 2 < r)⟩
    have h1 : infEDist y (frontier U) ≤ ENNReal.ofReal (r / 2) := hy
    have h2 : infEDist y (frontier U) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top h1
    have h3 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
    rw [ENNReal.toReal_ofReal (by linarith)] at h3
    exact h3
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn (hcont.mono hKsub)
  refine ⟨max C 0, le_max_right _ _, fun x p hp hxp => ?_⟩
  have hseg : ∀ y ∈ segment ℝ p x, dist y p ≤ r / 2 := by
    intro y hy
    have := dist_add_dist_of_mem_segment hy
    rw [dist_comm] at hxp
    rw [dist_comm y p]
    linarith [dist_nonneg (x := y) (y := x)]
  have hd : ∀ y ∈ segment ℝ p x, HasFDerivWithinAt f (fderiv ℝ f y) (segment ℝ p x) y := by
    intro y hy
    have hy' := hsub y p hp (hseg y hy)
    exact ((hf.differentiableOn one_ne_zero).differentiableAt
      (hopen.mem_nhds hy')).hasFDerivAt.hasFDerivWithinAt
  have hbd : ∀ y ∈ segment ℝ p x, ‖fderiv ℝ f y‖ ≤ max C 0 := by
    intro y hy
    exact (hC y (mem_cthickening_of_dist_le y p _ _ hp (hseg y hy))).trans (le_max_left _ _)
  have := (convex_segment p x).norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbd
    (left_mem_segment ℝ p x) (right_mem_segment ℝ p x)
  rw [dist_eq_norm]; exact this

end CConvexGromov.Standard.Mkh
