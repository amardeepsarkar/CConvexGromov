import CConvexGromov.Standard.NpzCaratheodory.Basic
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Domains

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-frontier]` The circle of radius `dirRadius Ω z v` in the complex line through `z` in the
direction `v` meets the frontier of a bounded open set `Ω`. -/
theorem lem_18_15_14 {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {z : Cn n} (hz : z ∈ Ω) {v : Cn n} (hv : v ≠ 0) :
    ∃ ζ : ℂ, ‖ζ‖ = dirRadius Ω z v ∧ z + (ζ / (‖v‖ : ℂ)) • v ∈ frontier Ω := by
  have hτpos : 0 < dirRadius Ω z v := dirRadius_pos hΩ hb hz hv
  have hL : Continuous (fun ζ : ℂ => z + (ζ / (‖v‖ : ℂ)) • v) :=
    continuous_const.add ((continuous_id.div_const _).smul continuous_const)
  have hin : ∀ ζ : ℂ, ‖ζ‖ < dirRadius Ω z v → z + (ζ / (‖v‖ : ℂ)) • v ∈ Ω :=
    fun ζ hζ => mem_of_lt_dirRadius hζ
  have hex : ∃ ζ : ℂ, ‖ζ‖ = dirRadius Ω z v ∧ z + (ζ / (‖v‖ : ℂ)) • v ∉ Ω := by
    by_contra hall
    push Not at hall
    have hcb : closedBall (0 : ℂ) (dirRadius Ω z v) ⊆
        (fun ζ : ℂ => z + (ζ / (‖v‖ : ℂ)) • v) ⁻¹' Ω := by
      intro ζ hζ
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hζ) with h | h
      · exact hin ζ h
      · exact hall ζ h
    obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) (dirRadius Ω z v)).exists_thickening_subset_open
      (hΩ.preimage hL) hcb
    have hle : dirRadius Ω z v + δ ≤ dirRadius Ω z v := by
      refine le_dirRadius_of_isBounded hb hv (by positivity) fun ζ hζ => ?_
      apply hsub
      rw [thickening_closedBall hδ hτpos.le, mem_ball_zero_iff]
      linarith
    linarith
  obtain ⟨ζ, hζn, hζout⟩ := hex
  refine ⟨ζ, hζn, ?_⟩
  rw [hΩ.frontier_eq]
  refine ⟨?_, hζout⟩
  have hcl : ζ ∈ closure (ball (0 : ℂ) (dirRadius Ω z v)) := by
    rw [closure_ball _ hτpos.ne']
    exact mem_closedBall_zero_iff.mpr hζn.le
  exact map_mem_closure (f := fun ζ : ℂ => z + (ζ / (‖v‖ : ℂ)) • v) hL hcl
    (fun x hx => hin x (mem_ball_zero_iff.mp hx))

end CConvexGromov.Paper

