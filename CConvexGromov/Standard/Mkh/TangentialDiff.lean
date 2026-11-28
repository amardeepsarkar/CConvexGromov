import CConvexGromov.Standard.Mkh.Defs
import CConvexGromov.Standard.SignedDistance.Basic

set_option autoImplicit false

namespace CConvexGromov.Standard.Mkh

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology Metric
open scoped ContDiff

/-- `[lem:mkh-tangential-diff]` If `g` vanishes on `∂U` and is differentiable at `p ∈ ∂U`, where the
signed distance `ρ` is differentiable with `dρ(p) ≠ 0`, then `dg(p) = c · dρ(p)` for some `c ∈ ℂ`. -/
theorem fderiv_eq_smul_of_vanish_on_frontier {n : ℕ} (U : Set (Cn n)) (p : Cn n) (hp : p ∈ frontier U)
    (hρ : DifferentiableAt ℝ (signedDist U) p) (hne : fderiv ℝ (signedDist U) p ≠ 0)
    (g : Cn n → ℂ) (hg : DifferentiableAt ℝ g p) (h0 : ∀ y ∈ frontier U, g y = 0) :
    ∃ c : ℂ, ∀ v : Cn n, fderiv ℝ g p v = (fderiv ℝ (signedDist U) p v : ℂ) * c := by
  set L := fderiv ℝ (signedDist U) p with hL
  set G := fderiv ℝ g p with hG
  have hρp : signedDist U p = 0 := by
    have h : |signedDist U p| = infDist p (frontier U) :=
      CConvexGromov.Standard.SignedDistance.abs_sdist U p
    rw [infDist_zero_of_mem hp] at h
    exact abs_eq_zero.mp h
  have hfc : IsClosed (frontier U) := isClosed_frontier
  have key : ∀ v : Cn n, L v = 0 → G v = 0 := by
    intro v hv
    have hbound : ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ‖G v‖ ≤ ε * (‖v‖ * (2 + ‖G‖)) := by
      intro ε hε hε1
      have h1 := (Asymptotics.isLittleO_iff.mp
        (hasFDerivAt_iff_isLittleO_nhds_zero.mp hρ.hasFDerivAt)) hε
      have h2 := (Asymptotics.isLittleO_iff.mp
        (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg.hasFDerivAt)) hε
      obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (h1.and h2)
      set t : ℝ := δ / (2 * (‖v‖ + 1)) with ht
      have hvpos : 0 < ‖v‖ + 1 := by positivity
      have htpos : 0 < t := by positivity
      have htv : t * ‖v‖ < δ / 2 := by
        rw [ht, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [norm_nonneg v]
      have htv0 : 0 ≤ t * ‖v‖ := mul_nonneg htpos.le (norm_nonneg v)
      have hn1 : dist (t • v) 0 < δ := by
        rw [dist_zero_right, norm_smul, Real.norm_of_nonneg htpos.le]; linarith
      have hA := (hball hn1).1
      rw [hρp, sub_zero, map_smul, hv, smul_zero, sub_zero, Real.norm_eq_abs, norm_smul,
        Real.norm_of_nonneg htpos.le] at hA
      obtain ⟨y, hy, hyd⟩ := hfc.exists_infDist_eq_dist ⟨p, hp⟩ (p + t • v)
      have habs : |signedDist U (p + t • v)| = infDist (p + t • v) (frontier U) :=
        CConvexGromov.Standard.SignedDistance.abs_sdist U _
      set e : Cn n := y - (p + t • v) with he
      have hen : ‖e‖ ≤ ε * (t * ‖v‖) := by
        have : ‖e‖ = dist (p + t • v) y := by rw [he, dist_comm, dist_eq_norm]
        rw [this, ← hyd, ← habs]
        exact hA
      have hyeq : y = p + (t • v + e) := by rw [he]; abel
      have hsum : ‖t • v + e‖ ≤ 2 * (t * ‖v‖) := by
        calc ‖t • v + e‖ ≤ ‖t • v‖ + ‖e‖ := norm_add_le _ _
          _ ≤ t * ‖v‖ + ε * (t * ‖v‖) := by
              rw [norm_smul, Real.norm_of_nonneg htpos.le]; linarith
          _ ≤ 2 * (t * ‖v‖) := by nlinarith
      have hn2 : dist (t • v + e) 0 < δ := by
        rw [dist_zero_right]; linarith
      have hB := (hball hn2).2
      rw [← hyeq, h0 y hy, h0 p hp, sub_zero, zero_sub, norm_neg] at hB
      have hGe : ‖G e‖ ≤ ‖G‖ * ‖e‖ := G.le_opNorm e
      have hGt : G (t • v) = G (t • v + e) - G e := by rw [map_add]; ring
      have h3 : ‖G (t • v)‖ ≤ ε * (2 * (t * ‖v‖)) + ‖G‖ * (ε * (t * ‖v‖)) := by
        rw [hGt]
        refine (norm_sub_le _ _).trans (add_le_add (hB.trans ?_) (hGe.trans ?_))
        · exact mul_le_mul_of_nonneg_left hsum hε.le
        · exact mul_le_mul_of_nonneg_left hen (norm_nonneg _)
      rw [map_smul, norm_smul, Real.norm_of_nonneg htpos.le] at h3
      have h4 : t * ‖G v‖ ≤ t * (ε * (‖v‖ * (2 + ‖G‖))) := by
        calc t * ‖G v‖ ≤ ε * (2 * (t * ‖v‖)) + ‖G‖ * (ε * (t * ‖v‖)) := h3
          _ = t * (ε * (‖v‖ * (2 + ‖G‖))) := by ring
      exact le_of_mul_le_mul_left h4 htpos
    by_contra hne0
    have hpos : 0 < ‖G v‖ := norm_pos_iff.mpr hne0
    set K := ‖v‖ * (2 + ‖G‖) with hK
    have hK0 : 0 ≤ K := by positivity
    have hε : 0 < min 1 (‖G v‖ / (K + 1)) := lt_min one_pos (by positivity)
    have h5 := hbound _ hε (min_le_left _ _)
    have h6 : min 1 (‖G v‖ / (K + 1)) * K ≤ ‖G v‖ / (K + 1) * K :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hK0
    have h7 : ‖G v‖ / (K + 1) * K < ‖G v‖ := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    linarith
  obtain ⟨v0, hv0⟩ : ∃ v0, L v0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (ContinuousLinearMap.ext fun v => by simpa using hcon v)
  refine ⟨G v0 / (L v0 : ℂ), fun v => ?_⟩
  have hk := key (v - (L v / L v0) • v0)
    (by rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv0, sub_self])
  rw [map_sub, map_smul, sub_eq_zero] at hk
  have hv0' : (L v0 : ℂ) ≠ 0 := by exact_mod_cast hv0
  rw [hk, Complex.real_smul]
  push_cast
  field_simp

end CConvexGromov.Standard.Mkh
