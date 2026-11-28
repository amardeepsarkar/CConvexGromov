import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 2.1: The supporting norm (`[lem:support-norm]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov Set
open scoped Topology

private lemma one_le_of_ne_zero {n : ℕ} {v : Cn n} (hv : v ≠ 0) : 1 ≤ n := by
  by_contra hn
  have h0 : n = 0 := by omega
  subst h0
  exact hv (Subsingleton.elim v 0)

private lemma norm_step_eq {n : ℕ} {v : Cn n} (hv : v ≠ 0) (ζ : ℂ) :
    ‖(ζ / (‖v‖ : ℂ)) • v‖ = ‖ζ‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
    div_mul_cancel₀ _ hv_pos.ne']

private lemma dirSupportGauge_nonneg {n : ℕ} (Ω : Set (Cn n)) (z v : Cn n) :
    0 ≤ dirSupportGauge Ω z v :=
  div_nonneg (norm_nonneg v) (dirRadius_nonneg Ω z v)

/-- Any complex affine hyperplane `{w : ℓ w = c}` disjoint from an open bounded set `Ω` bounds
`dirSupportGauge Ω z v` from below at `z ∈ Ω`. -/
private lemma ratio_le_dirSupportGauge {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {z : Cn n} (hz : z ∈ Ω)
    {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ} (hdisj : ∀ w ∈ Ω, ℓ w ≠ c) (v : Cn n) :
    ‖ℓ v‖ / ‖ℓ z - c‖ ≤ dirSupportGauge Ω z v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [dirSupportGauge]
  · rcases eq_or_ne (ℓ v) 0 with hℓv0 | hℓv
    · rw [hℓv0, norm_zero, zero_div]
      exact dirSupportGauge_nonneg Ω z v
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hR_pos : 0 < dirRadius Ω z v := dirRadius_pos hΩ hb hz hv
      have hzc_pos : 0 < ‖ℓ z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj z hz))
      have hℓv_pos : 0 < ‖ℓ v‖ := norm_pos_iff.mpr hℓv
      let ζ : ℂ := -((ℓ z - c) / ℓ v) * (‖v‖ : ℂ)
      have hw_not_mem : z + (ζ / (‖v‖ : ℂ)) • v ∉ Ω := by
        intro hw
        apply hdisj _ hw
        have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
        have hζ_div : ζ / (‖v‖ : ℂ) = -((ℓ z - c) / ℓ v) := by
          dsimp [ζ]
          exact mul_div_cancel_right₀ _ hvn
        rw [hζ_div, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hℓv]
        ring
      have hR_le : dirRadius Ω z v ≤ ‖ζ‖ := by
        by_contra hlt
        push Not at hlt
        exact hw_not_mem (mem_of_lt_dirRadius hlt)
      have hζ_norm : ‖ζ‖ = ‖ℓ z - c‖ / ‖ℓ v‖ * ‖v‖ := by
        dsimp [ζ]
        rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      rw [hζ_norm, div_mul_eq_mul_div, le_div_iff₀ hℓv_pos] at hR_le
      rw [dirSupportGauge, div_le_div_iff₀ hzc_pos hR_pos]
      linarith

/-- On a bounded open set `Ω`, the circle of radius `dirRadius Ω z v` in the slice `z + ℂ • v`
(`z ∈ Ω`, `v ≠ 0`) meets `frontier Ω`. -/
private lemma exists_frontier_on_dirRadius_sphere {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) {z : Cn n} (hz : z ∈ Ω)
    {v : Cn n} (hv : v ≠ 0) :
    ∃ ζ₀ : ℂ, ‖ζ₀‖ = dirRadius Ω z v ∧ z + (ζ₀ / (‖v‖ : ℂ)) • v ∈ frontier Ω := by
  set R := dirRadius Ω z v
  have hR_pos : 0 < R := dirRadius_pos hΩ hb hz hv
  have hn : 1 ≤ n := one_le_of_ne_zero hv
  let φ : ℂ → Cn n := fun ζ => z + (ζ / (‖v‖ : ℂ)) • v
  have hφ_cont : Continuous φ :=
    continuous_const.add ((continuous_id.div_const (‖v‖ : ℂ)).smul continuous_const)
  have hφ_dist : ∀ ζ₁ ζ₂ : ℂ, dist (φ ζ₁) (φ ζ₂) = ‖ζ₁ - ζ₂‖ := by
    intro ζ₁ ζ₂
    dsimp [φ]
    rw [dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, ← sub_div, norm_step_eq hv]
  have hφ_cl : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, φ ζ ∈ closure Ω := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R := by simpa using hζ
    rw [Metric.mem_closure_iff]
    intro ε hε
    let t : ℝ := max 0 (1 - ε / (2 * R))
    have ht_nonneg : 0 ≤ t := le_max_left _ _
    have ht_lt : t < 1 :=
      max_lt zero_lt_one (sub_lt_self 1 (div_pos hε (mul_pos two_pos hR_pos)))
    have h1_sub_t : 1 - t ≤ ε / (2 * R) := by
      have : 1 - ε / (2 * R) ≤ t := le_max_right _ _
      linarith
    have hw_lt : ‖(t : ℂ) * ζ‖ < R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_nonneg, hζ_norm]
      exact mul_lt_of_lt_one_left hR_pos ht_lt
    refine ⟨φ ((t : ℂ) * ζ), mem_of_lt_dirRadius hw_lt, ?_⟩
    rw [hφ_dist]
    have hsub : ζ - (t : ℂ) * ζ = ((1 - t : ℝ) : ℂ) * ζ := by push_cast; ring
    rw [hsub, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), hζ_norm]
    calc (1 - t) * R
        ≤ (ε / (2 * R)) * R := mul_le_mul_of_nonneg_right h1_sub_t hR_pos.le
      _ = ε / 2 := by rw [← div_div, div_mul_cancel₀ _ hR_pos.ne']
      _ < ε := half_lt_self hε
  by_contra hno
  push Not at hno
  have hφ_mem : ∀ ζ ∈ Metric.sphere (0 : ℂ) R, φ ζ ∈ Ω := by
    intro ζ hζ
    have hζ_norm : ‖ζ‖ = R := by simpa using hζ
    have hnot_fr : φ ζ ∉ frontier Ω := hno ζ hζ_norm
    have hcl : φ ζ ∈ closure Ω := hφ_cl ζ hζ
    by_contra hnot_mem
    apply hnot_fr
    rw [frontier, hΩ.interior_eq]
    exact ⟨hcl, hnot_mem⟩
  have hS_comp : IsCompact (Metric.sphere (0 : ℂ) R) := isCompact_sphere (0 : ℂ) R
  have hS_ne : (Metric.sphere (0 : ℂ) R).Nonempty := by
    refine ⟨(R : ℂ), ?_⟩
    simp [Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
  obtain ⟨ζ₁, hζ₁, hmin⟩ :=
    hS_comp.exists_isMinOn hS_ne (((continuous_bdist Ω).comp hφ_cont).continuousOn)
  set δ := bdist Ω (φ ζ₁)
  have hδ_pos : 0 < δ := bdist_pos_of_isBounded hn hΩ hb (hφ_mem ζ₁ hζ₁)
  have hRδ : R + δ ≤ R := by
    refine le_dirRadius_of_isBounded hb hv (by linarith) ?_
    intro w hw
    by_cases hwR : ‖w‖ < R
    · exact mem_of_lt_dirRadius hwR
    · push Not at hwR
      have hw_pos : 0 < ‖w‖ := hR_pos.trans_le hwR
      let ζ : ℂ := ((R / ‖w‖ : ℝ) : ℂ) * w
      have hζ_mem : ζ ∈ Metric.sphere (0 : ℂ) R := by
        simp only [Metric.mem_sphere, dist_zero_right, ζ, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (div_nonneg hR_pos.le hw_pos.le), div_mul_cancel₀ _ hw_pos.ne']
      have hδ_le : δ ≤ bdist Ω (φ ζ) := hmin hζ_mem
      apply ball_bdist_subset_of_isOpen hΩ (hφ_mem ζ hζ_mem)
      rw [Metric.mem_ball, hφ_dist]
      have hw_sub : w - ζ = (((‖w‖ - R) / ‖w‖ : ℝ) : ℂ) * w := by
        dsimp [ζ]
        have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
        apply mul_right_cancel₀ hwn
        push_cast
        calc (w - ↑R / ↑‖w‖ * w) * ↑‖w‖
            = w * ↑‖w‖ - (↑R / ↑‖w‖ * ↑‖w‖) * w := by ring
          _ = w * ↑‖w‖ - ↑R * w := by rw [div_mul_cancel₀ _ hwn]
          _ = (↑‖w‖ - ↑R) / ↑‖w‖ * ↑‖w‖ * w := by rw [div_mul_cancel₀ _ hwn]; ring
          _ = (↑‖w‖ - ↑R) / ↑‖w‖ * w * ↑‖w‖ := by ring
      rw [hw_sub, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg (sub_nonneg.mpr hwR) hw_pos.le),
        div_mul_cancel₀ _ hw_pos.ne']
      linarith
  linarith

/-- Attainment of `dirSupportGauge Ω z v` (`v ≠ 0`) by a complex support hyperplane at a nearest
boundary point in `z + ℂ • v`. -/
private lemma exists_support_attaining_dirSupportGauge {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    {z : Cn n} (hz : z ∈ Ω) {v : Cn n} (hv : v ≠ 0) :
    ∃ (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ),
      ℓ ≠ 0 ∧ (∀ w ∈ Ω, ℓ w ≠ c) ∧ dirSupportGauge Ω z v = ‖ℓ v‖ / ‖ℓ z - c‖ := by
  obtain ⟨ζ₀, hζ₀_norm, ha_fr⟩ := exists_frontier_on_dirRadius_sphere hb hD.isOpen hz hv
  obtain ⟨ℓ, c, ⟨hℓ_ne, hdisj, _⟩, hℓa⟩ := hs _ ha_fr
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hR_pos : 0 < dirRadius Ω z v := dirRadius_pos hD.isOpen hb hz hv
  have hzc_eq : ℓ z - c = -(ζ₀ / (‖v‖ : ℂ)) * ℓ v := by
    rw [map_add, map_smul, smul_eq_mul] at hℓa
    rw [← hℓa]
    ring
  have hℓv_ne : ℓ v ≠ 0 := by
    intro h0
    apply hdisj z hz
    have hzc0 : ℓ z - c = 0 := by simp [hzc_eq, h0]
    exact sub_eq_zero.mp hzc0
  have hℓv_pos : 0 < ‖ℓ v‖ := norm_pos_iff.mpr hℓv_ne
  have hzc_norm : ‖ℓ z - c‖ = (dirRadius Ω z v / ‖v‖) * ‖ℓ v‖ := by
    rw [hzc_eq, norm_mul, norm_neg, norm_div, hζ₀_norm, Complex.norm_real,
      Real.norm_of_nonneg hv_pos.le]
  refine ⟨ℓ, c, hℓ_ne, hdisj, ?_⟩
  symm
  rw [dirSupportGauge, hzc_norm,
    div_eq_iff (mul_ne_zero (div_ne_zero hR_pos.ne' hv_pos.ne') hℓv_pos.ne')]
  symm
  calc ‖v‖ / dirRadius Ω z v * (dirRadius Ω z v / ‖v‖ * ‖ℓ v‖)
      = (‖v‖ / dirRadius Ω z v * dirRadius Ω z v) / ‖v‖ * ‖ℓ v‖ := by ring
    _ = ‖ℓ v‖ := by rw [div_mul_cancel₀ _ hR_pos.ne', div_self hv_pos.ne', one_mul]

/-- Lower semicontinuity of `dirRadius Ω` at `(z₀, v₀)` (`z₀ ∈ Ω`, `v₀ ≠ 0`): any closed disc of
radius `0 < r < dirRadius Ω z₀ v₀` strictly inside `Ω` stays inside `Ω` under small perturbations
of `(z₀, v₀)`. -/
private lemma eventually_le_dirRadius {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hΩ : IsOpen Ω) {z₀ : Cn n} (hz₀ : z₀ ∈ Ω)
    {v₀ : Cn n} (hv₀ : v₀ ≠ 0) {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < dirRadius Ω z₀ v₀) :
    ∃ η : ℝ, 0 < η ∧ ∀ z v : Cn n, dist z z₀ < η → dist v v₀ < η →
      z ∈ Ω ∧ v ≠ 0 ∧ r ≤ dirRadius Ω z v := by
  have hn : 1 ≤ n := one_le_of_ne_zero hv₀
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  let φ₀ : ℂ → Cn n := fun ζ => z₀ + (ζ / (‖v₀‖ : ℂ)) • v₀
  have hφ₀_cont : Continuous φ₀ :=
    continuous_const.add ((continuous_id.div_const (‖v₀‖ : ℂ)).smul continuous_const)
  have hφ₀_mem : ∀ ζ ∈ Metric.closedBall (0 : ℂ) r, φ₀ ζ ∈ Ω := by
    intro ζ hζ
    have hζ_le : ‖ζ‖ ≤ r := by simpa using hζ
    exact mem_of_lt_dirRadius (hζ_le.trans_lt hr_lt)
  have hK_comp : IsCompact (Metric.closedBall (0 : ℂ) r) := isCompact_closedBall (0 : ℂ) r
  have hK_ne : (Metric.closedBall (0 : ℂ) r).Nonempty := ⟨0, Metric.mem_closedBall_self hr_pos.le⟩
  obtain ⟨ζ₁, hζ₁, hmin⟩ :=
    hK_comp.exists_isMinOn hK_ne (((continuous_bdist Ω).comp hφ₀_cont).continuousOn)
  set δ := bdist Ω (φ₀ ζ₁)
  have hδ_pos : 0 < δ := bdist_pos_of_isBounded hn hΩ hb (hφ₀_mem ζ₁ hζ₁)
  have hbd₀_pos : 0 < bdist Ω z₀ := bdist_pos_of_isBounded hn hΩ hb hz₀
  let M : ℝ := 1 + 4 * r / ‖v₀‖
  have hM_pos : 0 < M := by dsimp [M]; positivity
  let η : ℝ := min (bdist Ω z₀) (min (‖v₀‖ / 2) (δ / (2 * M)))
  have hη_pos : 0 < η :=
    lt_min hbd₀_pos (lt_min (half_pos hv₀_pos) (div_pos hδ_pos (mul_pos two_pos hM_pos)))
  refine ⟨η, hη_pos, fun z v hz_dist hv_dist => ?_⟩
  have hz_mem : z ∈ Ω :=
    ball_bdist_subset_of_isOpen hΩ hz₀ (hz_dist.trans_le (min_le_left _ _))
  have hv_half : ‖v₀‖ / 2 < ‖v‖ := by
    have hv_lt : dist v v₀ < ‖v₀‖ / 2 :=
      hv_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have htri : ‖v₀‖ - ‖v‖ ≤ ‖v - v₀‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le v₀ v
    rw [dist_eq_norm] at hv_lt
    linarith
  have hv_pos : 0 < ‖v‖ := (half_pos hv₀_pos).trans hv_half
  have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp hv_pos.ne'
  refine ⟨hz_mem, hv_ne, le_dirRadius_of_isBounded hb hv_ne hr_pos ?_⟩
  intro ζ hζ
  have hζ_cb : ζ ∈ Metric.closedBall (0 : ℂ) r := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hζ.le
  have hδ_le : δ ≤ bdist Ω (φ₀ ζ) := hmin hζ_cb
  apply ball_bdist_subset_of_isOpen hΩ (hφ₀_mem ζ hζ_cb)
  rw [Metric.mem_ball]
  have hcoef : ζ / (‖v‖ : ℂ) - ζ * ((‖v₀‖ : ℂ) - (‖v‖ : ℂ)) / ((‖v‖ : ℂ) * (‖v₀‖ : ℂ)) =
      ζ / (‖v₀‖ : ℂ) := by
    have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
    have hv₀n : (‖v₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv₀_pos.ne'
    apply mul_right_cancel₀ (mul_ne_zero hvn hv₀n)
    calc (ζ / ↑‖v‖ - ζ * (↑‖v₀‖ - ↑‖v‖) / (↑‖v‖ * ↑‖v₀‖)) * (↑‖v‖ * ↑‖v₀‖)
        = (ζ / ↑‖v‖ * ↑‖v‖) * ↑‖v₀‖ -
            ζ * (↑‖v₀‖ - ↑‖v‖) / (↑‖v‖ * ↑‖v₀‖) * (↑‖v‖ * ↑‖v₀‖) := by ring
      _ = ζ * ↑‖v₀‖ - ζ * (↑‖v₀‖ - ↑‖v‖) := by
          rw [div_mul_cancel₀ _ hvn, div_mul_cancel₀ _ (mul_ne_zero hvn hv₀n)]
      _ = ζ * ↑‖v‖ := by ring
      _ = (ζ / ↑‖v₀‖ * ↑‖v₀‖) * ↑‖v‖ := by rw [div_mul_cancel₀ _ hv₀n]
      _ = ζ / ↑‖v₀‖ * (↑‖v‖ * ↑‖v₀‖) := by ring
  have hstep_eq :
      (ζ / (‖v‖ : ℂ)) • v - (ζ / (‖v₀‖ : ℂ)) • v₀ =
        (ζ / (‖v‖ : ℂ)) • (v - v₀) +
          (ζ * ((‖v₀‖ : ℂ) - (‖v‖ : ℂ)) / ((‖v‖ : ℂ) * (‖v₀‖ : ℂ))) • v₀ := by
    rw [← hcoef, sub_smul, smul_sub]
    abel
  have hterm1 : ‖(ζ / (‖v‖ : ℂ)) • (v - v₀)‖ = (‖ζ‖ / ‖v‖) * ‖v - v₀‖ := by
    rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
  have hterm2 :
      ‖(ζ * ((‖v₀‖ : ℂ) - (‖v‖ : ℂ)) / ((‖v‖ : ℂ) * (‖v₀‖ : ℂ))) • v₀‖ ≤
        (‖ζ‖ / ‖v‖) * ‖v - v₀‖ := by
    have h1 : ‖(‖v₀‖ : ℂ) - (‖v‖ : ℂ)‖ = |‖v₀‖ - ‖v‖| := by
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have h2 : ‖(‖v‖ : ℂ)‖ = ‖v‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
    have h3 : ‖(‖v₀‖ : ℂ)‖ = ‖v₀‖ := by
      rw [Complex.norm_real, Real.norm_of_nonneg hv₀_pos.le]
    rw [norm_smul, norm_div, norm_mul, norm_mul, h1, h2, h3, ← div_div,
      div_mul_cancel₀ _ hv₀_pos.ne', ← div_mul_eq_mul_div]
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (norm_nonneg ζ) hv_pos.le)
    rw [abs_sub_comm]
    exact abs_norm_sub_norm_le v v₀
  have hratio_le : ‖ζ‖ / ‖v‖ ≤ 2 * r / ‖v₀‖ := by
    calc ‖ζ‖ / ‖v‖
        ≤ r / ‖v‖ := div_le_div_of_nonneg_right hζ.le hv_pos.le
      _ ≤ r / (‖v₀‖ / 2) := div_le_div_of_nonneg_left hr_pos.le (half_pos hv₀_pos) hv_half.le
      _ = 2 * r / ‖v₀‖ := by
          rw [div_eq_iff (half_pos hv₀_pos).ne']
          have hmul : 2 * r / ‖v₀‖ * (‖v₀‖ / 2) = (2 * r / ‖v₀‖ * ‖v₀‖) / 2 := by ring
          rw [hmul, div_mul_cancel₀ _ hv₀_pos.ne']
          ring
  have hstep_norm :
      ‖(ζ / (‖v‖ : ℂ)) • v - (ζ / (‖v₀‖ : ℂ)) • v₀‖ ≤ (4 * r / ‖v₀‖) * ‖v - v₀‖ := by
    calc ‖(ζ / (‖v‖ : ℂ)) • v - (ζ / (‖v₀‖ : ℂ)) • v₀‖
        ≤ ‖(ζ / (‖v‖ : ℂ)) • (v - v₀)‖ +
            ‖(ζ * ((‖v₀‖ : ℂ) - (‖v‖ : ℂ)) / ((‖v‖ : ℂ) * (‖v₀‖ : ℂ))) • v₀‖ := by
          rw [hstep_eq]
          exact norm_add_le _ _
      _ ≤ (‖ζ‖ / ‖v‖) * ‖v - v₀‖ + (‖ζ‖ / ‖v‖) * ‖v - v₀‖ :=
          add_le_add (le_of_eq hterm1) hterm2
      _ = 2 * (‖ζ‖ / ‖v‖) * ‖v - v₀‖ := by ring
      _ ≤ 2 * (2 * r / ‖v₀‖) * ‖v - v₀‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hratio_le zero_le_two)
            (norm_nonneg _)
      _ = (4 * r / ‖v₀‖) * ‖v - v₀‖ := by ring
  have htot_diff :
      (z + (ζ / (‖v‖ : ℂ)) • v) - φ₀ ζ =
        (z - z₀) + ((ζ / (‖v‖ : ℂ)) • v - (ζ / (‖v₀‖ : ℂ)) • v₀) := by
    dsimp [φ₀]
    abel
  have hz_norm_lt : ‖z - z₀‖ < η := by rwa [← dist_eq_norm]
  have hv_norm_lt : ‖v - v₀‖ < η := by rwa [← dist_eq_norm]
  have hη_le : η ≤ δ / (2 * M) := (min_le_right _ _).trans (min_le_right _ _)
  calc dist (z + (ζ / (‖v‖ : ℂ)) • v) (φ₀ ζ)
      = ‖(z + (ζ / (‖v‖ : ℂ)) • v) - φ₀ ζ‖ := dist_eq_norm _ _
    _ ≤ ‖z - z₀‖ + ‖(ζ / (‖v‖ : ℂ)) • v - (ζ / (‖v₀‖ : ℂ)) • v₀‖ := by
        rw [htot_diff]
        exact norm_add_le _ _
    _ ≤ ‖z - z₀‖ + (4 * r / ‖v₀‖) * ‖v - v₀‖ := add_le_add le_rfl hstep_norm
    _ < η + (4 * r / ‖v₀‖) * η :=
        add_lt_add_of_lt_of_le hz_norm_lt
          (mul_le_mul_of_nonneg_left hv_norm_lt.le (by positivity))
    _ = M * η := by dsimp [M]; ring
    _ ≤ M * (δ / (2 * M)) := mul_le_mul_of_nonneg_left hη_le hM_pos.le
    _ = δ / 2 := by
        have h2M : (2 * M) ≠ 0 := mul_ne_zero two_ne_zero hM_pos.ne'
        apply mul_right_cancel₀ h2M
        calc M * (δ / (2 * M)) * (2 * M)
            = M * ((δ / (2 * M)) * (2 * M)) := by ring
          _ = M * δ := by rw [div_mul_cancel₀ _ h2M]
          _ = (δ / 2) * (2 * M) := by ring
    _ < δ := half_lt_self hδ_pos
    _ ≤ bdist Ω (φ₀ ζ) := hδ_le

/-- Part 1 of Lemma 2.1 (paper, (2.4)): on a bounded domain `Ω ⊂ ℂⁿ` each of whose boundary points
admits a complex support, `q^{(1)}_Ω(z; v)` is the supremum of `‖ℓ v‖ / ‖ℓ z - c‖` over the family
`ℋ` of all complex affine hyperplanes `{w : ℓ w = c}` (`ℓ ≠ 0`) disjoint from `Ω`. -/
theorem lem_2_1_1 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasComplexSupports Ω) :
    ∀ z ∈ Ω, ∀ v : Cn n,
      dirSupportGauge Ω z v =
        sSup {r : ℝ | ∃ (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ),
          ℓ ≠ 0 ∧ (∀ w ∈ Ω, ℓ w ≠ c) ∧ r = ‖ℓ v‖ / ‖ℓ z - c‖} := by
  intro z hz v
  set S : Set ℝ := {r : ℝ | ∃ (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ),
    ℓ ≠ 0 ∧ (∀ w ∈ Ω, ℓ w ≠ c) ∧ r = ‖ℓ v‖ / ‖ℓ z - c‖}
  rcases eq_or_ne v 0 with rfl | hv
  · rw [dirSupportGauge_zero]
    symm
    rcases S.eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Real.sSup_empty]
    · apply le_antisymm
      · refine csSup_le hne ?_
        rintro r ⟨ℓ, c, _, _, rfl⟩
        simp
      · refine Real.sSup_nonneg ?_
        rintro r ⟨ℓ, c, _, _, rfl⟩
        simp
  · have hup : ∀ r ∈ S, r ≤ dirSupportGauge Ω z v := by
      rintro r ⟨ℓ, c, _, hdisj, rfl⟩
      exact ratio_le_dirSupportGauge hD.isOpen hb hz hdisj v
    obtain ⟨ℓ₀, c₀, hℓ₀, hdisj₀, hatt₀⟩ :=
      exists_support_attaining_dirSupportGauge hb hD hs hz hv
    have hmem : dirSupportGauge Ω z v ∈ S := ⟨ℓ₀, c₀, hℓ₀, hdisj₀, hatt₀⟩
    apply le_antisymm
    · exact le_csSup ⟨dirSupportGauge Ω z v, hup⟩ hmem
    · exact csSup_le ⟨dirSupportGauge Ω z v, hmem⟩ hup

/-- Part 2 of Lemma 2.1: for each `z ∈ Ω`, `q^{(1)}_Ω(z; ·)` is a complex norm on `ℂⁿ`
(subadditive, complex-homogeneous, and strictly positive on nonzero vectors). -/
theorem lem_2_1_2 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasComplexSupports Ω) :
    (∀ z ∈ Ω, ∀ u v : Cn n,
      dirSupportGauge Ω z (u + v) ≤ dirSupportGauge Ω z u + dirSupportGauge Ω z v) ∧
    (∀ z ∈ Ω, ∀ (a : ℂ) (v : Cn n),
      dirSupportGauge Ω z (a • v) = ‖a‖ * dirSupportGauge Ω z v) ∧
    (∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → 0 < dirSupportGauge Ω z v) := by
  refine ⟨?_, ?_, ?_⟩
  · intro z hz u v
    rcases eq_or_ne (u + v) 0 with huv0 | huv
    · rw [huv0, dirSupportGauge_zero]
      exact add_nonneg (dirSupportGauge_nonneg Ω z u) (dirSupportGauge_nonneg Ω z v)
    · obtain ⟨ℓ, c, _, hdisj, hatt⟩ :=
        exists_support_attaining_dirSupportGauge hb hD hs hz huv
      calc dirSupportGauge Ω z (u + v)
          = ‖ℓ (u + v)‖ / ‖ℓ z - c‖ := hatt
        _ = ‖ℓ u + ℓ v‖ / ‖ℓ z - c‖ := by rw [map_add]
        _ ≤ (‖ℓ u‖ + ‖ℓ v‖) / ‖ℓ z - c‖ :=
            div_le_div_of_nonneg_right (norm_add_le _ _) (norm_nonneg _)
        _ = ‖ℓ u‖ / ‖ℓ z - c‖ + ‖ℓ v‖ / ‖ℓ z - c‖ := add_div _ _ _
        _ ≤ dirSupportGauge Ω z u + dirSupportGauge Ω z v :=
            add_le_add (ratio_le_dirSupportGauge hD.isOpen hb hz hdisj u)
              (ratio_le_dirSupportGauge hD.isOpen hb hz hdisj v)
  · intro z _ a v
    exact dirSupportGauge_smul Ω z a v
  · intro z hz v hv
    exact div_pos (norm_pos_iff.mpr hv) (dirRadius_pos hD.isOpen hb hz hv)

/-- Part 3 of Lemma 2.1: `q^{(1)}_Ω` is jointly continuous on `Ω × ℂⁿ`. -/
theorem lem_2_1_3 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasComplexSupports Ω) :
    ContinuousOn (fun p : Cn n × Cn n => dirSupportGauge Ω p.1 p.2) (Ω ×ˢ Set.univ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : (fun p : Cn 0 × Cn 0 => dirSupportGauge Ω p.1 p.2) = fun _ => 0 := by
      ext p
      have hp2 : p.2 = 0 := Subsingleton.elim p.2 0
      simp [hp2]
    rw [hzero]
    exact continuous_const.continuousOn
  · intro ⟨z₀, v₀⟩ hp
    have hz₀ : z₀ ∈ Ω := hp.1
    refine ContinuousAt.continuousWithinAt ?_
    rw [Metric.continuousAt_iff]
    intro ε hε
    rcases eq_or_ne v₀ 0 with rfl | hv₀
    · set δ₀ := bdist Ω z₀
      have hδ₀_pos : 0 < δ₀ := bdist_pos_of_isBounded hn hD.isOpen hb hz₀
      let η : ℝ := min (δ₀ / 2) (ε * δ₀ / 4)
      have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos) (by positivity)
      refine ⟨η, hη_pos, ?_⟩
      rintro ⟨z, v⟩ hp_dist
      rw [Prod.dist_eq, max_lt_iff] at hp_dist
      rcases hp_dist with ⟨hz_dist, hv_dist⟩
      have hz_lt_δ₀ : dist z z₀ < δ₀ :=
        (hz_dist.trans_le (min_le_left _ _)).trans (half_lt_self hδ₀_pos)
      have hz_mem : z ∈ Ω := ball_bdist_subset_of_isOpen hD.isOpen hz₀ hz_lt_δ₀
      have hbd_half : δ₀ / 2 ≤ bdist Ω z := by
        have hlip := abs_bdist_sub_bdist_le Ω z z₀
        have hz_half : dist z z₀ < δ₀ / 2 := hz_dist.trans_le (min_le_left _ _)
        linarith [(abs_le.mp hlip).1]
      have hbd_pos : 0 < bdist Ω z := (half_pos hδ₀_pos).trans_le hbd_half
      have hgauge_le : dirSupportGauge Ω z v ≤ ‖v‖ / bdist Ω z := by
        rcases eq_or_ne v 0 with rfl | hv
        · simp [dirSupportGauge]
        · exact div_le_div_of_nonneg_left (norm_nonneg v) hbd_pos
            (bdist_le_dirRadius hD.isOpen hb hz_mem hv)
      have hv_norm : ‖v‖ < ε * δ₀ / 4 := by
        simpa [dist_zero_right] using hv_dist.trans_le (min_le_right _ _)
      have hdiv_eq : (ε * δ₀ / 4) / (δ₀ / 2) = ε / 2 := by
        rw [div_eq_iff (half_pos hδ₀_pos).ne']
        ring
      have hgauge_lt : dirSupportGauge Ω z v < ε := by
        calc dirSupportGauge Ω z v
            ≤ ‖v‖ / bdist Ω z := hgauge_le
          _ ≤ ‖v‖ / (δ₀ / 2) :=
              div_le_div_of_nonneg_left (norm_nonneg v) (half_pos hδ₀_pos) hbd_half
          _ < (ε * δ₀ / 4) / (δ₀ / 2) := div_lt_div_of_pos_right hv_norm (half_pos hδ₀_pos)
          _ = ε / 2 := hdiv_eq
          _ < ε := half_lt_self hε
      rw [dirSupportGauge_zero, Real.dist_eq, sub_zero,
        abs_of_nonneg (dirSupportGauge_nonneg Ω z v)]
      exact hgauge_lt
    · have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
      set R₀ := dirRadius Ω z₀ v₀
      have hR₀_pos : 0 < R₀ := dirRadius_pos hD.isOpen hb hz₀ hv₀
      set q₀ := dirSupportGauge Ω z₀ v₀
      have hq₀_pos : 0 < q₀ := div_pos hv₀_pos hR₀_pos
      obtain ⟨ℓ, c, _, hdisj, hatt⟩ :=
        exists_support_attaining_dirSupportGauge hb hD hs hz₀ hv₀
      let g : Cn n × Cn n → ℝ := fun p => ‖ℓ p.2‖ / ‖ℓ p.1 - c‖
      have hg_cont : ContinuousAt g (z₀, v₀) := by
        have hnum : ContinuousAt (fun p : Cn n × Cn n => ‖ℓ p.2‖) (z₀, v₀) :=
          ((ℓ.continuous.comp continuous_snd).norm).continuousAt
        have hden : ContinuousAt (fun p : Cn n × Cn n => ‖ℓ p.1 - c‖) (z₀, v₀) :=
          (((ℓ.continuous.comp continuous_fst).sub continuous_const).norm).continuousAt
        have hden_ne : ‖ℓ z₀ - c‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hdisj z₀ hz₀))
        exact hnum.div hden hden_ne
      obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousAt_iff.mp hg_cont ε hε
      let r : ℝ := max (R₀ / 2) (‖v₀‖ / (q₀ + ε / 2))
      have hr_pos : 0 < r := (half_pos hR₀_pos).trans_le (le_max_left _ _)
      have hqε_pos : 0 < q₀ + ε / 2 := add_pos hq₀_pos (half_pos hε)
      have hr_lt : r < R₀ := by
        refine max_lt (half_lt_self hR₀_pos) ?_
        rw [div_lt_iff₀ hqε_pos]
        have hqR : q₀ * R₀ = ‖v₀‖ := div_mul_cancel₀ ‖v₀‖ hR₀_pos.ne'
        have hεR : 0 < (ε / 2) * R₀ := mul_pos (half_pos hε) hR₀_pos
        linarith
      have hvr_le : ‖v₀‖ / r ≤ q₀ + ε / 2 := by
        rw [div_le_iff₀ hr_pos]
        have hr_ge : ‖v₀‖ / (q₀ + ε / 2) ≤ r := le_max_right _ _
        calc ‖v₀‖
            = (q₀ + ε / 2) * (‖v₀‖ / (q₀ + ε / 2)) := (mul_div_cancel₀ _ hqε_pos.ne').symm
          _ ≤ (q₀ + ε / 2) * r := mul_le_mul_of_nonneg_left hr_ge hqε_pos.le
      obtain ⟨η₂, hη₂_pos, hη₂⟩ := eventually_le_dirRadius hb hD.isOpen hz₀ hv₀ hr_pos hr_lt
      let η : ℝ := min η₁ (min η₂ ((ε / 2) * r))
      have hη_pos : 0 < η :=
        lt_min hη₁_pos (lt_min hη₂_pos (mul_pos (half_pos hε) hr_pos))
      refine ⟨η, hη_pos, ?_⟩
      rintro ⟨z, v⟩ hp_dist
      have hp_η₁ : dist (z, v) (z₀, v₀) < η₁ := hp_dist.trans_le (min_le_left _ _)
      rw [Prod.dist_eq, max_lt_iff] at hp_dist
      rcases hp_dist with ⟨hz_dist, hv_dist⟩
      have hz_η₂ : dist z z₀ < η₂ :=
        hz_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hv_η₂ : dist v v₀ < η₂ :=
        hv_dist.trans_le ((min_le_right _ _).trans (min_le_left _ _))
      have hv_εr : dist v v₀ < (ε / 2) * r :=
        hv_dist.trans_le ((min_le_right _ _).trans (min_le_right _ _))
      obtain ⟨hz_mem, _, hr_dir⟩ := hη₂ z v hz_η₂ hv_η₂
      have hg_close : |g (z, v) - q₀| < ε := by
        have h1 : dist (g (z, v)) (g (z₀, v₀)) < ε := hη₁ hp_η₁
        have hg0 : g (z₀, v₀) = q₀ := hatt.symm
        rwa [hg0, Real.dist_eq] at h1
      have hlo : q₀ - ε < dirSupportGauge Ω z v := by
        have h1 : q₀ - ε < g (z, v) := by linarith [(abs_lt.mp hg_close).1]
        have h2 : g (z, v) ≤ dirSupportGauge Ω z v :=
          ratio_le_dirSupportGauge hD.isOpen hb hz_mem hdisj v
        exact h1.trans_le h2
      have hv_lt : ‖v‖ < ‖v₀‖ + (ε / 2) * r := by
        have htri : ‖v‖ - ‖v₀‖ ≤ ‖v - v₀‖ := norm_sub_norm_le v v₀
        rw [dist_eq_norm] at hv_εr
        linarith
      have hhi : dirSupportGauge Ω z v < q₀ + ε := by
        calc dirSupportGauge Ω z v
            = ‖v‖ / dirRadius Ω z v := rfl
          _ ≤ ‖v‖ / r := div_le_div_of_nonneg_left (norm_nonneg v) hr_pos hr_dir
          _ < (‖v₀‖ + (ε / 2) * r) / r := div_lt_div_of_pos_right hv_lt hr_pos
          _ = ‖v₀‖ / r + ε / 2 := by rw [add_div, mul_div_cancel_right₀ _ hr_pos.ne']
          _ ≤ (q₀ + ε / 2) + ε / 2 := add_le_add hvr_le le_rfl
          _ = q₀ + ε := by ring
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩

/-- [lem:support-norm] **Lemma 2.1** (The supporting norm). Suppose that `Ω ⊂ ℂⁿ` is a bounded
domain (`hb : Bornology.IsBounded Ω`, `hD : IsDomain Ω`, per §2 standing convention) and every
boundary point admits a complex support (`hs : HasComplexSupports Ω`). Let `ℋ` be the family of all
complex affine hyperplanes `{w : ℓ w = c}` (`ℓ ≠ 0`) disjoint from `Ω` (`∀ w ∈ Ω, ℓ w ≠ c`). Then:
1. For all `z ∈ Ω` and `v ∈ ℂⁿ`, `q^{(1)}_Ω(z; v) = sup_{H ∈ ℋ} ‖ℓ_H v‖ / ‖ℓ_H z - c_H‖`.
2. For each `z ∈ Ω`, `q^{(1)}_Ω(z; ·)` is a complex norm on `ℂⁿ` (subadditive, complex-homogeneous,
 and strictly positive away from `0`).
3. `q^{(1)}_Ω` is continuous on `Ω × ℂⁿ`. -/
theorem lem_2_1 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasComplexSupports Ω) :
    (∀ z ∈ Ω, ∀ v : Cn n,
      dirSupportGauge Ω z v =
        sSup {r : ℝ | ∃ (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ),
          ℓ ≠ 0 ∧ (∀ w ∈ Ω, ℓ w ≠ c) ∧ r = ‖ℓ v‖ / ‖ℓ z - c‖}) ∧
    (∀ z ∈ Ω, ∀ u v : Cn n,
      dirSupportGauge Ω z (u + v) ≤ dirSupportGauge Ω z u + dirSupportGauge Ω z v) ∧
    (∀ z ∈ Ω, ∀ (a : ℂ) (v : Cn n),
      dirSupportGauge Ω z (a • v) = ‖a‖ * dirSupportGauge Ω z v) ∧
    (∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → 0 < dirSupportGauge Ω z v) ∧
    ContinuousOn (fun p : Cn n × Cn n => dirSupportGauge Ω p.1 p.2) (Ω ×ˢ Set.univ) := by
  have h2 := lem_2_1_2 Ω hb hD hs
  exact ⟨lem_2_1_1 Ω hb hD hs, h2.1, h2.2.1, h2.2.2, lem_2_1_3 Ω hb hD hs⟩

end CConvexGromov.Paper
