import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Metric

/-!
# Proposition 15.6: The Smallest Directional Power

Paper, §15.2, Proposition 15.6 (`[prop:m-at-least-2]`): if a bounded domain `D ⋐ ℂⁿ` (`n ≥ 2`)
satisfies the directional power bound `(1.4)` (`DirPowerBound m D`) for some `m > 0`, then
`m ≥ 2`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Paper

open scoped InnerProductSpace

/-- In `ℂⁿ` (`n ≥ 2`), every vector admits a unit vector complex-orthogonal to it. -/
private lemma exists_unit_orthogonal_cn {n : ℕ} (hn : 2 ≤ n) (u : Cn n) :
    ∃ v : Cn n, ‖v‖ = 1 ∧ ⟪u, v⟫_ℂ = 0 := by
  let e₀ : Cn n := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : Cn n := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  by_cases h0 : ⟪u, e₀⟫_ℂ = 0
  · exact ⟨e₀, he₀, h0⟩
  · let w : Cn n := ⟪u, e₁⟫_ℂ • e₀ - ⟪u, e₀⟫_ℂ • e₁
    have hw_orth : ⟪u, w⟫_ℂ = 0 := by
      simp only [w, inner_sub_right, inner_smul_right]
      ring
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h_in : ⟪e₁, w⟫_ℂ = 0 := by simp [hw0]
      have he₁₀ : ⟪e₁, e₀⟫_ℂ = 0 := by
        rw [← inner_conj_symm, he₀₁, map_zero]
      have he₁₁ : ⟪e₁, e₁⟫_ℂ = 1 := by
        simp [e₁]
      have h_calc : ⟪e₁, w⟫_ℂ = -⟪u, e₀⟫_ℂ := by
        simp only [w, inner_sub_right, inner_smul_right, he₁₀, he₁₁]
        ring
      exact h0 (neg_eq_zero.mp (h_calc.symm.trans h_in))
    refine ⟨((‖w‖ : ℂ)⁻¹) • w, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    · rw [inner_smul_right, hw_orth, mul_zero]

/-- [prop:m-at-least-2] **Proposition 15.6** (the smallest directional power). If a bounded
domain `D ⋐ ℂⁿ`, `n ≥ 2`, satisfies the directional power bound `(1.4)` (`DirPowerBound m D`) for
some `m > 0`, then `m ≥ 2`. -/
theorem prop_15_6 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsDomain D)
    (m : ℝ) (hm : 0 < m) (h : DirPowerBound m D) :
    2 ≤ m := by
  by_contra hm_ge
  have hm_lt : m < 2 := lt_of_not_ge hm_ge
  rcases h with ⟨C₀, t₀, hC₀, ht₀, hpow⟩
  have hn1 : 1 ≤ n := by omega
  obtain ⟨a, ha⟩ := hD.nonempty
  let R : ℝ := bdist D a
  have hR : 0 < R := bdist_pos_of_isBounded hn1 hD.isOpen hb ha
  have hball : Metric.ball a R ⊆ D := ball_bdist_subset_of_isOpen hD.isOpen ha
  have hfr_ne : (frontier D).Nonempty := frontier_nonempty_of_isBounded hn1 hD.nonempty hb
  obtain ⟨p, hp_fr, hp_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne a
  have hpa_norm : ‖p - a‖ = R := by
    change ‖p - a‖ = bdist D a
    rw [bdist, hp_dist, dist_comm, dist_eq_norm]
  let ν : Cn n := ((R : ℂ)⁻¹) • (p - a)
  have hν_norm : ‖ν‖ = 1 := by
    dsimp [ν]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, hpa_norm,
      inv_mul_cancel₀ hR.ne']
  have hRν : (R : ℂ) • ν = p - a := by
    change (R : ℂ) • (((R : ℂ)⁻¹) • (p - a)) = p - a
    rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne'), one_smul]
  obtain ⟨v, hv_norm, hv_orth⟩ := exists_unit_orthogonal_cn hn ν
  have hv_ne : v ≠ 0 := by
    intro hv0
    have : ‖v‖ = 0 := by simp [hv0]
    linarith
  let q : ℝ := 2 / m - 1
  have hq : 0 < q := sub_pos.mpr ((one_lt_div hm).mpr hm_lt)
  let A : ℝ := R / (2 * C₀ ^ 2)
  have hA : 0 < A := div_pos hR (by positivity)
  let s : ℝ := A ^ (1 / q)
  have hs : 0 < s := Real.rpow_pos_of_pos hA (1 / q)
  let t : ℝ := min (R / 2) (min (t₀ / 2) s)
  have ht : 0 < t := lt_min (half_pos hR) (lt_min (half_pos ht₀) hs)
  have htR : t < R := (min_le_left _ _).trans_lt (half_lt_self hR)
  have htt₀ : t < t₀ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ht₀)
  have hts : t ≤ s := (min_le_right _ _).trans (min_le_right _ _)
  have hRt_pos : 0 < R - t := sub_pos.mpr htR
  let z : Cn n := a + ((R - t : ℝ) : ℂ) • ν
  have hz_norm_a : ‖z - a‖ = R - t := by
    have hz_sub_a : z - a = ((R - t : ℝ) : ℂ) • ν := by simp [z]
    rw [hz_sub_a, norm_smul, Complex.norm_real, Real.norm_of_nonneg hRt_pos.le, hν_norm, mul_one]
  have hzD : z ∈ D := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm, hz_norm_a]
    linarith
  have hz_sub_p : z - p = (-(t : ℂ)) • ν := by
    have h1 : z - p = ((R - t : ℝ) : ℂ) • ν - (p - a) := by
      dsimp [z]
      abel
    rw [h1, ← hRν, ← sub_smul]
    congr 1
    push_cast
    ring
  have hbd_le : bdist D z ≤ t := by
    calc bdist D z ≤ dist z p := bdist_le_dist_of_mem_frontier z hp_fr
      _ = ‖z - p‖ := dist_eq_norm z p
      _ = t := by
        rw [hz_sub_p, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht.le,
          hν_norm, mul_one]
  have hbd_lt_t₀ : bdist D z < t₀ := hbd_le.trans_lt htt₀
  have hdir_ge : Real.sqrt (R * t) ≤ dirRadius D z v := by
    refine le_dirRadius_of_isBounded hb hv_ne (Real.sqrt_pos.mpr (mul_pos hR ht)) ?_
    intro ζ hζ
    rw [hv_norm, Complex.ofReal_one, div_one]
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hdecomp : z + ζ • v - a = ((R - t : ℝ) : ℂ) • ν + ζ • v := by
      dsimp [z]
      abel
    have horth_step : ⟪((R - t : ℝ) : ℂ) • ν, ζ • v⟫_ℂ = 0 := by
      rw [inner_smul_left, inner_smul_right, hv_orth, mul_zero, mul_zero]
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
      (((R - t : ℝ) : ℂ) • ν) (ζ • v) horth_step
    have hn1_sq : ‖((R - t : ℝ) : ℂ) • ν‖ = R - t := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hRt_pos.le, hν_norm, mul_one]
    have hn2_sq : ‖ζ • v‖ = ‖ζ‖ := by
      rw [norm_smul, hv_norm, mul_one]
    rw [← hdecomp, hn1_sq, hn2_sq] at hpyth
    have hζ_sq : ‖ζ‖ ^ 2 < R * t := by
      have hsq := (sq_lt_sq₀ (norm_nonneg ζ) (Real.sqrt_nonneg (R * t))).mpr hζ
      rwa [Real.sq_sqrt (mul_pos hR ht).le] at hsq
    have hprod : 0 < t * (R - t) := mul_pos ht hRt_pos
    have hid : (R - t) ^ 2 + R * t = R ^ 2 - t * (R - t) := by ring
    have hnorm_sq_lt : ‖z + ζ • v - a‖ ^ 2 < R ^ 2 := by linarith
    exact (sq_lt_sq₀ (norm_nonneg _) hR.le).mp hnorm_sq_lt
  have hdir_le : dirRadius D z v ≤ C₀ * t ^ (1 / m) := by
    calc dirRadius D z v
        ≤ C₀ * bdist D z ^ (1 / m) := hpow z hzD hbd_lt_t₀ v hv_ne
      _ ≤ C₀ * t ^ (1 / m) := by
          refine mul_le_mul_of_nonneg_left ?_ hC₀.le
          exact Real.rpow_le_rpow (bdist_nonneg D z) hbd_le (by positivity)
  have hsqrt_le : Real.sqrt (R * t) ≤ C₀ * t ^ (1 / m) := hdir_ge.trans hdir_le
  have hsq : R * t ≤ C₀ ^ 2 * t ^ (2 / m) := by
    have h1 : (Real.sqrt (R * t)) ^ 2 ≤ (C₀ * t ^ (1 / m)) ^ 2 := by gcongr
    rw [Real.sq_sqrt (mul_pos hR ht).le, mul_pow, sq (t ^ (1 / m)), ← Real.rpow_add ht] at h1
    have hexp : 1 / m + 1 / m = 2 / m := by ring
    rwa [hexp] at h1
  have ht_split : t ^ (2 / m) = t * t ^ q := by
    have h1q : 1 + q = 2 / m := by dsimp [q]; ring
    rw [← h1q, Real.rpow_add ht, Real.rpow_one]
  have hR_le : R ≤ C₀ ^ 2 * t ^ q := by
    have hmul : t * R ≤ t * (C₀ ^ 2 * t ^ q) := by
      calc t * R = R * t := mul_comm t R
        _ ≤ C₀ ^ 2 * t ^ (2 / m) := hsq
        _ = C₀ ^ 2 * (t * t ^ q) := by rw [ht_split]
        _ = t * (C₀ ^ 2 * t ^ q) := by ring
    exact le_of_mul_le_mul_left hmul ht
  have htq_le : t ^ q ≤ A := by
    calc t ^ q ≤ s ^ q := Real.rpow_le_rpow ht.le hts hq.le
      _ = (A ^ (1 / q)) ^ q := rfl
      _ = A ^ ((1 / q) * q) := (Real.rpow_mul hA.le (1 / q) q).symm
      _ = A ^ (1 : ℝ) := by rw [one_div_mul_cancel hq.ne']
      _ = A := Real.rpow_one A
  have hR_half : C₀ ^ 2 * t ^ q ≤ R / 2 := by
    calc C₀ ^ 2 * t ^ q ≤ C₀ ^ 2 * A := by gcongr
      _ = C₀ ^ 2 * (R / (2 * C₀ ^ 2)) := rfl
      _ = R / 2 := by
        have hC₀_sq : C₀ ^ 2 ≠ 0 := pow_ne_zero 2 hC₀.ne'
        field_simp [hC₀_sq]
  linarith

end CConvexGromov.Paper
