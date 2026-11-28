import CConvexGromov.Foundations.API.Bergman
import CConvexGromov.Paper.S18.Lem_18_15_14

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Metric Set Filter
open scoped InnerProductSpace

/-- `[lem:R-bk-support-frame]` Normalised complex support functionals at the boundary points
realising the minimal-basis radii: `L j (· - z)` omits the value `1` on `D`, `|L j (u j)| = 1/τ_j`,
and the matrix `L j (u k)` is lower triangular. -/
theorem lem_18_25_2 {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) (hsupp : HasComplexSupports D) {z : Cn n} (hz : z ∈ D)
    {u : Fin n → Cn n} (hu : IsMinimalBasisAt D z u) :
    ∃ L : Fin n → (Cn n →L[ℂ] ℂ), (∀ j, ∀ w ∈ D, L j (w - z) ≠ 1) ∧
      (∀ j, ‖L j (u j)‖ = (minimalBasisRadii D z u j)⁻¹) ∧
      ∀ j k, j < k → L j (u k) = 0 := by
  have hτ_pos : ∀ j : Fin n, 0 < minimalBasisRadii D z u j :=
    minimalBasisRadii_pos hn hD hb hz hu
  suffices hk : ∀ k : Fin n, ∃ L : Cn n →L[ℂ] ℂ, (∀ w ∈ D, L (w - z) ≠ 1) ∧
      ‖L (u k)‖ = (minimalBasisRadii D z u k)⁻¹ ∧ ∀ j, k < j → L (u j) = 0 by
    choose L h1 h2 h3 using hk
    exact ⟨L, h1, h2, h3⟩
  intro k
  have hfr : ∃ ζ : ℂ, ‖ζ‖ = dirRadius D z (u k) ∧ z + ζ • u k ∈ frontier D := by
    have hne : u k ≠ 0 := norm_ne_zero_iff.mp (by rw [hu.1.1 k]; exact one_ne_zero)
    obtain ⟨ζ, h1, h2⟩ := lem_18_15_14 hD hb hz hne
    refine ⟨ζ, h1, ?_⟩
    rwa [hu.1.1 k, Complex.ofReal_one, div_one] at h2
  obtain ⟨ζ_k, hζ_norm, hp_fr⟩ := hfr
  have hζ_norm' : ‖ζ_k‖ = minimalBasisRadii D z u k := hζ_norm
  have hζ_ne : ζ_k ≠ 0 := norm_ne_zero_iff.mp (hζ_norm' ▸ (hτ_pos k).ne')
  obtain ⟨ℓ, hℓ_supp⟩ := hsupp.exists_at hp_fr
  have hz_ne_p : ℓ z ≠ ℓ (z + ζ_k • u k) := hℓ_supp.apply_ne_of_mem hz
  have hprod_ne : ζ_k * ℓ (u k) ≠ 0 := by
    intro h0
    apply hz_ne_p
    rw [map_add, map_smul, smul_eq_mul, h0, add_zero]
  have hℓuk_ne : ℓ (u k) ≠ 0 := right_ne_zero_of_mul hprod_ne
  let L : Cn n →L[ℂ] ℂ := (ζ_k * ℓ (u k))⁻¹ • ℓ
  have hL_avoid : ∀ (w : Cn n) (ξ : ℂ), z + ξ • w ∈ D → ξ * L w ≠ 1 := by
    intro w ξ hmem h1
    apply hℓ_supp.apply_ne_of_mem hmem
    have hLw : L w = (ζ_k * ℓ (u k))⁻¹ * ℓ w := rfl
    rw [hLw] at h1
    have hmul : ξ * ℓ w = ζ_k * ℓ (u k) := by
      calc ξ * ℓ w = (ζ_k * ℓ (u k)) * (ξ * ((ζ_k * ℓ (u k))⁻¹ * ℓ w)) := by
            field_simp [hprod_ne]
        _ = ζ_k * ℓ (u k) := by rw [h1, mul_one]
    rw [map_add, map_smul, smul_eq_mul, hmul, map_add, map_smul, smul_eq_mul]
  have hL_le_gauge : ∀ w : Cn n, ‖L w‖ ≤ dirSupportGauge D z w := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw_ne
    · simp [dirSupportGauge]
    · unfold dirSupportGauge
      by_contra! hgt
      have hr_pos : 0 < dirRadius D z w :=
        (bdist_pos_of_isBounded hn hD hb hz).trans_le
          (bdist_le_dirRadius_of_bounded hD hb hz hw_ne)
      have hLw_pos : 0 < ‖L w‖ := (div_nonneg (norm_nonneg w) hr_pos.le).trans_lt hgt
      have hLw_ne : L w ≠ 0 := norm_ne_zero_iff.mp hLw_pos.ne'
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
      have hlt_r : ‖w‖ / ‖L w‖ < dirRadius D z w := by
        rw [div_lt_iff₀ hLw_pos, mul_comm]
        exact (div_lt_iff₀ hr_pos).mp hgt
      let ξ : ℂ := (‖w‖ : ℂ) / L w
      have hξ_lt : ‖ξ‖ < dirRadius D z w := by
        dsimp [ξ]
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
        exact hlt_r
      have hmem := mem_of_lt_dirRadius hξ_lt
      apply hL_avoid w (ξ / (‖w‖ : ℂ)) hmem
      dsimp [ξ]
      have hwn_c : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
      field_simp [hwn_c, hLw_ne]
  have hLuk_norm : ‖L (u k)‖ = (minimalBasisRadii D z u k)⁻¹ := by
    have hLuk : L (u k) = ζ_k⁻¹ := by
      change (ζ_k * ℓ (u k))⁻¹ * ℓ (u k) = ζ_k⁻¹
      field_simp [hζ_ne, hℓuk_ne]
    rw [hLuk, norm_inv, hζ_norm']
  -- Lower-triangularity: `L (u j) = 0` for all `j > k`.
  let S_ge : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => k ≤ j)
  let w₀ : Cn n := ∑ j ∈ S_ge, (starRingEnd ℂ (L (u j))) • u j
  have hw₀_sq : ‖w₀‖ ^ 2 = ∑ j ∈ S_ge, ‖L (u j)‖ ^ 2 := by
    have hinner : ⟪w₀, w₀⟫_ℂ = ∑ j ∈ S_ge, ((‖L (u j)‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [w₀]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_left, inner_smul_right, starRingEnd_self_apply,
          inner_self_eq_norm_sq_to_K, hu.1.1 j]
        simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro i _ hij
        rw [inner_smul_left, inner_smul_right, hu.1.2 hij.symm, mul_zero, mul_zero]
      · intro hj'
        exact absurd hj hj'
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have hre := congrArg Complex.re hinner
    simpa [sq] using hre
  have hk_mem : k ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
  have hw₀_sq_pos : 0 < ‖w₀‖ ^ 2 := by
    rw [hw₀_sq]
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖L (u j)‖) hk_mem)
    rw [hLuk_norm]
    exact sq_pos_of_pos (inv_pos.mpr (hτ_pos k))
  have hw₀_pos : 0 < ‖w₀‖ :=
    lt_of_pow_lt_pow_left₀ 2 (norm_nonneg w₀) (by simpa using hw₀_sq_pos)
  have hLw₀ : L w₀ = ((‖w₀‖ ^ 2 : ℝ) : ℂ) := by
    dsimp [w₀]
    rw [map_sum, hw₀_sq, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.map_smul, smul_eq_mul, mul_comm, Complex.mul_conj,
      Complex.normSq_eq_norm_sq]
  let w₁ : Cn n := ((‖w₀‖⁻¹ : ℝ) : ℂ) • w₀
  have hw₁_norm : ‖w₁‖ = 1 := by
    dsimp only [w₁]
    rw [norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg hw₀_pos.le,
      inv_mul_cancel₀ hw₀_pos.ne']
  have hw₁_orth : ∀ i : Fin n, i < k → ⟪u i, w₁⟫_ℂ = 0 := by
    intro i hik
    dsimp only [w₁, w₀]
    rw [inner_smul_right, inner_sum]
    have hsum0 : (∑ x ∈ S_ge, ⟪u i, (starRingEnd ℂ (L (u x))) • u x⟫_ℂ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
      have hij : i ≠ j := ne_of_lt (hik.trans_le hkj)
      rw [inner_smul_right, hu.1.2 hij, mul_zero]
    rw [hsum0, mul_zero]
  have hτ_le_w₁ : minimalBasisRadii D z u k ≤ dirRadius D z w₁ :=
    hu.2.2 k w₁ hw₁_norm hw₁_orth
  have hw₀_le_inv : ‖w₀‖ ≤ (minimalBasisRadii D z u k)⁻¹ := by
    have hLw₁_norm : ‖L w₁‖ = ‖w₀‖ := by
      dsimp only [w₁]
      rw [ContinuousLinearMap.map_smul, hLw₀, smul_eq_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, norm_inv, Real.norm_of_nonneg hw₀_pos.le,
        Real.norm_of_nonneg (sq_nonneg ‖w₀‖), sq, inv_mul_cancel_left₀ hw₀_pos.ne']
    rw [← hLw₁_norm]
    refine (hL_le_gauge w₁).trans ?_
    unfold dirSupportGauge
    rw [hw₁_norm, one_div]
    exact inv_anti₀ (hτ_pos k) hτ_le_w₁
  have hsum_le_uk : (∑ j ∈ S_ge, ‖L (u j)‖ ^ 2) ≤ ‖L (u k)‖ ^ 2 := by
    rw [← hw₀_sq, hLuk_norm]
    exact pow_le_pow_left₀ hw₀_pos.le hw₀_le_inv 2
  have hL_gt_zero : ∀ j : Fin n, k < j → L (u j) = 0 := by
    have hsplit_ge : S_ge = insert k (Finset.univ.filter (fun j : Fin n => k < j)) := by
      ext j
      simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
    have hk_not_gt : k ∉ Finset.univ.filter (fun j : Fin n => k < j) := by simp
    rw [hsplit_ge, Finset.sum_insert hk_not_gt] at hsum_le_uk
    have hgt_le_zero : (∑ j ∈ Finset.univ.filter (fun j : Fin n => k < j),
        ‖L (u j)‖ ^ 2) ≤ 0 := by linarith
    have hgt_eq_zero : (∑ j ∈ Finset.univ.filter (fun j : Fin n => k < j),
        ‖L (u j)‖ ^ 2) = 0 :=
      le_antisymm hgt_le_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hgt_eq_zero
    intro j hkj
    have hsq0 := hall0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj⟩)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  refine ⟨L, fun w hw => ?_, hLuk_norm, hL_gt_zero⟩
  have h := hL_avoid (w - z) 1 (by simpa using hw)
  rwa [one_mul] at h

end CConvexGromov.Paper
