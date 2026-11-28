import CConvexGromov.Standard.NpzCaratheodory.Basic
import CConvexGromov.Paper.S18.Lem_18_15_6

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- Second order Taylor bound at `0` on a smaller closed disc. -/
private lemma exists_taylor_bound {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1)) {r : ℝ}
    (hr1 : r < 1) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ z : ℂ, ‖z‖ < r → ‖φ z - φ 0 - deriv φ 0 * z‖ ≤ M * ‖z‖ ^ 2 := by
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnhds : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds h0mem
  obtain ⟨e, he⟩ : ∃ e : ℂ → ℂ, e = fun z => φ z - φ 0 - deriv φ 0 * z := ⟨_, rfl⟩
  have hed : DifferentiableOn ℂ e (ball 0 1) := by
    rw [he]
    exact (hφ.sub_const _).sub (differentiableOn_id.const_mul _)
  have he0 : e 0 = 0 := by simp [he]
  have hde : deriv e 0 = 0 := by
    have h3 := (hφ.differentiableAt hnhds).hasDerivAt
    have h4 : HasDerivAt e (deriv φ 0 - deriv φ 0 * 1) 0 := by
      rw [he]
      exact (h3.sub_const _).sub ((hasDerivAt_id (0 : ℂ)).const_mul _)
    rw [h4.deriv]
    ring
  obtain ⟨e1, he1⟩ : ∃ e1 : ℂ → ℂ, e1 = dslope e 0 := ⟨_, rfl⟩
  have he1d : DifferentiableOn ℂ e1 (ball 0 1) := by
    rw [he1]
    exact (Complex.differentiableOn_dslope hnhds).mpr hed
  have he10 : e1 0 = 0 := by rw [he1, dslope_same, hde]
  obtain ⟨e2, he2⟩ : ∃ e2 : ℂ → ℂ, e2 = dslope e1 0 := ⟨_, rfl⟩
  have he2d : DifferentiableOn ℂ e2 (ball 0 1) := by
    rw [he2]
    exact (Complex.differentiableOn_dslope hnhds).mpr he1d
  have hfac : ∀ z, e z = z * (z * e2 z) := by
    intro z
    have h3 := sub_smul_dslope e 0 z
    have h4 := sub_smul_dslope e1 0 z
    rw [← he1] at h3
    rw [← he2] at h4
    simp only [sub_zero, smul_eq_mul, he0, he10] at h3 h4
    rw [h4, h3]
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) r).exists_bound_of_continuousOn
    (he2d.continuousOn.mono (closedBall_subset_ball hr1))
  refine ⟨max C 0, le_max_right _ _, fun z hz => ?_⟩
  have h5 : ‖e2 z‖ ≤ max C 0 :=
    (hC z (mem_closedBall_zero_iff.mpr hz.le)).trans (le_max_left _ _)
  have h6 : e z = φ z - φ 0 - deriv φ 0 * z := by rw [he]
  rw [← h6, hfac z, norm_mul, norm_mul]
  have h7 : 0 ≤ ‖z‖ * ‖z‖ := mul_nonneg (norm_nonneg z) (norm_nonneg z)
  nlinarith [mul_le_mul_of_nonneg_left h5 h7]

/-- `[lem:R-area]` Area theorem, first coefficient: if `z ↦ z⁻¹ + φ(z)` is injective on the
punctured unit disc, `φ` holomorphic on the disc, then `|φ'(0)| ≤ 1`. -/
theorem lem_18_15_7 {φ : ℂ → ℂ} (hφ : DifferentiableOn ℂ φ (ball 0 1))
    (hinj : InjOn (fun z : ℂ => z⁻¹ + φ z) (ball 0 1 \ {0})) :
    ‖deriv φ 0‖ ≤ 1 := by
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = ‖deriv φ 0‖ := ⟨_, rfl⟩
  have hB0 : 0 ≤ B := hB ▸ norm_nonneg _
  have main : ∀ r : ℝ, 0 < r → r < 1 → B ^ 2 * r ^ 2 ≤ 1 / r ^ 2 := by
    intro r hr0 hr1
    obtain ⟨M, hM, hbound⟩ := exists_taylor_bound hφ hr1
    obtain ⟨N, hN⟩ : ∃ N : ℝ, N = 2 * ‖deriv φ 0‖ ^ 2 + (1 + ‖deriv φ 0‖) * M := ⟨_, rfl⟩
    have hN0 : 0 ≤ N := by
      rw [hN]
      positivity
    obtain ⟨K, hK⟩ : ∃ K : ℝ, K = 17 * N + 1 := ⟨_, rfl⟩
    have hK1 : 1 ≤ K := by linarith
    by_contra hcon
    rw [not_le] at hcon
    obtain ⟨δ, hδ⟩ : ∃ δ : ℝ, δ = B ^ 2 * r ^ 2 - 1 / r ^ 2 := ⟨_, rfl⟩
    have hδ0 : 0 < δ := by
      rw [hδ]
      exact sub_pos.mpr hcon
    obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 2 * K + 3 * B ^ 2 + 1 := ⟨_, rfl⟩
    have hC0 : 0 < C := by
      rw [hC]
      positivity
    obtain ⟨ρ, hρ0, hρa, hρb, hρc, hρd⟩ : ∃ ρ : ℝ, 0 < ρ ∧ ρ * (4 * B + 1) ≤ 1 ∧ ρ * K ≤ 1 ∧
        ρ ≤ r / 3 ∧ ρ * C ≤ δ := by
      refine ⟨min (min (1 / (4 * B + 1)) (1 / K)) (min (r / 3) (δ / C)), ?_, ?_, ?_, ?_, ?_⟩
      · exact lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))
      · rw [← le_div_iff₀ (by positivity)]
        exact (min_le_left _ _).trans (min_le_left _ _)
      · rw [← le_div_iff₀ (by positivity)]
        exact (min_le_left _ _).trans (min_le_right _ _)
      · exact (min_le_right _ _).trans (min_le_left _ _)
      · rw [← le_div_iff₀ hC0]
        exact (min_le_right _ _).trans (min_le_right _ _)
    have hρ1 : ρ ≤ 1 := le_trans (le_mul_of_one_le_right hρ0.le hK1) hρb
    have h1 : 4 * ‖deriv φ 0‖ * ρ ≤ 1 := by
      rw [← hB]
      linarith
    have h2 : (17 * N + 1) * ρ ≤ 1 := by
      rw [← hK]
      linarith
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x = K * ρ ^ 3 := ⟨_, rfl⟩
    have hx0 : 0 < x := by
      rw [hx]
      positivity
    have hx1 : x ≤ 1 := by
      have h3 : ρ ^ 2 ≤ 1 := pow_le_one₀ hρ0.le hρ1
      have h4 : K * ρ ^ 3 = ρ * K * ρ ^ 2 := by ring
      rw [hx, h4]
      exact (mul_le_mul hρb h3 (sq_nonneg ρ) zero_le_one).trans (by norm_num)
    obtain ⟨ρ', hρ'⟩ : ∃ ρ' : ℝ, ρ' = ρ * (1 + (17 * N + 1) * ρ ^ 3) := ⟨_, rfl⟩
    have hρ'x : ρ' = ρ * (1 + x) := by rw [hρ', hx, hK]
    have hρ'0 : 0 < ρ' := by
      rw [hρ'x]
      positivity
    have hρr : ρ' < r := by
      rw [hρ'x]
      linarith [mul_le_mul_of_nonneg_left (by linarith : 1 + x ≤ 2) hρ0.le]
    have h6 := lem_18_15_6 hφ hinj hr1 hM hbound hN hρ0 h1 h2 hρ' hρr
    have hnβ : ‖deriv φ 0 * (ρ : ℂ) ^ 2‖ = B * ρ ^ 2 := by
      rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ0.le, hB]
    rw [hnβ, ← hB] at h6
    have h7 : π * ((1 / ρ' ^ 2 - 1 / r ^ 2) + B ^ 2 * (r ^ 2 - ρ' ^ 2)) ≤
        π * (1 / ρ ^ 2 - B ^ 2 * ρ ^ 2) := by
      have e3 : π * (1 / ρ) ^ 2 * (1 - (B * ρ ^ 2) ^ 2) = π * (1 / ρ ^ 2 - B ^ 2 * ρ ^ 2) := by
        field_simp
      linarith
    have h8 := le_of_mul_le_mul_left h7 pi_pos
    have e0 : 1 - 1 / (1 + x) ^ 2 ≤ 2 * x := by
      have hpos : 0 < (1 + x) ^ 2 := by positivity
      rw [sub_le_comm, le_div_iff₀ hpos]
      nlinarith only [mul_nonneg hx0.le (sq_nonneg x), sq_nonneg x]
    have e1 : 1 / ρ ^ 2 - 1 / ρ' ^ 2 ≤ 2 * K * ρ := by
      have e4 : 1 / ρ ^ 2 - 1 / ρ' ^ 2 = 1 / ρ ^ 2 * (1 - 1 / (1 + x) ^ 2) := by
        rw [hρ'x]
        field_simp
      have e5 : 1 / ρ ^ 2 * (2 * x) = 2 * K * ρ := by
        rw [hx]
        field_simp
      rw [e4, ← e5]
      exact mul_le_mul_of_nonneg_left e0 (by positivity)
    have e2 : ρ' ^ 2 - ρ ^ 2 ≤ 3 * ρ := by
      have e6 : ρ' ^ 2 - ρ ^ 2 = ρ ^ 2 * (2 * x + x ^ 2) := by
        rw [hρ'x]
        ring
      have e7 : 2 * x + x ^ 2 ≤ 3 := by linarith [pow_le_one₀ (n := 2) hx0.le hx1]
      have e8 : ρ * ρ ≤ ρ * 1 := mul_le_mul_of_nonneg_left hρ1 hρ0.le
      rw [e6]
      linarith [mul_le_mul_of_nonneg_left e7 (sq_nonneg ρ), mul_le_mul_of_nonneg_left hρ1 hρ0.le]
    have e9 : B ^ 2 * (ρ' ^ 2 - ρ ^ 2) ≤ B ^ 2 * (3 * ρ) :=
      mul_le_mul_of_nonneg_left e2 (by positivity)
    have e10 : δ ≤ 2 * K * ρ + B ^ 2 * (3 * ρ) := by
      rw [hδ]
      linarith
    have e11 : 2 * K * ρ + B ^ 2 * (3 * ρ) = ρ * C - ρ := by
      rw [hC]
      ring
    linarith
  by_contra hcon
  rw [not_le, ← hB] at hcon
  have hBpos : 0 < B := by linarith
  have hr0 : 0 < (B + 1) / (2 * B) := by positivity
  have hr1 : (B + 1) / (2 * B) < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h3 := main _ hr0 hr1
  rw [le_div_iff₀ (by positivity)] at h3
  have h4 : B ^ 2 * ((B + 1) / (2 * B)) ^ 2 * ((B + 1) / (2 * B)) ^ 2 =
      ((B + 1) ^ 2 / (4 * B)) ^ 2 := by
    field_simp
    ring
  rw [h4] at h3
  have h5 : (B + 1) ^ 2 / (4 * B) ≤ 1 :=
    (pow_le_one_iff_of_nonneg (by positivity) (by norm_num)).mp h3
  rw [div_le_one (by positivity)] at h5
  nlinarith only [h5, mul_pos (sub_pos.mpr hcon) (sub_pos.mpr hcon)]

end CConvexGromov.Paper
