import CConvexGromov.Standard.NpzCaratheodory.Basic
import CConvexGromov.Paper.S18.Lem_18_15_7
import CConvexGromov.Paper.S18.Lem_18_11
import Mathlib.Analysis.Convex.Contractible

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-bieberbach]` Bieberbach's inequality `|a₂| ≤ 2`: for `ψ` injective holomorphic on the
unit disc with `ψ 0 = 0`, `ψ' 0 = 1`, the function `u = dslope ψ 0` (`ψ z = z u z`) has
`|u'(0)| ≤ 2`. -/
theorem lem_18_15_8 {ψ : ℂ → ℂ} (hψ : DifferentiableOn ℂ ψ (ball 0 1)) (hinj : InjOn ψ (ball 0 1))
    (h0 : ψ 0 = 0) (h1 : deriv ψ 0 = 1) :
    ‖deriv (dslope ψ 0) 0‖ ≤ 2 := by
  have h0mem : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  have hnhds : ball (0 : ℂ) 1 ∈ nhds (0 : ℂ) := isOpen_ball.mem_nhds h0mem
  have hsc : IsSimplyConnected (ball (0 : ℂ) 1) := by
    have : ContractibleSpace (ball (0 : ℂ) 1) :=
      (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, h0mem⟩
    exact (inferInstance : SimplyConnectedSpace (ball (0 : ℂ) 1))
  obtain ⟨u, hu⟩ : ∃ u : ℂ → ℂ, u = dslope ψ 0 := ⟨_, rfl⟩
  rw [← hu]
  have hud : DifferentiableOn ℂ u (ball 0 1) := by
    rw [hu]
    exact (Complex.differentiableOn_dslope hnhds).mpr hψ
  have hu0 : u 0 = 1 := by rw [hu, dslope_same, h1]
  have hψu : ∀ z, ψ z = z * u z := by
    intro z
    have h3 := sub_smul_dslope ψ 0 z
    rw [← hu] at h3
    simp only [sub_zero, smul_eq_mul, h0] at h3
    exact h3.symm
  have hune : ∀ z ∈ ball (0 : ℂ) 1, u z ≠ 0 := by
    intro z hz hz0
    by_cases hzz : z = 0
    · rw [hzz, hu0] at hz0
      exact one_ne_zero hz0
    · apply hzz
      apply hinj hz h0mem
      rw [hψu z, hz0, mul_zero, h0]
  obtain ⟨h, hhd, hh⟩ := lem_18_11 isOpen_ball hsc hud hune
  have hh0 : h 0 ^ 2 = 1 := by rw [hh 0 h0mem, hu0]
  have hhne : ∀ z ∈ ball (0 : ℂ) 1, h z ≠ 0 := by
    intro z hz hz0
    apply hune z hz
    rw [← hh z hz, hz0]
    simp
  -- `q = h 0 / h` is a holomorphic branch of `u ^ (-1/2)` with `q 0 = 1`
  obtain ⟨q, hq⟩ : ∃ q : ℂ → ℂ, q = fun w => h 0 / h w := ⟨_, rfl⟩
  have hqd : DifferentiableOn ℂ q (ball 0 1) := by
    rw [hq]
    exact (differentiableOn_const _).div hhd hhne
  have hq0 : q 0 = 1 := by
    rw [hq]
    exact div_self (hhne 0 h0mem)
  have hqu : ∀ w ∈ ball (0 : ℂ) 1, q w ^ 2 * u w = 1 := by
    intro w hw
    have h3 := hhne w hw
    rw [hq, ← hh w hw]
    simp only
    rw [div_pow, hh0]
    field_simp
  have hsq : ∀ z ∈ ball (0 : ℂ) 1, z ^ 2 ∈ ball (0 : ℂ) 1 := by
    intro z hz
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg z) hz two_ne_zero
  obtain ⟨k, hk⟩ : ∃ k : ℂ → ℂ, k = dslope q 0 := ⟨_, rfl⟩
  have hkd : DifferentiableOn ℂ k (ball 0 1) := by
    rw [hk]
    exact (Complex.differentiableOn_dslope hnhds).mpr hqd
  have hk0 : k 0 = deriv q 0 := by rw [hk, dslope_same]
  have hqk : ∀ w, q w = 1 + w * k w := by
    intro w
    have h3 := sub_smul_dslope q 0 w
    rw [← hk] at h3
    simp only [sub_zero, smul_eq_mul, hq0] at h3
    rw [h3]
    ring
  obtain ⟨φ, hφdef⟩ : ∃ φ : ℂ → ℂ, φ = fun z => z * k (z ^ 2) := ⟨_, rfl⟩
  have hkc : ∀ z ∈ ball (0 : ℂ) 1, DifferentiableAt ℂ (fun z : ℂ => k (z ^ 2)) z := by
    intro z hz
    have h3 : DifferentiableAt ℂ k (z ^ 2) :=
      hkd.differentiableAt (isOpen_ball.mem_nhds (hsq z hz))
    have h4 : DifferentiableAt ℂ (fun z : ℂ => z ^ 2) z := differentiableAt_id.pow 2
    exact h3.comp z h4
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    intro z hz
    rw [hφdef]
    exact (differentiableAt_id.mul (hkc z hz)).differentiableWithinAt
  have hφ0 : deriv φ 0 = deriv q 0 := by
    have h4 := (hasDerivAt_id (0 : ℂ)).mul (hkc 0 h0mem).hasDerivAt
    have h5 : HasDerivAt φ (1 * k (0 ^ 2) + id 0 * deriv (fun z : ℂ => k (z ^ 2)) 0) 0 := by
      rw [hφdef]
      exact h4
    rw [h5.deriv, ← hk0]
    simp
  have hG : ∀ z : ℂ, z ≠ 0 → z⁻¹ + φ z = z⁻¹ * q (z ^ 2) := by
    intro z hz
    rw [hqk (z ^ 2), hφdef]
    field_simp
  have hinjG : InjOn (fun z : ℂ => z⁻¹ + φ z) (ball 0 1 \ {0}) := by
    rintro z1 ⟨hz1, hz1'⟩ z2 ⟨hz2, hz2'⟩ heq
    have hz10 : z1 ≠ 0 := hz1'
    have hz20 : z2 ≠ 0 := hz2'
    simp only at heq
    rw [hG z1 hz10, hG z2 hz20] at heq
    have hs1 := hqu _ (hsq z1 hz1)
    have hs2 := hqu _ (hsq z2 hz2)
    have ha : (z1⁻¹ * q (z1 ^ 2)) ^ 2 * ψ (z1 ^ 2) = 1 := by
      rw [hψu]
      calc (z1⁻¹ * q (z1 ^ 2)) ^ 2 * (z1 ^ 2 * u (z1 ^ 2))
          = (z1⁻¹ * z1) ^ 2 * (q (z1 ^ 2) ^ 2 * u (z1 ^ 2)) := by ring
        _ = 1 := by rw [hs1, inv_mul_cancel₀ hz10]; ring
    have hb : (z2⁻¹ * q (z2 ^ 2)) ^ 2 * ψ (z2 ^ 2) = 1 := by
      rw [hψu]
      calc (z2⁻¹ * q (z2 ^ 2)) ^ 2 * (z2 ^ 2 * u (z2 ^ 2))
          = (z2⁻¹ * z2) ^ 2 * (q (z2 ^ 2) ^ 2 * u (z2 ^ 2)) := by ring
        _ = 1 := by rw [hs2, inv_mul_cancel₀ hz20]; ring
    rw [heq] at ha
    have hne : (z2⁻¹ * q (z2 ^ 2)) ^ 2 ≠ 0 := by
      intro h
      rw [h, zero_mul] at hb
      exact zero_ne_one hb
    have hψeq : ψ (z1 ^ 2) = ψ (z2 ^ 2) := mul_left_cancel₀ hne (ha.trans hb.symm)
    have hsqeq : z1 ^ 2 = z2 ^ 2 := hinj (hsq z1 hz1) (hsq z2 hz2) hψeq
    rcases eq_or_eq_neg_of_sq_eq_sq _ _ hsqeq with h | h
    · exact h
    · exfalso
      rw [hsqeq, h, inv_neg, neg_mul] at heq
      have h3 : z2⁻¹ * q (z2 ^ 2) = 0 := by linear_combination (-1 / 2 : ℂ) * heq
      exact hne (by rw [h3]; simp)
  have h7 := lem_18_15_7 hφd hinjG
  rw [hφ0] at h7
  have hqd0 : HasDerivAt q (deriv q 0) 0 := (hqd.differentiableAt hnhds).hasDerivAt
  have hud0 : HasDerivAt u (deriv u 0) 0 := (hud.differentiableAt hnhds).hasDerivAt
  have hprod := (hqd0.pow 2).mul hud0
  have hconst : (fun w => q w ^ 2 * u w) =ᶠ[nhds 0] fun _ => (1 : ℂ) := by
    filter_upwards [hnhds] with w hw using hqu w hw
  have hz := hprod.unique ((hasDerivAt_const (0 : ℂ) (1 : ℂ)).congr_of_eventuallyEq hconst)
  simp only [Pi.pow_apply] at hz
  rw [hq0, hu0] at hz
  norm_num at hz
  have h8 : deriv u 0 = -2 * deriv q 0 := by linear_combination hz
  rw [h8, norm_mul, norm_neg, Complex.norm_ofNat]
  linarith

end CConvexGromov.Paper
