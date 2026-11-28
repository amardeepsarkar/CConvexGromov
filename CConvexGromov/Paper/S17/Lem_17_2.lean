import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Sobolev
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.Gagliardo
import CConvexGromov.Cited.Restriction

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 17, Lemma 17.2: Fractional Hardy estimate

Paper reference: Section 17, Lemma 17.2 (`[lem:fractional-hardy]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped ENNReal

section Helpers

open scoped InnerProductSpace NNReal

/-- Exterior-ball-in-cone geometry in a Lipschitz boundary chart: for `x ∈ D` at boundary distance
`d = dist x p < r_chart / 4` from `p ∈ frontier D`, stepping outward along `-e` by `d / 2` yields
an open ball of radius `c₀ * d` (`c₀ = 1 / (4 * (1 + K))`) contained strictly in `Dᶜ` whose
displacement vectors `h` from `x` satisfy `0 < ‖h‖ ≤ 2 * d`. -/
private lemma exterior_ball_of_lipschitzChart {n : ℕ} {D : Set (Cn n)} {p e : Cn n}
    {r_chart : ℝ} {K : ℝ≥0} (hp : p ∈ frontier D)
    (hchart : IsLipschitzBoundaryChart D p e r_chart K) {x : Cn n} (hx : x ∈ D)
    {d : ℝ} (hdist : dist x p = d) (hd_pos : 0 < d) (hd_lt : d < r_chart / 4) :
    ∃ h₀ : Cn n, ∀ h ∈ Metric.ball h₀ ((1 / (4 * (1 + (K : ℝ)))) * d),
      x + h ∈ Dᶜ ∧ 0 < ‖h‖ ∧ ‖h‖ ≤ 2 * d := by
  rcases hchart with ⟨hr_chart, he, g, hLip, hinv, hmem_iff⟩
  have hgp : g p = 0 := lipschitzChart_apply_eq_zero hp hr_chart he hLip hinv hmem_iff
  set c₀ : ℝ := 1 / (4 * (1 + (K : ℝ)))
  set t : ℝ := d / 2
  set y₀ : Cn n := p - (t : ℂ) • e
  set h₀ : Cn n := y₀ - x
  have hK_nn : 0 ≤ (K : ℝ) := NNReal.coe_nonneg K
  have h1K_pos : 0 < 1 + (K : ℝ) := by linarith
  have hc₀_le : c₀ ≤ 1 / 4 := by
    dsimp [c₀]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ht_pos : 0 < t := half_pos hd_pos
  have hte_norm : ‖(t : ℂ) • e‖ = t := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, he, mul_one]
  refine ⟨h₀, fun h hh_ball => ?_⟩
  set y : Cn n := x + h
  have hy_sub_y₀ : y - y₀ = h - h₀ := by
    dsimp [y, h₀]
    abel
  have hy_dist_y₀ : ‖y - y₀‖ < c₀ * d := by
    rw [hy_sub_y₀, ← dist_eq_norm]
    exact Metric.mem_ball.mp hh_ball
  have hc₀d_le : c₀ * d ≤ (1 / 4) * d := mul_le_mul_of_nonneg_right hc₀_le hd_pos.le
  have hy_sub_p : y - p = (y - y₀) - (t : ℂ) • e := by
    dsimp [y₀]
    abel
  have hy_ball_p : y ∈ Metric.ball p r_chart := by
    have hy_norm_p : ‖y - p‖ ≤ ‖y - y₀‖ + d / 2 := by
      calc ‖y - p‖ = ‖(y - y₀) - (t : ℂ) • e‖ := by rw [hy_sub_p]
        _ ≤ ‖y - y₀‖ + ‖(t : ℂ) • e‖ := norm_sub_le _ _
        _ = ‖y - y₀‖ + d / 2 := by rw [hte_norm]
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hy_compl : y ∈ Dᶜ := by
    change y ∉ D
    rw [hmem_iff y hy_ball_p]
    have hy₀_eq : y₀ = p + ((-t : ℝ) : ℂ) • e := by
      simp [y₀, sub_eq_add_neg]
    have hgy₀ : g y₀ = 0 := by
      rw [hy₀_eq, hinv p (-t), hgp]
    have hg_lip : |g y| ≤ (K : ℝ) * (c₀ * d) := by
      have h1 := hLip.dist_le_mul y y₀
      rw [hgy₀, Real.dist_eq, sub_zero, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hy_dist_y₀.le hK_nn)
    have hgy_ge : -((K : ℝ) * (c₀ * d)) ≤ g y := (abs_le.mp hg_lip).1
    have hre_te : (⟪e, (t : ℂ) • e⟫_ℂ).re = t := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he]
      simp
    have hre_yy₀ : (⟪e, y - y₀⟫_ℂ).re ≤ ‖y - y₀‖ := by
      calc (⟪e, y - y₀⟫_ℂ).re
          ≤ ‖⟪e, y - y₀⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖e‖ * ‖y - y₀‖ := norm_inner_le_norm _ _
        _ = ‖y - y₀‖ := by rw [he, one_mul]
    have hre_yp : (⟪e, y - p⟫_ℂ).re < c₀ * d - t := by
      rw [hy_sub_p, inner_sub_right, Complex.sub_re, hre_te]
      linarith
    have hc₀_cancel : (1 + (K : ℝ)) * (c₀ * d) = d / 4 := by
      dsimp [c₀]
      field_simp [h1K_pos.ne']
    dsimp [t] at hre_yp
    linarith
  have hh_pos : 0 < ‖h‖ := by
    refine norm_pos_iff.mpr fun hh0 => ?_
    apply hy_compl
    simpa [y, hh0] using hx
  have hh_le : ‖h‖ ≤ 2 * d := by
    have hh_decomp : h = ((y - y₀) - (t : ℂ) • e) + (p - x) := by
      dsimp [y, y₀]
      abel
    have hpx_norm : ‖p - x‖ = d := by
      rw [← dist_eq_norm, dist_comm, hdist]
    have hh_norm : ‖h‖ ≤ ‖y - y₀‖ + d / 2 + d := by
      calc ‖h‖ = ‖((y - y₀) - (t : ℂ) • e) + (p - x)‖ := by rw [← hh_decomp]
        _ ≤ ‖(y - y₀) - (t : ℂ) • e‖ + ‖p - x‖ := norm_add_le _ _
        _ ≤ (‖y - y₀‖ + ‖(t : ℂ) • e‖) + ‖p - x‖ := add_le_add_left (norm_sub_le _ _) _
        _ = ‖y - y₀‖ + d / 2 + d := by rw [hte_norm, hpx_norm]
    linarith
  exact ⟨hy_compl, hh_pos, hh_le⟩

/-- Pointwise fractional Hardy lower bound from an exterior ball of radius `c₀ * d` in `Dᶜ` at
distance `≤ 2 * d` from `x`. -/
private lemma pointwise_collar_gagliardo_bound {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs_pos : 0 < s)
    {D : Set (Cn n)} (hD_meas : MeasurableSet D) {f : L2Fn n}
    (hf : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ] 0) {x : Cn n}
    {d c₀ : ℝ} (hd_pos : 0 < d) (hc₀_pos : 0 < c₀)
    (hball : ∃ h₀ : Cn n, ∀ h ∈ Metric.ball h₀ (c₀ * d),
      x + h ∈ Dᶜ ∧ 0 < ‖h‖ ∧ ‖h‖ ≤ 2 * d) :
    let ω_n : ℝ := (volume (Metric.ball (0 : Cn n) 1)).toReal
    let c_collar : ℝ := (2 : ℝ) ^ (-(2 * (n : ℝ) + 2 * s)) * c₀ ^ (2 * n) * ω_n
    ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s)) ≤
      ENNReal.ofReal (c_collar⁻¹) *
        ∫⁻ h : Cn n,
          ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
            ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨h₀, hB⟩ := hball
  set B : Set (Cn n) := Metric.ball h₀ (c₀ * d)
  set g₁ : Cn n → ℂ := ((f : L2Fn n) : Cn n → ℂ)
  set ω_n : ℝ := (volume (Metric.ball (0 : Cn n) 1)).toReal
  set c_collar : ℝ := (2 : ℝ) ^ (-(2 * (n : ℝ) + 2 * s)) * c₀ ^ (2 * n) * ω_n
  have hvol1_pos : 0 < volume (Metric.ball (0 : Cn n) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hvol1_lt_top : volume (Metric.ball (0 : Cn n) 1) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos hvol1_pos.ne' hvol1_lt_top.ne
  have hω_ofReal : ENNReal.ofReal ω_n = volume (Metric.ball (0 : Cn n) 1) :=
    ENNReal.ofReal_toReal hvol1_lt_top.ne
  have hc_collar : 0 < c_collar := by
    dsimp [c_collar]
    positivity
  have hvol_B : volume B = ENNReal.ofReal ((c₀ * d) ^ (2 * n)) * ENNReal.ofReal ω_n := by
    dsimp [B]
    rw [MeasureTheory.Measure.addHaar_ball_of_pos volume h₀ (mul_pos hc₀_pos hd_pos),
      finrank_real_cn, hω_ofReal]
  classical
  let g₂ : Cn n → ℂ := fun y => if y ∈ D then g₁ y else 0
  have hg_eq : g₁ =ᵐ[volume] g₂ := by
    filter_upwards [(ae_restrict_iff' hD_meas.compl).mp hf] with y hy
    dsimp [g₂]
    split_ifs with hyD
    · rfl
    · exact hy hyD
  have h_shift : (fun h : Cn n => g₁ (x + h)) =ᵐ[volume] (fun h : Cn n => g₂ (x + h)) :=
    (measurePreserving_add_left volume x).quasiMeasurePreserving.ae_eq_comp hg_eq
  have hexp_nonpos : -(2 * (n : ℝ) + 2 * s) ≤ 0 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have _ := hn
  have h_ae_B : ∀ᵐ h ∂(volume.restrict B),
      ‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal ((2 * d) ^ (-(2 * (n : ℝ) + 2 * s))) ≤
        ‖g₁ (x + h) - g₁ x‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := by
    filter_upwards [ae_restrict_of_ae h_shift, ae_restrict_mem measurableSet_ball] with h hh_eq hhB
    rcases hB h hhB with ⟨hxh_compl, hh_pos, hh_le⟩
    have hxh_not_D : x + h ∉ D := hxh_compl
    have hg₁_zero : g₁ (x + h) = 0 := by
      rw [hh_eq]
      simp [g₂, hxh_not_D]
    rw [hg₁_zero, zero_sub, enorm_neg]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hh_pos hh_le hexp_nonpos)) zero_le
  have hd_algebra :
      ((2 * d) ^ (-(2 * (n : ℝ) + 2 * s))) * ((c₀ * d) ^ (2 * n) * ω_n) =
        c_collar * d ^ (-2 * s) := by
    have h1 : (2 * d) ^ (-(2 * (n : ℝ) + 2 * s)) =
        (2 : ℝ) ^ (-(2 * (n : ℝ) + 2 * s)) * d ^ (-(2 * (n : ℝ) + 2 * s)) :=
      Real.mul_rpow zero_le_two hd_pos.le
    have h2 : (c₀ * d) ^ (2 * n) = c₀ ^ (2 * n) * d ^ (2 * (n : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast d (2 * n), Nat.cast_mul, Nat.cast_ofNat]
    have h3 : d ^ (-(2 * (n : ℝ) + 2 * s)) * d ^ (2 * (n : ℝ)) = d ^ (-2 * s) := by
      rw [← Real.rpow_add hd_pos]
      congr 1
      ring
    calc ((2 * d) ^ (-(2 * (n : ℝ) + 2 * s))) * ((c₀ * d) ^ (2 * n) * ω_n)
        = ((2 : ℝ) ^ (-(2 * (n : ℝ) + 2 * s)) * c₀ ^ (2 * n) * ω_n) *
            (d ^ (-(2 * (n : ℝ) + 2 * s)) * d ^ (2 * (n : ℝ))) := by
          rw [h1, h2]
          ring
      _ = c_collar * d ^ (-2 * s) := by
          rw [h3]
  have h_lower :
      ENNReal.ofReal c_collar * (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s))) ≤
        ∫⁻ h : Cn n,
          ‖g₁ (x + h) - g₁ x‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := by
    calc ENNReal.ofReal c_collar * (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s)))
        = ‖g₁ x‖ₑ ^ 2 * (ENNReal.ofReal c_collar * ENNReal.ofReal (d ^ (-2 * s))) := by ring
      _ = ‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (c_collar * d ^ (-2 * s)) := by
            rw [← ENNReal.ofReal_mul hc_collar.le]
      _ = ‖g₁ x‖ₑ ^ 2 *
            ENNReal.ofReal (((2 * d) ^ (-(2 * (n : ℝ) + 2 * s))) * ((c₀ * d) ^ (2 * n) * ω_n)) := by
            rw [← hd_algebra]
      _ = (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal ((2 * d) ^ (-(2 * (n : ℝ) + 2 * s)))) *
            (ENNReal.ofReal ((c₀ * d) ^ (2 * n)) * ENNReal.ofReal ω_n) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
              ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hc₀_pos.le hd_pos.le) _)]
            ring
      _ = (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal ((2 * d) ^ (-(2 * (n : ℝ) + 2 * s)))) * volume B := by
            rw [← hvol_B]
      _ = ∫⁻ _ in B, ‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal ((2 * d) ^ (-(2 * (n : ℝ) + 2 * s))) :=
            (setLIntegral_const B _).symm
      _ ≤ ∫⁻ h in B, ‖g₁ (x + h) - g₁ x‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) :=
            lintegral_mono_ae h_ae_B
      _ ≤ ∫⁻ h : Cn n, ‖g₁ (x + h) - g₁ x‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) :=
            setLIntegral_le_lintegral B _
  calc ‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s))
      = 1 * (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s))) := (one_mul _).symm
    _ = ENNReal.ofReal (c_collar⁻¹ * c_collar) *
          (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s))) := by
          rw [inv_mul_cancel₀ hc_collar.ne', ENNReal.ofReal_one]
    _ = ENNReal.ofReal (c_collar⁻¹) *
          (ENNReal.ofReal c_collar * (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s)))) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc_collar.le), mul_assoc]
    _ ≤ ENNReal.ofReal (c_collar⁻¹) *
          ∫⁻ h : Cn n,
            ‖g₁ (x + h) - g₁ x‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) :=
          mul_le_mul_of_nonneg_left h_lower zero_le

/-- Scalar fractional Hardy bound in terms of `‖f‖²` and `gagliardoSeminormSqFn s f` for functions
vanishing a.e. outside a bounded Lipschitz domain `D`. -/
private lemma scalar_hardy_le_norm_add_gagliardo {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hb : Bornology.IsBounded D) (hD : IsDomain D) (hL : HasLipschitzBoundary D)
    {s : ℝ} (hs_pos : 0 < s) :
    ∃ M : ℝ, 0 < M ∧ ∀ f : L2Fn n,
      ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ] 0 →
      (∫⁻ x in D,
        ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal (bdist D x ^ (-2 * s))) ≤
        ENNReal.ofReal M * (ENNReal.ofReal (‖f‖ ^ 2) + gagliardoSeminormSqFn s f) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨r_chart, K, hr_chart, hunif⟩ := hL.exists_uniform_chart hb
  set δ₀ : ℝ := r_chart / 4
  set c₀ : ℝ := 1 / (4 * (1 + (K : ℝ)))
  set ω_n : ℝ := (volume (Metric.ball (0 : Cn n) 1)).toReal
  set c_collar : ℝ := (2 : ℝ) ^ (-(2 * (n : ℝ) + 2 * s)) * c₀ ^ (2 * n) * ω_n
  set M : ℝ := max (δ₀ ^ (-2 * s)) (c_collar⁻¹)
  have hδ₀_pos : 0 < δ₀ := by dsimp [δ₀]; positivity
  have hK_nn : 0 ≤ (K : ℝ) := NNReal.coe_nonneg K
  have hc₀_pos : 0 < c₀ := div_pos zero_lt_one (by linarith)
  have hvol1_pos : 0 < volume (Metric.ball (0 : Cn n) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hvol1_lt_top : volume (Metric.ball (0 : Cn n) 1) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos hvol1_pos.ne' hvol1_lt_top.ne
  have hc_collar_pos : 0 < c_collar := by
    dsimp [c_collar]
    positivity
  have hM_pos : 0 < M := lt_max_of_lt_left (Real.rpow_pos_of_pos hδ₀_pos _)
  have hfr_ne : (frontier D).Nonempty := frontier_nonempty_of_isBounded hn hD.nonempty hb
  refine ⟨M, hM_pos, fun f hf => ?_⟩
  have h_pt : ∀ x ∈ D,
      ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal (bdist D x ^ (-2 * s)) ≤
        ENNReal.ofReal M * ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 +
          ENNReal.ofReal M *
            ∫⁻ h : Cn n,
              ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
                ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := by
    intro x hx
    by_cases hbd : bdist D x < δ₀
    · have hd_pos : 0 < bdist D x := bdist_pos_of_isBounded hn hD.isOpen hb hx
      obtain ⟨p, hp_fr, hp_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
      obtain ⟨e, hchart_p⟩ := hunif p hp_fr
      have hball :=
        exterior_ball_of_lipschitzChart hp_fr hchart_p hx hp_dist.symm hd_pos hbd
      have hcol :=
        pointwise_collar_gagliardo_bound hn hs_pos hD.isOpen.measurableSet hf hd_pos hc₀_pos hball
      have hM2 : ENNReal.ofReal (c_collar⁻¹) ≤ ENNReal.ofReal M :=
        ENNReal.ofReal_le_ofReal (le_max_right _ _)
      refine (hcol.trans (mul_le_mul_of_nonneg_right hM2 zero_le)).trans ?_
      exact le_add_self
    · push Not at hbd
      have hrpow : bdist D x ^ (-2 * s) ≤ δ₀ ^ (-2 * s) :=
        Real.rpow_le_rpow_of_nonpos hδ₀_pos hbd (by linarith)
      have hM1 : ENNReal.ofReal (bdist D x ^ (-2 * s)) ≤ ENNReal.ofReal M :=
        ENNReal.ofReal_le_ofReal (hrpow.trans (le_max_left _ _))
      calc ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal (bdist D x ^ (-2 * s))
          ≤ ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal M :=
            mul_le_mul_of_nonneg_left hM1 zero_le
        _ = ENNReal.ofReal M * ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := mul_comm _ _
        _ ≤ ENNReal.ofReal M * ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 +
              ENNReal.ofReal M *
                ∫⁻ h : Cn n,
                  ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
                    ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) :=
            le_self_add
  have h_meas_1 : AEMeasurable
      (fun x : Cn n => ENNReal.ofReal M * ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) volume :=
    ((Lp.aestronglyMeasurable f).enorm.pow_const 2).const_mul (ENNReal.ofReal M)
  have h_ae_D : ∀ᵐ x ∂(volume.restrict D),
      ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal (bdist D x ^ (-2 * s)) ≤
        ENNReal.ofReal M * ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 +
          ENNReal.ofReal M *
            ∫⁻ h : Cn n,
              ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
                ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := by
    filter_upwards [ae_restrict_mem hD.isOpen.measurableSet] with x hx
    exact h_pt x hx
  calc (∫⁻ x in D,
        ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal (bdist D x ^ (-2 * s)))
      ≤ ∫⁻ x in D,
          (ENNReal.ofReal M * ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 +
            ENNReal.ofReal M *
              ∫⁻ h : Cn n,
                ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
                  ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))) :=
        lintegral_mono_ae h_ae_D
    _ ≤ ∫⁻ x : Cn n,
          (ENNReal.ofReal M * ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 +
            ENNReal.ofReal M *
              ∫⁻ h : Cn n,
                ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
                  ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))) :=
        setLIntegral_le_lintegral D _
    _ = (∫⁻ x : Cn n, ENNReal.ofReal M * ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) +
          ∫⁻ x : Cn n, ENNReal.ofReal M *
            ∫⁻ h : Cn n,
              ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
                ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) :=
        lintegral_add_left' h_meas_1 _
    _ = ENNReal.ofReal M * (∫⁻ x : Cn n, ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) +
          ENNReal.ofReal M * ∫⁻ x : Cn n,
            ∫⁻ h : Cn n,
              ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
                ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal M * (ENNReal.ofReal (‖f‖ ^ 2) + gagliardoSeminormSqFn s f) := by
        rw [L2Fn.lintegral_enorm_sq f, ← gagliardoSeminormSqFn_eq_swap s f, left_distrib]

end Helpers

/-- [lem:fractional-hardy] **Lemma 17.2** (Fractional Hardy estimate `(17.2)`). Let `D ⊂ ℂⁿ`
(`n ≥ 1`) be a bounded Lipschitz domain and `0 < s < 1/2`. Then there exists a constant `C > 0`,
depending only on `D`, `s`, `n`, and `q`, such that for every `(0,q)`-form `u` supported in `D`,
`∫⁻ x in D, (∑ I, ‖u_I(x)‖ₑ²) * δ_D(x)^{-2s} ≤ C * ‖u‖²_{H^s(D)}` in `ℝ≥0∞`. -/
theorem lem_17_2 {n q : ℕ} (hn : 1 ≤ n) (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hD : IsDomain D) (hL : HasLipschitzBoundary D) (s : ℝ) (hs : 0 < s ∧ s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : L2Form n q, SupportedIn D u →
      (∫⁻ x in D,
        (∑ I : MultiIdx n q, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) *
          ENNReal.ofReal (bdist D x ^ (-2 * s))) ≤
        ENNReal.ofReal C * restrSobolevNormSq D s u := by
  have hs1 : 0 < s ∧ s < 1 := ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨M, hM_pos, h_scalar⟩ := scalar_hardy_le_norm_add_gagliardo hn hb hD hL hs.1
  obtain ⟨_, c₂, _, hc₂_pos, h_gag⟩ :=
    gagliardoSeminormSq_equiv_of_core (q := q) s hs1 (Cited.gagliardo_equiv_core hn s hs1)
  obtain ⟨C_ext, hC_ext_pos, h_ext⟩ :=
    Cited.restriction_zeroExtension (q := q) D hb hD hL s hs
  refine ⟨M * c₂ * C_ext, by positivity, fun u hu => ?_⟩
  have h_w_meas : Measurable (fun x : Cn n => ENNReal.ofReal (bdist D x ^ (-2 * s))) :=
    ((continuous_bdist D).measurable.pow_const (-2 * s)).ennreal_ofReal
  have h_term_meas : ∀ I : MultiIdx n q, I ∈ (Finset.univ : Finset (MultiIdx n q)) →
      AEMeasurable (fun x : Cn n =>
        ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (bdist D x ^ (-2 * s))) (volume.restrict D) := by
    intro I _
    exact (((Lp.aestronglyMeasurable (u.ofLp I)).enorm.pow_const 2).restrict).mul
      h_w_meas.aemeasurable
  have h_sum_norm : ∑ I : MultiIdx n q, ENNReal.ofReal (‖u.ofLp I‖ ^ 2) =
      ENNReal.ofReal (‖u‖ ^ 2) := by
    rw [L2Form.norm_sq_eq_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
  calc (∫⁻ x in D,
        (∑ I : MultiIdx n q, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) *
          ENNReal.ofReal (bdist D x ^ (-2 * s)))
      = ∫⁻ x in D, ∑ I : MultiIdx n q,
          ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
            ENNReal.ofReal (bdist D x ^ (-2 * s)) := by
        refine lintegral_congr fun x => ?_
        exact Finset.sum_mul Finset.univ _ _
    _ = ∑ I : MultiIdx n q, ∫⁻ x in D,
          ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
            ENNReal.ofReal (bdist D x ^ (-2 * s)) :=
        lintegral_finsetSum' Finset.univ h_term_meas
    _ ≤ ∑ I : MultiIdx n q,
          ENNReal.ofReal M *
            (ENNReal.ofReal (‖u.ofLp I‖ ^ 2) + gagliardoSeminormSqFn s (u.ofLp I)) :=
        Finset.sum_le_sum fun I _ => h_scalar (u.ofLp I) (hu I)
    _ = ENNReal.ofReal M * (ENNReal.ofReal (‖u‖ ^ 2) + gagliardoSeminormSq s u) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, h_sum_norm]
        rfl
    _ ≤ ENNReal.ofReal M * (ENNReal.ofReal c₂ * sobolevNormSq s 0 u) :=
        mul_le_mul_of_nonneg_left (h_gag u).2 zero_le
    _ ≤ ENNReal.ofReal M *
          (ENNReal.ofReal c₂ * (ENNReal.ofReal C_ext * restrSobolevNormSq D s u)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (h_ext u hu) zero_le) zero_le
    _ = ENNReal.ofReal (M * c₂ * C_ext) * restrSobolevNormSq D s u := by
        rw [ENNReal.ofReal_mul (mul_nonneg hM_pos.le hc₂_pos.le),
          ENNReal.ofReal_mul hM_pos.le]
        ring

end CConvexGromov.Paper
