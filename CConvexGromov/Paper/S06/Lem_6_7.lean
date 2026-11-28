import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Paper.S02.Lem_2_2
import CConvexGromov.Paper.S06.Lem_6_4
import CConvexGromov.Paper.S06.Lem_6_5

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 6.7: Lower Gromov-product estimate

Paper reference: Section 6.3.2, Lemma 6.7 (`[lem:lowerproduct]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped InnerProductSpace NNReal

private lemma ofLp_sum_cn {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cn n) (k : Fin n) :
    (∑ j ∈ s, f j).ofLp k = ∑ j ∈ s, (f j).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma clm_eq_inner {n : ℕ} (ℓ : Cn n →L[ℂ] ℂ) :
    ∃ w₀ : Cn n, ∀ u : Cn n, ℓ u = ⟪w₀, u⟫_ℂ := by
  let w₀ : Cn n := WithLp.toLp 2 (fun j : Fin n => star (ℓ (EuclideanSpace.single j (1 : ℂ))))
  refine ⟨w₀, fun u => ?_⟩
  have hu : u = ∑ j : Fin n, (u.ofLp j) • EuclideanSpace.single j (1 : ℂ) := by
    ext k
    rw [eq_comm, ofLp_sum_cn]
    simp
  conv_lhs => rw [hu]
  rw [map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, smul_eq_mul]
  simp [w₀]

/-- Radial lower bound `(6.5)` on `kobayashiDist Ω o w` in terms of `log (R / bdist Ω w)`. -/
private lemma radial_kobayashiDist_lower {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    {o : Cn n} (ho : o ∈ Ω) {R : ℝ} (hR_pos : 0 < R) :
    ∃ b₁ : ℝ, 0 ≤ b₁ ∧
      ∀ w ∈ Ω, (1 / 4 : ℝ) * Real.log (R / bdist Ω w) - b₁ ≤ kobayashiDist Ω o w := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  have hΩ : IsOpen Ω := hc.isOpen
  have hbo_pos : 0 < bdist Ω o := bdist_pos_of_isBounded hn hΩ hb ho
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded hn ⟨o, ho⟩ hb
  have hs : HasComplexSupports Ω := Cited.cconvex_hasComplexSupports Ω hb hc
  let b₁ : ℝ := max 0 ((1 / 4 : ℝ) * Real.log (R / bdist Ω o))
  refine ⟨b₁, le_max_left _ _, fun w hw => ?_⟩
  have hbw_pos : 0 < bdist Ω w := bdist_pos_of_isBounded hn hΩ hb hw
  obtain ⟨p_w, hpw_fr, hpw_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne w
  have hbw_eq : bdist Ω w = dist w p_w := hpw_dist
  obtain ⟨ℓ, hsupp⟩ := hs.exists_at hpw_fr
  have hℓ : ℓ ≠ 0 := hsupp.ne_zero
  have hdisj : ∀ z ∈ Ω, ℓ z ≠ ℓ p_w := fun _ hz => hsupp.apply_ne_of_mem hz
  obtain ⟨w₀, hw₀_apply⟩ := clm_eq_inner ℓ
  have hw₀_ne : w₀ ≠ 0 := by
    intro h0
    apply hℓ
    ext u
    simp [hw₀_apply u, h0]
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have hℓw_le : ‖ℓ w - ℓ p_w‖ ≤ ‖w₀‖ * bdist Ω w := by
    calc ‖ℓ w - ℓ p_w‖
        = ‖ℓ (w - p_w)‖ := by rw [← map_sub]
      _ = ‖⟪w₀, w - p_w⟫_ℂ‖ := by rw [hw₀_apply]
      _ ≤ ‖w₀‖ * ‖w - p_w‖ := norm_inner_le_norm w₀ (w - p_w)
      _ = ‖w₀‖ * bdist Ω w := by rw [← dist_eq_norm, ← hbw_eq]
  let c_q : ℂ := (ℓ o - ℓ p_w) / ((‖w₀‖ : ℂ) ^ 2)
  let q : Cn n := o - c_q • w₀
  have hw₀_c_ne : (‖w₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw₀_pos.ne'
  have hw₀_sq_ne : ((‖w₀‖ : ℂ) ^ 2) ≠ 0 := pow_ne_zero 2 hw₀_c_ne
  have hℓ_w₀ : ℓ w₀ = (‖w₀‖ : ℂ) ^ 2 := by
    rw [hw₀_apply, inner_self_eq_norm_sq_to_K]
    simp
  have hℓ_q : ℓ q = ℓ p_w := by
    dsimp [q, c_q]
    rw [map_sub, map_smul, smul_eq_mul, hℓ_w₀, div_mul_cancel₀ _ hw₀_sq_ne]
    ring
  have hq_not_mem : q ∉ Ω := fun hq => hdisj q hq hℓ_q
  have hbo_le_dist : bdist Ω o ≤ dist o q := by
    by_contra hlt
    push Not at hlt
    have hq_ball : q ∈ Metric.ball o (bdist Ω o) := by rwa [Metric.mem_ball, dist_comm]
    exact hq_not_mem (ball_bdist_subset ho hq_ball)
  have hdist_oq : dist o q = ‖ℓ o - ℓ p_w‖ / ‖w₀‖ := by
    dsimp [q, c_q]
    rw [dist_eq_norm, sub_sub_cancel, norm_smul, norm_div, norm_pow,
      Complex.norm_real, Real.norm_of_nonneg hw₀_pos.le]
    field_simp [hw₀_pos.ne']
  have hbo_mul : bdist Ω o * ‖w₀‖ ≤ ‖ℓ o - ℓ p_w‖ :=
    (le_div_iff₀ hw₀_pos).mp (hbo_le_dist.trans_eq hdist_oq)
  have hℓw_pos : 0 < ‖ℓ w - ℓ p_w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj w hw))
  have hrat : bdist Ω o / bdist Ω w ≤ ‖ℓ o - ℓ p_w‖ / ‖ℓ w - ℓ p_w‖ := by
    rw [div_le_div_iff₀ hbw_pos hℓw_pos]
    calc bdist Ω o * ‖ℓ w - ℓ p_w‖
        ≤ bdist Ω o * (‖w₀‖ * bdist Ω w) := mul_le_mul_of_nonneg_left hℓw_le hbo_pos.le
      _ = (bdist Ω o * ‖w₀‖) * bdist Ω w := by ring
      _ ≤ ‖ℓ o - ℓ p_w‖ * bdist Ω w := mul_le_mul_of_nonneg_right hbo_mul hbw_pos.le
  have hlog_le : Real.log (bdist Ω o / bdist Ω w) ≤ |Real.log (‖ℓ o - ℓ p_w‖ / ‖ℓ w - ℓ p_w‖)| :=
    (Real.log_le_log (div_pos hbo_pos hbw_pos) hrat).trans (le_abs_self _)
  have hk_lo : (1 / 4 : ℝ) * Real.log (bdist Ω o / bdist Ω w) ≤ kobayashiDist Ω o w :=
    (mul_le_mul_of_nonneg_left hlog_le (by norm_num)).trans
      (lem_2_2_3 Ω hb hc ℓ (ℓ p_w) hℓ hdisj o ho w hw)
  have hlog_split :
      Real.log (R / bdist Ω w) - Real.log (R / bdist Ω o) = Real.log (bdist Ω o / bdist Ω w) := by
    rw [Real.log_div hR_pos.ne' hbw_pos.ne', Real.log_div hR_pos.ne' hbo_pos.ne',
      Real.log_div hbo_pos.ne' hbw_pos.ne']
    ring
  have hb₁_ge : (1 / 4 : ℝ) * Real.log (R / bdist Ω o) ≤ b₁ := le_max_right _ _
  linarith

private lemma real_smul_eq_complex_smul {n : ℕ} (r : ℝ) (z : Cn n) :
    r • z = (r : ℂ) • z := by
  ext j
  simp [Complex.real_smul]

private lemma inner_re_real_smul_right {n : ℕ} (e z : Cn n) (r : ℝ) :
    (⟪e, r • z⟫_ℂ).re = r * (⟪e, z⟫_ℂ).re := by
  rw [real_smul_eq_complex_smul, inner_smul_right, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma inner_re_add_real_smul_unit {n : ℕ} {e : Cn n} (he : ‖e‖ = 1)
    (z c : Cn n) (t : ℝ) :
    (⟪e, z + (t : ℂ) • e - c⟫_ℂ).re = (⟪e, z - c⟫_ℂ).re + t := by
  have hsub : z + (t : ℂ) • e - c = (z - c) + (t : ℂ) • e := by abel
  rw [hsub, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he]
  simp

/-- Horizontal bridge bound `(6.15)` at common height `h` in a nested Lipschitz boundary chart. -/
private lemma chart_bridge_kobayashiDist_le {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {c e p_x p_y : Cn n} {r_small r_big h₀ h : ℝ} {L_lip : ℝ≥0} {φ : Cn n → ℝ}
    (he : ‖e‖ = 1) (hLip : LipschitzWith L_lip φ)
    (hinv : ∀ (z : Cn n) (t : ℝ), φ (z + (t : ℂ) • e) = φ z)
    (hchart : ∀ z ∈ Metric.ball c r_big, z ∈ Ω ↔ φ z < (⟪e, z - c⟫_ℂ).re)
    (hr_nest : r_small + 2 * h₀ ≤ r_big)
    (hpx_ball : p_x ∈ Metric.ball c r_small)
    (hpy_ball : p_y ∈ Metric.ball c r_small)
    (hpx_eq : (⟪e, p_x - c⟫_ℂ).re = φ p_x)
    (hpy_eq : (⟪e, p_y - c⟫_ℂ).re = φ p_y)
    (hh_pos : 0 < h) (hh_le : h ≤ h₀ / 2)
    (hlip_step : (L_lip : ℝ) * ‖p_x - p_y‖ ≤ h / 2) :
    kobayashiDist Ω (p_x + (h : ℂ) • e) (p_y + (h : ℂ) • e) ≤
      ‖p_x - p_y‖ / ((1 / (2 * (1 + (L_lip : ℝ)))) * h) := by
  let u : Cn n := p_x + (h : ℂ) • e
  let v : Cn n := p_y + (h : ℂ) • e
  let c₂ : ℝ := 1 / (2 * (1 + (L_lip : ℝ)))
  have hL_nn : 0 ≤ (L_lip : ℝ) := NNReal.coe_nonneg L_lip
  have hc₂_pos : 0 < c₂ := div_pos one_pos (by linarith)
  have hc₂_mul : c₂ * (2 * (1 + (L_lip : ℝ))) = 1 := one_div_mul_cancel (by linarith)
  have hc₂_le_one : c₂ ≤ 1 := by
    dsimp [c₂]
    rw [div_le_one (by linarith)]
    linarith
  have hvu : v - u = p_y - p_x := by
    dsimp [u, v]
    abel
  have hseg_bd : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      u + θ • (v - u) ∈ Ω ∧ c₂ * h ≤ bdist Ω (u + θ • (v - u)) := by
    intro θ hθ
    let p_θ : Cn n := (1 - θ) • p_x + θ • p_y
    let w_θ : Cn n := u + θ • (v - u)
    have hwθ_eq : w_θ = p_θ + (h : ℂ) • e := by
      change u + θ • (v - u) = p_θ + (h : ℂ) • e
      rw [hvu]
      dsimp [p_θ, u]
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have hpθ_ball : p_θ ∈ Metric.ball c r_small :=
      convex_ball c r_small hpx_ball hpy_ball (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    have hpθ_c : dist p_θ c < r_small := Metric.mem_ball.mp hpθ_ball
    have hwθ_pθ : dist w_θ p_θ = h := by
      rw [hwθ_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hh_pos.le, he, mul_one]
    have hwθ_c : dist w_θ c < r_small + h₀ / 2 := by
      have htri := dist_triangle w_θ p_θ c
      linarith
    have hwθ_ball : w_θ ∈ Metric.ball c r_big := Metric.mem_ball.mpr (by linarith)
    have hpθ_sub_c : p_θ - c = (1 - θ) • (p_x - c) + θ • (p_y - c) := by
      dsimp [p_θ]
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have hpθ_re : (⟪e, p_θ - c⟫_ℂ).re = (1 - θ) * φ p_x + θ * φ p_y := by
      rw [hpθ_sub_c, inner_add_right, Complex.add_re,
        inner_re_real_smul_right, inner_re_real_smul_right, hpx_eq, hpy_eq]
    have hpθ_px : dist p_θ p_x ≤ ‖p_x - p_y‖ := by
      have h1 : p_θ - p_x = θ • (p_y - p_x) := by
        dsimp [p_θ]
        simp only [smul_sub, sub_smul, one_smul]
        abel
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg hθ.1, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    have hpθ_py : dist p_θ p_y ≤ ‖p_x - p_y‖ := by
      have h1 : p_θ - p_y = (1 - θ) • (p_x - p_y) := by
        dsimp [p_θ]
        simp only [smul_sub, sub_smul, one_smul]
        abel
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hθ.1)
    have hφ_px : φ p_θ - φ p_x ≤ (L_lip : ℝ) * ‖p_x - p_y‖ := by
      calc φ p_θ - φ p_x
          ≤ |φ p_θ - φ p_x| := le_abs_self _
        _ = dist (φ p_θ) (φ p_x) := (Real.dist_eq _ _).symm
        _ ≤ (L_lip : ℝ) * dist p_θ p_x := hLip.dist_le_mul p_θ p_x
        _ ≤ (L_lip : ℝ) * ‖p_x - p_y‖ := mul_le_mul_of_nonneg_left hpθ_px hL_nn
    have hφ_py : φ p_θ - φ p_y ≤ (L_lip : ℝ) * ‖p_x - p_y‖ := by
      calc φ p_θ - φ p_y
          ≤ |φ p_θ - φ p_y| := le_abs_self _
        _ = dist (φ p_θ) (φ p_y) := (Real.dist_eq _ _).symm
        _ ≤ (L_lip : ℝ) * dist p_θ p_y := hLip.dist_le_mul p_θ p_y
        _ ≤ (L_lip : ℝ) * ‖p_x - p_y‖ := mul_le_mul_of_nonneg_left hpθ_py hL_nn
    have hφ_conv : φ p_θ - ((1 - θ) * φ p_x + θ * φ p_y) ≤ h / 2 := by
      have hid : φ p_θ - ((1 - θ) * φ p_x + θ * φ p_y) =
          (1 - θ) * (φ p_θ - φ p_x) + θ * (φ p_θ - φ p_y) := by ring
      have hle1 : (1 - θ) * (φ p_θ - φ p_x) ≤ (1 - θ) * ((L_lip : ℝ) * ‖p_x - p_y‖) :=
        mul_le_mul_of_nonneg_left hφ_px (sub_nonneg.mpr hθ.2)
      have hle2 : θ * (φ p_θ - φ p_y) ≤ θ * ((L_lip : ℝ) * ‖p_x - p_y‖) :=
        mul_le_mul_of_nonneg_left hφ_py hθ.1
      linarith
    have hwθ_height : h / 2 ≤ (⟪e, w_θ - c⟫_ℂ).re - φ w_θ := by
      rw [hwθ_eq, hinv p_θ h, inner_re_add_real_smul_unit he p_θ c h, hpθ_re]
      linarith
    have hwθ_mem : w_θ ∈ Ω := (hchart w_θ hwθ_ball).mpr (by linarith)
    refine ⟨hwθ_mem, ?_⟩
    have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded hn ⟨w_θ, hwθ_mem⟩ hb
    change c₂ * h ≤ Metric.infDist w_θ (frontier Ω)
    rw [Metric.le_infDist hfr_ne]
    intro q hq_fr
    by_cases hq_ball : q ∈ Metric.ball c r_big
    · have hq_not_mem : q ∉ Ω := fun hqΩ => hq_fr.2 (by rwa [hΩ.interior_eq])
      have hq_le : (⟪e, q - c⟫_ℂ).re ≤ φ q := not_lt.mp (mt (hchart q hq_ball).mpr hq_not_mem)
      have hdecomp : (⟪e, w_θ - c⟫_ℂ).re - φ w_θ ≤ (⟪e, w_θ - q⟫_ℂ).re + (φ q - φ w_θ) := by
        have hsub : w_θ - c = (w_θ - q) + (q - c) := by abel
        rw [hsub, inner_add_right, Complex.add_re]
        linarith
      have h1 : (⟪e, w_θ - q⟫_ℂ).re ≤ dist w_θ q := by
        calc (⟪e, w_θ - q⟫_ℂ).re
            ≤ |(⟪e, w_θ - q⟫_ℂ).re| := le_abs_self _
          _ ≤ ‖⟪e, w_θ - q⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖e‖ * ‖w_θ - q‖ := norm_inner_le_norm e (w_θ - q)
          _ = dist w_θ q := by rw [he, one_mul, dist_eq_norm]
      have h2 : φ q - φ w_θ ≤ (L_lip : ℝ) * dist w_θ q := by
        calc φ q - φ w_θ
            ≤ |φ q - φ w_θ| := le_abs_self _
          _ = dist (φ q) (φ w_θ) := (Real.dist_eq _ _).symm
          _ ≤ (L_lip : ℝ) * dist q w_θ := hLip.dist_le_mul q w_θ
          _ = (L_lip : ℝ) * dist w_θ q := by rw [dist_comm]
      have h3 : h ≤ 2 * (1 + (L_lip : ℝ)) * dist w_θ q := by linarith
      calc c₂ * h
          ≤ c₂ * (2 * (1 + (L_lip : ℝ)) * dist w_θ q) := mul_le_mul_of_nonneg_left h3 hc₂_pos.le
        _ = (c₂ * (2 * (1 + (L_lip : ℝ)))) * dist w_θ q := by ring
        _ = dist w_θ q := by rw [hc₂_mul, one_mul]
    · have hq_dist : r_big ≤ dist q c := not_lt.mp (mt Metric.mem_ball.mpr hq_ball)
      have htri := dist_triangle_left q c w_θ
      have hh_le_dist : h ≤ dist w_θ q := by linarith
      calc c₂ * h
          ≤ 1 * h := mul_le_mul_of_nonneg_right hc₂_le_one hh_pos.le
        _ ≤ dist w_θ q := by linarith
  unfold kobayashiDist
  refine integratedDist_le_of_segment (fun θ hθ => (hseg_bd θ hθ).1)
    (div_nonneg (norm_nonneg _) (mul_pos hc₂_pos hh_pos).le) fun θ hθ => ?_
  obtain ⟨hwθ_mem, hwθ_bd⟩ := hseg_bd θ ⟨hθ.1.le, hθ.2.le⟩
  have hbd_pos : 0 < bdist Ω (u + θ • (v - u)) := (mul_pos hc₂_pos hh_pos).trans_le hwθ_bd
  calc kobayashiRoyden Ω (u + θ • (v - u)) (v - u)
      ≤ ‖v - u‖ / bdist Ω (u + θ • (v - u)) :=
        kobayashiRoyden_le_div_of_ball_subset hbd_pos
          (ball_bdist_subset_of_isOpen hΩ hwθ_mem) (v - u)
    _ ≤ ‖v - u‖ / (c₂ * h) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hc₂_pos hh_pos) hwθ_bd
    _ = ‖p_x - p_y‖ / (c₂ * h) := by rw [hvu, norm_sub_rev]

/-- [lem:lowerproduct] **Lemma 6.7** (Lower Gromov-product estimate `(6.14)`). Let `Ω ⋐ ℂⁿ`
(`n ≥ 1`) be a bounded `ℂ`-convex domain with Lipschitz boundary such that `(Ω, kobayashiDist Ω)`
is Gromov hyperbolic. Fix `o ∈ Ω` and `R > max 1 (3 * Metric.diam Ω)`. Then there exists
`C₆ ≥ 0` such that
`(1 / 4) * log (R / boundarySep Ω x y) - C₆ ≤ gromovProductAt (kobayashiDist Ω) o x y`
for all `x, y ∈ Ω`.

Encoding notes:
- Constant dependency: `C₆` depends only on `(Ω, o, R)` (including the Lipschitz atlas and Gromov
 hyperbolicity constant of `Ω`) and is chosen before `(x, y)`.
- As noted in the paper, the directional power estimate `(6.1)` is not assumed here. -/
theorem lem_6_7 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    ∃ C₆ : ℝ, 0 ≤ C₆ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        (1 / 4 : ℝ) * Real.log (R / boundarySep Ω x y) - C₆ ≤
          gromovProductAt (kobayashiDist Ω) o x y := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hR.le)
  have hD : IsDomain Ω := hc.isDomain
  have hΩ : IsOpen Ω := hc.isOpen
  have hm_kob : IsMetricOn (kobayashiDist Ω) Ω := hG.isMetricOn
  have hgeo_kob : IsGeodesicFor (kobayashiDist Ω) Ω := hG.isGeodesicFor
  obtain ⟨b₁, hb₁_nn, hrad⟩ := radial_kobayashiDist_lower hn hb hc ho hR_pos
  obtain ⟨N, c, V, φ, P, r_small, r_big, h₀, c_h, C₁, s₀, L_lip, K_comp,
      _, _, hh₀, hr_nest, hch_pos, hch_le, hC₁_ge, hs₀_pos,
      hK_comp, hK_sub, _, hcharts, hpair⟩ :=
    lem_6_4 hn Ω hD hb hL
  obtain ⟨K₀, hK₀_nn, hfellow⟩ :=
    lem_6_5_fellow hn Ω hb hc hG o ho h₀ c_h hh₀ hch_pos hch_le K_comp hK_comp hK_sub
  have hL_nn : 0 ≤ (L_lip : ℝ) := NNReal.coe_nonneg L_lip
  have hC₁_nn : 0 ≤ C₁ := by linarith
  let D_lift : ℝ := max c_h⁻¹ (2 * (L_lip : ℝ) * C₁ + 1)
  have hD_ge_one : 1 ≤ D_lift := by
    have h1 : 1 ≤ 2 * (L_lip : ℝ) * C₁ + 1 := by nlinarith
    exact h1.trans (le_max_right _ _)
  have hD_pos : 0 < D_lift := zero_lt_one.trans_le hD_ge_one
  let s_thresh : ℝ := min s₀ (h₀ / (2 * D_lift))
  have hs_thresh_pos : 0 < s_thresh := lt_min hs₀_pos (div_pos hh₀ (by positivity))
  let c₂ : ℝ := 1 / (2 * (1 + (L_lip : ℝ)))
  have hc₂_pos : 0 < c₂ := div_pos one_pos (by linarith)
  let J : ℝ := C₁ / (c₂ * D_lift)
  have hJ_nn : 0 ≤ J := div_nonneg hC₁_nn (mul_pos hc₂_pos hD_pos).le
  let C_small : ℝ := (1 / 4 : ℝ) * Real.log D_lift + b₁ + 2 * K₀ + J / 2
  have hC_small_nn : 0 ≤ C_small := by
    have hlogD : 0 ≤ Real.log D_lift := Real.log_nonneg hD_ge_one
    dsimp [C_small]
    linarith
  let C_large : ℝ := max 0 ((1 / 4 : ℝ) * Real.log (R / s_thresh))
  let C₆ : ℝ := max C_small C_large
  refine ⟨C₆, hC_small_nn.trans (le_max_left _ _), fun x hx y hy => ?_⟩
  set s := boundarySep Ω x y
  by_cases hs_lt : s < s_thresh
  · have hbx_pos : 0 < bdist Ω x := bdist_pos_of_isBounded hn hΩ hb hx
    have hby_pos : 0 < bdist Ω y := bdist_pos_of_isBounded hn hΩ hb hy
    have hbx_le_s : bdist Ω x ≤ s := by linarith [bdist_add_bdist_le_boundarySep Ω x y]
    have hby_le_s : bdist Ω y ≤ s := by linarith [bdist_add_bdist_le_boundarySep Ω x y]
    have hs_pos : 0 < s := hbx_pos.trans_le hbx_le_s
    have hs_lt_s₀ : s < s₀ := lt_of_lt_of_le hs_lt (min_le_left _ _)
    obtain ⟨i, p_x, p_y, t_x, t_y, hpx_P, hpy_P, htx_pos, htx_lt, hty_pos, hty_lt,
        hx_eq, hy_eq, htx_le, hty_le, hpxy_norm⟩ :=
      hpair x hx y hy hs_lt_s₀
    obtain ⟨_, hVi_norm, hφi_lip, hφi_inv, hφi_chart, hPi_sub, hPi_eq, hPi_K, hPi_lift⟩ :=
      hcharts i
    let h : ℝ := D_lift * s
    have hh_pos : 0 < h := mul_pos hD_pos hs_pos
    have hh_le_half : h ≤ h₀ / 2 := by
      have hs_le_div : s ≤ h₀ / (2 * D_lift) := hs_lt.le.trans (min_le_right _ _)
      have hmul : s * (2 * D_lift) ≤ h₀ := (le_div_iff₀ (by positivity)).mp hs_le_div
      dsimp [h]
      linarith
    have hh_le_h₀ : h ≤ h₀ := by linarith
    have htx_le_h : t_x ≤ h := by
      calc t_x
          ≤ c_h⁻¹ * bdist Ω x := htx_le
        _ ≤ c_h⁻¹ * s := mul_le_mul_of_nonneg_left hbx_le_s (inv_pos.mpr hch_pos).le
        _ ≤ D_lift * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs_pos.le
    have hty_le_h : t_y ≤ h := by
      calc t_y
          ≤ c_h⁻¹ * bdist Ω y := hty_le
        _ ≤ c_h⁻¹ * s := mul_le_mul_of_nonneg_left hby_le_s (inv_pos.mpr hch_pos).le
        _ ≤ D_lift * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs_pos.le
    have hlip_step : (L_lip : ℝ) * ‖p_x - p_y‖ ≤ h / 2 := by
      have h1 : (L_lip : ℝ) * ‖p_x - p_y‖ ≤ (L_lip : ℝ) * (C₁ * s) :=
        mul_le_mul_of_nonneg_left hpxy_norm hL_nn
      have h2 : 2 * (L_lip : ℝ) * C₁ ≤ D_lift := by
        have : 2 * (L_lip : ℝ) * C₁ ≤ 2 * (L_lip : ℝ) * C₁ + 1 := by linarith
        exact this.trans (le_max_right _ _)
      have h3 : (2 * (L_lip : ℝ) * C₁) * s ≤ D_lift * s :=
        mul_le_mul_of_nonneg_right h2 hs_pos.le
      dsimp [h]
      linarith
    let u : Cn n := p_x + (h : ℂ) • V i
    let v : Cn n := p_y + (h : ℂ) • V i
    obtain ⟨hu_mem, _, hu_bdist⟩ := hPi_lift p_x hpx_P h hh_pos hh_le_h₀
    obtain ⟨hv_mem, _, hv_bdist⟩ := hPi_lift p_y hpy_P h hh_pos hh_le_h₀
    have hduv_le_J : kobayashiDist Ω u v ≤ J := by
      have hbr := chart_bridge_kobayashiDist_le hn hΩ hb hVi_norm hφi_lip hφi_inv hφi_chart
        hr_nest (hPi_sub hpx_P).2 (hPi_sub hpy_P).2 (hPi_eq p_x hpx_P) (hPi_eq p_y hpy_P)
        hh_pos hh_le_half hlip_step
      calc kobayashiDist Ω u v
          ≤ ‖p_x - p_y‖ / (c₂ * h) := hbr
        _ ≤ (C₁ * s) / (c₂ * h) :=
            div_le_div_of_nonneg_right hpxy_norm (mul_pos hc₂_pos hh_pos).le
        _ = J := by
            dsimp [J, h]
            have hs_ne : s ≠ 0 := hs_pos.ne'
            have hc₂_ne : c₂ ≠ 0 := hc₂_pos.ne'
            have hD_ne : D_lift ≠ 0 := hD_pos.ne'
            field_simp [hs_ne, hc₂_ne, hD_ne]
    set d := kobayashiDist Ω
    obtain ⟨γ_x, hγ_x⟩ := hgeo_kob.2 o ho x hx
    obtain ⟨γ_y, hγ_y⟩ := hgeo_kob.2 o ho y hy
    have hγ_x' : IsGeodesicSegmentFor d Ω γ_x o (p_x + (t_x : ℂ) • V i) := hx_eq ▸ hγ_x
    have hγ_y' : IsGeodesicSegmentFor d Ω γ_y o (p_y + (t_y : ℂ) • V i) := hy_eq ▸ hγ_y
    obtain ⟨s_x, hs_x', hdu_u'⟩ := hfellow p_x (V i) hVi_norm (hPi_K p_x hpx_P)
      (hPi_lift p_x hpx_P) t_x htx_pos htx_lt.le h htx_le_h hh_le_h₀ γ_x hγ_x'
    obtain ⟨s_y, hs_y', hdv_v'⟩ := hfellow p_y (V i) hVi_norm (hPi_K p_y hpy_P)
      (hPi_lift p_y hpy_P) t_y hty_pos hty_lt.le h hty_le_h hh_le_h₀ γ_y hγ_y'
    have hs_x : s_x ∈ Set.Icc 0 (d o x) := by rwa [hx_eq]
    have hs_y : s_y ∈ Set.Icc 0 (d o y) := by rwa [hy_eq]
    let u' : Cn n := γ_x s_x
    let v' : Cn n := γ_y s_y
    have hu'_mem : u' ∈ Ω := hγ_x.2.2.1 s_x hs_x
    have hv'_mem : v' ∈ Ω := hγ_y.2.2.1 s_y hs_y
    have hdou'_add : d o u' + d u' x = d o x := by
      rw [hγ_x.dist_start hs_x, hγ_x.dist_end hs_x]
      ring
    have hdov'_add : d o v' + d v' y = d o y := by
      rw [hγ_y.dist_start hs_y, hγ_y.dist_end hs_y]
      ring
    have hdu'v' : d u' v' ≤ J + 2 * K₀ := by
      have h1 : d u' v' ≤ d u' u + d u v' := hm_kob.triangle hu'_mem hu_mem hv'_mem
      have h2 : d u v' ≤ d u v + d v v' := hm_kob.triangle hu_mem hv_mem hv'_mem
      have h3 : d u' u = d u u' := hm_kob.symm hu'_mem hu_mem
      linarith
    have hdxy : d x y ≤ d u' x + d u' v' + d v' y := by
      have h1 : d x y ≤ d x u' + d u' y := hm_kob.triangle hx hu'_mem hy
      have h2 : d u' y ≤ d u' v' + d v' y := hm_kob.triangle hu'_mem hv'_mem hy
      have h3 : d x u' = d u' x := hm_kob.symm hx hu'_mem
      linarith
    have hbu_pos : 0 < bdist Ω u := bdist_pos_of_isBounded hn hΩ hb hu_mem
    have hbv_pos : 0 < bdist Ω v := bdist_pos_of_isBounded hn hΩ hb hv_mem
    have hdou_lo : (1 / 4 : ℝ) * Real.log (R / h) - b₁ ≤ d o u := by
      have hlog : Real.log (R / h) ≤ Real.log (R / bdist Ω u) :=
        Real.log_le_log (div_pos hR_pos hh_pos)
          (div_le_div_of_nonneg_left hR_pos.le hbu_pos hu_bdist)
      linarith [hrad u hu_mem]
    have hdov_lo : (1 / 4 : ℝ) * Real.log (R / h) - b₁ ≤ d o v := by
      have hlog : Real.log (R / h) ≤ Real.log (R / bdist Ω v) :=
        Real.log_le_log (div_pos hR_pos hh_pos)
          (div_le_div_of_nonneg_left hR_pos.le hbv_pos hv_bdist)
      linarith [hrad v hv_mem]
    have hdou'_lo : (1 / 4 : ℝ) * Real.log (R / h) - b₁ - K₀ ≤ d o u' := by
      have htri : d o u ≤ d o u' + d u' u := hm_kob.triangle ho hu'_mem hu_mem
      have hsym : d u' u = d u u' := hm_kob.symm hu'_mem hu_mem
      linarith
    have hdov'_lo : (1 / 4 : ℝ) * Real.log (R / h) - b₁ - K₀ ≤ d o v' := by
      have htri : d o v ≤ d o v' + d v' v := hm_kob.triangle ho hv'_mem hv_mem
      have hsym : d v' v = d v v' := hm_kob.symm hv'_mem hv_mem
      linarith
    have hlog_Rh : Real.log (R / h) = Real.log (R / s) - Real.log D_lift := by
      have hdiv : R / h = (R / s) / D_lift := by
        dsimp [h]
        rw [div_div, mul_comm]
      rw [hdiv, Real.log_div (div_pos hR_pos hs_pos).ne' hD_pos.ne']
    rw [hlog_Rh] at hdou'_lo hdov'_lo
    have hC_le : C_small ≤ C₆ := le_max_left _ _
    dsimp [C_small] at hC_le
    change (1 / 4 : ℝ) * Real.log (R / s) - C₆ ≤ (d o x + d o y - d x y) / 2
    linarith
  · have hs_ge : s_thresh ≤ s := not_lt.mp hs_lt
    have hgp_nn : 0 ≤ gromovProductAt (kobayashiDist Ω) o x y :=
      gromovProductAt_nonneg hm_kob ho hx hy
    have hlog_le : Real.log (R / s) ≤ Real.log (R / s_thresh) :=
      Real.log_le_log (div_pos hR_pos (hs_thresh_pos.trans_le hs_ge))
        (div_le_div_of_nonneg_left hR_pos.le hs_thresh_pos hs_ge)
    have hC_le : (1 / 4 : ℝ) * Real.log (R / s_thresh) ≤ C₆ :=
      (le_max_right 0 _).trans (le_max_right C_small C_large)
    linarith

end CConvexGromov.Paper
