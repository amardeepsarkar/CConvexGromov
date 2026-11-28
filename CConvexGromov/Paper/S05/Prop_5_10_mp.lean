import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Paper.S01.Thm_1_6
import CConvexGromov.Paper.S05.Lem_5_9
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Forward half of Proposition 5.10

On a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 2`) with `C^∞` boundary, Gromov hyperbolicity of the
Kobayashi distance implies finite D'Angelo one-type (`IsFiniteType Ω`). Isolated in its own module
importing only Theorem 1.6 and Lemma 5.9 so its dependency footprint remains minimal.
-/

namespace CConvexGromov.Paper

open CConvexGromov

section SmoothToLipschitz

open Set Filter Metric
open scoped ContDiff ENNReal InnerProductSpace NNReal Topology

private lemma orthProj_re_zero_and_norm_le {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) (v : Cn n) :
    (⟪e, v - ((⟪e, v⟫_ℂ).re : ℂ) • e⟫_ℂ).re = 0 ∧
      ‖v - ((⟪e, v⟫_ℂ).re : ℂ) • e‖ ≤ ‖v‖ := by
  let c : ℝ := (⟪e, v⟫_ℂ).re
  refine ⟨?_, ?_⟩
  · rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he]
    simp
  · have hv_self : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    have hu_self : (⟪v - (c : ℂ) • e, v - (c : ℂ) • e⟫_ℂ).re = ‖v - (c : ℂ) • e‖ ^ 2 := by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    have hve_re : (⟪v, e⟫_ℂ).re = c := by
      rw [← inner_conj_symm v e, Complex.conj_re]
    have h_ve : (⟪v, (c : ℂ) • e⟫_ℂ).re = c * c := by
      rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hve_re]
    have h_ev : (⟪(c : ℂ) • e, v⟫_ℂ).re = c * c := by
      rw [inner_smul_left]
      simp [c]
    have h_ee : (⟪(c : ℂ) • e, (c : ℂ) • e⟫_ℂ).re = c * c := by
      rw [inner_smul_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he]
      simp
    have hexp : (⟪v - (c : ℂ) • e, v - (c : ℂ) • e⟫_ℂ).re =
        (⟪v, v⟫_ℂ).re - (⟪v, (c : ℂ) • e⟫_ℂ).re - (⟪(c : ℂ) • e, v⟫_ℂ).re +
          (⟪(c : ℂ) • e, (c : ℂ) • e⟫_ℂ).re := by
      rw [inner_sub_sub_self]
      simp only [Complex.add_re, Complex.sub_re]
    have hsq : ‖v - (c : ℂ) • e‖ ^ 2 ≤ ‖v‖ ^ 2 := by
      have hc2 : 0 ≤ c * c := mul_self_nonneg c
      linarith
    have habs := sq_le_sq.mp hsq
    rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private lemma hasLipschitzBoundary_of_hasSmoothBoundary {n : ℕ} {Ω : Set (Cn n)}
    (hs : HasSmoothBoundary Ω) : HasLipschitzBoundary Ω := by
  intro p hp
  obtain ⟨ρ, hρ⟩ := hs p hp
  obtain ⟨V, hV_open, hpV, hρ_cdV, hρ_iff, _⟩ := hρ.exists_open_nhds
  have hρ_p : ρ p = 0 := hρ.apply_eq_zero hp
  obtain ⟨_, _, _, _, hdf_ne⟩ := hρ
  let w₀ : Cn n := realGrad ρ p
  have hw₀_ne : w₀ ≠ 0 := (realLinearToVec_eq_zero_iff (fderiv ℝ ρ p)).not.mpr hdf_ne
  let b : ℝ := ‖w₀‖
  have hb_pos : 0 < b := norm_pos_iff.mpr hw₀_ne
  let e : Cn n := ((-b⁻¹ : ℝ) : ℂ) • w₀
  have he_norm : ‖e‖ = 1 := by
    dsimp [e, b]
    rw [norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hb_pos.le),
      inv_mul_cancel₀ hb_pos.ne']
  have hdf_p_e : fderiv ℝ ρ p e = -b := by
    have hw₀_re : (⟪w₀, w₀⟫_ℂ).re = b ^ 2 := by
      change (⟪w₀, w₀⟫_ℂ).re = ‖w₀‖ ^ 2
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    rw [← re_inner_realGrad]
    change (⟪w₀, ((-b⁻¹ : ℝ) : ℂ) • w₀⟫_ℂ).re = -b
    rw [inner_smul_right, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, hw₀_re]
    calc (-b⁻¹) * b ^ 2
        = -(b⁻¹ * b) * b := by ring
      _ = -1 * b := by rw [inv_mul_cancel₀ hb_pos.ne']
      _ = -b := by ring
  have hρ_cd2 : ContDiffOn ℝ 2 ρ V := hρ_cdV.of_le (by simp)
  have hfderiv_cd : ContDiffOn ℝ 1 (fderiv ℝ ρ) V := by
    have hle : ((1 : WithTop ℕ∞) + 1) ≤ (2 : WithTop ℕ∞) := by norm_num
    exact hρ_cd2.fderiv_of_isOpen hV_open hle
  have hcont_fderiv : ContinuousAt (fderiv ℝ ρ) p :=
    hfderiv_cd.continuousOn.continuousAt (hV_open.mem_nhds hpV)
  have hcont_df_e : ContinuousAt (fun z : Cn n => fderiv ℝ ρ z e) p :=
    (ContinuousLinearMap.apply ℝ ℝ e).continuous.continuousAt.comp hcont_fderiv
  let M : ℝ := ‖fderiv ℝ ρ p‖ + 1
  have hM_pos : 0 < M := by positivity
  have hnhds : (V ∩ ({z : Cn n | fderiv ℝ ρ z e < -b / 2} ∩ {z : Cn n | ‖fderiv ℝ ρ z‖ < M})) ∈
      𝓝 p := by
    refine Filter.inter_mem (hV_open.mem_nhds hpV) (Filter.inter_mem ?_ ?_)
    · refine hcont_df_e.preimage_mem_nhds (isOpen_Iio.mem_nhds ?_)
      change fderiv ℝ ρ p e < -b / 2
      linarith [hdf_p_e, hb_pos]
    · refine hcont_fderiv.norm.preimage_mem_nhds (isOpen_Iio.mem_nhds ?_)
      change ‖fderiv ℝ ρ p‖ < ‖fderiv ℝ ρ p‖ + 1
      linarith
  obtain ⟨δ₀, hδ₀_pos, hball_δ₀⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := δ₀ / 5
  have hδ_pos : 0 < δ := by positivity
  have hB4_sub : Metric.closedBall p (4 * δ) ⊆ Metric.ball p δ₀ := by
    intro z hz
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hz).trans_lt (by dsimp [δ]; linarith)
  have hB4_V : ∀ z ∈ Metric.closedBall p (4 * δ), z ∈ V :=
    fun z hz => (hball_δ₀ (hB4_sub hz)).1
  have hB4_df_e : ∀ z ∈ Metric.closedBall p (4 * δ), fderiv ℝ ρ z e ≤ -b / 2 :=
    fun z hz => (hball_δ₀ (hB4_sub hz)).2.1.le
  have hB4_df_norm : ∀ z ∈ Metric.closedBall p (4 * δ), ‖fderiv ℝ ρ z‖ ≤ M :=
    fun z hz => (hball_δ₀ (hB4_sub hz)).2.2.le
  have hB4_diff : ∀ z ∈ Metric.closedBall p (4 * δ), DifferentiableAt ℝ ρ z :=
    fun z hz => (hρ_cdV.contDiffAt (hV_open.mem_nhds (hB4_V z hz))).differentiableAt (by simp)
  have hB4_lip : ∀ z₁ ∈ Metric.closedBall p (4 * δ), ∀ z₂ ∈ Metric.closedBall p (4 * δ),
      |ρ z₁ - ρ z₂| ≤ M * ‖z₁ - z₂‖ := by
    intro z₁ hz₁ z₂ hz₂
    rw [← Real.norm_eq_abs]
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hB4_diff hB4_df_norm
      (convex_closedBall p (4 * δ)) hz₂ hz₁
  let r : ℝ := min δ (b * δ / (4 * M))
  have hr_pos : 0 < r := lt_min hδ_pos (div_pos (mul_pos hb_pos hδ_pos) (by positivity))
  have hr_le_δ : r ≤ δ := min_le_left _ _
  have hMr_le : M * r ≤ b * δ / 4 := by
    calc M * r ≤ M * (b * δ / (4 * M)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hM_pos.le
      _ = b * δ / 4 := by field_simp [hM_pos.ne']
  have hline_B4 : ∀ {y : Cn n}, y ∈ Metric.closedBall p r →
      ∀ {s : ℝ}, s ∈ Icc (-2 * δ) (2 * δ) → y + (s : ℂ) • e ∈ Metric.closedBall p (4 * δ) := by
    intro y hy s hs
    rw [Metric.mem_closedBall]
    calc dist (y + (s : ℂ) • e) p
        ≤ dist (y + (s : ℂ) • e) y + dist y p := dist_triangle _ _ _
      _ = |s| + dist y p := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
            Real.norm_eq_abs, he_norm, mul_one]
      _ ≤ 2 * δ + δ :=
          add_le_add (abs_le.mpr ⟨by linarith [hs.1], hs.2⟩)
            ((Metric.mem_closedBall.mp hy).trans hr_le_δ)
      _ ≤ 4 * δ := by linarith
  have hline_deriv : ∀ {y : Cn n}, y ∈ Metric.closedBall p r →
      ∀ {s : ℝ}, s ∈ Icc (-2 * δ) (2 * δ) →
        HasDerivAt (fun u : ℝ => ρ (y + (u : ℂ) • e)) (fderiv ℝ ρ (y + (s : ℂ) • e) e) s := by
    intro y hy s hs
    have hstep : HasDerivAt (fun u : ℝ => y + (u : ℂ) • e) e s := by
      have hsmul_eq : (fun u : ℝ => y + (u : ℂ) • e) = fun u : ℝ => y + u • e := by
        funext u
        rw [Complex.coe_smul]
      rw [hsmul_eq]
      simpa using ((hasDerivAt_id s).smul_const e).const_add y
    exact (hB4_diff _ (hline_B4 hy hs)).hasFDerivAt.comp_hasDerivAt s hstep
  have hline_mvt : ∀ {y : Cn n}, y ∈ Metric.closedBall p r →
      ∀ {s₁ s₂ : ℝ}, s₁ ∈ Icc (-2 * δ) (2 * δ) → s₂ ∈ Icc (-2 * δ) (2 * δ) → s₁ ≤ s₂ →
        (b / 2) * (s₂ - s₁) ≤ ρ (y + (s₁ : ℂ) • e) - ρ (y + (s₂ : ℂ) • e) := by
    intro y hy s₁ s₂ hs₁ hs₂ hs₁₂
    rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
    · simp
    · have hsub_Icc : ∀ {u : ℝ}, u ∈ Icc s₁ s₂ → u ∈ Icc (-2 * δ) (2 * δ) :=
        fun hu => ⟨hs₁.1.trans hu.1, hu.2.trans hs₂.2⟩
      have hcont : ContinuousOn (fun u : ℝ => ρ (y + (u : ℂ) • e)) (Icc s₁ s₂) :=
        fun u hu => (hline_deriv hy (hsub_Icc hu)).continuousAt.continuousWithinAt
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope
        (fun u : ℝ => ρ (y + (u : ℂ) • e))
        (fun u : ℝ => fderiv ℝ ρ (y + (u : ℂ) • e) e)
        hlt hcont (fun u hu => hline_deriv hy (hsub_Icc ⟨hu.1.le, hu.2.le⟩))
      have hc_Icc : c ∈ Icc (-2 * δ) (2 * δ) := hsub_Icc ⟨hc_mem.1.le, hc_mem.2.le⟩
      have hdf_c : fderiv ℝ ρ (y + (c : ℂ) • e) e ≤ -b / 2 := hB4_df_e _ (hline_B4 hy hc_Icc)
      have hslope : ρ (y + (s₂ : ℂ) • e) - ρ (y + (s₁ : ℂ) • e) =
          fderiv ℝ ρ (y + (c : ℂ) • e) e * (s₂ - s₁) :=
        ((eq_div_iff (sub_pos.mpr hlt).ne').mp hc_eq).symm
      have hds_pos : 0 < s₂ - s₁ := sub_pos.mpr hlt
      nlinarith
  let S : Set (Cn n) := {y : Cn n | y ∈ Metric.closedBall p r ∧ (⟪e, y - p⟫_ℂ).re = 0}
  have hp_S : p ∈ S := ⟨Metric.mem_closedBall_self hr_pos.le, by simp⟩
  have : Nonempty S := ⟨⟨p, hp_S⟩⟩
  have hexists_root : ∀ y : S, ∃ s ∈ Icc (-2 * δ) (2 * δ), ρ (y.1 + (s : ℂ) • e) = 0 := by
    intro y
    have hy_r : y.1 ∈ Metric.closedBall p r := y.2.1
    have hy_B4 : y.1 ∈ Metric.closedBall p (4 * δ) := by
      simpa using hline_B4 hy_r (s := 0) ⟨by linarith, by linarith⟩
    have hp_B4 : p ∈ Metric.closedBall p (4 * δ) :=
      Metric.mem_closedBall_self (by positivity)
    have hρy_abs : |ρ y.1| ≤ b * δ / 4 := by
      calc |ρ y.1| = |ρ y.1 - ρ p| := by rw [hρ_p, sub_zero]
        _ ≤ M * ‖y.1 - p‖ := hB4_lip y.1 hy_B4 p hp_B4
        _ = M * dist y.1 p := by rw [dist_eq_norm]
        _ ≤ M * r := mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hy_r) hM_pos.le
        _ ≤ b * δ / 4 := hMr_le
    have hρy_bounds := abs_le.mp hρy_abs
    have h0_Icc : (0 : ℝ) ∈ Icc (-2 * δ) (2 * δ) := ⟨by linarith, by linarith⟩
    have hneg_Icc : -2 * δ ∈ Icc (-2 * δ) (2 * δ) := ⟨le_rfl, by linarith⟩
    have hpos_Icc : 2 * δ ∈ Icc (-2 * δ) (2 * δ) := ⟨by linarith, le_rfl⟩
    have hmvt_lo := hline_mvt hy_r hneg_Icc h0_Icc (by linarith)
    have hmvt_hi := hline_mvt hy_r h0_Icc hpos_Icc (by linarith)
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at hmvt_lo hmvt_hi
    have h_at_neg : 0 ≤ ρ (y.1 + ((-2 * δ : ℝ) : ℂ) • e) := by
      nlinarith [mul_pos hb_pos hδ_pos, hρy_bounds.1]
    have h_at_pos : ρ (y.1 + ((2 * δ : ℝ) : ℂ) • e) ≤ 0 := by
      nlinarith [mul_pos hb_pos hδ_pos, hρy_bounds.2]
    have hcont_Icc : ContinuousOn (fun u : ℝ => ρ (y.1 + (u : ℂ) • e)) (Icc (-2 * δ) (2 * δ)) :=
      fun u hu => (hline_deriv hy_r hu).continuousAt.continuousWithinAt
    have h0_mem : (0 : ℝ) ∈ (fun u : ℝ => ρ (y.1 + (u : ℂ) • e)) '' Icc (-2 * δ) (2 * δ) :=
      intermediate_value_Icc' (by linarith : -2 * δ ≤ 2 * δ) hcont_Icc ⟨h_at_pos, h_at_neg⟩
    rcases h0_mem with ⟨s, hs_mem, hs_eq⟩
    exact ⟨s, hs_mem, hs_eq⟩
  choose g₀ hg₀_mem hg₀_zero using hexists_root
  have hg₀_sign : ∀ (y : S) (t : ℝ), t ∈ Icc (-2 * δ) (2 * δ) →
      (ρ (y.1 + (t : ℂ) • e) < 0 ↔ g₀ y < t) := by
    intro y t ht
    constructor
    · intro hneg
      by_contra! hle
      have hmvt := hline_mvt y.2.1 ht (hg₀_mem y) hle
      have hnonneg : 0 ≤ (b / 2) * (g₀ y - t) :=
        mul_nonneg (half_pos hb_pos).le (sub_nonneg.mpr hle)
      linarith [hg₀_zero y]
    · intro hlt
      have hmvt := hline_mvt y.2.1 (hg₀_mem y) ht hlt.le
      have hpos : 0 < (b / 2) * (t - g₀ y) :=
        mul_pos (half_pos hb_pos) (sub_pos.mpr hlt)
      linarith [hg₀_zero y]
  let L : ℝ := 2 * M / b
  have hL_pos : 0 < L := div_pos (by positivity) hb_pos
  have hg₀_lip : ∀ y₁ y₂ : S, g₀ y₁ - g₀ y₂ ≤ L * dist y₁.1 y₂.1 := by
    intro y₁ y₂
    rcases le_or_gt (g₀ y₁) (g₀ y₂) with hle | hgt
    · have hnn : 0 ≤ L * dist y₁.1 y₂.1 := mul_nonneg hL_pos.le dist_nonneg
      linarith
    · have hmvt := hline_mvt y₁.2.1 (hg₀_mem y₂) (hg₀_mem y₁) hgt.le
      have hz₁_B4 : y₁.1 + (g₀ y₂ : ℂ) • e ∈ Metric.closedBall p (4 * δ) :=
        hline_B4 y₁.2.1 (hg₀_mem y₂)
      have hz₂_B4 : y₂.1 + (g₀ y₂ : ℂ) • e ∈ Metric.closedBall p (4 * δ) :=
        hline_B4 y₂.2.1 (hg₀_mem y₂)
      have hlip := hB4_lip _ hz₁_B4 _ hz₂_B4
      have hsub_eq : (y₁.1 + (g₀ y₂ : ℂ) • e) - (y₂.1 + (g₀ y₂ : ℂ) • e) = y₁.1 - y₂.1 := by
        abel
      rw [hsub_eq, ← dist_eq_norm] at hlip
      have hρ_le : ρ (y₁.1 + (g₀ y₂ : ℂ) • e) - ρ (y₁.1 + (g₀ y₁ : ℂ) • e) ≤
          M * dist y₁.1 y₂.1 := by
        have habs := le_abs_self (ρ (y₁.1 + (g₀ y₂ : ℂ) • e) - ρ (y₂.1 + (g₀ y₂ : ℂ) • e))
        linarith [hg₀_zero y₁, hg₀_zero y₂]
      have hmul : (b / 2) * (g₀ y₁ - g₀ y₂) ≤ (b / 2) * (L * dist y₁.1 y₂.1) := by
        have heq : (b / 2) * (L * dist y₁.1 y₂.1) = M * dist y₁.1 y₂.1 := by
          dsimp [L]
          field_simp [hb_pos.ne']
        linarith
      exact le_of_mul_le_mul_left hmul (half_pos hb_pos)
  let π_e : Cn n → Cn n := fun x => x - ((⟪e, x - p⟫_ℂ).re : ℂ) • e
  have hπ_inv : ∀ (x : Cn n) (t : ℝ), π_e (x + (t : ℂ) • e) = π_e x := by
    intro x t
    dsimp only [π_e]
    have hsub : x + (t : ℂ) • e - p = (x - p) + (t : ℂ) • e := by abel
    have hre : (⟪e, x + (t : ℂ) • e - p⟫_ℂ).re = (⟪e, x - p⟫_ℂ).re + t := by
      rw [hsub, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he_norm]
      simp
    rw [hre, Complex.ofReal_add, add_smul]
    abel
  have hπ_dist : ∀ x₁ x₂ : Cn n, dist (π_e x₁) (π_e x₂) ≤ dist x₁ x₂ := by
    intro x₁ x₂
    have hsub : π_e x₁ - π_e x₂ = (x₁ - x₂) - ((⟪e, x₁ - x₂⟫_ℂ).re : ℂ) • e := by
      dsimp only [π_e]
      have hre : (⟪e, x₁ - x₂⟫_ℂ).re = (⟪e, x₁ - p⟫_ℂ).re - (⟪e, x₂ - p⟫_ℂ).re := by
        have hv : x₁ - x₂ = (x₁ - p) - (x₂ - p) := by abel
        rw [hv, inner_sub_right, Complex.sub_re]
      rw [hre, Complex.ofReal_sub, sub_smul]
      abel
    rw [dist_eq_norm, dist_eq_norm, hsub]
    exact (orthProj_re_zero_and_norm_le he_norm (x₁ - x₂)).2
  let g : Cn n → ℝ := fun x => sInf (Set.range (fun y : S => g₀ y + L * dist (π_e x) y.1))
  have hbdd : ∀ x : Cn n, BddBelow (Set.range (fun y : S => g₀ y + L * dist (π_e x) y.1)) := by
    intro x
    refine ⟨-2 * δ, ?_⟩
    rintro _ ⟨y, rfl⟩
    have hnn : 0 ≤ L * dist (π_e x) y.1 := mul_nonneg hL_pos.le dist_nonneg
    linarith [(hg₀_mem y).1]
  have hg_sub : ∀ x₁ x₂ : Cn n, g x₁ - g x₂ ≤ L * dist x₁ x₂ := by
    intro x₁ x₂
    suffices h : g x₁ - L * dist x₁ x₂ ≤ g x₂ by linarith
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨y, rfl⟩
    have h1 : g x₁ ≤ g₀ y + L * dist (π_e x₁) y.1 := csInf_le (hbdd x₁) ⟨y, rfl⟩
    have h2 : dist (π_e x₁) y.1 ≤ dist x₁ x₂ + dist (π_e x₂) y.1 :=
      (dist_triangle (π_e x₁) (π_e x₂) y.1).trans (add_le_add (hπ_dist x₁ x₂) le_rfl)
    have h3 : L * dist (π_e x₁) y.1 ≤ L * (dist x₁ x₂ + dist (π_e x₂) y.1) :=
      mul_le_mul_of_nonneg_left h2 hL_pos.le
    linarith
  let K : ℝ≥0 := ⟨L, hL_pos.le⟩
  have hg_lip : LipschitzWith K g := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ => ?_
    change dist (g x₁) (g x₂) ≤ L * dist x₁ x₂
    rw [Real.dist_eq, abs_le]
    refine ⟨?_, hg_sub x₁ x₂⟩
    have hswap := hg_sub x₂ x₁
    rw [dist_comm] at hswap
    linarith
  refine ⟨r, hr_pos, e, he_norm, g, K, hg_lip, fun x t => by dsimp only [g]; rw [hπ_inv], ?_⟩
  intro x hx
  have hx_dist : dist x p < r := Metric.mem_ball.mp hx
  have hπx_sub : π_e x - p = (x - p) - ((⟪e, x - p⟫_ℂ).re : ℂ) • e := by
    dsimp only [π_e]
    abel
  obtain ⟨hπx_re, hπx_norm⟩ := orthProj_re_zero_and_norm_le he_norm (x - p)
  have hπx_S : π_e x ∈ S := by
    refine ⟨Metric.mem_closedBall.mpr ?_, ?_⟩
    · rw [dist_eq_norm, hπx_sub]
      exact hπx_norm.trans (by rw [← dist_eq_norm]; exact hx_dist.le)
    · rwa [hπx_sub]
  let y₀ : S := ⟨π_e x, hπx_S⟩
  have hgx_eq : g x = g₀ y₀ := by
    apply le_antisymm
    · have hle := csInf_le (hbdd x) ⟨y₀, rfl⟩
      simpa [y₀] using hle
    · refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨y, rfl⟩
      have hlip := hg₀_lip y₀ y
      change g₀ y₀ - g₀ y ≤ L * dist (π_e x) y.1 at hlip
      linarith
  let t : ℝ := (⟪e, x - p⟫_ℂ).re
  have hx_decomp : x = y₀.1 + (t : ℂ) • e := by
    dsimp only [y₀, π_e, t]
    abel
  have ht_abs : |t| ≤ 2 * δ := by
    calc |t| ≤ ‖⟪e, x - p⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖e‖ * ‖x - p‖ := norm_inner_le_norm e (x - p)
      _ = dist x p := by rw [he_norm, one_mul, dist_eq_norm]
      _ ≤ r := hx_dist.le
      _ ≤ 2 * δ := by linarith
  have ht_bounds := abs_le.mp ht_abs
  have ht_Icc : t ∈ Icc (-2 * δ) (2 * δ) := ⟨by linarith [ht_bounds.1], ht_bounds.2⟩
  have hx_B4 : x ∈ Metric.closedBall p (4 * δ) :=
    Metric.mem_closedBall.mpr (hx_dist.le.trans (by linarith))
  have hρx : ρ x = ρ (y₀.1 + (t : ℂ) • e) := congrArg ρ hx_decomp
  rw [hρ_iff x (hB4_V x hx_B4), hρx, hg₀_sign y₀ t ht_Icc, ← hgx_eq]

end SmoothToLipschitz

/-- Forward direction of Proposition 5.10: let `Ω ⋐ ℂⁿ`, `n ≥ 2`, be a bounded
`ℂ`-convex domain with `C^∞` boundary (`HasSmoothBoundary Ω`). If `(Ω, k_Ω)` is Gromov hyperbolic
(`IsGromovHyperbolicFor (kobayashiDist Ω) Ω`), then `∂Ω` is of finite type (`IsFiniteType Ω`). -/
theorem prop_5_10_mp {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    IsGromovHyperbolicFor (kobayashiDist Ω) Ω → IsFiniteType Ω := by
  intro hG
  have hL : HasLipschitzBoundary Ω := hasLipschitzBoundary_of_hasSmoothBoundary hs
  obtain ⟨C, α, hC, hα, _, hr⟩ := thm_1_6_1 Ω hb hc hL hG
  have htype := lem_5_9_2 hn Ω hb hc hs C α hC hα hr
  exact fun p hp => (htype p hp).trans_lt ENNReal.ofReal_lt_top

end CConvexGromov.Paper
