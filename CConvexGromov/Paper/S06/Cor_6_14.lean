import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Cited.Dangelo
import CConvexGromov.Cited.SignedDistance
import CConvexGromov.Paper.S04.Prop_4_5
import CConvexGromov.Paper.S05.Lem_5_9
import CConvexGromov.Paper.S05.Prop_5_10
import CConvexGromov.Paper.S06.Cor_6_9
import CConvexGromov.Paper.S06.Cor_6_11
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Corollary 6.14: Maximal type and the visual boundary on smooth finite-type domains

Paper reference: Section 6.6, Corollary 6.14 (`[cor:smooth]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped ENNReal Topology

section PrivateHelpers

open Set Filter Metric
open scoped ContDiff InnerProductSpace NNReal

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

private lemma isLocalDefiningFunction_signedDist {n : ℕ} {Ω : Set (Cn n)} {r₀ : ℝ}
    (hΩ : IsOpen Ω) (hr₀ : 0 < r₀)
    (hsd_cd : ContDiffOn ℝ ∞ (signedDist Ω) (tubularNbhd Ω r₀))
    (hsd_grad : ∀ x ∈ tubularNbhd Ω r₀, ‖realGrad (signedDist Ω) x‖ = 1)
    {p : Cn n} (hp : p ∈ frontier Ω) :
    IsLocalDefiningFunction ∞ Ω p (signedDist Ω) := by
  refine ⟨tubularNbhd Ω r₀, tubularNbhd_mem_nhds hr₀ hp, hsd_cd, ?_, ?_⟩
  · intro x _
    exact (signedDist_neg_iff hΩ ⟨p, hp⟩ x).symm
  · intro hdf0
    have hgrad0 : realGrad (signedDist Ω) p = 0 := by
      simp [realGrad, hdf0]
    have hnorm1 : ‖realGrad (signedDist Ω) p‖ = 1 :=
      hsd_grad p (frontier_subset_tubularNbhd hr₀ hp)
    rw [hgrad0, norm_zero] at hnorm1
    exact zero_ne_one hnorm1

private lemma maxPlaneType_one_lt_top_of_isFiniteType {n : ℕ} (hn1 : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω) :
    maxPlaneType Ω 1 < ⊤ := by
  obtain ⟨r₀, hr₀, hsd_cd, hsd_grad, _, _⟩ :=
    Cited.signedDist_contDiff hn1 ⊤ le_top Ω hb hD (hs.hasCkBoundary_enat ⊤)
  have hloc : ∀ p ∈ frontier Ω, IsLocalDefiningFunction ∞ Ω p (signedDist Ω) :=
    fun p hp => isLocalDefiningFunction_signedDist hD.isOpen hr₀ hsd_cd hsd_grad hp
  refine maxPlaneType_lt_top_of_globalDefiningFunction hb (isOpen_tubularNbhd Ω r₀)
    (frontier_subset_tubularNbhd hr₀) hsd_cd hloc ?_
  intro p hp E hE
  have hone_eq : oneType Ω p = oneTypeWith (signedDist Ω) p :=
    oneType_eq_oneTypeWith_of_indep (hloc p hp) fun ρ hρ =>
      Cited.oneType_independent Ω p ρ (signedDist Ω) hρ (hloc p hp)
  have hle : (planeVanishingOrder (fun ζ : Cn 1 => signedDist Ω (p + E ζ)) : ℝ≥0∞) < ⊤ := by
    calc (planeVanishingOrder (fun ζ : Cn 1 => signedDist Ω (p + E ζ)) : ℝ≥0∞)
        ≤ planeTypeWith 1 (signedDist Ω) p := le_planeTypeWith_of_isometry hE
      _ ≤ oneTypeWith (signedDist Ω) p := planeTypeWith_one_le_oneTypeWith (signedDist Ω) p
      _ = oneType Ω p := hone_eq.symm
      _ < ⊤ := hf p hp
  by_contra htop
  have htop' : planeVanishingOrder (fun ζ : Cn 1 => signedDist Ω (p + E ζ)) = ⊤ :=
    top_unique (le_of_not_gt htop)
  simp [htop'] at hle

private lemma dirPowerBound_maxLineType {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hs : HasSmoothBoundary Ω) (hM₁ : maxPlaneType Ω 1 < ⊤) :
    DirPowerBound (maxPlaneType Ω 1).toReal Ω := by
  have hn1 : 1 ≤ n := by omega
  obtain ⟨r_tub, hr_tub, _, _, hsd_ray, hsd_retr⟩ :=
    Cited.signedDist_contDiff hn1 ⊤ le_top Ω hb hc.isDomain (hs.hasCkBoundary_enat ⊤)
  obtain ⟨rstar, C_45, hrstar, hC45, h45⟩ :=
    prop_4_5_radius Ω hb hc.isDomain hs (Cited.cconvex_hasComplexSupports Ω hb hc)
      1 le_rfl (by omega) hM₁
  let M₁ : ℝ := (maxPlaneType Ω 1).toReal
  let u₀ : ℝ := min rstar (r_tub / 2)
  have hu₀_pos : 0 < u₀ := lt_min hrstar (half_pos hr_tub)
  have hu₀_le_rstar : u₀ ≤ rstar := min_le_left _ _
  have hu₀_lt_rtub : u₀ < r_tub := (min_le_right _ _).trans_lt (half_lt_self hr_tub)
  have hu₀_rpow_pos : 0 < u₀ ^ (1 / M₁) := Real.rpow_pos_of_pos hu₀_pos (1 / M₁)
  have hdiam1_pos : 0 < Metric.diam Ω + 1 := by linarith [Metric.diam_nonneg (s := Ω)]
  let C₀ : ℝ := C_45 * (Metric.diam Ω + 1) / u₀ ^ (1 / M₁)
  have hC₀_pos : 0 < C₀ := div_pos (mul_pos hC45 hdiam1_pos) hu₀_rpow_pos
  have hfr_ne : (frontier Ω).Nonempty :=
    frontier_nonempty_of_isBounded_isDomain hn1 hb hc.isDomain
  refine ⟨C₀, u₀, hC₀_pos, hu₀_pos, fun z hz hbd_lt v hv => ?_⟩
  have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn1 hc.isOpen hb hz
  have hz_tub : z ∈ tubularNbhd Ω r_tub :=
    (mem_tubularNbhd_iff Ω r_tub z).mpr ⟨hfr_ne, hbd_lt.trans hu₀_lt_rtub⟩
  obtain ⟨hp_fr, hν_eq⟩ := hsd_retr z hz_tub
  let p : Cn n := z - (signedDist Ω z : ℂ) • realGrad (signedDist Ω) z
  have hp_fr' : p ∈ frontier Ω := hp_fr
  have hν_eq' : outwardUnitNormal Ω p = realGrad (signedDist Ω) z := hν_eq
  have hsd_z : signedDist Ω z = -bdist Ω z := by
    simp [signedDist, subset_closure hz]
  have hz_collar : normalCollarPt Ω p (bdist Ω z) = z := by
    unfold normalCollarPt
    rw [hν_eq']
    dsimp [p]
    rw [hsd_z, neg_smul]
    abel
  let V : Submodule ℂ (Cn n) := Submodule.span ℂ {v}
  have hfinV : Module.finrank ℂ V = 1 := finrank_span_singleton hv
  have hpu₀_mem : normalCollarPt Ω p u₀ ∈ Ω :=
    normalCollarPt_mem hc.isOpen hsd_ray hp_fr' hu₀_pos hu₀_lt_rtub
  have hpu₀_le : planeRadius Ω (normalCollarPt Ω p u₀) V ≤ Metric.diam Ω + 1 := by
    rw [planeRadius_span_singleton Ω _ hv]
    exact (dirRadius_le_diam hc.isOpen hb hpu₀_mem hv).trans (by linarith)
  have h45_z := h45 p hp_fr' V hfinV (bdist Ω z) u₀ hbd_pos hbd_lt.le hu₀_le_rstar
  rw [hz_collar, planeRadius_span_singleton Ω z hv] at h45_z
  calc dirRadius Ω z v
      ≤ C_45 * (bdist Ω z / u₀) ^ (1 / M₁) * planeRadius Ω (normalCollarPt Ω p u₀) V := h45_z
    _ ≤ C_45 * (bdist Ω z / u₀) ^ (1 / M₁) * (Metric.diam Ω + 1) := by
        refine mul_le_mul_of_nonneg_left hpu₀_le ?_
        exact mul_nonneg hC45.le (Real.rpow_nonneg (div_nonneg hbd_pos.le hu₀_pos.le) _)
    _ = C₀ * bdist Ω z ^ (1 / M₁) := by
        dsimp [C₀]
        rw [Real.div_rpow hbd_pos.le hu₀_pos.le]
        ring

private lemma hdini_of_hasSmoothBoundary {n : ℕ} (hn1 : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω) :
    ∀ p ∈ frontier Ω, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsLocalDefiningFunction 1 Ω p ρ ∧
      w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
      (∀ q ∈ frontier Ω ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
      (∀ q₁ ∈ frontier Ω ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r,
        ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨r₀, hr₀, hsd_cd, hsd_grad, _, _⟩ :=
    Cited.signedDist_contDiff hn1 ⊤ le_top Ω hb hD (hs.hasCkBoundary_enat ⊤)
  have hgrad_cd : ContDiffOn ℝ 1 (realGrad (signedDist Ω)) (tubularNbhd Ω r₀) :=
    contDiffOn_outwardUnitNormal (by simp : (2 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)) hsd_cd
  have hfderiv_cont : ContinuousOn (fderiv ℝ (realGrad (signedDist Ω))) (tubularNbhd Ω r₀) :=
    (hgrad_cd.fderiv_of_isOpen (isOpen_tubularNbhd Ω r₀)
      (by norm_num : ((0 : WithTop ℕ∞) + 1) ≤ 1)).continuousOn
  intro p hp
  let r : ℝ := min (1 / 2) (r₀ / 2)
  have hr_pos : 0 < r := lt_min (by norm_num) (half_pos hr₀)
  have hr_le_half : r ≤ 1 / 2 := min_le_left _ _
  have hr_lt_r₀ : r < r₀ := (min_le_right _ _).trans_lt (half_lt_self hr₀)
  have hcl_sub : Metric.closedBall p r ⊆ tubularNbhd Ω r₀ := by
    intro x hx
    rw [mem_tubularNbhd_iff]
    refine ⟨⟨p, hp⟩, ?_⟩
    calc bdist Ω x
        ≤ dist x p := bdist_le_dist_of_mem_frontier x hp
      _ ≤ r := Metric.mem_closedBall.mp hx
      _ < r₀ := hr_lt_r₀
  have hK_ball : IsCompact (Metric.closedBall p r) := isCompact_closedBall p r
  have hne_ball : (Metric.closedBall p r).Nonempty := ⟨p, Metric.mem_closedBall_self hr_pos.le⟩
  have hnorm_cont : ContinuousOn (fun x : Cn n => ‖fderiv ℝ (realGrad (signedDist Ω)) x‖)
      (Metric.closedBall p r) :=
    (hfderiv_cont.mono hcl_sub).norm
  obtain ⟨x_max, _, hx_max⟩ := hK_ball.exists_isMaxOn hne_ball hnorm_cont
  let L : ℝ := max 0 ‖fderiv ℝ (realGrad (signedDist Ω)) x_max‖
  have hL_nn : 0 ≤ L := le_max_left _ _
  have hdiff_ball : ∀ x ∈ Metric.closedBall p r,
      DifferentiableAt ℝ (realGrad (signedDist Ω)) x := fun x hx =>
    (hgrad_cd.contDiffAt
      ((isOpen_tubularNbhd Ω r₀).mem_nhds (hcl_sub hx))).differentiableAt one_ne_zero
  have hfderiv_le_L : ∀ x ∈ Metric.closedBall p r,
      ‖fderiv ℝ (realGrad (signedDist Ω)) x‖ ≤ L := fun x hx =>
    (hx_max hx).trans (le_max_right _ _)
  have hgrad_lip : ∀ q₁ ∈ Metric.closedBall p r, ∀ q₂ ∈ Metric.closedBall p r,
      ‖realGrad (signedDist Ω) q₁ - realGrad (signedDist Ω) q₂‖ ≤ L * ‖q₁ - q₂‖ :=
    fun q₁ hq₁ q₂ hq₂ =>
      Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) hdiff_ball hfderiv_le_L
        (convex_closedBall p r) hq₂ hq₁
  let w : ℝ → ℝ := fun t => L * t
  have hloc1 : IsLocalDefiningFunction 1 Ω p (signedDist Ω) :=
    (isLocalDefiningFunction_signedDist hD.isOpen hr₀ hsd_cd hsd_grad hp).mono
      (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1)
      MeasureTheory.volume := by
    have hconst : MeasureTheory.IntegrableOn (fun _ : ℝ => L) (Set.Ioc (0 : ℝ) 1)
        MeasureTheory.volume :=
      (MeasureTheory.integrableOn_const
        (isCompact_Icc (a := (0 : ℝ)) (b := 1)).measure_lt_top.ne).mono_set
        Set.Ioc_subset_Icc_self
    exact hconst.congr_fun (fun t ht => (mul_div_cancel_right₀ L ht.1.ne').symm)
      measurableSet_Ioc
  refine ⟨r, signedDist Ω, w, hr_pos, hr_le_half, hloc1, mul_zero L, ?_, hint, ?_, ?_⟩
  · intro a _ b _ hab
    exact mul_le_mul_of_nonneg_left hab hL_nn
  · intro q hq hgrad0
    have h1 : ‖realGrad (signedDist Ω) q‖ = 1 :=
      hsd_grad q (hcl_sub (Metric.ball_subset_closedBall hq.2))
    rw [hgrad0, norm_zero] at h1
    exact zero_ne_one h1
  · intro q₁ hq₁ q₂ hq₂
    have hq₁_cl : q₁ ∈ Metric.closedBall p r := Metric.ball_subset_closedBall hq₁.2
    have hq₂_cl : q₂ ∈ Metric.closedBall p r := Metric.ball_subset_closedBall hq₂.2
    have hn₁ : ‖realGrad (signedDist Ω) q₁‖ = 1 := hsd_grad q₁ (hcl_sub hq₁_cl)
    have hn₂ : ‖realGrad (signedDist Ω) q₂‖ = 1 := hsd_grad q₂ (hcl_sub hq₂_cl)
    rw [hn₁, hn₂, inv_one, one_smul, one_smul]
    exact hgrad_lip q₁ hq₁_cl q₂ hq₂_cl

end PrivateHelpers

/-- [cor:smooth] **Corollary 6.14, Part 1** (Gromov hyperbolicity, finiteness and identification of
maximal type `M = M₁(Ω)`, and `M`-`ℂ`-convexity). Let `Ω ⋐ ℂⁿ`, `n ≥ 2`, be a bounded `ℂ`-convex
domain with `C^∞` boundary of finite type (`IsFiniteType Ω`). Then `(Ω, kobayashiDist Ω)` is Gromov
hyperbolic, `maxType Ω < ⊤`, `maxType Ω = maxLineType Ω`, and `Ω` satisfies `DirPowerBound M Ω`
with `M = (maxType Ω).toReal`. -/
theorem cor_6_14_type_and_power {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω) :
    IsGromovHyperbolicFor (kobayashiDist Ω) Ω ∧
    maxType Ω < ⊤ ∧
    maxType Ω = maxLineType Ω ∧
    DirPowerBound (maxType Ω).toReal Ω := by
  have hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω := prop_5_10_mpr hn Ω hb hc hs hf
  have hM₁_lt : maxPlaneType Ω 1 < ⊤ :=
    maxPlaneType_one_lt_top_of_isFiniteType (by omega) hb hc.isDomain hs hf
  let M₁ : ℝ := (maxPlaneType Ω 1).toReal
  have h2_le_M₁ : (2 : ℝ) ≤ M₁ := by
    have h2 := ENNReal.toReal_mono hM₁_lt.ne
      (two_le_maxPlaneType (by omega) (by omega) hb hc.isDomain)
    simpa [M₁] using h2
  have hM₁_pos : 0 < M₁ := by linarith
  have hdpb₁ : DirPowerBound M₁ Ω := dirPowerBound_maxLineType hn hb hc hs hM₁_lt
  obtain ⟨C_glob, hC_glob, hglob⟩ := (dirPowerBound_iff_global hb hM₁_pos).mp hdpb₁
  have hupper := lem_5_9_2 hn Ω hb hc hs C_glob (1 / M₁) hC_glob (one_div_pos.mpr hM₁_pos) hglob
  have hM_le : maxType Ω ≤ maxLineType Ω := by
    rw [maxType_le_iff]
    intro p hp
    calc oneType Ω p
        ≤ ENNReal.ofReal (1 / (1 / M₁)) := hupper p hp
      _ = ENNReal.ofReal M₁ := by rw [one_div_one_div]
      _ = maxPlaneType Ω 1 := ENNReal.ofReal_toReal hM₁_lt.ne
      _ = maxLineType Ω := (maxLineType_eq_maxPlaneType_one Ω).symm
  have hM_eq : maxType Ω = maxLineType Ω := le_antisymm hM_le (maxLineType_le_maxType Ω)
  have hM_lt : maxType Ω < ⊤ := by
    rw [hM_eq, maxLineType_eq_maxPlaneType_one]
    exact hM₁_lt
  have hdpb : DirPowerBound (maxType Ω).toReal Ω := by
    rw [hM_eq, maxLineType_eq_maxPlaneType_one]
    exact hdpb₁
  exact ⟨hG, hM_lt, hM_eq, hdpb⟩

/-- [cor:smooth] **Corollary 6.14, Part 2** (Logarithmic upper bound with `B = 1 / 2` on `C^∞`
domains). Let `Ω ⋐ ℂⁿ`, `n ≥ 2`, be a bounded `ℂ`-convex domain with `C^∞` boundary, and fix
`o ∈ Ω` and `R > max 1 (3 * Metric.diam Ω)`. Then there exists `A ≥ 0` such that
`kobayashiDist Ω o z ≤ A + (1 / 2) * log (R / bdist Ω z)` for all `z ∈ Ω`. -/
theorem cor_6_14_log_upper {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hs : HasSmoothBoundary Ω)
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    ∃ A : ℝ, 0 ≤ A ∧
      ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + (1 / 2 : ℝ) * Real.log (R / bdist Ω z) := by
  exact cor_6_9_log_upper (by omega) Ω hc.isDomain hb
    (hdini_of_hasSmoothBoundary (by omega) hb hc.isDomain hs) o ho R hR

/-- [cor:smooth] **Corollary 6.14, Part 3** (Two-sided interior Gromov-product bound with
coefficients `(1 / 4, M / 2)`). Under the hypotheses of Corollary 6.14, with
`M = (maxType Ω).toReal`, there exists `C₀ ≥ 0` such that for all `x, y ∈ Ω`,
`(1 / 4) * log (R / boundarySep Ω x y) - C₀ ≤ (x | y)_o ≤ (1 / 2) * M * log (R / boundarySep Ω x y) + C₀`. -/
theorem cor_6_14_gromov_product {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω)
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        (1 / 4 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
          gromovProductAt (kobayashiDist Ω) o x y ∧
        gromovProductAt (kobayashiDist Ω) o x y ≤
          (1 / 2 : ℝ) * (maxType Ω).toReal * Real.log (R / boundarySep Ω x y) + C₀ := by
  obtain ⟨hG, hM_lt, _, hdpb⟩ := cor_6_14_type_and_power hn Ω hb hc hs hf
  have h2_le : 2 ≤ (maxType Ω).toReal := two_le_maxType_toReal hn hb hc.isDomain hM_lt
  obtain ⟨C_r, hCr, hmc⟩ := (dirPowerBound_iff_global hb (by linarith)).mp hdpb
  exact cor_6_9_gromov_product (by omega) Ω hb hc (hasLipschitzBoundary_of_hasSmoothBoundary hs)
    hG (maxType Ω).toReal C_r (by linarith) hCr hmc
    (hdini_of_hasSmoothBoundary (by omega) hb hc.isDomain hs) o ho R hR

/-- [cor:smooth] **Corollary 6.14, Part 4** (Sequential Gromov-boundary identification and visual
comparison `(6.27)` with exponents `(ε / 4, ε M / 2)`). Under the hypotheses of Corollary 6.14,
Gromov sequences and equivalence classes in `Ω` correspond topologically to `frontier Ω`, and
distinct boundary points `p ≠ q ∈ frontier Ω` satisfy `(6.20)` with coefficients
`(1 / 4, (maxType Ω).toReal / 2)` (encoding `(6.27)` and inverse Hölder exponent `2 / (ε M)`). -/
theorem cor_6_14_boundary_seq {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω)
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    (∀ x : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) →
      (Filter.Tendsto
        (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (x jk.2))
        (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
        ∃ p ∈ frontier Ω, Filter.Tendsto x Filter.atTop (𝓝 p))) ∧
    (∀ p ∈ frontier Ω, ∀ x y : ℕ → Cn n,
      (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
      Filter.Tendsto x Filter.atTop (𝓝 p) →
        (Filter.Tendsto
          (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (y jk.2))
          (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
          Filter.Tendsto y Filter.atTop (𝓝 p))) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, p ≠ q →
        ∀ x y : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
          Filter.Tendsto x Filter.atTop (𝓝 p) → Filter.Tendsto y Filter.atTop (𝓝 q) →
          ∀ η : ℝ, 0 < η →
            ∀ᶠ j in Filter.atTop,
              (1 / 4 : ℝ) * Real.log (R / ‖p - q‖) - C₀ - η ≤
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
              gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                (1 / 2 : ℝ) * (maxType Ω).toReal * Real.log (R / ‖p - q‖) + C₀ + η) := by
  obtain ⟨hG, hM_lt, _, hdpb⟩ := cor_6_14_type_and_power hn Ω hb hc hs hf
  have h2_le : 2 ≤ (maxType Ω).toReal := two_le_maxType_toReal hn hb hc.isDomain hM_lt
  obtain ⟨C_r, hCr, hmc⟩ := (dirPowerBound_iff_global hb (by linarith)).mp hdpb
  exact cor_6_9_boundary_seq (by omega) Ω hb hc (hasLipschitzBoundary_of_hasSmoothBoundary hs)
    hG (maxType Ω).toReal C_r (by linarith) hCr hmc
    (hdini_of_hasSmoothBoundary (by omega) hb hc.isDomain hs) o ho R hR

/-- [cor:smooth] **Corollary 6.14, Part 5** (Sharpened `(1 / 2, M / 2)` comparison in the convex
smooth finite-type case). If in addition `Ω` is convex (`Convex ℝ Ω`), then the lower coefficient
`1 / 4` is sharpened to `1 / 2` in both the interior and sequential boundary Gromov-product bounds
(replacing `ε / 4` by `ε / 2` on the right of `(6.27)`). -/
theorem cor_6_14_convex {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω) (hconv : Convex ℝ Ω)
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        (1 / 2 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
          gromovProductAt (kobayashiDist Ω) o x y ∧
        gromovProductAt (kobayashiDist Ω) o x y ≤
          (1 / 2 : ℝ) * (maxType Ω).toReal * Real.log (R / boundarySep Ω x y) + C₀) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, p ≠ q →
        ∀ x y : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
          Filter.Tendsto x Filter.atTop (𝓝 p) → Filter.Tendsto y Filter.atTop (𝓝 q) →
          ∀ η : ℝ, 0 < η →
            ∀ᶠ j in Filter.atTop,
              (1 / 2 : ℝ) * Real.log (R / ‖p - q‖) - C₀ - η ≤
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
              gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                (1 / 2 : ℝ) * (maxType Ω).toReal * Real.log (R / ‖p - q‖) + C₀ + η) := by
  obtain ⟨hG, hM_lt, _, hdpb⟩ := cor_6_14_type_and_power hn Ω hb hc hs hf
  have h2_le : 2 ≤ (maxType Ω).toReal := two_le_maxType_toReal hn hb hc.isDomain hM_lt
  obtain ⟨C_r, hCr, hmc⟩ := (dirPowerBound_iff_global hb (by linarith)).mp hdpb
  obtain ⟨A, hA, hlog⟩ := cor_6_14_log_upper hn Ω hb hc hs o ho R hR
  exact ⟨cor_6_11_gromov_product (by omega) Ω hc.isDomain hb hconv hG
      (maxType Ω).toReal C_r (by linarith) hCr hmc o ho R A (1 / 2) hR hA (by norm_num) hlog,
    (cor_6_11_boundary_seq (by omega) Ω hc.isDomain hb hconv hG
      (maxType Ω).toReal C_r (by linarith) hCr hmc o ho R A (1 / 2) hR hA (by norm_num) hlog).2.2⟩

/-- [cor:smooth] **Corollary 6.14** (Maximal type and the visual boundary). Let `Ω ⋐ ℂⁿ`, `n ≥ 2`,
be a bounded `ℂ`-convex domain with `C^∞` boundary of finite type (`IsFiniteType Ω`), put
`M = (maxType Ω).toReal`, and fix `o ∈ Ω` and `R > max 1 (3 * Metric.diam Ω)`. Then:
1. *(Hyperbolicity, finiteness, and maximal-type power bound)* `(Ω, kobayashiDist Ω)` is Gromov
 hyperbolic, `maxType Ω < ⊤`, `maxType Ω = maxLineType Ω`, and `DirPowerBound M Ω` holds.
2. *(Logarithmic upper bound with `B = 1 / 2`)* `(6.3)` holds with `B = 1 / 2` and some `A ≥ 0`.
3. *(Interior and sequential boundary Gromov-product bounds `(6.27)`)* Both the interior
 Gromov-product estimate `(6.4)` and the sequential Gromov-boundary identification and asymptotic
 boundary Gromov-product estimate `(6.20)` hold with coefficients `(1 / 4, M / 2)` (corresponding
 to visual exponents `(ε / 4, ε M / 2)` and inverse Hölder exponent `2 / (ε M)`).
4. *(Convex sharpening)* If `Ω` is convex (`Convex ℝ Ω`), the lower coefficient `1 / 4` can be
 replaced by `1 / 2` in both the interior and boundary Gromov-product estimates (replacing `ε / 4`
 by `ε / 2` in `(6.27)`).

Encoding notes:
- Exact hypotheses: `cor_6_14` assumes only `2 ≤ n`, `Bornology.IsBounded Ω`, `IsCConvex Ω`,
 `HasSmoothBoundary Ω`, `IsFiniteType Ω`, `o ∈ Ω`, and `max 1 (3 * Metric.diam Ω) < R`, and proves
 Gromov hyperbolicity, `maxType Ω < ⊤` (eliminating `ENNReal.top_toReal = 0` junk; together with
 `two_le_maxType_toReal`, this yields `2 ≤ M`), `maxType Ω = maxLineType Ω`, and
 `DirPowerBound M Ω`.
- Gromov boundary & visual metrics: encoded sequentially via `gromovProductAt` and
 `(6.20)` on `frontier Ω`, matching `thm_6_1_boundary_seq`.
- Multi-part split: conjunction of `cor_6_14_type_and_power`, `cor_6_14_log_upper`,
 `cor_6_14_gromov_product`, `cor_6_14_boundary_seq`, and `cor_6_14_convex`. -/
theorem cor_6_14 {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω)
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    IsGromovHyperbolicFor (kobayashiDist Ω) Ω ∧
    maxType Ω < ⊤ ∧
    maxType Ω = maxLineType Ω ∧
    DirPowerBound (maxType Ω).toReal Ω ∧
    (∃ A : ℝ, 0 ≤ A ∧
      ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + (1 / 2 : ℝ) * Real.log (R / bdist Ω z)) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        (1 / 4 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
          gromovProductAt (kobayashiDist Ω) o x y ∧
        gromovProductAt (kobayashiDist Ω) o x y ≤
          (1 / 2 : ℝ) * (maxType Ω).toReal * Real.log (R / boundarySep Ω x y) + C₀) ∧
    ((∀ x : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) →
      (Filter.Tendsto
        (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (x jk.2))
        (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
        ∃ p ∈ frontier Ω, Filter.Tendsto x Filter.atTop (𝓝 p))) ∧
    (∀ p ∈ frontier Ω, ∀ x y : ℕ → Cn n,
      (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
      Filter.Tendsto x Filter.atTop (𝓝 p) →
        (Filter.Tendsto
          (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (y jk.2))
          (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
          Filter.Tendsto y Filter.atTop (𝓝 p))) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, p ≠ q →
        ∀ x y : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
          Filter.Tendsto x Filter.atTop (𝓝 p) → Filter.Tendsto y Filter.atTop (𝓝 q) →
          ∀ η : ℝ, 0 < η →
            ∀ᶠ j in Filter.atTop,
              (1 / 4 : ℝ) * Real.log (R / ‖p - q‖) - C₀ - η ≤
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
              gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                (1 / 2 : ℝ) * (maxType Ω).toReal * Real.log (R / ‖p - q‖) + C₀ + η)) ∧
    (Convex ℝ Ω →
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω,
          (1 / 2 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
            gromovProductAt (kobayashiDist Ω) o x y ∧
          gromovProductAt (kobayashiDist Ω) o x y ≤
            (1 / 2 : ℝ) * (maxType Ω).toReal * Real.log (R / boundarySep Ω x y) + C₀) ∧
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, p ≠ q →
          ∀ x y : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
            Filter.Tendsto x Filter.atTop (𝓝 p) → Filter.Tendsto y Filter.atTop (𝓝 q) →
            ∀ η : ℝ, 0 < η →
              ∀ᶠ j in Filter.atTop,
                (1 / 2 : ℝ) * Real.log (R / ‖p - q‖) - C₀ - η ≤
                  gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                  (1 / 2 : ℝ) * (maxType Ω).toReal * Real.log (R / ‖p - q‖) + C₀ + η)) := by
  obtain ⟨hG, hM_lt, hM_eq, hdpb⟩ := cor_6_14_type_and_power hn Ω hb hc hs hf
  exact ⟨hG, hM_lt, hM_eq, hdpb,
    cor_6_14_log_upper hn Ω hb hc hs o ho R hR,
    cor_6_14_gromov_product hn Ω hb hc hs hf o ho R hR,
    cor_6_14_boundary_seq hn Ω hb hc hs hf o ho R hR,
    fun hconv => cor_6_14_convex hn Ω hb hc hs hf hconv o ho R hR⟩

end CConvexGromov.Paper
