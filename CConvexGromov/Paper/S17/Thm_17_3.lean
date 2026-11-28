import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Foundations.API.Bergman
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Cited.NpzBergmanKernel
import CConvexGromov.Cited.BergmanReproducing
import CConvexGromov.Cited.KohnNirenberg
import CConvexGromov.Paper.S02.Lem_2_1
import CConvexGromov.Paper.S05.Lem_5_9
import CConvexGromov.Paper.S17.Lem_17_2
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 17, Theorem 17.3: Directional necessity from canonical solutions

Paper reference: Section 17, Theorem 17.3 (`[thm:analytic-necessity]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped ENNReal

section Thm173Helpers

open MeasureTheory Metric Set Filter
open scoped ContDiff InnerProductSpace NNReal Real Topology

/-! ### 1. `HasSmoothBoundary` implies `HasLipschitzBoundary` -/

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

/-! ### 2. Unit polydisc, diagonal scaling, and affine polydisc Jacobian -/

private def unitPolydisc (n : ℕ) : Set (Cn n) :=
  {ξ : Cn n | ∀ j : Fin n, ‖ξ.ofLp j‖ < 1}

private lemma isOpen_unitPolydisc (n : ℕ) : IsOpen (unitPolydisc n) := by
  have heq : unitPolydisc n =
      ⋂ j : Fin n, (fun ξ : Cn n => ξ.ofLp j) ⁻¹' Metric.ball (0 : ℂ) 1 := by
    ext ξ; simp [unitPolydisc]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_ball.preimage (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) j)

private lemma zero_mem_unitPolydisc (n : ℕ) : (0 : Cn n) ∈ unitPolydisc n :=
  fun _ => by simp

private lemma unitPolydisc_subset_closedBall (n : ℕ) :
    unitPolydisc n ⊆ Metric.closedBall (0 : Cn n) (Real.sqrt (n : ℝ)) := by
  intro ξ hξ
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖ξ‖ ^ 2 ≤ (n : ℝ) := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ j : Fin n, ‖ξ.ofLp j‖ ^ 2
        ≤ ∑ _j : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := (hξ j).le
          nlinarith [norm_nonneg (ξ.ofLp j)]
      _ = (n : ℝ) := by simp
  exact Real.le_sqrt_of_sq_le hsq

private lemma volume_unitPolydisc_pos_and_lt_top (n : ℕ) :
    0 < volume.real (unitPolydisc n) ∧ volume (unitPolydisc n) < ⊤ := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  have hlt : volume (unitPolydisc n) < ⊤ :=
    (measure_mono (unitPolydisc_subset_closedBall n)).trans_lt
      (isCompact_closedBall (0 : Cn n) (Real.sqrt (n : ℝ))).measure_lt_top
  have hpos : 0 < volume (unitPolydisc n) :=
    (isOpen_unitPolydisc n).measure_pos volume ⟨0, zero_mem_unitPolydisc n⟩
  exact ⟨ENNReal.toReal_pos hpos.ne' hlt.ne, hlt⟩

private lemma volume_cn0_eq_dirac : (volume : Measure (Cn 0)) = Measure.dirac 0 := by
  let e0 : Cn 0 ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 0) :=
    { toFun := fun _ => 0
      invFun := fun _ => 0
      left_inv := fun _ => Subsingleton.elim _ _
      right_inv := fun _ => Subsingleton.elim _ _
      map_add' := fun _ _ => Subsingleton.elim _ _
      map_smul' := fun _ _ => Subsingleton.elim _ _
      norm_map' := fun x => by simp [Subsingleton.elim x 0] }
  rw [← e0.symm.measurePreserving.map_eq, volume_euclideanSpace_eq_dirac (Fin 0)]
  ext s hs
  rw [Measure.map_apply e0.symm.continuous.measurable hs,
    Measure.dirac_apply' 0 (hs.preimage e0.symm.continuous.measurable),
    Measure.dirac_apply' 0 hs]
  by_cases h0 : (0 : Cn 0) ∈ s <;> simp [h0]

private noncomputable def splitCn (m : ℕ) : Cn (m + 1) ≃ₗᵢ[ℂ] WithLp 2 (Cn m × ℂ) where
  toFun ξ := WithLp.toLp 2 (WithLp.toLp 2 (Fin.init ξ.ofLp), ξ.ofLp (Fin.last m))
  invFun p := WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) p.ofLp.1.ofLp p.ofLp.2)
  left_inv ξ := by
    apply PiLp.ext
    intro j
    exact congrFun (Fin.snoc_init_self ξ.ofLp) j
  right_inv p := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply PiLp.ext; intro i; simp [Fin.init]
    · simp
  map_add' _ _ := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (PiLp.ext fun _ => rfl) rfl
  map_smul' _ _ := by
    apply WithLp.ofLp_injective 2
    exact Prod.ext (PiLp.ext fun _ => rfl) rfl
  norm_map' ξ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp only [PiLp.norm_sq_eq_of_L2]
    exact (Fin.sum_univ_castSucc (fun j : Fin (m + 1) => ‖ξ.ofLp j‖ ^ 2)).symm

private noncomputable def splitCnReal (m : ℕ) : Cn (m + 1) ≃ₗᵢ[ℝ] WithLp 2 (Cn m × ℂ) :=
  { (splitCn m).toLinearEquiv.restrictScalars ℝ with
    norm_map' := (splitCn m).norm_map }

private noncomputable def embedInitCn (m : ℕ) : Cn m →ₗᵢ[ℂ] Cn (m + 1) where
  toFun y := WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) y.ofLp 0)
  map_add' _ _ := by
    apply PiLp.ext; intro j; refine Fin.lastCases (by simp) (fun _ => by simp) j
  map_smul' _ _ := by
    apply PiLp.ext; intro j; refine Fin.lastCases (by simp) (fun _ => by simp) j
  norm_map' y := by
    change ‖(WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) y.ofLp 0) : Cn (m + 1))‖ = ‖y‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, Fin.sum_univ_castSucc]
    simp

private noncomputable def snocCnMeasEquiv (m : ℕ) : (Cn m × ℂ) ≃ᵐ Cn (m + 1) :=
  (MeasurableEquiv.toLp 2 (Cn m × ℂ)).trans (splitCnReal m).symm.toMeasurableEquiv

private lemma measurePreserving_snocCnMeasEquiv (m : ℕ) :
    MeasurePreserving (snocCnMeasEquiv m) (volume.prod volume) volume := by
  have : FiniteDimensional ℝ (WithLp 2 (Cn m × ℂ)) :=
    (splitCnReal m).toLinearEquiv.finiteDimensional
  exact (WithLp.volume_preserving_toLp (Cn m) ℂ).trans (splitCnReal m).symm.measurePreserving

private lemma snocCnMeasEquiv_apply (m : ℕ) (y : Cn m) (ζ : ℂ) :
    snocCnMeasEquiv m (y, ζ) =
      embedInitCn m y + ζ • EuclideanSpace.single (Fin.last m) (1 : ℂ) := by
  change WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) y.ofLp ζ) = _
  apply PiLp.ext
  intro j
  refine Fin.lastCases (by simp [embedInitCn])
    (fun i => by simp [embedInitCn, ne_of_lt (Fin.castSucc_lt_last i)]) j

private lemma snocCnMeasEquiv_mem_unitPolydisc {m : ℕ} {y : Cn m} {ζ : ℂ} :
    snocCnMeasEquiv m (y, ζ) ∈ unitPolydisc (m + 1) ↔
      y ∈ unitPolydisc m ∧ ζ ∈ Metric.ball (0 : ℂ) 1 := by
  change (∀ j : Fin (m + 1), ‖Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) y.ofLp ζ j‖ < 1) ↔ _
  rw [Fin.forall_fin_succ', mem_ball_zero_iff]
  simp [unitPolydisc]

private lemma det_complex_smul_id (d : ℂ) :
    LinearMap.det ((d • (1 : ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ) = ‖d‖ ^ 2 := by
  let e : ℂ ≃ₗ[ℝ] ℝ × ℝ := Complex.equivRealProdCLM.toLinearEquiv
  let L : ℂ →ₗ[ℝ] ℂ := (d • (1 : ℂ →L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
  have hconj : e.conj L =
      Matrix.toLin (.finTwoProd ℝ) (.finTwoProd ℝ) !![d.re, -d.im; d.im, d.re] := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply Prod.ext
    · simp [e, L, LinearEquiv.conj_apply, Complex.equivRealProdCLM_symm_apply,
        Matrix.toLin_finTwoProd_apply, mul_comm, sub_eq_add_neg, add_comm]
    · simp [e, L, LinearEquiv.conj_apply, Complex.equivRealProdCLM_symm_apply,
        Matrix.toLin_finTwoProd_apply, mul_comm, add_comm]
  have hdet_eq : LinearMap.det (e.conj L) = LinearMap.det L := LinearMap.det_conj L e
  change LinearMap.det L = ‖d‖ ^ 2
  rw [← hdet_eq, hconj, LinearMap.det_toLin, Matrix.det_fin_two_of]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  ring

private lemma lintegral_complex_scale {r : ℝ} (hr : 0 < r) {f : ℂ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ w : ℂ, f w) = ENNReal.ofReal (r ^ 2) * ∫⁻ ζ : ℂ, f ((r : ℂ) * ζ) := by
  let T : ℂ →L[ℝ] ℂ := (r : ℂ) • (1 : ℂ →L[ℝ] ℂ)
  have hT_apply : ∀ ζ : ℂ, T ζ = (r : ℂ) * ζ := fun ζ => by simp [T]
  have hfderiv : ∀ ζ ∈ (Set.univ : Set ℂ), HasFDerivWithinAt T T Set.univ ζ :=
    fun ζ _ => T.hasFDerivAt.hasFDerivWithinAt
  have hinj : InjOn T Set.univ := by
    intro x _ y _ hxy
    simp only [hT_apply] at hxy
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne') hxy
  have himg : T '' Set.univ = Set.univ := by
    ext w
    simp only [mem_image, mem_univ, true_and, iff_true]
    refine ⟨((r⁻¹ : ℝ) : ℂ) * w, ?_⟩
    rw [hT_apply, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne',
      Complex.ofReal_one, one_mul]
  have hdet : |T.det| = r ^ 2 := by
    change |LinearMap.det (( (r : ℂ) • (1 : ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ)| = r ^ 2
    rw [det_complex_smul_id, Complex.norm_real, Real.norm_of_nonneg hr.le,
      abs_of_nonneg (sq_nonneg r)]
  have hjac := lintegral_image_eq_lintegral_abs_det_fderiv_mul volume MeasurableSet.univ
    hfderiv hinj f
  rw [himg, Measure.restrict_univ] at hjac
  rw [hjac]
  simp_rw [hdet, hT_apply]
  exact lintegral_const_mul _ (hf.comp (continuous_const.mul continuous_id).measurable)

private noncomputable def diagScale {n : ℕ} (r : Fin n → ℝ) (ξ : Cn n) : Cn n :=
  WithLp.toLp 2 (fun j => ((r j : ℝ) : ℂ) * ξ.ofLp j)

private lemma continuous_diagScale {n : ℕ} (r : Fin n → ℝ) : Continuous (diagScale r) := by
  unfold diagScale
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => ?_)
  exact continuous_const.mul (PiLp.continuous_apply 2 _ j)

private lemma lintegral_comp_diagScale :
    ∀ {n : ℕ} {r : Fin n → ℝ} (_hr : ∀ j : Fin n, 0 < r j) {F : Cn n → ℝ≥0∞}
      (_hF : Measurable F),
      (∫⁻ y : Cn n, F y) =
        ENNReal.ofReal (∏ j : Fin n, (r j) ^ 2) * ∫⁻ ξ : Cn n, F (diagScale r ξ)
  | 0, r, _, F, _ => by
      have h0 : diagScale r (0 : Cn 0) = 0 := Subsingleton.elim _ _
      rw [Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, one_mul,
        volume_cn0_eq_dirac, lintegral_dirac, lintegral_dirac, h0]
  | m + 1, r, hr, F, hF => by
      let e := snocCnMeasEquiv m
      have he_mp := measurePreserving_snocCnMeasEquiv m
      have hr_init : ∀ i : Fin m, 0 < Fin.init r i := fun i => hr i.castSucc
      let rl : ℝ := r (Fin.last m)
      have hrl : 0 < rl := hr (Fin.last m)
      have hscale_snoc : ∀ (y : Cn m) (ζ : ℂ),
          e (diagScale (Fin.init r) y, (rl : ℂ) * ζ) = diagScale r (e (y, ζ)) := by
        intro y ζ
        change WithLp.toLp 2 (Fin.snoc (diagScale (Fin.init r) y).ofLp ((rl : ℂ) * ζ)) =
          diagScale r (WithLp.toLp 2 (Fin.snoc y.ofLp ζ))
        apply PiLp.ext
        intro j
        refine Fin.lastCases (by simp [diagScale, rl]) (fun i => by simp [diagScale, Fin.init]) j
      have hlhs : (∫⁻ η : Cn (m + 1), F η) = ∫⁻ y : Cn m, ∫⁻ w : ℂ, F (e (y, w)) := by
        rw [← he_mp.lintegral_comp_emb e.measurableEmbedding F]
        exact lintegral_prod (fun p : Cn m × ℂ => F (e p)) (hF.comp e.measurable).aemeasurable
      have hrhs : (∫⁻ ξ : Cn (m + 1), F (diagScale r ξ)) =
          ∫⁻ y : Cn m, ∫⁻ ζ : ℂ, F (e (diagScale (Fin.init r) y, (rl : ℂ) * ζ)) := by
        have hF_sc : Measurable (fun ξ => F (diagScale r ξ)) :=
          hF.comp (continuous_diagScale r).measurable
        rw [← he_mp.lintegral_comp_emb e.measurableEmbedding (fun ξ => F (diagScale r ξ))]
        rw [lintegral_prod (fun p : Cn m × ℂ => F (diagScale r (e p)))
          (hF_sc.comp e.measurable).aemeasurable]
        refine lintegral_congr fun y => lintegral_congr fun ζ => ?_
        rw [hscale_snoc]
      rw [hlhs, hrhs]
      have hinner : ∀ y : Cn m,
          (∫⁻ w : ℂ, F (e (y, w))) =
            ENNReal.ofReal (rl ^ 2) * ∫⁻ ζ : ℂ, F (e (y, (rl : ℂ) * ζ)) := by
        intro y
        refine lintegral_complex_scale hrl ?_
        exact hF.comp (e.measurable.comp (measurable_const.prodMk measurable_id))
      simp_rw [hinner]
      have hpair_meas : Measurable (fun p : Cn m × ℂ => F (e (p.1, (rl : ℂ) * p.2))) :=
        hF.comp (e.measurable.comp
          (measurable_fst.prodMk ((continuous_const.mul continuous_id).measurable.comp measurable_snd)))
      let G : Cn m → ℝ≥0∞ := fun y => ∫⁻ ζ : ℂ, F (e (y, (rl : ℂ) * ζ))
      have hG_meas : Measurable G := hpair_meas.lintegral_prod_right'
      rw [lintegral_const_mul _ hG_meas, lintegral_comp_diagScale hr_init hG_meas]
      have hprod : (∏ j : Fin (m + 1), (r j) ^ 2) =
          rl ^ 2 * ∏ i : Fin m, (Fin.init r i) ^ 2 := by
        rw [Fin.prod_univ_castSucc, mul_comm]
        rfl
      rw [hprod, ENNReal.ofReal_mul (sq_nonneg rl), mul_assoc]

private lemma measure_map_diagScale {n : ℕ} {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j) :
    Measure.map (diagScale r) (MeasureSpace.volume (α := Cn n)) =
      ENNReal.ofReal ((∏ j : Fin n, (r j) ^ 2)⁻¹) • MeasureSpace.volume (α := Cn n) := by
  let J : ℝ := ∏ j : Fin n, (r j) ^ 2
  have hJ_pos : 0 < J := Finset.prod_pos fun j _ => sq_pos_of_pos (hr j)
  ext s hs
  rw [Measure.map_apply (continuous_diagScale r).measurable hs, Measure.smul_apply, smul_eq_mul]
  have hlin := lintegral_comp_diagScale hr (measurable_const.indicator hs :
    Measurable (s.indicator (fun _ : Cn n => (1 : ℝ≥0∞))))
  have hl : (∫⁻ y : Cn n, s.indicator (fun _ => (1 : ℝ≥0∞)) y) = volume s :=
    lintegral_indicator_one hs
  have hr_eq : (∫⁻ ξ : Cn n, s.indicator (fun _ => (1 : ℝ≥0∞)) (diagScale r ξ)) =
      volume (diagScale r ⁻¹' s) := by
    change (∫⁻ ξ : Cn n, (diagScale r ⁻¹' s).indicator 1 ξ) = volume (diagScale r ⁻¹' s)
    exact lintegral_indicator_one (hs.preimage (continuous_diagScale r).measurable)
  rw [hl, hr_eq] at hlin
  calc volume (diagScale r ⁻¹' s)
      = (ENNReal.ofReal J⁻¹ * ENNReal.ofReal J) * volume (diagScale r ⁻¹' s) := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hJ_pos.le), inv_mul_cancel₀ hJ_pos.ne',
          ENNReal.ofReal_one, one_mul]
    _ = ENNReal.ofReal J⁻¹ * (ENNReal.ofReal J * volume (diagScale r ⁻¹' s)) := mul_assoc _ _ _
    _ = ENNReal.ofReal J⁻¹ * volume s := by rw [← hlin]

private lemma ortho_span_top {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u) :
    ⊤ ≤ Submodule.span ℂ (Set.range u) := by
  cases n with
  | zero =>
    intro x _
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx]
    exact Submodule.zero_mem _
  | succ m =>
    have hcard : Fintype.card (Fin (m + 1)) = Module.finrank ℂ (Cn (m + 1)) :=
      (Fintype.card_fin (m + 1)).trans (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := m + 1)).symm
    let b : Module.Basis (Fin (m + 1)) ℂ (Cn (m + 1)) :=
      basisOfOrthonormalOfCardEqFinrank hu hcard
    have hb : (b : Fin (m + 1) → Cn (m + 1)) = u :=
      coe_basisOfOrthonormalOfCardEqFinrank hu hcard
    rw [← hb]
    exact b.span_eq.ge

private noncomputable def orthoBasis {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u) :
    OrthonormalBasis (Fin n) ℂ (Cn n) :=
  OrthonormalBasis.mk hu (ortho_span_top hu)

private lemma orthoBasis_apply {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u) (j : Fin n) :
    (orthoBasis hu j : Cn n) = u j := by
  simp [orthoBasis]

private noncomputable def orthoEquiv {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u) :
    Cn n ≃ₗᵢ[ℂ] Cn n :=
  (orthoBasis hu).repr.symm

private lemma orthoEquiv_apply {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u) (η : Cn n) :
    orthoEquiv hu η = ∑ j : Fin n, (η.ofLp j) • u j := by
  have hsum := ((orthoBasis hu).sum_repr ((orthoBasis hu).repr.symm η)).symm
  rw [(orthoBasis hu).repr.apply_symm_apply] at hsum
  simpa [orthoEquiv, orthoBasis_apply] using hsum

private lemma orthoEquiv_symm_ofLp {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (w : Cn n) (j : Fin n) :
    ((orthoEquiv hu).symm w).ofLp j = ⟪u j, w⟫_ℂ := by
  change ((orthoBasis hu).repr w).ofLp j = ⟪u j, w⟫_ℂ
  rw [OrthonormalBasis.repr_apply_apply, orthoBasis_apply]

private noncomputable def polydiscMap {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) (r : Fin n → ℝ) (ξ : Cn n) : Cn n :=
  z + orthoEquiv hu (diagScale r ξ)

private noncomputable def polydiscMapInv {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) (r : Fin n → ℝ) (x : Cn n) : Cn n :=
  diagScale (fun j => (r j)⁻¹) ((orthoEquiv hu).symm (x - z))

private lemma polydiscMap_apply {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) (r : Fin n → ℝ) (ξ : Cn n) :
    polydiscMap hu z r ξ = z + ∑ j : Fin n, (((r j : ℝ) : ℂ) * ξ.ofLp j) • u j := by
  simp [polydiscMap, orthoEquiv_apply, diagScale]

private lemma polydiscMap_left_inv {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j) (ξ : Cn n) :
    polydiscMapInv hu z r (polydiscMap hu z r ξ) = ξ := by
  unfold polydiscMapInv polydiscMap
  rw [add_sub_cancel_left, LinearIsometryEquiv.symm_apply_apply]
  apply PiLp.ext
  intro j
  simp only [diagScale, WithLp.ofLp_toLp]
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ (hr j).ne', Complex.ofReal_one, one_mul]

private lemma polydiscMap_right_inv {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j) (x : Cn n) :
    polydiscMap hu z r (polydiscMapInv hu z r x) = x := by
  unfold polydiscMap polydiscMapInv
  have hsc : diagScale r (diagScale (fun j => (r j)⁻¹) ((orthoEquiv hu).symm (x - z))) =
      (orthoEquiv hu).symm (x - z) := by
    apply PiLp.ext
    intro j
    simp only [diagScale, WithLp.ofLp_toLp]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hr j).ne', Complex.ofReal_one, one_mul]
  rw [hsc, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel]

private lemma polydiscMap_injective {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j) :
    Function.Injective (polydiscMap hu z r) :=
  Function.LeftInverse.injective (polydiscMap_left_inv hu z hr)

private lemma polydiscMap_image_eq_preimage {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j) (S : Set (Cn n)) :
    polydiscMap hu z r '' S = polydiscMapInv hu z r ⁻¹' S := by
  ext x
  simp only [mem_image, mem_preimage]
  constructor
  · rintro ⟨ξ, hξ, rfl⟩
    rwa [polydiscMap_left_inv hu z hr]
  · intro hx
    exact ⟨polydiscMapInv hu z r x, hx, polydiscMap_right_inv hu z hr x⟩

private lemma contDiff_coord_ofLp {n : ℕ} (j : Fin n) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun ξ : Cn n => ξ.ofLp j) :=
  (contDiff_apply ℝ ℂ j).comp PiLp.contDiff_ofLp

private lemma contDiff_diagScale {n : ℕ} (r : Fin n → ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) (diagScale r) :=
  PiLp.contDiff_toLp.comp
    (contDiff_pi.mpr fun j => contDiff_const.mul (contDiff_coord_ofLp j))

private lemma contDiff_polydiscMap {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) (r : Fin n → ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) (polydiscMap hu z r) := by
  unfold polydiscMap
  let U_clm : Cn n →L[ℝ] Cn n :=
    (orthoEquiv hu).toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  exact contDiff_const.add (U_clm.contDiff.comp (contDiff_diagScale r))

private lemma contDiff_polydiscMapInv {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) (r : Fin n → ℝ) :
    ContDiff ℝ (∞ : ℕ∞ω) (polydiscMapInv hu z r) := by
  unfold polydiscMapInv
  let Uinv_clm : Cn n →L[ℝ] Cn n :=
    (orthoEquiv hu).symm.toContinuousLinearEquiv.toContinuousLinearMap.restrictScalars ℝ
  exact (contDiff_diagScale (fun j => (r j)⁻¹)).comp
    (Uinv_clm.contDiff.comp (contDiff_id.sub contDiff_const))

private lemma measure_map_polydiscMap {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j) :
    Measure.map (polydiscMap hu z r) (MeasureSpace.volume (α := Cn n)) =
      ENNReal.ofReal ((∏ j : Fin n, (r j) ^ 2)⁻¹) • MeasureSpace.volume (α := Cn n) := by
  let U_real : Cn n ≃ₗᵢ[ℝ] Cn n :=
    { (orthoEquiv hu).toLinearEquiv.restrictScalars ℝ with
      norm_map' := (orthoEquiv hu).norm_map }
  let T : Cn n → Cn n := fun η => z + U_real η
  have hT_mp : MeasurePreserving T
      (MeasureSpace.volume (α := Cn n)) (MeasureSpace.volume (α := Cn n)) :=
    (measurePreserving_add_left (MeasureSpace.volume (α := Cn n)) z).comp U_real.measurePreserving
  have hcomp : polydiscMap hu z r = T ∘ diagScale r := rfl
  rw [hcomp, ← Measure.map_map hT_mp.measurable (continuous_diagScale r).measurable,
    measure_map_diagScale hr, Measure.map_smul _ hT_mp.measurable.aemeasurable, hT_mp.map_eq]

private lemma integrable_comp_polydiscMap_iff {E : Type*} [NormedAddCommGroup E]
    {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j) (G : Cn n → E) :
    Integrable (fun ξ => G (polydiscMap hu z r ξ)) volume ↔ Integrable G volume := by
  let J : ℝ := ∏ j : Fin n, (r j) ^ 2
  have hJ_pos : 0 < J := Finset.prod_pos fun j _ => sq_pos_of_pos (hr j)
  have hJ_inv_ne : ENNReal.ofReal J⁻¹ ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (inv_pos.mpr hJ_pos)).ne'
  let e : Cn n ≃ₜ Cn n :=
    { toFun := polydiscMap hu z r
      invFun := polydiscMapInv hu z r
      left_inv := polydiscMap_left_inv hu z hr
      right_inv := polydiscMap_right_inv hu z hr
      continuous_toFun := (contDiff_polydiscMap hu z r).continuous
      continuous_invFun := (contDiff_polydiscMapInv hu z r).continuous }
  exact (e.measurableEmbedding.integrable_map_iff (g := G)
    (μ := MeasureSpace.volume (α := Cn n))).symm.trans
    (by change Integrable G
          (Measure.map (polydiscMap hu z r) (MeasureSpace.volume (α := Cn n))) ↔
          Integrable G volume
        rw [measure_map_polydiscMap hu z hr]
        exact integrable_smul_measure hJ_inv_ne ENNReal.ofReal_ne_top)

private lemma integral_comp_polydiscMap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j) (G : Cn n → E) :
    ∫ x : Cn n, G x = (∏ j : Fin n, (r j) ^ 2) • ∫ ξ : Cn n, G (polydiscMap hu z r ξ) := by
  let J : ℝ := ∏ j : Fin n, (r j) ^ 2
  have hJ_pos : 0 < J := Finset.prod_pos fun j _ => sq_pos_of_pos (hr j)
  let e : Cn n ≃ₜ Cn n :=
    { toFun := polydiscMap hu z r
      invFun := polydiscMapInv hu z r
      left_inv := polydiscMap_left_inv hu z hr
      right_inv := polydiscMap_right_inv hu z hr
      continuous_toFun := (contDiff_polydiscMap hu z r).continuous
      continuous_invFun := (contDiff_polydiscMapInv hu z r).continuous }
  have hmap : (∫ x, G x ∂Measure.map (polydiscMap hu z r) (MeasureSpace.volume (α := Cn n))) =
      ∫ ξ, G (polydiscMap hu z r ξ) :=
    e.measurableEmbedding.integral_map G
  rw [measure_map_polydiscMap hu z hr, integral_smul_measure,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hJ_pos.le)] at hmap
  calc ∫ x : Cn n, G x
      = (J • J⁻¹) • ∫ x : Cn n, G x := by rw [smul_eq_mul, mul_inv_cancel₀ hJ_pos.ne', one_smul]
    _ = J • (J⁻¹ • ∫ x : Cn n, G x) := smul_assoc J J⁻¹ _
    _ = J • ∫ ξ : Cn n, G (polydiscMap hu z r ξ) := by rw [hmap]

private lemma setIntegral_comp_polydiscMap {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j)
    {S : Set (Cn n)} (hS : MeasurableSet S) (H : Cn n → ℝ) :
    (∫ x in polydiscMap hu z r '' S, H x) =
      (∏ j : Fin n, (r j) ^ 2) * ∫ ξ in S, H (polydiscMap hu z r ξ) := by
  have himg_eq := polydiscMap_image_eq_preimage hu z hr S
  have himg_meas : MeasurableSet (polydiscMap hu z r '' S) := by
    rw [himg_eq]
    exact hS.preimage (contDiff_polydiscMapInv hu z r).continuous.measurable
  rw [← integral_indicator himg_meas, integral_comp_polydiscMap hu z hr, smul_eq_mul]
  congr 1
  have hind : (fun ξ => (polydiscMap hu z r '' S).indicator H (polydiscMap hu z r ξ)) =
      S.indicator (fun ξ => H (polydiscMap hu z r ξ)) := by
    ext ξ
    by_cases hξ : ξ ∈ S
    · have hmem : polydiscMap hu z r ξ ∈ polydiscMap hu z r '' S := ⟨ξ, hξ, rfl⟩
      rw [indicator_of_mem hmem, indicator_of_mem hξ]
    · have hmem : polydiscMap hu z r ξ ∉ polydiscMap hu z r '' S := by
        rintro ⟨ξ', hξ', heq⟩
        exact hξ (polydiscMap_injective hu z hr heq ▸ hξ')
      rw [indicator_of_notMem hmem, indicator_of_notMem hξ]
  rw [hind, integral_indicator hS]

/-! ### 3. Smooth radial bump `chiCn` on `unitPolydisc n` and Cauchy mean-value equality -/

private noncomputable def rawBump (ζ : ℂ) : ℝ :=
  Real.smoothTransition (2 - 4 * ‖ζ‖ ^ 2)

private lemma contDiff_rawBump : ContDiff ℝ (∞ : ℕ∞ω) rawBump := by
  have harg : ContDiff ℝ (∞ : ℕ∞ω) (fun ζ : ℂ => (2 : ℝ) - 4 * ‖ζ‖ ^ 2) := by
    have heq : (fun ζ : ℂ => (2 : ℝ) - 4 * ‖ζ‖ ^ 2) =
        fun ζ : ℂ => 2 - 4 * ((Complex.reCLM ζ) ^ 2 + (Complex.imCLM ζ) ^ 2) := by
      ext ζ
      simp only [Complex.reCLM_apply, Complex.imCLM_apply, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_apply]
      ring
    rw [heq]
    exact contDiff_const.sub (contDiff_const.mul
      ((Complex.reCLM.contDiff.pow 2).add (Complex.imCLM.contDiff.pow 2)))
  exact (@Real.smoothTransition.contDiff (⊤ : ℕ∞)).comp harg

private lemma rawBump_nonneg (ζ : ℂ) : 0 ≤ rawBump ζ :=
  Real.smoothTransition.nonneg _

private lemma rawBump_eq_one_of_le {ζ : ℂ} (hζ : ‖ζ‖ ≤ 1 / 2) : rawBump ζ = 1 := by
  apply Real.smoothTransition.one_of_one_le
  nlinarith [norm_nonneg ζ]

private lemma rawBump_eq_zero_of_le {ζ : ℂ} (hζ : 3 / 4 ≤ ‖ζ‖) : rawBump ζ = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  nlinarith [norm_nonneg ζ]

private lemma tsupport_rawBump_subset :
    tsupport rawBump ⊆ Metric.closedBall (0 : ℂ) (3 / 4) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro ζ hζ
  rw [Function.mem_support] at hζ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hgt
  exact hζ (rawBump_eq_zero_of_le hgt.le)

private lemma hasCompactSupport_rawBump : HasCompactSupport rawBump :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (3 / 4))
    ((subset_tsupport rawBump).trans tsupport_rawBump_subset)

private lemma integral_rawBump_pos : 0 < ∫ ζ : ℂ, rawBump ζ := by
  have hint : Integrable rawBump volume :=
    contDiff_rawBump.continuous.integrable_of_hasCompactSupport hasCompactSupport_rawBump
  have hsub : (∫ ζ in Metric.ball (0 : ℂ) (1 / 2), rawBump ζ) ≤ ∫ ζ : ℂ, rawBump ζ := by
    conv_rhs => rw [← Measure.restrict_univ (μ := (volume : Measure ℂ))]
    exact setIntegral_mono_set hint.integrableOn (Eventually.of_forall rawBump_nonneg)
      (Eventually.of_forall fun _ _ => mem_univ _)
  have h1 : (∫ ζ in Metric.ball (0 : ℂ) (1 / 2), rawBump ζ) =
      volume.real (Metric.ball (0 : ℂ) (1 / 2)) := by
    have heq : EqOn rawBump (fun _ => (1 : ℝ)) (Metric.ball (0 : ℂ) (1 / 2)) :=
      fun ζ hζ => rawBump_eq_one_of_le (mem_ball_zero_iff.mp hζ).le
    rw [setIntegral_congr_fun measurableSet_ball heq, setIntegral_const, smul_eq_mul, mul_one]
  have hvol_pos : 0 < volume (Metric.ball (0 : ℂ) (1 / 2)) :=
    isOpen_ball.measure_pos volume ⟨0, mem_ball_self (by norm_num)⟩
  have hvol_lt : volume (Metric.ball (0 : ℂ) (1 / 2)) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : ℂ) (1 / 2)).measure_lt_top
  have hreal_pos : 0 < volume.real (Metric.ball (0 : ℂ) (1 / 2)) :=
    ENNReal.toReal_pos hvol_pos.ne' hvol_lt.ne
  linarith

private noncomputable def chi0 (ζ : ℂ) : ℝ :=
  (∫ w : ℂ, rawBump w)⁻¹ * rawBump ζ

private lemma contDiff_chi0 : ContDiff ℝ (∞ : ℕ∞ω) chi0 :=
  contDiff_const.mul contDiff_rawBump

private lemma chi0_eq_zero_of_le {ζ : ℂ} (hζ : 3 / 4 ≤ ‖ζ‖) : chi0 ζ = 0 := by
  simp [chi0, rawBump_eq_zero_of_le hζ]

private lemma tsupport_chi0_subset :
    tsupport chi0 ⊆ Metric.closedBall (0 : ℂ) (3 / 4) := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro ζ hζ
  rw [Function.mem_support] at hζ
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! hgt
  exact hζ (chi0_eq_zero_of_le hgt.le)

private lemma hasCompactSupport_chi0 : HasCompactSupport chi0 :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : ℂ) (3 / 4))
    ((subset_tsupport chi0).trans tsupport_chi0_subset)

private lemma integral_chi0 : (∫ ζ : ℂ, chi0 ζ) = 1 := by
  unfold chi0
  rw [integral_const_mul, inv_mul_cancel₀ integral_rawBump_pos.ne']

private lemma chi0_circleMap (r θ : ℝ) : chi0 (circleMap 0 r θ) = chi0 (r : ℂ) := by
  have hsq : ‖circleMap 0 r θ‖ ^ 2 = ‖(r : ℂ)‖ ^ 2 := by
    rw [norm_circleMap_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [chi0, rawBump, hsq]

private lemma circle_mean_value_zero {h : ℂ → ℂ} (hh : DifferentiableOn ℂ h (Metric.ball 0 1))
    {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    (∫ θ in Ioo (-Real.pi) Real.pi, (h (circleMap 0 r θ) - h 0)) = 0 := by
  have hsub : Metric.closedBall (0 : ℂ) r ⊆ Metric.ball 0 1 := Metric.closedBall_subset_ball hr1
  have hcauchy := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable
    hr0 countable_empty (hh.continuousOn.mono hsub)
    (fun z hz => (hh z (Metric.ball_subset_ball hr1.le hz.1)).differentiableAt
      (isOpen_ball.mem_nhds (Metric.ball_subset_ball hr1.le hz.1)))
  rw [circleIntegral] at hcauchy
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      deriv (circleMap 0 r) θ • ((circleMap 0 r θ - 0)⁻¹ • h (circleMap 0 r θ))) =
      Complex.I * ∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap 0 r θ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    have hc_ne : circleMap 0 r θ ≠ 0 := circleMap_ne_center hr0.ne'
    rw [deriv_circleMap, sub_zero, smul_eq_mul, smul_eq_mul]
    calc (circleMap 0 r θ * Complex.I) * ((circleMap 0 r θ)⁻¹ * h (circleMap 0 r θ))
        = Complex.I * (circleMap 0 r θ * (circleMap 0 r θ)⁻¹) * h (circleMap 0 r θ) := by ring
      _ = Complex.I * h (circleMap 0 r θ) := by rw [mul_inv_cancel₀ hc_ne, mul_one]
  rw [hcongr, smul_eq_mul] at hcauchy
  have hI_eq : Complex.I * (∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap 0 r θ)) =
      Complex.I * ((2 * Real.pi : ℂ) * h 0) := by
    calc Complex.I * (∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap 0 r θ))
        = (2 * Real.pi * Complex.I) * h 0 := hcauchy
      _ = Complex.I * ((2 * Real.pi : ℂ) * h 0) := by ring
  have hint_2pi : (∫ θ in (0 : ℝ)..(2 * Real.pi), h (circleMap 0 r θ)) =
      (2 * Real.pi : ℂ) * h 0 :=
    mul_left_cancel₀ Complex.I_ne_zero hI_eq
  have hcont_θ : Continuous (fun θ : ℝ => h (circleMap 0 r θ) - h 0) := by
    refine (hh.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => ?_).sub
      continuous_const
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]
    exact hr1
  have hper : Function.Periodic (fun θ : ℝ => h (circleMap 0 r θ) - h 0) (2 * Real.pi) :=
    fun θ => by simp [periodic_circleMap 0 r θ]
  rw [← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  have hshift' : (∫ θ in (-Real.pi)..Real.pi, (h (circleMap 0 r θ) - h 0)) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi), (h (circleMap 0 r θ) - h 0) := by
    simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using hshift
  rw [hshift']
  have hcont_h : Continuous (fun θ : ℝ => h (circleMap 0 r θ)) := by
    refine hh.continuousOn.comp_continuous (continuous_circleMap 0 r) fun θ => ?_
    rw [mem_ball_zero_iff, norm_circleMap_zero, abs_of_pos hr0]
    exact hr1
  rw [intervalIntegral.integral_sub (hcont_h.intervalIntegrable _ _) intervalIntegrable_const,
    hint_2pi, intervalIntegral.integral_const, sub_zero, Complex.real_smul]
  push_cast
  exact sub_self _

private lemma integral_mul_chi0_eq_apply_zero {h : ℂ → ℂ}
    (hh : DifferentiableOn ℂ h (Metric.ball 0 1)) :
    (∫ ζ : ℂ, h ζ * (chi0 ζ : ℂ)) = h 0 := by
  let H : ℂ → ℂ := fun ζ => (h ζ - h 0) * (chi0 ζ : ℂ)
  have hH_cont : Continuous H := by
    rw [continuous_iff_continuousAt]
    intro ζ
    by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) 1
    · exact ((hh.continuousOn.continuousAt (isOpen_ball.mem_nhds hζ)).sub continuousAt_const).mul
        (Complex.continuous_ofReal.comp contDiff_chi0.continuous).continuousAt
    · have hnot : ζ ∉ tsupport chi0 := fun hm =>
        hζ ((Metric.closedBall_subset_ball (by norm_num : (3 / 4 : ℝ) < 1)) (tsupport_chi0_subset hm))
      have h0 : chi0 =ᶠ[𝓝 ζ] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hH0 : H =ᶠ[𝓝 ζ] 0 := h0.mono fun w hw => by simp [H, hw]
      exact continuousAt_const.congr hH0.symm
  have hH_cs : HasCompactSupport H :=
    (hasCompactSupport_chi0.comp_left Complex.ofReal_zero).mul_left
  have hH_int : Integrable H volume := hH_cont.integrable_of_hasCompactSupport hH_cs
  have hpolar : (∫ p : ℂ, H p) =
      ∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        p.1 • H (Complex.polarCoord.symm p) :=
    (Complex.integral_comp_polarCoord_symm H).symm
  have hH_polar_int : IntegrableOn (fun p : ℝ × ℝ => p.1 • H (Complex.polarCoord.symm p))
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) volume := by
    let P_box : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (-Real.pi) Real.pi
    have hsymm_cont : Continuous Complex.polarCoord.symm := by
      rw [show (Complex.polarCoord.symm : ℝ × ℝ → ℂ) =
        fun p => (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I) from
          funext Complex.polarCoord_symm_apply]
      exact (Complex.continuous_ofReal.comp continuous_fst).mul
        ((Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_snd)).add
          ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_snd)).mul
            continuous_const))
    have hcont_p : Continuous (fun p : ℝ × ℝ => p.1 • H (Complex.polarCoord.symm p)) :=
      continuous_fst.smul (hH_cont.comp hsymm_cont)
    have hint_box : IntegrableOn (fun p : ℝ × ℝ => p.1 • H (Complex.polarCoord.symm p))
        P_box volume :=
      hcont_p.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [← integrable_indicator_iff (isClosed_Icc.measurableSet.prod isClosed_Icc.measurableSet)]
      at hint_box
    rw [← integrable_indicator_iff (isOpen_Ioi.measurableSet.prod measurableSet_Ioo)]
    refine hint_box.norm.mono'
      ((hcont_p.measurable.indicator (isOpen_Ioi.measurableSet.prod measurableSet_Ioo)).aestronglyMeasurable) ?_
    filter_upwards with p
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem hp]
      by_cases hr : p.1 ≤ 1
      · have hpB : p ∈ P_box := ⟨⟨hp.1.out.le, hr⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
        rw [indicator_of_mem hpB]
      · push Not at hr
        have hnorm : 3 / 4 ≤ ‖Complex.polarCoord.symm p‖ := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1.out]
          linarith
        have hH0 : H (Complex.polarCoord.symm p) = 0 := by
          dsimp only [H]
          rw [chi0_eq_zero_of_le hnorm, Complex.ofReal_zero, mul_zero]
        rw [hH0, smul_zero, norm_zero]
        exact norm_nonneg _
    · simp [indicator_of_notMem hp]
  unfold IntegrableOn at hH_polar_int
  rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
    ← Measure.prod_restrict] at hpolar hH_polar_int
  rw [integral_prod _ hH_polar_int] at hpolar
  have hslice_zero : ∀ r : ℝ, r ∈ Ioi (0 : ℝ) →
      (∫ θ in Ioo (-Real.pi) Real.pi, r • H (Complex.polarCoord.symm (r, θ))) = 0 := by
    intro r hr
    have hr0 : 0 < r := hr
    by_cases hr1 : r < 1
    · have heq : ∀ θ : ℝ, r • H (Complex.polarCoord.symm (r, θ)) =
          ((r : ℂ) * (chi0 (r : ℂ) : ℂ)) * (h (circleMap 0 r θ) - h 0) := by
        intro θ
        have hcirc : Complex.polarCoord.symm (r, θ) = circleMap 0 r θ := by
          simp [circleMap, Complex.exp_mul_I]
        rw [hcirc]
        dsimp only [H]
        rw [chi0_circleMap, Complex.real_smul]
        ring
      simp_rw [heq]
      rw [integral_const_mul, circle_mean_value_zero hh hr0 hr1, mul_zero]
    · push Not at hr1
      have heq0 : ∀ θ : ℝ, r • H (Complex.polarCoord.symm (r, θ)) = 0 := by
        intro θ
        have hnorm : 3 / 4 ≤ ‖Complex.polarCoord.symm (r, θ)‖ := by
          rw [Complex.norm_polarCoord_symm, abs_of_pos hr0]
          linarith
        dsimp only [H]
        rw [chi0_eq_zero_of_le hnorm, Complex.ofReal_zero, mul_zero, smul_zero]
      simp_rw [heq0]
      exact integral_zero _ _
  have hH_int_zero : ∫ ζ : ℂ, H ζ = 0 := by
    rw [hpolar, setIntegral_congr_fun isOpen_Ioi.measurableSet (fun x hx => hslice_zero x hx)]
    exact integral_zero _ _
  have hchi0_int : Integrable (fun ζ : ℂ => (chi0 ζ : ℂ)) volume :=
    (Complex.continuous_ofReal.comp contDiff_chi0.continuous).integrable_of_hasCompactSupport
      (hasCompactSupport_chi0.comp_left Complex.ofReal_zero)
  have hh_chi0_int : Integrable (fun ζ : ℂ => h ζ * (chi0 ζ : ℂ)) volume := by
    have heq : (fun ζ : ℂ => h ζ * (chi0 ζ : ℂ)) = fun ζ => H ζ + h 0 * (chi0 ζ : ℂ) := by
      ext ζ; dsimp [H]; ring
    rw [heq]
    exact hH_int.add (hchi0_int.const_mul (h 0))
  have hsplit : ∫ ζ : ℂ, H ζ =
      (∫ ζ : ℂ, h ζ * (chi0 ζ : ℂ)) - h 0 * ∫ ζ : ℂ, (chi0 ζ : ℂ) := by
    have heq : H = fun ζ => h ζ * (chi0 ζ : ℂ) - h 0 * (chi0 ζ : ℂ) := by
      ext ζ; dsimp [H]; ring
    rw [heq, integral_sub hh_chi0_int (hchi0_int.const_mul (h 0)), integral_const_mul]
  have hchi0_real : Integrable chi0 volume :=
    contDiff_chi0.continuous.integrable_of_hasCompactSupport hasCompactSupport_chi0
  have hchi0_one : (∫ ζ : ℂ, (chi0 ζ : ℂ)) = 1 := by
    change (∫ ζ : ℂ, Complex.ofRealCLM (chi0 ζ)) = 1
    rw [Complex.ofRealCLM.integral_comp_comm hchi0_real, integral_chi0]
    rfl
  rw [hH_int_zero, hchi0_one, mul_one] at hsplit
  exact sub_eq_zero.mp hsplit.symm

private noncomputable def chiCn {n : ℕ} (ξ : Cn n) : ℂ :=
  ∏ j : Fin n, (chi0 (ξ.ofLp j) : ℂ)

private lemma contDiff_chiCn (n : ℕ) : ContDiff ℝ (∞ : ℕ∞ω) (chiCn (n := n)) := by
  unfold chiCn
  have hprod : ∀ s : Finset (Fin n),
      ContDiff ℝ (∞ : ℕ∞ω) (fun ξ : Cn n => ∏ j ∈ s, (chi0 (ξ.ofLp j) : ℂ)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using (contDiff_const : ContDiff ℝ (∞ : ℕ∞ω) (fun _ : Cn n => (1 : ℂ)))
    | insert j s hj ih =>
      have h1 : ContDiff ℝ (∞ : ℕ∞ω) (fun ξ : Cn n => (chi0 (ξ.ofLp j) : ℂ)) :=
        Complex.ofRealCLM.contDiff.comp (contDiff_chi0.comp (contDiff_coord_ofLp j))
      simpa [Finset.prod_insert hj] using h1.mul ih
  exact hprod Finset.univ

private def closedPolydisc34 (n : ℕ) : Set (Cn n) :=
  {ξ : Cn n | ∀ j : Fin n, ‖ξ.ofLp j‖ ≤ 3 / 4}

private lemma isCompact_closedPolydisc34 (n : ℕ) : IsCompact (closedPolydisc34 n) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  have hclosed : IsClosed (closedPolydisc34 n) := by
    have heq : closedPolydisc34 n =
        ⋂ j : Fin n, (fun ξ : Cn n => ‖ξ.ofLp j‖) ⁻¹' Iic (3 / 4 : ℝ) := by
      ext ξ; simp [closedPolydisc34]
    rw [heq]
    exact isClosed_iInter fun j =>
      isClosed_Iic.preimage (continuous_norm.comp (PiLp.continuous_apply 2 _ j))
  have hsub : closedPolydisc34 n ⊆ unitPolydisc n :=
    fun ξ hξ j => (hξ j).trans_lt (by norm_num)
  exact (isCompact_closedBall (0 : Cn n) (Real.sqrt (n : ℝ))).of_isClosed_subset hclosed
    (hsub.trans (unitPolydisc_subset_closedBall n))

private lemma chiCn_eq_zero_of_notMem_closedPolydisc34 {n : ℕ} {ξ : Cn n}
    (hξ : ξ ∉ closedPolydisc34 n) : chiCn ξ = 0 := by
  change ¬ ∀ j : Fin n, ‖ξ.ofLp j‖ ≤ 3 / 4 at hξ
  push Not at hξ
  rcases hξ with ⟨j, hj⟩
  unfold chiCn
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [chi0_eq_zero_of_le hj.le])

private lemma tsupport_chiCn_subset_closedPolydisc34 (n : ℕ) :
    tsupport (chiCn (n := n)) ⊆ closedPolydisc34 n := by
  refine closure_minimal ?_ (isCompact_closedPolydisc34 n).isClosed
  intro ξ hξ
  rw [Function.mem_support] at hξ
  by_contra hnot
  exact hξ (chiCn_eq_zero_of_notMem_closedPolydisc34 hnot)

private lemma tsupport_chiCn_subset_unitPolydisc (n : ℕ) :
    tsupport (chiCn (n := n)) ⊆ unitPolydisc n :=
  (tsupport_chiCn_subset_closedPolydisc34 n).trans fun _ hξ j => (hξ j).trans_lt (by norm_num)

private lemma hasCompactSupport_chiCn (n : ℕ) : HasCompactSupport (chiCn (n := n)) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedPolydisc34 n)
    ((subset_tsupport _).trans (tsupport_chiCn_subset_closedPolydisc34 n))

private lemma integrable_mul_of_continuousOn_tsupport {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f φ : Cn n → ℂ} (hf : ContinuousOn f U) (hφ_cont : Continuous φ)
    (hφ_cs : HasCompactSupport φ) (hφ_sub : tsupport φ ⊆ U) :
    Integrable (fun x => f x * φ x) volume := by
  have hcont : Continuous (fun x => f x * φ x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact (hf.continuousAt (hU.mem_nhds hx)).mul hφ_cont.continuousAt
    · have hnot : x ∉ tsupport φ := fun hm => hx (hφ_sub hm)
      have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hnot
      have hprod0 : (fun y => f y * φ y) =ᶠ[𝓝 x] (fun _ => (0 : ℂ)) :=
        h0.mono fun y (hy : φ y = 0) => by dsimp; rw [hy, mul_zero]
      exact continuousAt_const.congr hprod0.symm
  exact hcont.integrable_of_hasCompactSupport hφ_cs.mul_left

private lemma integral_mul_chiCn_eq_apply_zero {n : ℕ} {g : Cn n → ℂ}
    (hg : DifferentiableOn ℂ g (unitPolydisc n)) :
    (∫ ξ : Cn n, g ξ * chiCn ξ) = g 0 := by
  induction n with
  | zero =>
      have hchi0 : chiCn (0 : Cn 0) = 1 := by simp [chiCn]
      rw [volume_cn0_eq_dirac, integral_dirac, hchi0, mul_one]
  | succ m ih =>
      let e := snocCnMeasEquiv m
      have he_mp := measurePreserving_snocCnMeasEquiv m
      let F : Cn (m + 1) → ℂ := fun ξ => g ξ * chiCn ξ
      have hF_int : Integrable F volume :=
        integrable_mul_of_continuousOn_tsupport (isOpen_unitPolydisc (m + 1)) hg.continuousOn
          (contDiff_chiCn (m + 1)).continuous (hasCompactSupport_chiCn (m + 1))
          (tsupport_chiCn_subset_unitPolydisc (m + 1))
      have hFe_int : Integrable (fun p : Cn m × ℂ => F (e p)) (volume.prod volume) :=
        (he_mp.integrable_comp_emb e.measurableEmbedding).mpr hF_int
      have hchi_snoc : ∀ (y : Cn m) (ζ : ℂ),
          chiCn (e (y, ζ)) = chiCn y * (chi0 ζ : ℂ) := by
        intro y ζ
        unfold chiCn
        have hofLp : ∀ j : Fin (m + 1), (e (y, ζ)).ofLp j =
            Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) y.ofLp ζ j := fun _ => rfl
        simp_rw [hofLp]
        rw [Fin.prod_univ_castSucc, Fin.snoc_last]
        simp [Fin.snoc_castSucc]
      have hpull : (∫ ξ : Cn (m + 1), F ξ) =
          ∫ y : Cn m, ∫ ζ : ℂ, g (e (y, ζ)) * (chiCn y * (chi0 ζ : ℂ)) := by
        rw [← he_mp.integral_comp e.measurableEmbedding F, integral_prod _ hFe_int]
        refine integral_congr_ae (Eventually.of_forall fun y => ?_)
        refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
        dsimp only [F]
        rw [hchi_snoc]
      change (∫ ξ : Cn (m + 1), F ξ) = g 0
      rw [hpull]
      have hinner : ∀ y : Cn m,
          (∫ ζ : ℂ, g (e (y, ζ)) * (chiCn y * (chi0 ζ : ℂ))) =
            g (embedInitCn m y) * chiCn y := by
        intro y
        by_cases hy : y ∈ unitPolydisc m
        · have hg_slice : DifferentiableOn ℂ (fun ζ : ℂ => g (e (y, ζ))) (Metric.ball 0 1) := by
            have haff : Differentiable ℂ (fun ζ : ℂ => e (y, ζ)) := by
              dsimp only [e]
              simp_rw [snocCnMeasEquiv_apply]
              exact (differentiable_const _).add
                (differentiable_id.smul_const (EuclideanSpace.single (Fin.last m) (1 : ℂ)))
            exact hg.comp haff.differentiableOn fun ζ hζ =>
              snocCnMeasEquiv_mem_unitPolydisc.mpr ⟨hy, hζ⟩
          have hrew : (fun ζ : ℂ => g (e (y, ζ)) * (chiCn y * (chi0 ζ : ℂ))) =
              fun ζ : ℂ => chiCn y * (g (e (y, ζ)) * (chi0 ζ : ℂ)) := by
            ext ζ; ring
          have he0 : e (y, 0) = embedInitCn m y := by simp [e, snocCnMeasEquiv_apply]
          rw [hrew, integral_const_mul, integral_mul_chi0_eq_apply_zero hg_slice, he0, mul_comm]
        · have hy_not : y ∉ closedPolydisc34 m :=
            fun hm => hy (fun j => (hm j).trans_lt (by norm_num))
          have h0 : chiCn y = 0 := chiCn_eq_zero_of_notMem_closedPolydisc34 hy_not
          simp [h0]
      simp_rw [hinner]
      have hg_init : DifferentiableOn ℂ (fun y : Cn m => g (embedInitCn m y)) (unitPolydisc m) := by
        refine hg.comp (embedInitCn m).toContinuousLinearMap.differentiable.differentiableOn
          fun y hy => ?_
        have he0 : e (y, 0) = embedInitCn m y := by simp [e, snocCnMeasEquiv_apply]
        rw [← he0]
        exact snocCnMeasEquiv_mem_unitPolydisc.mpr ⟨hy, mem_ball_self zero_lt_one⟩
      simpa [map_zero] using ih hg_init

/-! ### 4. Minimal-basis polydisc inclusion, collar bound, and directional radius comparison -/

private lemma exists_frontier_dirRadius_unit {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D)
    {u_vec : Cn n} (hu_norm : ‖u_vec‖ = 1) :
    ∃ ζ : ℂ, ‖ζ‖ = dirRadius D z u_vec ∧ z + ζ • u_vec ∈ frontier D := by
  set τ : ℝ := dirRadius D z u_vec
  have hu_ne : u_vec ≠ 0 := norm_ne_zero_iff.mp (hu_norm.symm ▸ one_ne_zero)
  have hbd_pos : 0 < bdist D z := bdist_pos_of_isBounded hn hD hb hz
  have hτ_pos : 0 < τ := hbd_pos.trans_le (bdist_le_dirRadius_of_bounded hD hb hz hu_ne)
  have h_open_disc : ∀ ζ : ℂ, ‖ζ‖ < τ → z + ζ • u_vec ∈ D := by
    intro ζ hζ
    have h := mem_of_lt_dirRadius (D := D) (z := z) (v := u_vec) hζ
    rwa [hu_norm, Complex.ofReal_one, div_one] at h
  have hex_notMem : ∃ ζ : ℂ, ‖ζ‖ = τ ∧ z + ζ • u_vec ∉ D := by
    by_contra! hall
    have h_cb : ∀ ζ ∈ closedBall (0 : ℂ) τ, z + ζ • u_vec ∈ D := by
      intro ζ hζ
      rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp hζ) with hlt | heq
      · exact h_open_disc ζ hlt
      · exact hall ζ heq
    have hcont : Continuous (fun ζ : ℂ => bdist D (z + ζ • u_vec)) :=
      (continuous_bdist D).comp (continuous_const.add (continuous_id.smul continuous_const))
    obtain ⟨ζ₀, hζ₀_cb, hζ₀_min⟩ :=
      (isCompact_closedBall (0 : ℂ) τ).exists_isMinOn
        ⟨0, mem_closedBall_self hτ_pos.le⟩ hcont.continuousOn
    set δ : ℝ := bdist D (z + ζ₀ • u_vec)
    have hδ_pos : 0 < δ := bdist_pos_of_isBounded hn hD hb (h_cb ζ₀ hζ₀_cb)
    have hle : τ + δ ≤ τ := by
      refine le_dirRadius_of_isBounded hb hu_ne (by positivity) fun ζ hζ => ?_
      rw [hu_norm, Complex.ofReal_one, div_one]
      rcases le_or_gt ‖ζ‖ τ with hle_τ | hgt_τ
      · exact h_cb ζ (mem_closedBall_zero_iff.mpr hle_τ)
      · have hζ_pos : 0 < ‖ζ‖ := hτ_pos.trans hgt_τ
        let ζ' : ℂ := ((τ / ‖ζ‖ : ℝ) : ℂ) * ζ
        have hζ'_norm : ‖ζ'‖ = τ := by
          dsimp [ζ']
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
            div_mul_cancel₀ _ hζ_pos.ne']
        have hζ'_cb : ζ' ∈ closedBall (0 : ℂ) τ := mem_closedBall_zero_iff.mpr hζ'_norm.le
        apply ball_bdist_subset (h_cb ζ' hζ'_cb)
        rw [mem_ball, dist_eq_norm]
        have hdiff : (z + ζ • u_vec) - (z + ζ' • u_vec) =
            (((1 - τ / ‖ζ‖ : ℝ) : ℂ) * ζ) • u_vec := by
          dsimp [ζ']
          rw [add_sub_add_left_eq_sub, ← sub_smul]
          congr 1; push_cast; ring
        have h1_nn : 0 ≤ 1 - τ / ‖ζ‖ := sub_nonneg.mpr ((div_le_one hζ_pos).mpr hgt_τ.le)
        rw [hdiff, norm_smul, hu_norm, mul_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1_nn]
        have hcalc : (1 - τ / ‖ζ‖) * ‖ζ‖ = ‖ζ‖ - τ := by field_simp [hζ_pos.ne']
        rw [hcalc]
        have hδ_le : δ ≤ bdist D (z + ζ' • u_vec) := hζ₀_min hζ'_cb
        linarith
    linarith
  obtain ⟨ζ, hζ_norm, hζ_notMem⟩ := hex_notMem
  refine ⟨ζ, hζ_norm, ?_, fun hint => hζ_notMem (interior_subset hint)⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  by_cases hsmall : 1 - ε / (2 * τ) ≤ 0
  · refine ⟨z, hz, ?_⟩
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hζ_norm, hu_norm, mul_one]
    have h2 : 2 * τ ≤ ε := by
      have h1 : 1 ≤ ε / (2 * τ) := sub_nonpos.mp hsmall
      have hpos : 0 < 2 * τ := by positivity
      rwa [le_div_iff₀ hpos, one_mul] at h1
    linarith
  · push Not at hsmall
    let t : ℝ := 1 - ε / (2 * τ)
    have ht_pos : 0 < t := hsmall
    have ht_lt_one : t < 1 := by dsimp [t]; linarith [div_pos hε (by positivity : 0 < 2 * τ)]
    have htζ_lt : ‖(t : ℂ) * ζ‖ < τ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hζ_norm]
      nlinarith
    refine ⟨z + ((t : ℂ) * ζ) • u_vec, h_open_disc _ htζ_lt, ?_⟩
    rw [dist_eq_norm]
    have hsub : (z + ζ • u_vec) - (z + ((t : ℂ) * ζ) • u_vec) =
        (((1 - t : ℝ) : ℂ) * ζ) • u_vec := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1; push_cast; ring
    rw [hsub, norm_smul, hu_norm, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (sub_nonneg.mpr ht_lt_one.le), hζ_norm]
    have heq : (1 - t) * τ = ε / 2 := by dsimp [t]; field_simp [hτ_pos.ne']; ring
    linarith

private lemma polydiscMap_mem_and_bdist_le {n : ℕ} (hn1 : 1 ≤ n) {D : Set (Cn n)}
    (hb : Bornology.IsBounded D) (hdom : IsDomain D) (hsupp : HasComplexSupports D)
    {z : Cn n} (hz : z ∈ D) {u : Fin n → Cn n} (hu : IsMinimalBasisAt D z u) :
    let c : ℝ := 1 / (2 * (n : ℝ))
    let r : Fin n → ℝ := fun j => c * minimalBasisRadii D z u j
    ∀ ξ ∈ unitPolydisc n,
      polydiscMap hu.1 z r ξ ∈ D ∧
        bdist D (polydiscMap hu.1 z r ξ) ≤ (1 + c) * bdist D z := by
  intro c r
  have hD : IsOpen D := hdom.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hτ_pos : ∀ j : Fin n, 0 < minimalBasisRadii D z u j :=
    minimalBasisRadii_pos hn1 hD hb hz hu
  have h212 := lem_2_1_2 D hb hdom hsupp
  have hsub_g := h212.1 z hz
  have hhom_g := h212.2.1 z hz
  have hmem_D : ∀ ξ ∈ unitPolydisc n, polydiscMap hu.1 z r ξ ∈ D := by
    intro ξ hξ
    rw [polydiscMap_apply]
    refine diamond_inclusion_minimalBasis_of_support_norm hD hz hsub_g hhom_g hu ?_
    have hterm : ∀ j : Fin n,
        ‖(((r j : ℝ) : ℂ) * ξ.ofLp j)‖ / minimalBasisRadii D z u j ≤ c := by
      intro j
      dsimp only [r]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hc_pos.le (hτ_pos j).le)]
      have hdiv : (c * minimalBasisRadii D z u j * ‖ξ.ofLp j‖) / minimalBasisRadii D z u j =
          c * ‖ξ.ofLp j‖ := by field_simp [(hτ_pos j).ne']
      rw [hdiv]
      exact mul_le_of_le_one_right hc_pos.le (hξ j).le
    calc ∑ j : Fin n, ‖(((r j : ℝ) : ℂ) * ξ.ofLp j)‖ / minimalBasisRadii D z u j
        ≤ ∑ _j : Fin n, c := Finset.sum_le_sum fun j _ => hterm j
      _ = (n : ℝ) * c := by simp
      _ = 1 / 2 := by dsimp [c]; field_simp [hn_pos.ne']
      _ < 1 := by norm_num
  -- Collar bound via normalized complex support at the first minimal-basis boundary contact
  let k₀ : Fin n := ⟨0, hn1⟩
  have hτ₀ : minimalBasisRadii D z u k₀ = bdist D z :=
    minimalBasis_first_radius_eq_bdist hn1 hD hb hz hu
  obtain ⟨ζ₀, hζ₀_norm, hp_fr⟩ := exists_frontier_dirRadius_unit hn1 hD hb hz (hu.1.1 k₀)
  have hζ₀_norm' : ‖ζ₀‖ = minimalBasisRadii D z u k₀ := hζ₀_norm
  have hζ₀_ne : ζ₀ ≠ 0 := norm_ne_zero_iff.mp (hζ₀_norm' ▸ (hτ_pos k₀).ne')
  obtain ⟨ℓ, hℓ_supp⟩ := hsupp.exists_at hp_fr
  have hz_ne_p : ℓ z ≠ ℓ (z + ζ₀ • u k₀) := hℓ_supp.apply_ne_of_mem hz
  have hprod_ne : ζ₀ * ℓ (u k₀) ≠ 0 := by
    intro h0
    apply hz_ne_p
    rw [map_add, map_smul, smul_eq_mul, h0, add_zero]
  have hℓuk_ne : ℓ (u k₀) ≠ 0 := right_ne_zero_of_mul hprod_ne
  let L : Cn n →L[ℂ] ℂ := (ζ₀ * ℓ (u k₀))⁻¹ • ℓ
  have hL_avoid : ∀ (w : Cn n) (ξ : ℂ), z + ξ • w ∈ D → ξ * L w ≠ 1 := by
    intro w ξ hmem h1
    apply hℓ_supp.apply_ne_of_mem hmem
    have hLw : L w = (ζ₀ * ℓ (u k₀))⁻¹ * ℓ w := rfl
    rw [hLw] at h1
    have hmul : ξ * ℓ w = ζ₀ * ℓ (u k₀) := by
      calc ξ * ℓ w = (ζ₀ * ℓ (u k₀)) * (ξ * ((ζ₀ * ℓ (u k₀))⁻¹ * ℓ w)) := by
            field_simp [hprod_ne]
        _ = ζ₀ * ℓ (u k₀) := by rw [h1, mul_one]
    rw [map_add, map_smul, smul_eq_mul, hmul, map_add, map_smul, smul_eq_mul]
  have hL_le_gauge : ∀ w : Cn n, ‖L w‖ ≤ dirSupportGauge D z w := by
    intro w
    rcases eq_or_ne w 0 with rfl | hw_ne
    · simp [dirSupportGauge]
    · unfold dirSupportGauge
      by_contra! hgt
      have hr_pos : 0 < dirRadius D z w :=
        (bdist_pos_of_isBounded hn1 hD hb hz).trans_le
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
  have hLuk₀ : L (u k₀) = ζ₀⁻¹ := by
    change (ζ₀ * ℓ (u k₀))⁻¹ * ℓ (u k₀) = ζ₀⁻¹
    field_simp [hζ₀_ne, hℓuk_ne]
  have hLuk₀_norm : ‖L (u k₀)‖ = (minimalBasisRadii D z u k₀)⁻¹ := by
    rw [hLuk₀, norm_inv, hζ₀_norm']
  -- Lower-triangularity at `k₀ = ⟨0, hn1⟩` gives `L (u j) = 0` for all `j ≠ k₀`.
  let w₀ : Cn n := ∑ j : Fin n, (starRingEnd ℂ (L (u j))) • u j
  have hw₀_sq : ‖w₀‖ ^ 2 = ∑ j : Fin n, ‖L (u j)‖ ^ 2 := by
    have hinner : ⟪w₀, w₀⟫_ℂ = ∑ j : Fin n, ((‖L (u j)‖ ^ 2 : ℝ) : ℂ) := by
      dsimp [w₀]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [inner_smul_left, inner_smul_right, starRingEnd_self_apply,
          inner_self_eq_norm_sq_to_K, hu.1.1 j]
        simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      · intro i _ hij
        rw [inner_smul_left, inner_smul_right, hu.1.2 hij.symm, mul_zero, mul_zero]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    rw [inner_self_eq_norm_sq_to_K] at hinner
    have hre := congrArg Complex.re hinner
    simpa [sq] using hre
  have hw₀_sq_pos : 0 < ‖w₀‖ ^ 2 := by
    rw [hw₀_sq]
    refine lt_of_lt_of_le ?_
      (Finset.single_le_sum (fun j _ => sq_nonneg ‖L (u j)‖) (Finset.mem_univ k₀))
    rw [hLuk₀_norm]
    exact sq_pos_of_pos (inv_pos.mpr (hτ_pos k₀))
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
  have hτ₀_le_w₁ : minimalBasisRadii D z u k₀ ≤ dirRadius D z w₁ :=
    hu.2.2 k₀ w₁ hw₁_norm (fun i hik => False.elim (Nat.not_lt_zero i.1 hik))
  have hw₀_le_inv : ‖w₀‖ ≤ (minimalBasisRadii D z u k₀)⁻¹ := by
    have hLw₁_norm : ‖L w₁‖ = ‖w₀‖ := by
      dsimp only [w₁]
      rw [ContinuousLinearMap.map_smul, hLw₀, smul_eq_mul, norm_mul, Complex.norm_real,
        Complex.norm_real, norm_inv, Real.norm_of_nonneg hw₀_pos.le,
        Real.norm_of_nonneg (sq_nonneg ‖w₀‖), sq, inv_mul_cancel_left₀ hw₀_pos.ne']
    rw [← hLw₁_norm]
    refine (hL_le_gauge w₁).trans ?_
    unfold dirSupportGauge
    rw [hw₁_norm, one_div]
    exact inv_anti₀ (hτ_pos k₀) hτ₀_le_w₁
  have hL_ne_zero : ∀ j : Fin n, j ≠ k₀ → L (u j) = 0 := by
    have hsum_le : (∑ j : Fin n, ‖L (u j)‖ ^ 2) ≤ ‖L (u k₀)‖ ^ 2 := by
      rw [← hw₀_sq, hLuk₀_norm]
      exact pow_le_pow_left₀ hw₀_pos.le hw₀_le_inv 2
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k₀)] at hsum_le
    have herase_le : (∑ j ∈ Finset.univ.erase k₀, ‖L (u j)‖ ^ 2) ≤ 0 := by linarith
    have herase_eq : (∑ j ∈ Finset.univ.erase k₀, ‖L (u j)‖ ^ 2) = 0 :=
      le_antisymm herase_le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp herase_eq
    intro j hj
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hall0 j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)))
  intro ξ hξ
  have hwD : polydiscMap hu.1 z r ξ ∈ D := hmem_D ξ hξ
  refine ⟨hwD, ?_⟩
  let w : Cn n := polydiscMap hu.1 z r ξ
  let p₀ : Cn n := z + ζ₀ • u k₀
  have hL_diff : L w - L p₀ = (((r k₀ : ℝ) : ℂ) * ξ.ofLp k₀) * ζ₀⁻¹ - 1 := by
    have hLw : L w = L z + (((r k₀ : ℝ) : ℂ) * ξ.ofLp k₀) * ζ₀⁻¹ := by
      dsimp only [w]
      rw [polydiscMap_apply, map_add, map_sum]
      congr 1
      rw [Finset.sum_eq_single k₀]
      · rw [ContinuousLinearMap.map_smul, smul_eq_mul, hLuk₀]
      · intro j _ hj
        rw [ContinuousLinearMap.map_smul, smul_eq_mul, hL_ne_zero j hj, mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    have hLp₀ : L p₀ = L z + 1 := by
      dsimp only [p₀]
      rw [map_add, ContinuousLinearMap.map_smul, smul_eq_mul, hLuk₀, mul_inv_cancel₀ hζ₀_ne]
    rw [hLw, hLp₀]
    ring
  let q : Cn n := w - (L w - L p₀) • (ζ₀ • u k₀)
  have hq_not_D : q ∉ D := by
    intro hqD
    apply hℓ_supp.apply_ne_of_mem hqD
    have hLq : L q = L p₀ := by
      dsimp only [q]
      rw [map_sub, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
        smul_eq_mul, smul_eq_mul, hLuk₀, mul_inv_cancel₀ hζ₀_ne, mul_one, sub_sub_cancel]
    have hinv_ne : (ζ₀ * ℓ (u k₀))⁻¹ ≠ 0 := inv_ne_zero hprod_ne
    exact mul_left_cancel₀ hinv_ne hLq
  have hbd_le_norm : bdist D w ≤ ‖w - q‖ := by
    by_contra! hlt
    have hq_ball : q ∈ Metric.ball w (bdist D w) := by
      rw [Metric.mem_ball, dist_comm, dist_eq_norm]
      exact hlt
    exact hq_not_D (ball_bdist_subset hwD hq_ball)
  have hwq_norm : ‖w - q‖ = ‖L w - L p₀‖ * bdist D z := by
    have hsub : w - q = (L w - L p₀) • (ζ₀ • u k₀) := sub_sub_cancel _ _
    rw [hsub, norm_smul, norm_smul, hu.1.1 k₀, mul_one, hζ₀_norm', hτ₀]
  have hL_norm_le : ‖L w - L p₀‖ ≤ 1 + c := by
    rw [hL_diff]
    calc ‖(((r k₀ : ℝ) : ℂ) * ξ.ofLp k₀) * ζ₀⁻¹ - 1‖
        ≤ ‖(((r k₀ : ℝ) : ℂ) * ξ.ofLp k₀) * ζ₀⁻¹‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = c * minimalBasisRadii D z u k₀ * ‖ξ.ofLp k₀‖ * (minimalBasisRadii D z u k₀)⁻¹ + 1 := by
          dsimp only [r]
          rw [norm_mul, norm_mul, norm_inv, hζ₀_norm', Complex.norm_real,
            Real.norm_of_nonneg (mul_nonneg hc_pos.le (hτ_pos k₀).le), norm_one]
      _ = c * ‖ξ.ofLp k₀‖ + 1 := by
          have : c * minimalBasisRadii D z u k₀ * ‖ξ.ofLp k₀‖ * (minimalBasisRadii D z u k₀)⁻¹ =
              c * ‖ξ.ofLp k₀‖ := by field_simp [(hτ_pos k₀).ne']
          rw [this]
      _ ≤ c * 1 + 1 := by linarith [mul_le_mul_of_nonneg_left (hξ k₀).le hc_pos.le]
      _ = 1 + c := by ring
  calc bdist D w
      ≤ ‖w - q‖ := hbd_le_norm
    _ = ‖L w - L p₀‖ * bdist D z := hwq_norm
    _ ≤ (1 + c) * bdist D z := mul_le_mul_of_nonneg_right hL_norm_le (bdist_nonneg D z)

private lemma dirRadius_le_two_pow_mul_last_radius {n : ℕ} (hn1 : 1 ≤ n) {D : Set (Cn n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hsupp : HasComplexSupports D)
    {z : Cn n} (hz : z ∈ D) {u : Fin n → Cn n} (hu : IsMinimalBasisAt D z u)
    {v : Cn n} (hv : v ≠ 0) :
    dirRadius D z v ≤ (2 : ℝ) ^ n * minimalBasisRadii D z u ⟨n - 1, by omega⟩ := by
  let j_last : Fin n := ⟨n - 1, by omega⟩
  have hτ_pos : ∀ j : Fin n, 0 < minimalBasisRadii D z u j :=
    minimalBasisRadii_pos hn1 hD hb hz hu
  have hτ_le_last : ∀ j : Fin n, minimalBasisRadii D z u j ≤ minimalBasisRadii D z u j_last :=
    fun j => hu.2.1 (show j ≤ j_last from Nat.le_sub_one_of_lt j.2)
  have hv_repr : v = ∑ j : Fin n, ⟪u j, v⟫_ℂ • u j := by
    have hsum := ((orthoBasis hu.1).sum_repr' v).symm
    simpa [orthoBasis_apply] using hsum
  have hv_norm_le : ‖v‖ ≤ ∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ := by
    calc ‖v‖ = ‖∑ j : Fin n, ⟪u j, v⟫_ℂ • u j‖ := congrArg norm hv_repr
      _ ≤ ∑ j : Fin n, ‖⟪u j, v⟫_ℂ • u j‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [norm_smul, hu.1.1 j, mul_one]
  have hstep1 := minimalBasis_sum_le_two_pow_mul_dirSupportGauge hn1 hD hb hsupp hz hu v
  have hdiv_le : ‖v‖ / minimalBasisRadii D z u j_last ≤
      (2 : ℝ) ^ n * (‖v‖ / dirRadius D z v) := by
    calc ‖v‖ / minimalBasisRadii D z u j_last
        ≤ (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖) / minimalBasisRadii D z u j_last :=
          div_le_div_of_nonneg_right hv_norm_le (hτ_pos j_last).le
      _ = ∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j_last := Finset.sum_div _ _ _
      _ ≤ ∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j :=
          Finset.sum_le_sum fun j _ =>
            div_le_div_of_nonneg_left (norm_nonneg _) (hτ_pos j) (hτ_le_last j)
      _ ≤ (2 : ℝ) ^ n * dirSupportGauge D z v := hstep1
      _ = (2 : ℝ) ^ n * (‖v‖ / dirRadius D z v) := rfl
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hr_pos : 0 < dirRadius D z v :=
    (bdist_pos_of_isBounded hn1 hD hb hz).trans_le (bdist_le_dirRadius_of_bounded hD hb hz hv)
  have hτl_pos : 0 < minimalBasisRadii D z u j_last := hτ_pos j_last
  rw [← mul_div_assoc, div_le_div_iff₀ hτl_pos hr_pos] at hdiv_le
  have hmul : ‖v‖ * dirRadius D z v ≤ ‖v‖ * ((2 : ℝ) ^ n * minimalBasisRadii D z u j_last) := by
    linarith
  exact le_of_mul_le_mul_left hmul hv_pos

/-! ### 5. Holomorphic `(0,1)`-forms, directional Wirtinger chain rule, and mass lower bound -/

private lemma holomorphic_dbarPartial_eq_zero {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    {f : Cn n → ℂ} (hf : DifferentiableOn ℂ f D) (j : Fin n) {x : Cn n} (hx : x ∈ D) :
    dbarPartial j f x = 0 := by
  have hd : DifferentiableAt ℂ f x := hf.differentiableAt (hD.mem_nhds hx)
  have hfr : fderiv ℝ f x = (fderiv ℂ f x).restrictScalars ℝ :=
    hd.hasFDerivAt.restrictScalars ℝ |>.fderiv
  have hI_single : EuclideanSpace.single j Complex.I =
      Complex.I • (EuclideanSpace.single j (1 : ℂ) : Cn n) := by
    apply PiLp.ext
    intro i
    simp
  unfold dbarPartial
  rw [hI_single, hfr]
  change (1 / 2 : ℂ) * (fderiv ℂ f x (EuclideanSpace.single j 1) +
    Complex.I * fderiv ℂ f x (Complex.I • EuclideanSpace.single j 1)) = 0
  rw [ContinuousLinearMap.map_smul, smul_eq_mul, ← mul_assoc, Complex.I_mul_I]
  ring

private lemma integral_holomorphic_mul_dbarPartial_eq_zero {n : ℕ} {D : Set (Cn n)}
    (hD : IsOpen D) {f φ : Cn n → ℂ} (hf : DifferentiableOn ℂ f D) (hφ : IsTestFn D φ)
    (j : Fin n) :
    ∫ x : Cn n, f x * dbarPartial j φ x = 0 := by
  have hibp_dir : ∀ v : Cn n,
      Integrable (fun x : Cn n => fderiv ℝ f x v * φ x) volume ∧
        (∫ x : Cn n, f x * fderiv ℝ φ x v) = -∫ x : Cn n, fderiv ℝ f x v * φ x := by
    intro v
    let K : Set (Cn n) := tsupport φ
    have hK_comp : IsCompact K := hφ.2.1
    have hK_sub : K ⊆ D := hφ.2.2
    have hex_ball : ∀ x ∈ K, ∃ R : ℝ, 0 < R ∧ Metric.closedBall x (2 * R) ⊆ D := by
      intro x hx
      obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD x (hK_sub hx)
      refine ⟨ε / 3, by positivity, fun y hy => hball ?_⟩
      rw [Metric.mem_ball]
      exact (Metric.mem_closedBall.mp hy).trans_lt (by linarith)
    choose! ROf hROf_pos hROf_sub using hex_ball
    have hcov : ∀ x ∈ K, Metric.ball x (ROf x) ∈ 𝓝 x :=
      fun x hx => Metric.ball_mem_nhds x (hROf_pos x hx)
    obtain ⟨t, ht_K, ht_cov⟩ := hK_comp.elim_nhds_subcover (fun x => Metric.ball x (ROf x)) hcov
    have hbound_on_ball : ∀ x ∈ t, ∃ M_x : ℝ, 0 ≤ M_x ∧
        ∀ y ∈ Metric.ball x (ROf x), ‖fderiv ℝ f y v‖ ≤ M_x := by
      intro x hxt
      have hxK : x ∈ K := ht_K x hxt
      have hR_pos : 0 < ROf x := hROf_pos x hxK
      have hcb_sub : Metric.closedBall x (2 * ROf x) ⊆ D := hROf_sub x hxK
      obtain ⟨C_x, hCx⟩ := (isCompact_closedBall x (2 * ROf x)).exists_bound_of_continuousOn
        (hf.continuousOn.mono hcb_sub)
      let B_x : ℝ := max C_x 0 + ‖f x‖
      have hBx_nn : 0 ≤ B_x := by dsimp [B_x]; positivity
      refine ⟨(2 * B_x / ROf x) * ‖v‖, by positivity, fun y hy => ?_⟩
      have hy_sub : Metric.ball y (ROf x) ⊆ D := by
        intro w hw
        apply hcb_sub
        rw [Metric.mem_closedBall]
        calc dist w x ≤ dist w y + dist y x := dist_triangle w y x
          _ ≤ ROf x + ROf x := add_le_add (Metric.mem_ball.mp hw).le (Metric.mem_ball.mp hy).le
          _ = 2 * ROf x := by ring
      have hmaps : MapsTo f (Metric.ball y (ROf x)) (Metric.closedBall (f y) (2 * B_x)) := by
        intro w hw
        have hw_cb : w ∈ Metric.closedBall x (2 * ROf x) := by
          rw [Metric.mem_closedBall]
          calc dist w x ≤ dist w y + dist y x := dist_triangle w y x
            _ ≤ ROf x + ROf x := add_le_add (Metric.mem_ball.mp hw).le (Metric.mem_ball.mp hy).le
            _ = 2 * ROf x := by ring
        have hy_cb : y ∈ Metric.closedBall x (2 * ROf x) :=
          Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hy)
        have hfw : ‖f w‖ ≤ B_x :=
          (hCx w hw_cb).trans (le_add_of_le_of_nonneg (le_max_left _ _) (norm_nonneg _))
        have hfy : ‖f y‖ ≤ B_x :=
          (hCx y hy_cb).trans (le_add_of_le_of_nonneg (le_max_left _ _) (norm_nonneg _))
        rw [Metric.mem_closedBall, dist_eq_norm]
        calc ‖f w - f y‖ ≤ ‖f w‖ + ‖f y‖ := norm_sub_le _ _
          _ ≤ B_x + B_x := add_le_add hfw hfy
          _ = 2 * B_x := by ring
      have hyD : y ∈ D := hy_sub (Metric.mem_ball_self hR_pos)
      have hd : DifferentiableAt ℂ f y := hf.differentiableAt (hD.mem_nhds hyD)
      have hfr : fderiv ℝ f y v = fderiv ℂ f y v := by
        rw [hd.hasFDerivAt.restrictScalars ℝ |>.fderiv]
        rfl
      rw [hfr]
      exact cauchy_norm_fderiv_apply_le (hf.mono hy_sub) hmaps hR_pos v
    choose! MOf hMOf_nn hMOf_le using hbound_on_ball
    let M : ℝ := ∑ x ∈ t, MOf x
    have hbound_K : ∀ y ∈ K, ‖fderiv ℝ f y v‖ ≤ M := by
      intro y hyK
      rcases Set.mem_iUnion₂.mp (ht_cov hyK) with ⟨x, hxt, hy_ball⟩
      exact (hMOf_le x hxt y hy_ball).trans
        (Finset.single_le_sum (fun z hz => hMOf_nn z hz) hxt)
    have hf'φ_meas : AEStronglyMeasurable (fun x : Cn n => fderiv ℝ f x v * φ x) volume :=
      ((measurable_fderiv_apply_const ℝ f v).mul hφ.1.continuous.measurable).aestronglyMeasurable
    have hdom : Integrable (fun x : Cn n => M * ‖φ x‖) volume :=
      (hφ.1.continuous.norm.integrable_of_hasCompactSupport hφ.2.1.norm).const_mul M
    have hf'φ : Integrable (fun x : Cn n => fderiv ℝ f x v * φ x) volume := by
      refine hdom.mono' hf'φ_meas (Eventually.of_forall fun y => ?_)
      by_cases hyK : y ∈ K
      · rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hbound_K y hyK) (norm_nonneg _)
      · have hφ0 : φ y = 0 := image_eq_zero_of_notMem_tsupport hyK
        simp [hφ0]
    have hfφ' : Integrable (fun x : Cn n => f x * fderiv ℝ φ x v) volume :=
      integrable_mul_of_continuousOn_tsupport hD hf.continuousOn
        (contDiff_fderiv_apply (m := (∞ : ℕ∞ω)) hφ.1 (by simp) v).continuous
        (hasCompactSupport_fderiv_apply hφ.2.1 v)
        ((tsupport_fderiv_apply_subset φ v).trans hφ.2.2)
    have hfφ : Integrable (fun x : Cn n => f x * φ x) volume :=
      integrable_mul_of_continuousOn_tsupport hD hf.continuousOn hφ.1.continuous hφ.2.1 hφ.2.2
    have hf_diff : ∀ x ∈ tsupport φ, DifferentiableAt ℝ f x :=
      fun x hx => (hf.differentiableAt (hD.mem_nhds (hφ.2.2 hx))).restrictScalars ℝ
    have hφ_diff : ∀ x ∈ tsupport f, DifferentiableAt ℝ φ x :=
      fun x _ => (hφ.1.differentiable (by decide)) x
    exact ⟨hf'φ, integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable hf'φ hfφ' hfφ hf_diff hφ_diff⟩
  let e₁ : Cn n := EuclideanSpace.single j 1
  let e₂ : Cn n := EuclideanSpace.single j Complex.I
  have hi1 : Integrable (fun x : Cn n => f x * fderiv ℝ φ x e₁) volume :=
    integrable_mul_of_continuousOn_tsupport hD hf.continuousOn
      (contDiff_fderiv_apply (m := (∞ : ℕ∞ω)) hφ.1 (by simp) e₁).continuous
      (hasCompactSupport_fderiv_apply hφ.2.1 e₁)
      ((tsupport_fderiv_apply_subset φ e₁).trans hφ.2.2)
  have hi2 : Integrable (fun x : Cn n => f x * fderiv ℝ φ x e₂) volume :=
    integrable_mul_of_continuousOn_tsupport hD hf.continuousOn
      (contDiff_fderiv_apply (m := (∞ : ℕ∞ω)) hφ.1 (by simp) e₂).continuous
      (hasCompactSupport_fderiv_apply hφ.2.1 e₂)
      ((tsupport_fderiv_apply_subset φ e₂).trans hφ.2.2)
  have hrew : (fun x : Cn n => f x * dbarPartial j φ x) =
      fun x => (1 / 2 : ℂ) * (f x * fderiv ℝ φ x e₁ + Complex.I * (f x * fderiv ℝ φ x e₂)) := by
    ext x
    unfold dbarPartial
    dsimp [e₁, e₂]
    ring
  rw [hrew, integral_const_mul, integral_add hi1 (hi2.const_mul Complex.I), integral_const_mul,
    (hibp_dir e₁).2, (hibp_dir e₂).2]
  have hcomb : (1 / 2 : ℂ) *
      (-(∫ x : Cn n, fderiv ℝ f x e₁ * φ x) +
        Complex.I * -(∫ x : Cn n, fderiv ℝ f x e₂ * φ x)) =
      -∫ x : Cn n, dbarPartial j f x * φ x := by
    have hrew2 : (fun x : Cn n => dbarPartial j f x * φ x) =
        fun x => (1 / 2 : ℂ) * (fderiv ℝ f x e₁ * φ x +
          Complex.I * (fderiv ℝ f x e₂ * φ x)) := by
      ext x
      unfold dbarPartial
      dsimp [e₁, e₂]
      ring
    rw [hrew2, integral_const_mul,
      integral_add (hibp_dir e₁).1 ((hibp_dir e₂).1.const_mul Complex.I), integral_const_mul]
    ring
  rw [hcomb]
  have hzero : (fun x : Cn n => dbarPartial j f x * φ x) = 0 := by
    ext x
    by_cases hx : x ∈ tsupport φ
    · simp [holomorphic_dbarPartial_eq_zero hD hf j (hφ.2.2 hx)]
    · simp [image_eq_zero_of_notMem_tsupport hx]
  simp [hzero]

private lemma directional_dbarPartial_sum {n : ℕ} {ψ : Cn n → ℂ} {x : Cn n} (v₀ : Cn n) :
    (∑ k : Fin n, star (v₀.ofLp k) * dbarPartial k ψ x) =
      (1 / 2 : ℂ) * (fderiv ℝ ψ x v₀ + Complex.I * fderiv ℝ ψ x (Complex.I • v₀)) := by
  have hv₀_eq : v₀ = ∑ k : Fin n,
      ((v₀.ofLp k).re • (EuclideanSpace.single k (1 : ℂ) : Cn n) +
        (v₀.ofLp k).im • (EuclideanSpace.single k Complex.I : Cn n)) := by
    apply PiLp.ext
    intro m
    simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_add, Pi.add_apply,
      WithLp.ofLp_smul, Pi.smul_apply, EuclideanSpace.single, PiLp.single_apply,
      Complex.real_smul]
    rw [Finset.sum_eq_single m]
    · simp [Complex.re_add_im]
    · intro k _ hkm
      simp [hkm.symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hIv₀_eq : Complex.I • v₀ = ∑ k : Fin n,
      ((-(v₀.ofLp k).im) • (EuclideanSpace.single k (1 : ℂ) : Cn n) +
        (v₀.ofLp k).re • (EuclideanSpace.single k Complex.I : Cn n)) := by
    apply PiLp.ext
    intro m
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_sum, Finset.sum_apply,
      WithLp.ofLp_add, Pi.add_apply, EuclideanSpace.single, PiLp.single_apply,
      Complex.real_smul]
    rw [Finset.sum_eq_single m]
    · apply Complex.ext <;> simp
    · intro k _ hkm
      simp [hkm.symm]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have hr1 : fderiv ℝ ψ x v₀ = fderiv ℝ ψ x (∑ k : Fin n,
      ((v₀.ofLp k).re • (EuclideanSpace.single k (1 : ℂ) : Cn n) +
        (v₀.ofLp k).im • (EuclideanSpace.single k Complex.I : Cn n))) :=
    congrArg (fderiv ℝ ψ x) hv₀_eq
  have hr2 : fderiv ℝ ψ x (Complex.I • v₀) = fderiv ℝ ψ x (∑ k : Fin n,
      ((-(v₀.ofLp k).im) • (EuclideanSpace.single k (1 : ℂ) : Cn n) +
        (v₀.ofLp k).re • (EuclideanSpace.single k Complex.I : Cn n))) :=
    congrArg (fderiv ℝ ψ x) hIv₀_eq
  rw [hr1, hr2, map_sum, map_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_add, map_add, ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    Complex.real_smul, Complex.real_smul, Complex.real_smul, Complex.real_smul]
  unfold dbarPartial
  have hstar : star (v₀.ofLp k) = ((v₀.ofLp k).re : ℂ) - ((v₀.ofLp k).im : ℂ) * Complex.I :=
    Complex.ext (by simp) (by simp)
  rw [hstar]
  push_cast
  linear_combination
    (-(1 / 2 : ℂ) * ((v₀.ofLp k).im : ℂ) *
      fderiv ℝ ψ x (EuclideanSpace.single k Complex.I)) * Complex.I_sq

private lemma differentiable_polydiscMap {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) (r : Fin n → ℝ) :
    Differentiable ℂ (polydiscMap hu z r) := by
  let projCLM : Fin n → (Cn n →L[ℂ] ℂ) := fun j => EuclideanSpace.proj j
  have heq : polydiscMap hu z r =
      fun ξ : Cn n => z + ∑ j : Fin n, (((r j : ℝ) : ℂ) * projCLM j ξ) • u j := by
    ext ξ
    simp [polydiscMap_apply, projCLM]
  rw [heq]
  refine (differentiable_const z).add (Differentiable.fun_sum fun j _ => ?_)
  exact ((differentiable_const _).mul (projCLM j).differentiable).smul_const (u j)

private lemma isTestFn_polydisc_cutoff {n : ℕ} {D : Set (Cn n)} {u : Fin n → Cn n}
    (hu : Orthonormal ℂ u) (z : Cn n) {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j)
    (hsub : polydiscMap hu z r '' unitPolydisc n ⊆ D) :
    IsTestFn D (fun x => chiCn (polydiscMapInv hu z r x)) := by
  let ψ : Cn n → ℂ := fun x => chiCn (polydiscMapInv hu z r x)
  have hψ_cd : ContDiff ℝ (∞ : ℕ∞ω) ψ :=
    (contDiff_chiCn n).comp (contDiff_polydiscMapInv hu z r)
  let K : Set (Cn n) := polydiscMap hu z r '' tsupport (chiCn (n := n))
  have hK_comp : IsCompact K :=
    (hasCompactSupport_chiCn n).image (contDiff_polydiscMap hu z r).continuous
  have htsupp_sub_K : tsupport ψ ⊆ K := by
    refine closure_minimal ?_ hK_comp.isClosed
    intro x hx
    rw [Function.mem_support] at hx
    refine ⟨polydiscMapInv hu z r x, subset_tsupport _ hx, polydiscMap_right_inv hu z hr x⟩
  have hK_sub_D : K ⊆ D :=
    (image_mono (tsupport_chiCn_subset_unitPolydisc n)).trans hsub
  refine ⟨hψ_cd, HasCompactSupport.of_support_subset_isCompact hK_comp
    ((subset_tsupport ψ).trans htsupp_sub_K), htsupp_sub_K.trans hK_sub_D⟩

private lemma dbarPartial_chiCn_eq_polydisc_sum {n : ℕ} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    (z : Cn n) {r : Fin n → ℝ} (hr : ∀ j : Fin n, 0 < r j) (j₀ : Fin n) (ξ : Cn n) :
    let ψ : Cn n → ℂ := fun x => chiCn (polydiscMapInv hu z r x)
    dbarPartial j₀ (chiCn (n := n)) ξ =
      ((r j₀ : ℝ) : ℂ) * ∑ k : Fin n, star ((u j₀).ofLp k) *
        dbarPartial k ψ (polydiscMap hu z r ξ) := by
  intro ψ
  let polydiscLin : Cn n →ₗ[ℝ] Cn n :=
    { toFun := fun w => orthoEquiv hu (diagScale r w)
      map_add' := fun a b => by
        have hd : diagScale r (a + b) = diagScale r a + diagScale r b := by
          apply PiLp.ext; intro j; simp [diagScale, mul_add]
        rw [hd, map_add]
      map_smul' := fun t a => by
        have hd : diagScale r (t • a) = t • diagScale r a := by
          apply PiLp.ext; intro j
          simp only [diagScale, WithLp.ofLp_toLp, WithLp.ofLp_smul, Pi.smul_apply,
            Complex.real_smul]
          ring
        rw [hd]
        exact ((orthoEquiv hu).toLinearEquiv.restrictScalars ℝ).map_smul t (diagScale r a) }
  let L_poly : Cn n →L[ℝ] Cn n := polydiscLin.toContinuousLinearMap
  have hΦ_eq : polydiscMap hu z r = fun η => z + L_poly η := rfl
  have hψ_cd : ContDiff ℝ (∞ : ℕ∞ω) ψ :=
    (contDiff_chiCn n).comp (contDiff_polydiscMapInv hu z r)
  have hψ_diff : Differentiable ℝ ψ := hψ_cd.differentiable (by decide)
  have hcomp_eq : (chiCn (n := n)) = ψ ∘ polydiscMap hu z r := by
    ext η
    simp [ψ, polydiscMap_left_inv hu z hr η]
  have hfderiv_chi : ∀ w : Cn n,
      fderiv ℝ (chiCn (n := n)) ξ w = fderiv ℝ ψ (polydiscMap hu z r ξ) (L_poly w) := by
    have hfd : HasFDerivAt (chiCn (n := n))
        ((fderiv ℝ ψ (polydiscMap hu z r ξ)).comp L_poly) ξ := by
      rw [hcomp_eq]
      exact (hψ_diff (polydiscMap hu z r ξ)).hasFDerivAt.comp ξ
        (hΦ_eq ▸ (L_poly.hasFDerivAt).const_add z)
    intro w
    rw [hfd.fderiv]
    rfl
  have hL_single : ∀ c₀ : ℂ,
      L_poly (EuclideanSpace.single j₀ c₀) = (r j₀ : ℝ) • (c₀ • u j₀) := by
    intro c₀
    change orthoEquiv hu (diagScale r (EuclideanSpace.single j₀ c₀)) = (r j₀ : ℝ) • (c₀ • u j₀)
    rw [orthoEquiv_apply, Finset.sum_eq_single j₀]
    · simp only [diagScale, WithLp.ofLp_toLp, EuclideanSpace.single, PiLp.single_apply, ite_true]
      apply PiLp.ext
      intro m
      simp only [WithLp.ofLp_smul, Pi.smul_apply, Complex.real_smul, smul_eq_mul]
      ring
    · intro j _ hj
      simp [diagScale, EuclideanSpace.single, PiLp.single_apply, hj]
    · intro hj; exact absurd (Finset.mem_univ j₀) hj
  rw [directional_dbarPartial_sum (u j₀)]
  unfold dbarPartial
  rw [hfderiv_chi, hfderiv_chi, hL_single 1, hL_single Complex.I, one_smul,
    ContinuousLinearMap.map_smul, ContinuousLinearMap.map_smul,
    Complex.real_smul, Complex.real_smul]
  ring

private noncomputable def singleMultiIdx {n : ℕ} : Fin n ≃ MultiIdx n 1 where
  toFun k := ⟨{k}, Finset.card_singleton k⟩
  invFun J := (Finset.card_eq_one.mp J.2).choose
  left_inv k := Finset.singleton_injective
    (Finset.card_eq_one.mp (Finset.card_singleton k)).choose_spec.symm
  right_inv J := Subtype.ext (Finset.card_eq_one.mp J.2).choose_spec.symm

private lemma exists_bergman_dbarClosed_oneForm {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D) {K_z : Cn n → ℂ}
    (hKz_diff : DifferentiableOn ℂ K_z D) (hKz_lp : MemLp K_z 2 (volume.restrict D))
    (hKz_int : (∫ w in D, ‖K_z w‖ ^ 2) = bergmanKernelDiag D z)
    {v₀ : Cn n} (hv₀ : ‖v₀‖ = 1) :
    ∃ F_z : L2Form n 1,
      IsDbarClosed D F_z ∧
      restrSobolevNormSq D 0 F_z = 1 ∧
      ∀ (h : L2Form n 0), IsDbar D h F_z → ∀ φ : Cn n → ℂ, IsTestFn D φ →
        ((Real.sqrt (bergmanKernelDiag D z))⁻¹ : ℂ) * (∫ x : Cn n, K_z x * φ x) =
          -∫ x : Cn n, ((h.ofLp default : L2Fn n) : Cn n → ℂ) x *
            (∑ k : Fin n, star (v₀.ofLp k) * dbarPartial k φ x) := by
  have hK_pos : 0 < bergmanKernelDiag D z := bergmanKernelDiag_pos hD hb hz
  have hsqrt_pos : 0 < Real.sqrt (bergmanKernelDiag D z) := Real.sqrt_pos.mpr hK_pos
  let α : ℂ := ((Real.sqrt (bergmanKernelDiag D z))⁻¹ : ℂ)
  let f_raw : Cn n → ℂ := fun w => α * K_z w
  have hf_raw_diff : DifferentiableOn ℂ f_raw D := hKz_diff.const_mul α
  have hf_raw_lp_restr : MemLp f_raw 2 (volume.restrict D) := hKz_lp.const_mul α
  have hf_ind_lp : MemLp (D.indicator f_raw) 2 volume :=
    (memLp_indicator_iff_restrict hD.measurableSet).mpr hf_raw_lp_restr
  let f_lp : L2Fn n := hf_ind_lp.toLp (D.indicator f_raw)
  have hf_lp_norm_sq : ‖f_lp‖ ^ 2 = 1 := by
    rw [← L2Fn.integral_norm_sq f_lp]
    have hae : (fun x : Cn n => ‖((f_lp : L2Fn n) : Cn n → ℂ) x‖ ^ 2) =ᵐ[volume]
        D.indicator (fun w => ‖f_raw w‖ ^ 2) := by
      filter_upwards [hf_ind_lp.coeFn_toLp] with x hx
      rw [hx]
      by_cases hxD : x ∈ D <;> simp [hxD]
    rw [integral_congr_ae hae, integral_indicator hD.measurableSet]
    have hα_sq : ‖α‖ ^ 2 = (bergmanKernelDiag D z)⁻¹ := by
      dsimp [α]
      rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrt_pos.le, inv_pow,
        Real.sq_sqrt hK_pos.le]
    have hrew : (fun w : Cn n => ‖f_raw w‖ ^ 2) =
        fun w => (bergmanKernelDiag D z)⁻¹ * ‖K_z w‖ ^ 2 := by
      ext w
      dsimp [f_raw]
      rw [norm_mul, mul_pow, hα_sq]
    rw [hrew, integral_const_mul, hKz_int, inv_mul_cancel₀ hK_pos.ne']
  let F_z : L2Form n 1 :=
    WithLp.toLp 2 (fun J : MultiIdx n 1 => (∑ k ∈ J.1, v₀.ofLp k) • f_lp)
  have hFz_supp : SupportedIn D F_z := by
    intro J
    let cJ : ℂ := ∑ k ∈ J.1, v₀.ofLp k
    change (((cJ • f_lp : L2Fn n) : Cn n → ℂ)) =ᵐ[volume.restrict Dᶜ] 0
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_smul cJ f_lp),
        ae_restrict_of_ae hf_ind_lp.coeFn_toLp, ae_restrict_mem hD.measurableSet.compl]
      with x hsmul hto hxDc
    have hx_not : x ∉ D := hxDc
    rw [hsmul, Pi.smul_apply, hto, indicator_of_notMem hx_not, smul_zero, Pi.zero_apply]
  have hFz_norm_sq : ‖F_z‖ ^ 2 = 1 := by
    rw [L2Form.norm_sq_eq_sum, ← singleMultiIdx.sum_comp (fun J => ‖F_z.ofLp J‖ ^ 2)]
    have hterm : ∀ k : Fin n, ‖F_z.ofLp (singleMultiIdx k)‖ ^ 2 = ‖v₀.ofLp k‖ ^ 2 := by
      intro k
      have hJ : F_z.ofLp (singleMultiIdx k) = (v₀.ofLp k) • f_lp := by
        simp [F_z, singleMultiIdx]
      rw [hJ, norm_smul, mul_pow, hf_lp_norm_sq, mul_one]
    simp_rw [hterm]
    rw [← PiLp.norm_sq_eq_of_L2, hv₀, one_pow]
  have hFz_sob0 : restrSobolevNormSq D 0 F_z = 1 := by
    rw [hFz_supp.restrSobolevNormSq_zero_order hD.measurableSet, hFz_norm_sq, ENNReal.ofReal_one]
  have hFz_closed : IsDbarClosed D F_z := by
    refine ⟨hFz_supp, SupportedIn.zero D, fun K φ hφ => ?_⟩
    have hlhs : (∫ x : Cn n, (((0 : L2Form n 2).ofLp K : L2Fn n) : Cn n → ℂ) x * φ x) = 0 := by
      have hae : (fun x : Cn n => (((0 : L2Form n 2).ofLp K : L2Fn n) : Cn n → ℂ) x * φ x)
          =ᵐ[volume] 0 := by
        filter_upwards [Lp.coeFn_zero ℂ 2 (MeasureSpace.volume (α := Cn n))] with x hx
        change ((0 : L2Fn n) : Cn n → ℂ) x * φ x = 0
        rw [hx, Pi.zero_apply, zero_mul]
      rw [integral_congr_ae hae]
      simp
    rw [hlhs]
    symm
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ => ?_
    let J' : MultiIdx n 1 := K.erase j.1 j.2
    let cJ' : ℂ := ∑ k ∈ J'.1, v₀.ofLp k
    have hae_term : (fun x : Cn n =>
        ((F_z.ofLp J' : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x) =ᵐ[volume]
        fun x => cJ' * (f_raw x * dbarPartial j.1 φ x) := by
      filter_upwards [Lp.coeFn_smul cJ' f_lp, hf_ind_lp.coeFn_toLp] with x hsmul hto
      change ((cJ' • f_lp : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x = _
      rw [hsmul, Pi.smul_apply, hto, smul_eq_mul]
      by_cases hxD : x ∈ D
      · rw [indicator_of_mem hxD, mul_assoc]
      · have hx_not_supp : x ∉ tsupport (dbarPartial j.1 φ) :=
          fun hm => hxD (((tsupport_dbarPartial_subset j.1 φ).trans hφ.2.2) hm)
        rw [image_eq_zero_of_notMem_tsupport hx_not_supp]
        simp
    rw [integral_congr_ae hae_term, integral_const_mul,
      integral_holomorphic_mul_dbarPartial_eq_zero hD hf_raw_diff hφ j.1, mul_zero, mul_zero]
  refine ⟨F_z, hFz_closed, hFz_sob0, fun h hh φ hφ => ?_⟩
  let I₀ : MultiIdx n 0 := default
  have hpair_k : ∀ k : Fin n,
      (v₀.ofLp k) * (α * ∫ x : Cn n, K_z x * φ x) =
        -∫ x : Cn n, ((h.ofLp I₀ : L2Fn n) : Cn n → ℂ) x * dbarPartial k φ x := by
    intro k
    have hdbar_k := hh.2 (singleMultiIdx k) φ hφ
    have hlhs_k : (∫ x : Cn n, ((F_z.ofLp (singleMultiIdx k) : L2Fn n) : Cn n → ℂ) x * φ x) =
        (v₀.ofLp k) * (α * ∫ x : Cn n, K_z x * φ x) := by
      have hJ : F_z.ofLp (singleMultiIdx k) = (v₀.ofLp k) • f_lp := by
        simp [F_z, singleMultiIdx]
      rw [hJ]
      have hae : (fun x : Cn n => (((v₀.ofLp k) • f_lp : L2Fn n) : Cn n → ℂ) x * φ x) =ᵐ[volume]
          fun x => (v₀.ofLp k) * (α * (K_z x * φ x)) := by
        filter_upwards [Lp.coeFn_smul (v₀.ofLp k) f_lp, hf_ind_lp.coeFn_toLp] with x hsmul hto
        rw [hsmul, Pi.smul_apply, hto, smul_eq_mul]
        by_cases hxD : x ∈ D
        · rw [indicator_of_mem hxD]
          dsimp [f_raw]
          ring
        · have hx_not : x ∉ tsupport φ := fun hm => hxD (hφ.2.2 hm)
          rw [image_eq_zero_of_notMem_tsupport hx_not]
          simp
      rw [integral_congr_ae hae, integral_const_mul, integral_const_mul]
    have hrhs_k : (-∑ j ∈ (singleMultiIdx k).1.attach, wedgeSign (singleMultiIdx k).1 j.1 *
        ∫ x : Cn n, ((h.ofLp ((singleMultiIdx k).erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
          dbarPartial j.1 φ x) =
        -∫ x : Cn n, ((h.ofLp I₀ : L2Fn n) : Cn n → ℂ) x * dbarPartial k φ x := by
      congr 1
      have hattach : (singleMultiIdx k).1.attach =
          {⟨k, Finset.mem_singleton_self k⟩} := by
        ext j
        simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
        exact Subtype.ext (Finset.mem_singleton.mp j.2)
      rw [hattach, Finset.sum_singleton]
      have hw : wedgeSign (singleMultiIdx k).1 k = 1 := by
        unfold wedgeSign singleMultiIdx
        have hfilt : (({k} : Finset (Fin n)).filter (· < k)) = ∅ := by
          ext m
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, hlt⟩
          exact lt_irrefl _ hlt
        simp [hfilt]
      have her : (singleMultiIdx k).erase k (Finset.mem_singleton_self k) = I₀ :=
        Subsingleton.elim _ _
      rw [hw, her, one_mul]
    rw [← hlhs_k, hdbar_k, hrhs_k]
  have hint_k : ∀ k : Fin n,
      Integrable (fun x : Cn n => ((h.ofLp I₀ : L2Fn n) : Cn n → ℂ) x * dbarPartial k φ x)
        volume := by
    intro k
    have hη_test : IsTestFn D (dbarPartial k φ) := hφ.dbarPartial k
    have hη_lp : MemLp (dbarPartial k φ) 2 volume :=
      hη_test.1.continuous.memLp_of_hasCompactSupport hη_test.2.1
    exact (Lp.memLp (h.ofLp I₀)).integrable_mul hη_lp
  have hsum_v₀ : (∑ k : Fin n, star (v₀.ofLp k) * v₀.ofLp k) = 1 := by
    have hterm : ∀ k : Fin n, star (v₀.ofLp k) * v₀.ofLp k = ((‖v₀.ofLp k‖ ^ 2 : ℝ) : ℂ) := by
      intro k
      change (starRingEnd ℂ) (v₀.ofLp k) * v₀.ofLp k = _
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm]
    rw [← Complex.ofReal_sum, ← PiLp.norm_sq_eq_of_L2, hv₀, one_pow, Complex.ofReal_one]
  calc α * ∫ x : Cn n, K_z x * φ x
      = (∑ k : Fin n, star (v₀.ofLp k) * v₀.ofLp k) * (α * ∫ x : Cn n, K_z x * φ x) := by
        rw [hsum_v₀, one_mul]
    _ = ∑ k : Fin n, star (v₀.ofLp k) * ((v₀.ofLp k) * (α * ∫ x : Cn n, K_z x * φ x)) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    _ = ∑ k : Fin n, star (v₀.ofLp k) *
          (-∫ x : Cn n, ((h.ofLp I₀ : L2Fn n) : Cn n → ℂ) x * dbarPartial k φ x) := by
        refine Finset.sum_congr rfl fun k _ => by rw [hpair_k k]
    _ = -∑ k : Fin n, ∫ x : Cn n,
          star (v₀.ofLp k) * (((h.ofLp I₀ : L2Fn n) : Cn n → ℂ) x * dbarPartial k φ x) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [mul_neg, ← integral_const_mul]
    _ = -∫ x : Cn n, ((h.ofLp I₀ : L2Fn n) : Cn n → ℂ) x *
          (∑ k : Fin n, star (v₀.ofLp k) * dbarPartial k φ x) := by
        rw [← integral_finsetSum _ fun k _ => (hint_k k).const_mul (star (v₀.ofLp k))]
        congr 1
        refine integral_congr_ae (Eventually.of_forall fun x => ?_)
        dsimp only
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring

private lemma volume_real_unitPolydisc_pos (n : ℕ) : 0 < volume.real (unitPolydisc n) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  have h0_mem : (0 : Cn n) ∈ unitPolydisc n := fun j => by simp
  have hpos : 0 < volume (unitPolydisc n) :=
    (isOpen_unitPolydisc n).measure_pos volume ⟨0, h0_mem⟩
  have hlt : volume (unitPolydisc n) < ⊤ :=
    (measure_mono (unitPolydisc_subset_closedBall n)).trans_lt
      (isCompact_closedBall (0 : Cn n) (Real.sqrt (n : ℝ))).measure_lt_top
  exact ENNReal.toReal_pos hpos.ne' hlt.ne

private lemma exists_dbarPartial_chiCn_bound (n : ℕ) (j₀ : Fin n) :
    ∃ M_χ : ℝ, 0 < M_χ ∧ ∀ ξ : Cn n, ‖dbarPartial j₀ (chiCn (n := n)) ξ‖ ≤ M_χ := by
  let η : Cn n → ℂ := dbarPartial j₀ (chiCn (n := n))
  have hη_cd : ContDiff ℝ (∞ : ℕ∞ω) η :=
    contDiff_dbarPartial (contDiff_chiCn n) (by simp) j₀
  have hη_cs : HasCompactSupport η :=
    HasCompactSupport.of_support_subset_isCompact (hasCompactSupport_chiCn n)
      ((subset_tsupport _).trans (tsupport_dbarPartial_subset j₀ _))
  obtain ⟨M₀, hM₀⟩ := hη_cs.exists_bound_of_continuousOn hη_cd.continuous.continuousOn
  refine ⟨max M₀ 0 + 1, by positivity, fun ξ => ?_⟩
  by_cases hξ : ξ ∈ tsupport η
  · exact (hM₀ ξ hξ).trans (by linarith [le_max_left M₀ 0])
  · change ‖η ξ‖ ≤ max M₀ 0 + 1
    rw [image_eq_zero_of_notMem_tsupport hξ, norm_zero]
    positivity

private lemma polydisc_mass_lower_of_dbar {n : ℕ} (hn1 : 1 ≤ n) {D : Set (Cn n)}
    (hb : Bornology.IsBounded D) (hc : IsCConvex D)
    {a_n : ℝ} (_ha_n : 0 < a_n)
    (hK_lower : ∀ z ∈ D, ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u →
      a_n * (∏ j : Fin n, (minimalBasisRadii D z u j) ^ (-2 : ℝ)) ≤ bergmanKernelDiag D z)
    {M_χ : ℝ} (_hM_χ_pos : 0 < M_χ)
    (hM_χ : ∀ ξ : Cn n, ‖dbarPartial ⟨n - 1, by omega⟩ (chiCn (n := n)) ξ‖ ≤ M_χ)
    {z : Cn n} (hz : z ∈ D) {u : Fin n → Cn n} (hu : IsMinimalBasisAt D z u)
    {K_z : Cn n → ℂ} (hKz_diff : DifferentiableOn ℂ K_z D)
    (hKz_diag : K_z z = (bergmanKernelDiag D z : ℂ))
    {h : L2Form n 0}
    (hpair : ∀ φ : Cn n → ℂ, IsTestFn D φ →
      ((Real.sqrt (bergmanKernelDiag D z))⁻¹ : ℂ) * (∫ x : Cn n, K_z x * φ x) =
        -∫ x : Cn n, ((h.ofLp default : L2Fn n) : Cn n → ℂ) x *
          (∑ k : Fin n, star ((u ⟨n - 1, by omega⟩).ofLp k) * dbarPartial k φ x)) :
    let c : ℝ := 1 / (2 * (n : ℝ))
    let r : Fin n → ℝ := fun j => c * minimalBasisRadii D z u j
    let j_last : Fin n := ⟨n - 1, by omega⟩
    let V₁ : ℝ := volume.real (unitPolydisc n)
    (c ^ (2 * n + 2) * a_n) * (minimalBasisRadii D z u j_last) ^ 2 ≤
      (M_χ ^ 2 * V₁) *
        ∫ x in polydiscMap hu.1 z r '' unitPolydisc n,
          ‖((h.ofLp default : L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by
  intro c r j_last V₁
  have hD : IsOpen D := hc.1.1
  have hdom : IsDomain D := hc.1
  have hsupp : HasComplexSupports D := Cited.cconvex_hasComplexSupports D hb hc
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have hτ_pos : ∀ j : Fin n, 0 < minimalBasisRadii D z u j :=
    minimalBasisRadii_pos hn1 hD hb hz hu
  have hr_pos : ∀ j : Fin n, 0 < r j := fun j => mul_pos hc_pos (hτ_pos j)
  have hpoly := polydiscMap_mem_and_bdist_le hn1 hb hdom hsupp hz hu
  have hPz_sub : polydiscMap hu.1 z r '' unitPolydisc n ⊆ D := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact (hpoly ξ hξ).1
  let ψ_z : Cn n → ℂ := fun x => chiCn (polydiscMapInv hu.1 z r x)
  have hψ_test : IsTestFn D ψ_z := isTestFn_polydisc_cutoff hu.1 z hr_pos hPz_sub
  let J_z : ℝ := ∏ j : Fin n, (r j) ^ 2
  have hJz_pos : 0 < J_z := Finset.prod_pos fun j _ => sq_pos_of_pos (hr_pos j)
  have hK_pos : 0 < bergmanKernelDiag D z := bergmanKernelDiag_pos hD hb hz
  have hsqrt_pos : 0 < Real.sqrt (bergmanKernelDiag D z) := Real.sqrt_pos.mpr hK_pos
  -- Evaluate LHS of `hpair ψ_z` via polydisc change of variables + holomorphic MVE
  have hlhs_eval : ((Real.sqrt (bergmanKernelDiag D z))⁻¹ : ℂ) * (∫ x : Cn n, K_z x * ψ_z x) =
      (J_z : ℂ) * (Real.sqrt (bergmanKernelDiag D z) : ℂ) := by
    rw [integral_comp_polydiscMap hu.1 z hr_pos, Complex.real_smul]
    have hcongr : (fun ξ : Cn n => K_z (polydiscMap hu.1 z r ξ) *
        ψ_z (polydiscMap hu.1 z r ξ)) =
        fun ξ => K_z (polydiscMap hu.1 z r ξ) * chiCn ξ := by
      ext ξ
      simp [ψ_z, polydiscMap_left_inv hu.1 z hr_pos ξ]
    have hg_diff : DifferentiableOn ℂ (fun ξ : Cn n => K_z (polydiscMap hu.1 z r ξ))
        (unitPolydisc n) :=
      hKz_diff.comp (differentiable_polydiscMap hu.1 z r).differentiableOn
        (fun ξ hξ => (hpoly ξ hξ).1)
    have hΦ0 : polydiscMap hu.1 z r 0 = z := by simp [polydiscMap_apply]
    rw [hcongr, integral_mul_chiCn_eq_apply_zero hg_diff, hΦ0, hKz_diag]
    have hreal : (Real.sqrt (bergmanKernelDiag D z))⁻¹ *
        (J_z * bergmanKernelDiag D z) = J_z * Real.sqrt (bergmanKernelDiag D z) := by
      calc (Real.sqrt (bergmanKernelDiag D z))⁻¹ * (J_z * bergmanKernelDiag D z)
          = J_z * ((Real.sqrt (bergmanKernelDiag D z))⁻¹ *
              (Real.sqrt (bergmanKernelDiag D z) * Real.sqrt (bergmanKernelDiag D z))) := by
            rw [Real.mul_self_sqrt hK_pos.le]; ring
        _ = J_z * Real.sqrt (bergmanKernelDiag D z) := by
            rw [inv_mul_cancel_left₀ hsqrt_pos.ne']
    exact_mod_cast hreal
  -- Evaluate RHS of `hpair ψ_z` via `integral_comp_polydiscMap` and `dbarPartial_chiCn_eq_polydisc_sum`
  let h₀_fn : Cn n → ℂ := ((h.ofLp default : L2Fn n) : Cn n → ℂ)
  let η_χ : Cn n → ℂ := dbarPartial j_last (chiCn (n := n))
  have hrhs_eval : ((r j_last : ℝ) : ℂ) *
      (-∫ x : Cn n, h₀_fn x *
        (∑ k : Fin n, star ((u j_last).ofLp k) * dbarPartial k ψ_z x)) =
      (J_z : ℂ) * (-∫ ξ : Cn n, h₀_fn (polydiscMap hu.1 z r ξ) * η_χ ξ) := by
    rw [integral_comp_polydiscMap hu.1 z hr_pos, Complex.real_smul]
    have hpull : ((r j_last : ℝ) : ℂ) *
        (∫ ξ : Cn n, h₀_fn (polydiscMap hu.1 z r ξ) *
          (∑ k : Fin n, star ((u j_last).ofLp k) *
            dbarPartial k ψ_z (polydiscMap hu.1 z r ξ))) =
        ∫ ξ : Cn n, h₀_fn (polydiscMap hu.1 z r ξ) * η_χ ξ := by
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
      have hchain := dbarPartial_chiCn_eq_polydisc_sum hu.1 z hr_pos j_last ξ
      dsimp only [ψ_z, η_χ] at hchain ⊢
      rw [hchain]
      ring
    calc ((r j_last : ℝ) : ℂ) *
          (-((J_z : ℂ) * ∫ ξ : Cn n, h₀_fn (polydiscMap hu.1 z r ξ) *
            (∑ k : Fin n, star ((u j_last).ofLp k) *
              dbarPartial k ψ_z (polydiscMap hu.1 z r ξ))))
        = -((J_z : ℂ) * (((r j_last : ℝ) : ℂ) *
            ∫ ξ : Cn n, h₀_fn (polydiscMap hu.1 z r ξ) *
              (∑ k : Fin n, star ((u j_last).ofLp k) *
                dbarPartial k ψ_z (polydiscMap hu.1 z r ξ)))) := by ring
      _ = (J_z : ℂ) * (-∫ ξ : Cn n, h₀_fn (polydiscMap hu.1 z r ξ) * η_χ ξ) := by
          rw [hpull]; ring
  have hid_J : (J_z : ℂ) * (((r j_last : ℝ) : ℂ) * (Real.sqrt (bergmanKernelDiag D z) : ℂ)) =
      (J_z : ℂ) * (-∫ ξ : Cn n, h₀_fn (polydiscMap hu.1 z r ξ) * η_χ ξ) := by
    calc (J_z : ℂ) * (((r j_last : ℝ) : ℂ) * (Real.sqrt (bergmanKernelDiag D z) : ℂ))
        = ((r j_last : ℝ) : ℂ) * ((J_z : ℂ) * (Real.sqrt (bergmanKernelDiag D z) : ℂ)) := by ring
      _ = ((r j_last : ℝ) : ℂ) *
            (((Real.sqrt (bergmanKernelDiag D z))⁻¹ : ℂ) * (∫ x : Cn n, K_z x * ψ_z x)) := by
          rw [hlhs_eval]
      _ = ((r j_last : ℝ) : ℂ) *
            (-∫ x : Cn n, h₀_fn x *
              (∑ k : Fin n, star ((u j_last).ofLp k) * dbarPartial k ψ_z x)) := by
          rw [hpair ψ_z hψ_test]
      _ = (J_z : ℂ) * (-∫ ξ : Cn n, h₀_fn (polydiscMap hu.1 z r ξ) * η_χ ξ) := hrhs_eval
  have hid : ((r j_last : ℝ) : ℂ) * (Real.sqrt (bergmanKernelDiag D z) : ℂ) =
      -∫ ξ : Cn n, h₀_fn (polydiscMap hu.1 z r ξ) * η_χ ξ :=
    mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hJz_pos.ne') hid_J
  -- Restrict integral to `U₁ := unitPolydisc n` and apply Cauchy–Schwarz
  let U₁ : Set (Cn n) := unitPolydisc n
  have hU₁_meas : MeasurableSet U₁ := (isOpen_unitPolydisc n).measurableSet
  have hV₁_pos : 0 < V₁ := volume_real_unitPolydisc_pos n
  have hU₁_lt_top : volume U₁ < ⊤ := by
    have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
    exact (measure_mono (unitPolydisc_subset_closedBall n)).trans_lt
      (isCompact_closedBall (0 : Cn n) (Real.sqrt (n : ℝ))).measure_lt_top
  have hint_restrict : (∫ ξ : Cn n, h₀_fn (polydiscMap hu.1 z r ξ) * η_χ ξ) =
      ∫ ξ in U₁, h₀_fn (polydiscMap hu.1 z r ξ) * η_χ ξ := by
    rw [← integral_indicator hU₁_meas]
    refine integral_congr_ae (Eventually.of_forall fun ξ => ?_)
    dsimp only
    by_cases hξ : ξ ∈ U₁
    · rw [indicator_of_mem hξ]
    · have hnot : ξ ∉ tsupport η_χ :=
        fun hm => hξ (((tsupport_dbarPartial_subset j_last _).trans
          (tsupport_chiCn_subset_unitPolydisc n)) hm)
      rw [indicator_of_notMem hξ, image_eq_zero_of_notMem_tsupport hnot, mul_zero]
  let a_fn : Cn n → ℝ := fun ξ => ‖h₀_fn (polydiscMap hu.1 z r ξ)‖
  have ha_sq_int : Integrable (fun ξ : Cn n => (a_fn ξ) ^ 2) volume :=
    (integrable_comp_polydiscMap_iff hu.1 z hr_pos (fun x => ‖h₀_fn x‖ ^ 2)).mpr
      (L2Fn.integrable_norm_sq (h.ofLp default))
  have ha_sq_intOn : IntegrableOn (fun ξ : Cn n => (a_fn ξ) ^ 2) U₁ volume :=
    ha_sq_int.integrableOn
  have ha_meas : AEStronglyMeasurable a_fn volume := by
    have heq : a_fn = fun ξ => Real.sqrt ((a_fn ξ) ^ 2) := by
      ext ξ
      exact (Real.sqrt_sq (norm_nonneg _)).symm
    rw [heq]
    exact Real.continuous_sqrt.comp_aestronglyMeasurable ha_sq_int.aestronglyMeasurable
  have ha_intOn : IntegrableOn a_fn U₁ volume := by
    have hdom_int : IntegrableOn (fun ξ : Cn n => (a_fn ξ) ^ 2 + 1) U₁ volume :=
      ha_sq_intOn.add (integrableOn_const hU₁_lt_top.ne)
    refine hdom_int.mono' ha_meas.restrict (Eventually.of_forall fun ξ => ?_)
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    nlinarith [sq_nonneg (a_fn ξ - 1 / 2)]
  have hnorm_int_le : r j_last * Real.sqrt (bergmanKernelDiag D z) ≤
      M_χ * ∫ ξ in U₁, a_fn ξ := by
    have hlhs_norm : ‖((r j_last : ℝ) : ℂ) * (Real.sqrt (bergmanKernelDiag D z) : ℂ)‖ =
        r j_last * Real.sqrt (bergmanKernelDiag D z) := by
      rw [norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hr_pos j_last).le, Real.norm_of_nonneg hsqrt_pos.le]
    rw [← hlhs_norm, hid, hint_restrict, norm_neg]
    have hprod_intOn : IntegrableOn
        (fun ξ : Cn n => ‖h₀_fn (polydiscMap hu.1 z r ξ) * η_χ ξ‖) U₁ volume := by
      refine (ha_intOn.mul_const M_χ).mono' ?_ (Eventually.of_forall fun ξ => ?_)
      · have hη_cd : ContDiff ℝ (∞ : ℕ∞ω) η_χ :=
          contDiff_dbarPartial (contDiff_chiCn n) (by simp) j_last
        have heq_p : (fun ξ : Cn n => ‖h₀_fn (polydiscMap hu.1 z r ξ) * η_χ ξ‖) =
            fun ξ => a_fn ξ * ‖η_χ ξ‖ := funext fun _ => norm_mul _ _
        rw [heq_p]
        exact ha_meas.restrict.mul hη_cd.continuous.norm.aestronglyMeasurable
      · rw [Real.norm_of_nonneg (norm_nonneg _), norm_mul]
        exact mul_le_mul_of_nonneg_left (hM_χ ξ) (norm_nonneg _)
    calc ‖∫ ξ in U₁, h₀_fn (polydiscMap hu.1 z r ξ) * η_χ ξ‖
        ≤ ∫ ξ in U₁, ‖h₀_fn (polydiscMap hu.1 z r ξ) * η_χ ξ‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ ξ in U₁, a_fn ξ * M_χ := by
          refine setIntegral_mono_on hprod_intOn (ha_intOn.mul_const M_χ) hU₁_meas fun ξ _ => ?_
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left (hM_χ ξ) (norm_nonneg _)
      _ = M_χ * ∫ ξ in U₁, a_fn ξ := by rw [integral_mul_const, mul_comm]
  -- Elementary Cauchy–Schwarz `(∫_{U₁} a_fn)^2 ≤ V₁ * ∫_{U₁} a_fn^2`
  have hcs : (∫ ξ in U₁, a_fn ξ) ^ 2 ≤ V₁ * ∫ ξ in U₁, (a_fn ξ) ^ 2 := by
    let I₁ : ℝ := ∫ ξ in U₁, a_fn ξ
    let lam : ℝ := I₁ / V₁
    have hpt : ∀ ξ ∈ U₁, 2 * lam * a_fn ξ - lam ^ 2 ≤ (a_fn ξ) ^ 2 :=
      fun ξ _ => by nlinarith [sq_nonneg (a_fn ξ - lam)]
    have hint_lin : IntegrableOn (fun ξ : Cn n => 2 * lam * a_fn ξ - lam ^ 2) U₁ volume :=
      (ha_intOn.const_mul (2 * lam)).sub (integrableOn_const hU₁_lt_top.ne)
    have hle_int : (∫ ξ in U₁, (2 * lam * a_fn ξ - lam ^ 2)) ≤ ∫ ξ in U₁, (a_fn ξ) ^ 2 :=
      setIntegral_mono_on hint_lin ha_sq_intOn hU₁_meas hpt
    rw [integral_sub (ha_intOn.const_mul (2 * lam)) (integrableOn_const hU₁_lt_top.ne),
      integral_const_mul, setIntegral_const, smul_eq_mul] at hle_int
    change 2 * lam * I₁ - V₁ * lam ^ 2 ≤ ∫ ξ in U₁, (a_fn ξ) ^ 2 at hle_int
    have halg : 2 * lam * I₁ - V₁ * lam ^ 2 = I₁ ^ 2 / V₁ := by
      dsimp [lam]
      field_simp [hV₁_pos.ne']
      ring
    rw [halg, div_le_iff₀ hV₁_pos, mul_comm] at hle_int
    exact hle_int
  have hsq_bound : (r j_last) ^ 2 * bergmanKernelDiag D z ≤
      M_χ ^ 2 * V₁ * ∫ ξ in U₁, (a_fn ξ) ^ 2 := by
    calc (r j_last) ^ 2 * bergmanKernelDiag D z
        ≤ (M_χ * ∫ ξ in U₁, a_fn ξ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (mul_nonneg (hr_pos j_last).le hsqrt_pos.le) hnorm_int_le 2
          rwa [mul_pow, Real.sq_sqrt hK_pos.le] at h1
      _ = M_χ ^ 2 * (∫ ξ in U₁, a_fn ξ) ^ 2 := mul_pow _ _ 2
      _ ≤ M_χ ^ 2 * (V₁ * ∫ ξ in U₁, (a_fn ξ) ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg M_χ)
      _ = M_χ ^ 2 * V₁ * ∫ ξ in U₁, (a_fn ξ) ^ 2 := (mul_assoc _ _ _).symm
  -- Multiply by `J_z` and combine with `setIntegral_comp_polydiscMap` and NPZ lower bound
  have hmul_J : J_z * ((r j_last) ^ 2 * bergmanKernelDiag D z) ≤
      (M_χ ^ 2 * V₁) *
        ∫ x in polydiscMap hu.1 z r '' U₁, ‖h₀_fn x‖ ^ 2 := by
    calc J_z * ((r j_last) ^ 2 * bergmanKernelDiag D z)
        ≤ J_z * (M_χ ^ 2 * V₁ * ∫ ξ in U₁, (a_fn ξ) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq_bound hJz_pos.le
      _ = (M_χ ^ 2 * V₁) * (J_z * ∫ ξ in U₁, (a_fn ξ) ^ 2) := by ring
      _ = (M_χ ^ 2 * V₁) * ∫ x in polydiscMap hu.1 z r '' U₁, ‖h₀_fn x‖ ^ 2 := by
          rw [← setIntegral_comp_polydiscMap hu.1 z hr_pos hU₁_meas (fun x => ‖h₀_fn x‖ ^ 2)]
  -- Lower bound `J_z * bergmanKernelDiag D z ≥ c ^ (2 * n) * a_n`
  have hP_τ_pos : 0 < ∏ j : Fin n, (minimalBasisRadii D z u j) ^ 2 :=
    Finset.prod_pos fun j _ => sq_pos_of_pos (hτ_pos j)
  have hJz_eq : J_z = c ^ (2 * n) * ∏ j : Fin n, (minimalBasisRadii D z u j) ^ 2 := by
    dsimp [J_z, r]
    have h1 : (∏ j : Fin n, (c * minimalBasisRadii D z u j) ^ 2) =
        ∏ j : Fin n, (c ^ 2 * (minimalBasisRadii D z u j) ^ 2) :=
      Finset.prod_congr rfl fun j _ => mul_pow _ _ 2
    rw [h1, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← pow_mul, mul_comm 2 n]
  have hprod_cancel : (∏ j : Fin n, (minimalBasisRadii D z u j) ^ 2) *
      (∏ j : Fin n, (minimalBasisRadii D z u j) ^ (-2 : ℝ)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← Real.rpow_natCast (minimalBasisRadii D z u j) 2, Nat.cast_ofNat,
      ← Real.rpow_add (hτ_pos j)]
    norm_num
  have hJK_lower : c ^ (2 * n) * a_n ≤ J_z * bergmanKernelDiag D z := by
    rw [hJz_eq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc_pos.le _)
    calc a_n = a_n * ((∏ j : Fin n, (minimalBasisRadii D z u j) ^ 2) *
            (∏ j : Fin n, (minimalBasisRadii D z u j) ^ (-2 : ℝ))) := by
          rw [hprod_cancel, mul_one]
      _ = (∏ j : Fin n, (minimalBasisRadii D z u j) ^ 2) *
            (a_n * ∏ j : Fin n, (minimalBasisRadii D z u j) ^ (-2 : ℝ)) := by ring
      _ ≤ (∏ j : Fin n, (minimalBasisRadii D z u j) ^ 2) * bergmanKernelDiag D z :=
          mul_le_mul_of_nonneg_left (hK_lower z hz u hu) hP_τ_pos.le
  have hr_last_sq : (r j_last) ^ 2 = c ^ 2 * (minimalBasisRadii D z u j_last) ^ 2 :=
    mul_pow _ _ 2
  have hlhs_alg : (c ^ (2 * n + 2) * a_n) * (minimalBasisRadii D z u j_last) ^ 2 ≤
      J_z * ((r j_last) ^ 2 * bergmanKernelDiag D z) := by
    calc (c ^ (2 * n + 2) * a_n) * (minimalBasisRadii D z u j_last) ^ 2
        = (c ^ 2 * (minimalBasisRadii D z u j_last) ^ 2) * (c ^ (2 * n) * a_n) := by
          rw [pow_add]; ring
      _ = (r j_last) ^ 2 * (c ^ (2 * n) * a_n) := by rw [hr_last_sq]
      _ ≤ (r j_last) ^ 2 * (J_z * bergmanKernelDiag D z) :=
          mul_le_mul_of_nonneg_left hJK_lower (sq_nonneg _)
      _ = J_z * ((r j_last) ^ 2 * bergmanKernelDiag D z) := by ring
  exact hlhs_alg.trans hmul_J

private lemma thm_17_3_dirRadius_aux {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hc : IsCConvex D) (hs : HasSmoothBoundary D) (ε : ℝ)
    (hε : 0 < ε) (hsub : SubellipticEstimate D 0 ε) :
    ∀ s : ℝ, 0 < s → s < min ε (1 / 2) → ∃ C : ℝ, 0 < C ∧
      ∀ z ∈ D, ∀ v : Cn n, v ≠ 0 → dirRadius D z v ≤ C * bdist D z ^ s := by
  intro s hs_pos hs_lt
  have hn1 : 1 ≤ n := by omega
  have hdom : IsDomain D := hc.1
  have hD : IsOpen D := hc.1.1
  have hsupp : HasComplexSupports D := Cited.cconvex_hasComplexSupports D hb hc
  have hL : HasLipschitzBoundary D := hasLipschitzBoundary_of_hasSmoothBoundary hs
  obtain ⟨a_n, ha_n, hK_lower⟩ := Cited.npz_bergmanKernel_lower n hn1
  have hrep := Cited.bergmanKernel_reproducing D hD hb
  have hpc : IsPseudoconvex D :=
    isPseudoconvex_of_bergmanKernel_lower hn1 hD hb hrep.2.1 ha_n (hK_lower D hb hc)
  obtain ⟨C_KN, hC_KN_pos, hKN⟩ := Cited.kohnNirenberg D hb hpc hs ε hε hsub
  have hs_lt_eps : s < ε := lt_of_lt_of_le hs_lt (min_le_left _ _)
  have hs_lt_half : s < 1 / 2 := lt_of_lt_of_le hs_lt (min_le_right _ _)
  obtain ⟨C_H, hC_H_pos, hHardy⟩ := lem_17_2 (q := 0) hn1 D hb hdom hL s ⟨hs_pos, hs_lt_half⟩
  let j_last : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨M_χ, hM_χ_pos, hM_χ⟩ := exists_dbarPartial_chiCn_bound n j_last
  let V₁ : ℝ := volume.real (unitPolydisc n)
  have hV₁_pos : 0 < V₁ := volume_real_unitPolydisc_pos n
  let c : ℝ := 1 / (2 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
  have hc_pos : 0 < c := by dsimp [c]; positivity
  have h1c_pos : 0 < 1 + c := by linarith
  let num : ℝ := M_χ ^ 2 * V₁ * C_H * C_KN * (1 + c) ^ (2 * s)
  let den : ℝ := c ^ (2 * n + 2) * a_n
  have hnum_pos : 0 < num := by dsimp [num]; positivity
  have hden_pos : 0 < den := by dsimp [den]; positivity
  let K_s : ℝ := Real.sqrt (num / den)
  have hKs_pos : 0 < K_s := Real.sqrt_pos.mpr (div_pos hnum_pos hden_pos)
  refine ⟨(2 : ℝ) ^ n * K_s, by positivity, fun z hz v hv => ?_⟩
  obtain ⟨u, hu⟩ := exists_isMinimalBasisAt hD hb hz
  obtain ⟨K_z, hKz_diff, hKz_lp, hKz_int, hKz_diag, _, _, _⟩ := hrep.2.2.2 z hz
  obtain ⟨F_z, hFz_closed, hFz_sob0, hFz_pair⟩ :=
    exists_bergman_dbarClosed_oneForm hD hb hz hKz_diff hKz_lp hKz_int (hu.1.1 j_last)
  let h_z : L2Form n 0 := canonicalSolOp D 0 F_z
  obtain ⟨hKN_sob, hhz_supp, hhz_dbar⟩ := hKN F_z hFz_closed
  let r : Fin n → ℝ := fun j => c * minimalBasisRadii D z u j
  have hτ_pos : ∀ j : Fin n, 0 < minimalBasisRadii D z u j :=
    minimalBasisRadii_pos hn1 hD hb hz hu
  have hr_pos : ∀ j : Fin n, 0 < r j := fun j => mul_pos hc_pos (hτ_pos j)
  let P_z : Set (Cn n) := polydiscMap hu.1 z r '' unitPolydisc n
  have hPz_meas : MeasurableSet P_z := by
    dsimp only [P_z]
    rw [polydiscMap_image_eq_preimage hu.1 z hr_pos]
    exact (isOpen_unitPolydisc n).measurableSet.preimage
      (contDiff_polydiscMapInv hu.1 z r).continuous.measurable
  have hpoly := polydiscMap_mem_and_bdist_le hn1 hb hdom hsupp hz hu
  have hPz_sub_D : P_z ⊆ D := by
    rintro _ ⟨ξ, hξ, rfl⟩
    exact (hpoly ξ hξ).1
  have hmass_lo := polydisc_mass_lower_of_dbar hn1 hb hc ha_n (hK_lower D hb hc)
    hM_χ_pos hM_χ hz hu hKz_diff hKz_diag (hFz_pair h_z hhz_dbar)
  let h₀_fn : Cn n → ℂ := ((h_z.ofLp default : L2Fn n) : Cn n → ℂ)
  have hbd_z_pos : 0 < bdist D z := bdist_pos_of_isBounded hn1 hD hb hz
  have hcol_pos : 0 < (1 + c) * bdist D z := mul_pos h1c_pos hbd_z_pos
  have hexp_nonpos : -2 * s ≤ 0 := by linarith
  have hsob_s_le : restrSobolevNormSq D s h_z ≤ ENNReal.ofReal C_KN := by
    calc restrSobolevNormSq D s h_z
        ≤ restrSobolevNormSq D ε h_z := restrSobolevNormSq_mono hs_lt_eps.le D h_z
      _ ≤ ENNReal.ofReal C_KN * restrSobolevNormSq D 0 F_z := hKN_sob
      _ = ENNReal.ofReal C_KN := by rw [hFz_sob0, mul_one]
  have hhardy_Pz :
      ENNReal.ofReal (((1 + c) * bdist D z) ^ (-2 * s)) *
        ENNReal.ofReal (∫ x in P_z, ‖h₀_fn x‖ ^ 2) ≤
      ENNReal.ofReal (C_H * C_KN) := by
    have hint_Pz : IntegrableOn (fun x : Cn n => ‖h₀_fn x‖ ^ 2) P_z volume :=
      (L2Fn.integrable_norm_sq (h_z.ofLp default)).integrableOn
    rw [ofReal_integral_eq_lintegral_ofReal hint_Pz (Eventually.of_forall fun _ => sq_nonneg _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hpt_Pz : ∀ᵐ x ∂(volume.restrict P_z),
        ENNReal.ofReal (((1 + c) * bdist D z) ^ (-2 * s)) * ENNReal.ofReal (‖h₀_fn x‖ ^ 2) ≤
          (∑ I : MultiIdx n 0, ‖((h_z.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) *
            ENNReal.ofReal (bdist D x ^ (-2 * s)) := by
      filter_upwards [ae_restrict_mem hPz_meas] with x hxPz
      rcases hxPz with ⟨ξ, hξ, rfl⟩
      obtain ⟨hxD, hbd_le⟩ := hpoly ξ hξ
      have hbd_x_pos : 0 < bdist D (polydiscMap hu.1 z r ξ) :=
        bdist_pos_of_isBounded hn1 hD hb hxD
      have hrpow_le : ((1 + c) * bdist D z) ^ (-2 * s) ≤
          bdist D (polydiscMap hu.1 z r ξ) ^ (-2 * s) :=
        Real.rpow_le_rpow_of_nonpos hbd_x_pos hbd_le hexp_nonpos
      have hen_eq : ENNReal.ofReal (‖h₀_fn (polydiscMap hu.1 z r ξ)‖ ^ 2) =
          ∑ I : MultiIdx n 0,
            ‖((h_z.ofLp I : L2Fn n) : Cn n → ℂ) (polydiscMap hu.1 z r ξ)‖ₑ ^ 2 := by
        rw [Finset.univ_unique, Finset.sum_singleton, ENNReal.ofReal_pow (norm_nonneg _),
          ofReal_norm]
      rw [mul_comm, hen_eq]
      exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hrpow_le) zero_le
    calc (∫⁻ x in P_z,
            ENNReal.ofReal (((1 + c) * bdist D z) ^ (-2 * s)) *
              ENNReal.ofReal (‖h₀_fn x‖ ^ 2))
        ≤ ∫⁻ x in P_z,
            (∑ I : MultiIdx n 0, ‖((h_z.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) *
              ENNReal.ofReal (bdist D x ^ (-2 * s)) := lintegral_mono_ae hpt_Pz
      _ ≤ ∫⁻ x in D,
            (∑ I : MultiIdx n 0, ‖((h_z.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) *
              ENNReal.ofReal (bdist D x ^ (-2 * s)) := lintegral_mono_set hPz_sub_D
      _ ≤ ENNReal.ofReal C_H * restrSobolevNormSq D s h_z := hHardy h_z hhz_supp
      _ ≤ ENNReal.ofReal C_H * ENNReal.ofReal C_KN :=
          mul_le_mul_of_nonneg_left hsob_s_le zero_le
      _ = ENNReal.ofReal (C_H * C_KN) := (ENNReal.ofReal_mul hC_H_pos.le).symm
  have hreal_Pz : (((1 + c) * bdist D z) ^ (-2 * s)) * (∫ x in P_z, ‖h₀_fn x‖ ^ 2) ≤
      C_H * C_KN := by
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hcol_pos.le _)] at hhardy_Pz
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC_H_pos.le hC_KN_pos.le)).mp hhardy_Pz
  have hmass_hi : (∫ x in P_z, ‖h₀_fn x‖ ^ 2) ≤
      C_H * C_KN * (1 + c) ^ (2 * s) * bdist D z ^ (2 * s) := by
    have hcancel : (((1 + c) * bdist D z) ^ (2 * s)) *
        (((1 + c) * bdist D z) ^ (-2 * s)) = 1 := by
      rw [← Real.rpow_add hcol_pos]
      norm_num
    have hmul := mul_le_mul_of_nonneg_left hreal_Pz (Real.rpow_pos_of_pos hcol_pos (2 * s)).le
    rw [← mul_assoc, hcancel, one_mul, Real.mul_rpow h1c_pos.le hbd_z_pos.le] at hmul
    linarith
  have hτ_sq_le : (minimalBasisRadii D z u j_last) ^ 2 ≤ (K_s * bdist D z ^ s) ^ 2 := by
    have hcomb : den * (minimalBasisRadii D z u j_last) ^ 2 ≤
        num * bdist D z ^ (2 * s) := by
      calc den * (minimalBasisRadii D z u j_last) ^ 2
          ≤ (M_χ ^ 2 * V₁) * ∫ x in P_z, ‖h₀_fn x‖ ^ 2 := hmass_lo
        _ ≤ (M_χ ^ 2 * V₁) * (C_H * C_KN * (1 + c) ^ (2 * s) * bdist D z ^ (2 * s)) :=
            mul_le_mul_of_nonneg_left hmass_hi (by positivity)
        _ = num * bdist D z ^ (2 * s) := by dsimp [num]; ring
    have hdiv : (minimalBasisRadii D z u j_last) ^ 2 ≤ (num / den) * bdist D z ^ (2 * s) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      linarith
    have hrhs_eq : (K_s * bdist D z ^ s) ^ 2 = (num / den) * bdist D z ^ (2 * s) := by
      rw [mul_pow, Real.sq_sqrt (div_pos hnum_pos hden_pos).le,
        ← Real.rpow_natCast (bdist D z ^ s) 2, Nat.cast_ofNat,
        ← Real.rpow_mul hbd_z_pos.le]
      ring_nf
    rw [hrhs_eq]
    exact hdiv
  have hτ_le : minimalBasisRadii D z u j_last ≤ K_s * bdist D z ^ s := by
    have hrhs_nn : 0 ≤ K_s * bdist D z ^ s :=
      mul_nonneg hKs_pos.le (Real.rpow_nonneg hbd_z_pos.le s)
    have hsum_pos : 0 < minimalBasisRadii D z u j_last + K_s * bdist D z ^ s :=
      add_pos_of_pos_of_nonneg (hτ_pos j_last) hrhs_nn
    nlinarith [hτ_sq_le]
  calc dirRadius D z v
      ≤ (2 : ℝ) ^ n * minimalBasisRadii D z u j_last :=
        dirRadius_le_two_pow_mul_last_radius hn1 hD hb hsupp hz hu hv
    _ ≤ (2 : ℝ) ^ n * (K_s * bdist D z ^ s) :=
        mul_le_mul_of_nonneg_left hτ_le (by positivity)
    _ = ((2 : ℝ) ^ n * K_s) * bdist D z ^ s := (mul_assoc _ _ _).symm

end Thm173Helpers


/-- Part 1 of Theorem 17.3 (`(17.3)`): on a bounded `ℂ`-convex domain `D ⋐ ℂⁿ` (`n ≥ 2`) with
`C^∞` boundary, a subelliptic estimate of gain `ε > 0` on `(0,1)`-forms yields the directional
radius bound `r_D(z; v) ≤ C_s δ_D(z)^s` for every `0 < s < min ε (1/2)`. -/
theorem thm_17_3_dirRadius {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hc : IsCConvex D) (hs : HasSmoothBoundary D) (ε : ℝ) (hε : 0 < ε)
    (hsub : SubellipticEstimate D 0 ε) :
    ∀ s : ℝ, 0 < s → s < min ε (1 / 2) → ∃ C : ℝ, 0 < C ∧
      ∀ z ∈ D, ∀ v : Cn n, v ≠ 0 → dirRadius D z v ≤ C * bdist D z ^ s := by
  exact thm_17_3_dirRadius_aux hn D hb hc hs ε hε hsub

/-- Part 2 of Theorem 17.3: under the hypotheses of Theorem 17.3, for every
`0 < s < min ε (1/2)` and every boundary point `p ∈ ∂D`, `Δ₁(∂D, p) ≤ 1 / s`. -/
theorem thm_17_3_oneType {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hc : IsCConvex D) (hs : HasSmoothBoundary D) (ε : ℝ) (hε : 0 < ε)
    (hsub : SubellipticEstimate D 0 ε) :
    ∀ s : ℝ, 0 < s → s < min ε (1 / 2) → ∀ p ∈ frontier D,
      oneType D p ≤ ENNReal.ofReal (1 / s) := by
  intro s hs_pos hs_lt p hp
  obtain ⟨C, hC, hr⟩ := thm_17_3_dirRadius hn D hb hc hs ε hε hsub s hs_pos hs_lt
  exact (lem_5_9 hn D hb hc hs C s hC hs_pos hr).2 p hp

/-- Part 3 of Theorem 17.3: under the hypotheses of Theorem 17.3, `∂D` has finite D'Angelo
one-type (`IsFiniteType D`). -/
theorem thm_17_3_finiteType {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hc : IsCConvex D) (hs : HasSmoothBoundary D) (ε : ℝ) (hε : 0 < ε)
    (hsub : SubellipticEstimate D 0 ε) :
    IsFiniteType D := by
  let s : ℝ := min ε (1 / 2) / 2
  have hm_pos : 0 < min ε (1 / 2) := lt_min hε (by norm_num)
  have hs_pos : 0 < s := half_pos hm_pos
  have hs_lt : s < min ε (1 / 2) := half_lt_self hm_pos
  exact isFiniteType_of_forall_oneType_le ENNReal.ofReal_lt_top
    (thm_17_3_oneType hn D hb hc hs ε hε hsub s hs_pos hs_lt)

/-- [thm:analytic-necessity] **Theorem 17.3** (Directional necessity from canonical solutions).
Let `D ⋐ ℂⁿ`, `n ≥ 2`, be `ℂ`-convex with `C^∞` boundary, and suppose that a subelliptic estimate
of gain `ε > 0` holds on `(0,1)`-forms. Then for every `0 < s < min ε (1/2)` there exists `C > 0`
such that `r_D(z; v) ≤ C δ_D(z)^s` for all `z ∈ D` and `v ≠ 0`; consequently `Δ₁(∂D, p) ≤ 1 / s`
for every `p ∈ ∂D`, and in particular `∂D` has finite D'Angelo one-type. -/
theorem thm_17_3 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hc : IsCConvex D) (hs : HasSmoothBoundary D) (ε : ℝ) (hε : 0 < ε)
    (hsub : SubellipticEstimate D 0 ε) :
    (∀ s : ℝ, 0 < s → s < min ε (1 / 2) → ∃ C : ℝ, 0 < C ∧
      ∀ z ∈ D, ∀ v : Cn n, v ≠ 0 → dirRadius D z v ≤ C * bdist D z ^ s) ∧
    (∀ s : ℝ, 0 < s → s < min ε (1 / 2) → ∀ p ∈ frontier D,
      oneType D p ≤ ENNReal.ofReal (1 / s)) ∧
    IsFiniteType D := by
  exact ⟨thm_17_3_dirRadius hn D hb hc hs ε hε hsub,
    thm_17_3_oneType hn D hb hc hs ε hε hsub,
    thm_17_3_finiteType hn D hb hc hs ε hε hsub⟩

end CConvexGromov.Paper
