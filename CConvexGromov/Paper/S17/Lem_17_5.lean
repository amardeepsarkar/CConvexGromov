import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Cited.Gagliardo
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Sobolev
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Pi

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 17, Lemma 17.5: The upper half-order bound

Paper reference: Section 17, Lemma 17.5 (`[lem:upper-half-order]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Filter Set Topology
open scoped ContDiff ENNReal InnerProductSpace

section Lem17_5Helpers

/-! ### Part 1: Outer-ball boundary geometry, globalized defining function, and real ONB -/

/-- Multiplying a compactly supported `C^∞` function `χ` whose topological support lies inside an
open set `U` by a function `f` that is `C^∞` on `U` yields a globally `C^∞` function on `ℂⁿ`. -/
private lemma contDiff_mul_of_tsupport_subset {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [SMulCommClass ℝ ℝ E]
    {χ : Cn n → ℝ} {f : Cn n → E} {U : Set (Cn n)}
    (hU : IsOpen U) (hχ : ContDiff ℝ ∞ χ) (hsupp : tsupport χ ⊆ U)
    (hf : ContDiffOn ℝ ∞ f U) :
    ContDiff ℝ ∞ (fun x => χ x • f x) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x ∈ U
  · exact hχ.contDiffAt.smul (hf.contDiffAt (hU.mem_nhds hx))
  · have hnhds : (tsupport χ)ᶜ ∈ 𝓝 x :=
      (isClosed_tsupport χ).isOpen_compl.mem_nhds fun hm => hx (hsupp hm)
    have hev : (fun y => χ y • f y) =ᶠ[𝓝 x] 0 := by
      filter_upwards [hnhds] with y hy
      simp [image_eq_zero_of_notMem_tsupport hy]
    exact (contDiffAt_const (c := (0 : E))).congr_of_eventuallyEq hev

/-- Every `C^∞` map on `ℂⁿ` is Lipschitz on any closed ball `closedBall p δ`. -/
private lemma exists_lipschitz_on_closedBall {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Cn n → E} (hf : ContDiff ℝ ∞ f) (p : Cn n) (δ : ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Metric.closedBall p δ, ∀ y ∈ Metric.closedBall p δ,
      ‖f y - f x‖ ≤ L * ‖y - x‖ := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  have hf_c1 : ContDiff ℝ 1 f := hf.of_le (by simp)
  obtain ⟨L', hL'⟩ := (isCompact_closedBall p δ).exists_bound_of_continuousOn
    (hf_c1.continuous_fderiv one_ne_zero).continuousOn
  refine ⟨max L' 0, le_max_right _ _, fun x hx y hy => ?_⟩
  exact (convex_closedBall p δ).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => hf_c1.differentiable one_ne_zero z)
    (fun z hz => (hL' z hz).trans (le_max_left _ _)) hx hy

/-- Outer-ball boundary point `p ∈ frontier D` maximizing distance to an interior point `z₀ ∈ D`,
giving the global quadratic upper bound `Re ⟪ν, x - p⟫_ℂ ≤ -(2 R)⁻¹ ‖x - p‖²` on `closure D`. -/
private lemma exists_outer_ball_pt {n : ℕ} (hn : 2 ≤ n) {D : Set (Cn n)}
    (hb : Bornology.IsBounded D) (hD : IsDomain D) :
    ∃ (p : Cn n) (R : ℝ) (ν : Cn n),
      p ∈ frontier D ∧ 0 < R ∧ ‖ν‖ = 1 ∧
      ∀ x ∈ closure D, (⟪ν, x - p⟫_ℂ).re ≤ -(2 * R)⁻¹ * ‖x - p‖ ^ 2 := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨z₀, hz₀⟩ := hD.2.1
  have hK : IsCompact (closure D) := hb.isCompact_closure
  obtain ⟨p, hp_cl, hp_max⟩ := hK.exists_isMaxOn ⟨z₀, subset_closure hz₀⟩
    (continuous_id.sub continuous_const).norm.continuousOn
  have hp_not_D : p ∉ D := by
    intro hpD
    obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hD.1 p hpD
    let e₀ : Cn n := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    by_cases hpz : p = z₀
    · subst hpz
      let q : Cn n := p + (r / 2 : ℝ) • e₀
      have hq_ball : q ∈ Metric.ball p r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr_pos).le, he₀, mul_one]
        exact half_lt_self hr_pos
      have hq_le : ‖q - p‖ ≤ ‖p - p‖ := hp_max (subset_closure (hr_ball hq_ball))
      have hq_pos : ‖q - p‖ = r / 2 := by
        rw [show q - p = (r / 2 : ℝ) • e₀ by simp [q], norm_smul,
          Real.norm_of_nonneg (half_pos hr_pos).le, he₀, mul_one]
      have hp0 : ‖p - p‖ = 0 := by simp
      linarith
    · have hR_pos : 0 < ‖p - z₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpz)
      let u : Cn n := (‖p - z₀‖⁻¹ : ℝ) • (p - z₀)
      have hu : ‖u‖ = 1 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR_pos).le, inv_mul_cancel₀ hR_pos.ne']
      let q : Cn n := p + (r / 2 : ℝ) • u
      have hq_ball : q ∈ Metric.ball p r := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (half_pos hr_pos).le, hu, mul_one]
        exact half_lt_self hr_pos
      have hq_le : ‖q - z₀‖ ≤ ‖p - z₀‖ := hp_max (subset_closure (hr_ball hq_ball))
      have hq_eq : q - z₀ = (‖p - z₀‖ + r / 2 : ℝ) • u := by
        have hp_eq : p - z₀ = ‖p - z₀‖ • u := by
          simp [u, smul_smul, mul_inv_cancel₀ hR_pos.ne']
        calc q - z₀ = (p - z₀) + (r / 2 : ℝ) • u := by simp [q]; abel
          _ = (‖p - z₀‖ + r / 2 : ℝ) • u := by rw [add_smul, ← hp_eq]
      have hq_norm : ‖q - z₀‖ = ‖p - z₀‖ + r / 2 := by
        rw [hq_eq, norm_smul, Real.norm_of_nonneg (by positivity), hu, mul_one]
      linarith
  have hp_fr : p ∈ frontier D := by
    rw [frontier, hD.1.interior_eq]
    exact ⟨hp_cl, hp_not_D⟩
  have hpz : p ≠ z₀ := fun h => hp_not_D (h ▸ hz₀)
  let R : ℝ := ‖p - z₀‖
  have hR_pos : 0 < R := norm_pos_iff.mpr (sub_ne_zero.mpr hpz)
  let ν : Cn n := (R⁻¹ : ℝ) • (p - z₀)
  have hν_norm : ‖ν‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hR_pos).le, inv_mul_cancel₀ hR_pos.ne']
  have hp_sub : p - z₀ = R • ν := by
    simp [ν, smul_smul, mul_inv_cancel₀ hR_pos.ne']
  refine ⟨p, R, ν, hp_fr, hR_pos, hν_norm, fun x hx => ?_⟩
  have hx_le : ‖x - z₀‖ ≤ R := hp_max hx
  have hx_sq : ‖(x - p) + R • ν‖ ^ 2 ≤ R ^ 2 := by
    have heq : (x - p) + R • ν = x - z₀ := by rw [← hp_sub]; abel
    rw [heq]
    nlinarith [norm_nonneg (x - z₀)]
  have hexp := @norm_add_sq_real (Cn n) _ _ (x - p) (R • ν)
  rw [real_inner_comm, real_inner_smul_left, real_inner_cn, norm_smul,
    Real.norm_of_nonneg hR_pos.le, hν_norm, mul_one] at hexp
  have hlin : ‖x - p‖ ^ 2 + 2 * (R * (⟪ν, x - p⟫_ℂ).re) ≤ 0 := by linarith
  have hdiv : (⟪ν, x - p⟫_ℂ).re ≤ -‖x - p‖ ^ 2 / (2 * R) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  linarith [show -‖x - p‖ ^ 2 / (2 * R) = -(2 * R)⁻¹ * ‖x - p‖ ^ 2 by ring]

/-- Normalized, globally `C^∞` defining function `ρ` near the outer-ball point `p ∈ frontier D`
satisfying `ρ p = 0`, `fderiv ℝ ρ p w = Re ⟪ν, w⟫_ℂ`, `x ∈ D ↔ ρ x < 0` on `B(p, 3δ/2)`, and a
quadratic Taylor upper bound `ρ x ≤ Re ⟪ν, x - p⟫_ℂ + M₀ ‖x - p‖²` on `closedBall p δ`. -/
private lemma exists_normalized_defining {n : ℕ} {D : Set (Cn n)}
    (hs : HasSmoothBoundary D) {p ν : Cn n} {R : ℝ}
    (hp : p ∈ frontier D) (hR : 0 < R) (hν : ‖ν‖ = 1)
    (houter : ∀ x ∈ closure D, (⟪ν, x - p⟫_ℂ).re ≤ -(2 * R)⁻¹ * ‖x - p‖ ^ 2) :
    ∃ (δ : ℝ) (ρ : Cn n → ℝ) (M₀ : ℝ),
      0 < δ ∧ 0 ≤ M₀ ∧ ContDiff ℝ ∞ ρ ∧ ρ p = 0 ∧
      (∀ w : Cn n, fderiv ℝ ρ p w = (⟪ν, w⟫_ℂ).re) ∧
      (∀ x ∈ Metric.ball p (3 * δ / 2), x ∈ D ↔ ρ x < 0) ∧
      (∀ x ∈ Metric.closedBall p δ, ρ x ≤ (⟪ν, x - p⟫_ℂ).re + M₀ * ‖x - p‖ ^ 2) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨ρ₀, hρ₀⟩ := hs p hp
  have hρ₀_zero : ρ₀ p = 0 := hρ₀.apply_eq_zero hp
  obtain ⟨U₀, hU₀_open, hpU₀, hρ₀_cd, hρ₀_iff, _⟩ := hρ₀.exists_open_nhds
  rcases hρ₀ with ⟨_, _, _, _, hdf_ne⟩
  let g₀ : Cn n := realGrad ρ₀ p
  have hg₀_ne : g₀ ≠ 0 := by
    intro hg
    exact hdf_ne ((realLinearToVec_eq_zero_iff (fderiv ℝ ρ₀ p)).mp hg)
  have hρ₀_diff : DifferentiableAt ℝ ρ₀ p :=
    (hρ₀_cd.contDiffAt (hU₀_open.mem_nhds hpU₀)).differentiableAt (by simp)
  -- Tangency: `Re ⟪g₀, w⟫ < 0` implies `Re ⟪ν, w⟫ ≤ 0`.
  have hcone : ∀ w : Cn n, (⟪g₀, w⟫_ℂ).re < 0 → (⟪ν, w⟫_ℂ).re ≤ 0 := by
    intro w hgw
    by_contra hvw_not
    push Not at hvw_not
    have hderiv : HasDerivAt (fun s : ℝ => ρ₀ (p + s • w)) (fderiv ℝ ρ₀ p w) 0 := by
      have h1 : HasFDerivAt ρ₀ (fderiv ℝ ρ₀ p) (p + (0 : ℝ) • w) := by
        simpa using hρ₀_diff.hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ => p + s • w) w 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).smul_const w |>.const_add p
      exact h1.comp_hasDerivAt 0 h2
    have hlim : Tendsto (fun s : ℝ => s⁻¹ * (ρ₀ (p + s • w) - ρ₀ p)) (𝓝[≠] 0)
        (𝓝 (fderiv ℝ ρ₀ p w)) :=
      (hasDerivAt_iff_tendsto_slope.mp hderiv).congr fun s => by simp [slope]
    have hlt0 : fderiv ℝ ρ₀ p w < 0 := by rwa [← re_inner_realGrad]
    have hev_neg : ∀ᶠ s : ℝ in 𝓝[>] 0, s⁻¹ * (ρ₀ (p + s • w) - ρ₀ p) < 0 :=
      (hlim.mono_left (nhdsWithin_mono 0 (fun s (hs : 0 < s) => hs.ne'))).eventually
        (gt_mem_nhds hlt0)
    have hev_U : ∀ᶠ s : ℝ in 𝓝[>] 0, p + s • w ∈ U₀ := by
      have hcont : ContinuousAt (fun s : ℝ => p + s • w) 0 := by fun_prop
      have hU_nhds : U₀ ∈ 𝓝 (p + (0 : ℝ) • w) := by simpa using hU₀_open.mem_nhds hpU₀
      exact (hcont.eventually hU_nhds).filter_mono nhdsWithin_le_nhds
    have hev_pos : ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < s := self_mem_nhdsWithin
    obtain ⟨s, ⟨⟨hs_slope, hs_U⟩, hs_pos⟩⟩ := (hev_neg.and hev_U |>.and hev_pos).exists
    have hρ_neg : ρ₀ (p + s • w) < 0 := by
      rw [hρ₀_zero, sub_zero, mul_neg_iff] at hs_slope
      rcases hs_slope with ⟨_, h2⟩ | ⟨h1, _⟩
      · exact h2
      · linarith [inv_pos.mpr hs_pos]
    have hx_cl : p + s • w ∈ closure D := subset_closure ((hρ₀_iff _ hs_U).mpr hρ_neg)
    have hout := houter (p + s • w) hx_cl
    have hsub : p + s • w - p = s • w := by abel
    rw [hsub, ← real_inner_cn, real_inner_smul_right, real_inner_cn] at hout
    have hnonpos : s * (⟪ν, w⟫_ℂ).re ≤ 0 :=
      hout.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    linarith [mul_pos hs_pos hvw_not]
  -- Deduce `g₀ = c₀ • ν` with `0 < c₀`.
  let c₀ : ℝ := @inner ℝ (Cn n) _ ν g₀
  let w_perp : Cn n := g₀ - c₀ • ν
  have hν_sq : @inner ℝ (Cn n) _ ν ν = 1 := by
    rw [real_inner_self_eq_norm_sq, hν, one_pow]
  have hw_orth : @inner ℝ (Cn n) _ ν w_perp = 0 := by
    rw [show w_perp = g₀ - c₀ • ν from rfl, inner_sub_right, real_inner_smul_right, hν_sq, mul_one]
    exact sub_self c₀
  have hw_zero : w_perp = 0 := by
    by_contra hw_ne
    have hw_pos : 0 < ‖w_perp‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let η : ℝ := if c₀ ≤ 0 then 1 else ‖w_perp‖ ^ 2 / (2 * c₀)
    have hη_pos : 0 < η := by
      dsimp [η]
      split_ifs with hc
      · norm_num
      · push Not at hc; positivity
    have hcη : c₀ * η < ‖w_perp‖ ^ 2 := by
      dsimp [η]
      split_ifs with hc
      · linarith
      · push Not at hc
        have : c₀ * (‖w_perp‖ ^ 2 / (2 * c₀)) = ‖w_perp‖ ^ 2 / 2 := by field_simp
        linarith
    let u : Cn n := -w_perp + η • ν
    have hgu : (⟪g₀, u⟫_ℂ).re < 0 := by
      have hg_eq : g₀ = c₀ • ν + w_perp := by simp [w_perp]
      rw [← real_inner_cn, hg_eq]
      have hexp : @inner ℝ (Cn n) _ (c₀ • ν + w_perp) (-w_perp + η • ν) =
          c₀ * η - ‖w_perp‖ ^ 2 := by
        rw [inner_add_left, inner_add_right, inner_add_right, inner_neg_right, inner_neg_right,
          real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
          real_inner_smul_right, real_inner_comm ν w_perp, hw_orth, hν_sq,
          real_inner_self_eq_norm_sq]
        ring
      linarith
    have hvu : 0 < (⟪ν, u⟫_ℂ).re := by
      rw [← real_inner_cn, inner_add_right, inner_neg_right, real_inner_smul_right, hw_orth, hν_sq]
      linarith
    linarith [hcone u hgu]
  have hg₀_eq : g₀ = c₀ • ν := sub_eq_zero.mp hw_zero
  have hc₀_pos : 0 < c₀ := by
    rcases lt_trichotomy c₀ 0 with hlt | hc0 | hgt
    · have hgv : (⟪g₀, ν⟫_ℂ).re < 0 := by
        rw [← real_inner_cn, hg₀_eq, real_inner_smul_left, hν_sq]; linarith
      have hvv : (⟪ν, ν⟫_ℂ).re = 1 := by rw [← real_inner_cn, hν_sq]
      linarith [hcone ν hgv]
    · rw [hc0, zero_smul] at hg₀_eq; exact False.elim (hg₀_ne hg₀_eq)
    · exact hgt
  -- Choose `δ > 0` with `closedBall p (2 * δ) ⊆ U₀` and globalize `c₀⁻¹ * ρ₀`.
  obtain ⟨r₁, hr₁_pos, hr₁_sub⟩ := Metric.isOpen_iff.mp hU₀_open p hpU₀
  let δ : ℝ := r₁ / 3
  have hδ_pos : 0 < δ := by positivity
  have hball2_sub : Metric.ball p (2 * δ) ⊆ U₀ :=
    Metric.ball_subset_ball (by dsimp [δ]; linarith) |>.trans hr₁_sub
  let χ₂ : ContDiffBump p := ⟨3 * δ / 2, 7 * δ / 4, by positivity, by linarith⟩
  have hsupp_χ₂ : tsupport (χ₂ : Cn n → ℝ) ⊆ Metric.ball p (2 * δ) := by
    rw [χ₂.tsupport_eq]
    exact Metric.closedBall_subset_ball (show χ₂.rOut < 2 * δ by dsimp [χ₂]; linarith)
  let ρ : Cn n → ℝ := fun x => χ₂ x * (c₀⁻¹ * ρ₀ x)
  have hρ_cd : ContDiff ℝ ∞ ρ :=
    contDiff_mul_of_tsupport_subset Metric.isOpen_ball χ₂.contDiff hsupp_χ₂
      (contDiffOn_const.mul (hρ₀_cd.mono hball2_sub))
  have hρ_eq_near : ∀ x ∈ Metric.closedBall p (3 * δ / 2), ρ x = c₀⁻¹ * ρ₀ x := by
    intro x hx
    simp [ρ, χ₂.one_of_mem_closedBall hx]
  have hρ_ev : ρ =ᶠ[𝓝 p] fun x => c₀⁻¹ * ρ₀ x :=
    Filter.mem_of_superset (Metric.closedBall_mem_nhds p (by positivity : 0 < 3 * δ / 2))
      hρ_eq_near
  have hρ_p : ρ p = 0 := by
    rw [hρ_eq_near p (Metric.mem_closedBall_self (by positivity)), hρ₀_zero, mul_zero]
  have hρ_df : ∀ w : Cn n, fderiv ℝ ρ p w = (⟪ν, w⟫_ℂ).re := by
    intro w
    rw [hρ_ev.fderiv_eq, fderiv_const_mul hρ₀_diff, smul_apply, smul_eq_mul,
      ← re_inner_realGrad, ← real_inner_cn, show realGrad ρ₀ p = g₀ from rfl, hg₀_eq,
      real_inner_smul_left, real_inner_cn, inv_mul_cancel_left₀ hc₀_pos.ne']
  have hρ_iff : ∀ x ∈ Metric.ball p (3 * δ / 2), x ∈ D ↔ ρ x < 0 := by
    intro x hx
    rw [hρ_eq_near x (Metric.ball_subset_closedBall hx),
      hρ₀_iff x (hball2_sub (Metric.ball_subset_ball (by linarith) hx))]
    refine ⟨fun h => mul_neg_of_pos_of_neg (inv_pos.mpr hc₀_pos) h, fun h => ?_⟩
    rcases mul_neg_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact h2
    · linarith [inv_pos.mpr hc₀_pos]
  -- Second-order Taylor upper bound on `closedBall p δ` via Mean Value Theorem.
  have hdf_cd : ContDiff ℝ ∞ (fderiv ℝ ρ) := hρ_cd.fderiv_right (m := ∞) (by simp)
  obtain ⟨M₀, hM₀_nn, hdf_lip'⟩ := exists_lipschitz_on_closedBall hdf_cd p δ
  have h_df_lip : ∀ y ∈ Metric.closedBall p δ,
      ‖fderiv ℝ ρ y - fderiv ℝ ρ p‖ ≤ M₀ * ‖y - p‖ :=
    fun y hy => hdf_lip' p (Metric.mem_closedBall_self hδ_pos.le) y hy
  have h_taylor : ∀ x ∈ Metric.closedBall p δ,
      ρ x ≤ (⟪ν, x - p⟫_ℂ).re + M₀ * ‖x - p‖ ^ 2 := by
    intro x hx
    have hseg_sub : segment ℝ p x ⊆ Metric.closedBall p δ :=
      (convex_closedBall p δ).segment_subset (Metric.mem_closedBall_self hδ_pos.le) hx
    have hseg_bound : ∀ z ∈ segment ℝ p x, ‖fderiv ℝ ρ z - fderiv ℝ ρ p‖ ≤ M₀ * ‖x - p‖ := by
      intro z hz
      have hzp_le : ‖z - p‖ ≤ ‖x - p‖ := by
        rcases hz with ⟨a, b, _, hb, hab, rfl⟩
        have hsub : a • p + b • x - p = b • (x - p) := by
          calc a • p + b • x - p = (a + b - 1) • p + b • (x - p) := by module
            _ = b • (x - p) := by simp [hab]
        rw [hsub, norm_smul, Real.norm_of_nonneg hb]
        have hb1 : b ≤ 1 := by linarith
        exact mul_le_of_le_one_left (norm_nonneg _) hb1
      exact (h_df_lip z (hseg_sub hz)).trans (mul_le_mul_of_nonneg_left hzp_le hM₀_nn)
    have h_norm_φ : ‖ρ x - ρ p - fderiv ℝ ρ p (x - p)‖ ≤ (M₀ * ‖x - p‖) * ‖x - p‖ :=
      (convex_segment p x).norm_image_sub_le_of_norm_fderiv_le'
        (fun z _ => hρ_cd.differentiable (by simp) z) hseg_bound
        (left_mem_segment ℝ p x) (right_mem_segment ℝ p x)
    rw [hρ_p, sub_zero, hρ_df, Real.norm_eq_abs] at h_norm_φ
    linarith [(le_abs_self _).trans h_norm_φ, show M₀ * ‖x - p‖ * ‖x - p‖ = M₀ * ‖x - p‖ ^ 2 by ring]
  exact ⟨δ, ρ, M₀, hδ_pos, hM₀_nn, hρ_cd, hρ_p, hρ_df, hρ_iff, h_taylor⟩

/-- For `n ≥ 2` and `‖ν‖ = 1`, there exist distinct indices `k₀, k₁ : Fin n` with `ν_{k₀} ≠ 0`. -/
private lemma exists_distinct_indices_of_norm_one {n : ℕ} (hn : 2 ≤ n) {ν : Cn n}
    (hν : ‖ν‖ = 1) :
    ∃ k₀ k₁ : Fin n, k₁ ≠ k₀ ∧ ν.ofLp k₀ ≠ 0 := by
  have hν_ne : ν ≠ 0 := by intro h; simp [h] at hν
  have hex_k : ∃ k : Fin n, ν.ofLp k ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hν_ne (by ext k; exact hall k)
  obtain ⟨k₀, hk₀⟩ := hex_k
  let k₁ : Fin n := if k₀.1 = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
  have hk₁_ne : k₁ ≠ k₀ := by
    intro h
    have hval : k₁.1 = k₀.1 := congrArg Fin.val h
    by_cases h0 : k₀.1 = 0
    · simp [k₁, h0] at hval
    · simp [k₁, h0] at hval
      exact h0 hval.symm
  exact ⟨k₀, k₁, hk₁_ne, hk₀⟩

/-- Real orthonormal basis `b : OrthonormalBasis (Fin (2 * n)) ℝ (Cn n)` starting with `b 0 = ν`
and `b 1 = I • ν`, together with the volume-preserving coordinate map `x ↦ (⟪b i, x - p⟫_ℝ)_i`. -/
private lemma exists_real_onb {n : ℕ} (hn : 2 ≤ n) {ν : Cn n} (hν : ‖ν‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (2 * n)) ℝ (Cn n),
      b ⟨0, by omega⟩ = ν ∧ b ⟨1, by omega⟩ = Complex.I • ν := by
  let idx0 : Fin (2 * n) := ⟨0, by omega⟩
  let idx1 : Fin (2 * n) := ⟨1, by omega⟩
  have h01 : idx0 ≠ idx1 := fun h => by
    have hval := congrArg Fin.val h
    simp [idx0, idx1] at hval
  let s : Set (Fin (2 * n)) := {idx0, idx1}
  let v : Fin (2 * n) → Cn n := fun i => if i = idx0 then ν else Complex.I • ν
  have hv0 : v idx0 = ν := by simp [v]
  have hv1 : v idx1 = Complex.I • ν := by simp [v, h01.symm]
  have hv_on : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Subtype.mk.injEq, Set.domRestrict_apply]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
    · simp only [↓reduceIte, hv0, real_inner_self_eq_norm_sq, hν, one_pow]
    · simp only [h01, ↓reduceIte, hv0, hv1, real_inner_cn, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hν]
      simp
    · simp only [h01.symm, ↓reduceIte, hv1, hv0, real_inner_comm, real_inner_cn, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hν]
      simp
    · simp only [↓reduceIte, hv1, real_inner_self_eq_norm_sq, norm_smul, Complex.norm_I, one_mul,
        hν, one_pow]
  have hcard : Module.finrank ℝ (Cn n) = Fintype.card (Fin (2 * n)) := by
    rw [finrank_real_cn, Fintype.card_fin]
  obtain ⟨b, hb⟩ := hv_on.exists_orthonormalBasis_extension_of_card_eq hcard
  refine ⟨b, ?_, ?_⟩
  · simpa [hv0] using hb idx0 (by simp [s])
  · simpa [hv1] using hb idx1 (by simp [s])

/-- Volume-preserving coordinate equivalence `x ↦ (⟪b i, x - p⟫_ℝ)_i` from `Cn n` to
`Fin (2 * n) → ℝ`. -/
private noncomputable def coordMeasEquiv {n : ℕ} (p : Cn n)
    (b : OrthonormalBasis (Fin (2 * n)) ℝ (Cn n)) : Cn n ≃ᵐ (Fin (2 * n) → ℝ) :=
  (MeasurableEquiv.subRight p).trans
    (b.measurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin (2 * n) → ℝ)).symm)

private lemma coordMeasEquiv_apply {n : ℕ} (p : Cn n)
    (b : OrthonormalBasis (Fin (2 * n)) ℝ (Cn n)) (x : Cn n) (i : Fin (2 * n)) :
    coordMeasEquiv p b x i = @inner ℝ (Cn n) _ (b i) (x - p) := by
  change (b.repr (x - p)).ofLp i = @inner ℝ (Cn n) _ (b i) (x - p)
  exact b.repr_apply_apply (x - p) i

private lemma measurePreserving_coordMeasEquiv {n : ℕ} (p : Cn n)
    (b : OrthonormalBasis (Fin (2 * n)) ℝ (Cn n)) :
    MeasurePreserving (coordMeasEquiv p b) volume volume :=
  (measurePreserving_sub_right volume p).trans
    (b.measurePreserving_measurableEquiv.trans
      (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin (2 * n))))

/-! ### Part 2: Wirtinger calculus, test-form `IsDbarStar`, and normal-cutoff `InV` membership -/

private lemma dbarPartial_conj {n : ℕ} (j : Fin n) {ψ : Cn n → ℂ} {x : Cn n}
    (hψ : DifferentiableAt ℝ ψ x) :
    dbarPartial j (fun y => starRingEnd ℂ (ψ y)) x = starRingEnd ℂ (dPartial j ψ x) := by
  have hf : ∀ v : Cn n,
      fderiv ℝ (fun y => starRingEnd ℂ (ψ y)) x v = starRingEnd ℂ (fderiv ℝ ψ x v) := by
    intro v
    change fderiv ℝ (⇑Complex.conjCLE ∘ ψ) x v = Complex.conjCLE (fderiv ℝ ψ x v)
    rw [(Complex.conjCLE.hasFDerivAt.comp x hψ.hasFDerivAt).fderiv]
    rfl
  unfold dbarPartial dPartial
  rw [hf, hf]
  simp only [map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

private lemma dbarPartial_mul {n : ℕ} (j : Fin n) {φ ψ : Cn n → ℂ} {x : Cn n}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    dbarPartial j (fun y => φ y * ψ y) x =
      dbarPartial j φ x * ψ x + φ x * dbarPartial j ψ x := by
  have hf : ∀ v : Cn n,
      fderiv ℝ (fun y => φ y * ψ y) x v = fderiv ℝ φ x v * ψ x + φ x * fderiv ℝ ψ x v := by
    intro v
    have hm := congrArg (fun L : Cn n →L[ℝ] ℂ => L v) (hφ.hasFDerivAt.mul hψ.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => φ y * ψ y) x v = _ at hm
    rw [hm]
    simp
    ring
  unfold dbarPartial
  rw [hf, hf]
  ring

private lemma dPartial_mul {n : ℕ} (j : Fin n) {φ ψ : Cn n → ℂ} {x : Cn n}
    (hφ : DifferentiableAt ℝ φ x) (hψ : DifferentiableAt ℝ ψ x) :
    dPartial j (fun y => φ y * ψ y) x =
      dPartial j φ x * ψ x + φ x * dPartial j ψ x := by
  have hf : ∀ v : Cn n,
      fderiv ℝ (fun y => φ y * ψ y) x v = fderiv ℝ φ x v * ψ x + φ x * fderiv ℝ ψ x v := by
    intro v
    have hm := congrArg (fun L : Cn n →L[ℝ] ℂ => L v) (hφ.hasFDerivAt.mul hψ.hasFDerivAt).fderiv
    change fderiv ℝ (fun y => φ y * ψ y) x v = _ at hm
    rw [hm]
    simp
    ring
  unfold dPartial
  rw [hf, hf]
  ring

private lemma dPartial_ofReal_comp {n : ℕ} (j : Fin n) {θ : ℝ → ℝ} {ρ : Cn n → ℝ} {x : Cn n}
    (hθ : DifferentiableAt ℝ θ (ρ x)) (hρ : DifferentiableAt ℝ ρ x) :
    dPartial j (fun y => (θ (ρ y) : ℂ)) x =
      ((deriv θ (ρ x) : ℝ) : ℂ) * dPartial j (fun y => (ρ y : ℂ)) x := by
  have hf1 : ∀ v : Cn n,
      fderiv ℝ (fun y => (θ (ρ y) : ℂ)) x v = ((deriv θ (ρ x) * fderiv ℝ ρ x v : ℝ) : ℂ) := by
    intro v
    have hθ_fd : HasFDerivAt θ
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv θ (ρ x))) (ρ x) :=
      hθ.hasDerivAt.hasFDerivAt
    have hcomp : HasFDerivAt (fun y => θ (ρ y))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv θ (ρ x))).comp (fderiv ℝ ρ x)) x :=
      hθ_fd.comp x hρ.hasFDerivAt
    have hC : HasFDerivAt (fun y => (θ (ρ y) : ℂ))
        (Complex.ofRealCLM.comp
          ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv θ (ρ x))).comp (fderiv ℝ ρ x))) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hcomp
    simp [hC.fderiv, mul_comm]
  have hf2 : ∀ v : Cn n, fderiv ℝ (fun y => (ρ y : ℂ)) x v = (fderiv ℝ ρ x v : ℂ) := by
    intro v
    have hC : HasFDerivAt (fun y => (ρ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ ρ x)) x :=
      Complex.ofRealCLM.hasFDerivAt.comp x hρ.hasFDerivAt
    simp [hC.fderiv]
  unfold dPartial
  rw [hf1, hf1, hf2, hf2]
  push_cast
  ring

private lemma dPartial_ofReal_at_pt {n : ℕ} {ρ : Cn n → ℝ} {p ν : Cn n}
    (hρ : DifferentiableAt ℝ ρ p) (hdf : ∀ w : Cn n, fderiv ℝ ρ p w = (⟪ν, w⟫_ℂ).re)
    (j : Fin n) :
    dPartial j (fun y => (ρ y : ℂ)) p = (1 / 2 : ℂ) * starRingEnd ℂ (ν.ofLp j) := by
  have hf : ∀ v : Cn n, fderiv ℝ (fun y => (ρ y : ℂ)) p v = ((⟪ν, v⟫_ℂ).re : ℂ) := by
    intro v
    have hC : HasFDerivAt (fun y => (ρ y : ℂ)) (Complex.ofRealCLM.comp (fderiv ℝ ρ p)) p :=
      Complex.ofRealCLM.hasFDerivAt.comp p hρ.hasFDerivAt
    simp [hC.fderiv, hdf]
  unfold dPartial
  rw [hf, hf]
  have h1 : (⟪ν, EuclideanSpace.single j (1 : ℂ)⟫_ℂ).re = (ν.ofLp j).re := by
    simp [EuclideanSpace.inner_single_right]
  have h2 : (⟪ν, EuclideanSpace.single j Complex.I⟫_ℂ).re = (ν.ofLp j).im := by
    simp [EuclideanSpace.inner_single_right]
  rw [h1, h2]
  apply Complex.ext <;> simp

/-- Holomorphic exponential `E_{p, ν, t}(x) = exp(⟪ν, x - p⟫_ℂ / t)`. -/
private noncomputable def holoExp {n : ℕ} (p ν : Cn n) (t : ℝ) (x : Cn n) : ℂ :=
  Complex.exp ((t : ℂ)⁻¹ * ⟪ν, x - p⟫_ℂ)

private lemma contDiff_holoExp {n : ℕ} (p ν : Cn n) (t : ℝ) :
    ContDiff ℝ ∞ (holoExp p ν t) := by
  unfold holoExp
  have hlin : ContDiff ℝ ∞ (fun x : Cn n => (t : ℂ)⁻¹ * ⟪ν, x - p⟫_ℂ) := by
    have hinner : ContDiff ℝ ∞ (fun x : Cn n => ⟪ν, x - p⟫_ℂ) :=
      ((innerSL ℂ ν).restrictScalars ℝ).contDiff.comp (contDiff_id.sub contDiff_const)
    exact contDiff_const.mul hinner
  exact Complex.contDiff_exp.comp hlin

private lemma fderiv_holoExp {n : ℕ} (p ν : Cn n) (t : ℝ) (x v : Cn n) :
    fderiv ℝ (holoExp p ν t) x v = holoExp p ν t x * ((t : ℂ)⁻¹ * ⟪ν, v⟫_ℂ) := by
  let L : Cn n →L[ℝ] ℂ := (t : ℂ)⁻¹ • ((innerSL ℂ ν).restrictScalars ℝ)
  have hlin_eq : (fun y : Cn n => (t : ℂ)⁻¹ * ⟪ν, y - p⟫_ℂ) = fun y : Cn n => L y - L p := by
    ext y
    simp [L, inner_sub_right, mul_sub]
  have h2 : HasFDerivAt (fun y : Cn n => (t : ℂ)⁻¹ * ⟪ν, y - p⟫_ℂ) L x := by
    rw [hlin_eq]
    exact L.hasFDerivAt.sub_const (L p)
  let z₀ : ℂ := (t : ℂ)⁻¹ * ⟪ν, x - p⟫_ℂ
  have hexp : HasFDerivAt Complex.exp
      ((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp z₀)).restrictScalars ℝ) z₀ :=
    (Complex.hasDerivAt_exp z₀).hasFDerivAt.restrictScalars ℝ
  have h3 : HasFDerivAt (holoExp p ν t)
      (((ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (Complex.exp z₀)).restrictScalars ℝ).comp L) x :=
    hexp.comp x h2
  rw [h3.fderiv]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.smulRight_apply,
    one_apply_eq_self, smul_eq_mul, L, smul_apply, innerSL_apply_apply]
  change ((t : ℂ)⁻¹ * ⟪ν, v⟫_ℂ) * holoExp p ν t x = holoExp p ν t x * ((t : ℂ)⁻¹ * ⟪ν, v⟫_ℂ)
  ring

private lemma dbarPartial_holoExp {n : ℕ} (p ν : Cn n) (t : ℝ) (j : Fin n) (x : Cn n) :
    dbarPartial j (holoExp p ν t) x = 0 := by
  unfold dbarPartial
  rw [fderiv_holoExp, fderiv_holoExp]
  have hI : (EuclideanSpace.single j Complex.I : Cn n) =
      Complex.I • EuclideanSpace.single j (1 : ℂ) := by
    ext k; simp
  rw [hI, inner_smul_right]
  ring_nf
  simp [Complex.I_sq]

private lemma dPartial_holoExp {n : ℕ} (p ν : Cn n) (t : ℝ) (j : Fin n) (x : Cn n) :
    dPartial j (holoExp p ν t) x =
      (t : ℂ)⁻¹ * starRingEnd ℂ (ν.ofLp j) * holoExp p ν t x := by
  unfold dPartial
  rw [fderiv_holoExp, fderiv_holoExp]
  have hI : (EuclideanSpace.single j Complex.I : Cn n) =
      Complex.I • EuclideanSpace.single j (1 : ℂ) := by
    ext k; simp
  rw [hI, inner_smul_right, EuclideanSpace.inner_single_right]
  ring_nf
  simp [Complex.I_sq]
  ring

private lemma norm_holoExp {n : ℕ} (p ν : Cn n) (t : ℝ) (x : Cn n) :
    ‖holoExp p ν t x‖ = Real.exp ((⟪ν, x - p⟫_ℂ).re / t) := by
  unfold holoExp
  rw [Complex.norm_exp]
  congr 1
  have : (t : ℂ)⁻¹ * ⟪ν, x - p⟫_ℂ = ⟪ν, x - p⟫_ℂ / (t : ℂ) := inv_mul_eq_div _ _
  rw [this, Complex.div_ofReal_re]

/-- Singleton `(0,1)` multi-index `{j}`. -/
private def singleIdx {n : ℕ} (j : Fin n) : MultiIdx n 1 :=
  ⟨{j}, Finset.card_singleton j⟩

/-- Empty `(0,0)` multi-index `∅`. -/
private def emptyIdx (n : ℕ) : MultiIdx n 0 :=
  ⟨∅, Finset.card_empty⟩

private lemma multiIdx_zero_unique {n : ℕ} (K : MultiIdx n 0) : K = emptyIdx n :=
  Subtype.ext (Finset.card_eq_zero.mp K.2)

private lemma sum_multiIdx_one {n : ℕ} {M : Type*} [AddCommMonoid M]
    (F : MultiIdx n 1 → M) :
    (∑ I : MultiIdx n 1, F I) = ∑ j : Fin n, F (singleIdx j) := by
  refine Finset.sum_bij (fun I _ => (Finset.card_eq_one.mp I.2).choose)
    (fun _ _ => Finset.mem_univ _)
    (fun I₁ _ I₂ _ h => ?_)
    (fun j _ => ⟨singleIdx j, Finset.mem_univ _, ?_⟩)
    (fun I _ => ?_)
  · apply Subtype.ext
    rw [(Finset.card_eq_one.mp I₁.2).choose_spec, (Finset.card_eq_one.mp I₂.2).choose_spec, h]
  · exact Finset.singleton_injective (Finset.card_eq_one.mp (singleIdx j).2).choose_spec.symm
  · congr 1
    exact Subtype.ext (Finset.card_eq_one.mp I.2).choose_spec

/-- Classical formal adjoint `∂̄* v = -∑_j ∂v_j/∂z_j` of a `(0,1)`-form coefficient family. -/
private noncomputable def classicalDbarStarCoeff {n : ℕ}
    (v : MultiIdx n 1 → Cn n → ℂ) (_ : MultiIdx n 0) (x : Cn n) : ℂ :=
  -∑ j : Fin n, dPartial j (v (singleIdx j)) x

private lemma isTestFn_classicalDbarStarCoeff {n : ℕ} {D : Set (Cn n)}
    {v : MultiIdx n 1 → Cn n → ℂ} (hv : ∀ I, IsTestFn D (v I)) (K : MultiIdx n 0) :
    IsTestFn D (classicalDbarStarCoeff v K) := by
  have hsum : IsTestFn D (fun x => ∑ j : Fin n, dPartial j (v (singleIdx j)) x) :=
    IsTestFn.finset_sum Finset.univ fun j _ => (hv (singleIdx j)).dPartial j
  have heq : classicalDbarStarCoeff v K =
      ((-1 : ℂ) • fun x => ∑ j : Fin n, dPartial j (v (singleIdx j)) x) := by
    ext x; simp [classicalDbarStarCoeff]
  rw [heq]
  exact hsum.smul (-1 : ℂ)

private lemma isTestFn_conj {n : ℕ} {D : Set (Cn n)} {φ : Cn n → ℂ} (hφ : IsTestFn D φ) :
    IsTestFn D (fun x => starRingEnd ℂ (φ x)) := by
  have hsupp : Function.support (fun x => starRingEnd ℂ (φ x)) = Function.support φ := by
    ext x; simp [Function.mem_support]
  have htsupp : tsupport (fun x => starRingEnd ℂ (φ x)) = tsupport φ := by
    simp [tsupport, hsupp]
  refine ⟨Complex.conjCLE.contDiff.comp hφ.1, ?_, ?_⟩
  · change IsCompact (tsupport _)
    rw [htsupp]
    exact hφ.2.1
  · rw [htsupp]
    exact hφ.2.2

/-- Every compactly supported smooth `(0,1)`-form inside `D` lies in `dom ∂̄*` (`IsDbarStar D`)
with `∂̄* v = -∑_j ∂v_j/∂z_j`. -/
private theorem isDbarStar_testForm_deg1 {n : ℕ} {D : Set (Cn n)}
    (v : MultiIdx n 1 → Cn n → ℂ) (hv : ∀ I, IsTestFn D (v I)) :
    IsDbarStar D (testFormToL2 v hv)
      (testFormToL2 (classicalDbarStarCoeff v) (isTestFn_classicalDbarStarCoeff hv)) := by
  refine ⟨supportedIn_testFormToL2 _ _, fun w f _ hwf => ?_⟩
  rw [PiLp.inner_apply, PiLp.inner_apply, sum_multiIdx_one]
  have hsum0 : (∑ K : MultiIdx n 0,
      ⟪w.ofLp K, (testFormToL2 (classicalDbarStarCoeff v)
        (isTestFn_classicalDbarStarCoeff hv)).ofLp K⟫_ℂ) =
      ⟪w.ofLp (emptyIdx n), (testFormToL2 (classicalDbarStarCoeff v)
        (isTestFn_classicalDbarStarCoeff hv)).ofLp (emptyIdx n)⟫_ℂ := by
    have huniv : (Finset.univ : Finset (MultiIdx n 0)) = {emptyIdx n} := by
      ext K
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact multiIdx_zero_unique K
    rw [huniv, Finset.sum_singleton]
  rw [hsum0]
  -- Evaluate each `j` term using `hwf.2 (singleIdx j)` tested against `conj (v_{ {j} })`.
  have hj_eq : ∀ j : Fin n,
      ⟪f.ofLp (singleIdx j), (testFormToL2 v hv).ofLp (singleIdx j)⟫_ℂ =
        -∫ x, ⟪((w.ofLp (emptyIdx n) : L2Fn n) : Cn n → ℂ) x,
          dPartial j (v (singleIdx j)) x⟫_ℂ := by
    intro j
    let φj : Cn n → ℂ := fun x => starRingEnd ℂ (v (singleIdx j) x)
    have hφj : IsTestFn D φj := isTestFn_conj (hv (singleIdx j))
    have hdbar := hwf.2 (singleIdx j) φj hφj
    have hattach : (∑ k ∈ (singleIdx j).1.attach,
        wedgeSign (singleIdx j).1 k.1 *
          ∫ x, ((w.ofLp ((singleIdx j).erase k.1 k.2) : L2Fn n) : Cn n → ℂ) x *
            dbarPartial k.1 φj x) =
        ∫ x, ((w.ofLp (emptyIdx n) : L2Fn n) : Cn n → ℂ) x *
          starRingEnd ℂ (dPartial j (v (singleIdx j)) x) := by
      have hcard : (singleIdx j).1.attach = {⟨j, Finset.mem_singleton_self j⟩} := by
        ext ⟨k, hk⟩
        simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
        apply Subtype.ext
        exact Finset.mem_singleton.mp hk
      rw [hcard, Finset.sum_singleton]
      have hwsign : wedgeSign (singleIdx j).1 j = 1 := by
        unfold wedgeSign singleIdx
        have hflt : ({j} : Finset (Fin n)).filter (· < j) = ∅ := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
          rintro ⟨rfl, hlt⟩
          exact lt_irrefl _ hlt
        rw [hflt]; simp
      have herase : (singleIdx j).erase j (Finset.mem_singleton_self j) = emptyIdx n :=
        multiIdx_zero_unique _
      rw [hwsign, one_mul, herase]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [φj]
      rw [dbarPartial_conj j ((hv (singleIdx j)).1.differentiable (by simp) x)]
    rw [hattach] at hdbar
    have hlhs : ⟪f.ofLp (singleIdx j), (testFormToL2 v hv).ofLp (singleIdx j)⟫_ℂ =
        starRingEnd ℂ (∫ x, ((f.ofLp (singleIdx j) : L2Fn n) : Cn n → ℂ) x * φj x) := by
      rw [L2.inner_def, testFormToL2_ofLp, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 (hv (singleIdx j)).1.continuous
        (hv (singleIdx j)).2.1] with x hx
      rw [hx, RCLike.inner_apply]
      simp [φj, mul_comm]
    rw [hlhs, hdbar, map_neg, ← integral_conj]
    congr 1
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [RCLike.inner_apply]
    simp [mul_comm]
  simp_rw [hj_eq, ← integral_neg]
  have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun x => -⟪((w.ofLp (emptyIdx n) : L2Fn n) : Cn n → ℂ) x,
        dPartial j (v (singleIdx j)) x⟫_ℂ) volume := by
    intro j _
    have hdj := (hv (singleIdx j)).dPartial j
    have hmul := integrable_l2Fn_mul_compactSupport (w.ofLp (emptyIdx n))
      (isTestFn_conj hdj).1.continuous (isTestFn_conj hdj).2.1
    have heq : (fun x => -⟪((w.ofLp (emptyIdx n) : L2Fn n) : Cn n → ℂ) x,
        dPartial j (v (singleIdx j)) x⟫_ℂ) =
        fun x => -(starRingEnd ℂ (((w.ofLp (emptyIdx n) : L2Fn n) : Cn n → ℂ) x *
          starRingEnd ℂ (dPartial j (v (singleIdx j)) x))) := by
      ext x; rw [RCLike.inner_apply]; simp [mul_comm]
    rw [heq]
    exact (Complex.conjCLE.toContinuousLinearMap.integrable_comp hmul).neg
  rw [← integral_finsetSum Finset.univ hint, L2.inner_def, testFormToL2_ofLp]
  refine integral_congr_ae ?_
  have hK := isTestFn_classicalDbarStarCoeff hv (emptyIdx n)
  filter_upwards [coeFn_testFnToL2 hK.1.continuous hK.2.1] with x hx
  rw [hx]
  unfold classicalDbarStarCoeff
  rw [inner_neg_right, inner_sum, Finset.sum_neg_distrib]

/-- Normal cutoff `θ_η(r) = smoothTransition(-2r/η - 1)`: vanishes for `r ≥ -η/2` and equals `1`
for `r ≤ -η`. -/
private noncomputable def normalCutoff (η r : ℝ) : ℝ :=
  Real.smoothTransition (-2 * r / η - 1)

private lemma contDiff_normalCutoff (η : ℝ) :
    ContDiff ℝ ∞ (normalCutoff η) := by
  unfold normalCutoff
  exact Real.smoothTransition.contDiff.comp
    (((contDiff_const.mul contDiff_id).div_const η).sub contDiff_const)

private lemma normalCutoff_bounds (η r : ℝ) :
    0 ≤ normalCutoff η r ∧ normalCutoff η r ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma normalCutoff_eq_zero {η r : ℝ} (hη : 0 < η) (hr : -η / 2 ≤ r) :
    normalCutoff η r = 0 := by
  unfold normalCutoff
  rw [Real.smoothTransition.zero_iff_nonpos]
  have hle : -2 * r ≤ η := by linarith
  have hdiv : -2 * r / η ≤ 1 := (div_le_one hη).mpr hle
  linarith

private lemma normalCutoff_eq_one {η r : ℝ} (hη : 0 < η) (hr : r ≤ -η) :
    normalCutoff η r = 1 := by
  unfold normalCutoff
  apply Real.smoothTransition.one_of_one_le
  have hge : 2 * η ≤ -2 * r := by linarith
  have hdiv : 2 ≤ -2 * r / η := (le_div_iff₀ hη).mpr hge
  linarith

/-- Dominated `L²` convergence of `normalCutoff ((k+1)⁻¹) (ρ x) * h x` to `D.indicator h x`
for any `C^∞` compactly supported function `h` supported inside `closedBall p δ`. -/
private lemma tendsto_normalCutoff_l2 {n : ℕ} {D : Set (Cn n)} (hD_open : IsOpen D)
    {p : Cn n} {δ : ℝ} {ρ : Cn n → ℝ}
    (_hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_iff : ∀ x ∈ Metric.ball p (3 * δ / 2), x ∈ D ↔ ρ x < 0)
    (hδ : 0 < δ) {h : Cn n → ℂ} (hh : IsTestFn Set.univ h)
    (hh_supp : tsupport h ⊆ Metric.closedBall p δ)
    {θk : ℕ → Cn n → ℂ} (hθk : ∀ k, IsTestFn D (θk k))
    (hθk_eq : ∀ k x, θk k x = (normalCutoff (((k : ℝ) + 1)⁻¹) (ρ x) : ℂ) * h x) :
    Tendsto (fun k : ℕ => testFnToL2 (hθk k).1.continuous (hθk k).2.1)
      atTop (𝓝 (restrictFn D hD_open.measurableSet (testFnToL2 hh.1.continuous hh.2.1))) := by
  let fk : ℕ → L2Fn n := fun k => testFnToL2 (hθk k).1.continuous (hθk k).2.1
  let f0 : L2Fn n := restrictFn D hD_open.measurableSet (testFnToL2 hh.1.continuous hh.2.1)
  change Tendsto fk atTop (𝓝 f0)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hnorm_eq : ∀ k : ℕ,
      ‖fk k - f0‖ = Real.sqrt (∫ x, ‖θk k x - D.indicator h x‖ ^ 2) := by
    intro k
    have hsq := L2Fn.integral_norm_sq (fk k - f0)
    have hae : (∫ x, ‖((fk k - f0 : L2Fn n) : Cn n → ℂ) x‖ ^ 2) =
        ∫ x, ‖θk k x - D.indicator h x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (fk k) f0, coeFn_testFnToL2 (hθk k).1.continuous (hθk k).2.1,
        coeFn_restrictFn hD_open.measurableSet (testFnToL2 hh.1.continuous hh.2.1),
        coeFn_testFnToL2 hh.1.continuous hh.2.1] with x hsub h1 h2 h3
      rw [hsub, Pi.sub_apply, h1, h2]
      by_cases hxD : x ∈ D
      · simp [hxD, h3]
      · simp [hxD]
    rw [hae] at hsq
    rw [← Real.sqrt_sq (norm_nonneg (fk k - f0)), hsq]
  simp_rw [hnorm_eq]
  have hsqrt0 : (0 : ℝ) = Real.sqrt 0 := by simp
  rw [hsqrt0]
  refine (Real.continuous_sqrt.tendsto 0).comp ?_
  have hint0 : (0 : ℝ) = ∫ _ : Cn n, (0 : ℝ) := by simp
  rw [hint0]
  let bound : Cn n → ℝ := fun x => (2 * ‖h x‖) ^ 2
  refine tendsto_integral_of_dominated_convergence bound ?_ ?_ ?_ ?_
  · intro k
    have hm1 : AEStronglyMeasurable (θk k) volume := (hθk k).1.continuous.aestronglyMeasurable
    have hm2 : AEStronglyMeasurable (D.indicator h) volume :=
      hh.1.continuous.aestronglyMeasurable.indicator hD_open.measurableSet
    exact ((hm1.sub hm2).norm.pow 2)
  · have hb_cont : Continuous bound := ((continuous_const.mul hh.1.continuous.norm).pow 2)
    have hb_cs : HasCompactSupport bound := by
      refine HasCompactSupport.of_support_subset_isCompact hh.2.1 ?_
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnh
      have hz : h x = 0 := image_eq_zero_of_notMem_tsupport hnh
      simp [bound, hz] at hx
    exact hb_cont.integrable_of_hasCompactSupport hb_cs
  · intro k
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hθ_le : ‖θk k x‖ ≤ ‖h x‖ := by
      rw [hθk_eq k x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (normalCutoff_bounds _ _).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (normalCutoff_bounds _ _).2
    have hind_le : ‖D.indicator h x‖ ≤ ‖h x‖ := norm_indicator_le_norm_self h x
    have hsum_le : ‖θk k x - D.indicator h x‖ ≤ 2 * ‖h x‖ := by
      calc ‖θk k x - D.indicator h x‖ ≤ ‖θk k x‖ + ‖D.indicator h x‖ := norm_sub_le _ _
        _ ≤ ‖h x‖ + ‖h x‖ := add_le_add hθ_le hind_le
        _ = 2 * ‖h x‖ := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) hsum_le 2
  · refine ae_of_all _ fun x => ?_
    refine tendsto_const_nhds.congr' ?_
    by_cases hxh : x ∈ tsupport h
    · have hx_ball : x ∈ Metric.ball p (3 * δ / 2) :=
        Metric.closedBall_subset_ball (by linarith) (hh_supp hxh)
      by_cases hxD : x ∈ D
      · have hρ_neg : ρ x < 0 := (hρ_iff x hx_ball).mp hxD
        obtain ⟨N, hN⟩ := exists_nat_gt ((-ρ x)⁻¹)
        rw [Filter.EventuallyEq, Filter.eventually_atTop]
        refine ⟨N, fun k hk => ?_⟩
        have hk_pos : 0 < (-ρ x) := neg_pos.mpr hρ_neg
        have hinv_le : ((k : ℝ) + 1)⁻¹ ≤ -ρ x := by
          rw [inv_le_comm₀ (by positivity) hk_pos]
          have hNk : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
          linarith
        have hcut : normalCutoff (((k : ℝ) + 1)⁻¹) (ρ x) = 1 :=
          normalCutoff_eq_one (by positivity) (by linarith)
        simp [hθk_eq k x, hcut, hxD]
      · have hρ_nonneg : 0 ≤ ρ x := by
          by_contra hlt; push Not at hlt
          exact hxD ((hρ_iff x hx_ball).mpr hlt)
        refine Filter.Eventually.of_forall fun k => ?_
        have hcut : normalCutoff (((k : ℝ) + 1)⁻¹) (ρ x) = 0 :=
          normalCutoff_eq_zero (by positivity) (by linarith [inv_pos.mpr (by positivity : 0 < (k : ℝ) + 1)])
        simp [hθk_eq k x, hcut, hxD]
    · refine Filter.Eventually.of_forall fun k => ?_
      have hz : h x = 0 := image_eq_zero_of_notMem_tsupport hxh
      have hind0 : D.indicator h x = 0 := Set.indicator_apply_eq_zero.mpr fun _ => hz
      simp [hθk_eq k x, hz, hind0]

private lemma tendsto_l2Form {n q : ℕ} {α : Type*} {l : Filter α}
    {F : α → L2Form n q} {G : L2Form n q}
    (h : ∀ I : MultiIdx n q, Tendsto (fun a => (F a).ofLp I) l (𝓝 (G.ofLp I))) :
    Tendsto F l (𝓝 G) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : Tendsto (fun a => ∑ I : MultiIdx n q, ‖(F a).ofLp I - G.ofLp I‖ ^ 2) l (𝓝 0) := by
    have h0 : (0 : ℝ) = ∑ _ : MultiIdx n q, (0 : ℝ) := by simp
    rw [h0]
    refine tendsto_finsetSum Finset.univ fun I _ => ?_
    simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp (h I)).pow 2)
  have heq : ∀ a, ‖F a - G‖ = Real.sqrt (∑ I : MultiIdx n q, ‖(F a).ofLp I - G.ofLp I‖ ^ 2) := by
    intro a
    rw [← Real.sqrt_sq (norm_nonneg (F a - G)), L2Form.norm_sq_eq_sum]
    rfl
  simp_rw [heq]
  have hsqrt0 : (0 : ℝ) = Real.sqrt 0 := by simp
  rw [hsqrt0]
  exact (Real.continuous_sqrt.tendsto 0).comp hsq

/-- Given smooth compactly supported coefficients `u_cl : MultiIdx n 1 → Cn n → ℂ` supported in
`closedBall p δ` satisfying the pointwise complex-tangential identity
`∑_j ∂ρ/∂z_j(x) u_cl({j}, x) = 0` everywhere, the indicator restrictions to `D` of `u_cl`,
`classicalDbarCoeff u_cl`, and `classicalDbarStarCoeff u_cl` satisfy `IsDbar D`, `IsDbarStar D`,
`InV D`, and `Qform D`. -/
private theorem inV_restrict_of_tangential {n : ℕ} {D : Set (Cn n)} (hD_open : IsOpen D)
    {p : Cn n} {δ : ℝ} {ρ : Cn n → ℝ}
    (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_iff : ∀ x ∈ Metric.ball p (3 * δ / 2), x ∈ D ↔ ρ x < 0)
    (hδ : 0 < δ)
    (u_cl : MultiIdx n 1 → Cn n → ℂ)
    (hu_cd : ∀ I, ContDiff ℝ ∞ (u_cl I))
    (hu_supp : ∀ I, tsupport (u_cl I) ⊆ Metric.closedBall p δ)
    (htan : ∀ x : Cn n,
      ∑ j : Fin n, dPartial j (fun y => (ρ y : ℂ)) x * u_cl (singleIdx j) x = 0) :
    let hu_univ : ∀ I, IsTestFn Set.univ (u_cl I) := fun I =>
      ⟨hu_cd I, HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p δ)
        ((subset_tsupport _).trans (hu_supp I)), subset_univ _⟩
    let u_D : L2Form n 1 := restrictForm D hD_open.measurableSet (testFormToL2 u_cl hu_univ)
    let f_D : L2Form n 2 := restrictForm D hD_open.measurableSet
      (testFormToL2 (classicalDbarCoeff u_cl) (isTestFn_classicalDbarCoeff hu_univ))
    let g_D : L2Form n 0 := restrictForm D hD_open.measurableSet
      (testFormToL2 (classicalDbarStarCoeff u_cl) (isTestFn_classicalDbarStarCoeff hu_univ))
    IsDbar D u_D f_D ∧ IsDbarStar D u_D g_D ∧ InV D u_D ∧
      Qform D u_D = ‖f_D‖ ^ 2 + ‖g_D‖ ^ 2 := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  intro hu_univ u_D f_D g_D
  have hdbar : IsDbar D u_D f_D :=
    (isDbar_testForm u_cl hu_univ).restrict (subset_univ D) hD_open.measurableSet
  -- Approximate `(u_D, g_D)` by `normalCutoff ((k+1)⁻¹) ∘ ρ` test forms inside `D`.
  let uk_cl : ℕ → MultiIdx n 1 → Cn n → ℂ := fun k I x =>
    (normalCutoff (((k : ℝ) + 1)⁻¹) (ρ x) : ℂ) * u_cl I x
  have huk_test : ∀ k : ℕ, ∀ I, IsTestFn D (uk_cl k I) := by
    intro k I
    have hη : 0 < ((k : ℝ) + 1)⁻¹ := by positivity
    have hcd : ContDiff ℝ ∞ (uk_cl k I) :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_normalCutoff _)).comp hρ_cd).mul (hu_cd I)
    have hcs : HasCompactSupport (uk_cl k I) := (hu_univ I).2.1.mul_left
    refine ⟨hcd, hcs, fun x hx => ?_⟩
    have hx_u : x ∈ tsupport (u_cl I) := tsupport_mul_subset_right hx
    have hx_ball : x ∈ Metric.ball p (3 * δ / 2) :=
      Metric.closedBall_subset_ball (by linarith) (hu_supp I hx_u)
    refine (hρ_iff x hx_ball).mpr ?_
    by_contra hρ_ge
    push Not at hρ_ge
    have hlt_or_gt : -(((k : ℝ) + 1)⁻¹) / 2 < ρ x := by linarith
    have hnhds : {y : Cn n | -(((k : ℝ) + 1)⁻¹) / 2 < ρ y} ∈ 𝓝 x :=
      (isOpen_lt continuous_const hρ_cd.continuous).mem_nhds hlt_or_gt
    have hev0 : ∀ᶠ y in 𝓝 x, uk_cl k I y = 0 := by
      filter_upwards [hnhds] with y hy
      simp [uk_cl, normalCutoff_eq_zero hη (le_of_lt hy)]
    have hx_not : x ∉ tsupport (uk_cl k I) := by
      rw [notMem_tsupport_iff_eventuallyEq]
      exact hev0
    exact hx_not hx
  -- Because `∑_j ∂ρ/∂z_j u_cl({j}) = 0`, `classicalDbarStarCoeff (uk_cl k)` has NO cutoff derivative!
  have hgk_eq : ∀ (k : ℕ) (K : MultiIdx n 0) (x : Cn n),
      classicalDbarStarCoeff (uk_cl k) K x =
        (normalCutoff (((k : ℝ) + 1)⁻¹) (ρ x) : ℂ) * classicalDbarStarCoeff u_cl K x := by
    intro k K x
    unfold classicalDbarStarCoeff
    have hterm : ∀ j : Fin n,
        dPartial j (uk_cl k (singleIdx j)) x =
          ((deriv (normalCutoff (((k : ℝ) + 1)⁻¹)) (ρ x) : ℝ) : ℂ) *
            (dPartial j (fun y => (ρ y : ℂ)) x * u_cl (singleIdx j) x) +
          (normalCutoff (((k : ℝ) + 1)⁻¹) (ρ x) : ℂ) * dPartial j (u_cl (singleIdx j)) x := by
      intro j
      have hd1 : DifferentiableAt ℝ (fun y => (normalCutoff (((k : ℝ) + 1)⁻¹) (ρ y) : ℂ)) x :=
        (((Complex.ofRealCLM.contDiff.comp (contDiff_normalCutoff _)).comp hρ_cd).differentiable
          (by simp)) x
      have hd2 : DifferentiableAt ℝ (u_cl (singleIdx j)) x :=
        (hu_cd (singleIdx j)).differentiable (by simp) x
      rw [show uk_cl k (singleIdx j) =
        fun y => (normalCutoff (((k : ℝ) + 1)⁻¹) (ρ y) : ℂ) * u_cl (singleIdx j) y from rfl,
        dPartial_mul j hd1 hd2,
        dPartial_ofReal_comp j ((contDiff_normalCutoff _).differentiable (by simp) (ρ x))
          (hρ_cd.differentiable (by simp) x)]
      ring
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, htan x, mul_zero, zero_add,
      mul_neg]
  have hdbarStar : IsDbarStar D u_D g_D := by
    have hseq : ∀ k : ℕ,
        IsDbarStar D (testFormToL2 (uk_cl k) (huk_test k))
          (testFormToL2 (classicalDbarStarCoeff (uk_cl k))
            (isTestFn_classicalDbarStarCoeff (huk_test k))) :=
      fun k => isDbarStar_testForm_deg1 (uk_cl k) (huk_test k)
    have hu_lim : Tendsto (fun k : ℕ => testFormToL2 (uk_cl k) (huk_test k)) atTop (𝓝 u_D) :=
      tendsto_l2Form fun I =>
        tendsto_normalCutoff_l2 hD_open hρ_cd hρ_iff hδ (hu_univ I) (hu_supp I)
          (fun k => huk_test k I) (fun _ _ => rfl)
    have hg_supp : ∀ K, tsupport (classicalDbarStarCoeff u_cl K) ⊆ Metric.closedBall p δ := by
      intro K
      refine closure_minimal ?_ Metric.isClosed_closedBall
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      have hz : ∀ j : Fin n, dPartial j (u_cl (singleIdx j)) x = 0 := by
        intro j
        have hnot_j : x ∉ tsupport (dPartial j (u_cl (singleIdx j))) :=
          fun hm => hnot (hu_supp (singleIdx j) (tsupport_dPartial_subset j _ hm))
        exact image_eq_zero_of_notMem_tsupport hnot_j
      exact hx (by simp [classicalDbarStarCoeff, hz])
    have hg_lim : Tendsto (fun k : ℕ =>
        testFormToL2 (classicalDbarStarCoeff (uk_cl k))
          (isTestFn_classicalDbarStarCoeff (huk_test k))) atTop (𝓝 g_D) :=
      tendsto_l2Form fun K =>
        tendsto_normalCutoff_l2 hD_open hρ_cd hρ_iff hδ
          (isTestFn_classicalDbarStarCoeff hu_univ K) (hg_supp K)
          (fun k => isTestFn_classicalDbarStarCoeff (huk_test k) K) (fun k x => hgk_eq k K x)
    exact (isClosed_isDbarStar D 0).mem_of_tendsto (hu_lim.prodMk_nhds hg_lim)
      (Eventually.of_forall hseq)
  have hinV : InV D u_D :=
    ⟨supportedIn_restrictForm hD_open.measurableSet _, ⟨f_D, hdbar⟩, ⟨g_D, hdbarStar⟩⟩
  exact ⟨hdbar, hdbarStar, hinV, Qform_eq hD_open hdbar hdbarStar⟩

private lemma norm_sq_restrictForm_testFormToL2 {n q : ℕ} {D : Set (Cn n)}
    (hD : MeasurableSet D) (v : MultiIdx n q → Cn n → ℂ)
    (hv : ∀ I, IsTestFn Set.univ (v I)) :
    ‖restrictForm D hD (testFormToL2 v hv)‖ ^ 2 =
      ∫ x in D, ∑ I : MultiIdx n q, ‖v I x‖ ^ 2 := by
  let w : L2Form n q := restrictForm D hD (testFormToL2 v hv)
  rw [← (supportedIn_restrictForm hD (testFormToL2 v hv)).setIntegral_sum_norm_sq hD]
  refine integral_congr_ae ?_
  have hall : ∀ᵐ x ∂(volume.restrict D), ∀ I : MultiIdx n q,
      ((w.ofLp I : L2Fn n) : Cn n → ℂ) x = v I x := by
    refine Filter.eventually_all.mpr fun I => ?_
    rw [show w.ofLp I = restrictFn D hD (testFnToL2 (hv I).1.continuous (hv I).2.1) from rfl]
    filter_upwards [ae_restrict_of_ae (coeFn_restrictFn hD _),
      ae_restrict_of_ae (coeFn_testFnToL2 (hv I).1.continuous (hv I).2.1),
      ae_restrict_mem hD] with x hx1 hx2 hxD
    rw [hx1, Set.indicator_of_mem hxD, hx2]
  filter_upwards [hall] with x hx
  exact Finset.sum_congr rfl fun I _ => by rw [hx I]

/-! ### Part 3: Exponential majorant integrals and Gagliardo difference lower bound -/

private lemma norm_sub_sq_eq_sum_coordMeasEquiv {n : ℕ} (p : Cn n)
    (b : OrthonormalBasis (Fin (2 * n)) ℝ (Cn n)) (x : Cn n) :
    ‖x - p‖ ^ 2 = ∑ i : Fin (2 * n), (coordMeasEquiv p b x i) ^ 2 := by
  have hiso : ‖x - p‖ = ‖b.repr (x - p)‖ := (b.repr.norm_map (x - p)).symm
  rw [hiso, PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ‖coordMeasEquiv p b x i‖ ^ 2 = (coordMeasEquiv p b x i) ^ 2
  rw [Real.norm_eq_abs, sq_abs]

private lemma volume_preimage_coordIcc {n : ℕ} (p : Cn n)
    (b : OrthonormalBasis (Fin (2 * n)) ℝ (Cn n))
    (lo hi : Fin (2 * n) → ℝ) (hle : ∀ i, lo i ≤ hi i) :
    volume ((coordMeasEquiv p b) ⁻¹' (Set.pi Set.univ fun i => Set.Icc (lo i) (hi i))) =
      ENNReal.ofReal (∏ i : Fin (2 * n), (hi i - lo i)) := by
  let S : Set (Fin (2 * n) → ℝ) := Set.pi Set.univ fun i => Set.Icc (lo i) (hi i)
  have hs : MeasurableSet S := MeasurableSet.univ_pi fun i => measurableSet_Icc
  have hpre : volume ((coordMeasEquiv p b) ⁻¹' S) = (volume : Measure (Fin (2 * n) → ℝ)) S := by
    rw [← (measurePreserving_coordMeasEquiv p b).map_eq,
      Measure.map_apply (coordMeasEquiv p b).measurable hs]
  rw [hpre]
  change Measure.pi (fun _ : Fin (2 * n) => (volume : Measure ℝ))
    (Set.pi Set.univ fun i => Set.Icc (lo i) (hi i)) = _
  rw [Measure.pi_pi]
  simp_rw [Real.volume_Icc]
  rw [ENNReal.ofReal_prod_of_nonneg (fun i _ => sub_nonneg.mpr (hle i))]

private lemma integrable_and_integral_exp_one_sub_mul_abs {a : ℝ} (ha : 0 < a) :
    Integrable (fun u : ℝ => Real.exp (1 - a * |u|)) volume ∧
      (∫ u : ℝ, Real.exp (1 - a * |u|)) = 2 * Real.exp 1 / a := by
  have hi1 : IntegrableOn (fun u : ℝ => Real.exp (1 - a * |u|)) (Set.Iic 0) volume := by
    refine IntegrableOn.congr_fun ((integrableOn_exp_mul_Iic ha 0).const_mul (Real.exp 1))
      (fun u hu => ?_) measurableSet_Iic
    rw [abs_of_nonpos (mem_Iic.mp hu), ← Real.exp_add]
    congr 1; ring
  have hi2 : IntegrableOn (fun u : ℝ => Real.exp (1 - a * |u|)) (Set.Ioi 0) volume := by
    refine IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).const_mul (Real.exp 1))
      (fun u hu => ?_) measurableSet_Ioi
    rw [abs_of_pos (mem_Ioi.mp hu), ← Real.exp_add]
    congr 1; ring
  have hunion : Set.Iic (0 : ℝ) ∪ Set.Ioi 0 = Set.univ := by
    ext u; simp
  have hdisj : Disjoint (Set.Iic (0 : ℝ)) (Set.Ioi 0) :=
    Set.disjoint_left.mpr fun _ hu1 hu2 =>
      not_lt_of_ge (Set.mem_Iic.mp hu1) (Set.mem_Ioi.mp hu2)
  have hint : Integrable (fun u : ℝ => Real.exp (1 - a * |u|)) volume := by
    rw [← integrableOn_univ, ← hunion]
    exact hi1.union hi2
  refine ⟨hint, ?_⟩
  rw [← setIntegral_univ, ← hunion, setIntegral_union hdisj measurableSet_Ioi hi1 hi2]
  have h1 : (∫ u : ℝ in Set.Iic 0, Real.exp (1 - a * |u|)) = Real.exp 1 / a := by
    have heq : EqOn (fun u : ℝ => Real.exp (1 - a * |u|))
        (fun u : ℝ => Real.exp 1 * Real.exp (a * u)) (Set.Iic 0) := fun u hu => by
      dsimp only
      rw [abs_of_nonpos (mem_Iic.mp hu), ← Real.exp_add]
      congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Iic heq, integral_const_mul,
      integral_exp_mul_Iic ha 0]
    simp only [mul_zero, Real.exp_zero]
    ring
  have h2 : (∫ u : ℝ in Set.Ioi 0, Real.exp (1 - a * |u|)) = Real.exp 1 / a := by
    have heq : EqOn (fun u : ℝ => Real.exp (1 - a * |u|))
        (fun u : ℝ => Real.exp 1 * Real.exp ((-a) * u)) (Set.Ioi 0) := fun u hu => by
      dsimp only
      rw [abs_of_pos (mem_Ioi.mp hu), ← Real.exp_add]
      congr 1; ring
    rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul,
      integral_exp_mul_Ioi (neg_lt_zero.mpr ha) 0]
    have hne : a ≠ 0 := ha.ne'
    simp only [mul_zero, Real.exp_zero]
    field_simp
  rw [h1, h2]
  ring

private lemma outer_ball_exp_integrals {n : ℕ} (hn : 2 ≤ n) {D : Set (Cn n)}
    (hD_open : IsOpen D) {p ν : Cn n} {R : ℝ} (hR : 0 < R) (hν : ‖ν‖ = 1)
    (houter : ∀ x ∈ D, (⟪ν, x - p⟫_ℂ).re ≤ -(2 * R)⁻¹ * ‖x - p‖ ^ 2) :
    ∃ C_int : ℝ, 0 < C_int ∧ ∀ {t : ℝ}, 0 < t →
      IntegrableOn (fun x => ‖holoExp p ν t x‖ ^ 2) D volume ∧
      IntegrableOn (fun x => ‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2) D volume ∧
      (∫ x in D, ‖holoExp p ν t x‖ ^ 2) ≤ C_int * (t * (Real.sqrt t) ^ (2 * n - 1)) ∧
      (∫ x in D, ‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2) ≤
        4 * R * C_int * (t ^ 2 * (Real.sqrt t) ^ (2 * n - 1)) := by
  obtain ⟨b, hb0, _⟩ := exists_real_onb hn hν
  let idx0 : Fin (2 * n) := ⟨0, by omega⟩
  have hb0' : b idx0 = ν := hb0
  let C_int : ℝ := (2 * Real.exp 1) * (2 * Real.exp 1 * Real.sqrt (4 * R)) ^ (2 * n - 1)
  have hC_int_pos : 0 < C_int := by positivity
  refine ⟨C_int, hC_int_pos, fun {t} ht => ?_⟩
  let a : Fin (2 * n) → ℝ := fun i => if i = idx0 then t⁻¹ else (Real.sqrt (4 * R * t))⁻¹
  have ha_pos : ∀ i : Fin (2 * n), 0 < a i := by
    intro i
    by_cases hi : i = idx0 <;> simp [a, hi] <;> positivity
  let majCoord : (Fin (2 * n) → ℝ) → ℝ := fun ξ => ∏ i : Fin (2 * n), Real.exp (1 - a i * |ξ i|)
  let Maj : Cn n → ℝ := fun x => majCoord (coordMeasEquiv p b x)
  have hMaj_nn : ∀ x : Cn n, 0 ≤ Maj x :=
    fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hcoord_int : Integrable majCoord volume :=
    Integrable.fintype_prod fun i => (integrable_and_integral_exp_one_sub_mul_abs (ha_pos i)).1
  have hMaj_int : Integrable Maj volume :=
    ((measurePreserving_coordMeasEquiv p b).integrable_comp_emb
      (coordMeasEquiv p b).measurableEmbedding).mpr hcoord_int
  have hMaj_eval : (∫ x : Cn n, Maj x) = C_int * (t * (Real.sqrt t) ^ (2 * n - 1)) := by
    have hcomp : (∫ x : Cn n, Maj x) = ∫ ξ : Fin (2 * n) → ℝ, majCoord ξ :=
      (measurePreserving_coordMeasEquiv p b).integral_comp' majCoord
    rw [hcomp]
    dsimp only [majCoord]
    rw [integral_fintype_prod_volume_eq_prod (f := fun i u => Real.exp (1 - a i * |u|))]
    have h1d : ∀ i : Fin (2 * n),
        (∫ u : ℝ, Real.exp (1 - a i * |u|)) = 2 * Real.exp 1 / a i :=
      fun i => (integrable_and_integral_exp_one_sub_mul_abs (ha_pos i)).2
    simp_rw [h1d]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx0)]
    have h0_val : 2 * Real.exp 1 / a idx0 = 2 * Real.exp 1 * t := by
      simp [a, div_inv_eq_mul]
    have herase_val : (∏ i ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx0,
        (2 * Real.exp 1 / a i)) =
        (2 * Real.exp 1 * Real.sqrt (4 * R)) ^ (2 * n - 1) * (Real.sqrt t) ^ (2 * n - 1) := by
      have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx0,
          2 * Real.exp 1 / a i = (2 * Real.exp 1 * Real.sqrt (4 * R)) * Real.sqrt t := by
        intro i hi
        have hne : i ≠ idx0 := Finset.ne_of_mem_erase hi
        simp only [a, hne, ↓reduceIte, div_inv_eq_mul]
        rw [Real.sqrt_mul (by positivity : 0 ≤ 4 * R) t]
        ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ idx0), Finset.card_univ, Fintype.card_fin,
        mul_pow]
    rw [h0_val, herase_val]
    dsimp [C_int]
    ring
  have hpt : ∀ x ∈ D,
      ‖holoExp p ν t x‖ ^ 2 ≤ Maj x ∧
      ‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2 ≤ 4 * R * t * Maj x := by
    intro x hxD
    let ξ : Fin (2 * n) → ℝ := coordMeasEquiv p b x
    have hξ0 : ξ idx0 = (⟪ν, x - p⟫_ℂ).re := by
      dsimp [ξ]
      rw [coordMeasEquiv_apply, hb0', real_inner_cn]
    have hξ0_upper : ξ idx0 ≤ -(2 * R)⁻¹ * ‖x - p‖ ^ 2 := by
      rw [hξ0]
      exact houter x hxD
    have hξ0_nonpos : ξ idx0 ≤ 0 :=
      hξ0_upper.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (sq_nonneg _))
    have habs0 : |ξ idx0| = -ξ idx0 := abs_of_nonpos hξ0_nonpos
    have hsum_sq : (∑ i ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx0, (ξ i) ^ 2) ≤
        ‖x - p‖ ^ 2 := by
      rw [norm_sub_sq_eq_sum_coordMeasEquiv p b x,
        ← Finset.add_sum_erase Finset.univ (fun i => (ξ i) ^ 2) (Finset.mem_univ idx0)]
      linarith [sq_nonneg (ξ idx0)]
    have hexp_le : 2 * ((⟪ν, x - p⟫_ℂ).re / t) + (4 * R * t)⁻¹ * ‖x - p‖ ^ 2 ≤
        ∑ i : Fin (2 * n), (1 - a i * |ξ i|) := by
      rw [← hξ0,
        ← Finset.add_sum_erase Finset.univ (fun i => 1 - a i * |ξ i|) (Finset.mem_univ idx0)]
      have h_lhs1 : 2 * (ξ idx0 / t) + (4 * R * t)⁻¹ * ‖x - p‖ ^ 2 ≤
          (1 - a idx0 * |ξ idx0|) - (4 * R * t)⁻¹ * ‖x - p‖ ^ 2 := by
        have hstep1 : t⁻¹ * ξ idx0 ≤ -t⁻¹ * |ξ idx0| := by
          rw [habs0]; ring_nf; exact le_rfl
        have hstep2 : t⁻¹ * ξ idx0 ≤ -(2 * R * t)⁻¹ * ‖x - p‖ ^ 2 := by
          have hm := mul_le_mul_of_nonneg_left hξ0_upper (inv_nonneg.mpr ht.le)
          have hcoef : t⁻¹ * (-(2 * R)⁻¹ * ‖x - p‖ ^ 2) = -(2 * R * t)⁻¹ * ‖x - p‖ ^ 2 := by
            have hR0 : R ≠ 0 := hR.ne'
            have ht0 : t ≠ 0 := ht.ne'
            field_simp
          linarith
        have hcoef2 : -(2 * R * t)⁻¹ * ‖x - p‖ ^ 2 + (4 * R * t)⁻¹ * ‖x - p‖ ^ 2 =
            -(4 * R * t)⁻¹ * ‖x - p‖ ^ 2 := by
          have hR0 : R ≠ 0 := hR.ne'
          have ht0 : t ≠ 0 := ht.ne'
          field_simp
          ring
        have ha0 : a idx0 = t⁻¹ := by simp [a]
        rw [ha0, show 2 * (ξ idx0 / t) = t⁻¹ * ξ idx0 + t⁻¹ * ξ idx0 by ring]
        linarith
      have h_rhs2 : -(4 * R * t)⁻¹ * ‖x - p‖ ^ 2 ≤
          ∑ i ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx0, (1 - a i * |ξ i|) := by
        have h1 : -(4 * R * t)⁻¹ * ‖x - p‖ ^ 2 ≤
            -(4 * R * t)⁻¹ * ∑ i ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx0, (ξ i) ^ 2 := by
          have hpos : 0 ≤ (4 * R * t)⁻¹ := by positivity
          nlinarith
        rw [Finset.mul_sum] at h1
        refine h1.trans (Finset.sum_le_sum fun i hi => ?_)
        have hne : i ≠ idx0 := Finset.ne_of_mem_erase hi
        have hai : a i = (Real.sqrt (4 * R * t))⁻¹ := by simp [a, hne]
        rw [hai]
        let u : ℝ := (Real.sqrt (4 * R * t))⁻¹ * |ξ i|
        have hu_sq : u ^ 2 = (4 * R * t)⁻¹ * (ξ i) ^ 2 := by
          dsimp [u]
          rw [mul_pow, sq_abs, inv_pow, Real.sq_sqrt (by positivity)]
        have hquad : -(u ^ 2) ≤ 1 - u := by nlinarith [sq_nonneg (u - 1 / 2)]
        linarith
      linarith
    have hE_sq : ‖holoExp p ν t x‖ ^ 2 = Real.exp (2 * ((⟪ν, x - p⟫_ℂ).re / t)) := by
      rw [norm_holoExp, ← Real.exp_nat_mul]
      norm_num
    let y : ℝ := (4 * R * t)⁻¹ * ‖x - p‖ ^ 2
    have hy_nn : 0 ≤ y := by positivity
    have hprod_le : ‖holoExp p ν t x‖ ^ 2 * Real.exp y ≤ Maj x := by
      rw [hE_sq, ← Real.exp_add]
      calc Real.exp (2 * ((⟪ν, x - p⟫_ℂ).re / t) + y)
          ≤ Real.exp (∑ i : Fin (2 * n), (1 - a i * |ξ i|)) := Real.exp_le_exp.mpr hexp_le
        _ = Maj x := by rw [Real.exp_sum]
    refine ⟨?_, ?_⟩
    · have h1 : 1 ≤ Real.exp y := Real.one_le_exp hy_nn
      calc ‖holoExp p ν t x‖ ^ 2
          ≤ ‖holoExp p ν t x‖ ^ 2 * Real.exp y :=
            le_mul_of_one_le_right (sq_nonneg _) h1
        _ ≤ Maj x := hprod_le
    · have hy_le : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      have hmul_y : ‖holoExp p ν t x‖ ^ 2 * y ≤ Maj x :=
        (mul_le_mul_of_nonneg_left hy_le (sq_nonneg _)).trans hprod_le
      have hid : ‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2 =
          (4 * R * t) * (‖holoExp p ν t x‖ ^ 2 * y) := by
        dsimp [y]
        have hR0 : R ≠ 0 := hR.ne'
        have ht0 : t ≠ 0 := ht.ne'
        field_simp
      rw [hid]
      exact mul_le_mul_of_nonneg_left hmul_y (by positivity)
  have hf1_cont : Continuous (fun x : Cn n => ‖holoExp p ν t x‖ ^ 2) :=
    ((contDiff_holoExp p ν t).continuous.norm).pow 2
  have hf2_cont : Continuous (fun x : Cn n => ‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2) :=
    ((continuous_id.sub continuous_const).norm.pow 2).mul hf1_cont
  have hf1_intD : IntegrableOn (fun x => ‖holoExp p ν t x‖ ^ 2) D volume := by
    refine hMaj_int.integrableOn.mono'
      (hf1_cont.continuousOn.aestronglyMeasurable hD_open.measurableSet) ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hxD
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (hpt x hxD).1
  have hf2_intD : IntegrableOn (fun x => ‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2) D volume := by
    refine (hMaj_int.integrableOn.const_mul (4 * R * t)).mono'
      (hf2_cont.continuousOn.aestronglyMeasurable hD_open.measurableSet) ?_
    filter_upwards [ae_restrict_mem hD_open.measurableSet] with x hxD
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact (hpt x hxD).2
  have hMaj_set_le : (∫ x in D, Maj x) ≤ ∫ x, Maj x := by
    rw [← integral_add_compl hD_open.measurableSet hMaj_int]
    exact le_add_of_nonneg_right (integral_nonneg hMaj_nn)
  refine ⟨hf1_intD, hf2_intD, ?_, ?_⟩
  · calc (∫ x in D, ‖holoExp p ν t x‖ ^ 2)
        ≤ ∫ x in D, Maj x :=
          setIntegral_mono_on hf1_intD hMaj_int.integrableOn hD_open.measurableSet
            fun x hxD => (hpt x hxD).1
      _ ≤ ∫ x, Maj x := hMaj_set_le
      _ = C_int * (t * (Real.sqrt t) ^ (2 * n - 1)) := hMaj_eval
  · calc (∫ x in D, ‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2)
        ≤ ∫ x in D, 4 * R * t * Maj x :=
          setIntegral_mono_on hf2_intD (hMaj_int.integrableOn.const_mul (4 * R * t))
            hD_open.measurableSet fun x hxD => (hpt x hxD).2
      _ = 4 * R * t * ∫ x in D, Maj x := integral_const_mul _ _
      _ ≤ 4 * R * t * ∫ x, Maj x :=
          mul_le_mul_of_nonneg_left hMaj_set_le (by positivity)
      _ = 4 * R * C_int * (t ^ 2 * (Real.sqrt t) ^ (2 * n - 1)) := by
          rw [hMaj_eval]; ring

private lemma norm_exp_sub_one_ge {z : ℂ} (hre : -1 / 2 ≤ z.re)
    (him0 : 0 ≤ z.im) (him1 : z.im ≤ 1 / 2) :
    z.im / 4 ≤ ‖Complex.exp z - 1‖ := by
  have hcos : ∀ s ∈ Icc (0 : ℝ) z.im, ‖1 - Real.cos s‖ ≤ 1 / 2 := by
    intro s hs
    have hd : ∀ u ∈ Icc (0 : ℝ) s, HasDerivWithinAt Real.cos (-Real.sin u) (Icc 0 s) u :=
      fun u _ => (Real.hasDerivAt_cos u).hasDerivWithinAt
    have hb : ∀ u ∈ Icc (0 : ℝ) s, ‖-Real.sin u‖ ≤ (1 : ℝ) := fun u _ => by
      rw [norm_neg, Real.norm_eq_abs]
      exact Real.abs_sin_le_one u
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc 0 s)
      (left_mem_Icc.mpr hs.1) (right_mem_Icc.mpr hs.1)
    rw [Real.cos_zero, sub_zero, Real.norm_of_nonneg hs.1, one_mul, norm_sub_rev] at hm
    exact hm.trans (hs.2.trans him1)
  have hsin : z.im / 2 ≤ Real.sin z.im := by
    have hd : ∀ s ∈ Icc (0 : ℝ) z.im,
        HasDerivWithinAt (fun u => u - Real.sin u) (1 - Real.cos s) (Icc 0 z.im) s :=
      fun s _ => ((hasDerivAt_id s).sub (Real.hasDerivAt_sin s)).hasDerivWithinAt
    have hm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hcos (convex_Icc 0 z.im)
      (left_mem_Icc.mpr him0) (right_mem_Icc.mpr him0)
    simp only [Real.sin_zero, sub_zero, Real.norm_of_nonneg him0] at hm
    have hle : z.im - Real.sin z.im ≤ ‖z.im - Real.sin z.im‖ := by
      rw [Real.norm_eq_abs]; exact le_abs_self _
    linarith
  have hexp : 1 / 2 ≤ Real.exp z.re := by linarith [Real.add_one_le_exp z.re]
  have him_eq : (Complex.exp z - 1).im = Real.exp z.re * Real.sin z.im := by
    rw [Complex.sub_im, Complex.one_im, sub_zero, Complex.exp_im]
  calc z.im / 4 = (1 / 2) * (z.im / 2) := by ring
    _ ≤ Real.exp z.re * Real.sin z.im :=
        mul_le_mul hexp hsin (by positivity) (Real.exp_pos _).le
    _ = (Complex.exp z - 1).im := him_eq.symm
    _ ≤ |(Complex.exp z - 1).im| := le_abs_self _
    _ ≤ ‖Complex.exp z - 1‖ := Complex.abs_im_le_norm _

private lemma gagliardo_box_lower_bound {n : ℕ} {D X H : Set (Cn n)}
    (hD : MeasurableSet D) (hX : MeasurableSet X) (hH : MeasurableSet H)
    {σ r_diff h_max : ℝ} (hσ : 0 ≤ 2 * (n : ℝ) + 2 * σ)
    (hr_nn : 0 ≤ r_diff) (hh_max : 0 < h_max)
    {w : Cn n → ℂ} {V : L2Fn n}
    (hV_ae : (V : Cn n → ℂ) =ᵐ[volume.restrict D] w)
    (hXD : X ⊆ D) (hXHD : ∀ x ∈ X, ∀ h ∈ H, x + h ∈ D)
    (hH_norm : ∀ h ∈ H, 0 < ‖h‖ ∧ ‖h‖ ≤ h_max)
    (hdiff : ∀ x ∈ X, ∀ h ∈ H, r_diff ≤ ‖w (x + h) - w x‖) :
    (ENNReal.ofReal (r_diff ^ 2 * h_max ^ (-(2 * (n : ℝ) + 2 * σ))) * volume X) * volume H ≤
      gagliardoSeminormSqFn σ V := by
  set c0 : ℝ≥0∞ := ENNReal.ofReal (r_diff ^ 2 * h_max ^ (-(2 * (n : ℝ) + 2 * σ)))
  have h_ind : D.indicator (V : Cn n → ℂ) =ᵐ[volume] D.indicator w := by
    filter_upwards [(ae_restrict_iff' hD).mp hV_ae] with x hx
    by_cases hxD : x ∈ D
    · simp [hxD, hx hxD]
    · simp [hxD]
  have h_inner : ∀ h ∈ H,
      c0 * volume X ≤ ∫⁻ x : Cn n,
        ‖((V : L2Fn n) : Cn n → ℂ) (x + h) - ((V : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * σ))) := by
    intro h hh
    have h_shift : (fun x : Cn n => D.indicator (V : Cn n → ℂ) (x + h)) =ᵐ[volume]
        (fun x : Cn n => D.indicator w (x + h)) :=
      (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp h_ind
    have hae_X : ∀ᵐ x ∂(volume.restrict X),
        c0 ≤ ‖((V : L2Fn n) : Cn n → ℂ) (x + h) - ((V : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * σ))) := by
      filter_upwards [ae_restrict_of_ae h_ind, ae_restrict_of_ae h_shift,
        ae_restrict_mem hX] with x hx0 hx1 hxX
      have hxD : x ∈ D := hXD hxX
      have hxhD : x + h ∈ D := hXHD x hxX h hh
      have hVx : ((V : L2Fn n) : Cn n → ℂ) x = w x := by
        simpa [hxD] using hx0
      have hVxh : ((V : L2Fn n) : Cn n → ℂ) (x + h) = w (x + h) := by
        simpa [hxhD] using hx1
      rw [hVx, hVxh]
      have h_enorm : ‖w (x + h) - w x‖ₑ ^ 2 = ENNReal.ofReal (‖w (x + h) - w x‖ ^ 2) := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [h_enorm, ← ENNReal.ofReal_mul (sq_nonneg _)]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : r_diff ^ 2 ≤ ‖w (x + h) - w x‖ ^ 2 :=
        pow_le_pow_left₀ hr_nn (hdiff x hxX h hh) 2
      have h2 : h_max ^ (-(2 * (n : ℝ) + 2 * σ)) ≤ ‖h‖ ^ (-(2 * (n : ℝ) + 2 * σ)) := by
        rw [Real.rpow_neg hh_max.le, Real.rpow_neg (norm_nonneg h)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (hH_norm h hh).1 _)
          (Real.rpow_le_rpow (norm_nonneg h) (hH_norm h hh).2 hσ)
      exact mul_le_mul h1 h2 (Real.rpow_nonneg hh_max.le _) (sq_nonneg _)
    calc c0 * volume X
        = ∫⁻ _ in X, c0 := by rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in X,
            ‖((V : L2Fn n) : Cn n → ℂ) (x + h) - ((V : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
              ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * σ))) := lintegral_mono_ae hae_X
      _ ≤ ∫⁻ x : Cn n,
            ‖((V : L2Fn n) : Cn n → ℂ) (x + h) - ((V : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
              ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * σ))) := setLIntegral_le_lintegral X _
  unfold gagliardoSeminormSqFn
  calc (c0 * volume X) * volume H
      = ∫⁻ _ in H, (c0 * volume X) := by rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ h in H, ∫⁻ x : Cn n,
          ‖((V : L2Fn n) : Cn n → ℂ) (x + h) - ((V : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
            ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * σ))) := by
        refine lintegral_mono_ae ?_
        filter_upwards [ae_restrict_mem hH] with h hh
        exact h_inner h hh
    _ ≤ ∫⁻ h : Cn n, ∫⁻ x : Cn n,
          ‖((V : L2Fn n) : Cn n → ℂ) (x + h) - ((V : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
            ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * σ))) := setLIntegral_le_lintegral H _

/-! ### Part 4: Oscillating tangential `(0,1)`-form family and upper/lower bounds -/

private noncomputable def oscBump {n : ℕ} (p : Cn n) (δ : ℝ) (hδ : 0 < δ) : ContDiffBump p :=
  ⟨δ / 2, 3 * δ / 4, by positivity, by linarith⟩

private lemma oscBump_zero_outside {n : ℕ} (p : Cn n) {δ : ℝ} (hδ : 0 < δ)
    {x : Cn n} (hx : x ∉ Metric.closedBall p δ) :
    (oscBump p δ hδ : Cn n → ℝ) x = 0 := by
  rw [Metric.mem_closedBall, not_le] at hx
  exact (oscBump p δ hδ).zero_of_le_dist (by dsimp [oscBump]; linarith)

private noncomputable def oscAmp {n : ℕ} (p : Cn n) (δ : ℝ) (hδ : 0 < δ)
    (ρ : Cn n → ℝ) (k₀ k₁ : Fin n) (I : MultiIdx n 1) (x : Cn n) : ℂ :=
  if k₁ ∈ I.1 then (oscBump p δ hδ x : ℂ) * dPartial k₀ (fun y => (ρ y : ℂ)) x
  else if k₀ ∈ I.1 then -((oscBump p δ hδ x : ℂ) * dPartial k₁ (fun y => (ρ y : ℂ)) x)
  else 0

private lemma contDiff_oscAmp {n : ℕ} (p : Cn n) {δ : ℝ} (hδ : 0 < δ)
    {ρ : Cn n → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (k₀ k₁ : Fin n) (I : MultiIdx n 1) :
    ContDiff ℝ ∞ (oscAmp p δ hδ ρ k₀ k₁ I) := by
  have hρC_cd : ContDiff ℝ ∞ (fun y : Cn n => (ρ y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hρ_cd
  have hχC_cd : ContDiff ℝ ∞ (fun x : Cn n => (oscBump p δ hδ x : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (oscBump p δ hδ).contDiff
  by_cases h1 : k₁ ∈ I.1
  · have heq : oscAmp p δ hδ ρ k₀ k₁ I =
        fun x => (oscBump p δ hδ x : ℂ) * dPartial k₀ (fun y => (ρ y : ℂ)) x := by
      ext x; simp [oscAmp, h1]
    rw [heq]
    exact hχC_cd.mul (contDiff_dPartial hρC_cd (by simp) k₀)
  · by_cases h0 : k₀ ∈ I.1
    · have heq : oscAmp p δ hδ ρ k₀ k₁ I =
          fun x => -((oscBump p δ hδ x : ℂ) * dPartial k₁ (fun y => (ρ y : ℂ)) x) := by
        ext x; simp [oscAmp, h1, h0]
      rw [heq]
      exact (hχC_cd.mul (contDiff_dPartial hρC_cd (by simp) k₁)).neg
    · have heq : oscAmp p δ hδ ρ k₀ k₁ I = 0 := by ext x; simp [oscAmp, h1, h0]
      rw [heq]
      exact contDiff_const

private lemma tsupport_oscAmp_subset {n : ℕ} (p : Cn n) {δ : ℝ} (hδ : 0 < δ)
    (ρ : Cn n → ℝ) (k₀ k₁ : Fin n) (I : MultiIdx n 1) :
    tsupport (oscAmp p δ hδ ρ k₀ k₁ I) ⊆ Metric.closedBall p δ := by
  refine closure_minimal ?_ Metric.isClosed_closedBall
  intro x hx
  rw [Function.mem_support] at hx
  by_contra hnot
  exact hx (by simp [oscAmp, oscBump_zero_outside p hδ hnot])

private lemma isTestFn_oscAmp {n : ℕ} (p : Cn n) {δ : ℝ} (hδ : 0 < δ)
    {ρ : Cn n → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (k₀ k₁ : Fin n) (I : MultiIdx n 1) :
    IsTestFn Set.univ (oscAmp p δ hδ ρ k₀ k₁ I) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  exact ⟨contDiff_oscAmp p hδ hρ_cd k₀ k₁ I,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p δ)
      ((subset_tsupport _).trans (tsupport_oscAmp_subset p hδ ρ k₀ k₁ I)),
    subset_univ _⟩

private lemma oscAmp_singleIdx_k₁ {n : ℕ} (p : Cn n) {δ : ℝ} (hδ : 0 < δ)
    (ρ : Cn n → ℝ) (k₀ k₁ : Fin n) :
    oscAmp p δ hδ ρ k₀ k₁ (singleIdx k₁) =
      fun x => (oscBump p δ hδ x : ℂ) * dPartial k₀ (fun y => (ρ y : ℂ)) x := by
  ext x; simp [oscAmp, singleIdx]

private lemma oscAmp_singleIdx_k₀ {n : ℕ} (p : Cn n) {δ : ℝ} (hδ : 0 < δ)
    (ρ : Cn n → ℝ) {k₀ k₁ : Fin n} (hk_ne : k₁ ≠ k₀) :
    oscAmp p δ hδ ρ k₀ k₁ (singleIdx k₀) =
      fun x => -((oscBump p δ hδ x : ℂ) * dPartial k₁ (fun y => (ρ y : ℂ)) x) := by
  ext x; simp [oscAmp, singleIdx, hk_ne]

private lemma oscAmp_singleIdx_other {n : ℕ} (p : Cn n) {δ : ℝ} (hδ : 0 < δ)
    (ρ : Cn n → ℝ) (k₀ k₁ : Fin n) {j : Fin n} (hj1 : j ≠ k₁) (hj0 : j ≠ k₀) :
    oscAmp p δ hδ ρ k₀ k₁ (singleIdx j) = 0 := by
  ext x; simp [oscAmp, singleIdx, hj1.symm, hj0.symm]

private noncomputable def oscTestForm {n : ℕ} (p ν : Cn n) (δ : ℝ) (hδ : 0 < δ)
    (ρ : Cn n → ℝ) (k₀ k₁ : Fin n) (t : ℝ) (I : MultiIdx n 1) (x : Cn n) : ℂ :=
  oscAmp p δ hδ ρ k₀ k₁ I x * holoExp p ν t x

private lemma contDiff_oscTestForm {n : ℕ} (p ν : Cn n) {δ : ℝ} (hδ : 0 < δ)
    {ρ : Cn n → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (k₀ k₁ : Fin n) (t : ℝ) (I : MultiIdx n 1) :
    ContDiff ℝ ∞ (oscTestForm p ν δ hδ ρ k₀ k₁ t I) :=
  (contDiff_oscAmp p hδ hρ_cd k₀ k₁ I).mul (contDiff_holoExp p ν t)

private lemma tsupport_oscTestForm_subset {n : ℕ} (p ν : Cn n) {δ : ℝ} (hδ : 0 < δ)
    (ρ : Cn n → ℝ) (k₀ k₁ : Fin n) (t : ℝ) (I : MultiIdx n 1) :
    tsupport (oscTestForm p ν δ hδ ρ k₀ k₁ t I) ⊆ Metric.closedBall p δ :=
  Subset.trans tsupport_mul_subset_left (tsupport_oscAmp_subset p hδ ρ k₀ k₁ I)

private lemma isTestFn_oscTestForm {n : ℕ} (p ν : Cn n) {δ : ℝ} (hδ : 0 < δ)
    {ρ : Cn n → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ) (k₀ k₁ : Fin n) (t : ℝ) (I : MultiIdx n 1) :
    IsTestFn Set.univ (oscTestForm p ν δ hδ ρ k₀ k₁ t I) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  exact ⟨contDiff_oscTestForm p ν hδ hρ_cd k₀ k₁ t I,
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p δ)
      ((subset_tsupport _).trans (tsupport_oscTestForm_subset p ν hδ ρ k₀ k₁ t I)),
    subset_univ _⟩

private noncomputable def oscFormL2 {n : ℕ} {D : Set (Cn n)} (hD_open : IsOpen D)
    (p ν : Cn n) {δ : ℝ} (hδ : 0 < δ) {ρ : Cn n → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (k₀ k₁ : Fin n) (t : ℝ) : L2Form n 1 :=
  restrictForm D hD_open.measurableSet
    (testFormToL2 (oscTestForm p ν δ hδ ρ k₀ k₁ t) (isTestFn_oscTestForm p ν hδ hρ_cd k₀ k₁ t))

private lemma oscFormL2_upper_bound {n : ℕ} (hn : 2 ≤ n) {D : Set (Cn n)} (hD_open : IsOpen D)
    {p ν : Cn n} {R δ : ℝ} (hR : 0 < R) (hν : ‖ν‖ = 1)
    (houter_D : ∀ x ∈ D, (⟪ν, x - p⟫_ℂ).re ≤ -(2 * R)⁻¹ * ‖x - p‖ ^ 2)
    (hδ : 0 < δ) {ρ : Cn n → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_df : ∀ w : Cn n, fderiv ℝ ρ p w = (⟪ν, w⟫_ℂ).re)
    (hρ_iff : ∀ x ∈ Metric.ball p (3 * δ / 2), x ∈ D ↔ ρ x < 0)
    {k₀ k₁ : Fin n} (hk_ne : k₁ ≠ k₀) :
    ∃ C_up : ℝ, 0 < C_up ∧ ∀ {t : ℝ}, 0 < t → t ≤ 1 →
      InV D (oscFormL2 hD_open p ν hδ hρ_cd k₀ k₁ t) ∧
      Qform D (oscFormL2 hD_open p ν hδ hρ_cd k₀ k₁ t) +
        ‖oscFormL2 hD_open p ν hδ hρ_cd k₀ k₁ t‖ ^ 2 ≤
        C_up * t⁻¹ * (t * (Real.sqrt t) ^ (2 * n - 1)) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨C_int, hC_int, h_int_bounds⟩ := outer_ball_exp_integrals hn hD_open hR hν houter_D
  have hρC_cd : ContDiff ℝ ∞ (fun y : Cn n => (ρ y : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hρ_cd
  let α₀ : Cn n → ℂ := dPartial k₀ (fun y => (ρ y : ℂ))
  let α₁ : Cn n → ℂ := dPartial k₁ (fun y => (ρ y : ℂ))
  have hα₀_cd : ContDiff ℝ ∞ α₀ := contDiff_dPartial hρC_cd (by simp) k₀
  have hα₁_cd : ContDiff ℝ ∞ α₁ := contDiff_dPartial hρC_cd (by simp) k₁
  have hα₀_p : α₀ p = (1 / 2 : ℂ) * starRingEnd ℂ (ν.ofLp k₀) :=
    dPartial_ofReal_at_pt (hρ_cd.differentiable (by simp) p) hρ_df k₀
  have hα₁_p : α₁ p = (1 / 2 : ℂ) * starRingEnd ℂ (ν.ofLp k₁) :=
    dPartial_ofReal_at_pt (hρ_cd.differentiable (by simp) p) hρ_df k₁
  have hψ_tan : ∀ x : Cn n,
      ∑ j : Fin n, dPartial j (fun y => (ρ y : ℂ)) x * oscAmp p δ hδ ρ k₀ k₁ (singleIdx j) x = 0 := by
    intro x
    let s₂ : Finset (Fin n) := {k₁, k₀}
    have hsub : (∑ j : Fin n,
          dPartial j (fun y => (ρ y : ℂ)) x * oscAmp p δ hδ ρ k₀ k₁ (singleIdx j) x) =
        ∑ j ∈ s₂, dPartial j (fun y => (ρ y : ℂ)) x * oscAmp p δ hδ ρ k₀ k₁ (singleIdx j) x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ s₂) fun j _ hj_not => ?_
      have hj1 : j ≠ k₁ := fun h => hj_not (by simp [s₂, h])
      have hj0 : j ≠ k₀ := fun h => hj_not (by simp [s₂, h])
      rw [oscAmp_singleIdx_other p hδ ρ k₀ k₁ hj1 hj0]
      simp
    rw [hsub, Finset.sum_pair hk_ne, oscAmp_singleIdx_k₁, oscAmp_singleIdx_k₀ p hδ ρ hk_ne]
    dsimp only
    ring
  let B : Cn n → ℂ := fun x =>
    α₀ x * starRingEnd ℂ (ν.ofLp k₁) - α₁ x * starRingEnd ℂ (ν.ofLp k₀)
  have hB_cd : ContDiff ℝ ∞ B :=
    (hα₀_cd.mul contDiff_const).sub (hα₁_cd.mul contDiff_const)
  have hB_p : B p = 0 := by
    simp only [B, hα₀_p, hα₁_p]; ring
  obtain ⟨L_B, hL_B_nn, hB_lip⟩ := exists_lipschitz_on_closedBall hB_cd p δ
  have hχB_bound : ∀ x : Cn n, ‖(oscBump p δ hδ x : ℂ) * B x‖ ≤ L_B * ‖x - p‖ := by
    intro x
    by_cases hx : x ∈ Metric.closedBall p δ
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (oscBump p δ hδ).nonneg]
      have hBx : ‖B x‖ ≤ L_B * ‖x - p‖ := by
        simpa [hB_p] using hB_lip p (Metric.mem_closedBall_self hδ.le) x hx
      exact (mul_le_of_le_one_left (norm_nonneg _) (oscBump p δ hδ).le_one).trans hBx
    · rw [oscBump_zero_outside p hδ hx]
      simp only [Complex.ofReal_zero, zero_mul, norm_zero]
      exact mul_nonneg hL_B_nn (norm_nonneg _)
  let G : Cn n → ℝ := fun x =>
    (∑ I : MultiIdx n 1, ‖oscAmp p δ hδ ρ k₀ k₁ I x‖ ^ 2) +
    (∑ J : MultiIdx n 2, ‖classicalDbarCoeff (oscAmp p δ hδ ρ k₀ k₁) J x‖ ^ 2) +
    (∑ K : MultiIdx n 0, ‖classicalDbarStarCoeff (oscAmp p δ hδ ρ k₀ k₁) K x‖ ^ 2)
  have hψ_univ := isTestFn_oscAmp p hδ hρ_cd k₀ k₁
  have hG_cont : Continuous G := by
    refine ((continuous_finsetSum _ fun I _ =>
        (contDiff_oscAmp p hδ hρ_cd k₀ k₁ I).continuous.norm.pow 2).add
      (continuous_finsetSum _ fun J _ =>
        (isTestFn_classicalDbarCoeff hψ_univ J).1.continuous.norm.pow 2)).add
      (continuous_finsetSum _ fun K _ =>
        (isTestFn_classicalDbarStarCoeff hψ_univ K).1.continuous.norm.pow 2)
  obtain ⟨M_G', hM_G'⟩ := (isCompact_closedBall p δ).exists_bound_of_continuousOn
    hG_cont.continuousOn
  let M_G : ℝ := max M_G' 0
  have hM_G_nn : 0 ≤ M_G := le_max_right _ _
  have hG_bound : ∀ x : Cn n, G x ≤ M_G := by
    intro x
    by_cases hx : x ∈ Metric.closedBall p δ
    · have hle : ‖G x‖ ≤ M_G := (hM_G' x hx).trans (le_max_left _ _)
      rw [Real.norm_eq_abs] at hle
      exact (le_abs_self _).trans hle
    · have h0_ψ : ∀ I, oscAmp p δ hδ ρ k₀ k₁ I x = 0 := fun I =>
        image_eq_zero_of_notMem_tsupport fun hm =>
          hx (tsupport_oscAmp_subset p hδ ρ k₀ k₁ I hm)
      have h0_dbar : ∀ J, classicalDbarCoeff (oscAmp p δ hδ ρ k₀ k₁) J x = 0 := by
        intro J
        unfold classicalDbarCoeff
        refine Finset.sum_eq_zero fun j _ => ?_
        have hnot : x ∉ tsupport (dbarPartial j.1 (oscAmp p δ hδ ρ k₀ k₁ (J.erase j.1 j.2))) :=
          fun hm => hx (tsupport_oscAmp_subset p hδ ρ k₀ k₁ _
            (tsupport_dbarPartial_subset j.1 _ hm))
        simp [image_eq_zero_of_notMem_tsupport hnot]
      have h0_dstar : ∀ K, classicalDbarStarCoeff (oscAmp p δ hδ ρ k₀ k₁) K x = 0 := by
        intro K
        unfold classicalDbarStarCoeff
        have hsum0 :
            (∑ j : Fin n, dPartial j (oscAmp p δ hδ ρ k₀ k₁ (singleIdx j)) x) = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hnot : x ∉ tsupport (dPartial j (oscAmp p δ hδ ρ k₀ k₁ (singleIdx j))) :=
            fun hm => hx (tsupport_oscAmp_subset p hδ ρ k₀ k₁ _
              (tsupport_dPartial_subset j _ hm))
          exact image_eq_zero_of_notMem_tsupport hnot
        simp [hsum0]
      simp [G, h0_ψ, h0_dbar, h0_dstar, hM_G_nn]
  have hu_tan : ∀ (t : ℝ) (x : Cn n),
      ∑ j : Fin n, dPartial j (fun y => (ρ y : ℂ)) x *
        oscTestForm p ν δ hδ ρ k₀ k₁ t (singleIdx j) x = 0 := by
    intro t x
    have hmul : (∑ j : Fin n, dPartial j (fun y => (ρ y : ℂ)) x *
          oscTestForm p ν δ hδ ρ k₀ k₁ t (singleIdx j) x) =
        (∑ j : Fin n, dPartial j (fun y => (ρ y : ℂ)) x *
          oscAmp p δ hδ ρ k₀ k₁ (singleIdx j) x) * holoExp p ν t x := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by dsimp [oscTestForm]; ring
    rw [hmul, hψ_tan x, zero_mul]
  have hdbar_u : ∀ (t : ℝ) (J : MultiIdx n 2) (x : Cn n),
      classicalDbarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) J x =
        classicalDbarCoeff (oscAmp p δ hδ ρ k₀ k₁) J x * holoExp p ν t x := by
    intro t J x
    unfold classicalDbarCoeff
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hd1 : DifferentiableAt ℝ (oscAmp p δ hδ ρ k₀ k₁ (J.erase j.1 j.2)) x :=
      (contDiff_oscAmp p hδ hρ_cd k₀ k₁ _).differentiable (by simp) x
    have hd2 : DifferentiableAt ℝ (holoExp p ν t) x :=
      (contDiff_holoExp p ν t).differentiable (by simp) x
    rw [show oscTestForm p ν δ hδ ρ k₀ k₁ t (J.erase j.1 j.2) =
      fun y => oscAmp p δ hδ ρ k₀ k₁ (J.erase j.1 j.2) y * holoExp p ν t y from rfl,
      dbarPartial_mul j.1 hd1 hd2, dbarPartial_holoExp]
    ring
  have hdstar_u : ∀ (t : ℝ) (K : MultiIdx n 0) (x : Cn n),
      classicalDbarStarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) K x =
        (classicalDbarStarCoeff (oscAmp p δ hδ ρ k₀ k₁) K x -
          (t : ℂ)⁻¹ * ((oscBump p δ hδ x : ℂ) * B x)) * holoExp p ν t x := by
    intro t K x
    have hleib : ∀ j : Fin n,
        dPartial j (oscTestForm p ν δ hδ ρ k₀ k₁ t (singleIdx j)) x =
          (dPartial j (oscAmp p δ hδ ρ k₀ k₁ (singleIdx j)) x +
            (t : ℂ)⁻¹ * (oscAmp p δ hδ ρ k₀ k₁ (singleIdx j) x *
              starRingEnd ℂ (ν.ofLp j))) * holoExp p ν t x := by
      intro j
      have hd1 : DifferentiableAt ℝ (oscAmp p δ hδ ρ k₀ k₁ (singleIdx j)) x :=
        (contDiff_oscAmp p hδ hρ_cd k₀ k₁ _).differentiable (by simp) x
      have hd2 : DifferentiableAt ℝ (holoExp p ν t) x :=
        (contDiff_holoExp p ν t).differentiable (by simp) x
      rw [show oscTestForm p ν δ hδ ρ k₀ k₁ t (singleIdx j) =
        fun y => oscAmp p δ hδ ρ k₀ k₁ (singleIdx j) y * holoExp p ν t y from rfl,
        dPartial_mul j hd1 hd2, dPartial_holoExp]
      ring
    have hB_sum : (∑ j : Fin n,
          oscAmp p δ hδ ρ k₀ k₁ (singleIdx j) x * starRingEnd ℂ (ν.ofLp j)) =
        (oscBump p δ hδ x : ℂ) * B x := by
      let s₂ : Finset (Fin n) := {k₁, k₀}
      have hsub : (∑ j : Fin n,
            oscAmp p δ hδ ρ k₀ k₁ (singleIdx j) x * starRingEnd ℂ (ν.ofLp j)) =
          ∑ j ∈ s₂, oscAmp p δ hδ ρ k₀ k₁ (singleIdx j) x * starRingEnd ℂ (ν.ofLp j) := by
        symm
        refine Finset.sum_subset (Finset.subset_univ s₂) fun j _ hj_not => ?_
        have hj1 : j ≠ k₁ := fun h => hj_not (by simp [s₂, h])
        have hj0 : j ≠ k₀ := fun h => hj_not (by simp [s₂, h])
        rw [oscAmp_singleIdx_other p hδ ρ k₀ k₁ hj1 hj0]
        simp
      rw [hsub, Finset.sum_pair hk_ne, oscAmp_singleIdx_k₁, oscAmp_singleIdx_k₀ p hδ ρ hk_ne]
      dsimp [B, α₀, α₁]
      ring
    unfold classicalDbarStarCoeff
    simp_rw [hleib]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hB_sum]
    ring
  let C_up : ℝ := (4 * M_G + 8 * L_B ^ 2 * R + 1) * C_int
  have hC_up_pos : 0 < C_up := by positivity
  refine ⟨C_up, hC_up_pos, fun {t} ht ht1 => ?_⟩
  let M_t : ℝ := t * (Real.sqrt t) ^ (2 * n - 1)
  have hu_univ := isTestFn_oscTestForm p ν hδ hρ_cd k₀ k₁ t
  obtain ⟨_, _, hinV, hQ⟩ := inV_restrict_of_tangential hD_open hρ_cd hρ_iff hδ
    (oscTestForm p ν δ hδ ρ k₀ k₁ t) (contDiff_oscTestForm p ν hδ hρ_cd k₀ k₁ t)
    (tsupport_oscTestForm_subset p ν hδ ρ k₀ k₁ t) (hu_tan t)
  obtain ⟨hint1, hint2, hbnd1, hbnd2⟩ := h_int_bounds ht
  let f_D : L2Form n 2 := restrictForm D hD_open.measurableSet
    (testFormToL2 (classicalDbarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t))
      (isTestFn_classicalDbarCoeff hu_univ))
  let g_D : L2Form n 0 := restrictForm D hD_open.measurableSet
    (testFormToL2 (classicalDbarStarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t))
      (isTestFn_classicalDbarStarCoeff hu_univ))
  have hQ' : Qform D (oscFormL2 hD_open p ν hδ hρ_cd k₀ k₁ t) = ‖f_D‖ ^ 2 + ‖g_D‖ ^ 2 := hQ
  have h_tinv : 1 ≤ t⁻¹ := (one_le_inv₀ ht).mpr ht1
  have hMt_nn : 0 ≤ M_t := by dsimp [M_t]; positivity
  have hMt_le : M_t ≤ t⁻¹ * M_t := le_mul_of_one_le_left hMt_nn h_tinv
  have hu_norm : ‖oscFormL2 hD_open p ν hδ hρ_cd k₀ k₁ t‖ ^ 2 ≤ M_G * C_int * (t⁻¹ * M_t) := by
    unfold oscFormL2
    rw [norm_sq_restrictForm_testFormToL2]
    have hcont_sum : Continuous
        (fun x : Cn n => ∑ I : MultiIdx n 1, ‖oscTestForm p ν δ hδ ρ k₀ k₁ t I x‖ ^ 2) :=
      continuous_finsetSum _ fun I _ =>
        (contDiff_oscTestForm p ν hδ hρ_cd k₀ k₁ t I).continuous.norm.pow 2
    have hcs_sum : HasCompactSupport
        (fun x : Cn n => ∑ I : MultiIdx n 1, ‖oscTestForm p ν δ hδ ρ k₀ k₁ t I x‖ ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p δ) ?_
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      have hz : ∀ I, oscTestForm p ν δ hδ ρ k₀ k₁ t I x = 0 := fun I =>
        image_eq_zero_of_notMem_tsupport fun hm =>
          hnot (tsupport_oscTestForm_subset p ν hδ ρ k₀ k₁ t I hm)
      exact hx (by simp [hz])
    have hpt_u : ∀ x ∈ D,
        (∑ I : MultiIdx n 1, ‖oscTestForm p ν δ hδ ρ k₀ k₁ t I x‖ ^ 2) ≤
          M_G * ‖holoExp p ν t x‖ ^ 2 := by
      intro x _
      have hfac : (∑ I : MultiIdx n 1, ‖oscTestForm p ν δ hδ ρ k₀ k₁ t I x‖ ^ 2) =
          (∑ I : MultiIdx n 1, ‖oscAmp p δ hδ ρ k₀ k₁ I x‖ ^ 2) * ‖holoExp p ν t x‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun I _ => ?_
        dsimp [oscTestForm]; rw [norm_mul, mul_pow]
      rw [hfac]
      have hleG : (∑ I : MultiIdx n 1, ‖oscAmp p δ hδ ρ k₀ k₁ I x‖ ^ 2) ≤ M_G := by
        have h1 : 0 ≤ ∑ J : MultiIdx n 2, ‖classicalDbarCoeff (oscAmp p δ hδ ρ k₀ k₁) J x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2 : 0 ≤
            ∑ K : MultiIdx n 0, ‖classicalDbarStarCoeff (oscAmp p δ hδ ρ k₀ k₁) K x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith [hG_bound x]
      exact mul_le_mul_of_nonneg_right hleG (sq_nonneg _)
    calc (∫ x in D, ∑ I : MultiIdx n 1, ‖oscTestForm p ν δ hδ ρ k₀ k₁ t I x‖ ^ 2)
        ≤ ∫ x in D, M_G * ‖holoExp p ν t x‖ ^ 2 :=
          setIntegral_mono_on (hcont_sum.integrable_of_hasCompactSupport hcs_sum).integrableOn
            (hint1.const_mul M_G) hD_open.measurableSet hpt_u
      _ = M_G * ∫ x in D, ‖holoExp p ν t x‖ ^ 2 := integral_const_mul _ _
      _ ≤ M_G * (C_int * M_t) := mul_le_mul_of_nonneg_left hbnd1 hM_G_nn
      _ = M_G * C_int * M_t := by ring
      _ ≤ M_G * C_int * (t⁻¹ * M_t) :=
          mul_le_mul_of_nonneg_left hMt_le (mul_nonneg hM_G_nn hC_int.le)
  have hf_norm : ‖f_D‖ ^ 2 ≤ M_G * C_int * (t⁻¹ * M_t) := by
    rw [norm_sq_restrictForm_testFormToL2]
    have hf_test := isTestFn_classicalDbarCoeff hu_univ
    have hcont_sum : Continuous (fun x : Cn n =>
        ∑ J : MultiIdx n 2, ‖classicalDbarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) J x‖ ^ 2) :=
      continuous_finsetSum _ fun J _ => (hf_test J).1.continuous.norm.pow 2
    have hcs_sum : HasCompactSupport (fun x : Cn n =>
        ∑ J : MultiIdx n 2, ‖classicalDbarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) J x‖ ^ 2) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall p δ) ?_
      intro x hx
      rw [Function.mem_support] at hx
      by_contra hnot
      have hz : ∀ J, classicalDbarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) J x = 0 := by
        intro J
        rw [hdbar_u]
        have hnotJ : x ∉ tsupport (classicalDbarCoeff (oscAmp p δ hδ ρ k₀ k₁) J) := by
          intro hm
          have h0J : classicalDbarCoeff (oscAmp p δ hδ ρ k₀ k₁) J =ᶠ[𝓝 x] 0 := by
            have hball_c : (Metric.closedBall p δ)ᶜ ∈ 𝓝 x :=
              Metric.isClosed_closedBall.isOpen_compl.mem_nhds hnot
            filter_upwards [hball_c] with y hy
            unfold classicalDbarCoeff
            refine Finset.sum_eq_zero fun j _ => ?_
            have hnot_y : y ∉ tsupport
                (dbarPartial j.1 (oscAmp p δ hδ ρ k₀ k₁ (J.erase j.1 j.2))) :=
              fun hm' => hy (tsupport_oscAmp_subset p hδ ρ k₀ k₁ _
                (tsupport_dbarPartial_subset j.1 _ hm'))
            simp [image_eq_zero_of_notMem_tsupport hnot_y]
          exact notMem_tsupport_iff_eventuallyEq.mpr h0J hm
        simp [image_eq_zero_of_notMem_tsupport hnotJ]
      exact hx (by simp [hz])
    have hpt_f : ∀ x ∈ D,
        (∑ J : MultiIdx n 2, ‖classicalDbarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) J x‖ ^ 2) ≤
          M_G * ‖holoExp p ν t x‖ ^ 2 := by
      intro x _
      have hfac :
          (∑ J : MultiIdx n 2, ‖classicalDbarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) J x‖ ^ 2) =
          (∑ J : MultiIdx n 2, ‖classicalDbarCoeff (oscAmp p δ hδ ρ k₀ k₁) J x‖ ^ 2) *
            ‖holoExp p ν t x‖ ^ 2 := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [hdbar_u, norm_mul, mul_pow]
      rw [hfac]
      have hleG :
          (∑ J : MultiIdx n 2, ‖classicalDbarCoeff (oscAmp p δ hδ ρ k₀ k₁) J x‖ ^ 2) ≤ M_G := by
        have h1 : 0 ≤ ∑ I : MultiIdx n 1, ‖oscAmp p δ hδ ρ k₀ k₁ I x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2 : 0 ≤
            ∑ K : MultiIdx n 0, ‖classicalDbarStarCoeff (oscAmp p δ hδ ρ k₀ k₁) K x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith [hG_bound x]
      exact mul_le_mul_of_nonneg_right hleG (sq_nonneg _)
    calc (∫ x in D,
          ∑ J : MultiIdx n 2, ‖classicalDbarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) J x‖ ^ 2)
        ≤ ∫ x in D, M_G * ‖holoExp p ν t x‖ ^ 2 :=
          setIntegral_mono_on (hcont_sum.integrable_of_hasCompactSupport hcs_sum).integrableOn
            (hint1.const_mul M_G) hD_open.measurableSet hpt_f
      _ = M_G * ∫ x in D, ‖holoExp p ν t x‖ ^ 2 := integral_const_mul _ _
      _ ≤ M_G * (C_int * M_t) := mul_le_mul_of_nonneg_left hbnd1 hM_G_nn
      _ = M_G * C_int * M_t := by ring
      _ ≤ M_G * C_int * (t⁻¹ * M_t) :=
          mul_le_mul_of_nonneg_left hMt_le (mul_nonneg hM_G_nn hC_int.le)
  have hg_norm : ‖g_D‖ ^ 2 ≤ (2 * M_G + 8 * L_B ^ 2 * R) * C_int * (t⁻¹ * M_t) := by
    rw [norm_sq_restrictForm_testFormToL2]
    have hg_test := isTestFn_classicalDbarStarCoeff hu_univ
    have huniv0 : (Finset.univ : Finset (MultiIdx n 0)) = {emptyIdx n} := by
      ext K; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact multiIdx_zero_unique K
    have hcont_sum : Continuous (fun x : Cn n =>
        ∑ K : MultiIdx n 0, ‖classicalDbarStarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) K x‖ ^ 2) :=
      continuous_finsetSum _ fun K _ => (hg_test K).1.continuous.norm.pow 2
    have hcs_sum : HasCompactSupport (fun x : Cn n =>
        ∑ K : MultiIdx n 0, ‖classicalDbarStarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) K x‖ ^ 2) := by
      have h0_eq : (fun x : Cn n =>
          ∑ K : MultiIdx n 0, ‖classicalDbarStarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) K x‖ ^ 2) =
          fun x => ‖classicalDbarStarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) (emptyIdx n) x‖ ^ 2 := by
        ext x; rw [huniv0, Finset.sum_singleton]
      rw [h0_eq]
      exact HasCompactSupport.of_support_subset_isCompact (hg_test (emptyIdx n)).2.1
        fun x hx => subset_tsupport _ (by
          rw [Function.mem_support] at hx ⊢
          intro hz; exact hx (by simp [hz]))
    have hpt_g : ∀ x ∈ D,
        (∑ K : MultiIdx n 0, ‖classicalDbarStarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) K x‖ ^ 2) ≤
          (2 * M_G) * ‖holoExp p ν t x‖ ^ 2 +
            (2 * L_B ^ 2 * (t ^ 2)⁻¹) * (‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2) := by
      intro x _
      rw [huniv0, Finset.sum_singleton, hdstar_u, norm_mul, mul_pow]
      let w₁ : ℂ := classicalDbarStarCoeff (oscAmp p δ hδ ρ k₀ k₁) (emptyIdx n) x
      let w₂ : ℂ := (t : ℂ)⁻¹ * ((oscBump p δ hδ x : ℂ) * B x)
      have hsub_sq : ‖w₁ - w₂‖ ^ 2 ≤ 2 * ‖w₁‖ ^ 2 + 2 * ‖w₂‖ ^ 2 := by
        have htri : ‖w₁ - w₂‖ ≤ ‖w₁‖ + ‖w₂‖ := norm_sub_le w₁ w₂
        have hsq1 : ‖w₁ - w₂‖ ^ 2 ≤ (‖w₁‖ + ‖w₂‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) htri 2
        nlinarith [sq_nonneg (‖w₁‖ - ‖w₂‖)]
      have hw₁_le : ‖w₁‖ ^ 2 ≤ M_G := by
        have hsumK :
            (∑ K : MultiIdx n 0, ‖classicalDbarStarCoeff (oscAmp p δ hδ ρ k₀ k₁) K x‖ ^ 2) =
              ‖w₁‖ ^ 2 := by
          rw [huniv0, Finset.sum_singleton]
        have h1 : 0 ≤ ∑ I : MultiIdx n 1, ‖oscAmp p δ hδ ρ k₀ k₁ I x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h2 : 0 ≤ ∑ J : MultiIdx n 2, ‖classicalDbarCoeff (oscAmp p δ hδ ρ k₀ k₁) J x‖ ^ 2 :=
          Finset.sum_nonneg fun _ _ => sq_nonneg _
        linarith [hG_bound x]
      have hw₂_le : ‖w₂‖ ^ 2 ≤ L_B ^ 2 * (t ^ 2)⁻¹ * ‖x - p‖ ^ 2 := by
        have hnorm_w₂ : ‖w₂‖ ≤ t⁻¹ * (L_B * ‖x - p‖) := by
          dsimp [w₂]
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]
          exact mul_le_mul_of_nonneg_left (hχB_bound x) (by positivity)
        calc ‖w₂‖ ^ 2 ≤ (t⁻¹ * (L_B * ‖x - p‖)) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) hnorm_w₂ 2
          _ = L_B ^ 2 * (t ^ 2)⁻¹ * ‖x - p‖ ^ 2 := by rw [mul_pow, inv_pow]; ring
      calc ‖w₁ - w₂‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2
          ≤ (2 * M_G + 2 * (L_B ^ 2 * (t ^ 2)⁻¹ * ‖x - p‖ ^ 2)) * ‖holoExp p ν t x‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
        _ = (2 * M_G) * ‖holoExp p ν t x‖ ^ 2 +
              (2 * L_B ^ 2 * (t ^ 2)⁻¹) * (‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2) := by ring
    have hint_maj : IntegrableOn
        (fun x => (2 * M_G) * ‖holoExp p ν t x‖ ^ 2 +
          (2 * L_B ^ 2 * (t ^ 2)⁻¹) * (‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2)) D volume :=
      (hint1.const_mul _).add (hint2.const_mul _)
    have h_int_split :
        (∫ x in D, (2 * M_G) * ‖holoExp p ν t x‖ ^ 2 +
          (2 * L_B ^ 2 * (t ^ 2)⁻¹) * (‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2)) =
        (2 * M_G) * (∫ x in D, ‖holoExp p ν t x‖ ^ 2) +
          (2 * L_B ^ 2 * (t ^ 2)⁻¹) * (∫ x in D, ‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2) := by
      rw [integral_add (hint1.const_mul _) (hint2.const_mul _),
        integral_const_mul, integral_const_mul]
    have hterm2_eq : (2 * L_B ^ 2 * (t ^ 2)⁻¹) *
        (4 * R * C_int * (t ^ 2 * (Real.sqrt t) ^ (2 * n - 1))) =
        8 * L_B ^ 2 * R * C_int * (t⁻¹ * M_t) := by
      dsimp [M_t]
      have ht0 : t ≠ 0 := ht.ne'
      field_simp
      ring
    calc (∫ x in D,
          ∑ K : MultiIdx n 0, ‖classicalDbarStarCoeff (oscTestForm p ν δ hδ ρ k₀ k₁ t) K x‖ ^ 2)
        ≤ ∫ x in D, (2 * M_G) * ‖holoExp p ν t x‖ ^ 2 +
            (2 * L_B ^ 2 * (t ^ 2)⁻¹) * (‖x - p‖ ^ 2 * ‖holoExp p ν t x‖ ^ 2) :=
          setIntegral_mono_on (hcont_sum.integrable_of_hasCompactSupport hcs_sum).integrableOn
            hint_maj hD_open.measurableSet hpt_g
      _ ≤ (2 * M_G) * (C_int * M_t) +
            (2 * L_B ^ 2 * (t ^ 2)⁻¹) *
              (4 * R * C_int * (t ^ 2 * (Real.sqrt t) ^ (2 * n - 1))) := by
          rw [h_int_split]
          exact add_le_add (mul_le_mul_of_nonneg_left hbnd1 (by positivity))
            (mul_le_mul_of_nonneg_left hbnd2 (by positivity))
      _ = (2 * M_G * C_int) * M_t + 8 * L_B ^ 2 * R * C_int * (t⁻¹ * M_t) := by
          rw [hterm2_eq]; ring
      _ ≤ (2 * M_G * C_int) * (t⁻¹ * M_t) + 8 * L_B ^ 2 * R * C_int * (t⁻¹ * M_t) :=
          add_le_add_left
            (mul_le_mul_of_nonneg_left hMt_le
              (mul_nonneg (mul_nonneg zero_le_two hM_G_nn) hC_int.le)) _
      _ = (2 * M_G + 8 * L_B ^ 2 * R) * C_int * (t⁻¹ * M_t) := by ring
  refine ⟨hinV, ?_⟩
  rw [hQ']
  have hpos_tail : 0 ≤ C_int * (t⁻¹ * M_t) := by positivity
  dsimp [C_up, M_t] at hu_norm hf_norm hg_norm hpos_tail ⊢
  linarith
private lemma boxX_setup {n : ℕ} (hn : 2 ≤ n) {p ν : Cn n}
    (b : OrthonormalBasis (Fin (2 * n)) ℝ (Cn n))
    {idx0 : Fin (2 * n)} (hb0 : b idx0 = ν)
    {δ M₀ r_in : ℝ} (hM₀ : 0 ≤ M₀) (hr_in_pos : 0 < r_in) (hr_in_le_δ : r_in ≤ δ)
    {ρ : Cn n → ℝ}
    (hρ_upper : ∀ x ∈ Metric.closedBall p δ, ρ x ≤ (⟪ν, x - p⟫_ℂ).re + M₀ * ‖x - p‖ ^ 2) :
    ∃ c_y : ℝ, 0 < c_y ∧
      ∀ {t : ℝ}, 0 < t → t ≤ 1 → t ≤ 1 / (16 * (M₀ + 1)) → t ≤ (r_in / 2) ^ 2 / 5 →
        ∃ X_t : Set (Cn n),
          MeasurableSet X_t ∧
          volume X_t =
            ENNReal.ofReal ((2 * c_y) ^ (2 * n - 1) * (t * (Real.sqrt t) ^ (2 * n - 1))) ∧
          ∀ x ∈ X_t, ‖x - p‖ ≤ r_in / 2 ∧ ρ x ≤ -t / 2 ∧ -2 * t ≤ (⟪ν, x - p⟫_ℂ).re := by
  have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  let c_y : ℝ := 1 / (2 * Real.sqrt (((2 * n : ℕ) : ℝ) * (M₀ + 1)))
  have hc_y_pos : 0 < c_y := by positivity
  have hc_y_sq : ((2 * n : ℕ) : ℝ) * c_y ^ 2 * (M₀ + 1) = 1 / 4 := by
    have hprod_pos : 0 < ((2 * n : ℕ) : ℝ) * (M₀ + 1) := by positivity
    dsimp [c_y]
    rw [div_pow, one_pow, mul_pow, Real.sq_sqrt hprod_pos.le]
    field_simp
    ring
  refine ⟨c_y, hc_y_pos, fun {t} ht ht1 ht_M₀ ht_rin1 => ?_⟩
  let loX : Fin (2 * n) → ℝ := fun i => if i = idx0 then -2 * t else -c_y * Real.sqrt t
  let hiX : Fin (2 * n) → ℝ := fun i => if i = idx0 then -t else c_y * Real.sqrt t
  have hloX_le : ∀ i, loX i ≤ hiX i := by
    intro i
    by_cases hi : i = idx0 <;> simp only [loX, hiX, hi, ↓reduceIte]
    · linarith
    · linarith [mul_pos hc_y_pos (Real.sqrt_pos.mpr ht)]
  let X_t : Set (Cn n) :=
    (coordMeasEquiv p b) ⁻¹' (Set.pi Set.univ fun i => Set.Icc (loX i) (hiX i))
  have hX_meas : MeasurableSet X_t :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage (coordMeasEquiv p b).measurable
  have hX_vol : volume X_t =
      ENNReal.ofReal ((2 * c_y) ^ (2 * n - 1) * (t * (Real.sqrt t) ^ (2 * n - 1))) := by
    rw [volume_preimage_coordIcc p b loX hiX hloX_le,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx0)]
    have h0 : hiX idx0 - loX idx0 = t := by simp [loX, hiX]; ring
    have her : (∏ i ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx0, (hiX i - loX i)) =
        (2 * c_y) ^ (2 * n - 1) * (Real.sqrt t) ^ (2 * n - 1) := by
      have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx0,
          hiX i - loX i = (2 * c_y) * Real.sqrt t := by
        intro i hi
        have hne : i ≠ idx0 := Finset.ne_of_mem_erase hi
        simp [loX, hiX, hne]; ring
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ idx0), Finset.card_univ, Fintype.card_fin,
        mul_pow]
    rw [h0, her]
    congr 1; ring
  refine ⟨X_t, hX_meas, hX_vol, fun x hx => ?_⟩
  have hx_mem : ∀ i, coordMeasEquiv p b x i ∈ Set.Icc (loX i) (hiX i) :=
    fun i => hx i (Set.mem_univ i)
  have hx0 : coordMeasEquiv p b x idx0 = (⟪ν, x - p⟫_ℂ).re := by
    rw [coordMeasEquiv_apply, hb0, real_inner_cn]
  have hx0_bounds := hx_mem idx0
  simp only [loX, hiX, ↓reduceIte, Set.mem_Icc] at hx0_bounds
  have hsq_sum : ‖x - p‖ ^ 2 ≤ 4 * t ^ 2 + ((2 * n : ℕ) : ℝ) * c_y ^ 2 * t := by
    rw [norm_sub_sq_eq_sum_coordMeasEquiv p b x,
      ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ idx0)]
    have habs0 : |coordMeasEquiv p b x idx0| ≤ 2 * t :=
      abs_le.mpr ⟨by linarith [hx0_bounds.1], by linarith [hx0_bounds.2, ht]⟩
    have h0_sq : (coordMeasEquiv p b x idx0) ^ 2 ≤ 4 * t ^ 2 := by
      calc (coordMeasEquiv p b x idx0) ^ 2
          = |coordMeasEquiv p b x idx0| ^ 2 := (sq_abs _).symm
        _ ≤ (2 * t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs0 2
        _ = 4 * t ^ 2 := by ring
    have her_sq : (∑ i ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx0,
        (coordMeasEquiv p b x i) ^ 2) ≤ ((2 * n : ℕ) : ℝ) * c_y ^ 2 * t := by
      have hterm : ∀ i ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx0,
          (coordMeasEquiv p b x i) ^ 2 ≤ c_y ^ 2 * t := by
        intro i hi
        have hne : i ≠ idx0 := Finset.ne_of_mem_erase hi
        have hbi := hx_mem i
        simp only [loX, hiX, hne, ↓reduceIte, Set.mem_Icc] at hbi
        have habs : |coordMeasEquiv p b x i| ≤ c_y * Real.sqrt t :=
          abs_le.mpr ⟨by linarith [hbi.1], hbi.2⟩
        calc (coordMeasEquiv p b x i) ^ 2
            = |coordMeasEquiv p b x i| ^ 2 := (sq_abs _).symm
          _ ≤ (c_y * Real.sqrt t) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2
          _ = c_y ^ 2 * t := by rw [mul_pow, Real.sq_sqrt ht.le]
      calc (∑ i ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx0,
            (coordMeasEquiv p b x i) ^ 2)
          ≤ ∑ _ ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx0, (c_y ^ 2 * t) :=
            Finset.sum_le_sum hterm
        _ = (((Finset.univ : Finset (Fin (2 * n))).erase idx0).card : ℝ) * (c_y ^ 2 * t) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((2 * n : ℕ) : ℝ) * (c_y ^ 2 * t) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (sq_nonneg c_y) ht.le)
            exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin (2 * n))
        _ = ((2 * n : ℕ) : ℝ) * c_y ^ 2 * t := by ring
    linarith
  have hcy2_le : ((2 * n : ℕ) : ℝ) * c_y ^ 2 ≤ 1 / 4 := by
    have h1 : ((2 * n : ℕ) : ℝ) * c_y ^ 2 * 1 ≤ ((2 * n : ℕ) : ℝ) * c_y ^ 2 * (M₀ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h2n_pos.le (sq_nonneg c_y))
    linarith [hc_y_sq]
  have hnorm_le_rin : ‖x - p‖ ≤ r_in / 2 := by
    have ht2_le : t ^ 2 ≤ t := by
      rw [sq]; exact mul_le_of_le_one_right ht.le ht1
    have hcy_t : ((2 * n : ℕ) : ℝ) * c_y ^ 2 * t ≤ (1 / 4) * t :=
      mul_le_mul_of_nonneg_right hcy2_le ht.le
    have h5t : ‖x - p‖ ^ 2 ≤ 5 * t := by linarith
    have hsq_rin : ‖x - p‖ ^ 2 ≤ (r_in / 2) ^ 2 := by linarith
    have hr_in_nn : 0 ≤ r_in / 2 := div_nonneg hr_in_pos.le zero_le_two
    have hsqrt := Real.sqrt_le_sqrt hsq_rin
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hr_in_nn] at hsqrt
  have hx_δ : x ∈ Metric.closedBall p δ := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    linarith [hr_in_le_δ, hr_in_pos]
  have hρ_le : ρ x ≤ -t / 2 := by
    have h16 : t * (16 * (M₀ + 1)) ≤ 1 :=
      (le_div_iff₀ (by linarith : 0 < 16 * (M₀ + 1))).mp ht_M₀
    have hM1 : M₀ * (4 * t ^ 2) ≤ t / 4 := by
      have h1 : M₀ * (4 * t ^ 2) ≤ (M₀ + 1) * (4 * t ^ 2) :=
        mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by norm_num) (sq_nonneg t))
      have h2 : (M₀ + 1) * (4 * t ^ 2) = (t * (16 * (M₀ + 1))) * (t / 4) := by ring
      have h3 : (t * (16 * (M₀ + 1))) * (t / 4) ≤ 1 * (t / 4) :=
        mul_le_mul_of_nonneg_right h16 (div_nonneg ht.le (by norm_num))
      linarith
    have hM2 : M₀ * (((2 * n : ℕ) : ℝ) * c_y ^ 2 * t) ≤ t / 4 := by
      have hnn : 0 ≤ ((2 * n : ℕ) : ℝ) * c_y ^ 2 * t :=
        mul_nonneg (mul_nonneg h2n_pos.le (sq_nonneg c_y)) ht.le
      have h1 : M₀ * (((2 * n : ℕ) : ℝ) * c_y ^ 2 * t) ≤
          (M₀ + 1) * (((2 * n : ℕ) : ℝ) * c_y ^ 2 * t) :=
        mul_le_mul_of_nonneg_right (by linarith) hnn
      have h2 : (M₀ + 1) * (((2 * n : ℕ) : ℝ) * c_y ^ 2 * t) =
          (((2 * n : ℕ) : ℝ) * c_y ^ 2 * (M₀ + 1)) * t := by ring
      rw [h2, hc_y_sq] at h1
      linarith
    have hM_tot : M₀ * ‖x - p‖ ^ 2 ≤ t / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsq_sum hM₀
      linarith
    have hup := hρ_upper x hx_δ
    rw [← hx0] at hup
    linarith [hx0_bounds.2]
  exact ⟨hnorm_le_rin, hρ_le, hx0 ▸ hx0_bounds.1⟩

private lemma boxH_setup {n : ℕ} (hn : 2 ≤ n) {ν : Cn n}
    (b : OrthonormalBasis (Fin (2 * n)) ℝ (Cn n))
    {idx0 idx1 : Fin (2 * n)} (hb0 : b idx0 = ν) (hb1 : b idx1 = Complex.I • ν)
    (hidx_ne : idx0 ≠ idx1) {L_ρ : ℝ} (hL_ρ_nn : 0 ≤ L_ρ) :
    ∃ η_h : ℝ, 0 < η_h ∧ η_h ≤ 1 / 8 ∧
      ∀ {t : ℝ}, 0 < t →
        ∃ H_t : Set (Cn n),
          MeasurableSet H_t ∧
          volume H_t = ENNReal.ofReal (((1 / 2) * η_h ^ (2 * n)) * t ^ (2 * n)) ∧
          ∀ h ∈ H_t,
            0 < ‖h‖ ∧ ‖h‖ ≤ t / (8 * (L_ρ + 1)) ∧
            (-η_h * t ≤ (⟪ν, h⟫_ℂ).re ∧ (⟪ν, h⟫_ℂ).re ≤ 0) ∧
            ((η_h / 2) * t ≤ (⟪ν, h⟫_ℂ).im ∧ (⟪ν, h⟫_ℂ).im ≤ η_h * t) := by
  have h2n_pos : (0 : ℝ) < ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < 2 * n)
  have h2n_ge1 : (1 : ℝ) ≤ ((2 * n : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 2 * n)
  have hsqrt_2n_ge1 : 1 ≤ Real.sqrt ((2 * n : ℕ) : ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt h2n_ge1
  let η_h : ℝ := 1 / (8 * (L_ρ + 1) * Real.sqrt ((2 * n : ℕ) : ℝ))
  have hη_h_pos : 0 < η_h :=
    div_pos one_pos (mul_pos (by positivity) (Real.sqrt_pos.mpr h2n_pos))
  have hη_h_le : η_h ≤ 1 / 8 := by
    have h1 : (8 : ℝ) ≤ 8 * (L_ρ + 1) := by linarith
    have hden : 8 ≤ 8 * (L_ρ + 1) * Real.sqrt ((2 * n : ℕ) : ℝ) :=
      h1.trans (le_mul_of_one_le_right (by positivity) hsqrt_2n_ge1)
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hden
  refine ⟨η_h, hη_h_pos, hη_h_le, fun {t} ht => ?_⟩
  let loH : Fin (2 * n) → ℝ := fun i =>
    if i = idx0 then -η_h * t else if i = idx1 then (η_h / 2) * t else 0
  let hiH : Fin (2 * n) → ℝ := fun i => if i = idx0 then 0 else η_h * t
  have hloH_le : ∀ i, loH i ≤ hiH i := by
    intro i
    by_cases h0 : i = idx0
    · simp only [loH, hiH, h0, ↓reduceIte]; linarith [mul_pos hη_h_pos ht]
    · by_cases h1 : i = idx1
      · subst h1
        simp only [loH, hiH, hidx_ne.symm, ↓reduceIte]
        linarith [mul_pos hη_h_pos ht]
      · simp only [loH, hiH, h0, h1, ↓reduceIte]; positivity
  let H_t : Set (Cn n) :=
    (coordMeasEquiv 0 b) ⁻¹' (Set.pi Set.univ fun i => Set.Icc (loH i) (hiH i))
  have hH_meas : MeasurableSet H_t :=
    (MeasurableSet.univ_pi fun _ => measurableSet_Icc).preimage (coordMeasEquiv 0 b).measurable
  have hH_vol : volume H_t = ENNReal.ofReal (((1 / 2) * η_h ^ (2 * n)) * t ^ (2 * n)) := by
    rw [volume_preimage_coordIcc 0 b loH hiH hloH_le,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx1)]
    have h1 : hiH idx1 - loH idx1 = (η_h / 2) * t := by
      simp [loH, hiH, hidx_ne.symm]; ring
    have her : (∏ i ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx1, (hiH i - loH i)) =
        (η_h * t) ^ (2 * n - 1) := by
      have hcongr : ∀ i ∈ (Finset.univ : Finset (Fin (2 * n))).erase idx1,
          hiH i - loH i = η_h * t := by
        intro i hi
        have hne1 : i ≠ idx1 := Finset.ne_of_mem_erase hi
        by_cases h0 : i = idx0
        · simp [loH, hiH, h0]
        · simp [loH, hiH, h0, hne1]
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ idx1), Finset.card_univ, Fintype.card_fin]
    rw [h1, her]
    congr 1
    have hpow : (η_h * t) ^ 1 * (η_h * t) ^ (2 * n - 1) = (η_h * t) ^ (2 * n) := by
      rw [← pow_add]
      congr 1; omega
    calc (η_h / 2) * t * (η_h * t) ^ (2 * n - 1)
        = (1 / 2) * ((η_h * t) ^ 1 * (η_h * t) ^ (2 * n - 1)) := by ring
      _ = (1 / 2) * (η_h * t) ^ (2 * n) := by rw [hpow]
      _ = ((1 / 2) * η_h ^ (2 * n)) * t ^ (2 * n) := by rw [mul_pow]; ring
  refine ⟨H_t, hH_meas, hH_vol, fun h hh => ?_⟩
  have hh_mem : ∀ i, coordMeasEquiv 0 b h i ∈ Set.Icc (loH i) (hiH i) :=
    fun i => hh i (Set.mem_univ i)
  have hh0 : coordMeasEquiv 0 b h idx0 = (⟪ν, h⟫_ℂ).re := by
    rw [coordMeasEquiv_apply, sub_zero, hb0, real_inner_cn]
  have hh1 : coordMeasEquiv 0 b h idx1 = (⟪ν, h⟫_ℂ).im := by
    rw [coordMeasEquiv_apply, sub_zero, hb1, real_inner_cn, inner_smul_left]
    simp [Complex.conj_I]
  have hh0_bounds := hh_mem idx0
  simp only [loH, hiH, ↓reduceIte, Set.mem_Icc] at hh0_bounds
  have hh1_bounds := hh_mem idx1
  simp only [loH, hiH, hidx_ne.symm, ↓reduceIte, Set.mem_Icc] at hh1_bounds
  have hh_pos : 0 < ‖h‖ := by
    have hh_pos_coord : 0 < coordMeasEquiv 0 b h idx1 :=
      lt_of_lt_of_le (by positivity) hh1_bounds.1
    have hh_sq_ge : (coordMeasEquiv 0 b h idx1) ^ 2 ≤ ‖h‖ ^ 2 := by
      have hsum := norm_sub_sq_eq_sum_coordMeasEquiv 0 b h
      rw [sub_zero] at hsum
      rw [hsum]
      exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ idx1)
    by_contra hle
    have h0 : ‖h‖ = 0 := le_antisymm (not_lt.mp hle) (norm_nonneg h)
    rw [h0] at hh_sq_ge
    have hpos_sq : 0 < (coordMeasEquiv 0 b h idx1) ^ 2 := sq_pos_of_pos hh_pos_coord
    have h0_sq : (0 : ℝ) ^ 2 = 0 := by norm_num
    linarith
  have hi_abs : ∀ i : Fin (2 * n), |coordMeasEquiv 0 b h i| ≤ η_h * t := by
    intro i
    have hbi := hh_mem i
    by_cases h0 : i = idx0
    · subst h0
      simp only [loH, hiH, ↓reduceIte, Set.mem_Icc] at hbi
      exact abs_le.mpr ⟨by linarith [hbi.1], hbi.2.trans (mul_pos hη_h_pos ht).le⟩
    · by_cases h1 : i = idx1
      · subst h1
        simp only [loH, hiH, hidx_ne.symm, ↓reduceIte, Set.mem_Icc] at hbi
        exact abs_le.mpr ⟨by linarith [mul_pos hη_h_pos ht, hbi.1], hbi.2⟩
      · simp only [loH, hiH, h0, h1, ↓reduceIte, Set.mem_Icc] at hbi
        exact abs_le.mpr ⟨by linarith [mul_pos hη_h_pos ht, hbi.1], hbi.2⟩
  have hh_sq_le : ‖h‖ ^ 2 ≤ (t / (8 * (L_ρ + 1))) ^ 2 := by
    have hsum := norm_sub_sq_eq_sum_coordMeasEquiv 0 b h
    rw [sub_zero] at hsum
    calc ‖h‖ ^ 2
        = ∑ i : Fin (2 * n), (coordMeasEquiv 0 b h i) ^ 2 := hsum
      _ ≤ ∑ _ : Fin (2 * n), (η_h * t) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (hi_abs i) 2
      _ = ((2 * n : ℕ) : ℝ) * (η_h * t) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (t / (8 * (L_ρ + 1))) ^ 2 := by
          dsimp [η_h]
          have hden_ne : (8 : ℝ) * (L_ρ + 1) ≠ 0 := by positivity
          have hsqrt_ne : Real.sqrt ((2 * n : ℕ) : ℝ) ≠ 0 := (Real.sqrt_pos.mpr h2n_pos).ne'
          rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt h2n_pos.le]
          field_simp
  have hh_le : ‖h‖ ≤ t / (8 * (L_ρ + 1)) := by
    have hnn : 0 ≤ t / (8 * (L_ρ + 1)) := div_nonneg ht.le (by linarith)
    have hsqrt := Real.sqrt_le_sqrt hh_sq_le
    rwa [Real.sqrt_sq (norm_nonneg h), Real.sqrt_sq hnn] at hsqrt
  exact ⟨hh_pos, hh_le, hh0 ▸ hh0_bounds, hh1 ▸ hh1_bounds⟩

private lemma oscTestForm_box_setup {n : ℕ} (hn : 2 ≤ n) {D : Set (Cn n)}
    {p ν : Cn n} {δ M₀ : ℝ} (hν : ‖ν‖ = 1) (hδ : 0 < δ) (hM₀ : 0 ≤ M₀)
    {ρ : Cn n → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_df : ∀ w : Cn n, fderiv ℝ ρ p w = (⟪ν, w⟫_ℂ).re)
    (hρ_iff : ∀ x ∈ Metric.ball p (3 * δ / 2), x ∈ D ↔ ρ x < 0)
    (hρ_upper : ∀ x ∈ Metric.closedBall p δ, ρ x ≤ (⟪ν, x - p⟫_ℂ).re + M₀ * ‖x - p‖ ^ 2)
    {k₀ k₁ : Fin n} (hν_k₀ : ν.ofLp k₀ ≠ 0) :
    ∃ (r_diff t₀ c_vol : ℝ), 0 < r_diff ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧ 0 < c_vol ∧
      ∀ {t : ℝ}, 0 < t → t ≤ t₀ →
        ∃ (X_t H_t : Set (Cn n)),
          MeasurableSet X_t ∧ MeasurableSet H_t ∧
          volume X_t * volume H_t =
            ENNReal.ofReal (c_vol * (t * (Real.sqrt t) ^ (2 * n - 1)) * t ^ (2 * n)) ∧
          X_t ⊆ D ∧
          (∀ x ∈ X_t, ∀ h ∈ H_t, x + h ∈ D) ∧
          (∀ h ∈ H_t, 0 < ‖h‖ ∧ ‖h‖ ≤ t) ∧
          (∀ x ∈ X_t, ∀ h ∈ H_t, r_diff ≤
            ‖oscTestForm p ν δ hδ ρ k₀ k₁ t (singleIdx k₁) (x + h) -
              oscTestForm p ν δ hδ ρ k₀ k₁ t (singleIdx k₁) x‖) := by
  obtain ⟨b, hb0, hb1⟩ := exists_real_onb hn hν
  let idx0 : Fin (2 * n) := ⟨0, by omega⟩
  let idx1 : Fin (2 * n) := ⟨1, by omega⟩
  have hb0' : b idx0 = ν := hb0
  have hb1' : b idx1 = Complex.I • ν := hb1
  have hidx_ne : idx0 ≠ idx1 := fun h => by
    have hval := congrArg Fin.val h
    simp [idx0, idx1] at hval
  let α₀ : Cn n → ℂ := dPartial k₀ (fun y => (ρ y : ℂ))
  have hα₀_cd : ContDiff ℝ ∞ α₀ :=
    contDiff_dPartial (Complex.ofRealCLM.contDiff.comp hρ_cd) (by simp) k₀
  have hα₀_p : α₀ p = (1 / 2 : ℂ) * starRingEnd ℂ (ν.ofLp k₀) :=
    dPartial_ofReal_at_pt (hρ_cd.differentiable (by simp) p) hρ_df k₀
  have hα₀_p_ne : α₀ p ≠ 0 := by
    rw [hα₀_p]
    exact mul_ne_zero (by norm_num) ((map_ne_zero (starRingEnd ℂ)).mpr hν_k₀)
  obtain ⟨L_α, hL_α_nn, hα₀_lip⟩ := exists_lipschitz_on_closedBall hα₀_cd p δ
  obtain ⟨L_ρ, hL_ρ_nn, hρ_lip⟩ := exists_lipschitz_on_closedBall hρ_cd p δ
  obtain ⟨c_α, hc_α_def⟩ : ∃ c_α : ℝ, c_α = ‖α₀ p‖ / 2 := ⟨_, rfl⟩
  have hc_α_pos : 0 < c_α := by
    rw [hc_α_def]
    exact div_pos (norm_pos_iff.mpr hα₀_p_ne) two_pos
  obtain ⟨r_in, hr_in_def⟩ : ∃ r_in : ℝ, r_in = min (δ / 2) (c_α / (L_α + 1)) := ⟨_, rfl⟩
  have hr_in_pos : 0 < r_in := by
    rw [hr_in_def]
    exact lt_min (by positivity) (div_pos hc_α_pos (by linarith))
  have hr_in_le_half : r_in ≤ δ / 2 := hr_in_def ▸ min_le_left _ _
  have hr_in_le_δ : r_in ≤ δ := hr_in_le_half.trans (by linarith)
  have hα₀_ge_on : ∀ z ∈ Metric.closedBall p r_in, c_α ≤ ‖α₀ z‖ := by
    intro z hz
    have hz_δ : z ∈ Metric.closedBall p δ := Metric.closedBall_subset_closedBall hr_in_le_δ hz
    have hdist_le : ‖z - p‖ ≤ c_α / (L_α + 1) := by
      rw [Metric.mem_closedBall, dist_eq_norm] at hz
      exact hz.trans (hr_in_def ▸ min_le_right _ _)
    have hlip_z : ‖α₀ z - α₀ p‖ ≤ c_α := by
      calc ‖α₀ z - α₀ p‖
          ≤ L_α * ‖z - p‖ := hα₀_lip p (Metric.mem_closedBall_self hδ.le) z hz_δ
        _ ≤ L_α * (c_α / (L_α + 1)) := mul_le_mul_of_nonneg_left hdist_le hL_α_nn
        _ ≤ (L_α + 1) * (c_α / (L_α + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hc_α_pos.le (by linarith))
        _ = c_α := mul_div_cancel₀ c_α (by linarith)
    have hrev : ‖α₀ p‖ - ‖α₀ z‖ ≤ ‖α₀ z - α₀ p‖ := by
      rw [norm_sub_rev]; exact norm_sub_norm_le _ _
    linarith [hc_α_def]
  obtain ⟨c_y, hc_y_pos, hboxX⟩ :=
    boxX_setup hn b hb0' hM₀ hr_in_pos hr_in_le_δ hρ_upper
  obtain ⟨η_h, hη_h_pos, hη_h_le, hboxH⟩ :=
    boxH_setup hn b hb0' hb1' hidx_ne hL_ρ_nn
  obtain ⟨r_diff, hr_diff_def⟩ : ∃ r_diff : ℝ, r_diff = (c_α * η_h / 16) * Real.exp (-2) :=
    ⟨_, rfl⟩
  have hr_diff_pos : 0 < r_diff := by rw [hr_diff_def]; positivity
  obtain ⟨t₀, ht₀_def⟩ : ∃ t₀ : ℝ, t₀ = min (min 1 (1 / (16 * (M₀ + 1))))
      (min ((r_in / 2) ^ 2 / 5) (min (r_in / 2) ((c_α * η_h) / (16 * (L_α + 1))))) :=
    ⟨_, rfl⟩
  have ht₀_pos : 0 < t₀ := by
    rw [ht₀_def]
    exact lt_min (lt_min zero_lt_one (by positivity))
      (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have ht₀_le1 : t₀ ≤ 1 := by
    rw [ht₀_def]
    exact (min_le_left _ _).trans (min_le_left _ _)
  obtain ⟨c_vol, hc_vol_def⟩ :
      ∃ c_vol : ℝ, c_vol = ((2 * c_y) ^ (2 * n - 1)) * ((1 / 2) * η_h ^ (2 * n)) := ⟨_, rfl⟩
  have hc_vol_pos : 0 < c_vol := by rw [hc_vol_def]; positivity
  refine ⟨r_diff, t₀, c_vol, hr_diff_pos, ht₀_pos, ht₀_le1, hc_vol_pos, fun {t} ht ht_le => ?_⟩
  have ht1 : t ≤ 1 := ht_le.trans ht₀_le1
  have ht_le' := ht_le
  rw [ht₀_def] at ht_le'
  have ht_M₀ : t ≤ 1 / (16 * (M₀ + 1)) :=
    ht_le'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have ht_rin1 : t ≤ (r_in / 2) ^ 2 / 5 :=
    ht_le'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have ht_rin2 : t ≤ r_in / 2 :=
    ht_le'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have ht_Lα : t ≤ (c_α * η_h) / (16 * (L_α + 1)) :=
    ht_le'.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨X_t, hX_meas, hX_vol, hX_props⟩ := hboxX ht ht1 ht_M₀ ht_rin1
  obtain ⟨H_t, hH_meas, hH_vol, hH_props⟩ := hboxH ht
  have hvol_prod : volume X_t * volume H_t =
      ENNReal.ofReal (c_vol * (t * (Real.sqrt t) ^ (2 * n - 1)) * t ^ (2 * n)) := by
    have hnnX : 0 ≤ (2 * c_y) ^ (2 * n - 1) * (t * (Real.sqrt t) ^ (2 * n - 1)) := by positivity
    rw [hX_vol, hH_vol, ← ENNReal.ofReal_mul hnnX]
    congr 1; rw [hc_vol_def]; ring
  have hXD : X_t ⊆ D := by
    intro x hx
    obtain ⟨hx_rin, hx_ρ, _⟩ := hX_props x hx
    have hx_ball : x ∈ Metric.ball p (3 * δ / 2) := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith [hr_in_le_δ, hr_in_pos, hδ]
    exact (hρ_iff x hx_ball).mpr (by linarith)
  have hH_norm : ∀ h ∈ H_t, 0 < ‖h‖ ∧ ‖h‖ ≤ t := by
    intro h hh
    obtain ⟨hh_pos, hh_le, _, _⟩ := hH_props h hh
    exact ⟨hh_pos, hh_le.trans (div_le_self ht.le (by linarith))⟩
  have hXH_rin : ∀ x ∈ X_t, ∀ h ∈ H_t, x + h ∈ Metric.closedBall p r_in := by
    intro x hx h hh
    rw [Metric.mem_closedBall, dist_eq_norm, show x + h - p = (x - p) + h by abel]
    have hx_le := (hX_props x hx).1
    have hh_le := (hH_norm h hh).2
    have htri := norm_add_le (x - p) h
    linarith
  have hXHD : ∀ x ∈ X_t, ∀ h ∈ H_t, x + h ∈ D := by
    intro x hx h hh
    obtain ⟨hx_rin, hx_ρ, _⟩ := hX_props x hx
    obtain ⟨_, hh_le, _, _⟩ := hH_props h hh
    have hx_δ : x ∈ Metric.closedBall p δ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      linarith [hr_in_le_δ, hr_in_pos]
    have hxh_δ : x + h ∈ Metric.closedBall p δ :=
      Metric.closedBall_subset_closedBall hr_in_le_δ (hXH_rin x hx h hh)
    have hxh_ball : x + h ∈ Metric.ball p (3 * δ / 2) :=
      Metric.closedBall_subset_ball (by linarith) hxh_δ
    have hlip_ρ : ‖ρ (x + h) - ρ x‖ ≤ t / 8 := by
      calc ‖ρ (x + h) - ρ x‖
          ≤ L_ρ * ‖(x + h) - x‖ := hρ_lip x hx_δ (x + h) hxh_δ
        _ = L_ρ * ‖h‖ := by rw [add_sub_cancel_left]
        _ ≤ L_ρ * (t / (8 * (L_ρ + 1))) := mul_le_mul_of_nonneg_left hh_le hL_ρ_nn
        _ ≤ (L_ρ + 1) * (t / (8 * (L_ρ + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg ht.le (by linarith))
        _ = t / 8 := by
            have hne : L_ρ + 1 ≠ 0 := by linarith
            field_simp
    have hρ_diff : ρ (x + h) - ρ x ≤ t / 8 := by
      rw [Real.norm_eq_abs] at hlip_ρ
      exact (le_abs_self _).trans hlip_ρ
    exact (hρ_iff (x + h) hxh_ball).mpr (by linarith)
  have hdiff : ∀ x ∈ X_t, ∀ h ∈ H_t, r_diff ≤
      ‖oscTestForm p ν δ hδ ρ k₀ k₁ t (singleIdx k₁) (x + h) -
        oscTestForm p ν δ hδ ρ k₀ k₁ t (singleIdx k₁) x‖ := by
    intro x hx h hh
    obtain ⟨hx_rin, _, hx_re⟩ := hX_props x hx
    obtain ⟨_, _, hh_re, hh_im⟩ := hH_props h hh
    have hx_in : x ∈ Metric.closedBall p r_in := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact hx_rin.trans (by linarith)
    have hxh_in : x + h ∈ Metric.closedBall p r_in := hXH_rin x hx h hh
    have hχ_x : (oscBump p δ hδ : Cn n → ℝ) x = 1 :=
      (oscBump p δ hδ).one_of_mem_closedBall
        (Metric.closedBall_subset_closedBall (by dsimp [oscBump]; exact hr_in_le_half) hx_in)
    have hχ_xh : (oscBump p δ hδ : Cn n → ℝ) (x + h) = 1 :=
      (oscBump p δ hδ).one_of_mem_closedBall
        (Metric.closedBall_subset_closedBall (by dsimp [oscBump]; exact hr_in_le_half) hxh_in)
    have hu_x : oscTestForm p ν δ hδ ρ k₀ k₁ t (singleIdx k₁) x = α₀ x * holoExp p ν t x := by
      unfold oscTestForm
      rw [oscAmp_singleIdx_k₁]
      simp [hχ_x, α₀]
    have hu_xh : oscTestForm p ν δ hδ ρ k₀ k₁ t (singleIdx k₁) (x + h) =
        α₀ (x + h) * holoExp p ν t (x + h) := by
      unfold oscTestForm
      rw [oscAmp_singleIdx_k₁]
      simp [hχ_xh, α₀]
    let z : ℂ := (t : ℂ)⁻¹ * ⟪ν, h⟫_ℂ
    have hexp_add : holoExp p ν t (x + h) = holoExp p ν t x * Complex.exp z := by
      unfold holoExp
      rw [show x + h - p = (x - p) + h by abel, inner_add_right, mul_add, Complex.exp_add]
    have hdecomp : oscTestForm p ν δ hδ ρ k₀ k₁ t (singleIdx k₁) (x + h) -
        oscTestForm p ν δ hδ ρ k₀ k₁ t (singleIdx k₁) x =
        (α₀ x * (Complex.exp z - 1) + (α₀ (x + h) - α₀ x) * Complex.exp z) *
          holoExp p ν t x := by
      rw [hu_xh, hu_x, hexp_add]
      ring
    have hz_div : z = ⟪ν, h⟫_ℂ / (t : ℂ) := inv_mul_eq_div _ _
    have hz_re : z.re = (⟪ν, h⟫_ℂ).re / t := by rw [hz_div, Complex.div_ofReal_re]
    have hz_im : z.im = (⟪ν, h⟫_ℂ).im / t := by rw [hz_div, Complex.div_ofReal_im]
    have hz_re_ge : -1 / 2 ≤ z.re := by
      rw [hz_re, le_div_iff₀ ht]
      exact (mul_le_mul_of_nonneg_right (by linarith [hη_h_le]) ht.le).trans hh_re.1
    have hz_re_le0 : z.re ≤ 0 := by
      rw [hz_re]
      exact div_nonpos_of_nonpos_of_nonneg hh_re.2 ht.le
    have hz_im_ge : η_h / 2 ≤ z.im := by
      rw [hz_im, le_div_iff₀ ht]
      exact hh_im.1
    have hz_im_le : z.im ≤ 1 / 2 := by
      rw [hz_im, div_le_iff₀ ht]
      exact hh_im.2.trans (mul_le_mul_of_nonneg_right (by linarith [hη_h_le]) ht.le)
    have hexp_diff : η_h / 8 ≤ ‖Complex.exp z - 1‖ := by
      have h1 := norm_exp_sub_one_ge hz_re_ge (by linarith) hz_im_le
      linarith
    have hmain_term : c_α * η_h / 8 ≤ ‖α₀ x * (Complex.exp z - 1)‖ := by
      rw [norm_mul]
      calc c_α * η_h / 8 = c_α * (η_h / 8) := by ring
        _ ≤ ‖α₀ x‖ * ‖Complex.exp z - 1‖ :=
            mul_le_mul (hα₀_ge_on x hx_in) hexp_diff (by positivity) (norm_nonneg _)
    have herr_term : ‖(α₀ (x + h) - α₀ x) * Complex.exp z‖ ≤ c_α * η_h / 16 := by
      rw [norm_mul]
      have hexp_le1 : ‖Complex.exp z‖ ≤ 1 := by
        rw [Complex.norm_exp]
        exact Real.exp_le_one_iff.mpr hz_re_le0
      have hx_δ : x ∈ Metric.closedBall p δ :=
        Metric.closedBall_subset_closedBall hr_in_le_δ hx_in
      have hxh_δ : x + h ∈ Metric.closedBall p δ :=
        Metric.closedBall_subset_closedBall hr_in_le_δ hxh_in
      have hα_diff : ‖α₀ (x + h) - α₀ x‖ ≤ c_α * η_h / 16 := by
        calc ‖α₀ (x + h) - α₀ x‖
            ≤ L_α * ‖(x + h) - x‖ := hα₀_lip x hx_δ (x + h) hxh_δ
          _ = L_α * ‖h‖ := by rw [add_sub_cancel_left]
          _ ≤ L_α * t := mul_le_mul_of_nonneg_left (hH_norm h hh).2 hL_α_nn
          _ ≤ (L_α + 1) * t := mul_le_mul_of_nonneg_right (by linarith) ht.le
          _ ≤ (L_α + 1) * ((c_α * η_h) / (16 * (L_α + 1))) :=
              mul_le_mul_of_nonneg_left ht_Lα (by linarith)
          _ = c_α * η_h / 16 := by
              have hne : L_α + 1 ≠ 0 := by linarith
              field_simp
      exact (mul_le_of_le_one_right (norm_nonneg _) hexp_le1).trans hα_diff
    have hfactor1 : c_α * η_h / 16 ≤
        ‖α₀ x * (Complex.exp z - 1) + (α₀ (x + h) - α₀ x) * Complex.exp z‖ := by
      let A : ℂ := α₀ x * (Complex.exp z - 1)
      let B_err : ℂ := (α₀ (x + h) - α₀ x) * Complex.exp z
      have htri : ‖A‖ ≤ ‖A + B_err‖ + ‖B_err‖ := by
        simpa [add_neg_cancel_right, norm_neg] using norm_add_le (A + B_err) (-B_err)
      linarith
    have hfactor2 : Real.exp (-2) ≤ ‖holoExp p ν t x‖ := by
      rw [norm_holoExp]
      apply Real.exp_le_exp.mpr
      rw [le_div_iff₀ ht]
      linarith
    rw [hr_diff_def, hdecomp, norm_mul]
    exact mul_le_mul hfactor1 hfactor2 (Real.exp_pos _).le (norm_nonneg _)
  exact ⟨X_t, H_t, hX_meas, hH_meas, hvol_prod, hXD, hXHD, hH_norm, hdiff⟩

private lemma oscFormL2_lower_bound {n : ℕ} (hn : 2 ≤ n) {D : Set (Cn n)} (hD_open : IsOpen D)
    {σ : ℝ} (hσ_01 : 0 < σ ∧ σ < 1)
    {p ν : Cn n} {δ M₀ : ℝ} (hν : ‖ν‖ = 1) (hδ : 0 < δ) (hM₀ : 0 ≤ M₀)
    {ρ : Cn n → ℝ} (hρ_cd : ContDiff ℝ ∞ ρ)
    (hρ_df : ∀ w : Cn n, fderiv ℝ ρ p w = (⟪ν, w⟫_ℂ).re)
    (hρ_iff : ∀ x ∈ Metric.ball p (3 * δ / 2), x ∈ D ↔ ρ x < 0)
    (hρ_upper : ∀ x ∈ Metric.closedBall p δ, ρ x ≤ (⟪ν, x - p⟫_ℂ).re + M₀ * ‖x - p‖ ^ 2)
    {k₀ k₁ : Fin n} (hν_k₀ : ν.ofLp k₀ ≠ 0) :
    ∃ (c_low t₀ : ℝ), 0 < c_low ∧ 0 < t₀ ∧ t₀ ≤ 1 ∧
      ∀ {t : ℝ}, 0 < t → t ≤ t₀ →
        ENNReal.ofReal (c_low * t ^ (-2 * σ) * (t * (Real.sqrt t) ^ (2 * n - 1))) ≤
          restrSobolevNormSq D σ (oscFormL2 hD_open p ν hδ hρ_cd k₀ k₁ t) := by
  obtain ⟨_, _, c₂, _, _, hc₂_pos, _, hgag⟩ := Cited.gagliardo_equiv (by omega : 1 ≤ n) σ hσ_01
  obtain ⟨r_diff, t₀, c_vol, hr_diff_pos, ht₀_pos, ht₀_le1, hc_vol_pos, hboxes⟩ :=
    oscTestForm_box_setup hn hν hδ hM₀ hρ_cd hρ_df hρ_iff hρ_upper (k₁ := k₁) hν_k₀
  let c_low : ℝ := c₂⁻¹ * r_diff ^ 2 * c_vol
  have hc_low_pos : 0 < c_low := by positivity
  refine ⟨c_low, t₀, hc_low_pos, ht₀_pos, ht₀_le1, fun {t} ht ht_le => ?_⟩
  obtain ⟨X_t, H_t, hX_meas, hH_meas, hvol_prod, hXD, hXHD, hH_norm, hdiff⟩ := hboxes ht ht_le
  let I₀ : MultiIdx n 1 := singleIdx k₁
  have hu_univ := isTestFn_oscTestForm p ν hδ hρ_cd k₀ k₁ t
  have huD_ae :
      (((oscFormL2 hD_open p ν hδ hρ_cd k₀ k₁ t).ofLp I₀ : L2Fn n) : Cn n → ℂ)
        =ᵐ[volume.restrict D] oscTestForm p ν δ hδ ρ k₀ k₁ t I₀ := by
    rw [show (oscFormL2 hD_open p ν hδ hρ_cd k₀ k₁ t).ofLp I₀ =
      restrictFn D hD_open.measurableSet
        (testFnToL2 (hu_univ I₀).1.continuous (hu_univ I₀).2.1) from rfl]
    filter_upwards [ae_restrict_of_ae (coeFn_restrictFn hD_open.measurableSet _),
      ae_restrict_of_ae (coeFn_testFnToL2 (hu_univ I₀).1.continuous (hu_univ I₀).2.1),
      ae_restrict_mem hD_open.measurableSet] with x hx1 hx2 hxD
    rw [hx1, Set.indicator_of_mem hxD, hx2]
  refine le_iInf₂ fun U hU => ?_
  let V : L2Fn n := U.ofLp I₀
  have hV_ae : (V : Cn n → ℂ) =ᵐ[volume.restrict D] oscTestForm p ν δ hδ ρ k₀ k₁ t I₀ :=
    (hU I₀).trans huD_ae
  have hbox := gagliardo_box_lower_bound (σ := σ) hD_open.measurableSet hX_meas hH_meas
    (by have : (0 : ℝ) ≤ n := Nat.cast_nonneg n; linarith [hσ_01.1])
    hr_diff_pos.le ht hV_ae hXD hXHD hH_norm hdiff
  let M_t : ℝ := t * (Real.sqrt t) ^ (2 * n - 1)
  have hlhs_eq : (ENNReal.ofReal (r_diff ^ 2 * t ^ (-(2 * (n : ℝ) + 2 * σ))) * volume X_t) *
      volume H_t = ENNReal.ofReal (r_diff ^ 2 * c_vol * t ^ (-2 * σ) * M_t) := by
    rw [mul_assoc, hvol_prod,
      ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg ht.le _))]
    congr 1
    have hpow_t : t ^ (-(2 * (n : ℝ) + 2 * σ)) * (t ^ (2 * n) : ℝ) = t ^ (-2 * σ) := by
      rw [← Real.rpow_natCast t (2 * n), ← Real.rpow_add ht]
      congr 1
      push_cast
      ring
    calc (r_diff ^ 2 * t ^ (-(2 * (n : ℝ) + 2 * σ))) * (c_vol * M_t * t ^ (2 * n))
        = r_diff ^ 2 * c_vol * (t ^ (-(2 * (n : ℝ) + 2 * σ)) * t ^ (2 * n)) * M_t := by ring
      _ = r_diff ^ 2 * c_vol * t ^ (-2 * σ) * M_t := by rw [hpow_t]
  rw [hlhs_eq] at hbox
  have hU_chain : ENNReal.ofReal (r_diff ^ 2 * c_vol * t ^ (-2 * σ) * M_t) ≤
      ENNReal.ofReal c₂ * sobolevNormSq σ 0 U := by
    calc ENNReal.ofReal (r_diff ^ 2 * c_vol * t ^ (-2 * σ) * M_t)
        ≤ gagliardoSeminormSqFn σ V := hbox
      _ ≤ ENNReal.ofReal (‖V‖ ^ 2) + gagliardoSeminormSqFn σ V := le_add_self
      _ ≤ ENNReal.ofReal c₂ * sobolevNormSqFn σ 0 V := (hgag V).2
      _ ≤ ENNReal.ofReal c₂ * sobolevNormSq σ 0 U := by
          gcongr
          unfold sobolevNormSq
          exact Finset.single_le_sum (f := fun I => sobolevNormSqFn σ 0 (U.ofLp I))
            (fun _ _ => zero_le) (Finset.mem_univ I₀)
  have hmul : ENNReal.ofReal c₂⁻¹ *
      ENNReal.ofReal (r_diff ^ 2 * c_vol * t ^ (-2 * σ) * M_t) ≤
      ENNReal.ofReal c₂⁻¹ * (ENNReal.ofReal c₂ * sobolevNormSq σ 0 U) := by
    gcongr
  have hlhs_c2 : ENNReal.ofReal c₂⁻¹ *
      ENNReal.ofReal (r_diff ^ 2 * c_vol * t ^ (-2 * σ) * M_t) =
      ENNReal.ofReal (c_low * t ^ (-2 * σ) * M_t) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc₂_pos.le)]
    congr 1; dsimp [c_low]; ring
  have hrhs_c2 : ENNReal.ofReal c₂⁻¹ * (ENNReal.ofReal c₂ * sobolevNormSq σ 0 U) =
      sobolevNormSq σ 0 U := by
    rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₂_pos.le),
      inv_mul_cancel₀ hc₂_pos.ne', ENNReal.ofReal_one, one_mul]
  rwa [hlhs_c2, hrhs_c2] at hmul

end Lem17_5Helpers

/-- [lem:upper-half-order] **Lemma 17.5** (The upper half-order bound). Let `D ⋐ ℂⁿ`, `n ≥ 2`, be
a bounded domain with `C^∞` boundary. A subelliptic estimate on `(0,1)`-forms cannot have gain
greater than `1/2`. -/
theorem lem_17_5 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hD : IsDomain D) (hs : HasSmoothBoundary D) (ε : ℝ) (hε : 1 / 2 < ε) :
    ¬ SubellipticEstimate D 0 ε := by
  rintro ⟨C_sub, hC_sub, hsub⟩
  -- Step 1: Reduce to an exponent `σ ∈ (1/2, 1)` with `σ ≤ ε`.
  let σ : ℝ := min ((1 / 2 + ε) / 2) (3 / 4)
  have hσ_gt : 1 / 2 < σ := by
    simp only [σ, lt_min_iff]
    constructor <;> linarith
  have hσ_lt : σ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hσ_le : σ ≤ ε := (min_le_left _ _).trans (by linarith)
  have hσ_01 : 0 < σ ∧ σ < 1 := ⟨by linarith, hσ_lt⟩
  -- Step 2: Outer-ball boundary point, normalized defining function, and oscillating family bounds.
  obtain ⟨p, R, ν, hp, hR, hν, houter⟩ := exists_outer_ball_pt hn hb hD
  obtain ⟨δ, ρ, M₀, hδ, hM₀, hρ_cd, _, hρ_df, hρ_iff, hρ_upper⟩ :=
    exists_normalized_defining hs hp hR hν houter
  obtain ⟨k₀, k₁, hk_ne, hν_k₀⟩ := exists_distinct_indices_of_norm_one hn hν
  obtain ⟨C_up, hC_up_pos, h_upper⟩ := oscFormL2_upper_bound hn hD.1 hR hν
    (fun x hx => houter x (subset_closure hx)) hδ hρ_cd hρ_df hρ_iff hk_ne
  obtain ⟨c_low, t₀, hc_low_pos, ht₀_pos, ht₀_le1, h_lower⟩ :=
    oscFormL2_lower_bound hn hD.1 hσ_01 hν hδ hM₀ hρ_cd hρ_df hρ_iff hρ_upper (k₁ := k₁) hν_k₀
  -- Step 3: Compare upper and lower bounds and send `t → 0⁺` against `2 * σ - 1 > 0`.
  have h_asymp : ∀ {t : ℝ}, 0 < t → t ≤ t₀ → c_low ≤ C_sub * C_up * t ^ (2 * σ - 1) := by
    intro t ht ht_le
    obtain ⟨hinV, hQ_up⟩ := h_upper ht (ht_le.trans ht₀_le1)
    let M_t : ℝ := t * (Real.sqrt t) ^ (2 * n - 1)
    have hMt_pos : 0 < M_t := by dsimp [M_t]; positivity
    let u_t : L2Form n 1 := oscFormL2 hD.1 p ν hδ hρ_cd k₀ k₁ t
    have henn : ENNReal.ofReal (c_low * t ^ (-2 * σ) * M_t) ≤
        ENNReal.ofReal (C_sub * (C_up * t⁻¹ * M_t)) := by
      calc ENNReal.ofReal (c_low * t ^ (-2 * σ) * M_t)
          ≤ restrSobolevNormSq D σ u_t := h_lower ht ht_le
        _ ≤ restrSobolevNormSq D ε u_t := restrSobolevNormSq_mono hσ_le D u_t
        _ ≤ ENNReal.ofReal (C_sub * (Qform D u_t + ‖u_t‖ ^ 2)) := hsub u_t hinV
        _ ≤ ENNReal.ofReal (C_sub * (C_up * t⁻¹ * M_t)) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hQ_up hC_sub.le)
    have h_real : c_low * t ^ (-2 * σ) * M_t ≤ (C_sub * C_up * t⁻¹) * M_t := by
      have h := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp henn
      linarith
    have h_cancel : c_low * t ^ (-2 * σ) ≤ C_sub * C_up * t⁻¹ :=
      le_of_mul_le_mul_right h_real hMt_pos
    have h_mul := mul_le_mul_of_nonneg_right h_cancel (Real.rpow_nonneg ht.le (2 * σ))
    have hlhs_pow : c_low * t ^ (-2 * σ) * t ^ (2 * σ) = c_low := by
      rw [mul_assoc c_low, ← Real.rpow_add ht]
      simp
    have hrhs_pow : C_sub * C_up * t⁻¹ * t ^ (2 * σ) = C_sub * C_up * t ^ (2 * σ - 1) := by
      rw [mul_assoc (C_sub * C_up), ← Real.rpow_neg_one, ← Real.rpow_add ht]
      congr 2
      ring
    linarith
  let γ : ℝ := 2 * σ - 1
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  let η₀ : ℝ := c_low / (2 * C_sub * C_up)
  have hη₀_pos : 0 < η₀ := by positivity
  let t_star : ℝ := min t₀ (η₀ ^ γ⁻¹)
  have ht_star_pos : 0 < t_star := lt_min ht₀_pos (Real.rpow_pos_of_pos hη₀_pos _)
  have hpow_le : t_star ^ γ ≤ η₀ := by
    calc t_star ^ γ
        ≤ (η₀ ^ γ⁻¹) ^ γ := Real.rpow_le_rpow ht_star_pos.le (min_le_right _ _) hγ_pos.le
      _ = η₀ ^ (γ⁻¹ * γ) := (Real.rpow_mul hη₀_pos.le _ _).symm
      _ = η₀ := by rw [inv_mul_cancel₀ hγ_pos.ne', Real.rpow_one]
  have hup_star : C_sub * C_up * t_star ^ γ ≤ c_low / 2 := by
    calc C_sub * C_up * t_star ^ γ
        ≤ C_sub * C_up * η₀ := mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = c_low / 2 := by
          dsimp [η₀]
          have h1 : C_sub ≠ 0 := hC_sub.ne'
          have h2 : C_up ≠ 0 := hC_up_pos.ne'
          field_simp
  have hlow_star : c_low ≤ C_sub * C_up * t_star ^ γ := h_asymp ht_star_pos (min_le_left _ _)
  linarith

end CConvexGromov.Paper
