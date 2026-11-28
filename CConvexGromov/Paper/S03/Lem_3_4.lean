import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.Sobolev
import CConvexGromov.Cited.WzCollar
import CConvexGromov.Cited.SignedDistance
import CConvexGromov.Paper.S03.Lem_3_1
import CConvexGromov.Paper.S03.Thm_3_2
import CConvexGromov.Paper.S03.Lem_3_3
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 3: Lemma 3.4 (A smooth reference hypersurface)

Formalizes `[lem:reference]` from Section 3.1 of A. D. Sarkar,
*ℂ-convexity, Gromov hyperbolicity, finite type, and subelliptic estimates*.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Set
open scoped ContDiff InnerProductSpace NNReal

section Helpers

open Filter
open scoped Convolution Topology

-- Group 1: Compactness of boundary sublevel sets and Lipschitz bounds for C¹ maps

private lemma lem34_isCompact_bdist_le {n : ℕ} (hn : 1 ≤ n) {U : Set (Cn n)}
    (hb : Bornology.IsBounded U) (hD : IsDomain U) (c : ℝ) :
    IsCompact {x : Cn n | bdist U x ≤ c} := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨p₀, hp₀⟩ := frontier_nonempty_of_isBounded hn hD.nonempty hb
  have hcl : IsClosed {x : Cn n | bdist U x ≤ c} :=
    isClosed_le (continuous_bdist U) continuous_const
  let R : ℝ := Metric.diam (closure U) + (max c 0 + 1)
  refine (isCompact_closedBall p₀ R).of_isClosed_subset hcl fun x hx => ?_
  have hlt : bdist U x < max c 0 + 1 := by
    have hc_le : c ≤ max c 0 := le_max_left c 0
    change bdist U x ≤ c at hx
    linarith
  obtain ⟨q, hq, hdist_xq⟩ := (Metric.infDist_lt_iff ⟨p₀, hp₀⟩).mp hlt
  have hdist_qp₀ : dist q p₀ ≤ Metric.diam (closure U) :=
    Metric.dist_le_diam_of_mem hb.closure (frontier_subset_closure hq) (frontier_subset_closure hp₀)
  rw [Metric.mem_closedBall]
  linarith [dist_triangle x q p₀]

private lemma lem34_isCompact_frontier {n : ℕ} (hn : 1 ≤ n) {U : Set (Cn n)}
    (hb : Bornology.IsBounded U) (hD : IsDomain U) :
    IsCompact (frontier U) :=
  (lem34_isCompact_bdist_le hn hb hD 0).of_isClosed_subset isClosed_frontier
    (fun _ hp => (bdist_eq_zero_of_mem_frontier hp).le)

private lemma lem34_local_lipschitz_of_contDiffOn_one {E F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {V : Set E} (hV : IsOpen V) {g : E → F'} (hg : ContDiffOn ℝ 1 g V)
    {x : E} (hx : x ∈ V) :
    ∃ r > 0, ∃ L : ℝ≥0, Metric.ball x r ⊆ V ∧ LipschitzOnWith L g (Metric.ball x r) := by
  let L : ℝ≥0 := ‖fderiv ℝ g x‖₊ + 1
  have hlt : ‖fderiv ℝ g x‖₊ < L := lt_add_one _
  have hcont_fd : ContinuousAt (fderiv ℝ g) x :=
    (hg.continuousOn_fderiv_of_isOpen hV le_rfl).continuousAt (hV.mem_nhds hx)
  have hev : ∀ᶠ y in 𝓝 x, y ∈ V ∧ ‖fderiv ℝ g y‖₊ < L :=
    Filter.inter_mem (hV.mem_nhds hx) (hcont_fd.nnnorm.eventually (gt_mem_nhds hlt))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hev
  refine ⟨r, hr, L, fun y hy => (hsub hy).1, ?_⟩
  exact (convex_ball x r).lipschitzOnWith_of_nnnorm_fderiv_le
    (fun y hy => (hg.contDiffAt (hV.mem_nhds (hsub hy).1)).differentiableAt one_ne_zero)
    (fun y hy => (hsub hy).2.le)

private lemma lem34_exists_lipschitzOnWith {E F' : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F'] [NormedSpace ℝ F']
    {V K : Set E} (hV : IsOpen V) (hK : IsCompact K) (hKV : K ⊆ V)
    {g : E → F'} (hg : ContDiffOn ℝ 1 g V) :
    ∃ L : ℝ≥0, LipschitzOnWith L g K := by
  rcases K.eq_empty_or_nonempty with rfl | hK_ne
  · exact ⟨0, by simp⟩
  have hloc : ∀ x ∈ K, ∃ r > 0, ∃ L : ℝ≥0, LipschitzOnWith L g (Metric.ball x r) := by
    intro x hx
    obtain ⟨r, hr, L, _, hlip⟩ := lem34_local_lipschitz_of_contDiffOn_one hV hg (hKV hx)
    exact ⟨r, hr, L, hlip⟩
  choose! rOf hrOf LOf hLipOf using hloc
  have hnhds : ∀ x ∈ K, Metric.ball x (rOf x / 2) ∈ 𝓝 x :=
    fun x hx => Metric.ball_mem_nhds x (half_pos (hrOf x hx))
  obtain ⟨t, htK, ht_cov⟩ := hK.elim_nhds_subcover (fun x => Metric.ball x (rOf x / 2)) hnhds
  have ht_ne : t.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hK_ne
    rcases mem_iUnion₂.mp (ht_cov hx₀) with ⟨x, hxt, _⟩
    exact ⟨x, hxt⟩
  let δ : ℝ := t.inf' ht_ne (fun x => rOf x / 2)
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff ht_ne).mpr fun x hxt => half_pos (hrOf x (htK x hxt))
  let L₁ : ℝ≥0 := t.sup LOf
  have hgK_bdd : Bornology.IsBounded (g '' K) :=
    (hK.image_of_continuousOn (hg.continuousOn.mono hKV)).isBounded
  let D : ℝ := max 0 (Metric.diam (g '' K))
  have hD_nn : 0 ≤ D := le_max_left _ _
  let L₂ : ℝ≥0 := ⟨D / δ, div_nonneg hD_nn hδ_pos.le⟩
  refine ⟨max L₁ L₂, LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  rcases lt_or_ge (dist y z) δ with hlt | hge
  · rcases mem_iUnion₂.mp (ht_cov hy) with ⟨x, hxt, hy_ball⟩
    have hxK : x ∈ K := htK x hxt
    have hδ_le : δ ≤ rOf x / 2 := Finset.inf'_le _ hxt
    have hy_full : y ∈ Metric.ball x (rOf x) :=
      Metric.ball_subset_ball (half_le_self (hrOf x hxK).le) hy_ball
    have hz_full : z ∈ Metric.ball x (rOf x) := by
      rw [Metric.mem_ball] at hy_ball ⊢
      rw [dist_comm] at hlt
      linarith [dist_triangle z y x]
    have hlip_yz := (lipschitzOnWith_iff_dist_le_mul.mp (hLipOf x hxK)) y hy_full z hz_full
    have hL_le : (LOf x : ℝ) ≤ ((max L₁ L₂ : ℝ≥0) : ℝ) :=
      NNReal.coe_le_coe.mpr ((Finset.le_sup hxt).trans (le_max_left L₁ L₂))
    exact hlip_yz.trans (mul_le_mul_of_nonneg_right hL_le dist_nonneg)
  · have hdiam : dist (g y) (g z) ≤ D :=
      (Metric.dist_le_diam_of_mem hgK_bdd (mem_image_of_mem g hy) (mem_image_of_mem g hz)).trans
        (le_max_right _ _)
    have hL₂_le : D / δ ≤ ((max L₁ L₂ : ℝ≥0) : ℝ) := by
      change (L₂ : ℝ) ≤ ((max L₁ L₂ : ℝ≥0) : ℝ)
      exact NNReal.coe_le_coe.mpr (le_max_right L₁ L₂)
    calc dist (g y) (g z) ≤ D := hdiam
      _ = (D / δ) * δ := by field_simp [hδ_pos.ne']
      _ ≤ (D / δ) * dist y z := mul_le_mul_of_nonneg_left hge (div_nonneg hD_nn hδ_pos.le)
      _ ≤ ((max L₁ L₂ : ℝ≥0) : ℝ) * dist y z := mul_le_mul_of_nonneg_right hL₂_le dist_nonneg

private lemma lem34_lipschitzOnWith_mono_coef {α β : Type*} [PseudoEMetricSpace α]
    [PseudoEMetricSpace β] {K₁ K₂ : ℝ≥0} {f : α → β} {s : Set α}
    (hf : LipschitzOnWith K₁ f s) (hK : K₁ ≤ K₂) :
    LipschitzOnWith K₂ f s :=
  fun _ hx _ hy => (hf hx hy).trans (mul_le_mul_of_nonneg_right (mod_cast hK) zero_le)

-- Group 2: Tubular nearest-point retraction and normal-ray gradient identity

private noncomputable def lem34_collarProj {n : ℕ} (U : Set (Cn n)) (x : Cn n) : Cn n :=
  x - (signedDist U x : ℂ) • realGrad (signedDist U) x

private lemma lem34_contDiffOn_collarProj {n : ℕ} {U : Set (Cn n)} {r : ℝ}
    (hcd : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r)) :
    ContDiffOn ℝ 1 (lem34_collarProj U) (tubularNbhd U r) := by
  have hsd1 : ContDiffOn ℝ 1 (signedDist U) (tubularNbhd U r) := hcd.of_le (by norm_num)
  have hnu1 : ContDiffOn ℝ 1 (outwardUnitNormal U) (tubularNbhd U r) :=
    contDiffOn_outwardUnitNormal le_rfl hcd
  have heq : lem34_collarProj U = fun x => x - signedDist U x • outwardUnitNormal U x := by
    ext x k
    simp [lem34_collarProj, outwardUnitNormal, Complex.coe_smul]
  rw [heq]
  exact contDiffOn_id.sub (hsd1.smul hnu1)

private lemma lem34_ray_signedDist_and_grad {n : ℕ} {U : Set (Cn n)} {r₀ : ℝ}
    (hr₀ : 0 < r₀)
    (hcd : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r₀))
    (hunit : ∀ x ∈ tubularNbhd U r₀, ‖realGrad (signedDist U) x‖ = 1)
    (hray : ∀ p ∈ frontier U, ∀ s : ℝ, |s| < r₀ →
      signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s)
    {p : Cn n} (hp : p ∈ frontier U) {s : ℝ} (hs : |s| < r₀) :
    let z := p + (s : ℂ) • outwardUnitNormal U p
    signedDist U z = s ∧
      bdist U z = |s| ∧
      z ∈ tubularNbhd U r₀ ∧
      realGrad (signedDist U) z = outwardUnitNormal U p ∧
      lem34_collarProj U z = p := by
  intro z
  have hsd : signedDist U z = s := hray p hp s hs
  have hbd : bdist U z = |s| := by rw [← abs_signedDist, hsd]
  have hz_tub : z ∈ tubularNbhd U r₀ := (mem_tubularNbhd_iff U r₀ z).mpr ⟨⟨p, hp⟩, hbd ▸ hs⟩
  have hp_tub : p ∈ tubularNbhd U r₀ := frontier_subset_tubularNbhd hr₀ hp
  let φ : ℝ → Cn n := fun u => p + (u : ℂ) • outwardUnitNormal U p
  have hφ_at : φ s = z := rfl
  have h_ev : (signedDist U ∘ φ) =ᶠ[𝓝 s] id := by
    filter_upwards [isOpen_Ioo.mem_nhds (abs_lt.mp hs)] with u hu
    exact hray p hp u (abs_lt.mpr hu)
  have hd_id : HasDerivAt (signedDist U ∘ φ) 1 s :=
    (hasDerivAt_id s).congr_of_eventuallyEq h_ev
  have hd_sd : DifferentiableAt ℝ (signedDist U) z :=
    (hcd.contDiffAt ((isOpen_tubularNbhd U r₀).mem_nhds hz_tub)).differentiableAt (by norm_num)
  have hd_φ : HasDerivAt φ (outwardUnitNormal U p) s := by
    have heq : φ = fun u : ℝ => p + u • outwardUnitNormal U p := by
      ext u k
      simp [φ]
    rw [heq]
    simpa using ((hasDerivAt_id s).smul_const (outwardUnitNormal U p)).const_add p
  have hd_sd' : HasFDerivAt (signedDist U) (fderiv ℝ (signedDist U) z) (φ s) := by
    rw [hφ_at]
    exact hd_sd.hasFDerivAt
  have hd_comp : HasDerivAt (signedDist U ∘ φ)
      (fderiv ℝ (signedDist U) z (outwardUnitNormal U p)) s :=
    hd_sd'.comp_hasDerivAt s hd_φ
  have hinner_eq : (⟪realGrad (signedDist U) z, outwardUnitNormal U p⟫_ℂ).re = 1 := by
    rw [re_inner_realGrad]
    exact hd_comp.unique hd_id
  have hnorm_z : ‖realGrad (signedDist U) z‖ = 1 := hunit z hz_tub
  have hnorm_p : ‖outwardUnitNormal U p‖ = 1 := hunit p hp_tub
  have hsq_zero : ‖realGrad (signedDist U) z - outwardUnitNormal U p‖ ^ 2 = 0 := by
    set g₁ := realGrad (signedDist U) z
    set g₂ := outwardUnitNormal U p
    have hself : ∀ w : Cn n, (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := fun w => by
      rw [inner_self_eq_norm_sq_to_K]
      simp [sq]
    have hsym : (⟪g₂, g₁⟫_ℂ).re = (⟪g₁, g₂⟫_ℂ).re := by
      rw [← inner_conj_symm g₂ g₁, Complex.conj_re]
    calc ‖g₁ - g₂‖ ^ 2
        = (⟪g₁ - g₂, g₁ - g₂⟫_ℂ).re := (hself _).symm
      _ = (⟪g₁, g₁⟫_ℂ).re - (⟪g₁, g₂⟫_ℂ).re - ((⟪g₂, g₁⟫_ℂ).re - (⟪g₂, g₂⟫_ℂ).re) := by
          rw [inner_sub_left, inner_sub_right, inner_sub_right]
          simp only [Complex.sub_re]
      _ = ‖g₁‖ ^ 2 - 2 * (⟪g₁, g₂⟫_ℂ).re + ‖g₂‖ ^ 2 := by
          rw [hself g₁, hself g₂, hsym]
          ring
      _ = 0 := by
          rw [hnorm_z, hnorm_p, hinner_eq]
          ring
  have hgrad_eq : realGrad (signedDist U) z = outwardUnitNormal U p :=
    sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq_zero))
  refine ⟨hsd, hbd, hz_tub, hgrad_eq, ?_⟩
  unfold lem34_collarProj
  rw [hsd, hgrad_eq]
  exact add_sub_cancel_right p _

-- Group 3: Convolution cutoff and mollification of signedDist

private lemma lem34_exists_smooth_signedDist_approx {n : ℕ} (hn : 1 ≤ n) {U : Set (Cn n)}
    (hb : Bornology.IsBounded U) (hD : IsDomain U) {r₀ r₁ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_4 : 4 * r₁ = r₀)
    (hsd_c2 : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r₀)) :
    ∃ d_tilde : Cn n → ℝ,
      ContDiff ℝ ∞ d_tilde ∧
      (∀ x : Cn n, bdist U x ≤ 2 * r₁ →
        |d_tilde x - signedDist U x| < min (1 / 8) (r₁ / 8)) ∧
      (∀ x : Cn n, bdist U x ≤ 2 * r₁ →
        ‖fderiv ℝ d_tilde x - fderiv ℝ (signedDist U) x‖ < 1 / 4) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  have : FiniteDimensional ℝ (Cn n) := Module.Finite.trans ℂ (Cn n)
  have hfr_ne : (frontier U).Nonempty := frontier_nonempty_of_isBounded hn hD.nonempty hb
  let μ : Measure (Cn n) := MeasureSpace.volume (α := Cn n)
  -- Step 1: Smooth cutoff χ equal to 1 on {bdist ≤ 5 r₁ / 2} and supported in {bdist ≤ 23 r₁ / 8}
  let K_ind : Set (Cn n) := {x : Cn n | bdist U x ≤ 11 * r₁ / 4}
  have hK_ind : IsCompact K_ind := lem34_isCompact_bdist_le hn hb hD (11 * r₁ / 4)
  let g_ind : Cn n → ℝ := K_ind.indicator (fun _ => (1 : ℝ))
  have hg_ind_int : Integrable g_ind μ :=
    (integrable_indicator_iff hK_ind.isClosed.measurableSet).mpr
      (integrableOn_const hK_ind.measure_lt_top.ne)
  let ψ₀ : ContDiffBump (0 : Cn n) := ⟨r₁ / 16, r₁ / 8, by positivity, by linarith⟩
  let χ : Cn n → ℝ := (ψ₀.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] g_ind
  have hχ_smooth : ContDiff ℝ ∞ χ :=
    ψ₀.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (ψ₀.contDiff_normed (n := ⊤)) hg_ind_int.locallyIntegrable
  have hsupp_ψ₀ : Function.support (ψ₀.normed μ) ⊆ Metric.ball (0 : Cn n) (r₁ / 8) := by
    rw [ψ₀.support_normed_eq]
  have hχ_one : ∀ x : Cn n, bdist U x ≤ 5 * r₁ / 2 → χ x = 1 := by
    intro x hx
    have hx_mem : x ∈ K_ind := by
      change bdist U x ≤ 11 * r₁ / 4
      linarith
    have hg_x : g_ind x = 1 := Set.indicator_of_mem hx_mem _
    have hconst : ∀ y ∈ Metric.ball x (r₁ / 8), g_ind y = g_ind x := by
      intro y hy
      rw [Metric.mem_ball] at hy
      have hbd_diff : |bdist U y - bdist U x| ≤ dist y x := abs_bdist_sub_bdist_le U y x
      have hy_mem : y ∈ K_ind := by
        change bdist U y ≤ 11 * r₁ / 4
        linarith [(abs_le.mp hbd_diff).2]
      have hg_y : g_ind y = 1 := Set.indicator_of_mem hy_mem _
      rw [hg_y, hg_x]
    calc χ x
        = ∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (ψ₀.normed μ t) (g_ind x) ∂μ :=
            MeasureTheory.convolution_eq_right' (ContinuousLinearMap.lsmul ℝ ℝ) hsupp_ψ₀ hconst
      _ = ∫ t, ψ₀.normed μ t ∂μ := by simp [hg_x]
      _ = 1 := ψ₀.integral_normed
  have hχ_zero : ∀ x : Cn n, 23 * r₁ / 8 ≤ bdist U x → χ x = 0 := by
    intro x hx
    have hx_not : x ∉ K_ind := by
      change ¬ bdist U x ≤ 11 * r₁ / 4
      linarith
    have hg_x : g_ind x = 0 := Set.indicator_of_notMem hx_not _
    have hconst : ∀ y ∈ Metric.ball x (r₁ / 8), g_ind y = g_ind x := by
      intro y hy
      rw [Metric.mem_ball] at hy
      have hbd_diff : |bdist U y - bdist U x| ≤ dist y x := abs_bdist_sub_bdist_le U y x
      have hy_not : y ∉ K_ind := by
        change ¬ bdist U y ≤ 11 * r₁ / 4
        linarith [(abs_le.mp hbd_diff).1]
      have hg_y : g_ind y = 0 := Set.indicator_of_notMem hy_not _
      rw [hg_y, hg_x]
    calc χ x
        = ∫ t, (ContinuousLinearMap.lsmul ℝ ℝ) (ψ₀.normed μ t) (g_ind x) ∂μ :=
            MeasureTheory.convolution_eq_right' (ContinuousLinearMap.lsmul ℝ ℝ) hsupp_ψ₀ hconst
      _ = 0 := by simp [hg_x]
  have htsupp_χ : tsupport χ ⊆ {x : Cn n | bdist U x ≤ 23 * r₁ / 8} :=
    closure_minimal
      (fun x hx => le_of_not_gt fun hgt => hx (hχ_zero x hgt.le))
      (isClosed_le (continuous_bdist U) continuous_const)
  have hχ_cs : HasCompactSupport χ :=
    (lem34_isCompact_bdist_le hn hb hD (23 * r₁ / 8)).of_isClosed_subset
      (isClosed_tsupport χ) htsupp_χ
  -- Step 2: Cut-off signed distance d₀ = χ * signedDist U (globally C² and compactly supported)
  let d₀ : Cn n → ℝ := fun x => χ x * signedDist U x
  have hd₀_cs : HasCompactSupport d₀ :=
    hχ_cs.of_isClosed_subset (isClosed_tsupport d₀)
      (closure_mono fun x hx h0 => hx (by simp [d₀, h0]))
  have hd₀_c2 : ContDiff ℝ 2 d₀ := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ tubularNbhd U (3 * r₁)
    · have hx_r₀ : x ∈ tubularNbhd U r₀ := by
        rw [mem_tubularNbhd_iff] at hx ⊢
        exact ⟨hfr_ne, by linarith [hx.2]⟩
      exact ((hχ_smooth.of_le (by simp)).contDiffAt).mul
        (hsd_c2.contDiffAt ((isOpen_tubularNbhd U r₀).mem_nhds hx_r₀))
    · have hx_not_ts : x ∉ tsupport χ := by
        intro hts
        apply hx
        rw [mem_tubularNbhd_iff]
        have hbd : bdist U x ≤ 23 * r₁ / 8 := htsupp_χ hts
        exact ⟨hfr_ne, by linarith⟩
      have hev : d₀ =ᶠ[𝓝 x] 0 := by
        filter_upwards [(isClosed_tsupport χ).isOpen_compl.mem_nhds hx_not_ts] with y hy
        have h0 : χ y = 0 := image_eq_zero_of_notMem_tsupport hy
        simp [d₀, h0]
      exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
  have hd₀_c1 : ContDiff ℝ 1 d₀ := hd₀_c2.of_le (by norm_num)
  have hd₀_agree : ∀ x : Cn n, bdist U x ≤ 9 * r₁ / 4 →
      d₀ x = signedDist U x ∧ fderiv ℝ d₀ x = fderiv ℝ (signedDist U) x := by
    intro x hx
    have hx_open : x ∈ tubularNbhd U (5 * r₁ / 2) := by
      rw [mem_tubularNbhd_iff]
      exact ⟨hfr_ne, by linarith⟩
    have hev : d₀ =ᶠ[𝓝 x] signedDist U := by
      filter_upwards [(isOpen_tubularNbhd U (5 * r₁ / 2)).mem_nhds hx_open] with y hy
      rw [mem_tubularNbhd_iff] at hy
      simp [d₀, hχ_one y hy.2.le]
    exact ⟨hev.self_of_nhds, hev.fderiv_eq⟩
  -- Step 3: Uniform continuity of d₀ and fderiv ℝ d₀ on K₃ = {bdist ≤ 9 r₁ / 4}
  let K₃ : Set (Cn n) := {z : Cn n | bdist U z ≤ 9 * r₁ / 4}
  have hK₃ : IsCompact K₃ := lem34_isCompact_bdist_le hn hb hD (9 * r₁ / 4)
  let η₀ : ℝ := min (1 / 16) (r₁ / 16)
  have hη₀_pos : 0 < η₀ := lt_min (by norm_num) (by positivity)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hK₃.uniformContinuousOn_of_continuous hd₀_c2.continuous.continuousOn) η₀ hη₀_pos
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    Metric.uniformContinuousOn_iff.mp
      (hK₃.uniformContinuousOn_of_continuous (hd₀_c1.continuous_fderiv one_ne_zero).continuousOn)
      (1 / 8 : ℝ) (by norm_num)
  let ε : ℝ := min (r₁ / 4) (min δ₁ δ₂)
  have hε_pos : 0 < ε := lt_min (by positivity) (lt_min hδ₁_pos hδ₂_pos)
  have hε_r₁ : ε ≤ r₁ / 4 := min_le_left _ _
  have hε_δ₁ : ε ≤ δ₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hε_δ₂ : ε ≤ δ₂ := (min_le_right _ _).trans (min_le_right _ _)
  -- Step 4: Mollify d₀ with φ_ε.normed μ
  let φ_ε : ContDiffBump (0 : Cn n) := ⟨ε / 2, ε, half_pos hε_pos, half_lt_self hε_pos⟩
  let d_tilde : Cn n → ℝ := (φ_ε.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] d₀
  have hd_smooth : ContDiff ℝ ∞ d_tilde :=
    φ_ε.hasCompactSupport_normed.contDiff_convolution_left (ContinuousLinearMap.lsmul ℝ ℝ)
      (φ_ε.contDiff_normed (n := ⊤)) hd₀_c2.continuous.locallyIntegrable
  have hsupp_φ : Function.support (φ_ε.normed μ) ⊆ Metric.ball (0 : Cn n) ε := by
    rw [φ_ε.support_normed_eq]
  have hprecomp :
      (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).precompR (Cn n) =
        (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] (Cn n →L[ℝ] ℝ) →L[ℝ] (Cn n →L[ℝ] ℝ)) := by
    ext c A
    rfl
  have hfderiv_eq : ∀ x : Cn n,
      fderiv ℝ d_tilde x =
        ((φ_ε.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (fderiv ℝ d₀)) x := by
    intro x
    have hfd :=
      (hd₀_cs.hasFDerivAt_convolution_right (ContinuousLinearMap.lsmul ℝ ℝ)
        (φ_ε.integrable_normed (μ := μ)).locallyIntegrable hd₀_c1 x).fderiv
    rw [hprecomp] at hfd
    exact hfd
  refine ⟨d_tilde, hd_smooth, ?_, ?_⟩
  · intro x hx
    have hx_le9 : bdist U x ≤ 9 * r₁ / 4 := by linarith
    have hx_K₃ : x ∈ K₃ := hx_le9
    have hball_close : ∀ y ∈ Metric.ball x ε, dist (d₀ y) (d₀ x) ≤ η₀ := by
      intro y hy
      rw [Metric.mem_ball] at hy
      have hbd_diff : |bdist U y - bdist U x| ≤ dist y x := abs_bdist_sub_bdist_le U y x
      have hy_K₃ : y ∈ K₃ := by
        change bdist U y ≤ 9 * r₁ / 4
        linarith [(abs_le.mp hbd_diff).2]
      exact (hδ₁ y hy_K₃ x hx_K₃ (hy.trans_le hε_δ₁)).le
    have hconv_le : dist (d_tilde x) (d₀ x) ≤ η₀ :=
      MeasureTheory.dist_convolution_le hη₀_pos.le hsupp_φ φ_ε.nonneg_normed φ_ε.integral_normed
        hd₀_c2.continuous.aestronglyMeasurable hball_close
    rw [(hd₀_agree x hx_le9).1, Real.dist_eq] at hconv_le
    have hη₀_lt : η₀ < min (1 / 8) (r₁ / 8) := by
      rcases le_total (1 / 8 : ℝ) (r₁ / 8) with hle | hle
      · rw [min_eq_left hle]
        exact (min_le_left _ _).trans_lt (by norm_num)
      · rw [min_eq_right hle]
        exact (min_le_right _ _).trans_lt (by linarith)
    exact hconv_le.trans_lt hη₀_lt
  · intro x hx
    have hx_le9 : bdist U x ≤ 9 * r₁ / 4 := by linarith
    have hx_K₃ : x ∈ K₃ := hx_le9
    have hball_close : ∀ y ∈ Metric.ball x ε, dist (fderiv ℝ d₀ y) (fderiv ℝ d₀ x) ≤ 1 / 8 := by
      intro y hy
      rw [Metric.mem_ball] at hy
      have hbd_diff : |bdist U y - bdist U x| ≤ dist y x := abs_bdist_sub_bdist_le U y x
      have hy_K₃ : y ∈ K₃ := by
        change bdist U y ≤ 9 * r₁ / 4
        linarith [(abs_le.mp hbd_diff).2]
      exact (hδ₂ y hy_K₃ x hx_K₃ (hy.trans_le hε_δ₂)).le
    have hconv_le :
        dist (((φ_ε.normed μ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, μ] (fderiv ℝ d₀)) x)
          (fderiv ℝ d₀ x) ≤ 1 / 8 :=
      MeasureTheory.dist_convolution_le (by norm_num) hsupp_φ φ_ε.nonneg_normed φ_ε.integral_normed
        (hd₀_c1.continuous_fderiv one_ne_zero).aestronglyMeasurable hball_close
    rw [← hfderiv_eq x, (hd₀_agree x hx_le9).2, dist_eq_norm] at hconv_le
    linarith

-- Group 4: 1D root + Inverse Function Theorem construction of normal shift s_W on W

private lemma lem34_exists_normal_shift_root {n : ℕ} {U : Set (Cn n)} {r₀ r₁ : ℝ}
    (hr₁_pos : 0 < r₁) (hr₁_4 : 4 * r₁ = r₀)
    (hsd_c2 : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r₀))
    (hunit : ∀ x ∈ tubularNbhd U r₀, ‖realGrad (signedDist U) x‖ = 1)
    (hray : ∀ p ∈ frontier U, ∀ s : ℝ, |s| < r₀ →
      signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s)
    (hret : ∀ x ∈ tubularNbhd U r₀,
      x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
        outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
          realGrad (signedDist U) x)
    {d_tilde : Cn n → ℝ} (hd_smooth : ContDiff ℝ ∞ d_tilde)
    (hd_val : ∀ x : Cn n, bdist U x ≤ 2 * r₁ →
      |d_tilde x - signedDist U x| < min (1 / 8) (r₁ / 8))
    (hd_fderiv : ∀ x : Cn n, bdist U x ≤ 2 * r₁ →
      ‖fderiv ℝ d_tilde x - fderiv ℝ (signedDist U) x‖ < 1 / 4) :
    ∃ s_W : Cn n → ℝ,
      ContDiffOn ℝ 1 s_W (tubularNbhd U (r₁ / 4)) ∧
      (∀ q ∈ tubularNbhd U (r₁ / 4),
        |s_W q| < r₁ / 2 ∧
        d_tilde (q - (s_W q : ℂ) • realGrad (signedDist U) q) = 0 ∧
        ∀ s : ℝ, |s| < 3 * r₁ / 4 →
          d_tilde (q - (s : ℂ) • realGrad (signedDist U) q) = 0 → s = s_W q) := by
  have hr₀_pos : 0 < r₀ := by linarith
  let W : Set (Cn n) := tubularNbhd U (r₁ / 4)
  have hW_open : IsOpen W := isOpen_tubularNbhd U (r₁ / 4)
  have hW_sub_r₀ : W ⊆ tubularNbhd U r₀ := by
    intro q hq
    rw [mem_tubularNbhd_iff] at hq ⊢
    exact ⟨hq.1, by linarith [hq.2]⟩
  let Φ : Cn n × ℝ → ℝ := fun y => d_tilde (y.1 - (y.2 : ℂ) • realGrad (signedDist U) y.1)
  have hΦ_c1 : ContDiffOn ℝ 1 Φ (W ×ˢ univ) := by
    have hnu_W : ContDiffOn ℝ 1 (realGrad (signedDist U)) W :=
      (contDiffOn_outwardUnitNormal le_rfl hsd_c2).mono hW_sub_r₀
    have hgrad_comp : ContDiffOn ℝ 1 (fun y : Cn n × ℝ => realGrad (signedDist U) y.1)
        (W ×ˢ univ) :=
      hnu_W.comp contDiffOn_fst (fun _ hy => hy.1)
    have harg_c1 : ContDiffOn ℝ 1
        (fun y : Cn n × ℝ => y.1 - y.2 • realGrad (signedDist U) y.1) (W ×ˢ univ) :=
      contDiffOn_fst.sub (contDiffOn_snd.smul hgrad_comp)
    have hΦ_eq : Φ = fun y : Cn n × ℝ => d_tilde (y.1 - y.2 • realGrad (signedDist U) y.1) := by
      ext y
      simp [Φ, Complex.coe_smul]
    rw [hΦ_eq]
    exact (hd_smooth.of_le (by simp)).comp_contDiffOn harg_c1
  -- Ray estimates along W × (-3 r₁ / 4, 3 r₁ / 4)
  have hray_W : ∀ q ∈ W, ∀ s : ℝ, |s| < 3 * r₁ / 4 →
      |Φ (q, s) - (signedDist U q - s)| < r₁ / 8 ∧
      HasDerivAt (fun u : ℝ => Φ (q, u)) (fderiv ℝ Φ (q, s) (0, 1)) s ∧
      fderiv ℝ Φ (q, s) (0, 1) < -3 / 4 := by
    intro q hq s hs
    have hq_r₀ : q ∈ tubularNbhd U r₀ := hW_sub_r₀ hq
    have hq_bd : |signedDist U q| < r₁ / 4 := by
      rw [abs_signedDist]
      exact ((mem_tubularNbhd_iff U (r₁ / 4) q).mp hq).2
    let p : Cn n := q - (signedDist U q : ℂ) • realGrad (signedDist U) q
    obtain ⟨hp_fr, hnu_p⟩ := hret q hq_r₀
    set z : Cn n := q - (s : ℂ) • realGrad (signedDist U) q
    have hz_eq : z = p + ((signedDist U q - s : ℝ) : ℂ) • outwardUnitNormal U p := by
      dsimp only [z, p]
      rw [hnu_p, Complex.ofReal_sub, sub_smul]
      abel
    have hu_lt_r₁ : |signedDist U q - s| < r₁ := by
      calc |signedDist U q - s|
          ≤ |signedDist U q| + |s| := abs_sub _ _
        _ < r₁ / 4 + 3 * r₁ / 4 := add_lt_add hq_bd hs
        _ = r₁ := by ring
    have hu_lt_r₀ : |signedDist U q - s| < r₀ := by linarith
    obtain ⟨hsd_z, hbd_z, hz_r₀, hgrad_z, _⟩ :=
      lem34_ray_signedDist_and_grad hr₀_pos hsd_c2 hunit hray hp_fr hu_lt_r₀
    rw [← hz_eq] at hsd_z hbd_z hz_r₀ hgrad_z
    have hz_bd_2r₁ : bdist U z ≤ 2 * r₁ := by linarith [hbd_z]
    have hval_lt : |Φ (q, s) - (signedDist U q - s)| < r₁ / 8 := by
      dsimp only [Φ]
      rw [← hsd_z]
      exact (hd_val z hz_bd_2r₁).trans_le (min_le_right _ _)
    have hΦ_diff : DifferentiableAt ℝ Φ (q, s) :=
      (hΦ_c1.contDiffAt ((hW_open.prod isOpen_univ).mem_nhds ⟨hq, trivial⟩)).differentiableAt
        one_ne_zero
    have hd_slice₁ : HasDerivAt (fun u : ℝ => Φ (q, u)) (fderiv ℝ Φ (q, s) (0, 1)) s :=
      hΦ_diff.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s q).prodMk (hasDerivAt_id s))
    have hd_line : HasDerivAt (fun u : ℝ => q - (u : ℂ) • realGrad (signedDist U) q)
        (-realGrad (signedDist U) q) s := by
      have heq : (fun u : ℝ => q - (u : ℂ) • realGrad (signedDist U) q) =
          fun u : ℝ => q + (-u) • realGrad (signedDist U) q := by
        ext u k
        simp [sub_eq_add_neg]
      rw [heq]
      simpa using (((hasDerivAt_id s).neg).smul_const (realGrad (signedDist U) q)).const_add q
    have hd_dt : DifferentiableAt ℝ d_tilde z :=
      (hd_smooth.of_le (by simp) : ContDiff ℝ 1 d_tilde).differentiable one_ne_zero z
    have hd_slice₂ : HasDerivAt (fun u : ℝ => Φ (q, u))
        (fderiv ℝ d_tilde z (-realGrad (signedDist U) q)) s :=
      hd_dt.hasFDerivAt.comp_hasDerivAt s hd_line
    have hfd_eq : fderiv ℝ Φ (q, s) (0, 1) =
        -fderiv ℝ d_tilde z (realGrad (signedDist U) z) := by
      rw [hd_slice₁.unique hd_slice₂, map_neg, hgrad_z, hnu_p]
    have hnorm_v : ‖realGrad (signedDist U) z‖ = 1 := hunit z hz_r₀
    have hsd_fd_one : fderiv ℝ (signedDist U) z (realGrad (signedDist U) z) = 1 := by
      rw [← re_inner_realGrad, inner_self_eq_norm_sq_to_K]
      simp [hnorm_v]
    have hdiff_fd : |(fderiv ℝ d_tilde z - fderiv ℝ (signedDist U) z)
        (realGrad (signedDist U) z)| < 1 / 4 := by
      calc |(fderiv ℝ d_tilde z - fderiv ℝ (signedDist U) z) (realGrad (signedDist U) z)|
          ≤ ‖fderiv ℝ d_tilde z - fderiv ℝ (signedDist U) z‖ *
              ‖realGrad (signedDist U) z‖ := by
            rw [← Real.norm_eq_abs]
            exact ContinuousLinearMap.le_opNorm _ _
        _ < (1 / 4) * 1 := by
            rw [hnorm_v, mul_one, mul_one]
            exact hd_fderiv z hz_bd_2r₁
        _ = 1 / 4 := mul_one _
    have hdt_gt : 3 / 4 < fderiv ℝ d_tilde z (realGrad (signedDist U) z) := by
      have hsub := (abs_lt.mp hdiff_fd).1
      simp only [sub_apply, hsd_fd_one] at hsub
      linarith
    exact ⟨hval_lt, hd_slice₁, by linarith [hfd_eq]⟩
  -- 1D root existence and uniqueness on (-3 r₁ / 4, 3 r₁ / 4) for each q ∈ W
  have hexists_root : ∀ q ∈ W, ∃ s : ℝ,
      |s| < r₁ / 2 ∧ Φ (q, s) = 0 ∧
      ∀ u : ℝ, |u| < 3 * r₁ / 4 → Φ (q, u) = 0 → u = s := by
    intro q hq
    let I_big : Set ℝ := Ioo (-3 * r₁ / 4) (3 * r₁ / 4)
    have hdiff_I : ∀ u ∈ I_big, HasDerivAt (fun v : ℝ => Φ (q, v))
        (fderiv ℝ Φ (q, u) (0, 1)) u := by
      intro u hu
      have habs : |u| < 3 * r₁ / 4 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
      exact (hray_W q hq u habs).2.1
    have hcont_I : ContinuousOn (fun v : ℝ => Φ (q, v)) I_big :=
      fun u hu => (hdiff_I u hu).continuousAt.continuousWithinAt
    have hanti : StrictAntiOn (fun v : ℝ => Φ (q, v)) I_big := by
      refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) hcont_I ?_
      intro u hu
      rw [isOpen_Ioo.interior_eq] at hu
      have habs : |u| < 3 * r₁ / 4 := abs_lt.mpr ⟨by linarith [hu.1], hu.2⟩
      rw [(hray_W q hq u habs).2.1.deriv]
      exact ((hray_W q hq u habs).2.2).trans (by norm_num)
    have hq_bd : |signedDist U q| < r₁ / 4 := by
      rw [abs_signedDist]
      exact ((mem_tubularNbhd_iff U (r₁ / 4) q).mp hq).2
    obtain ⟨hq_lo, hq_hi⟩ := abs_lt.mp hq_bd
    have hneg_pos : 0 < Φ (q, -r₁ / 2) := by
      have habs : |-r₁ / 2| < 3 * r₁ / 4 := by
        rw [abs_of_neg (by linarith)]
        linarith
      have h1 := (abs_lt.mp (hray_W q hq (-r₁ / 2) habs).1).1
      linarith
    have hpos_neg : Φ (q, r₁ / 2) < 0 := by
      have habs : |r₁ / 2| < 3 * r₁ / 4 := by
        rw [abs_of_pos (half_pos hr₁_pos)]
        linarith
      have h1 := (abs_lt.mp (hray_W q hq (r₁ / 2) habs).1).2
      linarith
    have hsub_Icc : Icc (-r₁ / 2) (r₁ / 2) ⊆ I_big :=
      fun u hu => ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have ha_mem : r₁ / 2 ∈ Icc (-r₁ / 2) (r₁ / 2) := ⟨by linarith, le_rfl⟩
    have hb_mem : -r₁ / 2 ∈ Icc (-r₁ / 2) (r₁ / 2) := ⟨le_rfl, by linarith⟩
    obtain ⟨s, hs_Icc, hs_zero⟩ :=
      isPreconnected_Icc.intermediate_value ha_mem hb_mem (hcont_I.mono hsub_Icc)
        ⟨hpos_neg.le, hneg_pos.le⟩
    have hs_lo : -r₁ / 2 < s := lt_of_le_of_ne hs_Icc.1 fun heq => by
      rw [← heq] at hs_zero
      linarith
    have hs_hi : s < r₁ / 2 := lt_of_le_of_ne hs_Icc.2 fun heq => by
      rw [heq] at hs_zero
      linarith
    have hs_abs : |s| < r₁ / 2 := abs_lt.mpr ⟨by linarith [hs_lo], hs_hi⟩
    have hs_big : s ∈ I_big := hsub_Icc hs_Icc
    refine ⟨s, hs_abs, hs_zero, fun u hu_abs hu_zero => ?_⟩
    have hu_big : u ∈ I_big := ⟨by linarith [(abs_lt.mp hu_abs).1], (abs_lt.mp hu_abs).2⟩
    exact hanti.injOn hu_big hs_big (hu_zero.trans hs_zero.symm)
  classical
  let s_W : Cn n → ℝ := fun q => if hq : q ∈ W then (hexists_root q hq).choose else 0
  have hs_W_spec : ∀ q ∈ W,
      |s_W q| < r₁ / 2 ∧ Φ (q, s_W q) = 0 ∧
      ∀ u : ℝ, |u| < 3 * r₁ / 4 → Φ (q, u) = 0 → u = s_W q := by
    intro q hq
    simp only [s_W, hq, ↓reduceDIte]
    exact (hexists_root q hq).choose_spec
  -- Inverse Function Theorem on Ψ(q, s) = (q, Φ(q, s)) to prove ContDiffOn ℝ 1 s_W W
  let Ψ : Cn n × ℝ → Cn n × ℝ := fun y => (y.1, Φ y)
  have hΨ_c1 : ContDiffOn ℝ 1 Ψ (W ×ˢ univ) := contDiffOn_fst.prodMk hΦ_c1
  have hs_W_fderiv : ∀ q₀ ∈ W,
      HasFDerivAt s_W
        (-((fderiv ℝ Φ (q₀, s_W q₀) (0, 1))⁻¹ •
          (fderiv ℝ Φ (q₀, s_W q₀)).comp (ContinuousLinearMap.inl ℝ (Cn n) ℝ))) q₀ := by
    intro q₀ hq₀
    obtain ⟨hs₀_abs, hΦ₀, huniq₀⟩ := hs_W_spec q₀ hq₀
    have hs₀_big : |s_W q₀| < 3 * r₁ / 4 := by linarith
    let y₀ : Cn n × ℝ := (q₀, s_W q₀)
    let DΦ : Cn n × ℝ →L[ℝ] ℝ := fderiv ℝ Φ y₀
    let L_q : Cn n →L[ℝ] ℝ := DΦ.comp (ContinuousLinearMap.inl ℝ (Cn n) ℝ)
    let α : ℝ := DΦ (0, 1)
    have hα_lt : α < -3 / 4 := (hray_W q₀ hq₀ (s_W q₀) hs₀_big).2.2
    have hα_ne : α ≠ 0 := by linarith
    have hDΦ_decomp : ∀ v : Cn n × ℝ, DΦ v = L_q v.1 + v.2 * α := by
      intro v
      have hv : v = (v.1, (0 : ℝ)) + v.2 • ((0 : Cn n), (1 : ℝ)) := by
        ext <;> simp
      conv_lhs => rw [hv]
      rw [map_add, map_smul, smul_eq_mul]
      rfl
    let A_fwd : Cn n × ℝ →L[ℝ] Cn n × ℝ := (ContinuousLinearMap.fst ℝ (Cn n) ℝ).prod DΦ
    let A_inv : Cn n × ℝ →L[ℝ] Cn n × ℝ :=
      (ContinuousLinearMap.fst ℝ (Cn n) ℝ).prod
        (α⁻¹ • (ContinuousLinearMap.snd ℝ (Cn n) ℝ -
          L_q.comp (ContinuousLinearMap.fst ℝ (Cn n) ℝ)))
    have hA_left : Function.LeftInverse A_inv A_fwd := by
      intro v
      ext
      · rfl
      · change α⁻¹ * (DΦ v - L_q v.1) = v.2
        rw [hDΦ_decomp v, add_sub_cancel_left]
        field_simp [hα_ne]
    have hA_right : Function.RightInverse A_inv A_fwd := by
      intro w
      ext
      · rfl
      · change DΦ (w.1, α⁻¹ * (w.2 - L_q w.1)) = w.2
        rw [hDΦ_decomp]
        dsimp only
        field_simp [hα_ne]
        ring
    let A_equiv : (Cn n × ℝ) ≃L[ℝ] (Cn n × ℝ) :=
      { toLinearEquiv :=
          { toFun := A_fwd
            map_add' := A_fwd.map_add
            map_smul' := A_fwd.map_smul
            invFun := A_inv
            left_inv := hA_left
            right_inv := hA_right }
        continuous_toFun := A_fwd.continuous
        continuous_invFun := A_inv.continuous }
    have hA_coe : (A_equiv : Cn n × ℝ →L[ℝ] Cn n × ℝ) = A_fwd := by
      ext v <;> rfl
    have hA_symm_coe : (A_equiv.symm : Cn n × ℝ →L[ℝ] Cn n × ℝ) = A_inv := by
      ext w <;> rfl
    have hy₀_nhds : W ×ˢ univ ∈ 𝓝 y₀ :=
      (hW_open.prod isOpen_univ).mem_nhds ⟨hq₀, trivial⟩
    have hΦ_diff : DifferentiableAt ℝ Φ y₀ :=
      (hΦ_c1.contDiffAt hy₀_nhds).differentiableAt one_ne_zero
    have hΨ_fderiv : HasFDerivAt Ψ (A_equiv : Cn n × ℝ →L[ℝ] Cn n × ℝ) y₀ := by
      rw [hA_coe]
      exact (ContinuousLinearMap.fst ℝ (Cn n) ℝ).hasFDerivAt.prodMk hΦ_diff.hasFDerivAt
    have hf_strict : HasStrictFDerivAt Ψ (A_equiv : Cn n × ℝ →L[ℝ] Cn n × ℝ) y₀ :=
      (hΨ_c1.contDiffAt hy₀_nhds).hasStrictFDerivAt' hΨ_fderiv one_ne_zero
    have hΨ_y₀ : Ψ y₀ = (q₀, 0) := by
      ext
      · rfl
      · exact hΦ₀
    let g_loc : Cn n → ℝ := fun q => (hf_strict.localInverse Ψ A_equiv y₀ (q, 0)).2
    have hg_fderiv : HasFDerivAt g_loc (-(α⁻¹ • L_q)) q₀ := by
      have h_inv_fd : HasFDerivAt (hf_strict.localInverse Ψ A_equiv y₀) A_inv (q₀, 0) := by
        rw [← hΨ_y₀, ← hA_symm_coe]
        exact hf_strict.to_localInverse.hasFDerivAt
      have h_inl_fd : HasFDerivAt (fun q : Cn n => (q, (0 : ℝ)))
          (ContinuousLinearMap.inl ℝ (Cn n) ℝ) q₀ :=
        (hasFDerivAt_id q₀).prodMk (hasFDerivAt_const (0 : ℝ) q₀)
      have h_comp : HasFDerivAt g_loc
          ((ContinuousLinearMap.snd ℝ (Cn n) ℝ).comp
            (A_inv.comp (ContinuousLinearMap.inl ℝ (Cn n) ℝ))) q₀ :=
        (ContinuousLinearMap.snd ℝ (Cn n) ℝ).hasFDerivAt.comp q₀ (h_inv_fd.comp q₀ h_inl_fd)
      have h_lin_eq :
          (ContinuousLinearMap.snd ℝ (Cn n) ℝ).comp
            (A_inv.comp (ContinuousLinearMap.inl ℝ (Cn n) ℝ)) = -(α⁻¹ • L_q) := by
        ext dq
        change α⁻¹ * (0 - L_q dq) = -(α⁻¹ * L_q dq)
        ring
      rwa [h_lin_eq] at h_comp
    -- Show s_W =ᶠ[𝓝 q₀] g_loc via local right inverse + continuity + 1D uniqueness
    have hev_right : ∀ᶠ y in 𝓝 (Ψ y₀), Ψ (hf_strict.localInverse Ψ A_equiv y₀ y) = y :=
      hf_strict.eventually_right_inverse
    have hev_box : ∀ᶠ y in 𝓝 (Ψ y₀),
        (hf_strict.localInverse Ψ A_equiv y₀ y).2 ∈ Ioo (-3 * r₁ / 4) (3 * r₁ / 4) := by
      have hy₀_mem : y₀ ∈ univ ×ˢ Ioo (-3 * r₁ / 4) (3 * r₁ / 4) :=
        ⟨trivial, by linarith [(abs_lt.mp hs₀_big).1], (abs_lt.mp hs₀_big).2⟩
      have hopen_box : IsOpen (univ ×ˢ Ioo (-3 * r₁ / 4) (3 * r₁ / 4) : Set (Cn n × ℝ)) :=
        isOpen_univ.prod isOpen_Ioo
      exact (hf_strict.localInverse_tendsto.eventually (hopen_box.mem_nhds hy₀_mem)).mono
        fun _ hy => hy.2
    have hcont_inl : ContinuousAt (fun q : Cn n => (q, (0 : ℝ))) q₀ :=
      continuousAt_id.prodMk continuousAt_const
    rw [hΨ_y₀] at hev_right hev_box
    have hev_eq : s_W =ᶠ[𝓝 q₀] g_loc := by
      filter_upwards [hW_open.mem_nhds hq₀, hcont_inl.eventually hev_right,
        hcont_inl.eventually hev_box] with q hq hright hbox
      set u := hf_strict.localInverse Ψ A_equiv y₀ (q, 0)
      have hu1 : u.1 = q := congrArg Prod.fst hright
      have hu2 : Φ (u.1, u.2) = 0 := congrArg Prod.snd hright
      rw [hu1] at hu2
      have hu_abs : |u.2| < 3 * r₁ / 4 := abs_lt.mpr ⟨by linarith [hbox.1], hbox.2⟩
      exact ((hs_W_spec q hq).2.2 u.2 hu_abs hu2).symm
    exact hg_fderiv.congr_of_eventuallyEq hev_eq
  have hs_W_diffOn : DifferentiableOn ℝ s_W W :=
    fun q hq => (hs_W_fderiv q hq).differentiableAt.differentiableWithinAt
  have hs_W_contOn : ContinuousOn s_W W := hs_W_diffOn.continuousOn
  have hcont_fderiv : ContinuousOn (fderiv ℝ s_W) W := by
    have hgraph_cont : ContinuousOn (fun q : Cn n => (q, s_W q)) W :=
      continuousOn_id.prodMk hs_W_contOn
    have hDΦ_cont : ContinuousOn (fun q : Cn n => fderiv ℝ Φ (q, s_W q)) W :=
      (hΦ_c1.continuousOn_fderiv_of_isOpen (hW_open.prod isOpen_univ) le_rfl).comp
        hgraph_cont (fun _ hq => ⟨hq, trivial⟩)
    have hα_cont : ContinuousOn (fun q : Cn n => fderiv ℝ Φ (q, s_W q) (0, 1)) W :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : Cn n), (1 : ℝ))).continuous).comp_continuousOn hDΦ_cont
    have hα_inv_cont : ContinuousOn (fun q : Cn n => (fderiv ℝ Φ (q, s_W q) (0, 1))⁻¹) W := by
      refine hα_cont.inv₀ fun q hq => ?_
      have hs_big : |s_W q| < 3 * r₁ / 4 := by linarith [(hs_W_spec q hq).1]
      linarith [(hray_W q hq (s_W q) hs_big).2.2]
    let compInl : (Cn n × ℝ →L[ℝ] ℝ) →L[ℝ] (Cn n →L[ℝ] ℝ) :=
      (ContinuousLinearMap.compL ℝ (Cn n) (Cn n × ℝ) ℝ).flip (ContinuousLinearMap.inl ℝ (Cn n) ℝ)
    have hLq_cont : ContinuousOn
        (fun q : Cn n => (fderiv ℝ Φ (q, s_W q)).comp (ContinuousLinearMap.inl ℝ (Cn n) ℝ)) W :=
      (compInl.continuous.comp_continuousOn hDΦ_cont).congr fun _ _ => rfl
    exact (hα_inv_cont.smul hLq_cont).neg.congr fun q hq => (hs_W_fderiv q hq).fderiv
  have hs_W_c1 : ContDiffOn ℝ 1 s_W W := by
    rw [← zero_add (1 : WithTop ℕ∞), contDiffOn_succ_iff_fderiv_of_isOpen hW_open]
    exact ⟨hs_W_diffOn, by simp, contDiffOn_zero.mpr hcont_fderiv⟩
  exact ⟨s_W, hs_W_c1, hs_W_spec⟩

-- Group 5: Ambient extension of tangent collar gauges for Lemma 3.1, Theorem 3.2, and Lemma 3.3

private noncomputable def lem34_tanProj {n : ℕ} (U : Set (Cn n)) (p v : Cn n) : Cn n :=
  v - (((⟪outwardUnitNormal U p, v⟫_ℂ).re : ℝ) : ℂ) • outwardUnitNormal U p

private noncomputable def lem34_ambientGauge {n : ℕ} (U : Set (Cn n)) (A : ℝ)
    (H : ℝ → Cn n → Cn n → ℝ) (t : ℝ) (p v : Cn n) : ℝ :=
  |(⟪outwardUnitNormal U p, v⟫_ℂ).re| * Real.exp (t / A) + H t p (lem34_tanProj U p v)

private lemma lem34_tanProj_tangent {n : ℕ} {U : Set (Cn n)} {p : Cn n}
    (hunit_p : ‖outwardUnitNormal U p‖ = 1) (v : Cn n) :
    (⟪outwardUnitNormal U p, lem34_tanProj U p v⟫_ℂ).re = 0 := by
  have hself : (⟪outwardUnitNormal U p, outwardUnitNormal U p⟫_ℂ).re = 1 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [hunit_p]
  rw [lem34_tanProj, inner_sub_right, inner_smul_right, Complex.sub_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, hself]
  ring

private lemma lem34_tanProj_eq_self {n : ℕ} {U : Set (Cn n)} {p v : Cn n}
    (htan : (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0) :
    lem34_tanProj U p v = v := by
  simp [lem34_tanProj, htan]

private lemma lem34_tanProj_smul {n : ℕ} (U : Set (Cn n)) (p : Cn n) (a : ℝ) (v : Cn n) :
    lem34_tanProj U p ((a : ℂ) • v) = (a : ℂ) • lem34_tanProj U p v := by
  have hre : (⟪outwardUnitNormal U p, (a : ℂ) • v⟫_ℂ).re =
      a * (⟪outwardUnitNormal U p, v⟫_ℂ).re := by
    rw [inner_smul_right]
    simp [Complex.mul_re]
  unfold lem34_tanProj
  rw [hre, Complex.ofReal_mul, ← smul_smul, ← smul_sub]

private lemma lem34_ambientGauge_props {n : ℕ} {U : Set (Cn n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hsd_c2 : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r₀))
    (hunit : ∀ x ∈ tubularNbhd U r₀, ‖realGrad (signedDist U) x‖ = 1)
    {H : ℝ → Cn n → Cn n → ℝ}
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    {A : ℝ} (hA : 0 < A)
    (hhardy : ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v) :
    let H_ext := lem34_ambientGauge U A H
    ContinuousOn (fun x : ℝ × Cn n × Cn n => H_ext x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ) ∧
    (∀ t ≥ 0, ∀ p ∈ frontier U, ∀ (a : ℝ) (v : Cn n),
      H_ext t p ((a : ℂ) • v) = |a| * H_ext t p v) ∧
    (∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n, v ≠ 0 → 0 < H_ext t p v) ∧
    (∀ p ∈ frontier U, ∀ v : Cn n, ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H_ext s p v) ≤ A * H_ext t p v) ∧
    (∀ t : ℝ, ∀ p : Cn n, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → H_ext t p v = H t p v) := by
  intro H_ext
  let S : Set (ℝ × Cn n × Cn n) := Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ
  have hnu_cont : ContinuousOn (outwardUnitNormal U) (frontier U) :=
    (contDiffOn_outwardUnitNormal le_rfl hsd_c2).continuousOn.mono
      (frontier_subset_tubularNbhd hr₀)
  have hnu_S : ContinuousOn (fun x : ℝ × Cn n × Cn n => outwardUnitNormal U x.2.1) S :=
    hnu_cont.comp (continuous_fst.comp continuous_snd).continuousOn (fun _ hx => hx.2.1)
  have hv_S : ContinuousOn (fun x : ℝ × Cn n × Cn n => x.2.2) S :=
    (continuous_snd.comp continuous_snd).continuousOn
  have hre_S : ContinuousOn
      (fun x : ℝ × Cn n × Cn n => (⟪outwardUnitNormal U x.2.1, x.2.2⟫_ℂ).re) S :=
    Complex.continuous_re.comp_continuousOn (hnu_S.inner hv_S)
  have htan_S : ContinuousOn
      (fun x : ℝ × Cn n × Cn n => lem34_tanProj U x.2.1 x.2.2) S := by
    have heq : (fun x : ℝ × Cn n × Cn n => lem34_tanProj U x.2.1 x.2.2) =
        fun x => x.2.2 - (⟪outwardUnitNormal U x.2.1, x.2.2⟫_ℂ).re •
          outwardUnitNormal U x.2.1 := by
      ext x k
      simp [lem34_tanProj, Complex.coe_smul]
    rw [heq]
    exact hv_S.sub (hre_S.smul hnu_S)
  have hcont_ext : ContinuousOn (fun x : ℝ × Cn n × Cn n => H_ext x.1 x.2.1 x.2.2) S := by
    have hterm1 : ContinuousOn (fun x : ℝ × Cn n × Cn n =>
        |(⟪outwardUnitNormal U x.2.1, x.2.2⟫_ℂ).re| * Real.exp (x.1 / A)) S :=
      (continuous_abs.comp_continuousOn hre_S).mul
        ((Real.continuous_exp.comp (continuous_fst.div_const A)).continuousOn)
    have hmap : ContinuousOn
        (fun x : ℝ × Cn n × Cn n => (x.1, x.2.1, lem34_tanProj U x.2.1 x.2.2)) S :=
      continuous_fst.continuousOn.prodMk
        ((continuous_fst.comp continuous_snd).continuousOn.prodMk htan_S)
    have hterm2 : ContinuousOn
        (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 (lem34_tanProj U x.2.1 x.2.2)) S :=
      hcont.comp hmap (fun _ hx => ⟨hx.1, hx.2.1, trivial⟩)
    exact hterm1.add hterm2
  have hunit_fr : ∀ p ∈ frontier U, ‖outwardUnitNormal U p‖ = 1 :=
    fun p hp => hunit p (frontier_subset_tubularNbhd hr₀ hp)
  have hhom_ext : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ (a : ℝ) (v : Cn n),
      H_ext t p ((a : ℂ) • v) = |a| * H_ext t p v := by
    intro t ht p hp a v
    have hre : (⟪outwardUnitNormal U p, (a : ℂ) • v⟫_ℂ).re =
        a * (⟪outwardUnitNormal U p, v⟫_ℂ).re := by
      rw [inner_smul_right]
      simp [Complex.mul_re]
    have htan_w : (⟪outwardUnitNormal U p, lem34_tanProj U p v⟫_ℂ).re = 0 :=
      lem34_tanProj_tangent (hunit_fr p hp) v
    dsimp only [H_ext, lem34_ambientGauge]
    rw [hre, abs_mul, lem34_tanProj_smul, hhom t ht p hp (lem34_tanProj U p v) htan_w a]
    ring
  have hH_nonneg : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ w : Cn n,
      (⟪outwardUnitNormal U p, w⟫_ℂ).re = 0 → 0 ≤ H t p w := by
    intro t ht p hp w hw
    by_cases hw0 : w = 0
    · subst hw0
      have h0 : H t p 0 = 0 := by simpa using hhom t ht p hp 0 (by simp) 0
      linarith
    · exact (hpos t ht p hp w hw hw0).le
  have hpos_ext : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n, v ≠ 0 → 0 < H_ext t p v := by
    intro t ht p hp v hv
    have htan_w : (⟪outwardUnitNormal U p, lem34_tanProj U p v⟫_ℂ).re = 0 :=
      lem34_tanProj_tangent (hunit_fr p hp) v
    by_cases hre0 : (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0
    · dsimp only [H_ext, lem34_ambientGauge]
      rw [hre0, abs_zero, zero_mul, zero_add, lem34_tanProj_eq_self hre0]
      exact hpos t ht p hp v hre0 hv
    · have h1 : 0 < |(⟪outwardUnitNormal U p, v⟫_ℂ).re| * Real.exp (t / A) :=
        mul_pos (abs_pos.mpr hre0) (Real.exp_pos _)
      have h2 : 0 ≤ H t p (lem34_tanProj U p v) := hH_nonneg t ht p hp _ htan_w
      dsimp only [H_ext, lem34_ambientGauge]
      linarith
  have hhardy_ext : ∀ p ∈ frontier U, ∀ v : Cn n, ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H_ext s p v) ≤ A * H_ext t p v := by
    intro p hp v t ht
    set α : ℝ := |(⟪outwardUnitNormal U p, v⟫_ℂ).re|
    set w : Cn n := lem34_tanProj U p v
    have hα_nn : 0 ≤ α := abs_nonneg _
    have htan_w : (⟪outwardUnitNormal U p, w⟫_ℂ).re = 0 :=
      lem34_tanProj_tangent (hunit_fr p hp) v
    let f₁ : ℝ → ℝ := fun s => α * Real.exp (s / A)
    let f₂ : ℝ → ℝ := fun s => H s p w
    have hf₁_cont : Continuous f₁ :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_id.div_const A))
    have hf₁_int : IntervalIntegrable f₁ volume 0 t := hf₁_cont.intervalIntegrable 0 t
    have hf₂_cont : ContinuousOn f₂ (Set.Ici (0 : ℝ)) :=
      hcont.comp (continuous_id.prodMk (continuous_const (y := (p, w)))).continuousOn
        (fun _ hs => ⟨hs, hp, trivial⟩)
    have hf₂_int : IntervalIntegrable f₂ volume 0 t :=
      (hf₂_cont.mono (by rw [Set.uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
    let G₁ : ℝ → ℝ := fun s => α * A * Real.exp (s / A)
    have hG₁_deriv : ∀ s : ℝ, HasDerivAt G₁ (f₁ s) s := by
      intro s
      have hd := (((hasDerivAt_id s).div_const A).exp).const_mul (α * A)
      dsimp only [id] at hd
      have heq : α * A * (Real.exp (s / A) * ((1 : ℝ) / A)) = α * Real.exp (s / A) := by
        field_simp [hA.ne']
      rwa [heq] at hd
    have hint₁ : (∫ s in (0 : ℝ)..t, f₁ s) = α * A * Real.exp (t / A) - α * A := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hG₁_deriv s) hf₁_int
      simpa [G₁] using hftc
    have hbound₁ : (∫ s in (0 : ℝ)..t, f₁ s) ≤ A * f₁ t := by
      rw [hint₁]
      dsimp only [f₁]
      have hαA : 0 ≤ α * A := mul_nonneg hα_nn hA.le
      linarith
    have hbound₂ : (∫ s in (0 : ℝ)..t, f₂ s) ≤ A * f₂ t := hhardy p hp w htan_w t ht
    have hadd : (∫ s in (0 : ℝ)..t, H_ext s p v) =
        (∫ s in (0 : ℝ)..t, f₁ s) + (∫ s in (0 : ℝ)..t, f₂ s) :=
      intervalIntegral.integral_add hf₁_int hf₂_int
    rw [hadd]
    dsimp only [H_ext, lem34_ambientGauge]
    change (∫ s in (0 : ℝ)..t, f₁ s) + (∫ s in (0 : ℝ)..t, f₂ s) ≤ A * (f₁ t + f₂ t)
    linarith
  have hagree : ∀ t : ℝ, ∀ p : Cn n, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → H_ext t p v = H t p v := by
    intro t p v htan
    simp [H_ext, lem34_ambientGauge, lem34_tanProj_eq_self htan, htan]
  exact ⟨hcont_ext, hhom_ext, hpos_ext, hhardy_ext, hagree⟩

private lemma lem34_collarGauge_integratedDist_eq {n : ℕ} {U : Set (Cn n)} {r₀ : ℝ}
    (hr₀ : 0 < r₀) (hsd_c2 : ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r₀))
    {M : Set (Cn n)} (hM : M ⊆ frontier U)
    (A : ℝ) (H : ℝ → Cn n → Cn n → ℝ) :
    integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) =
      integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge (lem34_ambientGauge U A H)) := by
  ext x y
  unfold integratedDist
  congr 1
  refine iInf_congr fun σ => iInf_congr fun hσ => ?_
  unfold gaugeLength
  rw [← setLIntegral_congr Ioo_ae_eq_Icc, ← setLIntegral_congr Ioo_ae_eq_Icc]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hs_Icc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have hp_fr : (σ s).1 ∈ frontier U := hM (hσ.2.2.2 s hs_Icc).1
  suffices htan : (⟪outwardUnitNormal U (σ s).1, (deriv σ s).1⟫_ℂ).re = 0 by
    simp [collarGauge, lem34_ambientGauge, lem34_tanProj_eq_self htan, htan]
  by_cases hdiff : DifferentiableAt ℝ σ s
  · have hd_fst : HasDerivAt (fun u : ℝ => (σ u).1) (deriv σ s).1 s :=
      (ContinuousLinearMap.fst ℝ (Cn n) ℝ).hasFDerivAt.comp_hasDerivAt s hdiff.hasDerivAt
    have hd_sd : DifferentiableAt ℝ (signedDist U) (σ s).1 :=
      (hsd_c2.contDiffAt (tubularNbhd_mem_nhds hr₀ hp_fr)).differentiableAt (by norm_num)
    have hd_comp : HasDerivAt (signedDist U ∘ fun u : ℝ => (σ u).1)
        (fderiv ℝ (signedDist U) (σ s).1 (deriv σ s).1) s :=
      hd_sd.hasFDerivAt.comp_hasDerivAt s hd_fst
    have hev_zero : (signedDist U ∘ fun u : ℝ => (σ u).1) =ᶠ[𝓝 s] fun _ => (0 : ℝ) := by
      filter_upwards [isOpen_Ioo.mem_nhds hs] with u hu
      exact signedDist_eq_zero_of_mem_frontier (hM (hσ.2.2.2 u (Ioo_subset_Icc_self hu)).1)
    have hd_zero : HasDerivAt (signedDist U ∘ fun u : ℝ => (σ u).1) 0 s :=
      (hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev_zero
    rw [outwardUnitNormal, re_inner_realGrad]
    exact hd_comp.unique hd_zero
  · rw [deriv_zero_of_not_differentiableAt hdiff]
    simp

end Helpers

/-- Construction of the compact `C^∞` reference hypersurface `Σ = {x ∈ N_{r₁/2} : d̃(x) = 0}` and
the mutually inverse `C¹` bi-Lipschitz normal-segment maps between `frontier U` and `Σ` in
`[lem:reference]` (**Lemma 3.4**). -/
lemma lem_3_4_hypersurface {n : ℕ} (hn : 1 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hC2 : HasCkBoundary 2 U) :
    ∃ (r₁ : ℝ) (d_tilde t : Cn n → ℝ) (K : ℝ≥0),
      0 < r₁ ∧
      ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r₁) ∧
      (∀ x ∈ tubularNbhd U r₁, ‖realGrad (signedDist U) x‖ = 1) ∧
      (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r₁ →
        signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
      (∀ x ∈ tubularNbhd U r₁,
        x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
          outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
            realGrad (signedDist U) x) ∧
      ContDiffOn ℝ ∞ d_tilde (tubularNbhd U r₁) ∧
      ContDiffOn ℝ 1 t (tubularNbhd U r₁) ∧
      (∀ p ∈ frontier U, |t p| < r₁ / 2 ∧ d_tilde (normalCollarPt U p (t p)) = 0) ∧
      IsCompact {x ∈ tubularNbhd U (r₁ / 2) | d_tilde x = 0} ∧
      (∀ σ ∈ {x ∈ tubularNbhd U (r₁ / 2) | d_tilde x = 0}, fderiv ℝ d_tilde σ ≠ 0) ∧
      (fun p => normalCollarPt U p (t p)) '' frontier U =
        {x ∈ tubularNbhd U (r₁ / 2) | d_tilde x = 0} ∧
      (∀ p ∈ frontier U,
        normalCollarPt U p (t p) -
          (signedDist U (normalCollarPt U p (t p)) : ℂ) •
            realGrad (signedDist U) (normalCollarPt U p (t p)) = p) ∧
      (∀ σ ∈ {x ∈ tubularNbhd U (r₁ / 2) | d_tilde x = 0},
        normalCollarPt U (σ - (signedDist U σ : ℂ) • realGrad (signedDist U) σ)
          (t (σ - (signedDist U σ : ℂ) • realGrad (signedDist U) σ)) = σ) ∧
      LipschitzOnWith K (fun p => normalCollarPt U p (t p)) (frontier U) ∧
      LipschitzOnWith K (fun x => x - (signedDist U x : ℂ) • realGrad (signedDist U) x)
        {x ∈ tubularNbhd U (r₁ / 2) | d_tilde x = 0} := by
  have hfr_ne : (frontier U).Nonempty := frontier_nonempty_of_isBounded hn hD.nonempty hb
  have hfr_comp : IsCompact (frontier U) := lem34_isCompact_frontier hn hb hD
  obtain ⟨r₀, hr₀_pos, hsd_c2, hunit, hray, hret⟩ :=
    Cited.signedDist_contDiff hn 2 le_rfl U hb hD hC2
  let r₁ : ℝ := r₀ / 4
  have hr₁_pos : 0 < r₁ := by positivity
  have hr₁_4 : 4 * r₁ = r₀ := by dsimp [r₁]; ring
  have hr₁_lt : r₁ < r₀ := by linarith
  have hsub_r₁ : tubularNbhd U r₁ ⊆ tubularNbhd U r₀ := by
    intro x hx
    rw [mem_tubularNbhd_iff] at hx ⊢
    exact ⟨hx.1, hx.2.trans hr₁_lt⟩
  obtain ⟨d_tilde, hd_smooth, hd_val, hd_fderiv⟩ :=
    lem34_exists_smooth_signedDist_approx hn hb hD hr₁_pos hr₁_4 hsd_c2
  obtain ⟨s_W, hs_W_c1, hs_W_spec⟩ :=
    lem34_exists_normal_shift_root hr₁_pos hr₁_4 hsd_c2 hunit hray hret hd_smooth hd_val hd_fderiv
  let t : Cn n → ℝ := fun x => s_W (lem34_collarProj U x)
  have hπ_c1 : ContDiffOn ℝ 1 (lem34_collarProj U) (tubularNbhd U r₁) :=
    (lem34_contDiffOn_collarProj hsd_c2).mono hsub_r₁
  have hπ_maps : MapsTo (lem34_collarProj U) (tubularNbhd U r₁) (tubularNbhd U (r₁ / 4)) := by
    intro x hx
    exact frontier_subset_tubularNbhd (by positivity) (hret x (hsub_r₁ hx)).1
  have ht_c1 : ContDiffOn ℝ 1 t (tubularNbhd U r₁) := hs_W_c1.comp hπ_c1 hπ_maps
  have ht_fr : ∀ p ∈ frontier U, |t p| < r₁ / 2 ∧ d_tilde (normalCollarPt U p (t p)) = 0 := by
    intro p hp
    have hπ_p : lem34_collarProj U p = p := by
      simp [lem34_collarProj, signedDist_eq_zero_of_mem_frontier hp]
    have hp_W : p ∈ tubularNbhd U (r₁ / 4) := frontier_subset_tubularNbhd (by positivity) hp
    obtain ⟨h_abs, h_root, _⟩ := hs_W_spec p hp_W
    refine ⟨?_, ?_⟩
    · dsimp only [t]
      rwa [hπ_p]
    · dsimp only [t, normalCollarPt, outwardUnitNormal]
      rwa [hπ_p]
  let Sig : Set (Cn n) := {x ∈ tubularNbhd U (r₁ / 2) | d_tilde x = 0}
  have hSig_eq : Sig = {x : Cn n | bdist U x ≤ r₁ / 4} ∩ {x : Cn n | d_tilde x = 0} := by
    ext σ
    constructor
    · rintro ⟨hσ_tub, hσ_zero⟩
      rw [mem_tubularNbhd_iff] at hσ_tub
      have hbd_2r₁ : bdist U σ ≤ 2 * r₁ := by linarith [hσ_tub.2]
      have hdiff : |d_tilde σ - signedDist U σ| < r₁ / 8 :=
        (hd_val σ hbd_2r₁).trans_le (min_le_right _ _)
      rw [hσ_zero, zero_sub, abs_neg, abs_signedDist] at hdiff
      refine ⟨?_, hσ_zero⟩
      change bdist U σ ≤ r₁ / 4
      linarith
    · rintro ⟨hbd_le, hσ_zero⟩
      have hbd_le' : bdist U σ ≤ r₁ / 4 := hbd_le
      refine ⟨?_, hσ_zero⟩
      rw [mem_tubularNbhd_iff]
      exact ⟨hfr_ne, by linarith⟩
  have hSig_comp : IsCompact Sig := by
    rw [hSig_eq]
    exact (lem34_isCompact_bdist_le hn hb hD (r₁ / 4)).inter_right
      (isClosed_eq hd_smooth.continuous continuous_const)
  have hSig_reg : ∀ σ ∈ Sig, fderiv ℝ d_tilde σ ≠ 0 := by
    rintro σ ⟨hσ_tub, -⟩ hfd_zero
    have hσ_r₀ : σ ∈ tubularNbhd U r₀ := by
      rw [mem_tubularNbhd_iff] at hσ_tub ⊢
      exact ⟨hσ_tub.1, by linarith [hσ_tub.2]⟩
    have hbd_2r₁ : bdist U σ ≤ 2 * r₁ := by
      have hlt := ((mem_tubularNbhd_iff U (r₁ / 2) σ).mp hσ_tub).2
      linarith
    have hnorm_v : ‖realGrad (signedDist U) σ‖ = 1 := hunit σ hσ_r₀
    have hsd_one : fderiv ℝ (signedDist U) σ (realGrad (signedDist U) σ) = 1 := by
      rw [← re_inner_realGrad, inner_self_eq_norm_sq_to_K]
      simp [hnorm_v]
    have hdiff : |(fderiv ℝ d_tilde σ - fderiv ℝ (signedDist U) σ)
        (realGrad (signedDist U) σ)| < 1 / 4 := by
      calc |(fderiv ℝ d_tilde σ - fderiv ℝ (signedDist U) σ) (realGrad (signedDist U) σ)|
          ≤ ‖fderiv ℝ d_tilde σ - fderiv ℝ (signedDist U) σ‖ * ‖realGrad (signedDist U) σ‖ := by
            rw [← Real.norm_eq_abs]
            exact ContinuousLinearMap.le_opNorm _ _
        _ < (1 / 4) * 1 := by
            rw [hnorm_v, mul_one, mul_one]
            exact hd_fderiv σ hbd_2r₁
        _ = 1 / 4 := mul_one _
    rw [hfd_zero] at hdiff
    simp [hsd_one] at hdiff
    norm_num at hdiff
  have h_left_inv : ∀ p ∈ frontier U,
      normalCollarPt U p (t p) -
        (signedDist U (normalCollarPt U p (t p)) : ℂ) •
          realGrad (signedDist U) (normalCollarPt U p (t p)) = p ∧
      normalCollarPt U p (t p) ∈ Sig := by
    intro p hp
    obtain ⟨ht_lt, hd_zero⟩ := ht_fr p hp
    have h_abs_r₀ : |-t p| < r₀ := by
      rw [abs_neg]
      linarith
    have hpt_eq : normalCollarPt U p (t p) = p + ((-t p : ℝ) : ℂ) • outwardUnitNormal U p := by
      simp [normalCollarPt, sub_eq_add_neg]
    obtain ⟨_, hbd_pt, _, _, hproj_pt⟩ :=
      lem34_ray_signedDist_and_grad hr₀_pos hsd_c2 hunit hray hp h_abs_r₀
    rw [← hpt_eq, abs_neg] at hbd_pt
    rw [← hpt_eq] at hproj_pt
    refine ⟨hproj_pt, ?_, hd_zero⟩
    rw [mem_tubularNbhd_iff]
    exact ⟨hfr_ne, hbd_pt.symm ▸ ht_lt⟩
  have h_right_inv : ∀ σ ∈ Sig,
      normalCollarPt U (σ - (signedDist U σ : ℂ) • realGrad (signedDist U) σ)
        (t (σ - (signedDist U σ : ℂ) • realGrad (signedDist U) σ)) = σ := by
    rintro σ ⟨hσ_tub, hσ_zero⟩
    have hσ_r₀ : σ ∈ tubularNbhd U r₀ := by
      rw [mem_tubularNbhd_iff] at hσ_tub ⊢
      exact ⟨hσ_tub.1, by linarith [hσ_tub.2]⟩
    let p : Cn n := σ - (signedDist U σ : ℂ) • realGrad (signedDist U) σ
    obtain ⟨hp_fr, hnu_p⟩ := hret σ hσ_r₀
    have hp_fr' : p ∈ frontier U := hp_fr
    have hp_W : p ∈ tubularNbhd U (r₁ / 4) := frontier_subset_tubularNbhd (by positivity) hp_fr'
    have hπ_p : lem34_collarProj U p = p := by
      simp [lem34_collarProj, signedDist_eq_zero_of_mem_frontier hp_fr']
    let s : ℝ := -signedDist U σ
    have hs_abs : |s| < 3 * r₁ / 4 := by
      dsimp only [s]
      rw [abs_neg, abs_signedDist]
      linarith [((mem_tubularNbhd_iff U (r₁ / 2) σ).mp hσ_tub).2]
    have hcol_eq : p - (s : ℂ) • realGrad (signedDist U) p = σ := by
      dsimp only [p, s]
      have hnu_eq : realGrad (signedDist U) p = realGrad (signedDist U) σ := hnu_p
      rw [hnu_eq, Complex.ofReal_neg, neg_smul, sub_neg_eq_add, sub_add_cancel]
    have hd_root : d_tilde (p - (s : ℂ) • realGrad (signedDist U) p) = 0 := by
      rw [hcol_eq]
      exact hσ_zero
    have hs_eq : s = t p := by
      have h1 : s = s_W p := (hs_W_spec p hp_W).2.2 s hs_abs hd_root
      dsimp only [t]
      rw [hπ_p]
      exact h1
    change normalCollarPt U p (t p) = σ
    rw [← hs_eq]
    exact hcol_eq
  have himg_eq : (fun p => normalCollarPt U p (t p)) '' frontier U = Sig := by
    ext σ
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact (h_left_inv p hp).2
    · intro hσ
      refine ⟨σ - (signedDist U σ : ℂ) • realGrad (signedDist U) σ, ?_, h_right_inv σ hσ⟩
      have hσ_r₀ : σ ∈ tubularNbhd U r₀ := by
        have hlt := (mem_tubularNbhd_iff U (r₁ / 2) σ).mp hσ.1
        rw [mem_tubularNbhd_iff]
        exact ⟨hlt.1, by linarith [hlt.2]⟩
      exact (hret σ hσ_r₀).1
  have hfwd_c1 : ContDiffOn ℝ 1 (fun x => normalCollarPt U x (t x)) (tubularNbhd U r₁) := by
    have hnu1 : ContDiffOn ℝ 1 (outwardUnitNormal U) (tubularNbhd U r₁) :=
      (contDiffOn_outwardUnitNormal le_rfl hsd_c2).mono hsub_r₁
    have heq : (fun x => normalCollarPt U x (t x)) =
        fun x => x - t x • outwardUnitNormal U x := by
      ext x k
      simp [normalCollarPt, Complex.coe_smul]
    rw [heq]
    exact contDiffOn_id.sub (ht_c1.smul hnu1)
  obtain ⟨K₁, hlip₁⟩ := lem34_exists_lipschitzOnWith (isOpen_tubularNbhd U r₁) hfr_comp
    (frontier_subset_tubularNbhd hr₁_pos) hfwd_c1
  have hSig_sub_r₁ : Sig ⊆ tubularNbhd U r₁ := by
    rintro σ ⟨hσ_tub, -⟩
    rw [mem_tubularNbhd_iff] at hσ_tub ⊢
    exact ⟨hσ_tub.1, by linarith [hσ_tub.2]⟩
  obtain ⟨K₂, hlip₂⟩ := lem34_exists_lipschitzOnWith (isOpen_tubularNbhd U r₁) hSig_comp
    hSig_sub_r₁ hπ_c1
  let K : ℝ≥0 := max K₁ K₂
  exact ⟨r₁, d_tilde, t, K, hr₁_pos, hsd_c2.mono hsub_r₁, fun x hx => hunit x (hsub_r₁ hx),
    fun p hp s hs => hray p hp s (hs.trans hr₁_lt), fun x hx => hret x (hsub_r₁ hx),
    hd_smooth.contDiffOn, ht_c1, ht_fr, hSig_comp, hSig_reg, himg_eq,
    fun p hp => (h_left_inv p hp).1, h_right_inv,
    lem34_lipschitzOnWith_mono_coef hlip₁ (le_max_left K₁ K₂),
    lem34_lipschitzOnWith_mono_coef hlip₂ (le_max_right K₁ K₂)⟩

/-- Every connected component of the boundary of a bounded `C²` domain `U ⊂ ℂⁿ` (`n ≥ 1`) is
compact, connected, and uniformly locally Lipschitz path-connected, enabling
Theorem 3.2 and `Cited.wangZimmer_expandingCollar` over each boundary component. -/
lemma lem_3_4_component_lip {n : ℕ} (hn : 1 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hC2 : HasCkBoundary 2 U) :
    ∀ p ∈ frontier U,
      IsCompact (connectedComponentIn (frontier U) p) ∧
      IsConnected (connectedComponentIn (frontier U) p) ∧
      ∃ δ > 0, ∃ K ≥ 0,
        ∀ q₁ ∈ connectedComponentIn (frontier U) p,
        ∀ q₂ ∈ connectedComponentIn (frontier U) p, ‖q₁ - q₂‖ < δ →
          ∃ σ : ℝ → Cn n,
            IsAdmissibleCurve (connectedComponentIn (frontier U) p) q₁ q₂ σ ∧
            ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
              ‖σ s - σ t‖ ≤ K * ‖q₁ - q₂‖ * |s - t| := by
  have hfr_ne : (frontier U).Nonempty := frontier_nonempty_of_isBounded hn hD.nonempty hb
  have hfr_comp : IsCompact (frontier U) := lem34_isCompact_frontier hn hb hD
  obtain ⟨r₀, hr₀_pos, hsd_c2, _, _, hret⟩ :=
    Cited.signedDist_contDiff hn 2 le_rfl U hb hD hC2
  let K_half : Set (Cn n) := {x : Cn n | bdist U x ≤ r₀ / 2}
  have hK_half_comp : IsCompact K_half := lem34_isCompact_bdist_le hn hb hD (r₀ / 2)
  have hK_half_sub : K_half ⊆ tubularNbhd U r₀ := by
    intro x hx
    rw [mem_tubularNbhd_iff]
    change bdist U x ≤ r₀ / 2 at hx
    exact ⟨hfr_ne, by linarith⟩
  have hπ_c1 : ContDiffOn ℝ 1 (lem34_collarProj U) (tubularNbhd U r₀) :=
    lem34_contDiffOn_collarProj hsd_c2
  obtain ⟨L_π, hlip_π⟩ :=
    lem34_exists_lipschitzOnWith (isOpen_tubularNbhd U r₀) hK_half_comp hK_half_sub hπ_c1
  intro p hp
  set M_p : Set (Cn n) := connectedComponentIn (frontier U) p
  have hMp_conn : IsConnected M_p := isConnected_connectedComponentIn_iff.mpr hp
  have hMp_closed : IsClosed M_p := by
    refine closure_subset_iff_isClosed.mp ?_
    exact isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
      (subset_closure (mem_connectedComponentIn hp))
      (closure_minimal (connectedComponentIn_subset (frontier U) p) isClosed_frontier)
  have hMp_comp : IsCompact M_p :=
    hfr_comp.of_isClosed_subset hMp_closed (connectedComponentIn_subset (frontier U) p)
  refine ⟨hMp_comp, hMp_conn, r₀ / 2, half_pos hr₀_pos, (L_π : ℝ), NNReal.coe_nonneg L_π, ?_⟩
  intro q₁ hq₁ q₂ hq₂ hdist_lt
  have hq₁_fr : q₁ ∈ frontier U := connectedComponentIn_subset (frontier U) p hq₁
  have hq₂_fr : q₂ ∈ frontier U := connectedComponentIn_subset (frontier U) p hq₂
  let cl : ℝ → ℝ := fun s => max 0 (min 1 s)
  have hcl_lip : LipschitzWith 1 cl := by
    have h1 := (LipschitzWith.const (0 : ℝ)).max ((LipschitzWith.const (1 : ℝ)).min LipschitzWith.id)
    simpa using h1
  have hcl_mem : ∀ s : ℝ, 0 ≤ cl s ∧ cl s ≤ 1 := fun s =>
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 s)⟩
  let γ : ℝ → Cn n := fun s => q₁ + cl s • (q₂ - q₁)
  have hγ_mem : ∀ s : ℝ, γ s ∈ K_half := by
    intro s
    obtain ⟨hcl0, hcl1⟩ := hcl_mem s
    have hdist_q₁ : dist (γ s) q₁ ≤ ‖q₁ - q₂‖ := by
      rw [dist_eq_norm]
      dsimp only [γ]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hcl0, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) hcl1
    have hbd_le : bdist U (γ s) ≤ ‖q₁ - q₂‖ :=
      (bdist_le_dist_of_mem_frontier (γ s) hq₁_fr).trans hdist_q₁
    change bdist U (γ s) ≤ r₀ / 2
    linarith
  let σ : ℝ → Cn n := fun s => lem34_collarProj U (γ s)
  have hσ_bound : ∀ s t : ℝ, ‖σ s - σ t‖ ≤ (L_π : ℝ) * ‖q₁ - q₂‖ * |s - t| := by
    intro s t
    have hπ_st : dist (σ s) (σ t) ≤ (L_π : ℝ) * dist (γ s) (γ t) :=
      (lipschitzOnWith_iff_dist_le_mul.mp hlip_π) (γ s) (hγ_mem s) (γ t) (hγ_mem t)
    have hcl_st : |cl s - cl t| ≤ |s - t| := by
      simpa [Real.dist_eq] using hcl_lip.dist_le_mul s t
    have hγ_st : dist (γ s) (γ t) ≤ |s - t| * ‖q₁ - q₂‖ := by
      rw [dist_eq_norm]
      dsimp only [γ]
      have hsub_eq : (q₁ + cl s • (q₂ - q₁)) - (q₁ + cl t • (q₂ - q₁)) =
          (cl s - cl t) • (q₂ - q₁) := by
        rw [add_sub_add_left_eq_sub, ← sub_smul]
      rw [hsub_eq, norm_smul, Real.norm_eq_abs, norm_sub_rev]
      exact mul_le_mul_of_nonneg_right hcl_st (norm_nonneg _)
    rw [dist_eq_norm] at hπ_st
    calc ‖σ s - σ t‖
        ≤ (L_π : ℝ) * dist (γ s) (γ t) := hπ_st
      _ ≤ (L_π : ℝ) * (|s - t| * ‖q₁ - q₂‖) :=
          mul_le_mul_of_nonneg_left hγ_st (NNReal.coe_nonneg L_π)
      _ = (L_π : ℝ) * ‖q₁ - q₂‖ * |s - t| := by ring
  have hσ_lip : LipschitzWith (L_π * ‖q₁ - q₂‖₊) σ := by
    refine LipschitzWith.of_dist_le_mul fun s t => ?_
    rw [dist_eq_norm, Real.dist_eq, NNReal.coe_mul, coe_nnnorm]
    exact hσ_bound s t
  have hσ_zero : σ 0 = q₁ := by
    have hγ0 : γ 0 = q₁ := by simp [γ, cl]
    simp [σ, hγ0, lem34_collarProj, signedDist_eq_zero_of_mem_frontier hq₁_fr]
  have hσ_one : σ 1 = q₂ := by
    have hγ1 : γ 1 = q₂ := by simp [γ, cl]
    simp [σ, hγ1, lem34_collarProj, signedDist_eq_zero_of_mem_frontier hq₂_fr]
  have hσ_in_fr : σ '' Set.Icc (0 : ℝ) 1 ⊆ frontier U := by
    rintro _ ⟨s, _, rfl⟩
    exact (hret (γ s) (hK_half_sub (hγ_mem s))).1
  have hσ_preconn : IsPreconnected (σ '' Set.Icc (0 : ℝ) 1) :=
    isPreconnected_Icc.image σ hσ_lip.continuous.continuousOn
  have hq₁_in_img : q₁ ∈ σ '' Set.Icc (0 : ℝ) 1 :=
    ⟨0, ⟨le_rfl, zero_le_one⟩, hσ_zero⟩
  have himg_sub_Mp : σ '' Set.Icc (0 : ℝ) 1 ⊆ M_p := by
    dsimp only [M_p]
    rw [connectedComponentIn_eq hq₁]
    exact hσ_preconn.subset_connectedComponentIn hq₁_in_img hσ_in_fr
  refine ⟨σ, ⟨⟨L_π * ‖q₁ - q₂‖₊, hσ_lip⟩, hσ_zero, hσ_one,
    fun s hs => himg_sub_Mp (mem_image_of_mem σ hs)⟩,
    fun s _ t _ => hσ_bound s t⟩

/-- Consequence of `[lem:reference]` (**Lemma 3.4**) for **Lemma 3.1**: a continuous, positive,
real-homogeneous transverse gauge `H` defined on `T ∂U` over a bounded `C²` domain `U` (`n ≥ 1`)
that satisfies the Hardy inequality on tangent vectors `v ∈ T_p ∂U` grows exponentially in `t`
at rate `1 / A` and dominates its initial level `H_0`. -/
lemma lem_3_4_hardy_growth {n : ℕ} (hn : 1 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hC2 : HasCkBoundary 2 U)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    (A : ℝ) (hA : 0 < A)
    (hhardy : ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v) :
    ∃ b B : ℝ, 0 < b ∧ 1 ≤ B ∧
      ∀ t : ℝ, 0 ≤ t → ∀ p ∈ frontier U, ∀ v : Cn n,
        (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
        b * Real.exp (t / A) * ‖v‖ ≤ H t p v ∧ H 0 p v ≤ B * H t p v := by
  have hfr_comp : IsCompact (frontier U) := lem34_isCompact_frontier hn hb hD
  obtain ⟨r₀, hr₀_pos, hsd_c2, hunit, _, _⟩ :=
    Cited.signedDist_contDiff hn 2 le_rfl U hb hD hC2
  obtain ⟨hcont_ext, hhom_ext, hpos_ext, hhardy_ext, hagree⟩ :=
    lem34_ambientGauge_props hr₀_pos hsd_c2 hunit hcont hhom hpos hA hhardy
  obtain ⟨b, B, hb_pos, hB_ge, hbounds⟩ :=
    lem_3_1 (frontier U) hfr_comp (lem34_ambientGauge U A H)
      hcont_ext hhom_ext hpos_ext A hA hhardy_ext
  refine ⟨b, B, hb_pos, hB_ge, fun t ht p hp v htan => ?_⟩
  obtain ⟨h1, h2⟩ := hbounds t ht p hp v
  rw [hagree t p v htan] at h1
  rw [hagree 0 p v htan, hagree t p v htan] at h2
  exact ⟨h1, h2⟩

/-- Consequence of `[lem:reference]` (**Lemma 3.4**) for **Theorem 3.2** and **Lemma 3.3**: over
a bounded `C²` domain `U` (`n ≥ 1`), a tangent collar gauge `H` satisfying the Hardy inequality on
`T ∂U` induces proper Gromov hyperbolic component collars, and under two-sided normal splitting
with a domain gauge `F` locally uniformly comparable to the Euclidean norm, `(U, integratedDist U F)`
is proper, geodesic, and Gromov hyperbolic. -/
lemma lem_3_4_collar_gh {n : ℕ} (hn : 1 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hC2 : HasCkBoundary 2 U) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀_tub : ∃ r_tub : ℝ, r₀ < r_tub ∧
      ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub) ∧
      (∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1) ∧
      (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
        signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
      (∀ x ∈ tubularNbhd U r_tub,
        x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
          outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
            realGrad (signedDist U) x))
    (F : Cn n → Cn n → ℝ)
    (hF_hom : ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v)
    (hF_loc : ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    (A c C : ℝ) (hA : 0 < A) (hc : 0 < c) (hC : c ≤ C)
    (hhardy : ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
      F (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
        C * (|a| + H t p v)) :
    (∀ p ∈ frontier U,
      IsProperFor
        (integratedDist (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
        (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) ∧
      IsGromovHyperbolicFor
        (integratedDist (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
        (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ))) ∧
    IsProperFor (integratedDist U F) U ∧
    IsGeodesicFor (integratedDist U F) U ∧
    IsGromovHyperbolicFor (integratedDist U F) U := by
  have hcomp_lip := lem_3_4_component_lip hn U hb hD hC2
  obtain ⟨r_sd, hr_sd_pos, hsd_c2, hunit, _, _⟩ :=
    Cited.signedDist_contDiff hn 2 le_rfl U hb hD hC2
  obtain ⟨hcont_ext, hhom_ext, hpos_ext, hhardy_ext, _⟩ :=
    lem34_ambientGauge_props hr_sd_pos hsd_c2 hunit hcont hhom hpos hA hhardy
  have hfr_comp : IsCompact (frontier U) := lem34_isCompact_frontier hn hb hD
  obtain ⟨_, B, _, hB_ge, hbounds⟩ :=
    lem_3_1 (frontier U) hfr_comp (lem34_ambientGauge U A H)
      hcont_ext hhom_ext hpos_ext A hA hhardy_ext
  have hcollar_all : ∀ p ∈ frontier U,
      IsProperFor
        (integratedDist (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
        (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) ∧
      IsGromovHyperbolicFor
        (integratedDist (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
        (connectedComponentIn (frontier U) p ×ˢ Set.Ici (0 : ℝ)) := by
    intro p hp
    set M_p : Set (Cn n) := connectedComponentIn (frontier U) p
    have hMp_sub : M_p ⊆ frontier U := connectedComponentIn_subset (frontier U) p
    obtain ⟨hMp_comp, hMp_conn, hMp_lip⟩ := hcomp_lip p hp
    have hcont_Mp : ContinuousOn
        (fun x : ℝ × Cn n × Cn n => lem34_ambientGauge U A H x.1 x.2.1 x.2.2)
        (Set.Ici (0 : ℝ) ×ˢ M_p ×ˢ Set.univ) :=
      hcont_ext.mono fun _ hx => ⟨hx.1, hMp_sub hx.2.1, trivial⟩
    obtain ⟨_, _, hp_ext, _, hgh_ext, _, _, _⟩ :=
      thm_3_2 M_p hMp_comp hMp_conn hMp_lip (lem34_ambientGauge U A H)
        hcont_Mp
        (fun t ht q hq a v => hhom_ext t ht q (hMp_sub hq) a v)
        (fun t ht q hq v hv => hpos_ext t ht q (hMp_sub hq) v hv)
        A B hA hB_ge
        (fun q hq v t ht => hhardy_ext q (hMp_sub hq) v t ht)
        (fun t ht q hq v => (hbounds t ht q (hMp_sub hq) v).2)
    have hdist_eq :=
      lem34_collarGauge_integratedDist_eq hr_sd_pos hsd_c2 hMp_sub A H
    rw [hdist_eq]
    exact ⟨hp_ext, hgh_ext⟩
  refine ⟨hcollar_all, ?_⟩
  exact lem_3_3 hn U hb hD hC2 r₀ hr₀ hr₀_tub F hF_hom hF_loc H hcont hhom hpos c C hc hC hsplit
    (fun p hp => (hcollar_all p hp).1) (fun p hp => (hcollar_all p hp).2)

/-- [lem:reference] **Lemma 3.4** (A smooth reference hypersurface). Let `U ⊂ ℂⁿ` (`n ≥ 1`) be a
bounded domain with `C²` boundary (`HasCkBoundary 2 U`) and outward unit normal
`outwardUnitNormal U`. Then:
1. There exist `r₁ > 0`, a `C^∞` smoothed distance `d_tilde` on `tubularNbhd U r₁`, a `C¹`
 normal-shift function `t` on `tubularNbhd U r₁` with `|t p| < r₁ / 2` on `frontier U`, and a
 bi-Lipschitz constant `K : ℝ≥0` such that `Σ = {x ∈ tubularNbhd U (r₁ / 2) | d_tilde x = 0}`
 is a compact smooth hypersurface (`fderiv ℝ d_tilde σ ≠ 0`), and the nearest-point projection
 `h(σ) = σ - signedDist U σ • realGrad (signedDist U) σ` and normal-segment shift
 `p ↦ normalCollarPt U p (t p)` are mutually inverse `C¹` bi-Lipschitz maps between `Σ` and
 `frontier U` with each `σ ∈ Σ` lying on the normal segment through `h(σ)`.
2. Every connected component of `frontier U` is compact, connected, and uniformly locally Lipschitz
 path-connected, and consequently Lemma 3.1, Theorem 3.2, and Lemma 3.3 apply to
 tangent collar gauges over `∂U`. -/
theorem lem_3_4 {n : ℕ} (hn : 1 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hC2 : HasCkBoundary 2 U) :
    (∃ (r₁ : ℝ) (d_tilde t : Cn n → ℝ) (K : ℝ≥0),
      0 < r₁ ∧
      ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r₁) ∧
      (∀ x ∈ tubularNbhd U r₁, ‖realGrad (signedDist U) x‖ = 1) ∧
      (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r₁ →
        signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
      (∀ x ∈ tubularNbhd U r₁,
        x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
          outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
            realGrad (signedDist U) x) ∧
      ContDiffOn ℝ ∞ d_tilde (tubularNbhd U r₁) ∧
      ContDiffOn ℝ 1 t (tubularNbhd U r₁) ∧
      (∀ p ∈ frontier U, |t p| < r₁ / 2 ∧ d_tilde (normalCollarPt U p (t p)) = 0) ∧
      IsCompact {x ∈ tubularNbhd U (r₁ / 2) | d_tilde x = 0} ∧
      (∀ σ ∈ {x ∈ tubularNbhd U (r₁ / 2) | d_tilde x = 0}, fderiv ℝ d_tilde σ ≠ 0) ∧
      (fun p => normalCollarPt U p (t p)) '' frontier U =
        {x ∈ tubularNbhd U (r₁ / 2) | d_tilde x = 0} ∧
      (∀ p ∈ frontier U,
        normalCollarPt U p (t p) -
          (signedDist U (normalCollarPt U p (t p)) : ℂ) •
            realGrad (signedDist U) (normalCollarPt U p (t p)) = p) ∧
      (∀ σ ∈ {x ∈ tubularNbhd U (r₁ / 2) | d_tilde x = 0},
        normalCollarPt U (σ - (signedDist U σ : ℂ) • realGrad (signedDist U) σ)
          (t (σ - (signedDist U σ : ℂ) • realGrad (signedDist U) σ)) = σ) ∧
      LipschitzOnWith K (fun p => normalCollarPt U p (t p)) (frontier U) ∧
      LipschitzOnWith K (fun x => x - (signedDist U x : ℂ) • realGrad (signedDist U) x)
        {x ∈ tubularNbhd U (r₁ / 2) | d_tilde x = 0}) ∧
    (∀ p ∈ frontier U,
      IsCompact (connectedComponentIn (frontier U) p) ∧
      IsConnected (connectedComponentIn (frontier U) p) ∧
      ∃ δ > 0, ∃ K ≥ 0,
        ∀ q₁ ∈ connectedComponentIn (frontier U) p,
        ∀ q₂ ∈ connectedComponentIn (frontier U) p, ‖q₁ - q₂‖ < δ →
          ∃ σ : ℝ → Cn n,
            IsAdmissibleCurve (connectedComponentIn (frontier U) p) q₁ q₂ σ ∧
            ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
              ‖σ s - σ t‖ ≤ K * ‖q₁ - q₂‖ * |s - t|) ∧
    (∀ (H : ℝ → Cn n → Cn n → ℝ) (A : ℝ),
      ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
        (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ) →
      (∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
        (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
        ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v) →
      (∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
        (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v) →
      0 < A →
      (∀ p ∈ frontier U, ∀ v : Cn n,
        (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ t : ℝ, 0 ≤ t →
        (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v) →
      ∃ b B : ℝ, 0 < b ∧ 1 ≤ B ∧
        ∀ t : ℝ, 0 ≤ t → ∀ p ∈ frontier U, ∀ v : Cn n,
          (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
          b * Real.exp (t / A) * ‖v‖ ≤ H t p v ∧ H 0 p v ≤ B * H t p v) ∧
    (∀ (r₀ : ℝ) (F : Cn n → Cn n → ℝ) (H : ℝ → Cn n → Cn n → ℝ) (A c C : ℝ),
      0 < r₀ →
      (∃ r_tub : ℝ, r₀ < r_tub ∧
        ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub) ∧
        (∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1) ∧
        (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
          signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
        (∀ x ∈ tubularNbhd U r_tub,
          x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
            outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
              realGrad (signedDist U) x)) →
      (∀ z ∈ U, ∀ (a : ℝ) (v : Cn n), F z ((a : ℂ) • v) = |a| * F z v) →
      (∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
        ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n, c₀ * ‖v‖ ≤ F z v ∧ F z v ≤ C₀ * ‖v‖) →
      ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
        (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ) →
      (∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
        (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
        ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v) →
      (∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
        (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v) →
      0 < A → 0 < c → c ≤ C →
      (∀ p ∈ frontier U, ∀ v : Cn n,
        (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ t : ℝ, 0 ≤ t →
        (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v) →
      (∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
        (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
        c * (|a| + H t p v) ≤
          F (normalCollarMap U r₀ p t)
            (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
              (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
        F (normalCollarMap U r₀ p t)
            (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
              (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
          C * (|a| + H t p v)) →
      IsProperFor (integratedDist U F) U ∧
      IsGeodesicFor (integratedDist U F) U ∧
      IsGromovHyperbolicFor (integratedDist U F) U) := by
  refine ⟨lem_3_4_hypersurface hn U hb hD hC2,
    lem_3_4_component_lip hn U hb hD hC2,
    fun H A hcont hhom hpos hA hhardy =>
      lem_3_4_hardy_growth hn U hb hD hC2 H hcont hhom hpos A hA hhardy,
    fun r₀ F H A c C hr₀ hr₀_tub hF_hom hF_loc hcont hhom hpos hA hc hC hhardy hsplit =>
      (lem_3_4_collar_gh hn U hb hD hC2 r₀ hr₀ hr₀_tub F hF_hom hF_loc
        H hcont hhom hpos A c C hA hc hC hhardy hsplit).2⟩

end CConvexGromov.Paper
