import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Cited.HopfRinow
import CConvexGromov.Paper.S02.Lem_2_2
import CConvexGromov.Paper.S02.Lem_2_3

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 2.4: Properness and geodesicity of `d^{(k)}_Ω` and `k_Ω` (`[lem:proper]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov

section Aux

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace

/-! ### 1. Auxiliary gauge homogeneity, subspace bounds, and finite curve length -/

private lemma exists_submodule_finrank_eq_of_ne_zero {n : ℕ} {v : Cn n} (hv : v ≠ 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k ∧ v ∈ V := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
      intro _
      exact ⟨Submodule.span ℂ {v}, finrank_span_singleton hv, Submodule.mem_span_singleton_self v⟩
  | succ m _ ih =>
      intro hmn
      obtain ⟨V, hfin, hvV⟩ := ih (by omega)
      have hfin_Cn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
      have hV_ne_top : V ≠ ⊤ := by
        rw [ne_eq, Submodule.eq_top_iff_finrank_eq, hfin, hfin_Cn]
        omega
      obtain ⟨x, hx⟩ : ∃ x : Cn n, x ∉ V := by
        by_contra! hall
        apply hV_ne_top
        ext y
        simp [hall y]
      exact ⟨V ⊔ Submodule.span ℂ {x},
        by rw [Submodule.finrank_sup_span_singleton hx, hfin],
        Submodule.mem_sup_left hvV⟩

private lemma bdist_le_planeRadius_and_le_dirRadius {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {z : Cn n} (hz : z ∈ Ω)
    {v : Cn n} (hv : v ≠ 0) {V : Submodule ℂ (Cn n)} (hvV : v ∈ V) :
    bdist Ω z ≤ planeRadius Ω z V ∧ planeRadius Ω z V ≤ dirRadius Ω z v := by
  have hn : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    exact hv (Subsingleton.elim v 0)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
  let SV : Set ℝ := {r : ℝ | 0 < r ∧ ∀ y ∈ V, ‖y‖ < r → z + y ∈ Ω}
  let Sv : Set ℝ := {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ Ω}
  have hsub : SV ⊆ Sv := by
    rintro r ⟨hr, hmem⟩
    refine ⟨hr, fun ζ hζ => hmem ((ζ / (‖v‖ : ℂ)) • v) (V.smul_mem _ hvV) ?_⟩
    rwa [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      div_mul_cancel₀ _ hv_pos.ne']
  have hbdd_v : BddAbove Sv := bddAbove_dirRadius_set_of_isBounded hb hv
  have hbdd_V : BddAbove SV := hbdd_v.mono hsub
  have hbd_mem : bdist Ω z ∈ SV := by
    refine ⟨hbd_pos, fun y _ hy => ball_bdist_subset_of_isOpen hΩ hz ?_⟩
    rwa [Metric.mem_ball, dist_self_add_left]
  exact ⟨le_csSup hbdd_V hbd_mem, csSup_le_csSup hbdd_v ⟨bdist Ω z, hbd_mem⟩ hsub⟩

private lemma truncDirGauge_le_div_bdist {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {z : Cn n} (hz : z ∈ Ω) (v : Cn n) :
    truncDirGauge Ω k z v ≤ ‖v‖ / bdist Ω z := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [truncDirGauge]
  · have hn : 1 ≤ n := hk1.trans hkn
    have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
    obtain ⟨V₀, hfin₀, hvV₀⟩ := exists_submodule_finrank_eq_of_ne_zero hv k hk1 hkn
    let T : Set ℝ := {r : ℝ | ∃ W : Submodule ℂ (Cn n),
      Module.finrank ℂ W = k ∧ v ∈ W ∧ r = planeRadius Ω z W}
    have hbdd : BddAbove T := by
      refine ⟨dirRadius Ω z v, ?_⟩
      rintro _ ⟨W, _, hvW, rfl⟩
      exact (bdist_le_planeRadius_and_le_dirRadius hΩ hb hz hv hvW).2
    have hbd_le : bdist Ω z ≤ kDirRadius Ω k z v :=
      (bdist_le_planeRadius_and_le_dirRadius hΩ hb hz hv hvV₀).1.trans
        (le_csSup hbdd ⟨V₀, hfin₀, hvV₀, rfl⟩)
    exact div_le_div_of_nonneg_left (norm_nonneg v) hbd_pos hbd_le

private lemma kDirRadius_smul {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (z : Cn n)
    {c : ℂ} (hc : c ≠ 0) (v : Cn n) :
    kDirRadius Ω k z (c • v) = kDirRadius Ω k z v := by
  unfold kDirRadius
  congr 1
  ext r
  refine exists_congr fun V => and_congr_right fun _ => and_congr_left fun _ => ?_
  exact ⟨fun hcv => inv_smul_smul₀ hc v ▸ V.smul_mem c⁻¹ hcv, fun hv => V.smul_mem c hv⟩

private lemma truncDirGauge_smul {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (z : Cn n)
    (c : ℂ) (v : Cn n) :
    truncDirGauge Ω k z (c • v) = ‖c‖ * truncDirGauge Ω k z v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [truncDirGauge_zero]
  · simp [truncDirGauge, kDirRadius_smul Ω k z hc v, norm_smul, mul_div_assoc]

private lemma truncDirGauge_real_smul {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (z : Cn n)
    (a : ℝ) (v : Cn n) :
    truncDirGauge Ω k z (a • v) = |a| * truncDirGauge Ω k z v := by
  have hsmul : a • v = (a : ℂ) • v := by ext i; simp [Complex.real_smul]
  rw [hsmul, truncDirGauge_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma truncDirGauge_neg {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (z : Cn n) (v : Cn n) :
    truncDirGauge Ω k z (-v) = truncDirGauge Ω k z v := by
  simpa using truncDirGauge_smul Ω k z (-1 : ℂ) v

private lemma exists_isAdmissibleCurve_of_isDomain {n : ℕ} {Ω : Set (Cn n)} (hD : IsDomain Ω)
    {z w : Cn n} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω z w σ := by
  let U : Set (Cn n) := {x | x ∈ Ω ∧ ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω z x σ}
  have hseg_ball : ∀ {x y : Cn n} {ε : ℝ}, y ∈ Metric.ball x ε → Metric.ball x ε ⊆ Ω →
      IsAdmissibleCurve Ω x y (segmentCurve x y) := by
    intro x y ε hy hball
    refine isAdmissibleCurve_segmentCurve fun t ht => hball ?_
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    have hx_mem : x ∈ Metric.ball x ε :=
      Metric.mem_ball_self (dist_nonneg.trans_lt (Metric.mem_ball.mp hy))
    exact convex_ball x ε hx_mem hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxΩ, σ₁, hσ₁⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD.isOpen x hxΩ
    exact ⟨ε, hε, fun y hy => ⟨hball hy, _, hσ₁.concat (hseg_ball hy hball)⟩⟩
  have hV_open : IsOpen (Ω \ U) := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxΩ, hxU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD.isOpen x hxΩ
    refine ⟨ε, hε, fun y hy => ⟨hball hy, ?_⟩⟩
    rintro ⟨_, σ₁, hσ₁⟩
    have hseg_yx : IsAdmissibleCurve Ω y x (segmentCurve y x) := by
      refine isAdmissibleCurve_segmentCurve fun t ht => hball ?_
      have heq : y + t • (x - y) = (1 - t) • y + t • x := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq]
      exact convex_ball x ε hy (Metric.mem_ball_self hε) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact hxU ⟨hxΩ, _, hσ₁.concat hseg_yx⟩
  have hzU : z ∈ U := ⟨hz, _, IsAdmissibleCurve.const hz⟩
  by_contra hnw
  have hwV : w ∈ Ω \ U := ⟨hw, fun hwU => hnw hwU.2⟩
  have hsub : Ω ⊆ U ∪ (Ω \ U) := fun x hx => by
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr ⟨hx, hxU⟩
  obtain ⟨x, _, hxU, hxV⟩ :=
    hD.isConnected.isPreconnected U (Ω \ U) hU_open hV_open hsub ⟨z, hz, hzU⟩ ⟨w, hw, hwV⟩
  exact hxV.2 hxU

private lemma norm_deriv_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ → E} {K : ℝ≥0} (hσ : LipschitzWith K σ) (t : ℝ) :
    ‖deriv σ t‖ ≤ K := by
  by_cases hd : DifferentiableAt ℝ σ t
  · have h := hd.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at h
    have h_norm : Tendsto (fun s => ‖(s - t)⁻¹ • (σ s - σ t)‖) (𝓝[>] t) (𝓝 ‖deriv σ t‖) :=
      (continuous_norm.continuousAt.tendsto.comp h).mono_left (nhdsGT_le_nhdsNE t)
    refine le_of_tendsto h_norm ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    have hst : 0 < s - t := sub_pos.mpr hs
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hst, ← dist_eq_norm, inv_mul_le_iff₀ hst]
    simpa [Real.dist_eq, abs_of_pos hst, mul_comm] using hσ.dist_le_mul s t
  · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]
    exact NNReal.coe_nonneg K

private lemma gaugeLength_ne_top_of_le_div_bdist {n : ℕ} {Ω : Set (Cn n)}
    (hn : 1 ≤ n) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    {F : Cn n → Cn n → ℝ} (hF_bd : ∀ z ∈ Ω, ∀ v : Cn n, F z v ≤ ‖v‖ / bdist Ω z)
    {z w : Cn n} {σ : ℝ → Cn n} (hσ : IsAdmissibleCurve Ω z w σ) :
    gaugeLength F σ ≠ ⊤ := by
  rcases hσ with ⟨⟨K, hσ_lip⟩, _, _, hσ_mem⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (((continuous_bdist Ω).comp hσ_lip.continuous).continuousOn)
  set δ := bdist Ω (σ t₀)
  have hδ_pos : 0 < δ := bdist_pos_of_isBounded hn hD.isOpen hb (hσ_mem t₀ ht₀)
  have hle : gaugeLength F σ ≤ ENNReal.ofReal ((K : ℝ) / δ) := by
    unfold gaugeLength
    have hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ENNReal.ofReal (F (σ t) (deriv σ t)) ≤ ENNReal.ofReal ((K : ℝ) / δ) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal ?_
      have hbd_ge : δ ≤ bdist Ω (σ t) := hmin ht
      calc F (σ t) (deriv σ t)
          ≤ ‖deriv σ t‖ / bdist Ω (σ t) := hF_bd (σ t) (hσ_mem t ht) (deriv σ t)
        _ ≤ ‖deriv σ t‖ / δ := div_le_div_of_nonneg_left (norm_nonneg _) hδ_pos hbd_ge
        _ ≤ (K : ℝ) / δ := div_le_div_of_nonneg_right (norm_deriv_le_of_lipschitzWith hσ_lip t)
            hδ_pos.le
    calc ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (F (σ t) (deriv σ t))
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((K : ℝ) / δ) := lintegral_mono_ae hae
      _ = ENNReal.ofReal ((K : ℝ) / δ) := by simp [Real.volume_Icc]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-! ### 2. Global Euclidean lower bound and local Euclidean upper bound -/

private lemma diam_pos_of_isDomain {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) :
    0 < Metric.diam Ω := by
  obtain ⟨z₀, hz₀⟩ := hD.nonempty
  exact (bdist_pos_of_isBounded hn hD.isOpen hb hz₀).trans_le
    (bdist_le_diam_of_isBounded hn hD.nonempty hb (subset_closure hz₀))

private lemma inv_four_diam_mul_dist_le_truncDirGaugeDist {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {z w : Cn n} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    (4 * Metric.diam Ω)⁻¹ * dist z w ≤ truncDirGaugeDist Ω k z w := by
  have hn : 1 ≤ n := hk1.trans hkn
  set D := Metric.diam Ω
  have hD_pos : 0 < D := diam_pos_of_isDomain hn hb hD
  rcases eq_or_ne z w with rfl | hzw
  · simp [truncDirGaugeDist, integratedDist_nonneg]
  · set v : Cn n := w - z
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr hzw.symm
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
    have hv_le_D : ‖v‖ ≤ D := by
      simpa [v, dist_eq_norm] using Metric.dist_le_diam_of_mem hb hw hz
    let ℓ : Cn n →L[ℂ] ℂ := ((‖v‖ : ℂ)⁻¹) • innerSL ℂ v
    have h_inner_apply : ∀ u : Cn n, innerSL ℂ v u = ⟪v, u⟫_ℂ := fun _ => rfl
    have hℓ_v : ℓ v = (‖v‖ : ℂ) := by
      simp [ℓ, h_inner_apply, inner_self_eq_norm_sq_to_K, sq, inv_mul_cancel_left₀ hvn]
    have hℓ_ne : ℓ ≠ 0 := by
      intro h0
      apply hvn
      simpa [h0] using hℓ_v.symm
    have hℓ_norm : ∀ u : Cn n, ‖ℓ u‖ ≤ ‖u‖ := by
      intro u
      dsimp [ℓ]
      rw [smul_apply, h_inner_apply, smul_eq_mul, norm_mul,
        norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      calc ‖v‖⁻¹ * ‖⟪v, u⟫_ℂ‖
          ≤ ‖v‖⁻¹ * (‖v‖ * ‖u‖) :=
            mul_le_mul_of_nonneg_left (norm_inner_le_norm v u) (inv_nonneg.mpr hv_pos.le)
        _ = ‖u‖ := inv_mul_cancel_left₀ hv_pos.ne' ‖u‖
    let c : ℂ := ℓ z - ((2 * D : ℝ) : ℂ)
    have hdisj : ∀ u ∈ Ω, ℓ u ≠ c := by
      intro u hu huc
      have hdiff : ℓ (u - z) = -((2 * D : ℝ) : ℂ) := by
        rw [map_sub, huc]
        dsimp [c]
        ring
      have hnorm : ‖ℓ (u - z)‖ = 2 * D := by
        rw [hdiff, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      have h1 : 2 * D ≤ ‖u - z‖ := hnorm ▸ hℓ_norm (u - z)
      have h2 : ‖u - z‖ ≤ D := by
        simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hb hu hz
      linarith
    have hzc_norm : ‖ℓ z - c‖ = 2 * D := by
      have heq : ℓ z - c = ((2 * D : ℝ) : ℂ) := by dsimp [c]; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hwc_norm : ‖ℓ w - c‖ = 2 * D + ‖v‖ := by
      have heq : ℓ w - c = ((2 * D + ‖v‖ : ℝ) : ℂ) := by
        have hwz : ℓ w - ℓ z = (‖v‖ : ℂ) := by
          rw [← map_sub]
          exact hℓ_v
        dsimp [c]
        calc ℓ w - (ℓ z - ((2 * D : ℝ) : ℂ))
            = (ℓ w - ℓ z) + ((2 * D : ℝ) : ℂ) := by ring
          _ = (‖v‖ : ℂ) + ((2 * D : ℝ) : ℂ) := by rw [hwz]
          _ = ((2 * D + ‖v‖ : ℝ) : ℂ) := by push_cast; ring
      rw [heq, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hlem := lem_2_2_1 Ω hb hD hs ℓ c hℓ_ne hdisj k hk1 hkn z hz w hw
    rw [hzc_norm, hwc_norm] at hlem
    have hden_pos : 0 < 2 * D + ‖v‖ := by positivity
    have hlog_le : Real.log ((2 * D) / (2 * D + ‖v‖)) ≤ - (‖v‖ / (2 * D + ‖v‖)) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos two_pos hD_pos) hden_pos)
      have h2 : (2 * D) / (2 * D + ‖v‖) - 1 = - (‖v‖ / (2 * D + ‖v‖)) := by
        field_simp [hden_pos.ne']
        ring
      linarith
    have hrat_le : ‖v‖ / (2 * D + ‖v‖) ≤ |Real.log ((2 * D) / (2 * D + ‖v‖))| := by
      have hneg : ‖v‖ / (2 * D + ‖v‖) ≤ - Real.log ((2 * D) / (2 * D + ‖v‖)) := by linarith
      exact hneg.trans (neg_le_abs _)
    have hdist_eq : dist z w = ‖v‖ := by simp [v, dist_eq_norm, norm_sub_rev]
    calc (4 * D)⁻¹ * dist z w
        = ‖v‖ / (4 * D) := by rw [hdist_eq, inv_mul_eq_div]
      _ ≤ ‖v‖ / (2 * D + ‖v‖) :=
          div_le_div_of_nonneg_left hv_pos.le hden_pos (by linarith)
      _ ≤ |Real.log ((2 * D) / (2 * D + ‖v‖))| := hrat_le
      _ ≤ truncDirGaugeDist Ω k z w := hlem

/-! ### 3. Curve rescaling and approximate midpoints for homogeneous gauges -/

private lemma deriv_comp_affine {n : ℕ} (σ : ℝ → Cn n) {a : ℝ} (ha : a ≠ 0) (b s : ℝ) :
    deriv (fun r : ℝ => σ (a * r + b)) s = a • deriv σ (a * s + b) := by
  by_cases hd : DifferentiableAt ℝ σ (a * s + b)
  · have hcomp : HasDerivAt (σ ∘ fun r : ℝ => a * r + b) (a • deriv σ (a * s + b)) s := by
      simpa using hd.hasDerivAt.scomp s (((hasDerivAt_id s).const_mul a).add_const b)
    exact hcomp.deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun r : ℝ => σ (a * r + b)) s := by
      intro hc
      apply hd
      have harg : (fun u : ℝ => a⁻¹ * (u - b)) (a * s + b) = s := by
        field_simp [ha]
        ring
      have hc' : DifferentiableAt ℝ (fun r : ℝ => σ (a * r + b))
          ((fun u : ℝ => a⁻¹ * (u - b)) (a * s + b)) := harg.symm ▸ hc
      have hin : DifferentiableAt ℝ (fun u : ℝ => a⁻¹ * (u - b)) (a * s + b) :=
        (differentiableAt_id.sub_const b).const_mul a⁻¹
      have hcomp := DifferentiableAt.comp (a * s + b) hc' hin
      have heq : ((fun r : ℝ => σ (a * r + b)) ∘ fun u : ℝ => a⁻¹ * (u - b)) = σ := by
        funext u
        exact congrArg σ (by field_simp [ha]; ring)
      rwa [heq] at hcomp
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', smul_zero]

private lemma isAdmissibleCurve_comp_affine {n : ℕ} {Ω : Set (Cn n)} {x y : Cn n}
    {σ : ℝ → Cn n} (hσ : IsAdmissibleCurve Ω x y σ)
    {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hab : a + b ≤ 1) :
    IsAdmissibleCurve Ω (σ b) (σ (a + b)) (fun s : ℝ => σ (a * s + b)) := by
  rcases hσ with ⟨⟨K, hlip⟩, _, _, hmem⟩
  refine ⟨⟨Real.toNNReal ((K : ℝ) * a), ?_⟩, by simp, by simp, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun s r => ?_
    calc dist (σ (a * s + b)) (σ (a * r + b))
        ≤ (K : ℝ) * dist (a * s + b) (a * r + b) := hlip.dist_le_mul _ _
      _ = (K : ℝ) * (a * dist s r) := by
          congr 1
          rw [Real.dist_eq, Real.dist_eq]
          have hsub : (a * s + b) - (a * r + b) = a * (s - r) := by ring
          rw [hsub, abs_mul, abs_of_pos ha]
      _ = (Real.toNNReal ((K : ℝ) * a) : ℝ) * dist s r := by
          rw [Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg K) ha.le), mul_assoc]
  · intro s hs
    have h0 : 0 ≤ a * s + b := add_nonneg (mul_nonneg ha.le hs.1) hb0
    have h1 : a * s + b ≤ 1 := by
      have has_le : a * s ≤ a := mul_le_of_le_one_right ha.le hs.2
      linarith
    exact hmem (a * s + b) ⟨h0, h1⟩

private lemma gaugeLength_comp_affine {n : ℕ} {Ω : Set (Cn n)} {x y : Cn n}
    {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ Ω, ∀ (c : ℝ) (v : Cn n), F z (c • v) = |c| * F z v)
    {σ : ℝ → Cn n} (hσ : IsAdmissibleCurve Ω x y σ)
    {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hab : a + b ≤ 1) :
    gaugeLength F (fun s : ℝ => σ (a * s + b)) =
      ∫⁻ t in Ioo b (a + b), ENNReal.ofReal (F (σ t) (deriv σ t)) := by
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (F (σ t) (deriv σ t))
  let στ : ℝ → Cn n := fun s => σ (a * s + b)
  have hlen_eq : gaugeLength F στ = ENNReal.ofReal a * ∫⁻ s in Ioo (0 : ℝ) 1, g (a * s + b) := by
    unfold gaugeLength
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
        ENNReal.ofReal (F (στ s) (deriv στ s)) = ENNReal.ofReal a * g (a * s + b) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun s hs => ?_
      have has_pos : 0 < a * s := mul_pos ha hs.1
      have has_lt : a * s < a := (mul_lt_iff_lt_one_right ha).mpr hs.2
      have hmem_t : σ (a * s + b) ∈ Ω :=
        hσ.2.2.2 (a * s + b) ⟨by linarith, by linarith⟩
      dsimp [στ, g]
      rw [deriv_comp_affine σ ha.ne' b s, hF_hom _ hmem_t a _, abs_of_pos ha,
        ENNReal.ofReal_mul ha.le]
    rw [lintegral_congr_ae hae, lintegral_const_mul' (ENNReal.ofReal a) _ ENNReal.ofReal_ne_top]
  let f : ℝ → ℝ≥0∞ := (Ioo b (a + b)).indicator g
  have hind : ((Ioo (0 : ℝ) 1).indicator fun s => g (a * s + b)) = fun s => f (a * s + b) := by
    ext s
    have hiff : s ∈ Ioo (0 : ℝ) 1 ↔ a * s + b ∈ Ioo b (a + b) := by
      simp only [mem_Ioo]
      constructor
      · rintro ⟨hs0, hs1⟩
        have h1 : 0 < a * s := mul_pos ha hs0
        have h2 : a * s < a := (mul_lt_iff_lt_one_right ha).mpr hs1
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hbs, hsab⟩
        have h1 : 0 < a * s := by linarith
        have h2 : a * s < a := by linarith
        exact ⟨(mul_pos_iff_of_pos_left ha).mp h1, (mul_lt_iff_lt_one_right ha).mp h2⟩
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hs]
      dsimp only [f]
      rw [indicator_of_mem (hiff.mp hs)]
    · rw [indicator_of_notMem hs]
      dsimp only [f]
      rw [indicator_of_notMem (mt hiff.mpr hs)]
  have hmap_mul : ENNReal.ofReal a • Measure.map (a * ·) volume = volume := by
    have := Real.smul_map_volume_mul_left (a := a) ha.ne'
    simpa [abs_of_pos ha] using this
  have hemb_mul : MeasurableEmbedding (fun s : ℝ => a * s) :=
    (Homeomorph.mulLeft₀ a ha.ne').measurableEmbedding
  have hemb_add : MeasurableEmbedding (fun u : ℝ => u + b) :=
    (Homeomorph.addRight b).measurableEmbedding
  rw [hlen_eq]
  symm
  calc ∫⁻ t in Ioo b (a + b), g t
      = ∫⁻ t, f t ∂volume := (lintegral_indicator measurableSet_Ioo g).symm
    _ = ∫⁻ t, f t ∂(Measure.map (fun u : ℝ => u + b) volume) := by
        rw [map_add_right_eq_self volume b]
    _ = ∫⁻ u, f (u + b) ∂volume := hemb_add.lintegral_map f
    _ = ∫⁻ u, f (u + b) ∂(ENNReal.ofReal a • Measure.map (a * ·) volume) := by
        rw [hmap_mul]
    _ = ENNReal.ofReal a * ∫⁻ s, f (a * s + b) ∂volume := by
        rw [lintegral_smul_measure, smul_eq_mul,
          hemb_mul.lintegral_map (fun u : ℝ => f (u + b))]
    _ = ENNReal.ofReal a * ∫⁻ s, (Ioo (0 : ℝ) 1).indicator (fun s => g (a * s + b)) s ∂volume := by
        rw [← hind]
    _ = ENNReal.ofReal a * ∫⁻ s in Ioo (0 : ℝ) 1, g (a * s + b) := by
        rw [lintegral_indicator measurableSet_Ioo]

private lemma hasApproxMidpoints_integratedDist {n : ℕ} {Ω : Set (Cn n)}
    (hn : 1 ≤ n) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ Ω, ∀ (c : ℝ) (v : Cn n), F z (c • v) = |c| * F z v)
    (hF_bd : ∀ z ∈ Ω, ∀ v : Cn n, F z v ≤ ‖v‖ / bdist Ω z) :
    HasApproxMidpoints (integratedDist Ω F) Ω := by
  have hF0 : ∀ z ∈ Ω, F z 0 ≤ 0 := fun z hz => by
    have := hF_hom z hz 0 0
    simp at this
    exact this.le
  intro x hx y hy ε hε
  set d := integratedDist Ω F
  obtain ⟨σ₀, hσ₀⟩ := exists_isAdmissibleCurve_of_isDomain hD hx hy
  have hfin₀ : gaugeLength F σ₀ ≠ ⊤ := gaugeLength_ne_top_of_le_div_bdist hn hb hD hF_bd hσ₀
  have hed_ne_top : integratedEdist Ω F x y ≠ ⊤ :=
    ne_top_of_le_ne_top hfin₀ (integratedEdist_le_gaugeLength hσ₀)
  have hd_nn : 0 ≤ d x y := integratedDist_nonneg Ω F x y
  have hed_eq : integratedEdist Ω F x y = ENNReal.ofReal (d x y) :=
    (ENNReal.ofReal_toReal hed_ne_top).symm
  have hed_lt : integratedEdist Ω F x y < ENNReal.ofReal (d x y + ε) := by
    rw [hed_eq]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
  unfold integratedEdist at hed_lt
  obtain ⟨σ, hlt_σ⟩ := iInf_lt_iff.mp hed_lt
  obtain ⟨hσ, hlen_lt⟩ := iInf_lt_iff.mp hlt_σ
  have hlen_ne_top : gaugeLength F σ ≠ ⊤ := ne_top_of_lt hlen_lt
  -- Uniform pointwise bound on `F (σ t) (deriv σ t)` over `t ∈ [0, 1]`.
  obtain ⟨⟨K, hσ_lip⟩, hσ0, hσ1, hσ_mem⟩ := hσ
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (((continuous_bdist Ω).comp hσ_lip.continuous).continuousOn)
  set δ := bdist Ω (σ t₀)
  have hδ_pos : 0 < δ := bdist_pos_of_isBounded hn hD.isOpen hb (hσ_mem t₀ ht₀)
  set M : ℝ := (K : ℝ) / δ
  have hM_nn : 0 ≤ M := div_nonneg (NNReal.coe_nonneg K) hδ_pos.le
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (F (σ t) (deriv σ t))
  have hg_le : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ ENNReal.ofReal M := by
    intro t ht
    refine ENNReal.ofReal_le_ofReal ?_
    have hbd_ge : δ ≤ bdist Ω (σ t) := hmin ht
    calc F (σ t) (deriv σ t)
        ≤ ‖deriv σ t‖ / bdist Ω (σ t) := hF_bd (σ t) (hσ_mem t ht) (deriv σ t)
      _ ≤ ‖deriv σ t‖ / δ := div_le_div_of_nonneg_left (norm_nonneg _) hδ_pos hbd_ge
      _ ≤ M := div_le_div_of_nonneg_right (norm_deriv_le_of_lipschitzWith hσ_lip t) hδ_pos.le
  let E_seg : ℝ → ℝ≥0∞ := fun u => ∫⁻ t in Icc (0 : ℝ) u, g t
  have hE_split : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      E_seg v = E_seg u + ∫⁻ t in Ioc u v, g t := by
    intro u v hu huv
    have hset : Icc (0 : ℝ) v = Icc 0 u ∪ Ioc u v := by
      ext t
      simp only [mem_Icc, mem_union, mem_Ioc]
      constructor
      · intro ⟨ht0, htv⟩
        rcases le_or_gt t u with htu | htu
        · exact Or.inl ⟨ht0, htu⟩
        · exact Or.inr ⟨htu, htv⟩
      · rintro (⟨ht0, htu⟩ | ⟨htu, htv⟩)
        · exact ⟨ht0, htu.trans huv⟩
        · exact ⟨hu.trans htu.le, htv⟩
    have hdisj : Disjoint (Icc (0 : ℝ) u) (Ioc u v) :=
      disjoint_left.mpr fun _ h1 h2 => h1.2.not_gt h2.1
    dsimp [E_seg]
    rw [hset, Measure.restrict_union hdisj measurableSet_Ioc, lintegral_add_measure]
  have hIoc_le : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      (∫⁻ t in Ioc u v, g t) ≤ ENNReal.ofReal (M * (v - u)) := by
    intro u v hu hv huv
    calc ∫⁻ t in Ioc u v, g t
        ≤ ∫⁻ _ in Ioc u v, ENNReal.ofReal M := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
          exact Eventually.of_forall fun t ht => hg_le t ⟨hu.1.trans ht.1.le, ht.2.trans hv.2⟩
      _ = ENNReal.ofReal M * ENNReal.ofReal (v - u) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      _ = ENNReal.ofReal (M * (v - u)) := (ENNReal.ofReal_mul hM_nn).symm
  have hE0 : E_seg 0 = 0 := by
    dsimp [E_seg]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, Ioo_self]
    simp
  have hE1 : E_seg 1 = gaugeLength F σ := rfl
  have hE_ne_top : ∀ u ∈ Icc (0 : ℝ) 1, E_seg u ≠ ⊤ := by
    intro u hu
    have hle : E_seg u ≤ E_seg 1 := by
      rw [hE_split hu.1 hu.2]
      exact le_self_add
    exact ne_top_of_le_ne_top (hE1 ▸ hlen_ne_top) hle
  let L : ℝ → ℝ := fun u => (E_seg u).toReal
  have hL0 : L 0 = 0 := by simp [L, hE0]
  have hL1_lt : L 1 < d x y + ε := by
    dsimp [L]
    rw [hE1]
    have h1 := (ENNReal.toReal_lt_toReal hlen_ne_top ENNReal.ofReal_ne_top).mpr hlen_lt
    rwa [ENNReal.toReal_ofReal (by linarith)] at h1
  have hL_sub : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      0 ≤ L v - L u ∧ L v - L u ≤ M * (v - u) := by
    intro u v hu hv huv
    have hrem_le := hIoc_le hu hv huv
    have hrem_ne_top : (∫⁻ t in Ioc u v, g t) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrem_le
    have hadd : L v = L u + (∫⁻ t in Ioc u v, g t).toReal := by
      dsimp [L]
      rw [hE_split hu.1 huv, ENNReal.toReal_add (hE_ne_top u hu) hrem_ne_top]
    have hdiff : L v - L u = (∫⁻ t in Ioc u v, g t).toReal := by linarith
    rw [hdiff]
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrem_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg hM_nn (sub_nonneg.mpr huv))] at hmono
  have hL_cont : ContinuousOn L (Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro u hu η hη
    refine ⟨η / (M + 1), div_pos hη (by positivity), fun v hv huv_lt => ?_⟩
    rw [Real.dist_eq] at huv_lt ⊢
    have habs : |L v - L u| ≤ M * |v - u| := by
      rcases le_total u v with hle | hge
      · rw [abs_of_nonneg (hL_sub hu hv hle).1, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (hL_sub hu hv hle).2
      · rw [abs_sub_comm, abs_of_nonneg (hL_sub hv hu hge).1,
          abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hge)]
        exact (hL_sub hv hu hge).2
    calc |L v - L u|
        ≤ M * |v - u| := habs
      _ ≤ (M + 1) * |v - u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (η / (M + 1)) := mul_lt_mul_of_pos_left huv_lt (by positivity)
      _ = η := mul_div_cancel₀ η (by positivity)
  have hL1_nn : 0 ≤ L 1 := ENNReal.toReal_nonneg
  have hhalf_mem : L 1 / 2 ∈ Icc (L 0) (L 1) := by
    rw [hL0]
    exact ⟨div_nonneg hL1_nn zero_le_two, half_le_self hL1_nn⟩
  obtain ⟨u₀, hu₀, hLu₀⟩ := intermediate_value_Icc zero_le_one hL_cont hhalf_mem
  have hhalf_le_target : L 1 / 2 ≤ d x y / 2 + ε := by linarith
  refine ⟨σ u₀, hσ_mem u₀ hu₀, ?_, ?_⟩
  · -- First half `[0, u₀]`.
    have hσ_full : IsAdmissibleCurve Ω x y σ := ⟨⟨K, hσ_lip⟩, hσ0, hσ1, hσ_mem⟩
    rcases eq_or_lt_of_le hu₀.1 with hu₀_zero | hu₀_pos
    · rw [← hu₀_zero, hσ0]
      have h0 : d x x = 0 := integratedDist_self hx (hF0 x hx)
      rw [h0]
      linarith
    · have hadm₁ := isAdmissibleCurve_comp_affine hσ_full hu₀_pos le_rfl (by linarith [hu₀.2])
      rw [hσ0, add_zero] at hadm₁
      have hlen₁ := gaugeLength_comp_affine hF_hom hσ_full hu₀_pos le_rfl (by linarith [hu₀.2])
      rw [add_zero, Measure.restrict_congr_set Ioo_ae_eq_Icc] at hlen₁
      have hlen₁_le : gaugeLength F (fun s : ℝ => σ (u₀ * s + 0)) ≤ ENNReal.ofReal (L u₀) := by
        rw [hlen₁]
        exact (ENNReal.ofReal_toReal (hE_ne_top u₀ hu₀)).symm.le
      have hd₁ : d x (σ u₀) ≤ L u₀ :=
        integratedDist_le_of_isAdmissibleCurve hadm₁ ENNReal.toReal_nonneg hlen₁_le
      linarith
  · -- Second half `[u₀, 1]`.
    have hσ_full : IsAdmissibleCurve Ω x y σ := ⟨⟨K, hσ_lip⟩, hσ0, hσ1, hσ_mem⟩
    rcases eq_or_lt_of_le hu₀.2 with hu₀_one | hu₀_lt
    · rw [hu₀_one, hσ1]
      have h0 : d y y = 0 := integratedDist_self hy (hF0 y hy)
      rw [h0]
      linarith
    · have ha_pos : 0 < 1 - u₀ := sub_pos.mpr hu₀_lt
      have hab_eq : (1 - u₀) + u₀ = 1 := sub_add_cancel 1 u₀
      have hadm₂ := isAdmissibleCurve_comp_affine hσ_full ha_pos hu₀.1 hab_eq.le
      rw [hab_eq, hσ1] at hadm₂
      have hlen₂ := gaugeLength_comp_affine hF_hom hσ_full ha_pos hu₀.1 hab_eq.le
      rw [hab_eq, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hlen₂
      have hrem_ne_top : (∫⁻ t in Ioc u₀ 1, g t) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (hIoc_le hu₀ (right_mem_Icc.mpr zero_le_one) hu₀.2)
      have hsplit1 : L 1 = L u₀ + (∫⁻ t in Ioc u₀ 1, g t).toReal := by
        dsimp [L]
        rw [hE_split hu₀.1 hu₀.2, ENNReal.toReal_add (hE_ne_top u₀ hu₀) hrem_ne_top]
      have hrem_toReal : (∫⁻ t in Ioc u₀ 1, g t).toReal = L 1 / 2 := by linarith
      have hlen₂_le :
          gaugeLength F (fun s : ℝ => σ ((1 - u₀) * s + u₀)) ≤ ENNReal.ofReal (L 1 / 2) := by
        rw [hlen₂, ← hrem_toReal, ENNReal.ofReal_toReal hrem_ne_top]
      have hd₂ : d (σ u₀) y ≤ L 1 / 2 :=
        integratedDist_le_of_isAdmissibleCurve hadm₂ (div_nonneg hL1_nn zero_le_two) hlen₂_le
      linarith

private lemma lem_2_4_1_aux {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasComplexSupports Ω) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IsProperFor (truncDirGaugeDist Ω k) Ω ∧ IsGeodesicFor (truncDirGaugeDist Ω k) Ω := by
  have hn : 1 ≤ n := hk1.trans hkn
  set d := truncDirGaugeDist Ω k
  set F := truncDirGauge Ω k
  have hD_pos : 0 < Metric.diam Ω := diam_pos_of_isDomain hn hb hD
  have hF_bd : ∀ z ∈ Ω, ∀ v : Cn n, F z v ≤ ‖v‖ / bdist Ω z :=
    fun z hz v => truncDirGauge_le_div_bdist hD.isOpen hb hk1 hkn hz v
  -- 1. Metric space axioms (`IsMetricOn d Ω`).
  have hm : IsMetricOn d Ω := by
    refine isMetricOn_integratedDist
      (fun z _ => (truncDirGauge_zero Ω k z).le)
      (fun z _ v => truncDirGauge_neg Ω k z v)
      (fun z _ v => by rw [truncDirGauge_real_smul Ω k z 2 v]; norm_num)
      (fun x hx y hy => ?_)
      (fun x hx y hy hd0 => ?_)
    · obtain ⟨σ, hσ⟩ := exists_isAdmissibleCurve_of_isDomain hD hx hy
      exact ⟨σ, hσ, gaugeLength_ne_top_of_le_div_bdist hn hb hD hF_bd hσ⟩
    · have hlo := inv_four_diam_mul_dist_le_truncDirGaugeDist hb hD hs hk1 hkn hx hy
      change (4 * Metric.diam Ω)⁻¹ * dist x y ≤ d x y at hlo
      change d x y = 0 at hd0
      rw [hd0] at hlo
      have hc_pos : 0 < (4 * Metric.diam Ω)⁻¹ := inv_pos.mpr (by positivity)
      have hdist_le : dist x y ≤ 0 := nonpos_of_mul_nonpos_right hlo hc_pos
      exact dist_eq_zero.mp (le_antisymm hdist_le dist_nonneg)
  -- 2. Euclidean topology (`InducesTopologyOn d Ω`).
  have htop : InducesTopologyOn d Ω := by
    refine inducesTopologyOn_of_locallyBiLipschitz (fun x hx => ?_) (fun x hx => ?_)
    · set rx := bdist Ω x
      have hrx_pos : 0 < rx := bdist_pos_of_isBounded hn hD.isOpen hb hx
      refine ⟨rx / 2, half_pos hrx_pos, 2 / rx, div_pos two_pos hrx_pos, fun y _ hxy => ?_⟩
      have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := by
        intro t ht
        apply ball_bdist_subset_of_isOpen hD.isOpen hx
        rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.1,
          ← dist_eq_norm, dist_comm]
        calc t * dist x y ≤ 1 * dist x y := mul_le_mul_of_nonneg_right ht.2 dist_nonneg
          _ = dist x y := one_mul _
          _ < rx / 2 := hxy
          _ < rx := half_lt_self hrx_pos
      refine integratedDist_le_of_segment hseg (mul_nonneg (div_nonneg zero_le_two hrx_pos.le)
        dist_nonneg) fun t ht => ?_
      set z := x + t • (y - x)
      have hzΩ : z ∈ Ω := hseg t ⟨ht.1.le, ht.2.le⟩
      have hzx : dist z x < rx / 2 := by
        rw [dist_self_add_left, norm_smul, Real.norm_of_nonneg ht.1.le, ← dist_eq_norm, dist_comm]
        calc t * dist x y ≤ 1 * dist x y := mul_le_mul_of_nonneg_right ht.2.le dist_nonneg
          _ = dist x y := one_mul _
          _ < rx / 2 := hxy
      have hbd_z : rx / 2 ≤ bdist Ω z := by
        have hlip := abs_bdist_sub_bdist_le Ω z x
        linarith [(abs_le.mp hlip).1]
      calc F z (y - x)
          ≤ ‖y - x‖ / bdist Ω z := hF_bd z hzΩ (y - x)
        _ ≤ ‖y - x‖ / (rx / 2) :=
            div_le_div_of_nonneg_left (norm_nonneg _) (half_pos hrx_pos) hbd_z
        _ = (2 / rx) * dist x y := by
            rw [← dist_eq_norm, dist_comm]
            field_simp [hrx_pos.ne']
    · refine ⟨1, zero_lt_one, (4 * Metric.diam Ω)⁻¹, inv_pos.mpr (by positivity), fun y hy => ?_⟩
      calc (4 * Metric.diam Ω)⁻¹ * min (dist x y) 1
          ≤ (4 * Metric.diam Ω)⁻¹ * dist x y :=
            mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
        _ ≤ d x y := inv_four_diam_mul_dist_le_truncDirGaugeDist hb hD hs hk1 hkn hx hy
  -- 3. Compact closed balls (`IsProperFor d Ω`).
  have hprop : IsProperFor d Ω := by
    refine ⟨htop, fun x₀ hx₀ r => ?_⟩
    set B := {y : Cn n | y ∈ Ω ∧ d x₀ y ≤ r}
    have hB_closed : IsClosed B := by
      rw [← closure_subset_iff_isClosed]
      intro p hp_cl
      have hpΩ : p ∈ Ω := by
        by_contra hp_not
        have hp_clΩ : p ∈ closure Ω := closure_mono (fun _ hy => hy.1) hp_cl
        have hp_fr : p ∈ frontier Ω := by
          rw [frontier, hD.isOpen.interior_eq]
          exact ⟨hp_clΩ, hp_not⟩
        obtain ⟨ℓ, hsupp⟩ := hs.exists_at hp_fr
        have ha_pos : 0 < ‖ℓ x₀ - ℓ p‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hsupp.apply_ne_of_mem hx₀))
        set R := max r 0 + 1
        set η := ‖ℓ x₀ - ℓ p‖ * Real.exp (-R)
        have hη_pos : 0 < η := mul_pos ha_pos (Real.exp_pos _)
        have hU_open : IsOpen {y : Cn n | ‖ℓ y - ℓ p‖ < η} :=
          isOpen_lt (continuous_norm.comp (ℓ.continuous.sub continuous_const)) continuous_const
        have hpU : p ∈ {y : Cn n | ‖ℓ y - ℓ p‖ < η} := by
          show ‖ℓ p - ℓ p‖ < η
          simpa using hη_pos
        obtain ⟨y, hyU, hyB⟩ := mem_closure_iff.mp hp_cl _ hU_open hpU
        have hy_lt : ‖ℓ y - ℓ p‖ < η := hyU
        have hy_pos : 0 < ‖ℓ y - ℓ p‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (hsupp.apply_ne_of_mem hyB.1))
        have hexp_lt : Real.exp R < ‖ℓ x₀ - ℓ p‖ / ‖ℓ y - ℓ p‖ := by
          rw [lt_div_iff₀ hy_pos]
          have h1 : Real.exp R * ‖ℓ y - ℓ p‖ < Real.exp R * η :=
            mul_lt_mul_of_pos_left hy_lt (Real.exp_pos R)
          have h2 : Real.exp R * η = ‖ℓ x₀ - ℓ p‖ := by
            dsimp [η]
            rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
          linarith
        have hlog_gt : R < Real.log (‖ℓ x₀ - ℓ p‖ / ‖ℓ y - ℓ p‖) := by
          have := Real.log_lt_log (Real.exp_pos R) hexp_lt
          rwa [Real.log_exp] at this
        have hlem := lem_2_2_1 Ω hb hD hs ℓ (ℓ p) hsupp.ne_zero (fun _ hu => hsupp.apply_ne_of_mem hu)
          k hk1 hkn x₀ hx₀ y hyB.1
        have habs_le : |Real.log (‖ℓ x₀ - ℓ p‖ / ‖ℓ y - ℓ p‖)| ≤ r := hlem.trans hyB.2
        have hR_le : R ≤ r := hlog_gt.le.trans ((le_abs_self _).trans habs_le)
        have hr_max : r ≤ max r 0 := le_max_left r 0
        dsimp [R] at hR_le
        linarith
      refine ⟨hpΩ, ?_⟩
      by_contra hgt
      push Not at hgt
      have hε : 0 < d x₀ p - r := sub_pos.mpr hgt
      have hnhds : {y | y ∈ Ω ∧ d p y < d x₀ p - r} ∈ 𝓝[Ω] p :=
        Filter.inter_mem self_mem_nhdsWithin ((inducesTopologyOn_iff.mp htop p hpΩ).1 _ hε)
      obtain ⟨U, hU_open, hpU, hUΩ⟩ := mem_nhdsWithin.mp hnhds
      obtain ⟨y, hyU, hyB⟩ := mem_closure_iff.mp hp_cl U hU_open hpU
      have hd_py : d p y < d x₀ p - r := (hUΩ ⟨hyU, hyB.1⟩).2
      have htri : d x₀ p ≤ d x₀ y + d p y := by
        rw [hm.symm hpΩ hyB.1]
        exact hm.triangle hx₀ hyB.1 hpΩ
      linarith [hyB.2]
    exact hb.isCompact_closure.of_isClosed_subset hB_closed fun y hy => subset_closure hy.1
  -- 4. Approximate midpoints and Hopf–Rinow–Cohn-Vossen.
  have hmid : HasApproxMidpoints d Ω :=
    hasApproxMidpoints_integratedDist hn hb hD
      (fun z _ a v => truncDirGauge_real_smul Ω k z a v) hF_bd
  exact ⟨hprop, Cited.hopfRinow Ω d hm hmid hprop⟩

private lemma lem_2_4_2_aux {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) :
    IsProperFor (kobayashiDist Ω) Ω ∧ IsGeodesicFor (kobayashiDist Ω) Ω := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · -- Degenerate dimension `n = 0`: `Cn 0` is a subsingleton.
    have hm : IsMetricOn (kobayashiDist Ω) Ω :=
      ⟨fun x hx => kobayashiDist_self hx,
       fun x _ y _ => by rw [Subsingleton.elim x y],
       fun x _ y _ _ => Subsingleton.elim x y,
       fun x hx y _ z _ => by
         rw [Subsingleton.elim y x, Subsingleton.elim z x, kobayashiDist_self hx]
         simp⟩
    have htop : InducesTopologyOn (kobayashiDist Ω) Ω := by
      refine inducesTopologyOn_of_locallyBiLipschitz (fun x hx => ?_) (fun x _ => ?_)
      · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun y _ _ => ?_⟩
        rw [Subsingleton.elim y x, kobayashiDist_self hx]
        positivity
      · refine ⟨1, zero_lt_one, 1, zero_lt_one, fun y _ => ?_⟩
        rw [Subsingleton.elim y x, dist_self, min_eq_left zero_le_one, mul_zero]
        exact kobayashiDist_nonneg Ω x x
    have hprop : IsProperFor (kobayashiDist Ω) Ω :=
      ⟨htop, fun x _ r =>
        (show ({y : Cn 0 | y ∈ Ω ∧ kobayashiDist Ω x y ≤ r}).Subsingleton from
          fun a _ b _ => Subsingleton.elim a b).isCompact⟩
    have hgeo : IsGeodesicFor (kobayashiDist Ω) Ω := by
      refine ⟨hm, fun x hx y _ => ⟨fun _ => x, rfl, Subsingleton.elim x y, fun _ _ => hx, ?_⟩⟩
      have hd0 : kobayashiDist Ω x y = 0 := by rw [Subsingleton.elim y x, kobayashiDist_self hx]
      intro s hs t ht
      rw [hd0] at hs ht
      have hs0 : s = 0 := le_antisymm hs.2 hs.1
      have ht0 : t = 0 := le_antisymm ht.2 ht.1
      simp [hs0, ht0, kobayashiDist_self hx]
    exact ⟨hprop, hgeo⟩
  · -- Positive dimension `1 ≤ n`.
    have hD : IsDomain Ω := hc.isDomain
    have hs : HasComplexSupports Ω := Cited.cconvex_hasComplexSupports Ω hb hc
    have h241 := lem_2_4_1_aux Ω hb hD hs 1 le_rfl hn
    have hdist_eq : truncDirGaugeDist Ω 1 = dirGaugeDist Ω := by
      funext z w
      exact truncDirGaugeDist_one_eq_dirGaugeDist Ω z w
    have hprop_dir : IsProperFor (dirGaugeDist Ω) Ω := hdist_eq ▸ h241.1
    have hm_dir : IsMetricOn (dirGaugeDist Ω) Ω := hdist_eq ▸ h241.2.1
    have hbi : BiLipschitzEquivOn (dirGaugeDist Ω) (kobayashiDist Ω) Ω := by
      refine biLipschitzEquivOn_integratedDist (L := 4) (by norm_num) fun z hz v => ?_
      obtain ⟨hlo, hmid_c, hhi⟩ := lem_2_2_2 Ω hb hc z hz v
      have hnn : 0 ≤ dirSupportGauge Ω z v := div_nonneg (norm_nonneg v) (dirRadius_nonneg Ω z v)
      exact ⟨by linarith, by linarith⟩
    have hkr_bd : ∀ z ∈ Ω, ∀ v : Cn n, kobayashiRoyden Ω z v ≤ ‖v‖ / bdist Ω z :=
      fun z hz v => kobayashiRoyden_le_div_of_ball_subset
        (bdist_pos_of_isBounded hn hD.isOpen hb hz)
        (ball_bdist_subset_of_isOpen hD.isOpen hz) v
    have hm_kob : IsMetricOn (kobayashiDist Ω) Ω := by
      refine isMetricOn_integratedDist
        (fun z hz => (kobayashiRoyden_zero hz).le)
        (fun z hz v => kobayashiRoyden_neg hD.isOpen hz v)
        (fun z hz v => by rw [kobayashiRoyden_real_smul hD.isOpen hz 2 v]; norm_num)
        (fun x hx y hy => ?_)
        (fun x hx y hy hk0 => ?_)
      · obtain ⟨σ, hσ⟩ := exists_isAdmissibleCurve_of_isDomain hD hx hy
        exact ⟨σ, hσ, gaugeLength_ne_top_of_le_div_bdist hn hb hD hkr_bd hσ⟩
      · obtain ⟨L, _, hbd⟩ := hbi
        have hle : dirGaugeDist Ω x y ≤ 0 := by
          have := (hbd x hx y hy).2
          change kobayashiDist Ω x y = 0 at hk0
          rw [hk0, mul_zero] at this
          exact this
        exact hm_dir.eq_of_dist_eq_zero hx hy
          (le_antisymm hle (integratedDist_nonneg Ω (dirSupportGauge Ω) x y))
    have hprop_kob : IsProperFor (kobayashiDist Ω) Ω :=
      IsProperFor.of_biLipschitzEquivOn hbi hm_kob hprop_dir
    have hmid_kob : HasApproxMidpoints (kobayashiDist Ω) Ω :=
      hasApproxMidpoints_integratedDist hn hb hD
        (fun z hz c v => kobayashiRoyden_real_smul hD.isOpen hz c v) hkr_bd
    exact ⟨hprop_kob, Cited.hopfRinow Ω (kobayashiDist Ω) hm_kob hmid_kob hprop_kob⟩

end Aux

/-- Part 1 of Lemma 2.4: if `Ω ⊂ ℂⁿ` is a bounded domain and every boundary point admits a complex
support, then for each `1 ≤ k ≤ n`, `(Ω, d^{(k)}_Ω)` is a proper geodesic metric space. -/
theorem lem_2_4_1 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasComplexSupports Ω) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    IsProperFor (truncDirGaugeDist Ω k) Ω ∧ IsGeodesicFor (truncDirGaugeDist Ω k) Ω :=
  lem_2_4_1_aux Ω hb hD hs k hk1 hkn

/-- Part 2 of Lemma 2.4: if `Ω ⊂ ℂⁿ` is a bounded `ℂ`-convex domain, then `(Ω, k_Ω)` is a proper
geodesic metric space. -/
theorem lem_2_4_2 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) :
    IsProperFor (kobayashiDist Ω) Ω ∧ IsGeodesicFor (kobayashiDist Ω) Ω :=
  lem_2_4_2_aux Ω hb hc

/-- [lem:proper] **Lemma 2.4.** Let `Ω ⊂ ℂⁿ` be bounded (`hb : Bornology.IsBounded Ω`).
1. If `Ω` is a domain (`IsDomain Ω`, per §2 standing convention) and every boundary point admits a
 complex support (`HasComplexSupports Ω`), then for every `1 ≤ k ≤ n`, `(Ω, d^{(k)}_Ω)` is a
 proper geodesic metric space (`IsProperFor (truncDirGaugeDist Ω k) Ω` and
 `IsGeodesicFor (truncDirGaugeDist Ω k) Ω`, which bundle `InducesTopologyOn` and `IsMetricOn`).
2. If `Ω` is `ℂ`-convex (`IsCConvex Ω`), then `(Ω, k_Ω)` is a proper geodesic metric space
 (`IsProperFor (kobayashiDist Ω) Ω` and `IsGeodesicFor (kobayashiDist Ω) Ω`). -/
theorem lem_2_4 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) :
    (IsDomain Ω → HasComplexSupports Ω → ∀ k : ℕ, 1 ≤ k → k ≤ n →
      IsProperFor (truncDirGaugeDist Ω k) Ω ∧ IsGeodesicFor (truncDirGaugeDist Ω k) Ω) ∧
    (IsCConvex Ω →
      IsProperFor (kobayashiDist Ω) Ω ∧ IsGeodesicFor (kobayashiDist Ω) Ω) :=
  ⟨fun hD hs k hk1 hkn => lem_2_4_1 Ω hb hD hs k hk1 hkn, fun hc => lem_2_4_2 Ω hb hc⟩

end CConvexGromov.Paper
