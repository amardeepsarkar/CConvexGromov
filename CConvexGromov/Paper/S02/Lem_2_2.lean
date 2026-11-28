import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.NpzCaratheodory
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Paper.S02.Lem_2_1
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 2.2: Global support estimates (`[lem:global-support]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal Topology

/-! ### Auxiliary subspace, directional-gauge, curve, and FTC lemmas -/

private lemma one_le_of_clm_ne_zero {n : ℕ} {ℓ : Cn n →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) : 1 ≤ n := by
  by_contra hn
  have h0 : n = 0 := by omega
  subst h0
  apply hℓ
  ext x
  simp [Subsingleton.elim x 0]

/-- Every nonzero vector `v ∈ ℂⁿ` lies in a `k`-dimensional complex subspace for `1 ≤ k ≤ n`. -/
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

/-- For any subspace `V` containing `v ≠ 0` at `u ∈ Ω` (`Ω` bounded and open), the slice inradius
`planeRadius Ω u V` lies between `bdist Ω u` and `dirRadius Ω u v`. -/
private lemma bdist_le_planeRadius_and_le_dirRadius {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {u : Cn n} (hu : u ∈ Ω)
    {v : Cn n} (hv : v ≠ 0) {V : Submodule ℂ (Cn n)} (hvV : v ∈ V) :
    bdist Ω u ≤ planeRadius Ω u V ∧ planeRadius Ω u V ≤ dirRadius Ω u v := by
  have hn : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    exact hv (Subsingleton.elim v 0)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hbd_pos : 0 < bdist Ω u := bdist_pos_of_isBounded hn hΩ hb hu
  let SV : Set ℝ := {r : ℝ | 0 < r ∧ ∀ y ∈ V, ‖y‖ < r → u + y ∈ Ω}
  let Sv : Set ℝ := {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → u + (ζ / (‖v‖ : ℂ)) • v ∈ Ω}
  have hsub : SV ⊆ Sv := by
    rintro r ⟨hr, hmem⟩
    refine ⟨hr, fun ζ hζ => hmem ((ζ / (‖v‖ : ℂ)) • v) (V.smul_mem _ hvV) ?_⟩
    rwa [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      div_mul_cancel₀ _ hv_pos.ne']
  have hbdd_v : BddAbove Sv := bddAbove_dirRadius_set_of_isBounded hb hv
  have hbdd_V : BddAbove SV := hbdd_v.mono hsub
  have hbd_mem : bdist Ω u ∈ SV := by
    refine ⟨hbd_pos, fun y _ hy => ball_bdist_subset_of_isOpen hΩ hu ?_⟩
    rwa [mem_ball, dist_self_add_left]
  exact ⟨le_csSup hbdd_V hbd_mem, csSup_le_csSup hbdd_v ⟨bdist Ω u, hbd_mem⟩ hsub⟩

/-- Two-sided comparison `bdist Ω u ≤ kDirRadius Ω k u v ≤ dirRadius Ω u v` for `1 ≤ k ≤ n`,
`u ∈ Ω`, and `v ≠ 0`. -/
private lemma bdist_le_kDirRadius_and_le_dirRadius {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {u : Cn n} (hu : u ∈ Ω) {v : Cn n} (hv : v ≠ 0) :
    bdist Ω u ≤ kDirRadius Ω k u v ∧ kDirRadius Ω k u v ≤ dirRadius Ω u v := by
  let T : Set ℝ := {r : ℝ | ∃ V : Submodule ℂ (Cn n),
    Module.finrank ℂ V = k ∧ v ∈ V ∧ r = planeRadius Ω u V}
  obtain ⟨V₀, hfin₀, hvV₀⟩ := exists_submodule_finrank_eq_of_ne_zero hv k hk1 hkn
  have hV₀_mem : planeRadius Ω u V₀ ∈ T := ⟨V₀, hfin₀, hvV₀, rfl⟩
  have hup : ∀ r ∈ T, r ≤ dirRadius Ω u v := by
    rintro r ⟨V, _, hvV, rfl⟩
    exact (bdist_le_planeRadius_and_le_dirRadius hΩ hb hu hv hvV).2
  have hbdd : BddAbove T := ⟨dirRadius Ω u v, hup⟩
  refine ⟨?_, csSup_le ⟨_, hV₀_mem⟩ hup⟩
  exact (bdist_le_planeRadius_and_le_dirRadius hΩ hb hu hv hvV₀).1.trans (le_csSup hbdd hV₀_mem)

/-- Monotonicity `q^{(1)}_Ω(u; v) ≤ q^{(k)}_Ω(u; v)` and ball bound `q^{(k)}_Ω(u; v) ≤ ‖v‖ / δ_Ω(u)`
for `1 ≤ k ≤ n` and `u ∈ Ω`. -/
private lemma dirSupportGauge_le_truncDirGauge_and_le_div_bdist {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {u : Cn n} (hu : u ∈ Ω) (v : Cn n) :
    dirSupportGauge Ω u v ≤ truncDirGauge Ω k u v ∧
      truncDirGauge Ω k u v ≤ ‖v‖ / bdist Ω u := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [dirSupportGauge, truncDirGauge]
  · have hn : 1 ≤ n := hk1.trans hkn
    have hbd_pos : 0 < bdist Ω u := bdist_pos_of_isBounded hn hΩ hb hu
    obtain ⟨hlo, hhi⟩ := bdist_le_kDirRadius_and_le_dirRadius hΩ hb hk1 hkn hu hv
    have hk_pos : 0 < kDirRadius Ω k u v := hbd_pos.trans_le hlo
    exact ⟨div_le_div_of_nonneg_left (norm_nonneg v) hk_pos hhi,
      div_le_div_of_nonneg_left (norm_nonneg v) hbd_pos hlo⟩

/-- Any complex affine hyperplane `{x : ℓ x = c}` disjoint from a bounded open set `Ω` bounds
`dirSupportGauge Ω u v` from below at `u ∈ Ω`. -/
private lemma ratio_le_dirSupportGauge_of_disjoint {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {u : Cn n} (hu : u ∈ Ω)
    {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ} (hdisj : ∀ x ∈ Ω, ℓ x ≠ c) (v : Cn n) :
    ‖ℓ v‖ / ‖ℓ u - c‖ ≤ dirSupportGauge Ω u v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [dirSupportGauge]
  · rcases eq_or_ne (ℓ v) 0 with hℓv0 | hℓv
    · rw [hℓv0, norm_zero, zero_div]
      exact div_nonneg (norm_nonneg v) (dirRadius_nonneg Ω u v)
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      have hR_pos : 0 < dirRadius Ω u v := dirRadius_pos hΩ hb hu hv
      have huc_pos : 0 < ‖ℓ u - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj u hu))
      have hℓv_pos : 0 < ‖ℓ v‖ := norm_pos_iff.mpr hℓv
      let ζ : ℂ := -((ℓ u - c) / ℓ v) * (‖v‖ : ℂ)
      have hw_not_mem : u + (ζ / (‖v‖ : ℂ)) • v ∉ Ω := by
        intro hw
        apply hdisj _ hw
        have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
        have hζ_div : ζ / (‖v‖ : ℂ) = -((ℓ u - c) / ℓ v) := by
          dsimp [ζ]
          exact mul_div_cancel_right₀ _ hvn
        rw [hζ_div, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hℓv]
        ring
      have hR_le : dirRadius Ω u v ≤ ‖ζ‖ := by
        by_contra hlt
        push Not at hlt
        exact hw_not_mem (mem_of_lt_dirRadius hlt)
      have hζ_norm : ‖ζ‖ = ‖ℓ u - c‖ / ‖ℓ v‖ * ‖v‖ := by
        dsimp [ζ]
        rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      rw [hζ_norm, div_mul_eq_mul_div, le_div_iff₀ hℓv_pos] at hR_le
      rw [dirSupportGauge, div_le_div_iff₀ huc_pos hR_pos]
      linarith

/-- Any two points of a domain `Ω ⊆ ℂⁿ` can be joined by an admissible Lipschitz curve in `Ω`. -/
private lemma exists_isAdmissibleCurve_of_isDomain {n : ℕ} {Ω : Set (Cn n)} (hD : IsDomain Ω)
    {z w : Cn n} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω z w σ := by
  let U : Set (Cn n) := {x | x ∈ Ω ∧ ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω z x σ}
  have hseg_ball : ∀ {x y : Cn n} {ε : ℝ}, y ∈ ball x ε → ball x ε ⊆ Ω →
      IsAdmissibleCurve Ω x y (segmentCurve x y) := by
    intro x y ε hy hball
    refine isAdmissibleCurve_segmentCurve fun t ht => hball ?_
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    have hx_mem : x ∈ ball x ε := mem_ball_self ((dist_nonneg).trans_lt (mem_ball.mp hy))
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
    have hx_ball : x ∈ ball y ε := by rwa [mem_ball, dist_comm]
    have hseg_yx : IsAdmissibleCurve Ω y x (segmentCurve y x) := by
      refine isAdmissibleCurve_segmentCurve fun t ht => hball ?_
      have heq : y + t • (x - y) = (1 - t) • y + t • x := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq]
      exact convex_ball x ε hy (mem_ball_self hε) (sub_nonneg.mpr ht.2) ht.1 (by ring)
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

/-- Every admissible curve in a bounded domain `Ω ⊂ ℂⁿ` (`1 ≤ k ≤ n`) has finite
`truncDirGauge Ω k`-length. -/
private lemma gaugeLength_truncDirGauge_ne_top {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {z w : Cn n} {σ : ℝ → Cn n} (hσ : IsAdmissibleCurve Ω z w σ) :
    gaugeLength (truncDirGauge Ω k) σ ≠ ⊤ := by
  have hn : 1 ≤ n := hk1.trans hkn
  rcases hσ with ⟨⟨K, hσ_lip⟩, _, _, hσ_mem⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (((continuous_bdist Ω).comp hσ_lip.continuous).continuousOn)
  set δ := bdist Ω (σ t₀)
  have hδ_pos : 0 < δ := bdist_pos_of_isBounded hn hD.isOpen hb (hσ_mem t₀ ht₀)
  have hle : gaugeLength (truncDirGauge Ω k) σ ≤ ENNReal.ofReal ((K : ℝ) / δ) := by
    unfold gaugeLength
    have hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ENNReal.ofReal (truncDirGauge Ω k (σ t) (deriv σ t)) ≤ ENNReal.ofReal ((K : ℝ) / δ) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal ?_
      have hbd_ge : δ ≤ bdist Ω (σ t) := hmin ht
      have hbd_pos : 0 < bdist Ω (σ t) := hδ_pos.trans_le hbd_ge
      calc truncDirGauge Ω k (σ t) (deriv σ t)
          ≤ ‖deriv σ t‖ / bdist Ω (σ t) :=
            (dirSupportGauge_le_truncDirGauge_and_le_div_bdist hD.isOpen hb hk1 hkn
              (hσ_mem t ht) (deriv σ t)).2
        _ ≤ ‖deriv σ t‖ / δ := div_le_div_of_nonneg_left (norm_nonneg _) hδ_pos hbd_ge
        _ ≤ (K : ℝ) / δ := div_le_div_of_nonneg_right (norm_deriv_le_of_lipschitzWith hσ_lip t)
            hδ_pos.le
    calc ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (truncDirGauge Ω k (σ t) (deriv σ t))
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((K : ℝ) / δ) := lintegral_mono_ae hae
      _ = ENNReal.ofReal ((K : ℝ) / δ) := by simp [Real.volume_Icc]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

/-! ### 1D Rademacher and Fundamental Theorem of Calculus for Lipschitz functions -/

private lemma stieltjesId_measure_eq_volume :
    StieltjesFunction.id.measure = (volume : Measure ℝ) := by
  refine Measure.ext_of_Icc _ _ fun a b _ => ?_
  simp [StieltjesFunction.measure_Icc, StieltjesFunction.id_leftLim, Real.volume_Icc]

private lemma monotone_lipschitz_ae_hasDerivAt_and_lintegral {f : ℝ → ℝ} {C : ℝ≥0}
    (hf_mono : Monotone f) (hf_lip : LipschitzWith C f) :
    (∀ᵐ x : ℝ, HasDerivAt f (deriv f x) x) ∧
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (deriv f x) = ENNReal.ofReal (f 1 - f 0) := by
  have hf_cont : Continuous f := hf_lip.continuous
  have hf_leftLim : ∀ x : ℝ, Function.leftLim f x = f x :=
    fun x => hf_cont.continuousWithinAt.leftLim_eq
  let F₁ : StieltjesFunction ℝ :=
    { toFun := f
      mono' := hf_mono
      right_continuous' := fun x => hf_cont.continuousWithinAt }
  have hg_mono : Monotone (fun x : ℝ => (C : ℝ) * x - f x) := by
    intro x y hxy
    have hdist : dist (f y) (f x) ≤ (C : ℝ) * dist y x := hf_lip.dist_le_mul y x
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf_mono hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    dsimp only
    linarith
  have hg_cont : Continuous (fun x : ℝ => (C : ℝ) * x - f x) :=
    (continuous_const.mul continuous_id).sub hf_cont
  let F₂ : StieltjesFunction ℝ :=
    { toFun := fun x => (C : ℝ) * x - f x
      mono' := hg_mono
      right_continuous' := fun x => hg_cont.continuousWithinAt }
  have hF_sum : F₁ + F₂ = C • StieltjesFunction.id := by
    ext x
    change f x + ((C : ℝ) * x - f x) = (C : ℝ) * x
    ring
  have hmeas_sum : F₁.measure + F₂.measure = C • (volume : Measure ℝ) := by
    rw [← StieltjesFunction.measure_add, hF_sum, StieltjesFunction.measure_smul,
      stieltjesId_measure_eq_volume]
  have hF₁_ac : F₁.measure ≪ (volume : Measure ℝ) := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => nonpos_iff_eq_zero.mp ?_
    calc F₁.measure s
        ≤ F₁.measure s + F₂.measure s := le_self_add
      _ = (F₁.measure + F₂.measure) s := rfl
      _ = (C • (volume : Measure ℝ)) s := by rw [hmeas_sum]
      _ = 0 := by simp [hs]
  let φ : ℝ → ℝ := fun x => (rnDeriv F₁.measure volume x).toReal
  have hφ_loc : LocallyIntegrable φ volume :=
    locallyIntegrable_iff.mpr fun K hK =>
      Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne
  have h_wd : volume.withDensity (rnDeriv F₁.measure volume) = F₁.measure :=
    Measure.withDensity_rnDeriv_eq F₁.measure volume hF₁_ac
  have h_int_Icc : ∀ {a b : ℝ}, a ≤ b → ∫ t in Icc a b, φ t = f b - f a := by
    intro a b hab
    rw [Measure.setIntegral_toReal_rnDeriv_eq_withDensity' measurableSet_Icc, h_wd,
      measureReal_def, StieltjesFunction.measure_Icc]
    change (ENNReal.ofReal (f b - Function.leftLim f a)).toReal = f b - f a
    rw [hf_leftLim a, ENNReal.toReal_ofReal (sub_nonneg.mpr (hf_mono hab))]
  have h_ae_rn : ∀ᵐ x : ℝ, HasDerivAt f (φ x) x ∧ rnDeriv F₁.measure volume x < ⊤ := by
    filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average_norm_sub
      hφ_loc, rnDeriv_lt_top F₁.measure volume] with x hx hlt
    refine ⟨?_, hlt⟩
    have h_avg_r : Tendsto (fun r : ℝ => ⨍ t in closedBall x r, ‖φ t - φ x‖) (𝓝[>] 0) (𝓝 0) :=
      hx.comp (Besicovitch.tendsto_filterAt (volume : Measure ℝ) x)
    have h_ball_zero : Tendsto (fun r : ℝ => r⁻¹ * ∫ t in closedBall x r, ‖φ t - φ x‖)
        (𝓝[>] 0) (𝓝 0) := by
      have h2 := h_avg_r.const_mul 2
      rw [mul_zero] at h2
      refine Tendsto.congr' ?_ h2
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [setAverage_eq, smul_eq_mul, Real.closedBall_eq_Icc, measureReal_def, Real.volume_Icc]
      have h2r : (x + r) - (x - r) = 2 * r := by ring
      rw [h2r, ENNReal.toReal_ofReal (by positivity)]
      field_simp [hr.ne']
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field, tendsto_iff_norm_sub_tendsto_zero]
    have h_dist_pos : Tendsto (fun y : ℝ => |y - x|) (𝓝[≠] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun y : ℝ => |y - x|) := (continuous_id.sub continuous_const).abs
        simpa using hcont.tendsto x |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact abs_pos.mpr (sub_ne_zero.mpr hy)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (h_ball_zero.comp h_dist_pos)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x)
    dsimp only [Function.comp_apply]
    let a : ℝ := min x y
    let b : ℝ := max x y
    let r : ℝ := |y - x|
    have hr_pos : 0 < r := abs_pos.mpr (sub_ne_zero.mpr hy)
    have hab : a ≤ b := min_le_max
    have hba : b - a = r := by
      rcases lt_or_gt_of_ne hy with hlt_yx | hgt_yx
      · simp [a, b, r, min_eq_right hlt_yx.le, max_eq_left hlt_yx.le,
          abs_of_neg (sub_neg.mpr hlt_yx)]
      · simp [a, b, r, min_eq_left hgt_yx.le, max_eq_right hgt_yx.le,
          abs_of_pos (sub_pos.mpr hgt_yx)]
    have hslope_eq : (f y - f x) / (y - x) = (f b - f a) / r := by
      rcases lt_or_gt_of_ne hy with hlt_yx | hgt_yx
      · simp only [a, b, r, min_eq_right hlt_yx.le, max_eq_left hlt_yx.le,
          abs_of_neg (sub_neg.mpr hlt_yx)]
        have h1 : y - x ≠ 0 := sub_ne_zero.mpr hlt_yx.ne
        have h2 : -(y - x) ≠ 0 := neg_ne_zero.mpr h1
        field_simp [h1, h2]
        ring
      · simp [a, b, r, min_eq_left hgt_yx.le, max_eq_right hgt_yx.le,
          abs_of_pos (sub_pos.mpr hgt_yx)]
    have hsub_ball : Icc a b ⊆ closedBall x r := by
      rw [Real.closedBall_eq_Icc]
      refine Icc_subset_Icc ?_ ?_
      · have h1 : -(y - x) ≤ r := neg_le_abs (y - x)
        exact le_min (by linarith) (by linarith)
      · have h1 : y - x ≤ r := le_abs_self (y - x)
        exact max_le (by linarith) (by linarith)
    have hK_ball : IsCompact (closedBall x r) := isCompact_closedBall x r
    have hK_Icc : IsCompact (Icc a b) := isCompact_Icc
    have hint_ball : IntegrableOn (fun t => ‖φ t - φ x‖) (closedBall x r) volume :=
      ((hφ_loc.integrableOn_isCompact hK_ball).sub
        (integrableOn_const hK_ball.measure_lt_top.ne)).norm
    have hint_Icc_φ : IntegrableOn φ (Icc a b) volume :=
      (hφ_loc.integrableOn_isCompact hK_ball).mono_set hsub_ball
    have hint_Icc_c : IntegrableOn (fun _ => φ x) (Icc a b) volume :=
      integrableOn_const hK_Icc.measure_lt_top.ne
    have h_const_int : ∫ t in Icc a b, φ x = r * φ x := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, hba,
        ENNReal.toReal_ofReal hr_pos.le]
    rw [hslope_eq, ← h_int_Icc hab]
    have h_rewrite : (∫ t in Icc a b, φ t) / r - φ x =
        r⁻¹ * ∫ t in Icc a b, (φ t - φ x) := by
      rw [integral_sub hint_Icc_φ hint_Icc_c, h_const_int]
      field_simp [hr_pos.ne']
    rw [h_rewrite, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr_pos.le)
    calc ‖∫ t in Icc a b, (φ t - φ x)‖
        ≤ ∫ t in Icc a b, ‖φ t - φ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in closedBall x r, ‖φ t - φ x‖ :=
          setIntegral_mono_set hint_ball (ae_of_all _ fun _ => norm_nonneg _)
            hsub_ball.eventuallyLE
  refine ⟨?_, ?_⟩
  · filter_upwards [h_ae_rn] with x ⟨hd, _⟩
    rwa [hd.deriv]
  · have h_congr : ∀ᵐ x : ℝ ∂volume.restrict (Icc (0 : ℝ) 1),
        ENNReal.ofReal (deriv f x) = rnDeriv F₁.measure volume x := by
      refine ae_restrict_of_ae ?_
      filter_upwards [h_ae_rn] with x ⟨hd, hlt⟩
      rw [hd.deriv, ENNReal.ofReal_toReal hlt.ne]
    rw [lintegral_congr_ae h_congr, Measure.setLIntegral_rnDeriv' hF₁_ac measurableSet_Icc,
      StieltjesFunction.measure_Icc]
    change ENNReal.ofReal (f 1 - Function.leftLim f 0) = ENNReal.ofReal (f 1 - f 0)
    rw [hf_leftLim 0]

private lemma lipschitz_ae_differentiableAt {u : ℝ → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) :
    ∀ᵐ x : ℝ, DifferentiableAt ℝ u x := by
  let f : ℝ → ℝ := fun x => u x + (C : ℝ) * x
  have hf_mono : Monotone f := by
    intro x y hxy
    have hdist := hu.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hdist
    have hle : u x - u y ≤ (C : ℝ) * (y - x) := (le_abs_self _).trans hdist
    dsimp [f]; linarith
  have hf_lip : LipschitzWith (C + C) f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    push_cast
    calc dist (f x) (f y)
        = |(u x - u y) + (C : ℝ) * (x - y)| := by
          rw [Real.dist_eq]; dsimp [f]; ring_nf
      _ ≤ |u x - u y| + |(C : ℝ) * (x - y)| := abs_add_le _ _
      _ = dist (u x) (u y) + (C : ℝ) * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, abs_mul, abs_of_nonneg (NNReal.coe_nonneg C)]
      _ ≤ (C : ℝ) * dist x y + (C : ℝ) * dist x y := add_le_add (hu.dist_le_mul x y) le_rfl
      _ = ((C : ℝ) + (C : ℝ)) * dist x y := by ring
  filter_upwards [(monotone_lipschitz_ae_hasDerivAt_and_lintegral hf_mono hf_lip).1] with x hx
  have heq : u = fun y => f y - (C : ℝ) * y := by ext y; simp [f]
  rw [heq]
  exact hx.differentiableAt.sub (differentiableAt_id.const_mul (C : ℝ))

/-- For any Lipschitz function `g : ℝ → ℝ`, `g 1 - g 0 ≤ ∫₀¹ |g'(t)| dt` in `ℝ≥0∞`. -/
private lemma ofReal_sub_le_lintegral_abs_deriv {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    ENNReal.ofReal (g 1 - g 0) ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv g t| := by
  rcases le_or_gt (g 1 - g 0) 0 with hnp | hpos
  · rw [ENNReal.ofReal_of_nonpos hnp]
    exact zero_le
  · let F : ℝ → ℝ := fun t => g t + (L : ℝ) * t
    have hF_mono : Monotone F := by
      intro x y hxy
      have hdist := hg.dist_le_mul x y
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hdist
      have hle : g x - g y ≤ (L : ℝ) * (y - x) := (le_abs_self _).trans hdist
      dsimp [F]; linarith
    have hF_lip : LipschitzWith (L + L) F := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      push_cast
      calc dist (F x) (F y)
          = |(g x - g y) + (L : ℝ) * (x - y)| := by rw [Real.dist_eq]; dsimp [F]; ring_nf
        _ ≤ |g x - g y| + |(L : ℝ) * (x - y)| := abs_add_le _ _
        _ = dist (g x) (g y) + (L : ℝ) * dist x y := by
            rw [Real.dist_eq, Real.dist_eq, abs_mul, abs_of_nonneg (NNReal.coe_nonneg L)]
        _ ≤ (L : ℝ) * dist x y + (L : ℝ) * dist x y := add_le_add (hg.dist_le_mul x y) le_rfl
        _ = ((L : ℝ) + (L : ℝ)) * dist x y := by ring
    have hF_ftc := (monotone_lipschitz_ae_hasDerivAt_and_lintegral hF_mono hF_lip).2
    have h_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ENNReal.ofReal (deriv F t) ≤ ENNReal.ofReal |deriv g t| + ENNReal.ofReal (L : ℝ) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [lipschitz_ae_differentiableAt hg] with t hg_diff
      have hF_deriv : deriv F t = deriv g t + (L : ℝ) :=
        (hg_diff.hasDerivAt.add
          ((hasDerivAt_id t).const_mul (L : ℝ) |>.congr_deriv (mul_one _))).deriv
      have hle : deriv F t ≤ |deriv g t| + (L : ℝ) := by
        rw [hF_deriv]
        exact add_le_add (le_abs_self _) le_rfl
      calc ENNReal.ofReal (deriv F t)
          ≤ ENNReal.ofReal (|deriv g t| + (L : ℝ)) := ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal |deriv g t| + ENNReal.ofReal (L : ℝ) :=
            ENNReal.ofReal_add (abs_nonneg _) (NNReal.coe_nonneg L)
    have h_int_le := lintegral_mono_ae h_ae
    rw [hF_ftc, lintegral_add_right _ measurable_const, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc] at h_int_le
    have hF_diff : F 1 - F 0 = (g 1 - g 0) + (L : ℝ) := by dsimp [F]; ring
    rw [hF_diff, ENNReal.ofReal_add hpos.le (NNReal.coe_nonneg L)] at h_int_le
    have h_one : ENNReal.ofReal (L : ℝ) * ENNReal.ofReal (1 - 0) = ENNReal.ofReal (L : ℝ) := by
      simp
    rw [h_one] at h_int_le
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_int_le

/-- Two-sided Lipschitz FTC bound `|g 1 - g 0| ≤ ∫₀¹ |g'(t)| dt` in `ℝ≥0∞`. -/
private lemma ofReal_abs_sub_le_lintegral_abs_deriv {g : ℝ → ℝ} {L : ℝ≥0} (hg : LipschitzWith L g) :
    ENNReal.ofReal |g 1 - g 0| ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal |deriv g t| := by
  rcases le_total (g 0) (g 1) with hle | hge
  · rw [abs_of_nonneg (sub_nonneg.mpr hle)]
    exact ofReal_sub_le_lintegral_abs_deriv hg
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hge)]
    have hneg_lip : LipschitzWith L (-g) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      simpa [Real.dist_eq, abs_sub_comm] using hg.dist_le_mul y x
    have h := ofReal_sub_le_lintegral_abs_deriv hneg_lip
    have hdiff : (-g) 1 - (-g) 0 = g 0 - g 1 := by simp [sub_eq_add_neg, add_comm]
    have hderiv_eq : (fun t => ENNReal.ofReal |deriv (-g) t|) =
        fun t => ENNReal.ofReal |deriv g t| := by
      ext t
      rw [deriv.neg, abs_neg]
    rwa [hdiff, hderiv_eq] at h

private lemma differentiableAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {x : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simp
  | @insert a s ha ih =>
      have h1 : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
      have h2 : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x :=
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun y => ∑ i ∈ insert a s, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
        ext y
        exact Finset.sum_insert ha
      rw [heq]
      exact h1.add h2

private lemma ofLp_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cn n) (k : Fin n) :
    (∑ j ∈ s, f j).ofLp k = ∑ j ∈ s, (f j).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Every Lipschitz curve `σ : ℝ → Cn n` is `ℝ`-differentiable almost everywhere. -/
private lemma lipschitz_cnn_ae_differentiableAt {n : ℕ} {σ : ℝ → Cn n} {C : ℝ≥0}
    (hσ : LipschitzWith C σ) : ∀ᵐ x : ℝ, DifferentiableAt ℝ σ x := by
  have hnorm_apply : ∀ (v : Cn n) (j : Fin n), ‖v.ofLp j‖ ≤ ‖v‖ := by
    intro v j
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (v.ofLp j))]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun i _ => sq_nonneg ‖v.ofLp i‖) (Finset.mem_univ j))
  have hcoord : ∀ j : Fin n, ∀ᵐ x : ℝ,
      DifferentiableAt ℝ (fun y => ((σ y).ofLp j).re) x ∧
        DifferentiableAt ℝ (fun y => ((σ y).ofLp j).im) x := by
    intro j
    have hu_lip : LipschitzWith C (fun x => ((σ x).ofLp j).re) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      calc dist (((σ x).ofLp j).re) (((σ y).ofLp j).re)
          = |((σ x - σ y).ofLp j).re| := by simp [Real.dist_eq]
        _ ≤ ‖(σ x - σ y).ofLp j‖ := Complex.abs_re_le_norm _
        _ ≤ ‖σ x - σ y‖ := hnorm_apply (σ x - σ y) j
        _ = dist (σ x) (σ y) := (dist_eq_norm _ _).symm
        _ ≤ (C : ℝ) * dist x y := hσ.dist_le_mul x y
    have hw_lip : LipschitzWith C (fun x => ((σ x).ofLp j).im) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      calc dist (((σ x).ofLp j).im) (((σ y).ofLp j).im)
          = |((σ x - σ y).ofLp j).im| := by simp [Real.dist_eq]
        _ ≤ ‖(σ x - σ y).ofLp j‖ := Complex.abs_im_le_norm _
        _ ≤ ‖σ x - σ y‖ := hnorm_apply (σ x - σ y) j
        _ = dist (σ x) (σ y) := (dist_eq_norm _ _).symm
        _ ≤ (C : ℝ) * dist x y := hσ.dist_le_mul x y
    filter_upwards [lipschitz_ae_differentiableAt hu_lip,
      lipschitz_ae_differentiableAt hw_lip] with x hux hwx
    exact ⟨hux, hwx⟩
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  have hσ_eq : σ = fun y => ∑ j : Fin n,
      ((((σ y).ofLp j).re : ℝ) • EuclideanSpace.single j (1 : ℂ) +
        (((σ y).ofLp j).im : ℝ) • EuclideanSpace.single j Complex.I) := by
    ext y k
    rw [eq_comm, ofLp_sum]
    simp [Finset.sum_add_distrib]
  rw [hσ_eq]
  refine differentiableAt_finset_sum Finset.univ fun j _ => ?_
  exact ((hx j).1.smul_const (EuclideanSpace.single j (1 : ℂ))).add
    ((hx j).2.smul_const (EuclideanSpace.single j Complex.I))

/-- Curvewise integral lower bound along any admissible Lipschitz curve `σ` from `z` to `w` in `Ω`. -/
private lemma ofReal_abs_log_le_gaugeLength_truncDirGauge {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ} (hdisj : ∀ u ∈ Ω, ℓ u ≠ c)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {z w : Cn n} (hz : z ∈ Ω) (hw : w ∈ Ω)
    {σ : ℝ → Cn n} (hσ : IsAdmissibleCurve Ω z w σ) :
    ENNReal.ofReal |Real.log (‖ℓ z - c‖ / ‖ℓ w - c‖)| ≤
      gaugeLength (truncDirGauge Ω k) σ := by
  rcases hσ with ⟨⟨K, hσ_lip⟩, hσ0, hσ1, hσ_mem⟩
  let σ₁ : ℝ → Cn n := fun t => σ (clampUnit t)
  have hσ₁_mem : ∀ t : ℝ, σ₁ t ∈ Ω := fun t => hσ_mem (clampUnit t) (clampUnit_mem_Icc t)
  have hσ₁_lip : LipschitzWith K σ₁ := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    calc dist (σ₁ x) (σ₁ y)
        ≤ (K : ℝ) * dist (clampUnit x) (clampUnit y) := hσ_lip.dist_le_mul _ _
      _ ≤ (K : ℝ) * (1 * dist x y) :=
          mul_le_mul_of_nonneg_left (lipschitzWith_clampUnit.dist_le_mul x y) (NNReal.coe_nonneg K)
      _ = (K : ℝ) * dist x y := by ring
  let h : ℝ → ℂ := fun t => ℓ (σ₁ t) - c
  let r : ℝ → ℝ := fun t => ‖h t‖
  have hr_cont : Continuous r :=
    continuous_norm.comp ((ℓ.continuous.comp hσ₁_lip.continuous).sub continuous_const)
  obtain ⟨t₀, ht₀_mem, ht₀_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hr_cont.continuousOn
  let m : ℝ := r t₀
  have hm_pos : 0 < m := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj _ (hσ₁_mem t₀)))
  have hr_ge : ∀ t : ℝ, m ≤ r t := by
    intro t
    have hclamp_idem : clampUnit (clampUnit t) = clampUnit t :=
      clampUnit_eq_self (clampUnit_mem_Icc t)
    have hr_eq : r t = r (clampUnit t) := by simp [r, h, σ₁, hclamp_idem]
    rw [hr_eq]
    exact ht₀_min (clampUnit_mem_Icc t)
  have hr_pos : ∀ t : ℝ, 0 < r t := fun t => hm_pos.trans_le (hr_ge t)
  let Kr : ℝ≥0 := ⟨‖ℓ‖ * (K : ℝ), mul_nonneg (norm_nonneg ℓ) (NNReal.coe_nonneg K)⟩
  have hKr_coe : (Kr : ℝ) = ‖ℓ‖ * (K : ℝ) := rfl
  have hr_lip : LipschitzWith Kr r := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq]
    calc |r x - r y|
        ≤ ‖h x - h y‖ := abs_norm_sub_norm_le (h x) (h y)
      _ = ‖ℓ (σ₁ x - σ₁ y)‖ := by dsimp [h]; rw [sub_sub_sub_cancel_right, ← map_sub]
      _ ≤ ‖ℓ‖ * ‖σ₁ x - σ₁ y‖ := ℓ.le_opNorm _
      _ = ‖ℓ‖ * dist (σ₁ x) (σ₁ y) := by rw [dist_eq_norm]
      _ ≤ ‖ℓ‖ * ((K : ℝ) * dist x y) :=
          mul_le_mul_of_nonneg_left (hσ₁_lip.dist_le_mul x y) (norm_nonneg ℓ)
      _ = (Kr : ℝ) * dist x y := by rw [hKr_coe]; ring
  let g : ℝ → ℝ := fun t => Real.log (r t)
  let L : ℝ≥0 := ⟨(Kr : ℝ) / m, div_nonneg (NNReal.coe_nonneg Kr) hm_pos.le⟩
  have hL_coe : (L : ℝ) = (Kr : ℝ) / m := rfl
  have hg_lip : LipschitzWith L g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    wlog hle : r x ≤ r y generalizing x y
    · rw [dist_comm, dist_comm x y]
      exact this y x (le_of_not_ge hle)
    have hrx : 0 < r x := hr_pos x
    have hry : 0 < r y := hr_pos y
    have hdiv_ge : 1 ≤ r y / r x := (le_div_iff₀ hrx).mpr (by linarith)
    have hsub_eq : g y - g x = Real.log (r y / r x) := (Real.log_div hry.ne' hrx.ne').symm
    have hsub_nn : 0 ≤ g y - g x := by rw [hsub_eq]; exact Real.log_nonneg hdiv_ge
    rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsub_nn]
    calc g y - g x
        = Real.log (r y / r x) := hsub_eq
      _ ≤ r y / r x - 1 := Real.log_le_sub_one_of_pos (div_pos hry hrx)
      _ = (r y - r x) / r x := by field_simp [hrx.ne']
      _ ≤ (r y - r x) / m := div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hm_pos (hr_ge x)
      _ ≤ |r x - r y| / m := div_le_div_of_nonneg_right
          (by rw [abs_sub_comm]; exact le_abs_self _) hm_pos.le
      _ ≤ ((Kr : ℝ) * dist x y) / m :=
          div_le_div_of_nonneg_right (by simpa [Real.dist_eq] using hr_lip.dist_le_mul x y)
            hm_pos.le
      _ = (L : ℝ) * dist x y := by rw [hL_coe]; ring
  have hzc_pos : 0 < ‖ℓ z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj z hz))
  have hwc_pos : 0 < ‖ℓ w - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj w hw))
  have hg_ends : |Real.log (‖ℓ z - c‖ / ‖ℓ w - c‖)| = |g 1 - g 0| := by
    have hg0 : g 0 = Real.log ‖ℓ z - c‖ := by simp [g, r, h, σ₁, clampUnit, hσ0]
    have hg1 : g 1 = Real.log ‖ℓ w - c‖ := by simp [g, r, h, σ₁, clampUnit, hσ1]
    rw [Real.log_div hzc_pos.ne' hwc_pos.ne', hg0, hg1, abs_sub_comm]
  have h_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ENNReal.ofReal |deriv g t| ≤
        ENNReal.ofReal (truncDirGauge Ω k (σ t) (deriv σ t)) := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_ne volume (0 : ℝ), ae_ne volume (1 : ℝ),
      lipschitz_ae_differentiableAt hr_lip,
      lipschitz_cnn_ae_differentiableAt hσ_lip] with t ht0 ht1 hr_diff hσ_diff ht_icc
    have ht_ioo : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht_icc.1 ht0.symm, lt_of_le_of_ne ht_icc.2 ht1⟩
    have hσ₁_nhds : σ₁ =ᶠ[𝓝 t] σ := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_ioo] with s hs
      exact congrArg σ (clampUnit_eq_self ⟨hs.1.le, hs.2.le⟩)
    have hσ₁_deriv : HasDerivAt σ₁ (deriv σ t) t :=
      hσ_diff.hasDerivAt.congr_of_eventuallyEq hσ₁_nhds
    have hh_deriv : HasDerivAt h (ℓ (deriv σ t)) t := by
      have hlin : HasDerivAt (fun s => (ℓ.restrictScalars ℝ) (σ₁ s))
          ((ℓ.restrictScalars ℝ) (deriv σ t)) t :=
        (ℓ.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hσ₁_deriv
      exact hlin.sub_const c
    have hdr_abs : |deriv r t| ≤ ‖ℓ (deriv σ t)‖ := by
      have h_lhs : Tendsto (fun s => |(r s - r t) / (s - t)|) (𝓝[>] t) (𝓝 |deriv r t|) := by
        have h1 := hr_diff.hasDerivAt
        rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field] at h1
        exact (continuous_abs.continuousAt.tendsto.comp h1).mono_left (nhdsGT_le_nhdsNE t)
      have h_rhs : Tendsto (fun s => ‖(s - t)⁻¹ • (h s - h t)‖) (𝓝[>] t)
          (𝓝 ‖ℓ (deriv σ t)‖) := by
        have h1 := hh_deriv
        rw [hasDerivAt_iff_tendsto_slope] at h1
        exact (continuous_norm.continuousAt.tendsto.comp h1).mono_left (nhdsGT_le_nhdsNE t)
      refine le_of_tendsto_of_tendsto h_lhs h_rhs ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
      have hst_pos : 0 < s - t := sub_pos.mpr hs
      rw [abs_div, abs_of_pos hst_pos, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hst_pos, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (abs_norm_sub_norm_le (h s) (h t)) hst_pos.le
    have hg_deriv : deriv g t = deriv r t / r t :=
      (hr_diff.hasDerivAt.log (hr_pos t).ne').deriv
    have hrt_eq : r t = ‖ℓ (σ t) - c‖ := by simp [r, h, σ₁, clampUnit_eq_self ht_icc]
    have h_pt : |deriv g t| ≤ truncDirGauge Ω k (σ t) (deriv σ t) := by
      calc |deriv g t|
          = |deriv r t| / r t := by rw [hg_deriv, abs_div, abs_of_pos (hr_pos t)]
        _ ≤ ‖ℓ (deriv σ t)‖ / r t := div_le_div_of_nonneg_right hdr_abs (hr_pos t).le
        _ = ‖ℓ (deriv σ t)‖ / ‖ℓ (σ t) - c‖ := by rw [hrt_eq]
        _ ≤ dirSupportGauge Ω (σ t) (deriv σ t) :=
            ratio_le_dirSupportGauge_of_disjoint hD.isOpen hb (hσ_mem t ht_icc) hdisj (deriv σ t)
        _ ≤ truncDirGauge Ω k (σ t) (deriv σ t) :=
            (dirSupportGauge_le_truncDirGauge_and_le_div_bdist hD.isOpen hb hk1 hkn
              (hσ_mem t ht_icc) (deriv σ t)).1
    exact ENNReal.ofReal_le_ofReal h_pt
  rw [hg_ends]
  exact (ofReal_abs_sub_le_lintegral_abs_deriv hg_lip).trans (lintegral_mono_ae h_ae)

/-! ### Locked Lemma 2.2 Theorems -/

/-- Part 1 of Lemma 2.2 (paper, (2.5)): under the hypotheses of Lemma 2.1, for every complex affine
hyperplane `{u : ℓ u = c}` (`ℓ ≠ 0`) disjoint from `Ω`, every `1 ≤ k ≤ n`, and all `z, w ∈ Ω`,
`d^{(k)}_Ω(z, w) ≥ |log(‖ℓ z - c‖ / ‖ℓ w - c‖)|`. -/
theorem lem_2_2_1 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ) (hℓ : ℓ ≠ 0) (hdisj : ∀ u ∈ Ω, ℓ u ≠ c)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ z ∈ Ω, ∀ w ∈ Ω,
      |Real.log (‖ℓ z - c‖ / ‖ℓ w - c‖)| ≤ truncDirGaugeDist Ω k z w := by
  have _ := hs
  have _ := hℓ
  intro z hz w hw
  obtain ⟨σ₀, hσ₀⟩ := exists_isAdmissibleCurve_of_isDomain hD hz hw
  exact le_integratedDist_of_forall
    ⟨σ₀, hσ₀, gaugeLength_truncDirGauge_ne_top hb hD hk1 hkn hσ₀⟩
    fun _ hσ => ofReal_abs_log_le_gaugeLength_truncDirGauge hb hD hdisj hk1 hkn hz hw hσ

/-- Part 2 of Lemma 2.2 (paper, (2.6)): on a bounded `ℂ`-convex domain `Ω ⊂ ℂⁿ`,
`(1 / 4) q^{(1)}_Ω ≤ γ_Ω ≤ κ_Ω ≤ q^{(1)}_Ω` on `Ω × ℂⁿ`. -/
theorem lem_2_2_2 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) :
    ∀ z ∈ Ω, ∀ v : Cn n,
      (1 / 4 : ℝ) * dirSupportGauge Ω z v ≤ caratheodoryReiffen Ω z v ∧
      caratheodoryReiffen Ω z v ≤ kobayashiRoyden Ω z v ∧
      kobayashiRoyden Ω z v ≤ dirSupportGauge Ω z v := by
  intro z hz v
  refine ⟨?_, caratheodoryReiffen_le_kobayashiRoyden hc.isOpen hz v,
    kobayashiRoyden_le_dirSupportGauge hc.isOpen hb hz v⟩
  rcases eq_or_ne v 0 with rfl | hv
  · simp [dirSupportGauge_zero, caratheodoryReiffen_zero]
  · have heq : (1 / 4 : ℝ) * dirSupportGauge Ω z v = ‖v‖ / (4 * dirRadius Ω z v) := by
      unfold dirSupportGauge
      ring
    rw [heq]
    exact Cited.npz_caratheodory_lower Ω hb hc z hz v hv

/-- Part 3 of Lemma 2.2 (paper, (2.7)): on a bounded `ℂ`-convex domain `Ω ⊂ ℂⁿ`, for every complex
affine hyperplane `{u : ℓ u = c}` (`ℓ ≠ 0`) disjoint from `Ω` and all `z, w ∈ Ω`,
`k_Ω(z, w) ≥ (1 / 4) |log(‖ℓ z - c‖ / ‖ℓ w - c‖)|`. -/
theorem lem_2_2_3 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ) (hℓ : ℓ ≠ 0) (hdisj : ∀ u ∈ Ω, ℓ u ≠ c) :
    ∀ z ∈ Ω, ∀ w ∈ Ω,
      (1 / 4 : ℝ) * |Real.log (‖ℓ z - c‖ / ‖ℓ w - c‖)| ≤ kobayashiDist Ω z w := by
  have hn : 1 ≤ n := one_le_of_clm_ne_zero hℓ
  have hs : HasComplexSupports Ω := Cited.cconvex_hasComplexSupports Ω hb hc
  intro z hz w hw
  have h1 : |Real.log (‖ℓ z - c‖ / ‖ℓ w - c‖)| ≤ dirGaugeDist Ω z w := by
    simpa [truncDirGaugeDist_one_eq_dirGaugeDist] using
      lem_2_2_1 Ω hb hc.isDomain hs ℓ c hℓ hdisj 1 le_rfl hn z hz w hw
  obtain ⟨σ₀, hσ₀⟩ := exists_isAdmissibleCurve_of_isDomain hc.isDomain hz hw
  have hfin_q1 : gaugeLength (dirSupportGauge Ω) σ₀ ≠ ⊤ := by
    have hfun : dirSupportGauge Ω = truncDirGauge Ω 1 := by
      funext u v
      exact (truncDirGauge_one_eq_dirSupportGauge Ω u v).symm
    rw [hfun]
    exact gaugeLength_truncDirGauge_ne_top hb hc.isDomain le_rfl hn hσ₀
  have hfin_kr : gaugeLength (kobayashiRoyden Ω) σ₀ ≠ ⊤ :=
    ne_top_of_le_ne_top hfin_q1
      (gaugeLength_mono_on hσ₀.2.2.2 fun u hu v => (lem_2_2_2 Ω hb hc u hu v).2.2)
  calc (1 / 4 : ℝ) * |Real.log (‖ℓ z - c‖ / ‖ℓ w - c‖)|
      ≤ (1 / 4 : ℝ) * dirGaugeDist Ω z w :=
        mul_le_mul_of_nonneg_left h1 (by norm_num)
    _ = integratedDist Ω (fun u v => (1 / 4 : ℝ) * dirSupportGauge Ω u v) z w :=
        (integratedDist_const_mul (by norm_num : (0 : ℝ) ≤ 1 / 4) Ω (dirSupportGauge Ω) z w).symm
    _ ≤ integratedDist Ω (kobayashiRoyden Ω) z w :=
        integratedDist_mono (fun u hu v =>
          ((lem_2_2_2 Ω hb hc u hu v).1).trans (lem_2_2_2 Ω hb hc u hu v).2.1)
          ⟨σ₀, hσ₀, hfin_kr⟩
    _ = kobayashiDist Ω z w := rfl

/-- [lem:global-support] **Lemma 2.2** (Global support estimates). Under the hypotheses of
Lemma 2.1 (`hb : Bornology.IsBounded Ω`, `hD : IsDomain Ω`, `hs : HasComplexSupports Ω`), for every
complex affine hyperplane `H = {u : ℓ u = c} ∈ ℋ` (`ℓ ≠ 0`, `∀ u ∈ Ω, ℓ u ≠ c`), every `1 ≤ k ≤ n`,
and all `z, w ∈ Ω`,
`d^{(k)}_Ω(z, w) ≥ |log(‖ℓ z - c‖ / ‖ℓ w - c‖)|`.
If `Ω` is `ℂ`-convex (`IsCConvex Ω`), then `(1 / 4) q^{(1)}_Ω ≤ γ_Ω ≤ κ_Ω ≤ q^{(1)}_Ω` on
`Ω × ℂⁿ` and `k_Ω(z, w) ≥ (1 / 4) |log(‖ℓ z - c‖ / ‖ℓ w - c‖)|` for every `H ∈ ℋ` and `z, w ∈ Ω`. -/
theorem lem_2_2 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasComplexSupports Ω) :
    (∀ (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ), ℓ ≠ 0 → (∀ u ∈ Ω, ℓ u ≠ c) →
      ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ z ∈ Ω, ∀ w ∈ Ω,
        |Real.log (‖ℓ z - c‖ / ‖ℓ w - c‖)| ≤ truncDirGaugeDist Ω k z w) ∧
    (IsCConvex Ω →
      (∀ z ∈ Ω, ∀ v : Cn n,
        (1 / 4 : ℝ) * dirSupportGauge Ω z v ≤ caratheodoryReiffen Ω z v ∧
        caratheodoryReiffen Ω z v ≤ kobayashiRoyden Ω z v ∧
        kobayashiRoyden Ω z v ≤ dirSupportGauge Ω z v) ∧
      (∀ (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ), ℓ ≠ 0 → (∀ u ∈ Ω, ℓ u ≠ c) →
        ∀ z ∈ Ω, ∀ w ∈ Ω,
          (1 / 4 : ℝ) * |Real.log (‖ℓ z - c‖ / ‖ℓ w - c‖)| ≤ kobayashiDist Ω z w)) := by
  exact ⟨fun ℓ c hℓ hdisj k hk1 hkn => lem_2_2_1 Ω hb hD hs ℓ c hℓ hdisj k hk1 hkn,
    fun hc => ⟨lem_2_2_2 Ω hb hc, fun ℓ c hℓ hdisj => lem_2_2_3 Ω hb hc ℓ c hℓ hdisj⟩⟩

end CConvexGromov.Paper
