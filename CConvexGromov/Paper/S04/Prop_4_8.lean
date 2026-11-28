import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.WzQuadrilaterals
import CConvexGromov.Cited.SignedDistance
import CConvexGromov.Paper.S02.Lem_2_2
import CConvexGromov.Paper.S02.Lem_2_4
import CConvexGromov.Paper.S04.Lem_4_6
import CConvexGromov.Paper.S04.Lem_4_7

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 4, Proposition 4.8: Infinite affine-plane contact obstructs Gromov hyperbolicity

Paper, §4.2 (`[prop:infinite-not-gh]`): if `M_k(Ω) = ∞`, quasi-geodesic quadrilaterals of
unbounded thickness rule out Gromov hyperbolicity of `(Ω, d_Ω^{(k)})`.
-/

namespace CConvexGromov.Paper

open CConvexGromov Set
open scoped ContDiff ENNReal InnerProductSpace Topology

section Aux

open Filter MeasureTheory
open scoped NNReal

/-! ### 1. Gauge homogeneity, `planeRadius`, and subspace upper bounds -/

private lemma real_smul_eq_complex_smul {n : ℕ} (a : ℝ) (v : Cn n) :
    a • v = (a : ℂ) • v := by
  ext i
  simp [Complex.real_smul]

private lemma norm_ofReal_smul {n : ℕ} {a : ℝ} (ha : 0 ≤ a) (v : Cn n) :
    ‖(a : ℂ) • v‖ = a * ‖v‖ := by
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha]

private lemma clm_map_real_smul {n : ℕ} (ℓ : Cn n →L[ℂ] ℂ) (r : ℝ) (v : Cn n) :
    ℓ (r • v) = (r : ℂ) * ℓ v := by
  rw [real_smul_eq_complex_smul, map_smul, smul_eq_mul]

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
  rw [real_smul_eq_complex_smul, truncDirGauge_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma truncDirGauge_neg {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (z : Cn n) (v : Cn n) :
    truncDirGauge Ω k z (-v) = truncDirGauge Ω k z v := by
  simpa using truncDirGauge_smul Ω k z (-1 : ℂ) v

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

private lemma truncDirGauge_le_div_planeRadius {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {k : ℕ}
    {V : Submodule ℂ (Cn n)} (hfin : Module.finrank ℂ V = k)
    {z : Cn n} (hz : z ∈ Ω) {v : Cn n} (hvV : v ∈ V)
    {r₀ : ℝ} (hr₀ : 0 < r₀) (hle : r₀ ≤ planeRadius Ω z V) :
    truncDirGauge Ω k z v ≤ ‖v‖ / r₀ := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [truncDirGauge]
  · let T : Set ℝ := {r : ℝ | ∃ W : Submodule ℂ (Cn n),
      Module.finrank ℂ W = k ∧ v ∈ W ∧ r = planeRadius Ω z W}
    have hbdd : BddAbove T := by
      refine ⟨dirRadius Ω z v, ?_⟩
      rintro _ ⟨W, _, hvW, rfl⟩
      exact (bdist_le_planeRadius_and_le_dirRadius hΩ hb hz hv hvW).2
    have hk_ge : r₀ ≤ kDirRadius Ω k z v :=
      hle.trans (le_csSup hbdd ⟨V, hfin, hvV, rfl⟩)
    exact div_le_div_of_nonneg_left (norm_nonneg v) hr₀ hk_ge

private lemma mem_of_lt_planeRadius {n : ℕ} {Ω : Set (Cn n)} {z : Cn n}
    {V : Submodule ℂ (Cn n)} {w : Cn n} (hw : w ∈ V)
    (hlt : ‖w‖ < planeRadius Ω z V) : z + w ∈ Ω := by
  have hpos : 0 < planeRadius Ω z V := (norm_nonneg w).trans_lt hlt
  unfold planeRadius at hlt hpos
  set S := {r : ℝ | 0 < r ∧ ∀ y ∈ V, ‖y‖ < r → z + y ∈ Ω}
  have hne : S.Nonempty := by
    by_contra hempty
    rw [not_nonempty_iff_eq_empty] at hempty
    simp [S, hempty] at hpos
  have hbdd : BddAbove S := by
    by_contra hnb
    simp [csSup_of_not_bddAbove hnb] at hpos
  obtain ⟨r, hrS, hr_gt⟩ := (lt_csSup_iff hbdd hne).mp hlt
  exact hrS.2 w hw hr_gt

private lemma bddAbove_planeRadius_set {n k : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hk1 : 1 ≤ k) {V : Submodule ℂ (Cn n)}
    {E : Cn k →L[ℂ] Cn n} (hE : Isometry E) (hrange : LinearMap.range E.toLinearMap = V)
    (z : Cn n) :
    BddAbove {r : ℝ | 0 < r ∧ ∀ y ∈ V, ‖y‖ < r → z + y ∈ Ω} := by
  let u₀ : Cn k := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hE_norm : ‖E u₀‖ = 1 := by
    have h1 : ‖E u₀‖ = ‖u₀‖ := by simpa [dist_zero_right, map_zero] using hE.dist_eq u₀ 0
    simpa [u₀] using h1
  have hv_ne : E u₀ ≠ 0 := by
    intro h0
    simp [h0] at hE_norm
  have hvV : E u₀ ∈ V := by
    rw [← hrange]
    exact ⟨u₀, rfl⟩
  refine (bddAbove_dirRadius_set_of_isBounded hb (z := z) hv_ne).mono ?_
  rintro r ⟨hr, hmem⟩
  refine ⟨hr, fun ζ hζ => hmem ((ζ / (‖E u₀‖ : ℂ)) • E u₀) (V.smul_mem _ hvV) ?_⟩
  rwa [hE_norm, Complex.ofReal_one, div_one, norm_smul, hE_norm, mul_one]

private lemma sub_norm_le_planeRadius_add {n k : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hk1 : 1 ≤ k) {V : Submodule ℂ (Cn n)}
    {E : Cn k →L[ℂ] Cn n} (hE : Isometry E) (hrange : LinearMap.range E.toLinearMap = V)
    {z₀ w : Cn n} (hw : w ∈ V) {R₀ : ℝ}
    (hle : R₀ ≤ planeRadius Ω z₀ V) (hlt : ‖w‖ < R₀) :
    z₀ + w ∈ Ω ∧ R₀ - ‖w‖ ≤ planeRadius Ω (z₀ + w) V := by
  have hw_lt : ‖w‖ < planeRadius Ω z₀ V := hlt.trans_le hle
  refine ⟨mem_of_lt_planeRadius hw hw_lt, ?_⟩
  refine le_csSup (bddAbove_planeRadius_set hb hk1 hE hrange (z₀ + w)) ⟨sub_pos.mpr hlt, ?_⟩
  intro y hy hy_norm
  rw [add_assoc]
  refine mem_of_lt_planeRadius (V.add_mem hw hy) ?_
  calc ‖w + y‖ ≤ ‖w‖ + ‖y‖ := norm_add_le w y
    _ < ‖w‖ + (R₀ - ‖w‖) := add_lt_add_of_le_of_lt le_rfl hy_norm
    _ = R₀ := add_sub_cancel ‖w‖ R₀
    _ ≤ planeRadius Ω z₀ V := hle

private lemma exists_slice_frontier_pt {n k : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {V : Submodule ℂ (Cn n)} {E : Cn k →L[ℂ] Cn n}
    (hE : Isometry E) (hrange : LinearMap.range E.toLinearMap = V)
    {z₀ : Cn n} (hR_pos : 0 < planeRadius Ω z₀ V) :
    ∃ ξ ∈ V, ‖ξ‖ = planeRadius Ω z₀ V ∧ z₀ + ξ ∈ frontier Ω := by
  have hn : 1 ≤ n := hk1.trans hkn
  have : ProperSpace (Cn k) := FiniteDimensional.proper ℂ (Cn k)
  set R := planeRadius Ω z₀ V
  have hE_norm : ∀ ζ : Cn k, ‖E ζ‖ = ‖ζ‖ := fun ζ => by
    simpa [dist_zero_right, map_zero] using hE.dist_eq ζ 0
  have hex_notMem : ∃ ζ₀ : Cn k, ‖ζ₀‖ = R ∧ z₀ + E ζ₀ ∉ Ω := by
    by_contra hall
    push Not at hall
    let u₀ : Cn k := EuclideanSpace.single ⟨0, by omega⟩ 1
    have hu₀_sp : R • u₀ ∈ Metric.sphere (0 : Cn k) R := by
      simp [norm_smul, Real.norm_of_nonneg hR_pos.le, u₀]
    have hcont : ContinuousOn (fun ζ : Cn k => bdist Ω (z₀ + E ζ)) (Metric.sphere 0 R) :=
      ((continuous_bdist Ω).comp (continuous_const.add E.continuous)).continuousOn
    obtain ⟨ζ_min, hζ_min_sp, hmin⟩ :=
      (isCompact_sphere (0 : Cn k) R).exists_isMinOn ⟨R • u₀, hu₀_sp⟩ hcont
    have hζ_min_norm : ‖ζ_min‖ = R := by simpa [Metric.mem_sphere, dist_zero_right] using hζ_min_sp
    set δ := bdist Ω (z₀ + E ζ_min)
    have hδ_pos : 0 < δ :=
      bdist_pos_of_isBounded hn hD.isOpen hb (hall ζ_min hζ_min_norm)
    have hRδ_mem : R + δ ∈ {r : ℝ | 0 < r ∧ ∀ w ∈ V, ‖w‖ < r → z₀ + w ∈ Ω} := by
      refine ⟨by positivity, fun w hw hw_lt => ?_⟩
      obtain ⟨ζ, hζ_eq⟩ : ∃ ζ : Cn k, E ζ = w := by
        have hw_range : w ∈ LinearMap.range E.toLinearMap := hrange ▸ hw
        rcases hw_range with ⟨ζ, rfl⟩
        exact ⟨ζ, rfl⟩
      subst hζ_eq
      have hζ_lt : ‖ζ‖ < R + δ := by rwa [← hE_norm]
      rcases lt_or_ge ‖ζ‖ R with hlt_R | hge_R
      · refine mem_of_lt_planeRadius hw ?_
        rwa [hE_norm]
      · have hζ_pos : 0 < ‖ζ‖ := hR_pos.trans_le hge_R
        let ζ_sp : Cn k := (R / ‖ζ‖) • ζ
        have hζ_sp_norm : ‖ζ_sp‖ = R := by
          dsimp [ζ_sp]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le hζ_pos.le),
            div_mul_cancel₀ R hζ_pos.ne']
        have hζ_sp_mem : ζ_sp ∈ Metric.sphere (0 : Cn k) R := by
          simpa [Metric.mem_sphere, dist_zero_right] using hζ_sp_norm
        have hbd_ge : δ ≤ bdist Ω (z₀ + E ζ_sp) := hmin hζ_sp_mem
        apply ball_bdist_subset_of_isOpen hD.isOpen (hall ζ_sp hζ_sp_norm)
        rw [Metric.mem_ball, dist_eq_norm, add_sub_add_left_eq_sub]
        have hdiff : E ζ - E ζ_sp = E ((1 - R / ‖ζ‖) • ζ) := by
          dsimp [ζ_sp]
          rw [real_smul_eq_complex_smul, real_smul_eq_complex_smul, ← map_sub]
          congr 1
          rw [Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
        have h1_nn : 0 ≤ 1 - R / ‖ζ‖ := sub_nonneg.mpr ((div_le_one hζ_pos).mpr hge_R)
        rw [hdiff, hE_norm, norm_smul, Real.norm_of_nonneg h1_nn]
        have hprod : (1 - R / ‖ζ‖) * ‖ζ‖ = ‖ζ‖ - R := by
          rw [sub_mul, one_mul, div_mul_cancel₀ R hζ_pos.ne']
        linarith
    have hle : R + δ ≤ R :=
      le_csSup (bddAbove_planeRadius_set hb hk1 hE hrange z₀) hRδ_mem
    linarith
  obtain ⟨ζ₀, hζ₀_norm, hζ₀_notMem⟩ := hex_notMem
  let ξ : Cn n := E ζ₀
  have hξ_V : ξ ∈ V := by
    rw [← hrange]
    exact ⟨ζ₀, rfl⟩
  have hξ_norm : ‖ξ‖ = R := by
    dsimp [ξ]
    rw [hE_norm, hζ₀_norm]
  refine ⟨ξ, hξ_V, hξ_norm, ?_, fun hint => hζ₀_notMem (interior_subset hint)⟩
  rw [Metric.mem_closure_iff]
  intro ε hε
  let t : ℝ := max 0 (1 - ε / (2 * R))
  have ht_nn : 0 ≤ t := le_max_left _ _
  have ht_lt : t < 1 := max_lt zero_lt_one (by linarith [div_pos hε (mul_pos two_pos hR_pos)])
  refine ⟨z₀ + (t : ℂ) • ξ, ?_, ?_⟩
  · refine mem_of_lt_planeRadius (V.smul_mem (t : ℂ) hξ_V) ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_nn, hξ_norm]
    exact mul_lt_of_lt_one_left hR_pos ht_lt
  · rw [dist_eq_norm]
    have hsub : (z₀ + ξ) - (z₀ + (t : ℂ) • ξ) = ((1 - t : ℝ) : ℂ) • ξ := by
      rw [add_sub_add_left_eq_sub]
      nth_rw 1 [← one_smul ℂ ξ]
      rw [← sub_smul]
      push_cast
      rfl
    rw [hsub, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.mpr ht_lt.le),
      hξ_norm]
    have h1_le : 1 - t ≤ ε / (2 * R) := by
      have : 1 - ε / (2 * R) ≤ t := le_max_right _ _
      linarith
    calc (1 - t) * R ≤ (ε / (2 * R)) * R := mul_le_mul_of_nonneg_right h1_le hR_pos.le
      _ = ε / 2 := by field_simp [hR_pos.ne']
      _ < ε := half_lt_self hε

/-! ### 2. Boundary graph, tangential support vanishing, and vertical clearance -/

private lemma chart_eq_zero_of_mem_frontier {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {p ν : Cn n} {r_chart : ℝ} {g : Cn n → ℝ} (hg_cont : Continuous g)
    (hchart : ∀ x ∈ Metric.ball p r_chart, x ∈ Ω ↔ (⟪ν, x - p⟫_ℂ).re + g x < 0)
    {x : Cn n} (hx_ball : x ∈ Metric.ball p r_chart) (hx_fr : x ∈ frontier Ω) :
    (⟪ν, x - p⟫_ℂ).re + g x = 0 := by
  have hx_notMem : x ∉ Ω := fun hxΩ => hx_fr.2 (by rwa [hΩ.interior_eq])
  have hge : 0 ≤ (⟪ν, x - p⟫_ℂ).re + g x :=
    not_lt.mp (mt (hchart x hx_ball).mpr hx_notMem)
  by_contra hne
  have hpos : 0 < (⟪ν, x - p⟫_ℂ).re + g x := lt_of_le_of_ne hge (Ne.symm hne)
  have hcont_ρ : Continuous (fun y : Cn n => (⟪ν, y - p⟫_ℂ).re + g y) :=
    (Complex.continuous_re.comp (continuous_const.inner (continuous_id.sub continuous_const))).add
      hg_cont
  have hev : ∀ᶠ y in 𝓝 x, y ∈ Metric.ball p r_chart ∧ 0 < (⟪ν, y - p⟫_ℂ).re + g y :=
    Filter.inter_mem (Metric.isOpen_ball.mem_nhds hx_ball)
      (hcont_ρ.continuousAt.eventually (Ioi_mem_nhds hpos))
  obtain ⟨W, hW_sub, hW_open, hxW⟩ := mem_nhds_iff.mp hev
  obtain ⟨y, hyW, hyΩ⟩ := mem_closure_iff.mp hx_fr.1 W hW_open hxW
  rcases hW_sub hyW with ⟨hy_ball, hy_pos⟩
  exact asymm hy_pos ((hchart y hy_ball).mp hyΩ)

private lemma tangential_vanishing_of_support {n : ℕ} {Ω : Set (Cn n)}
    {p ν : Cn n} (hν_norm : ‖ν‖ = 1) {r_chart : ℝ} (hr_chart : 0 < r_chart)
    {g : Cn n → ℝ} (hg_cd : ContDiff ℝ ∞ g) (hg_p : g p = 0) (hg_df : fderiv ℝ g p = 0)
    (hchart : ∀ x ∈ Metric.ball p r_chart, x ∈ Ω ↔ (⟪ν, x - p⟫_ℂ).re + g x < 0)
    {ℓ : Cn n →L[ℂ] ℂ} (hsupp : IsComplexSupport Ω ℓ (ℓ p)) :
    ℓ ν ≠ 0 ∧ ∀ w : Cn n, ⟪ν, w⟫_ℂ = 0 → ℓ w = 0 := by
  have hfd_g : HasFDerivAt g (0 : Cn n →L[ℝ] ℝ) p := by
    rw [← hg_df]
    exact (hg_cd.differentiable (by simp) p).hasFDerivAt
  have hker : ∀ v : Cn n, ℓ v = 0 → ⟪ν, v⟫_ℂ = 0 := by
    intro v hℓv
    by_contra hzv
    set z : ℂ := ⟪ν, v⟫_ℂ
    let u : Cn n := (-z⁻¹) • v
    have hinner_u : ⟪ν, u⟫_ℂ = -1 := by
      dsimp [u]
      rw [inner_smul_right, neg_mul, inv_mul_cancel₀ hzv]
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, inner_zero_right] at hinner_u
      norm_num at hinner_u
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    set c : ℝ := 1 / (2 * ‖u‖)
    have hc_pos : 0 < c := div_pos zero_lt_one (by positivity)
    have ho : ∀ᶠ x in 𝓝 p, ‖g x - g p - (0 : Cn n →L[ℝ] ℝ) (x - p)‖ ≤ c * ‖x - p‖ :=
      hfd_g.isLittleO.bound hc_pos
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp ho
    let t : ℝ := min (r_chart / (2 * ‖u‖)) (δ / (2 * ‖u‖))
    have ht_pos : 0 < t := lt_min (div_pos hr_chart (by positivity)) (div_pos hδ_pos (by positivity))
    have htu_norm : ‖t • u‖ = t * ‖u‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    have hx_rc : p + t • u ∈ Metric.ball p r_chart := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, htu_norm]
      calc t * ‖u‖ ≤ (r_chart / (2 * ‖u‖)) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) hu_pos.le
        _ = r_chart / 2 := by field_simp [hu_pos.ne']
        _ < r_chart := half_lt_self hr_chart
    have hx_δ : p + t • u ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, htu_norm]
      calc t * ‖u‖ ≤ (δ / (2 * ‖u‖)) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hu_pos.le
        _ = δ / 2 := by field_simp [hu_pos.ne']
        _ < δ := half_lt_self hδ_pos
    have hxo : ‖g (p + t • u) - g p - (0 : Cn n →L[ℝ] ℝ) ((p + t • u) - p)‖ ≤
        c * ‖(p + t • u) - p‖ := hball hx_δ
    rw [hg_p, sub_zero, zero_apply, sub_zero, add_sub_cancel_left, htu_norm,
      Real.norm_eq_abs] at hxo
    have hctu : c * (t * ‖u‖) = t / 2 := by
      dsimp [c]
      field_simp [hu_pos.ne']
    rw [hctu] at hxo
    have hre : (⟪ν, (p + t • u) - p⟫_ℂ).re = -t := by
      rw [add_sub_cancel_left, real_smul_eq_complex_smul, inner_smul_right, hinner_u]
      simp
    have hx_mem : p + t • u ∈ Ω := by
      rw [hchart _ hx_rc, hre]
      linarith [(abs_le.mp hxo).2]
    have hℓx : ℓ (p + t • u) = ℓ p := by
      rw [real_smul_eq_complex_smul, map_add, map_smul]
      dsimp [u]
      rw [map_smul, hℓv]
      simp
    exact hsupp.apply_ne_of_mem hx_mem hℓx
  have hinner_ν : ⟪ν, ν⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hν_norm]
    simp
  have hℓν : ℓ ν ≠ 0 := by
    intro h0
    have := hker ν h0
    rw [hinner_ν] at this
    exact one_ne_zero this
  refine ⟨hℓν, fun w hw => ?_⟩
  let v : Cn n := w - (ℓ w / ℓ ν) • ν
  have hℓv : ℓ v = 0 := by
    dsimp [v]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓν, sub_self]
  have hv_orth : ⟪ν, v⟫_ℂ = 0 := hker v hℓv
  dsimp [v] at hv_orth
  rw [inner_sub_right, inner_smul_right, hw, hinner_ν, mul_one, zero_sub, neg_eq_zero,
    div_eq_zero_iff] at hv_orth
  exact hv_orth.resolve_right hℓν

private lemma collar_log_le_truncDirGaugeDist {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hcs : HasComplexSupports Ω)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p : Cn n} {V : Submodule ℂ (Cn n)} {ℓ : Cn n →L[ℂ] ℂ}
    (hsupp : IsComplexSupport Ω ℓ (ℓ p))
    (hℓν : ℓ (outwardUnitNormal Ω p) ≠ 0)
    (hℓV : ∀ w ∈ V, ℓ w = 0)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {w₁ w₂ : Cn n} (hw₁ : w₁ ∈ V) (hw₂ : w₂ ∈ V)
    (hz₁ : normalCollarPt Ω p r₁ + w₁ ∈ Ω)
    (hz₂ : normalCollarPt Ω p r₂ + w₂ ∈ Ω) :
    |Real.log (r₁ / r₂)| ≤ truncDirGaugeDist Ω k
      (normalCollarPt Ω p r₁ + w₁) (normalCollarPt Ω p r₂ + w₂) := by
  have hℓ_norm_pos : 0 < ‖ℓ (outwardUnitNormal Ω p)‖ := norm_pos_iff.mpr hℓν
  have hval : ∀ {r : ℝ} {w : Cn n}, 0 < r → w ∈ V →
      ‖ℓ (normalCollarPt Ω p r + w) - ℓ p‖ = r * ‖ℓ (outwardUnitNormal Ω p)‖ := by
    intro r w hr hw
    have hdiff : ℓ (normalCollarPt Ω p r + w) - ℓ p = -((r : ℂ) * ℓ (outwardUnitNormal Ω p)) := by
      dsimp [normalCollarPt]
      rw [map_add, map_sub, clm_map_real_smul, hℓV w hw]
      ring
    rw [hdiff, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
  have hlem := lem_2_2_1 Ω hb hD hcs ℓ (ℓ p) hsupp.ne_zero
    (fun _ hu => hsupp.apply_ne_of_mem hu) k hk1 hkn _ hz₁ _ hz₂
  rw [hval hr₁ hw₁, hval hr₂ hw₂, mul_div_mul_right _ _ hℓ_norm_pos.ne'] at hlem
  exact hlem

private lemma exists_lipschitz_closedBall {n : ℕ} {g : Cn n → ℝ} (hg_cd : ContDiff ℝ ∞ g)
    (p : Cn n) (r : ℝ) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ x ∈ Metric.closedBall p r, ∀ y ∈ Metric.closedBall p r,
      |g x - g y| ≤ K₀ * dist x y := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  have hfderiv_cont : ContinuousOn (fun x : Cn n => ‖fderiv ℝ g x‖) (Metric.closedBall p r) :=
    (continuous_norm.comp (hg_cd.continuous_fderiv (by simp))).continuousOn
  obtain ⟨M_g, hM_g⟩ :=
    (isCompact_closedBall p r).exists_bound_of_continuousOn hfderiv_cont
  refine ⟨max M_g 0, le_max_right _ _, fun x hx y hy => ?_⟩
  have hbound : ∀ u ∈ Metric.closedBall p r, ‖fderiv ℝ g u‖ ≤ max M_g 0 := by
    intro u hu
    have h1 := hM_g u hu
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left _ _)
  have hmvt := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun u _ => hg_cd.differentiable (by simp) u) hbound
    (convex_closedBall p r) hy hx
  simpa [Real.norm_eq_abs, dist_eq_norm] using hmvt

private lemma collar_mem_and_bdist_ge {n : ℕ} {Ω : Set (Cn n)}
    (hn : 1 ≤ n) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    {p : Cn n} {r_chart K₀ : ℝ} (hK₀ : 0 ≤ K₀)
    (hν_norm : ‖outwardUnitNormal Ω p‖ = 1)
    {g : Cn n → ℝ}
    (hg_lip : ∀ x ∈ Metric.closedBall p (r_chart / 2), ∀ y ∈ Metric.closedBall p (r_chart / 2),
      |g x - g y| ≤ K₀ * dist x y)
    (hinv : ∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • outwardUnitNormal Ω p) = g x)
    (hchart : ∀ x ∈ Metric.ball p r_chart,
      x ∈ Ω ↔ (⟪outwardUnitNormal Ω p, x - p⟫_ℂ).re + g x < 0)
    {r : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ r_chart / 8)
    {w : Cn n} (hw_orth : ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0)
    (hw_lt : ‖w‖ < r_chart / 8) (hg_le : g (p + w) ≤ r / 2) :
    normalCollarPt Ω p r + w ∈ Ω ∧
      (1 / (2 * (1 + K₀))) * r ≤ bdist Ω (normalCollarPt Ω p r + w) := by
  let ν := outwardUnitNormal Ω p
  set z := normalCollarPt Ω p r + w
  have hz_sub : z - p = w - (r : ℂ) • ν := by
    dsimp [z, normalCollarPt, ν]
    abel
  have hdist_zp : dist z p < r_chart / 4 := by
    rw [dist_eq_norm, hz_sub]
    calc ‖w - (r : ℂ) • ν‖ ≤ ‖w‖ + ‖(r : ℂ) • ν‖ := norm_sub_le _ _
      _ = ‖w‖ + r := by
          rw [norm_ofReal_smul hr_pos.le ν, hν_norm, mul_one]
      _ < r_chart / 8 + r_chart / 8 := add_lt_add_of_lt_of_le hw_lt hr_le
      _ = r_chart / 4 := by ring
  have hz_ball : z ∈ Metric.ball p r_chart :=
    Metric.mem_ball.mpr (hdist_zp.trans (by linarith))
  have hz_cb : z ∈ Metric.closedBall p (r_chart / 2) :=
    Metric.mem_closedBall.mpr (hdist_zp.le.trans (by linarith))
  have hre_z : (⟪ν, z - p⟫_ℂ).re = -r := by
    rw [hz_sub, inner_sub_right, hw_orth, inner_smul_right, inner_self_eq_norm_sq_to_K, hν_norm]
    simp
  have hg_z : g z = g (p + w) := by
    have hshift : z = (p + w) + ((-r : ℝ) : ℂ) • ν := by
      dsimp [z, normalCollarPt, ν]
      simp only [neg_smul]
      abel
    rw [hshift]
    exact hinv (p + w) (-r)
  have hρ_z : (⟪ν, z - p⟫_ℂ).re + g z ≤ -r / 2 := by
    rw [hre_z, hg_z]
    linarith
  have hz_mem : z ∈ Ω := (hchart z hz_ball).mpr (by linarith)
  refine ⟨hz_mem, ?_⟩
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded hn ⟨z, hz_mem⟩ hb
  refine (Metric.le_infDist hfr_ne).mpr fun q hq_fr => ?_
  by_cases hq_half : dist q p < r_chart / 2
  · have hq_ball : q ∈ Metric.ball p r_chart :=
      Metric.mem_ball.mpr (hq_half.trans (by linarith))
    have hq_cb : q ∈ Metric.closedBall p (r_chart / 2) :=
      Metric.mem_closedBall.mpr hq_half.le
    have hq_notMem : q ∉ Ω := fun hqΩ => hq_fr.2 (by rwa [hD.isOpen.interior_eq])
    have hρ_q : 0 ≤ (⟪ν, q - p⟫_ℂ).re + g q :=
      not_lt.mp (mt (hchart q hq_ball).mpr hq_notMem)
    have hdiff_ρ : r / 2 ≤ (⟪ν, q - z⟫_ℂ).re + (g q - g z) := by
      have hre_diff : (⟪ν, q - p⟫_ℂ).re - (⟪ν, z - p⟫_ℂ).re = (⟪ν, q - z⟫_ℂ).re := by
        rw [← Complex.sub_re, ← inner_sub_right]
        have : q - p - (z - p) = q - z := by abel
        rw [this]
      linarith
    have hre_le : (⟪ν, q - z⟫_ℂ).re ≤ dist z q := by
      calc (⟪ν, q - z⟫_ℂ).re ≤ ‖⟪ν, q - z⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖ν‖ * ‖q - z‖ := norm_inner_le_norm _ _
        _ = dist z q := by rw [hν_norm, one_mul, ← dist_eq_norm, dist_comm]
    have hg_diff_le : g q - g z ≤ K₀ * dist z q := by
      calc g q - g z ≤ |g q - g z| := le_abs_self _
        _ ≤ K₀ * dist q z := hg_lip q hq_cb z hz_cb
        _ = K₀ * dist z q := by rw [dist_comm]
    have hlin : r / 2 ≤ (1 + K₀) * dist z q := by
      calc r / 2 ≤ (⟪ν, q - z⟫_ℂ).re + (g q - g z) := hdiff_ρ
        _ ≤ dist z q + K₀ * dist z q := add_le_add hre_le hg_diff_le
        _ = (1 + K₀) * dist z q := by ring
    rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith
  · push Not at hq_half
    have hdist_ge : r_chart / 4 ≤ dist z q := by
      have htri := dist_triangle q z p
      rw [dist_comm q z] at htri
      linarith
    have hc₀_le : 1 / (2 * (1 + K₀)) ≤ (1 / 2 : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) two_pos]
      linarith
    calc (1 / (2 * (1 + K₀))) * r ≤ (1 / 2) * r :=
          mul_le_mul_of_nonneg_right hc₀_le hr_pos.le
      _ ≤ r_chart / 4 := by linarith
      _ ≤ dist z q := hdist_ge

/-! ### 3. Smooth curve upper bounds and horizontal support lower bounds -/

private lemma truncDirGaugeDist_curve_le {n : ℕ} {Ω : Set (Cn n)} {k : ℕ}
    {γ γ' : ℝ → Cn n} {a b M : ℝ} (hM : 0 ≤ M)
    (hderiv : ∀ u : ℝ, HasDerivAt γ (γ' u) u) (hcont : Continuous γ')
    (hmem : ∀ u ∈ Icc a b, γ u ∈ Ω)
    (hspd : ∀ u ∈ Icc a b, truncDirGauge Ω k (γ u) (γ' u) ≤ M)
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    truncDirGaugeDist Ω k (γ s) (γ t) ≤ M * |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [truncDirGaugeDist, integratedDist_symm (fun z _ v => truncDirGauge_neg Ω k z v),
      abs_sub_comm]
    exact this ht hs (le_of_not_ge hst)
  rcases eq_or_lt_of_le hst with rfl | hlt
  · simp [truncDirGaugeDist, integratedDist_self (hmem s hs) (truncDirGauge_zero Ω k (γ s)).le]
  · have hts_pos : 0 < t - s := sub_pos.mpr hlt
    let σ₀ : ℝ → Cn n := fun θ => γ (s + (t - s) * θ)
    let σ₀' : ℝ → Cn n := fun θ => (t - s) • γ' (s + (t - s) * θ)
    have hσ₀_deriv : ∀ θ : ℝ, HasDerivAt σ₀ (σ₀' θ) θ := by
      intro θ
      have haff : HasDerivAt (fun r : ℝ => s + (t - s) * r) (t - s) θ := by
        simpa using ((hasDerivAt_id θ).const_mul (t - s)).const_add s
      exact (hderiv (s + (t - s) * θ)).scomp θ haff
    have haff_cont : Continuous (fun θ : ℝ => s + (t - s) * θ) :=
      continuous_const.add (continuous_const.mul continuous_id')
    have hσ₀'_cont : Continuous σ₀' :=
      (continuous_const : Continuous (fun _ : ℝ => t - s)).smul (hcont.comp haff_cont)
    have hσ₀_cont : Continuous (fun θ : ℝ => ‖σ₀' θ‖) := hσ₀'_cont.norm
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1) hσ₀_cont.continuousOn
    let K : ℝ≥0 := Real.toNNReal (max B 0)
    have hσ₀_lip : LipschitzOnWith K σ₀ (Icc 0 1) := by
      refine Convex.lipschitzOnWith_of_nnnorm_deriv_le
        (fun θ _ => (hσ₀_deriv θ).differentiableAt) (fun θ hθ => ?_) (convex_Icc 0 1)
      rw [← NNReal.coe_le_coe, coe_nnnorm, (hσ₀_deriv θ).deriv,
        Real.coe_toNNReal _ (le_max_right B 0)]
      have h1 := hB θ hθ
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left B 0)
    have hsub_Icc : ∀ θ ∈ Icc (0 : ℝ) 1, s + (t - s) * θ ∈ Icc a b := by
      intro θ hθ
      refine ⟨?_, ?_⟩
      · have : 0 ≤ (t - s) * θ := mul_nonneg hts_pos.le hθ.1
        linarith [hs.1]
      · have : (t - s) * θ ≤ t - s := mul_le_of_le_one_right hts_pos.le hθ.2
        linarith [ht.2]
    have hadm : IsAdmissibleCurve Ω (γ s) (γ t) (fun θ => σ₀ (clampUnit θ)) :=
      isAdmissibleCurve_comp_clampUnit hσ₀_lip (by simp [σ₀]) (by simp [σ₀])
        (fun θ hθ => hmem _ (hsub_Icc θ hθ))
    refine integratedDist_le_of_isAdmissibleCurve hadm
      (mul_nonneg hM (abs_nonneg _)) ?_
    rw [gaugeLength_comp_clampUnit]
    unfold gaugeLength
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hae : ∀ᵐ θ ∂volume.restrict (Ioo (0 : ℝ) 1),
        ENNReal.ofReal (truncDirGauge Ω k (σ₀ θ) (deriv σ₀ θ)) ≤
          ENNReal.ofReal (M * |s - t|) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun θ hθ => ENNReal.ofReal_le_ofReal ?_
      have hu_mem : s + (t - s) * θ ∈ Icc a b := hsub_Icc θ ⟨hθ.1.le, hθ.2.le⟩
      rw [(hσ₀_deriv θ).deriv]
      dsimp [σ₀, σ₀']
      rw [truncDirGauge_real_smul, abs_of_pos hts_pos, abs_sub_comm, abs_of_pos hts_pos,
        mul_comm]
      exact mul_le_mul_of_nonneg_right (hspd _ hu_mem) hts_pos.le
    calc ∫⁻ θ in Ioo (0 : ℝ) 1, ENNReal.ofReal (truncDirGauge Ω k (σ₀ θ) (deriv σ₀ θ))
        ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (M * |s - t|) := lintegral_mono_ae hae
      _ = ENNReal.ofReal (M * |s - t|) := by simp [Real.volume_Ioo]

private lemma horiz_curve_dist_ge {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hcs : HasComplexSupports Ω)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {z₀ ξ : Cn n} {ℓ_max lam : ℝ}
    (hz₀ : z₀ ∈ Ω)
    (hq : z₀ + (lam : ℂ) • ξ ∈ frontier Ω)
    (hlam_le : lam ≤ 1)
    (hmem : ∀ s ∈ Icc 0 ℓ_max, z₀ + ((1 - Real.exp (-s) : ℝ) : ℂ) • ξ ∈ Ω)
    (hlam_gt : ∀ s ∈ Icc 0 ℓ_max, 1 - Real.exp (-s) < lam)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Icc 0 ℓ_max) (hs₂ : s₂ ∈ Icc 0 ℓ_max) :
    |s₁ - s₂| ≤ truncDirGaugeDist Ω k
      (z₀ + ((1 - Real.exp (-s₁) : ℝ) : ℂ) • ξ)
      (z₀ + ((1 - Real.exp (-s₂) : ℝ) : ℂ) • ξ) := by
  wlog hle : s₁ ≤ s₂ generalizing s₁ s₂
  · rw [truncDirGaugeDist, integratedDist_symm (fun z _ v => truncDirGauge_neg Ω k z v),
      abs_sub_comm]
    exact this hs₂ hs₁ (le_of_not_ge hle)
  set q := z₀ + (lam : ℂ) • ξ
  obtain ⟨ℓ, hsupp⟩ := hcs.exists_at hq
  have hℓξ_ne : ℓ ξ ≠ 0 := by
    intro h0
    apply hsupp.apply_ne_of_mem hz₀
    dsimp [q]
    rw [map_add, clm_map_real_smul, h0, mul_zero, add_zero]
  have hℓξ_pos : 0 < ‖ℓ ξ‖ := norm_pos_iff.mpr hℓξ_ne
  let γ : ℝ → Cn n := fun s => z₀ + ((1 - Real.exp (-s) : ℝ) : ℂ) • ξ
  have hnorm_diff : ∀ s ∈ Icc 0 ℓ_max,
      ‖ℓ (γ s) - ℓ q‖ = (lam - (1 - Real.exp (-s))) * ‖ℓ ξ‖ := by
    intro s hs
    have hdiff_pos : 0 < lam - (1 - Real.exp (-s)) := sub_pos.mpr (hlam_gt s hs)
    have hval : ℓ (γ s) - ℓ q = -(((lam - (1 - Real.exp (-s)) : ℝ) : ℂ) * ℓ ξ) := by
      dsimp [γ, q]
      rw [map_add, map_add, clm_map_real_smul, clm_map_real_smul]
      push_cast
      ring
    rw [hval, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg hdiff_pos.le]
  have hlem := lem_2_2_1 Ω hb hD hcs ℓ (ℓ q) hsupp.ne_zero
    (fun _ hu => hsupp.apply_ne_of_mem hu) k hk1 hkn (γ s₁) (hmem s₁ hs₁) (γ s₂) (hmem s₂ hs₂)
  rw [hnorm_diff s₁ hs₁, hnorm_diff s₂ hs₂, mul_div_mul_right _ _ hℓξ_pos.ne'] at hlem
  set u₁ := 1 - Real.exp (-s₁)
  set u₂ := 1 - Real.exp (-s₂)
  have hu_le : u₁ ≤ u₂ := by
    dsimp [u₁, u₂]
    linarith [Real.exp_le_exp.mpr (neg_le_neg hle)]
  have h1_u₂_pos : 0 < 1 - u₂ := by
    dsimp [u₂]
    linarith [Real.exp_pos (-s₂)]
  have hlam_u₂_pos : 0 < lam - u₂ := sub_pos.mpr (hlam_gt s₂ hs₂)
  have hexp_eq : Real.exp (s₂ - s₁) = (1 - u₁) / (1 - u₂) := by
    dsimp [u₁, u₂]
    have h1 : 1 - (1 - Real.exp (-s₁)) = Real.exp (-s₁) := by ring
    have h2 : 1 - (1 - Real.exp (-s₂)) = Real.exp (-s₂) := by ring
    rw [h1, h2, ← Real.exp_sub]
    exact congrArg Real.exp (by ring)
  have hrat_ge : Real.exp (s₂ - s₁) ≤ (lam - u₁) / (lam - u₂) := by
    rw [hexp_eq, div_le_div_iff₀ h1_u₂_pos hlam_u₂_pos]
    have hprod_nn : 0 ≤ (1 - lam) * (u₂ - u₁) :=
      mul_nonneg (sub_nonneg.mpr hlam_le) (sub_nonneg.mpr hu_le)
    have hid : (lam - u₁) * (1 - u₂) - (1 - u₁) * (lam - u₂) = (1 - lam) * (u₂ - u₁) := by ring
    linarith only [hprod_nn, hid]
  have hlog_ge : s₂ - s₁ ≤ Real.log ((lam - u₁) / (lam - u₂)) := by
    calc s₂ - s₁ = Real.log (Real.exp (s₂ - s₁)) := (Real.log_exp _).symm
      _ ≤ Real.log ((lam - u₁) / (lam - u₂)) := Real.log_le_log (Real.exp_pos _) hrat_ge
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  exact (hlog_ge.trans (le_abs_self _)).trans hlem

private lemma isQuasiGeodesicFor_zero_of_bounds {α : Type*} {d : α → α → ℝ} {S : Set α}
    {L : ℝ} (hL : 1 ≤ L) {γ : ℝ → α} {a b : ℝ} (hab : a ≤ b)
    (hmem : ∀ t ∈ Icc a b, γ t ∈ S)
    (hlo : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, |s - t| ≤ d (γ s) (γ t))
    (hhi : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, d (γ s) (γ t) ≤ L * |s - t|) :
    IsQuasiGeodesicFor d S L 0 γ a b := by
  have hL_inv_le : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL
  refine ⟨hab, hL, le_rfl, hmem, fun s hs t ht => ⟨?_, ?_⟩⟩
  · calc L⁻¹ * |s - t| - 0 = L⁻¹ * |s - t| := sub_zero _
      _ ≤ 1 * |s - t| := mul_le_mul_of_nonneg_right hL_inv_le (abs_nonneg _)
      _ = |s - t| := one_mul _
      _ ≤ d (γ s) (γ t) := hlo s hs t ht
  · simpa using hhi s hs t ht

private lemma vertical_side_qg {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hcs : HasComplexSupports Ω)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p : Cn n} (hν_norm : ‖outwardUnitNormal Ω p‖ = 1)
    {V : Submodule ℂ (Cn n)} {ℓ_p : Cn n →L[ℂ] ℂ}
    (hsupp_p : IsComplexSupport Ω ℓ_p (ℓ_p p))
    (hℓ_p_ν : ℓ_p (outwardUnitNormal Ω p) ≠ 0)
    (hℓ_p_V : ∀ w ∈ V, ℓ_p w = 0)
    {r_a L_u c₀ C_star : ℝ} (hr_a_pos : 0 < r_a) (hL_nn : 0 ≤ L_u)
    (hc₀_pos : 0 < c₀) (hC_star_ge1 : 1 ≤ C_star) (hc₀_inv_le : c₀⁻¹ ≤ C_star)
    {w : Cn n} (hw_V : w ∈ V)
    (hclear : ∀ u ∈ Icc 0 L_u,
      normalCollarPt Ω p (r_a * Real.exp (-u)) + w ∈ Ω ∧
      c₀ * (r_a * Real.exp (-u)) ≤ bdist Ω (normalCollarPt Ω p (r_a * Real.exp (-u)) + w)) :
    IsQuasiGeodesicFor (truncDirGaugeDist Ω k) Ω C_star 0
      (fun u => normalCollarPt Ω p (r_a * Real.exp (-u)) + w) 0 L_u := by
  let ν := outwardUnitNormal Ω p
  let γ : ℝ → Cn n := fun u => normalCollarPt Ω p (r_a * Real.exp (-u)) + w
  let vert_vel : ℝ → Cn n := fun u => ((r_a * Real.exp (-u) : ℝ) : ℂ) • ν
  have hderiv : ∀ u : ℝ, HasDerivAt γ (vert_vel u) u := by
    intro u
    have h1 : HasDerivAt (fun x : ℝ => r_a * Real.exp (-x)) (-(r_a * Real.exp (-u))) u := by
      simpa [mul_neg] using ((hasDerivAt_id u).neg.exp).const_mul r_a
    have h2 : HasDerivAt (fun x : ℝ => p - (r_a * Real.exp (-x)) • ν + w)
        ((r_a * Real.exp (-u)) • ν) u := by
      simpa using ((h1.smul_const ν).const_sub p).add_const w
    have heq_fn : γ = fun x : ℝ => p - (r_a * Real.exp (-x)) • ν + w :=
      funext fun x => congrArg (· + w)
        (congrArg (p - ·) (real_smul_eq_complex_smul _ _).symm)
    have heq_vel : vert_vel u = (r_a * Real.exp (-u)) • ν :=
      (real_smul_eq_complex_smul _ _).symm
    rw [heq_fn, heq_vel]
    exact h2
  have hvert_cont : Continuous vert_vel := by
    have heq : vert_vel = fun u : ℝ => (r_a * Real.exp (-u)) • ν :=
      funext fun u => (real_smul_eq_complex_smul _ _).symm
    rw [heq]
    exact (continuous_const.mul (Real.continuous_exp.comp continuous_neg)).smul continuous_const
  refine isQuasiGeodesicFor_zero_of_bounds hC_star_ge1 hL_nn
    (fun u hu => (hclear u hu).1) (fun u₁ hu₁ u₂ hu₂ => ?_) (fun u₁ hu₁ u₂ hu₂ => ?_)
  · have h1 := collar_log_le_truncDirGaugeDist hb hD hcs hk1 hkn hsupp_p hℓ_p_ν hℓ_p_V
      (mul_pos hr_a_pos (Real.exp_pos (-u₁))) (mul_pos hr_a_pos (Real.exp_pos (-u₂)))
      hw_V hw_V (hclear u₁ hu₁).1 (hclear u₂ hu₂).1
    have hrat : (r_a * Real.exp (-u₁)) / (r_a * Real.exp (-u₂)) = Real.exp (u₂ - u₁) := by
      rw [mul_div_mul_left _ _ hr_a_pos.ne', ← Real.exp_sub]
      exact congrArg Real.exp (by ring)
    rw [hrat, Real.log_exp, abs_sub_comm] at h1
    exact h1
  · refine truncDirGaugeDist_curve_le (zero_le_one.trans hC_star_ge1) hderiv hvert_cont
      (fun u hu => (hclear u hu).1) (fun u hu => ?_) hu₁ hu₂
    set r := r_a * Real.exp (-u)
    have hr_pos : 0 < r := mul_pos hr_a_pos (Real.exp_pos (-u))
    have hvel_norm : ‖vert_vel u‖ = r := by
      rw [show vert_vel u = (r : ℂ) • ν from rfl, norm_ofReal_smul hr_pos.le ν, hν_norm, mul_one]
    calc truncDirGauge Ω k (γ u) (vert_vel u)
        ≤ ‖vert_vel u‖ / bdist Ω (γ u) :=
          truncDirGauge_le_div_bdist hD.isOpen hb hk1 hkn (hclear u hu).1 _
      _ ≤ r / (c₀ * r) := by
          rw [hvel_norm]
          exact div_le_div_of_nonneg_left hr_pos.le (mul_pos hc₀_pos hr_pos) (hclear u hu).2
      _ = c₀⁻¹ := by field_simp [hc₀_pos.ne', hr_pos.ne']
      _ ≤ C_star := hc₀_inv_le

private lemma hasDerivAt_horiz_curve {n : ℕ} (z₀ ξ : Cn n) (s : ℝ) :
    HasDerivAt (fun t : ℝ => z₀ + ((1 - Real.exp (-t) : ℝ) : ℂ) • ξ)
      (((Real.exp (-s) : ℝ) : ℂ) • ξ) s := by
  have h1 : HasDerivAt (fun t : ℝ => 1 - Real.exp (-t)) (Real.exp (-s)) s := by
    simpa using ((hasDerivAt_id s).neg.exp).const_sub 1
  have h2 : HasDerivAt (fun t : ℝ => z₀ + (1 - Real.exp (-t)) • ξ) (Real.exp (-s) • ξ) s :=
    (h1.smul_const ξ).const_add z₀
  have heq_fn : (fun t : ℝ => z₀ + ((1 - Real.exp (-t) : ℝ) : ℂ) • ξ) =
      fun t : ℝ => z₀ + (1 - Real.exp (-t)) • ξ :=
    funext fun t => congrArg (z₀ + ·) (real_smul_eq_complex_smul _ _).symm
  have heq_vel : ((Real.exp (-s) : ℝ) : ℂ) • ξ = Real.exp (-s) • ξ :=
    (real_smul_eq_complex_smul _ _).symm
  rw [heq_fn, heq_vel]
  exact h2

private lemma continuous_horiz_vel {n : ℕ} (ξ : Cn n) :
    Continuous (fun s : ℝ => ((Real.exp (-s) : ℝ) : ℂ) • ξ) := by
  have heq : (fun s : ℝ => ((Real.exp (-s) : ℝ) : ℂ) • ξ) =
      fun s : ℝ => Real.exp (-s) • ξ :=
    funext fun s => (real_smul_eq_complex_smul _ _).symm
  rw [heq]
  exact (Real.continuous_exp.comp continuous_neg).smul continuous_const

private lemma horizontal_top_qg_and_lo {n k : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hcs : HasComplexSupports Ω)
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {V : Submodule ℂ (Cn n)} (hfin_V : Module.finrank ℂ V = k)
    {E : Cn k →L[ℂ] Cn n} (hE : Isometry E) (hrange : LinearMap.range E.toLinearMap = V)
    {z_a ξ : Cn n} (hz_a : z_a ∈ Ω) (hξ_V : ξ ∈ V)
    (hR_pos : 0 < planeRadius Ω z_a V) (hξ_norm : ‖ξ‖ = planeRadius Ω z_a V)
    (hq_a_fr : z_a + ξ ∈ frontier Ω)
    {C_star ℓ_j : ℝ} (hC_star_ge1 : 1 ≤ C_star) (hℓ_j_pos : 0 < ℓ_j) :
    let Γ₀ : ℝ → Cn n := fun s => z_a + ((1 - Real.exp (-s) : ℝ) : ℂ) • ξ
    (∀ s ∈ Icc 0 ℓ_j, Γ₀ s ∈ Ω) ∧
    (∀ s₁ ∈ Icc 0 ℓ_j, ∀ s₂ ∈ Icc 0 ℓ_j,
      |s₁ - s₂| ≤ truncDirGaugeDist Ω k (Γ₀ s₁) (Γ₀ s₂)) ∧
    IsQuasiGeodesicFor (truncDirGaugeDist Ω k) Ω C_star 0 Γ₀ 0 ℓ_j := by
  intro Γ₀
  set R := planeRadius Ω z_a V
  have hΓ₀_slice : ∀ s ∈ Icc (0 : ℝ) ℓ_j,
      Γ₀ s ∈ Ω ∧ Real.exp (-s) * R ≤ planeRadius Ω (Γ₀ s) V := by
    intro s hs
    have hexp_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs.1])
    have hw_norm : ‖((1 - Real.exp (-s) : ℝ) : ℂ) • ξ‖ = (1 - Real.exp (-s)) * R := by
      rw [norm_ofReal_smul (sub_nonneg.mpr hexp_le1) ξ, hξ_norm]
    have hw_lt : ‖((1 - Real.exp (-s) : ℝ) : ℂ) • ξ‖ < R := by
      rw [hw_norm]
      have : 1 - Real.exp (-s) < 1 := by linarith only [Real.exp_pos (-s)]
      exact mul_lt_of_lt_one_left hR_pos this
    obtain ⟨hmem, hrad⟩ := sub_norm_le_planeRadius_add hb hk1 hE hrange
      (V.smul_mem _ hξ_V) (le_rfl : R ≤ planeRadius Ω z_a V) hw_lt
    refine ⟨hmem, ?_⟩
    rw [hw_norm] at hrad
    have heq_r : R - (1 - Real.exp (-s)) * R = Real.exp (-s) * R := by ring
    rwa [heq_r] at hrad
  have hΓ₀_lo : ∀ s₁ ∈ Icc (0 : ℝ) ℓ_j, ∀ s₂ ∈ Icc (0 : ℝ) ℓ_j,
      |s₁ - s₂| ≤ truncDirGaugeDist Ω k (Γ₀ s₁) (Γ₀ s₂) := by
    have hq_a_1 : z_a + ((1 : ℝ) : ℂ) • ξ ∈ frontier Ω := by simpa using hq_a_fr
    exact fun s₁ hs₁ s₂ hs₂ => horiz_curve_dist_ge hb hD hcs hk1 hkn hz_a hq_a_1 le_rfl
      (fun s hs => (hΓ₀_slice s hs).1)
      (fun s _ => by linarith only [Real.exp_pos (-s)]) hs₁ hs₂
  refine ⟨fun s hs => (hΓ₀_slice s hs).1, hΓ₀_lo, ?_⟩
  refine isQuasiGeodesicFor_zero_of_bounds hC_star_ge1 hℓ_j_pos.le
    (fun s hs => (hΓ₀_slice s hs).1) hΓ₀_lo ?_
  refine fun s₁ hs₁ s₂ hs₂ => truncDirGaugeDist_curve_le (zero_le_one.trans hC_star_ge1)
    (hasDerivAt_horiz_curve z_a ξ) (continuous_horiz_vel ξ)
    (fun s hs => (hΓ₀_slice s hs).1) (fun s hs => ?_) hs₁ hs₂
  have hr₀_pos : 0 < Real.exp (-s) * R := mul_pos (Real.exp_pos (-s)) hR_pos
  have hvel_norm : ‖((Real.exp (-s) : ℝ) : ℂ) • ξ‖ = Real.exp (-s) * R := by
    rw [norm_ofReal_smul (Real.exp_pos (-s)).le ξ, hξ_norm]
  calc truncDirGauge Ω k (Γ₀ s) (((Real.exp (-s) : ℝ) : ℂ) • ξ)
      ≤ ‖((Real.exp (-s) : ℝ) : ℂ) • ξ‖ / (Real.exp (-s) * R) :=
        truncDirGauge_le_div_planeRadius hD.isOpen hb hfin_V (hΓ₀_slice s hs).1
          (V.smul_mem _ hξ_V) hr₀_pos (hΓ₀_slice s hs).2
    _ = 1 := by rw [hvel_norm, div_self hr₀_pos.ne']
    _ ≤ C_star := hC_star_ge1

private lemma horizontal_bot_qg {n k : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hcs : HasComplexSupports Ω)
    (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {V : Submodule ℂ (Cn n)} (hfin_V : Module.finrank ℂ V = k)
    {E : Cn k →L[ℂ] Cn n} (hE : Isometry E) (hrange : LinearMap.range E.toLinearMap = V)
    {z_c ξ : Cn n} (hz_c : z_c ∈ Ω) (hξ_V : ξ ∈ V)
    {R : ℝ} (hR_pos : 0 < R) (hξ_norm : ‖ξ‖ = R)
    {η ℓ_j C_star : ℝ} (hℓ_j_pos : 0 < ℓ_j)
    (hexp_neg_ℓ_j : Real.exp (-ℓ_j) = 2 * η)
    (hτ_c_ge : (1 - η) * R ≤ planeRadius Ω z_c V)
    (hzc_ξ_notMem : z_c + ξ ∉ Ω)
    (hC_star_ge2 : 2 ≤ C_star) :
    let Γ₁ : ℝ → Cn n := fun s => z_c + ((1 - Real.exp (-s) : ℝ) : ℂ) • ξ
    (∀ s ∈ Icc 0 ℓ_j, Γ₁ s ∈ Ω) ∧
    IsQuasiGeodesicFor (truncDirGaugeDist Ω k) Ω C_star 0 Γ₁ 0 ℓ_j := by
  intro Γ₁
  have hη_pos : 0 < η := by
    have : 0 < 2 * η := hexp_neg_ℓ_j ▸ Real.exp_pos (-ℓ_j)
    linarith only [this]
  have hΓ₁_slice : ∀ s ∈ Icc (0 : ℝ) ℓ_j,
      Γ₁ s ∈ Ω ∧ (1 / 2) * (Real.exp (-s) * R) ≤ planeRadius Ω (Γ₁ s) V := by
    intro s hs
    have hexp_le1 : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hs.1])
    have hexp_ge_2η : 2 * η ≤ Real.exp (-s) := by
      rw [← hexp_neg_ℓ_j]
      exact Real.exp_le_exp.mpr (neg_le_neg hs.2)
    have hw_norm : ‖((1 - Real.exp (-s) : ℝ) : ℂ) • ξ‖ = (1 - Real.exp (-s)) * R := by
      rw [norm_ofReal_smul (sub_nonneg.mpr hexp_le1) ξ, hξ_norm]
    have hw_lt : ‖((1 - Real.exp (-s) : ℝ) : ℂ) • ξ‖ < (1 - η) * R := by
      rw [hw_norm]
      exact mul_lt_mul_of_pos_right (by linarith only [hexp_ge_2η, hη_pos]) hR_pos
    obtain ⟨hmem, hrad⟩ := sub_norm_le_planeRadius_add hb hk1 hE hrange
      (V.smul_mem _ hξ_V) hτ_c_ge hw_lt
    refine ⟨hmem, ?_⟩
    rw [hw_norm, ← sub_mul] at hrad
    have hrem : (1 / 2) * (Real.exp (-s) * R) ≤ ((1 - η) - (1 - Real.exp (-s))) * R := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hexp_ge_2η]) hR_pos.le
    exact hrem.trans hrad
  obtain ⟨lam_b, hlam_b_Icc, hlam_b_fr_seg⟩ := exists_mem_frontier_segment hz_c hzc_ξ_notMem
  have hseg_eq : (1 - lam_b) • z_c + lam_b • (z_c + ξ) = z_c + (lam_b : ℂ) • ξ := by
    rw [sub_smul, one_smul, smul_add, ← real_smul_eq_complex_smul]
    abel
  rw [hseg_eq] at hlam_b_fr_seg
  have hlam_b_ge : 1 - η ≤ lam_b := by
    by_contra hlt
    push Not at hlt
    have hw_lt : ‖(lam_b : ℂ) • ξ‖ < planeRadius Ω z_c V := by
      rw [norm_ofReal_smul hlam_b_Icc.1 ξ, hξ_norm]
      exact (mul_lt_mul_of_pos_right hlt hR_pos).trans_le hτ_c_ge
    have hmem := mem_of_lt_planeRadius (V.smul_mem _ hξ_V) hw_lt
    exact hlam_b_fr_seg.2 (by rwa [hD.isOpen.interior_eq])
  have hΓ₁_lo : ∀ s₁ ∈ Icc (0 : ℝ) ℓ_j, ∀ s₂ ∈ Icc (0 : ℝ) ℓ_j,
      |s₁ - s₂| ≤ truncDirGaugeDist Ω k (Γ₁ s₁) (Γ₁ s₂) := by
    refine fun s₁ hs₁ s₂ hs₂ => horiz_curve_dist_ge hb hD hcs hk1 hkn hz_c hlam_b_fr_seg
      hlam_b_Icc.2 (fun s hs => (hΓ₁_slice s hs).1) (fun s hs => ?_) hs₁ hs₂
    have hexp_ge_2η : 2 * η ≤ Real.exp (-s) := by
      rw [← hexp_neg_ℓ_j]
      exact Real.exp_le_exp.mpr (neg_le_neg hs.2)
    linarith only [hlam_b_ge, hexp_ge_2η, hη_pos]
  have hC_star_ge1 : 1 ≤ C_star := by linarith only [hC_star_ge2]
  refine ⟨fun s hs => (hΓ₁_slice s hs).1, ?_⟩
  refine isQuasiGeodesicFor_zero_of_bounds hC_star_ge1 hℓ_j_pos.le
    (fun s hs => (hΓ₁_slice s hs).1) hΓ₁_lo ?_
  refine fun s₁ hs₁ s₂ hs₂ => truncDirGaugeDist_curve_le (zero_le_one.trans hC_star_ge1)
    (hasDerivAt_horiz_curve z_c ξ) (continuous_horiz_vel ξ)
    (fun s hs => (hΓ₁_slice s hs).1) (fun s hs => ?_) hs₁ hs₂
  have hr₀_pos : 0 < (1 / 2) * (Real.exp (-s) * R) :=
    mul_pos (by norm_num) (mul_pos (Real.exp_pos (-s)) hR_pos)
  have hvel_norm : ‖((Real.exp (-s) : ℝ) : ℂ) • ξ‖ = Real.exp (-s) * R := by
    rw [norm_ofReal_smul (Real.exp_pos (-s)).le ξ, hξ_norm]
  calc truncDirGauge Ω k (Γ₁ s) (((Real.exp (-s) : ℝ) : ℂ) • ξ)
      ≤ ‖((Real.exp (-s) : ℝ) : ℂ) • ξ‖ / ((1 / 2) * (Real.exp (-s) * R)) :=
        truncDirGauge_le_div_planeRadius hD.isOpen hb hfin_V (hΓ₁_slice s hs).1
          (V.smul_mem _ hξ_V) hr₀_pos (hΓ₁_slice s hs).2
    _ = 2 := by
        rw [hvel_norm]
        have hne : Real.exp (-s) * R ≠ 0 := (mul_pos (Real.exp_pos (-s)) hR_pos).ne'
        field_simp [hne]
    _ ≤ C_star := hC_star_ge2

end Aux

/-- [prop:infinite-not-gh] **Proposition 4.8.** Let `Ω ⋐ ℂⁿ` be a bounded domain with `C^∞`
boundary (`HasSmoothBoundary Ω`) satisfying `HasComplexSupports Ω`, and let `1 ≤ k ≤ n`. If
`maxPlaneType Ω k = ⊤`, then `(Ω, truncDirGaugeDist Ω k)` is not Gromov hyperbolic. -/
theorem prop_4_8 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k = ⊤) :
    ¬ IsGromovHyperbolicFor (truncDirGaugeDist Ω k) Ω := by
  intro hG
  have hn : 1 ≤ n := hk1.trans hkn
  set d := truncDirGaugeDist Ω k
  have hm_d : IsMetricOn d Ω := (lem_2_4_1 Ω hb hD hcs k hk1 hkn).2.1
  -- Step 1: Infinite-contact slice & graph from Lemma 4.6, plus `‖ν‖ = 1`.
  obtain ⟨r₀_sd, hr₀_sd, -, hgrad_norm, -, -⟩ :=
    Cited.signedDist_contDiff hn (⊤ : ℕ∞) le_top Ω hb hD (hs.hasCkBoundary_enat ⊤)
  obtain ⟨p, V, E, g, r_chart, rstar, hp, hfin_V, hV_orth, hE, hrange,
    hrstar_pos, hrstar_lt_chart, hg_cd, hg_p, hg_df, hg_inv, hchart,
    -, -, -, hpos, hmono, htend, hflat⟩ :=
    lem_4_6 Ω hb hD hs hcs k hk1 hkn hM
  have hr_chart_pos : 0 < r_chart := hrstar_pos.trans hrstar_lt_chart
  let ν : Cn n := outwardUnitNormal Ω p
  have hν_norm : ‖ν‖ = 1 := hgrad_norm p (frontier_subset_tubularNbhd hr₀_sd hp)
  -- Step 2: Tangential vanishing of the complex support `ℓ_p` at `p`.
  obtain ⟨ℓ_p, hsupp_p⟩ := hcs.exists_at hp
  obtain ⟨hℓ_p_ν, hℓ_p_orth⟩ :=
    tangential_vanishing_of_support hν_norm hr_chart_pos hg_cd hg_p hg_df hchart hsupp_p
  have hℓ_p_V : ∀ w ∈ V, ℓ_p w = 0 := fun w hw => hℓ_p_orth w (hV_orth w hw)
  -- Step 3: Lipschitz bound on `g` on `closedBall p (r_chart / 2)` and vertical clearance `c₀ > 0`.
  obtain ⟨K₀, hK₀_nn, hg_lip⟩ := exists_lipschitz_closedBall hg_cd p (r_chart / 2)
  let c₀ : ℝ := 1 / (2 * (1 + K₀))
  have hc₀_pos : 0 < c₀ := by positivity
  -- Step 4: Uniform quasi-geodesic constant `C_star`, scale `j`, and slow-expansion interval.
  let C_star : ℝ := max 2 c₀⁻¹
  have hC_star_ge2 : 2 ≤ C_star := le_max_left _ _
  have hC_star_ge1 : 1 ≤ C_star := by linarith only [hC_star_ge2]
  have hc₀_inv_le : c₀⁻¹ ≤ C_star := le_max_right _ _
  obtain ⟨D₀, -, hquad_thin⟩ :=
    Cited.wangZimmer_quadrilaterals Ω d hG C_star 0 hC_star_ge1 le_rfl
  obtain ⟨j, hj_gt⟩ := exists_nat_gt
    (max 4 (max (D₀ + 1) ((D₀ + 1) * (2 * (C_star + 1)) + 2)))
  have hj_gt4 : (4 : ℝ) < (j : ℝ) := (le_max_left _ _).trans_lt hj_gt
  have hj_gt_D₀ : D₀ + 1 < (j : ℝ) :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hj_gt
  have hj_gt_width : (D₀ + 1) * (2 * (C_star + 1)) + 2 < (j : ℝ) :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hj_gt
  have hj_pos : (0 : ℝ) < (j : ℝ) := by linarith only [hj_gt4]
  let η : ℝ := Real.exp (-(j : ℝ))
  have hη_pos : 0 < η := Real.exp_pos _
  have hη_lt_quarter : η < 1 / 4 := by
    have hexp_ge : 5 < Real.exp (j : ℝ) := by
      have h1 := Real.add_one_le_exp (j : ℝ)
      linarith only [h1, hj_gt4]
    dsimp [η]
    rw [Real.exp_neg]
    calc (Real.exp (j : ℝ))⁻¹ < 5⁻¹ := inv_strictAnti₀ (by norm_num) hexp_ge
      _ < 1 / 4 := by norm_num
  have hη_lt1 : η < 1 := by linarith only [hη_lt_quarter]
  let c : ℝ := 1 - 2 * η
  have hc_pos : 0 < c := by dsimp [c]; linarith only [hη_lt_quarter]
  have hc_lt : c < 1 - η := by dsimp [c]; linarith only [hη_pos]
  have hlog2_le1 : Real.log 2 ≤ 1 := by
    have h2_le : (2 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log zero_lt_two h2_le
      _ = 1 := Real.log_exp 1
  let ℓ_j : ℝ := (j : ℝ) - Real.log 2
  have hℓ_j_pos : 0 < ℓ_j := by dsimp [ℓ_j]; linarith only [hj_gt4, hlog2_le1]
  have hℓ_j_width : D₀ < ℓ_j / (2 * (C_star + 1)) := by
    have hden_pos : 0 < 2 * (C_star + 1) := by linarith only [hC_star_ge1]
    rw [lt_div_iff₀ hden_pos]
    have h1 : (D₀ + 1) * (2 * (C_star + 1)) < ℓ_j := by
      dsimp [ℓ_j]
      linarith only [hj_gt_width, hlog2_le1]
    rw [add_mul, one_mul] at h1
    linarith only [hden_pos, h1]
  have hexp_neg_ℓ_j : Real.exp (-ℓ_j) = 2 * η := by
    dsimp [ℓ_j, η]
    have hsub : -((j : ℝ) - Real.log 2) = Real.log 2 + (-(j : ℝ)) := by ring
    rw [hsub, Real.exp_add, Real.exp_log zero_lt_two]
  have hone_sub_exp_ℓ_j : 1 - Real.exp (-ℓ_j) = c := by
    rw [hexp_neg_ℓ_j]
  -- Pick `T > 0` deep enough in the boundary chart and apply Lemma 4.7.
  obtain ⟨η_rad, hη_rad_pos, hη_rad_bd⟩ := htend (r_chart / 8) (by positivity)
  let T : ℝ := max 1 (max (Real.log (8 * rstar / r_chart)) (Real.log (rstar / η_rad) + 1))
  have hT_pos : 0 < T := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨a, ha_ge_T, hslow⟩ :=
    lem_4_7 Ω p V rstar hrstar_pos hpos hmono htend hflat
      (2 * (j : ℝ)) η T (by positivity) hη_pos hη_lt1 hT_pos
  have ha_pos : 0 < a := hT_pos.trans_le ha_ge_T
  let r_a : ℝ := rstar * Real.exp (-a)
  let r_c : ℝ := r_a * Real.exp (-(j : ℝ))
  let r_b : ℝ := r_a * Real.exp (-2 * (j : ℝ))
  have hr_a_pos : 0 < r_a := mul_pos hrstar_pos (Real.exp_pos _)
  have hr_c_pos : 0 < r_c := mul_pos hr_a_pos (Real.exp_pos _)
  have hr_b_pos : 0 < r_b := mul_pos hr_a_pos (Real.exp_pos _)
  have hr_a_le_rstar : r_a ≤ rstar :=
    mul_le_of_le_one_right hrstar_pos.le (Real.exp_le_one_iff.mpr (by linarith only [ha_pos]))
  have hr_c_lt_a : r_c < r_a :=
    mul_lt_of_lt_one_right hr_a_pos (Real.exp_lt_one_iff.mpr (by linarith only [hj_pos]))
  have hr_b_le_c : r_b ≤ r_c :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hj_pos])) hr_a_pos.le
  have hr_c_le_rstar : r_c ≤ rstar := hr_c_lt_a.le.trans hr_a_le_rstar
  have hr_b_le_rstar : r_b ≤ rstar := hr_b_le_c.trans hr_c_le_rstar
  have hr_b_eq : rstar * Real.exp (-(a + 2 * (j : ℝ))) = r_b := by
    dsimp [r_b, r_a]
    rw [mul_assoc, ← Real.exp_add]
    exact congrArg (rstar * Real.exp ·) (by ring)
  rw [hr_b_eq] at hslow
  have hr_a_le_eighth : r_a ≤ r_chart / 8 := by
    have hlog_le : Real.log (8 * rstar / r_chart) ≤ a :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans ha_ge_T
    have hexp_ge : 8 * rstar / r_chart ≤ Real.exp a := by
      calc 8 * rstar / r_chart = Real.exp (Real.log (8 * rstar / r_chart)) :=
            (Real.exp_log (by positivity)).symm
        _ ≤ Real.exp a := Real.exp_le_exp.mpr hlog_le
    have h1 : 8 * rstar ≤ Real.exp a * r_chart := (div_le_iff₀ hr_chart_pos).mp hexp_ge
    dsimp [r_a]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos a) (by norm_num)]
    linarith only [h1]
  have hr_a_lt_η_rad : r_a < η_rad := by
    have hlog_lt : Real.log (rstar / η_rad) < a := by
      have h1 : Real.log (rstar / η_rad) + 1 ≤ a :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans ha_ge_T
      linarith only [h1]
    have hexp_gt : rstar / η_rad < Real.exp a := by
      calc rstar / η_rad = Real.exp (Real.log (rstar / η_rad)) :=
            (Real.exp_log (by positivity)).symm
        _ < Real.exp a := Real.exp_lt_exp.mpr hlog_lt
    have h1 : rstar < Real.exp a * η_rad := (div_lt_iff₀ hη_rad_pos).mp hexp_gt
    dsimp [r_a]
    rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos a)]
    linarith only [h1]
  set z_a := normalCollarPt Ω p r_a
  set z_c := normalCollarPt Ω p r_c
  set z_b := normalCollarPt Ω p r_b
  set R := planeRadius Ω z_a V
  have hR_pos : 0 < R := hpos r_a hr_a_pos hr_a_le_rstar
  have hR_lt_eighth : R < r_chart / 8 := hη_rad_bd r_a hr_a_pos hr_a_lt_η_rad
  have hτ_c_ge : (1 - η) * R ≤ planeRadius Ω z_c V :=
    hslow.trans (hmono ⟨hr_b_pos, hr_b_le_rstar⟩ ⟨hr_c_pos, hr_c_le_rstar⟩ hr_b_le_c)
  -- Find maximizing frontier point `q_a = z_a + ξ ∈ frontier Ω` with `ξ ∈ V`, `‖ξ‖ = R`.
  obtain ⟨ξ, hξ_V, hξ_norm, hq_a_fr⟩ :=
    exists_slice_frontier_pt hb hD hk1 hkn hE hrange hR_pos
  have hξ_orth : ⟪ν, ξ⟫_ℂ = 0 := hV_orth ξ hξ_V
  have hg_pξ : g (p + ξ) = r_a := by
    have hq_a_ball : z_a + ξ ∈ Metric.ball p r_chart := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z_a + ξ - p = ξ - (r_a : ℂ) • ν := by dsimp [z_a, normalCollarPt]; abel
      rw [hsub]
      calc ‖ξ - (r_a : ℂ) • ν‖ ≤ ‖ξ‖ + ‖(r_a : ℂ) • ν‖ := norm_sub_le _ _
        _ = R + r_a := by
            rw [hξ_norm, norm_ofReal_smul hr_a_pos.le ν, hν_norm, mul_one]
        _ < r_chart / 8 + r_chart / 8 := add_lt_add_of_lt_of_le hR_lt_eighth hr_a_le_eighth
        _ < r_chart := by linarith only [hr_chart_pos]
    have h0 := chart_eq_zero_of_mem_frontier hD.isOpen hg_cd.continuous hchart hq_a_ball hq_a_fr
    have hre : (⟪ν, z_a + ξ - p⟫_ℂ).re = -r_a := by
      have hsub : z_a + ξ - p = ξ - (r_a : ℂ) • ν := by dsimp [z_a, normalCollarPt]; abel
      rw [hsub, inner_sub_right, hξ_orth, inner_smul_right, inner_self_eq_norm_sq_to_K, hν_norm]
      simp
    have hg_eq : g (z_a + ξ) = g (p + ξ) := by
      have hshift : z_a + ξ = (p + ξ) + ((-r_a : ℝ) : ℂ) • ν := by
        dsimp [z_a, normalCollarPt]
        simp only [neg_smul]
        abel
      rw [hshift]
      exact hg_inv (p + ξ) (-r_a)
    linarith only [h0, hre, hg_eq]
  -- Graph bound `g (p + (c : ℂ) • ξ) < r_b` from slow expansion at depth `r_b`.
  let w_c : Cn n := (c : ℂ) • ξ
  have hw_c_V : w_c ∈ V := V.smul_mem (c : ℂ) hξ_V
  have hw_c_orth : ⟪ν, w_c⟫_ℂ = 0 := hV_orth w_c hw_c_V
  have hw_c_norm : ‖w_c‖ = c * R := by
    rw [show w_c = (c : ℂ) • ξ from rfl, norm_ofReal_smul hc_pos.le ξ, hξ_norm]
  have hw_c_lt_eighth : ‖w_c‖ < r_chart / 8 := by
    rw [hw_c_norm]
    calc c * R < (1 - η) * R := mul_lt_mul_of_pos_right hc_lt hR_pos
      _ < 1 * R := mul_lt_mul_of_pos_right (by linarith only [hη_pos]) hR_pos
      _ = R := one_mul R
      _ < r_chart / 8 := hR_lt_eighth
  have hg_wc_lt_rb : g (p + w_c) < r_b := by
    have hw_c_lt_τb : ‖w_c‖ < planeRadius Ω z_b V := by
      rw [hw_c_norm]
      exact (mul_lt_mul_of_pos_right hc_lt hR_pos).trans_le hslow
    have hzb_wc_mem : z_b + w_c ∈ Ω := mem_of_lt_planeRadius hw_c_V hw_c_lt_τb
    have hzb_wc_ball : z_b + w_c ∈ Metric.ball p r_chart := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z_b + w_c - p = w_c - (r_b : ℂ) • ν := by dsimp [z_b, normalCollarPt]; abel
      rw [hsub]
      have hr_b_le_eighth : r_b ≤ r_chart / 8 :=
        (hr_b_le_c.trans hr_c_lt_a.le).trans hr_a_le_eighth
      calc ‖w_c - (r_b : ℂ) • ν‖ ≤ ‖w_c‖ + ‖(r_b : ℂ) • ν‖ := norm_sub_le _ _
        _ = ‖w_c‖ + r_b := by
            rw [norm_ofReal_smul hr_b_pos.le ν, hν_norm, mul_one]
        _ < r_chart / 8 + r_chart / 8 := add_lt_add_of_lt_of_le hw_c_lt_eighth hr_b_le_eighth
        _ < r_chart := by linarith only [hr_chart_pos]
    have hlt0 := (hchart (z_b + w_c) hzb_wc_ball).mp hzb_wc_mem
    have hre : (⟪ν, z_b + w_c - p⟫_ℂ).re = -r_b := by
      have hsub : z_b + w_c - p = w_c - (r_b : ℂ) • ν := by dsimp [z_b, normalCollarPt]; abel
      rw [hsub, inner_sub_right, hw_c_orth, inner_smul_right, inner_self_eq_norm_sq_to_K, hν_norm]
      simp
    have hg_eq : g (z_b + w_c) = g (p + w_c) := by
      have hshift : z_b + w_c = (p + w_c) + ((-r_b : ℝ) : ℂ) • ν := by
        dsimp [z_b, normalCollarPt]
        simp only [neg_smul]
        abel
      rw [hshift]
      exact hg_inv (p + w_c) (-r_b)
    linarith only [hlt0, hre, hg_eq]
  -- Vertical sides `A` and `B` on `[0, j]`.
  let A : ℝ → Cn n := fun u => normalCollarPt Ω p (r_a * Real.exp (-u))
  let B : ℝ → Cn n := fun u => normalCollarPt Ω p (r_a * Real.exp (-u)) + w_c
  have hAB_clear : ∀ u ∈ Icc (0 : ℝ) (j : ℝ),
      (A u ∈ Ω ∧ c₀ * (r_a * Real.exp (-u)) ≤ bdist Ω (A u)) ∧
      (B u ∈ Ω ∧ c₀ * (r_a * Real.exp (-u)) ≤ bdist Ω (B u)) := by
    intro u hu
    set r := r_a * Real.exp (-u)
    have hr_pos : 0 < r := mul_pos hr_a_pos (Real.exp_pos (-u))
    have hr_le_a : r ≤ r_a :=
      mul_le_of_le_one_right hr_a_pos.le (Real.exp_le_one_iff.mpr (by linarith only [hu.1]))
    have hr_le_eighth : r ≤ r_chart / 8 := hr_le_a.trans hr_a_le_eighth
    have hr_ge_c : r_c ≤ r :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hu.2])) hr_a_pos.le
    have hrb_le_half : r_b ≤ r / 2 := by
      have hrb_eq_η : r_b = η * r_c := by
        change r_a * Real.exp (-2 * (j : ℝ)) = Real.exp (-(j : ℝ)) * (r_a * Real.exp (-(j : ℝ)))
        rw [mul_left_comm, ← Real.exp_add]
        exact congrArg (r_a * Real.exp ·) (by ring)
      calc r_b = η * r_c := hrb_eq_η
        _ ≤ (1 / 2) * r_c :=
            mul_le_mul_of_nonneg_right (by linarith only [hη_lt_quarter]) hr_c_pos.le
        _ ≤ (1 / 2) * r := mul_le_mul_of_nonneg_left hr_ge_c (by norm_num)
        _ = r / 2 := by ring
    have h0_lt_eighth : ‖(0 : Cn n)‖ < r_chart / 8 := by rw [norm_zero]; positivity
    have hg_p0_le : g (p + 0) ≤ r / 2 := by rw [add_zero, hg_p]; positivity
    have hA_step := collar_mem_and_bdist_ge hn hb hD hK₀_nn hν_norm hg_lip hg_inv
      hchart hr_pos hr_le_eighth (w := 0) (inner_zero_right _) h0_lt_eighth hg_p0_le
    rw [add_zero] at hA_step
    have hB_step := collar_mem_and_bdist_ge hn hb hD hK₀_nn hν_norm hg_lip hg_inv
      hchart hr_pos hr_le_eighth hw_c_orth hw_c_lt_eighth (hg_wc_lt_rb.le.trans hrb_le_half)
    exact ⟨hA_step, hB_step⟩
  have hA_qg : IsQuasiGeodesicFor d Ω C_star 0 A 0 (j : ℝ) := by
    have hA_eq : A = fun u => normalCollarPt Ω p (r_a * Real.exp (-u)) + 0 :=
      funext fun _ => (add_zero _).symm
    rw [hA_eq]
    exact vertical_side_qg hb hD hcs hk1 hkn hν_norm hsupp_p hℓ_p_ν hℓ_p_V
      hr_a_pos hj_pos.le hc₀_pos hC_star_ge1 hc₀_inv_le V.zero_mem
      (fun u hu => by rw [add_zero]; exact (hAB_clear u hu).1)
  have hB_qg : IsQuasiGeodesicFor d Ω C_star 0 B 0 (j : ℝ) :=
    vertical_side_qg hb hD hcs hk1 hkn hν_norm hsupp_p hℓ_p_ν hℓ_p_V
      hr_a_pos hj_pos.le hc₀_pos hC_star_ge1 hc₀_inv_le hw_c_V
      (fun u hu => (hAB_clear u hu).2)
  -- Horizontal sides `Γ₀` and `Γ₁` on `[0, ℓ_j]`.
  have hz_a_mem : z_a ∈ Ω := by
    have h0 := (hAB_clear 0 ⟨le_rfl, hj_pos.le⟩).1.1
    change normalCollarPt Ω p (r_a * Real.exp (-0)) ∈ Ω at h0
    rwa [neg_zero, Real.exp_zero, mul_one] at h0
  have hz_c_mem : z_c ∈ Ω := (hAB_clear (j : ℝ) ⟨hj_pos.le, le_rfl⟩).1.1
  have hzc_ξ_notMem : z_c + ξ ∉ Ω := by
    have hball : z_c + ξ ∈ Metric.ball p r_chart := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : z_c + ξ - p = ξ - (r_c : ℂ) • ν := by dsimp [z_c, normalCollarPt]; abel
      rw [hsub]
      have hr_c_le_eighth : r_c ≤ r_chart / 8 := hr_c_lt_a.le.trans hr_a_le_eighth
      calc ‖ξ - (r_c : ℂ) • ν‖ ≤ ‖ξ‖ + ‖(r_c : ℂ) • ν‖ := norm_sub_le _ _
        _ = R + r_c := by
            rw [hξ_norm, norm_ofReal_smul hr_c_pos.le ν, hν_norm, mul_one]
        _ < r_chart / 8 + r_chart / 8 := add_lt_add_of_lt_of_le hR_lt_eighth hr_c_le_eighth
        _ < r_chart := by linarith only [hr_chart_pos]
    rw [hchart (z_c + ξ) hball]
    have hre : (⟪ν, z_c + ξ - p⟫_ℂ).re = -r_c := by
      have hsub : z_c + ξ - p = ξ - (r_c : ℂ) • ν := by dsimp [z_c, normalCollarPt]; abel
      rw [hsub, inner_sub_right, hξ_orth, inner_smul_right, inner_self_eq_norm_sq_to_K, hν_norm]
      simp
    have hg_eq : g (z_c + ξ) = r_a := by
      have hshift : z_c + ξ = (p + ξ) + ((-r_c : ℝ) : ℂ) • ν := by
        dsimp [z_c, normalCollarPt]
        simp only [neg_smul]
        abel
      rw [hshift, hg_inv (p + ξ) (-r_c), hg_pξ]
    rw [hre, hg_eq]
    linarith only [hr_c_lt_a]
  let Γ₀ : ℝ → Cn n := fun s => z_a + ((1 - Real.exp (-s) : ℝ) : ℂ) • ξ
  let Γ₁ : ℝ → Cn n := fun s => z_c + ((1 - Real.exp (-s) : ℝ) : ℂ) • ξ
  obtain ⟨hΓ₀_mem, hΓ₀_lo, hΓ₀_qg⟩ :=
    horizontal_top_qg_and_lo hb hD hcs hk1 hkn hfin_V hE hrange
      hz_a_mem hξ_V hR_pos hξ_norm hq_a_fr hC_star_ge1 hℓ_j_pos
  obtain ⟨hΓ₁_mem, hΓ₁_qg⟩ :=
    horizontal_bot_qg hb hD hcs hk1 hkn hfin_V hE hrange
      hz_c_mem hξ_V hR_pos hξ_norm hℓ_j_pos hexp_neg_ℓ_j hτ_c_ge hzc_ξ_notMem hC_star_ge2
  -- Assemble the closed `(C_star, 0)`-quasi-geodesic quadrilateral.
  let γ₃ : ℝ → Cn n := fun s => Γ₁ (0 + ℓ_j - s)
  let γ₄ : ℝ → Cn n := fun u => A (0 + (j : ℝ) - u)
  have hquad : IsQuasiGeodesicQuadFor d Ω C_star 0 Γ₀ B γ₃ γ₄
      0 ℓ_j 0 (j : ℝ) 0 ℓ_j 0 (j : ℝ) := by
    refine ⟨hΓ₀_qg, hB_qg, hΓ₁_qg.reverse, hA_qg.reverse, ?_, ?_, ?_, ?_⟩
    · show z_a + ((1 - Real.exp (-ℓ_j) : ℝ) : ℂ) • ξ =
          normalCollarPt Ω p (r_a * Real.exp (-0)) + w_c
      rw [hone_sub_exp_ℓ_j, neg_zero, Real.exp_zero, mul_one]
    · show normalCollarPt Ω p (r_a * Real.exp (-(j : ℝ))) + w_c =
          z_c + ((1 - Real.exp (-(0 + ℓ_j - 0)) : ℝ) : ℂ) • ξ
      rw [zero_add, sub_zero, hone_sub_exp_ℓ_j]
    · show z_c + ((1 - Real.exp (-(0 + ℓ_j - ℓ_j)) : ℝ) : ℂ) • ξ =
          normalCollarPt Ω p (r_a * Real.exp (-(0 + (j : ℝ) - 0)))
      rw [zero_add, sub_self, neg_zero, Real.exp_zero, sub_self, Complex.ofReal_zero, zero_smul,
        add_zero, zero_add, sub_zero]
    · show normalCollarPt Ω p (r_a * Real.exp (-(0 + (j : ℝ) - (j : ℝ)))) =
          z_a + ((1 - Real.exp (-0) : ℝ) : ℂ) • ξ
      rw [zero_add, sub_self, neg_zero, Real.exp_zero, mul_one, sub_self, Complex.ofReal_zero,
        zero_smul, add_zero]
  -- Evaluate `D₀`-thinness at the midpoint `U_j = Γ₀ (ℓ_j / 2)`.
  have hmid_mem : ℓ_j / 2 ∈ Icc (0 : ℝ) ℓ_j :=
    ⟨by linarith only [hℓ_j_pos], by linarith only [hℓ_j_pos]⟩
  set U_j := Γ₀ (ℓ_j / 2)
  let w_mid : Cn n := ((1 - Real.exp (-(ℓ_j / 2)) : ℝ) : ℂ) • ξ
  have hw_mid_V : w_mid ∈ V := V.smul_mem _ hξ_V
  have hU_j_mem : U_j ∈ Ω := hΓ₀_mem (ℓ_j / 2) hmid_mem
  rcases hquad_thin Γ₀ B γ₃ γ₄ 0 ℓ_j 0 (j : ℝ) 0 ℓ_j 0 (j : ℝ) hquad (ℓ_j / 2) hmid_mem with
    ⟨u, hu, hd_B⟩ | ⟨s, hs_mem, hd_γ₃⟩ | ⟨u', hu', hd_γ₄⟩
  · -- Case 1: `U_j` is within `D₀` of `B u` (`u ∈ [0, j]`).
    have hBu_mem : B u ∈ Ω := (hAB_clear u hu).2.1
    have hB0_mem : B 0 ∈ Ω := (hAB_clear 0 ⟨le_rfl, hj_pos.le⟩).2.1
    have hlo1 : u ≤ d U_j (B u) := by
      have h1 := collar_log_le_truncDirGaugeDist hb hD hcs hk1 hkn hsupp_p hℓ_p_ν hℓ_p_V
        hr_a_pos (mul_pos hr_a_pos (Real.exp_pos (-u))) hw_mid_V hw_c_V hU_j_mem hBu_mem
      have hrat : r_a / (r_a * Real.exp (-u)) = Real.exp u := by
        rw [div_mul_eq_div_div, div_self hr_a_pos.ne', one_div, ← Real.exp_neg, neg_neg]
      rw [hrat, Real.log_exp, abs_of_nonneg hu.1] at h1
      exact h1
    have hB0_eq : B 0 = Γ₀ ℓ_j := by
      show normalCollarPt Ω p (r_a * Real.exp (-0)) + w_c =
        z_a + ((1 - Real.exp (-ℓ_j) : ℝ) : ℂ) • ξ
      rw [neg_zero, Real.exp_zero, mul_one, hone_sub_exp_ℓ_j]
    have hd_Uj_B0 : ℓ_j / 2 ≤ d U_j (B 0) := by
      rw [hB0_eq]
      have h := hΓ₀_lo (ℓ_j / 2) hmid_mem ℓ_j ⟨hℓ_j_pos.le, le_rfl⟩
      have habs : |ℓ_j / 2 - ℓ_j| = ℓ_j / 2 := by
        have : ℓ_j / 2 - ℓ_j = -(ℓ_j / 2) := by ring
        rw [this, abs_neg, abs_of_pos (half_pos hℓ_j_pos)]
      rwa [habs] at h
    have hd_Bu_B0 : d (B u) (B 0) ≤ C_star * u := by
      have h := (hB_qg.2.2.2.2 u hu 0 ⟨le_rfl, hj_pos.le⟩).2
      rw [sub_zero, abs_of_nonneg hu.1, add_zero] at h
      exact h
    have htri : d U_j (B 0) ≤ d U_j (B u) + d (B u) (B 0) :=
      hm_d.triangle hU_j_mem hBu_mem hB0_mem
    have hcomb : ℓ_j / 2 ≤ (C_star + 1) * d U_j (B u) := by
      have hmul : C_star * u ≤ C_star * d U_j (B u) :=
        mul_le_mul_of_nonneg_left hlo1 (zero_le_one.trans hC_star_ge1)
      linarith only [hd_Uj_B0, htri, hd_Bu_B0, hmul]
    have hden_pos : 0 < 2 * (C_star + 1) := by linarith only [hC_star_ge1]
    have hgt : D₀ < d U_j (B u) := by
      calc D₀ < ℓ_j / (2 * (C_star + 1)) := hℓ_j_width
        _ ≤ d U_j (B u) := (div_le_iff₀ hden_pos).mpr (by linarith only [hcomb])
    linarith only [hgt, hd_B]
  · -- Case 2: `U_j` is within `D₀` of `γ₃ s = Γ₁ (ℓ_j - s)` (`s ∈ [0, ℓ_j]`).
    set s' := 0 + ℓ_j - s
    have hs' : s' ∈ Icc (0 : ℝ) ℓ_j :=
      ⟨by dsimp [s']; linarith only [hs_mem.2], by dsimp [s']; linarith only [hs_mem.1]⟩
    have hΓ₁_s' : Γ₁ s' ∈ Ω := hΓ₁_mem s' hs'
    have hlo_j : (j : ℝ) ≤ d U_j (Γ₁ s') := by
      have h1 := collar_log_le_truncDirGaugeDist hb hD hcs hk1 hkn hsupp_p hℓ_p_ν hℓ_p_V
        hr_a_pos hr_c_pos hw_mid_V (V.smul_mem ((1 - Real.exp (-s') : ℝ) : ℂ) hξ_V)
        hU_j_mem hΓ₁_s'
      have hrat : r_a / r_c = Real.exp (j : ℝ) := by
        dsimp [r_c]
        rw [div_mul_eq_div_div, div_self hr_a_pos.ne', one_div, ← Real.exp_neg, neg_neg]
      rw [hrat, Real.log_exp, abs_of_pos hj_pos] at h1
      exact h1
    change d U_j (Γ₁ s') ≤ D₀ at hd_γ₃
    linarith only [hj_gt_D₀, hlo_j, hd_γ₃]
  · -- Case 3: `U_j` is within `D₀` of `γ₄ u' = A (j - u')` (`u' ∈ [0, j]`).
    set u := 0 + (j : ℝ) - u'
    have hu : u ∈ Icc (0 : ℝ) (j : ℝ) :=
      ⟨by dsimp [u]; linarith only [hu'.2], by dsimp [u]; linarith only [hu'.1]⟩
    change d U_j (A u) ≤ D₀ at hd_γ₄
    have hAu_mem : A u ∈ Ω := (hAB_clear u hu).1.1
    have hA0_mem : A 0 ∈ Ω := (hAB_clear 0 ⟨le_rfl, hj_pos.le⟩).1.1
    have hlo1 : u ≤ d U_j (A u) := by
      have hAu_mem' : normalCollarPt Ω p (r_a * Real.exp (-u)) + 0 ∈ Ω := by
        rw [add_zero]; exact hAu_mem
      have h1 := collar_log_le_truncDirGaugeDist hb hD hcs hk1 hkn hsupp_p hℓ_p_ν hℓ_p_V
        hr_a_pos (mul_pos hr_a_pos (Real.exp_pos (-u))) hw_mid_V V.zero_mem hU_j_mem hAu_mem'
      have hrat : r_a / (r_a * Real.exp (-u)) = Real.exp u := by
        rw [div_mul_eq_div_div, div_self hr_a_pos.ne', one_div, ← Real.exp_neg, neg_neg]
      rw [hrat, Real.log_exp, abs_of_nonneg hu.1, add_zero] at h1
      exact h1
    have hA0_eq : A 0 = Γ₀ 0 := by
      show normalCollarPt Ω p (r_a * Real.exp (-0)) = z_a + ((1 - Real.exp (-0) : ℝ) : ℂ) • ξ
      rw [neg_zero, Real.exp_zero, mul_one, sub_self, Complex.ofReal_zero, zero_smul, add_zero]
    have hd_Uj_A0 : ℓ_j / 2 ≤ d U_j (A 0) := by
      rw [hA0_eq]
      have h := hΓ₀_lo (ℓ_j / 2) hmid_mem 0 ⟨le_rfl, hℓ_j_pos.le⟩
      rwa [sub_zero, abs_of_pos (half_pos hℓ_j_pos)] at h
    have hd_Au_A0 : d (A u) (A 0) ≤ C_star * u := by
      have h := (hA_qg.2.2.2.2 u hu 0 ⟨le_rfl, hj_pos.le⟩).2
      rw [sub_zero, abs_of_nonneg hu.1, add_zero] at h
      exact h
    have htri : d U_j (A 0) ≤ d U_j (A u) + d (A u) (A 0) :=
      hm_d.triangle hU_j_mem hAu_mem hA0_mem
    have hcomb : ℓ_j / 2 ≤ (C_star + 1) * d U_j (A u) := by
      have hmul : C_star * u ≤ C_star * d U_j (A u) :=
        mul_le_mul_of_nonneg_left hlo1 (zero_le_one.trans hC_star_ge1)
      linarith only [hd_Uj_A0, htri, hd_Au_A0, hmul]
    have hden_pos : 0 < 2 * (C_star + 1) := by linarith only [hC_star_ge1]
    have hgt : D₀ < d U_j (A u) := by
      calc D₀ < ℓ_j / (2 * (C_star + 1)) := hℓ_j_width
        _ ≤ d U_j (A u) := (div_le_iff₀ hden_pos).mpr (by linarith only [hcomb])
    linarith only [hgt, hd_γ₄]

end CConvexGromov.Paper
