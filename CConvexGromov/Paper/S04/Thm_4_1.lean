import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.Dangelo
import CConvexGromov.Cited.SignedDistance
import CConvexGromov.Paper.S02.Lem_2_3
import CConvexGromov.Paper.S02.Lem_2_6
import CConvexGromov.Paper.S03.Lem_3_4
import CConvexGromov.Paper.S04.Lem_4_3
import CConvexGromov.Paper.S04.Prop_4_5
import CConvexGromov.Paper.S04.Prop_4_8
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 4, Theorem 4.1: Finite affine-plane contact and the generalized metrics

Paper, §4 (`[thm:planes]`): equivalence of finite maximal `k`-plane contact order `M_k(Ω) < ∞`,
exponential normal expansion of `H_t^{(k)}`, the Hardy inequality for `H_t^{(k)}`, and Gromov
hyperbolicity of `(Ω, d_Ω^{(k)})`, together with sharpness of the normal expansion exponent
`1 / M_k(Ω)` and the two-depth plane radius contraction `(4.1)`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Topology

section Helpers

private lemma thm41_pow_rpow_inv {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : 1 ≤ M) :
    (x ^ (1 / (M : ℝ))) ^ M = x := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, one_div_mul_cancel hM_pos.ne', Real.rpow_one]

private lemma thm41_rpow_inv_pow {x : ℝ} (hx : 0 ≤ x) {M : ℕ} (hM : 1 ≤ M) :
    (x ^ M) ^ (1 / (M : ℝ)) = x := by
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx, mul_one_div_cancel hM_pos.ne', Real.rpow_one]

private lemma thm41_kDirRadius_smul {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (z : Cn n)
    {c : ℂ} (hc : c ≠ 0) (v : Cn n) :
    kDirRadius Ω k z (c • v) = kDirRadius Ω k z v := by
  have hmem : ∀ V : Submodule ℂ (Cn n), c • v ∈ V ↔ v ∈ V := fun V =>
    ⟨fun h => by simpa [inv_smul_smul₀ hc] using V.smul_mem c⁻¹ h, fun h => V.smul_mem c h⟩
  unfold kDirRadius
  congr 1
  ext r
  simp [hmem]

private lemma thm41_truncDirGauge_smul {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (z : Cn n)
    (c : ℂ) (v : Cn n) :
    truncDirGauge Ω k z (c • v) = ‖c‖ * truncDirGauge Ω k z v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · simp [truncDirGauge, thm41_kDirRadius_smul Ω k z hc v, norm_smul, mul_div_assoc]

private lemma thm41_truncDirGauge_coe_smul {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (z : Cn n)
    (a : ℝ) (v : Cn n) :
    truncDirGauge Ω k z ((a : ℂ) • v) = |a| * truncDirGauge Ω k z v := by
  rw [thm41_truncDirGauge_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma thm41_collarTransverseGauge_hom {n : ℕ} (Ω : Set (Cn n)) (r₀ : ℝ) (k : ℕ)
    (t : ℝ) (p : Cn n) (a : ℝ) (v : Cn n) :
    collarTransverseGauge Ω r₀ k t p ((a : ℂ) • v) =
      |a| * collarTransverseGauge Ω r₀ k t p v := by
  unfold collarTransverseGauge
  rw [Complex.coe_smul, ContinuousLinearMap.map_smul, ← Complex.coe_smul,
    thm41_truncDirGauge_coe_smul]

private lemma thm41_exists_submodule_finrank {n : ℕ} {v : Cn n} (hv : v ≠ 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k ∧ v ∈ V := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
      intro _
      exact ⟨Submodule.span ℂ {v}, finrank_span_singleton hv,
        Submodule.mem_span_singleton_self v⟩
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

private lemma thm41_bdist_le_planeRadius_and_le_dirRadius {n : ℕ} {Ω : Set (Cn n)}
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

private lemma thm41_planeRadius_le_kDirRadius {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {k : ℕ}
    {z : Cn n} (hz : z ∈ Ω) {v : Cn n} (hv : v ≠ 0)
    {V : Submodule ℂ (Cn n)} (hfin : Module.finrank ℂ V = k) (hvV : v ∈ V) :
    planeRadius Ω z V ≤ kDirRadius Ω k z v := by
  let T : Set ℝ := {r : ℝ | ∃ W : Submodule ℂ (Cn n),
    Module.finrank ℂ W = k ∧ v ∈ W ∧ r = planeRadius Ω z W}
  have hup : BddAbove T := by
    refine ⟨dirRadius Ω z v, ?_⟩
    rintro r ⟨W, _, hvW, rfl⟩
    exact (thm41_bdist_le_planeRadius_and_le_dirRadius hΩ hb hz hv hvW).2
  exact le_csSup hup ⟨V, hfin, hvV, rfl⟩

private lemma thm41_truncDirGauge_bounds {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {z : Cn n} (hz : z ∈ Ω) (v : Cn n) :
    dirSupportGauge Ω z v ≤ truncDirGauge Ω k z v ∧
      truncDirGauge Ω k z v ≤ ‖v‖ / bdist Ω z ∧
      (Metric.diam Ω + 1)⁻¹ * ‖v‖ ≤ truncDirGauge Ω k z v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [dirSupportGauge, truncDirGauge]
  · have hn : 1 ≤ n := hk1.trans hkn
    have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
    let T : Set ℝ := {r : ℝ | ∃ V : Submodule ℂ (Cn n),
      Module.finrank ℂ V = k ∧ v ∈ V ∧ r = planeRadius Ω z V}
    obtain ⟨V₀, hfin₀, hvV₀⟩ := thm41_exists_submodule_finrank hv k hk1 hkn
    have hV₀_mem : planeRadius Ω z V₀ ∈ T := ⟨V₀, hfin₀, hvV₀, rfl⟩
    have hup : ∀ r ∈ T, r ≤ dirRadius Ω z v := by
      rintro r ⟨V, _, hvV, rfl⟩
      exact (thm41_bdist_le_planeRadius_and_le_dirRadius hΩ hb hz hv hvV).2
    have hlo : bdist Ω z ≤ kDirRadius Ω k z v :=
      (thm41_bdist_le_planeRadius_and_le_dirRadius hΩ hb hz hv hvV₀).1.trans
        (le_csSup ⟨dirRadius Ω z v, hup⟩ hV₀_mem)
    have hhi : kDirRadius Ω k z v ≤ dirRadius Ω z v := csSup_le ⟨_, hV₀_mem⟩ hup
    have hk_pos : 0 < kDirRadius Ω k z v := hbd_pos.trans_le hlo
    have hq_le : dirSupportGauge Ω z v ≤ truncDirGauge Ω k z v :=
      div_le_div_of_nonneg_left (norm_nonneg v) hk_pos hhi
    have h_ub : truncDirGauge Ω k z v ≤ ‖v‖ / bdist Ω z :=
      div_le_div_of_nonneg_left (norm_nonneg v) hbd_pos hlo
    have hR_pos : 0 < dirRadius Ω z v := dirRadius_pos hΩ hb hz hv
    have hD1_pos : 0 < Metric.diam Ω + 1 := by linarith [Metric.diam_nonneg (s := Ω)]
    have hR_le : dirRadius Ω z v ≤ Metric.diam Ω + 1 := by
      have := dirRadius_le_half_diam hΩ hb hz hv
      linarith [Metric.diam_nonneg (s := Ω)]
    have h_lb : (Metric.diam Ω + 1)⁻¹ * ‖v‖ ≤ truncDirGauge Ω k z v := by
      calc (Metric.diam Ω + 1)⁻¹ * ‖v‖
          = ‖v‖ / (Metric.diam Ω + 1) := inv_mul_eq_div _ _
        _ ≤ ‖v‖ / dirRadius Ω z v :=
            div_le_div_of_nonneg_left (norm_nonneg v) hR_pos hR_le
        _ = dirSupportGauge Ω z v := rfl
        _ ≤ truncDirGauge Ω k z v := hq_le
    exact ⟨hq_le, h_ub, h_lb⟩

private lemma thm41_truncDirGauge_loc {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∀ z₀ ∈ Ω, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ Ω, ‖z - z₀‖ < δ → ∀ v : Cn n,
        c₀ * ‖v‖ ≤ truncDirGauge Ω k z v ∧ truncDirGauge Ω k z v ≤ C₀ * ‖v‖ := by
  have hn : 1 ≤ n := hk1.trans hkn
  intro z₀ hz₀
  have hbd₀_pos : 0 < bdist Ω z₀ := bdist_pos_of_isBounded hn hΩ hb hz₀
  let δ : ℝ := bdist Ω z₀ / 2
  have hδ_pos : 0 < δ := half_pos hbd₀_pos
  have hD1_pos : 0 < Metric.diam Ω + 1 := by linarith [Metric.diam_nonneg (s := Ω)]
  let c₀ : ℝ := (Metric.diam Ω + 1)⁻¹
  have hc₀_pos : 0 < c₀ := inv_pos.mpr hD1_pos
  let C₀ : ℝ := max c₀ δ⁻¹
  refine ⟨δ, hδ_pos, c₀, C₀, hc₀_pos, le_max_left _ _, fun z hz hzz₀ v => ?_⟩
  have hbd_z : δ ≤ bdist Ω z := by
    have hlip := abs_bdist_sub_bdist_le_norm Ω z z₀
    dsimp [δ] at hzz₀ ⊢
    linarith [(abs_le.mp hlip).1]
  obtain ⟨_, h_ub, h_lb⟩ := thm41_truncDirGauge_bounds hΩ hb hk1 hkn hz v
  refine ⟨h_lb, ?_⟩
  calc truncDirGauge Ω k z v
      ≤ ‖v‖ / bdist Ω z := h_ub
    _ ≤ ‖v‖ / δ := div_le_div_of_nonneg_left (norm_nonneg v) hδ_pos hbd_z
    _ = δ⁻¹ * ‖v‖ := (inv_mul_eq_div δ ‖v‖).symm
    _ ≤ C₀ * ‖v‖ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)

private lemma thm41_fderiv_normalCollarPt_apply {n : ℕ} {Ω : Set (Cn n)} {p : Cn n}
    (hdiff : DifferentiableAt ℝ (outwardUnitNormal Ω) p) (r : ℝ) (v : Cn n) :
    fderiv ℝ (fun q => normalCollarPt Ω q r) p v =
      v - r • fderiv ℝ (outwardUnitNormal Ω) p v := by
  have heq : (fun q => normalCollarPt Ω q r) =
      fun q => q - r • outwardUnitNormal Ω q := by
    ext q i
    simp [normalCollarPt, Complex.coe_smul]
  have hf : HasFDerivAt (fun q => q - r • outwardUnitNormal Ω q)
      (ContinuousLinearMap.id ℝ (Cn n) - r • fderiv ℝ (outwardUnitNormal Ω) p) p :=
    (hasFDerivAt_id p).fun_sub (hdiff.hasFDerivAt.fun_const_smul r)
  rw [heq, hf.fderiv]
  simp

private lemma thm41_fderiv_normalCollarMap_decomp {n : ℕ} {Ω : Set (Cn n)} {p : Cn n}
    (hdiff : DifferentiableAt ℝ (outwardUnitNormal Ω) p) (r₀ t : ℝ) (v : Cn n) (a : ℝ) :
    fderiv ℝ (fun q => normalCollarMap Ω r₀ q t) p v +
        (a : ℂ) • fderiv ℝ (normalCollarMap Ω r₀ p) t 1 =
      fderiv ℝ (fun qt : Cn n × ℝ => normalCollarMap Ω r₀ qt.1 qt.2) (p, t) (v, a) := by
  set r : ℝ := r₀ * Real.exp (-t)
  have heq_map : (fun qt : Cn n × ℝ => normalCollarMap Ω r₀ qt.1 qt.2) =
      fun qt : Cn n × ℝ => qt.1 - (r₀ * Real.exp (-qt.2)) • outwardUnitNormal Ω qt.1 := by
    ext qt i
    simp [normalCollarMap, normalCollarPt]
  have hfst : HasFDerivAt (fun qt : Cn n × ℝ => qt.1)
      (ContinuousLinearMap.fst ℝ (Cn n) ℝ) (p, t) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun qt : Cn n × ℝ => qt.2)
      (ContinuousLinearMap.snd ℝ (Cn n) ℝ) (p, t) := hasFDerivAt_snd
  have hrad : HasFDerivAt (fun qt : Cn n × ℝ => r₀ * Real.exp (-qt.2))
      (r₀ • (Real.exp (-t) • (-ContinuousLinearMap.snd ℝ (Cn n) ℝ))) (p, t) :=
    hsnd.fun_neg.exp.fun_const_smul r₀
  have hν : HasFDerivAt (fun qt : Cn n × ℝ => outwardUnitNormal Ω qt.1)
      ((fderiv ℝ (outwardUnitNormal Ω) p).comp (ContinuousLinearMap.fst ℝ (Cn n) ℝ)) (p, t) :=
    hdiff.hasFDerivAt.comp (p, t) hfst
  have htot := hfst.fun_sub (hrad.fun_smul hν)
  have hrhs : fderiv ℝ (fun qt : Cn n × ℝ => normalCollarMap Ω r₀ qt.1 qt.2) (p, t) (v, a) =
      (v - r • fderiv ℝ (outwardUnitNormal Ω) p v) + a • (r • outwardUnitNormal Ω p) := by
    rw [heq_map, htot.fderiv]
    change v - (r • fderiv ℝ (outwardUnitNormal Ω) p v +
        (r₀ • (Real.exp (-t) • -a)) • outwardUnitNormal Ω p) =
      (v - r • fderiv ℝ (outwardUnitNormal Ω) p v) + a • (r • outwardUnitNormal Ω p)
    have hsmul_eq : (r₀ • (Real.exp (-t) • -a)) • outwardUnitNormal Ω p =
        -(a • (r • outwardUnitNormal Ω p)) := by
      simp only [r, smul_eq_mul, mul_neg, smul_smul, neg_smul]
      congr 2
      ring
    rw [hsmul_eq]
    abel
  have heq_t : normalCollarMap Ω r₀ p =
      fun s : ℝ => p - (r₀ * Real.exp (-s)) • outwardUnitNormal Ω p := by
    ext s i
    simp [normalCollarMap, normalCollarPt]
  have hd_s : HasDerivAt (fun s : ℝ => p - (r₀ * Real.exp (-s)) • outwardUnitNormal Ω p)
      (0 - (r₀ * (Real.exp (-t) * (-1))) • outwardUnitNormal Ω p) t :=
    (hasDerivAt_const t p).sub ((((hasDerivAt_id t).neg).exp.const_mul r₀).smul_const _)
  have hd_map : HasDerivAt (normalCollarMap Ω r₀ p)
      (0 - (r₀ * (Real.exp (-t) * (-1))) • outwardUnitNormal Ω p) t :=
    heq_t ▸ hd_s
  have hd_t : fderiv ℝ (normalCollarMap Ω r₀ p) t 1 = r • outwardUnitNormal Ω p := by
    rw [hd_map.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
    have hscalar : r₀ * (Real.exp (-t) * (-1)) = -r := by dsimp [r]; ring
    rw [hscalar, zero_sub, neg_smul, neg_neg]
  have hfd_q : fderiv ℝ (fun q => normalCollarMap Ω r₀ q t) p v =
      v - r • fderiv ℝ (outwardUnitNormal Ω) p v :=
    thm41_fderiv_normalCollarPt_apply hdiff r v
  rw [hfd_q, hd_t, Complex.coe_smul, hrhs]

private lemma thm41_continuousOn_collarTransverseGauge {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hcs : HasComplexSupports Ω)
    {r_sd r₀ : ℝ} (hr_sd : 0 < r_sd) (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < r_sd)
    (hcd2 : ContDiffOn ℝ 2 (signedDist Ω) (tubularNbhd Ω r_sd))
    (hray : ∀ p ∈ frontier Ω, ∀ s : ℝ, |s| < r_sd →
      signedDist Ω (p + (s : ℂ) • outwardUnitNormal Ω p) = s)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ContinuousOn (fun x : ℝ × Cn n × Cn n => collarTransverseGauge Ω r₀ k x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier Ω ×ˢ Set.univ) := by
  let S : Set (ℝ × Cn n × Cn n) := Set.Ici (0 : ℝ) ×ˢ frontier Ω ×ˢ Set.univ
  have hcd_ν : ContDiffOn ℝ 1 (outwardUnitNormal Ω) (tubularNbhd Ω r_sd) :=
    contDiffOn_outwardUnitNormal le_rfl hcd2
  have hcont_ν : ContinuousOn (outwardUnitNormal Ω) (frontier Ω) :=
    hcd_ν.continuousOn.mono (frontier_subset_tubularNbhd hr_sd)
  have hcd_dν : ContDiffOn ℝ 0 (fderiv ℝ (outwardUnitNormal Ω)) (tubularNbhd Ω r_sd) :=
    hcd_ν.fderiv_of_isOpen (isOpen_tubularNbhd Ω r_sd) (by norm_num)
  have hcont_dν : ContinuousOn (fderiv ℝ (outwardUnitNormal Ω)) (frontier Ω) :=
    hcd_dν.continuousOn.mono (frontier_subset_tubularNbhd hr_sd)
  have h_r : Continuous (fun x : ℝ × Cn n × Cn n => r₀ * Real.exp (-x.1)) :=
    continuous_const.mul (Real.continuous_exp.comp continuous_fst.neg)
  have h_p : Continuous (fun x : ℝ × Cn n × Cn n => x.2.1) :=
    continuous_fst.comp continuous_snd
  have h_v : Continuous (fun x : ℝ × Cn n × Cn n => x.2.2) :=
    continuous_snd.comp continuous_snd
  have h_νS : ContinuousOn (fun x : ℝ × Cn n × Cn n => outwardUnitNormal Ω x.2.1) S :=
    hcont_ν.comp h_p.continuousOn (fun x hx => hx.2.1)
  have h_dνS : ContinuousOn (fun x : ℝ × Cn n × Cn n => fderiv ℝ (outwardUnitNormal Ω) x.2.1) S :=
    hcont_dν.comp h_p.continuousOn (fun x hx => hx.2.1)
  let Ψ : ℝ × Cn n × Cn n → Cn n × Cn n := fun x =>
    (x.2.1 - (r₀ * Real.exp (-x.1)) • outwardUnitNormal Ω x.2.1,
     x.2.2 - (r₀ * Real.exp (-x.1)) • (fderiv ℝ (outwardUnitNormal Ω) x.2.1 x.2.2))
  have hΨ_cont : ContinuousOn Ψ S :=
    (h_p.continuousOn.sub (h_r.continuousOn.smul h_νS)).prodMk
      (h_v.continuousOn.sub (h_r.continuousOn.smul (h_dνS.clm_apply h_v.continuousOn)))
  have hΨ_maps : Set.MapsTo Ψ S (Ω ×ˢ Set.univ) := by
    intro x hx
    refine ⟨?_, Set.mem_univ _⟩
    have heq_pt : x.2.1 - (r₀ * Real.exp (-x.1)) • outwardUnitNormal Ω x.2.1 =
        normalCollarMap Ω r₀ x.2.1 x.1 := by
      ext i
      simp [normalCollarMap, normalCollarPt]
    dsimp only [Ψ]
    rw [heq_pt]
    exact normalCollarMap_mem hD.isOpen hray hx.2.1 hr₀_pos hr₀_lt hx.1
  have hcomp : ContinuousOn
      (fun x : ℝ × Cn n × Cn n => truncDirGauge Ω k (Ψ x).1 (Ψ x).2) S :=
    (lem_2_3_1 Ω hb hD hcs k hk1 hkn).comp hΨ_cont hΨ_maps
  refine hcomp.congr fun x hx => ?_
  have hdiff_ν : DifferentiableAt ℝ (outwardUnitNormal Ω) x.2.1 :=
    differentiableAt_outwardUnitNormal le_rfl hr_sd hcd2 hx.2.1
  have heq_pt : normalCollarMap Ω r₀ x.2.1 x.1 =
      x.2.1 - (r₀ * Real.exp (-x.1)) • outwardUnitNormal Ω x.2.1 := by
    ext i
    simp [normalCollarMap, normalCollarPt]
  have heq_fd : fderiv ℝ (fun q => normalCollarMap Ω r₀ q x.1) x.2.1 x.2.2 =
      x.2.2 - (r₀ * Real.exp (-x.1)) • (fderiv ℝ (outwardUnitNormal Ω) x.2.1 x.2.2) :=
    thm41_fderiv_normalCollarPt_apply hdiff_ν (r₀ * Real.exp (-x.1)) x.2.2
  simp only [collarTransverseGauge, Ψ, heq_pt, heq_fd]

private lemma thm41_collarTransverseGauge_pos {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    {r_sd r₀ C_26 : ℝ} (hr₀_pos : 0 < r₀) (hr₀_lt : r₀ < r_sd) (hC_26 : 1 ≤ C_26)
    (hray : ∀ p ∈ frontier Ω, ∀ s : ℝ, |s| < r_sd →
      signedDist Ω (p + (s : ℂ) • outwardUnitNormal Ω p) = s)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {p : Cn n} (hp : p ∈ frontier Ω) {v : Cn n} (hv_ne : v ≠ 0)
    {t : ℝ} (ht : 0 ≤ t)
    (h26 : ∀ r : ℝ, 0 < r → r ≤ r₀ →
      C_26⁻¹ * truncDirGauge Ω k (normalCollarPt Ω p r) v ≤
        truncDirGauge Ω k (normalCollarPt Ω p r) (fderiv ℝ (fun q => normalCollarPt Ω q r) p v)) :
    0 < collarTransverseGauge Ω r₀ k t p v := by
  set r : ℝ := r₀ * Real.exp (-t)
  have hr_pos : 0 < r := mul_pos hr₀_pos (Real.exp_pos (-t))
  have hr_le : r ≤ r₀ :=
    mul_le_of_le_one_right hr₀_pos.le (Real.exp_le_one_iff.mpr (by linarith))
  have hp_r : normalCollarPt Ω p r ∈ Ω :=
    normalCollarPt_mem hD.isOpen hray hp hr_pos (hr_le.trans_lt hr₀_lt)
  have hD1_pos : 0 < Metric.diam Ω + 1 := by linarith [Metric.diam_nonneg (s := Ω)]
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hq_pos : 0 < truncDirGauge Ω k (normalCollarPt Ω p r) v :=
    (mul_pos (inv_pos.mpr hD1_pos) hv_pos).trans_le
      (thm41_truncDirGauge_bounds hD.isOpen hb hk1 hkn hp_r v).2.2
  have hC_pos : 0 < C_26⁻¹ := inv_pos.mpr (zero_lt_one.trans_le hC_26)
  exact (mul_pos hC_pos hq_pos).trans_le (h26 r hr_pos hr_le)

private lemma thm41_hardy_of_expansion_1d {f : ℝ → ℝ} {C lam t : ℝ}
    (hf_cont : ContinuousOn f (Set.Icc 0 t)) (hft_nn : 0 ≤ f t)
    (hC : 0 < C) (hlam : 0 < lam) (ht : 0 ≤ t)
    (hexp : ∀ s ∈ Set.Icc 0 t, f s ≤ C * Real.exp (-lam * (t - s)) * f t) :
    (∫ s in (0 : ℝ)..t, f s) ≤ (C / lam) * f t := by
  have hf_int : IntervalIntegrable f volume 0 t :=
    hf_cont.intervalIntegrable_of_Icc ht
  let K : ℝ := C * f t
  have hK_nn : 0 ≤ K := mul_nonneg hC.le hft_nn
  have hg_cont : Continuous (fun s : ℝ => K * Real.exp (-lam * (t - s))) :=
    continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul (continuous_const.sub continuous_id)))
  have hg_int : IntervalIntegrable (fun s : ℝ => K * Real.exp (-lam * (t - s))) volume 0 t :=
    hg_cont.intervalIntegrable 0 t
  have hmono : (∫ s in (0 : ℝ)..t, f s) ≤
      ∫ s in (0 : ℝ)..t, K * Real.exp (-lam * (t - s)) := by
    refine intervalIntegral.integral_mono_on ht hf_int hg_int fun s hs => ?_
    calc f s
        ≤ C * Real.exp (-lam * (t - s)) * f t := hexp s hs
      _ = K * Real.exp (-lam * (t - s)) := by dsimp [K]; ring
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun u : ℝ => Real.exp (-lam * (t - u)) / lam)
        (Real.exp (-lam * (t - s))) s := by
    intro s _
    have h1 : HasDerivAt (fun u : ℝ => -lam * (t - u)) (-lam * (0 - 1)) s :=
      ((hasDerivAt_const s t).sub (hasDerivAt_id s)).const_mul (-lam)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-lam * (t - u)) / lam)
        ((Real.exp (-lam * (t - s)) * (-lam * (0 - 1))) / lam) s :=
      h1.exp.div_const lam
    have hval : (Real.exp (-lam * (t - s)) * (-lam * (0 - 1))) / lam =
        Real.exp (-lam * (t - s)) := by
      field_simp [hlam.ne']
      ring
    rwa [hval] at h2
  have hexp_int : (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s))) =
      Real.exp (-lam * (t - t)) / lam - Real.exp (-lam * (t - 0)) / lam :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_const.sub continuous_id))).intervalIntegrable 0 t)
  have hexp_le : (∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s))) ≤ 1 / lam := by
    rw [hexp_int, sub_self, mul_zero, Real.exp_zero, sub_zero]
    have hpos_exp : 0 ≤ Real.exp (-lam * t) / lam :=
      div_nonneg (Real.exp_pos _).le hlam.le
    linarith
  calc (∫ s in (0 : ℝ)..t, f s)
      ≤ ∫ s in (0 : ℝ)..t, K * Real.exp (-lam * (t - s)) := hmono
    _ = K * ∫ s in (0 : ℝ)..t, Real.exp (-lam * (t - s)) :=
        intervalIntegral.integral_const_mul K _
    _ ≤ K * (1 / lam) := mul_le_mul_of_nonneg_left hexp_le hK_nn
    _ = (C / lam) * f t := by dsimp [K]; ring

private lemma thm41_hardy_of_expansion {n : ℕ} {Ω : Set (Cn n)}
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn
      (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier Ω ×ˢ Set.univ))
    (hnn : ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ H t p v)
    {C lam : ℝ} (hC : 0 < C) (hlam : 0 < lam)
    (hexp : ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        H s p v ≤ C * Real.exp (-lam * (t - s)) * H t p v) :
    ∃ A : ℝ, 0 < A ∧
      ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
        ∀ t : ℝ, 0 ≤ t →
          (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v := by
  refine ⟨C / lam, div_pos hC hlam, fun p hp v hv t ht => ?_⟩
  have hι : ContinuousOn (fun s : ℝ => (s, (p, v))) (Set.Icc 0 t) :=
    (continuous_id.prodMk continuous_const).continuousOn
  have hf_cont : ContinuousOn (fun s : ℝ => H s p v) (Set.Icc 0 t) :=
    hcont.comp hι (fun s hs => ⟨hs.1, hp, Set.mem_univ v⟩)
  exact thm41_hardy_of_expansion_1d hf_cont (hnn p hp v hv t ht) hC hlam ht
    (fun s hs => hexp p hp v hv s t hs.1 hs.2)

private theorem thm41_maximal_plane_radius_core {n : ℕ} (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω)
    (hcs : HasComplexSupports Ω) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hM : maxPlaneType Ω k < ⊤) :
    ∃ (p : Cn n) (V : Submodule ℂ (Cn n)) (r_max c C : ℝ),
      p ∈ frontier Ω ∧ Module.finrank ℂ V = k ∧
      (k < n → ∀ w ∈ V, ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0) ∧
      0 < r_max ∧ 0 < c ∧ c ≤ C ∧
      ∀ r : ℝ, 0 < r → r ≤ r_max →
        c * r ^ (1 / (maxPlaneType Ω k).toReal) ≤
          planeRadius Ω (normalCollarPt Ω p r) V ∧
        planeRadius Ω (normalCollarPt Ω p r) V ≤
          C * r ^ (1 / (maxPlaneType Ω k).toReal) := by
  have hn : 1 ≤ n := hk1.trans hkn
  obtain ⟨M, Rstar, c₁, c_jet, C_jet, ρ, hM1, hM_eq, hRstar_pos, hc₁_pos, hc_jet_pos, hcC_jet,
    hρ_all⟩ := lem_4_3_jet Ω hb hD hs hcs k hk1 hkn hM
  obtain ⟨r_sd, hr_sd_pos, hcd_sd, hgrad_sd, hray_sd, _⟩ :=
    Cited.signedDist_contDiff hn ⊤ le_top Ω hb hD hs
  have hpt_eq : ∀ q ∈ frontier Ω, planeType Ω k q = planeTypeWith k (ρ q) q := by
    intro q hq
    exact planeType_eq_planeTypeWith_of_indep (hρ_all q hq).1
      (fun ρ' hρ' => Cited.planeType_independent Ω k q ρ' (ρ q) hρ' (hρ_all q hq).1)
  -- Step 1: Attain maximal contact order `M` at some `p ∈ frontier Ω` and isometry `E`.
  obtain ⟨p, hp, E, hE, hvo_M⟩ :
      ∃ p ∈ frontier Ω, ∃ E : Cn k →L[ℂ] Cn n, Isometry E ∧
        planeVanishingOrder (fun ζ : Cn k => ρ p (p + E ζ)) = (M : ℕ∞) := by
    by_contra! hno
    have hle_sub : (M : ℝ≥0∞) ≤ ((M - 1 : ℕ) : ℝ≥0∞) := by
      rw [hM_eq, maxPlaneType_le_iff]
      intro q hq
      rw [hpt_eq q hq, planeTypeWith_le_iff]
      intro E hE
      set vo := planeVanishingOrder (fun ζ : Cn k => ρ q (q + E ζ))
      have hvo_le : (vo : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
        calc (vo : ℝ≥0∞)
            ≤ planeTypeWith k (ρ q) q := le_planeTypeWith_of_isometry hE
          _ = planeType Ω k q := (hpt_eq q hq).symm
          _ ≤ maxPlaneType Ω k := planeType_le_maxPlaneType hq
          _ = (M : ℝ≥0∞) := hM_eq.symm
      have hvo_ne_top : vo ≠ ⊤ := by
        intro htop
        rw [htop, ENat.toENNReal_top] at hvo_le
        exact ENNReal.natCast_ne_top M (top_unique hvo_le)
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hvo_ne_top
      have hm_le : m ≤ M := by
        rw [← hm] at hvo_le
        exact_mod_cast hvo_le
      have hm_ne : m ≠ M := by
        intro hmeq
        exact hno q hq E hE (by change vo = (M : ℕ∞); rw [← hm, hmeq])
      have hm_sub : m ≤ M - 1 := by omega
      rw [← hm]
      exact_mod_cast hm_sub
    have hM_le_sub : M ≤ M - 1 := Nat.cast_le.mp hle_sub
    omega
  obtain ⟨hρp_def, hρp_cd, hρp_E⟩ := hρ_all p hp
  obtain ⟨hslice, hsum_lo, hjet⟩ := hρp_E E hE
  let V : Submodule ℂ (Cn n) := LinearMap.range E.toLinearMap
  have hE_norm : ∀ ζ : Cn k, ‖E ζ‖ = ‖ζ‖ := fun ζ => by
    simpa [dist_zero_right, map_zero] using hE.dist_eq ζ 0
  have hfinV : Module.finrank ℂ V = k := by
    dsimp [V]
    rw [LinearMap.finrank_range_of_inj hE.injective]
    simp [Cn]
  -- Step 2: Complex tangency when `k < n`.
  have htanV : k < n → ∀ w ∈ V, ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0 := by
    intro hkn_lt w hwV
    have h2M_enn : (2 : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
      rw [hM_eq]
      exact two_le_maxPlaneType hn hkn_lt hb hD
    have h2M : 2 ≤ M := by exact_mod_cast h2M_enn
    have hsd_def : IsLocalDefiningFunction ∞ Ω p (signedDist Ω) := by
      refine ⟨tubularNbhd Ω r_sd, tubularNbhd_mem_nhds hr_sd_pos hp, hcd_sd, ?_, ?_⟩
      · intro x _
        exact (signedDist_neg_iff hD.isOpen ⟨p, hp⟩ x).symm
      · intro hfd0
        have hp_tub : p ∈ tubularNbhd Ω r_sd := frontier_subset_tubularNbhd hr_sd_pos hp
        have hnorm1 : ‖realGrad (signedDist Ω) p‖ = 1 := hgrad_sd p hp_tub
        rw [realGrad, hfd0, realLinearToVec_zero, norm_zero] at hnorm1
        norm_num at hnorm1
    have hvo_sd : planeVanishingOrder (fun ζ : Cn k => signedDist Ω (p + E ζ)) = (M : ℕ∞) := by
      rw [← (Cited.definingFunction_order_independent Ω p (ρ p) (signedDist Ω) hρp_def hsd_def).2
        k E, hvo_M]
    have h2_sd : (2 : ℕ∞) ≤ planeVanishingOrder (fun ζ : Cn k => signedDist Ω (p + E ζ)) := by
      rw [hvo_sd]
      exact_mod_cast h2M
    have hfd_comp0 : fderiv ℝ (fun ζ : Cn k => signedDist Ω (p + E ζ)) 0 = 0 :=
      (two_le_planeVanishingOrder_iff.mp h2_sd).2
    have hE_fd : HasFDerivAt (fun ζ : Cn k => p + E ζ) (E.restrictScalars ℝ) 0 :=
      (hasFDerivAt_const_add_iff p).mpr ((E.restrictScalars ℝ).hasFDerivAt (x := (0 : Cn k)))
    have hsd_fd : HasFDerivAt (signedDist Ω) (fderiv ℝ (signedDist Ω) p) (p + E 0) := by
      simpa only [map_zero, add_zero] using hsd_def.differentiableAt.hasFDerivAt
    have hchain : ∀ ζ : Cn k, fderiv ℝ (signedDist Ω) p (E ζ) = 0 := by
      intro ζ
      have hcomp := hsd_fd.comp (0 : Cn k) hE_fd
      have h0 := congr_arg (fun L => L ζ) hfd_comp0
      rw [show (fun ζ : Cn k => signedDist Ω (p + E ζ)) =
        signedDist Ω ∘ (fun ζ : Cn k => p + E ζ) from rfl, hcomp.fderiv] at h0
      simpa using h0
    obtain ⟨ζ₀, rfl⟩ := hwV
    have hre : (⟪outwardUnitNormal Ω p, E ζ₀⟫_ℂ).re = 0 := by
      change (⟪realGrad (signedDist Ω) p, E ζ₀⟫_ℂ).re = 0
      rw [re_inner_realGrad]
      exact hchain ζ₀
    have him : (⟪outwardUnitNormal Ω p, E ζ₀⟫_ℂ).im = 0 := by
      have hI := hchain ((-Complex.I) • ζ₀)
      rw [ContinuousLinearMap.map_smul, ← re_inner_realGrad] at hI
      change (⟪outwardUnitNormal Ω p, (-Complex.I) • E ζ₀⟫_ℂ).re = 0 at hI
      rw [inner_smul_right] at hI
      simpa [Complex.mul_re] using hI
    exact Complex.ext hre him
  -- Step 3: Pure-power Taylor jet `J_{p, E}(R) = a * R ^ M`.
  let G : Cn k → ℝ := fun ζ => ρ p (p + E ζ)
  have hvan_lt : ∀ m < M, iteratedFDeriv ℝ m G 0 = 0 :=
    natCast_le_planeVanishingOrder_iff.mp hvo_M.symm.le
  let j₀ : Fin M := ⟨M - 1, Nat.sub_lt hM1 zero_lt_one⟩
  have hj₀_add : j₀.1 + 1 = M := by dsimp [j₀]; omega
  let a : ℝ := ‖iteratedFDeriv ℝ M G 0‖
  have hsum_eq : (∑ j : Fin M, ‖iteratedFDeriv ℝ (j.1 + 1) G 0‖) = a := by
    rw [Finset.sum_eq_single j₀]
    · dsimp only [a]; rw [hj₀_add]
    · intro j _ hj_ne
      have hj_lt : j.1 + 1 < M := by
        have : j.1 ≠ M - 1 := fun h => hj_ne (Fin.ext h)
        omega
      simp [hvan_lt (j.1 + 1) hj_lt]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j₀))
  have ha_pos : 0 < a := hc₁_pos.trans_le (hsum_eq ▸ hsum_lo)
  have hJ_eq : ∀ R : ℝ,
      (∑ j : Fin M, ‖iteratedFDeriv ℝ (j.1 + 1) G 0‖ * R ^ (j.1 + 1)) = a * R ^ M := by
    intro R
    rw [Finset.sum_eq_single j₀]
    · dsimp only [a]; rw [hj₀_add]
    · intro j _ hj_ne
      have hj_lt : j.1 + 1 < M := by
        have : j.1 ≠ M - 1 := fun h => hj_ne (Fin.ext h)
        omega
      simp [hvan_lt (j.1 + 1) hj_lt]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j₀))
  -- Step 4: Explicit constants `c_lo`, `C_hi`, and depth threshold `r_max`.
  have hM_toReal : (maxPlaneType Ω k).toReal = (M : ℝ) := by
    rw [← hM_eq, ENNReal.toReal_natCast]
  have hM_real_pos : (0 : ℝ) < M := by exact_mod_cast (Nat.pos_of_ne_zero (by omega))
  have hC_jet_pos : 0 < C_jet := hc_jet_pos.trans_le hcC_jet
  let u_lo : ℝ := 1 / (2 * C_jet * a)
  let u_hi : ℝ := 2 / (c_jet * a)
  have hu_lo_pos : 0 < u_lo := by dsimp [u_lo]; positivity
  have hu_hi_pos : 0 < u_hi := by dsimp [u_hi]; positivity
  have hu_le : u_lo ≤ u_hi := by
    dsimp [u_lo, u_hi]
    have h1 : 1 / (2 * C_jet * a) ≤ 1 / (c_jet * a) := by
      refine one_div_le_one_div_of_le (mul_pos hc_jet_pos ha_pos) ?_
      nlinarith
    have h2 : 1 / (c_jet * a) ≤ 2 / (c_jet * a) :=
      div_le_div_of_nonneg_right (by norm_num) (mul_pos hc_jet_pos ha_pos).le
    exact h1.trans h2
  let c_lo : ℝ := u_lo ^ (1 / (M : ℝ))
  let C_hi : ℝ := u_hi ^ (1 / (M : ℝ))
  have hc_lo_pos : 0 < c_lo := Real.rpow_pos_of_pos hu_lo_pos _
  have hC_hi_pos : 0 < C_hi := Real.rpow_pos_of_pos hu_hi_pos _
  have hc_le_C : c_lo ≤ C_hi :=
    Real.rpow_le_rpow hu_lo_pos.le hu_le (div_nonneg zero_le_one hM_real_pos.le)
  let r_max : ℝ :=
    min Rstar (min (r_sd / 2) (min ((Rstar / c_lo) ^ M) ((Rstar / (2 * C_hi)) ^ M)))
  have hr_max_pos : 0 < r_max := by
    refine lt_min hRstar_pos (lt_min (half_pos hr_sd_pos) (lt_min ?_ ?_))
    · exact pow_pos (div_pos hRstar_pos hc_lo_pos) M
    · exact pow_pos (div_pos hRstar_pos (by positivity)) M
  refine ⟨p, V, r_max, c_lo, C_hi, hp, hfinV, htanV, hr_max_pos, hc_lo_pos, hc_le_C, ?_⟩
  intro r hr_pos hr_le
  rw [hM_toReal]
  have hr_Rstar : r ≤ Rstar := hr_le.trans (min_le_left _ _)
  have hr_sd_lt : r < r_sd :=
    (hr_le.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hr_sd_pos)
  have hr_clo : r ≤ (Rstar / c_lo) ^ M :=
    hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hr_Chi : r ≤ (Rstar / (2 * C_hi)) ^ M :=
    hr_le.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  set z := normalCollarPt Ω p r
  have hz : z ∈ Ω := normalCollarPt_mem hD.isOpen hray_sd hp hr_pos hr_sd_lt
  -- Equivalence between slice ball in `V` and pullback ball under `E`.
  have hV_iff_E : ∀ R : ℝ,
      (∀ w ∈ V, ‖w‖ < R → z + w ∈ Ω) ↔ (∀ ζ : Cn k, ‖ζ‖ < R → z + E ζ ∈ Ω) := by
    intro R
    constructor
    · intro h ζ hζ
      exact h (E ζ) ⟨ζ, rfl⟩ (by rwa [hE_norm])
    · rintro h _ ⟨ζ, rfl⟩ hζ
      exact h ζ (by rwa [← hE_norm])
  -- Nonemptiness and boundedness above of the planeRadius defining set `SV`.
  let SV : Set ℝ := {R : ℝ | 0 < R ∧ ∀ w ∈ V, ‖w‖ < R → z + w ∈ Ω}
  let e₀ : Cn k := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℂ)
  have he₀_norm : ‖E e₀‖ = 1 := by simp [hE_norm, e₀]
  have he₀_ne : E e₀ ≠ 0 := norm_ne_zero_iff.mp (he₀_norm ▸ one_ne_zero)
  have hSV_bdd : BddAbove SV := by
    let Sv : Set ℝ := {R : ℝ | 0 < R ∧ ∀ ζ : ℂ, ‖ζ‖ < R → z + (ζ / (‖E e₀‖ : ℂ)) • E e₀ ∈ Ω}
    have hSv_bdd : BddAbove Sv := bddAbove_dirRadius_set_of_isBounded (z := z) hb he₀_ne
    refine hSv_bdd.mono ?_
    rintro R ⟨hR_pos, hR_mem⟩
    refine ⟨hR_pos, fun ζ hζ => hR_mem _ (V.smul_mem _ ⟨e₀, rfl⟩) ?_⟩
    rwa [norm_smul, norm_div, he₀_norm, Complex.ofReal_one, norm_one, div_one, mul_one]
  -- Continuity and boundedness of `G` on `closedBall 0 R` for `0 < R ≤ Rstar`.
  have hG_bdd : ∀ R : ℝ, 0 < R → R ≤ Rstar → BddAbove (G '' Metric.closedBall 0 R) := by
    intro R _ hR_le
    have hmaps : Set.MapsTo (fun ζ : Cn k => p + E ζ)
        (Metric.closedBall 0 R) (Metric.ball p (2 * Rstar)) := by
      intro ζ hζ
      rw [Metric.mem_closedBall, dist_zero_right] at hζ
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hE_norm]
      linarith
    have hcontG : ContinuousOn G (Metric.closedBall 0 R) :=
      hρp_cd.continuousOn.comp (continuous_const.add E.continuous).continuousOn hmaps
    exact ((isCompact_closedBall (0 : Cn k) R).image_of_continuousOn hcontG).bddAbove
  -- Lower bound: `R₁ = c_lo * r ^ (1 / M) ∈ SV`.
  set R₁ : ℝ := c_lo * r ^ (1 / (M : ℝ))
  have hR₁_pos : 0 < R₁ := mul_pos hc_lo_pos (Real.rpow_pos_of_pos hr_pos _)
  have hR₁_le_Rstar : R₁ ≤ Rstar := by
    have hrpow_le : r ^ (1 / (M : ℝ)) ≤ Rstar / c_lo := by
      calc r ^ (1 / (M : ℝ))
          ≤ ((Rstar / c_lo) ^ M) ^ (1 / (M : ℝ)) :=
            Real.rpow_le_rpow hr_pos.le hr_clo (div_nonneg zero_le_one hM_real_pos.le)
        _ = Rstar / c_lo := thm41_rpow_inv_pow (div_nonneg hRstar_pos.le hc_lo_pos.le) hM1
    calc R₁ = c_lo * r ^ (1 / (M : ℝ)) := rfl
      _ ≤ c_lo * (Rstar / c_lo) := mul_le_mul_of_nonneg_left hrpow_le hc_lo_pos.le
      _ = Rstar := mul_div_cancel₀ Rstar hc_lo_pos.ne'
  have hR₁_pow : C_jet * (a * R₁ ^ M) = r / 2 := by
    have hc_pow : c_lo ^ M = u_lo := thm41_pow_rpow_inv hu_lo_pos.le hM1
    have hr_pow : (r ^ (1 / (M : ℝ))) ^ M = r := thm41_pow_rpow_inv hr_pos.le hM1
    calc C_jet * (a * R₁ ^ M)
        = C_jet * (a * (c_lo ^ M * (r ^ (1 / (M : ℝ))) ^ M)) := by rw [mul_pow]
      _ = C_jet * (a * (u_lo * r)) := by rw [hc_pow, hr_pow]
      _ = r / 2 := by
          dsimp [u_lo]
          field_simp [hC_jet_pos.ne', ha_pos.ne']
  have hR₁_mem : R₁ ∈ SV := by
    refine ⟨hR₁_pos, (hV_iff_E R₁).mpr ((hslice r R₁ hr_pos hr_Rstar hR₁_pos hR₁_le_Rstar).mpr ?_)⟩
    intro ζ hζ
    have hζ_cb : ζ ∈ Metric.closedBall (0 : Cn k) R₁ :=
      Metric.ball_subset_closedBall (by simpa [Metric.mem_ball, dist_zero_right] using hζ)
    have hle_sup : G ζ ≤ sSup (G '' Metric.closedBall 0 R₁) :=
      le_csSup (hG_bdd R₁ hR₁_pos hR₁_le_Rstar) (Set.mem_image_of_mem G hζ_cb)
    have hsup_le : sSup (G '' Metric.closedBall 0 R₁) ≤ r / 2 := by
      have h := (hjet R₁ hR₁_pos hR₁_le_Rstar).2
      rwa [hJ_eq R₁, hR₁_pow] at h
    linarith
  have hlo_bound : R₁ ≤ planeRadius Ω z V := le_csSup hSV_bdd hR₁_mem
  -- Upper bound: every `R ∈ SV` satisfies `R ≤ R₂ = C_hi * r ^ (1 / M)`.
  set R₂ : ℝ := C_hi * r ^ (1 / (M : ℝ))
  have hR₂_pos : 0 < R₂ := mul_pos hC_hi_pos (Real.rpow_pos_of_pos hr_pos _)
  have hR₂_le_half : R₂ ≤ Rstar / 2 := by
    have h2Chi_pos : 0 < 2 * C_hi := by positivity
    have hrpow_le : r ^ (1 / (M : ℝ)) ≤ Rstar / (2 * C_hi) := by
      calc r ^ (1 / (M : ℝ))
          ≤ ((Rstar / (2 * C_hi)) ^ M) ^ (1 / (M : ℝ)) :=
            Real.rpow_le_rpow hr_pos.le hr_Chi (div_nonneg zero_le_one hM_real_pos.le)
        _ = Rstar / (2 * C_hi) := thm41_rpow_inv_pow (div_nonneg hRstar_pos.le h2Chi_pos.le) hM1
    calc R₂ = C_hi * r ^ (1 / (M : ℝ)) := rfl
      _ ≤ C_hi * (Rstar / (2 * C_hi)) := mul_le_mul_of_nonneg_left hrpow_le hC_hi_pos.le
      _ = Rstar / 2 := by field_simp [hC_hi_pos.ne']
  have hR₂_le_Rstar : R₂ ≤ Rstar := hR₂_le_half.trans (half_le_self hRstar_pos.le)
  have hR₂_pow : c_jet * (a * R₂ ^ M) = 2 * r := by
    have hC_pow : C_hi ^ M = u_hi := thm41_pow_rpow_inv hu_hi_pos.le hM1
    have hr_pow : (r ^ (1 / (M : ℝ))) ^ M = r := thm41_pow_rpow_inv hr_pos.le hM1
    calc c_jet * (a * R₂ ^ M)
        = c_jet * (a * (C_hi ^ M * (r ^ (1 / (M : ℝ))) ^ M)) := by rw [mul_pow]
      _ = c_jet * (a * (u_hi * r)) := by rw [hC_pow, hr_pow]
      _ = 2 * r := by
          dsimp [u_hi]
          field_simp [hc_jet_pos.ne', ha_pos.ne']
  have hhi_bound : planeRadius Ω z V ≤ R₂ := by
    refine csSup_le ⟨R₁, hR₁_mem⟩ ?_
    rintro R ⟨hR_pos, hR_mem⟩
    by_contra! hgt
    let R' : ℝ := min R Rstar
    have hR'_pos : 0 < R' := lt_min hR_pos hRstar_pos
    have hR'_le : R' ≤ Rstar := min_le_right _ _
    have hR₂_lt_R' : R₂ < R' := lt_min hgt (hR₂_le_half.trans_lt (half_lt_self hRstar_pos))
    have hE_R' : ∀ ζ : Cn k, ‖ζ‖ < R' → z + E ζ ∈ Ω := by
      intro ζ hζ
      exact (hV_iff_E R).mp hR_mem ζ (hζ.trans_le (min_le_left _ _))
    have hG_lt_r : ∀ ζ : Cn k, ‖ζ‖ < R' → G ζ < r :=
      (hslice r R' hr_pos hr_Rstar hR'_pos hR'_le).mp hE_R'
    have hcb_ne : (G '' Metric.closedBall (0 : Cn k) R₂).Nonempty :=
      ⟨G 0, Set.mem_image_of_mem G (Metric.mem_closedBall_self hR₂_pos.le)⟩
    have hsup_le_r : sSup (G '' Metric.closedBall 0 R₂) ≤ r := by
      refine csSup_le hcb_ne ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right] at hζ
      exact (hG_lt_r ζ (hζ.trans_lt hR₂_lt_R')).le
    have h2r_le : 2 * r ≤ sSup (G '' Metric.closedBall 0 R₂) := by
      have h := (hjet R₂ hR₂_pos hR₂_le_Rstar).1
      rwa [hJ_eq R₂, hR₂_pow] at h
    linarith
  exact ⟨hlo_bound, hhi_bound⟩

private theorem thm41_sharp_exponent_core {n : ℕ} (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω)
    (hcs : HasComplexSupports Ω) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hM : maxPlaneType Ω k < ⊤) :
    ∃ rstar : ℝ, 0 < rstar ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
      (∃ C : ℝ, 0 < C ∧
        ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
          ∀ s t : ℝ, 0 ≤ s → s ≤ t →
            collarTransverseGauge Ω r₀ k s p v ≤
              C * Real.exp (-(1 / (maxPlaneType Ω k).toReal) * (t - s)) *
                collarTransverseGauge Ω r₀ k t p v) ∧
      (∀ lam : ℝ, 1 / (maxPlaneType Ω k).toReal < lam →
        ¬ ∃ C : ℝ, 0 < C ∧
          ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
            ∀ s t : ℝ, 0 ≤ s → s ≤ t →
              collarTransverseGauge Ω r₀ k s p v ≤
                C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ k t p v) := by
  have hn : 1 ≤ n := hk1.trans hkn
  have hC2 : HasCkBoundary 2 Ω := hs.hasCkBoundary_of_le (by simp)
  obtain ⟨r_45, C_45, hr_45, hC_45, hexp_45⟩ :=
    prop_4_5_collar Ω hb hD hs hcs k hk1 hkn hM
  obtain ⟨r_26, C_26, _, hr_26, hC_26, _, hall_26⟩ := lem_2_6 Ω hb hD hC2 hcs
  obtain ⟨r_sd, hr_sd, _, hgrad_sd, hray_sd, _⟩ :=
    Cited.signedDist_contDiff hn 2 le_rfl Ω hb hD (by simpa using hC2)
  let rstar : ℝ := min r_45 (min r_26 (r_sd / 2))
  have hrstar : 0 < rstar := lt_min hr_45 (lt_min hr_26 (half_pos hr_sd))
  refine ⟨rstar, hrstar, fun r₀ hr₀_pos hr₀_le => ?_⟩
  have hr₀_45 : r₀ ≤ r_45 := hr₀_le.trans (min_le_left _ _)
  have hr₀_26 : r₀ ≤ r_26 := hr₀_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₀_sd : r₀ < r_sd :=
    (hr₀_le.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt (half_lt_self hr_sd)
  obtain ⟨_, _, h26_r₀⟩ := hall_26 r₀ hr₀_pos hr₀_26
  refine ⟨?_, ?_⟩
  · refine ⟨C_45, hC_45, fun p hp v hv s t hs_nn hst => ?_⟩
    have h := hexp_45 r₀ hr₀_pos hr₀_45 p hp v hv s t hs_nn hst
    have hexp_eq : -(1 / (maxPlaneType Ω k).toReal) * (t - s) =
        -(t - s) / (maxPlaneType Ω k).toReal := by ring
    rwa [hexp_eq]
  · intro lam hlam ⟨C, hC_pos, hexp⟩
    set M_real : ℝ := (maxPlaneType Ω k).toReal
    have h1_le_M : (1 : ℝ) ≤ M_real := by
      have h := ENNReal.toReal_mono hM.ne (one_le_maxPlaneType hn hkn hb hD)
      simpa [M_real] using h
    have hM_pos : 0 < M_real := zero_lt_one.trans_le h1_le_M
    have hδ_pos : 0 < lam - 1 / M_real := sub_pos.mpr hlam
    rcases Nat.lt_or_eq_of_le hkn with hkn_lt | rfl
    · -- Case 1: `k < n`, use maximal-contact plane radius `(4.12)`.
      obtain ⟨p, V, r_max, c_pl, _, hp, hfinV, htanV, hr_max_pos, hc_pl_pos, _, hrad_bounds⟩ :=
        thm41_maximal_plane_radius_core Ω hb hD hs hcs k hk1 hkn hM
      have hV_ne_bot : V ≠ ⊥ := by
        intro hbot
        rw [hbot, finrank_bot] at hfinV
        omega
      obtain ⟨w₀, hw₀V, hw₀_ne⟩ := V.exists_mem_ne_zero_of_ne_bot hV_ne_bot
      have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
      let v : Cn n := ((‖w₀‖ : ℂ)⁻¹) • w₀
      have hvV : v ∈ V := V.smul_mem _ hw₀V
      have hv_norm : ‖v‖ = 1 := by
        dsimp [v]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw₀_pos.le,
          inv_mul_cancel₀ hw₀_pos.ne']
      have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm ▸ one_ne_zero)
      have hv_tan : (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 := by
        rw [htanV hkn_lt v hvV, Complex.zero_re]
      have h0_pos : 0 < collarTransverseGauge Ω r₀ k 0 p v :=
        thm41_collarTransverseGauge_pos hb hD hr₀_pos hr₀_sd hC_26 hray_sd hk1 hkn hp hv_ne
          le_rfl (fun r hr1 hr2 => ((h26_r₀ p hp k hk1 hkn v hv_tan).1 r hr1 hr2).1)
      set h0 : ℝ := collarTransverseGauge Ω r₀ k 0 p v
      have hr₀_rpow_pos : 0 < r₀ ^ (1 / M_real) := Real.rpow_pos_of_pos hr₀_pos _
      let K₁ : ℝ := C * C_26 * (c_pl * r₀ ^ (1 / M_real))⁻¹
      have hK₁_pos : 0 < K₁ := by
        dsimp [K₁]
        have : 0 < C_26 := zero_lt_one.trans_le hC_26
        positivity
      let t : ℝ := max (r₀ / r_max) ((2 * K₁ / h0) / (lam - 1 / M_real))
      have ht_pos : 0 < t := lt_of_lt_of_le (div_pos hr₀_pos hr_max_pos) (le_max_left _ _)
      set r : ℝ := r₀ * Real.exp (-t)
      have hr_pos : 0 < r := mul_pos hr₀_pos (Real.exp_pos (-t))
      have hr_le_r₀ : r ≤ r₀ :=
        mul_le_of_le_one_right hr₀_pos.le (Real.exp_le_one_iff.mpr (by linarith))
      have hr_le_rmax : r ≤ r_max := by
        have ht_ge : r₀ / r_max ≤ t := le_max_left _ _
        have hexp_gt : r₀ / r_max < Real.exp t := by
          linarith [Real.add_one_le_exp t]
        have hmul : r₀ < Real.exp t * r_max := (div_lt_iff₀ hr_max_pos).mp hexp_gt
        dsimp [r]
        rw [Real.exp_neg, ← div_eq_mul_inv]
        exact (div_le_iff₀ (Real.exp_pos t)).mpr (by linarith)
      have hp_r : normalCollarPt Ω p r ∈ Ω :=
        normalCollarPt_mem hD.isOpen hray_sd hp hr_pos (hr_le_r₀.trans_lt hr₀_sd)
      have hpl_lo : c_pl * r ^ (1 / M_real) ≤ planeRadius Ω (normalCollarPt Ω p r) V :=
        (hrad_bounds r hr_pos hr_le_rmax).1
      have hkdir_lo : c_pl * r ^ (1 / M_real) ≤ kDirRadius Ω k (normalCollarPt Ω p r) v :=
        hpl_lo.trans (thm41_planeRadius_le_kDirRadius hD.isOpen hb hp_r hv_ne hfinV hvV)
      have hcr_pos : 0 < c_pl * r ^ (1 / M_real) :=
        mul_pos hc_pl_pos (Real.rpow_pos_of_pos hr_pos _)
      have hq_hi : truncDirGauge Ω k (normalCollarPt Ω p r) v ≤
          (c_pl * r₀ ^ (1 / M_real))⁻¹ * Real.exp ((1 / M_real) * t) := by
        have hr_rpow : r ^ (1 / M_real) =
            r₀ ^ (1 / M_real) * Real.exp (-((1 / M_real) * t)) := by
          dsimp [r]
          rw [Real.mul_rpow hr₀_pos.le (Real.exp_pos _).le, ← Real.exp_mul]
          congr 2
          ring
        calc truncDirGauge Ω k (normalCollarPt Ω p r) v
            = 1 / kDirRadius Ω k (normalCollarPt Ω p r) v := by
              rw [truncDirGauge, hv_norm]
          _ ≤ 1 / (c_pl * r ^ (1 / M_real)) :=
              div_le_div_of_nonneg_left zero_le_one hcr_pos hkdir_lo
          _ = (c_pl * r₀ ^ (1 / M_real))⁻¹ * Real.exp ((1 / M_real) * t) := by
              rw [hr_rpow, ← mul_assoc, one_div, mul_inv_rev, Real.exp_neg, inv_inv, mul_comm]
      have hHt_hi : collarTransverseGauge Ω r₀ k t p v ≤
          C_26 * ((c_pl * r₀ ^ (1 / M_real))⁻¹ * Real.exp ((1 / M_real) * t)) := by
        exact (((h26_r₀ p hp k hk1 hkn v hv_tan).1 r hr_pos hr_le_r₀).2).trans
          (mul_le_mul_of_nonneg_left hq_hi (zero_le_one.trans hC_26))
      have h0_le : h0 ≤ K₁ * Real.exp (-((lam - 1 / M_real) * t)) := by
        calc h0
            ≤ C * Real.exp (-lam * (t - 0)) * collarTransverseGauge Ω r₀ k t p v :=
              hexp p hp v hv_tan 0 t le_rfl ht_pos.le
          _ ≤ C * Real.exp (-lam * (t - 0)) *
              (C_26 * ((c_pl * r₀ ^ (1 / M_real))⁻¹ * Real.exp ((1 / M_real) * t))) :=
              mul_le_mul_of_nonneg_left hHt_hi (mul_nonneg hC_pos.le (Real.exp_pos _).le)
          _ = K₁ * (Real.exp (-lam * t) * Real.exp ((1 / M_real) * t)) := by
              dsimp [K₁]
              rw [sub_zero]
              ring
          _ = K₁ * Real.exp (-((lam - 1 / M_real) * t)) := by
              rw [← Real.exp_add]
              congr 2
              ring
      have hK₁_lt : K₁ * Real.exp (-((lam - 1 / M_real) * t)) < h0 := by
        have ht_ge : (2 * K₁ / h0) / (lam - 1 / M_real) ≤ t := le_max_right _ _
        have hprod_ge : 2 * K₁ / h0 ≤ (lam - 1 / M_real) * t := by
          have := (div_le_iff₀ hδ_pos).mp ht_ge
          linarith
        have hexp_gt : 2 * K₁ / h0 < Real.exp ((lam - 1 / M_real) * t) := by
          linarith [Real.add_one_le_exp ((lam - 1 / M_real) * t)]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
        have h2K₁ : 2 * K₁ < h0 * Real.exp ((lam - 1 / M_real) * t) := by
          have := (div_lt_iff₀ h0_pos).mp hexp_gt
          linarith
        linarith
      linarith
    · -- Case 2: `k = n`, `maxPlaneType Ω n = 1` and `v = I • ν(p) ∈ T_p ∂Ω`.
      have hM_one : M_real = 1 := by
        dsimp [M_real]
        rw [maxPlaneType_self_eq_one hn hb hD hs, ENNReal.toReal_one]
      have hδ1_pos : 0 < lam - 1 := by simpa [hM_one] using hδ_pos
      obtain ⟨p, hp⟩ := frontier_nonempty_of_isBounded_isDomain hn hb hD
      set ν := outwardUnitNormal Ω p
      have hν_norm : ‖ν‖ = 1 := hgrad_sd p (frontier_subset_tubularNbhd hr_sd hp)
      let v : Cn k := Complex.I • ν
      have hv_norm : ‖v‖ = 1 := by
        dsimp [v]
        rw [norm_smul, Complex.norm_I, one_mul, hν_norm]
      have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp (hv_norm ▸ one_ne_zero)
      have hv_tan : (⟪ν, v⟫_ℂ).re = 0 := by
        dsimp [v]
        rw [inner_smul_right, inner_self_eq_norm_sq_to_K, hν_norm]
        simp
      have h0_pos : 0 < collarTransverseGauge Ω r₀ k 0 p v :=
        thm41_collarTransverseGauge_pos hb hD hr₀_pos hr₀_sd hC_26 hray_sd hk1 le_rfl hp hv_ne
          le_rfl (fun r hr1 hr2 => ((h26_r₀ p hp k hk1 le_rfl v hv_tan).1 r hr1 hr2).1)
      set h0 : ℝ := collarTransverseGauge Ω r₀ k 0 p v
      let K₁ : ℝ := C * C_26 * r₀⁻¹
      have hK₁_pos : 0 < K₁ := by
        dsimp [K₁]
        have : 0 < C_26 := zero_lt_one.trans_le hC_26
        positivity
      let t : ℝ := (2 * K₁ / h0) / (lam - 1)
      have ht_pos : 0 < t := by dsimp [t]; positivity
      set r : ℝ := r₀ * Real.exp (-t)
      have hr_pos : 0 < r := mul_pos hr₀_pos (Real.exp_pos (-t))
      have hr_le_r₀ : r ≤ r₀ :=
        mul_le_of_le_one_right hr₀_pos.le (Real.exp_le_one_iff.mpr (by linarith))
      have hp_r : normalCollarPt Ω p r ∈ Ω :=
        normalCollarPt_mem hD.isOpen hray_sd hp hr_pos (hr_le_r₀.trans_lt hr₀_sd)
      have hbdist_r : bdist Ω (normalCollarPt Ω p r) = r :=
        bdist_normalCollarPt hray_sd hp hr_pos.le (hr_le_r₀.trans_lt hr₀_sd)
      have hq_hi : truncDirGauge Ω k (normalCollarPt Ω p r) v ≤ r₀⁻¹ * Real.exp t := by
        calc truncDirGauge Ω k (normalCollarPt Ω p r) v
            ≤ ‖v‖ / bdist Ω (normalCollarPt Ω p r) :=
              (thm41_truncDirGauge_bounds hD.isOpen hb hk1 le_rfl hp_r v).2.1
          _ = 1 / (r₀ * Real.exp (-t)) := by rw [hv_norm, hbdist_r]
          _ = r₀⁻¹ * Real.exp t := by
              rw [one_div, mul_inv_rev, Real.exp_neg, inv_inv, mul_comm]
      have hHt_hi : collarTransverseGauge Ω r₀ k t p v ≤ C_26 * (r₀⁻¹ * Real.exp t) := by
        exact (((h26_r₀ p hp k hk1 le_rfl v hv_tan).1 r hr_pos hr_le_r₀).2).trans
          (mul_le_mul_of_nonneg_left hq_hi (zero_le_one.trans hC_26))
      have h0_le : h0 ≤ K₁ * Real.exp (-((lam - 1) * t)) := by
        calc h0
            ≤ C * Real.exp (-lam * (t - 0)) * collarTransverseGauge Ω r₀ k t p v :=
              hexp p hp v hv_tan 0 t le_rfl ht_pos.le
          _ ≤ C * Real.exp (-lam * (t - 0)) * (C_26 * (r₀⁻¹ * Real.exp t)) :=
              mul_le_mul_of_nonneg_left hHt_hi (mul_nonneg hC_pos.le (Real.exp_pos _).le)
          _ = K₁ * (Real.exp (-lam * t) * Real.exp t) := by
              dsimp [K₁]
              rw [sub_zero]
              ring
          _ = K₁ * Real.exp (-((lam - 1) * t)) := by
              rw [← Real.exp_add]
              congr 2
              ring
      have hK₁_lt : K₁ * Real.exp (-((lam - 1) * t)) < h0 := by
        have hprod_eq : (lam - 1) * t = 2 * K₁ / h0 := by
          dsimp [t]
          field_simp [hδ1_pos.ne']
        have hexp_gt : 2 * K₁ / h0 < Real.exp ((lam - 1) * t) := by
          linarith [Real.add_one_le_exp ((lam - 1) * t), hprod_eq]
        rw [Real.exp_neg, ← div_eq_mul_inv, div_lt_iff₀ (Real.exp_pos _)]
        have h2K₁ : 2 * K₁ < h0 * Real.exp ((lam - 1) * t) := by
          have := (div_lt_iff₀ h0_pos).mp hexp_gt
          linarith
        linarith
      linarith

private theorem thm41_two_depth_core {n : ℕ} (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω)
    (hcs : HasComplexSupports Ω) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hM : maxPlaneType Ω k < ⊤) :
    ∃ rstar C' : ℝ, 0 < rstar ∧ 0 < C' ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
      ∀ p ∈ frontier Ω, ∀ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k →
        ∀ r u : ℝ, 0 < r → r ≤ u → u ≤ r₀ →
          planeRadius Ω (normalCollarPt Ω p r) V ≤
            C' * (r / u) ^ (1 / (maxPlaneType Ω k).toReal) *
              planeRadius Ω (normalCollarPt Ω p u) V := by
  obtain ⟨rstar, C', hrstar, hC', hrad⟩ := prop_4_5_radius Ω hb hD hs hcs k hk1 hkn hM
  exact ⟨rstar, C', hrstar, hC', fun r₀ _ hr₀_le p hp V hV r u hr hru hur₀ =>
    hrad p hp V hV r u hr hru (hur₀.trans hr₀_le)⟩

private theorem thm41_main_core {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ rstar : ℝ, 0 < rstar ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
      ((maxPlaneType Ω k < ⊤ ↔
          ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧
            ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
              ∀ s t : ℝ, 0 ≤ s → s ≤ t →
                collarTransverseGauge Ω r₀ k s p v ≤
                  C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ k t p v) ∧
       (maxPlaneType Ω k < ⊤ ↔
          ∃ A : ℝ, 0 < A ∧
            ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
              ∀ t : ℝ, 0 ≤ t →
                (∫ s in (0 : ℝ)..t, collarTransverseGauge Ω r₀ k s p v) ≤
                  A * collarTransverseGauge Ω r₀ k t p v) ∧
       (maxPlaneType Ω k < ⊤ ↔ IsGromovHyperbolicFor (truncDirGaugeDist Ω k) Ω) ∧
       (maxPlaneType Ω k < ⊤ →
          (∃ C : ℝ, 0 < C ∧
            ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
              ∀ s t : ℝ, 0 ≤ s → s ≤ t →
                collarTransverseGauge Ω r₀ k s p v ≤
                  C * Real.exp (-(1 / (maxPlaneType Ω k).toReal) * (t - s)) *
                    collarTransverseGauge Ω r₀ k t p v) ∧
          (∀ lam : ℝ, 1 / (maxPlaneType Ω k).toReal < lam →
            ¬ ∃ C : ℝ, 0 < C ∧
              ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
                ∀ s t : ℝ, 0 ≤ s → s ≤ t →
                  collarTransverseGauge Ω r₀ k s p v ≤
                    C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ k t p v) ∧
          (∃ C' : ℝ, 0 < C' ∧
            ∀ p ∈ frontier Ω, ∀ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k →
              ∀ r u : ℝ, 0 < r → r ≤ u → u ≤ r₀ →
                planeRadius Ω (normalCollarPt Ω p r) V ≤
                  C' * (r / u) ^ (1 / (maxPlaneType Ω k).toReal) *
                    planeRadius Ω (normalCollarPt Ω p u) V))) := by
  classical
  have hn : 1 ≤ n := hk1.trans hkn
  have hC2 : HasCkBoundary 2 Ω := hs.hasCkBoundary_of_le (by simp)
  obtain ⟨r_sd, hr_sd, hcd_sd, hgrad_sd, hray_sd, hret_sd⟩ :=
    Cited.signedDist_contDiff hn 2 le_rfl Ω hb hD (by simpa using hC2)
  have hcd2 : ContDiffOn ℝ 2 (signedDist Ω) (tubularNbhd Ω r_sd) := by simpa using hcd_sd
  obtain ⟨r_26, C_26, L_26, hr_26, hC_26, hL_26, hall_26⟩ := lem_2_6 Ω hb hD hC2 hcs
  let r_base : ℝ := min r_26 (r_sd / 2)
  have hr_base_pos : 0 < r_base := lt_min hr_26 (half_pos hr_sd)
  let rstar : ℝ :=
    if hM : maxPlaneType Ω k < ⊤ then
      min r_base
        (min (thm41_sharp_exponent_core Ω hb hD hs hcs k hk1 hkn hM).choose
             (thm41_two_depth_core Ω hb hD hs hcs k hk1 hkn hM).choose)
    else
      r_base
  have hrstar_pos : 0 < rstar := by
    dsimp [rstar]
    split_ifs with hM
    · obtain ⟨_, hr_td_pos, _, _⟩ :=
        (thm41_two_depth_core Ω hb hD hs hcs k hk1 hkn hM).choose_spec
      exact lt_min hr_base_pos
        (lt_min (thm41_sharp_exponent_core Ω hb hD hs hcs k hk1 hkn hM).choose_spec.1 hr_td_pos)
    · exact hr_base_pos
  have hrstar_le_base : rstar ≤ r_base := by
    dsimp [rstar]
    split_ifs with hM
    · exact min_le_left _ _
    · exact le_rfl
  refine ⟨rstar, hrstar_pos, fun r₀ hr₀_pos hr₀_le => ?_⟩
  have hr₀_base : r₀ ≤ r_base := hr₀_le.trans hrstar_le_base
  have hr₀_26 : r₀ ≤ r_26 := hr₀_base.trans (min_le_left _ _)
  have hr₀_sd : r₀ < r_sd :=
    (hr₀_base.trans (min_le_right _ _)).trans_lt (half_lt_self hr_sd)
  obtain ⟨_, _, h26_r₀⟩ := hall_26 r₀ hr₀_pos hr₀_26
  have hcont_H : ContinuousOn
      (fun x : ℝ × Cn n × Cn n => collarTransverseGauge Ω r₀ k x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier Ω ×ˢ Set.univ) :=
    thm41_continuousOn_collarTransverseGauge hb hD hcs hr_sd hr₀_pos hr₀_sd hcd2 hray_sd hk1 hkn
  -- Direction `(i) → (ii)` and extra conclusions when `maxPlaneType Ω k < ⊤`.
  have h_extra : maxPlaneType Ω k < ⊤ →
      (∃ C : ℝ, 0 < C ∧
        ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
          ∀ s t : ℝ, 0 ≤ s → s ≤ t →
            collarTransverseGauge Ω r₀ k s p v ≤
              C * Real.exp (-(1 / (maxPlaneType Ω k).toReal) * (t - s)) *
                collarTransverseGauge Ω r₀ k t p v) ∧
      (∀ lam : ℝ, 1 / (maxPlaneType Ω k).toReal < lam →
        ¬ ∃ C : ℝ, 0 < C ∧
          ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
            ∀ s t : ℝ, 0 ≤ s → s ≤ t →
              collarTransverseGauge Ω r₀ k s p v ≤
                C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ k t p v) ∧
      (∃ C' : ℝ, 0 < C' ∧
        ∀ p ∈ frontier Ω, ∀ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k →
          ∀ r u : ℝ, 0 < r → r ≤ u → u ≤ r₀ →
            planeRadius Ω (normalCollarPt Ω p r) V ≤
              C' * (r / u) ^ (1 / (maxPlaneType Ω k).toReal) *
                planeRadius Ω (normalCollarPt Ω p u) V) := by
    intro hM
    have hrstar_M : rstar = min r_base
        (min (thm41_sharp_exponent_core Ω hb hD hs hcs k hk1 hkn hM).choose
             (thm41_two_depth_core Ω hb hD hs hcs k hk1 hkn hM).choose) := by
      dsimp [rstar]
      split_ifs
      rfl
    have hr₀_sharp : r₀ ≤ (thm41_sharp_exponent_core Ω hb hD hs hcs k hk1 hkn hM).choose :=
      (hr₀_le.trans_eq hrstar_M).trans ((min_le_right _ _).trans (min_le_left _ _))
    have hr₀_td : r₀ ≤ (thm41_two_depth_core Ω hb hD hs hcs k hk1 hkn hM).choose :=
      (hr₀_le.trans_eq hrstar_M).trans ((min_le_right _ _).trans (min_le_right _ _))
    obtain ⟨hsharp_pos, hsharp_neg⟩ :=
      (thm41_sharp_exponent_core Ω hb hD hs hcs k hk1 hkn hM).choose_spec.2 r₀ hr₀_pos hr₀_sharp
    obtain ⟨C', _, hC'_pos, htd⟩ :=
      (thm41_two_depth_core Ω hb hD hs hcs k hk1 hkn hM).choose_spec
    exact ⟨hsharp_pos, hsharp_neg, ⟨C', hC'_pos, htd r₀ hr₀_pos hr₀_td⟩⟩
  have hi_to_ii : maxPlaneType Ω k < ⊤ →
      ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧
        ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
          ∀ s t : ℝ, 0 ≤ s → s ≤ t →
            collarTransverseGauge Ω r₀ k s p v ≤
              C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ k t p v := by
    intro hM
    obtain ⟨⟨C, hC_pos, hexp⟩, _, _⟩ := h_extra hM
    have h1_le_M : (1 : ℝ) ≤ (maxPlaneType Ω k).toReal := by
      simpa using ENNReal.toReal_mono hM.ne (one_le_maxPlaneType hn hkn hb hD)
    have hlam_pos : 0 < 1 / (maxPlaneType Ω k).toReal :=
      div_pos zero_lt_one (zero_lt_one.trans_le h1_le_M)
    exact ⟨C, 1 / (maxPlaneType Ω k).toReal, hC_pos, hlam_pos, hexp⟩
  -- Direction `(ii) → (iii)`.
  have hnn_H : ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
      ∀ t : ℝ, 0 ≤ t → 0 ≤ collarTransverseGauge Ω r₀ k t p v := by
    intro p hp v hv t ht
    rcases eq_or_ne v 0 with rfl | hv_ne
    · have h0 := thm41_collarTransverseGauge_hom Ω r₀ k t p 0 (0 : Cn n)
      simp only [Complex.ofReal_zero, zero_smul, abs_zero, zero_mul] at h0
      exact h0.symm.le
    · exact (thm41_collarTransverseGauge_pos hb hD hr₀_pos hr₀_sd hC_26 hray_sd hk1 hkn hp hv_ne
        ht (fun r hr1 hr2 => ((h26_r₀ p hp k hk1 hkn v hv).1 r hr1 hr2).1)).le
  have hii_to_iii :
      (∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧
        ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
          ∀ s t : ℝ, 0 ≤ s → s ≤ t →
            collarTransverseGauge Ω r₀ k s p v ≤
              C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ k t p v) →
      ∃ A : ℝ, 0 < A ∧
        ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
          ∀ t : ℝ, 0 ≤ t →
            (∫ s in (0 : ℝ)..t, collarTransverseGauge Ω r₀ k s p v) ≤
              A * collarTransverseGauge Ω r₀ k t p v := by
    rintro ⟨C, lam, hC_pos, hlam_pos, hexp⟩
    exact thm41_hardy_of_expansion (collarTransverseGauge Ω r₀ k) hcont_H hnn_H hC_pos hlam_pos
      hexp
  -- Direction `(iii) → (iv)` via `(lem_3_4 ...).2.2.2`.
  have hiii_to_iv :
      (∃ A : ℝ, 0 < A ∧
        ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
          ∀ t : ℝ, 0 ≤ t →
            (∫ s in (0 : ℝ)..t, collarTransverseGauge Ω r₀ k s p v) ≤
              A * collarTransverseGauge Ω r₀ k t p v) →
      IsGromovHyperbolicFor (truncDirGaugeDist Ω k) Ω := by
    rintro ⟨A, hA_pos, hhardy⟩
    have hL_pos : 0 < L_26 := zero_lt_one.trans_le hL_26
    have hL_inv_pos : 0 < L_26⁻¹ := inv_pos.mpr hL_pos
    have hL_inv_le : L_26⁻¹ ≤ L_26 := (inv_le_one_of_one_le₀ hL_26).trans hL_26
    have hgh := (lem_3_4 hn Ω hb hD hC2).2.2.2 r₀ (truncDirGauge Ω k)
      (collarTransverseGauge Ω r₀ k) A L_26⁻¹ L_26 hr₀_pos
      ⟨r_sd, hr₀_sd, hcd2, hgrad_sd, hray_sd, hret_sd⟩
      (fun z _ a v => thm41_truncDirGauge_coe_smul Ω k z a v)
      (thm41_truncDirGauge_loc hD.isOpen hb hk1 hkn)
      hcont_H
      (fun t _ p _ v _ a => thm41_collarTransverseGauge_hom Ω r₀ k t p a v)
      (fun t ht p hp v hv hv_ne =>
        thm41_collarTransverseGauge_pos hb hD hr₀_pos hr₀_sd hC_26 hray_sd hk1 hkn hp hv_ne ht
          (fun r hr1 hr2 => ((h26_r₀ p hp k hk1 hkn v hv).1 r hr1 hr2).1))
      hA_pos hL_inv_pos hL_inv_le
      hhardy
      (fun p hp t ht v hv a => by
        have hdiff_ν : DifferentiableAt ℝ (outwardUnitNormal Ω) p :=
          differentiableAt_outwardUnitNormal le_rfl hr_sd hcd2 hp
        rw [thm41_fderiv_normalCollarMap_decomp hdiff_ν r₀ t v a]
        exact (h26_r₀ p hp k hk1 hkn v hv).2.1 t ht a)
    exact hgh.2.2
  -- Direction `(iv) → (i)` via contrapositive of `prop_4_8`.
  have hiv_to_i : IsGromovHyperbolicFor (truncDirGaugeDist Ω k) Ω → maxPlaneType Ω k < ⊤ := by
    intro hgh
    by_contra hnot_lt
    have htop : maxPlaneType Ω k = ⊤ := top_unique (not_lt.mp hnot_lt)
    exact prop_4_8 Ω hb hD hs hcs k hk1 hkn htop hgh
  exact ⟨⟨hi_to_ii, fun hexp => hiv_to_i (hiii_to_iv (hii_to_iii hexp))⟩,
    ⟨fun hM => hii_to_iii (hi_to_ii hM), fun hhardy => hiv_to_i (hiii_to_iv hhardy)⟩,
    ⟨fun hM => hiii_to_iv (hii_to_iii (hi_to_ii hM)), hiv_to_i⟩,
    h_extra⟩

end Helpers

/-- Equivalence `(i) ↔ (iv)` of `[thm:planes]`: under the standing hypotheses of §4, for each
`1 ≤ k ≤ n`, `maxPlaneType Ω k < ⊤` if and only if `(Ω, truncDirGaugeDist Ω k)` is Gromov
hyperbolic. -/
theorem thm_4_1_planeType_iff_gromov {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    maxPlaneType Ω k < ⊤ ↔ IsGromovHyperbolicFor (truncDirGaugeDist Ω k) Ω := by
  obtain ⟨rstar, hrstar, hall⟩ := thm41_main_core Ω hb hD hs hcs k hk1 hkn
  exact (hall rstar hrstar le_rfl).2.2.1

/-- Equivalence `(i) ↔ (ii)` of `[thm:planes]`: there is a collar threshold `r_* > 0` such that
for every collar scale `0 < r₀ ≤ r_*`, `maxPlaneType Ω k < ⊤` is equivalent to exponential normal
expansion of `collarTransverseGauge Ω r₀ k` on `T_p ∂Ω`. -/
theorem thm_4_1_planeType_iff_expansion {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ rstar : ℝ, 0 < rstar ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
      (maxPlaneType Ω k < ⊤ ↔
        ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧
          ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
            ∀ s t : ℝ, 0 ≤ s → s ≤ t →
              collarTransverseGauge Ω r₀ k s p v ≤
                C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ k t p v) := by
  obtain ⟨rstar, hrstar, hall⟩ := thm41_main_core Ω hb hD hs hcs k hk1 hkn
  exact ⟨rstar, hrstar, fun r₀ hr₀ hr₀_le => (hall r₀ hr₀ hr₀_le).1⟩

/-- Equivalence `(i) ↔ (iii)` of `[thm:planes]`: there is a collar threshold `r_* > 0` such that
for every collar scale `0 < r₀ ≤ r_*`, `maxPlaneType Ω k < ⊤` is equivalent to the Hardy inequality
for `collarTransverseGauge Ω r₀ k` on `T_p ∂Ω`. -/
theorem thm_4_1_planeType_iff_hardy {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ rstar : ℝ, 0 < rstar ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
      (maxPlaneType Ω k < ⊤ ↔
        ∃ A : ℝ, 0 < A ∧
          ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
            ∀ t : ℝ, 0 ≤ t →
              (∫ s in (0 : ℝ)..t, collarTransverseGauge Ω r₀ k s p v) ≤
                A * collarTransverseGauge Ω r₀ k t p v) := by
  obtain ⟨rstar, hrstar, hall⟩ := thm41_main_core Ω hb hD hs hcs k hk1 hkn
  exact ⟨rstar, hrstar, fun r₀ hr₀ hr₀_le => (hall r₀ hr₀ hr₀_le).2.1⟩

/-- Maximal-contact plane radius asymptotics `(4.12)` (`\eqref{eq:maximal-plane-radius}` in the
proof of `[thm:planes]`, also invoked in `[cor:critical]`): when `maxPlaneType Ω k < ⊤`, there
exist `p ∈ frontier Ω`, a complex `k`-plane `V` (contained in `T_p^ℂ ∂Ω` whenever `k < n`),
`r_max > 0`, and `0 < c ≤ C` such that `c r^{1/M} ≤ R_Ω(p_r; V) ≤ C r^{1/M}` for all
`0 < r ≤ r_max`, where `M = (maxPlaneType Ω k).toReal`. -/
theorem thm_4_1_maximal_plane_radius {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k < ⊤) :
    ∃ (p : Cn n) (V : Submodule ℂ (Cn n)) (r_max c C : ℝ),
      p ∈ frontier Ω ∧ Module.finrank ℂ V = k ∧
      (k < n → ∀ w ∈ V, ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0) ∧
      0 < r_max ∧ 0 < c ∧ c ≤ C ∧
      ∀ r : ℝ, 0 < r → r ≤ r_max →
        c * r ^ (1 / (maxPlaneType Ω k).toReal) ≤
          planeRadius Ω (normalCollarPt Ω p r) V ∧
        planeRadius Ω (normalCollarPt Ω p r) V ≤
          C * r ^ (1 / (maxPlaneType Ω k).toReal) :=
  thm41_maximal_plane_radius_core Ω hb hD hs hcs k hk1 hkn hM

/-- Sharp normal-expansion exponent part of `[thm:planes]`: when `maxPlaneType Ω k < ⊤`, with
`M = (maxPlaneType Ω k).toReal`, there is a collar threshold `r_* > 0` such that for every collar
scale `0 < r₀ ≤ r_*`, condition `(ii)` holds with `λ = 1 / M` and fails for every `λ > 1 / M`. -/
theorem thm_4_1_sharp_exponent {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k < ⊤) :
    ∃ rstar : ℝ, 0 < rstar ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
      (∃ C : ℝ, 0 < C ∧
        ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
          ∀ s t : ℝ, 0 ≤ s → s ≤ t →
            collarTransverseGauge Ω r₀ k s p v ≤
              C * Real.exp (-(1 / (maxPlaneType Ω k).toReal) * (t - s)) *
                collarTransverseGauge Ω r₀ k t p v) ∧
      (∀ lam : ℝ, 1 / (maxPlaneType Ω k).toReal < lam →
        ¬ ∃ C : ℝ, 0 < C ∧
          ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
            ∀ s t : ℝ, 0 ≤ s → s ≤ t →
              collarTransverseGauge Ω r₀ k s p v ≤
                C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ k t p v) :=
  thm41_sharp_exponent_core Ω hb hD hs hcs k hk1 hkn hM

/-- Two-depth plane-radius contraction part `(4.1)` of `[thm:planes]`: when `maxPlaneType Ω k < ⊤`,
there exist a collar threshold `r_* > 0` and `C' > 0` (independent of `p`, `V`, `r`, `u`) such that
for every `0 < r₀ ≤ r_*`, `p ∈ frontier Ω`, `V ∈ Gr_ℂ(k, n)`, and `0 < r ≤ u ≤ r₀`,
`R_Ω(p_r; V) ≤ C' (r / u)^{1/M} R_Ω(p_u; V)`. -/
theorem thm_4_1_two_depth {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k < ⊤) :
    ∃ rstar C' : ℝ, 0 < rstar ∧ 0 < C' ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
      ∀ p ∈ frontier Ω, ∀ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k →
        ∀ r u : ℝ, 0 < r → r ≤ u → u ≤ r₀ →
          planeRadius Ω (normalCollarPt Ω p r) V ≤
            C' * (r / u) ^ (1 / (maxPlaneType Ω k).toReal) *
              planeRadius Ω (normalCollarPt Ω p u) V :=
  thm41_two_depth_core Ω hb hD hs hcs k hk1 hkn hM

/-- [thm:planes] **Theorem 4.1.** Let `Ω ⋐ ℂⁿ` be a bounded domain with `C^∞` boundary
(`HasSmoothBoundary Ω`), and suppose that `HasComplexSupports Ω` holds. For each `1 ≤ k ≤ n`, there
exists a collar threshold `r_* > 0` (encoding "for `r₀` below the tubular radius, decreased if
necessary") such that for every normal collar scale `0 < r₀ ≤ r_*`, the following four conditions
are equivalent:
1. `maxPlaneType Ω k < ⊤`.
2. There exist `C, λ > 0` (quantified before `p`, `v`, `s`, `t`) such that
 `collarTransverseGauge Ω r₀ k s p v ≤ C * exp(-λ (t - s)) * collarTransverseGauge Ω r₀ k t p v`
 for all `p ∈ frontier Ω`, `v ∈ T_p ∂Ω` (`(⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0`), and
 `0 ≤ s ≤ t`.
3. There exists `A > 0` (quantified before `p`, `v`, `t`) such that
 `∫₀ᵗ collarTransverseGauge Ω r₀ k s p v ds ≤ A * collarTransverseGauge Ω r₀ k t p v`
 for all `p ∈ frontier Ω`, `v ∈ T_p ∂Ω`, and `t ≥ 0`.
4. `(Ω, truncDirGaugeDist Ω k)` is Gromov hyperbolic.

Moreover, if `maxPlaneType Ω k < ⊤` with `M = (maxPlaneType Ω k).toReal`, then `(ii)` holds with
`λ = 1 / M` and fails for every `λ > 1 / M`, and there exists `C' > 0` (quantified before `p`,
`V`, `r`, `u`) such that `R_Ω(p_r; V) ≤ C' * (r / u) ^ (1 / M) * R_Ω(p_u; V)` for all
`p ∈ frontier Ω`, `V : Submodule ℂ (Cn n)` with `Module.finrank ℂ V = k`, and `0 < r ≤ u ≤ r₀`. -/
theorem thm_4_1 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ rstar : ℝ, 0 < rstar ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
      ((maxPlaneType Ω k < ⊤ ↔
          ∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧
            ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
              ∀ s t : ℝ, 0 ≤ s → s ≤ t →
                collarTransverseGauge Ω r₀ k s p v ≤
                  C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ k t p v) ∧
       (maxPlaneType Ω k < ⊤ ↔
          ∃ A : ℝ, 0 < A ∧
            ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
              ∀ t : ℝ, 0 ≤ t →
                (∫ s in (0 : ℝ)..t, collarTransverseGauge Ω r₀ k s p v) ≤
                  A * collarTransverseGauge Ω r₀ k t p v) ∧
       (maxPlaneType Ω k < ⊤ ↔ IsGromovHyperbolicFor (truncDirGaugeDist Ω k) Ω) ∧
       (maxPlaneType Ω k < ⊤ →
          (∃ C : ℝ, 0 < C ∧
            ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
              ∀ s t : ℝ, 0 ≤ s → s ≤ t →
                collarTransverseGauge Ω r₀ k s p v ≤
                  C * Real.exp (-(1 / (maxPlaneType Ω k).toReal) * (t - s)) *
                    collarTransverseGauge Ω r₀ k t p v) ∧
          (∀ lam : ℝ, 1 / (maxPlaneType Ω k).toReal < lam →
            ¬ ∃ C : ℝ, 0 < C ∧
              ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
                ∀ s t : ℝ, 0 ≤ s → s ≤ t →
                  collarTransverseGauge Ω r₀ k s p v ≤
                    C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ k t p v) ∧
          (∃ C' : ℝ, 0 < C' ∧
            ∀ p ∈ frontier Ω, ∀ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k →
              ∀ r u : ℝ, 0 < r → r ≤ u → u ≤ r₀ →
                planeRadius Ω (normalCollarPt Ω p r) V ≤
                  C' * (r / u) ^ (1 / (maxPlaneType Ω k).toReal) *
                    planeRadius Ω (normalCollarPt Ω p u) V))) :=
  thm41_main_core Ω hb hD hs hcs k hk1 hkn

end CConvexGromov.Paper
