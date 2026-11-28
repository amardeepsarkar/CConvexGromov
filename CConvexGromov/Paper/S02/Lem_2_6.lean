import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Cited.SignedDistance
import CConvexGromov.Paper.S02.Lem_2_1
import CConvexGromov.Paper.S02.Lem_2_3
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 2.6: Normal splitting in the collar (`[lem:normal-splitting]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped InnerProductSpace

/-! ### 1. Homogeneity and basic comparison bounds for `truncDirGauge` -/

private lemma kDirRadius_smul {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (z : Cn n)
    {c : ℂ} (hc : c ≠ 0) (v : Cn n) :
    kDirRadius Ω k z (c • v) = kDirRadius Ω k z v := by
  have hmem : ∀ V : Submodule ℂ (Cn n), c • v ∈ V ↔ v ∈ V := fun V =>
    ⟨fun h => by simpa [inv_smul_smul₀ hc] using V.smul_mem c⁻¹ h, fun h => V.smul_mem c h⟩
  unfold kDirRadius
  congr 1
  ext r
  simp [hmem]

private lemma truncDirGauge_smul {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (z : Cn n)
    (c : ℂ) (v : Cn n) :
    truncDirGauge Ω k z (c • v) = ‖c‖ * truncDirGauge Ω k z v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · simp [truncDirGauge, kDirRadius_smul Ω k z hc v, norm_smul, mul_div_assoc]

private lemma truncDirGauge_real_smul {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (z : Cn n)
    (a : ℝ) (v : Cn n) :
    truncDirGauge Ω k z (a • v) = |a| * truncDirGauge Ω k z v := by
  rw [← Complex.coe_smul, truncDirGauge_smul, Complex.norm_real, Real.norm_eq_abs]

private lemma truncDirGauge_neg {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (z v : Cn n) :
    truncDirGauge Ω k z (-v) = truncDirGauge Ω k z v := by
  simpa using truncDirGauge_real_smul Ω k z (-1 : ℝ) v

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

private lemma dirSupportGauge_le_truncDirGauge_and_le_div_bdist {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {z : Cn n} (hz : z ∈ Ω) (v : Cn n) :
    dirSupportGauge Ω z v ≤ truncDirGauge Ω k z v ∧
      truncDirGauge Ω k z v ≤ ‖v‖ / bdist Ω z := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [dirSupportGauge, truncDirGauge]
  · have hn : 1 ≤ n := hk1.trans hkn
    have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
    let T : Set ℝ := {r : ℝ | ∃ V : Submodule ℂ (Cn n),
      Module.finrank ℂ V = k ∧ v ∈ V ∧ r = planeRadius Ω z V}
    obtain ⟨V₀, hfin₀, hvV₀⟩ := exists_submodule_finrank_eq_of_ne_zero hv k hk1 hkn
    have hV₀_mem : planeRadius Ω z V₀ ∈ T := ⟨V₀, hfin₀, hvV₀, rfl⟩
    have hup : ∀ r ∈ T, r ≤ dirRadius Ω z v := by
      rintro r ⟨V, _, hvV, rfl⟩
      exact (bdist_le_planeRadius_and_le_dirRadius hΩ hb hz hv hvV).2
    have hlo : bdist Ω z ≤ kDirRadius Ω k z v :=
      (bdist_le_planeRadius_and_le_dirRadius hΩ hb hz hv hvV₀).1.trans
        (le_csSup ⟨dirRadius Ω z v, hup⟩ hV₀_mem)
    have hhi : kDirRadius Ω k z v ≤ dirRadius Ω z v := csSup_le ⟨_, hV₀_mem⟩ hup
    have hk_pos : 0 < kDirRadius Ω k z v := hbd_pos.trans_le hlo
    exact ⟨div_le_div_of_nonneg_left (norm_nonneg v) hk_pos hhi,
      div_le_div_of_nonneg_left (norm_nonneg v) hbd_pos hlo⟩

private lemma norm_le_diam_mul_truncDirGauge {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {z : Cn n} (hz : z ∈ Ω) (u : Cn n) :
    ‖u‖ ≤ Metric.diam Ω * truncDirGauge Ω k z u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp
  · have hR_pos : 0 < dirRadius Ω z u := dirRadius_pos hΩ hb hz hu
    have hR_le : dirRadius Ω z u ≤ Metric.diam Ω := dirRadius_le_diam hΩ hb hz hu
    have hq_le : dirSupportGauge Ω z u ≤ truncDirGauge Ω k z u :=
      (dirSupportGauge_le_truncDirGauge_and_le_div_bdist hΩ hb hk1 hkn hz u).1
    calc ‖u‖
        = dirRadius Ω z u * (‖u‖ / dirRadius Ω z u) := (mul_div_cancel₀ _ hR_pos.ne').symm
      _ ≤ Metric.diam Ω * dirSupportGauge Ω z u :=
          mul_le_mul_of_nonneg_right hR_le (div_nonneg (norm_nonneg u) hR_pos.le)
      _ ≤ Metric.diam Ω * truncDirGauge Ω k z u :=
          mul_le_mul_of_nonneg_left hq_le Metric.diam_nonneg

private lemma ratio_le_dirSupportGauge_of_disjoint {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {z : Cn n} (hz : z ∈ Ω)
    {ℓ : Cn n →L[ℂ] ℂ} {c : ℂ} (hdisj : ∀ x ∈ Ω, ℓ x ≠ c) (u : Cn n) :
    ‖ℓ u‖ / ‖ℓ z - c‖ ≤ dirSupportGauge Ω z u := by
  rcases eq_or_ne u 0 with rfl | hu
  · simp [dirSupportGauge]
  · rcases eq_or_ne (ℓ u) 0 with hℓu0 | hℓu
    · rw [hℓu0, norm_zero, zero_div]
      exact div_nonneg (norm_nonneg u) (dirRadius_nonneg Ω z u)
    · have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have hR_pos : 0 < dirRadius Ω z u := dirRadius_pos hΩ hb hz hu
      have hzc_pos : 0 < ‖ℓ z - c‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hdisj z hz))
      have hℓu_pos : 0 < ‖ℓ u‖ := norm_pos_iff.mpr hℓu
      let ζ : ℂ := -((ℓ z - c) / ℓ u) * (‖u‖ : ℂ)
      have hw_not_mem : z + (ζ / (‖u‖ : ℂ)) • u ∉ Ω := by
        intro hw
        apply hdisj _ hw
        have hun : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu_pos.ne'
        have hζ_div : ζ / (‖u‖ : ℂ) = -((ℓ z - c) / ℓ u) := by
          dsimp [ζ]
          exact mul_div_cancel_right₀ _ hun
        rw [hζ_div, map_add, map_smul, smul_eq_mul, neg_mul, div_mul_cancel₀ _ hℓu]
        ring
      have hR_le : dirRadius Ω z u ≤ ‖ζ‖ := by
        by_contra hlt
        push Not at hlt
        exact hw_not_mem (mem_of_lt_dirRadius hlt)
      have hζ_norm : ‖ζ‖ = ‖ℓ z - c‖ / ‖ℓ u‖ * ‖u‖ := by
        dsimp [ζ]
        rw [norm_mul, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hu_pos.le]
      rw [hζ_norm, div_mul_eq_mul_div, le_div_iff₀ hℓu_pos] at hR_le
      rw [dirSupportGauge, div_le_div_iff₀ hzc_pos hR_pos]
      linarith

/-! ### 2. Collar derivatives, tangency preservation, and normal support identity `(2.13)` -/

private lemma fderiv_normalCollarPt_apply {n : ℕ} {Ω : Set (Cn n)} {p : Cn n}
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

private lemma fderiv_normalCollarMap_apply {n : ℕ} {Ω : Set (Cn n)} {p : Cn n}
    (hdiff : DifferentiableAt ℝ (outwardUnitNormal Ω) p) (r₀ t : ℝ) (v : Cn n) (a : ℝ) :
    fderiv ℝ (fun qt : Cn n × ℝ => normalCollarMap Ω r₀ qt.1 qt.2) (p, t) (v, a) =
      fderiv ℝ (fun q => normalCollarPt Ω q (r₀ * Real.exp (-t))) p v +
        a • ((r₀ * Real.exp (-t)) • outwardUnitNormal Ω p) := by
  set r : ℝ := r₀ * Real.exp (-t)
  have heq : (fun qt : Cn n × ℝ => normalCollarMap Ω r₀ qt.1 qt.2) =
      fun qt : Cn n × ℝ => qt.1 - (r₀ * Real.exp (-qt.2)) • outwardUnitNormal Ω qt.1 := by
    ext qt i
    simp [normalCollarMap, normalCollarPt]
  have hfst : HasFDerivAt (fun qt : Cn n × ℝ => qt.1)
      (ContinuousLinearMap.fst ℝ (Cn n) ℝ) (p, t) := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun qt : Cn n × ℝ => qt.2)
      (ContinuousLinearMap.snd ℝ (Cn n) ℝ) (p, t) := hasFDerivAt_snd
  have hexp : HasFDerivAt (fun qt : Cn n × ℝ => Real.exp (-qt.2))
      (Real.exp (-t) • (-ContinuousLinearMap.snd ℝ (Cn n) ℝ)) (p, t) :=
    hsnd.fun_neg.exp
  have hrad : HasFDerivAt (fun qt : Cn n × ℝ => r₀ * Real.exp (-qt.2))
      (r₀ • (Real.exp (-t) • (-ContinuousLinearMap.snd ℝ (Cn n) ℝ))) (p, t) :=
    hexp.fun_const_smul r₀
  have hν : HasFDerivAt (fun qt : Cn n × ℝ => outwardUnitNormal Ω qt.1)
      ((fderiv ℝ (outwardUnitNormal Ω) p).comp (ContinuousLinearMap.fst ℝ (Cn n) ℝ)) (p, t) :=
    hdiff.hasFDerivAt.comp (p, t) hfst
  have htot := hfst.fun_sub (hrad.fun_smul hν)
  rw [heq, htot.fderiv, fderiv_normalCollarPt_apply hdiff r v]
  change v - (r • fderiv ℝ (outwardUnitNormal Ω) p v +
      (r₀ • (Real.exp (-t) • -a)) • outwardUnitNormal Ω p) =
    v - r • fderiv ℝ (outwardUnitNormal Ω) p v + a • (r • outwardUnitNormal Ω p)
  have hsmul_eq : (r₀ • (Real.exp (-t) • -a)) • outwardUnitNormal Ω p =
      -(a • (r • outwardUnitNormal Ω p)) := by
    simp only [r, smul_eq_mul, mul_neg, smul_smul, neg_smul]
    congr 2
    ring
  rw [hsmul_eq]
  abel

private lemma re_inner_fderiv_outwardUnitNormal_eq_zero {n : ℕ} {Ω : Set (Cn n)} {r₁ : ℝ}
    (hr₁ : 0 < r₁)
    (hgrad_norm : ∀ x ∈ tubularNbhd Ω r₁, ‖realGrad (signedDist Ω) x‖ = 1)
    {p : Cn n} (hp : p ∈ frontier Ω)
    (hdiff : DifferentiableAt ℝ (outwardUnitNormal Ω) p) (v : Cn n) :
    (⟪outwardUnitNormal Ω p, fderiv ℝ (outwardUnitNormal Ω) p v⟫_ℂ).re = 0 := by
  have hev : Filter.EventuallyEq (nhds p)
      (fun q => ⟪outwardUnitNormal Ω q, outwardUnitNormal Ω q⟫_ℂ) (fun _ => (1 : ℂ)) := by
    filter_upwards [tubularNbhd_mem_nhds hr₁ hp] with q hq
    have hnorm : ‖outwardUnitNormal Ω q‖ = 1 := hgrad_norm q hq
    rw [inner_self_eq_norm_sq_to_K, hnorm]
    simp
  have hf0 : fderiv ℝ (fun q => ⟪outwardUnitNormal Ω q, outwardUnitNormal Ω q⟫_ℂ) p v = 0 := by
    rw [hev.fderiv_eq]
    simp
  rw [fderiv_inner_apply ℂ hdiff hdiff v] at hf0
  have hre0 : (⟪outwardUnitNormal Ω p, fderiv ℝ (outwardUnitNormal Ω) p v⟫_ℂ +
      ⟪fderiv ℝ (outwardUnitNormal Ω) p v, outwardUnitNormal Ω p⟫_ℂ).re = 0 := by
    rw [hf0, Complex.zero_re]
  have hsymm : (⟪fderiv ℝ (outwardUnitNormal Ω) p v, outwardUnitNormal Ω p⟫_ℂ).re =
      (⟪outwardUnitNormal Ω p, fderiv ℝ (outwardUnitNormal Ω) p v⟫_ℂ).re := by
    rw [← inner_conj_symm (fderiv ℝ (outwardUnitNormal Ω) p v) (outwardUnitNormal Ω p),
      Complex.conj_re]
  rw [Complex.add_re, hsymm] at hre0
  linarith

private lemma norm_inner_div_le_truncDirGauge {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hcd : ContDiffOn ℝ 2 (signedDist Ω) (tubularNbhd Ω r₁))
    (hgrad_norm : ∀ x ∈ tubularNbhd Ω r₁, ‖realGrad (signedDist Ω) x‖ = 1)
    (hray : ∀ p ∈ frontier Ω, ∀ t : ℝ, |t| < r₁ →
      signedDist Ω (p + (t : ℂ) • outwardUnitNormal Ω p) = t)
    {p : Cn n} (hp : p ∈ frontier Ω) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < r₁) (u : Cn n) :
    ‖⟪outwardUnitNormal Ω p, u⟫_ℂ‖ / r ≤ truncDirGauge Ω k (normalCollarPt Ω p r) u := by
  set ν := outwardUnitNormal Ω p
  have hν_norm : ‖ν‖ = 1 := hgrad_norm p (frontier_subset_tubularNbhd hr₁ hp)
  have hν_inner : ⟪ν, ν⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hν_norm]
    simp
  have hdiff_sd : DifferentiableAt ℝ (signedDist Ω) p :=
    (hcd.contDiffAt (tubularNbhd_mem_nhds hr₁ hp)).differentiableAt (by norm_num)
  obtain ⟨ℓ, hsupp⟩ := hs.exists_at hp
  have hker : ∀ x : Cn n, ℓ x = 0 → ⟪ν, x⟫_ℂ = 0 := by
    intro x hℓx
    by_contra hnx
    let c : ℂ := -(⟪ν, x⟫_ℂ)⁻¹
    let y : Cn n := c • x
    have hℓy : ℓ y = 0 := by simp [y, hℓx]
    have hνy_eq : ⟪ν, y⟫_ℂ = -1 := by
      dsimp [y, c]
      rw [inner_smul_right, neg_mul, inv_mul_cancel₀ hnx]
    have hy_ne : y ≠ 0 := by
      intro hy0
      rw [hy0, inner_zero_right] at hνy_eq
      norm_num at hνy_eq
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
    have hfd_y : fderiv ℝ (signedDist Ω) p y = -1 := by
      rw [← re_inner_realGrad]
      change (⟪ν, y⟫_ℂ).re = -1
      rw [hνy_eq]
      simp
    have hsd_p : signedDist Ω p = 0 := signedDist_eq_zero_of_mem_frontier hp
    have ho : ∀ᶠ z in nhds p,
        ‖signedDist Ω z - signedDist Ω p - fderiv ℝ (signedDist Ω) p (z - p)‖ ≤
          (1 / (2 * ‖y‖)) * ‖z - p‖ :=
      hdiff_sd.hasFDerivAt.isLittleO.bound (by positivity)
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp ho
    let s₀ : ℝ := δ / (2 * ‖y‖)
    have hs₀_pos : 0 < s₀ := div_pos hδ_pos (by positivity)
    have hs₀y_norm : ‖s₀ • y‖ = δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg hs₀_pos.le]
      dsimp [s₀]
      field_simp [hy_pos.ne']
    have hs₀_mem : p + s₀ • y ∈ Metric.ball p δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hs₀y_norm]
      exact half_lt_self hδ_pos
    have hgs₀_est :
        ‖signedDist Ω (p + s₀ • y) - signedDist Ω p -
            fderiv ℝ (signedDist Ω) p ((p + s₀ • y) - p)‖ ≤
          (1 / (2 * ‖y‖)) * ‖(p + s₀ • y) - p‖ :=
      hδ hs₀_mem
    have hstep_rhs : (1 / (2 * ‖y‖)) * ‖s₀ • y‖ = s₀ / 2 := by
      rw [norm_smul s₀ y, Real.norm_of_nonneg hs₀_pos.le]
      field_simp [hy_pos.ne']
    rw [hsd_p, sub_zero, add_sub_cancel_left, ContinuousLinearMap.map_smul, smul_eq_mul,
      hfd_y, mul_neg, mul_one, sub_neg_eq_add, Real.norm_eq_abs, hstep_rhs] at hgs₀_est
    have hgs₀_neg : signedDist Ω (p + s₀ • y) < 0 := by
      linarith [(abs_le.mp hgs₀_est).2]
    have hmemΩ : p + s₀ • y ∈ Ω :=
      (signedDist_neg_iff hD.isOpen ⟨p, hp⟩ (p + s₀ • y)).mp hgs₀_neg
    apply hsupp.apply_ne_of_mem hmemΩ
    rw [← Complex.coe_smul, map_add, map_smul, hℓy, smul_zero, add_zero]
  have hℓν_ne : ℓ ν ≠ 0 := by
    intro h0
    have := hker ν h0
    rw [hν_inner] at this
    exact one_ne_zero this
  have hℓu_eq : ℓ u = ℓ ν * ⟪ν, u⟫_ℂ := by
    have h0 : ℓ (u - (ℓ u / ℓ ν) • ν) = 0 := by
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓν_ne, sub_self]
    have hin0 := hker _ h0
    rw [inner_sub_right, inner_smul_right, hν_inner, mul_one, sub_eq_zero] at hin0
    rw [hin0, mul_div_cancel₀ _ hℓν_ne]
  set p_r := normalCollarPt Ω p r
  have hp_r : p_r ∈ Ω := normalCollarPt_mem hD.isOpen hray hp hr_pos hr_lt
  have hℓpr_sub : ℓ p_r - ℓ p = -(r : ℂ) * ℓ ν := by
    change ℓ (p - (r : ℂ) • ν) - ℓ p = -(r : ℂ) * ℓ ν
    rw [map_sub, ContinuousLinearMap.map_smul, smul_eq_mul]
    ring
  have hℓν_pos : 0 < ‖ℓ ν‖ := norm_pos_iff.mpr hℓν_ne
  have hratio_eq : ‖ℓ u‖ / ‖ℓ p_r - ℓ p‖ = ‖⟪ν, u⟫_ℂ‖ / r := by
    rw [hℓu_eq, hℓpr_sub, norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg hr_pos.le, mul_comm r ‖ℓ ν‖,
      mul_div_mul_left _ _ hℓν_pos.ne']
  calc ‖⟪ν, u⟫_ℂ‖ / r
      = ‖ℓ u‖ / ‖ℓ p_r - ℓ p‖ := hratio_eq.symm
    _ ≤ dirSupportGauge Ω p_r u :=
        ratio_le_dirSupportGauge_of_disjoint hD.isOpen hb hp_r
          (fun x hx => hsupp.apply_ne_of_mem hx) u
    _ ≤ truncDirGauge Ω k p_r u :=
        (dirSupportGauge_le_truncDirGauge_and_le_div_bdist hD.isOpen hb hk1 hkn hp_r u).1

private lemma truncDirGauge_normal_eq_one {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    {r₁ : ℝ} (hr₁ : 0 < r₁)
    (hcd : ContDiffOn ℝ 2 (signedDist Ω) (tubularNbhd Ω r₁))
    (hgrad_norm : ∀ x ∈ tubularNbhd Ω r₁, ‖realGrad (signedDist Ω) x‖ = 1)
    (hray : ∀ p ∈ frontier Ω, ∀ t : ℝ, |t| < r₁ →
      signedDist Ω (p + (t : ℂ) • outwardUnitNormal Ω p) = t)
    {p : Cn n} (hp : p ∈ frontier Ω) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {r : ℝ} (hr_pos : 0 < r) (hr_lt : r < r₁) :
    truncDirGauge Ω k (normalCollarPt Ω p r) (r • outwardUnitNormal Ω p) = 1 := by
  set ν := outwardUnitNormal Ω p
  have hν_norm : ‖ν‖ = 1 := hgrad_norm p (frontier_subset_tubularNbhd hr₁ hp)
  have hν_inner : ⟪ν, ν⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hν_norm]
    simp
  have hp_r : normalCollarPt Ω p r ∈ Ω := normalCollarPt_mem hD.isOpen hray hp hr_pos hr_lt
  have hbdist : bdist Ω (normalCollarPt Ω p r) = r :=
    bdist_normalCollarPt hray hp hr_pos.le hr_lt
  apply le_antisymm
  · calc truncDirGauge Ω k (normalCollarPt Ω p r) (r • ν)
        ≤ ‖r • ν‖ / bdist Ω (normalCollarPt Ω p r) :=
          (dirSupportGauge_le_truncDirGauge_and_le_div_bdist hD.isOpen hb hk1 hkn hp_r (r • ν)).2
      _ = 1 := by
          rw [hbdist, norm_smul, Real.norm_of_nonneg hr_pos.le, hν_norm, mul_one,
            div_self hr_pos.ne']
  · have hlo := norm_inner_div_le_truncDirGauge hb hD hs hr₁ hcd hgrad_norm hray hp hk1 hkn
      hr_pos hr_lt (r • ν)
    have hnorm_in : ‖⟪ν, r • ν⟫_ℂ‖ / r = 1 := by
      rw [← Complex.coe_smul, inner_smul_right, hν_inner, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hr_pos.le, div_self hr_pos.ne']
    rwa [hnorm_in] at hlo

/-! ### 3. Master normal-splitting theorem in the collar -/

private theorem lem_2_6_core {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hC2 : HasCkBoundary 2 Ω) (hs : HasComplexSupports Ω) :
    ∃ rstar C L : ℝ, 0 < rstar ∧ 1 ≤ C ∧ 1 ≤ L ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
        ∃ B : ℝ, 1 ≤ B ∧
          ∀ p ∈ frontier Ω, ∀ k : ℕ, 1 ≤ k → k ≤ n →
            ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
              (∀ r : ℝ, 0 < r → r ≤ r₀ →
                C⁻¹ * truncDirGauge Ω k (normalCollarPt Ω p r) v ≤
                  truncDirGauge Ω k (normalCollarPt Ω p r)
                    (fderiv ℝ (fun q => normalCollarPt Ω q r) p v) ∧
                truncDirGauge Ω k (normalCollarPt Ω p r)
                    (fderiv ℝ (fun q => normalCollarPt Ω q r) p v) ≤
                  C * truncDirGauge Ω k (normalCollarPt Ω p r) v) ∧
              (∀ t : ℝ, 0 ≤ t → ∀ a : ℝ,
                L⁻¹ * (|a| + collarTransverseGauge Ω r₀ k t p v) ≤
                  truncDirGauge Ω k (normalCollarMap Ω r₀ p t)
                    (fderiv ℝ (fun qt : Cn n × ℝ => normalCollarMap Ω r₀ qt.1 qt.2) (p, t) (v, a)) ∧
                truncDirGauge Ω k (normalCollarMap Ω r₀ p t)
                    (fderiv ℝ (fun qt : Cn n × ℝ => normalCollarMap Ω r₀ qt.1 qt.2) (p, t) (v, a)) ≤
                  L * (|a| + collarTransverseGauge Ω r₀ k t p v)) ∧
              (∀ t : ℝ, 0 ≤ t →
                collarTransverseGauge Ω r₀ k 0 p v ≤ B * collarTransverseGauge Ω r₀ k t p v) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, 1, 1, zero_lt_one, le_rfl, le_rfl, fun _ _ _ =>
      ⟨1, le_rfl, fun _ _ k hk1 hk0 => by omega⟩⟩
  · obtain ⟨r₁, hr₁, hcd, hgrad_norm, hray, _⟩ :=
      Cited.signedDist_contDiff hn 2 le_rfl Ω hb hD (by simpa using hC2)
    have hcd2 : ContDiffOn ℝ 2 (signedDist Ω) (tubularNbhd Ω r₁) := by simpa using hcd
    have hcd_ν : ContDiffOn ℝ 1 (outwardUnitNormal Ω) (tubularNbhd Ω r₁) :=
      contDiffOn_outwardUnitNormal le_rfl hcd2
    have hcont_fd : ContinuousOn (fun p => ‖fderiv ℝ (outwardUnitNormal Ω) p‖) (frontier Ω) := by
      have h0 : ContDiffOn ℝ 0 (fderiv ℝ (outwardUnitNormal Ω)) (tubularNbhd Ω r₁) :=
        hcd_ν.fderiv_of_isOpen (isOpen_tubularNbhd Ω r₁) (by norm_num)
      exact (continuous_norm.comp_continuousOn h0.continuousOn).mono
        (frontier_subset_tubularNbhd hr₁)
    have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
    obtain ⟨R_ball, hR_ball⟩ := hb.subset_closedBall (0 : Cn n)
    have hcomp_fr : IsCompact (frontier Ω) :=
      (isCompact_closedBall (0 : Cn n) R_ball).of_isClosed_subset isClosed_frontier
        (frontier_subset_closure.trans (closure_minimal hR_ball Metric.isClosed_closedBall))
    have hfr_ne : (frontier Ω).Nonempty :=
      frontier_nonempty_of_bounded_nonempty hn hb hD.nonempty
    obtain ⟨p_max, hp_max_fr, hp_max⟩ := hcomp_fr.exists_isMaxOn hfr_ne hcont_fd
    set K : ℝ := ‖fderiv ℝ (outwardUnitNormal Ω) p_max‖
    have hK_nn : 0 ≤ K := norm_nonneg _
    have hK_bound : ∀ p ∈ frontier Ω, ∀ v : Cn n,
        ‖fderiv ℝ (outwardUnitNormal Ω) p v‖ ≤ K * ‖v‖ := by
      intro p hp v
      have hle : ‖fderiv ℝ (outwardUnitNormal Ω) p‖ ≤ K := hp_max hp
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right hle (norm_nonneg v))
    set rstar : ℝ := min (r₁ / 2) (1 / (2 * (K + 1)))
    have hrstar_pos : 0 < rstar :=
      lt_min (half_pos hr₁) (div_pos zero_lt_one (by positivity))
    obtain ⟨J, hJ1, hJtri_all⟩ := lem_2_3_2 n
    have hJtri := hJtri_all Ω hb hD hs
    set D : ℝ := Metric.diam Ω
    have hD_nn : 0 ≤ D := Metric.diam_nonneg
    set C : ℝ := J * (1 + 2 * K * D)
    have hC1 : 1 ≤ C := by
      have : 0 ≤ K * D := mul_nonneg hK_nn hD_nn
      nlinarith
    have hC_pos : 0 < C := zero_lt_one.trans_le hC1
    set L : ℝ := 2 * J + 1
    have hL1 : 1 ≤ L := by linarith
    have hL_pos : 0 < L := zero_lt_one.trans_le hL1
    -- Collar distortion helper for any `0 < r ≤ rstar`.
    have hcollar_est : ∀ {p : Cn n}, p ∈ frontier Ω → ∀ {r : ℝ}, 0 < r → r ≤ rstar →
        ∀ v : Cn n,
          let w := fderiv ℝ (fun q => normalCollarPt Ω q r) p v
          normalCollarPt Ω p r ∈ Ω ∧
          bdist Ω (normalCollarPt Ω p r) = r ∧
          ‖w - v‖ ≤ r * (K * ‖v‖) ∧
          ‖w - v‖ ≤ (1 / 2 : ℝ) * ‖v‖ ∧
          ‖w‖ ≤ 2 * ‖v‖ ∧
          ‖v‖ ≤ 2 * ‖w‖ := by
      intro p hp r hr_pos hr_le v
      dsimp only
      have hr_lt_r₁ : r < r₁ :=
        (hr_le.trans (min_le_left _ _)).trans_lt (half_lt_self hr₁)
      have hrK : r * K ≤ 1 / 2 := by
        have hr_inv : r ≤ 1 / (2 * (K + 1)) := hr_le.trans (min_le_right _ _)
        have hK1_pos : 0 < 2 * (K + 1) := by positivity
        calc r * K
            ≤ (1 / (2 * (K + 1))) * K := mul_le_mul_of_nonneg_right hr_inv hK_nn
          _ ≤ (1 / (2 * (K + 1))) * (K + 1) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 1 / 2 := by field_simp [hK1_pos.ne']
      have hdiff_ν : DifferentiableAt ℝ (outwardUnitNormal Ω) p :=
        differentiableAt_outwardUnitNormal le_rfl hr₁ hcd2 hp
      set w := fderiv ℝ (fun q => normalCollarPt Ω q r) p v
      have hw_eq : w = v - r • fderiv ℝ (outwardUnitNormal Ω) p v :=
        fderiv_normalCollarPt_apply hdiff_ν r v
      have hw_sub : w - v = -(r • fderiv ℝ (outwardUnitNormal Ω) p v) := by
        rw [hw_eq]
        abel
      have hnorm_sub1 : ‖w - v‖ ≤ r * (K * ‖v‖) := by
        rw [hw_sub, norm_neg, norm_smul, Real.norm_of_nonneg hr_pos.le]
        exact mul_le_mul_of_nonneg_left (hK_bound p hp v) hr_pos.le
      have hnorm_sub2 : ‖w - v‖ ≤ (1 / 2 : ℝ) * ‖v‖ := by
        calc ‖w - v‖
            ≤ r * (K * ‖v‖) := hnorm_sub1
          _ = (r * K) * ‖v‖ := (mul_assoc r K ‖v‖).symm
          _ ≤ (1 / 2 : ℝ) * ‖v‖ := mul_le_mul_of_nonneg_right hrK (norm_nonneg v)
      have hw_upper : ‖w‖ ≤ 2 * ‖v‖ := by
        have htri : ‖w‖ ≤ ‖v‖ + ‖w - v‖ := by
          have : w = v + (w - v) := by abel
          conv_lhs => rw [this]
          exact norm_add_le _ _
        linarith [norm_nonneg v]
      have hv_upper : ‖v‖ ≤ 2 * ‖w‖ := by
        have htri : ‖v‖ ≤ ‖w‖ + ‖w - v‖ := by
          have : v = w - (w - v) := by abel
          conv_lhs => rw [this]
          exact norm_sub_le _ _
        linarith [norm_nonneg w]
      exact ⟨normalCollarPt_mem hD.isOpen hray hp hr_pos hr_lt_r₁,
        bdist_normalCollarPt hray hp hr_pos.le hr_lt_r₁,
        hnorm_sub1, hnorm_sub2, hw_upper, hv_upper⟩
    refine ⟨rstar, C, L, hrstar_pos, hC1, hL1, fun r₀ hr₀_pos hr₀_le => ?_⟩
    set B : ℝ := max 1 (4 * D / r₀)
    refine ⟨B, le_max_left _ _, fun p hp k hk1 hkn v hv => ⟨?_, ?_, ?_⟩⟩
    · -- Part 1: `(2.10)`
      intro r hr_pos hr_le_r₀
      have hr_le : r ≤ rstar := hr_le_r₀.trans hr₀_le
      obtain ⟨hp_r, hbdist_r, hsub_rK, _, _, hv_le_2w⟩ := hcollar_est hp hr_pos hr_le v
      set p_r := normalCollarPt Ω p r
      set w := fderiv ℝ (fun q => normalCollarPt Ω q r) p v
      have hq_diff : truncDirGauge Ω k p_r (w - v) ≤ K * ‖v‖ := by
        calc truncDirGauge Ω k p_r (w - v)
            ≤ ‖w - v‖ / bdist Ω p_r :=
              (dirSupportGauge_le_truncDirGauge_and_le_div_bdist hD.isOpen hb hk1 hkn hp_r (w - v)).2
          _ = ‖w - v‖ / r := by rw [hbdist_r]
          _ ≤ (r * (K * ‖v‖)) / r := div_le_div_of_nonneg_right hsub_rK hr_pos.le
          _ = K * ‖v‖ := mul_div_cancel_left₀ (K * ‖v‖) hr_pos.ne'
      have hq_diff_symm : truncDirGauge Ω k p_r (v - w) ≤ K * ‖v‖ := by
        have hneg : v - w = -(w - v) := by abel
        rw [hneg, truncDirGauge_neg]
        exact hq_diff
      have hv_diam : ‖v‖ ≤ D * truncDirGauge Ω k p_r v :=
        norm_le_diam_mul_truncDirGauge hD.isOpen hb hk1 hkn hp_r v
      have hw_diam : ‖w‖ ≤ D * truncDirGauge Ω k p_r w :=
        norm_le_diam_mul_truncDirGauge hD.isOpen hb hk1 hkn hp_r w
      have hv_le_qw : ‖v‖ ≤ 2 * D * truncDirGauge Ω k p_r w := by
        linarith
      have hqw_le : truncDirGauge Ω k p_r w ≤ C * truncDirGauge Ω k p_r v := by
        have hadd : w = v + (w - v) := by abel
        have htri : truncDirGauge Ω k p_r w ≤
            J * (truncDirGauge Ω k p_r v + truncDirGauge Ω k p_r (w - v)) := by
          conv_lhs => rw [hadd]
          exact hJtri k hk1 hkn p_r hp_r v (w - v)
        have hKv : K * ‖v‖ ≤ K * D * truncDirGauge Ω k p_r v := by
          calc K * ‖v‖
              ≤ K * (D * truncDirGauge Ω k p_r v) := mul_le_mul_of_nonneg_left hv_diam hK_nn
            _ = K * D * truncDirGauge Ω k p_r v := (mul_assoc K D _).symm
        have hKD_nn : 0 ≤ K * D * truncDirGauge Ω k p_r v :=
          mul_nonneg (mul_nonneg hK_nn hD_nn) (truncDirGauge_nonneg Ω k p_r v)
        dsimp [C]
        nlinarith [hJ1]
      have hqv_le : truncDirGauge Ω k p_r v ≤ C * truncDirGauge Ω k p_r w := by
        have hadd : v = w + (v - w) := by abel
        have htri : truncDirGauge Ω k p_r v ≤
            J * (truncDirGauge Ω k p_r w + truncDirGauge Ω k p_r (v - w)) := by
          conv_lhs => rw [hadd]
          exact hJtri k hk1 hkn p_r hp_r w (v - w)
        have hKv : K * ‖v‖ ≤ 2 * K * D * truncDirGauge Ω k p_r w := by
          calc K * ‖v‖
              ≤ K * (2 * D * truncDirGauge Ω k p_r w) := mul_le_mul_of_nonneg_left hv_le_qw hK_nn
            _ = 2 * K * D * truncDirGauge Ω k p_r w := by ring
        dsimp [C]
        nlinarith [hJ1]
      refine ⟨?_, hqw_le⟩
      calc C⁻¹ * truncDirGauge Ω k p_r v
          ≤ C⁻¹ * (C * truncDirGauge Ω k p_r w) :=
            mul_le_mul_of_nonneg_left hqv_le (inv_nonneg.mpr hC_pos.le)
        _ = truncDirGauge Ω k p_r w := inv_mul_cancel_left₀ hC_pos.ne' _
    · -- Part 2: `(2.11)`
      intro t ht a
      set r : ℝ := r₀ * Real.exp (-t)
      have hr_pos : 0 < r := mul_pos hr₀_pos (Real.exp_pos (-t))
      have hr_le_r₀ : r ≤ r₀ :=
        mul_le_of_le_one_right hr₀_pos.le (Real.exp_le_one_iff.mpr (by linarith))
      have hr_le : r ≤ rstar := hr_le_r₀.trans hr₀_le
      have hr_lt_r₁ : r < r₁ :=
        (hr_le.trans (min_le_left _ _)).trans_lt (half_lt_self hr₁)
      have hdiff_ν : DifferentiableAt ℝ (outwardUnitNormal Ω) p :=
        differentiableAt_outwardUnitNormal le_rfl hr₁ hcd2 hp
      set p_r := normalCollarPt Ω p r
      have hp_r : p_r ∈ Ω := normalCollarPt_mem hD.isOpen hray hp hr_pos hr_lt_r₁
      set w := fderiv ℝ (fun q => normalCollarPt Ω q r) p v
      set ν := outwardUnitNormal Ω p
      have hH_eq : collarTransverseGauge Ω r₀ k t p v = truncDirGauge Ω k p_r w := rfl
      have hfd_map : fderiv ℝ (fun qt : Cn n × ℝ => normalCollarMap Ω r₀ qt.1 qt.2) (p, t) (v, a) =
          w + a • (r • ν) :=
        fderiv_normalCollarMap_apply hdiff_ν r₀ t v a
      have hmap_pt : normalCollarMap Ω r₀ p t = p_r := rfl
      rw [hmap_pt, hfd_map]
      set u := w + a • (r • ν)
      have hq_rν : truncDirGauge Ω k p_r (r • ν) = 1 :=
        truncDirGauge_normal_eq_one hb hD hs hr₁ hcd2 hgrad_norm hray hp hk1 hkn hr_pos hr_lt_r₁
      have hq_arν : truncDirGauge Ω k p_r (a • (r • ν)) = |a| := by
        rw [truncDirGauge_real_smul, hq_rν, mul_one]
      have hq_narν : truncDirGauge Ω k p_r ((-a) • (r • ν)) = |a| := by
        rw [truncDirGauge_real_smul, abs_neg, hq_rν, mul_one]
      have hw_tang : (⟪ν, w⟫_ℂ).re = 0 := by
        have hw_eq : w = v - r • fderiv ℝ (outwardUnitNormal Ω) p v :=
          fderiv_normalCollarPt_apply hdiff_ν r v
        have horth : (⟪ν, fderiv ℝ (outwardUnitNormal Ω) p v⟫_ℂ).re = 0 :=
          re_inner_fderiv_outwardUnitNormal_eq_zero hr₁ hgrad_norm hp hdiff_ν v
        rw [hw_eq, ← Complex.coe_smul, inner_sub_right, inner_smul_right,
          Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          hv, horth]
        ring
      have hν_inner : ⟪ν, ν⟫_ℂ = 1 := by
        have hnorm : ‖ν‖ = 1 := hgrad_norm p (frontier_subset_tubularNbhd hr₁ hp)
        rw [inner_self_eq_norm_sq_to_K, hnorm]
        simp
      have hu_re : (⟪ν, u⟫_ℂ).re = a * r := by
        dsimp [u]
        rw [smul_smul, ← Complex.coe_smul, inner_add_right, inner_smul_right, hν_inner,
          mul_one, Complex.add_re, hw_tang, Complex.ofReal_re, zero_add]
      have ha_le_qu : |a| ≤ truncDirGauge Ω k p_r u := by
        have habs_le : |a| * r ≤ ‖⟪ν, u⟫_ℂ‖ := by
          calc |a| * r
              = |a * r| := by rw [abs_mul, abs_of_pos hr_pos]
            _ = |(⟪ν, u⟫_ℂ).re| := by rw [hu_re]
            _ ≤ ‖⟪ν, u⟫_ℂ‖ := Complex.abs_re_le_norm _
        calc |a|
            = (|a| * r) / r := (mul_div_cancel_right₀ |a| hr_pos.ne').symm
          _ ≤ ‖⟪ν, u⟫_ℂ‖ / r := div_le_div_of_nonneg_right habs_le hr_pos.le
          _ ≤ truncDirGauge Ω k p_r u :=
              norm_inner_div_le_truncDirGauge hb hD hs hr₁ hcd2 hgrad_norm hray hp hk1 hkn
                hr_pos hr_lt_r₁ u
      have hhi : truncDirGauge Ω k p_r u ≤ L * (|a| + collarTransverseGauge Ω r₀ k t p v) := by
        have htri : truncDirGauge Ω k p_r u ≤
            J * (truncDirGauge Ω k p_r w + truncDirGauge Ω k p_r (a • (r • ν))) :=
          hJtri k hk1 hkn p_r hp_r w (a • (r • ν))
        rw [hq_arν, ← hH_eq] at htri
        have hH_nn : 0 ≤ collarTransverseGauge Ω r₀ k t p v :=
          collarTransverseGauge_nonneg Ω r₀ k t p v
        dsimp [L]
        nlinarith [abs_nonneg a, hJ1]
      have hlo_mul : |a| + collarTransverseGauge Ω r₀ k t p v ≤ L * truncDirGauge Ω k p_r u := by
        have hw_decomp : w = u + (-a) • (r • ν) := by
          dsimp [u]
          rw [neg_smul]
          abel
        have htri : collarTransverseGauge Ω r₀ k t p v ≤
            J * (truncDirGauge Ω k p_r u + truncDirGauge Ω k p_r ((-a) • (r • ν))) := by
          rw [hH_eq]
          conv_lhs => rw [hw_decomp]
          exact hJtri k hk1 hkn p_r hp_r u ((-a) • (r • ν))
        rw [hq_narν] at htri
        dsimp [L]
        nlinarith [hJ1, truncDirGauge_nonneg Ω k p_r u]
      refine ⟨?_, hhi⟩
      calc L⁻¹ * (|a| + collarTransverseGauge Ω r₀ k t p v)
          ≤ L⁻¹ * (L * truncDirGauge Ω k p_r u) :=
            mul_le_mul_of_nonneg_left hlo_mul (inv_nonneg.mpr hL_pos.le)
        _ = truncDirGauge Ω k p_r u := inv_mul_cancel_left₀ hL_pos.ne' _
    · -- Part 3: `(2.12)`
      intro t ht
      obtain ⟨hp_r₀, hbdist_r₀, _, _, hw₀_le, _⟩ := hcollar_est hp hr₀_pos hr₀_le v
      set w₀ := fderiv ℝ (fun q => normalCollarPt Ω q r₀) p v
      have hH0_eq : collarTransverseGauge Ω r₀ k 0 p v =
          truncDirGauge Ω k (normalCollarPt Ω p r₀) w₀ := by
        simp [collarTransverseGauge, normalCollarMap, w₀]
      have hH0_le : collarTransverseGauge Ω r₀ k 0 p v ≤ (2 * ‖v‖) / r₀ := by
        rw [hH0_eq]
        calc truncDirGauge Ω k (normalCollarPt Ω p r₀) w₀
            ≤ ‖w₀‖ / bdist Ω (normalCollarPt Ω p r₀) :=
              (dirSupportGauge_le_truncDirGauge_and_le_div_bdist hD.isOpen hb hk1 hkn hp_r₀ w₀).2
          _ = ‖w₀‖ / r₀ := by rw [hbdist_r₀]
          _ ≤ (2 * ‖v‖) / r₀ := div_le_div_of_nonneg_right hw₀_le hr₀_pos.le
      set r : ℝ := r₀ * Real.exp (-t)
      have hr_pos : 0 < r := mul_pos hr₀_pos (Real.exp_pos (-t))
      have hr_le : r ≤ rstar :=
        (mul_le_of_le_one_right hr₀_pos.le (Real.exp_le_one_iff.mpr (by linarith))).trans hr₀_le
      obtain ⟨hp_r, _, _, _, _, hv_le_2wt⟩ := hcollar_est hp hr_pos hr_le v
      set w_t := fderiv ℝ (fun q => normalCollarPt Ω q r) p v
      have hHt_eq : collarTransverseGauge Ω r₀ k t p v =
          truncDirGauge Ω k (normalCollarPt Ω p r) w_t := rfl
      have hwt_diam : ‖w_t‖ ≤ D * collarTransverseGauge Ω r₀ k t p v := by
        rw [hHt_eq]
        exact norm_le_diam_mul_truncDirGauge hD.isOpen hb hk1 hkn hp_r w_t
      have hv_le_Ht : 2 * ‖v‖ ≤ 4 * D * collarTransverseGauge Ω r₀ k t p v := by
        linarith
      calc collarTransverseGauge Ω r₀ k 0 p v
          ≤ (2 * ‖v‖) / r₀ := hH0_le
        _ ≤ (4 * D * collarTransverseGauge Ω r₀ k t p v) / r₀ :=
            div_le_div_of_nonneg_right hv_le_Ht hr₀_pos.le
        _ = (4 * D / r₀) * collarTransverseGauge Ω r₀ k t p v :=
            mul_div_right_comm (4 * D) _ r₀
        _ ≤ B * collarTransverseGauge Ω r₀ k t p v :=
            mul_le_mul_of_nonneg_right (le_max_right _ _)
              (collarTransverseGauge_nonneg Ω r₀ k t p v)

/-- Part 1 of Lemma 2.6 (paper, (2.10)): on a bounded `C²` domain `Ω` satisfying the complex
support condition, there exist a collar threshold `rstar > 0` and `C ≥ 1` such that for all
`p ∈ frontier Ω`, `1 ≤ k ≤ n`, `v ∈ T_p ∂Ω`, and `0 < r ≤ rstar`,
`C⁻¹ q^{(k)}_Ω(p_r; v) ≤ q^{(k)}_Ω(p_r; D_p(p_r) v) ≤ C q^{(k)}_Ω(p_r; v)`. -/
theorem lem_2_6_1 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hC2 : HasCkBoundary 2 Ω) (hs : HasComplexSupports Ω) :
    ∃ rstar C : ℝ, 0 < rstar ∧ 1 ≤ C ∧
      ∀ p ∈ frontier Ω, ∀ k : ℕ, 1 ≤ k → k ≤ n →
        ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
          ∀ r : ℝ, 0 < r → r ≤ rstar →
            C⁻¹ * truncDirGauge Ω k (normalCollarPt Ω p r) v ≤
              truncDirGauge Ω k (normalCollarPt Ω p r)
                (fderiv ℝ (fun q => normalCollarPt Ω q r) p v) ∧
            truncDirGauge Ω k (normalCollarPt Ω p r)
                (fderiv ℝ (fun q => normalCollarPt Ω q r) p v) ≤
              C * truncDirGauge Ω k (normalCollarPt Ω p r) v := by
  obtain ⟨rstar, C, _, hrstar, hC, _, hall⟩ := lem_2_6_core Ω hb hD hC2 hs
  obtain ⟨_, _, hB⟩ := hall rstar hrstar le_rfl
  exact ⟨rstar, C, hrstar, hC, fun p hp k hk1 hkn v hv r hr_pos hr_le =>
    (hB p hp k hk1 hkn v hv).1 r hr_pos hr_le⟩

/-- Part 2 of Lemma 2.6 (paper, (2.11)): on a bounded `C²` domain `Ω` satisfying the complex
support condition, there exist a collar threshold `rstar > 0` and `L ≥ 1` such that for every
collar radius `0 < r₀ ≤ rstar`, all `p ∈ frontier Ω`, `1 ≤ k ≤ n`, `v ∈ T_p ∂Ω`, `t ≥ 0`, and
`a ∈ ℝ`, `q^{(k)}_Ω(Ψ(p, t); DΨ(p, t)(v, a))` is `L`-comparable to `|a| + H^{(k)}_t(p; v)`. -/
theorem lem_2_6_2 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hC2 : HasCkBoundary 2 Ω) (hs : HasComplexSupports Ω) :
    ∃ rstar L : ℝ, 0 < rstar ∧ 1 ≤ L ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
        ∀ p ∈ frontier Ω, ∀ k : ℕ, 1 ≤ k → k ≤ n →
          ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
            ∀ t : ℝ, 0 ≤ t → ∀ a : ℝ,
              L⁻¹ * (|a| + collarTransverseGauge Ω r₀ k t p v) ≤
                truncDirGauge Ω k (normalCollarMap Ω r₀ p t)
                  (fderiv ℝ (fun qt : Cn n × ℝ => normalCollarMap Ω r₀ qt.1 qt.2) (p, t) (v, a)) ∧
              truncDirGauge Ω k (normalCollarMap Ω r₀ p t)
                  (fderiv ℝ (fun qt : Cn n × ℝ => normalCollarMap Ω r₀ qt.1 qt.2) (p, t) (v, a)) ≤
                L * (|a| + collarTransverseGauge Ω r₀ k t p v) := by
  obtain ⟨rstar, _, L, hrstar, _, hL, hall⟩ := lem_2_6_core Ω hb hD hC2 hs
  refine ⟨rstar, L, hrstar, hL, fun r₀ hr₀_pos hr₀_le p hp k hk1 hkn v hv t ht a => ?_⟩
  obtain ⟨_, _, hB⟩ := hall r₀ hr₀_pos hr₀_le
  exact (hB p hp k hk1 hkn v hv).2.1 t ht a

/-- Part 3 of Lemma 2.6 (paper, (2.12)): on a bounded `C²` domain `Ω` satisfying the complex
support condition, there exists a collar threshold `rstar > 0` such that for every collar radius
`0 < r₀ ≤ rstar` there is `B ≥ 1` with `H^{(k)}_0(p; v) ≤ B H^{(k)}_t(p; v)` for all
`p ∈ frontier Ω`, `1 ≤ k ≤ n`, `v ∈ T_p ∂Ω`, and `t ≥ 0`. -/
theorem lem_2_6_3 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hC2 : HasCkBoundary 2 Ω) (hs : HasComplexSupports Ω) :
    ∃ rstar : ℝ, 0 < rstar ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
        ∃ B : ℝ, 1 ≤ B ∧
          ∀ p ∈ frontier Ω, ∀ k : ℕ, 1 ≤ k → k ≤ n →
            ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
              ∀ t : ℝ, 0 ≤ t →
                collarTransverseGauge Ω r₀ k 0 p v ≤ B * collarTransverseGauge Ω r₀ k t p v := by
  obtain ⟨rstar, _, _, hrstar, _, _, hall⟩ := lem_2_6_core Ω hb hD hC2 hs
  refine ⟨rstar, hrstar, fun r₀ hr₀_pos hr₀_le => ?_⟩
  obtain ⟨B, hB1, hB⟩ := hall r₀ hr₀_pos hr₀_le
  exact ⟨B, hB1, fun p hp k hk1 hkn v hv t ht => (hB p hp k hk1 hkn v hv).2.2 t ht⟩

/-- [lem:normal-splitting] **Lemma 2.6** (Normal splitting). Suppose that `Ω ⊂ ℂⁿ` is a bounded
domain (`hb : Bornology.IsBounded Ω`, `hD : IsDomain Ω`) with `C²` boundary (`hC2 : HasCkBoundary 2 Ω`)
satisfying the complex support condition (`hs : HasComplexSupports Ω`). Encode "and `r₀` is as in
(2.1), decreased if necessary" via a threshold `rstar > 0` and constants `C, L ≥ 1` (independent of
`r₀ ∈ (0, rstar]`) such that for every `0 < r₀ ≤ rstar` there is `B ≥ 1` (depending on `Ω` and `r₀`)
satisfying, for all `p ∈ frontier Ω`, `1 ≤ k ≤ n`, `v ∈ T_p ∂Ω`
(`(⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0`), `0 < r ≤ r₀`, `t ≥ 0`, and `a ∈ ℝ`:
1. `C⁻¹ q^{(k)}_Ω(p_r; v) ≤ q^{(k)}_Ω(p_r; D_p(p_r) v) ≤ C q^{(k)}_Ω(p_r; v)` ((2.10)),
2. `L⁻¹ (|a| + H^{(k)}_t(p; v)) ≤ q^{(k)}_Ω(Ψ(p, t); DΨ(p, t)(v, a)) ≤ L (|a| + H^{(k)}_t(p; v))` ((2.11)),
3. `H^{(k)}_0(p; v) ≤ B H^{(k)}_t(p; v)` ((2.12)). -/
theorem lem_2_6 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hC2 : HasCkBoundary 2 Ω) (hs : HasComplexSupports Ω) :
    ∃ rstar C L : ℝ, 0 < rstar ∧ 1 ≤ C ∧ 1 ≤ L ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
        ∃ B : ℝ, 1 ≤ B ∧
          ∀ p ∈ frontier Ω, ∀ k : ℕ, 1 ≤ k → k ≤ n →
            ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
              (∀ r : ℝ, 0 < r → r ≤ r₀ →
                C⁻¹ * truncDirGauge Ω k (normalCollarPt Ω p r) v ≤
                  truncDirGauge Ω k (normalCollarPt Ω p r)
                    (fderiv ℝ (fun q => normalCollarPt Ω q r) p v) ∧
                truncDirGauge Ω k (normalCollarPt Ω p r)
                    (fderiv ℝ (fun q => normalCollarPt Ω q r) p v) ≤
                  C * truncDirGauge Ω k (normalCollarPt Ω p r) v) ∧
              (∀ t : ℝ, 0 ≤ t → ∀ a : ℝ,
                L⁻¹ * (|a| + collarTransverseGauge Ω r₀ k t p v) ≤
                  truncDirGauge Ω k (normalCollarMap Ω r₀ p t)
                    (fderiv ℝ (fun qt : Cn n × ℝ => normalCollarMap Ω r₀ qt.1 qt.2) (p, t) (v, a)) ∧
                truncDirGauge Ω k (normalCollarMap Ω r₀ p t)
                    (fderiv ℝ (fun qt : Cn n × ℝ => normalCollarMap Ω r₀ qt.1 qt.2) (p, t) (v, a)) ≤
                  L * (|a| + collarTransverseGauge Ω r₀ k t p v)) ∧
              (∀ t : ℝ, 0 ≤ t →
                collarTransverseGauge Ω r₀ k 0 p v ≤ B * collarTransverseGauge Ω r₀ k t p v) :=
  lem_2_6_core Ω hb hD hC2 hs

end CConvexGromov.Paper
