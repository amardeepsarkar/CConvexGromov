import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.RealStructure
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.WzQuadrilaterals
import CConvexGromov.Cited.HopfRinow
import CConvexGromov.Cited.WzCollar
import CConvexGromov.Paper.S03.Lem_3_1
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 3: Theorem 3.2 (Hardy collar criterion)

Formalizes `[thm:hardy]` from Section 3.1 of A. D. Sarkar,
*ℂ-convexity, Gromov hyperbolicity, finite type, and subelliptic estimates*.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Set

/-! ### Private helpers for `H` and its primitive `Ĥ` -/

private lemma thm_3_2_H_zero {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    {t : ℝ} (ht : 0 ≤ t) {p : Cn n} (hp : p ∈ M) :
    H t p 0 = 0 := by
  simpa using hhom t ht p hp 0 0

private lemma thm_3_2_H_nonneg {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    {t : ℝ} (ht : 0 ≤ t) {p : Cn n} (hp : p ∈ M) (v : Cn n) :
    0 ≤ H t p v := by
  by_cases hv : v = 0
  · subst hv
    rw [thm_3_2_H_zero hhom ht hp]
  · exact (hpos t ht p hp v hv).le

private lemma thm_3_2_H_real_smul {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    {t : ℝ} (ht : 0 ≤ t) {p : Cn n} (hp : p ∈ M) (a : ℝ) (v : Cn n) :
    H t p (a • v) = |a| * H t p v := by
  have hsmul : a • v = (a : ℂ) • v := by ext i; simp [Complex.real_smul]
  rw [hsmul, hhom t ht p hp a v]

private lemma thm_3_2_H_neg {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    {t : ℝ} (ht : 0 ≤ t) {p : Cn n} (hp : p ∈ M) (v : Cn n) :
    H t p (-v) = H t p v := by
  have hneg : (-v : Cn n) = ((-1 : ℝ) : ℂ) • v := by simp
  rw [hneg, hhom t ht p hp (-1) v]
  simp

private lemma thm_3_2_unit_mem_sphere {n : ℕ} {v : Cn n} (hv : v ≠ 0) :
    ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ Metric.sphere (0 : Cn n) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma thm_3_2_H_hom_norm {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    {t : ℝ} (ht : 0 ≤ t) {p : Cn n} (hp : p ∈ M) {v : Cn n} (hv : v ≠ 0) :
    H t p v = ‖v‖ * H t p (((‖v‖⁻¹ : ℝ) : ℂ) • v) := by
  have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hv_eq : ((‖v‖ : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v)) = v := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hv_ne, Complex.ofReal_one, one_smul]
  conv_lhs => rw [← hv_eq]
  rw [hhom t ht p hp ‖v‖ (((‖v‖⁻¹ : ℝ) : ℂ) • v), abs_of_nonneg (norm_nonneg v)]

private lemma thm_3_2_H_cont_u {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    {p : Cn n} (hp : p ∈ M) (v : Cn n) :
    ContinuousOn (fun u : ℝ => H u p v) (Set.Ici (0 : ℝ)) :=
  hcont.comp (continuous_id.prodMk (continuous_const (y := (p, v)))).continuousOn
    (fun _ hs => ⟨hs, hp, trivial⟩)

private lemma thm_3_2_primitive_cont {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ)) :
    ContinuousOn
      (fun x : ℝ × Cn n × Cn n => H 0 x.2.1 x.2.2 + ∫ u in (0 : ℝ)..x.1, H u x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ) := by
  have h0_cont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H 0 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ) :=
    hcont.comp (continuous_const.prodMk continuous_snd).continuousOn
      (fun _ hx => ⟨Set.mem_Ici.mpr (le_refl (0 : ℝ)), hx.2.1, trivial⟩)
  let S : Set (Cn n × Cn n) := M ×ˢ Set.univ
  let f : (ℝ × S) → ℝ → ℝ := fun x u => H (max u 0) x.2.1.1 x.2.1.2
  have hf_uncurry : Continuous f.uncurry := by
    have hg : Continuous (fun y : (ℝ × S) × ℝ => (max y.2 (0 : ℝ), y.1.2.1.1, y.1.2.1.2)) :=
      (continuous_snd.max continuous_const).prodMk
        ((continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).fst.prodMk
          (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).snd)
    exact hcont.comp_continuous hg (fun y => ⟨le_max_right y.2 0, y.1.2.2.1, trivial⟩)
  have hint_cont_sub : Continuous (fun x : ℝ × S => ∫ u in (0 : ℝ)..x.1, f x u) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hf_uncurry continuous_fst
  have hint_cont : ContinuousOn
      (fun x : ℝ × Cn n × Cn n => ∫ u in (0 : ℝ)..x.1, H u x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ) := by
    rw [continuousOn_iff_continuous_domRestrict]
    let emb : (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ) → ℝ × S :=
      fun z => (z.1.1, ⟨z.1.2, ⟨z.2.2.1, trivial⟩⟩)
    have hemb : Continuous emb :=
      continuous_subtype_val.fst.prodMk (Continuous.subtype_mk continuous_subtype_val.snd _)
    have heq : (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ).domRestrict
        (fun x : ℝ × Cn n × Cn n => ∫ u in (0 : ℝ)..x.1, H u x.2.1 x.2.2) =
        (fun x : ℝ × S => ∫ u in (0 : ℝ)..x.1, f x u) ∘ emb := by
      ext z
      dsimp only [Set.domRestrict_apply, Function.comp_apply, emb, f]
      apply intervalIntegral.integral_congr
      intro u hu
      have hz0 : (0 : ℝ) ≤ z.1.1 := z.2.1
      rw [Set.uIcc_of_le hz0] at hu
      dsimp only
      rw [max_eq_left hu.1]
    rw [heq]
    exact hint_cont_sub.comp hemb
  exact h0_cont.add hint_cont

private lemma thm_3_2_primitive_hom {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v) :
    ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n),
      (H 0 p ((a : ℂ) • v) + ∫ u in (0 : ℝ)..t, H u p ((a : ℂ) • v)) =
        |a| * (H 0 p v + ∫ u in (0 : ℝ)..t, H u p v) := by
  intro t ht p hp a v
  have hint : (∫ u in (0 : ℝ)..t, H u p ((a : ℂ) • v)) =
      |a| * ∫ u in (0 : ℝ)..t, H u p v := by
    have hcongr : (∫ u in (0 : ℝ)..t, H u p ((a : ℂ) • v)) =
        ∫ u in (0 : ℝ)..t, |a| * H u p v := by
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le ht] at hu
      exact hhom u hu.1 p hp a v
    rw [hcongr, intervalIntegral.integral_const_mul]
  rw [hhom 0 le_rfl p hp a v, hint, mul_add]

private lemma thm_3_2_primitive_pos {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v) :
    ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 →
      0 < H 0 p v + ∫ u in (0 : ℝ)..t, H u p v := by
  intro t ht p hp v hv
  have h0_pos : 0 < H 0 p v := hpos 0 le_rfl p hp v hv
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..t, H u p v :=
    intervalIntegral.integral_nonneg ht (fun u hu => thm_3_2_H_nonneg hhom hpos hu.1 hp v)
  linarith

private lemma thm_3_2_H_slab_upper {n : ℕ} {M : Set (Cn n)} (hM : IsCompact M)
    {H : ℝ → Cn n → Cn n → ℝ}
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (T : ℝ) :
    ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ p ∈ M, ∀ v : Cn n,
      H t p v ≤ C_T * ‖v‖ := by
  let S : Set (Cn n) := Metric.sphere (0 : Cn n) 1
  let K : Set (ℝ × Cn n × Cn n) := Set.Icc (0 : ℝ) T ×ˢ M ×ˢ S
  by_cases hK : K.Nonempty
  · have hK_comp : IsCompact K := isCompact_Icc.prod (hM.prod (isCompact_sphere 0 1))
    have hK_sub : K ⊆ Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ := fun _ hx =>
      ⟨hx.1.1, hx.2.1, trivial⟩
    obtain ⟨x₀, _, hx₀_max⟩ := hK_comp.exists_isMaxOn hK (hcont.mono hK_sub)
    let C_T : ℝ := max 0 (H x₀.1 x₀.2.1 x₀.2.2)
    refine ⟨C_T, le_max_left 0 _, fun t ht p hp v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      rw [thm_3_2_H_zero hhom ht.1 hp, norm_zero, mul_zero]
    · let u : Cn n := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hu_mem : (t, p, u) ∈ K := ⟨ht, hp, thm_3_2_unit_mem_sphere hv⟩
      have hu_le : H t p u ≤ C_T :=
        (isMaxOn_iff.mp hx₀_max (t, p, u) hu_mem).trans (le_max_right 0 _)
      rw [thm_3_2_H_hom_norm hhom ht.1 hp hv, mul_comm]
      exact mul_le_mul_of_nonneg_right hu_le (norm_nonneg v)
  · refine ⟨0, le_rfl, fun t ht p hp v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      rw [thm_3_2_H_zero hhom ht.1 hp, norm_zero, mul_zero]
    · exact False.elim (hK ⟨(t, p, ((‖v‖⁻¹ : ℝ) : ℂ) • v), ht, hp, thm_3_2_unit_mem_sphere hv⟩)

/-! ### Private Lipschitz, derivative, and curve reachability helpers -/

private lemma thm_3_2_dist_fst_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x y : α × β) : dist x.1 y.1 ≤ dist x y := by
  rw [Prod.dist_eq]
  exact le_max_left _ _

private lemma thm_3_2_dist_snd_le {α β : Type*} [PseudoMetricSpace α] [PseudoMetricSpace β]
    (x y : α × β) : dist x.2 y.2 ≤ dist x y := by
  rw [Prod.dist_eq]
  exact le_max_right _ _

open scoped NNReal Topology in
private lemma thm_3_2_norm_deriv_le_of_lipschitz {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {K : ℝ≥0} {f : ℝ → E} (hf : LipschitzWith K f) (s : ℝ) :
    ‖deriv f s‖ ≤ K := by
  by_cases hd : DifferentiableAt ℝ f s
  · exact hd.hasDerivAt.le_of_lipschitz hf
  · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]
    exact NNReal.coe_nonneg K

open scoped Topology in
private lemma thm_3_2_abs_deriv_le_of_dist_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {g : ℝ → ℝ} {s : ℝ}
    (hf : DifferentiableAt ℝ f s) (hfg : ∀ r : ℝ, |g r - g s| ≤ ‖f r - f s‖) :
    |deriv g s| ≤ ‖deriv f s‖ := by
  by_cases hg : DifferentiableAt ℝ g s
  · have hg_sl : Filter.Tendsto (fun r : ℝ => |slope g s r|) (𝓝[≠] s) (𝓝 |deriv g s|) :=
      continuous_abs.continuousAt.tendsto.comp (hasDerivAt_iff_tendsto_slope.mp hg.hasDerivAt)
    have hf_sl : Filter.Tendsto (fun r : ℝ => ‖slope f s r‖) (𝓝[≠] s) (𝓝 ‖deriv f s‖) :=
      continuous_norm.continuousAt.tendsto.comp (hasDerivAt_iff_tendsto_slope.mp hf.hasDerivAt)
    refine le_of_tendsto_of_tendsto hg_sl hf_sl (Filter.Eventually.of_forall fun r => ?_)
    dsimp only [slope, vsub_eq_sub]
    rw [smul_eq_mul, abs_mul, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hfg r) (abs_nonneg _)
  · rw [deriv_zero_of_not_differentiableAt hg, abs_zero]
    exact norm_nonneg _

private lemma thm_3_2_deriv_prod {n : ℕ} {σ : ℝ → Cn n × ℝ} {s : ℝ}
    (hd : DifferentiableAt ℝ σ s) :
    DifferentiableAt ℝ (fun r => (σ r).1) s ∧
    DifferentiableAt ℝ (fun r => (σ r).2) s ∧
    deriv (fun r => (σ r).1) s = (deriv σ s).1 ∧
    deriv (fun r => (σ r).2) s = (deriv σ s).2 := by
  have hd1 : HasDerivAt (fun r => (σ r).1) (deriv σ s).1 s :=
    (ContinuousLinearMap.fst ℝ (Cn n) ℝ).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt
  have hd2 : HasDerivAt (fun r => (σ r).2) (deriv σ s).2 s :=
    (ContinuousLinearMap.snd ℝ (Cn n) ℝ).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt
  exact ⟨hd1.differentiableAt, hd2.differentiableAt, hd1.deriv, hd2.deriv⟩

private lemma thm_3_2_deriv_comp_linear {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (σ : ℝ → E) (d c t : ℝ) :
    deriv (fun s : ℝ => σ (d + c * s)) t = c • deriv σ (d + c * t) := by
  by_cases hc : c = 0
  · subst hc
    simp only [zero_mul, add_zero, zero_smul]
    exact deriv_const t (σ d)
  · by_cases hd : DifferentiableAt ℝ σ (d + c * t)
    · have hlin : HasDerivAt (fun s : ℝ => d + c * s) c t := by
        simpa using ((hasDerivAt_id t).const_mul c).const_add d
      have hcomp : HasDerivAt (σ ∘ fun s : ℝ => d + c * s) (c • deriv σ (d + c * t)) t :=
        hd.hasDerivAt.scomp t hlin
      exact hcomp.deriv
    · have hd' : ¬ DifferentiableAt ℝ (fun s : ℝ => σ (d + c * s)) t := by
        intro h
        apply hd
        have harg : (fun u : ℝ => c⁻¹ * (u - d)) (d + c * t) = t := by
          field_simp [hc]
          ring
        have h1 : DifferentiableAt ℝ (fun s : ℝ => σ (d + c * s))
            ((fun u : ℝ => c⁻¹ * (u - d)) (d + c * t)) := harg.symm ▸ h
        have hin : DifferentiableAt ℝ (fun u : ℝ => c⁻¹ * (u - d)) (d + c * t) :=
          (differentiableAt_id.sub_const d).const_mul c⁻¹
        have hcomp := DifferentiableAt.comp (d + c * t) h1 hin
        have heq : ((fun s : ℝ => σ (d + c * s)) ∘ fun u : ℝ => c⁻¹ * (u - d)) = σ := by
          ext u
          dsimp only [Function.comp]
          congr 1
          field_simp [hc]
          ring
        rwa [heq] at hcomp
      rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', smul_zero]

private lemma thm_3_2_abs_max_sub_le (a b u : ℝ) :
    |max (a - u) 0 - max (b - u) 0| ≤ |a - b| := by
  rw [max_def, max_def]
  split_ifs <;> rw [abs_le] <;> constructor <;>
    linarith [le_abs_self (a - b), neg_le_abs (a - b), abs_nonneg (a - b)]

private lemma thm_3_2_collarGauge_two_smul {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v) :
    ∀ w ∈ M ×ˢ Set.Ici (0 : ℝ), ∀ v : Cn n × ℝ,
      collarGauge H w ((2 : ℝ) • v) ≤ 2 * collarGauge H w v := by
  intro w hw v
  rw [collarGauge_real_smul 2 (thm_3_2_H_real_smul hhom hw.2 hw.1 2 v.1),
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]

open scoped ENNReal NNReal in
private lemma thm_3_2_collarGauge_curve_props {n : ℕ} {M : Set (Cn n)} (hM : IsCompact M)
    {H : ℝ → Cn n → Cn n → ℝ}
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    {x y : Cn n × ℝ} {σ : ℝ → Cn n × ℝ}
    (hσ : IsAdmissibleCurve (M ×ˢ Set.Ici (0 : ℝ)) x y σ) :
    let g : ℝ → ℝ := fun s => collarGauge H (σ (clampUnit s)) (deriv σ s)
    Measurable g ∧
    (∀ s : ℝ, 0 ≤ g s) ∧
    (∃ M_bd : ℝ, 0 ≤ M_bd ∧ ∀ s : ℝ, g s ≤ M_bd) ∧
    gaugeLength (collarGauge H) σ = ENNReal.ofReal (∫ s in (0 : ℝ)..1, g s) ∧
    gaugeLength (collarGauge H) σ ≠ ⊤ := by
  intro g
  obtain ⟨⟨K, hK_lip⟩, _, _, hσ_mem⟩ := hσ
  have hσ_clamp_cont : Continuous (fun s : ℝ => σ (clampUnit s)) :=
    hK_lip.continuous.comp lipschitzWith_clampUnit.continuous
  have hderiv_meas : Measurable (deriv σ) := measurable_deriv σ
  let D : Set (ℝ × Cn n × Cn n) := Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ
  have hH_sub_cont : Continuous (D.domRestrict (fun z : ℝ × Cn n × Cn n => H z.1 z.2.1 z.2.2)) :=
    continuousOn_iff_continuous_domRestrict.mp hcont
  let T_map : ℝ → D := fun s =>
    ⟨((σ (clampUnit s)).2, (σ (clampUnit s)).1, (deriv σ s).1),
      ⟨(hσ_mem _ (clampUnit_mem_Icc s)).2, (hσ_mem _ (clampUnit_mem_Icc s)).1, trivial⟩⟩
  have hT_meas : Measurable T_map :=
    Measurable.subtype_mk
      (hσ_clamp_cont.snd.measurable.prodMk
        (hσ_clamp_cont.fst.measurable.prodMk hderiv_meas.fst))
  have hH_meas : Measurable (fun s : ℝ => H (σ (clampUnit s)).2 (σ (clampUnit s)).1 (deriv σ s).1) :=
    hH_sub_cont.measurable.comp hT_meas
  have hg_meas : Measurable g :=
    (continuous_abs.measurable.comp hderiv_meas.snd).add hH_meas
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s => by
    have hmem := hσ_mem _ (clampUnit_mem_Icc s)
    exact add_nonneg (abs_nonneg _) (thm_3_2_H_nonneg hhom hpos hmem.2 hmem.1 _)
  let T_top : ℝ := |(σ 0).2| + (K : ℝ)
  have hσ2_le : ∀ s : ℝ, (σ (clampUnit s)).2 ∈ Set.Icc (0 : ℝ) T_top := by
    intro s
    refine ⟨(hσ_mem _ (clampUnit_mem_Icc s)).2, ?_⟩
    have hlip_dist : dist (σ (clampUnit s)) (σ 0) ≤ (K : ℝ) * dist (clampUnit s) 0 :=
      hK_lip.dist_le_mul _ _
    have hclamp_le : dist (clampUnit s) 0 ≤ 1 := by
      have hc := clampUnit_mem_Icc s
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hc.1]
      exact hc.2
    have h2 : |(σ (clampUnit s)).2 - (σ 0).2| ≤ (K : ℝ) := by
      calc |(σ (clampUnit s)).2 - (σ 0).2|
          = dist (σ (clampUnit s)).2 (σ 0).2 := (Real.dist_eq _ _).symm
        _ ≤ dist (σ (clampUnit s)) (σ 0) := thm_3_2_dist_snd_le _ _
        _ ≤ (K : ℝ) * dist (clampUnit s) 0 := hlip_dist
        _ ≤ (K : ℝ) * 1 := mul_le_mul_of_nonneg_left hclamp_le (NNReal.coe_nonneg K)
        _ = (K : ℝ) := mul_one _
    have h0_le : (σ 0).2 ≤ |(σ 0).2| := le_abs_self _
    linarith [(abs_sub_le_iff.mp h2).1]
  obtain ⟨C_T, hC_T_nn, hC_T⟩ := thm_3_2_H_slab_upper hM hcont hhom T_top
  let M_bd : ℝ := (K : ℝ) + C_T * (K : ℝ)
  have hM_bd_nn : 0 ≤ M_bd := by positivity
  have hg_le : ∀ s : ℝ, g s ≤ M_bd := by
    intro s
    have hnorm_d : ‖deriv σ s‖ ≤ (K : ℝ) := thm_3_2_norm_deriv_le_of_lipschitz hK_lip s
    have hd2 : |(deriv σ s).2| ≤ (K : ℝ) := (norm_snd_le (deriv σ s)).trans hnorm_d
    have hd1 : ‖(deriv σ s).1‖ ≤ (K : ℝ) := (norm_fst_le (deriv σ s)).trans hnorm_d
    have hH_le : H (σ (clampUnit s)).2 (σ (clampUnit s)).1 (deriv σ s).1 ≤ C_T * (K : ℝ) :=
      (hC_T _ (hσ2_le s) _ (hσ_mem _ (clampUnit_mem_Icc s)).1 _).trans
        (mul_le_mul_of_nonneg_left hd1 hC_T_nn)
    dsimp only [g, collarGauge]
    linarith
  have hg_int_Icc : IntegrableOn g (Icc (0 : ℝ) 1) volume :=
    (continuousOn_const (c := M_bd)).integrableOn_Icc.mono' hg_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s => by rw [Real.norm_of_nonneg (hg_nn s)]; exact hg_le s)
  have hlen_eq : gaugeLength (collarGauge H) σ = ENNReal.ofReal (∫ s in (0 : ℝ)..1, g s) := by
    unfold gaugeLength
    have hcongr : ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (collarGauge H (σ s) (deriv σ s)) =
        ∫⁻ s in Icc (0 : ℝ) 1, ENNReal.ofReal (g s) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun s hs => ?_
      dsimp only [g]
      rw [clampUnit_eq_self hs]
    rw [hcongr, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hg_int_Icc
        (Filter.Eventually.of_forall hg_nn),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  exact ⟨hg_meas, hg_nn, ⟨M_bd, hM_bd_nn, hg_le⟩, hlen_eq, hlen_eq ▸ ENNReal.ofReal_ne_top⟩

private lemma thm_3_2_reach_M {n : ℕ} {M : Set (Cn n)} (hMc : IsConnected M)
    (hM_lip : ∃ δ > 0, ∃ K ≥ 0, ∀ p ∈ M, ∀ q ∈ M, ‖p - q‖ < δ →
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖σ s - σ t‖ ≤ K * ‖p - q‖ * |s - t|) :
    ∀ p₁ ∈ M, ∀ p₂ ∈ M, ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p₁ p₂ σ := by
  obtain ⟨δ, hδ_pos, _, _, hlip⟩ := hM_lip
  intro p₁ hp₁ p₂ hp₂
  let R₁ : Set (Cn n) := {q ∈ M | ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p₁ q σ}
  let R₂ : Set (Cn n) := {q ∈ M | ¬ ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p₁ q σ}
  let U₁ : Set (Cn n) := ⋃ q ∈ R₁, Metric.ball q (δ / 2)
  let U₂ : Set (Cn n) := ⋃ q ∈ R₂, Metric.ball q (δ / 2)
  have hU₁_open : IsOpen U₁ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hU₂_open : IsOpen U₂ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hhalf_pos : 0 < δ / 2 := half_pos hδ_pos
  have hsub : M ⊆ U₁ ∪ U₂ := by
    intro q hq
    by_cases hreach : ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p₁ q σ
    · exact Or.inl (Set.mem_biUnion ⟨hq, hreach⟩ (Metric.mem_ball_self hhalf_pos))
    · exact Or.inr (Set.mem_biUnion ⟨hq, hreach⟩ (Metric.mem_ball_self hhalf_pos))
  have hdisj : Disjoint U₁ U₂ := by
    rw [Set.disjoint_left]
    intro z hz₁ hz₂
    rcases Set.mem_iUnion₂.mp hz₁ with ⟨q₁, ⟨hq₁M, σ₁, hσ₁⟩, hzq₁⟩
    rcases Set.mem_iUnion₂.mp hz₂ with ⟨q₂, ⟨hq₂M, hnot₂⟩, hzq₂⟩
    rw [Metric.mem_ball] at hzq₁ hzq₂
    have hdist : ‖q₁ - q₂‖ < δ := by
      rw [← dist_eq_norm]
      calc dist q₁ q₂ ≤ dist q₁ z + dist z q₂ := dist_triangle q₁ z q₂
        _ = dist z q₁ + dist z q₂ := by rw [dist_comm q₁ z]
        _ < δ / 2 + δ / 2 := add_lt_add hzq₁ hzq₂
        _ = δ := add_halves δ
    obtain ⟨τ, hτ, _⟩ := hlip q₁ hq₁M q₂ hq₂M hdist
    exact hnot₂ ⟨concatCurve σ₁ τ, hσ₁.concat hτ⟩
  have hp₁_R₁ : p₁ ∈ R₁ := ⟨hp₁, ⟨fun _ => p₁, IsAdmissibleCurve.const hp₁⟩⟩
  have hp₁_U₁ : p₁ ∈ U₁ := Set.mem_biUnion hp₁_R₁ (Metric.mem_ball_self hhalf_pos)
  have hM_sub_U₁ : M ⊆ U₁ :=
    hMc.isPreconnected.subset_left_of_subset_union hU₁_open hU₂_open hdisj hsub ⟨p₁, hp₁, hp₁_U₁⟩
  by_contra hnot
  have hp₂_U₂ : p₂ ∈ U₂ := Set.mem_biUnion ⟨hp₂, hnot⟩ (Metric.mem_ball_self hhalf_pos)
  exact Set.disjoint_left.mp hdisj (hM_sub_U₁ hp₂) hp₂_U₂

open scoped NNReal in
private lemma thm_3_2_reach_X {n : ℕ} {M : Set (Cn n)} (hMc : IsConnected M)
    (hM_lip : ∃ δ > 0, ∃ K ≥ 0, ∀ p ∈ M, ∀ q ∈ M, ‖p - q‖ < δ →
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖σ s - σ t‖ ≤ K * ‖p - q‖ * |s - t|) :
    ∀ x ∈ M ×ˢ Set.Ici (0 : ℝ), ∀ y ∈ M ×ˢ Set.Ici (0 : ℝ),
      ∃ σ : ℝ → Cn n × ℝ, IsAdmissibleCurve (M ×ˢ Set.Ici (0 : ℝ)) x y σ := by
  intro x hx y hy
  obtain ⟨σ₁, ⟨K₁, hlip₁⟩, hσ₁_0, hσ₁_1, hσ₁_mem⟩ := thm_3_2_reach_M hMc hM_lip x.1 hx.1 y.1 hy.1
  have hseg : ∀ t ∈ Set.Icc (0 : ℝ) 1, x.2 + t • (y.2 - x.2) ∈ Set.Ici (0 : ℝ) := by
    intro t ht
    simp only [Set.mem_Ici, smul_eq_mul]
    calc (0 : ℝ) ≤ (1 - t) * x.2 + t * y.2 :=
          add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.2) (mul_nonneg ht.1 hy.2)
      _ = x.2 + t * (y.2 - x.2) := by ring
  obtain ⟨⟨K₂, hlip₂⟩, hσ₂_0, hσ₂_1, hσ₂_mem⟩ := isAdmissibleCurve_segmentCurve hseg
  refine ⟨fun t => (σ₁ t, segmentCurve x.2 y.2 t),
    ⟨⟨max K₁ K₂, lipschitzWith_iff_dist_le_mul.mpr fun s t => ?_⟩,
      Prod.ext hσ₁_0 hσ₂_0, Prod.ext hσ₁_1 hσ₂_1, fun t ht => ⟨hσ₁_mem t ht, hσ₂_mem t ht⟩⟩⟩
  rw [Prod.dist_eq]
  exact max_le
    ((hlip₁.dist_le_mul s t).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left K₁ K₂)) dist_nonneg))
    ((hlip₂.dist_le_mul s t).trans
      (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right K₁ K₂)) dist_nonneg))

open scoped ENNReal in
private lemma thm_3_2_reach_X_fin {n : ℕ} {M : Set (Cn n)} (hM : IsCompact M)
    (hMc : IsConnected M)
    (hM_lip : ∃ δ > 0, ∃ K ≥ 0, ∀ p ∈ M, ∀ q ∈ M, ‖p - q‖ < δ →
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖σ s - σ t‖ ≤ K * ‖p - q‖ * |s - t|)
    {H : ℝ → Cn n → Cn n → ℝ}
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v) :
    ∀ x ∈ M ×ˢ Set.Ici (0 : ℝ), ∀ y ∈ M ×ˢ Set.Ici (0 : ℝ),
      ∃ σ : ℝ → Cn n × ℝ,
        IsAdmissibleCurve (M ×ˢ Set.Ici (0 : ℝ)) x y σ ∧ gaugeLength (collarGauge H) σ ≠ ⊤ := by
  intro x hx y hy
  obtain ⟨σ, hσ⟩ := thm_3_2_reach_X hMc hM_lip x hx y hy
  exact ⟨σ, hσ, (thm_3_2_collarGauge_curve_props hM hcont hhom hpos hσ).2.2.2.2⟩

/-! ### Private integral and vertical-segment helpers for distance comparison -/

private lemma thm_3_2_integral_max_sub_le {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    {t : ℝ} (ht : 0 ≤ t) {p : Cn n} (hp : p ∈ M) (v : Cn n) :
    (∫ u in (0 : ℝ)..1, H (max (t - u) 0) p v) ≤
      H 0 p v + ∫ w in (0 : ℝ)..t, H w p v := by
  let k : ℝ → ℝ := fun w => H (max w 0) p v
  have hk_cont : Continuous k :=
    (thm_3_2_H_cont_u hcont hp v).comp_continuous (continuous_id.max continuous_const)
      (fun w => le_max_right w 0)
  have hk_nn : ∀ w : ℝ, 0 ≤ k w := fun w =>
    thm_3_2_H_nonneg hhom hpos (le_max_right w 0) hp v
  have hsub : (∫ u in (0 : ℝ)..1, H (max (t - u) 0) p v) = ∫ w in (t - 1)..t, k w := by
    simpa only [k, sub_zero] using
      intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := 1) k t
  have hmono : (∫ w in (t - 1)..t, k w) ≤ ∫ w in (-1 : ℝ)..t, k w :=
    intervalIntegral.integral_mono_interval (by linarith) (by linarith) le_rfl
      (Filter.Eventually.of_forall hk_nn) (hk_cont.intervalIntegrable _ _)
  have hsplit : (∫ w in (-1 : ℝ)..t, k w) =
      (∫ w in (-1 : ℝ)..0, k w) + ∫ w in (0 : ℝ)..t, k w :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hk_cont.intervalIntegrable _ _) (hk_cont.intervalIntegrable _ _)).symm
  have hneg : (∫ w in (-1 : ℝ)..0, k w) = H 0 p v := by
    have hcongr : (∫ w in (-1 : ℝ)..0, k w) = ∫ _ in (-1 : ℝ)..0, H 0 p v := by
      apply intervalIntegral.integral_congr
      intro w hw
      rw [Set.uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 0)] at hw
      dsimp only [k]
      rw [max_eq_right hw.2]
    rw [hcongr, intervalIntegral.integral_const]
    simp
  have hpos_int : (∫ w in (0 : ℝ)..t, k w) = ∫ w in (0 : ℝ)..t, H w p v := by
    apply intervalIntegral.integral_congr
    intro w hw
    rw [Set.uIcc_of_le ht] at hw
    dsimp only [k]
    rw [max_eq_left hw.1]
  linarith

open scoped ENNReal in
private lemma thm_3_2_vertical_edist_le {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    {p : Cn n} (hp : p ∈ M) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    integratedEdist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) (p, t₁) (p, t₂) ≤
      ENNReal.ofReal |t₂ - t₁| := by
  have hseg : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      (p, t₁) + s • ((p, t₂) - (p, t₁)) ∈ M ×ˢ Set.Ici (0 : ℝ) := by
    intro s hs
    refine ⟨?_, ?_⟩
    · simp [sub_self, smul_zero, hp]
    · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul,
        Set.mem_Ici]
      nlinarith [hs.1, hs.2]
  refine (integratedEdist_le_gaugeLength (isAdmissibleCurve_segmentCurve hseg)).trans ?_
  refine gaugeLength_segmentCurve_le fun s hs => ?_
  have hpt2 : 0 ≤ ((p, t₁) + s • ((p, t₂) - (p, t₁))).2 :=
    (hseg s ⟨hs.1.le, hs.2.le⟩).2
  have hpt1 : ((p, t₁) + s • ((p, t₂) - (p, t₁))).1 = p := by
    simp [sub_self, smul_zero]
  dsimp only [collarGauge]
  rw [hpt1, show ((p, t₂) - (p, t₁)).1 = 0 by simp,
    show ((p, t₂) - (p, t₁)).2 = t₂ - t₁ by simp,
    thm_3_2_H_zero hhom hpt2 hp, add_zero]

/-! ### Private 1D Stieltjes FTC, a.e.-differentiability, and lower-bound helpers -/

section StieltjesAndLipschitzHelpers

open Filter Metric MeasureTheory.Measure
open scoped ENNReal NNReal Topology

private lemma thm_3_2_stieltjesId_measure_eq_volume :
    StieltjesFunction.id.measure = (volume : Measure ℝ) := by
  refine Measure.ext_of_Icc _ _ fun a b _ => ?_
  simp [StieltjesFunction.measure_Icc, StieltjesFunction.id_leftLim, Real.volume_Icc]

private lemma thm_3_2_monotone_lipschitz_ftc {f : ℝ → ℝ} {C : ℝ≥0}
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
      thm_3_2_stieltjesId_measure_eq_volume]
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
        have h2 : x - r ≤ y := by linarith
        have h3 : x - r ≤ x := by linarith
        exact le_min h3 h2
      · have h1 : y - x ≤ r := le_abs_self (y - x)
        have h2 : y ≤ x + r := by linarith
        have h3 : x ≤ x + r := by linarith
        exact max_le h3 h2
    have hK_ball : IsCompact (closedBall x r) := isCompact_closedBall x r
    have hK_Icc : IsCompact (Icc a b) := isCompact_Icc
    have hint_ball : IntegrableOn (fun t => ‖φ t - φ x‖) (closedBall x r) volume := by
      have h1 : IntegrableOn φ (closedBall x r) volume := hφ_loc.integrableOn_isCompact hK_ball
      have h2 : IntegrableOn (fun _ => φ x) (closedBall x r) volume :=
        integrableOn_const hK_ball.measure_lt_top.ne
      exact (h1.sub h2).norm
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

private lemma thm_3_2_lipschitz_real_ae_diff {u : ℝ → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) :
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
  filter_upwards [(thm_3_2_monotone_lipschitz_ftc hf_mono hf_lip).1] with x hx
  have heq : u = fun y => f y - (C : ℝ) * y := by ext y; simp [f]
  rw [heq]
  exact hx.differentiableAt.sub (differentiableAt_id.const_mul (C : ℝ))

private lemma thm_3_2_ofLp_norm_le {n : ℕ} (w : Cn n) (j : Fin n) :
    ‖w.ofLp j‖ ≤ ‖w‖ := by
  have hsq : ‖w.ofLp j‖ ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    exact Finset.single_le_sum (fun k _ => sq_nonneg ‖w.ofLp k‖) (Finset.mem_univ j)
  exact (abs_le_of_sq_le_sq' hsq (norm_nonneg w)).2

private lemma thm_3_2_lipschitz_cnn_ae_diff {n : ℕ} {σ₁ : ℝ → Cn n} {C : ℝ≥0}
    (hσ₁ : LipschitzWith C σ₁) :
    ∀ᵐ x : ℝ, DifferentiableAt ℝ σ₁ x := by
  have hcoord : ∀ j : Fin n, ∀ᵐ x : ℝ,
      DifferentiableAt ℝ (fun y => ((σ₁ y).ofLp j) • EuclideanSpace.single j (1 : ℂ)) x := by
    intro j
    let u : ℝ → ℝ := fun x => ((σ₁ x).ofLp j).re
    let w : ℝ → ℝ := fun x => ((σ₁ x).ofLp j).im
    have hu_lip : LipschitzWith C u := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      calc dist (u x) (u y)
          = |((σ₁ x - σ₁ y).ofLp j).re| := by simp [u, Real.dist_eq]
        _ ≤ ‖(σ₁ x - σ₁ y).ofLp j‖ := Complex.abs_re_le_norm _
        _ ≤ ‖σ₁ x - σ₁ y‖ := thm_3_2_ofLp_norm_le (σ₁ x - σ₁ y) j
        _ = dist (σ₁ x) (σ₁ y) := (dist_eq_norm _ _).symm
        _ ≤ (C : ℝ) * dist x y := hσ₁.dist_le_mul x y
    have hw_lip : LipschitzWith C w := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      calc dist (w x) (w y)
          = |((σ₁ x - σ₁ y).ofLp j).im| := by simp [w, Real.dist_eq]
        _ ≤ ‖(σ₁ x - σ₁ y).ofLp j‖ := Complex.abs_im_le_norm _
        _ ≤ ‖σ₁ x - σ₁ y‖ := thm_3_2_ofLp_norm_le (σ₁ x - σ₁ y) j
        _ = dist (σ₁ x) (σ₁ y) := (dist_eq_norm _ _).symm
        _ ≤ (C : ℝ) * dist x y := hσ₁.dist_le_mul x y
    filter_upwards [thm_3_2_lipschitz_real_ae_diff hu_lip,
      thm_3_2_lipschitz_real_ae_diff hw_lip] with x hux hwx
    have hc : DifferentiableAt ℝ (fun y => (σ₁ y).ofLp j) x := by
      have heq : (fun y => (σ₁ y).ofLp j) =
          fun y => ((u y : ℂ) + (w y : ℂ) * Complex.I) := by
        ext y; exact (Complex.re_add_im ((σ₁ y).ofLp j)).symm
      rw [heq]
      exact (Complex.ofRealCLM.differentiableAt.comp x hux).add
        ((Complex.ofRealCLM.differentiableAt.comp x hwx).mul_const Complex.I)
    exact hc.smul_const (EuclideanSpace.single j (1 : ℂ))
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  have hσ₁_eq : σ₁ = fun y => ∑ j : Fin n, ((σ₁ y).ofLp j) • EuclideanSpace.single j (1 : ℂ) := by
    ext y k
    simp [Pi.single_apply]
  rw [hσ₁_eq]
  classical
  refine Finset.induction_on (Finset.univ : Finset (Fin n)) (by simp) fun j s hjs ih => ?_
  have hsum : (fun y : ℝ => ∑ i ∈ insert j s,
      ((σ₁ y).ofLp i) • EuclideanSpace.single i (1 : ℂ)) =
      fun y : ℝ => ((σ₁ y).ofLp j) • EuclideanSpace.single j (1 : ℂ) +
        ∑ i ∈ s, ((σ₁ y).ofLp i) • EuclideanSpace.single i (1 : ℂ) := by
    funext y
    exact Finset.sum_insert hjs
  rw [hsum]
  exact (hx j).add ih

private lemma thm_3_2_lipschitz_prod_ae_diff {n : ℕ} {σ : ℝ → Cn n × ℝ} {C : ℝ≥0}
    (hσ : LipschitzWith C σ) :
    ∀ᵐ x : ℝ, DifferentiableAt ℝ σ x := by
  have h1 : LipschitzWith C (fun x => (σ x).1) :=
    lipschitzWith_iff_dist_le_mul.mpr fun r s =>
      (thm_3_2_dist_fst_le _ _).trans (hσ.dist_le_mul r s)
  have h2 : LipschitzWith C (fun x => (σ x).2) :=
    lipschitzWith_iff_dist_le_mul.mpr fun r s =>
      (thm_3_2_dist_snd_le _ _).trans (hσ.dist_le_mul r s)
  filter_upwards [thm_3_2_lipschitz_cnn_ae_diff h1,
    thm_3_2_lipschitz_real_ae_diff h2] with x hx1 hx2
  have heq : σ = fun y => ContinuousLinearMap.inl ℝ (Cn n) ℝ (σ y).1 +
      ContinuousLinearMap.inr ℝ (Cn n) ℝ (σ y).2 := by
    ext y <;> simp
  rw [heq]
  exact ((ContinuousLinearMap.inl ℝ (Cn n) ℝ).differentiableAt.comp x hx1).add
    ((ContinuousLinearMap.inr ℝ (Cn n) ℝ).differentiableAt.comp x hx2)

private lemma thm_3_2_lipschitz_sub_le_lintegral {u : ℝ → ℝ} {L : ℝ≥0}
    (hu : LipschitzWith L u) {g : ℝ → ℝ}
    (hg : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ g t ∧ deriv u t ≤ g t) :
    ENNReal.ofReal (u 1 - u 0) ≤ ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (g t) := by
  let F : ℝ → ℝ := fun t => u t + (L : ℝ) * t
  have hF_mono : Monotone F := by
    intro x y hxy
    have hdist := hu.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hdist
    have hle : u x - u y ≤ (L : ℝ) * (y - x) := (le_abs_self _).trans hdist
    dsimp [F]; linarith
  have hF_lip : LipschitzWith (L + L) F := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    push_cast
    calc dist (F x) (F y)
        = |(u x - u y) + (L : ℝ) * (x - y)| := by rw [Real.dist_eq]; dsimp [F]; ring_nf
      _ ≤ |u x - u y| + |(L : ℝ) * (x - y)| := abs_add_le _ _
      _ = dist (u x) (u y) + (L : ℝ) * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, abs_mul, abs_of_nonneg (NNReal.coe_nonneg L)]
      _ ≤ (L : ℝ) * dist x y + (L : ℝ) * dist x y := add_le_add (hu.dist_le_mul x y) le_rfl
      _ = ((L : ℝ) + (L : ℝ)) * dist x y := by ring
  have hF_ftc := (thm_3_2_monotone_lipschitz_ftc hF_mono hF_lip).2
  have h_ae_le : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
      ENNReal.ofReal (deriv F t) ≤ ENNReal.ofReal (g t) + ENNReal.ofReal (L : ℝ) := by
    filter_upwards [hg, ae_restrict_of_ae (thm_3_2_lipschitz_real_ae_diff hu)]
      with t ⟨hgt_nn, hdu_le⟩ hu_diff
    have hF_deriv : deriv F t = deriv u t + (L : ℝ) :=
      (hu_diff.hasDerivAt.add
        ((hasDerivAt_id t).const_mul (L : ℝ) |>.congr_deriv (mul_one _))).deriv
    calc ENNReal.ofReal (deriv F t)
        ≤ ENNReal.ofReal (g t + (L : ℝ)) :=
          ENNReal.ofReal_le_ofReal (by rw [hF_deriv]; linarith)
      _ = ENNReal.ofReal (g t) + ENNReal.ofReal (L : ℝ) :=
          ENNReal.ofReal_add hgt_nn (NNReal.coe_nonneg L)
  have h_int_le := lintegral_mono_ae h_ae_le
  rw [hF_ftc, lintegral_add_right _ measurable_const, lintegral_const,
    Measure.restrict_apply_univ, Real.volume_Icc] at h_int_le
  have hF_diff : F 1 - F 0 = (u 1 - u 0) + (L : ℝ) := by dsimp [F]; ring
  have h_const_one : ENNReal.ofReal (L : ℝ) * ENNReal.ofReal (1 - 0) = ENNReal.ofReal (L : ℝ) := by
    simp
  rw [hF_diff, h_const_one] at h_int_le
  rcases le_or_gt (u 1 - u 0) 0 with hle0 | hgt0
  · rw [ENNReal.ofReal_eq_zero.mpr hle0]
    exact zero_le
  · rw [ENNReal.ofReal_add hgt0.le (NNReal.coe_nonneg L)] at h_int_le
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_int_le

private lemma thm_3_2_collar_lower_bounds {n : ℕ} {M : Set (Cn n)} (hM : IsCompact M)
    (hMc : IsConnected M)
    (hM_lip : ∃ δ > 0, ∃ K ≥ 0, ∀ p ∈ M, ∀ q ∈ M, ‖p - q‖ < δ →
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖σ s - σ t‖ ≤ K * ‖p - q‖ * |s - t|)
    {H : ℝ → Cn n → Cn n → ℝ}
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    {b : ℝ} (hb_pos : 0 < b)
    (hb_norm : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ M, ∀ v : Cn n, b * ‖v‖ ≤ H t p v)
    {x y : Cn n × ℝ} (hx : x ∈ M ×ˢ Set.Ici (0 : ℝ)) (hy : y ∈ M ×ˢ Set.Ici (0 : ℝ)) :
    |y.2 - x.2| ≤ integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y ∧
    b * ‖y.1 - x.1‖ ≤ integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y ∧
    min 1 b * dist x y ≤ integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y := by
  let X : Set (Cn n × ℝ) := M ×ˢ Set.Ici (0 : ℝ)
  have hex : ∃ σ, IsAdmissibleCurve X x y σ ∧ gaugeLength (collarGauge H) σ ≠ ⊤ :=
    thm_3_2_reach_X_fin hM hMc hM_lip hcont hhom hpos x hx y hy
  have h_vert : |y.2 - x.2| ≤ integratedDist X (collarGauge H) x y := by
    refine le_integratedDist_of_forall hex fun σ hσ => ?_
    obtain ⟨⟨K, hK_lip⟩, hσ0, hσ1, hσ_mem⟩ := hσ
    let f₂ : ℝ → ℝ := fun s => (σ s).2
    have hf₂_lip : LipschitzWith K f₂ :=
      lipschitzWith_iff_dist_le_mul.mpr fun r s =>
        (thm_3_2_dist_snd_le _ _).trans (hK_lip.dist_le_mul r s)
    have hnf₂_lip : LipschitzWith K (fun s => -f₂ s) :=
      lipschitzWith_iff_dist_le_mul.mpr fun r s => by
        simpa [Real.dist_eq, neg_sub_neg, abs_sub_comm] using hf₂_lip.dist_le_mul r s
    have hpos_dir : ENNReal.ofReal (y.2 - x.2) ≤ gaugeLength (collarGauge H) σ := by
      have h := thm_3_2_lipschitz_sub_le_lintegral hf₂_lip
        (g := fun s => collarGauge H (σ s) (deriv σ s)) ?_
      · dsimp only [f₂] at h
        rwa [hσ0, hσ1] at h
      · rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [thm_3_2_lipschitz_prod_ae_diff hK_lip] with s hs_diff hs_mem
        have hd := thm_3_2_deriv_prod hs_diff
        have hH_nn := thm_3_2_H_nonneg hhom hpos (hσ_mem s hs_mem).2 (hσ_mem s hs_mem).1
          (deriv σ s).1
        dsimp only [f₂, collarGauge]
        rw [hd.2.2.2]
        exact ⟨add_nonneg (abs_nonneg _) hH_nn, by linarith [le_abs_self (deriv σ s).2]⟩
    have hneg_dir : ENNReal.ofReal (x.2 - y.2) ≤ gaugeLength (collarGauge H) σ := by
      have h := thm_3_2_lipschitz_sub_le_lintegral hnf₂_lip
        (g := fun s => collarGauge H (σ s) (deriv σ s)) ?_
      · have h10 : (-f₂ 1) - (-f₂ 0) = x.2 - y.2 := by
          dsimp only [f₂]
          rw [hσ0, hσ1]
          ring
        rwa [h10] at h
      · rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [thm_3_2_lipschitz_prod_ae_diff hK_lip] with s hs_diff hs_mem
        have hd := thm_3_2_deriv_prod hs_diff
        have hH_nn := thm_3_2_H_nonneg hhom hpos (hσ_mem s hs_mem).2 (hσ_mem s hs_mem).1
          (deriv σ s).1
        have hnd : deriv (fun r => -f₂ r) s = -(deriv σ s).2 := by
          have h_neg : HasDerivAt (fun r => -f₂ r) (-(deriv (fun r => (σ r).2) s)) s :=
            hd.2.1.hasDerivAt.neg
          rw [h_neg.deriv, hd.2.2.2]
        dsimp only [collarGauge]
        rw [hnd]
        exact ⟨add_nonneg (abs_nonneg _) hH_nn, by linarith [neg_le_abs (deriv σ s).2]⟩
    rcases le_total 0 (y.2 - x.2) with hnn | hnp
    · rwa [abs_of_nonneg hnn]
    · rw [abs_of_nonpos hnp, neg_sub]
      exact hneg_dir
  have h_horiz : b * ‖y.1 - x.1‖ ≤ integratedDist X (collarGauge H) x y := by
    refine le_integratedDist_of_forall hex fun σ hσ => ?_
    obtain ⟨⟨K, hK_lip⟩, hσ0, hσ1, hσ_mem⟩ := hσ
    let ψ : ℝ → ℝ := fun s => ‖(σ s).1 - x.1‖
    have hψ_lip : LipschitzWith K ψ := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro r s
      rw [Real.dist_eq]
      calc |‖(σ r).1 - x.1‖ - ‖(σ s).1 - x.1‖|
          ≤ ‖((σ r).1 - x.1) - ((σ s).1 - x.1)‖ := abs_norm_sub_norm_le _ _
        _ = dist (σ r).1 (σ s).1 := by rw [sub_sub_sub_cancel_right, dist_eq_norm]
        _ ≤ dist (σ r) (σ s) := thm_3_2_dist_fst_le _ _
        _ ≤ (K : ℝ) * dist r s := hK_lip.dist_le_mul r s
    let b_nn : ℝ≥0 := Real.toNNReal b
    let u : ℝ → ℝ := fun s => b * ψ s
    have hu_lip : LipschitzWith (b_nn * K) u := by
      rw [lipschitzWith_iff_dist_le_mul]
      intro r s
      calc dist (u r) (u s)
          = b * dist (ψ r) (ψ s) := by
            simp only [u, Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hb_pos]
        _ ≤ b * ((K : ℝ) * dist r s) := mul_le_mul_of_nonneg_left (hψ_lip.dist_le_mul r s) hb_pos.le
        _ = ((b_nn * K : ℝ≥0) : ℝ) * dist r s := by
            rw [NNReal.coe_mul, Real.coe_toNNReal b hb_pos.le, mul_assoc]
    have h := thm_3_2_lipschitz_sub_le_lintegral hu_lip
      (g := fun s => collarGauge H (σ s) (deriv σ s)) ?_
    · have hu10 : u 1 - u 0 = b * ‖y.1 - x.1‖ := by
        dsimp only [u, ψ]
        rw [hσ0, hσ1, sub_self, norm_zero, mul_zero, sub_zero]
      rwa [hu10] at h
    · rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [thm_3_2_lipschitz_prod_ae_diff hK_lip,
        thm_3_2_lipschitz_real_ae_diff hψ_lip] with s hs_diff hψ_diff hs_mem
      have hd := thm_3_2_deriv_prod hs_diff
      have hderiv_ψ : |deriv ψ s| ≤ ‖(deriv σ s).1‖ := by
        have h_sl := thm_3_2_abs_deriv_le_of_dist_le hd.1 (g := ψ) fun r => by
          dsimp only [ψ]
          calc |‖(σ r).1 - x.1‖ - ‖(σ s).1 - x.1‖|
              ≤ ‖((σ r).1 - x.1) - ((σ s).1 - x.1)‖ := abs_norm_sub_norm_le _ _
            _ = ‖(σ r).1 - (σ s).1‖ := by rw [sub_sub_sub_cancel_right]
        rwa [hd.2.2.1] at h_sl
      have hu_deriv : deriv u s = b * deriv ψ s :=
        (hψ_diff.hasDerivAt.const_mul b).deriv
      have h1 : deriv u s ≤ b * ‖(deriv σ s).1‖ := by
        rw [hu_deriv]
        exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans hderiv_ψ) hb_pos.le
      have h2 : b * ‖(deriv σ s).1‖ ≤ H (σ s).2 (σ s).1 (deriv σ s).1 :=
        hb_norm (σ s).2 (hσ_mem s hs_mem).2 (σ s).1 (hσ_mem s hs_mem).1 (deriv σ s).1
      have hH_nn := thm_3_2_H_nonneg hhom hpos (hσ_mem s hs_mem).2 (hσ_mem s hs_mem).1
        (deriv σ s).1
      dsimp only [collarGauge]
      exact ⟨add_nonneg (abs_nonneg _) hH_nn, by linarith [abs_nonneg (deriv σ s).2]⟩
  refine ⟨h_vert, h_horiz, ?_⟩
  rw [Prod.dist_eq]
  rcases le_total (dist x.1 y.1) (dist x.2 y.2) with hmax | hmax
  · rw [max_eq_right hmax, Real.dist_eq, abs_sub_comm]
    calc min 1 b * |y.2 - x.2|
        ≤ 1 * |y.2 - x.2| := mul_le_mul_of_nonneg_right (min_le_left 1 b) (abs_nonneg _)
      _ = |y.2 - x.2| := one_mul _
      _ ≤ integratedDist X (collarGauge H) x y := h_vert
  · rw [max_eq_left hmax, dist_eq_norm, norm_sub_rev]
    calc min 1 b * ‖y.1 - x.1‖
        ≤ b * ‖y.1 - x.1‖ := mul_le_mul_of_nonneg_right (min_le_right 1 b) (norm_nonneg _)
      _ ≤ integratedDist X (collarGauge H) x y := h_horiz

end StieltjesAndLipschitzHelpers

open scoped ENNReal NNReal in
private lemma thm_3_2_subcurve_dist_le {n : ℕ} {M : Set (Cn n)} (hM : IsCompact M)
    {H : ℝ → Cn n → Cn n → ℝ}
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    {x y : Cn n × ℝ} {σ : ℝ → Cn n × ℝ}
    (hσ : IsAdmissibleCurve (M ×ˢ Set.Ici (0 : ℝ)) x y σ)
    {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (hb : b ∈ Set.Icc (0 : ℝ) 1) (hab : a ≤ b) :
    integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) (σ a) (σ b) ≤
      ∫ s in a..b, collarGauge H (σ (clampUnit s)) (deriv σ s) := by
  let X : Set (Cn n × ℝ) := M ×ˢ Set.Ici (0 : ℝ)
  let g : ℝ → ℝ := fun s => collarGauge H (σ (clampUnit s)) (deriv σ s)
  obtain ⟨hg_meas, hg_nn, ⟨M_bd, hM_bd_nn, hg_le⟩, _, _⟩ :=
    thm_3_2_collarGauge_curve_props hM hcont hhom hpos hσ
  obtain ⟨⟨K, hK_lip⟩, _, _, hσ_mem⟩ := hσ
  let c : ℝ := b - a
  have hc_nn : 0 ≤ c := sub_nonneg.mpr hab
  let τ : ℝ → Cn n × ℝ := fun t => σ (a + c * t)
  have hτ_mem_Icc : ∀ t ∈ Set.Icc (0 : ℝ) 1, a + c * t ∈ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    refine ⟨add_nonneg ha.1 (mul_nonneg hc_nn ht.1), ?_⟩
    have hct : c * t ≤ c * 1 := mul_le_mul_of_nonneg_left ht.2 hc_nn
    dsimp only [c] at hct ⊢
    linarith [hb.2]
  have hτ_adm : IsAdmissibleCurve X (σ a) (σ b) τ := by
    let K_τ : ℝ≥0 := K * Real.toNNReal c
    refine ⟨⟨K_τ, lipschitzWith_iff_dist_le_mul.mpr fun s t => ?_⟩, ?_, ?_, ?_⟩
    · calc dist (σ (a + c * s)) (σ (a + c * t))
          ≤ (K : ℝ) * dist (a + c * s) (a + c * t) := hK_lip.dist_le_mul _ _
        _ = (K_τ : ℝ) * dist s t := by
            rw [NNReal.coe_mul, Real.coe_toNNReal c hc_nn, Real.dist_eq, Real.dist_eq,
              show (a + c * s) - (a + c * t) = c * (s - t) by ring,
              abs_mul, abs_of_nonneg hc_nn]
            ring
    · simp [τ]
    · dsimp only [τ, c]
      congr 1
      ring
    · intro t ht
      exact hσ_mem _ (hτ_mem_Icc t ht)
  let h : ℝ → ℝ := fun t => c * g (a + c * t)
  have hh_meas : Measurable h :=
    measurable_const.mul (hg_meas.comp (measurable_const.add (measurable_const.mul measurable_id)))
  have hh_nn : ∀ t : ℝ, 0 ≤ h t := fun t => mul_nonneg hc_nn (hg_nn _)
  have hh_int_Icc : IntegrableOn h (Icc (0 : ℝ) 1) volume :=
    (continuousOn_const (c := c * M_bd)).integrableOn_Icc.mono' hh_meas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => by
        rw [Real.norm_of_nonneg (hh_nn t)]
        exact mul_le_mul_of_nonneg_left (hg_le _) hc_nn)
  have hlen_τ : gaugeLength (collarGauge H) τ =
      ENNReal.ofReal (∫ s in a..b, g s) := by
    unfold gaugeLength
    have hcongr : ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (collarGauge H (τ t) (deriv τ t)) =
        ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (h t) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
      have hmem_t := hτ_mem_Icc t ht
      have hmem_X := hσ_mem _ hmem_t
      dsimp only [τ, h, g]
      rw [thm_3_2_deriv_comp_linear σ a c t,
        collarGauge_real_smul c (thm_3_2_H_real_smul hhom hmem_X.2 hmem_X.1 c _),
        abs_of_nonneg hc_nn, clampUnit_eq_self hmem_t]
    rw [hcongr, ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hh_int_Icc
        (Filter.Eventually.of_forall hh_nn),
      MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    congr 1
    dsimp only [h]
    rw [intervalIntegral.integral_const_mul, ← smul_eq_mul,
      intervalIntegral.smul_integral_comp_add_mul]
    have h0 : a + c * 0 = a := by ring
    have h1 : a + c * 1 = b := by dsimp [c]; ring
    rw [h0, h1]
  have hint_nn : 0 ≤ ∫ s in a..b, g s :=
    intervalIntegral.integral_nonneg hab fun s _ => hg_nn s
  exact integratedDist_le_of_isAdmissibleCurve hτ_adm hint_nn hlen_τ.le

/-! ### Public statements and proofs -/

/-- Exponential expansion `(3.2)` of the primitive transverse gauge
`Ĥ_t(p; v) = H_0(p; v) + ∫₀ᵗ H_u(p; v) du` in `[thm:hardy]` (**Theorem 3.2**), with rate
`1 / (A + B)`. -/
lemma thm_3_2_expansion {n : ℕ} (M : Set (Cn n))
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    (A B : ℝ) (hA : 0 < A) (hB : 1 ≤ B)
    (hhardy : ∀ p ∈ M, ∀ v : Cn n, ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v)
    (hinit : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ M, ∀ v : Cn n, H 0 p v ≤ B * H t p v) :
    ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ p ∈ M, ∀ v : Cn n,
      (H 0 p v + ∫ u in (0 : ℝ)..s, H u p v) ≤
        Real.exp (-(t - s) / (A + B)) * (H 0 p v + ∫ u in (0 : ℝ)..t, H u p v) := by
  have _ := hhom
  have _ := hpos
  intro s t hs hst p hp v
  let C : ℝ := A + B
  have hC_pos : 0 < C := by dsimp [C]; linarith
  have hf_cont : ContinuousOn (fun u : ℝ => H u p v) (Set.Ici (0 : ℝ)) :=
    thm_3_2_H_cont_u hcont hp v
  let g : ℝ → ℝ := fun u => H (max u 0) p v
  have hg_cont : Continuous g :=
    hf_cont.comp_continuous (continuous_id.max continuous_const) (fun u => le_max_right u 0)
  have hg_eq : ∀ u : ℝ, 0 ≤ u → g u = H u p v := fun u hu => by
    simp only [g, max_eq_left hu]
  have hG_eq : ∀ x : ℝ, 0 ≤ x →
      (H 0 p v + ∫ u in (0 : ℝ)..x, g u) = H 0 p v + ∫ u in (0 : ℝ)..x, H u p v := by
    intro x hx
    congr 1
    apply intervalIntegral.integral_congr
    intro u hu
    rw [Set.uIcc_of_le hx] at hu
    exact hg_eq u hu.1
  let G : ℝ → ℝ := fun x => H 0 p v + ∫ u in (0 : ℝ)..x, g u
  let φ : ℝ → ℝ := fun x => Real.exp (-x / C) * G x
  let φ' : ℝ → ℝ := fun x => Real.exp (-x / C) * (-1 / C) * G x + Real.exp (-x / C) * g x
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (φ' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -y / C) (-1 / C) x := (hasDerivAt_neg' x).div_const C
    have hG_d : HasDerivAt G (g x) x :=
      ((hg_cont.integral_hasStrictDerivAt 0 x).hasDerivAt).const_add (H 0 p v)
    exact h1.exp.mul hG_d
  have hφ_diff : Differentiable ℝ φ := fun x => (hφ_deriv x).differentiableAt
  have hφ_mono : MonotoneOn φ (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hφ_diff.continuous.continuousOn
      (fun x _ => (hφ_deriv x).hasDerivWithinAt) ?_
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := interior_subset hx
    have hG_le : G x ≤ C * g x := by
      dsimp only [G, C]
      rw [hG_eq x hx0, hg_eq x hx0]
      linarith [hinit x hx0 p hp v, hhardy p hp v x hx0]
    have h_diff_nonneg : 0 ≤ g x - G x / C := by
      rw [sub_nonneg, div_le_iff₀ hC_pos]
      linarith
    have h_eq : φ' x = Real.exp (-x / C) * (g x - G x / C) := by ring
    rw [h_eq]
    exact mul_nonneg (Real.exp_nonneg _) h_diff_nonneg
  have ht0 : (0 : ℝ) ≤ t := hs.trans hst
  have hs_le_t : φ s ≤ φ t := hφ_mono (Set.mem_Ici.mpr hs) (Set.mem_Ici.mpr ht0) hst
  have hmul : Real.exp (s / C) * φ s ≤ Real.exp (s / C) * φ t :=
    mul_le_mul_of_nonneg_left hs_le_t (Real.exp_nonneg _)
  have hlhs : Real.exp (s / C) * φ s = H 0 p v + ∫ u in (0 : ℝ)..s, H u p v := by
    calc Real.exp (s / C) * (Real.exp (-s / C) * G s)
        = (Real.exp (s / C) * Real.exp (-s / C)) * G s := by ring
      _ = Real.exp (s / C + -s / C) * G s := by rw [← Real.exp_add]
      _ = G s := by
          have hzero : s / C + -s / C = 0 := by ring
          rw [hzero, Real.exp_zero, one_mul]
      _ = H 0 p v + ∫ u in (0 : ℝ)..s, H u p v := hG_eq s hs
  have hrhs : Real.exp (s / C) * φ t =
      Real.exp (-(t - s) / (A + B)) * (H 0 p v + ∫ u in (0 : ℝ)..t, H u p v) := by
    calc Real.exp (s / C) * (Real.exp (-t / C) * G t)
        = (Real.exp (s / C) * Real.exp (-t / C)) * G t := by ring
      _ = Real.exp (s / C + -t / C) * G t := by rw [← Real.exp_add]
      _ = Real.exp (-(t - s) / C) * G t := by
          congr 2
          ring
      _ = Real.exp (-(t - s) / (A + B)) * (H 0 p v + ∫ u in (0 : ℝ)..t, H u p v) := by
          dsimp only [G, C]
          rw [hG_eq t ht0]
  rwa [hlhs, hrhs] at hmul

/-- Quasi-isometric distance comparison `(3.3)` between the collar distance `d` of `H` and the
primitive collar distance `d̂` of `Ĥ_t(p; v) = H_0(p; v) + ∫₀ᵗ H_u(p; v) du` on
`X = M × [0, ∞)` in `[thm:hardy]` (**Theorem 3.2**), with `C_* = max 1 (A + B)`. -/
lemma thm_3_2_dist_comparison {n : ℕ} (M : Set (Cn n)) (hM : IsCompact M) (hMc : IsConnected M)
    (hM_lip : ∃ δ > 0, ∃ K ≥ 0, ∀ p ∈ M, ∀ q ∈ M, ‖p - q‖ < δ →
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖σ s - σ t‖ ≤ K * ‖p - q‖ * |s - t|)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    (A B : ℝ) (hA : 0 < A) (hB : 1 ≤ B)
    (hhardy : ∀ p ∈ M, ∀ v : Cn n, ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v)
    (hinit : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ M, ∀ v : Cn n, H 0 p v ≤ B * H t p v) :
    ∀ x ∈ M ×ˢ Set.Ici (0 : ℝ), ∀ y ∈ M ×ˢ Set.Ici (0 : ℝ),
      (max 1 (A + B))⁻¹ *
          integratedDist (M ×ˢ Set.Ici (0 : ℝ))
            (collarGauge (fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v)) x y ≤
        integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y ∧
      integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y ≤
        integratedDist (M ×ˢ Set.Ici (0 : ℝ))
          (collarGauge (fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v)) x y + 1 := by
  have _ := hA
  have _ := hB
  let X : Set (Cn n × ℝ) := M ×ˢ Set.Ici (0 : ℝ)
  let H_hat : ℝ → Cn n → Cn n → ℝ := fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v
  let L : ℝ := max 1 (A + B)
  have hL_ge : 1 ≤ L := le_max_left 1 (A + B)
  have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge
  have hL_nn : 0 ≤ L := hL_pos.le
  intro x hx y hy
  obtain ⟨σ₀, hσ₀, hfin₀⟩ := thm_3_2_reach_X_fin hM hMc hM_lip hcont hhom hpos x hx y hy
  have hlo : L⁻¹ * integratedDist X (collarGauge H_hat) x y ≤
      integratedDist X (collarGauge H) x y := by
    have hgauge_le : ∀ z ∈ X, ∀ w : Cn n × ℝ,
        collarGauge H_hat z w ≤ L * collarGauge H z w := by
      intro z hz w
      have hH_nn : 0 ≤ H z.2 z.1 w.1 := thm_3_2_H_nonneg hhom hpos hz.2 hz.1 w.1
      have hhat_le : H_hat z.2 z.1 w.1 ≤ L * H z.2 z.1 w.1 := by
        calc H_hat z.2 z.1 w.1
            = H 0 z.1 w.1 + ∫ u in (0 : ℝ)..z.2, H u z.1 w.1 := rfl
          _ ≤ B * H z.2 z.1 w.1 + A * H z.2 z.1 w.1 :=
              add_le_add (hinit z.2 hz.2 z.1 hz.1 w.1) (hhardy z.1 hz.1 w.1 z.2 hz.2)
          _ = (A + B) * H z.2 z.1 w.1 := by ring
          _ ≤ L * H z.2 z.1 w.1 := mul_le_mul_of_nonneg_right (le_max_right 1 (A + B)) hH_nn
      have habs_le : |w.2| ≤ L * |w.2| := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hL_ge (abs_nonneg w.2)
      dsimp only [collarGauge]
      linarith
    have hfin_L : gaugeLength (fun z w => L * collarGauge H z w) σ₀ ≠ ⊤ := by
      rw [gaugeLength_const_mul hL_nn]
      exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin₀
    have hd_le : integratedDist X (collarGauge H_hat) x y ≤
        L * integratedDist X (collarGauge H) x y := by
      calc integratedDist X (collarGauge H_hat) x y
          ≤ integratedDist X (fun z w => L * collarGauge H z w) x y :=
            integratedDist_mono hgauge_le ⟨σ₀, hσ₀, hfin_L⟩
        _ = L * integratedDist X (collarGauge H) x y :=
            integratedDist_const_mul hL_nn X (collarGauge H) x y
    calc L⁻¹ * integratedDist X (collarGauge H_hat) x y
        ≤ L⁻¹ * (L * integratedDist X (collarGauge H) x y) :=
          mul_le_mul_of_nonneg_left hd_le (inv_nonneg.mpr hL_nn)
      _ = integratedDist X (collarGauge H) x y := inv_mul_cancel_left₀ hL_pos.ne' _
  have hhi : integratedDist X (collarGauge H) x y ≤
      integratedDist X (collarGauge H_hat) x y + 1 := by
    have hex_hat : ∃ σ, IsAdmissibleCurve X x y σ ∧ gaugeLength (collarGauge H_hat) σ ≠ ⊤ :=
      thm_3_2_reach_X_fin hM hMc hM_lip (thm_3_2_primitive_cont hcont)
        (thm_3_2_primitive_hom hhom) (thm_3_2_primitive_pos hhom hpos) x hx y hy
    have hed_ne_top : integratedEdist X (collarGauge H) x y ≠ ⊤ :=
      ne_top_of_le_ne_top hfin₀ (integratedEdist_le_gaugeLength hσ₀)
    have hofReal_ed : ENNReal.ofReal (integratedDist X (collarGauge H) x y) =
        integratedEdist X (collarGauge H) x y :=
      ENNReal.ofReal_toReal hed_ne_top
    have hsub_le : integratedDist X (collarGauge H) x y - 1 ≤
        integratedDist X (collarGauge H_hat) x y := by
      refine le_integratedDist_of_forall hex_hat fun σ hσ => ?_
      obtain ⟨⟨K, hK_lip⟩, hσ0, hσ1, hσ_mem⟩ := hσ
      let R : ℝ → Cn n × ℝ → Cn n × ℝ := fun u z => (z.1, max (z.2 - u) 0)
      have hR_lip : ∀ u : ℝ, LipschitzWith 1 (R u) := by
        intro u
        rw [lipschitzWith_iff_dist_le_mul]
        intro z₁ z₂
        rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]
        refine max_le (le_max_left _ _) ?_
        rw [Real.dist_eq]
        exact (thm_3_2_abs_max_sub_le z₁.2 z₂.2 u).trans
          ((Real.dist_eq z₁.2 z₂.2).symm ▸ le_max_right _ _)
      let Ψ : ℝ → ℝ → ENNReal := fun u s =>
        ENNReal.ofReal (|(deriv σ s).2| +
          H (max ((σ (clampUnit s)).2 - u) 0) (σ (clampUnit s)).1 (deriv σ s).1)
      have hΨ_meas : Measurable (Function.uncurry Ψ) := by
        have hσ_clamp_cont : Continuous (fun s : ℝ => σ (clampUnit s)) :=
          hK_lip.continuous.comp lipschitzWith_clampUnit.continuous
        have hderiv_meas : Measurable (deriv σ) := measurable_deriv σ
        let D : Set (ℝ × Cn n × Cn n) := Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ
        have hH_sub_cont : Continuous (D.domRestrict (fun z : ℝ × Cn n × Cn n => H z.1 z.2.1 z.2.2)) :=
          continuousOn_iff_continuous_domRestrict.mp hcont
        let P_map : ℝ × ℝ → D := fun p =>
          ⟨(max ((σ (clampUnit p.2)).2 - p.1) 0, (σ (clampUnit p.2)).1, (deriv σ p.2).1),
            ⟨Set.mem_Ici.mpr (le_max_right _ 0), (hσ_mem _ (clampUnit_mem_Icc p.2)).1, trivial⟩⟩
        have h1_meas : Measurable (fun p : ℝ × ℝ => max ((σ (clampUnit p.2)).2 - p.1) 0) :=
          (((hσ_clamp_cont.snd.comp continuous_snd).sub continuous_fst).max
            continuous_const).measurable
        have h2_meas : Measurable (fun p : ℝ × ℝ => (σ (clampUnit p.2)).1) :=
          (hσ_clamp_cont.fst.comp continuous_snd).measurable
        have h3_meas : Measurable (fun p : ℝ × ℝ => (deriv σ p.2).1) :=
          hderiv_meas.fst.comp measurable_snd
        have hP_meas : Measurable P_map :=
          Measurable.subtype_mk (h1_meas.prodMk (h2_meas.prodMk h3_meas))
        have habs_meas : Measurable (fun p : ℝ × ℝ => |(deriv σ p.2).2|) :=
          continuous_abs.measurable.comp (hderiv_meas.snd.comp measurable_snd)
        exact ENNReal.measurable_ofReal.comp (habs_meas.add (hH_sub_cont.measurable.comp hP_meas))
      have h_for_u : ∀ u ∈ Icc (0 : ℝ) 1,
          integratedEdist X (collarGauge H) x y ≤
            ENNReal.ofReal (2 * u) + ∫⁻ s in Icc (0 : ℝ) 1, Ψ u s := by
        intro u hu
        have hRσ_adm : IsAdmissibleCurve X (R u x) (R u y) (R u ∘ σ) :=
          ⟨⟨1 * K, (hR_lip u).comp hK_lip⟩,
           by simp [Function.comp, hσ0],
           by simp [Function.comp, hσ1],
           fun s hs => ⟨(hσ_mem s hs).1, Set.mem_Ici.mpr (le_max_right _ 0)⟩⟩
        have htri₁ := integratedEdist_triangle (thm_3_2_collarGauge_two_smul hhom) x (R u x) y
        have htri₂ := integratedEdist_triangle (thm_3_2_collarGauge_two_smul hhom) (R u x) (R u y) y
        have hx2 : 0 ≤ x.2 := hx.2
        have hy2 : 0 ≤ y.2 := hy.2
        have hvx : integratedEdist X (collarGauge H) x (R u x) ≤ ENNReal.ofReal u := by
          have habs : |max (x.2 - u) 0 - x.2| ≤ u := by
            rw [max_def]
            split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hx2, hu.1]
          exact (thm_3_2_vertical_edist_le hhom hx.1 hx.2 (le_max_right _ 0)).trans
            (ENNReal.ofReal_le_ofReal habs)
        have hvy : integratedEdist X (collarGauge H) (R u y) y ≤ ENNReal.ofReal u := by
          have habs : |y.2 - max (y.2 - u) 0| ≤ u := by
            rw [max_def]
            split_ifs <;> rw [abs_le] <;> constructor <;> linarith [hy2, hu.1]
          exact (thm_3_2_vertical_edist_le hhom hy.1 (le_max_right _ 0) hy.2).trans
            (ENNReal.ofReal_le_ofReal habs)
        have hmid_le : gaugeLength (collarGauge H) (R u ∘ σ) ≤
            ∫⁻ s in Icc (0 : ℝ) 1, Ψ u s := by
          unfold gaugeLength
          refine lintegral_mono_ae ?_
          rw [ae_restrict_iff' measurableSet_Icc]
          filter_upwards [thm_3_2_lipschitz_prod_ae_diff hK_lip,
            thm_3_2_lipschitz_prod_ae_diff ((hR_lip u).comp hK_lip)] with s hs_σ hs_Rσ hs_mem
          have hd_σ := thm_3_2_deriv_prod hs_σ
          have hd_Rσ := thm_3_2_deriv_prod hs_Rσ
          have hd1_eq : (deriv (R u ∘ σ) s).1 = (deriv σ s).1 :=
            hd_Rσ.2.2.1.symm.trans hd_σ.2.2.1
          have hd2_le : |(deriv (R u ∘ σ) s).2| ≤ |(deriv σ s).2| := by
            rw [← hd_Rσ.2.2.2]
            have h := thm_3_2_abs_deriv_le_of_dist_le hd_σ.2.1
              (g := fun r => max ((σ r).2 - u) 0) fun r => by
                rw [Real.norm_eq_abs]
                exact thm_3_2_abs_max_sub_le (σ r).2 (σ s).2 u
            rwa [Real.norm_eq_abs, hd_σ.2.2.2] at h
          dsimp only [Ψ, collarGauge, Function.comp, R]
          rw [hd1_eq, clampUnit_eq_self hs_mem]
          exact ENNReal.ofReal_le_ofReal (add_le_add_left hd2_le _)
        have h2u : ENNReal.ofReal u + ENNReal.ofReal u = ENNReal.ofReal (2 * u) := by
          rw [← ENNReal.ofReal_add hu.1 hu.1, two_mul]
        calc integratedEdist X (collarGauge H) x y
            ≤ integratedEdist X (collarGauge H) x (R u x) +
                (integratedEdist X (collarGauge H) (R u x) (R u y) +
                  integratedEdist X (collarGauge H) (R u y) y) :=
              htri₁.trans (add_le_add_right htri₂ _)
          _ ≤ ENNReal.ofReal u +
                ((∫⁻ s in Icc (0 : ℝ) 1, Ψ u s) + ENNReal.ofReal u) :=
              add_le_add hvx
                (add_le_add ((integratedEdist_le_gaugeLength hRσ_adm).trans hmid_le) hvy)
          _ = (ENNReal.ofReal u + ENNReal.ofReal u) + ∫⁻ s in Icc (0 : ℝ) 1, Ψ u s := by ac_rfl
          _ = ENNReal.ofReal (2 * u) + ∫⁻ s in Icc (0 : ℝ) 1, Ψ u s := by rw [h2u]
      have h_int_const : ∫⁻ _ in Icc (0 : ℝ) 1, integratedEdist X (collarGauge H) x y =
          integratedEdist X (collarGauge H) x y := by
        simp [Real.volume_Icc]
      have h_int_2u : ∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal (2 * u) = 1 := by
        have h2u_int : IntegrableOn (fun u : ℝ => 2 * u) (Icc (0 : ℝ) 1) volume :=
          (continuous_const.mul continuous_id).continuousOn.integrableOn_Icc
        have h2u_nn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] fun u : ℝ => 2 * u := by
          change ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1), 0 ≤ 2 * u
          rw [ae_restrict_iff' measurableSet_Icc]
          exact Filter.Eventually.of_forall fun u hu => mul_nonneg zero_le_two hu.1
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal h2u_int h2u_nn,
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
        have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ => r ^ 2) (2 * u) u := by
          intro u _
          simpa using hasDerivAt_pow 2 u
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
          ((continuous_const.mul continuous_id).intervalIntegrable 0 1)]
        norm_num
      have h_swap : (∫⁻ u in Icc (0 : ℝ) 1, ∫⁻ s in Icc (0 : ℝ) 1, Ψ u s) =
          ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ u in Icc (0 : ℝ) 1, Ψ u s :=
        MeasureTheory.lintegral_lintegral_swap hΨ_meas.aemeasurable
      have h_inner : ∀ s ∈ Icc (0 : ℝ) 1,
          (∫⁻ u in Icc (0 : ℝ) 1, Ψ u s) ≤
            ENNReal.ofReal (collarGauge H_hat (σ s) (deriv σ s)) := by
        intro s hs
        have hmem_s := hσ_mem s hs
        let a : ℝ := |(deriv σ s).2|
        let f_s : ℝ → ℝ := fun u => H (max ((σ s).2 - u) 0) (σ s).1 (deriv σ s).1
        have hf_s_cont : Continuous f_s :=
          (thm_3_2_H_cont_u hcont hmem_s.1 (deriv σ s).1).comp_continuous
            ((continuous_const.sub continuous_id).max continuous_const)
            (fun _ => Set.mem_Ici.mpr (le_max_right _ 0))
        have hsum_cont : Continuous (fun u : ℝ => a + f_s u) := continuous_const.add hf_s_cont
        have hsum_nn : ∀ u : ℝ, 0 ≤ a + f_s u := fun _ =>
          add_nonneg (abs_nonneg _) (thm_3_2_H_nonneg hhom hpos (le_max_right _ 0) hmem_s.1 _)
        have hΨ_eq : ∀ u : ℝ, Ψ u s = ENNReal.ofReal (a + f_s u) := fun u => by
          dsimp only [Ψ, a, f_s]
          rw [clampUnit_eq_self hs]
        simp_rw [hΨ_eq]
        rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal
            hsum_cont.continuousOn.integrableOn_Icc (Filter.Eventually.of_forall hsum_nn),
          MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
          intervalIntegral.integral_add intervalIntegrable_const (hf_s_cont.intervalIntegrable 0 1)]
        have hconst_int : (∫ _ in (0 : ℝ)..1, a) = a := by simp
        rw [hconst_int]
        exact ENNReal.ofReal_le_ofReal
          (add_le_add_right
            (thm_3_2_integral_max_sub_le hcont hhom hpos hmem_s.2 hmem_s.1 (deriv σ s).1) a)
      have hed_le : integratedEdist X (collarGauge H) x y ≤
          1 + gaugeLength (collarGauge H_hat) σ := by
        have h2u_meas : Measurable (fun u : ℝ => ENNReal.ofReal (2 * u)) :=
          ENNReal.measurable_ofReal.comp (measurable_const.mul measurable_id)
        calc integratedEdist X (collarGauge H) x y
            = ∫⁻ _ in Icc (0 : ℝ) 1, integratedEdist X (collarGauge H) x y := h_int_const.symm
          _ ≤ ∫⁻ u in Icc (0 : ℝ) 1,
                (ENNReal.ofReal (2 * u) + ∫⁻ s in Icc (0 : ℝ) 1, Ψ u s) := by
              refine lintegral_mono_ae ?_
              rw [ae_restrict_iff' measurableSet_Icc]
              exact Filter.Eventually.of_forall h_for_u
          _ = (∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal (2 * u)) +
                ∫⁻ u in Icc (0 : ℝ) 1, ∫⁻ s in Icc (0 : ℝ) 1, Ψ u s :=
              lintegral_add_left h2u_meas _
          _ = 1 + ∫⁻ s in Icc (0 : ℝ) 1, ∫⁻ u in Icc (0 : ℝ) 1, Ψ u s := by
              rw [h_int_2u, h_swap]
          _ ≤ 1 + gaugeLength (collarGauge H_hat) σ := by
              refine add_le_add_right ?_ 1
              unfold gaugeLength
              refine lintegral_mono_ae ?_
              rw [ae_restrict_iff' measurableSet_Icc]
              exact Filter.Eventually.of_forall h_inner
      rcases le_or_gt (integratedDist X (collarGauge H) x y - 1) 0 with hle0 | hgt0
      · rw [ENNReal.ofReal_eq_zero.mpr hle0]
        exact zero_le
      · have h1_add : 1 + ENNReal.ofReal (integratedDist X (collarGauge H) x y - 1) ≤
            1 + gaugeLength (collarGauge H_hat) σ := by
          have heq : (1 : ENNReal) + ENNReal.ofReal (integratedDist X (collarGauge H) x y - 1) =
              ENNReal.ofReal (integratedDist X (collarGauge H) x y) := by
            rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one hgt0.le, add_sub_cancel]
          rwa [heq, hofReal_ed]
        exact (ENNReal.add_le_add_iff_left ENNReal.one_ne_top).mp h1_add
    linarith
  exact ⟨hlo, hhi⟩

/-- Properness, geodesicity, and Gromov hyperbolicity of the primitive collar distance `d̂` on
`X = M × [0, ∞)` in `[thm:hardy]` (**Theorem 3.2**), via `Cited.wangZimmer_expandingCollar`. -/
lemma thm_3_2_primitive_gh {n : ℕ} (M : Set (Cn n)) (hM : IsCompact M) (hMc : IsConnected M)
    (hM_lip : ∃ δ > 0, ∃ K ≥ 0, ∀ p ∈ M, ∀ q ∈ M, ‖p - q‖ < δ →
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖σ s - σ t‖ ≤ K * ‖p - q‖ * |s - t|)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    (A B : ℝ) (hA : 0 < A) (hB : 1 ≤ B)
    (hhardy : ∀ p ∈ M, ∀ v : Cn n, ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v)
    (hinit : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ M, ∀ v : Cn n, H 0 p v ≤ B * H t p v) :
    IsProperFor
      (integratedDist (M ×ˢ Set.Ici (0 : ℝ))
        (collarGauge (fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v)))
      (M ×ˢ Set.Ici (0 : ℝ)) ∧
    IsGeodesicFor
      (integratedDist (M ×ˢ Set.Ici (0 : ℝ))
        (collarGauge (fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v)))
      (M ×ˢ Set.Ici (0 : ℝ)) ∧
    IsGromovHyperbolicFor
      (integratedDist (M ×ˢ Set.Ici (0 : ℝ))
        (collarGauge (fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v)))
      (M ×ˢ Set.Ici (0 : ℝ)) := by
  let H_hat : ℝ → Cn n → Cn n → ℝ := fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v
  have h0_bound : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ p ∈ M, ∀ v : Cn n, c₀ * ‖v‖ ≤ H_hat 0 p v ∧ H_hat 0 p v ≤ C₀ * ‖v‖ := by
    let S : Set (Cn n) := Metric.sphere (0 : Cn n) 1
    let K₀ : Set (Cn n × Cn n) := M ×ˢ S
    by_cases hK₀ : K₀.Nonempty
    · have hK₀_comp : IsCompact K₀ := hM.prod (isCompact_sphere 0 1)
      have hf₀_cont : ContinuousOn (fun y : Cn n × Cn n => H 0 y.1 y.2) K₀ :=
        hcont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun y hy => ⟨Set.mem_Ici.mpr (le_refl (0 : ℝ)), hy.1, trivial⟩)
      obtain ⟨y₁, hy₁_mem, hy₁_min⟩ := hK₀_comp.exists_isMinOn hK₀ hf₀_cont
      obtain ⟨y₂, _, hy₂_max⟩ := hK₀_comp.exists_isMaxOn hK₀ hf₀_cont
      let c₀ : ℝ := H 0 y₁.1 y₁.2
      let C₀ : ℝ := H 0 y₂.1 y₂.2
      have hy₁_v_ne : y₁.2 ≠ 0 := by
        intro h0
        have hs : y₁.2 ∈ S := hy₁_mem.2
        rw [h0, Metric.mem_sphere, dist_self] at hs
        norm_num at hs
      have hc₀_pos : 0 < c₀ := hpos 0 le_rfl y₁.1 hy₁_mem.1 y₁.2 hy₁_v_ne
      have hc₀_le : c₀ ≤ C₀ := isMaxOn_iff.mp hy₂_max y₁ hy₁_mem
      refine ⟨c₀, C₀, hc₀_pos, hc₀_le, fun p hp v => ?_⟩
      have hhat0 : H_hat 0 p v = H 0 p v := by simp [H_hat]
      rw [hhat0]
      by_cases hv : v = 0
      · subst hv
        simp [thm_3_2_H_zero hhom le_rfl hp]
      · let u : Cn n := ((‖v‖⁻¹ : ℝ) : ℂ) • v
        have hu_mem : (p, u) ∈ K₀ := ⟨hp, thm_3_2_unit_mem_sphere hv⟩
        have hlo_u : c₀ ≤ H 0 p u := isMinOn_iff.mp hy₁_min (p, u) hu_mem
        have hhi_u : H 0 p u ≤ C₀ := isMaxOn_iff.mp hy₂_max (p, u) hu_mem
        rw [thm_3_2_H_hom_norm hhom le_rfl hp hv, mul_comm ‖v‖]
        exact ⟨mul_le_mul_of_nonneg_right hlo_u (norm_nonneg v),
          mul_le_mul_of_nonneg_right hhi_u (norm_nonneg v)⟩
    · refine ⟨1, 1, zero_lt_one, le_rfl, fun p hp v => ?_⟩
      have hhat0 : H_hat 0 p v = H 0 p v := by simp [H_hat]
      rw [hhat0]
      by_cases hv : v = 0
      · subst hv
        simp [thm_3_2_H_zero hhom le_rfl hp]
      · exact False.elim (hK₀ ⟨(p, ((‖v‖⁻¹ : ℝ) : ℂ) • v), hp, thm_3_2_unit_mem_sphere hv⟩)
  have hexp : ∃ C ≥ 1, ∃ lam > 0, ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ p ∈ M, ∀ v : Cn n,
      H_hat s p v ≤ C * Real.exp (-lam * (t - s)) * H_hat t p v := by
    refine ⟨1, le_rfl, 1 / (A + B), div_pos zero_lt_one (by linarith), fun s t hs hst p hp v => ?_⟩
    have hexp_st := thm_3_2_expansion M H hcont hhom hpos A B hA hB hhardy hinit s t hs hst p hp v
    have heq : 1 * Real.exp (-(1 / (A + B)) * (t - s)) = Real.exp (-(t - s) / (A + B)) := by
      rw [one_mul]
      congr 1
      ring
    rw [heq]
    exact hexp_st
  exact Cited.wangZimmer_expandingCollar M hM hMc hM_lip H_hat
    (thm_3_2_primitive_cont hcont) (thm_3_2_primitive_hom hhom) h0_bound hexp

/-- Properness, geodesicity, and Gromov hyperbolicity of the collar distance `d` on
`X = M × [0, ∞)` in `[thm:hardy]` (**Theorem 3.2**). -/
lemma thm_3_2_collar_gh {n : ℕ} (M : Set (Cn n)) (hM : IsCompact M) (hMc : IsConnected M)
    (hM_lip : ∃ δ > 0, ∃ K ≥ 0, ∀ p ∈ M, ∀ q ∈ M, ‖p - q‖ < δ →
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖σ s - σ t‖ ≤ K * ‖p - q‖ * |s - t|)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    (A B : ℝ) (hA : 0 < A) (hB : 1 ≤ B)
    (hhardy : ∀ p ∈ M, ∀ v : Cn n, ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v)
    (hinit : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ M, ∀ v : Cn n, H 0 p v ≤ B * H t p v) :
    IsProperFor (integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
      (M ×ˢ Set.Ici (0 : ℝ)) ∧
    IsGeodesicFor (integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
      (M ×ˢ Set.Ici (0 : ℝ)) ∧
    IsGromovHyperbolicFor (integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
      (M ×ˢ Set.Ici (0 : ℝ)) := by
  let X : Set (Cn n × ℝ) := M ×ˢ Set.Ici (0 : ℝ)
  let d : (Cn n × ℝ) → (Cn n × ℝ) → ℝ := integratedDist X (collarGauge H)
  obtain ⟨b, hb_pos, h_growth⟩ := lem_3_1_growth M hM H hcont hhom hpos A hA hhardy
  have hb_norm : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ M, ∀ v : Cn n, b * ‖v‖ ≤ H t p v := by
    intro t ht p hp v
    have hexp_ge : 1 ≤ Real.exp (t / A) := by
      rw [← Real.exp_zero, Real.exp_le_exp]
      exact div_nonneg ht hA.le
    calc b * ‖v‖
        = b * 1 * ‖v‖ := by ring
      _ ≤ b * Real.exp (t / A) * ‖v‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_ge hb_pos.le) (norm_nonneg v)
      _ ≤ H t p v := h_growth t ht p hp v
  have hlo_all : ∀ x ∈ X, ∀ y ∈ X,
      |y.2 - x.2| ≤ d x y ∧ b * ‖y.1 - x.1‖ ≤ d x y ∧ min 1 b * dist x y ≤ d x y :=
    fun x hx y hy =>
      thm_3_2_collar_lower_bounds hM hMc hM_lip hcont hhom hpos hb_pos hb_norm hx hy
  have hm : IsMetricOn d X := by
    refine isMetricOn_integratedDist ?_ ?_ (thm_3_2_collarGauge_two_smul hhom)
      (thm_3_2_reach_X_fin hM hMc hM_lip hcont hhom hpos) ?_
    · intro z hz
      simp [collarGauge, thm_3_2_H_zero hhom hz.2 hz.1]
    · intro z hz v
      dsimp only [collarGauge, Prod.fst_neg, Prod.snd_neg]
      rw [abs_neg, thm_3_2_H_neg hhom hz.2 hz.1 v.1]
    · intro x hx y hy hd0
      have hc_pos : 0 < min 1 b := lt_min zero_lt_one hb_pos
      have hdist_le : min 1 b * dist x y ≤ 0 := hd0 ▸ (hlo_all x hx y hy).2.2
      have hdist0 : dist x y ≤ 0 := nonpos_of_mul_nonpos_right hdist_le hc_pos
      exact dist_le_zero.mp hdist0
  have htop : InducesTopologyOn d X := by
    refine inducesTopologyOn_of_locallyBiLipschitz ?_ ?_
    · intro x hx
      obtain ⟨δ, hδ_pos, K, hK_nn, hlip⟩ := hM_lip
      let T : ℝ := x.2 + δ
      obtain ⟨C_T, hC_T_nn, hC_T⟩ := thm_3_2_H_slab_upper hM hcont hhom T
      let C : ℝ := 1 + C_T * K
      have hC_pos : 0 < C := by
        have : 0 ≤ C_T * K := mul_nonneg hC_T_nn hK_nn
        dsimp [C]; linarith
      refine ⟨δ, hδ_pos, C, hC_pos, fun y hy hdist_lt => ?_⟩
      have hpq_lt : ‖x.1 - y.1‖ < δ := by
        rw [← dist_eq_norm]
        exact (thm_3_2_dist_fst_le x y).trans_lt hdist_lt
      obtain ⟨σ₀, hσ₀, hσ₀_lip⟩ := hlip x.1 hx.1 y.1 hy.1 hpq_lt
      let σ₁ : ℝ → Cn n := fun t => σ₀ (clampUnit t)
      let σ₂ : ℝ → ℝ := segmentCurve x.2 y.2
      let σ : ℝ → Cn n × ℝ := fun t => (σ₁ t, σ₂ t)
      have hK₁_nn : 0 ≤ K * ‖x.1 - y.1‖ := mul_nonneg hK_nn (norm_nonneg _)
      let K₁ : NNReal := Real.toNNReal (K * ‖x.1 - y.1‖)
      have hlip₁ : LipschitzWith K₁ σ₁ := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro s t
        have hclamp : |clampUnit s - clampUnit t| ≤ dist s t := by
          simpa only [NNReal.coe_one, one_mul, Real.dist_eq] using
            lipschitzWith_clampUnit.dist_le_mul s t
        rw [dist_eq_norm, Real.coe_toNNReal _ hK₁_nn]
        exact (hσ₀_lip _ (clampUnit_mem_Icc s) _ (clampUnit_mem_Icc t)).trans
          (mul_le_mul_of_nonneg_left hclamp hK₁_nn)
      have hseg₂ : ∀ t ∈ Set.Icc (0 : ℝ) 1, x.2 + t • (y.2 - x.2) ∈ Set.Ici (0 : ℝ) := by
        intro t ht
        simp only [Set.mem_Ici, smul_eq_mul]
        calc (0 : ℝ) ≤ (1 - t) * x.2 + t * y.2 :=
              add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hx.2) (mul_nonneg ht.1 hy.2)
          _ = x.2 + t * (y.2 - x.2) := by ring
      obtain ⟨⟨K₂, hlip₂⟩, hσ₂_0, hσ₂_1, hσ₂_mem⟩ := isAdmissibleCurve_segmentCurve hseg₂
      have hlip_σ : LipschitzWith (max K₁ K₂) σ := by
        rw [lipschitzWith_iff_dist_le_mul]
        intro s t
        rw [Prod.dist_eq]
        exact max_le
          ((hlip₁.dist_le_mul s t).trans
            (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_left K₁ K₂)) dist_nonneg))
          ((hlip₂.dist_le_mul s t).trans
            (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (le_max_right K₁ K₂)) dist_nonneg))
      have hσ_adm : IsAdmissibleCurve X x y σ :=
        ⟨⟨max K₁ K₂, hlip_σ⟩,
         Prod.ext (by dsimp only [σ, σ₁]; rw [clampUnit_eq_self ⟨le_rfl, zero_le_one⟩, hσ₀.2.1]) hσ₂_0,
         Prod.ext (by dsimp only [σ, σ₁]; rw [clampUnit_eq_self ⟨zero_le_one, le_rfl⟩, hσ₀.2.2.1]) hσ₂_1,
         fun t ht => ⟨hσ₀.2.2.2 _ (clampUnit_mem_Icc t), hσ₂_mem t ht⟩⟩
      refine integratedDist_le_of_isAdmissibleCurve hσ_adm
        (mul_nonneg hC_pos.le dist_nonneg) ?_
      unfold gaugeLength
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
      have hae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
          ENNReal.ofReal (collarGauge H (σ t) (deriv σ t)) ≤
            ENNReal.ofReal (C * dist x y) := by
        rw [ae_restrict_iff' measurableSet_Ioo]
        filter_upwards [thm_3_2_lipschitz_prod_ae_diff hlip_σ] with t ht_diff ht_mem
        have hd := thm_3_2_deriv_prod ht_diff
        have heq₂ : σ₂ =ᶠ[nhds t] fun s : ℝ => x.2 + s * (y.2 - x.2) := by
          filter_upwards [isOpen_Ioo.mem_nhds ht_mem] with s hs
          simp [σ₂, segmentCurve, clampUnit_eq_self ⟨hs.1.le, hs.2.le⟩]
        have hd₂_val : (deriv σ t).2 = y.2 - x.2 := by
          rw [← hd.2.2.2, heq₂.deriv_eq]
          have hd_lin : HasDerivAt (fun s : ℝ => x.2 + s * (y.2 - x.2)) (y.2 - x.2) t := by
            simpa using ((hasDerivAt_id t).mul_const (y.2 - x.2)).const_add x.2
          exact hd_lin.deriv
        have hd₂_abs : |(deriv σ t).2| ≤ dist x y := by
          rw [hd₂_val, abs_sub_comm, ← Real.dist_eq]
          exact thm_3_2_dist_snd_le x y
        have hd₁_norm : ‖(deriv σ t).1‖ ≤ K * dist x y := by
          rw [← hd.2.2.1]
          calc ‖deriv σ₁ t‖
              ≤ (K₁ : ℝ) := thm_3_2_norm_deriv_le_of_lipschitz hlip₁ t
            _ = K * dist x.1 y.1 := by rw [Real.coe_toNNReal _ hK₁_nn, dist_eq_norm]
            _ ≤ K * dist x y := mul_le_mul_of_nonneg_left (thm_3_2_dist_fst_le x y) hK_nn
        have ht_slab : (σ t).2 ∈ Set.Icc (0 : ℝ) T := by
          refine ⟨hσ₂_mem t ⟨ht_mem.1.le, ht_mem.2.le⟩, ?_⟩
          have hst : (σ t).2 = x.2 + t * (y.2 - x.2) := by
            simp [σ, σ₂, segmentCurve, clampUnit_eq_self ⟨ht_mem.1.le, ht_mem.2.le⟩]
          have hyx_lt : y.2 - x.2 ≤ δ := by
            calc y.2 - x.2 ≤ |y.2 - x.2| := le_abs_self _
              _ = dist x.2 y.2 := by rw [Real.dist_eq, abs_sub_comm]
              _ ≤ dist x y := thm_3_2_dist_snd_le x y
              _ ≤ δ := hdist_lt.le
          rw [hst]
          dsimp only [T]
          rcases le_or_gt (y.2 - x.2) 0 with hnp | hp
          · nlinarith [ht_mem.1, hδ_pos]
          · nlinarith [ht_mem.2, hyx_lt]
        have hH_le : H (σ t).2 (σ t).1 (deriv σ t).1 ≤ C_T * (K * dist x y) :=
          (hC_T _ ht_slab _ (hσ_adm.2.2.2 t ⟨ht_mem.1.le, ht_mem.2.le⟩).1 _).trans
            (mul_le_mul_of_nonneg_left hd₁_norm hC_T_nn)
        refine ENNReal.ofReal_le_ofReal ?_
        dsimp only [collarGauge, C]
        linarith
      calc ∫⁻ t in Ioo (0 : ℝ) 1, ENNReal.ofReal (collarGauge H (σ t) (deriv σ t))
          ≤ ∫⁻ _ in Ioo (0 : ℝ) 1, ENNReal.ofReal (C * dist x y) := lintegral_mono_ae hae
        _ = ENNReal.ofReal (C * dist x y) := by simp [Real.volume_Ioo]
    · intro x _
      have hc_pos : 0 < min 1 b := lt_min zero_lt_one hb_pos
      refine ⟨1, zero_lt_one, min 1 b, hc_pos, fun y hy => ?_⟩
      calc min 1 b * min (dist x y) 1
          ≤ min 1 b * dist x y := mul_le_mul_of_nonneg_left (min_le_left _ _) hc_pos.le
        _ ≤ d x y := (hlo_all _ ‹x ∈ X› y hy).2.2
  have hprop : IsProperFor d X := by
    refine ⟨htop, fun x₀ hx₀ r => ?_⟩
    set B : Set (Cn n × ℝ) := {y | y ∈ X ∧ d x₀ y ≤ r}
    rcases lt_or_ge r 0 with hr_neg | _
    · have hemp : B = ∅ := by
        ext y
        constructor
        · rintro ⟨hyX, hdr⟩
          linarith [hm.nonneg hx₀ hyX]
        · exact False.elim
      rw [hemp]
      exact isCompact_empty
    · let K_slab : Set (Cn n × ℝ) := M ×ˢ Set.Icc (0 : ℝ) (x₀.2 + r)
      have hK_comp : IsCompact K_slab := hM.prod isCompact_Icc
      have hsub : B ⊆ K_slab := by
        intro y ⟨hyX, hdr⟩
        refine ⟨hyX.1, hyX.2, ?_⟩
        have hv := (hlo_all x₀ hx₀ y hyX).1
        linarith [(abs_le.mp hv).2]
      have heq : B = K_slab ∩ closure B := by
        ext z
        refine ⟨fun hz => ⟨hsub hz, subset_closure hz⟩, fun ⟨hzK, hzcl⟩ => ?_⟩
        have hzX : z ∈ X := ⟨hzK.1, hzK.2.1⟩
        refine ⟨hzX, ?_⟩
        by_contra hgt
        push Not at hgt
        have hε : 0 < d x₀ z - r := sub_pos.mpr hgt
        have hnhds : {y | y ∈ X ∧ d z y < d x₀ z - r} ∈ nhdsWithin z X :=
          Filter.inter_mem self_mem_nhdsWithin ((inducesTopologyOn_iff.mp htop z hzX).1 _ hε)
        obtain ⟨U, hU_open, hzU, hUX⟩ := mem_nhdsWithin.mp hnhds
        obtain ⟨y, hyU, hyB⟩ := mem_closure_iff.mp hzcl U hU_open hzU
        have hd_zy : d z y < d x₀ z - r := (hUX ⟨hyU, hyB.1⟩).2
        have htri : d x₀ z ≤ d x₀ y + d z y := by
          rw [hm.symm hzX hyB.1]
          exact hm.triangle hx₀ hyB.1 hzX
        linarith [hyB.2]
      rw [heq]
      exact hK_comp.inter_right isClosed_closure
  have hmid : HasApproxMidpoints d X := by
    intro x hx y hy ε hε
    obtain ⟨σ₀, hσ₀, hfin₀⟩ := thm_3_2_reach_X_fin hM hMc hM_lip hcont hhom hpos x hx y hy
    have hed_ne_top : integratedEdist X (collarGauge H) x y ≠ ⊤ :=
      ne_top_of_le_ne_top hfin₀ (integratedEdist_le_gaugeLength hσ₀)
    have hd_nn : 0 ≤ d x y := integratedDist_nonneg X (collarGauge H) x y
    have hed_lt : integratedEdist X (collarGauge H) x y < ENNReal.ofReal (d x y + 2 * ε) := by
      rw [← ENNReal.ofReal_toReal hed_ne_top]
      have hd_def : (integratedEdist X (collarGauge H) x y).toReal = d x y := rfl
      rw [hd_def]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    unfold integratedEdist at hed_lt
    obtain ⟨σ, hσ_lt⟩ := iInf_lt_iff.mp hed_lt
    obtain ⟨hσ, hlen_lt⟩ := iInf_lt_iff.mp hσ_lt
    obtain ⟨hg_meas, hg_nn, ⟨M_bd, _, hg_le⟩, hlen_eq, _⟩ :=
      thm_3_2_collarGauge_curve_props hM hcont hhom hpos hσ
    let g : ℝ → ℝ := fun s => collarGauge H (σ (clampUnit s)) (deriv σ s)
    have hg_int_all : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b =>
      (intervalIntegrable_const (c := M_bd)).mono_fun' hg_meas.aestronglyMeasurable
        (Filter.Eventually.of_forall fun s => by
          dsimp only
          rw [Real.norm_of_nonneg (hg_nn s)]
          exact hg_le s)
    let Φ : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, g s
    have hΦ_cont : Continuous Φ := intervalIntegral.continuous_primitive hg_int_all 0
    have hΦ0 : Φ 0 = 0 := intervalIntegral.integral_same
    have hΦ1_nn : 0 ≤ Φ 1 :=
      intervalIntegral.integral_nonneg zero_le_one fun s _ => hg_nn s
    have hΦ1_lt : Φ 1 < d x y + 2 * ε := by
      rw [hlen_eq] at hlen_lt
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp hlen_lt
    have htarget : Φ 1 / 2 ∈ Set.Icc (Φ 0) (Φ 1) := by
      rw [hΦ0]
      exact ⟨by linarith, by linarith⟩
    obtain ⟨r, hr_mem, hr_eq⟩ :=
      intermediate_value_Icc zero_le_one hΦ_cont.continuousOn htarget
    have hsplit : Φ r + (∫ s in r..1, g s) = Φ 1 :=
      intervalIntegral.integral_add_adjacent_intervals (hg_int_all 0 r) (hg_int_all r 1)
    have hr1_eq : (∫ s in r..1, g s) = Φ 1 / 2 := by linarith
    refine ⟨σ r, hσ.2.2.2 r hr_mem, ?_, ?_⟩
    · have h0r := thm_3_2_subcurve_dist_le hM hcont hhom hpos hσ
        ⟨le_rfl, zero_le_one⟩ hr_mem hr_mem.1
      rw [hσ.2.1] at h0r
      dsimp only [d]
      linarith
    · have hr1 := thm_3_2_subcurve_dist_le hM hcont hhom hpos hσ
        hr_mem ⟨zero_le_one, le_rfl⟩ hr_mem.2
      rw [hσ.2.2.1] at hr1
      dsimp only [d]
      linarith
  have hgeo : IsGeodesicFor d X := Cited.hopfRinow X d hm hmid hprop
  have hgh : IsGromovHyperbolicFor d X := by
    let d_hat : (Cn n × ℝ) → (Cn n × ℝ) → ℝ :=
      integratedDist X (collarGauge (fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v))
    obtain ⟨_, _, hG₂⟩ :=
      thm_3_2_primitive_gh M hM hMc hM_lip H hcont hhom hpos A B hA hB hhardy hinit
    let L : ℝ := max 1 (A + B)
    have hL_ge : 1 ≤ L := le_max_left 1 (A + B)
    have hL_pos : 0 < L := zero_lt_one.trans_le hL_ge
    have hL_inv_le : L⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_ge
    refine Standard.gromov_of_quasiIsometricEmbedding X d X d_hat id (mapsTo_id X)
      L 1 hL_ge zero_le_one ?_ hgeo hG₂
      (Cited.wangZimmer_quadrilaterals X d_hat hG₂ L 1 hL_ge zero_le_one)
    intro x hx y hy
    obtain ⟨hlo, hhi⟩ :=
      thm_3_2_dist_comparison M hM hMc hM_lip H hcont hhom hpos A B hA hB hhardy hinit x hx y hy
    have hd_nn : 0 ≤ d x y := hm.nonneg hx hy
    have hinv_d : L⁻¹ * d x y ≤ d x y := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hL_inv_le hd_nn
    have hd_hat_le : d_hat x y ≤ L * d x y := by
      have hmul := mul_le_mul_of_nonneg_left hlo hL_pos.le
      rwa [mul_inv_cancel_left₀ hL_pos.ne'] at hmul
    exact ⟨by dsimp [id]; linarith, by dsimp [id]; linarith⟩
  exact ⟨hprop, hgeo, hgh⟩

/-- [thm:hardy] **Theorem 3.2** (Hardy collar criterion). Let `M ⊂ ℂⁿ` be compact, connected, and
uniformly locally Lipschitz path-connected (`hM_lip`, matching `Cited.wangZimmer_expandingCollar`), and let `H` satisfy the hypotheses of Lemma 3.1 on `[0, ∞) × M × ℂⁿ` with Hardy
constant `A > 0` and initial bound `B ≥ 1`. Put `C = A + B`, `C_* = max 1 (A + B)`, and
`Ĥ_t(p; v) = H_0(p; v) + ∫₀ᵗ H_u(p; v) du`. Let `d` and `d̂` be the integrated distances on
`X = M × [0, ∞)` of `collarGauge H` and `collarGauge Ĥ` (inlined without `let` bindings in the
signature). Then:
1. `Ĥ_s(p; v) ≤ exp(-(t - s) / (A + B)) * Ĥ_t(p; v)` for `0 ≤ s ≤ t`, `p ∈ M`, `v ∈ ℂⁿ`;
2. `(max 1 (A + B))⁻¹ * d̂(x, y) ≤ d(x, y) ≤ d̂(x, y) + 1` for `x, y ∈ M × [0, ∞)`;
3. Both `(X, d)` and `(X, d̂)` are proper, geodesic, and Gromov hyperbolic. -/
theorem thm_3_2 {n : ℕ} (M : Set (Cn n)) (hM : IsCompact M) (hMc : IsConnected M)
    (hM_lip : ∃ δ > 0, ∃ K ≥ 0, ∀ p ∈ M, ∀ q ∈ M, ‖p - q‖ < δ →
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖σ s - σ t‖ ≤ K * ‖p - q‖ * |s - t|)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    (A B : ℝ) (hA : 0 < A) (hB : 1 ≤ B)
    (hhardy : ∀ p ∈ M, ∀ v : Cn n, ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v)
    (hinit : ∀ t : ℝ, 0 ≤ t → ∀ p ∈ M, ∀ v : Cn n, H 0 p v ≤ B * H t p v) :
    (∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ p ∈ M, ∀ v : Cn n,
      (H 0 p v + ∫ u in (0 : ℝ)..s, H u p v) ≤
        Real.exp (-(t - s) / (A + B)) * (H 0 p v + ∫ u in (0 : ℝ)..t, H u p v)) ∧
    (∀ x ∈ M ×ˢ Set.Ici (0 : ℝ), ∀ y ∈ M ×ˢ Set.Ici (0 : ℝ),
      (max 1 (A + B))⁻¹ *
          integratedDist (M ×ˢ Set.Ici (0 : ℝ))
            (collarGauge (fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v)) x y ≤
        integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y ∧
      integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H) x y ≤
        integratedDist (M ×ˢ Set.Ici (0 : ℝ))
          (collarGauge (fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v)) x y + 1) ∧
    IsProperFor (integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
      (M ×ˢ Set.Ici (0 : ℝ)) ∧
    IsGeodesicFor (integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
      (M ×ˢ Set.Ici (0 : ℝ)) ∧
    IsGromovHyperbolicFor (integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
      (M ×ˢ Set.Ici (0 : ℝ)) ∧
    IsProperFor
      (integratedDist (M ×ˢ Set.Ici (0 : ℝ))
        (collarGauge (fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v)))
      (M ×ˢ Set.Ici (0 : ℝ)) ∧
    IsGeodesicFor
      (integratedDist (M ×ˢ Set.Ici (0 : ℝ))
        (collarGauge (fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v)))
      (M ×ˢ Set.Ici (0 : ℝ)) ∧
    IsGromovHyperbolicFor
      (integratedDist (M ×ˢ Set.Ici (0 : ℝ))
        (collarGauge (fun t p v => H 0 p v + ∫ u in (0 : ℝ)..t, H u p v)))
      (M ×ˢ Set.Ici (0 : ℝ)) := by
  obtain ⟨hp₁, hg₁, hgh₁⟩ :=
    thm_3_2_collar_gh M hM hMc hM_lip H hcont hhom hpos A B hA hB hhardy hinit
  obtain ⟨hp₂, hg₂, hgh₂⟩ :=
    thm_3_2_primitive_gh M hM hMc hM_lip H hcont hhom hpos A B hA hB hhardy hinit
  exact ⟨thm_3_2_expansion M H hcont hhom hpos A B hA hB hhardy hinit,
    thm_3_2_dist_comparison M hM hMc hM_lip H hcont hhom hpos A B hA hB hhardy hinit,
    hp₁, hg₁, hgh₁, hp₂, hg₂, hgh₂⟩

end CConvexGromov.Paper
