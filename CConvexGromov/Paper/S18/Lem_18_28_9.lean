import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Paper.S18.Lem_18_28_1
import CConvexGromov.Paper.S18.Lem_18_28_7
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- Helper for 18.28.9: the `F`-length of the clamped segment from `x` to `y` is at most the lower
integral over `(0,1)` of any pointwise majorant `g` of `a ↦ F(x + a(y - x); y - x)`. -/
theorem lem_18_28_9_gaugeLength_segmentCurve_le_lintegral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : E → E → ℝ} {x y : E} {g : ℝ → ℝ}
    (hg : ∀ a ∈ Set.Ioo (0 : ℝ) 1, F (x + a • (y - x)) (y - x) ≤ g a) :
    gaugeLength F (segmentCurve x y) ≤ ∫⁻ a in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (g a) := by
  unfold gaugeLength
  rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  refine lintegral_mono_ae ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  refine Eventually.of_forall fun a ha => ?_
  have heq : segmentCurve x y =ᶠ[𝓝 a] fun s : ℝ => x + s • (y - x) := by
    filter_upwards [isOpen_Ioo.mem_nhds ha] with s hs
    simp [segmentCurve, clampUnit_eq_self ⟨hs.1.le, hs.2.le⟩]
  have hderiv : deriv (segmentCurve x y) a = y - x := by
    rw [heq.deriv_eq]
    have hd : HasDerivAt (fun s : ℝ => x + s • (y - x)) (y - x) a := by
      simpa using ((hasDerivAt_id a).smul_const (y - x)).const_add x
    exact hd.deriv
  simp only [segmentCurve, clampUnit_eq_self ⟨ha.1.le, ha.2.le⟩, hderiv]
  exact ENNReal.ofReal_le_ofReal (hg a ha)

/-- Helper for 18.28.9: the lower integral of the majorant
`a ↦ (t - s) ((2u)⁻¹ + θ(u)/u)`, `u = (t - s) a + s`, over `(0,1)` is at most
`½ log(t/s) + ∫_(0,s₁] θ(u)/u du`. -/
theorem lem_18_28_9_lintegral_majorant_le {θ : ℝ → ℝ} {s t s₁ : ℝ} (hs : 0 < s) (hst : s < t)
    (ht : t ≤ s₁) (hθ0 : ∀ u, 0 ≤ θ u)
    (hint : IntegrableOn (fun u => θ u / u) (Set.Ioc 0 s₁) volume) :
    ∫⁻ a in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal ((t - s) *
        ((2 * ((t - s) * a + s))⁻¹ + θ ((t - s) * a + s) / ((t - s) * a + s))) ≤
      ENNReal.ofReal (1 / 2 * Real.log (t / s) + ∫ u in Set.Ioc 0 s₁, θ u / u) := by
  have hc0 : 0 < t - s := sub_pos.mpr hst
  set f : ℝ → ℝ := fun u => (2 * u)⁻¹ + θ u / u with hf
  have hf1 : IntervalIntegrable (fun u : ℝ => (2 * u)⁻¹) volume s t := by
    refine ContinuousOn.intervalIntegrable ?_
    refine ContinuousOn.inv₀ (continuousOn_const.mul continuousOn_id) ?_
    intro u hu
    rw [Set.uIcc_of_le hst.le] at hu
    have : 0 < u := hs.trans_le hu.1
    positivity
  have hf2 : IntervalIntegrable (fun u : ℝ => θ u / u) volume s t := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst.le]
    exact hint.mono_set (Set.Ioc_subset_Ioc hs.le ht)
  have hf_int : IntervalIntegrable f volume s t := hf1.add hf2
  have hg_int : IntervalIntegrable (fun a => (t - s) * f ((t - s) * a + s)) volume 0 1 := by
    have h1 := hf_int.comp_add_right s
    have h2 := h1.comp_mul_left (c := t - s)
    have h3 := h2.const_mul (t - s)
    have e0 : (s - s) / (t - s) = 0 := by simp
    have e1 : (t - s) / (t - s) = 1 := div_self hc0.ne'
    rw [e0, e1] at h3
    exact h3
  have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun a => (t - s) * f ((t - s) * a + s) := by
    rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun a ha => ?_
    have hu : 0 < (t - s) * a + s := by nlinarith [ha.1]
    exact mul_nonneg hc0.le
      (add_nonneg (inv_nonneg.mpr (by positivity)) (div_nonneg (hθ0 _) hu.le))
  have hInt : Integrable (fun a => (t - s) * f ((t - s) * a + s))
      (volume.restrict (Set.Ioo (0 : ℝ) 1)) :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hg_int
  have hgoal : (fun a : ℝ => ENNReal.ofReal ((t - s) *
        ((2 * ((t - s) * a + s))⁻¹ + θ ((t - s) * a + s) / ((t - s) * a + s)))) =
      fun a => ENNReal.ofReal ((t - s) * f ((t - s) * a + s)) := rfl
  rw [hgoal, ← ofReal_integral_eq_lintegral_ofReal hInt hnn]
  apply ENNReal.ofReal_le_ofReal
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_const_mul]
  have hcv := intervalIntegral.smul_integral_comp_mul_add (f := f) (a := 0) (b := 1) (t - s) s
  simp only [smul_eq_mul, mul_zero, zero_add, mul_one, sub_add_cancel] at hcv
  rw [hcv, intervalIntegral.integral_add hf1 hf2]
  have hlog : ∫ u in s..t, (2 * u)⁻¹ = 1 / 2 * Real.log (t / s) := by
    simp_rw [mul_inv]
    rw [intervalIntegral.integral_const_mul,
      integral_inv (Set.notMem_uIcc_of_lt hs (hs.trans hst))]
    norm_num
  rw [hlog]
  gcongr
  rw [intervalIntegral.integral_of_le hst.le]
  refine setIntegral_mono_set hint ?_ (Set.Ioc_subset_Ioc hs.le ht).eventuallyLE
  rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioc]
  exact Eventually.of_forall fun u hu => div_nonneg (hθ0 u) hu.1.le

/-- `[lem:N-dist-normal]` (18.28.9) The distance along the normal: in the setting of node 18.28.8,
with `A = ∫_(0,s₁] θ(u)/u du`, for `q ∈ ∂Ω ∩ B(p, r₁/2)`, `n = -ν(q)`, `0 < s ≤ t ≤ s₁`:
`k_Ω(q + s n, q + t n) ≤ ½ log(t/s) + A`, and the two points are joined by an admissible curve of
finite `κ_Ω`-length. -/
theorem lem_18_28_9 {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} (C : DiniChart Ω p) (hΩ : IsOpen Ω)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁' : r₁ ≤ 1 / 10)
    (hsub : Metric.ball p (5 * r₁) ⊆ C.V ∩ Metric.ball p C.r)
    {r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂' : r₂ ≤ r₁ / 8) (hw : C.w (4 * r₂) < 1 / 4)
    (hG : ∀ q ∈ frontier Ω ∩ Metric.ball p (r₁ / 2),
      diniParaboloid C.w q (-unitNormal C.ρ q) r₂ ⊆ Ω)
    {s₁ : ℝ} (hs₁ : 0 < s₁) (hs₁' : s₁ ≤ r₂ / 2)
    (hκ : ∀ q ∈ frontier Ω ∩ Metric.ball p (r₁ / 2), ∀ s : ℝ, 0 < s → s ≤ s₁ →
        kobayashiRoyden Ω (q + s • (-unitNormal C.ρ q)) (-unitNormal C.ρ q) ≤
          (1 + 2 * theta C.w s) / (2 * s)) :
    ∀ q ∈ frontier Ω ∩ Metric.ball p (r₁ / 2), ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ s₁ →
      kobayashiDist Ω (q + s • (-unitNormal C.ρ q)) (q + t • (-unitNormal C.ρ q)) ≤
          1 / 2 * Real.log (t / s) + (∫ u in Set.Ioc 0 s₁, theta C.w u / u) ∧
      ∃ σ : ℝ → Cn n,
        IsAdmissibleCurve Ω (q + s • (-unitNormal C.ρ q)) (q + t • (-unitNormal C.ρ q)) σ ∧
        gaugeLength (kobayashiRoyden Ω) σ ≠ ⊤ := by
  intro q hq s t hs hst ht
  have hκq := hκ q hq
  set e : Cn n := -unitNormal C.ρ q with he
  have hs₁16 : s₁ ≤ 1 / 16 := by linarith
  have hθ0 : ∀ u, 0 ≤ theta C.w u := fun u => (Real.sqrt_nonneg u).trans (le_max_right _ _)
  have hint : IntegrableOn (fun u => theta C.w u / u) (Set.Ioc 0 s₁) volume :=
    (lem_18_28_1 C.w C.w_zero C.w_mono C.w_integrable).2.2.2.2.mono_set
      (Set.Ioc_subset_Ioc_right hs₁16)
  have hA0 : 0 ≤ ∫ u in Set.Ioc 0 s₁, theta C.w u / u :=
    setIntegral_nonneg measurableSet_Ioc fun u hu => div_nonneg (hθ0 u) hu.1.le
  have hmem : ∀ u : ℝ, 0 < u → u ≤ s₁ → q + u • e ∈ Ω := fun u hu hu' =>
    (lem_18_28_7 C hΩ hr₁ hr₁' hsub hr₂ hr₂' hw hG q hq u hu (hu'.trans hs₁')).1
  have hlog0 : 0 ≤ Real.log (t / s) := Real.log_nonneg ((one_le_div hs).mpr hst)
  have hM0 : 0 ≤ 1 / 2 * Real.log (t / s) + ∫ u in Set.Ioc 0 s₁, theta C.w u / u := by
    positivity
  have hpt : ∀ a : ℝ, (q + s • e) + a • ((q + t • e) - (q + s • e)) =
      q + ((t - s) * a + s) • e := by
    intro a
    module
  have hdiff : (q + t • e) - (q + s • e) = (t - s) • e := by module
  have hseg : ∀ a ∈ Set.Icc (0 : ℝ) 1, (q + s • e) + a • ((q + t • e) - (q + s • e)) ∈ Ω := by
    intro a ha
    rw [hpt a]
    apply hmem
    · nlinarith [ha.1]
    · nlinarith [ha.1, ha.2]
  have hlen : gaugeLength (kobayashiRoyden Ω) (segmentCurve (q + s • e) (q + t • e)) ≤
      ENNReal.ofReal (1 / 2 * Real.log (t / s) + ∫ u in Set.Ioc 0 s₁, theta C.w u / u) := by
    rcases hst.eq_or_lt with h | h
    · subst h
      refine gaugeLength_segmentCurve_le fun a _ => ?_
      rw [sub_self, smul_zero, add_zero, kobayashiRoyden_zero (hmem s hs ht)]
      exact hM0
    · refine (lem_18_28_9_gaugeLength_segmentCurve_le_lintegral fun a ha => ?_).trans
        (lem_18_28_9_lintegral_majorant_le hs h ht hθ0 hint)
      have hu : 0 < (t - s) * a + s := by nlinarith [ha.1]
      have hu' : (t - s) * a + s ≤ s₁ := by nlinarith [ha.1, ha.2]
      rw [hpt a, hdiff, kobayashiRoyden_real_smul hΩ (hmem _ hu hu'), abs_of_pos (sub_pos.mpr h)]
      refine mul_le_mul_of_nonneg_left ?_ (sub_pos.mpr h).le
      refine (hκq _ hu hu').trans (le_of_eq ?_)
      field_simp
  exact ⟨integratedDist_le_of_isAdmissibleCurve (isAdmissibleCurve_segmentCurve hseg) hM0 hlen,
    segmentCurve _ _, isAdmissibleCurve_segmentCurve hseg,
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top hlen⟩

end CConvexGromov.Paper
