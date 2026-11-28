import CConvexGromov.Foundations.Bergman
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Semicontinuity.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Proved API for `Foundations/Bergman.lean`

This file provides a zero-`sorry` foundational API for `bergmanKernelDiag`, `bergmanMetricSq`,
`bergmanMetric`, `bergmanDist`, `minimalBasisRadii`, and `IsMinimalBasisAt`, without importing `CConvexGromov.Cited`:

* **Polydisc mean-value inequality & basic Bergman API**:
 `bergmanKernelDiag_le_of_polydisc_subset`, `bergmanKernelDiag_bddAbove_of_isOpen`,
 `bergmanKernelDiag_le_const_mul_bdist_rpow`, `inv_measureReal_le_bergmanKernelDiag`,
 `bergmanKernelDiag_pos`, `bergmanKernelDiag_mono`, `bergmanMetricSq_bddAbove_of_isOpen`,
 homogeneity/symmetry/triangle-inequality lemmas for `bergmanMetricSq`, `bergmanMetric`, and
 `bergmanDist`, and degenerate-value lemmas (`z ∉ D`, `v = 0`, `n = 0`).
* **Minimal orthonormal bases (`(C1a)` + `(C1b)`)**:
 `lowerSemicontinuousOn_dirRadius`, `exists_isMinimalBasisAt` (unconditional on every bounded open
 set `D ⊂ ℂⁿ`), `minimalBasis_first_radius_eq_bdist` (`τ₀(z) = bdist D z`), and
 `minimalBasisRadii_pos`.
* **Diamond inclusion (`(C2)`), Hahn's inequality, & directional-radius bounds (`(C5)`)**:
 `diamond_inclusion_of_support_norm`, `caratheodoryReiffen_le_bergmanMetric` (`γ_D ≤ β_D`),
 `minimalBasis_sum_le_two_pow_mul_dirSupportGauge` (via lower-triangular complex support
 functionals), and `bergmanMetric_dirRadius_bounds`.
* **Rayleigh–Ritz trace bridge, pseudoconvexity exhaustion, & SBG reduction**:
 `bergmanMetricSq_trace_lower_of_partial_collapse`, `isPseudoconvex_of_bergmanKernel_lower`,
 `sbg_of_npz_and_reproducing`, and `sbg_of_npz_and_reproducing'`.
* **Explicit sanity checks**:
 `bergmanKernelDiag_le_inv_pi_sq`, `inv_pi_sq_le_bergmanKernelDiag_ball`,
 `bergmanKernelDiag_ball_center`, and `bergmanKernelDiag_unitDisc`.
-/

namespace CConvexGromov

open MeasureTheory Metric Set Filter
open scoped ContDiff ENNReal InnerProductSpace Pointwise Real Topology

/-! ## 1. Circle & Polydisc Mean-Value Inequalities for `bergmanKernelDiag` -/

section PolydiscMVI

private lemma two_pi_mul_norm_sq_le_circle_integral {g : ℂ → ℂ} {c : ℂ} {R ρ : ℝ}
    (hρ0 : 0 < ρ) (hρR : ρ < R) (hg : DifferentiableOn ℂ g (Metric.ball c R)) :
    2 * Real.pi * ‖g c‖ ^ 2 ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap c ρ θ)‖ ^ 2 := by
  have hsub : Metric.closedBall c ρ ⊆ Metric.ball c R := Metric.closedBall_subset_ball hρR
  have hg2 : DifferentiableOn ℂ (fun z => g z ^ 2) (Metric.ball c R) := hg.pow 2
  have hcauchy := Complex.circleIntegral_sub_center_inv_smul_of_differentiable_on_off_countable hρ0
    countable_empty (hg2.continuousOn.mono hsub)
    (fun z hz => (hg2 z (Metric.ball_subset_ball hρR.le hz.1)).differentiableAt
      (isOpen_ball.mem_nhds (Metric.ball_subset_ball hρR.le hz.1)))
  have hnorm_lhs : ‖(2 * Real.pi * Complex.I : ℂ) • (g c ^ 2)‖ = 2 * Real.pi * ‖g c‖ ^ 2 := by
    simp [abs_of_pos Real.pi_pos, norm_pow]
  rw [← hnorm_lhs, ← hcauchy, circleIntegral]
  calc ‖∫ θ in (0 : ℝ)..(2 * Real.pi),
          deriv (circleMap c ρ) θ • ((circleMap c ρ θ - c)⁻¹ • (g (circleMap c ρ θ) ^ 2))‖
      ≤ ∫ θ in (0 : ℝ)..(2 * Real.pi),
          ‖deriv (circleMap c ρ) θ • ((circleMap c ρ θ - c)⁻¹ • (g (circleMap c ρ θ) ^ 2))‖ :=
        intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le
    _ = ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap c ρ θ)‖ ^ 2 := by
        refine intervalIntegral.integral_congr fun θ _ => ?_
        rw [deriv_circleMap, circleMap_sub_center, smul_eq_mul, smul_eq_mul,
          norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, norm_inv,
          norm_circleMap_zero, abs_of_pos hρ0, mul_inv_cancel_left₀ hρ0.ne', norm_pow]

private lemma ofReal_pi_mul_sq_mul_norm_sq_le_lintegral_ball {g : ℂ → ℂ} {c : ℂ} {R : ℝ}
    (hR : 0 < R) (hg : DifferentiableOn ℂ g (Metric.ball c R)) :
    ENNReal.ofReal (Real.pi * R ^ 2) * ENNReal.ofReal (‖g c‖ ^ 2) ≤
      ∫⁻ w in Metric.ball c R, ENNReal.ofReal (‖g w‖ ^ 2) := by
  rw [← ENNReal.ofReal_mul (by positivity)]
  have hshift : (∫⁻ w in Metric.ball c R, ENNReal.ofReal (‖g w‖ ^ 2)) =
      ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖g (c + z)‖ ^ 2) := by
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator measurableSet_ball]
    rw [← (measurePreserving_add_left volume c).lintegral_comp_emb
      (Homeomorph.addLeft c).measurableEmbedding]
    congr 1 with z
    by_cases hz : z ∈ Metric.ball (0 : ℂ) R
    · have hcz : c + z ∈ Metric.ball c R := by simpa [dist_eq_norm] using hz
      simp only [indicator_of_mem hz, indicator_of_mem hcz]
    · have hcz : c + z ∉ Metric.ball c R := by simpa [dist_eq_norm] using hz
      simp only [indicator_of_notMem hz, indicator_of_notMem hcz]
  rw [hshift]
  let F : ℂ → ℝ≥0∞ := (Metric.ball (0 : ℂ) R).indicator (fun z => ENNReal.ofReal (‖g (c + z)‖ ^ 2))
  have hpolar : (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p)) =
      ∫⁻ z in Metric.ball (0 : ℂ) R, ENNReal.ofReal (‖g (c + z)‖ ^ 2) := by
    simpa [F, lintegral_indicator measurableSet_ball] using Complex.lintegral_comp_polarCoord_symm F
  rw [← hpolar]
  have hsub : Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi ⊆ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi :=
    fun p hp => ⟨hp.1.1, hp.2⟩
  refine le_trans ?_ (lintegral_mono_set hsub)
  have hcongr : (∫⁻ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p)) =
      ∫⁻ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (p.1 * ‖g (circleMap c p.1 p.2)‖ ^ 2) := by
    refine setLIntegral_congr_fun (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => ?_
    have hmem : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
      rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1.1]
      exact hp.1.2
    have hcirc : c + Complex.polarCoord.symm p = circleMap c p.1 p.2 := by
      simp [circleMap, Complex.exp_mul_I, mul_add]
    dsimp only [F]
    rw [indicator_of_mem hmem, hcirc, smul_eq_mul, ← ENNReal.ofReal_mul hp.1.1.le]
  rw [hcongr, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict]
  have hmeas : AEMeasurable
      (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * ‖g (circleMap c p.1 p.2)‖ ^ 2))
      ((volume.restrict (Ioo (0 : ℝ) R)).prod (volume.restrict (Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict]
    refine ContinuousOn.aemeasurable ?_ (measurableSet_Ioo.prod measurableSet_Ioo)
    refine ENNReal.continuous_ofReal.comp_continuousOn' (continuousOn_fst.mul ?_)
    refine (continuous_norm.pow 2).comp_continuousOn' ?_
    refine hg.continuousOn.comp ?_ ?_
    · have hc_map : Continuous (fun p : ℝ × ℝ => circleMap c p.1 p.2) := by
        unfold circleMap
        fun_prop
      exact hc_map.continuousOn
    · intro p hp
      rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hp.1.1]
      exact hp.1.2
  rw [lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal (p.1 * ‖g (circleMap c p.1 p.2)‖ ^ 2)) hmeas]
  have hinner : ∀ ρ ∈ Ioo (0 : ℝ) R,
      ENNReal.ofReal ρ * ENNReal.ofReal (2 * Real.pi * ‖g c‖ ^ 2) ≤
        ∫⁻ θ in Ioo (-Real.pi) Real.pi,
          ENNReal.ofReal (ρ * ‖g (circleMap c ρ θ)‖ ^ 2) := by
    intro ρ hρ
    have hcont_θ : Continuous (fun θ : ℝ => ‖g (circleMap c ρ θ)‖ ^ 2) := by
      refine (continuous_norm.pow 2).comp <| hg.continuousOn.comp_continuous (continuous_circleMap c ρ)
        fun θ => ?_
      rw [mem_ball, dist_eq_norm, circleMap_sub_center, norm_circleMap_zero, abs_of_pos hρ.1]
      exact hρ.2
    simp_rw [ENNReal.ofReal_mul hρ.1.le]
    rw [lintegral_const_mul' (ENNReal.ofReal ρ)
      (fun θ : ℝ => ENNReal.ofReal (‖g (circleMap c ρ θ)‖ ^ 2)) ENNReal.ofReal_ne_top]
    gcongr
    have hint_θ : IntegrableOn (fun θ : ℝ => ‖g (circleMap c ρ θ)‖ ^ 2)
        (Ioo (-Real.pi) Real.pi) volume :=
      (hcont_θ.continuousOn.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint_θ
      (Filter.Eventually.of_forall fun _ => sq_nonneg _),
      ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    have hper : Function.Periodic (fun θ : ℝ => ‖g (circleMap c ρ θ)‖ ^ 2) (2 * Real.pi) :=
      fun θ => by simp [periodic_circleMap c ρ θ]
    have hshift_θ : (∫ θ in (-Real.pi)..Real.pi, ‖g (circleMap c ρ θ)‖ ^ 2) =
        ∫ θ in (0 : ℝ)..(2 * Real.pi), ‖g (circleMap c ρ θ)‖ ^ 2 := by
      have h1 := hper.intervalIntegral_add_eq (-Real.pi) 0
      simpa [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] using h1
    rw [hshift_θ]
    exact ENNReal.ofReal_le_ofReal (two_pi_mul_norm_sq_le_circle_integral hρ.1 hρ.2 hg)
  have hmono : (∫⁻ ρ in Ioo (0 : ℝ) R,
      ENNReal.ofReal ρ * ENNReal.ofReal (2 * Real.pi * ‖g c‖ ^ 2)) ≤
      ∫⁻ ρ in Ioo (0 : ℝ) R, ∫⁻ θ in Ioo (-Real.pi) Real.pi,
        ENNReal.ofReal (ρ * ‖g (circleMap c ρ θ)‖ ^ 2) :=
    lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hinner))
  refine le_trans ?_ hmono
  rw [lintegral_mul_const _ ENNReal.measurable_ofReal]
  have hint_r : (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal r) = ENNReal.ofReal (R ^ 2 / 2) := by
    have hint : IntegrableOn (fun r : ℝ => r) (Ioo 0 R) volume :=
      (continuousOn_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
      simp
    · exact (ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun r hr => (hr.1.le : (0 : ℝ) ≤ r))
  rw [hint_r, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (by ring_nf; rfl)

private lemma pi_mul_sq_mul_norm_sq_le_integral_ball {g : ℂ → ℂ} {c : ℂ} {R : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.ball c R))
    (hg_int : IntegrableOn (fun w => ‖g w‖ ^ 2) (Metric.ball c R) volume) :
    Real.pi * R ^ 2 * ‖g c‖ ^ 2 ≤ ∫ w in Metric.ball c R, ‖g w‖ ^ 2 := by
  suffices h_enn : ENNReal.ofReal (Real.pi * R ^ 2 * ‖g c‖ ^ 2) ≤
      ENNReal.ofReal (∫ w in Metric.ball c R, ‖g w‖ ^ 2) by
    exact (ENNReal.ofReal_le_ofReal_iff
      (setIntegral_nonneg measurableSet_ball fun _ _ => sq_nonneg _)).mp h_enn
  rw [ENNReal.ofReal_mul (by positivity),
    ofReal_integral_eq_lintegral_ofReal hg_int (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
  exact ofReal_pi_mul_sq_mul_norm_sq_le_lintegral_ball hR hg

private def polydiscCn {n : ℕ} (s : Fin n → ℝ) : Set (Cn n) :=
  {ξ : Cn n | ∀ j : Fin n, ‖ξ.ofLp j‖ < s j}

private lemma isOpen_polydiscCn {n : ℕ} (s : Fin n → ℝ) : IsOpen (polydiscCn s) := by
  have heq : polydiscCn s =
      ⋂ j : Fin n, (fun ξ : Cn n => ξ.ofLp j) ⁻¹' Metric.ball (0 : ℂ) (s j) := by
    ext ξ
    simp [polydiscCn]
  rw [heq]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_ball.preimage (PiLp.continuous_apply 2 (fun _ : Fin n => ℂ) j)

private lemma measurable_indicator_of_continuousOn_isOpen {X : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    {U : Set X} (hU : IsOpen U) {f : X → ℝ≥0∞} (hf : ContinuousOn f U) :
    Measurable (U.indicator f) := by
  rw [@BorelSpace.measurable_eq ℝ≥0∞ _ _ _, borel]
  refine measurable_generateFrom fun V (hV : IsOpen V) => ?_
  by_cases h0 : (0 : ℝ≥0∞) ∈ V
  · have hpre : (U.indicator f) ⁻¹' V = (U ∩ f ⁻¹' V) ∪ Uᶜ := by
      ext x
      by_cases hx : x ∈ U
      · simp [hx]
      · simp [hx, h0]
    rw [hpre]
    exact (hf.isOpen_inter_preimage hU hV).measurableSet.union hU.measurableSet.compl
  · have hpre : (U.indicator f) ⁻¹' V = U ∩ f ⁻¹' V := by
      ext x
      by_cases hx : x ∈ U
      · simp [hx]
      · simp [hx, h0]
    rw [hpre]
    exact (hf.isOpen_inter_preimage hU hV).measurableSet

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
    · apply PiLp.ext
      intro i
      simp [Fin.init]
    · simp
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply PiLp.ext
      intro i
      rfl
    · rfl
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · apply PiLp.ext
      intro i
      rfl
    · rfl
  norm_map' ξ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
    simp only [PiLp.norm_sq_eq_of_L2]
    exact (Fin.sum_univ_castSucc (fun j : Fin (m + 1) => ‖ξ.ofLp j‖ ^ 2)).symm

private noncomputable def splitCnReal (m : ℕ) : Cn (m + 1) ≃ₗᵢ[ℝ] WithLp 2 (Cn m × ℂ) :=
  { (splitCn m).toLinearEquiv.restrictScalars ℝ with
    norm_map' := (splitCn m).norm_map }

private noncomputable def embedInitCn (m : ℕ) : Cn m →ₗᵢ[ℂ] Cn (m + 1) where
  toFun y := WithLp.toLp 2 (Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) y.ofLp 0)
  map_add' x y := by
    apply PiLp.ext
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      simp
  map_smul' c x := by
    apply PiLp.ext
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro i
      simp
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
  refine Fin.lastCases ?_ ?_ j
  · simp [embedInitCn]
  · intro i
    simp [embedInitCn, ne_of_lt (Fin.castSucc_lt_last i)]

private lemma snocCnMeasEquiv_mem_polydiscCn {m : ℕ} {s : Fin (m + 1) → ℝ} {y : Cn m} {ζ : ℂ} :
    snocCnMeasEquiv m (y, ζ) ∈ polydiscCn s ↔
      y ∈ polydiscCn (Fin.init s) ∧ ζ ∈ Metric.ball (0 : ℂ) (s (Fin.last m)) := by
  change (∀ j : Fin (m + 1), ‖Fin.snoc (α := fun _ : Fin (m + 1) => ℂ) y.ofLp ζ j‖ < s j) ↔ _
  rw [Fin.forall_fin_succ', mem_ball_zero_iff]
  simp [polydiscCn, Fin.init]

private lemma ofReal_prod_pi_sq_mul_norm_sq_le_lintegral_polydiscCn :
    ∀ {n : ℕ} {s : Fin n → ℝ} (_hs : ∀ j : Fin n, 0 < s j) {g : Cn n → ℂ}
      (_hg : DifferentiableOn ℂ g (polydiscCn s)),
      ENNReal.ofReal (∏ j : Fin n, (Real.pi * (s j) ^ 2)) * ENNReal.ofReal (‖g 0‖ ^ 2) ≤
        ∫⁻ ξ in polydiscCn s, ENNReal.ofReal (‖g ξ‖ ^ 2)
  | 0, s, _, g, _ => by
      have huniv : polydiscCn s = Set.univ := by
        ext ξ
        simp [polydiscCn]
      rw [huniv, Finset.univ_eq_empty, Finset.prod_empty, ENNReal.ofReal_one, one_mul,
        Measure.restrict_univ, volume_cn0_eq_dirac, lintegral_dirac]
  | m + 1, s, hs, g, hg => by
      let U : Set (Cn (m + 1)) := polydiscCn s
      let U₁ : Set (Cn m) := polydiscCn (Fin.init s)
      let R : ℝ := s (Fin.last m)
      have hR : 0 < R := hs (Fin.last m)
      have hs_init : ∀ i : Fin m, 0 < Fin.init s i := fun i => hs i.castSucc
      have hU_open : IsOpen U := isOpen_polydiscCn s
      have hU₁_open : IsOpen U₁ := isOpen_polydiscCn (Fin.init s)
      let Φ : Cn (m + 1) → ℝ≥0∞ := U.indicator (fun ξ => ENNReal.ofReal (‖g ξ‖ ^ 2))
      have hΦ_meas : Measurable Φ :=
        measurable_indicator_of_continuousOn_isOpen hU_open
          (ENNReal.continuous_ofReal.comp_continuousOn'
            ((continuous_norm.pow 2).comp_continuousOn' hg.continuousOn))
      let e := snocCnMeasEquiv m
      have he_mp := measurePreserving_snocCnMeasEquiv m
      have hpull : (∫⁻ ξ in U, ENNReal.ofReal (‖g ξ‖ ^ 2)) =
          ∫⁻ y : Cn m, ∫⁻ ζ : ℂ, Φ (e (y, ζ)) := by
        rw [← lintegral_indicator hU_open.measurableSet,
          ← he_mp.lintegral_comp_emb e.measurableEmbedding Φ]
        exact lintegral_prod (fun p : Cn m × ℂ => Φ (snocCnMeasEquiv m p))
          (hΦ_meas.comp e.measurable).aemeasurable
      rw [hpull]
      refine le_trans ?_ (setLIntegral_le_lintegral U₁ (fun y : Cn m => ∫⁻ ζ : ℂ, Φ (e (y, ζ))))
      have hslice : ∀ y ∈ U₁,
          ENNReal.ofReal (Real.pi * R ^ 2) * ENNReal.ofReal (‖g (embedInitCn m y)‖ ^ 2) ≤
            ∫⁻ ζ : ℂ, Φ (e (y, ζ)) := by
        intro y hy
        have hind_eq : (fun ζ : ℂ => Φ (e (y, ζ))) =
            (Metric.ball (0 : ℂ) R).indicator
              (fun ζ => ENNReal.ofReal (‖g (e (y, ζ))‖ ^ 2)) := by
          ext ζ
          dsimp only [Φ]
          by_cases hζ : ζ ∈ Metric.ball (0 : ℂ) R
          · have hmem : e (y, ζ) ∈ U := snocCnMeasEquiv_mem_polydiscCn.mpr ⟨hy, hζ⟩
            rw [indicator_of_mem hmem, indicator_of_mem hζ]
          · have hmem : e (y, ζ) ∉ U := fun h => hζ (snocCnMeasEquiv_mem_polydiscCn.mp h).2
            rw [indicator_of_notMem hmem, indicator_of_notMem hζ]
        rw [hind_eq, lintegral_indicator measurableSet_ball]
        have hg_slice : DifferentiableOn ℂ (fun ζ : ℂ => g (e (y, ζ))) (Metric.ball 0 R) := by
          have haff : Differentiable ℂ (fun ζ : ℂ => e (y, ζ)) := by
            dsimp only [e]
            simp_rw [snocCnMeasEquiv_apply]
            exact (differentiable_const _).add
              (differentiable_id.smul_const (EuclideanSpace.single (Fin.last m) (1 : ℂ)))
          exact hg.comp haff.differentiableOn fun ζ hζ =>
            snocCnMeasEquiv_mem_polydiscCn.mpr ⟨hy, hζ⟩
        have h0_eq : e (y, 0) = embedInitCn m y := by simp [e, snocCnMeasEquiv_apply]
        simpa [h0_eq] using ofReal_pi_mul_sq_mul_norm_sq_le_lintegral_ball hR hg_slice
      have hmono : (∫⁻ y in U₁,
          ENNReal.ofReal (Real.pi * R ^ 2) * ENNReal.ofReal (‖g (embedInitCn m y)‖ ^ 2)) ≤
          ∫⁻ y in U₁, ∫⁻ ζ : ℂ, Φ (e (y, ζ)) :=
        lintegral_mono_ae
          ((ae_restrict_iff' hU₁_open.measurableSet).mpr (Filter.Eventually.of_forall hslice))
      refine le_trans ?_ hmono
      rw [lintegral_const_mul' (ENNReal.ofReal (Real.pi * R ^ 2)) _ ENNReal.ofReal_ne_top]
      have hg_init : DifferentiableOn ℂ (fun y : Cn m => g (embedInitCn m y)) U₁ := by
        refine hg.comp (embedInitCn m).toContinuousLinearMap.differentiable.differentiableOn
          fun y hy => ?_
        have h0 : e (y, 0) = embedInitCn m y := by simp [e, snocCnMeasEquiv_apply]
        rw [← h0]
        exact snocCnMeasEquiv_mem_polydiscCn.mpr ⟨hy, mem_ball_self hR⟩
      have hih := ofReal_prod_pi_sq_mul_norm_sq_le_lintegral_polydiscCn hs_init hg_init
      have hprod_split : (∏ j : Fin (m + 1), (Real.pi * (s j) ^ 2)) =
          (Real.pi * R ^ 2) * ∏ i : Fin m, (Real.pi * (Fin.init s i) ^ 2) := by
        rw [Fin.prod_univ_castSucc, mul_comm]
        rfl
      rw [hprod_split,
        ENNReal.ofReal_mul (by positivity : 0 ≤ Real.pi * R ^ 2), mul_assoc]
      gcongr
      simpa [map_zero] using hih

private lemma norm_sq_le_inv_prod_pi_sq_of_polydisc_subset {n : ℕ} {D : Set (Cn n)} {x : Cn n}
    {u : Fin n → Cn n} (hu : Orthonormal ℂ u) {s : Fin n → ℝ} (hs : ∀ j : Fin n, 0 < s j)
    (hsub : ∀ ξ : Fin n → ℂ, (∀ j : Fin n, ‖ξ j‖ < s j) →
      x + (∑ j : Fin n, ξ j • u j) ∈ D)
    {f : Cn n → ℂ} (hf_diff : DifferentiableOn ℂ f D)
    (hf_lp : MemLp f 2 (volume.restrict D)) (hf_int : (∫ y in D, ‖f y‖ ^ 2) ≤ 1) :
    ‖f x‖ ^ 2 ≤ (∏ j : Fin n, (Real.pi * (s j) ^ 2))⁻¹ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hxD : x ∈ D := by simpa using hsub Fin.elim0 (fun j => Fin.elim0 j)
    have huniv : D = Set.univ := by
      ext y
      simpa [Subsingleton.elim y x] using hxD
    rw [Finset.univ_eq_empty, Finset.prod_empty, inv_one]
    have hint_eq : (∫ y in D, ‖f y‖ ^ 2) = ‖f x‖ ^ 2 := by
      rw [huniv, Measure.restrict_univ, volume_cn0_eq_dirac, integral_dirac,
        Subsingleton.elim (0 : Cn 0) x]
    linarith
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    let bas := basisOfOrthonormalOfCardEqFinrank hu (by simp [Cn])
    let b : OrthonormalBasis (Fin n) ℂ (Cn n) :=
      bas.toOrthonormalBasis (by simpa [bas] using hu)
    have hb_coe : ∀ j : Fin n, (b j : Cn n) = u j := fun j => by simp [b, bas]
    let L : Cn n ≃ₗᵢ[ℂ] Cn n := b.repr.symm
    let L_real : Cn n ≃ₗᵢ[ℝ] Cn n :=
      { L.toLinearEquiv.restrictScalars ℝ with norm_map' := L.norm_map }
    have hL_apply : ∀ ξ : Cn n, L ξ = ∑ j : Fin n, (ξ.ofLp j) • u j := by
      intro ξ
      have hsum := (b.sum_repr (b.repr.symm ξ)).symm
      rw [b.repr.apply_symm_apply] at hsum
      simpa [L, hb_coe] using hsum
    let φ : Cn n → Cn n := fun ξ => x + L ξ
    have hφ_mp : MeasurePreserving φ volume volume :=
      (measurePreserving_add_left volume x).comp L_real.measurePreserving
    have hφ_emb : MeasurableEmbedding φ :=
      (L.toHomeomorph.trans (Homeomorph.addLeft x)).measurableEmbedding
    have hφ_diff : Differentiable ℂ φ :=
      (differentiable_const x).add L.differentiable
    have hφ_maps : MapsTo φ (polydiscCn s) D := by
      intro ξ hξ
      dsimp only [φ]
      rw [hL_apply]
      exact hsub (fun j => ξ.ofLp j) hξ
    let g : Cn n → ℂ := f ∘ φ
    have hg_diff : DifferentiableOn ℂ g (polydiscCn s) :=
      hf_diff.comp hφ_diff.differentiableOn hφ_maps
    have hmvi := ofReal_prod_pi_sq_mul_norm_sq_le_lintegral_polydiscCn hs hg_diff
    have hg0 : g 0 = f x := by simp [g, φ]
    rw [hg0] at hmvi
    have hU_open : IsOpen (polydiscCn s) := isOpen_polydiscCn s
    have hpush : (∫⁻ ξ in polydiscCn s, ENNReal.ofReal (‖g ξ‖ ^ 2)) ≤
        ∫⁻ y in D, ENNReal.ofReal (‖f y‖ ^ 2) := by
      let Ψ : Cn n → ℝ≥0∞ := (φ '' polydiscCn s).indicator (fun y => ENNReal.ofReal (‖f y‖ ^ 2))
      have himg_meas : MeasurableSet (φ '' polydiscCn s) :=
        hφ_emb.measurableSet_image.mpr hU_open.measurableSet
      have heq_pull : ((polydiscCn s).indicator (fun ξ => ENNReal.ofReal (‖g ξ‖ ^ 2))) =
          fun ξ => Ψ (φ ξ) := by
        ext ξ
        by_cases hξ : ξ ∈ polydiscCn s
        · have hφξ : φ ξ ∈ φ '' polydiscCn s := ⟨ξ, hξ, rfl⟩
          simp [Ψ, g, indicator_of_mem hξ, indicator_of_mem hφξ]
        · have hφξ : φ ξ ∉ φ '' polydiscCn s := by
            rintro ⟨ξ', hξ', heq⟩
            exact hξ (hφ_emb.injective heq ▸ hξ')
          simp [Ψ, indicator_of_notMem hξ, indicator_of_notMem hφξ]
      rw [← lintegral_indicator hU_open.measurableSet, heq_pull,
        hφ_mp.lintegral_comp_emb hφ_emb Ψ, lintegral_indicator himg_meas]
      exact lintegral_mono_set (image_subset_iff.mpr hφ_maps)
    have hf_sq_int : IntegrableOn (fun y => ‖f y‖ ^ 2) D volume := by
      simpa [IntegrableOn] using hf_lp.integrable_norm_pow (by decide)
    have hrhs : (∫⁻ y in D, ENNReal.ofReal (‖f y‖ ^ 2)) ≤ ENNReal.ofReal 1 := by
      rw [← ofReal_integral_eq_lintegral_ofReal hf_sq_int
        (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hf_int
    have hprod_pos : 0 < ∏ j : Fin n, (Real.pi * (s j) ^ 2) :=
      Finset.prod_pos fun j _ => mul_pos Real.pi_pos (sq_pos_of_pos (hs j))
    have htot := (hmvi.trans hpush).trans hrhs
    rw [← ENNReal.ofReal_mul hprod_pos.le] at htot
    have hreal : (∏ j : Fin n, (Real.pi * (s j) ^ 2)) * ‖f x‖ ^ 2 ≤ 1 :=
      (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp htot
    calc ‖f x‖ ^ 2
        = (∏ j : Fin n, (Real.pi * (s j) ^ 2))⁻¹ *
            ((∏ j : Fin n, (Real.pi * (s j) ^ 2)) * ‖f x‖ ^ 2) := by
          rw [inv_mul_cancel_left₀ hprod_pos.ne']
      _ ≤ (∏ j : Fin n, (Real.pi * (s j) ^ 2))⁻¹ * 1 :=
          mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hprod_pos.le)
      _ = (∏ j : Fin n, (Real.pi * (s j) ^ 2))⁻¹ := mul_one _

/-- **Polydisc mean-value upper bound for `bergmanKernelDiag`**: whenever the orthonormal polydisc
`{x + ∑_j ξ_j • u_j : ∀ j, ‖ξ_j‖ < s_j}` (`s_j > 0`) lies inside `D`, we have
`bergmanKernelDiag D x ≤ (∏_j (π s_j²))⁻¹`. -/
theorem bergmanKernelDiag_le_of_polydisc_subset {n : ℕ} {D : Set (Cn n)} {x : Cn n}
    {u : Fin n → Cn n} (hu : Orthonormal ℂ u) {s : Fin n → ℝ} (hs : ∀ j : Fin n, 0 < s j)
    (hsub : ∀ ξ : Fin n → ℂ, (∀ j : Fin n, ‖ξ j‖ < s j) →
      x + (∑ j : Fin n, ξ j • u j) ∈ D) :
    bergmanKernelDiag D x ≤ (∏ j : Fin n, (Real.pi * (s j) ^ 2))⁻¹ := by
  unfold bergmanKernelDiag
  refine csSup_le ⟨0, 0, differentiableOn_const 0, MemLp.zero, by simp, by simp⟩ ?_
  rintro _ ⟨f, hf_diff, hf_lp, hf_int, rfl⟩
  exact norm_sq_le_inv_prod_pi_sq_of_polydisc_subset hu hs hsub hf_diff hf_lp hf_int

end PolydiscMVI

/-! ## 2. Basic API for `bergmanKernelDiag`, `bergmanMetricSq`, `bergmanMetric`, `bergmanDist` -/

section BasicBergmanAPI

private noncomputable def stdCoordFrame (n : ℕ) : Fin n → Cn n :=
  fun j => EuclideanSpace.single j (1 : ℂ)

private lemma orthonormal_stdCoordFrame (n : ℕ) : Orthonormal ℂ (stdCoordFrame n) :=
  EuclideanSpace.orthonormal_single

private lemma polydisc_stdCoordFrame_subset_ball {n : ℕ} (hn : 1 ≤ n) (z : Cn n)
    {R : ℝ} (hR : 0 < R) {ξ : Fin n → ℂ} (hξ : ∀ j : Fin n, ‖ξ j‖ < R / Real.sqrt (n : ℝ)) :
    z + (∑ j : Fin n, ξ j • stdCoordFrame n j) ∈ Metric.ball z R := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  rw [mem_ball, dist_self_add_left]
  have heq : (∑ j : Fin n, ξ j • stdCoordFrame n j) = WithLp.toLp 2 ξ := by
    apply PiLp.ext
    intro k
    simp [stdCoordFrame, Pi.single_apply]
  rw [heq]
  have hsq_lt : ‖(WithLp.toLp 2 ξ : Cn n)‖ ^ 2 < R ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]
    calc ∑ j : Fin n, ‖ξ j‖ ^ 2
        < ∑ _j : Fin n, (R / Real.sqrt (n : ℝ)) ^ 2 := by
          refine Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j _ => ?_
          exact pow_lt_pow_left₀ (hξ j) (norm_nonneg _) two_ne_zero
      _ = (n : ℝ) * (R ^ 2 / (n : ℝ)) := by
          simp [div_pow, Real.sq_sqrt hn_pos.le]
      _ = R ^ 2 := mul_div_cancel₀ _ hn_pos.ne'
  exact lt_of_pow_lt_pow_left₀ 2 hR.le hsq_lt

/-- When `z ∉ D`, the defining set of `bergmanKernelDiag D z` is unbounded above. -/
lemma bergmanKernelDiag_not_bddAbove_of_notMem {n : ℕ} {D : Set (Cn n)} {z : Cn n}
    (hz : z ∉ D) :
    ¬ BddAbove {r : ℝ | ∃ f : Cn n → ℂ, DifferentiableOn ℂ f D ∧
      MemLp f 2 (volume.restrict D) ∧ (∫ x in D, ‖f x‖ ^ 2) ≤ 1 ∧ r = ‖f z‖ ^ 2} := by
  rw [not_bddAbove_iff]
  intro M
  set c : ℝ := max M 0 + 1
  have hc_pos : 0 < c := by dsimp [c]; linarith [le_max_right M 0]
  classical
  let f : Cn n → ℂ := fun w => if w = z then (c : ℂ) else 0
  have hf_eq_zero : EqOn f 0 D := by
    intro w hw
    have hwz : w ≠ z := fun h => hz (h ▸ hw)
    simp [f, hwz]
  have hf_ae : (0 : Cn n → ℂ) =ᵐ[volume.restrict D] f := by
    rw [Filter.EventuallyEq, ae_iff]
    have hsub : {w : Cn n | ¬ (0 : ℂ) = f w} ⊆ ({z} : Set (Cn n)) := by
      intro w hw
      rw [mem_singleton_iff]
      by_contra hwz
      exact hw (by simp [f, hwz])
    refine measure_mono_null hsub ?_
    rw [Measure.restrict_apply (measurableSet_singleton z)]
    have hempty : ({z} : Set (Cn n)) ∩ D = ∅ := by
      ext w
      simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false, not_and]
      rintro rfl
      exact hz
    simp [hempty]
  refine ⟨c ^ 2, ⟨f, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact (differentiableOn_const (0 : ℂ)).congr hf_eq_zero
  · exact (MemLp.zero : MemLp (0 : Cn n → ℂ) 2 (volume.restrict D)).ae_eq hf_ae
  · have hnorm_ae : (fun x : Cn n => ‖f x‖ ^ 2) =ᵐ[volume.restrict D] 0 := by
      filter_upwards [hf_ae.symm] with x hx
      simp [hx]
    rw [integral_congr_ae hnorm_ae]
    simp
  · simp [f, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
  · have hM_le : M ≤ max M 0 := le_max_left M 0
    have h0_le : 0 ≤ max M 0 := le_max_right M 0
    dsimp [c]
    nlinarith

lemma bergmanKernelDiag_eq_zero_of_notMem {n : ℕ} {D : Set (Cn n)} {z : Cn n} (hz : z ∉ D) :
    bergmanKernelDiag D z = 0 :=
  Real.sSup_of_not_bddAbove (bergmanKernelDiag_not_bddAbove_of_notMem hz)

lemma bergmanKernelDiag_nonneg {n : ℕ} (D : Set (Cn n)) (z : Cn n) :
    0 ≤ bergmanKernelDiag D z := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, _, rfl⟩
  exact sq_nonneg _

/-- On an open set `D ⊆ Cn n`, the defining set of `bergmanKernelDiag D z` is bounded above at
every `z ∈ D`. -/
lemma bergmanKernelDiag_bddAbove_of_isOpen {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    {z : Cn n} (hz : z ∈ D) :
    BddAbove {r : ℝ | ∃ f : Cn n → ℂ, DifferentiableOn ℂ f D ∧
      MemLp f 2 (volume.restrict D) ∧ (∫ x in D, ‖f x‖ ^ 2) ≤ 1 ∧ r = ‖f z‖ ^ 2} := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨1, ?_⟩
    rintro _ ⟨f, hf_diff, hf_lp, hf_int, rfl⟩
    simpa using norm_sq_le_inv_prod_pi_sq_of_polydisc_subset (s := Fin.elim0)
      (orthonormal_stdCoordFrame 0) (fun j => Fin.elim0 j) (fun _ _ => by simpa using hz)
      hf_diff hf_lp hf_int
  · obtain ⟨R, hR, hball⟩ := Metric.isOpen_iff.mp hD z hz
    have hs_pos : ∀ _j : Fin n, 0 < R / Real.sqrt (n : ℝ) := fun _ =>
      div_pos hR (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    refine ⟨(∏ _j : Fin n, (Real.pi * (R / Real.sqrt (n : ℝ)) ^ 2))⁻¹, ?_⟩
    rintro _ ⟨f, hf_diff, hf_lp, hf_int, rfl⟩
    exact norm_sq_le_inv_prod_pi_sq_of_polydisc_subset (orthonormal_stdCoordFrame n) hs_pos
      (fun ξ hξ => hball (polydisc_stdCoordFrame_subset_ball hn z hR hξ)) hf_diff hf_lp hf_int

/-- Polynomial boundary-distance upper bound `(15.1)` on any bounded open set `D ⊂ ℂⁿ` (`1 ≤ n`):
`bergmanKernelDiag D z ≤ (n / π)^n * (bdist D z)^(-2n)`. -/
theorem bergmanKernelDiag_le_const_mul_bdist_rpow {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D) :
    bergmanKernelDiag D z ≤ ((n : ℝ) / Real.pi) ^ n * (bdist D z) ^ (-2 * (n : ℝ)) := by
  have hbd_pos : 0 < bdist D z := bdist_pos_of_isBounded hn hD hb hz
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs_pos : ∀ _j : Fin n, 0 < bdist D z / Real.sqrt (n : ℝ) := fun _ =>
    div_pos hbd_pos (Real.sqrt_pos.mpr hn_pos)
  have hmvi := bergmanKernelDiag_le_of_polydisc_subset (D := D) (x := z)
    (orthonormal_stdCoordFrame n) hs_pos
    (fun ξ hξ => ball_bdist_subset hz (polydisc_stdCoordFrame_subset_ball hn z hbd_pos hξ))
  refine hmvi.trans_eq ?_
  have hterm : (Real.pi * (bdist D z / Real.sqrt (n : ℝ)) ^ 2)⁻¹ =
      ((n : ℝ) / Real.pi) * (bdist D z ^ 2)⁻¹ := by
    rw [div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [Real.pi_pos.ne', hbd_pos.ne', hn_pos.ne']
  rw [← Finset.prod_inv_distrib]
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  rw [inv_pow, ← pow_mul, ← Real.rpow_natCast (bdist D z) (2 * n), Nat.cast_mul, Nat.cast_ofNat,
    ← Real.rpow_neg hbd_pos.le, neg_mul]

/-- Domain anti-monotonicity of `bergmanKernelDiag`: if `D₁ ⊆ D₂`, `D₁` is open, and `z ∈ D₁`,
then `bergmanKernelDiag D₂ z ≤ bergmanKernelDiag D₁ z`. -/
theorem bergmanKernelDiag_mono {n : ℕ} {D₁ D₂ : Set (Cn n)} (hsub : D₁ ⊆ D₂)
    (hD₁ : IsOpen D₁) {z : Cn n} (hz : z ∈ D₁) :
    bergmanKernelDiag D₂ z ≤ bergmanKernelDiag D₁ z := by
  refine csSup_le ⟨0, 0, differentiableOn_const 0, MemLp.zero, by simp, by simp⟩ ?_
  rintro _ ⟨f, hf_diff, hf_lp, hf_int, rfl⟩
  have hf_int_D₂ : IntegrableOn (fun x => ‖f x‖ ^ 2) D₂ volume := by
    simpa [IntegrableOn] using hf_lp.integrable_norm_pow (by decide)
  have hf_int₁ : (∫ x in D₁, ‖f x‖ ^ 2) ≤ 1 :=
    (setIntegral_mono_set hf_int_D₂ (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)).trans hf_int
  exact le_csSup (bergmanKernelDiag_bddAbove_of_isOpen hD₁ hz)
    ⟨f, hf_diff.mono hsub, hf_lp.mono_measure (Measure.restrict_mono hsub le_rfl), hf_int₁, rfl⟩

/-- Constant-function lower bound `(volume.real D)⁻¹ ≤ bergmanKernelDiag D z` on any bounded open
set `D ⊆ Cn n` (`z ∈ D`). -/
theorem inv_measureReal_le_bergmanKernelDiag {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D) :
    (volume.real D)⁻¹ ≤ bergmanKernelDiag D z := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨R, hsubR⟩ := hb.subset_closedBall (0 : Cn n)
  have hvol_lt_top : volume D < ⊤ :=
    (measure_mono hsubR).trans_lt (isCompact_closedBall (0 : Cn n) R).measure_lt_top
  have hvol_pos : 0 < volume D := hD.measure_pos volume ⟨z, hz⟩
  have hreal_pos : 0 < volume.real D := ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  have : IsFiniteMeasure (volume.restrict D) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hvol_lt_top⟩
  let A : ℂ := ((1 / Real.sqrt (volume.real D) : ℝ) : ℂ)
  have hnormA : ‖A‖ ^ 2 = (volume.real D)⁻¹ := by
    have hsqrt_pos : 0 < Real.sqrt (volume.real D) := Real.sqrt_pos.mpr hreal_pos
    rw [show ‖A‖ = 1 / Real.sqrt (volume.real D) by
      simp [A, Complex.norm_real, abs_of_pos hsqrt_pos]]
    rw [div_pow, one_pow, Real.sq_sqrt hreal_pos.le, one_div]
  refine le_csSup (bergmanKernelDiag_bddAbove_of_isOpen hD hz)
    ⟨fun _ => A, differentiableOn_const A, memLp_const A, ?_, hnormA.symm⟩
  simp only [integral_const, smul_eq_mul, hnormA]
  rw [measureReal_def, Measure.restrict_apply_univ, ← measureReal_def,
    mul_inv_cancel₀ hreal_pos.ne']

/-- On any bounded open set `D ⊆ Cn n`, `0 < bergmanKernelDiag D z` at every `z ∈ D`. -/
theorem bergmanKernelDiag_pos {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D) :
    0 < bergmanKernelDiag D z := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨R, hsubR⟩ := hb.subset_closedBall (0 : Cn n)
  have hvol_lt_top : volume D < ⊤ :=
    (measure_mono hsubR).trans_lt (isCompact_closedBall (0 : Cn n) R).measure_lt_top
  have hvol_pos : 0 < volume D := hD.measure_pos volume ⟨z, hz⟩
  have hreal_pos : 0 < volume.real D := ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  exact (inv_pos.mpr hreal_pos).trans_le (inv_measureReal_le_bergmanKernelDiag hD hb hz)

lemma bergmanMetricSq_nonneg {n : ℕ} (D : Set (Cn n)) (z v : Cn n) :
    0 ≤ bergmanMetricSq D z v := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨_, _, _, _, _, rfl⟩
  exact div_nonneg (sq_nonneg _) (bergmanKernelDiag_nonneg D z)

@[simp]
lemma bergmanMetricSq_zero_right {n : ℕ} (D : Set (Cn n)) (z : Cn n) :
    bergmanMetricSq D z 0 = 0 := by
  refine le_antisymm ?_ (bergmanMetricSq_nonneg D z 0)
  have hne : {r : ℝ | ∃ f : Cn n → ℂ, DifferentiableOn ℂ f D ∧ MemLp f 2 (volume.restrict D) ∧
      (∫ x in D, ‖f x‖ ^ 2) ≤ 1 ∧ f z = 0 ∧
      r = ‖fderiv ℂ f z 0‖ ^ 2 / bergmanKernelDiag D z}.Nonempty :=
    ⟨0, 0, differentiableOn_const 0, MemLp.zero, by simp, rfl, by simp⟩
  refine csSup_le hne ?_
  rintro r ⟨_, _, _, _, _, rfl⟩
  simp

/-- On any open set `D ⊆ Cn n`, the defining set of `bergmanMetricSq D z v` is bounded above at
every `z ∈ D`. -/
lemma bergmanMetricSq_bddAbove_of_isOpen {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    {z : Cn n} (hz : z ∈ D) (v : Cn n) :
    BddAbove {r : ℝ | ∃ f : Cn n → ℂ, DifferentiableOn ℂ f D ∧
      MemLp f 2 (volume.restrict D) ∧ (∫ x in D, ‖f x‖ ^ 2) ≤ 1 ∧ f z = 0 ∧
      r = ‖fderiv ℂ f z v‖ ^ 2 / bergmanKernelDiag D z} := by
  rcases eq_or_ne v 0 with rfl | hv
  · refine ⟨0, ?_⟩
    rintro _ ⟨_, _, _, _, _, rfl⟩
    simp
  · rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact False.elim (hv (Subsingleton.elim v 0))
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD z hz
      let R : ℝ := ε / 2
      have hR : 0 < R := half_pos hε
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have hs_pos : ∀ _j : Fin n, 0 < R / Real.sqrt (n : ℝ) := fun _ =>
        div_pos hR (Real.sqrt_pos.mpr hn_pos)
      let M_sq : ℝ := (∏ _j : Fin n, (Real.pi * (R / Real.sqrt (n : ℝ)) ^ 2))⁻¹
      have hM_sq_nn : 0 ≤ M_sq :=
        inv_nonneg.mpr (Finset.prod_nonneg fun _ _ => by positivity)
      let M : ℝ := Real.sqrt M_sq
      refine ⟨((M / R) * ‖v‖) ^ 2 / bergmanKernelDiag D z, ?_⟩
      rintro _ ⟨f, hf_diff, hf_lp, hf_int, hfz, rfl⟩
      refine div_le_div_of_nonneg_right ?_ (bergmanKernelDiag_nonneg D z)
      have hball_sub : Metric.ball z R ⊆ D :=
        (Metric.ball_subset_ball (by dsimp [R]; linarith)).trans hball
      have hmaps : MapsTo f (Metric.ball z R) (Metric.closedBall (f z) M) := by
        intro w hw
        have hw_sub : Metric.ball w R ⊆ D := by
          intro y hy
          apply hball
          rw [mem_ball] at hw hy ⊢
          calc dist y z ≤ dist y w + dist w z := dist_triangle y w z
            _ < R + R := add_lt_add hy hw
            _ = ε := add_halves ε
        have hfw_sq : ‖f w‖ ^ 2 ≤ M_sq :=
          norm_sq_le_inv_prod_pi_sq_of_polydisc_subset (orthonormal_stdCoordFrame n) hs_pos
            (fun ξ hξ => hw_sub (polydisc_stdCoordFrame_subset_ball hn w hR hξ))
            hf_diff hf_lp hf_int
        have hfw : ‖f w‖ ≤ M :=
          (Real.le_sqrt (norm_nonneg _) hM_sq_nn).mpr hfw_sq
        simpa [hfz, dist_eq_norm] using hfw
      have hcauchy := cauchy_norm_fderiv_apply_le (hf_diff.mono hball_sub) hmaps hR v
      exact pow_le_pow_left₀ (norm_nonneg _) hcauchy 2

/-- Complex scalar homogeneity of `bergmanMetricSq` in `v`. -/
theorem bergmanMetricSq_smul {n : ℕ} (D : Set (Cn n)) (z : Cn n) (c : ℂ) (v : Cn n) :
    bergmanMetricSq D z (c • v) = ‖c‖ ^ 2 * bergmanMetricSq D z v := by
  unfold bergmanMetricSq
  let S : Set ℝ := {r : ℝ | ∃ f : Cn n → ℂ, DifferentiableOn ℂ f D ∧
    MemLp f 2 (volume.restrict D) ∧ (∫ x in D, ‖f x‖ ^ 2) ≤ 1 ∧ f z = 0 ∧
    r = ‖fderiv ℂ f z v‖ ^ 2 / bergmanKernelDiag D z}
  have hset : {r : ℝ | ∃ f : Cn n → ℂ, DifferentiableOn ℂ f D ∧
      MemLp f 2 (volume.restrict D) ∧ (∫ x in D, ‖f x‖ ^ 2) ≤ 1 ∧ f z = 0 ∧
      r = ‖fderiv ℂ f z (c • v)‖ ^ 2 / bergmanKernelDiag D z} = (‖c‖ ^ 2) • S := by
    ext r
    simp only [S, mem_smul_set, smul_eq_mul]
    constructor
    · rintro ⟨f, hf1, hf2, hf3, hf4, rfl⟩
      refine ⟨‖fderiv ℂ f z v‖ ^ 2 / bergmanKernelDiag D z, ⟨f, hf1, hf2, hf3, hf4, rfl⟩, ?_⟩
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, norm_mul, mul_pow, mul_div_assoc]
    · rintro ⟨_, ⟨f, hf1, hf2, hf3, hf4, rfl⟩, rfl⟩
      refine ⟨f, hf1, hf2, hf3, hf4, ?_⟩
      rw [ContinuousLinearMap.map_smul, smul_eq_mul, norm_mul, mul_pow, mul_div_assoc]
  rw [hset, Real.sSup_smul_of_nonneg (sq_nonneg ‖c‖)]
  rfl

lemma bergmanMetric_nonneg {n : ℕ} (D : Set (Cn n)) (z v : Cn n) :
    0 ≤ bergmanMetric D z v :=
  Real.sqrt_nonneg _

@[simp]
lemma bergmanMetric_zero_right {n : ℕ} (D : Set (Cn n)) (z : Cn n) :
    bergmanMetric D z 0 = 0 := by
  simp [bergmanMetric]

theorem bergmanMetric_smul {n : ℕ} (D : Set (Cn n)) (z : Cn n) (c : ℂ) (v : Cn n) :
    bergmanMetric D z (c • v) = ‖c‖ * bergmanMetric D z v := by
  rw [bergmanMetric, bergmanMetricSq_smul, Real.sqrt_mul (sq_nonneg ‖c‖),
    Real.sqrt_sq (norm_nonneg c), ← bergmanMetric]

theorem bergmanMetric_real_smul {n : ℕ} (D : Set (Cn n)) (z : Cn n) (c : ℝ) (v : Cn n) :
    bergmanMetric D z (c • v) = |c| * bergmanMetric D z v := by
  have hsmul : c • v = (c : ℂ) • v := by
    apply PiLp.ext
    intro i
    simp [Complex.real_smul]
  rw [hsmul, bergmanMetric_smul, Complex.norm_real, Real.norm_eq_abs]

@[simp]
theorem bergmanMetric_neg {n : ℕ} (D : Set (Cn n)) (z v : Cn n) :
    bergmanMetric D z (-v) = bergmanMetric D z v := by
  simpa using bergmanMetric_smul D z (-1 : ℂ) v

theorem bergmanDist_nonneg {n : ℕ} (D : Set (Cn n)) (x y : Cn n) :
    0 ≤ bergmanDist D x y :=
  integratedDist_nonneg D (bergmanMetric D) x y

theorem bergmanDist_self {n : ℕ} {D : Set (Cn n)} {x : Cn n} (hx : x ∈ D) :
    bergmanDist D x x = 0 :=
  integratedDist_self hx (by simp)

theorem bergmanDist_symm {n : ℕ} (D : Set (Cn n)) (x y : Cn n) :
    bergmanDist D x y = bergmanDist D y x :=
  integratedDist_symm (fun z _ v => bergmanMetric_neg D z v) x y

theorem bergmanDist_triangle {n : ℕ} {D : Set (Cn n)} {x y z : Cn n}
    (hxy : ∃ σ, IsAdmissibleCurve D x y σ ∧ gaugeLength (bergmanMetric D) σ ≠ ⊤)
    (hyz : ∃ σ, IsAdmissibleCurve D y z σ ∧ gaugeLength (bergmanMetric D) σ ≠ ⊤) :
    bergmanDist D x z ≤ bergmanDist D x y + bergmanDist D y z :=
  integratedDist_triangle
    (fun w _ v => by rw [bergmanMetric_real_smul, abs_of_pos zero_lt_two]) hxy hyz

lemma IsMinimalBasisAt.orthonormal {n : ℕ} {D : Set (Cn n)} {z : Cn n} {u : Fin n → Cn n}
    (hu : IsMinimalBasisAt D z u) : Orthonormal ℂ u :=
  hu.1

lemma IsMinimalBasisAt.monotone {n : ℕ} {D : Set (Cn n)} {z : Cn n} {u : Fin n → Cn n}
    (hu : IsMinimalBasisAt D z u) : Monotone (minimalBasisRadii D z u) :=
  hu.2.1

lemma IsMinimalBasisAt.le_dirRadius {n : ℕ} {D : Set (Cn n)} {z : Cn n} {u : Fin n → Cn n}
    (hu : IsMinimalBasisAt D z u) (j : Fin n) {w : Cn n} (hw : ‖w‖ = 1)
    (horth : ∀ i : Fin n, i < j → ⟪u i, w⟫_ℂ = 0) :
    minimalBasisRadii D z u j ≤ dirRadius D z w :=
  hu.2.2 j w hw horth

/-- Degenerate `n = 0` case of `Paper.lem_15_4`: on `Cn 0`, every `v : Cn 0` is `0`, so
smoothness of `log K_D`, the Levi-form identity, and the SBG bound hold unconditionally for any
`A : ℝ`. -/
theorem zimmer_sbg_holds_at_n_zero (A : ℝ) (_hA : 0 < A) (D : Set (Cn 0))
    (_hb : Bornology.IsBounded D) (_hc : IsCConvex D) :
    ContDiffOn ℝ (∞ : WithTop ℕ∞) (fun z => Real.log (bergmanKernelDiag D z)) D ∧
      (∀ z ∈ D, ∀ v : Cn 0,
        leviFormVec (fun w => Real.log (bergmanKernelDiag D w)) z v = bergmanMetricSq D z v) ∧
      (∀ z ∈ D, ∀ v : Cn 0,
        ‖dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v‖ ^ 2 ≤
          A * bergmanMetricSq D z v) := by
  refine ⟨?_, ?_, ?_⟩
  · have hconst : (fun z : Cn 0 => Real.log (bergmanKernelDiag D z)) =
        fun _ => Real.log (bergmanKernelDiag D 0) := by
      funext z
      rw [Subsingleton.elim z 0]
    rw [hconst]
    exact contDiffOn_const
  · intro z _ v
    rw [Subsingleton.elim v 0, bergmanMetricSq_zero_right]
    simp [leviFormVec]
  · intro z _ v
    rw [Subsingleton.elim v 0, bergmanMetricSq_zero_right]
    simp [dFormReal]

end BasicBergmanAPI

/-! ## 3. Minimal Orthonormal Bases (`(C1a)` + `(C1b)`) -/

section MinimalBasis

/-- On any bounded open set `D ⊂ ℂⁿ` (`1 ≤ n`, `z ∈ D`), `dirRadius D z` is lower semicontinuous
on the unit sphere `sphere 0 1` (requiring no convexity hypothesis). -/
lemma lowerSemicontinuousOn_dirRadius {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D) :
    LowerSemicontinuousOn (dirRadius D z) (sphere (0 : Cn n) 1) := by
  intro w hw y hy
  have hw_norm : ‖w‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hw
  have hfr_ne : (frontier D).Nonempty := frontier_nonempty_of_bounded_nonempty hn hb ⟨z, hz⟩
  obtain ⟨ε₀, hε₀, hball₀⟩ := Metric.isOpen_iff.mp hD z hz
  set S : Set ℝ := {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖w‖ : ℂ)) • w ∈ D}
  have hS_ne : S.Nonempty := by
    refine ⟨ε₀, hε₀, fun ζ hζ => hball₀ ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div, hw_norm,
      Complex.ofReal_one, norm_one, div_one, mul_one]
    exact hζ
  have hS_bdd : BddAbove S := by
    refine ⟨Metric.diam D + 1, fun r hr => ?_⟩
    by_contra! hgt
    have hs_pos : 0 < Metric.diam D + 1 / 2 := by linarith [Metric.diam_nonneg (s := D)]
    have hζ : ‖((Metric.diam D + 1 / 2 : ℝ) : ℂ)‖ < r := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      linarith
    have hw_in := hr.2 _ hζ
    have hd := Metric.dist_le_diam_of_mem hb hz hw_in
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_div, hw_norm,
      Complex.ofReal_one, norm_one, div_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le] at hd
    linarith
  have hr_pos : 0 < dirRadius D z w := hε₀.trans_le (le_csSup hS_bdd (by
    refine ⟨hε₀, fun ζ hζ => hball₀ ?_⟩
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div, hw_norm,
      Complex.ofReal_one, norm_one, div_one, mul_one]
    exact hζ))
  have hy' : max y 0 < dirRadius D z w := max_lt hy hr_pos
  obtain ⟨r₁, ⟨_, hr₁_in⟩, hy_lt_r₁⟩ := exists_lt_of_lt_csSup hS_ne hy'
  set r₂ : ℝ := (max y 0 + r₁) / 2
  have hr₂_pos : 0 < r₂ := by dsimp [r₂]; linarith [le_max_right y 0]
  have hy_lt_r₂ : y < r₂ := by dsimp [r₂]; linarith [le_max_left y 0]
  have hr₂_lt_r₁ : r₂ < r₁ := by dsimp [r₂]; linarith
  have hcont_g : Continuous (fun ζ : ℂ => bdist D (z + ζ • w)) :=
    (Metric.continuous_infDist_pt (frontier D)).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  obtain ⟨ζ₀, hζ₀_mem, hζ₀_min⟩ :=
    (isCompact_closedBall (0 : ℂ) r₂).exists_isMinOn
      ⟨0, mem_closedBall_self hr₂_pos.le⟩ hcont_g.continuousOn
  set δ : ℝ := bdist D (z + ζ₀ • w)
  have hζ₀_in : z + ζ₀ • w ∈ D := by
    have hlt : ‖ζ₀‖ < r₁ := (mem_closedBall_zero_iff.mp hζ₀_mem).trans_lt hr₂_lt_r₁
    have h := hr₁_in ζ₀ hlt
    rwa [hw_norm, Complex.ofReal_one, div_one] at h
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    unfold bdist
    exact (isClosed_frontier.notMem_iff_infDist_pos hfr_ne).mp fun hfr =>
      hfr.2 (hD.interior_eq.symm ▸ hζ₀_in)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨δ / (r₂ + 1), div_pos hδ_pos (by positivity), fun w' hw'_dist hw'_sp => ?_⟩
  have hw'_norm : ‖w'‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hw'_sp
  have hbdd' : BddAbove {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖w'‖ : ℂ)) • w' ∈ D} := by
    refine ⟨Metric.diam D + 1, fun r hr => ?_⟩
    by_contra! hgt
    have hs_pos : 0 < Metric.diam D + 1 / 2 := by linarith [Metric.diam_nonneg (s := D)]
    have hζ : ‖((Metric.diam D + 1 / 2 : ℝ) : ℂ)‖ < r := by
      rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
      linarith
    have hw_in := hr.2 _ hζ
    have hd := Metric.dist_le_diam_of_mem hb hz hw_in
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_div, hw'_norm,
      Complex.ofReal_one, norm_one, div_one, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs_pos.le] at hd
    linarith
  refine hy_lt_r₂.trans_le (le_csSup hbdd' ⟨hr₂_pos, fun ζ hζ => ?_⟩)
  rw [hw'_norm, Complex.ofReal_one, div_one]
  have hζ_cb : ζ ∈ closedBall (0 : ℂ) r₂ := mem_closedBall_zero_iff.mpr hζ.le
  have hζw_in : z + ζ • w ∈ D := by
    have h := hr₁_in ζ (hζ.trans hr₂_lt_r₁)
    rwa [hw_norm, Complex.ofReal_one, div_one] at h
  have hδ_le : δ ≤ bdist D (z + ζ • w) := hζ₀_min hζ_cb
  apply ball_bdist_subset hζw_in
  rw [mem_ball, dist_eq_norm]
  have hdiff : (z + ζ • w') - (z + ζ • w) = ζ • (w' - w) := by
    rw [smul_sub]
    abel
  rw [hdiff, norm_smul]
  rw [dist_eq_norm] at hw'_dist
  have hmul : ‖ζ‖ * ‖w' - w‖ < r₂ * (δ / (r₂ + 1)) := by
    nlinarith [norm_nonneg ζ, norm_nonneg (w' - w)]
  have hfrac : r₂ * (δ / (r₂ + 1)) < δ := by
    rw [← mul_div_assoc, div_lt_iff₀ (by positivity)]
    linarith
  linarith

/-- Unconditional existence of a minimal orthonormal basis at `z ∈ D` on **every** bounded open set
`D ⊂ ℂⁿ`. -/
theorem exists_isMinimalBasisAt {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D) :
    ∃ u : Fin n → Cn n, IsMinimalBasisAt D z u := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨Fin.elim0, ?_, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
    exact ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
  · suffices h_ind : ∀ m : ℕ, m ≤ n → ∃ u : Fin m → Cn n,
        Orthonormal ℂ u ∧
        ∀ (j : Fin m) (w : Cn n), ‖w‖ = 1 → (∀ i : Fin m, i < j → ⟪u i, w⟫_ℂ = 0) →
          dirRadius D z (u j) ≤ dirRadius D z w by
      obtain ⟨u, hu_ortho, hu_min⟩ := h_ind n le_rfl
      refine ⟨u, hu_ortho, ?_, hu_min⟩
      intro j₁ j₂ hj
      rcases eq_or_lt_of_le hj with rfl | hlt
      · exact le_rfl
      · exact hu_min j₁ (u j₂) (hu_ortho.1 j₂) fun i hi =>
          hu_ortho.2 (ne_of_lt (hi.trans hlt))
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨Fin.elim0, ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩, fun j => Fin.elim0 j⟩
    | succ m ih =>
      intro hm
      obtain ⟨u, hu_ortho, hu_min⟩ := ih (Nat.le_of_succ_le hm)
      set S : Submodule ℂ (Cn n) := Submodule.span ℂ (Set.range u)
      set V : Submodule ℂ (Cn n) := Sᗮ
      have hfin_S : Module.finrank ℂ S = m := by
        simpa using finrank_span_eq_card hu_ortho.linearIndependent
      have hfin_Cn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
      have hfin_sum := S.finrank_add_finrank_orthogonal
      rw [hfin_S, hfin_Cn] at hfin_sum
      have hfin_V : 0 < Module.finrank ℂ V := by dsimp [V]; omega
      have : Nontrivial V := Module.nontrivial_of_finrank_pos hfin_V
      obtain ⟨v_sub, hv_sub_ne⟩ := exists_ne (0 : V)
      have hv_ne : (v_sub : Cn n) ≠ 0 := fun h => hv_sub_ne (Subtype.ext h)
      set v₁ : Cn n := ((‖(v_sub : Cn n)‖⁻¹ : ℝ) : ℂ) • (v_sub : Cn n)
      have hv₁_norm : ‖v₁‖ = 1 := by
        rw [norm_smul, Complex.norm_real, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv_ne)]
      have hv₁_V : v₁ ∈ V := V.smul_mem _ v_sub.2
      set K : Set (Cn n) := (V : Set (Cn n)) ∩ sphere (0 : Cn n) 1
      have hK_ne : K.Nonempty := ⟨v₁, hv₁_V, by simpa using hv₁_norm⟩
      have hK_comp : IsCompact K :=
        (isCompact_sphere (0 : Cn n) 1).inter_left V.closed_of_finiteDimensional
      have hlsc : LowerSemicontinuousOn (dirRadius D z) K :=
        (lowerSemicontinuousOn_dirRadius hn hD hb hz).mono inter_subset_right
      obtain ⟨v₀, ⟨hv₀_V, hv₀_sp⟩, hv₀_min⟩ := hlsc.exists_isMinOn hK_ne hK_comp
      have hv₀_norm : ‖v₀‖ = 1 := by simpa using mem_sphere_zero_iff_norm.mp hv₀_sp
      have hv₀_orth : ∀ i : Fin m, ⟪u i, v₀⟫_ℂ = 0 := by
        intro i
        exact (S.mem_orthogonal v₀).mp hv₀_V (u i) (Submodule.subset_span ⟨i, rfl⟩)
      let u' : Fin (m + 1) → Cn n := Fin.snoc u v₀
      refine ⟨u', ?_, ?_⟩
      · refine ⟨?_, ?_⟩
        · intro i
          refine Fin.lastCases ?_ ?_ i
          · simpa [u'] using hv₀_norm
          · intro k
            simpa [u'] using hu_ortho.1 k
        · intro i j hij
          revert hij
          refine Fin.lastCases ?_ ?_ i
          · refine Fin.lastCases ?_ ?_ j
            · intro hij
              exact absurd rfl hij
            · intro k _
              simpa [u', inner_conj_symm] using congr_arg star (hv₀_orth k)
          · intro k
            refine Fin.lastCases ?_ ?_ j
            · intro _
              simpa [u'] using hv₀_orth k
            · intro l hkl
              have hne : k ≠ l := fun h => hkl (by subst h; rfl)
              simpa [u'] using hu_ortho.2 hne
      · intro j w hw_norm hw_orth
        revert hw_orth
        refine Fin.lastCases ?_ ?_ j
        · intro hw_orth
          simp only [u', Fin.snoc_last]
          have hw_V : w ∈ V := by
            rw [Submodule.mem_orthogonal]
            intro x hx
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
            · rintro _ ⟨i, rfl⟩
              simpa [u'] using hw_orth i.castSucc (Fin.castSucc_lt_last i)
            · simp
            · intro a b _ _ ha hb
              rw [inner_add_left, ha, hb, add_zero]
            · intro c a _ ha
              rw [inner_smul_left, ha, mul_zero]
          exact hv₀_min ⟨hw_V, by simpa using hw_norm⟩
        · intro k hw_orth
          simp only [u', Fin.snoc_castSucc]
          refine hu_min k w hw_norm fun i hi => ?_
          simpa [u'] using hw_orth i.castSucc (Fin.castSucc_lt_castSucc_iff.mpr hi)

/-- For *every* minimal basis `u` at `z ∈ D` (`1 ≤ n`, `D` bounded open), the first minimal radius
equals `bdist D z` (`τ₀(z) = δ_D(z)`). -/
theorem minimalBasis_first_radius_eq_bdist {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D)
    {u : Fin n → Cn n} (hu : IsMinimalBasisAt D z u) :
    minimalBasisRadii D z u ⟨0, hn⟩ = bdist D z := by
  have hfr_ne : (frontier D).Nonempty := frontier_nonempty_of_bounded_nonempty hn hb ⟨z, hz⟩
  obtain ⟨p, hp_fr, hp_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne z
  have hbd_pos : 0 < bdist D z := bdist_pos_of_isBounded hn hD hb hz
  have hpz_norm : ‖p - z‖ = bdist D z := by
    rw [bdist, hp_dist, dist_comm, dist_eq_norm]
  have h_le : bdist D z ≤ minimalBasisRadii D z u ⟨0, hn⟩ := by
    unfold minimalBasisRadii dirRadius
    have hbdd : BddAbove {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r →
        z + (ζ / (‖u ⟨0, hn⟩‖ : ℂ)) • u ⟨0, hn⟩ ∈ D} := by
      refine ⟨Metric.diam D + 1, fun r hr => ?_⟩
      by_contra! hgt
      have hs_pos : 0 < Metric.diam D + 1 / 2 := by linarith [Metric.diam_nonneg (s := D)]
      have hζ : ‖((Metric.diam D + 1 / 2 : ℝ) : ℂ)‖ < r := by
        rw [Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
        linarith
      have hw_in := hr.2 _ hζ
      have hd := Metric.dist_le_diam_of_mem hb hz hw_in
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_div, hu.1.1 ⟨0, hn⟩,
        Complex.ofReal_one, norm_one, div_one, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs_pos.le] at hd
      linarith
    refine le_csSup hbdd ⟨hbd_pos, fun ζ hζ => ?_⟩
    rw [hu.1.1 ⟨0, hn⟩, Complex.ofReal_one, div_one]
    apply ball_bdist_subset hz
    rw [mem_ball, dist_self_add_left, norm_smul, hu.1.1 ⟨0, hn⟩, mul_one]
    exact hζ
  have h_ge : minimalBasisRadii D z u ⟨0, hn⟩ ≤ bdist D z := by
    set w : Cn n := ((bdist D z)⁻¹ : ℂ) • (p - z)
    have hw_norm : ‖w‖ = 1 := by
      simp [w, norm_smul, hpz_norm, abs_of_pos hbd_pos, inv_mul_cancel₀ hbd_pos.ne']
    have hmin := hu.2.2 ⟨0, hn⟩ w hw_norm (fun i hi => by simp [Fin.lt_def] at hi)
    refine hmin.trans ?_
    unfold dirRadius
    have hne_w : {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖w‖ : ℂ)) • w ∈ D}.Nonempty := by
      refine ⟨bdist D z / 2, by positivity, fun ζ hζ => ?_⟩
      rw [hw_norm, Complex.ofReal_one, div_one]
      apply ball_bdist_subset hz
      rw [mem_ball, dist_self_add_left, norm_smul, hw_norm, mul_one]
      linarith
    refine csSup_le hne_w ?_
    rintro r ⟨_, hmem⟩
    by_contra! hgt
    have hz_in := hmem (bdist D z : ℂ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg hbd_pos.le]
      exact hgt)
    rw [hw_norm, Complex.ofReal_one, div_one] at hz_in
    have hne_c : (bdist D z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hbd_pos.ne'
    have hp_eq : z + (bdist D z : ℂ) • w = p := by
      simp [w, smul_smul, mul_inv_cancel₀ hne_c]
    rw [hp_eq] at hz_in
    exact hp_fr.2 (hD.interior_eq.symm ▸ hz_in)
  exact le_antisymm h_ge h_le

/-- Every minimal-basis radius `minimalBasisRadii D z u j` is strictly positive on a bounded open
set `D ⊂ ℂⁿ` (`1 ≤ n`, `z ∈ D`). -/
lemma minimalBasisRadii_pos {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D)
    {u : Fin n → Cn n} (hu : IsMinimalBasisAt D z u) (j : Fin n) :
    0 < minimalBasisRadii D z u j := by
  have hbd_pos : 0 < bdist D z := bdist_pos_of_isBounded hn hD hb hz
  have h0_eq := minimalBasis_first_radius_eq_bdist hn hD hb hz hu
  have h0_le : (⟨0, hn⟩ : Fin n) ≤ j := Fin.le_def.mpr (Nat.zero_le j.1)
  exact hbd_pos.trans_le (h0_eq ▸ hu.2.1 h0_le)

end MinimalBasis

/-! ## 4. Diamond Inclusion (`(C2)`), Hahn's Inequality, & Directional-Radius Bounds (`(C5)`) -/

section DiamondHahnDirRadius

/-- `(C2)` Diamond inclusion `(15.5)` holds for any unit frame `u` from `dirSupportGauge` norm
properties (`Paper.lem_2_1`), with zero Bergman dependence. -/
theorem diamond_inclusion_of_support_norm {n : ℕ} {D : Set (Cn n)}
    (hD : IsOpen D) {z : Cn n} (hz : z ∈ D)
    (hsub : ∀ u v : Cn n,
      dirSupportGauge D z (u + v) ≤ dirSupportGauge D z u + dirSupportGauge D z v)
    (hhom : ∀ (a : ℂ) (v : Cn n), dirSupportGauge D z (a • v) = ‖a‖ * dirSupportGauge D z v)
    {u : Fin n → Cn n} (hu : ∀ j : Fin n, ‖u j‖ = 1)
    {w : Fin n → ℂ} (hw : (∑ j : Fin n, ‖w j‖ / dirRadius D z (u j)) < 1) :
    z + (∑ j : Fin n, w j • u j) ∈ D := by
  set v : Cn n := ∑ j : Fin n, w j • u j
  by_cases hv : v = 0
  · simp [hv, hz]
  · have hsum_le : dirSupportGauge D z v ≤ ∑ j : Fin n, ‖w j‖ / dirRadius D z (u j) := by
      have hfin : ∀ s : Finset (Fin n),
          dirSupportGauge D z (∑ j ∈ s, w j • u j) ≤
            ∑ j ∈ s, ‖w j‖ / dirRadius D z (u j) := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [dirSupportGauge]
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha]
          refine (hsub _ _).trans ?_
          rw [hhom]
          unfold dirSupportGauge at *
          rw [hu a, div_eq_mul_inv (1 : ℝ), one_mul, div_eq_mul_inv ‖w a‖]
          linarith
      exact hfin Finset.univ
    have hlt1 : dirSupportGauge D z v < 1 := hsum_le.trans_lt hw
    unfold dirSupportGauge at hlt1
    by_cases hbdd : BddAbove {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ D}
    · obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD z hz
      have hε_mem : ε ∈ {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ D} := by
        refine ⟨hε, fun ζ hζ => hball ?_⟩
        rw [mem_ball, dist_self_add_left, norm_smul, norm_div, Complex.norm_real,
          Real.norm_of_nonneg (norm_nonneg v), div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hv)]
        exact hζ
      have hr_pos : 0 < dirRadius D z v := lt_of_lt_of_le hε (le_csSup hbdd hε_mem)
      have hv_lt : ‖v‖ < dirRadius D z v := (div_lt_one hr_pos).mp hlt1
      obtain ⟨r, ⟨_, hr_in⟩, hvr⟩ := exists_lt_of_lt_csSup ⟨ε, hε_mem⟩ hv_lt
      have h_app := hr_in (‖v‖ : ℂ) (by simpa [Real.norm_of_nonneg (norm_nonneg v)] using hvr)
      rwa [div_self (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)), one_smul] at h_app
    · rw [not_bddAbove_iff] at hbdd
      obtain ⟨r, ⟨_, hr_in⟩, hvr⟩ := hbdd ‖v‖
      have h_app := hr_in (‖v‖ : ℂ) (by simpa [Real.norm_of_nonneg (norm_nonneg v)] using hvr)
      rwa [div_self (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)), one_smul] at h_app

/-- Specialization of `diamond_inclusion_of_support_norm` to `IsMinimalBasisAt D z u`. -/
theorem diamond_inclusion_minimalBasis_of_support_norm {n : ℕ} {D : Set (Cn n)}
    (hD : IsOpen D) {z : Cn n} (hz : z ∈ D)
    (hsub : ∀ u v : Cn n,
      dirSupportGauge D z (u + v) ≤ dirSupportGauge D z u + dirSupportGauge D z v)
    (hhom : ∀ (a : ℂ) (v : Cn n), dirSupportGauge D z (a • v) = ‖a‖ * dirSupportGauge D z v)
    {u : Fin n → Cn n} (hu : IsMinimalBasisAt D z u)
    {w : Fin n → ℂ} (hw : (∑ j : Fin n, ‖w j‖ / minimalBasisRadii D z u j) < 1) :
    z + (∑ j : Fin n, w j • u j) ∈ D :=
  diamond_inclusion_of_support_norm hD hz hsub hhom hu.1.1 hw

/-- **Hahn's inequality** (`caratheodoryReiffen D z v ≤ bergmanMetric D z v`, Hahn 1978),
parameterized by `0 < bergmanKernelDiag D z` and `BddAbove` for `bergmanMetricSq D z v`. -/
theorem caratheodoryReiffen_le_bergmanMetric_of_pos_bdd {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    {z : Cn n} (hz : z ∈ D) (hK_pos : 0 < bergmanKernelDiag D z) (v : Cn n)
    (hβ_bdd : BddAbove {r : ℝ | ∃ f : Cn n → ℂ, DifferentiableOn ℂ f D ∧
      MemLp f 2 (volume.restrict D) ∧ (∫ x in D, ‖f x‖ ^ 2) ≤ 1 ∧ f z = 0 ∧
      r = ‖fderiv ℂ f z v‖ ^ 2 / bergmanKernelDiag D z}) :
    caratheodoryReiffen D z v ≤ bergmanMetric D z v := by
  have hK_ne : {r : ℝ | ∃ h : Cn n → ℂ, DifferentiableOn ℂ h D ∧ MemLp h 2 (volume.restrict D) ∧
      (∫ x in D, ‖h x‖ ^ 2) ≤ 1 ∧ r = ‖h z‖ ^ 2}.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty] at h_empty
    unfold bergmanKernelDiag at hK_pos
    rw [h_empty, Real.sSup_empty] at hK_pos
    exact lt_irrefl 0 hK_pos
  have hc_ne : {r : ℝ | ∃ g : Cn n → ℂ,
      DifferentiableOn ℂ g D ∧ MapsTo g D (ball 0 1) ∧
      g z = 0 ∧ r = ‖fderiv ℂ g z v‖}.Nonempty :=
    ⟨0, fun _ => 0, differentiableOn_const 0, fun _ _ => mem_ball_self zero_lt_one, rfl, by simp⟩
  refine csSup_le hc_ne ?_
  rintro r ⟨g, hg_diff, hg_maps, hgz, rfl⟩
  rw [bergmanMetric, Real.le_sqrt (norm_nonneg _) (bergmanMetricSq_nonneg D z v)]
  suffices hmul : ‖fderiv ℂ g z v‖ ^ 2 * bergmanKernelDiag D z ≤
      bergmanMetricSq D z v * bergmanKernelDiag D z by
    exact le_of_mul_le_mul_right hmul hK_pos
  by_cases hgv : ‖fderiv ℂ g z v‖ = 0
  · rw [hgv]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul]
    exact mul_nonneg (bergmanMetricSq_nonneg D z v) hK_pos.le
  · have hgv_sq_pos : 0 < ‖fderiv ℂ g z v‖ ^ 2 := sq_pos_of_ne_zero hgv
    rw [mul_comm (‖fderiv ℂ g z v‖ ^ 2), ← le_div_iff₀ hgv_sq_pos]
    refine csSup_le hK_ne ?_
    rintro _ ⟨h, hh_diff, hh_lp, hh_int, rfl⟩
    rw [le_div_iff₀ hgv_sq_pos, mul_comm (‖h z‖ ^ 2)]
    rw [← div_le_iff₀ hK_pos]
    let f : Cn n → ℂ := fun w => g w * h w
    have hf_diff : DifferentiableOn ℂ f D := hg_diff.mul hh_diff
    have hg_le_one : ∀ w ∈ D, ‖g w‖ ≤ 1 := fun w hw => (mem_ball_zero_iff.mp (hg_maps hw)).le
    have hg_bdd_ae : ∀ᵐ w ∂(volume.restrict D), ‖g w‖ ≤ 1 :=
      (ae_restrict_iff' hD.measurableSet).mpr (Filter.Eventually.of_forall hg_le_one)
    have hf_aesm : AEStronglyMeasurable f (volume.restrict D) :=
      hf_diff.continuousOn.aestronglyMeasurable hD.measurableSet
    have hh_sq_int : Integrable (fun w => ‖h w‖ ^ 2) (volume.restrict D) :=
      hh_lp.integrable_norm_pow (by decide)
    have hle_pt : ∀ᵐ w ∂(volume.restrict D), ‖f w‖ ^ 2 ≤ ‖h w‖ ^ 2 := by
      filter_upwards [hg_bdd_ae] with w hw
      dsimp [f]
      rw [norm_mul, mul_pow]
      have h1 : ‖g w‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg (g w)]
      nlinarith [sq_nonneg ‖h w‖]
    have hf_sq_int : Integrable (fun w => ‖f w‖ ^ 2) (volume.restrict D) := by
      refine hh_sq_int.mono' (hf_aesm.norm.pow 2) ?_
      filter_upwards [hle_pt] with w hw
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact hw
    have hf_lp : MemLp f 2 (volume.restrict D) :=
      (memLp_two_iff_integrable_sq_norm hf_aesm).mpr hf_sq_int
    have hf_int : (∫ w in D, ‖f w‖ ^ 2) ≤ 1 :=
      (integral_mono_ae hf_sq_int hh_sq_int hle_pt).trans hh_int
    have hfz : f z = 0 := by simp [f, hgz]
    have hg_at : DifferentiableAt ℂ g z := hg_diff.differentiableAt (hD.mem_nhds hz)
    have hh_at : DifferentiableAt ℂ h z := hh_diff.differentiableAt (hD.mem_nhds hz)
    have hf_fderiv : fderiv ℂ f z v = fderiv ℂ g z v * h z := by
      have hf_has : HasFDerivAt f (g z • fderiv ℂ h z + h z • fderiv ℂ g z) z :=
        hg_at.hasFDerivAt.mul hh_at.hasFDerivAt
      rw [hf_has.fderiv]
      simp [hgz, mul_comm]
    have hf_val : ‖fderiv ℂ g z v‖ ^ 2 * ‖h z‖ ^ 2 / bergmanKernelDiag D z =
        ‖fderiv ℂ f z v‖ ^ 2 / bergmanKernelDiag D z := by
      rw [hf_fderiv, norm_mul, mul_pow]
    rw [hf_val]
    exact le_csSup hβ_bdd ⟨f, hf_diff, hf_lp, hf_int, hfz, rfl⟩

/-- Unconditional **Hahn's inequality** (`γ_D(z; v) ≤ β_D(z; v)`) on any bounded open set
`D ⊂ ℂⁿ` (`z ∈ D`). -/
theorem caratheodoryReiffen_le_bergmanMetric {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {z : Cn n} (hz : z ∈ D) (v : Cn n) :
    caratheodoryReiffen D z v ≤ bergmanMetric D z v :=
  caratheodoryReiffen_le_bergmanMetric_of_pos_bdd hD hz
    (bergmanKernelDiag_pos hD hb hz) v (bergmanMetricSq_bddAbove_of_isOpen hD hz v)

/-- On any bounded open set `D ⊂ ℂⁿ` (`1 ≤ n`, `z ∈ D`) and unit direction `u_vec`, the boundary of
the maximal disc `z + ℂ • u_vec` meets `frontier D` at radius `dirRadius D z u_vec`. -/
private lemma exists_frontier_dirRadius {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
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
          congr 1
          push_cast
          ring
        have h1_nn : 0 ≤ 1 - τ / ‖ζ‖ := sub_nonneg.mpr ((div_le_one hζ_pos).mpr hgt_τ.le)
        rw [hdiff, norm_smul, hu_norm, mul_one, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg h1_nn]
        have hcalc : (1 - τ / ‖ζ‖) * ‖ζ‖ = ‖ζ‖ - τ := by
          field_simp [hζ_pos.ne']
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
    let s : ℝ := 1 - ε / (2 * τ)
    have hs_pos : 0 < s := hsmall
    have hs_lt : s < 1 := by dsimp [s]; linarith [div_pos hε (by positivity : 0 < 2 * τ)]
    have hsζ_lt : ‖(s : ℂ) * ζ‖ < τ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le, hζ_norm]
      nlinarith
    refine ⟨z + ((s : ℂ) * ζ) • u_vec, h_open_disc _ hsζ_lt, ?_⟩
    rw [dist_eq_norm]
    have hsub : (z + ζ • u_vec) - (z + ((s : ℂ) * ζ) • u_vec) =
        (((1 - s : ℝ) : ℂ) * ζ) • u_vec := by
      rw [add_sub_add_left_eq_sub, ← sub_smul]
      congr 1
      push_cast
      ring
    rw [hsub, norm_smul, hu_norm, mul_one, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by linarith), hζ_norm]
    have heq : (1 - s) * τ = ε / 2 := by
      dsimp [s]
      field_simp [hτ_pos.ne']
      ring
    linarith

private lemma one_add_sum_two_pow_range (m : ℕ) :
    1 + (∑ i ∈ Finset.range m, (2 : ℝ) ^ i) = (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← add_assoc, ih]
    ring

/-- **Minimal-basis Step 1 inequality** (Nikolov–Pflug–Zwonek Lemma 15): on any bounded open set
`D ⊂ ℂⁿ` (`1 ≤ n`, `z ∈ D`) admitting complex supporting hyperplanes (`HasComplexSupports D`),
for every minimal basis `u` at `z` and every `v ∈ ℂⁿ`,
`∑ j, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j ≤ 2^n * dirSupportGauge D z v`.
Proved directly via automatic lower-triangularity of complex support functionals in any minimal
orthonormal basis. -/
theorem minimalBasis_sum_le_two_pow_mul_dirSupportGauge {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hsupp : HasComplexSupports D)
    {z : Cn n} (hz : z ∈ D) {u : Fin n → Cn n} (hu : IsMinimalBasisAt D z u) (v : Cn n) :
    (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) ≤
      (2 : ℝ) ^ n * dirSupportGauge D z v := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let bas := basisOfOrthonormalOfCardEqFinrank hu.1 (by simp [Cn])
  let b : OrthonormalBasis (Fin n) ℂ (Cn n) :=
    bas.toOrthonormalBasis (by simpa [bas] using hu.1)
  have hv_repr : v = ∑ j : Fin n, ⟪u j, v⟫_ℂ • u j := by
    simpa [b, bas] using (b.sum_repr' v).symm
  have hτ_pos : ∀ j : Fin n, 0 < minimalBasisRadii D z u j :=
    minimalBasisRadii_pos hn hD hb hz hu
  have hgauge_nn : 0 ≤ dirSupportGauge D z v :=
    div_nonneg (norm_nonneg v) (dirRadius_nonneg D z v)
  have h_coord : ∀ m : ℕ, (hm : m < n) →
      ‖⟪u ⟨m, hm⟩, v⟫_ℂ‖ / minimalBasisRadii D z u ⟨m, hm⟩ ≤
        (2 : ℝ) ^ m * dirSupportGauge D z v := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm
      let k : Fin n := ⟨m, hm⟩
      obtain ⟨ζ_k, hζ_norm, hp_fr⟩ := exists_frontier_dirRadius hn hD hb hz (hu.1.1 k)
      have hζ_norm' : ‖ζ_k‖ = minimalBasisRadii D z u k := hζ_norm
      have hζ_ne : ζ_k ≠ 0 := norm_ne_zero_iff.mp (hζ_norm' ▸ (hτ_pos k).ne')
      obtain ⟨ℓ, hℓ_supp⟩ := hsupp.exists_at hp_fr
      have hz_ne_p : ℓ z ≠ ℓ (z + ζ_k • u k) := hℓ_supp.apply_ne_of_mem hz
      have hprod_ne : ζ_k * ℓ (u k) ≠ 0 := by
        intro h0
        apply hz_ne_p
        rw [map_add, map_smul, smul_eq_mul, h0, add_zero]
      have hℓuk_ne : ℓ (u k) ≠ 0 := right_ne_zero_of_mul hprod_ne
      let L : Cn n →L[ℂ] ℂ := (ζ_k * ℓ (u k))⁻¹ • ℓ
      have hL_avoid : ∀ (w : Cn n) (ξ : ℂ), z + ξ • w ∈ D → ξ * L w ≠ 1 := by
        intro w ξ hmem h1
        apply hℓ_supp.apply_ne_of_mem hmem
        have hLw : L w = (ζ_k * ℓ (u k))⁻¹ * ℓ w := rfl
        rw [hLw] at h1
        have hmul : ξ * ℓ w = ζ_k * ℓ (u k) := by
          calc ξ * ℓ w = (ζ_k * ℓ (u k)) * (ξ * ((ζ_k * ℓ (u k))⁻¹ * ℓ w)) := by
                field_simp [hprod_ne]
            _ = ζ_k * ℓ (u k) := by rw [h1, mul_one]
        rw [map_add, map_smul, smul_eq_mul, hmul, map_add, map_smul, smul_eq_mul]
      have hL_le_gauge : ∀ w : Cn n, ‖L w‖ ≤ dirSupportGauge D z w := by
        intro w
        rcases eq_or_ne w 0 with rfl | hw_ne
        · simp [dirSupportGauge]
        · unfold dirSupportGauge
          by_contra! hgt
          have hr_pos : 0 < dirRadius D z w :=
            (bdist_pos_of_isBounded hn hD hb hz).trans_le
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
      have hLuk_norm : ‖L (u k)‖ = (minimalBasisRadii D z u k)⁻¹ := by
        have hLuk : L (u k) = ζ_k⁻¹ := by
          change (ζ_k * ℓ (u k))⁻¹ * ℓ (u k) = ζ_k⁻¹
          field_simp [hζ_ne, hℓuk_ne]
        rw [hLuk, norm_inv, hζ_norm']
      -- Lower-triangularity: `L (u j) = 0` for all `j > k`.
      let S_ge : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => k ≤ j)
      let w₀ : Cn n := ∑ j ∈ S_ge, (starRingEnd ℂ (L (u j))) • u j
      have hw₀_sq : ‖w₀‖ ^ 2 = ∑ j ∈ S_ge, ‖L (u j)‖ ^ 2 := by
        have hinner : ⟪w₀, w₀⟫_ℂ = ∑ j ∈ S_ge, ((‖L (u j)‖ ^ 2 : ℝ) : ℂ) := by
          dsimp [w₀]
          rw [sum_inner]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [inner_sum, Finset.sum_eq_single j]
          · rw [inner_smul_left, inner_smul_right, starRingEnd_self_apply,
              inner_self_eq_norm_sq_to_K, hu.1.1 j]
            simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
          · intro i _ hij
            rw [inner_smul_left, inner_smul_right, hu.1.2 hij.symm, mul_zero, mul_zero]
          · intro hj'
            exact absurd hj hj'
        rw [inner_self_eq_norm_sq_to_K] at hinner
        have hre := congrArg Complex.re hinner
        simpa [sq] using hre
      have hk_mem : k ∈ S_ge := Finset.mem_filter.mpr ⟨Finset.mem_univ k, le_rfl⟩
      have hw₀_sq_pos : 0 < ‖w₀‖ ^ 2 := by
        rw [hw₀_sq]
        refine lt_of_lt_of_le ?_
          (Finset.single_le_sum (fun j _ => sq_nonneg ‖L (u j)‖) hk_mem)
        rw [hLuk_norm]
        exact sq_pos_of_pos (inv_pos.mpr (hτ_pos k))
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
      have hw₁_orth : ∀ i : Fin n, i < k → ⟪u i, w₁⟫_ℂ = 0 := by
        intro i hik
        dsimp only [w₁, w₀]
        rw [inner_smul_right, inner_sum]
        have hsum0 : (∑ x ∈ S_ge, ⟪u i, (starRingEnd ℂ (L (u x))) • u x⟫_ℂ) = 0 := by
          refine Finset.sum_eq_zero fun j hj => ?_
          have hkj : k ≤ j := (Finset.mem_filter.mp hj).2
          have hij : i ≠ j := ne_of_lt (hik.trans_le hkj)
          rw [inner_smul_right, hu.1.2 hij, mul_zero]
        rw [hsum0, mul_zero]
      have hτ_le_w₁ : minimalBasisRadii D z u k ≤ dirRadius D z w₁ :=
        hu.2.2 k w₁ hw₁_norm hw₁_orth
      have hw₀_le_inv : ‖w₀‖ ≤ (minimalBasisRadii D z u k)⁻¹ := by
        have hLw₁_norm : ‖L w₁‖ = ‖w₀‖ := by
          dsimp only [w₁]
          rw [ContinuousLinearMap.map_smul, hLw₀, smul_eq_mul, norm_mul, Complex.norm_real,
            Complex.norm_real, norm_inv, Real.norm_of_nonneg hw₀_pos.le,
            Real.norm_of_nonneg (sq_nonneg ‖w₀‖), sq, inv_mul_cancel_left₀ hw₀_pos.ne']
        rw [← hLw₁_norm]
        refine (hL_le_gauge w₁).trans ?_
        unfold dirSupportGauge
        rw [hw₁_norm, one_div]
        exact inv_anti₀ (hτ_pos k) hτ_le_w₁
      have hsum_le_uk : (∑ j ∈ S_ge, ‖L (u j)‖ ^ 2) ≤ ‖L (u k)‖ ^ 2 := by
        rw [← hw₀_sq, hLuk_norm]
        exact pow_le_pow_left₀ hw₀_pos.le hw₀_le_inv 2
      have hL_gt_zero : ∀ j : Fin n, k < j → L (u j) = 0 := by
        have hsplit_ge : S_ge = insert k (Finset.univ.filter (fun j : Fin n => k < j)) := by
          ext j
          simp only [S_ge, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact le_iff_eq_or_lt.trans (or_congr_left eq_comm)
        have hk_not_gt : k ∉ Finset.univ.filter (fun j : Fin n => k < j) := by simp
        rw [hsplit_ge, Finset.sum_insert hk_not_gt] at hsum_le_uk
        have hgt_le_zero : (∑ j ∈ Finset.univ.filter (fun j : Fin n => k < j),
            ‖L (u j)‖ ^ 2) ≤ 0 := by linarith
        have hgt_eq_zero : (∑ j ∈ Finset.univ.filter (fun j : Fin n => k < j),
            ‖L (u j)‖ ^ 2) = 0 :=
          le_antisymm hgt_le_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _)
        have hall0 := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hgt_eq_zero
        intro j hkj
        have hsq0 := hall0 j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hkj⟩)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      -- Back-substitution along `i ≤ k`.
      let S_lt : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i < k)
      have hLv_eq : L v = ⟪u k, v⟫_ℂ * L (u k) + ∑ i ∈ S_lt, ⟪u i, v⟫_ℂ * L (u i) := by
        conv_lhs => rw [hv_repr]
        rw [map_sum]
        simp_rw [ContinuousLinearMap.map_smul, smul_eq_mul]
        have hfilter : (∑ j : Fin n, ⟪u j, v⟫_ℂ * L (u j)) =
            ∑ j ∈ Finset.univ.filter (fun j : Fin n => j ≤ k), ⟪u j, v⟫_ℂ * L (u j) := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin n => j ≤ k)]
          suffices h0 : (∑ j ∈ Finset.univ.filter (fun j : Fin n => ¬ j ≤ k),
              ⟪u j, v⟫_ℂ * L (u j)) = 0 by
            rw [h0, add_zero]
          refine Finset.sum_eq_zero fun j hj => ?_
          have hkj : k < j := lt_of_not_ge (Finset.mem_filter.mp hj).2
          rw [hL_gt_zero j hkj, mul_zero]
        rw [hfilter]
        have hle_split : Finset.univ.filter (fun j : Fin n => j ≤ k) = insert k S_lt := by
          ext j
          simp only [S_lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
          exact le_iff_eq_or_lt
        have hk_not_lt : k ∉ S_lt := by simp [S_lt]
        rw [hle_split, Finset.sum_insert hk_not_lt]
      have hterm_le : ‖⟪u k, v⟫_ℂ‖ / minimalBasisRadii D z u k ≤
          dirSupportGauge D z v +
            ∑ i ∈ S_lt, ‖⟪u i, v⟫_ℂ‖ / minimalBasisRadii D z u i := by
        have heq1 : ‖⟪u k, v⟫_ℂ‖ / minimalBasisRadii D z u k = ‖⟪u k, v⟫_ℂ * L (u k)‖ := by
          rw [norm_mul, hLuk_norm, div_eq_mul_inv]
        have hsub_eq : ⟪u k, v⟫_ℂ * L (u k) =
            L v - ∑ i ∈ S_lt, ⟪u i, v⟫_ℂ * L (u i) := eq_sub_of_add_eq hLv_eq.symm
        rw [heq1, hsub_eq]
        calc ‖L v - ∑ i ∈ S_lt, ⟪u i, v⟫_ℂ * L (u i)‖
            ≤ ‖L v‖ + ‖∑ i ∈ S_lt, ⟪u i, v⟫_ℂ * L (u i)‖ := norm_sub_le _ _
          _ ≤ dirSupportGauge D z v + ∑ i ∈ S_lt, ‖⟪u i, v⟫_ℂ * L (u i)‖ :=
              add_le_add (hL_le_gauge v) (norm_sum_le _ _)
          _ ≤ dirSupportGauge D z v +
                ∑ i ∈ S_lt, ‖⟪u i, v⟫_ℂ‖ / minimalBasisRadii D z u i := by
              refine add_le_add le_rfl (Finset.sum_le_sum fun i _ => ?_)
              rw [norm_mul, div_eq_mul_inv]
              refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
              have hi_le := hL_le_gauge (u i)
              unfold dirSupportGauge at hi_le
              rwa [hu.1.1 i, one_div] at hi_le
      have hsum_ih : (∑ i ∈ S_lt, ‖⟪u i, v⟫_ℂ‖ / minimalBasisRadii D z u i) ≤
          (∑ l ∈ Finset.range m, (2 : ℝ) ^ l) * dirSupportGauge D z v := by
        rw [Finset.sum_mul]
        have hbij : (∑ l ∈ Finset.range m, (2 : ℝ) ^ l * dirSupportGauge D z v) =
            ∑ i ∈ S_lt, (2 : ℝ) ^ i.1 * dirSupportGauge D z v := by
          symm
          refine Finset.sum_bij (fun (i : Fin n) _ => i.1) ?_ ?_ ?_ (fun _ _ => rfl)
          · intro i hi
            exact Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
          · intro i₁ _ i₂ _ heq
            exact Fin.ext heq
          · intro l hl
            have hlm : l < m := Finset.mem_range.mp hl
            refine ⟨⟨l, hlm.trans hm⟩, ?_, rfl⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlm⟩
        rw [hbij]
        exact Finset.sum_le_sum fun i hi => ih i.1 (Finset.mem_filter.mp hi).2 i.2
      calc ‖⟪u k, v⟫_ℂ‖ / minimalBasisRadii D z u k
          ≤ dirSupportGauge D z v +
              (∑ l ∈ Finset.range m, (2 : ℝ) ^ l) * dirSupportGauge D z v :=
            hterm_le.trans (add_le_add le_rfl hsum_ih)
        _ = (1 + ∑ l ∈ Finset.range m, (2 : ℝ) ^ l) * dirSupportGauge D z v := by ring
        _ = (2 : ℝ) ^ m * dirSupportGauge D z v := by rw [one_add_sum_two_pow_range]
  have hsum_all : (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) ≤
      (∑ m ∈ Finset.range n, (2 : ℝ) ^ m) * dirSupportGauge D z v := by
    rw [Finset.sum_mul]
    have hbij : (∑ m ∈ Finset.range n, (2 : ℝ) ^ m * dirSupportGauge D z v) =
        ∑ j : Fin n, (2 : ℝ) ^ j.1 * dirSupportGauge D z v := by
      symm
      refine Finset.sum_bij (fun (j : Fin n) _ => j.1) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro j _
        exact Finset.mem_range.mpr j.2
      · intro j₁ _ j₂ _ heq
        exact Fin.ext heq
      · intro m hm
        exact ⟨⟨m, Finset.mem_range.mp hm⟩, Finset.mem_univ _, rfl⟩
    rw [hbij]
    exact Finset.sum_le_sum fun j _ => h_coord j.1 j.2
  calc (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j)
      ≤ (∑ m ∈ Finset.range n, (2 : ℝ) ^ m) * dirSupportGauge D z v := hsum_all
    _ ≤ (1 + ∑ m ∈ Finset.range n, (2 : ℝ) ^ m) * dirSupportGauge D z v :=
        mul_le_mul_of_nonneg_right (by linarith) hgauge_nn
    _ = (2 : ℝ) ^ n * dirSupportGauge D z v := by rw [one_add_sum_two_pow_range]

/-- **Directional-radius comparison (`(C5)`)**: combining Hahn's inequality
(`caratheodoryReiffen_le_bergmanMetric`) with the Carathéodory `1/4` lower bound, the NPZ metric
upper bound, and `minimalBasis_sum_le_two_pow_mul_dirSupportGauge` yields both inequalities of
Result 15.3 `(15.8)`. -/
theorem bergmanMetric_dirRadius_bounds {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) (hsupp : HasComplexSupports D)
    {C_n : ℝ} (hC_n : 0 ≤ C_n) {z : Cn n} (hz : z ∈ D) {v : Cn n} (hv : v ≠ 0)
    (h_cara : ‖v‖ / (4 * dirRadius D z v) ≤ caratheodoryReiffen D z v)
    (hβ_upper : ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u →
      bergmanMetric D z v ≤ C_n * (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j)) :
    ‖v‖ / (4 * dirRadius D z v) ≤ bergmanMetric D z v ∧
      bergmanMetric D z v ≤ ((2 : ℝ) ^ n * C_n) * ‖v‖ / dirRadius D z v := by
  have _ := hv
  refine ⟨h_cara.trans (caratheodoryReiffen_le_bergmanMetric hD hb hz v), ?_⟩
  obtain ⟨u, hu⟩ := exists_isMinimalBasisAt hD hb hz
  calc bergmanMetric D z v
      ≤ C_n * (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) := hβ_upper u hu
    _ ≤ C_n * ((2 : ℝ) ^ n * dirSupportGauge D z v) :=
        mul_le_mul_of_nonneg_left
          (minimalBasis_sum_le_two_pow_mul_dirSupportGauge hn hD hb hsupp hz hu v) hC_n
    _ = ((2 : ℝ) ^ n * C_n) * ‖v‖ / dirRadius D z v := by
        unfold dirSupportGauge
        ring

/-- Reverse comparison `dirSupportGauge D z v ≤ ∑ j, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j`
from `dirSupportGauge` subadditivity and homogeneity (`Paper.lem_2_1`). -/
theorem dirSupportGauge_le_minimalBasis_sum {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    {z : Cn n}
    (hsub : ∀ x y : Cn n,
      dirSupportGauge D z (x + y) ≤ dirSupportGauge D z x + dirSupportGauge D z y)
    (hhom : ∀ (a : ℂ) (x : Cn n), dirSupportGauge D z (a • x) = ‖a‖ * dirSupportGauge D z x)
    {u : Fin n → Cn n} (hu : Orthonormal ℂ u) (v : Cn n) :
    dirSupportGauge D z v ≤ ∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let bas := basisOfOrthonormalOfCardEqFinrank hu (by simp [Cn])
  let b : OrthonormalBasis (Fin n) ℂ (Cn n) :=
    bas.toOrthonormalBasis (by simpa [bas] using hu)
  have hv_repr : v = ∑ j : Fin n, ⟪u j, v⟫_ℂ • u j := by
    simpa [b, bas] using (b.sum_repr' v).symm
  conv_lhs => rw [hv_repr]
  have hfin : ∀ s : Finset (Fin n),
      dirSupportGauge D z (∑ j ∈ s, ⟪u j, v⟫_ℂ • u j) ≤
        ∑ j ∈ s, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [dirSupportGauge]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      refine (hsub _ _).trans ?_
      rw [hhom]
      unfold dirSupportGauge minimalBasisRadii at *
      rw [hu.1 a, div_eq_mul_inv (1 : ℝ), one_mul, div_eq_mul_inv ‖⟪u a, v⟫_ℂ‖]
      linarith
  exact hfin Finset.univ

/-- Pure-NPZ directional-radius lower bound `c_n * ‖v‖ / dirRadius D z v ≤ bergmanMetric D z v`
from `dirSupportGauge` norm properties and `npz_bergmanMetric_equiv` (independent of Nikolov's
`1/4` Carathéodory bound). -/
theorem bergmanMetric_dirRadius_lower_of_npz {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D) {c_n : ℝ} (hc_n : 0 ≤ c_n)
    {z : Cn n} (hz : z ∈ D)
    (hsub : ∀ x y : Cn n,
      dirSupportGauge D z (x + y) ≤ dirSupportGauge D z x + dirSupportGauge D z y)
    (hhom : ∀ (a : ℂ) (x : Cn n), dirSupportGauge D z (a • x) = ‖a‖ * dirSupportGauge D z x)
    (hβ_lower : ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u → ∀ w : Cn n,
      c_n * (∑ j : Fin n, ‖⟪u j, w⟫_ℂ‖ / minimalBasisRadii D z u j) ≤ bergmanMetric D z w)
    (v : Cn n) :
    c_n * ‖v‖ / dirRadius D z v ≤ bergmanMetric D z v := by
  obtain ⟨u, hu⟩ := exists_isMinimalBasisAt hD hb hz
  calc c_n * ‖v‖ / dirRadius D z v
      = c_n * dirSupportGauge D z v := by unfold dirSupportGauge; ring
    _ ≤ c_n * (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) :=
        mul_le_mul_of_nonneg_left (dirSupportGauge_le_minimalBasis_sum hn hsub hhom hu.1 v) hc_n
    _ ≤ bergmanMetric D z v := hβ_lower u hu v

end DiamondHahnDirRadius

/-! ## 5. Rayleigh–Ritz Trace Bridge, Pseudoconvexity Exhaustion, & SBG Reduction -/

section TraceAndSBG

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, f i ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- Rayleigh–Ritz / Bessel trace bridge for `Paper.thm_15_5 → Paper.cor_15_1`:
under partial directional collapse `τ_k ≤ ρ` (`k < n - q`), the NPZ metric lower bound implies
`c_n² * ρ^(-2) ≤ ∑ i : Fin (q + 1), bergmanMetricSq D z (e i)` for every orthonormal `(q + 1)`-frame
`e`, without needing Hermitian matrix diagonalization. -/
theorem bergmanMetricSq_trace_lower_of_partial_collapse {n q : ℕ} (hq : q < n)
    {D : Set (Cn n)} {z : Cn n} {u : Fin n → Cn n} (hu : Orthonormal ℂ u)
    {c_n ρ : ℝ} (hc_n : 0 < c_n) (hρ : 0 < ρ)
    (hτ_pos : ∀ k : Fin n, 0 < minimalBasisRadii D z u k)
    (hcollapse : ∀ k : Fin n, k.1 < n - q → minimalBasisRadii D z u k ≤ ρ)
    (hβ_lower : ∀ v : Cn n,
      c_n * (∑ k : Fin n, ‖⟪u k, v⟫_ℂ‖ / minimalBasisRadii D z u k) ≤ bergmanMetric D z v)
    (e : Fin (q + 1) → Cn n) (he : Orthonormal ℂ e) :
    c_n ^ 2 * ρ ^ (-2 : ℝ) ≤ ∑ i : Fin (q + 1), bergmanMetricSq D z (e i) := by
  have : Nonempty (Fin n) := ⟨⟨0, (Nat.zero_le q).trans_lt hq⟩⟩
  let bas := basisOfOrthonormalOfCardEqFinrank hu (by simp [Cn])
  let b : OrthonormalBasis (Fin n) ℂ (Cn n) :=
    bas.toOrthonormalBasis (by simpa [bas] using hu)
  have hb_coe : ∀ k : Fin n, (b k : Cn n) = u k := fun k => by simp [b, bas]
  have h_pt : ∀ i : Fin (q + 1),
      c_n ^ 2 * (∑ k : Fin n, ‖⟪u k, e i⟫_ℂ‖ ^ 2 / (minimalBasisRadii D z u k) ^ 2) ≤
        bergmanMetricSq D z (e i) := by
    intro i
    have hsum_nn : 0 ≤ ∑ k : Fin n, ‖⟪u k, e i⟫_ℂ‖ / minimalBasisRadii D z u k :=
      Finset.sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (hτ_pos k).le
    have h1 := hβ_lower (e i)
    have hsq : (c_n * ∑ k : Fin n, ‖⟪u k, e i⟫_ℂ‖ / minimalBasisRadii D z u k) ^ 2 ≤
        bergmanMetric D z (e i) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hc_n.le hsum_nn) h1 2
    rw [bergmanMetric, Real.sq_sqrt (bergmanMetricSq_nonneg D z (e i)), mul_pow] at hsq
    have hsum_sq : (∑ k : Fin n, ‖⟪u k, e i⟫_ℂ‖ ^ 2 / (minimalBasisRadii D z u k) ^ 2) ≤
        (∑ k : Fin n, ‖⟪u k, e i⟫_ℂ‖ / minimalBasisRadii D z u k) ^ 2 := by
      simpa [div_pow] using sum_sq_le_sq_sum_of_nonneg Finset.univ
        (fun k => ‖⟪u k, e i⟫_ℂ‖ / minimalBasisRadii D z u k)
        (fun k _ => div_nonneg (norm_nonneg _) (hτ_pos k).le)
    nlinarith [sq_nonneg c_n]
  set α : Fin n → ℝ := fun k => ∑ i : Fin (q + 1), ‖⟪u k, e i⟫_ℂ‖ ^ 2
  have hα_nn : ∀ k : Fin n, 0 ≤ α k := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hα_le_one : ∀ k : Fin n, α k ≤ 1 := by
    intro k
    have hbessel := he.sum_inner_products_le (s := Finset.univ) (u k)
    rw [hu.1 k, one_pow] at hbessel
    refine le_trans (le_of_eq ?_) hbessel
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [norm_inner_symm]
  have hα_sum : ∑ k : Fin n, α k = (q : ℝ) + 1 := by
    dsimp [α]
    rw [Finset.sum_comm]
    have h_parseval : ∀ i : Fin (q + 1), ∑ k : Fin n, ‖⟪u k, e i⟫_ℂ‖ ^ 2 = 1 := by
      intro i
      have hbp := b.sum_sq_norm_inner_right (e i)
      rw [he.1 i, one_pow] at hbp
      simpa [hb_coe] using hbp
    simp [h_parseval]
  let S_small : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => k.1 < n - q)
  let S_large : Finset (Fin n) := Finset.univ.filter (fun k : Fin n => ¬ k.1 < n - q)
  have hcard_large : S_large.card ≤ q := by
    calc S_large.card
        ≤ (Finset.range q).card :=
          Finset.card_le_card_of_injOn (fun k : Fin n => k.1 - (n - q))
            (fun k hk => by
              have hk_ge : ¬ k.1 < n - q := (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).2
              have hk_lt : k.1 < n := k.2
              simp only [Finset.mem_coe, Finset.mem_range]
              omega)
            (fun k₁ hk₁ k₂ hk₂ heq => by
              have h1 : ¬ k₁.1 < n - q := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₁)).2
              have h2 : ¬ k₂.1 < n - q := (Finset.mem_filter.mp (Finset.mem_coe.mp hk₂)).2
              dsimp at heq
              ext
              omega)
      _ = q := Finset.card_range q
  have hsum_large : ∑ k ∈ S_large, α k ≤ q := by
    calc ∑ k ∈ S_large, α k
        ≤ ∑ _k ∈ S_large, (1 : ℝ) := Finset.sum_le_sum fun k _ => hα_le_one k
      _ = (S_large.card : ℝ) := by simp
      _ ≤ (q : ℝ) := Nat.cast_le.mpr hcard_large
  have hsplit : ∑ k ∈ S_small, α k + ∑ k ∈ S_large, α k = ∑ k : Fin n, α k :=
    Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin n => k.1 < n - q) α
  have hsum_small : 1 ≤ ∑ k ∈ S_small, α k := by linarith
  have hpow_eq : ρ ^ (-2 : ℝ) = 1 / ρ ^ 2 := by
    rw [Real.rpow_neg hρ.le, Real.rpow_two, one_div]
  rw [hpow_eq]
  calc c_n ^ 2 * (1 / ρ ^ 2)
      ≤ c_n ^ 2 * ((∑ k ∈ S_small, α k) * (1 / ρ ^ 2)) := by
        have : 1 * (1 / ρ ^ 2) ≤ (∑ k ∈ S_small, α k) * (1 / ρ ^ 2) :=
          mul_le_mul_of_nonneg_right hsum_small (by positivity)
        nlinarith [sq_nonneg c_n]
    _ = c_n ^ 2 * ∑ k ∈ S_small, α k / ρ ^ 2 := by
        rw [Finset.sum_mul]
        simp [div_eq_mul_inv]
    _ ≤ c_n ^ 2 * ∑ k ∈ S_small, α k / (minimalBasisRadii D z u k) ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk => ?_) (sq_nonneg c_n)
        have hk_lt : k.1 < n - q := (Finset.mem_filter.mp hk).2
        have hτ_le : minimalBasisRadii D z u k ≤ ρ := hcollapse k hk_lt
        have hsq_le : (minimalBasisRadii D z u k) ^ 2 ≤ ρ ^ 2 :=
          pow_le_pow_left₀ (hτ_pos k).le hτ_le 2
        exact div_le_div_of_nonneg_left (hα_nn k) (sq_pos_of_pos (hτ_pos k)) hsq_le
    _ ≤ c_n ^ 2 * ∑ k : Fin n, α k / (minimalBasisRadii D z u k) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg c_n)
        exact Finset.sum_le_univ_sum_of_nonneg fun k =>
          div_nonneg (hα_nn k) (sq_nonneg _)
    _ = ∑ i : Fin (q + 1),
          c_n ^ 2 * (∑ k : Fin n, ‖⟪u k, e i⟫_ℂ‖ ^ 2 / (minimalBasisRadii D z u k) ^ 2) := by
        dsimp [α]
        simp_rw [Finset.sum_div]
        rw [Finset.sum_comm, Finset.mul_sum]
    _ ≤ ∑ i : Fin (q + 1), bergmanMetricSq D z (e i) :=
        Finset.sum_le_sum fun i _ => h_pt i

/-- **Bergman exhaustion implies `IsPseudoconvex`** (for `Paper.thm_15_5`): on any bounded open set
`D ⊂ ℂⁿ` (`1 ≤ n`), if `log K_D` is continuous PSH on `D` and satisfies the NPZ minimal-basis lower
bound, then `log K_D` is a continuous plurisubharmonic exhaustion of `D`, hence `IsPseudoconvex D`. -/
theorem isPseudoconvex_of_bergmanKernel_lower {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    (hpsh : IsContinuousPSH D (fun z => Real.log (bergmanKernelDiag D z)))
    {a_n : ℝ} (ha_n : 0 < a_n)
    (hK_lower : ∀ z ∈ D, ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u →
      a_n * (∏ j : Fin n, (minimalBasisRadii D z u j) ^ (-2 : ℝ)) ≤ bergmanKernelDiag D z) :
    IsPseudoconvex D := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  refine ⟨hD, fun z => Real.log (bergmanKernelDiag D z), hpsh, fun c => ?_⟩
  let S : Set (Cn n) := {z : Cn n | z ∈ D ∧ Real.log (bergmanKernelDiag D z) ≤ c}
  refine Metric.isCompact_iff_isClosed_bounded.mpr ⟨?_, hb.subset fun _ hz => hz.1⟩
  rw [← closure_subset_iff_isClosed]
  intro z₀ hz₀
  let R : ℝ := max (Metric.diam D) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let j₀ : Fin n := ⟨0, hn⟩
  let B : ℝ := a_n * ∏ _j ∈ Finset.univ.erase j₀, R ^ (-2 : ℝ)
  have hB_pos : 0 < B :=
    mul_pos ha_n (Finset.prod_pos fun _ _ => Real.rpow_pos_of_pos hR_pos _)
  let δ : ℝ := Real.sqrt (B / Real.exp c)
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (div_pos hB_pos (Real.exp_pos c))
  have hS_bdist : ∀ z ∈ S, δ ≤ bdist D z := by
    intro z ⟨hzD, hzlog⟩
    obtain ⟨u, hu⟩ := exists_isMinimalBasisAt hD hb hzD
    have hτ₀ := minimalBasis_first_radius_eq_bdist hn hD hb hzD hu
    have hbd_pos : 0 < bdist D z := bdist_pos_of_isBounded hn hD hb hzD
    have hτ_pos := minimalBasisRadii_pos hn hD hb hzD hu
    have hτ_le_R : ∀ j : Fin n, minimalBasisRadii D z u j ≤ R := by
      intro j
      have huj_ne : u j ≠ 0 := norm_ne_zero_iff.mp (hu.1.1 j ▸ one_ne_zero)
      exact (dirRadius_le_diam_of_bounded hb hzD huj_ne).trans (le_max_left _ _)
    have hprod_ge : (∏ _j ∈ Finset.univ.erase j₀, R ^ (-2 : ℝ)) * (bdist D z ^ 2)⁻¹ ≤
        ∏ j : Fin n, (minimalBasisRadii D z u j) ^ (-2 : ℝ) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), hτ₀,
        Real.rpow_neg hbd_pos.le, Real.rpow_two, mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (sq_nonneg (bdist D z)))
      refine Finset.prod_le_prod₀ (fun _ _ => (Real.rpow_pos_of_pos hR_pos _).le) ?_
      intro j _
      exact Real.rpow_le_rpow_of_nonpos (hτ_pos j) (hτ_le_R j) (by norm_num : (-2 : ℝ) ≤ 0)
    have hK_ge : B / (bdist D z) ^ 2 ≤ bergmanKernelDiag D z := by
      calc B / (bdist D z) ^ 2
          = a_n * ((∏ _j ∈ Finset.univ.erase j₀, R ^ (-2 : ℝ)) * (bdist D z ^ 2)⁻¹) := by
            dsimp [B]
            ring
        _ ≤ a_n * (∏ j : Fin n, (minimalBasisRadii D z u j) ^ (-2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hprod_ge ha_n.le
        _ ≤ bergmanKernelDiag D z := hK_lower z hzD u hu
    have hK_pos : 0 < bergmanKernelDiag D z := bergmanKernelDiag_pos hD hb hzD
    have hK_le : bergmanKernelDiag D z ≤ Real.exp c := (Real.log_le_iff_le_exp hK_pos).mp hzlog
    have hdiv_le : B / (bdist D z) ^ 2 ≤ Real.exp c := hK_ge.trans hK_le
    have hsq_ge : B / Real.exp c ≤ (bdist D z) ^ 2 := by
      rw [div_le_iff₀ (Real.exp_pos c), mul_comm]
      exact (div_le_iff₀ (sq_pos_of_pos hbd_pos)).mp hdiv_le
    exact (Real.sqrt_le_iff.mpr ⟨hbd_pos.le, hsq_ge⟩)
  have hz₀_in : z₀ ∈ D := by
    by_contra hz₀_not
    have hz₀_fr : z₀ ∈ frontier D :=
      ⟨closure_mono (fun _ h => h.1) hz₀, fun hint => hz₀_not (interior_subset hint)⟩
    have hbd0 : bdist D z₀ = 0 := bdist_eq_zero_of_mem_frontier hz₀_fr
    obtain ⟨z, hzS, hdist⟩ := Metric.mem_closure_iff.mp hz₀ δ hδ_pos
    have hlip := abs_bdist_sub_bdist_le D z z₀
    rw [hbd0, sub_zero, abs_of_nonneg (bdist_nonneg D z), dist_comm] at hlip
    linarith [hS_bdist z hzS]
  refine ⟨hz₀_in, ?_⟩
  by_contra! hgt
  have hcont_at : ContinuousAt (fun z => Real.log (bergmanKernelDiag D z)) z₀ :=
    hpsh.1.continuousAt (hD.mem_nhds hz₀_in)
  have hnhds : (fun z => Real.log (bergmanKernelDiag D z)) ⁻¹' Ioi c ∈ 𝓝 z₀ :=
    hcont_at.preimage_mem_nhds (isOpen_Ioi.mem_nhds hgt)
  obtain ⟨w, hw_gt, hw_S⟩ := mem_closure_iff_nhds.mp hz₀ _ hnhds
  exact not_le_of_gt hw_gt hw_S.2

/-- Proves the self-bounded gradient inequality of `Paper.lem_15_4`
(`‖dFormReal (log K_D) z v‖² ≤ A_n * bergmanMetricSq D z v` with `A_n` depending **only on `n`**)
from diamond inclusion, NPZ kernel/metric lower bounds, polydisc MVI, and the off-diagonal
reproducing kernel `K_z`. -/
theorem sbg_of_npz_and_reproducing {n : ℕ} (hn : 1 ≤ n)
    {a_n c_n : ℝ} (ha_n : 0 < a_n) (hc_n : 0 < c_n)
    {D : Set (Cn n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {z : Cn n} (hz : z ∈ D)
    (hdiamond : ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u →
      ∀ w : Fin n → ℂ, (∑ j : Fin n, ‖w j‖ / minimalBasisRadii D z u j) < 1 →
        z + (∑ j : Fin n, w j • u j) ∈ D)
    (hK_lower : ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u →
      a_n * (∏ j : Fin n, (minimalBasisRadii D z u j) ^ (-2 : ℝ)) ≤ bergmanKernelDiag D z)
    (hβ_lower : ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u → ∀ v : Cn n,
      c_n * (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) ≤ bergmanMetric D z v)
    (h_polydisc_mvi : ∀ (x : Cn n) (u : Fin n → Cn n) (s : Fin n → ℝ),
      Orthonormal ℂ u → (∀ j, 0 < s j) →
      (∀ ξ : Fin n → ℂ, (∀ j, ‖ξ j‖ < s j) → x + (∑ j, ξ j • u j) ∈ D) →
        bergmanKernelDiag D x ≤ (∏ j : Fin n, (Real.pi * (s j) ^ 2))⁻¹)
    {K_z : Cn n → ℂ} (hKz_diff : DifferentiableOn ℂ K_z D)
    (hKz_diag : K_z z = (bergmanKernelDiag D z : ℂ))
    (hKz_cs : ∀ w ∈ D, ‖K_z w‖ ^ 2 ≤ bergmanKernelDiag D w * bergmanKernelDiag D z)
    (hdlog : ∀ v : Cn n,
      dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v =
        ((bergmanKernelDiag D z : ℂ))⁻¹ * fderiv ℂ K_z z v)
    (v : Cn n) :
    ‖dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v‖ ^ 2 ≤
      ((4 * (n : ℝ) * (Real.sqrt ((4 * (n : ℝ)) ^ (2 * n) / (Real.pi ^ n * a_n)) + 1)) / c_n) ^ 2 *
        bergmanMetricSq D z v := by
  obtain ⟨u, hu⟩ := exists_isMinimalBasisAt hD hb hz
  have hτ_pos : ∀ j : Fin n, 0 < minimalBasisRadii D z u j :=
    minimalBasisRadii_pos hn hD hb hz hu
  have hprod_pos : 0 < ∏ j : Fin n, (minimalBasisRadii D z u j) ^ (-2 : ℝ) :=
    Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hτ_pos j) _
  have hKz_pos : 0 < bergmanKernelDiag D z :=
    (mul_pos ha_n hprod_pos).trans_le (hK_lower u hu)
  set s : Fin n → ℝ := fun j => minimalBasisRadii D z u j / (4 * (n : ℝ))
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs_pos : ∀ j : Fin n, 0 < s j := fun j => div_pos (hτ_pos j) (by positivity)
  set M_n : ℝ := Real.sqrt ((4 * (n : ℝ)) ^ (2 * n) / (Real.pi ^ n * a_n))
  have hMn_nn : 0 ≤ M_n := Real.sqrt_nonneg _
  have hdisc_in : ∀ (j : Fin n) (ζ : ℂ), ‖ζ‖ < s j →
      z + ζ • u j ∈ D ∧ bergmanKernelDiag D (z + ζ • u j) ≤ M_n ^ 2 * bergmanKernelDiag D z := by
    intro j ζ hζ
    have hpoly_sub : ∀ ξ : Fin n → ℂ, (∀ k, ‖ξ k‖ < s k) →
        (z + ζ • u j) + (∑ k : Fin n, ξ k • u k) ∈ D := by
      intro ξ hξ
      classical
      let coeff : Fin n → ℂ := fun k => if k = j then ζ + ξ k else ξ k
      have heq : (z + ζ • u j) + (∑ k : Fin n, ξ k • u k) =
          z + ∑ k : Fin n, coeff k • u k := by
        have hj_split : ζ • u j = ∑ k : Fin n, (if k = j then ζ else 0) • u k := by
          simp
        rw [add_assoc, hj_split, ← Finset.sum_add_distrib]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        dsimp [coeff]
        split_ifs with hkj <;> simp [add_smul]
      rw [heq]
      apply hdiamond u hu coeff
      have hbound_k : ∀ k : Fin n,
          ‖coeff k‖ / minimalBasisRadii D z u k ≤
            (if k = j then (2 : ℝ) else 1) / (4 * (n : ℝ)) := by
        intro k
        dsimp [coeff]
        split_ifs with hkj
        · subst hkj
          have hnorm_lt : ‖ζ + ξ k‖ < 2 * s k := by
            calc ‖ζ + ξ k‖ ≤ ‖ζ‖ + ‖ξ k‖ := norm_add_le _ _
              _ < s k + s k := add_lt_add hζ (hξ k)
              _ = 2 * s k := by ring
          have hdiv : ‖ζ + ξ k‖ / minimalBasisRadii D z u k ≤
              (2 * s k) / minimalBasisRadii D z u k :=
            div_le_div_of_nonneg_right hnorm_lt.le (hτ_pos k).le
          refine hdiv.trans_eq ?_
          dsimp [s]
          field_simp [(hτ_pos k).ne', hn_pos.ne']
        · have hdiv : ‖ξ k‖ / minimalBasisRadii D z u k ≤ s k / minimalBasisRadii D z u k :=
            div_le_div_of_nonneg_right (hξ k).le (hτ_pos k).le
          refine hdiv.trans_eq ?_
          dsimp [s]
          field_simp [(hτ_pos k).ne', hn_pos.ne']
      calc ∑ k : Fin n, ‖coeff k‖ / minimalBasisRadii D z u k
          ≤ ∑ k : Fin n, (if k = j then (2 : ℝ) else 1) / (4 * (n : ℝ)) :=
            Finset.sum_le_sum fun k _ => hbound_k k
        _ = ((n : ℝ) + 1) / (4 * (n : ℝ)) := by
            rw [← Finset.sum_div]
            have hsum_if : (∑ k : Fin n, if k = j then (2 : ℝ) else 1) = (n : ℝ) + 1 := by
              have : ∀ k : Fin n, (if k = j then (2 : ℝ) else 1) =
                  1 + (if k = j then (1 : ℝ) else 0) := fun k => by split_ifs <;> ring
              simp_rw [this, Finset.sum_add_distrib]
              simp
            rw [hsum_if]
        _ < 1 := by
            rw [div_lt_one (by positivity)]
            have : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
            linarith
    have hw_in : z + ζ • u j ∈ D := by
      simpa using hpoly_sub 0 (fun k => by simp [hs_pos k])
    refine ⟨hw_in, ?_⟩
    have hmvi := h_polydisc_mvi (z + ζ • u j) u s hu.1 hs_pos hpoly_sub
    have hMn_sq : M_n ^ 2 = (4 * (n : ℝ)) ^ (2 * n) / (Real.pi ^ n * a_n) :=
      Real.sq_sqrt (by positivity)
    rw [hMn_sq]
    have hprod_s : (∏ k : Fin n, (Real.pi * (s k) ^ 2))⁻¹ =
        ((4 * (n : ℝ)) ^ (2 * n) / Real.pi ^ n) *
          ∏ k : Fin n, (minimalBasisRadii D z u k) ^ (-2 : ℝ) := by
      have hterm : ∀ k : Fin n, (Real.pi * (s k) ^ 2)⁻¹ =
          ((4 * (n : ℝ)) ^ 2 / Real.pi) * (minimalBasisRadii D z u k) ^ (-2 : ℝ) := by
        intro k
        dsimp [s]
        have hpow_neg : (minimalBasisRadii D z u k) ^ (-2 : ℝ) =
            ((minimalBasisRadii D z u k) ^ 2)⁻¹ := by
          rw [Real.rpow_neg (hτ_pos k).le, Real.rpow_two]
        rw [hpow_neg]
        field_simp [Real.pi_pos.ne', (hτ_pos k).ne', hn_pos.ne']
      rw [← Finset.prod_inv_distrib]
      simp_rw [hterm]
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        div_pow, ← pow_mul]
    rw [hprod_s] at hmvi
    have hlow := hK_lower u hu
    calc bergmanKernelDiag D (z + ζ • u j)
        ≤ ((4 * (n : ℝ)) ^ (2 * n) / Real.pi ^ n) *
            ∏ k : Fin n, (minimalBasisRadii D z u k) ^ (-2 : ℝ) := hmvi
      _ = ((4 * (n : ℝ)) ^ (2 * n) / (Real.pi ^ n * a_n)) *
            (a_n * ∏ k : Fin n, (minimalBasisRadii D z u k) ^ (-2 : ℝ)) := by
            field_simp [Real.pi_pos.ne', ha_n.ne']
      _ ≤ ((4 * (n : ℝ)) ^ (2 * n) / (Real.pi ^ n * a_n)) * bergmanKernelDiag D z :=
            mul_le_mul_of_nonneg_left hlow (by positivity)
  have hderiv_uj : ∀ j : Fin n,
      ‖fderiv ℂ K_z z (u j)‖ ≤
        4 * (n : ℝ) * (M_n + 1) * bergmanKernelDiag D z / minimalBasisRadii D z u j := by
    intro j
    let g : ℂ → ℂ := fun ζ => K_z (z + ζ • u j)
    have h_emb : MapsTo (fun ζ : ℂ => z + ζ • u j) (ball 0 (s j)) D :=
      fun ζ hζ => (hdisc_in j ζ (mem_ball_zero_iff.mp hζ)).1
    have hg_diff : DifferentiableOn ℂ g (ball 0 (s j)) :=
      hKz_diff.comp ((differentiable_const z).add
        (differentiable_id.smul_const (u j))).differentiableOn h_emb
    have hg_maps : MapsTo g (ball 0 (s j))
        (closedBall (g 0) ((M_n + 1) * bergmanKernelDiag D z)) := by
      intro ζ hζ
      rcases hdisc_in j ζ (mem_ball_zero_iff.mp hζ) with ⟨hw_in, hw_le⟩
      have hcs := hKz_cs (z + ζ • u j) hw_in
      have hprod_le : ‖K_z (z + ζ • u j)‖ ^ 2 ≤ (M_n * bergmanKernelDiag D z) ^ 2 := by
        calc ‖K_z (z + ζ • u j)‖ ^ 2
            ≤ bergmanKernelDiag D (z + ζ • u j) * bergmanKernelDiag D z := hcs
          _ ≤ (M_n ^ 2 * bergmanKernelDiag D z) * bergmanKernelDiag D z :=
              mul_le_mul_of_nonneg_right hw_le hKz_pos.le
          _ = (M_n * bergmanKernelDiag D z) ^ 2 := by ring
      have hnorm_w : ‖K_z (z + ζ • u j)‖ ≤ M_n * bergmanKernelDiag D z :=
        (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hMn_nn hKz_pos.le)).mp hprod_le
      have hg0 : g 0 = (bergmanKernelDiag D z : ℂ) := by simp [g, hKz_diag]
      have hnorm_0 : ‖g 0‖ = bergmanKernelDiag D z := by
        rw [hg0, Complex.norm_real, Real.norm_of_nonneg hKz_pos.le]
      rw [mem_closedBall, dist_eq_norm]
      calc ‖g ζ - g 0‖ ≤ ‖g ζ‖ + ‖g 0‖ := norm_sub_le _ _
        _ ≤ M_n * bergmanKernelDiag D z + bergmanKernelDiag D z := by
            dsimp [g]; linarith
        _ = (M_n + 1) * bergmanKernelDiag D z := by ring
    have hcauchy := cauchy_norm_deriv_le_div_of_mapsTo_ball hg_diff hg_maps (hs_pos j)
    have hKz_at : DifferentiableAt ℂ K_z z :=
      hKz_diff.differentiableAt (hD.mem_nhds hz)
    have hg_deriv : deriv g 0 = fderiv ℂ K_z z (u j) := by
      have hlin : HasDerivAt (fun ζ : ℂ => z + ζ • u j) (u j) (0 : ℂ) := by
        simpa [one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const (u j)).const_add z
      have hfd_at : HasFDerivAt K_z (fderiv ℂ K_z z) (z + (0 : ℂ) • u j) := by
        simpa using hKz_at.hasFDerivAt
      exact (hfd_at.comp_hasDerivAt (0 : ℂ) hlin).deriv
    rw [hg_deriv] at hcauchy
    refine hcauchy.trans_eq ?_
    dsimp [s]
    field_simp [(hτ_pos j).ne', hn_pos.ne']
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let bas := basisOfOrthonormalOfCardEqFinrank hu.1 (by simp [Cn])
  let b : OrthonormalBasis (Fin n) ℂ (Cn n) :=
    bas.toOrthonormalBasis (by simpa [bas] using hu.1)
  have hv_repr : v = ∑ j : Fin n, ⟪u j, v⟫_ℂ • u j := by
    simpa [b, bas] using (b.sum_repr' v).symm
  have hfd_v : ‖fderiv ℂ K_z z v‖ ≤
      (4 * (n : ℝ) * (M_n + 1) / c_n) * bergmanKernelDiag D z * bergmanMetric D z v := by
    calc ‖fderiv ℂ K_z z v‖
        = ‖fderiv ℂ K_z z (∑ j : Fin n, ⟪u j, v⟫_ℂ • u j)‖ := by rw [← hv_repr]
      _ = ‖∑ j : Fin n, ⟪u j, v⟫_ℂ * fderiv ℂ K_z z (u j)‖ := by
          rw [map_sum]
          simp [smul_eq_mul]
      _ ≤ ∑ j : Fin n, ‖⟪u j, v⟫_ℂ * fderiv ℂ K_z z (u j)‖ := norm_sum_le _ _
      _ = ∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ * ‖fderiv ℂ K_z z (u j)‖ := by simp
      _ ≤ ∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ *
            (4 * (n : ℝ) * (M_n + 1) * bergmanKernelDiag D z / minimalBasisRadii D z u j) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (hderiv_uj j) (norm_nonneg _)
      _ = 4 * (n : ℝ) * (M_n + 1) * bergmanKernelDiag D z *
            ∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          ring
      _ = (4 * (n : ℝ) * (M_n + 1) / c_n) * bergmanKernelDiag D z *
            (c_n * ∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) := by
          field_simp [hc_n.ne']
      _ ≤ (4 * (n : ℝ) * (M_n + 1) / c_n) * bergmanKernelDiag D z * bergmanMetric D z v :=
          mul_le_mul_of_nonneg_left (hβ_lower u hu v) (by positivity)
  have hdlog_norm : ‖dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v‖ ≤
      ((4 * (n : ℝ) * (M_n + 1)) / c_n) * bergmanMetric D z v := by
    rw [hdlog v, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hKz_pos.le]
    rw [inv_mul_le_iff₀ hKz_pos]
    calc ‖fderiv ℂ K_z z v‖
        ≤ (4 * (n : ℝ) * (M_n + 1) / c_n) * bergmanKernelDiag D z * bergmanMetric D z v := hfd_v
      _ = bergmanKernelDiag D z * (((4 * (n : ℝ) * (M_n + 1)) / c_n) * bergmanMetric D z v) := by
          ring
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hdlog_norm 2
  rwa [mul_pow, bergmanMetric, Real.sq_sqrt (bergmanMetricSq_nonneg D z v)] at hsq

/-- Convenience wrapper for `sbg_of_npz_and_reproducing` discharging the polydisc mean-value
hypothesis automatically via `bergmanKernelDiag_le_of_polydisc_subset`. -/
theorem sbg_of_npz_and_reproducing' {n : ℕ} (hn : 1 ≤ n)
    {a_n c_n : ℝ} (ha_n : 0 < a_n) (hc_n : 0 < c_n)
    {D : Set (Cn n)} (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {z : Cn n} (hz : z ∈ D)
    (hdiamond : ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u →
      ∀ w : Fin n → ℂ, (∑ j : Fin n, ‖w j‖ / minimalBasisRadii D z u j) < 1 →
        z + (∑ j : Fin n, w j • u j) ∈ D)
    (hK_lower : ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u →
      a_n * (∏ j : Fin n, (minimalBasisRadii D z u j) ^ (-2 : ℝ)) ≤ bergmanKernelDiag D z)
    (hβ_lower : ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u → ∀ v : Cn n,
      c_n * (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) ≤ bergmanMetric D z v)
    {K_z : Cn n → ℂ} (hKz_diff : DifferentiableOn ℂ K_z D)
    (hKz_diag : K_z z = (bergmanKernelDiag D z : ℂ))
    (hKz_cs : ∀ w ∈ D, ‖K_z w‖ ^ 2 ≤ bergmanKernelDiag D w * bergmanKernelDiag D z)
    (hdlog : ∀ v : Cn n,
      dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v =
        ((bergmanKernelDiag D z : ℂ))⁻¹ * fderiv ℂ K_z z v)
    (v : Cn n) :
    ‖dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v‖ ^ 2 ≤
      ((4 * (n : ℝ) * (Real.sqrt ((4 * (n : ℝ)) ^ (2 * n) / (Real.pi ^ n * a_n)) + 1)) / c_n) ^ 2 *
        bergmanMetricSq D z v :=
  sbg_of_npz_and_reproducing hn ha_n hc_n hD hb hz hdiamond hK_lower hβ_lower
    (fun _ _ _ hu hs hsub => bergmanKernelDiag_le_of_polydisc_subset hu hs hsub)
    hKz_diff hKz_diag hKz_cs hdlog v

end TraceAndSBG

/-! ## 6. Explicit Sanity Checks on Discs and the Unit Disc -/

section SanityDiscs

private noncomputable def cn1EquivComplex : Cn 1 ≃ₗᵢ[ℂ] ℂ where
  toFun x := x.ofLp 0
  invFun z := WithLp.toLp 2 (fun _ : Fin 1 => z)
  left_inv x := by
    apply PiLp.ext
    intro i
    fin_cases i
    rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' x := by
    change ‖x.ofLp 0‖ = ‖x‖
    symm
    simp [PiLp.norm_eq_of_L2]

private noncomputable def cn1EquivComplexReal : Cn 1 ≃ₗᵢ[ℝ] ℂ :=
  { cn1EquivComplex.toLinearEquiv.restrictScalars ℝ with
    norm_map' := cn1EquivComplex.norm_map }

private lemma measurePreserving_cn1EquivComplex :
    MeasurePreserving cn1EquivComplex volume volume :=
  cn1EquivComplexReal.measurePreserving

private lemma integrableOn_ball_comp_cn1EquivComplex_symm {f : Cn 1 → ℂ} {z : Cn 1} {R : ℝ}
    (hf : IntegrableOn (fun x => ‖f x‖ ^ 2) (Metric.ball z R) volume) :
    IntegrableOn (fun w => ‖f (cn1EquivComplex.symm w)‖ ^ 2)
      (Metric.ball (cn1EquivComplex z) R) volume := by
  have hpre : cn1EquivComplex ⁻¹' Metric.ball (cn1EquivComplex z) R = Metric.ball z R := by
    ext x; simp [mem_ball]
  have hf' : IntegrableOn ((fun w => ‖f (cn1EquivComplex.symm w)‖ ^ 2) ∘ cn1EquivComplex)
      (cn1EquivComplex ⁻¹' Metric.ball (cn1EquivComplex z) R) volume := by
    rw [hpre]
    exact hf.congr_fun (fun x _ => by simp) measurableSet_ball
  exact (measurePreserving_cn1EquivComplex.integrableOn_comp_preimage
    cn1EquivComplex.toHomeomorph.measurableEmbedding).mp hf'

private lemma setIntegral_ball_comp_cn1EquivComplex_symm (f : Cn 1 → ℂ) (z : Cn 1) (R : ℝ) :
    (∫ w in Metric.ball (cn1EquivComplex z) R, ‖f (cn1EquivComplex.symm w)‖ ^ 2) =
      ∫ x in Metric.ball z R, ‖f x‖ ^ 2 := by
  have hpre : cn1EquivComplex ⁻¹' Metric.ball (cn1EquivComplex z) R = Metric.ball z R := by
    ext x; simp [mem_ball]
  rw [← hpre, ← measurePreserving_cn1EquivComplex.setIntegral_preimage_emb
    cn1EquivComplex.toHomeomorph.measurableEmbedding
    (fun w => ‖f (cn1EquivComplex.symm w)‖ ^ 2) (Metric.ball (cn1EquivComplex z) R)]
  simp

private lemma volume_complex_ball (c : ℂ) {R : ℝ} (hR : 0 < R) :
    volume (Metric.ball c R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
  have hshift : volume (Metric.ball c R) = volume (Metric.ball (0 : ℂ) R) := by
    have heq : (fun z : ℂ => c + z) ⁻¹' Metric.ball c R = Metric.ball (0 : ℂ) R := by
      ext z; simp [dist_eq_norm]
    rw [← (measurePreserving_add_left volume c).measure_preimage measurableSet_ball.nullMeasurableSet,
      heq]
  rw [hshift]
  let ind1 : ℂ → ℝ≥0∞ := (Metric.ball (0 : ℂ) R).indicator (fun _ => 1)
  have hpolar : (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • ind1 (Complex.polarCoord.symm p)) = ∫⁻ z : ℂ, ind1 z :=
    Complex.lintegral_comp_polarCoord_symm ind1
  have hrhs : (∫⁻ z : ℂ, ind1 z) = volume (Metric.ball (0 : ℂ) R) := by
    simp [ind1, lintegral_indicator measurableSet_ball]
  rw [← hrhs, ← hpolar]
  have htarget : (∫⁻ p in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      ENNReal.ofReal p.1 • ind1 (Complex.polarCoord.symm p)) =
      ∫⁻ p in Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi, ENNReal.ofReal p.1 := by
    rw [← lintegral_indicator (isOpen_Ioi.measurableSet.prod measurableSet_Ioo),
      ← lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
    congr 1 with p
    by_cases hp : p ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi
    · rw [indicator_of_mem hp]
      by_cases hr : p.1 < R
      · have hmem1 : Complex.polarCoord.symm p ∈ Metric.ball (0 : ℂ) R := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
          exact hr
        have hmem2 : p ∈ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hp.1, hr⟩, hp.2⟩
        simp only [ind1, indicator_of_mem hmem1, indicator_of_mem hmem2, smul_eq_mul, mul_one]
      · have hmem1 : Complex.polarCoord.symm p ∉ Metric.ball (0 : ℂ) R := by
          rw [mem_ball_zero_iff, Complex.norm_polarCoord_symm, abs_of_pos hp.1]
          exact hr
        have hmem2 : p ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := fun h => hr h.1.2
        simp only [ind1, indicator_of_notMem hmem1, indicator_of_notMem hmem2, smul_zero]
    · have hp2 : p ∉ Ioo (0 : ℝ) R ×ˢ Ioo (-Real.pi) Real.pi := fun h => hp ⟨h.1.1, h.2⟩
      simp only [indicator_of_notMem hp, indicator_of_notMem hp2]
  rw [htarget, show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ => ENNReal.ofReal p.1)
      (ENNReal.measurable_ofReal.comp measurable_fst).aemeasurable]
  simp only [lintegral_const, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    Real.volume_Ioo, sub_neg_eq_add]
  rw [lintegral_mul_const _ ENNReal.measurable_ofReal]
  have hint_r : (∫⁻ r in Ioo (0 : ℝ) R, ENNReal.ofReal r) = ENNReal.ofReal (R ^ 2 / 2) := by
    have hint : IntegrableOn (fun r : ℝ => r) (Ioo 0 R) volume :=
      (continuousOn_id.integrableOn_Icc).mono_set Ioo_subset_Icc_self
    rw [← ofReal_integral_eq_lintegral_ofReal hint]
    · congr 1
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hR.le]
      simp
    · exact (ae_restrict_iff' measurableSet_Ioo).mpr
        (Filter.Eventually.of_forall fun r hr => (hr.1.le : (0 : ℝ) ≤ r))
  rw [hint_r, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

private lemma norm_sq_le_inv_pi_sq_of_ball_subset {Ω : Set (Cn 1)} {z : Cn 1} {R : ℝ}
    (hR : 0 < R) (hsub : Metric.ball z R ⊆ Ω) {f : Cn 1 → ℂ}
    (hf_diff : DifferentiableOn ℂ f Ω) (hf_lp : MemLp f 2 (volume.restrict Ω))
    (hf_int : (∫ x in Ω, ‖f x‖ ^ 2) ≤ 1) :
    ‖f z‖ ^ 2 ≤ 1 / (Real.pi * R ^ 2) := by
  have hg_diff : DifferentiableOn ℂ (f ∘ cn1EquivComplex.symm)
      (Metric.ball (cn1EquivComplex z) R) :=
    (hf_diff.mono hsub).comp cn1EquivComplex.symm.differentiable.differentiableOn
      (fun w hw => by
        simpa [← cn1EquivComplex.symm.dist_map w (cn1EquivComplex z)] using hw)
  have hf_int_Ω : IntegrableOn (fun x => ‖f x‖ ^ 2) Ω volume := by
    simpa [IntegrableOn] using hf_lp.integrable_norm_pow (by norm_num)
  have hg_int : IntegrableOn (fun w => ‖f (cn1EquivComplex.symm w)‖ ^ 2)
      (Metric.ball (cn1EquivComplex z) R) volume :=
    integrableOn_ball_comp_cn1EquivComplex_symm (hf_int_Ω.mono_set hsub)
  have hmv := pi_mul_sq_mul_norm_sq_le_integral_ball hR hg_diff hg_int
  have hmono : (∫ x in Metric.ball z R, ‖f x‖ ^ 2) ≤ ∫ x in Ω, ‖f x‖ ^ 2 :=
    setIntegral_mono_set hf_int_Ω (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (Filter.Eventually.of_forall hsub)
  simp only [Function.comp_apply, cn1EquivComplex.symm_apply_apply] at hmv
  rw [setIntegral_ball_comp_cn1EquivComplex_symm] at hmv
  rw [le_div_iff₀' (by positivity)]
  exact hmv.trans (hmono.trans hf_int)

private lemma bergmanKernelDiag_bddAbove_cn1 {Ω : Set (Cn 1)} {z : Cn 1} {R : ℝ}
    (hR : 0 < R) (hsub : Metric.ball z R ⊆ Ω) :
    BddAbove {r : ℝ | ∃ f : Cn 1 → ℂ, DifferentiableOn ℂ f Ω ∧ MemLp f 2 (volume.restrict Ω) ∧
      (∫ x in Ω, ‖f x‖ ^ 2) ≤ 1 ∧ r = ‖f z‖ ^ 2} :=
  ⟨1 / (Real.pi * R ^ 2), fun _ ⟨_, hf_diff, hf_lp, hf_int, hreq⟩ =>
    hreq ▸ norm_sq_le_inv_pi_sq_of_ball_subset hR hsub hf_diff hf_lp hf_int⟩

/-- **General Cauchy upper bound on `Cn 1`:** if `Metric.ball z R ⊆ Ω` (`R > 0`), then
`bergmanKernelDiag Ω z ≤ 1 / (Real.pi * R ^ 2)`. -/
theorem bergmanKernelDiag_le_inv_pi_sq {Ω : Set (Cn 1)} {z : Cn 1} {R : ℝ}
    (hR : 0 < R) (hsub : Metric.ball z R ⊆ Ω) :
    bergmanKernelDiag Ω z ≤ 1 / (Real.pi * R ^ 2) := by
  unfold bergmanKernelDiag
  refine csSup_le ⟨0, 0, differentiableOn_const 0, MemLp.zero, by simp, by simp⟩ ?_
  rintro _ ⟨f, hf_diff, hf_lp, hf_int, rfl⟩
  exact norm_sq_le_inv_pi_sq_of_ball_subset hR hsub hf_diff hf_lp hf_int

/-- **Lower bound on a disc `Metric.ball c R ⊆ Cn 1`:** `1 / (π R²) ≤ bergmanKernelDiag (ball c R) z`
for every `z ∈ Metric.ball c R`. -/
theorem inv_pi_sq_le_bergmanKernelDiag_ball {c z : Cn 1} {R : ℝ}
    (hz : z ∈ Metric.ball c R) :
    1 / (Real.pi * R ^ 2) ≤ bergmanKernelDiag (Metric.ball c R) z := by
  have hR : 0 < R := dist_nonneg.trans_lt hz
  have hvol : volume (Metric.ball c R) = ENNReal.ofReal (Real.pi * R ^ 2) := by
    have hpre : cn1EquivComplex ⁻¹' Metric.ball (cn1EquivComplex c) R = Metric.ball c R := by
      ext x; simp [mem_ball]
    rw [← hpre, measurePreserving_cn1EquivComplex.measure_preimage
      measurableSet_ball.nullMeasurableSet, volume_complex_ball _ hR]
  have : IsFiniteMeasure (volume.restrict (Metric.ball c R)) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.ofReal_lt_top⟩
  have hrad : 0 < R - dist z c := sub_pos.mpr hz
  have hsub : Metric.ball z (R - dist z c) ⊆ Metric.ball c R :=
    Metric.ball_subset_ball' (by linarith)
  refine le_csSup (bergmanKernelDiag_bddAbove_cn1 hrad hsub) ?_
  let A : ℂ := ((1 / Real.sqrt (Real.pi * R ^ 2) : ℝ) : ℂ)
  have hnormA : ‖A‖ ^ 2 = 1 / (Real.pi * R ^ 2) := by
    have hpos : 0 < Real.sqrt (Real.pi * R ^ 2) := Real.sqrt_pos.mpr (by positivity)
    rw [show ‖A‖ = 1 / Real.sqrt (Real.pi * R ^ 2) by
      simp [A, Complex.norm_real, abs_of_pos hpos]]
    rw [div_pow, one_pow, Real.sq_sqrt (by positivity)]
  refine ⟨fun _ => A, differentiableOn_const A, memLp_const A, ?_, hnormA.symm⟩
  simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
    measureReal_def, hvol, smul_eq_mul, hnormA]
  rw [ENNReal.toReal_ofReal (by positivity), mul_one_div_cancel (by positivity)]

/-- **Exact value at the center of any disc `Metric.ball c R ⊆ Cn 1` (`R > 0`):**
`bergmanKernelDiag (Metric.ball c R) c = 1 / (Real.pi * R ^ 2)`. -/
theorem bergmanKernelDiag_ball_center (c : Cn 1) {R : ℝ} (hR : 0 < R) :
    bergmanKernelDiag (Metric.ball c R) c = 1 / (Real.pi * R ^ 2) :=
  le_antisymm (bergmanKernelDiag_le_inv_pi_sq hR Subset.rfl)
    (inv_pi_sq_le_bergmanKernelDiag_ball (Metric.mem_ball_self hR))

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

private noncomputable def mobiusDisc (a ζ : ℂ) : ℂ :=
  (ζ + a) / (1 + starRingEnd ℂ a * ζ)

private noncomputable def mobiusDeriv (a ζ : ℂ) : ℂ :=
  ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ a * ζ) ^ 2

private noncomputable def bergmanExtremalDisc (a w : ℂ) : ℂ :=
  ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / ((Real.sqrt Real.pi : ℂ) * (1 - starRingEnd ℂ a * w) ^ 2)

private lemma mobiusDisc_denom_ne_zero {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ‖ζ‖ < 1) :
    1 + starRingEnd ℂ a * ζ ≠ 0 := by
  intro h0
  have h1 : starRingEnd ℂ a * ζ = -1 := eq_neg_of_add_eq_zero_right h0
  have hnorm : ‖starRingEnd ℂ a * ζ‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_mul, RCLike.norm_conj] at hnorm
  have hlt : ‖a‖ * ‖ζ‖ < 1 * 1 := mul_lt_mul'' ha hζ (norm_nonneg a) (norm_nonneg ζ)
  linarith

private lemma mobiusDisc_mapsTo {a : ℂ} (ha : ‖a‖ < 1) :
    MapsTo (mobiusDisc a) (Metric.ball 0 1) (Metric.ball 0 1) := by
  intro ζ hζ
  rw [mem_ball_zero_iff] at hζ ⊢
  have hden : 1 + starRingEnd ℂ a * ζ ≠ 0 := mobiusDisc_denom_ne_zero ha hζ
  rw [mobiusDisc, norm_div, div_lt_one (norm_pos_iff.mpr hden)]
  have hsq_a : Complex.normSq a < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg a]
  have hsq_ζ : Complex.normSq ζ < 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg ζ]
  have hid : Complex.normSq (1 + starRingEnd ℂ a * ζ) - Complex.normSq (ζ + a) =
      (1 - Complex.normSq a) * (1 - Complex.normSq ζ) := by
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  have hlt_sq : Complex.normSq (ζ + a) < Complex.normSq (1 + starRingEnd ℂ a * ζ) := by
    nlinarith [hid]
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at hlt_sq
  nlinarith [norm_nonneg (ζ + a), norm_nonneg (1 + starRingEnd ℂ a * ζ)]

private lemma mobiusDisc_involution {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    mobiusDisc (-a) (mobiusDisc a ζ) = ζ := by
  have hζ' : ‖ζ‖ < 1 := by simpa using hζ
  have hden1 : 1 + starRingEnd ℂ a * ζ ≠ 0 := mobiusDisc_denom_ne_zero ha hζ'
  have hden1' : 1 + ζ * starRingEnd ℂ a ≠ 0 := by rwa [mul_comm]
  have hden2 : 1 + starRingEnd ℂ (-a) * mobiusDisc a ζ ≠ 0 :=
    mobiusDisc_denom_ne_zero (by simpa using ha) (by simpa using mobiusDisc_mapsTo ha hζ)
  rw [mobiusDisc, div_eq_iff hden2]
  rw [mobiusDisc, map_neg]
  field_simp [hden1, hden1']
  ring

private lemma mobiusDisc_image_eq_ball {a : ℂ} (ha : ‖a‖ < 1) :
    mobiusDisc a '' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : ℂ) 1 := by
  refine Subset.antisymm (image_subset_iff.mpr (mobiusDisc_mapsTo ha)) fun w hw => ?_
  refine ⟨mobiusDisc (-a) w, mobiusDisc_mapsTo (by simpa using ha) hw, ?_⟩
  simpa using mobiusDisc_involution (a := -a) (by simpa using ha) hw

private lemma mobiusDisc_injOn {a : ℂ} (ha : ‖a‖ < 1) :
    InjOn (mobiusDisc a) (Metric.ball (0 : ℂ) 1) := by
  intro x hx y hy hxy
  have := congrArg (mobiusDisc (-a)) hxy
  rwa [mobiusDisc_involution ha hx, mobiusDisc_involution ha hy] at this

private lemma hasDerivAt_mobiusDisc {a ζ : ℂ} (ha : ‖a‖ < 1) (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    HasDerivAt (mobiusDisc a) (mobiusDeriv a ζ) ζ := by
  have hden : 1 + starRingEnd ℂ a * ζ ≠ 0 := mobiusDisc_denom_ne_zero ha (by simpa using hζ)
  unfold mobiusDisc mobiusDeriv
  have hnum : HasDerivAt (fun w : ℂ => w + a) 1 ζ := (hasDerivAt_id ζ).add_const a
  have hden_d : HasDerivAt (fun w : ℂ => 1 + starRingEnd ℂ a * w) (starRingEnd ℂ a) ζ := by
    simpa using ((hasDerivAt_id ζ).const_mul (starRingEnd ℂ a)).const_add (1 : ℂ)
  convert hnum.div hden_d hden using 1
  congr 1
  have hconj_mul : a * starRingEnd ℂ a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast at hconj_mul ⊢
  rw [← hconj_mul]
  ring

private lemma mobiusDeriv_mul_bergmanExtremalDisc {a ζ : ℂ} (ha : ‖a‖ < 1)
    (hζ : ζ ∈ Metric.ball (0 : ℂ) 1) :
    mobiusDeriv a ζ * bergmanExtremalDisc a (mobiusDisc a ζ) =
      1 / (Real.sqrt Real.pi : ℂ) := by
  have hden : 1 + starRingEnd ℂ a * ζ ≠ 0 := mobiusDisc_denom_ne_zero ha (by simpa using hζ)
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1a_c : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1a.ne'
  have hsqrt_c : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hsub_id : 1 - starRingEnd ℂ a * mobiusDisc a ζ =
      ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + starRingEnd ℂ a * ζ) := by
    rw [mobiusDisc]
    have hconj_mul : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    field_simp [hden]
    push_cast at hconj_mul ⊢
    rw [← hconj_mul]
    ring
  rw [mobiusDeriv, bergmanExtremalDisc, hsub_id]
  field_simp [hden, h1a_c, hsqrt_c]

private lemma bergmanKernelDiag_unitDisc_le {z : Cn 1} (hz : z ∈ Metric.ball (0 : Cn 1) 1) :
    bergmanKernelDiag (Metric.ball (0 : Cn 1) 1) z ≤
      1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2) := by
  let a : ℂ := cn1EquivComplex z
  have ha_norm : ‖a‖ = ‖z‖ := cn1EquivComplex.norm_map z
  have ha : ‖a‖ < 1 := by simpa [ha_norm] using hz
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hfderiv : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasFDerivWithinAt (mobiusDisc a) (mobiusDeriv a ζ • (1 : ℂ →L[ℝ] ℂ)) (Metric.ball 0 1) ζ :=
    fun ζ hζ => (hasDerivAt_mobiusDisc ha hζ).complexToReal_fderiv.hasFDerivWithinAt
  have hdet : ∀ ζ : ℂ,
      |((mobiusDeriv a ζ • (1 : ℂ →L[ℝ] ℂ)) : ℂ →L[ℝ] ℂ).det| = ‖mobiusDeriv a ζ‖ ^ 2 :=
    fun ζ => by
      change |LinearMap.det ((mobiusDeriv a ζ • (1 : ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ)| = _
      rw [det_complex_smul_id, abs_of_nonneg (sq_nonneg _)]
  unfold bergmanKernelDiag
  refine csSup_le ⟨0, 0, differentiableOn_const 0, MemLp.zero, by simp, by simp⟩ ?_
  rintro _ ⟨f, hf_diff, hf_lp, hf_int, rfl⟩
  have hF_diff : DifferentiableOn ℂ (f ∘ cn1EquivComplex.symm) (Metric.ball 0 1) :=
    hf_diff.comp cn1EquivComplex.symm.differentiable.differentiableOn
      (fun w hw => by simpa [mem_ball] using hw)
  have hf_int1 : IntegrableOn (fun x => ‖f x‖ ^ 2) (Metric.ball (0 : Cn 1) 1) volume := by
    simpa [IntegrableOn] using hf_lp.integrable_norm_pow (by norm_num)
  have hF_int : IntegrableOn (fun w => ‖f (cn1EquivComplex.symm w)‖ ^ 2)
      (Metric.ball (0 : ℂ) 1) volume := by
    simpa using integrableOn_ball_comp_cn1EquivComplex_symm hf_int1
  have hF_int_le : (∫ w in Metric.ball (0 : ℂ) 1, ‖f (cn1EquivComplex.symm w)‖ ^ 2) ≤ 1 := by
    have heq := setIntegral_ball_comp_cn1EquivComplex_symm f 0 1
    simp only [map_zero] at heq
    exact heq.trans_le hf_int
  let H : ℂ → ℂ := fun ζ => f (cn1EquivComplex.symm (mobiusDisc a ζ)) * mobiusDeriv a ζ
  have hH_diff : DifferentiableOn ℂ H (Metric.ball (0 : ℂ) 1) := by
    refine (hF_diff.comp
      (fun ζ hζ => (hasDerivAt_mobiusDisc ha hζ).differentiableAt.differentiableWithinAt)
      (mobiusDisc_mapsTo ha)).mul ?_
    intro ζ hζ
    unfold mobiusDeriv
    refine DifferentiableWithinAt.div (differentiableWithinAt_const _) ?_
      (pow_ne_zero 2 (mobiusDisc_denom_ne_zero ha (by simpa using hζ)))
    exact ((differentiableWithinAt_const _).add
      ((differentiableWithinAt_const _).mul differentiableWithinAt_id)).pow 2
  have hH_norm_sq : ∀ ζ, ‖H ζ‖ ^ 2 =
      |((mobiusDeriv a ζ • (1 : ℂ →L[ℝ] ℂ)) : ℂ →L[ℝ] ℂ).det| •
        ‖f (cn1EquivComplex.symm (mobiusDisc a ζ))‖ ^ 2 := by
    intro ζ
    rw [hdet ζ, smul_eq_mul]
    dsimp only [H]
    rw [norm_mul, mul_pow, mul_comm]
  have hH_int : IntegrableOn (fun ζ => ‖H ζ‖ ^ 2) (Metric.ball (0 : ℂ) 1) volume := by
    simp_rw [hH_norm_sq]
    rw [← integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume measurableSet_ball
      hfderiv (mobiusDisc_injOn ha) (fun w => ‖f (cn1EquivComplex.symm w)‖ ^ 2),
      mobiusDisc_image_eq_ball ha]
    exact hF_int
  have hH_eq_F : (∫ ζ in Metric.ball (0 : ℂ) 1, ‖H ζ‖ ^ 2) =
      ∫ w in Metric.ball (0 : ℂ) 1, ‖f (cn1EquivComplex.symm w)‖ ^ 2 := by
    simp_rw [hH_norm_sq]
    rw [← integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
      hfderiv (mobiusDisc_injOn ha) (fun w => ‖f (cn1EquivComplex.symm w)‖ ^ 2),
      mobiusDisc_image_eq_ball ha]
  have hmv := pi_mul_sq_mul_norm_sq_le_integral_ball zero_lt_one hH_diff hH_int
  have hH0 : ‖H 0‖ ^ 2 = ‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2 := by
    have hm0 : mobiusDisc a 0 = a := by simp [mobiusDisc]
    have hd0 : mobiusDeriv a 0 = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by simp [mobiusDeriv]
    have hfa : f (cn1EquivComplex.symm a) = f z := by simp [a]
    dsimp only [H]
    rw [hm0, hfa, hd0, norm_mul, mul_pow, Complex.norm_of_nonneg h1a.le, ha_norm]
  rw [one_pow, mul_one, hH0, hH_eq_F] at hmv
  have hle1 : Real.pi * (‖f z‖ ^ 2 * (1 - ‖z‖ ^ 2) ^ 2) ≤ 1 := hmv.trans hF_int_le
  rw [le_div_iff₀' (by rw [← ha_norm]; positivity)]
  linarith

private lemma bergmanKernelDiag_unitDisc_ge {z : Cn 1} (hz : z ∈ Metric.ball (0 : Cn 1) 1) :
    1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2) ≤
      bergmanKernelDiag (Metric.ball (0 : Cn 1) 1) z := by
  let a : ℂ := cn1EquivComplex z
  have ha_norm : ‖a‖ = ‖z‖ := cn1EquivComplex.norm_map z
  have ha : ‖a‖ < 1 := by simpa [ha_norm] using hz
  have h1a : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have hfderiv : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
      HasFDerivWithinAt (mobiusDisc a) (mobiusDeriv a ζ • (1 : ℂ →L[ℝ] ℂ)) (Metric.ball 0 1) ζ :=
    fun ζ hζ => (hasDerivAt_mobiusDisc ha hζ).complexToReal_fderiv.hasFDerivWithinAt
  have hdet : ∀ ζ : ℂ,
      |((mobiusDeriv a ζ • (1 : ℂ →L[ℝ] ℂ)) : ℂ →L[ℝ] ℂ).det| = ‖mobiusDeriv a ζ‖ ^ 2 :=
    fun ζ => by
      change |LinearMap.det ((mobiusDeriv a ζ • (1 : ℂ →L[ℝ] ℂ)) : ℂ →ₗ[ℝ] ℂ)| = _
      rw [det_complex_smul_id, abs_of_nonneg (sq_nonneg _)]
  have hrad : 0 < 1 - dist z 0 := sub_pos.mpr hz
  have hsub : Metric.ball z (1 - dist z 0) ⊆ Metric.ball (0 : Cn 1) 1 :=
    Metric.ball_subset_ball' (by linarith)
  refine le_csSup (bergmanKernelDiag_bddAbove_cn1 hrad hsub) ?_
  let f : Cn 1 → ℂ := bergmanExtremalDisc a ∘ cn1EquivComplex
  have hg_den : ∀ w ∈ Metric.closedBall (0 : ℂ) 1, 1 - starRingEnd ℂ a * w ≠ 0 := by
    intro w hw h0
    rw [mem_closedBall_zero_iff] at hw
    have h1 : starRingEnd ℂ a * w = 1 := (sub_eq_zero.mp h0).symm
    have hnorm : ‖starRingEnd ℂ a * w‖ = 1 := by rw [h1, norm_one]
    rw [norm_mul, RCLike.norm_conj] at hnorm
    have hle : ‖a‖ * ‖w‖ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hw (norm_nonneg a)
    linarith
  have hg_cont : ContinuousOn (bergmanExtremalDisc a) (Metric.closedBall (0 : ℂ) 1) := by
    unfold bergmanExtremalDisc
    refine ContinuousOn.div continuousOn_const ?_ fun w hw =>
      mul_ne_zero (by exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos)
        (pow_ne_zero 2 (hg_den w hw))
    exact continuousOn_const.mul
      ((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).pow 2)
  have hg_diff : DifferentiableOn ℂ (bergmanExtremalDisc a) (Metric.ball (0 : ℂ) 1) := by
    intro w hw
    unfold bergmanExtremalDisc
    refine DifferentiableWithinAt.div (differentiableWithinAt_const _) ?_
      (mul_ne_zero (by exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos)
        (pow_ne_zero 2 (hg_den w (Metric.ball_subset_closedBall hw))))
    exact (differentiableWithinAt_const _).mul (((differentiableWithinAt_const _).sub
      ((differentiableWithinAt_const _).mul differentiableWithinAt_id)).pow 2)
  have hf_diff : DifferentiableOn ℂ f (Metric.ball (0 : Cn 1) 1) :=
    hg_diff.comp cn1EquivComplex.differentiable.differentiableOn
      (fun x hx => by simpa [mem_ball] using hx)
  have hf_cont_closed : ContinuousOn f (Metric.closedBall (0 : Cn 1) 1) :=
    hg_cont.comp cn1EquivComplex.continuous.continuousOn
      (fun x hx => by simpa [mem_closedBall] using hx)
  have hvol : volume (Metric.ball (0 : Cn 1) 1) = ENNReal.ofReal Real.pi := by
    have hpre : cn1EquivComplex ⁻¹' Metric.ball (0 : ℂ) 1 = Metric.ball (0 : Cn 1) 1 := by
      ext x; simp [mem_ball]
    rw [← hpre, measurePreserving_cn1EquivComplex.measure_preimage
      measurableSet_ball.nullMeasurableSet, volume_complex_ball 0 zero_lt_one, one_pow, mul_one]
  have : IsFiniteMeasure (volume.restrict (Metric.ball (0 : Cn 1) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ, hvol]; exact ENNReal.ofReal_lt_top⟩
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Cn 1) 1).bddAbove_image hf_cont_closed.norm
  have hf_lp : MemLp f 2 (volume.restrict (Metric.ball (0 : Cn 1) 1)) := by
    refine MemLp.of_bound ?_ C ?_
    · exact (hf_cont_closed.mono Metric.ball_subset_closedBall).aestronglyMeasurable
        measurableSet_ball
    · rw [ae_restrict_iff' measurableSet_ball]
      exact Filter.Eventually.of_forall fun x hx =>
        hC ⟨x, Metric.ball_subset_closedBall hx, rfl⟩
  have h_int_eq_one : (∫ x in Metric.ball (0 : Cn 1) 1, ‖f x‖ ^ 2) = 1 := by
    have heq1 : (∫ x in Metric.ball (0 : Cn 1) 1, ‖f x‖ ^ 2) =
        ∫ w in Metric.ball (0 : ℂ) 1, ‖bergmanExtremalDisc a w‖ ^ 2 := by
      have h := (setIntegral_ball_comp_cn1EquivComplex_symm f 0 1).symm
      simpa [f] using h
    rw [heq1, ← mobiusDisc_image_eq_ball ha,
      integral_image_eq_integral_abs_det_fderiv_smul volume measurableSet_ball
        hfderiv (mobiusDisc_injOn ha)]
    have h_integrand : ∀ ζ ∈ Metric.ball (0 : ℂ) 1,
        |((mobiusDeriv a ζ • (1 : ℂ →L[ℝ] ℂ)) : ℂ →L[ℝ] ℂ).det| •
          ‖bergmanExtremalDisc a (mobiusDisc a ζ)‖ ^ 2 = 1 / Real.pi := by
      intro ζ hζ
      rw [hdet ζ, smul_eq_mul, ← mul_pow, ← norm_mul, mobiusDeriv_mul_bergmanExtremalDisc ha hζ,
        norm_div, norm_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        div_pow, one_pow, Real.sq_sqrt Real.pi_pos.le]
    rw [setIntegral_congr_fun measurableSet_ball h_integrand]
    simp only [integral_const, MeasurableSet.univ, Measure.restrict_apply, univ_inter,
      measureReal_def, volume_complex_ball 0 zero_lt_one, one_pow, mul_one, smul_eq_mul]
    rw [ENNReal.toReal_ofReal Real.pi_pos.le, mul_one_div_cancel Real.pi_pos.ne']
  refine ⟨f, hf_diff, hf_lp, h_int_eq_one.le, ?_⟩
  have hfz : f z = (1 : ℂ) / ((Real.sqrt Real.pi : ℂ) * ((1 - ‖a‖ ^ 2 : ℝ) : ℂ)) := by
    have h1a_c : ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h1a.ne'
    have hsqrt_c : (Real.sqrt Real.pi : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr Real.pi_pos
    have hconj_mul : starRingEnd ℂ a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    change bergmanExtremalDisc a a = _
    unfold bergmanExtremalDisc
    rw [hconj_mul]
    have hcast : (1 : ℂ) - ((‖a‖ ^ 2 : ℝ) : ℂ) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hcast]
    field_simp [h1a_c, hsqrt_c]
  rw [hfz, norm_div, norm_one, norm_mul,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_of_nonneg h1a.le,
    div_pow, one_pow, mul_pow, Real.sq_sqrt Real.pi_pos.le, ha_norm]

/-- **Unit disc Bergman kernel diagonal formula:**
for every `z ∈ Metric.ball (0 : Cn 1) 1`,
`bergmanKernelDiag (Metric.ball (0 : Cn 1) 1) z = 1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)`. -/
theorem bergmanKernelDiag_unitDisc {z : Cn 1} (hz : z ∈ Metric.ball (0 : Cn 1) 1) :
    bergmanKernelDiag (Metric.ball (0 : Cn 1) 1) z =
      1 / (Real.pi * (1 - ‖z‖ ^ 2) ^ 2) :=
  le_antisymm (bergmanKernelDiag_unitDisc_le hz) (bergmanKernelDiag_unitDisc_ge hz)

end SanityDiscs

end CConvexGromov
