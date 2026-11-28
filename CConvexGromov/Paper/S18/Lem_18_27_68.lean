import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Standard.KohnNirenberg.K56Ops
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_33
import CConvexGromov.Paper.S18.Lem_18_27_34
import CConvexGromov.Paper.S18.Lem_18_27_49
import CConvexGromov.Paper.S18.Lem_18_27_58
import CConvexGromov.Paper.S18.Lem_18_27_61
import CConvexGromov.Paper.S18.Lem_18_27_64
import CConvexGromov.Foundations.Pluripotential

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.68 (K2.20, old node 21, `lem:K2-dbar-v`): `v ∈ Dom ∂̄`

Kohn–Nirenberg boundary regularity step. Objects (`ǔ = uY`): `v := χ₂ T̃ (χ₁ ǔ)` and
`ζ^v := cutΩ (χ₂ R₃((Ďχ₁)∧ǔ) − χ₂ R₂(χ₁ǔ) + (Ďχ₂)∧T̃(χ₁ǔ))`
(`cutΩ = k2CutOmegaForm S D`, `(Ďθ)∧z = k2DbarYWedge S θ z`). In (a) `R₂, R₃` satisfy the pairing
identities 55(i), 56(i); in (b) only their bounds 55(ii), 56(ii) are used and assumed.

Proof: (a) 58(b) with `θ = χ₁` (and `χ₁ · 0 = 0` by 30(a)); 61 with
`(θ, K) := (χ₂, tsupport χ₁)`. (b) 30(c) (`‖cutΩ u‖ ≤ ‖u‖`), 30(a) (`|χ₂| ≤ 1`), the wedge bound
`k56_norm_sq_wedgeL2_le` with `A = Σ_k sup |Ď_kχ₂|` (33(c)), the admissibility bounds, 49, 64.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap

/-- `mulFn φ w` vanishes a.e. off a measurable set outside of which `φ` vanishes. -/
lemma k68_mulFn_ae_zero {n : ℕ} (φ : Cn n → ℂ) {U : Set (Cn n)} (hU : MeasurableSet U)
    (hφ : ∀ y ∉ U, φ y = 0) (w : L2Fn n) :
    ((mulFn φ w : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Uᶜ] 0 := by
  unfold mulFn
  split_ifs with hm
  · filter_upwards [ae_restrict_of_ae hm.coeFn_toLp, ae_restrict_mem hU.compl] with x hx hxU
    rw [hx, hφ x hxU, zero_mul, Pi.zero_apply]
  · exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)

/-- `Ď_k θ` vanishes off `tsupport θ`. -/
lemma k68_dbarY_eq_zero {n : ℕ} (S : ShearData n) (k : Fin n) (θ : Cn n → ℂ) {y : Cn n}
    (hy : y ∉ tsupport θ) : dbarY S k θ y = 0 := by
  have h0 : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport ℝ hy
  simp [dbarY, tanDbar, h0]

/-- `θ u` is supported in `tsupport θ`. -/
lemma k68_supportedIn_mulForm {n q : ℕ} (θ : Cn n → ℂ) (u : L2Form n q) :
    SupportedIn (tsupport θ) (mulForm θ u) := fun I => by
  rw [mulForm_ofLp]
  exact k68_mulFn_ae_zero θ (isClosed_tsupport θ).measurableSet
    (fun y hy => image_eq_zero_of_notMem_tsupport hy) _

/-- `(Ďθ) ∧ z` is supported in `tsupport θ`. -/
lemma k68_supportedIn_wedge {n : ℕ} (S : ShearData n) (θ : Cn n → ℂ) (z : L2Form n 1) :
    SupportedIn (tsupport θ) (k2DbarYWedge S θ z) := by
  have hm : MeasurableSet (tsupport θ) := (isClosed_tsupport θ).measurableSet
  rw [k2_supportedIn_two_iff]
  intro j k
  simp only [k2DbarYWedge, k2d_k2Coeff2_wedgeL2]
  have h1 := k68_mulFn_ae_zero _ hm (fun y hy => k68_dbarY_eq_zero S j θ hy) (z.ofLp (singleIdx k))
  have h2 := k68_mulFn_ae_zero _ hm (fun y hy => k68_dbarY_eq_zero S k θ hy) (z.ofLp (singleIdx j))
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (mulFn (dbarY S j θ) (z.ofLp (singleIdx k)))
    (mulFn (dbarY S k θ) (z.ofLp (singleIdx j)))), h1, h2] with x hx hx1 hx2
  rw [hx, Pi.sub_apply, hx1, hx2, Pi.zero_apply, sub_zero]

/-- A cutoff with values in `[0, 1]` has norm `≤ 1`. -/
lemma k68_norm_le_one {n : ℕ} {θ : Cn n → ℂ} (h : ∀ y, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ θ y = t)
    (y : Cn n) : ‖θ y‖ ≤ 1 := by
  obtain ⟨t, ht0, ht1, ht⟩ := h y
  rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
  exact ht1

/-- `(x + y + z)² ≤ 3 (x² + y² + z²)`. -/
lemma k68_sq_add3 (x y z : ℝ) : (x + y + z) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2 + z ^ 2) := by
  nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (x - z)]

/-- Node 18.27.68.
(a) Let `δ > 0`, `R₂, R₃` satisfy 55(i), 56(i), `ǔ` vanish off `Ω` with
`IsDbar D (pullForm ǔ) (pullForm 0)`. Then `IsDbar D (pullForm v) (pullForm ζ^v)`.
(b) For all `C₂', C₃' ≥ 0` there is `C ≥ 0` such that for every `δ > 0`, every `R₂, R₃` with
`ofReal ‖R₂ z‖² ≤ ofReal C₂' · tanNormSqForm z`, `ofReal ‖R₃ ζ‖² ≤ ofReal C₃' · tanNormSqForm ζ`, and
every `ǔ`: `ofReal ‖ζ^v‖² ≤ ofReal C · tanNormSqForm e s (χ₂ ǔ)`. -/
theorem lem_18_27_68 {n : ℕ} (S : ShearData n) (D : Set (Cn n)) (hpc : IsPseudoconvex D)
    (p : Cn n) (r : ℝ) (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (χ : Cn n → ℂ) (hχ : IsTestFn (Metric.ball p r) χ)
    (Ξ : K2Cutoffs S p r χ) :
    -- (a)
    (∀ δ : ℝ, 0 < δ →
      ∀ (R₂ : L2Form n 1 →L[ℂ] L2Form n 2) (R₃ : L2Form n 2 →L[ℂ] L2Form n 2),
      (∀ (z : L2Form n 1) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)), (∀ j k, Θ k j = -Θ j k) →
        pair1 z (fun k => ⇑(k2TtCl S s δ (deltaTildeYS S Θ) k)) =
          pair1 z (fun k => ⇑(deltaTildeYS S (k2ThetaPrimeS S s δ Θ) k)) +
            pair2 (R₂ z) (fun j k => ⇑(Θ j k))) →
      (∀ (ζ : L2Form n 2) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)), (∀ j k, Θ k j = -Θ j k) →
        pair2 ζ (fun j k => ⇑(k2ThetaPrimeS S s δ Θ j k)) =
          pair2 (R₃ ζ) (fun j k => ⇑(Θ j k))) →
      ∀ uY : L2Form n 1, SupportedIn (k2Omega S D) uY →
        IsDbar D (S.pullForm uY) (S.pullForm 0) →
        IsDbar D (S.pullForm (mulForm Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY))))
          (S.pullForm (k2CutOmegaForm S D
            (mulForm Ξ.χ₂ (R₃ (k2DbarYWedge S Ξ.χ₁ uY)) - mulForm Ξ.χ₂ (R₂ (mulForm Ξ.χ₁ uY)) +
              k2DbarYWedge S Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY)))))) ∧
    -- (b)
    (∀ C₂' C₃' : ℝ, 0 ≤ C₂' → 0 ≤ C₃' → ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ (R₂ : L2Form n 1 →L[ℂ] L2Form n 2) (R₃ : L2Form n 2 →L[ℂ] L2Form n 2),
      (∀ z : L2Form n 1, ENNReal.ofReal (‖R₂ z‖ ^ 2) ≤
        ENNReal.ofReal C₂' * tanNormSqForm S.e s z) →
      (∀ ζ : L2Form n 2, ENNReal.ofReal (‖R₃ ζ‖ ^ 2) ≤
        ENNReal.ofReal C₃' * tanNormSqForm S.e s ζ) →
      ∀ uY : L2Form n 1,
        ENNReal.ofReal (‖k2CutOmegaForm S D
            (mulForm Ξ.χ₂ (R₃ (k2DbarYWedge S Ξ.χ₁ uY)) - mulForm Ξ.χ₂ (R₂ (mulForm Ξ.χ₁ uY)) +
              k2DbarYWedge S Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY)))‖ ^ 2) ≤
          ENNReal.ofReal C * tanNormSqForm S.e s (mulForm Ξ.χ₂ uY)) := by
  refine ⟨fun δ hδ R₂ R₃ hR₂ hR₃ uY huY hdb => ?_, fun C₂ C₃ hC₂ hC₃ => ?_⟩
  · -- (a): 58(b) with `θ = χ₁`, then 61 with `(θ, K) := (χ₂, tsupport χ₁)`
    have h0 : mulForm Ξ.χ₁ (0 : L2Form n 2) = 0 := by
      have h := ((lem_18_27_30 S).1.2.1 Ξ.χ₁ 1 Ξ.smooth₁.continuous.aestronglyMeasurable
        (k68_norm_le_one Ξ.mem_unit₁)).2.2.2.2.2 2 0
      rw [norm_zero, mul_zero] at h
      exact norm_le_zero_iff.mp h
    have h58 := (lem_18_27_58 S D Ξ.χ₁ Ξ.smooth₁ Ξ.compact₁).2 uY 0 huY hdb
    rw [h0, zero_add] at h58
    exact (lem_18_27_61 S D hpc p r G hG hr hs0 hs1 hδ R₂ R₃ hR₂ hR₃ Ξ.χ₂ Ξ.smooth₂
      Ξ.compact₂ Ξ.tsupport₂ (tsupport Ξ.χ₁) Ξ.compact₁.isCompact Ξ.tsupport₁ (mulForm Ξ.χ₁ uY)
      (k2DbarYWedge S Ξ.χ₁ uY) (k68_supportedIn_mulForm _ _) h58.1
      (k68_supportedIn_wedge S _ _) h58.2).2
  · -- (b): `‖ζ^v‖² ≤ 3(‖R₃((Ďχ₁)∧ǔ)‖² + ‖R₂(χ₁ǔ)‖² + 4n²A²‖T̃(χ₁ǔ)‖²)`, then the
    -- admissibility bounds, 49 and 64
    obtain ⟨C64, hC64, h64⟩ := lem_18_27_64 S p r hs0 hs1 χ hχ Ξ
    obtain ⟨C49, hC49, h49b⟩ := (lem_18_27_49 S p hs0 hs1).1
    have hΩm := ((lem_18_27_34 S p r).1.2.1 D hpc).2
    obtain ⟨-, -, -, -, -, -, -, hcut, -, -, -⟩ := (lem_18_27_30 S).2.2.1 D hΩm
    have hd2 := fun k => (lem_18_27_33 S).2.2.1 Ξ.χ₂ Ξ.smooth₂ Ξ.compact₂ k
    have hAk : ∀ k, ∃ A, ∀ y, ‖dbarY S k Ξ.χ₂ y‖ ≤ A := fun k =>
      (hd2 k).1.continuous.bounded_above_of_compact_support (hd2 k).2.1
    choose Ak hAk using hAk
    have hA : ∀ j x, ‖dbarY S j Ξ.χ₂ x‖ ≤ ∑ k, |Ak k| := fun j x =>
      (hAk j x).trans ((le_abs_self _).trans (Finset.single_le_sum
        (f := fun k => |Ak k|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)))
    have hK0 : 0 ≤ 4 * (n : ℝ) ^ 2 * (∑ k, |Ak k|) ^ 2 := by positivity
    have hKC : 0 ≤ 4 * (n : ℝ) ^ 2 * (∑ k, |Ak k|) ^ 2 * C49 := by positivity
    refine ⟨3 * (C₃ + C₂ + 4 * (n : ℝ) ^ 2 * (∑ k, |Ak k|) ^ 2 * C49) * C64, by positivity,
      fun δ hδ R₂ R₃ hR₂b hR₃b uY => ?_⟩
    have hχ₂m := (lem_18_27_30 S).1.2.1 Ξ.χ₂ 1 Ξ.smooth₂.continuous.aestronglyMeasurable
      (k68_norm_le_one Ξ.mem_unit₂)
    have ha : ‖mulForm Ξ.χ₂ (R₃ (k2DbarYWedge S Ξ.χ₁ uY))‖ ≤ ‖R₃ (k2DbarYWedge S Ξ.χ₁ uY)‖ := by
      simpa using hχ₂m.2.2.2.2.2 2 (R₃ (k2DbarYWedge S Ξ.χ₁ uY))
    have hb : ‖mulForm Ξ.χ₂ (R₂ (mulForm Ξ.χ₁ uY))‖ ≤ ‖R₂ (mulForm Ξ.χ₁ uY)‖ := by
      simpa using hχ₂m.2.2.2.2.2 2 (R₂ (mulForm Ξ.χ₁ uY))
    have hc : ‖k2DbarYWedge S Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY))‖ ^ 2 ≤
        4 * (n : ℝ) ^ 2 * (∑ k, |Ak k|) ^ 2 * ‖k2Ttilde S s δ (mulForm Ξ.χ₁ uY)‖ ^ 2 :=
      k56_norm_sq_wedgeL2_le (fun k => dbarY S k Ξ.χ₂) (fun j => (hd2 j).1.continuous) hA _
    have hreal : ‖k2CutOmegaForm S D
          (mulForm Ξ.χ₂ (R₃ (k2DbarYWedge S Ξ.χ₁ uY)) - mulForm Ξ.χ₂ (R₂ (mulForm Ξ.χ₁ uY)) +
            k2DbarYWedge S Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY)))‖ ^ 2 ≤
        3 * (‖R₃ (k2DbarYWedge S Ξ.χ₁ uY)‖ ^ 2 + ‖R₂ (mulForm Ξ.χ₁ uY)‖ ^ 2 +
          4 * (n : ℝ) ^ 2 * (∑ k, |Ak k|) ^ 2 * ‖k2Ttilde S s δ (mulForm Ξ.χ₁ uY)‖ ^ 2) := by
      have e1 := (hcut 2 (mulForm Ξ.χ₂ (R₃ (k2DbarYWedge S Ξ.χ₁ uY)) -
          mulForm Ξ.χ₂ (R₂ (mulForm Ξ.χ₁ uY)) +
            k2DbarYWedge S Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY)))).trans
        ((norm_add_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl))
      have e2 := pow_le_pow_left₀ (norm_nonneg _) e1 2
      have e3 := k68_sq_add3 ‖mulForm Ξ.χ₂ (R₃ (k2DbarYWedge S Ξ.χ₁ uY))‖
        ‖mulForm Ξ.χ₂ (R₂ (mulForm Ξ.χ₁ uY))‖
        ‖k2DbarYWedge S Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY))‖
      have e4 := pow_le_pow_left₀ (norm_nonneg _) ha 2
      have e5 := pow_le_pow_left₀ (norm_nonneg _) hb 2
      linarith
    have h64' : tanNormSqForm S.e s (mulForm Ξ.χ₁ uY) +
        tanNormSqForm S.e s (k2DbarYWedge S Ξ.χ₁ uY) ≤
          ENNReal.ofReal C64 * tanNormSqForm S.e s (mulForm Ξ.χ₂ uY) :=
      (add_le_add le_self_add le_rfl).trans (h64 uY)
    calc _ ≤ ENNReal.ofReal (3 * (‖R₃ (k2DbarYWedge S Ξ.χ₁ uY)‖ ^ 2 +
            ‖R₂ (mulForm Ξ.χ₁ uY)‖ ^ 2 + 4 * (n : ℝ) ^ 2 * (∑ k, |Ak k|) ^ 2 *
              ‖k2Ttilde S s δ (mulForm Ξ.χ₁ uY)‖ ^ 2)) := ENNReal.ofReal_le_ofReal hreal
      _ = ENNReal.ofReal 3 * (ENNReal.ofReal (‖R₃ (k2DbarYWedge S Ξ.χ₁ uY)‖ ^ 2) +
            ENNReal.ofReal (‖R₂ (mulForm Ξ.χ₁ uY)‖ ^ 2) +
            ENNReal.ofReal (4 * (n : ℝ) ^ 2 * (∑ k, |Ak k|) ^ 2) *
              ENNReal.ofReal (‖k2Ttilde S s δ (mulForm Ξ.χ₁ uY)‖ ^ 2)) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hK0]
      _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal C₃ * tanNormSqForm S.e s (k2DbarYWedge S Ξ.χ₁ uY) +
            ENNReal.ofReal C₂ * tanNormSqForm S.e s (mulForm Ξ.χ₁ uY) +
            ENNReal.ofReal (4 * (n : ℝ) ^ 2 * (∑ k, |Ak k|) ^ 2) *
              (ENNReal.ofReal C49 * tanNormSqForm S.e s (mulForm Ξ.χ₁ uY))) := by
          gcongr
          exacts [hR₃b _, hR₂b _, h49b δ hδ _]
      _ = ENNReal.ofReal 3 * (ENNReal.ofReal C₃ * tanNormSqForm S.e s (k2DbarYWedge S Ξ.χ₁ uY) +
            ENNReal.ofReal (C₂ + 4 * (n : ℝ) ^ 2 * (∑ k, |Ak k|) ^ 2 * C49) *
              tanNormSqForm S.e s (mulForm Ξ.χ₁ uY)) := by
          rw [ENNReal.ofReal_add hC₂ hKC, ENNReal.ofReal_mul hK0]
          ring
      _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (C₃ + C₂ + 4 * (n : ℝ) ^ 2 * (∑ k, |Ak k|) ^ 2 * C49) *
            (tanNormSqForm S.e s (mulForm Ξ.χ₁ uY) +
              tanNormSqForm S.e s (k2DbarYWedge S Ξ.χ₁ uY))) := by
          refine mul_le_mul_of_nonneg_left ?_ zero_le
          rw [mul_add, add_comm (ENNReal.ofReal C₃ * _) _]
          exact add_le_add
            (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le)
            (mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (by linarith)) zero_le)
      _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal (C₃ + C₂ + 4 * (n : ℝ) ^ 2 * (∑ k, |Ak k|) ^ 2 * C49) *
            (ENNReal.ofReal C64 * tanNormSqForm S.e s (mulForm Ξ.χ₂ uY))) := by
          gcongr
      _ = _ := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num)]
          ring

end CConvexGromov.Paper
