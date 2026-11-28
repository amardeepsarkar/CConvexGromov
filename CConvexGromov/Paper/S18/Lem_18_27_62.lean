import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Paper.S18.Lem_18_27_11
import CConvexGromov.Paper.S18.Lem_18_27_12
import CConvexGromov.Paper.S18.Lem_18_27_13
import CConvexGromov.Paper.S18.Lem_18_27_14
import CConvexGromov.Paper.S18.Lem_18_27_16
import CConvexGromov.Paper.S18.Lem_18_27_35

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.62 (K2.17 x-part, old node 22, `lem:K2-base-x`): tangential regularity from the
subelliptic estimate

Kohn–Nirenberg boundary regularity step. `s` plays the role of `ε`; `hsub : SubellipticEstimate D 0 s` is the hypothesis of
`lem_18_27_5` (`∃ C > 0, ∀ u, InV D u → restrSobolevNormSq D s u ≤ ofReal (C (Qform D u + ‖u‖²))`,
`restrSobolevNormSq` the infimum of `sobolevNormSq s 0 U` over `U` agreeing with `u` a.e. on `D`).
The chart: `G : GraphChart D p` with `G.toShearData = S` (form of clause 11.17); the compact set
lies in `ball p G.r` (the only place the radius enters).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

/-- Node 18.27.62. For every compact `K ⊆ ball p G.r` there is `C > 0` such that for every
`z : L2Form n 1` with `InV D z` and `SupportedIn K z`:
`tanNormSqForm e s (pushForm z) ≤ ofReal (C (Qform D z + ‖z‖²))`. -/
theorem lem_18_27_62 {n : ℕ} (hn : 1 ≤ n) (S : ShearData n) (D : Set (Cn n)) (p : Cn n)
    (G : GraphChart D p) (hG : G.toShearData = S) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hsub : SubellipticEstimate D 0 s) (K : Set (Cn n)) (hK : IsCompact K)
    (hKr : K ⊆ Metric.ball p G.r) :
    ∃ C : ℝ, 0 < C ∧ ∀ z : L2Form n 1, InV D z → SupportedIn K z →
      tanNormSqForm S.e s (S.pushForm z) ≤ ENNReal.ofReal (C * (Qform D z + ‖z‖ ^ 2)) := by
  -- the cut-off `χ'` of 35(a), `= 1` near `K`, supported in the ball
  obtain ⟨χ', hχ's, hχ'c, hχ'B, hχ'01, V, hV, hKV, hχ'1⟩ :=
    (lem_18_27_35 S p G.r).1 K (Metric.ball p G.r) hK Metric.isOpen_ball hKr
  set a : Cn n → ℂ := fun y => (χ' y : ℂ) with ha_def
  have ha_eq : a = Complex.ofRealCLM ∘ χ' := by
    funext y; simp [ha_def]
  have ha : ContDiff ℝ ∞ a := by
    rw [ha_eq]; exact Complex.ofRealCLM.contDiff.comp hχ's
  have haM : ∀ x, ‖a x‖ ≤ 1 := by
    intro x
    simp only [ha_def, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hχ'01 x).1]
    exact (hχ'01 x).2
  have hac : HasCompactSupport a := by
    rw [ha_eq]; exact hχ'c.comp_left (by simp)
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ x, ‖fderiv ℝ a x‖ ≤ L :=
    (ha.continuous_fderiv (by simp)).bounded_above_of_compact_support (hac.fderiv (𝕜 := ℝ))
  obtain ⟨C12, hC12, h12⟩ := lem_18_27_12 hn ha haM hL hs0.le hs1
  obtain ⟨C13, hC13, h13⟩ := lem_18_27_13 hn S hs0.le hs1
  obtain ⟨Csub, hCsub, hsub'⟩ := hsub
  have h14 := (lem_18_27_14 S.norm_e).1 s hs0.le
  have h16 := (lem_18_27_16 S.norm_e hs0.le hs1 one_pos
    (measurableSet_Iio (a := inner ℝ p S.e))).2.2.2
  refine ⟨C13 * C12 * Csub, by positivity, fun z hz hzK => ?_⟩
  -- the sets: `M = B ∩ Φ⁻¹ H`, which is `D ∩ B` by 11.17
  set c : ℝ := inner ℝ p S.e with hc
  set B : Set (Cn n) := Metric.ball p G.r with hB
  have hslab : MeasurableSet (slab S.e (Set.Iio c)) := by
    show MeasurableSet {y : Cn n | inner ℝ y S.e < c}
    exact (isOpen_lt (by fun_prop) continuous_const).measurableSet
  set M : Set (Cn n) := B ∩ S.shear ⁻¹' slab S.e (Set.Iio c) with hM
  have hMmeas : MeasurableSet M :=
    Metric.isOpen_ball.measurableSet.inter (S.shear.continuous.measurable hslab)
  have hmem : ∀ x ∈ B, x ∈ D ↔ S.shear x ∈ slab S.e (Set.Iio c) := by
    intro x hx
    rw [S.k2sh_graphChart_mem_iff G hG hx]
    show inner ℝ (S.shear x - p) S.e < 0 ↔ inner ℝ (S.shear x) S.e < inner ℝ p S.e
    rw [inner_sub_left, sub_neg]
  have hMD : M ⊆ D := fun x hx => (hmem x hx.1).2 hx.2
  have hBM : B \ M ⊆ Dᶜ := fun x hx hxD => hx.2 ⟨hx.1, (hmem x hx.1).1 hxD⟩
  -- the indicator `b = 1_H ∘ Φ`
  set b : Cn n → ℂ := fun x => (slab S.e (Set.Iio c)).indicator (fun _ => (1 : ℂ)) (S.shear x)
    with hb_def
  have hbmeas : AEStronglyMeasurable b volume :=
    ((measurable_const.indicator hslab).comp S.shear.continuous.measurable).aestronglyMeasurable
  have hb1 : ∀ x, ‖b x‖ ≤ 1 := by
    intro x
    by_cases h : S.shear x ∈ slab S.e (Set.Iio c)
    · simp only [hb_def, Set.indicator_of_mem h, norm_one, le_refl]
    · simp only [hb_def, Set.indicator_of_notMem h, norm_zero, zero_le_one]
  have hbcomp : b ∘ S.shear.symm = (slab S.e (Set.Iio c)).indicator (fun _ => (1 : ℂ)) := by
    funext y
    simp only [hb_def, Function.comp_apply, Homeomorph.apply_symm_apply]
  -- the pointwise claim, for every extension `U` of `z`
  have hclaim : ∀ U : L2Form n 1, (∀ I, ((U.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D]
      ((z.ofLp I : L2Fn n) : Cn n → ℂ)) → ∀ I, S.push (z.ofLp I) =
        slabMul S.e (Set.Iio c) (S.push (mulFn a (U.ofLp I))) := by
    intro U hU I
    rw [slabMul, ← hbcomp, ← S.k2sh_push_mulFn]
    congr 1
    have h1 : ∀ᵐ x, x ∈ M → ((U.ofLp I : L2Fn n) : Cn n → ℂ) x =
        ((z.ofLp I : L2Fn n) : Cn n → ℂ) x :=
      (ae_restrict_iff' hMmeas).1 (ae_mono (Measure.restrict_mono hMD le_rfl) (hU I))
    have h2 : ∀ᵐ x, x ∈ B \ M → ((z.ofLp I : L2Fn n) : Cn n → ℂ) x = 0 :=
      (ae_restrict_iff' (Metric.isOpen_ball.measurableSet.diff hMmeas)).1
        (ae_mono (Measure.restrict_mono hBM le_rfl) (hz.1 I))
    have h3 : ∀ᵐ x, x ∈ Kᶜ → ((z.ofLp I : L2Fn n) : Cn n → ℂ) x = 0 :=
      (ae_restrict_iff' hK.isClosed.measurableSet.compl).1 (hzK I)
    apply Lp.ext
    filter_upwards [coeFn_mulFn_of_bdd hbmeas hb1 (mulFn a (U.ofLp I)),
      coeFn_mulFn ha.continuous haM (U.ofLp I), h1, h2, h3] with x e1 e2 h1 h2 h3
    rw [e1, e2]
    by_cases hxB : x ∈ B
    · by_cases hxS : S.shear x ∈ slab S.e (Set.Iio c)
      · rw [h1 ⟨hxB, hxS⟩]
        have hbx : b x = 1 := by simp only [hb_def, Set.indicator_of_mem hxS]
        rw [hbx, one_mul]
        by_cases hxK : x ∈ K
        · have : a x = 1 := by simp [ha_def, hχ'1 x (hKV hxK)]
          rw [this, one_mul]
        · rw [h3 hxK, mul_zero]
      · have hbx : b x = 0 := by simp only [hb_def, Set.indicator_of_notMem hxS]
        rw [hbx, zero_mul, h2 ⟨hxB, fun h => hxS h.2⟩]
    · have hxK : x ∉ K := fun h => hxB (hKr h)
      have hax : a x = 0 := by
        have : χ' x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hxB (hχ'B h))
        simp [ha_def, this]
      rw [hax, zero_mul, mul_zero, h3 hxK]
  have hstep : ∀ U : L2Form n 1, (∀ I, ((U.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D]
      ((z.ofLp I : L2Fn n) : Cn n → ℂ)) →
      tanNormSqForm S.e s (S.pushForm z) ≤ ENNReal.ofReal (C13 * C12) * sobolevNormSq s 0 U := by
    intro U hU
    unfold tanNormSqForm sobolevNormSq
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [k2d_pushForm_ofLp, hclaim U hU I]
    calc tanNormSq S.e s (slabMul S.e (Set.Iio c) (S.push (mulFn a (U.ofLp I))))
        ≤ tanNormSq S.e s (S.push (mulFn a (U.ofLp I))) := h16 _
      _ ≤ sobolevNormSqFn s 0 (S.push (mulFn a (U.ofLp I))) := h14 _
      _ ≤ ENNReal.ofReal C13 * sobolevNormSqFn s 0 (mulFn a (U.ofLp I)) := (h13 _).1
      _ ≤ ENNReal.ofReal C13 * (ENNReal.ofReal C12 * sobolevNormSqFn s 0 (U.ofLp I)) :=
          by gcongr; exact h12 _
      _ = ENNReal.ofReal (C13 * C12) * sobolevNormSqFn s 0 (U.ofLp I) := by
          rw [ENNReal.ofReal_mul hC13.le, mul_assoc]
  -- infimum over the admissible `U` (definition of `restrSobolevNormSq`)
  have h0 : ENNReal.ofReal (C13 * C12) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have hinf : tanNormSqForm S.e s (S.pushForm z) ≤
      ENNReal.ofReal (C13 * C12) * restrSobolevNormSq D s z := by
    unfold restrSobolevNormSq
    rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
    refine le_iInf fun U => ?_
    rw [ENNReal.mul_iInf_of_ne h0 ENNReal.ofReal_ne_top]
    exact le_iInf fun hU => hstep U hU
  calc tanNormSqForm S.e s (S.pushForm z)
      ≤ ENNReal.ofReal (C13 * C12) * restrSobolevNormSq D s z := hinf
    _ ≤ ENNReal.ofReal (C13 * C12) * ENNReal.ofReal (Csub * (Qform D z + ‖z‖ ^ 2)) :=
        by gcongr; exact hsub' z hz
    _ = ENNReal.ofReal (C13 * C12 * Csub * (Qform D z + ‖z‖ ^ 2)) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end CConvexGromov.Paper
