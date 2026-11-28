import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S18.Lem_18_27_2
import CConvexGromov.Paper.S18.Lem_18_27_17
import CConvexGromov.Paper.S18.Lem_18_27_33
import CConvexGromov.Paper.S18.Lem_18_27_34
import CConvexGromov.Paper.S18.Lem_18_27_35
import CConvexGromov.Paper.S18.Lem_18_27_36
import CConvexGromov.Paper.S18.Lem_18_27_38
import CConvexGromov.Paper.S18.Lem_18_27_57
import CConvexGromov.Paper.S18.Lem_18_27_58

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.73 (K2.25, old node 26, `lem:K2-normal`): the normal equation

Kohn–Nirenberg boundary regularity step. For a KN triple, with `χ̌ = k2ChiY S χ`, `f̌ = S.pushForm f`, `ǧ = S.push (g.ofLp default)`,
`b_k = S.bcoef k`, `P_k a = tanDbar S.e k a`, `a_k = tanPart S.e (single k 1)`,
`a'_k = tanPart S.e (single k I)`:
* `G := M_{χ̌} ǧ` = `mulFn (k2ChiY S χ) ǧ`;
* `F := χ̌ f̌ + (Ďχ̌) ǧ` = `mulForm (k2ChiY S χ) f̌ + k2DbarYSmul S (k2ChiY S χ) ǧ`;
* `F₀ := Σ_k M_{b_k} F_k + M_{Σ_k P_k b_k} G` = `k2DotL2 S.bcoef F + mulFn (Σ_k P_k b_k) G`;
* `F¹_k := M_{−b_k/2} G`, `F²_k := M_{−i b_k/2} G`.
The test-function identity (b) is written so that, with `v := Fin.append a a'` and
`F := Fin.append F¹ F²` (`Fin.sum_univ_add`), it is the hypothesis of `lem_18_27_25` with
`b = ⟨p, e⟩`; `k2H S p = slab S.e (Set.Iio (inner ℝ p S.e))` by definition.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

/-! ### Helpers -/

/-- `L² × (continuous, compact support)` products are integrable. -/
theorem k73_integrable {n : ℕ} (w : L2Fn n) {ψ : Cn n → ℂ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) : Integrable (fun x => (w : Cn n → ℂ) x * ψ x) volume :=
  (Lp.memLp w).integrable_mul (hψ.memLp_of_hasCompactSupport (p := 2) hψc)

theorem k73_integral_add {n : ℕ} (u v : L2Fn n) {ψ : Cn n → ℂ} (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    (∫ x, ((u + v : L2Fn n) : Cn n → ℂ) x * ψ x) =
      (∫ x, (u : Cn n → ℂ) x * ψ x) + ∫ x, (v : Cn n → ℂ) x * ψ x := by
  rw [← integral_add (k73_integrable u hψ hψc) (k73_integrable v hψ hψc)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u v] with x hx
  rw [hx, Pi.add_apply, add_mul]

theorem k73_integral_sum {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → L2Fn n) {ψ : Cn n → ℂ}
    (hψ : Continuous ψ) (hψc : HasCompactSupport ψ) :
    (∫ x, ((∑ i ∈ s, F i : L2Fn n) : Cn n → ℂ) x * ψ x) =
      ∑ i ∈ s, ∫ x, (F i : Cn n → ℂ) x * ψ x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [integral_congr_ae (g := fun _ => (0 : ℂ))]
    · simp
    · have h0 : ((0 : L2Fn n) : Cn n → ℂ) =ᵐ[volume] 0 := Lp.coeFn_zero _ _ _
      filter_upwards [h0] with x hx
      rw [hx, Pi.zero_apply, zero_mul]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih, k73_integral_add _ _ hψ hψc]

theorem k73_integral_mulFn {n : ℕ} {a : Cn n → ℂ} (ha : Continuous a) {C : ℝ}
    (hC : ∀ x, ‖a x‖ ≤ C) (w : L2Fn n) (ψ : Cn n → ℂ) :
    (∫ x, (mulFn a w : Cn n → ℂ) x * ψ x) = ∫ x, (w : Cn n → ℂ) x * (a x * ψ x) := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulFn ha hC w] with x hx
  rw [hx]
  ring

/-- `M_a w` vanishes a.e. off a measurable `K` outside which `a` vanishes. -/
theorem k73_mulFn_ae_zero {n : ℕ} {a : Cn n → ℂ} (ha : Continuous a) {C : ℝ}
    (hC : ∀ x, ‖a x‖ ≤ C) {K : Set (Cn n)} (hK : MeasurableSet K) (h0 : ∀ y ∉ K, a y = 0)
    (w : L2Fn n) : ((mulFn a w : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Kᶜ] 0 := by
  rw [Filter.EventuallyEq, ae_restrict_iff' hK.compl]
  filter_upwards [coeFn_mulFn ha hC w] with x hx hxK
  rw [hx, h0 x hxK, zero_mul, Pi.zero_apply]

/-- `M_a w` vanishes a.e. wherever `w` does. -/
theorem k73_mulFn_ae_zero_of {n : ℕ} {a : Cn n → ℂ} (ha : Continuous a) {C : ℝ}
    (hC : ∀ x, ‖a x‖ ≤ C) {A : Set (Cn n)} {w : L2Fn n}
    (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict A] 0) :
    ((mulFn a w : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict A] 0 := by
  filter_upwards [ae_restrict_of_ae (coeFn_mulFn ha hC w), hw] with x hx h0
  rw [hx, h0, Pi.zero_apply, mul_zero]

/-- The directional derivative of a smooth compactly supported function is continuous with compact
support. -/
theorem k73_cc_fderiv {n : ℕ} {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ)
    (v : Cn n) : Continuous (fun x => fderiv ℝ φ x v) ∧ HasCompactSupport (fun x => fderiv ℝ φ x v) :=
  ⟨(hφ.continuous_fderiv (by simp)).clm_apply continuous_const, hφc.fderiv_apply (𝕜 := ℝ) v⟩

theorem k73_integral_combo {n : ℕ} (w : L2Fn n) (A Bk Ck : Fin n → Cn n → ℂ) (Bf : Cn n → ℂ)
    (hA : ∀ k, Continuous (A k) ∧ HasCompactSupport (A k))
    (hBf : Continuous Bf ∧ HasCompactSupport Bf)
    (hB : ∀ k, Continuous (Bk k) ∧ HasCompactSupport (Bk k))
    (hC : ∀ k, Continuous (Ck k) ∧ HasCompactSupport (Ck k)) :
    (∫ x, (w : Cn n → ℂ) x * (∑ k, A k x - Bf x + ∑ k, Bk k x + ∑ k, Ck k x)) =
      ∑ k, (∫ x, (w : Cn n → ℂ) x * A k x) - (∫ x, (w : Cn n → ℂ) x * Bf x) +
        ∑ k, (∫ x, (w : Cn n → ℂ) x * Bk k x) + ∑ k, (∫ x, (w : Cn n → ℂ) x * Ck k x) := by
  have hI : ∀ ψ : Cn n → ℂ, Continuous ψ ∧ HasCompactSupport ψ →
      Integrable (fun x => (w : Cn n → ℂ) x * ψ x) volume := fun ψ h => k73_integrable w h.1 h.2
  have hS : ∀ Z : Fin n → Cn n → ℂ, (∀ k, Continuous (Z k) ∧ HasCompactSupport (Z k)) →
      (∫ x, (w : Cn n → ℂ) x * ∑ k, Z k x) = ∑ k, (∫ x, (w : Cn n → ℂ) x * Z k x) ∧
        Integrable (fun x => (w : Cn n → ℂ) x * ∑ k, Z k x) volume := by
    intro Z hZ
    simp_rw [Finset.mul_sum]
    exact ⟨integral_finsetSum _ fun k _ => hI _ (hZ k),
      integrable_finsetSum _ fun k _ => hI _ (hZ k)⟩
  obtain ⟨hA1, hA2⟩ := hS A hA
  obtain ⟨hB1, hB2⟩ := hS Bk hB
  obtain ⟨hC1, hC2⟩ := hS Ck hC
  have hBf2 := hI Bf hBf
  simp_rw [mul_add, mul_sub]
  rw [integral_add, integral_add, integral_sub, hA1, hB1, hC1]
  · exact hA2
  · exact hBf2
  · exact hA2.sub hBf2
  · exact hB2
  · exact (hA2.sub hBf2).add hB2
  · exact hC2

/-- The pointwise identity behind (b): `∂_e φ = Σ_k Ď_k(b_k φ) − (Σ_k P_k b_k) φ
− Σ_k (b_k/2) ∂_{a_k}φ − Σ_k (i b_k/2) ∂_{a'_k}φ` (uses `∂_e b_k = 0` and `Σ_k c_k b_k = 1`). -/
theorem k73_pointwise {n : ℕ} (S : ShearData n) {φ : Cn n → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (y : Cn n) :
    fderiv ℝ φ y S.e =
      ∑ k, dbarY S k (fun x => S.bcoef k x * φ x) y - (∑ k, tanDbar S.e k (S.bcoef k) y) * φ y +
        ∑ k, (-S.bcoef k y / 2) * fderiv ℝ φ y (tanPart S.e (EuclideanSpace.single k 1)) +
        ∑ k, (-(Complex.I * S.bcoef k y) / 2) *
          fderiv ℝ φ y (tanPart S.e (EuclideanSpace.single k Complex.I)) := by
  have hφd : DifferentiableAt ℝ φ y := (hφ.differentiable (by simp)) y
  have hk : ∀ k, dbarY S k (fun x => S.bcoef k x * φ x) y =
      S.bcoef k y * ((1 / 2 : ℂ) * fderiv ℝ φ y (tanPart S.e (EuclideanSpace.single k 1)) +
          (1 / 2 : ℂ) * Complex.I * fderiv ℝ φ y (tanPart S.e (EuclideanSpace.single k Complex.I))) +
        φ y * tanDbar S.e k (S.bcoef k) y +
        S.coeffC k y * S.bcoef k y * fderiv ℝ φ y S.e := by
    intro k
    have hbd : DifferentiableAt ℝ (S.bcoef k) y :=
      ((S.isTanCoeffInv_bcoef k).contDiff.differentiable (by simp)) y
    have he0 : fderiv ℝ (S.bcoef k) y S.e = 0 := (S.isTanCoeffInv_bcoef k).fderiv_apply_self y
    simp only [dbarY, tanDbar, fderiv_fun_mul hbd hφd, ContinuousLinearMap.add_apply,
      ContinuousLinearMap.smul_apply, smul_eq_mul, he0]
    ring
  calc fderiv ℝ φ y S.e = (∑ k, S.coeffC k y * S.bcoef k y) * fderiv ℝ φ y S.e := by
        rw [S.sum_coeffC_mul_bcoef y, one_mul]
    _ = ∑ k, (dbarY S k (fun x => S.bcoef k x * φ x) y - tanDbar S.e k (S.bcoef k) y * φ y +
          (-S.bcoef k y / 2) * fderiv ℝ φ y (tanPart S.e (EuclideanSpace.single k 1)) +
          (-(Complex.I * S.bcoef k y) / 2) *
            fderiv ℝ φ y (tanPart S.e (EuclideanSpace.single k Complex.I))) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [hk k]
        ring
    _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_mul]

/-- Clause (a) of node 18.27.73. -/
theorem k73_clause_a {n : ℕ} (S : ShearData n) (D : Set (Cn n)) (p : Cn n) (r : ℝ)
    (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r)
    (χ : Cn n → ℂ) (hχ : IsTestFn (Metric.ball p r) χ) :
    ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
      ((mulFn (k2ChiY S χ) (S.push (g.ofLp default)) : L2Fn n) : Cn n → ℂ)
          =ᵐ[volume.restrict (slab S.e (Set.Ioi (inner ℝ p S.e)))] 0 ∧
      ∀ k : Fin n,
        ((mulFn (fun y => -S.bcoef k y / 2)
            (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) : L2Fn n) : Cn n → ℂ)
            =ᵐ[volume.restrict (slab S.e (Set.Ioi (inner ℝ p S.e)))] 0 ∧
        ((mulFn (fun y => -(Complex.I * S.bcoef k y) / 2)
            (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) : L2Fn n) : Cn n → ℂ)
            =ᵐ[volume.restrict (slab S.e (Set.Ioi (inner ℝ p S.e)))] 0 := by
  intro f u g hT
  obtain ⟨⟨hχs, hχc, -, hχB⟩, -, -⟩ := (lem_18_27_35 S p r).2 χ hχ
  obtain ⟨X, hX⟩ := hχs.continuous.bounded_above_of_compact_support hχc
  have h38 := lem_18_27_38 S D hT
  have hGΩ := ((lem_18_27_58 S D (k2ChiY S χ) hχs hχc).1 _ _ h38.2.1.2.2 h38.2.2.2.1).1
  have hGK := k73_mulFn_ae_zero hχs.continuous hX (isClosed_tsupport _).measurableSet
    (fun y hy => image_eq_zero_of_notMem_tsupport hy) (S.push (g.ofLp default))
  have hH := ((lem_18_27_34 S p r).2.2.2.2 D G hG hr).1 _ hχB _ hGΩ hGK
  have hsub : slab S.e (Set.Ioi (inner ℝ p S.e)) ⊆ (k2H S p)ᶜ := by
    intro y hy hy'
    simp only [k2H, slab, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Iio] at hy hy'
    exact lt_asymm hy hy'
  have hG0 := ae_restrict_of_ae_restrict_of_subset hsub hH
  have hbc : ∀ k, Continuous (S.bcoef k) := fun k => (S.isTanCoeffInv_bcoef k).continuous
  choose B hB using fun k => (S.isTanCoeffInv_bcoef k).isTanCoeff.bounded
  refine ⟨hG0, fun k => ⟨?_, ?_⟩⟩
  · refine k73_mulFn_ae_zero_of (C := B k / 2) (by fun_prop) (fun y => ?_) hG0
    rw [norm_div, norm_neg, Complex.norm_two]
    exact div_le_div_of_nonneg_right (hB k y) zero_le_two
  · refine k73_mulFn_ae_zero_of (C := B k / 2) (by fun_prop) (fun y => ?_) hG0
    rw [norm_div, norm_neg, Complex.norm_two, norm_mul, Complex.norm_I, one_mul]
    exact div_le_div_of_nonneg_right (hB k y) zero_le_two

/-- Clause (b) of node 18.27.73. -/
theorem k73_clause_b {n : ℕ} (S : ShearData n) (D : Set (Cn n)) (p : Cn n) (r : ℝ)
    (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r)
    (χ : Cn n → ℂ) (hχ : IsTestFn (Metric.ball p r) χ) :
    ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
      ∀ φ : Cn n → ℂ, IsTestFn (k2H S p) φ →
        (∫ x, ((mulFn (k2ChiY S χ) (S.push (g.ofLp default)) : L2Fn n) : Cn n → ℂ) x *
            fderiv ℝ φ x S.e) =
          -(∫ x, ((k2DotL2 S.bcoef
                (mulForm (k2ChiY S χ) (S.pushForm f) +
                  k2DbarYSmul S (k2ChiY S χ) (S.push (g.ofLp default))) +
              mulFn (fun y => ∑ k, tanDbar S.e k (S.bcoef k) y)
                (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) : L2Fn n) : Cn n → ℂ) x * φ x) +
            (∑ k, (∫ x, ((mulFn (fun y => -S.bcoef k y / 2)
                (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) : L2Fn n) : Cn n → ℂ) x *
              fderiv ℝ φ x (tanPart S.e (EuclideanSpace.single k 1)))) +
            (∑ k, (∫ x, ((mulFn (fun y => -(Complex.I * S.bcoef k y) / 2)
                (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) : L2Fn n) : Cn n → ℂ) x *
              fderiv ℝ φ x (tanPart S.e (EuclideanSpace.single k Complex.I)))) := by
  intro f u g hT φ hφ
  obtain ⟨⟨hχs, hχc, -, hχB⟩, -, -⟩ := (lem_18_27_35 S p r).2 χ hχ
  obtain ⟨X, hX⟩ := hχs.continuous.bounded_above_of_compact_support hχc
  have h33c := (lem_18_27_33 S).2.2.1
  have h38 := lem_18_27_38 S D hT
  -- (1) `IsDbar` for `(G, F)` (58(a)) and its test-function form (36(a))
  have hdbarF := ((lem_18_27_58 S D (k2ChiY S χ) hχs hχc).1 _ _ h38.2.1.2.2 h38.2.2.2.1).2
  have h36 := ((lem_18_27_36 S D _ _).1.mp hdbarF).2
  -- (2) `tsupport φ ⊆ H_η`, and the cut-off `θ'` of 57 for `K₀ = tsupport χ̌`
  obtain ⟨η, hη, hφη⟩ := (lem_18_27_34 S p r).2.2.1 _ hφ.2.1 hφ.2.2
  have hφ0 : ∀ y ∉ k2Heta S p η, φ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport fun h => hy (hφη h)
  have hKB : tsupport (k2ChiY S χ) ⊆ k2BallY G.toShearData p G.r := by
    rw [hG]
    exact hχB.trans (Set.image_mono (Metric.ball_subset_ball hr))
  obtain ⟨θ', -, -, -, V, -, -, -, h57⟩ := lem_18_27_57 G hχc hKB
  rw [hG] at h57
  obtain ⟨h57a, h57b, -, -⟩ := h57 η hη
  have hbI : ∀ k, IsTanCoeffInv S.e (S.bcoef k) := S.isTanCoeffInv_bcoef
  choose B hB using fun k => (hbI k).isTanCoeff.bounded
  have hψs : ∀ k, ContDiff ℝ ∞ (fun y => S.bcoef k y * φ y) := fun k =>
    (hbI k).contDiff.mul hφ.1
  have hψc : ∀ k, HasCompactSupport (fun y => S.bcoef k y * φ y) := fun k => hφ.2.1.mul_left
  have hψ0 : ∀ k, ∀ y ∉ k2Heta S p η, S.bcoef k y * φ y = 0 := fun k y hy => by
    rw [hφ0 y hy, mul_zero]
  -- `G` and the `F_k` vanish off `K₀`
  have hGK := k73_mulFn_ae_zero hχs.continuous hX (isClosed_tsupport _).measurableSet
    (fun y hy => image_eq_zero_of_notMem_tsupport hy) (S.push (g.ofLp default))
  have hFkK : ∀ k, (((mulForm (k2ChiY S χ) (S.pushForm f) +
      k2DbarYSmul S (k2ChiY S χ) (S.push (g.ofLp default))).ofLp (singleIdx k) : L2Fn n) :
        Cn n → ℂ) =ᵐ[volume.restrict (tsupport (k2ChiY S χ))ᶜ] 0 := by
    intro k
    simp only [WithLp.ofLp_add, Pi.add_apply, mulForm_ofLp, k2DbarYSmul, k2SmulL2,
      k2Form1_ofLp_single]
    have hd := h33c _ hχs hχc k
    obtain ⟨Y, hY⟩ := hd.1.continuous.bounded_above_of_compact_support hd.2.1
    have e1 := k73_mulFn_ae_zero hχs.continuous hX (isClosed_tsupport _).measurableSet
      (fun y hy => image_eq_zero_of_notMem_tsupport hy) ((S.pushForm f).ofLp (singleIdx k))
    have e2 := k73_mulFn_ae_zero hd.1.continuous hY (isClosed_tsupport _).measurableSet
      (fun y hy => image_eq_zero_of_notMem_tsupport fun h => hy (hd.2.2.1 h))
      (S.push (g.ofLp default))
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add
      (mulFn (k2ChiY S χ) ((S.pushForm f).ofLp (singleIdx k)))
      (mulFn (dbarY S k (k2ChiY S χ)) (S.push (g.ofLp default)))), e1, e2] with x hx h1 h2
    rw [hx, Pi.add_apply, h1, h2, Pi.zero_apply, add_zero]
  -- (2) `(∫ F_k b_kφ) = −(∫ G Ď_k(b_kφ))`
  have heq : ∀ k, (∫ x, (((mulForm (k2ChiY S χ) (S.pushForm f) +
      k2DbarYSmul S (k2ChiY S χ) (S.push (g.ofLp default))).ofLp (singleIdx k) : L2Fn n) :
        Cn n → ℂ) x * (S.bcoef k x * φ x)) =
      -(∫ x, ((mulFn (k2ChiY S χ) (S.push (g.ofLp default)) : L2Fn n) : Cn n → ℂ) x *
        dbarY S k (fun y => S.bcoef k y * φ y) x) := by
    intro k
    rw [← (h57b _ (hψs k) (hψ0 k) _ (hFkK k)).1, h36 k _ (h57a _ (hψs k) (hψ0 k)),
      (h57b _ (hψs k) (hψ0 k) _ hGK).2 k]
  -- (3), (4) rewrite every integral as a pairing of `G` (or `F_k`) with a test function
  have hφcc : Continuous φ := hφ.1.continuous
  have hPb : IsTanCoeffInv S.e (fun y => ∑ k, tanDbar S.e k (S.bcoef k) y) :=
    IsTanCoeffInv.sum _ fun k _ => k2b_isTanCoeffInv_tanDbar (hbI k) S.e k
  obtain ⟨P, hP⟩ := hPb.isTanCoeff.bounded
  have hb1 : ∀ k y, ‖-S.bcoef k y / 2‖ ≤ B k / 2 := fun k y => by
    rw [norm_div, norm_neg, Complex.norm_two]
    exact div_le_div_of_nonneg_right (hB k y) zero_le_two
  have hb2 : ∀ k y, ‖-(Complex.I * S.bcoef k y) / 2‖ ≤ B k / 2 := fun k y => by
    rw [norm_div, norm_neg, Complex.norm_two, norm_mul, Complex.norm_I, one_mul]
    exact div_le_div_of_nonneg_right (hB k y) zero_le_two
  have hc1 : ∀ k : Fin n, Continuous (fun y => -S.bcoef k y / 2) := fun k =>
    (hbI k).continuous.neg.div_const 2
  have hc2 : ∀ k : Fin n, Continuous (fun y => -(Complex.I * S.bcoef k y) / 2) := fun k =>
    (continuous_const.mul (hbI k).continuous).neg.div_const 2
  rw [k73_integral_add _ _ hφcc hφ.2.1, k2DotL2, k73_integral_sum _ _ hφcc hφ.2.1,
    Finset.sum_congr rfl fun k _ => k73_integral_mulFn (hbI k).continuous (hB k) _ φ,
    Finset.sum_congr rfl fun k _ => heq k, k73_integral_mulFn hPb.continuous hP _ φ,
    Finset.sum_congr rfl fun k _ => k73_integral_mulFn (hc1 k) (hb1 k) _ _,
    Finset.sum_congr rfl fun k _ => k73_integral_mulFn (hc2 k) (hb2 k) _ _]
  have hL : (∫ x, ((mulFn (k2ChiY S χ) (S.push (g.ofLp default)) : L2Fn n) : Cn n → ℂ) x *
      fderiv ℝ φ x S.e) =
      ∫ x, ((mulFn (k2ChiY S χ) (S.push (g.ofLp default)) : L2Fn n) : Cn n → ℂ) x *
        (∑ k, dbarY S k (fun y => S.bcoef k y * φ y) x -
          (∑ k, tanDbar S.e k (S.bcoef k) x) * φ x +
          ∑ k, (-S.bcoef k x / 2) * fderiv ℝ φ x (tanPart S.e (EuclideanSpace.single k 1)) +
          ∑ k, (-(Complex.I * S.bcoef k x) / 2) *
            fderiv ℝ φ x (tanPart S.e (EuclideanSpace.single k Complex.I))) := by
    congr 1
    funext x
    rw [← k73_pointwise S hφ.1 x]
  rw [hL, k73_integral_combo _ (fun k x => dbarY S k (fun y => S.bcoef k y * φ y) x)
    (fun k x => (-S.bcoef k x / 2) * fderiv ℝ φ x (tanPart S.e (EuclideanSpace.single k 1)))
    (fun k x => (-(Complex.I * S.bcoef k x) / 2) *
      fderiv ℝ φ x (tanPart S.e (EuclideanSpace.single k Complex.I)))
    (fun x => (∑ k, tanDbar S.e k (S.bcoef k) x) * φ x)
    (fun k => ⟨(h33c _ (hψs k) (hψc k) k).1.continuous, (h33c _ (hψs k) (hψc k) k).2.1⟩)
    ⟨hPb.continuous.mul hφcc, hφ.2.1.mul_left⟩
    (fun k => ⟨(hc1 k).mul (k73_cc_fderiv hφ.1 hφ.2.1 _).1,
      (k73_cc_fderiv hφ.1 hφ.2.1 _).2.mul_left⟩)
    (fun k => ⟨(hc2 k).mul (k73_cc_fderiv hφ.1 hφ.2.1 _).1,
      (k73_cc_fderiv hφ.1 hφ.2.1 _).2.mul_left⟩)]
  rw [Finset.sum_neg_distrib]
  ring

/-- Clause (c) of node 18.27.73. -/
theorem k73_clause_c {n : ℕ} (hn : 1 ≤ n) (S : ShearData n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D) (p : Cn n) (r : ℝ)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (χ : Cn n → ℂ) (hχ : IsTestFn (Metric.ball p r) χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
      ‖k2DotL2 S.bcoef
            (mulForm (k2ChiY S χ) (S.pushForm f) +
              k2DbarYSmul S (k2ChiY S χ) (S.push (g.ofLp default))) +
          mulFn (fun y => ∑ k, tanDbar S.e k (S.bcoef k) y)
            (mulFn (k2ChiY S χ) (S.push (g.ofLp default)))‖ ≤ C * ‖f‖ ∧
      ∀ k : Fin n,
        tanNormSq S.e s (mulFn (fun y => -S.bcoef k y / 2)
            (mulFn (k2ChiY S χ) (S.push (g.ofLp default)))) ≤
          ENNReal.ofReal C * tanNormSq S.e s (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) ∧
        tanNormSq S.e s (mulFn (fun y => -(Complex.I * S.bcoef k y) / 2)
            (mulFn (k2ChiY S χ) (S.push (g.ofLp default)))) ≤
          ENNReal.ofReal C * tanNormSq S.e s (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) := by
  obtain ⟨C2, hC2pos, hC2⟩ := lem_18_27_2 hn D hb hpc
  obtain ⟨⟨hχs, hχc, -, -⟩, -, -⟩ := (lem_18_27_35 S p r).2 χ hχ
  obtain ⟨X, hX⟩ := hχs.continuous.bounded_above_of_compact_support hχc
  have h33 := (lem_18_27_33 S).2.2.1 (k2ChiY S χ) hχs hχc
  choose Y hY using fun k => ((h33 k).1.continuous).bounded_above_of_compact_support (h33 k).2.1
  choose B hB using fun k => (S.isTanCoeffInv_bcoef k).isTanCoeff.bounded
  have hPb : IsTanCoeffInv S.e (fun y => ∑ k, tanDbar S.e k (S.bcoef k) y) :=
    IsTanCoeffInv.sum _ fun k _ => k2b_isTanCoeffInv_tanDbar (S.isTanCoeffInv_bcoef k) S.e k
  obtain ⟨P, hP⟩ := hPb.isTanCoeff.bounded
  have ha1 : ∀ k : Fin n, IsTanCoeff S.e (fun y => -S.bcoef k y / 2) := fun k =>
    ((S.isTanCoeffInv_bcoef k).isTanCoeff.const_mul (-1 / 2 : ℂ)).congr fun y => by ring
  have ha2 : ∀ k : Fin n, IsTanCoeff S.e (fun y => -(Complex.I * S.bcoef k y) / 2) := fun k =>
    ((S.isTanCoeffInv_bcoef k).isTanCoeff.const_mul (-Complex.I / 2 : ℂ)).congr fun y => by ring
  choose C1 hC1 h1 using fun k => lem_18_27_17 S.norm_e hs0.le hs1 (ha1 k)
  choose C1' hC1' h1' using fun k => lem_18_27_17 S.norm_e hs0.le hs1 (ha2 k)
  have hX0 : 0 ≤ X := (norm_nonneg _).trans (hX 0)
  have hY0 : ∀ k, 0 ≤ Y k := fun k => (norm_nonneg _).trans (hY k 0)
  have hB0 : ∀ k, 0 ≤ B k := fun k => (norm_nonneg _).trans (hB k 0)
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP 0)
  have hC20 : 0 ≤ C2 := hC2pos.le
  set C0 := ∑ k, B k * (X + Y k * C2) + P * (X * C2) with hC0
  have hC00 : 0 ≤ C0 :=
    add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hB0 k)
      (add_nonneg hX0 (mul_nonneg (hY0 k) hC20))) (mul_nonneg hP0 (mul_nonneg hX0 hC20))
  have hsum0 : 0 ≤ ∑ k, (C1 k + C1' k) :=
    Finset.sum_nonneg fun k _ => add_nonneg (hC1 k) (hC1' k)
  have hCk : ∀ k, C1 k + C1' k ≤ C0 + ∑ k, (C1 k + C1' k) := fun k =>
    (Finset.single_le_sum (f := fun k => C1 k + C1' k)
      (fun i _ => add_nonneg (hC1 i) (hC1' i)) (Finset.mem_univ k)).trans
      (le_add_of_nonneg_left hC00)
  refine ⟨C0 + ∑ k, (C1 k + C1' k), add_nonneg hC00 hsum0, fun f u g hT => ⟨?_, fun k => ⟨?_, ?_⟩⟩⟩
  · obtain ⟨-, hgC⟩ := hC2 f u g hT
    obtain ⟨-, -, -, -, hfn, hgn⟩ := (lem_18_27_38 S D hT).1
    have hFk : ∀ k, ‖(mulForm (k2ChiY S χ) (S.pushForm f) +
          k2DbarYSmul S (k2ChiY S χ) (S.push (g.ofLp default))).ofLp (singleIdx k)‖ ≤
          X * ‖f‖ + Y k * (C2 * ‖f‖) := by
      intro k
      simp only [WithLp.ofLp_add, Pi.add_apply, mulForm_ofLp, k2DbarYSmul, k2SmulL2,
        k2Form1_ofLp_single]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_mulFn_le hχs.continuous hX _).trans ?_
        exact mul_le_mul_of_nonneg_left ((PiLp.norm_apply_le _ _).trans hfn.le) hX0
      · refine (norm_mulFn_le (h33 k).1.continuous (hY k) _).trans ?_
        exact mul_le_mul_of_nonneg_left (hgn.le.trans hgC) (hY0 k)
    calc _ ≤ ‖k2DotL2 S.bcoef (mulForm (k2ChiY S χ) (S.pushForm f) +
            k2DbarYSmul S (k2ChiY S χ) (S.push (g.ofLp default)))‖ +
          ‖mulFn (fun y => ∑ k, tanDbar S.e k (S.bcoef k) y)
            (mulFn (k2ChiY S χ) (S.push (g.ofLp default)))‖ := norm_add_le _ _
      _ ≤ ∑ k, B k * (X * ‖f‖ + Y k * (C2 * ‖f‖)) + P * (X * (C2 * ‖f‖)) := by
          refine add_le_add ?_ ?_
          · unfold k2DotL2
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
            exact (norm_mulFn_le (S.isTanCoeffInv_bcoef k).continuous (hB k) _).trans
              (mul_le_mul_of_nonneg_left (hFk k) (hB0 k))
          · refine (norm_mulFn_le hPb.continuous hP _).trans
              (mul_le_mul_of_nonneg_left ?_ hP0)
            exact (norm_mulFn_le hχs.continuous hX _).trans
              (mul_le_mul_of_nonneg_left (hgn.le.trans hgC) hX0)
      _ = C0 * ‖f‖ := by
          rw [hC0, add_mul, Finset.sum_mul]
          congr 1
          · exact Finset.sum_congr rfl fun k _ => by ring
          · ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hsum0) (norm_nonneg _)
  · refine ((h1 k).2 _).trans ?_
    gcongr
    linarith [hCk k, hC1' k]
  · refine ((h1' k).2 _).trans ?_
    gcongr
    linarith [hCk k, hC1 k]

/-- Node 18.27.73.
(a) For every KN triple, `G`, `F¹_k`, `F²_k` vanish a.e. on `slab e (Ioi ⟨p,e⟩)`.
(b) For every KN triple and every `φ` with `IsTestFn H φ`:
`(∫ G · ∂_eφ) = −(∫ F₀ φ) + Σ_k (∫ F¹_k · ∂_{a_k}φ) + Σ_k (∫ F²_k · ∂_{a'_k}φ)`.
(c) There is `C ≥ 0` (independent of the triple) with `‖F₀‖ ≤ C ‖f‖` and
`tanNormSq e s F^i_k ≤ ofReal C · tanNormSq e s G` (`i = 1, 2`, all `k`). -/
theorem lem_18_27_73 {n : ℕ} (hn : 1 ≤ n) (S : ShearData n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D) (p : Cn n) (r : ℝ)
    (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (χ : Cn n → ℂ) (hχ : IsTestFn (Metric.ball p r) χ) :
    -- (a)
    (∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
      ((mulFn (k2ChiY S χ) (S.push (g.ofLp default)) : L2Fn n) : Cn n → ℂ)
          =ᵐ[volume.restrict (slab S.e (Set.Ioi (inner ℝ p S.e)))] 0 ∧
      ∀ k : Fin n,
        ((mulFn (fun y => -S.bcoef k y / 2)
            (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) : L2Fn n) : Cn n → ℂ)
            =ᵐ[volume.restrict (slab S.e (Set.Ioi (inner ℝ p S.e)))] 0 ∧
        ((mulFn (fun y => -(Complex.I * S.bcoef k y) / 2)
            (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) : L2Fn n) : Cn n → ℂ)
            =ᵐ[volume.restrict (slab S.e (Set.Ioi (inner ℝ p S.e)))] 0) ∧
    -- (b)
    (∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
      ∀ φ : Cn n → ℂ, IsTestFn (k2H S p) φ →
        (∫ x, ((mulFn (k2ChiY S χ) (S.push (g.ofLp default)) : L2Fn n) : Cn n → ℂ) x *
            fderiv ℝ φ x S.e) =
          -(∫ x, ((k2DotL2 S.bcoef
                (mulForm (k2ChiY S χ) (S.pushForm f) +
                  k2DbarYSmul S (k2ChiY S χ) (S.push (g.ofLp default))) +
              mulFn (fun y => ∑ k, tanDbar S.e k (S.bcoef k) y)
                (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) : L2Fn n) : Cn n → ℂ) x * φ x) +
            (∑ k, (∫ x, ((mulFn (fun y => -S.bcoef k y / 2)
                (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) : L2Fn n) : Cn n → ℂ) x *
              fderiv ℝ φ x (tanPart S.e (EuclideanSpace.single k 1)))) +
            (∑ k, (∫ x, ((mulFn (fun y => -(Complex.I * S.bcoef k y) / 2)
                (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) : L2Fn n) : Cn n → ℂ) x *
              fderiv ℝ φ x (tanPart S.e (EuclideanSpace.single k Complex.I))))) ∧
    -- (c)
    (∃ C : ℝ, 0 ≤ C ∧ ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
      ‖k2DotL2 S.bcoef
            (mulForm (k2ChiY S χ) (S.pushForm f) +
              k2DbarYSmul S (k2ChiY S χ) (S.push (g.ofLp default))) +
          mulFn (fun y => ∑ k, tanDbar S.e k (S.bcoef k) y)
            (mulFn (k2ChiY S χ) (S.push (g.ofLp default)))‖ ≤ C * ‖f‖ ∧
      ∀ k : Fin n,
        tanNormSq S.e s (mulFn (fun y => -S.bcoef k y / 2)
            (mulFn (k2ChiY S χ) (S.push (g.ofLp default)))) ≤
          ENNReal.ofReal C * tanNormSq S.e s (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) ∧
        tanNormSq S.e s (mulFn (fun y => -(Complex.I * S.bcoef k y) / 2)
            (mulFn (k2ChiY S χ) (S.push (g.ofLp default)))) ≤
          ENNReal.ofReal C * tanNormSq S.e s (mulFn (k2ChiY S χ) (S.push (g.ofLp default)))) :=
  ⟨k73_clause_a S D p r G hG hr χ hχ, k73_clause_b S D p r G hG hr χ hχ,
    k73_clause_c hn S D hb hpc p r hs0 hs1 χ hχ⟩

end CConvexGromov.Paper
