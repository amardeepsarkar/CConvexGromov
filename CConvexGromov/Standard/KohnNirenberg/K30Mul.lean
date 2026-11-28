import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Paper.S18.Lem_18_27_14
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Helpers for node 18.27.30: `mulFn` algebra, `cutΩ`, tangential-norm algebra (prefix `k30_`)

* bounded `AEStronglyMeasurable` multipliers: norm bound, linearity, composition, sums, adjoints,
 `star`, pairings, the form versions (`mulForm`, `pair1`, `pair2`, `L2Form` inner product);
* `cutΩ` (`= mulFn (Ω.indicator 1)`) for measurable `Ω`;
* `‖Σ x_i‖² ≤ #I Σ ‖x_i‖²` and the tangential-norm versions.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace ComplexConjugate

variable {n : ℕ}

/-! ### Bounded measurable multipliers -/

section Mul

variable {a a' : Cn n → ℂ} {A A' : ℝ}

lemma k30_nonneg (hA : ∀ y, ‖a y‖ ≤ A) : 0 ≤ A := (norm_nonneg _).trans (hA 0)

lemma k30_norm_le (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A) (w : L2Fn n) :
    ‖mulFn a w‖ ≤ A * ‖w‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [coeFn_mulFn_of_bdd ha hA w] with x hx
  rw [hx, norm_mul]
  exact mul_le_mul_of_nonneg_right (hA x) (norm_nonneg _)

lemma k30_add_right (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A) (w w' : L2Fn n) :
    mulFn a (w + w') = mulFn a w + mulFn a w' := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulFn_of_bdd ha hA (w + w'), coeFn_mulFn_of_bdd ha hA w,
    coeFn_mulFn_of_bdd ha hA w', Lp.coeFn_add w w', Lp.coeFn_add (mulFn a w) (mulFn a w')]
    with x h1 h2 h3 h4 h5
  rw [h1, h5, Pi.add_apply, h2, h3, h4, Pi.add_apply]
  ring

lemma k30_smul_right (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A) (c : ℂ)
    (w : L2Fn n) : mulFn a (c • w) = c • mulFn a w := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulFn_of_bdd ha hA (c • w), coeFn_mulFn_of_bdd ha hA w,
    Lp.coeFn_smul c w, Lp.coeFn_smul c (mulFn a w)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.smul_apply, h2, h3, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  ring

lemma k30_const_mul (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A) (c : ℂ)
    (w : L2Fn n) : mulFn (fun y => c * a y) w = c • mulFn a w := by
  have hca : AEStronglyMeasurable (fun y => c * a y) volume := aestronglyMeasurable_const.mul ha
  have hcA : ∀ y, ‖c * a y‖ ≤ ‖c‖ * A := fun y => by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hA y) (norm_nonneg _)
  refine Lp.ext ?_
  filter_upwards [coeFn_mulFn_of_bdd hca hcA w, coeFn_mulFn_of_bdd ha hA w,
    Lp.coeFn_smul c (mulFn a w)] with x h1 h2 h3
  rw [h1, h3, Pi.smul_apply, h2, smul_eq_mul]
  ring

lemma k30_comp (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A)
    (ha' : AEStronglyMeasurable a' volume) (hA' : ∀ y, ‖a' y‖ ≤ A') (w : L2Fn n) :
    mulFn a (mulFn a' w) = mulFn (fun y => a y * a' y) w := by
  have hm : AEStronglyMeasurable (fun y => a y * a' y) volume := ha.mul ha'
  have hb : ∀ y, ‖a y * a' y‖ ≤ A * A' := fun y => by
    rw [norm_mul]; exact mul_le_mul (hA y) (hA' y) (norm_nonneg _) (k30_nonneg hA)
  refine Lp.ext ?_
  filter_upwards [coeFn_mulFn_of_bdd ha hA (mulFn a' w), coeFn_mulFn_of_bdd ha' hA' w,
    coeFn_mulFn_of_bdd hm hb w] with x h1 h2 h3
  rw [h1, h2, h3]
  ring

lemma k30_add_left (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A)
    (ha' : AEStronglyMeasurable a' volume) (hA' : ∀ y, ‖a' y‖ ≤ A') (w : L2Fn n) :
    mulFn (fun y => a y + a' y) w = mulFn a w + mulFn a' w := by
  have hm : AEStronglyMeasurable (fun y => a y + a' y) volume := ha.add ha'
  have hb : ∀ y, ‖a y + a' y‖ ≤ A + A' := fun y => (norm_add_le _ _).trans (add_le_add (hA y) (hA' y))
  refine Lp.ext ?_
  filter_upwards [coeFn_mulFn_of_bdd ha hA w, coeFn_mulFn_of_bdd ha' hA' w,
    coeFn_mulFn_of_bdd hm hb w, Lp.coeFn_add (mulFn a w) (mulFn a' w)] with x h1 h2 h3 h4
  rw [h3, h4, Pi.add_apply, h1, h2]
  ring

lemma k30_one (w : L2Fn n) : mulFn (fun _ => (1 : ℂ)) w = w := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulFn_of_bdd (aestronglyMeasurable_const (b := (1 : ℂ)))
    (C := 1) (fun _ => (norm_one (α := ℂ)).le) w] with x h1
  rw [h1, one_mul]

lemma k30_zero (w : L2Fn n) : mulFn (fun _ => (0 : ℂ)) w = 0 := by
  refine Lp.ext ?_
  filter_upwards [coeFn_mulFn_of_bdd (aestronglyMeasurable_const (b := (0 : ℂ)))
    (C := 0) (fun _ => (norm_zero (E := ℂ)).le) w, l2Fn_coeFn_zero (n := n)]
    with x h1 h2
  rw [h1, h2, zero_mul, Pi.zero_apply]

/-- `mulFn a` as a continuous linear map. -/
noncomputable def k30CLM (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A) :
    L2Fn n →L[ℂ] L2Fn n :=
  LinearMap.mkContinuous
    { toFun := mulFn a
      map_add' := k30_add_right ha hA
      map_smul' := k30_smul_right ha hA } A (k30_norm_le ha hA)

lemma k30CLM_apply (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A) (w : L2Fn n) :
    k30CLM ha hA w = mulFn a w := rfl

lemma k30_star_aesm (ha : AEStronglyMeasurable a volume) :
    AEStronglyMeasurable (fun y => star (a y)) volume := ha.star

lemma k30_star_bd (hA : ∀ y, ‖a y‖ ≤ A) : ∀ y, ‖star (a y)‖ ≤ A := fun y => by
  rw [norm_star]; exact hA y

lemma k30_integral_mul (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A)
    (w : L2Fn n) (φ : Cn n → ℂ) :
    (∫ x, (mulFn a w : Cn n → ℂ) x * φ x) = (∫ x, (w : Cn n → ℂ) x * (a x * φ x)) := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulFn_of_bdd ha hA w] with x hx
  rw [hx]
  ring

lemma k30_integral_sym (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A)
    (w g : L2Fn n) :
    (∫ x, (mulFn a w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
      (∫ x, (w : Cn n → ℂ) x * (mulFn a g : Cn n → ℂ) x) := by
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulFn_of_bdd ha hA w, coeFn_mulFn_of_bdd ha hA g] with x h1 h2
  rw [h1, h2]
  ring

lemma k30_inner (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A) (w g : L2Fn n) :
    ⟪mulFn a w, g⟫_ℂ = ⟪w, mulFn (fun y => star (a y)) g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_mulFn_of_bdd ha hA w,
    coeFn_mulFn_of_bdd (k30_star_aesm ha) (k30_star_bd hA) g] with x h1 h2
  rw [h1, h2]
  simp only [RCLike.inner_apply, map_mul, RCLike.star_def]
  ring

lemma k30_star (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A) (w : L2Fn n) :
    star (mulFn a w) = mulFn (fun y => star (a y)) (star w) := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (mulFn a w), coeFn_mulFn_of_bdd ha hA w,
    coeFn_mulFn_of_bdd (k30_star_aesm ha) (k30_star_bd hA) (star w), Lp.coeFn_star w]
    with x h1 h2 h3 h4
  rw [h1, h3, Pi.star_apply, h2, h4, Pi.star_apply, star_mul']

/-! #### Forms -/

lemma k30_form_norm_le (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A) {q : ℕ}
    (u : L2Form n q) : ‖mulForm a u‖ ≤ A * ‖u‖ := by
  have hA0 := k30_nonneg hA
  have hsq : ‖mulForm a u‖ ^ 2 ≤ (A * ‖u‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    refine Finset.sum_le_sum fun I _ => ?_
    rw [mulForm_ofLp, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (k30_norm_le ha hA _) 2
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (mul_nonneg hA0 (norm_nonneg _))
    two_ne_zero).1 hsq

lemma k30_form_comp (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A)
    (ha' : AEStronglyMeasurable a' volume) (hA' : ∀ y, ‖a' y‖ ≤ A') {q : ℕ} (u : L2Form n q) :
    mulForm a (mulForm a' u) = mulForm (fun y => a y * a' y) u := by
  unfold mulForm
  congr 1
  funext I
  exact k30_comp ha hA ha' hA' _

lemma k30_form_inner (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A) {q : ℕ}
    (u u' : L2Form n q) :
    ⟪mulForm a u, u'⟫_ℂ = ⟪u, mulForm (fun y => star (a y)) u'⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [mulForm_ofLp, mulForm_ofLp]
  exact k30_inner ha hA _ _

lemma k30_pair1 (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A)
    (z : L2Form n 1) (Ψ : Fin n → Cn n → ℂ) :
    pair1 (mulForm a z) Ψ = pair1 z (fun k x => a x * Ψ k x) := by
  unfold pair1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mulForm_ofLp]
  exact k30_integral_mul ha hA _ _

lemma k30_pair2 (ha : AEStronglyMeasurable a volume) (hA : ∀ y, ‖a y‖ ≤ A)
    (ζ : L2Form n 2) (Θ : Fin n → Fin n → Cn n → ℂ) :
    pair2 (mulForm a ζ) Θ = pair2 ζ (fun j k x => a x * Θ j k x) := by
  unfold pair2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [k2Coeff2_of_lt _ h, k2Coeff2_of_lt _ h, mulForm_ofLp]
    exact k30_integral_mul ha hA _ _
  · rfl

end Mul

/-! ### The cut-off `cutΩ` -/

section Cut

variable (S : ShearData n) {D : Set (Cn n)}

lemma k30_ind_aesm (hΩ : MeasurableSet (k2Omega S D)) :
    AEStronglyMeasurable ((k2Omega S D).indicator (1 : Cn n → ℂ)) volume :=
  aestronglyMeasurable_const.indicator hΩ

lemma k30_ind_bd : ∀ y, ‖(k2Omega S D).indicator (1 : Cn n → ℂ) y‖ ≤ 1 := fun y => by
  by_cases hy : y ∈ k2Omega S D
  · rw [Set.indicator_of_mem hy]; exact (norm_one (α := ℂ)).le
  · rw [Set.indicator_of_notMem hy, norm_zero]; exact zero_le_one

/-- Pointwise: if `f` vanishes off `Ω` at `x`, then `1_Ω(x) w(x) f(x) = w(x) f(x)`. -/
lemma k30_ind_mul {x : Cn n} {f : ℂ} (hf : x ∉ k2Omega S D → f = 0) (z : ℂ) :
    (k2Omega S D).indicator (1 : Cn n → ℂ) x * z * f = z * f := by
  by_cases hx : x ∈ k2Omega S D
  · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
  · rw [hf hx, mul_zero, mul_zero]

lemma k30_ae_off {g : Cn n → ℂ} (hΩ : MeasurableSet (k2Omega S D))
    (hg : g =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0) :
    ∀ᵐ x ∂volume, x ∉ k2Omega S D → g x = 0 :=
  (ae_restrict_iff' hΩ.compl).1 hg

lemma k30_cut_vanish (hΩ : MeasurableSet (k2Omega S D)) (w : L2Fn n) :
    (k2CutOmega S D w : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 := by
  filter_upwards [ae_restrict_of_ae (k2d_coeFn_cutOmega S hΩ w),
    ae_restrict_mem hΩ.compl] with x h1 h2
  rw [h1, Set.indicator_of_notMem h2, zero_mul, Pi.zero_apply]

lemma k30_cut_eq (hΩ : MeasurableSet (k2Omega S D)) (w : L2Fn n)
    (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0) : k2CutOmega S D w = w := by
  refine Lp.ext ?_
  filter_upwards [k2d_coeFn_cutOmega S hΩ w, k30_ae_off S hΩ hw] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ k2Omega S D
  · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
  · rw [h2 hx, mul_zero]

lemma k30_cut_norm (hΩ : MeasurableSet (k2Omega S D)) (w : L2Fn n) :
    ‖k2CutOmega S D w‖ ≤ ‖w‖ := by
  unfold k2CutOmega
  simpa using k30_norm_le (k30_ind_aesm S hΩ) (k30_ind_bd S) w

lemma k30_cut_integral_left (hΩ : MeasurableSet (k2Omega S D)) (φ : Cn n → ℂ) (w : L2Fn n)
    (hφ : ∀ᵐ x ∂volume, x ∉ k2Omega S D → φ x = 0) :
    (∫ x, φ x * (k2CutOmega S D w : Cn n → ℂ) x) = (∫ x, φ x * (w : Cn n → ℂ) x) := by
  refine integral_congr_ae ?_
  filter_upwards [k2d_coeFn_cutOmega S hΩ w, hφ] with x h1 h2
  rw [h1]
  have := k30_ind_mul S h2 ((w : Cn n → ℂ) x)
  rw [mul_comm, this, mul_comm]

lemma k30_cut_integral_right (hΩ : MeasurableSet (k2Omega S D)) (φ : Cn n → ℂ) (w : L2Fn n)
    (hφ : ∀ᵐ x ∂volume, x ∉ k2Omega S D → φ x = 0) :
    (∫ x, (k2CutOmega S D w : Cn n → ℂ) x * φ x) = (∫ x, (w : Cn n → ℂ) x * φ x) := by
  refine integral_congr_ae ?_
  filter_upwards [k2d_coeFn_cutOmega S hΩ w, hφ] with x h1 h2
  rw [h1]
  exact k30_ind_mul S h2 ((w : Cn n → ℂ) x)

lemma k30_cut_inner_left (hΩ : MeasurableSet (k2Omega S D)) (g w : L2Fn n)
    (hg : (g : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0) :
    ⟪g, k2CutOmega S D w⟫_ℂ = ⟪g, w⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [k2d_coeFn_cutOmega S hΩ w, k30_ae_off S hΩ hg] with x h1 h2
  rw [h1]
  by_cases hx : x ∈ k2Omega S D
  · rw [Set.indicator_of_mem hx, Pi.one_apply, one_mul]
  · rw [h2 hx]; simp

lemma k30_cut_inner_right (hΩ : MeasurableSet (k2Omega S D)) (g w : L2Fn n)
    (hg : (g : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0) :
    ⟪k2CutOmega S D w, g⟫_ℂ = ⟪w, g⟫_ℂ := by
  rw [← inner_conj_symm, k30_cut_inner_left S hΩ g w hg, inner_conj_symm]

lemma k30_cutForm_supp (hΩ : MeasurableSet (k2Omega S D)) {q : ℕ} (u : L2Form n q) :
    SupportedIn (k2Omega S D) (k2CutOmegaForm S D u) := fun I => by
  rw [k2d_cutOmegaForm_ofLp]
  exact k30_cut_vanish S hΩ _

lemma k30_cutForm_eq (hΩ : MeasurableSet (k2Omega S D)) {q : ℕ} (u : L2Form n q)
    (hu : SupportedIn (k2Omega S D) u) : k2CutOmegaForm S D u = u := by
  unfold k2CutOmegaForm mulForm
  conv_rhs => rw [← WithLp.toLp_ofLp (p := 2) (x := u)]
  congr 1
  funext I
  exact k30_cut_eq S hΩ _ (hu I)

lemma k30_cutForm_norm (hΩ : MeasurableSet (k2Omega S D)) {q : ℕ} (u : L2Form n q) :
    ‖k2CutOmegaForm S D u‖ ≤ ‖u‖ := by
  unfold k2CutOmegaForm
  simpa using k30_form_norm_le (k30_ind_aesm S hΩ) (k30_ind_bd S) u

lemma k30_cutForm_inner (hΩ : MeasurableSet (k2Omega S D)) {q : ℕ} (u u' : L2Form n q)
    (hu' : SupportedIn (k2Omega S D) u') :
    ⟪u', k2CutOmegaForm S D u⟫_ℂ = ⟪u', u⟫_ℂ ∧ ⟪k2CutOmegaForm S D u, u'⟫_ℂ = ⟪u, u'⟫_ℂ := by
  constructor
  · rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [k2d_cutOmegaForm_ofLp]
    exact k30_cut_inner_left S hΩ _ _ (hu' I)
  · rw [PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun I _ => ?_
    rw [k2d_cutOmegaForm_ofLp]
    exact k30_cut_inner_right S hΩ _ _ (hu' I)

lemma k30_cut_pair1 (hΩ : MeasurableSet (k2Omega S D)) (z : L2Form n 1)
    (Ψ : Fin n → Cn n → ℂ) (hΨ : ∀ k, ∀ y ∉ k2Omega S D, Ψ k y = 0) :
    pair1 (k2CutOmegaForm S D z) Ψ = pair1 z Ψ := by
  unfold pair1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [k2d_cutOmegaForm_ofLp]
  exact k30_cut_integral_right S hΩ _ _ (Filter.Eventually.of_forall fun y hy => hΨ k y hy)

lemma k30_cut_pair2 (hΩ : MeasurableSet (k2Omega S D)) (ζ : L2Form n 2)
    (Θ : Fin n → Fin n → Cn n → ℂ) (hΘ : ∀ j k, ∀ y ∉ k2Omega S D, Θ j k y = 0) :
    pair2 (k2CutOmegaForm S D ζ) Θ = pair2 ζ Θ := by
  unfold pair2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs with h
  · rw [k2Coeff2_of_lt _ h, k2Coeff2_of_lt _ h, k2d_cutOmegaForm_ofLp]
    exact k30_cut_integral_right S hΩ _ _ (Filter.Eventually.of_forall fun y hy => hΘ j k y hy)
  · rfl

end Cut

/-! ### Sums and the tangential norm -/

section Tan

lemma k30_norm_sum_sq_le {E : Type*} [SeminormedAddCommGroup E] {ι : Type*} (I : Finset ι)
    (x : ι → E) : ‖∑ i ∈ I, x i‖ ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, ‖x i‖ ^ 2 :=
  (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le I x) 2).trans (sq_sum_le_card_mul_sum_sq ..)

lemma k30_enorm_sum_sq_le {ι : Type*} (I : Finset ι) (z : ι → ℂ) :
    ‖∑ i ∈ I, z i‖ₑ ^ 2 ≤ (I.card : ℝ≥0∞) * ∑ i ∈ I, ‖z i‖ₑ ^ 2 := by
  have h := k30_norm_sum_sq_le I z
  have h1 : ‖∑ i ∈ I, z i‖ₑ ^ 2 = ENNReal.ofReal (‖∑ i ∈ I, z i‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h2 : (I.card : ℝ≥0∞) * ∑ i ∈ I, ‖z i‖ₑ ^ 2 =
      ENNReal.ofReal ((I.card : ℝ) * ∑ i ∈ I, ‖z i‖ ^ 2) := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  rw [h1, h2]
  exact ENNReal.ofReal_le_ofReal h

lemma k30_coeFn_sum {ι : Type*} (s : Finset ι) (F : ι → L2Fn n) :
    (((∑ i ∈ s, F i : L2Fn n) : Cn n → ℂ)) =ᵐ[volume]
      fun x : Cn n => ∑ i ∈ s, ((F i : L2Fn n) : Cn n → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [l2Fn_coeFn_zero (n := n)] with x hx
      rw [Finset.sum_empty, hx, Pi.zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x hadd hsum
      rw [hadd, Pi.add_apply, hsum]

lemma k30_aemeas (e : Cn n) (s : ℝ) (w : L2Fn n) :
    AEMeasurable (fun ξ => ENNReal.ofReal (tanWeight e s ξ) *
      ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) volume := by
  have hc : Continuous fun ξ : Cn n => 1 + ‖tanPart e ξ‖ ^ 2 := by
    have hi : Continuous fun ξ : Cn n => inner ℝ ξ e :=
      continuous_id.inner continuous_const
    have hp : Continuous fun ξ : Cn n => ξ - inner ℝ ξ e • e :=
      continuous_id.sub (hi.smul continuous_const)
    unfold tanPart
    exact continuous_const.add (hp.norm.pow 2)
  have h1 : AEMeasurable (fun ξ => ENNReal.ofReal (tanWeight e s ξ)) volume :=
    (ENNReal.measurable_ofReal.comp (hc.measurable.pow_const s)).aemeasurable
  have h2 : AEMeasurable (fun ξ => ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) volume :=
    ((Lp.aestronglyMeasurable _).enorm).pow_const 2
  exact h1.mul h2

lemma k30_tan_sum (e : Cn n) (s : ℝ) {ι : Type} (I : Finset ι) (w : ι → L2Fn n) :
    tanNormSq e s (∑ i ∈ I, w i) ≤ (I.card : ℝ≥0∞) * ∑ i ∈ I, tanNormSq e s (w i) := by
  unfold tanNormSq
  rw [← lintegral_finsetSum' _ (fun i _ => k30_aemeas e s (w i)),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _), FourierTransform.fourier_sum]
  refine lintegral_mono_ae ?_
  filter_upwards [k30_coeFn_sum I (fun i => 𝓕 (w i))] with ξ hξ
  rw [hξ, ← Finset.mul_sum, mul_left_comm]
  gcongr
  exact k30_enorm_sum_sq_le I _

lemma k30_tan_smul (e : Cn n) (s : ℝ) (c : ℂ) (w : L2Fn n) :
    tanNormSq e s (c • w) = ENNReal.ofReal (‖c‖ ^ 2) * tanNormSq e s w := by
  unfold tanNormSq
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, FourierTransform.fourier_smul]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_smul c (𝓕 w)] with ξ hξ
  rw [hξ, Pi.smul_apply, smul_eq_mul, enorm_mul, mul_pow, ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]
  ring

lemma k30_tanForm_ge (S : ShearData n) {s : ℝ} (hs : 0 ≤ s) {q : ℕ} (u : L2Form n q) :
    ENNReal.ofReal (‖u‖ ^ 2) ≤ tanNormSqForm S.e s u := by
  unfold tanNormSqForm
  rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun I _ => sq_nonneg _)]
  exact Finset.sum_le_sum fun I _ => (CConvexGromov.Paper.lem_18_27_14 S.norm_e).2.1 s hs _

lemma k30_tanForm_sum (e : Cn n) (s : ℝ) {q : ℕ} {ι : Type} (I : Finset ι)
    (u : ι → L2Form n q) :
    tanNormSqForm e s (∑ i ∈ I, u i) ≤ (I.card : ℝ≥0∞) * ∑ i ∈ I, tanNormSqForm e s (u i) := by
  unfold tanNormSqForm
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  exact k30_tan_sum e s I _

lemma k30_tanForm_smul (e : Cn n) (s : ℝ) {q : ℕ} (c : ℂ) (u : L2Form n q) :
    tanNormSqForm e s (c • u) = ENNReal.ofReal (‖c‖ ^ 2) * tanNormSqForm e s u := by
  unfold tanNormSqForm
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [WithLp.ofLp_smul, Pi.smul_apply]
  exact k30_tan_smul e s c _

end Tan

end CConvexGromov.Standard.KohnNirenberg
