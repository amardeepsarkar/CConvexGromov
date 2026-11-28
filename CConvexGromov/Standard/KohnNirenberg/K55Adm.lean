import Mathlib.Algebra.Order.Chebyshev
import CConvexGromov.Paper.S18.Lem_18_27_14
import CConvexGromov.Paper.S18.Lem_18_27_43
import CConvexGromov.Paper.S18.Lem_18_27_44
import CConvexGromov.Paper.S18.Lem_18_27_45

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.55, helper: admissible Schwartz operators and the assembly of `R₂`

A `δ`-family `T δ : 𝓢 →L[ℂ] 𝓢` is *admissible* (`k55Adm`) if there is `C ≥ 0`, chosen before `δ`,
such that for every `δ > 0` the bilinear transpose of `T δ` is a bounded operator `L` on `L²` with
`ofReal ‖L w‖² ≤ ofReal C · tanNormSq e s w`. Admissible families are closed under sums, differences
and finite sums; the elementary operators `τ₀`, `τ₁` (43(b), 44), `τ₀ ∘ X` (45(b)) and
`X ∘ b • τ₀` (45(a),(c)) are admissible. `k55_assemble` turns a matrix of admissible families
`T_{k,il}` into `R₂ z := form2 (i l ↦ Q_{il} z − Q_{li} z)`, `Q_{il} z := Σ_k T_{k,il}ᵗ z_k`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov CConvexGromov.Paper MeasureTheory
open scoped ENNReal SchwartzMap

variable {n : ℕ}

/-- Admissible `δ`-family of Schwartz operators: its transpose is `δ`-uniformly tangentially
bounded (constant before `δ`). -/
def k55Adm (S : ShearData n) (s : ℝ) (T : ℝ → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ)) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ L : L2Fn n →L[ℂ] L2Fn n,
    (∀ (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)),
      (∫ x, (w : Cn n → ℂ) x * T δ φ x) = ∫ x, (L w : Cn n → ℂ) x * φ x) ∧
    ∀ w : L2Fn n, ENNReal.ofReal (‖L w‖ ^ 2) ≤ ENNReal.ofReal C * tanNormSq S.e s w

/-! ### Elementary inequalities -/

theorem k55_ofReal_norm_add_sq {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ENNReal.ofReal (‖a + b‖ ^ 2) ≤
      2 * ENNReal.ofReal (‖a‖ ^ 2) + 2 * ENNReal.ofReal (‖b‖ ^ 2) := by
  have h : ‖a + b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
    have := norm_add_le a b
    nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg (a + b), sq_nonneg (‖a‖ - ‖b‖)]
  calc _ ≤ ENNReal.ofReal (2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2) := ENNReal.ofReal_le_ofReal h
    _ = _ := by
      rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

theorem k55_ofReal_norm_sub_sq {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    ENNReal.ofReal (‖a - b‖ ^ 2) ≤
      2 * ENNReal.ofReal (‖a‖ ^ 2) + 2 * ENNReal.ofReal (‖b‖ ^ 2) := by
  rw [sub_eq_add_neg]
  simpa only [norm_neg] using k55_ofReal_norm_add_sq a (-b)

theorem k55_ofReal_norm_sum_sq {ι E : Type*} [SeminormedAddCommGroup E] (t : Finset ι)
    (f : ι → E) :
    ENNReal.ofReal (‖∑ i ∈ t, f i‖ ^ 2) ≤
      (t.card : ℝ≥0∞) * ∑ i ∈ t, ENNReal.ofReal (‖f i‖ ^ 2) := by
  have h1 : ‖∑ i ∈ t, f i‖ ^ 2 ≤ (t.card : ℝ) * ∑ i ∈ t, ‖f i‖ ^ 2 := by
    calc ‖∑ i ∈ t, f i‖ ^ 2 ≤ (∑ i ∈ t, ‖f i‖) ^ 2 := by
          gcongr
          exact norm_sum_le _ _
      _ ≤ _ := sq_sum_le_card_mul_sum_sq
  calc _ ≤ ENNReal.ofReal ((t.card : ℝ) * ∑ i ∈ t, ‖f i‖ ^ 2) := ENNReal.ofReal_le_ofReal h1
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
        ENNReal.ofReal_sum_of_nonneg (fun i _ => by positivity)]

theorem k55_tanNormSq_le_form (e : Cn n) (s : ℝ) (z : L2Form n 1) (k : Fin n) :
    tanNormSq e s (z.ofLp (singleIdx k)) ≤ tanNormSqForm e s z := by
  rw [k2d_tanNormSqForm_one]
  exact Finset.single_le_sum (f := fun k => tanNormSq e s (z.ofLp (singleIdx k)))
    (fun _ _ => by simp) (Finset.mem_univ k)

theorem k55_integral_mul_sum {ι : Type*} (t : Finset ι) (w : L2Fn n) (φ : ι → 𝓢(Cn n, ℂ)) :
    (∫ x, (w : Cn n → ℂ) x * (∑ i ∈ t, φ i) x) = ∑ i ∈ t, ∫ x, (w : Cn n → ℂ) x * φ i x := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simp
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih,
      ← integral_add (k2b_integrable_l2Fn_mul_schwartz _ _)
        (k2b_integrable_l2Fn_mul_schwartz w (∑ i ∈ t, φ i))]
    congr 1
    funext x
    rw [← mul_add]
    rfl

/-! ### Closure properties -/

theorem k55Adm_congr {S : ShearData n} {s : ℝ} {T T' : ℝ → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ)}
    (h : k55Adm S s T) (hTT : ∀ δ : ℝ, 0 < δ → T δ = T' δ) : k55Adm S s T' := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun δ hδ => ?_⟩
  obtain ⟨L, h1, h2⟩ := h δ hδ
  exact ⟨L, fun w φ => by rw [← hTT δ hδ]; exact h1 w φ, h2⟩

theorem k55Adm_zero (S : ShearData n) (s : ℝ) : k55Adm S s (fun _ => 0) := by
  refine ⟨0, le_rfl, fun δ _ => ⟨0, fun w φ => ?_, fun w => by simp⟩⟩
  simp only [zero_apply]
  rw [integral_zero_l2Fn_mul]
  simp

theorem k55Adm_add {S : ShearData n} {s : ℝ} {T₁ T₂ : ℝ → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ)}
    (h₁ : k55Adm S s T₁) (h₂ : k55Adm S s T₂) : k55Adm S s (fun δ => T₁ δ + T₂ δ) := by
  obtain ⟨C₁, hC₁, h₁⟩ := h₁
  obtain ⟨C₂, hC₂, h₂⟩ := h₂
  refine ⟨2 * C₁ + 2 * C₂, by positivity, fun δ hδ => ?_⟩
  obtain ⟨L₁, hL₁, hB₁⟩ := h₁ δ hδ
  obtain ⟨L₂, hL₂, hB₂⟩ := h₂ δ hδ
  refine ⟨L₁ + L₂, fun w φ => ?_, fun w => ?_⟩
  · have e1 : (fun x => (w : Cn n → ℂ) x * (T₁ δ + T₂ δ) φ x) =
        fun x => (w : Cn n → ℂ) x * T₁ δ φ x + (w : Cn n → ℂ) x * T₂ δ φ x := by
      funext x
      rw [← mul_add]
      rfl
    rw [e1, integral_add (k2b_integrable_l2Fn_mul_schwartz _ _)
      (k2b_integrable_l2Fn_mul_schwartz _ _), hL₁, hL₂,
      ← integral_add (k2b_integrable_l2Fn_mul_schwartz _ _)
        (k2b_integrable_l2Fn_mul_schwartz _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (L₁ w) (L₂ w)] with x hx
    rw [add_apply, hx, Pi.add_apply, add_mul]
  · calc ENNReal.ofReal (‖(L₁ + L₂) w‖ ^ 2)
        ≤ 2 * ENNReal.ofReal (‖L₁ w‖ ^ 2) + 2 * ENNReal.ofReal (‖L₂ w‖ ^ 2) :=
          k55_ofReal_norm_add_sq _ _
      _ ≤ 2 * (ENNReal.ofReal C₁ * tanNormSq S.e s w) +
            2 * (ENNReal.ofReal C₂ * tanNormSq S.e s w) := by
          gcongr
          · exact hB₁ w
          · exact hB₂ w
      _ = ENNReal.ofReal (2 * C₁ + 2 * C₂) * tanNormSq S.e s w := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
          ring

theorem k55Adm_neg {S : ShearData n} {s : ℝ} {T : ℝ → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ)}
    (h : k55Adm S s T) : k55Adm S s (fun δ => -T δ) := by
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, fun δ hδ => ?_⟩
  obtain ⟨L, hL, hB⟩ := h δ hδ
  refine ⟨-L, fun w φ => ?_, fun w => ?_⟩
  · have e1 : (fun x => (w : Cn n → ℂ) x * (-T δ) φ x) =
        fun x => -((w : Cn n → ℂ) x * T δ φ x) := by
      funext x
      rw [← mul_neg]
      rfl
    rw [e1, integral_neg, hL, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (L w)] with x hx
    rw [neg_apply, hx, Pi.neg_apply, neg_mul]
  · rw [neg_apply, norm_neg]
    exact hB w

theorem k55Adm_sub {S : ShearData n} {s : ℝ} {T₁ T₂ : ℝ → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ)}
    (h₁ : k55Adm S s T₁) (h₂ : k55Adm S s T₂) : k55Adm S s (fun δ => T₁ δ - T₂ δ) :=
  k55Adm_congr (k55Adm_add h₁ (k55Adm_neg h₂)) fun _ _ => (sub_eq_add_neg _ _).symm

theorem k55Adm_sum {S : ShearData n} {s : ℝ} {ι : Type*} (t : Finset ι)
    {T : ι → ℝ → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ)} (h : ∀ i ∈ t, k55Adm S s (T i)) :
    k55Adm S s (fun δ => ∑ i ∈ t, T i δ) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    simpa using k55Adm_zero S s
  | insert a t ha ih =>
    refine k55Adm_congr (k55Adm_add (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))) fun δ _ => ?_
    rw [Finset.sum_insert ha]

/-! ### Base cases: the elementary operators (43(b), 44, 45) -/

theorem k55_isTanCoeff_onCoeff {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a) (X : K2Dir n) :
    IsTanCoeff e (X.onCoeff e a) := by
  cases X with
  | real v => exact ha.fderiv_apply v
  | P k => exact k2b_isTanCoeff_tanDbar ha e k
  | Pbar k => exact k2b_isTanCoeff_tanDz ha e k

/-- `τ₀(a₁,a₂,a₃)` is admissible, with transpose `−Z(a₃,a₂,a₁)` (43(b), 44(a,d), 14.2). -/
theorem k55Adm_tau0 (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {a₁ a₂ a₃ : Cn n → ℂ} (ha₁ : IsTanCoeff S.e a₁) (ha₂ : IsTanCoeff S.e a₂)
    (ha₃ : IsTanCoeff S.e a₃) : k55Adm S s (fun δ => k2Tau0 S.e s δ a₁ a₂ a₃) := by
  have h43 := lem_18_27_43 S hs0 hs1 ha₁ ha₂ ha₃
  have h44 := lem_18_27_44 S hs0 hs1 ha₃ ha₂ ha₁
  obtain ⟨C, hC, hZ⟩ := h44.1.1
  refine ⟨C ^ 2, by positivity, fun δ hδ => ?_⟩
  obtain ⟨hadd, hsmul, -⟩ := h44.2.2.2 δ hδ
  let Lz : L2Fn n →ₗ[ℂ] L2Fn n :=
    { toFun := k2Z S.e s δ a₃ a₂ a₁, map_add' := hadd, map_smul' := hsmul }
  let L : L2Fn n →L[ℂ] L2Fn n := Lz.mkContinuous C (fun w => hZ δ hδ w)
  have hLw : ∀ w, L w = k2Z S.e s δ a₃ a₂ a₁ w := fun _ => rfl
  refine ⟨-L, fun w φ => ?_, fun w => ?_⟩
  · rw [(h43.2 δ hδ w φ).1, ← integral_neg]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_neg (L w)] with x hx
    rw [neg_apply, hx, Pi.neg_apply, neg_mul, hLw]
  · rw [neg_apply, norm_neg]
    have h1 : ‖L w‖ ≤ C * ‖w‖ := hZ δ hδ w
    have h2 := (lem_18_27_14 S.norm_e).2.1 s hs0.le w
    calc ENNReal.ofReal (‖L w‖ ^ 2) ≤ ENNReal.ofReal (C ^ 2 * ‖w‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal (by rw [← mul_pow]; gcongr)
      _ = ENNReal.ofReal (C ^ 2) * ENNReal.ofReal (‖w‖ ^ 2) := ENNReal.ofReal_mul (by positivity)
      _ ≤ _ := by gcongr

/-- `τ₁(a₁,a₂,X,a₃)` is admissible, with transpose `Y(a₃,a₂,X,a₁)` (43(b), 44(b,d)). -/
theorem k55Adm_tau1 (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {a₁ a₂ a₃ : Cn n → ℂ} (ha₁ : IsTanCoeff S.e a₁) (ha₂ : IsTanCoeff S.e a₂)
    (ha₃ : IsTanCoeff S.e a₃) (X : K2Dir n) (hX : X.IsTangent S.e) :
    k55Adm S s (fun δ => k2Tau1 S.e s δ a₁ a₂ X a₃) := by
  have h43 := lem_18_27_43 S hs0 hs1 ha₁ ha₂ ha₃
  have h44 := lem_18_27_44 S hs0 hs1 ha₃ ha₂ ha₁
  obtain ⟨C, hC1, hY⟩ := (h44.2.1 X hX).1
  refine ⟨C, by linarith, fun δ hδ => ?_⟩
  obtain ⟨-, -, hd⟩ := h44.2.2.2 δ hδ
  obtain ⟨hadd, hsmul, -, -, Cδ, -, hb⟩ := hd X hX
  let Ly : L2Fn n →ₗ[ℂ] L2Fn n :=
    { toFun := k2Y S.e s δ a₃ a₂ X a₁, map_add' := hadd, map_smul' := hsmul }
  exact ⟨Ly.mkContinuous Cδ (fun w => (hb w).1), fun w φ => (h43.2 δ hδ w φ).2 X hX,
    fun w => hY δ hδ w⟩

/-- `τ₀(a₁,a₂,a₃) ∘ X` is admissible (45(b): derivative inside). -/
theorem k55Adm_tau0_comp (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {a₁ a₂ a₃ : Cn n → ℂ} (ha₁ : IsTanCoeff S.e a₁) (ha₂ : IsTanCoeff S.e a₂)
    (ha₃ : IsTanCoeff S.e a₃) (X : K2Dir n) (hX : X.IsTangent S.e) :
    k55Adm S s (fun δ => k2Tau0 S.e s δ a₁ a₂ a₃ ∘L X.toSchwartz S.e) := by
  have h45 := lem_18_27_45 S 0 hs0 hs1 ha₁ ha₂ ha₃
  refine k55Adm_congr (k55Adm_sub (k55Adm_sub (k55Adm_tau1 S hs0 hs1 ha₁ ha₂ ha₃ X hX)
    (k55Adm_tau0 S hs0 hs1 ha₁ (k55_isTanCoeff_onCoeff ha₂ X) ha₃))
    (k55Adm_tau0 S hs0 hs1 ha₁ ha₂ (k55_isTanCoeff_onCoeff ha₃ X))) fun δ hδ => ?_
  refine ContinuousLinearMap.ext fun φ => ?_
  simp only [sub_apply, ContinuousLinearMap.comp_apply]
  exact (h45.2.1 δ hδ X φ).symm

/-- `X ∘ (b •) ∘ τ₀(a₁,a₂,a₃)` is admissible (45(c) then 45(a): derivative outside). -/
theorem k55Adm_comp_tau0 (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {a₁ a₂ a₃ : Cn n → ℂ} (ha₁ : IsTanCoeff S.e a₁) (ha₂ : IsTanCoeff S.e a₂)
    (ha₃ : IsTanCoeff S.e a₃) {b : Cn n → ℂ} (hb : IsTanCoeff S.e b) (X : K2Dir n)
    (hX : X.IsTangent S.e) :
    k55Adm S s (fun δ => X.toSchwartz S.e ∘L SchwartzMap.smulLeftCLM ℂ b ∘L
      k2Tau0 S.e s δ a₁ a₂ a₃) := by
  have hba : IsTanCoeff S.e (fun x => b x * a₁ x) := hb.mul ha₁
  have h45 := lem_18_27_45 S 0 hs0 hs1 ha₁ ha₂ ha₃
  have h45' := lem_18_27_45 S 0 hs0 hs1 hba ha₂ ha₃
  refine k55Adm_congr (k55Adm_add
    (k55Adm_tau0 S hs0 hs1 (k55_isTanCoeff_onCoeff hba X) ha₂ ha₃)
    (k55Adm_tau1 S hs0 hs1 hba ha₂ ha₃ X hX)) fun δ hδ => ?_
  refine ContinuousLinearMap.ext fun φ => ?_
  simp only [add_apply, ContinuousLinearMap.comp_apply]
  rw [(h45.2.2.1 δ hδ).1 b hb φ, h45'.1 δ hδ X φ]

/-- Families `G` such that `X ∘ (b •) ∘ G` is admissible for every tangent `X` and every
tangential coefficient `b`. -/
def k55AdmL (S : ShearData n) (s : ℝ) (G : ℝ → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ)) : Prop :=
  ∀ X : K2Dir n, X.IsTangent S.e → ∀ b : Cn n → ℂ, IsTanCoeff S.e b →
    k55Adm S s (fun δ => X.toSchwartz S.e ∘L SchwartzMap.smulLeftCLM ℂ b ∘L G δ)

theorem k55AdmL_tau0 (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {a₁ a₂ a₃ : Cn n → ℂ} (ha₁ : IsTanCoeff S.e a₁) (ha₂ : IsTanCoeff S.e a₂)
    (ha₃ : IsTanCoeff S.e a₃) : k55AdmL S s (fun δ => k2Tau0 S.e s δ a₁ a₂ a₃) :=
  fun X hX _ hb => k55Adm_comp_tau0 S hs0 hs1 ha₁ ha₂ ha₃ hb X hX

theorem k55AdmL_zero (S : ShearData n) (s : ℝ) : k55AdmL S s (fun _ => 0) :=
  fun _ _ _ _ => k55Adm_congr (k55Adm_zero S s) fun _ _ => by
    simp only [ContinuousLinearMap.comp_zero]

theorem k55AdmL_add {S : ShearData n} {s : ℝ} {G₁ G₂ : ℝ → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ)}
    (h₁ : k55AdmL S s G₁) (h₂ : k55AdmL S s G₂) : k55AdmL S s (fun δ => G₁ δ + G₂ δ) :=
  fun X hX b hb => k55Adm_congr (k55Adm_add (h₁ X hX b hb) (h₂ X hX b hb)) fun _ _ => by
    simp only [ContinuousLinearMap.comp_add]

theorem k55AdmL_sum {S : ShearData n} {s : ℝ} {ι : Type*} (t : Finset ι)
    {G : ι → ℝ → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ)} (h : ∀ i ∈ t, k55AdmL S s (G i)) :
    k55AdmL S s (fun δ => ∑ i ∈ t, G i δ) :=
  fun X hX b hb => k55Adm_congr (k55Adm_sum t fun i hi => h i hi X hX b hb) fun _ _ => by
    simp only [ContinuousLinearMap.comp_finsetSum]

/-! ### Assembly of `R₂` -/

/-- From a matrix of admissible families `T_{k,il}` to `R₂`: `C` before `δ`; for `δ > 0`,
`pair1 z (k ↦ Σ_{i,l} T_{k,il} Θ_{il}) = pair2 (R₂ z) Θ` for antisymmetric `Θ`, and the uniform
tangential bound. -/
theorem k55_assemble (S : ShearData n) {s : ℝ}
    (T : ℝ → Fin n → Fin n → Fin n → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ))
    (hT : ∀ k i l, k55Adm S s (fun δ => T δ k i l)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ R₂ : L2Form n 1 →L[ℂ] L2Form n 2,
      (∀ (z : L2Form n 1) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)), (∀ j k, Θ k j = -Θ j k) →
        pair1 z (fun k => ⇑(∑ i, ∑ l, T δ k i l (Θ i l))) =
          pair2 (R₂ z) (fun j k => ⇑(Θ j k))) ∧
      ∀ z : L2Form n 1,
        ENNReal.ofReal (‖R₂ z‖ ^ 2) ≤ ENNReal.ofReal C * tanNormSqForm S.e s z := by
  choose C hC hL using hT
  set C' : ℝ := ∑ k, ∑ i, ∑ l, C k i l with hC'
  have hC'0 : 0 ≤ C' :=
    Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun l _ => hC k i l
  have hCle : ∀ k i l, C k i l ≤ C' := by
    intro k i l
    calc C k i l ≤ ∑ l', C k i l' :=
          Finset.single_le_sum (f := fun l' => C k i l') (fun l' _ => hC k i l') (Finset.mem_univ l)
      _ ≤ ∑ i', ∑ l', C k i' l' :=
          Finset.single_le_sum (f := fun i' => ∑ l', C k i' l')
            (fun i' _ => Finset.sum_nonneg fun l' _ => hC k i' l') (Finset.mem_univ i)
      _ ≤ C' :=
          Finset.single_le_sum (f := fun k' => ∑ i', ∑ l', C k' i' l')
            (fun k' _ => Finset.sum_nonneg fun i' _ => Finset.sum_nonneg fun l' _ => hC k' i' l')
            (Finset.mem_univ k)
  refine ⟨4 * ((n : ℝ) * n) * ((n : ℝ) * n * C'), by positivity, fun δ hδ => ?_⟩
  choose L hLpair hLbd using fun k i l => hL k i l δ hδ
  let Q : Fin n → Fin n → L2Form n 1 →L[ℂ] L2Fn n := fun i l => ∑ k, L k i l ∘L k2CoordCLM k
  let R₂ : L2Form n 1 →L[ℂ] L2Form n 2 :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : MultiIdx n 2 => L2Fn n)).symm.toContinuousLinearMap ∘L
      ContinuousLinearMap.pi fun J => Q (k2Idx2Equiv J).1.1 (k2Idx2Equiv J).1.2 -
        Q (k2Idx2Equiv J).1.2 (k2Idx2Equiv J).1.1
  have hR : ∀ z, R₂ z = k2Form2 (fun i l => Q i l z - Q l i z) := fun z => rfl
  have hQ : ∀ z i l, Q i l z = ∑ k, L k i l (z.ofLp (singleIdx k)) := by
    intro z i l
    simp only [Q, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.comp_apply]
    rfl
  refine ⟨R₂, fun z Θ hΘ => ?_, fun z => ?_⟩
  · have key := k2b_sum_integral_antisymm_form2 (fun i l => Q i l z) (fun j k => ⇑(Θ j k))
      (fun i l => by rw [hΘ i l]; rfl) (fun i l => k2b_integrable_l2Fn_mul_schwartz _ _)
    beta_reduce at key
    rw [hR]
    unfold pair2
    rw [← key]
    unfold pair1
    have h1 : ∀ k, (∫ x, ((z.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x *
        (∑ i, ∑ l, T δ k i l (Θ i l)) x) =
        ∑ i, ∑ l, ∫ x, (L k i l (z.ofLp (singleIdx k)) : Cn n → ℂ) x * Θ i l x := by
      intro k
      rw [k55_integral_mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [k55_integral_mul_sum]
      exact Finset.sum_congr rfl fun l _ => hLpair k i l _ _
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [hQ, k2d_integral_finsetSum_mul]
  · have hQb : ∀ i l, ENNReal.ofReal (‖Q i l z‖ ^ 2) ≤
        ENNReal.ofReal ((n : ℝ) * n * C') * tanNormSqForm S.e s z := by
      intro i l
      rw [hQ]
      calc _ ≤ ((Finset.univ : Finset (Fin n)).card : ℝ≥0∞) *
            ∑ k, ENNReal.ofReal (‖L k i l (z.ofLp (singleIdx k))‖ ^ 2) :=
            k55_ofReal_norm_sum_sq _ _
        _ ≤ ((Finset.univ : Finset (Fin n)).card : ℝ≥0∞) *
            ∑ _k : Fin n, ENNReal.ofReal C' * tanNormSqForm S.e s z := by
            gcongr with k
            calc _ ≤ ENNReal.ofReal (C k i l) * tanNormSq S.e s (z.ofLp (singleIdx k)) :=
                  hLbd k i l _
              _ ≤ _ := by
                  gcongr
                  · exact hCle k i l
                  · exact k55_tanNormSq_le_form S.e s z k
        _ = _ := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul (p := (n : ℝ) * n) (by positivity),
              ENNReal.ofReal_mul (p := (n : ℝ)) (by positivity), ENNReal.ofReal_natCast]
            ring
    rw [hR, k2b_norm_sq_k2Form2]
    have hle : (∑ j, ∑ k, if j < k then ‖Q j k z - Q k j z‖ ^ 2 else 0) ≤
        ∑ j, ∑ k, ‖Q j k z - Q k j z‖ ^ 2 := by
      gcongr with j _ k _
      split_ifs
      · exact le_rfl
      · positivity
    calc ENNReal.ofReal (∑ j, ∑ k, if j < k then ‖Q j k z - Q k j z‖ ^ 2 else 0)
        ≤ ENNReal.ofReal (∑ j, ∑ k, ‖Q j k z - Q k j z‖ ^ 2) := ENNReal.ofReal_le_ofReal hle
      _ = ∑ j, ∑ k, ENNReal.ofReal (‖Q j k z - Q k j z‖ ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun j _ => by positivity)]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
      _ ≤ ∑ _j : Fin n, ∑ _k : Fin n,
            (2 * (ENNReal.ofReal ((n : ℝ) * n * C') * tanNormSqForm S.e s z) +
              2 * (ENNReal.ofReal ((n : ℝ) * n * C') * tanNormSqForm S.e s z)) := by
          gcongr with j _ k _
          exact (k55_ofReal_norm_sub_sq _ _).trans (by gcongr <;> exact hQb _ _)
      _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          rw [ENNReal.ofReal_mul (p := 4 * ((n : ℝ) * n)) (by positivity),
            ENNReal.ofReal_mul (p := (4 : ℝ)) (by norm_num),
            ENNReal.ofReal_mul (p := (n : ℝ)) (by positivity), ENNReal.ofReal_ofNat,
            ENNReal.ofReal_natCast]
          ring

end CConvexGromov.Standard.KohnNirenberg
