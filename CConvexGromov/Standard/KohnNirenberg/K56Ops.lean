import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Helpers for node 18.27.56 (`R₃ = T̃^{(2)}`)

* CLM versions of `ζ ↦ ζ_{jk}`, `k2Form2`, `k2WedgeL2 a`, `k2ContrL2 a`, `k2LamForm2`, built from
 `mulLinf` (they agree with the `mulFn` formulas for bounded continuous coefficients), and the
 operator `k56_R3 = Λζ + c ∧ T̃(b⌟ζ) − Λ(c ∧ (b⌟ζ))` (closed form of `T̃^{(2)}`);
* additivity of `pair1`, `pair2` with Schwartz test matrices;
* the `L²` bound of `k2WedgeL2`, and the form-level versions of the `Λ` bound and the `Λ` transfer.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap

variable {n : ℕ}

/-! ### CLMs -/

/-- `ζ ↦ ζ_{jk}` as a CLM. -/
noncomputable def k56_coeff2CLM (j k : Fin n) : L2Form n 2 →L[ℂ] L2Fn n :=
  if h : j < k then PiLp.proj 2 (fun _ : MultiIdx n 2 => L2Fn n) (k2PairIdx h.ne)
  else if h' : k < j then -PiLp.proj 2 (fun _ : MultiIdx n 2 => L2Fn n) (k2PairIdx h'.ne)
  else 0

theorem k56_coeff2CLM_apply (j k : Fin n) (ζ : L2Form n 2) :
    k56_coeff2CLM j k ζ = k2Coeff2 ζ j k := by
  unfold k56_coeff2CLM k2Coeff2
  split_ifs <;> simp

/-- `k2Form2` as a CLM. -/
noncomputable def k56_form2CLM : (Fin n → Fin n → L2Fn n) →L[ℂ] L2Form n 2 :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : MultiIdx n 2 => L2Fn n)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun J =>
      ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => L2Fn n) (k2Idx2Equiv J).1.2 ∘L
        ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => Fin n → L2Fn n)
          (k2Idx2Equiv J).1.1

theorem k56_form2CLM_apply (Z : Fin n → Fin n → L2Fn n) : k56_form2CLM Z = k2Form2 Z := rfl

/-- `k2WedgeL2 a` as a CLM. -/
noncomputable def k56_wedgeCLM (a : Fin n → Cn n → ℂ) : L2Form n 1 →L[ℂ] L2Form n 2 :=
  k56_form2CLM ∘L ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun k =>
    mulLinf (a j) ∘L k2CoordCLM k - mulLinf (a k) ∘L k2CoordCLM j

theorem k56_wedgeCLM_apply (a : Fin n → Cn n → ℂ)
    (ha : ∀ k, Continuous (a k) ∧ ∃ C : ℝ, ∀ x, ‖a k x‖ ≤ C) (z : L2Form n 1) :
    k56_wedgeCLM a z = k2WedgeL2 a z := by
  simp only [k56_wedgeCLM, ContinuousLinearMap.comp_apply, k56_form2CLM_apply, k2WedgeL2]
  congr 1
  funext j k
  simp only [ContinuousLinearMap.pi_apply, sub_apply,
    ContinuousLinearMap.comp_apply, k2d_coordCLM_apply]
  obtain ⟨hcj, Cj, hCj⟩ := ha j
  obtain ⟨hck, Ck, hCk⟩ := ha k
  rw [← k17_mulFn_eq_mulLinf hcj hCj, ← k17_mulFn_eq_mulLinf hck hCk]

/-- `k2ContrL2 a` as a CLM. -/
noncomputable def k56_contrCLM (a : Fin n → Cn n → ℂ) : L2Form n 2 →L[ℂ] L2Form n 1 :=
  k2Form1CLM ∘L ContinuousLinearMap.pi fun k => ∑ j, mulLinf (a j) ∘L k56_coeff2CLM j k

theorem k56_contrCLM_apply (a : Fin n → Cn n → ℂ)
    (ha : ∀ k, Continuous (a k) ∧ ∃ C : ℝ, ∀ x, ‖a k x‖ ≤ C) (ζ : L2Form n 2) :
    k56_contrCLM a ζ = k2ContrL2 a ζ := by
  simp only [k56_contrCLM, ContinuousLinearMap.comp_apply, k2d_form1CLM_apply, k2ContrL2]
  congr 1
  funext k
  simp only [ContinuousLinearMap.pi_apply, sum_apply,
    ContinuousLinearMap.comp_apply, k56_coeff2CLM_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  obtain ⟨hc, C, hC⟩ := ha j
  exact (k17_mulFn_eq_mulLinf hc hC _).symm

/-- `k2LamForm2` as a CLM. -/
noncomputable def k56_lamForm2CLM (e : Cn n) (s δ : ℝ) : L2Form n 2 →L[ℂ] L2Form n 2 :=
  k56_form2CLM ∘L ContinuousLinearMap.pi fun j => ContinuousLinearMap.pi fun k =>
    tanBessel e s δ ∘L k56_coeff2CLM j k

theorem k56_lamForm2CLM_apply (e : Cn n) (s δ : ℝ) (ζ : L2Form n 2) :
    k56_lamForm2CLM e s δ ζ = k2LamForm2 e s δ ζ := by
  simp only [k56_lamForm2CLM, ContinuousLinearMap.comp_apply, k56_form2CLM_apply, k2LamForm2]
  congr 1
  funext j k
  simp only [ContinuousLinearMap.pi_apply, ContinuousLinearMap.comp_apply, k56_coeff2CLM_apply]

/-- `T̃^{(2)} ζ := Λζ + c ∧ T̃(b⌟ζ) − Λ(c ∧ (b⌟ζ))`. -/
noncomputable def k56_R3 (S : ShearData n) (s δ : ℝ) : L2Form n 2 →L[ℂ] L2Form n 2 :=
  k56_lamForm2CLM S.e s δ + k56_wedgeCLM S.coeffC ∘L k2Ttilde S s δ ∘L k56_contrCLM S.bcoef -
    k56_lamForm2CLM S.e s δ ∘L k56_wedgeCLM S.coeffC ∘L k56_contrCLM S.bcoef

theorem k56_R3_apply (S : ShearData n) (s δ : ℝ) (ζ : L2Form n 2) :
    k56_R3 S s δ ζ = k2LamForm2 S.e s δ ζ +
      k2WedgeL2 S.coeffC (k2Ttilde S s δ (k2ContrL2 S.bcoef ζ)) -
      k2LamForm2 S.e s δ (k2WedgeL2 S.coeffC (k2ContrL2 S.bcoef ζ)) := by
  have hb : ∀ k, Continuous (S.bcoef k) ∧ ∃ C : ℝ, ∀ x, ‖S.bcoef k x‖ ≤ C :=
    fun k => k2d_bddCont (S.isTanCoeffInv_bcoef k)
  have hc : ∀ k, Continuous (S.coeffC k) ∧ ∃ C : ℝ, ∀ x, ‖S.coeffC k x‖ ≤ C :=
    fun k => k2d_bddCont (S.isTanCoeffInv_coeffC k)
  simp only [k56_R3, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, k56_lamForm2CLM_apply, k56_contrCLM_apply _ hb,
    k56_wedgeCLM_apply _ hc]

/-! ### Additivity of the pairings (Schwartz test objects) -/

theorem k56_pair2_add_right (ζ : L2Form n 2) (A B : Fin n → Fin n → 𝓢(Cn n, ℂ)) :
    pair2 ζ (fun j k => ⇑(A j k + B j k)) =
      pair2 ζ (fun j k => ⇑(A j k)) + pair2 ζ (fun j k => ⇑(B j k)) := by
  simp only [pair2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · simp only [add_apply, mul_add]
    exact integral_add (k2b_integrable_l2Fn_mul_schwartz _ _)
      (k2b_integrable_l2Fn_mul_schwartz _ _)
  · simp

theorem k56_pair2_add_left (ζ η : L2Form n 2) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) :
    pair2 (ζ + η) (fun j k => ⇑(Θ j k)) =
      pair2 ζ (fun j k => ⇑(Θ j k)) + pair2 η (fun j k => ⇑(Θ j k)) := by
  simp only [pair2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [← integral_add (k2b_integrable_l2Fn_mul_schwartz _ _)
      (k2b_integrable_l2Fn_mul_schwartz _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (k2Coeff2 ζ j k) (k2Coeff2 η j k)] with x hx
    rw [k2Coeff2_add, hx, Pi.add_apply, add_mul]
  · simp

theorem k56_pair2_sub_left (ζ η : L2Form n 2) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) :
    pair2 (ζ - η) (fun j k => ⇑(Θ j k)) =
      pair2 ζ (fun j k => ⇑(Θ j k)) - pair2 η (fun j k => ⇑(Θ j k)) := by
  simp only [pair2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [← integral_sub (k2b_integrable_l2Fn_mul_schwartz _ _)
      (k2b_integrable_l2Fn_mul_schwartz _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (k2Coeff2 ζ j k) (k2Coeff2 η j k)] with x hx
    rw [k2Coeff2_sub, hx, Pi.sub_apply, sub_mul]
  · simp

theorem k56_pair1_sub_right (z : L2Form n 1) (A B : Fin n → 𝓢(Cn n, ℂ)) :
    pair1 z (fun k => ⇑(A k - B k)) = pair1 z (fun k => ⇑(A k)) - pair1 z (fun k => ⇑(B k)) := by
  simp only [pair1, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [sub_apply, mul_sub]
  exact integral_sub (k2b_integrable_l2Fn_mul_schwartz _ _) (k2b_integrable_l2Fn_mul_schwartz _ _)

/-! ### Coefficient formulas of the Schwartz operations -/

theorem k56_coe_contrS (a : Fin n → Cn n → ℂ) (ha : ∀ j, Function.HasTemperateGrowth (a j))
    (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    ⇑(k2ContrS a Θ k) = fun x => ∑ j, a j x * Θ j k x := by
  funext x
  rw [k2d_contrS_apply]
  simp [SchwartzMap.smulLeftCLM_apply_apply (ha _)]

theorem k56_coe_wedgeS (a : Fin n → Cn n → ℂ) (ha : ∀ j, Function.HasTemperateGrowth (a j))
    (y : Fin n → 𝓢(Cn n, ℂ)) (j k : Fin n) :
    ⇑(k2WedgeS a y j k) = fun x => a j x * y k x - a k x * y j x := by
  funext x
  rw [k2d_wedgeS_apply]
  simp [SchwartzMap.smulLeftCLM_apply_apply (ha _)]

/-! ### Bounds -/

theorem k56_norm_ofLp_le (z : L2Form n 1) (k : Fin n) : ‖z.ofLp (singleIdx k)‖ ≤ ‖z‖ := by
  have h2 : ‖z.ofLp (singleIdx k)‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    rw [k2_norm_sq_one z]
    exact Finset.single_le_sum (f := fun k => ‖z.ofLp (singleIdx k)‖ ^ 2)
      (fun i _ => sq_nonneg _) (Finset.mem_univ k)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp h2

/-- `‖a ∧ z‖² ≤ 4 n² A² ‖z‖²` for continuous coefficients bounded by `A`. -/
theorem k56_norm_sq_wedgeL2_le (a : Fin n → Cn n → ℂ) {A : ℝ} (ha : ∀ j, Continuous (a j))
    (hA : ∀ j x, ‖a j x‖ ≤ A) (z : L2Form n 1) :
    ‖k2WedgeL2 a z‖ ^ 2 ≤ (4 * (n : ℝ) ^ 2 * A ^ 2) * ‖z‖ ^ 2 := by
  have hE : ∀ j k, ‖mulFn (a j) (z.ofLp (singleIdx k)) - mulFn (a k) (z.ofLp (singleIdx j))‖ ^ 2
      ≤ 4 * A ^ 2 * ‖z‖ ^ 2 := by
    intro j k
    have h1 := norm_mulFn_le (ha j) (hA j) (z.ofLp (singleIdx k))
    have h2 := norm_mulFn_le (ha k) (hA k) (z.ofLp (singleIdx j))
    have h3 := norm_sub_le (mulFn (a j) (z.ofLp (singleIdx k)))
      (mulFn (a k) (z.ofLp (singleIdx j)))
    have hzk := k56_norm_ofLp_le z k
    have hzj := k56_norm_ofLp_le z j
    have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA j 0)
    have h4 : ‖mulFn (a j) (z.ofLp (singleIdx k)) - mulFn (a k) (z.ofLp (singleIdx j))‖ ≤
        2 * A * ‖z‖ := by
      have := mul_le_mul_of_nonneg_left hzk hA0
      have := mul_le_mul_of_nonneg_left hzj hA0
      linarith
    have h5 := pow_le_pow_left₀ (norm_nonneg _) h4 2
    calc _ ≤ (2 * A * ‖z‖) ^ 2 := h5
      _ = 4 * A ^ 2 * ‖z‖ ^ 2 := by ring
  rw [k2WedgeL2, k2b_norm_sq_k2Form2]
  calc (∑ j, ∑ k, if j < k then ‖mulFn (a j) (z.ofLp (singleIdx k)) -
          mulFn (a k) (z.ofLp (singleIdx j))‖ ^ 2 else 0)
      ≤ ∑ _j : Fin n, ∑ _k : Fin n, 4 * A ^ 2 * ‖z‖ ^ 2 := by
        refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => ?_
        split_ifs
        · exact hE j k
        · positivity
    _ = (4 * (n : ℝ) ^ 2 * A ^ 2) * ‖z‖ ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring

/-- The form-level `Λ` bound, from the scalar one (15.δ5). -/
theorem k56_lamForm2_bound (e : Cn n) (s δ : ℝ)
    (hΛ : ∀ w : L2Fn n, ENNReal.ofReal (‖tanBessel e s δ w‖ ^ 2) ≤ tanNormSq e s w)
    (ζ : L2Form n 2) :
    ENNReal.ofReal (‖k2LamForm2 e s δ ζ‖ ^ 2) ≤ tanNormSqForm e s ζ := by
  rw [k2LamForm2, k2b_norm_sq_k2Form2, k2d_tanNormSqForm_two,
    ENNReal.ofReal_sum_of_nonneg fun j _ =>
      Finset.sum_nonneg fun k _ => by split_ifs <;> positivity]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun k _ => by split_ifs <;> positivity]
  refine Finset.sum_le_sum fun k _ => ?_
  split_ifs
  · exact hΛ _
  · simp

/-- The form-level `Λ` transfer, from the scalar one (39(a), 40(a)). -/
theorem k56_pair2_lamS2 (e : Cn n) (s δ : ℝ)
    (hΛ : ∀ (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)),
      (∫ x, ((tanBessel e s δ w : L2Fn n) : Cn n → ℂ) x * φ x) =
        ∫ x, (w : Cn n → ℂ) x * (tanBesselSchwartz e s δ φ) x)
    (ζ : L2Form n 2) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) :
    pair2 ζ (fun j k => ⇑(k2LamS2 e s δ Θ j k)) =
      pair2 (k2LamForm2 e s δ ζ) (fun j k => ⇑(Θ j k)) := by
  simp only [pair2, k2d_k2Coeff2_lamForm2, k2d_lamS2_apply, hΛ]

end CConvexGromov.Standard.KohnNirenberg
