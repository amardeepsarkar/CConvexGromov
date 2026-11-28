import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import Mathlib.Algebra.Order.Chebyshev

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.52, helper: assembling `R` from scalar terms

Generic functional analysis for `lem_18_27_52`: if every Schwartz operator `F δ l i` has an `L²`
transpose `T` (pairing identity against `L²`) whose adjoint satisfies a tangential bound with a
constant chosen before `δ`, then the vector operator `Ψ ↦ Σ_l Σ_i F δ l i ψ_l` has a transpose
`R : L2Fn n →L[ℂ] L2Form n 1`, `(R W)_l = Σ_i T_{l,i} W`, with the same kind of bound on `R†`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap

variable {n : ℕ}

/-- `(k2CoordCLM l)† v` is the 1-form with `v` in the `l`-th slot. -/
theorem k52_adjoint_coord (l : Fin n) (v : L2Fn n) :
    ContinuousLinearMap.adjoint (k2CoordCLM l) v = (PiLp.single 2 (singleIdx l) v : L2Form n 1) := by
  refine ext_inner_right ℂ fun z => ?_
  rw [ContinuousLinearMap.adjoint_inner_left, PiLp.inner_apply]
  rw [Finset.sum_eq_single (singleIdx l)]
  · rw [PiLp.single_eq_same]
    rfl
  · intro I _ hI
    rw [PiLp.single_eq_of_ne (p := 2) hI, inner_zero_left]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem k52_singleIdx_inj {k l : Fin n} : singleIdx k = singleIdx l ↔ k = l := by
  constructor
  · intro h
    have h' := congrArg Subtype.val h
    simpa [singleIdx] using h'
  · rintro rfl
    rfl

theorem k52_coord_adjoint_coord (k l : Fin n) (v : L2Fn n) :
    k2CoordCLM k (ContinuousLinearMap.adjoint (k2CoordCLM l) v) = if k = l then v else 0 := by
  rw [k52_adjoint_coord]
  show (PiLp.single 2 (singleIdx l) v : L2Form n 1) (singleIdx k) = _
  split_ifs with h
  · subst h
    exact PiLp.single_eq_same _ _ _
  · exact PiLp.single_eq_of_ne (p := 2) (fun h' => h (k52_singleIdx_inj.mp h')) _

/-- `(∫ W · Σ_i φ_i) = Σ_i (∫ W · φ_i)` for Schwartz `φ_i`. -/
theorem k52_integral_mul_sum {ι : Type*} (s : Finset ι) (W : L2Fn n)
    (φ : ι → 𝓢(Cn n, ℂ)) :
    (∫ x, (W : Cn n → ℂ) x * (∑ i ∈ s, φ i) x) = ∑ i ∈ s, ∫ x, (W : Cn n → ℂ) x * φ i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih,
      ← integral_add (k2b_integrable_l2Fn_mul_schwartz _ _)
        (k2b_integrable_l2Fn_mul_schwartz _ _)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only [add_apply]
    ring

/-- `‖Σ_i x_i‖² ≤ #ι Σ_i ‖x_i‖²`. -/
theorem k52_norm_sum_sq_le {E : Type*} [NormedAddCommGroup E] {ι : Type*} [Fintype ι]
    (x : ι → E) : ‖∑ i, x i‖ ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, ‖x i‖ ^ 2 := by
  have h1 : ‖∑ i, x i‖ ≤ ∑ i, ‖x i‖ := norm_sum_le _ _
  have h2 := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖x i‖)
  calc ‖∑ i, x i‖ ^ 2 ≤ (∑ i, ‖x i‖) ^ 2 := by gcongr
    _ ≤ _ := by simpa using h2

/-- Assembly of `R` from scalar terms (see the module docstring). -/
theorem k52_assemble {e : Cn n} {s : ℝ} {ι : Type} [Fintype ι]
    (F : ℝ → Fin n → ι → 𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ))
    (h : ∀ l i, ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ T : L2Fn n →L[ℂ] L2Fn n,
      (∀ (W : L2Fn n) (φ : 𝓢(Cn n, ℂ)),
        (∫ x, (W : Cn n → ℂ) x * F δ l i φ x) = ∫ x, (T W : Cn n → ℂ) x * φ x) ∧
      ∀ z : L2Fn n, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint T) z‖ ^ 2) ≤
        ENNReal.ofReal C * tanNormSq e s z) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ R : L2Fn n →L[ℂ] L2Form n 1,
      (∀ (W : L2Fn n) (Ψ : Fin n → 𝓢(Cn n, ℂ)),
        (∫ x, (W : Cn n → ℂ) x * (∑ l, ∑ i, F δ l i (Ψ l)) x) =
          pair1 (R W) (fun k => ⇑(Ψ k))) ∧
      ∀ z : L2Form n 1, ENNReal.ofReal (‖(ContinuousLinearMap.adjoint R) z‖ ^ 2) ≤
        ENNReal.ofReal C * tanNormSqForm e s z := by
  classical
  choose C hC0 hT using h
  refine ⟨(Fintype.card (Fin n × ι) : ℝ) * ∑ p : Fin n × ι, C p.1 p.2,
    mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun p _ => hC0 p.1 p.2), fun δ hδ => ?_⟩
  choose T hTi hTii using fun l i => hT l i δ hδ
  set R : L2Fn n →L[ℂ] L2Form n 1 :=
    ∑ l, ContinuousLinearMap.adjoint (k2CoordCLM l) ∘L ∑ i, T l i with hRdef
  have hRcoord : ∀ (W : L2Fn n) (k : Fin n),
      (R W).ofLp (singleIdx k) = ∑ i, T k i W := by
    intro W k
    have : (R W).ofLp (singleIdx k) = k2CoordCLM k (R W) := rfl
    rw [this, hRdef, sum_apply, map_sum]
    simp only [ContinuousLinearMap.comp_apply, k52_coord_adjoint_coord]
    rw [Finset.sum_ite_eq Finset.univ k, ite_eq_left_iff.mpr (fun h => absurd (Finset.mem_univ k) h),
      sum_apply]
  have hRadj : ∀ z : L2Form n 1, ContinuousLinearMap.adjoint R z =
      ∑ p : Fin n × ι, ContinuousLinearMap.adjoint (T p.1 p.2) (z.ofLp (singleIdx p.1)) := by
    intro z
    rw [hRdef, map_sum, sum_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint, map_sum,
      ContinuousLinearMap.comp_apply, sum_apply]
    rfl
  refine ⟨R, fun W Ψ => ?_, fun z => ?_⟩
  · rw [k52_integral_mul_sum]
    simp only [pair1, hRcoord, k2d_integral_finsetSum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [k52_integral_mul_sum]
    exact Finset.sum_congr rfl fun i _ => hTi l i W (Ψ l)
  · rw [hRadj]
    set x : Fin n × ι → L2Fn n :=
      fun p => ContinuousLinearMap.adjoint (T p.1 p.2) (z.ofLp (singleIdx p.1)) with hx
    have hz : ∀ l : Fin n, tanNormSq e s (z.ofLp (singleIdx l)) ≤ tanNormSqForm e s z := by
      intro l
      rw [k2d_tanNormSqForm_one]
      exact Finset.single_le_sum (f := fun k => tanNormSq e s (z.ofLp (singleIdx k)))
        (fun _ _ => bot_le) (Finset.mem_univ l)
    calc ENNReal.ofReal (‖∑ p, x p‖ ^ 2)
        ≤ ENNReal.ofReal ((Fintype.card (Fin n × ι) : ℝ) * ∑ p, ‖x p‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal (k52_norm_sum_sq_le x)
      _ = (Fintype.card (Fin n × ι) : ℝ≥0∞) * ∑ p, ENNReal.ofReal (‖x p‖ ^ 2) := by
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
            ENNReal.ofReal_sum_of_nonneg (fun p _ => sq_nonneg _)]
      _ ≤ (Fintype.card (Fin n × ι) : ℝ≥0∞) *
            ∑ p : Fin n × ι, ENNReal.ofReal (C p.1 p.2) * tanNormSqForm e s z := by
          gcongr with p _
          exact (hTii p.1 p.2 _).trans (by gcongr; exact hz p.1)
      _ = ENNReal.ofReal ((Fintype.card (Fin n × ι) : ℝ) * ∑ p : Fin n × ι, C p.1 p.2) *
            tanNormSqForm e s z := by
          rw [← Finset.sum_mul, ← mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, ENNReal.ofReal_sum_of_nonneg (fun p _ => hC0 p.1 p.2)]

end CConvexGromov.Standard.KohnNirenberg
