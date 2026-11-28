import CConvexGromov.Standard.Mkh.PartFWeak
import CConvexGromov.Paper.S18.Lem_18_23_8

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The defining identity of a weak derivative holds for `C¹` test functions with compact support.
Proof: mollify the test function (`lem_18_23_8`) and pass to the limit. -/
theorem HasWeakDeriv.integral_mul_fderiv_of_contDiff_one {w : E} {v g θ : E → ℂ}
    (h : HasWeakDeriv w v g) (hθ : ContDiff ℝ 1 θ) (hθc : HasCompactSupport θ) :
    ∫ y, v y * fderiv ℝ θ y w = -∫ y, g y * θ y := by
  have hθ2 : MemLp θ 2 volume :=
    memLp_two_of_continuous_hasCompactSupport hθ.continuous hθc
  have hD : MemLp (fun y => fderiv ℝ θ y w) 2 volume := memLp_fderiv_apply hθ hθc w
  have hwd : HasWeakDeriv w θ (fun y => fderiv ℝ θ y w) := hasWeakDeriv_of_contDiff hθ hθc w
  obtain ⟨A1, B1⟩ := lem_18_23_8 θ hθ2
  obtain ⟨A2, B2⟩ := lem_18_23_8 (fun y => fderiv ℝ θ y w) hD
  set c : ℝ := (eLpNorm v 2 volume).toReal + (eLpNorm g 2 volume).toReal with hc
  have hc0 : 0 ≤ c := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have key : ∀ ε : ℝ, 0 < ε →
      ‖(∫ y, v y * fderiv ℝ θ y w) + ∫ y, g y * θ y‖ ≤ c * ε := by
    intro ε hε
    obtain ⟨δ1, hδ1, H1⟩ := B1 ε hε
    obtain ⟨δ2, hδ2, H2⟩ := B2 ε hε
    have hr0 : 0 < min δ1 δ2 / 2 := by positivity
    let φ : ContDiffBump (0 : E) :=
      ⟨min δ1 δ2 / 2 / 2, min δ1 δ2 / 2, by positivity, by linarith⟩
    have hφr : φ.rOut = min δ1 δ2 / 2 := rfl
    have hφ1 : φ.rOut < δ1 := by
      rw [hφr]; have := min_le_left δ1 δ2; linarith
    have hφ2 : φ.rOut < δ2 := by
      rw [hφr]; have := min_le_right δ1 δ2; linarith
    obtain ⟨sm, ml, -, dcomm, supp⟩ := A1 φ
    obtain ⟨-, ml2, -, -, -⟩ := A2 φ
    have hcs : HasCompactSupport (mollify φ θ) := by
      refine HasCompactSupport.of_support_subset_isCompact
        (hθc.isCompact.cthickening :
          IsCompact (Metric.cthickening φ.rOut (tsupport θ))) ?_
      intro x hx
      by_contra hxn
      apply hx
      refine supp (tsupport θ) (ae_of_all _ fun y hy => ?_) x (fun y hy => ?_)
      · by_contra hne
        exact hy (subset_tsupport _ hne)
      · by_contra hlt
        exact hxn (Metric.mem_cthickening_of_dist_le x y _ _ hy (not_le.1 hlt).le)
    have hfd : ∀ x, fderiv ℝ (mollify φ θ) x w = mollify φ (fun y => fderiv ℝ θ y w) x :=
      dcomm w _ hwd
    have e := h.2.2 (mollify φ θ) sm hcs
    simp_rw [hfd] at e
    have E1 : (eLpNorm (θ - mollify φ θ) 2 volume).toReal ≤ ε := by
      rw [eLpNorm_sub_comm]; exact ENNReal.toReal_le_of_le_ofReal hε.le (H1 φ hφ1)
    have E2 : (eLpNorm ((fun y => fderiv ℝ θ y w) - mollify φ (fun y => fderiv ℝ θ y w)) 2
        volume).toReal ≤ ε := by
      rw [eLpNorm_sub_comm]; exact ENNReal.toReal_le_of_le_ofReal hε.le (H2 φ hφ2)
    have i1 : Integrable (fun y => v y * fderiv ℝ θ y w) volume := h.1.integrable_mul hD
    have i2 : Integrable (fun y => v y * mollify φ (fun y => fderiv ℝ θ y w) y) volume :=
      h.1.integrable_mul ml2
    have i3 : Integrable (fun y => g y * θ y) volume := h.2.1.integrable_mul hθ2
    have i4 : Integrable (fun y => g y * mollify φ θ y) volume := h.2.1.integrable_mul ml
    have d1 : (∫ y, v y * fderiv ℝ θ y w) - ∫ y, v y * mollify φ (fun y => fderiv ℝ θ y w) y =
        ∫ y, v y * ((fun y => fderiv ℝ θ y w) - mollify φ (fun y => fderiv ℝ θ y w)) y := by
      rw [← integral_sub i1 i2]; congr 1; funext y; simp only [Pi.sub_apply]; ring
    have d2 : (∫ y, g y * θ y) - ∫ y, g y * mollify φ θ y =
        ∫ y, g y * (θ - mollify φ θ) y := by
      rw [← integral_sub i3 i4]; congr 1; funext y; simp only [Pi.sub_apply]; ring
    have dec : (∫ y, v y * fderiv ℝ θ y w) + ∫ y, g y * θ y =
        (∫ y, v y * ((fun y => fderiv ℝ θ y w) - mollify φ (fun y => fderiv ℝ θ y w)) y) +
          ∫ y, g y * (θ - mollify φ θ) y := by
      rw [← d1, ← d2, e]; ring
    rw [dec]
    refine (norm_add_le _ _).trans ?_
    have b1 := norm_integral_mul_le_eLpNorm h.1 (hD.sub ml2)
    have b2 := norm_integral_mul_le_eLpNorm h.2.1 (hθ2.sub ml)
    have b1' := b1.trans (mul_le_mul_of_nonneg_left E2 ENNReal.toReal_nonneg)
    have b2' := b2.trans (mul_le_mul_of_nonneg_left E1 ENNReal.toReal_nonneg)
    rw [hc, add_mul]
    exact add_le_add b1' b2'
  have hzero : ‖(∫ y, v y * fderiv ℝ θ y w) + ∫ y, g y * θ y‖ ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    refine (key (ε / (c + 1)) (by positivity)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    nlinarith
  exact eq_neg_of_add_eq_zero_left (norm_le_zero_iff.1 hzero)

/-- `[lem:R-weak-deriv]` Weak derivatives in `L²`. (i) uniqueness and linearity in `v` and `w`;
(ii) existence from a bound (Riesz); (iii) closedness under `L²` limits with bounded derivatives;
(iv) product rule with a smooth bounded function with bounded derivative, and conjugation;
(v) the defining identity holds for `C¹` test functions. -/
theorem lem_18_23_23 (w : E) :
    (∀ v g g' : E → ℂ, HasWeakDeriv w v g → HasWeakDeriv w v g' → g =ᵐ[volume] g') ∧
    (∀ (v₁ v₂ g₁ g₂ : E → ℂ) (c₁ c₂ : ℂ), HasWeakDeriv w v₁ g₁ → HasWeakDeriv w v₂ g₂ →
      HasWeakDeriv w (fun y => c₁ * v₁ y + c₂ * v₂ y) (fun y => c₁ * g₁ y + c₂ * g₂ y)) ∧
    (∀ (w' : E) (v g g' : E → ℂ) (c c' : ℝ), HasWeakDeriv w v g → HasWeakDeriv w' v g' →
      HasWeakDeriv (c • w + c' • w') v (fun y => (c : ℂ) * g y + (c' : ℂ) * g' y)) ∧
    (∀ (v : E → ℂ) (C : ℝ), MemLp v 2 volume →
      (∀ θ : E → ℂ, ContDiff ℝ ∞ θ → HasCompactSupport θ →
        ‖∫ y, v y * fderiv ℝ θ y w‖ ≤ C * (eLpNorm θ 2 volume).toReal) →
      ∃ g : E → ℂ, HasWeakDeriv w v g ∧ eLpNorm g 2 volume ≤ ENNReal.ofReal C) ∧
    (∀ (v : E → ℂ) (vm gm : ℕ → E → ℂ) (C : ℝ), MemLp v 2 volume →
      (∀ m, HasWeakDeriv w (vm m) (gm m)) →
      (∀ m, eLpNorm (gm m) 2 volume ≤ ENNReal.ofReal C) →
      Tendsto (fun m => eLpNorm (vm m - v) 2 volume) atTop (𝓝 0) →
      ∃ g : E → ℂ, HasWeakDeriv w v g ∧ eLpNorm g 2 volume ≤ ENNReal.ofReal C) ∧
    (∀ (a v g : E → ℂ) (Ma : ℝ), ContDiff ℝ ∞ a → (∀ y, ‖a y‖ ≤ Ma) →
      (∀ y, ‖fderiv ℝ a y‖ ≤ Ma) → HasWeakDeriv w v g →
      HasWeakDeriv w (fun y => a y * v y) (fun y => a y * g y + fderiv ℝ a y w * v y)) ∧
    (∀ v g : E → ℂ, HasWeakDeriv w v g →
      HasWeakDeriv w (fun y => star (v y)) (fun y => star (g y))) ∧
    (∀ v g θ : E → ℂ, HasWeakDeriv w v g → ContDiff ℝ 1 θ → HasCompactSupport θ →
      ∫ y, v y * fderiv ℝ θ y w = -∫ y, g y * θ y) := by
  refine ⟨fun v g g' h h' => h.ae_unique h',
    fun v₁ v₂ g₁ g₂ c₁ c₂ h₁ h₂ => (h₁.const_mul c₁).add (h₂.const_mul c₂),
    fun w' v g g' c c' h h' => (h.smul_dir c).add_dir (h'.smul_dir c'),
    fun v C hv hC => hasWeakDeriv_of_bound hv C hC,
    fun v vm gm C hv h hb ht => hasWeakDeriv_of_tendsto C hv h hb ht,
    fun a v g Ma ha ha0 ha1 h => HasWeakDeriv.mul_left ha ha0 ha1 h,
    fun v g h => h.star,
    fun v g θ h hθ hθc => HasWeakDeriv.integral_mul_fderiv_of_contDiff_one h hθ hθc⟩

end CConvexGromov.Paper
