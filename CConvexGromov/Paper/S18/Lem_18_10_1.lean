import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

namespace CConvexGromov.Paper

open scoped ContDiff Topology
open MeasureTheory

universe u

/-- `[lem:R-param-integral]` If `G : E × ℝ → F` is of class `C^N` (`E` finite-dimensional, `F`
complete), then `z ↦ ∫ t in 0..1, G (z, t)` is of class `C^N`. -/
theorem lem_18_10_1 {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (N : ℕ) {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : E × ℝ → F) (hG : ContDiff ℝ N G) :
    ContDiff ℝ N (fun z : E => ∫ t in (0 : ℝ)..1, G (z, t)) := by
  induction N generalizing F with
  | zero =>
    have hc : Continuous G := hG.continuous
    rw [Nat.cast_zero, contDiff_zero]
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun z t => G (z, t))
      (hc.comp (continuous_fst.prodMk continuous_snd) : Continuous fun q : E × ℝ => G (q.1, q.2)) 0 1
  | succ N ih =>
    have hc : Continuous G := hG.continuous
    have hd : Differentiable ℝ G := hG.differentiable (by simp)
    set G' : E × ℝ → (E →L[ℝ] F) :=
      fun q => (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ E ℝ) with hG'
    have hG'c : ContDiff ℝ N G' :=
      (hG.fderiv_right (m := N) (by norm_cast)).clm_comp contDiff_const
    have hc' : Continuous G' := hG'c.continuous
    have key : ∀ z₀ : E, HasFDerivAt (fun z : E => ∫ t in (0 : ℝ)..1, G (z, t))
        (∫ t in (0 : ℝ)..1, G' (z₀, t)) z₀ := by
      intro z₀
      obtain ⟨C, hC⟩ := ((isCompact_closedBall z₀ 1).prod (isCompact_Icc (a := (0 : ℝ))
        (b := 1))).exists_bound_of_continuousOn hc'.continuousOn
      refine intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
        (F := fun z t => G (z, t)) (F' := fun z t => G' (z, t)) (bound := fun _ => C)
        (Metric.ball_mem_nhds z₀ one_pos) ?_ ?_ ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall fun z =>
          (hc.comp (Continuous.prodMk_right z)).aestronglyMeasurable
      · exact (hc.comp (Continuous.prodMk_right z₀)).intervalIntegrable _ _
      · exact (hc'.comp (Continuous.prodMk_right z₀)).aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun t ht z hz => hC (z, t) ⟨?_, ?_⟩
        · exact Metric.ball_subset_closedBall hz
        · rw [Set.uIoc_of_le zero_le_one] at ht
          exact Set.Ioc_subset_Icc_self ht
      · exact intervalIntegrable_const
      · refine Filter.Eventually.of_forall fun t _ z _ => ?_
        exact (hd (z, t)).hasFDerivAt.comp z (hasFDerivAt_prodMk_left z t)
    rw [Nat.cast_succ, contDiff_succ_iff_fderiv]
    refine ⟨fun z => (key z).differentiableAt, fun h => ?_, ?_⟩
    · exact absurd h (by simp)
    · have : fderiv ℝ (fun z : E => ∫ t in (0 : ℝ)..1, G (z, t)) =
          fun z => ∫ t in (0 : ℝ)..1, G' (z, t) := funext fun z => (key z).fderiv
      rw [this]
      exact ih G' hG'c

end CConvexGromov.Paper
