import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Short curves between nearby points of a uniformly locally Lipschitz path-connected set

General helpers for the Wang–Zimmer expanding collar theorem: a curve along which the gauge is bounded has
finite length, and nearby points of `M` are joined by a curve of gauge length `≤ A K ‖p - q‖`.
-/

namespace CConvexGromov.Standard.WzCollar

open CConvexGromov Set
open scoped ENNReal NNReal

/-- A curve along which the gauge is bounded by `B` has length at most `B`. -/
theorem gaugeLength_le_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → ℝ} {σ : ℝ → E} {B : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, F (σ u) (deriv σ u) ≤ B) :
    gaugeLength F σ ≤ ENNReal.ofReal B := by
  unfold gaugeLength
  calc ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (F (σ t) (deriv σ t))
      ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal B :=
        MeasureTheory.lintegral_mono_ae ((MeasureTheory.ae_restrict_iff' measurableSet_Icc).mpr
          (Filter.Eventually.of_forall fun u hu => ENNReal.ofReal_le_ofReal (h u hu)))
    _ = ENNReal.ofReal B := by simp [Real.volume_Icc]

/-- A curve along which the gauge is bounded has finite length. -/
theorem gaugeLength_ne_top_of_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → E → ℝ} {σ : ℝ → E} {B : ℝ}
    (h : ∀ u ∈ Icc (0 : ℝ) 1, F (σ u) (deriv σ u) ≤ B) : gaugeLength F σ ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.ofReal_ne_top (gaugeLength_le_of_le h)

/-- In a uniformly locally Lipschitz path-connected set, nearby points are joined by an admissible
curve whose length for a gauge `G ≤ A ‖·‖` is at most `A K ‖p - q‖`. -/
theorem exists_short_curve {n : ℕ} {M : Set (Cn n)} {G : Cn n → Cn n → ℝ} {δ K A : ℝ}
    (hA : 0 ≤ A) (hK : 0 ≤ K)
    (hlip : ∀ p ∈ M, ∀ q ∈ M, ‖p - q‖ < δ →
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖σ s - σ t‖ ≤ K * ‖p - q‖ * |s - t|)
    (hG : ∀ p ∈ M, ∀ v : Cn n, G p v ≤ A * ‖v‖)
    {p q : Cn n} (hp : p ∈ M) (hq : q ∈ M) (hpq : ‖p - q‖ < δ) :
    ∃ β : ℝ → Cn n, IsAdmissibleCurve M p q β ∧
      gaugeLength G β ≤ ENNReal.ofReal (A * (K * ‖p - q‖)) := by
  obtain ⟨α, ⟨-, h0, h1, hmem⟩, hl⟩ := hlip p hp q hq hpq
  have hL0 : 0 ≤ K * ‖p - q‖ := mul_nonneg hK (norm_nonneg _)
  have hβ : LipschitzWith ⟨K * ‖p - q‖, hL0⟩ (fun u => α (clampUnit u)) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have h2 := hl _ (clampUnit_mem_Icc a) _ (clampUnit_mem_Icc b)
    have h3 := lipschitzWith_clampUnit.dist_le_mul a b
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq] at h3
    rw [dist_eq_norm, Real.dist_eq]
    exact h2.trans (mul_le_mul_of_nonneg_left h3 hL0)
  refine ⟨_, ⟨⟨_, hβ⟩, ?_, ?_, fun u _ => hmem _ (clampUnit_mem_Icc u)⟩, ?_⟩
  · show α (clampUnit 0) = p
    rw [clampUnit_eq_self ⟨le_rfl, zero_le_one⟩, h0]
  · show α (clampUnit 1) = q
    rw [clampUnit_eq_self ⟨zero_le_one, le_rfl⟩, h1]
  · refine gaugeLength_le_of_le fun u _ => ?_
    exact (hG _ (hmem _ (clampUnit_mem_Icc u)) _).trans
      (mul_le_mul_of_nonneg_left (norm_deriv_le_of_lipschitz hβ u) hA)

end CConvexGromov.Standard.WzCollar

