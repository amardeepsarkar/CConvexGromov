import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Domains

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 18.20.1: a complex support at an interior point of a boundary disc contains the disc
direction
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped NNReal

/-- `[lem:R-support-disc]` **Lemma 18.20.1.** Let `p ∈ ∂Ω` carry a Lipschitz boundary chart with
inward direction `e`, and let `p + ζ • v ∈ ∂Ω` for all `‖ζ‖ < s`, where `s > 0`. If
`{ℓ = ℓ p}` is a complex support of `Ω`, then `ℓ v = 0`. -/
theorem lem_18_20_1 {n : ℕ} (Ω : Set (Cn n)) (r_chart : ℝ) (K : ℝ≥0) (p e v : Cn n)
    (ℓ : Cn n →L[ℂ] ℂ) (hp : p ∈ frontier Ω) (hchart : IsLipschitzBoundaryChart Ω p e r_chart K)
    (hsupp : IsComplexSupport Ω ℓ (ℓ p)) (s : ℝ) (hs : 0 < s)
    (hdisc : ∀ ζ : ℂ, ‖ζ‖ < s → p + ζ • v ∈ frontier Ω) : ℓ v = 0 := by
  have _ := hp
  by_contra hℓv
  obtain ⟨c, hc_def⟩ : ∃ c : ℝ, c = ‖ℓ e / ℓ v‖ := ⟨_, rfl⟩
  have hc0 : 0 ≤ c := by rw [hc_def]; exact norm_nonneg _
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = c * (1 + ‖v‖) + 1 := ⟨_, rfl⟩
  have hcv : 0 ≤ c * ‖v‖ := mul_nonneg hc0 (norm_nonneg v)
  have hM : 1 ≤ M := by rw [hM_def]; nlinarith
  have hm : 0 < min s r_chart := lt_min hs hchart.pos
  obtain ⟨t, ht_def⟩ : ∃ t : ℝ, t = min s r_chart / (2 * M) := ⟨_, rfl⟩
  have ht : 0 < t := by rw [ht_def]; positivity
  have htM : t * M = min s r_chart / 2 := by rw [ht_def]; field_simp
  have hA : 0 ≤ t * c := mul_nonneg ht.le hc0
  have hB : 0 ≤ t * c * ‖v‖ := mul_nonneg hA (norm_nonneg v)
  have hexp : t * M = t * c + t * c * ‖v‖ + t := by rw [hM_def]; ring
  have hms : min s r_chart ≤ s := min_le_left _ _
  have hmr : min s r_chart ≤ r_chart := min_le_right _ _
  obtain ⟨ζ, hζ_def⟩ : ∃ ζ : ℂ, ζ = -((t : ℂ) * (ℓ e / ℓ v)) := ⟨_, rfl⟩
  have hζ : ‖ζ‖ = t * c := by
    rw [hζ_def, norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le, hc_def]
  have hζs : ‖ζ‖ < s := by rw [hζ]; linarith
  have hx : p + ζ • v ∈ frontier Ω := hdisc ζ hζs
  have hdist : dist (p + ζ • v) p = t * c * ‖v‖ := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hζ]
  have hrec : IsLipschitzBoundaryChart Ω (p + ζ • v) e (r_chart - t * c * ‖v‖) K :=
    hchart.recenter (by linarith) (by rw [hdist]; linarith)
  have hmem : p + ζ • v + (t : ℂ) • e ∈ Ω :=
    (hrec.line_mem_iff hx (by rw [abs_of_pos ht]; linarith)).mpr ht
  apply hsupp.2.1 _ hmem
  have hζv : ζ * ℓ v = -((t : ℂ) * ℓ e) := by
    rw [hζ_def]
    field_simp
  simp only [map_add, map_smul, smul_eq_mul]
  rw [hζv]
  ring

end CConvexGromov.Paper
