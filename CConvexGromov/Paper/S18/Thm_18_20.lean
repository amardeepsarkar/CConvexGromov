import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Paper.S18.Lem_18_20_2
import CConvexGromov.Paper.S18.Lem_18_20_3

/-!
# Proof of `CConvexGromov.Cited.bgnt_noAffineDisc`

Self-contained proof of `CConvexGromov.Cited.bgnt_noAffineDisc`.
-/

namespace CConvexGromov.Paper

open CConvexGromov

/-- [cite:bgnt-discs] Bracci–Gaussier–Nikolov–Thomas (2024, Prop. 4.2), Result 5.1: a
bounded ℂ-convex domain with Lipschitz boundary whose Kobayashi distance is Gromov
hyperbolic has no nontrivial affine complex disc in its boundary. -/
theorem thm_18_20 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hL : HasLipschitzBoundary Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω) : HasNoAffineDiscInBoundary Ω := by
  intro a v hv hdisc
  obtain ⟨r_chart, K, hr_chart, hunif⟩ := hL.exists_uniform_chart hb
  obtain ⟨θ, r₀, ρ₂, hθ_pos, hθ_lt_one, hr₀_pos, hρ₂_pos, hstep⟩ :=
    lem_18_20_3 Ω hb hc hL hG r_chart K hr_chart
  obtain ⟨p, e, ℓ, w, hframe, s, r₁, hs_pos, hr₁_pos, hR⟩ :=
    lem_18_20_2 Ω hb hc r_chart K hr_chart hunif a v hv hdisc ρ₂ hρ₂_pos
  set r : ℝ := min r₀ (r₁ / 2) with hr_def
  have hr_pos : 0 < r := lt_min hr₀_pos (half_pos hr₁_pos)
  have hr_le_r₀ : r ≤ r₀ := min_le_left _ _
  have hr_lt_r₁ : r < r₁ := (min_le_right _ _).trans_lt (half_lt_self hr₁_pos)
  have hpow_pos : ∀ k : ℕ, 0 < θ ^ k * r := fun k => mul_pos (pow_pos hθ_pos k) hr_pos
  have hpow_le : ∀ k : ℕ, θ ^ k * r ≤ r := fun k =>
    mul_le_of_le_one_left hr_pos.le (pow_le_one₀ hθ_pos.le hθ_lt_one.le)
  have h1θ_nonneg : 0 ≤ 1 - θ := by linarith
  have key : ∀ k : ℕ, dirRadius Ω (p + ((θ ^ k * r : ℝ) : ℂ) • e) w ≤
      (1 - θ) ^ k * dirRadius Ω (p + (r : ℂ) • e) w := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep_k := hstep p e ℓ w hframe (θ ^ k * r) (hpow_pos k) ((hpow_le k).trans hr_le_r₀)
        (hR _ (hpow_pos k) ((hpow_le k).trans_lt hr_lt_r₁)).2
      have heq : θ ^ (k + 1) * r = θ * (θ ^ k * r) := by ring
      rw [heq]
      calc dirRadius Ω (p + ((θ * (θ ^ k * r) : ℝ) : ℂ) • e) w
          ≤ (1 - θ) * dirRadius Ω (p + ((θ ^ k * r : ℝ) : ℂ) • e) w := hstep_k
        _ ≤ (1 - θ) * ((1 - θ) ^ k * dirRadius Ω (p + (r : ℂ) • e) w) :=
            mul_le_mul_of_nonneg_left ih h1θ_nonneg
        _ = (1 - θ) ^ (k + 1) * dirRadius Ω (p + (r : ℂ) • e) w := by ring
  set R₀ : ℝ := dirRadius Ω (p + (r : ℂ) • e) w with hR₀_def
  have hR₀_nonneg : 0 ≤ R₀ := dirRadius_nonneg _ _ _
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (div_pos hs_pos (by linarith : 0 < R₀ + 1))
    (by linarith : 1 - θ < 1)
  have hlow : s ≤ (1 - θ) ^ k * R₀ :=
    ((hR _ (hpow_pos k) ((hpow_le k).trans_lt hr_lt_r₁)).1).trans (key k)
  have hup : (1 - θ) ^ k * R₀ < s := by
    have h1 : (1 - θ) ^ k * (R₀ + 1) < s := by
      rwa [lt_div_iff₀ (by linarith : 0 < R₀ + 1)] at hk
    have h2 : 0 ≤ (1 - θ) ^ k := pow_nonneg h1θ_nonneg k
    nlinarith
  linarith

end CConvexGromov.Paper
