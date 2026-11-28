import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Spectral
import CConvexGromov.Paper.S01.Thm_1_5
import CConvexGromov.Paper.S01.Thm_1_6

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 17, Corollary 17.7: Lipschitz Gromov hyperbolic domains

Paper reference: Section 17, Corollary 17.7 (`[cor:lipschitz-subelliptic]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov

/-- Universal form of Corollary 17.7 for any directional power-bound exponent `α ∈ (0, 1/2)`:
if `Ω ⋐ ℂⁿ` (`n ≥ 2`) is `ℂ`-convex and satisfies `r_Ω(z; v) ≤ C₀ δ_Ω(z)^α` on `Ω`, then in every
degree `1 ≤ q + 1 ≤ n`, zero-extension estimates of order `(α, -b)` hold for all `b > 1/2`,
subelliptic estimates hold for every gain `0 < s < α`, and `N_{q+1} ∈ 𝔖_p` for every `p > n / α`. -/
theorem cor_17_7_of_dirPower {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (α C₀ : ℝ) (hα0 : 0 < α) (hα1 : α < 1 / 2) (hC₀ : 0 < C₀)
    (hr : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C₀ * bdist Ω z ^ α)
    (q : ℕ) (hq : q < n) :
    (∀ b : ℝ, 1 / 2 < b → ∃ C : ℝ, 0 < C ∧ ZeroExtensionEstimate Ω q α b C) ∧
    (∀ s : ℝ, 0 < s → s < α → SubellipticEstimate Ω q s) ∧
    (∀ p : ℝ, (n : ℝ) / α < p → InSchattenClass p (dbarNeumannOp Ω q)) := by
  let _ := hα1
  have hm : 0 < 1 / α := one_div_pos.mpr hα0
  have hinv : 1 / (1 / α) = α := one_div_one_div α
  have hnm : (n : ℝ) * (1 / α) = (n : ℝ) / α := mul_one_div (n : ℝ) α
  have hdir : DirPowerBound (1 / α) Ω := by
    refine ⟨C₀, 1, hC₀, zero_lt_one, fun z hz _ v hv => ?_⟩
    rw [hinv]
    exact hr z hz v hv
  have hmcc : IsMCConvex (1 / α) Ω := ⟨hm, hb, hc, hdir⟩
  obtain ⟨hsub, hsch⟩ := thm_1_5_3 hn Ω (1 / α) hmcc
  refine ⟨?_, ?_, ?_⟩
  · intro b hb_half
    obtain ⟨C_b, hC_b_pos, hC_b⟩ := thm_1_5_1 hn Ω (1 / α) hmcc b hb_half
    refine ⟨C_b, hC_b_pos, ?_⟩
    have hze := hC_b q hq
    rwa [hinv] at hze
  · intro s hs0 hsα
    apply hsub q hq s hs0
    rwa [hinv]
  · intro p hp
    apply hsch q hq p
    rwa [hnm]

/-- [cor:lipschitz-subelliptic] **Corollary 17.7** (Lipschitz Gromov hyperbolic domains). Let
`Ω ⋐ ℂⁿ`, `n ≥ 2`, be a bounded `ℂ`-convex domain with Lipschitz boundary whose Kobayashi distance
`(Ω, k_Ω)` is Gromov hyperbolic. Then there exists an exponent `α ∈ (0, 1/2)` satisfying the
directional radius power bound `r_Ω(z; v) ≤ C₀ δ_Ω(z)^α` of Theorem 1.6 such that for every
degree `1 ≤ q + 1 ≤ n`:
1. for every `b > 1/2` there exists `C_b > 0` with `‖E₀ u‖²_{H^{α,-b}(ℝ²ⁿ)} ≤ C_b Q_Ω(u)` on
 `𝒱_{q+1}(Ω)`;
2. for every `0 < s < α`, a subelliptic estimate of gain `s` holds in degree `q + 1`; and
3. `N_{q+1} ∈ 𝔖_p` for every `p > n / α`. -/
theorem cor_17_7 {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hL : HasLipschitzBoundary Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω) :
    ∃ α : ℝ, 0 < α ∧ α < 1 / 2 ∧
      (∃ C₀ : ℝ, 0 < C₀ ∧ ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C₀ * bdist Ω z ^ α) ∧
      ∀ q : ℕ, q < n →
        (∀ b : ℝ, 1 / 2 < b → ∃ C : ℝ, 0 < C ∧ ZeroExtensionEstimate Ω q α b C) ∧
        (∀ s : ℝ, 0 < s → s < α → SubellipticEstimate Ω q s) ∧
        (∀ p : ℝ, (n : ℝ) / α < p → InSchattenClass p (dbarNeumannOp Ω q)) := by
  obtain ⟨C₀, α, hC₀, hα0, hα1, hr⟩ := thm_1_6_1 Ω hb hc hL hG
  exact ⟨α, hα0, hα1, ⟨C₀, hC₀, hr⟩, fun q hq =>
    cor_17_7_of_dirPower hn Ω hb hc α C₀ hα0 hα1 hC₀ hr q hq⟩

end CConvexGromov.Paper
