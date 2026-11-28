import CConvexGromov.Standard.KohnNirenberg.K1Defs
import CConvexGromov.Standard.KohnNirenberg.K28Fixed

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# First-order commutators are bounded on L² for each fixed δ, node 18.27.28

Proof: as for conclusion (3) of node 18.27.17, with the fixed-`δ` symbol estimate
`|m_δ(ξ) - m_δ(ξ-ζ)| |⟨v,ξ⟩| ≤ 2 δ^{-1/2} (1+|ζ|)⁴ |v|` for `v ⊥ e` (`k28_symbol_sub_inner_le`):
`a = a₀ + a₁ + a₂`, `a₁`, `a₂` superpositions of characters (`k17_rep_inv`, `k17_rep_schwartz`), the
pairing bound `K28PairBound` for each character, through the superposition and along the sum, then
`k28_exists_deriv` (duality with truncations, monotone convergence, converse of node 18.27.9).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory FourierTransform

/-- `[lem:K-commutator-fixed]` For each fixed `δ > 0` and every tangential direction `v ⟂ e`, the
commutator `[Λ_δ, a] w` of an arbitrary `w ∈ L²` has a weak derivative along `v` in `L²`, with norm
at most `C_δ ‖v‖ ‖w‖`. The constant may depend on `δ` (node 17 has the bound uniform in `δ`, but only
for `w` of finite tangential norm). The restriction `v ⟂ e` is essential. -/
theorem lem_18_27_28 {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {a : Cn n → ℂ} (ha : IsTanCoeff e a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Cn n, inner ℝ v e = 0 → ∀ w : L2Fn n,
      ∃ G : L2Fn n, IsWeakDeriv v (tanCommutator e s δ a w) G ∧ ‖G‖ ≤ C * ‖v‖ * ‖w‖ := by
  obtain ⟨a₀, a₁, a₂, hsm, hinv, hR, hdec⟩ := ha
  obtain ⟨d, ι, c, hι, hc, hci, hrep⟩ := k17_rep_inv he hsm hinv hR
  obtain ⟨hci₂, hrep₂⟩ := k17_rep_schwartz a₂
  have hP₁ := k28_pairBound_superpos he hs0 hs1 hδ hι.measurable hc.aestronglyMeasurable hci
    hsm.continuous hrep
  have hP₂ := k28_pairBound_superpos (ι := id) he hs0 hs1 hδ measurable_id
    (𝓕 a₂).continuous.aestronglyMeasurable hci₂ a₂.continuous hrep₂
  have hM₁ := k17_norm_le_superpos hc.aestronglyMeasurable hci hrep
  have hM₂ := k17_norm_le_superpos (ι := id) (𝓕 a₂).continuous.aestronglyMeasurable hci₂ hrep₂
  have hP := k28_pairBound_add hsm.continuous hM₁ a₂.continuous hM₂ hdec hP₁ hP₂
  have h1 : 0 ≤ ∫ ζ, ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4 :=
    integral_nonneg fun ζ => by positivity
  have h2 : 0 ≤ ∫ ζ, ‖(𝓕 a₂ : SchwartzMap (Cn n) ℂ) ζ‖ * (1 + ‖id ζ‖) ^ 4 :=
    integral_nonneg fun ζ => by positivity
  have hD : 0 ≤ δ ^ (-(1 / 2 : ℝ)) := by positivity
  set C : ℝ := 4 * Real.pi * (∫ ζ, ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4) * δ ^ (-(1 / 2 : ℝ)) +
    4 * Real.pi * (∫ ζ, ‖(𝓕 a₂ : SchwartzMap (Cn n) ℂ) ζ‖ * (1 + ‖id ζ‖) ^ 4) *
      δ ^ (-(1 / 2 : ℝ)) with hC
  have hC0 : 0 ≤ C := by
    have hpi : (0 : ℝ) ≤ 4 * Real.pi := by positivity
    exact add_nonneg (mul_nonneg (mul_nonneg hpi h1) hD) (mul_nonneg (mul_nonneg hpi h2) hD)
  exact ⟨C, hC0, fun v hv w => k28_exists_deriv hC0 (hP v hv w)⟩

end CConvexGromov.Paper
