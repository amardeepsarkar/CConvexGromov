import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.Spectral
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Paper.S01.Thm_1_5
import CConvexGromov.Paper.S06.Cor_6_14

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 17, Corollary 17.8: Quantitative gains at finite type

Paper reference: Section 17, Corollary 17.8 (`[cor:finite-gains]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped ENNReal

private lemma isMCConvex_maxType {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω) :
    IsMCConvex (maxType Ω).toReal Ω := by
  obtain ⟨_, hM_lt, _, hdpb⟩ := cor_6_14_type_and_power hn Ω hb hc hs hf
  have hM_pos : 0 < (maxType Ω).toReal := maxType_toReal_pos (by omega) hb hc.isDomain hM_lt
  exact ⟨hM_pos, hb, hc, hdpb⟩

/-- Part 1 of Corollary 17.8: on a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 2`) with `C^∞`
boundary and finite D'Angelo one-type, the maximal D'Angelo one-type coincides with the maximal
affine line contact order and is finite (`maxType Ω = maxLineType Ω` and `maxType Ω < ⊤`). -/
theorem cor_17_8_maxType {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω) :
    maxType Ω = maxLineType Ω ∧ maxType Ω < ⊤ := by
  obtain ⟨_, hM_lt, hM_eq, _⟩ := cor_6_14_type_and_power hn Ω hb hc hs hf
  exact ⟨hM_eq, hM_lt⟩

/-- Directional radius power bound proved in Corollary 17.8 (and cited in §1.2): under the
hypotheses of Corollary 17.8, `r_Ω(z; v) ≤ C₀ δ_Ω(z)^{1/M}` on `Ω`, where `M = (maxType Ω).toReal`. -/
theorem cor_17_8_dirRadius {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω) :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 →
        dirRadius Ω z v ≤ C₀ * bdist Ω z ^ (1 / (maxType Ω).toReal) := by
  have hMC := isMCConvex_maxType hn hb hc hs hf
  exact (dirPowerBound_iff_global hb hMC.pos).mp hMC.dirPowerBound

/-- Part 2 of Corollary 17.8 (first inequality of `(17.9)`): logarithmic endpoint zero-extension
estimate `‖E₀ u‖²_{H^{1/M,-b}(ℝ²ⁿ)} ≤ C_b Q_Ω(u)` on `𝒱_{q+1}(Ω)` for every `q < n` and `b > 1/2`. -/
theorem cor_17_8_zeroExtension {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω)
    (q : ℕ) (hq : q < n) (b : ℝ) (hb_half : 1 / 2 < b) :
    ∃ C : ℝ, 0 < C ∧ ZeroExtensionEstimate Ω q (1 / (maxType Ω).toReal) b C := by
  obtain ⟨C, hC, hze⟩ := thm_1_5_1 hn Ω (maxType Ω).toReal
    (isMCConvex_maxType hn hb hc hs hf) b hb_half
  exact ⟨C, hC, hze q hq⟩

/-- Part 3 of Corollary 17.8 (second inequality of `(17.9)`): coercive restriction-Sobolev estimate
`‖u‖²_{H^s(Ω)} ≤ C_s Q_Ω(u)` on `𝒱_{q+1}(Ω)` for every `q < n` and `0 < s < 1 / M`. -/
theorem cor_17_8_restrSobolev {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω)
    (q : ℕ) (hq : q < n) (s : ℝ) (hs0 : 0 < s) (hsM : s < 1 / (maxType Ω).toReal) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : L2Form n (q + 1), InV Ω u →
      restrSobolevNormSq Ω s u ≤ ENNReal.ofReal (C * Qform Ω u) := by
  have _ := hs0
  obtain ⟨C₁, hC₁, hze⟩ := cor_17_8_zeroExtension hn Ω hb hc hs hf q hq 1 (by norm_num)
  obtain ⟨M_sob, hM_sob, hsob⟩ := exists_restrSobolevNormSq_le_sobolevNormSq_of_lt hsM 1
  refine ⟨M_sob * C₁, mul_pos hM_sob hC₁, fun u hu => ?_⟩
  calc restrSobolevNormSq Ω s u
      ≤ ENNReal.ofReal M_sob * sobolevNormSq (1 / (maxType Ω).toReal) 1 u := hsob Ω u
    _ ≤ ENNReal.ofReal M_sob * ENNReal.ofReal (C₁ * Qform Ω u) := by
        gcongr
        exact hze u hu
    _ = ENNReal.ofReal ((M_sob * C₁) * Qform Ω u) := by
        rw [← ENNReal.ofReal_mul hM_sob.le]
        congr 1
        ring

/-- Subelliptic-estimate projection of Corollary 17.8 (used directly in the proof of Theorem 1.1):
for every `q < n` and `0 < s < 1 / M`, `SubellipticEstimate Ω q s` holds. -/
theorem cor_17_8_subelliptic {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω)
    (q : ℕ) (hq : q < n) (s : ℝ) (hs0 : 0 < s) (hsM : s < 1 / (maxType Ω).toReal) :
    SubellipticEstimate Ω q s := by
  exact (thm_1_5_3 hn Ω (maxType Ω).toReal (isMCConvex_maxType hn hb hc hs hf)).1 q hq s hs0 hsM

/-- Part 4 of Corollary 17.8: Schatten class membership `N_{q+1} ∈ 𝔖_p` for every `q < n` and
`p > n * M`, where `M = (maxType Ω).toReal`. -/
theorem cor_17_8_schatten {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω)
    (q : ℕ) (hq : q < n) (p : ℝ) (hp : (n : ℝ) * (maxType Ω).toReal < p) :
    InSchattenClass p (dbarNeumannOp Ω q) := by
  exact (thm_1_5_3 hn Ω (maxType Ω).toReal (isMCConvex_maxType hn hb hc hs hf)).2 q hq p hp

/-- [cor:finite-gains] **Corollary 17.8** (Quantitative gains at finite type). Let `Ω ⋐ ℂⁿ`,
`n ≥ 2`, be a bounded `ℂ`-convex domain with `C^∞` boundary and finite D'Angelo one-type. Then
`M = maxType Ω = maxLineType Ω < ⊤`, and with `M_ℝ = (maxType Ω).toReal`, for every degree
`1 ≤ q + 1 ≤ n`:
1. for every `b > 1/2`, there exists `C_b > 0` such that
 `‖E₀ u‖²_{H^{1/M_ℝ,-b}(ℝ²ⁿ)} ≤ C_b Q_Ω(u)` for all `u ∈ 𝒱_{q+1}(Ω)`;
2. for every `0 < s < 1 / M_ℝ`, there exists `C_s > 0` such that
 `‖u‖²_{H^s(Ω)} ≤ C_s Q_Ω(u)` for all `u ∈ 𝒱_{q+1}(Ω)`; and
3. for every `p > n * M_ℝ`, `N_{q+1} ∈ 𝔖_p`. -/
theorem cor_17_8 {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω) :
    maxType Ω = maxLineType Ω ∧ maxType Ω < ⊤ ∧
    ∀ q : ℕ, q < n →
      (∀ b : ℝ, 1 / 2 < b → ∃ C : ℝ, 0 < C ∧
        ZeroExtensionEstimate Ω q (1 / (maxType Ω).toReal) b C) ∧
      (∀ s : ℝ, 0 < s → s < 1 / (maxType Ω).toReal → ∃ C : ℝ, 0 < C ∧
        ∀ u : L2Form n (q + 1), InV Ω u →
          restrSobolevNormSq Ω s u ≤ ENNReal.ofReal (C * Qform Ω u)) ∧
      (∀ p : ℝ, (n : ℝ) * (maxType Ω).toReal < p →
        InSchattenClass p (dbarNeumannOp Ω q)) := by
  obtain ⟨hM_eq, hM_lt⟩ := cor_17_8_maxType hn Ω hb hc hs hf
  refine ⟨hM_eq, hM_lt, fun q hq => ⟨?_, ?_, ?_⟩⟩
  · exact fun b hb_half => cor_17_8_zeroExtension hn Ω hb hc hs hf q hq b hb_half
  · exact fun s hs0 hsM => cor_17_8_restrSobolev hn Ω hb hc hs hf q hq s hs0 hsM
  · exact fun p hp => cor_17_8_schatten hn Ω hb hc hs hf q hq p hp

end CConvexGromov.Paper
