import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Paper.S05.Prop_5_10
import CConvexGromov.Paper.S17.Thm_17_3
import CConvexGromov.Paper.S17.Cor_17_8

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 1, Theorem 1.1: Gromov hyperbolicity, finite type, and subellipticity

Paper reference: Section 1.1, Theorem 1.1 (`[thm:main]`).

Degree convention: the paper's form degrees `1 ≤ q ≤ n` correspond to `L2Form n (q + 1)` with
`q : ℕ` and `q < n` (in particular, degree `1` in the paper is `q = 0` here).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped ENNReal

/-- Implication `(i) ⇒ (ii)` of Theorem 1.1: on a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 2`) with
`C^∞` boundary, Gromov hyperbolicity of `(Ω, k_Ω)` implies finite D'Angelo one-type of `∂Ω`. -/
theorem thm_1_1_gromov_to_finiteType {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    IsGromovHyperbolicFor (kobayashiDist Ω) Ω → IsFiniteType Ω := by
  exact (prop_5_10 hn Ω hb hc hs).mp

/-- Implication `(ii) ⇒ (i)` of Theorem 1.1: on a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 2`) with
`C^∞` boundary, finite D'Angelo one-type of `∂Ω` implies Gromov hyperbolicity of `(Ω, k_Ω)`. -/
theorem thm_1_1_finiteType_to_gromov {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    IsFiniteType Ω → IsGromovHyperbolicFor (kobayashiDist Ω) Ω := by
  exact (prop_5_10 hn Ω hb hc hs).mpr

/-- Implication `(ii) ⇒ (iii)` of Theorem 1.1: on a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 2`)
with `C^∞` boundary, finite D'Angelo one-type of `∂Ω` implies a subelliptic estimate of some gain
`s > 0` in degree `1` (`q = 0`). -/
theorem thm_1_1_finiteType_to_subelliptic {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    IsFiniteType Ω → ∃ s : ℝ, 0 < s ∧ SubellipticEstimate Ω 0 s := by
  intro hf
  have hM_lt : maxType Ω < ⊤ := (cor_17_8_maxType hn Ω hb hc hs hf).2
  have hM_pos : 0 < (maxType Ω).toReal := maxType_toReal_pos (by omega) hb hc.1 hM_lt
  have hinv_pos : 0 < 1 / (maxType Ω).toReal := one_div_pos.mpr hM_pos
  refine ⟨(1 / (maxType Ω).toReal) / 2, half_pos hinv_pos, ?_⟩
  exact cor_17_8_subelliptic hn Ω hb hc hs hf 0 (by omega) ((1 / (maxType Ω).toReal) / 2)
    (half_pos hinv_pos) (half_lt_self hinv_pos)

/-- Implication `(iii) ⇒ (ii)` of Theorem 1.1: on a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 2`)
with `C^∞` boundary, a subelliptic estimate of some gain `s > 0` in degree `1` (`q = 0`) implies
finite D'Angelo one-type of `∂Ω`. -/
theorem thm_1_1_subelliptic_to_finiteType {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    (∃ s : ℝ, 0 < s ∧ SubellipticEstimate Ω 0 s) → IsFiniteType Ω := by
  rintro ⟨s, hs0, hsub⟩
  exact thm_17_3_finiteType hn Ω hb hc hs s hs0 hsub

/-- Implication `(i) ⇒ (iii)` of Theorem 1.1: on a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 2`)
with `C^∞` boundary, Gromov hyperbolicity of `(Ω, k_Ω)` implies a subelliptic estimate of some gain
`s > 0` in degree `1` (`q = 0`). -/
theorem thm_1_1_gromov_to_subelliptic {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    IsGromovHyperbolicFor (kobayashiDist Ω) Ω → ∃ s : ℝ, 0 < s ∧ SubellipticEstimate Ω 0 s := by
  intro hg
  exact thm_1_1_finiteType_to_subelliptic hn Ω hb hc hs
    (thm_1_1_gromov_to_finiteType hn Ω hb hc hs hg)

/-- Implication `(iii) ⇒ (i)` of Theorem 1.1: on a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 2`)
with `C^∞` boundary, a subelliptic estimate of some gain `s > 0` in degree `1` (`q = 0`) implies
Gromov hyperbolicity of `(Ω, k_Ω)`. -/
theorem thm_1_1_subelliptic_to_gromov {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    (∃ s : ℝ, 0 < s ∧ SubellipticEstimate Ω 0 s) → IsGromovHyperbolicFor (kobayashiDist Ω) Ω := by
  intro hsub
  exact thm_1_1_finiteType_to_gromov hn Ω hb hc hs
    (thm_1_1_subelliptic_to_finiteType hn Ω hb hc hs hsub)

/-- Quantitative gain part of Theorem 1.1: on a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 2`) with
`C^∞` boundary of finite D'Angelo one-type, the maximal type `M = maxType Ω` is finite and for
every degree `1 ≤ q + 1 ≤ n` (`q < n`), a subelliptic estimate of every gain
`0 < s < 1 / M` (`M = (maxType Ω).toReal`) holds in degree `q + 1`. -/
theorem thm_1_1_gains {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    IsFiniteType Ω → maxType Ω < ⊤ ∧
      ∀ q : ℕ, q < n → ∀ s : ℝ, 0 < s →
        s < 1 / (maxType Ω).toReal → SubellipticEstimate Ω q s := by
  intro hf
  exact ⟨(cor_17_8_maxType hn Ω hb hc hs hf).2,
    fun q hq s hs0 hsM => cor_17_8_subelliptic hn Ω hb hc hs hf q hq s hs0 hsM⟩

/-- [thm:main] **Theorem 1.1** (Gromov hyperbolicity, finite type, and subellipticity). Let
`Ω ⋐ ℂⁿ`, `n ≥ 2`, be a bounded `ℂ`-convex domain with `C^∞` boundary. The following three
conditions are pairwise equivalent:
1. `(Ω, k_Ω)` is Gromov hyperbolic (`IsGromovHyperbolicFor (kobayashiDist Ω) Ω`);
2. `∂Ω` is of finite D'Angelo one-type (`IsFiniteType Ω`);
3. a subelliptic estimate of some gain `s > 0` holds in degree `1` (`∃ s > 0, SubellipticEstimate Ω 0 s`).

If these conditions hold, then `maxType Ω < ⊤` and for every degree `1 ≤ q + 1 ≤ n` (`q < n`) a
subelliptic estimate of every gain `0 < s < 1 / M` holds in degree `q + 1`, where
`M = (maxType Ω).toReal`. -/
theorem thm_1_1 {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    (IsGromovHyperbolicFor (kobayashiDist Ω) Ω ↔ IsFiniteType Ω) ∧
    (IsFiniteType Ω ↔ ∃ s : ℝ, 0 < s ∧ SubellipticEstimate Ω 0 s) ∧
    (IsGromovHyperbolicFor (kobayashiDist Ω) Ω ↔
      ∃ s : ℝ, 0 < s ∧ SubellipticEstimate Ω 0 s) ∧
    (IsFiniteType Ω → maxType Ω < ⊤ ∧
      ∀ q : ℕ, q < n → ∀ s : ℝ, 0 < s →
        s < 1 / (maxType Ω).toReal → SubellipticEstimate Ω q s) := by
  exact ⟨⟨thm_1_1_gromov_to_finiteType hn Ω hb hc hs,
      thm_1_1_finiteType_to_gromov hn Ω hb hc hs⟩,
    ⟨thm_1_1_finiteType_to_subelliptic hn Ω hb hc hs,
      thm_1_1_subelliptic_to_finiteType hn Ω hb hc hs⟩,
    ⟨thm_1_1_gromov_to_subelliptic hn Ω hb hc hs,
      thm_1_1_subelliptic_to_gromov hn Ω hb hc hs⟩,
    thm_1_1_gains hn Ω hb hc hs⟩

end CConvexGromov.Paper
