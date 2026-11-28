import CConvexGromov.Standard.KohnNirenberg.K1Defs
import CConvexGromov.Standard.KohnNirenberg.K12Mul

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Multiplication by a smooth bounded function on `H^s`, `0 ≤ s ≤ 1`, node 18.27.12

Proof: the mean value theorem makes `a` `L`-Lipschitz; then `s = 0` is `‖af‖ ≤ M‖f‖`,
`0 < s < 1` goes through the Gagliardo seminorm (`Cited.gagliardo_equiv`), and `s = 1` through
difference quotients on the Fourier side (helpers in `Standard/KohnNirenberg/K12Mul.lean`).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal ContDiff

/-- `[lem:K-mul-Hs]` Multiplication by a smooth function `a` that is bounded (`|a| ≤ M`) with
bounded derivative (`‖da‖ ≤ L`) is bounded on `H^s(ℝ²ⁿ)` for `0 ≤ s ≤ 1`:
`‖a f‖²_{H^s} ≤ C ‖f‖²_{H^s}` for every `f ∈ L²` (both sides may be `∞`). -/
theorem lem_18_27_12 {n : ℕ} (hn : 1 ≤ n) {a : Cn n → ℂ} (ha : ContDiff ℝ ∞ a) {M L : ℝ}
    (hM : ∀ x, ‖a x‖ ≤ M) (hL : ∀ x, ‖fderiv ℝ a x‖ ≤ L) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : L2Fn n,
      sobolevNormSqFn s 0 (mulFn a f) ≤ ENNReal.ofReal C * sobolevNormSqFn s 0 f := by
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hac : Continuous a := ha.continuous
  have hdiff : Differentiable ℝ a := ha.differentiable (by simp)
  have hLip : ∀ x y, ‖a y - a x‖ ≤ L * ‖y - x‖ := fun x y =>
    convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun z _ => hdiff z) (fun z _ => hL z)
      (Set.mem_univ x) (Set.mem_univ y)
  rcases hs0.eq_or_lt with h0 | h0
  · subst h0
    exact K12.sobolev_mulFn_le_zero hac hM
  rcases hs1.eq_or_lt with h1 | h1
  · subst h1
    exact K12.sobolev_mulFn_le_one hac hM hL0 hLip
  · exact K12.sobolev_mulFn_le_of_lt_one hn hac hM hL0 hLip ⟨h0, h1⟩

end CConvexGromov.Paper
