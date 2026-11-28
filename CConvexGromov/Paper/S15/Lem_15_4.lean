import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Cited.NpzBergmanKernel
import CConvexGromov.Cited.NpzBergmanMetric
import CConvexGromov.Cited.BergmanReproducing
import CConvexGromov.Foundations.API.Bergman
import CConvexGromov.Foundations.Bergman
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S02.Lem_2_1

/-!
# Lemma 15.4: Self-Bounded Gradient of `log K_D`

Paper, §15.2, Lemma 15.4 (`[lem:sbg]`): every bounded `ℂ`-convex domain `D ⋐ ℂⁿ` satisfies the
self-bounded gradient inequality `(15.2)` `|∂ log K_D(z)(v)|² ≤ A β_D(z; v)²` (`z ∈ D`,
`v ∈ ℂⁿ`) with a dimensional constant `A > 0` depending only on `n` (together with smoothness of
`log K_D` and identification of its Levi form with `β_D(z; v)²`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Paper

open scoped ContDiff

/-- [lem:sbg] **Lemma 15.4** (self-bounded gradient). There exists a constant `A > 0` depending
only on `n` such that for every bounded `ℂ`-convex domain `D ⋐ ℂⁿ`, `log K_D` is smooth on `D`,
its Levi form equals `β_D(z; v)²`, and `‖dFormReal (log K_D) z v‖² ≤ A β_D(z; v)²` for all
`z ∈ D` and `v ∈ ℂⁿ` (`(15.2)`). -/
theorem lem_15_4 (n : ℕ) :
    ∃ A : ℝ, 0 < A ∧
      ∀ (D : Set (Cn n)), Bornology.IsBounded D → IsCConvex D →
        ContDiffOn ℝ ∞ (fun z => Real.log (bergmanKernelDiag D z)) D ∧
        (∀ z ∈ D, ∀ v : Cn n,
          leviFormVec (fun w => Real.log (bergmanKernelDiag D w)) z v =
            bergmanMetricSq D z v) ∧
        (∀ z ∈ D, ∀ v : Cn n,
          ‖dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v‖ ^ 2 ≤
            A * bergmanMetricSq D z v) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨1, zero_lt_one, fun D hb hc => zimmer_sbg_holds_at_n_zero 1 zero_lt_one D hb hc⟩
  · obtain ⟨a_n, ha_n, hK_npz⟩ := Cited.npz_bergmanKernel_lower n hn
    obtain ⟨c_n, _, hc_n, _, hβ_npz⟩ := Cited.npz_bergmanMetric_equiv n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    refine ⟨((4 * (n : ℝ) *
        (Real.sqrt ((4 * (n : ℝ)) ^ (2 * n) / (Real.pi ^ n * a_n)) + 1)) / c_n) ^ 2,
      by positivity, ?_⟩
    intro D hb hc
    have hD : IsOpen D := hc.1.1
    obtain ⟨hsmooth, _, hlevi, hreprod⟩ := Cited.bergmanKernel_reproducing D hD hb
    have hsupp : HasComplexSupports D := Cited.cconvex_hasComplexSupports D hb hc
    obtain ⟨_, hsub, hhom, _, _⟩ := lem_2_1 D hb hc.1 hsupp
    refine ⟨hsmooth, hlevi, fun z hz v => ?_⟩
    obtain ⟨K_z, hKz_diff, _, _, hKz_diag, hKz_cs, _, hdlog⟩ := hreprod z hz
    exact sbg_of_npz_and_reproducing' hn ha_n hc_n hD hb hz
      (fun u hu w hw =>
        diamond_inclusion_minimalBasis_of_support_norm hD hz (hsub z hz) (hhom z hz) hu hw)
      (hK_npz D hb hc z hz)
      (fun u hu w => (hβ_npz D hb hc z hz u hu w).1)
      hKz_diff hKz_diag hKz_cs hdlog v

end CConvexGromov.Paper
