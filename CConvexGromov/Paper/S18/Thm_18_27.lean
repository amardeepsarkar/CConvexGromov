import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.Spectral
import CConvexGromov.Paper.S18.Lem_18_27_1
import CConvexGromov.Paper.S18.Lem_18_27_3
import CConvexGromov.Paper.S18.Lem_18_27_8

/-!
# Proof of `CConvexGromov.Cited.kohnNirenberg`

Self-contained proof of `CConvexGromov.Cited.kohnNirenberg`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg
open scoped ENNReal

/-- [cite:kohn-nirenberg] Kohn–Nirenberg canonical-solution regularity (1965; Result 17.1 / eq. (17.1)): on a smoothly bounded pseudoconvex domain `D`, a subelliptic estimate of gain `ε > 0`
on `(0,1)`-forms (`q = 0`) implies that `S₁ = canonicalSolOp D 0` maps `∂̄`-closed forms in
`L²_{(0,1)}(D)` boundedly into `H^ε_{(0,0)}(D)`. Used in Theorem 17.3. -/
theorem thm_18_27 {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) (hs : HasSmoothBoundary D) (ε : ℝ) (hε : 0 < ε)
    (hsub : SubellipticEstimate D 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : L2Form n 1, IsDbarClosed D f →
      restrSobolevNormSq D ε (canonicalSolOp D 0 f) ≤
        ENNReal.ofReal C * restrSobolevNormSq D 0 f ∧
      SupportedIn D (canonicalSolOp D 0 f) ∧
      IsDbar D (canonicalSolOp D 0 f) f := by
  have htriv : ∀ f : L2Form n 1, f = 0 →
      restrSobolevNormSq D ε (canonicalSolOp D 0 f) ≤
        ENNReal.ofReal 1 * restrSobolevNormSq D 0 f ∧
      SupportedIn D (canonicalSolOp D 0 f) ∧
      IsDbar D (canonicalSolOp D 0 f) f := by
    intro f hf0
    subst hf0
    rw [map_zero]
    refine ⟨?_, SupportedIn.zero D, isDbar_zero D⟩
    rw [restrSobolevNormSq_zero]
    exact bot_le
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · -- `n = 0`: there are no nonzero `(0,1)`-forms
    subst hn0
    haveI : Subsingleton (L2Form 0 1) := subsingleton_l2Form_of_lt (by norm_num)
    exact ⟨1, one_pos, fun f _ => htriv f (Subsingleton.elim _ _)⟩
  by_cases hne : D.Nonempty
  · have hε1 : ε ≤ 1 := lem_18_27_3 hn D hpc.isOpen hne ε hsub
    obtain ⟨C, hC, hcore⟩ := lem_18_27_8 hn D hb hpc hs ε hε hε1 hsub
    refine ⟨C, hC, fun f hf => ?_⟩
    have ht := lem_18_27_1 hn D hb hpc f hf
    refine ⟨?_, ht.dbarStar_u.1, ht.dbar_g⟩
    have h := hcore f _ _ ht
    rw [hf.1.restrSobolevNormSq_zero_order hpc.isOpen.measurableSet]
    rwa [ENNReal.ofReal_mul hC.le] at h
  · -- `D = ∅`: every form supported in `D` vanishes
    rw [Set.not_nonempty_iff_eq_empty] at hne
    subst hne
    exact ⟨1, one_pos, fun f hf => htriv f ((supportedIn_empty_iff f).mp hf.1)⟩

end CConvexGromov.Paper
