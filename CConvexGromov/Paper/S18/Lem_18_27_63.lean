import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Paper.S18.Lem_18_27_62

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.63 (K2.17 y-part, `lem:K2-base-y`): the base estimate in the sheared picture

Kohn–Nirenberg boundary regularity step. Notation: `Ω = k2Omega S D`, `Φ = S.shear`; "`z` vanishes off `A`" is `SupportedIn A z`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

/-- The `(0,0)`-form of a function has the norm of the function. -/
theorem k63_norm_sq_k2Form0 {n : ℕ} (γ : L2Fn n) : ‖k2Form0 γ‖ ^ 2 = ‖γ‖ ^ 2 := by
  rw [L2Form.norm_sq_eq_sum, Fintype.sum_unique, k2Form0_ofLp]

/-- Node 18.27.63. For every compact `K ⊆ ball p G.r` there is `C > 0` such that for all
`z : L2Form n 1`, `ζ : L2Form n 2`, `γ : L2Fn n` with `z` vanishing off `Ω` and off `Φ '' K`,
`IsDbar D (pullForm z) (pullForm ζ)` and `IsDbarStar D (pullForm z) (pullForm (form0 γ))`:
`tanNormSqForm e s z ≤ ofReal (C (‖ζ‖² + ‖γ‖² + ‖z‖²))`. -/
theorem lem_18_27_63 {n : ℕ} (hn : 1 ≤ n) (S : ShearData n) (D : Set (Cn n)) (p : Cn n)
    (G : GraphChart D p) (hG : G.toShearData = S) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    (hsub : SubellipticEstimate D 0 s) (K : Set (Cn n)) (hK : IsCompact K)
    (hKr : K ⊆ Metric.ball p G.r) :
    ∃ C : ℝ, 0 < C ∧ ∀ (z : L2Form n 1) (ζ : L2Form n 2) (γ : L2Fn n),
      SupportedIn (k2Omega S D) z → SupportedIn (S.shear '' K) z →
      IsDbar D (S.pullForm z) (S.pullForm ζ) →
      IsDbarStar D (S.pullForm z) (S.pullForm (k2Form0 γ)) →
      tanNormSqForm S.e s z ≤ ENNReal.ofReal (C * (‖ζ‖ ^ 2 + ‖γ‖ ^ 2 + ‖z‖ ^ 2)) := by
  obtain ⟨C, hC, h62⟩ := lem_18_27_62 hn S D p G hG hs0 hs1 hsub K hK hKr
  refine ⟨C, hC, fun z ζ γ hzΩ hzK hzζ hzγ => ?_⟩
  have hInV : InV D (S.pullForm z) :=
    ⟨(k2d_supportedIn_pullForm_iff_image S).2 hzΩ, ⟨_, hzζ⟩, ⟨_, hzγ⟩⟩
  have hK' : SupportedIn K (S.pullForm z) := (k2d_supportedIn_pullForm_iff_image S).2 hzK
  have h := h62 (S.pullForm z) hInV hK'
  rw [k2d_pushForm_pullForm, k2d_norm_pullForm] at h
  have hQ : Qform D (S.pullForm z) ≤ ‖S.pullForm ζ‖ ^ 2 + ‖S.pullForm (k2Form0 γ)‖ ^ 2 :=
    csInf_le ⟨0, by rintro r ⟨f, g, -, -, rfl⟩; positivity⟩ ⟨_, _, hzζ, hzγ, rfl⟩
  rw [k2d_norm_pullForm, k2d_norm_pullForm, k63_norm_sq_k2Form0] at hQ
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  gcongr
