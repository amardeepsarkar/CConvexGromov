import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_33
import CConvexGromov.Paper.S18.Lem_18_27_58

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.59 (K2.4(c), `lem:K2-cutoff-star`): cut-offs preserve `Dom ∂̄*`

Kohn–Nirenberg boundary regularity step. Notation: `Ω = k2Omega S D`, `M_θ = mulFn θ`, `θz = mulForm θ z`,
`(Ďθ)^*·z = k2DbarYStarDot S θ z`. "Real-valued" is `∀ y, star (θ y) = θ y`.

Proof (blueprint): for a `∂̄`-pair `(w, f)` on `D`, push it to `(W, F)`; by 58(a)
`(M_θ W, θF + (Ďθ)W)` is again a pair, so the hypothesis gives `⟨θF + (Ďθ)W, z⟩ = ⟨M_θ W, γ⟩`,
and 30(b) (with `θ` real) turns this into `⟨F, θz⟩ = ⟨W, M_θ γ − (Ďθ)^*·z⟩`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open MeasureTheory
open scoped InnerProductSpace

variable {n : ℕ}

/-- Multiplication by a bounded continuous function preserves vanishing a.e. on `U`. -/
lemma k59_mulFn_vanish {U : Set (Cn n)} {a : Cn n → ℂ} (ha : Continuous a) {C : ℝ}
    (hC : ∀ y, ‖a y‖ ≤ C) {w : L2Fn n} (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict U] 0) :
    (mulFn a w : Cn n → ℂ) =ᵐ[volume.restrict U] 0 := by
  filter_upwards [ae_restrict_of_ae (coeFn_mulFn ha hC w), hw] with x h1 h2
  rw [h1, Pi.zero_apply, h2, Pi.zero_apply, mul_zero]

lemma k59_add_vanish {U : Set (Cn n)} {w w' : L2Fn n}
    (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict U] 0) (hw' : (w' : Cn n → ℂ) =ᵐ[volume.restrict U] 0) :
    ((w + w' : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict U] 0 := by
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add w w'), hw, hw'] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero]

lemma k59_sub_vanish {U : Set (Cn n)} {w w' : L2Fn n}
    (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict U] 0) (hw' : (w' : Cn n → ℂ) =ᵐ[volume.restrict U] 0) :
    ((w - w' : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict U] 0 := by
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub w w'), hw, hw'] with x h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, Pi.zero_apply, sub_zero]

lemma k59_sum_vanish {U : Set (Cn n)} {ι : Type*} (s : Finset ι) (w : ι → L2Fn n)
    (hw : ∀ i ∈ s, (w i : Cn n → ℂ) =ᵐ[volume.restrict U] 0) :
    ((∑ i ∈ s, w i : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict U] 0 := by
  refine Finset.sum_induction w (fun v : L2Fn n => (v : Cn n → ℂ) =ᵐ[volume.restrict U] 0)
    (fun a b ha hb => k59_add_vanish ha hb) ?_ hw
  exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)

/-- Inner product of two `(0,0)`-forms. -/
lemma k59_inner_form0 (a b : L2Fn n) :
    ⟪k2Form0 a, k2Form0 b⟫_ℂ = ⟪a, b⟫_ℂ := by
  rw [PiLp.inner_apply, Fintype.sum_unique]
  rfl

/-- Inner product of two `(0,1)`-forms in coordinates. -/
lemma k59_inner_form1 (u u' : L2Form n 1) :
    ⟪u, u'⟫_ℂ = ∑ k, ⟪u.ofLp (singleIdx k), u'.ofLp (singleIdx k)⟫_ℂ := by
  rw [PiLp.inner_apply, k2_sum_multiIdx_one]

end CConvexGromov.Standard.KohnNirenberg

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

/-- Node 18.27.59. Let `θ` be smooth with compact support and real-valued, `z` vanishing off `Ω`
and `IsDbarStar D (pullForm z) (pullForm (form0 γ))`. Then
`IsDbarStar D (pullForm (θz)) (pullForm (form0 (M_θ γ − (Ďθ)^*·z)))`. -/
theorem lem_18_27_59 {n : ℕ} (S : ShearData n) (D : Set (Cn n)) (θ : Cn n → ℂ)
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (hθr : ∀ y, star (θ y) = θ y) :
    ∀ (z : L2Form n 1) (γ : L2Fn n),
      SupportedIn (k2Omega S D) z →
      IsDbarStar D (S.pullForm z) (S.pullForm (k2Form0 γ)) →
      IsDbarStar D (S.pullForm (mulForm θ z))
        (S.pullForm (k2Form0 (mulFn θ γ - k2DbarYStarDot S θ z))) := by
  intro z γ hz hzγ
  -- the multipliers `θ`, `Ď_kθ`, `conj Ď_kθ` are bounded and continuous
  have hθcont : Continuous θ := hθ.continuous
  obtain ⟨Cθ, hCθ⟩ := hθcont.bounded_above_of_compact_support hθc
  have hd : ∀ k, Continuous (dbarY S k θ) ∧ ∃ C, ∀ y, ‖dbarY S k θ y‖ ≤ C := fun k => by
    obtain ⟨h1, h2, -⟩ := (lem_18_27_33 S).2.2.1 θ hθ hθc k
    exact ⟨h1.continuous, h1.continuous.bounded_above_of_compact_support h2⟩
  have hd' : ∀ k, Continuous (fun y => star (dbarY S k θ y)) ∧
      ∃ C, ∀ y, ‖star (dbarY S k θ y)‖ ≤ C := fun k => by
    obtain ⟨h1, C, hC⟩ := hd k
    exact ⟨h1.star, C, fun y => by rw [norm_star]; exact hC y⟩
  have hθstar : (fun y => star (θ y)) = θ := funext hθr
  -- 30(b): adjoints of the multipliers
  have h30 := (lem_18_27_30 S).2.1.2
  have hθadj := h30 θ Cθ hθcont.aestronglyMeasurable hCθ
  rw [hθstar] at hθadj
  -- supports
  have hγ : (γ : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 := by
    have h := hzγ.1
    rw [k2d_supportedIn_pullForm_iff_image] at h
    exact h default
  have hX : (k2DbarYStarDot S θ z : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 := by
    unfold k2DbarYStarDot k2DotL2
    refine k59_sum_vanish _ _ fun k _ => ?_
    obtain ⟨h1, C, hC⟩ := hd' k
    exact k59_mulFn_vanish h1 hC (hz (singleIdx k))
  refine ⟨?_, ?_⟩
  · rw [k2d_supportedIn_pullForm_iff_image]
    intro I
    exact k59_sub_vanish (k59_mulFn_vanish hθcont hCθ hγ) hX
  · intro w f hw hwf
    set W : L2Fn n := S.push (w.ofLp default) with hWdef
    set F : L2Form n 1 := S.pushForm f with hFdef
    have hwW : S.pullForm (k2Form0 W) = w := by
      rw [k2d_pullForm_k2Form0, hWdef, S.k11_pull_push, k2Form0_ofLp_default]
    have hfF : S.pullForm F = f := k2d_pullForm_pushForm S f
    have hWsupp : (W : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 := by
      have h := (k2d_supportedIn_pushForm_iff S (U := D) (u := w)).2 hw
      exact h default
    -- 58(a)
    obtain ⟨hθW, hdb⟩ := (lem_18_27_58 S D θ hθ hθc).1 W F hWsupp (by rw [hwW, hfF]; exact hwf)
    have key := hzγ.2 _ _ (by
      rw [k2d_supportedIn_pullForm_iff_image]
      intro I
      exact hθW) hdb
    rw [k2d_inner_pullForm, k2d_inner_pullForm, k59_inner_form0, inner_add_left] at key
    -- `⟪(Ďθ)W, z⟫ = ⟪W, (Ďθ)^*·z⟫`
    have hdot : ⟪k2DbarYSmul S θ W, z⟫_ℂ = ⟪W, k2DbarYStarDot S θ z⟫_ℂ := by
      unfold k2DbarYSmul k2SmulL2 k2DbarYStarDot k2DotL2
      rw [k59_inner_form1, inner_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      obtain ⟨h1, C, hC⟩ := hd k
      rw [k2Form1_ofLp_single]
      exact (h30 _ C h1.aestronglyMeasurable hC).2.2.1 W _
    calc ⟪f, S.pullForm (mulForm θ z)⟫_ℂ
        = ⟪F, mulForm θ z⟫_ℂ := by rw [← hfF, k2d_inner_pullForm]
      _ = ⟪mulForm θ F, z⟫_ℂ := (hθadj.2.2.2.2.2.2 1 F z).symm
      _ = ⟪mulFn θ W, γ⟫_ℂ - ⟪k2DbarYSmul S θ W, z⟫_ℂ := by rw [← key, add_sub_cancel_right]
      _ = ⟪W, mulFn θ γ⟫_ℂ - ⟪W, k2DbarYStarDot S θ z⟫_ℂ := by
          rw [hdot, hθadj.2.2.1 W γ]
      _ = ⟪W, mulFn θ γ - k2DbarYStarDot S θ z⟫_ℂ := (inner_sub_right _ _ _).symm
      _ = ⟪w, S.pullForm (k2Form0 (mulFn θ γ - k2DbarYStarDot S θ z))⟫_ℂ := by
          rw [← hwW, k2d_inner_pullForm, k59_inner_form0]

end CConvexGromov.Paper
