import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Standard.KohnNirenberg.K56Ops
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S18.Lem_18_27_2
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_35
import CConvexGromov.Paper.S18.Lem_18_27_38
import CConvexGromov.Paper.S18.Lem_18_27_58
import CConvexGromov.Paper.S18.Lem_18_27_59
import CConvexGromov.Paper.S18.Lem_18_27_63

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.65 (K2.18 first part, `lem:K2-base-u`): base bound for a KN triple

Kohn–Nirenberg boundary regularity step. Notation: `ǔ = S.pushForm u`, `χ₂ ǔ = mulForm Ξ.χ₂ (S.pushForm u)`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

/-- `mulFn φ w` vanishes a.e. off a measurable set outside of which `φ` vanishes. -/
lemma k65_mulFn_ae_zero {n : ℕ} (φ : Cn n → ℂ) {U : Set (Cn n)} (hU : MeasurableSet U)
    (hφ : ∀ y ∉ U, φ y = 0) (w : L2Fn n) :
    ((mulFn φ w : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Uᶜ] 0 := by
  unfold mulFn
  split_ifs with hm
  · filter_upwards [ae_restrict_of_ae hm.coeFn_toLp, ae_restrict_mem hU.compl] with x hx hxU
    rw [hx, hφ x hxU, zero_mul, Pi.zero_apply]
  · exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)

/-- `‖a · z‖ ≤ n M ‖z‖` when every `|a_k| ≤ M`. -/
lemma k65_norm_dotL2_le {n : ℕ} (a : Fin n → Cn n → ℂ) (ha : ∀ k, Continuous (a k))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k y, ‖a k y‖ ≤ M) (z : L2Form n 1) :
    ‖k2DotL2 a z‖ ≤ (n * M) * ‖z‖ := by
  rw [k2DotL2]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k, ‖mulFn (a k) (z.ofLp (singleIdx k))‖ ≤ ∑ _k : Fin n, M * ‖z‖ :=
        Finset.sum_le_sum fun k _ =>
          (norm_mulFn_le (ha k) (hM k) _).trans
            (mul_le_mul_of_nonneg_left (k56_norm_ofLp_le z k) hM0)
    _ = (n * M) * ‖z‖ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Node 18.27.65. There is `C > 0` such that for every KN triple:
`tanNormSqForm e s (χ₂ ǔ) ≤ ofReal (C ‖f‖²)`. -/
theorem lem_18_27_65 {n : ℕ} (hn : 1 ≤ n) (S : ShearData n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D) (p : Cn n) (r : ℝ)
    (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hsub : SubellipticEstimate D 0 s)
    (χ : Cn n → ℂ) (hχ : IsTestFn (Metric.ball p r) χ)
    (Ξ : K2Cutoffs S p r χ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
      tanNormSqForm S.e s (mulForm Ξ.χ₂ (S.pushForm u)) ≤ ENNReal.ofReal (C * ‖f‖ ^ 2) := by
  obtain ⟨C2, hC2, h2⟩ := lem_18_27_2 hn D hb hpc
  obtain ⟨-, -, -, -, -, -, htk, ⟨hK2c, hK2r⟩, -, -, hχ₂r, hnorm⟩ :=
    ((lem_18_27_35 S p r).2 χ hχ).2.2 Ξ
  have hK2r' : S.shear.symm '' tsupport Ξ.χ₂ ⊆ Metric.ball p G.r :=
    hK2r.trans (Metric.ball_subset_ball hr)
  obtain ⟨C63, hC63, h63⟩ := lem_18_27_63 hn S D p G hG hs0 hs1 hsub _ hK2c hK2r'
  -- a uniform bound `M` for the coefficients `Ď_k χ₂`
  choose Mk hMk using fun k => ((htk k).2.2.1).bounded
  set M : ℝ := ∑ k, |Mk k| with hMdef
  have hM0 : 0 ≤ M := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hMd : ∀ k y, ‖dbarY S k Ξ.χ₂ y‖ ≤ M := fun k y =>
    (hMk k y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (fun j _ => abs_nonneg (Mk j)) (Finset.mem_univ k)))
  have hMd' : ∀ k y, ‖star (dbarY S k Ξ.χ₂ y)‖ ≤ M := fun k y => by
    rw [norm_star]; exact hMd k y
  set A : ℝ := 4 * (n : ℝ) ^ 2 * M ^ 2 + (1 + n * M) ^ 2 + 1 with hAdef
  have hA : 0 < A := by positivity
  refine ⟨C63 * A * C2 ^ 2, by positivity, fun f u g hT => ?_⟩
  obtain ⟨⟨-, -, -, hun, -, hgn⟩, ⟨hu, -, -⟩, hc, -, he, -⟩ := lem_18_27_38 S D hT
  have h58 := (lem_18_27_58 S D Ξ.χ₂ Ξ.smooth₂ Ξ.compact₂).2 (S.pushForm u) 0 hu hc
  have h59 := lem_18_27_59 S D Ξ.χ₂ Ξ.smooth₂ Ξ.compact₂ hχ₂r (S.pushForm u) _ hu he
  have hK : SupportedIn (S.shear '' (S.shear.symm '' tsupport Ξ.χ₂))
      (mulForm Ξ.χ₂ (S.pushForm u)) := by
    have hT : S.shear '' (S.shear.symm '' tsupport Ξ.χ₂) = tsupport Ξ.χ₂ := by
      rw [Set.image_image]; simp only [Homeomorph.apply_symm_apply, Set.image_id']
    rw [hT]
    intro I
    rw [mulForm_ofLp]
    exact k65_mulFn_ae_zero Ξ.χ₂ (isClosed_tsupport _).measurableSet
      (fun y hy => image_eq_zero_of_notMem_tsupport hy) _
  have h := h63 _ _ _ h58.1 hK h58.2 h59
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the three norms
  set uY := S.pushForm u
  set gY := S.push (g.ofLp default)
  have hχ₂b : ∀ y, ‖Ξ.χ₂ y‖ ≤ 1 := fun y => (hnorm y).2.1
  have h30 := ((lem_18_27_30 S).1.2.1 Ξ.χ₂ 1 Ξ.smooth₂.continuous.aestronglyMeasurable
    hχ₂b).2.2.2.2.2
  have e1 : ‖mulForm Ξ.χ₂ (0 : L2Form n 2) + k2DbarYWedge S Ξ.χ₂ uY‖ ^ 2 ≤
      (4 * (n : ℝ) ^ 2 * M ^ 2) * ‖uY‖ ^ 2 := by
    have h0 : mulForm Ξ.χ₂ (0 : L2Form n 2) = 0 := by
      have := h30 2 0
      rw [norm_zero, mul_zero] at this
      exact norm_le_zero_iff.1 this
    rw [h0, zero_add, k2DbarYWedge]
    exact k56_norm_sq_wedgeL2_le _ (fun k => ((htk k).2.2.1).continuous) hMd uY
  have e2 : ‖mulFn Ξ.χ₂ gY - k2DbarYStarDot S Ξ.χ₂ uY‖ ≤ ‖gY‖ + (n * M) * ‖uY‖ := by
    refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_mulFn_le Ξ.smooth₂.continuous hχ₂b gY).trans (by rw [one_mul])
    · exact k65_norm_dotL2_le _ (fun k => ((htk k).2.2.2.2.2).continuous) hM0 hMd' uY
  have e3 : ‖mulForm Ξ.χ₂ uY‖ ≤ ‖uY‖ := (h30 1 uY).trans (by rw [one_mul])
  have hu2 : ‖u‖ ≤ C2 * ‖f‖ := (h2 f u g hT).1
  have hg2 : ‖g‖ ≤ C2 * ‖f‖ := (h2 f u g hT).2
  rw [hun] at e1 e2 e3
  rw [hgn] at e2
  have hCf : 0 ≤ C2 * ‖f‖ := by positivity
  have hu2' : ‖u‖ ^ 2 ≤ (C2 * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu2 2
  have hζ : ‖mulForm Ξ.χ₂ (0 : L2Form n 2) + k2DbarYWedge S Ξ.χ₂ uY‖ ^ 2 ≤
      (4 * (n : ℝ) ^ 2 * M ^ 2) * (C2 * ‖f‖) ^ 2 :=
    e1.trans (mul_le_mul_of_nonneg_left hu2' (by positivity))
  have hγ : ‖mulFn Ξ.χ₂ gY - k2DbarYStarDot S Ξ.χ₂ uY‖ ^ 2 ≤ ((1 + n * M) * (C2 * ‖f‖)) ^ 2 := by
    refine pow_le_pow_left₀ (norm_nonneg _) (e2.trans ?_) 2
    have := add_le_add hg2 (mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ n * M))
    linarith
  have hz : ‖mulForm Ξ.χ₂ uY‖ ^ 2 ≤ (C2 * ‖f‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (e3.trans hu2) 2
  have hsum : (4 * (n : ℝ) ^ 2 * M ^ 2) * (C2 * ‖f‖) ^ 2 + ((1 + n * M) * (C2 * ‖f‖)) ^ 2 +
      (C2 * ‖f‖) ^ 2 = A * C2 ^ 2 * ‖f‖ ^ 2 := by rw [hAdef]; ring
  calc C63 * (‖mulForm Ξ.χ₂ (0 : L2Form n 2) + k2DbarYWedge S Ξ.χ₂ uY‖ ^ 2 +
        ‖mulFn Ξ.χ₂ gY - k2DbarYStarDot S Ξ.χ₂ uY‖ ^ 2 + ‖mulForm Ξ.χ₂ uY‖ ^ 2)
      ≤ C63 * (A * C2 ^ 2 * ‖f‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hC63.le
    _ = C63 * A * C2 ^ 2 * ‖f‖ ^ 2 := by ring

end CConvexGromov.Paper
