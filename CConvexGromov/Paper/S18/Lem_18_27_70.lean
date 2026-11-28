import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Standard.KohnNirenberg.K2Coeff
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S18.Lem_18_27_2
import CConvexGromov.Paper.S18.Lem_18_27_15
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_31
import CConvexGromov.Paper.S18.Lem_18_27_35
import CConvexGromov.Paper.S18.Lem_18_27_38
import CConvexGromov.Paper.S18.Lem_18_27_46
import CConvexGromov.Paper.S18.Lem_18_27_49
import CConvexGromov.Paper.S18.Lem_18_27_58
import CConvexGromov.Paper.S18.Lem_18_27_60

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.70 (K2.22, `lem:K2-dbar-G`): `G_δ ∈ Dom ∂̄` and the pairing bound

Kohn–Nirenberg boundary regularity step. For a KN triple: `f̌ = S.pushForm f`, `ǧ = S.push (g.ofLp default)`,
`G_δ := M_{χ₂} Λ (M_{χ₁} ǧ)`,
`F^G := cutΩ (χ₂ T̃^*(χ₁f̌ + (Ďχ₁)ǧ) + χ₂ R(χ₁ǧ) + (Ďχ₂) Λ(χ₁ǧ))`
(`cutΩ = k2CutOmegaForm S D`, `T̃^* = k2TtildeStar S s δ`, `(Ďθ)w = k2DbarYSmul S θ w`).
Clause (a) needs only the pairing identity 52(i) of `R`; clause (b) only its bound
`ofReal ‖R† z‖² ≤ ofReal C_R · tanNormSqForm z`. The clauses are stated separately (the constant
of (b) is the only constant).

Proof: (a) 38(b,d); 58(a) with `θ = χ₁`; 60 with `(θ, K) := (χ₂, tsupport χ₁)`.
(b) `cutΩ` is invisible against `z` (30(c)); `⟨F^G, z⟩ = ⟨A_f, T̃(χ̄₂z)⟩ + ⟨χ₁ǧ, R†(χ̄₂z)⟩ +
⟨χ₁ǧ, Λ((Ďχ₂)^*·z)⟩` (30(b), 46(c), 15, adjoint); Cauchy–Schwarz with N2, 38(a), 49, 31, 15.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap

/-- `mulFn φ w` vanishes a.e. off a measurable set outside of which `φ` vanishes. -/
lemma k70_mulFn_ae_zero {n : ℕ} (φ : Cn n → ℂ) {U : Set (Cn n)} (hU : MeasurableSet U)
    (hφ : ∀ y ∉ U, φ y = 0) (w : L2Fn n) :
    ((mulFn φ w : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Uᶜ] 0 := by
  unfold mulFn
  split_ifs with hm
  · filter_upwards [ae_restrict_of_ae hm.coeFn_toLp, ae_restrict_mem hU.compl] with x hx hxU
    rw [hx, hφ x hxU, zero_mul, Pi.zero_apply]
  · exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)

/-- `Ď_k θ` vanishes off `tsupport θ`. -/
lemma k70_dbarY_eq_zero {n : ℕ} (S : ShearData n) (k : Fin n) (θ : Cn n → ℂ) {y : Cn n}
    (hy : y ∉ tsupport θ) : dbarY S k θ y = 0 := by
  have h0 : fderiv ℝ θ y = 0 := fderiv_of_notMem_tsupport ℝ hy
  simp [dbarY, tanDbar, h0]

/-- `SupportedIn` is stable under addition. -/
lemma k70_supportedIn_add {n q : ℕ} {U : Set (Cn n)} {u v : L2Form n q}
    (hu : SupportedIn U u) (hv : SupportedIn U v) : SupportedIn U (u + v) := by
  intro I
  have e : (u + v).ofLp I = u.ofLp I + v.ofLp I := rfl
  rw [e]
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (u.ofLp I) (v.ofLp I)), hu I, hv I]
    with x hx h1 h2
  rw [hx, Pi.add_apply, h1, h2, Pi.zero_apply, add_zero]

/-- `θ F + (Ďθ) w` is supported in `tsupport θ`. -/
lemma k70_supportedIn_tsupport {n : ℕ} (S : ShearData n) (θ : Cn n → ℂ) (F : L2Form n 1)
    (w : L2Fn n) : SupportedIn (tsupport θ) (mulForm θ F + k2DbarYSmul S θ w) := by
  have hm : MeasurableSet (tsupport θ) := (isClosed_tsupport θ).measurableSet
  refine k70_supportedIn_add (fun I => ?_) ?_
  · rw [mulForm_ofLp]
    exact k70_mulFn_ae_zero θ hm (fun y hy => image_eq_zero_of_notMem_tsupport hy) _
  · rw [k2_supportedIn_one_iff]
    intro k
    rw [k2DbarYSmul, k2d_smulL2_ofLp]
    exact k70_mulFn_ae_zero _ hm (fun y hy => k70_dbarY_eq_zero S k θ hy) _

/-- `⟪a w, z⟫ = ⟪w, ā · z⟫` for bounded continuous coefficients. -/
lemma k70_inner_smulL2 {n : ℕ} (S : ShearData n) (a : Fin n → Cn n → ℂ)
    (ha : ∀ k, Continuous (a k)) (hb : ∀ k, ∃ A, ∀ y, ‖a k y‖ ≤ A) (w : L2Fn n)
    (z : L2Form n 1) :
    ⟪k2SmulL2 a w, z⟫_ℂ = ⟪w, k2DotL2 (fun k y => star (a k y)) z⟫_ℂ := by
  rw [k2_inner_one]
  simp only [k2d_smulL2_ofLp]
  rw [k2DotL2, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  exact ((lem_18_27_30 S).2.1.1 (a k) (ha k) (hb k) w (z.ofLp (singleIdx k))).2.1

/-- `‖a w‖ ≤ n M ‖w‖` when every `|a_k| ≤ M`. -/
lemma k70_norm_smulL2_le {n : ℕ} (a : Fin n → Cn n → ℂ)
    (ha : ∀ k, Continuous (a k)) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ k y, ‖a k y‖ ≤ M)
    (w : L2Fn n) : ‖k2SmulL2 a w‖ ≤ (n * M) * ‖w‖ := by
  have hk : ∀ k, ‖(k2SmulL2 a w).ofLp (singleIdx k)‖ ≤ M * ‖w‖ := fun k => by
    rw [k2d_smulL2_ofLp]; exact norm_mulFn_le (ha k) (hM k) w
  have hn : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
  have h2 : ‖k2SmulL2 a w‖ ^ 2 ≤ ((n * M) * ‖w‖) ^ 2 := by
    rw [k2_norm_sq_one]
    calc ∑ k, ‖(k2SmulL2 a w).ofLp (singleIdx k)‖ ^ 2 ≤ ∑ _k : Fin n, (M * ‖w‖) ^ 2 :=
          Finset.sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hk k) 2
      _ = n * (M * ‖w‖) ^ 2 := by simp
      _ ≤ (n : ℝ) ^ 2 * (M * ‖w‖) ^ 2 := by gcongr
      _ = ((n * M) * ‖w‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 h2

/-- From `ofReal x² ≤ ofReal K · ofReal T²` to `x ≤ √K · T`. -/
lemma k70_le_of_ofReal_sq {x K T : ℝ} (hx : 0 ≤ x) (hK : 0 ≤ K) (hT : 0 ≤ T)
    (h : ENNReal.ofReal (x ^ 2) ≤ ENNReal.ofReal K * ENNReal.ofReal (T ^ 2)) :
    x ≤ Real.sqrt K * T := by
  rw [← ENNReal.ofReal_mul hK, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq hT, ← Real.sqrt_mul hK]
  exact Real.sqrt_le_sqrt h

/-- Node 18.27.70.
(a) For every `δ > 0`, every `R` satisfying 52(i) and every KN triple: `G_δ` vanishes off `Ω` and
`IsDbar D (pullForm (form0 G_δ)) (pullForm F^G)`.
(b) For every `C_R ≥ 0` there is `C ≥ 0` such that for every `δ > 0`, every `R` with
`ofReal ‖R† z‖² ≤ ofReal C_R · tanNormSqForm z`, every KN triple, every `z : L2Form n 1` vanishing
off `Ω` and every real `T ≥ 0` with `tanNormSqForm e s z ≤ ofReal (T²)`:
`‖⟪F^G, z⟫‖ ≤ C ‖f‖ T`. -/
theorem lem_18_27_70 {n : ℕ} (hn : 1 ≤ n) (S : ShearData n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D) (p : Cn n) (r : ℝ)
    (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (χ : Cn n → ℂ) (hχ : IsTestFn (Metric.ball p r) χ)
    (Ξ : K2Cutoffs S p r χ) :
    -- (a)
    (∀ δ : ℝ, 0 < δ → ∀ R : L2Fn n →L[ℂ] L2Form n 1,
      (∀ (W : L2Fn n) (Ψ : Fin n → 𝓢(Cn n, ℂ)),
        (∫ x, (W : Cn n → ℂ) x * (divbarYS S (k2TcCl S s δ Ψ)) x) =
            (∫ x, (W : Cn n → ℂ) x * (tanBesselSchwartz S.e s δ (divbarYS S Ψ)) x) +
              pair1 (R W) (fun k => ⇑(Ψ k))) →
      ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
        ((mulFn Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ (S.push (g.ofLp default)))) : L2Fn n) :
            Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 ∧
        IsDbar D
          (S.pullForm (k2Form0
            (mulFn Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ (S.push (g.ofLp default)))))))
          (S.pullForm (k2CutOmegaForm S D
            (mulForm Ξ.χ₂ (k2TtildeStar S s δ (mulForm Ξ.χ₁ (S.pushForm f) +
                k2DbarYSmul S Ξ.χ₁ (S.push (g.ofLp default)))) +
              mulForm Ξ.χ₂ (R (mulFn Ξ.χ₁ (S.push (g.ofLp default)))) +
              k2DbarYSmul S Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ (S.push (g.ofLp default)))))))) ∧
    -- (b)
    (∀ CR : ℝ, 0 ≤ CR → ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ R : L2Fn n →L[ℂ] L2Form n 1,
      (∀ z : L2Form n 1, ENNReal.ofReal (‖ContinuousLinearMap.adjoint R z‖ ^ 2) ≤
        ENNReal.ofReal CR * tanNormSqForm S.e s z) →
      ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
      ∀ z : L2Form n 1, SupportedIn (k2Omega S D) z →
      ∀ T : ℝ, 0 ≤ T → tanNormSqForm S.e s z ≤ ENNReal.ofReal (T ^ 2) →
        ‖⟪k2CutOmegaForm S D
            (mulForm Ξ.χ₂ (k2TtildeStar S s δ (mulForm Ξ.χ₁ (S.pushForm f) +
                k2DbarYSmul S Ξ.χ₁ (S.push (g.ofLp default)))) +
              mulForm Ξ.χ₂ (R (mulFn Ξ.χ₁ (S.push (g.ofLp default)))) +
              k2DbarYSmul S Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ (S.push (g.ofLp default))))),
          z⟫_ℂ‖ ≤ C * ‖f‖ * T) := by
  refine ⟨fun δ hδ R hR f u g hT => ?_, fun CR hCR => ?_⟩
  · -- (a): 58(a) with `θ = χ₁`, then 60 with `(θ, K) := (χ₂, tsupport χ₁)`; its `Y` is `G_δ`
    obtain ⟨-, ⟨-, -, hg⟩, -, hd, -, -⟩ := lem_18_27_38 S D hT
    have h58 := (lem_18_27_58 S D Ξ.χ₁ Ξ.smooth₁ Ξ.compact₁).1 _ _ hg hd
    have hWK : ((mulFn Ξ.χ₁ (S.push (g.ofLp default)) : L2Fn n) : Cn n → ℂ)
        =ᵐ[volume.restrict (tsupport Ξ.χ₁)ᶜ] 0 :=
      k70_mulFn_ae_zero Ξ.χ₁ (isClosed_tsupport _).measurableSet
        (fun y hy => image_eq_zero_of_notMem_tsupport hy) _
    have hFK : SupportedIn (tsupport Ξ.χ₁)
        (mulForm Ξ.χ₁ (S.pushForm f) + k2DbarYSmul S Ξ.χ₁ (S.push (g.ofLp default))) :=
      k70_supportedIn_tsupport S Ξ.χ₁ _ _
    exact lem_18_27_60 S D hpc p r G hG hr hs0 hs1 hδ R hR Ξ.χ₂ Ξ.smooth₂ Ξ.compact₂ Ξ.tsupport₂
      (tsupport Ξ.χ₁) Ξ.compact₁.isCompact Ξ.tsupport₁ _ _ hWK h58.1 hFK h58.2
  · -- (b)
    obtain ⟨C2, hC2, h2⟩ := lem_18_27_2 hn D hb hpc
    obtain ⟨C49, hC49, h49b⟩ := (lem_18_27_49 S p hs0 hs1).1
    obtain ⟨-, -, -, -, -, ⟨-, -, -, -, -, -, ht2s, -⟩, htk, -, -, -, -, hnorm⟩ :=
      ((lem_18_27_35 S p r).2 χ hχ).2.2 Ξ
    obtain ⟨-, hmul, -, hvec⟩ := lem_18_27_31 S hs0 hs1
    obtain ⟨C31, hC31, h31m⟩ := hmul _ ht2s
    obtain ⟨C31', hC31', h31v⟩ := hvec (fun k y => star (dbarY S k Ξ.χ₂ y))
      (fun k => (htk k).2.2.2.2.2)
    choose Mk hMk using fun k => ((htk k).2.1).bounded
    have hMd0 : 0 ≤ ∑ k, |Mk k| := Finset.sum_nonneg fun j _ => abs_nonneg _
    have hMd : ∀ k y, ‖dbarY S k Ξ.χ₁ y‖ ≤ ∑ k, |Mk k| := fun k y =>
      (hMk k y).trans ((le_abs_self _).trans
        (Finset.single_le_sum (fun j _ => abs_nonneg (Mk j)) (Finset.mem_univ k)))
    refine ⟨(1 + n * (∑ k, |Mk k|) * C2) * Real.sqrt (C49 * C31) + C2 * Real.sqrt (CR * C31) +
        C2 * Real.sqrt C31', by positivity, fun δ hδ R hRb f u g hT z hz T hT0 hzT => ?_⟩
    obtain ⟨⟨-, -, -, -, hfn, hgn⟩, -, -, -, -, -⟩ := lem_18_27_38 S D hT
    have hΩm : MeasurableSet (k2Omega S D) := (S.shear.isOpenMap D hpc.1).measurableSet
    obtain ⟨-, -, -, -, -, -, -, -, hcut, -, -⟩ := (lem_18_27_30 S).2.2.1 D hΩm
    have e5 := ((lem_18_27_30 S).2.1.2 Ξ.χ₂ 1 Ξ.smooth₂.continuous.aestronglyMeasurable
      (fun y => (hnorm y).2.1)).2.2.2.2.2.2 1
    have e3 : ∀ W : L2Fn n, ⟪k2DbarYSmul S Ξ.χ₂ (tanBessel S.e s δ W), z⟫_ℂ =
        ⟪W, tanBessel S.e s δ (k2DbarYStarDot S Ξ.χ₂ z)⟫_ℂ := fun W => by
      rw [k2DbarYSmul, k70_inner_smulL2 S _ (fun k => ((htk k).2.2.1).continuous)
        (fun k => ((htk k).2.2.1).bounded), ((lem_18_27_15 S.norm_e hs0.le hs1).1 δ hδ).2.2.1]
      rfl
    rw [(hcut 1 _ z hz).2, inner_add_left, inner_add_left, e5, e5, e3,
      (lem_18_27_46 S hs0 hs1 hδ).2.2, ← ContinuousLinearMap.adjoint_inner_right R]
    -- the three factors
    have hW : ‖mulFn Ξ.χ₁ (S.push (g.ofLp default))‖ ≤ C2 * ‖f‖ := by
      refine (norm_mulFn_le Ξ.smooth₁.continuous (fun y => (hnorm y).1) _).trans ?_
      rw [one_mul, hgn]; exact (h2 f u g hT).2
    have hA : ‖mulForm Ξ.χ₁ (S.pushForm f) + k2DbarYSmul S Ξ.χ₁ (S.push (g.ofLp default))‖ ≤
        (1 + n * (∑ k, |Mk k|) * C2) * ‖f‖ := by
      refine (norm_add_le _ _).trans ?_
      have h1 := ((lem_18_27_30 S).1.2.1 Ξ.χ₁ 1 Ξ.smooth₁.continuous.aestronglyMeasurable
        (fun y => (hnorm y).1)).2.2.2.2.2 1 (S.pushForm f)
      have h3 := k70_norm_smulL2_le (fun k => dbarY S k Ξ.χ₁)
        (fun k => ((htk k).2.1).continuous) hMd0 hMd (S.push (g.ofLp default))
      rw [hfn, one_mul] at h1
      rw [hgn] at h3
      have h4 := (h2 f u g hT).2
      have h5 : (n : ℝ) * (∑ k, |Mk k|) * ‖g‖ ≤ (n : ℝ) * (∑ k, |Mk k|) * (C2 * ‖f‖) := by
        gcongr
      rw [k2DbarYSmul]
      nlinarith
    have b1 : ‖k2Ttilde S s δ (mulForm (fun y => star (Ξ.χ₂ y)) z)‖ ≤
        Real.sqrt (C49 * C31) * T := by
      refine k70_le_of_ofReal_sq (norm_nonneg _) (by positivity) hT0 ?_
      rw [ENNReal.ofReal_mul hC49, mul_assoc]
      exact (h49b δ hδ _).trans (by gcongr; exact (h31m 1 z).trans (by gcongr))
    have b2 : ‖ContinuousLinearMap.adjoint R (mulForm (fun y => star (Ξ.χ₂ y)) z)‖ ≤
        Real.sqrt (CR * C31) * T := by
      refine k70_le_of_ofReal_sq (norm_nonneg _) (by positivity) hT0 ?_
      rw [ENNReal.ofReal_mul hCR, mul_assoc]
      exact (hRb _).trans (by gcongr; exact (h31m 1 z).trans (by gcongr))
    have b3 : ‖tanBessel S.e s δ (k2DbarYStarDot S Ξ.χ₂ z)‖ ≤ Real.sqrt C31' * T := by
      refine k70_le_of_ofReal_sq (norm_nonneg _) hC31' hT0 ?_
      exact (((lem_18_27_15 S.norm_e hs0.le hs1).1 δ hδ).2.2.2.2.1 _).trans
        ((h31v.2.1 z).trans (by gcongr))
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add (norm_add_le _ _) le_rfl).trans ?_
    refine (add_le_add (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
      (norm_inner_le_norm _ _)).trans ?_
    calc _ ≤ ((1 + n * (∑ k, |Mk k|) * C2) * ‖f‖) * (Real.sqrt (C49 * C31) * T) +
          (C2 * ‖f‖) * (Real.sqrt (CR * C31) * T) + (C2 * ‖f‖) * (Real.sqrt C31' * T) := by
          gcongr
      _ = _ := by ring

end CConvexGromov.Paper
