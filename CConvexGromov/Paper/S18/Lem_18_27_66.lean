import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_34
import CConvexGromov.Paper.S18.Lem_18_27_39
import CConvexGromov.Paper.S18.Lem_18_27_46
import CConvexGromov.Paper.S18.Lem_18_27_49
import CConvexGromov.Paper.S18.Lem_18_27_58
import CConvexGromov.Paper.S18.Lem_18_27_60

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.66 (K2.19 identity, old node 20, `lem:K2-dbarstar-v`): `v ∈ Dom ∂̄*`

Kohn–Nirenberg boundary regularity step. The node is stated for arbitrary `ǔ = uY : L2Form n 1`, `ǧ = gY : L2Fn n`.
Objects of Part G, written out (`Λ = tanBessel S.e s δ`, `T̃ = k2Ttilde S s δ`,
`R† = ContinuousLinearMap.adjoint R`, `cutΩ = k2CutOmega S D`):
* `v := χ₂ T̃ (χ₁ ǔ)` = `mulForm Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY))`;
* `G_δ := M_{χ₂} Λ (M_{χ₁} ǧ)` = `mulFn Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ gY))`;
* `X^v := M_{χ₂} R†(χ₁ǔ) + M_{χ₂} Λ((Ďχ₁)^*·ǔ) + (Ďχ₂)^*·T̃(χ₁ǔ)`;
* `γ^v := cutΩ (G_δ − X^v)`.
The operator `R` is any operator satisfying the pairing identity 52(i) for this `δ` (`hR`).

Proof: steps (1)–(6). Helpers `k66_*` above the theorem.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap

/-- `M_θ w` vanishes a.e. off `A` when the bounded continuous `θ` vanishes everywhere off `A`. -/
theorem k66_mulFn_ae_zero_of_fn {n : ℕ} {θ : Cn n → ℂ} (hθ : Continuous θ) {C : ℝ}
    (hC : ∀ y, ‖θ y‖ ≤ C) {A : Set (Cn n)} (hAm : MeasurableSet A) (hA : ∀ y ∉ A, θ y = 0)
    (w : L2Fn n) : ((mulFn θ w : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Aᶜ] 0 := by
  filter_upwards [ae_restrict_of_ae (coeFn_mulFn hθ hC w), ae_restrict_mem hAm.compl]
    with y h1 h2
  simp [h1, hA y h2]

/-- `M_θ w` vanishes a.e. off `A` when `w` does (`θ` bounded continuous). -/
theorem k66_mulFn_ae_zero_of_ae {n : ℕ} {θ : Cn n → ℂ} (hθ : Continuous θ) {C : ℝ}
    (hC : ∀ y, ‖θ y‖ ≤ C) {A : Set (Cn n)} {w : L2Fn n}
    (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict Aᶜ] 0) :
    ((mulFn θ w : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Aᶜ] 0 := by
  filter_upwards [ae_restrict_of_ae (coeFn_mulFn hθ hC w), hw] with y h1 h2
  simp [h1, h2]

theorem k66_supportedIn_mulForm_of {n q : ℕ} {θ : Cn n → ℂ} (hθ : Continuous θ) {C : ℝ}
    (hC : ∀ y, ‖θ y‖ ≤ C) {A : Set (Cn n)} {u : L2Form n q} (hu : SupportedIn A u) :
    SupportedIn A (mulForm θ u) :=
  fun I => k66_mulFn_ae_zero_of_ae hθ hC (hu I)

theorem k66_supportedIn_mulForm_fn {n q : ℕ} {θ : Cn n → ℂ} (hθ : Continuous θ) {C : ℝ}
    (hC : ∀ y, ‖θ y‖ ≤ C) {A : Set (Cn n)} (hAm : MeasurableSet A) (hA : ∀ y ∉ A, θ y = 0)
    (u : L2Form n q) : SupportedIn A (mulForm θ u) :=
  fun _ => k66_mulFn_ae_zero_of_fn hθ hC hAm hA _

theorem k66_supportedIn_add {n q : ℕ} {A : Set (Cn n)} {u u' : L2Form n q}
    (hu : SupportedIn A u) (hu' : SupportedIn A u') : SupportedIn A (u + u') := by
  intro I
  change (((u.ofLp I + u'.ofLp I : L2Fn n) : Cn n → ℂ)) =ᵐ[volume.restrict Aᶜ] 0
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (u.ofLp I) (u'.ofLp I)), hu I, hu' I]
    with y h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3, Pi.zero_apply, add_zero]

/-- `Ď_kθ` is a tangential coefficient for smooth compactly supported `θ`. -/
theorem k66_isTanCoeff_dbarY {n : ℕ} (S : ShearData n) {θ : Cn n → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (k : Fin n) : IsTanCoeff S.e (dbarY S k θ) := by
  have h0 := IsTanCoeff.of_hasCompactSupport S.e hθ hθc
  have h1 := h0.fderiv_apply (tanPart S.e (EuclideanSpace.single k 1))
  have h2 := h0.fderiv_apply (tanPart S.e (EuclideanSpace.single k Complex.I))
  have h3 := h0.fderiv_apply S.e
  have hc := (S.isTanCoeffInv_coeffC k).isTanCoeff
  exact (((h1.add (h2.const_mul Complex.I)).const_mul (1 / 2 : ℂ)).add (hc.mul h3)).congr
    fun y => rfl

theorem k66_dbarY_eq_zero {n : ℕ} (S : ShearData n) {θ : Cn n → ℂ} (k : Fin n) {y : Cn n}
    (hy : y ∉ tsupport θ) : dbarY S k θ y = 0 := by
  simp [dbarY, tanDbar, fderiv_of_notMem_tsupport ℝ hy]

theorem k66_supportedIn_dbarYSmul {n : ℕ} (S : ShearData n) {θ : Cn n → ℂ}
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) (W : L2Fn n) :
    SupportedIn (tsupport θ) (k2DbarYSmul S θ W) := by
  intro I
  have hk := k66_isTanCoeff_dbarY S hθ hθc (k2Idx1Equiv I)
  obtain ⟨A, hA⟩ := hk.bounded
  exact k66_mulFn_ae_zero_of_fn hk.continuous hA (isClosed_tsupport θ).measurableSet
    (fun y hy => k66_dbarY_eq_zero S _ hy) W

theorem k66_star_eq {n : ℕ} {θ : Cn n → ℂ} (h : ∀ y, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ θ y = t) :
    (fun y => star (θ y)) = θ := by
  funext y
  obtain ⟨t, -, -, ht⟩ := h y
  rw [ht]
  exact Complex.conj_ofReal t

theorem k66_norm_le {n : ℕ} {θ : Cn n → ℂ} (h : ∀ y, ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ θ y = t)
    (y : Cn n) : ‖θ y‖ ≤ 1 := by
  obtain ⟨t, h0, h1, ht⟩ := h y
  rw [ht, Complex.norm_real, Real.norm_of_nonneg h0]
  exact h1

/-- `⟨(Ďθ)W, z⟩ = ⟨W, (Ďθ)^*·z⟩`. -/
theorem k66_inner_dbarYSmul {n : ℕ} (S : ShearData n) {θ : Cn n → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (hθc : HasCompactSupport θ) (W : L2Fn n) (z : L2Form n 1) :
    ⟪k2DbarYSmul S θ W, z⟫_ℂ = ⟪W, k2DbarYStarDot S θ z⟫_ℂ := by
  rw [k2_inner_one]
  simp only [k2DbarYSmul, k2d_smulL2_ofLp, k2DbarYStarDot, k2DotL2, inner_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk := k66_isTanCoeff_dbarY S hθ hθc k
  exact ((lem_18_27_30 S).2.1.1 _ hk.continuous hk.bounded W _).2.1

/-- Node 18.27.66. Let `δ > 0`, `R` satisfy 52(i), `ǔ` vanish off `Ω`, and
`IsDbarStar D (pullForm ǔ) (pullForm (form0 ǧ))`. Then `v` and `G_δ` vanish off `Ω`,
`γ^v − G_δ = −cutΩ X^v`, and `IsDbarStar D (pullForm v) (pullForm (form0 γ^v))`. -/
theorem lem_18_27_66 {n : ℕ} (S : ShearData n) (D : Set (Cn n)) (hpc : IsPseudoconvex D)
    (p : Cn n) (r : ℝ) (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {δ : ℝ} (hδ : 0 < δ) (χ : Cn n → ℂ)
    (Ξ : K2Cutoffs S p r χ) (R : L2Fn n →L[ℂ] L2Form n 1)
    (hR : ∀ (W : L2Fn n) (Ψ : Fin n → 𝓢(Cn n, ℂ)),
      (∫ x, (W : Cn n → ℂ) x * (divbarYS S (k2TcCl S s δ Ψ)) x) =
          (∫ x, (W : Cn n → ℂ) x * (tanBesselSchwartz S.e s δ (divbarYS S Ψ)) x) +
            pair1 (R W) (fun k => ⇑(Ψ k)))
    (uY : L2Form n 1) (gY : L2Fn n) (huY : SupportedIn (k2Omega S D) uY)
    (hstar : IsDbarStar D (S.pullForm uY) (S.pullForm (k2Form0 gY))) :
    SupportedIn (k2Omega S D) (mulForm Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY))) ∧
    ((mulFn Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ gY)) : L2Fn n) : Cn n → ℂ)
        =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 ∧
    k2CutOmega S D (mulFn Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ gY)) -
          (mulFn Ξ.χ₂ (ContinuousLinearMap.adjoint R (mulForm Ξ.χ₁ uY)) +
            mulFn Ξ.χ₂ (tanBessel S.e s δ (k2DbarYStarDot S Ξ.χ₁ uY)) +
            k2DbarYStarDot S Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY)))) -
        mulFn Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ gY)) =
      -k2CutOmega S D
          (mulFn Ξ.χ₂ (ContinuousLinearMap.adjoint R (mulForm Ξ.χ₁ uY)) +
            mulFn Ξ.χ₂ (tanBessel S.e s δ (k2DbarYStarDot S Ξ.χ₁ uY)) +
            k2DbarYStarDot S Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY))) ∧
    IsDbarStar D (S.pullForm (mulForm Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY))))
      (S.pullForm (k2Form0 (k2CutOmega S D
        (mulFn Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ gY)) -
          (mulFn Ξ.χ₂ (ContinuousLinearMap.adjoint R (mulForm Ξ.χ₁ uY)) +
            mulFn Ξ.χ₂ (tanBessel S.e s δ (k2DbarYStarDot S Ξ.χ₁ uY)) +
            k2DbarYStarDot S Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY))))))) := by
  -- data from the cited nodes
  have hΩm : MeasurableSet (k2Omega S D) := ((lem_18_27_34 S p r).1.2.1 D hpc).2
  obtain ⟨c1, c2, -, c4, -, -, -, -, c9, -, -⟩ := (lem_18_27_30 S).2.2.1 D hΩm
  obtain ⟨he1, he2, he3, he4⟩ := (lem_18_27_34 S p r).2.2.2.2 D G hG hr
  have h30b := (lem_18_27_30 S).2.1.2
  have h39 := lem_18_27_39 S hs0 hs1 hδ
  have h46 := lem_18_27_46 S hs0 hs1 hδ
  have h49 := lem_18_27_49 S p hs0 hs1
  -- the cut-offs
  have hχ₁c : Continuous Ξ.χ₁ := Ξ.smooth₁.continuous
  have hχ₂c : Continuous Ξ.χ₂ := Ξ.smooth₂.continuous
  have hχ₁b : ∀ y, ‖Ξ.χ₁ y‖ ≤ 1 := k66_norm_le Ξ.mem_unit₁
  have hχ₂b : ∀ y, ‖Ξ.χ₂ y‖ ≤ 1 := k66_norm_le Ξ.mem_unit₂
  have hχ₁r : (fun y => star (Ξ.χ₁ y)) = Ξ.χ₁ := k66_star_eq Ξ.mem_unit₁
  have hχ₂r : (fun y => star (Ξ.χ₂ y)) = Ξ.χ₂ := k66_star_eq Ξ.mem_unit₂
  have hT₁m : MeasurableSet (tsupport Ξ.χ₁) := (isClosed_tsupport _).measurableSet
  have hT₂m : MeasurableSet (tsupport Ξ.χ₂) := (isClosed_tsupport _).measurableSet
  have hχ₁0 : ∀ y ∉ tsupport Ξ.χ₁, Ξ.χ₁ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hχ₂0 : ∀ y ∉ tsupport Ξ.χ₂, Ξ.χ₂ y = 0 := fun y hy => image_eq_zero_of_notMem_tsupport hy
  have hχ₂B : ∀ y ∉ k2BallY S p r, Ξ.χ₂ y = 0 := fun y hy => hχ₂0 y (fun h => hy (Ξ.tsupport₂ h))
  -- self-adjointness of `M_{χ_i}` (`χ_i` real)
  have hs1' : ∀ w g : L2Fn n, ⟪mulFn Ξ.χ₁ w, g⟫_ℂ = ⟪w, mulFn Ξ.χ₁ g⟫_ℂ := fun w g => by
    have h := (h30b Ξ.χ₁ 1 hχ₁c.aestronglyMeasurable hχ₁b).2.2.1 w g
    rwa [hχ₁r] at h
  have hs2' : ∀ w g : L2Fn n, ⟪mulFn Ξ.χ₂ w, g⟫_ℂ = ⟪w, mulFn Ξ.χ₂ g⟫_ℂ := fun w g => by
    have h := (h30b Ξ.χ₂ 1 hχ₂c.aestronglyMeasurable hχ₂b).2.2.1 w g
    rwa [hχ₂r] at h
  have hf1 : ∀ u u' : L2Form n 1, ⟪mulForm Ξ.χ₁ u, u'⟫_ℂ = ⟪u, mulForm Ξ.χ₁ u'⟫_ℂ :=
    fun u u' => by
      have h := (h30b Ξ.χ₁ 1 hχ₁c.aestronglyMeasurable hχ₁b).2.2.2.2.2.2 1 u u'
      rwa [hχ₁r] at h
  have hf2 : ∀ u u' : L2Form n 1, ⟪mulForm Ξ.χ₂ u, u'⟫_ℂ = ⟪u, mulForm Ξ.χ₂ u'⟫_ℂ :=
    fun u u' => by
      have h := (h30b Ξ.χ₂ 1 hχ₂c.aestronglyMeasurable hχ₂b).2.2.2.2.2.2 1 u u'
      rwa [hχ₂r] at h
  -- `ǧ` vanishes off `Ω` (S6)
  have hgY : (gY : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 :=
    ((k2d_supportedIn_pullForm_iff_image S).1 hstar.1) default
  -- (1) `v` and `G_δ` vanish off `Ω`
  have hz1H : SupportedIn (k2H S p) (mulForm Ξ.χ₁ uY) :=
    he2 (tsupport Ξ.χ₁) Ξ.tsupport₁ 1 (mulForm Ξ.χ₁ uY)
      (k66_supportedIn_mulForm_of hχ₁c hχ₁b huY)
      (k66_supportedIn_mulForm_fn hχ₁c hχ₁b hT₁m hχ₁0 uY)
  have hv : SupportedIn (k2Omega S D) (mulForm Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY))) :=
    he4 Ξ.χ₂ hχ₂B 1 _ (h49.2.1 δ hδ _ hz1H).1
  have hGδ : ((mulFn Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ gY)) : L2Fn n) : Cn n → ℂ)
      =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 := by
    have h1 := he1 (tsupport Ξ.χ₁) Ξ.tsupport₁ (mulFn Ξ.χ₁ gY)
      (k66_mulFn_ae_zero_of_ae hχ₁c hχ₁b hgY) (k66_mulFn_ae_zero_of_fn hχ₁c hχ₁b hT₁m hχ₁0 gY)
    exact he3 Ξ.χ₂ hχ₂B _ (h39.2.2.2.2 (Set.Iio (inner ℝ p S.e)) measurableSet_Iio _ h1).1
  -- `cutΩ` is linear
  have hind_m : AEStronglyMeasurable ((k2Omega S D).indicator (1 : Cn n → ℂ)) volume :=
    (measurable_one.indicator hΩm).aestronglyMeasurable
  have hind_b : ∀ y, ‖(k2Omega S D).indicator (1 : Cn n → ℂ) y‖ ≤ 1 := by
    intro y
    by_cases h : y ∈ k2Omega S D <;> simp [h]
  obtain ⟨Lc, hLc⟩ := ((lem_18_27_30 S).1.2.1 _ 1 hind_m hind_b).2.2.2.2.1
  have hcut_sub : ∀ a b : L2Fn n,
      k2CutOmega S D (a - b) = k2CutOmega S D a - k2CutOmega S D b := fun a b => by
    simp only [k2CutOmega, ← hLc, map_sub]
  refine ⟨hv, hGδ, ?_, ⟨(k2d_supportedIn_pullForm_iff_image S).2 (fun _ => c1 _),
    fun w f hw hwf => ?_⟩⟩
  · -- (1) `γ^v − G_δ = −cutΩ X^v`
    rw [hcut_sub, c2 _ hGδ]
    abel
  -- (2) the pair `(W, F)` in the sheared picture
  set W : L2Fn n := S.push (w.ofLp default) with hWdef
  set F : L2Form n 1 := S.pushForm f with hFdef
  have hwW : S.pullForm (k2Form0 W) = w := by
    rw [k2d_pullForm_k2Form0, hWdef, S.k11_pull_push, k2Form0_ofLp_default]
  have hfF : S.pullForm F = f := k2d_pullForm_pushForm S f
  have hW : (W : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 :=
    S.k2sh_push_ae_zero_iff.2 (hw default)
  have h58 := (lem_18_27_58 S D Ξ.χ₂ Ξ.smooth₂ Ξ.compact₂).1 W F hW (by rw [hwW, hfF]; exact hwf)
  -- (3) node 60 with `(θ, K) := (χ₁, K₂)`
  have hW'K : ((mulFn Ξ.χ₂ W : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (tsupport Ξ.χ₂)ᶜ] 0 :=
    k66_mulFn_ae_zero_of_fn hχ₂c hχ₂b hT₂m hχ₂0 W
  have hF'K : SupportedIn (tsupport Ξ.χ₂) (mulForm Ξ.χ₂ F + k2DbarYSmul S Ξ.χ₂ W) :=
    k66_supportedIn_add (k66_supportedIn_mulForm_fn hχ₂c hχ₂b hT₂m hχ₂0 F)
      (k66_supportedIn_dbarYSmul S Ξ.smooth₂ Ξ.compact₂ W)
  have h60 := lem_18_27_60 S D hpc p r G hG hr hs0 hs1 hδ R hR Ξ.χ₁ Ξ.smooth₁ Ξ.compact₁
    Ξ.tsupport₁ (tsupport Ξ.χ₂) Ξ.compact₂.isCompact Ξ.tsupport₂ (mulFn Ξ.χ₂ W)
    (mulForm Ξ.χ₂ F + k2DbarYSmul S Ξ.χ₂ W) hW'K h58.1 hF'K h58.2
  have hY : SupportedIn D (S.pullForm (k2Form0
      (mulFn Ξ.χ₁ (tanBessel S.e s δ (mulFn Ξ.χ₂ W))))) :=
    (k2d_supportedIn_pullForm_iff_image S).2 (fun _ => h60.1)
  have hpair := hstar.2 _ _ hY h60.2
  rw [k2d_inner_pullForm, k2d_inner_pullForm, k2_inner_zero] at hpair
  simp only [k2Form0_ofLp] at hpair
  rw [(c9 1 _ uY huY).2, inner_add_left, inner_add_left] at hpair
  -- (4), (5)
  have eA : ⟪mulForm Ξ.χ₁ (k2TtildeStar S s δ (mulForm Ξ.χ₂ F + k2DbarYSmul S Ξ.χ₂ W)), uY⟫_ℂ =
      ⟪F, mulForm Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY))⟫_ℂ +
        ⟪W, k2DbarYStarDot S Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY))⟫_ℂ := by
    rw [hf1, h46.2.2, inner_add_left, hf2, k66_inner_dbarYSmul S Ξ.smooth₂ Ξ.compact₂]
  have eB : ⟪mulForm Ξ.χ₁ (R (mulFn Ξ.χ₂ W)), uY⟫_ℂ =
      ⟪W, mulFn Ξ.χ₂ (ContinuousLinearMap.adjoint R (mulForm Ξ.χ₁ uY))⟫_ℂ := by
    rw [hf1, ← ContinuousLinearMap.adjoint_inner_right, hs2']
  have eC : ⟪k2DbarYSmul S Ξ.χ₁ (tanBessel S.e s δ (mulFn Ξ.χ₂ W)), uY⟫_ℂ =
      ⟪W, mulFn Ξ.χ₂ (tanBessel S.e s δ (k2DbarYStarDot S Ξ.χ₁ uY))⟫_ℂ := by
    rw [k66_inner_dbarYSmul S Ξ.smooth₁ Ξ.compact₁, h39.1.2.2, hs2']
  have eY : ⟪mulFn Ξ.χ₁ (tanBessel S.e s δ (mulFn Ξ.χ₂ W)), gY⟫_ℂ =
      ⟪W, mulFn Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ gY))⟫_ℂ := by
    rw [hs1', h39.1.2.2, hs2']
  rw [eA, eB, eC, eY] at hpair
  -- (6)
  rw [← hwW, ← hfF, k2d_inner_pullForm, k2d_inner_pullForm, k2_inner_zero]
  simp only [k2Form0_ofLp]
  rw [(c4 W _ hW).1, inner_sub_right, inner_add_right, inner_add_right]
  linear_combination hpair

end CConvexGromov.Paper
