import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_33
import CConvexGromov.Paper.S18.Lem_18_27_34
import CConvexGromov.Paper.S18.Lem_18_27_36
import CConvexGromov.Paper.S18.Lem_18_27_39
import CConvexGromov.Paper.S18.Lem_18_27_40
import CConvexGromov.Paper.S18.Lem_18_27_46
import CConvexGromov.Paper.S18.Lem_18_27_50
import CConvexGromov.Paper.S18.Lem_18_27_57
import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Foundations.Pluripotential

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.60 (K2.15, `lem:K2-key0`): key identity in degree 0

Kohn–Nirenberg boundary regularity step. Notation: `Ω = k2Omega S D`, `B̃ = k2BallY S p r`, `Λ = tanBessel S.e s δ`,
`T̃^* = k2TtildeStar S s δ`, `cutΩ = k2CutOmegaForm S D`, `(Ďθ)w = k2DbarYSmul S θ w`.
The chart: `G : GraphChart D p` with `G.toShearData = S` (the form of clause 11.17) and
`r ≤ G.r`. The operator `R` is any operator satisfying the pairing identity 52(i) for this `δ`
(written out as the hypothesis `hR`).
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory

variable {n : ℕ}

/-- `pair1` is additive in the form, against functions that make every product integrable. -/
theorem k60_pair1_add (z z' : L2Form n 1) (Ψ : Fin n → Cn n → ℂ)
    (h : ∀ (k : Fin n) (f : L2Fn n), Integrable (fun x => (f : Cn n → ℂ) x * Ψ k x) volume) :
    pair1 (z + z') Ψ = pair1 z Ψ + pair1 z' Ψ := by
  unfold pair1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_add (h k _) (h k _)]
  refine integral_congr_ae ?_
  have hz : ((z + z').ofLp (singleIdx k) : L2Fn n) =
      z.ofLp (singleIdx k) + z'.ofLp (singleIdx k) := rfl
  filter_upwards [Lp.coeFn_add (z.ofLp (singleIdx k)) (z'.ofLp (singleIdx k))] with x hx
  rw [hz, hx, Pi.add_apply, add_mul]

end CConvexGromov.Standard.KohnNirenberg

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap

/-- Node 18.27.60. Let `δ > 0`, `R` satisfy 52(i), `θ` smooth with compact support,
`tsupport θ ⊆ B̃`, `K ⊆ B̃` compact, `W` vanishing off `K` and off `Ω`, `F` vanishing off `K`,
`IsDbar D (pullForm (form0 W)) (pullForm F)`. Put `Y := M_θ (Λ W)`,
`F^Y := cutΩ (θ T̃^* F + θ R W + (Ďθ) Λ W)`. Then `Y` vanishes off `Ω` and
`IsDbar D (pullForm (form0 Y)) (pullForm F^Y)`. -/
theorem lem_18_27_60 {n : ℕ} (S : ShearData n) (D : Set (Cn n)) (hpc : IsPseudoconvex D)
    (p : Cn n) (r : ℝ) (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (R : L2Fn n →L[ℂ] L2Form n 1)
    (hR : ∀ (W : L2Fn n) (Ψ : Fin n → 𝓢(Cn n, ℂ)),
      (∫ x, (W : Cn n → ℂ) x * (divbarYS S (k2TcCl S s δ Ψ)) x) =
          (∫ x, (W : Cn n → ℂ) x * (tanBesselSchwartz S.e s δ (divbarYS S Ψ)) x) +
            pair1 (R W) (fun k => ⇑(Ψ k)))
    (θ : Cn n → ℂ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθB : tsupport θ ⊆ k2BallY S p r) (K : Set (Cn n)) (hK : IsCompact K)
    (hKB : K ⊆ k2BallY S p r) :
    ∀ (W : L2Fn n) (F : L2Form n 1),
      (W : Cn n → ℂ) =ᵐ[volume.restrict Kᶜ] 0 →
      (W : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 →
      SupportedIn K F →
      IsDbar D (S.pullForm (k2Form0 W)) (S.pullForm F) →
      ((mulFn θ (tanBessel S.e s δ W) : L2Fn n) : Cn n → ℂ)
          =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 ∧
        IsDbar D (S.pullForm (k2Form0 (mulFn θ (tanBessel S.e s δ W))))
          (S.pullForm (k2CutOmegaForm S D
            (mulForm θ (k2TtildeStar S s δ F) + mulForm θ (R W) +
              k2DbarYSmul S θ (tanBessel S.e s δ W)))) := by
  intro W F hWK hWΩ hFK hWF
  -- cited nodes
  obtain ⟨-, ⟨-, h30b⟩, h30c, -⟩ := lem_18_27_30 S
  obtain ⟨-, ⟨-, -, -, h33div, -⟩, h33c, ⟨-, -, -, -, h33d, -⟩⟩ := lem_18_27_33 S
  obtain ⟨⟨-, h34a, -⟩, h34b, h34c, -, h34e⟩ := lem_18_27_34 S p r
  have hΩm : MeasurableSet (k2Omega S D) := (h34a D hpc).2
  obtain ⟨-, -, -, -, -, c6, -, -, -, c10, -⟩ := h30c D hΩm
  obtain ⟨he1, -, he3, -⟩ := h34e D G hG hr
  have hb := h34b D G hG hr
  obtain ⟨⟨h39a, -, -⟩, -, -, -, h39e⟩ := lem_18_27_39 S hs0 hs1 hδ
  have h40 := lem_18_27_40 S hs0 hs1 hδ
  have h46 := lem_18_27_46 S hs0 hs1 hδ
  have h50 := lem_18_27_50 S p hs0 hs1 hδ
  have h36 := lem_18_27_36 S D
  -- (1) supports: `W`, `ΛW` vanish off `H`, `Y = M_θ ΛW` off `Ω`, `F^Y` off `Ω`
  have hWH := he1 K hKB W hWΩ hWK
  have hΛWH := (h39e (Set.Iio (inner ℝ p S.e)) measurableSet_Iio W hWH).1
  have hθout : ∀ y ∉ k2BallY S p r, θ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hθB h))
  refine ⟨he3 θ hθout _ hΛWH, (h36 _ _).2.2 ⟨c6 1 _, fun Ψ hΨ => ?_⟩⟩
  -- bounds and integrability
  obtain ⟨Aθ, hAθ⟩ := hθ.continuous.bounded_above_of_compact_support hθc
  have hdθ := fun k => h33c θ hθ hθc k
  have hAd : ∀ k, ∃ A, ∀ y, ‖dbarY S k θ y‖ ≤ A := fun k =>
    (hdθ k).1.continuous.bounded_above_of_compact_support (hdθ k).2.1
  have hθ30 := h30b θ Aθ hθ.continuous.aestronglyMeasurable hAθ
  have hint : ∀ (k : Fin n) (f : L2Fn n),
      Integrable (fun x => (f : Cn n → ℂ) x * Ψ k x) volume :=
    fun k f => integrable_l2Fn_mul_compactSupport f (hΨ k).1.continuous (hΨ k).2.1
  have hΨ0 : ∀ k, ∀ y ∉ k2Omega S D, Ψ k y = 0 := fun k y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy ((hΨ k).2.2 h))
  -- (2) `Ψ₁ := θΨ`, a Schwartz vector (40(e)) vanishing off some `H_η` (34(b),(c))
  have hΨ₁s : ∀ k, ContDiff ℝ ∞ (fun y => θ y * Ψ k y) := fun k => hθ.mul (hΨ k).1
  have hΨ₁c : ∀ k, HasCompactSupport (fun y => θ y * Ψ k y) := fun k => hθc.mul_right
  obtain ⟨Ψ₁, hΨ₁coe⟩ : ∃ Ψ₁ : Fin n → 𝓢(Cn n, ℂ),
      (fun k => ⇑(Ψ₁ k)) = fun k y => θ y * Ψ k y :=
    ⟨fun k => (hΨ₁c k).toSchwartzMap (hΨ₁s k),
      funext fun k => h40.2.2.2.2 _ (hΨ₁s k) (hΨ₁c k)⟩
  obtain ⟨η, hη, hηK⟩ := h34c (⋃ k, tsupport (fun y => θ y * Ψ k y))
    (isCompact_iUnion fun k => hΨ₁c k) (by
      refine Set.iUnion_subset fun k y hy => ?_
      have h1 : y ∈ tsupport θ := tsupport_mul_subset_left (f := θ) (g := Ψ k) hy
      have h2 : y ∈ tsupport (Ψ k) := tsupport_mul_subset_right (f := θ) (g := Ψ k) hy
      have h3 : y ∈ k2Omega S D ∩ k2BallY S p r := ⟨(hΨ k).2.2 h2, hθB h1⟩
      rw [hb] at h3
      exact h3.1)
  have hΨ₁η : ∀ k, ∀ y ∉ k2Heta S p η, Ψ₁ k y = 0 := fun k y hy => by
    rw [show (Ψ₁ k : Cn n → ℂ) y = θ y * Ψ k y from congrFun (congrFun hΨ₁coe k) y]
    have hy' : y ∉ tsupport (fun y => θ y * Ψ k y) := fun h =>
      hy (hηK (Set.mem_iUnion.2 ⟨k, h⟩))
    exact image_eq_zero_of_notMem_tsupport (f := fun y => θ y * Ψ k y) hy'
  -- (3) moving `θ` and `Λ` onto the test side
  have e3b : (∫ x, (mulFn θ (tanBessel S.e s δ W) : Cn n → ℂ) x * divbarY S Ψ x) =
      (∫ x, (tanBessel S.e s δ W : Cn n → ℂ) x * divbarYS S Ψ₁ x) -
        ∑ k, (∫ x, (tanBessel S.e s δ W : Cn n → ℂ) x * (dbarY S k θ x * Ψ k x)) := by
    have hI1 : Integrable (fun x => (tanBessel S.e s δ W : Cn n → ℂ) x * divbarYS S Ψ₁ x) volume :=
      k2b_integrable_l2Fn_mul_schwartz _ _
    have hI2 : ∀ k, Integrable
        (fun x => (tanBessel S.e s δ W : Cn n → ℂ) x * (dbarY S k θ x * Ψ k x)) volume :=
      fun k => integrable_l2Fn_mul_compactSupport _
        ((hdθ k).1.continuous.mul (hΨ k).1.continuous) (hΨ k).2.1.mul_left
    have hdivS : ⇑(divbarYS S Ψ₁) = divbarY S (fun k y => θ y * Ψ k y) := by
      rw [h33d Ψ₁, hΨ₁coe]
    rw [hθ30.2.1 (tanBessel S.e s δ W) (divbarY S Ψ),
      ← integral_finsetSum _ (fun k _ => hI2 k),
      ← integral_sub hI1 (integrable_finsetSum _ fun k _ => hI2 k)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    simp only
    rw [hdivS, h33div θ Ψ (hθ.differentiable (by simp))
      (fun k => (hΨ k).1.differentiable (by simp)) x, mul_add, Finset.mul_sum]
    have : ∀ k, (tanBessel S.e s δ W : Cn n → ℂ) x * (dbarY S k θ x * Ψ k x) =
        (tanBessel S.e s δ W : Cn n → ℂ) x * (Ψ k x * dbarY S k θ x) := fun k => by ring
    simp only [this]
    ring
  have e3c : (∫ x, (tanBessel S.e s δ W : Cn n → ℂ) x * divbarYS S Ψ₁ x) =
      (∫ x, (W : Cn n → ℂ) x * tanBesselSchwartz S.e s δ (divbarYS S Ψ₁) x) := by
    have h1 := h39a W ((divbarYS S Ψ₁).toLp 2 volume)
    rw [← h40.1.2.1 (divbarYS S Ψ₁)] at h1
    calc _ = (∫ x, (tanBessel S.e s δ W : Cn n → ℂ) x *
            ((divbarYS S Ψ₁).toLp 2 volume : Cn n → ℂ) x) :=
          integral_congr_ae (by
            filter_upwards [(divbarYS S Ψ₁).coeFn_toLp 2 volume] with x hx
            rw [hx])
      _ = _ := h1
      _ = _ := integral_congr_ae (by
            filter_upwards [(tanBesselSchwartz S.e s δ (divbarYS S Ψ₁)).coeFn_toLp 2 volume]
              with x hx
            rw [hx])
  -- (4) node 52(i)
  have e4 := hR W Ψ₁
  rw [hΨ₁coe] at e4
  -- (5) node 57 for `K`, then 36 for `(W, F)` and 46(a)
  have e5 : (∫ x, (W : Cn n → ℂ) x * divbarYS S (k2TcCl S s δ Ψ₁) x) =
      -pair1 (k2TtildeStar S s δ F) (fun k y => θ y * Ψ k y) := by
    have hKB' : K ⊆ k2BallY G.toShearData p G.r := by
      rw [hG]
      exact hKB.trans (Set.image_mono (Metric.ball_subset_ball hr))
    have h57 := lem_18_27_57 G hK hKB'
    rw [hG] at h57
    obtain ⟨θ', -, -, -, V, -, -, -, h57'⟩ := h57
    obtain ⟨-, -, h57c, -⟩ := h57' η hη
    obtain ⟨t1, t2, t3⟩ := h57c (fun k => ⇑(k2TcCl S s δ Ψ₁ k))
      (fun k => (k2TcCl S s δ Ψ₁ k).smooth ⊤)
      (fun k y hy => (h50.1 η hη Ψ₁ hΨ₁η k y hy).1)
    rw [h33d, ← t3 W hWK, ← hΨ₁coe, ← h46.1 F Ψ₁, ← t2 F hFK,
      ((h36 W F).2.1 hWF).2 _ t1, neg_neg]
  -- (6) the left-hand side
  have L1 := c10 (mulForm θ (k2TtildeStar S s δ F) + mulForm θ (R W) +
    k2DbarYSmul S θ (tanBessel S.e s δ W)) Ψ hΨ0
  have L2 : pair1 (mulForm θ (k2TtildeStar S s δ F) + mulForm θ (R W) +
      k2DbarYSmul S θ (tanBessel S.e s δ W)) Ψ =
      pair1 (mulForm θ (k2TtildeStar S s δ F)) Ψ + pair1 (mulForm θ (R W)) Ψ +
        pair1 (k2DbarYSmul S θ (tanBessel S.e s δ W)) Ψ := by
    rw [k60_pair1_add _ _ _ hint, k60_pair1_add _ _ _ hint]
  have L3 := hθ30.2.2.2.2.1 (k2TtildeStar S s δ F) Ψ
  have L4 := hθ30.2.2.2.2.1 (R W) Ψ
  have L5 : pair1 (k2DbarYSmul S θ (tanBessel S.e s δ W)) Ψ =
      ∑ k, (∫ x, (tanBessel S.e s δ W : Cn n → ℂ) x * (dbarY S k θ x * Ψ k x)) := by
    rw [k2DbarYSmul, k2SmulL2, k2d_pair1_k2Form1]
    refine Finset.sum_congr rfl fun k _ => ?_
    obtain ⟨A, hA⟩ := hAd k
    exact (h30b (dbarY S k θ) A (hdθ k).1.continuous.aestronglyMeasurable hA).2.1 _ (Ψ k)
  linear_combination L1 + L2 + L3 + L4 + L5 + e3b + e3c - e4 + e5

end CConvexGromov.Paper
