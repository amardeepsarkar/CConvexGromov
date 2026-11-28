import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_38
import CConvexGromov.Paper.S18.Lem_18_27_52
import CConvexGromov.Paper.S18.Lem_18_27_55
import CConvexGromov.Paper.S18.Lem_18_27_56
import CConvexGromov.Paper.S18.Lem_18_27_65
import CConvexGromov.Paper.S18.Lem_18_27_66
import CConvexGromov.Paper.S18.Lem_18_27_67
import CConvexGromov.Paper.S18.Lem_18_27_69
import CConvexGromov.Paper.S18.Lem_18_27_70

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.71 (K2.23, old node 23, `lem:K2-energy`): the energy estimate, uniform in `δ`

Kohn–Nirenberg boundary regularity step. `ǧ = S.push (g.ofLp default)`; the constant is chosen before `δ` and the triple.

Proof: steps (1)–(5). The operators `R, R₂, R₃` come from 52, 55,
56; the pairing of 70(a) against the `IsDbarStar` of 66 gives `⟨F^G, v⟫ = ⟨G_δ, γ^v⟩`; 69 bounds
`tanNormSqForm v`, which feeds 70(b) with `T = √C₆₉ (X + ‖f‖)`; 67 and 65 bound `X^v`; the quadratic
inequality `X² ≤ a‖f‖X + b‖f‖²` gives `X ≤ (a + b + 1)‖f‖` (helper `k71_quad`).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

/-- The quadratic inequality of step (5): `X² ≤ a F X + b F²` with `F, a, b ≥ 0` gives
`X ≤ (a + b + 1) F`. -/
theorem k71_quad {X F a b : ℝ} (hF : 0 ≤ F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : X ^ 2 ≤ a * F * X + b * F ^ 2) : X ≤ (a + b + 1) * F := by
  by_contra hc
  replace hc := not_le.mp hc
  have hXpos : 0 < X := lt_of_le_of_lt (by positivity) hc
  have h1 : (a + b + 1) * F * X < X * X := mul_lt_mul_of_pos_right hc hXpos
  have h2 : (b + 1) * F * ((a + b + 1) * F) ≤ (b + 1) * F * X :=
    mul_le_mul_of_nonneg_left hc.le (by positivity)
  have h3 : 0 ≤ (b + 1) * (a + b + 1) - b := by nlinarith [mul_nonneg ha hb, sq_nonneg b]
  have h4 : 0 ≤ F ^ 2 * ((b + 1) * (a + b + 1) - b) := mul_nonneg (sq_nonneg F) h3
  nlinarith

/-- Node 18.27.71. There is `C ≥ 0` such that for every `δ > 0` and every KN triple:
`‖M_{χ₂} Λ_δ (M_{χ₁} ǧ)‖ ≤ C ‖f‖`. -/
theorem lem_18_27_71 {n : ℕ} (hn : 1 ≤ n) (S : ShearData n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D) (p : Cn n) (r : ℝ)
    (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hsub : SubellipticEstimate D 0 s)
    (χ : Cn n → ℂ) (hχ : IsTestFn (Metric.ball p r) χ)
    (Ξ : K2Cutoffs S p r χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
        ‖mulFn Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ (S.push (g.ofLp default))))‖ ≤ C * ‖f‖ := by
  -- the constants (all chosen before `δ`)
  obtain ⟨CR, hCR, h52⟩ := lem_18_27_52 S hs0 hs1
  obtain ⟨C₂', hC₂, h55⟩ := lem_18_27_55 S hs0 hs1
  obtain ⟨C₃', hC₃, h56⟩ := lem_18_27_56 S hs0 hs1
  obtain ⟨C69, hC69, h69⟩ :=
    lem_18_27_69 hn S D hb hpc p r G hG hr hs0 hs1 hsub χ hχ Ξ CR C₂' C₃' hCR hC₂ hC₃
  obtain ⟨C70, hC70, h70⟩ := (lem_18_27_70 hn S D hb hpc p r G hG hr hs0 hs1 χ hχ Ξ).2 CR hCR
  obtain ⟨C67, hC67, h67⟩ := lem_18_27_67 S p r hs0 hs1 χ hχ Ξ CR hCR
  obtain ⟨C65, hC65, h65⟩ := lem_18_27_65 hn S D hb hpc p r G hG hr hs0 hs1 hsub χ hχ Ξ
  have ha0 : 0 ≤ C70 * Real.sqrt C69 + Real.sqrt (C67 * C65) := by positivity
  have hb0 : 0 ≤ C70 * Real.sqrt C69 := by positivity
  refine ⟨(C70 * Real.sqrt C69 + Real.sqrt (C67 * C65)) + C70 * Real.sqrt C69 + 1,
    by positivity, fun δ hδ f u g hT => ?_⟩
  -- the operators for this `δ`
  obtain ⟨R, hRi, hRb⟩ := h52 δ hδ
  obtain ⟨R₂, hR₂i, hR₂b⟩ := h55 δ hδ
  obtain ⟨R₃, hR₃i, hR₃b⟩ := h56 δ hδ
  obtain ⟨-, -, hvt⟩ := h69 δ hδ R R₂ R₃ hRi hRb hR₂i hR₂b hR₃i hR₃b f u g hT
  have h70a := (lem_18_27_70 hn S D hb hpc p r G hG hr hs0 hs1 χ hχ Ξ).1 δ hδ R hRi f u g hT
  obtain ⟨-, ⟨hu, -, -⟩, -, -, he, -⟩ := lem_18_27_38 S D hT
  have h66 := lem_18_27_66 S D hpc p r G hG hr hs0 hs1 hδ χ Ξ R hRi (S.pushForm u)
    (S.push (g.ofLp default)) hu he
  have hΩm : MeasurableSet (k2Omega S D) := (S.shear.isOpenMap D hpc.1).measurableSet
  have hcut := ((lem_18_27_30 S).2.2.1 D hΩm).2.2.1
  -- names
  set gY : L2Fn n := S.push (g.ofLp default) with hgY
  set uY : L2Form n 1 := S.pushForm u with huY
  set Gδ : L2Fn n := mulFn Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ gY)) with hGδ
  set Xv : L2Fn n := mulFn Ξ.χ₂ (ContinuousLinearMap.adjoint R (mulForm Ξ.χ₁ uY)) +
      mulFn Ξ.χ₂ (tanBessel S.e s δ (k2DbarYStarDot S Ξ.χ₁ uY)) +
      k2DbarYStarDot S Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY)) with hXv
  set v : L2Form n 1 := mulForm Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY)) with hv
  set X : ℝ := ‖Gδ‖ with hX
  -- (1) the pair `(G_δ, F^G)` tested against the `IsDbarStar` of `v` (66), S1, S6
  have hGsupp : SupportedIn D (S.pullForm (k2Form0 Gδ)) :=
    (k2d_supportedIn_pullForm_iff_image S).2 (fun _ => h70a.1)
  have hpair := h66.2.2.2.2 _ _ hGsupp h70a.2
  rw [k2d_inner_pullForm, k2d_inner_pullForm, k2_inner_zero] at hpair
  simp only [k2Form0_ofLp] at hpair
  -- (2) `X² ≤ ‖⟨F^G, v⟩‖ + X ‖X^v‖`
  have hX2 : X ^ 2 ≤ ‖⟪k2CutOmegaForm S D
            (mulForm Ξ.χ₂ (k2TtildeStar S s δ (mulForm Ξ.χ₁ (S.pushForm f) +
                k2DbarYSmul S Ξ.χ₁ gY)) +
              mulForm Ξ.χ₂ (R (mulFn Ξ.χ₁ gY)) +
              k2DbarYSmul S Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ gY))), v⟫_ℂ‖ + X * ‖Xv‖ := by
    have hsplit : Gδ = k2CutOmega S D (Gδ - Xv) + k2CutOmega S D Xv :=
      calc Gδ = k2CutOmega S D (Gδ - Xv) - (k2CutOmega S D (Gδ - Xv) - Gδ) := by abel
        _ = _ := by rw [h66.2.2.1, sub_neg_eq_add]
    have hinner : ⟪Gδ, Gδ⟫_ℂ = ⟪Gδ, k2CutOmega S D (Gδ - Xv)⟫_ℂ + ⟪Gδ, k2CutOmega S D Xv⟫_ℂ := by
      rw [← inner_add_right, ← hsplit]
    rw [hX, ← inner_self_eq_norm_sq (𝕜 := ℂ) Gδ, hinner, ← hpair, map_add]
    exact add_le_add (RCLike.re_le_norm _) (((RCLike.re_le_norm _).trans
      (norm_inner_le_norm _ _)).trans (mul_le_mul_of_nonneg_left (hcut Xv) (norm_nonneg _)))
  -- (3) 70(b) with `z = v`, `T = √C₆₉ (X + ‖f‖)`
  have hT' : tanNormSqForm S.e s v ≤ ENNReal.ofReal ((Real.sqrt C69 * (X + ‖f‖)) ^ 2) := by
    refine hvt.trans (le_of_eq ?_)
    congr 1
    rw [mul_pow, Real.sq_sqrt hC69]
  have h70b := h70 δ hδ R hRb f u g hT v h66.1 (Real.sqrt C69 * (X + ‖f‖)) (by positivity) hT'
  -- 67 and 65: `‖X^v‖ ≤ √(C₆₇ C₆₅) ‖f‖`
  have hXv : ‖Xv‖ ≤ Real.sqrt (C67 * C65) * ‖f‖ := by
    have e1 := h67 δ hδ R hRb uY
    have e2 := h65 f u g hT
    have e3 : ENNReal.ofReal (‖Xv‖ ^ 2) ≤ ENNReal.ofReal (C67 * (C65 * ‖f‖ ^ 2)) := by
      rw [ENNReal.ofReal_mul hC67]
      exact e1.trans (by gcongr)
    have e4 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 e3
    have e5 : ‖Xv‖ ^ 2 ≤ (Real.sqrt (C67 * C65) * ‖f‖) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 e5
  -- (4), (5) the quadratic inequality
  have hq : X ^ 2 ≤ (C70 * Real.sqrt C69 + Real.sqrt (C67 * C65)) * ‖f‖ * X +
      C70 * Real.sqrt C69 * ‖f‖ ^ 2 := by
    have hX0 : 0 ≤ X := norm_nonneg _
    have h1 := mul_le_mul_of_nonneg_left hXv hX0
    calc X ^ 2 ≤ _ := hX2
      _ ≤ C70 * ‖f‖ * (Real.sqrt C69 * (X + ‖f‖)) + X * (Real.sqrt (C67 * C65) * ‖f‖) :=
          add_le_add h70b h1
      _ = _ := by ring
  exact k71_quad (norm_nonneg _) ha0 hb0 hq

end CConvexGromov.Paper
