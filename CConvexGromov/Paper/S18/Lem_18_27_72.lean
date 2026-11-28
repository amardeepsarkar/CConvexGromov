import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S18.Lem_18_27_2
import CConvexGromov.Paper.S18.Lem_18_27_15
import CConvexGromov.Paper.S18.Lem_18_27_17
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_35
import CConvexGromov.Paper.S18.Lem_18_27_38
import CConvexGromov.Paper.S18.Lem_18_27_71

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.72 (K2.24, old node 24, `lem:K2-tan-g`): tangential regularity of the localized `g`

Kohn–Nirenberg boundary regularity step. `ǧ = S.push (g.ofLp default)`, `χ̌ = k2ChiY S χ`.

Proof: for `δ > 0`,
`Λ(M_{χ₁}ǧ) = M_{χ₂}Λ(M_{χ₁}ǧ) + M_{1−χ₂}[Λ,χ₁]ǧ` (30(a), 35(b): `(1−χ₂)χ₁ = 0`), so by 71, 17.1,
38(a) and N2 `‖Λ_δ(M_{χ₁}ǧ)‖ ≤ (C₇₁ + C₁₇C₂)‖f‖`; 15.12 passes to `tanNormSq`. Finally
`M_{χ̌}ǧ = M_{χ̌}(M_{χ₁}ǧ)` and 17.4 for `a = χ̌`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

/-- Node 18.27.72. There is `C ≥ 0` such that for every KN triple:
`tanNormSq e s (M_{χ₁} ǧ) ≤ ofReal (C ‖f‖²)` and `tanNormSq e s (M_{χ̌} ǧ) ≤ ofReal (C ‖f‖²)`. -/
theorem lem_18_27_72 {n : ℕ} (hn : 1 ≤ n) (S : ShearData n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D) (p : Cn n) (r : ℝ)
    (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hsub : SubellipticEstimate D 0 s) (χ : Cn n → ℂ)
    (hχ : IsTestFn (Metric.ball p r) χ) (Ξ : K2Cutoffs S p r χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
      tanNormSq S.e s (mulFn Ξ.χ₁ (S.push (g.ofLp default))) ≤ ENNReal.ofReal (C * ‖f‖ ^ 2) ∧
      tanNormSq S.e s (mulFn (k2ChiY S χ) (S.push (g.ofLp default))) ≤
        ENNReal.ofReal (C * ‖f‖ ^ 2) := by
  -- constants: 71, N2, 35(b), 17 (for `χ₁` and `χ̌`), 15.12, 30(a)
  obtain ⟨C71, hC71, h71⟩ := lem_18_27_71 hn S D hb hpc p r G hG hr hs0 hs1 hsub χ hχ Ξ
  obtain ⟨C2, hC2, h2⟩ := lem_18_27_2 hn D hb hpc
  obtain ⟨⟨hχYs, hχYc, -, -⟩, -, h35⟩ := (lem_18_27_35 S p r).2 χ hχ
  obtain ⟨hY1, -, h21, -, -, ⟨htY, ht1, -, -, -, -, -, -⟩, -, -, -, -, -, hnorm⟩ := h35 Ξ
  obtain ⟨C17, hC17, h17δ, -⟩ := lem_18_27_17 S.norm_e hs0.le hs1 ht1
  obtain ⟨C17', hC17', -, h17'⟩ := lem_18_27_17 S.norm_e hs0.le hs1 htY
  have h15 := (lem_18_27_15 S.norm_e hs0.le hs1).2.2.2
  have h30 := (lem_18_27_30 S).1
  have hc1 : Continuous Ξ.χ₁ := Ξ.smooth₁.continuous
  have hc2 : Continuous Ξ.χ₂ := Ξ.smooth₂.continuous
  have hc12 : Continuous fun y => 1 - Ξ.χ₂ y := continuous_const.sub hc2
  have hcY : Continuous (k2ChiY S χ) := hχYs.continuous
  obtain ⟨AY, hAY⟩ := hcY.bounded_above_of_compact_support hχYc
  set K : ℝ := (C71 + C17 * C2) ^ 2 with hK
  have hK0 : 0 ≤ K := sq_nonneg _
  refine ⟨K * (C17' + 1), by positivity, fun f u g hT => ?_⟩
  set gc : L2Fn n := S.push (g.ofLp default) with hgc
  have hgf : ‖gc‖ ≤ C2 * ‖f‖ := by
    rw [(lem_18_27_38 S D hT).1.2.2.2.2.2]
    exact (h2 f u g hT).2
  -- the bound uniform in `δ`
  have hδ : ∀ δ : ℝ, 0 < δ →
      ‖tanBessel S.e s δ (mulFn Ξ.χ₁ gc)‖ ≤ (C71 + C17 * C2) * ‖f‖ := by
    intro δ hδ
    set L := tanBessel S.e s δ (mulFn Ξ.χ₁ gc) with hLdef
    have hsplit : L = mulFn Ξ.χ₂ L + mulFn (fun y => 1 - Ξ.χ₂ y) L := by
      rw [← (h30.2.2.1 Ξ.χ₂ (fun y => 1 - Ξ.χ₂ y) 1 1 hc2.aestronglyMeasurable
        (fun y => (hnorm y).2.1) hc12.aestronglyMeasurable (fun y => (hnorm y).2.2)).2.1 L]
      have h1 : (fun y => Ξ.χ₂ y + (1 - Ξ.χ₂ y)) = fun _ => (1 : ℂ) := by funext y; ring
      rw [h1, h30.2.2.2.1]
    have hcomm : mulFn (fun y => 1 - Ξ.χ₂ y) L =
        mulFn (fun y => 1 - Ξ.χ₂ y) (tanCommutator S.e s δ Ξ.χ₁ gc) := by
      have hL : L = tanCommutator S.e s δ Ξ.χ₁ gc + mulFn Ξ.χ₁ (tanBessel S.e s δ gc) := by
        rw [tanCommutator, sub_add_cancel]
      obtain ⟨-, hadd, -⟩ := h30.2.1 (fun y => 1 - Ξ.χ₂ y) 1 hc12.aestronglyMeasurable
        (fun y => (hnorm y).2.2)
      have h0 : (fun y => (1 - Ξ.χ₂ y) * Ξ.χ₁ y) = fun _ => (0 : ℂ) := funext h21
      conv_lhs => rw [hL]
      rw [hadd, (h30.2.2.1 (fun y => 1 - Ξ.χ₂ y) Ξ.χ₁ 1 1 hc12.aestronglyMeasurable
        (fun y => (hnorm y).2.2) hc1.aestronglyMeasurable (fun y => (hnorm y).1)).1, h0,
        h30.2.2.2.2, add_zero]
    have hA : ‖mulFn Ξ.χ₂ L‖ ≤ C71 * ‖f‖ := h71 δ hδ f u g hT
    have hB : ‖mulFn (fun y => 1 - Ξ.χ₂ y) (tanCommutator S.e s δ Ξ.χ₁ gc)‖ ≤ C17 * C2 * ‖f‖ := by
      calc _ ≤ 1 * ‖tanCommutator S.e s δ Ξ.χ₁ gc‖ :=
            (h30.2.1 (fun y => 1 - Ξ.χ₂ y) 1 hc12.aestronglyMeasurable
              (fun y => (hnorm y).2.2)).1 _
        _ ≤ 1 * (C17 * ‖gc‖) := by gcongr; exact (h17δ δ hδ).1 gc
        _ ≤ C17 * C2 * ‖f‖ := by
          rw [one_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left hgf hC17
    calc ‖L‖ = ‖mulFn Ξ.χ₂ L + mulFn (fun y => 1 - Ξ.χ₂ y) L‖ := by rw [← hsplit]
      _ ≤ ‖mulFn Ξ.χ₂ L‖ + ‖mulFn (fun y => 1 - Ξ.χ₂ y) L‖ := norm_add_le _ _
      _ ≤ C71 * ‖f‖ + C17 * C2 * ‖f‖ := by rw [hcomm]; exact add_le_add hA hB
      _ = (C71 + C17 * C2) * ‖f‖ := by ring
  -- 15.12: pass to the tangential norm
  have hw : tanNormSq S.e s (mulFn Ξ.χ₁ gc) ≤ ENNReal.ofReal (K * ‖f‖ ^ 2) := by
    rw [h15]
    refine iSup₂_le fun δ hδ' => ENNReal.ofReal_le_ofReal ?_
    have h0 : 0 ≤ (C71 + C17 * C2) * ‖f‖ := by positivity
    calc ‖tanBessel S.e s δ (mulFn Ξ.χ₁ gc)‖ ^ 2 ≤ ((C71 + C17 * C2) * ‖f‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hδ δ hδ'.1) 2
      _ = K * ‖f‖ ^ 2 := by rw [hK]; ring
  have hKf : K * ‖f‖ ^ 2 ≤ K * (C17' + 1) * ‖f‖ ^ 2 := by
    have : 0 ≤ K * ‖f‖ ^ 2 := by positivity
    nlinarith
  -- `M_{χ̌}ǧ = M_{χ̌}(M_{χ₁}ǧ)` and 17.4 for `a = χ̌`
  have hYeq : mulFn (k2ChiY S χ) gc = mulFn (k2ChiY S χ) (mulFn Ξ.χ₁ gc) := by
    rw [(h30.2.2.1 (k2ChiY S χ) Ξ.χ₁ AY 1 hcY.aestronglyMeasurable hAY
      hc1.aestronglyMeasurable (fun y => (hnorm y).1)).1]
    congr 1
    funext y
    exact (hY1 y).symm
  refine ⟨hw.trans (ENNReal.ofReal_le_ofReal hKf), ?_⟩
  rw [hYeq]
  calc tanNormSq S.e s (mulFn (k2ChiY S χ) (mulFn Ξ.χ₁ gc))
      ≤ ENNReal.ofReal C17' * tanNormSq S.e s (mulFn Ξ.χ₁ gc) := h17' _
    _ ≤ ENNReal.ofReal C17' * ENNReal.ofReal (K * ‖f‖ ^ 2) := by gcongr
    _ = ENNReal.ofReal (C17' * (K * ‖f‖ ^ 2)) := (ENNReal.ofReal_mul hC17').symm
    _ ≤ ENNReal.ofReal (K * (C17' + 1) * ‖f‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ K * ‖f‖ ^ 2 := by positivity
        nlinarith

end CConvexGromov.Paper
