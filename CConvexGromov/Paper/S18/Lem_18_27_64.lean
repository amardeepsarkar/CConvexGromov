import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_31
import CConvexGromov.Paper.S18.Lem_18_27_35

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.64 (K2.18 second part, `lem:K2-base-mul`): shrinking the cut-off

Kohn–Nirenberg boundary regularity step. Notation: `χ₁ = Ξ.χ₁`, `χ₂ = Ξ.χ₂` (the bundle of §2.1), `χ₁ w = mulForm Ξ.χ₁ w`,
`(Ďχ₁)^*·w = k2DbarYStarDot S Ξ.χ₁ w`, `(Ďχ₁)∧w = k2DbarYWedge S Ξ.χ₁ w`.

Proof (blueprint): `χ₁ w = χ₁ (χ₂ w)`, `(Ďχ₁)^*·w = (Ďχ₁)^*·(χ₂w)`, `(Ďχ₁)∧w = (Ďχ₁)∧(χ₂w)`
(35(b), 30(a)); then 31(b) with the `IsTanCoeff` functions `χ₁`, `conj ∘ Ď_kχ₁`, `Ď_kχ₁` (35(b)).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

/-- Node 18.27.64. There is `C ≥ 0` such that for every `w : L2Form n 1`:
`tanNormSqForm (χ₁ w) + tanNormSq ((Ďχ₁)^*·w) + tanNormSqForm ((Ďχ₁) ∧ w) ≤
ofReal C · tanNormSqForm (χ₂ w)`. -/
theorem lem_18_27_64 {n : ℕ} (S : ShearData n) (p : Cn n) (r : ℝ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (χ : Cn n → ℂ) (hχ : IsTestFn (Metric.ball p r) χ)
    (Ξ : K2Cutoffs S p r χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : L2Form n 1,
      tanNormSqForm S.e s (mulForm Ξ.χ₁ w) + tanNormSq S.e s (k2DbarYStarDot S Ξ.χ₁ w) +
          tanNormSqForm S.e s (k2DbarYWedge S Ξ.χ₁ w) ≤
        ENNReal.ofReal C * tanNormSqForm S.e s (mulForm Ξ.χ₂ w) := by
  -- 35(b): the cut-off identities and the `IsTanCoeff` facts.
  obtain ⟨-, -, hΞ⟩ := (lem_18_27_35 S p r).2 χ hχ
  obtain ⟨-, h12, -, -, hd2, ⟨-, ht1, ht2, -⟩, htd, -, -, -, hreal2, -⟩ := hΞ Ξ
  -- 30(a): composition of multiplications.
  have hcomp := (lem_18_27_30 S).1.2.2.1
  obtain ⟨M2, hM2⟩ := ht2.bounded
  have key : ∀ a : Cn n → ℂ, IsTanCoeff S.e a → (∀ y, a y * Ξ.χ₂ y = a y) → ∀ v : L2Fn n,
      mulFn a (mulFn Ξ.χ₂ v) = mulFn a v := by
    intro a ha hfa v
    obtain ⟨M, hM⟩ := ha.bounded
    rw [(hcomp a Ξ.χ₂ M M2 ha.continuous.aestronglyMeasurable hM
      ht2.continuous.aestronglyMeasurable hM2).1 v]
    congr 1
    funext y
    exact hfa y
  have hstar : ∀ (k : Fin n) (y : Cn n),
      star (dbarY S k Ξ.χ₁ y) * Ξ.χ₂ y = star (dbarY S k Ξ.χ₁ y) := by
    intro k y
    have h := congrArg star (hd2 k y)
    rwa [star_mul', hreal2 y] at h
  -- The three identities `X w = X (χ₂ w)`.
  have e1 : ∀ w : L2Form n 1, mulForm Ξ.χ₁ (mulForm Ξ.χ₂ w) = mulForm Ξ.χ₁ w := by
    intro w
    show WithLp.toLp 2 (fun I => mulFn Ξ.χ₁ ((mulForm Ξ.χ₂ w).ofLp I)) =
      WithLp.toLp 2 (fun I => mulFn Ξ.χ₁ (w.ofLp I))
    simp only [mulForm_ofLp, key Ξ.χ₁ ht1 h12]
  have e2 : ∀ w : L2Form n 1,
      k2DbarYStarDot S Ξ.χ₁ (mulForm Ξ.χ₂ w) = k2DbarYStarDot S Ξ.χ₁ w := by
    intro w
    unfold k2DbarYStarDot k2DotL2
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mulForm_ofLp, key _ (htd k).2.2.2.2.1 (hstar k)]
  have e3 : ∀ w : L2Form n 1,
      k2DbarYWedge S Ξ.χ₁ (mulForm Ξ.χ₂ w) = k2DbarYWedge S Ξ.χ₁ w := by
    intro w
    unfold k2DbarYWedge k2WedgeL2
    congr 1
    funext j k
    rw [mulForm_ofLp, mulForm_ofLp, key _ (htd j).2.1 (hd2 j), key _ (htd k).2.1 (hd2 k)]
  -- 31(b): the form-level bounds.
  obtain ⟨hb1, -, hb3⟩ := (lem_18_27_31 S hs0 hs1).2
  obtain ⟨C1, hC1, h1⟩ := hb1 Ξ.χ₁ ht1
  obtain ⟨C2, hC2, -, h2, -, -⟩ :=
    hb3 (fun k y => star (dbarY S k Ξ.χ₁ y)) (fun k => (htd k).2.2.2.2.1)
  obtain ⟨C3, hC3, -, -, h3, -⟩ := hb3 (fun k => dbarY S k Ξ.χ₁) (fun k => (htd k).2.1)
  refine ⟨C1 + C2 + C3, by positivity, fun w => ?_⟩
  rw [← e1 w, ← e2 w, ← e3 w]
  calc _ ≤ ENNReal.ofReal C1 * tanNormSqForm S.e s (mulForm Ξ.χ₂ w) +
          ENNReal.ofReal C2 * tanNormSqForm S.e s (mulForm Ξ.χ₂ w) +
          ENNReal.ofReal C3 * tanNormSqForm S.e s (mulForm Ξ.χ₂ w) :=
        add_le_add (add_le_add (h1 1 _) (h2 _)) (h3 _)
    _ = ENNReal.ofReal (C1 + C2 + C3) * tanNormSqForm S.e s (mulForm Ξ.χ₂ w) := by
        rw [ENNReal.ofReal_add (by positivity) hC3, ENNReal.ofReal_add hC1 hC2, add_mul, add_mul]

end CConvexGromov.Paper
