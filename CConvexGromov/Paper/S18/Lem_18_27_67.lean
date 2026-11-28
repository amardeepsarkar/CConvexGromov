import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Standard.KohnNirenberg.K2Coords
import CConvexGromov.Standard.KohnNirenberg.K2Coeff
import CConvexGromov.Paper.S18.Lem_18_27_15
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_35
import CConvexGromov.Paper.S18.Lem_18_27_49
import CConvexGromov.Paper.S18.Lem_18_27_64

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.67 (K2.19 bound, `lem:K2-dbarstar-v-bound`): the remainder of `∂̄*v`

Kohn–Nirenberg boundary regularity step. `X^v := M_{χ₂} R†(χ₁ǔ) + M_{χ₂} Λ((Ďχ₁)^*·ǔ) + (Ďχ₂)^*·T̃(χ₁ǔ)` (see node 66).
"`R` admissible with constant `C_R`" is used only through its bound
`ofReal ‖R† z‖² ≤ ofReal C_R · tanNormSqForm z` (the pairing identity 52(i) is not needed here and
is not assumed).

Proof (blueprint): `‖X^v‖² ≤ 3(‖R†(χ₁ǔ)‖² + ‖Λ((Ďχ₁)^*·ǔ)‖² + n A²‖T̃(χ₁ǔ)‖²)` (30(a), `|χ₂| ≤ 1`,
`A := sup |Ďχ₂|`); the three terms are bounded by `C_R tanNormSqForm(χ₁ǔ)`, `tanNormSq((Ďχ₁)^*·ǔ)`
(15.δ5), `C₄₉ tanNormSqForm(χ₁ǔ)` (49); then 64.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

/-- `‖(Ďθ)^*·z‖² ≤ n A² ‖z‖²` when `|conj Ď_kθ| ≤ A` for all `k` (30(a,d), `‖z‖² = Σ_k ‖z_k‖²`). -/
theorem k67_starDot_norm_sq {n : ℕ} (S : ShearData n) (θ : Cn n → ℂ) (A : ℝ)
    (hmeas : ∀ k, AEStronglyMeasurable (fun y => star (dbarY S k θ y)) volume)
    (hA : ∀ k y, ‖star (dbarY S k θ y)‖ ≤ A) (z : L2Form n 1) :
    ‖k2DbarYStarDot S θ z‖ ^ 2 ≤ n * A ^ 2 * ‖z‖ ^ 2 := by
  have h30 := lem_18_27_30 S
  have hsum := (h30.2.2.2 0 le_rfl).2.2.2.2.2.1
  unfold k2DbarYStarDot k2DotL2
  calc ‖∑ k, mulFn (fun y => star (dbarY S k θ y)) (z.ofLp (singleIdx k))‖ ^ 2
      ≤ ((Finset.univ : Finset (Fin n)).card : ℝ) *
          ∑ k, ‖mulFn (fun y => star (dbarY S k θ y)) (z.ofLp (singleIdx k))‖ ^ 2 :=
        hsum (Fin n) Finset.univ _
    _ ≤ n * ∑ k, A ^ 2 * ‖z.ofLp (singleIdx k)‖ ^ 2 := by
        rw [Finset.card_univ, Fintype.card_fin]
        gcongr with k
        have hk := (h30.1.2.1 _ A (hmeas k) (hA k)).1 (z.ofLp (singleIdx k))
        calc ‖mulFn (fun y => star (dbarY S k θ y)) (z.ofLp (singleIdx k))‖ ^ 2
            ≤ (A * ‖z.ofLp (singleIdx k)‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hk 2
          _ = A ^ 2 * ‖z.ofLp (singleIdx k)‖ ^ 2 := by ring
    _ = n * A ^ 2 * ‖z‖ ^ 2 := by rw [k2_norm_sq_one, ← Finset.mul_sum, mul_assoc]

/-- Node 18.27.67. For every `C_R ≥ 0` there is `C ≥ 0` such that for every `δ > 0`, every `R` with
`ofReal ‖R† z‖² ≤ ofReal C_R · tanNormSqForm z` and every `ǔ`:
`ofReal ‖X^v‖² ≤ ofReal C · tanNormSqForm e s (χ₂ ǔ)`. -/
theorem lem_18_27_67 {n : ℕ} (S : ShearData n) (p : Cn n) (r : ℝ) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (χ : Cn n → ℂ) (hχ : IsTestFn (Metric.ball p r) χ)
    (Ξ : K2Cutoffs S p r χ) :
    ∀ CR : ℝ, 0 ≤ CR → ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ R : L2Fn n →L[ℂ] L2Form n 1,
      (∀ z : L2Form n 1, ENNReal.ofReal (‖ContinuousLinearMap.adjoint R z‖ ^ 2) ≤
        ENNReal.ofReal CR * tanNormSqForm S.e s z) →
      ∀ uY : L2Form n 1,
        ENNReal.ofReal (‖mulFn Ξ.χ₂ (ContinuousLinearMap.adjoint R (mulForm Ξ.χ₁ uY)) +
            mulFn Ξ.χ₂ (tanBessel S.e s δ (k2DbarYStarDot S Ξ.χ₁ uY)) +
            k2DbarYStarDot S Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ uY))‖ ^ 2) ≤
          ENNReal.ofReal C * tanNormSqForm S.e s (mulForm Ξ.χ₂ uY) := by
  intro CR hCR
  obtain ⟨C64, hC64, h64⟩ := lem_18_27_64 S p r hs0 hs1 χ hχ Ξ
  obtain ⟨C49, hC49, h49⟩ := (lem_18_27_49 S p hs0 hs1).1
  have h35 := ((lem_18_27_35 S p r).2 χ hχ).2.2 Ξ
  have h30 := lem_18_27_30 S
  -- `A := sup_k sup_y |conj Ď_kχ₂|`
  have hcoeff : ∀ k : Fin n, IsTanCoeff S.e (fun y => star (dbarY S k Ξ.χ₂ y)) :=
    fun k => (h35.2.2.2.2.2.2.1 k).2.2.2.2.2
  have hmeas : ∀ k, AEStronglyMeasurable (fun y => star (dbarY S k Ξ.χ₂ y)) volume :=
    fun k => (hcoeff k).continuous.aestronglyMeasurable
  obtain ⟨A, hA0, hA⟩ : ∃ A : ℝ, 0 ≤ A ∧ ∀ k y, ‖star (dbarY S k Ξ.χ₂ y)‖ ≤ A := by
    choose M hM using fun k => (hcoeff k).bounded
    refine ⟨∑ k, |M k|, Finset.sum_nonneg fun k _ => abs_nonneg _, fun k y => ?_⟩
    exact (hM k y).trans ((le_abs_self _).trans
      (Finset.single_le_sum (f := fun k => |M k|) (fun k _ => abs_nonneg _) (Finset.mem_univ k)))
  have hχ₂ : ∀ y, ‖Ξ.χ₂ y‖ ≤ 1 := fun y => (h35.2.2.2.2.2.2.2.2.2.2.2 y).2.1
  have hχ₂m : AEStronglyMeasurable Ξ.χ₂ volume := Ξ.smooth₂.continuous.aestronglyMeasurable
  have hK0 : 0 ≤ n * A ^ 2 * C49 := mul_nonneg (by positivity) hC49
  set K : ℝ := CR + 1 + n * A ^ 2 * C49 with hK
  have hKnn : 0 ≤ K := by rw [hK]; linarith
  refine ⟨3 * K * C64, mul_nonneg (mul_nonneg (by norm_num) hKnn) hC64,
    fun δ hδ R hRb uY => ?_⟩
  set y := mulForm Ξ.χ₁ uY with hy
  set w := k2DbarYStarDot S Ξ.χ₁ uY with hw
  set X1 := mulFn Ξ.χ₂ (ContinuousLinearMap.adjoint R y) with hX1
  set X2 := mulFn Ξ.χ₂ (tanBessel S.e s δ w) with hX2
  set X3 := k2DbarYStarDot S Ξ.χ₂ (k2Ttilde S s δ y) with hX3
  -- the real inequality (30(a), `|χ₂| ≤ 1`, the helper for `(Ďχ₂)^*·`)
  have hreal : ‖X1 + X2 + X3‖ ^ 2 ≤
      3 * (‖ContinuousLinearMap.adjoint R y‖ ^ 2 + ‖tanBessel S.e s δ w‖ ^ 2 +
        n * A ^ 2 * ‖k2Ttilde S s δ y‖ ^ 2) := by
    have ha : ‖X1‖ ≤ ‖ContinuousLinearMap.adjoint R y‖ := by
      simpa using (h30.1.2.1 Ξ.χ₂ 1 hχ₂m hχ₂).1 (ContinuousLinearMap.adjoint R y)
    have hb : ‖X2‖ ≤ ‖tanBessel S.e s δ w‖ := by
      simpa using (h30.1.2.1 Ξ.χ₂ 1 hχ₂m hχ₂).1 (tanBessel S.e s δ w)
    have hc : ‖X3‖ ^ 2 ≤ n * A ^ 2 * ‖k2Ttilde S s δ y‖ ^ 2 :=
      k67_starDot_norm_sq S Ξ.χ₂ A hmeas hA (k2Ttilde S s δ y)
    have ha2 := pow_le_pow_left₀ (norm_nonneg _) ha 2
    have hb2 := pow_le_pow_left₀ (norm_nonneg _) hb 2
    have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_add₃_le : ‖X1 + X2 + X3‖ ≤ _) 2
    have h3 : (‖X1‖ + ‖X2‖ + ‖X3‖) ^ 2 ≤ 3 * (‖X1‖ ^ 2 + ‖X2‖ ^ 2 + ‖X3‖ ^ 2) := by
      nlinarith [sq_nonneg (‖X1‖ - ‖X2‖), sq_nonneg (‖X2‖ - ‖X3‖), sq_nonneg (‖X1‖ - ‖X3‖)]
    linarith
  -- the three bounds: admissibility of `R`, 15.δ5, 49; then 64
  have e1 := hRb y
  have e2 : ENNReal.ofReal (‖tanBessel S.e s δ w‖ ^ 2) ≤ tanNormSq S.e s w :=
    ((lem_18_27_15 S.norm_e hs0.le hs1).1 δ hδ).2.2.2.2.1 w
  have e3 := h49 δ hδ y
  have e4 : tanNormSqForm S.e s y + tanNormSq S.e s w ≤
      ENNReal.ofReal C64 * tanNormSqForm S.e s (mulForm Ξ.χ₂ uY) := le_self_add.trans (h64 uY)
  have hK1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by rw [hK]; linarith)
  have hKa : ENNReal.ofReal CR + ENNReal.ofReal (n * A ^ 2) * ENNReal.ofReal C49 ≤
      ENNReal.ofReal K := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add hCR hK0]
    exact ENNReal.ofReal_le_ofReal (by rw [hK]; linarith)
  have hr1 : (0 : ℝ) ≤ ‖ContinuousLinearMap.adjoint R y‖ ^ 2 := by positivity
  have hr2 : (0 : ℝ) ≤ ‖tanBessel S.e s δ w‖ ^ 2 := by positivity
  have hr3 : (0 : ℝ) ≤ ‖k2Ttilde S s δ y‖ ^ 2 := by positivity
  have hnA : (0 : ℝ) ≤ n * A ^ 2 := by positivity
  calc ENNReal.ofReal (‖X1 + X2 + X3‖ ^ 2)
      ≤ ENNReal.ofReal (3 * (‖ContinuousLinearMap.adjoint R y‖ ^ 2 + ‖tanBessel S.e s δ w‖ ^ 2 +
          n * A ^ 2 * ‖k2Ttilde S s δ y‖ ^ 2)) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal 3 * (ENNReal.ofReal (‖ContinuousLinearMap.adjoint R y‖ ^ 2) +
          ENNReal.ofReal (‖tanBessel S.e s δ w‖ ^ 2) +
          ENNReal.ofReal (n * A ^ 2) * ENNReal.ofReal (‖k2Ttilde S s δ y‖ ^ 2)) := by
        rw [ENNReal.ofReal_mul (show (0 : ℝ) ≤ 3 by norm_num),
          ENNReal.ofReal_add (add_nonneg hr1 hr2) (mul_nonneg hnA hr3),
          ENNReal.ofReal_add hr1 hr2, ENNReal.ofReal_mul hnA]
    _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal CR * tanNormSqForm S.e s y + tanNormSq S.e s w +
          ENNReal.ofReal (n * A ^ 2) * (ENNReal.ofReal C49 * tanNormSqForm S.e s y)) := by
        gcongr
    _ = ENNReal.ofReal 3 * ((ENNReal.ofReal CR + ENNReal.ofReal (n * A ^ 2) *
          ENNReal.ofReal C49) * tanNormSqForm S.e s y + tanNormSq S.e s w) := by ring
    _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal K * tanNormSqForm S.e s y +
          ENNReal.ofReal K * tanNormSq S.e s w) := by
        gcongr ENNReal.ofReal 3 * ?_
        exact add_le_add (by gcongr) (le_mul_of_one_le_left (by simp) hK1)
    _ = ENNReal.ofReal 3 * (ENNReal.ofReal K * (tanNormSqForm S.e s y + tanNormSq S.e s w)) := by
        ring
    _ ≤ ENNReal.ofReal 3 * (ENNReal.ofReal K *
          (ENNReal.ofReal C64 * tanNormSqForm S.e s (mulForm Ξ.χ₂ uY))) := by
        gcongr
    _ = ENNReal.ofReal (3 * K * C64) * tanNormSqForm S.e s (mulForm Ξ.χ₂ uY) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hKnn),
          ENNReal.ofReal_mul (show (0 : ℝ) ≤ 3 by norm_num)]
        ring

end CConvexGromov.Paper
