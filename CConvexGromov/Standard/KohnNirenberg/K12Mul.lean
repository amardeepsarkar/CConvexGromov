import CConvexGromov.Standard.KohnNirenberg.K12Translate
import CConvexGromov.Standard.KohnNirenberg.Mul
import CConvexGromov.Cited.Gagliardo

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Helpers for node 18.27.12: multiplication by a bounded Lipschitz function on `H^s`, `0 ≤ s ≤ 1`

Let `a` be continuous with `|a| ≤ M` and `|a(y) - a(x)| ≤ L |y - x|`, and `G = a f`.

* `lintegral_mulFn_sub_translate_le`: for every `h`,
 `∫ |G(x+h) - G(x)|² ≤ 2M² ∫ |f(x+h) - f(x)|² + 2 min(L|h|, 2M)² ‖f‖²`.
* `0 < s < 1`: integrate against `|h|^{-(2n+2s)}` and use `Cited.gagliardo_equiv`.
* `s = 1`: with `D_v g = ∫ ⟨v,ξ⟩² |𝓕g|²`, Plancherel turns `∫ |g(x+tv) - g(x)|²` into
 `∫ |e^{2πit⟨v,ξ⟩} - 1|² |𝓕g|²`, which lies between `16 t² D_v g` (for `|t⟨v,ξ⟩| ≤ 1/2`, via
 Fatou as `t → 0`) and `(2πt)² D_v g`. This gives `16 D_v G ≤ 8π²M² D_v f + 2L² ‖f‖²`, and
 `‖g‖²_{H¹} = ‖g‖² + ∑_j D_{b_j} g` for an orthonormal basis `b` of `ℝ²ⁿ`.
-/

namespace CConvexGromov.Standard.KohnNirenberg.K12

open CConvexGromov MeasureTheory FourierTransform Filter
open scoped ENNReal Real InnerProductSpace

variable {n : ℕ}

lemma enorm_sq_eq_ofReal (z : ℂ) : ‖z‖ₑ ^ 2 = ENNReal.ofReal (‖z‖ ^ 2) := by
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

lemma norm_mul_sub_mul_sq_le {M m : ℝ} (A B u w : ℂ) (hA : ‖A‖ ≤ M) (hAB : ‖A - B‖ ≤ m) :
    ‖A * u - B * w‖ ^ 2 ≤ 2 * M ^ 2 * ‖u - w‖ ^ 2 + 2 * m ^ 2 * ‖w‖ ^ 2 := by
  have h1 : A * u - B * w = A * (u - w) + (A - B) * w := by ring
  have h2 : ‖A * u - B * w‖ ≤ M * ‖u - w‖ + m * ‖w‖ := by
    rw [h1]
    calc ‖A * (u - w) + (A - B) * w‖ ≤ ‖A * (u - w)‖ + ‖(A - B) * w‖ := norm_add_le _ _
      _ = ‖A‖ * ‖u - w‖ + ‖A - B‖ * ‖w‖ := by rw [norm_mul, norm_mul]
      _ ≤ M * ‖u - w‖ + m * ‖w‖ := by gcongr
  have h4 : ‖A * u - B * w‖ ^ 2 ≤ (M * ‖u - w‖ + m * ‖w‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h2 2
  nlinarith [sq_nonneg (M * ‖u - w‖ - m * ‖w‖)]

/-- `‖a f‖² ≤ M² ‖f‖²`. -/
lemma ofReal_norm_mulFn_sq_le {a : Cn n → ℂ} (ha : Continuous a) {M : ℝ}
    (hM : ∀ x, ‖a x‖ ≤ M) (f : L2Fn n) :
    ENNReal.ofReal (‖mulFn a f‖ ^ 2) ≤ ENNReal.ofReal (M ^ 2) * ENNReal.ofReal (‖f‖ ^ 2) := by
  rw [← L2Fn.lintegral_enorm_sq, ← L2Fn.lintegral_enorm_sq,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc (∫⁻ x, ‖((mulFn a f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)
      = ∫⁻ x, ‖a x * ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [coeFn_mulFn ha hM f] with x hx
        rw [hx]
    _ ≤ _ := lintegral_mono fun x => by
        rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, ← ENNReal.ofReal_mul (sq_nonneg _),
          norm_mul, mul_pow]
        exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) (hM x) 2) (sq_nonneg _))

/-- `∫ |(af)(x+h) - (af)(x)|² dx ≤ 2M² ∫ |f(x+h) - f(x)|² dx + 2 min(L|h|, 2M)² ‖f‖²`. -/
lemma lintegral_mulFn_sub_translate_le {a : Cn n → ℂ} (ha : Continuous a) {M L : ℝ}
    (hM : ∀ x, ‖a x‖ ≤ M) (hLip : ∀ x y, ‖a y - a x‖ ≤ L * ‖y - x‖)
    (f : L2Fn n) (h : Cn n) :
    ∫⁻ x, ‖((mulFn a f : L2Fn n) : Cn n → ℂ) (x + h) - ((mulFn a f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2
      ≤ ENNReal.ofReal (2 * M ^ 2) *
          (∫⁻ x, ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)
        + ENNReal.ofReal (2 * min (L * ‖h‖) (2 * M) ^ 2) * ENNReal.ofReal (‖f‖ ^ 2) := by
  have hG := coeFn_mulFn ha hM f
  have hGs : (fun x => ((mulFn a f : L2Fn n) : Cn n → ℂ) (x + h)) =ᵐ[volume]
      fun x => a (x + h) * ((f : L2Fn n) : Cn n → ℂ) (x + h) :=
    (measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hG
  have hpt : ∀ x, ‖a (x + h) * ((f : L2Fn n) : Cn n → ℂ) (x + h) -
        a x * ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 ≤
      ENNReal.ofReal (2 * M ^ 2) *
          ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 +
        ENNReal.ofReal (2 * min (L * ‖h‖) (2 * M) ^ 2) * ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
    intro x
    have hAB : ‖a (x + h) - a x‖ ≤ min (L * ‖h‖) (2 * M) := by
      refine le_min ?_ ?_
      · simpa using hLip x (x + h)
      · calc ‖a (x + h) - a x‖ ≤ ‖a (x + h)‖ + ‖a x‖ := norm_sub_le _ _
          _ ≤ 2 * M := by linarith [hM (x + h), hM x]
    have := norm_mul_sub_mul_sq_le (a (x + h)) (a x) (((f : L2Fn n) : Cn n → ℂ) (x + h))
      (((f : L2Fn n) : Cn n → ℂ) x) (hM _) hAB
    rw [enorm_sq_eq_ofReal, enorm_sq_eq_ofReal, enorm_sq_eq_ofReal,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact ENNReal.ofReal_le_ofReal this
  calc _ = ∫⁻ x, ‖a (x + h) * ((f : L2Fn n) : Cn n → ℂ) (x + h) -
          a x * ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
        refine lintegral_congr_ae ?_
        filter_upwards [hG, hGs] with x h1 h2
        rw [h2, h1]
    _ ≤ ∫⁻ x, (ENNReal.ofReal (2 * M ^ 2) *
          ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 +
        ENNReal.ofReal (2 * min (L * ‖h‖) (2 * M) ^ 2) *
          ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) := lintegral_mono hpt
    _ = _ := by
        rw [lintegral_add_right' _ (((Lp.aestronglyMeasurable f).enorm.pow_const 2).const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, L2Fn.lintegral_enorm_sq]

/-! ### `0 < s < 1` -/

/-- The Gagliardo seminorm of `a f`: `[af]² ≤ 2M² [f]² + ‖f‖² ∫ 2 min(L|h|,2M)² |h|^{-(2n+2s)}`. -/
lemma gagliardo_mulFn_le {a : Cn n → ℂ} (ha : Continuous a) {M L : ℝ}
    (hM : ∀ x, ‖a x‖ ≤ M) (hLip : ∀ x y, ‖a y - a x‖ ≤ L * ‖y - x‖)
    (s : ℝ) (f : L2Fn n) :
    gagliardoSeminormSqFn s (mulFn a f) ≤
      ENNReal.ofReal (2 * M ^ 2) * gagliardoSeminormSqFn s f +
        ENNReal.ofReal (‖f‖ ^ 2) * ∫⁻ h : Cn n, ENNReal.ofReal (2 * min (L * ‖h‖) (2 * M) ^ 2) *
          ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := by
  unfold gagliardoSeminormSqFn
  have hK : ∀ g : L2Fn n, (∫⁻ h : Cn n, ∫⁻ x : Cn n,
      ‖((g : L2Fn n) : Cn n → ℂ) (x + h) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
        ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))) =
      ∫⁻ h : Cn n, (∫⁻ x : Cn n,
        ‖((g : L2Fn n) : Cn n → ℂ) (x + h) - ((g : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) *
          ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := fun g =>
    lintegral_congr fun h => lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
  rw [hK, hK]
  have hmeas : Measurable fun h : Cn n => ENNReal.ofReal (‖f‖ ^ 2) *
      (ENNReal.ofReal (2 * min (L * ‖h‖) (2 * M) ^ 2) *
        ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))) :=
    measurable_const.mul
      ((measurable_const.mul (((measurable_const.mul measurable_norm).min
        measurable_const).pow_const 2)).ennreal_ofReal.mul
        ((measurable_norm.pow_const _).ennreal_ofReal))
  calc _ ≤ ∫⁻ h : Cn n, (ENNReal.ofReal (2 * M ^ 2) * (∫⁻ x : Cn n,
          ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) +
          ENNReal.ofReal (2 * min (L * ‖h‖) (2 * M) ^ 2) * ENNReal.ofReal (‖f‖ ^ 2)) *
            ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) :=
        lintegral_mono fun h => by
          gcongr
          exact lintegral_mulFn_sub_translate_le ha hM hLip f h
    _ = ∫⁻ h : Cn n, (ENNReal.ofReal (2 * M ^ 2) * ((∫⁻ x : Cn n,
          ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) *
            ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s)))) +
          ENNReal.ofReal (‖f‖ ^ 2) * (ENNReal.ofReal (2 * min (L * ‖h‖) (2 * M) ^ 2) *
            ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))))) :=
        lintegral_congr fun h => by ring
    _ = _ := by
        rw [lintegral_add_right' _ hmeas.aemeasurable,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

theorem sobolev_mulFn_le_of_lt_one (hn : 1 ≤ n) {a : Cn n → ℂ} (ha : Continuous a) {M L : ℝ}
    (hM : ∀ x, ‖a x‖ ≤ M) (hL0 : 0 ≤ L) (hLip : ∀ x y, ‖a y - a x‖ ≤ L * ‖y - x‖)
    {s : ℝ} (hs : 0 < s ∧ s < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : L2Fn n,
      sobolevNormSqFn s 0 (mulFn a f) ≤ ENNReal.ofReal C * sobolevNormSqFn s 0 f := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  obtain ⟨A, c₁, c₂, -, hc₁, hc₂, -, hequiv⟩ := Cited.gagliardo_equiv hn s hs
  set I : ℝ≥0∞ := ∫⁻ h : Cn n, ENNReal.ofReal (2 * min (L * ‖h‖) (2 * M) ^ 2) *
    ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) with hI_def
  have hI : I < ⊤ := by
    refine lintegral_kernel_lt_top hs (c₁ := 2 * L ^ 2) (c₂ := 8 * M ^ 2) (by positivity)
      (by positivity) (fun h => ?_) (fun h => ?_)
    · have h0 : 0 ≤ min (L * ‖h‖) (2 * M) := le_min (by positivity) (by linarith)
      have := pow_le_pow_left₀ h0 (min_le_left (L * ‖h‖) (2 * M)) 2
      nlinarith
    · have h0 : 0 ≤ min (L * ‖h‖) (2 * M) := le_min (by positivity) (by linarith)
      have := pow_le_pow_left₀ h0 (min_le_right (L * ‖h‖) (2 * M)) 2
      nlinarith
  set B : ℝ := 3 * M ^ 2 + I.toReal + 1
  have hB : 0 < B := by positivity
  refine ⟨c₁⁻¹ * B * c₂, by positivity, fun f => ?_⟩
  set X : ℝ≥0∞ := ENNReal.ofReal (‖f‖ ^ 2)
  set Y : ℝ≥0∞ := gagliardoSeminormSqFn s f
  have hkey : ENNReal.ofReal c₁ * sobolevNormSqFn s 0 (mulFn a f) ≤ ENNReal.ofReal B * (X + Y) := by
    calc ENNReal.ofReal c₁ * sobolevNormSqFn s 0 (mulFn a f)
        ≤ ENNReal.ofReal (‖mulFn a f‖ ^ 2) + gagliardoSeminormSqFn s (mulFn a f) :=
          (hequiv (mulFn a f)).1
      _ ≤ ENNReal.ofReal (M ^ 2) * X + (ENNReal.ofReal (2 * M ^ 2) * Y + X * I) :=
          add_le_add (ofReal_norm_mulFn_sq_le ha hM f) (gagliardo_mulFn_le ha hM hLip s f)
      _ = ENNReal.ofReal (M ^ 2 + I.toReal) * X + ENNReal.ofReal (2 * M ^ 2) * Y := by
          rw [ENNReal.ofReal_add (sq_nonneg _) ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal hI.ne]
          ring
      _ ≤ ENNReal.ofReal B * X + ENNReal.ofReal B * Y := by
          gcongr
          · dsimp only [B]; linarith [sq_nonneg M]
          · dsimp only [B]; linarith [sq_nonneg M, ENNReal.toReal_nonneg (a := I)]
      _ = ENNReal.ofReal B * (X + Y) := (mul_add _ _ _).symm
  have hinv : ENNReal.ofReal c₁⁻¹ * ENNReal.ofReal c₁ = 1 := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.2 hc₁.le), inv_mul_cancel₀ hc₁.ne', ENNReal.ofReal_one]
  calc sobolevNormSqFn s 0 (mulFn a f)
      = ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal c₁ * sobolevNormSqFn s 0 (mulFn a f)) := by
        rw [← mul_assoc, hinv, one_mul]
    _ ≤ ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal B * (ENNReal.ofReal c₂ * sobolevNormSqFn s 0 f)) := by
        gcongr ENNReal.ofReal c₁⁻¹ * ?_
        refine hkey.trans ?_
        gcongr ENNReal.ofReal B * ?_
        exact (hequiv f).2
    _ = ENNReal.ofReal (c₁⁻¹ * B * c₂) * sobolevNormSqFn s 0 f := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring

/-! ### `s = 0` -/

theorem sobolev_mulFn_le_zero {a : Cn n → ℂ} (ha : Continuous a) {M : ℝ}
    (hM : ∀ x, ‖a x‖ ≤ M) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : L2Fn n,
      sobolevNormSqFn 0 0 (mulFn a f) ≤ ENNReal.ofReal C * sobolevNormSqFn 0 0 f := by
  refine ⟨M ^ 2 + 1, by positivity, fun f => ?_⟩
  rw [sobolevNormSqFn_zero_zero, sobolevNormSqFn_zero_zero]
  exact (ofReal_norm_mulFn_sq_le ha hM f).trans (by gcongr; linarith)

/-! ### `s = 1` -/

/-- `D_v g = ∫ ⟨v, ξ⟩² |𝓕g(ξ)|² dξ`. -/
noncomputable def dirSq (v : Cn n) (g : L2Fn n) : ℝ≥0∞ :=
  ∫⁻ ξ, ENNReal.ofReal ((@inner ℝ (Cn n) _ v ξ) ^ 2) *
    ‖((𝓕 g : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2

lemma lintegral_sub_translate_smul_le (v : Cn n) (t : ℝ) (f : L2Fn n) :
    ∫⁻ x, ‖((f : L2Fn n) : Cn n → ℂ) (x + t • v) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 ≤
      ENNReal.ofReal ((2 * π) ^ 2 * t ^ 2) * dirSq v f := by
  rw [lintegral_enorm_sub_translate_sq, dirSq, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun ξ => ?_
  rw [enorm_fourierPhase_sub_one_sq_eq_ofReal, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  gcongr
  calc ‖fourierPhase (t • v) ξ - 1‖ ^ 2
      ≤ (2 * π) ^ 2 * (@inner ℝ (Cn n) _ (t • v) ξ) ^ 2 :=
        norm_fourierPhase_sub_one_sq_le_inner _ _
    _ = (2 * π) ^ 2 * t ^ 2 * (@inner ℝ (Cn n) _ v ξ) ^ 2 := by
        rw [real_inner_smul_left]; ring

/-- `16 D_v(af) ≤ 8π²M² D_v f + 2L² ‖f‖²` for a unit vector `v`. -/
lemma dirSq_mulFn_le {a : Cn n → ℂ} (ha : Continuous a) {M L : ℝ}
    (hM : ∀ x, ‖a x‖ ≤ M) (hL0 : 0 ≤ L) (hLip : ∀ x y, ‖a y - a x‖ ≤ L * ‖y - x‖)
    {v : Cn n} (hv : ‖v‖ = 1) (f : L2Fn n) :
    ENNReal.ofReal 16 * dirSq v (mulFn a f) ≤
      ENNReal.ofReal (8 * π ^ 2 * M ^ 2) * dirSq v f +
        ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (‖f‖ ^ 2) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set G := mulFn a f with hG_def
  let F : ℕ → Cn n → ℝ≥0∞ := fun k ξ =>
    ENNReal.ofReal (((k : ℝ) + 1) ^ 2) *
      (‖fourierPhase (((k : ℝ) + 1)⁻¹ • v) ξ - 1‖ₑ ^ 2 *
        ‖((𝓕 G : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2)
  have hF_meas : ∀ k, AEMeasurable (F k) volume := fun k =>
    ((((continuous_fourierPhase _).sub continuous_const).measurable.enorm.pow_const
      2).aemeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 G : L2Fn n)).enorm.pow_const 2)).const_mul _
  have hupper : ∀ k : ℕ, ∫⁻ ξ, F k ξ ≤
      ENNReal.ofReal (8 * π ^ 2 * M ^ 2) * dirSq v f +
        ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (‖f‖ ^ 2) := by
    intro k
    set t : ℝ := ((k : ℝ) + 1)⁻¹ with ht_def
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ht : 0 < t := by positivity
    have hkt : ((k : ℝ) + 1) * t = 1 := mul_inv_cancel₀ hk0.ne'
    have hnorm : ‖t • v‖ = t := by rw [norm_smul, hv, mul_one, Real.norm_of_nonneg ht.le]
    have hm : 2 * min (L * ‖t • v‖) (2 * M) ^ 2 ≤ 2 * L ^ 2 * t ^ 2 := by
      rw [hnorm]
      have h0 : 0 ≤ min (L * t) (2 * M) := le_min (by positivity) (by linarith)
      have := pow_le_pow_left₀ h0 (min_le_left (L * t) (2 * M)) 2
      nlinarith
    have e1 : ENNReal.ofReal (8 * π ^ 2 * M ^ 2) = ENNReal.ofReal (((k : ℝ) + 1) ^ 2) *
        ENNReal.ofReal (2 * M ^ 2) * ENNReal.ofReal ((2 * π) ^ 2 * t ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : ((k : ℝ) + 1) ^ 2 * (2 * M ^ 2) * ((2 * π) ^ 2 * t ^ 2) =
          8 * π ^ 2 * M ^ 2 * (((k : ℝ) + 1) * t) ^ 2 := by ring
      rw [this, hkt]; ring
    have e2 : ENNReal.ofReal (2 * L ^ 2) = ENNReal.ofReal (((k : ℝ) + 1) ^ 2) *
        ENNReal.ofReal (2 * L ^ 2 * t ^ 2) := by
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have : ((k : ℝ) + 1) ^ 2 * (2 * L ^ 2 * t ^ 2) = 2 * L ^ 2 * (((k : ℝ) + 1) * t) ^ 2 := by
        ring
      rw [this, hkt]; ring
    calc ∫⁻ ξ, F k ξ
        = ENNReal.ofReal (((k : ℝ) + 1) ^ 2) * ∫⁻ ξ, ‖fourierPhase (t • v) ξ - 1‖ₑ ^ 2 *
            ‖((𝓕 G : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (((k : ℝ) + 1) ^ 2) * ∫⁻ x,
            ‖((G : L2Fn n) : Cn n → ℂ) (x + t • v) - ((G : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
          rw [lintegral_enorm_sub_translate_sq]
      _ ≤ ENNReal.ofReal (((k : ℝ) + 1) ^ 2) * (ENNReal.ofReal (2 * M ^ 2) *
            (ENNReal.ofReal ((2 * π) ^ 2 * t ^ 2) * dirSq v f) +
            ENNReal.ofReal (2 * L ^ 2 * t ^ 2) * ENNReal.ofReal (‖f‖ ^ 2)) := by
          gcongr
          refine (lintegral_mulFn_sub_translate_le ha hM hLip f (t • v)).trans ?_
          gcongr ENNReal.ofReal (2 * M ^ 2) * ?_ + ?_ * _
          · exact lintegral_sub_translate_smul_le v t f
          · exact ENNReal.ofReal_le_ofReal hm
      _ = _ := by
          rw [e1, e2]; ring
  have hlower : ∀ ξ, ENNReal.ofReal 16 * (ENNReal.ofReal ((@inner ℝ (Cn n) _ v ξ) ^ 2) *
      ‖((𝓕 G : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) ≤ liminf (fun k => F k ξ) atTop := by
    intro ξ
    refine Filter.le_liminf_of_le (h := ?_)
    filter_upwards [eventually_ge_atTop ⌈2 * |@inner ℝ (Cn n) _ v ξ|⌉₊] with k hk
    set x : ℝ := @inner ℝ (Cn n) _ v ξ with hx_def
    set t : ℝ := ((k : ℝ) + 1)⁻¹ with ht_def
    have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have ht : 0 < t := by positivity
    have hkt : ((k : ℝ) + 1) * t = 1 := mul_inv_cancel₀ hk0.ne'
    have hk' : 2 * |x| ≤ (k : ℝ) + 1 := by
      have h1 := Nat.le_ceil (2 * |x|)
      have h2 : ((⌈2 * |x|⌉₊ : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have hinner : @inner ℝ (Cn n) _ (t • v) ξ = t * x := real_inner_smul_left _ _ _
    have hsmall : |@inner ℝ (Cn n) _ (t • v) ξ| ≤ 1 / 2 := by
      rw [hinner, abs_mul, abs_of_pos ht]
      have : t * |x| * ((k : ℝ) + 1) = |x| := by
        calc t * |x| * ((k : ℝ) + 1) = |x| * (((k : ℝ) + 1) * t) := by ring
          _ = |x| := by rw [hkt, mul_one]
      nlinarith
    have hlow := sixteen_mul_sq_le_norm_fourierPhase_sub_one_sq hsmall
    rw [hinner] at hlow
    show _ ≤ ENNReal.ofReal (((k : ℝ) + 1) ^ 2) *
      (‖fourierPhase (t • v) ξ - 1‖ₑ ^ 2 * ‖((𝓕 G : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2)
    rw [enorm_fourierPhase_sub_one_sq_eq_ofReal, ← mul_assoc, ← mul_assoc,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    gcongr ENNReal.ofReal ?_ * _
    have : ((k : ℝ) + 1) ^ 2 * (16 * (t * x) ^ 2) = 16 * x ^ 2 * (((k : ℝ) + 1) * t) ^ 2 := by
      ring
    rw [hkt, one_pow, mul_one] at this
    rw [← this]
    exact mul_le_mul_of_nonneg_left hlow (by positivity)
  have hB : liminf (fun k => ∫⁻ ξ, F k ξ) atTop ≤
      ENNReal.ofReal (8 * π ^ 2 * M ^ 2) * dirSq v f +
        ENNReal.ofReal (2 * L ^ 2) * ENNReal.ofReal (‖f‖ ^ 2) :=
    Filter.liminf_le_of_frequently_le' (Frequently.of_forall hupper)
  calc ENNReal.ofReal 16 * dirSq v G
      = ∫⁻ ξ, ENNReal.ofReal 16 * (ENNReal.ofReal ((@inner ℝ (Cn n) _ v ξ) ^ 2) *
          ‖((𝓕 G : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ∫⁻ ξ, liminf (fun k => F k ξ) atTop := lintegral_mono hlower
    _ ≤ liminf (fun k => ∫⁻ ξ, F k ξ) atTop := lintegral_liminf_le' hF_meas
    _ ≤ _ := hB

/-- `‖g‖²_{H¹} = ‖g‖² + ∑_j D_{b_j} g` for the standard orthonormal basis `b` of `ℝ²ⁿ`. -/
lemma sobolevNormSqFn_one_eq (g : L2Fn n) :
    sobolevNormSqFn 1 0 g = ENNReal.ofReal (‖g‖ ^ 2) +
      ∑ j, dirSq ((stdOrthonormalBasis ℝ (Cn n)) j) g := by
  set b := stdOrthonormalBasis ℝ (Cn n)
  have hmeas : AEMeasurable (fun ξ => ‖((𝓕 g : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) volume :=
    (Lp.aestronglyMeasurable _).enorm.pow_const 2
  have hsum : ∀ ξ : Cn n, ‖ξ‖ ^ 2 = ∑ j, (@inner ℝ (Cn n) _ (b j) ξ) ^ 2 := by
    intro ξ
    rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner ξ ξ]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [real_inner_comm, sq]
  have h1 : ENNReal.ofReal (‖g‖ ^ 2) = ∫⁻ ξ, ‖((𝓕 g : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
    rw [L2Fn.lintegral_enorm_sq (𝓕 g : L2Fn n), MeasureTheory.Lp.norm_fourier_eq]
  have hcm : ∀ j, AEMeasurable (fun ξ : Cn n => ENNReal.ofReal ((@inner ℝ (Cn n) _ (b j) ξ) ^ 2) *
      ‖((𝓕 g : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) volume := fun j =>
    ((((continuous_const.inner continuous_id).pow 2 :
      Continuous fun ξ : Cn n => (@inner ℝ (Cn n) _ (b j) ξ) ^ 2).measurable).ennreal_ofReal
        ).aemeasurable.mul hmeas
  unfold sobolevNormSqFn dirSq
  rw [h1, ← lintegral_finsetSum' _ (fun j _ => hcm j), ← lintegral_add_left' hmeas]
  refine lintegral_congr fun ξ => ?_
  rw [sobolevWeight_zero_right, Real.rpow_one, hsum ξ,
    ENNReal.ofReal_add zero_le_one (Finset.sum_nonneg fun j _ => sq_nonneg _),
    ENNReal.ofReal_sum_of_nonneg (fun j _ => sq_nonneg _), add_mul, Finset.sum_mul,
    ENNReal.ofReal_one, one_mul]

theorem sobolev_mulFn_le_one {a : Cn n → ℂ} (ha : Continuous a) {M L : ℝ}
    (hM : ∀ x, ‖a x‖ ≤ M) (hL0 : 0 ≤ L) (hLip : ∀ x y, ‖a y - a x‖ ≤ L * ‖y - x‖) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : L2Fn n,
      sobolevNormSqFn 1 0 (mulFn a f) ≤ ENNReal.ofReal C * sobolevNormSqFn 1 0 f := by
  set b := stdOrthonormalBasis ℝ (Cn n)
  set c : ℝ := (8 * π ^ 2 * M ^ 2 + 2 * L ^ 2) / 16 with hc_def
  have hc : 0 ≤ c := by positivity
  refine ⟨M ^ 2 + (Module.finrank ℝ (Cn n) : ℝ) * c + 1, by positivity, fun f => ?_⟩
  set H := sobolevNormSqFn 1 0 f
  have hfH : ENNReal.ofReal (‖f‖ ^ 2) ≤ H := norm_sq_le_sobolevNormSqFn zero_le_one le_rfl f
  have hDH : ∀ j, dirSq (b j) f ≤ H := by
    intro j
    unfold dirSq
    simp only [H, sobolevNormSqFn]
    refine lintegral_mono fun ξ => ?_
    gcongr
    rw [sobolevWeight_zero_right, Real.rpow_one]
    have h1 : |@inner ℝ (Cn n) _ (b j) ξ| ≤ ‖b j‖ * ‖ξ‖ := abs_real_inner_le_norm _ _
    rw [b.orthonormal.1 j, one_mul] at h1
    have : (@inner ℝ (Cn n) _ (b j) ξ) ^ 2 ≤ ‖ξ‖ ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    linarith
  have hDG : ∀ j, dirSq (b j) (mulFn a f) ≤ ENNReal.ofReal c * H := by
    intro j
    have h := dirSq_mulFn_le ha hM hL0 hLip (b.orthonormal.1 j) f
    have h2 : ENNReal.ofReal 16 * dirSq (b j) (mulFn a f) ≤
        ENNReal.ofReal (8 * π ^ 2 * M ^ 2 + 2 * L ^ 2) * H := by
      refine h.trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
      gcongr
      exact hDH j
    calc dirSq (b j) (mulFn a f)
        = ENNReal.ofReal (1 / 16) * (ENNReal.ofReal 16 * dirSq (b j) (mulFn a f)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
      _ ≤ ENNReal.ofReal (1 / 16) * (ENNReal.ofReal (8 * π ^ 2 * M ^ 2 + 2 * L ^ 2) * H) := by
          gcongr
      _ = ENNReal.ofReal c * H := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num), hc_def]
          congr 2
          ring
  calc sobolevNormSqFn 1 0 (mulFn a f)
      = ENNReal.ofReal (‖mulFn a f‖ ^ 2) + ∑ j, dirSq (b j) (mulFn a f) := by
        rw [sobolevNormSqFn_one_eq]
    _ ≤ ENNReal.ofReal (M ^ 2) * H +
          ∑ _j : Fin (Module.finrank ℝ (Cn n)), ENNReal.ofReal c * H := by
        gcongr with j
        · exact (ofReal_norm_mulFn_sq_le ha hM f).trans (by gcongr)
        · exact hDG j
    _ = ENNReal.ofReal (M ^ 2 + (Module.finrank ℝ (Cn n) : ℝ) * c) * H := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ← ENNReal.ofReal_natCast, ← mul_assoc, ← ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ← add_mul, ← ENNReal.ofReal_add (sq_nonneg _) (by positivity)]
    _ ≤ ENNReal.ofReal (M ^ 2 + (Module.finrank ℝ (Cn n) : ℝ) * c + 1) * H := by
        gcongr ENNReal.ofReal ?_ * _
        linarith

end CConvexGromov.Standard.KohnNirenberg.K12
