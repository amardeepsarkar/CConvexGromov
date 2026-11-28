import CConvexGromov.Standard.KohnNirenberg.K13H1

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The shear on `H^s`, `0 ≤ s ≤ 1` (helper for node 18.27.13)

For shear data `S` with `Φ = S.shear` measure preserving and `K`-Lipschitz:
* `ShearData.hasFDerivAt_shear`: `DΦ(x) v = v - (Dh(x) v) e`;
 `ShearData.abs_fderiv_h_le`: `|Dh(x) v| ≤ (1 + K) ‖v‖`;
 `ShearData.fderiv_h_shear`: `Dh(Φ x) = Dh(x)` (`h` is invariant along `e`).
* `isWeakDeriv_pull`: `∂_v (w ∘ Φ) = F_v ∘ Φ - (∂_v h)(F_e ∘ Φ)` weakly.
* `sobolevNormSqFn_one_pull_le`: `‖w ∘ Φ‖²_{H¹} ≤ C ‖w‖²_{H¹}`.
* `sobolevNormSqFn_pull_le`: `‖w ∘ Φ‖²_{H^s} ≤ C ‖w‖²_{H^s}` for `0 ≤ s ≤ 1`.
* `ShearData.neg`: the data `(e, -h)`, whose shear is `Φ⁻¹`; `S.push = S.neg.pull`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform
open scoped ENNReal NNReal InnerProductSpace ContDiff

variable {n : ℕ}

namespace ShearData

/-- The shear data `(e, -h)`; its shear is the inverse shear of `(e, h)`. -/
def neg (S : ShearData n) : ShearData n where
  e := S.e
  h := fun x => -S.h x
  norm_e := S.norm_e
  smooth := S.smooth.neg
  invariant x t := by simp only [S.invariant]
  tanSupport := by
    obtain ⟨R, hR⟩ := S.tanSupport
    exact ⟨R, fun x hx => by simp only [hR x hx, neg_zero]⟩

lemma neg_shear_eq (S : ShearData n) : (S.neg.shear : Cn n → Cn n) = S.shear.symm := by
  funext y
  simp only [shear_apply, shear_symm_apply, neg, neg_smul, sub_neg_eq_add]

lemma push_eq_neg_pull (S : ShearData n) : S.push = S.neg.pull := by
  unfold push pull
  rw [neg_shear_eq]

lemma differentiable_h (S : ShearData n) : Differentiable ℝ S.h :=
  S.smooth.differentiable (by simp)

lemma contDiff_shear_symm (S : ShearData n) :
    ContDiff ℝ ∞ (S.shear.symm : Cn n → Cn n) := by
  have : (S.shear.symm : Cn n → Cn n) = fun y => y + S.h y • S.e := by
    funext y; rfl
  rw [this]
  exact contDiff_id.add (S.smooth.smul contDiff_const)

lemma hasFDerivAt_shear (S : ShearData n) (x : Cn n) :
    HasFDerivAt (S.shear : Cn n → Cn n)
      (ContinuousLinearMap.id ℝ (Cn n) - (fderiv ℝ S.h x).smulRight S.e) x := by
  have h1 : HasFDerivAt S.h (fderiv ℝ S.h x) x := (S.differentiable_h x).hasFDerivAt
  have h2 := (hasFDerivAt_id x).sub (h1.smul_const S.e)
  exact h2

lemma fderiv_shear_apply (S : ShearData n) (x v : Cn n) :
    fderiv ℝ (S.shear : Cn n → Cn n) x v = v - fderiv ℝ S.h x v • S.e := by
  rw [(S.hasFDerivAt_shear x).fderiv]
  simp

lemma abs_fderiv_h_le (S : ShearData n) {K : ℝ≥0} (hK : LipschitzWith K S.shear)
    (x v : Cn n) : |fderiv ℝ S.h x v| ≤ (1 + K) * ‖v‖ := by
  have h1 : ‖fderiv ℝ (S.shear : Cn n → Cn n) x‖ ≤ K := norm_fderiv_le_of_lipschitz ℝ hK
  have h2 : fderiv ℝ S.h x v • S.e = v - fderiv ℝ (S.shear : Cn n → Cn n) x v := by
    rw [fderiv_shear_apply, sub_sub_cancel]
  have h3 : |fderiv ℝ S.h x v| = ‖fderiv ℝ S.h x v • S.e‖ := by
    rw [norm_smul, S.norm_e, mul_one, Real.norm_eq_abs]
  rw [h3, h2]
  have h4 : ‖fderiv ℝ (S.shear : Cn n → Cn n) x v‖ ≤ K * ‖v‖ :=
    ((fderiv ℝ (S.shear : Cn n → Cn n) x).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
  have h5 := norm_sub_le v (fderiv ℝ (S.shear : Cn n → Cn n) x v)
  linarith

lemma fderiv_h_add_smul (S : ShearData n) (x : Cn n) (t : ℝ) :
    fderiv ℝ S.h (x + t • S.e) = fderiv ℝ S.h x := by
  have : (fun y => S.h (y + t • S.e)) = S.h := funext fun y => S.invariant y t
  rw [← fderiv_comp_add_right (t • S.e), this]

lemma fderiv_h_shear (S : ShearData n) (x : Cn n) :
    fderiv ℝ S.h (S.shear x) = fderiv ℝ S.h x := by
  rw [shear_apply, sub_eq_add_neg, ← neg_smul, fderiv_h_add_smul]

end ShearData

/-- A differentiable function invariant along `e` has zero derivative along `e`. -/
lemma fderiv_apply_eq_zero_of_invariant {f : Cn n → ℂ} (hf : Differentiable ℝ f) {e : Cn n}
    (hinv : ∀ (y : Cn n) (t : ℝ), f (y + t • e) = f y) (y : Cn n) : fderiv ℝ f y e = 0 := by
  have h1 : HasDerivAt (fun t : ℝ => f (y + t • e)) (fderiv ℝ f y e) 0 := by
    have hl : HasDerivAt (fun t : ℝ => y + t • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have hy : y + (0 : ℝ) • e = y := by simp
    have := (hf (y + (0 : ℝ) • e)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hl
    rw [hy] at this
    exact this
  have h2 : HasDerivAt (fun t : ℝ => f (y + t • e)) 0 0 := by
    have : (fun t : ℝ => f (y + t • e)) = fun _ => f y := funext fun t => hinv y t
    rw [this]
    exact hasDerivAt_const _ _
  exact h1.unique h2

lemma integrable_l2_mul_cc (f : L2Fn n) {ψ : Cn n → ℂ} (hψ : Continuous ψ)
    (hc : HasCompactSupport ψ) : Integrable (fun x => (f : Cn n → ℂ) x * ψ x) volume :=
  (Lp.memLp f).integrable_mul (hψ.memLp_of_hasCompactSupport (p := 2) hc)

/-- The chain rule for weak derivatives under the shear `Φ = S.shear`:
`∂_v (w ∘ Φ) = F_v ∘ Φ - (∂_v h) (F_e ∘ Φ)`. -/
theorem isWeakDeriv_pull (S : ShearData n) (hmp : MeasurePreserving S.shear volume volume)
    {K : ℝ≥0} (hK : LipschitzWith K S.shear) (v : Cn n) {w Fv Fe : L2Fn n}
    (hv : IsWeakDeriv v w Fv) (he : IsWeakDeriv S.e w Fe) :
    IsWeakDeriv v (S.pull w)
      (S.pull Fv - mulFn (fun x => ((fderiv ℝ S.h x v : ℝ) : ℂ)) (S.pull Fe)) := by
  intro φ hφ hφc
  set Φ := S.shear with hΦ
  have hemb : MeasurableEmbedding Φ := Φ.toMeasurableEquiv.measurableEmbedding
  set g : Cn n → ℂ := fun x => ((fderiv ℝ S.h x v : ℝ) : ℂ) with hg
  have hgc : ContDiff ℝ ∞ g := by
    have h1 : ContDiff ℝ ∞ (fderiv ℝ S.h) := (contDiff_infty_iff_fderiv.mp S.smooth).2
    exact Complex.ofRealCLM.contDiff.comp (h1.clm_apply contDiff_const)
  have hgd : Differentiable ℝ g := hgc.differentiable (by simp)
  have hgΦ : ∀ x, g (Φ x) = g x := fun x => by
    simp only [hg, hΦ, S.fderiv_h_shear]
  have hginv : ∀ (y : Cn n) (t : ℝ), g (y + t • S.e) = g y := fun y t => by
    simp only [hg, S.fderiv_h_add_smul]
  have hge : ∀ y, fderiv ℝ g y S.e = 0 := fderiv_apply_eq_zero_of_invariant hgd hginv
  have hgb : ∀ x, ‖g x‖ ≤ (1 + K) * ‖v‖ := fun x => by
    simp only [hg, Complex.norm_real, Real.norm_eq_abs]
    exact S.abs_fderiv_h_le hK x v
  -- the test function transported by `Φ⁻¹`
  set ψ : Cn n → ℂ := φ ∘ Φ.symm with hψdef
  have hψ : ContDiff ℝ ∞ ψ := hφ.comp S.contDiff_shear_symm
  have hψc : HasCompactSupport ψ := hφc.comp_homeomorph Φ.symm
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  have hφψ : ∀ x, φ x = ψ (Φ x) := fun x => by simp [hψdef]
  have hgψ : ContDiff ℝ ∞ (fun y => g y * ψ y) := hgc.mul hψ
  have hgψc : HasCompactSupport (fun y => g y * ψ y) := hψc.mul_left
  have hψ1 : ∀ u : Cn n, Continuous fun y => fderiv ℝ ψ y u := fun u =>
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hψ1c : ∀ u : Cn n, HasCompactSupport fun y => fderiv ℝ ψ y u := fun u =>
    (hψc.fderiv ℝ).comp_left (g := fun L : Cn n →L[ℝ] ℂ => L u) (by simp)
  -- derivative of `φ = ψ ∘ Φ`
  have hdφ : ∀ x, fderiv ℝ φ x v = fderiv ℝ ψ (Φ x) v - g x * fderiv ℝ ψ (Φ x) S.e := by
    intro x
    have hφeq : φ = ψ ∘ Φ := funext hφψ
    rw [hφeq, fderiv_comp x (hψd _) (S.hasFDerivAt_shear x).differentiableAt,
      ContinuousLinearMap.comp_apply, S.fderiv_shear_apply, map_sub, map_smul,
      Complex.real_smul]
  -- the two pieces on the target side
  set A : Cn n → ℂ := fun y => (w : Cn n → ℂ) y * fderiv ℝ ψ y v with hA
  set B : Cn n → ℂ := fun y => (w : Cn n → ℂ) y * fderiv ℝ (fun z => g z * ψ z) y S.e
    with hB
  have hBe : ∀ y, B y = (w : Cn n → ℂ) y * (g y * fderiv ℝ ψ y S.e) := fun y => by
    simp only [hB]
    congr 1
    have e := fderiv_fun_mul (𝕜 := ℝ) (hgd y) (hψd y)
    rw [e]
    simp [smul_eq_mul, hge y]
  have hAi : Integrable A volume := integrable_l2_mul_cc w (hψ1 v) (hψ1c v)
  have hBi : Integrable B volume := by
    have : B = fun y => (w : Cn n → ℂ) y * (g y * fderiv ℝ ψ y S.e) := funext hBe
    rw [this]
    exact integrable_l2_mul_cc w (hgd.continuous.mul (hψ1 S.e)) (hψ1c S.e).mul_left
  have hAΦ : Integrable (fun x => A (Φ x)) volume := (hmp.integrable_comp_emb hemb).mpr hAi
  have hBΦ : Integrable (fun x => B (Φ x)) volume := (hmp.integrable_comp_emb hemb).mpr hBi
  -- left side
  have hL : ∫ x, ((S.pull w : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x v =
      -(∫ y, (Fv : Cn n → ℂ) y * ψ y) + ∫ y, (Fe : Cn n → ℂ) y * (g y * ψ y) := by
    have e1 : ∫ x, ((S.pull w : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x v =
        ∫ x, (A (Φ x) - B (Φ x)) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_compL2 hmp w] with x hx
      have hx' : ((S.pull w : L2Fn n) : Cn n → ℂ) x = (w : Cn n → ℂ) (Φ x) := hx
      rw [hx', hdφ, hBe, hA, hgΦ]
      ring
    rw [e1, integral_sub hAΦ hBΦ, hmp.integral_comp hemb A, hmp.integral_comp hemb B]
    rw [hv ψ hψ hψc, he _ hgψ hgψc]
    ring
  -- right side
  have hR : ∫ x, ((S.pull Fv - mulFn g (S.pull Fe) : L2Fn n) : Cn n → ℂ) x * φ x =
      (∫ y, (Fv : Cn n → ℂ) y * ψ y) - ∫ y, (Fe : Cn n → ℂ) y * (g y * ψ y) := by
    have i1 : Integrable (fun y => (Fv : Cn n → ℂ) y * ψ y) volume :=
      integrable_l2_mul_cc Fv hψ.continuous hψc
    have i2 : Integrable (fun y => (Fe : Cn n → ℂ) y * (g y * ψ y)) volume :=
      integrable_l2_mul_cc Fe hgψ.continuous hgψc
    have i1' : Integrable (fun x => (Fv : Cn n → ℂ) (Φ x) * ψ (Φ x)) volume :=
      (hmp.integrable_comp_emb hemb).mpr i1
    have i2' : Integrable (fun x => (Fe : Cn n → ℂ) (Φ x) * (g (Φ x) * ψ (Φ x))) volume :=
      (hmp.integrable_comp_emb hemb).mpr i2
    have c1 : ∫ y, (Fv : Cn n → ℂ) y * ψ y = ∫ x, (Fv : Cn n → ℂ) (Φ x) * ψ (Φ x) :=
      (hmp.integral_comp hemb (fun y => (Fv : Cn n → ℂ) y * ψ y)).symm
    have c2 : ∫ y, (Fe : Cn n → ℂ) y * (g y * ψ y) =
        ∫ x, (Fe : Cn n → ℂ) (Φ x) * (g (Φ x) * ψ (Φ x)) :=
      (hmp.integral_comp hemb (fun y => (Fe : Cn n → ℂ) y * (g y * ψ y))).symm
    rw [c1, c2, ← integral_sub i1' i2']
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (S.pull Fv) (mulFn g (S.pull Fe)), coeFn_compL2 hmp Fv,
      coeFn_compL2 hmp Fe, coeFn_mulFn hgd.continuous hgb (S.pull Fe)] with x h1 h2 h3 h4
    have h2' : ((S.pull Fv : L2Fn n) : Cn n → ℂ) x = (Fv : Cn n → ℂ) (Φ x) := h2
    have h3' : ((S.pull Fe : L2Fn n) : Cn n → ℂ) x = (Fe : Cn n → ℂ) (Φ x) := h3
    rw [h1, Pi.sub_apply, h4, h2', h3', hφψ, hgΦ]
    ring
  rw [hL, hR]
  ring

lemma ShearData.norm_pull (S : ShearData n) (hmp : MeasurePreserving S.shear volume volume)
    (w : L2Fn n) : ‖S.pull w‖ = ‖w‖ :=
  norm_compL2 hmp w

/-- `s = 1`: `‖w ∘ Φ‖²_{H¹} ≤ C ‖w‖²_{H¹}`. -/
theorem sobolevNormSqFn_one_pull_le (S : ShearData n)
    (hmp : MeasurePreserving S.shear volume volume) {K : ℝ≥0} (hK : LipschitzWith K S.shear) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : L2Fn n,
      sobolevNormSqFn 1 0 (S.pull w) ≤ ENNReal.ofReal C * sobolevNormSqFn 1 0 w := by
  let b := stdOrthonormalBasis ℝ (Cn n)
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (Fintype.card (Fin (Module.finrank ℝ (Cn n))) : ℝ) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, M = 1 + (K : ℝ) := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = 4 * Real.pi ^ 2 := ⟨_, rfl⟩
  have hd0 : 0 ≤ d := by rw [hd]; positivity
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hc0 : 0 < c := by rw [hc]; positivity
  have hC : 0 < 1 + d * (2 * c + 2 * M ^ 2 * c) :=
    add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg hd0 (by nlinarith [mul_nonneg (sq_nonneg M) hc0.le]))
  refine ⟨1 + d * (2 * c + 2 * M ^ 2 * c), hC, fun w => ?_⟩
  by_cases hw : sobolevNormSqFn 1 0 w = ⊤
  · rw [hw, ENNReal.mul_top (by simpa using hC)]
    exact le_top
  set N := (sobolevNormSqFn 1 0 w).toReal with hNdef
  have hN : sobolevNormSqFn 1 0 w = ENNReal.ofReal N := (ENNReal.ofReal_toReal hw).symm
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  -- weak derivatives of `w` in unit directions
  have key : ∀ a : Cn n, ‖a‖ = 1 → ∃ F : L2Fn n, IsWeakDeriv a w F ∧ ‖F‖ ^ 2 ≤ c * N := by
    intro a ha
    obtain ⟨F, hF, hFb⟩ := exists_isWeakDeriv_of_sobolev_one a hw
    refine ⟨F, hF, ?_⟩
    rw [hN, ha, one_pow, mul_one, ← hc, ← ENNReal.ofReal_mul hc0.le] at hFb
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hFb
  obtain ⟨Fe, hFe, hFeb⟩ := key S.e S.norm_e
  choose F hF hFb using fun i => key (b i) (b.orthonormal.1 i)
  let G : Fin (Module.finrank ℝ (Cn n)) → L2Fn n := fun i =>
    S.pull (F i) - mulFn (fun x => ((fderiv ℝ S.h x (b i) : ℝ) : ℂ)) (S.pull Fe)
  have hG : ∀ i, IsWeakDeriv (b i) (S.pull w) (G i) := fun i =>
    isWeakDeriv_pull S hmp hK (b i) (hF i) hFe
  have hGb : ∀ i, ‖G i‖ ^ 2 ≤ 2 * c * N + 2 * M ^ 2 * (c * N) := by
    intro i
    have hg : ∀ x, ‖((fderiv ℝ S.h x (b i) : ℝ) : ℂ)‖ ≤ M := fun x => by
      rw [Complex.norm_real, Real.norm_eq_abs, hM]
      have := S.abs_fderiv_h_le hK x (b i)
      rwa [b.orthonormal.1 i, mul_one] at this
    have hgc : Continuous fun x => ((fderiv ℝ S.h x (b i) : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp
        ((S.smooth.continuous_fderiv (by simp)).clm_apply continuous_const)
    have h1 : ‖G i‖ ≤ ‖F i‖ + M * ‖Fe‖ := by
      refine (norm_sub_le _ _).trans (add_le_add (le_of_eq (S.norm_pull hmp _)) ?_)
      refine (norm_mulFn_le hgc hg _).trans (le_of_eq ?_)
      rw [S.norm_pull hmp]
    have h2 : ‖G i‖ ^ 2 ≤ 2 * ‖F i‖ ^ 2 + 2 * M ^ 2 * ‖Fe‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖F i‖ - M * ‖Fe‖)]
    have h3 := hFb i
    nlinarith [mul_le_mul_of_nonneg_left hFeb (sq_nonneg M)]
  have hw2 : ‖w‖ ^ 2 ≤ N := by
    have := sobolevNormSqFn_mono_s (zero_le_one' ℝ) 0 w
    rw [sobolevNormSqFn_zero_zero, hN] at this
    exact (ENNReal.ofReal_le_ofReal_iff hN0).mp this
  have hsum : ∑ i, ‖G i‖ ^ 2 ≤ d * (2 * c * N + 2 * M ^ 2 * (c * N)) := by
    calc ∑ i, ‖G i‖ ^ 2 ≤ ∑ _i : Fin (Module.finrank ℝ (Cn n)),
          (2 * c * N + 2 * M ^ 2 * (c * N)) := Finset.sum_le_sum fun i _ => hGb i
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hd]
  refine (sobolevNormSqFn_one_le_of_isWeakDeriv b hG).trans ?_
  rw [S.norm_pull hmp, hN, ← ENNReal.ofReal_mul hC.le]
  apply ENNReal.ofReal_le_ofReal
  nlinarith

/-- `‖w ∘ Φ‖²_{H^s} ≤ C ‖w‖²_{H^s}` for `0 ≤ s ≤ 1`, for a measure-preserving Lipschitz
shear `Φ`. -/
theorem sobolevNormSqFn_pull_le (hn : 1 ≤ n) (S : ShearData n)
    (hmp : MeasurePreserving S.shear volume volume) {K : ℝ≥0} (hK : LipschitzWith K S.shear)
    {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ w : L2Fn n,
      sobolevNormSqFn s 0 (S.pull w) ≤ ENNReal.ofReal C * sobolevNormSqFn s 0 w := by
  rcases hs0.eq_or_lt with rfl | hs0'
  · refine ⟨1, one_pos, fun w => ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    exact le_of_eq (sobolevNormSqFn_zero_compL2 hmp w)
  rcases hs1.eq_or_lt with rfl | hs1'
  · exact sobolevNormSqFn_one_pull_le S hmp hK
  · exact sobolevNormSqFn_compL2_le_of_lt_one hn ⟨hs0', hs1'⟩ S.shear hmp hK

end CConvexGromov.Standard.KohnNirenberg
