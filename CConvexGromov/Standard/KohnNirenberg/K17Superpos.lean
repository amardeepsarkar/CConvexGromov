import CConvexGromov.Standard.KohnNirenberg.K17Char

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.17, part 3: superposition of characters

A coefficient `a(x) = ∫ c(ζ) χ_{ι ζ}(x) dν(ζ)` with `∫ |c(ζ)| (1+|ι ζ|)⁴ dν < ∞` satisfies the pairing
bounds `K17PairBound` with `K = 4π ∫ |c| (1+|ι ζ|)⁴` (Fubini against `⟪z, ·⟫`, and the bounds for a
single character).
* `k17_rep_schwartz`: a Schwartz function is such a superposition (`ν = volume` on `ℂⁿ`, `ι = id`,
 `c = 𝓕a`), by Fourier inversion;
* `k17_rep_inv`: a smooth `e`-invariant function vanishing for large `|x'|` is such a superposition
 over `ν = volume` on `ℝ^d ≅ e^⊥` (`ι` a linear isometry onto `e^⊥`, `c` the Fourier transform of the
 restriction to `e^⊥`), by Fourier inversion on `e^⊥`;
* `k17_pairBound_add`: the bounds add up along `a = a₀ + a₁ + a₂`; the constant `a₀` commutes with
 `Λ_δ`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace SchwartzMap ContDiff

variable {n : ℕ}

section Superpos

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]

omit [SFinite ν] in
theorem k17_norm_le_superpos {ι : Z → Cn n} {c : Z → ℂ} (_hcm : AEStronglyMeasurable c ν)
    (hc : Integrable (fun ζ => ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4) ν) {a : Cn n → ℂ}
    (ha : ∀ x, a x = ∫ ζ, c ζ * k3Char (ι ζ) x ∂ν) (x : Cn n) :
    ‖a x‖ ≤ ∫ ζ, ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4 ∂ν := by
  rw [ha]
  refine norm_integral_le_of_norm_le hc (Filter.Eventually.of_forall fun ζ => ?_)
  rw [norm_mul, k17_norm_k3Char, mul_one]
  exact le_mul_of_one_le_right (norm_nonneg _) (one_le_pow₀ (by linarith [norm_nonneg (ι ζ)]))

/-- Fubini: `⟪y, a u⟫ = ∫ c(ζ) ⟪y, χ_{ι ζ} u⟫ dν(ζ)`. -/
theorem k17_inner_mulFn_superpos {ι : Z → Cn n} (hι : Measurable ι) {c : Z → ℂ}
    (hcm : AEStronglyMeasurable c ν) (hc : Integrable (fun ζ => ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4) ν)
    {a : Cn n → ℂ} (hac : Continuous a) (ha : ∀ x, a x = ∫ ζ, c ζ * k3Char (ι ζ) x ∂ν)
    (y u : L2Fn n) :
    Integrable (fun ζ => c ζ * ⟪y, mulFn (k3Char (ι ζ)) u⟫_ℂ) ν ∧
      ⟪y, mulFn a u⟫_ℂ = ∫ ζ, c ζ * ⟪y, mulFn (k3Char (ι ζ)) u⟫_ℂ ∂ν := by
  have hM := k17_norm_le_superpos hcm hc ha
  have hb : ∀ ζ x, ‖k3Char (ι ζ) x‖ ≤ 1 := fun ζ x => (k17_norm_k3Char _ x).le
  set Φ : Cn n × Z → ℂ := fun p => (starRingEnd ℂ) ((y : Cn n → ℂ) p.1) *
    (c p.2 * k3Char (ι p.2) p.1) * (u : Cn n → ℂ) p.1 with hΦ
  have hΦm : AEStronglyMeasurable Φ (volume.prod ν) := by
    have h1 : AEStronglyMeasurable (fun p : Cn n × Z => (starRingEnd ℂ) ((y : Cn n → ℂ) p.1))
        (volume.prod ν) :=
      (Complex.continuous_conj.comp_aestronglyMeasurable (Lp.aestronglyMeasurable y)).comp_fst
    have h2 : AEStronglyMeasurable (fun p : Cn n × Z => k3Char (ι p.2) p.1) (volume.prod ν) :=
      (k17_continuous_k3Char.measurable.comp
        ((hι.comp measurable_snd).prodMk measurable_fst)).aestronglyMeasurable
    exact (h1.mul (hcm.comp_snd.mul h2)).mul (Lp.aestronglyMeasurable u).comp_fst
  have hP : Integrable (fun x => ‖(y : Cn n → ℂ) x‖ * ‖(u : Cn n → ℂ) x‖) volume :=
    (Lp.memLp y).norm.integrable_mul (Lp.memLp u).norm
  have hΦi : Integrable Φ (volume.prod ν) := by
    refine (hP.mul_prod hc).mono' hΦm (Filter.Eventually.of_forall fun p => ?_)
    simp only [hΦ, norm_mul, Complex.norm_conj]
    have h1 : (1 : ℝ) ≤ (1 + ‖ι p.2‖) ^ 4 := one_le_pow₀ (by linarith [norm_nonneg (ι p.2)])
    have h2 := hb p.2 p.1
    calc ‖(y : Cn n → ℂ) p.1‖ * (‖c p.2‖ * ‖k3Char (ι p.2) p.1‖) * ‖(u : Cn n → ℂ) p.1‖
        ≤ ‖(y : Cn n → ℂ) p.1‖ * (‖c p.2‖ * (1 + ‖ι p.2‖) ^ 4) * ‖(u : Cn n → ℂ) p.1‖ := by
          gcongr
          exact h2.trans h1
      _ = ‖(y : Cn n → ℂ) p.1‖ * ‖(u : Cn n → ℂ) p.1‖ * (‖c p.2‖ * (1 + ‖ι p.2‖) ^ 4) := by
          ring
  have hx : ∀ ζ, ∫ x, Φ (x, ζ) = c ζ * ⟪y, mulFn (k3Char (ι ζ)) u⟫_ℂ := by
    intro ζ
    rw [L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [coeFn_mulFn (k17_continuous_k3Char' (ι ζ)) (hb ζ) u] with x hx
    rw [hx, RCLike.inner_apply]
    simp only [hΦ]
    ring
  have hζ : ∀ x, ∫ ζ, Φ (x, ζ) ∂ν =
      (starRingEnd ℂ) ((y : Cn n → ℂ) x) * (a x * (u : Cn n → ℂ) x) := by
    intro x
    simp only [hΦ]
    rw [integral_mul_const, integral_const_mul, ha x]
    ring
  refine ⟨?_, ?_⟩
  · exact hΦi.integral_prod_right.congr (Filter.Eventually.of_forall hx)
  · have hswap := integral_integral_swap (f := fun x ζ => Φ (x, ζ)) hΦi
    rw [L2.inner_def]
    have e1 : ∫ x, ⟪(y : Cn n → ℂ) x, (mulFn a u : Cn n → ℂ) x⟫_ℂ =
        ∫ x, ∫ ζ, Φ (x, ζ) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_mulFn hac hM u] with x hx
      rw [hζ, hx, RCLike.inner_apply]
      ring
    rw [e1, hswap]
    exact integral_congr_ae (Filter.Eventually.of_forall hx)

end Superpos

/-- `Λ_δ` is symmetric. -/
theorem k17_tanBessel_symm (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ) (v w : L2Fn n) :
    ⟪tanBessel e s δ v, w⟫_ℂ = ⟪v, tanBessel e s δ w⟫_ℂ := by
  rw [k17_inner_eq_integral, k17_inner_eq_integral]
  refine integral_congr_ae ?_
  filter_upwards [k17_fourier_tanBessel e hs1 hδ v, k17_fourier_tanBessel e hs1 hδ w]
    with ξ h1 h2
  rw [h1, h2, map_mul, Complex.conj_ofReal]
  ring

section Superpos

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]

/-- `⟪z, [Λ_δ, a] w⟫ = ∫ c(ζ) ⟪z, [Λ_δ, χ_{ι ζ}] w⟫ dν(ζ)`. -/
theorem k17_inner_comm_superpos (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ)
    {ι : Z → Cn n} (hι : Measurable ι) {c : Z → ℂ}
    (hcm : AEStronglyMeasurable c ν) (hc : Integrable (fun ζ => ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4) ν)
    {a : Cn n → ℂ} (hac : Continuous a) (ha : ∀ x, a x = ∫ ζ, c ζ * k3Char (ι ζ) x ∂ν)
    (z w : L2Fn n) :
    ⟪z, tanCommutator e s δ a w⟫_ℂ =
      ∫ ζ, c ζ * ⟪z, tanCommutator e s δ (k3Char (ι ζ)) w⟫_ℂ ∂ν := by
  obtain ⟨hi1, he1⟩ := k17_inner_mulFn_superpos hι hcm hc hac ha (tanBessel e s δ z) w
  obtain ⟨hi2, he2⟩ := k17_inner_mulFn_superpos hι hcm hc hac ha z (tanBessel e s δ w)
  unfold tanCommutator
  rw [inner_sub_right, ← k17_tanBessel_symm e hs1 hδ, he1, he2, ← integral_sub hi1 hi2]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ζ => ?_)
  simp only
  rw [inner_sub_right, k17_tanBessel_symm e hs1 hδ, mul_sub]

omit [SFinite ν] in
lemma k17_norm_integral_superpos {ι : Z → Cn n} {c : Z → ℂ}
    (hc : Integrable (fun ζ => ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4) ν) {X : Z → ℂ} {B : ℝ}
    (hX : ∀ ζ, ‖X ζ‖ ≤ 4 * Real.pi * (1 + ‖ι ζ‖) ^ 4 * B) :
    ‖∫ ζ, c ζ * X ζ ∂ν‖ ≤ 4 * Real.pi * (∫ ζ, ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4 ∂ν) * B := by
  calc ‖∫ ζ, c ζ * X ζ ∂ν‖ ≤ ∫ ζ, ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4 * (4 * Real.pi * B) ∂ν := by
        refine norm_integral_le_of_norm_le (hc.mul_const _) (Filter.Eventually.of_forall
          fun ζ => ?_)
        rw [norm_mul]
        calc ‖c ζ‖ * ‖X ζ‖ ≤ ‖c ζ‖ * (4 * Real.pi * (1 + ‖ι ζ‖) ^ 4 * B) :=
              mul_le_mul_of_nonneg_left (hX ζ) (norm_nonneg _)
          _ = _ := by ring
    _ = _ := by
        rw [integral_mul_const]
        ring

/-- The pairing bounds for a superposition of characters. -/
theorem k17_pairBound_superpos {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {ι : Z → Cn n} (hι : Measurable ι) {c : Z → ℂ}
    (hcm : AEStronglyMeasurable c ν) (hc : Integrable (fun ζ => ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4) ν)
    {a : Cn n → ℂ} (hac : Continuous a) (ha : ∀ x, a x = ∫ ζ, c ζ * k3Char (ι ζ) x ∂ν) :
    K17PairBound e s a (4 * Real.pi * ∫ ζ, ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4 ∂ν) := by
  intro δ hδ
  have hform := k17_inner_comm_superpos e hs1 hδ hι hcm hc hac ha
  have hP := fun ζ => k17_pairBound_char he hs0 hs1 (ι ζ) δ hδ
  refine ⟨fun z w => ?_, fun v hv w F hF hT z => ?_, fun v hv w hT y z hz => ?_⟩
  · rw [hform]
    refine (k17_norm_integral_superpos hc (B := ‖z‖ * ‖w‖) fun ζ => ?_).trans
      (le_of_eq (by ring))
    exact ((hP ζ).1 z w).trans (le_of_eq (by ring))
  · rw [hform]
    refine (k17_norm_integral_superpos hc
      (B := ‖v‖ * ‖z‖ * Real.sqrt (tanNormSq e s w).toReal) fun ζ => ?_).trans
      (le_of_eq (by ring))
    exact ((hP ζ).2.1 v hv w F hF hT z).trans (le_of_eq (by ring))
  · rw [hform]
    refine (k17_norm_integral_superpos hc
      (B := ‖v‖ * ‖y‖ * Real.sqrt (tanNormSq e s w).toReal) fun ζ => ?_).trans
      (le_of_eq (by ring))
    exact ((hP ζ).2.2 v hv w hT y z hz).trans (le_of_eq (by ring))

end Superpos

lemma k17_one_add_pow_four_le (t : ℝ) (ht : 0 ≤ t) : (1 + t) ^ 4 ≤ 8 * (1 + t ^ 4) := by
  nlinarith [mul_nonneg (sq_nonneg (t - 1)) (by positivity : (0 : ℝ) ≤ 7 * t ^ 2 + 10 * t + 7)]

/-- Schwartz functions are integrable against `(1+|ζ|)⁴`. -/
lemma k17_integrable_schwartz_weight {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] (F : 𝓢(V, ℂ)) :
    Integrable (fun ζ => ‖F ζ‖ * (1 + ‖ζ‖) ^ 4) (volume : Measure V) := by
  have h0 := F.integrable_pow_mul (volume : Measure V) 0
  have h4 := F.integrable_pow_mul (volume : Measure V) 4
  have hFc := F.continuous
  refine ((h0.add h4).const_mul 8).mono' ?_ (Filter.Eventually.of_forall fun ζ => ?_)
  · exact (by fun_prop : Continuous fun ζ => ‖F ζ‖ * (1 + ‖ζ‖) ^ 4).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have := mul_le_mul_of_nonneg_left (k17_one_add_pow_four_le ‖ζ‖ (norm_nonneg ζ))
      (norm_nonneg (F ζ))
    simp only [Pi.add_apply, pow_zero, one_mul]
    nlinarith [norm_nonneg (F ζ)]

/-- A Schwartz function is a superposition of characters (Fourier inversion). -/
theorem k17_rep_schwartz (f : 𝓢(Cn n, ℂ)) :
    Integrable (fun ζ => ‖(𝓕 f : 𝓢(Cn n, ℂ)) ζ‖ * (1 + ‖ζ‖) ^ 4) ∧
      ∀ x, f x = ∫ ζ, (𝓕 f : 𝓢(Cn n, ℂ)) ζ * k3Char ζ x := by
  refine ⟨k17_integrable_schwartz_weight _, fun x => ?_⟩
  have h1 : f x = (𝓕⁻ (𝓕 f) : 𝓢(Cn n, ℂ)) x := by rw [fourierInv_fourier_eq]
  rw [h1, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
  congr 1
  funext ζ
  rw [Circle.smul_def, smul_eq_mul, k3Char, real_inner_comm, mul_comm]

/-- A smooth `e`-invariant function vanishing for large `|x'|` is a superposition of characters
of tangential frequency (Fourier inversion on `e^⊥ ≅ ℝ^d`). -/
theorem k17_rep_inv {e : Cn n} (he : ‖e‖ = 1) {a₁ : Cn n → ℂ} (hsm : ContDiff ℝ ∞ a₁)
    (hinv : ∀ (x : Cn n) (t : ℝ), a₁ (x + t • e) = a₁ x)
    (hR : ∃ R : ℝ, ∀ x, R ≤ ‖tanPart e x‖ → a₁ x = 0) :
    ∃ (d : ℕ) (ι : EuclideanSpace ℝ (Fin d) → Cn n) (c : EuclideanSpace ℝ (Fin d) → ℂ),
      Continuous ι ∧ Continuous c ∧ Integrable (fun ζ => ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4) ∧
        ∀ x, a₁ x = ∫ ζ, c ζ * k3Char (ι ζ) x := by
  obtain ⟨R, hR⟩ := hR
  set K : Submodule ℝ (Cn n) := (ℝ ∙ e)ᗮ with hK
  set d := Module.finrank ℝ K with hd
  let J : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] K := (stdOrthonormalBasis ℝ K).repr.symm
  let ιL : EuclideanSpace ℝ (Fin d) →L[ℝ] Cn n :=
    K.subtypeL.comp J.toLinearIsometry.toContinuousLinearMap
  have hιL : ∀ z, ιL z = (J z : Cn n) := fun z => rfl
  have hperp : ∀ z, inner ℝ (ιL z) e = 0 := by
    intro z
    have h := (J z).2
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at h
    rw [hιL, real_inner_comm]
    exact h
  have hnorm : ∀ z, ‖ιL z‖ = ‖z‖ := fun z => by
    rw [hιL]
    exact J.norm_map z
  have htan : ∀ z, tanPart e (ιL z) = ιL z := fun z => by
    unfold tanPart
    rw [hperp z, zero_smul, sub_zero]
  set b : EuclideanSpace ℝ (Fin d) → ℂ := fun z => a₁ (ιL z) with hb
  have hbsm : ContDiff ℝ ∞ b := hsm.comp ιL.contDiff
  have hbc : HasCompactSupport b := by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R)
      fun z hz => ?_
    rw [Metric.mem_closedBall, dist_zero_right, not_le] at hz
    exact hR (ιL z) (by rw [htan, hnorm]; exact hz.le)
  set bS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) := hbc.toSchwartzMap hbsm with hbS
  have hbS' : ∀ z, bS z = b z := fun z => rfl
  refine ⟨d, ιL, (𝓕 bS : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)), ιL.continuous, (𝓕 bS).continuous,
    ?_, fun x => ?_⟩
  · simp only [hnorm]
    exact k17_integrable_schwartz_weight _
  · have hmem : tanPart e x ∈ K := by
      rw [hK, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
      exact k17_inner_tanPart_e he x
    set p : EuclideanSpace ℝ (Fin d) := J.symm ⟨tanPart e x, hmem⟩ with hp
    have hιp : ιL p = tanPart e x := by
      rw [hιL, hp, LinearIsometryEquiv.apply_symm_apply]
    have h1 : a₁ x = bS p := by
      rw [hbS', hb]
      simp only
      rw [hιp]
      unfold tanPart
      rw [sub_eq_add_neg, ← neg_smul, hinv]
    have h2 : bS p = (𝓕⁻ (𝓕 bS) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) p := by
      rw [fourierInv_fourier_eq]
    rw [h1, h2, SchwartzMap.fourierInv_coe, Real.fourierInv_eq]
    congr 1
    funext ζ
    rw [Circle.smul_def, smul_eq_mul, mul_comm, k3Char]
    congr 3
    calc inner ℝ ζ p = inner ℝ (J ζ) (J p) := (LinearIsometryEquiv.inner_map_map J ζ p).symm
      _ = inner ℝ (ιL ζ) (ιL p) := by rw [hιL, hιL, Submodule.coe_inner]
      _ = inner ℝ (ιL ζ) x := by rw [hιp, k17_inner_tanPart (hperp ζ)]
      _ = inner ℝ x (ιL ζ) := real_inner_comm _ _

/-- The pairing bounds add up along `a = a₀ + a₁ + a₂`. -/
theorem k17_pairBound_add {e : Cn n} {s : ℝ} (_hs1 : s ≤ 1) {a a₁ a₂ : Cn n → ℂ} {a₀ : ℂ}
    (h1 : Continuous a₁) {M₁ : ℝ} (hM₁ : ∀ x, ‖a₁ x‖ ≤ M₁)
    (h2 : Continuous a₂) {M₂ : ℝ} (hM₂ : ∀ x, ‖a₂ x‖ ≤ M₂)
    (ha : ∀ x, a x = a₀ + a₁ x + a₂ x) {K₁ K₂ : ℝ}
    (hP₁ : K17PairBound e s a₁ K₁) (hP₂ : K17PairBound e s a₂ K₂) :
    K17PairBound e s a (K₁ + K₂) := by
  have hac : Continuous a := by
    have : a = fun x => a₀ + a₁ x + a₂ x := funext ha
    rw [this]
    exact (continuous_const.add h1).add h2
  have hM : ∀ x, ‖a x‖ ≤ ‖a₀‖ + M₁ + M₂ := fun x => by
    rw [ha]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add le_rfl (hM₁ x))) (hM₂ x))
  have hmul : ∀ g : L2Fn n, mulFn a g = a₀ • g + mulFn a₁ g + mulFn a₂ g := by
    intro g
    apply Lp.ext
    filter_upwards [coeFn_mulFn hac hM g, Lp.coeFn_add (a₀ • g + mulFn a₁ g) (mulFn a₂ g),
      Lp.coeFn_add (a₀ • g) (mulFn a₁ g), Lp.coeFn_smul a₀ g, coeFn_mulFn h1 hM₁ g,
      coeFn_mulFn h2 hM₂ g] with x e1 e2 e3 e4 e5 e6
    rw [e1, e2, Pi.add_apply, e3, Pi.add_apply, e4, Pi.smul_apply, e5, e6, ha, smul_eq_mul]
    ring
  intro δ hδ
  have hsplit : ∀ w, tanCommutator e s δ a w =
      tanCommutator e s δ a₁ w + tanCommutator e s δ a₂ w := by
    intro w
    unfold tanCommutator
    rw [hmul, hmul, map_add, map_add, map_smul]
    abel
  obtain ⟨h1a, h1b, h1c⟩ := hP₁ δ hδ
  obtain ⟨h2a, h2b, h2c⟩ := hP₂ δ hδ
  refine ⟨fun z w => ?_, fun v hv w F hF hT z => ?_, fun v hv w hT y z hz => ?_⟩
  · rw [hsplit, inner_add_right]
    refine (norm_add_le _ _).trans ?_
    linarith [h1a z w, h2a z w]
  · rw [hsplit, inner_add_right]
    refine (norm_add_le _ _).trans ?_
    linarith [h1b v hv w F hF hT z, h2b v hv w F hF hT z]
  · rw [hsplit, inner_add_right]
    refine (norm_add_le _ _).trans ?_
    linarith [h1c v hv w hT y z hz, h2c v hv w hT y z hz]

end CConvexGromov.Standard.KohnNirenberg
