import CConvexGromov.Paper.S18.Lem_18_27_14
import CConvexGromov.Paper.S18.Lem_18_27_17
import CConvexGromov.Paper.S18.Lem_18_27_39
import CConvexGromov.Paper.S18.Lem_18_27_40
import CConvexGromov.Paper.S18.Lem_18_27_41

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Transposes, adjoints and the uniform bound of `K`, node 18.27.42 (K2.8₀ part 2 + K2.8, `lem:K2-K`)

`K_{a,v} = k2K S.e s δ a v = K'_{a,v} − [Λ, ∂_v a]` (§2.6), `K'_{a,v} = k2KPrime S.e s δ a v`;
for `X ∈ 𝒳`: `K_{a,X} = k2KDir S.e s δ a X`, `K'_{a,X} = k2KPrimeDir S.e s δ a X`, `X a = X.onCoeff S.e a`,
`X̄ = X.bar`; `ā = fun x => star (a x)`.

Bilinear pairings `(∫ f g)` (transposes, (a), (b)) keep `X`; sesquilinear pairings `⟪·,·⟫_ℂ`
(adjoints, (c)) take `ā` and `X̄`. In (d) the constant is chosen after `v` (resp. `X`) and before `δ`
(c7), and is `≥ 1`, so the bound is `⊤ ≤ ⊤` exactly when `tanNormSq S.e s w = ⊤`, and a genuine bound
otherwise.

Proof (blueprint, with c6, c7): (e) from 41(c), 40(a),(c); (a) from 41(a) (`IsWeakDeriv` against a
Schwartz test), 39(b), 40(a) and (e); (b) from (a) by density of `𝓢` in `L²` and fixed-`δ` boundedness
(41(b), 17.1); (c) from (b) for `ā`, 41(d), 39(c) and `conj ∘ ∂_v a = ∂_v ā`; (d) from 41(e), 17.1 for
`∂_v a` and 14.2; (f) by linearity in the direction (`[Λ, ·]` is linear in bounded coefficients).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap LineDeriv

section K42Helpers

variable {n : ℕ}

/-! ### Pairings, `toLp`, linearity -/

/-- The bilinear pairing as an inner product, linear in the left factor: `∫ f g = ⟪ḡ, f⟫`. -/
lemma k42_int_eq_inner (f g : L2Fn n) :
    (∫ x, (f : Cn n → ℂ) x * (g : Cn n → ℂ) x) = ⟪star g, f⟫_ℂ := by
  rw [← k27_integral_mul_eq_inner]
  exact integral_congr_ae (Filter.Eventually.of_forall fun x => mul_comm _ _)

lemma k42_int_toLp (f : L2Fn n) (φ : 𝓢(Cn n, ℂ)) :
    (∫ x, (f : Cn n → ℂ) x * ((φ.toLp 2 volume : L2Fn n) : Cn n → ℂ) x) =
      ∫ x, (f : Cn n → ℂ) x * φ x :=
  integral_congr_ae (by filter_upwards [φ.coeFn_toLp 2 volume] with x hx; rw [hx])

lemma k42_int_sub_left (f f' g : L2Fn n) :
    (∫ x, ((f - f' : L2Fn n) : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
      (∫ x, (f : Cn n → ℂ) x * (g : Cn n → ℂ) x) - ∫ x, (f' : Cn n → ℂ) x * (g : Cn n → ℂ) x := by
  simp only [k42_int_eq_inner, inner_sub_right]

lemma k42_int_add_right (f g g' : L2Fn n) :
    (∫ x, (f : Cn n → ℂ) x * ((g + g' : L2Fn n) : Cn n → ℂ) x) =
      (∫ x, (f : Cn n → ℂ) x * (g : Cn n → ℂ) x) + ∫ x, (f : Cn n → ℂ) x * (g' : Cn n → ℂ) x := by
  simp only [k27_integral_mul_eq_inner, inner_add_right]

lemma k42_toLp_add (φ ψ : 𝓢(Cn n, ℂ)) :
    (φ + ψ).toLp 2 volume = (φ.toLp 2 volume : L2Fn n) + ψ.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_add φ ψ

lemma k42_toLp_sub (φ ψ : 𝓢(Cn n, ℂ)) :
    (φ - ψ).toLp 2 volume = (φ.toLp 2 volume : L2Fn n) - ψ.toLp 2 volume :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_sub φ ψ

lemma k42_toLp_smul (c : ℂ) (φ : 𝓢(Cn n, ℂ)) :
    (c • φ).toLp 2 volume = c • (φ.toLp 2 volume : L2Fn n) :=
  (SchwartzMap.toLpCLM ℂ ℂ 2 volume).map_smul c φ

/-- `[Λ,a]` is a continuous linear operator on `L²` (C3: `a` bounded, so `mulFn a = mulLinf a`). -/
lemma k42_tanComm_clm {e : Cn n} {s δ : ℝ} {a : Cn n → ℂ} (ha : IsTanCoeff e a) :
    ∃ L : L2Fn n →L[ℂ] L2Fn n, ∀ w, L w = tanCommutator e s δ a w := by
  obtain ⟨A, hA⟩ := ha.bounded
  refine ⟨tanBessel e s δ ∘L mulLinf a - mulLinf a ∘L tanBessel e s δ, fun w => ?_⟩
  simp only [tanCommutator, sub_apply, ContinuousLinearMap.comp_apply,
    k17_mulFn_eq_mulLinf ha.continuous hA]

/-- c6(ii): `M_{c a + d b} = c M_a + d M_b` for bounded continuous coefficients. -/
lemma k42_mulFn_lin {e : Cn n} {a b : Cn n → ℂ} (ha : IsTanCoeff e a) (hb : IsTanCoeff e b)
    (c d : ℂ) (w : L2Fn n) :
    mulFn (fun y => c * a y + d * b y) w = c • mulFn a w + d • mulFn b w := by
  obtain ⟨A, hA⟩ := ha.bounded
  obtain ⟨B, hB⟩ := hb.bounded
  have hab : IsTanCoeff e (fun y => c * a y + d * b y) := (ha.const_mul c).add (hb.const_mul d)
  obtain ⟨M, hM⟩ := hab.bounded
  apply Lp.ext
  filter_upwards [coeFn_mulFn hab.continuous hM w, Lp.coeFn_add (c • mulFn a w) (d • mulFn b w),
    Lp.coeFn_smul c (mulFn a w), Lp.coeFn_smul d (mulFn b w),
    coeFn_mulFn ha.continuous hA w, coeFn_mulFn hb.continuous hB w] with x h1 h2 h3 h4 h5 h6
  rw [h1, h2, Pi.add_apply, h3, h4, Pi.smul_apply, Pi.smul_apply, h5, h6, smul_eq_mul, smul_eq_mul]
  ring

/-- `[Λ, c a + d b] = c [Λ,a] + d [Λ,b]` for bounded continuous coefficients. -/
lemma k42_tanComm_lin {e : Cn n} {s δ : ℝ} {a b : Cn n → ℂ} (ha : IsTanCoeff e a)
    (hb : IsTanCoeff e b) (c d : ℂ) (w : L2Fn n) :
    tanCommutator e s δ (fun y => c * a y + d * b y) w =
      c • tanCommutator e s δ a w + d • tanCommutator e s δ b w := by
  simp only [tanCommutator, k42_mulFn_lin ha hb, map_add, map_smul, smul_sub]
  abel

/-- c6(iii): `∂_v ā = conj ∘ ∂_v a` for real `v`. -/
lemma k42_fderiv_star (a : Cn n → ℂ) (y v : Cn n) :
    fderiv ℝ (fun x => star (a x)) y v = star (fderiv ℝ a y v) := by
  have h : (fun x => star (a x)) = (Complex.conjCLE : ℂ ≃L[ℝ] ℂ) ∘ a := rfl
  rw [h, ContinuousLinearEquiv.comp_fderiv]
  rfl

/-! ### Norm bookkeeping -/

lemma k42_norm_sq_add {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x + y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := norm_add_le x y
  have h2 := mul_le_mul h h (norm_nonneg _) (by positivity)
  nlinarith [sq_nonneg (‖x‖ - ‖y‖)]

lemma k42_norm_sq_sub {E : Type*} [SeminormedAddCommGroup E] (x y : E) :
    ‖x - y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h := k42_norm_sq_add x (-y)
  rwa [norm_neg, ← sub_eq_add_neg] at h

lemma k42_comb_sq {c d : ℂ} (hc : ‖c‖ ≤ 1) (hd : ‖d‖ ≤ 1) (x y : L2Fn n) :
    ‖c • x + d • y‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
  have h1 : ‖c • x‖ ≤ ‖x‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hc
  have h2 : ‖d • y‖ ≤ ‖y‖ := by
    rw [norm_smul]; exact mul_le_of_le_one_left (norm_nonneg _) hd
  have h := k42_norm_sq_add (c • x) (d • y)
  have h1' := mul_le_mul h1 h1 (norm_nonneg _) (norm_nonneg _)
  have h2' := mul_le_mul h2 h2 (norm_nonneg _) (norm_nonneg _)
  nlinarith

/-- c7: the bound `‖x − y‖² ≤ 2‖x‖² + 2‖y‖²` carried to `ℝ≥0∞` (monotone, so constants are harmless). -/
lemma k42_ennreal_two {p q r A B : ℝ} (hq : 0 ≤ q) (hr : 0 ≤ r) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (h : p ≤ 2 * q + 2 * r) {T : ℝ≥0∞}
    (hq' : ENNReal.ofReal q ≤ ENNReal.ofReal A * T) (hr' : ENNReal.ofReal r ≤ ENNReal.ofReal B * T) :
    ENNReal.ofReal p ≤ ENNReal.ofReal (2 * A + 2 * B) * T := by
  calc ENNReal.ofReal p ≤ ENNReal.ofReal (2 * q + 2 * r) := ENNReal.ofReal_le_ofReal h
    _ = 2 * ENNReal.ofReal q + 2 * ENNReal.ofReal r := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ 2 * (ENNReal.ofReal A * T) + 2 * (ENNReal.ofReal B * T) := by gcongr
    _ = ENNReal.ofReal (2 * A + 2 * B) * T := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, add_mul, mul_assoc, mul_assoc]

/-! ### Combinations of directions -/

lemma k42_pair_comb {F₁ F₂ G₁ G₂ : L2Fn n → L2Fn n} (c d : ℂ)
    (h1 : ∀ w g : L2Fn n, (∫ x, (F₁ w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
      ∫ x, (w : Cn n → ℂ) x * (G₁ g : Cn n → ℂ) x)
    (h2 : ∀ w g : L2Fn n, (∫ x, (F₂ w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
      ∫ x, (w : Cn n → ℂ) x * (G₂ g : Cn n → ℂ) x) (w g : L2Fn n) :
    (∫ x, ((c • F₁ w + d • F₂ w : L2Fn n) : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
      ∫ x, (w : Cn n → ℂ) x * ((c • G₁ g + d • G₂ g : L2Fn n) : Cn n → ℂ) x := by
  have h1' : ⟪star g, F₁ w⟫_ℂ = ⟪star w, G₁ g⟫_ℂ := by
    rw [← k42_int_eq_inner, ← k27_integral_mul_eq_inner]; exact h1 w g
  have h2' : ⟪star g, F₂ w⟫_ℂ = ⟪star w, G₂ g⟫_ℂ := by
    rw [← k42_int_eq_inner, ← k27_integral_mul_eq_inner]; exact h2 w g
  rw [k42_int_eq_inner, k27_integral_mul_eq_inner]
  simp only [inner_add_right, inner_smul_right]
  rw [h1', h2']

lemma k42_inner_comb {F₁ F₂ G₁ G₂ : L2Fn n → L2Fn n} (c d : ℂ)
    (h1 : ∀ w z : L2Fn n, ⟪F₁ w, z⟫_ℂ = ⟪w, G₁ z⟫_ℂ)
    (h2 : ∀ w z : L2Fn n, ⟪F₂ w, z⟫_ℂ = ⟪w, G₂ z⟫_ℂ) (w z : L2Fn n) :
    ⟪c • F₁ w + d • F₂ w, z⟫_ℂ =
      ⟪w, starRingEnd ℂ c • G₁ z + starRingEnd ℂ d • G₂ z⟫_ℂ := by
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, h1, h2]

lemma k42_conj_half : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
  rw [map_div₀, map_one, map_ofNat]

lemma k42_conj_Ihalf : starRingEnd ℂ (Complex.I / 2) = -(Complex.I / 2) := by
  rw [map_div₀, Complex.conj_I, map_ofNat, neg_div]

lemma k42_conj_negIhalf : starRingEnd ℂ (-(Complex.I / 2)) = Complex.I / 2 := by
  rw [map_neg, k42_conj_Ihalf, neg_neg]

lemma k42_norm_half : ‖(1 / 2 : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_one, Complex.norm_ofNat]; norm_num

lemma k42_norm_Ihalf : ‖Complex.I / 2‖ ≤ 1 := by
  rw [norm_div, Complex.norm_I, Complex.norm_ofNat]; norm_num

lemma k42_norm_negIhalf : ‖-(Complex.I / 2)‖ ≤ 1 := by
  rw [norm_neg]; exact k42_norm_Ihalf

lemma k42_sub_eq (c d : ℂ) (x y : L2Fn n) : c • x - d • y = c • x + (-d) • y := by
  rw [neg_smul, ← sub_eq_add_neg]

/-! ### The real directions -/

/-- (e): `K_{a,v}(φ.toLp) = ([Λ_S,a] ∂_v φ).toLp`, every real `v`. -/
lemma k42_e (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) {δ : ℝ} (hδ : 0 < δ) (v : Cn n) (φ : 𝓢(Cn n, ℂ)) :
    k2K S.e s δ a v (φ.toLp 2 volume) = (k2CommS S.e s δ a (∂_{v} φ)).toLp 2 volume := by
  have h40 := lem_18_27_40 S hs0 hs1 hδ
  rw [k2K, (lem_18_27_41 S hs0 hs1 ha).2.2.1 δ hδ v φ,
    ← h40.1.2.2 _ (ha.fderiv_apply v) φ, h40.2.2.1 a ha v φ, k42_toLp_add, add_sub_cancel_right]

/-- `K'_{a,v}` is a continuous linear operator for fixed `δ` (41(b)). -/
lemma k42_KPrime_clm (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) {δ : ℝ} (hδ : 0 < δ) {v : Cn n} (hv : inner ℝ v S.e = 0) :
    ∃ L : L2Fn n →L[ℂ] L2Fn n, ∀ w, L w = k2KPrime S.e s δ a v w := by
  obtain ⟨C, -, hC⟩ := (lem_18_27_41 S hs0 hs1 ha).2.1 δ hδ
  obtain ⟨h1, h2, h3⟩ := hC v hv
  let L₀ : L2Fn n →ₗ[ℂ] L2Fn n :=
    { toFun := k2KPrime S.e s δ a v, map_add' := h1, map_smul' := h2 }
  exact ⟨L₀.mkContinuous (C * ‖v‖) h3, fun w => rfl⟩

/-- `K_{a,v}` is a continuous linear operator for fixed `δ` (41(b), 17.1). -/
lemma k42_K_clm (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) {δ : ℝ} (hδ : 0 < δ) {v : Cn n} (hv : inner ℝ v S.e = 0) :
    ∃ L : L2Fn n →L[ℂ] L2Fn n, ∀ w, L w = k2K S.e s δ a v w := by
  obtain ⟨L₁, h1⟩ := k42_KPrime_clm S hs0 hs1 ha hδ hv
  obtain ⟨L₂, h2⟩ := k42_tanComm_clm (s := s) (δ := δ) (ha.fderiv_apply v)
  exact ⟨L₁ - L₂, fun w => by rw [sub_apply, h1, h2, k2K]⟩

/-- (a), first identity: `(K'w, φ) = (w, K φ)`. -/
lemma k42_a1 (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) {δ : ℝ} (hδ : 0 < δ) {v : Cn n} (hv : inner ℝ v S.e = 0)
    (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)) :
    (∫ x, (k2KPrime S.e s δ a v w : Cn n → ℂ) x * φ x) =
      ∫ x, (w : Cn n → ℂ) x * (k2K S.e s δ a v (φ.toLp 2 volume) : Cn n → ℂ) x := by
  have h1 := k2b_integral_mul_schwartz_eq_neg ((lem_18_27_41 S hs0 hs1 ha).1 δ hδ v hv w) φ
  have h2 := (lem_18_27_39 S hs0 hs1 hδ).2.1 a ha w ((∂_{v} φ).toLp 2 volume)
  rw [k42_e S hs0 hs1 ha hδ v φ, (lem_18_27_40 S hs0 hs1 hδ).1.2.2 a ha (∂_{v} φ), h1,
    ← k42_int_toLp (tanCommutator S.e s δ a w) (∂_{v} φ), h2, neg_neg]

/-- (a), second identity: `(Kw, φ) = (w, K' φ)`. -/
lemma k42_a2 (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) {δ : ℝ} (hδ : 0 < δ) {v : Cn n} (hv : inner ℝ v S.e = 0)
    (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)) :
    (∫ x, (k2K S.e s δ a v w : Cn n → ℂ) x * φ x) =
      ∫ x, (w : Cn n → ℂ) x * (k2KPrime S.e s δ a v (φ.toLp 2 volume) : Cn n → ℂ) x := by
  have ha1 := k42_a1 S hs0 hs1 ha hδ hv w φ
  have h39 := (lem_18_27_39 S hs0 hs1 hδ).2.1 _ (ha.fderiv_apply v) w (φ.toLp 2 volume)
  have hK : k2KPrime S.e s δ a v (φ.toLp 2 volume) = k2K S.e s δ a v (φ.toLp 2 volume) +
      tanCommutator S.e s δ (fun y => fderiv ℝ a y v) (φ.toLp 2 volume) := by
    rw [k2K, sub_add_cancel]
  have h39' : (∫ x, (w : Cn n → ℂ) x *
      (tanCommutator S.e s δ (fun y => fderiv ℝ a y v) (φ.toLp 2 volume) : Cn n → ℂ) x) =
      -∫ x, (tanCommutator S.e s δ (fun y => fderiv ℝ a y v) w : Cn n → ℂ) x *
        ((φ.toLp 2 volume : L2Fn n) : Cn n → ℂ) x := by
    rw [h39, neg_neg]
  rw [← k42_int_toLp _ φ] at ha1 ⊢
  rw [hK, k42_int_add_right, ← ha1, h39', k2K, k42_int_sub_left, sub_eq_add_neg]

/-- (b): the identities of (a) on `L² × L²` (density of `𝓢`, fixed-`δ` continuity). -/
lemma k42_b (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) {δ : ℝ} (hδ : 0 < δ) {v : Cn n} (hv : inner ℝ v S.e = 0)
    (w g : L2Fn n) :
    (∫ x, (k2KPrime S.e s δ a v w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
        (∫ x, (w : Cn n → ℂ) x * (k2K S.e s δ a v g : Cn n → ℂ) x) ∧
      (∫ x, (k2K S.e s δ a v w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
        (∫ x, (w : Cn n → ℂ) x * (k2KPrime S.e s δ a v g : Cn n → ℂ) x) := by
  obtain ⟨L, hL⟩ := k42_K_clm S hs0 hs1 ha hδ hv
  obtain ⟨L', hL'⟩ := k42_KPrime_clm S hs0 hs1 ha hδ hv
  have hd := SchwartzMap.denseRange_toLpCLM (E := Cn n) (F := ℂ) (μ := volume) (p := 2)
    ENNReal.ofNat_ne_top
  constructor
  · have hEq := hd.equalizer (g := fun g : L2Fn n => ⟪star (k2KPrime S.e s δ a v w), g⟫_ℂ)
      (h := fun g : L2Fn n => ⟪star w, L g⟫_ℂ) (continuous_const.inner continuous_id)
      (continuous_const.inner L.continuous) (by
        funext φ
        simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply, hL]
        rw [← k27_integral_mul_eq_inner, ← k27_integral_mul_eq_inner, k42_int_toLp]
        exact k42_a1 S hs0 hs1 ha hδ hv w φ)
    rw [k27_integral_mul_eq_inner, k27_integral_mul_eq_inner, ← hL]
    exact congr_fun hEq g
  · have hEq := hd.equalizer (g := fun g : L2Fn n => ⟪star (k2K S.e s δ a v w), g⟫_ℂ)
      (h := fun g : L2Fn n => ⟪star w, L' g⟫_ℂ) (continuous_const.inner continuous_id)
      (continuous_const.inner L'.continuous) (by
        funext φ
        simp only [Function.comp_apply, SchwartzMap.toLpCLM_apply, hL']
        rw [← k27_integral_mul_eq_inner, ← k27_integral_mul_eq_inner, k42_int_toLp]
        exact k42_a2 S hs0 hs1 ha hδ hv w φ)
    rw [k27_integral_mul_eq_inner, k27_integral_mul_eq_inner, ← hL']
    exact congr_fun hEq g

/-- (c): the adjoints, `K'_a* = K_ā`, `K_a* = K'_ā`. -/
lemma k42_c (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) {δ : ℝ} (hδ : 0 < δ) {v : Cn n} (hv : inner ℝ v S.e = 0)
    (w z : L2Fn n) :
    ⟪k2KPrime S.e s δ a v w, z⟫_ℂ = ⟪w, k2K S.e s δ (fun x => star (a x)) v z⟫_ℂ ∧
      ⟪k2K S.e s δ a v w, z⟫_ℂ = ⟪w, k2KPrime S.e s δ (fun x => star (a x)) v z⟫_ℂ := by
  have hd := (lem_18_27_41 S hs0 hs1 ha).2.2.2.1 δ hδ v hv w
  have hb := (k42_b S hs0 hs1 ha.star hδ hv (star w) z).1
  have h1 : ⟪k2KPrime S.e s δ a v w, z⟫_ℂ = ⟪w, k2K S.e s δ (fun x => star (a x)) v z⟫_ℂ := by
    rw [← star_star (k2KPrime S.e s δ a v w), ← k27_integral_mul_eq_inner, hd, hb,
      k27_integral_mul_eq_inner, star_star]
  have h39c := (lem_18_27_39 S hs0 hs1 hδ).2.2.1 _ (ha.fderiv_apply v) w z
  have hconj : (fun y => star ((fun y => fderiv ℝ a y v) y)) =
      fun y => fderiv ℝ (fun x => star (a x)) y v :=
    funext fun y => (k42_fderiv_star a y v).symm
  rw [hconj] at h39c
  refine ⟨h1, ?_⟩
  rw [k2K, inner_sub_left, h1, h39c, k2K, inner_sub_right]
  ring

/-- (d) [c7]: the `δ`-uniform tangential bound of `K_{a,v}`. -/
lemma k42_d (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) {v : Cn n} (hv : inner ℝ v S.e = 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ w : L2Fn n,
      ENNReal.ofReal (‖k2K S.e s δ a v w‖ ^ 2) ≤ ENNReal.ofReal C * tanNormSq S.e s w := by
  obtain ⟨C₄₁, hC₄₁, h41e⟩ := (lem_18_27_41 S hs0 hs1 ha).2.2.2.2.1
  obtain ⟨C₁, -, h17, -⟩ := lem_18_27_17 S.norm_e hs0.le hs1 (ha.fderiv_apply v)
  have h142 := (lem_18_27_14 S.norm_e).2.1 s hs0.le
  refine ⟨max 1 (2 * (C₄₁ * ‖v‖ ^ 2) + 2 * C₁ ^ 2), le_max_left _ _, fun δ hδ w => ?_⟩
  by_cases hT : tanNormSq S.e s w = ⊤
  · -- the right side is `⊤` (the constant is `≥ 1`)
    rw [hT, ENNReal.mul_top (ENNReal.ofReal_pos.mpr
      (lt_of_lt_of_le one_pos (le_max_left _ _))).ne']
    exact le_top
  · have e1 := h41e δ hδ v hv w
    have e2 := (h17 δ hδ).1 w
    have hr : ENNReal.ofReal (‖tanCommutator S.e s δ (fun y => fderiv ℝ a y v) w‖ ^ 2) ≤
        ENNReal.ofReal (C₁ ^ 2) * tanNormSq S.e s w := by
      calc _ ≤ ENNReal.ofReal (C₁ ^ 2 * ‖w‖ ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            rw [← mul_pow]
            exact pow_le_pow_left₀ (norm_nonneg _) e2 2
        _ = ENNReal.ofReal (C₁ ^ 2) * ENNReal.ofReal (‖w‖ ^ 2) := ENNReal.ofReal_mul (sq_nonneg _)
        _ ≤ _ := by gcongr; exact h142 w
    refine (k42_ennreal_two (sq_nonneg _) (sq_nonneg _) (by positivity) (sq_nonneg _) ?_ e1
      hr).trans ?_
    · rw [k2K]; exact k42_norm_sq_sub _ _
    · gcongr; exact le_max_right _ _

/-! ### The complex directions -/

lemma k42_tan_perp (S : ShearData n) (k : Fin n) (c : ℂ) :
    inner ℝ (tanPart S.e (EuclideanSpace.single k c)) S.e = 0 :=
  k17_inner_tanPart_e S.norm_e _

lemma k42_KPrimePbar_eq (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (k : Fin n) (w : L2Fn n) :
    k2KPrimePbar e s δ a k w =
      (1 / 2 : ℂ) • k2KPrime e s δ a (tanPart e (EuclideanSpace.single k 1)) w +
        (-(Complex.I / 2)) • k2KPrime e s δ a (tanPart e (EuclideanSpace.single k Complex.I)) w :=
  k42_sub_eq _ _ _ _

lemma k42_KPbar_eq (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (k : Fin n) (w : L2Fn n) :
    k2KPbar e s δ a k w =
      (1 / 2 : ℂ) • k2K e s δ a (tanPart e (EuclideanSpace.single k 1)) w +
        (-(Complex.I / 2)) • k2K e s δ a (tanPart e (EuclideanSpace.single k Complex.I)) w :=
  k42_sub_eq _ _ _ _

/-- (f)(0): `K_{a,X} = K'_{a,X} − [Λ, X a]`. -/
lemma k42_f0 (S : ShearData n) {s : ℝ} {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) (δ : ℝ) (X : K2Dir n) (w : L2Fn n) :
    k2KDir S.e s δ a X w =
      k2KPrimeDir S.e s δ a X w - tanCommutator S.e s δ (X.onCoeff S.e a) w := by
  cases X with
  | real v => rfl
  | P k =>
    have hlin := k42_tanComm_lin (s := s) (δ := δ) (ha.fderiv_apply
      (tanPart S.e (EuclideanSpace.single k (1 : ℂ))))
      (ha.fderiv_apply (tanPart S.e (EuclideanSpace.single k Complex.I))) (1 / 2) (Complex.I / 2) w
    have hc : K2Dir.onCoeff S.e (.P k) a = fun y =>
        (1 / 2 : ℂ) * fderiv ℝ a y (tanPart S.e (EuclideanSpace.single k (1 : ℂ))) +
          (Complex.I / 2) * fderiv ℝ a y (tanPart S.e (EuclideanSpace.single k Complex.I)) := by
      funext y; simp only [k2d_onCoeff_P, tanDbar]; ring
    rw [hc, hlin]
    simp only [k2d_KDir_P, k2d_KPrimeDir_P, k2KP, k2KPrimeP, k2K]
    module
  | Pbar k =>
    have hlin := k42_tanComm_lin (s := s) (δ := δ) (ha.fderiv_apply
      (tanPart S.e (EuclideanSpace.single k (1 : ℂ))))
      (ha.fderiv_apply (tanPart S.e (EuclideanSpace.single k Complex.I))) (1 / 2)
      (-(Complex.I / 2)) w
    have hc : K2Dir.onCoeff S.e (.Pbar k) a = fun y =>
        (1 / 2 : ℂ) * fderiv ℝ a y (tanPart S.e (EuclideanSpace.single k (1 : ℂ))) +
          (-(Complex.I / 2)) * fderiv ℝ a y (tanPart S.e (EuclideanSpace.single k Complex.I)) := by
      funext y; simp only [k2d_onCoeff_Pbar, tanDz]; ring
    rw [hc, hlin]
    simp only [k2d_KDir_Pbar, k2d_KPrimeDir_Pbar, k2KPbar, k2KPrimePbar, k2K]
    module

/-- (f)(b): the transposes on `L² × L²` for `X ∈ 𝒳` (same `X`). -/
lemma k42_fb (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) {δ : ℝ} (hδ : 0 < δ) (X : K2Dir n) (hX : X.IsTangent S.e)
    (w g : L2Fn n) :
    (∫ x, (k2KPrimeDir S.e s δ a X w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
        (∫ x, (w : Cn n → ℂ) x * (k2KDir S.e s δ a X g : Cn n → ℂ) x) ∧
      (∫ x, (k2KDir S.e s δ a X w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
        (∫ x, (w : Cn n → ℂ) x * (k2KPrimeDir S.e s δ a X g : Cn n → ℂ) x) := by
  cases X with
  | real v => exact k42_b S hs0 hs1 ha hδ hX w g
  | P k =>
    have h1 := k42_b S hs0 hs1 ha hδ (k42_tan_perp S k 1)
    have h2 := k42_b S hs0 hs1 ha hδ (k42_tan_perp S k Complex.I)
    exact ⟨k42_pair_comb _ _ (fun w g => (h1 w g).1) (fun w g => (h2 w g).1) w g,
      k42_pair_comb _ _ (fun w g => (h1 w g).2) (fun w g => (h2 w g).2) w g⟩
  | Pbar k =>
    have h1 := k42_b S hs0 hs1 ha hδ (k42_tan_perp S k 1)
    have h2 := k42_b S hs0 hs1 ha hδ (k42_tan_perp S k Complex.I)
    simp only [k2d_KPrimeDir_Pbar, k2d_KDir_Pbar, k42_KPrimePbar_eq, k42_KPbar_eq]
    exact ⟨k42_pair_comb _ _ (fun w g => (h1 w g).1) (fun w g => (h2 w g).1) w g,
      k42_pair_comb _ _ (fun w g => (h1 w g).2) (fun w g => (h2 w g).2) w g⟩

/-- (f)(c): the adjoints for `X ∈ 𝒳`, with `ā` and `X̄`. -/
lemma k42_fc (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) {δ : ℝ} (hδ : 0 < δ) (X : K2Dir n) (hX : X.IsTangent S.e)
    (w z : L2Fn n) :
    ⟪k2KPrimeDir S.e s δ a X w, z⟫_ℂ = ⟪w, k2KDir S.e s δ (fun x => star (a x)) X.bar z⟫_ℂ ∧
      ⟪k2KDir S.e s δ a X w, z⟫_ℂ =
        ⟪w, k2KPrimeDir S.e s δ (fun x => star (a x)) X.bar z⟫_ℂ := by
  cases X with
  | real v => exact k42_c S hs0 hs1 ha hδ hX w z
  | P k =>
    have h1 := k42_c S hs0 hs1 ha hδ (k42_tan_perp S k 1)
    have h2 := k42_c S hs0 hs1 ha hδ (k42_tan_perp S k Complex.I)
    simp only [k2d_KPrimeDir_P, k2d_KDir_P, k2d_bar_P, k2d_KDir_Pbar, k2d_KPrimeDir_Pbar,
      k42_KPrimePbar_eq, k42_KPbar_eq]
    refine ⟨?_, ?_⟩
    · rw [k2KPrimeP, k42_inner_comb _ _ (fun w z => (h1 w z).1) (fun w z => (h2 w z).1),
        k42_conj_half, k42_conj_Ihalf]
    · rw [k2KP, k42_inner_comb _ _ (fun w z => (h1 w z).2) (fun w z => (h2 w z).2),
        k42_conj_half, k42_conj_Ihalf]
  | Pbar k =>
    have h1 := k42_c S hs0 hs1 ha hδ (k42_tan_perp S k 1)
    have h2 := k42_c S hs0 hs1 ha hδ (k42_tan_perp S k Complex.I)
    simp only [k2d_KPrimeDir_Pbar, k2d_KDir_Pbar, k2d_bar_Pbar, k2d_KDir_P, k2d_KPrimeDir_P,
      k42_KPrimePbar_eq, k42_KPbar_eq]
    refine ⟨?_, ?_⟩
    · rw [k42_inner_comb _ _ (fun w z => (h1 w z).1) (fun w z => (h2 w z).1),
        k42_conj_half, k42_conj_negIhalf, k2KP]
    · rw [k42_inner_comb _ _ (fun w z => (h1 w z).2) (fun w z => (h2 w z).2),
        k42_conj_half, k42_conj_negIhalf, k2KPrimeP]

/-- (f)(d): the `δ`-uniform bound for `X ∈ 𝒳`. -/
lemma k42_fd (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) (X : K2Dir n) (hX : X.IsTangent S.e) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ w : L2Fn n,
      ENNReal.ofReal (‖k2KDir S.e s δ a X w‖ ^ 2) ≤ ENNReal.ofReal C * tanNormSq S.e s w := by
  cases X with
  | real v => exact k42_d S hs0 hs1 ha hX
  | P k =>
    obtain ⟨C₁, hC₁, h1⟩ := k42_d S hs0 hs1 ha (k42_tan_perp S k 1)
    obtain ⟨C₂, hC₂, h2⟩ := k42_d S hs0 hs1 ha (k42_tan_perp S k Complex.I)
    refine ⟨max 1 (2 * C₁ + 2 * C₂), le_max_left _ _, fun δ hδ w => ?_⟩
    refine (k42_ennreal_two (sq_nonneg _) (sq_nonneg _) (by linarith) (by linarith)
      (k42_comb_sq k42_norm_half k42_norm_Ihalf _ _) (h1 δ hδ w) (h2 δ hδ w)).trans ?_
    gcongr; exact le_max_right _ _
  | Pbar k =>
    obtain ⟨C₁, hC₁, h1⟩ := k42_d S hs0 hs1 ha (k42_tan_perp S k 1)
    obtain ⟨C₂, hC₂, h2⟩ := k42_d S hs0 hs1 ha (k42_tan_perp S k Complex.I)
    refine ⟨max 1 (2 * C₁ + 2 * C₂), le_max_left _ _, fun δ hδ w => ?_⟩
    simp only [k2d_KDir_Pbar, k42_KPbar_eq]
    refine (k42_ennreal_two (sq_nonneg _) (sq_nonneg _) (by linarith) (by linarith)
      (k42_comb_sq k42_norm_half k42_norm_negIhalf _ _) (h1 δ hδ w) (h2 δ hδ w)).trans ?_
    gcongr; exact le_max_right _ _

/-- (f)(e): `K_{a,X}(φ.toLp) = ([Λ_S,a](Xφ)).toLp`, every `X`. -/
lemma k42_fe (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
    (ha : IsTanCoeff S.e a) {δ : ℝ} (hδ : 0 < δ) (X : K2Dir n) (φ : 𝓢(Cn n, ℂ)) :
    k2KDir S.e s δ a X (φ.toLp 2 volume) =
      (k2CommS S.e s δ a (X.toSchwartz S.e φ)).toLp 2 volume := by
  cases X with
  | real v => exact k42_e S hs0 hs1 ha hδ v φ
  | P k =>
    simp only [k2d_KDir_P, k2KP, k42_e S hs0 hs1 ha hδ, K2Dir.toSchwartz, k2d_tanDbarS_apply,
      map_smul, map_add, k42_toLp_smul, k42_toLp_add]
    module
  | Pbar k =>
    simp only [k2d_KDir_Pbar, k2KPbar, k42_e S hs0 hs1 ha hδ, K2Dir.toSchwartz,
      k2d_tanDzS_apply, map_smul, map_sub, k42_toLp_smul, k42_toLp_sub]
    module

end K42Helpers

/-- `[lem:K2-K]` `K_{a,v} = K'_{a,v} − [Λ_δ, ∂_v a]` is the transpose of `K'_{a,v}` (on `L² × 𝓢`, then on
`L² × L²`); the adjoint of `K'_{a,v}` is `K_{ā,v}` and that of `K_{a,v}` is `K'_{ā,v}`; `K_{a,v}` is
bounded against the tangential norm uniformly in `δ`; `K_{a,v} φ = [Λ_S, a] ∂_v φ` on `𝓢`.
Clause (f): the same for every `X ∈ 𝒳`, with `K_{a,X} = K'_{a,X} − [Λ, X a]` and `X̄` in the adjoints. -/
theorem lem_18_27_42 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {a : Cn n → ℂ} (ha : IsTanCoeff S.e a) :
    -- (a)
    (∀ δ : ℝ, 0 < δ → ∀ v : Cn n, inner ℝ v S.e = 0 → ∀ (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)),
      (∫ x, (k2KPrime S.e s δ a v w : Cn n → ℂ) x * φ x) =
          (∫ x, (w : Cn n → ℂ) x * (k2K S.e s δ a v (φ.toLp 2 volume) : Cn n → ℂ) x) ∧
        (∫ x, (k2K S.e s δ a v w : Cn n → ℂ) x * φ x) =
          (∫ x, (w : Cn n → ℂ) x * (k2KPrime S.e s δ a v (φ.toLp 2 volume) : Cn n → ℂ) x)) ∧
    -- (b)
    (∀ δ : ℝ, 0 < δ → ∀ v : Cn n, inner ℝ v S.e = 0 → ∀ w g : L2Fn n,
      (∫ x, (k2KPrime S.e s δ a v w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
          (∫ x, (w : Cn n → ℂ) x * (k2K S.e s δ a v g : Cn n → ℂ) x) ∧
        (∫ x, (k2K S.e s δ a v w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
          (∫ x, (w : Cn n → ℂ) x * (k2KPrime S.e s δ a v g : Cn n → ℂ) x)) ∧
    -- (c)
    (∀ δ : ℝ, 0 < δ → ∀ v : Cn n, inner ℝ v S.e = 0 → ∀ w z : L2Fn n,
      ⟪k2KPrime S.e s δ a v w, z⟫_ℂ = ⟪w, k2K S.e s δ (fun x => star (a x)) v z⟫_ℂ ∧
        ⟪k2K S.e s δ a v w, z⟫_ℂ = ⟪w, k2KPrime S.e s δ (fun x => star (a x)) v z⟫_ℂ) ∧
    -- (d) [audit c7]
    (∀ v : Cn n, inner ℝ v S.e = 0 → ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ w : L2Fn n,
      ENNReal.ofReal (‖k2K S.e s δ a v w‖ ^ 2) ≤ ENNReal.ofReal C * tanNormSq S.e s w) ∧
    -- (e)
    (∀ δ : ℝ, 0 < δ → ∀ (v : Cn n) (φ : 𝓢(Cn n, ℂ)),
      k2K S.e s δ a v (φ.toLp 2 volume) = (k2CommS S.e s δ a (∂_{v} φ)).toLp 2 volume) ∧
    -- (f) (a)–(e) for every `X ∈ 𝒳`, with `K_{a,X} = K'_{a,X} − [Λ, X a]` and `X̄` in (c)
    (-- (f)(0) `K_{a,X} = K'_{a,X} − [Λ, X a]`
      (∀ δ : ℝ, 0 < δ → ∀ (X : K2Dir n) (w : L2Fn n),
        k2KDir S.e s δ a X w =
          k2KPrimeDir S.e s δ a X w - tanCommutator S.e s δ (X.onCoeff S.e a) w) ∧
      -- (f)(a)
      (∀ δ : ℝ, 0 < δ → ∀ X : K2Dir n, X.IsTangent S.e → ∀ (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)),
        (∫ x, (k2KPrimeDir S.e s δ a X w : Cn n → ℂ) x * φ x) =
            (∫ x, (w : Cn n → ℂ) x * (k2KDir S.e s δ a X (φ.toLp 2 volume) : Cn n → ℂ) x) ∧
          (∫ x, (k2KDir S.e s δ a X w : Cn n → ℂ) x * φ x) =
            (∫ x, (w : Cn n → ℂ) x * (k2KPrimeDir S.e s δ a X (φ.toLp 2 volume) : Cn n → ℂ) x)) ∧
      -- (f)(b)
      (∀ δ : ℝ, 0 < δ → ∀ X : K2Dir n, X.IsTangent S.e → ∀ w g : L2Fn n,
        (∫ x, (k2KPrimeDir S.e s δ a X w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
            (∫ x, (w : Cn n → ℂ) x * (k2KDir S.e s δ a X g : Cn n → ℂ) x) ∧
          (∫ x, (k2KDir S.e s δ a X w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
            (∫ x, (w : Cn n → ℂ) x * (k2KPrimeDir S.e s δ a X g : Cn n → ℂ) x)) ∧
      -- (f)(c)
      (∀ δ : ℝ, 0 < δ → ∀ X : K2Dir n, X.IsTangent S.e → ∀ w z : L2Fn n,
        ⟪k2KPrimeDir S.e s δ a X w, z⟫_ℂ =
            ⟪w, k2KDir S.e s δ (fun x => star (a x)) X.bar z⟫_ℂ ∧
          ⟪k2KDir S.e s δ a X w, z⟫_ℂ =
            ⟪w, k2KPrimeDir S.e s δ (fun x => star (a x)) X.bar z⟫_ℂ) ∧
      -- (f)(d)
      (∀ X : K2Dir n, X.IsTangent S.e → ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ w : L2Fn n,
        ENNReal.ofReal (‖k2KDir S.e s δ a X w‖ ^ 2) ≤ ENNReal.ofReal C * tanNormSq S.e s w) ∧
      -- (f)(e)
      (∀ δ : ℝ, 0 < δ → ∀ (X : K2Dir n) (φ : 𝓢(Cn n, ℂ)),
        k2KDir S.e s δ a X (φ.toLp 2 volume) =
          (k2CommS S.e s δ a (X.toSchwartz S.e φ)).toLp 2 volume)) := by
  refine ⟨fun δ hδ v hv w φ => ⟨k42_a1 S hs0 hs1 ha hδ hv w φ, k42_a2 S hs0 hs1 ha hδ hv w φ⟩,
    fun δ hδ v hv w g => k42_b S hs0 hs1 ha hδ hv w g,
    fun δ hδ v hv w z => k42_c S hs0 hs1 ha hδ hv w z,
    fun v hv => k42_d S hs0 hs1 ha hv,
    fun δ hδ v φ => k42_e S hs0 hs1 ha hδ v φ,
    fun δ _ X w => k42_f0 S ha δ X w,
    fun δ hδ X hX w φ => ?_,
    fun δ hδ X hX w g => k42_fb S hs0 hs1 ha hδ X hX w g,
    fun δ hδ X hX w z => k42_fc S hs0 hs1 ha hδ X hX w z,
    fun X hX => k42_fd S hs0 hs1 ha X hX,
    fun δ hδ X φ => k42_fe S hs0 hs1 ha hδ X φ⟩
  have h := k42_fb S hs0 hs1 ha hδ X hX w (φ.toLp 2 volume)
  rw [k42_int_toLp, k42_int_toLp] at h
  exact h

end CConvexGromov.Paper
