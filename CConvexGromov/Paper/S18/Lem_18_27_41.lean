import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Paper.S18.Lem_18_27_17
import CConvexGromov.Paper.S18.Lem_18_27_28
import CConvexGromov.Paper.S18.Lem_18_27_39
import CConvexGromov.Paper.S18.Lem_18_27_40

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The operator `K'_{a,v} = ∂_v [Λ_δ, a]`, node 18.27.41 (K2.8₀ part 1, `lem:K2-Kprime`)

`K'_{a,v} = k2KPrime S.e s δ a v`, `[Λ, a] = tanCommutator S.e s δ a`, `[Λ_S, a] = k2CommS S.e s δ a`,
`K'_{a,X} = k2KPrimeDir S.e s δ a X` for `X ∈ 𝒳` (`X : K2Dir n` with `X.IsTangent S.e`).

Quantifier order of the constants: in (b) `C_δ` is chosen after `δ` and before `v`; in (e) `C` is
chosen before `δ` and `v`; in (f)(b) `C_δ` after `δ` and `X`; in (f)(e) `C` after `X`, before `δ`.
The constants of (e) are `≥ 1`, so that the right side is `⊤` whenever `tanNormSq S.e s w = ⊤` and
`v ≠ 0`; for `v = 0` the left side is `0`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap LineDeriv

section K41
variable {n : ℕ}

/-! ### Elementary helpers -/

/-- `star` on `L²` is conjugate-linear on a two-term combination. -/
lemma k41_star_comb (c₁ c₂ : ℂ) (x y : L2Fn n) :
    star (c₁ • x + c₂ • y) = star c₁ • star x + star c₂ • star y := by
  apply Lp.ext
  filter_upwards [Lp.coeFn_star (c₁ • x + c₂ • y), Lp.coeFn_add (c₁ • x) (c₂ • y),
    Lp.coeFn_smul c₁ x, Lp.coeFn_smul c₂ y,
    Lp.coeFn_add (star c₁ • star x) (star c₂ • star y), Lp.coeFn_smul (star c₁) (star x),
    Lp.coeFn_smul (star c₂) (star y), Lp.coeFn_star x, Lp.coeFn_star y]
    with p h1 h2 h3 h4 h5 h6 h7 h8 h9
  simp only [Pi.star_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2 h3 h4 h5 h6 h7 h8 h9
  rw [h1, h5, h2, h6, h7, h3, h4, h8, h9, star_add, star_mul', star_mul']

/-- `toLp` of a two-term combination of Schwartz functions. -/
lemma k41_toLp_comb (c₁ c₂ : ℂ) (f g : 𝓢(Cn n, ℂ)) :
    (c₁ • f + c₂ • g).toLp 2 volume = c₁ • f.toLp 2 volume + c₂ • g.toLp 2 volume := by
  change SchwartzMap.toLpCLM ℂ ℂ 2 volume (c₁ • f + c₂ • g) =
    c₁ • SchwartzMap.toLpCLM ℂ ℂ 2 volume f + c₂ • SchwartzMap.toLpCLM ℂ ℂ 2 volume g
  rw [map_add, map_smul, map_smul]

lemma k41_norm_comb_le {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) (x y : L2Fn n) :
    ‖c₁ • x + c₂ • y‖ ≤ ‖x‖ + ‖y‖ := by
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hc₁)
    (mul_le_of_le_one_left (norm_nonneg _) hc₂)

/-- The `ℝ≥0∞` bookkeeping for a two-term combination (audit c3, c7, c9). -/
lemma k41_ennreal_comb {z x y : L2Fn n} (h : ‖z‖ ≤ ‖x‖ + ‖y‖) {A B : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) {T : ℝ≥0∞} (hx : ENNReal.ofReal (‖x‖ ^ 2) ≤ ENNReal.ofReal A * T)
    (hy : ENNReal.ofReal (‖y‖ ^ 2) ≤ ENNReal.ofReal B * T) :
    ENNReal.ofReal (‖z‖ ^ 2) ≤ ENNReal.ofReal (2 * A + 2 * B) * T := by
  have hz : ‖z‖ ^ 2 ≤ 2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2 := by
    nlinarith [mul_le_mul h h (norm_nonneg z) (add_nonneg (norm_nonneg x) (norm_nonneg y)),
      sq_nonneg (‖x‖ - ‖y‖)]
  calc ENNReal.ofReal (‖z‖ ^ 2) ≤ ENNReal.ofReal (2 * ‖x‖ ^ 2 + 2 * ‖y‖ ^ 2) :=
        ENNReal.ofReal_le_ofReal hz
    _ = 2 * ENNReal.ofReal (‖x‖ ^ 2) + 2 * ENNReal.ofReal (‖y‖ ^ 2) := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    _ ≤ 2 * (ENNReal.ofReal A * T) + 2 * (ENNReal.ofReal B * T) := by gcongr
    _ = ENNReal.ofReal (2 * A + 2 * B) * T := by
        rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
        ring

lemma k41_norm_half : ‖(1 / 2 : ℂ)‖ ≤ 1 := by
  rw [norm_div, norm_one, Complex.norm_two]; norm_num

lemma k41_norm_I_half : ‖(Complex.I / 2 : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_I, Complex.norm_two]; norm_num

lemma k41_norm_neg_I_half : ‖(-(Complex.I / 2) : ℂ)‖ ≤ 1 := by
  rw [norm_neg]; exact k41_norm_I_half

lemma k41_P_eq (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (k : Fin n) (w : L2Fn n) :
    k2KPrimeP e s δ a k w =
      (1 / 2 : ℂ) • k2KPrime e s δ a (tanPart e (EuclideanSpace.single k 1)) w +
        (Complex.I / 2) • k2KPrime e s δ a (tanPart e (EuclideanSpace.single k Complex.I)) w :=
  rfl

lemma k41_Pbar_eq (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (k : Fin n) (w : L2Fn n) :
    k2KPrimePbar e s δ a k w =
      (1 / 2 : ℂ) • k2KPrime e s δ a (tanPart e (EuclideanSpace.single k 1)) w +
        (-(Complex.I / 2)) • k2KPrime e s δ a (tanPart e (EuclideanSpace.single k Complex.I)) w := by
  rw [k2KPrimePbar, sub_eq_add_neg, neg_smul]

lemma k41_tanDbarS_eq (e : Cn n) (k : Fin n) (φ : 𝓢(Cn n, ℂ)) :
    tanDbarS e k φ = (1 / 2 : ℂ) • ∂_{tanPart e (EuclideanSpace.single k 1)} φ +
      (Complex.I / 2) • ∂_{tanPart e (EuclideanSpace.single k Complex.I)} φ := by
  rw [k2d_tanDbarS_apply, smul_add, smul_smul]
  congr 2
  ring

lemma k41_tanDzS_eq (e : Cn n) (k : Fin n) (φ : 𝓢(Cn n, ℂ)) :
    tanDzS e k φ = (1 / 2 : ℂ) • ∂_{tanPart e (EuclideanSpace.single k 1)} φ +
      (-(Complex.I / 2)) • ∂_{tanPart e (EuclideanSpace.single k Complex.I)} φ := by
  rw [k2d_tanDzS_apply, sub_eq_add_neg, ← neg_smul, smul_add, smul_smul]
  congr 2
  ring

/-! ### The real-direction clauses -/

variable (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {a : Cn n → ℂ}
  (ha : IsTanCoeff S.e a)
include hs0 hs1 ha

/-- (a): `K'_{a,v} w` is the weak derivative of `[Λ,a] w` (N28 and the `weakDeriv` API). -/
theorem k41_isWeakDeriv {δ : ℝ} (hδ : 0 < δ) {v : Cn n} (hv : inner ℝ v S.e = 0) (w : L2Fn n) :
    IsWeakDeriv v (tanCommutator S.e s δ a w) (k2KPrime S.e s δ a v w) := by
  obtain ⟨C, -, hC⟩ := lem_18_27_28 S.norm_e hs0.le hs1 ha hδ
  obtain ⟨G, hG, -⟩ := hC v hv w
  exact k2d_isWeakDeriv_weakDeriv ⟨G, hG⟩

omit hs0 hs1 in
/-- `[Λ,a]` is additive in `w` (`a` bounded, so `mulFn a = mulLinf a`; audit c5). -/
theorem k41_comm_add (δ : ℝ) (w w' : L2Fn n) :
    tanCommutator S.e s δ a (w + w') = tanCommutator S.e s δ a w + tanCommutator S.e s δ a w' := by
  obtain ⟨A, hA⟩ := ha.bounded
  have hlin : ∀ u : L2Fn n, mulFn a u = mulLinf a u := k17_mulFn_eq_mulLinf ha.continuous hA
  simp only [tanCommutator, hlin, map_add]
  abel

omit hs0 hs1 in
/-- `[Λ,a]` is homogeneous in `w` (`a` bounded; audit c5). -/
theorem k41_comm_smul (δ : ℝ) (c : ℂ) (w : L2Fn n) :
    tanCommutator S.e s δ a (c • w) = c • tanCommutator S.e s δ a w := by
  obtain ⟨A, hA⟩ := ha.bounded
  have hlin : ∀ u : L2Fn n, mulFn a u = mulLinf a u := k17_mulFn_eq_mulLinf ha.continuous hA
  simp only [tanCommutator, hlin, map_smul, smul_sub]

theorem k41_add {δ : ℝ} (hδ : 0 < δ) {v : Cn n} (hv : inner ℝ v S.e = 0) (w w' : L2Fn n) :
    k2KPrime S.e s δ a v (w + w') = k2KPrime S.e s δ a v w + k2KPrime S.e s δ a v w' := by
  have h := (k41_isWeakDeriv S hs0 hs1 ha hδ hv w).add (k41_isWeakDeriv S hs0 hs1 ha hδ hv w')
  rw [← k41_comm_add S ha] at h
  exact k2d_weakDeriv_eq h

theorem k41_smul {δ : ℝ} (hδ : 0 < δ) {v : Cn n} (hv : inner ℝ v S.e = 0) (c : ℂ) (w : L2Fn n) :
    k2KPrime S.e s δ a v (c • w) = c • k2KPrime S.e s δ a v w := by
  have h := (k41_isWeakDeriv S hs0 hs1 ha hδ hv w).smul c
  rw [← k41_comm_smul S ha] at h
  exact k2d_weakDeriv_eq h

/-- (b), the bound: N28's `C_δ` (chosen before `v`) and W1. -/
theorem k41_bound {δ : ℝ} (hδ : 0 < δ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Cn n, inner ℝ v S.e = 0 →
    ∀ w : L2Fn n, ‖k2KPrime S.e s δ a v w‖ ≤ C * ‖v‖ * ‖w‖ := by
  obtain ⟨C, hC0, hC⟩ := lem_18_27_28 S.norm_e hs0.le hs1 ha hδ
  refine ⟨C, hC0, fun v hv w => ?_⟩
  obtain ⟨G, hG, hGb⟩ := hC v hv w
  rw [k2KPrime, k2d_weakDeriv_eq hG]
  exact hGb

/-- (c): on Schwartz functions `K'_{a,v}` is the classical derivative (40(a), W4, W1); every real `v`. -/
theorem k41_schwartz {δ : ℝ} (hδ : 0 < δ) (v : Cn n) (φ : 𝓢(Cn n, ℂ)) :
    k2KPrime S.e s δ a v (φ.toLp 2 volume) = (∂_{v} (k2CommS S.e s δ a φ)).toLp 2 volume := by
  rw [k2KPrime, ← (lem_18_27_40 S hs0 hs1 hδ).1.2.2 a ha φ]
  exact k2d_weakDeriv_eq (isWeakDeriv_schwartz v _)

/-- (d): conjugation (41(a), W3, 39(d), W1). -/
theorem k41_star {δ : ℝ} (hδ : 0 < δ) {v : Cn n} (hv : inner ℝ v S.e = 0) (w : L2Fn n) :
    star (k2KPrime S.e s δ a v w) = k2KPrime S.e s δ (fun x => star (a x)) v (star w) := by
  have h := (k41_isWeakDeriv S hs0 hs1 ha hδ hv w).star
  rw [(lem_18_27_39 S hs0 hs1 hδ).2.2.2.1 a ha w] at h
  exact (k2d_weakDeriv_eq h).symm

/-- (e): the `δ`-uniform tangential bound (17.3, W1; audit c4 for `v = 0`). -/
theorem k41_tan_bound : ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ v : Cn n, inner ℝ v S.e = 0 →
    ∀ w : L2Fn n, ENNReal.ofReal (‖k2KPrime S.e s δ a v w‖ ^ 2) ≤
      ENNReal.ofReal (C * ‖v‖ ^ 2) * tanNormSq S.e s w := by
  obtain ⟨C₁₇, -, h17, -⟩ := lem_18_27_17 S.norm_e hs0.le hs1 ha
  refine ⟨max 1 C₁₇, le_max_left _ _, fun δ hδ v hv w => ?_⟩
  by_cases hT : tanNormSq S.e s w = ⊤
  · by_cases hv0 : v = 0
    · subst hv0
      rw [k2KPrime, k2d_weakDeriv_eq (k2b_isWeakDeriv_zero_dir _)]
      simp
    · have hpos : 0 < max 1 C₁₇ * ‖v‖ ^ 2 :=
        mul_pos (lt_of_lt_of_le one_pos (le_max_left _ _)) (by positivity)
      rw [hT, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hpos).ne']
      exact le_top
  · obtain ⟨G, hG, hGb⟩ := (h17 δ hδ).2.2 v hv w hT
    rw [k2KPrime, k2d_weakDeriv_eq hG]
    refine hGb.trans ?_
    gcongr
    exact le_max_right _ _

/-! ### Two-term combinations (the complex directions `P_k`, `P̄_k`, audit c3) -/

theorem k41_comb_add {δ : ℝ} (hδ : 0 < δ) {v₁ v₂ : Cn n} (h₁ : inner ℝ v₁ S.e = 0)
    (h₂ : inner ℝ v₂ S.e = 0) (c₁ c₂ : ℂ) (w w' : L2Fn n) :
    c₁ • k2KPrime S.e s δ a v₁ (w + w') + c₂ • k2KPrime S.e s δ a v₂ (w + w') =
      (c₁ • k2KPrime S.e s δ a v₁ w + c₂ • k2KPrime S.e s δ a v₂ w) +
        (c₁ • k2KPrime S.e s δ a v₁ w' + c₂ • k2KPrime S.e s δ a v₂ w') := by
  rw [k41_add S hs0 hs1 ha hδ h₁, k41_add S hs0 hs1 ha hδ h₂, smul_add, smul_add]
  abel

theorem k41_comb_smul {δ : ℝ} (hδ : 0 < δ) {v₁ v₂ : Cn n} (h₁ : inner ℝ v₁ S.e = 0)
    (h₂ : inner ℝ v₂ S.e = 0) (c₁ c₂ c : ℂ) (w : L2Fn n) :
    c₁ • k2KPrime S.e s δ a v₁ (c • w) + c₂ • k2KPrime S.e s δ a v₂ (c • w) =
      c • (c₁ • k2KPrime S.e s δ a v₁ w + c₂ • k2KPrime S.e s δ a v₂ w) := by
  rw [k41_smul S hs0 hs1 ha hδ h₁, k41_smul S hs0 hs1 ha hδ h₂, smul_add, smul_comm c₁ c,
    smul_comm c₂ c]

omit hs0 hs1 ha in
theorem k41_comb_bound {δ : ℝ} {v₁ v₂ : Cn n} (h₁ : inner ℝ v₁ S.e = 0)
    (h₂ : inner ℝ v₂ S.e = 0) {c₁ c₂ : ℂ} (hc₁ : ‖c₁‖ ≤ 1) (hc₂ : ‖c₂‖ ≤ 1) {C : ℝ}
    (hC : ∀ v : Cn n, inner ℝ v S.e = 0 → ∀ w : L2Fn n, ‖k2KPrime S.e s δ a v w‖ ≤ C * ‖v‖ * ‖w‖)
    (w : L2Fn n) :
    ‖c₁ • k2KPrime S.e s δ a v₁ w + c₂ • k2KPrime S.e s δ a v₂ w‖ ≤
      (C * ‖v₁‖ + C * ‖v₂‖) * ‖w‖ := by
  refine (k41_norm_comb_le hc₁ hc₂ _ _).trans ?_
  rw [add_mul]
  exact add_le_add (hC v₁ h₁ w) (hC v₂ h₂ w)

end K41

/-- `[lem:K2-Kprime]` For `IsTanCoeff e a` and a real tangential direction `v`, `K'_{a,v} w` is the
weak derivative `∂_v [Λ_δ, a] w`; it is ℂ-linear and `C_δ ‖v‖`-bounded on `L²`, classical on Schwartz
functions, commutes with conjugation (`a ↦ conj ∘ a`), and is bounded against the tangential norm
uniformly in `δ`. Clause (f): (b)–(e) for every `X ∈ 𝒳` (in particular `P_k`, `P̄_k`), with `X̄` in (d). -/
theorem lem_18_27_41 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {a : Cn n → ℂ} (ha : IsTanCoeff S.e a) :
    -- (a)
    (∀ δ : ℝ, 0 < δ → ∀ v : Cn n, inner ℝ v S.e = 0 → ∀ w : L2Fn n,
      IsWeakDeriv v (tanCommutator S.e s δ a w) (k2KPrime S.e s δ a v w)) ∧
    -- (b)
    (∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 ≤ C ∧ ∀ v : Cn n, inner ℝ v S.e = 0 →
      (∀ w w' : L2Fn n, k2KPrime S.e s δ a v (w + w') =
        k2KPrime S.e s δ a v w + k2KPrime S.e s δ a v w') ∧
      (∀ (c : ℂ) (w : L2Fn n), k2KPrime S.e s δ a v (c • w) = c • k2KPrime S.e s δ a v w) ∧
      (∀ w : L2Fn n, ‖k2KPrime S.e s δ a v w‖ ≤ C * ‖v‖ * ‖w‖)) ∧
    -- (c)
    (∀ δ : ℝ, 0 < δ → ∀ (v : Cn n) (φ : 𝓢(Cn n, ℂ)),
      k2KPrime S.e s δ a v (φ.toLp 2 volume) = (∂_{v} (k2CommS S.e s δ a φ)).toLp 2 volume) ∧
    -- (d)
    (∀ δ : ℝ, 0 < δ → ∀ v : Cn n, inner ℝ v S.e = 0 → ∀ w : L2Fn n,
      star (k2KPrime S.e s δ a v w) = k2KPrime S.e s δ (fun x => star (a x)) v (star w)) ∧
    -- (e)
    (∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ v : Cn n, inner ℝ v S.e = 0 → ∀ w : L2Fn n,
      ENNReal.ofReal (‖k2KPrime S.e s δ a v w‖ ^ 2) ≤
        ENNReal.ofReal (C * ‖v‖ ^ 2) * tanNormSq S.e s w) ∧
    -- (f) [audit c3] (b)–(e) for every `X ∈ 𝒳` (`K'_{a,P_k} = ½K'_{a,a_k} + (i/2)K'_{a,a'_k}`, …);
    -- not (a): `IsWeakDeriv` takes a real direction
    (-- (f)(b)
      (∀ δ : ℝ, 0 < δ → ∀ X : K2Dir n, X.IsTangent S.e →
        (∀ w w' : L2Fn n, k2KPrimeDir S.e s δ a X (w + w') =
          k2KPrimeDir S.e s δ a X w + k2KPrimeDir S.e s δ a X w') ∧
        (∀ (c : ℂ) (w : L2Fn n), k2KPrimeDir S.e s δ a X (c • w) = c • k2KPrimeDir S.e s δ a X w) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ w : L2Fn n, ‖k2KPrimeDir S.e s δ a X w‖ ≤ C * ‖w‖) ∧
      -- (f)(c)
      (∀ δ : ℝ, 0 < δ → ∀ (X : K2Dir n) (φ : 𝓢(Cn n, ℂ)),
        k2KPrimeDir S.e s δ a X (φ.toLp 2 volume) =
          (X.toSchwartz S.e (k2CommS S.e s δ a φ)).toLp 2 volume) ∧
      -- (f)(d)
      (∀ δ : ℝ, 0 < δ → ∀ X : K2Dir n, X.IsTangent S.e → ∀ w : L2Fn n,
        star (k2KPrimeDir S.e s δ a X w) =
          k2KPrimeDir S.e s δ (fun x => star (a x)) X.bar (star w)) ∧
      -- (f)(e)
      (∀ X : K2Dir n, X.IsTangent S.e → ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ w : L2Fn n,
        ENNReal.ofReal (‖k2KPrimeDir S.e s δ a X w‖ ^ 2) ≤
          ENNReal.ofReal C * tanNormSq S.e s w)) := by
  -- the two real tangent directions behind `P_k`, `P̄_k`
  have ht : ∀ x : Cn n, inner ℝ (tanPart S.e x) S.e = 0 := k17_inner_tanPart_e S.norm_e
  have hA := fun (δ : ℝ) (hδ : 0 < δ) => @k41_isWeakDeriv _ S _ hs0 hs1 _ ha δ hδ
  have hB := fun (δ : ℝ) (hδ : 0 < δ) => k41_bound S hs0 hs1 ha hδ
  have hC := fun (δ : ℝ) (hδ : 0 < δ) => k41_schwartz S hs0 hs1 ha hδ
  have hD := fun (δ : ℝ) (hδ : 0 < δ) => @k41_star _ S _ hs0 hs1 _ ha δ hδ
  have hE := k41_tan_bound S hs0 hs1 ha
  refine ⟨fun δ hδ v hv w => hA δ hδ hv w, ?_, fun δ hδ v φ => hC δ hδ v φ,
    fun δ hδ v hv w => hD δ hδ hv w, hE, ?_, ?_, ?_, ?_⟩
  · -- (b)
    intro δ hδ
    obtain ⟨C, hC0, hCb⟩ := hB δ hδ
    exact ⟨C, hC0, fun v hv => ⟨k41_add S hs0 hs1 ha hδ hv, k41_smul S hs0 hs1 ha hδ hv,
      hCb v hv⟩⟩
  · -- (f)(b)
    intro δ hδ X hX
    obtain ⟨C, hC0, hCb⟩ := hB δ hδ
    cases X with
    | real v =>
      have hv : inner ℝ v S.e = 0 := (k2d_isTangent_real _ _).mp hX
      simp only [k2d_KPrimeDir_real]
      exact ⟨k41_add S hs0 hs1 ha hδ hv, k41_smul S hs0 hs1 ha hδ hv,
        ⟨C * ‖v‖, by positivity, fun w => hCb v hv w⟩⟩
    | P k =>
      simp only [k2d_KPrimeDir_P, k41_P_eq]
      exact ⟨k41_comb_add S hs0 hs1 ha hδ (ht _) (ht _) _ _,
        k41_comb_smul S hs0 hs1 ha hδ (ht _) (ht _) _ _,
        ⟨_, by positivity, k41_comb_bound S (ht _) (ht _) k41_norm_half
          k41_norm_I_half hCb⟩⟩
    | Pbar k =>
      simp only [k2d_KPrimeDir_Pbar, k41_Pbar_eq]
      exact ⟨k41_comb_add S hs0 hs1 ha hδ (ht _) (ht _) _ _,
        k41_comb_smul S hs0 hs1 ha hδ (ht _) (ht _) _ _,
        ⟨_, by positivity, k41_comb_bound S (ht _) (ht _) k41_norm_half
          k41_norm_neg_I_half hCb⟩⟩
  · -- (f)(c)
    intro δ hδ X φ
    cases X with
    | real v => exact hC δ hδ v φ
    | P k =>
      rw [k2d_KPrimeDir_P, k41_P_eq, hC δ hδ, hC δ hδ, ← k41_toLp_comb]
      show _ = (tanDbarS S.e k (k2CommS S.e s δ a φ)).toLp 2 volume
      rw [k41_tanDbarS_eq]
    | Pbar k =>
      rw [k2d_KPrimeDir_Pbar, k41_Pbar_eq, hC δ hδ, hC δ hδ, ← k41_toLp_comb]
      show _ = (tanDzS S.e k (k2CommS S.e s δ a φ)).toLp 2 volume
      rw [k41_tanDzS_eq]
  · -- (f)(d)
    intro δ hδ X hX w
    cases X with
    | real v => exact hD δ hδ ((k2d_isTangent_real _ _).mp hX) w
    | P k =>
      rw [k2d_bar_P, k2d_KPrimeDir_P, k2d_KPrimeDir_Pbar, k41_P_eq, k41_Pbar_eq, k41_star_comb,
        hD δ hδ (ht _), hD δ hδ (ht _)]
      congr 2 <;> simp [Complex.conj_I, neg_div]
    | Pbar k =>
      rw [k2d_bar_Pbar, k2d_KPrimeDir_P, k2d_KPrimeDir_Pbar, k41_P_eq, k41_Pbar_eq, k41_star_comb,
        hD δ hδ (ht _), hD δ hδ (ht _)]
      congr 2 <;> simp [Complex.conj_I, neg_div]
  · -- (f)(e)
    intro X hX
    obtain ⟨C, hC1, hCb⟩ := hE
    have hC0 : 0 ≤ C := zero_le_one.trans hC1
    cases X with
    | real v =>
      have hv : inner ℝ v S.e = 0 := (k2d_isTangent_real _ _).mp hX
      refine ⟨max 1 (C * ‖v‖ ^ 2), le_max_left _ _, fun δ hδ w => ?_⟩
      refine (hCb δ hδ v hv w).trans ?_
      gcongr
      exact le_max_right _ _
    | P k =>
      refine ⟨max 1 (2 * (C * ‖tanPart S.e (EuclideanSpace.single k 1)‖ ^ 2) +
        2 * (C * ‖tanPart S.e (EuclideanSpace.single k Complex.I)‖ ^ 2)), le_max_left _ _,
        fun δ hδ w => ?_⟩
      rw [k2d_KPrimeDir_P, k41_P_eq]
      refine (k41_ennreal_comb (k41_norm_comb_le k41_norm_half k41_norm_I_half _ _)
        (by positivity) (by positivity) (hCb δ hδ _ (ht _) w) (hCb δ hδ _ (ht _) w)).trans ?_
      gcongr
      exact le_max_right _ _
    | Pbar k =>
      refine ⟨max 1 (2 * (C * ‖tanPart S.e (EuclideanSpace.single k 1)‖ ^ 2) +
        2 * (C * ‖tanPart S.e (EuclideanSpace.single k Complex.I)‖ ^ 2)), le_max_left _ _,
        fun δ hδ w => ?_⟩
      rw [k2d_KPrimeDir_Pbar, k41_Pbar_eq]
      refine (k41_ennreal_comb (k41_norm_comb_le k41_norm_half k41_norm_neg_I_half _ _)
        (by positivity) (by positivity) (hCb δ hδ _ (ht _) w) (hCb δ hδ _ (ht _) w)).trans ?_
      gcongr
      exact le_max_right _ _

end CConvexGromov.Paper
