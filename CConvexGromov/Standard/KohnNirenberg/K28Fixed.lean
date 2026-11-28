import CConvexGromov.Standard.KohnNirenberg.K17Superpos

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.28: first-order commutators for a fixed `δ > 0`

For fixed `δ > 0` the symbol `m_δ(ξ) = f_δ(ξ')` has gradient `|∇f_δ(y)| ≤ δ^{-1/2} (1+|y|²)^{-1/2}`
(`k28_norm_fderiv_le`), so by the mean value theorem and Peetre's inequality (exponent `-1/2`)
`|m_δ(ξ) - m_δ(ξ-ζ)| ≤ 2 δ^{-1/2} (1+|ζ|)³ (1+|(ξ-ζ)'|²)^{-1/2}`, and for `v ⊥ e`
`|m_δ(ξ) - m_δ(ξ-ζ)| |⟨v,ξ⟩| ≤ 2 δ^{-1/2} (1+|ζ|)⁴ |v|` (`k28_symbol_sub_inner_le`).
* `K28PairBound e s δ a K`: `|⟪z, [Λ_δ, a] w⟫| ≤ K |v| ‖y‖ ‖w‖` whenever `𝓕z = -2πi⟨v,ξ⟩ 𝓕y`;
* `k28_pairBound_char`, `k28_pairBound_superpos`, `k28_pairBound_add`: for a character, a
 superposition of characters (as in node 18.27.17), and along `a = a₀ + a₁ + a₂`;
* `k28_exists_deriv`: duality with truncations gives the weak derivative `G` with `‖G‖ ≤ K|v|‖w‖`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace SchwartzMap

variable {n : ℕ}

/-- `|g'(q)| ≤ q^{s/2-1} (1+δq)^{-1/2} / 2`. -/
lemma k28_gd_le {s δ q : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hδ : 0 ≤ δ) (hq : 1 ≤ q) :
    |k17gd s δ q| ≤ q ^ (s / 2 - 1) * (1 + δ * q) ^ (-(1 / 2 : ℝ)) / 2 := by
  unfold k17gd
  have hq0 : 0 < q := by linarith
  have hdq : 0 ≤ δ * q := mul_nonneg hδ hq0.le
  set u := 1 + δ * q with hu
  have hu1 : 1 ≤ u := by linarith
  have hu0 : 0 < u := by linarith
  set A := q ^ (s / 2 - 1) with hA
  set B := u ^ (-(1 / 2 : ℝ)) with hB
  have hA0 : 0 < A := Real.rpow_pos_of_pos hq0 _
  have hB0 : 0 < B := Real.rpow_pos_of_pos hu0 _
  have e1 : q ^ (s / 2) = A * q := by
    rw [hA, Real.rpow_sub_one hq0.ne']
    field_simp
  have e2 : u ^ (-(1 / 2 : ℝ) - 1) = B / u := by
    rw [hB, Real.rpow_sub_one hu0.ne']
  have hexpr : s / 2 * A * B + A * q * (δ * (-(1 / 2 : ℝ)) * (B / u)) =
      A * B / 2 * (s - δ * q / u) := by
    field_simp
    ring
  rw [e1, e2, hexpr, abs_mul, abs_of_pos (by positivity : 0 < A * B / 2)]
  have ht0 : 0 ≤ δ * q / u := div_nonneg hdq hu0.le
  have ht1 : δ * q / u ≤ 1 := by rw [div_le_one hu0]; linarith
  have habs : |s - δ * q / u| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc A * B / 2 * |s - δ * q / u| ≤ A * B / 2 * 1 := by gcongr
    _ = A * B / 2 := mul_one _

/-- For fixed `δ > 0`: `|∇f_δ(y)| ≤ δ^{-1/2} (1+|y|²)^{-1/2}`. -/
lemma k28_norm_fderiv_le {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hδ : 0 < δ) (y : Cn n) :
    |k17gd s δ (1 + ‖y‖ ^ 2)| * (2 * ‖y‖) ≤
      δ ^ (-(1 / 2 : ℝ)) * (1 + ‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  set q : ℝ := 1 + ‖y‖ ^ 2 with hqdef
  have hq : (1 : ℝ) ≤ q := by nlinarith [sq_nonneg ‖y‖]
  have hq0 : (0 : ℝ) < q := by linarith
  have h1 := k28_gd_le hs0 hs1 hδ.le hq
  have h2 : ‖y‖ ≤ q ^ (1 / 2 : ℝ) := k17_norm_le_rpow_half y
  have h3 : (1 + δ * q) ^ (-(1 / 2 : ℝ)) ≤ δ ^ (-(1 / 2 : ℝ)) * q ^ (-(1 / 2 : ℝ)) := by
    rw [← Real.mul_rpow hδ.le hq0.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have h4 : q ^ (s / 2 - 1) ≤ q ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hA0 : 0 ≤ q ^ (s / 2 - 1) := by positivity
  have hB0 : 0 ≤ (1 + δ * q) ^ (-(1 / 2 : ℝ)) := by positivity
  have h5 : |k17gd s δ q| ≤ q ^ (-(1 / 2 : ℝ)) * (δ ^ (-(1 / 2 : ℝ)) * q ^ (-(1 / 2 : ℝ))) / 2 :=
    h1.trans (by gcongr)
  calc |k17gd s δ q| * (2 * ‖y‖)
      ≤ q ^ (-(1 / 2 : ℝ)) * (δ ^ (-(1 / 2 : ℝ)) * q ^ (-(1 / 2 : ℝ))) / 2 *
          (2 * q ^ (1 / 2 : ℝ)) := by
        gcongr
    _ = δ ^ (-(1 / 2 : ℝ)) * q ^ (-(1 / 2 : ℝ)) * (q ^ (-(1 / 2 : ℝ)) * q ^ (1 / 2 : ℝ)) := by
        ring
    _ = δ ^ (-(1 / 2 : ℝ)) * q ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_add hq0]
        norm_num

/-- The mean value estimate for `f_δ`, fixed `δ > 0`. -/
theorem k28_f_sub_le {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hδ : 0 < δ) (p q : Cn n) :
    |k17f s δ (p + q) - k17f s δ p| ≤
      2 * δ ^ (-(1 / 2 : ℝ)) * (1 + ‖q‖) ^ 3 * (1 + ‖p‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  choose L hL hLn using fun y : Cn n => k17_hasFDerivAt_f (s := s) hδ.le y
  have hmem : ∀ y ∈ segment ℝ p (p + q), ‖y - p‖ ≤ ‖q‖ := by
    intro y hy
    rw [segment_eq_image'] at hy
    obtain ⟨θ, hθ, rfl⟩ := hy
    rw [add_sub_cancel_left, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hθ.1]
    exact mul_le_of_le_one_left (norm_nonneg q) hθ.2
  have hD0 : 0 ≤ δ ^ (-(1 / 2 : ℝ)) := by positivity
  have hbound : ∀ y ∈ segment ℝ p (p + q),
      ‖L y‖ ≤ δ ^ (-(1 / 2 : ℝ)) * (2 * (1 + ‖q‖ ^ 2) * (1 + ‖p‖ ^ 2) ^ (-(1 / 2 : ℝ))) := by
    intro y hy
    refine (hLn y).trans ((k28_norm_fderiv_le hs0 hs1 hδ y).trans ?_)
    have hP := k17_peetre (le_refl (0 : ℝ)) zero_le_one y p
    have he : ((0 : ℝ) - 1) / 2 = -(1 / 2 : ℝ) := by norm_num
    rw [he] at hP
    refine mul_le_mul_of_nonneg_left (hP.trans ?_) hD0
    gcongr
    exact hmem y hy
  have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun y _ => (hL y).hasFDerivWithinAt) hbound (convex_segment p (p + q))
    (left_mem_segment ℝ p (p + q)) (right_mem_segment ℝ p (p + q))
  rw [Real.norm_eq_abs, add_sub_cancel_left] at hmvt
  refine hmvt.trans ?_
  have hX : 0 ≤ (1 + ‖p‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by positivity
  have hq : (1 + ‖q‖ ^ 2) * ‖q‖ ≤ (1 + ‖q‖) ^ 3 := by
    nlinarith [norm_nonneg q, sq_nonneg ‖q‖, pow_nonneg (norm_nonneg q) 3]
  calc δ ^ (-(1 / 2 : ℝ)) * (2 * (1 + ‖q‖ ^ 2) * (1 + ‖p‖ ^ 2) ^ (-(1 / 2 : ℝ))) * ‖q‖
      = 2 * δ ^ (-(1 / 2 : ℝ)) * ((1 + ‖q‖ ^ 2) * ‖q‖) * (1 + ‖p‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
        ring
    _ ≤ 2 * δ ^ (-(1 / 2 : ℝ)) * (1 + ‖q‖) ^ 3 * (1 + ‖p‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by gcongr

/-- `|m_δ(ξ) - m_δ(ξ-ζ)| ≤ 2 δ^{-1/2} (1+|ζ|)³ (1+|(ξ-ζ)'|²)^{-1/2}`. -/
theorem k28_symbol_sub_le {e : Cn n} (he : ‖e‖ = 1) {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hδ : 0 < δ) (ξ ζ : Cn n) :
    |tanSymbol e s δ ξ - tanSymbol e s δ (ξ - ζ)| ≤
      2 * δ ^ (-(1 / 2 : ℝ)) * (1 + ‖ζ‖) ^ 3 * (1 + ‖tanPart e (ξ - ζ)‖ ^ 2) ^ (-(1 / 2 : ℝ)) := by
  rw [k17_tanSymbol_eq, k17_tanSymbol_eq]
  have hξ : tanPart e ξ = tanPart e (ξ - ζ) + tanPart e ζ := by
    rw [k17_tanPart_sub]
    abel
  rw [hξ]
  refine (k28_f_sub_le hs0 hs1 hδ _ _).trans ?_
  gcongr
  exact k17_norm_tanPart_le he ζ

/-- For `v ⊥ e`: `|m_δ(ξ) - m_δ(ξ-ζ)| |⟨v, ξ⟩| ≤ 2 δ^{-1/2} (1+|ζ|)⁴ |v|`. -/
theorem k28_symbol_sub_inner_le {e : Cn n} (he : ‖e‖ = 1) {s δ : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) (hδ : 0 < δ) {v : Cn n} (hv : inner ℝ v e = 0) (ξ ζ : Cn n) :
    |tanSymbol e s δ ξ - tanSymbol e s δ (ξ - ζ)| * |inner ℝ v ξ| ≤
      2 * δ ^ (-(1 / 2 : ℝ)) * (1 + ‖ζ‖) ^ 4 * ‖v‖ := by
  set Q : ℝ := 1 + ‖tanPart e (ξ - ζ)‖ ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  have hQ1 : 1 ≤ Q ^ (1 / 2 : ℝ) :=
    Real.one_le_rpow (by nlinarith [sq_nonneg ‖tanPart e (ξ - ζ)‖]) (by norm_num)
  have hin : |inner ℝ v ξ| ≤ ‖v‖ * ((1 + ‖ζ‖) * Q ^ (1 / 2 : ℝ)) := by
    have e1 : inner ℝ v ξ = inner ℝ v (tanPart e (ξ - ζ)) + inner ℝ v ζ := by
      rw [k17_inner_tanPart hv, ← inner_add_right, sub_add_cancel]
    rw [e1]
    refine (abs_add_le _ _).trans ?_
    have h1 := (abs_real_inner_le_norm v (tanPart e (ξ - ζ))).trans
      (mul_le_mul_of_nonneg_left (k17_norm_le_rpow_half (tanPart e (ξ - ζ))) (norm_nonneg v))
    have h2 := abs_real_inner_le_norm v ζ
    have h3 : ‖v‖ * ‖ζ‖ ≤ ‖v‖ * (‖ζ‖ * Q ^ (1 / 2 : ℝ)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (norm_nonneg ζ) hQ1) (norm_nonneg v)
    nlinarith
  calc |tanSymbol e s δ ξ - tanSymbol e s δ (ξ - ζ)| * |inner ℝ v ξ|
      ≤ (2 * δ ^ (-(1 / 2 : ℝ)) * (1 + ‖ζ‖) ^ 3 * Q ^ (-(1 / 2 : ℝ))) *
          (‖v‖ * ((1 + ‖ζ‖) * Q ^ (1 / 2 : ℝ))) :=
        mul_le_mul (k28_symbol_sub_le he hs0 hs1 hδ ξ ζ) hin (abs_nonneg _) (by positivity)
    _ = 2 * δ ^ (-(1 / 2 : ℝ)) * (1 + ‖ζ‖) ^ 4 * ‖v‖ *
          (Q ^ (-(1 / 2 : ℝ)) * Q ^ (1 / 2 : ℝ)) := by ring
    _ = 2 * δ ^ (-(1 / 2 : ℝ)) * (1 + ‖ζ‖) ^ 4 * ‖v‖ := by
        rw [← Real.rpow_add hQ0]
        norm_num

/-- The pairing bound for `∂_v [Λ_δ, a]`, fixed `δ`: `|⟪z, [Λ_δ, a] w⟫| ≤ K |v| ‖y‖ ‖w‖` whenever
`𝓕z = -2πi⟨v,ξ⟩ 𝓕y` (`z = -∂_v y`) and `v ⊥ e`. -/
def K28PairBound (e : Cn n) (s δ : ℝ) (a : Cn n → ℂ) (K : ℝ) : Prop :=
  ∀ v : Cn n, inner ℝ v e = 0 → ∀ w y z : L2Fn n,
    ((𝓕 z : L2Fn n) : Cn n → ℂ) =ᵐ[volume] (fun ξ =>
      -(2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)) * ((𝓕 y : L2Fn n) : Cn n → ℂ) ξ) →
    ‖⟪z, tanCommutator e s δ a w⟫_ℂ‖ ≤ K * ‖v‖ * ‖y‖ * ‖w‖

/-- The pairing bound for a single character, `K = 4π δ^{-1/2} (1+|ζ|)⁴`. -/
theorem k28_pairBound_char {e : Cn n} (he : ‖e‖ = 1) {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hδ : 0 < δ) (ζ : Cn n) :
    K28PairBound e s δ (k3Char ζ) (4 * Real.pi * (1 + ‖ζ‖) ^ 4 * δ ^ (-(1 / 2 : ℝ))) := by
  intro v hv w y z hz
  have hmp : MeasurePreserving (fun ξ : Cn n => ξ - ζ) volume volume :=
    measurePreserving_sub_right volume ζ
  set K := 4 * Real.pi * (1 + ‖ζ‖) ^ 4 * δ ^ (-(1 / 2 : ℝ)) with hK
  have hK0 : 0 ≤ K := by positivity
  set D : Cn n → ℝ := fun ξ => tanSymbol e s δ ξ - tanSymbol e s δ (ξ - ζ) with hD
  have hDm : Measurable fun ξ => ((D ξ : ℝ) : ℂ) :=
    Complex.measurable_ofReal.comp ((measurable_tanSymbol e s δ).sub
      ((measurable_tanSymbol e s δ).comp (measurable_id.sub_const ζ)))
  have hsh : AEStronglyMeasurable
      (fun ξ => ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)) volume :=
    (Lp.aestronglyMeasurable (𝓕 w : L2Fn n)).comp_measurePreserving hmp
  have hform : ⟪z, tanCommutator e s δ (k3Char ζ) w⟫_ℂ =
      ∫ ξ, (starRingEnd ℂ) (((𝓕 z : L2Fn n) : Cn n → ℂ) ξ) *
        (((D ξ : ℝ) : ℂ) * ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)) := by
    rw [k17_inner_eq_integral]
    refine integral_congr_ae ?_
    filter_upwards [k17_fourier_comm_char e hs1 hδ ζ w] with ξ hξ
    rw [hξ]
  rw [hform]
  have hcongr : ∀ᵐ ξ ∂volume, (starRingEnd ℂ) (((𝓕 z : L2Fn n) : Cn n → ℂ) ξ) *
      (((D ξ : ℝ) : ℂ) * ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)) =
      (starRingEnd ℂ) (((𝓕 y : L2Fn n) : Cn n → ℂ) ξ) *
        ((((D ξ : ℝ) : ℂ) * (2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))) *
          ((𝓕 w : L2Fn n) : Cn n → ℂ) (ξ - ζ)) := by
    filter_upwards [hz] with ξ hξ
    rw [hξ]
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  rw [integral_congr_ae hcongr]
  have hE : ∀ ξ, ‖((D ξ : ℝ) : ℂ) * (2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ))‖ ≤
      K * ‖v‖ := by
    intro ξ
    rw [norm_mul, k17_norm_twoPiI, Complex.norm_real, Real.norm_eq_abs]
    have := k28_symbol_sub_inner_le he hs0 hs1 hδ hv ξ ζ
    calc |D ξ| * (2 * Real.pi * |inner ℝ v ξ|)
        = 2 * Real.pi * (|D ξ| * |inner ℝ v ξ|) := by ring
      _ ≤ 2 * Real.pi * (2 * δ ^ (-(1 / 2 : ℝ)) * (1 + ‖ζ‖) ^ 4 * ‖v‖) := by gcongr
      _ = _ := by rw [hK]; ring
  have hB := k17_lintegral_bound0 hE ζ w
  have hEm : Measurable fun ξ : Cn n => ((D ξ : ℝ) : ℂ) *
      (2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)) :=
    hDm.mul (by fun_prop)
  refine (k17_cs (Lp.aestronglyMeasurable _) (hEm.aestronglyMeasurable.mul hsh)
    (norm_nonneg y) (by positivity) (le_of_eq (k17_lintegral_fourier_sq y)) hB).trans
    (le_of_eq ?_)
  ring

section Superpos

variable {Z : Type*} [MeasurableSpace Z] {ν : Measure Z} [SFinite ν]

/-- The pairing bound for a superposition of characters. -/
theorem k28_pairBound_superpos {e : Cn n} (he : ‖e‖ = 1) {s δ : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    (hδ : 0 < δ) {ι : Z → Cn n} (hι : Measurable ι) {c : Z → ℂ}
    (hcm : AEStronglyMeasurable c ν) (hc : Integrable (fun ζ => ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4) ν)
    {a : Cn n → ℂ} (hac : Continuous a) (ha : ∀ x, a x = ∫ ζ, c ζ * k3Char (ι ζ) x ∂ν) :
    K28PairBound e s δ a
      (4 * Real.pi * (∫ ζ, ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4 ∂ν) * δ ^ (-(1 / 2 : ℝ))) := by
  intro v hv w y z hz
  rw [k17_inner_comm_superpos e hs1 hδ hι hcm hc hac ha]
  refine (k17_norm_integral_superpos hc
    (B := δ ^ (-(1 / 2 : ℝ)) * ‖v‖ * ‖y‖ * ‖w‖) fun ζ => ?_).trans (le_of_eq (by ring))
  exact (k28_pairBound_char he hs0 hs1 hδ (ι ζ) v hv w y z hz).trans (le_of_eq (by ring))

end Superpos

/-- The pairing bounds add up along `a = a₀ + a₁ + a₂` (the constant `a₀` commutes with `Λ_δ`). -/
theorem k28_pairBound_add {e : Cn n} {s δ : ℝ} {a a₁ a₂ : Cn n → ℂ} {a₀ : ℂ}
    (h1 : Continuous a₁) {M₁ : ℝ} (hM₁ : ∀ x, ‖a₁ x‖ ≤ M₁)
    (h2 : Continuous a₂) {M₂ : ℝ} (hM₂ : ∀ x, ‖a₂ x‖ ≤ M₂)
    (ha : ∀ x, a x = a₀ + a₁ x + a₂ x) {K₁ K₂ : ℝ}
    (hP₁ : K28PairBound e s δ a₁ K₁) (hP₂ : K28PairBound e s δ a₂ K₂) :
    K28PairBound e s δ a (K₁ + K₂) := by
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
  have hsplit : ∀ w, tanCommutator e s δ a w =
      tanCommutator e s δ a₁ w + tanCommutator e s δ a₂ w := by
    intro w
    unfold tanCommutator
    rw [hmul, hmul, map_add, map_add, map_smul]
    abel
  intro v hv w y z hz
  rw [hsplit, inner_add_right]
  refine (norm_add_le _ _).trans ?_
  have := hP₁ v hv w y z hz
  have := hP₂ v hv w y z hz
  have e : (K₁ + K₂) * ‖v‖ * ‖y‖ * ‖w‖ = K₁ * ‖v‖ * ‖y‖ * ‖w‖ + K₂ * ‖v‖ * ‖y‖ * ‖w‖ := by ring
  linarith

/-- From a pairing bound to an operator bound. -/
lemma k28_norm_le_of_inner {u : L2Fn n} {B : ℝ} (hB : 0 ≤ B)
    (h : ‖⟪u, u⟫_ℂ‖ ≤ B * ‖u‖) : ‖u‖ ≤ B := by
  have h2 : ‖⟪u, u⟫_ℂ‖ = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [h2] at h
  nlinarith [norm_nonneg u]

/-- The weak derivative `∂_v [Λ_δ, a] w ∈ L²` from the pairing bound: duality with truncations of
`2πi⟨v,ξ⟩ 𝓕([Λ_δ,a]w)`, monotone convergence, and the converse of node 18.27.9. -/
theorem k28_exists_deriv {e : Cn n} {s δ K : ℝ} {a : Cn n → ℂ} (hK : 0 ≤ K)
    {v : Cn n} {w : L2Fn n}
    (h3 : ∀ y z : L2Fn n,
      ((𝓕 z : L2Fn n) : Cn n → ℂ) =ᵐ[volume] (fun ξ =>
        -(2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)) * ((𝓕 y : L2Fn n) : Cn n → ℂ) ξ) →
      ‖⟪z, tanCommutator e s δ a w⟫_ℂ‖ ≤ K * ‖v‖ * ‖y‖ * ‖w‖) :
    ∃ G : L2Fn n, IsWeakDeriv v (tanCommutator e s δ a w) G ∧ ‖G‖ ≤ K * ‖v‖ * ‖w‖ := by
  set u := tanCommutator e s δ a w with hu
  set U : Cn n → ℂ := ((𝓕 u : L2Fn n) : Cn n → ℂ) with hU
  set Mb := K * ‖v‖ * ‖w‖ with hMb
  have hMb0 : 0 ≤ Mb := by positivity
  set m : Cn n → ℂ := fun ξ => 2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ) with hm
  have hmc : Continuous m := by fun_prop
  have hmb : ∀ ξ, ‖m ξ‖ ≤ 2 * Real.pi * ‖v‖ * ‖ξ‖ := fun ξ => by
    show ‖2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)‖ ≤ _
    rw [k17_norm_twoPiI]
    calc 2 * Real.pi * |inner ℝ v ξ| ≤ 2 * Real.pi * (‖v‖ * ‖ξ‖) := by
          gcongr
          exact abs_real_inner_le_norm v ξ
      _ = _ := by ring
  have hconj : ∀ ξ, (starRingEnd ℂ) (m ξ) = -m ξ := fun ξ => by
    simp only [hm, map_mul, Complex.conj_I, Complex.conj_ofReal, map_ofNat]
    ring
  set f : Cn n → ℂ := fun ξ => m ξ * U ξ with hf
  have hUm : StronglyMeasurable U := Lp.stronglyMeasurable _
  have hfm : StronglyMeasurable f := hmc.stronglyMeasurable.mul hUm
  -- truncations
  set A : ℕ → Set (Cn n) := fun k => {ξ | ‖ξ‖ ≤ k ∧ ‖U ξ‖ ≤ k} with hA
  have hAm : ∀ k, MeasurableSet (A k) := fun k =>
    (measurableSet_le continuous_norm.measurable measurable_const).inter
      (measurableSet_le hUm.measurable.norm measurable_const)
  have hmono : Monotone A := fun k k' hkk' ξ hξ =>
    ⟨hξ.1.trans (by exact_mod_cast hkk'), hξ.2.trans (by exact_mod_cast hkk')⟩
  have hkey : ∀ k, ∫⁻ ξ, (A k).indicator (fun ξ => ‖f ξ‖ₑ ^ 2) ξ ≤ ENNReal.ofReal (Mb ^ 2) := by
    intro k
    set h : Cn n → ℂ := (A k).indicator f with hh
    have hbound : ∀ ξ, ‖h ξ‖ ≤ 2 * Real.pi * ‖v‖ * k * k := by
      intro ξ
      by_cases hξ : ξ ∈ A k
      · rw [hh, Set.indicator_of_mem hξ]
        show ‖m ξ * U ξ‖ ≤ _
        rw [norm_mul]
        calc ‖m ξ‖ * ‖U ξ‖ ≤ (2 * Real.pi * ‖v‖ * ‖ξ‖) * k :=
              mul_le_mul (hmb ξ) hξ.2 (norm_nonneg _) (by positivity)
          _ ≤ 2 * Real.pi * ‖v‖ * k * k := by
              gcongr
              exact hξ.1
      · rw [hh, Set.indicator_of_notMem hξ, norm_zero]
        positivity
    have hsupp : HasCompactSupport h := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Cn n) k) fun ξ hξ => ?_
      refine Set.indicator_of_notMem (fun hA' => hξ ?_) f
      rw [Metric.mem_closedBall, dist_zero_right]
      exact hA'.1
    have hhm : MemLp h 2 volume :=
      hsupp.memLp_of_bound (hfm.indicator (hAm k)).aestronglyMeasurable _
        (Filter.Eventually.of_forall hbound)
    set h' : Cn n → ℂ := fun ξ => -m ξ * h ξ with hh'
    have hsupp' : HasCompactSupport h' := by
      refine HasCompactSupport.intro (isCompact_closedBall (0 : Cn n) k) fun ξ hξ => ?_
      have : h ξ = 0 := by
        refine Set.indicator_of_notMem (fun hA' => hξ ?_) f
        rw [Metric.mem_closedBall, dist_zero_right]
        exact hA'.1
      show -m ξ * h ξ = 0
      rw [this, mul_zero]
    have hbound' : ∀ ξ, ‖h' ξ‖ ≤ 2 * Real.pi * ‖v‖ * k * (2 * Real.pi * ‖v‖ * k * k) := by
      intro ξ
      show ‖-m ξ * h ξ‖ ≤ _
      rw [norm_mul, norm_neg]
      by_cases hξ : ξ ∈ A k
      · exact mul_le_mul ((hmb ξ).trans (by gcongr; exact hξ.1)) (hbound ξ) (norm_nonneg _)
          (by positivity)
      · rw [hh, Set.indicator_of_notMem hξ, norm_zero, mul_zero]
        positivity
    have hh'm : MemLp h' 2 volume :=
      hsupp'.memLp_of_bound
        ((hmc.aestronglyMeasurable.neg).mul (hfm.indicator (hAm k)).aestronglyMeasurable) _
        (Filter.Eventually.of_forall hbound')
    set Y : L2Fn n := hhm.toLp h with hY
    set Z' : L2Fn n := hh'm.toLp h' with hZ'
    have hy : 𝓕 (𝓕⁻ Y) = Y := fourier_fourierInv_eq Y
    have hz : 𝓕 (𝓕⁻ Z') = Z' := fourier_fourierInv_eq Z'
    have hcond : ((𝓕 (𝓕⁻ Z') : L2Fn n) : Cn n → ℂ) =ᵐ[volume] fun ξ =>
        -(2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)) *
          ((𝓕 (𝓕⁻ Y) : L2Fn n) : Cn n → ℂ) ξ := by
      rw [hz, hy]
      filter_upwards [hh'm.coeFn_toLp, hhm.coeFn_toLp] with ξ h1 h2
      rw [h1, h2]
    have hb := h3 (𝓕⁻ Y) (𝓕⁻ Z') hcond
    have hinner : ⟪(𝓕⁻ Z' : L2Fn n), u⟫_ℂ = ⟪Y, Y⟫_ℂ := by
      rw [← Lp.inner_fourier_eq (𝓕⁻ Z') u, hz, L2.inner_def, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hh'm.coeFn_toLp, hhm.coeFn_toLp] with ξ h1 h2
      rw [h1, h2, RCLike.inner_apply, RCLike.inner_apply]
      show U ξ * (starRingEnd ℂ) (-m ξ * h ξ) = h ξ * (starRingEnd ℂ) (h ξ)
      by_cases hξ : ξ ∈ A k
      · rw [hh, Set.indicator_of_mem hξ]
        show U ξ * (starRingEnd ℂ) (-m ξ * (m ξ * U ξ)) =
          m ξ * U ξ * (starRingEnd ℂ) (m ξ * U ξ)
        rw [map_mul, map_mul, map_neg, hconj]
        ring
      · rw [hh, Set.indicator_of_notMem hξ]
        simp
    have hyY : ‖(𝓕⁻ Y : L2Fn n)‖ = ‖Y‖ := by
      rw [← Lp.norm_fourier_eq (𝓕⁻ Y), hy]
    rw [hinner, hyY] at hb
    have hYle : ‖Y‖ ≤ Mb := k28_norm_le_of_inner hMb0 (hb.trans (le_of_eq (by rw [hMb]; ring)))
    have heq : ∫⁻ ξ, (A k).indicator (fun ξ => ‖f ξ‖ₑ ^ 2) ξ =
        ∫⁻ ξ, ‖(Y : Cn n → ℂ) ξ‖ₑ ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hhm.coeFn_toLp] with ξ h2
      rw [h2, hh]
      by_cases hξ : ξ ∈ A k
      · rw [Set.indicator_of_mem hξ, Set.indicator_of_mem hξ]
      · rw [Set.indicator_of_notMem hξ, Set.indicator_of_notMem hξ]
        simp
    rw [heq, L2Fn.lintegral_enorm_sq]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hYle 2)
  -- monotone convergence
  have hfin : ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 ≤ ENNReal.ofReal (Mb ^ 2) := by
    have hsup : ∀ ξ, ‖f ξ‖ₑ ^ 2 = ⨆ k, (A k).indicator (fun ξ => ‖f ξ‖ₑ ^ 2) ξ := by
      intro ξ
      refine le_antisymm ?_ (iSup_le fun k => Set.indicator_le_self _ _ ξ)
      obtain ⟨k, hk⟩ := exists_nat_ge (max ‖ξ‖ ‖U ξ‖)
      refine le_iSup_of_le k ?_
      have hk' : ξ ∈ A k := ⟨(le_max_left _ _).trans hk, (le_max_right _ _).trans hk⟩
      rw [Set.indicator_of_mem hk']
    rw [lintegral_congr hsup, lintegral_iSup]
    · exact iSup_le hkey
    · intro k
      exact (hfm.measurable.enorm.pow_const 2).indicator (hAm k)
    · intro k k' hkk' ξ
      exact Set.indicator_le_indicator_of_subset (hmono hkk') (fun _ => bot_le) ξ
  have hfL : MemLp f 2 volume := by
    rw [memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable]
    refine ⟨(continuous_pow 2).comp_aestronglyMeasurable hfm.aestronglyMeasurable.norm, ?_⟩
    have e1 : ∫⁻ ξ, ‖‖f ξ‖ ^ 2‖ₑ = ∫⁻ ξ, ‖f ξ‖ₑ ^ 2 := lintegral_congr fun ξ => by
      rw [Real.enorm_eq_ofReal (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rw [HasFiniteIntegral, e1]
    exact hfin.trans_lt ENNReal.ofReal_lt_top
  have hG : ((𝓕 (𝓕⁻ (hfL.toLp f)) : L2Fn n) : Cn n → ℂ) =ᵐ[volume] f := by
    rw [fourier_fourierInv_eq]
    exact hfL.coeFn_toLp
  refine ⟨𝓕⁻ (hfL.toLp f), k17_isWeakDeriv_of_fourier hG, ?_⟩
  have hsq : ENNReal.ofReal (‖(𝓕⁻ (hfL.toLp f) : L2Fn n)‖ ^ 2) ≤ ENNReal.ofReal (Mb ^ 2) := by
    rw [← k17_lintegral_fourier_sq, lintegral_congr_ae (hG.mono fun ξ hξ => by rw [hξ])]
    exact hfin
  have hsq' := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hsq
  nlinarith [norm_nonneg (𝓕⁻ (hfL.toLp f) : L2Fn n)]

end CConvexGromov.Standard.KohnNirenberg
