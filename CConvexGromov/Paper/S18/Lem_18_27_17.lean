import CConvexGromov.Standard.KohnNirenberg.K1Defs
import CConvexGromov.Standard.KohnNirenberg.K17Superpos

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Commutator of a tangential multiplier with a function, node 18.27.17

Proof: `a = a₀ + a₁ + a₂`; `a₁` and `a₂` are superpositions of characters `χ_ζ = e^{2πi⟨·,ζ⟩}` with
`∫ |c(ζ)| (1+|ζ|)⁴ < ∞` (`k17_rep_inv`, `k17_rep_schwartz`); for one character
`𝓕([Λ_δ, χ_ζ] w)(ξ) = (m_δ(ξ) - m_δ(ξ-ζ)) ŵ(ξ-ζ)` and the symbol estimate
`|m_δ(ξ) - m_δ(ξ-ζ)| ≤ 2(1+|ζ|)³ (1+|(ξ-ζ)'|²)^{(s-1)/2}` (uniform in `δ`) give three pairing
bounds (`K17PairBound`), which pass through the superposition by Fubini. Here the pairing bounds
are turned into the four conclusions: (1), (2) by pairing with `[Λ_δ, a] w` itself, (3) by duality
with truncations of `2πi⟨v,ξ⟩ 𝓕([Λ_δ,a]w)` and `k17_isWeakDeriv_of_fourier`, and (4) from (1),
`Λ_δ(a w) = a Λ_δ w + [Λ_δ, a] w` and monotone convergence `‖Λ_{δ_k} g‖² ↑ |||g|||_s²` along
`δ_k = 1/(k+1)` (proved here directly; node 18.27.15 is not used).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace SchwartzMap

/-- `‖w‖² ≤ |||w|||_s²` for `s ≥ 0`. -/
theorem k17_normSq_le_tanNormSq {n : ℕ} (e : Cn n) {s : ℝ} (hs0 : 0 ≤ s) (w : L2Fn n) :
    ENNReal.ofReal (‖w‖ ^ 2) ≤ tanNormSq e s w := by
  rw [← k17_lintegral_fourier_sq w]
  unfold tanNormSq
  refine lintegral_mono fun ξ => ?_
  have h1 : 1 ≤ tanWeight e s ξ := by
    unfold tanWeight
    exact Real.one_le_rpow (by nlinarith [sq_nonneg ‖tanPart e ξ‖]) hs0
  calc ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 = 1 * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 :=
        (one_mul _).symm
    _ ≤ ENNReal.ofReal (tanWeight e s ξ) * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
        gcongr
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal h1

/-- From the first pairing bound to an operator bound. -/
theorem k17_norm_le_of_inner {n : ℕ} {u : L2Fn n} {B : ℝ} (hB : 0 ≤ B)
    (h : ‖⟪u, u⟫_ℂ‖ ≤ B * ‖u‖) : ‖u‖ ≤ B := by
  have h2 : ‖⟪u, u⟫_ℂ‖ = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    simp
  rw [h2] at h
  nlinarith [norm_nonneg u]

/-- The `X [Λ_δ, a]` estimate from the third pairing bound: duality with truncations. -/
theorem k17_exists_deriv {n : ℕ} {e : Cn n} {s δ K : ℝ} {a : Cn n → ℂ} (hK : 0 ≤ K)
    {v : Cn n} {w : L2Fn n} (hT : tanNormSq e s w ≠ ⊤)
    (h3 : ∀ y z : L2Fn n,
      ((𝓕 z : L2Fn n) : Cn n → ℂ) =ᵐ[volume] (fun ξ =>
        -(2 * Real.pi * Complex.I * ((inner ℝ v ξ : ℝ) : ℂ)) * ((𝓕 y : L2Fn n) : Cn n → ℂ) ξ) →
      ‖⟪z, tanCommutator e s δ a w⟫_ℂ‖ ≤ K * ‖v‖ * ‖y‖ * Real.sqrt (tanNormSq e s w).toReal) :
    ∃ G : L2Fn n, IsWeakDeriv v (tanCommutator e s δ a w) G ∧
      ENNReal.ofReal (‖G‖ ^ 2) ≤ ENNReal.ofReal (K ^ 2 * ‖v‖ ^ 2) * tanNormSq e s w := by
  set u := tanCommutator e s δ a w with hu
  set U : Cn n → ℂ := ((𝓕 u : L2Fn n) : Cn n → ℂ) with hU
  set N := (tanNormSq e s w).toReal with hN
  have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
  have hTN : tanNormSq e s w = ENNReal.ofReal N := (ENNReal.ofReal_toReal hT).symm
  set Mb := K * ‖v‖ * Real.sqrt N with hMb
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
    have hYle : ‖Y‖ ≤ Mb := k17_norm_le_of_inner hMb0 (hb.trans (le_of_eq (by rw [hMb]; ring)))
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
  rw [← k17_lintegral_fourier_sq, lintegral_congr_ae (hG.mono fun ξ hξ => by rw [hξ])]
  refine hfin.trans (le_of_eq ?_)
  rw [hTN, ← ENNReal.ofReal_mul (by positivity), hMb, mul_pow, mul_pow, Real.sq_sqrt hN0]

/-- `‖Λ_δ w‖² = ∫ m_δ² |ŵ|²`. -/
theorem k17_normSq_tanBessel {n : ℕ} (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ)
    (w : L2Fn n) :
    ENNReal.ofReal (‖tanBessel e s δ w‖ ^ 2) =
      ∫⁻ ξ, ENNReal.ofReal (tanSymbol e s δ ξ ^ 2) * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
  rw [← k17_lintegral_fourier_sq]
  refine lintegral_congr_ae ?_
  filter_upwards [k17_fourier_tanBessel e hs1 hδ w] with ξ hξ
  have hm := tanSymbol_nonneg e s hδ.le ξ
  rw [hξ, enorm_mul, mul_pow, ← ofReal_norm (x := ((tanSymbol e s δ ξ : ℝ) : ℂ)),
    Complex.norm_real, Real.norm_of_nonneg hm, ENNReal.ofReal_pow hm]

/-- `m_δ² ≤ (1+|ξ'|²)^s`. -/
theorem k17_tanSymbol_sq_le {n : ℕ} (e : Cn n) {s δ : ℝ} (hδ : 0 ≤ δ) (ξ : Cn n) :
    tanSymbol e s δ ξ ^ 2 ≤ tanWeight e s ξ := by
  unfold tanSymbol tanWeight
  set Q : ℝ := 1 + ‖tanPart e ξ‖ ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  have hu : 1 ≤ 1 + δ * Q := by nlinarith
  have hB0 : 0 ≤ (1 + δ * Q) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by linarith) _
  have hB1 : (1 + δ * Q) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hu (by norm_num)
  have hA : (Q ^ (s / 2)) ^ 2 = Q ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
    norm_num
  calc (Q ^ (s / 2) * (1 + δ * Q) ^ (-(1 / 2 : ℝ))) ^ 2
      = (Q ^ (s / 2)) ^ 2 * ((1 + δ * Q) ^ (-(1 / 2 : ℝ))) ^ 2 := mul_pow _ _ _
    _ ≤ (Q ^ (s / 2)) ^ 2 * 1 := by
        gcongr
        exact pow_le_one₀ hB0 hB1
    _ = Q ^ s := by rw [mul_one, hA]

/-- `‖Λ_δ w‖² ≤ |||w|||_s²`. -/
theorem k17_normSq_tanBessel_le {n : ℕ} (e : Cn n) {s δ : ℝ} (hs1 : s ≤ 1) (hδ : 0 < δ)
    (w : L2Fn n) : ENNReal.ofReal (‖tanBessel e s δ w‖ ^ 2) ≤ tanNormSq e s w := by
  rw [k17_normSq_tanBessel e hs1 hδ]
  refine lintegral_mono fun ξ => ?_
  gcongr
  exact k17_tanSymbol_sq_le e hδ.le ξ

/-- Along `δ_k = 1/(k+1)`, `m_{δ_k}²` increases to `(1+|ξ'|²)^s`. -/
theorem k17_tanSymbol_sq_tendsto {n : ℕ} (e : Cn n) (s : ℝ) (ξ : Cn n) :
    Monotone (fun k : ℕ => tanSymbol e s (1 / ((k : ℝ) + 1)) ξ ^ 2) ∧
      Filter.Tendsto (fun k : ℕ => tanSymbol e s (1 / ((k : ℝ) + 1)) ξ ^ 2) Filter.atTop
        (nhds (tanWeight e s ξ)) := by
  unfold tanSymbol tanWeight
  set Q : ℝ := 1 + ‖tanPart e ξ‖ ^ 2 with hQ
  have hQ0 : 0 < Q := by positivity
  have hA0 : 0 ≤ Q ^ (s / 2) := Real.rpow_nonneg hQ0.le _
  have hA : (Q ^ (s / 2)) ^ 2 = Q ^ s := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hQ0.le]
    norm_num
  refine ⟨fun k k' hkk' => ?_, ?_⟩
  · have hk : (1 : ℝ) / ((k' : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) := by
      gcongr
    have h1 : 0 < 1 + 1 / ((k' : ℝ) + 1) * Q := by positivity
    have h2 : (1 + 1 / ((k : ℝ) + 1) * Q) ^ (-(1 / 2 : ℝ)) ≤
        (1 + 1 / ((k' : ℝ) + 1) * Q) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos h1 (by gcongr) (by norm_num)
    have h3 : 0 ≤ (1 + 1 / ((k : ℝ) + 1) * Q) ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg (by positivity) _
    exact pow_le_pow_left₀ (mul_nonneg hA0 h3) (mul_le_mul_of_nonneg_left h2 hA0) 2
  · have hδ : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 : Filter.Tendsto (fun k : ℕ => 1 + 1 / ((k : ℝ) + 1) * Q) Filter.atTop (nhds 1) := by
      simpa using tendsto_const_nhds.add (hδ.mul_const Q)
    have h2 := (h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl one_ne_zero)).const_mul (Q ^ (s / 2))
    have h3 := h2.pow 2
    rwa [Real.one_rpow, mul_one, hA] at h3

/-- The four conclusions of node 18.27.17 from the pairing bounds. -/
theorem k17_of_pairBound {n : ℕ} {e : Cn n} (_he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {a : Cn n → ℂ} (hac : Continuous a) {M : ℝ} (hM : ∀ x, ‖a x‖ ≤ M) {K : ℝ} (hK : 0 ≤ K)
    (hP : K17PairBound e s a K) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ δ : ℝ, 0 < δ →
        (∀ w : L2Fn n, ‖tanCommutator e s δ a w‖ ≤ C * ‖w‖) ∧
        (∀ v : Cn n, inner ℝ v e = 0 → ∀ w F : L2Fn n, IsWeakDeriv v w F →
          ENNReal.ofReal (‖tanCommutator e s δ a F‖ ^ 2) ≤
            ENNReal.ofReal (C * ‖v‖ ^ 2) * tanNormSq e s w) ∧
        (∀ v : Cn n, inner ℝ v e = 0 → ∀ w : L2Fn n, tanNormSq e s w ≠ ⊤ →
          ∃ G : L2Fn n, IsWeakDeriv v (tanCommutator e s δ a w) G ∧
            ENNReal.ofReal (‖G‖ ^ 2) ≤ ENNReal.ofReal (C * ‖v‖ ^ 2) * tanNormSq e s w)) ∧
      (∀ w : L2Fn n, tanNormSq e s (mulFn a w) ≤ ENNReal.ofReal C * tanNormSq e s w) := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  set C := 1 + K + K ^ 2 + (M + K) ^ 2 with hC
  have hC0 : 0 < C := by positivity
  have hKC : K ≤ C := by nlinarith [sq_nonneg K, sq_nonneg (M + K)]
  have hK2C : K ^ 2 ≤ C := by nlinarith [sq_nonneg (M + K)]
  have hMKC : (M + K) ^ 2 ≤ C := by nlinarith [sq_nonneg K]
  have hmulb : ∀ g : L2Fn n, ‖mulFn a g‖ ≤ M * ‖g‖ := fun g =>
    Lp.norm_le_mul_norm_of_ae_le_mul ((coeFn_mulFn hac hM g).mono fun x hx => by
      rw [hx, norm_mul]
      exact mul_le_mul_of_nonneg_right (hM x) (norm_nonneg _))
  have hzero : ∀ δ, tanCommutator e s δ a 0 = 0 := by
    intro δ
    have h0 : mulFn a (0 : L2Fn n) = 0 :=
      norm_le_zero_iff.mp ((hmulb 0).trans (by rw [norm_zero, mul_zero]))
    simp only [tanCommutator, h0, map_zero, sub_zero]
  have hcomm : ∀ δ, 0 < δ → ∀ w : L2Fn n, ‖tanCommutator e s δ a w‖ ≤ K * ‖w‖ := by
    intro δ hδ w
    exact k17_norm_le_of_inner (by positivity) (((hP δ hδ).1 _ w).trans (le_of_eq (by ring)))
  refine ⟨C, hC0.le, fun δ hδ => ⟨fun w => ?_, fun v hv w F hF => ?_, fun v hv w hT => ?_⟩,
    fun w => ?_⟩
  · exact (hcomm δ hδ w).trans (by gcongr)
  · obtain ⟨-, h2, -⟩ := hP δ hδ
    by_cases hT : tanNormSq e s w = ⊤
    · by_cases hv0 : v = 0
      · have hF0 : F = 0 := by
          have h0 : ENNReal.ofReal (‖F‖ ^ 2) = 0 := by
            rw [← k17_lintegral_fourier_sq,
              lintegral_congr_ae (hF.fourier_ae_eq.mono fun ξ hξ => by rw [hξ])]
            simp [hv0]
          rw [ENNReal.ofReal_eq_zero] at h0
          exact norm_eq_zero.mp (by nlinarith [norm_nonneg F])
        rw [hF0, hzero]
        simp
      · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
        rw [hT, ENNReal.mul_top (ENNReal.ofReal_pos.mpr (mul_pos hC0 (pow_pos hvpos 2))).ne']
        exact le_top
    · set N := (tanNormSq e s w).toReal with hN
      have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
      have hTN : tanNormSq e s w = ENNReal.ofReal N := (ENNReal.ofReal_toReal hT).symm
      have hb := k17_norm_le_of_inner (u := tanCommutator e s δ a F)
        (B := K * ‖v‖ * Real.sqrt N) (by positivity)
        ((h2 v hv w F hF hT _).trans (le_of_eq (by ring)))
      rw [hTN, ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc ‖tanCommutator e s δ a F‖ ^ 2 ≤ (K * ‖v‖ * Real.sqrt N) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = K ^ 2 * ‖v‖ ^ 2 * N := by rw [mul_pow, mul_pow, Real.sq_sqrt hN0]
        _ ≤ C * ‖v‖ ^ 2 * N := by gcongr
  · obtain ⟨-, -, h3⟩ := hP δ hδ
    obtain ⟨G, hG, hGb⟩ := k17_exists_deriv hK hT (h3 v hv w hT)
    refine ⟨G, hG, hGb.trans ?_⟩
    gcongr
  · -- `|||a w|||_s² = lim_k ‖Λ_{δ_k}(a w)‖²` along `δ_k = 1/(k+1)` (monotone convergence)
    have hδk : ∀ k : ℕ, (0 : ℝ) < 1 / ((k : ℝ) + 1) := fun k => by positivity
    have hlim := lintegral_tendsto_of_tendsto_of_monotone (μ := volume)
      (f := fun (k : ℕ) ξ => ENNReal.ofReal (tanSymbol e s (1 / ((k : ℝ) + 1)) ξ ^ 2) *
        ‖((𝓕 (mulFn a w) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2)
      (F := fun ξ => ENNReal.ofReal (tanWeight e s ξ) *
        ‖((𝓕 (mulFn a w) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2)
      (fun k => ((measurable_tanSymbol e s _).pow_const 2).ennreal_ofReal.aemeasurable.mul
        ((Lp.aestronglyMeasurable (𝓕 (mulFn a w) : L2Fn n)).enorm.pow_const 2))
      (Filter.Eventually.of_forall fun ξ k k' hkk' => by
        dsimp only
        exact mul_le_mul_of_nonneg_right
          (ENNReal.ofReal_le_ofReal ((k17_tanSymbol_sq_tendsto e s ξ).1 hkk')) bot_le)
      (Filter.Eventually.of_forall fun ξ =>
        ENNReal.Tendsto.mul_const
          ((ENNReal.continuous_ofReal.tendsto _).comp (k17_tanSymbol_sq_tendsto e s ξ).2)
          (Or.inr (ENNReal.pow_ne_top enorm_ne_top)))
    change Filter.Tendsto _ Filter.atTop (nhds (tanNormSq e s (mulFn a w))) at hlim
    refine le_of_tendsto' hlim fun k => ?_
    rw [← k17_normSq_tanBessel e hs1 (hδk k)]
    set δ : ℝ := 1 / ((k : ℝ) + 1)
    have hδ0 : 0 < δ := hδk k
    by_cases hT : tanNormSq e s w = ⊤
    · rw [hT, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC0).ne']
      exact le_top
    · set N := (tanNormSq e s w).toReal with hN
      have hN0 : 0 ≤ N := ENNReal.toReal_nonneg
      have hTN : tanNormSq e s w = ENNReal.ofReal N := (ENNReal.ofReal_toReal hT).symm
      have hsq : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal (x ^ 2) ≤ tanNormSq e s w → x ≤ Real.sqrt N := by
        intro x hx hle
        rw [hTN] at hle
        have := Real.abs_le_sqrt ((ENNReal.ofReal_le_ofReal_iff hN0).mp hle)
        rwa [abs_of_nonneg hx] at this
      have hΛ : ‖tanBessel e s δ w‖ ≤ Real.sqrt N :=
        hsq _ (norm_nonneg _) (k17_normSq_tanBessel_le e hs1 hδ0 w)
      have hw : ‖w‖ ≤ Real.sqrt N := hsq _ (norm_nonneg _) (k17_normSq_le_tanNormSq e hs0 w)
      have hsplit : tanBessel e s δ (mulFn a w) =
          mulFn a (tanBessel e s δ w) + tanCommutator e s δ a w := by
        unfold tanCommutator
        abel
      have hb : ‖tanBessel e s δ (mulFn a w)‖ ≤ (M + K) * Real.sqrt N := by
        rw [hsplit]
        calc ‖mulFn a (tanBessel e s δ w) + tanCommutator e s δ a w‖
            ≤ ‖mulFn a (tanBessel e s δ w)‖ + ‖tanCommutator e s δ a w‖ := norm_add_le _ _
          _ ≤ M * ‖tanBessel e s δ w‖ + K * ‖w‖ := add_le_add (hmulb _) (hcomm δ hδ0 w)
          _ ≤ M * Real.sqrt N + K * Real.sqrt N := by gcongr
          _ = (M + K) * Real.sqrt N := by ring
      rw [hTN, ← ENNReal.ofReal_mul hC0.le]
      apply ENNReal.ofReal_le_ofReal
      calc ‖tanBessel e s δ (mulFn a w)‖ ^ 2 ≤ ((M + K) * Real.sqrt N) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hb 2
        _ = (M + K) ^ 2 * N := by rw [mul_pow, Real.sq_sqrt hN0]
        _ ≤ C * N := by gcongr

/-- `[lem:K-commutator]` Let `e` be a real unit vector, `0 ≤ s ≤ 1`, and `a = a₀ + a₁ + a₂`
(`IsTanCoeff e a`: `a₀` constant, `a₁` smooth, `e`-invariant, vanishing for large `|x'|`, `a₂`
Schwartz). There is `C`, independent of `δ > 0`, such that for `K_δ w = [Λ_δ, a] w`
(`tanCommutator e s δ a w`) and every real direction `v ⊥ e`:
* `‖K_δ w‖ ≤ C ‖w‖`;
* (`[Λ_δ, a] X`) if `F = ∂_v w` weakly (`w, F ∈ L²`), then `‖K_δ F‖² ≤ C |v|² |||w|||_s²`;
* (`X [Λ_δ, a]`) if `|||w|||_s < ∞`, then `K_δ w` has a weak derivative `G = ∂_v K_δ w ∈ L²` with
 `‖G‖² ≤ C |v|² |||w|||_s²`;
* `|||a w|||_s² ≤ C |||w|||_s²`. -/
theorem lem_18_27_17 {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {a : Cn n → ℂ} (ha : IsTanCoeff e a) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ δ : ℝ, 0 < δ →
        (∀ w : L2Fn n, ‖tanCommutator e s δ a w‖ ≤ C * ‖w‖) ∧
        (∀ v : Cn n, inner ℝ v e = 0 → ∀ w F : L2Fn n, IsWeakDeriv v w F →
          ENNReal.ofReal (‖tanCommutator e s δ a F‖ ^ 2) ≤
            ENNReal.ofReal (C * ‖v‖ ^ 2) * tanNormSq e s w) ∧
        (∀ v : Cn n, inner ℝ v e = 0 → ∀ w : L2Fn n, tanNormSq e s w ≠ ⊤ →
          ∃ G : L2Fn n, IsWeakDeriv v (tanCommutator e s δ a w) G ∧
            ENNReal.ofReal (‖G‖ ^ 2) ≤ ENNReal.ofReal (C * ‖v‖ ^ 2) * tanNormSq e s w)) ∧
      (∀ w : L2Fn n, tanNormSq e s (mulFn a w) ≤ ENNReal.ofReal C * tanNormSq e s w) := by
  obtain ⟨a₀, a₁, a₂, hsm, hinv, hR, hdec⟩ := ha
  obtain ⟨d, ι, c, hι, hc, hci, hrep⟩ := k17_rep_inv he hsm hinv hR
  obtain ⟨hci₂, hrep₂⟩ := k17_rep_schwartz a₂
  have hP₁ := k17_pairBound_superpos he hs0 hs1 hι.measurable hc.aestronglyMeasurable hci
    hsm.continuous hrep
  have hP₂ := k17_pairBound_superpos (ι := id) he hs0 hs1 measurable_id
    (𝓕 a₂).continuous.aestronglyMeasurable hci₂ a₂.continuous hrep₂
  have hM₁ := k17_norm_le_superpos hc.aestronglyMeasurable hci hrep
  have hM₂ := k17_norm_le_superpos (ι := id) (𝓕 a₂).continuous.aestronglyMeasurable hci₂ hrep₂
  have hP := k17_pairBound_add hs1 hsm.continuous hM₁ a₂.continuous hM₂ hdec hP₁ hP₂
  have hac : Continuous a := by
    have : a = fun x => a₀ + a₁ x + a₂ x := funext hdec
    rw [this]
    exact (continuous_const.add hsm.continuous).add a₂.continuous
  have hM : ∀ x, ‖a x‖ ≤ ‖a₀‖ + (∫ ζ, ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4) +
      ∫ ζ, ‖(𝓕 a₂ : 𝓢(Cn n, ℂ)) ζ‖ * (1 + ‖id ζ‖) ^ 4 := fun x => by
    rw [hdec]
    exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl
      (hM₁ x))) (hM₂ x))
  have hK : 0 ≤ 4 * Real.pi * (∫ ζ, ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4) +
      4 * Real.pi * ∫ ζ, ‖(𝓕 a₂ : 𝓢(Cn n, ℂ)) ζ‖ * (1 + ‖id ζ‖) ^ 4 := by
    have h1 : 0 ≤ ∫ ζ, ‖c ζ‖ * (1 + ‖ι ζ‖) ^ 4 :=
      integral_nonneg fun ζ => by positivity
    have h2 : 0 ≤ ∫ ζ, ‖(𝓕 a₂ : 𝓢(Cn n, ℂ)) ζ‖ * (1 + ‖id ζ‖) ^ 4 :=
      integral_nonneg fun ζ => by positivity
    exact add_nonneg (mul_nonneg (by positivity) h1) (mul_nonneg (by positivity) h2)
  exact k17_of_pairBound he hs0 hs1 hac hM hK hP

end CConvexGromov.Paper
