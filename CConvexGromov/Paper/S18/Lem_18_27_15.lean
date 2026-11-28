import CConvexGromov.Standard.KohnNirenberg.K15Multiplier

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Regularised tangential Bessel operators, node 18.27.15
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory FourierTransform
open scoped ENNReal InnerProductSpace SchwartzMap LineDeriv Topology

/-- `[lem:K-multiplier]` For a real unit vector `e`, `0 ≤ s ≤ 1` and `δ > 0`, the operator
`Λ_δ = 𝓕⁻¹ m_δ 𝓕` (`tanBessel e s δ`, `m_δ = tanSymbol e s δ`) on `L²(ℝ²ⁿ)`:
* acts on the Fourier side by multiplication with `m_δ`; is bounded by `δ^{-1/2}`; is self-adjoint;
* `‖Λ_δ w‖² = ∫ m_δ² |ŵ|² ≤ |||w|||_s²`;
* agrees on Schwartz functions with the Schwartz multiplier `tanBesselSchwartz e s δ`, which
 commutes with every directional derivative `∂_a`; maps weak derivatives to weak derivatives;
* commutes with multiplication by `e^{2πi t ⟨x, e⟩}`;
* `‖Λ_δ w‖` is nonincreasing in `δ` and `‖Λ_δ w‖² ↑ |||w|||_s²` as `δ ↓ 0` (monotone convergence),
 so `|||w|||_s² = sup_{0 < δ ≤ 1} ‖Λ_δ w‖²` (in `ℝ≥0∞`, also when `|||w|||_s = ∞`). -/
theorem lem_18_27_15 {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    (∀ δ : ℝ, 0 < δ →
      (∀ w : L2Fn n, ((𝓕 (tanBessel e s δ w) : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
        fun ξ => (tanSymbol e s δ ξ : ℂ) * ((𝓕 w : L2Fn n) : Cn n → ℂ) ξ) ∧
      (∀ w : L2Fn n, ‖tanBessel e s δ w‖ ≤ δ ^ (-(1 / 2 : ℝ)) * ‖w‖) ∧
      (∀ v w : L2Fn n, ⟪tanBessel e s δ v, w⟫_ℂ = ⟪v, tanBessel e s δ w⟫_ℂ) ∧
      (∀ w : L2Fn n, ENNReal.ofReal (‖tanBessel e s δ w‖ ^ 2) =
        ∫⁻ ξ, ENNReal.ofReal (tanSymbol e s δ ξ ^ 2) * ‖((𝓕 w : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) ∧
      (∀ w : L2Fn n, ENNReal.ofReal (‖tanBessel e s δ w‖ ^ 2) ≤ tanNormSq e s w) ∧
      (∀ φ : 𝓢(Cn n, ℂ), tanBessel e s δ (φ.toLp 2 volume) = (tanBesselSchwartz e s δ φ).toLp 2 volume) ∧
      (∀ (a : Cn n) (φ : 𝓢(Cn n, ℂ)),
        tanBesselSchwartz e s δ (∂_{a} φ) = ∂_{a} (tanBesselSchwartz e s δ φ)) ∧
      (∀ (a : Cn n) (v F : L2Fn n), IsWeakDeriv a v F →
        IsWeakDeriv a (tanBessel e s δ v) (tanBessel e s δ F)) ∧
      (∀ (t : ℝ) (w : L2Fn n),
        tanBessel e s δ
            (mulFn (fun x => Complex.exp (2 * Real.pi * Complex.I * ((t * inner ℝ x e : ℝ) : ℂ))) w) =
          mulFn (fun x => Complex.exp (2 * Real.pi * Complex.I * ((t * inner ℝ x e : ℝ) : ℂ)))
            (tanBessel e s δ w))) ∧
    (∀ w : L2Fn n, AntitoneOn (fun δ => ‖tanBessel e s δ w‖) (Set.Ioi 0)) ∧
    (∀ w : L2Fn n, Filter.Tendsto (fun δ => ENNReal.ofReal (‖tanBessel e s δ w‖ ^ 2))
      (𝓝[>] 0) (𝓝 (tanNormSq e s w))) ∧
    (∀ w : L2Fn n, tanNormSq e s w =
      ⨆ (δ : ℝ) (_ : δ ∈ Set.Ioc (0 : ℝ) 1), ENNReal.ofReal (‖tanBessel e s δ w‖ ^ 2)) := by
  refine ⟨fun δ hδ => ⟨fun w => k15_fourier e hs1 hδ w, fun w => k15_norm_le e hs1 hδ w,
    fun v w => k15_inner e hs1 hδ v w, fun w => k15_norm_sq e hs1 hδ w,
    fun w => k15_norm_sq_le e hs1 hδ w, fun φ => k15_schwartz e hs1 hδ φ,
    fun a φ => k15_lineDeriv e s hδ a φ, fun a v F h => k15_isWeakDeriv e hs1 hδ a v F h,
    fun t w => k15_char he hs1 hδ t w⟩, fun w => k15_antitone e hs1 w,
    fun w => k15_tendsto e hs1 w, fun w => k15_iSup e hs1 w⟩

end CConvexGromov.Paper
