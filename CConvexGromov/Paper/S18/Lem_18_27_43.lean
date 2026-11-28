import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_39
import CConvexGromov.Paper.S18.Lem_18_27_40
import CConvexGromov.Paper.S18.Lem_18_27_41
import CConvexGromov.Paper.S18.Lem_18_27_42

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Elementary operators: agreement and transposes, node 18.27.43 (K2.10(a)–(c), `lem:K2-elem-dual`)

Schwartz level `τ₀(a₁,a₂,a₃) = k2Tau0 S.e s δ a₁ a₂ a₃`, `τ₁(a₁,a₂,X,a₃) = k2Tau1 S.e s δ a₁ a₂ X a₃`;
`L²` level `Z = k2Z`, `Y = k2Y`, `Y' = k2Y'` (§2.6). The transposes reverse the order of the
coefficients: `τ₀(a₁,a₂,a₃)ᵗ = −Z(a₃,a₂,a₁)`, `τ₁(a₁,a₂,X,a₃)ᵗ = Y(a₃,a₂,X,a₁)` (same `X`: the pairing
is bilinear).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap LineDeriv

/-- Replacing a Schwartz function by its `L²` class inside a bilinear pairing integral. -/
theorem k43_integral_mul_toLp {n : ℕ} (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)) :
    (∫ x, (w : Cn n → ℂ) x * φ x) =
      ∫ x, (w : Cn n → ℂ) x * ((φ.toLp 2 volume : L2Fn n) : Cn n → ℂ) x := by
  refine integral_congr_ae ?_
  filter_upwards [φ.coeFn_toLp 2 volume] with x hx
  rw [hx]

/-- `[lem:K2-elem-dual]` (a) `τ₀`, `τ₁` agree on `𝓢` with the `L²` operators `Z`, `Y'`;
(b) their transposes for the bilinear pairing are `−Z` and `Y` with the coefficients in reverse order. -/
theorem lem_18_27_43 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {a₁ a₂ a₃ : Cn n → ℂ} (ha₁ : IsTanCoeff S.e a₁) (ha₂ : IsTanCoeff S.e a₂)
    (ha₃ : IsTanCoeff S.e a₃) :
    -- (a)
    (∀ δ : ℝ, 0 < δ → ∀ φ : 𝓢(Cn n, ℂ),
      (k2Tau0 S.e s δ a₁ a₂ a₃ φ).toLp 2 volume = k2Z S.e s δ a₁ a₂ a₃ (φ.toLp 2 volume) ∧
        ∀ X : K2Dir n,
          (k2Tau1 S.e s δ a₁ a₂ X a₃ φ).toLp 2 volume =
            k2Y' S.e s δ a₁ a₂ X a₃ (φ.toLp 2 volume)) ∧
    -- (b)
    (∀ δ : ℝ, 0 < δ → ∀ (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)),
      (∫ x, (w : Cn n → ℂ) x * k2Tau0 S.e s δ a₁ a₂ a₃ φ x) =
          -(∫ x, (k2Z S.e s δ a₃ a₂ a₁ w : Cn n → ℂ) x * φ x) ∧
        ∀ X : K2Dir n, X.IsTangent S.e →
          (∫ x, (w : Cn n → ℂ) x * k2Tau1 S.e s δ a₁ a₂ X a₃ φ x) =
            (∫ x, (k2Y S.e s δ a₃ a₂ X a₁ w : Cn n → ℂ) x * φ x)) := by
  -- 30(b): moving a multiplication operator across the bilinear pairing
  have h30 : ∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ w g : L2Fn n,
      (∫ x, (mulFn a w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
        (∫ x, (w : Cn n → ℂ) x * (mulFn a g : Cn n → ℂ) x) := fun a ha w g =>
    ((lem_18_27_30 S).2.1.1 a ha.continuous ha.bounded w g).1
  -- (a)
  have hA : ∀ δ : ℝ, 0 < δ → ∀ φ : 𝓢(Cn n, ℂ),
      (k2Tau0 S.e s δ a₁ a₂ a₃ φ).toLp 2 volume = k2Z S.e s δ a₁ a₂ a₃ (φ.toLp 2 volume) ∧
        ∀ X : K2Dir n,
          (k2Tau1 S.e s δ a₁ a₂ X a₃ φ).toLp 2 volume =
            k2Y' S.e s δ a₁ a₂ X a₃ (φ.toLp 2 volume) := by
    intro δ hδ φ
    refine ⟨?_, fun X => ?_⟩
    · rw [k2d_tau0_apply, k2b_isTanCoeff_smulLeftCLM_toLp ha₁,
        (lem_18_27_40 S hs0 hs1 hδ).1.2.2 a₂ ha₂, k2b_isTanCoeff_smulLeftCLM_toLp ha₃]
      rfl
    · rw [k2d_tau1_apply, k2b_isTanCoeff_smulLeftCLM_toLp ha₁,
        ← (lem_18_27_41 S hs0 hs1 ha₂).2.2.2.2.2.2.1 δ hδ X (SchwartzMap.smulLeftCLM ℂ a₃ φ),
        k2b_isTanCoeff_smulLeftCLM_toLp ha₃]
      rfl
  refine ⟨hA, fun δ hδ w φ => ⟨?_, fun X hX => ?_⟩⟩
  · -- τ₀: 30(b) for `a₁`, 39(b) for `[Λ,a₂]`, 30(b) for `a₃`
    set g : L2Fn n := φ.toLp 2 volume
    have hg : (∫ x, (w : Cn n → ℂ) x * k2Tau0 S.e s δ a₁ a₂ a₃ φ x) =
        ∫ x, (w : Cn n → ℂ) x * (k2Z S.e s δ a₁ a₂ a₃ g : Cn n → ℂ) x := by
      rw [k43_integral_mul_toLp w, (hA δ hδ φ).1]
    rw [hg, k43_integral_mul_toLp (k2Z S.e s δ a₃ a₂ a₁ w) φ]
    have m1 := h30 a₁ ha₁ w (tanCommutator S.e s δ a₂ (mulFn a₃ g))
    have c2 := (lem_18_27_39 S hs0 hs1 hδ).2.1 a₂ ha₂ (mulFn a₁ w) (mulFn a₃ g)
    have m3 := h30 a₃ ha₃ (tanCommutator S.e s δ a₂ (mulFn a₁ w)) g
    simp only [k2Z]
    rw [← m1, m3, c2, neg_neg]
  · -- τ₁: (a), 30(b) for `a₁`, 42(f)(b) (second identity), 30(b) for `a₃`
    set g : L2Fn n := φ.toLp 2 volume
    have hg : (∫ x, (w : Cn n → ℂ) x * k2Tau1 S.e s δ a₁ a₂ X a₃ φ x) =
        ∫ x, (w : Cn n → ℂ) x * (k2Y' S.e s δ a₁ a₂ X a₃ g : Cn n → ℂ) x := by
      rw [k43_integral_mul_toLp w, (hA δ hδ φ).2 X]
    rw [hg, k43_integral_mul_toLp (k2Y S.e s δ a₃ a₂ X a₁ w) φ]
    have m1 := h30 a₁ ha₁ w (k2KPrimeDir S.e s δ a₂ X (mulFn a₃ g))
    have k2 := ((lem_18_27_42 S hs0 hs1 ha₂).2.2.2.2.2.2.2.1 δ hδ X hX (mulFn a₁ w)
      (mulFn a₃ g)).2
    have m3 := h30 a₃ ha₃ (k2KDir S.e s δ a₂ X (mulFn a₁ w)) g
    simp only [k2Y, k2Y']
    rw [← m1, m3, k2]

end CConvexGromov.Paper
