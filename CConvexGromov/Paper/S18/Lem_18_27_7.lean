import CConvexGromov.Standard.KohnNirenberg.Mul


set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Decomposition of a form by a finite partition of unity, node 18.27.7
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace

/-- If continuous compactly supported functions `χ i` sum to `1` on the measurable set `D` and
`g` is supported in `D`, then `g = ∑ i, χ i · g`. -/
theorem lem_18_27_7 {n q : ℕ} {ι : Type*} (D : Set (Cn n)) (hD : MeasurableSet D)
    (s : Finset ι) (χ : ι → Cn n → ℂ)
    (hχ : ∀ i ∈ s, Continuous (χ i) ∧ HasCompactSupport (χ i))
    (hsum : ∀ x ∈ D, ∑ i ∈ s, χ i x = 1) (g : L2Form n q) (hg : SupportedIn D g) :
    g = ∑ i ∈ s, mulForm (χ i) g := by
  have hχ' : ∀ i ∈ s, Continuous (χ i) ∧ ∃ C : ℝ, ∀ x, ‖χ i x‖ ≤ C := fun i hi =>
    ⟨(hχ i hi).1, (hχ i hi).1.bounded_above_of_compact_support (hχ i hi).2⟩
  apply WithLp.ofLp_injective
  funext I
  have hsumI : (∑ i ∈ s, mulForm (χ i) g).ofLp I = ∑ i ∈ s, mulFn (χ i) (g.ofLp I) := by
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  rw [hsumI]
  apply Lp.ext
  have hoff : ∀ᵐ x ∂volume, x ∈ Dᶜ → ((g.ofLp I : L2Fn n) : Cn n → ℂ) x = 0 :=
    (ae_restrict_iff' hD.compl).mp (hg I)
  filter_upwards [coeFn_sum_mulFn s χ hχ' (g.ofLp I), hoff] with x hx hx0
  rw [hx]
  by_cases hxD : x ∈ D
  · rw [hsum x hxD, one_mul]
  · rw [hx0 hxD, mul_zero]

end CConvexGromov.Paper
