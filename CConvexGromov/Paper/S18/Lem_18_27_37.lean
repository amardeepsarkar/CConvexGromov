import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.37 (K2.1(ii),(iii)+K2.3(i) degree 1, `lem:K2-transport1`): `IsDbar` on pulled-back pairs,
degree 1 (repair G3)

Lemma 18.27.37. For any set `D`, `Ǔ = k2Omega S D`; no
hypothesis on the source `z` (G3). Test 2-forms are antisymmetric matrices `Θ` of test functions on
`Ǔ`; `pair2` sums over `j < k`; `(δ̃Θ)_k = deltaTildeY S Θ k = Σ_j Ď_j Θ_{jk}`.

Proof: X2 with `pair2` (`k2d_isDbar_one_iff_pair2`) for the pulled-back pair, S6 for the support
(`k2d_supportedIn_pullForm_iff_image`), S5 for the test forms (`k2sh_isTestFn_comp_shear_iff`), and
S2 + 33(a) (`k2sh_integral_pull_mul`, `k2d_dbarPartial_comp_shear_symm`) for the two pairings.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory

/-- S2 for `pair2`: `pair2 (pull ζ) (Θ ∘ Φ) = pair2 ζ Θ` (for every `Θ`). -/
theorem k37_pair2_pullForm_comp {n : ℕ} (S : ShearData n) (ζ : L2Form n 2)
    (Θ : Fin n → Fin n → Cn n → ℂ) :
    pair2 (S.pullForm ζ) (fun j k => Θ j k ∘ S.shear) = pair2 ζ Θ := by
  unfold pair2
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [k2d_k2Coeff2_pullForm, S.k2sh_integral_pull_mul]
    simp only [Function.comp_apply, Homeomorph.apply_symm_apply]
  · rfl

/-- S2 + 33(a) for `pair1`: `pair1 (pull z) (∂̄^* (Θ ∘ Φ)) = pair1 z (δ̃ Θ)` for differentiable `Θ`. -/
theorem k37_pair1_pullForm_comp {n : ℕ} (S : ShearData n) (z : L2Form n 1)
    (Θ : Fin n → Fin n → Cn n → ℂ) (hΘ : ∀ j k, Differentiable ℝ (Θ j k)) :
    pair1 (S.pullForm z) (fun k x => ∑ j, dbarPartial j (Θ j k ∘ S.shear) x) =
      pair1 z (deltaTildeY S Θ) := by
  unfold pair1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [k2d_pullForm_ofLp, S.k2sh_integral_pull_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  simp only [deltaTildeY, k2d_dbarPartial_comp_shear_symm S _ (hΘ _ _)]

/-- Node 18.27.37: `IsDbar D (pullForm z) (pullForm ζ)` iff `ζ` vanishes off `Ω = Φ '' D` and
`pair2 ζ Θ = −Σ_k (∫ z_k (δ̃Θ)_k)` for every antisymmetric test 2-form `Θ` on `Ω`. -/
theorem lem_18_27_37 {n : ℕ} (S : ShearData n) (D : Set (Cn n)) (z : L2Form n 1)
    (ζ : L2Form n 2) :
    IsDbar D (S.pullForm z) (S.pullForm ζ) ↔
      SupportedIn (k2Omega S D) ζ ∧ ∀ Θ : Fin n → Fin n → Cn n → ℂ,
        (∀ j k, IsTestFn (k2Omega S D) (Θ j k)) → (∀ j k, Θ k j = -Θ j k) →
          pair2 ζ Θ = -pair1 z (deltaTildeY S Θ) := by
  rw [k2d_isDbar_one_iff_pair2, k2d_supportedIn_pullForm_iff_image]
  refine and_congr_right fun _ => ⟨fun h Θ hΘt hΘa => ?_, fun h Θ' hΘt hΘa => ?_⟩
  · -- forward: test with `Θ ∘ Φ` on `D`
    have hdiff : ∀ j k, Differentiable ℝ (Θ j k) := fun j k => (hΘt j k).1.differentiable (by simp)
    have key := h (fun j k => Θ j k ∘ S.shear)
      (fun j k => S.k2sh_isTestFn_comp_shear_iff.mpr (hΘt j k))
      (fun j k => by rw [hΘa j k]; rfl)
    rwa [k37_pair2_pullForm_comp, k37_pair1_pullForm_comp S z Θ hdiff] at key
  · -- backward: `Θ' = Θ ∘ Φ` with `Θ := Θ' ∘ Φ⁻¹` a test form on `Ω`
    set Θ : Fin n → Fin n → Cn n → ℂ := fun j k => Θ' j k ∘ S.shear.symm with hΘdef
    have hΘ' : Θ' = fun j k => Θ j k ∘ S.shear := by
      funext j k x
      simp only [hΘdef, Function.comp_apply, Homeomorph.symm_apply_apply]
    have hΘt' : ∀ j k, IsTestFn (k2Omega S D) (Θ j k) := fun j k =>
      S.k2sh_isTestFn_comp_shear_symm (hΘt j k)
    have hdiff : ∀ j k, Differentiable ℝ (Θ j k) := fun j k => (hΘt' j k).1.differentiable (by simp)
    have hΘa' : ∀ j k, Θ k j = -Θ j k := fun j k => by
      simp only [hΘdef, hΘa j k]; rfl
    rw [hΘ', k37_pair2_pullForm_comp, k37_pair1_pullForm_comp S z Θ hdiff]
    exact h Θ hΘt' hΘa'

end CConvexGromov.Paper
