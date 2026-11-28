import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.36 (K2.1(i),(iii)+K2.3(i) degree 0, `lem:K2-transport0`): `IsDbar` on pulled-back pairs,
degree 0 (repair G3)

Lemma 18.27.36. For any set
`D` (the blueprint's `U`), `Ǔ = Φ '' D = k2Omega S D`. No hypothesis on `W`: the equivalences hold for
every source `W` (G3). Clause (a) is the per-`k` form, clause (b) the test-vector form with `pair1`
and `div̄ = divbarY S`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory

/-- Change of variables (lib:K2Shear S2): `∫ (pull G)(ψ ∘ Φ) = ∫ G ψ`. -/
theorem k36_integral_pull_mul_comp {n : ℕ} (S : ShearData n) (G : L2Fn n) (ψ : Cn n → ℂ) :
    (∫ x, (S.pull G : Cn n → ℂ) x * (ψ ∘ S.shear) x) = ∫ y, (G : Cn n → ℂ) y * ψ y := by
  rw [S.k2sh_integral_pull_mul]
  simp only [Function.comp_apply, Homeomorph.apply_symm_apply]

/-- Change of variables plus 33(a): `∫ (pull W) ∂̄_k(ψ ∘ Φ) = ∫ W Ď_kψ`. -/
theorem k36_integral_pull_mul_dbarPartial {n : ℕ} (S : ShearData n) (W : L2Fn n) (ψ : Cn n → ℂ)
    (hψ : Differentiable ℝ ψ) (k : Fin n) :
    (∫ x, (S.pull W : Cn n → ℂ) x * dbarPartial k (ψ ∘ S.shear) x) =
      ∫ y, (W : Cn n → ℂ) y * dbarY S k ψ y := by
  rw [S.k2sh_integral_pull_mul]
  simp only [k2d_dbarPartial_comp_shear_symm S ψ hψ]

/-- The vector form of `k36_integral_pull_mul_dbarPartial`. -/
theorem k36_integral_pull_mul_sum_dbarPartial {n : ℕ} (S : ShearData n) (W : L2Fn n)
    (Ψ : Fin n → Cn n → ℂ) (hΨ : ∀ k, Differentiable ℝ (Ψ k)) :
    (∫ x, (S.pull W : Cn n → ℂ) x * ∑ k, dbarPartial k (Ψ k ∘ S.shear) x) =
      ∫ y, (W : Cn n → ℂ) y * divbarY S Ψ y := by
  rw [S.k2sh_integral_pull_mul]
  simp only [divbarY, fun k => k2d_dbarPartial_comp_shear_symm S (Ψ k) (hΨ k) k]

theorem k36_isTestFn_differentiable {n : ℕ} {U : Set (Cn n)} {ψ : Cn n → ℂ} (hψ : IsTestFn U ψ) :
    Differentiable ℝ ψ :=
  hψ.1.differentiable (by simp)

/-- Node 18.27.36: `IsDbar D (pullForm (form0 W)) (pullForm F)` iff `F` vanishes off `Ω = Φ '' D` and
`(∫ F_k ψ) = −(∫ W · Ď_kψ)` for every test function `ψ` on `Ω`; equivalently with test vectors. -/
theorem lem_18_27_36 {n : ℕ} (S : ShearData n) (D : Set (Cn n)) (W : L2Fn n) (F : L2Form n 1) :
    -- (a)
    (IsDbar D (S.pullForm (k2Form0 W)) (S.pullForm F) ↔
      SupportedIn (k2Omega S D) F ∧ ∀ (k : Fin n) (ψ : Cn n → ℂ), IsTestFn (k2Omega S D) ψ →
        (∫ x, ((F.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * ψ x) =
          -(∫ x, (W : Cn n → ℂ) x * dbarY S k ψ x)) ∧
    -- (b)
    (IsDbar D (S.pullForm (k2Form0 W)) (S.pullForm F) ↔
      SupportedIn (k2Omega S D) F ∧ ∀ Ψ : Fin n → Cn n → ℂ,
        (∀ k, IsTestFn (k2Omega S D) (Ψ k)) →
          pair1 F Ψ = -(∫ x, (W : Cn n → ℂ) x * divbarY S Ψ x)) := by
  have hsupp : SupportedIn D (S.pullForm F) ↔ SupportedIn (k2Omega S D) F :=
    k2d_supportedIn_pullForm_iff_image S
  have hW : ((S.pullForm (k2Form0 W)).ofLp default : L2Fn n) = S.pull W := rfl
  refine ⟨?_, ?_⟩
  · rw [k2_isDbar_zero_iff, hsupp, hW]
    refine and_congr_right fun _ => ⟨fun h k ψ hψ => ?_, fun h k φ hφ => ?_⟩
    · have hφ : IsTestFn D (ψ ∘ S.shear) := S.k2sh_isTestFn_comp_shear_iff.mpr hψ
      have := h k _ hφ
      rwa [k2d_pullForm_ofLp, k36_integral_pull_mul_comp,
        k36_integral_pull_mul_dbarPartial S W ψ (k36_isTestFn_differentiable hψ)] at this
    · have hψ : IsTestFn (k2Omega S D) (φ ∘ S.shear.symm) :=
        S.k2sh_isTestFn_comp_shear_symm_iff.mpr hφ
      have hφeq : φ = (φ ∘ S.shear.symm) ∘ S.shear := by
        rw [Function.comp_assoc, Homeomorph.symm_comp_self, Function.comp_id]
      have := h k _ hψ
      rw [hφeq, k2d_pullForm_ofLp, k36_integral_pull_mul_comp,
        k36_integral_pull_mul_dbarPartial S W _ (k36_isTestFn_differentiable hψ)]
      exact this
  · rw [k2_isDbar_zero_iff_testVec, hsupp, hW]
    refine and_congr_right fun _ => ⟨fun h Ψ hΨ => ?_, fun h Φ hΦ => ?_⟩
    · have hΦ : ∀ k, IsTestFn D (Ψ k ∘ S.shear) := fun k =>
        S.k2sh_isTestFn_comp_shear_iff.mpr (hΨ k)
      have := h _ hΦ
      rw [pair1]
      simp only [k2d_pullForm_ofLp, k36_integral_pull_mul_comp] at this
      rwa [k36_integral_pull_mul_sum_dbarPartial S W Ψ
        (fun k => k36_isTestFn_differentiable (hΨ k))] at this
    · have hΨ : ∀ k, IsTestFn (k2Omega S D) (Φ k ∘ S.shear.symm) := fun k =>
        S.k2sh_isTestFn_comp_shear_symm_iff.mpr (hΦ k)
      have hΦeq : Φ = fun k => (Φ k ∘ S.shear.symm) ∘ S.shear := by
        funext k
        rw [Function.comp_assoc, Homeomorph.symm_comp_self, Function.comp_id]
      have := h _ hΨ
      rw [pair1] at this
      rw [hΦeq]
      simp only [k2d_pullForm_ofLp, k36_integral_pull_mul_comp]
      rw [k36_integral_pull_mul_sum_dbarPartial S W _
        (fun k => k36_isTestFn_differentiable (hΨ k))]
      exact this

end CConvexGromov.Paper
