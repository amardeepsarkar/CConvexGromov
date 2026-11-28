import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Standard.KohnNirenberg.K30Mul

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.30 (K2.0, `lem:K2-mul`): multiplication and tangential-norm algebra

Lemma 18.27.30. Clauses (a)–(d). `M_a = mulFn a`, `cutΩ = k2CutOmega S D` (scalars) and `k2CutOmegaForm S D` (forms),
`Ω = k2Omega S D`; "vanishes off `A`" is `=ᵐ[volume.restrict Aᶜ] 0` (scalars) or `SupportedIn A`
(forms). "Componentwise for vectors and 2-forms" is stated for `mulForm`, `k2CutOmegaForm`, `pair1`,
`pair2`, `tanNormSqForm` and the `L2Form` inner product.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace

/-- Node 18.27.30: `mulFn` algebra for bounded measurable multipliers, the cut-off `cutΩ`, and the
algebra of the tangential norm. -/
theorem lem_18_27_30 {n : ℕ} (S : ShearData n) :
    -- (a)
    ((∀ (a a' : Cn n → ℂ) (A : ℝ), Continuous a → Continuous a' → (∀ y, ‖a y‖ ≤ A) →
        (∃ A', ∀ y, ‖a' y‖ ≤ A') → ∀ w : L2Fn n,
          mulFn (fun x => a x + a' x) w = mulFn a w + mulFn a' w ∧
          (∀ c : ℂ, mulFn (fun x => c * a x) w = c • mulFn a w) ∧
          mulFn a (mulFn a' w) = mulFn (fun x => a x * a' x) w ∧
          ‖mulFn a w‖ ≤ A * ‖w‖) ∧
      (∀ (a : Cn n → ℂ) (A : ℝ), AEStronglyMeasurable a volume → (∀ y, ‖a y‖ ≤ A) →
        (∀ w : L2Fn n, ‖mulFn a w‖ ≤ A * ‖w‖) ∧
        (∀ w w' : L2Fn n, mulFn a (w + w') = mulFn a w + mulFn a w') ∧
        (∀ (c : ℂ) (w : L2Fn n), mulFn a (c • w) = c • mulFn a w) ∧
        (∀ (c : ℂ) (w : L2Fn n), mulFn (fun y => c * a y) w = c • mulFn a w) ∧
        (∃ L : L2Fn n →L[ℂ] L2Fn n, ∀ w, L w = mulFn a w) ∧
        (∀ (q : ℕ) (u : L2Form n q), ‖mulForm a u‖ ≤ A * ‖u‖)) ∧
      (∀ (a a' : Cn n → ℂ) (A A' : ℝ), AEStronglyMeasurable a volume → (∀ y, ‖a y‖ ≤ A) →
        AEStronglyMeasurable a' volume → (∀ y, ‖a' y‖ ≤ A') →
        (∀ w : L2Fn n, mulFn a (mulFn a' w) = mulFn (fun y => a y * a' y) w) ∧
        (∀ w : L2Fn n, mulFn (fun y => a y + a' y) w = mulFn a w + mulFn a' w) ∧
        (∀ (q : ℕ) (u : L2Form n q), mulForm a (mulForm a' u) = mulForm (fun y => a y * a' y) u)) ∧
      (∀ w : L2Fn n, mulFn (fun _ => (1 : ℂ)) w = w) ∧
      (∀ w : L2Fn n, mulFn (fun _ => (0 : ℂ)) w = 0)) ∧
    -- (b)
    ((∀ (a : Cn n → ℂ), Continuous a → (∃ A, ∀ y, ‖a y‖ ≤ A) → ∀ w g : L2Fn n,
        (∫ x, (mulFn a w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
            (∫ x, (w : Cn n → ℂ) x * (mulFn a g : Cn n → ℂ) x) ∧
          ⟪mulFn a w, g⟫_ℂ = ⟪w, mulFn (fun x => star (a x)) g⟫_ℂ ∧
          star (mulFn a w) = mulFn (fun x => star (a x)) (star w)) ∧
    (∀ (a : Cn n → ℂ) (A : ℝ), AEStronglyMeasurable a volume → (∀ y, ‖a y‖ ≤ A) →
      (∀ w g : L2Fn n,
        (∫ x, (mulFn a w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
          (∫ x, (w : Cn n → ℂ) x * (mulFn a g : Cn n → ℂ) x)) ∧
      (∀ (w : L2Fn n) (φ : Cn n → ℂ),
        (∫ x, (mulFn a w : Cn n → ℂ) x * φ x) = (∫ x, (w : Cn n → ℂ) x * (a x * φ x))) ∧
      (∀ w g : L2Fn n, ⟪mulFn a w, g⟫_ℂ = ⟪w, mulFn (fun y => star (a y)) g⟫_ℂ) ∧
      (∀ w : L2Fn n, star (mulFn a w) = mulFn (fun y => star (a y)) (star w)) ∧
      (∀ (z : L2Form n 1) (Ψ : Fin n → Cn n → ℂ),
        pair1 (mulForm a z) Ψ = pair1 z (fun k x => a x * Ψ k x)) ∧
      (∀ (ζ : L2Form n 2) (Θ : Fin n → Fin n → Cn n → ℂ),
        pair2 (mulForm a ζ) Θ = pair2 ζ (fun j k x => a x * Θ j k x)) ∧
      (∀ (q : ℕ) (u u' : L2Form n q),
        ⟪mulForm a u, u'⟫_ℂ = ⟪u, mulForm (fun y => star (a y)) u'⟫_ℂ))) ∧
    -- (c)
    (∀ D : Set (Cn n), MeasurableSet (k2Omega S D) →
      (∀ w : L2Fn n, (k2CutOmega S D w : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0) ∧
      (∀ w : L2Fn n, (w : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 →
        k2CutOmega S D w = w) ∧
      (∀ w : L2Fn n, ‖k2CutOmega S D w‖ ≤ ‖w‖) ∧
      (∀ g w : L2Fn n, (g : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 →
        ⟪g, k2CutOmega S D w⟫_ℂ = ⟪g, w⟫_ℂ ∧ ⟪k2CutOmega S D w, g⟫_ℂ = ⟪w, g⟫_ℂ ∧
        (∫ x, (g : Cn n → ℂ) x * (k2CutOmega S D w : Cn n → ℂ) x) =
          (∫ x, (g : Cn n → ℂ) x * (w : Cn n → ℂ) x)) ∧
      (∀ (φ : Cn n → ℂ) (w : L2Fn n), (∀ y ∉ k2Omega S D, φ y = 0) →
        (∫ x, φ x * (k2CutOmega S D w : Cn n → ℂ) x) = (∫ x, φ x * (w : Cn n → ℂ) x) ∧
        (∫ x, (k2CutOmega S D w : Cn n → ℂ) x * φ x) = (∫ x, (w : Cn n → ℂ) x * φ x)) ∧
      (∀ (q : ℕ) (u : L2Form n q), SupportedIn (k2Omega S D) (k2CutOmegaForm S D u)) ∧
      (∀ (q : ℕ) (u : L2Form n q), SupportedIn (k2Omega S D) u → k2CutOmegaForm S D u = u) ∧
      (∀ (q : ℕ) (u : L2Form n q), ‖k2CutOmegaForm S D u‖ ≤ ‖u‖) ∧
      (∀ (q : ℕ) (u u' : L2Form n q), SupportedIn (k2Omega S D) u' →
        ⟪u', k2CutOmegaForm S D u⟫_ℂ = ⟪u', u⟫_ℂ ∧ ⟪k2CutOmegaForm S D u, u'⟫_ℂ = ⟪u, u'⟫_ℂ) ∧
      (∀ (z : L2Form n 1) (Ψ : Fin n → Cn n → ℂ), (∀ k, ∀ y ∉ k2Omega S D, Ψ k y = 0) →
        pair1 (k2CutOmegaForm S D z) Ψ = pair1 z Ψ) ∧
      (∀ (ζ : L2Form n 2) (Θ : Fin n → Fin n → Cn n → ℂ),
        (∀ j k, ∀ y ∉ k2Omega S D, Θ j k y = 0) → pair2 (k2CutOmegaForm S D ζ) Θ = pair2 ζ Θ)) ∧
    -- (d)
    (∀ s : ℝ, 0 ≤ s →
      (∀ (ι : Type) (I : Finset ι) (w : ι → L2Fn n),
        tanNormSq S.e s (∑ i ∈ I, w i) ≤ (I.card : ℝ≥0∞) * ∑ i ∈ I, tanNormSq S.e s (w i)) ∧
      (∀ (c : ℂ) (w : L2Fn n),
        tanNormSq S.e s (c • w) = ENNReal.ofReal (‖c‖ ^ 2) * tanNormSq S.e s w) ∧
      (∀ (q : ℕ) (u : L2Form n q), ENNReal.ofReal (‖u‖ ^ 2) ≤ tanNormSqForm S.e s u) ∧
      (∀ (q : ℕ) (ι : Type) (I : Finset ι) (u : ι → L2Form n q),
        tanNormSqForm S.e s (∑ i ∈ I, u i) ≤
          (I.card : ℝ≥0∞) * ∑ i ∈ I, tanNormSqForm S.e s (u i)) ∧
      (∀ (q : ℕ) (c : ℂ) (u : L2Form n q),
        tanNormSqForm S.e s (c • u) = ENNReal.ofReal (‖c‖ ^ 2) * tanNormSqForm S.e s u) ∧
      (∀ (ι : Type) (I : Finset ι) (x : ι → L2Fn n),
        ‖∑ i ∈ I, x i‖ ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, ‖x i‖ ^ 2) ∧
      (∀ (q : ℕ) (ι : Type) (I : Finset ι) (x : ι → L2Form n q),
        ‖∑ i ∈ I, x i‖ ^ 2 ≤ (I.card : ℝ) * ∑ i ∈ I, ‖x i‖ ^ 2)) := by
  refine ⟨⟨?_, ?_, ?_, k30_one, k30_zero⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- (a), continuous multipliers
    intro a a' A ha ha' hA ⟨A', hA'⟩ w
    exact ⟨k30_add_left ha.aestronglyMeasurable hA ha'.aestronglyMeasurable hA' w,
      fun c => k30_const_mul ha.aestronglyMeasurable hA c w,
      k30_comp ha.aestronglyMeasurable hA ha'.aestronglyMeasurable hA' w,
      k30_norm_le ha.aestronglyMeasurable hA w⟩
  · -- (a), bounded measurable multipliers
    intro a A ha hA
    exact ⟨k30_norm_le ha hA, k30_add_right ha hA, k30_smul_right ha hA, k30_const_mul ha hA,
      ⟨k30CLM ha hA, k30CLM_apply ha hA⟩, fun q u => k30_form_norm_le ha hA u⟩
  · -- (a), composition and sums
    intro a a' A A' ha hA ha' hA'
    exact ⟨k30_comp ha hA ha' hA', k30_add_left ha hA ha' hA',
      fun q u => k30_form_comp ha hA ha' hA' u⟩
  · -- (b), continuous multipliers
    intro a ha ⟨A, hA⟩ w g
    exact ⟨k30_integral_sym ha.aestronglyMeasurable hA w g,
      k30_inner ha.aestronglyMeasurable hA w g, k30_star ha.aestronglyMeasurable hA w⟩
  · -- (b), bounded measurable multipliers
    intro a A ha hA
    exact ⟨k30_integral_sym ha hA, k30_integral_mul ha hA, k30_inner ha hA, k30_star ha hA,
      k30_pair1 ha hA, k30_pair2 ha hA, fun q u u' => k30_form_inner ha hA u u'⟩
  · -- (c), the cut-off
    intro D hΩ
    refine ⟨k30_cut_vanish S hΩ, fun w hw => k30_cut_eq S hΩ w hw, k30_cut_norm S hΩ,
      fun g w hg => ⟨k30_cut_inner_left S hΩ g w hg, k30_cut_inner_right S hΩ g w hg, ?_⟩,
      fun φ w hφ => ⟨?_, ?_⟩, fun q u => k30_cutForm_supp S hΩ u,
      fun q u hu => k30_cutForm_eq S hΩ u hu, fun q u => k30_cutForm_norm S hΩ u,
      fun q u u' hu' => k30_cutForm_inner S hΩ u u' hu', fun z Ψ hΨ => k30_cut_pair1 S hΩ z Ψ hΨ,
      fun ζ Θ hΘ => k30_cut_pair2 S hΩ ζ Θ hΘ⟩
    · exact k30_cut_integral_left S hΩ _ w (k30_ae_off S hΩ hg)
    · exact k30_cut_integral_left S hΩ φ w (Filter.Eventually.of_forall fun y hy => hφ y hy)
    · exact k30_cut_integral_right S hΩ φ w (Filter.Eventually.of_forall fun y hy => hφ y hy)
  · -- (d), sums and the tangential norm
    intro s hs
    exact ⟨fun ι I w => k30_tan_sum S.e s I w, k30_tan_smul S.e s,
      fun q u => k30_tanForm_ge S hs u, fun q ι I u => k30_tanForm_sum S.e s I u,
      fun q c u => k30_tanForm_smul S.e s c u, fun ι I x => k30_norm_sum_sq_le I x,
      fun q ι I x => k30_norm_sum_sq_le I x⟩

end CConvexGromov.Paper
