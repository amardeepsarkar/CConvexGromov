import CConvexGromov.Standard.NpzCaratheodory.Basic

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-sqrt]` Holomorphic square roots on an open simply connected subset of `ℂ`. -/
theorem lem_18_11 {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (hg0 : ∀ z ∈ U, g z ≠ 0) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f U ∧ ∀ z ∈ U, f z ^ 2 = g z := by
  obtain ⟨f, hfc, hf⟩ := Complex.exists_continuousOn_pow_eq hUc hUo hg.continuousOn
    (by rintro ⟨z, hz, h⟩; exact hg0 z hz h) two_ne_zero
  refine ⟨f, ?_, fun z _ => hf z⟩
  intro z hz
  have hfz : f z ≠ 0 := by
    intro h
    apply hg0 z hz
    rw [← hf z, h]
    simp
  have hsq : HasStrictDerivAt (fun w : ℂ => w ^ 2) (2 * f z) (f z) := by
    simpa using hasStrictDerivAt_pow 2 (f z)
  have hne : (2 * f z) ≠ 0 := mul_ne_zero two_ne_zero hfz
  have hs : HasStrictDerivAt (hsq.localInverse (fun w : ℂ => w ^ 2) (2 * f z) (f z) hne)
      (2 * f z)⁻¹ ((f z) ^ 2) := hsq.to_localInverse hne
  have hleft : ∀ᶠ w in nhds (f z),
      hsq.localInverse (fun w : ℂ => w ^ 2) (2 * f z) (f z) hne (w ^ 2) = w :=
    hsq.eventually_left_inverse hne
  have hfc' : ContinuousAt f z := hfc.continuousAt (hUo.mem_nhds hz)
  have h1 : ∀ᶠ y in nhds z,
      hsq.localInverse (fun w : ℂ => w ^ 2) (2 * f z) (f z) hne (f y ^ 2) = f y :=
    hfc'.eventually hleft
  have h2 : f =ᶠ[nhds z]
      fun y => hsq.localInverse (fun w : ℂ => w ^ 2) (2 * f z) (f z) hne (g y) := by
    filter_upwards [h1] with y hy
    rw [← hf y]
    exact hy.symm
  have hgz : DifferentiableAt ℂ g z := hg.differentiableAt (hUo.mem_nhds hz)
  have hs' : DifferentiableAt ℂ
      (hsq.localInverse (fun w : ℂ => w ^ 2) (2 * f z) (f z) hne) (g z) := by
    rw [← hf z]
    exact hs.hasDerivAt.differentiableAt
  exact ((hs'.comp z hgz).congr_of_eventuallyEq h2).differentiableWithinAt

end CConvexGromov.Paper

