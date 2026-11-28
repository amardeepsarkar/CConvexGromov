import CConvexGromov.Standard.NpzCaratheodory.Basic

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-inverse]` The inverse of a disc embedding on a disc contained in its image. -/
theorem lem_18_15_12 {U : Set ℂ} (hUo : IsOpen U) {p : ℂ} (hp : p ∈ U) {F : ℂ → ℂ}
    (hF : IsDiscEmbedding U p F) {ρ : ℝ} (hρ : 0 < ρ) (hsub : ball (0 : ℂ) ρ ⊆ F '' U) :
    ∃ ψ : ℂ → ℂ, DifferentiableOn ℂ ψ (ball 0 ρ) ∧ InjOn ψ (ball 0 ρ) ∧ MapsTo ψ (ball 0 ρ) U ∧
      ψ 0 = p ∧ deriv ψ 0 * deriv F p = 1 := by
  obtain ⟨hFd, hFm, hFi, hFp, hFder⟩ := hF
  have hψU : ∀ w ∈ ball (0 : ℂ) ρ,
      Function.invFunOn F U w ∈ U ∧ F (Function.invFunOn F U w) = w :=
    fun w hw => Function.invFunOn_pos (hsub hw)
  have hψF : ∀ z ∈ U, Function.invFunOn F U (F z) = z :=
    fun z hz => hFi.leftInvOn_invFunOn hz
  have hder : ∀ w ∈ ball (0 : ℂ) ρ,
      HasDerivAt (Function.invFunOn F U) (deriv F (Function.invFunOn F U w))⁻¹ w := by
    intro w hw
    obtain ⟨hz, hFz⟩ := hψU w hw
    have hs : HasStrictDerivAt F (deriv F (Function.invFunOn F U w)) (Function.invFunOn F U w) :=
      (hFd.analyticAt (hUo.mem_nhds hz)).hasStrictDerivAt
    have hne := hFder _ hz
    have hg := hs.to_localInverse hne
    have hr := hs.eventually_right_inverse hne
    have hgz := (hs.eventually_left_inverse hne).self_of_nhds
    have hcont := hg.hasDerivAt.continuousAt
    have hUn : U ∈ nhds (hs.localInverse F _ _ hne (F (Function.invFunOn F U w))) := by
      rw [hgz]
      exact hUo.mem_nhds hz
    have hmem : ∀ᶠ y in nhds (F (Function.invFunOn F U w)),
        hs.localInverse F _ _ hne y ∈ U := hcont hUn
    have heq : Function.invFunOn F U =ᶠ[nhds (F (Function.invFunOn F U w))]
        hs.localInverse F _ _ hne := by
      filter_upwards [hr, hmem] with y hy hyU
      calc Function.invFunOn F U y
          = Function.invFunOn F U (F (hs.localInverse F _ _ hne y)) := by rw [hy]
        _ = hs.localInverse F _ _ hne y := hψF _ hyU
    have h1 := hg.hasDerivAt.congr_of_eventuallyEq heq
    rwa [hFz] at h1
  have hψ0 : Function.invFunOn F U 0 = p := by
    have h1 := hψF p hp
    rwa [hFp] at h1
  refine ⟨Function.invFunOn F U,
    fun w hw => (hder w hw).differentiableAt.differentiableWithinAt, ?_,
    fun w hw => (hψU w hw).1, hψ0, ?_⟩
  · intro w1 h1 w2 h2 h
    rw [← (hψU w1 h1).2, ← (hψU w2 h2).2, h]
  · rw [(hder 0 (mem_ball_self hρ)).deriv, hψ0]
    exact inv_mul_cancel₀ (hFder p hp)

end CConvexGromov.Paper

