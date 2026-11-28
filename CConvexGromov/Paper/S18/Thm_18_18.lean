import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Paper.S18.Lem_18_18_8

/-!
# Proof of `CConvexGromov.Cited.signedDist_contDiff`

Self-contained proof of `CConvexGromov.Cited.signedDist_contDiff`.
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped ContDiff

/-- [cite:signed-distance] Gilbarg–Trudinger (2001, Lemma 14.16; blueprint Theorem
`cite:signed-distance`): for `n ≥ 1` and a bounded domain `Ω ⊂ ℂⁿ` with `C^k` boundary
(`k : ℕ∞`, `k ≥ 2`), there is `r₀ > 0` such that `signedDist Ω` is `C^k` on `tubularNbhd Ω r₀`,
its real gradient has unit norm there, `signedDist Ω (p + t ν(p)) = t` for `p ∈ ∂Ω` and `|t| < r₀`,
and `x ↦ x - signedDist Ω x • realGrad (signedDist Ω) x` retracts `tubularNbhd Ω r₀` onto `∂Ω`. -/
theorem thm_18_18 {n : ℕ} (hn : 1 ≤ n) (k : ℕ∞) (hk : 2 ≤ k)
    (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hCk : HasCkBoundary (k : WithTop ℕ∞) Ω) :
    ∃ r₀ : ℝ, 0 < r₀ ∧
      ContDiffOn ℝ (k : WithTop ℕ∞) (signedDist Ω) (tubularNbhd Ω r₀) ∧
      (∀ x ∈ tubularNbhd Ω r₀, ‖realGrad (signedDist Ω) x‖ = 1) ∧
      (∀ p ∈ frontier Ω, ∀ t : ℝ, |t| < r₀ →
        signedDist Ω (p + (t : ℂ) • outwardUnitNormal Ω p) = t) ∧
      (∀ x ∈ tubularNbhd Ω r₀,
        let p := x - (signedDist Ω x : ℂ) • realGrad (signedDist Ω) x
        p ∈ frontier Ω ∧ outwardUnitNormal Ω p = realGrad (signedDist Ω) x) := by
  have hC : ∀ p ∈ frontier Ω, ∃ ρ : Cn n → ℝ,
      Standard.SignedDistance.IsLocalDefFun (k : WithTop ℕ∞) Ω p ρ := hCk
  obtain ⟨r, hr, ν, hν, hfoot⟩ := lem_18_18_8 hD.1 hb k hk hC
  have hfun : signedDist Ω = Standard.SignedDistance.sdist Ω := rfl
  have hinner : ∀ x y : Cn n, inner ℝ x y = (inner ℂ x y).re := fun x y => by
    simp [PiLp.inner_apply]
  have hsm : ∀ (t : ℝ) (v : Cn n), (t : ℂ) • v = t • v := fun t v => by
    ext i
    simp
  have hgrad : ∀ p ∈ frontier Ω, ∀ t : ℝ, |t| < r →
      realGrad (signedDist Ω) (p + t • ν p) = ν p := by
    intro p hp t ht
    have h := ((hν p hp).2 t ht).2.2
    rw [← hfun] at h
    have h2 : ∀ w : Cn n,
        (inner ℂ (realGrad (signedDist Ω) (p + t • ν p) - ν p) w).re = 0 := by
      intro w
      rw [inner_sub_left, Complex.sub_re, re_inner_realGrad, h, innerSL_apply_apply, hinner]
      exact sub_self _
    have h3 := h2 (realGrad (signedDist Ω) (p + t • ν p) - ν p)
    have h4 := inner_self_eq_norm_sq (𝕜 := ℂ) (realGrad (signedDist Ω) (p + t • ν p) - ν p)
    have h5 : ‖realGrad (signedDist Ω) (p + t • ν p) - ν p‖ ^ 2 = 0 := by
      rw [← h4]
      exact h3
    exact sub_eq_zero.1 (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h5))
  have hnormal : ∀ p ∈ frontier Ω, outwardUnitNormal Ω p = ν p := by
    intro p hp
    have := hgrad p hp 0 (by simpa using hr)
    simpa [outwardUnitNormal] using this
  have hfootx : ∀ x ∈ tubularNbhd Ω r, ∃ p ∈ frontier Ω, x = p + signedDist Ω x • ν p :=
    fun x hx => hfoot hx.1 x
  refine ⟨r, hr, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := hfootx x hx
    have h := ((hν p hp).2 (signedDist Ω x) hx.2).2.1
    rw [← hfun, ← hxp] at h
    exact h.contDiffWithinAt
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := hfootx x hx
    have h := hgrad p hp (signedDist Ω x) hx.2
    rw [← hxp] at h
    rw [h]
    exact (hν p hp).1
  · intro p hp t ht
    rw [hnormal p hp, hsm]
    exact ((hν p hp).2 t ht).1
  · intro x hx
    obtain ⟨p, hp, hxp⟩ := hfootx x hx
    have hg : realGrad (signedDist Ω) x = ν p := by
      have h := hgrad p hp (signedDist Ω x) hx.2
      rwa [← hxp] at h
    have hp' : x - (signedDist Ω x : ℂ) • realGrad (signedDist Ω) x = p := by
      rw [hg, hsm, eq_comm, eq_sub_iff_add_eq]
      exact hxp.symm
    show x - (signedDist Ω x : ℂ) • realGrad (signedDist Ω) x ∈ frontier Ω ∧
      outwardUnitNormal Ω (x - (signedDist Ω x : ℂ) • realGrad (signedDist Ω) x) =
        realGrad (signedDist Ω) x
    rw [hp', hg]
    exact ⟨hp, hnormal p hp⟩

end CConvexGromov.Paper

