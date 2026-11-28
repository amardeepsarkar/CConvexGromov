import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Paper.S18.Lem_18_8
import CConvexGromov.Paper.S18.Lem_18_9

/-!
# Proof of `CConvexGromov.Cited.definingFunction_order_independent`

Self-contained proof of `CConvexGromov.Cited.definingFunction_order_independent`.
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped ContDiff Topology

/-- If `ρ₂ = H * ρ₁` near `p` with `H` of class `C^m` at `p`, then vanishing of the derivatives of
order `< m` passes from `ρ₁ ∘ g` to `ρ₂ ∘ g`. -/
private lemma vanish_transfer {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (p : Cn n) (ρ₁ ρ₂ : Cn n → ℝ) (hρ₁ : ContDiffAt ℝ (∞ : WithTop ℕ∞) ρ₁ p)
    (hH : ∀ N : ℕ, ∃ H : Cn n → ℝ, ContDiffAt ℝ N H p ∧ ∀ᶠ y in 𝓝 p, ρ₂ y = H y * ρ₁ y)
    (g : X → Cn n) (x : X) (hg : ContDiffAt ℝ (∞ : WithTop ℕ∞) g x) (hgx : g x = p) (m : ℕ)
    (h0 : ∀ j < m, iteratedFDeriv ℝ j (ρ₁ ∘ g) x = 0) :
    ∀ j < m, iteratedFDeriv ℝ j (ρ₂ ∘ g) x = 0 := by
  obtain ⟨H, hHc, hHe⟩ := hH m
  subst hgx
  have hm : ((m : ℕ) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hgm : ContDiffAt ℝ m g x := hg.of_le hm
  have hu : ContDiffAt ℝ m (ρ₁ ∘ g) x := (hρ₁.of_le hm).comp x hgm
  have hw : ContDiffAt ℝ m (H ∘ g) x := hHc.comp x hgm
  have hev : (ρ₂ ∘ g) =ᶠ[𝓝 x] fun y => (H ∘ g) y * (ρ₁ ∘ g) y :=
    hg.continuousAt.eventually hHe
  intro j hj
  rw [(hev.iteratedFDeriv ℝ j).self_of_nhds]
  exact lem_18_8 (ρ₁ ∘ g) (H ∘ g) x m hu hw h0 j hj

/-- Two sets of naturals with the same initial gaps have the same infimum in `ℕ∞`. -/
private lemma sInf_cast_le {A B : Set ℕ}
    (h : ∀ m : ℕ, (∀ j < m, j ∉ A) → ∀ j < m, j ∉ B) :
    sInf ((fun m : ℕ => (m : ℕ∞)) '' A) ≤ sInf ((fun m : ℕ => (m : ℕ∞)) '' B) := by
  refine le_sInf ?_
  rintro _ ⟨m, hm, rfl⟩
  by_contra hcon
  have hA : ∀ j < m + 1, j ∉ A := by
    intro j hj hjA
    apply hcon
    have h1 : sInf ((fun m : ℕ => (m : ℕ∞)) '' A) ≤ (j : ℕ∞) := sInf_le ⟨j, hjA, rfl⟩
    have h2 : (j : ℕ∞) ≤ (m : ℕ∞) := by exact_mod_cast Nat.lt_succ_iff.mp hj
    exact h1.trans h2
  exact h (m + 1) hA m (Nat.lt_succ_self m) hm

/-- The common statement behind both conjuncts of `thm_18_10`. -/
private lemma order_eq {n : ℕ} {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (Ω : Set (Cn n)) (p : Cn n) (ρ₁ ρ₂ : Cn n → ℝ)
    (h₁ : IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω p ρ₁)
    (h₂ : IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω p ρ₂)
    (g : X → Cn n) (x : X) (hg : ContDiffAt ℝ (∞ : WithTop ℕ∞) g x) (hgx : g x = p) :
    sInf ((fun m : ℕ => (m : ℕ∞)) '' {m : ℕ | iteratedFDeriv ℝ m (ρ₁ ∘ g) x ≠ 0}) =
      sInf ((fun m : ℕ => (m : ℕ∞)) '' {m : ℕ | iteratedFDeriv ℝ m (ρ₂ ∘ g) x ≠ 0}) := by
  have hc₁ : ContDiffAt ℝ (∞ : WithTop ℕ∞) ρ₁ p := by
    obtain ⟨U, hU, hc, -⟩ := h₁
    exact hc.contDiffAt hU
  have hc₂ : ContDiffAt ℝ (∞ : WithTop ℕ∞) ρ₂ p := by
    obtain ⟨U, hU, hc, -⟩ := h₂
    exact hc.contDiffAt hU
  by_cases hp₁ : ρ₁ p = 0
  · have A := lem_18_9 Ω p ρ₁ ρ₂ h₁ h₂ hp₁
    have hp₂ : ρ₂ p = 0 := by
      obtain ⟨H, -, hH⟩ := A 0
      rw [hH.self_of_nhds, hp₁, mul_zero]
    have B := lem_18_9 Ω p ρ₂ ρ₁ h₂ h₁ hp₂
    refine le_antisymm (sInf_cast_le fun m hm => ?_) (sInf_cast_le fun m hm => ?_)
    · have := vanish_transfer p ρ₁ ρ₂ hc₁ A g x hg hgx m
        (fun j hj => not_not.mp (hm j hj))
      exact fun j hj => not_not.mpr (this j hj)
    · have := vanish_transfer p ρ₂ ρ₁ hc₂ B g x hg hgx m
        (fun j hj => not_not.mp (hm j hj))
      exact fun j hj => not_not.mpr (this j hj)
  · have hp₂ : ρ₂ p ≠ 0 := by
      intro hp₂
      obtain ⟨H, -, hH⟩ := lem_18_9 Ω p ρ₂ ρ₁ h₂ h₁ hp₂ 0
      exact hp₁ (by rw [hH.self_of_nhds, hp₂, mul_zero])
    have key : ∀ ρ : Cn n → ℝ, ρ p ≠ 0 →
        sInf ((fun m : ℕ => (m : ℕ∞)) '' {m : ℕ | iteratedFDeriv ℝ m (ρ ∘ g) x ≠ 0}) = 0 := by
      intro ρ hρ
      refine nonpos_iff_eq_zero.mp (sInf_le ⟨0, ?_, by simp⟩)
      simp only [Set.mem_ofPred_eq, ne_eq, ← norm_eq_zero (a := iteratedFDeriv ℝ 0 (ρ ∘ g) x),
        norm_iteratedFDeriv_zero]
      simpa [hgx] using hρ
    rw [key ρ₁ hp₁, key ρ₂ hp₂]

/-- [cite:dangelo-independence] D'Angelo (1982; self-contained blueprint Theorem
`cite:dangelo-independence`): curvewise and `k`-plane contact orders at `p`
do not depend on the choice of smooth (`C^∞`) local defining function. -/
theorem thm_18_10 {n : ℕ} (Ω : Set (Cn n)) (p : Cn n)
    (ρ₁ ρ₂ : Cn n → ℝ)
    (h₁ : IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω p ρ₁)
    (h₂ : IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω p ρ₂) :
    (∀ γ : ℂ → Cn n, ContDiffAt ℝ (∞ : WithTop ℕ∞) γ 0 → γ 0 = p →
      realVanishingOrder (ρ₁ ∘ γ) 0 = realVanishingOrder (ρ₂ ∘ γ) 0) ∧
    (∀ (k : ℕ) (E : Cn k →L[ℂ] Cn n),
      planeVanishingOrder (fun ζ : Cn k => ρ₁ (p + E ζ)) =
        planeVanishingOrder (fun ζ : Cn k => ρ₂ (p + E ζ))) := by
  refine ⟨fun γ hγ h0 => ?_, fun k E => ?_⟩
  · exact order_eq Ω p ρ₁ ρ₂ h₁ h₂ γ 0 hγ h0
  · have hg : ContDiffAt ℝ (∞ : WithTop ℕ∞) (fun ζ : Cn k => p + E ζ) 0 :=
      contDiffAt_const.add (E.restrictScalars ℝ).contDiff.contDiffAt
    exact order_eq Ω p ρ₁ ρ₂ h₁ h₂ (fun ζ : Cn k => p + E ζ) 0 hg (by simp)

end CConvexGromov.Paper
