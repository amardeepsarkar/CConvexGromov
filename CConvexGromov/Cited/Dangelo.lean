import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Paper.S18.Thm_18_10

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov
open scoped ContDiff

/-- [cite:dangelo-independence] D'Angelo (1982; self-contained blueprint Theorem
`cite:dangelo-independence`): curvewise and `k`-plane contact orders at `p`
do not depend on the choice of smooth (`C^∞`) local defining function. -/
theorem definingFunction_order_independent {n : ℕ} (Ω : Set (Cn n)) (p : Cn n)
    (ρ₁ ρ₂ : Cn n → ℝ)
    (h₁ : IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω p ρ₁)
    (h₂ : IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω p ρ₂) :
    (∀ γ : ℂ → Cn n, ContDiffAt ℝ (∞ : WithTop ℕ∞) γ 0 → γ 0 = p →
      realVanishingOrder (ρ₁ ∘ γ) 0 = realVanishingOrder (ρ₂ ∘ γ) 0) ∧
    (∀ (k : ℕ) (E : Cn k →L[ℂ] Cn n),
      planeVanishingOrder (fun ζ : Cn k => ρ₁ (p + E ζ)) =
        planeVanishingOrder (fun ζ : Cn k => ρ₂ (p + E ζ))) :=
  CConvexGromov.Paper.thm_18_10 Ω p ρ₁ ρ₂ h₁ h₂

/-- Defining-function independence of D'Angelo one-type (`oneTypeWith`), derived from
`definingFunction_order_independent`. -/
theorem oneType_independent {n : ℕ} (Ω : Set (Cn n)) (p : Cn n) (ρ₁ ρ₂ : Cn n → ℝ)
    (h₁ : IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω p ρ₁)
    (h₂ : IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω p ρ₂) :
    oneTypeWith ρ₁ p = oneTypeWith ρ₂ p := by
  unfold oneTypeWith contactRatio
  refine iSup_congr fun γ => iSup_congr fun hγ => ?_
  rw [(definingFunction_order_independent Ω p ρ₁ ρ₂ h₁ h₂).1 γ
    (hγ.1.contDiffAt.restrict_scalars ℝ) hγ.2.1]

/-- Defining-function independence of `k`-plane contact order (`planeTypeWith`), derived from
`definingFunction_order_independent`. -/
theorem planeType_independent {n : ℕ} (Ω : Set (Cn n)) (k : ℕ) (p : Cn n) (ρ₁ ρ₂ : Cn n → ℝ)
    (h₁ : IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω p ρ₁)
    (h₂ : IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω p ρ₂) :
    planeTypeWith k ρ₁ p = planeTypeWith k ρ₂ p := by
  unfold planeTypeWith
  refine iSup_congr fun E => iSup_congr fun _ => ?_
  rw [(definingFunction_order_independent Ω p ρ₁ ρ₂ h₁ h₂).2 k E]

end CConvexGromov.Cited
