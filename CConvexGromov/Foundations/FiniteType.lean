import CConvexGromov.Foundations.Domains
import Mathlib.Analysis.Analytic.Order
import Mathlib.Basic.Real.ENatENNReal

/-!
# D'Angelo one-type

Paper, §1.1:
`Δ₁(∂Ω, p) = sup_γ ord₀(ρ ∘ γ) / ord₀(γ - p)`, over nonconstant holomorphic curve germs
`γ` through `p`, singular germs included, with the order of `ρ ∘ γ` taken in the real
variables. The quotient does not depend on the defining function (D'Angelo); here we take
the infimum over all smooth local defining functions and record the independence as the
cited axiom `Cited.oneType_independent`.
-/

namespace CConvexGromov

open scoped ContDiff ENNReal

variable {n : ℕ}

/-- The real vanishing order at `z` of a real function of one complex variable: the least
`m` with `D^m f(z) ≠ 0` (real Fréchet derivatives), or `⊤` if there is none. -/
noncomputable def realVanishingOrder (f : ℂ → ℝ) (z : ℂ) : ℕ∞ :=
  sInf ((fun m : ℕ => (m : ℕ∞)) '' {m : ℕ | iteratedFDeriv ℝ m f z ≠ 0})

/-- A nonconstant holomorphic curve germ through `p`. -/
def IsHolCurveGerm (p : Cn n) (γ : ℂ → Cn n) : Prop :=
  AnalyticAt ℂ γ 0 ∧ γ 0 = p ∧ analyticOrderAt (fun ζ => γ ζ - p) 0 ≠ ⊤

/-- The contact ratio `ord₀(ρ ∘ γ) / ord₀(γ - p)`. -/
noncomputable def contactRatio (ρ : Cn n → ℝ) (p : Cn n) (γ : ℂ → Cn n) : ℝ≥0∞ :=
  (realVanishingOrder (ρ ∘ γ) 0 : ℝ≥0∞) / (analyticOrderAt (fun ζ => γ ζ - p) 0 : ℝ≥0∞)

/-- The one-type at `p` computed with the defining function `ρ`. -/
noncomputable def oneTypeWith (ρ : Cn n → ℝ) (p : Cn n) : ℝ≥0∞ :=
  ⨆ (γ : ℂ → Cn n) (_ : IsHolCurveGerm p γ), contactRatio ρ p γ

/-- `[def:type]` The D'Angelo one-type `Δ₁(∂Ω, p)`. -/
noncomputable def oneType (Ω : Set (Cn n)) (p : Cn n) : ℝ≥0∞ :=
  ⨅ (ρ : Cn n → ℝ) (_ : IsLocalDefiningFunction ∞ Ω p ρ), oneTypeWith ρ p

/-- `∂Ω` is of finite type. -/
def IsFiniteType (Ω : Set (Cn n)) : Prop :=
  ∀ p ∈ frontier Ω, oneType Ω p < ⊤

/-- The maximal type `M = max_{p ∈ ∂Ω} Δ₁(∂Ω, p)`. -/
noncomputable def maxType (Ω : Set (Cn n)) : ℝ≥0∞ :=
  ⨆ p ∈ frontier Ω, oneType Ω p

/-- The real vanishing order at `0 ∈ ℂᵏ` of a real function on `ℂᵏ`. -/
noncomputable def planeVanishingOrder {k : ℕ} (f : Cn k → ℝ) : ℕ∞ :=
  sInf ((fun m : ℕ => (m : ℕ∞)) '' {m : ℕ | iteratedFDeriv ℝ m f 0 ≠ 0})

/-- The maximal order of contact of complex affine `k`-planes through `p` with a local
defining function `ρ` (paper, §2, §4). -/
noncomputable def planeTypeWith (k : ℕ) (ρ : Cn n → ℝ) (p : Cn n) : ℝ≥0∞ :=
  ⨆ (E : Cn k →L[ℂ] Cn n) (_ : Isometry E),
    (planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) : ℝ≥0∞)

/-- The order of contact of complex affine `k`-planes with `∂Ω` at `p`. -/
noncomputable def planeType (Ω : Set (Cn n)) (k : ℕ) (p : Cn n) : ℝ≥0∞ :=
  ⨅ (ρ : Cn n → ℝ) (_ : IsLocalDefiningFunction ∞ Ω p ρ), planeTypeWith k ρ p

/-- The maximal `k`-plane contact order `M_k(Ω) = sup_{p ∈ ∂Ω, E*E = I_k} ord₀(ρ(p + Eζ))`
(paper, §2, §4). -/
noncomputable def maxPlaneType (Ω : Set (Cn n)) (k : ℕ) : ℝ≥0∞ :=
  ⨆ p ∈ frontier Ω, planeType Ω k p

/-- The maximal complex affine line contact order `M₁(Ω)` (paper, §1.2, §4, §17). -/
noncomputable def maxLineType (Ω : Set (Cn n)) : ℝ≥0∞ :=
  maxPlaneType Ω 1

end CConvexGromov
