import CConvexGromov.Standard.WzCollar.Defs
import CConvexGromov.Standard.WzCollar.Curves

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Any two points of the base are joined by a Lipschitz curve (Lemma 18.22.2)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzCollar Set
open scoped ENNReal NNReal

variable {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ} {c₀ C₀ C lam : ℝ}

/-- Compact connected and uniformly locally Lipschitz path-connected: any two points of `M` are joined by an admissible curve in `M`. -/
theorem lem_18_22_2 (hc : CollarHyp M H c₀ C₀ C lam) :
    ∀ p ∈ M, ∀ q ∈ M, ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ := by
  obtain ⟨δ, hδ, K, hK, hlip⟩ := hc.lip
  intro p hp q hq
  let A : Set (Cn n) := {q | q ∈ M ∧ ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ}
  let U : Set (Cn n) := ⋃ a ∈ A, Metric.ball a δ
  let V : Set (Cn n) := ⋃ a ∈ M \ A, Metric.ball a δ
  have hU : IsOpen U := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hV : IsOpen V := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hpA : p ∈ A := ⟨hp, _, IsAdmissibleCurve.const hp⟩
  have hcov : M ⊆ U ∪ V := by
    intro r hr
    by_cases hrA : r ∈ A
    · exact Or.inl (mem_biUnion hrA (Metric.mem_ball_self hδ))
    · exact Or.inr (mem_biUnion (⟨hr, hrA⟩ : r ∈ M \ A) (Metric.mem_ball_self hδ))
  have hstep : ∀ a ∈ A, ∀ r ∈ M, r ∈ Metric.ball a δ → r ∈ A := by
    intro a ha r hr hra
    obtain ⟨σ₁, h₁⟩ := ha.2
    have hd : ‖a - r‖ < δ := by
      rw [← dist_eq_norm, dist_comm]
      exact hra
    obtain ⟨σ₂, h₂, -⟩ := hlip a ha.1 r hr hd
    exact ⟨hr, _, h₁.concat h₂⟩
  by_contra hqA
  have hqA' : q ∉ A := fun h => hqA h.2
  obtain ⟨r, hrM, hrU, hrV⟩ := hc.isConnected.isPreconnected U V hU hV hcov
    ⟨p, hp, mem_biUnion hpA (Metric.mem_ball_self hδ)⟩
    ⟨q, hq, mem_biUnion (⟨hq, hqA'⟩ : q ∈ M \ A) (Metric.mem_ball_self hδ)⟩
  obtain ⟨a, ha, hra⟩ := mem_iUnion₂.mp hrU
  obtain ⟨b, hb, hrb⟩ := mem_iUnion₂.mp hrV
  have hrA := hstep a ha r hrM hra
  exact hb.2 (hstep r hrA b hb.1 (Metric.mem_ball_comm.mp hrb))

end CConvexGromov.Paper
