import CConvexGromov.Foundations.Sobolev
import CConvexGromov.Foundations.MetricGeometry

/-!
# The Bergman kernel on the diagonal, Bergman metric, and minimal bases

* `K_D(z) = sup {|f(z)|² : f holomorphic on D, ∫_D |f|² ≤ 1}` (extremal characterisation;
 paper, §7.1).
* `β_D(z;v)` is the Bergman infinitesimal metric and `bergmanDist D` its integrated distance.
* `IsMinimalBasisAt D z u` and `minimalBasisRadii D z u` are the minimal orthonormal bases
 and polydisc radii `τ_j(z) = r_D(z; u_j)` of Nikolov–Pflug–Zwonek (Result 15.3).
-/

namespace CConvexGromov

open MeasureTheory
open scoped InnerProductSpace

variable {n : ℕ}

/-- `[def:bergman]` The Bergman kernel on the diagonal. -/
noncomputable def bergmanKernelDiag (D : Set (Cn n)) (z : Cn n) : ℝ :=
  sSup {r : ℝ | ∃ f : Cn n → ℂ, DifferentiableOn ℂ f D ∧ MemLp f 2 (volume.restrict D) ∧
    (∫ x in D, ‖f x‖ ^ 2) ≤ 1 ∧ r = ‖f z‖ ^ 2}

/-- The squared Bergman metric `β_D(z;v)²` via its extremal characterisation:
`sup {‖df(z) v‖² / K_D(z) : f ∈ 𝒪(D) ∩ L²(D), f(z) = 0, ∫_D |f|² ≤ 1}` (paper, §7.1, §15). -/
noncomputable def bergmanMetricSq (D : Set (Cn n)) (z v : Cn n) : ℝ :=
  sSup {r : ℝ | ∃ f : Cn n → ℂ, DifferentiableOn ℂ f D ∧ MemLp f 2 (volume.restrict D) ∧
    (∫ x in D, ‖f x‖ ^ 2) ≤ 1 ∧ f z = 0 ∧ r = ‖fderiv ℂ f z v‖ ^ 2 / bergmanKernelDiag D z}

/-- The Bergman infinitesimal metric `β_D(z;v)` (paper, §7.1, §15). -/
noncomputable def bergmanMetric (D : Set (Cn n)) (z v : Cn n) : ℝ :=
  Real.sqrt (bergmanMetricSq D z v)

/-- The integrated Bergman distance `d_{B,D}` (paper, §16.2, §17.3). -/
noncomputable def bergmanDist (D : Set (Cn n)) (z w : Cn n) : ℝ :=
  integratedDist D (bergmanMetric D) z w

/-- The minimal-basis polydisc radii `τ_j(z) = r_D(z; u_j)` associated with a basis `u` at `z`
(paper, (15.4)). -/
noncomputable def minimalBasisRadii (D : Set (Cn n)) (z : Cn n) (u : Fin n → Cn n)
    (j : Fin n) : ℝ :=
  dirRadius D z (u j)

/-- `u = (u_1, …, u_n)` is a minimal orthonormal basis for `D` at `z` in the sense of
Nikolov–Pflug–Zwonek (paper, §15.2): `u` is `ℂ`-orthonormal, its directional radii
`τ_j = r_D(z; u_j)` are nondecreasing, and each `u_j` minimises `r_D(z; ·)` among unit vectors
orthogonal to `u_0, …, u_{j-1}`. -/
def IsMinimalBasisAt (D : Set (Cn n)) (z : Cn n) (u : Fin n → Cn n) : Prop :=
  Orthonormal ℂ u ∧ Monotone (minimalBasisRadii D z u) ∧
    ∀ (j : Fin n) (w : Cn n), ‖w‖ = 1 → (∀ i : Fin n, i < j → ⟪u i, w⟫_ℂ = 0) →
      minimalBasisRadii D z u j ≤ dirRadius D z w

end CConvexGromov
