import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Topology.Homotopy.Lifting

/-!
# Logarithmic variation along paths in `ℂ \ {0}` and square-grid boundary primitives

General definitions for lifting paths in `CStar := {z : ℂ // z ≠ 0}` along the covering map
`Complex.isCoveringMap_exp` and representing the `N × N` grid on `[-R, R]² ⊂ ℂ`.
-/

namespace CConvexGromov.Standard.ApsSupports

open unitInterval

/-- The punctured complex plane `ℂ \ {0}`. -/
abbrev CStar := {z : ℂ // z ≠ 0}

/-- The exponential map `ℂ → CStar`. -/
noncomputable def expCStar (z : ℂ) : CStar :=
  ⟨Complex.exp z, Complex.exp_ne_zero z⟩

/-- Canonical lift `I → ℂ` of a path `γ : Path a b` in `CStar` starting at `Complex.log a.1`. -/
noncomputable def logLift {a b : CStar} (γ : Path a b) : C(I, ℂ) :=
  Complex.isCoveringMap_exp.liftPath γ.toContinuousMap (Complex.log a.1)
    (by
      change γ 0 = expCStar (Complex.log a.1)
      rw [γ.source]
      exact Subtype.ext (Complex.exp_log a.2).symm)

theorem exp_logLift {a b : CStar} (γ : Path a b) (t : I) :
    Complex.exp (logLift γ t) = (γ t).1 := by
  have h := congr_fun (Complex.isCoveringMap_exp.liftPath_lifts γ.toContinuousMap
    (Complex.log a.1) (by
      change γ 0 = expCStar (Complex.log a.1)
      rw [γ.source]
      exact Subtype.ext (Complex.exp_log a.2).symm)) t
  exact congr_arg Subtype.val h

theorem logLift_zero {a b : CStar} (γ : Path a b) :
    logLift γ 0 = Complex.log a.1 :=
  Complex.isCoveringMap_exp.liftPath_zero _ _ _

/-- Net logarithmic variation `Γ(1) - Γ(0)` along a path `γ : Path a b` in `CStar`. -/
noncomputable def logVar {a b : CStar} (γ : Path a b) : ℂ :=
  logLift γ 1 - logLift γ 0

/-- Vertex `(i, j)` of the `N × N` grid on `[-R, R]² ⊂ ℂ`. -/
noncomputable def gridVertex (R : ℝ) (N i j : ℕ) : ℂ :=
  ((-R + 2 * R * (i : ℝ) / (N : ℝ) : ℝ) : ℂ) +
    ((-R + 2 * R * (j : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I

/-- Given a nonvanishing affine segment `(1 - t) z₁ + t z₂ ≠ 0` in `ℂ`, the reciprocal path
`t ↦ ((1 - t) z₁ + t z₂)⁻¹` in `CStar`. -/
noncomputable def invSegPath {z₁ z₂ : ℂ} {a b : CStar}
    (hseg : ∀ t : I, (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂ ≠ 0)
    (ha : z₁⁻¹ = a.1) (hb : z₂⁻¹ = b.1) : Path a b where
  toFun t := ⟨((1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂)⁻¹, inv_ne_zero (hseg t)⟩
  continuous_toFun := Continuous.subtype_mk
    (Continuous.inv₀ (by fun_prop) hseg) _
  source' := by
    ext
    simpa using ha
  target' := by
    ext
    simpa using hb

end CConvexGromov.Standard.ApsSupports
