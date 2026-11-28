import Mathlib.Analysis.Complex.RiemannMapping
import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.MeanValue
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Nikolov–Pflug–Zwonek Carathéodory lower bound: common definitions

`IsDiscEmbedding U p F`: `F` is holomorphic and injective on `U`, maps `U` into the unit disc,
has nowhere vanishing derivative on `U`, and `F p = 0`. (This is the family used in the proof of the
Riemann mapping theorem.)
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.NpzCaratheodory

open Metric Set

/-- Injective holomorphic maps of `U` into the unit disc with `F p = 0` and `F' ≠ 0` on `U`. -/
def IsDiscEmbedding (U : Set ℂ) (p : ℂ) (F : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ F U ∧ MapsTo F U (ball 0 1) ∧ InjOn F U ∧ F p = 0 ∧ ∀ z ∈ U, deriv F z ≠ 0

end CConvexGromov.Standard.NpzCaratheodory
