import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.GromovProduct

/-!
# Metric geometry: integrated distances, geodesics, Gromov hyperbolicity

The paper works with distances that are *not* given as a `MetricSpace` instance on a type
(the Kobayashi distance `k_Ω`, the gauge distances `d^{(k)}_Ω`), so everything here is
phrased for a distance function `d : α → α → ℝ` on a set `S`.

* `integratedDist Ω F x y` integrates a gauge `F(z;v)` along Lipschitz curves in `Ω`
 (paper, §2: "the integrated distance of the gauge").
* `IsGeodesicFor d S`, `IsProperFor d S`, `IsGromovHyperbolicFor d S` follow the paper's
 definition (§1.1): a geodesic space whose geodesic triangles are `δ₀`-thin.
-/

namespace CConvexGromov

open MeasureTheory Set
open scoped ENNReal NNReal Topology

section Integrated

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A Lipschitz curve `σ : [0,1] → Ω` from `x` to `y` (values outside `[0,1]` are ignored
except through the Lipschitz condition). Lipschitz curves are, up to reparametrisation,
the absolutely continuous curves used in the paper. -/
def IsAdmissibleCurve (Ω : Set E) (x y : E) (σ : ℝ → E) : Prop :=
  (∃ K : ℝ≥0, LipschitzWith K σ) ∧ σ 0 = x ∧ σ 1 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ Ω

/-- The `F`-length `∫₀¹ F(σ(t); σ'(t)) dt` of a curve, as an extended real. -/
noncomputable def gaugeLength (F : E → E → ℝ) (σ : ℝ → E) : ℝ≥0∞ :=
  ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (F (σ t) (deriv σ t))

/-- `[def:gauge]` The integrated distance of a gauge `F` on `Ω`: the infimum of the
`F`-lengths of admissible curves from `x` to `y`. -/
noncomputable def integratedDist (Ω : Set E) (F : E → E → ℝ) (x y : E) : ℝ :=
  (⨅ (σ : ℝ → E) (_ : IsAdmissibleCurve Ω x y σ), gaugeLength F σ).toReal

end Integrated

section Hyperbolic

variable {α : Type*}

/-- `d` is a metric on `S` (all axioms required only on `S`). -/
def IsMetricOn (d : α → α → ℝ) (S : Set α) : Prop :=
  (∀ x ∈ S, d x x = 0) ∧ (∀ x ∈ S, ∀ y ∈ S, d x y = d y x) ∧
  (∀ x ∈ S, ∀ y ∈ S, d x y = 0 → x = y) ∧
  (∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, d x z ≤ d x y + d y z)

/-- `γ` is a geodesic segment from `x` to `y` in `S` for `d`: `γ 0 = x`, `γ (d x y) = y`,
and `γ` is an isometric embedding of `[0, d x y]` into `S`. -/
def IsGeodesicSegmentFor (d : α → α → ℝ) (S : Set α) (γ : ℝ → α) (x y : α) : Prop :=
  γ 0 = x ∧ γ (d x y) = y ∧ (∀ t ∈ Icc 0 (d x y), γ t ∈ S) ∧
    ∀ s ∈ Icc 0 (d x y), ∀ t ∈ Icc 0 (d x y), d (γ s) (γ t) = |s - t|

/-- `(S, d)` is a geodesic metric space. -/
def IsGeodesicFor (d : α → α → ℝ) (S : Set α) : Prop :=
  IsMetricOn d S ∧ ∀ x ∈ S, ∀ y ∈ S, ∃ γ : ℝ → α, IsGeodesicSegmentFor d S γ x y

/-- `d` induces the subspace topology on `S` (metric balls form a neighbourhood basis at every
`x ∈ S`). -/
def InducesTopologyOn [TopologicalSpace α] (d : α → α → ℝ) (S : Set α) : Prop :=
  ∀ x ∈ S, (𝓝[S] x).HasBasis (fun r : ℝ => 0 < r) (fun r => {y | y ∈ S ∧ d x y < r})

/-- `(S, d)` is proper: `d` induces the subspace topology on `S` and closed `d`-balls in `S` are
compact. -/
def IsProperFor [TopologicalSpace α] (d : α → α → ℝ) (S : Set α) : Prop :=
  InducesTopologyOn d S ∧ ∀ x ∈ S, ∀ r : ℝ, IsCompact {y | y ∈ S ∧ d x y ≤ r}

/-- `[def:gromov]` Gromov hyperbolicity (paper, §1.1): `(S, d)` is geodesic and there is
`δ₀ ≥ 0` such that every side of every geodesic triangle lies in the closed
`δ₀`-neighbourhood of the other two sides. Checking the first side of every triangle
covers all sides, by relabelling. -/
def IsGromovHyperbolicFor (d : α → α → ℝ) (S : Set α) : Prop :=
  IsGeodesicFor d S ∧ ∃ δ₀ : ℝ, 0 ≤ δ₀ ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ γ₁ γ₂ γ₃ : ℝ → α,
      IsGeodesicSegmentFor d S γ₁ x y → IsGeodesicSegmentFor d S γ₂ y z →
      IsGeodesicSegmentFor d S γ₃ z x →
      ∀ t ∈ Icc 0 (d x y),
        (∃ s ∈ Icc 0 (d y z), d (γ₁ t) (γ₂ s) ≤ δ₀) ∨
        (∃ s ∈ Icc 0 (d z x), d (γ₁ t) (γ₃ s) ≤ δ₀)

/-- Two distances on `S` are bi-Lipschitz equivalent. -/
def BiLipschitzEquivOn (d₁ d₂ : α → α → ℝ) (S : Set α) : Prop :=
  ∃ L : ℝ, 1 ≤ L ∧ ∀ x ∈ S, ∀ y ∈ S, d₂ x y ≤ L * d₁ x y ∧ d₁ x y ≤ L * d₂ x y

/-- `[def:approx-midpoint]` A distance `d` on `S` has approximate midpoints if for all
`x, y ∈ S` and `ε > 0` there is `m ∈ S` within `d(x,y)/2 + ε` of both `x` and `y`
(blueprint, Definition `def:approx-midpoint`). -/
def HasApproxMidpoints (d : α → α → ℝ) (S : Set α) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∀ ε : ℝ, 0 < ε →
    ∃ m ∈ S, d x m ≤ d x y / 2 + ε ∧ d m y ≤ d x y / 2 + ε

/-- `γ : [a, b] → S` is an `(L, C)`-quasi-geodesic in `(S, d)` (paper, §2):
`L⁻¹ |s - t| - C ≤ d(γ(s), γ(t)) ≤ L |s - t| + C` for all `s, t ∈ [a, b]`. -/
def IsQuasiGeodesicFor (d : α → α → ℝ) (S : Set α) (L C : ℝ) (γ : ℝ → α) (a b : ℝ) : Prop :=
  a ≤ b ∧ 1 ≤ L ∧ 0 ≤ C ∧ (∀ t ∈ Icc a b, γ t ∈ S) ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
      L⁻¹ * |s - t| - C ≤ d (γ s) (γ t) ∧ d (γ s) (γ t) ≤ L * |s - t| + C

/-- Four `(L, C)`-quasi-geodesics in `(S, d)` forming a closed quadrilateral (paper, §2, §4, §5). -/
def IsQuasiGeodesicQuadFor (d : α → α → ℝ) (S : Set α) (L C : ℝ)
    (γ₁ γ₂ γ₃ γ₄ : ℝ → α) (a₁ b₁ a₂ b₂ a₃ b₃ a₄ b₄ : ℝ) : Prop :=
  IsQuasiGeodesicFor d S L C γ₁ a₁ b₁ ∧
  IsQuasiGeodesicFor d S L C γ₂ a₂ b₂ ∧
  IsQuasiGeodesicFor d S L C γ₃ a₃ b₃ ∧
  IsQuasiGeodesicFor d S L C γ₄ a₄ b₄ ∧
  γ₁ b₁ = γ₂ a₂ ∧ γ₂ b₂ = γ₃ a₃ ∧ γ₃ b₃ = γ₄ a₄ ∧ γ₄ b₄ = γ₁ a₁

/-- The Gromov product `(x | y)_o = ½ (d(o,x) + d(o,y) - d(x,y))` with basepoint `o`
(paper, §6). -/
noncomputable def gromovProductAt (d : α → α → ℝ) (o x y : α) : ℝ :=
  (d o x + d o y - d x y) / 2

end Hyperbolic

end CConvexGromov
