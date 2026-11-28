import CConvexGromov.Foundations.Basic
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.Domains

/-!
# The Kobayashi–Royden metric, Carathéodory metric, and directional gauges

Paper, §1.1 and §2:
* `κ_Ω(z;v) = inf {|a| : f ∈ 𝒪(𝔻, Ω), f(0) = z, a f'(0) = v}`, normalised by
 `κ_𝔻(0;v) = |v|`, and `k_Ω` is the integrated distance of `κ_Ω`.
* `γ_Ω(z;v) = sup {‖df(z) v‖ : f ∈ 𝒪(Ω, 𝔻), f(z) = 0}` is the Carathéodory–Reiffen metric.
* `q^{(1)}_Ω(z;v) = ‖v‖ / r_Ω(z;v)` (`dirSupportGauge`) and `q^{(k)}_Ω(z;v)` (`truncDirGauge`),
 with integrated distances `d^{(1)}_Ω` (`dirGaugeDist`) and `d^{(k)}_Ω` (`truncDirGaugeDist`).
-/

namespace CConvexGromov

open scoped InnerProductSpace

variable {n : ℕ}

/-- `[def:kobayashi]` The Kobayashi–Royden infinitesimal metric. -/
noncomputable def kobayashiRoyden (Ω : Set (Cn n)) (z v : Cn n) : ℝ :=
  sInf {r : ℝ | ∃ (f : ℂ → Cn n) (a : ℂ),
    DifferentiableOn ℂ f (Metric.ball 0 1) ∧ Set.MapsTo f (Metric.ball 0 1) Ω ∧
    f 0 = z ∧ a • deriv f 0 = v ∧ r = ‖a‖}

/-- The Kobayashi distance: the integrated distance of `κ_Ω` along Lipschitz curves in `Ω`. -/
noncomputable def kobayashiDist (Ω : Set (Cn n)) (z w : Cn n) : ℝ :=
  integratedDist Ω (kobayashiRoyden Ω) z w

/-- The Carathéodory–Reiffen infinitesimal metric
`γ_Ω(z;v) = sup {‖df(z) v‖ : f ∈ 𝒪(Ω, 𝔻), f(z) = 0}` (paper, §2). -/
noncomputable def caratheodoryReiffen (Ω : Set (Cn n)) (z v : Cn n) : ℝ :=
  sSup {r : ℝ | ∃ f : Cn n → ℂ,
    DifferentiableOn ℂ f Ω ∧ Set.MapsTo f Ω (Metric.ball 0 1) ∧
    f z = 0 ∧ r = ‖fderiv ℂ f z v‖}

/-- The integrated Carathéodory distance `d_{γ,Ω}` (paper, §17.3). -/
noncomputable def caratheodoryDist (Ω : Set (Cn n)) (z w : Cn n) : ℝ :=
  integratedDist Ω (caratheodoryReiffen Ω) z w

/-- The global directional support gauge `q^{(1)}_Ω(z;v) = ‖v‖ / r_Ω(z;v)` (paper, §2). -/
noncomputable def dirSupportGauge (Ω : Set (Cn n)) (z v : Cn n) : ℝ :=
  ‖v‖ / dirRadius Ω z v

/-- The integrated distance `d^{(1)}_Ω` of `q^{(1)}_Ω` (paper, §2). -/
noncomputable def dirGaugeDist (Ω : Set (Cn n)) (z w : Cn n) : ℝ :=
  integratedDist Ω (dirSupportGauge Ω) z w

/-- The inradius `R_Ω(z; V)` of the slice `(z + V) ∩ Ω` for a complex subspace `V ⊆ ℂⁿ`
(paper, §2). -/
noncomputable def planeRadius (Ω : Set (Cn n)) (z : Cn n) (V : Submodule ℂ (Cn n)) : ℝ :=
  sSup {r : ℝ | 0 < r ∧ ∀ w ∈ V, ‖w‖ < r → z + w ∈ Ω}

/-- The `k`-dimensional directional radius
`δ^{(k)}_Ω(z;v) = sup_{V ∈ Gr_ℂ(k,n), v ∈ V} R_Ω(z;V)` (paper, §2). -/
noncomputable def kDirRadius (Ω : Set (Cn n)) (k : ℕ) (z v : Cn n) : ℝ :=
  sSup {r : ℝ | ∃ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k ∧ v ∈ V ∧
    r = planeRadius Ω z V}

/-- The generalized complex `k`-quasihyperbolic gauge `q^{(k)}_Ω(z;v) = ‖v‖ / δ^{(k)}_Ω(z;v)`
(paper, §2). -/
noncomputable def truncDirGauge (Ω : Set (Cn n)) (k : ℕ) (z v : Cn n) : ℝ :=
  ‖v‖ / kDirRadius Ω k z v

/-- The integrated distance `d^{(k)}_Ω` of `q^{(k)}_Ω` (paper, §2). -/
noncomputable def truncDirGaugeDist (Ω : Set (Cn n)) (k : ℕ) (z w : Cn n) : ℝ :=
  integratedDist Ω (truncDirGauge Ω k) z w

/-- The transverse collar gauge `H^{(k)}_t(p;v) = q^{(k)}_Ω(Ψ(p,t); D_p Ψ(p,t) v)` at
logarithmic depth `t` (paper, (2.1)). -/
noncomputable def collarTransverseGauge (Ω : Set (Cn n)) (r₀ : ℝ) (k : ℕ) (t : ℝ)
    (p v : Cn n) : ℝ :=
  truncDirGauge Ω k (normalCollarMap Ω r₀ p t)
    (fderiv ℝ (fun q => normalCollarMap Ω r₀ q t) p v)

/-- The collar gauge `F((p, t); (v, a)) = |a| + H_t(p; v)` on `M × [0, ∞)` (paper, §3,
Theorem 3.2). -/
def collarGauge (H : ℝ → Cn n → Cn n → ℝ) (pt va : Cn n × ℝ) : ℝ :=
  |va.2| + H pt.2 pt.1 va.1

/-- The normal expansion exponent `λ_nor(Ω)` on real tangent vectors `v ∈ T_p ∂Ω`
(paper, (2.1), §17.2). -/
noncomputable def normalExpIndex (Ω : Set (Cn n)) (r₀ : ℝ) : ℝ :=
  sSup {lam : ℝ | 0 < lam ∧ ∃ C : ℝ, 0 < C ∧
    ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        collarTransverseGauge Ω r₀ 1 s p v ≤
          C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ 1 t p v}

end CConvexGromov
