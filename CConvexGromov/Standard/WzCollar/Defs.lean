import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Metric

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Expanding collars: the hypothesis bundle, level distances and the bridge height

Auxiliary definitions for the Wang–Zimmer expanding collar theorem (proof of
`Cited.wangZimmer_expandingCollar`). `CollarHyp` bundles the hypotheses of the target with the
four constants `c₀ C₀ C lam` fixed.
-/

namespace CConvexGromov.Standard.WzCollar

open CConvexGromov Set

variable {n : ℕ}

/-- The hypotheses of the expanding-collar theorem, with the constants `c₀ ≤ C₀` (comparison at
height `0`), `C ≥ 1` and `lam > 0` (expansion) fixed. -/
structure CollarHyp (M : Set (Cn n)) (H : ℝ → Cn n → Cn n → ℝ) (c₀ C₀ C lam : ℝ) : Prop where
  isCompact : IsCompact M
  isConnected : IsConnected M
  lip : ∃ δ > 0, ∃ K ≥ 0, ∀ p ∈ M, ∀ q ∈ M, ‖p - q‖ < δ →
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖σ s - σ t‖ ≤ K * ‖p - q‖ * |s - t|
  cont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ)
  hom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v
  c₀_pos : 0 < c₀
  bound₀ : ∀ p ∈ M, ∀ v : Cn n, c₀ * ‖v‖ ≤ H 0 p v ∧ H 0 p v ≤ C₀ * ‖v‖
  one_le_C : 1 ≤ C
  lam_pos : 0 < lam
  expand : ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ p ∈ M, ∀ v : Cn n,
      H s p v ≤ C * Real.exp (-lam * (t - s)) * H t p v

/-- The collar distance on `M × [0, ∞)`: the integrated distance of the collar gauge. -/
noncomputable abbrev collarDist (M : Set (Cn n)) (H : ℝ → Cn n → Cn n → ℝ) :
    Cn n × ℝ → Cn n × ℝ → ℝ :=
  integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H)

/-- The level distance `d_h`: the intrinsic distance of `M` for the gauge `H h`. -/
noncomputable def levelDist (M : Set (Cn n)) (H : ℝ → Cn n → Cn n → ℝ) (h : ℝ) :
    Cn n → Cn n → ℝ :=
  integratedDist M (H h)

/-- The bridge height `h_*(x, y)`: the supremum of the heights `h ≤ min (x.2, y.2)` at which the
base points of `x` and `y` are at level distance at most `B`. -/
noncomputable def bridgeHeight (M : Set (Cn n)) (H : ℝ → Cn n → Cn n → ℝ) (B : ℝ)
    (x y : Cn n × ℝ) : ℝ :=
  sSup {h : ℝ | 0 ≤ h ∧ h ≤ min x.2 y.2 ∧ levelDist M H h x.1 y.1 ≤ B}

end CConvexGromov.Standard.WzCollar
