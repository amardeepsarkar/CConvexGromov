import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Paper.S18.Thm_18_22

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov

/-- [cite:expanding-collar] Wang–Zimmer (2024, Thm. 1.1; blueprint Theorem
`cite:expanding-collar`): on `M × [0, ∞)` over a compact connected uniformly locally
Lipschitz path-connected `M ⊂ ℂⁿ`, a continuous homogeneous transverse gauge `H_t(p; v)` on
`[0, ∞) × M × ℂⁿ` that is comparable to `‖v‖` at `t = 0` and expands at an exponential rate
`H_s(p; v) ≤ C e^{-λ(t - s)} H_t(p; v)` (`0 ≤ s ≤ t`, `λ > 0`) induces a proper geodesic Gromov
hyperbolic distance `integratedDist (M ×ˢ Ici 0) (collarGauge H)`.
Used in Theorem 3.2 (`thm:hardy`) and Theorem 4.1 (`thm:planes`). -/
theorem wangZimmer_expandingCollar {n : ℕ} (M : Set (Cn n)) (hM : IsCompact M)
    (hMc : IsConnected M)
    (hM_lip : ∃ δ > 0, ∃ K ≥ 0, ∀ p ∈ M, ∀ q ∈ M, ‖p - q‖ < δ →
      ∃ σ : ℝ → Cn n, IsAdmissibleCurve M p q σ ∧
        ∀ s ∈ Set.Icc (0 : ℝ) 1, ∀ t ∈ Set.Icc (0 : ℝ) 1,
          ‖σ s - σ t‖ ≤ K * ‖p - q‖ * |s - t|)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (h0 : ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ p ∈ M, ∀ v : Cn n, c₀ * ‖v‖ ≤ H 0 p v ∧ H 0 p v ≤ C₀ * ‖v‖)
    (hexp : ∃ C ≥ 1, ∃ lam > 0, ∀ s t : ℝ, 0 ≤ s → s ≤ t → ∀ p ∈ M, ∀ v : Cn n,
      H s p v ≤ C * Real.exp (-lam * (t - s)) * H t p v) :
    IsProperFor (integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
      (M ×ˢ Set.Ici (0 : ℝ)) ∧
    IsGeodesicFor (integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
      (M ×ˢ Set.Ici (0 : ℝ)) ∧
    IsGromovHyperbolicFor (integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
      (M ×ˢ Set.Ici (0 : ℝ)) :=
  CConvexGromov.Paper.thm_18_22 M hM hMc hM_lip H hcont hhom h0 hexp

end CConvexGromov.Cited
