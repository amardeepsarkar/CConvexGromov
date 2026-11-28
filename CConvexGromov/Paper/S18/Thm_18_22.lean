import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Standard.HopfRinow
import CConvexGromov.Paper.S18.Lem_18_22_11
import CConvexGromov.Paper.S18.Lem_18_22_13
import CConvexGromov.Paper.S18.Lem_18_22_14
import CConvexGromov.Paper.S18.Lem_18_22_24
import CConvexGromov.Paper.S18.Lem_18_22_25

/-!
# Proof of `CConvexGromov.Cited.wangZimmer_expandingCollar`

Self-contained proof of `CConvexGromov.Cited.wangZimmer_expandingCollar`.
-/

namespace CConvexGromov.Paper

open CConvexGromov

/-- [cite:expanding-collar] Wang–Zimmer (2024, Thm. 1.1; blueprint Theorem
`cite:expanding-collar`): on `M × [0, ∞)` over a compact connected uniformly locally
Lipschitz path-connected `M ⊂ ℂⁿ`, a continuous homogeneous transverse gauge `H_t(p; v)` on
`[0, ∞) × M × ℂⁿ` that is comparable to `‖v‖` at `t = 0` and expands at an exponential rate
`H_s(p; v) ≤ C e^{-λ(t - s)} H_t(p; v)` (`0 ≤ s ≤ t`, `λ > 0`) induces a proper geodesic Gromov
hyperbolic distance `integratedDist (M ×ˢ Ici 0) (collarGauge H)`.
Used in Theorem 3.2 (`thm:hardy`) and Theorem 4.1 (`thm:planes`). -/
theorem thm_18_22 {n : ℕ} (M : Set (Cn n)) (hM : IsCompact M)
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
      (M ×ˢ Set.Ici (0 : ℝ)) := by
  obtain ⟨c₀, C₀, hc₀, _, hb⟩ := h0
  obtain ⟨C, hC, lam, hlam, hexp⟩ := hexp
  have hc : Standard.WzCollar.CollarHyp M H c₀ C₀ C lam :=
    ⟨hM, hMc, hM_lip, hcont, hhom, hc₀, hb, hC, hlam, hexp⟩
  have hmet := (lem_18_22_11 hc).1
  have hprop := lem_18_22_13 hc
  have hgeo : IsGeodesicFor (integratedDist (M ×ˢ Set.Ici (0 : ℝ)) (collarGauge H))
      (M ×ˢ Set.Ici (0 : ℝ)) :=
    Standard.hopfRinow _ _ hmet (lem_18_22_14 hc) hprop
  obtain ⟨δ, hδ, h4⟩ := lem_18_22_24 hc
  exact ⟨hprop, hgeo, lem_18_22_25 _ _ hgeo δ hδ h4⟩

end CConvexGromov.Paper
