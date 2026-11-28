import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Paper.S18.Lem_18_20_1

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 18.20.2: frames at interior points of a boundary disc close to its edge
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped NNReal

/-- `[lem:R-disc-frame]` **Lemma 18.20.2.** Let `Ω ⋐ ℂⁿ` be a bounded `ℂ`-convex domain all of
whose boundary points carry a Lipschitz boundary chart with parameters `(r_chart, K)`, and let
`a + ζ • v ∈ ∂Ω` for all `‖ζ‖ < 1`, where `v ≠ 0`. Then for every `ρ > 0` there are an admissible
frame `(p, e, ℓ, w)` with parameters `(r_chart, K)` and `s > 0`, `r₁ > 0` such that
`s ≤ dirRadius Ω (p + r • e) w < ρ` for all `0 < r < r₁`. -/
theorem lem_18_20_2 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart)
    (hunif : ∀ p ∈ frontier Ω, ∃ e : Cn n, IsLipschitzBoundaryChart Ω p e r_chart K)
    (a v : Cn n) (hv : v ≠ 0) (hdisc : ∀ ζ : ℂ, ‖ζ‖ < 1 → a + ζ • v ∈ frontier Ω)
    (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (w : Cn n), IsAdmissibleFrame Ω r_chart K p e ℓ w ∧
      ∃ s r₁ : ℝ, 0 < s ∧ 0 < r₁ ∧ ∀ r : ℝ, 0 < r → r < r₁ →
        s ≤ dirRadius Ω (p + (r : ℂ) • e) w ∧ dirRadius Ω (p + (r : ℂ) • e) w < ρ := by
  have hΩo : IsOpen Ω := hc.isOpen
  have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvC : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hvpos.ne'
  -- the largest disc `D(0, T)` whose image lies in the boundary
  set S : Set ℝ := {t : ℝ | 0 < t ∧ ∀ ζ : ℂ, ‖ζ‖ < t → a + ζ • v ∈ frontier Ω} with hS
  have h1S : (1 : ℝ) ∈ S := ⟨one_pos, hdisc⟩
  obtain ⟨M, hM⟩ : ∃ M : ℝ, ∀ x ∈ frontier Ω, ‖x‖ ≤ M := by
    obtain ⟨M, hM⟩ := hb.subset_closedBall (0 : Cn n)
    refine ⟨M, fun x hx => ?_⟩
    have hxM : x ∈ Metric.closedBall (0 : Cn n) M :=
      closure_minimal hM Metric.isClosed_closedBall (frontier_subset_closure hx)
    simpa using hxM
  have hSbdd : BddAbove S := by
    refine ⟨2 * ((M + ‖a‖) / ‖v‖) + 1, ?_⟩
    rintro t ⟨ht, hball⟩
    by_contra hlt
    push Not at hlt
    have ht2 : (0 : ℝ) ≤ t / 2 := by linarith
    have hζ : ‖((t / 2 : ℝ) : ℂ)‖ < t := by
      rw [Complex.norm_real, Real.norm_of_nonneg ht2]
      linarith
    have hx := hM _ (hball _ hζ)
    have h3 : ‖((t / 2 : ℝ) : ℂ) • v‖ = (t / 2) * ‖v‖ := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht2]
    have h4 : ‖((t / 2 : ℝ) : ℂ) • v‖ ≤ ‖a + ((t / 2 : ℝ) : ℂ) • v‖ + ‖a‖ := by
      have h := norm_sub_le (a + ((t / 2 : ℝ) : ℂ) • v) a
      rwa [add_sub_cancel_left] at h
    have h5 : t / 2 ≤ (M + ‖a‖) / ‖v‖ := by
      rw [le_div_iff₀ hvpos]
      linarith
    linarith
  obtain ⟨T, hT_def⟩ : ∃ T : ℝ, T = sSup S := ⟨_, rfl⟩
  have hT1 : 1 ≤ T := by rw [hT_def]; exact le_csSup hSbdd h1S
  have hTdisc : ∀ ζ : ℂ, ‖ζ‖ < T → a + ζ • v ∈ frontier Ω := by
    intro ζ hζ
    rw [hT_def] at hζ
    obtain ⟨t, ht, hlt⟩ := exists_lt_of_lt_csSup ⟨1, h1S⟩ hζ
    exact ht.2 ζ hlt
  -- the scale `ε`
  obtain ⟨ε, hε_def⟩ : ∃ ε : ℝ, ε = min (1 / 2) (ρ / (4 * ‖v‖)) := ⟨_, rfl⟩
  have hε_pos : 0 < ε := by
    rw [hε_def]
    exact lt_min (by norm_num) (div_pos hρ (by positivity))
  have hε_half : ε ≤ 1 / 2 := by rw [hε_def]; exact min_le_left _ _
  have hεv_ρ : 2 * ε * ‖v‖ < ρ := by
    have h : ε ≤ ρ / (4 * ‖v‖) := by rw [hε_def]; exact min_le_right _ _
    have h' : ε * (4 * ‖v‖) ≤ ρ := (le_div_iff₀ (by positivity)).mp h
    linarith
  -- a point `ζ₁` outside, at distance `< ε` from the disc
  have hnot : T + ε ∉ S := fun h => by
    have h' := le_csSup hSbdd h
    rw [← hT_def] at h'
    linarith
  obtain ⟨ζ₁, hζ₁_lt, hζ₁_not⟩ : ∃ ζ₁ : ℂ, ‖ζ₁‖ < T + ε ∧ a + ζ₁ • v ∉ frontier Ω := by
    by_contra hcon
    push Not at hcon
    exact hnot ⟨by linarith, hcon⟩
  have hζ₁_ge : T ≤ ‖ζ₁‖ := by
    by_contra h
    push Not at h
    exact hζ₁_not (hTdisc ζ₁ h)
  have hζ₁_pos : 0 < ‖ζ₁‖ := by linarith
  obtain ⟨κ, hκ_def⟩ : ∃ κ : ℝ, κ = (T - ε) / ‖ζ₁‖ := ⟨_, rfl⟩
  have hκ_nonneg : 0 ≤ κ := by rw [hκ_def]; exact div_nonneg (by linarith) hζ₁_pos.le
  have hκ_mul : κ * ‖ζ₁‖ = T - ε := by rw [hκ_def]; exact div_mul_cancel₀ _ hζ₁_pos.ne'
  have hκ1 : κ ≤ 1 := by rw [hκ_def, div_le_one hζ₁_pos]; linarith
  obtain ⟨ζ₀, hζ₀_def⟩ : ∃ ζ₀ : ℂ, ζ₀ = (κ : ℂ) * ζ₁ := ⟨_, rfl⟩
  have hζ₀_norm : ‖ζ₀‖ = T - ε := by
    rw [hζ₀_def, norm_mul, Complex.norm_real, Real.norm_of_nonneg hκ_nonneg, hκ_mul]
  obtain ⟨d, hd_def⟩ : ∃ d : ℂ, d = ζ₁ - ζ₀ := ⟨_, rfl⟩
  have hd_norm : ‖d‖ < 2 * ε := by
    have hd' : d = ((1 - κ : ℝ) : ℂ) * ζ₁ := by
      rw [hd_def, hζ₀_def]
      push_cast
      ring
    have h1κ : (0 : ℝ) ≤ 1 - κ := by linarith
    rw [hd', norm_mul, Complex.norm_real, Real.norm_of_nonneg h1κ]
    have hexp : (1 - κ) * ‖ζ₁‖ = ‖ζ₁‖ - κ * ‖ζ₁‖ := by ring
    rw [hexp, hκ_mul]
    linarith
  -- the centre `p` of the frame
  obtain ⟨p, hp_def⟩ : ∃ p : Cn n, p = a + ζ₀ • v := ⟨_, rfl⟩
  have hp_disc : ∀ ζ : ℂ, ‖ζ‖ < ε → p + ζ • v ∈ frontier Ω := by
    intro ζ hζ
    have hpe : p + ζ • v = a + (ζ₀ + ζ) • v := by rw [hp_def, add_smul, add_assoc]
    rw [hpe]
    apply hTdisc
    calc ‖ζ₀ + ζ‖ ≤ ‖ζ₀‖ + ‖ζ‖ := norm_add_le _ _
      _ < T := by linarith
  have hp : p ∈ frontier Ω := by
    have h := hp_disc 0 (by rw [norm_zero]; exact hε_pos)
    rwa [zero_smul, add_zero] at h
  obtain ⟨e, hchart⟩ := hunif p hp
  have he : ‖e‖ = 1 := hchart.norm_e
  obtain ⟨ℓ, c, hsupp, hℓp⟩ := Cited.cconvex_hasComplexSupports Ω hb hc p hp
  subst hℓp
  have hℓv : ℓ v = 0 := lem_18_20_1 Ω r_chart K p e v ℓ hp hchart hsupp ε hε_pos hp_disc
  obtain ⟨w, hw_def⟩ : ∃ w : Cn n, w = ((‖v‖ : ℂ)⁻¹) • v := ⟨_, rfl⟩
  have hw_norm : ‖w‖ = 1 := by
    rw [hw_def, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hvpos.le,
      inv_mul_cancel₀ hvpos.ne']
  have hw_ne : w ≠ 0 := by
    intro h
    rw [h, norm_zero] at hw_norm
    exact zero_ne_one hw_norm
  have hℓw : ℓ w = 0 := by rw [hw_def, map_smul, hℓv, smul_zero]
  have hframe : IsAdmissibleFrame Ω r_chart K p e ℓ w := ⟨hp, hchart, hsupp, hw_norm, hℓw⟩
  -- the exterior point `x₁`
  obtain ⟨x₁, hx₁_def⟩ : ∃ x₁ : Cn n, x₁ = p + d • v := ⟨_, rfl⟩
  have hx₁_eq : x₁ = a + ζ₁ • v := by
    rw [hx₁_def, hp_def, hd_def, sub_smul]
    abel
  have hx₁_notfr : x₁ ∉ frontier Ω := by rw [hx₁_eq]; exact hζ₁_not
  have hx₁_notΩ : x₁ ∉ Ω := by
    intro hmem
    apply hsupp.2.1 _ hmem
    rw [hx₁_def, map_add, map_smul, hℓv, smul_zero, add_zero]
  have hx₁_notcl : x₁ ∉ closure Ω := by
    intro hcl
    apply hx₁_notfr
    rw [hΩo.frontier_eq]
    exact ⟨hcl, hx₁_notΩ⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl x₁ hx₁_notcl
  have hs_pos : 0 < min (ε * ‖v‖) (r_chart / 2) := lt_min (by positivity) (by positivity)
  refine ⟨p, e, ℓ, w, hframe, min (ε * ‖v‖) (r_chart / 2), min δ (r_chart / 2), hs_pos,
    lt_min hδ (by positivity), ?_⟩
  intro r hr hr_lt
  constructor
  · refine le_dirRadius_of_isBounded hb hw_ne hs_pos ?_
    intro ζ hζ
    rw [hw_norm, Complex.ofReal_one, div_one]
    have hζ1 : ‖ζ‖ < ε * ‖v‖ := hζ.trans_le (min_le_left _ _)
    have hζ2 : ‖ζ‖ < r_chart / 2 := hζ.trans_le (min_le_right _ _)
    have hζw : ζ • w = (ζ / (‖v‖ : ℂ)) • v := by rw [hw_def, smul_smul, div_eq_mul_inv]
    have hnorm : ‖ζ / (‖v‖ : ℂ)‖ < ε := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hvpos.le, div_lt_iff₀ hvpos]
      exact hζ1
    have hxfr : p + ζ • w ∈ frontier Ω := by rw [hζw]; exact hp_disc _ hnorm
    have hdist : dist (p + ζ • w) p = ‖ζ‖ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, hw_norm, mul_one]
    have hrec : IsLipschitzBoundaryChart Ω (p + ζ • w) e (r_chart / 2) K :=
      hchart.recenter (by positivity) (by rw [hdist]; linarith)
    have hmem : p + ζ • w + (r : ℂ) • e ∈ Ω :=
      (hrec.line_mem_iff hxfr (by
        rw [abs_of_pos hr]
        exact hr_lt.trans_le (min_le_right _ _))).mpr hr
    have hcomm : p + (r : ℂ) • e + ζ • w = p + ζ • w + (r : ℂ) • e := by abel
    rw [hcomm]
    exact hmem
  · have hnotmem : p + (r : ℂ) • e + ((d * (‖v‖ : ℂ)) / (‖w‖ : ℂ)) • w ∉ Ω := by
      have h1 : ((d * (‖v‖ : ℂ)) / (‖w‖ : ℂ)) • w = d • v := by
        rw [hw_norm, Complex.ofReal_one, div_one, hw_def, smul_smul, mul_assoc,
          mul_inv_cancel₀ hvC, mul_one]
      rw [h1]
      have h2 : p + (r : ℂ) • e + d • v = x₁ + (r : ℂ) • e := by rw [hx₁_def]; abel
      rw [h2]
      intro hmem
      have hin : x₁ + (r : ℂ) • e ∈ Metric.ball x₁ δ := by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg hr.le, he, mul_one]
        exact hr_lt.trans_le (min_le_left _ _)
      exact hball hin (subset_closure hmem)
    have hle : dirRadius Ω (p + (r : ℂ) • e) w ≤ ‖d‖ * ‖v‖ := by
      unfold dirRadius
      apply Real.sSup_le _ (by positivity)
      rintro t ⟨ht, hall⟩
      by_contra hlt
      push Not at hlt
      apply hnotmem
      apply hall
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hvpos.le]
      exact hlt
    calc dirRadius Ω (p + (r : ℂ) • e) w ≤ ‖d‖ * ‖v‖ := hle
      _ < 2 * ε * ‖v‖ := mul_lt_mul_of_pos_right hd_norm hvpos
      _ < ρ := hεv_ρ

end CConvexGromov.Paper
