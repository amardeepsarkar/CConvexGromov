import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Paper.S18.Lem_18_28_1
import CConvexGromov.Paper.S18.Lem_18_28_2

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- Real inequality of node 18.28.8 (the paraboloid condition along the disc): if `ξ² + η² < R²`,
and `R W²/2 ≤ ε`, then `|η| W < R + ε + ξ`. -/
theorem lem_18_28_8_aux_height {R ε W ξ η : ℝ} (hR : 0 < R)
    (hRW : R * W ^ 2 / 2 ≤ ε) (hζ : ξ ^ 2 + η ^ 2 < R ^ 2) :
    |η| * W < R + ε + ξ := by
  -- `2R(R + ξ) - η² > (R + ξ)² ≥ 0`, so `R + ξ > η²/(2R)`; and `η²/(2R) + R W²/2 ≥ |η| W`.
  have h1 : η ^ 2 < 2 * R * (R + ξ) := by nlinarith [sq_nonneg (R + ξ)]
  have h2 : 2 * R * (|η| * W) ≤ η ^ 2 + R * (R * W ^ 2) := by
    have := sq_nonneg (|η| - R * W)
    have h3 : |η| ^ 2 = η ^ 2 := sq_abs η
    nlinarith
  nlinarith

/-- Final algebra of node 18.28.8: with `R θ = s`, `2ε = s θ`, `0 < θ ≤ 1/4`,
`R / (R² - (s - R - ε)²) ≤ (1 + 2θ)/(2s)`. -/
theorem lem_18_28_8_aux_algebra {s θ R ε : ℝ} (hs : 0 < s) (hθ : 0 < θ) (hθ' : θ ≤ 1 / 4)
    (hR : R * θ = s) (hε : 2 * ε = s * θ) :
    R / (R ^ 2 - (s - R - ε) ^ 2) ≤ (1 + 2 * θ) / (2 * s) := by
  have hRpos : 0 < R := by
    by_contra h
    nlinarith [not_lt.mp h]
  subst hR
  have hε' : ε = R * θ ^ 2 / 2 := by linarith
  subst hε'
  have hD : R ^ 2 - (R * θ - R - R * θ ^ 2 / 2) ^ 2 =
      R ^ 2 * (θ * (2 - 2 * θ + θ ^ 2 - θ ^ 3 / 4)) := by ring
  have hp : 0 < θ * (2 - 2 * θ + θ ^ 2 - θ ^ 3 / 4) := by
    apply mul_pos hθ
    nlinarith
  have hDpos : 0 < R ^ 2 - (R * θ - R - R * θ ^ 2 / 2) ^ 2 := by
    rw [hD]; positivity
  rw [div_le_div_iff₀ hDpos (by positivity), hD]
  have key : 2 * θ ≤ (1 + 2 * θ) * (θ * (2 - 2 * θ + θ ^ 2 - θ ^ 3 / 4)) := by
    have : 0 ≤ θ ^ 2 * (2 - 3 * θ + 7 / 4 * θ ^ 2 - θ ^ 3 / 2) := by
      apply mul_nonneg (sq_nonneg θ)
      nlinarith
    nlinarith
  have hR2 : 0 < R ^ 2 := by positivity
  nlinarith [mul_le_mul_of_nonneg_left key hR2.le]

/-- The disc of node 18.28.8 lies in the Dini paraboloid: for `‖e‖ = 1`, `‖ζ‖ < R`, the point
`q + (R + ε) e + ζ e` is `q + (R + ε + Re ζ) e + τ` with `τ = (i Im ζ) e ⟂ e`. -/
theorem lem_18_28_8_aux_mem {n : ℕ} {w : ℝ → ℝ} {q e : Cn n} (he : ‖e‖ = 1) {r₂ R ε W : ℝ}
    (hR : 0 < R) (hRW : R * W ^ 2 / 2 ≤ ε)
    (hwt : ∀ t : ℝ, 0 ≤ t → t ≤ R → wTilde w t ≤ W) (hr₂ : 2 * R + ε ≤ r₂)
    {ζ : ℂ} (hζ : ‖ζ‖ < R) :
    q + (R + ε) • e + ζ • e ∈ diniParaboloid w q e r₂ := by
  set ξ := ζ.re with hξ
  set η := ζ.im with hη
  have hsq : ξ ^ 2 + η ^ 2 = ‖ζ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hξR : ξ < R := lt_of_le_of_lt (Complex.re_le_norm ζ) hζ
  have hηR : |η| < R := lt_of_le_of_lt (Complex.abs_im_le_norm ζ) hζ
  have hζ2 : ξ ^ 2 + η ^ 2 < R ^ 2 := by
    rw [hsq]; exact pow_lt_pow_left₀ hζ (norm_nonneg _) two_ne_zero
  have hτ : ‖((η : ℂ) * Complex.I) • e‖ = |η| := by
    rw [norm_smul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, he]; ring
  refine ⟨R + ε + ξ, ((η : ℂ) * Complex.I) • e, ?_, ?_, ?_, ?_, ?_⟩
  · change (inner ℂ (((η : ℂ) * Complex.I) • e) e).re = 0
    rw [inner_smul_left, inner_self_eq_norm_sq_to_K, he]
    simp
  · have : 0 ≤ R * W ^ 2 / 2 := by positivity
    rw [hτ]; linarith
  · rw [hτ]
    calc |η| * wTilde w |η| ≤ |η| * W :=
          mul_le_mul_of_nonneg_left (hwt _ (abs_nonneg _) hηR.le) (abs_nonneg _)
      _ < R + ε + ξ := lem_18_28_8_aux_height hR hRW hζ2
  · have : 0 ≤ R * W ^ 2 / 2 := by positivity
    linarith
  · have hζe : ζ = (ξ : ℂ) + (η : ℂ) * Complex.I := (Complex.re_add_im ζ).symm
    conv_lhs => rw [hζe]
    simp only [add_smul, Complex.coe_smul]
    abel

/-- `[lem:N-kappa-normal]` (18.28.8) The metric in the normal direction: in the setting of node
18.28.6 there is `s₁ ∈ (0, r₂/2]` with `3√s₁ < r₂` and `θ(s₁) ≤ 1/4` such that
`κ_Ω(q + s n; n) ≤ (1 + 2θ(s))/(2s)` for `q ∈ ∂Ω ∩ B(p, r₁/2)`, `n = -ν(q)`, `0 < s ≤ s₁`. -/
theorem lem_18_28_8 {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} (C : DiniChart Ω p) (hΩ : IsOpen Ω)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁' : r₁ ≤ 1 / 10)
    (hsub : Metric.ball p (5 * r₁) ⊆ C.V ∩ Metric.ball p C.r)
    {r₂ : ℝ} (hr₂ : 0 < r₂) (hr₂' : r₂ ≤ r₁ / 8) (hw : C.w (4 * r₂) < 1 / 4)
    (hG : ∀ q ∈ frontier Ω ∩ Metric.ball p (r₁ / 2),
      diniParaboloid C.w q (-unitNormal C.ρ q) r₂ ⊆ Ω) :
    ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ ≤ r₂ / 2 ∧ 3 * Real.sqrt s₁ < r₂ ∧ theta C.w s₁ ≤ 1 / 4 ∧
      ∀ q ∈ frontier Ω ∩ Metric.ball p (r₁ / 2), ∀ s : ℝ, 0 < s → s ≤ s₁ →
        kobayashiRoyden Ω (q + s • (-unitNormal C.ρ q)) (-unitNormal C.ρ q) ≤
          (1 + 2 * theta C.w s) / (2 * s) := by
  obtain ⟨-, -, -, hlim, -⟩ := lem_18_28_1 C.w C.w_zero C.w_mono C.w_integrable
  -- choice of `s₁`
  have hev : ∀ᶠ s in 𝓝[>] (0 : ℝ),
      0 < s ∧ s ≤ r₂ / 2 ∧ 3 * Real.sqrt s < r₂ ∧ theta C.w s ≤ 1 / 4 := by
    have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 0 < s := self_mem_nhdsWithin
    have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ≤ r₂ / 2 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (by linarith))
    have h3 : ∀ᶠ s in 𝓝[>] (0 : ℝ), 3 * Real.sqrt s < r₂ := by
      have ht : Tendsto (fun s : ℝ => 3 * Real.sqrt s) (𝓝[>] 0) (𝓝 0) := by
        have := ((Real.continuous_sqrt.tendsto 0).const_mul 3)
        rw [Real.sqrt_zero, mul_zero] at this
        exact this.mono_left nhdsWithin_le_nhds
      exact ht.eventually_lt_const hr₂
    have h4 : ∀ᶠ s in 𝓝[>] (0 : ℝ), theta C.w s ≤ 1 / 4 :=
      (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).mono fun _ h => h.le
    exact h1.and (h2.and (h3.and h4))
  obtain ⟨s₁, hs₁, hs₁r, hs₁q, hθ₁⟩ := hev.exists
  refine ⟨s₁, hs₁, hs₁r, hs₁q, hθ₁, ?_⟩
  intro q hq s hs hss₁
  -- the inward unit normal
  set e : Cn n := -unitNormal C.ρ q with he_def
  have hqr : q ∈ Metric.ball p C.r :=
    (hsub (Metric.ball_subset_ball (by linarith) hq.2)).2
  have he : ‖e‖ = 1 := by
    rw [he_def, norm_neg]; exact norm_unitNormal (C.grad_ne q ⟨hq.1, hqr⟩)
  -- the numbers `θ`, `R`, `ε`
  have hsq_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
  have hsq_le : Real.sqrt s ≤ Real.sqrt s₁ := Real.sqrt_le_sqrt hss₁
  have hsq₁ : Real.sqrt s₁ < r₂ / 3 := by linarith
  have hr₂small : r₂ ≤ 1 / 80 := by linarith
  have hsle1 : s ≤ 1 := by linarith
  have hss : s ≤ Real.sqrt s := by
    have h := Real.mul_self_sqrt hs.le
    have hsq1 : Real.sqrt s ≤ 1 := by linarith
    nlinarith
  set θ := theta C.w s with hθ_def
  have hθs : Real.sqrt s ≤ θ := le_max_right _ _
  have hθw : wTilde C.w (Real.sqrt s) ≤ θ := le_max_left _ _
  have hθpos : 0 < θ := lt_of_lt_of_le hsq_pos hθs
  have hθ14 : θ ≤ 1 / 4 := by
    refine le_trans ?_ hθ₁
    apply max_le_max _ hsq_le
    unfold wTilde
    have := C.w_mono ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith : 4 * Real.sqrt s ≤ 4 * Real.sqrt s₁)
    linarith
  set R : ℝ := s / θ with hR_def
  set ε : ℝ := s * θ / 2 with hε_def
  have hRθ : R * θ = s := div_mul_cancel₀ s hθpos.ne'
  have hRpos : 0 < R := div_pos hs hθpos
  have hRsq : R ≤ Real.sqrt s := by
    rw [hR_def, div_le_iff₀ hθpos]
    nlinarith [Real.mul_self_sqrt hs.le]
  set W : ℝ := wTilde C.w R with hW_def
  have hW0 : 0 ≤ W := by
    have := C.w_nonneg (t := 4 * R) ⟨by positivity, by linarith⟩
    rw [hW_def, wTilde]; linarith
  have hwt : ∀ t : ℝ, 0 ≤ t → t ≤ R → wTilde C.w t ≤ W := by
    intro t ht0 htR
    have := C.w_mono ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith : 4 * t ≤ 4 * R)
    rw [hW_def, wTilde, wTilde]; linarith
  have hWθ : W ≤ θ := by
    refine le_trans ?_ hθw
    have := C.w_mono ⟨by positivity, by linarith⟩ ⟨by positivity, by linarith⟩
      (by linarith : 4 * R ≤ 4 * Real.sqrt s)
    rw [hW_def, wTilde, wTilde]; linarith
  have hRW : R * W ^ 2 / 2 ≤ ε := by
    have h1 : W ^ 2 ≤ θ ^ 2 := pow_le_pow_left₀ hW0 hWθ 2
    have h2 : R * W ^ 2 ≤ R * θ ^ 2 := mul_le_mul_of_nonneg_left h1 hRpos.le
    have h3 : R * θ ^ 2 = s * θ := by rw [← hRθ]; ring
    rw [hε_def]; linarith
  have hr₂R : 2 * R + ε ≤ r₂ := by
    have : ε ≤ Real.sqrt s := by
      rw [hε_def]; nlinarith [mul_le_mul_of_nonneg_left hθ14 hs.le]
    linarith
  -- the disc `{q + (R + ε + ζ) e : |ζ| < R}` lies in `Ω`
  have hdisc : ∀ ζ : ℂ, ‖ζ‖ < R → q + (R + ε) • e + ζ • e ∈ Ω := fun ζ hζ =>
    hG q hq (lem_18_28_8_aux_mem he hRpos hRW hwt hr₂R hζ)
  -- node 2 at `λ = s - R - ε`
  have hεs : ε < s := by rw [hε_def]; nlinarith
  have hsR : s ≤ R := by
    rw [hR_def, le_div_iff₀ hθpos]; nlinarith
  have hε0 : 0 ≤ ε := by rw [hε_def]; positivity
  have hlam_norm : ‖((s - R - ε : ℝ) : ℂ)‖ = R + ε - s := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]; ring
  have hlam : ‖((s - R - ε : ℝ) : ℂ)‖ < R := by rw [hlam_norm]; linarith
  have key := lem_18_28_2 he hRpos hdisc hlam
  have hpt : q + (R + ε) • e + ((s - R - ε : ℝ) : ℂ) • e = q + s • e := by
    rw [Complex.coe_smul, add_assoc, ← add_smul]
    congr 2
    ring
  rw [hpt, Complex.norm_real, Real.norm_eq_abs, sq_abs] at key
  refine le_trans key ?_
  exact lem_18_28_8_aux_algebra hs hθpos hθ14 hRθ (by rw [hε_def]; ring)

end CConvexGromov.Paper
