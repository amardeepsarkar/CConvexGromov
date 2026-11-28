import CConvexGromov.Standard.Mkh.Twist
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

/-- Two nonzero real linear functionals such that `ℓ₂ ≤ 0` wherever `ℓ₁ < 0` are positive
multiples of one another. -/
lemma exists_pos_smul_of_neg_imp {E : Type*} [AddCommGroup E] [Module ℝ E] (ℓ₁ ℓ₂ : E →ₗ[ℝ] ℝ)
    (h1 : ℓ₁ ≠ 0) (h2 : ℓ₂ ≠ 0) (h : ∀ v, ℓ₁ v < 0 → ℓ₂ v ≤ 0) :
    ∃ c : ℝ, 0 < c ∧ ℓ₁ = c • ℓ₂ := by
  have hex : ∀ ℓ : E →ₗ[ℝ] ℝ, ℓ ≠ 0 → ∃ w, 0 < ℓ w := by
    intro ℓ hℓ
    obtain ⟨w, hw⟩ : ∃ w, ℓ w ≠ 0 := by
      by_contra hcon
      exact hℓ (LinearMap.ext fun w => by
        by_contra hw
        exact hcon ⟨w, hw⟩)
    rcases lt_or_gt_of_ne hw with hlt | hgt
    · exact ⟨-w, by rw [map_neg]; linarith⟩
    · exact ⟨w, hgt⟩
  obtain ⟨w₂, hw₂⟩ := hex ℓ₂ h2
  have hstrict : ∀ v, ℓ₁ v < 0 → ℓ₂ v < 0 := by
    intro v hv
    by_contra hnot
    have hnn : 0 ≤ ℓ₂ v := not_lt.1 hnot
    obtain ⟨ε, hε, hεlt⟩ : ∃ ε : ℝ, 0 < ε ∧ ℓ₁ v + ε * ℓ₁ w₂ < 0 := by
      rcases le_or_gt (ℓ₁ w₂) 0 with hle | hgt
      · exact ⟨1, one_pos, by linarith⟩
      · refine ⟨-ℓ₁ v / (2 * ℓ₁ w₂), div_pos (by linarith) (by linarith), ?_⟩
        have : -ℓ₁ v / (2 * ℓ₁ w₂) * ℓ₁ w₂ = -ℓ₁ v / 2 := by field_simp
        rw [this]; linarith
    have hcon := h (v + ε • w₂) (by rw [map_add, map_smul, smul_eq_mul]; exact hεlt)
    rw [map_add, map_smul, smul_eq_mul] at hcon
    nlinarith [mul_pos hε hw₂]
  obtain ⟨v₁, hv₁⟩ := hex ℓ₁ h1
  have hv₀ : ℓ₁ (-v₁) < 0 := by rw [map_neg]; linarith
  have hv₀2 : ℓ₂ (-v₁) < 0 := hstrict _ hv₀
  refine ⟨ℓ₁ (-v₁) / ℓ₂ (-v₁), div_pos_of_neg_of_neg hv₀ hv₀2, LinearMap.ext fun w => ?_⟩
  have h2w' : ℓ₂ (w - (ℓ₂ w / ℓ₂ (-v₁)) • (-v₁)) = 0 := by
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hv₀2.ne, sub_self]
  have h1w' : ℓ₁ (w - (ℓ₂ w / ℓ₂ (-v₁)) • (-v₁)) = ℓ₁ w - ℓ₁ (-v₁) / ℓ₂ (-v₁) * ℓ₂ w := by
    rw [map_sub, map_smul, smul_eq_mul]; ring
  have ha : ¬ ℓ₁ (w - (ℓ₂ w / ℓ₂ (-v₁)) • (-v₁)) < 0 := fun hlt => by
    have := hstrict _ hlt
    linarith
  have hb : ¬ ℓ₁ (-(w - (ℓ₂ w / ℓ₂ (-v₁)) • (-v₁))) < 0 := fun hlt => by
    have := hstrict _ hlt
    rw [map_neg] at this
    linarith
  rw [map_neg] at hb
  rw [LinearMap.smul_apply, smul_eq_mul]
  linarith [not_lt.1 ha, not_lt.1 hb]

/-- A local defining function vanishes at a boundary point of the open set `U`. -/
lemma apply_eq_zero_of_local_defining {n : ℕ} {U V : Set (Cn n)} (hU : IsOpen U) (hV : IsOpen V)
    {r : Cn n → ℝ} {x : Cn n} (hxV : x ∈ V) (hxU : x ∈ frontier U)
    (h : ∀ y ∈ V, y ∈ U ↔ r y < 0) (hc : ContinuousAt r x) : r x = 0 := by
  have hxnot : x ∉ U := by
    rw [hU.frontier_eq] at hxU
    exact hxU.2
  have h1 : 0 ≤ r x := not_lt.1 fun hlt => hxnot ((h x hxV).2 hlt)
  have h2 : r x ≤ 0 := by
    by_contra hpos
    have hpos' : 0 < r x := not_le.1 hpos
    have hev : ∀ᶠ y in 𝓝 x, 0 < r y := hc.eventually (lt_mem_nhds hpos')
    have hfreq : ∃ᶠ y in 𝓝 x, y ∈ U := mem_closure_iff_frequently.1 (frontier_subset_closure hxU)
    obtain ⟨y, hyU, hy, hyV⟩ := (hfreq.and_eventually (hev.and (hV.mem_nhds hxV))).exists
    have := (h y hyV).1 hyU
    linarith
  exact le_antisymm h2 h1

/-- `[lem:R-defining-local]` Two local defining functions of an open set `U` on an open set `V`
agree to first order at a boundary point `x ∈ V ∩ ∂U`: both vanish at `x`, and if both
differentials at `x` are nonzero, they are positive multiples of one another. -/
theorem lem_18_23_12 {n : ℕ} (U V : Set (Cn n)) (hU : IsOpen U) (hV : IsOpen V)
    (r₁ r₂ : Cn n → ℝ) (x : Cn n) (hxV : x ∈ V) (hxU : x ∈ frontier U)
    (h₁ : ∀ y ∈ V, y ∈ U ↔ r₁ y < 0) (h₂ : ∀ y ∈ V, y ∈ U ↔ r₂ y < 0)
    (hd₁ : DifferentiableAt ℝ r₁ x) (hd₂ : DifferentiableAt ℝ r₂ x) :
    r₁ x = 0 ∧ r₂ x = 0 ∧
      (fderiv ℝ r₁ x ≠ 0 → fderiv ℝ r₂ x ≠ 0 →
        ∃ c : ℝ, 0 < c ∧ fderiv ℝ r₁ x = c • fderiv ℝ r₂ x) := by
  have hz₁ : r₁ x = 0 := apply_eq_zero_of_local_defining hU hV hxV hxU h₁ hd₁.continuousAt
  have hz₂ : r₂ x = 0 := apply_eq_zero_of_local_defining hU hV hxV hxU h₂ hd₂.continuousAt
  refine ⟨hz₁, hz₂, fun hne₁ hne₂ => ?_⟩
  have key : ∀ v : Cn n, fderiv ℝ r₁ x v < 0 → fderiv ℝ r₂ x v ≤ 0 := by
    intro v hv
    have hg₁ : HasDerivAt (fun s : ℝ => r₁ (x + s • v)) (fderiv ℝ r₁ x v) 0 :=
      hd₁.hasFDerivAt.hasLineDerivAt v
    have hg₂ : HasDerivAt (fun s : ℝ => r₂ (x + s • v)) (fderiv ℝ r₂ x v) 0 :=
      hd₂.hasFDerivAt.hasLineDerivAt v
    have ht₁ := (hasDerivAt_iff_tendsto_slope.1 hg₁).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    have ht₂ := (hasDerivAt_iff_tendsto_slope.1 hg₂).mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    have hev₁ : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope (fun s : ℝ => r₁ (x + s • v)) 0 s < 0 :=
      ht₁.eventually (Iio_mem_nhds hv)
    have hcontV : ∀ᶠ s in 𝓝[>] (0 : ℝ), x + s • v ∈ V := by
      have hc : ContinuousAt (fun s : ℝ => x + s • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have : (fun s : ℝ => x + s • v) 0 ∈ V := by simpa using hxV
      exact (hc.eventually (hV.mem_nhds this)).filter_mono nhdsWithin_le_nhds
    have hev₂ : ∀ᶠ s in 𝓝[>] (0 : ℝ), slope (fun s : ℝ => r₂ (x + s • v)) 0 s ≤ 0 := by
      filter_upwards [hev₁, hcontV, self_mem_nhdsWithin] with s hs hsV hspos
      have hspos' : (0 : ℝ) < s := hspos
      simp only [slope, vsub_eq_sub, sub_zero, zero_smul, add_zero, smul_eq_mul, hz₁, hz₂] at hs ⊢
      have hr₁ : r₁ (x + s • v) < 0 := by
        by_contra hnn
        have := mul_nonneg (inv_nonneg.2 hspos'.le) (not_lt.1 hnn)
        linarith
      have hr₂ : r₂ (x + s • v) < 0 := (h₂ _ hsV).1 ((h₁ _ hsV).2 hr₁)
      exact (mul_neg_of_pos_of_neg (inv_pos.2 hspos') hr₂).le
    exact le_of_tendsto ht₂ hev₂
  obtain ⟨c, hc, hEq⟩ := exists_pos_smul_of_neg_imp
    (fderiv ℝ r₁ x : Cn n →ₗ[ℝ] ℝ) (fderiv ℝ r₂ x : Cn n →ₗ[ℝ] ℝ)
    (fun h0 => hne₁ (ContinuousLinearMap.ext fun w => by
      have := LinearMap.congr_fun h0 w
      simpa using this))
    (fun h0 => hne₂ (ContinuousLinearMap.ext fun w => by
      have := LinearMap.congr_fun h0 w
      simpa using this))
    (fun v hv => key v hv)
  refine ⟨c, hc, ContinuousLinearMap.ext fun w => ?_⟩
  have := LinearMap.congr_fun hEq w
  simpa using this

end CConvexGromov.Paper
