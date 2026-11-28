import CConvexGromov.Foundations.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 3: Lemma 3.1 (Exponential growth from the Hardy inequality)

Formalizes `[lem:hardy-growth]` from Section 3.1 of A. D. Sarkar,
*ℂ-convexity, Gromov hyperbolicity, finite type, and subelliptic estimates*.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Set

private lemma lem_3_1_zero {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    {t : ℝ} (ht : 0 ≤ t) {p : Cn n} (hp : p ∈ M) :
    H t p 0 = 0 := by
  simpa using hhom t ht p hp 0 0

private lemma lem_3_1_unit_mem_sphere {n : ℕ} {v : Cn n} (hv : v ≠ 0) :
    ((‖v‖⁻¹ : ℝ) : ℂ) • v ∈ Metric.sphere (0 : Cn n) 1 := by
  rw [Metric.mem_sphere, dist_zero_right, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg v)),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

private lemma lem_3_1_hom_norm {n : ℕ} {M : Set (Cn n)} {H : ℝ → Cn n → Cn n → ℝ}
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    {t : ℝ} (ht : 0 ≤ t) {p : Cn n} (hp : p ∈ M) {v : Cn n} (hv : v ≠ 0) :
    H t p v = ‖v‖ * H t p (((‖v‖⁻¹ : ℝ) : ℂ) • v) := by
  have hv_ne : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hv_eq : ((‖v‖ : ℂ) • (((‖v‖⁻¹ : ℝ) : ℂ) • v)) = v := by
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hv_ne, Complex.ofReal_one, one_smul]
  conv_lhs => rw [← hv_eq]
  rw [hhom t ht p hp ‖v‖ (((‖v‖⁻¹ : ℝ) : ℂ) • v), abs_of_nonneg (norm_nonneg v)]

private lemma lem_3_1_ode {f : ℝ → ℝ} (hf_cont : ContinuousOn f (Set.Ici (0 : ℝ)))
    {A : ℝ} (hA : 0 < A)
    (hhardy : ∀ t : ℝ, 0 ≤ t → (∫ s in (0 : ℝ)..t, f s) ≤ A * f t)
    {t : ℝ} (ht : 1 ≤ t) :
    Real.exp (-1 / A) * (∫ s in (0 : ℝ)..1, f s) * Real.exp (t / A) ≤ A * f t := by
  let g : ℝ → ℝ := fun s => f (max s 0)
  have hg_cont : Continuous g :=
    hf_cont.comp_continuous (continuous_id.max continuous_const) (fun s => le_max_right s 0)
  have hg_eq : ∀ s : ℝ, 0 ≤ s → g s = f s := fun s hs => by
    simp only [g, max_eq_left hs]
  have hG_eq : ∀ x : ℝ, 0 ≤ x → (∫ s in (0 : ℝ)..x, g s) = ∫ s in (0 : ℝ)..x, f s := by
    intro x hx
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hx] at hs
    exact hg_eq s hs.1
  let G : ℝ → ℝ := fun x => ∫ s in (0 : ℝ)..x, g s
  let φ : ℝ → ℝ := fun x => Real.exp (-x / A) * G x
  let φ' : ℝ → ℝ := fun x => Real.exp (-x / A) * (-1 / A) * G x + Real.exp (-x / A) * g x
  have hφ_deriv : ∀ x : ℝ, HasDerivAt φ (φ' x) x := by
    intro x
    have h1 : HasDerivAt (fun y : ℝ => -y / A) (-1 / A) x := (hasDerivAt_neg' x).div_const A
    exact h1.exp.mul (hg_cont.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hφ_diff : Differentiable ℝ φ := fun x => (hφ_deriv x).differentiableAt
  have hφ_mono : MonotoneOn φ (Set.Ici (0 : ℝ)) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0) hφ_diff.continuous.continuousOn
      (fun x _ => (hφ_deriv x).hasDerivWithinAt) ?_
    intro x hx
    have hx0 : (0 : ℝ) ≤ x := interior_subset hx
    have h_hardy_x : G x ≤ A * g x := by
      dsimp only [G]
      rw [hG_eq x hx0, hg_eq x hx0]
      exact hhardy x hx0
    have h_diff_nonneg : 0 ≤ g x - G x / A := by
      rw [sub_nonneg, div_le_iff₀ hA]
      linarith
    have h_eq : φ' x = Real.exp (-x / A) * (g x - G x / A) := by ring
    rw [h_eq]
    exact mul_nonneg (Real.exp_nonneg _) h_diff_nonneg
  have ht0 : (0 : ℝ) ≤ t := by linarith
  have h1_le_t : φ 1 ≤ φ t := hφ_mono (Set.mem_Ici.mpr zero_le_one) (Set.mem_Ici.mpr ht0) ht
  have hmul : Real.exp (t / A) * φ 1 ≤ Real.exp (t / A) * φ t :=
    mul_le_mul_of_nonneg_left h1_le_t (Real.exp_nonneg _)
  have hrhs : Real.exp (t / A) * φ t = ∫ s in (0 : ℝ)..t, f s := by
    calc Real.exp (t / A) * (Real.exp (-t / A) * G t)
        = (Real.exp (t / A) * Real.exp (-t / A)) * G t := by ring
      _ = Real.exp (t / A + -t / A) * G t := by rw [← Real.exp_add]
      _ = G t := by
          have hzero : t / A + -t / A = 0 := by ring
          rw [hzero, Real.exp_zero, one_mul]
      _ = ∫ s in (0 : ℝ)..t, f s := hG_eq t ht0
  have hlhs : Real.exp (t / A) * φ 1 =
      Real.exp (-1 / A) * (∫ s in (0 : ℝ)..1, f s) * Real.exp (t / A) := by
    simp only [φ, G, hG_eq 1 zero_le_one]
    ring
  rw [hlhs, hrhs] at hmul
  exact hmul.trans (hhardy t ht0)

/-- Exponential depth-growth half of `[lem:hardy-growth]` (**Lemma 3.1**): under the Hardy
inequality `∫₀ᵗ H_s(p; v) ds ≤ A H_t(p; v)` on a compact set `M ⊂ ℂⁿ`, there exists `b > 0`
such that `b * exp(t / A) * ‖v‖ ≤ H_t(p; v)` for all `t ≥ 0`, `p ∈ M`, and `v ∈ ℂⁿ`. -/
lemma lem_3_1_growth {n : ℕ} (M : Set (Cn n)) (hM : IsCompact M)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    (A : ℝ) (hA : 0 < A)
    (hhardy : ∀ p ∈ M, ∀ v : Cn n, ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v) :
    ∃ b : ℝ, 0 < b ∧
      ∀ t : ℝ, 0 ≤ t → ∀ p ∈ M, ∀ v : Cn n,
        b * Real.exp (t / A) * ‖v‖ ≤ H t p v := by
  let S : Set (Cn n) := Metric.sphere (0 : Cn n) 1
  by_cases hMS : (M ×ˢ S).Nonempty
  · let K : Set (ℝ × Cn n × Cn n) := Set.Icc (0 : ℝ) 1 ×ˢ M ×ˢ S
    have hK_comp : IsCompact K := isCompact_Icc.prod (hM.prod (isCompact_sphere 0 1))
    have hK_ne : K.Nonempty := (Set.nonempty_Icc.mpr zero_le_one).prod hMS
    have hK_sub : K ⊆ Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ := fun x hx =>
      ⟨hx.1.1, hx.2.1, trivial⟩
    obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := hK_comp.exists_isMinOn hK_ne (hcont.mono hK_sub)
    let b₀ : ℝ := H x₀.1 x₀.2.1 x₀.2.2
    have hx₀_v_ne : x₀.2.2 ≠ 0 := by
      intro h0
      have hs : x₀.2.2 ∈ S := hx₀_mem.2.2
      rw [h0, Metric.mem_sphere, dist_self] at hs
      norm_num at hs
    have hb₀_pos : 0 < b₀ := hpos x₀.1 hx₀_mem.1.1 x₀.2.1 hx₀_mem.2.1 x₀.2.2 hx₀_v_ne
    let c₁ : ℝ := b₀ * Real.exp (-1 / A)
    let b : ℝ := min c₁ (c₁ / A)
    have hc₁_pos : 0 < c₁ := mul_pos hb₀_pos (Real.exp_pos _)
    have hb_pos : 0 < b := lt_min hc₁_pos (div_pos hc₁_pos hA)
    refine ⟨b, hb_pos, fun t ht p hp v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      rw [norm_zero, mul_zero, lem_3_1_zero hhom ht hp]
    · let u : Cn n := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hu_mem : u ∈ S := lem_3_1_unit_mem_sphere hv
      have hb₀_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, b₀ ≤ H s p u := fun s hs =>
        isMinOn_iff.mp hx₀_min (s, p, u) ⟨hs, hp, hu_mem⟩
      have h_unit : b * Real.exp (t / A) ≤ H t p u := by
        rcases le_total t 1 with ht1 | ht1
        · have hexp_le : Real.exp (-1 / A) * Real.exp (t / A) ≤ 1 := by
            rw [← Real.exp_add]
            have hexp_le0 : Real.exp (-1 / A + t / A) ≤ Real.exp 0 := by
              rw [Real.exp_le_exp, ← add_div]
              exact div_nonpos_of_nonpos_of_nonneg (by linarith) hA.le
            simpa only [Real.exp_zero] using hexp_le0
          calc b * Real.exp (t / A)
              ≤ c₁ * Real.exp (t / A) :=
                mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.exp_nonneg _)
            _ = b₀ * (Real.exp (-1 / A) * Real.exp (t / A)) := by ring
            _ ≤ b₀ * 1 := mul_le_mul_of_nonneg_left hexp_le hb₀_pos.le
            _ = b₀ := mul_one b₀
            _ ≤ H t p u := hb₀_le t ⟨ht, ht1⟩
        · have hf_cont : ContinuousOn (fun s : ℝ => H s p u) (Set.Ici 0) :=
            hcont.comp (continuous_id.prodMk (continuous_const (y := (p, u)))).continuousOn
              (fun s hs => ⟨hs, hp, trivial⟩)
          have hf_int : IntervalIntegrable (fun s : ℝ => H s p u) volume 0 1 :=
            (hf_cont.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc zero_le_one
          have hI1 : b₀ ≤ ∫ s in (0 : ℝ)..1, H s p u := by
            have hmono := intervalIntegral.integral_mono_on zero_le_one
              intervalIntegrable_const hf_int hb₀_le
            simpa using hmono
          have hode := lem_3_1_ode hf_cont hA (hhardy p hp u) ht1
          have h_step : c₁ * Real.exp (t / A) ≤ A * H t p u := by
            calc c₁ * Real.exp (t / A)
                = Real.exp (-1 / A) * b₀ * Real.exp (t / A) := by ring
              _ ≤ Real.exp (-1 / A) * (∫ s in (0 : ℝ)..1, H s p u) * Real.exp (t / A) :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hI1 (Real.exp_nonneg _)) (Real.exp_nonneg _)
              _ ≤ A * H t p u := hode
          have h_div : (c₁ / A) * Real.exp (t / A) ≤ H t p u := by
            rw [div_mul_eq_mul_div, div_le_iff₀ hA]
            linarith
          calc b * Real.exp (t / A)
              ≤ (c₁ / A) * Real.exp (t / A) :=
                mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.exp_nonneg _)
            _ ≤ H t p u := h_div
      rw [lem_3_1_hom_norm hhom ht hp hv]
      calc b * Real.exp (t / A) * ‖v‖
          = ‖v‖ * (b * Real.exp (t / A)) := by ring
        _ ≤ ‖v‖ * H t p u := mul_le_mul_of_nonneg_left h_unit (norm_nonneg v)
  · refine ⟨1, zero_lt_one, fun t ht p hp v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      rw [norm_zero, mul_zero, lem_3_1_zero hhom ht hp]
    · exact False.elim (hMS ⟨(p, ((‖v‖⁻¹ : ℝ) : ℂ) • v), hp, lem_3_1_unit_mem_sphere hv⟩)

/-- Initial-level comparison half of `[lem:hardy-growth]` (**Lemma 3.1**): under the Hardy
inequality `∫₀ᵗ H_s(p; v) ds ≤ A H_t(p; v)` on a compact set `M ⊂ ℂⁿ`, there exists `B ≥ 1`
such that `H_0(p; v) ≤ B * H_t(p; v)` for all `t ≥ 0`, `p ∈ M`, and `v ∈ ℂⁿ`. -/
lemma lem_3_1_initial {n : ℕ} (M : Set (Cn n)) (hM : IsCompact M)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    (A : ℝ) (hA : 0 < A)
    (hhardy : ∀ p ∈ M, ∀ v : Cn n, ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ t : ℝ, 0 ≤ t → ∀ p ∈ M, ∀ v : Cn n,
        H 0 p v ≤ B * H t p v := by
  obtain ⟨b, hb_pos, h_growth⟩ := lem_3_1_growth M hM H hcont hhom hpos A hA hhardy
  let S : Set (Cn n) := Metric.sphere (0 : Cn n) 1
  let K₀ : Set (Cn n × Cn n) := M ×ˢ S
  by_cases hK₀ : K₀.Nonempty
  · have hK₀_comp : IsCompact K₀ := hM.prod (isCompact_sphere 0 1)
    have hf₀_cont : ContinuousOn (fun y : Cn n × Cn n => H 0 y.1 y.2) K₀ :=
      hcont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun y hy => ⟨Set.mem_Ici.mpr (le_refl (0 : ℝ)), hy.1, trivial⟩)
    obtain ⟨y₀, _, hy₀_max⟩ := hK₀_comp.exists_isMaxOn hK₀ hf₀_cont
    let M₀ : ℝ := H 0 y₀.1 y₀.2
    let B : ℝ := max 1 (M₀ / b)
    have hB_ge : 1 ≤ B := le_max_left 1 (M₀ / b)
    have hB_nonneg : 0 ≤ B := le_trans zero_le_one hB_ge
    have hM₀_le : M₀ ≤ B * b := (div_le_iff₀ hb_pos).mp (le_max_right 1 (M₀ / b))
    refine ⟨B, hB_ge, fun t ht p hp v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      rw [lem_3_1_zero hhom le_rfl hp, lem_3_1_zero hhom ht hp, mul_zero]
    · let u : Cn n := ((‖v‖⁻¹ : ℝ) : ℂ) • v
      have hu_mem : (p, u) ∈ K₀ := ⟨hp, lem_3_1_unit_mem_sphere hv⟩
      have h0_le_M₀ : H 0 p u ≤ M₀ := isMaxOn_iff.mp hy₀_max (p, u) hu_mem
      have hexp_ge : 1 ≤ Real.exp (t / A) := by
        rw [← Real.exp_zero, Real.exp_le_exp]
        exact div_nonneg ht hA.le
      have hb_norm_le : b * ‖v‖ ≤ H t p v := by
        calc b * ‖v‖
            = b * 1 * ‖v‖ := by ring
          _ ≤ b * Real.exp (t / A) * ‖v‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_ge hb_pos.le) (norm_nonneg v)
          _ ≤ H t p v := h_growth t ht p hp v
      rw [lem_3_1_hom_norm hhom le_rfl hp hv]
      calc ‖v‖ * H 0 p u
          ≤ ‖v‖ * M₀ := mul_le_mul_of_nonneg_left h0_le_M₀ (norm_nonneg v)
        _ ≤ ‖v‖ * (B * b) := mul_le_mul_of_nonneg_left hM₀_le (norm_nonneg v)
        _ = B * (b * ‖v‖) := by ring
        _ ≤ B * H t p v := mul_le_mul_of_nonneg_left hb_norm_le hB_nonneg
  · refine ⟨1, le_rfl, fun t ht p hp v => ?_⟩
    by_cases hv : v = 0
    · subst hv
      rw [lem_3_1_zero hhom le_rfl hp, lem_3_1_zero hhom ht hp, mul_zero]
    · exact False.elim (hK₀ ⟨(p, ((‖v‖⁻¹ : ℝ) : ℂ) • v), hp, lem_3_1_unit_mem_sphere hv⟩)

/-- [lem:hardy-growth] **Lemma 3.1** (Exponential growth from the Hardy inequality). Let
`M ⊂ ℂⁿ` be compact, and suppose that `H : ℝ → Cn n → Cn n → ℝ` is continuous on
`[0, ∞) × M × ℂⁿ`, positive away from `v = 0`, real-homogeneous on `[0, ∞) × M × ℂⁿ`,
and satisfies the Hardy inequality `∫₀ᵗ H_s(p; v) ds ≤ A * H_t(p; v)` for all `p ∈ M`,
`v ∈ ℂⁿ`, and `t ≥ 0`, for some `A > 0`. Then there exist `b > 0` and `B ≥ 1` (chosen uniformly
in `t, p, v`) such that `b * exp(t / A) * ‖v‖ ≤ H_t(p; v)` and `H_0(p; v) ≤ B * H_t(p; v)` for
all `t ≥ 0`, `p ∈ M`, and `v ∈ ℂⁿ`. -/
theorem lem_3_1 {n : ℕ} (M : Set (Cn n)) (hM : IsCompact M)
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ M ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ M, ∀ (a : ℝ) (v : Cn n), H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ M, ∀ v : Cn n, v ≠ 0 → 0 < H t p v)
    (A : ℝ) (hA : 0 < A)
    (hhardy : ∀ p ∈ M, ∀ v : Cn n, ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v) :
    ∃ b B : ℝ, 0 < b ∧ 1 ≤ B ∧
      ∀ t : ℝ, 0 ≤ t → ∀ p ∈ M, ∀ v : Cn n,
        b * Real.exp (t / A) * ‖v‖ ≤ H t p v ∧ H 0 p v ≤ B * H t p v := by
  obtain ⟨b, hb, h_growth⟩ := lem_3_1_growth M hM H hcont hhom hpos A hA hhardy
  obtain ⟨B, hB, h_init⟩ := lem_3_1_initial M hM H hcont hhom hpos A hA hhardy
  exact ⟨b, B, hb, hB, fun t ht p hp v => ⟨h_growth t ht p hp v, h_init t ht p hp v⟩⟩

end CConvexGromov.Paper
