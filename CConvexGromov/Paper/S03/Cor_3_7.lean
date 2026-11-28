import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Paper.S03.Lem_3_1
import CConvexGromov.Paper.S03.Thm_3_2
import CConvexGromov.Paper.S03.Lem_3_3
import CConvexGromov.Paper.S03.Lem_3_4
import CConvexGromov.Paper.S03.Thm_3_5

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 3: Corollary 3.7 (Gromov hyperbolicity and finite type from Kobayashi Hardy splitting)

Formalizes `[cor:kobayashi-hardy]` from Section 3.2 of A. D. Sarkar,
*ℂ-convexity, Gromov hyperbolicity, finite type, and subelliptic estimates*.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace

private lemma kobayashiRoyden_c_smul {n : ℕ} {U : Set (Cn n)} (hD : IsDomain U) :
    ∀ z ∈ U, ∀ (a : ℝ) (v : Cn n),
      kobayashiRoyden U z ((a : ℂ) • v) = |a| * kobayashiRoyden U z v := by
  intro z hz a v
  rw [kobayashiRoyden_smul hD.isOpen hz, Complex.norm_real, Real.norm_eq_abs]

private lemma kobayashiRoyden_loc_equiv {n : ℕ} (hn : 1 ≤ n)
    {U : Set (Cn n)} (hb : Bornology.IsBounded U) (hD : IsDomain U) :
    ∀ z₀ ∈ U, ∃ δ > 0, ∃ c₀ C₀ : ℝ, 0 < c₀ ∧ c₀ ≤ C₀ ∧
      ∀ z ∈ U, ‖z - z₀‖ < δ → ∀ v : Cn n,
        c₀ * ‖v‖ ≤ kobayashiRoyden U z v ∧ kobayashiRoyden U z v ≤ C₀ * ‖v‖ := by
  intro z₀ hz₀
  have hbd₀ : 0 < bdist U z₀ := bdist_pos_of_isBounded hn hD.isOpen hb hz₀
  set δ : ℝ := bdist U z₀ / 2
  have hδ : 0 < δ := half_pos hbd₀
  set R : ℝ := Metric.diam U + 1
  have hR : 0 < R := by linarith [Metric.diam_nonneg (s := U)]
  refine ⟨δ, hδ, R⁻¹, max R⁻¹ δ⁻¹, inv_pos.mpr hR, le_max_left _ _, ?_⟩
  intro z hz hdist v
  constructor
  · have hsub_big : U ⊆ Metric.ball z R := by
      intro w hw
      rw [Metric.mem_ball]
      exact (Metric.dist_le_diam_of_mem hb hw hz).trans_lt (lt_add_one (Metric.diam U))
    calc R⁻¹ * ‖v‖ = ‖v‖ / R := inv_mul_eq_div R ‖v‖
      _ = kobayashiRoyden (Metric.ball z R) z v := (kobayashiRoyden_ball_center z hR v).symm
      _ ≤ kobayashiRoyden U z v := kobayashiRoyden_mono hD.isOpen hsub_big hz v
  · have hδ_le : δ ≤ bdist U z := by
      have hlip := (abs_le.mp (abs_bdist_sub_bdist_le_norm U z z₀)).1
      dsimp [δ] at hdist ⊢
      linarith
    have hsub_small : Metric.ball z δ ⊆ U :=
      (Metric.ball_subset_ball hδ_le).trans (ball_bdist_subset_of_isOpen hD.isOpen hz)
    calc kobayashiRoyden U z v ≤ ‖v‖ / δ :=
          kobayashiRoyden_le_div_of_ball_subset hδ hsub_small v
      _ = δ⁻¹ * ‖v‖ := (inv_mul_eq_div δ ‖v‖).symm
      _ ≤ max R⁻¹ δ⁻¹ * ‖v‖ :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg v)

/-- Gromov hyperbolicity half of `[cor:kobayashi-hardy]` (**Corollary 3.7**). -/
lemma cor_3_7_gromov {n : ℕ} (hn : 2 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hs : HasSmoothBoundary U) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀_tub : ∃ r_tub : ℝ, r₀ < r_tub ∧
      ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub) ∧
      (∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1) ∧
      (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
        signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
      (∀ x ∈ tubularNbhd U r_tub,
        x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
          outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
            realGrad (signedDist U) x))
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    (A c C : ℝ) (hA : 0 < A) (hc : 0 < c) (hC : c ≤ C)
    (hhardy : ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        kobayashiRoyden U (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
      kobayashiRoyden U (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
        C * (|a| + H t p v)) :
    IsGromovHyperbolicFor (kobayashiDist U) U := by
  exact (lem_3_4_collar_gh (by omega) U hb hD (hs.hasCkBoundary_enat 2) r₀ hr₀ hr₀_tub
    (kobayashiRoyden U) (kobayashiRoyden_c_smul hD) (kobayashiRoyden_loc_equiv (by omega) hb hD)
    H hcont hhom hpos A c C hA hc hC hhardy hsplit).2.2.2

/-- Finite-type and D'Angelo type bound half of `[cor:kobayashi-hardy]` (**Corollary 3.7**). -/
lemma cor_3_7_type {n : ℕ} (hn : 2 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hs : HasSmoothBoundary U) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀_tub : ∃ r_tub : ℝ, r₀ < r_tub ∧
      ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub) ∧
      (∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1) ∧
      (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
        signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
      (∀ x ∈ tubularNbhd U r_tub,
        x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
          outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
            realGrad (signedDist U) x))
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    (A c C : ℝ) (hA : 0 < A) (hc : 0 < c) (hC : c ≤ C)
    (hhardy : ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        kobayashiRoyden U (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
      kobayashiRoyden U (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
        C * (|a| + H t p v)) :
    IsFiniteType U ∧ ∀ p ∈ frontier U, oneType U p ≤ ENNReal.ofReal A := by
  have _ := hC
  exact (thm_3_5 hn U hb hD hs r₀ hr₀ hr₀_tub
    (kobayashiRoyden U) (kobayashiRoyden_c_smul hD) (kobayashiRoyden_loc_equiv (by omega) hb hD)
    H hcont hhom hpos A c 1 1 1 hA hc zero_lt_one zero_lt_one zero_lt_one hhardy
    (fun p hp t ht v htan a => (hsplit p hp t ht v htan a).1)
    (fun _ _ _ _ _ hle => hle)).2

/-- [cor:kobayashi-hardy] **Corollary 3.7.** Let `U ⋐ ℂⁿ`, `n ≥ 2`, be a bounded domain with `C^∞`
boundary (`HasSmoothBoundary U`), and let `normalCollarMap U r₀` (`r₀ > 0` below a `C²`
tubular-neighborhood radius `r_tub`, paper `(2.1)`) be the normal collar for `U`. Suppose that `H`
is a transverse gauge on `T ∂U` satisfying the hypotheses of Lemma 3.1 on tangent
vectors `v ∈ T_p ∂U` with Hardy constant `A > 0`, and that there are constants `0 < c ≤ C` such
that `c * (|a| + H_t(p; v)) ≤ κ_U(Ψ(p,t); DΨ(p,t)(v,a)) ≤ C * (|a| + H_t(p; v))` for all
`p ∈ frontier U`, `t ≥ 0`, `v ∈ T_p ∂U` (`(⟪outwardUnitNormal U p, v⟫_ℂ).re = 0`), and
`a ∈ ℝ`. Then `(U, kobayashiDist U)` is Gromov hyperbolic, and `∂U` is of finite type with
`oneType U p ≤ ENNReal.ofReal A` for all `p ∈ frontier U`. -/
theorem cor_3_7 {n : ℕ} (hn : 2 ≤ n)
    (U : Set (Cn n)) (hb : Bornology.IsBounded U) (hD : IsDomain U)
    (hs : HasSmoothBoundary U) (r₀ : ℝ) (hr₀ : 0 < r₀)
    (hr₀_tub : ∃ r_tub : ℝ, r₀ < r_tub ∧
      ContDiffOn ℝ 2 (signedDist U) (tubularNbhd U r_tub) ∧
      (∀ x ∈ tubularNbhd U r_tub, ‖realGrad (signedDist U) x‖ = 1) ∧
      (∀ p ∈ frontier U, ∀ s : ℝ, |s| < r_tub →
        signedDist U (p + (s : ℂ) • outwardUnitNormal U p) = s) ∧
      (∀ x ∈ tubularNbhd U r_tub,
        x - (signedDist U x : ℂ) • realGrad (signedDist U) x ∈ frontier U ∧
          outwardUnitNormal U (x - (signedDist U x : ℂ) • realGrad (signedDist U) x) =
            realGrad (signedDist U) x))
    (H : ℝ → Cn n → Cn n → ℝ)
    (hcont : ContinuousOn (fun x : ℝ × Cn n × Cn n => H x.1 x.2.1 x.2.2)
      (Set.Ici (0 : ℝ) ×ˢ frontier U ×ˢ Set.univ))
    (hhom : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 →
      ∀ a : ℝ, H t p ((a : ℂ) • v) = |a| * H t p v)
    (hpos : ∀ t ≥ 0, ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → v ≠ 0 → 0 < H t p v)
    (A c C : ℝ) (hA : 0 < A) (hc : 0 < c) (hC : c ≤ C)
    (hhardy : ∀ p ∈ frontier U, ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ t : ℝ, 0 ≤ t →
      (∫ s in (0 : ℝ)..t, H s p v) ≤ A * H t p v)
    (hsplit : ∀ p ∈ frontier U, ∀ t : ℝ, 0 ≤ t → ∀ v : Cn n,
      (⟪outwardUnitNormal U p, v⟫_ℂ).re = 0 → ∀ a : ℝ,
      c * (|a| + H t p v) ≤
        kobayashiRoyden U (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ∧
      kobayashiRoyden U (normalCollarMap U r₀ p t)
          (fderiv ℝ (fun q => normalCollarMap U r₀ q t) p v +
            (a : ℂ) • fderiv ℝ (normalCollarMap U r₀ p) t 1) ≤
        C * (|a| + H t p v)) :
    IsGromovHyperbolicFor (kobayashiDist U) U ∧
    IsFiniteType U ∧
    ∀ p ∈ frontier U, oneType U p ≤ ENNReal.ofReal A := by
  exact ⟨cor_3_7_gromov hn U hb hD hs r₀ hr₀ hr₀_tub H hcont hhom hpos A c C hA hc hC hhardy hsplit,
    cor_3_7_type hn U hb hD hs r₀ hr₀ hr₀_tub H hcont hhom hpos A c C hA hc hC hhardy hsplit⟩

end CConvexGromov.Paper
