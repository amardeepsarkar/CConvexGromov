import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 5.5: Supporting-polydisc estimate

For any domain `Ω ⊂ ℂⁿ`, if an embedded complex two-plane `Π(ξ, ζ) = p + ξ • e + ζ • v` maps an
open bidisc `D(r, ρ₁) × D(0, ρ₂)` (`ρ₁ > 0`, `0 < ρ₂ ≤ R`) into `Ω` and meets `∂Ω` at
`q = Π(r, R)`, then every complex support `(ℓ, c)` of `Ω` through `q` has `ℓ v ≠ 0` and normalizes
on `Π` to `(ℓ v)⁻¹ * (ℓ (Π(ξ, ζ)) - c) = ζ - R - A * (ξ - r)` with slope bound `‖A‖ * ρ₁ + ρ₂ ≤ R`.
-/

namespace CConvexGromov.Paper

open CConvexGromov

/-- First part of Lemma 5.5 (`[lem:polydisc-support]`): the linear part `ℓ` of any complex support
through `q = Π(r, R) ∈ frontier Ω` does not vanish on the second bidisc direction `v`. -/
theorem lem_5_5_ne_zero {n : ℕ} (Ω : Set (Cn n)) (hD : IsDomain Ω) (p e v : Cn n)
    (hlin : ∀ a b : ℂ, a • e + b • v = 0 → a = 0 ∧ b = 0)
    (r : ℂ) (ρ₁ ρ₂ R : ℝ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hR : ρ₂ ≤ R)
    (hpoly : ∀ ξ ζ : ℂ, ‖ξ - r‖ < ρ₁ → ‖ζ‖ < ρ₂ → p + ξ • e + ζ • v ∈ Ω)
    (hq : p + r • e + (R : ℂ) • v ∈ frontier Ω)
    (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ) (hsupp : IsComplexSupport Ω ℓ c)
    (hqc : ℓ (p + r • e + (R : ℂ) • v) = c) :
    ℓ v ≠ 0 := by
  have _ := hD; have _ := hlin; have _ := hR; have _ := hq
  intro hv0
  have hw₀ : p + r • e + (0 : ℂ) • v ∈ Ω :=
    hpoly r 0 (by simp [hρ₁]) (by simp [hρ₂])
  have hℓw₀ : ℓ (p + r • e + (0 : ℂ) • v) = c := by
    rw [← hqc]
    simp [map_add, map_smul, hv0]
  exact hsupp.2.1 _ hw₀ hℓw₀

/-- Second part of Lemma 5.5 (`[lem:polydisc-support]`): dividing the affine equation `z ↦ ℓ z - c`
by `ℓ v` normalizes it on `Π(ξ, ζ) = p + ξ • e + ζ • v` to `ζ - R - A * (ξ - r)` with slope `A`
chosen before `(ξ, ζ)` and satisfying `‖A‖ * ρ₁ + ρ₂ ≤ R`. -/
theorem lem_5_5_normalized {n : ℕ} (Ω : Set (Cn n)) (hD : IsDomain Ω) (p e v : Cn n)
    (hlin : ∀ a b : ℂ, a • e + b • v = 0 → a = 0 ∧ b = 0)
    (r : ℂ) (ρ₁ ρ₂ R : ℝ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hR : ρ₂ ≤ R)
    (hpoly : ∀ ξ ζ : ℂ, ‖ξ - r‖ < ρ₁ → ‖ζ‖ < ρ₂ → p + ξ • e + ζ • v ∈ Ω)
    (hq : p + r • e + (R : ℂ) • v ∈ frontier Ω)
    (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ) (hsupp : IsComplexSupport Ω ℓ c)
    (hqc : ℓ (p + r • e + (R : ℂ) • v) = c) :
    ∃ A : ℂ, ‖A‖ * ρ₁ + ρ₂ ≤ R ∧
      ∀ ξ ζ : ℂ,
        (ℓ v)⁻¹ * (ℓ (p + ξ • e + ζ • v) - c) = ζ - (R : ℂ) - A * (ξ - r) := by
  have hv : ℓ v ≠ 0 :=
    lem_5_5_ne_zero Ω hD p e v hlin r ρ₁ ρ₂ R hρ₁ hρ₂ hR hpoly hq ℓ c hsupp hqc
  let A : ℂ := -(ℓ v)⁻¹ * ℓ e
  have hnorm : ∀ ξ ζ : ℂ,
      (ℓ v)⁻¹ * (ℓ (p + ξ • e + ζ • v) - c) = ζ - (R : ℂ) - A * (ξ - r) := by
    intro ξ ζ
    calc (ℓ v)⁻¹ * (ℓ (p + ξ • e + ζ • v) - c)
        = (ℓ v)⁻¹ * ((ℓ p + ξ * ℓ e + ζ * ℓ v) - (ℓ p + r * ℓ e + (R : ℂ) * ℓ v)) := by
            rw [← hqc]; simp only [map_add, map_smul, smul_eq_mul]
      _ = (ζ - (R : ℂ)) * ((ℓ v)⁻¹ * ℓ v) - (-(ℓ v)⁻¹ * ℓ e) * (ξ - r) := by ring
      _ = ζ - (R : ℂ) - A * (ξ - r) := by rw [inv_mul_cancel₀ hv, mul_one]
  refine ⟨A, ?_, hnorm⟩
  by_contra! hlt
  have hA_ne : A ≠ 0 := by
    intro h0
    simp [h0] at hlt
    linarith
  have hA_pos : 0 < ‖A‖ := norm_pos_iff.mpr hA_ne
  let M : ℝ := min R (‖A‖ * ρ₁)
  have hM_le_R : M ≤ R := min_le_left _ _
  have hM_le_Aρ₁ : M ≤ ‖A‖ * ρ₁ := min_le_right _ _
  have hM_gt : R - ρ₂ < M := lt_min (by linarith) (by linarith)
  let s : ℝ := ((R - ρ₂) + M) / 2
  have hs_pos : 0 < s := by dsimp [s]; linarith
  have hs_gt : R - ρ₂ < s := by dsimp [s]; linarith
  have hs_lt_M : s < M := by dsimp [s]; linarith
  have hs_lt_R : s < R := hs_lt_M.trans_le hM_le_R
  have hs_lt_Aρ₁ : s < ‖A‖ * ρ₁ := hs_lt_M.trans_le hM_le_Aρ₁
  let ξ : ℂ := r - (s : ℂ) / A
  let ζ : ℂ := ((R - s : ℝ) : ℂ)
  have hξ_sub : ξ - r = -((s : ℂ) / A) := by
    dsimp [ξ]
    ring
  have hξ : ‖ξ - r‖ < ρ₁ := by
    rw [hξ_sub, norm_neg, norm_div, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
    exact (div_lt_iff₀ hA_pos).mpr (by linarith)
  have hζ : ‖ζ‖ < ρ₂ := by
    dsimp [ζ]
    rw [Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  have hw : p + ξ • e + ζ • v ∈ Ω := hpoly ξ ζ hξ hζ
  have hzero : (ℓ v)⁻¹ * (ℓ (p + ξ • e + ζ • v) - c) = 0 := by
    rw [hnorm ξ ζ, hξ_sub]
    dsimp [ζ]
    rw [Complex.ofReal_sub, mul_neg, mul_div_cancel₀ _ hA_ne]
    ring
  have hℓw : ℓ (p + ξ • e + ζ • v) = c :=
    sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hv))
  exact hsupp.2.1 _ hw hℓw

/-- `[lem:polydisc-support]` **Lemma 5.5** (Supporting-polydisc estimate). Let `Ω ⊂ ℂⁿ` be a
domain (`IsDomain Ω`), let `p ∈ ℂⁿ`, let `e, v ∈ ℂⁿ` be complex linearly independent, and write
`Π(ξ, ζ) = p + ξ • e + ζ • v`. Suppose that for `r ∈ ℂ` and real numbers `ρ₁ > 0` and
`0 < ρ₂ ≤ R`, the embedded bidisc `{Π(ξ, ζ) : ‖ξ - r‖ < ρ₁, ‖ζ‖ < ρ₂}` is contained in `Ω` and
`q = Π(r, R) ∈ frontier Ω`. Then for every complex support `(ℓ, c)` of `Ω` through `q`
(`IsComplexSupport Ω ℓ c` and `ℓ q = c`), we have `ℓ v ≠ 0` and there exists `A ∈ ℂ` (chosen
before `ξ, ζ`) satisfying `‖A‖ * ρ₁ + ρ₂ ≤ R` such that the normalized affine equation satisfies
`(ℓ v)⁻¹ * (ℓ (Π(ξ, ζ)) - c) = ζ - R - A * (ξ - r)` for all `ξ, ζ ∈ ℂ`. -/
theorem lem_5_5 {n : ℕ} (Ω : Set (Cn n)) (hD : IsDomain Ω) (p e v : Cn n)
    (hlin : ∀ a b : ℂ, a • e + b • v = 0 → a = 0 ∧ b = 0)
    (r : ℂ) (ρ₁ ρ₂ R : ℝ) (hρ₁ : 0 < ρ₁) (hρ₂ : 0 < ρ₂) (hR : ρ₂ ≤ R)
    (hpoly : ∀ ξ ζ : ℂ, ‖ξ - r‖ < ρ₁ → ‖ζ‖ < ρ₂ → p + ξ • e + ζ • v ∈ Ω)
    (hq : p + r • e + (R : ℂ) • v ∈ frontier Ω)
    (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ) (hsupp : IsComplexSupport Ω ℓ c)
    (hqc : ℓ (p + r • e + (R : ℂ) • v) = c) :
    ℓ v ≠ 0 ∧ ∃ A : ℂ, ‖A‖ * ρ₁ + ρ₂ ≤ R ∧
      ∀ ξ ζ : ℂ,
        (ℓ v)⁻¹ * (ℓ (p + ξ • e + ζ • v) - c) = ζ - (R : ℂ) - A * (ξ - r) := by
  exact ⟨lem_5_5_ne_zero Ω hD p e v hlin r ρ₁ ρ₂ R hρ₁ hρ₂ hR hpoly hq ℓ c hsupp hqc,
    lem_5_5_normalized Ω hD p e v hlin r ρ₁ ρ₂ R hρ₁ hρ₂ hR hpoly hq ℓ c hsupp hqc⟩

end CConvexGromov.Paper
