import CConvexGromov.Standard.KohnNirenberg.Basic
import CConvexGromov.Paper.S08.Lem_8_1

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# L2 bounds for a KN triple, node 18.27.2
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace

/-- On a bounded pseudoconvex open set (`n ≥ 1`), every `KNTriple D f u g` satisfies
`‖u‖ ≤ C ‖f‖` and `‖g‖ ≤ C ‖f‖`. -/
theorem lem_18_27_2 {n : ℕ} (hn : 1 ≤ n) (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
      ‖u‖ ≤ C * ‖f‖ ∧ ‖g‖ ≤ C * ‖f‖ := by
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : Cn n)
  obtain ⟨A, hA, hcoer⟩ := lem_8_1_coercive n R
  refine ⟨A + 1, by linarith, fun f u g h => ?_⟩
  have hD : IsOpen D := hpc.isOpen
  -- `‖u‖² ≤ A ‖g‖²`
  have h1 : ‖u‖ ^ 2 ≤ A * ‖g‖ ^ 2 := by
    have := hcoer D hR hpc 0 (by omega) u h.inV
    rw [Qform_eq hD h.dbar_u h.dbarStar_u] at this
    simpa using this
  -- `‖g‖² ≤ ‖f‖ ‖u‖`
  have h2 : ‖g‖ ^ 2 ≤ ‖f‖ * ‖u‖ := by
    have hpair : ⟪f, u⟫_ℂ = ⟪g, g⟫_ℂ := h.dbarStar_u.2 g f h.dbarStar_u.1 h.dbar_g
    have hgg : ⟪g, g⟫_ℂ = ((‖g‖ ^ 2 : ℝ) : ℂ) := by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast
    have : ‖g‖ ^ 2 = ‖⟪f, u⟫_ℂ‖ := by
      rw [hpair, hgg, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [this]
    exact norm_inner_le_norm f u
  have hu0 : 0 ≤ ‖u‖ := norm_nonneg u
  have hf0 : 0 ≤ ‖f‖ := norm_nonneg f
  have hg0 : 0 ≤ ‖g‖ := norm_nonneg g
  -- `‖u‖ ≤ A ‖f‖`
  have h3 : ‖u‖ ≤ A * ‖f‖ := by
    by_contra hcon
    push Not at hcon
    have hupos : 0 < ‖u‖ := lt_of_le_of_lt (by positivity) hcon
    have : ‖u‖ ^ 2 ≤ A * (‖f‖ * ‖u‖) := h1.trans (mul_le_mul_of_nonneg_left h2 hA.le)
    nlinarith
  refine ⟨h3.trans (by nlinarith), ?_⟩
  have h4 : ‖g‖ ^ 2 ≤ ((A + 1) * ‖f‖) ^ 2 := by
    have : ‖g‖ ^ 2 ≤ ‖f‖ * (A * ‖f‖) := h2.trans (mul_le_mul_of_nonneg_left h3 hf0)
    nlinarith
  exact le_of_sq_le_sq h4 (by positivity)

end CConvexGromov.Paper
