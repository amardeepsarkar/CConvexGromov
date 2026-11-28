import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Paper.S18.Lem_18_27_15
import CConvexGromov.Paper.S18.Lem_18_27_16
import CConvexGromov.Paper.S18.Lem_18_27_27
import CConvexGromov.Paper.S18.Lem_18_27_30

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.39 (K2.6(b),(c), `lem:K2-Lambda-dual`): duality of `Λ` and `[Λ,a]` on `L²` (repair G2)

Lemma 18.27.39.
`Λ = tanBessel S.e s δ`, `[Λ,a] = tanCommutator S.e s δ a`, `conj ∘ a = fun y => star (a y)`;
bilinear pairings are parenthesised integrals, sesquilinear ones `⟪·,·⟫_ℂ`.
Clause (e) holds for every multiplier `a` (`mulFn a w` is `a·w` or the junk `0`).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped InnerProductSpace

/-- The product of two `L²` functions is integrable. -/
theorem k39_integrable_mul {n : ℕ} (w g : L2Fn n) :
    Integrable (fun x => (w : Cn n → ℂ) x * (g : Cn n → ℂ) x) :=
  (Lp.memLp w).integrable_mul (Lp.memLp g)

/-- The bilinear pairing is additive under subtraction in the first slot. -/
theorem k39_integral_sub_left {n : ℕ} (w w' g : L2Fn n) :
    (∫ x, ((w - w' : L2Fn n) : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
      (∫ x, (w : Cn n → ℂ) x * (g : Cn n → ℂ) x) -
        (∫ x, (w' : Cn n → ℂ) x * (g : Cn n → ℂ) x) := by
  rw [← integral_sub (k39_integrable_mul w g) (k39_integrable_mul w' g)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub w w'] with x hx
  rw [hx, Pi.sub_apply, sub_mul]

/-- The bilinear pairing is additive under subtraction in the second slot. -/
theorem k39_integral_sub_right {n : ℕ} (w g g' : L2Fn n) :
    (∫ x, (w : Cn n → ℂ) x * ((g - g' : L2Fn n) : Cn n → ℂ) x) =
      (∫ x, (w : Cn n → ℂ) x * (g : Cn n → ℂ) x) -
        (∫ x, (w : Cn n → ℂ) x * (g' : Cn n → ℂ) x) := by
  rw [← integral_sub (k39_integrable_mul w g) (k39_integrable_mul w g')]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub g g'] with x hx
  rw [hx, Pi.sub_apply, mul_sub]

/-- `star` on `L2Fn n` commutes with subtraction. -/
theorem k39_star_sub {n : ℕ} (w w' : L2Fn n) : star (w - w') = star w - star w' := by
  refine Lp.ext ?_
  filter_upwards [Lp.coeFn_star (w - w'), Lp.coeFn_sub w w', Lp.coeFn_sub (star w) (star w'),
    Lp.coeFn_star w, Lp.coeFn_star w'] with x h1 h2 h3 h4 h5
  rw [h1, h3, Pi.star_apply, h2, Pi.sub_apply, Pi.sub_apply, h4, h5, Pi.star_apply,
    Pi.star_apply, star_sub]

/-- If `w` vanishes a.e. on a set, so does `mulFn a w`, for every `a`. -/
theorem k39_mulFn_ae_zero {n : ℕ} {T : Set (Cn n)} (a : Cn n → ℂ) (w : L2Fn n)
    (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict T] 0) :
    (mulFn a w : Cn n → ℂ) =ᵐ[volume.restrict T] 0 := by
  classical
  unfold mulFn
  split_ifs with h
  · filter_upwards [ae_restrict_of_ae h.coeFn_toLp, hw] with x h1 h2
    rw [h1, h2]
    simp
  · exact ae_restrict_of_ae (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume))

/-- Node 18.27.39: `Λ_δ` is symmetric for the bilinear and the sesquilinear pairing and commutes with
`star`; `[Λ_δ, a]` is antisymmetric; slab supports are preserved. -/
theorem lem_18_27_39 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) :
    -- (a)
    ((∀ w g : L2Fn n,
        (∫ x, ((tanBessel S.e s δ w : L2Fn n) : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
          (∫ x, (w : Cn n → ℂ) x * ((tanBessel S.e s δ g : L2Fn n) : Cn n → ℂ) x)) ∧
      (∀ w : L2Fn n, tanBessel S.e s δ (star w) = star (tanBessel S.e s δ w)) ∧
      (∀ w z : L2Fn n, ⟪tanBessel S.e s δ w, z⟫_ℂ = ⟪w, tanBessel S.e s δ z⟫_ℂ)) ∧
    -- (b)
    (∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ w g : L2Fn n,
      (∫ x, (tanCommutator S.e s δ a w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
        -(∫ x, (w : Cn n → ℂ) x * (tanCommutator S.e s δ a g : Cn n → ℂ) x)) ∧
    -- (c)
    (∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ w z : L2Fn n,
      ⟪tanCommutator S.e s δ a w, z⟫_ℂ =
        -⟪w, tanCommutator S.e s δ (fun y => star (a y)) z⟫_ℂ) ∧
    -- (d)
    (∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ w : L2Fn n,
      star (tanCommutator S.e s δ a w) = tanCommutator S.e s δ (fun y => star (a y)) (star w)) ∧
    -- (e)
    (∀ A : Set ℝ, MeasurableSet A → ∀ w : L2Fn n,
      (w : Cn n → ℂ) =ᵐ[volume.restrict (slab S.e A)ᶜ] 0 →
        ((tanBessel S.e s δ w : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (slab S.e A)ᶜ] 0 ∧
        ∀ a : Cn n → ℂ,
          (mulFn a w : Cn n → ℂ) =ᵐ[volume.restrict (slab S.e A)ᶜ] 0 ∧
          (tanCommutator S.e s δ a w : Cn n → ℂ) =ᵐ[volume.restrict (slab S.e A)ᶜ] 0) := by
  have he : ‖S.e‖ = 1 := S.norm_e
  have h27 := lem_18_27_27 he hs0.le hs1 hδ
  have h15 := ((lem_18_27_15 he hs0.le hs1).1 δ hδ).2.2.1
  -- 30(b), first part, for a coefficient `a`
  have h30 : ∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ w g : L2Fn n,
      (∫ x, (mulFn a w : Cn n → ℂ) x * (g : Cn n → ℂ) x) =
          (∫ x, (w : Cn n → ℂ) x * (mulFn a g : Cn n → ℂ) x) ∧
        ⟪mulFn a w, g⟫_ℂ = ⟪w, mulFn (fun x => star (a x)) g⟫_ℂ ∧
        star (mulFn a w) = mulFn (fun x => star (a x)) (star w) := fun a ha w g =>
    (lem_18_27_30 S).2.1.1 a ha.continuous ha.bounded w g
  refine ⟨⟨h27.2, h27.1, h15⟩, ?_, ?_, ?_, ?_⟩
  · -- (b)
    intro a ha w g
    simp only [tanCommutator]
    rw [k39_integral_sub_left, k39_integral_sub_right, h27.2, (h30 a ha _ _).1,
      (h30 a ha _ _).1, h27.2]
    ring
  · -- (c)
    intro a ha w z
    simp only [tanCommutator]
    rw [inner_sub_left, inner_sub_right, h15, (h30 a ha _ _).2.1, (h30 a ha _ _).2.1, h15]
    ring
  · -- (d)
    intro a ha w
    simp only [tanCommutator]
    rw [k39_star_sub, ← h27.1, (h30 a ha w w).2.2, (h30 a ha (tanBessel S.e s δ w) w).2.2,
      ← h27.1]
  · -- (e)
    intro A hA w hw
    have h16 := (lem_18_27_16 he hs0.le hs1 hδ hA).2.1
    refine ⟨h16 w hw, fun a => ⟨k39_mulFn_ae_zero a w hw, ?_⟩⟩
    simp only [tanCommutator]
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub (tanBessel S.e s δ (mulFn a w))
        (mulFn a (tanBessel S.e s δ w))), h16 _ (k39_mulFn_ae_zero a w hw),
      k39_mulFn_ae_zero a _ (h16 w hw)] with x h1 h2 h3
    rw [h1, Pi.sub_apply, h2, h3, Pi.zero_apply, sub_zero]

end CConvexGromov.Paper
