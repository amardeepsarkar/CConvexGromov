import CConvexGromov.Standard.KohnNirenberg.K1Defs
import CConvexGromov.Standard.KohnNirenberg.K25Fourier
import CConvexGromov.Paper.S18.Lem_18_27_14

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# From tangential regularity and a normal equation to `H^s` of the even reflection, node 18.27.25

`lem_18_27_25_core` is the estimate; `lem_18_27_25` adds `Gᵉ = G` a.e. on `H`.
Helpers: `K25Reflect.lean` (the reflection), `K25Weak.lean` (the reflected weak equation),
`K25Fourier.lean` (its Fourier transform and the normal estimate).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory FourierTransform
open scoped ENNReal SchwartzMap

/-- The estimate of node 18.27.25 with the weak equation `∂_e G = F₀ + ∑_j ∂_{v_j} F_j` on `H`. -/
theorem lem_18_27_25_core {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {m : ℕ} (v : Fin m → Cn n) (hv : ∀ j, inner ℝ (v j) e = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G F₀ : L2Fn n) (F : Fin m → L2Fn n),
      (G : Cn n → ℂ) =ᵐ[volume.restrict (slab e (Set.Ioi b))] 0 →
      (∀ j, ((F j : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (slab e (Set.Ioi b))] 0) →
      (∀ φ : Cn n → ℂ, IsTestFn (slab e (Set.Iio b)) φ →
        ∫ x, (G : Cn n → ℂ) x * fderiv ℝ φ x e =
          -(∫ x, (F₀ : Cn n → ℂ) x * φ x) +
            ∑ j, ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x (v j)) →
        sobolevNormSqFn s 0 (G + compL2 (halfReflect e b) G) ≤
          ENNReal.ofReal C *
            (tanNormSq e s G + ENNReal.ofReal (‖F₀‖ ^ 2) + ∑ j, tanNormSq e s (F j)) := by
  set K : ℝ := ∑ j, ‖v j‖ ^ 2 with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ => by positivity
  refine ⟨16 + 16 * m * K, add_pos_of_pos_of_nonneg (by norm_num)
    (mul_nonneg (by positivity) hK0), ?_⟩
  intro G F₀ F hG hF heq
  set R := halfReflect e b with hR
  set F₀H : L2Fn n := slabIndL2 e b F₀ with hF₀H
  set U : L2Fn n := G + compL2 R G with hU
  set F₀t : L2Fn n := F₀H - compL2 R F₀H with hF₀t_def
  set Ft : Fin m → L2Fn n := fun j => F j - compL2 R (F j) with hFt_def
  -- the reflected equation, for Schwartz test functions
  have hS : ∀ φ : 𝓢(Cn n, ℂ), ∫ x, (U : Cn n → ℂ) x * fderiv ℝ φ x e =
      -(∫ x, (F₀t : Cn n → ℂ) x * φ x) +
        ∑ j, ∫ x, ((Ft j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x (v j) :=
    identity_schwartz_of_compactSupport v U F₀t Ft
      (fun φ hφ hφc => weak_identity_reflected he b v hv G F₀ F hG hF heq φ hφ hφc)
  have hN := lintegral_normal_le he hs1 v hv U F₀t Ft hS
  have h14 := (lem_18_27_14 he).2.2.2.2 s hs0 hs1 U
  have hUt : tanNormSq e s U ≤ 4 * tanNormSq e s G := by
    calc tanNormSq e s U ≤ 2 * tanNormSq e s G + 2 * tanNormSq e s (compL2 R G) :=
          tanNormSq_add_le e s _ _
      _ = 4 * tanNormSq e s G := by
          rw [hR, tanNormSq_compL2_halfReflect he b s G, ← add_mul]; norm_num
  have hF₀t : ENNReal.ofReal (‖F₀t‖ ^ 2) ≤ 4 * ENNReal.ofReal (‖F₀‖ ^ 2) := by
    have h1 : ‖F₀t‖ ≤ 2 * ‖F₀‖ := by
      calc ‖F₀t‖ ≤ ‖F₀H‖ + ‖compL2 R F₀H‖ := norm_sub_le _ _
        _ = 2 * ‖F₀H‖ := by rw [hR, norm_compL2_halfReflect he b]; ring
        _ ≤ 2 * ‖F₀‖ := by have := norm_slabIndL2_le e b F₀; linarith
    rw [show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [norm_nonneg F₀t]
  have hFt : ∀ j, tanNormSq e s (Ft j) ≤ 4 * tanNormSq e s (F j) := fun j => by
    calc tanNormSq e s (Ft j)
        ≤ 2 * tanNormSq e s (F j) + 2 * tanNormSq e s (compL2 R (F j)) :=
          tanNormSq_sub_le e s _ _
      _ = 4 * tanNormSq e s (F j) := by
          rw [hR, tanNormSq_compL2_halfReflect he b s (F j), ← add_mul]; norm_num
  set A := tanNormSq e s G with hA
  set B := ENNReal.ofReal (‖F₀‖ ^ 2) with hB
  set D := ∑ j, tanNormSq e s (F j) with hD
  have hsum : ∑ j, ENNReal.ofReal (2 * m * ‖v j‖ ^ 2) * tanNormSq e s (Ft j) ≤
      ENNReal.ofReal (8 * m * K) * D := by
    rw [hD, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    calc ENNReal.ofReal (2 * m * ‖v j‖ ^ 2) * tanNormSq e s (Ft j)
        ≤ ENNReal.ofReal (2 * m * ‖v j‖ ^ 2) * (4 * tanNormSq e s (F j)) := by
          gcongr; exact hFt j
      _ = ENNReal.ofReal (8 * m * ‖v j‖ ^ 2) * tanNormSq e s (F j) := by
          rw [← mul_assoc, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          ring
      _ ≤ ENNReal.ofReal (8 * m * K) * tanNormSq e s (F j) := by
          gcongr
          exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
            (Finset.mem_univ j)
  have hN' : ∫⁻ ξ, ENNReal.ofReal (inner ℝ ξ e ^ 2 * tanWeight e (s - 1) ξ) *
      ‖((𝓕 U : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 ≤
      2 * (4 * B) + ENNReal.ofReal (8 * m * K) * D :=
    hN.trans (add_le_add (mul_le_mul_right hF₀t 2) hsum)
  have hc8 : (8 : ℝ≥0∞) ≤ ENNReal.ofReal (16 + 16 * m * K) := by
    rw [show (8 : ℝ≥0∞) = ENNReal.ofReal 8 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) hK0])
  have hc16 : (16 : ℝ≥0∞) ≤ ENNReal.ofReal (16 + 16 * m * K) := by
    rw [show (16 : ℝ≥0∞) = ENNReal.ofReal 16 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [mul_nonneg (Nat.cast_nonneg m : (0:ℝ) ≤ m) hK0])
  have hcK : 2 * ENNReal.ofReal (8 * m * K) ≤ ENNReal.ofReal (16 + 16 * m * K) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith)
  calc sobolevNormSqFn s 0 U
      ≤ 2 * tanNormSq e s U + 2 * ∫⁻ ξ, ENNReal.ofReal (inner ℝ ξ e ^ 2 * tanWeight e (s - 1) ξ) *
          ‖((𝓕 U : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := h14
    _ ≤ 2 * (4 * A) + 2 * (2 * (4 * B) + ENNReal.ofReal (8 * m * K) * D) := by
        gcongr
    _ = 8 * A + 16 * B + (2 * ENNReal.ofReal (8 * m * K)) * D := by ring
    _ ≤ ENNReal.ofReal (16 + 16 * m * K) * A + ENNReal.ofReal (16 + 16 * m * K) * B +
          ENNReal.ofReal (16 + 16 * m * K) * D := by gcongr
    _ = ENNReal.ofReal (16 + 16 * m * K) * (A + B + D) := by ring

/-- `[lem:K-reflection]` Let `e` be a real unit vector, `H = {⟨y, e⟩ < b}`, `0 ≤ s ≤ 1`, and
`v_1, …, v_m ⊥ e` real directions. There is `C` such that: if `G, F₀, F_j ∈ L²`, `G` and the `F_j`
(`j ≥ 1`) vanish a.e. on `{⟨y, e⟩ > b}`, and `∂_e G = F₀ + ∑_j ∂_{v_j} F_j` weakly on `H`
(tested with `φ ∈ C_c^∞(H)`), then the even reflection `Gᵉ = G + G ∘ R` (`R = halfReflect e b`)
equals `G` a.e. on `H` and `‖Gᵉ‖²_{H^s} ≤ C (|||G|||_s² + ‖F₀‖² + ∑_j |||F_j|||_s²)`. -/
theorem lem_18_27_25 {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) {s : ℝ} (hs0 : 0 ≤ s)
    (hs1 : s ≤ 1) {m : ℕ} (v : Fin m → Cn n) (hv : ∀ j, inner ℝ (v j) e = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ (G F₀ : L2Fn n) (F : Fin m → L2Fn n),
      (G : Cn n → ℂ) =ᵐ[volume.restrict (slab e (Set.Ioi b))] 0 →
      (∀ j, ((F j : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (slab e (Set.Ioi b))] 0) →
      (∀ φ : Cn n → ℂ, IsTestFn (slab e (Set.Iio b)) φ →
        ∫ x, (G : Cn n → ℂ) x * fderiv ℝ φ x e =
          -(∫ x, (F₀ : Cn n → ℂ) x * φ x) +
            ∑ j, ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x (v j)) →
      ((G + compL2 (halfReflect e b) G : L2Fn n) : Cn n → ℂ)
          =ᵐ[volume.restrict (slab e (Set.Iio b))] (G : Cn n → ℂ) ∧
        sobolevNormSqFn s 0 (G + compL2 (halfReflect e b) G) ≤
          ENNReal.ofReal C *
            (tanNormSq e s G + ENNReal.ofReal (‖F₀‖ ^ 2) + ∑ j, tanNormSq e s (F j)) := by
  obtain ⟨C, hC, hcore⟩ := lem_18_27_25_core he b hs0 hs1 v hv
  refine ⟨C, hC, fun G F₀ F hG hF heq => ⟨?_, ?_⟩⟩
  · -- `Gᵉ = G` on `H`, because `G ∘ R` vanishes there
    have h2 : ((G : Cn n → ℂ) ∘ halfReflect e b) =ᵐ[volume.restrict (slab e (Set.Iio b))] 0 := by
      have hmp := (measurePreserving_halfReflect he b).restrict_preimage
        (k25_measurableSet_slab e (measurableSet_Ioi (a := b)))
      rw [halfReflect_preimage_slab_Ioi he b] at hmp
      exact hmp.quasiMeasurePreserving.ae_eq_comp hG
    filter_upwards [ae_restrict_of_ae (Lp.coeFn_add G (compL2 (halfReflect e b) G)),
      ae_restrict_of_ae (coeFn_compL2_halfReflect he b G), h2] with y h3 h4 h5
    rw [h3, Pi.add_apply, h4, h5]
    simp
  · exact hcore G F₀ F hG hF heq

end CConvexGromov.Paper
