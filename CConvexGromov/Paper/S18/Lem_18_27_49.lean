import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Paper.S18.Lem_18_27_15
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_31
import CConvexGromov.Paper.S18.Lem_18_27_39

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Uniform bound and supports of `T̃`, node 18.27.49 bound, (c) on `L²`)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal SchwartzMap

/-- A finite sum of `L²` functions vanishing a.e. on `U` vanishes a.e. on `U`. -/
lemma k49_sum_ae_zero {n : ℕ} {U : Set (Cn n)} {ι : Type*} (s : Finset ι) (F : ι → L2Fn n)
    (hF : ∀ i ∈ s, ((F i : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict U] 0) :
    (((∑ i ∈ s, F i : L2Fn n)) : Cn n → ℂ) =ᵐ[volume.restrict U] 0 := by
  have h := ae_restrict_of_ae (s := U) (k30_coeFn_sum s F)
  have hall : ∀ᵐ x ∂(volume.restrict U), ∀ i ∈ s, ((F i : L2Fn n) : Cn n → ℂ) x = 0 :=
    (Filter.eventually_all_finset s).2 hF
  filter_upwards [h, hall] with x hx hx'
  rw [hx, Pi.zero_apply]
  exact Finset.sum_eq_zero hx'

/-- The slab support of one component of `T̃ z` or `T̃^* z` (both have this shape). -/
lemma k49_slab_component {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) {A : Set ℝ} (hA : MeasurableSet A) (M : Fin n → Fin n → Cn n → ℂ)
    (a b : Fin n → Cn n → ℂ) (z : L2Form n 1) (hz : SupportedIn (slab S.e A) z) (k : Fin n) :
    (((∑ j, mulFn (M k j) (tanBessel S.e s δ (∑ l, mulFn (M j l) (z.ofLp (singleIdx l)))) +
        mulFn (a k) (tanBessel S.e s δ (∑ l, mulFn (b l) (z.ofLp (singleIdx l)))) : L2Fn n)) :
        Cn n → ℂ) =ᵐ[volume.restrict (slab S.e A)ᶜ] 0 := by
  have h39 := (lem_18_27_39 S hs0 hs1 hδ).2.2.2.2 A hA
  have hzk : ∀ l, ((z.ofLp (singleIdx l) : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (slab S.e A)ᶜ] 0 :=
    (k2_supportedIn_one_iff _ z).1 hz
  have hinner : ∀ c : Fin n → Cn n → ℂ,
      (((∑ l, mulFn (c l) (z.ofLp (singleIdx l)) : L2Fn n)) : Cn n → ℂ)
        =ᵐ[volume.restrict (slab S.e A)ᶜ] 0 :=
    fun c => k49_sum_ae_zero _ _ fun l _ => ((h39 _ (hzk l)).2 (c l)).1
  have hout : ∀ (a' : Cn n → ℂ) (w : L2Fn n),
      (w : Cn n → ℂ) =ᵐ[volume.restrict (slab S.e A)ᶜ] 0 →
      ((mulFn a' (tanBessel S.e s δ w) : L2Fn n) : Cn n → ℂ)
        =ᵐ[volume.restrict (slab S.e A)ᶜ] 0 :=
    fun a' w hw => ((h39 _ (h39 w hw).1).2 a').1
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_add (∑ j, mulFn (M k j)
      (tanBessel S.e s δ (∑ l, mulFn (M j l) (z.ofLp (singleIdx l)))))
      (mulFn (a k) (tanBessel S.e s δ (∑ l, mulFn (b l) (z.ofLp (singleIdx l)))))),
    k49_sum_ae_zero Finset.univ _ (fun j _ => hout (M k j) _ (hinner (M j))),
    hout (a k) _ (hinner b)] with x h1 h2 h3
  rw [h1, Pi.add_apply, h2, h3]
  simp

/-- `T̃` and `T̃^*` preserve vanishing off a measurable slab. -/
lemma k49_slab {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) {A : Set ℝ} (hA : MeasurableSet A) (z : L2Form n 1)
    (hz : SupportedIn (slab S.e A) z) :
    SupportedIn (slab S.e A) (k2Ttilde S s δ z) ∧
      SupportedIn (slab S.e A) (k2TtildeStar S s δ z) := by
  refine ⟨(k2_supportedIn_one_iff _ _).2 fun k => ?_, (k2_supportedIn_one_iff _ _).2 fun k => ?_⟩
  · rw [k2d_Ttilde_apply]
    exact k49_slab_component S hs0 hs1 hδ hA S.IsubN S.beta (fun l x => star (S.coeffC l x)) z hz k
  · rw [k2d_TtildeStar_apply]
    exact k49_slab_component S hs0 hs1 hδ hA S.IsubN S.coeffC S.bcoef z hz k

/-- Real-valued bound of one component `Σ_j X_j + Y` when `‖X_j‖ ≤ A‖u_j‖`, `‖Y‖ ≤ A‖u'‖`. -/
lemma k49_component_bound {n : ℕ} (S : ShearData n) (A : ℝ) (X : Fin n → L2Fn n) (Y : L2Fn n)
    (u : Fin n → L2Fn n) (u' : L2Fn n) (hX : ∀ j, ‖X j‖ ≤ A * ‖u j‖) (hY : ‖Y‖ ≤ A * ‖u'‖) :
    ‖∑ j, X j + Y‖ ^ 2 ≤ 2 * n * A ^ 2 * ∑ j, ‖u j‖ ^ 2 + 2 * A ^ 2 * ‖u'‖ ^ 2 := by
  have hsq : ∀ (x : L2Fn n) (c : ℝ), ‖x‖ ≤ c → ‖x‖ ^ 2 ≤ c ^ 2 :=
    fun x c h => pow_le_pow_left₀ (norm_nonneg _) h 2
  have hsumX : ‖∑ j, X j‖ ^ 2 ≤ (n : ℝ) * ∑ j, ‖X j‖ ^ 2 := by
    have h := ((lem_18_27_30 S).2.2.2 1 zero_le_one).2.2.2.2.2.1 (Fin n) Finset.univ X
    simpa using h
  have hs : ∑ j, ‖X j‖ ^ 2 ≤ A ^ 2 * ∑ j, ‖u j‖ ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ => (hsq _ _ (hX j)).trans (le_of_eq (mul_pow _ _ _))
  have e1 := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg n : (0 : ℝ) ≤ n)
  have hY2 : ‖Y‖ ^ 2 ≤ A ^ 2 * ‖u'‖ ^ 2 := (hsq _ _ hY).trans (le_of_eq (mul_pow _ _ _))
  have hadd : ‖∑ j, X j + Y‖ ^ 2 ≤ 2 * ‖∑ j, X j‖ ^ 2 + 2 * ‖Y‖ ^ 2 := by
    have h1 := hsq _ _ (norm_add_le (∑ j, X j) Y)
    nlinarith [sq_nonneg (‖∑ j, X j‖ - ‖Y‖)]
  nlinarith [hadd, hsumX, e1, hY2]

/-- The `δ`-uniform tangential bound of `T̃`. -/
lemma k49_bound {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ z : L2Form n 1,
      ENNReal.ofReal (‖k2Ttilde S s δ z‖ ^ 2) ≤ ENNReal.ofReal C * tanNormSqForm S.e s z := by
  -- a single sup bound `A` for the coefficients `(I−N)_{kj}` and `β_k`
  have hIN : ∀ k j, ∃ B : ℝ, ∀ x, ‖S.IsubN k j x‖ ≤ B :=
    fun k j => (k2d_isTanCoeffInv_IsubN S k j).isTanCoeff.bounded
  have hβ : ∀ k, ∃ B : ℝ, ∀ x, ‖S.beta k x‖ ≤ B :=
    fun k => (S.isTanCoeffInv_beta k).isTanCoeff.bounded
  choose B hB using hIN
  choose B' hB' using hβ
  have hP : 0 ≤ ∑ k', ∑ j', |B k' j'| :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hQ : 0 ≤ ∑ k', |B' k'| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  obtain ⟨A, hAdef⟩ : ∃ A : ℝ, A = (∑ k', ∑ j', |B k' j'|) + ∑ k', |B' k'| := ⟨_, rfl⟩
  have hBA : ∀ k j x, ‖S.IsubN k j x‖ ≤ A := by
    intro k j x
    have h1 : |B k j| ≤ ∑ j', |B k j'| :=
      Finset.single_le_sum (f := fun j' => |B k j'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ j)
    have h2 : ∑ j', |B k j'| ≤ ∑ k', ∑ j', |B k' j'| :=
      Finset.single_le_sum (f := fun k' => ∑ j', |B k' j'|)
        (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ k)
    linarith [hB k j x, le_abs_self (B k j)]
  have hB'A : ∀ k x, ‖S.beta k x‖ ≤ A := by
    intro k x
    have h1 : |B' k| ≤ ∑ k', |B' k'| :=
      Finset.single_le_sum (f := fun k' => |B' k'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ k)
    linarith [hB' k x, le_abs_self (B' k)]
  have h30a := (lem_18_27_30 S).1.2.1
  have hmulIN : ∀ k j (w : L2Fn n), ‖mulFn (S.IsubN k j) w‖ ≤ A * ‖w‖ := fun k j w =>
    (h30a (S.IsubN k j) A (k2d_isTanCoeffInv_IsubN S k j).continuous.aestronglyMeasurable
      (hBA k j)).1 w
  have hmulβ : ∀ k (w : L2Fn n), ‖mulFn (S.beta k) w‖ ≤ A * ‖w‖ := fun k w =>
    (h30a (S.beta k) A (S.isTanCoeffInv_beta k).continuous.aestronglyMeasurable (hB'A k)).1 w
  -- the multiplication bounds of 31(a)
  obtain ⟨C1, hC1, hC1'⟩ := (lem_18_27_31 S hs0 hs1).1 S.IsubN
    (fun k l => (k2d_isTanCoeffInv_IsubN S k l).isTanCoeff)
  obtain ⟨C2, hC2, hC2'⟩ :=
    (lem_18_27_31 S hs0 hs1).1 (fun (_ : Fin 1) l x => star (S.coeffC l x))
      (fun _ l => (S.isTanCoeffInv_star_coeffC l).isTanCoeff)
  -- `ofReal ‖Λ y‖² ≤ tanNormSq y` (15.δ5)
  have h15 := fun δ (hδ : 0 < δ) =>
    ((lem_18_27_15 S.norm_e hs0.le hs1).1 δ hδ).2.2.2.2.1
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, K0 = 2 * n * A ^ 2 * (n * C1) + 2 * A ^ 2 * C2 := ⟨_, rfl⟩
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hK00 : 0 ≤ K0 := by rw [hK0]; positivity
  have eK : ENNReal.ofReal K0 = ENNReal.ofReal (2 * n * A ^ 2) * ((n : ℝ≥0∞) * ENNReal.ofReal C1) +
      ENNReal.ofReal (2 * A ^ 2) * ENNReal.ofReal C2 := by
    rw [hK0, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2 * n * A ^ 2) (by positivity),
      ENNReal.ofReal_mul (p := 2 * A ^ 2) (by positivity),
      ENNReal.ofReal_mul (p := (n : ℝ)) (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  refine ⟨n * K0, by positivity, fun δ hδ z => ?_⟩
  have hk : ∀ k, ENNReal.ofReal (‖(k2Ttilde S s δ z).ofLp (singleIdx k)‖ ^ 2) ≤
      ENNReal.ofReal K0 * ∑ l, tanNormSq S.e s (z.ofLp (singleIdx l)) := by
    intro k
    rw [k2d_Ttilde_apply]
    have hreal := k49_component_bound S A
      (fun j => mulFn (S.IsubN k j)
        (tanBessel S.e s δ (∑ l, mulFn (S.IsubN j l) (z.ofLp (singleIdx l)))))
      (mulFn (S.beta k) (tanBessel S.e s δ
        (∑ l, mulFn (fun x => star (S.coeffC l x)) (z.ofLp (singleIdx l)))))
      (fun j => tanBessel S.e s δ (∑ l, mulFn (S.IsubN j l) (z.ofLp (singleIdx l))))
      (tanBessel S.e s δ (∑ l, mulFn (fun x => star (S.coeffC l x)) (z.ofLp (singleIdx l))))
      (fun j => hmulIN k j _) (hmulβ k _)
    refine (ENNReal.ofReal_le_ofReal hreal).trans ?_
    rw [ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (p := 2 * n * A ^ 2) (by positivity),
      ENNReal.ofReal_mul (p := 2 * A ^ 2) (by positivity),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), eK]
    calc _ ≤ ENNReal.ofReal (2 * n * A ^ 2) *
            ∑ _j : Fin n, (ENNReal.ofReal C1 * ∑ l, tanNormSq S.e s (z.ofLp (singleIdx l))) +
          ENNReal.ofReal (2 * A ^ 2) *
            (ENNReal.ofReal C2 * ∑ l, tanNormSq S.e s (z.ofLp (singleIdx l))) := by
          gcongr with j
          · exact (h15 δ hδ _).trans (hC1' (fun l => z.ofLp (singleIdx l)) j)
          · exact (h15 δ hδ _).trans (hC2' (fun l => z.ofLp (singleIdx l)) 0)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  rw [k2d_tanNormSqForm_one, k2_norm_sq_one,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity)]
  calc _ ≤ ∑ _k : Fin n, ENNReal.ofReal K0 * ∑ l, tanNormSq S.e s (z.ofLp (singleIdx l)) :=
        Finset.sum_le_sum fun k _ => hk k
    _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, mul_assoc]

/-- `[lem:K2-T-bound]` There is `C ≥ 0` independent of `δ > 0` with
`ofReal ‖T̃ z‖² ≤ ofReal C · tanNormSqForm e s z`. For `δ > 0`, `T̃` and `T̃^*` map vectors vanishing
off `H` (resp. `H_η`) to such vectors. -/
theorem lem_18_27_49 {n : ℕ} (S : ShearData n) (p : Cn n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    -- uniform bound
    (∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ z : L2Form n 1,
      ENNReal.ofReal (‖k2Ttilde S s δ z‖ ^ 2) ≤ ENNReal.ofReal C * tanNormSqForm S.e s z) ∧
    -- supports: `H`
    (∀ δ : ℝ, 0 < δ → ∀ z : L2Form n 1, SupportedIn (k2H S p) z →
      SupportedIn (k2H S p) (k2Ttilde S s δ z) ∧
        SupportedIn (k2H S p) (k2TtildeStar S s δ z)) ∧
    -- supports: `H_η`
    (∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ z : L2Form n 1, SupportedIn (k2Heta S p η) z →
      SupportedIn (k2Heta S p η) (k2Ttilde S s δ z) ∧
        SupportedIn (k2Heta S p η) (k2TtildeStar S s δ z)) := by
  refine ⟨k49_bound S hs0 hs1, fun δ hδ z hz => ?_, fun δ hδ η _ z hz => ?_⟩
  · exact k49_slab S hs0 hs1 hδ measurableSet_Iio z hz
  · exact k49_slab S hs0 hs1 hδ measurableSet_Iic z hz

end CConvexGromov.Paper
