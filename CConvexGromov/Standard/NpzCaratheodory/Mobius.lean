import CConvexGromov.Standard.NpzCaratheodory.Basic

/-!
# Disc automorphisms `w ↦ (w - a) / (1 - ā w)`

Elementary facts used by the Koebe square-root step for the Nikolov–Pflug–Zwonek Carathéodory estimate.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.NpzCaratheodory

open Metric Set ComplexConjugate

/-- The disc automorphism `w ↦ (w - a) / (1 - ā w)`. -/
noncomputable def mob (a w : ℂ) : ℂ := (w - a) / (1 - conj a * w)

lemma mob_den_ne {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : 1 - conj a * w ≠ 0 := by
  intro h
  have h1 : conj a * w = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖conj a * w‖ = 1 := by rw [h1, norm_one]
  rw [norm_mul, RCLike.norm_conj] at h2
  have h3 := mul_le_mul_of_nonneg_left hw.le (norm_nonneg a)
  linarith

lemma mob_norm_identity (a w : ℂ) :
    ‖1 - conj a * w‖ ^ 2 - ‖w - a‖ ^ 2 = (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
    Complex.one_im]
  ring

lemma mob_mem_ball {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : mob a w ∈ ball (0 : ℂ) 1 := by
  have hd := mob_den_ne ha hw
  rw [mem_ball_zero_iff, mob, norm_div, div_lt_one (norm_pos_iff.mpr hd)]
  have hid := mob_norm_identity a w
  have hpos : 0 < (1 - ‖a‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    apply mul_pos <;> nlinarith [norm_nonneg a, norm_nonneg w]
  exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) (by linarith)

lemma mob_injOn {a : ℂ} (ha : ‖a‖ < 1) : InjOn (mob a) (ball 0 1) := by
  intro w1 h1 w2 h2 h
  have d1 := mob_den_ne ha (mem_ball_zero_iff.mp h1)
  have d2 := mob_den_ne ha (mem_ball_zero_iff.mp h2)
  have d0 := mob_den_ne ha ha
  unfold mob at h
  rw [div_eq_div_iff d1 d2] at h
  have hk : (w1 - w2) * (1 - conj a * a) = 0 := by linear_combination h
  rcases mul_eq_zero.mp hk with h3 | h3
  · exact sub_eq_zero.mp h3
  · exact absurd h3 d0

lemma mob_hasDerivAt {a w : ℂ} (hd : 1 - conj a * w ≠ 0) :
    HasDerivAt (mob a) ((1 - conj a * a) / (1 - conj a * w) ^ 2) w := by
  have h1 : HasDerivAt (fun w : ℂ => w - a) 1 w := (hasDerivAt_id w).sub_const a
  have h2 : HasDerivAt (fun w : ℂ => 1 - conj a * w) (-(conj a)) w := by
    simpa using ((hasDerivAt_id w).const_mul (conj a)).const_sub 1
  have h3 := h1.div h2 hd
  have h4 : (1 * (1 - conj a * w) - (w - a) * -(conj a)) / (1 - conj a * w) ^ 2 =
      (1 - conj a * a) / (1 - conj a * w) ^ 2 := by
    congr 1
    ring
  rw [h4] at h3
  exact h3

lemma mob_self (a : ℂ) : mob a a = 0 := by simp [mob]

lemma mob_eq_zero_iff {a w : ℂ} (ha : ‖a‖ < 1) (hw : ‖w‖ < 1) : mob a w = 0 ↔ w = a := by
  have hd := mob_den_ne ha hw
  rw [mob, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact sub_eq_zero.mp h
    · exact absurd h hd
  · intro h
    exact Or.inl (sub_eq_zero.mpr h)

lemma one_sub_conj_mul_self (a : ℂ) : (1 : ℂ) - conj a * a = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  push_cast
  ring

/-- Composition of an injective holomorphic map into the disc with the disc automorphism that
moves `q p` to `0`: the result is a disc embedding, and the derivative at `p` is divided by
`1 - |q p|²`. -/
lemma isDiscEmbedding_mob_comp {U : Set ℂ} (hUo : IsOpen U) {q : ℂ → ℂ}
    (hq : DifferentiableOn ℂ q U) (hqm : MapsTo q U (ball 0 1)) (hqi : InjOn q U)
    (hqd : ∀ z ∈ U, deriv q z ≠ 0) {p : ℂ} (hp : p ∈ U) :
    IsDiscEmbedding U p (fun z => mob (q p) (q z)) ∧
      ‖deriv (fun z => mob (q p) (q z)) p‖ * (1 - ‖q p‖ ^ 2) = ‖deriv q p‖ := by
  have ha : ‖q p‖ < 1 := mem_ball_zero_iff.mp (hqm hp)
  have hlt : 0 < 1 - ‖q p‖ ^ 2 := by nlinarith [norm_nonneg (q p)]
  have hd0 : (1 : ℂ) - conj (q p) * q p ≠ 0 := mob_den_ne ha ha
  have hder : ∀ z ∈ U, HasDerivAt (fun z => mob (q p) (q z))
      ((1 - conj (q p) * q p) / (1 - conj (q p) * q z) ^ 2 * deriv q z) z := by
    intro z hz
    have hw : ‖q z‖ < 1 := mem_ball_zero_iff.mp (hqm hz)
    have hqz : HasDerivAt q (deriv q z) z :=
      (hq.differentiableAt (hUo.mem_nhds hz)).hasDerivAt
    exact (mob_hasDerivAt (mob_den_ne ha hw)).comp z hqz
  refine ⟨⟨fun z hz => (hder z hz).differentiableAt.differentiableWithinAt,
    fun z hz => mob_mem_ball ha (mem_ball_zero_iff.mp (hqm hz)),
    fun z1 h1 z2 h2 h => hqi h1 h2 (mob_injOn ha (hqm h1) (hqm h2) h),
    mob_self _, fun z hz => ?_⟩, ?_⟩
  · rw [(hder z hz).deriv]
    have hw : ‖q z‖ < 1 := mem_ball_zero_iff.mp (hqm hz)
    exact mul_ne_zero (div_ne_zero hd0 (pow_ne_zero 2 (mob_den_ne ha hw))) (hqd z hz)
  · rw [(hder p hp).deriv, norm_mul, norm_div, norm_pow, one_sub_conj_mul_self,
      Complex.norm_real, Real.norm_of_nonneg hlt.le]
    field_simp

end CConvexGromov.Standard.NpzCaratheodory
