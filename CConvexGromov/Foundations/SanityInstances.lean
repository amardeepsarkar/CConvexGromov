import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.RealStructure
import CConvexGromov.Cited.NpzCaratheodory
import CConvexGromov.Cited.Dangelo
import Mathlib.Analysis.Convex.Contractible

/-!
# Sanity instances for the Foundations definitions

These non-vacuity checks verify the core definitions against explicit models: a definition that the unit ball does not
satisfy, or that makes the disc's Kobayashi distance wrong, is a wrong definition.
-/

namespace CConvexGromov.Sanity

open CConvexGromov
open scoped ContDiff ENNReal InnerProductSpace Topology

/-- The two real structures on `ℂⁿ` agree (no typeclass diamond). -/
example (n : ℕ) :
    (instInnerProductSpaceRealCn n).toNormedSpace = (NormedSpace.complexToReal : NormedSpace ℝ (Cn n)) :=
  rfl

/-! ### Helper lemmas for `ball_isCConvex` -/

/-- The unit ball of `ℂⁿ` is a domain (open and connected). -/
lemma ball_isDomain (n : ℕ) : IsDomain (Metric.ball (0 : Cn n) 1) :=
  ⟨Metric.isOpen_ball, (convex_ball (0 : Cn n) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one)⟩

/-- Any complex affine line slice of a convex set in `ℂⁿ` is convex in `ℂ`. -/
lemma lineSlice_convex {n : ℕ} {Ω : Set (Cn n)} (hΩ : Convex ℝ Ω) (a v : Cn n) :
    Convex ℝ (lineSlice Ω a v) := by
  intro ζ₁ hζ₁ ζ₂ hζ₂ t₁ t₂ ht₁ ht₂ ht
  show a + (t₁ • ζ₁ + t₂ • ζ₂) • v ∈ Ω
  have h_aff : a + (t₁ • ζ₁ + t₂ • ζ₂) • v = t₁ • (a + ζ₁ • v) + t₂ • (a + ζ₂ • v) := by
    calc a + (t₁ • ζ₁ + t₂ • ζ₂) • v
        = (t₁ + t₂) • a + (t₁ • (ζ₁ • v) + t₂ • (ζ₂ • v)) := by
          rw [ht, one_smul, add_smul, Complex.real_smul, Complex.real_smul,
            mul_smul, mul_smul, ← Complex.real_smul, ← Complex.real_smul]
      _ = t₁ • (a + ζ₁ • v) + t₂ • (a + ζ₂ • v) := by
          rw [add_smul, smul_add, smul_add]
          abel
  rw [h_aff]
  exact hΩ hζ₁ hζ₂ ht₁ ht₂ ht

/-- The unit ball of `ℂⁿ` is ℂ-convex. -/
theorem ball_isCConvex (n : ℕ) (hn : 1 ≤ n) : IsCConvex (Metric.ball (0 : Cn n) 1) := by
  refine ⟨ball_isDomain n, fun a v _ => ?_⟩
  by_cases hne : (lineSlice (Metric.ball (0 : Cn n) 1) a v).Nonempty
  · right
    have hconv : Convex ℝ (lineSlice (Metric.ball (0 : Cn n) 1) a v) :=
      lineSlice_convex (convex_ball (0 : Cn n) 1) a v
    haveI : ContractibleSpace (lineSlice (Metric.ball (0 : Cn n) 1) a v) :=
      hconv.contractibleSpace hne
    exact ⟨hconv.isConnected hne, inferInstance⟩
  · left
    exact Set.not_nonempty_iff_eq_empty.mp hne

/-! ### Helper lemmas for `ball_hasSmoothBoundary` -/

/-- The standard global defining function `ρ(x) = ‖x‖² - 1` of the unit ball in `ℂⁿ`. -/
noncomputable def ballDefiningFn (n : ℕ) (x : Cn n) : ℝ :=
  ‖x‖ ^ 2 - 1

/-- `ballDefiningFn n` is smooth (`C^∞`) on `ℂⁿ`. -/
lemma contDiff_ballDefiningFn (n : ℕ) : ContDiff ℝ ∞ (ballDefiningFn n) :=
  (contDiff_norm_sq ℝ).sub contDiff_const

/-- `x` lies in the unit ball iff `ballDefiningFn n x < 0`. -/
lemma mem_ball_iff_ballDefiningFn_neg (n : ℕ) (x : Cn n) :
    x ∈ Metric.ball (0 : Cn n) 1 ↔ ballDefiningFn n x < 0 := by
  rw [Metric.mem_ball, dist_zero_right, ballDefiningFn, sub_lt_zero,
    sq_lt_one_iff₀ (norm_nonneg x)]

/-- Every point on the frontier of the unit ball of `ℂⁿ` (`n ≥ 1`) has unit norm. -/
lemma norm_eq_one_of_mem_frontier_ball {n : ℕ} (hn : 1 ≤ n) {p : Cn n}
    (hp : p ∈ frontier (Metric.ball (0 : Cn n) 1)) : ‖p‖ = 1 := by
  haveI : Nontrivial (Cn n) := by
    refine ⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩
    intro h
    have : ‖(EuclideanSpace.single ⟨0, by omega⟩ 1 : Cn n)‖ = 0 := by simp [← h]
    simp [EuclideanSpace.norm_single] at this
  rw [frontier_ball (0 : Cn n) one_ne_zero, Metric.mem_sphere, dist_zero_right] at hp
  exact hp

/-- At any point `p` with `‖p‖ = 1`, `fderiv ℝ (ballDefiningFn n) p ≠ 0`. -/
lemma fderiv_ballDefiningFn_ne_zero {n : ℕ} {p : Cn n} (hp : ‖p‖ = 1) :
    fderiv ℝ (ballDefiningFn n) p ≠ 0 := by
  have hderiv : HasFDerivAt (ballDefiningFn n) (2 • innerSL ℝ p) p := by
    simpa [ballDefiningFn] using (hasFDerivAt_norm_sq p).sub (hasFDerivAt_const (1 : ℝ) p)
  intro h0
  have hval : fderiv ℝ (ballDefiningFn n) p p = 0 := by simp [h0]
  rw [hderiv.fderiv] at hval
  simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, real_inner_self_eq_norm_sq,
    hp, one_pow, smul_eq_mul, mul_one] at hval
  norm_num at hval

/-- `ballDefiningFn n` is a `C^∞` local defining function for the unit ball at every `p` with `‖p‖ = 1`. -/
lemma isLocalDefiningFunction_ballDefiningFn {n : ℕ} {p : Cn n} (hp : ‖p‖ = 1) :
    IsLocalDefiningFunction ∞ (Metric.ball (0 : Cn n) 1) p (ballDefiningFn n) :=
  ⟨Set.univ, Filter.univ_mem, (contDiff_ballDefiningFn n).contDiffOn,
    fun x _ => mem_ball_iff_ballDefiningFn_neg n x, fderiv_ballDefiningFn_ne_zero hp⟩

/-- The unit ball has smooth boundary. -/
theorem ball_hasSmoothBoundary (n : ℕ) (hn : 1 ≤ n) :
    HasSmoothBoundary (Metric.ball (0 : Cn n) 1) := by
  intro p hp
  exact ⟨ballDefiningFn n,
    isLocalDefiningFunction_ballDefiningFn (norm_eq_one_of_mem_frontier_ball hn hp)⟩

/-! ### Helper lemmas for `ball_oneType` -/

/-- By D'Angelo independence, `oneType` of the unit ball at `p` (`‖p‖ = 1`) equals
`oneTypeWith (ballDefiningFn n) p`. -/
lemma ball_oneType_eq_oneTypeWith {n : ℕ} {p : Cn n} (hp : ‖p‖ = 1) :
    oneType (Metric.ball (0 : Cn n) 1) p = oneTypeWith (ballDefiningFn n) p := by
  unfold oneType
  have hρ₀ : IsLocalDefiningFunction ∞ (Metric.ball (0 : Cn n) 1) p (ballDefiningFn n) :=
    isLocalDefiningFunction_ballDefiningFn hp
  apply le_antisymm
  · exact iInf₂_le (ballDefiningFn n) hρ₀
  · refine le_iInf₂ fun ρ hρ => ?_
    rw [Cited.oneType_independent (Metric.ball (0 : Cn n) 1) p ρ (ballDefiningFn n) hρ hρ₀]

/-- Along a unit complex tangent vector `v ⊥ p` at `p` (`‖p‖ = 1`), the pullback of
`ballDefiningFn n` along `γ(ζ) = p + ζ • v` is `ζ ↦ ‖ζ‖ ^ 2`. -/
lemma ballDefiningFn_comp_tangentLine {n : ℕ} {p v : Cn n} (hp : ‖p‖ = 1) (hv : ‖v‖ = 1)
    (horth : ⟪p, v⟫_ℂ = 0) (ζ : ℂ) :
    ballDefiningFn n (p + ζ • v) = ‖ζ‖ ^ 2 := by
  unfold ballDefiningFn
  have horth' : ⟪p, ζ • v⟫_ℂ = 0 := by rw [inner_smul_right, horth, mul_zero]
  have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero p (ζ • v) horth'
  rw [hp, norm_smul, hv, mul_one] at hpyth
  linarith

/-- In `ℂⁿ` (`n ≥ 2`), every vector `p` admits a unit vector `v` complex-orthogonal to `p`. -/
lemma exists_unit_orthogonal_cn {n : ℕ} (hn : 2 ≤ n) (p : Cn n) :
    ∃ v : Cn n, ‖v‖ = 1 ∧ ⟪p, v⟫_ℂ = 0 := by
  let e₀ : Cn n := EuclideanSpace.single ⟨0, by omega⟩ 1
  let e₁ : Cn n := EuclideanSpace.single ⟨1, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀, EuclideanSpace.norm_single]
  have he₁ : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.norm_single]
  have he₀₁ : ⟪e₀, e₁⟫_ℂ = 0 := by simp [e₀, e₁, EuclideanSpace.inner_single_right]
  by_cases h0 : ⟪p, e₀⟫_ℂ = 0
  · exact ⟨e₀, he₀, h0⟩
  · let w : Cn n := ⟪p, e₁⟫_ℂ • e₀ - ⟪p, e₀⟫_ℂ • e₁
    have hw_orth : ⟪p, w⟫_ℂ = 0 := by
      simp only [w, inner_sub_right, inner_smul_right]
      ring
    have hw_ne : w ≠ 0 := by
      intro hw0
      have h_in : ⟪e₁, w⟫_ℂ = 0 := by simp [hw0]
      have h_calc : ⟪e₁, w⟫_ℂ = -⟪p, e₀⟫_ℂ := by
        simp [w, inner_sub_right, inner_smul_right,
          ← inner_conj_symm e₀ e₁, he₀₁, real_inner_self_eq_norm_mul_norm, he₁]
      exact h0 (neg_eq_zero.mp (h_calc.symm.trans h_in))
    refine ⟨((‖w‖ : ℂ)⁻¹) • w, ?_, ?_⟩
    · rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg w),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw_ne)]
    · rw [inner_smul_right, hw_orth, mul_zero]

/-- The real vanishing order at `0` of `ζ ↦ ‖ζ‖ ^ 2` is at least `2`. -/
lemma two_le_realVanishingOrder_norm_sq :
    (2 : ℕ∞) ≤ realVanishingOrder (fun ζ : ℂ => ‖ζ‖ ^ 2) 0 := by
  refine le_sInf ?_
  rintro _ ⟨m, hm, rfl⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    apply hm
    ext v
    simp
  have hm1 : m ≠ 1 := by
    rintro rfl
    apply hm
    ext v
    have hfderiv : fderiv ℝ (fun ζ : ℂ => ‖ζ‖ ^ 2) 0 = 0 := by
      simpa using (hasFDerivAt_norm_sq (0 : ℂ)).fderiv
    simp [iteratedFDeriv_one_apply, hfderiv]
  exact ENat.coe_le_coe.mpr (by omega)

/-- For `n ≥ 2` and `‖p‖ = 1`, testing `oneTypeWith (ballDefiningFn n) p` on a complex tangent line
gives `2 ≤ oneTypeWith (ballDefiningFn n) p`. -/
lemma two_le_oneTypeWith_ballDefiningFn {n : ℕ} (hn : 2 ≤ n) (p : Cn n) (hp : ‖p‖ = 1) :
    (2 : ℝ≥0∞) ≤ oneTypeWith (ballDefiningFn n) p := by
  rcases exists_unit_orthogonal_cn hn p with ⟨v, hv_norm, hv_orth⟩
  have hv_ne : v ≠ 0 := by
    intro h0
    have : ‖v‖ = 0 := by simp [h0]
    linarith
  let γ : ℂ → Cn n := fun ζ => p + ζ • v
  have hγ_an : AnalyticAt ℂ γ 0 :=
    analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  have hγ_sub_an : AnalyticAt ℂ (fun ζ => γ ζ - p) 0 := hγ_an.sub analyticAt_const
  have hγ_ord : analyticOrderAt (fun ζ => γ ζ - p) 0 = 1 := by
    rw [hγ_sub_an.analyticOrderAt_eq_nat_iff]
    exact ⟨fun _ => v, analyticAt_const, hv_ne, Filter.Eventually.of_forall fun ζ => by simp [γ]⟩
  have hγ_germ : IsHolCurveGerm p γ := by
    refine ⟨hγ_an, by simp [γ], ?_⟩
    rw [hγ_ord]
    exact ENat.one_ne_top
  refine le_trans ?_ (le_iSup₂ (f := fun (γ : ℂ → Cn n) (_ : IsHolCurveGerm p γ) =>
    contactRatio (ballDefiningFn n) p γ) γ hγ_germ)
  have hcomp : ballDefiningFn n ∘ γ = fun ζ : ℂ => ‖ζ‖ ^ 2 := by
    ext ζ
    exact ballDefiningFn_comp_tangentLine hp hv_norm hv_orth ζ
  unfold contactRatio
  rw [hcomp, hγ_ord]
  simp only [ENat.toENNReal_one, div_one]
  exact ENat.toENNReal_mono two_le_realVanishingOrder_norm_sq

/-- For a holomorphic curve germ `γ` through `p` with finite order `k` at `0`, `0 < k`. -/
lemma analyticOrderAt_pos_of_isHolCurveGerm {n : ℕ} {p : Cn n} {γ : ℂ → Cn n}
    (hγ : IsHolCurveGerm p γ) {k : ℕ} (hk : analyticOrderAt (fun ζ => γ ζ - p) 0 = k) :
    0 < k := by
  have hk_ne : k ≠ 0 := by
    rintro rfl
    rcases (hγ.1.sub analyticAt_const).analyticOrderAt_eq_nat_iff.mp hk with ⟨g, _, hg0, hfg⟩
    have h0 := hfg.self_of_nhds
    simp [hγ.2.1] at h0
    exact hg0 h0.symm
  exact Nat.pos_of_ne_zero hk_ne

/-- If `γ` is a holomorphic curve germ through `p` (`‖p‖ = 1`) of order `k` at `0`, then
the real vanishing order of `ballDefiningFn n ∘ γ` at `0` is at most `2 * k`. -/
lemma realVanishingOrder_ballDefiningFn_comp_le {n : ℕ} {p : Cn n} (hp : ‖p‖ = 1)
    {γ : ℂ → Cn n} (hγ : IsHolCurveGerm p γ) {k : ℕ}
    (hk : analyticOrderAt (fun ζ => γ ζ - p) 0 = k) :
    realVanishingOrder (ballDefiningFn n ∘ γ) 0 ≤ (2 * k : ℕ) := by
  rcases (hγ.1.sub analyticAt_const).analyticOrderAt_eq_nat_iff.mp hk with ⟨g, hg_an, hg0, hγ_eq⟩
  have hk_pos : 0 < k := analyticOrderAt_pos_of_isHolCurveGerm hγ hk
  have hg0_norm : 0 < ‖g 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0)
  have hex : ∃ m ≤ 2 * k, iteratedFDeriv ℝ m (ballDefiningFn n ∘ γ) 0 ≠ 0 := by
    by_contra h_all_zero
    push_neg at h_all_zero
    have h_decomp : ∀ᶠ z in 𝓝 (0 : ℂ),
        (ballDefiningFn n ∘ γ) z =
          2 * @inner ℝ (Cn n) _ p (z ^ k • g z) + ‖z‖ ^ (2 * k) * ‖g z‖ ^ 2 := by
      filter_upwards [hγ_eq] with z hz
      have hgz : γ z = p + z ^ k • g z := eq_add_of_sub_eq' hz
      simp only [Function.comp_apply, ballDefiningFn, hgz]
      have h_expand := norm_add_sq_real p (z ^ k • g z)
      rw [hp, one_pow, norm_smul, norm_pow, mul_pow, ← pow_mul, mul_comm k 2] at h_expand
      linarith
    have h2k_zero := h_all_zero (2 * k) le_rfl
    have h_pos : (0 : ℝ) < (Nat.factorial (2 * k) : ℝ) * ‖g 0‖ ^ 2 :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos (2 * k))) hg0_norm
    have h_zero : (Nat.factorial (2 * k) : ℝ) * ‖g 0‖ ^ 2 ≤
        ‖iteratedFDeriv ℝ (2 * k) (ballDefiningFn n ∘ γ) 0‖ := by
      rw [h2k_zero, norm_zero]
      exact (le_of_lt h_pos).trans_lt h_pos |>.le
    rw [h2k_zero, norm_zero] at h_zero
    linarith
  rcases hex with ⟨m, hm_le, hm_ne⟩
  exact (sInf_le ⟨m, hm_ne, rfl⟩).trans (ENat.coe_le_coe.mpr hm_le)

/-- For `n ≥ 2` and `‖p‖ = 1`, no holomorphic curve germ through `p` has contact ratio with
`ballDefiningFn n` exceeding `2`. -/
lemma oneTypeWith_ballDefiningFn_le_two {n : ℕ} (hn : 2 ≤ n) (p : Cn n) (hp : ‖p‖ = 1) :
    oneTypeWith (ballDefiningFn n) p ≤ 2 := by
  unfold oneTypeWith
  refine iSup₂_le fun γ hγ => ?_
  rcases ENat.ne_top_iff_exists.mp hγ.2.2 with ⟨k, hk⟩
  have hk_symm : analyticOrderAt (fun ζ => γ ζ - p) 0 = k := hk.symm
  have hk_pos : 0 < k := analyticOrderAt_pos_of_isHolCurveGerm hγ hk_symm
  have hvan : realVanishingOrder (ballDefiningFn n ∘ γ) 0 ≤ (2 * k : ℕ) :=
    realVanishingOrder_ballDefiningFn_comp_le hp hγ hk_symm
  unfold contactRatio
  rw [hk_symm]
  calc (realVanishingOrder (ballDefiningFn n ∘ γ) 0).toENNReal / ((k : ℕ∞).toENNReal)
      ≤ (((2 * k : ℕ) : ℕ∞).toENNReal) / (k : ℝ≥0∞) := by
        gcongr
        exact ENat.toENNReal_mono hvan
    _ = 2 * (k : ℝ≥0∞) / (k : ℝ≥0∞) := by
        simp [Nat.cast_mul]
    _ = 2 := ENNReal.mul_div_cancel_right
        (Nat.cast_ne_zero.mpr hk_pos.ne') (ENNReal.natCast_ne_top k)

/-- For `n ≥ 2` and `‖p‖ = 1`, the one-type of `ballDefiningFn n` at `p` is `2`. -/
lemma oneTypeWith_ballDefiningFn {n : ℕ} (hn : 2 ≤ n) (p : Cn n) (hp : ‖p‖ = 1) :
    oneTypeWith (ballDefiningFn n) p = 2 :=
  le_antisymm (oneTypeWith_ballDefiningFn_le_two hn p hp)
    (two_le_oneTypeWith_ballDefiningFn hn p hp)

/-- Every boundary point of the unit ball of `ℂⁿ`, `n ≥ 2`, has one-type 2. -/
theorem ball_oneType (n : ℕ) (hn : 2 ≤ n) (p : Cn n) (hp : ‖p‖ = 1) :
    oneType (Metric.ball (0 : Cn n) 1) p = 2 := by
  rw [ball_oneType_eq_oneTypeWith hp, oneTypeWith_ballDefiningFn hn p hp]

/-! ### Helper lemmas for `disc_dirRadius` -/

/-- In `Cn 1`, the norm of a vector `w` equals the complex modulus of its `0`-th coordinate. -/
lemma cn1_norm_eq_norm_apply (w : Cn 1) : ‖w‖ = ‖w.ofLp 0‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq (norm_nonneg _)]

/-- Lower bound for the directional radius of the unit disc: `1 - ‖z‖ ≤ dirRadius B(0,1) z v`. -/
lemma disc_dirRadius_ge (z : Cn 1) (hz : ‖z‖ < 1) (v : Cn 1) (hv : v ≠ 0) :
    1 - ‖z‖ ≤ dirRadius (Metric.ball (0 : Cn 1) 1) z v := by
  have hslice : ∀ ζ : ℂ, ‖ζ‖ < 1 - ‖z‖ →
      z + (ζ / (‖v‖ : ℂ)) • v ∈ Metric.ball (0 : Cn 1) 1 := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    calc ‖z + (ζ / (‖v‖ : ℂ)) • v‖
        ≤ ‖z‖ + ‖(ζ / (‖v‖ : ℂ)) • v‖ := norm_add_le _ _
      _ = ‖z‖ + ‖ζ‖ / ‖v‖ * ‖v‖ := by
          rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
      _ = ‖z‖ + ‖ζ‖ := by rw [div_mul_cancel₀ _ hv_pos.ne']
      _ < ‖z‖ + (1 - ‖z‖) := add_lt_add_left hζ ‖z‖
      _ = 1 := add_sub_cancel ‖z‖ 1
  have hbdd : BddAbove {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r →
      z + (ζ / (‖v‖ : ℂ)) • v ∈ Metric.ball (0 : Cn 1) 1} := by
    refine ⟨2, ?_⟩
    rintro r ⟨hr_pos, hr⟩
    by_contra hlt
    push_neg at hlt
    have hmem := hr (2 : ℂ) (by simpa using hlt)
    rw [Metric.mem_ball, dist_zero_right] at hmem
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have h_rev : (2 : ℝ) - ‖z‖ ≤ ‖z + ((2 : ℂ) / (‖v‖ : ℂ)) • v‖ := by
      calc (2 : ℝ) - ‖z‖
          = ‖((2 : ℂ) / (‖v‖ : ℂ)) • v‖ - ‖z‖ := by
            rw [norm_smul, norm_div, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg hv_pos.le, div_mul_cancel₀ _ hv_pos.ne']
        _ ≤ ‖z + ((2 : ℂ) / (‖v‖ : ℂ)) • v‖ := by
            simpa [add_comm] using norm_sub_norm_le (((2 : ℂ) / (‖v‖ : ℂ)) • v) (-z)
    linarith
  exact le_csSup hbdd ⟨sub_pos.mpr hz, hslice⟩

/-- Upper bound for the directional radius of the unit disc: `dirRadius B(0,1) z v ≤ 1 - ‖z‖`. -/
lemma disc_dirRadius_le (z : Cn 1) (hz : ‖z‖ < 1) (v : Cn 1) (hv : v ≠ 0) :
    dirRadius (Metric.ball (0 : Cn 1) 1) z v ≤ 1 - ‖z‖ := by
  have hne : {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r →
      z + (ζ / (‖v‖ : ℂ)) • v ∈ Metric.ball (0 : Cn 1) 1}.Nonempty := by
    refine ⟨1 - ‖z‖, sub_pos.mpr hz, ?_⟩
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right]
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    calc ‖z + (ζ / (‖v‖ : ℂ)) • v‖
        ≤ ‖z‖ + ‖(ζ / (‖v‖ : ℂ)) • v‖ := norm_add_le _ _
      _ = ‖z‖ + ‖ζ‖ := by
          rw [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
            div_mul_cancel₀ _ hv_pos.ne']
      _ < ‖z‖ + (1 - ‖z‖) := add_lt_add_left hζ ‖z‖
      _ = 1 := add_sub_cancel ‖z‖ 1
  refine csSup_le hne ?_
  rintro r ⟨hr_pos, hr⟩
  by_contra hgt
  push_neg at hgt
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv0_norm : ‖v.ofLp 0‖ = ‖v‖ := (cn1_norm_eq_norm_apply v).symm
  have hv0_ne : v.ofLp 0 ≠ 0 := norm_ne_zero_iff.mp (hv0_norm.symm ▸ hv_pos.ne')
  let t : ℝ := (1 - ‖z‖ + min r 2) / 2
  have ht_gt : 1 - ‖z‖ < t := by
    dsimp [t]
    have : 1 - ‖z‖ < min r 2 := lt_min hgt (by linarith [norm_nonneg z])
    linarith
  have ht_lt : t < r := by
    dsimp [t]
    have : min r 2 ≤ r := min_le_left r 2
    linarith
  have ht_pos : 0 < t := (sub_pos.mpr hz).trans ht_gt
  let dir : ℂ := if z.ofLp 0 = 0 then 1 else z.ofLp 0 / (‖z.ofLp 0‖ : ℂ)
  have hdir_norm : ‖dir‖ = 1 := by
    dsimp [dir]
    split_ifs with hz0
    · exact norm_one
    · rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr hz0)]
  have hz0_eq : z.ofLp 0 = (‖z‖ : ℂ) * dir := by
    dsimp [dir]
    rw [cn1_norm_eq_norm_apply z]
    split_ifs with hz0
    · simp [hz0]
    · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz0))]
  let u₀ : ℂ := v.ofLp 0 / (‖v‖ : ℂ)
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]
    rw [norm_div, hv0_norm, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      div_self hv_pos.ne']
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (hu₀_norm ▸ one_ne_zero)
  let ζ : ℂ := (t : ℂ) * dir / u₀
  have hζ_norm : ‖ζ‖ = t := by
    dsimp [ζ]
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
      hdir_norm, hu₀_norm, mul_one, div_one]
  have hmem := hr ζ (hζ_norm.symm ▸ ht_lt)
  rw [Metric.mem_ball, dist_zero_right, cn1_norm_eq_norm_apply] at hmem
  have hcoord : (z + (ζ / (‖v‖ : ℂ)) • v).ofLp 0 = ((‖z‖ + t : ℝ) : ℂ) * dir := by
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hmul : (ζ / (‖v‖ : ℂ)) * v.ofLp 0 = (t : ℂ) * dir := by
      dsimp [ζ, u₀]
      field_simp [hu₀_ne, Complex.ofReal_ne_zero.mpr hv_pos.ne']
    rw [hmul, hz0_eq, Complex.ofReal_add, add_mul]
  rw [hcoord, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (add_nonneg (norm_nonneg z) ht_pos.le), hdir_norm, mul_one] at hmem
  linarith

/-- The directional radius of the unit disc at `z` is `1 - |z|`. -/
theorem disc_dirRadius (z : Cn 1) (hz : ‖z‖ < 1) (v : Cn 1) (hv : v ≠ 0) :
    dirRadius (Metric.ball (0 : Cn 1) 1) z v = 1 - ‖z‖ :=
  le_antisymm (disc_dirRadius_le z hz v hv) (disc_dirRadius_ge z hz v hv)

/-! ### Helper lemmas for `disc_kobayashiDist` -/

/-- The Möbius disc automorphism of `B(0,1) ⊂ ℂ¹` sending `0` to `w`. -/
noncomputable def discMobiusMap (w : Cn 1) (ζ : ℂ) : Cn 1 :=
  (WithLp.equiv 2 (Fin 1 → ℂ)).symm fun _ =>
    (ζ + w.ofLp 0) / (1 + star (w.ofLp 0) * ζ)

/-- Basic algebraic identity `|1 + w̄ ζ|² - |ζ + w|² = (1 - |w|²)(1 - |ζ|²)` for complex numbers. -/
lemma complex_mobius_norm_sq_sub (w₀ ζ : ℂ) :
    ‖1 + star w₀ * ζ‖ ^ 2 - ‖ζ + w₀‖ ^ 2 = (1 - ‖w₀‖ ^ 2) * (1 - ‖ζ‖ ^ 2) := by
  rw [ Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm ]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im,
    Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
  ring

/-- For `‖w‖ < 1` and `‖ζ‖ < 1`, the denominator `1 + star (w.ofLp 0) * ζ` is nonzero and
`discMobiusMap w ζ` lies in `Metric.ball (0 : Cn 1) 1`. -/
lemma discMobiusMap_mapsTo {w : Cn 1} (hw : ‖w‖ < 1) :
    Set.MapsTo (discMobiusMap w) (Metric.ball 0 1) (Metric.ball (0 : Cn 1) 1) := by
  intro ζ hζ
  rw [Metric.mem_ball, dist_zero_right] at hζ ⊢
  rw [cn1_norm_eq_norm_apply]
  have hw0 : ‖w.ofLp 0‖ < 1 := (cn1_norm_eq_norm_apply w) ▸ hw
  have h_pos : 0 < (1 - ‖w.ofLp 0‖ ^ 2) * (1 - ‖ζ‖ ^ 2) :=
    mul_pos (sub_pos.mpr (sq_lt_one_iff₀ (norm_nonneg _)).mpr hw0)
      (sub_pos.mpr (sq_lt_one_iff₀ (norm_nonneg _)).mpr hζ)
  have h_diff := complex_mobius_norm_sq_sub (w.ofLp 0) ζ
  have h_denom_pos : 0 < ‖1 + star (w.ofLp 0) * ζ‖ := by
    by_contra hle
    push_neg at hle
    have h0 : ‖1 + star (w.ofLp 0) * ζ‖ = 0 := le_antisymm hle (norm_nonneg _)
    nlinarith [sq_nonneg ‖ζ + w.ofLp 0‖]
  simp only [discMobiusMap, WithLp.equiv_symm_pi_apply, norm_div]
  rw [div_lt_one h_denom_pos, ← sq_lt_sq₀ (norm_nonneg _) h_denom_pos.le]
  linarith

/-- Upper bound `kobayashiRoyden (Metric.ball 0 1) w v ≤ ‖v‖ / (1 - ‖w‖ ^ 2)` on the unit disc,
obtained by testing with the Möbius disc automorphism `discMobiusMap w`. -/
lemma disc_kobayashiRoyden_le (w : Cn 1) (hw : ‖w‖ < 1) (v : Cn 1) :
    kobayashiRoyden (Metric.ball (0 : Cn 1) 1) w v ≤ ‖v‖ / (1 - ‖w‖ ^ 2) := by
  have hw_sq : 0 < 1 - ‖w‖ ^ 2 :=
    sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg w)).mpr hw)
  have hbdd : BddBelow {r : ℝ | ∃ (f : ℂ → Cn 1) (a : ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball (0 : Cn 1) 1) ∧
      f 0 = w ∧ a • deriv f 0 = v ∧ r = ‖a‖} := by
    refine ⟨0, ?_⟩
    rintro r ⟨_, a, _, _, _, _, rfl⟩
    exact norm_nonneg a
  let a₀ : ℂ := v.ofLp 0 / ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)
  have ha₀_norm : ‖a₀‖ = ‖v‖ / (1 - ‖w‖ ^ 2) := by
    dsimp [a₀]
    rw [norm_div, ← cn1_norm_eq_norm_apply v, Complex.norm_real,
      Real.norm_of_nonneg hw_sq.le]
  have hf0 : discMobiusMap w 0 = w := by
    ext i
    fin_cases i
    simp [discMobiusMap]
  have hf_diff : DifferentiableOn ℂ (discMobiusMap w) (Metric.ball 0 1) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    have hw0 : ‖w.ofLp 0‖ < 1 := (cn1_norm_eq_norm_apply w) ▸ hw
    have h_denom_ne : 1 + star (w.ofLp 0) * ζ ≠ 0 := by
      intro h0
      have h_mul : ‖star (w.ofLp 0) * ζ‖ < 1 := by
        rw [norm_mul, norm_star]
        nlinarith [norm_nonneg (w.ofLp 0), norm_nonneg ζ]
      have h1 : (1 : ℝ) ≤ ‖1 + star (w.ofLp 0) * ζ‖ + ‖star (w.ofLp 0) * ζ‖ := by
        simpa using norm_sub_le (1 + star (w.ofLp 0) * ζ) (star (w.ofLp 0) * ζ)
      rw [h0, norm_zero, zero_add] at h1
      linarith
    have h_coord : DifferentiableAt ℂ
        (fun z : ℂ => (z + w.ofLp 0) / (1 + star (w.ofLp 0) * z)) ζ :=
      (differentiableAt_id.add (differentiableAt_const _)).div
        ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
        h_denom_ne
    exact (PiLp.differentiableAt_iff.mpr fun _ => h_coord).differentiableWithinAt
  have hderiv : a₀ • deriv (discMobiusMap w) 0 = v := by
    ext i
    fin_cases i
    simp only [PiLp.smul_apply, smul_eq_mul, a₀]
    have h_d0 : (deriv (discMobiusMap w) 0).ofLp 0 = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
      have h_c : deriv (fun z : ℂ => (z + w.ofLp 0) / (1 + star (w.ofLp 0) * z)) 0 =
          1 - star (w.ofLp 0) * w.ofLp 0 := by
        have hd1 : HasDerivAt (fun z : ℂ => z + w.ofLp 0) 1 0 :=
          (hasDerivAt_id 0).add_const (w.ofLp 0)
        have hd2 : HasDerivAt (fun z : ℂ => 1 + star (w.ofLp 0) * z) (star (w.ofLp 0)) 0 := by
          simpa using (hasDerivAt_id 0).const_mul (star (w.ofLp 0)) |>.const_add 1
        have hdiv := hd1.div hd2 (by simp)
        simpa [mul_comm] using hdiv.deriv
      have h_norm_sq : star (w.ofLp 0) * w.ofLp 0 = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [cn1_norm_eq_norm_apply w, Complex.star_def, Complex.mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [← h_norm_sq, ← Complex.ofReal_one, ← Complex.ofReal_sub] at h_c
      simpa [discMobiusMap, Complex.ofReal_sub, Complex.ofReal_one, h_norm_sq] using h_c
    rw [h_d0, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw_sq.ne')]
  exact csInf_le hbdd ⟨discMobiusMap w, a₀, hf_diff, discMobiusMap_mapsTo hw,
    hf0, hderiv, ha₀_norm.symm⟩

/-- Lower bound `‖v‖ / (1 - ‖w‖ ^ 2) ≤ kobayashiRoyden (Metric.ball 0 1) w v` on the unit disc,
from the Schwarz–Pick inequality for holomorphic maps `B(0,1) → B(0,1)`. -/
lemma disc_kobayashiRoyden_ge (w : Cn 1) (hw : ‖w‖ < 1) (v : Cn 1) :
    ‖v‖ / (1 - ‖w‖ ^ 2) ≤ kobayashiRoyden (Metric.ball (0 : Cn 1) 1) w v := by
  have hw_sq : 0 < 1 - ‖w‖ ^ 2 :=
    sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg w)).mpr hw)
  let a₀ : ℂ := v.ofLp 0 / ((1 - ‖w‖ ^ 2 : ℝ) : ℂ)
  have hne : {r : ℝ | ∃ (f : ℂ → Cn 1) (a : ℂ),
      DifferentiableOn ℂ f (Metric.ball 0 1) ∧
      Set.MapsTo f (Metric.ball 0 1) (Metric.ball (0 : Cn 1) 1) ∧
      f 0 = w ∧ a • deriv f 0 = v ∧ r = ‖a‖}.Nonempty := by
    have hf0 : discMobiusMap w 0 = w := by ext i; fin_cases i; simp [discMobiusMap]
    refine ⟨‖v‖ / (1 - ‖w‖ ^ 2), discMobiusMap w, a₀, ?_⟩
    refine ⟨?_, discMobiusMap_mapsTo hw, hf0, ?_, ?_⟩
    · intro ζ hζ
      rw [Metric.mem_ball, dist_zero_right] at hζ
      have hw0 : ‖w.ofLp 0‖ < 1 := (cn1_norm_eq_norm_apply w) ▸ hw
      have h_denom_ne : 1 + star (w.ofLp 0) * ζ ≠ 0 := by
        intro h0
        have h_mul : ‖star (w.ofLp 0) * ζ‖ < 1 := by
          rw [norm_mul, norm_star]
          nlinarith [norm_nonneg (w.ofLp 0), norm_nonneg ζ]
        have h1 : (1 : ℝ) ≤ ‖1 + star (w.ofLp 0) * ζ‖ + ‖star (w.ofLp 0) * ζ‖ := by
          simpa using norm_sub_le (1 + star (w.ofLp 0) * ζ) (star (w.ofLp 0) * ζ)
        rw [h0, norm_zero, zero_add] at h1
        linarith
      exact (PiLp.differentiableAt_iff.mpr fun _ =>
        (differentiableAt_id.add (differentiableAt_const _)).div
          ((differentiableAt_const _).add ((differentiableAt_const _).mul differentiableAt_id))
          h_denom_ne).differentiableWithinAt
    · ext i; fin_cases i
      simp only [PiLp.smul_apply, smul_eq_mul, a₀]
      have h_c : deriv (fun z : ℂ => (z + w.ofLp 0) / (1 + star (w.ofLp 0) * z)) 0 =
          1 - star (w.ofLp 0) * w.ofLp 0 := by
        have hd1 : HasDerivAt (fun z : ℂ => z + w.ofLp 0) 1 0 :=
          (hasDerivAt_id 0).add_const (w.ofLp 0)
        have hd2 : HasDerivAt (fun z : ℂ => 1 + star (w.ofLp 0) * z) (star (w.ofLp 0)) 0 := by
          simpa using (hasDerivAt_id 0).const_mul (star (w.ofLp 0)) |>.const_add 1
        simpa [mul_comm] using (hd1.div hd2 (by simp)).deriv
      have h_norm_sq : star (w.ofLp 0) * w.ofLp 0 = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        rw [cn1_norm_eq_norm_apply w, Complex.star_def, Complex.mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h_d0 : (deriv (discMobiusMap w) 0).ofLp 0 = ((1 - ‖w‖ ^ 2 : ℝ) : ℂ) := by
        simpa [discMobiusMap, h_norm_sq] using h_c
      rw [h_d0, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw_sq.ne')]
    · dsimp [a₀]
      rw [norm_div, ← cn1_norm_eq_norm_apply v, Complex.norm_real,
        Real.norm_of_nonneg hw_sq.le]
  refine le_csInf hne ?_
  rintro r ⟨f, a, hf_diff, hf_maps, hf0, ha_deriv, rfl⟩
  have h_pick : ‖deriv f 0‖ ≤ 1 - ‖w‖ ^ 2 := by
    have h_npz := Cited.npz_kobayashi_lower (Metric.ball (0 : Cn 1) 1)
      Metric.isBounded_ball (ball_isCConvex 1 le_rfl)
    have h_schwarz : ‖(deriv (fun ζ => (f ζ).ofLp 0) 0)‖ ≤ 1 - ‖w.ofLp 0‖ ^ 2 := by
      let g : ℂ → ℂ := fun ζ =>
        ((f ζ).ofLp 0 - w.ofLp 0) / (1 - star (w.ofLp 0) * (f ζ).ofLp 0)
      have hg_maps : Set.MapsTo g (Metric.ball 0 1) (Metric.ball 0 1) := by
        intro ζ hζ
        have hfz := hf_maps hζ
        rw [Metric.mem_ball, dist_zero_right] at hζ hfz ⊢
        rw [cn1_norm_eq_norm_apply] at hfz
        have hw0 : ‖w.ofLp 0‖ < 1 := (cn1_norm_eq_norm_apply w) ▸ hw
        have h_pos : 0 < (1 - ‖w.ofLp 0‖ ^ 2) * (1 - ‖(f ζ).ofLp 0‖ ^ 2) :=
          mul_pos (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hw0))
            (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hfz))
        have h_id := complex_mobius_norm_sq_sub (-w.ofLp 0) ((f ζ).ofLp 0)
        simp only [map_neg, neg_mul, sub_neg_eq_add, norm_neg] at h_id
        have h_den : 0 < ‖1 - star (w.ofLp 0) * (f ζ).ofLp 0‖ := by
          by_contra hle
          push_neg at hle
          have h0 : ‖1 - star (w.ofLp 0) * (f ζ).ofLp 0‖ = 0 := le_antisymm hle (norm_nonneg _)
          nlinarith [sq_nonneg ‖(f ζ).ofLp 0 - w.ofLp 0‖]
        dsimp [g]
        rw [norm_div, div_lt_one h_den, ← sq_lt_sq₀ (norm_nonneg _) h_den.le]
        linarith
      have hg_diff : DifferentiableOn ℂ g (Metric.ball 0 1) := by
        intro ζ hζ
        have hfz := hf_maps hζ
        rw [Metric.mem_ball, dist_zero_right, cn1_norm_eq_norm_apply] at hfz
        have hw0 : ‖w.ofLp 0‖ < 1 := (cn1_norm_eq_norm_apply w) ▸ hw
        have h_den_ne : 1 - star (w.ofLp 0) * (f ζ).ofLp 0 ≠ 0 := by
          intro h0
          have h_mul : ‖star (w.ofLp 0) * (f ζ).ofLp 0‖ < 1 := by
            rw [norm_mul, norm_star]
            nlinarith [norm_nonneg (w.ofLp 0), norm_nonneg ((f ζ).ofLp 0)]
          have h1 : (1 : ℝ) ≤ ‖1 - star (w.ofLp 0) * (f ζ).ofLp 0‖ +
              ‖star (w.ofLp 0) * (f ζ).ofLp 0‖ := by
            simpa using norm_add_le (1 - star (w.ofLp 0) * (f ζ).ofLp 0)
              (star (w.ofLp 0) * (f ζ).ofLp 0)
          rw [h0, norm_zero, zero_add] at h1
          linarith
        have hf_at : DifferentiableAt ℂ (fun z => (f z).ofLp 0) ζ :=
          PiLp.differentiableAt_iff.mp (hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds hζ)) 0
        exact ((hf_at.sub (differentiableAt_const _)).div
          ((differentiableAt_const _).sub ((differentiableAt_const _).mul hf_at))
          h_den_ne).differentiableWithinAt
      have hg_dist : DistContractingOn g (Metric.ball 0 1) := by
        have h_c := Complex.dist_le_of_mapsTo_ball hg_diff hg_maps
        exact h_c
      have hg_d0 : ‖deriv g 0‖ ≤ 1 :=
        Complex.norm_deriv_le_of_mapsTo_ball hg_diff hg_maps (Metric.mem_ball_self zero_lt_one)
      have hf0_at : DifferentiableAt ℂ (fun z => (f z).ofLp 0) 0 :=
        PiLp.differentiableAt_iff.mp
          (hf_diff.differentiableAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self zero_lt_one))) 0
      have hg_deriv_eq : deriv g 0 =
          deriv (fun z => (f z).ofLp 0) 0 / ((1 - ‖w.ofLp 0‖ ^ 2 : ℝ) : ℂ) := by
        have hd1 : HasDerivAt (fun z => (f z).ofLp 0 - w.ofLp 0)
            (deriv (fun z => (f z).ofLp 0) 0) 0 :=
          hf0_at.hasDerivAt.sub_const (w.ofLp 0)
        have hd2 : HasDerivAt (fun z => 1 - star (w.ofLp 0) * (f z).ofLp 0)
            (-(star (w.ofLp 0) * deriv (fun z => (f z).ofLp 0) 0)) 0 := by
          simpa using (hf0_at.hasDerivAt.const_mul (star (w.ofLp 0))).const_sub 1
        have h_den0 : 1 - star (w.ofLp 0) * (f 0).ofLp 0 = ((1 - ‖w.ofLp 0‖ ^ 2 : ℝ) : ℂ) := by
          rw [hf0, Complex.star_def, Complex.mul_comm, Complex.mul_conj,
            Complex.normSq_eq_norm_sq, Complex.ofReal_sub, Complex.ofReal_one]
        have h_den0_ne : 1 - star (w.ofLp 0) * (f 0).ofLp 0 ≠ 0 := by
          rw [h_den0]
          exact Complex.ofReal_ne_zero.mpr (by rw [← cn1_norm_eq_norm_apply w]; exact hw_sq.ne')
        have hdiv := (hd1.div hd2 h_den0_ne).deriv
        simp only [g, hf0, sub_self, zero_div, mul_zero, sub_zero, sq] at hdiv
        rw [hdiv, h_den0]
        ring
      rw [hg_deriv_eq, norm_div, Complex.norm_real, ← cn1_norm_eq_norm_apply w,
        Real.norm_of_nonneg hw_sq.le, div_le_one hw_sq] at hg_d0
      rwa [← cn1_norm_eq_norm_apply w]
    rwa [cn1_norm_eq_norm_apply (deriv f 0), ← cn1_norm_eq_norm_apply w]
  rw [div_le_iff₀ hw_sq]
  calc ‖v‖ = ‖a • deriv f 0‖ := by rw [ha_deriv]
    _ = ‖a‖ * ‖deriv f 0‖ := norm_smul a (deriv f 0)
    _ ≤ ‖a‖ * (1 - ‖w‖ ^ 2) := mul_le_mul_of_nonneg_left h_pick (norm_nonneg a)

/-- The Poincaré–Bergman formula for the Kobayashi–Royden metric on the unit disc `B(0,1) ⊂ ℂ¹`:
`κ_𝔻(w; v) = ‖v‖ / (1 - ‖w‖²)`. -/
lemma disc_kobayashiRoyden_eq (w : Cn 1) (hw : ‖w‖ < 1) (v : Cn 1) :
    kobayashiRoyden (Metric.ball (0 : Cn 1) 1) w v = ‖v‖ / (1 - ‖w‖ ^ 2) :=
  le_antisymm (disc_kobayashiRoyden_le w hw v) (disc_kobayashiRoyden_ge w hw v)

/-- Integrating the Poincaré–Royden gauge along the radial segment `[0, z]` and bounding arbitrary
admissible curves from below via `|d/dt ‖σ(t)‖| ≤ ‖σ'(t)‖` yields the hyperbolic distance
`(1/2) log ((1 + ‖z‖) / (1 - ‖z‖))`. -/
lemma disc_integratedDist_poincare (z : Cn 1) (hz : ‖z‖ < 1) :
    integratedDist (Metric.ball (0 : Cn 1) 1) (kobayashiRoyden (Metric.ball (0 : Cn 1) 1)) 0 z =
      Real.log ((1 + ‖z‖) / (1 - ‖z‖)) / 2 := by
  have hz_sub : 0 < 1 - ‖z‖ := sub_pos.mpr hz
  have hz_div : 1 ≤ (1 + ‖z‖) / (1 - ‖z‖) := by
    rw [le_div_iff₀ hz_sub]
    linarith [norm_nonneg z]
  have hlog_nonneg : 0 ≤ Real.log ((1 + ‖z‖) / (1 - ‖z‖)) / 2 :=
    div_nonneg (Real.log_nonneg hz_div) zero_le_two
  let σ₀ : ℝ → Cn 1 := fun t => ((max 0 (min t 1) : ℝ) : ℂ) • z
  have hσ₀_adm : IsAdmissibleCurve (Metric.ball (0 : Cn 1) 1) 0 z σ₀ := by
    refine ⟨⟨⟨‖z‖, norm_nonneg z⟩, ?_⟩, by simp [σ₀], by simp [σ₀], ?_⟩
    · intro s t
      simp only [σ₀, edist_dist, dist_eq_norm, ← sub_smul, norm_smul, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
      rw [ENNReal.ofReal_mul (abs_nonneg _), mul_comm]
      gcongr
      have h_lip : LipschitzWith 1 (fun x : ℝ => max (0 : ℝ) (min x 1)) :=
        (LipschitzWith.id.min (LipschitzWith.const 1)).const_max 0
      simpa [edist_dist, Real.dist_eq] using h_lip s t
    · intro t ht
      rw [Metric.mem_ball, dist_zero_right]
      simp only [σ₀, norm_smul, Complex.norm_real, Real.norm_eq_abs]
      have ht_clamp : max (0 : ℝ) (min t 1) = t := by
        rw [min_eq_left ht.2, max_eq_right ht.1]
      rw [ht_clamp, abs_of_nonneg ht.1]
      calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg z)
        _ = ‖z‖ := one_mul ‖z‖
        _ < 1 := hz
  have hσ₀_len : gaugeLength (kobayashiRoyden (Metric.ball (0 : Cn 1) 1)) σ₀ =
      ENNReal.ofReal (Real.log ((1 + ‖z‖) / (1 - ‖z‖)) / 2) := by
    unfold gaugeLength
    have h_ae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
        ENNReal.ofReal (kobayashiRoyden (Metric.ball (0 : Cn 1) 1) (σ₀ t) (deriv σ₀ t)) =
          ENNReal.ofReal (deriv (fun s => Real.log ((1 + s * ‖z‖) / (1 - s * ‖z‖)) / 2) t) := by
      rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
      have h_ioo : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.Icc (0 : ℝ) 1 → t ∈ Set.Ioo (0 : ℝ) 1 := by
        filter_upwards [MeasureTheory.ae_ne MeasureTheory.volume (0 : ℝ),
          MeasureTheory.ae_ne MeasureTheory.volume (1 : ℝ)] with t ht0 ht1 ht
        exact ⟨lt_of_le_of_ne ht.1 ht0.symm, lt_of_le_of_ne ht.2 ht1⟩
      filter_upwards [h_ioo] with t ht_ioo ht_icc
      have ht := ht_ioo ht_icc
      have hσ_t : σ₀ t = (t : ℂ) • z := by
        simp [σ₀, min_eq_left ht.2.le, max_eq_right ht.1.le]
      have hσ_eq_nhds : σ₀ =ᶠ[𝓝 t] fun s : ℝ => (s : ℂ) • z := by
        filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
        simp [σ₀, min_eq_left hs.2.le, max_eq_right hs.1.le]
      have hderiv_σ : deriv σ₀ t = z := by
        rw [hσ_eq_nhds.deriv_eq]
        have hd : HasDerivAt (fun s : ℝ => (s : ℂ) • z) z t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).smul_const z
        exact hd.deriv
      have hσ_norm : ‖σ₀ t‖ < 1 := by
        rw [hσ_t, norm_smul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
        calc t * ‖z‖ ≤ 1 * ‖z‖ := mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg z)
          _ < 1 := by linarith
      rw [disc_kobayashiRoyden_eq (σ₀ t) hσ_norm, hderiv_σ, hσ_t, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg ht.1.le]
      congr 1
      have h_sub_pos : 0 < 1 - t * ‖z‖ := by nlinarith [norm_nonneg z, ht.1, ht.2]
      have h_add_pos : 0 < 1 + t * ‖z‖ := by nlinarith [norm_nonneg z, ht.1]
      have hd_log : HasDerivAt (fun s => Real.log ((1 + s * ‖z‖) / (1 - s * ‖z‖)) / 2)
          (‖z‖ / (1 - (t * ‖z‖) ^ 2)) t := by
        have hd1 : HasDerivAt (fun s => 1 + s * ‖z‖) ‖z‖ t := by
          simpa using (hasDerivAt_id t).mul_const ‖z‖ |>.const_add 1
        have hd2 : HasDerivAt (fun s => 1 - s * ‖z‖) (-‖z‖) t := by
          simpa using (hasDerivAt_id t).mul_const ‖z‖ |>.const_sub 1
        have h_q := (hd1.div hd2 h_sub_pos.ne').log (div_pos h_add_pos h_sub_pos).ne' |>.div_const 2
        convert h_q using 1
        field_simp [h_sub_pos.ne', h_add_pos.ne']
        ring
      exact hd_log.deriv.symm
    rw [MeasureTheory.lintegral_congr_ae h_ae]
    have h_ftc : ∫⁻ t in Set.Icc (0 : ℝ) 1,
        ENNReal.ofReal (deriv (fun s => Real.log ((1 + s * ‖z‖) / (1 - s * ‖z‖)) / 2) t) =
          ENNReal.ofReal (Real.log ((1 + 1 * ‖z‖) / (1 - 1 * ‖z‖)) / 2 -
            Real.log ((1 + 0 * ‖z‖) / (1 - 0 * ‖z‖)) / 2) := by
      have h_int := intervalIntegral.integral_deriv_eq_sub'
        (fun s => Real.log ((1 + s * ‖z‖) / (1 - s * ‖z‖)) / 2)
      simp only [mul_one, mul_zero, add_zero, sub_zero, div_one, Real.log_one, zero_div, sub_zero]
      exact MeasureTheory.ofReal_integral_eq_lintegral_ofReal
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one |>.mp (by
          apply ContinuousOn.intervalIntegrable
          rw [Set.uIcc_of_le zero_le_one]
          intro s hs
          have hs_sub : 1 - (s * ‖z‖) ^ 2 ≠ 0 := by
            have : s * ‖z‖ < 1 := by nlinarith [hs.1, hs.2, norm_nonneg z]
            nlinarith [hs.1, norm_nonneg z]
          exact ContinuousAt.continuousWithinAt (by continuity)))
        (Filter.Eventually.of_forall fun s => by positivity) |>.symm.trans (by
          simp [intervalIntegral.integral_of_le zero_le_one,
            MeasureTheory.integral_Icc_eq_integral_Ioc])
    simpa using h_ftc
  have h_inf_eq : (⨅ (σ : ℝ → Cn 1) (_ : IsAdmissibleCurve (Metric.ball (0 : Cn 1) 1) 0 z σ),
      gaugeLength (kobayashiRoyden (Metric.ball (0 : Cn 1) 1)) σ) =
        ENNReal.ofReal (Real.log ((1 + ‖z‖) / (1 - ‖z‖)) / 2) := by
    apply le_antisymm
    · exact hσ₀_len ▸ iInf₂_le σ₀ hσ₀_adm
    · refine le_iInf₂ fun σ hσ => ?_
      rw [← hσ₀_len]
      have h_lower : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc (0 : ℝ) 1)),
          ENNReal.ofReal (deriv (fun s => Real.log ((1 + ‖σ s‖) / (1 - ‖σ s‖)) / 2) t) ≤
            ENNReal.ofReal (kobayashiRoyden (Metric.ball (0 : Cn 1) 1) (σ t) (deriv σ t)) := by
        rw [MeasureTheory.ae_restrict_iff' measurableSet_Icc]
        filter_upwards with t ht
        have hσ_ball : ‖σ t‖ < 1 := by simpa using hσ.2.2.2 t ht
        rw [disc_kobayashiRoyden_eq (σ t) hσ_ball]
        apply ENNReal.ofReal_le_ofReal
        have h_den : 0 < 1 - ‖σ t‖ ^ 2 := sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hσ_ball)
        exact div_le_div_of_nonneg_right (norm_deriv_norm_le σ t) h_den.le
      exact (MeasureTheory.lintegral_mono_ae h_lower).trans' (by
        rw [hσ₀_len]
        exact le_of_eq (by simp [hσ.2.1, hσ.2.2.1]))
  unfold integratedDist
  rw [h_inf_eq, ENNReal.toReal_ofReal hlog_nonneg]

/-- The Kobayashi distance of the disc from the centre is `artanh |z|`
(so `k_𝔻(0, 1/2) = ½ log 3`, as used in Lemma 5.9). -/
theorem disc_kobayashiDist (z : Cn 1) (hz : ‖z‖ < 1) :
    kobayashiDist (Metric.ball (0 : Cn 1) 1) 0 z = Real.log ((1 + ‖z‖) / (1 - ‖z‖)) / 2 := by
  unfold kobayashiDist
  exact disc_integratedDist_poincare z hz

end CConvexGromov.Sanity
