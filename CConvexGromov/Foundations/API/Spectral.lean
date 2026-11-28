import CConvexGromov.Foundations.Spectral
import CConvexGromov.Foundations.API.Dbar
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SumIntegralComparisons

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Proved API for `Foundations/Spectral.lean`

This file provides a complete, unfolding-free interface for all definitions in
`CConvexGromov.Foundations.Spectral`:
* `IsCompactOp`: zero, scalar multiples, negation, addition, subtraction, two-sided ideal
 property under composition with bounded operators, and finite-rank operators.
* `singularValueSeq` and `eigenvalueSeq`: values at `0` and `1`, nonnegativity, norm upper bound,
 antitonicity on `j ≥ 1`, finite-rank vanishing, scaling, two-sided composition bounds
 (`s_j(A ∘ B) ≤ ‖A‖ s_j(B)` and `s_j(A ∘ B) ≤ s_j(A) ‖B‖`), and Weyl additivity
 (`s_{m₁ + m₂ + 1}(T₁ + T₂) ≤ s_{m₁ + 1}(T₁) + s_{m₂ + 1}(T₂)`).
* `InSchattenClass`: projection to `IsCompactOp` and `Summable`, zero and finite-rank operators,
 vector-space closure (`smul`, `neg`, `add`, `sub`), two-sided bounded-operator ideal property
 (`comp_left`, `comp_right`), monotonicity in `p` (`0 < p ≤ q`), singular-value comparison, and
 asymptotic power-logarithmic criterion `s_k(T) ≤ C k^{-α} (log(e + k))^β ⇒ T ∈ 𝔖_p` for
 `p > 1 / α` (matching `thm_13_1` and `cor_13_2`).
* `IsDbarNeumannSol`, `dbarNeumannOp`, and `canonicalSolOp`: linearity, uniqueness under trivial
 harmonic forms, unconditional uniqueness of `dbarNeumannOp`, uniqueness of
 `canonicalSolOp` on open `D`, vanishing on `(SupportedIn D)ᗮ` and on `Dᶜ`-supported forms,
 symmetry (`⟪N f, g⟫ = ⟪f, N g⟫`), positivity (`⟪N f, f⟫ = Qform D (N f)`), and the canonical
 minimum-norm `∂̄`-solution theorem (`IsDbar D (S f) f` for `∂̄`-closed `f` on open `D`).
-/

namespace CConvexGromov

open MeasureTheory Filter Set Topology
open scoped InnerProductSpace ENNReal NNReal

/-! ## Section 1: Compact Operators (`IsCompactOp`) -/

section CompactOp

theorem isCompactOp_zero {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂] :
    IsCompactOp (0 : E₁ →L[ℂ] E₂) := by
  unfold IsCompactOp
  rw [isCompact_iff_finite_subcover]
  intro ι U hU hcov
  have h0_mem : (0 : E₂) ∈ closure ((0 : E₁ →L[ℂ] E₂) '' Metric.ball (0 : E₁) 1) :=
    subset_closure ⟨0, Metric.mem_ball_self zero_lt_one, map_zero _⟩
  obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov h0_mem)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hU i₀) 0 hi₀
  refine ⟨{i₀}, fun y hy => ?_⟩
  obtain ⟨_, ⟨x, _, rfl⟩, hyz⟩ := Metric.mem_closure_iff.mp hy ε hε
  have hy_ball : y ∈ Metric.ball (0 : E₂) ε := by simpa [Metric.mem_ball] using hyz
  exact mem_iUnion₂.mpr ⟨i₀, Finset.mem_singleton_self i₀, hball hy_ball⟩

theorem IsCompactOp.smul {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {T : E₁ →L[ℂ] E₂} (hT : IsCompactOp T) (c : ℂ) :
    IsCompactOp (c • T) := by
  rcases eq_or_ne c 0 with rfl | hc
  · simpa using isCompactOp_zero
  · unfold IsCompactOp at hT ⊢
    let e : E₂ ≃ₜ E₂ :=
      { toFun := fun y => c • y
        invFun := fun y => c⁻¹ • y
        left_inv := fun y => inv_smul_smul₀ hc y
        right_inv := fun y => smul_inv_smul₀ hc y
        continuous_toFun := continuous_const_smul c
        continuous_invFun := continuous_const_smul c⁻¹ }
    have himg : (c • T) '' Metric.ball (0 : E₁) 1 = e '' (T '' Metric.ball (0 : E₁) 1) := by
      ext y
      simp only [mem_image, smul_apply]
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨T x, ⟨x, hx, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        exact ⟨x, hx, rfl⟩
    rw [himg, ← e.image_closure]
    exact hT.image e.continuous

theorem IsCompactOp.neg {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {T : E₁ →L[ℂ] E₂} (hT : IsCompactOp T) :
    IsCompactOp (-T) := by
  simpa using hT.smul (-1 : ℂ)

theorem IsCompactOp.add {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {T₁ T₂ : E₁ →L[ℂ] E₂} (h₁ : IsCompactOp T₁) (h₂ : IsCompactOp T₂) :
    IsCompactOp (T₁ + T₂) := by
  unfold IsCompactOp at h₁ h₂ ⊢
  let K : Set E₂ := (fun p : E₂ × E₂ => p.1 + p.2) ''
    (closure (T₁ '' Metric.ball (0 : E₁) 1) ×ˢ closure (T₂ '' Metric.ball (0 : E₁) 1))
  have hK : IsCompact K := (h₁.prod h₂).image continuous_add
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨(T₁ x, T₂ x), ⟨subset_closure ⟨x, hx, rfl⟩, subset_closure ⟨x, hx, rfl⟩⟩, rfl⟩

theorem IsCompactOp.sub {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    {T₁ T₂ : E₁ →L[ℂ] E₂} (h₁ : IsCompactOp T₁) (h₂ : IsCompactOp T₂) :
    IsCompactOp (T₁ - T₂) := by
  simpa [sub_eq_add_neg] using h₁.add h₂.neg

theorem IsCompactOp.comp_left {E₁ E₂ E₃ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [NormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    (S : E₂ →L[ℂ] E₃) {T : E₁ →L[ℂ] E₂} (hT : IsCompactOp T) :
    IsCompactOp (S.comp T) := by
  unfold IsCompactOp at hT ⊢
  let K : Set E₃ := S '' closure (T '' Metric.ball (0 : E₁) 1)
  have hK : IsCompact K := hT.image S.continuous
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨T x, subset_closure ⟨x, hx, rfl⟩, rfl⟩

theorem IsCompactOp.comp_right {E₁ E₂ E₃ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    [SeminormedAddCommGroup E₃] [NormedSpace ℂ E₃]
    {T : E₂ →L[ℂ] E₃} (hT : IsCompactOp T) (S : E₁ →L[ℂ] E₂) :
    IsCompactOp (T.comp S) := by
  let R : ℝ := ‖S‖ + 1
  have hR : 0 < R := by linarith [norm_nonneg S]
  let c : ℂ := (R : ℂ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
  have hSR : IsCompactOp (c • T) := hT.smul c
  unfold IsCompactOp at hSR ⊢
  refine hSR.of_isClosed_subset isClosed_closure (closure_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  have hx_lt : ‖x‖ < 1 := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hSx_lt : ‖S x‖ < R := by
    calc ‖S x‖ ≤ ‖S‖ * ‖x‖ := S.le_opNorm x
      _ ≤ ‖S‖ * 1 := mul_le_mul_of_nonneg_left hx_lt.le (norm_nonneg S)
      _ < ‖S‖ + 1 := by linarith
  let y : E₂ := c⁻¹ • S x
  have hy_ball : y ∈ Metric.ball (0 : E₂) 1 := by
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [y, c]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hR.le, inv_mul_lt_iff₀ hR]
    simpa using hSx_lt
  refine ⟨y, hy_ball, ?_⟩
  change (c • T) y = T (S x)
  dsimp only [y]
  rw [smul_apply, ContinuousLinearMap.map_smul, smul_inv_smul₀ hc]

theorem IsCompactOp.of_finiteDimensional_range {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℂ E₂]
    (T : E₁ →L[ℂ] E₂) (hfin : FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) :
    IsCompactOp T := by
  unfold IsCompactOp
  let S : Submodule ℂ E₂ := LinearMap.range T.toLinearMap
  have : FiniteDimensional ℂ S := hfin
  have : ProperSpace S := FiniteDimensional.proper ℂ S
  let K : Set E₂ := Subtype.val '' Metric.closedBall (0 : S) ‖T‖
  have hK : IsCompact K := (isCompact_closedBall (0 : S) ‖T‖).image continuous_subtype_val
  refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ hK.isClosed)
  rintro _ ⟨x, hx, rfl⟩
  have hx_le : ‖x‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < 1).le
  refine ⟨⟨T x, ⟨x, rfl⟩⟩, ?_, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  change ‖T x‖ ≤ ‖T‖
  calc ‖T x‖ ≤ ‖T‖ * ‖x‖ := T.le_opNorm x
    _ ≤ ‖T‖ * 1 := mul_le_mul_of_nonneg_left hx_le (norm_nonneg T)
    _ = ‖T‖ := mul_one _

end CompactOp

/-! ## Section 2: Singular Values and Eigenvalues (`singularValueSeq`, `eigenvalueSeq`) -/

section SingularValues

private def approxSet {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) (j : ℕ) : Set ℝ :=
  {r : ℝ | ∃ R : H₁ →L[ℂ] H₂,
    FiniteDimensional ℂ (LinearMap.range R.toLinearMap) ∧
    Module.finrank ℂ (LinearMap.range R.toLinearMap) < j ∧ r = ‖T - R‖}

private lemma submodule_finrank_mono {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S₁ S₂ : Submodule ℂ V} [FiniteDimensional ℂ S₂] (hle : S₁ ≤ S₂) :
    Module.finrank ℂ S₁ ≤ Module.finrank ℂ S₂ := by
  rw [← LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)]
  exact (Submodule.comap S₂.subtype S₁).finrank_le

private lemma submodule_finrank_map_le {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (S : Submodule ℂ V₁) [FiniteDimensional ℂ S] (f : V₁ →ₗ[ℂ] V₂) :
    Module.finrank ℂ (S.map f) ≤ Module.finrank ℂ S := by
  rw [← LinearMap.range_domRestrict]
  have h := (LinearMap.ker (f.domRestrict S)).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq (f.domRestrict S).quotKerEquivRange] at h
  omega

private lemma submodule_finrank_sup_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S₁ S₂ : Submodule ℂ V) [FiniteDimensional ℂ S₁] [FiniteDimensional ℂ S₂] :
    Module.finrank ℂ (S₁ ⊔ S₂ : Submodule ℂ V) ≤ Module.finrank ℂ S₁ + Module.finrank ℂ S₂ := by
  have h := Submodule.rank_add_le_rank_add_rank S₁ S₂
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank,
    ← Nat.cast_add, Nat.cast_le] at h
  exact h

private lemma approxSet_bddBelow {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) (j : ℕ) :
    BddBelow (approxSet T j) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨_, _, _, rfl⟩
  exact norm_nonneg _

private lemma norm_mem_approxSet {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) {j : ℕ} (hj : 1 ≤ j) :
    ‖T‖ ∈ approxSet T j := by
  refine ⟨0, ?_, ?_, by simp⟩
  · change FiniteDimensional ℂ (LinearMap.range (0 : H₁ →ₗ[ℂ] H₂))
    rw [LinearMap.range_zero]
    infer_instance
  · change Module.finrank ℂ (LinearMap.range (0 : H₁ →ₗ[ℂ] H₂)) < j
    rw [LinearMap.range_zero, finrank_bot]
    omega

private lemma approxSet_nonempty {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) {j : ℕ} (hj : 1 ≤ j) :
    (approxSet T j).Nonempty :=
  ⟨‖T‖, norm_mem_approxSet T hj⟩

@[simp]
theorem singularValueSeq_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) :
    singularValueSeq T 0 = 0 := by
  unfold singularValueSeq
  have hemp : {r : ℝ | ∃ R : H₁ →L[ℂ] H₂,
      FiniteDimensional ℂ (LinearMap.range R.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range R.toLinearMap) < 0 ∧ r = ‖T - R‖} = ∅ := by
    ext r; simp
  rw [hemp, Real.sInf_empty]

@[simp]
theorem singularValueSeq_one {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) :
    singularValueSeq T 1 = ‖T‖ := by
  change sInf (approxSet T 1) = ‖T‖
  have hset : approxSet T 1 = {‖T‖} := by
    ext r
    constructor
    · rintro ⟨R, _, hrank, rfl⟩
      have hrank0 : Module.finrank ℂ (LinearMap.range R.toLinearMap) = 0 :=
        Nat.lt_one_iff.mp hrank
      have hbot : LinearMap.range R.toLinearMap = ⊥ :=
        (Submodule.finrank_eq_zero (S := LinearMap.range R.toLinearMap)).mp hrank0
      have hR0 : R = 0 := by
        ext x
        have hx : R.toLinearMap x ∈ (⊥ : Submodule ℂ H₂) := hbot ▸ LinearMap.mem_range_self _ x
        simpa using hx
      simp [hR0]
    · intro hr
      rw [mem_singleton_iff] at hr
      subst hr
      exact norm_mem_approxSet T le_rfl
  rw [hset, csInf_singleton]

theorem singularValueSeq_nonneg {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) (j : ℕ) :
    0 ≤ singularValueSeq T j := by
  unfold singularValueSeq
  exact Real.sInf_nonneg fun _ ⟨_, _, _, hr⟩ => hr ▸ norm_nonneg _

theorem singularValueSeq_le_of_finrank_lt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T R : H₁ →L[ℂ] H₂) {j : ℕ}
    (hfin : FiniteDimensional ℂ (LinearMap.range R.toLinearMap))
    (hrank : Module.finrank ℂ (LinearMap.range R.toLinearMap) < j) :
    singularValueSeq T j ≤ ‖T - R‖ :=
  csInf_le (approxSet_bddBelow T j) ⟨R, hfin, hrank, rfl⟩

@[simp]
theorem singularValueSeq_zero_op {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (j : ℕ) :
    singularValueSeq (0 : H₁ →L[ℂ] H₂) j = 0 := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · exact singularValueSeq_zero _
  · refine le_antisymm ?_ (singularValueSeq_nonneg _ j)
    have hmem : (0 : ℝ) ∈ approxSet (0 : H₁ →L[ℂ] H₂) j := by
      simpa using norm_mem_approxSet (0 : H₁ →L[ℂ] H₂) hj
    exact csInf_le (approxSet_bddBelow _ j) hmem

theorem singularValueSeq_le_norm {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) (j : ℕ) :
    singularValueSeq T j ≤ ‖T‖ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp [norm_nonneg]
  · exact csInf_le (approxSet_bddBelow T j) (norm_mem_approxSet T hj)

theorem singularValueSeq_le_of_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) {j k : ℕ} (hj : 1 ≤ j) (hjk : j ≤ k) :
    singularValueSeq T k ≤ singularValueSeq T j := by
  change sInf (approxSet T k) ≤ sInf (approxSet T j)
  refine csInf_le_csInf (approxSet_bddBelow T k) (approxSet_nonempty T hj) ?_
  rintro r ⟨R, hfin, hrank, rfl⟩
  exact ⟨R, hfin, lt_of_lt_of_le hrank hjk, rfl⟩

theorem singularValueSeq_antitone {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) :
    AntitoneOn (singularValueSeq T) (Ici 1) :=
  fun _ hj _ _ hjk => singularValueSeq_le_of_le T hj hjk

theorem singularValueSeq_eq_zero_of_finrank_lt {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) {j : ℕ}
    (hfin : FiniteDimensional ℂ (LinearMap.range T.toLinearMap))
    (hrank : Module.finrank ℂ (LinearMap.range T.toLinearMap) < j) :
    singularValueSeq T j = 0 := by
  refine le_antisymm ?_ (singularValueSeq_nonneg T j)
  simpa using singularValueSeq_le_of_finrank_lt T T hfin hrank

theorem singularValueSeq_smul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (c : ℂ) (T : H₁ →L[ℂ] H₂) (j : ℕ) :
    singularValueSeq (c • T) j = ‖c‖ * singularValueSeq T j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rcases eq_or_ne c 0 with rfl | hc
    · simp
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have haux : ∀ (a : ℂ) (S : H₁ →L[ℂ] H₂),
          singularValueSeq (a • S) j ≤ ‖a‖ * singularValueSeq S j := by
        intro a S
        rcases eq_or_ne a 0 with rfl | ha
        · simp
        · have ha_pos : 0 < ‖a‖ := norm_pos_iff.mpr ha
          rw [← div_le_iff₀' ha_pos]
          refine le_csInf (approxSet_nonempty S hj) ?_
          rintro _ ⟨R, hfin, hrank, rfl⟩
          rw [div_le_iff₀' ha_pos, ← norm_smul, smul_sub]
          refine singularValueSeq_le_of_finrank_lt (a • S) (a • R) ?_ ?_
          · have hsub : LinearMap.range (a • R).toLinearMap ≤ LinearMap.range R.toLinearMap := by
              rintro _ ⟨x, rfl⟩
              exact Submodule.smul_mem _ a ⟨x, rfl⟩
            have := hfin
            exact Submodule.finiteDimensional_of_le hsub
          · have hsub : LinearMap.range (a • R).toLinearMap ≤ LinearMap.range R.toLinearMap := by
              rintro _ ⟨x, rfl⟩
              exact Submodule.smul_mem _ a ⟨x, rfl⟩
            have := hfin
            exact lt_of_le_of_lt (submodule_finrank_mono hsub) hrank
      refine le_antisymm (haux c T) ?_
      have hinv := haux c⁻¹ (c • T)
      rw [inv_smul_smul₀ hc, norm_inv] at hinv
      rw [mul_comm]
      exact (le_inv_mul_iff₀' hc_pos).mp hinv

@[simp]
theorem singularValueSeq_neg {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) (j : ℕ) :
    singularValueSeq (-T) j = singularValueSeq T j := by
  simpa using singularValueSeq_smul (-1 : ℂ) T j

theorem singularValueSeq_comp_left_le {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    (A : H₂ →L[ℂ] H₃) (B : H₁ →L[ℂ] H₂) (j : ℕ) :
    singularValueSeq (A.comp B) j ≤ ‖A‖ * singularValueSeq B j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rcases eq_or_ne ‖A‖ 0 with hA0 | hA
    · have hA_eq : A = 0 := norm_eq_zero.mp hA0
      subst hA_eq
      simp
    · have hA_pos : 0 < ‖A‖ := lt_of_le_of_ne (norm_nonneg A) (Ne.symm hA)
      rw [← div_le_iff₀' hA_pos]
      refine le_csInf (approxSet_nonempty B hj) ?_
      rintro _ ⟨R, hfin, hrank, rfl⟩
      rw [div_le_iff₀' hA_pos]
      have := hfin
      have hmap_eq : LinearMap.range (A.comp R).toLinearMap =
          (LinearMap.range R.toLinearMap).map A.toLinearMap :=
        LinearMap.range_comp R.toLinearMap A.toLinearMap
      have hfin_AR : FiniteDimensional ℂ (LinearMap.range (A.comp R).toLinearMap) := by
        rw [hmap_eq]
        infer_instance
      have hrank_AR : Module.finrank ℂ (LinearMap.range (A.comp R).toLinearMap) < j := by
        rw [hmap_eq]
        exact lt_of_le_of_lt (submodule_finrank_map_le _ A.toLinearMap) hrank
      calc singularValueSeq (A.comp B) j
          ≤ ‖A.comp B - A.comp R‖ :=
            singularValueSeq_le_of_finrank_lt (A.comp B) (A.comp R) hfin_AR hrank_AR
        _ = ‖A.comp (B - R)‖ := by rw [ContinuousLinearMap.comp_sub]
        _ ≤ ‖A‖ * ‖B - R‖ := A.opNorm_comp_le (B - R)

theorem singularValueSeq_comp_right_le {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    (A : H₂ →L[ℂ] H₃) (B : H₁ →L[ℂ] H₂) (j : ℕ) :
    singularValueSeq (A.comp B) j ≤ singularValueSeq A j * ‖B‖ := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · simp
  · rcases eq_or_ne ‖B‖ 0 with hB0 | hB
    · have hB_eq : B = 0 := norm_eq_zero.mp hB0
      subst hB_eq
      simp
    · have hB_pos : 0 < ‖B‖ := lt_of_le_of_ne (norm_nonneg B) (Ne.symm hB)
      rw [← div_le_iff₀ hB_pos]
      refine le_csInf (approxSet_nonempty A hj) ?_
      rintro _ ⟨R, hfin, hrank, rfl⟩
      rw [div_le_iff₀ hB_pos]
      have := hfin
      have hsub : LinearMap.range (R.comp B).toLinearMap ≤ LinearMap.range R.toLinearMap :=
        LinearMap.range_comp_le_range B.toLinearMap R.toLinearMap
      have hfin_RB : FiniteDimensional ℂ (LinearMap.range (R.comp B).toLinearMap) :=
        Submodule.finiteDimensional_of_le hsub
      have hrank_RB : Module.finrank ℂ (LinearMap.range (R.comp B).toLinearMap) < j :=
        lt_of_le_of_lt (submodule_finrank_mono hsub) hrank
      calc singularValueSeq (A.comp B) j
          ≤ ‖A.comp B - R.comp B‖ :=
            singularValueSeq_le_of_finrank_lt (A.comp B) (R.comp B) hfin_RB hrank_RB
        _ = ‖(A - R).comp B‖ := by rw [ContinuousLinearMap.sub_comp]
        _ ≤ ‖A - R‖ * ‖B‖ := (A - R).opNorm_comp_le B

/-- Bundled two-sided ideal bound for singular values under composition (paper, §13). -/
theorem singularValueSeq_comp_le {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    (A : H₂ →L[ℂ] H₃) (B : H₁ →L[ℂ] H₂) (j : ℕ) :
    singularValueSeq (A.comp B) j ≤ ‖A‖ * singularValueSeq B j ∧
      singularValueSeq (A.comp B) j ≤ singularValueSeq A j * ‖B‖ :=
  ⟨singularValueSeq_comp_left_le A B j, singularValueSeq_comp_right_le A B j⟩

/-- Weyl additivity inequality for approximation numbers:
`s_{m₁ + m₂ + 1}(T₁ + T₂) ≤ s_{m₁ + 1}(T₁) + s_{m₂ + 1}(T₂)`. -/
theorem singularValueSeq_add_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T₁ T₂ : H₁ →L[ℂ] H₂) (m₁ m₂ : ℕ) :
    singularValueSeq (T₁ + T₂) (m₁ + m₂ + 1) ≤
      singularValueSeq T₁ (m₁ + 1) + singularValueSeq T₂ (m₂ + 1) := by
  by_contra! hgt
  set ε : ℝ := singularValueSeq (T₁ + T₂) (m₁ + m₂ + 1) -
    (singularValueSeq T₁ (m₁ + 1) + singularValueSeq T₂ (m₂ + 1))
  have hε : 0 < ε := sub_pos.mpr hgt
  obtain ⟨r₁, ⟨R₁, hfin₁, hrank₁, rfl⟩, hr₁_lt⟩ :=
    exists_lt_of_csInf_lt (approxSet_nonempty T₁ (Nat.succ_pos m₁))
      (show singularValueSeq T₁ (m₁ + 1) < singularValueSeq T₁ (m₁ + 1) + ε / 2 by linarith)
  obtain ⟨r₂, ⟨R₂, hfin₂, hrank₂, rfl⟩, hr₂_lt⟩ :=
    exists_lt_of_csInf_lt (approxSet_nonempty T₂ (Nat.succ_pos m₂))
      (show singularValueSeq T₂ (m₂ + 1) < singularValueSeq T₂ (m₂ + 1) + ε / 2 by linarith)
  have := hfin₁
  have := hfin₂
  have hsub : LinearMap.range (R₁ + R₂).toLinearMap ≤
      LinearMap.range R₁.toLinearMap ⊔ LinearMap.range R₂.toLinearMap :=
    LinearMap.range_add_le R₁.toLinearMap R₂.toLinearMap
  have hfin_sum : FiniteDimensional ℂ (LinearMap.range (R₁ + R₂).toLinearMap) :=
    Submodule.finiteDimensional_of_le hsub
  have hrank_sum : Module.finrank ℂ (LinearMap.range (R₁ + R₂).toLinearMap) < m₁ + m₂ + 1 := by
    have hle1 := submodule_finrank_mono hsub
    have hle2 := submodule_finrank_sup_le
      (LinearMap.range R₁.toLinearMap) (LinearMap.range R₂.toLinearMap)
    omega
  have hle := singularValueSeq_le_of_finrank_lt (T₁ + T₂) (R₁ + R₂) hfin_sum hrank_sum
  have hnorm : ‖(T₁ + T₂) - (R₁ + R₂)‖ ≤ ‖T₁ - R₁‖ + ‖T₂ - R₂‖ := by
    rw [show (T₁ + T₂) - (R₁ + R₂) = (T₁ - R₁) + (T₂ - R₂) by abel]
    exact norm_add_le _ _
  linarith

theorem singularValueSeq_sub_le {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T₁ T₂ : H₁ →L[ℂ] H₂) (m₁ m₂ : ℕ) :
    singularValueSeq (T₁ - T₂) (m₁ + m₂ + 1) ≤
      singularValueSeq T₁ (m₁ + 1) + singularValueSeq T₂ (m₂ + 1) := by
  simpa [sub_eq_add_neg] using singularValueSeq_add_le T₁ (-T₂) m₁ m₂

theorem eigenvalueSeq_eq_singularValueSeq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (j : ℕ) :
    eigenvalueSeq T j = singularValueSeq T j := rfl

@[simp]
theorem eigenvalueSeq_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    eigenvalueSeq T 0 = 0 :=
  singularValueSeq_zero T

@[simp]
theorem eigenvalueSeq_one {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    eigenvalueSeq T 1 = ‖T‖ :=
  singularValueSeq_one T

theorem eigenvalueSeq_nonneg {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (j : ℕ) :
    0 ≤ eigenvalueSeq T j :=
  singularValueSeq_nonneg T j

theorem eigenvalueSeq_le_norm {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (j : ℕ) :
    eigenvalueSeq T j ≤ ‖T‖ :=
  singularValueSeq_le_norm T j

theorem eigenvalueSeq_antitone {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) :
    AntitoneOn (eigenvalueSeq T) (Ici 1) :=
  singularValueSeq_antitone T

end SingularValues

/-! ## Section 3: Schatten Classes (`InSchattenClass`) -/

section SchattenClass

theorem InSchattenClass.isCompactOp {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {p : ℝ} {T : H₁ →L[ℂ] H₂} (h : InSchattenClass p T) :
    IsCompactOp T := h.1

theorem InSchattenClass.summable {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {p : ℝ} {T : H₁ →L[ℂ] H₂} (h : InSchattenClass p T) :
    Summable (fun j : ℕ => (singularValueSeq T (j + 1)) ^ p) := h.2

theorem inSchattenClass_zero {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {p : ℝ} (hp : p ≠ 0) :
    InSchattenClass p (0 : H₁ →L[ℂ] H₂) := by
  refine ⟨isCompactOp_zero, ?_⟩
  simp_rw [singularValueSeq_zero_op, Real.zero_rpow hp]
  exact summable_zero

theorem inSchattenClass_of_finiteDimensional_range {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {p : ℝ} (hp : 0 < p) (T : H₁ →L[ℂ] H₂)
    (hfin : FiniteDimensional ℂ (LinearMap.range T.toLinearMap)) :
    InSchattenClass p T := by
  refine ⟨IsCompactOp.of_finiteDimensional_range T hfin, ?_⟩
  let r := Module.finrank ℂ (LinearMap.range T.toLinearMap)
  refine summable_of_ne_finset_zero (s := Finset.range r) fun j hj => ?_
  have hr : r ≤ j := by simpa [Finset.mem_range] using hj
  have hs0 : singularValueSeq T (j + 1) = 0 :=
    singularValueSeq_eq_zero_of_finrank_lt T hfin (by omega)
  rw [hs0, Real.zero_rpow hp.ne']

theorem inSchattenClass_of_singularValue_le {H₁ H₂ H₃ H₄ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    [NormedAddCommGroup H₄] [InnerProductSpace ℂ H₄]
    {p C : ℝ} (hp : 0 ≤ p) (hC : 0 ≤ C)
    {S : H₁ →L[ℂ] H₂} {T : H₃ →L[ℂ] H₄}
    (hcomp : IsCompactOp S) (hT : InSchattenClass p T)
    (hle : ∀ j : ℕ, singularValueSeq S (j + 1) ≤ C * singularValueSeq T (j + 1)) :
    InSchattenClass p S := by
  refine ⟨hcomp, ?_⟩
  refine Summable.of_nonneg_of_le
    (fun j => Real.rpow_nonneg (singularValueSeq_nonneg S (j + 1)) p)
    (fun j => ?_) (hT.2.mul_left (C ^ p))
  calc (singularValueSeq S (j + 1)) ^ p
      ≤ (C * singularValueSeq T (j + 1)) ^ p :=
        Real.rpow_le_rpow (singularValueSeq_nonneg S (j + 1)) (hle j) hp
    _ = C ^ p * (singularValueSeq T (j + 1)) ^ p :=
        Real.mul_rpow hC (singularValueSeq_nonneg T (j + 1))

theorem InSchattenClass.smul {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {p : ℝ} (hp : 0 ≤ p) {T : H₁ →L[ℂ] H₂} (hT : InSchattenClass p T) (c : ℂ) :
    InSchattenClass p (c • T) :=
  inSchattenClass_of_singularValue_le hp (norm_nonneg c) (hT.1.smul c) hT
    fun j => (singularValueSeq_smul c T (j + 1)).le

theorem InSchattenClass.neg {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {p : ℝ} {T : H₁ →L[ℂ] H₂} (hT : InSchattenClass p T) :
    InSchattenClass p (-T) := by
  refine ⟨hT.1.neg, ?_⟩
  simp_rw [singularValueSeq_neg]
  exact hT.2

theorem InSchattenClass.comp_left {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    {p : ℝ} (hp : 0 ≤ p) (A : H₂ →L[ℂ] H₃) {B : H₁ →L[ℂ] H₂} (hB : InSchattenClass p B) :
    InSchattenClass p (A.comp B) :=
  inSchattenClass_of_singularValue_le hp (norm_nonneg A) (hB.1.comp_left A) hB
    fun j => singularValueSeq_comp_left_le A B (j + 1)

theorem InSchattenClass.comp_right {H₁ H₂ H₃ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    [NormedAddCommGroup H₃] [InnerProductSpace ℂ H₃]
    {p : ℝ} (hp : 0 ≤ p) {A : H₂ →L[ℂ] H₃} (hA : InSchattenClass p A) (B : H₁ →L[ℂ] H₂) :
    InSchattenClass p (A.comp B) :=
  inSchattenClass_of_singularValue_le hp (norm_nonneg B) (hA.1.comp_right B) hA
    fun j => by
      rw [mul_comm]
      exact singularValueSeq_comp_right_le A B (j + 1)

/-- Monotonicity of Schatten classes: `0 < p ≤ q → 𝔖_p ⊆ 𝔖_q`. -/
theorem InSchattenClass.mono_p {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {T : H₁ →L[ℂ] H₂} (hT : InSchattenClass p T) :
    InSchattenClass q T := by
  refine ⟨hT.1, ?_⟩
  have hlim : Tendsto (fun j : ℕ => (singularValueSeq T (j + 1)) ^ p) atTop (𝓝 0) :=
    hT.2.tendsto_atTop_zero
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim 1 zero_lt_one
  rw [← summable_nat_add_iff N]
  refine Summable.of_nonneg_of_le
    (fun j => Real.rpow_nonneg (singularValueSeq_nonneg T (j + N + 1)) q)
    (fun j => ?_) ((summable_nat_add_iff N).mpr hT.2)
  have hlt1 : (singularValueSeq T (j + N + 1)) ^ p < 1 := by
    have hd := hN (j + N) (Nat.le_add_left N j)
    rwa [Real.dist_eq, sub_zero,
      abs_of_nonneg (Real.rpow_nonneg (singularValueSeq_nonneg T (j + N + 1)) p)] at hd
  have hs_le1 : singularValueSeq T (j + N + 1) ≤ 1 := by
    by_contra! hgt
    have hgt_p : (1 : ℝ) < (singularValueSeq T (j + N + 1)) ^ p := by
      simpa using Real.rpow_lt_rpow zero_le_one hgt hp
    linarith
  exact Real.rpow_le_rpow_of_exponent_ge'
    (singularValueSeq_nonneg T (j + N + 1)) hs_le1 hp.le hpq

theorem inSchattenClass_mono_p {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) {T : H₁ →L[ℂ] H₂} (hT : InSchattenClass p T) :
    InSchattenClass q T :=
  hT.mono_p hp hpq

private lemma summable_comp_div_two {g : ℕ → ℝ} (hg_nn : ∀ k, 0 ≤ g k) (hg : Summable g) :
    Summable (fun j : ℕ => g (j / 2)) := by
  have hsum_even : ∀ N : ℕ, ∑ j ∈ Finset.range (2 * N), g (j / 2) =
      2 * ∑ k ∈ Finset.range N, g k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ,
        show (2 * N) / 2 = N by omega, show (2 * N + 1) / 2 = N by omega]
      ring
  refine summable_of_sum_range_le (c := 2 * ∑' k, g k) (fun j => hg_nn (j / 2)) fun N => ?_
  calc ∑ j ∈ Finset.range N, g (j / 2)
      ≤ ∑ j ∈ Finset.range (2 * N), g (j / 2) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.range_mono (by omega)) (fun j _ _ => hg_nn (j / 2))
    _ = 2 * ∑ k ∈ Finset.range N, g k := hsum_even N
    _ ≤ 2 * ∑' k, g k :=
        mul_le_mul_of_nonneg_left (hg.sum_le_tsum (Finset.range N) (fun k _ => hg_nn k)) zero_le_two

theorem InSchattenClass.add {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {p : ℝ} (hp : 0 < p) {T₁ T₂ : H₁ →L[ℂ] H₂}
    (h₁ : InSchattenClass p T₁) (h₂ : InSchattenClass p T₂) :
    InSchattenClass p (T₁ + T₂) := by
  refine ⟨h₁.1.add h₂.1, ?_⟩
  let g : ℕ → ℝ := fun k =>
    (2 : ℝ) ^ p * ((singularValueSeq T₁ (k + 1)) ^ p + (singularValueSeq T₂ (k + 1)) ^ p)
  have hg_nn : ∀ k, 0 ≤ g k := fun k => by
    dsimp [g]
    exact mul_nonneg (Real.rpow_nonneg zero_le_two p)
      (add_nonneg (Real.rpow_nonneg (singularValueSeq_nonneg T₁ _) p)
        (Real.rpow_nonneg (singularValueSeq_nonneg T₂ _) p))
  have hg_sum : Summable g := (h₁.2.add h₂.2).mul_left ((2 : ℝ) ^ p)
  refine Summable.of_nonneg_of_le
    (fun j => Real.rpow_nonneg (singularValueSeq_nonneg (T₁ + T₂) (j + 1)) p)
    (fun j => ?_) (summable_comp_div_two hg_nn hg_sum)
  let k := j / 2
  have hs_antitone : singularValueSeq (T₁ + T₂) (j + 1) ≤
      singularValueSeq (T₁ + T₂) (k + k + 1) :=
    singularValueSeq_le_of_le (T₁ + T₂) (by omega) (by omega)
  have hs_weyl : singularValueSeq (T₁ + T₂) (k + k + 1) ≤
      singularValueSeq T₁ (k + 1) + singularValueSeq T₂ (k + 1) :=
    singularValueSeq_add_le T₁ T₂ k k
  set x := singularValueSeq T₁ (k + 1)
  set y := singularValueSeq T₂ (k + 1)
  have hx : 0 ≤ x := singularValueSeq_nonneg T₁ (k + 1)
  have hy : 0 ≤ y := singularValueSeq_nonneg T₂ (k + 1)
  have hxy_max : x + y ≤ 2 * max x y := by
    linarith [le_max_left x y, le_max_right x y]
  have hmax_rpow : (max x y) ^ p ≤ x ^ p + y ^ p := by
    rcases le_total x y with hle | hle
    · rw [max_eq_right hle]
      linarith [Real.rpow_nonneg hx p]
    · rw [max_eq_left hle]
      linarith [Real.rpow_nonneg hy p]
  calc (singularValueSeq (T₁ + T₂) (j + 1)) ^ p
      ≤ (2 * max x y) ^ p :=
        Real.rpow_le_rpow (singularValueSeq_nonneg (T₁ + T₂) (j + 1))
          ((hs_antitone.trans hs_weyl).trans hxy_max) hp.le
    _ = (2 : ℝ) ^ p * (max x y) ^ p :=
        Real.mul_rpow zero_le_two (hx.trans (le_max_left x y))
    _ ≤ (2 : ℝ) ^ p * (x ^ p + y ^ p) :=
        mul_le_mul_of_nonneg_left hmax_rpow (Real.rpow_nonneg zero_le_two p)

theorem InSchattenClass.sub {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {p : ℝ} (hp : 0 < p) {T₁ T₂ : H₁ →L[ℂ] H₂}
    (h₁ : InSchattenClass p T₁) (h₂ : InSchattenClass p T₂) :
    InSchattenClass p (T₁ - T₂) := by
  simpa [sub_eq_add_neg] using h₁.add hp h₂.neg

private lemma summable_one_add_nat_rpow_of_lt {a : ℝ} (ha : a < -1) :
    Summable (fun j : ℕ => ((j : ℝ) + 1) ^ a) := by
  have hanti : AntitoneOn (fun x : ℝ => (x + 1) ^ a) (Ici 0) := by
    intro x hx y _ hxy
    have hx_pos : 0 < x + 1 := by linarith [mem_Ici.mp hx]
    exact Real.rpow_le_rpow_of_nonpos hx_pos (by linarith) (by linarith)
  have hint : IntegrableOn (fun x : ℝ => (x + 1) ^ a) (Ioi 0) :=
    integrableOn_add_rpow_Ioi_of_lt ha (by norm_num : -(1 : ℝ) < 0)
  have hnn : ∀ t ∈ Ioi (0 : ℝ), 0 ≤ (t + 1) ^ a :=
    fun t ht => Real.rpow_nonneg (by linarith [mem_Ioi.mp ht]) a
  exact hanti.summable_of_integrableOn_Ioi_zero hint hnn

/-- **Asymptotic Power-Logarithmic Schatten Criterion** (used directly in `thm_13_1` and
`cor_13_2`): if `T` is compact and `s_k(T) ≤ C k^{-α} (log(e + k))^β` for all `k ≥ 1` with `0 < α`,
then `InSchattenClass p T` holds for every `p > 1 / α`. -/
theorem inSchattenClass_of_singularValue_bound {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T : H₁ →L[ℂ] H₂} (hcomp : IsCompactOp T)
    {C α β p : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hp_gt : 1 / α < p)
    (hbound : ∀ k : ℕ, 1 ≤ k →
      singularValueSeq T k ≤ C * (k : ℝ) ^ (-α) * (Real.log (Real.exp 1 + (k : ℝ))) ^ β) :
    InSchattenClass p T := by
  have hp_pos : 0 < p := (div_pos zero_lt_one hα).trans hp_gt
  have hαp : 1 < α * p := by
    have h := (div_lt_iff₀ hα).mp hp_gt
    linarith
  set ε : ℝ := (α * p - 1) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  -- Uniform algebraic domination `(log(e + x))^β ≤ K * x^{ε / p}` for all `x ≥ 1`.
  obtain ⟨K, hK_nn, hlog_dom⟩ :
      ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, 1 ≤ x →
        (Real.log (Real.exp 1 + x)) ^ β ≤ K * x ^ (ε / p) := by
    by_cases hβ : β ≤ 0
    · refine ⟨1, zero_le_one, fun x hx => ?_⟩
      have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hlog_ge_one : 1 ≤ Real.log (Real.exp 1 + x) := by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (Real.exp 1 + x) := Real.log_le_log he_pos (by linarith)
      have h1 : (Real.log (Real.exp 1 + x)) ^ β ≤ 1 := by
        calc (Real.log (Real.exp 1 + x)) ^ β
            ≤ (Real.log (Real.exp 1 + x)) ^ (0 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le hlog_ge_one hβ
          _ = 1 := Real.rpow_zero _
      have h2 : (1 : ℝ) ≤ 1 * x ^ (ε / p) := by
        rw [one_mul]
        exact Real.one_le_rpow hx (div_pos hε hp_pos).le
      exact h1.trans h2
    · push Not at hβ
      let δ : ℝ := ε / (p * β)
      have hδ : 0 < δ := div_pos hε (mul_pos hp_pos hβ)
      let M : ℝ := (1 / δ) * (Real.exp 1 + 1) ^ δ
      have hM_pos : 0 < M := mul_pos (div_pos zero_lt_one hδ)
        (Real.rpow_pos_of_pos (by linarith [Real.exp_pos 1]) δ)
      refine ⟨M ^ β, (Real.rpow_pos_of_pos hM_pos β).le, fun x hx => ?_⟩
      have hy_pos : 0 < Real.exp 1 + x := by linarith [Real.exp_pos 1]
      have hlog_nn : 0 ≤ Real.log (Real.exp 1 + x) := by
        have h1 : 1 ≤ Real.exp 1 + x := by linarith [Real.one_le_exp zero_le_one]
        exact Real.log_nonneg h1
      have hlog_le_rpow : Real.log (Real.exp 1 + x) ≤ M * x ^ δ := by
        have hyd_pos : 0 < (Real.exp 1 + x) ^ δ := Real.rpow_pos_of_pos hy_pos δ
        have hexp_bound : Real.log ((Real.exp 1 + x) ^ δ) + 1 ≤ (Real.exp 1 + x) ^ δ := by
          have h := Real.add_one_le_exp (Real.log ((Real.exp 1 + x) ^ δ))
          rwa [Real.exp_log hyd_pos] at h
        have hd_log : δ * Real.log (Real.exp 1 + x) ≤ (Real.exp 1 + x) ^ δ := by
          rw [← Real.log_rpow hy_pos δ]
          linarith
        have h1 : Real.log (Real.exp 1 + x) ≤ (1 / δ) * (Real.exp 1 + x) ^ δ := by
          rw [one_div, le_inv_mul_iff₀' hδ, mul_comm]
          exact hd_log
        have hy_le : Real.exp 1 + x ≤ (Real.exp 1 + 1) * x := by
          have : Real.exp 1 ≤ Real.exp 1 * x :=
            le_mul_of_one_le_right (Real.exp_pos 1).le hx
          linarith
        calc Real.log (Real.exp 1 + x)
            ≤ (1 / δ) * (Real.exp 1 + x) ^ δ := h1
          _ ≤ (1 / δ) * ((Real.exp 1 + 1) * x) ^ δ :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy_pos.le hy_le hδ.le) (by positivity)
          _ = M * x ^ δ := by
              dsimp [M]
              rw [Real.mul_rpow (by linarith [Real.exp_pos 1]) (by linarith), mul_assoc]
      calc (Real.log (Real.exp 1 + x)) ^ β
          ≤ (M * x ^ δ) ^ β :=
            Real.rpow_le_rpow hlog_nn hlog_le_rpow hβ.le
        _ = M ^ β * (x ^ δ) ^ β :=
            Real.mul_rpow hM_pos.le (Real.rpow_nonneg (by linarith) δ)
        _ = M ^ β * x ^ (ε / p) := by
            rw [← Real.rpow_mul (by linarith)]
            congr 2
            dsimp [δ]
            field_simp [hp_pos.ne', hβ.ne']
  refine ⟨hcomp, ?_⟩
  have hexp_lt : -α * p + ε < -1 := by
    dsimp [ε]
    linarith
  refine Summable.of_nonneg_of_le
    (fun j => Real.rpow_nonneg (singularValueSeq_nonneg T (j + 1)) p)
    (fun j => ?_)
    ((summable_one_add_nat_rpow_of_lt hexp_lt).mul_left ((C * K) ^ p))
  let x : ℝ := (j : ℝ) + 1
  have hx1 : 1 ≤ x := by dsimp [x]; linarith [Nat.cast_nonneg (α := ℝ) j]
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
  have hcast : ((j + 1 : ℕ) : ℝ) = x := by push_cast; rfl
  have hs_le : singularValueSeq T (j + 1) ≤ (C * K) * x ^ (-α + ε / p) := by
    calc singularValueSeq T (j + 1)
        ≤ C * ((j + 1 : ℕ) : ℝ) ^ (-α) *
            (Real.log (Real.exp 1 + ((j + 1 : ℕ) : ℝ))) ^ β :=
          hbound (j + 1) (Nat.succ_pos j)
      _ = C * x ^ (-α) * (Real.log (Real.exp 1 + x)) ^ β := by rw [hcast]
      _ ≤ C * x ^ (-α) * (K * x ^ (ε / p)) :=
          mul_le_mul_of_nonneg_left (hlog_dom x hx1)
            (mul_nonneg hC (Real.rpow_nonneg hx_pos.le (-α)))
      _ = (C * K) * (x ^ (-α) * x ^ (ε / p)) := by ring
      _ = (C * K) * x ^ (-α + ε / p) := by rw [← Real.rpow_add hx_pos]
  calc (singularValueSeq T (j + 1)) ^ p
      ≤ ((C * K) * x ^ (-α + ε / p)) ^ p :=
        Real.rpow_le_rpow (singularValueSeq_nonneg T (j + 1)) hs_le hp_pos.le
    _ = (C * K) ^ p * (x ^ (-α + ε / p)) ^ p :=
        Real.mul_rpow (mul_nonneg hC hK_nn) (Real.rpow_nonneg hx_pos.le _)
    _ = (C * K) ^ p * x ^ (-α * p + ε) := by
        rw [← Real.rpow_mul hx_pos.le]
        congr 2
        field_simp [hp_pos.ne']

/-- Pure power specialization (`β = 0`, used in `cor_13_2(ii)`): if `T` is compact and
`s_k(T) ≤ C k^{-α}` (`0 < α`), then `InSchattenClass p T` holds for all `p > 1 / α`. -/
theorem inSchattenClass_of_singularValue_rpow_bound {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    {T : H₁ →L[ℂ] H₂} (hcomp : IsCompactOp T)
    {C α p : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hp_gt : 1 / α < p)
    (hbound : ∀ k : ℕ, 1 ≤ k → singularValueSeq T k ≤ C * (k : ℝ) ^ (-α)) :
    InSchattenClass p T :=
  inSchattenClass_of_singularValue_bound (β := 0) hcomp hC hα hp_gt fun k hk => by
    simpa using hbound k hk

end SchattenClass

/-! ## Section 4: `IsDbarNeumannSol`, `dbarNeumannOp`, and `canonicalSolOp` -/

section DbarNeumann

variable {n : ℕ}

theorem IsDbarNeumannSol.inV {D : Set (Cn n)} {q : ℕ} {f u : L2Form n (q + 1)}
    (h : IsDbarNeumannSol D f u) : InV D u := h.1

theorem IsDbarNeumannSol.supportedIn {D : Set (Cn n)} {q : ℕ} {f u : L2Form n (q + 1)}
    (h : IsDbarNeumannSol D f u) : SupportedIn D u := h.1.1

theorem isDbarNeumannSol_zero {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ} :
    IsDbarNeumannSol D (0 : L2Form n (q + 1)) (0 : L2Form n (q + 1)) := by
  refine ⟨inV_zero D, fun v du dv dsu dsv _ hdu _ hdsu _ => ?_⟩
  rw [hdu.unique hD (isDbar_zero D), hdsu.unique hD (isDbarStar_zero D)]
  simp

theorem IsDbarNeumannSol.add {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {f₁ f₂ u₁ u₂ : L2Form n (q + 1)}
    (h₁ : IsDbarNeumannSol D f₁ u₁) (h₂ : IsDbarNeumannSol D f₂ u₂) :
    IsDbarNeumannSol D (f₁ + f₂) (u₁ + u₂) := by
  rcases h₁.1 with ⟨hu₁_s, ⟨du₁, hdu₁⟩, ⟨dsu₁, hdsu₁⟩⟩
  rcases h₂.1 with ⟨hu₂_s, ⟨du₂, hdu₂⟩, ⟨dsu₂, hdsu₂⟩⟩
  refine ⟨⟨(supportedInSubmodule D (q + 1)).add_mem hu₁_s hu₂_s,
    ⟨du₁ + du₂, hdu₁.add hdu₂⟩, ⟨dsu₁ + dsu₂, hdsu₁.add hdsu₂⟩⟩,
    fun v du dv dsu dsv hv hdu hdv hdsu hdsv => ?_⟩
  rw [hdu.unique hD (hdu₁.add hdu₂), hdsu.unique hD (hdsu₁.add hdsu₂),
    inner_add_left, inner_add_left, inner_add_left]
  linear_combination
    h₁.2 v du₁ dv dsu₁ dsv hv hdu₁ hdv hdsu₁ hdsv +
    h₂.2 v du₂ dv dsu₂ dsv hv hdu₂ hdv hdsu₂ hdsv

theorem IsDbarNeumannSol.smul {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ} (c : ℂ)
    {f u : L2Form n (q + 1)} (h : IsDbarNeumannSol D f u) :
    IsDbarNeumannSol D (c • f) (c • u) := by
  rcases h.1 with ⟨hu_s, ⟨du₁, hdu₁⟩, ⟨dsu₁, hdsu₁⟩⟩
  refine ⟨⟨(supportedInSubmodule D (q + 1)).smul_mem c hu_s,
    ⟨c • du₁, hdu₁.smul c⟩, ⟨c • dsu₁, hdsu₁.smul c⟩⟩,
    fun v du dv dsu dsv hv hdu hdv hdsu hdsv => ?_⟩
  rw [hdu.unique hD (hdu₁.smul c), hdsu.unique hD (hdsu₁.smul c),
    inner_smul_left, inner_smul_left, inner_smul_left, ← mul_add,
    h.2 v du₁ dv dsu₁ dsv hv hdu₁ hdv hdsu₁ hdsv]

theorem IsDbarNeumannSol.neg {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {f u : L2Form n (q + 1)} (h : IsDbarNeumannSol D f u) :
    IsDbarNeumannSol D (-f) (-u) := by
  simpa using h.smul hD (-1 : ℂ)

theorem IsDbarNeumannSol.sub {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {f₁ f₂ u₁ u₂ : L2Form n (q + 1)}
    (h₁ : IsDbarNeumannSol D f₁ u₁) (h₂ : IsDbarNeumannSol D f₂ u₂) :
    IsDbarNeumannSol D (f₁ - f₂) (u₁ - u₂) := by
  simpa [sub_eq_add_neg] using h₁.add hD (h₂.neg hD)

/-- Any two `∂̄`-Neumann solutions for the same right-hand side `f` differ by a harmonic form in
`𝒱_{q+1}(D)` (`∂̄(u₁ - u₂) = 0` and `∂̄*(u₁ - u₂) = 0`), with no assumptions on `D`. -/
theorem IsDbarNeumannSol.sub_dbar_and_dbarStar_zero {D : Set (Cn n)} {q : ℕ}
    {f u₁ u₂ : L2Form n (q + 1)}
    (h₁ : IsDbarNeumannSol D f u₁) (h₂ : IsDbarNeumannSol D f u₂) :
    IsDbar D (u₁ - u₂) 0 ∧ IsDbarStar D (u₁ - u₂) 0 := by
  rcases h₁.1 with ⟨hu₁_s, ⟨du₁, hdu₁⟩, ⟨dsu₁, hdsu₁⟩⟩
  rcases h₂.1 with ⟨hu₂_s, ⟨du₂, hdu₂⟩, ⟨dsu₂, hdsu₂⟩⟩
  set w := u₁ - u₂
  have hw_s : SupportedIn D w := (supportedInSubmodule D (q + 1)).sub_mem hu₁_s hu₂_s
  have hdw : IsDbar D w (du₁ - du₂) := hdu₁.sub hdu₂
  have hdsw : IsDbarStar D w (dsu₁ - dsu₂) := hdsu₁.sub hdsu₂
  have hw_inV : InV D w := ⟨hw_s, ⟨_, hdw⟩, ⟨_, hdsw⟩⟩
  have eq₁ := h₁.2 w du₁ (du₁ - du₂) dsu₁ (dsu₁ - dsu₂) hw_inV hdu₁ hdw hdsu₁ hdsw
  have eq₂ := h₂.2 w du₂ (du₁ - du₂) dsu₂ (dsu₁ - dsu₂) hw_inV hdu₂ hdw hdsu₂ hdsw
  have h_energy : ⟪du₁ - du₂, du₁ - du₂⟫_ℂ + ⟪dsu₁ - dsu₂, dsu₁ - dsu₂⟫_ℂ = 0 := by
    rw [inner_sub_left, inner_sub_left]
    linear_combination eq₁ - eq₂
  have h_norm_sq : (‖du₁ - du₂‖ ^ 2 + ‖dsu₁ - dsu₂‖ ^ 2 : ℝ) = 0 := by
    have hre := congrArg Complex.re h_energy
    simpa [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow] using hre
  have hdu_eq : du₁ - du₂ = 0 := by
    have : ‖du₁ - du₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖du₁ - du₂‖, sq_nonneg ‖dsu₁ - dsu₂‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  have hdsu_eq : dsu₁ - dsu₂ = 0 := by
    have : ‖dsu₁ - dsu₂‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖du₁ - du₂‖, sq_nonneg ‖dsu₁ - dsu₂‖]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp this)
  exact ⟨hdu_eq ▸ hdw, hdsu_eq ▸ hdsw⟩

/-- Uniqueness of `∂̄`-Neumann solutions whenever harmonic forms in `𝒱_{q+1}(D)` vanish
(in particular whenever `Qform D` is coercive on `InV D`). -/
theorem IsDbarNeumannSol.unique {D : Set (Cn n)} {q : ℕ}
    (hharm : ∀ w : L2Form n (q + 1), InV D w → IsDbar D w 0 → IsDbarStar D w 0 → w = 0)
    {f u₁ u₂ : L2Form n (q + 1)}
    (h₁ : IsDbarNeumannSol D f u₁) (h₂ : IsDbarNeumannSol D f u₂) :
    u₁ = u₂ := by
  obtain ⟨hdw, hdsw⟩ := h₁.sub_dbar_and_dbarStar_zero h₂
  exact sub_eq_zero.mp (hharm (u₁ - u₂) (h₁.1.sub h₂.1) hdw hdsw)

/-- Symmetry of the `∂̄`-Neumann variational pairing: `⟪f₁, u₂⟫ = ⟪u₁, f₂⟫`. -/
theorem IsDbarNeumannSol.inner_symm {D : Set (Cn n)} {q : ℕ}
    {f₁ u₁ f₂ u₂ : L2Form n (q + 1)}
    (h₁ : IsDbarNeumannSol D f₁ u₁) (h₂ : IsDbarNeumannSol D f₂ u₂) :
    ⟪u₁, f₂⟫_ℂ = ⟪f₁, u₂⟫_ℂ := by
  rcases h₁.1 with ⟨hu₁_s, ⟨du₁, hdu₁⟩, ⟨dsu₁, hdsu₁⟩⟩
  rcases h₂.1 with ⟨hu₂_s, ⟨du₂, hdu₂⟩, ⟨dsu₂, hdsu₂⟩⟩
  have h₁_inV : InV D u₁ := ⟨hu₁_s, ⟨du₁, hdu₁⟩, ⟨dsu₁, hdsu₁⟩⟩
  have h₂_inV : InV D u₂ := ⟨hu₂_s, ⟨du₂, hdu₂⟩, ⟨dsu₂, hdsu₂⟩⟩
  have eq₁ := h₁.2 u₂ du₁ du₂ dsu₁ dsu₂ h₂_inV hdu₁ hdu₂ hdsu₁ hdsu₂
  have eq₂ := h₂.2 u₁ du₂ du₁ dsu₂ dsu₁ h₁_inV hdu₂ hdu₁ hdsu₂ hdsu₁
  calc ⟪u₁, f₂⟫_ℂ
      = starRingEnd ℂ ⟪f₂, u₁⟫_ℂ := (inner_conj_symm u₁ f₂).symm
    _ = starRingEnd ℂ (⟪du₂, du₁⟫_ℂ + ⟪dsu₂, dsu₁⟫_ℂ) := by rw [← eq₂]
    _ = ⟪du₁, du₂⟫_ℂ + ⟪dsu₁, dsu₂⟫_ℂ := by
        rw [map_add, inner_conj_symm du₁ du₂, inner_conj_symm dsu₁ dsu₂]
    _ = ⟪f₁, u₂⟫_ℂ := eq₁

/-- Energy identity on open `D`: `⟪f, u⟫ = Q(u)` for any `∂̄`-Neumann solution `u` of `f`. -/
theorem IsDbarNeumannSol.inner_eq_qform {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {f u : L2Form n (q + 1)} (hu : IsDbarNeumannSol D f u) :
    ⟪f, u⟫_ℂ = (Qform D u : ℂ) := by
  have hu_inV : InV D u := hu.1
  rcases hu.1 with ⟨_, ⟨du, hdu⟩, ⟨dsu, hdsu⟩⟩
  have heq := hu.2 u du du dsu dsu hu_inV hdu hdu hdsu hdsu
  rw [← heq, Qform_eq hD hdu hdsu]
  simp [inner_self_eq_norm_sq_to_K]

theorem IsDbarNeumannSol.qform_eq_re_inner {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {f u : L2Form n (q + 1)} (hu : IsDbarNeumannSol D f u) :
    Qform D u = (⟪f, u⟫_ℂ).re := by
  have h := congrArg Complex.re (hu.inner_eq_qform hD)
  simpa using h.symm

/-- Minimum-norm property of `∂̄*`-exact solutions: if `s = ∂̄*u` solves `∂̄s = f`, then `s` has
minimal `L²`-norm among all `w` supported in `D` solving `∂̄w = f`. -/
theorem IsDbarStar.norm_le_of_isDbar {D : Set (Cn n)} {q : ℕ}
    {u f : L2Form n (q + 1)} {s w : L2Form n q}
    (hs : IsDbarStar D u s) (hsf : IsDbar D s f)
    (hw_supp : SupportedIn D w) (hwf : IsDbar D w f) :
    ‖s‖ ≤ ‖w‖ := by
  have hdiff_closed : IsDbarClosed D (w - s) :=
    ⟨(supportedInSubmodule D q).sub_mem hw_supp hs.1, by simpa using hwf.sub hsf⟩
  have horth : ⟪s, w - s⟫_ℂ = 0 := by
    have h0 := hs.inner_eq_zero_of_isDbarClosed hdiff_closed
    exact inner_eq_zero_symm.mp h0
  have hpyth : ‖w‖ ^ 2 = ‖s‖ ^ 2 + ‖w - s‖ ^ 2 := by
    have hw_eq : w = s + (w - s) := (add_sub_cancel s w).symm
    conv_lhs => rw [hw_eq]
    rw [norm_add_sq (𝕜 := ℂ) s (w - s), horth]
    simp
  have hsq : ‖s‖ ^ 2 ≤ ‖w‖ ^ 2 := by linarith [sq_nonneg ‖w - s‖]
  nlinarith [norm_nonneg s, norm_nonneg w]

/-- **Canonical `∂̄`-Solution Theorem for `IsDbarNeumannSol`** (paper, §7.1, §8.1): on any open set
`D ⊆ ℂⁿ`, if `f` is `∂̄`-closed (`IsDbarClosed D f`), `u` is a `∂̄`-Neumann solution for `f`, and
`s = ∂̄*u`, then `∂̄u = 0` (`IsDbarClosed D u`) and `∂̄s = f` (`IsDbar D s f`). -/
theorem IsDbarNeumannSol.isDbar_of_isDbarClosed {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    {f u : L2Form n (q + 1)} {s : L2Form n q}
    (hf : IsDbarClosed D f) (hu : IsDbarNeumannSol D f u) (hs : IsDbarStar D u s) :
    IsDbar D s f ∧ IsDbarClosed D u := by
  let C := dbarHilbertComplex D hD
  let K := (C.T (q + 1)).ker
  rcases hu.1 with ⟨hu_supp, ⟨du, hdu⟩, _⟩
  let f_sub : C.H (q + 1) := ⟨f, hf.1⟩
  let u_sub : C.H (q + 1) := ⟨u, hu_supp⟩
  let s_sub : C.H q := ⟨s, hs.1⟩
  have hf_ker : f_sub ∈ K := hf.2
  have hus_adj : (u_sub, s_sub) ∈ (C.T q).adjoint.graph := (mem_dbar_adjoint_iff hD).mpr hs
  -- Step 1: Project `u_sub` onto `K = ker T_{q+1}` to show `du = 0`.
  let Pu := K.starProjection u_sub
  obtain ⟨hPu_ker, hPu_adj, _, _⟩ := C.proj_ker_mem_adjoint q hus_adj
  have hPu_dbar : IsDbar D Pu.1 0 := hPu_ker
  have hPu_star : IsDbarStar D Pu.1 s := (mem_dbar_adjoint_iff hD).mp hPu_adj
  have hdiff_dbar : IsDbar D (u - Pu.1) du := by simpa using hdu.sub hPu_dbar
  have hdiff_star : IsDbarStar D (u - Pu.1) 0 := by simpa using hs.sub hPu_star
  have hdiff_inV : InV D (u - Pu.1) :=
    ⟨(u_sub - Pu).2, ⟨du, hdiff_dbar⟩, ⟨0, hdiff_star⟩⟩
  have horth_u : ⟪f_sub, u_sub - Pu⟫_ℂ = 0 :=
    (K.mem_orthogonal (u_sub - Pu)).mp (K.sub_starProjection_mem_orthogonal u_sub) f_sub hf_ker
  have hdu_zero_ip := hu.2 (u - Pu.1) du du s 0 hdiff_inV hdu hdiff_dbar hs hdiff_star
  have hfv_zero : ⟪f, u - Pu.1⟫_ℂ = 0 := horth_u
  rw [inner_zero_right, add_zero, hfv_zero] at hdu_zero_ip
  have hdu0 : du = 0 := inner_self_eq_zero.mp hdu_zero_ip
  have hu_closed : IsDbarClosed D u := ⟨hu_supp, hdu0 ▸ hdu⟩
  -- Step 2: Use von Neumann's double-adjoint theorem `(T_q)** = T_q` to prove `IsDbar D s f`.
  have hsf_graph : (s_sub, f_sub) ∈ (C.T q).graph := by
    rw [← (C.T q).adjoint_adjoint]
    intro b g hbg
    let Pb := K.starProjection b
    obtain ⟨hPb_ker, hPb_adj, _, _⟩ := C.proj_ker_mem_adjoint q hbg
    have hPb_dbar : IsDbar D Pb.1 0 := hPb_ker
    have hPb_star : IsDbarStar D Pb.1 g.1 := (mem_dbar_adjoint_iff hD).mp hPb_adj
    have hPb_inV : InV D Pb.1 := ⟨Pb.2, ⟨0, hPb_dbar⟩, ⟨g.1, hPb_star⟩⟩
    have heq_Pb := hu.2 Pb.1 0 0 s g.1 hPb_inV hu_closed.2 hPb_dbar hs hPb_star
    simp only [inner_zero_left, zero_add] at heq_Pb
    have horth_b : ⟪f_sub, b - Pb⟫_ℂ = 0 :=
      (K.mem_orthogonal (b - Pb)).mp (K.sub_starProjection_mem_orthogonal b) f_sub hf_ker
    have hfb_eq : ⟪f, Pb.1⟫_ℂ = ⟪f, b.1⟫_ℂ := by
      have hsub : ⟪f, b.1⟫_ℂ - ⟪f, Pb.1⟫_ℂ = 0 := by
        rw [← inner_sub_right]
        exact horth_b
      exact (sub_eq_zero.mp hsub).symm
    have hsg_eq : ⟪s_sub, g⟫_ℂ = ⟪f_sub, b⟫_ℂ := heq_Pb.trans hfb_eq
    calc ⟪g, s_sub⟫_ℂ
        = starRingEnd ℂ ⟪s_sub, g⟫_ℂ := (inner_conj_symm g s_sub).symm
      _ = starRingEnd ℂ ⟪f_sub, b⟫_ℂ := by rw [hsg_eq]
      _ = ⟪b, f_sub⟫_ℂ := inner_conj_symm b f_sub
  exact ⟨(mem_dbar_graph_iff hD).mp hsf_graph, hu_closed⟩

/-! ### `dbarNeumannOp` API -/

private lemma ortho_decomp_supportedIn (D : Set (Cn n)) (q : ℕ) (f : L2Form n q) :
    ∃ w : L2Form n q, SupportedIn D w ∧
      ∀ g : L2Form n q, SupportedIn D g → ⟪g, f - w⟫_ℂ = 0 := by
  let M : Submodule ℂ (L2Form n q) := supportedInSubmodule D q
  obtain ⟨w, hwM, hfw⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := M) f
  refine ⟨w, hwM, fun g hg => ?_⟩
  exact (M.mem_orthogonal (f - w)).mp hfw g hg

private lemma inner_eq_zero_of_supportedIn_compl {D : Set (Cn n)} (hD : MeasurableSet D) {q : ℕ}
    {g f : L2Form n q} (hg : SupportedIn D g) (hf : SupportedIn Dᶜ f) :
    ⟪g, f⟫_ℂ = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun I _ => ?_
  rw [L2.inner_def]
  have hg_out : ∀ᵐ x ∂volume, x ∉ D → ((g.ofLp I : L2Fn n) : Cn n → ℂ) x = 0 := by
    have hr : ∀ᵐ x ∂(volume.restrict Dᶜ), ((g.ofLp I : L2Fn n) : Cn n → ℂ) x = 0 :=
      (hg I).mono fun _ hx => hx
    rwa [ae_restrict_iff' hD.compl] at hr
  have hf_in : ∀ᵐ x ∂volume, x ∈ D → ((f.ofLp I : L2Fn n) : Cn n → ℂ) x = 0 := by
    have hr : ∀ᵐ x ∂(volume.restrict Dᶜᶜ), ((f.ofLp I : L2Fn n) : Cn n → ℂ) x = 0 :=
      (hf I).mono fun _ hx => hx
    rw [compl_compl] at hr
    rwa [ae_restrict_iff' hD] at hr
  have hae : (fun x => ⟪((g.ofLp I : L2Fn n) : Cn n → ℂ) x,
      ((f.ofLp I : L2Fn n) : Cn n → ℂ) x⟫_ℂ) =ᵐ[volume] 0 := by
    filter_upwards [hg_out, hf_in] with x hgx hfx
    by_cases hx : x ∈ D
    · simp [hfx hx]
    · simp [hgx hx]
  rw [integral_congr_ae hae]
  simp

/-- **Unconditional Uniqueness of the `dbarNeumannOp` Specification:**
For *every* set `D : Set (Cn n)`, at most one continuous linear operator
`N : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1)` solves `IsDbarNeumannSol D` on `SupportedIn D` and
vanishes on `(SupportedIn D)ᗮ`. -/
theorem dbarNeumannOp_pred_unique (D : Set (Cn n)) (q : ℕ)
    {N₁ N₂ : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1)}
    (h₁ : (∀ f, SupportedIn D f → IsDbarNeumannSol D f (N₁ f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → N₁ f = 0))
    (h₂ : (∀ f, SupportedIn D f → IsDbarNeumannSol D f (N₂ f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → N₂ f = 0)) :
    N₁ = N₂ := by
  have h_on_D : ∀ f, SupportedIn D f → N₁ f = N₂ f := by
    intro f hf
    have hs₁ := h₁.1 f hf
    have hs₂ := h₂.1 f hf
    obtain ⟨hdw, hdsw⟩ := hs₁.sub_dbar_and_dbarStar_zero hs₂
    set w := N₁ f - N₂ f
    have hw_inV : InV D w := hs₁.1.sub hs₂.1
    have hs_w := h₁.1 w hw_inV.1
    rcases hs_w.1 with ⟨_, ⟨du', hdu'⟩, ⟨dsu', hdsu'⟩⟩
    have eq_w := hs_w.2 w du' 0 dsu' 0 hw_inV hdu' hdw hdsu' hdsw
    simp only [inner_zero_right, add_zero] at eq_w
    exact sub_eq_zero.mp (inner_self_eq_zero.mp eq_w.symm)
  ext f : 1
  obtain ⟨w, hw, hperp⟩ := ortho_decomp_supportedIn D (q + 1) f
  calc N₁ f
      = N₁ (f - w) + N₁ w := by rw [← map_add, sub_add_cancel]
    _ = N₂ (f - w) + N₂ w := by rw [h₁.2 (f - w) hperp, h₂.2 (f - w) hperp, h_on_D w hw]
    _ = N₂ f := by rw [← map_add, sub_add_cancel]

/-- Characterization of `dbarNeumannOp D q`: any operator `N` satisfying both clauses of the
defining specification equals `dbarNeumannOp D q`. -/
theorem dbarNeumannOp_unique (D : Set (Cn n)) (q : ℕ)
    (N : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1))
    (hsol : ∀ f, SupportedIn D f → IsDbarNeumannSol D f (N f))
    (horth : ∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → N f = 0) :
    dbarNeumannOp D q = N := by
  have hex : ∃ N' : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1),
      (∀ f, SupportedIn D f → IsDbarNeumannSol D f (N' f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → N' f = 0) :=
    ⟨N, hsol, horth⟩
  unfold dbarNeumannOp
  simp only [hex, ↓reduceDIte]
  exact dbarNeumannOp_pred_unique D q (Classical.choose_spec hex) ⟨hsol, horth⟩

theorem dbarNeumannOp_sol_of_exists {D : Set (Cn n)} {q : ℕ}
    (hex : ∃ N : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1),
      (∀ f, SupportedIn D f → IsDbarNeumannSol D f (N f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → N f = 0))
    {f : L2Form n (q + 1)} (hf : SupportedIn D f) :
    IsDbarNeumannSol D f (dbarNeumannOp D q f) := by
  unfold dbarNeumannOp
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).1 f hf

/-- `dbarNeumannOp D q` vanishes unconditionally on `(SupportedIn D)ᗮ` (in both branches of `if`). -/
theorem dbarNeumannOp_eq_zero_of_ortho (D : Set (Cn n)) (q : ℕ) {f : L2Form n (q + 1)}
    (horth : ∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) :
    dbarNeumannOp D q f = 0 := by
  unfold dbarNeumannOp
  split_ifs with hex
  · exact (Classical.choose_spec hex).2 f horth
  · simp

theorem dbarNeumannOp_eq_zero_of_supportedIn_compl {D : Set (Cn n)} (hD : MeasurableSet D)
    (q : ℕ) {f : L2Form n (q + 1)} (hf : SupportedIn Dᶜ f) :
    dbarNeumannOp D q f = 0 :=
  dbarNeumannOp_eq_zero_of_ortho D q fun _ hg => inner_eq_zero_of_supportedIn_compl hD hg hf

/-- `dbarNeumannOp D q f` is supported in `D` unconditionally for every `D`, `q`, and `f`. -/
theorem dbarNeumannOp_supportedIn (D : Set (Cn n)) (q : ℕ) (f : L2Form n (q + 1)) :
    SupportedIn D (dbarNeumannOp D q f) := by
  unfold dbarNeumannOp
  split_ifs with hex
  · obtain ⟨w, hw, hperp⟩ := ortho_decomp_supportedIn D (q + 1) f
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex f = Classical.choose hex w := by
      calc Classical.choose hex f
          = Classical.choose hex (f - w) + Classical.choose hex w := by
            rw [← map_add, sub_add_cancel]
        _ = Classical.choose hex w := by rw [hspec.2 (f - w) hperp, zero_add]
    rw [heq]
    exact (hspec.1 w hw).supportedIn
  · exact supportedIn_zero D

theorem dbarNeumannOp_comp_restrictForm {D : Set (Cn n)} (hD : MeasurableSet D)
    (q : ℕ) (f : L2Form n (q + 1)) :
    dbarNeumannOp D q (restrictForm D hD f) = dbarNeumannOp D q f := by
  have horth : ∀ g : L2Form n (q + 1), SupportedIn D g →
      ⟪g, f - restrictForm D hD f⟫_ℂ = 0 := by
    intro g hg
    rw [inner_sub_right, sub_eq_zero]
    have h1 := inner_restrictForm_of_supportedIn hD f g hg
    calc ⟪g, f⟫_ℂ
        = starRingEnd ℂ ⟪f, g⟫_ℂ := (inner_conj_symm g f).symm
      _ = starRingEnd ℂ ⟪restrictForm D hD f, g⟫_ℂ := by rw [← h1]
      _ = ⟪g, restrictForm D hD f⟫_ℂ := inner_conj_symm g (restrictForm D hD f)
  have h0 := dbarNeumannOp_eq_zero_of_ortho D q horth
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

/-- Unconditional self-adjointness of `dbarNeumannOp D q` on all of `L2Form n (q + 1)`. -/
theorem dbarNeumannOp_inner_symm (D : Set (Cn n)) (q : ℕ)
    (f₁ f₂ : L2Form n (q + 1)) :
    ⟪dbarNeumannOp D q f₁, f₂⟫_ℂ = ⟪f₁, dbarNeumannOp D q f₂⟫_ℂ := by
  obtain ⟨w₁, hw₁, hp₁⟩ := ortho_decomp_supportedIn D (q + 1) f₁
  obtain ⟨w₂, hw₂, hp₂⟩ := ortho_decomp_supportedIn D (q + 1) f₂
  have hN₁ : dbarNeumannOp D q f₁ = dbarNeumannOp D q w₁ := by
    have h0 := dbarNeumannOp_eq_zero_of_ortho D q hp₁
    rwa [map_sub, sub_eq_zero] at h0
  have hN₂ : dbarNeumannOp D q f₂ = dbarNeumannOp D q w₂ := by
    have h0 := dbarNeumannOp_eq_zero_of_ortho D q hp₂
    rwa [map_sub, sub_eq_zero] at h0
  have horth₁ : ⟪dbarNeumannOp D q w₁, f₂ - w₂⟫_ℂ = 0 :=
    hp₂ _ (dbarNeumannOp_supportedIn D q w₁)
  have horth₂ : ⟪f₁ - w₁, dbarNeumannOp D q w₂⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (hp₁ _ (dbarNeumannOp_supportedIn D q w₂))
  have hlhs : ⟪dbarNeumannOp D q w₁, f₂⟫_ℂ = ⟪dbarNeumannOp D q w₁, w₂⟫_ℂ := by
    have h : ⟪dbarNeumannOp D q w₁, f₂⟫_ℂ - ⟪dbarNeumannOp D q w₁, w₂⟫_ℂ = 0 := by
      rwa [← inner_sub_right]
    exact sub_eq_zero.mp h
  have hrhs : ⟪f₁, dbarNeumannOp D q w₂⟫_ℂ = ⟪w₁, dbarNeumannOp D q w₂⟫_ℂ := by
    have h : ⟪f₁, dbarNeumannOp D q w₂⟫_ℂ - ⟪w₁, dbarNeumannOp D q w₂⟫_ℂ = 0 := by
      rwa [← inner_sub_left]
    exact sub_eq_zero.mp h
  rw [hN₁, hN₂, hlhs, hrhs]
  unfold dbarNeumannOp
  split_ifs with hex
  · have hspec := Classical.choose_spec hex
    exact (hspec.1 w₁ hw₁).inner_symm (hspec.1 w₂ hw₂)
  · simp

/-- Energy identity `⟪f, N f⟫ = Q(N f)` on all of `L2Form n (q + 1)` for open `D`. -/
theorem dbarNeumannOp_inner_self_eq_qform {D : Set (Cn n)} (hD : IsOpen D) (q : ℕ)
    (f : L2Form n (q + 1)) :
    ⟪f, dbarNeumannOp D q f⟫_ℂ = (Qform D (dbarNeumannOp D q f) : ℂ) := by
  obtain ⟨w, hw, hp⟩ := ortho_decomp_supportedIn D (q + 1) f
  have hN : dbarNeumannOp D q f = dbarNeumannOp D q w := by
    have h0 := dbarNeumannOp_eq_zero_of_ortho D q hp
    rwa [map_sub, sub_eq_zero] at h0
  have horth : ⟪f - w, dbarNeumannOp D q w⟫_ℂ = 0 :=
    inner_eq_zero_symm.mp (hp _ (dbarNeumannOp_supportedIn D q w))
  have hfw : ⟪f, dbarNeumannOp D q w⟫_ℂ = ⟪w, dbarNeumannOp D q w⟫_ℂ := by
    have h : ⟪f, dbarNeumannOp D q w⟫_ℂ - ⟪w, dbarNeumannOp D q w⟫_ℂ = 0 := by
      rwa [← inner_sub_left]
    exact sub_eq_zero.mp h
  rw [hN, hfw]
  unfold dbarNeumannOp
  split_ifs with hex
  · exact ((Classical.choose_spec hex).1 w hw).inner_eq_qform hD
  · simp [Qform_zero hD]

theorem dbarNeumannOp_inner_self_re_nonneg {D : Set (Cn n)} (hD : IsOpen D) (q : ℕ)
    (f : L2Form n (q + 1)) :
    0 ≤ (⟪f, dbarNeumannOp D q f⟫_ℂ).re := by
  rw [dbarNeumannOp_inner_self_eq_qform hD q f]
  simpa using Qform_nonneg D (dbarNeumannOp D q f)

/-! ### `canonicalSolOp` API -/

/-- **Uniqueness of the `canonicalSolOp` Specification:**
On any open set `D ⊆ ℂⁿ`, at most one continuous linear operator
`S : L2Form n (q + 1) →L[ℂ] L2Form n q` satisfies `IsDbarStar D (dbarNeumannOp D q f) (S f)` on
`SupportedIn D` and vanishes on `(SupportedIn D)ᗮ`. -/
theorem canonicalSolOp_pred_unique {D : Set (Cn n)} (hD : IsOpen D) (q : ℕ)
    {S₁ S₂ : L2Form n (q + 1) →L[ℂ] L2Form n q}
    (h₁ : (∀ f, SupportedIn D f → IsDbarStar D (dbarNeumannOp D q f) (S₁ f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → S₁ f = 0))
    (h₂ : (∀ f, SupportedIn D f → IsDbarStar D (dbarNeumannOp D q f) (S₂ f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → S₂ f = 0)) :
    S₁ = S₂ := by
  ext f : 1
  obtain ⟨w, hw, hperp⟩ := ortho_decomp_supportedIn D (q + 1) f
  have heq_w : S₁ w = S₂ w := (h₁.1 w hw).unique hD (h₂.1 w hw)
  calc S₁ f
      = S₁ (f - w) + S₁ w := by rw [← map_add, sub_add_cancel]
    _ = S₂ (f - w) + S₂ w := by rw [h₁.2 (f - w) hperp, h₂.2 (f - w) hperp, heq_w]
    _ = S₂ f := by rw [← map_add, sub_add_cancel]

theorem canonicalSolOp_unique {D : Set (Cn n)} (hD : IsOpen D) (q : ℕ)
    (S : L2Form n (q + 1) →L[ℂ] L2Form n q)
    (hstar : ∀ f, SupportedIn D f → IsDbarStar D (dbarNeumannOp D q f) (S f))
    (horth : ∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → S f = 0) :
    canonicalSolOp D q = S := by
  have hex : ∃ S' : L2Form n (q + 1) →L[ℂ] L2Form n q,
      (∀ f, SupportedIn D f → IsDbarStar D (dbarNeumannOp D q f) (S' f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → S' f = 0) :=
    ⟨S, hstar, horth⟩
  unfold canonicalSolOp
  simp only [hex, ↓reduceDIte]
  exact canonicalSolOp_pred_unique hD q (Classical.choose_spec hex) ⟨hstar, horth⟩

theorem canonicalSolOp_dbarStar_of_exists {D : Set (Cn n)} {q : ℕ}
    (hex : ∃ S : L2Form n (q + 1) →L[ℂ] L2Form n q,
      (∀ f, SupportedIn D f → IsDbarStar D (dbarNeumannOp D q f) (S f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → S f = 0))
    {f : L2Form n (q + 1)} (hf : SupportedIn D f) :
    IsDbarStar D (dbarNeumannOp D q f) (canonicalSolOp D q f) := by
  unfold canonicalSolOp
  simp only [hex, ↓reduceDIte]
  exact (Classical.choose_spec hex).1 f hf

/-- `canonicalSolOp D q` vanishes unconditionally on `(SupportedIn D)ᗮ`. -/
theorem canonicalSolOp_eq_zero_of_ortho (D : Set (Cn n)) (q : ℕ) {f : L2Form n (q + 1)}
    (horth : ∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) :
    canonicalSolOp D q f = 0 := by
  unfold canonicalSolOp
  split_ifs with hex
  · exact (Classical.choose_spec hex).2 f horth
  · simp

theorem canonicalSolOp_eq_zero_of_supportedIn_compl {D : Set (Cn n)} (hD : MeasurableSet D)
    (q : ℕ) {f : L2Form n (q + 1)} (hf : SupportedIn Dᶜ f) :
    canonicalSolOp D q f = 0 :=
  canonicalSolOp_eq_zero_of_ortho D q fun _ hg => inner_eq_zero_of_supportedIn_compl hD hg hf

/-- `canonicalSolOp D q f` is supported in `D` unconditionally for every `D`, `q`, and `f`. -/
theorem canonicalSolOp_supportedIn (D : Set (Cn n)) (q : ℕ) (f : L2Form n (q + 1)) :
    SupportedIn D (canonicalSolOp D q f) := by
  unfold canonicalSolOp
  split_ifs with hex
  · obtain ⟨w, hw, hperp⟩ := ortho_decomp_supportedIn D (q + 1) f
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex f = Classical.choose hex w := by
      calc Classical.choose hex f
          = Classical.choose hex (f - w) + Classical.choose hex w := by
            rw [← map_add, sub_add_cancel]
        _ = Classical.choose hex w := by rw [hspec.2 (f - w) hperp, zero_add]
    rw [heq]
    exact (hspec.1 w hw).1
  · exact supportedIn_zero D

theorem canonicalSolOp_comp_restrictForm {D : Set (Cn n)} (hD : MeasurableSet D)
    (q : ℕ) (f : L2Form n (q + 1)) :
    canonicalSolOp D q (restrictForm D hD f) = canonicalSolOp D q f := by
  have horth : ∀ g : L2Form n (q + 1), SupportedIn D g →
      ⟪g, f - restrictForm D hD f⟫_ℂ = 0 := by
    intro g hg
    rw [inner_sub_right, sub_eq_zero]
    have h1 := inner_restrictForm_of_supportedIn hD f g hg
    calc ⟪g, f⟫_ℂ
        = starRingEnd ℂ ⟪f, g⟫_ℂ := (inner_conj_symm g f).symm
      _ = starRingEnd ℂ ⟪restrictForm D hD f, g⟫_ℂ := by rw [← h1]
      _ = ⟪g, restrictForm D hD f⟫_ℂ := inner_conj_symm g (restrictForm D hD f)
  have h0 := canonicalSolOp_eq_zero_of_ortho D q horth
  rw [map_sub, sub_eq_zero] at h0
  exact h0.symm

/-- `canonicalSolOp D q f` is unconditionally orthogonal to every `∂̄`-closed form `w` on `D`. -/
theorem canonicalSolOp_inner_eq_zero_of_isDbarClosed (D : Set (Cn n)) (q : ℕ)
    (f : L2Form n (q + 1)) {w : L2Form n q} (hw : IsDbarClosed D w) :
    ⟪w, canonicalSolOp D q f⟫_ℂ = 0 := by
  obtain ⟨v, hv, hperp⟩ := ortho_decomp_supportedIn D (q + 1) f
  have hS : canonicalSolOp D q f = canonicalSolOp D q v := by
    have h0 := canonicalSolOp_eq_zero_of_ortho D q hperp
    rwa [map_sub, sub_eq_zero] at h0
  rw [hS]
  unfold canonicalSolOp
  split_ifs with hex
  · exact ((Classical.choose_spec hex).1 v hv).inner_eq_zero_of_isDbarClosed hw
  · simp

/-- **Canonical Minimum-Norm Solution Theorem for `canonicalSolOp`:**
On an open set `D ⊆ ℂⁿ`, whenever `dbarNeumannOp D q` and `canonicalSolOp D q` exist, for every
`∂̄`-closed form `f` (`IsDbarClosed D f`), `s = canonicalSolOp D q f` solves `IsDbar D s f` and
minimizes `‖w‖` among all `w` supported in `D` solving `IsDbar D w f`. -/
theorem canonicalSolOp_isDbar_of_isDbarClosed {D : Set (Cn n)} (hD : IsOpen D) {q : ℕ}
    (hexN : ∃ N : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1),
      (∀ f, SupportedIn D f → IsDbarNeumannSol D f (N f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → N f = 0))
    (hexS : ∃ S : L2Form n (q + 1) →L[ℂ] L2Form n q,
      (∀ f, SupportedIn D f → IsDbarStar D (dbarNeumannOp D q f) (S f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → S f = 0))
    {f : L2Form n (q + 1)} (hf : IsDbarClosed D f) :
    IsDbar D (canonicalSolOp D q f) f ∧
      ∀ w : L2Form n q, SupportedIn D w → IsDbar D w f → ‖canonicalSolOp D q f‖ ≤ ‖w‖ := by
  have hsol := dbarNeumannOp_sol_of_exists hexN hf.1
  have hstar := canonicalSolOp_dbarStar_of_exists hexS hf.1
  have hdbar := (hsol.isDbar_of_isDbarClosed hD hf hstar).1
  exact ⟨hdbar, fun w hw hwf => hstar.norm_le_of_isDbar hdbar hw hwf⟩

end DbarNeumann

end CConvexGromov
