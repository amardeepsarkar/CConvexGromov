import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.Spectral
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Foundations.API.Spectral

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 13.1: Eigenvalue and Schatten bounds from zero extension

Paper reference: Section 13, Theorem 13.1 (`[thm:spectral]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory Filter Set Topology FourierTransform
open scoped InnerProductSpace ENNReal NNReal Pointwise SchwartzMap

private lemma isCompactOp_of_forall_pos_approx {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂}
    (h : ∀ ε : ℝ, 0 < ε → ∃ j : ℕ, 1 ≤ j ∧ singularValueSeq T j < ε) :
    IsCompactOp T := by
  unfold IsCompactOp
  refine isCompact_iff_totallyBounded_isComplete.mpr ⟨totallyBounded_closure.mpr ?_,
    isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨j, hj, hlt⟩ := h (ε / 2) (half_pos hε)
  have hne : ({r : ℝ | ∃ R : H₁ →L[ℂ] H₂,
      FiniteDimensional ℂ (LinearMap.range R.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range R.toLinearMap) < j ∧ r = ‖T - R‖}).Nonempty := by
    refine ⟨‖T‖, 0, ?_, ?_, by simp⟩
    · change FiniteDimensional ℂ (LinearMap.range (0 : H₁ →ₗ[ℂ] H₂))
      rw [LinearMap.range_zero]
      infer_instance
    · change Module.finrank ℂ (LinearMap.range (0 : H₁ →ₗ[ℂ] H₂)) < j
      rw [LinearMap.range_zero, finrank_bot]
      omega
  obtain ⟨_, ⟨R, hfin, _, rfl⟩, hR_lt⟩ := exists_lt_of_csInf_lt hne hlt
  have hR_comp : IsCompactOp R := IsCompactOp.of_finiteDimensional_range R hfin
  have hR_tb : TotallyBounded (R '' Metric.ball (0 : H₁) 1) :=
    hR_comp.totallyBounded.subset subset_closure
  obtain ⟨t, ht_fin, ht_cov⟩ := Metric.totallyBounded_iff.mp hR_tb (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨y, hy_t, hy_dist⟩ := mem_iUnion₂.mp (ht_cov ⟨x, hx, rfl⟩)
  refine mem_iUnion₂.mpr ⟨y, hy_t, ?_⟩
  rw [Metric.mem_ball] at hx hy_dist ⊢
  have hx_le : ‖x‖ ≤ 1 := (by simpa [dist_zero_right] using hx : ‖x‖ < 1).le
  have hTR : dist (T x) (R x) ≤ ‖T - R‖ := by
    rw [dist_eq_norm, show T x - R x = (T - R) x from rfl]
    calc ‖(T - R) x‖ ≤ ‖T - R‖ * ‖x‖ := (T - R).le_opNorm x
      _ ≤ ‖T - R‖ * 1 := mul_le_mul_of_nonneg_left hx_le (norm_nonneg _)
      _ = ‖T - R‖ := mul_one _
  calc dist (T x) y
      ≤ dist (T x) (R x) + dist (R x) y := dist_triangle (T x) (R x) y
    _ < (ε / 2) + (ε / 2) := add_lt_add (hTR.trans_lt hR_lt) hy_dist
    _ = ε := add_halves ε

private lemma norm_le_of_symm_quad_bound {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) {δ : ℝ} (hδ : 0 ≤ δ)
    (hsym : ∀ x y : H, ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ)
    (hquad : ∀ x : H, ‖⟪T x, x⟫_ℂ‖ ≤ δ * ‖x‖ ^ 2) :
    ‖T‖ ≤ δ := by
  refine T.opNorm_le_bound hδ fun x => ?_
  by_cases hx0 : x = 0
  · simp [hx0]
  by_cases hTx0 : T x = 0
  · rw [hTx0, norm_zero]
    exact mul_nonneg hδ (norm_nonneg x)
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have hTx_pos : 0 < ‖T x‖ := norm_pos_iff.mpr hTx0
  let u : H := ((‖x‖ : ℂ)⁻¹) • x
  let v : H := ((‖T x‖ : ℂ)⁻¹) • T x
  have hu_norm : ‖u‖ = 1 := by
    simp [u, norm_smul, Complex.norm_real, inv_mul_cancel₀ hx_pos.ne']
  have hv_norm : ‖v‖ = 1 := by
    simp [v, norm_smul, Complex.norm_real, inv_mul_cancel₀ hTx_pos.ne']
  have hpol : ⟪T (u + v), u + v⟫_ℂ - ⟪T (u - v), u - v⟫_ℂ =
      2 * (⟪T u, v⟫_ℂ + starRingEnd ℂ ⟪T u, v⟫_ℂ) := by
    have hvu : ⟪T v, u⟫_ℂ = starRingEnd ℂ ⟪T u, v⟫_ℂ := by
      rw [hsym v u, ← inner_conj_symm]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]
    rw [hvu]
    ring
  have hre4 : 4 * (⟪T u, v⟫_ℂ).re =
      (⟪T (u + v), u + v⟫_ℂ).re - (⟪T (u - v), u - v⟫_ℂ).re := by
    have h := congrArg Complex.re hpol
    simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.add_re, Complex.conj_re] at h
    linarith
  have hsum_norm : ‖u + v‖ ^ 2 + ‖u - v‖ ^ 2 = 4 := by
    have hp := parallelogram_law_with_norm ℂ u v
    nlinarith [hu_norm, hv_norm]
  have hre_bound : 4 * (⟪T u, v⟫_ℂ).re ≤ 4 * δ := by
    calc 4 * (⟪T u, v⟫_ℂ).re
        = (⟪T (u + v), u + v⟫_ℂ).re - (⟪T (u - v), u - v⟫_ℂ).re := hre4
      _ ≤ ‖⟪T (u + v), u + v⟫_ℂ‖ + ‖⟪T (u - v), u - v⟫_ℂ‖ := by
          have h1 : (⟪T (u + v), u + v⟫_ℂ).re ≤ ‖⟪T (u + v), u + v⟫_ℂ‖ := Complex.re_le_norm _
          have h2 : -‖⟪T (u - v), u - v⟫_ℂ‖ ≤ (⟪T (u - v), u - v⟫_ℂ).re :=
            neg_le.mp (by simpa using Complex.re_le_norm (-⟪T (u - v), u - v⟫_ℂ))
          linarith
      _ ≤ δ * ‖u + v‖ ^ 2 + δ * ‖u - v‖ ^ 2 := add_le_add (hquad (u + v)) (hquad (u - v))
      _ = δ * (‖u + v‖ ^ 2 + ‖u - v‖ ^ 2) := by ring
      _ = 4 * δ := by rw [hsum_norm]; ring
  have hre_le : (⟪T u, v⟫_ℂ).re ≤ δ := by linarith
  have hinner_uv : (⟪T u, v⟫_ℂ).re = ‖T x‖ / ‖x‖ := by
    dsimp [u, v]
    rw [ContinuousLinearMap.map_smul, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K]
    simp only [map_inv₀, Complex.conj_ofReal, RCLike.ofReal_eq_complex_ofReal]
    have hc : ((‖x‖ : ℂ)⁻¹ * ((‖T x‖ : ℂ)⁻¹ * (‖T x‖ : ℂ) ^ 2)) = ((‖T x‖ / ‖x‖ : ℝ) : ℂ) := by
      push_cast
      field_simp [hx_pos.ne', hTx_pos.ne']
    exact (congrArg Complex.re hc).trans (Complex.ofReal_re _)
  rw [hinner_uv, div_le_iff₀ hx_pos] at hre_le
  exact hre_le

private lemma dbarNeumannOp_inV {n : ℕ} (D : Set (Cn n)) (q : ℕ) (f : L2Form n (q + 1)) :
    InV D (dbarNeumannOp D q f) := by
  unfold dbarNeumannOp
  split_ifs with hex
  · let M_sub : Submodule ℂ (L2Form n (q + 1)) := supportedInSubmodule D (q + 1)
    obtain ⟨w, hw, hfw⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := M_sub) f
    have hperp : ∀ g : L2Form n (q + 1), SupportedIn D g → ⟪g, f - w⟫_ℂ = 0 :=
      fun g hg => (M_sub.mem_orthogonal (f - w)).mp hfw g hg
    have hspec := Classical.choose_spec hex
    have heq : Classical.choose hex f = Classical.choose hex w := by
      calc Classical.choose hex f
          = Classical.choose hex (f - w) + Classical.choose hex w := by
            rw [← map_add, sub_add_cancel]
        _ = Classical.choose hex w := by rw [hspec.2 (f - w) hperp, zero_add]
    rw [heq]
    exact (hspec.1 w hw).inV
  · exact inV_zero D

private lemma finrank_le_of_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    {S₁ S₂ : Submodule ℂ V} [FiniteDimensional ℂ S₂] (hle : S₁ ≤ S₂) :
    Module.finrank ℂ S₁ ≤ Module.finrank ℂ S₂ := by
  rw [← LinearEquiv.finrank_eq (Submodule.comapSubtypeEquivOfLe hle)]
  exact (Submodule.comap S₂.subtype S₁).finrank_le

private lemma finrank_map_le {V₁ V₂ : Type*}
    [AddCommGroup V₁] [Module ℂ V₁] [AddCommGroup V₂] [Module ℂ V₂]
    (S : Submodule ℂ V₁) [FiniteDimensional ℂ S] (f : V₁ →ₗ[ℂ] V₂) :
    Module.finrank ℂ (S.map f) ≤ Module.finrank ℂ S := by
  rw [← LinearMap.range_domRestrict]
  have h := (LinearMap.ker (f.domRestrict S)).finrank_quotient_add_finrank
  rw [LinearEquiv.finrank_eq (f.domRestrict S).quotKerEquivRange] at h
  omega

private lemma finrank_sup_le {V : Type*} [AddCommGroup V] [Module ℂ V]
    (S₁ S₂ : Submodule ℂ V) [FiniteDimensional ℂ S₁] [FiniteDimensional ℂ S₂] :
    Module.finrank ℂ (S₁ ⊔ S₂ : Submodule ℂ V) ≤ Module.finrank ℂ S₁ + Module.finrank ℂ S₂ := by
  have h := Submodule.rank_add_le_rank_add_rank S₁ S₂
  rw [← Module.finrank_eq_rank, ← Module.finrank_eq_rank, ← Module.finrank_eq_rank,
    ← Nat.cast_add, Nat.cast_le] at h
  exact h

private lemma dbarNeumannOp_eigenvalue_le_of_subspace {n q : ℕ} {D : Set (Cn n)}
    (hD : IsOpen D) (W : Submodule ℂ (L2Form n (q + 1))) [FiniteDimensional ℂ W]
    {r : ℕ} (hr : Module.finrank ℂ W ≤ r) {δ : ℝ} (hδ : 0 ≤ δ)
    (happrox : ∀ u : L2Form n (q + 1), InV D u → ∃ w ∈ W, ‖u - w‖ ^ 2 ≤ δ * Qform D u) :
    ∀ j : ℕ, 2 * r + 1 ≤ j → eigenvalueSeq (dbarNeumannOp D q) j ≤ δ := by
  have : CompleteSpace W := FiniteDimensional.complete ℂ W
  let P : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1) := W.starProjection
  let Qproj : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1) :=
    ContinuousLinearMap.id ℂ (L2Form n (q + 1)) - P
  have hQ_apply : ∀ x : L2Form n (q + 1), Qproj x = x - P x := fun _ => rfl
  have hQ_orth : ∀ x y : L2Form n (q + 1), ⟪P x, Qproj y⟫_ℂ = 0 := fun x y =>
    (W.mem_orthogonal (y - P y)).mp (W.sub_starProjection_mem_orthogonal y)
      (P x) (W.starProjection_apply_mem x)
  have hQ_symm : ∀ x y : L2Form n (q + 1), ⟪Qproj x, y⟫_ℂ = ⟪x, Qproj y⟫_ℂ := by
    intro x y
    have h1 : ⟪Qproj x, P y⟫_ℂ = 0 := inner_eq_zero_symm.mp (hQ_orth y x)
    have h2 : ⟪P x, Qproj y⟫_ℂ = 0 := hQ_orth x y
    calc ⟪Qproj x, y⟫_ℂ
        = ⟪Qproj x, Qproj y + P y⟫_ℂ := by rw [hQ_apply y, sub_add_cancel]
      _ = ⟪Qproj x, Qproj y⟫_ℂ + ⟪Qproj x, P y⟫_ℂ := inner_add_right _ _ _
      _ = ⟪Qproj x, Qproj y⟫_ℂ + ⟪P x, Qproj y⟫_ℂ := by rw [h1, h2]
      _ = ⟪Qproj x + P x, Qproj y⟫_ℂ := (inner_add_left _ _ _).symm
      _ = ⟪x, Qproj y⟫_ℂ := by rw [hQ_apply x, sub_add_cancel]
  have hbest : ∀ (u w : L2Form n (q + 1)), w ∈ W → ‖Qproj u‖ ^ 2 ≤ ‖u - w‖ ^ 2 := by
    intro u w hw
    have hdiff_mem : P u - w ∈ W := W.sub_mem (W.starProjection_apply_mem u) hw
    have horth : ⟪Qproj u, P u - w⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((W.mem_orthogonal (u - P u)).mp
        (W.sub_starProjection_mem_orthogonal u) (P u - w) hdiff_mem)
    have hdecomp : u - w = Qproj u + (P u - w) := by rw [hQ_apply u]; abel
    have hpyth := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (Qproj u) (P u - w) horth
    rw [hdecomp]
    nlinarith [hpyth, sq_nonneg ‖P u - w‖]
  let N := dbarNeumannOp D q
  let R₁ := P.comp N
  let R₂ := (Qproj.comp N).comp P
  let K := R₁ + R₂
  let T := Qproj.comp (N.comp Qproj)
  have hNK : N - K = T := by
    ext x : 1
    simp only [K, R₁, R₂, T, Qproj, sub_apply, add_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub]
    abel
  have hR₁_sub : LinearMap.range R₁.toLinearMap ≤ W := by
    rintro _ ⟨x, rfl⟩
    exact W.starProjection_apply_mem (N x)
  have hR₁_fin : FiniteDimensional ℂ (LinearMap.range R₁.toLinearMap) :=
    Submodule.finiteDimensional_of_le hR₁_sub
  have hR₂_sub : LinearMap.range R₂.toLinearMap ≤ W.map (Qproj.comp N).toLinearMap := by
    rintro _ ⟨x, rfl⟩
    exact ⟨P x, W.starProjection_apply_mem x, rfl⟩
  have hR₂_fin : FiniteDimensional ℂ (LinearMap.range R₂.toLinearMap) :=
    Submodule.finiteDimensional_of_le hR₂_sub
  have hK_sub : LinearMap.range K.toLinearMap ≤
      LinearMap.range R₁.toLinearMap ⊔ LinearMap.range R₂.toLinearMap :=
    LinearMap.range_add_le R₁.toLinearMap R₂.toLinearMap
  have hK_fin : FiniteDimensional ℂ (LinearMap.range K.toLinearMap) :=
    Submodule.finiteDimensional_of_le hK_sub
  have hK_rank : Module.finrank ℂ (LinearMap.range K.toLinearMap) ≤ 2 * r := by
    have h1 : Module.finrank ℂ (LinearMap.range R₁.toLinearMap) ≤ r :=
      (finrank_le_of_le hR₁_sub).trans hr
    have h2 : Module.finrank ℂ (LinearMap.range R₂.toLinearMap) ≤ r :=
      (finrank_le_of_le hR₂_sub).trans ((finrank_map_le W _).trans hr)
    have hsup := finrank_sup_le (LinearMap.range R₁.toLinearMap) (LinearMap.range R₂.toLinearMap)
    have hle := finrank_le_of_le hK_sub
    omega
  have hT_symm : ∀ x y : L2Form n (q + 1), ⟪T x, y⟫_ℂ = ⟪x, T y⟫_ℂ := by
    intro x y
    change ⟪Qproj (N (Qproj x)), y⟫_ℂ = ⟪x, Qproj (N (Qproj y))⟫_ℂ
    rw [hQ_symm (N (Qproj x)) y, dbarNeumannOp_inner_symm D q (Qproj x) (Qproj y),
      ← hQ_symm x (N (Qproj y))]
  have hT_quad : ∀ f : L2Form n (q + 1), ‖⟪T f, f⟫_ℂ‖ ≤ δ * ‖f‖ ^ 2 := by
    intro f
    let g := Qproj f
    let u := N g
    have hTf : ⟪T f, f⟫_ℂ = (Qform D u : ℂ) := by
      calc ⟪T f, f⟫_ℂ
          = ⟪Qproj u, f⟫_ℂ := rfl
        _ = ⟪u, g⟫_ℂ := hQ_symm u f
        _ = ⟪g, N g⟫_ℂ := dbarNeumannOp_inner_symm D q g g
        _ = (Qform D u : ℂ) := dbarNeumannOp_inner_self_eq_qform hD q g
    have hQ_nn : 0 ≤ Qform D u := Qform_nonneg D u
    have hnorm_Tf : ‖⟪T f, f⟫_ℂ‖ = Qform D u := by
      rw [hTf, Complex.norm_real, Real.norm_of_nonneg hQ_nn]
    rw [hnorm_Tf]
    obtain ⟨w, hw, huw⟩ := happrox u (dbarNeumannOp_inV D q g)
    have hQu_sq : ‖Qproj u‖ ^ 2 ≤ δ * Qform D u := (hbest u w hw).trans huw
    have hcs : Qform D u ≤ ‖Qproj u‖ * ‖f‖ := by
      calc Qform D u
          = ‖⟪T f, f⟫_ℂ‖ := hnorm_Tf.symm
        _ = ‖⟪Qproj u, f⟫_ℂ‖ := rfl
        _ ≤ ‖Qproj u‖ * ‖f‖ := norm_inner_le_norm (Qproj u) f
    have hsq : (Qform D u) ^ 2 ≤ (δ * Qform D u) * ‖f‖ ^ 2 := by
      calc (Qform D u) ^ 2
          ≤ (‖Qproj u‖ * ‖f‖) ^ 2 := sq_le_sq' (by nlinarith [norm_nonneg (Qproj u), norm_nonneg f]) hcs
        _ = ‖Qproj u‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ 2
        _ ≤ (δ * Qform D u) * ‖f‖ ^ 2 := mul_le_mul_of_nonneg_right hQu_sq (sq_nonneg ‖f‖)
    rcases eq_or_lt_of_le hQ_nn with hQ0 | hQ_pos
    · rw [← hQ0]
      exact mul_nonneg hδ (sq_nonneg ‖f‖)
    · nlinarith
  have hT_norm : ‖T‖ ≤ δ := norm_le_of_symm_quad_bound T hδ hT_symm hT_quad
  intro j hj
  rw [eigenvalueSeq_eq_singularValueSeq]
  calc singularValueSeq N j
      ≤ ‖N - K‖ := singularValueSeq_le_of_finrank_lt N K hK_fin (by omega)
    _ = ‖T‖ := by rw [hNK]
    _ ≤ δ := hT_norm

private lemma sobolevWeight_high_freq_lower {s b : ℝ} (hs : 0 < s) (hb : 0 ≤ b) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (M : ℝ), 1 ≤ M → ∀ ξ : Cn n, M ≤ ‖ξ‖ →
      c * M ^ (2 * s) * (Real.log (Real.exp 1 + M)) ^ (-2 * b) ≤ sobolevWeight s b ξ := by
  have hnum : ∀ {n : ℕ} (ξ : Cn n), ‖ξ‖ ^ (2 * s) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
    intro n ξ
    calc ‖ξ‖ ^ (2 * s)
        = (‖ξ‖ ^ 2) ^ s := by rw [← Real.rpow_two, ← Real.rpow_mul (norm_nonneg ξ)]
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
          Real.rpow_le_rpow (sq_nonneg ‖ξ‖) (le_add_of_nonneg_left zero_le_one) hs.le
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · refine ⟨1, zero_lt_one, fun {n} M hM ξ hξ => ?_⟩
    simp only [sobolevWeight, mul_zero, Real.rpow_zero, div_one, mul_one, one_mul]
    exact (Real.rpow_le_rpow (by linarith) hξ (by linarith)).trans (hnum ξ)
  · let p : ℝ := s / b
    have hp : 0 < p := div_pos hs hb_pos
    let A : ℝ := (Real.exp 1 ^ p / p) ^ (2 * b)
    have hA : 0 < A := Real.rpow_pos_of_pos
      (div_pos (Real.rpow_pos_of_pos (Real.exp_pos 1) p) hp) (2 * b)
    refine ⟨A⁻¹, inv_pos.mpr hA, fun {n} M hM ξ hξ => ?_⟩
    have hM_pos : 0 < M := zero_lt_one.trans_le hM
    let u : ℝ := ‖ξ‖ / M
    have hu_ge : 1 ≤ u := (one_le_div hM_pos).mpr hξ
    have hu_pos : 0 < u := zero_lt_one.trans_le hu_ge
    have hξ_eq : ‖ξ‖ = M * u := by dsimp [u]; exact (mul_div_cancel₀ ‖ξ‖ hM_pos.ne').symm
    have heM_pos : 0 < Real.exp 1 + M := by linarith [Real.exp_pos 1]
    have hlogM_ge : 1 ≤ Real.log (Real.exp 1 + M) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 + M) := Real.log_le_log (Real.exp_pos 1) (by linarith)
    have hlogM_pos : 0 < Real.log (Real.exp 1 + M) := zero_lt_one.trans_le hlogM_ge
    have hlog_xi : Real.log (Real.exp 1 + ‖ξ‖) ≤
        Real.log (Real.exp 1 + M) * (1 + Real.log u) := by
      have he_le : Real.exp 1 + ‖ξ‖ ≤ (Real.exp 1 + M) * u := by
        rw [hξ_eq]
        nlinarith [Real.exp_pos 1]
      have hlu_nn : 0 ≤ Real.log u := Real.log_nonneg hu_ge
      calc Real.log (Real.exp 1 + ‖ξ‖)
          ≤ Real.log ((Real.exp 1 + M) * u) :=
            Real.log_le_log (exp_one_add_norm_pos ξ) he_le
        _ = Real.log (Real.exp 1 + M) + Real.log u := Real.log_mul heM_pos.ne' hu_pos.ne'
        _ ≤ Real.log (Real.exp 1 + M) * (1 + Real.log u) := by nlinarith
    have h1_log_u : 1 + Real.log u ≤ (Real.exp 1 ^ p / p) * u ^ p := by
      have heu_pos : 0 < Real.exp 1 * u := mul_pos (Real.exp_pos 1) hu_pos
      have h1 : p * (1 + Real.log u) ≤ (Real.exp 1 * u) ^ p := by
        have hlog_eu : 1 + Real.log u = Real.log (Real.exp 1 * u) := by
          rw [Real.log_mul (Real.exp_pos 1).ne' hu_pos.ne', Real.log_exp]
        rw [hlog_eu, ← Real.log_rpow heu_pos p]
        exact (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos heu_pos p)).trans (by linarith)
      rw [Real.mul_rpow (Real.exp_pos 1).le hu_pos.le] at h1
      rw [div_mul_eq_mul_div, le_div_iff₀ hp]
      linarith
    have hden : (Real.log (Real.exp 1 + ‖ξ‖)) ^ (2 * b) ≤
        A * (Real.log (Real.exp 1 + M)) ^ (2 * b) * u ^ (2 * s) := by
      have hprod_le : Real.log (Real.exp 1 + ‖ξ‖) ≤
          Real.log (Real.exp 1 + M) * ((Real.exp 1 ^ p / p) * u ^ p) :=
        hlog_xi.trans (mul_le_mul_of_nonneg_left h1_log_u hlogM_pos.le)
      have h2b_pos : 0 ≤ 2 * b := by linarith
      calc (Real.log (Real.exp 1 + ‖ξ‖)) ^ (2 * b)
          ≤ (Real.log (Real.exp 1 + M) * ((Real.exp 1 ^ p / p) * u ^ p)) ^ (2 * b) :=
            Real.rpow_le_rpow (log_exp_one_add_norm_pos ξ).le hprod_le h2b_pos
        _ = (Real.log (Real.exp 1 + M)) ^ (2 * b) *
            ((Real.exp 1 ^ p / p) ^ (2 * b) * (u ^ p) ^ (2 * b)) := by
            rw [Real.mul_rpow hlogM_pos.le (by positivity),
              Real.mul_rpow (by positivity) (Real.rpow_nonneg hu_pos.le p)]
        _ = A * (Real.log (Real.exp 1 + M)) ^ (2 * b) * u ^ (2 * s) := by
            have hp2b : p * (2 * b) = 2 * s := by dsimp [p]; field_simp [hb_pos.ne']
            rw [← Real.rpow_mul hu_pos.le, hp2b]
            ring
    have hnum_u : M ^ (2 * s) * u ^ (2 * s) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
      calc M ^ (2 * s) * u ^ (2 * s)
          = (M * u) ^ (2 * s) := (Real.mul_rpow hM_pos.le hu_pos.le).symm
        _ = ‖ξ‖ ^ (2 * s) := by rw [← hξ_eq]
        _ ≤ (1 + ‖ξ‖ ^ 2) ^ s := hnum ξ
    unfold sobolevWeight
    have hu2s_pos : 0 < u ^ (2 * s) := Real.rpow_pos_of_pos hu_pos (2 * s)
    have hden_xi_pos : 0 < (Real.log (Real.exp 1 + ‖ξ‖)) ^ (2 * b) :=
      Real.rpow_pos_of_pos (log_exp_one_add_norm_pos ξ) (2 * b)
    have hdenM_pos : 0 < (Real.log (Real.exp 1 + M)) ^ (2 * b) :=
      Real.rpow_pos_of_pos hlogM_pos (2 * b)
    rw [show (-2 : ℝ) * b = -(2 * b) by ring, Real.rpow_neg hlogM_pos.le, ← div_eq_mul_inv]
    calc A⁻¹ * M ^ (2 * s) / (Real.log (Real.exp 1 + M)) ^ (2 * b)
        = (M ^ (2 * s) * u ^ (2 * s)) /
            (A * (Real.log (Real.exp 1 + M)) ^ (2 * b) * u ^ (2 * s)) := by
          field_simp [hA.ne', hdenM_pos.ne', hu2s_pos.ne']
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ s /
            (A * (Real.log (Real.exp 1 + M)) ^ (2 * b) * u ^ (2 * s)) :=
          div_le_div_of_nonneg_right hnum_u (by positivity)
      _ ≤ (1 + ‖ξ‖ ^ 2) ^ s / (Real.log (Real.exp 1 + ‖ξ‖)) ^ (2 * b) :=
          div_le_div_of_nonneg_left (Real.rpow_pos_of_pos (one_add_norm_sq_pos ξ) s).le
            hden_xi_pos hden

private def unitCube (n : ℕ) : Set (Cn n) :=
  {x : Cn n | ∀ i : Fin n, (x.ofLp i).re ∈ Set.Ico (0 : ℝ) 1 ∧ (x.ofLp i).im ∈ Set.Ico (0 : ℝ) 1}

private lemma measurableSet_unitCube (n : ℕ) : MeasurableSet (unitCube n) := by
  have h_eq : unitCube n = ⋂ i : Fin n,
      ((fun x : Cn n => (x.ofLp i).re) ⁻¹' Set.Ico (0 : ℝ) 1) ∩
      ((fun x : Cn n => (x.ofLp i).im) ⁻¹' Set.Ico (0 : ℝ) 1) := by
    ext x
    simp [unitCube]
  rw [h_eq]
  refine MeasurableSet.iInter fun i => ?_
  have hre : Continuous fun x : Cn n => (x.ofLp i).re :=
    Complex.continuous_re.comp (PiLp.continuous_apply 2 _ i)
  have him : Continuous fun x : Cn n => (x.ofLp i).im :=
    Complex.continuous_im.comp (PiLp.continuous_apply 2 _ i)
  exact (measurableSet_Ico.preimage hre.measurable).inter
    (measurableSet_Ico.preimage him.measurable)

private lemma norm_sub_le_of_mem_unitCube {n : ℕ} {x y : Cn n}
    (hx : x ∈ unitCube n) (hy : y ∈ unitCube n) :
    ‖x - y‖ ≤ Real.sqrt (2 * (n : ℝ)) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [PiLp.norm_sq_eq_of_L2]
  have h_coord : ∀ i : Fin n, ‖(x - y).ofLp i‖ ^ 2 ≤ (2 : ℝ) := by
    intro i
    obtain ⟨hx_re, hx_im⟩ := hx i
    obtain ⟨hy_re, hy_im⟩ := hy i
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [PiLp.sub_apply, Complex.sub_re, Complex.sub_im]
    have h1 : ((x.ofLp i).re - (y.ofLp i).re) * ((x.ofLp i).re - (y.ofLp i).re) ≤ 1 := by
      nlinarith [hx_re.1, hx_re.2, hy_re.1, hy_re.2]
    have h2 : ((x.ofLp i).im - (y.ofLp i).im) * ((x.ofLp i).im - (y.ofLp i).im) ≤ 1 := by
      nlinarith [hx_im.1, hx_im.2, hy_im.1, hy_im.2]
    linarith
  calc ∑ i : Fin n, ‖(x - y).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ => h_coord i
    _ = 2 * (n : ℝ) := by simp [mul_comm]

private lemma volume_unitCube_pos_and_lt_top (n : ℕ) :
    0 < volume (unitCube n) ∧ volume (unitCube n) < ⊤ := by
  constructor
  · let c₀ : Cn n := WithLp.toLp 2 fun _ : Fin n => (1 / 2 : ℂ) + (1 / 2 : ℂ) * Complex.I
    have hball_sub : Metric.ball c₀ (1 / 2) ⊆ unitCube n := by
      intro x hx i
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hi : ‖(x - c₀).ofLp i‖ < 1 / 2 := (PiLp.norm_apply_le (x - c₀) i).trans_lt hx
      have hre_eq : ((x - c₀).ofLp i).re = (x.ofLp i).re - 1 / 2 := by
        simp [c₀]
      have him_eq : ((x - c₀).ofLp i).im = (x.ofLp i).im - 1 / 2 := by
        simp [c₀]
      have hre_abs : |(x.ofLp i).re - 1 / 2| < 1 / 2 := by
        rw [← hre_eq]
        exact (Complex.abs_re_le_norm _).trans_lt hi
      have him_abs : |(x.ofLp i).im - 1 / 2| < 1 / 2 := by
        rw [← him_eq]
        exact (Complex.abs_im_le_norm _).trans_lt hi
      rw [abs_lt] at hre_abs him_abs
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    exact (Metric.isOpen_ball.measure_pos volume
      (Metric.nonempty_ball.mpr (by norm_num))).trans_le (measure_mono hball_sub)
  · have h0 : (0 : Cn n) ∈ unitCube n := fun i => by simp
    have hsub : unitCube n ⊆ Metric.closedBall (0 : Cn n) (Real.sqrt (2 * (n : ℝ))) := by
      intro x hx
      rw [Metric.mem_closedBall, dist_zero_right]
      simpa using norm_sub_le_of_mem_unitCube hx h0
    exact (measure_mono hsub).trans_lt Metric.isBounded_closedBall.measure_lt_top

private abbrev GridIdx (n M : ℕ) : Type := (Fin n → Fin M) × (Fin n → Fin M)

private lemma card_gridIdx (n M : ℕ) : Fintype.card (GridIdx n M) = M ^ (2 * n) := by
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← pow_add,
    ← two_mul]

private noncomputable def gridCorner {n : ℕ} (R₁ : ℝ) (M : ℕ) (z₀ : Cn n)
    (α : GridIdx n M) : Cn n :=
  WithLp.toLp 2 fun i : Fin n =>
    z₀.ofLp i +
      (((-2 * R₁ + (α.1 i : ℝ) * (4 * R₁ / (M : ℝ)) : ℝ) : ℂ) +
        ((-2 * R₁ + (α.2 i : ℝ) * (4 * R₁ / (M : ℝ)) : ℝ) : ℂ) * Complex.I)

private noncomputable def gridCube {n : ℕ} (R₁ : ℝ) (M : ℕ) (z₀ : Cn n)
    (α : GridIdx n M) : Set (Cn n) :=
  (fun y : Cn n => gridCorner R₁ M z₀ α + (4 * R₁ / (M : ℝ)) • y) '' unitCube n

private lemma mem_gridCube_iff {n : ℕ} {R₁ : ℝ} {M : ℕ} (hR₁ : 1 ≤ R₁) (hM : 1 ≤ M)
    (z₀ : Cn n) (α : GridIdx n M) (x : Cn n) :
    x ∈ gridCube R₁ M z₀ α ↔
      (4 * R₁ / (M : ℝ))⁻¹ • (x - gridCorner R₁ M z₀ α) ∈ unitCube n := by
  have hh : 0 < 4 * R₁ / (M : ℝ) := div_pos (by linarith) (Nat.cast_pos.mpr hM)
  constructor
  · rintro ⟨y, hy, rfl⟩
    rwa [add_sub_cancel_left, inv_smul_smul₀ hh.ne']
  · intro hx
    exact ⟨(4 * R₁ / (M : ℝ))⁻¹ • (x - gridCorner R₁ M z₀ α), hx, by
      dsimp only
      rw [smul_inv_smul₀ hh.ne', add_sub_cancel]⟩

private lemma measurableSet_gridCube {n : ℕ} {R₁ : ℝ} {M : ℕ} (hR₁ : 1 ≤ R₁) (hM : 1 ≤ M)
    (z₀ : Cn n) (α : GridIdx n M) : MeasurableSet (gridCube R₁ M z₀ α) := by
  have h_eq : gridCube R₁ M z₀ α =
      (fun x : Cn n => (4 * R₁ / (M : ℝ))⁻¹ • (x - gridCorner R₁ M z₀ α)) ⁻¹' unitCube n := by
    ext x
    exact mem_gridCube_iff hR₁ hM z₀ α x
  rw [h_eq]
  have hcont : Continuous fun x : Cn n => (4 * R₁ / (M : ℝ))⁻¹ • (x - gridCorner R₁ M z₀ α) := by
    fun_prop
  exact (measurableSet_unitCube n).preimage hcont.measurable

private lemma volume_gridCube {n : ℕ} {R₁ : ℝ} {M : ℕ} (hR₁ : 1 ≤ R₁) (hM : 1 ≤ M)
    (z₀ : Cn n) (α : GridIdx n M) :
    volume (gridCube R₁ M z₀ α) =
      ENNReal.ofReal ((4 * R₁ / (M : ℝ)) ^ (2 * n)) * volume (unitCube n) := by
  let h : ℝ := 4 * R₁ / (M : ℝ)
  have hh : 0 ≤ h := (div_pos (by linarith) (Nat.cast_pos.mpr hM)).le
  have h_img : gridCube R₁ M z₀ α = (gridCorner R₁ M z₀ α + ·) '' (h • unitCube n) := by
    ext x
    simp only [gridCube, Set.mem_image, Set.mem_smul_set]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨h • y, ⟨y, hy, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
  rw [h_img, Set.image_add_left, measure_preimage_add,
    Measure.addHaar_smul_of_nonneg volume hh (unitCube n), finrank_real_cn n]

private lemma norm_sub_le_of_mem_gridCube {n : ℕ} {R₁ : ℝ} {M : ℕ} (hR₁ : 1 ≤ R₁) (hM : 1 ≤ M)
    {z₀ : Cn n} {α : GridIdx n M} {x y : Cn n}
    (hx : x ∈ gridCube R₁ M z₀ α) (hy : y ∈ gridCube R₁ M z₀ α) :
    ‖x - y‖ ≤ (4 * R₁ / (M : ℝ)) * Real.sqrt (2 * (n : ℝ)) := by
  rcases hx with ⟨u₁, hu₁, rfl⟩
  rcases hy with ⟨u₂, hu₂, rfl⟩
  let h : ℝ := 4 * R₁ / (M : ℝ)
  have hh : 0 ≤ h := (div_pos (by linarith) (Nat.cast_pos.mpr hM)).le
  have hdiff : (gridCorner R₁ M z₀ α + h • u₁) - (gridCorner R₁ M z₀ α + h • u₂) =
      h • (u₁ - u₂) := by
    rw [smul_sub]
    abel
  change ‖(gridCorner R₁ M z₀ α + h • u₁) - (gridCorner R₁ M z₀ α + h • u₂)‖ ≤
    h * Real.sqrt (2 * (n : ℝ))
  rw [hdiff, norm_smul, Real.norm_of_nonneg hh]
  exact mul_le_mul_of_nonneg_left (norm_sub_le_of_mem_unitCube hu₁ hu₂) hh

private lemma nat_eq_of_Ico_add_eq {a b : ℕ} {u v : ℝ}
    (hu : u ∈ Set.Ico (0 : ℝ) 1) (hv : v ∈ Set.Ico (0 : ℝ) 1)
    (h : (a : ℝ) + u = (b : ℝ) + v) : a = b := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · have hab' : (a : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    linarith [hu.1, hu.2, hv.1, hv.2]
  · rfl
  · have hab' : (b : ℝ) + 1 ≤ (a : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hab
    linarith [hu.1, hu.2, hv.1, hv.2]

private lemma pairwiseDisjoint_gridCube {n : ℕ} {R₁ : ℝ} {M : ℕ} (hR₁ : 1 ≤ R₁) (hM : 1 ≤ M)
    (z₀ : Cn n) :
    Pairwise fun α β : GridIdx n M => Disjoint (gridCube R₁ M z₀ α) (gridCube R₁ M z₀ β) := by
  intro α β hne
  rw [Set.disjoint_left]
  intro x hxα hxβ
  apply hne
  rcases hxα with ⟨u, hu, rfl⟩
  rcases hxβ with ⟨v, hv, hxv⟩
  let h : ℝ := 4 * R₁ / (M : ℝ)
  have hh : 0 < h := div_pos (by linarith) (Nat.cast_pos.mpr hM)
  apply Prod.ext <;> funext i <;> apply Fin.ext
  · have hcoord := congrArg (fun w : Cn n => (w.ofLp i).re) hxv
    simp only [gridCorner, PiLp.add_apply, PiLp.smul_apply,
      Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.real_smul] at hcoord
    have heq : ((α.1 i : ℕ) : ℝ) + (u.ofLp i).re = ((β.1 i : ℕ) : ℝ) + (v.ofLp i).re := by
      have hmul : (((α.1 i : ℕ) : ℝ) + (u.ofLp i).re) * h =
          (((β.1 i : ℕ) : ℝ) + (v.ofLp i).re) * h := by
        change _ at hcoord
        nlinarith [hcoord]
      exact mul_right_cancel₀ hh.ne' hmul
    exact nat_eq_of_Ico_add_eq (hu i).1 (hv i).1 heq
  · have hcoord := congrArg (fun w : Cn n => (w.ofLp i).im) hxv
    simp only [gridCorner, PiLp.add_apply, PiLp.smul_apply,
      Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, Complex.real_smul] at hcoord
    have heq : ((α.2 i : ℕ) : ℝ) + (u.ofLp i).im = ((β.2 i : ℕ) : ℝ) + (v.ofLp i).im := by
      have hmul : (((α.2 i : ℕ) : ℝ) + (u.ofLp i).im) * h =
          (((β.2 i : ℕ) : ℝ) + (v.ofLp i).im) * h := by
        change _ at hcoord
        nlinarith [hcoord]
      exact mul_right_cancel₀ hh.ne' hmul
    exact nat_eq_of_Ico_add_eq (hu i).2 (hv i).2 heq

private lemma exists_fin_Ico_of_mem_Ico {M : ℕ} {h s : ℝ} (hh : 0 < h)
    (hs0 : 0 ≤ s) (hs1 : s < (M : ℝ) * h) :
    ∃ k : Fin M, (s - (k : ℝ) * h) / h ∈ Set.Ico (0 : ℝ) 1 := by
  let q : ℝ := s / h
  have hq0 : 0 ≤ q := div_nonneg hs0 hh.le
  have hqM : q < (M : ℝ) := (div_lt_iff₀ hh).mpr hs1
  let m : ℕ := ⌊q⌋₊
  have hm_lt : m < M := (Nat.floor_lt hq0).mpr hqM
  refine ⟨⟨m, hm_lt⟩, ?_⟩
  have h_eq : (s - (m : ℝ) * h) / h = q - (m : ℝ) := by
    dsimp [q]
    field_simp [hh.ne']
  change (s - (m : ℝ) * h) / h ∈ Set.Ico (0 : ℝ) 1
  rw [h_eq]
  exact ⟨sub_nonneg.mpr (Nat.floor_le hq0), sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one q)⟩

private lemma closedBall_subset_iUnion_gridCube {n : ℕ} {R₁ : ℝ} {M : ℕ}
    (hR₁ : 1 ≤ R₁) (hM : 1 ≤ M) (z₀ : Cn n) :
    Metric.closedBall z₀ R₁ ⊆ ⋃ α : GridIdx n M, gridCube R₁ M z₀ α := by
  intro x hx
  rw [Metric.mem_closedBall, dist_eq_norm] at hx
  let h : ℝ := 4 * R₁ / (M : ℝ)
  have hM_pos : 0 < (M : ℝ) := Nat.cast_pos.mpr hM
  have hh : 0 < h := div_pos (by linarith) hM_pos
  have hMh : (M : ℝ) * h = 4 * R₁ := by
    dsimp [h]
    field_simp [hM_pos.ne']
  have hre_in : ∀ i : Fin n,
      0 ≤ (x.ofLp i - z₀.ofLp i).re + 2 * R₁ ∧
        (x.ofLp i - z₀.ofLp i).re + 2 * R₁ < (M : ℝ) * h := by
    intro i
    have hi : ‖(x - z₀).ofLp i‖ ≤ R₁ := (PiLp.norm_apply_le (x - z₀) i).trans hx
    have habs : |(x.ofLp i - z₀.ofLp i).re| ≤ R₁ :=
      (Complex.abs_re_le_norm (x.ofLp i - z₀.ofLp i)).trans hi
    rw [abs_le] at habs
    rw [hMh]
    exact ⟨by linarith, by linarith⟩
  have him_in : ∀ i : Fin n,
      0 ≤ (x.ofLp i - z₀.ofLp i).im + 2 * R₁ ∧
        (x.ofLp i - z₀.ofLp i).im + 2 * R₁ < (M : ℝ) * h := by
    intro i
    have hi : ‖(x - z₀).ofLp i‖ ≤ R₁ := (PiLp.norm_apply_le (x - z₀) i).trans hx
    have habs : |(x.ofLp i - z₀.ofLp i).im| ≤ R₁ :=
      (Complex.abs_im_le_norm (x.ofLp i - z₀.ofLp i)).trans hi
    rw [abs_le] at habs
    rw [hMh]
    exact ⟨by linarith, by linarith⟩
  choose α₁ hα₁ using fun i : Fin n =>
    exists_fin_Ico_of_mem_Ico hh (hre_in i).1 (hre_in i).2
  choose α₂ hα₂ using fun i : Fin n =>
    exists_fin_Ico_of_mem_Ico hh (him_in i).1 (him_in i).2
  refine Set.mem_iUnion.mpr ⟨(α₁, α₂), (mem_gridCube_iff hR₁ hM z₀ (α₁, α₂) x).mpr fun i => ?_⟩
  constructor
  · convert hα₁ i using 1
    simp only [gridCorner, PiLp.smul_apply, PiLp.sub_apply,
      Complex.real_smul, Complex.sub_re, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_im]
    simp_rw [show 4 * R₁ / (M : ℝ) = h from rfl]
    rw [div_eq_mul_inv]
    ring
  · convert hα₂ i using 1
    simp only [gridCorner, PiLp.smul_apply, PiLp.sub_apply,
      Complex.real_smul, Complex.sub_im, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, Complex.I_im, Complex.ofReal_re]
    simp_rw [show 4 * R₁ / (M : ℝ) = h from rfl]
    rw [div_eq_mul_inv]
    ring

private lemma ennreal_le_of_mul_le_mul_left {c x y : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤)
    (h : c * x ≤ c * y) : x ≤ y := by
  have h1 : c⁻¹ * (c * x) ≤ c⁻¹ * (c * y) :=
    mul_le_mul_of_nonneg_left h (zero_le : 0 ≤ c⁻¹)
  rwa [ENNReal.inv_mul_cancel_left hc0 hct, ENNReal.inv_mul_cancel_left hc0 hct] at h1

private lemma exists_point_le_two_mul_setLIntegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {Q : Set α} (hQ_meas : MeasurableSet Q)
    (hQ_pos : 0 < μ Q) (hQ_fin : μ Q ≠ ⊤)
    {F : α → ℝ≥0∞} (hF : Measurable F) :
    ∃ y ∈ Q, μ Q * F y ≤ 2 * ∫⁻ x in Q, F x ∂μ := by
  let A : ℝ≥0∞ := ∫⁻ x in Q, F x ∂μ
  by_cases hA_top : A = ⊤
  · obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hQ_pos.ne'
    refine ⟨y, hy, ?_⟩
    change μ Q * F y ≤ 2 * A
    rw [hA_top, ENNReal.mul_top (by norm_num)]
    exact le_top
  by_cases hA_zero : A = 0
  · have hae : F =ᵐ[μ.restrict Q] 0 := (lintegral_eq_zero_iff hF).mp hA_zero
    have h_zero_meas : μ ({x : α | F x ≠ 0} ∩ Q) = 0 := by
      rw [← Measure.restrict_apply' hQ_meas]
      exact ae_iff.mp hae
    have hex : ∃ y ∈ Q, F y = 0 := by
      by_contra! hall
      have hsub : Q ⊆ {x : α | F x ≠ 0} := fun y hy => hall y hy
      rw [Set.inter_eq_self_of_subset_right hsub] at h_zero_meas
      exact hQ_pos.ne' h_zero_meas
    obtain ⟨y, hy, hFy⟩ := hex
    exact ⟨y, hy, by simp [hFy]⟩
  by_contra! hcontra
  have h1 : (2 * A) * μ Q = ∫⁻ _ in Q, (2 * A) ∂μ := by
    rw [lintegral_const, Measure.restrict_apply_univ]
  have h2 : (∫⁻ _ in Q, (2 * A) ∂μ) ≤ ∫⁻ y in Q, μ Q * F y ∂μ :=
    setLIntegral_mono (hF.const_mul (μ Q)) fun y hy => (hcontra y hy).le
  have h3 : (∫⁻ y in Q, μ Q * F y ∂μ) = μ Q * A := lintegral_const_mul (μ Q) hF
  have hle : μ Q * (2 * A) ≤ μ Q * A := by
    rw [mul_comm]
    exact (h1.trans_le h2).trans_eq h3
  have h2A_le_A : 2 * A ≤ A := ennreal_le_of_mul_le_mul_left hQ_pos.ne' hQ_fin hle
  have hA_real_pos : 0 < A.toReal := ENNReal.toReal_pos hA_zero hA_top
  have h2A_real := ENNReal.toReal_mono hA_top h2A_le_A
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat] at h2A_real
  linarith

private lemma fourierChar_sub_one_enorm_sq_bounds {n : ℕ} (z ξ : Cn n) :
    ‖(Real.fourierChar (@inner ℝ (Cn n) _ z ξ) : ℂ) - 1‖ₑ ^ 2 ≤ 4 ∧
      ‖(Real.fourierChar (@inner ℝ (Cn n) _ z ξ) : ℂ) - 1‖ₑ ^ 2 ≤
        ENNReal.ofReal ((2 * Real.pi * ‖z‖ * ‖ξ‖) ^ 2) := by
  let w : ℂ := (Real.fourierChar (@inner ℝ (Cn n) _ z ξ) : ℂ) - 1
  have hw_enorm : ‖w‖ₑ ^ 2 = ENNReal.ofReal (‖w‖ ^ 2) := by
    rw [ENNReal.ofReal_pow (norm_nonneg w), ofReal_norm]
  constructor
  · have h_norm : ‖w‖ ≤ 2 := by
      calc ‖w‖
          ≤ ‖(Real.fourierChar (@inner ℝ (Cn n) _ z ξ) : ℂ)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [Circle.norm_coe, norm_one]
        _ = 2 := by norm_num
    have h_sq : ‖w‖ ^ 2 ≤ 4 := by
      calc ‖w‖ ^ 2 ≤ (2 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg w) h_norm 2
        _ = 4 := by norm_num
    change ‖w‖ₑ ^ 2 ≤ 4
    rw [hw_enorm]
    exact (ENNReal.ofReal_le_ofReal h_sq).trans_eq (by norm_num)
  · let θ : ℝ := 2 * Real.pi * @inner ℝ (Cn n) _ z ξ
    have hw_eq : w = ((Real.cos θ - 1 : ℝ) : ℂ) + ((Real.sin θ : ℝ) : ℂ) * Complex.I := by
      dsimp [w, θ]
      rw [Real.fourierChar_apply, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      push_cast
      ring
    have hw_sq_trig : ‖w‖ ^ 2 = (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 := by
      rw [hw_eq, Complex.sq_norm, Complex.normSq_apply]
      simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
      ring
    have h_sin_half : (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2 = 4 * Real.sin (θ / 2) ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq θ
      have h2 := Real.cos_sq_add_sin_sq (θ / 2)
      have h3 : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
        simpa [show 2 * (θ / 2) = θ by ring] using Real.cos_two_mul (θ / 2)
      nlinarith
    have h_sin_le : 4 * Real.sin (θ / 2) ^ 2 ≤ θ ^ 2 := by
      have h_abs : |Real.sin (θ / 2)| ^ 2 ≤ |θ / 2| ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
      rw [sq_abs, sq_abs] at h_abs
      nlinarith
    have h_theta_le : θ ^ 2 ≤ (2 * Real.pi * ‖z‖ * ‖ξ‖) ^ 2 := by
      have h_cs : |@inner ℝ (Cn n) _ z ξ| ≤ ‖z‖ * ‖ξ‖ := abs_real_inner_le_norm z ξ
      have h_cs_sq : (@inner ℝ (Cn n) _ z ξ) ^ 2 ≤ (‖z‖ * ‖ξ‖) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h_cs 2
      dsimp [θ]
      calc (2 * Real.pi * @inner ℝ (Cn n) _ z ξ) ^ 2
          = (2 * Real.pi) ^ 2 * (@inner ℝ (Cn n) _ z ξ) ^ 2 := mul_pow _ _ 2
        _ ≤ (2 * Real.pi) ^ 2 * (‖z‖ * ‖ξ‖) ^ 2 :=
            mul_le_mul_of_nonneg_left h_cs_sq (sq_nonneg _)
        _ = (2 * Real.pi * ‖z‖ * ‖ξ‖) ^ 2 := by ring
    change ‖w‖ₑ ^ 2 ≤ ENNReal.ofReal ((2 * Real.pi * ‖z‖ * ‖ξ‖) ^ 2)
    rw [hw_enorm]
    exact ENNReal.ofReal_le_ofReal ((hw_sq_trig.trans h_sin_half).le.trans
      (h_sin_le.trans h_theta_le))

private lemma lintegral_shift_sub_enorm_sq_eq_fourier {n : ℕ} (f : L2Fn n) (z : Cn n) :
    (∫⁻ y : Cn n, ‖((f : L2Fn n) : Cn n → ℂ) (y + z) - ((f : L2Fn n) : Cn n → ℂ) y‖ₑ ^ 2) =
      ∫⁻ ξ : Cn n,
        ‖(Real.fourierChar (@inner ℝ (Cn n) _ z ξ) : ℂ) - 1‖ₑ ^ 2 *
          ‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
  let Tz : L2Fn n →ₗᵢ[ℂ] L2Fn n :=
    Lp.compMeasurePreservingₗᵢ ℂ (· + z) (measurePreserving_add_right volume z)
  let phase : Cn n → ℂ := fun ξ => (Real.fourierChar (@inner ℝ (Cn n) _ z ξ) : ℂ)
  have hphase_cont : Continuous phase :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp ((innerSL ℝ z).continuous))
  have hphase_norm : ∀ ξ : Cn n, ‖phase ξ‖ = 1 := fun ξ => Circle.norm_coe _
  have hmem : ∀ g : L2Fn n,
      MemLp (fun ξ : Cn n => phase ξ * ((g : L2Fn n) : Cn n → ℂ) ξ) 2 volume := by
    intro g
    have hasm : AEStronglyMeasurable
        (fun ξ : Cn n => phase ξ * ((g : L2Fn n) : Cn n → ℂ) ξ) volume :=
      hphase_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable g)
    refine (eLpNorm_mono hasm fun ξ => ?_).trans_lt (Lp.memLp g).eLpNorm_lt_top
    rw [norm_mul, hphase_norm ξ, one_mul]
  let Mz : L2Fn n → L2Fn n := fun g => (hmem g).toLp _
  have hMz_lip : LipschitzWith 1 Mz := by
    refine LipschitzWith.of_dist_le_mul fun g₁ g₂ => ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, Lp.norm_def]
    refine ENNReal.toReal_mono (Lp.eLpNorm_ne_top (g₁ - g₂)) ?_
    refine eLpNorm_mono_ae (Lp.aestronglyMeasurable (Mz g₁ - Mz g₂)) ?_
    filter_upwards [Lp.coeFn_sub (Mz g₁) (Mz g₂), (hmem g₁).coeFn_toLp,
      (hmem g₂).coeFn_toLp, Lp.coeFn_sub g₁ g₂] with ξ hsub₁₂ hm₁ hm₂ hsub
    rw [hsub₁₂, Pi.sub_apply, hm₁, hm₂, hsub, Pi.sub_apply, ← mul_sub, norm_mul,
      hphase_norm ξ, one_mul]
  have hfour_shift : (𝓕 (Tz f) : L2Fn n) = Mz (𝓕 f) := by
    refine DenseRange.induction_on
      (p := fun g : L2Fn n => (𝓕 (Tz g) : L2Fn n) = Mz (𝓕 g))
      (SchwartzMap.denseRange_toLpCLM (p := 2) ENNReal.ofNat_ne_top)
      f ?_ ?_
    · exact isClosed_eq (ContinuousFourier.continuous_fourier.comp Tz.continuous)
        (hMz_lip.continuous.comp ContinuousFourier.continuous_fourier)
    · intro φ
      rw [SchwartzMap.toLpCLM_apply]
      let φz : 𝓢(Cn n, ℂ) := φ.compSubConstCLM ℂ (-z)
      have hφz_coe : (φz : Cn n → ℂ) = (φ : Cn n → ℂ) ∘ fun y : Cn n => y + z := by
        ext y
        simp [φz, sub_neg_eq_add]
      have hTz_φ : Tz (φ.toLp 2 (volume (α := Cn n))) = φz.toLp 2 (volume (α := Cn n)) := by
        rw [Lp.ext_iff]
        have h1 : ((Tz (φ.toLp 2 (volume (α := Cn n))) : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
            ((φ.toLp 2 (volume (α := Cn n)) : L2Fn n) : Cn n → ℂ) ∘ (· + z) :=
          Lp.coeFn_compMeasurePreserving (φ.toLp 2 (volume (α := Cn n)))
            (measurePreserving_add_right volume z)
        have h2 : (((φ.toLp 2 (volume (α := Cn n)) : L2Fn n) : Cn n → ℂ) ∘ (· + z)) =ᵐ[volume]
            ((φ : Cn n → ℂ) ∘ (· + z)) :=
          (measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq_comp
            (φ.coeFn_toLp 2 (volume (α := Cn n)))
        exact (h1.trans h2).trans
          (hφz_coe ▸ (φz.coeFn_toLp 2 (volume (α := Cn n))).symm)
      rw [hTz_φ, SchwartzMap.toLp_fourier_eq, SchwartzMap.toLp_fourier_eq, Lp.ext_iff]
      have h_fourier_φz : ((𝓕 φz : 𝓢(Cn n, ℂ)) : Cn n → ℂ) =
          fun ξ : Cn n => phase ξ * ((𝓕 φ : 𝓢(Cn n, ℂ)) : Cn n → ℂ) ξ := by
        change 𝓕 (φz : Cn n → ℂ) = fun ξ : Cn n => phase ξ * 𝓕 (φ : Cn n → ℂ) ξ
        rw [hφz_coe]
        have hcomp := VectorFourier.fourierIntegral_comp_add_right
          Real.fourierChar (volume (α := Cn n)) (innerₗ (Cn n)) (φ : Cn n → ℂ) z
        ext ξ
        exact congrFun hcomp ξ
      filter_upwards [(𝓕 φz).coeFn_toLp 2 (volume (α := Cn n)),
        (hmem ((𝓕 φ).toLp 2 (volume (α := Cn n)))).coeFn_toLp,
        (𝓕 φ).coeFn_toLp 2 (volume (α := Cn n))] with ξ h1 h2 h3
      rw [h1, h_fourier_φz, h2, h3]
  have h_lhs : (∫⁻ y : Cn n,
      ‖((f : L2Fn n) : Cn n → ℂ) (y + z) - ((f : L2Fn n) : Cn n → ℂ) y‖ₑ ^ 2) =
      ENNReal.ofReal (‖Tz f - f‖ ^ 2) := by
    rw [← L2Fn.lintegral_enorm_sq (Tz f - f)]
    refine lintegral_congr_ae ?_
    have hTz_coe : ((Tz f : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
        ((f : L2Fn n) : Cn n → ℂ) ∘ (· + z) :=
      Lp.coeFn_compMeasurePreserving f (measurePreserving_add_right volume z)
    filter_upwards [Lp.coeFn_sub (Tz f) f, hTz_coe] with y hsub hy
    rw [hsub, Pi.sub_apply, hy, Function.comp_apply]
  have h_four_sub : (𝓕 (Tz f - f) : L2Fn n) = Mz (𝓕 f) - 𝓕 f := by
    rw [show Tz f - f = Tz f + (-1 : ℂ) • f by simp [sub_eq_add_neg],
      FourierAdd.fourier_add, FourierSMul.fourier_smul, hfour_shift]
    simp [sub_eq_add_neg]
  have h_planch : ENNReal.ofReal (‖Tz f - f‖ ^ 2) =
      ENNReal.ofReal (‖Mz (𝓕 f) - 𝓕 f‖ ^ 2) := by
    rw [← MeasureTheory.Lp.norm_fourier_eq (Tz f - f), h_four_sub]
  rw [h_lhs, h_planch, ← L2Fn.lintegral_enorm_sq (Mz (𝓕 f) - 𝓕 f)]
  refine lintegral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (Mz (𝓕 f)) (𝓕 f), (hmem (𝓕 f)).coeFn_toLp] with ξ hsub hm
  rw [hsub, Pi.sub_apply, hm, show phase ξ * ((𝓕 f : L2Fn n) : Cn n → ℂ) ξ -
      ((𝓕 f : L2Fn n) : Cn n → ℂ) ξ =
      (phase ξ - 1) * ((𝓕 f : L2Fn n) : Cn n → ℂ) ξ by ring,
    enorm_mul, mul_pow]

private lemma coeFn_finset_sum_smul {n : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℂ) (v : ι → L2Fn n) :
    (((∑ a ∈ s, c a • v a : L2Fn n) : Cn n → ℂ)) =ᵐ[volume]
      fun x : Cn n => ∑ a ∈ s, c a * ((v a : L2Fn n) : Cn n → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume (α := Cn n))] with x hx
    rw [hx, Pi.zero_apply, Finset.sum_empty]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (c a • v a) (∑ b ∈ s, c b • v b),
      Lp.coeFn_smul (c a) (v a), ih] with x hadd hsmul hsum
    rw [hadd, Pi.add_apply, hsmul, Pi.smul_apply, smul_eq_mul, hsum, Finset.sum_insert ha]

private lemma choose_le_two_pow_aux (n k : ℕ) : n.choose k ≤ 2 ^ n := by
  by_cases hk : k ≤ n
  · rw [← Nat.sum_range_choose n]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

private lemma exists_poly_subspace_approx {n : ℕ} (hn : 1 ≤ n)
    {s b R₁ C₁ : ℝ} (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) (hR₁ : 1 ≤ R₁) (hC₁ : 1 ≤ C₁) :
    ∃ (K₀ : ℕ) (C₂ : ℝ), 1 ≤ K₀ ∧ 0 < C₂ ∧
      ∀ (q : ℕ), q < n →
        ∀ (D : Set (Cn n)) (z₀ : Cn n), MeasurableSet D → D ⊆ Metric.closedBall z₀ R₁ →
          ∀ (M_nat : ℕ), 1 ≤ M_nat →
            ∃ W : Submodule ℂ (L2Form n (q + 1)),
              ∃ _hfin : FiniteDimensional ℂ W,
                @Module.finrank ℂ W _ _ _ ≤ 2 ^ n * (K₀ * M_nat) ^ (2 * n) ∧
                ∀ u : L2Form n (q + 1), SupportedIn D u →
                  sobolevNormSq s b u ≤ ENNReal.ofReal (C₁ * Qform D u) →
                  0 ≤ Qform D u →
                  ∃ w ∈ W, ‖u - w‖ ^ 2 ≤
                    C₂ * (M_nat : ℝ) ^ (-2 * s) *
                      (Real.log (Real.exp 1 + (M_nat : ℝ))) ^ (2 * b) * Qform D u := by
  have hn_real_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  obtain ⟨c_hi, hc_hi_pos, h_hi_bound⟩ := sobolevWeight_high_freq_lower hs.1 hb
  obtain ⟨hvol_cube_pos, hvol_cube_lt⟩ := volume_unitCube_pos_and_lt_top n
  have hvol_ball_pos : 0 < volume (Metric.ball (0 : Cn n) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hvol_ball_lt : volume (Metric.ball (0 : Cn n) 1) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  let V_cube : ℝ := (volume (unitCube n)).toReal
  let V_ball : ℝ := (volume (Metric.ball (0 : Cn n) 1)).toReal
  have hV_cube_pos : 0 < V_cube := ENNReal.toReal_pos hvol_cube_pos.ne' hvol_cube_lt.ne
  have hV_ball_pos : 0 < V_ball := ENNReal.toReal_pos hvol_ball_pos.ne' hvol_ball_lt.ne
  let K_vol : ℝ := (2 * (n : ℝ)) ^ n * (V_ball / V_cube)
  have hK_vol_pos : 0 < K_vol := by positivity
  let K_lo : ℝ := (8 * Real.pi * R₁) ^ 2 * (2 * (n : ℝ))
  have hK_lo_pos : 0 < K_lo := by positivity
  let C_freq : ℝ := max (4 / c_hi) K_lo
  have hC_freq_pos : 0 < C_freq := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  let C_fn : ℝ := 2 * K_vol * C_freq
  have hC_fn_pos : 0 < C_fn := by positivity
  let C₂ : ℝ := C_fn * C₁
  have hC₂_pos : 0 < C₂ := mul_pos hC_fn_pos (zero_lt_one.trans_le hC₁)
  refine ⟨1, C₂, le_rfl, hC₂_pos, fun q _hq D z₀ _hD_meas hD_sub M_nat hM_nat => ?_⟩
  let M : ℝ := (M_nat : ℝ)
  have hM_ge_one : 1 ≤ M := Nat.one_le_cast.mpr hM_nat
  have hM_pos : 0 < M := zero_lt_one.trans_le hM_ge_one
  let h : ℝ := 4 * R₁ / M
  have hh_pos : 0 < h := div_pos (by linarith) hM_pos
  let d : ℝ := h * Real.sqrt (2 * (n : ℝ))
  have hd_pos : 0 < d := by positivity
  let Q : GridIdx n M_nat → Set (Cn n) := gridCube R₁ M_nat z₀
  have hQ_meas : ∀ α : GridIdx n M_nat, MeasurableSet (Q α) :=
    measurableSet_gridCube hR₁ hM_nat z₀
  let vQ : ℝ≥0∞ := ENNReal.ofReal (h ^ (2 * n)) * volume (unitCube n)
  have hQ_vol : ∀ α : GridIdx n M_nat, volume (Q α) = vQ := volume_gridCube hR₁ hM_nat z₀
  have hvQ_pos : 0 < vQ :=
    ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (pow_pos hh_pos _)).ne' hvol_cube_pos.ne'
  have hvQ_ne_top : vQ ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top hvol_cube_lt.ne
  have hQ_disj : Pairwise fun α β : GridIdx n M_nat => Disjoint (Q α) (Q β) :=
    pairwiseDisjoint_gridCube hR₁ hM_nat z₀
  have hD_cov : D ⊆ ⋃ α : GridIdx n M_nat, Q α :=
    hD_sub.trans (closedBall_subset_iUnion_gridCube hR₁ hM_nat z₀)
  have h_ind_mem : ∀ α : GridIdx n M_nat,
      MemLp ((Q α).indicator fun _ : Cn n => (1 : ℂ)) 2 volume :=
    fun α => memLp_indicator_const 2 (hQ_meas α) (1 : ℂ) (Or.inr (hQ_vol α ▸ hvQ_ne_top))
  let ind : GridIdx n M_nat → L2Fn n := fun α => (h_ind_mem α).toLp _
  let Ψ_form : ((MultiIdx n (q + 1) × GridIdx n M_nat) → ℂ) →ₗ[ℂ] L2Form n (q + 1) :=
    { toFun := fun c => WithLp.toLp 2 fun I => ∑ α : GridIdx n M_nat, c (I, α) • ind α
      map_add' := fun c₁ c₂ => by
        apply WithLp.ofLp_injective 2
        funext I
        simp [Finset.sum_add_distrib, add_smul]
      map_smul' := fun r c => by
        apply WithLp.ofLp_injective 2
        funext I
        simp [Finset.smul_sum, mul_smul] }
  let W : Submodule ℂ (L2Form n (q + 1)) := LinearMap.range Ψ_form
  have hfinW : FiniteDimensional ℂ W := inferInstance
  have hrankW : Module.finrank ℂ W ≤ 2 ^ n * (1 * M_nat) ^ (2 * n) := by
    have hmap : W = (⊤ : Submodule ℂ ((MultiIdx n (q + 1) × GridIdx n M_nat) → ℂ)).map Ψ_form :=
      (Submodule.map_top Ψ_form).symm
    have hle1 : Module.finrank ℂ W ≤
        Module.finrank ℂ ((MultiIdx n (q + 1) × GridIdx n M_nat) → ℂ) := by
      rw [hmap]
      exact (finrank_map_le ⊤ Ψ_form).trans_eq (finrank_top _ _)
    have hcard : Module.finrank ℂ ((MultiIdx n (q + 1) × GridIdx n M_nat) → ℂ) =
        n.choose (q + 1) * M_nat ^ (2 * n) := by
      rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul,
        Module.finrank_self, mul_one, Fintype.card_prod, card_multiIdx, card_gridIdx]
    rw [one_mul]
    exact (hle1.trans_eq hcard).trans
      (Nat.mul_le_mul_right (M_nat ^ (2 * n)) (choose_le_two_pow_aux n (q + 1)))
  have hlogM_ge : 1 ≤ Real.log (Real.exp 1 + M) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + M) := Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlogM_pos : 0 < Real.log (Real.exp 1 + M) := zero_lt_one.trans_le hlogM_ge
  let rate : ℝ := M ^ (-2 * s) * (Real.log (Real.exp 1 + M)) ^ (2 * b)
  have hrate_pos : 0 < rate :=
    mul_pos (Real.rpow_pos_of_pos hM_pos _) (Real.rpow_pos_of_pos hlogM_pos _)
  have h_scalar : ∀ f : L2Fn n, ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ] 0 →
      ∃ c : GridIdx n M_nat → ℂ,
        ENNReal.ofReal (‖f - ∑ α : GridIdx n M_nat, c α • ind α‖ ^ 2) ≤
          ENNReal.ofReal (C_fn * rate) * sobolevNormSqFn s b f := by
    intro f hf_supp
    let gₘ : Cn n → ℂ := (Lp.aestronglyMeasurable f).mk ((f : L2Fn n) : Cn n → ℂ)
    have hg_ae : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume] gₘ := (Lp.aestronglyMeasurable f).ae_eq_mk
    have hg_meas : Measurable gₘ := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
    let F_α : GridIdx n M_nat → Cn n → ℝ≥0∞ := fun α y => ∫⁻ x in Q α, ‖gₘ x - gₘ y‖ₑ ^ 2
    have hF_meas : ∀ α : GridIdx n M_nat, Measurable (F_α α) := by
      intro α
      have hprod : Measurable (Function.uncurry fun y x : Cn n => ‖gₘ x - gₘ y‖ₑ ^ 2) :=
        ((hg_meas.comp measurable_snd).sub (hg_meas.comp measurable_fst)).enorm.pow_const 2
      exact hprod.lintegral_prod_right'
    choose y_α hy_mem hy_bound using fun α : GridIdx n M_nat =>
      exists_point_le_two_mul_setLIntegral (hQ_meas α) (hQ_vol α ▸ hvQ_pos)
        (hQ_vol α ▸ hvQ_ne_top) (hF_meas α)
    let c : GridIdx n M_nat → ℂ := fun α => gₘ (y_α α)
    refine ⟨c, ?_⟩
    let wf : L2Fn n := ∑ α : GridIdx n M_nat, c α • ind α
    have hwf_ae : ((wf : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
        fun x : Cn n => ∑ α : GridIdx n M_nat, c α * (Q α).indicator (fun _ => (1 : ℂ)) x := by
      have h1 := coeFn_finset_sum_smul (Finset.univ : Finset (GridIdx n M_nat)) c ind
      have h2 : ∀ᵐ x : Cn n, ∀ α : GridIdx n M_nat,
          ((ind α : L2Fn n) : Cn n → ℂ) x = (Q α).indicator (fun _ => (1 : ℂ)) x :=
        Filter.eventually_all.mpr fun α => (h_ind_mem α).coeFn_toLp
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1]
      exact Finset.sum_congr rfl fun α _ => by rw [hx2 α]
    let U : Set (Cn n) := ⋃ α ∈ (Finset.univ : Finset (GridIdx n M_nat)), Q α
    have hU_eq : U = ⋃ α : GridIdx n M_nat, Q α := by simp [U]
    have hU_meas : MeasurableSet U := by
      rw [hU_eq]
      exact MeasurableSet.iUnion hQ_meas
    have h_compl_zero : (∫⁻ x in Uᶜ, ‖((f - wf : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) = 0 := by
      have hsub_compl : Uᶜ ⊆ Dᶜ := Set.compl_subset_compl.mpr (hU_eq ▸ hD_cov)
      have hf_Uc : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Uᶜ] 0 :=
        ae_restrict_of_ae_restrict_of_subset hsub_compl hf_supp
      have hae : (fun x : Cn n => ‖((f - wf : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)
          =ᵐ[volume.restrict Uᶜ] 0 := by
        filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f wf), hf_Uc,
          ae_restrict_of_ae hwf_ae, ae_restrict_mem hU_meas.compl] with x hsub hfx hwfx hxU
        have hxQ : ∀ α : GridIdx n M_nat, x ∉ Q α := by
          intro α hα
          exact hxU (hU_eq ▸ Set.mem_iUnion.mpr ⟨α, hα⟩)
        rw [hsub, Pi.sub_apply, hfx, Pi.zero_apply, hwfx]
        simp [hxQ]
      rw [lintegral_congr_ae hae]
      simp
    have h_disj_univ : Set.PairwiseDisjoint (↑(Finset.univ : Finset (GridIdx n M_nat))) Q :=
      fun α _ β _ hne => hQ_disj hne
    have h_norm_sum : ENNReal.ofReal (‖f - wf‖ ^ 2) =
        ∑ α : GridIdx n M_nat, F_α α (y_α α) := by
      rw [← L2Fn.lintegral_enorm_sq (f - wf),
        ← lintegral_add_compl (fun x : Cn n => ‖((f - wf : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) hU_meas,
        h_compl_zero, add_zero, lintegral_biUnion_finset h_disj_univ (fun α _ => hQ_meas α)]
      refine Finset.sum_congr rfl fun α _ => lintegral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub f wf), ae_restrict_of_ae hg_ae,
        ae_restrict_of_ae hwf_ae, ae_restrict_mem (hQ_meas α)] with x hsub hgx hwfx hxα
      have hsum_single : (∑ β : GridIdx n M_nat,
          c β * (Q β).indicator (fun _ => (1 : ℂ)) x) = c α := by
        rw [Finset.sum_eq_single α]
        · simp [hxα]
        · intro β _ hβ
          have hx_not_β : x ∉ Q β := Set.disjoint_left.mp (hQ_disj hβ.symm) hxα
          simp [hx_not_β]
        · intro habs
          exact False.elim (habs (Finset.mem_univ α))
      rw [hsub, Pi.sub_apply, hgx, hwfx, hsum_single]
    let B : Set (Cn n) := Metric.closedBall (0 : Cn n) d
    have hF_shift_le : ∀ α : GridIdx n M_nat, ∀ y ∈ Q α,
        F_α α y ≤ ∫⁻ z in B, ‖gₘ (y + z) - gₘ y‖ₑ ^ 2 := by
      intro α y hy
      dsimp only [F_α]
      rw [← lintegral_indicator (hQ_meas α), ← lintegral_indicator measurableSet_closedBall,
        ← lintegral_sub_right_eq_self
          (B.indicator fun z : Cn n => ‖gₘ (y + z) - gₘ y‖ₑ ^ 2) y]
      refine lintegral_mono fun x => ?_
      by_cases hx : x ∈ Q α
      · have hdist : x - y ∈ B := by
          rw [Metric.mem_closedBall, dist_zero_right]
          exact norm_sub_le_of_mem_gridCube hR₁ hM_nat hx hy
        simp [hx, hdist, add_sub_cancel]
      · simp [hx]
    have h_swap_B : (∫⁻ y : Cn n, ∫⁻ z in B, ‖gₘ (y + z) - gₘ y‖ₑ ^ 2) =
        ∫⁻ z in B, ∫⁻ y : Cn n,
          ‖((f : L2Fn n) : Cn n → ℂ) (y + z) - ((f : L2Fn n) : Cn n → ℂ) y‖ₑ ^ 2 := by
      have hprod : Measurable (Function.uncurry fun y z : Cn n => ‖gₘ (y + z) - gₘ y‖ₑ ^ 2) :=
        ((hg_meas.comp (measurable_fst.add measurable_snd)).sub
          (hg_meas.comp measurable_fst)).enorm.pow_const 2
      rw [lintegral_lintegral_swap hprod.aemeasurable]
      refine lintegral_congr fun z => lintegral_congr_ae ?_
      have hshift : (fun y : Cn n => ((f : L2Fn n) : Cn n → ℂ) (y + z)) =ᵐ[volume]
          fun y : Cn n => gₘ (y + z) :=
        (measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq_comp hg_ae
      filter_upwards [hshift, hg_ae] with y hyz hy
      rw [hyz, hy]
    have hvQ_lhs : vQ * ENNReal.ofReal (‖f - wf‖ ^ 2) ≤
        2 * ∫⁻ z in B, ∫⁻ y : Cn n,
          ‖((f : L2Fn n) : Cn n → ℂ) (y + z) - ((f : L2Fn n) : Cn n → ℂ) y‖ₑ ^ 2 := by
      calc vQ * ENNReal.ofReal (‖f - wf‖ ^ 2)
          = ∑ α : GridIdx n M_nat, vQ * F_α α (y_α α) := by
              rw [h_norm_sum, Finset.mul_sum]
        _ ≤ ∑ α : GridIdx n M_nat, 2 * ∫⁻ y in Q α, F_α α y := by
              refine Finset.sum_le_sum fun α _ => ?_
              simpa [hQ_vol α] using hy_bound α
        _ = 2 * ∑ α : GridIdx n M_nat, ∫⁻ y in Q α, F_α α y := (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * ∑ α : GridIdx n M_nat,
              ∫⁻ y in Q α, ∫⁻ z in B, ‖gₘ (y + z) - gₘ y‖ₑ ^ 2 := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun α _ => ?_) zero_le
              have hmeas_inner : Measurable fun y : Cn n =>
                  ∫⁻ z in B, ‖gₘ (y + z) - gₘ y‖ₑ ^ 2 := by
                have hprod : Measurable
                    (Function.uncurry fun y z : Cn n => ‖gₘ (y + z) - gₘ y‖ₑ ^ 2) :=
                  ((hg_meas.comp (measurable_fst.add measurable_snd)).sub
                    (hg_meas.comp measurable_fst)).enorm.pow_const 2
                exact hprod.lintegral_prod_right'
              exact setLIntegral_mono hmeas_inner (hF_shift_le α)
        _ = 2 * ∫⁻ y in U, ∫⁻ z in B, ‖gₘ (y + z) - gₘ y‖ₑ ^ 2 := by
              rw [lintegral_biUnion_finset h_disj_univ (fun α _ => hQ_meas α)]
        _ ≤ 2 * ∫⁻ y : Cn n, ∫⁻ z in B, ‖gₘ (y + z) - gₘ y‖ₑ ^ 2 :=
              mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral U _) zero_le
        _ = 2 * ∫⁻ z in B, ∫⁻ y : Cn n,
              ‖((f : L2Fn n) : Cn n → ℂ) (y + z) - ((f : L2Fn n) : Cn n → ℂ) y‖ₑ ^ 2 := by
              rw [h_swap_B]
    have h_freq_z : ∀ z ∈ B,
        (∫⁻ y : Cn n,
          ‖((f : L2Fn n) : Cn n → ℂ) (y + z) - ((f : L2Fn n) : Cn n → ℂ) y‖ₑ ^ 2) ≤
        ENNReal.ofReal (C_freq * rate) * sobolevNormSqFn s b f := by
      intro z hz
      rw [Metric.mem_closedBall, dist_zero_right] at hz
      rw [lintegral_shift_sub_enorm_sq_eq_fourier f z]
      unfold sobolevNormSqFn
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_mono fun ξ => ?_
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ zero_le
      rw [← ENNReal.ofReal_mul (mul_nonneg hC_freq_pos.le hrate_pos.le)]
      obtain ⟨hph_4, hph_lip⟩ := fourierChar_sub_one_enorm_sq_bounds z ξ
      by_cases hξ_hi : M ≤ ‖ξ‖
      · have h_hi := h_hi_bound M hM_ge_one ξ hξ_hi
        have h_prod_one : (M ^ (-2 * s) * M ^ (2 * s)) *
            ((Real.log (Real.exp 1 + M)) ^ (2 * b) *
              (Real.log (Real.exp 1 + M)) ^ (-2 * b)) = 1 := by
          have h1 : M ^ (-2 * s) * M ^ (2 * s) = 1 := by
            rw [← Real.rpow_add hM_pos, show -2 * s + 2 * s = 0 by ring, Real.rpow_zero]
          have h2 : (Real.log (Real.exp 1 + M)) ^ (2 * b) *
              (Real.log (Real.exp 1 + M)) ^ (-2 * b) = 1 := by
            rw [← Real.rpow_add hlogM_pos, show 2 * b + -2 * b = 0 by ring, Real.rpow_zero]
          rw [h1, h2, mul_one]
        have h4_le : (4 : ℝ) ≤ (C_freq * rate) * sobolevWeight s b ξ := by
          have hc_le : 4 / c_hi ≤ C_freq := le_max_left _ _
          have hstep1 : (4 : ℝ) = (4 / c_hi) * rate *
              (c_hi * M ^ (2 * s) * (Real.log (Real.exp 1 + M)) ^ (-2 * b)) := by
            dsimp [rate]
            calc (4 : ℝ)
                = (4 / c_hi * c_hi) * ((M ^ (-2 * s) * M ^ (2 * s)) *
                    ((Real.log (Real.exp 1 + M)) ^ (2 * b) *
                      (Real.log (Real.exp 1 + M)) ^ (-2 * b))) := by
                  rw [div_mul_cancel₀ 4 hc_hi_pos.ne', h_prod_one, mul_one]
              _ = (4 / c_hi) * (M ^ (-2 * s) * (Real.log (Real.exp 1 + M)) ^ (2 * b)) *
                    (c_hi * M ^ (2 * s) * (Real.log (Real.exp 1 + M)) ^ (-2 * b)) := by ring
          calc (4 : ℝ)
              = (4 / c_hi) * rate *
                  (c_hi * M ^ (2 * s) * (Real.log (Real.exp 1 + M)) ^ (-2 * b)) := hstep1
            _ ≤ (4 / c_hi) * rate * sobolevWeight s b ξ :=
                mul_le_mul_of_nonneg_left h_hi (by positivity)
            _ ≤ C_freq * rate * sobolevWeight s b ξ :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right hc_le hrate_pos.le)
                  (sobolevWeight_nonneg s b ξ)
        exact hph_4.trans ((ENNReal.ofReal_ofNat 4).symm.trans_le (ENNReal.ofReal_le_ofReal h4_le))
      · push Not at hξ_hi
        have hz_le_d : (2 * Real.pi * ‖z‖ * ‖ξ‖) ^ 2 ≤ (2 * Real.pi * d * ‖ξ‖) ^ 2 := by
          have h1 : 2 * Real.pi * ‖z‖ * ‖ξ‖ ≤ 2 * Real.pi * d * ‖ξ‖ := by
            gcongr
          exact pow_le_pow_left₀ (by positivity) h1 2
        have hd_eq : (2 * Real.pi * d * ‖ξ‖) ^ 2 = K_lo * (‖ξ‖ ^ 2 / M ^ 2) := by
          have hsq : Real.sqrt (2 * (n : ℝ)) ^ 2 = 2 * (n : ℝ) := Real.sq_sqrt (by positivity)
          calc (2 * Real.pi * d * ‖ξ‖) ^ 2
              = (8 * Real.pi * R₁) ^ 2 * (Real.sqrt (2 * (n : ℝ)) ^ 2) * (‖ξ‖ ^ 2 / M ^ 2) := by
                  dsimp [d, h]
                  field_simp [hM_pos.ne']
                  ring
            _ = K_lo * (‖ξ‖ ^ 2 / M ^ 2) := by rw [hsq]
        have h_low_ratio : ‖ξ‖ ^ 2 / M ^ 2 ≤ rate * sobolevWeight s b ξ := by
          by_cases hξ0 : ‖ξ‖ = 0
          · rw [hξ0, zero_pow two_ne_zero, zero_div]
            exact mul_nonneg hrate_pos.le (sobolevWeight_nonneg s b ξ)
          · have hξ_pos : 0 < ‖ξ‖ := lt_of_le_of_ne (norm_nonneg ξ) (Ne.symm hξ0)
            have h_exp_pos : 0 ≤ 2 - 2 * s := by linarith [hs.2]
            have h_rpow1 : ‖ξ‖ ^ (2 - 2 * s) ≤ M ^ (2 - 2 * s) :=
              Real.rpow_le_rpow hξ_pos.le hξ_hi.le h_exp_pos
            have h_xi_sq : ‖ξ‖ ^ 2 = ‖ξ‖ ^ (2 - 2 * s) * ‖ξ‖ ^ (2 * s) := by
              rw [← Real.rpow_two, ← Real.rpow_add hξ_pos]
              congr 1
              ring
            have h_M_div : M ^ (2 - 2 * s) / M ^ 2 = M ^ (-2 * s) := by
              rw [← Real.rpow_two, ← Real.rpow_sub hM_pos]
              congr 1
              ring
            have h_xi_2s : ‖ξ‖ ^ (2 * s) ≤ (1 + ‖ξ‖ ^ 2) ^ s := by
              calc ‖ξ‖ ^ (2 * s)
                  = (‖ξ‖ ^ 2) ^ s := by rw [← Real.rpow_two, ← Real.rpow_mul hξ_pos.le]
                _ ≤ (1 + ‖ξ‖ ^ 2) ^ s :=
                    Real.rpow_le_rpow (sq_nonneg _) (by linarith) hs.1.le
            have h_log_le : (Real.log (Real.exp 1 + ‖ξ‖)) ^ (2 * b) ≤
                (Real.log (Real.exp 1 + M)) ^ (2 * b) :=
              Real.rpow_le_rpow (log_exp_one_add_norm_pos ξ).le
                (Real.log_le_log (exp_one_add_norm_pos ξ) (by linarith)) (by linarith)
            have h_weight_rel : (1 + ‖ξ‖ ^ 2) ^ s ≤
                (Real.log (Real.exp 1 + M)) ^ (2 * b) * sobolevWeight s b ξ := by
              unfold sobolevWeight
              have hden_pos : 0 < (Real.log (Real.exp 1 + ‖ξ‖)) ^ (2 * b) :=
                Real.rpow_pos_of_pos (log_exp_one_add_norm_pos ξ) (2 * b)
              calc (1 + ‖ξ‖ ^ 2) ^ s
                  = (Real.log (Real.exp 1 + ‖ξ‖)) ^ (2 * b) *
                      ((1 + ‖ξ‖ ^ 2) ^ s / (Real.log (Real.exp 1 + ‖ξ‖)) ^ (2 * b)) := by
                    field_simp [hden_pos.ne']
                _ ≤ (Real.log (Real.exp 1 + M)) ^ (2 * b) *
                      ((1 + ‖ξ‖ ^ 2) ^ s / (Real.log (Real.exp 1 + ‖ξ‖)) ^ (2 * b)) :=
                    mul_le_mul_of_nonneg_right h_log_le (by positivity)
            calc ‖ξ‖ ^ 2 / M ^ 2
                = (‖ξ‖ ^ (2 - 2 * s) / M ^ 2) * ‖ξ‖ ^ (2 * s) := by
                    rw [h_xi_sq]
                    ring
              _ ≤ (M ^ (2 - 2 * s) / M ^ 2) * (1 + ‖ξ‖ ^ 2) ^ s := by
                    gcongr
              _ = M ^ (-2 * s) * (1 + ‖ξ‖ ^ 2) ^ s := by rw [h_M_div]
              _ ≤ M ^ (-2 * s) *
                    ((Real.log (Real.exp 1 + M)) ^ (2 * b) * sobolevWeight s b ξ) :=
                    mul_le_mul_of_nonneg_left h_weight_rel (Real.rpow_nonneg hM_pos.le _)
              _ = rate * sobolevWeight s b ξ := by dsimp [rate]; ring
        have h_lo_full : (2 * Real.pi * ‖z‖ * ‖ξ‖) ^ 2 ≤
            (C_freq * rate) * sobolevWeight s b ξ := by
          have hK_le : K_lo ≤ C_freq := le_max_right _ _
          calc (2 * Real.pi * ‖z‖ * ‖ξ‖) ^ 2
              ≤ (2 * Real.pi * d * ‖ξ‖) ^ 2 := hz_le_d
            _ = K_lo * (‖ξ‖ ^ 2 / M ^ 2) := hd_eq
            _ ≤ K_lo * (rate * sobolevWeight s b ξ) :=
                mul_le_mul_of_nonneg_left h_low_ratio hK_lo_pos.le
            _ ≤ C_freq * (rate * sobolevWeight s b ξ) :=
                mul_le_mul_of_nonneg_right hK_le
                  (mul_nonneg hrate_pos.le (sobolevWeight_nonneg s b ξ))
            _ = (C_freq * rate) * sobolevWeight s b ξ := by ring
        exact hph_lip.trans (ENNReal.ofReal_le_ofReal h_lo_full)
    have hvol_B : volume B = ENNReal.ofReal K_vol * vQ := by
      have hB1 : volume B = ENNReal.ofReal (d ^ (2 * n)) * volume (Metric.ball (0 : Cn n) 1) := by
        simpa [B, finrank_real_cn n] using
          Measure.addHaar_closedBall (volume (α := Cn n)) (0 : Cn n) hd_pos.le
      have hd_pow : d ^ (2 * n) = h ^ (2 * n) * (2 * (n : ℝ)) ^ n := by
        dsimp [d]
        rw [mul_pow, pow_mul (Real.sqrt (2 * (n : ℝ))) 2 n, Real.sq_sqrt (by positivity)]
      have hball_ofReal : volume (Metric.ball (0 : Cn n) 1) = ENNReal.ofReal V_ball :=
        (ENNReal.ofReal_toReal hvol_ball_lt.ne).symm
      have hcube_ofReal : volume (unitCube n) = ENNReal.ofReal V_cube :=
        (ENNReal.ofReal_toReal hvol_cube_lt.ne).symm
      rw [hB1, hd_pow, hball_ofReal]
      dsimp [vQ, K_vol]
      rw [hcube_ofReal, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp [hV_cube_pos.ne']
    have hB_int : (∫⁻ z in B, ∫⁻ y : Cn n,
        ‖((f : L2Fn n) : Cn n → ℂ) (y + z) - ((f : L2Fn n) : Cn n → ℂ) y‖ₑ ^ 2) ≤
        volume B * (ENNReal.ofReal (C_freq * rate) * sobolevNormSqFn s b f) := by
      calc (∫⁻ z in B, ∫⁻ y : Cn n,
            ‖((f : L2Fn n) : Cn n → ℂ) (y + z) - ((f : L2Fn n) : Cn n → ℂ) y‖ₑ ^ 2)
          ≤ ∫⁻ _z in B, (ENNReal.ofReal (C_freq * rate) * sobolevNormSqFn s b f) :=
            setLIntegral_mono measurable_const h_freq_z
        _ = (ENNReal.ofReal (C_freq * rate) * sobolevNormSqFn s b f) * volume B := by
            rw [lintegral_const, Measure.restrict_apply_univ]
        _ = volume B * (ENNReal.ofReal (C_freq * rate) * sobolevNormSqFn s b f) := mul_comm _ _
    have hvQ_full : vQ * ENNReal.ofReal (‖f - wf‖ ^ 2) ≤
        vQ * (ENNReal.ofReal (C_fn * rate) * sobolevNormSqFn s b f) := by
      have h2_ofReal : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := ENNReal.ofReal_ofNat 2 |>.symm
      calc vQ * ENNReal.ofReal (‖f - wf‖ ^ 2)
          ≤ 2 * (volume B * (ENNReal.ofReal (C_freq * rate) * sobolevNormSqFn s b f)) :=
            hvQ_lhs.trans (mul_le_mul_of_nonneg_left hB_int zero_le)
        _ = vQ * ((ENNReal.ofReal 2 * ENNReal.ofReal K_vol *
              ENNReal.ofReal (C_freq * rate)) * sobolevNormSqFn s b f) := by
            rw [hvol_B, ← h2_ofReal]
            ring
        _ = vQ * (ENNReal.ofReal (C_fn * rate) * sobolevNormSqFn s b f) := by
            rw [← ENNReal.ofReal_mul zero_le_two,
              ← ENNReal.ofReal_mul (by positivity)]
            dsimp [C_fn]
            ring_nf
    exact ennreal_le_of_mul_le_mul_left hvQ_pos.ne' hvQ_ne_top hvQ_full
  refine ⟨W, hfinW, hrankW, fun u hu_supp hsob hQ_nn => ?_⟩
  choose c_I hc_I using fun I : MultiIdx n (q + 1) => h_scalar (u.ofLp I) (hu_supp I)
  let c_all : (MultiIdx n (q + 1) × GridIdx n M_nat) → ℂ := fun p => c_I p.1 p.2
  let w : L2Form n (q + 1) := Ψ_form c_all
  have hw_mem : w ∈ W := ⟨c_all, rfl⟩
  refine ⟨w, hw_mem, ?_⟩
  have h_sum_enorm : ENNReal.ofReal (‖u - w‖ ^ 2) ≤
      ENNReal.ofReal (C₂ * M ^ (-2 * s) * (Real.log (Real.exp 1 + M)) ^ (2 * b) * Qform D u) := by
    calc ENNReal.ofReal (‖u - w‖ ^ 2)
        = ∑ I : MultiIdx n (q + 1), ENNReal.ofReal (‖(u - w).ofLp I‖ ^ 2) := by
            rw [L2Form.norm_sq_eq_sum, ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      _ = ∑ I : MultiIdx n (q + 1),
            ENNReal.ofReal (‖u.ofLp I - ∑ α : GridIdx n M_nat, c_I I α • ind α‖ ^ 2) := rfl
      _ ≤ ∑ I : MultiIdx n (q + 1),
            ENNReal.ofReal (C_fn * rate) * sobolevNormSqFn s b (u.ofLp I) :=
            Finset.sum_le_sum fun I _ => hc_I I
      _ = ENNReal.ofReal (C_fn * rate) * sobolevNormSq s b u :=
            (Finset.mul_sum _ _ _).symm
      _ ≤ ENNReal.ofReal (C_fn * rate) * ENNReal.ofReal (C₁ * Qform D u) :=
            mul_le_mul_of_nonneg_left hsob zero_le
      _ = ENNReal.ofReal
            (C₂ * M ^ (-2 * s) * (Real.log (Real.exp 1 + M)) ^ (2 * b) * Qform D u) := by
            rw [← ENNReal.ofReal_mul (mul_nonneg hC_fn_pos.le hrate_pos.le)]
            congr 1
            dsimp [C₂, rate]
            ring
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h_sum_enorm

private lemma eigenvalue_bound_aux (n : ℕ) (s b C R : ℝ) (hs : 0 < s ∧ s < 1) (hb_nonneg : 0 ≤ b) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (q : ℕ), q < n →
        ∀ D : Set (Cn n), Bornology.IsBounded D → IsPseudoconvex D → Metric.diam D ≤ R →
          ZeroExtensionEstimate D q s b C →
            ∀ j : ℕ, 1 ≤ j →
              eigenvalueSeq (dbarNeumannOp D q) j ≤
                C' * (j : ℝ) ^ (-s / (n : ℝ)) *
                  (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · refine ⟨1, zero_lt_one, fun q hq => absurd hq (Nat.not_lt_zero q)⟩
  have hn : 1 ≤ n := hn_pos
  have hn_real_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  let R₁ : ℝ := max R 1
  let C₁ : ℝ := max C 1
  have hR₁ : 1 ≤ R₁ := le_max_right R 1
  have hC₁ : 1 ≤ C₁ := le_max_right C 1
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁
  obtain ⟨C₀, hC₀_pos, hC₀_le⟩ := exists_sobolevNormSq_le_of_lt hs.1 0 b
  obtain ⟨K₀, C₂, hK₀, hC₂_pos, hpoly⟩ :=
    exists_poly_subspace_approx hn hs hb_nonneg hR₁ hC₁
  let A_step : ℕ := 2 * 2 ^ n * K₀ ^ (2 * n)
  have hA_step_pos : 1 ≤ A_step := by
    dsimp [A_step]
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    have h2 : 1 ≤ K₀ ^ (2 * n) := Nat.one_le_pow _ _ hK₀
    nlinarith
  let B₀ : ℝ := (A_step : ℝ) * (2 : ℝ) ^ (2 * n)
  have hB₀_pos : 0 < B₀ := by positivity
  let C' : ℝ := max (C₀ * C₁ * (A_step : ℝ) ^ (s / (n : ℝ)))
    (C₂ * B₀ ^ (s / (n : ℝ)))
  have hC'_pos : 0 < C' := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C', hC'_pos, fun q hq D hb hpc hdiam hze j hj => ?_⟩
  have hj_real_ge : 1 ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
  have hj_real_pos : 0 < (j : ℝ) := zero_lt_one.trans_le hj_real_ge
  have hlog_j_ge : 1 ≤ Real.log (Real.exp 1 + (j : ℝ)) := by
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log (Real.exp 1 + (j : ℝ)) :=
          Real.log_le_log (Real.exp_pos 1) (by linarith)
  have hlog_j_rpow_ge : 1 ≤ (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) :=
    Real.one_le_rpow hlog_j_ge (by linarith)
  rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · have hN0 : dbarNeumannOp (∅ : Set (Cn n)) q = 0 := by
      ext f : 1
      exact dbarNeumannOp_eq_zero_of_ortho ∅ q fun g hg => by
        rw [(supportedIn_empty_iff g).mp hg, inner_zero_left]
    rw [hN0, eigenvalueSeq_eq_singularValueSeq, singularValueSeq_zero_op]
    positivity
  have hD_open : IsOpen D := hpc.1
  have hD_sub : D ⊆ Metric.closedBall z₀ R₁ := by
    intro x hx
    rw [Metric.mem_closedBall]
    exact (Metric.dist_le_diam_of_mem hb hx hz₀).trans (hdiam.trans (le_max_left R 1))
  have hze₁ : ∀ u : L2Form n (q + 1), InV D u →
      sobolevNormSq s b u ≤ ENNReal.ofReal (C₁ * Qform D u) := by
    intro u hu
    have hQ : 0 ≤ Qform D u := Qform_nonneg D u
    exact (hze u hu).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left C 1) hQ))
  by_cases hj_small : j ≤ A_step
  · have hnorm_u : ∀ u : L2Form n (q + 1), InV D u →
        ∃ w ∈ (⊥ : Submodule ℂ (L2Form n (q + 1))), ‖u - w‖ ^ 2 ≤ (C₀ * C₁) * Qform D u := by
      intro u hu
      refine ⟨0, Submodule.zero_mem _, ?_⟩
      rw [sub_zero]
      have hQ : 0 ≤ Qform D u := Qform_nonneg D u
      have h1 : ENNReal.ofReal (‖u‖ ^ 2) ≤ ENNReal.ofReal (C₀ * (C₁ * Qform D u)) := by
        calc ENNReal.ofReal (‖u‖ ^ 2)
            = sobolevNormSq 0 0 u := (sobolevNormSq_zero_zero u).symm
          _ ≤ ENNReal.ofReal C₀ * sobolevNormSq s b u := hC₀_le u
          _ ≤ ENNReal.ofReal C₀ * ENNReal.ofReal (C₁ * Qform D u) :=
              mul_le_mul_of_nonneg_left (hze₁ u hu) zero_le
          _ = ENNReal.ofReal (C₀ * (C₁ * Qform D u)) :=
              (ENNReal.ofReal_mul hC₀_pos.le).symm
      have h2 := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
      linarith
    have heig_le : eigenvalueSeq (dbarNeumannOp D q) j ≤ C₀ * C₁ :=
      dbarNeumannOp_eigenvalue_le_of_subspace (r := 0) hD_open ⊥
        (by simp) (by positivity) hnorm_u j (by omega)
    have hj_le_A : (j : ℝ) ≤ (A_step : ℝ) := Nat.cast_le.mpr hj_small
    have hrpow_A : 1 ≤ (A_step : ℝ) ^ (s / (n : ℝ)) * (j : ℝ) ^ (-s / (n : ℝ)) := by
      have h1 : (j : ℝ) ^ (s / (n : ℝ)) ≤ (A_step : ℝ) ^ (s / (n : ℝ)) :=
        Real.rpow_le_rpow hj_real_pos.le hj_le_A (div_pos hs.1 hn_real_pos).le
      have h2 : (j : ℝ) ^ (s / (n : ℝ)) * (j : ℝ) ^ (-s / (n : ℝ)) = 1 := by
        rw [← Real.rpow_add hj_real_pos, show s / (n : ℝ) + -s / (n : ℝ) = 0 by ring,
          Real.rpow_zero]
      calc (1 : ℝ)
          = (j : ℝ) ^ (s / (n : ℝ)) * (j : ℝ) ^ (-s / (n : ℝ)) := h2.symm
        _ ≤ (A_step : ℝ) ^ (s / (n : ℝ)) * (j : ℝ) ^ (-s / (n : ℝ)) :=
            mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hj_real_pos.le _)
    calc eigenvalueSeq (dbarNeumannOp D q) j
        ≤ C₀ * C₁ := heig_le
      _ ≤ (C₀ * C₁) * ((A_step : ℝ) ^ (s / (n : ℝ)) * (j : ℝ) ^ (-s / (n : ℝ))) :=
          le_mul_of_one_le_right (by positivity) hrpow_A
      _ = (C₀ * C₁ * (A_step : ℝ) ^ (s / (n : ℝ))) * (j : ℝ) ^ (-s / (n : ℝ)) * 1 := by ring
      _ ≤ C' * (j : ℝ) ^ (-s / (n : ℝ)) * (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) := by
          gcongr
          exact le_max_left _ _
  · push Not at hj_small
    let S_m : Finset ℕ := (Finset.range (j + 1)).filter (fun m : ℕ => A_step * m ^ (2 * n) + 1 ≤ j)
    have h1_mem : 1 ∈ S_m := by
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      simpa using hj_small
    let M_nat : ℕ := S_m.max' ⟨1, h1_mem⟩
    have hM_ge : 1 ≤ M_nat := Finset.le_max' S_m 1 h1_mem
    have hM_mem : M_nat ∈ S_m := Finset.max'_mem S_m ⟨1, h1_mem⟩
    have hM_step : A_step * M_nat ^ (2 * n) + 1 ≤ j := (Finset.mem_filter.mp hM_mem).2
    have hj_le_next : j ≤ A_step * (M_nat + 1) ^ (2 * n) := by
      by_contra! hgt
      have hpow_ge : M_nat + 1 ≤ (M_nat + 1) ^ (2 * n) :=
        Nat.le_self_pow (by omega) (M_nat + 1)
      have hle_j : M_nat + 1 ≤ j := by nlinarith
      have hsucc_mem : M_nat + 1 ∈ S_m := by
        rw [Finset.mem_filter, Finset.mem_range]
        exact ⟨by omega, by omega⟩
      have hcontra : M_nat + 1 ≤ M_nat := Finset.le_max' S_m (M_nat + 1) hsucc_mem
      omega
    have hM_le_j : M_nat ≤ j := by
      have hpow_ge : M_nat ≤ M_nat ^ (2 * n) := Nat.le_self_pow (by omega) M_nat
      nlinarith
    obtain ⟨W, hfinW, hrankW, happroxW⟩ :=
      hpoly q hq D z₀ hD_open.measurableSet hD_sub M_nat hM_ge
    have : FiniteDimensional ℂ W := hfinW
    have hr_bound : 2 * (2 ^ n * (K₀ * M_nat) ^ (2 * n)) + 1 ≤ j := by
      have heq : 2 * (2 ^ n * (K₀ * M_nat) ^ (2 * n)) = A_step * M_nat ^ (2 * n) := by
        dsimp [A_step]
        rw [mul_pow]
        ring
      omega
    let δ : ℝ := C₂ * (M_nat : ℝ) ^ (-2 * s) *
      (Real.log (Real.exp 1 + (M_nat : ℝ))) ^ (2 * b)
    have hM_real_pos : 0 < (M_nat : ℝ) := Nat.cast_pos.mpr hM_ge
    have hlogM_pos : 0 < Real.log (Real.exp 1 + (M_nat : ℝ)) := by
      exact zero_lt_one.trans_le (by
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (Real.exp 1 + (M_nat : ℝ)) :=
              Real.log_le_log (Real.exp_pos 1) (by linarith [Real.exp_pos 1, hM_real_pos]))
    have hlogM_rpow_pos : 0 < (Real.log (Real.exp 1 + (M_nat : ℝ))) ^ (2 * b) :=
      Real.rpow_pos_of_pos hlogM_pos (2 * b)
    have hδ_nn : 0 ≤ δ := by
      dsimp [δ]
      positivity
    have heig_le : eigenvalueSeq (dbarNeumannOp D q) j ≤ δ := by
      refine dbarNeumannOp_eigenvalue_le_of_subspace hD_open W hrankW hδ_nn ?_ j hr_bound
      intro u hu
      exact happroxW u hu.1 (hze₁ u hu) (Qform_nonneg D u)
    have hj_le_B0 : (j : ℝ) ≤ B₀ * (M_nat : ℝ) ^ (2 * n) := by
      have h1 : M_nat + 1 ≤ 2 * M_nat := by omega
      have h2 : j ≤ A_step * (2 * M_nat) ^ (2 * n) :=
        hj_le_next.trans (Nat.mul_le_mul_left A_step (Nat.pow_le_pow_left h1 (2 * n)))
      have h3 : (j : ℝ) ≤ ((A_step * (2 * M_nat) ^ (2 * n) : ℕ) : ℝ) := Nat.cast_le.mpr h2
      calc (j : ℝ)
          ≤ (A_step : ℝ) * ((2 : ℝ) * (M_nat : ℝ)) ^ (2 * n) := by exact_mod_cast h3
        _ = B₀ * (M_nat : ℝ) ^ (2 * n) := by dsimp [B₀]; rw [mul_pow]; ring
    have hrpow_M : (M_nat : ℝ) ^ (-2 * s) ≤ B₀ ^ (s / (n : ℝ)) * (j : ℝ) ^ (-s / (n : ℝ)) := by
      have h1 : (j : ℝ) ^ (s / (n : ℝ)) ≤ (B₀ * (M_nat : ℝ) ^ (2 * n)) ^ (s / (n : ℝ)) :=
        Real.rpow_le_rpow hj_real_pos.le hj_le_B0 (div_pos hs.1 hn_real_pos).le
      have h2 : (B₀ * (M_nat : ℝ) ^ (2 * n)) ^ (s / (n : ℝ)) =
          B₀ ^ (s / (n : ℝ)) * (M_nat : ℝ) ^ (2 * s) := by
        rw [Real.mul_rpow hB₀_pos.le (pow_nonneg hM_real_pos.le _), ← Real.rpow_natCast,
          ← Real.rpow_mul hM_real_pos.le]
        congr 2
        push_cast
        field_simp [hn_real_pos.ne']
      rw [h2] at h1
      have h3 : (M_nat : ℝ) ^ (-2 * s) * (M_nat : ℝ) ^ (2 * s) = 1 := by
        rw [← Real.rpow_add hM_real_pos, show -2 * s + 2 * s = 0 by ring, Real.rpow_zero]
      have h4 : (j : ℝ) ^ (s / (n : ℝ)) * (j : ℝ) ^ (-s / (n : ℝ)) = 1 := by
        rw [← Real.rpow_add hj_real_pos, show s / (n : ℝ) + -s / (n : ℝ) = 0 by ring,
          Real.rpow_zero]
      have hM_inv_pos : 0 < (M_nat : ℝ) ^ (-2 * s) := Real.rpow_pos_of_pos hM_real_pos _
      have hj_inv_pos : 0 < (j : ℝ) ^ (-s / (n : ℝ)) := Real.rpow_pos_of_pos hj_real_pos _
      calc (M_nat : ℝ) ^ (-2 * s)
          = (M_nat : ℝ) ^ (-2 * s) * ((j : ℝ) ^ (s / (n : ℝ)) * (j : ℝ) ^ (-s / (n : ℝ))) := by
              rw [h4, mul_one]
        _ ≤ (M_nat : ℝ) ^ (-2 * s) *
              ((B₀ ^ (s / (n : ℝ)) * (M_nat : ℝ) ^ (2 * s)) * (j : ℝ) ^ (-s / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hj_inv_pos.le) hM_inv_pos.le
        _ = B₀ ^ (s / (n : ℝ)) * ((M_nat : ℝ) ^ (-2 * s) * (M_nat : ℝ) ^ (2 * s)) *
              (j : ℝ) ^ (-s / (n : ℝ)) := by ring
        _ = B₀ ^ (s / (n : ℝ)) * (j : ℝ) ^ (-s / (n : ℝ)) := by rw [h3, mul_one]
    have hlog_M_le : (Real.log (Real.exp 1 + (M_nat : ℝ))) ^ (2 * b) ≤
        (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) := by
      have hMj : (M_nat : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hM_le_j
      exact Real.rpow_le_rpow hlogM_pos.le
        (Real.log_le_log (by positivity) (by linarith)) (by linarith)
    calc eigenvalueSeq (dbarNeumannOp D q) j
        ≤ C₂ * (M_nat : ℝ) ^ (-2 * s) * (Real.log (Real.exp 1 + (M_nat : ℝ))) ^ (2 * b) := heig_le
      _ ≤ C₂ * (B₀ ^ (s / (n : ℝ)) * (j : ℝ) ^ (-s / (n : ℝ))) *
            (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) := by
          have hlogM_nn : 0 ≤ (Real.log (Real.exp 1 + (M_nat : ℝ))) ^ (2 * b) := hlogM_rpow_pos.le
          gcongr
      _ = (C₂ * B₀ ^ (s / (n : ℝ))) * (j : ℝ) ^ (-s / (n : ℝ)) *
            (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) := by ring
      _ ≤ C' * (j : ℝ) ^ (-s / (n : ℝ)) *
            (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) := by
          gcongr
          exact le_max_right _ _

/-- [thm:spectral] **Theorem 13.1, Part 1** (Compactness of `N_{q+1}`). Let `D ⋐ ℂⁿ` be bounded and
pseudoconvex, `q < n`, `0 < s < 1`, and `b ≥ 0`. If `ZeroExtensionEstimate D q s b C` holds, then
`dbarNeumannOp D q` is a compact operator. -/
theorem thm_13_1_1 {n q : ℕ} (hq : q < n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D)
    (s b C : ℝ) (hs : 0 < s ∧ s < 1) (hb_nonneg : 0 ≤ b)
    (hze : ZeroExtensionEstimate D q s b C) :
    IsCompactOp (dbarNeumannOp D q) := by
  obtain ⟨C', hC'_pos, hbound⟩ := eigenvalue_bound_aux n s b C (Metric.diam D) hs hb_nonneg
  have heig := hbound q hq D hb hpc le_rfl hze
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le q |>.trans_lt hq)
  let α : ℝ := s / (n : ℝ)
  have hα : 0 < α := div_pos hs.1 hn_pos
  refine isCompactOp_of_forall_pos_approx fun ε hε => ?_
  let δ : ℝ := α / (2 * (2 * b + 1))
  have hδ : 0 < δ := div_pos hα (by positivity)
  let M_log : ℝ := ((Real.exp 1 + 1) ^ δ / δ) ^ (2 * b)
  have hM_log_pos : 0 < M_log := Real.rpow_pos_of_pos
    (div_pos (Real.rpow_pos_of_pos (by linarith [Real.exp_pos 1]) δ) hδ) (2 * b)
  obtain ⟨j, hj_gt⟩ := exists_nat_gt (max 1 (((C' * M_log) / ε + 1) ^ (2 / α)))
  have hj_real_gt : max 1 (((C' * M_log) / ε + 1) ^ (2 / α)) < (j : ℝ) := hj_gt
  have hj_ge_one_real : 1 ≤ (j : ℝ) := (le_max_left _ _).trans hj_real_gt.le
  have hj_ge_one : 1 ≤ j := Nat.one_le_cast.mp hj_ge_one_real
  have hj_pos : 0 < (j : ℝ) := zero_lt_one.trans_le hj_ge_one_real
  have hlog_dom : (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) ≤ M_log * (j : ℝ) ^ (α / 2) := by
    have hej_pos : 0 < Real.exp 1 + (j : ℝ) := by linarith [Real.exp_pos 1]
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 + (j : ℝ)) :=
      Real.log_nonneg (by linarith [Real.one_le_exp zero_le_one])
    have hej_le : Real.exp 1 + (j : ℝ) ≤ (Real.exp 1 + 1) * (j : ℝ) := by
      nlinarith [Real.exp_pos 1]
    have h1 : δ * Real.log (Real.exp 1 + (j : ℝ)) ≤ (Real.exp 1 + 1) ^ δ * (j : ℝ) ^ δ := by
      calc δ * Real.log (Real.exp 1 + (j : ℝ))
          = Real.log ((Real.exp 1 + (j : ℝ)) ^ δ) := (Real.log_rpow hej_pos δ).symm
        _ ≤ (Real.exp 1 + (j : ℝ)) ^ δ :=
            (Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hej_pos δ)).trans (by linarith)
        _ ≤ ((Real.exp 1 + 1) * (j : ℝ)) ^ δ := Real.rpow_le_rpow hej_pos.le hej_le hδ.le
        _ = (Real.exp 1 + 1) ^ δ * (j : ℝ) ^ δ :=
            Real.mul_rpow (by linarith [Real.exp_pos 1]) hj_pos.le
    have h2 : Real.log (Real.exp 1 + (j : ℝ)) ≤ ((Real.exp 1 + 1) ^ δ / δ) * (j : ℝ) ^ δ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
      linarith
    have h2b_le : δ * (2 * b) ≤ α / 2 := by
      dsimp [δ]
      have hden_pos : 0 < 2 * (2 * b + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden_pos zero_lt_two]
      linarith
    calc (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b)
        ≤ (((Real.exp 1 + 1) ^ δ / δ) * (j : ℝ) ^ δ) ^ (2 * b) :=
          Real.rpow_le_rpow hlog_nn h2 (by positivity)
      _ = M_log * (j : ℝ) ^ (δ * (2 * b)) := by
          rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hj_pos.le δ),
            ← Real.rpow_mul hj_pos.le]
      _ ≤ M_log * (j : ℝ) ^ (α / 2) :=
          mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hj_ge_one_real h2b_le)
            hM_log_pos.le
  have hj_rpow_gt : (C' * M_log) / ε < (j : ℝ) ^ (α / 2) := by
    have hbase_lt : ((C' * M_log) / ε + 1) ^ (2 / α) < (j : ℝ) :=
      lt_of_le_of_lt (le_max_right _ _) hj_real_gt
    have hbase_pos : 0 < (C' * M_log) / ε + 1 := by positivity
    calc (C' * M_log) / ε
        < (C' * M_log) / ε + 1 := lt_add_one _
      _ = (((C' * M_log) / ε + 1) ^ (2 / α)) ^ (α / 2) := by
          rw [← Real.rpow_mul hbase_pos.le, show (2 / α) * (α / 2) = 1 by field_simp [hα.ne'],
            Real.rpow_one]
      _ < (j : ℝ) ^ (α / 2) :=
          Real.rpow_lt_rpow (Real.rpow_pos_of_pos hbase_pos _).le hbase_lt (half_pos hα)
  have hdecay_lt : (C' * M_log) * (j : ℝ) ^ (-α / 2) < ε := by
    have h1 : C' * M_log < ε * (j : ℝ) ^ (α / 2) := by linarith [(div_lt_iff₀ hε).mp hj_rpow_gt]
    have h2 : (j : ℝ) ^ (α / 2) * (j : ℝ) ^ (-α / 2) = 1 := by
      rw [← Real.rpow_add hj_pos, show α / 2 + -α / 2 = 0 by ring, Real.rpow_zero]
    have hj_neg_pos : 0 < (j : ℝ) ^ (-α / 2) := Real.rpow_pos_of_pos hj_pos _
    calc (C' * M_log) * (j : ℝ) ^ (-α / 2)
        < (ε * (j : ℝ) ^ (α / 2)) * (j : ℝ) ^ (-α / 2) :=
          mul_lt_mul_of_pos_right h1 hj_neg_pos
      _ = ε * ((j : ℝ) ^ (α / 2) * (j : ℝ) ^ (-α / 2)) := by ring
      _ = ε := by rw [h2, mul_one]
  refine ⟨j, hj_ge_one, ?_⟩
  rw [← eigenvalueSeq_eq_singularValueSeq]
  calc eigenvalueSeq (dbarNeumannOp D q) j
      ≤ C' * (j : ℝ) ^ (-α) * (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) := by
          simpa [α, neg_div] using heig j hj_ge_one
    _ ≤ C' * (j : ℝ) ^ (-α) * (M_log * (j : ℝ) ^ (α / 2)) :=
        mul_le_mul_of_nonneg_left hlog_dom (by positivity)
    _ = (C' * M_log) * ((j : ℝ) ^ (-α) * (j : ℝ) ^ (α / 2)) := by ring
    _ = (C' * M_log) * (j : ℝ) ^ (-α / 2) := by
        rw [← Real.rpow_add hj_pos, show -α + α / 2 = -α / 2 by ring]
    _ < ε := hdecay_lt

/-- [thm:spectral] **Theorem 13.1, Part 2** (Eigenvalue decay `(13.1)`). Given `n`, `0 < s < 1`,
`b ≥ 0`, `C`, and `R`, there is a constant `C' > 0` depending only on `n`, `s`, `b`, `C`, and `R`
such that for every degree `q < n` and every bounded pseudoconvex `D ⊂ ℂⁿ` with `diam D ≤ R`
satisfying `ZeroExtensionEstimate D q s b C`, the eigenvalues of `dbarNeumannOp D q` satisfy
`μ_j(N_{q+1}) ≤ C' j^{-s/n} [log(e + j)]^{2b}` for all `j ≥ 1`.

Constant dependency encoding: `C'` is chosen after `n`, `s`, `b`, `C`, and `R`, before `q` and `D`
(subject to `Metric.diam D ≤ R`). -/
theorem thm_13_1_2 (n : ℕ) (s b C R : ℝ) (hs : 0 < s ∧ s < 1) (hb_nonneg : 0 ≤ b) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (q : ℕ), q < n →
        ∀ D : Set (Cn n), Bornology.IsBounded D → IsPseudoconvex D → Metric.diam D ≤ R →
          ZeroExtensionEstimate D q s b C →
            ∀ j : ℕ, 1 ≤ j →
              eigenvalueSeq (dbarNeumannOp D q) j ≤
                C' * (j : ℝ) ^ (-s / (n : ℝ)) *
                  (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) :=
  eigenvalue_bound_aux n s b C R hs hb_nonneg

/-- [thm:spectral] **Theorem 13.1, Part 3** (Schatten membership). Let `D ⋐ ℂⁿ` be bounded and
pseudoconvex, `q < n`, `0 < s < 1`, and `b ≥ 0`. If `ZeroExtensionEstimate D q s b C` holds, then
`dbarNeumannOp D q ∈ 𝔖_p` for every `p > n / s`. -/
theorem thm_13_1_3 {n q : ℕ} (hq : q < n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D)
    (s b C : ℝ) (hs : 0 < s ∧ s < 1) (hb_nonneg : 0 ≤ b)
    (hze : ZeroExtensionEstimate D q s b C) :
    ∀ p : ℝ, (n : ℝ) / s < p → InSchattenClass p (dbarNeumannOp D q) := by
  intro p hp
  have hcomp : IsCompactOp (dbarNeumannOp D q) :=
    thm_13_1_1 hq D hb hpc s b C hs hb_nonneg hze
  obtain ⟨C', hC'_pos, hbound⟩ := thm_13_1_2 n s b C (Metric.diam D) hs hb_nonneg
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_le q |>.trans_lt hq)
  have hα_pos : 0 < s / (n : ℝ) := div_pos hs.1 hn_pos
  have hp_gt : 1 / (s / (n : ℝ)) < p := by
    rw [one_div_div]
    exact hp
  refine inSchattenClass_of_singularValue_bound (β := 2 * b) hcomp hC'_pos.le hα_pos hp_gt
    fun k hk => ?_
  rw [← eigenvalueSeq_eq_singularValueSeq, ← neg_div]
  exact hbound q hq D hb hpc le_rfl hze k hk

/-- [thm:spectral] **Theorem 13.1** (Eigenvalue and Schatten bounds). Given `n`, `0 < s < 1`,
`b ≥ 0`, `C`, and `R`, there is a constant `C' > 0` depending only on `C`, `n`, `s`, `b`, and `R`
such that for every `q < n` and every bounded pseudoconvex `D ⊂ ℂⁿ` with `diam D ≤ R` satisfying
`ZeroExtensionEstimate D q s b C`:
1. `dbarNeumannOp D q` is compact;
2. `μ_j(dbarNeumannOp D q) ≤ C' j^{-s/n} [log(e + j)]^{2b}` for every `j ≥ 1`; and
3. `dbarNeumannOp D q ∈ 𝔖_p` for every `p > n / s`.

Constant dependency encoding: `C'` is chosen after `n`, `s`, `b`, `C`, and `R`, before `q` and `D`
(subject to `Metric.diam D ≤ R`). The reciprocal phrasing for `ν_j(□_q) = μ_j(N_q)⁻¹` is represented
via `dbarNeumannOp D q` (`Foundations/Spectral.lean` models spectral theory directly on the bounded
inverse `N_{q+1}`). -/
theorem thm_13_1 (n : ℕ) (s b C R : ℝ) (hs : 0 < s ∧ s < 1) (hb_nonneg : 0 ≤ b) :
    ∃ C' : ℝ, 0 < C' ∧
      ∀ (q : ℕ), q < n →
        ∀ D : Set (Cn n), Bornology.IsBounded D → IsPseudoconvex D → Metric.diam D ≤ R →
          ZeroExtensionEstimate D q s b C →
            IsCompactOp (dbarNeumannOp D q) ∧
            (∀ j : ℕ, 1 ≤ j →
              eigenvalueSeq (dbarNeumannOp D q) j ≤
                C' * (j : ℝ) ^ (-s / (n : ℝ)) *
                  (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b)) ∧
            (∀ p : ℝ, (n : ℝ) / s < p → InSchattenClass p (dbarNeumannOp D q)) := by
  obtain ⟨C', hC'_pos, hbound⟩ := thm_13_1_2 n s b C R hs hb_nonneg
  exact ⟨C', hC'_pos, fun q hq D hb hpc hdiam hze =>
    ⟨thm_13_1_1 hq D hb hpc s b C hs hb_nonneg hze,
     hbound q hq D hb hpc hdiam hze,
     thm_13_1_3 hq D hb hpc s b C hs hb_nonneg hze⟩⟩

end CConvexGromov.Paper
