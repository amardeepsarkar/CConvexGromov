import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.Spectral
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Foundations.API.Spectral
import CConvexGromov.Paper.S08.Lem_8_2
import CConvexGromov.Paper.S12.Prop_12_1
import CConvexGromov.Paper.S13.Thm_13_1

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Corollary 13.2: Canonical solutions and top degree

Paper reference: Section 13, Corollary 13.2 (`[cor:canonical-schatten]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov

section Corollary13_2Helpers

open MeasureTheory FourierTransform Filter Set Topology
open scoped ContDiff InnerProductSpace SchwartzMap ENNReal

/-! ### Subsection 1: Linear-algebra rank helpers & compactness from singular-value decay -/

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

/-- Operator-norm limit of compact operators into a complete space is compact. -/
private lemma isCompactOp_of_forall_approx {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂)
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ R : H₁ →L[ℂ] H₂, IsCompactOp R ∧ ‖T - R‖ < ε) :
    IsCompactOp T := by
  unfold IsCompactOp
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨TotallyBounded.closure (Metric.totallyBounded_iff.mpr fun ε hε => ?_),
      isClosed_closure.isComplete⟩
  obtain ⟨R, hR, hTR⟩ := happrox (ε / 2) (half_pos hε)
  obtain ⟨t, ht_fin, ht_cov⟩ :=
    Metric.totallyBounded_iff.mp hR.totallyBounded (ε / 2) (half_pos hε)
  refine ⟨t, ht_fin, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hx_le : ‖x‖ ≤ 1 := (by simpa [Metric.mem_ball, dist_zero_right] using hx : ‖x‖ < 1).le
  have hRx_mem : R x ∈ closure (R '' Metric.ball (0 : H₁) 1) :=
    subset_closure ⟨x, hx, rfl⟩
  obtain ⟨y, hyt, hy_dist⟩ := mem_iUnion₂.mp (ht_cov hRx_mem)
  refine mem_iUnion₂.mpr ⟨y, hyt, Metric.mem_ball.mpr ?_⟩
  have hdist_TR : dist (T x) (R x) < ε / 2 := by
    rw [dist_eq_norm, ← sub_apply]
    calc ‖(T - R) x‖ ≤ ‖T - R‖ * ‖x‖ := (T - R).le_opNorm x
      _ ≤ ‖T - R‖ * 1 := mul_le_mul_of_nonneg_left hx_le (norm_nonneg (T - R))
      _ = ‖T - R‖ := mul_one _
      _ < ε / 2 := hTR
  have hy_lt : dist (R x) y < ε / 2 := Metric.mem_ball.mp hy_dist
  linarith [dist_triangle (T x) (R x) y]

/-- Vanishing approximation numbers imply compactness when the target Hilbert space is complete. -/
private lemma isCompactOp_of_tendsto_singularValueSeq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (T : H₁ →L[ℂ] H₂) (hlim : Tendsto (singularValueSeq T) atTop (𝓝 0)) :
    IsCompactOp T := by
  refine isCompactOp_of_forall_approx T fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
  let k : ℕ := max N 1
  have hk1 : 1 ≤ k := le_max_right N 1
  have hsk_lt : singularValueSeq T k < ε := by
    have hd := hN k (le_max_left N 1)
    rwa [Real.dist_eq, sub_zero, abs_of_nonneg (singularValueSeq_nonneg T k)] at hd
  have hne : {r : ℝ | ∃ R : H₁ →L[ℂ] H₂,
      FiniteDimensional ℂ (LinearMap.range R.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range R.toLinearMap) < k ∧ r = ‖T - R‖}.Nonempty := by
    refine ⟨‖T‖, 0, ?_, ?_, by simp⟩
    · change FiniteDimensional ℂ (LinearMap.range (0 : H₁ →ₗ[ℂ] H₂))
      rw [LinearMap.range_zero]
      infer_instance
    · change Module.finrank ℂ (LinearMap.range (0 : H₁ →ₗ[ℂ] H₂)) < k
      rw [LinearMap.range_zero, finrank_bot]
      omega
  obtain ⟨r, ⟨R, hfin, _, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hne hsk_lt
  exact ⟨R, IsCompactOp.of_finiteDimensional_range R hfin, hr_lt⟩

/-- Any power-logarithmic bound `s_k(T) ≤ C k^{-α} (log(e + k))^β` (`α > 0`, `β ≥ 0`) implies
`s_k(T) → 0`, hence `IsCompactOp T` into a complete Hilbert space. -/
private lemma isCompactOp_of_singularValue_bound {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {T : H₁ →L[ℂ] H₂} {C α β : ℝ} (hC : 0 ≤ C) (hα : 0 < α) (hβ : 0 ≤ β)
    (hbound : ∀ k : ℕ, 1 ≤ k →
      singularValueSeq T k ≤ C * (k : ℝ) ^ (-α) * (Real.log (Real.exp 1 + (k : ℝ))) ^ β) :
    IsCompactOp T := by
  let δ : ℝ := α / (2 * (β + 1))
  have hδ : 0 < δ := div_pos hα (by positivity)
  let M : ℝ := (1 / δ) * (Real.exp 1 + 1) ^ δ
  have hM_pos : 0 < M := mul_pos (div_pos zero_lt_one hδ)
    (Real.rpow_pos_of_pos (by linarith [Real.exp_pos 1]) δ)
  have hdom : ∀ k : ℕ, 1 ≤ k →
      singularValueSeq T k ≤ (C * M ^ β) * (k : ℝ) ^ (-(α / 2)) := by
    intro k hk
    let x : ℝ := (k : ℝ)
    have hx1 : 1 ≤ x := Nat.one_le_cast.mpr hk
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx1
    have hy_pos : 0 < Real.exp 1 + x := by linarith [Real.exp_pos 1]
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 + x) := by
      have h1 : 1 ≤ Real.exp 1 + x := by linarith [Real.one_le_exp zero_le_one]
      exact Real.log_nonneg h1
    have hlog_le : Real.log (Real.exp 1 + x) ≤ M * x ^ δ := by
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
          le_mul_of_one_le_right (Real.exp_pos 1).le hx1
        linarith
      calc Real.log (Real.exp 1 + x)
          ≤ (1 / δ) * (Real.exp 1 + x) ^ δ := h1
        _ ≤ (1 / δ) * ((Real.exp 1 + 1) * x) ^ δ :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hy_pos.le hy_le hδ.le) (by positivity)
        _ = M * x ^ δ := by
            dsimp [M]
            rw [Real.mul_rpow (by linarith [Real.exp_pos 1]) hx_pos.le, mul_assoc]
    have hδβ_le : δ * β ≤ α / 2 := by
      dsimp [δ]
      have hden : 0 < 2 * (β + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_div_iff₀ hden zero_lt_two]
      nlinarith
    have hrpow_log : (Real.log (Real.exp 1 + x)) ^ β ≤ M ^ β * x ^ (α / 2) := by
      calc (Real.log (Real.exp 1 + x)) ^ β
          ≤ (M * x ^ δ) ^ β := Real.rpow_le_rpow hlog_nn hlog_le hβ
        _ = M ^ β * (x ^ δ) ^ β := Real.mul_rpow hM_pos.le (Real.rpow_nonneg hx_pos.le δ)
        _ = M ^ β * x ^ (δ * β) := by rw [← Real.rpow_mul hx_pos.le]
        _ ≤ M ^ β * x ^ (α / 2) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hx1 hδβ_le)
              (Real.rpow_pos_of_pos hM_pos β).le
    calc singularValueSeq T k
        ≤ C * x ^ (-α) * (Real.log (Real.exp 1 + x)) ^ β := hbound k hk
      _ ≤ C * x ^ (-α) * (M ^ β * x ^ (α / 2)) :=
          mul_le_mul_of_nonneg_left hrpow_log
            (mul_nonneg hC (Real.rpow_nonneg hx_pos.le (-α)))
      _ = (C * M ^ β) * (x ^ (-α) * x ^ (α / 2)) := by ring
      _ = (C * M ^ β) * x ^ (-(α / 2)) := by
          rw [← Real.rpow_add hx_pos]
          congr 2
          ring
  refine isCompactOp_of_tendsto_singularValueSeq T (Metric.tendsto_atTop.mpr fun ε hε => ?_)
  let K : ℝ := C * M ^ β + 1
  have hK_pos : 0 < K := by positivity
  let η : ℝ := min (ε / (2 * K)) 1
  have hη_pos : 0 < η := lt_min (div_pos hε (by positivity)) zero_lt_one
  let B : ℝ := η ^ (-(2 / α)) + 1
  refine ⟨Nat.ceil B + 1, fun k hk => ?_⟩
  have hk1 : 1 ≤ k := by omega
  have hB_lt_k : η ^ (-(2 / α)) < (k : ℝ) := by
    have hceil : B ≤ (Nat.ceil B : ℝ) := Nat.le_ceil B
    have hk_ge : (Nat.ceil B : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hk
    dsimp [B] at hceil
    linarith
  have hpow_lt : (k : ℝ) ^ (-(α / 2)) < η := by
    have h1 := Real.rpow_lt_rpow_of_neg (Real.rpow_pos_of_pos hη_pos _) hB_lt_k
      (neg_lt_zero.mpr (half_pos hα))
    rw [← Real.rpow_mul hη_pos.le] at h1
    have hexp : -(2 / α) * -(α / 2) = 1 := by field_simp [hα.ne']
    rwa [hexp, Real.rpow_one] at h1
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (singularValueSeq_nonneg T k)]
  calc singularValueSeq T k
      ≤ (C * M ^ β) * (k : ℝ) ^ (-(α / 2)) := hdom k hk1
    _ ≤ K * (k : ℝ) ^ (-(α / 2)) := by
        gcongr
        dsimp [K]
        linarith
    _ < K * η := mul_lt_mul_of_pos_left hpow_lt hK_pos
    _ ≤ K * (ε / (2 * K)) := mul_le_mul_of_nonneg_left (min_le_left _ _) hK_pos.le
    _ = ε / 2 := by field_simp [hK_pos.ne']
    _ < ε := half_lt_self hε

/-! ### Subsection 2: Part (i) helpers (`S_{q+1}` singular values vs `N_{q+1}` eigenvalues) -/

/-- On a bounded pseudoconvex open set `D ⊂ ℂⁿ` with `q < n`, `‖S_{q+1} g‖² ≤ Re ⟪g, N_{q+1} g⟫`
for every `g : L2Form n (q + 1)`. -/
private lemma canonicalSolOp_norm_sq_le_re_inner_neumann {n q : ℕ} (hq : q < n)
    (D : Set (Cn n)) (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D)
    (g : L2Form n (q + 1)) :
    ‖canonicalSolOp D q g‖ ^ 2 ≤ (⟪g, dbarNeumannOp D q g⟫_ℂ).re := by
  let M : Submodule ℂ (L2Form n (q + 1)) := supportedInSubmodule D (q + 1)
  obtain ⟨w, hwM, hgw⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := M) g
  have hw : SupportedIn D w := hwM
  have hperp : ∀ h : L2Form n (q + 1), SupportedIn D h → ⟪h, g - w⟫_ℂ = 0 :=
    fun h hh => (M.mem_orthogonal (g - w)).mp hgw h hh
  have hS_eq : canonicalSolOp D q g = canonicalSolOp D q w := by
    have h0 := canonicalSolOp_eq_zero_of_ortho D q hperp
    rwa [map_sub, sub_eq_zero] at h0
  have hN_eq : dbarNeumannOp D q g = dbarNeumannOp D q w := by
    have h0 := dbarNeumannOp_eq_zero_of_ortho D q hperp
    rwa [map_sub, sub_eq_zero] at h0
  obtain ⟨hsol, hstar⟩ := (lem_8_2_neumann_canonical D hb hpc q hq).1 w hw
  rcases hsol.1 with ⟨_, ⟨du, hdu⟩, _⟩
  have hqform := Qform_eq hpc.1 hdu hstar
  have hinner := congrArg Complex.re (dbarNeumannOp_inner_self_eq_qform hpc.1 q g)
  simp only [Complex.ofReal_re] at hinner
  rw [hS_eq, hinner, hN_eq, hqform]
  linarith [sq_nonneg ‖du‖]

/-- Abstract Courant–Fischer / approximation-number comparison: if `‖S g‖² ≤ Re ⟪g, N g⟫` on a
complete Hilbert space `H₁`, then `s_k(S) ≤ √(μ_k(N))` for every `k ≥ 1`. -/
private lemma singularValueSeq_le_sqrt_eigenvalueSeq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (S : H₁ →L[ℂ] H₂) (N : H₁ →L[ℂ] H₁)
    (hSN : ∀ g : H₁, ‖S g‖ ^ 2 ≤ (⟪g, N g⟫_ℂ).re) {k : ℕ} (hk : 1 ≤ k) :
    singularValueSeq S k ≤ Real.sqrt (eigenvalueSeq N k) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hne : {r : ℝ | ∃ R : H₁ →L[ℂ] H₁,
      FiniteDimensional ℂ (LinearMap.range R.toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range R.toLinearMap) < k ∧ r = ‖N - R‖}.Nonempty := by
    refine ⟨‖N‖, 0, ?_, ?_, by simp⟩
    · change FiniteDimensional ℂ (LinearMap.range (0 : H₁ →ₗ[ℂ] H₁))
      rw [LinearMap.range_zero]
      infer_instance
    · change Module.finrank ℂ (LinearMap.range (0 : H₁ →ₗ[ℂ] H₁)) < k
      rw [LinearMap.range_zero, finrank_bot]
      omega
  refine le_csInf hne ?_
  rintro _ ⟨R, hfin, hrank, rfl⟩
  have _ := hfin
  let K : Submodule ℂ H₁ := LinearMap.ker R.toLinearMap
  have hK_closed : IsClosed (K : Set H₁) := isClosed_singleton.preimage R.continuous
  have _ : CompleteSpace K := hK_closed.completeSpace_coe
  let P_K : H₁ →L[ℂ] H₁ := K.starProjection
  let P : H₁ →L[ℂ] H₁ := ContinuousLinearMap.id ℂ H₁ - P_K
  let φ : Kᗮ →ₗ[ℂ] LinearMap.range R.toLinearMap :=
    R.toLinearMap.rangeRestrict.comp Kᗮ.subtype
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have hsub_zero : φ (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hR0 : R (x - y).1 = 0 := congrArg Subtype.val hsub_zero
    have hmemK : (x - y).1 ∈ K := hR0
    have horth : ⟪(x - y).1, (x - y).1⟫_ℂ = 0 :=
      (K.mem_orthogonal (x - y).1).mp (x - y).2 (x - y).1 hmemK
    have hzero : (x - y).1 = 0 := inner_self_eq_zero.mp horth
    exact sub_eq_zero.mp (Subtype.ext hzero)
  have hfin_orth : FiniteDimensional ℂ Kᗮ := FiniteDimensional.of_injective φ hφ_inj
  have hrank_orth : Module.finrank ℂ Kᗮ ≤ Module.finrank ℂ (LinearMap.range R.toLinearMap) :=
    LinearMap.finrank_le_finrank_of_injective hφ_inj
  have hrange_P : LinearMap.range P.toLinearMap ≤ Kᗮ := by
    rintro _ ⟨f, rfl⟩
    exact K.sub_starProjection_mem_orthogonal f
  have hfin_P : FiniteDimensional ℂ (LinearMap.range P.toLinearMap) :=
    Submodule.finiteDimensional_of_le hrange_P
  have hrank_P : Module.finrank ℂ (LinearMap.range P.toLinearMap) < k :=
    lt_of_le_of_lt ((submodule_finrank_mono hrange_P).trans hrank_orth) hrank
  have hmap_SP : LinearMap.range (S.comp P).toLinearMap =
      (LinearMap.range P.toLinearMap).map S.toLinearMap :=
    LinearMap.range_comp P.toLinearMap S.toLinearMap
  have hfin_SP : FiniteDimensional ℂ (LinearMap.range (S.comp P).toLinearMap) := by
    rw [hmap_SP]
    infer_instance
  have hrank_SP : Module.finrank ℂ (LinearMap.range (S.comp P).toLinearMap) < k := by
    rw [hmap_SP]
    exact lt_of_le_of_lt (submodule_finrank_map_le _ S.toLinearMap) hrank_P
  have hop_bound : ‖S - S.comp P‖ ≤ Real.sqrt ‖N - R‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun f => ?_
    let g : H₁ := P_K f
    have hg_mem : g ∈ K := K.starProjection_apply_mem f
    have hfg_orth : f - g ∈ Kᗮ := K.sub_starProjection_mem_orthogonal f
    have horth : ⟪g, f - g⟫_ℂ = 0 := (K.mem_orthogonal (f - g)).mp hfg_orth g hg_mem
    have hg_norm_sq : ‖g‖ ^ 2 ≤ ‖f‖ ^ 2 := by
      have hpyth : ‖f‖ ^ 2 = ‖g‖ ^ 2 + ‖f - g‖ ^ 2 := by
        conv_lhs => rw [show f = g + (f - g) from (add_sub_cancel g f).symm]
        rw [norm_add_sq (𝕜 := ℂ) g (f - g), horth]
        simp
      linarith [sq_nonneg ‖f - g‖]
    have hSP_f : (S - S.comp P) f = S g := by
      change S f - S (f - g) = S g
      rw [← map_sub, sub_sub_cancel]
    have hRg : R g = 0 := hg_mem
    have hNR_g : (N - R) g = N g := by
      rw [sub_apply, hRg, sub_zero]
    have hsq : ‖(S - S.comp P) f‖ ^ 2 ≤ (Real.sqrt ‖N - R‖ * ‖f‖) ^ 2 := by
      calc ‖(S - S.comp P) f‖ ^ 2
          = ‖S g‖ ^ 2 := by rw [hSP_f]
        _ ≤ (⟪g, N g⟫_ℂ).re := hSN g
        _ = (⟪g, (N - R) g⟫_ℂ).re := by rw [hNR_g]
        _ ≤ ‖⟪g, (N - R) g⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖g‖ * ‖(N - R) g‖ := norm_inner_le_norm g ((N - R) g)
        _ ≤ ‖g‖ * (‖N - R‖ * ‖g‖) :=
            mul_le_mul_of_nonneg_left ((N - R).le_opNorm g) (norm_nonneg g)
        _ = ‖N - R‖ * ‖g‖ ^ 2 := by ring
        _ ≤ ‖N - R‖ * ‖f‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hg_norm_sq (norm_nonneg (N - R))
        _ = (Real.sqrt ‖N - R‖ * ‖f‖) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (norm_nonneg (N - R))]
    have hnn : 0 ≤ Real.sqrt ‖N - R‖ * ‖f‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg f)
    nlinarith [norm_nonneg ((S - S.comp P) f)]
  have hs_le : singularValueSeq S k ≤ Real.sqrt ‖N - R‖ :=
    (singularValueSeq_le_of_finrank_lt S (S.comp P) hfin_SP hrank_SP).trans hop_bound
  calc (singularValueSeq S k) ^ 2
      ≤ (Real.sqrt ‖N - R‖) ^ 2 :=
        pow_le_pow_left₀ (singularValueSeq_nonneg S k) hs_le 2
    _ = ‖N - R‖ := Real.sq_sqrt (norm_nonneg (N - R))

/-! ### Subsection 3: Fourier translation-difference bound in `H¹(ℂⁿ)` -/

/-- An `L²` function vanishing a.e. outside a closed ball `closedBall z₀ r` is integrable on `ℂⁿ`. -/
private lemma integrable_of_ae_zero_compl_closedBall {n : ℕ} (z₀ : Cn n) (r : ℝ) (f : L2Fn n)
    (hf : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (Metric.closedBall z₀ r)ᶜ] 0) :
    Integrable ((f : L2Fn n) : Cn n → ℂ) volume := by
  let B : Set (Cn n) := Metric.closedBall z₀ r
  have hB_meas : MeasurableSet B := measurableSet_closedBall
  have hB_cpt : IsCompact B := isCompact_closedBall z₀ r
  have hloc : LocallyIntegrable ((f : L2Fn n) : Cn n → ℂ) volume :=
    (Lp.memLp f).locallyIntegrable one_le_two
  have hint_ind : Integrable (B.indicator ((f : L2Fn n) : Cn n → ℂ)) volume :=
    (integrable_indicator_iff hB_meas).mpr ((hloc.locallyIntegrableOn B).integrableOn_isCompact hB_cpt)
  have hout : ∀ᵐ x ∂volume, x ∉ B → ((f : L2Fn n) : Cn n → ℂ) x = 0 :=
    (ae_restrict_iff' hB_meas.compl).mp (hf.mono fun _ hx => hx)
  refine hint_ind.congr ?_
  filter_upwards [hout] with x hx
  by_cases hxB : x ∈ B
  · exact indicator_of_mem hxB _
  · rw [indicator_of_notMem hxB, hx hxB]

/-- For `f ∈ L¹ ∩ L²`, the `L²` Fourier transform `𝓕 f : L2Fn n` agrees a.e. with the classical
pointwise Fourier integral `𝓕 (f : Cn n → ℂ)`. -/
private lemma coeFn_fourier_eq_of_integrable {n : ℕ} (f : L2Fn n)
    (hf : Integrable ((f : L2Fn n) : Cn n → ℂ) volume) :
    ((𝓕 f : L2Fn n) : Cn n → ℂ) =ᵐ[volume] 𝓕 ((f : L2Fn n) : Cn n → ℂ) := by
  have hloc₁ : LocallyIntegrable ((𝓕 f : L2Fn n) : Cn n → ℂ) volume :=
    (Lp.memLp (𝓕 f : L2Fn n)).locallyIntegrable one_le_two
  have hcont₂ : Continuous (𝓕 ((f : L2Fn n) : Cn n → ℂ)) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hf
  refine ae_eq_of_integral_contDiff_smul_eq hloc₁ hcont₂.locallyIntegrable fun χ hχ hχc => ?_
  have hg₁ : HasCompactSupport (Complex.ofRealCLM ∘ χ) := hχc.comp_left rfl
  have hg₂ : ContDiff ℝ (∞ : ℕ∞ω) (Complex.ofRealCLM ∘ χ) := Complex.ofRealCLM.contDiff.comp hχ
  let φ : 𝓢(Cn n, ℂ) := hg₁.toSchwartzMap hg₂
  have hlhs : (∫ ξ, χ ξ • ((𝓕 f : L2Fn n) : Cn n → ℂ) ξ) =
      ((𝓕 f : L2Fn n) : 𝓢'(Cn n, ℂ)) φ := by
    simp [φ, Complex.real_smul]
  have htd : ((𝓕 f : L2Fn n) : 𝓢'(Cn n, ℂ)) φ = (f : 𝓢'(Cn n, ℂ)) (𝓕 φ) := by
    rw [← MeasureTheory.Lp.fourier_toTemperedDistribution_eq f]
    rfl
  have hmid : (f : 𝓢'(Cn n, ℂ)) (𝓕 φ) =
      ∫ x, (𝓕 (φ : Cn n → ℂ) x) • ((f : L2Fn n) : Cn n → ℂ) x := by
    simp [SchwartzMap.fourier_coe]
  have hflip : (innerₗ (Cn n)).flip = innerₗ (Cn n) := by
    ext x y
    exact real_inner_comm x y
  have hfub : (∫ x, (𝓕 (φ : Cn n → ℂ) x) • ((f : L2Fn n) : Cn n → ℂ) x) =
      ∫ ξ, (φ : Cn n → ℂ) ξ • 𝓕 ((f : L2Fn n) : Cn n → ℂ) ξ := by
    have h := VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ (Cn n))
      Real.continuous_fourierChar (innerSL ℝ).continuous₂ (φ.integrable (μ := volume)) hf
    rw [hflip] at h
    exact h
  rw [hlhs, htd, hmid, hfub]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ => ?_)
  simp [φ, Complex.real_smul]

/-- Elementary Lipschitz bound `‖𝐞(t) - 1‖ ≤ 2π |t|` on the unit circle character. -/
private lemma norm_fourierChar_sub_one_le (t : ℝ) :
    ‖(Real.fourierChar t : ℂ) - 1‖ ≤ 2 * Real.pi * |t| := by
  let γ : ℝ → ℂ := fun s => (Real.fourierChar s : ℂ)
  have hγ_eq : ∀ s : ℝ, γ s = Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (s : ℂ) * Complex.I) := by
    intro s
    dsimp [γ]
    rw [Real.fourierChar_apply]
    push_cast
    ring_nf
  have hγ_deriv : ∀ s : ℝ,
      HasDerivAt γ (Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (s : ℂ) * Complex.I) *
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I)) s := by
    intro s
    have heq : γ = fun x : ℝ =>
        Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (x : ℂ) * Complex.I) := funext hγ_eq
    rw [heq]
    have h1 : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) s :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have h2 : HasDerivAt
        (fun x : ℝ => (((2 * Real.pi : ℝ) : ℂ) * (x : ℂ) * Complex.I))
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I) s := by
      simpa [mul_assoc] using (h1.const_mul ((2 * Real.pi : ℝ) : ℂ)).mul_const Complex.I
    exact h2.cexp
  have hγ_norm : ∀ s : ℝ,
      ‖Complex.exp (((2 * Real.pi : ℝ) : ℂ) * (s : ℂ) * Complex.I) *
        (((2 * Real.pi : ℝ) : ℂ) * Complex.I)‖ ≤ 2 * Real.pi := by
    intro s
    rw [← hγ_eq s, norm_mul]
    have h1 : ‖γ s‖ = 1 := by simp [γ]
    rw [h1, one_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun s _ => (hγ_deriv s).hasDerivWithinAt) (fun s _ => hγ_norm s)
    convex_univ (mem_univ (0 : ℝ)) (mem_univ t)
  have hγ0 : γ 0 = 1 := by simp [γ]
  rw [hγ0, sub_zero, Real.norm_eq_abs] at hmvt
  exact hmvt

/-- Plancherel translation-difference bound in `H¹(ℂⁿ)`: for `f ∈ L¹ ∩ L²` and `z : Cn n`,
`∫⁻ x, ‖f(x + z) - f(x)‖ₑ² ≤ 4 π² ‖z‖² · sobolevNormSqFn 1 0 f`. -/
private lemma lintegral_translate_sub_le_sobolevNormSqFn {n : ℕ} (f : L2Fn n)
    (hf_int : Integrable ((f : L2Fn n) : Cn n → ℂ) volume) (z : Cn n) :
    (∫⁻ x : Cn n,
      ‖((f : L2Fn n) : Cn n → ℂ) (x + z) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) ≤
      ENNReal.ofReal (4 * Real.pi ^ 2 * ‖z‖ ^ 2) * sobolevNormSqFn 1 0 f := by
  have hfz_lp : MemLp (fun x : Cn n => ((f : L2Fn n) : Cn n → ℂ) (x + z)) 2 volume :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_add_right volume z)
  let fz : L2Fn n := hfz_lp.toLp (fun x : Cn n => ((f : L2Fn n) : Cn n → ℂ) (x + z))
  have h_lhs_eq : (∫⁻ x : Cn n,
        ‖((f : L2Fn n) : Cn n → ℂ) (x + z) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
      ENNReal.ofReal (‖fz - f‖ ^ 2) := by
    rw [← L2Fn.lintegral_enorm_sq (fz - f)]
    refine lintegral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub fz f, hfz_lp.coeFn_toLp] with x hsub hzx
    rw [hsub, Pi.sub_apply, hzx]
  have h_planch : ENNReal.ofReal (‖fz - f‖ ^ 2) =
      ∫⁻ ξ : Cn n, ‖(((𝓕 fz - 𝓕 f : L2Fn n)) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
    have hmap : (𝓕 (fz - f) : L2Fn n) = 𝓕 fz - 𝓕 f :=
      (Lp.fourierTransformₗᵢ (Cn n) ℂ).map_sub fz f
    rw [← MeasureTheory.Lp.norm_fourier_eq (fz - f), hmap, ← L2Fn.lintegral_enorm_sq (𝓕 fz - 𝓕 f)]
  have hfz_int : Integrable ((fz : L2Fn n) : Cn n → ℂ) volume :=
    (hf_int.comp_add_right z).congr hfz_lp.coeFn_toLp.symm
  have hf_four := coeFn_fourier_eq_of_integrable f hf_int
  have hfz_four := coeFn_fourier_eq_of_integrable fz hfz_int
  have hshift_four : ∀ ξ : Cn n,
      𝓕 ((fz : L2Fn n) : Cn n → ℂ) ξ =
        (Real.fourierChar (@inner ℝ (Cn n) _ z ξ) : ℂ) *
          𝓕 ((f : L2Fn n) : Cn n → ℂ) ξ := by
    intro ξ
    rw [Real.fourier_eq, Real.fourier_eq]
    have hcongr1 : (∫ x : Cn n, Real.fourierChar (-@inner ℝ (Cn n) _ x ξ) •
          ((fz : L2Fn n) : Cn n → ℂ) x) =
        ∫ x : Cn n, Real.fourierChar (-@inner ℝ (Cn n) _ ((x + z) - z) ξ) •
          ((f : L2Fn n) : Cn n → ℂ) (x + z) := by
      refine integral_congr_ae ?_
      filter_upwards [hfz_lp.coeFn_toLp] with x hx
      rw [hx, add_sub_cancel_right]
    rw [hcongr1, integral_add_right_eq_self
      (fun y : Cn n => Real.fourierChar (-@inner ℝ (Cn n) _ (y - z) ξ) •
        ((f : L2Fn n) : Cn n → ℂ) y) z, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    dsimp only
    have hinner : -@inner ℝ (Cn n) _ (y - z) ξ =
        @inner ℝ (Cn n) _ z ξ + (-@inner ℝ (Cn n) _ y ξ) := by
      rw [inner_sub_left]
      ring
    rw [hinner, AddChar.map_add_eq_mul, mul_smul, Circle.smul_def, smul_eq_mul]
  rw [h_lhs_eq, h_planch]
  unfold sobolevNormSqFn
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [Lp.coeFn_sub (𝓕 fz : L2Fn n) (𝓕 f : L2Fn n), hfz_four, hf_four]
    with ξ hsub hfz_ξ hf_ξ
  have hdiff_eq : (((𝓕 fz - 𝓕 f : L2Fn n)) : Cn n → ℂ) ξ =
      ((Real.fourierChar (@inner ℝ (Cn n) _ z ξ) : ℂ) - 1) *
        ((𝓕 f : L2Fn n) : Cn n → ℂ) ξ := by
    rw [hsub, Pi.sub_apply, hfz_ξ, hshift_four ξ, ← hf_ξ, sub_mul, one_mul]
  have hchar_bound : ‖(Real.fourierChar (@inner ℝ (Cn n) _ z ξ) : ℂ) - 1‖ ≤
      2 * Real.pi * (‖z‖ * ‖ξ‖) :=
    (norm_fourierChar_sub_one_le (@inner ℝ (Cn n) _ z ξ)).trans
      (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm z ξ) (by positivity))
  have hsq_bound : ‖(Real.fourierChar (@inner ℝ (Cn n) _ z ξ) : ℂ) - 1‖ ^ 2 ≤
      (4 * Real.pi ^ 2 * ‖z‖ ^ 2) * sobolevWeight 1 0 ξ := by
    have h1 : ‖(Real.fourierChar (@inner ℝ (Cn n) _ z ξ) : ℂ) - 1‖ ^ 2 ≤
        (2 * Real.pi * (‖z‖ * ‖ξ‖)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hchar_bound 2
    have h2 : (2 * Real.pi * (‖z‖ * ‖ξ‖)) ^ 2 = (4 * Real.pi ^ 2 * ‖z‖ ^ 2) * ‖ξ‖ ^ 2 := by ring
    have h3 : ‖ξ‖ ^ 2 ≤ sobolevWeight 1 0 ξ := by
      rw [sobolevWeight_zero_right, Real.rpow_one]
      linarith
    exact (h1.trans_eq h2).trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [hdiff_eq, enorm_mul, mul_pow, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 4 * Real.pi ^ 2 * ‖z‖ ^ 2)]
  gcongr
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  exact ENNReal.ofReal_le_ofReal hsq_bound

/-! ### Subsection 4: Subcube Haar orthogonal projection & top-degree `H¹` residual bound -/

private abbrev CubeIdx (n m : ℕ) : Type := Fin n → Fin m × Fin m

private lemma card_cubeIdx (n m : ℕ) : Fintype.card (CubeIdx n m) = m ^ (2 * n) := by
  simp only [CubeIdx, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  rw [← sq, ← pow_mul]

private def bigCube {n : ℕ} (L : ℝ) : Set (Cn n) :=
  {x : Cn n | ∀ j : Fin n, -L ≤ (x j).re ∧ (x j).re < L ∧ -L ≤ (x j).im ∧ (x j).im < L}

private lemma measurableSet_bigCube {n : ℕ} (L : ℝ) : MeasurableSet (bigCube (n := n) L) := by
  have heq : bigCube (n := n) L =
      ⋂ j : Fin n,
        ((fun x : Cn n => (x j).re) ⁻¹' Ico (-L) L) ∩
        ((fun x : Cn n => (x j).im) ⁻¹' Ico (-L) L) := by
    ext x
    simp [bigCube, mem_Ico, and_assoc]
  rw [heq]
  refine MeasurableSet.iInter fun j => ?_
  have hproj : Continuous (fun x : Cn n => x j) := PiLp.continuous_apply 2 _ j
  have hre : Measurable (fun x : Cn n => (x j).re) :=
    (Complex.continuous_re.comp hproj).measurable
  have him : Measurable (fun x : Cn n => (x j).im) :=
    (Complex.continuous_im.comp hproj).measurable
  exact (hre measurableSet_Ico).inter (him measurableSet_Ico)

private lemma ball_subset_bigCube {n : ℕ} {L : ℝ} :
    Metric.ball (0 : Cn n) L ⊆ bigCube (n := n) L := by
  intro x hx j
  have hx_lt : ‖x‖ < L := by simpa [Metric.mem_ball, dist_zero_right] using hx
  have hxj_lt : ‖x j‖ < L := lt_of_le_of_lt (PiLp.norm_apply_le x j) hx_lt
  have hre_abs : |(x j).re| < L := lt_of_le_of_lt (Complex.abs_re_le_norm (x j)) hxj_lt
  have him_abs : |(x j).im| < L := lt_of_le_of_lt (Complex.abs_im_le_norm (x j)) hxj_lt
  obtain ⟨hre1, hre2⟩ := abs_lt.mp hre_abs
  obtain ⟨him1, him2⟩ := abs_lt.mp him_abs
  exact ⟨hre1.le, hre2, him1.le, him2⟩

private lemma bigCube_subset_closedBall {n : ℕ} {L : ℝ} (hL : 0 < L) :
    bigCube (n := n) L ⊆ Metric.closedBall (0 : Cn n) (Real.sqrt (2 * (n : ℝ)) * L) := by
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (Real.sqrt (2 * (n : ℝ)) * L) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ))]
    have h_each : ∀ j : Fin n, ‖x j‖ ^ 2 ≤ 2 * L ^ 2 := by
      intro j
      obtain ⟨h1, h2, h3, h4⟩ := hx j
      have hre : (x j).re ^ 2 ≤ L ^ 2 := by nlinarith
      have him : (x j).im ^ 2 ≤ L ^ 2 := by nlinarith
      have hc : ‖x j‖ ^ 2 = (x j).re ^ 2 + (x j).im ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        ring
      linarith
    calc (∑ j : Fin n, ‖x j‖ ^ 2)
        ≤ ∑ _j : Fin n, (2 * L ^ 2) := Finset.sum_le_sum fun j _ => h_each j
      _ = 2 * (n : ℝ) * L ^ 2 := by simp [mul_assoc]; ring
  have hnn : 0 ≤ Real.sqrt (2 * (n : ℝ)) * L := by positivity
  nlinarith [norm_nonneg x]

private lemma volume_bigCube_pos_and_lt_top {n : ℕ} {L : ℝ} (hL : 0 < L) :
    0 < volume (bigCube (n := n) L) ∧ volume (bigCube (n := n) L) < ⊤ := by
  refine ⟨?_, ?_⟩
  · have hball_pos : 0 < volume (Metric.ball (0 : Cn n) L) :=
      Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr hL)
    exact lt_of_lt_of_le hball_pos (measure_mono ball_subset_bigCube)
  · exact lt_of_le_of_lt (measure_mono (bigCube_subset_closedBall hL)) measure_closedBall_lt_top

private noncomputable def subcube {n : ℕ} (L : ℝ) (m : ℕ) (α : CubeIdx n m) : Set (Cn n) :=
  let h : ℝ := 2 * L / (m : ℝ)
  {x : Cn n | ∀ j : Fin n,
    -L + (((α j).1 : ℕ) : ℝ) * h ≤ (x j).re ∧
      (x j).re < -L + ((((α j).1 : ℕ) : ℝ) + 1) * h ∧
    -L + (((α j).2 : ℕ) : ℝ) * h ≤ (x j).im ∧
      (x j).im < -L + ((((α j).2 : ℕ) : ℝ) + 1) * h}

private lemma measurableSet_subcube {n : ℕ} (L : ℝ) (m : ℕ) (α : CubeIdx n m) :
    MeasurableSet (subcube L m α) := by
  let h : ℝ := 2 * L / (m : ℝ)
  have heq : subcube L m α =
      ⋂ j : Fin n,
        ((fun x : Cn n => (x j).re) ⁻¹'
          Ico (-L + (((α j).1 : ℕ) : ℝ) * h) (-L + ((((α j).1 : ℕ) : ℝ) + 1) * h)) ∩
        ((fun x : Cn n => (x j).im) ⁻¹'
          Ico (-L + (((α j).2 : ℕ) : ℝ) * h) (-L + ((((α j).2 : ℕ) : ℝ) + 1) * h)) := by
    ext x
    simp [subcube, h, mem_Ico, and_assoc]
  rw [heq]
  refine MeasurableSet.iInter fun j => ?_
  have hproj : Continuous (fun x : Cn n => x j) := PiLp.continuous_apply 2 _ j
  have hre : Measurable (fun x : Cn n => (x j).re) :=
    (Complex.continuous_re.comp hproj).measurable
  have him : Measurable (fun x : Cn n => (x j).im) :=
    (Complex.continuous_im.comp hproj).measurable
  exact (hre measurableSet_Ico).inter (him measurableSet_Ico)

private lemma subcube_eq_of_mem {n : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    {α β : CubeIdx n m} {x : Cn n} (hxα : x ∈ subcube L m α) (hxβ : x ∈ subcube L m β) :
    α = β := by
  let h : ℝ := 2 * L / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hh_pos : 0 < h := div_pos (by linarith) hm_pos
  funext j
  obtain ⟨ha1, ha2, ha3, ha4⟩ := hxα j
  obtain ⟨hb1, hb2, hb3, hb4⟩ := hxβ j
  change -L + (((α j).1 : ℕ) : ℝ) * h ≤ (x j).re at ha1
  change (x j).re < -L + ((((α j).1 : ℕ) : ℝ) + 1) * h at ha2
  change -L + (((α j).2 : ℕ) : ℝ) * h ≤ (x j).im at ha3
  change (x j).im < -L + ((((α j).2 : ℕ) : ℝ) + 1) * h at ha4
  change -L + (((β j).1 : ℕ) : ℝ) * h ≤ (x j).re at hb1
  change (x j).re < -L + ((((β j).1 : ℕ) : ℝ) + 1) * h at hb2
  change -L + (((β j).2 : ℕ) : ℝ) * h ≤ (x j).im at hb3
  change (x j).im < -L + ((((β j).2 : ℕ) : ℝ) + 1) * h at hb4
  have h1_lt1 : (((α j).1 : ℕ) : ℝ) < (((β j).1 : ℕ) : ℝ) + 1 := by
    have : (((α j).1 : ℕ) : ℝ) * h < ((((β j).1 : ℕ) : ℝ) + 1) * h := by linarith
    exact lt_of_mul_lt_mul_right this hh_pos.le
  have h1_lt2 : (((β j).1 : ℕ) : ℝ) < (((α j).1 : ℕ) : ℝ) + 1 := by
    have : (((β j).1 : ℕ) : ℝ) * h < ((((α j).1 : ℕ) : ℝ) + 1) * h := by linarith
    exact lt_of_mul_lt_mul_right this hh_pos.le
  have hn1 : ((α j).1 : ℕ) < ((β j).1 : ℕ) + 1 := by exact_mod_cast h1_lt1
  have hn2 : ((β j).1 : ℕ) < ((α j).1 : ℕ) + 1 := by exact_mod_cast h1_lt2
  have h2_lt1 : (((α j).2 : ℕ) : ℝ) < (((β j).2 : ℕ) : ℝ) + 1 := by
    have : (((α j).2 : ℕ) : ℝ) * h < ((((β j).2 : ℕ) : ℝ) + 1) * h := by linarith
    exact lt_of_mul_lt_mul_right this hh_pos.le
  have h2_lt2 : (((β j).2 : ℕ) : ℝ) < (((α j).2 : ℕ) : ℝ) + 1 := by
    have : (((β j).2 : ℕ) : ℝ) * h < ((((α j).2 : ℕ) : ℝ) + 1) * h := by linarith
    exact lt_of_mul_lt_mul_right this hh_pos.le
  have hm1 : ((α j).2 : ℕ) < ((β j).2 : ℕ) + 1 := by exact_mod_cast h2_lt1
  have hm2 : ((β j).2 : ℕ) < ((α j).2 : ℕ) + 1 := by exact_mod_cast h2_lt2
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

private lemma iUnion_subcube_eq_bigCube {n : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    (⋃ α : CubeIdx n m, subcube L m α) = bigCube (n := n) L := by
  let h : ℝ := 2 * L / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hh_pos : 0 < h := div_pos (by linarith) hm_pos
  have hmh : (m : ℝ) * h = 2 * L := mul_div_cancel₀ (2 * L) hm_pos.ne'
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨α, hxα⟩ j
    obtain ⟨h1, h2, h3, h4⟩ := hxα j
    change -L + (((α j).1 : ℕ) : ℝ) * h ≤ (x j).re at h1
    change (x j).re < -L + ((((α j).1 : ℕ) : ℝ) + 1) * h at h2
    change -L + (((α j).2 : ℕ) : ℝ) * h ≤ (x j).im at h3
    change (x j).im < -L + ((((α j).2 : ℕ) : ℝ) + 1) * h at h4
    have hk1_le : (((α j).1 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
      have : ((α j).1 : ℕ) + 1 ≤ m := (α j).1.isLt
      exact_mod_cast this
    have hk2_le : (((α j).2 : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
      have : ((α j).2 : ℕ) + 1 ≤ m := (α j).2.isLt
      exact_mod_cast this
    have hr1 : 0 ≤ (((α j).1 : ℕ) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
    have hr2 : ((((α j).1 : ℕ) : ℝ) + 1) * h ≤ 2 * L :=
      (mul_le_mul_of_nonneg_right hk1_le hh_pos.le).trans_eq hmh
    have hi1 : 0 ≤ (((α j).2 : ℕ) : ℝ) * h := mul_nonneg (Nat.cast_nonneg _) hh_pos.le
    have hi2 : ((((α j).2 : ℕ) : ℝ) + 1) * h ≤ 2 * L :=
      (mul_le_mul_of_nonneg_right hk2_le hh_pos.le).trans_eq hmh
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro hx
    let α : CubeIdx n m := fun j =>
      let tre : ℝ := ((x j).re + L) / h
      let tim : ℝ := ((x j).im + L) / h
      have htre_nn : 0 ≤ tre := div_nonneg (by linarith [(hx j).1]) hh_pos.le
      have htre_lt : tre < (m : ℝ) := by
        dsimp only [tre]
        rw [div_lt_iff₀ hh_pos]
        linarith [(hx j).2.1, hmh]
      have htim_nn : 0 ≤ tim := div_nonneg (by linarith [(hx j).2.2.1]) hh_pos.le
      have htim_lt : tim < (m : ℝ) := by
        dsimp only [tim]
        rw [div_lt_iff₀ hh_pos]
        linarith [(hx j).2.2.2, hmh]
      (⟨Nat.floor tre, (Nat.floor_lt htre_nn).mpr htre_lt⟩,
       ⟨Nat.floor tim, (Nat.floor_lt htim_nn).mpr htim_lt⟩)
    refine ⟨α, fun j => ?_⟩
    let tre : ℝ := ((x j).re + L) / h
    let tim : ℝ := ((x j).im + L) / h
    have htre_nn : 0 ≤ tre := div_nonneg (by linarith [(hx j).1]) hh_pos.le
    have htim_nn : 0 ≤ tim := div_nonneg (by linarith [(hx j).2.2.1]) hh_pos.le
    have hfl_re1 : (Nat.floor tre : ℝ) * h ≤ (x j).re + L :=
      (le_div_iff₀ hh_pos).mp (Nat.floor_le htre_nn)
    have hfl_re2 : (x j).re + L < ((Nat.floor tre : ℝ) + 1) * h :=
      (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one tre)
    have hfl_im1 : (Nat.floor tim : ℝ) * h ≤ (x j).im + L :=
      (le_div_iff₀ hh_pos).mp (Nat.floor_le htim_nn)
    have hfl_im2 : (x j).im + L < ((Nat.floor tim : ℝ) + 1) * h :=
      (div_lt_iff₀ hh_pos).mp (Nat.lt_floor_add_one tim)
    change -L + (Nat.floor tre : ℝ) * h ≤ (x j).re ∧
      (x j).re < -L + ((Nat.floor tre : ℝ) + 1) * h ∧
      -L + (Nat.floor tim : ℝ) * h ≤ (x j).im ∧
      (x j).im < -L + ((Nat.floor tim : ℝ) + 1) * h
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

private lemma norm_sub_lt_of_mem_subcube {n : ℕ} (hn : 1 ≤ n) {L : ℝ} (hL : 0 < L)
    {m : ℕ} (hm : 1 ≤ m) {α : CubeIdx n m} {x y : Cn n}
    (hx : x ∈ subcube L m α) (hy : y ∈ subcube L m α) :
    y - x ∈ Metric.ball (0 : Cn n) (Real.sqrt (2 * (n : ℝ)) * (2 * L / (m : ℝ))) := by
  let h : ℝ := 2 * L / (m : ℝ)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hh_pos : 0 < h := div_pos (by linarith) hm_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  rw [Metric.mem_ball, dist_zero_right]
  have hsq : ‖y - x‖ ^ 2 < (Real.sqrt (2 * (n : ℝ)) * h) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ))]
    have h_each : ∀ j : Fin n, ‖(y - x) j‖ ^ 2 < 2 * h ^ 2 := by
      intro j
      obtain ⟨hx1, hx2, hx3, hx4⟩ := hx j
      obtain ⟨hy1, hy2, hy3, hy4⟩ := hy j
      change -L + (((α j).1 : ℕ) : ℝ) * h ≤ (x j).re at hx1
      change (x j).re < -L + ((((α j).1 : ℕ) : ℝ) + 1) * h at hx2
      change -L + (((α j).2 : ℕ) : ℝ) * h ≤ (x j).im at hx3
      change (x j).im < -L + ((((α j).2 : ℕ) : ℝ) + 1) * h at hx4
      change -L + (((α j).1 : ℕ) : ℝ) * h ≤ (y j).re at hy1
      change (y j).re < -L + ((((α j).1 : ℕ) : ℝ) + 1) * h at hy2
      change -L + (((α j).2 : ℕ) : ℝ) * h ≤ (y j).im at hy3
      change (y j).im < -L + ((((α j).2 : ℕ) : ℝ) + 1) * h at hy4
      have hre_abs : |(y j).re - (x j).re| < h := abs_lt.mpr ⟨by linarith, by linarith⟩
      have him_abs : |(y j).im - (x j).im| < h := abs_lt.mpr ⟨by linarith, by linarith⟩
      have hre_sq : ((y j).re - (x j).re) ^ 2 < h ^ 2 := by
        rw [← sq_abs]
        exact pow_lt_pow_left₀ hre_abs (abs_nonneg _) two_ne_zero
      have him_sq : ((y j).im - (x j).im) ^ 2 < h ^ 2 := by
        rw [← sq_abs]
        exact pow_lt_pow_left₀ him_abs (abs_nonneg _) two_ne_zero
      have hc : ‖(y - x) j‖ ^ 2 = ((y j).re - (x j).re) ^ 2 + ((y j).im - (x j).im) ^ 2 := by
        have hsub_j : (y - x) j = y j - x j := rfl
        rw [hsub_j, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
        ring
      linarith
    have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    calc (∑ j : Fin n, ‖(y - x) j‖ ^ 2)
        < ∑ _j : Fin n, (2 * h ^ 2) := Finset.sum_lt_sum_of_nonempty hne fun j _ => h_each j
      _ = 2 * (n : ℝ) * h ^ 2 := by simp [mul_assoc]; ring
  have hnn : 0 ≤ Real.sqrt (2 * (n : ℝ)) * h := by positivity
  nlinarith [norm_nonneg (y - x)]

private lemma volume_subcube_eq {n : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    (α : CubeIdx n m) :
    volume (subcube L m α) =
      ENNReal.ofReal ((volume (bigCube (n := n) L)).toReal / (m : ℝ) ^ (2 * n)) := by
  let h : ℝ := 2 * L / (m : ℝ)
  let α₀ : CubeIdx n m := fun _ => (⟨0, hm⟩, ⟨0, hm⟩)
  have hvol_eq_zero : ∀ β : CubeIdx n m, volume (subcube L m β) = volume (subcube L m α₀) := by
    intro β
    let shift : Cn n := WithLp.toLp 2 fun j : Fin n =>
      (((((β j).1 : ℕ) : ℝ) * h : ℝ) : ℂ) + (((((β j).2 : ℕ) : ℝ) * h : ℝ) : ℂ) * Complex.I
    have hpre : (fun x : Cn n => x + (-shift)) ⁻¹' subcube L m α₀ = subcube L m β := by
      ext x
      simp only [mem_preimage, subcube, α₀, Nat.cast_zero, zero_mul, add_zero, zero_add, one_mul]
      refine forall_congr' fun j => ?_
      have hre : ((x + (-shift)) j).re = (x j).re - (((β j).1 : ℕ) : ℝ) * h := by
        change (x j + -(shift j)).re = _
        simp [shift]
        ring
      have him : ((x + (-shift)) j).im = (x j).im - (((β j).2 : ℕ) : ℝ) * h := by
        change (x j + -(shift j)).im = _
        simp [shift]
        ring
      rw [hre, him]
      change (-L ≤ (x j).re - (((β j).1 : ℕ) : ℝ) * h ∧
          (x j).re - (((β j).1 : ℕ) : ℝ) * h < -L + h ∧
          -L ≤ (x j).im - (((β j).2 : ℕ) : ℝ) * h ∧
          (x j).im - (((β j).2 : ℕ) : ℝ) * h < -L + h) ↔
        (-L + (((β j).1 : ℕ) : ℝ) * h ≤ (x j).re ∧
          (x j).re < -L + ((((β j).1 : ℕ) : ℝ) + 1) * h ∧
          -L + (((β j).2 : ℕ) : ℝ) * h ≤ (x j).im ∧
          (x j).im < -L + ((((β j).2 : ℕ) : ℝ) + 1) * h)
      constructor <;> intro ⟨h1, h2, h3, h4⟩ <;>
        exact ⟨by linarith, by linarith, by linarith, by linarith⟩
    rw [← hpre]
    exact (measurePreserving_add_right volume (-shift)).measure_preimage
      (measurableSet_subcube L m α₀).nullMeasurableSet
  have hdisj : Set.PairwiseDisjoint
      (↑(Finset.univ : Finset (CubeIdx n m)) : Set (CubeIdx n m)) (subcube L m) := by
    intro β₁ _ β₂ _ hne
    exact Set.disjoint_left.mpr fun x hx₁ hx₂ => hne (subcube_eq_of_mem hL hm hx₁ hx₂)
  have hbig : bigCube (n := n) L = ⋃ β ∈ (Finset.univ : Finset (CubeIdx n m)), subcube L m β := by
    simpa using (iUnion_subcube_eq_bigCube (n := n) hL hm).symm
  have hsum : volume (bigCube (n := n) L) =
      ((m ^ (2 * n) : ℕ) : ℝ≥0∞) * volume (subcube L m α₀) := by
    rw [hbig, measure_biUnion_finset hdisj (fun β _ => measurableSet_subcube L m β)]
    simp_rw [hvol_eq_zero]
    rw [Finset.sum_const, Finset.card_univ, card_cubeIdx, nsmul_eq_mul]
  obtain ⟨hbig_pos, hbig_lt⟩ := volume_bigCube_pos_and_lt_top (n := n) hL
  have hm_pow_pos : 0 < m ^ (2 * n) := Nat.pow_pos hm
  have hm_ne_zero : ((m ^ (2 * n) : ℕ) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hm_pow_pos.ne'
  have hm_ne_top : ((m ^ (2 * n) : ℕ) : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hα₀_lt : volume (subcube L m α₀) < ⊤ := by
    refine lt_of_le_of_lt (measure_mono ?_) hbig_lt
    rw [← iUnion_subcube_eq_bigCube hL hm]
    exact subset_iUnion (subcube L m) α₀
  have htoReal : (volume (subcube L m α₀)).toReal =
      (volume (bigCube (n := n) L)).toReal / (m : ℝ) ^ (2 * n) := by
    have htr := congrArg ENNReal.toReal hsum
    rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, Nat.cast_pow] at htr
    have hm_rpow_pos : (0 : ℝ) < (m : ℝ) ^ (2 * n) := by positivity
    exact eq_div_of_mul_eq hm_rpow_pos.ne' (by linarith)
  rw [hvol_eq_zero α, ← htoReal, ENNReal.ofReal_toReal hα₀_lt.ne]

/-- Normalized `L²` indicator function of `subcube L m α`. -/
private noncomputable def subcubeBasisFn {n : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    (α : CubeIdx n m) : L2Fn n :=
  let Q : Set (Cn n) := subcube L m α
  let V : ℝ := (volume (bigCube (n := n) L)).toReal / (m : ℝ) ^ (2 * n)
  let c : ℂ := (((Real.sqrt V)⁻¹ : ℝ) : ℂ)
  let ψ : Cn n → ℂ := Q.indicator (fun _ => c)
  have hQ_meas : MeasurableSet Q := measurableSet_subcube L m α
  have hQ_lt_top : volume Q < ⊤ := by
    rw [volume_subcube_eq hL hm α]
    exact ENNReal.ofReal_lt_top
  have hψ_meas : AEStronglyMeasurable ψ volume :=
    aestronglyMeasurable_const.indicator hQ_meas
  have hψ_sq_eq : (fun x : Cn n => ‖ψ x‖ ^ 2) = Q.indicator (fun _ => ‖c‖ ^ 2) := by
    ext x
    by_cases hx : x ∈ Q <;> simp [ψ, hx]
  have hψ_sq_int : Integrable (fun x : Cn n => ‖ψ x‖ ^ 2) volume := by
    rw [hψ_sq_eq, integrable_indicator_iff hQ_meas]
    exact integrableOn_const hQ_lt_top.ne
  ((memLp_two_iff_integrable_sq_norm hψ_meas).mpr hψ_sq_int).toLp ψ

private lemma coeFn_subcubeBasisFn {n : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    (α : CubeIdx n m) :
    ((subcubeBasisFn hL hm α : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      (subcube L m α).indicator (fun _ =>
        (((Real.sqrt ((volume (bigCube (n := n) L)).toReal / (m : ℝ) ^ (2 * n)))⁻¹ : ℝ) : ℂ)) := by
  unfold subcubeBasisFn
  exact MemLp.coeFn_toLp _

/-- Normalized `L²` indicator of `subcube L m α` promoted to a `(0, q+1)`-form. -/
private noncomputable def subcubeBasisForm {n q : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    (α : CubeIdx n m) : L2Form n (q + 1) :=
  WithLp.toLp 2 (fun _ => subcubeBasisFn hL hm α)

/-- Finite-rank self-adjoint Haar subcube operator on `L2Form n (q + 1)`. -/
private noncomputable def subcubeProj {n q : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m) :
    L2Form n (q + 1) →L[ℂ] L2Form n (q + 1) :=
  ∑ α : CubeIdx n m,
    (innerSL ℂ (subcubeBasisForm (q := q) hL hm α)).smulRight
      (subcubeBasisForm (q := q) hL hm α)

private lemma subcubeProj_inner_symm {n q : ℕ} {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    (u v : L2Form n (q + 1)) :
    ⟪subcubeProj (n := n) (q := q) hL hm u, v⟫_ℂ =
      ⟪u, subcubeProj (n := n) (q := q) hL hm v⟫_ℂ := by
  simp only [subcubeProj, sum_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply, sum_inner, inner_sum, inner_smul_left, inner_smul_right]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [inner_conj_symm u (subcubeBasisForm (q := q) hL hm α), mul_comm]

private lemma subcubeProj_finiteDimensional_and_finrank {n q : ℕ} {L : ℝ} (hL : 0 < L)
    {m : ℕ} (hm : 1 ≤ m) :
    FiniteDimensional ℂ (LinearMap.range (subcubeProj (n := n) (q := q) hL hm).toLinearMap) ∧
      Module.finrank ℂ (LinearMap.range (subcubeProj (n := n) (q := q) hL hm).toLinearMap) ≤
        m ^ (2 * n) := by
  let Φ : (CubeIdx n m → ℂ) →ₗ[ℂ] L2Form n (q + 1) :=
    { toFun := fun c => ∑ α : CubeIdx n m, c α • subcubeBasisForm (q := q) hL hm α
      map_add' := fun c₁ c₂ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by simp [mul_smul, Finset.smul_sum] }
  have hsub : LinearMap.range (subcubeProj (n := n) (q := q) hL hm).toLinearMap ≤
      LinearMap.range Φ := by
    rintro _ ⟨u, rfl⟩
    refine ⟨fun α => ⟪subcubeBasisForm (q := q) hL hm α, u⟫_ℂ, ?_⟩
    simp [Φ, subcubeProj]
  have hmap_top : LinearMap.range Φ = (⊤ : Submodule ℂ (CubeIdx n m → ℂ)).map Φ :=
    (Submodule.map_top Φ).symm
  have hfin_Φ : FiniteDimensional ℂ (LinearMap.range Φ) := by
    rw [hmap_top]
    infer_instance
  have hfin : FiniteDimensional ℂ
      (LinearMap.range (subcubeProj (n := n) (q := q) hL hm).toLinearMap) :=
    Submodule.finiteDimensional_of_le hsub
  have hrank_dom : Module.finrank ℂ (CubeIdx n m → ℂ) = m ^ (2 * n) := by
    rw [Module.finrank_pi, card_cubeIdx]
  have hrank_Φ : Module.finrank ℂ (LinearMap.range Φ) ≤ m ^ (2 * n) := by
    rw [hmap_top]
    exact (submodule_finrank_map_le ⊤ Φ).trans (by rw [finrank_top, hrank_dom])
  exact ⟨hfin, (submodule_finrank_mono hsub).trans hrank_Φ⟩

private lemma coeFn_finset_sum_l2Fn {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → L2Fn n) :
    (((∑ i ∈ s, F i : L2Fn n) : Cn n → ℂ)) =ᵐ[volume]
      fun x : Cn n => ∑ i ∈ s, ((F i : L2Fn n) : Cn n → ℂ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      filter_upwards [l2Fn_coeFn_zero (n := n)] with x hx
      exact hx
  | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      filter_upwards [Lp.coeFn_add (F a) (∑ i ∈ s, F i), ih] with x hadd hsum
      rw [hadd, Pi.add_apply, hsum]

/-- Top-degree (`q + 1 = n`) `H¹` approximation error of `subcubeProj` on forms supported in
`Metric.ball 0 L`. -/
private lemma subcubeProj_error_le_sobolev {n q : ℕ} (hq : q + 1 = n)
    {L : ℝ} (hL : 0 < L) {m : ℕ} (hm : 1 ≤ m)
    {u : L2Form n (q + 1)} (hu : SupportedIn (Metric.ball (0 : Cn n) L) u) :
    let V_big : ℝ := (volume (bigCube (n := n) L)).toReal
    let V_ball1 : ℝ := (volume (Metric.ball (0 : Cn n) 1)).toReal
    let K_poinc : ℝ :=
      V_big⁻¹ * (32 * Real.pi ^ 2 * (n : ℝ) * L ^ 2 *
        (Real.sqrt (2 * (n : ℝ)) * (2 * L)) ^ (2 * n) * V_ball1)
    ENNReal.ofReal
        (‖(ContinuousLinearMap.id ℂ (L2Form n (q + 1)) -
            subcubeProj (n := n) (q := q) hL hm) u‖ ^ 2) ≤
      ENNReal.ofReal (K_poinc / (m : ℝ) ^ 2) * sobolevNormSq 1 0 u := by
  intro V_big V_ball1 K_poinc
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  obtain ⟨hbig_pos, hbig_lt⟩ := volume_bigCube_pos_and_lt_top (n := n) hL
  have hV_big_pos : 0 < V_big := ENNReal.toReal_pos hbig_pos.ne' hbig_lt.ne
  let V : ℝ := V_big / (m : ℝ) ^ (2 * n)
  have hV_pos : 0 < V := div_pos hV_big_pos (by positivity)
  let topIdx : MultiIdx n (q + 1) := ⟨Finset.univ, by simp [hq]⟩
  have hJ_eq : ∀ J : MultiIdx n (q + 1), J = topIdx := fun J =>
    Subtype.ext (Finset.eq_univ_of_card J.1 (J.2.trans (hq.trans (Fintype.card_fin n).symm)))
  let f : L2Fn n := u.ofLp topIdx
  have hsob_eq : sobolevNormSq 1 0 u = sobolevNormSqFn 1 0 f := by
    unfold sobolevNormSq
    refine Finset.sum_eq_single topIdx (fun J _ hJne => (hJne (hJ_eq J)).elim) ?_
    intro hnot
    exact (hnot (Finset.mem_univ _)).elim
  let diffForm : L2Form n (q + 1) :=
    (ContinuousLinearMap.id ℂ (L2Form n (q + 1)) - subcubeProj (n := n) (q := q) hL hm) u
  have hnorm_diff : ‖diffForm‖ ^ 2 = ‖diffForm.ofLp topIdx‖ ^ 2 := by
    rw [L2Form.norm_sq_eq_sum]
    refine Finset.sum_eq_single topIdx (fun J _ hJne => (hJne (hJ_eq J)).elim) ?_
    intro hnot
    exact (hnot (Finset.mem_univ _)).elim
  let g : Cn n → ℂ := (Lp.aestronglyMeasurable f).mk f
  have hfg : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume] g := (Lp.aestronglyMeasurable f).ae_eq_mk
  have hg_meas : Measurable g := (Lp.aestronglyMeasurable f).stronglyMeasurable_mk.measurable
  -- Inner product `<e_α, u> = (√V)⁻¹ ∫_{Q_α} g`
  have hinner_α : ∀ α : CubeIdx n m,
      ⟪subcubeBasisForm (q := q) hL hm α, u⟫_ℂ =
        (((Real.sqrt V)⁻¹ : ℝ) : ℂ) * ∫ y in subcube L m α, g y := by
    intro α
    rw [PiLp.inner_apply, Finset.sum_eq_single topIdx]
    · change ⟪subcubeBasisFn hL hm α, f⟫_ℂ = _
      rw [L2.inner_def, ← integral_const_mul, ← integral_indicator (measurableSet_subcube L m α)]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_subcubeBasisFn hL hm α, hfg] with y hy hfy
      rw [hy, hfy]
      by_cases hyQ : y ∈ subcube L m α
      · simp [hyQ, V, V_big, RCLike.inner_apply, mul_comm]
      · simp [hyQ]
    · intro J _ hJne
      exact (hJne (hJ_eq J)).elim
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  -- Pointwise representative `p_g` of `(subcubeProj (n := n) (q := q) hL hm u).ofLp topIdx`
  let p_g : Cn n → ℂ := fun x =>
    ∑ α : CubeIdx n m,
      (subcube L m α).indicator (fun _ => ((V⁻¹ : ℝ) : ℂ) * ∫ y in subcube L m α, g y) x
  have hdiff_ae : (((diffForm.ofLp topIdx : L2Fn n) : Cn n → ℂ)) =ᵐ[volume]
      fun x : Cn n => g x - p_g x := by
    have hproj_ofLp : (subcubeProj (n := n) (q := q) hL hm u).ofLp topIdx =
        ∑ α : CubeIdx n m,
          ⟪subcubeBasisForm (q := q) hL hm α, u⟫_ℂ • subcubeBasisFn hL hm α := by
      simp [subcubeProj, subcubeBasisForm]
    have hdiff_ofLp :
        diffForm.ofLp topIdx = f - (subcubeProj (n := n) (q := q) hL hm u).ofLp topIdx := rfl
    rw [hdiff_ofLp, hproj_ofLp]
    have hall_basis : ∀ᵐ x ∂volume, ∀ α : CubeIdx n m,
        ((subcubeBasisFn hL hm α : L2Fn n) : Cn n → ℂ) x =
          (subcube L m α).indicator (fun _ => (((Real.sqrt V)⁻¹ : ℝ) : ℂ)) x :=
      Filter.eventually_all.mpr fun α => coeFn_subcubeBasisFn hL hm α
    have hall_smul : ∀ᵐ x ∂volume, ∀ α : CubeIdx n m,
        ((⟪subcubeBasisForm (q := q) hL hm α, u⟫_ℂ • subcubeBasisFn hL hm α : L2Fn n) :
          Cn n → ℂ) x =
          ⟪subcubeBasisForm (q := q) hL hm α, u⟫_ℂ *
            ((subcubeBasisFn hL hm α : L2Fn n) : Cn n → ℂ) x :=
      Filter.eventually_all.mpr fun α => Lp.coeFn_smul _ _
    filter_upwards [Lp.coeFn_sub f
        (∑ α : CubeIdx n m, ⟪subcubeBasisForm (q := q) hL hm α, u⟫_ℂ • subcubeBasisFn hL hm α),
      hfg,
      coeFn_finset_sum_l2Fn Finset.univ
        (fun α : CubeIdx n m => ⟪subcubeBasisForm (q := q) hL hm α, u⟫_ℂ • subcubeBasisFn hL hm α),
      hall_smul, hall_basis] with x hsub hfx hsum hsmul hbas
    rw [hsub, Pi.sub_apply, hfx, hsum]
    congr 1
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [hsmul α, hbas α, hinner_α α]
    by_cases hxQ : x ∈ subcube L m α
    · rw [indicator_of_mem hxQ, indicator_of_mem hxQ]
      have hsq : (((Real.sqrt V)⁻¹ : ℝ) : ℂ) * (((Real.sqrt V)⁻¹ : ℝ) : ℂ) =
          ((V⁻¹ : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hV_pos.le]
      linear_combination (∫ y in subcube L m α, g y) * hsq
    · simp [hxQ]
  -- Integrability of `g` on every `subcube L m α` and support of `g` inside `bigCube L`
  have hg_int_cube : ∀ α : CubeIdx n m, IntegrableOn g (subcube L m α) volume := by
    intro α
    let B : Set (Cn n) := Metric.closedBall (0 : Cn n) (Real.sqrt (2 * (n : ℝ)) * L)
    have hQ_sub_B : subcube L m α ⊆ B := by
      refine Subset.trans ?_ (bigCube_subset_closedBall hL)
      rw [← iUnion_subcube_eq_bigCube hL hm]
      exact subset_iUnion (subcube L m) α
    have hf_int_B : IntegrableOn ((f : L2Fn n) : Cn n → ℂ) B volume :=
      (((Lp.memLp f).locallyIntegrable one_le_two).locallyIntegrableOn B).integrableOn_isCompact
        (isCompact_closedBall _ _)
    exact (hf_int_B.mono_set hQ_sub_B).congr_fun_ae (ae_restrict_of_ae hfg)
  have hg_out_big : ∀ᵐ x ∂volume, x ∉ bigCube (n := n) L → g x = 0 := by
    have hu_big : SupportedIn (bigCube (n := n) L) u := hu.mono ball_subset_bigCube
    have hf_out : ∀ᵐ x ∂volume, x ∉ bigCube (n := n) L → ((f : L2Fn n) : Cn n → ℂ) x = 0 :=
      (ae_restrict_iff' (measurableSet_bigCube L).compl).mp ((hu_big topIdx).mono fun _ hx => hx)
    filter_upwards [hf_out, hfg] with x hfx hfgx hx_not
    rw [← hfgx]
    exact hfx hx_not
  -- Pointwise subcube Poincaré/Jensen bound
  let r_h : ℝ := Real.sqrt (2 * (n : ℝ)) * (2 * L / (m : ℝ))
  have hr_h_pos : 0 < r_h := mul_pos (Real.sqrt_pos.mpr (by positivity)) (div_pos (by linarith) hm_pos)
  have hpt_poinc : ∀ᵐ x ∂volume,
      ‖g x - p_g x‖ₑ ^ 2 ≤
        ENNReal.ofReal V⁻¹ *
          ∫⁻ y : Cn n,
            (Metric.ball (0 : Cn n) r_h).indicator (fun _ => (1 : ℝ≥0∞)) (y - x) *
              ‖g x - g y‖ₑ ^ 2 := by
    filter_upwards [hg_out_big] with x hx_out
    by_cases hx_big : x ∈ bigCube (n := n) L
    · obtain ⟨α, hxα⟩ := mem_iUnion.mp ((iUnion_subcube_eq_bigCube hL hm).symm ▸ hx_big)
      let Q : Set (Cn n) := subcube L m α
      have hQ_meas : MeasurableSet Q := measurableSet_subcube L m α
      have hQ_vol : volume Q = ENNReal.ofReal V := volume_subcube_eq hL hm α
      have hQ_lt_top : volume Q < ⊤ := hQ_vol ▸ ENNReal.ofReal_lt_top
      have hQ_toReal : (volume Q).toReal = V := by
        rw [hQ_vol, ENNReal.toReal_ofReal hV_pos.le]
      have hp_eq : p_g x = ((V⁻¹ : ℝ) : ℂ) * ∫ y in Q, g y := by
        dsimp only [p_g]
        rw [Finset.sum_eq_single α]
        · exact indicator_of_mem hxα _
        · intro β _ hβα
          have hxβ : x ∉ subcube L m β := fun h => hβα (subcube_eq_of_mem hL hm h hxα)
          exact indicator_of_notMem hxβ _
        · intro hnot
          exact (hnot (Finset.mem_univ α)).elim
      have hint_const : IntegrableOn (fun _ : Cn n => g x) Q volume :=
        integrableOn_const hQ_lt_top.ne
      have hdiff_int_eq : g x - p_g x = ((V⁻¹ : ℝ) : ℂ) * ∫ y in Q, (g x - g y) := by
        rw [hp_eq, integral_sub hint_const (hg_int_cube α), setIntegral_const, measureReal_def,
          hQ_toReal, Complex.real_smul, mul_sub, ← mul_assoc]
        have hvv : ((V⁻¹ : ℝ) : ℂ) * (V : ℂ) = 1 := by
          exact_mod_cast inv_mul_cancel₀ hV_pos.ne'
        rw [hvv, one_mul]
      set μ_x : ℝ := ‖g x - p_g x‖
      have hμ_nn : 0 ≤ μ_x := norm_nonneg _
      have hVμ_le : V * μ_x ≤ ∫ y in Q, ‖g x - g y‖ := by
        have h1 : μ_x ≤ V⁻¹ * ∫ y in Q, ‖g x - g y‖ := by
          dsimp [μ_x]
          rw [hdiff_int_eq, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (inv_nonneg.mpr hV_pos.le)]
          exact mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
            (inv_nonneg.mpr hV_pos.le)
        have h2 := mul_le_mul_of_nonneg_left h1 hV_pos.le
        rwa [← mul_assoc, mul_inv_cancel₀ hV_pos.ne', one_mul] at h2
      have hnorm_int : IntegrableOn (fun y : Cn n => ‖g x - g y‖) Q volume :=
        (hint_const.sub (hg_int_cube α)).norm
      have hlint_norm : (∫⁻ y in Q, ENNReal.ofReal ‖g x - g y‖) =
          ENNReal.ofReal (∫ y in Q, ‖g x - g y‖) :=
        (ofReal_integral_eq_lintegral_ofReal hnorm_int
          (Filter.Eventually.of_forall fun _ => norm_nonneg _)).symm
      have h_quad_pt : ∀ y : Cn n,
          ENNReal.ofReal (2 * μ_x) * ENNReal.ofReal ‖g x - g y‖ ≤
            ‖g x - g y‖ₑ ^ 2 + ENNReal.ofReal (μ_x ^ 2) := by
        intro y
        have hr : 2 * μ_x * ‖g x - g y‖ ≤ ‖g x - g y‖ ^ 2 + μ_x ^ 2 := by
          nlinarith [sq_nonneg (‖g x - g y‖ - μ_x)]
        have hnorm_sq_eq : ENNReal.ofReal (‖g x - g y‖ ^ 2) = ‖g x - g y‖ₑ ^ 2 := by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        have he := ENNReal.ofReal_le_ofReal hr
        rwa [ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _), hnorm_sq_eq] at he
      have h_meas_sq : AEMeasurable (fun y : Cn n => ‖g x - g y‖ₑ ^ 2) (volume.restrict Q) :=
        (((measurable_const.sub hg_meas).enorm.pow_const 2).aemeasurable).restrict
      have h_quad_int : ENNReal.ofReal (V * μ_x ^ 2) + ENNReal.ofReal (V * μ_x ^ 2) ≤
          (∫⁻ y in Q, ‖g x - g y‖ₑ ^ 2) + ENNReal.ofReal (V * μ_x ^ 2) := by
        calc ENNReal.ofReal (V * μ_x ^ 2) + ENNReal.ofReal (V * μ_x ^ 2)
            = ENNReal.ofReal (2 * μ_x * (V * μ_x)) := by
              rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
              congr 1
              ring
          _ ≤ ENNReal.ofReal (2 * μ_x * ∫ y in Q, ‖g x - g y‖) :=
              ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hVμ_le (by positivity))
          _ = ENNReal.ofReal (2 * μ_x) * ∫⁻ y in Q, ENNReal.ofReal ‖g x - g y‖ := by
              rw [ENNReal.ofReal_mul (by positivity), hlint_norm]
          _ = ∫⁻ y in Q, ENNReal.ofReal (2 * μ_x) * ENNReal.ofReal ‖g x - g y‖ :=
              (lintegral_const_mul _ ((measurable_const.sub hg_meas).norm.ennreal_ofReal)).symm
          _ ≤ ∫⁻ y in Q, (‖g x - g y‖ₑ ^ 2 + ENNReal.ofReal (μ_x ^ 2)) :=
              lintegral_mono h_quad_pt
          _ = (∫⁻ y in Q, ‖g x - g y‖ₑ ^ 2) + ∫⁻ _ in Q, ENNReal.ofReal (μ_x ^ 2) :=
              lintegral_add_left' h_meas_sq _
          _ = (∫⁻ y in Q, ‖g x - g y‖ₑ ^ 2) + ENNReal.ofReal (V * μ_x ^ 2) := by
              congr 1
              rw [setLIntegral_const, hQ_vol, ← ENNReal.ofReal_mul (sq_nonneg μ_x), mul_comm]
      have hVμ2_le : ENNReal.ofReal (V * μ_x ^ 2) ≤ ∫⁻ y in Q, ‖g x - g y‖ₑ ^ 2 :=
        (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_quad_int
      have hQ_to_ball : (∫⁻ y in Q, ‖g x - g y‖ₑ ^ 2) ≤
          ∫⁻ y : Cn n,
            (Metric.ball (0 : Cn n) r_h).indicator (fun _ => (1 : ℝ≥0∞)) (y - x) *
              ‖g x - g y‖ₑ ^ 2 := by
        rw [← lintegral_indicator hQ_meas]
        refine lintegral_mono fun y => ?_
        by_cases hyQ : y ∈ Q
        · have hy_ball : y - x ∈ Metric.ball (0 : Cn n) r_h :=
            norm_sub_lt_of_mem_subcube hn hL hm hxα hyQ
          rw [indicator_of_mem hyQ, indicator_of_mem hy_ball, one_mul]
        · rw [indicator_of_notMem hyQ]
          exact zero_le
      calc ‖g x - p_g x‖ₑ ^ 2
          = ENNReal.ofReal (μ_x ^ 2) := by
            dsimp only [μ_x]
            rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
        _ = ENNReal.ofReal V⁻¹ * ENNReal.ofReal (V * μ_x ^ 2) := by
            rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hV_pos.le), ← mul_assoc,
              inv_mul_cancel₀ hV_pos.ne', one_mul]
        _ ≤ ENNReal.ofReal V⁻¹ * ∫⁻ y in Q, ‖g x - g y‖ₑ ^ 2 := by gcongr
        _ ≤ ENNReal.ofReal V⁻¹ *
              ∫⁻ y : Cn n,
                (Metric.ball (0 : Cn n) r_h).indicator (fun _ => (1 : ℝ≥0∞)) (y - x) *
                  ‖g x - g y‖ₑ ^ 2 := by gcongr
    · have hgx0 : g x = 0 := hx_out hx_big
      have hpg0 : p_g x = 0 := by
        dsimp only [p_g]
        refine Finset.sum_eq_zero fun α _ => indicator_of_notMem ?_ _
        intro hxα
        exact hx_big (iUnion_subcube_eq_bigCube hL hm ▸ mem_iUnion.mpr ⟨α, hxα⟩)
      rw [hgx0, hpg0, sub_zero, enorm_zero, zero_pow two_ne_zero]
      exact zero_le
  -- Integrate over `x`, shift `y = x + z`, swap via Tonelli, and apply Fourier bound
  have hshift_y : ∀ x : Cn n,
      (∫⁻ y : Cn n,
        (Metric.ball (0 : Cn n) r_h).indicator (fun _ => (1 : ℝ≥0∞)) (y - x) *
          ‖g x - g y‖ₑ ^ 2) =
      ∫⁻ z : Cn n,
        (Metric.ball (0 : Cn n) r_h).indicator (fun _ => (1 : ℝ≥0∞)) z *
          ‖g (x + z) - g x‖ₑ ^ 2 := by
    intro x
    rw [← lintegral_add_left_eq_self
      (fun y : Cn n =>
        (Metric.ball (0 : Cn n) r_h).indicator (fun _ => (1 : ℝ≥0∞)) (y - x) *
          ‖g x - g y‖ₑ ^ 2) x]
    refine lintegral_congr fun z => ?_
    rw [add_sub_cancel_left, enorm_sub_rev]
  have h_prod_meas : Measurable
      (Function.uncurry fun x z : Cn n =>
        (Metric.ball (0 : Cn n) r_h).indicator (fun _ => (1 : ℝ≥0∞)) z *
          ‖g (x + z) - g x‖ₑ ^ 2) := by
    have hind : Measurable (fun p : Cn n × Cn n =>
        (Metric.ball (0 : Cn n) r_h).indicator (fun _ => (1 : ℝ≥0∞)) p.2) :=
      (measurable_const.indicator measurableSet_ball).comp measurable_snd
    have hgd : Measurable (fun p : Cn n × Cn n => g (p.1 + p.2) - g p.1) :=
      (hg_meas.comp (measurable_fst.add measurable_snd)).sub (hg_meas.comp measurable_fst)
    exact hind.mul (hgd.enorm.pow_const 2)
  have hf_int : Integrable ((f : L2Fn n) : Cn n → ℂ) volume := by
    have hu_cb : SupportedIn (Metric.closedBall (0 : Cn n) L) u :=
      hu.mono Metric.ball_subset_closedBall
    exact integrable_of_ae_zero_compl_closedBall 0 L f (hu_cb topIdx)
  have hg_to_f : ∀ z : Cn n,
      (∫⁻ x : Cn n, ‖g (x + z) - g x‖ₑ ^ 2) =
        ∫⁻ x : Cn n, ‖((f : L2Fn n) : Cn n → ℂ) (x + z) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
    intro z
    refine lintegral_congr_ae ?_
    have hshift : (fun x : Cn n => ((f : L2Fn n) : Cn n → ℂ) (x + z)) =ᵐ[volume]
        fun x : Cn n => g (x + z) :=
      (measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq_comp hfg
    filter_upwards [hshift, hfg] with x hxz hx
    rw [hxz, hx]
  have hball_vol : volume (Metric.ball (0 : Cn n) r_h) =
      ENNReal.ofReal (r_h ^ (2 * n) * V_ball1) := by
    rw [Measure.addHaar_ball_of_pos volume (0 : Cn n) hr_h_pos, finrank_real_cn n]
    have hb1_lt : volume (Metric.ball (0 : Cn n) 1) < ⊤ := measure_ball_lt_top
    rw [← ENNReal.ofReal_toReal hb1_lt.ne, ← ENNReal.ofReal_mul (pow_nonneg hr_h_pos.le _)]
  have h_lhs_lint : ENNReal.ofReal (‖diffForm‖ ^ 2) = ∫⁻ x : Cn n, ‖g x - p_g x‖ₑ ^ 2 := by
    rw [hnorm_diff, ← L2Fn.lintegral_enorm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [hdiff_ae] with x hx
    rw [hx]
  rw [h_lhs_lint, hsob_eq]
  calc (∫⁻ x : Cn n, ‖g x - p_g x‖ₑ ^ 2)
      ≤ ∫⁻ x : Cn n, ENNReal.ofReal V⁻¹ *
          ∫⁻ y : Cn n,
            (Metric.ball (0 : Cn n) r_h).indicator (fun _ => (1 : ℝ≥0∞)) (y - x) *
              ‖g x - g y‖ₑ ^ 2 := lintegral_mono_ae hpt_poinc
    _ = ENNReal.ofReal V⁻¹ *
          ∫⁻ x : Cn n, ∫⁻ z : Cn n,
            (Metric.ball (0 : Cn n) r_h).indicator (fun _ => (1 : ℝ≥0∞)) z *
              ‖g (x + z) - g x‖ₑ ^ 2 := by
          simp_rw [hshift_y]
          exact lintegral_const_mul _ h_prod_meas.lintegral_prod_right'
    _ = ENNReal.ofReal V⁻¹ *
          ∫⁻ z : Cn n,
            (Metric.ball (0 : Cn n) r_h).indicator (fun _ => (1 : ℝ≥0∞)) z *
              ∫⁻ x : Cn n, ‖((f : L2Fn n) : Cn n → ℂ) (x + z) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
          rw [lintegral_lintegral_swap h_prod_meas.aemeasurable]
          congr 1
          refine lintegral_congr fun z => ?_
          have hm_z : Measurable (fun x : Cn n => ‖g (x + z) - g x‖ₑ ^ 2) :=
            ((hg_meas.comp (measurable_id.add_const z)).sub hg_meas).enorm.pow_const 2
          rw [lintegral_const_mul _ hm_z, hg_to_f z]
    _ ≤ ENNReal.ofReal V⁻¹ *
          ∫⁻ z : Cn n,
            (Metric.ball (0 : Cn n) r_h).indicator
              (fun _ => ENNReal.ofReal (4 * Real.pi ^ 2 * r_h ^ 2) * sobolevNormSqFn 1 0 f) z := by
          gcongr with z
          by_cases hz : z ∈ Metric.ball (0 : Cn n) r_h
          · have hz_norm : ‖z‖ ≤ r_h :=
              (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < r_h).le
            have hz_sq : ‖z‖ ^ 2 ≤ r_h ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hz_norm 2
            rw [indicator_of_mem hz, indicator_of_mem hz, one_mul]
            refine (lintegral_translate_sub_le_sobolevNormSqFn f hf_int z).trans ?_
            gcongr
          · simp [hz]
    _ = ENNReal.ofReal V⁻¹ *
          ((ENNReal.ofReal (4 * Real.pi ^ 2 * r_h ^ 2) * sobolevNormSqFn 1 0 f) *
            volume (Metric.ball (0 : Cn n) r_h)) := by
          rw [lintegral_indicator measurableSet_ball, setLIntegral_const]
    _ = (ENNReal.ofReal V⁻¹ * ENNReal.ofReal (4 * Real.pi ^ 2 * r_h ^ 2) *
          volume (Metric.ball (0 : Cn n) r_h)) * sobolevNormSqFn 1 0 f := by ring
    _ = ENNReal.ofReal (K_poinc / (m : ℝ) ^ 2) * sobolevNormSqFn 1 0 f := by
          congr 1
          have hV_ball1_nn : 0 ≤ V_ball1 := ENNReal.toReal_nonneg
          rw [hball_vol, ← ENNReal.ofReal_mul (inv_nonneg.mpr hV_pos.le),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [V, r_h, K_poinc]
          have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
          have hm2n_ne : (m : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero (2 * n) hm_ne
          have hV_big_ne : V_big ≠ 0 := hV_big_pos.ne'
          rw [← mul_div_assoc (Real.sqrt (2 * (n : ℝ))) (2 * L) (m : ℝ),
            div_pow (Real.sqrt (2 * (n : ℝ)) * (2 * L)) (m : ℝ) (2 * n),
            div_pow (Real.sqrt (2 * (n : ℝ)) * (2 * L)) (m : ℝ) 2,
            mul_pow (Real.sqrt (2 * (n : ℝ))) (2 * L) 2,
            Real.sq_sqrt (by positivity : 0 ≤ 2 * (n : ℝ))]
          field_simp [hm_ne, hm2n_ne, hV_big_ne]
          ring

/-! ### Subsection 5: Double-sided residual approximation & eigenvalue bound in top degree -/

/-- Double-sided finite-rank residual approximation for `dbarNeumannOp D q` in top degree
`q + 1 = n`: there exists `C₂ > 0` such that for every `m ≥ 1`, some operator `R_m` of rank at most
`2 * m ^ (2 * n)` satisfies `‖dbarNeumannOp D q - R_m‖ ≤ C₂ / m²`. -/
private lemma topDegree_eigenvalue_approx {n q : ℕ} (hq : q + 1 = n)
    (D : Set (Cn n)) (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D) :
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ m : ℕ, 1 ≤ m →
      ∃ R_m : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1),
        FiniteDimensional ℂ (LinearMap.range R_m.toLinearMap) ∧
        Module.finrank ℂ (LinearMap.range R_m.toLinearMap) ≤ 2 * m ^ (2 * n) ∧
        ‖dbarNeumannOp D q - R_m‖ ≤ C₂ / (m : ℝ) ^ 2 := by
  have hq_lt : q < n := by omega
  obtain ⟨R₀, hR₀⟩ := hb.subset_ball (0 : Cn n)
  let L : ℝ := max R₀ 1
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right R₀ 1)
  have hD_sub : D ⊆ Metric.ball (0 : Cn n) L :=
    hR₀.trans (Metric.ball_subset_ball (le_max_left R₀ 1))
  obtain ⟨C₁, hC₁_pos, hprop12⟩ := prop_12_1 hq (Metric.diam D)
  obtain ⟨hbig_pos, hbig_lt⟩ := volume_bigCube_pos_and_lt_top (n := n) hL_pos
  have hV_big_pos : 0 < (volume (bigCube (n := n) L)).toReal :=
    ENNReal.toReal_pos hbig_pos.ne' hbig_lt.ne
  let V_ball1 : ℝ := (volume (Metric.ball (0 : Cn n) 1)).toReal
  have hV_ball1_pos : 0 < V_ball1 :=
    ENNReal.toReal_pos
      (Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)).ne'
      measure_ball_lt_top.ne
  let K_poinc : ℝ :=
    (volume (bigCube (n := n) L)).toReal⁻¹ *
      (32 * Real.pi ^ 2 * (n : ℝ) * L ^ 2 *
        (Real.sqrt (2 * (n : ℝ)) * (2 * L)) ^ (2 * n) * V_ball1)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  have hK_poinc_pos : 0 < K_poinc := by positivity
  let C₂ : ℝ := K_poinc * C₁
  have hC₂_pos : 0 < C₂ := mul_pos hK_poinc_pos hC₁_pos
  refine ⟨C₂, hC₂_pos, fun m hm => ?_⟩
  let N : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1) := dbarNeumannOp D q
  let P : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1) := subcubeProj (n := n) (q := q) hL_pos hm
  let Q_op : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1) :=
    ContinuousLinearMap.id ℂ (L2Form n (q + 1)) - P
  let R_m : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1) := P.comp N + Q_op.comp (N.comp P)
  obtain ⟨hfin_P, hrank_P⟩ := subcubeProj_finiteDimensional_and_finrank (n := n) (q := q) hL_pos hm
  have _ : FiniteDimensional ℂ (LinearMap.range P.toLinearMap) := hfin_P
  -- Rank of `R_m` is at most `2 * m ^ (2 * n)`
  have hsub_PN : LinearMap.range (P.comp N).toLinearMap ≤ LinearMap.range P.toLinearMap :=
    LinearMap.range_comp_le_range N.toLinearMap P.toLinearMap
  have hfin_PN : FiniteDimensional ℂ (LinearMap.range (P.comp N).toLinearMap) :=
    Submodule.finiteDimensional_of_le hsub_PN
  have hrank_PN : Module.finrank ℂ (LinearMap.range (P.comp N).toLinearMap) ≤ m ^ (2 * n) :=
    (submodule_finrank_mono hsub_PN).trans hrank_P
  have hmap_QNP : LinearMap.range (Q_op.comp (N.comp P)).toLinearMap =
      ((LinearMap.range P.toLinearMap).map N.toLinearMap).map Q_op.toLinearMap := by
    ext y
    simp only [LinearMap.mem_range, Submodule.mem_map, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.comp_apply]
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨N (P x), ⟨P x, ⟨x, rfl⟩, rfl⟩, rfl⟩
    · rintro ⟨z, ⟨w, ⟨x, rfl⟩, rfl⟩, rfl⟩
      exact ⟨x, rfl⟩
  have hfin_QNP : FiniteDimensional ℂ (LinearMap.range (Q_op.comp (N.comp P)).toLinearMap) := by
    rw [hmap_QNP]
    infer_instance
  have hrank_QNP :
      Module.finrank ℂ (LinearMap.range (Q_op.comp (N.comp P)).toLinearMap) ≤ m ^ (2 * n) := by
    rw [hmap_QNP]
    exact (submodule_finrank_map_le _ Q_op.toLinearMap).trans
      ((submodule_finrank_map_le _ N.toLinearMap).trans hrank_P)
  have hsub_R : LinearMap.range R_m.toLinearMap ≤
      LinearMap.range (P.comp N).toLinearMap ⊔
        LinearMap.range (Q_op.comp (N.comp P)).toLinearMap :=
    LinearMap.range_add_le _ _
  have hfin_R : FiniteDimensional ℂ (LinearMap.range R_m.toLinearMap) :=
    Submodule.finiteDimensional_of_le hsub_R
  have hrank_R : Module.finrank ℂ (LinearMap.range R_m.toLinearMap) ≤ 2 * m ^ (2 * n) := by
    have h1 := submodule_finrank_mono hsub_R
    have h2 := submodule_finrank_sup_le
      (LinearMap.range (P.comp N).toLinearMap)
      (LinearMap.range (Q_op.comp (N.comp P)).toLinearMap)
    omega
  -- Operator norm bound `‖N - R_m‖ ≤ C₂ / m²`
  let B_m : ℝ := C₂ / (m : ℝ) ^ 2
  have hBm_pos : 0 < B_m := div_pos hC₂_pos (by positivity)
  have hNR_eq : N - R_m = Q_op.comp (N.comp Q_op) :=
    ContinuousLinearMap.ext fun f => by
      simp only [R_m, Q_op, sub_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, map_sub]
      abel
  refine ⟨R_m, hfin_R, hrank_R, ?_⟩
  rw [hNR_eq]
  refine ContinuousLinearMap.opNorm_le_bound _ hBm_pos.le fun f => ?_
  let f₁ : L2Form n (q + 1) := Q_op f
  let u : L2Form n (q + 1) := N f₁
  -- Show `InV D u` by projecting `f₁` onto `SupportedIn D`
  let M : Submodule ℂ (L2Form n (q + 1)) := supportedInSubmodule D (q + 1)
  obtain ⟨w, hwM, hfw⟩ := Submodule.HasOrthogonalProjection.exists_orthogonal (K := M) f₁
  have hw : SupportedIn D w := hwM
  have hperp : ∀ g : L2Form n (q + 1), SupportedIn D g → ⟪g, f₁ - w⟫_ℂ = 0 :=
    fun g hg => (M.mem_orthogonal (f₁ - w)).mp hfw g hg
  have hu_eq_Nw : u = N w := by
    have h0 := dbarNeumannOp_eq_zero_of_ortho D q hperp
    rwa [map_sub, sub_eq_zero] at h0
  have hu_inV : InV D u := by
    rw [hu_eq_Nw]
    exact ((lem_8_2_neumann_canonical D hb hpc q hq_lt).1 w hw).1.inV
  rcases hu_inV with ⟨hu_supp, ⟨du, hdu⟩, ⟨dsu, hdsu⟩⟩
  have _ : IsEmpty (MultiIdx n (q + 1 + 1)) := isEmpty_multiIdx_of_lt (by omega)
  have hdu0 : du = 0 := Subsingleton.elim du 0
  have hqform_u : Qform D u = ‖dsu‖ ^ 2 := by
    rw [Qform_eq hpc.1 hdu hdsu, hdu0, norm_zero, sq, zero_mul, zero_add]
  have hsob_u : sobolevNormSq 1 0 u ≤ ENNReal.ofReal (C₁ * Qform D u) := by
    rw [hqform_u]
    exact hprop12 D hpc.1 hb le_rfl u dsu hu_supp hdsu
  have herr_enn : ENNReal.ofReal (‖Q_op u‖ ^ 2) ≤ ENNReal.ofReal (B_m * Qform D u) := by
    have h1 := subcubeProj_error_le_sobolev hq hL_pos hm (hu_supp.mono hD_sub)
    calc ENNReal.ofReal (‖Q_op u‖ ^ 2)
        ≤ ENNReal.ofReal (K_poinc / (m : ℝ) ^ 2) * sobolevNormSq 1 0 u := h1
      _ ≤ ENNReal.ofReal (K_poinc / (m : ℝ) ^ 2) * ENNReal.ofReal (C₁ * Qform D u) := by gcongr
      _ = ENNReal.ofReal (B_m * Qform D u) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          dsimp [B_m, C₂]
          ring
  have herr_real : ‖Q_op u‖ ^ 2 ≤ B_m * Qform D u :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hBm_pos.le (Qform_nonneg D u))).mp herr_enn
  -- Self-adjointness of `Q_op` + Neumann energy identity `Qform D u = Re <f₁, u>`
  have hQ_symm : ⟪Q_op f, u⟫_ℂ = ⟪f, Q_op u⟫_ℂ := by
    dsimp [Q_op]
    rw [sub_apply, ContinuousLinearMap.id_apply, inner_sub_left,
      subcubeProj_inner_symm hL_pos hm f u,
      sub_apply, ContinuousLinearMap.id_apply, inner_sub_right]
  have hqform_le : Qform D u ≤ ‖f‖ * ‖Q_op u‖ := by
    have hinner := congrArg Complex.re (dbarNeumannOp_inner_self_eq_qform hpc.1 q f₁)
    simp only [Complex.ofReal_re] at hinner
    change (⟪Q_op f, u⟫_ℂ).re = Qform D u at hinner
    rw [← hinner, hQ_symm]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm f (Q_op u))
  have hsq_le : ‖Q_op u‖ ^ 2 ≤ (B_m * ‖f‖) * ‖Q_op u‖ := by
    calc ‖Q_op u‖ ^ 2
        ≤ B_m * Qform D u := herr_real
      _ ≤ B_m * (‖f‖ * ‖Q_op u‖) := mul_le_mul_of_nonneg_left hqform_le hBm_pos.le
      _ = (B_m * ‖f‖) * ‖Q_op u‖ := by ring
  change ‖Q_op u‖ ≤ B_m * ‖f‖
  by_cases h0 : ‖Q_op u‖ = 0
  · rw [h0]
    positivity
  · have hpos : 0 < ‖Q_op u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- Converts rank-`2 m^{2n}` approximation of rate `C₂ / m²` into `μ_k(N) ≤ C k^{-1/n}` for all
`k ≥ 1`. -/
private lemma eigenvalue_bound_of_subcube_approx {n : ℕ} (hn : 1 ≤ n)
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : H →L[ℂ] H) {C₂ : ℝ} (hC₂_pos : 0 < C₂)
    (happrox : ∀ m : ℕ, 1 ≤ m →
      ∃ R_m : H →L[ℂ] H,
        FiniteDimensional ℂ (LinearMap.range R_m.toLinearMap) ∧
        Module.finrank ℂ (LinearMap.range R_m.toLinearMap) ≤ 2 * m ^ (2 * n) ∧
        ‖N - R_m‖ ≤ C₂ / (m : ℝ) ^ 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      eigenvalueSeq N k ≤ C * (k : ℝ) ^ (-1 / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have h1n_le1 : 1 / (n : ℝ) ≤ 1 := div_le_one_of_le₀ hn_ge1 hn_pos.le
  let C : ℝ := max (16 * C₂) (2 * (‖N‖ + 1))
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, hC_pos, fun k hk => ?_⟩
  by_cases hk3 : 3 ≤ k
  · let t : ℝ := ((k - 1 : ℕ) : ℝ) / 2
    have ht_ge1 : 1 ≤ t := by
      dsimp [t]
      have : (2 : ℕ) ≤ k - 1 := by omega
      have hr : (2 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast this
      linarith
    let x : ℝ := t ^ (1 / (2 * (n : ℝ)))
    have hx_ge1 : 1 ≤ x := Real.one_le_rpow ht_ge1 (by positivity)
    let m : ℕ := Nat.floor x
    have hm1 : 1 ≤ m := Nat.floor_pos.mpr hx_ge1
    have hm_le_x : (m : ℝ) ≤ x := Nat.floor_le (by positivity)
    have h2m_lt_k : 2 * m ^ (2 * n) < k := by
      have hm_pow : ((m ^ (2 * n) : ℕ) : ℝ) ≤ t := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        calc (m : ℝ) ^ ((2 * n : ℕ) : ℝ)
            ≤ x ^ ((2 * n : ℕ) : ℝ) :=
              Real.rpow_le_rpow (Nat.cast_nonneg m) hm_le_x (Nat.cast_nonneg _)
          _ = t := by
              dsimp [x]
              rw [← Real.rpow_mul (by linarith)]
              have hexp : 1 / (2 * (n : ℝ)) * ((2 * n : ℕ) : ℝ) = 1 := by
                push_cast
                field_simp [hn_pos.ne']
              rw [hexp, Real.rpow_one]
      have h2m_real : ((2 * m ^ (2 * n) : ℕ) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
        dsimp [t] at hm_pow
        push_cast at hm_pow ⊢
        linarith
      have h2m_nat : 2 * m ^ (2 * n) ≤ k - 1 := by exact_mod_cast h2m_real
      omega
    obtain ⟨R_m, hfin, hrank, hnorm⟩ := happrox m hm1
    have hμ_le_m : eigenvalueSeq N k ≤ C₂ / (m : ℝ) ^ 2 :=
      (singularValueSeq_le_of_finrank_lt N R_m hfin (lt_of_le_of_lt hrank h2m_lt_k)).trans hnorm
    -- Lower bound `(k : ℝ) ^ (1 / n) ≤ 16 * m ^ 2`
    have hk_div4_le_t : (k : ℝ) / 4 ≤ t := by
      dsimp [t]
      have hk_ge3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk3
      have hk_sub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
        have hk1_le : 1 ≤ k := by omega
        simpa using Nat.cast_sub hk1_le
      rw [hk_sub]
      linarith
    have hx_le_2m : x ≤ 2 * (m : ℝ) := by
      have hlt : x < (m : ℝ) + 1 := Nat.lt_floor_add_one x
      have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
      linarith
    have hk4_rpow_le : ((k : ℝ) / 4) ^ (1 / (2 * (n : ℝ))) ≤ 2 * (m : ℝ) := by
      refine (Real.rpow_le_rpow (by positivity) hk_div4_le_t (by positivity)).trans hx_le_2m
    have hk4_sq : ((k : ℝ) / 4) ^ (1 / (n : ℝ)) ≤ 4 * (m : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (Real.rpow_nonneg (by positivity) _) hk4_rpow_le 2
      have hl : (((k : ℝ) / 4) ^ (1 / (2 * (n : ℝ)))) ^ 2 = ((k : ℝ) / 4) ^ (1 / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        push_cast
        ring
      have hr : (2 * (m : ℝ)) ^ 2 = 4 * (m : ℝ) ^ 2 := by ring
      rwa [hl, hr] at hsq
    have h4_rpow_le4 : (4 : ℝ) ^ (1 / (n : ℝ)) ≤ 4 := by
      calc (4 : ℝ) ^ (1 / (n : ℝ))
          ≤ (4 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1n_le1
        _ = 4 := Real.rpow_one 4
    have hk_rpow_le : (k : ℝ) ^ (1 / (n : ℝ)) ≤ 16 * (m : ℝ) ^ 2 := by
      have hdiv : ((k : ℝ) / 4) ^ (1 / (n : ℝ)) =
          (k : ℝ) ^ (1 / (n : ℝ)) / (4 : ℝ) ^ (1 / (n : ℝ)) :=
        Real.div_rpow (Nat.cast_nonneg k) (by norm_num) _
      rw [hdiv] at hk4_sq
      have h4_pos : 0 < (4 : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos (by norm_num) _
      have h1 := (div_le_iff₀ h4_pos).mp hk4_sq
      calc (k : ℝ) ^ (1 / (n : ℝ))
          ≤ 4 * (m : ℝ) ^ 2 * (4 : ℝ) ^ (1 / (n : ℝ)) := h1
        _ ≤ 4 * (m : ℝ) ^ 2 * 4 :=
            mul_le_mul_of_nonneg_left h4_rpow_le4 (by positivity)
        _ = 16 * (m : ℝ) ^ 2 := by ring
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hinv_le : 1 / (m : ℝ) ^ 2 ≤ 16 * (k : ℝ) ^ (-1 / (n : ℝ)) := by
      have hk_rpow_pos : 0 < (k : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_pos_of_pos hk_pos _
      have hneg : (k : ℝ) ^ (-1 / (n : ℝ)) = 1 / (k : ℝ) ^ (1 / (n : ℝ)) := by
        rw [neg_div, Real.rpow_neg hk_pos.le, ← one_div]
      rw [hneg, mul_one_div, div_le_div_iff₀ (sq_pos_of_pos hm_pos) hk_rpow_pos]
      linarith
    calc eigenvalueSeq N k
        ≤ C₂ * (1 / (m : ℝ) ^ 2) := by simpa [div_eq_mul_inv] using hμ_le_m
      _ ≤ C₂ * (16 * (k : ℝ) ^ (-1 / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hinv_le hC₂_pos.le
      _ = (16 * C₂) * (k : ℝ) ^ (-1 / (n : ℝ)) := by ring
      _ ≤ C * (k : ℝ) ^ (-1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hk_pos.le _)
  · -- Small indices `k ∈ {1, 2}`
    have hk_le2 : k ≤ 2 := by omega
    have hk_real_le2 : (k : ℝ) ≤ 2 := by exact_mod_cast hk_le2
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hk_rpow_le2 : (k : ℝ) ^ (1 / (n : ℝ)) ≤ 2 := by
      calc (k : ℝ) ^ (1 / (n : ℝ))
          ≤ (2 : ℝ) ^ (1 / (n : ℝ)) := Real.rpow_le_rpow hk_pos.le hk_real_le2 (by positivity)
        _ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) h1n_le1
        _ = 2 := Real.rpow_one 2
    have hhalf_le : (1 / 2 : ℝ) ≤ (k : ℝ) ^ (-1 / (n : ℝ)) := by
      rw [neg_div, Real.rpow_neg hk_pos.le, one_div]
      exact inv_anti₀ (Real.rpow_pos_of_pos hk_pos _) hk_rpow_le2
    calc eigenvalueSeq N k
        ≤ ‖N‖ := eigenvalueSeq_le_norm N k
      _ ≤ (2 * (‖N‖ + 1)) * (1 / 2 : ℝ) := by linarith [norm_nonneg N]
      _ ≤ (2 * (‖N‖ + 1)) * (k : ℝ) ^ (-1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hhalf_le (by positivity)
      _ ≤ C * (k : ℝ) ^ (-1 / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hk_pos.le _)

end Corollary13_2Helpers

/-- [cor:canonical-schatten] **Corollary 13.2, Part (i)** (Singular value and Schatten bounds for
the canonical solution operator `S_{q+1}`). Let `D ⋐ ℂⁿ` be bounded and pseudoconvex, `q < n`,
`0 < s < 1`, and `b ≥ 0`. If `ZeroExtensionEstimate D q s b C₀` holds, then there exists `C > 0`
such that `s_k(S_{q+1}) ≤ C k^{-s/(2n)} [log(e + k)]^b` for every `k ≥ 1`, and `S_{q+1} ∈ 𝔖_p` for
every `p > 2n / s`. -/
theorem cor_13_2_1 {n q : ℕ} (hq : q < n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D)
    (s b C₀ : ℝ) (hs : 0 < s ∧ s < 1) (hb_nonneg : 0 ≤ b)
    (hze : ZeroExtensionEstimate D q s b C₀) :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      singularValueSeq (canonicalSolOp D q) k ≤
        C * (k : ℝ) ^ (-s / (2 * (n : ℝ))) * (Real.log (Real.exp 1 + (k : ℝ))) ^ b) ∧
    (∀ p : ℝ, 2 * (n : ℝ) / s < p → InSchattenClass p (canonicalSolOp D q)) := by
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨C', hC'_pos, hthm⟩ := thm_13_1 n s b C₀ (Metric.diam D) hs hb_nonneg
  have hN_bound : ∀ j : ℕ, 1 ≤ j →
      eigenvalueSeq (dbarNeumannOp D q) j ≤
        C' * (j : ℝ) ^ (-s / (n : ℝ)) * (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) :=
    (hthm q hq D hb hpc le_rfl hze).2.1
  let C : ℝ := Real.sqrt C'
  have hC_pos : 0 < C := Real.sqrt_pos.mpr hC'_pos
  have hS_bound : ∀ k : ℕ, 1 ≤ k →
      singularValueSeq (canonicalSolOp D q) k ≤
        C * (k : ℝ) ^ (-s / (2 * (n : ℝ))) * (Real.log (Real.exp 1 + (k : ℝ))) ^ b := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    have hlog_pos : 0 < Real.log (Real.exp 1 + (k : ℝ)) := by
      calc (0 : ℝ) < 1 := zero_lt_one
        _ = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ < Real.log (Real.exp 1 + (k : ℝ)) :=
          Real.log_lt_log (Real.exp_pos 1) (by linarith)
    let rhs : ℝ := C * (k : ℝ) ^ (-s / (2 * (n : ℝ))) * (Real.log (Real.exp 1 + (k : ℝ))) ^ b
    have hrhs_nn : 0 ≤ rhs := mul_nonneg
      (mul_nonneg hC_pos.le (Real.rpow_nonneg hk_pos.le _))
      (Real.rpow_nonneg hlog_pos.le _)
    have hrhs_sq : rhs ^ 2 =
        C' * (k : ℝ) ^ (-s / (n : ℝ)) * (Real.log (Real.exp 1 + (k : ℝ))) ^ (2 * b) := by
      have hk_sq : ((k : ℝ) ^ (-s / (2 * (n : ℝ)))) ^ 2 = (k : ℝ) ^ (-s / (n : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hk_pos.le]
        congr 1
        push_cast
        ring
      have hlog_sq : ((Real.log (Real.exp 1 + (k : ℝ))) ^ b) ^ 2 =
          (Real.log (Real.exp 1 + (k : ℝ))) ^ (2 * b) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hlog_pos.le]
        congr 1
        push_cast
        ring
      dsimp [rhs, C]
      rw [mul_pow, mul_pow, Real.sq_sqrt hC'_pos.le, hk_sq, hlog_sq]
    calc singularValueSeq (canonicalSolOp D q) k
        ≤ Real.sqrt (eigenvalueSeq (dbarNeumannOp D q) k) :=
          singularValueSeq_le_sqrt_eigenvalueSeq (canonicalSolOp D q) (dbarNeumannOp D q)
            (canonicalSolOp_norm_sq_le_re_inner_neumann hq D hb hpc) hk
      _ ≤ Real.sqrt (rhs ^ 2) := by
          rw [hrhs_sq]
          exact Real.sqrt_le_sqrt (hN_bound k hk)
      _ = rhs := Real.sqrt_sq hrhs_nn
  have hα_pos : 0 < s / (2 * (n : ℝ)) := div_pos hs.1 (by positivity)
  have hS_bound' : ∀ k : ℕ, 1 ≤ k →
      singularValueSeq (canonicalSolOp D q) k ≤
        C * (k : ℝ) ^ (-(s / (2 * (n : ℝ)))) * (Real.log (Real.exp 1 + (k : ℝ))) ^ b := by
    intro k hk
    simpa [neg_div] using hS_bound k hk
  have hcomp : IsCompactOp (canonicalSolOp D q) :=
    isCompactOp_of_singularValue_bound hC_pos.le hα_pos hb_nonneg hS_bound'
  refine ⟨⟨C, hC_pos, hS_bound⟩, fun p hp => ?_⟩
  have hp_gt : 1 / (s / (2 * (n : ℝ))) < p := by
    have hinv : 1 / (s / (2 * (n : ℝ))) = 2 * (n : ℝ) / s := by
      field_simp [hs.1.ne', hn_pos.ne']
    rwa [hinv]
  exact inSchattenClass_of_singularValue_bound hcomp hC_pos.le hα_pos hp_gt hS_bound'

/-- [cor:canonical-schatten] **Corollary 13.2, Part (ii)** (Top-degree eigenvalue and Schatten bounds).
Let `D ⊂ ℂⁿ` be bounded and pseudoconvex, and let `q + 1 = n` (top degree `(0, n)`). Then there
exists `C > 0` such that `μ_k(N_n) ≤ C k^{-1/n}` for every `k ≥ 1`, and `N_n ∈ 𝔖_p` for every
`p > n`. -/
theorem cor_13_2_2 {n q : ℕ} (hq : q + 1 = n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D) :
    (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
      eigenvalueSeq (dbarNeumannOp D q) k ≤ C * (k : ℝ) ^ (-1 / (n : ℝ))) ∧
    (∀ p : ℝ, (n : ℝ) < p → InSchattenClass p (dbarNeumannOp D q)) := by
  have hn : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  obtain ⟨C₂, hC₂_pos, happrox⟩ := topDegree_eigenvalue_approx hq D hb hpc
  obtain ⟨C, hC_pos, hbound⟩ :=
    eigenvalue_bound_of_subcube_approx hn (dbarNeumannOp D q) hC₂_pos happrox
  have hα_pos : 0 < 1 / (n : ℝ) := div_pos zero_lt_one hn_pos
  have hbound' : ∀ k : ℕ, 1 ≤ k →
      singularValueSeq (dbarNeumannOp D q) k ≤ C * (k : ℝ) ^ (-(1 / (n : ℝ))) := by
    intro k hk
    simpa [eigenvalueSeq_eq_singularValueSeq, neg_div] using hbound k hk
  have hcomp : IsCompactOp (dbarNeumannOp D q) :=
    isCompactOp_of_singularValue_bound (β := 0) hC_pos.le hα_pos le_rfl fun k hk => by
      simpa using hbound' k hk
  refine ⟨⟨C, hC_pos, hbound⟩, fun p hp => ?_⟩
  have hp_gt : 1 / (1 / (n : ℝ)) < p := by
    rwa [one_div_one_div]
  exact inSchattenClass_of_singularValue_rpow_bound hcomp hC_pos.le hα_pos hp_gt hbound'

/-- [cor:canonical-schatten] **Corollary 13.2** (Canonical solutions and top degree). Let `D ⊂ ℂⁿ`
be bounded and pseudoconvex.
(i) For every `q < n`, `0 < s < 1`, `b ≥ 0`, and `C₀` such that `ZeroExtensionEstimate D q s b C₀`
holds, the canonical solution operator `canonicalSolOp D q` satisfies
`s_k(S_{q+1}) ≤ C k^{-s/(2n)} [log(e + k)]^b` (`k ≥ 1`) for some `C > 0` and belongs to `𝔖_p` for
every `p > 2n / s`.
(ii) In top degree `q + 1 = n`, `dbarNeumannOp D q` satisfies `μ_k(N_n) ≤ C k^{-1/n}` (`k ≥ 1`) for
some `C > 0` and belongs to `𝔖_p` for every `p > n`. -/
theorem cor_13_2 {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D) :
    (∀ (q : ℕ), q < n → ∀ (s b C₀ : ℝ), 0 < s ∧ s < 1 → 0 ≤ b →
      ZeroExtensionEstimate D q s b C₀ →
        (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
          singularValueSeq (canonicalSolOp D q) k ≤
            C * (k : ℝ) ^ (-s / (2 * (n : ℝ))) * (Real.log (Real.exp 1 + (k : ℝ))) ^ b) ∧
        (∀ p : ℝ, 2 * (n : ℝ) / s < p → InSchattenClass p (canonicalSolOp D q))) ∧
    (∀ (q : ℕ), q + 1 = n →
      (∃ C : ℝ, 0 < C ∧ ∀ k : ℕ, 1 ≤ k →
        eigenvalueSeq (dbarNeumannOp D q) k ≤ C * (k : ℝ) ^ (-1 / (n : ℝ))) ∧
      (∀ p : ℝ, (n : ℝ) < p → InSchattenClass p (dbarNeumannOp D q))) := by
  exact ⟨fun q hq s b C₀ hs hb_nonneg hze => cor_13_2_1 hq D hb hpc s b C₀ hs hb_nonneg hze,
    fun q hq => cor_13_2_2 hq D hb hpc⟩

end CConvexGromov.Paper
