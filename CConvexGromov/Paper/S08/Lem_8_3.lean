import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Paper.S08.Lem_8_1
import CConvexGromov.Paper.S08.Lem_8_2

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 8.3: Full-domain exhaustion correction (`[lem:exhaustion]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov Set Filter
open scoped InnerProductSpace Topology

section ExhaustionHelpers

private lemma restrictForm_zero {n r : ℕ} {U : Set (Cn n)} (hU : MeasurableSet U) :
    restrictForm U hU (0 : L2Form n r) = 0 := by
  ext I : 1
  rw [restrictForm_ofLp, WithLp.ofLp_zero, Pi.zero_apply, MeasureTheory.Lp.ext_iff]
  filter_upwards [coeFn_restrictFn hU (0 : L2Fn n), l2Fn_coeFn_zero] with x hx hz
  rw [hx, hz, Pi.zero_apply]
  by_cases hxU : x ∈ U
  · rw [indicator_of_mem hxU, hz, Pi.zero_apply]
  · rw [indicator_of_notMem hxU]

private lemma isDbarClosed_restrictForm {n r : ℕ} {D U : Set (Cn n)}
    (hsub : U ⊆ D) (hU : MeasurableSet U) {w : L2Form n r} (hw : IsDbarClosed D w) :
    IsDbarClosed U (restrictForm U hU w) := by
  refine ⟨supportedIn_restrictForm hU w, ?_⟩
  have h := hw.2.restrict hsub hU
  rwa [restrictForm_zero hU] at h

private lemma norm_sq_restrictForm_le {n r : ℕ} {U : Set (Cn n)} (hU : MeasurableSet U)
    (w : L2Form n r) :
    ‖restrictForm U hU w‖ ^ 2 ≤ ‖w‖ ^ 2 := by
  set rw := restrictForm U hU w
  have horth : ⟪rw, w - rw⟫_ℂ = 0 := by
    rw [inner_sub_right]
    have h1 : ⟪rw, rw⟫_ℂ = ⟪w, rw⟫_ℂ :=
      inner_restrictForm_of_supportedIn hU w rw (supportedIn_restrictForm hU w)
    have h2 : ⟪rw, w⟫_ℂ = ⟪rw, rw⟫_ℂ := by
      calc ⟪rw, w⟫_ℂ
          = starRingEnd ℂ ⟪w, rw⟫_ℂ := (inner_conj_symm rw w).symm
        _ = starRingEnd ℂ ⟪rw, rw⟫_ℂ := by rw [← h1]
        _ = ⟪rw, rw⟫_ℂ := inner_conj_symm rw rw
    rw [h2, sub_self]
  have hpyth : ‖w‖ ^ 2 = ‖rw‖ ^ 2 + ‖w - rw‖ ^ 2 := by
    have hw_eq : w = rw + (w - rw) := (add_sub_cancel rw w).symm
    conv_lhs => rw [hw_eq]
    rw [norm_add_sq (𝕜 := ℂ) rw (w - rw), horth]
    simp
  linarith [sq_nonneg ‖w - rw‖]

private lemma norm_restrictForm_le {n r : ℕ} {U : Set (Cn n)} (hU : MeasurableSet U)
    (w : L2Form n r) :
    ‖restrictForm U hU w‖ ≤ ‖w‖ := by
  have hsq := norm_sq_restrictForm_le hU w
  nlinarith [norm_nonneg (restrictForm U hU w), norm_nonneg w]

private lemma l2Fn_norm_sq_eq_integral {n : ℕ} (g : L2Fn n) :
    ‖g‖ ^ 2 = ∫ x, ‖((g : L2Fn n) : Cn n → ℂ) x‖ ^ 2 := by
  have hinner : (⟪g, g⟫_ℂ).re = ‖g‖ ^ 2 := by
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  rw [← hinner, MeasureTheory.L2.inner_def]
  have hre : (∫ x, ⟪((g : L2Fn n) : Cn n → ℂ) x, ((g : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re =
      ∫ x, (⟪((g : L2Fn n) : Cn n → ℂ) x, ((g : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re :=
    (Complex.reCLM.integral_comp_comm (MeasureTheory.L2.integrable_inner g g)).symm
  rw [hre]
  refine MeasureTheory.integral_congr_ae (Eventually.of_forall fun x => ?_)
  simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]

private lemma tendsto_restrictFn_exhaustion {n : ℕ} {D : Set (Cn n)} (hD_meas : MeasurableSet D)
    {U : ℕ → Set (Cn n)} (hU_meas : ∀ ν, MeasurableSet (U ν))
    (hU_mono : Monotone U) (hU_union : (⋃ ν, U ν) = D)
    {f : L2Fn n} (hf_supp : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[MeasureTheory.volume.restrict Dᶜ] 0) :
    Tendsto (fun ν => restrictFn (U ν) (hU_meas ν) f) atTop (nhds f) := by
  let g : ℕ → L2Fn n := fun ν => restrictFn (U ν) (hU_meas ν) f - f
  let F : ℕ → Cn n → ℝ := fun ν x => ‖((g ν : L2Fn n) : Cn n → ℂ) x‖ ^ 2
  let bound : Cn n → ℝ := fun x => ‖((f : L2Fn n) : Cn n → ℂ) x‖ ^ 2
  have hg_ae : ∀ ν : ℕ, ∀ᵐ x ∂MeasureTheory.volume,
      ((g ν : L2Fn n) : Cn n → ℂ) x =
        (U ν).indicator ((f : L2Fn n) : Cn n → ℂ) x - ((f : L2Fn n) : Cn n → ℂ) x := by
    intro ν
    filter_upwards [MeasureTheory.Lp.coeFn_sub (restrictFn (U ν) (hU_meas ν) f) f,
      coeFn_restrictFn (hU_meas ν) f] with x hxsub hxind
    change ((restrictFn (U ν) (hU_meas ν) f - f : L2Fn n) : Cn n → ℂ) x = _
    rw [hxsub, Pi.sub_apply, hxind]
  have hf_out : ∀ᵐ x ∂MeasureTheory.volume, x ∉ D → ((f : L2Fn n) : Cn n → ℂ) x = 0 := by
    have hr : ∀ᵐ x ∂(MeasureTheory.volume.restrict Dᶜ), ((f : L2Fn n) : Cn n → ℂ) x = 0 :=
      hf_supp.mono fun _ hx => hx
    rwa [MeasureTheory.ae_restrict_iff' hD_meas.compl] at hr
  have hF_meas : ∀ ν : ℕ, MeasureTheory.AEStronglyMeasurable (F ν) MeasureTheory.volume :=
    fun ν => (continuous_pow 2).comp_aestronglyMeasurable
      (MeasureTheory.Lp.aestronglyMeasurable (g ν)).norm
  have hbound_int : MeasureTheory.Integrable bound MeasureTheory.volume := by
    have hint := Complex.reCLM.integrable_comp (MeasureTheory.L2.integrable_inner f f)
    refine hint.congr (Eventually.of_forall fun x => ?_)
    dsimp only [bound]
    change (⟪((f : L2Fn n) : Cn n → ℂ) x, ((f : L2Fn n) : Cn n → ℂ) x⟫_ℂ).re =
      ‖((f : L2Fn n) : Cn n → ℂ) x‖ ^ 2
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have h_dom : ∀ ν : ℕ, ∀ᵐ x ∂MeasureTheory.volume, ‖F ν x‖ ≤ bound x := by
    intro ν
    filter_upwards [hg_ae ν] with x hx
    dsimp only [F, bound]
    rw [Real.norm_of_nonneg (sq_nonneg _), hx]
    by_cases hxU : x ∈ U ν
    · rw [indicator_of_mem hxU, sub_self, norm_zero, zero_pow two_ne_zero]
      exact sq_nonneg _
    · rw [indicator_of_notMem hxU, zero_sub, norm_neg]
  have h_lim : ∀ᵐ x ∂MeasureTheory.volume, Tendsto (fun ν => F ν x) atTop (nhds 0) := by
    filter_upwards [MeasureTheory.ae_all_iff.mpr hg_ae, hf_out] with x hxall hfx_out
    by_cases hxD : x ∈ D
    · obtain ⟨ν₀, hν₀⟩ := mem_iUnion.mp (hU_union.symm ▸ hxD)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop ν₀] with ν hν
      dsimp only [F]
      rw [hxall ν, indicator_of_mem (hU_mono hν hν₀), sub_self, norm_zero, zero_pow two_ne_zero]
    · refine tendsto_const_nhds.congr' (Eventually.of_forall fun ν => ?_)
      dsimp only [F]
      rw [hxall ν, hfx_out hxD]
      by_cases hxU : x ∈ U ν
      · rw [indicator_of_mem hxU, hfx_out hxD, sub_self, norm_zero, zero_pow two_ne_zero]
      · rw [indicator_of_notMem hxU, sub_self, norm_zero, zero_pow two_ne_zero]
  have h_int_lim := MeasureTheory.tendsto_integral_of_dominated_convergence
    bound hF_meas hbound_int h_dom h_lim
  have h_norm_sq : Tendsto (fun ν => ‖g ν‖ ^ 2) atTop (nhds 0) := by
    simpa [l2Fn_norm_sq_eq_integral] using h_int_lim
  have h_norm : Tendsto (fun ν => ‖g ν‖) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp h_norm_sq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun ν => Real.sqrt_sq (norm_nonneg (g ν))
  rwa [tendsto_iff_norm_sub_tendsto_zero]

private lemma tendsto_restrictForm_exhaustion {n r : ℕ} {D : Set (Cn n)} (hD_meas : MeasurableSet D)
    {U : ℕ → Set (Cn n)} (hU_meas : ∀ ν, MeasurableSet (U ν))
    (hU_mono : Monotone U) (hU_union : (⋃ ν, U ν) = D)
    {w : L2Form n r} (hw_supp : SupportedIn D w) :
    Tendsto (fun ν => restrictForm (U ν) (hU_meas ν) w) atTop (nhds w) := by
  have hcoord : ∀ I : MultiIdx n r,
      Tendsto (fun ν => ‖restrictFn (U ν) (hU_meas ν) (w.ofLp I) - w.ofLp I‖ ^ 2) atTop (nhds 0) := by
    intro I
    have ht := tendsto_iff_norm_sub_tendsto_zero.mp
      (tendsto_restrictFn_exhaustion hD_meas hU_meas hU_mono hU_union (hw_supp I))
    simpa using ht.pow 2
  have hsum : Tendsto (fun ν => ‖restrictForm (U ν) (hU_meas ν) w - w‖ ^ 2) atTop (nhds 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset (MultiIdx n r)) fun I _ => hcoord I
    simp only [Finset.sum_const_zero] at h
    refine h.congr fun ν => ?_
    symm
    rw [PiLp.norm_sq_eq_of_L2]
    rfl
  have hnorm : Tendsto (fun ν => ‖restrictForm (U ν) (hU_meas ν) w - w‖) atTop (nhds 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsum
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun ν => Real.sqrt_sq (norm_nonneg _)
  rwa [tendsto_iff_norm_sub_tendsto_zero]

/-- Weak sequential compactness of bounded sequences in any complex Hilbert space `H`
(proved directly via Cantor diagonalization on `span (range x)`, orthogonal decomposition
`H = S ⊕ Sᗮ`, and Riesz representation `InnerProductSpace.toDual`). -/
private lemma exists_weak_subseq_of_bounded {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (x : ℕ → H) {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ k : ℕ, ‖x k‖ ≤ M) :
    ∃ (φ : ℕ → ℕ) (x_lim : H), StrictMono φ ∧
      ∀ w : H, Tendsto (fun k : ℕ => ⟪x (φ k), w⟫_ℂ) atTop (nhds ⟪x_lim, w⟫_ℂ) := by
  classical
  have h_ex : ∀ (m : ℕ) (ψ : {ψ : ℕ → ℕ // StrictMono ψ}),
      ∃ (c : ℂ) (σ : ℕ → ℕ), StrictMono σ ∧
        Tendsto (fun k => ⟪x (ψ.1 (σ k)), x m⟫_ℂ) atTop (nhds c) := by
    intro m ψ
    have hmem : ∀ k : ℕ, ⟪x (ψ.1 k), x m⟫_ℂ ∈ Metric.closedBall (0 : ℂ) (M * ‖x m‖) := by
      intro k
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖⟪x (ψ.1 k), x m⟫_ℂ‖
          ≤ ‖x (ψ.1 k)‖ * ‖x m‖ := norm_inner_le_norm _ _
        _ ≤ M * ‖x m‖ := mul_le_mul_of_nonneg_right (hbdd (ψ.1 k)) (norm_nonneg _)
    obtain ⟨c, _, σ, hσ, ht⟩ := (isCompact_closedBall (0 : ℂ) (M * ‖x m‖)).tendsto_subseq hmem
    exact ⟨c, σ, hσ, ht⟩
  let c_step : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → ℂ :=
    fun m ψ => Classical.choose (h_ex m ψ)
  let σ_step : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → ℕ → ℕ :=
    fun m ψ => Classical.choose (Classical.choose_spec (h_ex m ψ))
  have hσ_spec : ∀ (m : ℕ) (ψ : {ψ : ℕ → ℕ // StrictMono ψ}),
      StrictMono (σ_step m ψ) ∧
        Tendsto (fun k => ⟪x (ψ.1 (σ_step m ψ k)), x m⟫_ℂ) atTop (nhds (c_step m ψ)) :=
    fun m ψ => Classical.choose_spec (Classical.choose_spec (h_ex m ψ))
  let Φ : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} :=
    Nat.rec ⟨id, strictMono_id⟩ fun m ψ => ⟨ψ.1 ∘ σ_step m ψ, ψ.2.comp (hσ_spec m ψ).1⟩
  have h_tail : ∀ {m j : ℕ}, m ≤ j → ∀ k : ℕ, ∃ r : ℕ, k ≤ r ∧ (Φ j).1 k = (Φ m).1 r := by
    intro m j hmj
    induction hmj with
    | refl => exact fun k => ⟨k, le_rfl, rfl⟩
    | @step j _ ih =>
        intro k
        obtain ⟨r, hr, heq⟩ := ih (σ_step j (Φ j) k)
        exact ⟨r, ((hσ_spec j (Φ j)).1.id_le k).trans hr, heq⟩
  let φ : ℕ → ℕ := fun k => (Φ k).1 k
  have hφ_mono : StrictMono φ := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    change (Φ k).1 k < (Φ k).1 (σ_step k (Φ k) (k + 1))
    exact (Φ k).2 (lt_of_lt_of_le (Nat.lt_succ_self k) ((hσ_spec k (Φ k)).1.id_le (k + 1)))
  have hφ_xm : ∀ m : ℕ, ∃ c : ℂ, Tendsto (fun k => ⟪x (φ k), x m⟫_ℂ) atTop (nhds c) := by
    intro m
    refine ⟨c_step m (Φ m), Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hσ_spec m (Φ m)).2 ε hε
    refine ⟨max N (m + 1), fun k hk => ?_⟩
    obtain ⟨r, hr, heq⟩ := h_tail (le_trans (le_max_right N (m + 1)) hk) k
    have hNr : N ≤ r := le_trans (le_max_left N (m + 1)) (le_trans hk hr)
    change dist ⟪x ((Φ k).1 k), x m⟫_ℂ (c_step m (Φ m)) < ε
    rw [heq]
    exact hN r hNr
  let W : Submodule ℂ H :=
    { carrier := {w : H | ∃ c : ℂ, Tendsto (fun k => ⟪x (φ k), w⟫_ℂ) atTop (nhds c)}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := fun ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ =>
        ⟨c₁ + c₂, by simpa [inner_add_right] using hc₁.add hc₂⟩
      smul_mem' := fun a _ ⟨c, hc⟩ =>
        ⟨a * c, by simpa [inner_smul_right] using hc.const_mul a⟩ }
  have hW_closed : IsClosed (W : Set H) := by
    rw [← closure_subset_iff_isClosed]
    intro w hw
    suffices hcauchy : CauchySeq (fun k => ⟪x (φ k), w⟫_ℂ) from
      cauchySeq_tendsto_of_complete hcauchy
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let δ : ℝ := ε / (4 * (M + 1))
    have hdenom : 0 < 4 * (M + 1) := by linarith
    have hδ : 0 < δ := div_pos hε hdenom
    obtain ⟨w', hw'W, hdist⟩ := Metric.mem_closure_iff.mp hw δ hδ
    obtain ⟨c', hc'⟩ := hw'W
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hc'.cauchySeq (ε / 2) (half_pos hε)
    refine ⟨N, fun k hk l hl => ?_⟩
    have hsplit : ⟪x (φ k), w⟫_ℂ - ⟪x (φ l), w⟫_ℂ =
        ⟪x (φ k) - x (φ l), w - w'⟫_ℂ + (⟪x (φ k), w'⟫_ℂ - ⟪x (φ l), w'⟫_ℂ) := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      ring
    have h1 : ‖⟪x (φ k) - x (φ l), w - w'⟫_ℂ‖ ≤ ε / 2 := by
      have hww' : ‖w - w'‖ ≤ δ := by
        rw [← dist_eq_norm]
        exact hdist.le
      calc ‖⟪x (φ k) - x (φ l), w - w'⟫_ℂ‖
          ≤ ‖x (φ k) - x (φ l)‖ * ‖w - w'‖ := norm_inner_le_norm _ _
        _ ≤ (‖x (φ k)‖ + ‖x (φ l)‖) * ‖w - w'‖ :=
            mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _)
        _ ≤ (M + M) * δ := by
            gcongr
            · exact hbdd (φ k)
            · exact hbdd (φ l)
        _ ≤ (2 * (M + 1)) * δ := by nlinarith
        _ = ε / 2 := by
            dsimp [δ]
            field_simp [hdenom.ne']
            ring
    have h2 : ‖⟪x (φ k), w'⟫_ℂ - ⟪x (φ l), w'⟫_ℂ‖ < ε / 2 := by
      rw [← dist_eq_norm]
      exact hN k hk l hl
    rw [dist_eq_norm, hsplit]
    calc ‖⟪x (φ k) - x (φ l), w - w'⟫_ℂ + (⟪x (φ k), w'⟫_ℂ - ⟪x (φ l), w'⟫_ℂ)‖
        ≤ ‖⟪x (φ k) - x (φ l), w - w'⟫_ℂ‖ + ‖⟪x (φ k), w'⟫_ℂ - ⟪x (φ l), w'⟫_ℂ‖ :=
          norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add_of_le_of_lt h1 h2
      _ = ε := add_halves ε
  let S : Submodule ℂ H := (Submodule.span ℂ (Set.range x)).topologicalClosure
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  have hspan_le_W : Submodule.span ℂ (Set.range x) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact hφ_xm m
  have hS_le_W : S ≤ W :=
    closure_minimal hspan_le_W hW_closed
  have hS_orth_le_W : Sᗮ ≤ W := by
    intro z hz
    refine ⟨0, ?_⟩
    have hxS : ∀ k : ℕ, x (φ k) ∈ S := by
      intro k
      change x (φ k) ∈ (S : Set H)
      rw [Submodule.topologicalClosure_coe]
      exact subset_closure (Submodule.subset_span ⟨φ k, rfl⟩)
    have hz0 : ∀ k : ℕ, ⟪x (φ k), z⟫_ℂ = 0 :=
      fun k => (S.mem_orthogonal z).mp hz (x (φ k)) (hxS k)
    simp [hz0]
  have hW_all : ∀ w : H, w ∈ W := by
    intro w
    have hw_eq : w = (S.starProjection w : H) + (w - S.starProjection w) :=
      (add_sub_cancel _ _).symm
    rw [hw_eq]
    exact W.add_mem (hS_le_W (S.starProjection_apply_mem w))
      (hS_orth_le_W (S.sub_starProjection_mem_orthogonal w))
  let L_fn : H → ℂ := fun w => Classical.choose (hW_all w)
  have hL_fn : ∀ w : H, Tendsto (fun k => ⟪x (φ k), w⟫_ℂ) atTop (nhds (L_fn w)) :=
    fun w => Classical.choose_spec (hW_all w)
  let L_lin : H →ₗ[ℂ] ℂ :=
    { toFun := L_fn
      map_add' := fun w₁ w₂ =>
        tendsto_nhds_unique (hL_fn (w₁ + w₂))
          (by simpa [inner_add_right] using (hL_fn w₁).add (hL_fn w₂))
      map_smul' := fun a w =>
        tendsto_nhds_unique (hL_fn (a • w))
          (by simpa [inner_smul_right] using (hL_fn w).const_mul a) }
  have hL_bound : ∀ w : H, ‖L_lin w‖ ≤ M * ‖w‖ := by
    intro w
    refine le_of_tendsto ((continuous_norm.tendsto _).comp (hL_fn w))
      (Eventually.of_forall fun k => ?_)
    calc ‖⟪x (φ k), w⟫_ℂ‖
        ≤ ‖x (φ k)‖ * ‖w‖ := norm_inner_le_norm _ _
      _ ≤ M * ‖w‖ := mul_le_mul_of_nonneg_right (hbdd (φ k)) (norm_nonneg w)
  let ℓ : StrongDual ℂ H := L_lin.mkContinuous M hL_bound
  let x_lim : H := (InnerProductSpace.toDual ℂ H).symm ℓ
  refine ⟨φ, x_lim, hφ_mono, fun w => ?_⟩
  have heq : ⟪x_lim, w⟫_ℂ = L_fn w := by
    calc ⟪x_lim, w⟫_ℂ
        = ℓ w := InnerProductSpace.toDual_symm_apply
      _ = L_fn w := rfl
  rw [heq]
  exact hL_fn w

private lemma tendsto_inner_left_of_weak {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {v_seq : ℕ → H} {v : H} (w : H)
    (hwk : Tendsto (fun k : ℕ => ⟪v_seq k, w⟫_ℂ) atTop (nhds ⟪v, w⟫_ℂ)) :
    Tendsto (fun k : ℕ => ⟪w, v_seq k⟫_ℂ) atTop (nhds ⟪w, v⟫_ℂ) := by
  have h := (Complex.conjCLE.continuous.tendsto ⟪v, w⟫_ℂ).comp hwk
  rw [Complex.conjCLE_apply, inner_conj_symm w v] at h
  exact h.congr fun k => by simp [Function.comp_apply, inner_conj_symm]

private lemma supportedIn_of_weak_limit {n r : ℕ} {D : Set (Cn n)}
    {v_seq : ℕ → L2Form n r} {v : L2Form n r}
    (hsupp : ∀ k : ℕ, SupportedIn D (v_seq k))
    (hwk : ∀ w : L2Form n r, Tendsto (fun k : ℕ => ⟪v_seq k, w⟫_ℂ) atTop (nhds ⟪v, w⟫_ℂ)) :
    SupportedIn D v := by
  let M : Submodule ℂ (L2Form n r) := supportedInSubmodule D r
  change v ∈ M
  rw [← M.orthogonal_orthogonal, Submodule.mem_orthogonal]
  intro z hz
  have hz0 : ∀ k : ℕ, ⟪v_seq k, z⟫_ℂ = 0 :=
    fun k => (M.mem_orthogonal z).mp hz (v_seq k) (hsupp k)
  have hvz : ⟪v, z⟫_ℂ = 0 := tendsto_nhds_unique (hwk z) (by simp [hz0])
  exact inner_eq_zero_symm.mp hvz

private lemma tendsto_integral_of_weak_limit {n r : ℕ}
    {v_seq : ℕ → L2Form n r} {v : L2Form n r}
    (hwk : ∀ w : L2Form n r, Tendsto (fun k : ℕ => ⟪v_seq k, w⟫_ℂ) atTop (nhds ⟪v, w⟫_ℂ))
    (I : MultiIdx n r) {ψ : Cn n → ℂ} (hψ_cont : Continuous ψ) (hψ_cs : HasCompactSupport ψ) :
    Tendsto (fun k : ℕ => ∫ x, (((v_seq k).ofLp I : L2Fn n) : Cn n → ℂ) x * ψ x)
      atTop (nhds (∫ x, ((v.ofLp I : L2Fn n) : Cn n → ℂ) x * ψ x)) := by
  classical
  have hstar_cs : HasCompactSupport (fun x => star (ψ x)) :=
    hψ_cs.comp_left (by simp : star (0 : ℂ) = 0)
  let ψ_lp : L2Fn n := testFnToL2 (continuous_star.comp hψ_cont) hstar_cs
  let w : L2Form n r := WithLp.toLp 2 (fun I' => if I' = I then ψ_lp else 0)
  have heq : ∀ u : L2Form n r,
      (∫ x, ((u.ofLp I : L2Fn n) : Cn n → ℂ) x * ψ x) = ⟪w, u⟫_ℂ := by
    intro u
    rw [PiLp.inner_apply]
    have hsum : (∑ I' : MultiIdx n r, ⟪w.ofLp I', u.ofLp I'⟫_ℂ) = ⟪w.ofLp I, u.ofLp I⟫_ℂ := by
      refine Finset.sum_eq_single I (fun I' _ hne => ?_)
        (fun hnot => (hnot (Finset.mem_univ I)).elim)
      have hw0 : w.ofLp I' = 0 := by simp [w, hne]
      rw [hw0, inner_zero_left]
    have hwI : w.ofLp I = ψ_lp := by simp [w]
    rw [hsum, hwI, MeasureTheory.L2.inner_def]
    refine MeasureTheory.integral_congr_ae ?_
    filter_upwards [coeFn_testFnToL2 (continuous_star.comp hψ_cont) hstar_cs] with x hx
    rw [hx]
    simp [RCLike.inner_apply, mul_comm]
  simp_rw [heq]
  exact tendsto_inner_left_of_weak w (hwk w)

private lemma isDbar_of_weak_limit_exhaustion {n r : ℕ} {D : Set (Cn n)}
    {U : ℕ → Set (Cn n)} (hU_open : ∀ ν, IsOpen (U ν)) (hU_mono : Monotone U)
    (hU_union : (⋃ ν, U ν) = D) {θ : ℕ → ℕ} (hθ : StrictMono θ)
    {v_seq : ℕ → L2Form n r} {dv_seq : ℕ → L2Form n (r + 1)}
    {v : L2Form n r} {dv : L2Form n (r + 1)}
    (hdv_supp : SupportedIn D dv)
    (hdbar : ∀ k : ℕ, IsDbar (U (θ k)) (v_seq k) (dv_seq k))
    (hwk_v : ∀ w : L2Form n r, Tendsto (fun k : ℕ => ⟪v_seq k, w⟫_ℂ) atTop (nhds ⟪v, w⟫_ℂ))
    (hwk_dv : ∀ w : L2Form n (r + 1),
      Tendsto (fun k : ℕ => ⟪dv_seq k, w⟫_ℂ) atTop (nhds ⟪dv, w⟫_ℂ)) :
    IsDbar D v dv := by
  refine ⟨hdv_supp, fun J φ hφ => ?_⟩
  obtain ⟨s, hs⟩ := hφ.2.1.elim_finite_subcover U hU_open (hU_union.symm ▸ hφ.2.2)
  let ν₀ : ℕ := s.sup id
  have htsupp_ν₀ : tsupport φ ⊆ U ν₀ := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hs hx)
    exact hU_mono (Finset.le_sup (f := id) hi) hxi
  have hlhs : Tendsto
      (fun k : ℕ => ∫ x, (((dv_seq k).ofLp J : L2Fn n) : Cn n → ℂ) x * φ x)
      atTop (nhds (∫ x, ((dv.ofLp J : L2Fn n) : Cn n → ℂ) x * φ x)) :=
    tendsto_integral_of_weak_limit hwk_dv J hφ.1.continuous hφ.2.1
  have hrhs : Tendsto
      (fun k : ℕ => -∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
        ∫ x, (((v_seq k).ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x)
      atTop
      (nhds (-∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
        ∫ x, ((v.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x)) := by
    refine Filter.Tendsto.neg (tendsto_finsetSum _ fun j _ => ?_)
    have hφj := hφ.dbarPartial j.1
    exact Filter.Tendsto.const_mul _
      (tendsto_integral_of_weak_limit hwk_v (J.erase j.1 j.2) hφj.1.continuous hφj.2.1)
  have hev : (fun k : ℕ => -∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
      ∫ x, (((v_seq k).ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x)
        =ᶠ[atTop]
      (fun k : ℕ => ∫ x, (((dv_seq k).ofLp J : L2Fn n) : Cn n → ℂ) x * φ x) := by
    filter_upwards [eventually_ge_atTop ν₀] with k hk
    have hφ_k : IsTestFn (U (θ k)) φ :=
      ⟨hφ.1, hφ.2.1, htsupp_ν₀.trans (hU_mono (le_trans hk (hθ.id_le k)))⟩
    exact ((hdbar k).2 J φ hφ_k).symm
  exact tendsto_nhds_unique hlhs (hrhs.congr' hev)

end ExhaustionHelpers

/-- [lem:exhaustion] **Lemma 8.3** (Full-domain exhaustion correction). Let `D ⊂ ℂⁿ` be a bounded
pseudoconvex open set (`hb : Bornology.IsBounded D`, `hpc : IsPseudoconvex D`), and let
`U_ν ⋐ U_{ν+1} ⋐ D` be an increasing exhaustion of `D` by smoothly bounded pseudoconvex open sets
(`closure (U ν) ⊆ U (ν + 1) ∧ closure (U ν) ⊆ D`, `IsPseudoconvex (U ν) ∧ HasSmoothBoundary (U ν)`,
and `(⋃ ν, U ν) = D`, matching the output of `Cited.hormander_smooth_pseudoconvex_exhaustion`).
For every degree `q + 1` with `q < n` (`1 ≤ q_paper ≤ n`) and every `u ∈ 𝒱_{q+1}(D)` (`InV D u`),
there exist `u_seq : ℕ → L2Form n (q + 1)`, `dsu_seq : ℕ → L2Form n q`, and `dsu : L2Form n q`
(where forms in `L2Form` supported in `U ν` are already zero-extended to `D` and `ℂⁿ`) such that:
1. `IsDbarStar D u dsu` (`dsu = ∂̄*_q u` on `D`).
2. For each `ν`, `u_seq ν ∈ 𝒱_{q+1}(U ν)` (`InV (U ν) (u_seq ν)`) with `∂̄*_{q,ν}(u_seq ν) = dsu_seq ν`
 on `U ν` and `∂̄*_q(u_seq ν) = dsu_seq ν` on `D` (cf. Remark 8.4, `[rem:exhaustion]`).
3. (`(8.3)`, energy bound) `Qform (U ν) (u_seq ν) ≤ Qform D u` for every `ν`.
4. (`(8.3)`, weak convergence) `u_seq ν ⇀ u` weakly in `L²` (`⟪u_seq ν, w⟫_ℂ → ⟪u, w⟫_ℂ` for all `w`).
5. `dsu_seq ν → dsu` strongly in `L2Form n q`. -/
theorem lem_8_3 {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) (U : ℕ → Set (Cn n))
    (hU_sub : ∀ ν : ℕ, closure (U ν) ⊆ U (ν + 1) ∧ closure (U ν) ⊆ D)
    (hU_pc : ∀ ν : ℕ, IsPseudoconvex (U ν) ∧ HasSmoothBoundary (U ν))
    (hU_union : (⋃ ν : ℕ, U ν) = D)
    (q : ℕ) (hq : q < n) (u : L2Form n (q + 1)) (hu : InV D u) :
    ∃ (u_seq : ℕ → L2Form n (q + 1)) (dsu_seq : ℕ → L2Form n q) (dsu : L2Form n q),
      IsDbarStar D u dsu ∧
      (∀ ν : ℕ, InV (U ν) (u_seq ν) ∧
        IsDbarStar (U ν) (u_seq ν) (dsu_seq ν) ∧
        IsDbarStar D (u_seq ν) (dsu_seq ν)) ∧
      (∀ ν : ℕ, Qform (U ν) (u_seq ν) ≤ Qform D u) ∧
      (∀ w : L2Form n (q + 1),
        Tendsto (fun ν : ℕ => ⟪u_seq ν, w⟫_ℂ) atTop (nhds ⟪u, w⟫_ℂ)) ∧
      Tendsto dsu_seq atTop (nhds dsu) := by
  classical
  have hD_open : IsOpen D := hpc.1
  have hD_meas : MeasurableSet D := hD_open.measurableSet
  have hU_open : ∀ ν : ℕ, IsOpen (U ν) := fun ν => (hU_pc ν).1.1
  have hU_meas : ∀ ν : ℕ, MeasurableSet (U ν) := fun ν => (hU_open ν).measurableSet
  have hU_sub_D : ∀ ν : ℕ, U ν ⊆ D := fun ν => subset_closure.trans (hU_sub ν).2
  have hU_mono : Monotone U :=
    monotone_nat_of_le_succ fun ν => subset_closure.trans (hU_sub ν).1
  have hU_bdd : ∀ ν : ℕ, Bornology.IsBounded (U ν) := fun ν => hb.subset (hU_sub_D ν)
  have hu_inV : InV D u := hu
  rcases hu with ⟨hu_supp, ⟨du, hdu⟩, ⟨dsu, hdsu⟩⟩
  let f_seq : ℕ → L2Form n q := fun ν => restrictForm (U ν) (hU_meas ν) dsu
  let g_seq : ℕ → L2Form n (q + 1 + 1) := fun ν => restrictForm (U ν) (hU_meas ν) du
  -- First canonical correction term `u₁ ν = S*_{q+1, ν}(f_seq ν)` via `lem_8_2_adjoint`
  let u₁ : ℕ → L2Form n (q + 1) := fun ν => (canonicalSolOp (U ν) q).adjoint (f_seq ν)
  have hadj : ∀ ν : ℕ,
      IsDbarClosed (U ν) (u₁ ν) ∧
      InV (U ν) (u₁ ν) ∧
      ∃ pf : L2Form n q,
        IsDbarStar (U ν) (u₁ ν) pf ∧
        (∀ h : L2Form n q, IsDbarClosed (U ν) h → ⟪h, pf⟫_ℂ = 0) ∧
        IsDbarClosed (U ν) (f_seq ν - pf) :=
    fun ν => lem_8_2_adjoint (U ν) (hU_bdd ν) (hU_pc ν).1 q hq
      (f_seq ν) (supportedIn_restrictForm (hU_meas ν) dsu)
  let dsu_seq : ℕ → L2Form n q := fun ν => Classical.choose (hadj ν).2.2
  have hdsu_seq_spec : ∀ ν : ℕ,
      IsDbarStar (U ν) (u₁ ν) (dsu_seq ν) ∧
      (∀ h : L2Form n q, IsDbarClosed (U ν) h → ⟪h, dsu_seq ν⟫_ℂ = 0) ∧
      IsDbarClosed (U ν) (f_seq ν - dsu_seq ν) :=
    fun ν => Classical.choose_spec (hadj ν).2.2
  -- Second canonical correction term `u₂ ν = S_{q+2, ν}(g_seq ν)` (omitted when `q + 1 = n`)
  let u₂ : ℕ → L2Form n (q + 1) := fun ν =>
    if q + 1 < n then canonicalSolOp (U ν) (q + 1) (g_seq ν) else 0
  have hu₂_spec : ∀ ν : ℕ,
      InV (U ν) (u₂ ν) ∧
      IsDbar (U ν) (u₂ ν) (g_seq ν) ∧
      IsDbarStar (U ν) (u₂ ν) 0 := by
    intro ν
    dsimp only [u₂]
    split_ifs with hq1
    · have hg_closed : IsDbarClosed (U ν) (g_seq ν) :=
        isDbarClosed_restrictForm (hU_sub_D ν) (hU_meas ν) hdu.isDbarClosed
      exact lem_8_2_higher_deg (U ν) (hU_bdd ν) (hU_pc ν).1 q hq1 (g_seq ν) hg_closed
    · have : Subsingleton (L2Form n (q + 1 + 1)) :=
        subsingleton_l2Form_of_lt (n := n) (q := q + 1 + 1) (by omega)
      have hg0 : g_seq ν = 0 := Subsingleton.elim _ _
      exact ⟨inV_zero (U ν), hg0 ▸ isDbar_zero (U ν), isDbarStar_zero (U ν)⟩
  let u_seq : ℕ → L2Form n (q + 1) := fun ν => u₁ ν + u₂ ν
  have hu_seq_inV : ∀ ν : ℕ, InV (U ν) (u_seq ν) :=
    fun ν => (hadj ν).2.1.add (hu₂_spec ν).1
  have hu_seq_dbar : ∀ ν : ℕ, IsDbar (U ν) (u_seq ν) (g_seq ν) := by
    intro ν
    simpa [u_seq] using (hadj ν).1.2.add (hu₂_spec ν).2.1
  have hu_seq_dbarStar : ∀ ν : ℕ, IsDbarStar (U ν) (u_seq ν) (dsu_seq ν) := by
    intro ν
    simpa [u_seq] using (hdsu_seq_spec ν).1.add (hu₂_spec ν).2.2
  have hu_seq_dbarStar_D : ∀ ν : ℕ, IsDbarStar D (u_seq ν) (dsu_seq ν) :=
    fun ν => (hu_seq_dbarStar ν).zeroExt (hU_sub_D ν) (hU_meas ν) (hu_seq_inV ν).1
  -- Orthogonal decomposition `f_seq ν = dsu_seq ν + h_seq ν` with `h_seq ν ∈ ker ∂̄_{q, ν}`
  let h_seq : ℕ → L2Form n q := fun ν => f_seq ν - dsu_seq ν
  have hpyth_f : ∀ ν : ℕ, ‖f_seq ν‖ ^ 2 = ‖dsu_seq ν‖ ^ 2 + ‖h_seq ν‖ ^ 2 := by
    intro ν
    have horth : ⟪dsu_seq ν, h_seq ν⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((hdsu_seq_spec ν).2.1 (h_seq ν) (hdsu_seq_spec ν).2.2)
    have hf_eq : f_seq ν = dsu_seq ν + h_seq ν := (add_sub_cancel (dsu_seq ν) (f_seq ν)).symm
    conv_lhs => rw [hf_eq]
    rw [norm_add_sq (𝕜 := ℂ) (dsu_seq ν) (h_seq ν), horth]
    simp
  -- Property 3: Energy bound `Qform (U ν) (u_seq ν) ≤ Qform D u`
  have henergy : ∀ ν : ℕ, Qform (U ν) (u_seq ν) ≤ Qform D u := by
    intro ν
    rw [Qform_eq (hU_open ν) (hu_seq_dbar ν) (hu_seq_dbarStar ν), Qform_eq hD_open hdu hdsu]
    have hg_le : ‖g_seq ν‖ ^ 2 ≤ ‖du‖ ^ 2 := norm_sq_restrictForm_le (hU_meas ν) du
    have hf_le : ‖f_seq ν‖ ^ 2 ≤ ‖dsu‖ ^ 2 := norm_sq_restrictForm_le (hU_meas ν) dsu
    have hdsu_le : ‖dsu_seq ν‖ ^ 2 ≤ ‖f_seq ν‖ ^ 2 := by
      linarith [hpyth_f ν, sq_nonneg ‖h_seq ν‖]
    linarith
  -- Property 5: Strong convergence `dsu_seq ν → dsu`
  have hf_tendsto : Tendsto f_seq atTop (nhds dsu) :=
    tendsto_restrictForm_exhaustion hD_meas hU_meas hU_mono hU_union hdsu.1
  have hg_tendsto : Tendsto g_seq atTop (nhds du) :=
    tendsto_restrictForm_exhaustion hD_meas hU_meas hU_mono hU_union hdu.1
  have hh_bdd : ∀ ν : ℕ, ‖h_seq ν‖ ≤ ‖dsu‖ := by
    intro ν
    have h1 : ‖h_seq ν‖ ^ 2 ≤ ‖f_seq ν‖ ^ 2 := by
      linarith [hpyth_f ν, sq_nonneg ‖dsu_seq ν‖]
    have h2 : ‖f_seq ν‖ ^ 2 ≤ ‖dsu‖ ^ 2 := norm_sq_restrictForm_le (hU_meas ν) dsu
    have h3 : ‖h_seq ν‖ ^ 2 ≤ ‖dsu‖ ^ 2 := h1.trans h2
    nlinarith [norm_nonneg (h_seq ν), norm_nonneg dsu]
  have hh_norm_sq_eq : ∀ ν : ℕ, ‖h_seq ν‖ ^ 2 = (⟪dsu, h_seq ν⟫_ℂ).re := by
    intro ν
    have horth : ⟪dsu_seq ν, h_seq ν⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp ((hdsu_seq_spec ν).2.1 (h_seq ν) (hdsu_seq_spec ν).2.2)
    have h1 : ⟪dsu, h_seq ν⟫_ℂ = ⟪f_seq ν, h_seq ν⟫_ℂ :=
      (inner_restrictForm_of_supportedIn (hU_meas ν) dsu (h_seq ν)
        (hdsu_seq_spec ν).2.2.1).symm
    have h2 : ⟪f_seq ν, h_seq ν⟫_ℂ = ⟪h_seq ν, h_seq ν⟫_ℂ := by
      have hf_eq : f_seq ν = dsu_seq ν + h_seq ν := (add_sub_cancel (dsu_seq ν) (f_seq ν)).symm
      conv_lhs => rw [hf_eq]
      rw [inner_add_left, horth, zero_add]
    rw [h1, h2]
    simp [inner_self_eq_norm_sq_to_K, ← Complex.ofReal_pow]
  have hh_norm_sq_tendsto : Tendsto (fun ν : ℕ => ‖h_seq ν‖ ^ 2) atTop (nhds 0) := by
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ψ, _, hnsψ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨σ, h_lim, hσ, hwk⟩ := exists_weak_subseq_of_bounded
      (fun k => h_seq (ns (ψ k))) (norm_nonneg dsu) (fun k => hh_bdd (ns (ψ k)))
    let θ : ℕ → ℕ := (ns ∘ ψ) ∘ σ
    have hθ : StrictMono θ := hnsψ.comp hσ
    have hh_supp_D : ∀ k : ℕ, SupportedIn D (h_seq (θ k)) :=
      fun k => (supportedInSubmodule _ q).coe_mem ⟨h_seq (θ k),
        by
          intro I
          have hle : MeasureTheory.volume.restrict Dᶜ ≤
              MeasureTheory.volume.restrict (U (θ k))ᶜ :=
            MeasureTheory.Measure.restrict_mono (compl_subset_compl.mpr (hU_sub_D (θ k))) le_rfl
          exact ((hdsu_seq_spec (θ k)).2.2.1 I).filter_mono (ae_mono_le hle)⟩
    have hh_lim_supp : SupportedIn D h_lim := supportedIn_of_weak_limit hh_supp_D hwk
    have hh_lim_dbar : IsDbar D h_lim 0 :=
      isDbar_of_weak_limit_exhaustion hU_open hU_mono hU_union hθ
        (supportedIn_zero D)
        (fun k => (hdsu_seq_spec (θ k)).2.2.2)
        hwk
        (fun w => by simp)
    have hh_lim_closed : IsDbarClosed D h_lim := ⟨hh_lim_supp, hh_lim_dbar⟩
    have horth_lim : ⟪dsu, h_lim⟫_ℂ = 0 :=
      inner_eq_zero_symm.mp (hdsu.inner_eq_zero_of_isDbarClosed hh_lim_closed)
    refine ⟨ψ ∘ σ, ?_⟩
    have hip : Tendsto (fun k => ⟪dsu, h_seq (θ k)⟫_ℂ) atTop (nhds ⟪dsu, h_lim⟫_ℂ) :=
      tendsto_inner_left_of_weak dsu (hwk dsu)
    have hre := (Complex.continuous_re.tendsto _).comp hip
    rw [horth_lim, Complex.zero_re] at hre
    exact hre.congr fun k => (hh_norm_sq_eq (θ k)).symm
  have hh_tendsto : Tendsto h_seq atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hh_norm_sq_tendsto
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun ν => Real.sqrt_sq (norm_nonneg (h_seq ν))
  have hdsu_tendsto : Tendsto dsu_seq atTop (nhds dsu) := by
    have hsub := hf_tendsto.sub hh_tendsto
    rw [sub_zero] at hsub
    exact hsub.congr fun ν => sub_sub_cancel (f_seq ν) (dsu_seq ν)
  -- Property 4: Weak convergence `u_seq ν ⇀ u` via uniform `L²` coercivity (`lem_8_1_coercive`)
  obtain ⟨R, hD_ball⟩ := hb.subset_ball (0 : Cn n)
  obtain ⟨C_R, hC_R_pos, hcoer⟩ := lem_8_1_coercive n R
  let M_u : ℝ := Real.sqrt (C_R * Qform D u)
  have hM_u_nn : 0 ≤ M_u := Real.sqrt_nonneg _
  have hu_seq_bdd : ∀ ν : ℕ, ‖u_seq ν‖ ≤ M_u := by
    intro ν
    have hsq1 : ‖u_seq ν‖ ^ 2 ≤ C_R * Qform (U ν) (u_seq ν) :=
      hcoer (U ν) ((hU_sub_D ν).trans hD_ball) (hU_pc ν).1 q hq (u_seq ν) (hu_seq_inV ν)
    have hsq2 : C_R * Qform (U ν) (u_seq ν) ≤ C_R * Qform D u :=
      mul_le_mul_of_nonneg_left (henergy ν) hC_R_pos.le
    have hnn : 0 ≤ C_R * Qform D u := mul_nonneg hC_R_pos.le (Qform_nonneg D u)
    have hsq : ‖u_seq ν‖ ^ 2 ≤ M_u ^ 2 := by
      dsimp only [M_u]
      rw [Real.sq_sqrt hnn]
      exact hsq1.trans hsq2
    nlinarith [norm_nonneg (u_seq ν), hM_u_nn]
  have hu_weak : ∀ w₀ : L2Form n (q + 1),
      Tendsto (fun ν : ℕ => ⟪u_seq ν, w₀⟫_ℂ) atTop (nhds ⟪u, w₀⟫_ℂ) := by
    intro w₀
    refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ψ, _, hnsψ⟩ := strictMono_subseq_of_tendsto_atTop hns
    obtain ⟨σ, u_lim, hσ, hwk⟩ := exists_weak_subseq_of_bounded
      (fun k => u_seq (ns (ψ k))) hM_u_nn (fun k => hu_seq_bdd (ns (ψ k)))
    let θ : ℕ → ℕ := (ns ∘ ψ) ∘ σ
    have hθ : StrictMono θ := hnsψ.comp hσ
    have hu_supp_D : ∀ k : ℕ, SupportedIn D (u_seq (θ k)) := by
      intro k I
      have hle : MeasureTheory.volume.restrict Dᶜ ≤
          MeasureTheory.volume.restrict (U (θ k))ᶜ :=
        MeasureTheory.Measure.restrict_mono (compl_subset_compl.mpr (hU_sub_D (θ k))) le_rfl
      exact ((hu_seq_inV (θ k)).1 I).filter_mono (ae_mono_le hle)
    have hu_lim_supp : SupportedIn D u_lim := supportedIn_of_weak_limit hu_supp_D hwk
    have hg_sub_wk : ∀ z : L2Form n (q + 1 + 1),
        Tendsto (fun k : ℕ => ⟪g_seq (θ k), z⟫_ℂ) atTop (nhds ⟪du, z⟫_ℂ) :=
      fun z => ((continuous_id.inner continuous_const).tendsto du).comp
        (hg_tendsto.comp hθ.tendsto_atTop)
    have hu_lim_dbar : IsDbar D u_lim du :=
      isDbar_of_weak_limit_exhaustion hU_open hU_mono hU_union hθ
        hdu.1 (fun k => hu_seq_dbar (θ k)) hwk hg_sub_wk
    have hu_lim_dbarStar : IsDbarStar D u_lim dsu := by
      refine ⟨hdsu.1, fun v f hv hvf => ?_⟩
      have hlhs : Tendsto (fun k : ℕ => ⟪f, u_seq (θ k)⟫_ℂ) atTop (nhds ⟪f, u_lim⟫_ℂ) :=
        tendsto_inner_left_of_weak f (hwk f)
      have hrhs : Tendsto (fun k : ℕ => ⟪v, dsu_seq (θ k)⟫_ℂ) atTop (nhds ⟪v, dsu⟫_ℂ) :=
        ((continuous_const.inner continuous_id).tendsto dsu).comp
          (hdsu_tendsto.comp hθ.tendsto_atTop)
      exact tendsto_nhds_unique hlhs
        (hrhs.congr fun k => ((hu_seq_dbarStar_D (θ k)).2 v f hv hvf).symm)
    have hu_lim_inV : InV D u_lim := ⟨hu_lim_supp, ⟨du, hu_lim_dbar⟩, ⟨dsu, hu_lim_dbarStar⟩⟩
    have hdiff_inV : InV D (u_lim - u) := hu_lim_inV.sub hu_inV
    have hdiff_dbar : IsDbar D (u_lim - u) 0 := by simpa using hu_lim_dbar.sub hdu
    have hdiff_dbarStar : IsDbarStar D (u_lim - u) 0 := by simpa using hu_lim_dbarStar.sub hdsu
    have hdiff_q0 : Qform D (u_lim - u) = 0 := by
      rw [Qform_eq hD_open hdiff_dbar hdiff_dbarStar]
      simp
    have hdiff_le : ‖u_lim - u‖ ^ 2 ≤ 0 := by
      have hc := hcoer D hD_ball hpc q hq (u_lim - u) hdiff_inV
      simpa [hdiff_q0] using hc
    have hdiff_eq : u_lim = u := by
      have h0 : ‖u_lim - u‖ ^ 2 = 0 := le_antisymm hdiff_le (sq_nonneg _)
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
    refine ⟨ψ ∘ σ, ?_⟩
    rw [← hdiff_eq]
    exact hwk w₀
  exact ⟨u_seq, dsu_seq, dsu, hdsu,
    fun ν => ⟨hu_seq_inV ν, hu_seq_dbarStar ν, hu_seq_dbarStar_D ν⟩,
    henergy, hu_weak, hdsu_tendsto⟩

end CConvexGromov.Paper
