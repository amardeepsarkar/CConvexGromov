import CConvexGromov.Standard.BergmanReproducing.SeveralComplex
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The Hilbert space of square-integrable holomorphic functions and its reproducing kernel

Let `V` be a complex normed space with a Borel measure `μ` that is positive on open sets, and
`D ⊆ V` an open set. Under the hypothesis `HolL2Bound μ D` (point evaluations of holomorphic
`L²` functions are locally uniformly bounded by the `L²` norm; for Lebesgue measure this is the
sub-mean-value inequality), we construct

* `holSubmodule μ D`: the classes in `L²(D, μ)` having a holomorphic representative, a closed
 subspace (`isClosed_holSubmodule`);
* `rep g`: the holomorphic representative;
* `evCLM μ D z`: evaluation at `z` as a continuous linear functional;
* `kv μ D z`: the Riesz vector of `evCLM μ D z` ("the kernel `K(·, z)`"),
 with `⟪kv z, g⟫ = g(z)` and `‖kv z‖² = sup {|f z|² : ‖f‖ ≤ 1}` (`isGreatest_norm_kv_sq`).
-/

namespace CConvexGromov.Standard.BergmanReproducing

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace V] [BorelSpace V]

/-- Point evaluations of holomorphic `L²` functions on `D` are locally uniformly bounded by the
`L²` norm. -/
def HolL2Bound (μ : Measure V) (D : Set V) : Prop :=
  ∀ z₀ ∈ D, ∃ r > 0, ∃ C : ℝ, ball z₀ r ⊆ D ∧ ∀ f : V → ℂ, DifferentiableOn ℂ f D →
    MemLp f 2 (μ.restrict D) → ∀ z ∈ ball z₀ r, ‖f z‖ ^ 2 ≤ C * ∫ x in D, ‖f x‖ ^ 2 ∂μ

/-- The classes in `L²(D, μ)` that have a representative holomorphic on `D`. -/
def holSubmodule (μ : Measure V) (D : Set V) : Submodule ℂ (Lp ℂ 2 (μ.restrict D)) where
  carrier := {g | ∃ f : V → ℂ, DifferentiableOn ℂ f D ∧ (g : V → ℂ) =ᵐ[μ.restrict D] f}
  add_mem' := by
    rintro g₁ g₂ ⟨f₁, hd₁, h₁⟩ ⟨f₂, hd₂, h₂⟩
    exact ⟨f₁ + f₂, hd₁.add hd₂, (Lp.coeFn_add g₁ g₂).trans (h₁.add h₂)⟩
  zero_mem' := ⟨0, differentiableOn_const 0, Lp.coeFn_zero ℂ 2 _⟩
  smul_mem' := by
    rintro c g ⟨f, hd, h⟩
    exact ⟨c • f, hd.const_smul c, (Lp.coeFn_smul c g).trans (h.const_smul c)⟩

variable {μ : Measure V} {D : Set V}

/-- The holomorphic representative of an element of `holSubmodule μ D`. -/
noncomputable def rep (g : holSubmodule μ D) : V → ℂ := Classical.choose g.2

lemma rep_differentiableOn (g : holSubmodule μ D) : DifferentiableOn ℂ (rep g) D :=
  (Classical.choose_spec g.2).1

lemma rep_ae (g : holSubmodule μ D) :
    ((g : Lp ℂ 2 (μ.restrict D)) : V → ℂ) =ᵐ[μ.restrict D] rep g :=
  (Classical.choose_spec g.2).2

lemma rep_memLp (g : holSubmodule μ D) : MemLp (rep g) 2 (μ.restrict D) :=
  (Lp.memLp (g : Lp ℂ 2 (μ.restrict D))).ae_eq (rep_ae g)

lemma norm_sq_eq (g : holSubmodule μ D) : ‖g‖ ^ 2 = ∫ x in D, ‖rep g x‖ ^ 2 ∂μ := by
  have h1 : ‖g‖ ^ 2 =
      RCLike.re ⟪(g : Lp ℂ 2 (μ.restrict D)), (g : Lp ℂ 2 (μ.restrict D))⟫_ℂ := by
    rw [← norm_sq_eq_re_inner]; rfl
  rw [h1, L2.inner_def]
  have h2 : (∫ a, ⟪(g : Lp ℂ 2 (μ.restrict D)) a, (g : Lp ℂ 2 (μ.restrict D)) a⟫_ℂ
      ∂(μ.restrict D)) = ∫ a, ((‖rep g a‖ ^ 2 : ℝ) : ℂ) ∂(μ.restrict D) := by
    refine integral_congr_ae ?_
    filter_upwards [rep_ae g] with a ha
    rw [ha, inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [h2, integral_complex_ofReal]
  simp

lemma inner_eq (g h : holSubmodule μ D) :
    ⟪g, h⟫_ℂ = ∫ x in D, rep h x * conj (rep g x) ∂μ := by
  show ⟪(g : Lp ℂ 2 (μ.restrict D)), (h : Lp ℂ 2 (μ.restrict D))⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [rep_ae g, rep_ae h] with a ha hb
  rw [ha, hb, RCLike.inner_apply]

/-- A holomorphic `L²` function as an element of `holSubmodule μ D`. -/
noncomputable def ofFun (f : V → ℂ) (hf : DifferentiableOn ℂ f D)
    (hm : MemLp f 2 (μ.restrict D)) : holSubmodule μ D :=
  ⟨hm.toLp f, f, hf, hm.coeFn_toLp⟩

section OpenPos

variable [μ.IsOpenPosMeasure]

lemma rep_eqOn (hD : IsOpen D) {g : holSubmodule μ D} {f : V → ℂ} (hf : DifferentiableOn ℂ f D)
    (h : ((g : Lp ℂ 2 (μ.restrict D)) : V → ℂ) =ᵐ[μ.restrict D] f) : EqOn (rep g) f D :=
  Measure.eqOn_open_of_ae_eq ((rep_ae g).symm.trans h) hD (rep_differentiableOn g).continuousOn
    hf.continuousOn

lemma rep_add (hD : IsOpen D) (g₁ g₂ : holSubmodule μ D) :
    EqOn (rep (g₁ + g₂)) (rep g₁ + rep g₂) D :=
  rep_eqOn hD ((rep_differentiableOn g₁).add (rep_differentiableOn g₂))
    ((Lp.coeFn_add (g₁ : Lp ℂ 2 (μ.restrict D)) g₂).trans ((rep_ae g₁).add (rep_ae g₂)))

lemma rep_sub (hD : IsOpen D) (g₁ g₂ : holSubmodule μ D) :
    EqOn (rep (g₁ - g₂)) (rep g₁ - rep g₂) D :=
  rep_eqOn hD ((rep_differentiableOn g₁).sub (rep_differentiableOn g₂))
    ((Lp.coeFn_sub (g₁ : Lp ℂ 2 (μ.restrict D)) g₂).trans ((rep_ae g₁).sub (rep_ae g₂)))

lemma rep_smul (hD : IsOpen D) (c : ℂ) (g : holSubmodule μ D) :
    EqOn (rep (c • g)) (c • rep g) D :=
  rep_eqOn hD ((rep_differentiableOn g).const_smul c)
    ((Lp.coeFn_smul c (g : Lp ℂ 2 (μ.restrict D))).trans ((rep_ae g).const_smul c))

lemma rep_ofFun (hD : IsOpen D) {f : V → ℂ} (hf : DifferentiableOn ℂ f D)
    (hm : MemLp f 2 (μ.restrict D)) : EqOn (rep (ofFun f hf hm)) f D :=
  rep_eqOn hD hf hm.coeFn_toLp

lemma norm_ofFun_sq (hD : IsOpen D) {f : V → ℂ} (hf : DifferentiableOn ℂ f D)
    (hm : MemLp f 2 (μ.restrict D)) : ‖ofFun f hf hm‖ ^ 2 = ∫ x in D, ‖f x‖ ^ 2 ∂μ :=
  (norm_sq_eq _).trans (setIntegral_congr_fun hD.measurableSet fun x hx => by
    simp only [rep_ofFun hD hf hm hx])

/-- Linear form of the local bound: `‖g z‖ ≤ C ‖g‖` on a ball. -/
lemma exists_ball_norm_rep_le (hB : HolL2Bound μ D) {z₀ : V} (hz₀ : z₀ ∈ D) :
    ∃ r > 0, ∃ C : ℝ, 0 ≤ C ∧ ball z₀ r ⊆ D ∧
      ∀ (g : holSubmodule μ D), ∀ z ∈ ball z₀ r, ‖rep g z‖ ≤ C * ‖g‖ := by
  obtain ⟨r, hr, C, hsub, hC⟩ := hB z₀ hz₀
  have hC1 : C ≤ max C 0 := le_max_left _ _
  have hC2 : 0 ≤ max C 0 := le_max_right _ _
  refine ⟨r, hr, max C 0 + 1, by positivity, hsub, fun g z hz => ?_⟩
  have h1 := hC (rep g) (rep_differentiableOn g) (rep_memLp g) z hz
  rw [← norm_sq_eq] at h1
  have h2 : ‖rep g z‖ ^ 2 ≤ ((max C 0 + 1) * ‖g‖) ^ 2 := by
    calc ‖rep g z‖ ^ 2 ≤ C * ‖g‖ ^ 2 := h1
      _ ≤ (max C 0 + 1) ^ 2 * ‖g‖ ^ 2 := by
          gcongr
          nlinarith
      _ = ((max C 0 + 1) * ‖g‖) ^ 2 := by ring
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp h2

/-- The space of holomorphic `L²` functions is closed in `L²`. -/
theorem isClosed_holSubmodule (hD : IsOpen D) (hB : HolL2Bound μ D) :
    IsClosed (holSubmodule μ D : Set (Lp ℂ 2 (μ.restrict D))) := by
  refine IsSeqClosed.isClosed fun u g hu hug => ?_
  let U : ℕ → holSubmodule μ D := fun k => ⟨u k, hu k⟩
  let f : ℕ → V → ℂ := fun k => rep (U k)
  let F : V → ℂ := fun z => limUnder atTop fun k => f k z
  have hcau : CauchySeq u := hug.cauchySeq
  have hunif : ∀ z₀ ∈ D, ∃ r > 0, ball z₀ r ⊆ D ∧ TendstoUniformlyOn f F atTop (ball z₀ r) := by
    intro z₀ hz₀
    obtain ⟨r, hr, C, hC0, hsub, hC⟩ := exists_ball_norm_rep_le hB hz₀
    refine ⟨r, hr, hsub, ?_⟩
    have hUC : UniformCauchySeqOn f atTop (ball z₀ r) := by
      rw [Metric.uniformCauchySeqOn_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hcau (ε / (C + 1)) (by positivity)
      refine ⟨N, fun m hm k hk z hz => ?_⟩
      have h1 := hC (U m - U k) z hz
      have h2 : rep (U m - U k) z = f m z - f k z := rep_sub hD (U m) (U k) (hsub hz)
      have h3 : ‖U m - U k‖ = dist (u m) (u k) := by rw [dist_eq_norm]; rfl
      rw [h2, h3] at h1
      have h4 := hN m hm k hk
      rw [dist_eq_norm]
      calc ‖f m z - f k z‖ ≤ C * dist (u m) (u k) := h1
        _ ≤ C * (ε / (C + 1)) := by gcongr
        _ < ε := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith
    refine hUC.tendstoUniformlyOn_of_tendsto fun z hz => ?_
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hUC.cauchy_map hz)
    show Tendsto (fun k => f k z) atTop (𝓝 (limUnder atTop fun k => f k z))
    rw [ha.limUnder_eq]
    exact ha
  have hFd : DifferentiableOn ℂ F D := by
    intro z₀ hz₀
    obtain ⟨r, hr, hsub, hu⟩ := hunif z₀ hz₀
    exact (differentiableAt_of_tendstoUniformlyOn_ball hr
      (fun k => (rep_differentiableOn (U k)).mono hsub) hu).differentiableWithinAt
  refine ⟨F, hFd, ?_⟩
  obtain ⟨ns, hmono, hns⟩ := (tendstoInMeasure_of_tendsto_Lp hug).exists_seq_tendsto_ae
  have hae : ∀ᵐ x ∂(μ.restrict D), ∀ k, (u k : V → ℂ) x = f k x :=
    ae_all_iff.mpr fun k => rep_ae (U k)
  filter_upwards [hns, hae, ae_restrict_mem hD.measurableSet] with x hx1 hx2 hxD
  obtain ⟨r, hr, hsub, hu⟩ := hunif x hxD
  have h1 : Tendsto (fun i => f (ns i) x) atTop (𝓝 (F x)) :=
    (hu.tendsto_at (mem_ball_self hr)).comp hmono.tendsto_atTop
  have h2 : Tendsto (fun i => f (ns i) x) atTop (𝓝 (g x)) := by
    simpa only [hx2] using hx1
  exact tendsto_nhds_unique h2 h1

lemma exists_evCLM (hD : IsOpen D) (hB : HolL2Bound μ D) {z : V} (hz : z ∈ D) :
    ∃ φ : holSubmodule μ D →L[ℂ] ℂ, ∀ g, φ g = rep g z := by
  obtain ⟨r, hr, C, hC0, hsub, hC⟩ := exists_ball_norm_rep_le hB hz
  let l : holSubmodule μ D →ₗ[ℂ] ℂ :=
    { toFun := fun g => rep g z
      map_add' := fun g₁ g₂ => rep_add hD g₁ g₂ hz
      map_smul' := fun c g => rep_smul hD c g hz }
  exact ⟨l.mkContinuous C (fun g => hC g z (mem_ball_self hr)), fun g => rfl⟩

end OpenPos

/-- Evaluation at `z` as a continuous linear functional on `holSubmodule μ D`
(junk outside the situation of `evCLM_apply`). -/
noncomputable def evCLM (μ : Measure V) (D : Set V) (z : V) : holSubmodule μ D →L[ℂ] ℂ :=
  Classical.epsilon fun φ => ∀ g, φ g = rep g z

lemma evCLM_apply [μ.IsOpenPosMeasure] (hD : IsOpen D) (hB : HolL2Bound μ D) {z : V}
    (hz : z ∈ D) (g : holSubmodule μ D) : evCLM μ D z g = rep g z :=
  Classical.epsilon_spec (exists_evCLM hD hB hz) g

section Kernel

variable [CompleteSpace (holSubmodule μ D)]

/-- The Riesz vector of evaluation at `z`: "`K(·, z)`". -/
noncomputable def kv (μ : Measure V) (D : Set V) [CompleteSpace (holSubmodule μ D)] (z : V) :
    holSubmodule μ D :=
  (InnerProductSpace.toDual ℂ (holSubmodule μ D)).symm (evCLM μ D z)

variable [μ.IsOpenPosMeasure]

lemma inner_kv (hD : IsOpen D) (hB : HolL2Bound μ D) {z : V} (hz : z ∈ D)
    (g : holSubmodule μ D) : ⟪kv μ D z, g⟫_ℂ = rep g z := by
  rw [kv, InnerProductSpace.toDual_symm_apply, evCLM_apply hD hB hz]

lemma rep_kv_self (hD : IsOpen D) (hB : HolL2Bound μ D) {z : V} (hz : z ∈ D) :
    rep (kv μ D z) z = ((‖kv μ D z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← inner_kv hD hB hz, inner_self_eq_norm_sq_to_K]
  norm_cast

lemma norm_rep_kv_sq_le (hD : IsOpen D) (hB : HolL2Bound μ D) {z w : V} (hw : w ∈ D) :
    ‖rep (kv μ D z) w‖ ^ 2 ≤ ‖kv μ D w‖ ^ 2 * ‖kv μ D z‖ ^ 2 := by
  rw [← inner_kv hD hB hw, ← mul_pow]
  gcongr
  exact norm_inner_le_norm _ _

/-- `‖kv z‖²` is the maximum of `|f z|²` over holomorphic `f` with `∫_D |f|² ≤ 1`. -/
theorem isGreatest_norm_kv_sq (hD : IsOpen D) (hB : HolL2Bound μ D) {z : V} (hz : z ∈ D) :
    IsGreatest {r : ℝ | ∃ f : V → ℂ, DifferentiableOn ℂ f D ∧ MemLp f 2 (μ.restrict D) ∧
      (∫ x in D, ‖f x‖ ^ 2 ∂μ) ≤ 1 ∧ r = ‖f z‖ ^ 2} (‖kv μ D z‖ ^ 2) := by
  constructor
  · by_cases h0 : kv μ D z = 0
    · exact ⟨0, differentiableOn_const 0, MemLp.zero, by simp, by simp [h0]⟩
    · have hpos : 0 < ‖kv μ D z‖ := norm_pos_iff.mpr h0
      obtain ⟨g, hgdef⟩ : ∃ g : holSubmodule μ D, g = ((‖kv μ D z‖ : ℂ))⁻¹ • kv μ D z :=
        ⟨_, rfl⟩
      have hg : ‖g‖ = 1 := by
        rw [hgdef, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          inv_mul_cancel₀ hpos.ne']
      refine ⟨rep g, rep_differentiableOn g, rep_memLp g, ?_, ?_⟩
      · rw [← norm_sq_eq, hg]; norm_num
      · rw [hgdef, rep_smul hD _ _ hz, Pi.smul_apply, rep_kv_self hD hB hz, smul_eq_mul, norm_mul,
          norm_inv, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hpos.le,
          Real.norm_of_nonneg (by positivity)]
        field_simp
  · rintro _ ⟨f, hf, hm, hint, rfl⟩
    have h1 : ‖ofFun f hf hm‖ ≤ 1 := by
      have h := norm_ofFun_sq hD hf hm
      rw [← h] at hint
      exact (sq_le_one_iff₀ (norm_nonneg _)).mp hint
    rw [← rep_ofFun hD hf hm hz, ← inner_kv hD hB hz]
    calc ‖⟪kv μ D z, ofFun f hf hm⟫_ℂ‖ ^ 2 ≤ (‖kv μ D z‖ * ‖ofFun f hf hm‖) ^ 2 := by
          gcongr; exact norm_inner_le_norm _ _
      _ ≤ (‖kv μ D z‖ * 1) ^ 2 := by gcongr
      _ = ‖kv μ D z‖ ^ 2 := by ring

end Kernel

end CConvexGromov.Standard.BergmanReproducing

