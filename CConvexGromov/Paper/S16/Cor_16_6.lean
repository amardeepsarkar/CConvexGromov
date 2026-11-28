import CConvexGromov.Cited.Gagliardo
import CConvexGromov.Cited.NpzBergmanKernel
import CConvexGromov.Cited.NpzBergmanMetric
import CConvexGromov.Cited.BergmanReproducing
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.API.Bergman
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Paper.S09.Thm_9_1
import CConvexGromov.Paper.S10.Lem_10_2
import CConvexGromov.Paper.S14.Thm_14_1
import CConvexGromov.Paper.S15.Lem_15_4
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Corollary 16.6: Local Formulation

Paper, §16.3, Corollary 16.6 (`[cor:local]`): on a bounded `ℂ`-convex domain `D ⋐ ℂⁿ` (`n ≥ 2`),
if near a boundary point `p ∈ ∂D` the directional radii satisfy `r_D(z; v) ≤ C_p δ_D(z)^{1/m_p}`
(`m_p ≥ 2`) on `U ∩ D ∩ {δ_D < t₀}`, then:
(i) for every `a > 0` there are a neighborhood `U' ⊆ U` of `p` and `C > 0` such that the local
 weighted `L²` estimate holds on `U' ∩ D` in every degree `1 ≤ q' ≤ n`;
(ii) if `∂D` is Lipschitz near `p`, then every `0 < s < 1 / m_p` is a local subelliptic gain near
 `p` in degree `1` (`‖u‖²_{H^s(D)} ≤ C_s Q_D(u)` for `u ∈ 𝒱_1(D)` supported in `V ∩ cl(D)`).
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped Topology NNReal ENNReal ContDiff InnerProductSpace

section Cor166Part1Helpers

private lemma continuousOn_ell_Ioo (t₀ : ℝ) : ContinuousOn ell (Set.Ioo 0 t₀) := by
  unfold ell
  exact (continuousOn_const.div continuousOn_id fun _ ht => ht.1.ne').log
    fun _ ht => div_ne_zero (Real.exp_pos 1).ne' ht.1.ne'

private lemma power_profile_contDiffOn {L₀ : ℝ} (hL₀ : 0 < L₀) (p : ℝ) :
    ContDiffOn ℝ 1 (fun t : ℝ => t ^ p) (Set.Ici L₀) :=
  fun _ ht => (Real.contDiffAt_rpow_const_of_ne (lt_of_lt_of_le hL₀ ht).ne').contDiffWithinAt

private lemma power_profile_antitoneOn {L₀ a : ℝ} (hL₀ : 0 < L₀) (ha : 0 < a) :
    AntitoneOn (fun t : ℝ => t ^ (-(1 + a))) (Set.Ici L₀) := by
  intro t₁ ht₁ _ _ h12
  exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le hL₀ ht₁) h12 (by linarith)

private lemma power_profile_integrableOn {L₀ a : ℝ} (hL₀ : 0 < L₀) (ha : 0 < a) :
    MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-(1 + a))) (Set.Ici L₀) MeasureTheory.volume :=
  (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + a) < -1) (half_pos hL₀)).mono_set
    fun _ ht => lt_of_lt_of_le (half_lt_self hL₀) ht

private lemma power_profile_derivWithin {L₀ a A : ℝ} (hL₀ : 0 < L₀) (hA : 0 < A)
    (hL₀_bound : 2 * (1 + a) * A ≤ L₀) :
    ∀ t ∈ Set.Ici L₀,
      -derivWithin (fun s : ℝ => s ^ (-(1 + a))) (Set.Ici L₀) t ≤
        t ^ (-(1 + a)) / (2 * A) := by
  intro t ht
  have ht_pos : 0 < t := lt_of_lt_of_le hL₀ ht
  have ht_bound : 2 * (1 + a) * A ≤ t := hL₀_bound.trans ht
  have hderiv : derivWithin (fun s : ℝ => s ^ (-(1 + a))) (Set.Ici L₀) t =
      -(1 + a) * t ^ (-(1 + a) - 1) :=
    ((Real.hasDerivAt_rpow_const (p := -(1 + a)) (Or.inl ht_pos.ne')).hasDerivWithinAt).derivWithin
      (uniqueDiffOn_Ici L₀ t ht)
  rw [hderiv]
  have hsub : t ^ (-(1 + a) - 1) = t ^ (-(1 + a)) / t := by
    rw [Real.rpow_sub ht_pos, Real.rpow_one]
  rw [hsub]
  have hdiv : (1 + a) / t ≤ 1 / (2 * A) := by
    rw [div_le_div_iff₀ ht_pos (by positivity)]
    linarith
  have hg_nn : 0 ≤ t ^ (-(1 + a)) := (Real.rpow_pos_of_pos ht_pos _).le
  calc -(-(1 + a) * (t ^ (-(1 + a)) / t))
      = t ^ (-(1 + a)) * ((1 + a) / t) := by ring
    _ ≤ t ^ (-(1 + a)) * (1 / (2 * A)) := mul_le_mul_of_nonneg_left hdiv hg_nn
    _ = t ^ (-(1 + a)) / (2 * A) := by ring

private lemma logBergman_bdd_below {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) :
    ∃ B₀ : ℝ, ∀ z ∈ D, B₀ ≤ Real.log (bergmanKernelDiag D z) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun _ hz => False.elim hz⟩
  · have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
    obtain ⟨R, hsubR⟩ := hb.subset_closedBall (0 : Cn n)
    have hvol_lt_top : volume D < ⊤ :=
      (measure_mono hsubR).trans_lt (isCompact_closedBall (0 : Cn n) R).measure_lt_top
    have hvol_pos : 0 < volume D := hD.measure_pos volume ⟨z₀, hz₀⟩
    have hreal_pos : 0 < volume.real D := ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
    refine ⟨Real.log ((volume.real D)⁻¹), fun z hz => ?_⟩
    exact Real.log_le_log (inv_pos.mpr hreal_pos) (inv_measureReal_le_bergmanKernelDiag hD hb hz)

private lemma logBergman_upper_ell {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {t₀' : ℝ} (ht₀' : t₀' ≤ 1) :
    ∃ C : ℝ, ∀ x ∈ {x : Cn n | x ∈ D ∧ bdist D x < t₀'},
      Real.log (bergmanKernelDiag D x) ≤ C * ell (bdist D x) := by
  let C_const : ℝ := ((n : ℝ) / Real.pi) ^ n
  refine ⟨|Real.log C_const| + 2 * (n : ℝ), fun x hx => ?_⟩
  have hxD : x ∈ D := hx.1
  have hbd_pos : 0 < bdist D x := bdist_pos_of_isBounded hn hD hb hxD
  have hbd_le_one : bdist D x ≤ 1 := hx.2.le.trans ht₀'
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨R, hsubR⟩ := hb.subset_closedBall (0 : Cn n)
  have hvol_lt_top : volume D < ⊤ :=
    (measure_mono hsubR).trans_lt (isCompact_closedBall (0 : Cn n) R).measure_lt_top
  have hvol_pos : 0 < volume D := hD.measure_pos volume ⟨x, hxD⟩
  have hreal_pos : 0 < volume.real D := ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  have hK_pos : 0 < bergmanKernelDiag D x :=
    (inv_pos.mpr hreal_pos).trans_le (inv_measureReal_le_bergmanKernelDiag hD hb hxD)
  have hC_pos : 0 < C_const := pow_pos (div_pos (Nat.cast_pos.mpr hn) Real.pi_pos) n
  have hrpow_pos : 0 < (bdist D x) ^ (-2 * (n : ℝ)) := Real.rpow_pos_of_pos hbd_pos _
  have hK_le : bergmanKernelDiag D x ≤ C_const * (bdist D x) ^ (-2 * (n : ℝ)) :=
    bergmanKernelDiag_le_const_mul_bdist_rpow hn hD hb hxD
  have hlog_le : Real.log (bergmanKernelDiag D x) ≤
      Real.log C_const + (-2 * (n : ℝ)) * Real.log (bdist D x) := by
    calc Real.log (bergmanKernelDiag D x)
        ≤ Real.log (C_const * (bdist D x) ^ (-2 * (n : ℝ))) := Real.log_le_log hK_pos hK_le
      _ = Real.log C_const + Real.log ((bdist D x) ^ (-2 * (n : ℝ))) :=
          Real.log_mul hC_pos.ne' hrpow_pos.ne'
      _ = Real.log C_const + (-2 * (n : ℝ)) * Real.log (bdist D x) := by
          rw [Real.log_rpow hbd_pos]
  have hell_ge_one : 1 ≤ ell (bdist D x) := one_le_ell hbd_pos hbd_le_one
  have hneg_log_le : -Real.log (bdist D x) ≤ ell (bdist D x) := by
    rw [ell_eq_one_sub_log hbd_pos]
    linarith
  have hterm1 : Real.log C_const ≤ |Real.log C_const| * ell (bdist D x) := by
    calc Real.log C_const
        ≤ |Real.log C_const| := le_abs_self _
      _ = |Real.log C_const| * 1 := (mul_one _).symm
      _ ≤ |Real.log C_const| * ell (bdist D x) :=
          mul_le_mul_of_nonneg_left hell_ge_one (abs_nonneg _)
  have hterm2 : (-2 * (n : ℝ)) * Real.log (bdist D x) ≤ (2 * (n : ℝ)) * ell (bdist D x) := by
    have hn_nn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    calc (-2 * (n : ℝ)) * Real.log (bdist D x)
        = (2 * (n : ℝ)) * (-Real.log (bdist D x)) := by ring
      _ ≤ (2 * (n : ℝ)) * ell (bdist D x) := mul_le_mul_of_nonneg_left hneg_log_le hn_nn
  linarith

private lemma locallyIntegrableOn_of_continuousOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℝ} (hf : ContinuousOn f U) :
    LocallyIntegrableOn f U MeasureTheory.volume := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  exact ⟨Metric.closedBall x r,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hr),
    (hf.mono hsub).integrableOn_compact (isCompact_closedBall x r)⟩

private lemma sum_sq_le_sq_sum_of_nonneg {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) :
    (∑ i ∈ s, (f i) ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∑ i ∈ s, f i :=
      Finset.sum_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hih : (∑ i ∈ s, (f i) ^ 2) ≤ (∑ i ∈ s, f i) ^ 2 :=
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    nlinarith

private lemma bergmanMetricSq_ge_of_dirRadius_le {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {c_n : ℝ} (hc_n : 0 < c_n)
    (hβ_lower : ∀ z ∈ D, ∀ u : Fin n → Cn n, IsMinimalBasisAt D z u → ∀ v : Cn n,
      c_n * (∑ j : Fin n, ‖⟪u j, v⟫_ℂ‖ / minimalBasisRadii D z u j) ≤ bergmanMetric D z v)
    {z : Cn n} (hz : z ∈ D) {M : ℝ} (hM_pos : 0 < M)
    (hdir_le : ∀ w : Cn n, w ≠ 0 → dirRadius D z w ≤ M) (v : Cn n) :
    (c_n ^ 2 * M ^ (-2 : ℝ)) * ‖v‖ ^ 2 ≤ bergmanMetricSq D z v := by
  obtain ⟨u, hu⟩ := exists_isMinimalBasisAt hD hb hz
  have hτ_pos : ∀ k : Fin n, 0 < minimalBasisRadii D z u k :=
    minimalBasisRadii_pos hn hD hb hz hu
  have hτ_le : ∀ k : Fin n, minimalBasisRadii D z u k ≤ M := fun k => by
    have huk_ne : u k ≠ 0 := norm_ne_zero_iff.mp (hu.1.1 k ▸ one_ne_zero)
    exact hdir_le (u k) huk_ne
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let bas := basisOfOrthonormalOfCardEqFinrank hu.1 (by simp [Cn])
  let b : OrthonormalBasis (Fin n) ℂ (Cn n) :=
    bas.toOrthonormalBasis (by simpa [bas] using hu.1)
  have hparseval : ∑ k : Fin n, ‖⟪u k, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 := by
    simpa [b, bas] using b.sum_sq_norm_inner_right v
  have hsum_nn : 0 ≤ ∑ k : Fin n, ‖⟪u k, v⟫_ℂ‖ / minimalBasisRadii D z u k :=
    Finset.sum_nonneg fun k _ => div_nonneg (norm_nonneg _) (hτ_pos k).le
  have h1 := hβ_lower z hz u hu v
  have hsq : (c_n * ∑ k : Fin n, ‖⟪u k, v⟫_ℂ‖ / minimalBasisRadii D z u k) ^ 2 ≤
      bergmanMetric D z v ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hc_n.le hsum_nn) h1 2
  rw [bergmanMetric, Real.sq_sqrt (bergmanMetricSq_nonneg D z v), mul_pow] at hsq
  have hsum_sq : (∑ k : Fin n, ‖⟪u k, v⟫_ℂ‖ ^ 2 / (minimalBasisRadii D z u k) ^ 2) ≤
      (∑ k : Fin n, ‖⟪u k, v⟫_ℂ‖ / minimalBasisRadii D z u k) ^ 2 := by
    simpa [div_pow] using sum_sq_le_sq_sum_of_nonneg Finset.univ
      (fun k => ‖⟪u k, v⟫_ℂ‖ / minimalBasisRadii D z u k)
      (fun k _ => div_nonneg (norm_nonneg _) (hτ_pos k).le)
  have hdiv_le : ‖v‖ ^ 2 / M ^ 2 ≤
      ∑ k : Fin n, ‖⟪u k, v⟫_ℂ‖ ^ 2 / (minimalBasisRadii D z u k) ^ 2 := by
    rw [← hparseval, Finset.sum_div]
    refine Finset.sum_le_sum fun k _ => ?_
    exact div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos (hτ_pos k))
      (pow_le_pow_left₀ (hτ_pos k).le (hτ_le k) 2)
  have hrpow_M : M ^ (-2 : ℝ) * ‖v‖ ^ 2 = ‖v‖ ^ 2 / M ^ 2 := by
    rw [Real.rpow_neg hM_pos.le, Real.rpow_two, inv_mul_eq_div]
  calc (c_n ^ 2 * M ^ (-2 : ℝ)) * ‖v‖ ^ 2
      = c_n ^ 2 * (M ^ (-2 : ℝ) * ‖v‖ ^ 2) := by ring
    _ = c_n ^ 2 * (‖v‖ ^ 2 / M ^ 2) := by rw [hrpow_M]
    _ ≤ c_n ^ 2 * ∑ k : Fin n, ‖⟪u k, v⟫_ℂ‖ ^ 2 / (minimalBasisRadii D z u k) ^ 2 :=
        mul_le_mul_of_nonneg_left hdiv_le (sq_nonneg c_n)
    _ ≤ c_n ^ 2 * (∑ k : Fin n, ‖⟪u k, v⟫_ℂ‖ / minimalBasisRadii D z u k) ^ 2 :=
        mul_le_mul_of_nonneg_left hsum_sq (sq_nonneg c_n)
    _ ≤ bergmanMetricSq D z v := hsq

end Cor166Part1Helpers

/-- Corollary 16.6, part (i) (local weighted `L²` estimate): under a local directional power bound
`r_D(z; v) ≤ C_p δ_D(z)^{1/m_p}` (`m_p ≥ 2`) on `U ∩ D ∩ {δ_D < t₀}` near `p ∈ ∂D`, for every
`a > 0` there exist a neighborhood `U' ⊆ U` of `p` and `C > 0` such that in every degree
`0 ≤ q' < n` and for every `u ∈ 𝒱_{q'+1}(D)`, the weighted `L²` integrand on `U' ∩ D` is
integrable and bounded by `C Q_D(u)`. -/
theorem cor_16_6_1 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsCConvex D)
    (p : Cn n) (hp : p ∈ frontier D) (U : Set (Cn n)) (hU : U ∈ 𝓝 p)
    (m_p C_p t₀ : ℝ) (hm : 2 ≤ m_p) (hC : 0 < C_p) (ht₀ : 0 < t₀)
    (hdir : ∀ z ∈ U ∩ D, bdist D z < t₀ → ∀ v : Cn n, v ≠ 0 →
      dirRadius D z v ≤ C_p * (bdist D z) ^ (1 / m_p)) :
    ∀ a : ℝ, 0 < a →
      ∃ U' ∈ 𝓝 p, U' ⊆ U ∧ ∃ C : ℝ, 0 < C ∧
        ∀ q' : ℕ, q' < n → ∀ u : L2Form n (q' + 1), InV D u →
          MeasureTheory.IntegrableOn
            (fun x =>
              (bdist D x) ^ (-2 / m_p) * (ell (bdist D x)) ^ (-1 - a) *
                (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2))
            (U' ∩ D) MeasureTheory.volume ∧
          (∫ x in U' ∩ D,
            (bdist D x) ^ (-2 / m_p) * (ell (bdist D x)) ^ (-1 - a) *
              (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)) ≤
            C * Qform D u := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hD_open : IsOpen D := hD.1.1
  have hm_pos : 0 < m_p := by linarith
  intro a ha
  obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU
  let r₁ : ℝ := min (r₀ / 2) (min (t₀ / 2) (1 / 2))
  have hr₁_pos : 0 < r₁ := lt_min (half_pos hr₀_pos) (lt_min (half_pos ht₀) (by norm_num))
  have hr₁_lt_r₀ : r₁ < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀_pos)
  have hr₁_lt_t₀ : r₁ < t₀ :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self ht₀)
  have hr₁_le_half : r₁ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hr₁_lt_one : r₁ < 1 := hr₁_le_half.trans_lt (by norm_num)
  let U' : Set (Cn n) := Metric.ball p (r₁ / 2)
  have hU'_nhds : U' ∈ 𝓝 p := Metric.ball_mem_nhds p (half_pos hr₁_pos)
  have hball_r₁_sub_U : Metric.ball p r₁ ⊆ U :=
    (Metric.ball_subset_ball hr₁_lt_r₀.le).trans hr₀_sub
  have hU'_sub_r₁ : U' ⊆ Metric.ball p r₁ := Metric.ball_subset_ball (half_lt_self hr₁_pos).le
  have hU'_sub_U : U' ⊆ U := hU'_sub_r₁.trans hball_r₁_sub_U
  -- Bergman exhaustion `Ψ = log K_D` and bounded attenuated weight `lam`
  obtain ⟨a_n, ha_n, hK_npz⟩ := Cited.npz_bergmanKernel_lower n hn1
  obtain ⟨c_n, _, hc_n, _, hβ_npz⟩ := Cited.npz_bergmanMetric_equiv n hn1
  obtain ⟨A, hA, hsbg_all⟩ := lem_15_4 n
  have hrep := Cited.bergmanKernel_reproducing D hD_open hb
  have hpc : IsPseudoconvex D :=
    isPseudoconvex_of_bergmanKernel_lower hn1 hD_open hb hrep.2.1 ha_n (hK_npz D hb hD)
  let Ψ : Cn n → ℝ := fun z => Real.log (bergmanKernelDiag D z)
  have hΨ_c2 : ContDiffOn ℝ 2 Ψ D := hrep.1.of_le (by simp)
  have hΨ_psh : IsContinuousPSH D Ψ := hrep.2.1
  have hΨ_levi_eq : ∀ z ∈ D, ∀ v : Cn n, leviFormVec Ψ z v = bergmanMetricSq D z v := hrep.2.2.1
  have hsbg : ∀ z ∈ D, ∀ v : Cn n, ‖dFormReal Ψ z v‖ ^ 2 ≤ A * leviFormVec Ψ z v := by
    intro z hz v
    rw [hΨ_levi_eq z hz v]
    exact (hsbg_all D hb hD).2.2 z hz v
  obtain ⟨B₀, hB₀⟩ := logBergman_bdd_below hD_open hb
  obtain ⟨C₀, hC₀⟩ := logBergman_upper_ell hn1 hD_open hb (le_rfl : (1 : ℝ) ≤ 1)
  let L₀ : ℝ := max 1 (2 * (1 + a) * A)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let B : ℝ := max (L₀ - B₀) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hL_lower : ∀ z ∈ D, L₀ ≤ B + Ψ z := fun z hz => by
    have := hB₀ z hz
    have : L₀ - B₀ ≤ B := le_max_left _ _
    linarith
  let C_ell : ℝ := B + max C₀ 1
  have hC_ell_ge_one : 1 ≤ C_ell := by
    have : (1 : ℝ) ≤ max C₀ 1 := le_max_right _ _
    dsimp [C_ell]; linarith
  have hC_ell_pos : 0 < C_ell := zero_lt_one.trans_le hC_ell_ge_one
  have hL_upper : ∀ x ∈ {x : Cn n | x ∈ D ∧ bdist D x < 1},
      B + Ψ x ≤ C_ell * ell (bdist D x) := by
    intro x hx
    have hbd_pos : 0 < bdist D x := bdist_pos_of_isBounded hn1 hD_open hb hx.1
    have hell_ge : 1 ≤ ell (bdist D x) := one_le_ell hbd_pos hx.2.le
    have h1 : B ≤ B * ell (bdist D x) := by nlinarith
    have h2 : Ψ x ≤ max C₀ 1 * ell (bdist D x) :=
      (hC₀ x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans hell_ge))
    dsimp [C_ell]
    linarith
  -- Dummy positive global Hessian lower bound on `{x ∈ D : bdist D x < 1}` to invoke `thm_14_1_weight`
  let M_glob : ℝ := Metric.diam D + 1
  have hM_glob_pos : 0 < M_glob := by linarith [Metric.diam_nonneg (s := D)]
  let c_glob : ℝ := c_n ^ 2 * M_glob ^ (-2 : ℝ)
  have hc_glob_pos : 0 < c_glob := mul_pos (sq_pos_of_pos hc_n) (Real.rpow_pos_of_pos hM_glob_pos _)
  have hΨ_hess_glob : HessGeOn (q := 0) {x : Cn n | x ∈ D ∧ bdist D x < 1} Ψ
      (fun _ => c_glob * (1 : ℝ) ^ (-2 : ℝ)) := by
    have hU₀_open : IsOpen {x : Cn n | x ∈ D ∧ bdist D x < 1} :=
      hD_open.inter (isOpen_lt (continuous_bdist D) continuous_const)
    have h_raw := hessGeOn_of_leviFormVec_ge (q := 0)
      (a := fun _ => c_glob * (1 : ℝ) ^ (-2 : ℝ)) hU₀_open
      (hΨ_c2.mono fun _ hx => hx.1) continuousOn_const fun z hz v => by
        rw [Real.one_rpow, mul_one, hΨ_levi_eq z hz.1 v]
        exact bergmanMetricSq_ge_of_dirRadius_le hn1 hD_open hb hc_n
          (fun w hw u hu wv => (hβ_npz D hb hD w hw u hu wv).1) hz.1 hM_glob_pos
          (fun w hw => (dirRadius_le_diam_of_bounded hb hz.1 hw).trans (by dsimp [M_glob]; linarith)) v
    simpa using h_raw
  let g : ℝ → ℝ := fun t => t ^ (-(1 + a))
  obtain ⟨lam, hlam_c2, _, hlam_bdd, hlam_levi, _, _⟩ :=
    thm_14_1_weight D hb hpc Ψ hΨ_c2 hΨ_psh A hA hsbg 0 hn0
      B L₀ c_glob C_ell 1 hc_glob_pos zero_lt_one hL_lower ell (fun _ => 1)
      (continuousOn_ell_Ioo 1) (fun t ht => one_le_ell ht.1 ht.2.le)
      continuousOn_const (fun _ _ => zero_lt_one) hΨ_hess_glob hL_upper g
      (power_profile_contDiffOn hL₀_pos (-(1 + a)))
      (fun t ht => Real.rpow_pos_of_pos (lt_of_lt_of_le hL₀_pos ht) _)
      (power_profile_antitoneOn hL₀_pos ha)
      (power_profile_integrableOn hL₀_pos ha)
      (power_profile_derivWithin hL₀_pos hA (le_max_right _ _))
  -- Pointwise local Levi lower bound on `Metric.ball p r₁ ∩ D`
  let c_loc : ℝ := (1 / 2 : ℝ) * C_ell ^ (-(1 + a)) * (c_n ^ 2 * C_p ^ (-2 : ℝ))
  have hc_loc_pos : 0 < c_loc := by
    have : 0 < C_ell ^ (-(1 + a)) := Real.rpow_pos_of_pos hC_ell_pos _
    have : 0 < C_p ^ (-2 : ℝ) := Real.rpow_pos_of_pos hC _
    dsimp [c_loc]; positivity
  have hlevi_loc : ∀ z ∈ Metric.ball p r₁ ∩ D, ∀ v : Cn n,
      c_loc * (bdist D z) ^ (-2 / m_p) * (ell (bdist D z)) ^ (-1 - a) * ‖v‖ ^ 2 ≤
        leviFormVec lam z v := by
    intro z ⟨hz_ball, hzD⟩ v
    have hbd_pos : 0 < bdist D z := bdist_pos_of_isBounded hn1 hD_open hb hzD
    have hbd_lt_r₁ : bdist D z < r₁ :=
      (bdist_le_dist_of_mem_frontier z hp).trans_lt (Metric.mem_ball.mp hz_ball)
    have hbd_lt_one : bdist D z < 1 := hbd_lt_r₁.trans hr₁_lt_one
    have hbd_lt_t₀ : bdist D z < t₀ := hbd_lt_r₁.trans hr₁_lt_t₀
    have hzU : z ∈ U ∩ D := ⟨hball_r₁_sub_U hz_ball, hzD⟩
    let Mz : ℝ := C_p * (bdist D z) ^ (1 / m_p)
    have hMz_pos : 0 < Mz := mul_pos hC (Real.rpow_pos_of_pos hbd_pos _)
    have hβ_z : (c_n ^ 2 * Mz ^ (-2 : ℝ)) * ‖v‖ ^ 2 ≤ leviFormVec Ψ z v := by
      rw [hΨ_levi_eq z hzD v]
      exact bergmanMetricSq_ge_of_dirRadius_le hn1 hD_open hb hc_n
        (fun w hw u hu wv => (hβ_npz D hb hD w hw u hu wv).1) hzD hMz_pos
        (hdir z hzU hbd_lt_t₀) v
    have hMz_rpow : Mz ^ (-2 : ℝ) = C_p ^ (-2 : ℝ) * (bdist D z) ^ (-2 / m_p) := by
      dsimp [Mz]
      rw [Real.mul_rpow hC.le (Real.rpow_pos_of_pos hbd_pos _).le,
        ← Real.rpow_mul hbd_pos.le]
      congr 2
      ring
    have hell_ge : 1 ≤ ell (bdist D z) := one_le_ell hbd_pos hbd_lt_one.le
    have hell_pos : 0 < ell (bdist D z) := zero_lt_one.trans_le hell_ge
    have hg_ge : C_ell ^ (-(1 + a)) * (ell (bdist D z)) ^ (-1 - a) ≤ g (B + Ψ z) := by
      have hup : B + Ψ z ≤ C_ell * ell (bdist D z) := hL_upper z ⟨hzD, hbd_lt_one⟩
      have hlow : L₀ ≤ B + Ψ z := hL_lower z hzD
      have hanti : g (C_ell * ell (bdist D z)) ≤ g (B + Ψ z) :=
        power_profile_antitoneOn hL₀_pos ha hlow (hlow.trans hup) hup
      have hsplit : g (C_ell * ell (bdist D z)) =
          C_ell ^ (-(1 + a)) * (ell (bdist D z)) ^ (-1 - a) := by
        dsimp [g]
        rw [Real.mul_rpow hC_ell_pos.le hell_pos.le]
        congr 2
        ring
      rwa [hsplit] at hanti
    have hΨ_nn : 0 ≤ leviFormVec Ψ z v :=
      (mul_nonneg (mul_pos (sq_pos_of_pos hc_n) (Real.rpow_pos_of_pos hMz_pos _)).le
        (sq_nonneg ‖v‖)).trans hβ_z
    calc c_loc * (bdist D z) ^ (-2 / m_p) * (ell (bdist D z)) ^ (-1 - a) * ‖v‖ ^ 2
        = (1 / 2 : ℝ) * (C_ell ^ (-(1 + a)) * (ell (bdist D z)) ^ (-1 - a)) *
            ((c_n ^ 2 * Mz ^ (-2 : ℝ)) * ‖v‖ ^ 2) := by
          rw [hMz_rpow]
          dsimp [c_loc]
          ring
      _ ≤ (1 / 2 : ℝ) * g (B + Ψ z) * leviFormVec Ψ z v := by
          have hg_lhs_nn : 0 ≤ C_ell ^ (-(1 + a)) * (ell (bdist D z)) ^ (-1 - a) :=
            mul_nonneg (Real.rpow_pos_of_pos hC_ell_pos _).le (Real.rpow_pos_of_pos hell_pos _).le
          have h1 : (C_ell ^ (-(1 + a)) * (ell (bdist D z)) ^ (-1 - a)) *
                ((c_n ^ 2 * Mz ^ (-2 : ℝ)) * ‖v‖ ^ 2) ≤
              g (B + Ψ z) * leviFormVec Ψ z v :=
            mul_le_mul hg_ge hβ_z
              (mul_nonneg (mul_pos (sq_pos_of_pos hc_n) (Real.rpow_pos_of_pos hMz_pos _)).le
                (sq_nonneg ‖v‖))
              (hg_lhs_nn.trans hg_ge)
          linarith
      _ ≤ leviFormVec lam z v := hlam_levi z hzD v
  -- Continuous radial cutoff `ψ` equal to `1` on `U' = B(p, r₁/2)` and `0` outside `B(p, 3r₁/4)`
  let ψ : Cn n → ℝ := fun x => max 0 (min 1 (3 - 4 * dist x p / r₁))
  have hψ_cont : Continuous ψ :=
    continuous_const.max (continuous_const.min
      (continuous_const.sub ((continuous_const.mul (continuous_id.dist continuous_const)).div_const r₁)))
  have hψ_nonneg : ∀ x, 0 ≤ ψ x := fun _ => le_max_left _ _
  have hψ_le_one : ∀ x, ψ x ≤ 1 := fun _ => max_le zero_le_one (min_le_left _ _)
  have hψ_eq_one : ∀ x ∈ U', ψ x = 1 := fun x hx => by
    have hdx : dist x p < r₁ / 2 := Metric.mem_ball.mp hx
    have hge1 : 1 ≤ 3 - 4 * dist x p / r₁ := by
      have : 4 * dist x p < 2 * r₁ := by linarith
      have : 4 * dist x p / r₁ < 2 := (div_lt_iff₀ hr₁_pos).mpr this
      linarith
    simp [ψ, min_eq_left hge1]
  have hψ_eq_zero : ∀ x, 3 * r₁ / 4 ≤ dist x p → ψ x = 0 := fun x hdx => by
    have hle0 : 3 - 4 * dist x p / r₁ ≤ 0 := by
      have : 3 * r₁ ≤ 4 * dist x p := by linarith
      have : (3 : ℝ) ≤ 4 * dist x p / r₁ := (le_div_iff₀ hr₁_pos).mpr this
      linarith
    simp [ψ, min_eq_right (hle0.trans zero_le_one), max_eq_left hle0]
  let w_loc : Cn n → ℝ := fun x =>
    (bdist D x) ^ (-2 / m_p) * (ell (bdist D x)) ^ (-1 - a)
  let a_glob : Cn n → ℝ := fun x => ψ x * c_loc * w_loc x
  have hw_loc_cont : ContinuousOn w_loc (Metric.ball p r₁ ∩ D) := by
    have hbd_cont : ContinuousOn (bdist D) (Metric.ball p r₁ ∩ D) := (continuous_bdist D).continuousOn
    have hbd_pos_on : ∀ x ∈ Metric.ball p r₁ ∩ D, 0 < bdist D x :=
      fun _ hx => bdist_pos_of_isBounded hn1 hD_open hb hx.2
    have hell_pos_on : ∀ x ∈ Metric.ball p r₁ ∩ D, 0 < ell (bdist D x) := fun x hx => by
      have hlt1 : bdist D x < 1 :=
        ((bdist_le_dist_of_mem_frontier x hp).trans_lt (Metric.mem_ball.mp hx.1)).trans hr₁_lt_one
      exact zero_lt_one.trans_le (one_le_ell (hbd_pos_on x hx) hlt1.le)
    have hrpow1 : ContinuousOn (fun x => (bdist D x) ^ (-2 / m_p)) (Metric.ball p r₁ ∩ D) :=
      hbd_cont.rpow_const fun x hx => Or.inl (hbd_pos_on x hx).ne'
    have hell_cont : ContinuousOn (fun x => ell (bdist D x)) (Metric.ball p r₁ ∩ D) := by
      unfold ell
      exact (continuousOn_const.div hbd_cont fun x hx => (hbd_pos_on x hx).ne').log
        fun x hx => (div_pos (Real.exp_pos 1) (hbd_pos_on x hx)).ne'
    have hrpow2 : ContinuousOn (fun x => (ell (bdist D x)) ^ (-1 - a)) (Metric.ball p r₁ ∩ D) :=
      hell_cont.rpow_const fun x hx => Or.inl (hell_pos_on x hx).ne'
    exact hrpow1.mul hrpow2
  have ha_glob_cont : ContinuousOn a_glob D := by
    intro x hxD
    by_cases hlt : dist x p < r₁
    · have hopen1 : IsOpen (Metric.ball p r₁ ∩ D) := Metric.isOpen_ball.inter hD_open
      have hc1 : ContinuousOn a_glob (Metric.ball p r₁ ∩ D) :=
        ((hψ_cont.continuousOn.mul continuousOn_const).mul hw_loc_cont)
      exact (hc1.continuousAt (hopen1.mem_nhds ⟨hlt, hxD⟩)).continuousWithinAt
    · have hgt : 3 * r₁ / 4 < dist x p := by push Not at hlt; linarith
      let W : Set (Cn n) := {y : Cn n | 3 * r₁ / 4 < dist y p}
      have hW_open : IsOpen W := isOpen_lt continuous_const (continuous_id.dist continuous_const)
      have ha_zero_W : ∀ y ∈ W, a_glob y = 0 := fun y hy => by
        dsimp [a_glob]
        rw [hψ_eq_zero y (le_of_lt hy), zero_mul, zero_mul]
      have hc0 : ContinuousAt a_glob x :=
        continuousAt_const.congr (Filter.eventuallyEq_of_mem (hW_open.mem_nhds hgt) ha_zero_W).symm
      exact hc0.continuousWithinAt
  have hw_loc_nn_ball : ∀ x ∈ Metric.ball p r₁ ∩ D, 0 ≤ w_loc x := fun x hx => by
    have hbd_pos : 0 < bdist D x := bdist_pos_of_isBounded hn1 hD_open hb hx.2
    have hlt1 : bdist D x < 1 :=
      ((bdist_le_dist_of_mem_frontier x hp).trans_lt (Metric.mem_ball.mp hx.1)).trans hr₁_lt_one
    exact mul_nonneg (Real.rpow_pos_of_pos hbd_pos _).le
      (Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_ell hbd_pos hlt1.le)) _).le
  have ha_glob_nn : ∀ x ∈ D, 0 ≤ a_glob x := fun x hxD => by
    by_cases hx_ball : x ∈ Metric.ball p r₁
    · exact mul_nonneg (mul_nonneg (hψ_nonneg x) hc_loc_pos.le) (hw_loc_nn_ball x ⟨hx_ball, hxD⟩)
    · have hdx : 3 * r₁ / 4 ≤ dist x p := by
        rw [Metric.mem_ball, not_lt] at hx_ball; linarith
      dsimp [a_glob]
      rw [hψ_eq_zero x hdx, zero_mul, zero_mul]
  have ha_levi_D : ∀ z ∈ D, ∀ v : Cn n, a_glob z * ‖v‖ ^ 2 ≤ leviFormVec lam z v := by
    intro z hzD v
    by_cases hz_ball : z ∈ Metric.ball p r₁
    · have hell_nn : 0 ≤ (ell (bdist D z)) ^ (-1 - a) := by
        have hbd_pos := bdist_pos_of_isBounded hn1 hD_open hb hzD
        have hlt1 : bdist D z < 1 :=
          ((bdist_le_dist_of_mem_frontier z hp).trans_lt
            (Metric.mem_ball.mp hz_ball)).trans hr₁_lt_one
        exact (Real.rpow_pos_of_pos (zero_lt_one.trans_le (one_le_ell hbd_pos hlt1.le)) _).le
      have hrhs_nn : 0 ≤ c_loc * (bdist D z) ^ (-2 / m_p) * (ell (bdist D z)) ^ (-1 - a) * ‖v‖ ^ 2 :=
        mul_nonneg
          (mul_nonneg (mul_nonneg hc_loc_pos.le (Real.rpow_nonneg (bdist_nonneg D z) _)) hell_nn)
          (sq_nonneg ‖v‖)
      calc a_glob z * ‖v‖ ^ 2
          = ψ z * (c_loc * (bdist D z) ^ (-2 / m_p) * (ell (bdist D z)) ^ (-1 - a) * ‖v‖ ^ 2) := by
            dsimp [a_glob, w_loc]; ring
        _ ≤ 1 * (c_loc * (bdist D z) ^ (-2 / m_p) * (ell (bdist D z)) ^ (-1 - a) * ‖v‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (hψ_le_one z) hrhs_nn
        _ = c_loc * (bdist D z) ^ (-2 / m_p) * (ell (bdist D z)) ^ (-1 - a) * ‖v‖ ^ 2 := one_mul _
        _ ≤ leviFormVec lam z v := hlevi_loc z ⟨hz_ball, hzD⟩ v
    · have hdx : 3 * r₁ / 4 ≤ dist z p := by
        rw [Metric.mem_ball, not_lt] at hz_ball; linarith
      have ha0 : a_glob z = 0 := by dsimp [a_glob]; rw [hψ_eq_zero z hdx, zero_mul, zero_mul]
      rw [ha0, zero_mul]
      have hΨ_nn : 0 ≤ leviFormVec Ψ z v := by
        have h1 := hsbg z hzD v
        nlinarith [sq_nonneg ‖dFormReal Ψ z v‖]
      have hg_pos_z : 0 < g (B + Ψ z) :=
        Real.rpow_pos_of_pos (lt_of_lt_of_le hL₀_pos (hL_lower z hzD)) _
      exact (mul_nonneg (mul_nonneg (by norm_num) hg_pos_z.le) hΨ_nn).trans (hlam_levi z hzD v)
  -- Apply Theorem 9.1 globally on `D`
  obtain ⟨C₉, hC₉_pos, hthm9⟩ := thm_9_1
  let C_out : ℝ := c_loc⁻¹ * (C₉ * max 1 (essOsc D lam))
  have hmax_pos : 0 < max (1 : ℝ) (essOsc D lam) :=
    lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hC_out_pos : 0 < C_out := by dsimp [C_out]; positivity
  refine ⟨U', hU'_nhds, hU'_sub_U, C_out, hC_out_pos, fun q' hq' u hu => ?_⟩
  have hhess_q' : HessGeOn (q := q') D lam a_glob := by
    have h1 := hessGeOn_of_leviFormVec_ge (q := q') hD_open hlam_c2 ha_glob_cont ha_levi_D
    refine HessGeOn.mono_rhs (locallyIntegrableOn_of_continuousOn hD_open ha_glob_cont)
      (locallyIntegrableOn_of_continuousOn hD_open (continuousOn_const.mul ha_glob_cont))
      (fun x hxD => ?_) h1
    have hq_ge : (1 : ℝ) ≤ (q' : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) q']
    calc a_glob x = 1 * a_glob x := (one_mul _).symm
      _ ≤ ((q' : ℝ) + 1) * a_glob x := mul_le_mul_of_nonneg_right hq_ge (ha_glob_nn x hxD)
  have h9 := hthm9 hq' D lam a_glob hb hpc hlam_bdd ha_glob_cont ha_glob_nn hhess_q' u hu
  have hU'D_open : IsOpen (U' ∩ D) := Metric.isOpen_ball.inter hD_open
  have hU'D_sub_r₁D : U' ∩ D ⊆ Metric.ball p r₁ ∩ D :=
    Set.inter_subset_inter_left D hU'_sub_r₁
  let S_u : Cn n → ℝ := fun x =>
    ∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2
  let f_u : Cn n → ℝ := fun x => w_loc x * S_u x
  have hS_int : Integrable S_u volume :=
    integrable_finsetSum _ fun I _ => L2Fn.integrable_norm_sq (u.ofLp I)
  have hf_aesm : AEStronglyMeasurable f_u (volume.restrict (U' ∩ D)) :=
    ((hw_loc_cont.mono hU'D_sub_r₁D).aestronglyMeasurable hU'D_open.measurableSet).mul
      hS_int.aestronglyMeasurable.restrict
  have hf_nonneg : ∀ x ∈ U' ∩ D, 0 ≤ f_u x := fun x hx =>
    mul_nonneg (hw_loc_nn_ball x (hU'D_sub_r₁D hx)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have h_integrand_eq : ∀ x ∈ U' ∩ D,
      ENNReal.ofReal (a_glob x) *
          (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
        ENNReal.ofReal c_loc * ‖f_u x‖ₑ := by
    intro x hx
    have hS_ofReal : ENNReal.ofReal (S_u x) =
        ∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
      dsimp [S_u]
      rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
      refine Finset.sum_congr rfl fun I _ => ?_
      rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
    have ha_eq : a_glob x = c_loc * w_loc x := by
      dsimp [a_glob]
      rw [hψ_eq_one x hx.1, one_mul]
    have hf_enorm : ‖f_u x‖ₑ = ENNReal.ofReal (w_loc x) * ENNReal.ofReal (S_u x) := by
      rw [← ofReal_norm, Real.norm_of_nonneg (hf_nonneg x hx),
        ENNReal.ofReal_mul (hw_loc_nn_ball x (hU'D_sub_r₁D hx))]
    rw [ha_eq, ENNReal.ofReal_mul hc_loc_pos.le, ← hS_ofReal, hf_enorm, mul_assoc]
  have h_lint_loc : ENNReal.ofReal c_loc * (∫⁻ x in U' ∩ D, ‖f_u x‖ₑ) ≤
      ENNReal.ofReal (C₉ * max 1 (essOsc D lam) * Qform D u) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc (∫⁻ x in U' ∩ D, ENNReal.ofReal c_loc * ‖f_u x‖ₑ)
        = ∫⁻ x in U' ∩ D, ENNReal.ofReal (a_glob x) *
            (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) :=
          setLIntegral_congr_fun hU'D_open.measurableSet fun x hx => (h_integrand_eq x hx).symm
      _ ≤ ∫⁻ x in D, ENNReal.ofReal (a_glob x) *
            (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) :=
          lintegral_mono' (Measure.restrict_mono Set.inter_subset_right le_rfl) le_rfl
      _ ≤ ENNReal.ofReal (C₉ * max 1 (essOsc D lam) * Qform D u) := h9
  have h_lint : (∫⁻ x in U' ∩ D, ‖f_u x‖ₑ) ≤ ENNReal.ofReal (C_out * Qform D u) := by
    have hmul : ENNReal.ofReal (c_loc⁻¹) *
          (ENNReal.ofReal c_loc * (∫⁻ x in U' ∩ D, ‖f_u x‖ₑ)) ≤
        ENNReal.ofReal (c_loc⁻¹) *
          ENNReal.ofReal (C₉ * max 1 (essOsc D lam) * Qform D u) :=
      mul_le_mul_of_nonneg_left h_lint_loc zero_le
    have hc_cancel : ENNReal.ofReal (c_loc⁻¹) * ENNReal.ofReal c_loc = 1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_loc_pos.le),
        inv_mul_cancel₀ hc_loc_pos.ne', ENNReal.ofReal_one]
    have hrhs_eq : ENNReal.ofReal (c_loc⁻¹) *
          ENNReal.ofReal (C₉ * max 1 (essOsc D lam) * Qform D u) =
        ENNReal.ofReal (C_out * Qform D u) := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_loc_pos.le)]
      dsimp [C_out]
      ring_nf
    rwa [← mul_assoc, hc_cancel, one_mul, hrhs_eq] at hmul
  have hf_int : IntegrableOn f_u (U' ∩ D) volume :=
    ⟨hf_aesm, h_lint.trans_lt ENNReal.ofReal_lt_top⟩
  have h_bochner : (∫ x in U' ∩ D, f_u x) ≤ C_out * Qform D u := by
    have hae_nn : 0 ≤ᵐ[volume.restrict (U' ∩ D)] f_u :=
      (ae_restrict_mem hU'D_open.measurableSet).mono fun x hx => hf_nonneg x hx
    rw [integral_eq_lintegral_of_nonneg_ae hae_nn hf_aesm]
    have h_eq_enorm : (∫⁻ x in U' ∩ D, ENNReal.ofReal (f_u x)) = ∫⁻ x in U' ∩ D, ‖f_u x‖ₑ := by
      refine setLIntegral_congr_fun hU'D_open.measurableSet fun x hx => ?_
      rw [← ofReal_norm, Real.norm_of_nonneg (hf_nonneg x hx)]
    rw [h_eq_enorm]
    have hQ_nn : 0 ≤ C_out * Qform D u := mul_nonneg hC_out_pos.le (Qform_nonneg D u)
    calc (∫⁻ x in U' ∩ D, ‖f_u x‖ₑ).toReal
        ≤ (ENNReal.ofReal (C_out * Qform D u)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top h_lint
      _ = C_out * Qform D u := ENNReal.toReal_ofReal hQ_nn
  exact ⟨hf_int, h_bochner⟩

section Cor166Part2Helpers

open Filter Set FourierTransform SchwartzMap LineDeriv

private lemma isTestFn_star_comp {n : ℕ} {D : Set (Cn n)} {φ : Cn n → ℂ} (hφ : IsTestFn D φ) :
    IsTestFn D (fun x => star (φ x)) := by
  have hsupp : Function.support (fun x => star (φ x)) = Function.support φ := by
    ext x; simp
  have htsupp : tsupport (fun x => star (φ x)) = tsupport φ := by
    rw [tsupport, tsupport, hsupp]
  refine ⟨(Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp hφ.1, ?_, ?_⟩
  · rw [HasCompactSupport, htsupp]; exact hφ.2.1
  · rw [htsupp]; exact hφ.2.2

private lemma star_dbarPartial {n : ℕ} (j : Fin n) (φ : Cn n → ℂ) (x : Cn n) :
    star (dbarPartial j φ x) = dPartial j (fun y => star (φ y)) x := by
  unfold dbarPartial dPartial
  rw [fderiv_star_comp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def, map_mul, map_add, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

private lemma star_dPartial {n : ℕ} (j : Fin n) (φ : Cn n → ℂ) (x : Cn n) :
    star (dPartial j φ x) = dbarPartial j (fun y => star (φ y)) x := by
  unfold dPartial dbarPartial
  rw [fderiv_star_comp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply,
    Complex.star_def, map_mul, map_sub, map_div₀, map_one, map_ofNat, Complex.conj_I]
  ring

private lemma dbarPartial_add {n : ℕ} {φ ψ : Cn n → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) (j : Fin n) (x : Cn n) :
    dbarPartial j (fun y => φ y + ψ y) x = dbarPartial j φ x + dbarPartial j ψ x := by
  have hd1 := ((hφ.differentiable one_ne_zero x).hasFDerivAt.add
    (hψ.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have happ : ∀ v : Cn n, fderiv ℝ (fun y => φ y + ψ y) x v = fderiv ℝ φ x v + fderiv ℝ ψ x v :=
    fun v => congrArg (fun L : Cn n →L[ℝ] ℂ => L v) hd1
  simp only [dbarPartial, happ]
  ring

private lemma dPartial_add {n : ℕ} {φ ψ : Cn n → ℂ}
    (hφ : ContDiff ℝ 1 φ) (hψ : ContDiff ℝ 1 ψ) (j : Fin n) (x : Cn n) :
    dPartial j (fun y => φ y + ψ y) x = dPartial j φ x + dPartial j ψ x := by
  have hd1 := ((hφ.differentiable one_ne_zero x).hasFDerivAt.add
    (hψ.differentiable one_ne_zero x).hasFDerivAt).fderiv
  have happ : ∀ v : Cn n, fderiv ℝ (fun y => φ y + ψ y) x v = fderiv ℝ φ x v + fderiv ℝ ψ x v :=
    fun v => congrArg (fun L : Cn n →L[ℝ] ℂ => L v) hd1
  simp only [dPartial, happ]
  ring

private lemma dbarPartial_const_mul {n : ℕ} (c : ℂ) {φ : Cn n → ℂ}
    (hφ : ContDiff ℝ 1 φ) (j : Fin n) (x : Cn n) :
    dbarPartial j (fun y => c * φ y) x = c * dbarPartial j φ x := by
  unfold dbarPartial
  rw [fderiv_const_mul_apply c (hφ.differentiable one_ne_zero x),
    fderiv_const_mul_apply c (hφ.differentiable one_ne_zero x)]
  ring

private lemma dPartial_const_mul {n : ℕ} (c : ℂ) {φ : Cn n → ℂ}
    (hφ : ContDiff ℝ 1 φ) (j : Fin n) (x : Cn n) :
    dPartial j (fun y => c * φ y) x = c * dPartial j φ x := by
  unfold dPartial
  rw [fderiv_const_mul_apply c (hφ.differentiable one_ne_zero x),
    fderiv_const_mul_apply c (hφ.differentiable one_ne_zero x)]
  ring

private lemma integral_norm_sq_dPartial_eq_dbarPartial {n : ℕ} {D : Set (Cn n)}
    {φ : Cn n → ℂ} (hφ : IsTestFn D φ) (k : Fin n) :
    (∫ x : Cn n, ‖dPartial k φ x‖ ^ 2) = ∫ x : Cn n, ‖dbarPartial k φ x‖ ^ 2 := by
  have hc1 : ContDiffOn ℝ 1 φ univ := (hφ.1.of_le (by simp)).contDiffOn
  have hφ_star := isTestFn_star_comp hφ
  have heq_c : (∫ x : Cn n, dPartial k φ x * star (dPartial k φ x)) =
      ∫ x : Cn n, dbarPartial k φ x * star (dbarPartial k φ x) := by
    have h1 : (∫ x : Cn n, dPartial k φ x * star (dPartial k φ x)) =
        -∫ x : Cn n, φ x * dPartial k (dbarPartial k (fun y => star (φ y))) x := by
      have hcongr : (fun x : Cn n => dPartial k φ x * star (dPartial k φ x)) =
          fun x : Cn n => dPartial k φ x * dbarPartial k (fun y => star (φ y)) x := by
        ext x; rw [star_dPartial]
      rw [hcongr]
      exact integral_dPartial_mul_eq_neg isOpen_univ hc1
        ((hφ_star.dbarPartial k).mono (subset_univ D)) k
    have h2 : (∫ x : Cn n, dbarPartial k φ x * star (dbarPartial k φ x)) =
        -∫ x : Cn n, φ x * dbarPartial k (dPartial k (fun y => star (φ y))) x := by
      have hcongr : (fun x : Cn n => dbarPartial k φ x * star (dbarPartial k φ x)) =
          fun x : Cn n => dbarPartial k φ x * dPartial k (fun y => star (φ y)) x := by
        ext x; rw [star_dbarPartial]
      rw [hcongr]
      exact integral_dbarPartial_mul_eq_neg isOpen_univ hc1
        ((hφ_star.dPartial k).mono (subset_univ D)) k
    rw [h1, h2]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [dPartial_dbarPartial_comm (hφ_star.1.of_le (by simp)) k k x]
  have hnorm_eq : ∀ z : ℂ, ((z * star z).re : ℝ) = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
  have hi1 : Integrable (fun x : Cn n => dPartial k φ x * star (dPartial k φ x)) volume := by
    have hd := hφ.dPartial k
    exact (hd.1.continuous.mul (isTestFn_star_comp hd).1.continuous).integrable_of_hasCompactSupport
      hd.2.1.mul_right
  have hi2 : Integrable (fun x : Cn n => dbarPartial k φ x * star (dbarPartial k φ x)) volume := by
    have hd := hφ.dbarPartial k
    exact (hd.1.continuous.mul (isTestFn_star_comp hd).1.continuous).integrable_of_hasCompactSupport
      hd.2.1.mul_right
  have hre := congrArg (RCLike.re : ℂ → ℝ) heq_c
  rw [← integral_re hi1, ← integral_re hi2] at hre
  simpa only [RCLike.re_to_complex, hnorm_eq] using hre

private lemma poincare_isTestFn_pointwise {n : ℕ} {D : Set (Cn n)}
    (hbdd : Bornology.IsBounded D) {R : ℝ} (hdiam : Metric.diam D ≤ R) (hR : 0 < R)
    {φ : Cn n → ℂ} (hφ : IsTestFn D φ) (e₀ : Cn n) (he₀_norm : ‖e₀‖ = 1) (x : Cn n) :
    ‖φ x‖ ^ 2 ≤ (R + 1) * ∫ t in Set.Ioc (0 : ℝ) (R + 1), ‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2 := by
  let L : ℝ := R + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have hc1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hdf_cont : Continuous (fun y : Cn n => fderiv ℝ φ y e₀) :=
    (contDiff_fderiv_apply hc1 (by simp : (0 : ℕ∞ω) + 1 ≤ 1) e₀).continuous
  let g : ℝ → ℝ := fun t => ‖fderiv ℝ φ (x + t • e₀) e₀‖
  have hg_cont : Continuous g :=
    (hdf_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).norm
  have hftc_norm : ‖φ x‖ ≤ ∫ t in (0 : ℝ)..L, g t := by
    by_cases hφx : φ x = 0
    · rw [hφx, norm_zero]
      exact intervalIntegral.integral_nonneg hL_pos.le fun t _ => norm_nonneg _
    · have hxD : x ∈ D := hφ.2.2 (subset_tsupport φ (Function.mem_support.mpr hφx))
      have hφxL : φ (x + L • e₀) = 0 := by
        by_contra hne
        have hxLD : x + L • e₀ ∈ D := hφ.2.2 (subset_tsupport φ (Function.mem_support.mpr hne))
        have hdist : dist (x + L • e₀) x ≤ Metric.diam D :=
          Metric.dist_le_diam_of_mem hbdd hxLD hxD
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hL_pos.le,
          he₀_norm, mul_one] at hdist
        dsimp [L] at hdist
        linarith
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) L,
          HasDerivAt (fun s : ℝ => φ (x + s • e₀)) (fderiv ℝ φ (x + t • e₀) e₀) t := by
        intro t _
        have hpath : HasDerivAt (fun s : ℝ => x + s • e₀) e₀ t := by
          simpa using (hasDerivAt_id t).smul_const e₀
        exact (hc1.differentiable one_ne_zero (x + t • e₀)).hasFDerivAt.comp_hasDerivAt t hpath
      have hint_df : IntervalIntegrable (fun t : ℝ => fderiv ℝ φ (x + t • e₀) e₀) volume 0 L :=
        (hdf_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).intervalIntegrable 0 L
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_df
      rw [zero_smul, add_zero, hφxL, zero_sub] at hftc
      have heq_neg : φ x = -(∫ t in (0 : ℝ)..L, fderiv ℝ φ (x + t • e₀) e₀) :=
        neg_eq_iff_eq_neg.mp hftc.symm
      calc ‖φ x‖
          = ‖∫ t in (0 : ℝ)..L, fderiv ℝ φ (x + t • e₀) e₀‖ := by rw [heq_neg, norm_neg]
        _ = ‖∫ t in Set.Ioc (0 : ℝ) L, fderiv ℝ φ (x + t • e₀) e₀‖ := by
            rw [intervalIntegral.integral_of_le hL_pos.le]
        _ ≤ ∫ t in Set.Ioc (0 : ℝ) L, g t := norm_integral_le_integral_norm _
        _ = ∫ t in (0 : ℝ)..L, g t := (intervalIntegral.integral_of_le hL_pos.le).symm
  let M : ℝ := ∫ t in (0 : ℝ)..L, g t
  have hsq_M : ‖φ x‖ ^ 2 ≤ M ^ 2 := by
    nlinarith [norm_nonneg (φ x), hftc_norm]
  have hquad_nn : 0 ≤ ∫ t in (0 : ℝ)..L, (L * g t - M) ^ 2 :=
    intervalIntegral.integral_nonneg hL_pos.le fun t _ => sq_nonneg _
  have hi_g2 : IntervalIntegrable (fun t => L ^ 2 * g t ^ 2) volume 0 L :=
    (continuous_const.mul (hg_cont.pow 2)).intervalIntegrable 0 L
  have hi_g1 : IntervalIntegrable (fun t => 2 * L * M * g t) volume 0 L :=
    (continuous_const.mul hg_cont).intervalIntegrable 0 L
  have hi_c : IntervalIntegrable (fun _ : ℝ => M ^ 2) volume 0 L :=
    continuous_const.intervalIntegrable 0 L
  have hquad_eq : (∫ t in (0 : ℝ)..L, (L * g t - M) ^ 2) =
      L ^ 2 * (∫ t in (0 : ℝ)..L, g t ^ 2) - L * M ^ 2 := by
    have hfun : (fun t : ℝ => (L * g t - M) ^ 2) =
        fun t : ℝ => (L ^ 2 * g t ^ 2 - 2 * L * M * g t) + M ^ 2 := by
      ext t; ring
    rw [hfun, intervalIntegral.integral_add (hi_g2.sub hi_g1) hi_c,
      intervalIntegral.integral_sub hi_g2 hi_g1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    change L ^ 2 * (∫ t in (0 : ℝ)..L, g t ^ 2) - 2 * L * M * M + L * M ^ 2 = _
    ring
  rw [hquad_eq] at hquad_nn
  have hcs : M ^ 2 ≤ L * ∫ t in (0 : ℝ)..L, g t ^ 2 := by
    have : L * M ^ 2 ≤ L * (L * ∫ t in (0 : ℝ)..L, g t ^ 2) := by linarith
    exact le_of_mul_le_mul_left this hL_pos
  rw [intervalIntegral.integral_of_le hL_pos.le] at hcs
  exact hsq_M.trans hcs

private lemma integrable_norm_sq_of_compactSupport {n : ℕ} {ψ : Cn n → ℂ}
    (hcont : Continuous ψ) (hcs : HasCompactSupport ψ) :
    Integrable (fun y : Cn n => ‖ψ y‖ ^ 2) volume := by
  have hc : Continuous (fun y : Cn n => ‖ψ y‖ ^ 2) := (continuous_norm.pow 2).comp hcont
  have hsupp : HasCompactSupport (fun y : Cn n => ‖ψ y‖ ^ 2) :=
    hcs.comp_left (g := fun z : ℂ => ‖z‖ ^ 2) (by simp)
  exact hc.integrable_of_hasCompactSupport hsupp

set_option maxHeartbeats 800000 in
private lemma poincare_isTestFn {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hbdd : Bornology.IsBounded D) {R : ℝ} (hdiam : Metric.diam D ≤ R) (hR : 0 < R)
    {φ : Cn n → ℂ} (hφ : IsTestFn D φ) :
    ‖testFnToL2 hφ.1.continuous hφ.2.1‖ ^ 2 ≤
      4 * (R + 1) ^ 2 * ∑ k : Fin n,
        ‖testFnToL2 (hφ.dbarPartial k).1.continuous (hφ.dbarPartial k).2.1‖ ^ 2 := by
  let k₀ : Fin n := ⟨0, by omega⟩
  let e₀ : Cn n := EuclideanSpace.single k₀ (1 : ℂ)
  let L : ℝ := R + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = (⟪e₀, e₀⟫_ℂ).re := by
      simpa [RCLike.re_to_complex] using norm_sq_eq_re_inner (𝕜 := ℂ) e₀
    have hinn : ⟪e₀, e₀⟫_ℂ = 1 := by simp [e₀]
    rw [hinn, Complex.one_re] at hsq
    nlinarith [norm_nonneg e₀]
  have hc1 : ContDiff ℝ 1 φ := hφ.1.of_le (by simp)
  have hdf_cont : Continuous (fun x : Cn n => fderiv ℝ φ x e₀) :=
    (contDiff_fderiv_apply hc1 (by simp : (0 : ℕ∞ω) + 1 ≤ 1) e₀).continuous
  have hpt : ∀ x : Cn n,
      ‖φ x‖ ^ 2 ≤ L * ∫ t in Set.Ioc (0 : ℝ) L, ‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2 :=
    poincare_isTestFn_pointwise hbdd hdiam hR hφ e₀ he₀_norm
  have hmeas_prod : Measurable (Function.uncurry fun (x : Cn n) (t : ℝ) =>
      ENNReal.ofReal (‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2)) := by
    have hc : Continuous (fun p : Cn n × ℝ => ‖fderiv ℝ φ (p.1 + p.2 • e₀) e₀‖ ^ 2) :=
      ((hdf_cont.comp (continuous_fst.add (continuous_snd.smul continuous_const))).norm).pow 2
    exact hc.measurable.ennreal_ofReal
  have hlint_pt : ∀ x : Cn n,
      ENNReal.ofReal (‖φ x‖ ^ 2) ≤
        ENNReal.ofReal L * ∫⁻ t in Set.Ioc (0 : ℝ) L,
          ENNReal.ofReal (‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2) := by
    intro x
    have hg2_cont : Continuous (fun t : ℝ => ‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2) :=
      ((hdf_cont.comp (continuous_const.add (continuous_id.smul continuous_const))).norm).pow 2
    have hg2_int : IntegrableOn (fun t : ℝ => ‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2)
        (Set.Ioc 0 L) volume :=
      (hg2_cont.integrableOn_Icc).mono_set Set.Ioc_subset_Icc_self
    calc ENNReal.ofReal (‖φ x‖ ^ 2)
        ≤ ENNReal.ofReal (L * ∫ t in Set.Ioc (0 : ℝ) L, ‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2) :=
          ENNReal.ofReal_le_ofReal (hpt x)
      _ = ENNReal.ofReal L *
            ENNReal.ofReal (∫ t in Set.Ioc (0 : ℝ) L, ‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2) :=
          ENNReal.ofReal_mul hL_pos.le
      _ = ENNReal.ofReal L * ∫⁻ t in Set.Ioc (0 : ℝ) L,
            ENNReal.ofReal (‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2) := by
          rw [ofReal_integral_eq_lintegral_ofReal hg2_int
            (Eventually.of_forall fun _ => sq_nonneg _)]
  have hlint_φ : (∫⁻ x : Cn n, ENNReal.ofReal (‖φ x‖ ^ 2)) ≤
      ENNReal.ofReal (L ^ 2) * ∫⁻ y : Cn n, ENNReal.ofReal (‖fderiv ℝ φ y e₀‖ ^ 2) := by
    calc (∫⁻ x : Cn n, ENNReal.ofReal (‖φ x‖ ^ 2))
        ≤ ∫⁻ x : Cn n, ENNReal.ofReal L * ∫⁻ t in Set.Ioc (0 : ℝ) L,
            ENNReal.ofReal (‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2) :=
          lintegral_mono hlint_pt
      _ = ENNReal.ofReal L * ∫⁻ x : Cn n, ∫⁻ t in Set.Ioc (0 : ℝ) L,
            ENNReal.ofReal (‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal L * ∫⁻ t in Set.Ioc (0 : ℝ) L, ∫⁻ x : Cn n,
            ENNReal.ofReal (‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2) := by
          rw [lintegral_lintegral_swap hmeas_prod.aemeasurable]
      _ = ENNReal.ofReal L * ∫⁻ _ in Set.Ioc (0 : ℝ) L,
            ∫⁻ y : Cn n, ENNReal.ofReal (‖fderiv ℝ φ y e₀‖ ^ 2) := by
          congr 1
          refine setLIntegral_congr_fun measurableSet_Ioc fun t _ => ?_
          exact lintegral_add_right_eq_self
            (fun y : Cn n => ENNReal.ofReal (‖fderiv ℝ φ y e₀‖ ^ 2)) (t • e₀)
      _ = ENNReal.ofReal L *
            ((∫⁻ y : Cn n, ENNReal.ofReal (‖fderiv ℝ φ y e₀‖ ^ 2)) * volume (Set.Ioc (0 : ℝ) L)) := by
          rw [setLIntegral_const]
      _ = ENNReal.ofReal (L ^ 2) * ∫⁻ y : Cn n, ENNReal.ofReal (‖fderiv ℝ φ y e₀‖ ^ 2) := by
          rw [Real.volume_Ioc, sub_zero, ← mul_assoc,
            mul_comm (ENNReal.ofReal L) (∫⁻ y : Cn n, _), mul_assoc,
            ← ENNReal.ofReal_mul hL_pos.le, ← sq, mul_comm]
  have hnorm_φ : ENNReal.ofReal (‖testFnToL2 hφ.1.continuous hφ.2.1‖ ^ 2) =
      ∫⁻ x : Cn n, ENNReal.ofReal (‖φ x‖ ^ 2) := by
    rw [← L2Fn.lintegral_enorm_sq]
    refine lintegral_congr_ae ?_
    filter_upwards [coeFn_testFnToL2 hφ.1.continuous hφ.2.1] with x hx
    rw [hx, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have hdf_int : Integrable (fun y : Cn n => ‖fderiv ℝ φ y e₀‖ ^ 2) volume :=
    integrable_norm_sq_of_compactSupport hdf_cont (hasCompactSupport_fderiv_apply hφ.2.1 e₀)
  have hlint_df : (∫⁻ y : Cn n, ENNReal.ofReal (‖fderiv ℝ φ y e₀‖ ^ 2)) =
      ENNReal.ofReal (∫ y : Cn n, ‖fderiv ℝ φ y e₀‖ ^ 2) :=
    (ofReal_integral_eq_lintegral_ofReal hdf_int (Eventually.of_forall fun _ => sq_nonneg _)).symm
  have h_real_step : ‖testFnToL2 hφ.1.continuous hφ.2.1‖ ^ 2 ≤
      L ^ 2 * ∫ y : Cn n, ‖fderiv ℝ φ y e₀‖ ^ 2 := by
    rw [← hnorm_φ, hlint_df, ← ENNReal.ofReal_mul (sq_nonneg L)] at hlint_φ
    exact (ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (sq_nonneg L) (integral_nonneg fun _ => sq_nonneg _))).mp hlint_φ
  have hdf_le : (∫ y : Cn n, ‖fderiv ℝ φ y e₀‖ ^ 2) ≤
      4 * ∑ k : Fin n, ‖testFnToL2 (hφ.dbarPartial k).1.continuous (hφ.dbarPartial k).2.1‖ ^ 2 := by
    have hpt_wirtinger : ∀ y : Cn n,
        ‖fderiv ℝ φ y e₀‖ ^ 2 ≤ 2 * ‖dbarPartial k₀ φ y‖ ^ 2 + 2 * ‖dPartial k₀ φ y‖ ^ 2 := by
      intro y
      have hsum : fderiv ℝ φ y e₀ = dbarPartial k₀ φ y + dPartial k₀ φ y := by
        dsimp [dbarPartial, dPartial, e₀]
        ring
      rw [hsum]
      have h1 : ‖dbarPartial k₀ φ y + dPartial k₀ φ y‖ ≤
          ‖dbarPartial k₀ φ y‖ + ‖dPartial k₀ φ y‖ := norm_add_le _ _
      nlinarith [norm_nonneg (dbarPartial k₀ φ y + dPartial k₀ φ y),
        sq_nonneg (‖dbarPartial k₀ φ y‖ - ‖dPartial k₀ φ y‖)]
    have hi_db : Integrable (fun y : Cn n => ‖dbarPartial k₀ φ y‖ ^ 2) volume :=
      integrable_norm_sq_of_compactSupport
        (hφ.dbarPartial k₀).1.continuous (hφ.dbarPartial k₀).2.1
    have hi_dp : Integrable (fun y : Cn n => ‖dPartial k₀ φ y‖ ^ 2) volume :=
      integrable_norm_sq_of_compactSupport
        (hφ.dPartial k₀).1.continuous (hφ.dPartial k₀).2.1
    have hmono : (∫ y : Cn n, ‖fderiv ℝ φ y e₀‖ ^ 2) ≤
        ∫ y : Cn n, (2 * ‖dbarPartial k₀ φ y‖ ^ 2 + 2 * ‖dPartial k₀ φ y‖ ^ 2) :=
      integral_mono hdf_int ((hi_db.const_mul 2).add (hi_dp.const_mul 2)) hpt_wirtinger
    rw [integral_add (hi_db.const_mul 2) (hi_dp.const_mul 2), integral_const_mul,
      integral_const_mul, integral_norm_sq_dPartial_eq_dbarPartial hφ k₀] at hmono
    have hk₀_eq : (∫ y : Cn n, ‖dbarPartial k₀ φ y‖ ^ 2) =
        ‖testFnToL2 (hφ.dbarPartial k₀).1.continuous (hφ.dbarPartial k₀).2.1‖ ^ 2 := by
      rw [← L2Fn.integral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 (hφ.dbarPartial k₀).1.continuous
        (hφ.dbarPartial k₀).2.1] with y hy
      rw [hy]
    have hle_sum : ‖testFnToL2 (hφ.dbarPartial k₀).1.continuous (hφ.dbarPartial k₀).2.1‖ ^ 2 ≤
        ∑ k : Fin n, ‖testFnToL2 (hφ.dbarPartial k).1.continuous (hφ.dbarPartial k).2.1‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun k : Fin n =>
          ‖testFnToL2 (hφ.dbarPartial k).1.continuous (hφ.dbarPartial k).2.1‖ ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ k₀)
    linarith
  calc ‖testFnToL2 hφ.1.continuous hφ.2.1‖ ^ 2
      ≤ L ^ 2 * ∫ y : Cn n, ‖fderiv ℝ φ y e₀‖ ^ 2 := h_real_step
    _ ≤ L ^ 2 * (4 * ∑ k : Fin n,
          ‖testFnToL2 (hφ.dbarPartial k).1.continuous (hφ.dbarPartial k).2.1‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hdf_le (sq_nonneg L)
    _ = 4 * (R + 1) ^ 2 * ∑ k : Fin n,
          ‖testFnToL2 (hφ.dbarPartial k).1.continuous (hφ.dbarPartial k).2.1‖ ^ 2 := by
        dsimp [L]; ring

private lemma sobolevNormSqFn_one_zero_testFn {n : ℕ} {D : Set (Cn n)}
    {φ : Cn n → ℂ} (hφ : IsTestFn D φ) :
    sobolevNormSqFn 1 0 (testFnToL2 hφ.1.continuous hφ.2.1) =
      ENNReal.ofReal (‖testFnToL2 hφ.1.continuous hφ.2.1‖ ^ 2 +
        (Real.pi ^ 2)⁻¹ * ∑ k : Fin n,
          ‖testFnToL2 (hφ.dbarPartial k).1.continuous (hφ.dbarPartial k).2.1‖ ^ 2) := by
  let S : 𝓢(Cn n, ℂ) := hφ.2.1.toSchwartzMap hφ.1
  let e₁ : Fin n → Cn n := fun k => EuclideanSpace.single k (1 : ℂ)
  let e₂ : Fin n → Cn n := fun k => EuclideanSpace.single k Complex.I
  let DbarS : Fin n → 𝓢(Cn n, ℂ) := fun k =>
    (1 / 2 : ℂ) • (∂_{e₁ k} S + Complex.I • ∂_{e₂ k} S)
  let f : L2Fn n := testFnToL2 hφ.1.continuous hφ.2.1
  let fk : Fin n → L2Fn n := fun k =>
    testFnToL2 (hφ.dbarPartial k).1.continuous (hφ.dbarPartial k).2.1
  let FS : 𝓢(Cn n, ℂ) := 𝓕 S
  let FDbarS : Fin n → 𝓢(Cn n, ℂ) := fun k => 𝓕 (DbarS k)
  have hS_toLp : S.toLp 2 volume = f := by
    rw [Lp.ext_iff]
    filter_upwards [S.coeFn_toLp 2 volume, coeFn_testFnToL2 hφ.1.continuous hφ.2.1] with x hx1 hx2
    rw [hx1, hx2]
    rfl
  have hDbarS_toLp : ∀ k : Fin n, (DbarS k).toLp 2 volume = fk k := by
    intro k
    rw [Lp.ext_iff]
    filter_upwards [(DbarS k).coeFn_toLp 2 volume,
      coeFn_testFnToL2 (hφ.dbarPartial k).1.continuous (hφ.dbarPartial k).2.1] with x hx1 hx2
    rw [hx1, hx2]
    rfl
  have hFS_ae : ((𝓕 f : L2Fn n) : Cn n → ℂ) =ᵐ[volume] (FS : Cn n → ℂ) := by
    rw [← hS_toLp, SchwartzMap.toLp_fourier_eq S]
    exact FS.coeFn_toLp 2 volume
  have hFDbarS_ae : ∀ k : Fin n,
      ((𝓕 (fk k) : L2Fn n) : Cn n → ℂ) =ᵐ[volume] (FDbarS k : Cn n → ℂ) := by
    intro k
    rw [← hDbarS_toLp k, SchwartzMap.toLp_fourier_eq (DbarS k)]
    exact (FDbarS k).coeFn_toLp 2 volume
  have hFDbarS_eq : ∀ (k : Fin n) (ξ : Cn n),
      ‖FDbarS k ξ‖ ^ 2 = Real.pi ^ 2 * ‖ξ.ofLp k‖ ^ 2 * ‖FS ξ‖ ^ 2 := by
    intro k ξ
    have ht1 : (inner ℝ · (e₁ k)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (e₁ k)).hasTemperateGrowth
    have ht2 : (inner ℝ · (e₂ k)).HasTemperateGrowth :=
      ((innerSL ℝ).flip (e₂ k)).hasTemperateGrowth
    have hin1 : @inner ℝ (Cn n) _ ξ (e₁ k) = (ξ.ofLp k).re := by
      change (⟪ξ, EuclideanSpace.single k (1 : ℂ)⟫_ℂ).re = _
      simp [EuclideanSpace.inner_single_right]
    have hin2 : @inner ℝ (Cn n) _ ξ (e₂ k) = (ξ.ofLp k).im := by
      change (⟪ξ, EuclideanSpace.single k Complex.I⟫_ℂ).re = _
      simp [EuclideanSpace.inner_single_right, Complex.mul_re]
    have hfval : FDbarS k ξ = (Real.pi : ℂ) * Complex.I * ξ.ofLp k * FS ξ := by
      dsimp only [FDbarS, FS, DbarS]
      rw [FourierTransform.fourier_smul, FourierTransform.fourier_add,
        FourierTransform.fourier_smul, fourier_lineDerivOp_eq, fourier_lineDerivOp_eq]
      simp only [smul_apply, add_apply,
        SchwartzMap.smulLeftCLM_apply_apply ht1, SchwartzMap.smulLeftCLM_apply_apply ht2,
        hin1, hin2, Complex.real_smul, smul_eq_mul]
      have hz : ((ξ.ofLp k).re : ℂ) + Complex.I * ((ξ.ofLp k).im : ℂ) = ξ.ofLp k := by
        rw [mul_comm Complex.I, Complex.re_add_im]
      calc (1 / 2 : ℂ) * (2 * (Real.pi : ℂ) * Complex.I * (((ξ.ofLp k).re : ℂ) * FS ξ) +
              Complex.I * (2 * (Real.pi : ℂ) * Complex.I * (((ξ.ofLp k).im : ℂ) * FS ξ)))
          = (Real.pi : ℂ) * Complex.I *
              (((ξ.ofLp k).re : ℂ) + Complex.I * ((ξ.ofLp k).im : ℂ)) * FS ξ := by ring
        _ = (Real.pi : ℂ) * Complex.I * ξ.ofLp k * FS ξ := by rw [hz]
    rw [hfval, norm_mul, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    ring
  have hw_eq : ∀ ξ : Cn n, sobolevWeight 1 0 ξ = 1 + ‖ξ‖ ^ 2 := fun ξ => by
    unfold sobolevWeight
    rw [Real.rpow_one, mul_zero, Real.rpow_zero, div_one]
  have hpointwise : ∀ ξ : Cn n,
      ENNReal.ofReal (sobolevWeight 1 0 ξ) * ‖FS ξ‖ₑ ^ 2 =
        ‖FS ξ‖ₑ ^ 2 +
          ENNReal.ofReal (Real.pi ^ 2)⁻¹ * ∑ k : Fin n, ‖FDbarS k ξ‖ₑ ^ 2 := by
    intro ξ
    have hreal : sobolevWeight 1 0 ξ * ‖FS ξ‖ ^ 2 =
        ‖FS ξ‖ ^ 2 + (Real.pi ^ 2)⁻¹ * ∑ k : Fin n, ‖FDbarS k ξ‖ ^ 2 := by
      have hsum_k : (∑ k : Fin n, ‖FDbarS k ξ‖ ^ 2) = Real.pi ^ 2 * ‖ξ‖ ^ 2 * ‖FS ξ‖ ^ 2 := by
        simp_rw [hFDbarS_eq _ ξ]
        have hpull : (∑ k : Fin n, Real.pi ^ 2 * ‖ξ.ofLp k‖ ^ 2 * ‖FS ξ‖ ^ 2) =
            Real.pi ^ 2 * (∑ k : Fin n, ‖ξ.ofLp k‖ ^ 2) * ‖FS ξ‖ ^ 2 := by
          rw [Finset.mul_sum, Finset.sum_mul]
        rw [hpull, ← PiLp.norm_sq_eq_of_L2 _ ξ]
      have hpi2 : (Real.pi ^ 2 : ℝ) ≠ 0 := by positivity
      rw [hw_eq, hsum_k]
      field_simp [hpi2]
    have hof := congrArg ENNReal.ofReal hreal
    rw [ENNReal.ofReal_mul (by rw [hw_eq]; positivity),
      ENNReal.ofReal_add (sq_nonneg _)
        (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _)),
      ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)] at hof
    simpa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm] using hof
  have hlint_S : (∫⁻ ξ : Cn n, ‖FS ξ‖ₑ ^ 2) = ENNReal.ofReal (‖f‖ ^ 2) := by
    have hcongr : (∫⁻ ξ : Cn n, ‖FS ξ‖ₑ ^ 2) =
        ∫⁻ ξ : Cn n, ‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hFS_ae] with ξ hξ
      rw [hξ]
    rw [hcongr, L2Fn.lintegral_enorm_sq, MeasureTheory.Lp.norm_fourier_eq]
  have hlint_k : ∀ k : Fin n, (∫⁻ ξ : Cn n, ‖FDbarS k ξ‖ₑ ^ 2) = ENNReal.ofReal (‖fk k‖ ^ 2) := by
    intro k
    have hcongr : (∫⁻ ξ : Cn n, ‖FDbarS k ξ‖ₑ ^ 2) =
        ∫⁻ ξ : Cn n, ‖((𝓕 (fk k) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hFDbarS_ae k] with ξ hξ
      rw [hξ]
    rw [hcongr, L2Fn.lintegral_enorm_sq, MeasureTheory.Lp.norm_fourier_eq]
  unfold sobolevNormSqFn
  have hcongr_main :
      (∫⁻ ξ : Cn n, ENNReal.ofReal (sobolevWeight 1 0 ξ) *
          ‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2) =
        ∫⁻ ξ : Cn n, (‖FS ξ‖ₑ ^ 2 +
          ENNReal.ofReal (Real.pi ^ 2)⁻¹ * ∑ k : Fin n, ‖FDbarS k ξ‖ₑ ^ 2) := by
    refine lintegral_congr_ae ?_
    filter_upwards [hFS_ae] with ξ hξ
    rw [hξ, hpointwise ξ]
  have hm_S : Measurable (fun ξ : Cn n => ‖FS ξ‖ₑ ^ 2) :=
    FS.continuous.measurable.enorm.pow_const 2
  have hm_k : ∀ k : Fin n, Measurable (fun ξ : Cn n => ‖FDbarS k ξ‖ₑ ^ 2) :=
    fun k => (FDbarS k).continuous.measurable.enorm.pow_const 2
  rw [hcongr_main, lintegral_add_left hm_S, hlint_S,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_finsetSum' Finset.univ fun k _ => (hm_k k).aemeasurable]
  simp_rw [hlint_k]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr (sq_nonneg _)),
    ← ENNReal.ofReal_add (sq_nonneg _)
      (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))]

private lemma sobolevNormSqFn_one_zero_le_of_tendsto {n : ℕ}
    {fseq : ℕ → L2Fn n} {f : L2Fn n} {Bseq : ℕ → ℝ} {B : ℝ}
    (hf_lim : Tendsto fseq atTop (𝓝 f))
    (hB_lim : Tendsto Bseq atTop (𝓝 B))
    (hbound : ∀ m, sobolevNormSqFn 1 0 (fseq m) ≤ ENNReal.ofReal (Bseq m)) :
    sobolevNormSqFn 1 0 f ≤ ENNReal.ofReal B := by
  have hF_lim : Tendsto (fun m => (𝓕 (fseq m) : L2Fn n)) atTop (𝓝 (𝓕 f : L2Fn n)) :=
    ((Lp.fourierTransformₗᵢ (Cn n) ℂ).continuous.tendsto f).comp hf_lim
  obtain ⟨ns, hns_mono, hns_ae⟩ :=
    (tendstoInMeasure_of_tendsto_Lp (p := 2) hF_lim).exists_seq_tendsto_ae
  let ψ : ℕ → Cn n → ℝ≥0∞ := fun k ξ =>
    ENNReal.ofReal (sobolevWeight 1 0 ξ) *
      ‖((𝓕 (fseq (ns k)) : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
  let ψ₀ : Cn n → ℝ≥0∞ := fun ξ =>
    ENNReal.ofReal (sobolevWeight 1 0 ξ) *
      ‖((𝓕 f : L2Fn n) : Cn n → ℂ) ξ‖ₑ ^ 2
  have hψ_ae : ψ₀ =ᵐ[volume] fun ξ => liminf (fun k => ψ k ξ) atTop := by
    filter_upwards [hns_ae] with ξ hξ
    have hw_nn : 0 ≤ sobolevWeight 1 0 ξ := by
      unfold sobolevWeight
      rw [Real.rpow_one, mul_zero, Real.rpow_zero, div_one]
      positivity
    have heq_fn : (fun z : ℂ => ENNReal.ofReal (sobolevWeight 1 0 ξ) * ‖z‖ₑ ^ 2) =
        fun z : ℂ => ENNReal.ofReal (sobolevWeight 1 0 ξ * ‖z‖ ^ 2) := by
      ext z
      rw [ENNReal.ofReal_mul hw_nn, ENNReal.ofReal_pow (norm_nonneg z), ofReal_norm]
    have hcont : Continuous (fun z : ℂ => ENNReal.ofReal (sobolevWeight 1 0 ξ) * ‖z‖ₑ ^ 2) := by
      rw [heq_fn]
      exact ENNReal.continuous_ofReal.comp (continuous_const.mul (continuous_norm.pow 2))
    have ht : Tendsto (fun k => ψ k ξ) atTop (𝓝 (ψ₀ ξ)) :=
      (hcont.tendsto _).comp hξ
    exact ht.liminf_eq.symm
  have hψ_meas : ∀ k, AEMeasurable (ψ k) volume := fun k =>
    (measurable_sobolevWeight 1 0).ennreal_ofReal.aemeasurable.mul
      ((Lp.aestronglyMeasurable (𝓕 (fseq (ns k)) : L2Fn n)).enorm.pow_const 2)
  have hB_sub : Tendsto (fun k => ENNReal.ofReal (Bseq (ns k))) atTop (𝓝 (ENNReal.ofReal B)) :=
    (ENNReal.continuous_ofReal.tendsto B).comp (hB_lim.comp hns_mono.tendsto_atTop)
  calc sobolevNormSqFn 1 0 f
      = ∫⁻ ξ : Cn n, ψ₀ ξ := rfl
    _ = ∫⁻ ξ : Cn n, liminf (fun k => ψ k ξ) atTop := lintegral_congr_ae hψ_ae
    _ ≤ liminf (fun k => ∫⁻ ξ : Cn n, ψ k ξ) atTop := lintegral_liminf_le' hψ_meas
    _ = liminf (fun k => sobolevNormSqFn 1 0 (fseq (ns k))) atTop := rfl
    _ ≤ liminf (fun k => ENNReal.ofReal (Bseq (ns k))) atTop :=
        liminf_le_liminf (Eventually.of_forall fun k => hbound (ns k))
    _ = ENNReal.ofReal B := hB_sub.liminf_eq

private def idx1 {n : ℕ} (k : Fin n) : MultiIdx n (0 + 1) :=
  ⟨{k}, Finset.card_singleton k⟩

private noncomputable def equivMultiIdxOne (n : ℕ) : Fin n ≃ MultiIdx n (0 + 1) where
  toFun := idx1
  invFun K := (Finset.card_eq_one.mp K.2).choose
  left_inv k :=
    Finset.singleton_injective (Finset.card_eq_one.mp (idx1 k).2).choose_spec.symm
  right_inv K := Subtype.ext (Finset.card_eq_one.mp K.2).choose_spec.symm

private lemma sum_attach_singleton {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (k : α) (f : {a // a ∈ ({k} : Finset α)} → β) :
    (∑ a ∈ ({k} : Finset α).attach, f a) = f ⟨k, Finset.mem_singleton_self k⟩ := by
  refine Finset.sum_eq_single (⟨k, Finset.mem_singleton_self k⟩ : {a // a ∈ ({k} : Finset α)})
    (fun b _ hb => ?_) (fun h => ?_)
  · exact False.elim (hb (Subtype.ext (Finset.mem_singleton.mp b.2)))
  · exact False.elim (h (Finset.mem_attach _ _))

private lemma sum_attach_pair {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    {j k : α} (hjk : j ≠ k) (f : {a // a ∈ ({j, k} : Finset α)} → β) :
    (∑ a ∈ ({j, k} : Finset α).attach, f a) =
      f ⟨j, Finset.mem_insert_self j {k}⟩ +
        f ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ := by
  have hne : (⟨j, Finset.mem_insert_self j {k}⟩ : {a // a ∈ ({j, k} : Finset α)}) ≠
      ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩ :=
    fun h => hjk (congrArg Subtype.val h)
  have huniv : ({j, k} : Finset α).attach =
      {⟨j, Finset.mem_insert_self j {k}⟩,
        ⟨k, Finset.mem_insert_of_mem (Finset.mem_singleton_self k)⟩} := by
    ext ⟨a, ha⟩
    simp only [Finset.mem_attach, Finset.mem_insert, Finset.mem_singleton, Subtype.mk.injEq,
      true_iff]
    simpa using ha
  rw [huniv, Finset.sum_pair hne]

private lemma wedgeSign_singleton {n : ℕ} (k : Fin n) : wedgeSign ({k} : Finset (Fin n)) k = 1 := by
  unfold wedgeSign
  have h0 : ({k} : Finset (Fin n)).filter (· < k) = ∅ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false]
    rintro ⟨rfl, hlt⟩
    exact lt_irrefl a hlt
  rw [h0, Finset.card_empty, pow_zero]

private lemma wedgeSign_pair_neg {n : ℕ} {j k : Fin n} (hjk : j ≠ k) :
    wedgeSign ({j, k} : Finset (Fin n)) k = -wedgeSign ({j, k} : Finset (Fin n)) j := by
  unfold wedgeSign
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · have hf1 : ({j, k} : Finset (Fin n)).filter (· < j) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false]
      rintro ⟨rfl | rfl, h⟩
      · exact lt_irrefl a h
      · exact asymm hlt h
    have hf2 : ({j, k} : Finset (Fin n)).filter (· < k) = {j} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, ha⟩ => h.resolve_right fun hak => lt_irrefl k (hak ▸ ha),
        fun haj => ⟨Or.inl haj, haj ▸ hlt⟩⟩
    rw [hf1, hf2, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one]
  · exact False.elim (hjk rfl)
  · have hf1 : ({j, k} : Finset (Fin n)).filter (· < k) = ∅ := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty,
        iff_false]
      rintro ⟨rfl | rfl, h⟩
      · exact asymm hgt h
      · exact lt_irrefl a h
    have hf2 : ({j, k} : Finset (Fin n)).filter (· < j) = {k} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨h, ha⟩ => h.resolve_left fun haj => lt_irrefl j (haj ▸ ha),
        fun hak => ⟨Or.inr hak, hak ▸ hgt⟩⟩
    rw [hf1, hf2, Finset.card_empty, Finset.card_singleton, pow_zero, pow_one, neg_neg]

private lemma norm_wedgeSign {n : ℕ} (S : Finset (Fin n)) (a : Fin n) :
    ‖wedgeSign S a‖ = 1 := by
  unfold wedgeSign
  rw [norm_pow, norm_neg, norm_one, one_pow]

/-- Scalar Laplacian pairing bound for `u : L2Form n 1` against `ψ ∈ C^∞_c(D)`:
`‖∫ u_{ {j} } (∑_k ∂_k ∂̄_k ψ)‖ ≤ (‖gu‖ + n ‖fu‖) (∑_k ‖∂̄_k ψ‖²)^{1/2}`. -/
private lemma laplacian_testFn_bound {n : ℕ} {D : Set (Cn n)}
    {u : L2Form n (0 + 1)} {fu : L2Form n (0 + 1 + 1)} {gu : L2Form n 0}
    (hfu : IsDbar D u fu) (hgu : IsDbarStar D u gu)
    (j : Fin n) {ψ : Cn n → ℂ} (hψ : IsTestFn D ψ) :
    ‖∫ x : Cn n, ((u.ofLp (idx1 j) : L2Fn n) : Cn n → ℂ) x *
        (∑ k : Fin n, dPartial k (dbarPartial k ψ) x)‖ ≤
      (‖gu‖ + (n : ℝ) * ‖fu‖) *
        Real.sqrt (∑ k : Fin n,
          ‖testFnToL2 (hψ.dbarPartial k).1.continuous (hψ.dbarPartial k).2.1‖ ^ 2) := by
  let G : ℝ := Real.sqrt (∑ k : Fin n,
    ‖testFnToL2 (hψ.dbarPartial k).1.continuous (hψ.dbarPartial k).2.1‖ ^ 2)
  have hG_nn : 0 ≤ G := Real.sqrt_nonneg _
  have hG_ge : ∀ k : Fin n,
      ‖testFnToL2 (hψ.dbarPartial k).1.continuous (hψ.dbarPartial k).2.1‖ ≤ G := fun k => by
    rw [← Real.sqrt_sq (norm_nonneg _)]
    exact Real.sqrt_le_sqrt (Finset.single_le_sum
      (f := fun i : Fin n =>
        ‖testFnToL2 (hψ.dbarPartial i).1.continuous (hψ.dbarPartial i).2.1‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
  -- Split `∫ u_j (∑_k ∂_k ∂̄_k ψ)` into the divergence term (`∂̄*u`) plus curl differences (`∂̄u`)
  have hsum_int :
      (∫ x : Cn n, ((u.ofLp (idx1 j) : L2Fn n) : Cn n → ℂ) x *
          (∑ k : Fin n, dPartial k (dbarPartial k ψ) x)) =
        (∑ k : Fin n, ∫ x : Cn n,
            ((u.ofLp (idx1 k) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial j ψ) x) +
          ∑ k : Fin n,
            ((∫ x : Cn n,
                ((u.ofLp (idx1 j) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial k ψ) x) -
              ∫ x : Cn n,
                ((u.ofLp (idx1 k) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial j ψ) x) := by
    have hmul : (fun x : Cn n => ((u.ofLp (idx1 j) : L2Fn n) : Cn n → ℂ) x *
          (∑ k : Fin n, dPartial k (dbarPartial k ψ) x)) =
        fun x : Cn n => ∑ k : Fin n,
          ((u.ofLp (idx1 j) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial k ψ) x := by
      ext x; rw [Finset.mul_sum]
    have hint : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun x : Cn n =>
          ((u.ofLp (idx1 j) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial k ψ) x) volume :=
      fun k _ => integrable_l2Fn_mul_compactSupport (u.ofLp (idx1 j))
        ((hψ.dbarPartial k).dPartial k).1.continuous ((hψ.dbarPartial k).dPartial k).2.1
    rw [hmul, integral_finsetSum Finset.univ hint, Finset.sum_sub_distrib, add_sub_cancel]
  -- Bound Term 1 via `hgu` applied to the `(0,0)`-test form `w₀ _ x = star (dbarPartial j ψ x)`
  let w₀ : MultiIdx n 0 → Cn n → ℂ := fun _ x => star (dbarPartial j ψ x)
  have hw₀ : ∀ I : MultiIdx n 0, IsTestFn D (w₀ I) := fun _ => isTestFn_star_comp (hψ.dbarPartial j)
  have hterm1_eq :
      (∑ k : Fin n, ∫ x : Cn n,
          ((u.ofLp (idx1 k) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial j ψ) x) =
        ⟪testFormToL2 w₀ hw₀, gu⟫_ℂ := by
    rw [← hgu.2 _ _ (supportedIn_testFormToL2 w₀ hw₀) (isDbar_testForm w₀ hw₀),
      PiLp.inner_apply, ← (equivMultiIdxOne n).sum_comp]
    refine Finset.sum_congr rfl fun k _ => ?_
    change (∫ x : Cn n,
        ((u.ofLp (idx1 k) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial j ψ) x) =
      ⟪(testFormToL2 (classicalDbarCoeff w₀) (isTestFn_classicalDbarCoeff hw₀)).ofLp (idx1 k),
        u.ofLp (idx1 k)⟫_ℂ
    rw [testFormToL2_ofLp, L2.inner_def]
    refine integral_congr_ae ?_
    have hcoeff_test := isTestFn_classicalDbarCoeff hw₀ (idx1 k)
    filter_upwards [coeFn_testFnToL2 hcoeff_test.1.continuous hcoeff_test.2.1] with x hx
    have hcoeff_val : classicalDbarCoeff w₀ (idx1 k) x = star (dPartial k (dbarPartial j ψ) x) := by
      unfold classicalDbarCoeff
      dsimp [idx1]
      rw [sum_attach_singleton, wedgeSign_singleton, one_mul]
      exact (star_dPartial k (dbarPartial j ψ) x).symm
    rw [hx, hcoeff_val]
    simp [RCLike.inner_apply, mul_comm]
  have hw₀_norm : ‖testFormToL2 w₀ hw₀‖ ≤ G := by
    have hsq : ‖testFormToL2 w₀ hw₀‖ ^ 2 =
        ‖testFnToL2 (hψ.dbarPartial j).1.continuous (hψ.dbarPartial j).2.1‖ ^ 2 := by
      rw [L2Form.norm_sq_eq_sum, Fintype.sum_unique, testFormToL2_ofLp,
        ← L2Fn.integral_norm_sq, ← L2Fn.integral_norm_sq]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 (hw₀ default).1.continuous (hw₀ default).2.1,
        coeFn_testFnToL2 (hψ.dbarPartial j).1.continuous (hψ.dbarPartial j).2.1] with x hx1 hx2
      rw [hx1, hx2]
      simp [w₀]
    have h0 : ‖testFormToL2 w₀ hw₀‖ =
        ‖testFnToL2 (hψ.dbarPartial j).1.continuous (hψ.dbarPartial j).2.1‖ := by
      nlinarith [norm_nonneg (testFormToL2 w₀ hw₀),
        norm_nonneg (testFnToL2 (hψ.dbarPartial j).1.continuous (hψ.dbarPartial j).2.1)]
    exact h0 ▸ hG_ge j
  have hterm1_le :
      ‖∑ k : Fin n, ∫ x : Cn n,
          ((u.ofLp (idx1 k) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial j ψ) x‖ ≤
        ‖gu‖ * G := by
    rw [hterm1_eq]
    calc ‖⟪testFormToL2 w₀ hw₀, gu⟫_ℂ‖
        ≤ ‖testFormToL2 w₀ hw₀‖ * ‖gu‖ := norm_inner_le_norm _ _
      _ ≤ G * ‖gu‖ := mul_le_mul_of_nonneg_right hw₀_norm (norm_nonneg gu)
      _ = ‖gu‖ * G := mul_comm _ _
  -- Bound each summand of Term 2 via `hfu` applied to `dPartial k ψ` on `{j, k}`
  have hterm2_each : ∀ k : Fin n,
      ‖(∫ x : Cn n, ((u.ofLp (idx1 j) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial k ψ) x) -
        ∫ x : Cn n, ((u.ofLp (idx1 k) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial j ψ) x‖ ≤
        ‖fu‖ * G := by
    intro k
    by_cases hjk : j = k
    · subst hjk
      rw [sub_self, norm_zero]
      exact mul_nonneg (norm_nonneg fu) hG_nn
    · let J : MultiIdx n (0 + 1 + 1) := ⟨{j, k}, Finset.card_pair hjk⟩
      have hfu_eq := hfu.2 J (dPartial k ψ) (hψ.dPartial k)
      have herase_j : J.erase j (Finset.mem_insert_self j {k}) = idx1 k := by
        apply Subtype.ext
        dsimp [MultiIdx.erase, J, idx1]
        exact Finset.erase_insert (Finset.notMem_singleton.mpr hjk)
      have herase_k :
          J.erase k (Finset.mem_insert_of_mem (Finset.mem_singleton_self k)) = idx1 j := by
        apply Subtype.ext
        dsimp [MultiIdx.erase, J, idx1]
        rw [Finset.pair_comm j k]
        exact Finset.erase_insert (Finset.notMem_singleton.mpr (Ne.symm hjk))
      have hcomm_j : ∀ x : Cn n,
          dbarPartial j (dPartial k ψ) x = dPartial k (dbarPartial j ψ) x :=
        fun x => (dPartial_dbarPartial_comm (hψ.1.of_le (by simp)) k j x).symm
      have hcomm_k : ∀ x : Cn n,
          dbarPartial k (dPartial k ψ) x = dPartial k (dbarPartial k ψ) x :=
        fun x => (dPartial_dbarPartial_comm (hψ.1.of_le (by simp)) k k x).symm
      have hrhs_simp :
          (-∑ i ∈ J.1.attach, wedgeSign J.1 i.1 *
              ∫ x : Cn n, ((u.ofLp (J.erase i.1 i.2) : L2Fn n) : Cn n → ℂ) x *
                dbarPartial i.1 (dPartial k ψ) x) =
            wedgeSign ({j, k} : Finset (Fin n)) j *
              ((∫ x : Cn n,
                  ((u.ofLp (idx1 j) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial k ψ) x) -
                ∫ x : Cn n,
                  ((u.ofLp (idx1 k) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial j ψ) x) := by
        dsimp only [J]
        rw [sum_attach_pair hjk, herase_j, herase_k, wedgeSign_pair_neg hjk]
        simp_rw [hcomm_j, hcomm_k]
        ring
      rw [hrhs_simp] at hfu_eq
      have hdiff_norm :
          ‖(∫ x : Cn n, ((u.ofLp (idx1 j) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial k ψ) x) -
            ∫ x : Cn n, ((u.ofLp (idx1 k) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial j ψ) x‖ =
          ‖∫ x : Cn n, ((fu.ofLp J : L2Fn n) : Cn n → ℂ) x * dPartial k ψ x‖ := by
        have h1 := congrArg norm hfu_eq.symm
        rwa [norm_mul, norm_wedgeSign, one_mul] at h1
      have hψk_star := isTestFn_star_comp (hψ.dPartial k)
      let ψk_L2 : L2Fn n := testFnToL2 hψk_star.1.continuous hψk_star.2.1
      have hinner_eq :
          (∫ x : Cn n, ((fu.ofLp J : L2Fn n) : Cn n → ℂ) x * dPartial k ψ x) =
            ⟪ψk_L2, fu.ofLp J⟫_ℂ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_testFnToL2 hψk_star.1.continuous hψk_star.2.1] with x hx
        rw [hx]
        simp [RCLike.inner_apply, mul_comm]
      have hψk_norm : ‖ψk_L2‖ ≤ G := by
        have hsq1 : ‖ψk_L2‖ ^ 2 = ∫ x : Cn n, ‖dPartial k ψ x‖ ^ 2 := by
          rw [← L2Fn.integral_norm_sq]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_testFnToL2 hψk_star.1.continuous hψk_star.2.1] with x hx
          rw [hx]
          simp
        have hsq2 : ‖testFnToL2 (hψ.dbarPartial k).1.continuous (hψ.dbarPartial k).2.1‖ ^ 2 =
            ∫ x : Cn n, ‖dbarPartial k ψ x‖ ^ 2 := by
          rw [← L2Fn.integral_norm_sq]
          refine integral_congr_ae ?_
          filter_upwards [coeFn_testFnToL2 (hψ.dbarPartial k).1.continuous
            (hψ.dbarPartial k).2.1] with x hx
          rw [hx]
        have hsq : ‖ψk_L2‖ ^ 2 =
            ‖testFnToL2 (hψ.dbarPartial k).1.continuous (hψ.dbarPartial k).2.1‖ ^ 2 := by
          rw [hsq1, hsq2, integral_norm_sq_dPartial_eq_dbarPartial hψ k]
        have h0 : ‖ψk_L2‖ =
            ‖testFnToL2 (hψ.dbarPartial k).1.continuous (hψ.dbarPartial k).2.1‖ := by
          nlinarith [norm_nonneg ψk_L2,
            norm_nonneg (testFnToL2 (hψ.dbarPartial k).1.continuous (hψ.dbarPartial k).2.1)]
        exact h0 ▸ hG_ge k
      have hfuJ_le : ‖fu.ofLp J‖ ≤ ‖fu‖ := by
        rw [← Real.sqrt_sq (norm_nonneg (fu.ofLp J)), ← Real.sqrt_sq (norm_nonneg fu),
          L2Form.norm_sq_eq_sum]
        exact Real.sqrt_le_sqrt (Finset.single_le_sum
          (f := fun K : MultiIdx n (0 + 1 + 1) => ‖fu.ofLp K‖ ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ J))
      rw [hdiff_norm, hinner_eq]
      calc ‖⟪ψk_L2, fu.ofLp J⟫_ℂ‖
          ≤ ‖ψk_L2‖ * ‖fu.ofLp J‖ := norm_inner_le_norm _ _
        _ ≤ G * ‖fu‖ := mul_le_mul hψk_norm hfuJ_le (norm_nonneg _) hG_nn
        _ = ‖fu‖ * G := mul_comm _ _
  have hterm2_le :
      ‖∑ k : Fin n,
          ((∫ x : Cn n, ((u.ofLp (idx1 j) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial k ψ) x) -
            ∫ x : Cn n, ((u.ofLp (idx1 k) : L2Fn n) : Cn n → ℂ) x * dPartial k (dbarPartial j ψ) x)‖ ≤
        (n : ℝ) * (‖fu‖ * G) := by
    calc ‖∑ k : Fin n, _‖
        ≤ ∑ k : Fin n, ‖_‖ := norm_sum_le _ _
      _ ≤ ∑ _ : Fin n, (‖fu‖ * G) := Finset.sum_le_sum fun k _ => hterm2_each k
      _ = (n : ℝ) * (‖fu‖ * G) := by simp
  rw [hsum_int]
  calc ‖_ + _‖
      ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
    _ ≤ ‖gu‖ * G + (n : ℝ) * (‖fu‖ * G) := add_le_add hterm1_le hterm2_le
    _ = (‖gu‖ + (n : ℝ) * ‖fu‖) * G := by ring

private def testFnSubmodule {n : ℕ} (D₀ : Set (Cn n)) : Submodule ℂ (Cn n → ℂ) where
  carrier := {φ | IsTestFn D₀ φ}
  zero_mem' := isTestFn_zero D₀
  add_mem' := IsTestFn.add
  smul_mem' c _ hφ := hφ.smul c

private abbrev GradFnSpace (n : ℕ) : Type := PiLp 2 (fun _ : Fin n => L2Fn n)

private noncomputable def embedFnLM {n : ℕ} (D₀ : Set (Cn n)) :
    testFnSubmodule D₀ →ₗ[ℂ] L2Fn n where
  toFun φ := testFnToL2 φ.2.1.continuous φ.2.2.1
  map_add' φ ψ := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_testFnToL2 (φ + ψ).2.1.continuous (φ + ψ).2.2.1,
      Lp.coeFn_add (testFnToL2 φ.2.1.continuous φ.2.2.1) (testFnToL2 ψ.2.1.continuous ψ.2.2.1),
      coeFn_testFnToL2 φ.2.1.continuous φ.2.2.1,
      coeFn_testFnToL2 ψ.2.1.continuous ψ.2.2.1] with x hx hadd hφ hψ
    rw [hx, hadd, Pi.add_apply, hφ, hψ]; rfl
  map_smul' c φ := by
    rw [RingHom.id_apply, Lp.ext_iff]
    filter_upwards [coeFn_testFnToL2 (c • φ).2.1.continuous (c • φ).2.2.1,
      Lp.coeFn_smul c (testFnToL2 φ.2.1.continuous φ.2.2.1),
      coeFn_testFnToL2 φ.2.1.continuous φ.2.2.1] with x hx hsm hφ
    rw [hx, hsm, Pi.smul_apply, hφ]; rfl

private noncomputable def gradFnLM {n : ℕ} (D₀ : Set (Cn n)) :
    testFnSubmodule D₀ →ₗ[ℂ] GradFnSpace n where
  toFun φ := WithLp.toLp 2 fun k =>
    testFnToL2 (φ.2.dbarPartial k).1.continuous (φ.2.dbarPartial k).2.1
  map_add' φ ψ := by
    apply WithLp.ofLp_injective 2; funext k; rw [Lp.ext_iff]
    filter_upwards [coeFn_testFnToL2 ((φ + ψ).2.dbarPartial k).1.continuous
        ((φ + ψ).2.dbarPartial k).2.1,
      Lp.coeFn_add (testFnToL2 (φ.2.dbarPartial k).1.continuous (φ.2.dbarPartial k).2.1)
        (testFnToL2 (ψ.2.dbarPartial k).1.continuous (ψ.2.dbarPartial k).2.1),
      coeFn_testFnToL2 (φ.2.dbarPartial k).1.continuous (φ.2.dbarPartial k).2.1,
      coeFn_testFnToL2 (ψ.2.dbarPartial k).1.continuous (ψ.2.dbarPartial k).2.1]
      with x hx hadd hφ hψ
    change _ = ((testFnToL2 (φ.2.dbarPartial k).1.continuous (φ.2.dbarPartial k).2.1 +
      testFnToL2 (ψ.2.dbarPartial k).1.continuous (ψ.2.dbarPartial k).2.1 : L2Fn n) : Cn n → ℂ) x
    rw [hx, hadd, Pi.add_apply, hφ, hψ]
    exact dbarPartial_add (φ.2.1.of_le (by simp)) (ψ.2.1.of_le (by simp)) k x
  map_smul' c φ := by
    rw [RingHom.id_apply]
    apply WithLp.ofLp_injective 2; funext k; rw [Lp.ext_iff]
    filter_upwards [coeFn_testFnToL2 ((c • φ).2.dbarPartial k).1.continuous
        ((c • φ).2.dbarPartial k).2.1,
      Lp.coeFn_smul c (testFnToL2 (φ.2.dbarPartial k).1.continuous (φ.2.dbarPartial k).2.1),
      coeFn_testFnToL2 (φ.2.dbarPartial k).1.continuous (φ.2.dbarPartial k).2.1]
      with x hx hsm hφ
    change _ = ((c • testFnToL2 (φ.2.dbarPartial k).1.continuous
      (φ.2.dbarPartial k).2.1 : L2Fn n) : Cn n → ℂ) x
    rw [hx, hsm, Pi.smul_apply, hφ, smul_eq_mul]
    exact dbarPartial_const_mul c (φ.2.1.of_le (by simp)) k x

private noncomputable def lapTestFn {n : ℕ} (φ : Cn n → ℂ) (x : Cn n) : ℂ :=
  ∑ k : Fin n, dPartial k (dbarPartial k φ) x

private lemma isTestFn_lapTestFn {n : ℕ} {D₀ : Set (Cn n)} {φ : Cn n → ℂ} (hφ : IsTestFn D₀ φ) :
    IsTestFn D₀ (lapTestFn φ) :=
  IsTestFn.finset_sum Finset.univ fun k _ => (hφ.dbarPartial k).dPartial k

private noncomputable def lapFnLM {n : ℕ} (D₀ : Set (Cn n)) :
    testFnSubmodule D₀ →ₗ[ℂ] L2Fn n where
  toFun φ := testFnToL2 (isTestFn_lapTestFn φ.2).1.continuous (isTestFn_lapTestFn φ.2).2.1
  map_add' φ ψ := by
    rw [Lp.ext_iff]
    filter_upwards [coeFn_testFnToL2 (isTestFn_lapTestFn (φ + ψ).2).1.continuous
        (isTestFn_lapTestFn (φ + ψ).2).2.1,
      Lp.coeFn_add (testFnToL2 (isTestFn_lapTestFn φ.2).1.continuous (isTestFn_lapTestFn φ.2).2.1)
        (testFnToL2 (isTestFn_lapTestFn ψ.2).1.continuous (isTestFn_lapTestFn ψ.2).2.1),
      coeFn_testFnToL2 (isTestFn_lapTestFn φ.2).1.continuous (isTestFn_lapTestFn φ.2).2.1,
      coeFn_testFnToL2 (isTestFn_lapTestFn ψ.2).1.continuous (isTestFn_lapTestFn ψ.2).2.1]
      with x hx hadd hφ hψ
    rw [hx, hadd, Pi.add_apply, hφ, hψ]
    dsimp [lapTestFn]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdb : dbarPartial k (φ.1 + ψ.1) = fun y => dbarPartial k φ.1 y + dbarPartial k ψ.1 y := by
      ext y; exact dbarPartial_add (φ.2.1.of_le (by simp)) (ψ.2.1.of_le (by simp)) k y
    rw [hdb]
    exact dPartial_add ((φ.2.dbarPartial k).1.of_le (by simp))
      ((ψ.2.dbarPartial k).1.of_le (by simp)) k x
  map_smul' c φ := by
    rw [RingHom.id_apply, Lp.ext_iff]
    filter_upwards [coeFn_testFnToL2 (isTestFn_lapTestFn (c • φ).2).1.continuous
        (isTestFn_lapTestFn (c • φ).2).2.1,
      Lp.coeFn_smul c
        (testFnToL2 (isTestFn_lapTestFn φ.2).1.continuous (isTestFn_lapTestFn φ.2).2.1),
      coeFn_testFnToL2 (isTestFn_lapTestFn φ.2).1.continuous (isTestFn_lapTestFn φ.2).2.1]
      with x hx hsm hφ
    rw [hx, hsm, Pi.smul_apply, hφ, smul_eq_mul]
    dsimp [lapTestFn]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdb : dbarPartial k (c • φ.1) = fun y => c * dbarPartial k φ.1 y := by
      ext y; exact dbarPartial_const_mul c (φ.2.1.of_le (by simp)) k y
    rw [hdb]
    exact dPartial_const_mul c ((φ.2.dbarPartial k).1.of_le (by simp)) k x

private lemma inner_gradFnLM_eq_neg_inner_lapFnLM {n : ℕ} {D₀ : Set (Cn n)}
    (φ₁ φ₂ : testFnSubmodule D₀) :
    ⟪gradFnLM D₀ φ₁, gradFnLM D₀ φ₂⟫_ℂ = -⟪embedFnLM D₀ φ₁, lapFnLM D₀ φ₂⟫_ℂ := by
  have hrhs : ⟪embedFnLM D₀ φ₁, lapFnLM D₀ φ₂⟫_ℂ =
      ∑ k : Fin n, ∫ x : Cn n, dPartial k (dbarPartial k φ₂.1) x * star (φ₁.1 x) := by
    change ⟪testFnToL2 φ₁.2.1.continuous φ₁.2.2.1,
      testFnToL2 (isTestFn_lapTestFn φ₂.2).1.continuous
        (isTestFn_lapTestFn φ₂.2).2.1⟫_ℂ = _
    rw [L2.inner_def]
    have hae : (∫ x : Cn n,
          ⟪(testFnToL2 φ₁.2.1.continuous φ₁.2.2.1 : Cn n → ℂ) x,
            (testFnToL2 (isTestFn_lapTestFn φ₂.2).1.continuous
              (isTestFn_lapTestFn φ₂.2).2.1 : Cn n → ℂ) x⟫_ℂ) =
        ∫ x : Cn n, ∑ k : Fin n, dPartial k (dbarPartial k φ₂.1) x * star (φ₁.1 x) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 φ₁.2.1.continuous φ₁.2.2.1,
        coeFn_testFnToL2 (isTestFn_lapTestFn φ₂.2).1.continuous
          (isTestFn_lapTestFn φ₂.2).2.1] with x hx1 hx2
      rw [hx1, hx2]
      simp only [RCLike.inner_apply, ← Complex.star_def, lapTestFn, Finset.sum_mul]
    have hint : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun x : Cn n => dPartial k (dbarPartial k φ₂.1) x * star (φ₁.1 x)) volume := by
      intro k _
      have hd := (φ₂.2.dbarPartial k).dPartial k
      have hst := isTestFn_star_comp φ₁.2
      exact (hd.1.continuous.mul hst.1.continuous).integrable_of_hasCompactSupport hst.2.1.mul_left
    rw [hae, integral_finsetSum Finset.univ hint]
  rw [hrhs, ← Finset.sum_neg_distrib, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc1 : ContDiffOn ℝ 1 (dbarPartial k φ₂.1) univ :=
    ((φ₂.2.dbarPartial k).1.of_le (by simp)).contDiffOn
  rw [integral_dPartial_mul_eq_neg isOpen_univ hc1
      ((isTestFn_star_comp φ₁.2).mono (subset_univ D₀)) k, neg_neg]
  change ⟪testFnToL2 (φ₁.2.dbarPartial k).1.continuous (φ₁.2.dbarPartial k).2.1,
    testFnToL2 (φ₂.2.dbarPartial k).1.continuous (φ₂.2.dbarPartial k).2.1⟫_ℂ = _
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testFnToL2 (φ₁.2.dbarPartial k).1.continuous (φ₁.2.dbarPartial k).2.1,
    coeFn_testFnToL2 (φ₂.2.dbarPartial k).1.continuous (φ₂.2.dbarPartial k).2.1] with x hx1 hx2
  rw [hx1, hx2, ← star_dbarPartial]
  simp [RCLike.inner_apply]

private lemma lapTestFn_star_comp {n : ℕ} {D : Set (Cn n)} {χ : Cn n → ℂ} (hχ : IsTestFn D χ)
    (x : Cn n) :
    lapTestFn (fun y => star (χ y)) x = star (lapTestFn χ x) := by
  dsimp [lapTestFn]
  change (∑ k : Fin n, dPartial k (dbarPartial k (fun y => star (χ y))) x) =
    (starRingEnd ℂ) (∑ k : Fin n, dPartial k (dbarPartial k χ) x)
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 : dbarPartial k (fun y => star (χ y)) = fun y => star (dPartial k χ y) := by
    ext y; exact (star_dPartial k χ y).symm
  rw [h1, ← star_dbarPartial k (dPartial k χ) x,
    dPartial_dbarPartial_comm (hχ.1.of_le (by simp)) k k x]
  rfl

set_option maxHeartbeats 800000 in
private lemma scalar_dirichlet_harmonic_decomp_fn {n : ℕ} (hn : 1 ≤ n)
    {D D₀ : Set (Cn n)} (hD_open : IsOpen D) (hD₀_sub : D₀ ⊆ D)
    (hD₀_bdd : Bornology.IsBounded D₀) {R : ℝ} (hdiam : Metric.diam D₀ ≤ R) (hR : 0 < R)
    (u : L2Form n (0 + 1)) (hu : InV D u) (j : Fin n) :
    ∃ vj : L2Fn n,
      (vj : Cn n → ℂ) =ᵐ[volume.restrict D₀ᶜ] 0 ∧
      sobolevNormSqFn 1 0 vj ≤
        ENNReal.ofReal (((n : ℝ) + 1) ^ 2 * (4 * (R + 1) ^ 2 + (Real.pi ^ 2)⁻¹) * Qform D u) ∧
      IsHarmonicOn D₀ (((u.ofLp (idx1 j) - vj : L2Fn n) : Cn n → ℂ)) := by
  rcases hu with ⟨_, ⟨fu, hfu⟩, ⟨gu, hgu⟩⟩
  have hQ : Qform D u = ‖fu‖ ^ 2 + ‖gu‖ ^ 2 := Qform_eq hD_open hfu hgu
  have hQu_nn : 0 ≤ Qform D u := by rw [hQ]; positivity
  let M : ℝ := ((n : ℝ) + 1) * Real.sqrt (Qform D u)
  have hM_nn : 0 ≤ M := mul_nonneg (by positivity) (Real.sqrt_nonneg _)
  have hgu_le : ‖gu‖ ≤ Real.sqrt (Qform D u) := by
    rw [← Real.sqrt_sq (norm_nonneg gu)]
    exact Real.sqrt_le_sqrt (by rw [hQ]; linarith [sq_nonneg ‖fu‖])
  have hfu_le : ‖fu‖ ≤ Real.sqrt (Qform D u) := by
    rw [← Real.sqrt_sq (norm_nonneg fu)]
    exact Real.sqrt_le_sqrt (by rw [hQ]; linarith [sq_nonneg ‖gu‖])
  have hM_ge : ‖gu‖ + (n : ℝ) * ‖fu‖ ≤ M := by
    dsimp [M]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  let uj : L2Fn n := u.ofLp (idx1 j)
  let Φ : testFnSubmodule D₀ →ₗ[ℂ] ℂ :=
    { toFun := fun φ => -⟪uj, lapFnLM D₀ φ⟫_ℂ
      map_add' := fun φ ψ => by simp [map_add, inner_add_right]; ring
      map_smul' := fun c φ => by simp [map_smul, inner_smul_right] }
  have hΦ_bound : ∀ φ : testFnSubmodule D₀, ‖Φ φ‖ ≤ M * ‖gradFnLM D₀ φ‖ := by
    intro φ
    let ψ : Cn n → ℂ := fun x => star (φ.1 x)
    have hψ_D₀ : IsTestFn D₀ ψ := isTestFn_star_comp φ.2
    have hψ_D : IsTestFn D ψ := hψ_D₀.mono hD₀_sub
    have hΦ_eq : ‖Φ φ‖ = ‖∫ x : Cn n, (uj : Cn n → ℂ) x * lapTestFn ψ x‖ := by
      change ‖-⟪uj, lapFnLM D₀ φ⟫_ℂ‖ = _
      rw [norm_neg]
      dsimp [lapFnLM]
      rw [L2.inner_def]
      have hconj : (∫ x : Cn n,
            ⟪(uj : Cn n → ℂ) x,
              (testFnToL2 (isTestFn_lapTestFn φ.2).1.continuous
                (isTestFn_lapTestFn φ.2).2.1 : Cn n → ℂ) x⟫_ℂ) =
          (starRingEnd ℂ) (∫ x : Cn n, (uj : Cn n → ℂ) x * lapTestFn ψ x) := by
        rw [← integral_conj]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_testFnToL2 (isTestFn_lapTestFn φ.2).1.continuous
          (isTestFn_lapTestFn φ.2).2.1] with x hx
        rw [hx]
        have hst : lapTestFn ψ x = star (lapTestFn φ.1 x) := lapTestFn_star_comp φ.2 x
        rw [hst]
        simp [RCLike.inner_apply, mul_comm]
      rw [hconj, RCLike.norm_conj]
    have hgrad_eq :
        (∑ k : Fin n, ‖testFnToL2 (hψ_D.dbarPartial k).1.continuous (hψ_D.dbarPartial k).2.1‖ ^ 2) =
          ‖gradFnLM D₀ φ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun k _ => ?_
      dsimp [gradFnLM]
      have h1 : ‖testFnToL2 (hψ_D.dbarPartial k).1.continuous (hψ_D.dbarPartial k).2.1‖ ^ 2 =
          ∫ x : Cn n, ‖dPartial k φ.1 x‖ ^ 2 := by
        rw [← L2Fn.integral_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_testFnToL2 (hψ_D.dbarPartial k).1.continuous
          (hψ_D.dbarPartial k).2.1] with x hx
        rw [hx]
        have hd : dbarPartial k ψ x = star (dPartial k φ.1 x) := (star_dPartial k φ.1 x).symm
        rw [hd, norm_star]
      have h2 : ‖testFnToL2 (φ.2.dbarPartial k).1.continuous (φ.2.dbarPartial k).2.1‖ ^ 2 =
          ∫ x : Cn n, ‖dbarPartial k φ.1 x‖ ^ 2 := by
        rw [← L2Fn.integral_norm_sq]
        refine integral_congr_ae ?_
        filter_upwards [coeFn_testFnToL2 (φ.2.dbarPartial k).1.continuous
          (φ.2.dbarPartial k).2.1] with x hx
        rw [hx]
      rw [h1, h2, integral_norm_sq_dPartial_eq_dbarPartial φ.2 k]
    rw [hΦ_eq]
    calc ‖∫ x : Cn n, (uj : Cn n → ℂ) x * lapTestFn ψ x‖
        ≤ (‖gu‖ + (n : ℝ) * ‖fu‖) *
            Real.sqrt (∑ k : Fin n,
              ‖testFnToL2 (hψ_D.dbarPartial k).1.continuous (hψ_D.dbarPartial k).2.1‖ ^ 2) :=
          laplacian_testFn_bound hfu hgu j hψ_D
      _ = (‖gu‖ + (n : ℝ) * ‖fu‖) * ‖gradFnLM D₀ φ‖ := by
          rw [hgrad_eq, Real.sqrt_sq (norm_nonneg _)]
      _ ≤ M * ‖gradFnLM D₀ φ‖ := mul_le_mul_of_nonneg_right hM_ge (norm_nonneg _)
  have hΦ_well_def : ∀ φ₁ φ₂ : testFnSubmodule D₀,
      gradFnLM D₀ φ₁ = gradFnLM D₀ φ₂ → Φ φ₁ = Φ φ₂ := by
    intro φ₁ φ₂ heq
    have h0 : gradFnLM D₀ (φ₁ - φ₂) = 0 := by rw [map_sub, heq, sub_self]
    have hb := hΦ_bound (φ₁ - φ₂)
    rw [h0, norm_zero, mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by rwa [map_sub] at hb))
  let S : Submodule ℂ (GradFnSpace n) := (gradFnLM D₀).range
  let ℓ_lin : S →ₗ[ℂ] ℂ :=
    { toFun := fun x => Φ (Classical.choose x.2)
      map_add' := fun x y => by
        have hx := Classical.choose_spec x.2
        have hy := Classical.choose_spec y.2
        have hxy := Classical.choose_spec (x + y).2
        have hsum : gradFnLM D₀ (Classical.choose x.2 + Classical.choose y.2) = (x + y).1 := by
          rw [map_add, hx, hy]; rfl
        rw [hΦ_well_def _ _ (hxy.trans hsum.symm), map_add]
      map_smul' := fun c x => by
        have hx := Classical.choose_spec x.2
        have hcx := Classical.choose_spec (c • x).2
        have hsm : gradFnLM D₀ (c • Classical.choose x.2) = (c • x).1 := by
          rw [map_smul, hx]; rfl
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [hΦ_well_def _ _ (hcx.trans hsm.symm), map_smul, smul_eq_mul] }
  have hℓ_bound : ∀ x : S, ‖ℓ_lin x‖ ≤ M * ‖x‖ := by
    intro x
    have hx := Classical.choose_spec x.2
    simpa [ℓ_lin, hx] using hΦ_bound (Classical.choose x.2)
  let ℓ₀ : StrongDual ℂ S := ℓ_lin.mkContinuous M hℓ_bound
  have hℓ₀_norm : ‖ℓ₀‖ ≤ M := ℓ₀.opNorm_le_bound hM_nn hℓ_bound
  obtain ⟨ℓ, hℓ_ext, hℓ_norm⟩ := exists_extension_norm_eq S ℓ₀
  let g₀ : GradFnSpace n := (InnerProductSpace.toDual ℂ (GradFnSpace n)).symm ℓ
  let G₀ : Submodule ℂ (GradFnSpace n) := S.topologicalClosure
  have : CompleteSpace G₀ := S.isClosed_topologicalClosure.completeSpace_coe
  let g : GradFnSpace n := (G₀.starProjection g₀ : GradFnSpace n)
  have hg_mem_closure : g ∈ closure (S : Set (GradFnSpace n)) := by
    rw [← S.topologicalClosure_coe]
    exact G₀.starProjection_apply_mem g₀
  have hg_norm : ‖g‖ ≤ M := by
    calc ‖g‖
        ≤ ‖g₀‖ := G₀.norm_starProjection_apply_le g₀
      _ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ ℓ
      _ = ‖ℓ₀‖ := hℓ_norm
      _ ≤ M := hℓ₀_norm
  have hg_norm_sq : ‖g‖ ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * Qform D u := by
    calc ‖g‖ ^ 2
        ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg g) hg_norm 2
      _ = ((n : ℝ) + 1) ^ 2 * Qform D u := by
          dsimp [M]
          rw [mul_pow, Real.sq_sqrt hQu_nn]
  have hg_repr : ∀ φ : testFnSubmodule D₀, ⟪g, gradFnLM D₀ φ⟫_ℂ = Φ φ := by
    intro φ
    have hφS : gradFnLM D₀ φ ∈ S := ⟨φ, rfl⟩
    have hφG₀ : gradFnLM D₀ φ ∈ G₀ := S.le_topologicalClosure hφS
    have horth : ⟪g₀ - g, gradFnLM D₀ φ⟫_ℂ = 0 := by
      have hmem := G₀.sub_starProjection_mem_orthogonal g₀
      exact inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal G₀ (g₀ - g)).mp hmem (gradFnLM D₀ φ) hφG₀)
    have hg₀_eq : ⟪g₀, gradFnLM D₀ φ⟫_ℂ = Φ φ := by
      let x : S := ⟨gradFnLM D₀ φ, hφS⟩
      calc ⟪g₀, gradFnLM D₀ φ⟫_ℂ
          = ℓ (gradFnLM D₀ φ) := InnerProductSpace.toDual_symm_apply
        _ = ℓ x := rfl
        _ = ℓ₀ x := hℓ_ext x
        _ = Φ (Classical.choose x.2) := rfl
        _ = Φ φ := hΦ_well_def _ φ (Classical.choose_spec x.2)
    have hsub : ⟪g₀ - g, gradFnLM D₀ φ⟫_ℂ = ⟪g₀, gradFnLM D₀ φ⟫_ℂ - ⟪g, gradFnLM D₀ φ⟫_ℂ :=
      inner_sub_left g₀ g (gradFnLM D₀ φ)
    rw [horth] at hsub
    exact (sub_eq_zero.mp hsub.symm).symm.trans hg₀_eq
  obtain ⟨xseq, hxseq_mem, hxseq_lim⟩ := mem_closure_iff_seq_limit.mp hg_mem_closure
  let φseq : ℕ → testFnSubmodule D₀ := fun m => Classical.choose (hxseq_mem m)
  have hφseq_eq : ∀ m, gradFnLM D₀ (φseq m) = xseq m :=
    fun m => Classical.choose_spec (hxseq_mem m)
  have hgrad_lim : Tendsto (fun m => gradFnLM D₀ (φseq m)) atTop (𝓝 g) :=
    hxseq_lim.congr fun m => (hφseq_eq m).symm
  have hgrad_cauchy : CauchySeq (fun m => gradFnLM D₀ (φseq m)) := hgrad_lim.cauchySeq
  let vseq : ℕ → L2Fn n := fun m => embedFnLM D₀ (φseq m)
  have hv_cauchy : CauchySeq vseq := by
    rw [Metric.cauchySeq_iff] at hgrad_cauchy ⊢
    intro ε hε
    have hc_pos : 0 < 2 * (R + 1) := by linarith
    obtain ⟨N, hN⟩ := hgrad_cauchy (ε / (2 * (R + 1))) (div_pos hε hc_pos)
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ => ?_⟩
    have hpoin := poincare_isTestFn hn hD₀_bdd hdiam hR (φseq m₁ - φseq m₂).2
    have hsum_eq :
        (∑ k : Fin n,
            ‖testFnToL2 (((φseq m₁ - φseq m₂).2).dbarPartial k).1.continuous
              (((φseq m₁ - φseq m₂).2).dbarPartial k).2.1‖ ^ 2) =
          ‖gradFnLM D₀ (φseq m₁) - gradFnLM D₀ (φseq m₂)‖ ^ 2 := by
      rw [← map_sub, PiLp.norm_sq_eq_of_L2]
      rfl
    have hemb_eq :
        testFnToL2 (φseq m₁ - φseq m₂).2.1.continuous (φseq m₁ - φseq m₂).2.2.1 =
          vseq m₁ - vseq m₂ :=
      map_sub (embedFnLM D₀) (φseq m₁) (φseq m₂)
    rw [hemb_eq, hsum_eq] at hpoin
    have hle : ‖vseq m₁ - vseq m₂‖ ≤ 2 * (R + 1) * ‖gradFnLM D₀ (φseq m₁) - gradFnLM D₀ (φseq m₂)‖ := by
      have hsq : ‖vseq m₁ - vseq m₂‖ ^ 2 ≤
          (2 * (R + 1) * ‖gradFnLM D₀ (φseq m₁) - gradFnLM D₀ (φseq m₂)‖) ^ 2 := by
        calc ‖vseq m₁ - vseq m₂‖ ^ 2
            ≤ 4 * (R + 1) ^ 2 * ‖gradFnLM D₀ (φseq m₁) - gradFnLM D₀ (φseq m₂)‖ ^ 2 := hpoin
          _ = (2 * (R + 1) * ‖gradFnLM D₀ (φseq m₁) - gradFnLM D₀ (φseq m₂)‖) ^ 2 := by ring
      nlinarith [norm_nonneg (vseq m₁ - vseq m₂),
        mul_nonneg hc_pos.le (norm_nonneg (gradFnLM D₀ (φseq m₁) - gradFnLM D₀ (φseq m₂)))]
    rw [dist_eq_norm]
    have hlt := hN m₁ hm₁ m₂ hm₂
    rw [dist_eq_norm] at hlt
    calc ‖vseq m₁ - vseq m₂‖
        ≤ 2 * (R + 1) * ‖gradFnLM D₀ (φseq m₁) - gradFnLM D₀ (φseq m₂)‖ := hle
      _ < 2 * (R + 1) * (ε / (2 * (R + 1))) := mul_lt_mul_of_pos_left hlt hc_pos
      _ = ε := mul_div_cancel₀ ε hc_pos.ne'
  obtain ⟨vj, hvj_lim⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  -- 1. `vj` vanishes a.e. outside `D₀`
  have hvj_supp : (vj : Cn n → ℂ) =ᵐ[volume.restrict D₀ᶜ] 0 := by
    let wseq : ℕ → L2Form n 0 := fun m =>
      testFormToL2 (fun _ => (φseq m).1) (fun _ => (φseq m).2)
    let wlim : L2Form n 0 := WithLp.toLp 2 (fun _ => vj)
    have hw_lim : Tendsto wseq atTop (𝓝 wlim) := by
      rw [Metric.tendsto_nhds] at hvj_lim ⊢
      intro ε hε
      filter_upwards [hvj_lim ε hε] with m hm
      have hdist_eq : dist (wseq m) wlim = dist (vseq m) vj := by
        rw [dist_eq_norm, dist_eq_norm]
        have hsq : ‖wseq m - wlim‖ ^ 2 = ‖vseq m - vj‖ ^ 2 := by
          rw [L2Form.norm_sq_eq_sum, Fintype.sum_unique]
          rfl
        nlinarith [norm_nonneg (wseq m - wlim), norm_nonneg (vseq m - vj)]
      rwa [hdist_eq]
    have hw_supp : SupportedIn D₀ wlim :=
      (isClosed_supportedIn D₀ 0).isSeqClosed
        (fun m => supportedIn_testFormToL2 _ _) hw_lim
    exact hw_supp default
  -- 2. `H¹(ℂⁿ)` bound on `vj`
  let K_const : ℝ := 4 * (R + 1) ^ 2 + (Real.pi ^ 2)⁻¹
  have hvj_h1 : sobolevNormSqFn 1 0 vj ≤
      ENNReal.ofReal (((n : ℝ) + 1) ^ 2 * K_const * Qform D u) := by
    let Bseq : ℕ → ℝ := fun m => K_const * ‖gradFnLM D₀ (φseq m)‖ ^ 2
    have hB_lim : Tendsto Bseq atTop (𝓝 (K_const * ‖g‖ ^ 2)) :=
      tendsto_const_nhds.mul ((hgrad_lim.norm).pow 2)
    have hm_bound : ∀ m, sobolevNormSqFn 1 0 (vseq m) ≤ ENNReal.ofReal (Bseq m) := fun m => by
      have hid := sobolevNormSqFn_one_zero_testFn (φseq m).2
      have hpoin := poincare_isTestFn hn hD₀_bdd hdiam hR (φseq m).2
      have hgrad_sq :
          (∑ k : Fin n,
              ‖testFnToL2 (((φseq m).2).dbarPartial k).1.continuous
                (((φseq m).2).dbarPartial k).2.1‖ ^ 2) =
            ‖gradFnLM D₀ (φseq m)‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]; rfl
      change sobolevNormSqFn 1 0 (testFnToL2 (φseq m).2.1.continuous (φseq m).2.2.1) ≤ _
      rw [hid]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hgrad_sq] at hpoin ⊢
      dsimp [Bseq, K_const]
      linarith
    have hlim_le := sobolevNormSqFn_one_zero_le_of_tendsto hvj_lim hB_lim hm_bound
    refine hlim_le.trans (ENNReal.ofReal_le_ofReal ?_)
    have hK_nn : 0 ≤ K_const := by dsimp [K_const]; positivity
    calc K_const * ‖g‖ ^ 2
        ≤ K_const * (((n : ℝ) + 1) ^ 2 * Qform D u) := mul_le_mul_of_nonneg_left hg_norm_sq hK_nn
      _ = ((n : ℝ) + 1) ^ 2 * K_const * Qform D u := by ring
  -- 3. `uj - vj` is harmonic on `D₀`
  have h_inner_eq : ∀ φ : testFnSubmodule D₀, ⟪vj, lapFnLM D₀ φ⟫_ℂ = ⟪uj, lapFnLM D₀ φ⟫_ℂ := by
    intro φ
    have hlhs : Tendsto (fun m => ⟪gradFnLM D₀ (φseq m), gradFnLM D₀ φ⟫_ℂ) atTop
        (𝓝 ⟪g, gradFnLM D₀ φ⟫_ℂ) :=
      ((continuous_id.inner continuous_const).tendsto g).comp hgrad_lim
    have hrhs : Tendsto (fun m => -⟪vseq m, lapFnLM D₀ φ⟫_ℂ) atTop
        (𝓝 (-⟪vj, lapFnLM D₀ φ⟫_ℂ)) :=
      (((continuous_id.inner continuous_const).tendsto vj).comp hvj_lim).neg
    have heq := tendsto_nhds_unique hlhs
      (hrhs.congr fun m => (inner_gradFnLM_eq_neg_inner_lapFnLM (φseq m) φ).symm)
    rw [hg_repr φ] at heq
    exact neg_inj.mp heq.symm
  have hharm : IsHarmonicOn D₀ (((uj - vj : L2Fn n) : Cn n → ℂ)) := by
    intro χ hχ
    let φ : testFnSubmodule D₀ := ⟨fun x => star (χ x), isTestFn_star_comp hχ⟩
    have h0 : ⟪uj - vj, lapFnLM D₀ φ⟫_ℂ = 0 := by
      rw [inner_sub_left, h_inner_eq φ, sub_self]
    have hconj : ⟪uj - vj, lapFnLM D₀ φ⟫_ℂ =
        (starRingEnd ℂ) (∫ x : Cn n,
          ((uj - vj : L2Fn n) : Cn n → ℂ) x * lapTestFn χ x) := by
      dsimp [lapFnLM]
      rw [L2.inner_def, ← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 (isTestFn_lapTestFn φ.2).1.continuous
        (isTestFn_lapTestFn φ.2).2.1] with x hx
      rw [hx]
      have hst : lapTestFn φ.1 x = star (lapTestFn χ x) := lapTestFn_star_comp hχ x
      rw [hst]
      simp [RCLike.inner_apply, mul_comm]
    rw [hconj] at h0
    exact star_eq_zero.mp h0
  exact ⟨vj, hvj_supp, hvj_h1, hharm⟩

private lemma scalar_dirichlet_harmonic_decomp {n : ℕ} (hn : 1 ≤ n)
    {D D₀ : Set (Cn n)} (hD_open : IsOpen D) (hD₀_sub : D₀ ⊆ D)
    (hD₀_bdd : Bornology.IsBounded D₀) {R : ℝ} (hdiam : Metric.diam D₀ ≤ R) (hR : 0 < R)
    (u : L2Form n (0 + 1)) (hu : InV D u) :
    let C_dir : ℝ := (n : ℝ) * ((n : ℝ) + 1) ^ 2 * (4 * (R + 1) ^ 2 + (Real.pi ^ 2)⁻¹)
    ∃ v : L2Form n (0 + 1),
      SupportedIn D₀ v ∧
      sobolevNormSq 1 0 v ≤ ENNReal.ofReal (C_dir * Qform D u) ∧
      ∀ I : MultiIdx n (0 + 1), IsHarmonicOn D₀ (((u - v).ofLp I : L2Fn n) : Cn n → ℂ) := by
  let C_fn : ℝ := ((n : ℝ) + 1) ^ 2 * (4 * (R + 1) ^ 2 + (Real.pi ^ 2)⁻¹)
  choose vj hvj_supp hvj_h1 hvj_harm using
    scalar_dirichlet_harmonic_decomp_fn hn hD_open hD₀_sub hD₀_bdd hdiam hR u hu
  let v : L2Form n (0 + 1) := WithLp.toLp 2 fun I => vj ((equivMultiIdxOne n).symm I)
  refine ⟨v, fun I => hvj_supp ((equivMultiIdxOne n).symm I), ?_, fun I => ?_⟩
  · unfold sobolevNormSq
    rw [← (equivMultiIdxOne n).sum_comp]
    calc (∑ j : Fin n, sobolevNormSqFn 1 0 (v.ofLp (idx1 j)))
        ≤ ∑ j : Fin n, ENNReal.ofReal (C_fn * Qform D u) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj : (equivMultiIdxOne n).symm (idx1 j) = j := (equivMultiIdxOne n).left_inv j
          change sobolevNormSqFn 1 0 (vj ((equivMultiIdxOne n).symm (idx1 j))) ≤ _
          rw [hj]
          exact hvj_h1 j
      _ = (n : ℝ≥0∞) * ENNReal.ofReal (C_fn * Qform D u) := by simp
      _ = ENNReal.ofReal ((n : ℝ) * ((n : ℝ) + 1) ^ 2 *
            (4 * (R + 1) ^ 2 + (Real.pi ^ 2)⁻¹) * Qform D u) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
          congr 1
          dsimp [C_fn]
          ring
  · let j := (equivMultiIdxOne n).symm I
    have hj : idx1 j = I := (equivMultiIdxOne n).right_inv I
    have h_eq : (u - v).ofLp I = u.ofLp (idx1 j) - vj j := by
      change u.ofLp I - vj ((equivMultiIdxOne n).symm I) = _
      rw [hj]
    rw [h_eq]
    exact hvj_harm j

private lemma exterior_ball_of_lipschitzChart {n : ℕ} {D : Set (Cn n)} {p e : Cn n}
    {r_chart : ℝ} {K : ℝ≥0} (hp : p ∈ frontier D)
    (hchart : IsLipschitzBoundaryChart D p e r_chart K) {x : Cn n} (hx : x ∈ D)
    {d : ℝ} (hdist : dist x p = d) (hd_pos : 0 < d) (hd_lt : d < r_chart / 4) :
    ∃ h₀ : Cn n, ∀ h ∈ Metric.ball h₀ ((1 / (4 * (1 + (K : ℝ)))) * d),
      x + h ∈ Dᶜ ∧ 0 < ‖h‖ ∧ ‖h‖ ≤ 2 * d := by
  rcases hchart with ⟨hr_chart, he, g, hLip, hinv, hmem_iff⟩
  have hgp : g p = 0 := lipschitzChart_apply_eq_zero hp hr_chart he hLip hinv hmem_iff
  set c₀ : ℝ := 1 / (4 * (1 + (K : ℝ)))
  set t : ℝ := d / 2
  set y₀ : Cn n := p - (t : ℂ) • e
  set h₀ : Cn n := y₀ - x
  have hK_nn : 0 ≤ (K : ℝ) := NNReal.coe_nonneg K
  have h1K_pos : 0 < 1 + (K : ℝ) := by linarith
  have hc₀_le : c₀ ≤ 1 / 4 := by
    dsimp [c₀]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ht_pos : 0 < t := half_pos hd_pos
  have hte_norm : ‖(t : ℂ) • e‖ = t := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, he, mul_one]
  refine ⟨h₀, fun h hh_ball => ?_⟩
  set y : Cn n := x + h
  have hy_sub_y₀ : y - y₀ = h - h₀ := by
    dsimp [y, h₀]
    abel
  have hy_dist_y₀ : ‖y - y₀‖ < c₀ * d := by
    rw [hy_sub_y₀, ← dist_eq_norm]
    exact Metric.mem_ball.mp hh_ball
  have hc₀d_le : c₀ * d ≤ (1 / 4) * d := mul_le_mul_of_nonneg_right hc₀_le hd_pos.le
  have hy_sub_p : y - p = (y - y₀) - (t : ℂ) • e := by
    dsimp [y₀]
    abel
  have hy_ball_p : y ∈ Metric.ball p r_chart := by
    have hy_norm_p : ‖y - p‖ ≤ ‖y - y₀‖ + d / 2 := by
      calc ‖y - p‖ = ‖(y - y₀) - (t : ℂ) • e‖ := by rw [hy_sub_p]
        _ ≤ ‖y - y₀‖ + ‖(t : ℂ) • e‖ := norm_sub_le _ _
        _ = ‖y - y₀‖ + d / 2 := by rw [hte_norm]
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hy_compl : y ∈ Dᶜ := by
    change y ∉ D
    rw [hmem_iff y hy_ball_p]
    have hy₀_eq : y₀ = p + ((-t : ℝ) : ℂ) • e := by
      simp [y₀, sub_eq_add_neg]
    have hgy₀ : g y₀ = 0 := by
      rw [hy₀_eq, hinv p (-t), hgp]
    have hg_lip : |g y| ≤ (K : ℝ) * (c₀ * d) := by
      have h1 := hLip.dist_le_mul y y₀
      rw [hgy₀, Real.dist_eq, sub_zero, dist_eq_norm] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hy_dist_y₀.le hK_nn)
    have hgy_ge : -((K : ℝ) * (c₀ * d)) ≤ g y := (abs_le.mp hg_lip).1
    have hre_te : (⟪e, (t : ℂ) • e⟫_ℂ).re = t := by
      rw [inner_smul_right, inner_self_eq_norm_sq_to_K, he]
      simp
    have hre_yy₀ : (⟪e, y - y₀⟫_ℂ).re ≤ ‖y - y₀‖ := by
      calc (⟪e, y - y₀⟫_ℂ).re
          ≤ ‖⟪e, y - y₀⟫_ℂ‖ := Complex.re_le_norm _
        _ ≤ ‖e‖ * ‖y - y₀‖ := norm_inner_le_norm _ _
        _ = ‖y - y₀‖ := by rw [he, one_mul]
    have hre_yp : (⟪e, y - p⟫_ℂ).re < c₀ * d - t := by
      rw [hy_sub_p, inner_sub_right, Complex.sub_re, hre_te]
      linarith
    have hc₀_cancel : (1 + (K : ℝ)) * (c₀ * d) = d / 4 := by
      dsimp [c₀]
      field_simp [h1K_pos.ne']
    dsimp [t] at hre_yp
    linarith
  have hh_pos : 0 < ‖h‖ := by
    refine norm_pos_iff.mpr fun hh0 => ?_
    apply hy_compl
    simpa [y, hh0] using hx
  have hh_le : ‖h‖ ≤ 2 * d := by
    have hh_decomp : h = ((y - y₀) - (t : ℂ) • e) + (p - x) := by
      dsimp [y, y₀]
      abel
    have hpx_norm : ‖p - x‖ = d := by
      rw [← dist_eq_norm, dist_comm, hdist]
    have hh_norm : ‖h‖ ≤ ‖y - y₀‖ + d / 2 + d := by
      calc ‖h‖ = ‖((y - y₀) - (t : ℂ) • e) + (p - x)‖ := by rw [← hh_decomp]
        _ ≤ ‖(y - y₀) - (t : ℂ) • e‖ + ‖p - x‖ := norm_add_le _ _
        _ ≤ (‖y - y₀‖ + ‖(t : ℂ) • e‖) + ‖p - x‖ := add_le_add_left (norm_sub_le _ _) _
        _ = ‖y - y₀‖ + d / 2 + d := by rw [hte_norm, hpx_norm]
    linarith
  exact ⟨hy_compl, hh_pos, hh_le⟩

private lemma pointwise_collar_gagliardo_bound {n : ℕ} (hn : 1 ≤ n) {s : ℝ} (hs_pos : 0 < s)
    {D : Set (Cn n)} (hD_meas : MeasurableSet D) {f : L2Fn n}
    (hf : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ] 0) {x : Cn n}
    {d c₀ : ℝ} (hd_pos : 0 < d) (hc₀_pos : 0 < c₀)
    (hball : ∃ h₀ : Cn n, ∀ h ∈ Metric.ball h₀ (c₀ * d),
      x + h ∈ Dᶜ ∧ 0 < ‖h‖ ∧ ‖h‖ ≤ 2 * d) :
    let ω_n : ℝ := (volume (Metric.ball (0 : Cn n) 1)).toReal
    let c_collar : ℝ := (2 : ℝ) ^ (-(2 * (n : ℝ) + 2 * s)) * c₀ ^ (2 * n) * ω_n
    ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s)) ≤
      ENNReal.ofReal (c_collar⁻¹) *
        ∫⁻ h : Cn n,
          ‖((f : L2Fn n) : Cn n → ℂ) (x + h) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
            ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨h₀, hB⟩ := hball
  set B : Set (Cn n) := Metric.ball h₀ (c₀ * d)
  set g₁ : Cn n → ℂ := ((f : L2Fn n) : Cn n → ℂ)
  set ω_n : ℝ := (volume (Metric.ball (0 : Cn n) 1)).toReal
  set c_collar : ℝ := (2 : ℝ) ^ (-(2 * (n : ℝ) + 2 * s)) * c₀ ^ (2 * n) * ω_n
  have hvol1_pos : 0 < volume (Metric.ball (0 : Cn n) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hvol1_lt_top : volume (Metric.ball (0 : Cn n) 1) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos hvol1_pos.ne' hvol1_lt_top.ne
  have hω_ofReal : ENNReal.ofReal ω_n = volume (Metric.ball (0 : Cn n) 1) :=
    ENNReal.ofReal_toReal hvol1_lt_top.ne
  have hc_collar : 0 < c_collar := by dsimp [c_collar]; positivity
  have hvol_B : volume B = ENNReal.ofReal ((c₀ * d) ^ (2 * n)) * ENNReal.ofReal ω_n := by
    dsimp [B]
    rw [MeasureTheory.Measure.addHaar_ball_of_pos volume h₀ (mul_pos hc₀_pos hd_pos),
      finrank_real_cn, hω_ofReal]
  classical
  let g₂ : Cn n → ℂ := fun y => if y ∈ D then g₁ y else 0
  have hg_eq : g₁ =ᵐ[volume] g₂ := by
    filter_upwards [(ae_restrict_iff' hD_meas.compl).mp hf] with y hy
    dsimp [g₂]
    split_ifs with hyD
    · rfl
    · exact hy hyD
  have h_shift : (fun h : Cn n => g₁ (x + h)) =ᵐ[volume] (fun h : Cn n => g₂ (x + h)) :=
    (measurePreserving_add_left volume x).quasiMeasurePreserving.ae_eq_comp hg_eq
  have hexp_nonpos : -(2 * (n : ℝ) + 2 * s) ≤ 0 := by
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    linarith
  have _ := hn
  have h_ae_B : ∀ᵐ h ∂(volume.restrict B),
      ‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal ((2 * d) ^ (-(2 * (n : ℝ) + 2 * s))) ≤
        ‖g₁ (x + h) - g₁ x‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := by
    filter_upwards [ae_restrict_of_ae h_shift, ae_restrict_mem measurableSet_ball] with h hh_eq hhB
    rcases hB h hhB with ⟨hxh_compl, hh_pos, hh_le⟩
    have hxh_not_D : x + h ∉ D := hxh_compl
    have hg₁_zero : g₁ (x + h) = 0 := by
      rw [hh_eq]
      simp [g₂, hxh_not_D]
    rw [hg₁_zero, zero_sub, enorm_neg]
    exact mul_le_mul_of_nonneg_left
      (ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos hh_pos hh_le hexp_nonpos)) zero_le
  have hd_algebra :
      ((2 * d) ^ (-(2 * (n : ℝ) + 2 * s))) * ((c₀ * d) ^ (2 * n) * ω_n) =
        c_collar * d ^ (-2 * s) := by
    have h1 : (2 * d) ^ (-(2 * (n : ℝ) + 2 * s)) =
        (2 : ℝ) ^ (-(2 * (n : ℝ) + 2 * s)) * d ^ (-(2 * (n : ℝ) + 2 * s)) :=
      Real.mul_rpow zero_le_two hd_pos.le
    have h2 : (c₀ * d) ^ (2 * n) = c₀ ^ (2 * n) * d ^ (2 * (n : ℝ)) := by
      rw [mul_pow, ← Real.rpow_natCast d (2 * n), Nat.cast_mul, Nat.cast_ofNat]
    have h3 : d ^ (-(2 * (n : ℝ) + 2 * s)) * d ^ (2 * (n : ℝ)) = d ^ (-2 * s) := by
      rw [← Real.rpow_add hd_pos]
      congr 1; ring
    calc ((2 * d) ^ (-(2 * (n : ℝ) + 2 * s))) * ((c₀ * d) ^ (2 * n) * ω_n)
        = ((2 : ℝ) ^ (-(2 * (n : ℝ) + 2 * s)) * c₀ ^ (2 * n) * ω_n) *
            (d ^ (-(2 * (n : ℝ) + 2 * s)) * d ^ (2 * (n : ℝ))) := by
          rw [h1, h2]; ring
      _ = c_collar * d ^ (-2 * s) := by rw [h3]
  have h_lower :
      ENNReal.ofReal c_collar * (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s))) ≤
        ∫⁻ h : Cn n,
          ‖g₁ (x + h) - g₁ x‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := by
    calc ENNReal.ofReal c_collar * (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s)))
        = ‖g₁ x‖ₑ ^ 2 * (ENNReal.ofReal c_collar * ENNReal.ofReal (d ^ (-2 * s))) := by ring
      _ = ‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (c_collar * d ^ (-2 * s)) := by
            rw [← ENNReal.ofReal_mul hc_collar.le]
      _ = ‖g₁ x‖ₑ ^ 2 *
            ENNReal.ofReal (((2 * d) ^ (-(2 * (n : ℝ) + 2 * s))) * ((c₀ * d) ^ (2 * n) * ω_n)) := by
            rw [← hd_algebra]
      _ = (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal ((2 * d) ^ (-(2 * (n : ℝ) + 2 * s)))) *
            (ENNReal.ofReal ((c₀ * d) ^ (2 * n)) * ENNReal.ofReal ω_n) := by
            rw [ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _),
              ENNReal.ofReal_mul (pow_nonneg (mul_nonneg hc₀_pos.le hd_pos.le) _)]
            ring
      _ = (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal ((2 * d) ^ (-(2 * (n : ℝ) + 2 * s)))) * volume B := by
            rw [← hvol_B]
      _ = ∫⁻ _ in B, ‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal ((2 * d) ^ (-(2 * (n : ℝ) + 2 * s))) :=
            (setLIntegral_const B _).symm
      _ ≤ ∫⁻ h in B, ‖g₁ (x + h) - g₁ x‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) :=
            lintegral_mono_ae h_ae_B
      _ ≤ ∫⁻ h : Cn n, ‖g₁ (x + h) - g₁ x‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) :=
            setLIntegral_le_lintegral B _
  calc ‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s))
      = 1 * (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s))) := (one_mul _).symm
    _ = ENNReal.ofReal (c_collar⁻¹ * c_collar) *
          (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s))) := by
          rw [inv_mul_cancel₀ hc_collar.ne', ENNReal.ofReal_one]
    _ = ENNReal.ofReal (c_collar⁻¹) *
          (ENNReal.ofReal c_collar * (‖g₁ x‖ₑ ^ 2 * ENNReal.ofReal (d ^ (-2 * s)))) := by
          rw [ENNReal.ofReal_mul (inv_nonneg.mpr hc_collar.le), mul_assoc]
    _ ≤ ENNReal.ofReal (c_collar⁻¹) *
          ∫⁻ h : Cn n,
            ‖g₁ (x + h) - g₁ x‖ₑ ^ 2 * ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) :=
          mul_le_mul_of_nonneg_left h_lower zero_le

private lemma frontier_ball_inter_mem_frontier {n : ℕ} {D : Set (Cn n)} (hD_open : IsOpen D)
    {p : Cn n} {r₂ : ℝ} {z : Cn n}
    (hz_fr : z ∈ frontier (Metric.ball p r₂ ∩ D)) (hz_ball : z ∈ Metric.ball p r₂) :
    z ∈ frontier D := by
  refine ⟨closure_mono Set.inter_subset_right hz_fr.1, fun hz_int => ?_⟩
  have hzD : z ∈ D := interior_subset hz_int
  have hD₀_open : IsOpen (Metric.ball p r₂ ∩ D) := Metric.isOpen_ball.inter hD_open
  exact hz_fr.2 (hD₀_open.interior_eq.symm ▸ ⟨hz_ball, hzD⟩)

private lemma bdist_ball_inter_lt {n : ℕ} {D : Set (Cn n)} (hD_open : IsOpen D)
    {p : Cn n} (hp : p ∈ frontier D) {r₂ : ℝ} {x : Cn n} (hx : x ∈ Metric.ball p r₂ ∩ D) :
    (frontier (Metric.ball p r₂ ∩ D)).Nonempty ∧ bdist (Metric.ball p r₂ ∩ D) x < r₂ := by
  let D₀ := Metric.ball p r₂ ∩ D
  have hp_not_D : p ∉ D := fun hpD => hp.2 (hD_open.interior_eq.symm ▸ hpD)
  have hp_not_D₀ : p ∉ D₀ := fun h => hp_not_D h.2
  obtain ⟨t, ht, hw_fr⟩ := exists_mem_frontier_segment hx hp_not_D₀
  let w : Cn n := (1 - t) • x + t • p
  have hx_sub_w : x - w = t • (x - p) := by
    dsimp only [w]
    rw [sub_smul, one_smul, smul_sub]
    abel
  have hdist_xw : dist x w ≤ dist x p := by
    rw [dist_eq_norm, dist_eq_norm, hx_sub_w, norm_smul, Real.norm_of_nonneg ht.1]
    exact mul_le_of_le_one_left (norm_nonneg _) ht.2
  exact ⟨⟨w, hw_fr⟩,
    ((Metric.infDist_le_dist_of_mem hw_fr).trans hdist_xw).trans_lt (Metric.mem_ball.mp hx.1)⟩

private lemma bdist_le_bdist_ball_inter {n : ℕ} {D : Set (Cn n)} (hD_open : IsOpen D)
    {p : Cn n} (hp : p ∈ frontier D) {r₂ : ℝ} (hr₂ : 0 < r₂)
    {x : Cn n} (hx : x ∈ Metric.ball p (r₂ / 2) ∩ D) :
    bdist D x ≤ bdist (Metric.ball p r₂ ∩ D) x := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  let D₀ := Metric.ball p r₂ ∩ D
  have hxD₀ : x ∈ D₀ := ⟨Metric.ball_subset_ball (by linarith) hx.1, hx.2⟩
  obtain ⟨hfr_ne, _⟩ := bdist_ball_inter_lt hD_open hp hxD₀
  obtain ⟨z, hz_fr, hz_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
  by_cases hz_ball : z ∈ Metric.ball p r₂
  · have hz_frD : z ∈ frontier D := frontier_ball_inter_mem_frontier hD_open hz_fr hz_ball
    exact (Metric.infDist_le_dist_of_mem hz_frD).trans_eq hz_dist.symm
  · have hzp : r₂ ≤ dist z p := by rw [Metric.mem_ball, not_lt] at hz_ball; exact hz_ball
    have hxp : dist x p < r₂ / 2 := Metric.mem_ball.mp hx.1
    have htri : dist z p ≤ dist x z + dist x p := by
      simpa [dist_comm x z] using dist_triangle z x p
    have hbd_D : bdist D x ≤ dist x p := bdist_le_dist_of_mem_frontier x hp
    have hbd_D₀ : bdist (Metric.ball p r₂ ∩ D) x = dist x z := hz_dist
    linarith

private lemma local_ball_inter_hardy {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)} (hD_open : IsOpen D)
    {p e : Cn n} {r_chart : ℝ} {K : ℝ≥0} (hp : p ∈ frontier D)
    (hchart : IsLipschitzBoundaryChart D p e r_chart K)
    {r₂ : ℝ} (hr₂_pos : 0 < r₂) (hr₂_le : r₂ ≤ r_chart / 8)
    {s : ℝ} (hs_pos : 0 < s) (hs_lt1 : s < 1) :
    ∃ C_h : ℝ, 0 < C_h ∧ ∀ v : L2Form n (0 + 1), SupportedIn (Metric.ball p r₂ ∩ D) v →
      (∫⁻ x in Metric.ball p r₂ ∩ D,
        ENNReal.ofReal (bdist (Metric.ball p r₂ ∩ D) x ^ (-2 * s)) *
          (∑ I : MultiIdx n (0 + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) ≤
        ENNReal.ofReal C_h * sobolevNormSq 1 0 v := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  let D₀ := Metric.ball p r₂ ∩ D
  have hD₀_open : IsOpen D₀ := Metric.isOpen_ball.inter hD_open
  have hD₀_bdd : Bornology.IsBounded D₀ := Metric.isBounded_ball.subset Set.inter_subset_left
  let c₀ : ℝ := 1 / (4 * (1 + (K : ℝ)))
  have hK_nn : 0 ≤ (K : ℝ) := NNReal.coe_nonneg K
  have hc₀_pos : 0 < c₀ := div_pos zero_lt_one (by linarith)
  have hc₀_le : c₀ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) (by linarith)
  let ω_n : ℝ := (volume (Metric.ball (0 : Cn n) 1)).toReal
  have hvol1_pos : 0 < volume (Metric.ball (0 : Cn n) 1) :=
    Metric.isOpen_ball.measure_pos volume (Metric.nonempty_ball.mpr zero_lt_one)
  have hvol1_lt_top : volume (Metric.ball (0 : Cn n) 1) < ⊤ :=
    Metric.isBounded_ball.measure_lt_top
  have hω_pos : 0 < ω_n := ENNReal.toReal_pos hvol1_pos.ne' hvol1_lt_top.ne
  let c_collar : ℝ := (2 : ℝ) ^ (-(2 * (n : ℝ) + 2 * s)) * c₀ ^ (2 * n) * ω_n
  have hc_collar_pos : 0 < c_collar := by dsimp [c_collar]; positivity
  obtain ⟨_, c₂, _, hc₂_pos, h_gag⟩ :=
    gagliardoSeminormSq_equiv_of_core (q := 0 + 1) s ⟨hs_pos, hs_lt1⟩
      (Cited.gagliardo_equiv_core hn s ⟨hs_pos, hs_lt1⟩)
  refine ⟨c_collar⁻¹ * c₂, by positivity, fun v hv => ?_⟩
  -- Exterior ball of radius `c₀ * bdist D₀ x` in `D₀ᶜ` for every `x ∈ D₀`
  have h_ext_ball : ∀ x ∈ D₀,
      ∃ h₀ : Cn n, ∀ h ∈ Metric.ball h₀ (c₀ * bdist D₀ x),
        x + h ∈ D₀ᶜ ∧ 0 < ‖h‖ ∧ ‖h‖ ≤ 2 * bdist D₀ x := by
    intro x hx
    obtain ⟨hfr_ne, hd_lt_r₂⟩ := bdist_ball_inter_lt hD_open hp hx
    have hd_pos : 0 < bdist D₀ x := bdist_pos_of_isBounded hn hD₀_open hD₀_bdd hx
    obtain ⟨q, hq_fr, hq_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
    have hq_cl : q ∈ Metric.closedBall p r₂ :=
      closure_minimal (Set.inter_subset_left.trans Metric.ball_subset_closedBall)
        Metric.isClosed_closedBall hq_fr.1
    have hqp_le : dist q p ≤ r₂ := Metric.mem_closedBall.mp hq_cl
    rcases lt_or_eq_of_le hqp_le with hqp_lt | hqp_eq
    · have hq_frD : q ∈ frontier D := frontier_ball_inter_mem_frontier hD_open hq_fr hqp_lt
      have hr_pos := hchart.pos
      have hchart_q : IsLipschitzBoundaryChart D q e (r_chart / 2) K :=
        hchart.recenter (half_pos hr_pos) (by linarith)
      obtain ⟨h₀, hh₀⟩ := exterior_ball_of_lipschitzChart (d := bdist D₀ x) hq_frD hchart_q hx.2
        hq_dist.symm hd_pos (by change bdist (Metric.ball p r₂ ∩ D) x < _; linarith)
      exact ⟨h₀, fun h hh =>
        ⟨fun hmem => (hh₀ h hh).1 hmem.2, (hh₀ h hh).2.1, (hh₀ h hh).2.2⟩⟩
    · set d : ℝ := bdist D₀ x
      let u_rad : Cn n := ((r₂ : ℂ)⁻¹) • (q - p)
      have hqp_norm : ‖q - p‖ = r₂ := by rwa [← dist_eq_norm]
      have hu_norm : ‖u_rad‖ = 1 := by
        dsimp [u_rad]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr₂_pos.le,
          hqp_norm, inv_mul_cancel₀ hr₂_pos.ne']
      let y₀ : Cn n := q + ((d / 2 : ℝ) : ℂ) • u_rad
      let h₀ : Cn n := y₀ - x
      have hy₀_sub_p : y₀ - p = ((r₂ + d / 2 : ℝ) : ℂ) • u_rad := by
        dsimp [y₀, u_rad]
        have hr₂_ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂_pos.ne'
        have h1 : (r₂ : ℂ) • (((r₂ : ℂ)⁻¹) • (q - p)) = q - p := smul_inv_smul₀ hr₂_ne (q - p)
        calc q + ((d / 2 : ℝ) : ℂ) • (((r₂ : ℂ)⁻¹) • (q - p)) - p
            = (q - p) + ((d / 2 : ℝ) : ℂ) • (((r₂ : ℂ)⁻¹) • (q - p)) := by abel
          _ = (r₂ : ℂ) • (((r₂ : ℂ)⁻¹) • (q - p)) +
                ((d / 2 : ℝ) : ℂ) • (((r₂ : ℂ)⁻¹) • (q - p)) := by rw [h1]
          _ = ((r₂ + d / 2 : ℝ) : ℂ) • (((r₂ : ℂ)⁻¹) • (q - p)) := by
                rw [← add_smul]; simp
      have hy₀p_norm : ‖y₀ - p‖ = r₂ + d / 2 := by
        rw [hy₀_sub_p, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (by positivity : 0 ≤ r₂ + d / 2), hu_norm, mul_one]
      refine ⟨h₀, fun h hh_ball => ?_⟩
      let y : Cn n := x + h
      have hy_dist : ‖y - y₀‖ < c₀ * d := by
        have : y - y₀ = h - h₀ := by dsimp [y, h₀]; abel
        rw [this, ← dist_eq_norm]
        exact Metric.mem_ball.mp hh_ball
      have hc₀d_le : c₀ * d ≤ (1 / 4) * d := mul_le_mul_of_nonneg_right hc₀_le hd_pos.le
      have hyp_gt : r₂ < dist y p := by
        have htri : ‖y₀ - p‖ ≤ ‖y - p‖ + ‖y - y₀‖ := by
          have : y₀ - p = (y - p) - (y - y₀) := by abel
          rw [this]
          exact norm_sub_le _ _
        rw [dist_eq_norm]
        linarith
      have hy_compl : y ∈ D₀ᶜ := fun hyD₀ => (Metric.mem_ball.mp hyD₀.1).not_ge hyp_gt.le
      have hh_pos : 0 < ‖h‖ := norm_pos_iff.mpr fun hh0 => hy_compl (by simpa [y, hh0] using hx)
      have hh_le : ‖h‖ ≤ 2 * d := by
        have hh_eq : h = (y - y₀) + ((d / 2 : ℝ) : ℂ) • u_rad + (q - x) := by
          dsimp [y, y₀]; abel
        have hqx : ‖q - x‖ = d := by rw [← dist_eq_norm, dist_comm, ← hq_dist]; rfl
        have hdu : ‖((d / 2 : ℝ) : ℂ) • u_rad‖ = d / 2 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (half_pos hd_pos).le,
            hu_norm, mul_one]
        have h1 : ‖h‖ ≤ ‖y - y₀‖ + ‖((d / 2 : ℝ) : ℂ) • u_rad‖ + ‖q - x‖ := by
          rw [hh_eq]
          exact (norm_add_le _ _).trans (add_le_add_left (norm_add_le _ _) _)
        linarith
      exact ⟨hy_compl, hh_pos, hh_le⟩
  -- Integrate `pointwise_collar_gagliardo_bound` over `D₀` and sum over `I`
  have h_each_I : ∀ I : MultiIdx n (0 + 1),
      (∫⁻ x in D₀,
          ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal (bdist D₀ x ^ (-2 * s))) ≤
        ENNReal.ofReal (c_collar⁻¹) * gagliardoSeminormSqFn s (v.ofLp I) := by
    intro I
    have hae : ∀ᵐ x ∂(volume.restrict D₀),
        ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) ≤
          ENNReal.ofReal (c_collar⁻¹) *
            ∫⁻ h : Cn n,
              ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) (x + h) -
                  ((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
                ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) := by
      filter_upwards [ae_restrict_mem hD₀_open.measurableSet] with x hx
      have hd_pos : 0 < bdist D₀ x := bdist_pos_of_isBounded hn hD₀_open hD₀_bdd hx
      exact pointwise_collar_gagliardo_bound hn hs_pos hD₀_open.measurableSet (hv I)
        hd_pos hc₀_pos (h_ext_ball x hx)
    calc (∫⁻ x in D₀,
            ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal (bdist D₀ x ^ (-2 * s)))
        ≤ ∫⁻ x in D₀, ENNReal.ofReal (c_collar⁻¹) *
            ∫⁻ h : Cn n,
              ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) (x + h) -
                  ((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
                ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) :=
          lintegral_mono_ae hae
      _ ≤ ∫⁻ x : Cn n, ENNReal.ofReal (c_collar⁻¹) *
            ∫⁻ h : Cn n,
              ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) (x + h) -
                  ((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
                ENNReal.ofReal (‖h‖ ^ (-(2 * (n : ℝ) + 2 * s))) :=
          setLIntegral_le_lintegral D₀ _
      _ = ENNReal.ofReal (c_collar⁻¹) * gagliardoSeminormSqFn s (v.ofLp I) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            ← gagliardoSeminormSqFn_eq_swap s (v.ofLp I)]
  have hw_meas : Measurable (fun x : Cn n => ENNReal.ofReal (bdist D₀ x ^ (-2 * s))) :=
    ((continuous_bdist D₀).measurable.pow_const (-2 * s)).ennreal_ofReal
  have h_term_meas : ∀ I : MultiIdx n (0 + 1), I ∈ (Finset.univ : Finset (MultiIdx n (0 + 1))) →
      AEMeasurable (fun x : Cn n =>
        ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
          ENNReal.ofReal (bdist D₀ x ^ (-2 * s))) (volume.restrict D₀) := fun I _ =>
    (((Lp.aestronglyMeasurable (v.ofLp I)).enorm.pow_const 2).restrict).mul hw_meas.aemeasurable
  calc (∫⁻ x in D₀,
          ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
            (∑ I : MultiIdx n (0 + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2))
      = ∫⁻ x in D₀, ∑ I : MultiIdx n (0 + 1),
          ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) := by
        refine lintegral_congr fun x => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    _ = ∑ I : MultiIdx n (0 + 1), ∫⁻ x in D₀,
          ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 * ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) :=
        lintegral_finsetSum' Finset.univ h_term_meas
    _ ≤ ∑ I : MultiIdx n (0 + 1),
          ENNReal.ofReal (c_collar⁻¹) * gagliardoSeminormSqFn s (v.ofLp I) :=
        Finset.sum_le_sum fun I _ => h_each_I I
    _ = ENNReal.ofReal (c_collar⁻¹) * gagliardoSeminormSq s v :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ENNReal.ofReal (c_collar⁻¹) *
          (ENNReal.ofReal (‖v‖ ^ 2) + gagliardoSeminormSq s v) :=
        mul_le_mul_of_nonneg_left le_add_self zero_le
    _ ≤ ENNReal.ofReal (c_collar⁻¹) * (ENNReal.ofReal c₂ * sobolevNormSq s 0 v) :=
        mul_le_mul_of_nonneg_left (h_gag v).2 zero_le
    _ ≤ ENNReal.ofReal (c_collar⁻¹) * (ENNReal.ofReal c₂ * sobolevNormSq 1 0 v) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (sobolevNormSq_mono hs_lt1.le le_rfl v) zero_le) zero_le
    _ = ENNReal.ofReal (c_collar⁻¹ * c₂) * sobolevNormSq 1 0 v := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_collar_pos.le)]

private lemma ell_absorb_rpow {m_p s : ℝ} (hm_pos : 0 < m_p) (hs_lt : s < 1 / m_p)
    {t : ℝ} (ht_pos : 0 < t) (ht_le : t ≤ 1) :
    t ^ (-2 * s) ≤ (1 + 2 / (2 / m_p - 2 * s)) ^ 2 *
      (t ^ (-2 / m_p) * ell t ^ (-1 - 1 : ℝ)) := by
  set δ : ℝ := 2 / m_p - 2 * s
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith [show 2 * (1 / m_p) = 2 / m_p by ring, mul_lt_mul_of_pos_left hs_lt zero_lt_two]
  have _ := hm_pos
  let p : ℝ := δ / 2
  have hp_pos : 0 < p := half_pos hδ_pos
  have htp_pos : 0 < t ^ (-p) := Real.rpow_pos_of_pos ht_pos _
  have htp_ge : 1 ≤ t ^ (-p) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos ht_pos ht_le (by linarith)
  have hlog : -Real.log t ≤ (2 / δ) * t ^ (-p) := by
    have h1 : Real.log (t ^ (-p)) ≤ t ^ (-p) - 1 := Real.log_le_sub_one_of_pos htp_pos
    rw [Real.log_rpow ht_pos] at h1
    have h2 : p * (-Real.log t) ≤ t ^ (-p) := by linarith
    have h3 : -Real.log t ≤ t ^ (-p) / p := (le_div_iff₀' hp_pos).mpr h2
    refine h3.trans_eq ?_
    dsimp [p]
    ring
  have hell_pos : 0 < ell t := zero_lt_one.trans_le (one_le_ell ht_pos ht_le)
  have hell_le : ell t ≤ (1 + 2 / δ) * t ^ (-p) := by
    rw [ell_eq_one_sub_log ht_pos]
    linarith
  have hbase_pos : 0 < 1 + 2 / δ := by positivity
  have hell_rpow : ((1 + 2 / δ) * t ^ (-p)) ^ (-2 : ℝ) ≤ ell t ^ (-2 : ℝ) :=
    Real.rpow_le_rpow_of_nonpos hell_pos hell_le (by norm_num)
  have hlhs_simp : ((1 + 2 / δ) * t ^ (-p)) ^ (-2 : ℝ) = (1 + 2 / δ) ^ (-2 : ℝ) * t ^ δ := by
    rw [Real.mul_rpow hbase_pos.le htp_pos.le, ← Real.rpow_mul ht_pos.le]
    congr 1
    dsimp [p]
    congr 1
    ring
  rw [hlhs_simp] at hell_rpow
  have h_c_inv : (1 + 2 / δ) ^ 2 * (1 + 2 / δ) ^ (-2 : ℝ) = 1 := by
    rw [Real.rpow_neg hbase_pos.le, Real.rpow_two, mul_inv_cancel₀ (pow_ne_zero 2 hbase_pos.ne')]
  have ht_alg : t ^ (-2 / m_p) * t ^ δ = t ^ (-2 * s) := by
    rw [← Real.rpow_add ht_pos]
    congr 1
    dsimp [δ]
    ring
  have hexp_eq : ell t ^ (-1 - 1 : ℝ) = ell t ^ (-2 : ℝ) := by norm_num
  rw [hexp_eq]
  calc t ^ (-2 * s)
      = 1 * (t ^ (-2 / m_p) * t ^ δ) := by rw [one_mul, ht_alg]
    _ = ((1 + 2 / δ) ^ 2 * (1 + 2 / δ) ^ (-2 : ℝ)) * (t ^ (-2 / m_p) * t ^ δ) := by
          rw [h_c_inv]
    _ = (1 + 2 / δ) ^ 2 * (t ^ (-2 / m_p) * ((1 + 2 / δ) ^ (-2 : ℝ) * t ^ δ)) := by ring
    _ ≤ (1 + 2 / δ) ^ 2 * (t ^ (-2 / m_p) * ell t ^ (-2 : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hell_rpow (Real.rpow_pos_of_pos ht_pos _).le)
            (sq_nonneg _)

private lemma enorm_sub_sq_le_two_mul (z w : ℂ) :
    ‖z - w‖ₑ ^ 2 ≤ 2 * (‖z‖ₑ ^ 2 + ‖w‖ₑ ^ 2) := by
  have h_real : ‖z - w‖ ^ 2 ≤ 2 * (‖z‖ ^ 2 + ‖w‖ ^ 2) := by
    have h1 : ‖z - w‖ ≤ ‖z‖ + ‖w‖ := norm_sub_le z w
    nlinarith [norm_nonneg (z - w), sq_nonneg (‖z‖ - ‖w‖)]
  have h_of := ENNReal.ofReal_le_ofReal h_real
  rwa [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm,
    ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat,
    ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
    ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm, ofReal_norm] at h_of

end Cor166Part2Helpers

set_option maxHeartbeats 800000 in
/-- Corollary 16.6, part (ii) (local subelliptic gain near a Lipschitz boundary point): if moreover
`∂D` admits a Lipschitz boundary chart at `p`, then for every `0 < s < 1 / m_p` there exist a
neighborhood `V` of `p` and `C_s > 0` such that `‖u‖²_{H^s(D)} ≤ C_s Q_D(u)` for every
`u ∈ 𝒱_1(D)` supported in `V ∩ cl(D)`. -/
theorem cor_16_6_2 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsCConvex D)
    (p : Cn n) (hp : p ∈ frontier D) (U : Set (Cn n)) (hU : U ∈ 𝓝 p)
    (m_p C_p t₀ : ℝ) (hm : 2 ≤ m_p) (hC : 0 < C_p) (ht₀ : 0 < t₀)
    (hdir : ∀ z ∈ U ∩ D, bdist D z < t₀ → ∀ v : Cn n, v ≠ 0 →
      dirRadius D z v ≤ C_p * (bdist D z) ^ (1 / m_p))
    (hL : ∃ (r : ℝ) (e : Cn n) (K : ℝ≥0), IsLipschitzBoundaryChart D p e r K) :
    ∀ s : ℝ, 0 < s → s < 1 / m_p →
      ∃ V ∈ 𝓝 p, ∃ C_s : ℝ, 0 < C_s ∧
        ∀ u : L2Form n (0 + 1), InV D u → SupportedIn (V ∩ closure D) u →
          restrSobolevNormSq D s u ≤ ENNReal.ofReal (C_s * Qform D u) := by
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < n := by omega
  have hD_open : IsOpen D := hD.1.1
  have hm_pos : 0 < m_p := by linarith
  rcases hL with ⟨r_chart, e, K, hchart⟩
  have hr_chart_pos : 0 < r_chart := hchart.pos
  -- Step 1: Apply Part 1 at `a = 1` to obtain a local weighted `L²` neighborhood `U'` and `C₁ > 0`
  obtain ⟨U', hU'_nhds, _, C₁, hC₁_pos, hpart1⟩ :=
    cor_16_6_1 hn D hb hD p hp U hU m_p C_p t₀ hm hC ht₀ hdir 1 zero_lt_one
  obtain ⟨r_U', hr_U'_pos, hr_U'_sub⟩ := Metric.mem_nhds_iff.mp hU'_nhds
  let r₂ : ℝ := min (r_U' / 2) (min (r_chart / 8) (1 / 2))
  have hr₂_pos : 0 < r₂ :=
    lt_min (half_pos hr_U'_pos) (lt_min (by positivity) (by norm_num))
  have hr₂_lt_U' : r₂ < r_U' := (min_le_left _ _).trans_lt (half_lt_self hr_U'_pos)
  have hr₂_le_chart : r₂ ≤ r_chart / 8 := (min_le_right _ _).trans (min_le_left _ _)
  have hr₂_le_half : r₂ ≤ 1 / 2 := (min_le_right _ _).trans (min_le_right _ _)
  let D₀ : Set (Cn n) := Metric.ball p r₂ ∩ D
  let V : Set (Cn n) := Metric.ball p (r₂ / 2)
  have hV_nhds : V ∈ 𝓝 p := Metric.ball_mem_nhds p (half_pos hr₂_pos)
  have hD₀_open : IsOpen D₀ := Metric.isOpen_ball.inter hD_open
  have hD₀_sub_D : D₀ ⊆ D := Set.inter_subset_right
  have hD₀_bdd : Bornology.IsBounded D₀ := Metric.isBounded_ball.subset Set.inter_subset_left
  have hdiam_D₀ : Metric.diam D₀ ≤ 2 * r₂ := by
    refine Metric.diam_le_of_forall_dist_le (by positivity) fun x hx y hy => ?_
    linarith [dist_triangle_right x y p, Metric.mem_ball.mp hx.1, Metric.mem_ball.mp hy.1]
  have hVD_sub_D₀ : V ∩ D ⊆ D₀ :=
    Set.inter_subset_inter_left D (Metric.ball_subset_ball (half_lt_self hr₂_pos).le)
  have hVD_sub_U'D : V ∩ D ⊆ U' ∩ D :=
    Set.inter_subset_inter_left D
      ((Metric.ball_subset_ball ((half_lt_self hr₂_pos).trans hr₂_lt_U').le).trans hr_U'_sub)
  intro s hs_pos hs_lt_mp
  have hs_lt_half : s < 1 / 2 :=
    hs_lt_mp.trans_le (one_div_le_one_div_of_le zero_lt_two hm)
  have hs_lt_one : s < 1 := hs_lt_half.trans (by norm_num)
  -- Constants (all independent of `u`)
  obtain ⟨C₁₀, hC₁₀_pos, hlem10⟩ := lem_10_2 hn1 s 0 ⟨hs_pos, hs_lt_one⟩ le_rfl
  obtain ⟨C_h, hC_h_pos, hhardy⟩ :=
    local_ball_inter_hardy hn1 hD_open hp hchart hr₂_pos hr₂_le_chart hs_pos hs_lt_one
  let C_dir : ℝ := (n : ℝ) * ((n : ℝ) + 1) ^ 2 * (4 * (2 * r₂ + 1) ^ 2 + (Real.pi ^ 2)⁻¹)
  have hC_dir_pos : 0 < C_dir := by dsimp [C_dir]; positivity
  let δ : ℝ := 2 / m_p - 2 * s
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith [show 2 * (1 / m_p) = 2 / m_p by ring, mul_lt_mul_of_pos_left hs_lt_mp zero_lt_two]
  let C_abs : ℝ := (1 + 2 / δ) ^ 2
  have hC_abs_pos : 0 < C_abs := by dsimp [C_abs]; positivity
  let C_s : ℝ := 2 * (2 * C₁₀ * (C_abs * C₁ + C_h * C_dir) + C_dir)
  have hC_s_pos : 0 < C_s := by dsimp [C_s]; positivity
  refine ⟨V, hV_nhds, C_s, hC_s_pos, fun u hu hu_Vcl => ?_⟩
  have hQ_nn : 0 ≤ Qform D u := Qform_nonneg D u
  -- `u` vanishes a.e. outside `V ∩ D` (since `SupportedIn D u` and `SupportedIn (V ∩ closure D) u`)
  have hVD_open : IsOpen (V ∩ D) := Metric.isOpen_ball.inter hD_open
  have hVcl_meas : MeasurableSet (V ∩ closure D) :=
    Metric.isOpen_ball.measurableSet.inter isClosed_closure.measurableSet
  have hu_VD : SupportedIn (V ∩ D) u := by
    intro I
    rw [Filter.EventuallyEq, ae_restrict_iff' hVD_open.measurableSet.compl]
    filter_upwards [(ae_restrict_iff' hD_open.measurableSet.compl).mp (hu.1 I),
      (ae_restrict_iff' hVcl_meas.compl).mp (hu_Vcl I)] with x hxD hxVcl hx_not_VD
    by_cases hx_in_D : x ∈ D
    · exact hxVcl fun hx_in_Vcl => hx_not_VD ⟨hx_in_Vcl.1, hx_in_D⟩
    · exact hxD hx_in_D
  have hu_D₀ : SupportedIn D₀ u := hu_VD.mono hVD_sub_D₀
  -- Step 2: Scalar Dirichlet `H¹_0(D₀)` + harmonic decomposition on `D₀`
  obtain ⟨v, hv_supp, hv_h1, huv_harm⟩ :=
    scalar_dirichlet_harmonic_decomp hn1 hD_open hD₀_sub_D hD₀_bdd hdiam_D₀
      (by positivity : 0 < 2 * r₂) u hu
  -- Step 3: Bound `∫⁻_{D₀} bdist D₀ x ^ (-2*s) |v|²` via local fractional Hardy on `D₀`
  have hv_hardy :
      (∫⁻ x in D₀,
          ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
            (∑ I : MultiIdx n (0 + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) ≤
        ENNReal.ofReal (C_h * C_dir * Qform D u) := by
    calc (∫⁻ x in D₀, _)
        ≤ ENNReal.ofReal C_h * sobolevNormSq 1 0 v := hhardy v hv_supp
      _ ≤ ENNReal.ofReal C_h * ENNReal.ofReal (C_dir * Qform D u) :=
          mul_le_mul_of_nonneg_left hv_h1 zero_le
      _ = ENNReal.ofReal (C_h * C_dir * Qform D u) := by
          rw [← ENNReal.ofReal_mul hC_h_pos.le]
          congr 1; dsimp [C_dir]; ring
  -- Step 4: Bound `∫⁻_{D₀} bdist D₀ x ^ (-2*s) |u|²` via support in `V ∩ D`, `ell_absorb_rpow`, and Part 1
  obtain ⟨hw_int, hw_bound⟩ := hpart1 0 hn0 u hu
  have hu_weighted :
      (∫⁻ x in D₀,
          ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
            (∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) ≤
        ENNReal.ofReal (C_abs * C₁ * Qform D u) := by
    let gu : Cn n → ℝ≥0∞ := fun x =>
      ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
        (∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)
    have hgu_zero_compl : ∀ᵐ x ∂volume, x ∉ V ∩ D → gu x = 0 := by
      have hall : ∀ᵐ x ∂volume, ∀ I : MultiIdx n (0 + 1),
          x ∉ V ∩ D → ((u.ofLp I : L2Fn n) : Cn n → ℂ) x = 0 :=
        ae_all_iff.mpr fun I => (ae_restrict_iff' hVD_open.measurableSet.compl).mp (hu_VD I)
      filter_upwards [hall] with x hx hx_not
      dsimp [gu]
      have hsum0 : (∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) = 0 := by
        refine Finset.sum_eq_zero fun I _ => ?_
        rw [hx I hx_not, enorm_zero, sq, zero_mul]
      rw [hsum0, mul_zero]
    have hD₀_to_VD : (∫⁻ x in D₀, gu x) ≤ ∫⁻ x in V ∩ D, gu x := by
      have h1 : (∫⁻ x in D₀, gu x) = ∫⁻ x in D₀, (V ∩ D).indicator gu x := by
        refine lintegral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hgu_zero_compl] with x hx
        by_cases hxVD : x ∈ V ∩ D
        · rw [Set.indicator_of_mem hxVD]
        · rw [Set.indicator_of_notMem hxVD, hx hxVD]
      rw [h1, lintegral_indicator hVD_open.measurableSet, Measure.restrict_restrict hVD_open.measurableSet]
      exact lintegral_mono' (Measure.restrict_mono Set.inter_subset_left le_rfl) le_rfl
    let fw : Cn n → ℝ := fun x =>
      (bdist D x) ^ (-2 / m_p) * (ell (bdist D x)) ^ (-1 - 1 : ℝ) *
        (∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)
    have hpt_VD : ∀ x ∈ V ∩ D, gu x ≤ ENNReal.ofReal C_abs * ENNReal.ofReal (fw x) := by
      intro x hx
      have hbd_D_pos : 0 < bdist D x := bdist_pos_of_isBounded hn1 hD_open hb hx.2
      have hbd_le : bdist D x ≤ bdist D₀ x := bdist_le_bdist_ball_inter hD_open hp hr₂_pos hx
      have hbd_D₀_lt : bdist D₀ x < r₂ :=
        (bdist_ball_inter_lt hD_open hp (hVD_sub_D₀ hx)).2
      have hbd_D_le1 : bdist D x ≤ 1 :=
        (hbd_le.trans hbd_D₀_lt.le).trans (hr₂_le_half.trans (by norm_num))
      have hrpow_mono : bdist D₀ x ^ (-2 * s) ≤ bdist D x ^ (-2 * s) :=
        Real.rpow_le_rpow_of_nonpos hbd_D_pos hbd_le (by linarith)
      have habs : bdist D x ^ (-2 * s) ≤
          C_abs * ((bdist D x) ^ (-2 / m_p) * (ell (bdist D x)) ^ (-1 - 1 : ℝ)) :=
        ell_absorb_rpow hm_pos hs_lt_mp hbd_D_pos hbd_D_le1
      have hw_le : ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) ≤
          ENNReal.ofReal C_abs *
            ENNReal.ofReal ((bdist D x) ^ (-2 / m_p) * (ell (bdist D x)) ^ (-1 - 1 : ℝ)) := by
        rw [← ENNReal.ofReal_mul hC_abs_pos.le]
        exact ENNReal.ofReal_le_ofReal (hrpow_mono.trans habs)
      have hS_eq :
          (∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
            ENNReal.ofReal (∑ I : MultiIdx n (0 + 1),
              ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) := by
        rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => sq_nonneg _]
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      have hfw_split : ENNReal.ofReal (fw x) =
          ENNReal.ofReal ((bdist D x) ^ (-2 / m_p) * (ell (bdist D x)) ^ (-1 - 1 : ℝ)) *
            (∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) := by
        have hw_nn : 0 ≤ (bdist D x) ^ (-2 / m_p) * (ell (bdist D x)) ^ (-1 - 1 : ℝ) := by
          have hell_pos : 0 < ell (bdist D x) :=
            zero_lt_one.trans_le (one_le_ell hbd_D_pos hbd_D_le1)
          exact mul_nonneg (Real.rpow_pos_of_pos hbd_D_pos _).le
            (Real.rpow_pos_of_pos hell_pos _).le
        change ENNReal.ofReal (((bdist D x) ^ (-2 / m_p) * (ell (bdist D x)) ^ (-1 - 1 : ℝ)) *
          (∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)) = _
        rw [ENNReal.ofReal_mul hw_nn, ← hS_eq]
      change ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
        (∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) ≤ _
      rw [hfw_split, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hw_le zero_le
    have hlint_U'D : (∫⁻ x in U' ∩ D, ENNReal.ofReal (fw x)) ≤ ENNReal.ofReal (C₁ * Qform D u) := by
      have hw_int' : IntegrableOn fw (U' ∩ D) volume := hw_int
      rw [← ofReal_integral_eq_lintegral_ofReal hw_int']
      · exact ENNReal.ofReal_le_ofReal hw_bound
      · filter_upwards with x
        have hell_sq_nn : 0 ≤ (ell (bdist D x)) ^ (-1 - 1 : ℝ) := by
          rw [show (-1 - 1 : ℝ) = ((-2 : ℤ) : ℝ) by norm_num, Real.rpow_intCast,
            show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast]
          exact inv_nonneg.mpr (sq_nonneg _)
        exact mul_nonneg
          (mul_nonneg (Real.rpow_nonneg (bdist_nonneg D x) _) hell_sq_nn)
          (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc (∫⁻ x in D₀, gu x)
        ≤ ∫⁻ x in V ∩ D, gu x := hD₀_to_VD
      _ ≤ ∫⁻ x in V ∩ D, ENNReal.ofReal C_abs * ENNReal.ofReal (fw x) :=
          setLIntegral_mono' hVD_open.measurableSet hpt_VD
      _ = ENNReal.ofReal C_abs * ∫⁻ x in V ∩ D, ENNReal.ofReal (fw x) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal C_abs * ∫⁻ x in U' ∩ D, ENNReal.ofReal (fw x) :=
          mul_le_mul_of_nonneg_left
            (lintegral_mono' (Measure.restrict_mono hVD_sub_U'D le_rfl) le_rfl) zero_le
      _ ≤ ENNReal.ofReal C_abs * ENNReal.ofReal (C₁ * Qform D u) :=
          mul_le_mul_of_nonneg_left hlint_U'D zero_le
      _ = ENNReal.ofReal (C_abs * C₁ * Qform D u) := by
          rw [← ENNReal.ofReal_mul hC_abs_pos.le, mul_assoc]
  -- Step 5: Harmonic estimate (`lem_10_2`) on `u - v` on `D₀`
  have huv_sobolev :
      sobolevNormSq s 0 (u - v) ≤
        ENNReal.ofReal (2 * C₁₀ * (C_abs * C₁ + C_h * C_dir) * Qform D u) := by
    have h10 := hlem10 D₀ hD₀_open hD₀_bdd (u - v) (hu_D₀.sub hv_supp) huv_harm
    have h_uv_int :
        (∫⁻ x in D₀,
            ENNReal.ofReal (truncBdist D₀ x ^ (-2 * s) * ell (truncBdist D₀ x) ^ (-2 * (0 : ℝ))) *
              (∑ I : MultiIdx n (0 + 1), ‖(((u - v).ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) ≤
          2 * ((∫⁻ x in D₀,
                ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
                  (∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) +
              ∫⁻ x in D₀,
                ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
                  (∑ I : MultiIdx n (0 + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) := by
      have hae_sub : ∀ᵐ x ∂volume, ∀ I : MultiIdx n (0 + 1),
          (((u - v).ofLp I : L2Fn n) : Cn n → ℂ) x =
            ((u.ofLp I : L2Fn n) : Cn n → ℂ) x - ((v.ofLp I : L2Fn n) : Cn n → ℂ) x :=
        ae_all_iff.mpr fun I => Lp.coeFn_sub (u.ofLp I) (v.ofLp I)
      have hae_D₀ : ∀ᵐ x ∂(volume.restrict D₀),
          ENNReal.ofReal (truncBdist D₀ x ^ (-2 * s) * ell (truncBdist D₀ x) ^ (-2 * (0 : ℝ))) *
              (∑ I : MultiIdx n (0 + 1), ‖(((u - v).ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) ≤
            2 * (ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
                  (∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) +
                ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
                  (∑ I : MultiIdx n (0 + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) := by
        filter_upwards [ae_restrict_mem hD₀_open.measurableSet, ae_restrict_of_ae hae_sub]
          with x hx hsub
        have hbd_lt : bdist D₀ x < r₂ := (bdist_ball_inter_lt hD_open hp hx).2
        have htrunc : truncBdist D₀ x = bdist D₀ x :=
          min_eq_left (hbd_lt.le.trans hr₂_le_half)
        have hw_simp : truncBdist D₀ x ^ (-2 * s) * ell (truncBdist D₀ x) ^ (-2 * (0 : ℝ)) =
            bdist D₀ x ^ (-2 * s) := by
          rw [htrunc, mul_zero, Real.rpow_zero, mul_one]
        rw [hw_simp]
        have hsum_le :
            (∑ I : MultiIdx n (0 + 1), ‖(((u - v).ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) ≤
              2 * ((∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) +
                ∑ I : MultiIdx n (0 + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) := by
          rw [← Finset.sum_add_distrib, Finset.mul_sum]
          refine Finset.sum_le_sum fun I _ => ?_
          rw [hsub I]
          exact enorm_sub_sq_le_two_mul _ _
        calc ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) * _
            ≤ ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
                (2 * ((∑ I, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) +
                  ∑ I, ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) :=
              mul_le_mul_of_nonneg_left hsum_le zero_le
          _ = 2 * (ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
                  (∑ I, ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) +
                ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
                  (∑ I, ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) := by ring
      have hw_meas : Measurable (fun x : Cn n => ENNReal.ofReal (bdist D₀ x ^ (-2 * s))) :=
        ((continuous_bdist D₀).measurable.pow_const (-2 * s)).ennreal_ofReal
      have hm_u : AEMeasurable (fun x : Cn n =>
          ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
            (∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2))
          (volume.restrict D₀) := by
        have h_sum_u : AEMeasurable
            (fun x : Cn n => ∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)
            (volume.restrict D₀) := by
          have heq : (fun x : Cn n =>
                ∑ I : MultiIdx n (0 + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
              ∑ I : MultiIdx n (0 + 1),
                fun x : Cn n => ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
            ext x; simp
          rw [heq]
          exact Finset.aemeasurable_sum Finset.univ fun I _ =>
            ((Lp.aestronglyMeasurable (u.ofLp I)).enorm.pow_const 2).restrict
        exact hw_meas.aemeasurable.mul h_sum_u
      have hm_v : AEMeasurable (fun x : Cn n =>
          ENNReal.ofReal (bdist D₀ x ^ (-2 * s)) *
            (∑ I : MultiIdx n (0 + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2))
          (volume.restrict D₀) := by
        have h_sum_v : AEMeasurable
            (fun x : Cn n => ∑ I : MultiIdx n (0 + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)
            (volume.restrict D₀) := by
          have heq : (fun x : Cn n =>
                ∑ I : MultiIdx n (0 + 1), ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) =
              ∑ I : MultiIdx n (0 + 1),
                fun x : Cn n => ‖((v.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
            ext x; simp
          rw [heq]
          exact Finset.aemeasurable_sum Finset.univ fun I _ =>
            ((Lp.aestronglyMeasurable (v.ofLp I)).enorm.pow_const 2).restrict
        exact hw_meas.aemeasurable.mul h_sum_v
      calc (∫⁻ x in D₀, _)
          ≤ ∫⁻ x in D₀, 2 * (_ + _) := lintegral_mono_ae hae_D₀
        _ = 2 * ∫⁻ x in D₀, (_ + _) := lintegral_const_mul'' 2 (hm_u.add hm_v)
        _ = 2 * ((∫⁻ x in D₀, _) + ∫⁻ x in D₀, _) := by rw [lintegral_add_left' hm_u]
    calc sobolevNormSq s 0 (u - v)
        ≤ ENNReal.ofReal C₁₀ * _ := h10
      _ ≤ ENNReal.ofReal C₁₀ *
            (2 * (ENNReal.ofReal (C_abs * C₁ * Qform D u) +
              ENNReal.ofReal (C_h * C_dir * Qform D u))) :=
          mul_le_mul_of_nonneg_left
            (h_uv_int.trans (mul_le_mul_of_nonneg_left (add_le_add hu_weighted hv_hardy) zero_le))
            zero_le
      _ = ENNReal.ofReal (2 * C₁₀ * (C_abs * C₁ + C_h * C_dir) * Qform D u) := by
          have h1_nn : 0 ≤ C_abs * C₁ * Qform D u := by positivity
          have h2_nn : 0 ≤ C_h * C_dir * Qform D u := by positivity
          have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
          rw [← ENNReal.ofReal_add h1_nn h2_nn, h2_eq, ← ENNReal.ofReal_mul zero_le_two,
            ← ENNReal.ofReal_mul hC₁₀_pos.le]
          congr 1; ring
  -- Step 6: Combine `u = (u - v) + v`
  have hv_s : sobolevNormSq s 0 v ≤ ENNReal.ofReal (C_dir * Qform D u) :=
    (sobolevNormSq_mono hs_lt_one.le le_rfl v).trans hv_h1
  calc restrSobolevNormSq D s u
      ≤ sobolevNormSq s 0 u := restrSobolevNormSq_le_sobolevNormSq D s u
    _ = sobolevNormSq s 0 ((u - v) + v) := by rw [sub_add_cancel]
    _ ≤ 2 * (sobolevNormSq s 0 (u - v) + sobolevNormSq s 0 v) :=
        sobolevNormSq_add_le s 0 (u - v) v
    _ ≤ 2 * (ENNReal.ofReal (2 * C₁₀ * (C_abs * C₁ + C_h * C_dir) * Qform D u) +
          ENNReal.ofReal (C_dir * Qform D u)) :=
        mul_le_mul_of_nonneg_left (add_le_add huv_sobolev hv_s) zero_le
    _ = ENNReal.ofReal (C_s * Qform D u) := by
        have h1_nn : 0 ≤ 2 * C₁₀ * (C_abs * C₁ + C_h * C_dir) * Qform D u := by positivity
        have h2_nn : 0 ≤ C_dir * Qform D u := by positivity
        have h2_eq : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
        rw [← ENNReal.ofReal_add h1_nn h2_nn, h2_eq, ← ENNReal.ofReal_mul zero_le_two]
        congr 1
        dsimp [C_s]
        ring

/-- [cor:local] **Corollary 16.6** (local formulation). Let `D ⋐ ℂⁿ`, `n ≥ 2`, be `ℂ`-convex, let
`p ∈ ∂D`, and let `U` be a neighborhood of `p`. Suppose that there are `m_p ≥ 2` and
`C_p, t₀ > 0` such that `r_D(z; v) ≤ C_p δ_D(z)^{1/m_p}` for all `z ∈ U ∩ D` with `δ_D(z) < t₀`
and all `v ≠ 0`.
1. For every `a > 0` there are a neighborhood `U' ⊆ U` of `p` and `C > 0` such that in every
 degree `0 ≤ q' < n` and for every `u ∈ 𝒱_{q'+1}(D)`, the weighted `L²` integral of
 `δ_D^{-2/m_p} ℓ(δ_D)^{-1-a} |u|²` over `U' ∩ D` is integrable and bounded by `C Q_D(u)`.
2. If `∂D` is Lipschitz near `p` (`∃ r e K, IsLipschitzBoundaryChart D p e r K`), then every
 `0 < s < 1 / m_p` is a local subelliptic gain near `p`: there are a neighborhood `V` of `p`
 and `C_s > 0` such that `‖u‖²_{H^s(D)} ≤ C_s Q_D(u)` for every `u ∈ 𝒱_1(D)` supported in
 `V ∩ cl(D)`. -/
theorem cor_16_6 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsCConvex D)
    (p : Cn n) (hp : p ∈ frontier D) (U : Set (Cn n)) (hU : U ∈ 𝓝 p)
    (m_p C_p t₀ : ℝ) (hm : 2 ≤ m_p) (hC : 0 < C_p) (ht₀ : 0 < t₀)
    (hdir : ∀ z ∈ U ∩ D, bdist D z < t₀ → ∀ v : Cn n, v ≠ 0 →
      dirRadius D z v ≤ C_p * (bdist D z) ^ (1 / m_p)) :
    (∀ a : ℝ, 0 < a →
      ∃ U' ∈ 𝓝 p, U' ⊆ U ∧ ∃ C : ℝ, 0 < C ∧
        ∀ q' : ℕ, q' < n → ∀ u : L2Form n (q' + 1), InV D u →
          MeasureTheory.IntegrableOn
            (fun x =>
              (bdist D x) ^ (-2 / m_p) * (ell (bdist D x)) ^ (-1 - a) *
                (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2))
            (U' ∩ D) MeasureTheory.volume ∧
          (∫ x in U' ∩ D,
            (bdist D x) ^ (-2 / m_p) * (ell (bdist D x)) ^ (-1 - a) *
              (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)) ≤
            C * Qform D u) ∧
    ((∃ (r : ℝ) (e : Cn n) (K : ℝ≥0), IsLipschitzBoundaryChart D p e r K) →
      ∀ s : ℝ, 0 < s → s < 1 / m_p →
        ∃ V ∈ 𝓝 p, ∃ C_s : ℝ, 0 < C_s ∧
          ∀ u : L2Form n (0 + 1), InV D u → SupportedIn (V ∩ closure D) u →
            restrSobolevNormSq D s u ≤ ENNReal.ofReal (C_s * Qform D u)) :=
  ⟨cor_16_6_1 hn D hb hD p hp U hU m_p C_p t₀ hm hC ht₀ hdir,
    fun hL => cor_16_6_2 hn D hb hD p hp U hU m_p C_p t₀ hm hC ht₀ hdir hL⟩

end CConvexGromov.Paper
