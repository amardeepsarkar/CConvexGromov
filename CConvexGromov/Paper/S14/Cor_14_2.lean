import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Paper.S01.Thm_1_4
import CConvexGromov.Paper.S14.Thm_14_1
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Corollary 14.2: Logarithmic growth and power geometry

Paper reference: Section 14, Corollary 14.2 (`[cor:log-growth]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped ContDiff ENNReal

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

private lemma locallyIntegrableOn_of_continuousOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℝ} (hf : ContinuousOn f U) :
    LocallyIntegrableOn f U MeasureTheory.volume := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  intro x hx
  obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx)
  exact ⟨Metric.closedBall x r,
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x hr),
    (hf.mono hsub).integrableOn_compact (isCompact_closedBall x r)⟩

/-- [cor:log-growth] **Corollary 14.2, Part 1** (Weighted collar estimate `(14.5)` under logarithmic
growth). Let `D ⋐ ℂⁿ` be pseudoconvex, and let `Ψ ∈ C²(D)` be plurisubharmonic, bounded below, and
satisfy `|∂Ψ(z)(v)|² ≤ A ℒ^Ψ(z; v)` on `D` (`A > 0`). Fix `q < n`, `0 < t₀ ≤ 1` (the domain of
`ℓ(t) = log(e/t)` in Paper §1.3), and a positive continuous function `ρ` on `(0, t₀)`. Suppose that
`Ψ ≤ C ℓ(δ_D)` and `H^{[q+1]}_Ψ ≥ c ρ(δ_D)⁻² Id` (`c > 0`) on `{z ∈ D : δ_D(z) < t₀}`. Then for
every `a > 0`, `0 < t₁ < t₀`, and `q ≤ q' < n`, there exists `C_a > 0` such that for all
`u ∈ 𝒱_{q'+1}(D)`, `|u|² / (ρ(δ_D)² ℓ(δ_D)^{1+a})` is integrable on `{z ∈ D : δ_D(z) < t₁}` and its
integral is at most `C_a Q_D(u)`. -/
theorem cor_14_2_1 {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D)
    (Ψ : Cn n → ℝ) (hΨ_c2 : ContDiffOn ℝ 2 Ψ D) (hΨ_psh : IsContinuousPSH D Ψ)
    (hΨ_bdd : ∃ B₀ : ℝ, ∀ z ∈ D, B₀ ≤ Ψ z)
    (A : ℝ) (hA : 0 < A)
    (hsbg : ∀ z ∈ D, ∀ v : Cn n, ‖dFormReal Ψ z v‖ ^ 2 ≤ A * leviFormVec Ψ z v)
    (q : ℕ) (hq : q < n)
    (t₀ C c : ℝ) (ht₀ : 0 < t₀ ∧ t₀ ≤ 1) (hc : 0 < c)
    (ρ : ℝ → ℝ) (hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀))
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (hΨ_upper : ∀ x ∈ {x | x ∈ D ∧ bdist D x < t₀}, Ψ x ≤ C * ell (bdist D x))
    (hΨ_hess : HessGeOn (q := q) {x | x ∈ D ∧ bdist D x < t₀} Ψ
      (fun x => c * (ρ (bdist D x)) ^ (-2 : ℝ))) :
    ∀ (a : ℝ), 0 < a → ∀ (t₁ : ℝ), 0 < t₁ ∧ t₁ < t₀ → ∀ (q' : ℕ), q ≤ q' → q' < n →
      ∃ C_a : ℝ, 0 < C_a ∧ ∀ u : L2Form n (q' + 1), InV D u →
        MeasureTheory.IntegrableOn
          (fun x =>
            (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
              ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a)))
          {x | x ∈ D ∧ bdist D x < t₁} MeasureTheory.volume ∧
        (∫ x in {x | x ∈ D ∧ bdist D x < t₁},
          (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
            ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a))) ≤
          C_a * Qform D u := by
  intro a ha t₁ ht₁ q' hq' hq'n
  have hn : 1 ≤ n := by omega
  rcases hΨ_bdd with ⟨B₀, hB₀⟩
  set L₀ : ℝ := max 1 (2 * (1 + a) * A)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hL₀_bound : 2 * (1 + a) * A ≤ L₀ := le_max_right 1 _
  set B : ℝ := max (L₀ - B₀) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hL_lower : ∀ z ∈ D, L₀ ≤ B + Ψ z := fun z hz => by
    have h1 : L₀ - B₀ ≤ B := le_max_left _ _
    linarith [hB₀ z hz]
  set C' : ℝ := B + max C 1
  have hC'_pos : 0 < C' := by linarith [le_max_right C 1]
  have hL_upper : ∀ x ∈ {x | x ∈ D ∧ bdist D x < t₀}, B + Ψ x ≤ C' * ell (bdist D x) := by
    intro x hx
    have hbd_pos : 0 < bdist D x := bdist_pos_of_isBounded hn hpc.isOpen hb hx.1
    have hell_ge : 1 ≤ ell (bdist D x) := one_le_ell hbd_pos (hx.2.le.trans ht₀.2)
    have hB_le : B ≤ B * ell (bdist D x) := le_mul_of_one_le_right hB_nn hell_ge
    have hΨ_le : Ψ x ≤ max C 1 * ell (bdist D x) :=
      (hΨ_upper x hx).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith))
    dsimp only [C']
    linarith
  set g : ℝ → ℝ := fun t => t ^ (-(1 + a))
  obtain ⟨C₁, hC₁, h14_1⟩ :=
    thm_14_1 D hb hpc Ψ hΨ_c2 hΨ_psh A hA hsbg q hq B L₀ c C' t₀ hc ht₀.1 hL_lower
      ell ρ (continuousOn_ell_Ioo t₀)
      (fun t ht => one_le_ell ht.1 (ht.2.le.trans ht₀.2))
      hρ_cont hρ_pos hΨ_hess hL_upper g
      (power_profile_contDiffOn hL₀_pos (-(1 + a)))
      (fun t ht => Real.rpow_pos_of_pos (lt_of_lt_of_le hL₀_pos ht) _)
      (power_profile_antitoneOn hL₀_pos ha)
      (power_profile_integrableOn hL₀_pos ha)
      (power_profile_derivWithin hL₀_pos hA hL₀_bound)
      t₁ ht₁ q' hq' hq'n
  set K : ℝ := C' ^ (1 + a)
  have hK_pos : 0 < K := Real.rpow_pos_of_pos hC'_pos (1 + a)
  refine ⟨K * C₁, mul_pos hK_pos hC₁, fun u hu => ?_⟩
  obtain ⟨hint₁, hbound₁⟩ := h14_1 u hu
  set U₁ : Set (Cn n) := {x | x ∈ D ∧ bdist D x < t₁}
  have hU₁_open : IsOpen U₁ := hpc.isOpen.inter (isOpen_lt (continuous_bdist D) continuous_const)
  have hU₁_meas : MeasurableSet U₁ := hU₁_open.measurableSet
  have hcongr : Set.EqOn
      (fun x => (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
        ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a)))
      (fun x => K * ((ρ (bdist D x)) ^ (-2 : ℝ) * g (C' * ell (bdist D x)) *
        (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2))) U₁ := by
    intro x hx
    have hbd_pos : 0 < bdist D x := bdist_pos_of_isBounded hn hpc.isOpen hb hx.1
    have hbd_lt : bdist D x < t₀ := hx.2.trans ht₁.2
    have hρx_pos : 0 < ρ (bdist D x) := hρ_pos _ ⟨hbd_pos, hbd_lt⟩
    have hell_pos : 0 < ell (bdist D x) :=
      lt_of_lt_of_le zero_lt_one (one_le_ell hbd_pos (hbd_lt.le.trans ht₀.2))
    have hρ_rpow : (ρ (bdist D x)) ^ (-2 : ℝ) = ((ρ (bdist D x)) ^ 2)⁻¹ := by
      rw [Real.rpow_neg hρx_pos.le, Real.rpow_two]
    have hg_val : g (C' * ell (bdist D x)) =
        C' ^ (-(1 + a)) * ((ell (bdist D x)) ^ (1 + a))⁻¹ := by
      dsimp only [g]
      rw [Real.mul_rpow hC'_pos.le hell_pos.le, Real.rpow_neg hell_pos.le]
    have hKC : K * C' ^ (-(1 + a)) = 1 := by
      dsimp only [K]
      rw [← Real.rpow_add hC'_pos, add_neg_cancel, Real.rpow_zero]
    dsimp only
    rw [hρ_rpow, hg_val]
    calc (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
            ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a))
        = (K * C' ^ (-(1 + a))) *
            ((∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) *
              ((ρ (bdist D x)) ^ 2)⁻¹ * ((ell (bdist D x)) ^ (1 + a))⁻¹) := by
          rw [hKC, one_mul, div_eq_mul_inv, mul_inv, mul_assoc]
      _ = K * (((ρ (bdist D x)) ^ 2)⁻¹ *
            (C' ^ (-(1 + a)) * ((ell (bdist D x)) ^ (1 + a))⁻¹) *
            (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2)) := by ring
  refine ⟨IntegrableOn.congr_fun (hint₁.const_mul K) hcongr.symm hU₁_meas, ?_⟩
  rw [setIntegral_congr_fun hU₁_meas hcongr, integral_const_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left hbound₁ hK_pos.le

/-- [cor:log-growth] **Corollary 14.2, Part 2** (Zero-extension estimate `(14.6)` under power
geometry). Under the hypotheses of `cor_14_2_1`, if moreover `ρ(t) ≤ C₀ t^α` on `(0, t₀)` with
`0 < α < 1`, then for every `b > 1 / 2` and every degree `q'` with `q ≤ q' < n` there exists
`C_b > 0` such that `ZeroExtensionEstimate D q' α b C_b` holds. -/
theorem cor_14_2_2 {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D)
    (Ψ : Cn n → ℝ) (hΨ_c2 : ContDiffOn ℝ 2 Ψ D) (hΨ_psh : IsContinuousPSH D Ψ)
    (hΨ_bdd : ∃ B₀ : ℝ, ∀ z ∈ D, B₀ ≤ Ψ z)
    (A : ℝ) (hA : 0 < A)
    (hsbg : ∀ z ∈ D, ∀ v : Cn n, ‖dFormReal Ψ z v‖ ^ 2 ≤ A * leviFormVec Ψ z v)
    (q : ℕ) (hq : q < n)
    (t₀ C c : ℝ) (ht₀ : 0 < t₀ ∧ t₀ ≤ 1) (hc : 0 < c)
    (ρ : ℝ → ℝ) (hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀))
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (hΨ_upper : ∀ x ∈ {x | x ∈ D ∧ bdist D x < t₀}, Ψ x ≤ C * ell (bdist D x))
    (hΨ_hess : HessGeOn (q := q) {x | x ∈ D ∧ bdist D x < t₀} Ψ
      (fun x => c * (ρ (bdist D x)) ^ (-2 : ℝ)))
    (C₀ α : ℝ) (hα : 0 < α ∧ α < 1)
    (hρ_pow : ∀ t ∈ Set.Ioo 0 t₀, ρ t ≤ C₀ * t ^ α) :
    ∀ (b : ℝ), 1 / 2 < b → ∀ (q' : ℕ), q ≤ q' → q' < n →
      ∃ C_b : ℝ, 0 < C_b ∧ ZeroExtensionEstimate D q' α b C_b := by
  intro b hb_half q' hq' hq'n
  have hn : 1 ≤ n := by omega
  have hC₀_pos : 0 < C₀ := by
    have ht_mem : t₀ / 2 ∈ Set.Ioo 0 t₀ := ⟨by linarith [ht₀.1], by linarith [ht₀.1]⟩
    have h1 : 0 < ρ (t₀ / 2) := hρ_pos _ ht_mem
    have h2 : ρ (t₀ / 2) ≤ C₀ * (t₀ / 2) ^ α := hρ_pow _ ht_mem
    have h3 : 0 < (t₀ / 2) ^ α := Real.rpow_pos_of_pos ht_mem.1 α
    by_contra hle
    push Not at hle
    linarith [mul_nonpos_of_nonpos_of_nonneg hle h3.le]
  set a : ℝ := 2 * b - 1
  have ha : 0 < a := by dsimp [a]; linarith
  have hexp : -(1 + a) = -2 * b := by dsimp [a]; ring
  rcases hΨ_bdd with ⟨B₀, hB₀⟩
  set L₀ : ℝ := max 1 (2 * (1 + a) * A)
  have hL₀_pos : 0 < L₀ := lt_of_lt_of_le zero_lt_one (le_max_left 1 _)
  have hL₀_bound : 2 * (1 + a) * A ≤ L₀ := le_max_right 1 _
  set B : ℝ := max (L₀ - B₀) 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hL_lower : ∀ z ∈ D, L₀ ≤ B + Ψ z := fun z hz => by
    have h1 : L₀ - B₀ ≤ B := le_max_left _ _
    linarith [hB₀ z hz]
  set C' : ℝ := B + max C 1
  have hC'_pos : 0 < C' := by linarith [le_max_right C 1]
  have hL_upper : ∀ x ∈ {x | x ∈ D ∧ bdist D x < t₀}, B + Ψ x ≤ C' * ell (bdist D x) := by
    intro x hx
    have hbd_pos : 0 < bdist D x := bdist_pos_of_isBounded hn hpc.isOpen hb hx.1
    have hell_ge : 1 ≤ ell (bdist D x) := one_le_ell hbd_pos (hx.2.le.trans ht₀.2)
    have hB_le : B ≤ B * ell (bdist D x) := le_mul_of_one_le_right hB_nn hell_ge
    have hΨ_le : Ψ x ≤ max C 1 * ell (bdist D x) :=
      (hΨ_upper x hx).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by linarith))
    dsimp only [C']
    linarith
  set g : ℝ → ℝ := fun t => t ^ (-(1 + a))
  obtain ⟨lam, _, _, hlam_mem, _, hlam_hess_D, hlam_hess_t₀⟩ :=
    thm_14_1_weight D hb hpc Ψ hΨ_c2 hΨ_psh A hA hsbg q hq B L₀ c C' t₀ hc ht₀.1 hL_lower
      ell ρ (continuousOn_ell_Ioo t₀)
      (fun t ht => one_le_ell ht.1 (ht.2.le.trans ht₀.2))
      hρ_cont hρ_pos hΨ_hess hL_upper g
      (power_profile_contDiffOn hL₀_pos (-(1 + a)))
      (fun t ht => Real.rpow_pos_of_pos (lt_of_lt_of_le hL₀_pos ht) _)
      (power_profile_antitoneOn hL₀_pos ha)
      (power_profile_integrableOn hL₀_pos ha)
      (power_profile_derivWithin hL₀_pos hA hL₀_bound)
  set t₀' : ℝ := t₀ / 2
  have ht₀' : 0 < t₀' ∧ t₀' < 1 := ⟨by dsimp [t₀']; linarith [ht₀.1], by dsimp [t₀']; linarith [ht₀.2]⟩
  set U' : Set (Cn n) := {x | x ∈ D ∧ bdist D x < t₀'}
  have hU'_open : IsOpen U' := hpc.isOpen.inter (isOpen_lt (continuous_bdist D) continuous_const)
  have hU'_sub : U' ⊆ {x | x ∈ D ∧ bdist D x < t₀} :=
    fun x hx => ⟨hx.1, hx.2.trans (by dsimp [t₀']; linarith [ht₀.1])⟩
  have hmaps : Set.MapsTo (bdist D) U' (Set.Ioo 0 t₀) := fun x hx =>
    ⟨bdist_pos_of_isBounded hn hpc.isOpen hb hx.1, (hU'_sub hx).2⟩
  set c_new : ℝ := (c / 2) * C₀ ^ (-2 : ℝ) * C' ^ (-2 * b)
  have hc_new : 0 < c_new :=
    mul_pos (mul_pos (half_pos hc) (Real.rpow_pos_of_pos hC₀_pos _))
      (Real.rpow_pos_of_pos hC'_pos _)
  have hell_cont_U' : ContinuousOn (fun x => ell (bdist D x)) U' :=
    (continuousOn_ell_Ioo t₀).comp (continuous_bdist D).continuousOn hmaps
  have hell_pos_U' : ∀ x ∈ U', 0 < ell (bdist D x) := fun x hx =>
    lt_of_lt_of_le zero_lt_one (one_le_ell (hmaps hx).1 ((hmaps hx).2.le.trans ht₀.2))
  have ha₁_cont : ContinuousOn
      (fun x => c_new * bdist D x ^ (-2 * α) * ell (bdist D x) ^ (-2 * b)) U' :=
    ((continuousOn_const.mul ((continuous_bdist D).continuousOn.rpow_const
      fun x hx => Or.inl (hmaps hx).1.ne')).mul
      (hell_cont_U'.rpow_const fun x hx => Or.inl (hell_pos_U' x hx).ne'))
  have ha₂_cont : ContinuousOn
      (fun x => (c / 2) * (ρ (bdist D x)) ^ (-2 : ℝ) * g (C' * ell (bdist D x))) U' := by
    have hρ_comp : ContinuousOn (fun x => ρ (bdist D x)) U' :=
      hρ_cont.comp (continuous_bdist D).continuousOn hmaps
    have hg_comp : ContinuousOn (fun x => g (C' * ell (bdist D x))) U' :=
      (continuousOn_const.mul hell_cont_U').rpow_const fun x hx =>
        Or.inl (mul_pos hC'_pos (hell_pos_U' x hx)).ne'
    exact (continuousOn_const.mul
      (hρ_comp.rpow_const fun x hx => Or.inl (hρ_pos _ (hmaps hx)).ne')).mul hg_comp
  have hlam_hess_U' : HessGeOn (q := q) U' lam
      (fun x => c_new * bdist D x ^ (-2 * α) * ell (bdist D x) ^ (-2 * b)) := by
    refine HessGeOn.mono_rhs (locallyIntegrableOn_of_continuousOn hU'_open ha₁_cont)
      (locallyIntegrableOn_of_continuousOn hU'_open ha₂_cont) ?_
      (hlam_hess_t₀.mono_set hU'_sub)
    intro x hx
    have ht_mem : bdist D x ∈ Set.Ioo 0 t₀ := hmaps hx
    have hρ_inv : C₀ ^ (-2 : ℝ) * bdist D x ^ (-2 * α) ≤ (ρ (bdist D x)) ^ (-2 : ℝ) := by
      calc C₀ ^ (-2 : ℝ) * bdist D x ^ (-2 * α)
          = C₀ ^ (-2 : ℝ) * (bdist D x ^ α) ^ (-2 : ℝ) := by
            rw [← Real.rpow_mul ht_mem.1.le]
            ring_nf
        _ = (C₀ * bdist D x ^ α) ^ (-2 : ℝ) :=
            (Real.mul_rpow hC₀_pos.le (Real.rpow_pos_of_pos ht_mem.1 α).le).symm
        _ ≤ (ρ (bdist D x)) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_nonpos (hρ_pos _ ht_mem) (hρ_pow _ ht_mem) (by norm_num)
    have hg_eq : g (C' * ell (bdist D x)) = C' ^ (-2 * b) * ell (bdist D x) ^ (-2 * b) := by
      dsimp only [g]
      rw [hexp, Real.mul_rpow hC'_pos.le (hell_pos_U' x hx).le]
    have hg_nn : 0 ≤ C' ^ (-2 * b) * ell (bdist D x) ^ (-2 * b) :=
      mul_nonneg (Real.rpow_pos_of_pos hC'_pos _).le (Real.rpow_pos_of_pos (hell_pos_U' x hx) _).le
    rw [hg_eq]
    calc c_new * bdist D x ^ (-2 * α) * ell (bdist D x) ^ (-2 * b)
        = (c / 2) * (C₀ ^ (-2 : ℝ) * bdist D x ^ (-2 * α)) *
            (C' ^ (-2 * b) * ell (bdist D x) ^ (-2 * b)) := by dsimp only [c_new]; ring
      _ ≤ (c / 2) * (ρ (bdist D x)) ^ (-2 : ℝ) *
            (C' ^ (-2 * b) * ell (bdist D x) ^ (-2 * b)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_inv (half_pos hc).le) hg_nn
  obtain ⟨C_b, hC_b, h14⟩ :=
    thm_1_4 n α b c_new t₀' (essOsc D lam) (Metric.diam D + 1) hα (by linarith) hc_new ht₀'
      (essOsc_nonneg hlam_mem) (by linarith [Metric.diam_nonneg (s := D)])
  exact ⟨C_b, hC_b, h14 hq' hq'n D lam hb hpc hlam_mem le_rfl (by linarith) hlam_hess_D hlam_hess_U'⟩

/-- [cor:log-growth] **Corollary 14.2** (Logarithmic growth and power geometry). Let `D ⋐ ℂⁿ` be
pseudoconvex, and let `Ψ ∈ C²(D)` be plurisubharmonic, bounded below, and satisfy
`|∂Ψ(z)(v)|² ≤ A ℒ^Ψ(z; v)` on `D` (`A > 0`). Fix `q < n`, `0 < t₀ ≤ 1`, and a positive continuous
function `ρ` on `(0, t₀)`. Suppose that `Ψ ≤ C ℓ(δ_D)` and `H^{[q+1]}_Ψ ≥ c ρ(δ_D)⁻² Id` (`c > 0`)
on `{z ∈ D : δ_D(z) < t₀}`. Then:
1. *(Collar estimate `(14.5)`)* For every `a > 0`, `0 < t₁ < t₀`, and `q ≤ q' < n`, there exists
 `C_a > 0` such that `|u|² / (ρ(δ_D)² ℓ(δ_D)^{1+a})` is integrable on `{z ∈ D : δ_D(z) < t₁}` and
 its integral is at most `C_a Q_D(u)` for all `u ∈ 𝒱_{q'+1}(D)`.
2. *(Zero-extension estimate `(14.6)`)* If moreover `ρ(t) ≤ C₀ t^α` on `(0, t₀)` with `0 < α < 1`,
 then for every `b > 1 / 2` and `q ≤ q' < n` there exists `C_b > 0` such that
 `ZeroExtensionEstimate D q' α b C_b` holds. -/
theorem cor_14_2 {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D)
    (Ψ : Cn n → ℝ) (hΨ_c2 : ContDiffOn ℝ 2 Ψ D) (hΨ_psh : IsContinuousPSH D Ψ)
    (hΨ_bdd : ∃ B₀ : ℝ, ∀ z ∈ D, B₀ ≤ Ψ z)
    (A : ℝ) (hA : 0 < A)
    (hsbg : ∀ z ∈ D, ∀ v : Cn n, ‖dFormReal Ψ z v‖ ^ 2 ≤ A * leviFormVec Ψ z v)
    (q : ℕ) (hq : q < n)
    (t₀ C c : ℝ) (ht₀ : 0 < t₀ ∧ t₀ ≤ 1) (hc : 0 < c)
    (ρ : ℝ → ℝ) (hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀))
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (hΨ_upper : ∀ x ∈ {x | x ∈ D ∧ bdist D x < t₀}, Ψ x ≤ C * ell (bdist D x))
    (hΨ_hess : HessGeOn (q := q) {x | x ∈ D ∧ bdist D x < t₀} Ψ
      (fun x => c * (ρ (bdist D x)) ^ (-2 : ℝ))) :
    (∀ (a : ℝ), 0 < a → ∀ (t₁ : ℝ), 0 < t₁ ∧ t₁ < t₀ → ∀ (q' : ℕ), q ≤ q' → q' < n →
      ∃ C_a : ℝ, 0 < C_a ∧ ∀ u : L2Form n (q' + 1), InV D u →
        MeasureTheory.IntegrableOn
          (fun x =>
            (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
              ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a)))
          {x | x ∈ D ∧ bdist D x < t₁} MeasureTheory.volume ∧
        (∫ x in {x | x ∈ D ∧ bdist D x < t₁},
          (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
            ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a))) ≤
          C_a * Qform D u) ∧
    (∀ (C₀ α : ℝ), 0 < α ∧ α < 1 → (∀ t ∈ Set.Ioo 0 t₀, ρ t ≤ C₀ * t ^ α) →
      ∀ (b : ℝ), 1 / 2 < b → ∀ (q' : ℕ), q ≤ q' → q' < n →
        ∃ C_b : ℝ, 0 < C_b ∧ ZeroExtensionEstimate D q' α b C_b) := by
  exact ⟨cor_14_2_1 D hb hpc Ψ hΨ_c2 hΨ_psh hΨ_bdd A hA hsbg q hq t₀ C c ht₀ hc ρ hρ_cont
      hρ_pos hΨ_upper hΨ_hess,
    fun C₀ α hα hρ_pow =>
      cor_14_2_2 D hb hpc Ψ hΨ_c2 hΨ_psh hΨ_bdd A hA hsbg q hq t₀ C c ht₀ hc ρ hρ_cont
        hρ_pos hΨ_upper hΨ_hess C₀ α hα hρ_pow⟩

end CConvexGromov.Paper
