import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Paper.S09.Thm_9_1
import Mathlib.Geometry.Manifold.PartitionOfUnity

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Corollary 9.2: Collars and higher degrees (`[cor:collars]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped ENNReal

/-! ### Smooth collar cutoffs and integrability helpers -/

private lemma exists_smooth_cutoff_bdist {n : ℕ} (D : Set (Cn n)) {r₁ r₂ : ℝ} (hr : r₁ < r₂) :
    ∃ θ : Cn n → ℝ, ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) θ ∧
      (∀ x, 0 ≤ θ x ∧ θ x ≤ 1) ∧
      (∀ x, bdist D x ≤ r₁ → θ x = 1) ∧
      (∀ x, r₂ ≤ bdist D x → θ x = 0) := by
  let s : Set (Cn n) := {x | r₂ ≤ bdist D x}
  let t : Set (Cn n) := {x | bdist D x ≤ r₁}
  have hs : IsClosed s := isClosed_le continuous_const (continuous_bdist D)
  have ht : IsClosed t := isClosed_le (continuous_bdist D) continuous_const
  have hd : Disjoint s t := Set.disjoint_left.mpr fun x hxs hxt => by
    dsimp [s, t] at hxs hxt
    linarith
  obtain ⟨θ, hθ_diff, hθ_range, hθ_zero, hθ_one⟩ :=
    exists_contDiff_zero_iff_one_iff_of_isClosed (n := (⊤ : ℕ∞)) hs ht hd
  exact ⟨θ, hθ_diff, fun x => hθ_range (Set.mem_range_self x),
    fun x hx => (hθ_one x).mp hx, fun x hx => (hθ_zero x).mp hx⟩

private lemma locallyIntegrableOn_of_continuousOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {f : Cn n → ℝ} (hf : ContinuousOn f U) : LocallyIntegrableOn f U volume := by
  intro x hx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU x hx
  have hcb_sub : Metric.closedBall x (r / 2) ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hr_sub
  refine ⟨Metric.closedBall x (r / 2),
    mem_nhdsWithin_of_mem_nhds (Metric.closedBall_mem_nhds x (half_pos hr_pos)), ?_⟩
  exact (hf.mono hcb_sub).integrableOn_compact (isCompact_closedBall x (r / 2))

private lemma integrable_mul_compact_of_locallyIntegrableOn' {n : ℕ} {U : Set (Cn n)}
    {f G : Cn n → ℝ} (hf : LocallyIntegrableOn f U volume) (hG : Continuous G)
    (hG_supp : HasCompactSupport G) (hG_tsupp : tsupport G ⊆ U) :
    Integrable (fun x => f x * G x) volume :=
  (integrableOn_iff_integrable_of_support_subset
    (Set.Subset.trans (Function.support_mul_subset_right f G) (subset_tsupport G))).mp
    ((hf.integrableOn_compact_subset hG_tsupp hG_supp).mul_continuousOn hG.continuousOn hG_supp)

private lemma integrable_lhs_of_continuousOn {n : ℕ} {U : Set (Cn n)} (hU : IsOpen U)
    {a χ : Cn n → ℝ} (ha : ContinuousOn a U)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hsupp : HasCompactSupport χ)
    (htsupp : tsupport χ ⊆ U) (c : ℝ) :
    Integrable (fun x => a x * χ x * c) volume := by
  have hG_cont : Continuous (fun x => χ x * c) := hχ.continuous.mul continuous_const
  have hG_supp : HasCompactSupport (fun x => χ x * c) := hsupp.mul_right
  have hG_tsupp : tsupport (fun x => χ x * c) ⊆ U :=
    Set.Subset.trans tsupport_mul_subset_left htsupp
  simpa [mul_assoc] using integrable_mul_compact_of_locallyIntegrableOn'
    (locallyIntegrableOn_of_continuousOn hU ha) hG_cont hG_supp hG_tsupp

/-! ### Test-function linearity of `ddbarTest` and `hessPairing` -/

private noncomputable def hessKernel {n q : ℕ} (χ : Cn n → ℝ)
    (η : MultiIdx n (q + 1) → ℂ) (x : Cn n) : ℝ :=
  (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
    ddbarTest χ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re

private lemma integrable_lam_mul_hessKernel {n q : ℕ} {U : Set (Cn n)} {lam χ : Cn n → ℝ}
    (hlam : LocallyIntegrableOn lam U volume)
    (hχ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ) (hsupp : HasCompactSupport χ)
    (htsupp : tsupport χ ⊆ U) (η : MultiIdx n (q + 1) → ℂ) :
    Integrable (fun x => lam x * hessKernel χ η x) volume := by
  let χc : Cn n → ℂ := fun y => (χ y : ℂ)
  have hχc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χc := Complex.ofRealCLM.contDiff.comp hχ
  have hχc_tsupp : tsupport χc = tsupport χ := by
    unfold tsupport; congr 1; ext x; simp [χc]
  have hm : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  have hH_cont : Continuous (hessKernel χ η) :=
    Complex.continuous_re.comp (continuous_finsetSum _ fun K _ =>
      continuous_finsetSum _ fun j _ => continuous_finsetSum _ fun k _ =>
        (((contDiff_dPartial (contDiff_dbarPartial hχc hm k) hm j).continuous.mul
          continuous_const).mul continuous_const))
  have hH_tsupp : tsupport (hessKernel χ η) ⊆ tsupport χ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport χ)
    by_contra hnot
    have hdd0 : ∀ j k : Fin n, ddbarTest χ j k x = 0 := fun j k =>
      image_eq_zero_of_notMem_tsupport fun hmem => hnot <|
        hχc_tsupp ▸ tsupport_dbarPartial_subset k χc (tsupport_dPartial_subset j _ hmem)
    apply hx
    simp [hessKernel, hdd0]
  have hH_supp : HasCompactSupport (hessKernel χ η) :=
    HasCompactSupport.of_support_subset_isCompact hsupp
      (Set.Subset.trans (subset_tsupport _) hH_tsupp)
  exact integrable_mul_compact_of_locallyIntegrableOn' hlam hH_cont hH_supp
    (Set.Subset.trans hH_tsupp htsupp)

private lemma dbarPartial_add {n : ℕ} {g₁ g₂ : Cn n → ℂ}
    (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂) (k : Fin n) (x : Cn n) :
    dbarPartial k (fun y => g₁ y + g₂ y) x = dbarPartial k g₁ x + dbarPartial k g₂ x := by
  have hf : fderiv ℝ (fun y => g₁ y + g₂ y) x = fderiv ℝ g₁ x + fderiv ℝ g₂ x :=
    ((hg₁ x).hasFDerivAt.add (hg₂ x).hasFDerivAt).fderiv
  unfold dbarPartial
  simp only [hf, add_apply]
  ring

private lemma dPartial_add {n : ℕ} {g₁ g₂ : Cn n → ℂ}
    (hg₁ : Differentiable ℝ g₁) (hg₂ : Differentiable ℝ g₂) (j : Fin n) (x : Cn n) :
    dPartial j (fun y => g₁ y + g₂ y) x = dPartial j g₁ x + dPartial j g₂ x := by
  have hf : fderiv ℝ (fun y => g₁ y + g₂ y) x = fderiv ℝ g₁ x + fderiv ℝ g₂ x :=
    ((hg₁ x).hasFDerivAt.add (hg₂ x).hasFDerivAt).fderiv
  unfold dPartial
  simp only [hf, add_apply]
  ring

private lemma ddbarTest_add {n : ℕ} {χ₁ χ₂ : Cn n → ℝ}
    (h₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁)
    (h₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂) (j k : Fin n) (x : Cn n) :
    ddbarTest (fun y => χ₁ y + χ₂ y) j k x = ddbarTest χ₁ j k x + ddbarTest χ₂ j k x := by
  let g₁ : Cn n → ℂ := fun y => (χ₁ y : ℂ)
  let g₂ : Cn n → ℂ := fun y => (χ₂ y : ℂ)
  have hg₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₁ := Complex.ofRealCLM.contDiff.comp h₁
  have hg₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) g₂ := Complex.ofRealCLM.contDiff.comp h₂
  have hm : ((⊤ : ℕ∞) : WithTop ℕ∞) + 1 ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) := by simp
  have hcast : (fun y : Cn n => ((χ₁ y + χ₂ y : ℝ) : ℂ)) = fun y => g₁ y + g₂ y := by
    ext y; simp [g₁, g₂]
  have hdbar : dbarPartial k (fun y => g₁ y + g₂ y) =
      fun z => dbarPartial k g₁ z + dbarPartial k g₂ z :=
    funext (dbarPartial_add (hg₁.differentiable (by simp)) (hg₂.differentiable (by simp)) k)
  unfold ddbarTest
  rw [hcast, hdbar]
  exact dPartial_add ((contDiff_dbarPartial hg₁ hm k).differentiable (by simp))
    ((contDiff_dbarPartial hg₂ hm k).differentiable (by simp)) j x

private lemma hessPairing_add_test {n q : ℕ} {U : Set (Cn n)} {lam χ₁ χ₂ : Cn n → ℝ}
    (hlam : LocallyIntegrableOn lam U volume)
    (h₁ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁) (hsupp₁ : HasCompactSupport χ₁)
    (htsupp₁ : tsupport χ₁ ⊆ U)
    (h₂ : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂) (hsupp₂ : HasCompactSupport χ₂)
    (htsupp₂ : tsupport χ₂ ⊆ U) (η : MultiIdx n (q + 1) → ℂ) :
    hessPairing (q := q) lam (fun x => χ₁ x + χ₂ x) η =
      hessPairing (q := q) lam χ₁ η + hessPairing (q := q) lam χ₂ η := by
  have hi₁ := integrable_lam_mul_hessKernel hlam h₁ hsupp₁ htsupp₁ η
  have hi₂ := integrable_lam_mul_hessKernel hlam h₂ hsupp₂ htsupp₂ η
  change (∫ x, lam x * hessKernel (fun y => χ₁ y + χ₂ y) η x) =
    (∫ x, lam x * hessKernel χ₁ η x) + ∫ x, lam x * hessKernel χ₂ η x
  have hker : ∀ x : Cn n,
      hessKernel (fun y => χ₁ y + χ₂ y) η x = hessKernel χ₁ η x + hessKernel χ₂ η x := by
    intro x
    simp only [hessKernel, ddbarTest_add h₁ h₂, add_mul, Finset.sum_add_distrib, Complex.add_re]
  have heq : (fun x => lam x * hessKernel (fun y => χ₁ y + χ₂ y) η x) =
      fun x => lam x * hessKernel χ₁ η x + lam x * hessKernel χ₂ η x := by
    ext x; rw [hker x, mul_add]
  rw [heq, integral_add hi₁ hi₂]

/-! ### Collar gluing of distributional Hessian lower bounds -/

private lemma exists_collar_weight {n q : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    {t₀ t₁ : ℝ} (ht : 0 < t₁ ∧ t₁ < t₀) {lam w : Cn n → ℝ}
    (hlam : LocallyIntegrableOn lam D volume)
    (hw_cont : ContinuousOn w {x | x ∈ D ∧ bdist D x < t₀})
    (hw_nonneg : ∀ x ∈ {x | x ∈ D ∧ bdist D x < t₀}, 0 ≤ w x)
    (hH0 : HessGeOn (q := q) D lam (fun _ => 0))
    (hHw : HessGeOn (q := q) {x | x ∈ D ∧ bdist D x < t₀} lam w) :
    ∃ a : Cn n → ℝ,
      ContinuousOn a D ∧
      (∀ x ∈ D, 0 ≤ a x) ∧
      (∀ x ∈ {x | x ∈ D ∧ bdist D x < t₁}, a x = w x) ∧
      HessGeOn (q := q) D lam a := by
  let t₂ : ℝ := (t₁ + t₀) / 2
  let t₃ : ℝ := (t₂ + t₀) / 2
  let t₄ : ℝ := (t₃ + t₀) / 2
  have ht₁₂ : t₁ < t₂ := by dsimp [t₂]; linarith [ht.2]
  have ht₂₃ : t₂ < t₃ := by dsimp [t₂, t₃]; linarith [ht.2]
  have ht₃₄ : t₃ < t₄ := by dsimp [t₂, t₃, t₄]; linarith [ht.2]
  have ht₄₀ : t₄ < t₀ := by dsimp [t₂, t₃, t₄]; linarith [ht.2]
  obtain ⟨ψ, hψ_diff, hψ_bounds, hψ_one, hψ_zero⟩ := exists_smooth_cutoff_bdist D ht₁₂
  obtain ⟨θ, hθ_diff, hθ_bounds, hθ_one, hθ_zero⟩ := exists_smooth_cutoff_bdist D ht₃₄
  let U₁ : Set (Cn n) := {x | x ∈ D ∧ bdist D x < t₀}
  let U₂ : Set (Cn n) := {x | x ∈ D ∧ t₂ < bdist D x}
  have hU₁_open : IsOpen U₁ := hD.inter (isOpen_lt (continuous_bdist D) continuous_const)
  have hU₂_open : IsOpen U₂ := hD.inter (isOpen_lt continuous_const (continuous_bdist D))
  let a : Cn n → ℝ := fun x => open Classical in if x ∈ U₁ then ψ x * w x else 0
  have ha_eq_U₁ : Set.EqOn a (fun x => ψ x * w x) U₁ := fun x hx => by simp [a, hx]
  have ha_eq_U₂ : Set.EqOn a (fun _ => 0) U₂ := by
    intro x hx
    dsimp [a]
    split_ifs with hx₁
    · rw [hψ_zero x hx.2.le, zero_mul]
    · rfl
  have ha_cont_U₁ : ContinuousOn a U₁ :=
    (hψ_diff.continuous.continuousOn.mul hw_cont).congr ha_eq_U₁
  have ha_cont_U₂ : ContinuousOn a U₂ := continuousOn_const.congr ha_eq_U₂
  have ha_cont : ContinuousOn a D := by
    intro x hxD
    by_cases hlt : bdist D x < t₀
    · exact (ha_cont_U₁.continuousAt (hU₁_open.mem_nhds ⟨hxD, hlt⟩)).continuousWithinAt
    · have hgt : t₂ < bdist D x := by linarith
      exact (ha_cont_U₂.continuousAt (hU₂_open.mem_nhds ⟨hxD, hgt⟩)).continuousWithinAt
  have ha_nonneg : ∀ x ∈ D, 0 ≤ a x := by
    intro x _
    dsimp [a]
    split_ifs with hx₁
    · exact mul_nonneg (hψ_bounds x).1 (hw_nonneg x hx₁)
    · exact le_rfl
  have ha_eq_w : ∀ x ∈ {x : Cn n | x ∈ D ∧ bdist D x < t₁}, a x = w x := by
    rintro x ⟨hxD, hlt₁⟩
    have hx₁ : x ∈ U₁ := ⟨hxD, lt_trans hlt₁ ht.2⟩
    rw [ha_eq_U₁ hx₁]
    dsimp only
    rw [hψ_one x hlt₁.le, one_mul]
  have hHa_U₁ : HessGeOn (q := q) U₁ lam a := by
    refine HessGeOn.mono_rhs (locallyIntegrableOn_of_continuousOn hU₁_open ha_cont_U₁)
      (locallyIntegrableOn_of_continuousOn hU₁_open hw_cont) (fun x hx => ?_) hHw
    rw [ha_eq_U₁ hx]
    calc ψ x * w x ≤ 1 * w x := mul_le_mul_of_nonneg_right (hψ_bounds x).2 (hw_nonneg x hx)
      _ = w x := one_mul _
  have hHa_U₂ : HessGeOn (q := q) U₂ lam a := by
    refine HessGeOn.mono_rhs (locallyIntegrableOn_of_continuousOn hU₂_open ha_cont_U₂)
      (locallyIntegrableOn_of_continuousOn hU₂_open continuousOn_const)
      (fun x hx => by rw [ha_eq_U₂ hx]) (hH0.mono_set fun _ hx => hx.1)
  refine ⟨a, ha_cont, ha_nonneg, ha_eq_w, ?_⟩
  intro η χ hχ hsupp htsupp hχ_nonneg
  let χ₁ : Cn n → ℝ := fun x => θ x * χ x
  let χ₂ : Cn n → ℝ := fun x => (1 - θ x) * χ x
  have hχ₁_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₁ := hθ_diff.mul hχ
  have hχ₂_cd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) χ₂ := (contDiff_const.sub hθ_diff).mul hχ
  have hχ₁_supp : HasCompactSupport χ₁ := hsupp.mul_left
  have hχ₂_supp : HasCompactSupport χ₂ := hsupp.mul_left
  have hχ₁_nonneg : ∀ x, 0 ≤ χ₁ x := fun x => mul_nonneg (hθ_bounds x).1 (hχ_nonneg x)
  have hχ₂_nonneg : ∀ x, 0 ≤ χ₂ x :=
    fun x => mul_nonneg (sub_nonneg.mpr (hθ_bounds x).2) (hχ_nonneg x)
  have hθ_tsupp : tsupport θ ⊆ {y : Cn n | bdist D y ≤ t₄} := by
    refine closure_minimal (fun y hy => ?_) (isClosed_le (continuous_bdist D) continuous_const)
    rw [Function.mem_support] at hy
    by_contra hnot
    exact hy (hθ_zero y (le_of_not_ge hnot))
  have h1mθ_tsupp : tsupport (fun y => 1 - θ y) ⊆ {y : Cn n | t₃ ≤ bdist D y} := by
    refine closure_minimal (fun y hy => ?_) (isClosed_le continuous_const (continuous_bdist D))
    rw [Function.mem_support] at hy
    by_contra hnot
    apply hy
    rw [hθ_one y (le_of_not_ge hnot), sub_self]
  have hχ₁_tsupp_U₁ : tsupport χ₁ ⊆ U₁ := fun x hx =>
    ⟨htsupp (tsupport_mul_subset_right hx),
      lt_of_le_of_lt (hθ_tsupp (tsupport_mul_subset_left hx)) ht₄₀⟩
  have hχ₂_tsupp_U₂ : tsupport χ₂ ⊆ U₂ := fun x hx =>
    ⟨htsupp (tsupport_mul_subset_right hx),
      lt_of_lt_of_le ht₂₃ (h1mθ_tsupp (tsupport_mul_subset_left hx))⟩
  have hχ₁_tsupp_D : tsupport χ₁ ⊆ D := fun x hx => (hχ₁_tsupp_U₁ hx).1
  have hχ₂_tsupp_D : tsupport χ₂ ⊆ D := fun x hx => (hχ₂_tsupp_U₂ hx).1
  have h_part : χ = fun x => χ₁ x + χ₂ x := by ext x; dsimp [χ₁, χ₂]; ring
  have h_ineq₁ := hHa_U₁ η χ₁ hχ₁_cd hχ₁_supp hχ₁_tsupp_U₁ hχ₁_nonneg
  have h_ineq₂ := hHa_U₂ η χ₂ hχ₂_cd hχ₂_supp hχ₂_tsupp_U₂ hχ₂_nonneg
  let S : ℝ := ∑ I, ‖η I‖ ^ 2
  have hi_l₁ := integrable_lhs_of_continuousOn hD ha_cont hχ₁_cd hχ₁_supp hχ₁_tsupp_D S
  have hi_l₂ := integrable_lhs_of_continuousOn hD ha_cont hχ₂_cd hχ₂_supp hχ₂_tsupp_D S
  have hl_eq : (∫ x, a x * χ x * S) =
      (∫ x, a x * χ₁ x * S) + ∫ x, a x * χ₂ x * S := by
    rw [← integral_add hi_l₁ hi_l₂]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp [χ₁, χ₂]
    ring
  rw [hl_eq, h_part,
    hessPairing_add_test hlam hχ₁_cd hχ₁_supp hχ₁_tsupp_D hχ₂_cd hχ₂_supp hχ₂_tsupp_D η]
  exact add_le_add h_ineq₁ h_ineq₂

/-! ### Degree raising for `HessGeOn` (`q ≤ q'`) -/

private lemma wedgeSign_insert_lt {n : ℕ} {K : Finset (Fin n)} {j m : Fin n}
    (hj : j ∉ K) (_hm : m ∉ K) (hlt : j < m) :
    wedgeSign K j * wedgeSign (insert j K) m =
      -(wedgeSign K m * wedgeSign (insert m K) j) := by
  unfold wedgeSign
  have hf1 : (insert j K).filter (· < m) = insert j (K.filter (· < m)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hiK, him⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hiK, him⟩
    · rintro (rfl | ⟨hiK, him⟩)
      · exact ⟨Or.inl rfl, hlt⟩
      · exact ⟨Or.inr hiK, him⟩
  have hf2 : (insert m K).filter (· < j) = K.filter (· < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | hiK, hij⟩
      · exact absurd (lt_trans hlt hij) (lt_irrefl j)
      · exact ⟨hiK, hij⟩
    · rintro ⟨hiK, hij⟩
      exact ⟨Or.inr hiK, hij⟩
  have hjnot : j ∉ K.filter (· < m) := fun h => hj (Finset.mem_filter.mp h).1
  rw [hf1, hf2, Finset.card_insert_of_notMem hjnot, pow_succ]
  ring

private lemma wedgeSign_insert_swap {n : ℕ} {K : Finset (Fin n)} {j m : Fin n}
    (hj : j ∉ K) (hm : m ∉ K) (hjm : j ≠ m) :
    wedgeSign K j * wedgeSign (insert j K) m =
      -(wedgeSign K m * wedgeSign (insert m K) j) := by
  rcases lt_or_gt_of_ne hjm with hlt | hgt
  · exact wedgeSign_insert_lt hj hm hlt
  · rw [wedgeSign_insert_lt hm hj hgt, neg_neg]

private lemma neg_wedgeSign_mul_star {n : ℕ} (J : Finset (Fin n)) (m : Fin n) :
    (-wedgeSign J m) * star (-wedgeSign J m) = 1 := by
  rw [star_neg, neg_mul_neg, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    norm_wedgeSign, one_pow, Complex.ofReal_one]

private noncomputable def contractConst {n q : ℕ} (η : MultiIdx n (q + 1 + 1) → ℂ)
    (m : Fin n) : MultiIdx n (q + 1) → ℂ :=
  fun L => formCoeffExt η m L

private lemma formCoeffExt_contractConst_of_mem {n q : ℕ} (η : MultiIdx n (q + 1 + 1) → ℂ)
    {m : Fin n} (j : Fin n) {K : MultiIdx n q} (hm : m ∈ K.1) :
    formCoeffExt (contractConst η m) j K = 0 := by
  by_cases hj : j ∈ K.1
  · exact formCoeffExt_of_mem _ hj
  · rw [formCoeffExt_of_notMem _ hj]
    have hm_ins : m ∈ insert j K.1 := Finset.mem_insert_of_mem hm
    change wedgeSign K.1 j * formCoeffExt η m ⟨insert j K.1, _⟩ = 0
    rw [formCoeffExt_of_mem η hm_ins, mul_zero]

private lemma formCoeffExt_contractConst_of_notMem {n q : ℕ} (η : MultiIdx n (q + 1 + 1) → ℂ)
    {m : Fin n} (j : Fin n) {K : MultiIdx n q} (hm : m ∉ K.1) :
    formCoeffExt (contractConst η m) j K =
      -wedgeSign K.1 m *
        formCoeffExt η j ⟨insert m K.1, by rw [Finset.card_insert_of_notMem hm, K.2]⟩ := by
  let L : MultiIdx n (q + 1) := ⟨insert m K.1, by rw [Finset.card_insert_of_notMem hm, K.2]⟩
  change formCoeffExt (contractConst η m) j K = -wedgeSign K.1 m * formCoeffExt η j L
  by_cases hjK : j ∈ K.1
  · have hjL : j ∈ L.1 := Finset.mem_insert_of_mem hjK
    rw [formCoeffExt_of_mem _ hjK, formCoeffExt_of_mem _ hjL, mul_zero]
  · by_cases hjm : j = m
    · subst hjm
      have hjL : j ∈ L.1 := Finset.mem_insert_self j K.1
      rw [formCoeffExt_of_notMem _ hm, formCoeffExt_of_mem _ hjL, mul_zero]
      change wedgeSign K.1 j * formCoeffExt η j L = 0
      rw [formCoeffExt_of_mem _ hjL, mul_zero]
    · have hjL : j ∉ L.1 := by simp [L, hjm, hjK]
      have hm_ins : m ∉ insert j K.1 := by simp [Ne.symm hjm, hm]
      rw [formCoeffExt_of_notMem _ hjK, formCoeffExt_of_notMem _ hjL]
      change wedgeSign K.1 j * formCoeffExt η m ⟨insert j K.1, _⟩ = _
      rw [formCoeffExt_of_notMem _ hm_ins]
      have hidx : (⟨insert m (insert j K.1), by
            rw [Finset.card_insert_of_notMem hm_ins, Finset.card_insert_of_notMem hjK, K.2]⟩ :
          MultiIdx n (q + 1 + 1)) =
          ⟨insert j L.1, by rw [Finset.card_insert_of_notMem hjL, L.2]⟩ :=
        Subtype.ext (Finset.insert_comm m j K.1)
      rw [hidx, ← mul_assoc, wedgeSign_insert_swap hjK hm hjm]
      ring

private noncomputable def hessSlice {n r : ℕ} (χ : Cn n → ℝ)
    (ξ : MultiIdx n (r + 1) → ℂ) (K : MultiIdx n r) (x : Cn n) : ℝ :=
  (∑ j : Fin n, ∑ k : Fin n,
    ddbarTest χ j k x * formCoeffExt ξ j K * star (formCoeffExt ξ k K)).re

private lemma hessKernel_eq_sum_hessSlice {n r : ℕ} (χ : Cn n → ℝ)
    (ξ : MultiIdx n (r + 1) → ℂ) (x : Cn n) :
    hessKernel χ ξ x = ∑ K : MultiIdx n r, hessSlice χ ξ K x := by
  simp only [hessKernel, hessSlice, Complex.re_sum]

private lemma sum_hessKernel_contractConst {n q : ℕ} (χ : Cn n → ℝ)
    (η : MultiIdx n (q + 1 + 1) → ℂ) (x : Cn n) :
    (∑ m : Fin n, hessKernel χ (contractConst η m) x) =
      ((q : ℝ) + 1) * hessKernel χ η x := by
  let P := {p : MultiIdx n q × Fin n // p.2 ∉ p.1.1}
  let S := {s : MultiIdx n (q + 1) × Fin n // s.2 ∈ s.1.1}
  let e : P ≃ S :=
    { toFun := fun ⟨⟨K, m⟩, hm⟩ =>
        ⟨(⟨insert m K.1, by rw [Finset.card_insert_of_notMem hm, K.2]⟩, m),
          Finset.mem_insert_self m K.1⟩
      invFun := fun ⟨⟨L, m⟩, hm⟩ =>
        ⟨(L.erase m hm, m), Finset.notMem_erase m L.1⟩
      left_inv := by
        rintro ⟨⟨⟨K, hK⟩, m⟩, hm⟩
        ext <;> simp [MultiIdx.erase, Finset.erase_insert hm]
      right_inv := by
        rintro ⟨⟨⟨L, hL⟩, m⟩, hm⟩
        ext <;> simp [MultiIdx.erase, Finset.insert_erase hm] }
  have h_split_P := (Fintype.sum_subtype_add_sum_subtype
    (fun p : MultiIdx n q × Fin n => p.2 ∈ p.1.1)
    (fun p => hessSlice χ (contractConst η p.2) p.1 x)).symm
  have h_mem_zero : (∑ p : {p : MultiIdx n q × Fin n // p.2 ∈ p.1.1},
      hessSlice χ (contractConst η p.1.2) p.1.1 x) = 0 := by
    refine Finset.sum_eq_zero fun p _ => ?_
    simp [hessSlice, formCoeffExt_contractConst_of_mem η _ p.2]
  have h_notMem_eq : ∀ p : P,
      hessSlice χ (contractConst η p.1.2) p.1.1 x = hessSlice χ η (e p).1.1 x := by
    rintro ⟨⟨K, m⟩, hm⟩
    have hm' : m ∉ K.1 := hm
    let L : MultiIdx n (q + 1) := ⟨insert m K.1, by rw [Finset.card_insert_of_notMem hm', K.2]⟩
    have heL : (e ⟨⟨K, m⟩, hm⟩).1.1 = L := rfl
    rw [heL]
    dsimp only [hessSlice]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [formCoeffExt_contractConst_of_notMem η j hm',
      formCoeffExt_contractConst_of_notMem η k hm', star_mul]
    change ddbarTest χ j k x * (-wedgeSign K.1 m * formCoeffExt η j L) *
        (star (formCoeffExt η k L) * star (-wedgeSign K.1 m)) =
      ddbarTest χ j k x * formCoeffExt η j L * star (formCoeffExt η k L)
    calc ddbarTest χ j k x * (-wedgeSign K.1 m * formCoeffExt η j L) *
          (star (formCoeffExt η k L) * star (-wedgeSign K.1 m))
        = ((-wedgeSign K.1 m) * star (-wedgeSign K.1 m)) *
            (ddbarTest χ j k x * formCoeffExt η j L * star (formCoeffExt η k L)) := by ring
      _ = ddbarTest χ j k x * formCoeffExt η j L * star (formCoeffExt η k L) := by
          rw [neg_wedgeSign_mul_star K.1 m, one_mul]
  have h_split_S := (Fintype.sum_subtype_add_sum_subtype
    (fun s : MultiIdx n (q + 1) × Fin n => s.2 ∈ s.1.1)
    (fun s => if s.2 ∈ s.1.1 then hessSlice χ η s.1 x else (0 : ℝ))).symm
  have h_notMem_S_zero : (∑ s : {s : MultiIdx n (q + 1) × Fin n // ¬ s.2 ∈ s.1.1},
      (if s.1.2 ∈ s.1.1.1 then hessSlice χ η s.1.1 x else (0 : ℝ))) = 0 := by
    refine Finset.sum_eq_zero fun s _ => ?_
    simp [s.2]
  simp_rw [hessKernel_eq_sum_hessSlice]
  calc (∑ m : Fin n, ∑ K : MultiIdx n q, hessSlice χ (contractConst η m) K x)
      = ∑ K : MultiIdx n q, ∑ m : Fin n, hessSlice χ (contractConst η m) K x := Finset.sum_comm
    _ = ∑ p : MultiIdx n q × Fin n, hessSlice χ (contractConst η p.2) p.1 x :=
        (Fintype.sum_prod_type (fun p : MultiIdx n q × Fin n =>
          hessSlice χ (contractConst η p.2) p.1 x)).symm
    _ = ∑ p : P, hessSlice χ (contractConst η p.1.2) p.1.1 x := by
        rw [h_split_P, h_mem_zero, zero_add]
    _ = ∑ p : P, hessSlice χ η (e p).1.1 x := Finset.sum_congr rfl fun p _ => h_notMem_eq p
    _ = ∑ s : S, hessSlice χ η s.1.1 x := e.sum_comp (fun s : S => hessSlice χ η s.1.1 x)
    _ = ∑ s : S, (if s.1.2 ∈ s.1.1.1 then hessSlice χ η s.1.1 x else 0) :=
        Finset.sum_congr rfl fun s _ => by simp [s.2]
    _ = ∑ s : MultiIdx n (q + 1) × Fin n,
          (if s.2 ∈ s.1.1 then hessSlice χ η s.1 x else 0) := by
        rw [h_split_S, h_notMem_S_zero, add_zero]
    _ = ∑ L : MultiIdx n (q + 1), ∑ m : Fin n,
          (if m ∈ L.1 then hessSlice χ η L x else 0) := Fintype.sum_prod_type _
    _ = ∑ L : MultiIdx n (q + 1), ((q : ℝ) + 1) * hessSlice χ η L x := by
        refine Finset.sum_congr rfl fun L _ => ?_
        have hfilt : Finset.univ.filter (fun m : Fin n => m ∈ L.1) = L.1 := by
          ext m; simp
        rw [← Finset.sum_filter, hfilt, Finset.sum_const, L.2, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
    _ = ((q : ℝ) + 1) * ∑ L : MultiIdx n (q + 1), hessSlice χ η L x := by
        rw [Finset.mul_sum]

private lemma hessGeOn_succ {n q : ℕ} {U : Set (Cn n)} (hU : IsOpen U) {lam a : Cn n → ℝ}
    (hlam : LocallyIntegrableOn lam U volume)
    (ha_cont : ContinuousOn a U) (ha_nonneg : ∀ x ∈ U, 0 ≤ a x)
    (h : HessGeOn (q := q) U lam a) :
    HessGeOn (q := q + 1) U lam a := by
  intro η χ hχ hsupp htsupp hχ_nonneg
  have h_sum_ineq :
      (∑ m : Fin n, ∫ x, a x * χ x * (∑ L : MultiIdx n (q + 1), ‖contractConst η m L‖ ^ 2)) ≤
        ∑ m : Fin n, hessPairing (q := q) lam χ (contractConst η m) :=
    Finset.sum_le_sum fun m _ => h (contractConst η m) χ hχ hsupp htsupp hχ_nonneg
  have h_rhs :
      (∑ m : Fin n, hessPairing (q := q) lam χ (contractConst η m)) =
        ((q : ℝ) + 1) * hessPairing (q := q + 1) lam χ η := by
    change (∑ m : Fin n, ∫ x, lam x * hessKernel χ (contractConst η m) x) =
      ((q : ℝ) + 1) * ∫ x, lam x * hessKernel χ η x
    rw [← integral_finsetSum _ fun m _ =>
      integrable_lam_mul_hessKernel hlam hχ hsupp htsupp (contractConst η m),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Finset.mul_sum, sum_hessKernel_contractConst]
    ring
  have h_lhs :
      (∑ m : Fin n, ∫ x, a x * χ x * (∑ L : MultiIdx n (q + 1), ‖contractConst η m L‖ ^ 2)) =
        (((q + 1 : ℕ) : ℝ) + 1) * ∫ x, a x * χ x * (∑ I : MultiIdx n (q + 1 + 1), ‖η I‖ ^ 2) := by
    rw [← integral_finsetSum _ fun m _ =>
      integrable_lhs_of_continuousOn hU ha_cont hχ hsupp htsupp
        (∑ L : MultiIdx n (q + 1), ‖contractConst η m L‖ ^ 2),
      ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
    dsimp only
    rw [← Finset.mul_sum]
    have h_norm :
        (∑ m : Fin n, ∑ L : MultiIdx n (q + 1), ‖contractConst η m L‖ ^ 2) =
          (((q + 1 : ℕ) : ℝ) + 1) * ∑ I : MultiIdx n (q + 1 + 1), ‖η I‖ ^ 2 := by
      dsimp only [contractConst]
      rw [Finset.sum_comm]
      exact sum_norm_sq_formCoeffExt η
    rw [h_norm]
    ring
  rw [h_lhs, h_rhs] at h_sum_ineq
  have h_int_nonneg : 0 ≤ ∫ x, a x * χ x * (∑ I : MultiIdx n (q + 1 + 1), ‖η I‖ ^ 2) := by
    refine integral_nonneg fun x => ?_
    by_cases hx : x ∈ tsupport χ
    · exact mul_nonneg (mul_nonneg (ha_nonneg x (htsupp hx)) (hχ_nonneg x))
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    · simp [image_eq_zero_of_notMem_tsupport hx]
  have hq_le : ((q : ℝ) + 1) ≤ ((q + 1 : ℕ) : ℝ) + 1 := by push_cast; linarith
  have h_mul :
      ((q : ℝ) + 1) * (∫ x, a x * χ x * (∑ I : MultiIdx n (q + 1 + 1), ‖η I‖ ^ 2)) ≤
        ((q : ℝ) + 1) * hessPairing (q := q + 1) lam χ η :=
    (mul_le_mul_of_nonneg_right hq_le h_int_nonneg).trans h_sum_ineq
  exact le_of_mul_le_mul_left h_mul (by positivity)

private lemma hessGeOn_mono_deg {n q q' : ℕ} (hqq' : q ≤ q')
    {U : Set (Cn n)} (hU : IsOpen U) {lam a : Cn n → ℝ}
    (hlam : LocallyIntegrableOn lam U volume)
    (ha_cont : ContinuousOn a U) (ha_nonneg : ∀ x ∈ U, 0 ≤ a x)
    (h : HessGeOn (q := q) U lam a) :
    HessGeOn (q := q') U lam a :=
  Nat.le_induction h (fun _ _ ih => hessGeOn_succ hU hlam ha_cont ha_nonneg ih) q' hqq'

/-- [cor:collars] **Corollary 9.2** (Collars and higher degrees). Let `D ⋐ ℂⁿ` be pseudoconvex
(`Bornology.IsBounded D`, `IsPseudoconvex D`), `1 ≤ q_paper ≤ q'_paper ≤ n` (`q ≤ q'`, `q' < n`,
degrees `q + 1` and `q' + 1`), and `0 < t₁ < t₀`. Suppose `lam ∈ L^∞(D; ℝ)` satisfies
`H^{[q+1]}_lam ≥ 0` in distributions on `D` and `H^{[q+1]}_lam ≥ w · Id` in distributions on the
collar `{x ∈ D : δ_D(x) < t₀}`, where `w ≥ 0` is continuous there. Then for an absolute constant
`C > 0` and every `u ∈ 𝒱_{q'+1}(D)`,
`∫⁻_{x ∈ D, δ_D(x) < t₁} w(x) |u(x)|² dV(x) ≤ C max(1, osc_D lam) Q_D(u)`.

Encoding notes:
* Following `thm_9_1`, the weighted collar integral is written with `lintegral` (`∫⁻` in `ℝ≥0∞`) so
 finiteness and the numerical bound are both asserted without Bochner `0`-on-divergence junk.
* Retaining `thm_9_1`'s explicit factor `C * max 1 (essOsc D lam)` (with `C > 0` chosen before
 `n, q, q', D, t₀, t₁, lam, w`) matches the proof of Corollary 9.2 (`H^{[q'+1]}_lam ≥ (χ w) Id`
 on `D`, since `(q'+1)/(q+1) ≥ 1`, followed by `thm_9_1`), immediately yields `∃ C' > 0` for any
 fixed `(D, lam)` via `C' := C * max 1 (essOsc D lam)`, and lets `thm_1_4` control the constant
 uniformly in `(D, lam)` via upper bounds on `essOsc D lam`. -/
theorem cor_9_2 :
    ∃ C : ℝ, 0 < C ∧
      ∀ {n q q' : ℕ}, q ≤ q' → q' < n →
      ∀ (D : Set (Cn n)) (t₀ t₁ : ℝ),
        Bornology.IsBounded D → IsPseudoconvex D →
        0 < t₁ ∧ t₁ < t₀ →
        ∀ (lam w : Cn n → ℝ),
          MemLp lam ⊤ (volume.restrict D) →
          ContinuousOn w {x | x ∈ D ∧ bdist D x < t₀} →
          (∀ x ∈ {x | x ∈ D ∧ bdist D x < t₀}, 0 ≤ w x) →
          HessGeOn (q := q) D lam (fun _ => 0) →
          HessGeOn (q := q) {x | x ∈ D ∧ bdist D x < t₀} lam w →
          ∀ u : L2Form n (q' + 1), InV D u →
            (∫⁻ x in {x | x ∈ D ∧ bdist D x < t₁},
              ENNReal.ofReal (w x) *
                (∑ I : MultiIdx n (q' + 1),
                  ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) ≤
              ENNReal.ofReal (C * max 1 (essOsc D lam) * Qform D u) := by
  obtain ⟨C, hC_pos, hthm⟩ := thm_9_1
  refine ⟨C, hC_pos, ?_⟩
  intro n q q' hqq' hq'n D t₀ t₁ hb hpc ht lam w hlam hw_cont hw_nonneg hH0 hHw u hu
  have hD_open : IsOpen D := hpc.isOpen
  have hlam_loc : LocallyIntegrableOn lam D volume :=
    locallyIntegrableOn_of_memLp_top hD_open.measurableSet hlam
  obtain ⟨a, ha_cont, ha_nonneg, ha_eq_w, hHa_q⟩ :=
    exists_collar_weight hD_open ht hlam_loc hw_cont hw_nonneg hH0 hHw
  have hHa_q' : HessGeOn (q := q') D lam a :=
    hessGeOn_mono_deg hqq' hD_open hlam_loc ha_cont ha_nonneg hHa_q
  have h_est := hthm hq'n D lam a hb hpc hlam ha_cont ha_nonneg hHa_q' u hu
  let S₁ : Set (Cn n) := {x | x ∈ D ∧ bdist D x < t₁}
  have hS₁_meas : MeasurableSet S₁ :=
    (hD_open.inter (isOpen_lt (continuous_bdist D) continuous_const)).measurableSet
  have hS₁_sub : S₁ ⊆ D := fun _ hx => hx.1
  let F : Cn n → ℝ≥0∞ := fun x =>
    ∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2
  calc (∫⁻ x in S₁, ENNReal.ofReal (w x) * F x)
      = ∫⁻ x in S₁, ENNReal.ofReal (a x) * F x :=
        lintegral_congr_ae ((ae_restrict_mem hS₁_meas).mono fun x hx => by
          dsimp only; rw [ha_eq_w x hx])
    _ ≤ ∫⁻ x in D, ENNReal.ofReal (a x) * F x :=
        lintegral_mono' (Measure.restrict_mono hS₁_sub le_rfl) le_rfl
    _ ≤ ENNReal.ofReal (C * max 1 (essOsc D lam) * Qform D u) := h_est

end CConvexGromov.Paper
