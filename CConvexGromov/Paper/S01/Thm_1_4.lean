import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Paper.S08.Lem_8_1
import CConvexGromov.Paper.S09.Cor_9_2
import CConvexGromov.Paper.S10.Lem_10_2

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 1.4: Zero-extension estimates from bounded weights (`[thm:zero-extension]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory

section Thm14Helpers

open Filter Set Topology FourierTransform SchwartzMap LineDeriv
open scoped ContDiff ENNReal InnerProductSpace

/-! ### Helper 1: Translation invariance of `∂̄`, `∂̄*`, `Qform`, and bounded-diameter coercivity -/

private noncomputable def shiftFn {n : ℕ} (z₀ : Cn n) (f : L2Fn n) : L2Fn n :=
  ((Lp.memLp f).comp_measurePreserving (measurePreserving_add_right volume z₀)).toLp
    ((f : Cn n → ℂ) ∘ fun x => x + z₀)

private lemma coeFn_shiftFn {n : ℕ} (z₀ : Cn n) (f : L2Fn n) :
    (shiftFn z₀ f : Cn n → ℂ) =ᵐ[volume] fun x => (f : Cn n → ℂ) (x + z₀) :=
  MemLp.coeFn_toLp _

private lemma shiftFn_neg_shiftFn {n : ℕ} (z₀ : Cn n) (f : L2Fn n) :
    shiftFn (-z₀) (shiftFn z₀ f) = f := by
  rw [Lp.ext_iff]
  have h1 := coeFn_shiftFn (-z₀) (shiftFn z₀ f)
  have h2 : (fun x : Cn n => (shiftFn z₀ f : Cn n → ℂ) (x + -z₀)) =ᵐ[volume]
      fun x : Cn n => (f : Cn n → ℂ) ((x + -z₀) + z₀) :=
    (measurePreserving_add_right volume (-z₀)).quasiMeasurePreserving.ae_eq_comp
      (coeFn_shiftFn z₀ f)
  filter_upwards [h1, h2] with x hx1 hx2
  rw [hx1, hx2, neg_add_cancel_right]

private lemma inner_shiftFn {n : ℕ} (z₀ : Cn n) (f g : L2Fn n) :
    ⟪shiftFn z₀ f, shiftFn z₀ g⟫_ℂ = ⟪f, g⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  have hcongr : (∫ x : Cn n, ⟪(shiftFn z₀ f : Cn n → ℂ) x, (shiftFn z₀ g : Cn n → ℂ) x⟫_ℂ) =
      ∫ x : Cn n, ⟪(f : Cn n → ℂ) (x + z₀), (g : Cn n → ℂ) (x + z₀)⟫_ℂ := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_shiftFn z₀ f, coeFn_shiftFn z₀ g] with x hxf hxg
    rw [hxf, hxg]
  rw [hcongr]
  exact integral_add_right_eq_self
    (fun y : Cn n => ⟪(f : Cn n → ℂ) y, (g : Cn n → ℂ) y⟫_ℂ) z₀

private lemma norm_sq_shiftFn {n : ℕ} (z₀ : Cn n) (f : L2Fn n) :
    ‖shiftFn z₀ f‖ ^ 2 = ‖f‖ ^ 2 := by
  rw [← L2Fn.integral_norm_sq, ← L2Fn.integral_norm_sq]
  have hcongr : (∫ x : Cn n, ‖(shiftFn z₀ f : Cn n → ℂ) x‖ ^ 2) =
      ∫ x : Cn n, ‖(f : Cn n → ℂ) (x + z₀)‖ ^ 2 := by
    refine integral_congr_ae ?_
    filter_upwards [coeFn_shiftFn z₀ f] with x hx
    rw [hx]
  rw [hcongr]
  exact integral_add_right_eq_self (fun y : Cn n => ‖(f : Cn n → ℂ) y‖ ^ 2) z₀

private noncomputable def shiftForm {n q : ℕ} (z₀ : Cn n) (u : L2Form n q) : L2Form n q :=
  WithLp.toLp 2 fun I => shiftFn z₀ (u.ofLp I)

private lemma shiftForm_ofLp {n q : ℕ} (z₀ : Cn n) (u : L2Form n q) (I : MultiIdx n q) :
    (shiftForm z₀ u).ofLp I = shiftFn z₀ (u.ofLp I) := rfl

private lemma shiftForm_neg_shiftForm {n q : ℕ} (z₀ : Cn n) (u : L2Form n q) :
    shiftForm (-z₀) (shiftForm z₀ u) = u := by
  ext I : 1
  exact shiftFn_neg_shiftFn z₀ (u.ofLp I)

private lemma inner_shiftForm {n q : ℕ} (z₀ : Cn n) (u v : L2Form n q) :
    ⟪shiftForm z₀ u, shiftForm z₀ v⟫_ℂ = ⟪u, v⟫_ℂ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun I _ => inner_shiftFn z₀ (u.ofLp I) (v.ofLp I)

private lemma norm_sq_shiftForm {n q : ℕ} (z₀ : Cn n) (u : L2Form n q) :
    ‖shiftForm z₀ u‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [L2Form.norm_sq_eq_sum, L2Form.norm_sq_eq_sum]
  exact Finset.sum_congr rfl fun I _ => norm_sq_shiftFn z₀ (u.ofLp I)

private lemma supportedIn_shiftForm {n q : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    (z₀ : Cn n) {u : L2Form n q} (hu : SupportedIn D u) :
    SupportedIn ((fun x : Cn n => x + z₀) ⁻¹' D) (shiftForm z₀ u) := by
  let D' : Set (Cn n) := (fun x : Cn n => x + z₀) ⁻¹' D
  have hD' : IsOpen D' := hD.preimage (continuous_id.add continuous_const)
  intro I
  have huI : ∀ᵐ x ∂volume, x ∉ D → ((u.ofLp I : L2Fn n) : Cn n → ℂ) x = 0 :=
    (ae_restrict_iff' hD.measurableSet.compl).mp (hu I)
  have huI_shift : ∀ᵐ x ∂volume, x + z₀ ∉ D → ((u.ofLp I : L2Fn n) : Cn n → ℂ) (x + z₀) = 0 :=
    (measurePreserving_add_right volume z₀).quasiMeasurePreserving.tendsto_ae.eventually huI
  rw [Filter.EventuallyEq, ae_restrict_iff' hD'.measurableSet.compl]
  filter_upwards [coeFn_shiftFn z₀ (u.ofLp I), huI_shift] with x hx hx0 hxnot
  change ((shiftForm z₀ u).ofLp I : Cn n → ℂ) x = 0
  rw [shiftForm_ofLp, hx]
  exact hx0 hxnot

private lemma isTestFn_sub_right {n : ℕ} {D : Set (Cn n)} (z₀ : Cn n) {φ : Cn n → ℂ}
    (hφ : IsTestFn ((fun x : Cn n => x + z₀) ⁻¹' D) φ) :
    IsTestFn D (fun y => φ (y - z₀)) := by
  let ψ : Cn n → ℂ := fun y => φ (y - z₀)
  have hcd : ContDiff ℝ (∞ : ℕ∞ω) ψ := hφ.1.comp (contDiff_id.sub contDiff_const)
  let K : Set (Cn n) := (fun x : Cn n => x + z₀) '' tsupport φ
  have hK_comp : IsCompact K := hφ.2.1.image (continuous_id.add continuous_const)
  have hsupp_sub : Function.support ψ ⊆ K := by
    intro y hy
    rw [Function.mem_support] at hy
    have hmem : y - z₀ ∈ tsupport φ := subset_tsupport φ (Function.mem_support.mpr hy)
    exact ⟨y - z₀, hmem, sub_add_cancel y z₀⟩
  have htsupp_sub : tsupport ψ ⊆ K := closure_minimal hsupp_sub hK_comp.isClosed
  have hK_D : K ⊆ D := by
    rintro _ ⟨x, hx, rfl⟩
    exact hφ.2.2 hx
  exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact hK_comp
    ((subset_tsupport ψ).trans htsupp_sub), htsupp_sub.trans hK_D⟩

private lemma dbarPartial_sub_right {n : ℕ} (z₀ : Cn n) {φ : Cn n → ℂ}
    (hφ : ContDiff ℝ 1 φ) (j : Fin n) (x : Cn n) :
    dbarPartial j (fun y => φ (y - z₀)) (x + z₀) = dbarPartial j φ x := by
  have hdf : ∀ v : Cn n, fderiv ℝ (fun y => φ (y - z₀)) (x + z₀) v = fderiv ℝ φ x v := by
    intro v
    have hpath : HasFDerivAt (fun y : Cn n => y - z₀) (ContinuousLinearMap.id ℝ (Cn n)) (x + z₀) := by
      simpa using (hasFDerivAt_id (x + z₀)).sub_const z₀
    have hdφ : HasFDerivAt φ (fderiv ℝ φ x) ((x + z₀) - z₀) := by
      rw [add_sub_cancel_right]
      exact (hφ.differentiable one_ne_zero x).hasFDerivAt
    have hcomp := (hdφ.comp (x + z₀) hpath).fderiv
    exact congrArg (fun L : Cn n →L[ℝ] ℂ => L v) hcomp
  simp [dbarPartial, hdf]

private lemma isDbar_shiftForm {n q : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    (z₀ : Cn n) {u : L2Form n q} {f : L2Form n (q + 1)} (hf : IsDbar D u f) :
    IsDbar ((fun x : Cn n => x + z₀) ⁻¹' D) (shiftForm z₀ u) (shiftForm z₀ f) := by
  refine ⟨supportedIn_shiftForm hD z₀ hf.1, fun J φ hφ => ?_⟩
  let ψ : Cn n → ℂ := fun y => φ (y - z₀)
  have hψ : IsTestFn D ψ := isTestFn_sub_right z₀ hφ
  have hlhs : (∫ x : Cn n, (((shiftForm z₀ f).ofLp J : L2Fn n) : Cn n → ℂ) x * φ x) =
      ∫ y : Cn n, ((f.ofLp J : L2Fn n) : Cn n → ℂ) y * ψ y := by
    have hcongr : (∫ x : Cn n, (((shiftForm z₀ f).ofLp J : L2Fn n) : Cn n → ℂ) x * φ x) =
        ∫ x : Cn n, ((f.ofLp J : L2Fn n) : Cn n → ℂ) (x + z₀) * ψ (x + z₀) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_shiftFn z₀ (f.ofLp J)] with x hx
      rw [shiftForm_ofLp, hx]
      simp [ψ]
    rw [hcongr]
    exact integral_add_right_eq_self
      (fun y : Cn n => ((f.ofLp J : L2Fn n) : Cn n → ℂ) y * ψ y) z₀
  have hrhs : ∀ j : {i // i ∈ J.1},
      (∫ x : Cn n, (((shiftForm z₀ u).ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
          dbarPartial j.1 φ x) =
        ∫ y : Cn n, ((u.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) y *
          dbarPartial j.1 ψ y := by
    intro j
    have hcongr :
        (∫ x : Cn n, (((shiftForm z₀ u).ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x *
            dbarPartial j.1 φ x) =
          ∫ x : Cn n, ((u.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) (x + z₀) *
            dbarPartial j.1 ψ (x + z₀) := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_shiftFn z₀ (u.ofLp (J.erase j.1 j.2))] with x hx
      rw [shiftForm_ofLp, hx, dbarPartial_sub_right z₀ (hφ.1.of_le (by simp)) j.1 x]
    rw [hcongr]
    exact integral_add_right_eq_self
      (fun y : Cn n => ((u.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) y *
        dbarPartial j.1 ψ y) z₀
  rw [hlhs, hf.2 J ψ hψ]
  simp_rw [hrhs]

private lemma isDbarStar_shiftForm {n q : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    (z₀ : Cn n) {u : L2Form n (q + 1)} {g : L2Form n q} (hug : IsDbarStar D u g) :
    IsDbarStar ((fun x : Cn n => x + z₀) ⁻¹' D) (shiftForm z₀ u) (shiftForm z₀ g) := by
  let D' : Set (Cn n) := (fun x : Cn n => x + z₀) ⁻¹' D
  have hD' : IsOpen D' := hD.preimage (continuous_id.add continuous_const)
  have hpre : (fun y : Cn n => y + -z₀) ⁻¹' D' = D := by
    ext y
    simp [D', neg_add_cancel_right]
  refine ⟨supportedIn_shiftForm hD z₀ hug.1, fun w f hw hwf => ?_⟩
  have hw_back : SupportedIn D (shiftForm (-z₀) w) := by
    rw [← hpre]
    exact supportedIn_shiftForm hD' (-z₀) hw
  have hwf_back : IsDbar D (shiftForm (-z₀) w) (shiftForm (-z₀) f) := by
    rw [← hpre]
    exact isDbar_shiftForm hD' (-z₀) hwf
  have heq := hug.2 (shiftForm (-z₀) w) (shiftForm (-z₀) f) hw_back hwf_back
  calc ⟪f, shiftForm z₀ u⟫_ℂ
      = ⟪shiftForm (-z₀) f, shiftForm (-z₀) (shiftForm z₀ u)⟫_ℂ :=
        (inner_shiftForm (-z₀) f (shiftForm z₀ u)).symm
    _ = ⟪shiftForm (-z₀) f, u⟫_ℂ := by rw [shiftForm_neg_shiftForm]
    _ = ⟪shiftForm (-z₀) w, g⟫_ℂ := heq
    _ = ⟪shiftForm (-z₀) w, shiftForm (-z₀) (shiftForm z₀ g)⟫_ℂ := by
        rw [shiftForm_neg_shiftForm]
    _ = ⟪w, shiftForm z₀ g⟫_ℂ := inner_shiftForm (-z₀) w (shiftForm z₀ g)

private lemma isPseudoconvex_shift {n : ℕ} {D : Set (Cn n)} (z₀ : Cn n)
    (hpc : IsPseudoconvex D) :
    IsPseudoconvex ((fun x : Cn n => x + z₀) ⁻¹' D) := by
  rcases hpc with ⟨hD, ψ, hψ, hcomp⟩
  let D' : Set (Cn n) := (fun x : Cn n => x + z₀) ⁻¹' D
  let ψ' : Cn n → ℝ := fun x => ψ (x + z₀)
  refine ⟨hD.preimage (continuous_id.add continuous_const), ψ', ?_, fun c => ?_⟩
  · refine ⟨hψ.1.comp (continuousOn_id.add continuousOn_const) (fun _ hx => hx), fun a b hdisc => ?_⟩
    have hdisc' : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → (a + z₀) + ζ • b ∈ D := by
      intro ζ hζ
      have hm : a + ζ • b ∈ D' := hdisc ζ hζ
      simpa [D', add_right_comm] using hm
    have hmean := hψ.2 (a + z₀) b hdisc'
    simpa [ψ', add_right_comm] using hmean
  · have heq : {x : Cn n | x ∈ D' ∧ ψ' x ≤ c} =
        (fun y : Cn n => y - z₀) '' {y : Cn n | y ∈ D ∧ ψ y ≤ c} := by
      ext x
      simp only [D', ψ', mem_ofPred_eq, mem_preimage, mem_image]
      constructor
      · exact fun hx => ⟨x + z₀, hx, add_sub_cancel_right x z₀⟩
      · rintro ⟨y, hy, rfl⟩
        simpa [sub_add_cancel] using hy
    rw [heq]
    exact (hcomp c).image (continuous_id.sub continuous_const)

private lemma coercive_of_diam_le (n : ℕ) (R : ℝ) (_hR : 0 < R) :
    ∃ C_coer : ℝ, 0 < C_coer ∧
      ∀ (D : Set (Cn n)), Bornology.IsBounded D → IsPseudoconvex D → Metric.diam D ≤ R →
        ∀ q : ℕ, q < n →
          ∀ u : L2Form n (q + 1), InV D u → ‖u‖ ^ 2 ≤ C_coer * Qform D u := by
  obtain ⟨C_R, hCR_pos, hCR⟩ := lem_8_1_coercive n (R + 1)
  refine ⟨C_R, hCR_pos, fun D hbdd hpc hdiam q hqn u hu => ?_⟩
  rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · have hu0 : u = 0 := (supportedIn_empty_iff u).mp hu.1
    rw [hu0, norm_zero, sq, mul_zero]
    exact mul_nonneg hCR_pos.le (Qform_nonneg ∅ 0)
  · let D' : Set (Cn n) := (fun x : Cn n => x + z₀) ⁻¹' D
    have hD'_ball : D' ⊆ Metric.ball 0 (R + 1) := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      have hdist : dist (x + z₀) z₀ ≤ Metric.diam D :=
        Metric.dist_le_diam_of_mem hbdd hx hz₀
      rw [dist_eq_norm, add_sub_cancel_right] at hdist
      linarith
    have hD'_pc : IsPseudoconvex D' := isPseudoconvex_shift z₀ hpc
    rcases hu with ⟨hu_supp, ⟨fu, hfu⟩, ⟨gu, hgu⟩⟩
    have hfu' : IsDbar D' (shiftForm z₀ u) (shiftForm z₀ fu) :=
      isDbar_shiftForm hpc.isOpen z₀ hfu
    have hgu' : IsDbarStar D' (shiftForm z₀ u) (shiftForm z₀ gu) :=
      isDbarStar_shiftForm hpc.isOpen z₀ hgu
    have hu'_inV : InV D' (shiftForm z₀ u) :=
      ⟨supportedIn_shiftForm hpc.isOpen z₀ hu_supp, ⟨_, hfu'⟩, ⟨_, hgu'⟩⟩
    have hQ : Qform D' (shiftForm z₀ u) = Qform D u := by
      rw [Qform_eq hD'_pc.isOpen hfu' hgu', Qform_eq hpc.isOpen hfu hgu,
        norm_sq_shiftForm, norm_sq_shiftForm]
    have hcoer := hCR D' hD'_ball hD'_pc q hqn (shiftForm z₀ u) hu'_inV
    rwa [norm_sq_shiftForm, hQ] at hcoer

/-! ### Helper 2: Weighted `L²` estimate `(11.1)` on `D` from `cor_9_2` and `coercive_of_diam_le` -/

private lemma weighted_l2_le_Qform {n : ℕ} (hn : 1 ≤ n) (s b c t₀ O R : ℝ)
    (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) (hc : 0 < c)
    (ht : 0 < t₀ ∧ t₀ < 1) (_hO : 0 ≤ O) (hR : 0 < R) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ {q q' : ℕ}, q ≤ q' → q' < n →
      ∀ (D : Set (Cn n)) (lam : Cn n → ℝ),
        Bornology.IsBounded D → IsPseudoconvex D →
        MemLp lam ⊤ (volume.restrict D) →
        essOsc D lam ≤ O → Metric.diam D ≤ R →
        HessGeOn (q := q) D lam (fun _ => 0) →
        HessGeOn (q := q) {x | x ∈ D ∧ bdist D x < t₀} lam
          (fun x => c * bdist D x ^ (-2 * s) * ell (bdist D x) ^ (-2 * b)) →
        ∀ a : L2Form n (q' + 1), InV D a →
          (∫⁻ x in D,
            ENNReal.ofReal (truncBdist D x ^ (-2 * s) * ell (truncBdist D x) ^ (-2 * b)) *
              (∑ I : MultiIdx n (q' + 1), ‖((a.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)) ≤
            ENNReal.ofReal (C₁ * Qform D a) := by
  obtain ⟨C₉, hC₉_pos, hC₉⟩ := cor_9_2
  obtain ⟨C_coer, hCcoer_pos, hCcoer⟩ := coercive_of_diam_le n R hR
  let t₁ : ℝ := min (t₀ / 2) (1 / 2)
  have ht₁_pos : 0 < t₁ := lt_min (half_pos ht.1) (by norm_num)
  have ht₁_lt_t₀ : t₁ < t₀ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self ht.1)
  have ht₁_le_half : t₁ ≤ 1 / 2 := min_le_right _ _
  let C₁ : ℝ := C₉ * max 1 O / c + t₁ ^ (-2 * s) * C_coer
  have hC₁_pos : 0 < C₁ := by
    have hmax_pos : (0 : ℝ) < max 1 O := lt_of_lt_of_le zero_lt_one (le_max_left 1 O)
    have hrpow_pos : 0 < t₁ ^ (-2 * s) := Real.rpow_pos_of_pos ht₁_pos (-2 * s)
    positivity
  refine ⟨C₁, hC₁_pos, fun {q q'} hqq' hq'n D lam hbdd hpc hlam hosc hdiam hhessD hhessC a ha => ?_⟩
  let V₀ : Set (Cn n) := {x | x ∈ D ∧ bdist D x < t₀}
  let U₁ : Set (Cn n) := {x | x ∈ D ∧ bdist D x < t₁}
  let U₂ : Set (Cn n) := {x | x ∈ D ∧ t₁ ≤ bdist D x}
  let Φ : Cn n → ℝ≥0∞ := fun x =>
    ∑ I : MultiIdx n (q' + 1), ‖((a.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2
  let K : Cn n → ℝ := fun x => truncBdist D x ^ (-2 * s) * ell (truncBdist D x) ^ (-2 * b)
  have hD_union : D = U₁ ∪ U₂ := by
    ext x
    simp only [U₁, U₂, mem_union, mem_ofPred_eq]
    exact ⟨fun hx => (lt_or_ge (bdist D x) t₁).imp (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩),
      fun h => h.elim And.left And.left⟩
  -- Part 1: Collar `{x ∈ D : bdist D x < t₁}` via `cor_9_2`
  let w : Cn n → ℝ := fun x => c * bdist D x ^ (-2 * s) * ell (bdist D x) ^ (-2 * b)
  have hbdist_pos : ∀ x ∈ D, 0 < bdist D x :=
    fun _ hx => bdist_pos_of_isBounded hn hpc.isOpen hbdd hx
  have hell_pos_V₀ : ∀ x ∈ V₀, 1 < ell (bdist D x) :=
    fun x hx => one_lt_ell_of_pos_of_lt_one (hbdist_pos x hx.1) (hx.2.trans ht.2)
  have hw_cont : ContinuousOn w V₀ := by
    have hbd_cont : ContinuousOn (bdist D) V₀ := (continuous_bdist D).continuousOn
    have hrpow1 : ContinuousOn (fun x => bdist D x ^ (-2 * s)) V₀ :=
      hbd_cont.rpow_const fun x hx => Or.inl (hbdist_pos x hx.1).ne'
    have hell_cont : ContinuousOn (fun x => ell (bdist D x)) V₀ := by
      unfold ell
      exact (continuousOn_const.div hbd_cont fun x hx => (hbdist_pos x hx.1).ne').log
        fun x hx => (div_pos (Real.exp_pos 1) (hbdist_pos x hx.1)).ne'
    have hrpow2 : ContinuousOn (fun x => ell (bdist D x) ^ (-2 * b)) V₀ :=
      hell_cont.rpow_const fun x hx => Or.inl (zero_lt_one.trans (hell_pos_V₀ x hx)).ne'
    exact (continuousOn_const.mul hrpow1).mul hrpow2
  have hw_nn : ∀ x ∈ V₀, 0 ≤ w x := by
    intro x hx
    exact mul_nonneg (mul_nonneg hc.le (Real.rpow_nonneg (bdist_nonneg D x) _))
      (Real.rpow_nonneg (zero_lt_one.trans (hell_pos_V₀ x hx)).le _)
  have hcor := hC₉ hqq' hq'n D t₀ t₁ hbdd hpc ⟨ht₁_pos, ht₁_lt_t₀⟩ lam w hlam
    hw_cont hw_nn hhessD hhessC a ha
  have hU₁_open : IsOpen U₁ :=
    hpc.isOpen.inter (isOpen_lt (continuous_bdist D) continuous_const)
  have hU₁_eq : (∫⁻ x in U₁, ENNReal.ofReal (K x) * Φ x) =
      ENNReal.ofReal c⁻¹ * ∫⁻ x in U₁, ENNReal.ofReal (w x) * Φ x := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_congr_fun hU₁_open.measurableSet fun x hx => ?_
    have htrunc : truncBdist D x = bdist D x :=
      min_eq_left (hx.2.le.trans ht₁_le_half)
    have hxV₀ : x ∈ V₀ := ⟨hx.1, hx.2.trans ht₁_lt_t₀⟩
    have hK_eq : K x = c⁻¹ * w x := by
      dsimp only [K, w]
      rw [htrunc]
      field_simp [hc.ne']
    rw [hK_eq, ENNReal.ofReal_mul (inv_nonneg.mpr hc.le), mul_assoc]
  have hQ_nn : 0 ≤ Qform D a := Qform_nonneg D a
  have hU₁_bound : (∫⁻ x in U₁, ENNReal.ofReal (K x) * Φ x) ≤
      ENNReal.ofReal ((C₉ * max 1 O / c) * Qform D a) := by
    have hmax_le : max 1 (essOsc D lam) ≤ max 1 O := max_le_max le_rfl hosc
    calc (∫⁻ x in U₁, ENNReal.ofReal (K x) * Φ x)
        = ENNReal.ofReal c⁻¹ * ∫⁻ x in U₁, ENNReal.ofReal (w x) * Φ x := hU₁_eq
      _ ≤ ENNReal.ofReal c⁻¹ * ENNReal.ofReal (C₉ * max 1 (essOsc D lam) * Qform D a) :=
          mul_le_mul_of_nonneg_left hcor zero_le
      _ = ENNReal.ofReal (c⁻¹ * (C₉ * max 1 (essOsc D lam) * Qform D a)) :=
          (ENNReal.ofReal_mul (inv_nonneg.mpr hc.le)).symm
      _ ≤ ENNReal.ofReal ((C₉ * max 1 O / c) * Qform D a) := by
          apply ENNReal.ofReal_le_ofReal
          have hmul : C₉ * max 1 (essOsc D lam) * Qform D a ≤ C₉ * max 1 O * Qform D a :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax_le hC₉_pos.le) hQ_nn
          calc c⁻¹ * (C₉ * max 1 (essOsc D lam) * Qform D a)
              ≤ c⁻¹ * (C₉ * max 1 O * Qform D a) :=
                mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc.le)
            _ = (C₉ * max 1 O / c) * Qform D a := by ring
  -- Part 2: Interior `{x ∈ D : t₁ ≤ bdist D x}` via `coercive_of_diam_le`
  have hU₂_meas : MeasurableSet U₂ :=
    hpc.isOpen.measurableSet.inter (measurableSet_le measurable_const (continuous_bdist D).measurable)
  have hK_le_U₂ : ∀ x ∈ U₂, K x ≤ t₁ ^ (-2 * s) := by
    intro x hx
    have ht₁_le_tr : t₁ ≤ truncBdist D x := le_min hx.2 ht₁_le_half
    have htr_pos : 0 < truncBdist D x := ht₁_pos.trans_le ht₁_le_tr
    have htr_le_one : truncBdist D x ≤ 1 := (truncBdist_le_half D x).trans (by norm_num)
    have hrpow_s : truncBdist D x ^ (-2 * s) ≤ t₁ ^ (-2 * s) := by
      have hp : t₁ ^ (2 * s) ≤ truncBdist D x ^ (2 * s) :=
        Real.rpow_le_rpow ht₁_pos.le ht₁_le_tr (by linarith [hs.1])
      calc truncBdist D x ^ (-2 * s)
          = (truncBdist D x ^ (2 * s))⁻¹ := by rw [neg_mul, Real.rpow_neg htr_pos.le]
        _ ≤ (t₁ ^ (2 * s))⁻¹ := inv_anti₀ (Real.rpow_pos_of_pos ht₁_pos (2 * s)) hp
        _ = t₁ ^ (-2 * s) := by rw [neg_mul, Real.rpow_neg ht₁_pos.le]
    have hell_le : ell (truncBdist D x) ^ (-2 * b) ≤ 1 := by
      calc ell (truncBdist D x) ^ (-2 * b)
          ≤ ell (truncBdist D x) ^ (0 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_ell htr_pos htr_le_one) (by linarith)
        _ = 1 := Real.rpow_zero _
    have hell_nn : 0 ≤ ell (truncBdist D x) ^ (-2 * b) :=
      Real.rpow_nonneg (zero_lt_one.trans_le (one_le_ell htr_pos htr_le_one)).le _
    calc K x
        = truncBdist D x ^ (-2 * s) * ell (truncBdist D x) ^ (-2 * b) := rfl
      _ ≤ t₁ ^ (-2 * s) * 1 :=
          mul_le_mul hrpow_s hell_le hell_nn (Real.rpow_pos_of_pos ht₁_pos _).le
      _ = t₁ ^ (-2 * s) := mul_one _
  have hΦ_univ : (∫⁻ x : Cn n, Φ x) = ENNReal.ofReal (‖a‖ ^ 2) := by
    dsimp only [Φ]
    rw [lintegral_finsetSum' _ fun I _ =>
      (Lp.aestronglyMeasurable (a.ofLp I)).enorm.pow_const 2]
    exact (L2Form.ofReal_norm_sq_eq_sum_lintegral a).symm
  have hU₂_bound : (∫⁻ x in U₂, ENNReal.ofReal (K x) * Φ x) ≤
      ENNReal.ofReal ((t₁ ^ (-2 * s) * C_coer) * Qform D a) := by
    have hstep1 : (∫⁻ x in U₂, ENNReal.ofReal (K x) * Φ x) ≤
        ∫⁻ x in U₂, ENNReal.ofReal (t₁ ^ (-2 * s)) * Φ x :=
      setLIntegral_mono' hU₂_meas fun x hx =>
        mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hK_le_U₂ x hx)) zero_le
    calc (∫⁻ x in U₂, ENNReal.ofReal (K x) * Φ x)
        ≤ ∫⁻ x in U₂, ENNReal.ofReal (t₁ ^ (-2 * s)) * Φ x := hstep1
      _ = ENNReal.ofReal (t₁ ^ (-2 * s)) * ∫⁻ x in U₂, Φ x :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal (t₁ ^ (-2 * s)) * ∫⁻ x : Cn n, Φ x :=
          mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral U₂ Φ) zero_le
      _ = ENNReal.ofReal (t₁ ^ (-2 * s)) * ENNReal.ofReal (‖a‖ ^ 2) := by rw [hΦ_univ]
      _ ≤ ENNReal.ofReal (t₁ ^ (-2 * s)) * ENNReal.ofReal (C_coer * Qform D a) := by
          gcongr
          exact hCcoer D hbdd hpc hdiam q' hq'n a ha
      _ = ENNReal.ofReal ((t₁ ^ (-2 * s) * C_coer) * Qform D a) := by
          rw [← ENNReal.ofReal_mul (Real.rpow_pos_of_pos ht₁_pos _).le, mul_assoc]
  -- Combine `U₁` and `U₂`
  have h1_nn : 0 ≤ (C₉ * max 1 O / c) * Qform D a := by
    have : (0 : ℝ) ≤ max 1 O := zero_le_one.trans (le_max_left 1 O)
    positivity
  have h2_nn : 0 ≤ (t₁ ^ (-2 * s) * C_coer) * Qform D a := by
    have : 0 < t₁ ^ (-2 * s) := Real.rpow_pos_of_pos ht₁_pos _
    positivity
  calc (∫⁻ x in D, ENNReal.ofReal (K x) * Φ x)
      = ∫⁻ x in U₁ ∪ U₂, ENNReal.ofReal (K x) * Φ x := by rw [hD_union]
    _ ≤ (∫⁻ x in U₁, ENNReal.ofReal (K x) * Φ x) +
          (∫⁻ x in U₂, ENNReal.ofReal (K x) * Φ x) := lintegral_union_le _ U₁ U₂
    _ ≤ ENNReal.ofReal ((C₉ * max 1 O / c) * Qform D a) +
          ENNReal.ofReal ((t₁ ^ (-2 * s) * C_coer) * Qform D a) :=
        add_le_add hU₁_bound hU₂_bound
    _ = ENNReal.ofReal (C₁ * Qform D a) := by
        rw [← ENNReal.ofReal_add h1_nn h2_nn]
        dsimp [C₁]
        ring_nf

/-! ### Helper 3: Classical `ϑ`, Weitzenböck identity, and Gaffney identity on test forms -/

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

private lemma star_wedgeSign {n : ℕ} (J : Finset (Fin n)) (j : Fin n) :
    star (wedgeSign J j) = wedgeSign J j := by
  simp [wedgeSign]

private lemma wedgeSign_mul_self {n : ℕ} (J : Finset (Fin n)) (j : Fin n) :
    wedgeSign J j * wedgeSign J j = 1 := by
  unfold wedgeSign
  rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

private lemma wedgeSign_insert_self {n : ℕ} (K : Finset (Fin n)) (j : Fin n) :
    wedgeSign (insert j K) j = wedgeSign K j := by
  unfold wedgeSign
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hij⟩ => ⟨h.resolve_left hij.ne, hij⟩, fun ⟨hiK, hij⟩ => ⟨Or.inr hiK, hij⟩⟩

private lemma wedgeSign_erase_self {n : ℕ} (J : Finset (Fin n)) (j : Fin n) :
    wedgeSign (J.erase j) j = wedgeSign J j := by
  unfold wedgeSign
  congr 2
  ext i
  simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hiJ⟩, hij⟩ => ⟨hiJ, hij⟩, fun ⟨hiJ, hij⟩ => ⟨⟨hij.ne, hiJ⟩, hij⟩⟩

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

private lemma dbarPartial_neg {n : ℕ} {φ : Cn n → ℂ}
    (hφ : ContDiff ℝ 1 φ) (j : Fin n) (x : Cn n) :
    dbarPartial j (fun y => -φ y) x = -dbarPartial j φ x := by
  simpa using dbarPartial_const_mul (-1 : ℂ) hφ j x

private lemma dPartial_neg {n : ℕ} {φ : Cn n → ℂ}
    (hφ : ContDiff ℝ 1 φ) (j : Fin n) (x : Cn n) :
    dPartial j (fun y => -φ y) x = -dPartial j φ x := by
  simpa using dPartial_const_mul (-1 : ℂ) hφ j x

private lemma dbarPartial_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Cn n → ℂ}
    (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) (j : Fin n) (x : Cn n) :
    dbarPartial j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, dbarPartial j (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hsum_cd : ContDiff ℝ 1 (fun y => ∑ i ∈ s, f i y) :=
        ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun y => ∑ i ∈ insert a s, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
        ext y; simp [Finset.sum_insert ha]
      rw [heq, dbarPartial_add (hf a (Finset.mem_insert_self a s)) hsum_cd j x,
        Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma dPartial_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) {f : ι → Cn n → ℂ}
    (hf : ∀ i ∈ s, ContDiff ℝ 1 (f i)) (j : Fin n) (x : Cn n) :
    dPartial j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, dPartial j (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have hsum_cd : ContDiff ℝ 1 (fun y => ∑ i ∈ s, f i y) :=
        ContDiff.sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun y => ∑ i ∈ insert a s, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
        ext y; simp [Finset.sum_insert ha]
      rw [heq, dPartial_add (hf a (Finset.mem_insert_self a s)) hsum_cd j x,
        Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

/-- Pointwise formal adjoint `ϑ` of `∂̄` on smooth `(0, q + 1)`-forms:
`(ϑv)_K(x) = -∑_{j ∉ K} ε(K, j) (∂ v_{insert j K} / ∂z_j)(x)`. -/
private noncomputable def classicalDbarStarCoeff {n q : ℕ}
    (v : MultiIdx n (q + 1) → Cn n → ℂ) (K : MultiIdx n q) (x : Cn n) : ℂ :=
  -∑ j : Fin n,
    if hj : j ∈ K.1 then 0
    else wedgeSign K.1 j *
      dPartial j (v ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩) x

private lemma isTestFn_classicalDbarStarCoeff {n q : ℕ} {D : Set (Cn n)}
    {v : MultiIdx n (q + 1) → Cn n → ℂ} (hv : ∀ J, IsTestFn D (v J)) (K : MultiIdx n q) :
    IsTestFn D (classicalDbarStarCoeff v K) := by
  let term : Fin n → Cn n → ℂ := fun j x =>
    if hj : j ∈ K.1 then 0
    else wedgeSign K.1 j *
      dPartial j (v ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩) x
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin n)), IsTestFn D (term j) := by
    intro j _
    by_cases hj : j ∈ K.1
    · have heq : term j = 0 := by ext x; simp [term, hj]
      rw [heq]; exact isTestFn_zero D
    · have heq : term j = wedgeSign K.1 j •
          dPartial j (v ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩) := by
        ext x; simp [term, hj]
      rw [heq]
      exact ((hv _).dPartial j).smul (wedgeSign K.1 j)
  have heq : classicalDbarStarCoeff v K = (-1 : ℂ) • fun x => ∑ j ∈ Finset.univ, term j x := by
    ext x; simp [classicalDbarStarCoeff, term]
  rw [heq]
  exact (IsTestFn.finset_sum Finset.univ hterm).smul (-1 : ℂ)

private lemma sum_attach_eq_sum_dite {α β : Type*} [Fintype α] [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) (g : {a // a ∈ s} → β) :
    (∑ a ∈ s.attach, g a) = ∑ a : α, if ha : a ∈ s then g ⟨a, ha⟩ else 0 := by
  have hfilt : (∑ a : α, if ha : a ∈ s then g ⟨a, ha⟩ else 0) =
      ∑ a ∈ Finset.univ.filter (· ∈ s), if ha : a ∈ s then g ⟨a, ha⟩ else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun a _ hnot => ?_
    have ha : a ∉ s := fun hm => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ a, hm⟩)
    simp [ha]
  rw [hfilt]
  refine Finset.sum_bij (fun a _ => a.1)
    (fun a _ => Finset.mem_filter.mpr ⟨Finset.mem_univ a.1, a.2⟩)
    (fun a₁ _ a₂ _ h => Subtype.ext h)
    (fun b hb => ⟨⟨b, (Finset.mem_filter.mp hb).2⟩, Finset.mem_attach _ _, rfl⟩)
    (fun a _ => by simp [a.2])

private lemma integrable_star_l2Fn_mul_isTestFn {n : ℕ} {D : Set (Cn n)} (f : L2Fn n)
    {ψ : Cn n → ℂ} (hψ : IsTestFn D ψ) :
    Integrable (fun x : Cn n => star ((f : Cn n → ℂ) x) * ψ x) volume := by
  have hi := (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp
    (integrable_l2Fn_mul_compactSupport f (isTestFn_star_comp hψ).1.continuous
      (isTestFn_star_comp hψ).2.1)
  simpa [Function.comp_def, Complex.star_def] using hi

/-- Integration by parts pairing `⟪f', v⟫_ℂ = ⟪u', ϑv⟫_ℂ` for any weak `IsDbar D u' f'` and
any smooth compactly supported `(0, q + 1)`-form `v` in `D`. -/
private lemma inner_isDbar_testForm {n q : ℕ} {D : Set (Cn n)}
    {u' : L2Form n q} {f' : L2Form n (q + 1)} (hf' : IsDbar D u' f')
    (v : MultiIdx n (q + 1) → Cn n → ℂ) (hv : ∀ J, IsTestFn D (v J)) :
    ⟪f', testFormToL2 v hv⟫_ℂ =
      ⟪u', testFormToL2 (classicalDbarStarCoeff v) (isTestFn_classicalDbarStarCoeff hv)⟫_ℂ := by
  let P := {p : MultiIdx n q × Fin n // p.2 ∉ p.1.1}
  let S := {s : MultiIdx n (q + 1) × Fin n // s.2 ∈ s.1.1}
  let e : P ≃ S :=
    { toFun := fun ⟨⟨K, j⟩, hj⟩ =>
        ⟨(⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩, j),
          Finset.mem_insert_self j K.1⟩
      invFun := fun ⟨⟨J, j⟩, hj⟩ =>
        ⟨(J.erase j hj, j), Finset.notMem_erase j J.1⟩
      left_inv := by
        rintro ⟨⟨⟨K, hK⟩, j⟩, hj⟩
        ext <;> simp [MultiIdx.erase, Finset.erase_insert hj]
      right_inv := by
        rintro ⟨⟨⟨J, hJ⟩, j⟩, hj⟩
        ext <;> simp [MultiIdx.erase, Finset.insert_erase hj] }
  have hlhs_each : ∀ J : MultiIdx n (q + 1),
      ⟪f'.ofLp J, (testFormToL2 v hv).ofLp J⟫_ℂ =
        -∑ j ∈ J.1.attach, wedgeSign J.1 j.1 *
          ∫ x : Cn n, star (((u'.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x) *
            dPartial j.1 (v J) x := by
    intro J
    rw [testFormToL2_ofLp, L2.inner_def]
    have hcongr : (∫ x : Cn n, ⟪((f'.ofLp J : L2Fn n) : Cn n → ℂ) x,
          (testFnToL2 (hv J).1.continuous (hv J).2.1 : Cn n → ℂ) x⟫_ℂ) =
        (starRingEnd ℂ) (∫ x : Cn n, ((f'.ofLp J : L2Fn n) : Cn n → ℂ) x * star (v J x)) := by
      rw [← integral_conj]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 (hv J).1.continuous (hv J).2.1] with x hx
      rw [hx]
      simp [RCLike.inner_apply, mul_comm]
    rw [hcongr, hf'.2 J (fun x => star (v J x)) (isTestFn_star_comp (hv J)),
      map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hw : (starRingEnd ℂ) (wedgeSign J.1 j.1) = wedgeSign J.1 j.1 :=
      star_wedgeSign J.1 j.1
    rw [map_mul, hw, ← integral_conj]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    have hd : dbarPartial j.1 (fun y => star (v J y)) x = star (dPartial j.1 (v J) x) :=
      (star_dPartial j.1 (v J) x).symm
    rw [hd]
    simp
  let termS : S → ℂ := fun s =>
    wedgeSign s.1.1.1 s.1.2 *
      ∫ x : Cn n, star (((u'.ofLp (s.1.1.erase s.1.2 s.2) : L2Fn n) : Cn n → ℂ) x) *
        dPartial s.1.2 (v s.1.1) x
  let termP : MultiIdx n q → Fin n → ℂ := fun K j =>
    if hj : j ∈ K.1 then 0
    else wedgeSign K.1 j *
      ∫ x : Cn n, star (((u'.ofLp K : L2Fn n) : Cn n → ℂ) x) *
        dPartial j (v ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩) x
  have hsum_S : (∑ J : MultiIdx n (q + 1), ∑ j ∈ J.1.attach,
      wedgeSign J.1 j.1 *
        ∫ x : Cn n, star (((u'.ofLp (J.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x) *
          dPartial j.1 (v J) x) = ∑ s : S, termS s := by
    have h1 : (∑ s : S, termS s) =
        ∑ p : MultiIdx n (q + 1) × Fin n,
          if hp : p.2 ∈ p.1.1 then termS ⟨p, hp⟩ else 0 := by
      have hsplit := (Fintype.sum_subtype_add_sum_subtype
        (fun p : MultiIdx n (q + 1) × Fin n => p.2 ∈ p.1.1)
        (fun p => if hp : p.2 ∈ p.1.1 then termS ⟨p, hp⟩ else 0)).symm
      have hnot : (∑ p : {p : MultiIdx n (q + 1) × Fin n // ¬ p.2 ∈ p.1.1},
          (if hp : p.1.2 ∈ p.1.1.1 then termS ⟨p.1, hp⟩ else 0)) = 0 :=
        Finset.sum_eq_zero fun p _ => by simp [p.2]
      have hin : (∑ p : S, (if hp : p.1.2 ∈ p.1.1.1 then termS ⟨p.1, hp⟩ else 0)) =
          ∑ p : S, termS p :=
        Finset.sum_congr rfl fun p _ => by simp [p.2]
      rw [hsplit, hnot, add_zero, hin]
    rw [h1, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl fun J _ => sum_attach_eq_sum_dite J.1 _
  have hsum_PS : (∑ p : P, termP p.1.1 p.1.2) = ∑ s : S, termS s := by
    rw [← e.sum_comp termS]
    refine Finset.sum_congr rfl fun ⟨⟨K, j⟩, hj⟩ _ => ?_
    have hj' : j ∉ K.1 := hj
    have herase :
        MultiIdx.erase (⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj', K.2]⟩ :
          MultiIdx n (q + 1)) j (Finset.mem_insert_self j K.1) = K :=
      Subtype.ext (Finset.erase_insert hj')
    have he : e ⟨(K, j), hj⟩ =
        ⟨(⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj', K.2]⟩, j),
          Finset.mem_insert_self j K.1⟩ := rfl
    dsimp only [Function.comp_apply]
    rw [he]
    dsimp only [termP, termS]
    simp only [hj', ↓reduceDIte]
    rw [herase, wedgeSign_insert_self]
  have hsum_P : (∑ K : MultiIdx n q, ∑ j : Fin n, termP K j) = ∑ p : P, termP p.1.1 p.1.2 := by
    have hsplit := (Fintype.sum_subtype_add_sum_subtype
      (fun p : MultiIdx n q × Fin n => p.2 ∈ p.1.1)
      (fun p => termP p.1 p.2)).symm
    have hin : (∑ p : {p : MultiIdx n q × Fin n // p.2 ∈ p.1.1}, termP p.1.1 p.1.2) = 0 :=
      Finset.sum_eq_zero fun p _ => by simp [termP, p.2]
    have hprod : (∑ p : MultiIdx n q × Fin n, termP p.1 p.2) =
        ∑ K : MultiIdx n q, ∑ j : Fin n, termP K j :=
      Fintype.sum_prod_type _
    rw [← hprod, hsplit, hin, zero_add]
  have hrhs_each : ∀ K : MultiIdx n q,
      ⟪u'.ofLp K,
          (testFormToL2 (classicalDbarStarCoeff v)
            (isTestFn_classicalDbarStarCoeff hv)).ofLp K⟫_ℂ =
        -∑ j : Fin n, termP K j := by
    intro K
    let hK := isTestFn_classicalDbarStarCoeff hv K
    rw [testFormToL2_ofLp, L2.inner_def]
    have hcongr : (∫ x : Cn n, ⟪((u'.ofLp K : L2Fn n) : Cn n → ℂ) x,
          (testFnToL2 hK.1.continuous hK.2.1 : Cn n → ℂ) x⟫_ℂ) =
        ∫ x : Cn n, star (((u'.ofLp K : L2Fn n) : Cn n → ℂ) x) *
          classicalDbarStarCoeff v K x := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 hK.1.continuous hK.2.1] with x hx
      rw [hx]
      simp [RCLike.inner_apply, mul_comm]
    rw [hcongr]
    let summand : Fin n → Cn n → ℂ := fun j x =>
      if hj : j ∈ K.1 then 0
      else wedgeSign K.1 j *
        (star (((u'.ofLp K : L2Fn n) : Cn n → ℂ) x) *
          dPartial j (v ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩) x)
    have hexpand : (fun x : Cn n => star (((u'.ofLp K : L2Fn n) : Cn n → ℂ) x) *
          classicalDbarStarCoeff v K x) =
        fun x : Cn n => -∑ j ∈ (Finset.univ : Finset (Fin n)), summand j x := by
      ext x
      unfold classicalDbarStarCoeff
      rw [mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ K.1
      · simp [summand, hj]
      · simp only [summand, hj, ↓reduceDIte]
        ring
    have hint : ∀ j ∈ (Finset.univ : Finset (Fin n)), Integrable (summand j) volume := by
      intro j _
      by_cases hj : j ∈ K.1
      · have h0 : summand j = 0 := by ext x; simp [summand, hj]
        rw [h0]; exact integrable_zero _ _ _
      · have heq : summand j = fun x => wedgeSign K.1 j *
            (star (((u'.ofLp K : L2Fn n) : Cn n → ℂ) x) *
              dPartial j (v ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩) x) := by
          ext x; simp [summand, hj]
        rw [heq]
        exact (integrable_star_l2Fn_mul_isTestFn (u'.ofLp K) ((hv _).dPartial j)).const_mul _
    rw [hexpand, integral_neg, integral_finsetSum Finset.univ hint]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ K.1
    · simp [summand, termP, hj]
    · simp only [summand, termP, hj, ↓reduceDIte, integral_const_mul]
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp_rw [hlhs_each, hrhs_each, Finset.sum_neg_distrib]
  rw [hsum_S, ← hsum_PS, ← hsum_P]

private lemma isDbarStar_testForm {n q : ℕ} {D : Set (Cn n)}
    (v : MultiIdx n (q + 1) → Cn n → ℂ) (hv : ∀ J, IsTestFn D (v J)) :
    IsDbarStar D (testFormToL2 v hv)
      (testFormToL2 (classicalDbarStarCoeff v) (isTestFn_classicalDbarStarCoeff hv)) :=
  ⟨supportedIn_testFormToL2 _ _, fun _ _ _ hwf => inner_isDbar_testForm hwf v hv⟩

/-- Pointwise Weitzenböck identity `(∂̄ϑ + ϑ∂̄) w = -∑_k ∂_k ∂̄_k w` on smooth test `(0, q + 1)`-forms. -/
private lemma weitzenbock_testForm {n q : ℕ} {D : Set (Cn n)}
    (w : MultiIdx n (q + 1) → Cn n → ℂ) (hw : ∀ I, IsTestFn D (w I))
    (I : MultiIdx n (q + 1)) (x : Cn n) :
    classicalDbarCoeff (classicalDbarStarCoeff w) I x +
        classicalDbarStarCoeff (classicalDbarCoeff w) I x =
      -∑ k : Fin n, dPartial k (dbarPartial k (w I)) x := by
  let wExt : Finset (Fin n) → Cn n → ℂ := fun S y =>
    if hS : S.card = q + 1 then w ⟨S, hS⟩ y else 0
  have hwExt : ∀ S : Finset (Fin n), IsTestFn D (wExt S) := by
    intro S
    by_cases hS : S.card = q + 1
    · have heq : wExt S = w ⟨S, hS⟩ := by ext y; simp [wExt, hS]
      rw [heq]; exact hw ⟨S, hS⟩
    · have heq : wExt S = 0 := by ext y; simp [wExt, hS]
      rw [heq]; exact isTestFn_zero D
  have hwExt_eq : ∀ J : MultiIdx n (q + 1), w J = wExt J.1 := by
    intro J; ext y; simp [wExt, J.2]
  let off₁ : Fin n → Fin n → ℂ := fun j k =>
    if j ∈ I.1 ∧ k ∉ I.1 then
      -(wedgeSign I.1 j * wedgeSign (I.1.erase j) k *
        dbarPartial j (dPartial k (wExt (insert k (I.1.erase j)))) x)
    else 0
  let off₂ : Fin n → Fin n → ℂ := fun k j =>
    if j ∈ I.1 ∧ k ∉ I.1 then
      -(wedgeSign I.1 k * wedgeSign (insert k I.1) j *
        dPartial k (dbarPartial j (wExt ((insert k I.1).erase j))) x)
    else 0
  -- Expand `classicalDbarCoeff (classicalDbarStarCoeff w) I x`
  have hterm1 : classicalDbarCoeff (classicalDbarStarCoeff w) I x =
      (∑ j : Fin n, if j ∈ I.1 then -dPartial j (dbarPartial j (w I)) x else 0) +
        ∑ j : Fin n, ∑ k : Fin n, off₁ j k := by
    unfold classicalDbarCoeff
    rw [sum_attach_eq_sum_dite I.1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ I.1
    · simp only [hj, ↓reduceDIte, ↓reduceIte]
      let K : MultiIdx n q := I.erase j hj
      let fk : Fin n → Cn n → ℂ := fun k y =>
        if k ∈ I.1.erase j then 0
        else wedgeSign (I.1.erase j) k * dPartial k (wExt (insert k (I.1.erase j))) y
      have hK_eq : classicalDbarStarCoeff w K = fun y => -∑ k ∈ Finset.univ, fk k y := by
        ext y
        unfold classicalDbarStarCoeff
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ K.1
        · have hk' : k ∈ I.1.erase j := hk
          simp only [fk, hk, hk', ↓reduceDIte, ↓reduceIte]
        · have hk' : k ∉ I.1.erase j := hk
          simp only [fk, hk, hk', ↓reduceDIte, ↓reduceIte]
          congr 2
          exact hwExt_eq ⟨insert k K.1, by rw [Finset.card_insert_of_notMem hk, K.2]⟩
      have hfk_c1 : ∀ k ∈ (Finset.univ : Finset (Fin n)), ContDiff ℝ 1 (fk k) := by
        intro k _
        by_cases hk : k ∈ I.1.erase j
        · have h0 : fk k = 0 := by ext y; simp only [fk, hk, ↓reduceIte, Pi.zero_apply]
          rw [h0]; exact contDiff_const
        · have heq : fk k = fun y => wedgeSign (I.1.erase j) k *
              dPartial k (wExt (insert k (I.1.erase j))) y := by
            ext y; simp only [fk, hk, ↓reduceIte]
          rw [heq]
          exact contDiff_const.mul (((hwExt _).dPartial k).1.of_le (by simp))
      have hsum_c1 : ContDiff ℝ 1 (fun y => ∑ k ∈ Finset.univ, fk k y) :=
        ContDiff.sum hfk_c1
      rw [show I.erase j hj = K from rfl, hK_eq, dbarPartial_neg hsum_c1 j x,
        dbarPartial_finset_sum Finset.univ hfk_c1 j x, mul_neg, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      have hdiag_sum : (-dPartial j (dbarPartial j (w I)) x) =
          ∑ k : Fin n, if k = j then -dPartial j (dbarPartial j (w I)) x else 0 := by
        simp
      rw [hdiag_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkj : k = j
      · subst hkj
        have hnot : k ∉ I.1.erase k := Finset.notMem_erase k I.1
        have heq_fk : fk k = fun y => wedgeSign (I.1.erase k) k *
            dPartial k (wExt (insert k (I.1.erase k))) y := by
          ext y; simp only [fk, hnot, ↓reduceIte]
        have hc1_dp : ContDiff ℝ 1 (dPartial k (wExt (insert k (I.1.erase k)))) :=
          ((hwExt _).dPartial k).1.of_le (by simp)
        rw [heq_fk, dbarPartial_const_mul _ hc1_dp k x, Finset.insert_erase hj,
          ← hwExt_eq I, wedgeSign_erase_self, ← mul_assoc, wedgeSign_mul_self, one_mul,
          ← dPartial_dbarPartial_comm ((hw I).1.of_le (by simp)) k k x]
        simp [off₁, hj]
      · by_cases hkI : k ∈ I.1
        · have hmem : k ∈ I.1.erase j := Finset.mem_erase.mpr ⟨hkj, hkI⟩
          have h0 : fk k = 0 := by ext y; simp only [fk, hmem, ↓reduceIte, Pi.zero_apply]
          have hd0 : dbarPartial j (0 : Cn n → ℂ) x = 0 := by simp [dbarPartial]
          rw [h0, hd0]
          simp [off₁, hkj, hkI]
        · have hnot : k ∉ I.1.erase j := fun hm => hkI (Finset.mem_of_mem_erase hm)
          have heq_fk : fk k = fun y => wedgeSign (I.1.erase j) k *
              dPartial k (wExt (insert k (I.1.erase j))) y := by
            ext y; simp only [fk, hnot, ↓reduceIte]
          have hc1_dp : ContDiff ℝ 1 (dPartial k (wExt (insert k (I.1.erase j)))) :=
            ((hwExt _).dPartial k).1.of_le (by simp)
          rw [heq_fk, dbarPartial_const_mul _ hc1_dp j x, ← mul_assoc]
          simp [off₁, hkj, hj, hkI]
    · have hoff0 : (∑ k : Fin n, off₁ j k) = 0 :=
        Finset.sum_eq_zero fun k _ => by simp [off₁, hj]
      simp [hj, hoff0]
  -- Expand `classicalDbarStarCoeff (classicalDbarCoeff w) I x`
  have hterm2 : classicalDbarStarCoeff (classicalDbarCoeff w) I x =
      (∑ k : Fin n, if k ∉ I.1 then -dPartial k (dbarPartial k (w I)) x else 0) +
        ∑ k : Fin n, ∑ j : Fin n, off₂ k j := by
    unfold classicalDbarStarCoeff
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ I.1
    · have hoff0 : (∑ j : Fin n, off₂ k j) = 0 :=
        Finset.sum_eq_zero fun j _ => by simp [off₂, hk]
      simp [hk, hoff0]
    · simp only [hk, ↓reduceDIte, not_false_eq_true, ↓reduceIte]
      let J : MultiIdx n (q + 1 + 1) :=
        ⟨insert k I.1, by rw [Finset.card_insert_of_notMem hk, I.2]⟩
      let gj : Fin n → Cn n → ℂ := fun j y =>
        if j ∈ insert k I.1 then
          wedgeSign (insert k I.1) j * dbarPartial j (wExt ((insert k I.1).erase j)) y
        else 0
      have hJ_eq : classicalDbarCoeff w J = fun y => ∑ j ∈ Finset.univ, gj j y := by
        ext y
        unfold classicalDbarCoeff
        rw [sum_attach_eq_sum_dite J.1]
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : j ∈ J.1
        · have hj' : j ∈ insert k I.1 := hj
          simp only [gj, hj, hj', ↓reduceDIte, ↓reduceIte]
          congr 2
          exact hwExt_eq (J.erase j hj)
        · have hj' : j ∉ insert k I.1 := hj
          simp only [gj, hj, hj', ↓reduceDIte, ↓reduceIte]
      have hgj_c1 : ∀ j ∈ (Finset.univ : Finset (Fin n)), ContDiff ℝ 1 (gj j) := by
        intro j _
        by_cases hj : j ∈ insert k I.1
        · have heq : gj j = fun y => wedgeSign (insert k I.1) j *
              dbarPartial j (wExt ((insert k I.1).erase j)) y := by
            ext y; simp only [gj, hj, ↓reduceIte]
          rw [heq]
          exact contDiff_const.mul (((hwExt _).dbarPartial j).1.of_le (by simp))
        · have h0 : gj j = 0 := by ext y; simp only [gj, hj, ↓reduceIte, Pi.zero_apply]
          rw [h0]; exact contDiff_const
      rw [show (⟨insert k I.1, by rw [Finset.card_insert_of_notMem hk, I.2]⟩ :
            MultiIdx n (q + 1 + 1)) = J from rfl,
        hJ_eq, dPartial_finset_sum Finset.univ hgj_c1 k x, Finset.mul_sum,
        ← Finset.sum_neg_distrib]
      have hdiag_sum : (-dPartial k (dbarPartial k (w I)) x) =
          ∑ j : Fin n, if j = k then -dPartial k (dbarPartial k (w I)) x else 0 := by
        simp
      rw [hdiag_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hjk : j = k
      · subst hjk
        have hmem : j ∈ insert j I.1 := Finset.mem_insert_self j I.1
        have heq_gj : gj j = fun y => wedgeSign (insert j I.1) j *
            dbarPartial j (wExt ((insert j I.1).erase j)) y := by
          ext y; simp only [gj, hmem, ↓reduceIte]
        have hc1_db : ContDiff ℝ 1 (dbarPartial j (wExt ((insert j I.1).erase j))) :=
          ((hwExt _).dbarPartial j).1.of_le (by simp)
        rw [heq_gj, dPartial_const_mul _ hc1_db j x, Finset.erase_insert hk,
          ← hwExt_eq I, wedgeSign_insert_self, ← mul_assoc, wedgeSign_mul_self, one_mul]
        simp [off₂, hk]
      · by_cases hjI : j ∈ I.1
        · have hmem : j ∈ insert k I.1 := Finset.mem_insert_of_mem hjI
          have heq_gj : gj j = fun y => wedgeSign (insert k I.1) j *
              dbarPartial j (wExt ((insert k I.1).erase j)) y := by
            ext y; simp only [gj, hmem, ↓reduceIte]
          have hc1_db : ContDiff ℝ 1 (dbarPartial j (wExt ((insert k I.1).erase j))) :=
            ((hwExt _).dbarPartial j).1.of_le (by simp)
          rw [heq_gj, dPartial_const_mul _ hc1_db k x, ← mul_assoc]
          simp [off₂, hjk, hjI, hk]
        · have hnot : j ∉ insert k I.1 := by simp [hjk, hjI]
          have h0 : gj j = 0 := by ext y; simp only [gj, hnot, ↓reduceIte, Pi.zero_apply]
          have hd0 : dPartial k (0 : Cn n → ℂ) x = 0 := by simp [dPartial]
          rw [h0, hd0]
          simp [off₂, hjk, hjI]
  -- Cancel off-diagonal terms and combine diagonal sums
  have hoff_cancel : ∀ j k : Fin n, off₁ j k + off₂ k j = 0 := by
    intro j k
    by_cases hjk_cond : j ∈ I.1 ∧ k ∉ I.1
    · rcases hjk_cond with ⟨hj, hk⟩
      have hjk_ne : j ≠ k := fun h => hk (h ▸ hj)
      have hset : insert k (I.1.erase j) = (insert k I.1).erase j := by
        ext m
        simp only [Finset.mem_insert, Finset.mem_erase]
        exact ⟨fun h => h.elim (fun hmk => ⟨hmk ▸ hjk_ne.symm, Or.inl hmk⟩)
            (fun ⟨hmj, hmI⟩ => ⟨hmj, Or.inr hmI⟩),
          fun ⟨hmj, h⟩ => h.elim Or.inl (fun hmI => Or.inr ⟨hmj, hmI⟩)⟩
      let M : Finset (Fin n) := insert k I.1
      have hjM : j ∈ M := Finset.mem_insert_of_mem hj
      have hkM : k ∈ M := Finset.mem_insert_self k I.1
      have hswap : wedgeSign M k * wedgeSign (M.erase k) j +
          wedgeSign M j * wedgeSign (M.erase j) k = 0 := by
        rcases lt_trichotomy j k with hlt | heq | hgt
        · rw [wedgeSign_erase_swap hjM hkM hlt]; ring
        · exact (hjk_ne heq).elim
        · rw [wedgeSign_erase_swap hkM hjM hgt]; ring
      have ha : wedgeSign M k = wedgeSign I.1 k := wedgeSign_insert_self I.1 k
      have hb : wedgeSign (M.erase k) j = wedgeSign I.1 j := by
        dsimp [M]; rw [Finset.erase_insert hk]
      have hd : wedgeSign (M.erase j) k = wedgeSign (I.1.erase j) k := by
        dsimp [M]; rw [← hset, wedgeSign_insert_self]
      rw [ha, hb, hd] at hswap
      have ha2 : wedgeSign I.1 k * wedgeSign I.1 k = 1 := wedgeSign_mul_self I.1 k
      have hd2 : wedgeSign (I.1.erase j) k * wedgeSign (I.1.erase j) k = 1 :=
        wedgeSign_mul_self (I.1.erase j) k
      have hsign : wedgeSign I.1 j * wedgeSign (I.1.erase j) k +
          wedgeSign I.1 k * wedgeSign M j = 0 := by
        linear_combination
          -(wedgeSign I.1 j * wedgeSign (I.1.erase j) k) * ha2 -
          (wedgeSign I.1 k * wedgeSign M j) * hd2 +
          (wedgeSign I.1 k * wedgeSign (I.1.erase j) k) * hswap
      have hcomm : dbarPartial j (dPartial k (wExt ((insert k I.1).erase j))) x =
          dPartial k (dbarPartial j (wExt ((insert k I.1).erase j))) x :=
        (dPartial_dbarPartial_comm ((hwExt _).1.of_le (by simp)) k j x).symm
      dsimp only [off₁, off₂]
      simp only [hj, hk, not_false_eq_true, and_self, ↓reduceIte]
      rw [hset, hcomm]
      linear_combination -(dPartial k (dbarPartial j (wExt ((insert k I.1).erase j))) x) * hsign
    · simp [off₁, off₂, hjk_cond]
  have hoff_sum : (∑ j : Fin n, ∑ k : Fin n, off₁ j k) +
      (∑ k : Fin n, ∑ j : Fin n, off₂ k j) = 0 := by
    rw [Finset.sum_comm (f := fun k j => off₂ k j), ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun k _ => hoff_cancel j k
  have hdiag : (∑ k : Fin n, if k ∈ I.1 then -dPartial k (dbarPartial k (w I)) x else 0) +
      (∑ k : Fin n, if k ∉ I.1 then -dPartial k (dbarPartial k (w I)) x else 0) =
      -∑ k : Fin n, dPartial k (dbarPartial k (w I)) x := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ I.1 <;> simp [hk]
  rw [hterm1, hterm2]
  linear_combination hdiag + hoff_sum

/-- Distributional Weitzenböck pairing: for any `u` with weak `∂̄u = fu` and `∂̄*u = gu` on `D`,
and any smooth test form `w` on `D`,
`⟪fu, ∂̄w⟫_ℂ + ⟪gu, ϑw⟫_ℂ = -∑_I ∫ conj(u_I) (∑_k ∂_k ∂̄_k w_I)`. -/
private lemma inner_dbar_add_dbarStar_testForm {n q : ℕ} {D : Set (Cn n)}
    {u : L2Form n (q + 1)} {fu : L2Form n (q + 1 + 1)} {gu : L2Form n q}
    (hfu : IsDbar D u fu) (hgu : IsDbarStar D u gu)
    (w : MultiIdx n (q + 1) → Cn n → ℂ) (hw : ∀ I, IsTestFn D (w I)) :
    ⟪fu, testFormToL2 (classicalDbarCoeff w) (isTestFn_classicalDbarCoeff hw)⟫_ℂ +
        ⟪gu, testFormToL2 (classicalDbarStarCoeff w) (isTestFn_classicalDbarStarCoeff hw)⟫_ℂ =
      -∑ I : MultiIdx n (q + 1),
        ∫ x : Cn n, star (((u.ofLp I : L2Fn n) : Cn n → ℂ) x) *
          (∑ k : Fin n, dPartial k (dbarPartial k (w I)) x) := by
  let hdw := isTestFn_classicalDbarCoeff hw
  let hsw := isTestFn_classicalDbarStarCoeff hw
  let hsdw := isTestFn_classicalDbarStarCoeff hdw
  let hdsw := isTestFn_classicalDbarCoeff hsw
  have h1 : ⟪fu, testFormToL2 (classicalDbarCoeff w) hdw⟫_ℂ =
      ⟪u, testFormToL2 (classicalDbarStarCoeff (classicalDbarCoeff w)) hsdw⟫_ℂ :=
    inner_isDbar_testForm hfu (classicalDbarCoeff w) hdw
  have h2_conj : ⟪testFormToL2 (classicalDbarCoeff (classicalDbarStarCoeff w)) hdsw, u⟫_ℂ =
      ⟪testFormToL2 (classicalDbarStarCoeff w) hsw, gu⟫_ℂ :=
    hgu.2 (testFormToL2 (classicalDbarStarCoeff w) hsw)
      (testFormToL2 (classicalDbarCoeff (classicalDbarStarCoeff w)) hdsw)
      (supportedIn_testFormToL2 _ _) (isDbar_testForm _ _)
  have h2 : ⟪gu, testFormToL2 (classicalDbarStarCoeff w) hsw⟫_ℂ =
      ⟪u, testFormToL2 (classicalDbarCoeff (classicalDbarStarCoeff w)) hdsw⟫_ℂ := by
    rw [← inner_conj_symm gu, ← h2_conj, inner_conj_symm]
  rw [h1, h2, ← inner_add_right, PiLp.inner_apply, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  change ⟪u.ofLp I,
      (testFormToL2 (classicalDbarStarCoeff (classicalDbarCoeff w)) hsdw).ofLp I +
        (testFormToL2 (classicalDbarCoeff (classicalDbarStarCoeff w)) hdsw).ofLp I⟫_ℂ = _
  rw [L2.inner_def, testFormToL2_ofLp, testFormToL2_ofLp, ← integral_neg]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add (testFnToL2 (hsdw I).1.continuous (hsdw I).2.1)
      (testFnToL2 (hdsw I).1.continuous (hdsw I).2.1),
    coeFn_testFnToL2 (hsdw I).1.continuous (hsdw I).2.1,
    coeFn_testFnToL2 (hdsw I).1.continuous (hdsw I).2.1] with x hadd hx1 hx2
  rw [hadd, Pi.add_apply, hx1, hx2, add_comm (classicalDbarStarCoeff _ I x),
    weitzenbock_testForm w hw I x]
  simp [RCLike.inner_apply, mul_comm]

/-- Polarized Gaffney identity on smooth compactly supported `(0, q + 1)`-forms:
`⟪∂̄w₁, ∂̄w₂⟫_ℂ + ⟪ϑw₁, ϑw₂⟫_ℂ = ∑_I ∑_k ⟪∂̄_k(w₁_I), ∂̄_k(w₂_I)⟫_ℂ`. -/
private lemma gaffney_inner_testForm {n q : ℕ} {D : Set (Cn n)}
    (w₁ w₂ : MultiIdx n (q + 1) → Cn n → ℂ)
    (hw₁ : ∀ I, IsTestFn D (w₁ I)) (hw₂ : ∀ I, IsTestFn D (w₂ I)) :
    ⟪testFormToL2 (classicalDbarCoeff w₁) (isTestFn_classicalDbarCoeff hw₁),
        testFormToL2 (classicalDbarCoeff w₂) (isTestFn_classicalDbarCoeff hw₂)⟫_ℂ +
      ⟪testFormToL2 (classicalDbarStarCoeff w₁) (isTestFn_classicalDbarStarCoeff hw₁),
        testFormToL2 (classicalDbarStarCoeff w₂) (isTestFn_classicalDbarStarCoeff hw₂)⟫_ℂ =
      ∑ I : MultiIdx n (q + 1), ∑ k : Fin n,
        ⟪testFnToL2 ((hw₁ I).dbarPartial k).1.continuous ((hw₁ I).dbarPartial k).2.1,
          testFnToL2 ((hw₂ I).dbarPartial k).1.continuous ((hw₂ I).dbarPartial k).2.1⟫_ℂ := by
  rw [inner_dbar_add_dbarStar_testForm (isDbar_testForm w₁ hw₁) (isDbarStar_testForm w₁ hw₁) w₂ hw₂]
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hcongr : (∫ x : Cn n,
        star ((((testFormToL2 w₁ hw₁).ofLp I : L2Fn n) : Cn n → ℂ) x) *
          (∑ k : Fin n, dPartial k (dbarPartial k (w₂ I)) x)) =
      ∑ k ∈ (Finset.univ : Finset (Fin n)),
        ∫ x : Cn n, dPartial k (dbarPartial k (w₂ I)) x * star (w₁ I x) := by
    have hae : (∫ x : Cn n,
          star ((((testFormToL2 w₁ hw₁).ofLp I : L2Fn n) : Cn n → ℂ) x) *
            (∑ k : Fin n, dPartial k (dbarPartial k (w₂ I)) x)) =
        ∫ x : Cn n, ∑ k ∈ (Finset.univ : Finset (Fin n)),
          dPartial k (dbarPartial k (w₂ I)) x * star (w₁ I x) := by
      rw [testFormToL2_ofLp]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 (hw₁ I).1.continuous (hw₁ I).2.1] with x hx
      rw [hx, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hint : ∀ k ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun x : Cn n => dPartial k (dbarPartial k (w₂ I)) x * star (w₁ I x)) volume := by
      intro k _
      have hd := ((hw₂ I).dbarPartial k).dPartial k
      have hw₁_star := isTestFn_star_comp (hw₁ I)
      exact (hd.1.continuous.mul hw₁_star.1.continuous).integrable_of_hasCompactSupport
        hw₁_star.2.1.mul_left
    rw [hae, integral_finsetSum Finset.univ hint]
  rw [hcongr, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hc1 : ContDiffOn ℝ 1 (dbarPartial k (w₂ I)) univ :=
    (((hw₂ I).dbarPartial k).1.of_le (by simp)).contDiffOn
  rw [integral_dPartial_mul_eq_neg isOpen_univ hc1 ((isTestFn_star_comp (hw₁ I)).mono (subset_univ D)) k,
    neg_neg, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [coeFn_testFnToL2 ((hw₁ I).dbarPartial k).1.continuous
      ((hw₁ I).dbarPartial k).2.1,
    coeFn_testFnToL2 ((hw₂ I).dbarPartial k).1.continuous
      ((hw₂ I).dbarPartial k).2.1] with x hx1 hx2
  rw [hx1, hx2, ← star_dbarPartial]
  simp [RCLike.inner_apply]

/-- Norm Gaffney identity on smooth compactly supported `(0, q + 1)`-forms:
`‖∂̄w‖² + ‖ϑw‖² = ∑_I ∑_k ‖∂̄_k(w_I)‖²`. -/
private lemma gaffney_norm_sq_testForm {n q : ℕ} {D : Set (Cn n)}
    (w : MultiIdx n (q + 1) → Cn n → ℂ) (hw : ∀ I, IsTestFn D (w I)) :
    ‖testFormToL2 (classicalDbarCoeff w) (isTestFn_classicalDbarCoeff hw)‖ ^ 2 +
        ‖testFormToL2 (classicalDbarStarCoeff w) (isTestFn_classicalDbarStarCoeff hw)‖ ^ 2 =
      ∑ I : MultiIdx n (q + 1), ∑ k : Fin n,
        ‖testFnToL2 ((hw I).dbarPartial k).1.continuous ((hw I).dbarPartial k).2.1‖ ^ 2 := by
  have hre := congrArg Complex.re (gaffney_inner_testForm w w hw hw)
  simp only [Complex.add_re, Complex.re_sum] at hre
  have h1 : (⟪testFormToL2 (classicalDbarCoeff w) (isTestFn_classicalDbarCoeff hw),
      testFormToL2 (classicalDbarCoeff w) (isTestFn_classicalDbarCoeff hw)⟫_ℂ).re =
      ‖testFormToL2 (classicalDbarCoeff w) (isTestFn_classicalDbarCoeff hw)‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using
      (norm_sq_eq_re_inner (𝕜 := ℂ)
        (testFormToL2 (classicalDbarCoeff w) (isTestFn_classicalDbarCoeff hw))).symm
  have h2 : (⟪testFormToL2 (classicalDbarStarCoeff w) (isTestFn_classicalDbarStarCoeff hw),
      testFormToL2 (classicalDbarStarCoeff w) (isTestFn_classicalDbarStarCoeff hw)⟫_ℂ).re =
      ‖testFormToL2 (classicalDbarStarCoeff w) (isTestFn_classicalDbarStarCoeff hw)‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using
      (norm_sq_eq_re_inner (𝕜 := ℂ)
        (testFormToL2 (classicalDbarStarCoeff w) (isTestFn_classicalDbarStarCoeff hw))).symm
  have h3 : ∀ (I : MultiIdx n (q + 1)) (k : Fin n),
      (⟪testFnToL2 ((hw I).dbarPartial k).1.continuous ((hw I).dbarPartial k).2.1,
        testFnToL2 ((hw I).dbarPartial k).1.continuous ((hw I).dbarPartial k).2.1⟫_ℂ).re =
      ‖testFnToL2 ((hw I).dbarPartial k).1.continuous ((hw I).dbarPartial k).2.1‖ ^ 2 :=
    fun I k => by
      simpa [RCLike.re_to_complex] using
        (norm_sq_eq_re_inner (𝕜 := ℂ)
          (testFnToL2 ((hw I).dbarPartial k).1.continuous ((hw I).dbarPartial k).2.1)).symm
  rw [h1, h2] at hre
  simp_rw [h3] at hre
  exact hre

/-! ### Helper 4: `H¹_0(D)` Poincaré inequality and Fourier `H¹` identity on test functions -/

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
    cont_fderiv_apply_of_c1 hc1 e₀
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
  have hM_nn : 0 ≤ M := intervalIntegral.integral_nonneg hL_pos.le fun _ _ => norm_nonneg _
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
    cont_fderiv_apply_of_c1 hc1 e₀
  have hpt : ∀ x : Cn n,
      ‖φ x‖ ^ 2 ≤ L * ∫ t in Set.Ioc (0 : ℝ) L, ‖fderiv ℝ φ (x + t • e₀) e₀‖ ^ 2 :=
    poincare_isTestFn_pointwise hbdd hdiam hR hφ e₀ he₀_norm
  -- Integrate over `Cn n` via Tonelli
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
  -- Convert back to `ℝ` norms and relate `fderiv _ e₀` to `dbarPartial k₀ + dPartial k₀`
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

/-- Exact Fourier `H¹` identity on smooth compactly supported functions:
`sobolevNormSqFn 1 0 φ = ‖φ‖² + π⁻² ∑_k ‖∂̄_k φ‖²`. -/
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

/-! ### Helper 5: Dirichlet `H¹_0(D)` + harmonic decomposition on `𝒱_{q+1}(D)` -/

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

private def testFormSubmodule {n : ℕ} (D : Set (Cn n)) (p : ℕ) :
    Submodule ℂ (MultiIdx n p → Cn n → ℂ) where
  carrier := {w | ∀ I, IsTestFn D (w I)}
  zero_mem' := fun _ => isTestFn_zero D
  add_mem' := fun hw₁ hw₂ I => (hw₁ I).add (hw₂ I)
  smul_mem' := fun c _ hw I => (hw I).smul c

private abbrev GradSpace (n p : ℕ) : Type :=
  PiLp 2 (fun _ : MultiIdx n p × Fin n => L2Fn n)

private noncomputable def gradDbarLM {n p : ℕ} (D : Set (Cn n)) :
    testFormSubmodule D p →ₗ[ℂ] GradSpace n p where
  toFun w := WithLp.toLp 2 fun k =>
    testFnToL2 ((w.2 k.1).dbarPartial k.2).1.continuous ((w.2 k.1).dbarPartial k.2).2.1
  map_add' w₁ w₂ := by
    ext k : 1
    rw [Lp.ext_iff]
    have h12 := (w₁ + w₂).2 k.1
    filter_upwards [coeFn_testFnToL2 (h12.dbarPartial k.2).1.continuous
        (h12.dbarPartial k.2).2.1,
      Lp.coeFn_add
        (testFnToL2 ((w₁.2 k.1).dbarPartial k.2).1.continuous
          ((w₁.2 k.1).dbarPartial k.2).2.1)
        (testFnToL2 ((w₂.2 k.1).dbarPartial k.2).1.continuous
          ((w₂.2 k.1).dbarPartial k.2).2.1),
      coeFn_testFnToL2 ((w₁.2 k.1).dbarPartial k.2).1.continuous
        ((w₁.2 k.1).dbarPartial k.2).2.1,
      coeFn_testFnToL2 ((w₂.2 k.1).dbarPartial k.2).1.continuous
        ((w₂.2 k.1).dbarPartial k.2).2.1] with x hx hadd hx1 hx2
    change (testFnToL2 (h12.dbarPartial k.2).1.continuous
        (h12.dbarPartial k.2).2.1 : Cn n → ℂ) x =
      ((testFnToL2 ((w₁.2 k.1).dbarPartial k.2).1.continuous
          ((w₁.2 k.1).dbarPartial k.2).2.1 +
        testFnToL2 ((w₂.2 k.1).dbarPartial k.2).1.continuous
          ((w₂.2 k.1).dbarPartial k.2).2.1 : L2Fn n) : Cn n → ℂ) x
    rw [hx, hadd, Pi.add_apply, hx1, hx2]
    exact dbarPartial_add ((w₁.2 k.1).1.of_le (by simp)) ((w₂.2 k.1).1.of_le (by simp)) k.2 x
  map_smul' c w := by
    ext k : 1
    rw [Lp.ext_iff]
    have hcw := (c • w).2 k.1
    filter_upwards [coeFn_testFnToL2 (hcw.dbarPartial k.2).1.continuous
        (hcw.dbarPartial k.2).2.1,
      Lp.coeFn_smul c
        (testFnToL2 ((w.2 k.1).dbarPartial k.2).1.continuous
          ((w.2 k.1).dbarPartial k.2).2.1),
      coeFn_testFnToL2 ((w.2 k.1).dbarPartial k.2).1.continuous
        ((w.2 k.1).dbarPartial k.2).2.1] with x hx hsm hx1
    change (testFnToL2 (hcw.dbarPartial k.2).1.continuous
        (hcw.dbarPartial k.2).2.1 : Cn n → ℂ) x =
      ((c • testFnToL2 ((w.2 k.1).dbarPartial k.2).1.continuous
          ((w.2 k.1).dbarPartial k.2).2.1 : L2Fn n) : Cn n → ℂ) x
    rw [hx, hsm, Pi.smul_apply, hx1, smul_eq_mul]
    exact dbarPartial_const_mul c ((w.2 k.1).1.of_le (by simp)) k.2 x

private noncomputable def embedTestLM {n p : ℕ} (D : Set (Cn n)) :
    testFormSubmodule D p →ₗ[ℂ] L2Form n p where
  toFun w := testFormToL2 w.1 w.2
  map_add' w₁ w₂ := by
    ext I : 1
    rw [Lp.ext_iff]
    filter_upwards [coeFn_testFnToL2 ((w₁ + w₂).2 I).1.continuous ((w₁ + w₂).2 I).2.1,
      Lp.coeFn_add (testFnToL2 (w₁.2 I).1.continuous (w₁.2 I).2.1)
        (testFnToL2 (w₂.2 I).1.continuous (w₂.2 I).2.1),
      coeFn_testFnToL2 (w₁.2 I).1.continuous (w₁.2 I).2.1,
      coeFn_testFnToL2 (w₂.2 I).1.continuous (w₂.2 I).2.1] with x hx hadd hx1 hx2
    change (testFnToL2 ((w₁ + w₂).2 I).1.continuous ((w₁ + w₂).2 I).2.1 : Cn n → ℂ) x =
      ((testFnToL2 (w₁.2 I).1.continuous (w₁.2 I).2.1 +
        testFnToL2 (w₂.2 I).1.continuous (w₂.2 I).2.1 : L2Fn n) : Cn n → ℂ) x
    rw [hx, hadd, Pi.add_apply, hx1, hx2]
    rfl
  map_smul' c w := by
    ext I : 1
    rw [Lp.ext_iff]
    filter_upwards [coeFn_testFnToL2 ((c • w).2 I).1.continuous ((c • w).2 I).2.1,
      Lp.coeFn_smul c (testFnToL2 (w.2 I).1.continuous (w.2 I).2.1),
      coeFn_testFnToL2 (w.2 I).1.continuous (w.2 I).2.1] with x hx hsm hx1
    change (testFnToL2 ((c • w).2 I).1.continuous ((c • w).2 I).2.1 : Cn n → ℂ) x =
      ((c • testFnToL2 (w.2 I).1.continuous (w.2 I).2.1 : L2Fn n) : Cn n → ℂ) x
    rw [hx, hsm, Pi.smul_apply, hx1]
    rfl

private noncomputable def dbarTestLM {n p : ℕ} (D : Set (Cn n)) (hD : IsOpen D) :
    testFormSubmodule D p →ₗ[ℂ] L2Form n (p + 1) where
  toFun w := testFormToL2 (classicalDbarCoeff w.1) (isTestFn_classicalDbarCoeff w.2)
  map_add' w₁ w₂ := by
    have h1 : IsDbar D (embedTestLM D (w₁ + w₂))
        (testFormToL2 (classicalDbarCoeff (w₁ + w₂).1)
          (isTestFn_classicalDbarCoeff (w₁ + w₂).2)) :=
      isDbar_testForm (w₁ + w₂).1 (w₁ + w₂).2
    have h2 : IsDbar D (embedTestLM D w₁ + embedTestLM D w₂)
        (testFormToL2 (classicalDbarCoeff w₁.1) (isTestFn_classicalDbarCoeff w₁.2) +
          testFormToL2 (classicalDbarCoeff w₂.1) (isTestFn_classicalDbarCoeff w₂.2)) :=
      (isDbar_testForm w₁.1 w₁.2).add (isDbar_testForm w₂.1 w₂.2)
    rw [(embedTestLM D).map_add] at h1
    exact h1.unique hD h2
  map_smul' c w := by
    dsimp only [RingHom.id_apply]
    have h1 : IsDbar D (embedTestLM D (c • w))
        (testFormToL2 (classicalDbarCoeff (c • w).1)
          (isTestFn_classicalDbarCoeff (c • w).2)) :=
      isDbar_testForm (c • w).1 (c • w).2
    have h2 : IsDbar D (c • embedTestLM D w)
        (c • testFormToL2 (classicalDbarCoeff w.1) (isTestFn_classicalDbarCoeff w.2)) :=
      (isDbar_testForm w.1 w.2).smul c
    rw [(embedTestLM D).map_smul] at h1
    exact h1.unique hD h2

private noncomputable def dbarStarTestLM {n q : ℕ} (D : Set (Cn n)) (hD : IsOpen D) :
    testFormSubmodule D (q + 1) →ₗ[ℂ] L2Form n q where
  toFun w := testFormToL2 (classicalDbarStarCoeff w.1) (isTestFn_classicalDbarStarCoeff w.2)
  map_add' w₁ w₂ := by
    have h1 : IsDbarStar D (embedTestLM D (w₁ + w₂))
        (testFormToL2 (classicalDbarStarCoeff (w₁ + w₂).1)
          (isTestFn_classicalDbarStarCoeff (w₁ + w₂).2)) :=
      isDbarStar_testForm (w₁ + w₂).1 (w₁ + w₂).2
    have h2 : IsDbarStar D (embedTestLM D w₁ + embedTestLM D w₂)
        (testFormToL2 (classicalDbarStarCoeff w₁.1) (isTestFn_classicalDbarStarCoeff w₁.2) +
          testFormToL2 (classicalDbarStarCoeff w₂.1) (isTestFn_classicalDbarStarCoeff w₂.2)) :=
      (isDbarStar_testForm w₁.1 w₁.2).add (isDbarStar_testForm w₂.1 w₂.2)
    rw [(embedTestLM D).map_add] at h1
    exact h1.unique hD h2
  map_smul' c w := by
    dsimp only [RingHom.id_apply]
    have h1 : IsDbarStar D (embedTestLM D (c • w))
        (testFormToL2 (classicalDbarStarCoeff (c • w).1)
          (isTestFn_classicalDbarStarCoeff (c • w).2)) :=
      isDbarStar_testForm (c • w).1 (c • w).2
    have h2 : IsDbarStar D (c • embedTestLM D w)
        (c • testFormToL2 (classicalDbarStarCoeff w.1) (isTestFn_classicalDbarStarCoeff w.2)) :=
      (isDbarStar_testForm w.1 w.2).smul c
    rw [(embedTestLM D).map_smul] at h1
    exact h1.unique hD h2

set_option maxHeartbeats 800000 in
private lemma exists_dirichlet_decomp {n q : ℕ} (hn : 1 ≤ n)
    {D : Set (Cn n)} (hD : IsOpen D) (hbdd : Bornology.IsBounded D)
    {R : ℝ} (hdiam : Metric.diam D ≤ R) (hR : 0 < R)
    (u : L2Form n (q + 1)) (hu : InV D u) :
    ∃ v : L2Form n (q + 1),
      InV D v ∧
      Qform D v ≤ Qform D u ∧
      sobolevNormSq 1 0 v ≤ ENNReal.ofReal ((4 * (R + 1) ^ 2 + (Real.pi ^ 2)⁻¹) * Qform D u) ∧
      ∀ I : MultiIdx n (q + 1), IsHarmonicOn D (((u - v).ofLp I : L2Fn n) : Cn n → ℂ) := by
  rcases hu with ⟨hu_supp, ⟨fu, hfu⟩, ⟨gu, hgu⟩⟩
  have hQu_eq : Qform D u = ‖fu‖ ^ 2 + ‖gu‖ ^ 2 := Qform_eq hD hfu hgu
  have hQu_nn : 0 ≤ Qform D u := by rw [hQu_eq]; positivity
  have hgaffney_inner : ∀ w₁ w₂ : testFormSubmodule D (q + 1),
      ⟪dbarTestLM D hD w₁, dbarTestLM D hD w₂⟫_ℂ +
        ⟪dbarStarTestLM D hD w₁, dbarStarTestLM D hD w₂⟫_ℂ =
        ⟪gradDbarLM D w₁, gradDbarLM D w₂⟫_ℂ := by
    intro w₁ w₂
    have hrhs : ⟪gradDbarLM D w₁, gradDbarLM D w₂⟫_ℂ =
        ∑ I : MultiIdx n (q + 1), ∑ k : Fin n,
          ⟪testFnToL2 ((w₁.2 I).dbarPartial k).1.continuous ((w₁.2 I).dbarPartial k).2.1,
            testFnToL2 ((w₂.2 I).dbarPartial k).1.continuous ((w₂.2 I).dbarPartial k).2.1⟫_ℂ := by
      rw [PiLp.inner_apply, Fintype.sum_prod_type]
      rfl
    rw [hrhs]
    exact gaffney_inner_testForm w₁.1 w₂.1 w₁.2 w₂.2
  have hgaffney_norm : ∀ w : testFormSubmodule D (q + 1),
      ‖dbarTestLM D hD w‖ ^ 2 + ‖dbarStarTestLM D hD w‖ ^ 2 = ‖gradDbarLM D w‖ ^ 2 := by
    intro w
    have hrhs : ‖gradDbarLM D w‖ ^ 2 =
        ∑ I : MultiIdx n (q + 1), ∑ k : Fin n,
          ‖testFnToL2 ((w.2 I).dbarPartial k).1.continuous ((w.2 I).dbarPartial k).2.1‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
      rfl
    rw [hrhs]
    exact gaffney_norm_sq_testForm w.1 w.2
  have hpoincare_TF : ∀ w : testFormSubmodule D (q + 1),
      ‖embedTestLM D w‖ ^ 2 ≤ 4 * (R + 1) ^ 2 * ‖gradDbarLM D w‖ ^ 2 := by
    intro w
    rw [L2Form.norm_sq_eq_sum, PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => poincare_isTestFn hn hbdd hdiam hR (w.2 I)
  -- Bounded linear functional on `S := (gradDbarLM D).range`
  let Φ : testFormSubmodule D (q + 1) →ₗ[ℂ] ℂ :=
    { toFun := fun w => ⟪fu, dbarTestLM D hD w⟫_ℂ + ⟪gu, dbarStarTestLM D hD w⟫_ℂ
      map_add' := fun w₁ w₂ => by
        rw [(dbarTestLM D hD).map_add, (dbarStarTestLM D hD).map_add,
          inner_add_right, inner_add_right]
        ring
      map_smul' := fun c w => by
        rw [(dbarTestLM D hD).map_smul, (dbarStarTestLM D hD).map_smul,
          inner_smul_right, inner_smul_right]
        simp [mul_add] }
  have hΦ_bound : ∀ w : testFormSubmodule D (q + 1),
      ‖Φ w‖ ≤ Real.sqrt (Qform D u) * ‖gradDbarLM D w‖ := by
    intro w
    have hcs1 : ‖Φ w‖ ≤ ‖fu‖ * ‖dbarTestLM D hD w‖ + ‖gu‖ * ‖dbarStarTestLM D hD w‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    have hsq : ‖Φ w‖ ^ 2 ≤ (Real.sqrt (Qform D u) * ‖gradDbarLM D w‖) ^ 2 := by
      have h1 : ‖Φ w‖ ^ 2 ≤ (‖fu‖ * ‖dbarTestLM D hD w‖ + ‖gu‖ * ‖dbarStarTestLM D hD w‖) ^ 2 := by
        nlinarith [norm_nonneg (Φ w)]
      have h2 : (‖fu‖ * ‖dbarTestLM D hD w‖ + ‖gu‖ * ‖dbarStarTestLM D hD w‖) ^ 2 ≤
          (‖fu‖ ^ 2 + ‖gu‖ ^ 2) *
            (‖dbarTestLM D hD w‖ ^ 2 + ‖dbarStarTestLM D hD w‖ ^ 2) := by
        nlinarith [sq_nonneg (‖fu‖ * ‖dbarStarTestLM D hD w‖ - ‖gu‖ * ‖dbarTestLM D hD w‖)]
      rw [mul_pow, Real.sq_sqrt hQu_nn, hQu_eq, ← hgaffney_norm w]
      exact h1.trans h2
    have hrhs_nn : 0 ≤ Real.sqrt (Qform D u) * ‖gradDbarLM D w‖ := by positivity
    nlinarith [norm_nonneg (Φ w)]
  have hΦ_well_def : ∀ w₁ w₂ : testFormSubmodule D (q + 1),
      gradDbarLM D w₁ = gradDbarLM D w₂ → Φ w₁ = Φ w₂ := by
    intro w₁ w₂ heq
    have h0 : gradDbarLM D (w₁ - w₂) = 0 := by rw [map_sub, heq, sub_self]
    have hb := hΦ_bound (w₁ - w₂)
    rw [h0, norm_zero, mul_zero] at hb
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by rwa [map_sub] at hb))
  let S : Submodule ℂ (GradSpace n (q + 1)) := (gradDbarLM D).range
  let ℓ_lin : S →ₗ[ℂ] ℂ :=
    { toFun := fun x => Φ (Classical.choose x.2)
      map_add' := fun x y => by
        have hx := Classical.choose_spec x.2
        have hy := Classical.choose_spec y.2
        have hxy := Classical.choose_spec (x + y).2
        have hsum : gradDbarLM D (Classical.choose x.2 + Classical.choose y.2) = (x + y).1 := by
          rw [map_add, hx, hy]; rfl
        rw [hΦ_well_def _ _ (hxy.trans hsum.symm), map_add]
      map_smul' := fun c x => by
        have hx := Classical.choose_spec x.2
        have hcx := Classical.choose_spec (c • x).2
        have hsm : gradDbarLM D (c • Classical.choose x.2) = (c • x).1 := by
          rw [map_smul, hx]; rfl
        simp only [RingHom.id_apply, smul_eq_mul]
        rw [hΦ_well_def _ _ (hcx.trans hsm.symm), map_smul, smul_eq_mul] }
  have hℓ_bound : ∀ x : S, ‖ℓ_lin x‖ ≤ Real.sqrt (Qform D u) * ‖x‖ := by
    intro x
    have hx := Classical.choose_spec x.2
    simpa [ℓ_lin, hx] using hΦ_bound (Classical.choose x.2)
  let ℓ₀ : StrongDual ℂ S := ℓ_lin.mkContinuous (Real.sqrt (Qform D u)) hℓ_bound
  have hℓ₀_norm : ‖ℓ₀‖ ≤ Real.sqrt (Qform D u) :=
    ℓ₀.opNorm_le_bound (Real.sqrt_nonneg _) hℓ_bound
  obtain ⟨ℓ, hℓ_ext, hℓ_norm⟩ := exists_extension_norm_eq S ℓ₀
  let g₀ : GradSpace n (q + 1) := (InnerProductSpace.toDual ℂ (GradSpace n (q + 1))).symm ℓ
  let G₀ : Submodule ℂ (GradSpace n (q + 1)) := S.topologicalClosure
  have : CompleteSpace G₀ := S.isClosed_topologicalClosure.completeSpace_coe
  let g : GradSpace n (q + 1) := (G₀.starProjection g₀ : GradSpace n (q + 1))
  have hg_mem_closure : g ∈ closure (S : Set (GradSpace n (q + 1))) := by
    rw [← S.topologicalClosure_coe]
    exact G₀.starProjection_apply_mem g₀
  have hg_norm : ‖g‖ ≤ Real.sqrt (Qform D u) := by
    calc ‖g‖
        ≤ ‖g₀‖ := G₀.norm_starProjection_apply_le g₀
      _ = ‖ℓ‖ := LinearIsometryEquiv.norm_map _ ℓ
      _ = ‖ℓ₀‖ := hℓ_norm
      _ ≤ Real.sqrt (Qform D u) := hℓ₀_norm
  have hg_norm_sq : ‖g‖ ^ 2 ≤ Qform D u := by
    calc ‖g‖ ^ 2
        ≤ (Real.sqrt (Qform D u)) ^ 2 := by gcongr
      _ = Qform D u := Real.sq_sqrt hQu_nn
  have hg_repr : ∀ w : testFormSubmodule D (q + 1), ⟪g, gradDbarLM D w⟫_ℂ = Φ w := by
    intro w
    have hwS : gradDbarLM D w ∈ S := ⟨w, rfl⟩
    have hwG₀ : gradDbarLM D w ∈ G₀ := S.le_topologicalClosure hwS
    have horth : ⟪g₀ - g, gradDbarLM D w⟫_ℂ = 0 := by
      have hmem := G₀.sub_starProjection_mem_orthogonal g₀
      exact inner_eq_zero_symm.mp
        ((Submodule.mem_orthogonal G₀ (g₀ - g)).mp hmem (gradDbarLM D w) hwG₀)
    have hg₀_eq : ⟪g₀, gradDbarLM D w⟫_ℂ = Φ w := by
      let x : S := ⟨gradDbarLM D w, hwS⟩
      calc ⟪g₀, gradDbarLM D w⟫_ℂ
          = ℓ (gradDbarLM D w) := InnerProductSpace.toDual_symm_apply
        _ = ℓ x := rfl
        _ = ℓ₀ x := hℓ_ext x
        _ = Φ (Classical.choose x.2) := rfl
        _ = Φ w := hΦ_well_def _ w (Classical.choose_spec x.2)
    have hsub : ⟪g₀ - g, gradDbarLM D w⟫_ℂ = ⟪g₀, gradDbarLM D w⟫_ℂ - ⟪g, gradDbarLM D w⟫_ℂ :=
      inner_sub_left g₀ g (gradDbarLM D w)
    rw [horth] at hsub
    exact (sub_eq_zero.mp hsub.symm).symm.trans hg₀_eq
  -- Approximate `g ∈ closure S` by test forms `wseq m`
  obtain ⟨xseq, hxseq_mem, hxseq_lim⟩ := mem_closure_iff_seq_limit.mp hg_mem_closure
  let wseq : ℕ → testFormSubmodule D (q + 1) := fun m => Classical.choose (hxseq_mem m)
  have hwseq_eq : ∀ m, gradDbarLM D (wseq m) = xseq m :=
    fun m => Classical.choose_spec (hxseq_mem m)
  have hgrad_lim : Tendsto (fun m => gradDbarLM D (wseq m)) atTop (𝓝 g) :=
    hxseq_lim.congr fun m => (hwseq_eq m).symm
  have hgrad_cauchy : CauchySeq (fun m => gradDbarLM D (wseq m)) := hgrad_lim.cauchySeq
  let vseq : ℕ → L2Form n (q + 1) := fun m => embedTestLM D (wseq m)
  let fvseq : ℕ → L2Form n (q + 1 + 1) := fun m => dbarTestLM D hD (wseq m)
  let gvseq : ℕ → L2Form n q := fun m => dbarStarTestLM D hD (wseq m)
  have hfv_cauchy : CauchySeq fvseq := by
    rw [Metric.cauchySeq_iff] at hgrad_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hgrad_cauchy ε hε
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ => ?_⟩
    have hle : ‖fvseq m₁ - fvseq m₂‖ ≤ ‖gradDbarLM D (wseq m₁) - gradDbarLM D (wseq m₂)‖ := by
      have hid := hgaffney_norm (wseq m₁ - wseq m₂)
      rw [map_sub, map_sub, map_sub] at hid
      have hsq : ‖fvseq m₁ - fvseq m₂‖ ^ 2 ≤
          ‖gradDbarLM D (wseq m₁) - gradDbarLM D (wseq m₂)‖ ^ 2 := by
        dsimp [fvseq, gvseq]
        linarith [sq_nonneg ‖dbarStarTestLM D hD (wseq m₁) - dbarStarTestLM D hD (wseq m₂)‖]
      nlinarith [norm_nonneg (fvseq m₁ - fvseq m₂),
        norm_nonneg (gradDbarLM D (wseq m₁) - gradDbarLM D (wseq m₂))]
    rw [dist_eq_norm]
    have hlt := hN m₁ hm₁ m₂ hm₂
    rw [dist_eq_norm] at hlt
    exact lt_of_le_of_lt hle hlt
  have hgv_cauchy : CauchySeq gvseq := by
    rw [Metric.cauchySeq_iff] at hgrad_cauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hgrad_cauchy ε hε
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ => ?_⟩
    have hle : ‖gvseq m₁ - gvseq m₂‖ ≤ ‖gradDbarLM D (wseq m₁) - gradDbarLM D (wseq m₂)‖ := by
      have hid := hgaffney_norm (wseq m₁ - wseq m₂)
      rw [map_sub, map_sub, map_sub] at hid
      have hsq : ‖gvseq m₁ - gvseq m₂‖ ^ 2 ≤
          ‖gradDbarLM D (wseq m₁) - gradDbarLM D (wseq m₂)‖ ^ 2 := by
        dsimp [fvseq, gvseq]
        linarith [sq_nonneg ‖dbarTestLM D hD (wseq m₁) - dbarTestLM D hD (wseq m₂)‖]
      nlinarith [norm_nonneg (gvseq m₁ - gvseq m₂),
        norm_nonneg (gradDbarLM D (wseq m₁) - gradDbarLM D (wseq m₂))]
    rw [dist_eq_norm]
    have hlt := hN m₁ hm₁ m₂ hm₂
    rw [dist_eq_norm] at hlt
    exact lt_of_le_of_lt hle hlt
  have hv_cauchy : CauchySeq vseq := by
    rw [Metric.cauchySeq_iff] at hgrad_cauchy ⊢
    intro ε hε
    have hc_pos : 0 < 2 * (R + 1) := by linarith
    obtain ⟨N, hN⟩ := hgrad_cauchy (ε / (2 * (R + 1))) (div_pos hε hc_pos)
    refine ⟨N, fun m₁ hm₁ m₂ hm₂ => ?_⟩
    have hle : ‖vseq m₁ - vseq m₂‖ ≤
        2 * (R + 1) * ‖gradDbarLM D (wseq m₁) - gradDbarLM D (wseq m₂)‖ := by
      have hp := hpoincare_TF (wseq m₁ - wseq m₂)
      rw [map_sub, map_sub] at hp
      have hsq : ‖vseq m₁ - vseq m₂‖ ^ 2 ≤
          (2 * (R + 1) * ‖gradDbarLM D (wseq m₁) - gradDbarLM D (wseq m₂)‖) ^ 2 := by
        calc ‖vseq m₁ - vseq m₂‖ ^ 2
            ≤ 4 * (R + 1) ^ 2 * ‖gradDbarLM D (wseq m₁) - gradDbarLM D (wseq m₂)‖ ^ 2 := hp
          _ = (2 * (R + 1) * ‖gradDbarLM D (wseq m₁) - gradDbarLM D (wseq m₂)‖) ^ 2 := by ring
      have hrhs_nn : 0 ≤ 2 * (R + 1) * ‖gradDbarLM D (wseq m₁) - gradDbarLM D (wseq m₂)‖ := by
        positivity
      nlinarith [norm_nonneg (vseq m₁ - vseq m₂)]
    rw [dist_eq_norm]
    have hlt := hN m₁ hm₁ m₂ hm₂
    rw [dist_eq_norm, lt_div_iff₀ hc_pos, mul_comm] at hlt
    exact lt_of_le_of_lt hle hlt
  obtain ⟨v, hv_lim⟩ := cauchySeq_tendsto_of_complete hv_cauchy
  obtain ⟨fv, hfv_lim⟩ := cauchySeq_tendsto_of_complete hfv_cauchy
  obtain ⟨gv, hgv_lim⟩ := cauchySeq_tendsto_of_complete hgv_cauchy
  -- Closedness of `SupportedIn`, `IsDbar`, `IsDbarStar`
  have hv_supp : SupportedIn D v :=
    (isClosed_supportedIn D (q + 1)).isSeqClosed
      (fun m => supportedIn_testFormToL2 (wseq m).1 (wseq m).2) hv_lim
  have hfv_dbar : IsDbar D v fv :=
    (isClosed_isDbar D (q + 1)).isSeqClosed
      (fun m => isDbar_testForm (wseq m).1 (wseq m).2) (hv_lim.prodMk_nhds hfv_lim)
  have hgv_dbarStar : IsDbarStar D v gv :=
    (isClosed_isDbarStar D q).isSeqClosed
      (fun m => isDbarStar_testForm (wseq m).1 (wseq m).2) (hv_lim.prodMk_nhds hgv_lim)
  have hv_inV : InV D v := ⟨hv_supp, ⟨fv, hfv_dbar⟩, ⟨gv, hgv_dbarStar⟩⟩
  -- Bound `Qform D v ≤ Qform D u` and `‖v‖² ≤ 4(R+1)² ‖g‖²`
  have hQv_eq_g : Qform D v = ‖g‖ ^ 2 := by
    rw [Qform_eq hD hfv_dbar hgv_dbarStar]
    have ht1 : Tendsto (fun m => ‖fvseq m‖ ^ 2 + ‖gvseq m‖ ^ 2) atTop (𝓝 (‖fv‖ ^ 2 + ‖gv‖ ^ 2)) :=
      (((continuous_norm.pow 2).tendsto fv).comp hfv_lim).add
        (((continuous_norm.pow 2).tendsto gv).comp hgv_lim)
    have ht2 : Tendsto (fun m => ‖gradDbarLM D (wseq m)‖ ^ 2) atTop (𝓝 (‖g‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto g).comp hgrad_lim
    exact tendsto_nhds_unique ht1 (ht2.congr fun m => (hgaffney_norm (wseq m)).symm)
  have hQv_le : Qform D v ≤ Qform D u := hQv_eq_g.le.trans hg_norm_sq
  have hv_norm_sq : ‖v‖ ^ 2 ≤ 4 * (R + 1) ^ 2 * ‖g‖ ^ 2 := by
    have ht1 : Tendsto (fun m => ‖vseq m‖ ^ 2) atTop (𝓝 (‖v‖ ^ 2)) :=
      ((continuous_norm.pow 2).tendsto v).comp hv_lim
    have ht2 : Tendsto (fun m => 4 * (R + 1) ^ 2 * ‖gradDbarLM D (wseq m)‖ ^ 2) atTop
        (𝓝 (4 * (R + 1) ^ 2 * ‖g‖ ^ 2)) :=
      (((continuous_norm.pow 2).tendsto g).comp hgrad_lim).const_mul _
    exact le_of_tendsto_of_tendsto ht1 ht2 (Eventually.of_forall fun m => hpoincare_TF (wseq m))
  -- Componentwise Fatou bound for `sobolevNormSq 1 0 v`
  have hv_sob : sobolevNormSq 1 0 v ≤
      ENNReal.ofReal ((4 * (R + 1) ^ 2 + (Real.pi ^ 2)⁻¹) * Qform D u) := by
    have hcomp : ∀ I : MultiIdx n (q + 1),
        sobolevNormSqFn 1 0 (v.ofLp I) ≤
          ENNReal.ofReal (‖v.ofLp I‖ ^ 2 + (Real.pi ^ 2)⁻¹ * ∑ k : Fin n, ‖g.ofLp (I, k)‖ ^ 2) := by
      intro I
      have hvI_lim : Tendsto (fun m => (vseq m).ofLp I) atTop (𝓝 (v.ofLp I)) :=
        ((PiLp.continuous_apply 2 _ I).tendsto v).comp hv_lim
      have hBI_lim : Tendsto
          (fun m => ‖(vseq m).ofLp I‖ ^ 2 +
            (Real.pi ^ 2)⁻¹ * ∑ k : Fin n, ‖(gradDbarLM D (wseq m)).ofLp (I, k)‖ ^ 2)
          atTop
          (𝓝 (‖v.ofLp I‖ ^ 2 + (Real.pi ^ 2)⁻¹ * ∑ k : Fin n, ‖g.ofLp (I, k)‖ ^ 2)) := by
        refine (((continuous_norm.pow 2).tendsto (v.ofLp I)).comp hvI_lim).add ?_
        refine (tendsto_finsetSum Finset.univ fun k _ => ?_).const_mul _
        exact ((continuous_norm.pow 2).tendsto (g.ofLp (I, k))).comp
          (((PiLp.continuous_apply 2 _ (I, k)).tendsto g).comp hgrad_lim)
      refine sobolevNormSqFn_one_zero_le_of_tendsto hvI_lim hBI_lim fun m => ?_
      exact (sobolevNormSqFn_one_zero_testFn ((wseq m).2 I)).le
    unfold sobolevNormSq
    calc (∑ I : MultiIdx n (q + 1), sobolevNormSqFn 1 0 (v.ofLp I))
        ≤ ∑ I : MultiIdx n (q + 1),
            ENNReal.ofReal (‖v.ofLp I‖ ^ 2 +
              (Real.pi ^ 2)⁻¹ * ∑ k : Fin n, ‖g.ofLp (I, k)‖ ^ 2) :=
          Finset.sum_le_sum fun I _ => hcomp I
      _ = ENNReal.ofReal (∑ I : MultiIdx n (q + 1),
            (‖v.ofLp I‖ ^ 2 + (Real.pi ^ 2)⁻¹ * ∑ k : Fin n, ‖g.ofLp (I, k)‖ ^ 2)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg]
          intro I _
          exact add_nonneg (sq_nonneg _)
            (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _))
      _ = ENNReal.ofReal (‖v‖ ^ 2 + (Real.pi ^ 2)⁻¹ * ‖g‖ ^ 2) := by
          congr 1
          have hg_sq : ‖g‖ ^ 2 = ∑ I : MultiIdx n (q + 1), ∑ k : Fin n, ‖g.ofLp (I, k)‖ ^ 2 := by
            rw [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
          rw [Finset.sum_add_distrib, ← L2Form.norm_sq_eq_sum, ← Finset.mul_sum, hg_sq]
      _ ≤ ENNReal.ofReal ((4 * (R + 1) ^ 2 + (Real.pi ^ 2)⁻¹) * Qform D u) := by
          apply ENNReal.ofReal_le_ofReal
          have hpi_nn : 0 ≤ (Real.pi ^ 2)⁻¹ := inv_nonneg.mpr (sq_nonneg _)
          calc ‖v‖ ^ 2 + (Real.pi ^ 2)⁻¹ * ‖g‖ ^ 2
              ≤ 4 * (R + 1) ^ 2 * ‖g‖ ^ 2 + (Real.pi ^ 2)⁻¹ * ‖g‖ ^ 2 := by gcongr
            _ = (4 * (R + 1) ^ 2 + (Real.pi ^ 2)⁻¹) * ‖g‖ ^ 2 := by ring
            _ ≤ (4 * (R + 1) ^ 2 + (Real.pi ^ 2)⁻¹) * Qform D u := by gcongr
  -- Harmonicity of `u - v` on `D`
  have h_orth : ∀ w : testFormSubmodule D (q + 1),
      ⟪fu - fv, dbarTestLM D hD w⟫_ℂ + ⟪gu - gv, dbarStarTestLM D hD w⟫_ℂ = 0 := by
    intro w
    have hlim_lhs : Tendsto
        (fun m => ⟪fvseq m, dbarTestLM D hD w⟫_ℂ + ⟪gvseq m, dbarStarTestLM D hD w⟫_ℂ) atTop
        (𝓝 (⟪fv, dbarTestLM D hD w⟫_ℂ + ⟪gv, dbarStarTestLM D hD w⟫_ℂ)) :=
      (((continuous_id.inner continuous_const).tendsto fv).comp hfv_lim).add
        (((continuous_id.inner continuous_const).tendsto gv).comp hgv_lim)
    have hlim_rhs : Tendsto (fun m => ⟪gradDbarLM D (wseq m), gradDbarLM D w⟫_ℂ) atTop
        (𝓝 ⟪g, gradDbarLM D w⟫_ℂ) :=
      ((continuous_id.inner continuous_const).tendsto g).comp hgrad_lim
    have hfv_eq : ⟪fv, dbarTestLM D hD w⟫_ℂ + ⟪gv, dbarStarTestLM D hD w⟫_ℂ = Φ w := by
      rw [← hg_repr w]
      exact tendsto_nhds_unique hlim_lhs
        (hlim_rhs.congr fun m => (hgaffney_inner (wseq m) w).symm)
    have hΦ_def : Φ w = ⟪fu, dbarTestLM D hD w⟫_ℂ + ⟪gu, dbarStarTestLM D hD w⟫_ℂ := rfl
    rw [hΦ_def] at hfv_eq
    rw [inner_sub_left, inner_sub_left]
    linear_combination -hfv_eq
  have hharm : ∀ I₀ : MultiIdx n (q + 1),
      IsHarmonicOn D (((u - v).ofLp I₀ : L2Fn n) : Cn n → ℂ) := by
    intro I₀ φ hφ
    let w₀ : MultiIdx n (q + 1) → Cn n → ℂ := fun I x => if I = I₀ then star (φ x) else 0
    have hw₀ : ∀ I, IsTestFn D (w₀ I) := by
      intro I
      by_cases hI : I = I₀
      · have heq : w₀ I = fun x => star (φ x) := by ext x; simp [w₀, hI]
        rw [heq]; exact isTestFn_star_comp hφ
      · have heq : w₀ I = 0 := by ext x; simp [w₀, hI]
        rw [heq]; exact isTestFn_zero D
    have hpair := inner_dbar_add_dbarStar_testForm (hfu.sub hfv_dbar) (hgu.sub hgv_dbarStar) w₀ hw₀
    have hzero : ⟪fu - fv, dbarTestLM D hD ⟨w₀, hw₀⟩⟫_ℂ +
        ⟪gu - gv, dbarStarTestLM D hD ⟨w₀, hw₀⟩⟫_ℂ = 0 := h_orth ⟨w₀, hw₀⟩
    change ⟪fu - fv, testFormToL2 (classicalDbarCoeff w₀) (isTestFn_classicalDbarCoeff hw₀)⟫_ℂ +
      ⟪gu - gv, testFormToL2 (classicalDbarStarCoeff w₀) (isTestFn_classicalDbarStarCoeff hw₀)⟫_ℂ = 0
      at hzero
    rw [hzero, eq_comm, neg_eq_zero] at hpair
    have hsingle : (∑ I : MultiIdx n (q + 1),
          ∫ x : Cn n, star ((((u - v).ofLp I : L2Fn n) : Cn n → ℂ) x) *
            (∑ k : Fin n, dPartial k (dbarPartial k (w₀ I)) x)) =
        ∫ x : Cn n, star ((((u - v).ofLp I₀ : L2Fn n) : Cn n → ℂ) x) *
          (∑ k : Fin n, dPartial k (dbarPartial k (w₀ I₀)) x) := by
      refine Finset.sum_eq_single I₀ (fun I _ hne => ?_)
        (fun hnot => (hnot (Finset.mem_univ I₀)).elim)
      have hw0_I : w₀ I = 0 := by ext x; simp [w₀, hne]
      have hlap0 : ∀ x : Cn n, (∑ k : Fin n, dPartial k (dbarPartial k (w₀ I)) x) = 0 := by
        intro x
        rw [hw0_I]
        refine Finset.sum_eq_zero fun k _ => ?_
        have hd0 : dbarPartial k (0 : Cn n → ℂ) = 0 := by ext y; simp [dbarPartial]
        rw [hd0]
        simp [dPartial]
      simp [hlap0]
    rw [hsingle] at hpair
    have hw₀_I₀ : w₀ I₀ = fun x => star (φ x) := by ext x; simp [w₀]
    have hconj_lap : ∀ (k : Fin n) (x : Cn n),
        dPartial k (dbarPartial k (w₀ I₀)) x = star (dPartial k (dbarPartial k φ) x) := by
      intro k x
      rw [hw₀_I₀]
      have h1 : dbarPartial k (fun y => star (φ y)) = fun y => star (dPartial k φ y) := by
        ext y; exact (star_dPartial k φ y).symm
      rw [h1, ← star_dbarPartial k (dPartial k φ) x,
        ← dPartial_dbarPartial_comm (hφ.1.of_le (by simp)) k k x]
    have hstar_int : (∫ x : Cn n, star ((((u - v).ofLp I₀ : L2Fn n) : Cn n → ℂ) x) *
          (∑ k : Fin n, dPartial k (dbarPartial k (w₀ I₀)) x)) =
        star (∫ x : Cn n, (((u - v).ofLp I₀ : L2Fn n) : Cn n → ℂ) x *
          (∑ k : Fin n, dPartial k (dbarPartial k φ) x)) := by
      rw [Complex.star_def, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hconj_lap, Complex.star_def, map_mul, map_sum]
    rw [hstar_int, star_eq_zero] at hpair
    exact hpair
  exact ⟨v, hv_inV, hQv_le, hv_sob, hharm⟩

end Thm14Helpers

/-- [thm:zero-extension] **Theorem 1.4** (Zero-extension estimates from bounded weights). Let
`n : ℕ`, `0 < s < 1`, `0 ≤ b`, `0 < c`, `0 < t₀ < 1`, `0 ≤ O`, and `0 < R`. Then there exists
`C > 0` — depending only on `n, s, b, c, t₀, O, R` (chosen before `q, q', D, lam`) — such that for
every `1 ≤ q_paper ≤ q'_paper ≤ n` (`q ≤ q'`, `q' < n`, degrees `q + 1` and `q' + 1`), every
bounded pseudoconvex open set `D ⋐ ℂⁿ` with `diam D ≤ R`, and every `lam ∈ L^∞(D; ℝ)` with
`osc_D lam ≤ O` satisfying `H^{[q+1]}_lam ≥ 0` in distributions on `D` and
`H^{[q+1]}_lam ≥ c δ_D^{-2s} ℓ(δ_D)^{-2b} · Id` in distributions on `{x ∈ D : δ_D(x) < t₀}`,
the zero-extension estimate `ZeroExtensionEstimate D q' s b C` holds:
`∀ u : L2Form n (q' + 1), InV D u → sobolevNormSq s b u ≤ ENNReal.ofReal (C * Qform D u)`.

Encoding notes:
* Constant dependence on `osc_D lam` and `diam D` is encoded via upper-bound parameters `O ≥ 0`
 and `R > 0` quantified before `∃ C` together with `essOsc D lam ≤ O` and `Metric.diam D ≤ R`.
 This is mathematically equivalent to functional dependence on `(essOsc D lam, Metric.diam D)`,
 avoids vacuous hypotheses at `O < 0` or `R ≤ 0`, and allows downstream callers (`cor_14_2`,
 `cor_15_1`, `thm_1_5`) that establish upper bounds such as `essOsc D lam ≤ 2 * I_g` to apply
 `thm_1_4` directly.
* The paper's hypothesis `0 < t₀ < 1` ensures `0 < bdist D x < 1` (hence `ell (bdist D x) > 1 > 0`)
 throughout `{x ∈ D : bdist D x < t₀}` whenever `q' < n` (which implies `1 ≤ n`), avoiding
 zeros or negative bases in `ell (bdist D x) ^ (-2 * b)`. -/
theorem thm_1_4 (n : ℕ) (s b c t₀ O R : ℝ)
    (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) (hc : 0 < c)
    (ht : 0 < t₀ ∧ t₀ < 1) (hO : 0 ≤ O) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {q q' : ℕ}, q ≤ q' → q' < n →
      ∀ (D : Set (Cn n)) (lam : Cn n → ℝ),
        Bornology.IsBounded D → IsPseudoconvex D →
        MemLp lam ⊤ (volume.restrict D) →
        essOsc D lam ≤ O → Metric.diam D ≤ R →
        HessGeOn (q := q) D lam (fun _ => 0) →
        HessGeOn (q := q) {x | x ∈ D ∧ bdist D x < t₀} lam
          (fun x => c * bdist D x ^ (-2 * s) * ell (bdist D x) ^ (-2 * b)) →
        ZeroExtensionEstimate D q' s b C := by
  by_cases hn : 1 ≤ n
  · obtain ⟨C_harm, hCh_pos, hCh⟩ := lem_10_2 hn s b hs hb
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := weighted_l2_le_Qform hn s b c t₀ O R hs hb hc ht hO hR
    let C_dir : ℝ := 4 * (R + 1) ^ 2 + (Real.pi ^ 2)⁻¹
    have hCdir_pos : 0 < C_dir := by dsimp [C_dir]; positivity
    let C : ℝ := 2 * (C_dir + 4 * C_harm * C₁)
    have hC_pos : 0 < C := by dsimp [C]; positivity
    refine ⟨C, hC_pos, fun {q q'} hqq' hq'n D lam hbdd hpc hlam hosc hdiam hhessD hhessC u hu => ?_⟩
    obtain ⟨v, hv_inV, hv_Q, hv_sob1, hh_harm⟩ :=
      exists_dirichlet_decomp hn hpc.isOpen hbdd hdiam hR u hu
    have hQu_nn : 0 ≤ Qform D u := Qform_nonneg D u
    have hv_sob : sobolevNormSq s b v ≤ ENNReal.ofReal (C_dir * Qform D u) :=
      (sobolevNormSq_mono hs.2.le hb v).trans hv_sob1
    let a : L2Form n (q' + 1) := u - v
    have ha_inV : InV D a := by
      rcases hu with ⟨hu_s, ⟨fu, hfu⟩, ⟨gu, hgu⟩⟩
      rcases hv_inV with ⟨hv_s, ⟨fv, hfv⟩, ⟨gv, hgv⟩⟩
      exact ⟨hu_s.sub hv_s, ⟨fu - fv, hfu.sub hfv⟩, ⟨gu - gv, hgu.sub hgv⟩⟩
    have ha_Q : Qform D a ≤ 4 * Qform D u := by
      have hpar := Qform_parallelogram hpc.isOpen hu hv_inV
      have hsum_nn : 0 ≤ Qform D (u + v) := Qform_nonneg D (u + v)
      dsimp [a]
      linarith
    have ha_sob : sobolevNormSq s b a ≤ ENNReal.ofReal (4 * C_harm * C₁ * Qform D u) := by
      have hh1 := hCh D hpc.isOpen hbdd a ha_inV.1 hh_harm
      have hh2 := hC₁ hqq' hq'n D lam hbdd hpc hlam hosc hdiam hhessD hhessC a ha_inV
      calc sobolevNormSq s b a
          ≤ ENNReal.ofReal C_harm *
              ∫⁻ x in D,
                ENNReal.ofReal (truncBdist D x ^ (-2 * s) * ell (truncBdist D x) ^ (-2 * b)) *
                  (∑ I : MultiIdx n (q' + 1), ‖((a.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) := hh1
        _ ≤ ENNReal.ofReal C_harm * ENNReal.ofReal (C₁ * Qform D a) :=
            mul_le_mul_of_nonneg_left hh2 zero_le
        _ = ENNReal.ofReal (C_harm * (C₁ * Qform D a)) :=
            (ENNReal.ofReal_mul hCh_pos.le).symm
        _ ≤ ENNReal.ofReal (4 * C_harm * C₁ * Qform D u) := by
            apply ENNReal.ofReal_le_ofReal
            have : C_harm * (C₁ * Qform D a) ≤ C_harm * (C₁ * (4 * Qform D u)) := by gcongr
            linarith
    have h1_nn : 0 ≤ C_dir * Qform D u := by positivity
    have h2_nn : 0 ≤ 4 * C_harm * C₁ * Qform D u := by positivity
    calc sobolevNormSq s b u
        = sobolevNormSq s b (v + a) := by dsimp [a]; rw [add_sub_cancel]
      _ ≤ 2 * (sobolevNormSq s b v + sobolevNormSq s b a) := sobolevNormSq_add_le s b v a
      _ ≤ 2 * (ENNReal.ofReal (C_dir * Qform D u) +
            ENNReal.ofReal (4 * C_harm * C₁ * Qform D u)) := by gcongr
      _ = ENNReal.ofReal (C * Qform D u) := by
          rw [← ENNReal.ofReal_add h1_nn h2_nn, ← ENNReal.ofReal_ofNat,
            ← ENNReal.ofReal_mul zero_le_two]
          congr 1
          dsimp [C]
          ring
  · exact ⟨1, zero_lt_one, fun _ hq' => by omega⟩

end CConvexGromov.Paper
