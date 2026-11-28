import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Cited.Dangelo
import CConvexGromov.Cited.SignedDistance
import Mathlib.Analysis.Analytic.CPolynomial
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 4, Lemma 4.3: Uniform finite jets on fixed planes

Paper, §4.1 (`[lem:finite-jets]`): uniform positive-maximum estimate `(4.5)` and finite Taylor jet
majorant comparison `(4.6)`–`(4.7)` for boundary graph slices along complex `k`-planes.
-/

namespace CConvexGromov.Paper

open CConvexGromov Set
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### Stage 1: Smooth calculus, symmetry of iterated derivatives, Taylor bounds, and jet compactness -/

private theorem contDiffOn_iteratedFDeriv_of_isOpen
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U) (m : ℕ) :
    ContDiffOn ℝ ∞ (iteratedFDeriv ℝ m f) U := by
  induction m with
  | zero =>
    rw [iteratedFDeriv_zero_eq_comp]
    exact (continuousMultilinearCurryFin0 ℝ E F).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
      hf
  | succ m ih =>
    rw [iteratedFDeriv_succ_eq_comp_left]
    exact ((continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => E)
        F).symm.toContinuousLinearEquiv.contDiff (n := ∞)).comp_contDiffOn
      (ih.fderiv_of_isOpen hU (by simp))

private theorem differentiableAt_iteratedFDeriv_of_isOpen
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {f : E → F} (hf : ContDiffOn ℝ ∞ f U)
    {x : E} (hx : x ∈ U) (m : ℕ) :
    DifferentiableAt ℝ (iteratedFDeriv ℝ m f) x :=
  ((contDiffOn_iteratedFDeriv_of_isOpen hU hf m).contDiffAt
    (hU.mem_nhds hx)).differentiableAt (by simp)

private theorem tendsto_second_diff_quot
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {h : E → ℝ} (hh : ContDiffOn ℝ ∞ h U)
    {x : E} (hx : x ∈ U) (a b : E) :
    Filter.Tendsto
      (fun δ : ℝ => (h (x + δ • a + δ • b) - h (x + δ • a) - h (x + δ • b) + h x) / δ ^ 2)
      (𝓝[>] 0)
      (𝓝 (fderiv ℝ (fun y => fderiv ℝ h y b) x a)) := by
  let g : E → ℝ := fun y => fderiv ℝ h y b
  have hg_cd : ContDiffOn ℝ ∞ g U := by
    have hf1 : ContDiffOn ℝ ∞ (fderiv ℝ h) U := hh.fderiv_of_isOpen hU (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ b).contDiff.comp_contDiffOn hf1
  have hg_fderiv_cd : ContDiffOn ℝ ∞ (fun y => fderiv ℝ g y a) U :=
    (ContinuousLinearMap.apply ℝ ℝ a).contDiff.comp_contDiffOn (hg_cd.fderiv_of_isOpen hU (by simp))
  let φ : ℝ × ℝ → E := fun st => x + st.1 • a + st.2 • b
  have hφ_cont : Continuous φ :=
    ((continuous_const.add (continuous_fst.smul continuous_const)).add
      (continuous_snd.smul continuous_const))
  have hφ0 : φ (0, 0) = x := by simp [φ]
  have hU_nhds : φ ⁻¹' U ∈ 𝓝 (0, 0) :=
    hφ_cont.continuousAt.preimage_mem_nhds (hφ0 ▸ hU.mem_nhds hx)
  have hcont_at : ContinuousAt (fun st : ℝ × ℝ => fderiv ℝ g (φ st) a) (0, 0) := by
    have hc1 : ContinuousAt (fun y => fderiv ℝ g y a) (φ (0, 0)) :=
      hg_fderiv_cd.continuousOn.continuousAt (hφ0 ▸ hU.mem_nhds hx)
    exact hc1.comp hφ_cont.continuousAt
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont_dist : ContinuousAt (fun st : ℝ × ℝ => ‖fderiv ℝ g (φ st) a - fderiv ℝ g x a‖)
      (0, 0) := (hcont_at.sub continuousAt_const).norm
  have hev_ε : {st : ℝ × ℝ | dist (fderiv ℝ g (φ st) a) (fderiv ℝ g x a) < ε} ∈ 𝓝 (0, 0) := by
    simp only [dist_eq_norm]
    exact hcont_dist.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simpa [hφ0] using hε))
  obtain ⟨δ₀, hδ₀_pos, hball⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hU_nhds hev_ε)
  have hmem_gt : Set.Ioi (0 : ℝ) ∩ Set.Iio δ₀ ∈ 𝓝[>] 0 :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds hδ₀_pos))
  filter_upwards [hmem_gt] with δ ⟨hδ_pos, hδ_lt⟩
  have hst_ball : ∀ {s t : ℝ}, 0 ≤ s → s ≤ δ → 0 ≤ t → t ≤ δ →
      (s, t) ∈ Metric.ball ((0 : ℝ), (0 : ℝ)) δ₀ := by
    intro s t hs0 hsδ ht0 htδ
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    simp only [Real.dist_eq, sub_zero, abs_of_nonneg hs0, abs_of_nonneg ht0]
    exact ⟨hsδ.trans_lt hδ_lt, htδ.trans_lt hδ_lt⟩
  let F : ℝ → ℝ := fun t => h (x + δ • a + t • b) - h (x + t • b)
  have hF_deriv : ∀ t ∈ Set.Icc 0 δ,
      HasDerivAt F (g (x + δ • a + t • b) - g (x + t • b)) t := by
    intro t ht
    have h1_mem : φ (δ, t) ∈ U := (hball (hst_ball hδ_pos.le le_rfl ht.1 ht.2)).1
    have h2_mem : φ (0, t) ∈ U := (hball (hst_ball le_rfl hδ_pos.le ht.1 ht.2)).1
    have hd1 : HasFDerivAt h (fderiv ℝ h (x + δ • a + t • b)) (x + δ • a + t • b) :=
      ((hh.contDiffAt (hU.mem_nhds h1_mem)).differentiableAt (by simp)).hasFDerivAt
    have hd2 : HasFDerivAt h (fderiv ℝ h (x + t • b)) (x + t • b) := by
      have h0eq : φ (0, t) = x + t • b := by simp [φ]
      exact ((hh.contDiffAt (hU.mem_nhds (h0eq ▸ h2_mem))).differentiableAt (by simp)).hasFDerivAt
    have hlin1 : HasDerivAt (fun s : ℝ => x + δ • a + s • b) b t := by
      simpa using ((hasDerivAt_id t).smul_const b).const_add (x + δ • a)
    have hlin2 : HasDerivAt (fun s : ℝ => x + s • b) b t := by
      simpa using ((hasDerivAt_id t).smul_const b).const_add x
    exact (hd1.comp_hasDerivAt t hlin1).sub (hd2.comp_hasDerivAt t hlin2)
  have hF_cont : ContinuousOn F (Set.Icc 0 δ) :=
    fun t ht => (hF_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨t₁, ht₁, ht₁_eq⟩ := exists_hasDerivAt_eq_slope F
    (fun t => g (x + δ • a + t • b) - g (x + t • b)) hδ_pos hF_cont
    (fun t ht => hF_deriv t (Set.Ioo_subset_Icc_self ht))
  let G : ℝ → ℝ := fun s => g (x + s • a + t₁ • b)
  have hG_deriv : ∀ s ∈ Set.Icc 0 δ,
      HasDerivAt G (fderiv ℝ g (x + s • a + t₁ • b) a) s := by
    intro s hs
    have hs_mem : φ (s, t₁) ∈ U := (hball (hst_ball hs.1 hs.2 ht₁.1.le ht₁.2.le)).1
    have hdg : HasFDerivAt g (fderiv ℝ g (x + s • a + t₁ • b)) (x + s • a + t₁ • b) :=
      ((hg_cd.contDiffAt (hU.mem_nhds hs_mem)).differentiableAt (by simp)).hasFDerivAt
    have hlin : HasDerivAt (fun u : ℝ => x + u • a + t₁ • b) a s := by
      have heq : (fun u : ℝ => x + u • a + t₁ • b) = fun u => (x + t₁ • b) + u • a := by
        ext u; abel
      rw [heq]
      simpa using ((hasDerivAt_id s).smul_const a).const_add (x + t₁ • b)
    exact hdg.comp_hasDerivAt s hlin
  have hG_cont : ContinuousOn G (Set.Icc 0 δ) :=
    fun s hs => (hG_deriv s hs).continuousAt.continuousWithinAt
  obtain ⟨s₁, hs₁, hs₁_eq⟩ := exists_hasDerivAt_eq_slope G
    (fun s => fderiv ℝ g (x + s • a + t₁ • b) a) hδ_pos hG_cont
    (fun s hs => hG_deriv s (Set.Ioo_subset_Icc_self hs))
  have hquot_eq :
      (h (x + δ • a + δ • b) - h (x + δ • a) - h (x + δ • b) + h x) / δ ^ 2 =
        fderiv ℝ g (φ (s₁, t₁)) a := by
    have hG_diff : G δ - G 0 = (F δ - F 0) / δ := by
      have hG0 : G 0 = g (x + t₁ • b) := by simp [G]
      rw [show G δ = g (x + δ • a + t₁ • b) from rfl, hG0, ht₁_eq, sub_zero]
    have hF_diff : F δ - F 0 =
        h (x + δ • a + δ • b) - h (x + δ • a) - h (x + δ • b) + h x := by
      simp only [F, zero_smul, add_zero]
      ring
    dsimp [φ]
    rw [hs₁_eq, hG_diff, hF_diff, sub_zero, div_div, ← sq]
  rw [hquot_eq]
  exact (hball (hst_ball hs₁.1.le hs₁.2.le ht₁.1.le ht₁.2.le)).2

private theorem symm_snd_fderiv_real
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {h : E → ℝ} (hh : ContDiffOn ℝ ∞ h U)
    {x : E} (hx : x ∈ U) (a b : E) :
    fderiv ℝ (fun y => fderiv ℝ h y b) x a = fderiv ℝ (fun y => fderiv ℝ h y a) x b := by
  have h1 := tendsto_second_diff_quot hU hh hx a b
  have h2 := tendsto_second_diff_quot hU hh hx b a
  have heq :
      (fun δ : ℝ => (h (x + δ • a + δ • b) - h (x + δ • a) - h (x + δ • b) + h x) / δ ^ 2) =
      (fun δ : ℝ => (h (x + δ • b + δ • a) - h (x + δ • b) - h (x + δ • a) + h x) / δ ^ 2) := by
    ext δ
    rw [show x + δ • b + δ • a = x + δ • a + δ • b by abel]
    ring
  exact tendsto_nhds_unique h1 (heq ▸ h2)

private theorem iteratedFDeriv_comp_perm_of_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ContDiffOn ℝ ∞ f U) :
    ∀ (m : ℕ) {x : E}, x ∈ U → ∀ (v : Fin m → E) (σ : Equiv.Perm (Fin m)),
      iteratedFDeriv ℝ m f x (v ∘ σ) = iteratedFDeriv ℝ m f x v
  | 0, _, _, _, _ => by simp
  | 1, _, _, v, σ => by
    have hv : v ∘ σ = v := by
      ext i
      fin_cases i
      simp [Subsingleton.elim (σ 0) 0]
    rw [hv]
  | m + 2, x, hx, v, σ => by
    have hfix0 : ∀ (u : Fin (m + 2) → E) (α : Equiv.Perm (Fin (m + 2))),
        α 0 = 0 → iteratedFDeriv ℝ (m + 2) f x (u ∘ α) = iteratedFDeriv ℝ (m + 2) f x u := by
      intro u α hα0
      have hα_succ_ne : ∀ i : Fin (m + 1), α i.succ ≠ 0 := fun i h =>
        Fin.succ_ne_zero i (α.injective (h.trans hα0.symm))
      have hα_symm_ne : ∀ i : Fin (m + 1), α.symm i.succ ≠ 0 := fun i h =>
        Fin.succ_ne_zero i ((α.apply_symm_apply i.succ).symm.trans ((congr_arg α h).trans hα0))
      let τ : Equiv.Perm (Fin (m + 1)) :=
        { toFun := fun i => (α i.succ).pred (hα_succ_ne i)
          invFun := fun i => (α.symm i.succ).pred (hα_symm_ne i)
          left_inv := fun i => by simp [Fin.succ_pred]
          right_inv := fun i => by simp [Fin.succ_pred] }
      have htail : Fin.tail (u ∘ α) = Fin.tail u ∘ τ := by
        ext i
        dsimp [Fin.tail, τ]
        rw [Fin.succ_pred]
      have hd := differentiableAt_iteratedFDeriv_of_isOpen hU hf hx (m + 1)
      rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left', htail]
      have hu0 : (u ∘ α) 0 = u 0 := by simp [hα0]
      rw [hu0]
      have hev : (fun y => iteratedFDeriv ℝ (m + 1) f y (Fin.tail u ∘ τ)) =ᶠ[𝓝 x]
          (fun y => iteratedFDeriv ℝ (m + 1) f y (Fin.tail u)) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        exact iteratedFDeriv_comp_perm_of_contDiffOn hU hf (m + 1) hy (Fin.tail u) τ
      rw [hev.fderiv_eq]
    have hswap01 : ∀ (u : Fin (m + 2) → E),
        iteratedFDeriv ℝ (m + 2) f x (u ∘ Equiv.swap 0 1) = iteratedFDeriv ℝ (m + 2) f x u := by
      intro u
      let w : Fin m → E := Fin.tail (Fin.tail u)
      let h : E → ℝ := fun z => iteratedFDeriv ℝ m f z w
      have hh_cd : ContDiffOn ℝ ∞ h U :=
        (ContinuousMultilinearMap.apply ℝ (fun _ : Fin m => E) ℝ w).contDiff.comp_contDiffOn
          (contDiffOn_iteratedFDeriv_of_isOpen hU hf m)
      have hd := differentiableAt_iteratedFDeriv_of_isOpen hU hf hx (m + 1)
      rw [hd.iteratedFDeriv_succ_apply_left', hd.iteratedFDeriv_succ_apply_left']
      have htail_swap : Fin.tail (Fin.tail (u ∘ Equiv.swap 0 1)) = w := by
        ext i
        have hi0 : i.succ.succ ≠ 0 := Fin.succ_ne_zero _
        have hi1 : i.succ.succ ≠ 1 := by
          intro h
          exact Fin.succ_ne_zero i (Fin.succ_injective _ h)
        simp [w, Fin.tail, Equiv.swap_apply_of_ne_of_ne hi0 hi1]
      have hev1 : (fun y => iteratedFDeriv ℝ (m + 1) f y (Fin.tail (u ∘ Equiv.swap 0 1))) =ᶠ[𝓝 x]
          (fun y => fderiv ℝ h y (u 0)) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        have hdy := differentiableAt_iteratedFDeriv_of_isOpen hU hf hy m
        rw [hdy.iteratedFDeriv_succ_apply_left', htail_swap]
        have h01 : (Fin.tail (u ∘ Equiv.swap 0 1)) 0 = u 0 := by
          simp [Fin.tail]
        rw [h01]
      have hev2 : (fun y => iteratedFDeriv ℝ (m + 1) f y (Fin.tail u)) =ᶠ[𝓝 x]
          (fun y => fderiv ℝ h y (u 1)) := by
        filter_upwards [hU.mem_nhds hx] with y hy
        have hdy := differentiableAt_iteratedFDeriv_of_isOpen hU hf hy m
        rw [hdy.iteratedFDeriv_succ_apply_left']
        rfl
      have hu_swap0 : (u ∘ Equiv.swap 0 1) 0 = u 1 := by simp
      rw [hev1.fderiv_eq, hev2.fderiv_eq, hu_swap0]
      exact symm_snd_fderiv_real hU hh_cd hx (u 1) (u 0)
    have hswap0j : ∀ (u : Fin (m + 2) → E) (j : Fin (m + 2)), j ≠ 0 →
        iteratedFDeriv ℝ (m + 2) f x (u ∘ Equiv.swap 0 j) = iteratedFDeriv ℝ (m + 2) f x u := by
      intro u j hj0
      have h01_ne : (0 : Fin (m + 2)) ≠ 1 := by
        intro h
        have := congr_arg Fin.val h
        simp at this
      by_cases hj1 : j = 1
      · subst hj1
        exact hswap01 u
      · let α : Equiv.Perm (Fin (m + 2)) := Equiv.swap 1 j
        have hα0 : α 0 = 0 := Equiv.swap_apply_of_ne_of_ne h01_ne (Ne.symm hj0)
        have hconj : Equiv.swap (0 : Fin (m + 2)) j = α * Equiv.swap 0 1 * α := by
          ext k
          simp only [Equiv.Perm.coe_mul, Function.comp_apply, α]
          by_cases hk0 : k = 0
          · subst hk0
            rw [Equiv.swap_apply_left,
              Equiv.swap_apply_of_ne_of_ne h01_ne (Ne.symm hj0),
              Equiv.swap_apply_left, Equiv.swap_apply_left]
          · by_cases hk1 : k = 1
            · subst hk1
              rw [Equiv.swap_apply_of_ne_of_ne h01_ne.symm (Ne.symm hj1),
                Equiv.swap_apply_left,
                Equiv.swap_apply_of_ne_of_ne hj0 hj1,
                Equiv.swap_apply_right]
            · by_cases hkj : k = j
              · subst hkj
                rw [Equiv.swap_apply_right, Equiv.swap_apply_right, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne h01_ne (Ne.symm hj0)]
              · rw [Equiv.swap_apply_of_ne_of_ne hk0 hkj,
                  Equiv.swap_apply_of_ne_of_ne hk1 hkj,
                  Equiv.swap_apply_of_ne_of_ne hk0 hk1,
                  Equiv.swap_apply_of_ne_of_ne hk1 hkj]
        have hcomp : u ∘ Equiv.swap 0 j = ((u ∘ α) ∘ Equiv.swap 0 1) ∘ α := by
          rw [hconj]
          rfl
        rw [hcomp, hfix0 _ α hα0, hswap01 (u ∘ α), hfix0 u α hα0]
    by_cases hσ0 : σ 0 = 0
    · exact hfix0 v σ hσ0
    · let τ : Equiv.Perm (Fin (m + 2)) := Equiv.swap 0 (σ 0) * σ
      have hτ0 : τ 0 = 0 := by simp [τ]
      have hdecomp : v ∘ σ = (v ∘ Equiv.swap 0 (σ 0)) ∘ τ := by
        ext k
        simp [τ]
      rw [hdecomp, hfix0 _ τ hτ0, hswap0j v (σ 0) hσ0]

private theorem iteratedDeriv_ray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) {g : E → ℝ} (hg : ContDiffOn ℝ ∞ g U)
    (ζ : E) (hray : ∀ s ∈ Set.Ioo (-2 : ℝ) 2, s • ζ ∈ U)
    (m : ℕ) {s : ℝ} (hs : s ∈ Set.Ioo (-2 : ℝ) 2) :
    iteratedDeriv m (fun t : ℝ => g (t • ζ)) s =
      iteratedFDeriv ℝ m g (s • ζ) (fun _ => ζ) := by
  let L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight ζ
  have hLV_open : IsOpen (L ⁻¹' U) := hU.preimage L.continuous
  have hsLV : s ∈ L ⁻¹' U := by simpa [L] using hray s hs
  have hgm : ContDiffOn ℝ m g U := hg.of_le (by simp)
  have hcomp : (fun t : ℝ => g (t • ζ)) = g ∘ L := rfl
  rw [iteratedDeriv, hcomp, ← iteratedFDerivWithin_of_isOpen m hLV_open hsLV,
    L.iteratedFDerivWithin_comp_right hgm hU.uniqueDiffOn hLV_open.uniqueDiffOn hsLV le_rfl]
  simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul,
    ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDerivWithin_of_isOpen m hU (hray s hs)]

private theorem taylor_remainder_01 :
    ∀ (N : ℕ) {ψ : ℝ → ℝ}, ContDiffOn ℝ ∞ ψ (Set.Ioo (-2 : ℝ) 2) →
      ∀ {K : ℝ}, 0 ≤ K →
      (∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (N + 1) ψ s| ≤ K) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        |ψ t - ∑ m ∈ Finset.range (N + 1), (iteratedDeriv m ψ 0 / (m.factorial : ℝ)) * t ^ m| ≤
          K / ((N + 1).factorial : ℝ) * t ^ (N + 1)
  | 0, ψ, hψ, K, _, hbound, t, ht => by
    have hIcc : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-2 : ℝ) 2 := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hderiv : ∀ s ∈ Set.Ico (0 : ℝ) 1,
        HasDerivWithinAt ψ (deriv ψ s) (Set.Ici s) s := by
      intro s hs
      have hs_open : s ∈ Set.Ioo (-2 : ℝ) 2 := hIcc ⟨hs.1, hs.2.le⟩
      exact (((hψ.contDiffAt (isOpen_Ioo.mem_nhds hs_open)).differentiableAt
        (by simp)).hasDerivAt).hasDerivWithinAt
    have hcont : ContinuousOn ψ (Set.Icc (0 : ℝ) 1) := hψ.continuousOn.mono hIcc
    have hb1 : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖deriv ψ s‖ ≤ K := by
      intro s hs
      simpa [Real.norm_eq_abs] using hbound s ⟨hs.1, hs.2.le⟩
    have hseg := norm_image_sub_le_of_norm_deriv_right_le_segment hcont hderiv hb1 t ht
    simpa [Real.norm_eq_abs] using hseg
  | N + 1, ψ, hψ, K, hK, hbound, t, ht => by
    have hIcc : Set.Icc (0 : ℝ) 1 ⊆ Set.Ioo (-2 : ℝ) 2 := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hψ'_cd : ContDiffOn ℝ ∞ (deriv ψ) (Set.Ioo (-2 : ℝ) 2) := by
      have heq : deriv ψ = fun x => fderiv ℝ ψ x 1 := by
        ext x
        rfl
      rw [heq]
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.comp_contDiffOn
        (hψ.fderiv_of_isOpen isOpen_Ioo (by simp))
    have hbound' : ∀ s ∈ Set.Icc (0 : ℝ) 1, |iteratedDeriv (N + 1) (deriv ψ) s| ≤ K := by
      intro s hs
      rw [← iteratedDeriv_succ']
      exact hbound s hs
    have ih := taylor_remainder_01 N hψ'_cd hK hbound'
    let R : ℝ → ℝ := fun s =>
      ψ s - ∑ m ∈ Finset.range (N + 2), (iteratedDeriv m ψ 0 / (m.factorial : ℝ)) * s ^ m
    let R' : ℝ → ℝ := fun s =>
      deriv ψ s -
        ∑ m ∈ Finset.range (N + 1), (iteratedDeriv m (deriv ψ) 0 / (m.factorial : ℝ)) * s ^ m
    let B : ℝ → ℝ := fun s => K / ((N + 2).factorial : ℝ) * s ^ (N + 2)
    let B' : ℝ → ℝ := fun s => K / ((N + 1).factorial : ℝ) * s ^ (N + 1)
    have hR_deriv : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivAt R (R' s) s := by
      intro s hs
      have hs_open : s ∈ Set.Ioo (-2 : ℝ) 2 := hIcc hs
      have hdψ : HasDerivAt ψ (deriv ψ s) s :=
        ((hψ.contDiffAt (isOpen_Ioo.mem_nhds hs_open)).differentiableAt (by simp)).hasDerivAt
      have hpoly : HasDerivAt
          (fun u : ℝ =>
            ∑ m ∈ Finset.range (N + 2), (iteratedDeriv m ψ 0 / (m.factorial : ℝ)) * u ^ m)
          (∑ m ∈ Finset.range (N + 1),
            (iteratedDeriv m (deriv ψ) 0 / (m.factorial : ℝ)) * s ^ m) s := by
        have hsum_eq :
            (fun u : ℝ =>
              ∑ m ∈ Finset.range (N + 2), (iteratedDeriv m ψ 0 / (m.factorial : ℝ)) * u ^ m) =
            (fun u : ℝ => ψ 0 + ∑ m ∈ Finset.range (N + 1),
              (iteratedDeriv (m + 1) ψ 0 / ((m + 1).factorial : ℝ)) * u ^ (m + 1)) := by
          ext u
          rw [Finset.sum_range_succ']
          simp [add_comm]
        rw [hsum_eq]
        have hterm : ∀ m ∈ Finset.range (N + 1),
            HasDerivAt
              (fun u : ℝ =>
                (iteratedDeriv (m + 1) ψ 0 / ((m + 1).factorial : ℝ)) * u ^ (m + 1))
              ((iteratedDeriv m (deriv ψ) 0 / (m.factorial : ℝ)) * s ^ m) s := by
          intro m _
          have hd_pow : HasDerivAt (fun u : ℝ => u ^ (m + 1))
              (((m + 1 : ℕ) : ℝ) * s ^ m) s := by
            simpa using hasDerivAt_pow (m + 1) s
          have hd_mul := hd_pow.const_mul (iteratedDeriv (m + 1) ψ 0 / ((m + 1).factorial : ℝ))
          refine hd_mul.congr_deriv ?_
          rw [iteratedDeriv_succ', Nat.factorial_succ, Nat.cast_mul]
          have hm1_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
          have hmf_ne : (m.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
          field_simp [hm1_ne, hmf_ne]
        simpa using (HasDerivAt.sum hterm).const_add (ψ 0)
      exact hdψ.sub hpoly
    have hR_cont : ContinuousOn R (Set.Icc (0 : ℝ) 1) :=
      fun s hs => (hR_deriv s hs).continuousAt.continuousWithinAt
    have hR_right : ∀ s ∈ Set.Ico (0 : ℝ) 1, HasDerivWithinAt R (R' s) (Set.Ici s) s :=
      fun s hs => (hR_deriv s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt
    have hR0 : ‖R 0‖ ≤ B 0 := by
      have h0 : R 0 = 0 := by
        dsimp [R]
        rw [Finset.sum_range_succ']
        simp
      have hB0 : B 0 = 0 := by simp [B]
      simp [h0, hB0]
    have hB_deriv : ∀ s : ℝ, HasDerivAt B (B' s) s := by
      intro s
      have hd_pow : HasDerivAt (fun u : ℝ => u ^ (N + 2))
          (((N + 2 : ℕ) : ℝ) * s ^ (N + 1)) s := by
        simpa using hasDerivAt_pow (N + 2) s
      have hd_mul := hd_pow.const_mul (K / ((N + 2).factorial : ℝ))
      refine hd_mul.congr_deriv ?_
      dsimp [B']
      rw [Nat.factorial_succ, Nat.cast_mul]
      have hN2_ne : ((N + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN1f_ne : ((N + 1).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      field_simp [hN2_ne, hN1f_ne]
    have hR'_le : ∀ s ∈ Set.Ico (0 : ℝ) 1, ‖R' s‖ ≤ B' s := by
      intro s hs
      simpa [Real.norm_eq_abs, R', B'] using ih s ⟨hs.1, hs.2.le⟩
    have hres := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      hR_cont hR_right hR0 hB_deriv hR'_le ht
    simpa [Real.norm_eq_abs, R, B] using hres

private theorem finiteDimensional_continuousMultilinearMap (k : ℕ) :
    ∀ m : ℕ, FiniteDimensional ℝ ((Cn k)[×m]→L[ℝ] ℝ)
  | 0 =>
    Module.Finite.equiv (continuousMultilinearCurryFin0 ℝ (Cn k) ℝ).symm.toLinearEquiv
  | m + 1 => by
    have : FiniteDimensional ℝ ((Cn k)[×m]→L[ℝ] ℝ) :=
      finiteDimensional_continuousMultilinearMap k m
    exact Module.Finite.equiv
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (m + 1) => Cn k) ℝ).symm.toLinearEquiv

private theorem iteratedFDeriv_const_zero_fn (k : ℕ) :
    ∀ m : ℕ, iteratedFDeriv ℝ m (fun _ : Cn k => (0 : ℝ)) = 0
  | 0 => by
    ext x v
    simp
  | m + 1 => by
    ext x v
    rw [iteratedFDeriv_succ_apply_left, iteratedFDeriv_const_zero_fn k m]
    simp

private abbrev JetSpace (k M : ℕ) : Type :=
  ∀ j : Fin M, (Cn k)[×(j.1 + 1)]→L[ℝ] ℝ

private def IsSymJet {k M : ℕ} (L : JetSpace k M) : Prop :=
  ∀ (j : Fin M) (v : Fin (j.1 + 1) → Cn k) (σ : Equiv.Perm (Fin (j.1 + 1))),
    L j (v ∘ σ) = L j v

private noncomputable def jetPoly {k M : ℕ} (L : JetSpace k M) (ζ : Cn k) : ℝ :=
  ∑ j : Fin M, ((j.1 + 1).factorial : ℝ)⁻¹ * L j (fun _ => ζ)

private noncomputable def jetSupNorm {k M : ℕ} (L : JetSpace k M) : ℝ :=
  sSup ((fun ζ : Cn k => |jetPoly L ζ|) '' Metric.closedBall 0 1)

private theorem exists_symJet_lower_bound {k M : ℕ}
    (hne : {L : JetSpace k M | IsSymJet L ∧ (∑ j : Fin M, ‖L j‖) = 1}.Nonempty) :
    ∃ κ : ℝ, 0 < κ ∧
      ∀ L : JetSpace k M, IsSymJet L → (∑ j : Fin M, ‖L j‖) = 1 →
        κ ≤ jetSupNorm L := by
  have : ∀ j : Fin M, FiniteDimensional ℝ ((Cn k)[×(j.1 + 1)]→L[ℝ] ℝ) :=
    fun j => finiteDimensional_continuousMultilinearMap k (j.1 + 1)
  have : FiniteDimensional ℝ (JetSpace k M) := inferInstance
  have : ProperSpace (JetSpace k M) := FiniteDimensional.proper ℝ (JetSpace k M)
  have : ProperSpace (Cn k) := FiniteDimensional.proper ℂ (Cn k)
  let S : Set (JetSpace k M) := {L | IsSymJet L ∧ (∑ j : Fin M, ‖L j‖) = 1}
  have hS_closed : IsClosed S := by
    have hsym_closed : IsClosed {L : JetSpace k M | IsSymJet L} := by
      have heq : {L : JetSpace k M | IsSymJet L} =
          ⋂ (j : Fin M) (v : Fin (j.1 + 1) → Cn k) (σ : Equiv.Perm (Fin (j.1 + 1))),
            {L : JetSpace k M | L j (v ∘ σ) = L j v} := by
        ext L
        simp [IsSymJet]
      rw [heq]
      refine isClosed_iInter fun j => isClosed_iInter fun v => isClosed_iInter fun σ => ?_
      exact isClosed_eq
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j.1 + 1) => Cn k) ℝ (v ∘ σ)).continuous.comp
          (continuous_apply j))
        ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin (j.1 + 1) => Cn k) ℝ v).continuous.comp
          (continuous_apply j))
    have hsum_closed : IsClosed {L : JetSpace k M | (∑ j : Fin M, ‖L j‖) = 1} :=
      isClosed_eq (continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).norm)
        continuous_const
    exact hsym_closed.inter hsum_closed
  have hS_compact : IsCompact S := by
    refine (isCompact_closedBall (0 : JetSpace k M) 1).of_isClosed_subset hS_closed ?_
    intro L hL
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro j
    rw [← hL.2]
    exact Finset.single_le_sum (fun i _ => norm_nonneg (L i)) (Finset.mem_univ j)
  have hball_ne : (Metric.closedBall (0 : Cn k) 1).Nonempty :=
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩
  have hball_compact : IsCompact (Metric.closedBall (0 : Cn k) 1) :=
    isCompact_closedBall (0 : Cn k) 1
  have hpoly_cont : ∀ L : JetSpace k M, Continuous (jetPoly L) := by
    intro L
    refine continuous_finsetSum Finset.univ fun j _ => continuous_const.mul ?_
    exact (L j).cont.comp (continuous_pi fun _ => continuous_id)
  have himg_bdd : ∀ L : JetSpace k M,
      BddAbove ((fun ζ : Cn k => |jetPoly L ζ|) '' Metric.closedBall 0 1) :=
    fun L => (hball_compact.image (hpoly_cont L).abs).bddAbove
  have hsup_cont : Continuous (jetSupNorm (k := k) (M := M)) := by
    rw [Metric.continuous_iff]
    intro L₁ ε hε
    refine ⟨ε / (M + 1 : ℝ), div_pos hε (by positivity), fun L₂ hdist => ?_⟩
    have hpoint : ∀ L_a L_b : JetSpace k M,
        jetSupNorm L_a ≤ jetSupNorm L_b + (M : ℝ) * ‖L_a - L_b‖ := by
      intro L_a L_b
      refine csSup_le (hball_ne.image _) ?_
      rintro _ ⟨ζ, hζ, rfl⟩
      have hζ1 : ‖ζ‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hζ
      have hle_b : |jetPoly L_b ζ| ≤ jetSupNorm L_b :=
        le_csSup (himg_bdd L_b) ⟨ζ, hζ, rfl⟩
      have hdiff : |jetPoly L_a ζ - jetPoly L_b ζ| ≤ (M : ℝ) * ‖L_a - L_b‖ := by
        have hsub : jetPoly L_a ζ - jetPoly L_b ζ =
            ∑ j : Fin M, ((j.1 + 1).factorial : ℝ)⁻¹ * (L_a j - L_b j) (fun _ => ζ) := by
          simp only [jetPoly, ← Finset.sum_sub_distrib, sub_apply, mul_sub]
        rw [hsub, ← Real.norm_eq_abs]
        refine (norm_sum_le Finset.univ _).trans ?_
        have hterm : ∀ j ∈ (Finset.univ : Finset (Fin M)),
            ‖((j.1 + 1).factorial : ℝ)⁻¹ * (L_a j - L_b j) (fun _ => ζ)‖ ≤ ‖L_a - L_b‖ := by
          intro j _
          rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
          have h1 : (((j.1 + 1).factorial : ℝ))⁻¹ ≤ 1 := by
            refine inv_le_one_of_one_le₀ ?_
            exact_mod_cast Nat.factorial_pos (j.1 + 1)
          have h2 : ‖(L_a j - L_b j) (fun _ => ζ)‖ ≤ ‖L_a - L_b‖ := by
            calc ‖(L_a j - L_b j) (fun _ => ζ)‖
                ≤ ‖L_a j - L_b j‖ * ∏ _ : Fin (j.1 + 1), ‖ζ‖ :=
                  (L_a j - L_b j).le_opNorm (fun _ => ζ)
              _ ≤ ‖L_a j - L_b j‖ * 1 := by
                  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
                  simpa using pow_le_one₀ (norm_nonneg ζ) hζ1 (n := j.1 + 1)
              _ = ‖(L_a - L_b) j‖ := by rw [mul_one]; rfl
              _ ≤ ‖L_a - L_b‖ := norm_le_pi_norm (L_a - L_b) j
          calc (((j.1 + 1).factorial : ℝ))⁻¹ * ‖(L_a j - L_b j) (fun _ => ζ)‖
              ≤ 1 * ‖L_a - L_b‖ :=
                mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
            _ = ‖L_a - L_b‖ := one_mul _
        simpa using Finset.sum_le_sum hterm
      have htri : |jetPoly L_a ζ| ≤ |jetPoly L_b ζ| + |jetPoly L_a ζ - jetPoly L_b ζ| := by
        have := abs_add_le (jetPoly L_b ζ) (jetPoly L_a ζ - jetPoly L_b ζ)
        ring_nf at this ⊢
        exact this
      linarith
    have h1 := hpoint L₂ L₁
    have h2 := hpoint L₁ L₂
    rw [norm_sub_rev L₁ L₂, ← dist_eq_norm] at h2
    rw [← dist_eq_norm] at h1
    have hM_lt : (M : ℝ) * dist L₂ L₁ < ε := by
      calc (M : ℝ) * dist L₂ L₁
          ≤ (M + 1 : ℝ) * dist L₂ L₁ :=
            mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (M + 1 : ℝ) * (ε / (M + 1 : ℝ)) :=
            mul_lt_mul_of_pos_left hdist (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  obtain ⟨L₀, hL₀S, hL₀_min⟩ := hS_compact.exists_isMinOn hne hsup_cont.continuousOn
  refine ⟨jetSupNorm L₀, ?_, fun L hsym hsum => hL₀_min ⟨hsym, hsum⟩⟩
  have hnonneg : 0 ≤ jetSupNorm L₀ :=
    (abs_nonneg (jetPoly L₀ 0)).trans
      (le_csSup (himg_bdd L₀) ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩)
  refine lt_of_le_of_ne hnonneg fun hzero => ?_
  have hzero' : jetSupNorm L₀ = 0 := hzero.symm
  have hP0_ball : ∀ ζ ∈ Metric.closedBall (0 : Cn k) 1, jetPoly L₀ ζ = 0 := by
    intro ζ hζ
    have hle : |jetPoly L₀ ζ| ≤ 0 :=
      hzero' ▸ le_csSup (himg_bdd L₀) ⟨ζ, hζ, rfl⟩
    exact abs_eq_zero.mp (le_antisymm hle (abs_nonneg _))
  have hdiag0 : ∀ (j₀ : Fin M) (x : Cn k), L₀ j₀ (fun _ => x) = 0 := by
    intro j₀ x
    let r : ℝ := ‖x‖ + 1
    have hr_pos : 0 < r := by positivity
    let η : Cn k := r⁻¹ • x
    have hη_norm : ‖η‖ < 1 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le), inv_mul_eq_div,
        div_lt_one hr_pos]
      linarith
    have hev0 : (fun t : ℝ => jetPoly L₀ (t • η)) =ᶠ[𝓝 (0 : ℝ)] (fun _ => (0 : ℝ)) := by
      filter_upwards [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)]
        with t ht
      apply hP0_ball
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs]
      have ht1 : |t| < 1 := abs_lt.mpr ht
      exact (mul_le_mul ht1.le hη_norm.le (norm_nonneg η) zero_le_one).trans_eq (one_mul 1)
    have hpoly_t : (fun t : ℝ => jetPoly L₀ (t • η)) =
        fun t : ℝ => ∑ j : Fin M,
          (((j.1 + 1).factorial : ℝ)⁻¹ * L₀ j (fun _ => η)) * t ^ (j.1 + 1) := by
      ext t
      simp only [jetPoly]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsmul : L₀ j (fun _ : Fin (j.1 + 1) => t • η) =
          t ^ (j.1 + 1) * L₀ j (fun _ => η) := by
        simpa using (L₀ j).map_smul_univ (fun _ => t) (fun _ => η)
      rw [hsmul]
      ring
    have hderiv0 : iteratedDeriv (j₀.1 + 1) (fun t : ℝ => jetPoly L₀ (t • η)) 0 = 0 := by
      rw [hev0.iteratedDeriv_eq (j₀.1 + 1)]
      simp
    rw [hpoly_t] at hderiv0
    have hsum_deriv :
        iteratedDeriv (j₀.1 + 1)
          (fun t : ℝ => ∑ j : Fin M,
            (((j.1 + 1).factorial : ℝ)⁻¹ * L₀ j (fun _ => η)) * t ^ (j.1 + 1)) 0 =
        L₀ j₀ (fun _ => η) := by
      rw [iteratedDeriv_fun_sum (fun j _ =>
        contDiffAt_const.mul (contDiffAt_id.pow (j.1 + 1)))]
      have hterm : ∀ j : Fin M,
          iteratedDeriv (j₀.1 + 1)
            (fun t : ℝ =>
              (((j.1 + 1).factorial : ℝ)⁻¹ * L₀ j (fun _ => η)) * t ^ (j.1 + 1)) 0 =
          if j = j₀ then L₀ j₀ (fun _ => η) else 0 := by
        intro j
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_pow_zero]
        by_cases hjj : j = j₀
        · subst hjj
          simp only [↓reduceIte]
          have hf_ne : ((j.1 + 1).factorial : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
          field_simp [hf_ne]
        · have hval_ne : j₀.1 ≠ j.1 := fun heq => hjj (Fin.ext heq.symm)
          simp [hjj, hval_ne]
      simp [hterm]
    have hη0 : L₀ j₀ (fun _ => η) = 0 := hsum_deriv.symm.trans hderiv0
    have hx_eq : x = r • η := by
      simp [η, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    rw [hx_eq]
    have hsmul : L₀ j₀ (fun _ : Fin (j₀.1 + 1) => r • η) =
        r ^ (j₀.1 + 1) * L₀ j₀ (fun _ => η) := by
      simpa using (L₀ j₀).map_smul_univ (fun _ => r) (fun _ => η)
    rw [hsmul, hη0, mul_zero]
  have hL₀_zero : ∀ j₀ : Fin M, L₀ j₀ = 0 := by
    intro j₀
    ext v
    have hdiag_fn : (fun x : Cn k => L₀ j₀ (fun _ => x)) = fun _ => (0 : ℝ) :=
      funext (hdiag0 j₀)
    have hpol := (L₀ j₀).iteratedFDeriv_comp_diagonal 0 v
    rw [hdiag_fn, iteratedFDeriv_const_zero_fn k (j₀.1 + 1)] at hpol
    change (0 : ℝ) = ∑ σ : Equiv.Perm (Fin (j₀.1 + 1)), L₀ j₀ (fun i => v (σ i)) at hpol
    have hsym_sum : (∑ σ : Equiv.Perm (Fin (j₀.1 + 1)), L₀ j₀ (fun i => v (σ i))) =
        ((j₀.1 + 1).factorial : ℝ) * L₀ j₀ v := by
      have hall : ∀ σ : Equiv.Perm (Fin (j₀.1 + 1)), L₀ j₀ (fun i => v (σ i)) = L₀ j₀ v :=
        fun σ => hL₀S.1 j₀ v σ
      simp [hall, Fintype.card_perm]
    rw [hsym_sum] at hpol
    have hf_ne : ((j₀.1 + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact (mul_eq_zero.mp hpol.symm).resolve_left hf_ne
  have hsum0 : (∑ j : Fin M, ‖L₀ j‖) = 0 := by simp [hL₀_zero]
  linarith [hL₀S.2]

/-! ### Stage 2: Jointly smooth boundary graph defining functions and positive-maximum bound -/

private lemma conj_mul_self_eq_norm_sq (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [← Complex.normSq_eq_norm_sq]
  apply Complex.ext
  · simp [Complex.normSq_apply]
  · simp
    ring

private lemma norm_sq_ortho_add {n : ℕ} {u ν : Cn n} (hν : ‖ν‖ = 1) (hu : ⟪ν, u⟫_ℂ = 0) (c : ℂ) :
    ‖u + c • ν‖ ^ 2 = ‖u‖ ^ 2 + ‖c‖ ^ 2 := by
  have h_lhs : (⟪u + c • ν, u + c • ν⟫_ℂ).re = ‖u + c • ν‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h_u : (⟪u, u⟫_ℂ).re = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have h_cν : (⟪c • ν, c • ν⟫_ℂ).re = ‖c‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, norm_smul, hν, mul_one]
    norm_cast
  have h_uν : ⟪u, c • ν⟫_ℂ = 0 := by
    rw [inner_smul_right, ← inner_conj_symm u ν, hu, map_zero, mul_zero]
  have h_νu : ⟪c • ν, u⟫_ℂ = 0 := by
    rw [inner_smul_left, hu, mul_zero]
  rw [← h_lhs, inner_add_left, inner_add_right, inner_add_right, h_uν, h_νu,
    add_zero, zero_add, Complex.add_re, h_u, h_cν]

private theorem contDiffOn_implicit_of_unique_root
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {W : Set E} (hW_open : IsOpen W) {δ₀ : ℝ}
    {Ω₀ : Set (E × ℝ)} (hΩ₀_open : IsOpen Ω₀)
    {H : E × ℝ → ℝ} (hH_cd : ContDiffOn ℝ ∞ H Ω₀)
    {g : E → ℝ}
    (hg_mem : ∀ x ∈ W, g x ∈ Set.Ioo (-δ₀) δ₀)
    (hg_Ω₀ : ∀ x ∈ W, (x, g x) ∈ Ω₀)
    (hg_zero : ∀ x ∈ W, H (x, g x) = 0)
    (hg_unique : ∀ x ∈ W, ∀ s ∈ Set.Ioo (-δ₀) δ₀, H (x, s) = 0 → s = g x)
    (hg_deriv_ne : ∀ x ∈ W, fderiv ℝ H (x, g x) (0, 1) ≠ 0) :
    ContDiffOn ℝ ∞ g W := by
  intro x₀ hx₀
  refine ContDiffAt.contDiffWithinAt ?_
  let s₀ : ℝ := g x₀
  have hs₀ : s₀ ∈ Set.Ioo (-δ₀) δ₀ := hg_mem x₀ hx₀
  have hs₀_zero : H (x₀, s₀) = 0 := hg_zero x₀ hx₀
  have hmem_Ω₀ : (x₀, s₀) ∈ Ω₀ := hg_Ω₀ x₀ hx₀
  let Φ : E × ℝ → E × ℝ := fun y => (y.1, H y)
  have hH_cdAt : ContDiffAt ℝ ∞ H (x₀, s₀) :=
    hH_cd.contDiffAt (hΩ₀_open.mem_nhds hmem_Ω₀)
  have hΦ_cdAt : ContDiffAt ℝ ∞ Φ (x₀, s₀) := contDiffAt_fst.prodMk hH_cdAt
  let L_H : (E × ℝ) →L[ℝ] ℝ := fderiv ℝ H (x₀, s₀)
  let A : E →L[ℝ] ℝ := L_H.comp (ContinuousLinearMap.inl ℝ E ℝ)
  let b : ℝ := L_H (0, 1)
  have hb_ne : b ≠ 0 := hg_deriv_ne x₀ hx₀
  have hLH_apply : ∀ v : E × ℝ, L_H v = A v.1 + v.2 * b := by
    intro v
    have hv : v = ContinuousLinearMap.inl ℝ E ℝ v.1 + v.2 • ((0 : E), (1 : ℝ)) := by
      ext <;> simp
    conv_lhs => rw [hv]
    rw [map_add, map_smul, smul_eq_mul]
    rfl
  let Φ'_clm : (E × ℝ) →L[ℝ] (E × ℝ) :=
    (ContinuousLinearMap.fst ℝ E ℝ).prod L_H
  let ψ_inv : (E × ℝ) →L[ℝ] (E × ℝ) :=
    (ContinuousLinearMap.fst ℝ E ℝ).prod
      (b⁻¹ • (ContinuousLinearMap.snd ℝ E ℝ - A.comp (ContinuousLinearMap.fst ℝ E ℝ)))
  let Φ'_equiv : (E × ℝ) ≃L[ℝ] (E × ℝ) :=
    { toLinearEquiv :=
        { toFun := Φ'_clm
          map_add' := Φ'_clm.map_add
          map_smul' := Φ'_clm.map_smul
          invFun := ψ_inv
          left_inv := fun v => by
            apply Prod.ext
            · simp [Φ'_clm, ψ_inv]
            · simp only [Φ'_clm, ψ_inv, ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.coe_fst', smul_apply,
                sub_apply, ContinuousLinearMap.coe_snd',
                ContinuousLinearMap.comp_apply, hLH_apply, smul_eq_mul]
              have hring : b⁻¹ * (A v.1 + v.2 * b - A v.1) = (b⁻¹ * b) * v.2 := by ring
              rw [hring, inv_mul_cancel₀ hb_ne, one_mul]
          right_inv := fun y => by
            apply Prod.ext
            · simp [Φ'_clm, ψ_inv]
            · simp only [Φ'_clm, ψ_inv, ContinuousLinearMap.prod_apply,
                ContinuousLinearMap.coe_fst', smul_apply,
                sub_apply, ContinuousLinearMap.coe_snd',
                ContinuousLinearMap.comp_apply, hLH_apply, smul_eq_mul]
              have hring : A y.1 + b⁻¹ * (y.2 - A y.1) * b = A y.1 + (b⁻¹ * b) * (y.2 - A y.1) := by
                ring
              rw [hring, inv_mul_cancel₀ hb_ne, one_mul, add_sub_cancel] }
      continuous_toFun := Φ'_clm.continuous
      continuous_invFun := ψ_inv.continuous }
  have hcoe_equiv : (Φ'_equiv : (E × ℝ) →L[ℝ] (E × ℝ)) = Φ'_clm :=
    ContinuousLinearMap.ext fun _ => rfl
  have hΦ_strict : HasStrictFDerivAt Φ (Φ'_equiv : (E × ℝ) →L[ℝ] (E × ℝ)) (x₀, s₀) := by
    rw [hcoe_equiv]
    exact hasStrictFDerivAt_fst.prodMk (hH_cdAt.hasStrictFDerivAt (by simp))
  let f_loc := hΦ_strict.toOpenPartialHomeomorph Φ
  have hΦ_pt : Φ (x₀, s₀) = (x₀, 0) := by simp [Φ, hs₀_zero]
  have ha_tgt : (x₀, (0 : ℝ)) ∈ f_loc.target := by
    simpa [f_loc, hΦ_pt] using hΦ_strict.image_mem_toOpenPartialHomeomorph_target
  have hsymm_pt : f_loc.symm (x₀, 0) = (x₀, s₀) := by
    have h1 : f_loc.symm (Φ (x₀, s₀)) = (x₀, s₀) := hΦ_strict.localInverse_apply_image
    rwa [hΦ_pt] at h1
  have hf_symm_cd : ContDiffAt ℝ ∞ f_loc.symm (x₀, 0) := by
    refine f_loc.contDiffAt_symm (f₀' := Φ'_equiv) ha_tgt ?_ ?_
    · rw [hsymm_pt]
      exact hΦ_strict.hasFDerivAt
    · rw [hsymm_pt]
      exact hΦ_cdAt
  have hcomp_cd : ContDiffAt ℝ ∞ (fun x : E => (f_loc.symm (x, 0)).2) x₀ := by
    have h1 : ContDiffAt ℝ ∞ (fun x : E => f_loc.symm (x, 0)) x₀ :=
      hf_symm_cd.comp x₀ (ContinuousLinearMap.inl ℝ E ℝ).contDiff.contDiffAt
    exact (ContinuousLinearMap.snd ℝ E ℝ).contDiff.contDiffAt.comp x₀ h1
  refine hcomp_cd.congr_of_eventuallyEq ?_
  have hev_rinv : ∀ᶠ y in 𝓝 (x₀, (0 : ℝ)), Φ (f_loc.symm y) = y := by
    have h1 : ∀ᶠ y in 𝓝 (Φ (x₀, s₀)), Φ (f_loc.symm y) = y := hΦ_strict.eventually_right_inverse
    rwa [hΦ_pt] at h1
  have htend : Filter.Tendsto f_loc.symm (𝓝 (x₀, (0 : ℝ))) (𝓝 (x₀, s₀)) := by
    have h1 : Filter.Tendsto f_loc.symm (𝓝 (Φ (x₀, s₀))) (𝓝 (x₀, s₀)) :=
      hΦ_strict.localInverse_tendsto
    rwa [hΦ_pt] at h1
  have hev_dom : ∀ᶠ y in 𝓝 (x₀, (0 : ℝ)), f_loc.symm y ∈ W ×ˢ Set.Ioo (-δ₀) δ₀ :=
    htend.eventually ((hW_open.prod isOpen_Ioo).mem_nhds ⟨hx₀, hs₀⟩)
  have hinl_cont : ContinuousAt (fun x : E => (x, (0 : ℝ))) x₀ :=
    (ContinuousLinearMap.inl ℝ E ℝ).continuous.continuousAt
  filter_upwards [hW_open.mem_nhds hx₀, hinl_cont.eventually hev_rinv,
    hinl_cont.eventually hev_dom] with x hx hrinv hdom
  have hpair : (x, (f_loc.symm (x, 0)).2) = f_loc.symm (x, 0) :=
    Prod.ext (congr_arg Prod.fst hrinv).symm rfl
  have hH_x : H (x, (f_loc.symm (x, 0)).2) = 0 := by
    rw [hpair]
    exact congr_arg Prod.snd hrinv
  exact (hg_unique x hx (f_loc.symm (x, 0)).2 hdom.2 hH_x).symm

private noncomputable def boundaryGraphRho {n : ℕ} (Ω : Set (Cn n))
    (g_aux : Cn n × Cn n → ℝ) (p z : Cn n) : ℝ :=
  (⟪outwardUnitNormal Ω p, z - p⟫_ℂ).re - g_aux (p, z - p)

private theorem exists_boundary_graph_aux {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω) :
    ∃ (R₁ δ₁ : ℝ) (U_fr : Set (Cn n)) (g_aux : Cn n × Cn n → ℝ),
      0 < R₁ ∧ 3 * R₁ < δ₁ ∧
      IsOpen U_fr ∧ frontier Ω ⊆ U_fr ∧
      (∀ p ∈ frontier Ω, ‖outwardUnitNormal Ω p‖ = 1 ∧
        ⟪outwardUnitNormal Ω p, outwardUnitNormal Ω p⟫_ℂ = 1) ∧
      ContDiffOn ℝ ∞ g_aux (U_fr ×ˢ Metric.ball (0 : Cn n) δ₁) ∧
      (∀ p ∈ frontier Ω, g_aux (p, 0) = 0 ∧
        fderiv ℝ (fun w : Cn n => g_aux (p, w)) 0 = 0) ∧
      (∀ p ∈ U_fr, ∀ w ∈ Metric.ball (0 : Cn n) δ₁, ∀ t : ℝ,
        w + (t : ℂ) • outwardUnitNormal Ω p ∈ Metric.ball (0 : Cn n) δ₁ →
        g_aux (p, w + (t : ℂ) • outwardUnitNormal Ω p) = g_aux (p, w)) ∧
      ContDiffOn ℝ ∞
        (fun pw : Cn n × Cn n => boundaryGraphRho Ω g_aux pw.1 (pw.1 + pw.2))
        (U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)) ∧
      (∀ p ∈ frontier Ω,
        ContDiffOn ℝ ∞ (boundaryGraphRho Ω g_aux p) (Metric.ball p (3 * R₁)) ∧
        (∀ u : Cn n, fderiv ℝ (boundaryGraphRho Ω g_aux p) p u =
          (⟪outwardUnitNormal Ω p, u⟫_ℂ).re) ∧
        (∀ z ∈ Metric.ball p (3 * R₁),
          z ∈ Ω ↔ boundaryGraphRho Ω g_aux p z < 0)) := by
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded_isDomain hn hb hD
  have hfr_compact : IsCompact (frontier Ω) := isCompact_frontier_of_isBounded hb
  obtain ⟨r₀, hr₀, hd_cd, hd_grad, hd_ray, -⟩ :=
    Cited.signedDist_contDiff hn (⊤ : ℕ∞) le_top Ω hb hD (hs.hasCkBoundary_enat ⊤)
  let d : Cn n → ℝ := signedDist Ω
  let ν : Cn n → Cn n := outwardUnitNormal Ω
  have hν_eq : ν = realLinearToVecCLM ∘ fderiv ℝ d := by
    ext x j
    simp [ν, outwardUnitNormal, realGrad, d]
  have hν_cd : ContDiffOn ℝ ∞ ν (tubularNbhd Ω r₀) := by
    rw [hν_eq]
    exact realLinearToVecCLM.contDiff.comp_contDiffOn
      (hd_cd.fderiv_of_isOpen (isOpen_tubularNbhd Ω r₀) (by simp))
  have hν_norm : ∀ p ∈ tubularNbhd Ω r₀, ‖ν p‖ = 1 := fun p hp => hd_grad p hp
  have hν_inner : ∀ p ∈ tubularNbhd Ω r₀, ⟪ν p, ν p⟫_ℂ = 1 := by
    intro p hp
    rw [inner_self_eq_norm_sq_to_K, hν_norm p hp]
    simp
  let Ω₀ : Set ((Cn n × Cn n) × ℝ) :=
    (tubularNbhd Ω (r₀ / 4) ×ˢ Metric.ball (0 : Cn n) (r₀ / 8)) ×ˢ Set.Ioo (-r₀ / 4) (r₀ / 4)
  have hΩ₀_open : IsOpen Ω₀ :=
    ((isOpen_tubularNbhd Ω (r₀ / 4)).prod Metric.isOpen_ball).prod isOpen_Ioo
  have htub4_sub : tubularNbhd Ω (r₀ / 4) ⊆ tubularNbhd Ω r₀ := by
    intro x hx
    rw [mem_tubularNbhd_iff] at hx ⊢
    exact ⟨hx.1, hx.2.trans (by linarith)⟩
  let Ψ : (Cn n × Cn n) × ℝ → Cn n :=
    fun x => x.1.1 + (x.1.2 - (((⟪ν x.1.1, x.1.2⟫_ℂ).re : ℝ) : ℂ) • ν x.1.1) +
      (x.2 : ℂ) • ν x.1.1
  have hΨ_cd : ContDiffOn ℝ ∞ Ψ Ω₀ := by
    have hp_cd : ContDiffOn ℝ ∞ (fun x : (Cn n × Cn n) × ℝ => x.1.1) Ω₀ :=
      (contDiff_fst.comp contDiff_fst).contDiffOn
    have hw_cd : ContDiffOn ℝ ∞ (fun x : (Cn n × Cn n) × ℝ => x.1.2) Ω₀ :=
      (contDiff_snd.comp contDiff_fst).contDiffOn
    have hs_cd : ContDiffOn ℝ ∞ (fun x : (Cn n × Cn n) × ℝ => x.2) Ω₀ :=
      contDiff_snd.contDiffOn
    have hνx_cd : ContDiffOn ℝ ∞ (fun x : (Cn n × Cn n) × ℝ => ν x.1.1) Ω₀ :=
      hν_cd.comp hp_cd (fun x hx => htub4_sub hx.1.1)
    have hre_cd : ContDiffOn ℝ ∞ (fun x : (Cn n × Cn n) × ℝ => (⟪ν x.1.1, x.1.2⟫_ℂ).re) Ω₀ :=
      Complex.reCLM.contDiff.comp_contDiffOn (hνx_cd.inner ℂ hw_cd)
    have hΨ_eq : Ψ = fun x =>
        x.1.1 + (x.1.2 - (⟪ν x.1.1, x.1.2⟫_ℂ).re • ν x.1.1) + x.2 • ν x.1.1 := by
      ext x j
      simp [Ψ, Complex.coe_smul]
    rw [hΨ_eq]
    exact (hp_cd.add (hw_cd.sub (hre_cd.smul hνx_cd))).add (hs_cd.smul hνx_cd)
  have hΨ_maps : Set.MapsTo Ψ Ω₀ (tubularNbhd Ω r₀) := by
    intro x hx
    rcases hx with ⟨⟨hp4, hw8⟩, hs4⟩
    have hp0 : x.1.1 ∈ tubularNbhd Ω r₀ := htub4_sub hp4
    have hw_lt : ‖x.1.2‖ < r₀ / 8 := by simpa [Metric.mem_ball] using hw8
    have hs_lt : |x.2| < r₀ / 4 := abs_lt.mpr ⟨by linarith [hs4.1], hs4.2⟩
    have hre_le : |(⟪ν x.1.1, x.1.2⟫_ℂ).re| ≤ ‖x.1.2‖ := by
      calc |(⟪ν x.1.1, x.1.2⟫_ℂ).re|
          ≤ ‖⟪ν x.1.1, x.1.2⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖ν x.1.1‖ * ‖x.1.2‖ := norm_inner_le_norm _ _
        _ = ‖x.1.2‖ := by rw [hν_norm x.1.1 hp0, one_mul]
    have hdist_Ψ : dist (Ψ x) x.1.1 < r₀ / 2 := by
      have hdiff : Ψ x - x.1.1 =
          (x.1.2 - (((⟪ν x.1.1, x.1.2⟫_ℂ).re : ℝ) : ℂ) • ν x.1.1) + (x.2 : ℂ) • ν x.1.1 := by
        dsimp [Ψ]
        abel
      rw [dist_eq_norm, hdiff]
      have hn1 : ‖x.1.2 - (((⟪ν x.1.1, x.1.2⟫_ℂ).re : ℝ) : ℂ) • ν x.1.1‖ ≤ 2 * ‖x.1.2‖ := by
        calc ‖x.1.2 - (((⟪ν x.1.1, x.1.2⟫_ℂ).re : ℝ) : ℂ) • ν x.1.1‖
            ≤ ‖x.1.2‖ + ‖(((⟪ν x.1.1, x.1.2⟫_ℂ).re : ℝ) : ℂ) • ν x.1.1‖ := norm_sub_le _ _
          _ = ‖x.1.2‖ + |(⟪ν x.1.1, x.1.2⟫_ℂ).re| := by
              rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hν_norm x.1.1 hp0, mul_one]
          _ ≤ 2 * ‖x.1.2‖ := by linarith
      have hn2 : ‖(x.2 : ℂ) • ν x.1.1‖ = |x.2| := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hν_norm x.1.1 hp0, mul_one]
      calc ‖(x.1.2 - (((⟪ν x.1.1, x.1.2⟫_ℂ).re : ℝ) : ℂ) • ν x.1.1) + (x.2 : ℂ) • ν x.1.1‖
          ≤ ‖x.1.2 - (((⟪ν x.1.1, x.1.2⟫_ℂ).re : ℝ) : ℂ) • ν x.1.1‖ + ‖(x.2 : ℂ) • ν x.1.1‖ :=
            norm_add_le _ _
        _ < r₀ / 2 := by linarith
    have hb_lip := (Metric.lipschitz_infDist_pt (frontier Ω)).dist_le_mul (Ψ x) x.1.1
    rw [Real.dist_eq, NNReal.coe_one, one_mul] at hb_lip
    have hbd_p : bdist Ω x.1.1 < r₀ / 4 := (mem_tubularNbhd_iff Ω (r₀ / 4) x.1.1).mp hp4 |>.2
    have hbd_Ψ : bdist Ω (Ψ x) < r₀ := by
      have := (abs_le.mp hb_lip).2
      change Metric.infDist (Ψ x) (frontier Ω) - Metric.infDist x.1.1 (frontier Ω) ≤ _ at this
      change bdist Ω (Ψ x) - bdist Ω x.1.1 ≤ dist (Ψ x) x.1.1 at this
      linarith
    exact (mem_tubularNbhd_iff Ω r₀ (Ψ x)).mpr ⟨hfr_ne, hbd_Ψ⟩
  let H : (Cn n × Cn n) × ℝ → ℝ := d ∘ Ψ
  have hH_cd : ContDiffOn ℝ ∞ H Ω₀ := hd_cd.comp hΨ_cd hΨ_maps
  have hΨ_inv : ∀ p ∈ tubularNbhd Ω r₀, ∀ (w : Cn n) (t s : ℝ),
      Ψ ((p, w + (t : ℂ) • ν p), s) = Ψ ((p, w), s) := by
    intro p hp w t s
    have hinner : (⟪ν p, w + (t : ℂ) • ν p⟫_ℂ).re = (⟪ν p, w⟫_ℂ).re + t := by
      rw [inner_add_right, inner_smul_right, hν_inner p hp, mul_one, Complex.add_re,
        Complex.ofReal_re]
    change p + ((w + (t : ℂ) • ν p) - (((⟪ν p, w + (t : ℂ) • ν p⟫_ℂ).re : ℝ) : ℂ) • ν p) +
        (s : ℂ) • ν p =
      p + (w - (((⟪ν p, w⟫_ℂ).re : ℝ) : ℂ) • ν p) + (s : ℂ) • ν p
    rw [hinner, Complex.ofReal_add, add_smul]
    abel
  have hH_inv : ∀ p ∈ tubularNbhd Ω r₀, ∀ (w : Cn n) (t s : ℝ),
      H ((p, w + (t : ℂ) • ν p), s) = H ((p, w), s) :=
    fun p hp w t s => congr_arg d (hΨ_inv p hp w t s)
  have hH_ray : ∀ p ∈ frontier Ω, ∀ s : ℝ, |s| < r₀ → H ((p, 0), s) = s := by
    intro p hp s hs
    have hΨ0 : Ψ ((p, 0), s) = p + (s : ℂ) • ν p := by simp [Ψ]
    change d (Ψ ((p, 0), s)) = s
    rw [hΨ0]
    exact hd_ray p hp s hs
  let dsH : (Cn n × Cn n) × ℝ → ℝ := fun x => fderiv ℝ H x (0, 1)
  have hH_fderiv_cd : ContDiffOn ℝ ∞ (fderiv ℝ H) Ω₀ :=
    hH_cd.fderiv_of_isOpen hΩ₀_open (by simp)
  have hdsH_cont : ContinuousOn dsH Ω₀ :=
    ((ContinuousLinearMap.apply ℝ ℝ ((0 : Cn n × Cn n), (1 : ℝ))).contDiff.comp_contDiffOn
      hH_fderiv_cd).continuousOn
  have hH_hasDeriv_s : ∀ x ∈ Ω₀, HasDerivAt (fun t : ℝ => H (x.1, t)) (dsH x) x.2 := by
    intro x hx
    have hdH : HasFDerivAt H (fderiv ℝ H x) (x.1, x.2) :=
      ((hH_cd.contDiffAt (hΩ₀_open.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hlin : HasDerivAt (fun t : ℝ => (x.1, t)) ((0 : Cn n × Cn n), (1 : ℝ)) x.2 := by
      simpa using (hasFDerivAt_prodMk_right (𝕜 := ℝ) x.1 x.2).hasDerivAt
    exact hdH.comp_hasDerivAt x.2 hlin
  have hdsH_fr : ∀ p ∈ frontier Ω, dsH ((p, 0), 0) = 1 := by
    intro p hp
    have hp0_mem : ((p, (0 : Cn n)), (0 : ℝ)) ∈ Ω₀ := by
      refine ⟨⟨frontier_subset_tubularNbhd (by positivity) hp,
        Metric.mem_ball_self (by positivity)⟩, ?_⟩
      exact ⟨by linarith, by linarith⟩
    have hd1 := (hH_hasDeriv_s ((p, 0), 0) hp0_mem).deriv
    dsimp at hd1
    have hev : (fun t : ℝ => H ((p, 0), t)) =ᶠ[𝓝 (0 : ℝ)] id := by
      filter_upwards [Ioo_mem_nhds (by linarith : -r₀ < 0) hr₀] with t ht
      exact hH_ray p hp t (abs_lt.mpr ht)
    rw [hev.deriv_eq, deriv_id 0] at hd1
    exact hd1.symm
  -- First finite subcover on `frontier Ω` to get `δ₀` and `U₁` with `dsH > 1/2`.
  have hloc1 : ∀ p ∈ frontier Ω, ∃ r : ℝ, 0 < r ∧
      ∀ x ∈ Metric.ball ((p, (0 : Cn n)), (0 : ℝ)) r, x ∈ Ω₀ ∧ 1 / 2 < dsH x := by
    intro p hp
    have hp0_mem : ((p, (0 : Cn n)), (0 : ℝ)) ∈ Ω₀ := by
      refine ⟨⟨frontier_subset_tubularNbhd (by positivity) hp,
        Metric.mem_ball_self (by positivity)⟩, ⟨by linarith, by linarith⟩⟩
    have hgt : (1 / 2 : ℝ) < dsH ((p, 0), 0) := by rw [hdsH_fr p hp]; norm_num
    have hnhds : {x | x ∈ Ω₀ ∧ 1 / 2 < dsH x} ∈ 𝓝 ((p, (0 : Cn n)), (0 : ℝ)) :=
      Filter.inter_mem (hΩ₀_open.mem_nhds hp0_mem)
        ((hdsH_cont.continuousAt (hΩ₀_open.mem_nhds hp0_mem)).preimage_mem_nhds
          (isOpen_Ioi.mem_nhds hgt))
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    exact ⟨r, hr_pos, fun x hx => hball hx⟩
  choose! r₁Of hr₁_pos hr₁_ball using hloc1
  obtain ⟨t₁, ht₁_fr, ht₁_cov⟩ := hfr_compact.elim_nhds_subcover
    (fun p => Metric.ball p (r₁Of p / 2))
    (fun p hp => Metric.ball_mem_nhds p (half_pos (hr₁_pos p hp)))
  have ht₁_ne : t₁.Nonempty := by
    rcases hfr_ne with ⟨p₀, hp₀⟩
    rcases Set.mem_iUnion₂.mp (ht₁_cov hp₀) with ⟨p, hpt, _⟩
    exact ⟨p, hpt⟩
  let δ₀ : ℝ := min (r₀ / 8) (t₁.inf' ht₁_ne (fun p => r₁Of p / 2))
  have hδ₀_pos : 0 < δ₀ := by
    refine lt_min (by positivity) ((Finset.lt_inf'_iff ht₁_ne).mpr fun p hpt => ?_)
    exact half_pos (hr₁_pos p (ht₁_fr p hpt))
  let U₁ : Set (Cn n) := ⋃ p ∈ t₁, Metric.ball p (r₁Of p / 2)
  have hU₁_open : IsOpen U₁ := isOpen_biUnion fun p _ => Metric.isOpen_ball
  have hU₁_prop : ∀ q ∈ U₁, ∀ w ∈ Metric.ball (0 : Cn n) δ₀, ∀ s ∈ Set.Ioo (-δ₀) δ₀,
      ((q, w), s) ∈ Ω₀ ∧ 1 / 2 < dsH ((q, w), s) := by
    intro q hq w hw s hs
    rcases Set.mem_iUnion₂.mp hq with ⟨p, hpt, hqp⟩
    have hp_fr : p ∈ frontier Ω := ht₁_fr p hpt
    have hδ_le_p : δ₀ ≤ r₁Of p / 2 :=
      (min_le_right _ _).trans (Finset.inf'_le (fun p => r₁Of p / 2) hpt)
    have hrp_pos : 0 < r₁Of p := hr₁_pos p hp_fr
    apply hr₁_ball p hp_fr ((q, w), s)
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Prod.dist_eq, max_lt_iff]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · exact (Metric.mem_ball.mp hqp).trans (half_lt_self hrp_pos)
    · exact (Metric.mem_ball.mp hw).trans_le (hδ_le_p.trans (half_lt_self hrp_pos).le)
    · rw [Real.dist_eq, sub_zero]
      exact (abs_lt.mpr hs).trans_le (hδ_le_p.trans (half_lt_self hrp_pos).le)
  -- Second finite subcover on `frontier Ω` to get `δ₁` and `U_fr` with sign change at `±δ₀/2`.
  have hloc2 : ∀ p ∈ frontier Ω, ∃ r : ℝ, 0 < r ∧
      ∀ pw ∈ Metric.ball (p, (0 : Cn n)) r,
        H (pw, -δ₀ / 2) < 0 ∧ 0 < H (pw, δ₀ / 2) := by
    intro p hp
    have hpU₁ : p ∈ U₁ := ht₁_cov hp
    have h_neg_mem : ((p, (0 : Cn n)), -δ₀ / 2) ∈ Ω₀ :=
      (hU₁_prop p hpU₁ 0 (Metric.mem_ball_self hδ₀_pos) (-δ₀ / 2) ⟨by linarith, by linarith⟩).1
    have h_pos_mem : ((p, (0 : Cn n)), δ₀ / 2) ∈ Ω₀ :=
      (hU₁_prop p hpU₁ 0 (Metric.mem_ball_self hδ₀_pos) (δ₀ / 2) ⟨by linarith, by linarith⟩).1
    have hc_neg : ContinuousAt (fun pw : Cn n × Cn n => H (pw, -δ₀ / 2)) (p, 0) := by
      have hcH : ContinuousAt H ((p, 0), -δ₀ / 2) :=
        hH_cd.continuousOn.continuousAt (hΩ₀_open.mem_nhds h_neg_mem)
      exact ContinuousAt.comp (f := fun pw : Cn n × Cn n => (pw, -δ₀ / 2)) (x := (p, 0))
        hcH (continuous_id.prodMk continuous_const).continuousAt
    have hc_pos : ContinuousAt (fun pw : Cn n × Cn n => H (pw, δ₀ / 2)) (p, 0) := by
      have hcH : ContinuousAt H ((p, 0), δ₀ / 2) :=
        hH_cd.continuousOn.continuousAt (hΩ₀_open.mem_nhds h_pos_mem)
      exact ContinuousAt.comp (f := fun pw : Cn n × Cn n => (pw, δ₀ / 2)) (x := (p, 0))
        hcH (continuous_id.prodMk continuous_const).continuousAt
    have hv_neg : H ((p, 0), -δ₀ / 2) < 0 := by
      have hδ₀_le8 : δ₀ ≤ r₀ / 8 := min_le_left _ _
      rw [hH_ray p hp (-δ₀ / 2) (by rw [abs_of_neg (by linarith)]; linarith)]
      linarith
    have hv_pos : 0 < H ((p, 0), δ₀ / 2) := by
      have hδ₀_le8 : δ₀ ≤ r₀ / 8 := min_le_left _ _
      rw [hH_ray p hp (δ₀ / 2) (by rw [abs_of_pos (by linarith)]; linarith)]
      linarith
    have hnhds : {pw : Cn n × Cn n | H (pw, -δ₀ / 2) < 0 ∧ 0 < H (pw, δ₀ / 2)} ∈ 𝓝 (p, 0) :=
      Filter.inter_mem (hc_neg.preimage_mem_nhds (isOpen_Iio.mem_nhds hv_neg))
        (hc_pos.preimage_mem_nhds (isOpen_Ioi.mem_nhds hv_pos))
    obtain ⟨r, hr_pos, hball⟩ := Metric.mem_nhds_iff.mp hnhds
    exact ⟨r, hr_pos, fun pw hpw => hball hpw⟩
  choose! r₂Of hr₂_pos hr₂_ball using hloc2
  obtain ⟨t₂, ht₂_fr, ht₂_cov⟩ := hfr_compact.elim_nhds_subcover
    (fun p => Metric.ball p (r₂Of p / 2))
    (fun p hp => Metric.ball_mem_nhds p (half_pos (hr₂_pos p hp)))
  have ht₂_ne : t₂.Nonempty := by
    rcases hfr_ne with ⟨p₀, hp₀⟩
    rcases Set.mem_iUnion₂.mp (ht₂_cov hp₀) with ⟨p, hpt, _⟩
    exact ⟨p, hpt⟩
  let δ₁ : ℝ := min (δ₀ / 2) (t₂.inf' ht₂_ne (fun p => r₂Of p / 2))
  have hδ₁_pos : 0 < δ₁ := by
    refine lt_min (half_pos hδ₀_pos) ((Finset.lt_inf'_iff ht₂_ne).mpr fun p hpt => ?_)
    exact half_pos (hr₂_pos p (ht₂_fr p hpt))
  have hδ₁_lt_δ₀ : δ₁ < δ₀ := (min_le_left _ _).trans_lt (half_lt_self hδ₀_pos)
  let U_fr : Set (Cn n) :=
    (⋃ p ∈ t₂, Metric.ball p (r₂Of p / 2)) ∩ U₁ ∩ tubularNbhd Ω (r₀ / 4)
  have hU_fr_open : IsOpen U_fr :=
    ((isOpen_biUnion fun p _ => Metric.isOpen_ball).inter hU₁_open).inter
      (isOpen_tubularNbhd Ω (r₀ / 4))
  have hfr_sub_U : frontier Ω ⊆ U_fr := fun p hp =>
    ⟨⟨ht₂_cov hp, ht₁_cov hp⟩, frontier_subset_tubularNbhd (by positivity) hp⟩
  let W : Set (Cn n × Cn n) := U_fr ×ˢ Metric.ball (0 : Cn n) δ₁
  have hW_open : IsOpen W := hU_fr_open.prod Metric.isOpen_ball
  have hW_Ω₀ : ∀ pw ∈ W, ∀ s ∈ Set.Ioo (-δ₀) δ₀, (pw, s) ∈ Ω₀ ∧ 1 / 2 < dsH (pw, s) := by
    intro pw hpw s hs
    exact hU₁_prop pw.1 hpw.1.1.2 pw.2 (Metric.ball_subset_ball hδ₁_lt_δ₀.le hpw.2) s hs
  have hW_sign : ∀ pw ∈ W, H (pw, -δ₀ / 2) < 0 ∧ 0 < H (pw, δ₀ / 2) := by
    intro pw hpw
    rcases Set.mem_iUnion₂.mp hpw.1.1.1 with ⟨p, hpt, hqp⟩
    have hp_fr : p ∈ frontier Ω := ht₂_fr p hpt
    have hrp_pos : 0 < r₂Of p := hr₂_pos p hp_fr
    have hδ₁_le_p : δ₁ ≤ r₂Of p / 2 :=
      (min_le_right _ _).trans (Finset.inf'_le (fun p => r₂Of p / 2) hpt)
    apply hr₂_ball p hp_fr pw
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    exact ⟨(Metric.mem_ball.mp hqp).trans (half_lt_self hrp_pos),
      (Metric.mem_ball.mp hpw.2).trans_le (hδ₁_le_p.trans (half_lt_self hrp_pos).le)⟩
  have hH_strictMono : ∀ pw ∈ W, StrictMonoOn (fun s => H (pw, s)) (Set.Ioo (-δ₀) δ₀) := by
    intro pw hpw s₁ hs₁ s₂ hs₂ hlt
    have hIcc : Set.Icc s₁ s₂ ⊆ Set.Ioo (-δ₀) δ₀ :=
      (convex_Ioo (-δ₀) δ₀).ordConnected.out hs₁ hs₂
    have hderiv : ∀ s ∈ Set.Icc s₁ s₂,
        HasDerivAt (fun t => H (pw, t)) (dsH (pw, s)) s :=
      fun s hs => hH_hasDeriv_s (pw, s) (hW_Ω₀ pw hpw s (hIcc hs)).1
    have hcont : ContinuousOn (fun t => H (pw, t)) (Set.Icc s₁ s₂) :=
      fun s hs => (hderiv s hs).continuousAt.continuousWithinAt
    obtain ⟨c, hc_Ioo, hc_eq⟩ := exists_hasDerivAt_eq_slope (fun t => H (pw, t))
      (fun s => dsH (pw, s)) hlt hcont (fun s hs => hderiv s (Set.Ioo_subset_Icc_self hs))
    have hc_pos : 0 < dsH (pw, c) := by
      linarith [(hW_Ω₀ pw hpw c (hIcc (Set.Ioo_subset_Icc_self hc_Ioo))).2]
    rw [hc_eq, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul, sub_pos] at hc_pos
    exact hc_pos
  have hex_root : ∀ pw ∈ W, ∃ s ∈ Set.Ioo (-δ₀) δ₀, H (pw, s) = 0 := by
    intro pw hpw
    have hIcc_sub : Set.Icc (-δ₀ / 2) (δ₀ / 2) ⊆ Set.Ioo (-δ₀) δ₀ := fun s hs =>
      ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hcont : ContinuousOn (fun s => H (pw, s)) (Set.Icc (-δ₀ / 2) (δ₀ / 2)) := by
      intro s hs
      exact (hH_hasDeriv_s (pw, s) (hW_Ω₀ pw hpw s (hIcc_sub hs)).1).continuousAt.continuousWithinAt
    have h0_mem : (0 : ℝ) ∈ Set.Icc (H (pw, -δ₀ / 2)) (H (pw, δ₀ / 2)) :=
      ⟨(hW_sign pw hpw).1.le, (hW_sign pw hpw).2.le⟩
    obtain ⟨s, hs_Icc, hs_eq⟩ := (convex_Icc (-δ₀ / 2) (δ₀ / 2)).isPreconnected.intermediate_value
      (Set.left_mem_Icc.mpr (by linarith)) (Set.right_mem_Icc.mpr (by linarith)) hcont h0_mem
    exact ⟨s, hIcc_sub hs_Icc, hs_eq⟩
  classical
  let g_aux : Cn n × Cn n → ℝ := fun pw =>
    if hpw : pw ∈ W then Classical.choose (hex_root pw hpw) else 0
  have hg_mem : ∀ pw ∈ W, g_aux pw ∈ Set.Ioo (-δ₀) δ₀ := by
    intro pw hpw
    simp only [g_aux, hpw, ↓reduceDIte]
    exact (Classical.choose_spec (hex_root pw hpw)).1
  have hg_zero : ∀ pw ∈ W, H (pw, g_aux pw) = 0 := by
    intro pw hpw
    simp only [g_aux, hpw, ↓reduceDIte]
    exact (Classical.choose_spec (hex_root pw hpw)).2
  have hg_unique : ∀ pw ∈ W, ∀ s ∈ Set.Ioo (-δ₀) δ₀, H (pw, s) = 0 → s = g_aux pw := by
    intro pw hpw s hs hs0
    exact (hH_strictMono pw hpw).injOn hs (hg_mem pw hpw) (hs0.trans (hg_zero pw hpw).symm)
  -- Smoothness `ContDiffOn ℝ ∞ g_aux W` via `contDiffOn_implicit_of_unique_root`.
  have hg_cd : ContDiffOn ℝ ∞ g_aux W :=
    contDiffOn_implicit_of_unique_root hW_open hΩ₀_open hH_cd hg_mem
      (fun pw hpw => (hW_Ω₀ pw hpw (g_aux pw) (hg_mem pw hpw)).1) hg_zero hg_unique
      (fun pw hpw => by linarith [(hW_Ω₀ pw hpw (g_aux pw) (hg_mem pw hpw)).2])
  -- Define `R₁` and check `boundaryGraphRho Ω g_aux`
  let R₁ : ℝ := min δ₁ (δ₀ / 2) / 4
  have hR₁_pos : 0 < R₁ := by
    have : 0 < min δ₁ (δ₀ / 2) := lt_min hδ₁_pos (half_pos hδ₀_pos)
    positivity
  have h3R₁_lt_δ₁ : 3 * R₁ < δ₁ := by
    have : 4 * R₁ ≤ δ₁ := by
      dsimp [R₁]
      linarith [min_le_left δ₁ (δ₀ / 2)]
    linarith
  have h3R₁_lt_δ₀2 : 3 * R₁ < δ₀ / 2 := by
    have : 4 * R₁ ≤ δ₀ / 2 := by
      dsimp [R₁]
      linarith [min_le_right δ₁ (δ₀ / 2)]
    linarith
  let ρ : Cn n → Cn n → ℝ := boundaryGraphRho Ω g_aux
  have hρ_joint_cd : ContDiffOn ℝ ∞ (fun pw : Cn n × Cn n => ρ pw.1 (pw.1 + pw.2))
      (U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)) := by
    have hsub_W : U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁) ⊆ W :=
      Set.prod_mono Subset.rfl (Metric.ball_subset_ball h3R₁_lt_δ₁.le)
    have hν_pw : ContDiffOn ℝ ∞ (fun pw : Cn n × Cn n => ν pw.1)
        (U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)) :=
      hν_cd.comp contDiff_fst.contDiffOn (fun pw hpw => htub4_sub hpw.1.2)
    have hre_pw : ContDiffOn ℝ ∞ (fun pw : Cn n × Cn n => (⟪ν pw.1, pw.2⟫_ℂ).re)
        (U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)) :=
      Complex.reCLM.contDiff.comp_contDiffOn (hν_pw.inner ℂ contDiff_snd.contDiffOn)
    have heq : (fun pw : Cn n × Cn n => ρ pw.1 (pw.1 + pw.2)) =
        fun pw => (⟪ν pw.1, pw.2⟫_ℂ).re - g_aux pw := by
      ext pw
      simp [ρ, boundaryGraphRho, ν]
    rw [heq]
    exact hre_pw.sub (hg_cd.mono hsub_W)
  have hg_fr0 : ∀ p ∈ frontier Ω, g_aux (p, 0) = 0 := by
    intro p hp
    have hpW : (p, (0 : Cn n)) ∈ W := ⟨hfr_sub_U hp, Metric.mem_ball_self hδ₁_pos⟩
    exact (hg_unique (p, 0) hpW 0 ⟨by linarith, by linarith⟩
      (hH_ray p hp 0 (by simpa using hr₀))).symm
  have hg_inv_ν : ∀ p ∈ U_fr, ∀ w ∈ Metric.ball (0 : Cn n) δ₁, ∀ t : ℝ,
      w + (t : ℂ) • ν p ∈ Metric.ball (0 : Cn n) δ₁ →
      g_aux (p, w + (t : ℂ) • ν p) = g_aux (p, w) := by
    intro p hp w hw t hwt
    have hp0 : p ∈ tubularNbhd Ω r₀ := htub4_sub hp.2
    have hpw : (p, w) ∈ W := ⟨hp, hw⟩
    have hpwt : (p, w + (t : ℂ) • ν p) ∈ W := ⟨hp, hwt⟩
    have hH0 : H ((p, w + (t : ℂ) • ν p), g_aux (p, w)) = 0 := by
      rw [hH_inv p hp0 w t (g_aux (p, w))]
      exact hg_zero (p, w) hpw
    exact (hg_unique (p, w + (t : ℂ) • ν p) hpwt (g_aux (p, w)) (hg_mem (p, w) hpw) hH0).symm
  have hg_fderiv0 : ∀ p ∈ frontier Ω, fderiv ℝ (fun w : Cn n => g_aux (p, w)) 0 = 0 := by
    intro p hp
    have hp0 : p ∈ tubularNbhd Ω r₀ := htub4_sub (hfr_sub_U hp).2
    have hpW : (p, (0 : Cn n)) ∈ W := ⟨hfr_sub_U hp, Metric.mem_ball_self hδ₁_pos⟩
    have hgp_cd : ContDiffAt ℝ ∞ (fun w : Cn n => g_aux (p, w)) 0 :=
      (hg_cd.contDiffAt (hW_open.mem_nhds hpW)).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)
    have hgp_diff : HasFDerivAt (fun w : Cn n => g_aux (p, w))
        (fderiv ℝ (fun w : Cn n => g_aux (p, w)) 0) 0 :=
      (hgp_cd.differentiableAt (by simp)).hasFDerivAt
    let L_re : Cn n →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ (ν p)).restrictScalars ℝ)
    let γ : Cn n → Cn n := fun w =>
      p + (w - L_re w • ν p) + g_aux (p, w) • ν p
    have hγ0 : γ 0 = p := by simp [γ, L_re, hg_fr0 p hp]
    have hγ_fderiv : HasFDerivAt γ
        ((ContinuousLinearMap.id ℝ (Cn n) - L_re.smulRight (ν p)) +
          (fderiv ℝ (fun w : Cn n => g_aux (p, w)) 0).smulRight (ν p)) 0 := by
      have h1 : HasFDerivAt (fun w : Cn n => w - L_re w • ν p)
          (ContinuousLinearMap.id ℝ (Cn n) - L_re.smulRight (ν p)) 0 :=
        (ContinuousLinearMap.id ℝ (Cn n) - L_re.smulRight (ν p)).hasFDerivAt
      have h2 : HasFDerivAt (fun w : Cn n => g_aux (p, w) • ν p)
          ((fderiv ℝ (fun w : Cn n => g_aux (p, w)) 0).smulRight (ν p)) 0 :=
        hgp_diff.smul_const (ν p)
      exact (h1.const_add p).add h2
    have hd_fderiv : HasFDerivAt d (fderiv ℝ d p) (γ 0) := by
      rw [hγ0]
      exact ((hd_cd.contDiffAt ((isOpen_tubularNbhd Ω r₀).mem_nhds hp0)).differentiableAt
        (by simp)).hasFDerivAt
    have hcomp_fderiv := hd_fderiv.comp 0 hγ_fderiv
    have hev_zero : d ∘ γ =ᶠ[𝓝 (0 : Cn n)] fun _ => (0 : ℝ) := by
      filter_upwards [Metric.ball_mem_nhds (0 : Cn n) hδ₁_pos] with w hw
      have hΨ_eq : γ w = Ψ ((p, w), g_aux (p, w)) := by
        ext j
        simp [γ, Ψ, L_re, Complex.coe_smul]
      change d (γ w) = 0
      rw [hΨ_eq]
      exact hg_zero (p, w) ⟨hfr_sub_U hp, hw⟩
    have hf0 : fderiv ℝ (d ∘ γ) 0 = 0 := by
      rw [hev_zero.fderiv_eq]
      simp
    rw [hcomp_fderiv.fderiv] at hf0
    ext u
    have hu0 := congr_arg (fun L => L u) hf0
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply, zero_apply] at hu0
    rw [← re_inner_realGrad d p] at hu0
    change (⟪ν p, u - L_re u • ν p + (fderiv ℝ (fun w => g_aux (p, w)) 0 u) • ν p⟫_ℂ).re = 0 at hu0
    have h1 : (⟪ν p, u - L_re u • ν p + (fderiv ℝ (fun w => g_aux (p, w)) 0 u) • ν p⟫_ℂ).re =
        fderiv ℝ (fun w => g_aux (p, w)) 0 u := by
      have hsm1 : L_re u • ν p = ((L_re u : ℝ) : ℂ) • ν p := by simp [Complex.coe_smul]
      have hsm2 : (fderiv ℝ (fun w => g_aux (p, w)) 0 u) • ν p =
          ((fderiv ℝ (fun w => g_aux (p, w)) 0 u : ℝ) : ℂ) • ν p := by simp [Complex.coe_smul]
      rw [hsm1, hsm2, inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right,
        hν_inner p hp0, mul_one, mul_one, Complex.add_re, Complex.sub_re,
        Complex.ofReal_re, Complex.ofReal_re]
      change (⟪ν p, u⟫_ℂ).re - (⟪ν p, u⟫_ℂ).re + fderiv ℝ (fun w => g_aux (p, w)) 0 u = _
      ring
    simp only [zero_apply]
    exact h1.symm.trans hu0
  have hρ_ball_cd : ∀ p ∈ frontier Ω, ContDiffOn ℝ ∞ (ρ p) (Metric.ball p (3 * R₁)) := by
    intro p hp
    have heq : ρ p = (fun pw : Cn n × Cn n => ρ pw.1 (pw.1 + pw.2)) ∘ (fun z => (p, z - p)) := by
      ext z
      simp
    rw [heq]
    refine hρ_joint_cd.comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const)).contDiffOn ?_
    intro z hz
    exact ⟨hfr_sub_U hp, by simpa [Metric.mem_ball, dist_eq_norm] using hz⟩
  have hρ_fderiv_p : ∀ p ∈ frontier Ω, ∀ u : Cn n, fderiv ℝ (ρ p) p u = (⟪ν p, u⟫_ℂ).re := by
    intro p hp u
    let L_re : Cn n →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ (ν p)).restrictScalars ℝ)
    have hpW : (p, (0 : Cn n)) ∈ W := ⟨hfr_sub_U hp, Metric.mem_ball_self hδ₁_pos⟩
    have hgp_cd : ContDiffAt ℝ ∞ (fun w : Cn n => g_aux (p, w)) 0 :=
      (hg_cd.contDiffAt (hW_open.mem_nhds hpW)).comp 0
        (contDiffAt_const.prodMk contDiffAt_id)
    have hsub_hd : HasFDerivAt (fun z : Cn n => z - p) (ContinuousLinearMap.id ℝ (Cn n)) p :=
      (hasFDerivAt_id p).sub_const p
    have h1 : HasFDerivAt (fun z : Cn n => L_re (z - p))
        (L_re.comp (ContinuousLinearMap.id ℝ (Cn n))) p :=
      L_re.hasFDerivAt.comp p hsub_hd
    have h2 : HasFDerivAt (fun z : Cn n => g_aux (p, z - p))
        ((fderiv ℝ (fun w : Cn n => g_aux (p, w)) 0).comp (ContinuousLinearMap.id ℝ (Cn n))) p := by
      have hg0 : HasFDerivAt (fun w : Cn n => g_aux (p, w))
          (fderiv ℝ (fun w : Cn n => g_aux (p, w)) 0) (p - p) := by
        rw [sub_self]
        exact (hgp_cd.differentiableAt (by simp)).hasFDerivAt
      exact HasFDerivAt.comp (f := fun z : Cn n => z - p) p hg0 hsub_hd
    have hρ_hd : HasFDerivAt (ρ p) (L_re.comp (ContinuousLinearMap.id ℝ (Cn n)) -
        (fderiv ℝ (fun w : Cn n => g_aux (p, w)) 0).comp (ContinuousLinearMap.id ℝ (Cn n))) p := by
      have hρ_eq : ρ p = fun z : Cn n => L_re (z - p) - g_aux (p, z - p) := by
        ext z
        rfl
      rw [hρ_eq]
      exact h1.sub h2
    rw [hρ_hd.fderiv, hg_fderiv0 p hp]
    simp [L_re]
  have hρ_mem_iff : ∀ p ∈ frontier Ω, ∀ z ∈ Metric.ball p (3 * R₁),
      z ∈ Ω ↔ ρ p z < 0 := by
    intro p hp z hz
    have hp0 : p ∈ tubularNbhd Ω r₀ := htub4_sub (hfr_sub_U hp).2
    have hzp_lt : ‖z - p‖ < 3 * R₁ := by simpa [Metric.mem_ball, dist_eq_norm] using hz
    have hzp_W : (p, z - p) ∈ W :=
      ⟨hfr_sub_U hp, Metric.mem_ball.mpr (by simpa using hzp_lt.trans h3R₁_lt_δ₁)⟩
    have hre_Ioo : (⟪ν p, z - p⟫_ℂ).re ∈ Set.Ioo (-δ₀) δ₀ := by
      have habs : |(⟪ν p, z - p⟫_ℂ).re| < δ₀ := by
        calc |(⟪ν p, z - p⟫_ℂ).re|
            ≤ ‖⟪ν p, z - p⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖ν p‖ * ‖z - p‖ := norm_inner_le_norm _ _
          _ = ‖z - p‖ := by rw [hν_norm p hp0, one_mul]
          _ < δ₀ := hzp_lt.trans (h3R₁_lt_δ₀2.trans (half_lt_self hδ₀_pos))
      exact abs_lt.mp habs
    have hΨ_z : Ψ ((p, z - p), (⟪ν p, z - p⟫_ℂ).re) = z := by
      dsimp [Ψ]
      abel
    have hH_z : H ((p, z - p), (⟪ν p, z - p⟫_ℂ).re) = d z := congr_arg d hΨ_z
    have h1 : d z < 0 ↔ H ((p, z - p), (⟪ν p, z - p⟫_ℂ).re) < H ((p, z - p), g_aux (p, z - p)) := by
      rw [hH_z, hg_zero (p, z - p) hzp_W]
    change z ∈ Ω ↔ (⟪ν p, z - p⟫_ℂ).re - g_aux (p, z - p) < 0
    exact (signedDist_neg_iff hD.1 hfr_ne z).symm.trans
      (h1.trans (((hH_strictMono (p, z - p) hzp_W).lt_iff_lt hre_Ioo
        (hg_mem (p, z - p) hzp_W)).trans sub_lt_zero.symm))
  refine ⟨R₁, δ₁, U_fr, g_aux, hR₁_pos, h3R₁_lt_δ₁, hU_fr_open, hfr_sub_U,
    fun p hp => ⟨hν_norm p (htub4_sub (hfr_sub_U hp).2),
      hν_inner p (htub4_sub (hfr_sub_U hp).2)⟩,
    hg_cd, fun p hp => ⟨hg_fr0 p hp, hg_fderiv0 p hp⟩, hg_inv_ν, hρ_joint_cd,
    fun p hp => ⟨hρ_ball_cd p hp, hρ_fderiv_p p hp, hρ_mem_iff p hp⟩⟩

private theorem complex_tangent_nonneg_of_supports {n : ℕ} (Ω : Set (Cn n))
    (hcs : HasComplexSupports Ω) {R₁ : ℝ} (hR₁_pos : 0 < R₁)
    {g_aux : Cn n × Cn n → ℝ}
    (hν_unit : ∀ p ∈ frontier Ω, ‖outwardUnitNormal Ω p‖ = 1 ∧
      ⟪outwardUnitNormal Ω p, outwardUnitNormal Ω p⟫_ℂ = 1)
    (hg_fr0 : ∀ p ∈ frontier Ω, g_aux (p, 0) = 0)
    (hρ_props : ∀ p ∈ frontier Ω,
      ContDiffOn ℝ ∞ (boundaryGraphRho Ω g_aux p) (Metric.ball p (3 * R₁)) ∧
      (∀ u : Cn n, fderiv ℝ (boundaryGraphRho Ω g_aux p) p u =
        (⟪outwardUnitNormal Ω p, u⟫_ℂ).re) ∧
      (∀ z ∈ Metric.ball p (3 * R₁),
        z ∈ Ω ↔ boundaryGraphRho Ω g_aux p z < 0)) :
    ∀ p ∈ frontier Ω, ∀ w : Cn n,
      ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0 → ‖w‖ < 3 * R₁ → 0 ≤ -g_aux (p, w) := by
  let ν : Cn n → Cn n := outwardUnitNormal Ω
  let ρ : Cn n → Cn n → ℝ := boundaryGraphRho Ω g_aux
  intro p hp w hνw hw_lt
  have hν_inner_p : ⟪ν p, ν p⟫_ℂ = 1 := (hν_unit p hp).2
  rcases hρ_props p hp with ⟨hρ_ball_cd, hρ_fderiv_p, hρ_mem_iff⟩
  rcases hcs.exists_at hp with ⟨ℓ, hsupp⟩
  have hker_sub : ∀ u : Cn n, ℓ u = 0 → ⟪ν p, u⟫_ℂ = 0 := by
    intro u hℓu
    by_contra hne
    let c : ℂ := -starRingEnd ℂ (⟪ν p, u⟫_ℂ)
    let v : Cn n := c • u
    have hv_re : (⟪ν p, v⟫_ℂ).re = -‖⟪ν p, u⟫_ℂ‖ ^ 2 := by
      dsimp [v, c]
      rw [inner_smul_right, neg_mul, conj_mul_self_eq_norm_sq, Complex.neg_re, Complex.ofReal_re]
    have hv_neg : fderiv ℝ (ρ p) p v < 0 := by
      rw [hρ_fderiv_p v, hv_re]
      have hpos : 0 < ‖⟪ν p, u⟫_ℂ‖ := norm_pos_iff.mpr hne
      nlinarith
    have hv_ne : v ≠ 0 := by
      intro hv0
      simp [hv0] at hv_neg
    have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
    have hρ_diff : DifferentiableAt ℝ (ρ p) p :=
      ((hρ_ball_cd.contDiffAt (Metric.ball_mem_nhds p (by positivity)))).differentiableAt (by simp)
    let ε₀ : ℝ := (-fderiv ℝ (ρ p) p v) / (2 * ‖v‖)
    have hε₀_pos : 0 < ε₀ := div_pos (by linarith) (by positivity)
    have ho : ∀ᶠ z in 𝓝 p, ‖ρ p z - ρ p p - fderiv ℝ (ρ p) p (z - p)‖ ≤ ε₀ * ‖z - p‖ :=
      hρ_diff.hasFDerivAt.isLittleO.bound hε₀_pos
    obtain ⟨δ_o, hδ_o_pos, hball_o⟩ := Metric.mem_nhds_iff.mp
      (Filter.inter_mem (Metric.ball_mem_nhds p (by positivity : 0 < 3 * R₁)) ho)
    let t : ℝ := δ_o / (2 * ‖v‖)
    have ht_pos : 0 < t := div_pos hδ_o_pos (by positivity)
    have htv_lt : ‖t • v‖ < δ_o := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖v‖ = δ_o / 2 := by dsimp [t]; field_simp [hv_norm_pos.ne']
        _ < δ_o := half_lt_self hδ_o_pos
    have hpt_ball : p + t • v ∈ Metric.ball p δ_o := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
      exact htv_lt
    rcases hball_o hpt_ball with ⟨hpt_3R₁, hxo⟩
    have hρ_pp : ρ p p = 0 := by simp [ρ, boundaryGraphRho, hg_fr0 p hp]
    have htv_norm : ‖t • v‖ = t * ‖v‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
    change ‖ρ p (p + t • v) - ρ p p - fderiv ℝ (ρ p) p (p + t • v - p)‖ ≤
      ε₀ * ‖p + t • v - p‖ at hxo
    rw [add_sub_cancel_left, map_smul, smul_eq_mul, hρ_pp, sub_zero, htv_norm,
      Real.norm_eq_abs] at hxo
    have hε_mul : ε₀ * (t * ‖v‖) = -(t * fderiv ℝ (ρ p) p v) / 2 := by
      dsimp [ε₀]
      field_simp [hv_norm_pos.ne']
    have hρ_neg : ρ p (p + t • v) < 0 := by
      have h1 := (abs_le.mp hxo).2
      have h2 : t * fderiv ℝ (ρ p) p v < 0 := mul_neg_of_pos_of_neg ht_pos hv_neg
      linarith
    have hmem_Ω : p + t • v ∈ Ω := (hρ_mem_iff (p + t • v) hpt_3R₁).mpr hρ_neg
    have hℓ_eq : ℓ (p + t • v) = ℓ p := by
      have hsm : t • v = (t : ℂ) • v := by simp [Complex.coe_smul]
      rw [hsm, map_add, map_smul]
      simp [v, map_smul, hℓu]
    exact hsupp.apply_ne_of_mem hmem_Ω hℓ_eq
  have hℓ_ν_ne : ℓ (ν p) ≠ 0 := by
    intro h0
    have := hker_sub (ν p) h0
    rw [hν_inner_p] at this
    exact one_ne_zero this
  have hℓ_w : ℓ w = 0 := by
    let u : Cn n := w - (ℓ w / ℓ (ν p)) • ν p
    have hℓu : ℓ u = 0 := by
      dsimp [u]
      rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓ_ν_ne, sub_self]
    have hνu := hker_sub u hℓu
    dsimp [u] at hνu
    rw [inner_sub_right, hνw, inner_smul_right, hν_inner_p, mul_one, zero_sub,
      neg_eq_zero, div_eq_zero_iff] at hνu
    exact hνu.resolve_right hℓ_ν_ne
  have hpw_not_Ω : p + w ∉ Ω := by
    intro hmem
    apply hsupp.apply_ne_of_mem hmem
    rw [map_add, hℓ_w, add_zero]
  have hpw_ball : p + w ∈ Metric.ball p (3 * R₁) := by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact hw_lt
  have hnot_neg : ¬ ρ p (p + w) < 0 := mt (hρ_mem_iff (p + w) hpw_ball).mpr hpw_not_Ω
  have hge : 0 ≤ ρ p (p + w) := le_of_not_gt hnot_neg
  simpa [ρ, boundaryGraphRho, ν, hνw] using hge

private theorem exists_fderiv_snd_bound_of_compact
    {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {K₁ : Set E₁} (hK₁_ne : K₁.Nonempty) (hK₁_compact : IsCompact K₁)
    {U₁ : Set E₁} (hU₁_open : IsOpen U₁) (hK₁_sub : K₁ ⊆ U₁)
    {R₁ δ₁ : ℝ} (hR₁_pos : 0 < R₁) (hR₁_lt : R₁ < δ₁)
    (hB_compact : IsCompact (Metric.closedBall (0 : E₂) R₁))
    {f : E₁ × E₂ → ℝ} (hf_cd : ContDiffOn ℝ ∞ f (U₁ ×ˢ Metric.ball (0 : E₂) δ₁))
    (hf_zero : ∀ p ∈ K₁, fderiv ℝ (fun w : E₂ => f (p, w)) 0 = 0) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ p ∈ K₁, ∀ w ∈ Metric.closedBall (0 : E₂) R₁,
        ‖fderiv ℝ (fun u : E₂ => f (p, u)) w‖ ≤ C₂ * ‖w‖ := by
  let W : Set (E₁ × E₂) := U₁ ×ˢ Metric.ball (0 : E₂) δ₁
  have hW_open : IsOpen W := hU₁_open.prod Metric.isOpen_ball
  have hK2_compact : IsCompact (K₁ ×ˢ Metric.closedBall (0 : E₂) R₁) :=
    hK₁_compact.prod hB_compact
  have hK2_ne : (K₁ ×ˢ Metric.closedBall (0 : E₂) R₁).Nonempty :=
    hK₁_ne.prod ⟨0, Metric.mem_closedBall_self hR₁_pos.le⟩
  have hK2_sub_W : K₁ ×ˢ Metric.closedBall (0 : E₂) R₁ ⊆ W := by
    rintro ⟨p, w⟩ ⟨hp, hw⟩
    refine ⟨hK₁_sub hp, ?_⟩
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hw).trans_lt hR₁_lt
  have hd2_cont : ContinuousOn (fun pw => ‖iteratedFDeriv ℝ 2 f pw‖)
      (K₁ ×ˢ Metric.closedBall (0 : E₂) R₁) :=
    ((contDiffOn_iteratedFDeriv_of_isOpen hW_open hf_cd 2).continuousOn.mono hK2_sub_W).norm
  obtain ⟨q_max, -, hq_max⟩ := hK2_compact.exists_isMaxOn hK2_ne hd2_cont
  let C₂ : ℝ := ‖iteratedFDeriv ℝ 2 f q_max‖
  have hC₂_nonneg : 0 ≤ C₂ := norm_nonneg _
  have hd1_eq : ∀ q ∈ W, ∀ u : E₁ × E₂,
      iteratedFDeriv ℝ 1 f q (fun _ : Fin 1 => u) = fderiv ℝ f q u := by
    intro q hq u
    have hd0 := differentiableAt_iteratedFDeriv_of_isOpen hW_open hf_cd hq 0
    change iteratedFDeriv ℝ (0 + 1) f q (fun _ : Fin 1 => u) = fderiv ℝ f q u
    rw [hd0.iteratedFDeriv_succ_apply_left']
    have heq : (fun y => iteratedFDeriv ℝ 0 f y (Fin.tail (fun _ : Fin 1 => u))) = f := by
      ext y
      simp
    rw [heq]
  refine ⟨C₂, hC₂_nonneg, fun p hp w hw => ?_⟩
  let S_p : Set (E₁ × E₂) := {q | q.1 = p ∧ q.2 ∈ Metric.closedBall (0 : E₂) R₁}
  have hSp_conv : Convex ℝ S_p := by
    intro q₁ hq₁ q₂ hq₂ a b ha hb hab
    refine ⟨?_, convex_closedBall (0 : E₂) R₁ hq₁.2 hq₂.2 ha hb hab⟩
    change a • q₁.1 + b • q₂.1 = p
    rw [hq₁.1, hq₂.1, ← add_smul, hab, one_smul]
  have hSp_sub_K2 : S_p ⊆ K₁ ×ˢ Metric.closedBall (0 : E₂) R₁ :=
    fun q hq => ⟨hq.1 ▸ hp, hq.2⟩
  have hdiff_Sp : ∀ q ∈ S_p, DifferentiableAt ℝ (iteratedFDeriv ℝ 1 f) q := fun q hq =>
    differentiableAt_iteratedFDeriv_of_isOpen hW_open hf_cd (hK2_sub_W (hSp_sub_K2 hq)) 1
  have hbnd_Sp : ∀ q ∈ S_p, ‖fderiv ℝ (iteratedFDeriv ℝ 1 f) q‖ ≤ C₂ := by
    intro q hq
    have h2 : iteratedFDeriv ℝ (1 + 1) f q =
        (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E₁ × E₂) ℝ).symm
          (fderiv ℝ (iteratedFDeriv ℝ 1 f) q) := by
      rw [iteratedFDeriv_succ_eq_comp_left]
      rfl
    have hnorm : ‖iteratedFDeriv ℝ 2 f q‖ = ‖fderiv ℝ (iteratedFDeriv ℝ 1 f) q‖ := by
      change ‖iteratedFDeriv ℝ (1 + 1) f q‖ = _
      rw [h2]
      exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin 2 => E₁ × E₂) ℝ).symm.norm_map _
    rw [← hnorm]
    exact hq_max (hSp_sub_K2 hq)
  have hp0_Sp : (p, (0 : E₂)) ∈ S_p := ⟨rfl, Metric.mem_closedBall_self hR₁_pos.le⟩
  have hpw_Sp : (p, w) ∈ S_p := ⟨rfl, hw⟩
  have hmvt := hSp_conv.norm_image_sub_le_of_norm_fderiv_le hdiff_Sp hbnd_Sp hp0_Sp hpw_Sp
  have hnorm_pw : ‖(p, w) - (p, (0 : E₂))‖ = ‖w‖ := by
    change max ‖p - p‖ ‖w - (0 : E₂)‖ = ‖w‖
    simp
  rw [hnorm_pw] at hmvt
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hC₂_nonneg (norm_nonneg w))
    fun v => ?_
  have hinr : ∀ u ∈ Metric.closedBall (0 : E₂) R₁,
      fderiv ℝ (fun z : E₂ => f (p, z)) u v = fderiv ℝ f (p, u) (0, v) := by
    intro u hu
    have hpu_W : (p, u) ∈ W := hK2_sub_W ⟨hp, hu⟩
    have hd_f : HasFDerivAt f (fderiv ℝ f (p, u)) (p, u) :=
      ((hf_cd.contDiffAt (hW_open.mem_nhds hpu_W)).differentiableAt (by simp)).hasFDerivAt
    have hd_in : HasFDerivAt (fun z : E₂ => (p, z))
        (ContinuousLinearMap.inr ℝ E₁ E₂) u :=
      hasFDerivAt_prodMk_right p u
    have hcomp := hd_f.comp u hd_in
    rw [show (fun z : E₂ => f (p, z)) = f ∘ (fun z : E₂ => (p, z)) from rfl, hcomp.fderiv]
    rfl
  have h0_val : fderiv ℝ f (p, 0) (0, v) = 0 := by
    rw [← hinr 0 (Metric.mem_closedBall_self hR₁_pos.le), hf_zero p hp, zero_apply]
  have hdiff_eval : fderiv ℝ f (p, w) (0, v) =
      (iteratedFDeriv ℝ 1 f (p, w) - iteratedFDeriv ℝ 1 f (p, 0))
        (fun _ : Fin 1 => ((0 : E₁), v)) := by
    change fderiv ℝ f (p, w) (0, v) =
      iteratedFDeriv ℝ 1 f (p, w) (fun _ => (0, v)) -
        iteratedFDeriv ℝ 1 f (p, 0) (fun _ => (0, v))
    rw [hd1_eq (p, w) (hK2_sub_W ⟨hp, hw⟩) (0, v),
      hd1_eq (p, 0) (hK2_sub_W ⟨hp, Metric.mem_closedBall_self hR₁_pos.le⟩) (0, v),
      h0_val, sub_zero]
  calc ‖fderiv ℝ (fun u : E₂ => f (p, u)) w v‖
      = ‖(iteratedFDeriv ℝ 1 f (p, w) - iteratedFDeriv ℝ 1 f (p, 0))
          (fun _ : Fin 1 => ((0 : E₁), v))‖ := by
        rw [hinr w hw, hdiff_eval]
    _ ≤ ‖iteratedFDeriv ℝ 1 f (p, w) - iteratedFDeriv ℝ 1 f (p, 0)‖ *
          ∏ _ : Fin 1, ‖((0 : E₁), v)‖ :=
        (iteratedFDeriv ℝ 1 f (p, w) - iteratedFDeriv ℝ 1 f (p, 0)).le_opNorm _
    _ = ‖iteratedFDeriv ℝ 1 f (p, w) - iteratedFDeriv ℝ 1 f (p, 0)‖ * ‖v‖ := by
        have hv0 : ‖((0 : E₁), v)‖ = ‖v‖ := by
          change max ‖(0 : E₁)‖ ‖v‖ = ‖v‖
          simp
        simp [hv0]
    _ ≤ (C₂ * ‖w‖) * ‖v‖ := mul_le_mul_of_nonneg_right hmvt (norm_nonneg v)

private theorem exists_neg_g_fderiv_bound {n : ℕ} {Ω U_fr : Set (Cn n)}
    (hfr_ne : (frontier Ω).Nonempty) (hfr_compact : IsCompact (frontier Ω))
    {R₁ δ₁ : ℝ} (hR₁_pos : 0 < R₁) (h3R₁_lt_δ₁ : 3 * R₁ < δ₁)
    (hU_fr_open : IsOpen U_fr) (hfr_sub_U : frontier Ω ⊆ U_fr)
    {g_aux : Cn n × Cn n → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ g_aux (U_fr ×ˢ Metric.ball (0 : Cn n) δ₁))
    (hg_fderiv0 : ∀ p ∈ frontier Ω, fderiv ℝ (fun w : Cn n => g_aux (p, w)) 0 = 0) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧
      ∀ p ∈ frontier Ω, ∀ w ∈ Metric.closedBall (0 : Cn n) R₁,
        ‖fderiv ℝ (fun u : Cn n => -g_aux (p, u)) w‖ ≤ C₂ * ‖w‖ := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  refine exists_fderiv_snd_bound_of_compact hfr_ne hfr_compact hU_fr_open hfr_sub_U
    hR₁_pos (by linarith) (isCompact_closedBall (0 : Cn n) R₁) hg_cd.neg fun p hp => ?_
  rw [fderiv_fun_neg, hg_fderiv0 p hp, neg_zero]

private theorem boundaryGraphRho_collar_slice_iff {n k : ℕ} {Ω U_fr : Set (Cn n)}
    {R₁ δ₁ : ℝ} (h3R₁_lt_δ₁ : 3 * R₁ < δ₁) (hfr_sub_U : frontier Ω ⊆ U_fr)
    {g_aux : Cn n × Cn n → ℝ}
    (hg_inv_ν : ∀ p ∈ U_fr, ∀ w ∈ Metric.ball (0 : Cn n) δ₁, ∀ t : ℝ,
      w + (t : ℂ) • outwardUnitNormal Ω p ∈ Metric.ball (0 : Cn n) δ₁ →
      g_aux (p, w + (t : ℂ) • outwardUnitNormal Ω p) = g_aux (p, w))
    {p : Cn n} (hp : p ∈ frontier Ω)
    (hν_norm_p : ‖outwardUnitNormal Ω p‖ = 1)
    (hν_inner_p : ⟪outwardUnitNormal Ω p, outwardUnitNormal Ω p⟫_ℂ = 1)
    (hρ_mem_iff_p : ∀ z ∈ Metric.ball p (3 * R₁), z ∈ Ω ↔ boundaryGraphRho Ω g_aux p z < 0)
    {E : Cn k →L[ℂ] Cn n} (hE : Isometry E)
    {r R : ℝ} (hr_pos : 0 < r) (hr_le : r ≤ R₁) (hR_le : R ≤ R₁) :
    (∀ ζ : Cn k, ‖ζ‖ < R → normalCollarPt Ω p r + E ζ ∈ Ω) ↔
      (∀ ζ : Cn k, ‖ζ‖ < R → boundaryGraphRho Ω g_aux p (p + E ζ) < r) := by
  let ν : Cn n → Cn n := outwardUnitNormal Ω
  let ρ : Cn n → Cn n → ℝ := boundaryGraphRho Ω g_aux
  have h_pt : ∀ ζ : Cn k, ‖ζ‖ < R →
      (normalCollarPt Ω p r + E ζ ∈ Ω ↔ ρ p (p + E ζ) < r) := by
    intro ζ hζ
    have hEζ_norm : ‖E ζ‖ = ‖ζ‖ := by
      simpa [dist_zero_right, map_zero] using hE.dist_eq ζ 0
    have hEζ_lt : ‖E ζ‖ < R₁ := (hEζ_norm ▸ hζ).trans_le hR_le
    let z : Cn n := normalCollarPt Ω p r + E ζ
    have hzp_eq : z - p = E ζ + ((-r : ℝ) : ℂ) • ν p := by
      have hsm : ((-r : ℝ) : ℂ) • ν p = -(r • ν p) := by
        rw [Complex.coe_smul, neg_smul]
      rw [hsm]
      dsimp [z, normalCollarPt, ν]
      abel
    have hzp_norm : ‖z - p‖ < 2 * R₁ := by
      rw [hzp_eq]
      calc ‖E ζ + ((-r : ℝ) : ℂ) • ν p‖
          ≤ ‖E ζ‖ + ‖((-r : ℝ) : ℂ) • ν p‖ := norm_add_le _ _
        _ = ‖E ζ‖ + r := by
            rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_neg,
              abs_of_pos hr_pos, hν_norm_p, mul_one]
        _ < 2 * R₁ := by linarith
    have hz_ball : z ∈ Metric.ball p (3 * R₁) := by
      rw [Metric.mem_ball, dist_eq_norm]
      linarith
    have hg_eq : g_aux (p, z - p) = g_aux (p, E ζ) := by
      rw [hzp_eq]
      refine hg_inv_ν p (hfr_sub_U hp) (E ζ)
        (Metric.mem_ball.mpr (by simpa using hEζ_lt.trans (by linarith))) (-r) ?_
      rw [Metric.mem_ball, dist_zero_right, ← hzp_eq]
      linarith
    have hre_eq : (⟪ν p, z - p⟫_ℂ).re = (⟪ν p, E ζ⟫_ℂ).re - r := by
      rw [hzp_eq, inner_add_right, inner_smul_right, hν_inner_p, mul_one,
        Complex.add_re, Complex.ofReal_re]
      ring
    have hρ_eq : ρ p z = ρ p (p + E ζ) - r := by
      dsimp [ρ, boundaryGraphRho, ν]
      rw [hre_eq, hg_eq, add_sub_cancel_left]
      ring
    rw [hρ_mem_iff_p z hz_ball]
    change ρ p z < 0 ↔ ρ p (p + E ζ) < r
    rw [hρ_eq, sub_lt_zero]
  exact ⟨fun h ζ hζ => (h_pt ζ hζ).mp (h ζ hζ), fun h ζ hζ => (h_pt ζ hζ).mpr (h ζ hζ)⟩

private theorem boundaryGraphRho_pos_max_slice {n k : ℕ} {Ω U_fr : Set (Cn n)}
    {R₁ δ₁ C₂ : ℝ} (hR₁_pos : 0 < R₁) (h3R₁_lt_δ₁ : 3 * R₁ < δ₁) (hC₂_nonneg : 0 ≤ C₂)
    (hU_fr_open : IsOpen U_fr) (hfr_sub_U : frontier Ω ⊆ U_fr)
    {g_aux : Cn n × Cn n → ℝ}
    (hg_cd : ContDiffOn ℝ ∞ g_aux (U_fr ×ˢ Metric.ball (0 : Cn n) δ₁))
    (hg_inv_ν : ∀ p ∈ U_fr, ∀ w ∈ Metric.ball (0 : Cn n) δ₁, ∀ t : ℝ,
      w + (t : ℂ) • outwardUnitNormal Ω p ∈ Metric.ball (0 : Cn n) δ₁ →
      g_aux (p, w + (t : ℂ) • outwardUnitNormal Ω p) = g_aux (p, w))
    {p : Cn n} (hp : p ∈ frontier Ω) (hg_fr0_p : g_aux (p, 0) = 0)
    (htan_nonneg_p : ∀ w : Cn n,
      ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0 → ‖w‖ < 3 * R₁ → 0 ≤ -g_aux (p, w))
    (hfp_fderiv_p : ∀ w ∈ Metric.closedBall (0 : Cn n) R₁,
      ‖fderiv ℝ (fun u : Cn n => -g_aux (p, u)) w‖ ≤ C₂ * ‖w‖)
    (hν_norm_p : ‖outwardUnitNormal Ω p‖ = 1)
    (hν_inner_p : ⟪outwardUnitNormal Ω p, outwardUnitNormal Ω p⟫_ℂ = 1)
    (hρ_ball_cd_p : ContDiffOn ℝ ∞ (boundaryGraphRho Ω g_aux p) (Metric.ball p (3 * R₁)))
    {E : Cn k →L[ℂ] Cn n} (hE : Isometry E)
    {R : ℝ} (hR_pos : 0 < R) (hR_le : R ≤ R₁) :
    sSup ((fun ζ : Cn k => boundaryGraphRho Ω g_aux p (p + E ζ)) '' Metric.closedBall 0 R) ≤
      sSup ((fun ζ : Cn k => |boundaryGraphRho Ω g_aux p (p + E ζ)|) '' Metric.closedBall 0 R) ∧
    sSup ((fun ζ : Cn k => |boundaryGraphRho Ω g_aux p (p + E ζ)|) '' Metric.closedBall 0 R) ≤
      (1 + C₂ * R₁) *
        sSup ((fun ζ : Cn k => boundaryGraphRho Ω g_aux p (p + E ζ)) '' Metric.closedBall 0 R) := by
  have : ProperSpace (Cn k) := FiniteDimensional.proper ℂ (Cn k)
  let ν : Cn n → Cn n := outwardUnitNormal Ω
  let ρ : Cn n → Cn n → ℝ := boundaryGraphRho Ω g_aux
  let W : Set (Cn n × Cn n) := U_fr ×ˢ Metric.ball (0 : Cn n) δ₁
  have hW_open : IsOpen W := hU_fr_open.prod Metric.isOpen_ball
  let C₀ : ℝ := 1 + C₂ * R₁
  have hC₀_ge : 1 ≤ C₀ := by
    have : 0 ≤ C₂ * R₁ := mul_nonneg hC₂_nonneg hR₁_pos.le
    dsimp [C₀]
    linarith
  have hρ_pp : ρ p p = 0 := by simp [ρ, boundaryGraphRho, hg_fr0_p]
  let B_R : Set (Cn k) := Metric.closedBall (0 : Cn k) R
  have hBR_compact : IsCompact B_R := isCompact_closedBall (0 : Cn k) R
  have hBR_ne : B_R.Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  let G : Cn k → ℝ := fun ζ => ρ p (p + E ζ)
  have hG_cont : ContinuousOn G B_R := by
    have h_aff_cont : Continuous (fun ζ : Cn k => p + E ζ) :=
      continuous_const.add E.continuous
    refine hρ_ball_cd_p.continuousOn.comp h_aff_cont.continuousOn fun ζ hζ => ?_
    have hEζ_norm : ‖E ζ‖ = ‖ζ‖ := by
      simpa [dist_zero_right, map_zero] using hE.dist_eq ζ 0
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hEζ_norm]
    have hζR : ‖ζ‖ ≤ R := by simpa [B_R, Metric.mem_closedBall] using hζ
    linarith
  have hG_bdd : BddAbove (G '' B_R) := (hBR_compact.image_of_continuousOn hG_cont).bddAbove
  have habsG_bdd : BddAbove ((fun ζ => |G ζ|) '' B_R) :=
    (hBR_compact.image_of_continuousOn hG_cont.abs).bddAbove
  have hG0 : G 0 = 0 := by simp [G, hρ_pp]
  have hF_nonneg : 0 ≤ sSup (G '' B_R) :=
    hG0 ▸ le_csSup hG_bdd ⟨0, Metric.mem_closedBall_self hR_pos.le, rfl⟩
  refine ⟨?_, ?_⟩
  · refine csSup_le (hBR_ne.image G) ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    exact (le_abs_self (G ζ)).trans (le_csSup habsG_bdd ⟨ζ, hζ, rfl⟩)
  · have hlin_cont : Continuous (fun ζ : Cn k => ‖⟪ν p, E ζ⟫_ℂ‖) :=
      ((innerSL ℂ (ν p)).comp E).continuous.norm
    obtain ⟨ζ₀, hζ₀_mem, hζ₀_max⟩ :=
      hBR_compact.exists_isMaxOn hBR_ne hlin_cont.continuousOn
    let m₀ : ℝ := ‖⟪ν p, E ζ₀⟫_ℂ‖
    have hm₀_nonneg : 0 ≤ m₀ := norm_nonneg _
    have hm₀_le_R : m₀ ≤ R := by
      have hζ₀R : ‖ζ₀‖ ≤ R := by simpa [B_R, Metric.mem_closedBall] using hζ₀_mem
      have hEζ₀ : ‖E ζ₀‖ = ‖ζ₀‖ := by
        simpa [dist_zero_right, map_zero] using hE.dist_eq ζ₀ 0
      calc m₀ ≤ ‖ν p‖ * ‖E ζ₀‖ := norm_inner_le_norm _ _
        _ = ‖ζ₀‖ := by rw [hν_norm_p, one_mul, hEζ₀]
        _ ≤ R := hζ₀R
    have hm₀_le_F : m₀ ≤ sSup (G '' B_R) := by
      rcases eq_or_lt_of_le hm₀_nonneg with hm₀_eq | hm₀_pos
      · rw [← hm₀_eq]
        exact hF_nonneg
      · let z₀ : ℂ := ⟪ν p, E ζ₀⟫_ℂ
        let c : ℂ := starRingEnd ℂ z₀ / (m₀ : ℂ)
        have hc_norm : ‖c‖ = 1 := by
          dsimp [c]
          rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hm₀_pos.le]
          exact div_self hm₀_pos.ne'
        let ζ_star : Cn k := c • ζ₀
        have hζ_star_mem : ζ_star ∈ B_R := by
          have hζ₀R : ‖ζ₀‖ ≤ R := by simpa [B_R, Metric.mem_closedBall] using hζ₀_mem
          rw [Metric.mem_closedBall, dist_zero_right, norm_smul, hc_norm, one_mul]
          exact hζ₀R
        have hinner_star : ⟪ν p, E ζ_star⟫_ℂ = (m₀ : ℂ) := by
          dsimp [ζ_star, c]
          rw [map_smul, inner_smul_right]
          change (starRingEnd ℂ z₀ / (m₀ : ℂ)) * z₀ = (m₀ : ℂ)
          rw [div_mul_eq_mul_div, conj_mul_self_eq_norm_sq]
          have hz₀_norm : ‖z₀‖ = m₀ := rfl
          rw [hz₀_norm, Complex.ofReal_pow, sq]
          have hm₀_c_ne : (m₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hm₀_pos.ne'
          exact mul_div_cancel_right₀ (m₀ : ℂ) hm₀_c_ne
        let u_star : Cn n := E ζ_star - (m₀ : ℂ) • ν p
        have hν_ustar : ⟪ν p, u_star⟫_ℂ = 0 := by
          change ⟪ν p, E ζ_star - (m₀ : ℂ) • ν p⟫_ℂ = 0
          rw [inner_sub_right, hinner_star, inner_smul_right, hν_inner_p, mul_one, sub_self]
        have hEstar_norm : ‖E ζ_star‖ ≤ R := by
          have hE1 : ‖E ζ_star‖ = ‖ζ_star‖ := by
            simpa [dist_zero_right, map_zero] using hE.dist_eq ζ_star 0
          have hζR : ‖ζ_star‖ ≤ R := by simpa [B_R, Metric.mem_closedBall] using hζ_star_mem
          linarith
        have hustar_norm : ‖u_star‖ < 3 * R₁ := by
          dsimp [u_star]
          calc ‖E ζ_star - (m₀ : ℂ) • ν p‖
              ≤ ‖E ζ_star‖ + ‖(m₀ : ℂ) • ν p‖ := norm_sub_le _ _
            _ = ‖E ζ_star‖ + m₀ := by
                rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hm₀_pos.le,
                  hν_norm_p, mul_one]
            _ ≤ 2 * R := by linarith
            _ < 3 * R₁ := by linarith
        have hg_star : g_aux (p, E ζ_star) = g_aux (p, u_star) := by
          have hdecomp : E ζ_star = u_star + (m₀ : ℂ) • ν p := by dsimp [u_star]; abel
          rw [hdecomp]
          exact hg_inv_ν p (hfr_sub_U hp) u_star
            (Metric.mem_ball.mpr (by simpa using hustar_norm.trans h3R₁_lt_δ₁)) m₀
            (Metric.mem_ball.mpr (by
              rw [dist_zero_right, ← hdecomp]
              exact hEstar_norm.trans_lt (hR_le.trans_lt (by linarith))))
        have htan_star : 0 ≤ -g_aux (p, u_star) :=
          htan_nonneg_p u_star hν_ustar hustar_norm
        have hG_star : m₀ ≤ G ζ_star := by
          dsimp [G, ρ, boundaryGraphRho, ν]
          rw [add_sub_cancel_left, hinner_star, Complex.ofReal_re, hg_star]
          linarith
        exact hG_star.trans (le_csSup hG_bdd ⟨ζ_star, hζ_star_mem, rfl⟩)
    change sSup ((fun ζ => |G ζ|) '' B_R) ≤ C₀ * sSup (G '' B_R)
    refine csSup_le (hBR_ne.image _) ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    dsimp only
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · -- Lower bound `-(C₀ * sSup (G '' B_R)) ≤ G ζ`
      have hζR : ‖ζ‖ ≤ R := by simpa [B_R, Metric.mem_closedBall] using hζ
      have hEζ_norm : ‖E ζ‖ = ‖ζ‖ := by
        simpa [dist_zero_right, map_zero] using hE.dist_eq ζ 0
      let z₁ : ℂ := ⟪ν p, E ζ⟫_ℂ
      have hz₁_le : ‖z₁‖ ≤ m₀ := hζ₀_max hζ
      have hre_ge : -m₀ ≤ z₁.re := by
        have := Complex.abs_re_le_norm z₁
        linarith [(abs_le.mp (this.trans hz₁_le)).1]
      have him_le : |z₁.im| ≤ m₀ := (Complex.abs_im_le_norm z₁).trans hz₁_le
      let u' : Cn n := E ζ - z₁ • ν p
      have hν_u' : ⟪ν p, u'⟫_ℂ = 0 := by
        dsimp [u']
        rw [inner_sub_right, inner_smul_right, hν_inner_p, mul_one, sub_self]
      have hu'_sq : ‖u'‖ ^ 2 + ‖z₁‖ ^ 2 ≤ R ^ 2 := by
        have heq : u' + z₁ • ν p = E ζ := by dsimp [u']; abel
        have hpyth := norm_sq_ortho_add hν_norm_p hν_u' z₁
        rw [heq, hEζ_norm] at hpyth
        rw [← hpyth]
        exact pow_le_pow_left₀ (norm_nonneg ζ) hζR 2
      have hu'_ball : u' ∈ Metric.closedBall (0 : Cn n) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hsq : ‖u'‖ ^ 2 ≤ R ^ 2 := by linarith [sq_nonneg ‖z₁‖]
        by_contra hlt
        have : R ^ 2 < ‖u'‖ ^ 2 := pow_lt_pow_left₀ (lt_of_not_ge hlt) hR_pos.le (by decide)
        linarith
      let v' : Cn n := ((z₁.im : ℂ) * Complex.I) • ν p
      have huv'_ball : u' + v' ∈ Metric.closedBall (0 : Cn n) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        have hpyth := norm_sq_ortho_add hν_norm_p hν_u' ((z₁.im : ℂ) * Complex.I)
        have hnorm_im : ‖((z₁.im : ℂ) * Complex.I : ℂ)‖ ^ 2 ≤ ‖z₁‖ ^ 2 := by
          rw [norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Real.norm_eq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_im_le_norm z₁) 2
        have hsq : ‖u' + v'‖ ^ 2 ≤ R ^ 2 := by linarith
        by_contra hlt
        have : R ^ 2 < ‖u' + v'‖ ^ 2 := pow_lt_pow_left₀ (lt_of_not_ge hlt) hR_pos.le (by decide)
        linarith
      let fp : Cn n → ℝ := fun u => -g_aux (p, u)
      have hfp_Eζ : fp (E ζ) = fp (u' + v') := by
        have hdecomp : E ζ = (u' + v') + (z₁.re : ℂ) • ν p := by
          change E ζ = ((E ζ - z₁ • ν p) + ((z₁.im : ℂ) * Complex.I) • ν p) + (z₁.re : ℂ) • ν p
          rw [add_assoc, ← add_smul]
          have hz₁_eq : ((z₁.im : ℂ) * Complex.I) + (z₁.re : ℂ) = z₁ := by
            rw [add_comm]
            exact Complex.re_add_im z₁
          rw [hz₁_eq, sub_add_cancel]
        change -g_aux (p, E ζ) = -g_aux (p, u' + v')
        rw [hdecomp]
        have huv'_lt : u' + v' ∈ Metric.ball (0 : Cn n) δ₁ :=
          Metric.closedBall_subset_ball (hR_le.trans_lt (by linarith)) huv'_ball
        have hEζ_lt : (u' + v') + (z₁.re : ℂ) • ν p ∈ Metric.ball (0 : Cn n) δ₁ := by
          rw [← hdecomp, Metric.mem_ball, dist_zero_right, hEζ_norm]
          exact hζR.trans_lt (hR_le.trans_lt (by linarith))
        rw [hg_inv_ν p (hfr_sub_U hp) (u' + v') huv'_lt z₁.re hEζ_lt]
      have hfp_u'_nonneg : 0 ≤ fp u' := by
        have hu'_lt : ‖u'‖ < 3 * R₁ := by
          have hu'R : ‖u'‖ ≤ R := by simpa [Metric.mem_closedBall] using hu'_ball
          linarith
        exact htan_nonneg_p u' hν_u' hu'_lt
      have hfp_diff_on : ∀ u ∈ Metric.closedBall (0 : Cn n) R, DifferentiableAt ℝ fp u := by
        intro u hu
        have hpu_W : (p, u) ∈ W := by
          refine ⟨hfr_sub_U hp, Metric.closedBall_subset_ball ?_ hu⟩
          linarith
        exact (((hg_cd.neg.contDiffAt (hW_open.mem_nhds hpu_W)).comp u
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp))
      have hfp_bnd_on : ∀ u ∈ Metric.closedBall (0 : Cn n) R, ‖fderiv ℝ fp u‖ ≤ C₂ * R := by
        intro u hu
        have hu_R₁ : u ∈ Metric.closedBall (0 : Cn n) R₁ :=
          Metric.closedBall_subset_closedBall hR_le hu
        have hu_norm : ‖u‖ ≤ R := by simpa [Metric.mem_closedBall] using hu
        exact (hfp_fderiv_p u hu_R₁).trans (mul_le_mul_of_nonneg_left hu_norm hC₂_nonneg)
      have hmvt_fp := (convex_closedBall (0 : Cn n) R).norm_image_sub_le_of_norm_fderiv_le
        hfp_diff_on hfp_bnd_on hu'_ball huv'_ball
      rw [add_sub_cancel_left, Real.norm_eq_abs] at hmvt_fp
      have hv'_norm : ‖v'‖ = |z₁.im| := by
        dsimp [v']
        rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          Real.norm_eq_abs, hν_norm_p, mul_one]
      rw [hv'_norm] at hmvt_fp
      have hfp_ge : -(C₂ * R * m₀) ≤ fp (E ζ) := by
        rw [hfp_Eζ]
        have h1 := (abs_le.mp hmvt_fp).1
        have h2 : C₂ * R * |z₁.im| ≤ C₂ * R * m₀ :=
          mul_le_mul_of_nonneg_left him_le (mul_nonneg hC₂_nonneg hR_pos.le)
        linarith
      have hG_ge : -(C₀ * m₀) ≤ G ζ := by
        have hG_eq : G ζ = z₁.re + fp (E ζ) := by
          dsimp [G, ρ, boundaryGraphRho, ν, fp, z₁]
          rw [add_sub_cancel_left]
          ring
        rw [hG_eq]
        have hCR : C₂ * R * m₀ ≤ C₂ * R₁ * m₀ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hR_le hC₂_nonneg) hm₀_nonneg
        have hC₀m : C₀ * m₀ = m₀ + C₂ * R₁ * m₀ := by
          dsimp [C₀]
          ring
        rw [hC₀m]
        linarith
      have hC₀_nonneg : 0 ≤ C₀ := by linarith
      have hF_ge : C₀ * m₀ ≤ C₀ * sSup (G '' B_R) :=
        mul_le_mul_of_nonneg_left hm₀_le_F hC₀_nonneg
      linarith
    · exact (le_csSup hG_bdd ⟨ζ, hζ, rfl⟩).trans (le_mul_of_one_le_left hF_nonneg hC₀_ge)

private theorem pos_max_with_joint_smoothness {n : ℕ} (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ (R₁ C₀ : ℝ) (U_fr : Set (Cn n)) (ρ : Cn n → Cn n → ℝ),
      0 < R₁ ∧ 1 ≤ C₀ ∧
      IsOpen U_fr ∧ frontier Ω ⊆ U_fr ∧
      ContDiffOn ℝ ∞ (fun pw : Cn n × Cn n => ρ pw.1 (pw.1 + pw.2))
        (U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)) ∧
      ∀ p ∈ frontier Ω,
        ρ p p = 0 ∧
        IsLocalDefiningFunction ∞ Ω p (ρ p) ∧
        ContDiffOn ℝ ∞ (ρ p) (Metric.ball p (2 * R₁)) ∧
        ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
          (∀ r R : ℝ, 0 < r → r ≤ R₁ → 0 < R → R ≤ R₁ →
            ((∀ ζ : Cn k, ‖ζ‖ < R → normalCollarPt Ω p r + E ζ ∈ Ω) ↔
              (∀ ζ : Cn k, ‖ζ‖ < R → ρ p (p + E ζ) < r))) ∧
          (∀ R : ℝ, 0 < R → R ≤ R₁ →
            sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R) ≤
              sSup ((fun ζ : Cn k => |ρ p (p + E ζ)|) '' Metric.closedBall 0 R) ∧
            sSup ((fun ζ : Cn k => |ρ p (p + E ζ)|) '' Metric.closedBall 0 R) ≤
              C₀ * sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R)) := by
  have hn : 1 ≤ n := hk1.trans hkn
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded_isDomain hn hb hD
  have hfr_compact : IsCompact (frontier Ω) := isCompact_frontier_of_isBounded hb
  obtain ⟨R₁, δ₁, U_fr, g_aux, hR₁_pos, h3R₁_lt_δ₁, hU_fr_open, hfr_sub_U,
      hν_unit, hg_cd, hg_fr_jet, hg_inv_ν, hρ_joint_cd, hρ_props⟩ :=
    exists_boundary_graph_aux hn Ω hb hD hs
  have htan_nonneg : ∀ p ∈ frontier Ω, ∀ w : Cn n,
      ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0 → ‖w‖ < 3 * R₁ → 0 ≤ -g_aux (p, w) :=
    complex_tangent_nonneg_of_supports Ω hcs hR₁_pos hν_unit
      (fun p hp => (hg_fr_jet p hp).1) hρ_props
  obtain ⟨C₂, hC₂_nonneg, hfp_fderiv_bound⟩ :=
    exists_neg_g_fderiv_bound hfr_ne hfr_compact hR₁_pos h3R₁_lt_δ₁ hU_fr_open hfr_sub_U
      hg_cd (fun p hp => (hg_fr_jet p hp).2)
  have hC₀_ge : 1 ≤ 1 + C₂ * R₁ := by
    have : 0 ≤ C₂ * R₁ := mul_nonneg hC₂_nonneg hR₁_pos.le
    linarith
  refine ⟨R₁, 1 + C₂ * R₁, U_fr, boundaryGraphRho Ω g_aux, hR₁_pos, hC₀_ge,
    hU_fr_open, hfr_sub_U, hρ_joint_cd, fun p hp => ?_⟩
  rcases hν_unit p hp with ⟨hν_norm_p, hν_inner_p⟩
  rcases hρ_props p hp with ⟨hρ_ball_cd_p, hρ_fderiv_p, hρ_mem_iff_p⟩
  have hρ_pp : boundaryGraphRho Ω g_aux p p = 0 := by
    simp [boundaryGraphRho, (hg_fr_jet p hp).1]
  have hρ_ldf : IsLocalDefiningFunction ∞ Ω p (boundaryGraphRho Ω g_aux p) := by
    refine ⟨Metric.ball p (3 * R₁), Metric.ball_mem_nhds p (by positivity),
      hρ_ball_cd_p, hρ_mem_iff_p, ?_⟩
    intro hf0
    have hval := hρ_fderiv_p (outwardUnitNormal Ω p)
    rw [hf0, hν_inner_p] at hval
    simp at hval
  have hρ_cd_2R₁ : ContDiffOn ℝ ∞ (boundaryGraphRho Ω g_aux p) (Metric.ball p (2 * R₁)) :=
    hρ_ball_cd_p.mono (Metric.ball_subset_ball (by linarith))
  refine ⟨hρ_pp, hρ_ldf, hρ_cd_2R₁, fun E hE => ⟨?_, ?_⟩⟩
  · intro r R hr_pos hr_le _ hR_le
    exact boundaryGraphRho_collar_slice_iff h3R₁_lt_δ₁ hfr_sub_U hg_inv_ν hp
      hν_norm_p hν_inner_p hρ_mem_iff_p hE hr_pos hr_le hR_le
  · intro R hR_pos hR_le
    exact boundaryGraphRho_pos_max_slice hR₁_pos h3R₁_lt_δ₁ hC₂_nonneg hU_fr_open hfr_sub_U
      hg_cd hg_inv_ν hp (hg_fr_jet p hp).1 (htan_nonneg p hp) (hfp_fderiv_bound p hp)
      hν_norm_p hν_inner_p hρ_ball_cd_p hE hR_pos hR_le

/-- Positive-maximum part of `[lem:finite-jets]` (equations `(4.4)` and `(4.5)`, unconditional on
finiteness of `maxPlaneType Ω k`): there exist a uniform scale `R_* > 0`, `C₀ ≥ 1` (depending only
on `Ω` and `k`), and smooth local graph defining functions `ρ p` at `p ∈ frontier Ω` such that for
every complex linear isometry `E : ℂᵏ →L[ℂ] ℂⁿ`, `G_{p,E}(ζ) = ρ p (p + E ζ)` characterizes slice
balls at depth `0 < r ≤ R_*` via `(4.4)` and satisfies `F_{p,E}(R) ≤ ‖G_{p,E}‖_{L^∞(B_R)} ≤ C₀ F_{p,E}(R)`
for `0 < R ≤ R_*`, where `F_{p,E}(R) = sup_{‖ζ‖ ≤ R} G_{p,E}(ζ)`. -/
theorem lem_4_3_pos_max {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ (Rstar C₀ : ℝ) (ρ : Cn n → Cn n → ℝ),
      0 < Rstar ∧ 1 ≤ C₀ ∧
      ∀ p ∈ frontier Ω,
        IsLocalDefiningFunction ∞ Ω p (ρ p) ∧
        ContDiffOn ℝ ∞ (ρ p) (Metric.ball p (2 * Rstar)) ∧
        ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
          (∀ r R : ℝ, 0 < r → r ≤ Rstar → 0 < R → R ≤ Rstar →
            ((∀ ζ : Cn k, ‖ζ‖ < R → normalCollarPt Ω p r + E ζ ∈ Ω) ↔
              (∀ ζ : Cn k, ‖ζ‖ < R → ρ p (p + E ζ) < r))) ∧
          (∀ R : ℝ, 0 < R → R ≤ Rstar →
            sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R) ≤
              sSup ((fun ζ : Cn k => |ρ p (p + E ζ)|) '' Metric.closedBall 0 R) ∧
            sSup ((fun ζ : Cn k => |ρ p (p + E ζ)|) '' Metric.closedBall 0 R) ≤
              C₀ * sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R)) := by
  obtain ⟨R₁, C₀, _, ρ, hR₁, hC₀, _, _, _, hmain⟩ :=
    pos_max_with_joint_smoothness Ω hb hD hs hcs k hk1 hkn
  exact ⟨R₁, C₀, ρ, hR₁, hC₀, fun p hp => (hmain p hp).2⟩

/-! ### Stage 3: Uniform finite Taylor jet majorant comparison -/

private noncomputable def sliceInrCLM {n k : ℕ} (E : Cn k →L[ℂ] Cn n) :
    Cn k →L[ℝ] Cn n × Cn n :=
  (ContinuousLinearMap.inr ℝ (Cn n) (Cn n)).comp (E.restrictScalars ℝ)

private noncomputable def sliceJetAt {n : ℕ} (ρ : Cn n → Cn n → ℝ) (k M : ℕ)
    (pE : Cn n × (Cn k →L[ℂ] Cn n)) : JetSpace k M :=
  fun j => iteratedFDeriv ℝ (j.1 + 1) (fun ξ : Cn k => ρ pE.1 (pE.1 + pE.2 ξ)) 0

private lemma continuous_sliceInrCLM (n k : ℕ) :
    Continuous (sliceInrCLM (n := n) (k := k)) := by
  rw [Metric.continuous_iff]
  intro E₁ ε hε
  refine ⟨ε, hε, fun E₂ hdist => ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hle : ‖sliceInrCLM E₂ - sliceInrCLM E₁‖ ≤ ‖E₂ - E₁‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v => ?_
    have hv : (sliceInrCLM E₂ - sliceInrCLM E₁) v = ((0 : Cn n), (E₂ - E₁) v) := by
      simp [sliceInrCLM]
    rw [hv]
    have hnv : ‖((0 : Cn n), (E₂ - E₁) v)‖ = ‖(E₂ - E₁) v‖ := by
      change max ‖(0 : Cn n)‖ ‖(E₂ - E₁) v‖ = _
      simp
    rw [hnv]
    exact (E₂ - E₁).le_opNorm v
  exact hle.trans_lt hdist

private lemma norm_sliceInrCLM {n k : ℕ} {E : Cn k →L[ℂ] Cn n} (hE : Isometry E) (v : Cn k) :
    ‖sliceInrCLM E v‖ = ‖v‖ := by
  have hEv : ‖E v‖ = ‖v‖ := by
    simpa [dist_zero_right, map_zero] using hE.dist_eq v 0
  have hpair : ‖sliceInrCLM E v‖ = ‖E v‖ := by
    change max ‖(0 : Cn n)‖ ‖E v‖ = ‖E v‖
    simp
  exact hpair.trans hEv

private lemma slice_contDiffOn {n k : ℕ} {R₁ : ℝ} {U_fr : Set (Cn n)} {ρ : Cn n → Cn n → ℝ}
    (hρ_joint : ContDiffOn ℝ ∞ (fun pw : Cn n × Cn n => ρ pw.1 (pw.1 + pw.2))
      (U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)))
    {p : Cn n} (hp : p ∈ U_fr) {E : Cn k →L[ℂ] Cn n} (hE : Isometry E) :
    ContDiffOn ℝ ∞ (fun ξ : Cn k => ρ p (p + E ξ)) (Metric.ball (0 : Cn k) (3 * R₁)) := by
  have heq : (fun ξ : Cn k => ρ p (p + E ξ)) =
      (fun pw : Cn n × Cn n => ρ pw.1 (pw.1 + pw.2)) ∘ fun ξ => (p, E ξ) := rfl
  rw [heq]
  have hE_cd : ContDiff ℝ ∞ (fun ξ : Cn k => (p, E ξ)) :=
    contDiff_const.prodMk (E.restrictScalars ℝ).contDiff
  refine hρ_joint.comp hE_cd.contDiffOn fun ξ hξ => ⟨hp, ?_⟩
  rw [Metric.mem_ball, dist_zero_right]
  have h1 : ‖E ξ‖ = ‖ξ‖ := by simpa [dist_zero_right, map_zero] using hE.dist_eq ξ 0
  rw [h1]
  simpa [Metric.mem_ball] using hξ

private lemma iteratedFDeriv_slice_eq {n k : ℕ} {R₁ : ℝ} {U_fr : Set (Cn n)}
    (hU_fr_open : IsOpen U_fr) {ρ : Cn n → Cn n → ℝ}
    (hρ_joint : ContDiffOn ℝ ∞ (fun pw : Cn n × Cn n => ρ pw.1 (pw.1 + pw.2))
      (U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)))
    {p : Cn n} (hp : p ∈ U_fr) {E : Cn k →L[ℂ] Cn n} (hE : Isometry E)
    (m : ℕ) {ζ : Cn k} (hζ : ζ ∈ Metric.ball (0 : Cn k) (3 * R₁)) :
    iteratedFDeriv ℝ m (fun ξ : Cn k => ρ p (p + E ξ)) ζ =
      (iteratedFDeriv ℝ m (fun pw : Cn n × Cn n => ρ pw.1 (pw.1 + pw.2))
        (p, E ζ)).compContinuousLinearMap (fun _ => sliceInrCLM E) := by
  let F_ρ : Cn n × Cn n → ℝ := fun pw => ρ pw.1 (pw.1 + pw.2)
  let W₃ : Set (Cn n × Cn n) := U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)
  have hW₃_open : IsOpen W₃ := hU_fr_open.prod Metric.isOpen_ball
  let U_p : Set (Cn n × Cn n) := (fun q => (p, (0 : Cn n)) + q) ⁻¹' W₃
  have hUp_open : IsOpen U_p := hW₃_open.preimage (continuous_const.add continuous_id)
  let g_p : Cn n × Cn n → ℝ := fun q => F_ρ ((p, 0) + q)
  have hgp_cd : ContDiffOn ℝ m g_p U_p :=
    (hρ_joint.of_le (by simp)).comp (contDiff_const.add contDiff_id).contDiffOn fun _ hq => hq
  let V_E : Set (Cn k) := (sliceInrCLM E) ⁻¹' U_p
  have hVE_open : IsOpen V_E := hUp_open.preimage (sliceInrCLM E).continuous
  have hEζ_ball : E ζ ∈ Metric.ball (0 : Cn n) (3 * R₁) := by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 : ‖E ζ‖ = ‖ζ‖ := by simpa [dist_zero_right, map_zero] using hE.dist_eq ζ 0
    rw [h1]
    simpa [Metric.mem_ball] using hζ
  have hζ_Up : sliceInrCLM E ζ ∈ U_p := by
    change (p, (0 : Cn n)) + sliceInrCLM E ζ ∈ W₃
    have heq : (p, (0 : Cn n)) + sliceInrCLM E ζ = (p, E ζ) := by simp [sliceInrCLM]
    rw [heq]
    exact ⟨hp, hEζ_ball⟩
  have hζ_VE : ζ ∈ V_E := hζ_Up
  have hcomp_eq : (fun ξ : Cn k => ρ p (p + E ξ)) = g_p ∘ sliceInrCLM E := by
    ext ξ
    simp [g_p, F_ρ, sliceInrCLM]
  rw [hcomp_eq, ← iteratedFDerivWithin_of_isOpen m hVE_open hζ_VE,
    (sliceInrCLM E).iteratedFDerivWithin_comp_right hgp_cd hUp_open.uniqueDiffOn
      hVE_open.uniqueDiffOn hζ_VE le_rfl,
    iteratedFDerivWithin_of_isOpen m hUp_open hζ_Up]
  congr 1
  have htr := iteratedFDeriv_comp_add_left m (p, (0 : Cn n)) (sliceInrCLM E ζ) (f := F_ρ) (𝕜 := ℝ)
  have heq : (p, (0 : Cn n)) + sliceInrCLM E ζ = (p, E ζ) := by simp [sliceInrCLM]
  simpa [g_p, heq] using htr

private theorem exists_slice_jet_bounds {n : ℕ} (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (k M : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM_eq : (M : ℝ≥0∞) = maxPlaneType Ω k)
    {R₁ : ℝ} (hR₁ : 0 < R₁) {U_fr : Set (Cn n)}
    (hU_fr_open : IsOpen U_fr) (hfr_U : frontier Ω ⊆ U_fr)
    {ρ : Cn n → Cn n → ℝ}
    (hρ_joint : ContDiffOn ℝ ∞ (fun pw : Cn n × Cn n => ρ pw.1 (pw.1 + pw.2))
      (U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)))
    (hρ_ldf_all : ∀ p ∈ frontier Ω, ρ p p = 0 ∧ IsLocalDefiningFunction ∞ Ω p (ρ p)) :
    ∃ (c₁ κ : ℝ), 0 < c₁ ∧ 0 < κ ∧
      (∀ p ∈ frontier Ω, ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
        c₁ ≤ (∑ j : Fin M, ‖sliceJetAt ρ k M (p, E) j‖) ∧
        IsSymJet (sliceJetAt ρ k M (p, E))) ∧
      (∀ L : JetSpace k M, IsSymJet L → (∑ j : Fin M, ‖L j‖) = 1 → κ ≤ jetSupNorm L) := by
  have hn : 1 ≤ n := hk1.trans hkn
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded_isDomain hn hb hD
  have hfr_compact : IsCompact (frontier Ω) := isCompact_frontier_of_isBounded hb
  let Stief : Set (Cn k →L[ℂ] Cn n) := {E | Isometry E}
  have hStief_compact : IsCompact Stief := isCompact_isometry_clm k n
  have hStief_ne : Stief.Nonempty :=
    ⟨(cnCastLE hkn).toContinuousLinearMap, (cnCastLE hkn).isometry⟩
  let K_PE : Set (Cn n × (Cn k →L[ℂ] Cn n)) := frontier Ω ×ˢ Stief
  have hKPE_compact : IsCompact K_PE := hfr_compact.prod hStief_compact
  have hKPE_ne : K_PE.Nonempty := hfr_ne.prod hStief_ne
  let F_ρ : Cn n × Cn n → ℝ := fun pw => ρ pw.1 (pw.1 + pw.2)
  let W₃ : Set (Cn n × Cn n) := U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)
  have hW₃_open : IsOpen W₃ := hU_fr_open.prod Metric.isOpen_ball
  have hjetAt_cont : ContinuousOn (sliceJetAt ρ k M) K_PE := by
    rw [continuousOn_pi]
    intro j
    let m := j.1 + 1
    let Ψ_comp : ((Fin m → Cn k →L[ℝ] Cn n × Cn n) × ((Cn n × Cn n)[×m]→L[ℝ] ℝ)) →
        ((Cn k)[×m]→L[ℝ] ℝ) := fun q => q.2.compContinuousLinearMap q.1
    have hΨ_cont : Continuous Ψ_comp :=
      continuous_iff_continuousAt.mpr fun _ =>
        ContinuousMultilinearMap.analyticAt_uncurry_compContinuousLinearMap.continuousAt
    have h1_cont : ContinuousOn
        (fun pE : Cn n × (Cn k →L[ℂ] Cn n) => fun _ : Fin m => sliceInrCLM pE.2) K_PE :=
      (continuous_pi fun _ => (continuous_sliceInrCLM n k).comp continuous_snd).continuousOn
    have h2_cont : ContinuousOn
        (fun pE : Cn n × (Cn k →L[ℂ] Cn n) => iteratedFDeriv ℝ m F_ρ (pE.1, 0)) K_PE := by
      have hd_cont : ContinuousOn (iteratedFDeriv ℝ m F_ρ) W₃ :=
        (contDiffOn_iteratedFDeriv_of_isOpen hW₃_open hρ_joint m).continuousOn
      refine hd_cont.comp (continuous_fst.prodMk continuous_const).continuousOn ?_
      rintro ⟨p, _⟩ ⟨hp, _⟩
      exact ⟨hfr_U hp, Metric.mem_ball_self (by positivity)⟩
    have h_rhs : ContinuousOn
        (fun pE : Cn n × (Cn k →L[ℂ] Cn n) =>
          (iteratedFDeriv ℝ m F_ρ (pE.1, 0)).compContinuousLinearMap
            (fun _ => sliceInrCLM pE.2)) K_PE :=
      hΨ_cont.comp_continuousOn (h1_cont.prodMk h2_cont)
    refine h_rhs.congr ?_
    rintro ⟨p, E⟩ ⟨hp, hE⟩
    have h0 : (0 : Cn k) ∈ Metric.ball (0 : Cn k) (3 * R₁) :=
      Metric.mem_ball_self (by positivity)
    simpa [sliceJetAt, m] using iteratedFDeriv_slice_eq hU_fr_open hρ_joint (hfr_U hp) hE m h0
  have hjet_pos : ∀ pE ∈ K_PE, 0 < ∑ j : Fin M, ‖sliceJetAt ρ k M pE j‖ := by
    rintro ⟨p, E⟩ ⟨hp, hE⟩
    rcases hρ_ldf_all p hp with ⟨hρ_pp, hρ_ldf⟩
    have hindep : planeType Ω k p = planeTypeWith k (ρ p) p :=
      planeType_eq_planeTypeWith_of_indep hρ_ldf fun ρ' hρ' =>
        Cited.planeType_independent Ω k p ρ' (ρ p) hρ' hρ_ldf
    have hord_le : (planeVanishingOrder (fun ζ : Cn k => ρ p (p + E ζ)) : ℝ≥0∞) ≤ (M : ℝ≥0∞) := by
      calc (planeVanishingOrder (fun ζ : Cn k => ρ p (p + E ζ)) : ℝ≥0∞)
          ≤ planeTypeWith k (ρ p) p := le_planeTypeWith_of_isometry hE
        _ = planeType Ω k p := hindep.symm
        _ ≤ maxPlaneType Ω k := planeType_le_maxPlaneType hp
        _ = (M : ℝ≥0∞) := hM_eq.symm
    have hsum_nonneg : 0 ≤ ∑ j : Fin M, ‖sliceJetAt ρ k M (p, E) j‖ :=
      Finset.sum_nonneg fun j _ => norm_nonneg _
    refine lt_of_le_of_ne hsum_nonneg fun hzero => ?_
    have hall0 : ∀ j : Fin M, sliceJetAt ρ k M (p, E) j = 0 := by
      have h0' := (Finset.sum_eq_zero_iff_of_nonneg
        fun j _ => norm_nonneg (sliceJetAt ρ k M (p, E) j)).mp hzero.symm
      exact fun j => norm_eq_zero.mp (h0' j (Finset.mem_univ j))
    have hvan : ((M + 1 : ℕ) : ℕ∞) ≤ planeVanishingOrder (fun ζ : Cn k => ρ p (p + E ζ)) := by
      rw [natCast_le_planeVanishingOrder_iff]
      intro m hm
      rcases m with _ | m'
      · ext v
        simp [hρ_pp]
      · have hm' : m' < M := by omega
        exact hall0 ⟨m', hm'⟩
    have hle_M : ((M + 1 : ℕ) : ℝ≥0∞) ≤ (M : ℝ≥0∞) :=
      (ENat.toENNReal_mono hvan).trans hord_le
    have hnat : M + 1 ≤ M := Nat.cast_le.mp hle_M
    omega
  have hnorm_sum_cont : Continuous (fun L : JetSpace k M => ∑ j : Fin M, ‖L j‖) :=
    continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).norm
  have hsum_cont : ContinuousOn (fun pE => ∑ j : Fin M, ‖sliceJetAt ρ k M pE j‖) K_PE :=
    hnorm_sum_cont.comp_continuousOn hjetAt_cont
  obtain ⟨pE_min, hpE_min_mem, hpE_min⟩ := hKPE_compact.exists_isMinOn hKPE_ne hsum_cont
  let c₁ : ℝ := ∑ j : Fin M, ‖sliceJetAt ρ k M pE_min j‖
  have hc₁_pos : 0 < c₁ := hjet_pos pE_min hpE_min_mem
  have hjet_sym : ∀ p ∈ frontier Ω, ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
      IsSymJet (sliceJetAt ρ k M (p, E)) := by
    intro p hp E hE j v σ
    exact iteratedFDeriv_comp_perm_of_contDiffOn Metric.isOpen_ball
      (slice_contDiffOn hρ_joint (hfr_U hp) hE)
      (j.1 + 1) (Metric.mem_ball_self (by positivity)) v σ
  have hsym_ne : {L : JetSpace k M | IsSymJet L ∧ (∑ j : Fin M, ‖L j‖) = 1}.Nonempty := by
    rcases hKPE_ne with ⟨⟨p₀, E₀⟩, ⟨hp₀, hE₀⟩⟩
    let S₀ : ℝ := ∑ j : Fin M, ‖sliceJetAt ρ k M (p₀, E₀) j‖
    have hS₀_pos : 0 < S₀ := hjet_pos (p₀, E₀) ⟨hp₀, hE₀⟩
    let L₀ : JetSpace k M := fun j => S₀⁻¹ • sliceJetAt ρ k M (p₀, E₀) j
    refine ⟨L₀, ?_, ?_⟩
    · intro j v σ
      simp only [L₀, smul_apply, smul_eq_mul]
      rw [hjet_sym p₀ hp₀ E₀ hE₀ j v σ]
    · have hterm : ∀ j : Fin M, ‖L₀ j‖ = S₀⁻¹ * ‖sliceJetAt ρ k M (p₀, E₀) j‖ := by
        intro j
        dsimp [L₀]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hS₀_pos.le)]
      simp_rw [hterm, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hS₀_pos.ne'
  obtain ⟨κ, hκ_pos, hκ_le⟩ := exists_symJet_lower_bound hsym_ne
  exact ⟨c₁, κ, hc₁_pos, hκ_pos,
    fun p hp E hE => ⟨hpE_min ⟨hp, hE⟩, hjet_sym p hp E hE⟩, hκ_le⟩

private theorem exists_slice_taylor_bound {n : ℕ} (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (k M : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {R₁ : ℝ} (hR₁ : 0 < R₁) {U_fr : Set (Cn n)}
    (hU_fr_open : IsOpen U_fr) (hfr_U : frontier Ω ⊆ U_fr)
    {ρ : Cn n → Cn n → ℝ}
    (hρ_joint : ContDiffOn ℝ ∞ (fun pw : Cn n × Cn n => ρ pw.1 (pw.1 + pw.2))
      (U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)))
    (hρ_zero : ∀ p ∈ frontier Ω, ρ p p = 0) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧
      ∀ p ∈ frontier Ω, ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
        ∀ R : ℝ, 0 < R → R ≤ R₁ →
          ∀ ζ ∈ Metric.closedBall (0 : Cn k) R,
            |ρ p (p + E ζ) - jetPoly (sliceJetAt ρ k M (p, E)) ζ| ≤ C₃ * R ^ (M + 1) := by
  have hn : 1 ≤ n := hk1.trans hkn
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded_isDomain hn hb hD
  have hfr_compact : IsCompact (frontier Ω) := isCompact_frontier_of_isBounded hb
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  let F_ρ : Cn n × Cn n → ℝ := fun pw => ρ pw.1 (pw.1 + pw.2)
  let W₃ : Set (Cn n × Cn n) := U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)
  have hW₃_open : IsOpen W₃ := hU_fr_open.prod Metric.isOpen_ball
  let K_W : Set (Cn n × Cn n) := frontier Ω ×ˢ Metric.closedBall (0 : Cn n) R₁
  have hKW_compact : IsCompact K_W := hfr_compact.prod (isCompact_closedBall (0 : Cn n) R₁)
  have hKW_ne : K_W.Nonempty := hfr_ne.prod ⟨0, Metric.mem_closedBall_self hR₁.le⟩
  have hKW_sub : K_W ⊆ W₃ := by
    rintro ⟨p, w⟩ ⟨hp, hw⟩
    refine ⟨hfr_U hp, ?_⟩
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hw).trans_lt (by linarith)
  have hdM1_cont : ContinuousOn (fun pw => ‖iteratedFDeriv ℝ (M + 1) F_ρ pw‖) K_W :=
    ((contDiffOn_iteratedFDeriv_of_isOpen hW₃_open hρ_joint (M + 1)).continuousOn.mono
      hKW_sub).norm
  obtain ⟨pw_max, -, hpw_max⟩ := hKW_compact.exists_isMaxOn hKW_ne hdM1_cont
  let B_rem : ℝ := ‖iteratedFDeriv ℝ (M + 1) F_ρ pw_max‖
  have hB_rem_nonneg : 0 ≤ B_rem := norm_nonneg _
  let C₃ : ℝ := B_rem / ((M + 1).factorial : ℝ)
  have hC₃_nonneg : 0 ≤ C₃ := div_nonneg hB_rem_nonneg (Nat.cast_nonneg _)
  refine ⟨C₃, hC₃_nonneg, fun p hp E hE R hR_pos hR_le_R₁ ζ hζ => ?_⟩
  have hG_cd := slice_contDiffOn hρ_joint (hfr_U hp) hE
  have hζR : ‖ζ‖ ≤ R := by simpa [Metric.mem_closedBall] using hζ
  have hray : ∀ s ∈ Set.Ioo (-2 : ℝ) 2, s • ζ ∈ Metric.ball (0 : Cn k) (3 * R₁) := by
    intro s hs
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs]
    have hs2 : |s| ≤ 2 := (abs_lt.mpr hs).le
    calc |s| * ‖ζ‖
        ≤ 2 * R₁ := mul_le_mul hs2 (hζR.trans hR_le_R₁) (norm_nonneg ζ) (by norm_num)
      _ < 3 * R₁ := by linarith
  let ψ : ℝ → ℝ := fun t => ρ p (p + E (t • ζ))
  have hψ_cd : ContDiffOn ℝ ∞ ψ (Set.Ioo (-2 : ℝ) 2) :=
    hG_cd.comp (contDiff_id.smul contDiff_const).contDiffOn hray
  have hψ_bnd : ∀ s ∈ Set.Icc (0 : ℝ) 1,
      |iteratedDeriv (M + 1) ψ s| ≤ B_rem * R ^ (M + 1) := by
    intro s hs
    have hs_Ioo : s ∈ Set.Ioo (-2 : ℝ) 2 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    rw [iteratedDeriv_ray Metric.isOpen_ball hG_cd ζ hray (M + 1) hs_Ioo,
      iteratedFDeriv_slice_eq hU_fr_open hρ_joint (hfr_U hp) hE (M + 1) (hray s hs_Ioo),
      ContinuousMultilinearMap.compContinuousLinearMap_apply, ← Real.norm_eq_abs]
    have hEs_mem : (p, E (s • ζ)) ∈ K_W := by
      refine ⟨hp, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : ‖E (s • ζ)‖ = ‖s • ζ‖ := by
        simpa [dist_zero_right, map_zero] using hE.dist_eq (s • ζ) 0
      rw [h1, norm_smul, Real.norm_of_nonneg hs.1]
      calc s * ‖ζ‖
          ≤ 1 * R₁ := mul_le_mul hs.2 (hζR.trans hR_le_R₁) (norm_nonneg ζ) zero_le_one
        _ = R₁ := one_mul R₁
    have hop : ‖iteratedFDeriv ℝ (M + 1) F_ρ (p, E (s • ζ))‖ ≤ B_rem := hpw_max hEs_mem
    calc ‖iteratedFDeriv ℝ (M + 1) F_ρ (p, E (s • ζ)) (fun _ => sliceInrCLM E ζ)‖
        ≤ ‖iteratedFDeriv ℝ (M + 1) F_ρ (p, E (s • ζ))‖ *
            ∏ _ : Fin (M + 1), ‖sliceInrCLM E ζ‖ :=
          (iteratedFDeriv ℝ (M + 1) F_ρ (p, E (s • ζ))).le_opNorm _
      _ = ‖iteratedFDeriv ℝ (M + 1) F_ρ (p, E (s • ζ))‖ * ‖ζ‖ ^ (M + 1) := by
          simp [norm_sliceInrCLM hE ζ]
      _ ≤ B_rem * R ^ (M + 1) :=
          mul_le_mul hop (pow_le_pow_left₀ (norm_nonneg ζ) hζR (M + 1))
            (pow_nonneg (norm_nonneg ζ) _) hB_rem_nonneg
  have hrem1 := taylor_remainder_01 M hψ_cd
    (mul_nonneg hB_rem_nonneg (pow_nonneg hR_pos.le (M + 1))) hψ_bnd 1 ⟨zero_le_one, le_rfl⟩
  have hψ1 : ψ 1 = ρ p (p + E ζ) := by simp [ψ]
  have hsum_eq :
      (∑ m ∈ Finset.range (M + 1), (iteratedDeriv m ψ 0 / (m.factorial : ℝ)) * (1 : ℝ) ^ m) =
        jetPoly (sliceJetAt ρ k M (p, E)) ζ := by
    rw [Finset.sum_range_succ']
    have h0_term : (iteratedDeriv 0 ψ 0 / ((0 : ℕ).factorial : ℝ)) * (1 : ℝ) ^ 0 = 0 := by
      have hψ0 : ψ 0 = 0 := by simp [ψ, hρ_zero p hp]
      simp [hψ0]
    rw [h0_term, add_zero, Finset.sum_range]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h0_Ioo : (0 : ℝ) ∈ Set.Ioo (-2 : ℝ) 2 := by norm_num
    have hd_j := iteratedDeriv_ray Metric.isOpen_ball hG_cd ζ hray (j.1 + 1) h0_Ioo
    simp only [zero_smul] at hd_j
    rw [hd_j]
    simp only [one_pow, mul_one, div_eq_inv_mul, sliceJetAt]
  rw [hψ1, hsum_eq] at hrem1
  have hrhs_eq : B_rem * R ^ (M + 1) / ((M + 1).factorial : ℝ) * (1 : ℝ) ^ (M + 1) =
      C₃ * R ^ (M + 1) := by
    dsimp [C₃]
    ring
  rwa [hrhs_eq] at hrem1

private theorem jet_from_pos_max {n : ℕ} (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k < ⊤)
    (R₁ C₀ : ℝ) (U_fr : Set (Cn n)) (ρ : Cn n → Cn n → ℝ)
    (hR₁ : 0 < R₁) (hC₀ : 1 ≤ C₀) (hU_fr_open : IsOpen U_fr) (hfr_U : frontier Ω ⊆ U_fr)
    (hρ_joint : ContDiffOn ℝ ∞ (fun pw : Cn n × Cn n => ρ pw.1 (pw.1 + pw.2))
      (U_fr ×ˢ Metric.ball (0 : Cn n) (3 * R₁)))
    (hmain : ∀ p ∈ frontier Ω,
      ρ p p = 0 ∧
      IsLocalDefiningFunction ∞ Ω p (ρ p) ∧
      ContDiffOn ℝ ∞ (ρ p) (Metric.ball p (2 * R₁)) ∧
      ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
        (∀ r R : ℝ, 0 < r → r ≤ R₁ → 0 < R → R ≤ R₁ →
          ((∀ ζ : Cn k, ‖ζ‖ < R → normalCollarPt Ω p r + E ζ ∈ Ω) ↔
            (∀ ζ : Cn k, ‖ζ‖ < R → ρ p (p + E ζ) < r))) ∧
        (∀ R : ℝ, 0 < R → R ≤ R₁ →
          sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R) ≤
            sSup ((fun ζ : Cn k => |ρ p (p + E ζ)|) '' Metric.closedBall 0 R) ∧
          sSup ((fun ζ : Cn k => |ρ p (p + E ζ)|) '' Metric.closedBall 0 R) ≤
            C₀ * sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R))) :
    ∃ (M : ℕ) (R₂ c₁ c C : ℝ),
      1 ≤ M ∧ (M : ℝ≥0∞) = maxPlaneType Ω k ∧
      0 < R₂ ∧ R₂ ≤ R₁ ∧ 0 < c₁ ∧ 0 < c ∧ c ≤ C ∧
      ∀ p ∈ frontier Ω, ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
        c₁ ≤ (∑ j : Fin M,
          ‖iteratedFDeriv ℝ (j.1 + 1) (fun ζ : Cn k => ρ p (p + E ζ)) 0‖) ∧
        ∀ R : ℝ, 0 < R → R ≤ R₂ →
          c * (∑ j : Fin M,
            ‖iteratedFDeriv ℝ (j.1 + 1) (fun ζ : Cn k => ρ p (p + E ζ)) 0‖ *
              R ^ (j.1 + 1)) ≤
            sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R) ∧
          sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R) ≤
            C * (∑ j : Fin M,
              ‖iteratedFDeriv ℝ (j.1 + 1) (fun ζ : Cn k => ρ p (p + E ζ)) 0‖ *
                R ^ (j.1 + 1)) := by
  obtain ⟨M, hM1, hM_eq⟩ := exists_nat_eq_maxPlaneType hk1 hkn hb hD hM
  obtain ⟨c₁, κ, hc₁_pos, hκ_pos, hjet_pE, hκ_le⟩ :=
    exists_slice_jet_bounds Ω hb hD k M hk1 hkn hM_eq hR₁ hU_fr_open hfr_U hρ_joint
      fun p hp => ⟨(hmain p hp).1, (hmain p hp).2.1⟩
  obtain ⟨C₃, hC₃_nonneg, htaylor_all⟩ :=
    exists_slice_taylor_bound Ω hb hD k M hk1 hkn hR₁ hU_fr_open hfr_U hρ_joint
      fun p hp => (hmain p hp).1
  have hC₃1_pos : 0 < C₃ + 1 := by linarith
  let R₂ : ℝ := min R₁ (min 1 ((κ * c₁) / (2 * (C₃ + 1))))
  have hR₂_pos : 0 < R₂ := by
    refine lt_min hR₁ (lt_min zero_lt_one ?_)
    exact div_pos (mul_pos hκ_pos hc₁_pos) (mul_pos zero_lt_two hC₃1_pos)
  have hR₂_le_R₁ : R₂ ≤ R₁ := min_le_left _ _
  have hR₂_le_1 : R₂ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have hR₂_le_bnd : R₂ ≤ (κ * c₁) / (2 * (C₃ + 1)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  let c : ℝ := κ / (2 * C₀)
  let C : ℝ := 1 + κ / 2
  have hc_pos : 0 < c := div_pos hκ_pos (by positivity)
  have hc_le_C : c ≤ C := by
    have h1 : κ / (2 * C₀) ≤ κ / 2 :=
      div_le_div_of_nonneg_left hκ_pos.le (by norm_num) (by linarith)
    dsimp [c, C]
    linarith
  refine ⟨M, R₂, c₁, c, C, hM1, hM_eq, hR₂_pos, hR₂_le_R₁, hc₁_pos, hc_pos, hc_le_C, ?_⟩
  intro p hp E hE
  rcases hjet_pE p hp E hE with ⟨hc₁_le_pE, hjet_sym_pE⟩
  refine ⟨hc₁_le_pE, ?_⟩
  intro R hR_pos hR_le
  have : ProperSpace (Cn k) := FiniteDimensional.proper ℂ (Cn k)
  have hR_le_R₁ : R ≤ R₁ := hR_le.trans hR₂_le_R₁
  have hR_le_1 : R ≤ 1 := hR_le.trans hR₂_le_1
  let G : Cn k → ℝ := fun ζ => ρ p (p + E ζ)
  let P : Cn k → ℝ := jetPoly (sliceJetAt ρ k M (p, E))
  let J : ℝ := ∑ j : Fin M, ‖sliceJetAt ρ k M (p, E) j‖ * R ^ (j.1 + 1)
  let B_R : Set (Cn k) := Metric.closedBall (0 : Cn k) R
  have hBR_ne : B_R.Nonempty := ⟨0, Metric.mem_closedBall_self hR_pos.le⟩
  have hBR_compact : IsCompact B_R := isCompact_closedBall (0 : Cn k) R
  have hG_cont : ContinuousOn G B_R := by
    refine (slice_contDiffOn hρ_joint (hfr_U hp) hE).continuousOn.mono fun ζ hζ => ?_
    rw [Metric.mem_ball]
    exact (Metric.mem_closedBall.mp hζ).trans_lt (by linarith)
  have habsG_bdd : BddAbove ((fun ζ => |G ζ|) '' B_R) :=
    (hBR_compact.image_of_continuousOn hG_cont.abs).bddAbove
  have hJ_ge : c₁ * R ^ M ≤ J := by
    calc c₁ * R ^ M
        ≤ (∑ j : Fin M, ‖sliceJetAt ρ k M (p, E) j‖) * R ^ M :=
          mul_le_mul_of_nonneg_right hc₁_le_pE (pow_nonneg hR_pos.le M)
      _ = ∑ j : Fin M, ‖sliceJetAt ρ k M (p, E) j‖ * R ^ M := Finset.sum_mul _ _ _
      _ ≤ ∑ j : Fin M, ‖sliceJetAt ρ k M (p, E) j‖ * R ^ (j.1 + 1) := by
          refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact pow_le_pow_of_le_one hR_pos.le hR_le_1 (by omega)
  have hJ_pos : 0 < J := lt_of_lt_of_le (mul_pos hc₁_pos (pow_pos hR_pos M)) hJ_ge
  have hrem_le_J : C₃ * R ^ (M + 1) ≤ (κ / 2) * J := by
    have hCR : C₃ * R ≤ (κ * c₁) / 2 := by
      calc C₃ * R
          ≤ (C₃ + 1) * R := mul_le_mul_of_nonneg_right (by linarith) hR_pos.le
        _ ≤ (C₃ + 1) * R₂ := mul_le_mul_of_nonneg_left hR_le (by positivity)
        _ ≤ (C₃ + 1) * ((κ * c₁) / (2 * (C₃ + 1))) :=
            mul_le_mul_of_nonneg_left hR₂_le_bnd (by positivity)
        _ = (κ * c₁) / 2 := by
            have hne : C₃ + 1 ≠ 0 := by positivity
            field_simp [hne]
    calc C₃ * R ^ (M + 1)
        = (C₃ * R) * R ^ M := by rw [pow_succ]; ring
      _ ≤ ((κ * c₁) / 2) * R ^ M := mul_le_mul_of_nonneg_right hCR (pow_nonneg hR_pos.le M)
      _ = (κ / 2) * (c₁ * R ^ M) := by ring
      _ ≤ (κ / 2) * J := mul_le_mul_of_nonneg_left hJ_ge (by positivity)
  have htaylor_BR : ∀ ζ ∈ B_R, |G ζ - P ζ| ≤ C₃ * R ^ (M + 1) :=
    htaylor_all p hp E hE R hR_pos hR_le_R₁
  change c * J ≤ sSup (G '' B_R) ∧ sSup (G '' B_R) ≤ C * J
  refine ⟨?_, ?_⟩
  · -- Lower bound `c * J ≤ sSup (G '' B_R)`
    let L_R : JetSpace k M := fun j => (J⁻¹ * R ^ (j.1 + 1)) • sliceJetAt ρ k M (p, E) j
    have hLR_sym : IsSymJet L_R := by
      intro j v σ
      simp only [L_R, smul_apply, smul_eq_mul]
      rw [hjet_sym_pE j v σ]
    have hLR_sum : (∑ j : Fin M, ‖L_R j‖) = 1 := by
      have hterm : ∀ j : Fin M, ‖L_R j‖ =
          J⁻¹ * (‖sliceJetAt ρ k M (p, E) j‖ * R ^ (j.1 + 1)) := by
        intro j
        dsimp [L_R]
        have hpos_c : 0 ≤ J⁻¹ * R ^ (j.1 + 1) :=
          mul_nonneg (inv_nonneg.mpr hJ_pos.le) (pow_nonneg hR_pos.le _)
        rw [norm_smul, Real.norm_of_nonneg hpos_c]
        ring
      simp_rw [hterm, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hJ_pos.ne'
    have hκ_LR : κ ≤ jetSupNorm L_R := hκ_le L_R hLR_sym hLR_sum
    have hsup_LR_le : jetSupNorm L_R ≤
        J⁻¹ * (sSup ((fun ζ => |G ζ|) '' B_R) + (κ / 2) * J) := by
      have hB1_ne : (Metric.closedBall (0 : Cn k) 1).Nonempty :=
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩
      refine csSup_le (hB1_ne.image _) ?_
      rintro _ ⟨η, hη, rfl⟩
      have hη1 : ‖η‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hη
      have hRη_mem : R • η ∈ B_R := by
        rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg hR_pos.le]
        calc R * ‖η‖ ≤ R * 1 := mul_le_mul_of_nonneg_left hη1 hR_pos.le
          _ = R := mul_one R
      have hpoly_scale : jetPoly L_R η = J⁻¹ * P (R • η) := by
        simp only [jetPoly, P, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hsmul : sliceJetAt ρ k M (p, E) j (fun _ : Fin (j.1 + 1) => R • η) =
            R ^ (j.1 + 1) * sliceJetAt ρ k M (p, E) j (fun _ => η) := by
          simpa using (sliceJetAt ρ k M (p, E) j).map_smul_univ (fun _ => R) (fun _ => η)
        simp only [L_R, smul_apply, smul_eq_mul]
        rw [hsmul]
        ring
      dsimp only
      rw [hpoly_scale, abs_mul, abs_of_pos (inv_pos.mpr hJ_pos)]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hJ_pos.le)
      have hG_le_sup : |G (R • η)| ≤ sSup ((fun ζ => |G ζ|) '' B_R) :=
        le_csSup habsG_bdd ⟨R • η, hRη_mem, rfl⟩
      have hrem_η : |G (R • η) - P (R • η)| ≤ (κ / 2) * J :=
        (htaylor_BR (R • η) hRη_mem).trans hrem_le_J
      have htri : |P (R • η)| ≤ |G (R • η)| + |G (R • η) - P (R • η)| := by
        have := abs_sub_le (P (R • η)) (G (R • η)) 0
        rw [sub_zero, sub_zero, abs_sub_comm] at this
        linarith
      linarith
    have hκJ : κ * J ≤ sSup ((fun ζ => |G ζ|) '' B_R) + (κ / 2) * J := by
      have h1 := mul_le_mul_of_nonneg_left (hκ_LR.trans hsup_LR_le) hJ_pos.le
      rw [mul_inv_cancel_left₀ hJ_pos.ne'] at h1
      linarith
    have habs_ge : (κ / 2) * J ≤ sSup ((fun ζ => |G ζ|) '' B_R) := by linarith
    have hpos_max : sSup ((fun ζ => |G ζ|) '' B_R) ≤ C₀ * sSup (G '' B_R) :=
      (((hmain p hp).2.2.2 E hE).2 R hR_pos hR_le_R₁).2
    have hC₀_pos : 0 < C₀ := by linarith
    have hcJ_eq : c * J = ((κ / 2) * J) / C₀ := by
      dsimp [c]
      ring
    rw [hcJ_eq, div_le_iff₀ hC₀_pos]
    have hmul : sSup (G '' B_R) * C₀ = C₀ * sSup (G '' B_R) := mul_comm _ _
    rw [hmul]
    exact habs_ge.trans hpos_max
  · -- Upper bound `sSup (G '' B_R) ≤ C * J`
    refine csSup_le (hBR_ne.image G) ?_
    rintro _ ⟨ζ, hζ, rfl⟩
    have hζR : ‖ζ‖ ≤ R := by simpa [B_R, Metric.mem_closedBall] using hζ
    have hP_le_J : |P ζ| ≤ J := by
      rw [← Real.norm_eq_abs]
      refine (norm_sum_le Finset.univ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))]
      have h1 : (((j.1 + 1).factorial : ℝ))⁻¹ ≤ 1 := by
        refine inv_le_one_of_one_le₀ ?_
        exact_mod_cast Nat.factorial_pos (j.1 + 1)
      have h2 : ‖sliceJetAt ρ k M (p, E) j (fun _ => ζ)‖ ≤
          ‖sliceJetAt ρ k M (p, E) j‖ * R ^ (j.1 + 1) := by
        calc ‖sliceJetAt ρ k M (p, E) j (fun _ => ζ)‖
            ≤ ‖sliceJetAt ρ k M (p, E) j‖ * ∏ _ : Fin (j.1 + 1), ‖ζ‖ :=
              (sliceJetAt ρ k M (p, E) j).le_opNorm _
          _ = ‖sliceJetAt ρ k M (p, E) j‖ * ‖ζ‖ ^ (j.1 + 1) := by simp
          _ ≤ ‖sliceJetAt ρ k M (p, E) j‖ * R ^ (j.1 + 1) :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ζ) hζR (j.1 + 1))
                (norm_nonneg _)
      calc (((j.1 + 1).factorial : ℝ))⁻¹ * ‖sliceJetAt ρ k M (p, E) j (fun _ => ζ)‖
          ≤ 1 * (‖sliceJetAt ρ k M (p, E) j‖ * R ^ (j.1 + 1)) :=
            mul_le_mul h1 h2 (norm_nonneg _) zero_le_one
        _ = ‖sliceJetAt ρ k M (p, E) j‖ * R ^ (j.1 + 1) := one_mul _
    have hrem_ζ : |G ζ - P ζ| ≤ (κ / 2) * J := (htaylor_BR ζ hζ).trans hrem_le_J
    have hP_le : P ζ ≤ |P ζ| := le_abs_self _
    have hGP_le : G ζ - P ζ ≤ |G ζ - P ζ| := le_abs_self _
    have hCJ : C * J = J + (κ / 2) * J := by
      dsimp [C]
      ring
    rw [hCJ]
    linarith

/-- Finite-jet comparison part of `[lem:finite-jets]` (equations `(4.6)`–`(4.7)`): when
`maxPlaneType Ω k < ⊤`, with integer `M = maxPlaneType Ω k ≥ 1`, there exist `R_* > 0`, `c₁ > 0`,
and `0 < c ≤ C` (depending only on `Ω` and `k`, chosen before `p`, `E`, `R`) such that the degree-`M`
Taylor jet majorant `J_{p,E}(R) = ∑_{j=0}^{M-1} ‖D^{j+1}(ζ ↦ ρ p (p + E ζ))(0)‖ R^{j+1}` has
coefficient sum bounded below by `c₁` and satisfies `c J_{p,E}(R) ≤ F_{p,E}(R) ≤ C J_{p,E}(R)` for
all `0 < R ≤ R_*`. -/
theorem lem_4_3_jet {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k < ⊤) :
    ∃ (M : ℕ) (Rstar c₁ c C : ℝ) (ρ : Cn n → Cn n → ℝ),
      1 ≤ M ∧ (M : ℝ≥0∞) = maxPlaneType Ω k ∧
      0 < Rstar ∧ 0 < c₁ ∧ 0 < c ∧ c ≤ C ∧
      ∀ p ∈ frontier Ω,
        IsLocalDefiningFunction ∞ Ω p (ρ p) ∧
        ContDiffOn ℝ ∞ (ρ p) (Metric.ball p (2 * Rstar)) ∧
        ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
          (∀ r R : ℝ, 0 < r → r ≤ Rstar → 0 < R → R ≤ Rstar →
            ((∀ ζ : Cn k, ‖ζ‖ < R → normalCollarPt Ω p r + E ζ ∈ Ω) ↔
              (∀ ζ : Cn k, ‖ζ‖ < R → ρ p (p + E ζ) < r))) ∧
          c₁ ≤ (∑ j : Fin M,
            ‖iteratedFDeriv ℝ (j.1 + 1) (fun ζ : Cn k => ρ p (p + E ζ)) 0‖) ∧
          (∀ R : ℝ, 0 < R → R ≤ Rstar →
            c * (∑ j : Fin M,
              ‖iteratedFDeriv ℝ (j.1 + 1) (fun ζ : Cn k => ρ p (p + E ζ)) 0‖ *
                R ^ (j.1 + 1)) ≤
              sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R) ∧
            sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R) ≤
              C * (∑ j : Fin M,
                ‖iteratedFDeriv ℝ (j.1 + 1) (fun ζ : Cn k => ρ p (p + E ζ)) 0‖ *
                  R ^ (j.1 + 1))) := by
  obtain ⟨R₁, C₀, U_fr, ρ, hR₁, hC₀, hU_open, hfr_U, hρ_joint, hmain⟩ :=
    pos_max_with_joint_smoothness Ω hb hD hs hcs k hk1 hkn
  obtain ⟨M, R₂, c₁, c, C, hM1, hM_eq, hR₂_pos, hR₂_le, hc₁_pos, hc_pos, hcC, hjet⟩ :=
    jet_from_pos_max Ω hb hD k hk1 hkn hM R₁ C₀ U_fr ρ hR₁ hC₀ hU_open hfr_U hρ_joint hmain
  refine ⟨M, R₂, c₁, c, C, ρ, hM1, hM_eq, hR₂_pos, hc₁_pos, hc_pos, hcC, fun p hp => ?_⟩
  rcases hmain p hp with ⟨_, hldf, hcd, hE_prop⟩
  refine ⟨hldf, hcd.mono (Metric.ball_subset_ball (by linarith)), fun E hE => ?_⟩
  rcases hjet p hp E hE with ⟨hc₁_E, hjet_E⟩
  refine ⟨fun r R hr_pos hr_le hR_pos hR_le =>
    (hE_prop E hE).1 r R hr_pos (hr_le.trans hR₂_le) hR_pos (hR_le.trans hR₂_le),
    hc₁_E, hjet_E⟩

/-- [lem:finite-jets] **Lemma 4.3** (Uniform finite jets on fixed planes). Let `Ω ⋐ ℂⁿ` be a bounded
domain with `C^∞` boundary (`HasSmoothBoundary Ω`) satisfying `HasComplexSupports Ω`, and let
`1 ≤ k ≤ n`.
1. There exist `R_* > 0`, `C₀ ≥ 1` (independent of `p` and `E`), and smooth local graph defining
 functions `ρ p` at `p ∈ frontier Ω` such that for every complex linear isometry
 `E : ℂᵏ →L[ℂ] ℂⁿ`, `G_{p,E}(ζ) = ρ p (p + E ζ)` characterizes centered slice balls via `(4.4)`
 and its maximum `F_{p,E}(R) = sup_{‖ζ‖ ≤ R} G_{p,E}(ζ)` satisfies
 `F_{p,E}(R) ≤ sup_{‖ζ‖ ≤ R} |G_{p,E}(ζ)| ≤ C₀ F_{p,E}(R)` for all `0 < R ≤ R_*`.
2. If `maxPlaneType Ω k < ⊤`, then there exist `M ≥ 1` with `(M : ℝ≥0∞) = maxPlaneType Ω k`,
 `c₁ > 0`, and `0 < c ≤ C` (all independent of `p`, `E`, and `R`, quantified before them) such
 that the Taylor jet majorants
 `J_{p,E}(R) = ∑_{j=0}^{M-1} ‖D^{j+1} G_{p,E}(0)‖ R^{j+1}` satisfy `∑_j ‖D^{j+1} G_{p,E}(0)‖ ≥ c₁`
 and `c J_{p,E}(R) ≤ F_{p,E}(R) ≤ C J_{p,E}(R)` for all `0 < R ≤ R_*`. -/
theorem lem_4_3 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ∃ (Rstar C₀ : ℝ) (ρ : Cn n → Cn n → ℝ),
      0 < Rstar ∧ 1 ≤ C₀ ∧
      (∀ p ∈ frontier Ω,
        IsLocalDefiningFunction ∞ Ω p (ρ p) ∧
        ContDiffOn ℝ ∞ (ρ p) (Metric.ball p (2 * Rstar)) ∧
        ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
          (∀ r R : ℝ, 0 < r → r ≤ Rstar → 0 < R → R ≤ Rstar →
            ((∀ ζ : Cn k, ‖ζ‖ < R → normalCollarPt Ω p r + E ζ ∈ Ω) ↔
              (∀ ζ : Cn k, ‖ζ‖ < R → ρ p (p + E ζ) < r))) ∧
          (∀ R : ℝ, 0 < R → R ≤ Rstar →
            sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R) ≤
              sSup ((fun ζ : Cn k => |ρ p (p + E ζ)|) '' Metric.closedBall 0 R) ∧
            sSup ((fun ζ : Cn k => |ρ p (p + E ζ)|) '' Metric.closedBall 0 R) ≤
              C₀ * sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R))) ∧
      (maxPlaneType Ω k < ⊤ →
        ∃ (M : ℕ) (c₁ c C : ℝ),
          1 ≤ M ∧ (M : ℝ≥0∞) = maxPlaneType Ω k ∧
          0 < c₁ ∧ 0 < c ∧ c ≤ C ∧
          ∀ p ∈ frontier Ω, ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
            c₁ ≤ (∑ j : Fin M,
              ‖iteratedFDeriv ℝ (j.1 + 1) (fun ζ : Cn k => ρ p (p + E ζ)) 0‖) ∧
            ∀ R : ℝ, 0 < R → R ≤ Rstar →
              c * (∑ j : Fin M,
                ‖iteratedFDeriv ℝ (j.1 + 1) (fun ζ : Cn k => ρ p (p + E ζ)) 0‖ *
                  R ^ (j.1 + 1)) ≤
                sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R) ∧
              sSup ((fun ζ : Cn k => ρ p (p + E ζ)) '' Metric.closedBall 0 R) ≤
                C * (∑ j : Fin M,
                  ‖iteratedFDeriv ℝ (j.1 + 1) (fun ζ : Cn k => ρ p (p + E ζ)) 0‖ *
                    R ^ (j.1 + 1))) := by
  obtain ⟨R₁, C₀, U_fr, ρ, hR₁, hC₀, hU_open, hfr_U, hρ_joint, hmain⟩ :=
    pos_max_with_joint_smoothness Ω hb hD hs hcs k hk1 hkn
  by_cases hM : maxPlaneType Ω k < ⊤
  · obtain ⟨M, R₂, c₁, c, C, hM1, hM_eq, hR₂_pos, hR₂_le, hc₁_pos, hc_pos, hcC, hjet⟩ :=
      jet_from_pos_max Ω hb hD k hk1 hkn hM R₁ C₀ U_fr ρ hR₁ hC₀ hU_open hfr_U hρ_joint hmain
    refine ⟨R₂, C₀, ρ, hR₂_pos, hC₀, fun p hp => ?_,
      fun _ => ⟨M, c₁, c, C, hM1, hM_eq, hc₁_pos, hc_pos, hcC, hjet⟩⟩
    rcases hmain p hp with ⟨_, hldf, hcd, hE_prop⟩
    refine ⟨hldf, hcd.mono (Metric.ball_subset_ball (by linarith)), fun E hE => ?_⟩
    exact ⟨fun r R hr_pos hr_le hR_pos hR_le =>
      (hE_prop E hE).1 r R hr_pos (hr_le.trans hR₂_le) hR_pos (hR_le.trans hR₂_le),
      fun R hR_pos hR_le => (hE_prop E hE).2 R hR_pos (hR_le.trans hR₂_le)⟩
  · exact ⟨R₁, C₀, ρ, hR₁, hC₀, fun p hp => (hmain p hp).2, fun h => False.elim (hM h)⟩

end CConvexGromov.Paper
