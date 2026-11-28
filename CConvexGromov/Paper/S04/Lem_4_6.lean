import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.Dangelo
import CConvexGromov.Cited.SignedDistance
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Dimension.Finrank

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 4, Lemma 4.6: Infinite-contact complex tangent plane and slice radius

Paper, §4.2 (`[lem:infinite-plane]`): when `M_k(Ω) = ∞`, construction of a boundary point
`p ∈ ∂Ω` and a complex `k`-plane `V ⊆ T_p^ℂ ∂Ω` whose local boundary slice graph is nonnegative,
vanishes to infinite order at `0`, and is not identically zero near `0`, together with the slow
decay `(4.10)` of `τ(r) = R_Ω(p_r; V)`.
-/

namespace CConvexGromov.Paper

open CConvexGromov Set
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### Private helper lemmas for Lemma 4.6 -/

/-- `signedDist Ω` is a `C^∞` local defining function at every `q ∈ frontier Ω` once it is `C^∞`
with unit gradient on `tubularNbhd Ω r₀`. -/
private lemma signedDist_isLocalDefiningFunction {n : ℕ} {Ω : Set (Cn n)} {r₀ : ℝ}
    (hD : IsDomain Ω) (hr₀ : 0 < r₀)
    (hcd_d : ContDiffOn ℝ ∞ (signedDist Ω) (tubularNbhd Ω r₀))
    (hgrad_norm : ∀ x ∈ tubularNbhd Ω r₀, ‖realGrad (signedDist Ω) x‖ = 1)
    {q : Cn n} (hq : q ∈ frontier Ω) :
    IsLocalDefiningFunction ∞ Ω q (signedDist Ω) := by
  have hfr_ne : (frontier Ω).Nonempty := ⟨q, hq⟩
  refine ⟨tubularNbhd Ω r₀, tubularNbhd_mem_nhds hr₀ hq, hcd_d,
    fun x _ => (signedDist_neg_iff hD.isOpen hfr_ne x).symm, ?_⟩
  intro hdf0
  have hq_tub : q ∈ tubularNbhd Ω r₀ := frontier_subset_tubularNbhd hr₀ hq
  have hnorm1 : ‖realGrad (signedDist Ω) q‖ = 1 := hgrad_norm q hq_tub
  have hval : fderiv ℝ (signedDist Ω) q (realGrad (signedDist Ω) q) = 1 := by
    rw [← re_inner_realGrad, inner_self_eq_norm_sq_to_K, hnorm1]
    simp
  rw [hdf0, zero_apply] at hval
  exact zero_ne_one hval

/-- Complex support tangency: if `HasComplexSupports Ω` holds, then at any `q ∈ frontier Ω`,
every complex tangent vector `w` (`⟪outwardUnitNormal Ω q, w⟫_ℂ = 0`) satisfies `q + w ∉ Ω`. -/
private lemma add_notMem_of_inner_outwardUnitNormal_eq_zero {n : ℕ} {Ω : Set (Cn n)} {r₀ : ℝ}
    (hD : IsDomain Ω) (hcs : HasComplexSupports Ω) (hr₀ : 0 < r₀)
    (hcd_d : ContDiffOn ℝ ∞ (signedDist Ω) (tubularNbhd Ω r₀))
    (hgrad_norm : ∀ x ∈ tubularNbhd Ω r₀, ‖realGrad (signedDist Ω) x‖ = 1)
    {q : Cn n} (hq : q ∈ frontier Ω) {w : Cn n} (hw : ⟪outwardUnitNormal Ω q, w⟫_ℂ = 0) :
    q + w ∉ Ω := by
  have hfr_ne : (frontier Ω).Nonempty := ⟨q, hq⟩
  obtain ⟨ℓ, hsupp⟩ := hcs.exists_at hq
  let ν : Cn n := outwardUnitNormal Ω q
  have hν_norm : ‖ν‖ = 1 := hgrad_norm q (frontier_subset_tubularNbhd hr₀ hq)
  have hdiff_q : DifferentiableAt ℝ (signedDist Ω) q :=
    (hcd_d.contDiffAt (tubularNbhd_mem_nhds hr₀ hq)).differentiableAt (by simp)
  have hker : ∀ v : Cn n, ℓ v = 0 → ⟪ν, v⟫_ℂ = 0 := by
    intro v hℓv
    by_contra hzv
    set z : ℂ := ⟪ν, v⟫_ℂ
    let u : Cn n := (-z⁻¹) • v
    have hinner_u : ⟪ν, u⟫_ℂ = -1 := by
      dsimp [u]
      rw [inner_smul_right, neg_mul, inv_mul_cancel₀ hzv]
    have hdf_u : fderiv ℝ (signedDist Ω) q u = -1 := by
      rw [← re_inner_realGrad]
      change (⟪ν, u⟫_ℂ).re = -1
      rw [hinner_u]
      simp
    have hu_ne : u ≠ 0 := by
      intro hu0
      rw [hu0, map_zero] at hdf_u
      norm_num at hdf_u
    have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
    set c : ℝ := 1 / (2 * ‖u‖)
    have hc_pos : 0 < c := div_pos zero_lt_one (by positivity)
    have ho : ∀ᶠ x in 𝓝 q,
        ‖signedDist Ω x - signedDist Ω q - fderiv ℝ (signedDist Ω) q (x - q)‖ ≤ c * ‖x - q‖ :=
      hdiff_q.hasFDerivAt.isLittleO.bound hc_pos
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp ho
    let t : ℝ := δ / (2 * ‖u‖)
    have ht_pos : 0 < t := div_pos hδ_pos (by positivity)
    have htu_norm : ‖t • u‖ = δ / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp [t]
      field_simp [hu_pos.ne']
    have hx_ball : q + t • u ∈ Metric.ball q δ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, htu_norm]
      exact half_lt_self hδ_pos
    have hxo : ‖signedDist Ω (q + t • u) - signedDist Ω q -
        fderiv ℝ (signedDist Ω) q ((q + t • u) - q)‖ ≤ c * ‖(q + t • u) - q‖ :=
      hball hx_ball
    rw [signedDist_eq_zero_of_mem_frontier hq, sub_zero, add_sub_cancel_left,
      map_smul, smul_eq_mul, hdf_u, mul_neg_one, Real.norm_eq_abs] at hxo
    have hctu : c * ‖t • u‖ = t / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
      dsimp [c]
      field_simp [hu_pos.ne']
    rw [hctu] at hxo
    have hd_neg : signedDist Ω (q + t • u) < 0 := by
      have h1 := (abs_le.mp hxo).2
      linarith
    have hx_mem : q + t • u ∈ Ω := (signedDist_neg_iff hD.isOpen hfr_ne _).mp hd_neg
    have hℓx : ℓ (q + t • u) = ℓ q := by
      have hsmul : ((t : ℂ) • u : Cn n) = t • u := by ext i; simp
      rw [← hsmul, map_add, map_smul]
      dsimp [u]
      rw [map_smul, hℓv]
      simp
    exact hsupp.apply_ne_of_mem hx_mem hℓx
  have hinner_ν : ⟪ν, ν⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hν_norm]
    simp
  have hℓν_ne : ℓ ν ≠ 0 := by
    intro h0
    have := hker ν h0
    rw [hinner_ν] at this
    exact one_ne_zero this
  let v : Cn n := w - (ℓ w / ℓ ν) • ν
  have hℓv : ℓ v = 0 := by
    dsimp [v]
    rw [map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hℓν_ne, sub_self]
  have hv_orth : ⟪ν, v⟫_ℂ = 0 := hker v hℓv
  have hℓw : ℓ w = 0 := by
    dsimp [v] at hv_orth
    rw [inner_sub_right, inner_smul_right, hw, hinner_ν, mul_one, zero_sub, neg_eq_zero,
      div_eq_zero_iff] at hv_orth
    exact hv_orth.resolve_right hℓν_ne
  intro hmem
  apply hsupp.apply_ne_of_mem hmem
  rw [map_add, hℓw, add_zero]

/-- If `ζ ↦ signedDist Ω (q + E ζ)` vanishes to infinite order at `0` for `q ∈ frontier Ω`,
then `E` maps into the complex tangent space `T_q^ℂ ∂Ω`. -/
private lemma inner_outwardUnitNormal_eq_zero_of_planeVanishingOrder_eq_top {n k : ℕ}
    {Ω : Set (Cn n)} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcd_d : ContDiffOn ℝ ∞ (signedDist Ω) (tubularNbhd Ω r₀))
    {q : Cn n} (hq : q ∈ frontier Ω) {E : Cn k →L[ℂ] Cn n}
    (hvan : planeVanishingOrder (fun ζ : Cn k => signedDist Ω (q + E ζ)) = ⊤) (ζ : Cn k) :
    ⟪outwardUnitNormal Ω q, E ζ⟫_ℂ = 0 := by
  have h2 : (2 : ℕ∞) ≤ planeVanishingOrder (fun ζ' : Cn k => signedDist Ω (q + E ζ')) := by
    rw [hvan]
    exact le_top
  have hdf0 : fderiv ℝ (fun ζ' : Cn k => signedDist Ω (q + E ζ')) 0 = 0 :=
    (two_le_planeVanishingOrder_iff.mp h2).2
  have hdiff_q : DifferentiableAt ℝ (signedDist Ω) q :=
    (hcd_d.contDiffAt (tubularNbhd_mem_nhds hr₀ hq)).differentiableAt (by simp)
  have hcomp_fderiv : ∀ ξ : Cn k,
      (⟪outwardUnitNormal Ω q, E ξ⟫_ℂ).re = 0 := by
    intro ξ
    have haff : HasFDerivAt (fun ζ' : Cn k => q + E ζ') (E.restrictScalars ℝ) 0 :=
      ((E.restrictScalars ℝ).hasFDerivAt (x := (0 : Cn k))).const_add q
    have hq0 : q + E 0 = q := by simp
    have hd_at : HasFDerivAt (signedDist Ω) (fderiv ℝ (signedDist Ω) q) (q + E 0) := by
      rw [hq0]
      exact hdiff_q.hasFDerivAt
    have hcomp := (hd_at.comp (0 : Cn k) haff).fderiv
    change fderiv ℝ (fun ζ' : Cn k => signedDist Ω (q + E ζ')) 0 = _ at hcomp
    rw [hdf0] at hcomp
    have hval := congrArg (fun L : Cn k →L[ℝ] ℝ => L ξ) hcomp.symm
    simp only [zero_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.coe_restrictScalars'] at hval
    rw [← re_inner_realGrad] at hval
    exact hval
  apply Complex.ext
  · simpa using hcomp_fderiv ζ
  · have him := hcomp_fderiv (Complex.I • ζ)
    rw [map_smul, inner_smul_right] at him
    simpa using him

/-- Steps 1 & 2 of Lemma 4.6: locate `p ∈ frontier Ω` and an isometric `ℂ`-linear embedding
`E : Cn k →L[ℂ] Cn n` such that `ζ ↦ signedDist Ω (p + E ζ)` vanishes to infinite order at `0`,
while every ball around `0` contains points `ζ` with `p + E ζ ∉ frontier Ω`. -/
private lemma exists_infinite_plane_point {n k : ℕ} {Ω : Set (Cn n)} {r₀ : ℝ}
    (hb : Bornology.IsBounded Ω) (hk1 : 1 ≤ k) (hM : maxPlaneType Ω k = ⊤) (hr₀ : 0 < r₀)
    (hcd_d : ContDiffOn ℝ ∞ (signedDist Ω) (tubularNbhd Ω r₀))
    (hd_loc : ∀ q ∈ frontier Ω, IsLocalDefiningFunction ∞ Ω q (signedDist Ω)) :
    ∃ (p : Cn n) (E : Cn k →L[ℂ] Cn n),
      p ∈ frontier Ω ∧ Isometry E ∧
      planeVanishingOrder (fun ζ : Cn k => signedDist Ω (p + E ζ)) = ⊤ ∧
      (∀ δ : ℝ, 0 < δ → ∃ ζ : Cn k, ‖ζ‖ < δ ∧ p + E ζ ∉ frontier Ω) := by
  have hex₀ : ∃ p₀ ∈ frontier Ω, ∃ E₀ : Cn k →L[ℂ] Cn n,
      Isometry E₀ ∧ planeVanishingOrder (fun ζ : Cn k => signedDist Ω (p₀ + E₀ ζ)) = ⊤ := by
    by_contra hno
    push Not at hno
    have hfin : ∀ p ∈ frontier Ω, ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
        planeVanishingOrder (fun ζ : Cn k => signedDist Ω (p + E ζ)) < ⊤ := fun p hp E hE =>
      lt_top_iff_ne_top.mpr (hno p hp E hE)
    have hlt := maxPlaneType_lt_top_of_globalDefiningFunction hb
      (isOpen_tubularNbhd Ω r₀) (frontier_subset_tubularNbhd hr₀) hcd_d hd_loc hfin
    rw [hM] at hlt
    exact lt_irrefl ⊤ hlt
  obtain ⟨p₀, hp₀, E₀, hE₀, hvan₀⟩ := hex₀
  let Z : Set (Cn k) := {ζ : Cn k | p₀ + E₀ ζ ∈ frontier Ω}
  have hZ_closed : IsClosed Z :=
    isClosed_frontier.preimage (continuous_const.add E₀.continuous)
  have hZ_bdd : Bornology.IsBounded Z := by
    have hb_fr : Bornology.IsBounded (frontier Ω) :=
      hb.closure.subset frontier_subset_closure
    obtain ⟨C, hC⟩ := hb_fr.subset_closedBall (0 : Cn n)
    refine (Metric.isBounded_closedBall (x := (0 : Cn k)) (r := C + ‖p₀‖)).subset ?_
    intro ζ hζ
    have hmem_cb : p₀ + E₀ ζ ∈ Metric.closedBall (0 : Cn n) C := hC hζ
    rw [Metric.mem_closedBall, dist_zero_right] at hmem_cb ⊢
    have hnorm_eq : ‖ζ‖ = ‖E₀ ζ‖ := by
      simpa [dist_zero_right, map_zero] using (hE₀.dist_eq ζ 0).symm
    rw [hnorm_eq]
    calc ‖E₀ ζ‖ = ‖(p₀ + E₀ ζ) - p₀‖ := by rw [add_sub_cancel_left]
      _ ≤ ‖p₀ + E₀ ζ‖ + ‖p₀‖ := norm_sub_le _ _
      _ ≤ C + ‖p₀‖ := add_le_add_left hmem_cb _
  by_cases h0_int : (0 : Cn k) ∈ interior Z
  · let O : Set (Cn k) := interior Z
    have hO_open : IsOpen O := isOpen_interior
    have hO_bdd : Bornology.IsBounded O := hZ_bdd.subset interior_subset
    obtain ⟨ζ₁, hζ₁_fr⟩ := frontier_nonempty_of_isBounded hk1 ⟨0, h0_int⟩ hO_bdd
    have hζ₁_cl : ζ₁ ∈ closure O := hζ₁_fr.1
    have hζ₁_not_O : ζ₁ ∉ O := by
      simpa [O, interior_interior] using hζ₁_fr.2
    have hζ₁_Z : ζ₁ ∈ Z := (closure_minimal interior_subset hZ_closed) hζ₁_cl
    let p : Cn n := p₀ + E₀ ζ₁
    have hp : p ∈ frontier Ω := hζ₁_Z
    refine ⟨p, E₀, hp, hE₀, ?_, ?_⟩
    · let F₀ : Cn k → ℝ := fun ξ => signedDist Ω (p₀ + E₀ ξ)
      have hF₀_zero_on_O : ∀ ξ ∈ O, ∀ m : ℕ, iteratedFDeriv ℝ m F₀ ξ = 0 := by
        intro ξ hξ m
        have hev : F₀ =ᶠ[𝓝 ξ] (fun _ : Cn k => (0 : ℝ)) := by
          filter_upwards [hO_open.mem_nhds hξ] with y hy
          have hyZ : y ∈ Z := interior_subset (s := Z) hy
          exact signedDist_eq_zero_of_mem_frontier hyZ
        rw [(hev.iteratedFDeriv ℝ m).eq_of_nhds]
        simp
      let U₀ : Set (Cn k) := (fun ξ : Cn k => p₀ + E₀ ξ) ⁻¹' tubularNbhd Ω r₀
      have hU₀_open : IsOpen U₀ :=
        (isOpen_tubularNbhd Ω r₀).preimage (continuous_const.add E₀.continuous)
      have hζ₁_U₀ : ζ₁ ∈ U₀ := frontier_subset_tubularNbhd hr₀ hp
      have hcd_F₀_U₀ : ContDiffOn ℝ ∞ F₀ U₀ :=
        hcd_d.comp (contDiff_const.add (E₀.restrictScalars ℝ).contDiff).contDiffOn
          (fun _ h => h)
      have hcdAt_ζ₁ : ContDiffAt ℝ ∞ F₀ ζ₁ :=
        hcd_F₀_U₀.contDiffAt (hU₀_open.mem_nhds hζ₁_U₀)
      have hF₀_ζ₁ : ∀ m : ℕ, iteratedFDeriv ℝ m F₀ ζ₁ = 0 := by
        intro m
        by_contra hne
        have hr_pos : 0 < ‖iteratedFDeriv ℝ m F₀ ζ₁‖ := norm_pos_iff.mpr hne
        have hcont_m : ContinuousAt (fun ξ : Cn k => ‖iteratedFDeriv ℝ m F₀ ξ‖) ζ₁ :=
          (hcdAt_ζ₁.continuousAt_iteratedFDeriv (by simp)).norm
        have hnhds : {ξ : Cn k | ‖iteratedFDeriv ℝ m F₀ ζ₁‖ / 2 <
            ‖iteratedFDeriv ℝ m F₀ ξ‖} ∈ 𝓝 ζ₁ :=
          hcont_m.preimage_mem_nhds (isOpen_Ioi.mem_nhds (half_lt_self hr_pos))
        obtain ⟨ξ, hξ_gt, hξ_O⟩ := mem_closure_iff_nhds.mp hζ₁_cl _ hnhds
        have hξ_gt' : ‖iteratedFDeriv ℝ m F₀ ζ₁‖ / 2 < ‖iteratedFDeriv ℝ m F₀ ξ‖ := hξ_gt
        rw [hF₀_zero_on_O ξ hξ_O m, norm_zero] at hξ_gt'
        linarith
      rw [planeVanishingOrder_eq_top_iff]
      intro m
      have hshift : (fun ζ : Cn k => signedDist Ω (p + E₀ ζ)) = fun ζ : Cn k => F₀ (ζ₁ + ζ) := by
        ext ζ
        dsimp [p, F₀]
        rw [add_assoc, ← map_add]
      rw [hshift, iteratedFDeriv_comp_add_left m ζ₁ 0, add_zero]
      exact hF₀_ζ₁ m
    · intro δ hδ
      by_contra hall
      push Not at hall
      have hball_sub : Metric.ball ζ₁ δ ⊆ Z := by
        intro ξ hξ
        rw [Metric.mem_ball, dist_eq_norm] at hξ
        have h1 := hall (ξ - ζ₁) hξ
        have heq : p + E₀ (ξ - ζ₁) = p₀ + E₀ ξ := by
          dsimp [p]
          rw [add_assoc, ← map_add, add_sub_cancel]
        rwa [heq] at h1
      exact hζ₁_not_O (mem_interior.mpr ⟨Metric.ball ζ₁ δ, hball_sub,
        Metric.isOpen_ball, Metric.mem_ball_self hδ⟩)
  · refine ⟨p₀, E₀, hp₀, hE₀, hvan₀, fun δ hδ => ?_⟩
    by_contra hall
    push Not at hall
    have hball_sub : Metric.ball (0 : Cn k) δ ⊆ Z := by
      intro ζ hζ
      rw [Metric.mem_ball, dist_zero_right] at hζ
      exact hall ζ hζ
    exact h0_int (mem_interior.mpr ⟨Metric.ball 0 δ, hball_sub,
      Metric.isOpen_ball, Metric.mem_ball_self hδ⟩)

/-- Explicit upper-triangular continuous linear equivalence `(u, t) ↦ (u, L u + a * t)` on
`Cn n × ℝ` when `a ≠ 0`. -/
private noncomputable def upperTriFwd {n : ℕ} (L : Cn n →L[ℝ] ℝ) (a : ℝ) :
    (Cn n × ℝ) →L[ℝ] (Cn n × ℝ) :=
  ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ (Cn n) ℝ)
    (L.comp (ContinuousLinearMap.fst ℝ (Cn n) ℝ) + a • ContinuousLinearMap.snd ℝ (Cn n) ℝ)

private noncomputable def upperTriInv {n : ℕ} (L : Cn n →L[ℝ] ℝ) (a : ℝ) :
    (Cn n × ℝ) →L[ℝ] (Cn n × ℝ) :=
  ContinuousLinearMap.prod (ContinuousLinearMap.fst ℝ (Cn n) ℝ)
    (a⁻¹ • (ContinuousLinearMap.snd ℝ (Cn n) ℝ - L.comp (ContinuousLinearMap.fst ℝ (Cn n) ℝ)))

private noncomputable def upperTriCLE {n : ℕ} (L : Cn n →L[ℝ] ℝ) {a : ℝ} (ha : a ≠ 0) :
    (Cn n × ℝ) ≃L[ℝ] (Cn n × ℝ) :=
  ContinuousLinearEquiv.equivOfInverse (upperTriFwd L a) (upperTriInv L a)
    (fun ⟨u, t⟩ => by
      ext <;> simp [upperTriFwd, upperTriInv, add_sub_cancel_left, inv_mul_cancel_left₀ ha])
    (fun ⟨u, y⟩ => by
      ext <;> simp [upperTriFwd, upperTriInv, mul_inv_cancel_left₀ ha])

/-- Step 3 of Lemma 4.6: construct the global `C^∞` boundary graph function `g : Cn n → ℝ` at
`p ∈ frontier Ω`, invariant along `outwardUnitNormal Ω p`, cutting out both `Ω` and `frontier Ω`
on `Metric.ball p r_chart`. -/
private lemma exists_smooth_boundary_graph {n : ℕ} {Ω : Set (Cn n)} {r₀ : ℝ}
    (hD : IsDomain Ω) (hr₀ : 0 < r₀)
    (hcd_d : ContDiffOn ℝ ∞ (signedDist Ω) (tubularNbhd Ω r₀))
    (hgrad_norm : ∀ x ∈ tubularNbhd Ω r₀, ‖realGrad (signedDist Ω) x‖ = 1)
    {p : Cn n} (hp : p ∈ frontier Ω) :
    ∃ (g : Cn n → ℝ) (r_chart : ℝ),
      0 < r_chart ∧ ContDiff ℝ ∞ g ∧ g p = 0 ∧ fderiv ℝ g p = 0 ∧
      (∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • outwardUnitNormal Ω p) = g x) ∧
      (∀ x ∈ Metric.ball p r_chart,
        x ∈ Ω ↔ (⟪outwardUnitNormal Ω p, x - p⟫_ℂ).re + g x < 0) ∧
      (∀ x ∈ Metric.ball p r_chart,
        x ∈ frontier Ω ↔ (⟪outwardUnitNormal Ω p, x - p⟫_ℂ).re + g x = 0) := by
  have hfr_ne : (frontier Ω).Nonempty := ⟨p, hp⟩
  let ν : Cn n := outwardUnitNormal Ω p
  have hp_tub : p ∈ tubularNbhd Ω r₀ := frontier_subset_tubularNbhd hr₀ hp
  have hν_norm : ‖ν‖ = 1 := hgrad_norm p hp_tub
  let L₀ : Cn n →L[ℝ] ℝ := fderiv ℝ (signedDist Ω) p
  have hL₀_eq : ∀ w : Cn n, L₀ w = (⟪ν, w⟫_ℂ).re := fun w =>
    (re_inner_realGrad (signedDist Ω) p w).symm
  have hL₀_ν : L₀ ν = 1 := by
    rw [hL₀_eq, inner_self_eq_norm_sq_to_K, hν_norm]
    simp
  let P_tan : Cn n →L[ℝ] Cn n := ContinuousLinearMap.id ℝ (Cn n) - L₀.smulRight ν
  have hP_tan_ν : P_tan ν = 0 := by
    simp [P_tan, hL₀_ν]
  have hL₀_P_tan : ∀ u : Cn n, L₀ (P_tan u) = 0 := by
    intro u
    simp [P_tan, hL₀_ν]
  let w_tan : Cn n → Cn n := fun x => P_tan (x - p)
  have hw_tan_cd : ContDiff ℝ ∞ w_tan :=
    P_tan.contDiff.comp (contDiff_id.sub contDiff_const)
  have hw_tan_p : w_tan p = 0 := by simp [w_tan]
  have hw_tan_inv : ∀ (x : Cn n) (t : ℝ), w_tan (x + (t : ℂ) • ν) = w_tan x := by
    intro x t
    dsimp [w_tan]
    change P_tan (x + (t : ℝ) • ν - p) = P_tan (x - p)
    rw [add_sub_right_comm, map_add, map_smul, hP_tan_ν, smul_zero, add_zero]
  have hx_decomp : ∀ x : Cn n, p + w_tan x + (L₀ (x - p)) • ν = x := by
    intro x
    simp only [w_tan, P_tan, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply]
    abel
  have hL₀_le_norm : ∀ u : Cn n, |L₀ u| ≤ ‖u‖ := by
    intro u
    rw [hL₀_eq]
    calc |(⟪ν, u⟫_ℂ).re| ≤ ‖⟪ν, u⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖ν‖ * ‖u‖ := norm_inner_le_norm ν u
      _ = ‖u‖ := by rw [hν_norm, one_mul]
  have hw_tan_norm : ∀ x : Cn n, ‖w_tan x‖ ≤ 2 * ‖x - p‖ := by
    intro x
    simp only [w_tan, P_tan, sub_apply, ContinuousLinearMap.id_apply,
      ContinuousLinearMap.smulRight_apply]
    calc ‖(x - p) - (L₀ (x - p)) • ν‖
        ≤ ‖x - p‖ + ‖(L₀ (x - p)) • ν‖ := norm_sub_le _ _
      _ = ‖x - p‖ + |L₀ (x - p)| := by rw [norm_smul, Real.norm_eq_abs, hν_norm, mul_one]
      _ ≤ ‖x - p‖ + ‖x - p‖ := add_le_add_right (hL₀_le_norm (x - p)) _
      _ = 2 * ‖x - p‖ := by ring
  -- Affine parameterization `aff (w, s) = p + w + s • ν` and map `Φ (w, s) = (w, d (aff (w, s)))`.
  let A_lin : (Cn n × ℝ) →L[ℝ] Cn n :=
    ContinuousLinearMap.fst ℝ (Cn n) ℝ + (ContinuousLinearMap.snd ℝ (Cn n) ℝ).smulRight ν
  let aff : Cn n × ℝ → Cn n := fun ws => p + A_lin ws
  have haff_eq : ∀ ws : Cn n × ℝ, aff ws = p + ws.1 + ws.2 • ν := by
    intro ws
    simp [aff, A_lin, add_assoc]
  have haff_cd : ContDiff ℝ ∞ aff := contDiff_const.add A_lin.contDiff
  have haff_fderiv : ∀ ws : Cn n × ℝ, HasFDerivAt aff A_lin ws := fun ws =>
    (A_lin.hasFDerivAt (x := ws)).const_add p
  let Φ : Cn n × ℝ → Cn n × ℝ := fun ws => (ws.1, signedDist Ω (aff ws))
  let U_Φ : Set (Cn n × ℝ) := aff ⁻¹' tubularNbhd Ω r₀
  have hU_Φ_open : IsOpen U_Φ := (isOpen_tubularNbhd Ω r₀).preimage haff_cd.continuous
  have h00_U : ((0 : Cn n), (0 : ℝ)) ∈ U_Φ := by
    show aff (0, 0) ∈ tubularNbhd Ω r₀
    simpa [aff, A_lin] using hp_tub
  have hcd_Φ : ContDiffOn ℝ ∞ Φ U_Φ :=
    (ContinuousLinearMap.fst ℝ (Cn n) ℝ).contDiff.contDiffOn.prodMk
      (hcd_d.comp haff_cd.contDiffOn (fun _ h => h))
  have hΦ_fderiv : ∀ ws ∈ U_Φ,
      HasFDerivAt Φ
        (upperTriFwd (fderiv ℝ (signedDist Ω) (aff ws)) (fderiv ℝ (signedDist Ω) (aff ws) ν))
        ws := by
    intro ws hws
    have hd_at : DifferentiableAt ℝ (signedDist Ω) (aff ws) :=
      (hcd_d.contDiffAt ((isOpen_tubularNbhd Ω r₀).mem_nhds hws)).differentiableAt (by simp)
    have h2 : HasFDerivAt (fun x : Cn n × ℝ => signedDist Ω (aff x))
        ((fderiv ℝ (signedDist Ω) (aff ws)).comp A_lin) ws :=
      hd_at.hasFDerivAt.comp ws (haff_fderiv ws)
    have hprod : HasFDerivAt Φ
        ((ContinuousLinearMap.fst ℝ (Cn n) ℝ).prod
          ((fderiv ℝ (signedDist Ω) (aff ws)).comp A_lin)) ws :=
      ((ContinuousLinearMap.fst ℝ (Cn n) ℝ).hasFDerivAt (x := ws)).prodMk h2
    have heq_clm : (ContinuousLinearMap.fst ℝ (Cn n) ℝ).prod
        ((fderiv ℝ (signedDist Ω) (aff ws)).comp A_lin) =
        upperTriFwd (fderiv ℝ (signedDist Ω) (aff ws)) (fderiv ℝ (signedDist Ω) (aff ws) ν) := by
      apply ContinuousLinearMap.ext
      rintro ⟨u, t⟩
      refine Prod.ext ?_ ?_
      · simp [upperTriFwd]
      · simp [upperTriFwd, A_lin]
        ring
    rwa [heq_clm] at hprod
  have haff_00 : aff (0, 0) = p := by simp [aff, A_lin]
  have hΦ_00 : Φ (0, 0) = (0, 0) := by
    simp [Φ, haff_00, signedDist_eq_zero_of_mem_frontier hp]
  have hf_strict : HasStrictFDerivAt Φ
      (upperTriCLE L₀ one_ne_zero : (Cn n × ℝ) →L[ℝ] (Cn n × ℝ)) (0, 0) := by
    have hf0 := hΦ_fderiv (0, 0) h00_U
    rw [haff_00] at hf0
    have heq_clm : upperTriFwd L₀ (L₀ ν) =
        (upperTriCLE L₀ one_ne_zero : (Cn n × ℝ) →L[ℝ] (Cn n × ℝ)) := by
      rw [hL₀_ν]
      rfl
    rw [heq_clm] at hf0
    exact (hcd_Φ.contDiffAt (hU_Φ_open.mem_nhds h00_U)).hasStrictFDerivAt' hf0 (by simp)
  let ψ : OpenPartialHomeomorph (Cn n × ℝ) (Cn n × ℝ) := hf_strict.toOpenPartialHomeomorph Φ
  have hψ_coe : (ψ : Cn n × ℝ → Cn n × ℝ) = Φ := hf_strict.toOpenPartialHomeomorph_coe
  have h00_src : ((0 : Cn n), (0 : ℝ)) ∈ ψ.source := hf_strict.mem_toOpenPartialHomeomorph_source
  have h00_tgt : ((0 : Cn n), (0 : ℝ)) ∈ ψ.target := by
    rw [← hΦ_00]
    exact hf_strict.image_mem_toOpenPartialHomeomorph_target
  have hψ_symm_00 : ψ.symm (0, 0) = (0, 0) := by
    have h := hf_strict.localInverse_apply_image
    rwa [hf_strict.localInverse_def, hΦ_00] at h
  -- Radius `ρ₁ > 0` where `x ∈ tubularNbhd Ω r₀` and `1/2 < fderiv ℝ (signedDist Ω) x ν`.
  have hcont_ν_dir : ContinuousAt (fun x : Cn n => fderiv ℝ (signedDist Ω) x ν) p := by
    have hcont_grad : ContinuousAt (outwardUnitNormal Ω) p :=
      (contDiffOn_outwardUnitNormal (by norm_num) hcd_d).continuousOn.continuousAt
        (tubularNbhd_mem_nhds hr₀ hp)
    have h1 : ContinuousAt (fun x : Cn n => (⟪outwardUnitNormal Ω x, ν⟫_ℂ).re) p :=
      Complex.continuous_re.continuousAt.comp (hcont_grad.inner continuousAt_const)
    have heq_fn : (fun x : Cn n => (⟪outwardUnitNormal Ω x, ν⟫_ℂ).re) =
        fun x : Cn n => fderiv ℝ (signedDist Ω) x ν := by
      ext x
      exact re_inner_realGrad (signedDist Ω) x ν
    rwa [heq_fn] at h1
  have hnhds_p : tubularNbhd Ω r₀ ∩ {x : Cn n | 1 / 2 < fderiv ℝ (signedDist Ω) x ν} ∈ 𝓝 p := by
    refine Filter.inter_mem (tubularNbhd_mem_nhds hr₀ hp) ?_
    refine hcont_ν_dir.preimage_mem_nhds (isOpen_Ioi.mem_nhds ?_)
    change (1 : ℝ) / 2 < L₀ ν
    rw [hL₀_ν]
    norm_num
  obtain ⟨ρ₁, hρ₁_pos, hball_ρ₁⟩ := Metric.mem_nhds_iff.mp hnhds_p
  let δ₀ : ℝ := ρ₁ / 2
  have hδ₀_pos : 0 < δ₀ := half_pos hρ₁_pos
  have hbox_ρ₁ : ∀ w : Cn n, ∀ s : ℝ, ‖w‖ < δ₀ → |s| < δ₀ →
      aff (w, s) ∈ tubularNbhd Ω r₀ ∧ 1 / 2 < fderiv ℝ (signedDist Ω) (aff (w, s)) ν := by
    intro w s hw hs
    apply hball_ρ₁
    rw [Metric.mem_ball, dist_eq_norm, haff_eq]
    have hsub : p + w + s • ν - p = w + s • ν := by abel
    rw [hsub]
    calc ‖w + s • ν‖ ≤ ‖w‖ + ‖s • ν‖ := norm_add_le _ _
      _ = ‖w‖ + |s| * ‖ν‖ := by rw [norm_smul, Real.norm_eq_abs]
      _ = ‖w‖ + |s| := by rw [hν_norm, mul_one]
      _ < δ₀ + δ₀ := add_lt_add hw hs
      _ = ρ₁ := add_halves ρ₁
  -- Choose `δ₁ ∈ (0, δ₀]` so `w ∈ ball 0 δ₁` maps via `(w, 0)` into `ψ.target` and lands in `δ₀`-box.
  let S_good : Set (Cn n × ℝ) := ψ.source ∩ {ws : Cn n × ℝ | ‖ws.1‖ < δ₀ ∧ |ws.2| < δ₀}
  have hS_good_open : IsOpen S_good :=
    ψ.open_source.inter
      ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
        (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const))
  have h00_S_good : ((0 : Cn n), (0 : ℝ)) ∈ S_good :=
    ⟨h00_src, by simp [hδ₀_pos]⟩
  have hcontAt_symm : ContinuousAt ψ.symm (0, 0) := by
    have h := hf_strict.localInverse_continuousAt
    rwa [hf_strict.localInverse_def, hΦ_00] at h
  have hW_nhds : (fun w : Cn n => (w, (0 : ℝ))) ⁻¹' (ψ.target ∩ ψ.symm ⁻¹' S_good) ∈ 𝓝 0 := by
    refine (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds ?_
    change ψ.target ∩ ψ.symm ⁻¹' S_good ∈ 𝓝 (0, 0)
    refine Filter.inter_mem (ψ.open_target.mem_nhds h00_tgt) ?_
    exact hcontAt_symm.preimage_mem_nhds (hS_good_open.mem_nhds (by rwa [hψ_symm_00]))
  obtain ⟨δ₁_raw, hδ₁_raw_pos, hball_W⟩ := Metric.mem_nhds_iff.mp hW_nhds
  let δ₁ : ℝ := min δ₁_raw δ₀
  have hδ₁_pos : 0 < δ₁ := lt_min hδ₁_raw_pos hδ₀_pos
  have hδ₁_le_δ₀ : δ₁ ≤ δ₀ := min_le_right _ _
  let s_loc : Cn n → ℝ := fun w => (ψ.symm (w, 0)).2
  have hs_loc_0 : s_loc 0 = 0 := by simp [s_loc, hψ_symm_00]
  have hs_loc_props : ∀ w ∈ Metric.ball (0 : Cn n) δ₁,
      (w, (0 : ℝ)) ∈ ψ.target ∧ (ψ.symm (w, 0)).1 = w ∧ |s_loc w| < δ₀ ∧
      signedDist Ω (p + w + (s_loc w) • ν) = 0 := by
    intro w hw
    have hw_raw : w ∈ Metric.ball (0 : Cn n) δ₁_raw :=
      Metric.ball_subset_ball (min_le_left _ _) hw
    rcases hball_W hw_raw with ⟨hw_tgt, _, _, hw2_lt⟩
    have hrinv : Φ (ψ.symm (w, 0)) = (w, 0) := by
      rw [← hψ_coe]
      exact ψ.right_inv hw_tgt
    have h1 : (ψ.symm (w, 0)).1 = w := congrArg Prod.fst hrinv
    have h2 : signedDist Ω (aff (ψ.symm (w, 0))) = 0 := congrArg Prod.snd hrinv
    rw [haff_eq, h1] at h2
    exact ⟨hw_tgt, h1, hw2_lt, h2⟩
  have hcd_s_loc : ContDiffOn ℝ ∞ s_loc (Metric.ball 0 δ₁) := by
    intro w hw
    rcases hs_loc_props w hw with ⟨hw_tgt, h1, hs_lt, _⟩
    have hw_δ₀ : ‖w‖ < δ₀ := (by simpa [dist_zero_right] using hw : ‖w‖ < δ₁).trans_le hδ₁_le_δ₀
    let ws : Cn n × ℝ := ψ.symm (w, 0)
    have hws_box := hbox_ρ₁ ws.1 ws.2 (by simpa [ws, h1] using hw_δ₀) hs_lt
    have ha_ne : fderiv ℝ (signedDist Ω) (aff ws) ν ≠ 0 := by linarith [hws_box.2]
    have hf_ws : HasFDerivAt ψ
        (upperTriCLE (fderiv ℝ (signedDist Ω) (aff ws)) ha_ne : (Cn n × ℝ) →L[ℝ] (Cn n × ℝ)) ws := by
      rw [hψ_coe]
      exact hΦ_fderiv ws hws_box.1
    have hcd_ws : ContDiffAt ℝ ∞ ψ ws := by
      rw [hψ_coe]
      exact hcd_Φ.contDiffAt (hU_Φ_open.mem_nhds hws_box.1)
    have hsymm_cd : ContDiffAt ℝ ∞ ψ.symm (w, 0) :=
      ψ.contDiffAt_symm hw_tgt hf_ws hcd_ws
    have hcomp_cd : ContDiffAt ℝ ∞ s_loc w := by
      change ContDiffAt ℝ ∞ ((ContinuousLinearMap.snd ℝ (Cn n) ℝ) ∘ ψ.symm ∘
        fun u : Cn n => (u, (0 : ℝ))) w
      exact (ContinuousLinearMap.snd ℝ (Cn n) ℝ).contDiff.contDiffAt.comp w
        (hsymm_cd.comp w (contDiff_id.prodMk contDiff_const).contDiffAt)
    exact hcomp_cd.contDiffWithinAt
  -- Strict monotonicity of `s ↦ signedDist Ω (p + w + s • ν)` on `(-δ₀, δ₀)`.
  have hmono_ray : ∀ w : Cn n, ‖w‖ < δ₀ → ∀ s₁ s₂ : ℝ, |s₁| < δ₀ → |s₂| < δ₀ → s₁ < s₂ →
      signedDist Ω (p + w + s₁ • ν) < signedDist Ω (p + w + s₂ • ν) := by
    intro w hw s₁ s₂ hs₁ hs₂ hlt
    let φ : ℝ → ℝ := fun s => signedDist Ω (p + w + s • ν)
    let φ' : ℝ → ℝ := fun s => fderiv ℝ (signedDist Ω) (p + w + s • ν) ν
    have hderiv_on : ∀ s ∈ Icc s₁ s₂, HasDerivAt φ (φ' s) s ∧ 1 / 2 < φ' s := by
      intro s hs
      have hs_abs : |s| < δ₀ := abs_lt.mpr ⟨lt_of_lt_of_le (abs_lt.mp hs₁).1 hs.1,
        lt_of_le_of_lt hs.2 (abs_lt.mp hs₂).2⟩
      have hbox := hbox_ρ₁ w s hw hs_abs
      rw [haff_eq] at hbox
      have hd_at : DifferentiableAt ℝ (signedDist Ω) (p + w + s • ν) :=
        (hcd_d.contDiffAt ((isOpen_tubularNbhd Ω r₀).mem_nhds hbox.1)).differentiableAt (by simp)
      have hray_d : HasDerivAt (fun t : ℝ => p + w + t • ν) ν s := by
        have hsmul_d : HasDerivAt (fun t : ℝ => t • ν) ν s := by
          simpa using (hasDerivAt_id s).smul_const ν
        exact hsmul_d.const_add (p + w)
      have hcomp_d : HasDerivAt φ (φ' s) s :=
        hd_at.hasFDerivAt.comp_hasDerivAt_of_eq s hray_d rfl
      exact ⟨hcomp_d, hbox.2⟩
    have hcont_on : ContinuousOn φ (Icc s₁ s₂) :=
      fun s hs => (hderiv_on s hs).1.continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope φ φ' hlt hcont_on
      (fun s hs => (hderiv_on s ⟨hs.1.le, hs.2.le⟩).1)
    have hc_pos : 0 < φ' c := by linarith [(hderiv_on c ⟨hc_mem.1.le, hc_mem.2.le⟩).2]
    have hsub_pos : 0 < s₂ - s₁ := sub_pos.mpr hlt
    have hprod_pos : 0 < φ' c * (s₂ - s₁) := mul_pos hc_pos hsub_pos
    have hdiff_eq : φ s₂ - φ s₁ = φ' c * (s₂ - s₁) := ((eq_div_iff hsub_pos.ne').mp hc_eq).symm
    dsimp [φ] at hdiff_eq
    linarith
  -- Derivative of `s_loc` along tangential vectors `P_tan u` at `0`.
  have hdf_s_loc_tan : ∀ u : Cn n, fderiv ℝ s_loc 0 (P_tan u) = 0 := by
    have hs_diff0 : DifferentiableAt ℝ s_loc 0 :=
      (hcd_s_loc.contDiffAt (Metric.ball_mem_nhds 0 hδ₁_pos)).differentiableAt (by simp)
    have hd_diff_p : DifferentiableAt ℝ (signedDist Ω) p :=
      (hcd_d.contDiffAt (tubularNbhd_mem_nhds hr₀ hp)).differentiableAt (by simp)
    let γ_map : Cn n → Cn n := fun w => p + w + (s_loc w) • ν
    have hγ0 : γ_map 0 = p := by simp [γ_map, hs_loc_0]
    have hγ_fderiv : HasFDerivAt γ_map
        (ContinuousLinearMap.id ℝ (Cn n) + (fderiv ℝ s_loc 0).smulRight ν) 0 := by
      have h1 : HasFDerivAt (fun w : Cn n => p + w) (ContinuousLinearMap.id ℝ (Cn n)) 0 :=
        (hasFDerivAt_id (0 : Cn n)).const_add p
      have h2 : HasFDerivAt (fun w : Cn n => (s_loc w) • ν)
          ((fderiv ℝ s_loc 0).smulRight ν) 0 :=
        hs_diff0.hasFDerivAt.smul_const ν
      exact h1.fun_add h2
    have hcomp_fderiv : HasFDerivAt (fun w : Cn n => signedDist Ω (γ_map w))
        (L₀.comp (ContinuousLinearMap.id ℝ (Cn n) + (fderiv ℝ s_loc 0).smulRight ν)) 0 := by
      have hd_γ0 : HasFDerivAt (signedDist Ω) L₀ (γ_map 0) := by
        rw [hγ0]
        exact hd_diff_p.hasFDerivAt
      exact hd_γ0.comp 0 hγ_fderiv
    have hzero_fderiv : HasFDerivAt (fun w : Cn n => signedDist Ω (γ_map w))
        (0 : Cn n →L[ℝ] ℝ) 0 := by
      refine (hasFDerivAt_const (0 : ℝ) (0 : Cn n)).congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds (0 : Cn n) hδ₁_pos] with w hw
      exact (hs_loc_props w hw).2.2.2
    have heq_clm := hcomp_fderiv.unique hzero_fderiv
    intro u
    have hval := congrArg (fun L : Cn n →L[ℝ] ℝ => L (P_tan u)) heq_clm
    simp only [ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRight_apply, map_add, map_smul,
      smul_eq_mul, hL₀_P_tan u, hL₀_ν, mul_one, zero_add, zero_apply] at hval
    exact hval
  -- Smooth cutoff `χ` equal to `1` on `closedBall 0 (δ₁ / 2)` and `0` outside `ball 0 (3 * δ₁ / 4)`.
  let χ : Cn n → ℝ := fun w => Real.smoothTransition (2 - 4 * ‖w‖ ^ 2 / δ₁ ^ 2)
  have hχ_cd : ContDiff ℝ ∞ χ := by
    have harg : ContDiff ℝ ∞ (fun w : Cn n => 2 - 4 * ‖w‖ ^ 2 / δ₁ ^ 2) :=
      contDiff_const.sub ((contDiff_const.mul (contDiff_norm_sq ℂ)).div_const (δ₁ ^ 2))
    exact (Real.smoothTransition.contDiff (n := ⊤)).comp harg
  have hχ_one : ∀ w : Cn n, ‖w‖ ≤ δ₁ / 2 → χ w = 1 := by
    intro w hw
    apply Real.smoothTransition.one_of_one_le
    have hsq : 4 * ‖w‖ ^ 2 ≤ δ₁ ^ 2 := by nlinarith [norm_nonneg w]
    have hdiv : 4 * ‖w‖ ^ 2 / δ₁ ^ 2 ≤ 1 :=
      (div_le_one (pow_pos hδ₁_pos 2)).mpr hsq
    linarith
  have hχ_zero : ∀ w : Cn n, 3 * δ₁ / 4 ≤ ‖w‖ → χ w = 0 := by
    intro w hw
    apply Real.smoothTransition.zero_of_nonpos
    have hsq : 2 * δ₁ ^ 2 ≤ 4 * ‖w‖ ^ 2 := by nlinarith [hδ₁_pos]
    have hdiv : 2 ≤ 4 * ‖w‖ ^ 2 / δ₁ ^ 2 :=
      (le_div_iff₀ (pow_pos hδ₁_pos 2)).mpr hsq
    linarith
  let g_tan : Cn n → ℝ := fun w => χ w * (-s_loc w)
  have hg_tan_cd : ContDiff ℝ ∞ g_tan := by
    let U₁ : Set (Cn n) := Metric.ball 0 δ₁
    let U₂ : Set (Cn n) := (Metric.closedBall (0 : Cn n) (3 * δ₁ / 4))ᶜ
    have hcd₁ : ContDiffOn ℝ ∞ g_tan U₁ := hχ_cd.contDiffOn.mul hcd_s_loc.neg
    have hcd₂ : ContDiffOn ℝ ∞ g_tan U₂ := by
      refine (contDiffOn_const (c := (0 : ℝ))).congr fun w hw => ?_
      have hw_gt : 3 * δ₁ / 4 < ‖w‖ := by
        simpa [U₂, Metric.mem_closedBall, dist_zero_right] using hw
      simp [g_tan, hχ_zero w hw_gt.le]
    have huniv : U₁ ∪ U₂ = Set.univ := by
      ext w
      simp only [Set.mem_union, Set.mem_univ, iff_true]
      by_cases hw : ‖w‖ < δ₁
      · left
        simpa [U₁, Metric.mem_ball, dist_zero_right] using hw
      · right
        simp only [U₂, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right, not_le]
        linarith [not_lt.mp hw]
    exact contDiff_of_contDiffOn_union_of_isOpen hcd₁ hcd₂ huniv
      Metric.isOpen_ball Metric.isClosed_closedBall.isOpen_compl
  let g : Cn n → ℝ := fun x => g_tan (w_tan x)
  let r_chart : ℝ := δ₁ / 4
  have hr_chart_pos : 0 < r_chart := by positivity
  have hg_cd : ContDiff ℝ ∞ g := hg_tan_cd.comp hw_tan_cd
  have hg_p : g p = 0 := by simp [g, g_tan, hw_tan_p, hs_loc_0]
  have hg_inv : ∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • ν) = g x := fun x t => by
    dsimp [g]
    exact congrArg g_tan (hw_tan_inv x t)
  have hg_eq_on_ball : ∀ x ∈ Metric.ball p r_chart, g x = -s_loc (w_tan x) := by
    intro x hx
    rw [Metric.mem_ball, dist_eq_norm] at hx
    have hw_le : ‖w_tan x‖ ≤ δ₁ / 2 := by
      have := hw_tan_norm x
      dsimp [r_chart] at hx
      linarith
    simp [g, g_tan, hχ_one (w_tan x) hw_le]
  have hg_fderiv_p : fderiv ℝ g p = 0 := by
    have hs_diff0 : DifferentiableAt ℝ s_loc 0 :=
      (hcd_s_loc.contDiffAt (Metric.ball_mem_nhds 0 hδ₁_pos)).differentiableAt (by simp)
    have hw_fderiv : HasFDerivAt w_tan P_tan p := by
      have hsub : w_tan = fun x : Cn n => P_tan x - P_tan p := by
        funext x
        exact map_sub P_tan x p
      rw [hsub]
      exact (P_tan.hasFDerivAt (x := p)).sub_const (P_tan p)
    have hneg_s_fd : HasFDerivAt (fun w : Cn n => -s_loc w) (-fderiv ℝ s_loc 0) (w_tan p) := by
      rw [hw_tan_p]
      exact hs_diff0.hasFDerivAt.fun_neg
    have hloc_fd : HasFDerivAt (fun x : Cn n => -s_loc (w_tan x))
        ((-fderiv ℝ s_loc 0).comp P_tan) p :=
      hneg_s_fd.comp p hw_fderiv
    have hg_fd : HasFDerivAt g ((-fderiv ℝ s_loc 0).comp P_tan) p := by
      refine hloc_fd.congr_of_eventuallyEq ?_
      filter_upwards [Metric.ball_mem_nhds p hr_chart_pos] with x hx
      exact hg_eq_on_ball x hx
    rw [hg_fd.fderiv]
    ext u
    simp [hdf_s_loc_tan u]
  refine ⟨g, r_chart, hr_chart_pos, hg_cd, hg_p, hg_fderiv_p, hg_inv, ?_, ?_⟩
  · intro x hx
    have hx_norm : ‖x - p‖ < δ₁ / 4 := by simpa [Metric.mem_ball, dist_eq_norm, r_chart] using hx
    have hw_lt_δ₁ : ‖w_tan x‖ < δ₁ := by linarith [hw_tan_norm x]
    have hw_lt_δ₀ : ‖w_tan x‖ < δ₀ := hw_lt_δ₁.trans_le hδ₁_le_δ₀
    have hw_ball : w_tan x ∈ Metric.ball (0 : Cn n) δ₁ := by
      simpa [Metric.mem_ball, dist_zero_right] using hw_lt_δ₁
    rcases hs_loc_props (w_tan x) hw_ball with ⟨_, _, hs_lt_δ₀, hd_zero⟩
    let s : ℝ := L₀ (x - p)
    have hs_abs : |s| < δ₀ :=
      (hL₀_le_norm (x - p)).trans_lt (by linarith)
    have hx_eq : p + w_tan x + s • ν = x := hx_decomp x
    have hd_eq_s : signedDist Ω x = signedDist Ω (p + w_tan x + s • ν) :=
      congrArg (signedDist Ω) hx_eq.symm
    have hs_re : (⟪outwardUnitNormal Ω p, x - p⟫_ℂ).re = s := (hL₀_eq (x - p)).symm
    rw [← signedDist_neg_iff hD.isOpen hfr_ne x, hd_eq_s, hs_re, hg_eq_on_ball x hx]
    constructor
    · intro hd_neg
      by_contra hnot
      have hle : s_loc (w_tan x) ≤ s := by linarith
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [← heq, hd_zero] at hd_neg
        exact lt_irrefl 0 hd_neg
      · have hgt := hmono_ray (w_tan x) hw_lt_δ₀ (s_loc (w_tan x)) s hs_lt_δ₀ hs_abs hlt
        rw [hd_zero] at hgt
        exact asymm hd_neg hgt
    · intro hlt_sum
      have hlt : s < s_loc (w_tan x) := by linarith
      have hlt_d := hmono_ray (w_tan x) hw_lt_δ₀ s (s_loc (w_tan x)) hs_abs hs_lt_δ₀ hlt
      rwa [hd_zero] at hlt_d
  · intro x hx
    have hx_norm : ‖x - p‖ < δ₁ / 4 := by simpa [Metric.mem_ball, dist_eq_norm, r_chart] using hx
    have hw_lt_δ₁ : ‖w_tan x‖ < δ₁ := by linarith [hw_tan_norm x]
    have hw_lt_δ₀ : ‖w_tan x‖ < δ₀ := hw_lt_δ₁.trans_le hδ₁_le_δ₀
    have hw_ball : w_tan x ∈ Metric.ball (0 : Cn n) δ₁ := by
      simpa [Metric.mem_ball, dist_zero_right] using hw_lt_δ₁
    rcases hs_loc_props (w_tan x) hw_ball with ⟨_, _, hs_lt_δ₀, hd_zero⟩
    let s : ℝ := L₀ (x - p)
    have hs_abs : |s| < δ₀ :=
      (hL₀_le_norm (x - p)).trans_lt (by linarith)
    have hx_eq : p + w_tan x + s • ν = x := hx_decomp x
    have hd_eq_s : signedDist Ω x = signedDist Ω (p + w_tan x + s • ν) :=
      congrArg (signedDist Ω) hx_eq.symm
    have hs_re : (⟪outwardUnitNormal Ω p, x - p⟫_ℂ).re = s := (hL₀_eq (x - p)).symm
    rw [← signedDist_eq_zero_iff hfr_ne x, hd_eq_s, hs_re, hg_eq_on_ball x hx]
    constructor
    · intro hd_eq
      rcases lt_trichotomy s (s_loc (w_tan x)) with hlt | heq | hgt
      · have := hmono_ray (w_tan x) hw_lt_δ₀ s (s_loc (w_tan x)) hs_abs hs_lt_δ₀ hlt
        rw [hd_eq, hd_zero] at this
        exact absurd this (lt_irrefl 0)
      · linarith
      · have := hmono_ray (w_tan x) hw_lt_δ₀ (s_loc (w_tan x)) s hs_lt_δ₀ hs_abs hgt
        rw [hd_eq, hd_zero] at this
        exact absurd this (lt_irrefl 0)
    · intro hsum_eq
      have heq : s = s_loc (w_tan x) := by linarith
      rw [heq]
      exact hd_zero

/-- 1D iterated derivative along a ray `s ↦ h (s • ζ)` in `Cn k`. -/
private lemma iteratedDeriv_comp_ray_cn {k : ℕ} {h : Cn k → ℝ} (hh : ContDiff ℝ ∞ h)
    (ζ : Cn k) (t : ℝ) (m : ℕ) :
    iteratedDeriv m (fun s : ℝ => h (s • ζ)) t =
      iteratedFDeriv ℝ m h (t • ζ) (fun _ => ζ) := by
  let L : ℝ →L[ℝ] Cn k := (ContinuousLinearMap.id ℝ ℝ).smulRight ζ
  have hcomp_eq : (fun s : ℝ => h (s • ζ)) = h ∘ L := by
    ext s
    simp [L]
  let V : Set ℝ := L ⁻¹' Set.univ
  have hV_open : IsOpen V := isOpen_univ.preimage L.continuous
  have htV : t ∈ V := Set.mem_univ _
  have hcd_m : ContDiffOn ℝ m h Set.univ := (hh.of_le (by simp)).contDiffOn
  rw [hcomp_eq, iteratedDeriv, ← iteratedFDerivWithin_of_isOpen m hV_open htV,
    L.iteratedFDerivWithin_comp_right hcd_m uniqueDiffOn_univ hV_open.uniqueDiffOn htV le_rfl]
  have hLt : L t = t • ζ := by simp [L]
  rw [hLt, iteratedFDerivWithin_univ]
  simp [L, ContinuousMultilinearMap.compContinuousLinearMap_apply]

/-- Iterated MVT bound on `[0, 1]` when all derivatives up to order `m - 1` vanish at `0`. -/
private lemma abs_le_mul_pow_of_iteratedDeriv_eq_zero :
    ∀ (m : ℕ) {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ j < m, iteratedDeriv j f 0 = 0) →
      ∀ {B : ℝ}, 0 ≤ B → (∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv m f t| ≤ B) →
      ∀ t ∈ Icc (0 : ℝ) 1, |f t| ≤ B * t ^ m
  | 0, _, _, _, _, _, hB_bd, t, ht => by
      simpa [iteratedDeriv_zero] using hB_bd t ht
  | m + 1, f, hcd, hzero, B, hB_nn, hB_bd, t, ht => by
      have hcd_deriv : ContDiff ℝ ∞ (deriv f) := by
        have h1 : ContDiff ℝ ((∞ : WithTop ℕ∞) + 1) f := hcd
        exact h1.deriv'
      have hzero_deriv : ∀ j < m, iteratedDeriv j (deriv f) 0 = 0 := by
        intro j hj
        rw [← iteratedDeriv_succ']
        exact hzero (j + 1) (Nat.add_lt_add_right hj 1)
      have hbd_deriv : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDeriv m (deriv f) s| ≤ B := by
        intro s hs
        rw [← iteratedDeriv_succ']
        exact hB_bd s hs
      have hih := abs_le_mul_pow_of_iteratedDeriv_eq_zero m hcd_deriv hzero_deriv hB_nn hbd_deriv
      have hf0 : f 0 = 0 := by simpa [iteratedDeriv_zero] using hzero 0 (Nat.zero_lt_succ m)
      rcases eq_or_lt_of_le ht.1 with rfl | ht_pos
      · simp [hf0]
      · have hdiff_on : ∀ s : ℝ, HasDerivAt f (deriv f s) s :=
          fun s => (hcd.differentiable (by simp) s).hasDerivAt
        have hcont_on : ContinuousOn f (Icc (0 : ℝ) t) :=
          fun s _ => (hdiff_on s).continuousAt.continuousWithinAt
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope f (deriv f) ht_pos hcont_on
          (fun s _ => hdiff_on s)
        have hft : f t = deriv f c * t := by
          rw [hf0, sub_zero, sub_zero] at hc_eq
          exact ((eq_div_iff ht_pos.ne').mp hc_eq).symm
        have hc_Icc : c ∈ Icc (0 : ℝ) 1 := ⟨hc_mem.1.le, hc_mem.2.le.trans ht.2⟩
        rw [hft, abs_mul, abs_of_pos ht_pos]
        calc |deriv f c| * t
            ≤ (B * c ^ m) * t := mul_le_mul_of_nonneg_right (hih c hc_Icc) ht_pos.le
          _ ≤ (B * t ^ m) * t :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc_mem.1.le hc_mem.2.le m) hB_nn)
                ht_pos.le
          _ = B * t ^ (m + 1) := by rw [pow_succ, mul_assoc]

/-- Taylor upper bound on `closedBall 0 R₀` for a `C^∞` function `h : Cn k → ℝ` with
`planeVanishingOrder h = ⊤`. -/
private lemma exists_taylor_upper_bound_of_planeVanishingOrder_eq_top {k : ℕ} {h : Cn k → ℝ}
    (hh : ContDiff ℝ ∞ h) (hvan : planeVanishingOrder h = ⊤) (R₀ : ℝ) (N : ℕ) :
    ∃ M_N : ℝ, 1 ≤ M_N ∧
      ∀ ζ : Cn k, ‖ζ‖ ≤ R₀ → h ζ ≤ M_N * ‖ζ‖ ^ N := by
  have : ProperSpace (Cn k) := FiniteDimensional.proper ℂ (Cn k)
  have hzero : ∀ m : ℕ, iteratedFDeriv ℝ m h 0 = 0 :=
    planeVanishingOrder_eq_top_iff.mp hvan
  have hcont_norm : ContinuousOn (fun ξ : Cn k => ‖iteratedFDeriv ℝ N h ξ‖)
      (Metric.closedBall (0 : Cn k) R₀) := fun ξ _ =>
    (hh.contDiffAt.continuousAt_iteratedFDeriv (by simp)).norm.continuousWithinAt
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Cn k) R₀).exists_bound_of_continuousOn hcont_norm
  let M_N : ℝ := max M₀ 1
  refine ⟨M_N, le_max_right _ _, fun ζ hζ => ?_⟩
  have hM_nn : 0 ≤ M_N := zero_le_one.trans (le_max_right _ _)
  let L : ℝ →L[ℝ] Cn k := (ContinuousLinearMap.id ℝ ℝ).smulRight ζ
  let f : ℝ → ℝ := fun s => h (s • ζ)
  have hf_cd : ContDiff ℝ ∞ f := hh.comp L.contDiff
  have hf_zero : ∀ j < N, iteratedDeriv j f 0 = 0 := by
    intro j _
    rw [iteratedDeriv_comp_ray_cn hh ζ 0 j, zero_smul, hzero j, zero_apply]
  have hrem_bd : ∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv N f t| ≤ M_N * ‖ζ‖ ^ N := by
    intro t ht
    rw [iteratedDeriv_comp_ray_cn hh ζ t N]
    have ht_cb : t • ζ ∈ Metric.closedBall (0 : Cn k) R₀ := by
      rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      calc t * ‖ζ‖ ≤ 1 * R₀ := mul_le_mul ht.2 hζ (norm_nonneg ζ) zero_le_one
        _ = R₀ := one_mul R₀
    have hM_t : ‖iteratedFDeriv ℝ N h (t • ζ)‖ ≤ M_N := by
      have h1 := hM₀ (t • ζ) ht_cb
      rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
      exact h1.trans (le_max_left _ _)
    calc |iteratedFDeriv ℝ N h (t • ζ) (fun _ => ζ)|
        = ‖iteratedFDeriv ℝ N h (t • ζ) (fun _ => ζ)‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖iteratedFDeriv ℝ N h (t • ζ)‖ * ∏ _ : Fin N, ‖ζ‖ :=
          (iteratedFDeriv ℝ N h (t • ζ)).le_opNorm (fun _ => ζ)
      _ ≤ M_N * ‖ζ‖ ^ N := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
          exact mul_le_mul_of_nonneg_right hM_t (pow_nonneg (norm_nonneg ζ) N)
  have hbound := abs_le_mul_pow_of_iteratedDeriv_eq_zero N hf_cd hf_zero
    (mul_nonneg hM_nn (pow_nonneg (norm_nonneg ζ) N)) hrem_bd 1 (right_mem_Icc.mpr zero_le_one)
  have hf1 : f 1 = h ζ := by simp [f]
  rw [hf1, one_pow, mul_one] at hbound
  exact (le_abs_self (h ζ)).trans hbound

/-- Core proof of Lemma 4.6, from which `lem_4_6_slice`, `lem_4_6_radius`, and `lem_4_6` all follow. -/
private theorem lem_4_6_core {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k = ⊤) :
    ∃ (p : Cn n) (V : Submodule ℂ (Cn n)) (E : Cn k →L[ℂ] Cn n)
      (g : Cn n → ℝ) (r_chart rstar : ℝ),
      p ∈ frontier Ω ∧ Module.finrank ℂ V = k ∧
      (∀ w ∈ V, ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0) ∧
      Isometry E ∧ LinearMap.range E.toLinearMap = V ∧
      0 < rstar ∧ rstar < r_chart ∧ ContDiff ℝ ∞ g ∧ g p = 0 ∧ fderiv ℝ g p = 0 ∧
      (∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • outwardUnitNormal Ω p) = g x) ∧
      (∀ x ∈ Metric.ball p r_chart,
        x ∈ Ω ↔ (⟪outwardUnitNormal Ω p, x - p⟫_ℂ).re + g x < 0) ∧
      (∀ ζ : Cn k, ‖ζ‖ < r_chart → 0 ≤ g (p + E ζ)) ∧
      planeVanishingOrder (fun ζ : Cn k => g (p + E ζ)) = ⊤ ∧
      (∀ δ : ℝ, 0 < δ → ∃ ζ : Cn k, ‖ζ‖ < δ ∧ g (p + E ζ) ≠ 0) ∧
      (∀ r : ℝ, 0 < r → r ≤ rstar → 0 < planeRadius Ω (normalCollarPt Ω p r) V) ∧
      MonotoneOn (fun r => planeRadius Ω (normalCollarPt Ω p r) V) (Set.Ioc 0 rstar) ∧
      (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 < r → r < η →
        planeRadius Ω (normalCollarPt Ω p r) V < ε) ∧
      (∀ N : ℕ, 1 ≤ N → ∃ c_N r_N : ℝ, 0 < c_N ∧ 0 < r_N ∧ r_N ≤ rstar ∧
        ∀ r : ℝ, 0 < r → r ≤ r_N →
          c_N * r ^ (1 / (N : ℝ)) ≤ planeRadius Ω (normalCollarPt Ω p r) V) := by
  have hn : 1 ≤ n := hk1.trans hkn
  obtain ⟨r₀, hr₀, hcd_d, hgrad_norm, hray, -⟩ :=
    Cited.signedDist_contDiff hn (⊤ : ℕ∞) le_top Ω hb hD (hs.hasCkBoundary_enat ⊤)
  have hd_loc : ∀ q ∈ frontier Ω, IsLocalDefiningFunction ∞ Ω q (signedDist Ω) :=
    fun q hq => signedDist_isLocalDefiningFunction hD hr₀ hcd_d hgrad_norm hq
  obtain ⟨p, E, hp, hE, hvan_d, hnot_fr⟩ :=
    exists_infinite_plane_point hb hk1 hM hr₀ hcd_d hd_loc
  let V : Submodule ℂ (Cn n) := LinearMap.range E.toLinearMap
  have hfin_V : Module.finrank ℂ V = k :=
    (LinearMap.finrank_range_of_inj hE.injective).trans finrank_euclideanSpace_fin
  have hE_norm : ∀ ζ : Cn k, ‖E ζ‖ = ‖ζ‖ := fun ζ => by
    simpa [dist_zero_right, map_zero] using hE.dist_eq ζ 0
  let ν : Cn n := outwardUnitNormal Ω p
  have hν_norm : ‖ν‖ = 1 := hgrad_norm p (frontier_subset_tubularNbhd hr₀ hp)
  have hE_orth : ∀ ζ : Cn k, ⟪ν, E ζ⟫_ℂ = 0 :=
    inner_outwardUnitNormal_eq_zero_of_planeVanishingOrder_eq_top hr₀ hcd_d hp hvan_d
  have hV_orth : ∀ w ∈ V, ⟪ν, w⟫_ℂ = 0 := by
    rintro _ ⟨ζ, rfl⟩
    exact hE_orth ζ
  have hV_notMem : ∀ w ∈ V, p + w ∉ Ω :=
    fun w hw => add_notMem_of_inner_outwardUnitNormal_eq_zero hD hcs hr₀ hcd_d hgrad_norm hp
      (hV_orth w hw)
  obtain ⟨g, r_chart, hr_chart, hg_cd, hg_p, hg_fderiv_p, hg_inv, hchart_Ω, hchart_fr⟩ :=
    exists_smooth_boundary_graph hD hr₀ hcd_d hgrad_norm hp
  -- Slice graph properties of `ζ ↦ g (p + E ζ)`.
  have hg_nonneg : ∀ ζ : Cn k, ‖ζ‖ < r_chart → 0 ≤ g (p + E ζ) := by
    intro ζ hζ
    have hpE_ball : p + E ζ ∈ Metric.ball p r_chart := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hE_norm]
      exact hζ
    have hnot : p + E ζ ∉ Ω := hV_notMem (E ζ) ⟨ζ, rfl⟩
    have hge := mt (hchart_Ω (p + E ζ) hpE_ball).mpr hnot
    rw [add_sub_cancel_left, hE_orth ζ, Complex.zero_re, zero_add, not_lt] at hge
    exact hge
  have hg_van : planeVanishingOrder (fun ζ : Cn k => g (p + E ζ)) = ⊤ := by
    let L₀ : Cn n →L[ℝ] ℝ := fderiv ℝ (signedDist Ω) p
    have hL₀_eq : ∀ w : Cn n, L₀ w = (⟪ν, w⟫_ℂ).re := fun w =>
      (re_inner_realGrad (signedDist Ω) p w).symm
    let ρ_g : Cn n → ℝ := fun x => (⟪ν, x - p⟫_ℂ).re + g x
    have hρ_g_eq : ρ_g = fun x => L₀ (x - p) + g x := by
      ext x
      simp [ρ_g, hL₀_eq]
    have hρ_g_cd : ContDiff ℝ ∞ ρ_g := by
      rw [hρ_g_eq]
      exact (L₀.contDiff.comp (contDiff_id.sub contDiff_const)).add hg_cd
    have hρ_g_loc : IsLocalDefiningFunction ∞ Ω p ρ_g := by
      refine ⟨Metric.ball p r_chart, Metric.ball_mem_nhds p hr_chart, hρ_g_cd.contDiffOn,
        hchart_Ω, ?_⟩
      have hfd1 : HasFDerivAt (fun x : Cn n => L₀ (x - p)) L₀ p := by
        have hsub : (fun x : Cn n => L₀ (x - p)) = fun x : Cn n => L₀ x - L₀ p := by
          ext x
          exact map_sub L₀ x p
        rw [hsub]
        exact (L₀.hasFDerivAt (x := p)).sub_const (L₀ p)
      have hfd2 : HasFDerivAt g (0 : Cn n →L[ℝ] ℝ) p := by
        rw [← hg_fderiv_p]
        exact (hg_cd.differentiable (by simp) p).hasFDerivAt
      have hfd_ρ : HasFDerivAt ρ_g L₀ p := by
        rw [hρ_g_eq]
        have hsum := hfd1.fun_add hfd2
        rwa [add_zero] at hsum
      rw [hfd_ρ.fderiv]
      rcases hd_loc p hp with ⟨_, _, _, _, hdf_ne⟩
      exact hdf_ne
    have hindep := (Cited.definingFunction_order_independent Ω p (signedDist Ω) ρ_g
      (hd_loc p hp) hρ_g_loc).2 k E
    have hslice_eq : (fun ζ : Cn k => ρ_g (p + E ζ)) = fun ζ : Cn k => g (p + E ζ) := by
      ext ζ
      dsimp [ρ_g]
      rw [add_sub_cancel_left, hE_orth ζ, Complex.zero_re, zero_add]
    rw [← hslice_eq, ← hindep]
    exact hvan_d
  have hg_nonzero : ∀ δ : ℝ, 0 < δ → ∃ ζ : Cn k, ‖ζ‖ < δ ∧ g (p + E ζ) ≠ 0 := by
    intro δ hδ
    obtain ⟨ζ, hζ_lt, hζ_nfr⟩ := hnot_fr (min δ r_chart) (lt_min hδ hr_chart)
    refine ⟨ζ, hζ_lt.trans_le (min_le_left _ _), fun hg0 => hζ_nfr ?_⟩
    have hζ_rc : ‖ζ‖ < r_chart := hζ_lt.trans_le (min_le_right _ _)
    have hpE_ball : p + E ζ ∈ Metric.ball p r_chart := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hE_norm]
      exact hζ_rc
    rw [hchart_fr (p + E ζ) hpE_ball, add_sub_cancel_left, hE_orth ζ, Complex.zero_re, zero_add]
    exact hg0
  -- Step 4: Choose `ζ_*` and `rstar`, and prove all properties of `τ(r)`.
  obtain ⟨ζ_star, hζ_star_lt, hζ_star_ne⟩ := hg_nonzero (r_chart / 2) (half_pos hr_chart)
  have hζ_star_rc : ‖ζ_star‖ < r_chart := hζ_star_lt.trans (half_lt_self hr_chart)
  have hg_star_pos : 0 < g (p + E ζ_star) :=
    lt_of_le_of_ne (hg_nonneg ζ_star hζ_star_rc) hζ_star_ne.symm
  let rstar : ℝ := min (r_chart / 3) (min (r₀ / 2) (g (p + E ζ_star) / 2))
  have hrstar_pos : 0 < rstar :=
    lt_min (by positivity) (lt_min (half_pos hr₀) (half_pos hg_star_pos))
  have hrstar_lt_chart : rstar < r_chart := by
    calc rstar ≤ r_chart / 3 := min_le_left _ _
      _ < r_chart := by linarith
  have hrstar_lt_r₀ : rstar < r₀ := by
    calc rstar ≤ min (r₀ / 2) (g (p + E ζ_star) / 2) := min_le_right _ _
      _ ≤ r₀ / 2 := min_le_left _ _
      _ < r₀ := half_lt_self hr₀
  have hrstar_lt_gstar : rstar < g (p + E ζ_star) := by
    calc rstar ≤ min (r₀ / 2) (g (p + E ζ_star) / 2) := min_le_right _ _
      _ ≤ g (p + E ζ_star) / 2 := min_le_right _ _
      _ < g (p + E ζ_star) := half_lt_self hg_star_pos
  -- Key slice-membership equivalence at depth `0 < r ≤ rstar` for `‖ζ‖ < r_chart / 2`.
  have hslice_mem_iff : ∀ r : ℝ, 0 < r → r ≤ rstar → ∀ ζ : Cn k, ‖ζ‖ < r_chart / 2 →
      (normalCollarPt Ω p r + E ζ ∈ Ω ↔ g (p + E ζ) < r) := by
    intro r hr_pos hr_le ζ hζ_lt
    have hr_le_third : r ≤ r_chart / 3 := hr_le.trans (min_le_left _ _)
    have hball : normalCollarPt Ω p r + E ζ ∈ Metric.ball p r_chart := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsub : normalCollarPt Ω p r + E ζ - p = E ζ - (r : ℂ) • ν := by
        dsimp [normalCollarPt]
        abel
      rw [hsub]
      calc ‖E ζ - (r : ℂ) • ν‖ ≤ ‖E ζ‖ + ‖(r : ℂ) • ν‖ := norm_sub_le _ _
        _ = ‖ζ‖ + r * ‖ν‖ := by
            rw [hE_norm, norm_smul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
        _ = ‖ζ‖ + r := by rw [hν_norm, mul_one]
        _ < r_chart / 2 + r_chart / 3 := add_lt_add_of_lt_of_le hζ_lt hr_le_third
        _ < r_chart := by linarith
    have hre : (⟪ν, normalCollarPt Ω p r + E ζ - p⟫_ℂ).re = -r := by
      have hsub : normalCollarPt Ω p r + E ζ - p = E ζ - (r : ℂ) • ν := by
        dsimp [normalCollarPt]
        abel
      rw [hsub, inner_sub_right, hE_orth ζ, inner_smul_right,
        inner_self_eq_norm_sq_to_K, hν_norm]
      simp
    have hg_eq : g (normalCollarPt Ω p r + E ζ) = g (p + E ζ) := by
      have hshift : normalCollarPt Ω p r + E ζ = (p + E ζ) + ((-r : ℝ) : ℂ) • ν := by
        dsimp [normalCollarPt]
        simp only [neg_smul]
        abel
      rw [hshift]
      exact hg_inv (p + E ζ) (-r)
    rw [hchart_Ω _ hball, hre, hg_eq]
    constructor <;> intro h <;> linarith
  -- Admissible radius set `S r` for `planeRadius Ω (normalCollarPt Ω p r) V`.
  let S : ℝ → Set ℝ := fun r =>
    {R : ℝ | 0 < R ∧ ∀ w ∈ V, ‖w‖ < R → normalCollarPt Ω p r + w ∈ Ω}
  have hr_mem_S : ∀ r : ℝ, 0 < r → r ≤ rstar → r ∈ S r := by
    intro r hr_pos hr_le
    have hr_lt_r₀ : r < r₀ := hr_le.trans_lt hrstar_lt_r₀
    have hp_r_mem : normalCollarPt Ω p r ∈ Ω :=
      normalCollarPt_mem hD.isOpen hray hp hr_pos hr_lt_r₀
    have hbdist : bdist Ω (normalCollarPt Ω p r) = r :=
      bdist_normalCollarPt hray hp hr_pos.le hr_lt_r₀
    refine ⟨hr_pos, fun w _ hw => ?_⟩
    apply ball_bdist_subset hp_r_mem
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hbdist]
    exact hw
  have hS_le_star : ∀ r : ℝ, 0 < r → r ≤ rstar → ∀ R ∈ S r, R ≤ ‖ζ_star‖ := by
    intro r hr_pos hr_le R hR
    by_contra hgt
    push Not at hgt
    have hw_norm : ‖E ζ_star‖ < R := by rwa [hE_norm]
    have hmem : normalCollarPt Ω p r + E ζ_star ∈ Ω := hR.2 (E ζ_star) ⟨ζ_star, rfl⟩ hw_norm
    have hg_lt : g (p + E ζ_star) < r :=
      (hslice_mem_iff r hr_pos hr_le ζ_star hζ_star_lt).mp hmem
    linarith
  have hS_bdd : ∀ r : ℝ, 0 < r → r ≤ rstar → BddAbove (S r) :=
    fun r hr_pos hr_le => ⟨‖ζ_star‖, hS_le_star r hr_pos hr_le⟩
  refine ⟨p, V, E, g, r_chart, rstar, hp, hfin_V, hV_orth, hE, rfl,
    hrstar_pos, hrstar_lt_chart, hg_cd, hg_p, hg_fderiv_p, hg_inv, hchart_Ω,
    hg_nonneg, hg_van, hg_nonzero, ?_, ?_, ?_, ?_⟩
  -- 1. `0 < τ(r)` on `(0, rstar]`.
  · intro r hr_pos hr_le
    have hle : r ≤ planeRadius Ω (normalCollarPt Ω p r) V :=
      le_csSup (hS_bdd r hr_pos hr_le) (hr_mem_S r hr_pos hr_le)
    exact hr_pos.trans_le hle
  -- 2. `MonotoneOn τ (Ioc 0 rstar)`.
  · intro r₁ hr₁ r₂ hr₂ hr₁₂
    have hsub : S r₁ ⊆ S r₂ := by
      intro R hR
      have hR_lt_half : R < r_chart / 2 :=
        (hS_le_star r₁ hr₁.1 hr₁.2 R hR).trans_lt hζ_star_lt
      refine ⟨hR.1, ?_⟩
      rintro _ ⟨ζ, rfl⟩ hEζ_lt
      have hζ_lt_R : ‖ζ‖ < R := by rwa [← hE_norm]
      have hζ_lt_half : ‖ζ‖ < r_chart / 2 := hζ_lt_R.trans hR_lt_half
      have hmem₁ : normalCollarPt Ω p r₁ + E ζ ∈ Ω := hR.2 (E ζ) ⟨ζ, rfl⟩ hEζ_lt
      have hg_lt₁ : g (p + E ζ) < r₁ :=
        (hslice_mem_iff r₁ hr₁.1 hr₁.2 ζ hζ_lt_half).mp hmem₁
      exact (hslice_mem_iff r₂ hr₂.1 hr₂.2 ζ hζ_lt_half).mpr (hg_lt₁.trans_le hr₁₂)
    exact csSup_le_csSup (hS_bdd r₂ hr₂.1 hr₂.2) ⟨r₁, hr_mem_S r₁ hr₁.1 hr₁.2⟩ hsub
  -- 3. `τ(r) → 0` as `r → 0⁺`.
  · intro ε hε
    obtain ⟨ζ_ε, hζ_ε_lt, hζ_ε_ne⟩ :=
      hg_nonzero (min ε (r_chart / 2)) (lt_min hε (half_pos hr_chart))
    have hζ_ε_eps : ‖ζ_ε‖ < ε := hζ_ε_lt.trans_le (min_le_left _ _)
    have hζ_ε_half : ‖ζ_ε‖ < r_chart / 2 := hζ_ε_lt.trans_le (min_le_right _ _)
    have hg_ε_pos : 0 < g (p + E ζ_ε) :=
      lt_of_le_of_ne (hg_nonneg ζ_ε (hζ_ε_half.trans (half_lt_self hr_chart))) hζ_ε_ne.symm
    let η : ℝ := min (g (p + E ζ_ε)) rstar
    refine ⟨η, lt_min hg_ε_pos hrstar_pos, fun r hr_pos hr_lt => ?_⟩
    have hr_le_star : r ≤ rstar := (hr_lt.trans_le (min_le_right _ _)).le
    have hr_lt_gε : r < g (p + E ζ_ε) := hr_lt.trans_le (min_le_left _ _)
    have hle_norm : planeRadius Ω (normalCollarPt Ω p r) V ≤ ‖ζ_ε‖ := by
      refine csSup_le ⟨r, hr_mem_S r hr_pos hr_le_star⟩ fun R hR => ?_
      by_contra hgt
      push Not at hgt
      have hw_norm : ‖E ζ_ε‖ < R := by rwa [hE_norm]
      have hmem : normalCollarPt Ω p r + E ζ_ε ∈ Ω := hR.2 (E ζ_ε) ⟨ζ_ε, rfl⟩ hw_norm
      have hg_lt : g (p + E ζ_ε) < r :=
        (hslice_mem_iff r hr_pos hr_le_star ζ_ε hζ_ε_half).mp hmem
      linarith
    exact hle_norm.trans_lt hζ_ε_eps
  -- 4. Slow decay `c_N * r ^ (1 / N) ≤ τ(r)`.
  · intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hN_ne : (N : ℝ) ≠ 0 := hN_pos.ne'
    have hh_cd : ContDiff ℝ ∞ (fun ζ : Cn k => g (p + E ζ)) :=
      hg_cd.comp (contDiff_const.add (E.restrictScalars ℝ).contDiff)
    obtain ⟨M_N, hM_N_ge1, hM_N_bd⟩ :=
      exists_taylor_upper_bound_of_planeVanishingOrder_eq_top hh_cd hg_van (r_chart / 2) N
    have hM_N_pos : 0 < M_N := zero_lt_one.trans_le hM_N_ge1
    let a : ℝ := 1 / (2 * M_N)
    have ha_pos : 0 < a := by positivity
    let c_N : ℝ := a ^ (1 / (N : ℝ))
    have hc_N_pos : 0 < c_N := Real.rpow_pos_of_pos ha_pos _
    have hc_N_pow : c_N ^ N = a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha_pos.le, div_mul_cancel₀ 1 hN_ne, Real.rpow_one]
    let b : ℝ := r_chart / (4 * c_N)
    have hb_pos : 0 < b := div_pos hr_chart (by positivity)
    let r_N : ℝ := min rstar (b ^ N)
    have hr_N_pos : 0 < r_N := lt_min hrstar_pos (pow_pos hb_pos N)
    refine ⟨c_N, r_N, hc_N_pos, hr_N_pos, min_le_left _ _, fun r hr_pos hr_le => ?_⟩
    have hr_le_star : r ≤ rstar := hr_le.trans (min_le_left _ _)
    have hr_le_bN : r ≤ b ^ N := hr_le.trans (min_le_right _ _)
    let R : ℝ := c_N * r ^ (1 / (N : ℝ))
    have hR_pos : 0 < R := mul_pos hc_N_pos (Real.rpow_pos_of_pos hr_pos _)
    have hr_pow_N : (r ^ (1 / (N : ℝ))) ^ N = r := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hr_pos.le, div_mul_cancel₀ 1 hN_ne, Real.rpow_one]
    have hbN_rpow : (b ^ N) ^ (1 / (N : ℝ)) = b := by
      rw [← Real.rpow_natCast b N, ← Real.rpow_mul hb_pos.le, mul_one_div_cancel hN_ne,
        Real.rpow_one]
    have hR_le_quarter : R ≤ r_chart / 4 := by
      have hr_rpow_le : r ^ (1 / (N : ℝ)) ≤ b := by
        calc r ^ (1 / (N : ℝ)) ≤ (b ^ N) ^ (1 / (N : ℝ)) :=
              Real.rpow_le_rpow hr_pos.le hr_le_bN (by positivity)
          _ = b := hbN_rpow
      calc R = c_N * r ^ (1 / (N : ℝ)) := rfl
        _ ≤ c_N * b := mul_le_mul_of_nonneg_left hr_rpow_le hc_N_pos.le
        _ = r_chart / 4 := by
            dsimp [b]
            field_simp [hc_N_pos.ne']
    have hR_lt_half : R < r_chart / 2 := by linarith
    have hM_R_pow : M_N * R ^ N = r / 2 := by
      dsimp [R]
      rw [mul_pow, hc_N_pow, hr_pow_N]
      dsimp [a]
      field_simp [hM_N_pos.ne']
    have hR_mem : R ∈ S r := by
      refine ⟨hR_pos, ?_⟩
      rintro _ ⟨ζ, rfl⟩ hEζ_lt
      have hζ_lt_R : ‖ζ‖ < R := by rwa [← hE_norm]
      have hζ_lt_half : ‖ζ‖ < r_chart / 2 := hζ_lt_R.trans hR_lt_half
      refine (hslice_mem_iff r hr_pos hr_le_star ζ hζ_lt_half).mpr ?_
      calc g (p + E ζ)
          ≤ M_N * ‖ζ‖ ^ N := hM_N_bd ζ hζ_lt_half.le
        _ ≤ M_N * R ^ N :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg ζ) hζ_lt_R.le N) hM_N_pos.le
        _ = r / 2 := hM_R_pow
        _ < r := half_lt_self hr_pos
    exact le_csSup (hS_bdd r hr_pos hr_le_star) hR_mem

/-- Slice-graph part of `[lem:infinite-plane]`: if `maxPlaneType Ω k = ⊤`, there exist `p ∈ frontier Ω`,
a complex `k`-plane `V ⊆ T_p^ℂ ∂Ω` (`∀ w ∈ V, ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0`), a complex linear
isometry `E : ℂᵏ →L[ℂ] ℂⁿ` onto `V`, and a smooth local boundary graph `g` on `B(p, r_chart)`
invariant along `outwardUnitNormal Ω p` such that `h(ζ) = g(p + E ζ)` is nonnegative on
`B(0, r_chart)`, vanishes to infinite order at `0`, and is not identically zero on any ball around
`0`. -/
theorem lem_4_6_slice {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k = ⊤) :
    ∃ (p : Cn n) (V : Submodule ℂ (Cn n)) (E : Cn k →L[ℂ] Cn n)
      (g : Cn n → ℝ) (r_chart : ℝ),
      p ∈ frontier Ω ∧ Module.finrank ℂ V = k ∧
      (∀ w ∈ V, ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0) ∧
      Isometry E ∧ LinearMap.range E.toLinearMap = V ∧
      0 < r_chart ∧ ContDiff ℝ ∞ g ∧ g p = 0 ∧ fderiv ℝ g p = 0 ∧
      (∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • outwardUnitNormal Ω p) = g x) ∧
      (∀ x ∈ Metric.ball p r_chart,
        x ∈ Ω ↔ (⟪outwardUnitNormal Ω p, x - p⟫_ℂ).re + g x < 0) ∧
      (∀ ζ : Cn k, ‖ζ‖ < r_chart → 0 ≤ g (p + E ζ)) ∧
      planeVanishingOrder (fun ζ : Cn k => g (p + E ζ)) = ⊤ ∧
      (∀ δ : ℝ, 0 < δ → ∃ ζ : Cn k, ‖ζ‖ < δ ∧ g (p + E ζ) ≠ 0) := by
  obtain ⟨p, V, E, g, r_chart, rstar, hp, hfin, horth, hE, hrange,
    hrstar_pos, hrstar_lt, hcd, hgp, hdf, hinv, hchart, hnn, hvan, hnz, -, -, -, -⟩ :=
    lem_4_6_core Ω hb hD hs hcs k hk1 hkn hM
  exact ⟨p, V, E, g, r_chart, hp, hfin, horth, hE, hrange,
    hrstar_pos.trans hrstar_lt, hcd, hgp, hdf, hinv, hchart, hnn, hvan, hnz⟩

/-- Slice-radius part of `[lem:infinite-plane]` (including equation `(4.10)`): if
`maxPlaneType Ω k = ⊤`, there exist `p ∈ frontier Ω`, a complex `k`-plane `V ⊆ T_p^ℂ ∂Ω`, and
`r_* > 0` such that `τ(r) = planeRadius Ω (normalCollarPt Ω p r) V` is positive and nondecreasing
on `(0, r_*]`, tends to `0` as `r → 0⁺`, and satisfies `c_N r^{1/N} ≤ τ(r)` at sufficiently small
depths for every `N ≥ 1`. -/
theorem lem_4_6_radius {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k = ⊤) :
    ∃ (p : Cn n) (V : Submodule ℂ (Cn n)) (rstar : ℝ),
      p ∈ frontier Ω ∧ Module.finrank ℂ V = k ∧
      (∀ w ∈ V, ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0) ∧
      0 < rstar ∧
      (∀ r : ℝ, 0 < r → r ≤ rstar → 0 < planeRadius Ω (normalCollarPt Ω p r) V) ∧
      MonotoneOn (fun r => planeRadius Ω (normalCollarPt Ω p r) V) (Set.Ioc 0 rstar) ∧
      (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 < r → r < η →
        planeRadius Ω (normalCollarPt Ω p r) V < ε) ∧
      (∀ N : ℕ, 1 ≤ N → ∃ c_N r_N : ℝ, 0 < c_N ∧ 0 < r_N ∧ r_N ≤ rstar ∧
        ∀ r : ℝ, 0 < r → r ≤ r_N →
          c_N * r ^ (1 / (N : ℝ)) ≤ planeRadius Ω (normalCollarPt Ω p r) V) := by
  obtain ⟨p, V, _, _, _, rstar, hp, hfin, horth, -, -,
    hrstar_pos, -, -, -, -, -, -, -, -, -, hpos, hmono, htend, hslow⟩ :=
    lem_4_6_core Ω hb hD hs hcs k hk1 hkn hM
  exact ⟨p, V, rstar, hp, hfin, horth, hrstar_pos, hpos, hmono, htend, hslow⟩

/-- [lem:infinite-plane] **Lemma 4.6** (Infinite-contact plane slice). Let `Ω ⋐ ℂⁿ` be a bounded
domain with `C^∞` boundary (`HasSmoothBoundary Ω`) satisfying `HasComplexSupports Ω`, and let
`1 ≤ k ≤ n`. Suppose that `maxPlaneType Ω k = ⊤`. Then there exist `p ∈ frontier Ω`, a complex
`k`-plane `V : Submodule ℂ (Cn n)` (`Module.finrank ℂ V = k`) contained in the complex tangent
space `T_p^ℂ ∂Ω` (`∀ w ∈ V, ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0`), a complex linear isometry
`E : ℂᵏ →L[ℂ] ℂⁿ` with range `V`, a smooth boundary graph function `g : ℂⁿ → ℝ` on `B(p, r_chart)`
invariant along `outwardUnitNormal Ω p`, and a depth scale `0 < r_* < r_chart` such that:
1. `h(ζ) = g(p + E ζ)` is nonnegative on `B(0, r_chart)`, satisfies `planeVanishingOrder h = ⊤`,
 and is not identically zero on any neighborhood of `0`;
2. `τ(r) = planeRadius Ω (normalCollarPt Ω p r) V` is positive and nondecreasing on `(0, r_*]`,
 tends to `0` as `r → 0⁺`, and for every integer `N ≥ 1` there exist `c_N > 0` and
 `r_N ∈ (0, r_*]` (depending on `N`, quantified before `r`) such that
 `c_N * r ^ (1 / (N : ℝ)) ≤ τ(r)` for all `0 < r ≤ r_N`. -/
theorem lem_4_6 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k = ⊤) :
    ∃ (p : Cn n) (V : Submodule ℂ (Cn n)) (E : Cn k →L[ℂ] Cn n)
      (g : Cn n → ℝ) (r_chart rstar : ℝ),
      p ∈ frontier Ω ∧ Module.finrank ℂ V = k ∧
      (∀ w ∈ V, ⟪outwardUnitNormal Ω p, w⟫_ℂ = 0) ∧
      Isometry E ∧ LinearMap.range E.toLinearMap = V ∧
      0 < rstar ∧ rstar < r_chart ∧ ContDiff ℝ ∞ g ∧ g p = 0 ∧ fderiv ℝ g p = 0 ∧
      (∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • outwardUnitNormal Ω p) = g x) ∧
      (∀ x ∈ Metric.ball p r_chart,
        x ∈ Ω ↔ (⟪outwardUnitNormal Ω p, x - p⟫_ℂ).re + g x < 0) ∧
      (∀ ζ : Cn k, ‖ζ‖ < r_chart → 0 ≤ g (p + E ζ)) ∧
      planeVanishingOrder (fun ζ : Cn k => g (p + E ζ)) = ⊤ ∧
      (∀ δ : ℝ, 0 < δ → ∃ ζ : Cn k, ‖ζ‖ < δ ∧ g (p + E ζ) ≠ 0) ∧
      (∀ r : ℝ, 0 < r → r ≤ rstar → 0 < planeRadius Ω (normalCollarPt Ω p r) V) ∧
      MonotoneOn (fun r => planeRadius Ω (normalCollarPt Ω p r) V) (Set.Ioc 0 rstar) ∧
      (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ r : ℝ, 0 < r → r < η →
        planeRadius Ω (normalCollarPt Ω p r) V < ε) ∧
      (∀ N : ℕ, 1 ≤ N → ∃ c_N r_N : ℝ, 0 < c_N ∧ 0 < r_N ∧ r_N ≤ rstar ∧
        ∀ r : ℝ, 0 < r → r ≤ r_N →
          c_N * r ^ (1 / (N : ℝ)) ≤ planeRadius Ω (normalCollarPt Ω p r) V) :=
  lem_4_6_core Ω hb hD hs hcs k hk1 hkn hM

end CConvexGromov.Paper
