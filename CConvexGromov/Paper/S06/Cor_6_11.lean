import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Paper.S02.Lem_2_4
import CConvexGromov.Paper.S06.Lem_6_4
import CConvexGromov.Paper.S06.Lem_6_5
import CConvexGromov.Paper.S06.Lem_6_6
import CConvexGromov.Paper.S06.Lem_6_7
import CConvexGromov.Paper.S06.Thm_6_1
import CConvexGromov.Paper.S06.Cor_6_9
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Covering.BesicovitchVectorSpace
import Mathlib.MeasureTheory.Covering.Differentiation
import Mathlib.MeasureTheory.Measure.Stieltjes
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Corollary 6.11: Quantitative boundary comparison in the convex case

Paper reference: Section 6.5, Corollary 6.11 (`[cor:convex]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped Topology

section ConvexAux

open Set Filter Metric MeasureTheory MeasureTheory.Measure
open scoped ENNReal NNReal InnerProductSpace Topology

/-! ### 1. Lipschitz boundary of bounded convex domains -/

private lemma real_smul_eq_complex_smul {n : ℕ} (r : ℝ) (z : Cn n) :
    r • z = (r : ℂ) • z := by
  ext j
  simp [Complex.real_smul]

private lemma inner_re_real_smul_right {n : ℕ} (e z : Cn n) (r : ℝ) :
    (⟪e, r • z⟫_ℂ).re = r * (⟪e, z⟫_ℂ).re := by
  rw [real_smul_eq_complex_smul, inner_smul_right, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private lemma inner_re_add_real_smul_unit {n : ℕ} {e : Cn n} (he : ‖e‖ = 1)
    (z c : Cn n) (t : ℝ) :
    (⟪e, z + (t : ℂ) • e - c⟫_ℂ).re = (⟪e, z - c⟫_ℂ).re + t := by
  have hsub : z + (t : ℂ) • e - c = (z - c) + (t : ℂ) • e := by abel
  rw [hsub, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he]
  simp

/-- Any half-open segment `(z, w]` from `z ∈ closure Ω` into an interior ball `B(o, r) ⊆ Ω`
of a convex set `Ω` lies strictly inside `Ω`. -/
private lemma convex_combo_closure_ball {n : ℕ} {Ω : Set (Cn n)} (hconv : Convex ℝ Ω)
    {o : Cn n} {r : ℝ} (hball : Metric.ball o r ⊆ Ω)
    {z w : Cn n} (hz : z ∈ closure Ω) (hw : w ∈ Metric.ball o r)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    (1 - θ) • z + θ • w ∈ Ω := by
  rcases eq_or_lt_of_le hθ1 with rfl | hθ_lt
  · simpa using hball hw
  · have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt
    let δ : ℝ := r - dist w o
    have hδ_pos : 0 < δ := sub_pos.mpr (Metric.mem_ball.mp hw)
    let ε : ℝ := (θ / (1 - θ)) * (δ / 2)
    have hε_pos : 0 < ε := mul_pos (div_pos hθ0 h1θ) (half_pos hδ_pos)
    obtain ⟨z', hz'Ω, hzz'⟩ := Metric.mem_closure_iff.mp hz ε hε_pos
    let w' : Cn n := w + ((1 - θ) / θ) • (z - z')
    have hw'_ball : w' ∈ Metric.ball o r := by
      rw [Metric.mem_ball]
      have hdist_ww' : dist w' w = ((1 - θ) / θ) * dist z z' := by
        dsimp [w']
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (div_nonneg h1θ.le hθ0.le), ← dist_eq_norm]
      have hlt : ((1 - θ) / θ) * dist z z' < δ / 2 := by
        calc ((1 - θ) / θ) * dist z z'
            < ((1 - θ) / θ) * ε := mul_lt_mul_of_pos_left hzz' (div_pos h1θ hθ0)
          _ = δ / 2 := by
              dsimp [ε]
              field_simp [hθ0.ne', h1θ.ne']
      have htri := dist_triangle w' w o
      dsimp [δ] at hlt
      linarith
    have hcombo : (1 - θ) • z' + θ • w' = (1 - θ) • z + θ • w := by
      dsimp [w']
      rw [smul_add, smul_smul, mul_div_cancel₀ _ hθ0.ne', smul_sub]
      abel
    rw [← hcombo]
    exact hconv hz'Ω (hball hw'_ball) h1θ.le hθ0.le (by ring)

/-- Real orthogonal projection onto `{v : Re ⟪e, v⟫ = 0}` for a unit vector `e`. -/
private noncomputable def orthProjVec {n : ℕ} (e v : Cn n) : Cn n :=
  v - (((⟪e, v⟫_ℂ).re : ℝ) : ℂ) • e

private lemma orthProjVec_add_smul {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) (v : Cn n) (t : ℝ) :
    orthProjVec e (v + (t : ℂ) • e) = orthProjVec e v := by
  have hre : (⟪e, v + (t : ℂ) • e⟫_ℂ).re = (⟪e, v⟫_ℂ).re + t := by
    rw [inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he]
    simp
  unfold orthProjVec
  rw [hre, Complex.ofReal_add, add_smul]
  abel

private lemma orthProjVec_sub {n : ℕ} (e v₁ v₂ : Cn n) :
    orthProjVec e v₁ - orthProjVec e v₂ = orthProjVec e (v₁ - v₂) := by
  unfold orthProjVec
  have hre : (⟪e, v₁ - v₂⟫_ℂ).re = (⟪e, v₁⟫_ℂ).re - (⟪e, v₂⟫_ℂ).re := by
    rw [inner_sub_right, Complex.sub_re]
  rw [hre, Complex.ofReal_sub, sub_smul]
  abel

private lemma norm_orthProjVec_le {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) (v : Cn n) :
    ‖orthProjVec e v‖ ≤ ‖v‖ := by
  have hve : (⟪v, e⟫_ℂ).re = (⟪e, v⟫_ℂ).re := by
    rw [← inner_conj_symm, Complex.conj_re]
  have hself : ∀ w : Cn n, (⟪w, w⟫_ℂ).re = ‖w‖ ^ 2 := by
    intro w
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  have hsq : ‖orthProjVec e v‖ ^ 2 = ‖v‖ ^ 2 - ((⟪e, v⟫_ℂ).re) ^ 2 := by
    rw [← hself (orthProjVec e v)]
    change (⟪v - ((⟪e, v⟫_ℂ).re : ℂ) • e, v - ((⟪e, v⟫_ℂ).re : ℂ) • e⟫_ℂ).re =
      ‖v‖ ^ 2 - ((⟪e, v⟫_ℂ).re) ^ 2
    rw [inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K v, inner_self_eq_norm_sq_to_K e, he]
    simp [sq, hve]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith [sq_nonneg ((⟪e, v⟫_ℂ).re)])

/-- Radial clamping of `Cn n` onto the closed ball of radius `δ > 0`, which is `2`-Lipschitz. -/
private noncomputable def radialClamp {n : ℕ} (δ : ℝ) (u : Cn n) : Cn n :=
  if ‖u‖ ≤ δ then u else (δ / ‖u‖) • u

private lemma norm_radialClamp_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (u : Cn n) :
    ‖radialClamp δ u‖ ≤ δ := by
  unfold radialClamp
  split_ifs with hle
  · exact hle
  · push Not at hle
    have hu_pos : 0 < ‖u‖ := hδ.trans hle
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hu_pos.le),
      div_mul_cancel₀ _ hu_pos.ne']

private lemma radialClamp_eq_self {n : ℕ} {δ : ℝ} {u : Cn n} (hu : ‖u‖ ≤ δ) :
    radialClamp δ u = u := by
  unfold radialClamp
  split_ifs
  rfl

private lemma radialClamp_of_gt {n : ℕ} {δ : ℝ} {u : Cn n} (hu : δ < ‖u‖) :
    radialClamp δ u = (δ / ‖u‖) • u := by
  unfold radialClamp
  split_ifs with hle
  · exfalso; linarith
  · rfl

private lemma norm_radialClamp_sub_le {n : ℕ} {δ : ℝ} (hδ : 0 < δ) (u₁ u₂ : Cn n) :
    ‖radialClamp δ u₁ - radialClamp δ u₂‖ ≤ 2 * ‖u₁ - u₂‖ := by
  by_cases h1 : ‖u₁‖ ≤ δ <;> by_cases h2 : ‖u₂‖ ≤ δ
  · rw [radialClamp_eq_self h1, radialClamp_eq_self h2]
    linarith [norm_nonneg (u₁ - u₂)]
  · push Not at h2
    have hu₂_pos : 0 < ‖u₂‖ := hδ.trans h2
    rw [radialClamp_eq_self h1, radialClamp_of_gt h2]
    have hsplit : u₁ - (δ / ‖u₂‖) • u₂ = (u₁ - u₂) + ((‖u₂‖ - δ) / ‖u₂‖) • u₂ := by
      have hcoef : (1 : ℝ) - δ / ‖u₂‖ = (‖u₂‖ - δ) / ‖u₂‖ := by
        field_simp [hu₂_pos.ne']
      calc u₁ - (δ / ‖u₂‖) • u₂
          = (u₁ - u₂) + ((1 : ℝ) • u₂ - (δ / ‖u₂‖) • u₂) := by simp [one_smul]
        _ = (u₁ - u₂) + ((1 : ℝ) - δ / ‖u₂‖) • u₂ := by rw [sub_smul]
        _ = (u₁ - u₂) + ((‖u₂‖ - δ) / ‖u₂‖) • u₂ := by rw [hcoef]
    have hdiff_le : ‖u₂‖ - δ ≤ ‖u₁ - u₂‖ := by
      have htri : ‖u₂‖ - ‖u₁‖ ≤ ‖u₁ - u₂‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le u₂ u₁
      linarith
    calc ‖u₁ - (δ / ‖u₂‖) • u₂‖
        ≤ ‖u₁ - u₂‖ + ‖((‖u₂‖ - δ) / ‖u₂‖) • u₂‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖u₁ - u₂‖ + (‖u₂‖ - δ) := by
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) hu₂_pos.le),
            div_mul_cancel₀ _ hu₂_pos.ne']
      _ ≤ 2 * ‖u₁ - u₂‖ := by linarith
  · push Not at h1
    have hu₁_pos : 0 < ‖u₁‖ := hδ.trans h1
    rw [radialClamp_eq_self h2, radialClamp_of_gt h1, norm_sub_rev]
    have hsplit : u₂ - (δ / ‖u₁‖) • u₁ = (u₂ - u₁) + ((‖u₁‖ - δ) / ‖u₁‖) • u₁ := by
      have hcoef : (1 : ℝ) - δ / ‖u₁‖ = (‖u₁‖ - δ) / ‖u₁‖ := by
        field_simp [hu₁_pos.ne']
      calc u₂ - (δ / ‖u₁‖) • u₁
          = (u₂ - u₁) + ((1 : ℝ) • u₁ - (δ / ‖u₁‖) • u₁) := by simp [one_smul]
        _ = (u₂ - u₁) + ((1 : ℝ) - δ / ‖u₁‖) • u₁ := by rw [sub_smul]
        _ = (u₂ - u₁) + ((‖u₁‖ - δ) / ‖u₁‖) • u₁ := by rw [hcoef]
    have hdiff_le : ‖u₁‖ - δ ≤ ‖u₁ - u₂‖ := by
      have htri : ‖u₁‖ - ‖u₂‖ ≤ ‖u₁ - u₂‖ := norm_sub_norm_le u₁ u₂
      linarith
    calc ‖u₂ - (δ / ‖u₁‖) • u₁‖
        ≤ ‖u₂ - u₁‖ + ‖((‖u₁‖ - δ) / ‖u₁‖) • u₁‖ := by rw [hsplit]; exact norm_add_le _ _
      _ = ‖u₁ - u₂‖ + (‖u₁‖ - δ) := by
          rw [norm_sub_rev u₂ u₁, norm_smul,
            Real.norm_of_nonneg (div_nonneg (by linarith) hu₁_pos.le),
            div_mul_cancel₀ _ hu₁_pos.ne']
      _ ≤ 2 * ‖u₁ - u₂‖ := by linarith
  · push Not at h1 h2
    have hu₁_pos : 0 < ‖u₁‖ := hδ.trans h1
    have hu₂_pos : 0 < ‖u₂‖ := hδ.trans h2
    rw [radialClamp_of_gt h1, radialClamp_of_gt h2]
    have hsplit :
        (δ / ‖u₁‖) • u₁ - (δ / ‖u₂‖) • u₂ =
          (δ / ‖u₁‖) • (u₁ - u₂) + ((δ * (‖u₂‖ - ‖u₁‖)) / (‖u₁‖ * ‖u₂‖)) • u₂ := by
      have hcoef : δ / ‖u₁‖ - δ / ‖u₂‖ = (δ * (‖u₂‖ - ‖u₁‖)) / (‖u₁‖ * ‖u₂‖) := by
        field_simp [hu₁_pos.ne', hu₂_pos.ne']
      rw [smul_sub, ← hcoef, sub_smul]
      abel
    have h1_le : δ / ‖u₁‖ ≤ 1 := div_le_one_of_le₀ h1.le hu₁_pos.le
    calc ‖(δ / ‖u₁‖) • u₁ - (δ / ‖u₂‖) • u₂‖
        ≤ ‖(δ / ‖u₁‖) • (u₁ - u₂)‖ +
            ‖((δ * (‖u₂‖ - ‖u₁‖)) / (‖u₁‖ * ‖u₂‖)) • u₂‖ := by
          rw [hsplit]; exact norm_add_le _ _
      _ = (δ / ‖u₁‖) * ‖u₁ - u₂‖ + (δ / ‖u₁‖) * |‖u₂‖ - ‖u₁‖| := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg (div_nonneg hδ.le hu₁_pos.le),
            Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hδ,
            abs_of_pos (mul_pos hu₁_pos hu₂_pos)]
          congr 1
          field_simp [hu₁_pos.ne', hu₂_pos.ne']
      _ ≤ 1 * ‖u₁ - u₂‖ + 1 * ‖u₁ - u₂‖ := by
          refine add_le_add (mul_le_mul_of_nonneg_right h1_le (norm_nonneg _)) ?_
          calc (δ / ‖u₁‖) * |‖u₂‖ - ‖u₁‖|
              ≤ 1 * |‖u₂‖ - ‖u₁‖| := mul_le_mul_of_nonneg_right h1_le (abs_nonneg _)
            _ ≤ 1 * ‖u₁ - u₂‖ := by
                rw [one_mul, one_mul, abs_sub_comm]
                exact abs_norm_sub_norm_le u₁ u₂
      _ = 2 * ‖u₁ - u₂‖ := by ring

/-- Every bounded convex domain `Ω ⊂ ℂⁿ` (`n ≥ 1`) has Lipschitz boundary. -/
private lemma hasLipschitzBoundary_of_convex {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω) :
    HasLipschitzBoundary Ω := by
  have hΩ : IsOpen Ω := hD.isOpen
  obtain ⟨o, ho⟩ := hD.nonempty
  set r_in : ℝ := bdist Ω o
  have hr_in_pos : 0 < r_in := bdist_pos_of_isBounded hn hΩ hb ho
  have hball_o : Metric.ball o r_in ⊆ Ω := ball_bdist_subset_of_isOpen hΩ ho
  set D_diam : ℝ := Metric.diam Ω + 1
  have hD_diam_pos : 0 < D_diam := by linarith [Metric.diam_nonneg (s := Ω)]
  intro p hp
  have hp_not_mem : p ∉ Ω := fun hpΩ => hp.2 (by rwa [hΩ.interior_eq])
  have hp_not_ball : p ∉ Metric.ball o r_in := fun hpb => hp_not_mem (hball_o hpb)
  set d_po : ℝ := ‖o - p‖
  have hd_po_ge : r_in ≤ d_po := by
    have : r_in ≤ dist p o := not_lt.mp (mt Metric.mem_ball.mpr hp_not_ball)
    rwa [dist_comm, dist_eq_norm] at this
  have hd_po_pos : 0 < d_po := hr_in_pos.trans_le hd_po_ge
  let e : Cn n := ((d_po⁻¹ : ℝ) : ℂ) • (o - p)
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hd_po_pos.le),
      inv_mul_cancel₀ hd_po_pos.ne']
  have hp_add_d : p + (d_po : ℂ) • e = o := by
    dsimp only [e]
    rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hd_po_pos.ne', Complex.ofReal_one,
      one_smul, add_sub_cancel]
  let S : Cn n → Set ℝ := fun u => {s : ℝ | p + u + (s : ℂ) • e ∈ Ω}
  let G : Cn n → ℝ := fun u => sInf (S u)
  -- Properties of the vertical slice `S u` for `‖u‖ < r_in / 2`.
  have hd_po_mem : ∀ {u : Cn n}, ‖u‖ < r_in / 2 → d_po ∈ S u := by
    intro u hu
    show p + u + (d_po : ℂ) • e ∈ Ω
    have heq : p + u + (d_po : ℂ) • e = o + u := by
      calc p + u + (d_po : ℂ) • e = (p + (d_po : ℂ) • e) + u := by abel
        _ = o + u := by rw [hp_add_d]
    rw [heq]
    apply hball_o
    rw [Metric.mem_ball, dist_self_add_left]
    linarith
  have hS_bdd : ∀ {u : Cn n}, ‖u‖ < r_in / 2 → BddBelow (S u) := by
    intro u hu
    refine ⟨d_po - D_diam - r_in, fun s hs => ?_⟩
    have hmem : p + u + (s : ℂ) • e ∈ Ω := hs
    have hdist : dist (p + u + (s : ℂ) • e) o ≤ Metric.diam Ω :=
      Metric.dist_le_diam_of_mem hb hmem ho
    have hsub : (p + u + (s : ℂ) • e) - o = u + ((s - d_po : ℝ) : ℂ) • e := by
      calc (p + u + (s : ℂ) • e) - o
          = (p + u + (s : ℂ) • e) - (p + (d_po : ℂ) • e) := by rw [hp_add_d]
        _ = u + ((s : ℂ) - (d_po : ℂ)) • e := by rw [sub_smul]; abel
        _ = u + ((s - d_po : ℝ) : ℂ) • e := by rw [Complex.ofReal_sub]
    have habs : |s - d_po| ≤ ‖u + ((s - d_po : ℝ) : ℂ) • e‖ + ‖u‖ := by
      have h1 : ‖((s - d_po : ℝ) : ℂ) • e‖ = |s - d_po| := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, he_norm, mul_one]
      rw [← h1]
      simpa using norm_sub_le (u + ((s - d_po : ℝ) : ℂ) • e) u
    rw [dist_eq_norm, hsub] at hdist
    have hlt : d_po - s ≤ |s - d_po| := by
      rw [abs_sub_comm]
      exact le_abs_self _
    dsimp [D_diam]
    linarith
  have hS_open : ∀ u : Cn n, IsOpen (S u) := by
    intro u
    exact hΩ.preimage (continuous_const.add (Complex.continuous_ofReal.smul continuous_const))
  have hS_upward : ∀ {u : Cn n}, ‖u‖ < r_in / 2 →
      ∀ {s₁ s₂ : ℝ}, s₁ ∈ S u → s₁ ≤ s₂ → s₂ ≤ d_po → s₂ ∈ S u := by
    intro u hu s₁ s₂ hs₁ hs₁₂ hs₂d
    rcases eq_or_lt_of_le hs₁₂ with rfl | hlt
    · exact hs₁
    · have hden_pos : 0 < d_po - s₁ := by linarith
      let θ : ℝ := (s₂ - s₁) / (d_po - s₁)
      have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr hlt.le) hden_pos.le
      have hθ1 : θ ≤ 1 := (div_le_one hden_pos).mpr (by linarith)
      have hcombo :
          (1 - θ) • (p + u + (s₁ : ℂ) • e) + θ • (p + u + (d_po : ℂ) • e) =
            p + u + (s₂ : ℂ) • e := by
        have hs_eq : (1 - θ) * s₁ + θ * d_po = s₂ := by
          dsimp only [θ]
          field_simp [hden_pos.ne']
          ring
        simp only [Complex.coe_smul]
        rw [smul_add (1 - θ) (p + u), smul_add (1 - θ) p u,
          smul_add θ (p + u), smul_add θ p u,
          ← mul_smul (1 - θ) s₁ e, ← mul_smul θ d_po e]
        calc (1 - θ) • p + (1 - θ) • u + ((1 - θ) * s₁) • e +
              (θ • p + θ • u + (θ * d_po) • e)
            = ((1 - θ) + θ) • p + ((1 - θ) + θ) • u + ((1 - θ) * s₁ + θ * d_po) • e := by
              rw [add_smul (1 - θ) θ p, add_smul (1 - θ) θ u,
                add_smul ((1 - θ) * s₁) (θ * d_po) e]
              abel
          _ = p + u + s₂ • e := by
              rw [sub_add_cancel, one_smul, one_smul, hs_eq]
      show p + u + (s₂ : ℂ) • e ∈ Ω
      rw [← hcombo]
      exact hconv hs₁ (hd_po_mem hu) (sub_nonneg.mpr hθ1) hθ0 (by ring)
  have hG_not_mem : ∀ {u : Cn n}, ‖u‖ < r_in / 2 → G u ∉ S u := by
    intro u hu hmem
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hS_open u) (G u) hmem
    have hlt : G u - ε / 2 ∈ Metric.ball (G u) ε := by
      rw [Metric.mem_ball, Real.dist_eq]
      have : (G u - ε / 2) - G u = -(ε / 2) := by ring
      rw [this, abs_neg, abs_of_pos (half_pos hε)]
      exact half_lt_self hε
    have hle : G u ≤ G u - ε / 2 := csInf_le (hS_bdd hu) (hball hlt)
    linarith
  have hG_lt_d_po : ∀ {u : Cn n}, ‖u‖ < r_in / 2 → G u < d_po := by
    intro u hu
    exact lt_of_le_of_ne (csInf_le (hS_bdd hu) (hd_po_mem hu))
      (fun heq => hG_not_mem hu (heq ▸ hd_po_mem hu))
  have hS_iff : ∀ {u : Cn n}, ‖u‖ < r_in / 2 → ∀ {s : ℝ}, s ≤ d_po →
      (s ∈ S u ↔ G u < s) := by
    intro u hu s hs
    constructor
    · intro hs_mem
      exact lt_of_le_of_ne (csInf_le (hS_bdd hu) hs_mem)
        (fun heq => hG_not_mem hu (heq.symm ▸ hs_mem))
    · intro hlt
      obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ :=
        (csInf_lt_iff (hS_bdd hu) ⟨d_po, hd_po_mem hu⟩).mp hlt
      exact hS_upward hu hs₁_mem hs₁_lt.le hs
  have hG_closure : ∀ {u : Cn n}, ‖u‖ < r_in / 2 →
      p + u + (G u : ℂ) • e ∈ closure Ω := by
    intro u hu
    rw [Metric.mem_closure_iff]
    intro ε hε
    let s' : ℝ := min d_po (G u + ε / 2)
    have hs'_gt : G u < s' := lt_min (hG_lt_d_po hu) (by linarith)
    have hs'_le : s' ≤ d_po := min_le_left _ _
    have hs'_mem : p + u + (s' : ℂ) • e ∈ Ω := (hS_iff hu hs'_le).mpr hs'_gt
    refine ⟨p + u + (s' : ℂ) • e, hs'_mem, ?_⟩
    have hsub : (p + u + (G u : ℂ) • e) - (p + u + (s' : ℂ) • e) =
        ((G u - s' : ℝ) : ℂ) • e := by
      rw [Complex.ofReal_sub, sub_smul]
      abel
    rw [dist_eq_norm, hsub, norm_smul, Complex.norm_real, Real.norm_eq_abs, he_norm, mul_one,
      abs_sub_comm, abs_of_pos (sub_pos.mpr hs'_gt)]
    have : s' ≤ G u + ε / 2 := min_le_right _ _
    linarith
  have hG_zero : G 0 = 0 := by
    have h0_lt : ‖(0 : Cn n)‖ < r_in / 2 := by simp [half_pos hr_in_pos]
    apply le_antisymm
    · by_contra hgt
      push Not at hgt
      let s : ℝ := min (d_po / 2) (G 0 / 2)
      have hs_pos : 0 < s := lt_min (half_pos hd_po_pos) (half_pos hgt)
      have hs_le : s ≤ d_po := (min_le_left _ _).trans (half_le_self hd_po_pos.le)
      let θ : ℝ := s / d_po
      have hθ0 : 0 < θ := div_pos hs_pos hd_po_pos
      have hθ1 : θ ≤ 1 := (div_le_one hd_po_pos).mpr hs_le
      have hcombo : (1 - θ) • p + θ • o = p + (0 : Cn n) + (s : ℂ) • e := by
        rw [← hp_add_d, add_zero, real_smul_eq_complex_smul (1 - θ),
          real_smul_eq_complex_smul θ, smul_add, smul_smul]
        have h1 : ((1 - θ : ℝ) : ℂ) + (θ : ℂ) = 1 := by norm_cast; ring
        have h2 : (θ : ℂ) * (d_po : ℂ) = (s : ℂ) := by
          norm_cast
          dsimp [θ]
          exact div_mul_cancel₀ s hd_po_pos.ne'
        calc ((1 - θ : ℝ) : ℂ) • p + ((θ : ℂ) • p + ((θ : ℂ) * (d_po : ℂ)) • e)
            = (((1 - θ : ℝ) : ℂ) + (θ : ℂ)) • p + ((θ : ℂ) * (d_po : ℂ)) • e := by
              rw [add_smul]; abel
          _ = p + (s : ℂ) • e := by rw [h1, h2, one_smul]
      have hs_mem : s ∈ S 0 := by
        show p + 0 + (s : ℂ) • e ∈ Ω
        rw [← hcombo]
        exact convex_combo_closure_ball hconv hball_o hp.1 (Metric.mem_ball_self hr_in_pos)
          hθ0 hθ1
      have hle : G 0 ≤ s := csInf_le (hS_bdd h0_lt) hs_mem
      have hs_lt : s < G 0 := (min_le_right _ _).trans_lt (half_lt_self hgt)
      linarith
    · by_contra hlt
      push Not at hlt
      have h0_mem : (0 : ℝ) ∈ S 0 := (hS_iff h0_lt hd_po_pos.le).mpr hlt
      have hp_mem : p ∈ Ω := by simpa [S] using h0_mem
      exact hp_not_mem hp_mem
  -- Cone Lipschitz bound on `G` over `‖u‖ ≤ δ := r_in / 8`.
  set δ : ℝ := r_in / 8
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hcone_step : ∀ {u₁ u₂ : Cn n}, ‖u₁‖ ≤ δ → ‖u₂‖ ≤ δ → u₁ ≠ u₂ →
      G u₂ ≤ (1 - ‖u₂ - u₁‖ / (r_in / 2)) * G u₁ + (‖u₂ - u₁‖ / (r_in / 2)) * d_po := by
    intro u₁ u₂ hu₁ hu₂ hne
    have hu₁_lt : ‖u₁‖ < r_in / 2 := by dsimp [δ] at hu₁; linarith
    have hu₂_lt : ‖u₂‖ < r_in / 2 := by dsimp [δ] at hu₂; linarith
    let Δ : ℝ := ‖u₂ - u₁‖
    have hΔ_pos : 0 < Δ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
    have hΔ_le : Δ ≤ r_in / 4 := by
      have htri : ‖u₂ - u₁‖ ≤ ‖u₂‖ + ‖u₁‖ := norm_sub_le u₂ u₁
      dsimp [Δ]
      dsimp [δ] at hu₁ hu₂
      linarith
    let θ : ℝ := Δ / (r_in / 2)
    have hθ0 : 0 < θ := div_pos hΔ_pos (half_pos hr_in_pos)
    have hθ_half : θ ≤ 1 / 2 := by
      dsimp [θ]
      rw [div_le_iff₀ (half_pos hr_in_pos)]
      linarith
    have hθ1 : θ ≤ 1 := by linarith
    let w : Cn n := o + u₁ + ((r_in / 2) / Δ) • (u₂ - u₁)
    have hw_ball : w ∈ Metric.ball o r_in := by
      rw [Metric.mem_ball]
      have hsub : w - o = u₁ + ((r_in / 2) / Δ) • (u₂ - u₁) := by dsimp [w]; abel
      rw [dist_eq_norm, hsub]
      have hnorm : ‖u₁ + ((r_in / 2) / Δ) • (u₂ - u₁)‖ ≤ ‖u₁‖ + r_in / 2 := by
        calc ‖u₁ + ((r_in / 2) / Δ) • (u₂ - u₁)‖
            ≤ ‖u₁‖ + ‖((r_in / 2) / Δ) • (u₂ - u₁)‖ := norm_add_le _ _
          _ = ‖u₁‖ + r_in / 2 := by
              rw [norm_smul, Real.norm_of_nonneg (div_nonneg (half_pos hr_in_pos).le hΔ_pos.le),
                div_mul_cancel₀ _ hΔ_pos.ne']
      dsimp [δ] at hu₁
      linarith
    let s_new : ℝ := (1 - θ) * G u₁ + θ * d_po
    have hcombo : (1 - θ) • (p + u₁ + (G u₁ : ℂ) • e) + θ • w = p + u₂ + (s_new : ℂ) • e := by
      have hw_eq : w = p + (u₁ + ((r_in / 2) / Δ) • (u₂ - u₁)) + (d_po : ℂ) • e := by
        dsimp only [w]
        rw [← hp_add_d]
        abel
      have hθ_mul : θ * ((r_in / 2) / Δ) = 1 := by
        dsimp only [θ]
        field_simp [hΔ_pos.ne', hr_in_pos.ne']
      have hu_eq : (1 - θ) • u₁ + θ • (u₁ + ((r_in / 2) / Δ) • (u₂ - u₁)) = u₂ := by
        rw [smul_add, smul_smul, hθ_mul, one_smul]
        calc (1 - θ) • u₁ + (θ • u₁ + (u₂ - u₁))
            = ((1 - θ) + θ) • u₁ + (u₂ - u₁) := by rw [add_smul]; abel
          _ = u₂ := by simp
      have hs_eq : (1 - θ) * G u₁ + θ * d_po = s_new := rfl
      rw [hw_eq]
      simp only [Complex.coe_smul]
      rw [smul_add (1 - θ) (p + u₁), smul_add (1 - θ) p u₁,
        smul_add θ (p + (u₁ + (r_in / 2 / Δ) • (u₂ - u₁))),
        smul_add θ p (u₁ + (r_in / 2 / Δ) • (u₂ - u₁)),
        ← mul_smul (1 - θ) (G u₁) e, ← mul_smul θ d_po e]
      calc (1 - θ) • p + (1 - θ) • u₁ + ((1 - θ) * G u₁) • e +
            (θ • p + θ • (u₁ + (r_in / 2 / Δ) • (u₂ - u₁)) + (θ * d_po) • e)
          = ((1 - θ) + θ) • p +
              ((1 - θ) • u₁ + θ • (u₁ + (r_in / 2 / Δ) • (u₂ - u₁))) +
              ((1 - θ) * G u₁ + θ * d_po) • e := by
            rw [add_smul (1 - θ) θ p, add_smul ((1 - θ) * G u₁) (θ * d_po) e]
            abel
        _ = p + u₂ + s_new • e := by
            rw [sub_add_cancel, one_smul, hu_eq, hs_eq]
    have hs_mem : s_new ∈ S u₂ := by
      show p + u₂ + (s_new : ℂ) • e ∈ Ω
      rw [← hcombo]
      exact convex_combo_closure_ball hconv hball_o (hG_closure hu₁_lt) hw_ball hθ0 hθ1
    exact csInf_le (hS_bdd hu₂_lt) hs_mem
  have hG_ge_neg : ∀ {u : Cn n}, ‖u‖ ≤ δ → -d_po ≤ G u := by
    intro u hu
    rcases eq_or_ne u 0 with rfl | hne
    · rw [hG_zero]; linarith
    · have h0_le : ‖(0 : Cn n)‖ ≤ δ := by simp [hδ_pos.le]
      have hstep := hcone_step hu h0_le hne
      rw [hG_zero, zero_sub, norm_neg] at hstep
      have hθ_le : ‖u‖ / (r_in / 2) ≤ 1 / 2 := by
        rw [div_le_iff₀ (half_pos hr_in_pos)]
        dsimp [δ] at hu
        linarith
      have h1θ_ge : 1 / 2 ≤ 1 - ‖u‖ / (r_in / 2) := by linarith
      rcases le_or_gt 0 (G u) with hnn | hneg
      · linarith
      · have hmul1 : (1 / 2 : ℝ) * (-G u) ≤ (1 - ‖u‖ / (r_in / 2)) * (-G u) :=
          mul_le_mul_of_nonneg_right h1θ_ge (by linarith)
        have hmul2 : (‖u‖ / (r_in / 2)) * d_po ≤ (1 / 2 : ℝ) * d_po :=
          mul_le_mul_of_nonneg_right hθ_le hd_po_pos.le
        linarith
  set L_G : ℝ := 4 * d_po / r_in
  have hL_G_pos : 0 < L_G := by dsimp [L_G]; positivity
  have hG_lip_ball : ∀ {u₁ u₂ : Cn n}, ‖u₁‖ ≤ δ → ‖u₂‖ ≤ δ →
      |G u₁ - G u₂| ≤ L_G * ‖u₁ - u₂‖ := by
    have hone : ∀ {u₁ u₂ : Cn n}, ‖u₁‖ ≤ δ → ‖u₂‖ ≤ δ →
        G u₂ - G u₁ ≤ L_G * ‖u₂ - u₁‖ := by
      intro u₁ u₂ hu₁ hu₂
      rcases eq_or_ne u₁ u₂ with rfl | hne
      · simp
      · have hstep := hcone_step hu₁ hu₂ hne
        have hθ_nn : 0 ≤ ‖u₂ - u₁‖ / (r_in / 2) :=
          div_nonneg (norm_nonneg _) (half_pos hr_in_pos).le
        have hd_sub : d_po - G u₁ ≤ 2 * d_po := by linarith [hG_ge_neg hu₁]
        have h1 : G u₂ - G u₁ ≤ (‖u₂ - u₁‖ / (r_in / 2)) * (d_po - G u₁) := by linarith
        have h2 : (‖u₂ - u₁‖ / (r_in / 2)) * (d_po - G u₁) ≤
            (‖u₂ - u₁‖ / (r_in / 2)) * (2 * d_po) :=
          mul_le_mul_of_nonneg_left hd_sub hθ_nn
        have h3 : (‖u₂ - u₁‖ / (r_in / 2)) * (2 * d_po) = L_G * ‖u₂ - u₁‖ := by
          dsimp [L_G]
          field_simp [hr_in_pos.ne']
          ring
        linarith
    intro u₁ u₂ hu₁ hu₂
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h := hone hu₁ hu₂
      rw [norm_sub_rev] at h
      linarith
    · exact hone hu₂ hu₁
  -- Assemble the global Lipschitz function `g` and chart radius `r₀`.
  let g : Cn n → ℝ := fun x => G (radialClamp δ (orthProjVec e (x - p)))
  let K : ℝ≥0 := ⟨2 * L_G, by positivity⟩
  have hK_coe : (K : ℝ) = 2 * L_G := rfl
  have hg_lip : LipschitzWith K g := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    rw [Real.dist_eq]
    have hc1 : ‖radialClamp δ (orthProjVec e (x - p))‖ ≤ δ := norm_radialClamp_le hδ_pos _
    have hc2 : ‖radialClamp δ (orthProjVec e (y - p))‖ ≤ δ := norm_radialClamp_le hδ_pos _
    have hproj_diff : orthProjVec e (x - p) - orthProjVec e (y - p) = orthProjVec e (x - y) := by
      rw [orthProjVec_sub]
      congr 1
      abel
    calc |g x - g y|
        ≤ L_G * ‖radialClamp δ (orthProjVec e (x - p)) -
            radialClamp δ (orthProjVec e (y - p))‖ := hG_lip_ball hc1 hc2
      _ ≤ L_G * (2 * ‖orthProjVec e (x - p) - orthProjVec e (y - p)‖) :=
          mul_le_mul_of_nonneg_left (norm_radialClamp_sub_le hδ_pos _ _) hL_G_pos.le
      _ = (2 * L_G) * ‖orthProjVec e (x - y)‖ := by rw [hproj_diff]; ring
      _ ≤ (2 * L_G) * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (norm_orthProjVec_le he_norm (x - y)) (by positivity)
      _ = (K : ℝ) * dist x y := by rw [hK_coe, dist_eq_norm]
  have hg_inv : ∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • e) = g x := by
    intro x t
    dsimp only [g]
    have hsub : x + (t : ℂ) • e - p = (x - p) + (t : ℂ) • e := by abel
    rw [hsub, orthProjVec_add_smul he_norm]
  let r₀ : ℝ := min δ (d_po / 2)
  have hr₀_pos : 0 < r₀ := lt_min hδ_pos (half_pos hd_po_pos)
  refine ⟨r₀, hr₀_pos, e, he_norm, g, K, hg_lip, hg_inv, ?_⟩
  intro x hx
  have hxp_lt : ‖x - p‖ < r₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
  let u : Cn n := orthProjVec e (x - p)
  let s : ℝ := (⟪e, x - p⟫_ℂ).re
  have hu_le : ‖u‖ ≤ ‖x - p‖ := norm_orthProjVec_le he_norm (x - p)
  have hu_lt_δ : ‖u‖ < δ := hu_le.trans_lt (hxp_lt.trans_le (min_le_left _ _))
  have hu_lt_half : ‖u‖ < r_in / 2 := by dsimp [δ] at hu_lt_δ; linarith
  have hs_le_d : s ≤ d_po := by
    have hs_abs : |s| ≤ ‖x - p‖ := by
      dsimp [s]
      calc |(⟪e, x - p⟫_ℂ).re|
          ≤ ‖⟪e, x - p⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖e‖ * ‖x - p‖ := norm_inner_le_norm e (x - p)
        _ = ‖x - p‖ := by rw [he_norm, one_mul]
    have hs_lt : s < d_po / 2 := (le_abs_self s).trans_lt
      (hs_abs.trans_lt (hxp_lt.trans_le (min_le_right _ _)))
    linarith
  have hx_decomp : x = p + u + (s : ℂ) • e := by
    dsimp [u, orthProjVec, s]
    abel
  have hg_eq : g x = G u := by
    dsimp [g, u]
    rw [radialClamp_eq_self hu_lt_δ.le]
  rw [hg_eq]
  change x ∈ Ω ↔ G u < s
  rw [← hS_iff hu_lt_half hs_le_d]
  show x ∈ Ω ↔ p + u + (s : ℂ) • e ∈ Ω
  rw [← hx_decomp]

/-! ### 2. 1D Lipschitz FTC and Mercer's `1 / 2` Kobayashi lower bound on convex domains -/

private lemma stieltjesId_measure_eq_volume :
    StieltjesFunction.id.measure = (volume : Measure ℝ) := by
  refine Measure.ext_of_Icc _ _ fun a b _ => ?_
  simp [StieltjesFunction.measure_Icc, StieltjesFunction.id_leftLim, Real.volume_Icc]

private lemma monotone_lipschitz_ae_hasDerivAt_and_lintegral {f : ℝ → ℝ} {C : ℝ≥0}
    (hf_mono : Monotone f) (hf_lip : LipschitzWith C f) :
    (∀ᵐ x : ℝ, HasDerivAt f (deriv f x) x) ∧
      ∀ {u v : ℝ}, u ≤ v →
        ∫⁻ x in Icc u v, ENNReal.ofReal (deriv f x) = ENNReal.ofReal (f v - f u) := by
  have hf_cont : Continuous f := hf_lip.continuous
  have hf_leftLim : ∀ x : ℝ, Function.leftLim f x = f x :=
    fun x => hf_cont.continuousWithinAt.leftLim_eq
  let F₁ : StieltjesFunction ℝ :=
    { toFun := f
      mono' := hf_mono
      right_continuous' := fun x => hf_cont.continuousWithinAt }
  have hg_mono : Monotone (fun x : ℝ => (C : ℝ) * x - f x) := by
    intro x y hxy
    have hdist : dist (f y) (f x) ≤ (C : ℝ) * dist y x := hf_lip.dist_le_mul y x
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (hf_mono hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy)] at hdist
    dsimp only
    linarith
  have hg_cont : Continuous (fun x : ℝ => (C : ℝ) * x - f x) :=
    (continuous_const.mul continuous_id).sub hf_cont
  let F₂ : StieltjesFunction ℝ :=
    { toFun := fun x => (C : ℝ) * x - f x
      mono' := hg_mono
      right_continuous' := fun x => hg_cont.continuousWithinAt }
  have hF_sum : F₁ + F₂ = C • StieltjesFunction.id := by
    ext x
    change f x + ((C : ℝ) * x - f x) = (C : ℝ) * x
    ring
  have hmeas_sum : F₁.measure + F₂.measure = C • (volume : Measure ℝ) := by
    rw [← StieltjesFunction.measure_add, hF_sum, StieltjesFunction.measure_smul,
      stieltjesId_measure_eq_volume]
  have hF₁_ac : F₁.measure ≪ (volume : Measure ℝ) := by
    refine Measure.AbsolutelyContinuous.mk fun s _ hs => nonpos_iff_eq_zero.mp ?_
    calc F₁.measure s
        ≤ F₁.measure s + F₂.measure s := le_self_add
      _ = (F₁.measure + F₂.measure) s := rfl
      _ = (C • (volume : Measure ℝ)) s := by rw [hmeas_sum]
      _ = 0 := by simp [hs]
  let φ : ℝ → ℝ := fun x => (rnDeriv F₁.measure volume x).toReal
  have hφ_loc : LocallyIntegrable φ volume :=
    locallyIntegrable_iff.mpr fun K hK =>
      Measure.integrableOn_toReal_rnDeriv hK.measure_lt_top.ne
  have h_wd : volume.withDensity (rnDeriv F₁.measure volume) = F₁.measure :=
    Measure.withDensity_rnDeriv_eq F₁.measure volume hF₁_ac
  have h_int_Icc : ∀ {a b : ℝ}, a ≤ b → ∫ t in Icc a b, φ t = f b - f a := by
    intro a b hab
    rw [Measure.setIntegral_toReal_rnDeriv_eq_withDensity' measurableSet_Icc, h_wd,
      measureReal_def, StieltjesFunction.measure_Icc]
    change (ENNReal.ofReal (f b - Function.leftLim f a)).toReal = f b - f a
    rw [hf_leftLim a, ENNReal.toReal_ofReal (sub_nonneg.mpr (hf_mono hab))]
  have h_ae_rn : ∀ᵐ x : ℝ, HasDerivAt f (φ x) x ∧ rnDeriv F₁.measure volume x < ⊤ := by
    filter_upwards [(Besicovitch.vitaliFamily (volume : Measure ℝ)).ae_tendsto_average_norm_sub
      hφ_loc, rnDeriv_lt_top F₁.measure volume] with x hx hlt
    refine ⟨?_, hlt⟩
    have h_avg_r : Tendsto (fun r : ℝ => ⨍ t in closedBall x r, ‖φ t - φ x‖) (𝓝[>] 0) (𝓝 0) :=
      hx.comp (Besicovitch.tendsto_filterAt (volume : Measure ℝ) x)
    have h_ball_zero : Tendsto (fun r : ℝ => r⁻¹ * ∫ t in closedBall x r, ‖φ t - φ x‖)
        (𝓝[>] 0) (𝓝 0) := by
      have h2 := h_avg_r.const_mul 2
      rw [mul_zero] at h2
      refine Tendsto.congr' ?_ h2
      filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
      rw [setAverage_eq, smul_eq_mul, Real.closedBall_eq_Icc, measureReal_def, Real.volume_Icc]
      have h2r : (x + r) - (x - r) = 2 * r := by ring
      rw [h2r, ENNReal.toReal_ofReal (by positivity)]
      field_simp [hr.ne']
    rw [hasDerivAt_iff_tendsto_slope, slope_fun_def_field, tendsto_iff_norm_sub_tendsto_zero]
    have h_dist_pos : Tendsto (fun y : ℝ => |y - x|) (𝓝[≠] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have hcont : Continuous (fun y : ℝ => |y - x|) := (continuous_id.sub continuous_const).abs
        simpa using hcont.tendsto x |>.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with y hy
        exact abs_pos.mpr (sub_ne_zero.mpr hy)
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (h_ball_zero.comp h_dist_pos)
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ x)
    dsimp only [Function.comp_apply]
    let a : ℝ := min x y
    let b : ℝ := max x y
    let r : ℝ := |y - x|
    have hr_pos : 0 < r := abs_pos.mpr (sub_ne_zero.mpr hy)
    have hab : a ≤ b := min_le_max
    have hba : b - a = r := by
      rcases lt_or_gt_of_ne hy with hlt_yx | hgt_yx
      · simp [a, b, r, min_eq_right hlt_yx.le, max_eq_left hlt_yx.le,
          abs_of_neg (sub_neg.mpr hlt_yx)]
      · simp [a, b, r, min_eq_left hgt_yx.le, max_eq_right hgt_yx.le,
          abs_of_pos (sub_pos.mpr hgt_yx)]
    have hslope_eq : (f y - f x) / (y - x) = (f b - f a) / r := by
      rcases lt_or_gt_of_ne hy with hlt_yx | hgt_yx
      · simp only [a, b, r, min_eq_right hlt_yx.le, max_eq_left hlt_yx.le,
          abs_of_neg (sub_neg.mpr hlt_yx)]
        have h1 : y - x ≠ 0 := sub_ne_zero.mpr hlt_yx.ne
        have h2 : -(y - x) ≠ 0 := neg_ne_zero.mpr h1
        field_simp [h1, h2]
        ring
      · simp [a, b, r, min_eq_left hgt_yx.le, max_eq_right hgt_yx.le,
          abs_of_pos (sub_pos.mpr hgt_yx)]
    have hsub_ball : Icc a b ⊆ closedBall x r := by
      rw [Real.closedBall_eq_Icc]
      refine Icc_subset_Icc ?_ ?_
      · have h1 : -(y - x) ≤ r := neg_le_abs (y - x)
        exact le_min (by linarith) (by linarith)
      · have h1 : y - x ≤ r := le_abs_self (y - x)
        exact max_le (by linarith) (by linarith)
    have hK_ball : IsCompact (closedBall x r) := isCompact_closedBall x r
    have hK_Icc : IsCompact (Icc a b) := isCompact_Icc
    have hint_ball : IntegrableOn (fun t => ‖φ t - φ x‖) (closedBall x r) volume :=
      ((hφ_loc.integrableOn_isCompact hK_ball).sub
        (integrableOn_const hK_ball.measure_lt_top.ne)).norm
    have hint_Icc_φ : IntegrableOn φ (Icc a b) volume :=
      (hφ_loc.integrableOn_isCompact hK_ball).mono_set hsub_ball
    have hint_Icc_c : IntegrableOn (fun _ => φ x) (Icc a b) volume :=
      integrableOn_const hK_Icc.measure_lt_top.ne
    have h_const_int : ∫ t in Icc a b, φ x = r * φ x := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc, hba,
        ENNReal.toReal_ofReal hr_pos.le]
    rw [hslope_eq, ← h_int_Icc hab]
    have h_rewrite : (∫ t in Icc a b, φ t) / r - φ x =
        r⁻¹ * ∫ t in Icc a b, (φ t - φ x) := by
      rw [integral_sub hint_Icc_φ hint_Icc_c, h_const_int]
      field_simp [hr_pos.ne']
    rw [h_rewrite, norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hr_pos.le)
    calc ‖∫ t in Icc a b, (φ t - φ x)‖
        ≤ ∫ t in Icc a b, ‖φ t - φ x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ t in closedBall x r, ‖φ t - φ x‖ :=
          setIntegral_mono_set hint_ball (ae_of_all _ fun _ => norm_nonneg _)
            hsub_ball.eventuallyLE
  refine ⟨?_, ?_⟩
  · filter_upwards [h_ae_rn] with x ⟨hd, _⟩
    rwa [hd.deriv]
  · intro u v huv
    have h_congr : ∀ᵐ x : ℝ ∂volume.restrict (Icc u v),
        ENNReal.ofReal (deriv f x) = rnDeriv F₁.measure volume x := by
      refine ae_restrict_of_ae ?_
      filter_upwards [h_ae_rn] with x ⟨hd, hlt⟩
      rw [hd.deriv, ENNReal.ofReal_toReal hlt.ne]
    rw [lintegral_congr_ae h_congr, Measure.setLIntegral_rnDeriv' hF₁_ac measurableSet_Icc,
      StieltjesFunction.measure_Icc]
    change ENNReal.ofReal (f v - Function.leftLim f u) = ENNReal.ofReal (f v - f u)
    rw [hf_leftLim u]

private lemma lipschitz_ae_differentiableAt {u : ℝ → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) :
    ∀ᵐ x : ℝ, DifferentiableAt ℝ u x := by
  let f : ℝ → ℝ := fun x => u x + (C : ℝ) * x
  have hf_mono : Monotone f := by
    intro x y hxy
    have hdist := hu.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hdist
    have hle : u x - u y ≤ (C : ℝ) * (y - x) := (le_abs_self _).trans hdist
    dsimp [f]; linarith
  have hf_lip : LipschitzWith (C + C) f := by
    refine LipschitzWith.of_dist_le_mul fun x y => ?_
    push_cast
    calc dist (f x) (f y)
        = |(u x - u y) + (C : ℝ) * (x - y)| := by
          rw [Real.dist_eq]; dsimp [f]; ring_nf
      _ ≤ |u x - u y| + |(C : ℝ) * (x - y)| := abs_add_le _ _
      _ = dist (u x) (u y) + (C : ℝ) * dist x y := by
          rw [Real.dist_eq, Real.dist_eq, abs_mul, abs_of_nonneg (NNReal.coe_nonneg C)]
      _ ≤ (C : ℝ) * dist x y + (C : ℝ) * dist x y := add_le_add (hu.dist_le_mul x y) le_rfl
      _ = ((C : ℝ) + (C : ℝ)) * dist x y := by ring
  filter_upwards [(monotone_lipschitz_ae_hasDerivAt_and_lintegral hf_mono hf_lip).1] with x hx
  have heq : u = fun y => f y - (C : ℝ) * y := by ext y; simp [f]
  rw [heq]
  exact hx.differentiableAt.sub (differentiableAt_id.const_mul (C : ℝ))

private lemma ofReal_sub_le_lintegral_abs_deriv_Icc {g : ℝ → ℝ} {L : ℝ≥0}
    (hg : LipschitzWith L g) {a b : ℝ} (hab : a ≤ b) :
    ENNReal.ofReal (g b - g a) ≤ ∫⁻ t in Icc a b, ENNReal.ofReal |deriv g t| := by
  rcases le_or_gt (g b - g a) 0 with hnp | hpos
  · rw [ENNReal.ofReal_of_nonpos hnp]
    exact zero_le
  · let F : ℝ → ℝ := fun t => g t + (L : ℝ) * t
    have hF_mono : Monotone F := by
      intro x y hxy
      have hdist := hg.dist_le_mul x y
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at hdist
      have hle : g x - g y ≤ (L : ℝ) * (y - x) := (le_abs_self _).trans hdist
      dsimp [F]; linarith
    have hF_lip : LipschitzWith (L + L) F := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      push_cast
      calc dist (F x) (F y)
          = |(g x - g y) + (L : ℝ) * (x - y)| := by rw [Real.dist_eq]; dsimp [F]; ring_nf
        _ ≤ |g x - g y| + |(L : ℝ) * (x - y)| := abs_add_le _ _
        _ = dist (g x) (g y) + (L : ℝ) * dist x y := by
            rw [Real.dist_eq, Real.dist_eq, abs_mul, abs_of_nonneg (NNReal.coe_nonneg L)]
        _ ≤ (L : ℝ) * dist x y + (L : ℝ) * dist x y := add_le_add (hg.dist_le_mul x y) le_rfl
        _ = ((L : ℝ) + (L : ℝ)) * dist x y := by ring
    have hF_ftc := (monotone_lipschitz_ae_hasDerivAt_and_lintegral hF_mono hF_lip).2 hab
    have h_ae : ∀ᵐ t ∂volume.restrict (Icc a b),
        ENNReal.ofReal (deriv F t) ≤ ENNReal.ofReal |deriv g t| + ENNReal.ofReal (L : ℝ) := by
      refine ae_restrict_of_ae ?_
      filter_upwards [lipschitz_ae_differentiableAt hg] with t hg_diff
      have hF_deriv : deriv F t = deriv g t + (L : ℝ) :=
        (hg_diff.hasDerivAt.add
          ((hasDerivAt_id t).const_mul (L : ℝ) |>.congr_deriv (mul_one _))).deriv
      have hle : deriv F t ≤ |deriv g t| + (L : ℝ) := by
        rw [hF_deriv]
        exact add_le_add (le_abs_self _) le_rfl
      calc ENNReal.ofReal (deriv F t)
          ≤ ENNReal.ofReal (|deriv g t| + (L : ℝ)) := ENNReal.ofReal_le_ofReal hle
        _ = ENNReal.ofReal |deriv g t| + ENNReal.ofReal (L : ℝ) :=
            ENNReal.ofReal_add (abs_nonneg _) (NNReal.coe_nonneg L)
    have h_int_le := lintegral_mono_ae h_ae
    rw [hF_ftc, lintegral_add_right _ measurable_const, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Icc] at h_int_le
    have hba_nn : 0 ≤ b - a := sub_nonneg.mpr hab
    have hLba_nn : 0 ≤ (L : ℝ) * (b - a) := mul_nonneg (NNReal.coe_nonneg L) hba_nn
    have hF_diff : F b - F a = (g b - g a) + (L : ℝ) * (b - a) := by dsimp [F]; ring
    rw [hF_diff, ENNReal.ofReal_add hpos.le hLba_nn,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg L)] at h_int_le
    exact (ENNReal.add_le_add_iff_right ENNReal.ofReal_ne_top).mp h_int_le

private lemma differentiableAt_finset_sum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ι : Type*} (s : Finset ι) {f : ι → ℝ → E} {x : ℝ}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      have h1 : DifferentiableAt ℝ (f a) x := hf a (Finset.mem_insert_self a s)
      have h2 : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x :=
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have heq : (fun y => ∑ i ∈ insert a s, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
        ext y
        exact Finset.sum_insert ha
      rw [heq]
      exact h1.add h2

private lemma ofLp_sum_aux {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cn n) (k : Fin n) :
    (∑ j ∈ s, f j).ofLp k = ∑ j ∈ s, (f j).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma lipschitz_cnn_ae_differentiableAt {n : ℕ} {σ : ℝ → Cn n} {C : ℝ≥0}
    (hσ : LipschitzWith C σ) : ∀ᵐ x : ℝ, DifferentiableAt ℝ σ x := by
  have hnorm_apply : ∀ (v : Cn n) (j : Fin n), ‖v.ofLp j‖ ≤ ‖v‖ := by
    intro v j
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq (norm_nonneg (v.ofLp j))]
    exact Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun i _ => sq_nonneg ‖v.ofLp i‖) (Finset.mem_univ j))
  have hcoord : ∀ j : Fin n, ∀ᵐ x : ℝ,
      DifferentiableAt ℝ (fun y => ((σ y).ofLp j).re) x ∧
        DifferentiableAt ℝ (fun y => ((σ y).ofLp j).im) x := by
    intro j
    have hu_lip : LipschitzWith C (fun x => ((σ x).ofLp j).re) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      calc dist (((σ x).ofLp j).re) (((σ y).ofLp j).re)
          = |((σ x - σ y).ofLp j).re| := by simp [Real.dist_eq]
        _ ≤ ‖(σ x - σ y).ofLp j‖ := Complex.abs_re_le_norm _
        _ ≤ ‖σ x - σ y‖ := hnorm_apply (σ x - σ y) j
        _ = dist (σ x) (σ y) := (dist_eq_norm _ _).symm
        _ ≤ (C : ℝ) * dist x y := hσ.dist_le_mul x y
    have hw_lip : LipschitzWith C (fun x => ((σ x).ofLp j).im) := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      calc dist (((σ x).ofLp j).im) (((σ y).ofLp j).im)
          = |((σ x - σ y).ofLp j).im| := by simp [Real.dist_eq]
        _ ≤ ‖(σ x - σ y).ofLp j‖ := Complex.abs_im_le_norm _
        _ ≤ ‖σ x - σ y‖ := hnorm_apply (σ x - σ y) j
        _ = dist (σ x) (σ y) := (dist_eq_norm _ _).symm
        _ ≤ (C : ℝ) * dist x y := hσ.dist_le_mul x y
    filter_upwards [lipschitz_ae_differentiableAt hu_lip,
      lipschitz_ae_differentiableAt hw_lip] with x hux hwx
    exact ⟨hux, hwx⟩
  filter_upwards [ae_all_iff.mpr hcoord] with x hx
  have hσ_eq : σ = fun y => ∑ j : Fin n,
      ((((σ y).ofLp j).re : ℝ) • EuclideanSpace.single j (1 : ℂ) +
        (((σ y).ofLp j).im : ℝ) • EuclideanSpace.single j Complex.I) := by
    ext y k
    rw [eq_comm, ofLp_sum_aux]
    simp [Finset.sum_add_distrib]
  rw [hσ_eq]
  refine differentiableAt_finset_sum Finset.univ fun j _ => ?_
  exact ((hx j).1.smul_const (EuclideanSpace.single j (1 : ℂ))).add
    ((hx j).2.smul_const (EuclideanSpace.single j Complex.I))

private lemma norm_deriv_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ → E} {K : ℝ≥0} (hσ : LipschitzWith K σ) (t : ℝ) :
    ‖deriv σ t‖ ≤ K := by
  by_cases hd : DifferentiableAt ℝ σ t
  · have h := hd.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at h
    have h_norm : Tendsto (fun s => ‖(s - t)⁻¹ • (σ s - σ t)‖) (𝓝[>] t) (𝓝 ‖deriv σ t‖) :=
      (continuous_norm.continuousAt.tendsto.comp h).mono_left (nhdsGT_le_nhdsNE t)
    refine le_of_tendsto h_norm ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    have hst : 0 < s - t := sub_pos.mpr hs
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hst, ← dist_eq_norm, inv_mul_le_iff₀ hst]
    simpa [Real.dist_eq, abs_of_pos hst, mul_comm] using hσ.dist_le_mul s t
  · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]
    exact NNReal.coe_nonneg K

/-- Pointwise Carathéodory–Kobayashi lower bound from a right half-plane affine map: if
`Ω` is open and `Re ⟪e', ζ - q⟫ > 0` for all `ζ ∈ Ω`, then at every `u ∈ Ω`,
`|Re ⟪e', v⟫| / (2 * Re ⟪e', u - q⟫) ≤ kobayashiRoyden Ω u v`. -/
private lemma cayley_re_div_le_kobayashiRoyden {n : ℕ} {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {e' q : Cn n} (hpos : ∀ ζ ∈ Ω, 0 < (⟪e', ζ - q⟫_ℂ).re)
    {u : Cn n} (hu : u ∈ Ω) (v : Cn n) :
    |(⟪e', v⟫_ℂ).re| / (2 * (⟪e', u - q⟫_ℂ).re) ≤ kobayashiRoyden Ω u v := by
  let ℓ : Cn n →L[ℂ] ℂ := innerSL ℂ e'
  have hℓ_apply : ∀ x : Cn n, ℓ x = ⟪e', x⟫_ℂ := fun _ => rfl
  let g : Cn n → ℂ := fun ζ => ℓ ζ - ℓ q
  have hg_eq : ∀ ζ : Cn n, g ζ = ⟪e', ζ - q⟫_ℂ := by
    intro ζ
    dsimp [g]
    rw [hℓ_apply, hℓ_apply, ← inner_sub_right]
  have hgu_pos : 0 < (g u).re := by rw [hg_eq]; exact hpos u hu
  let φ_cay : ℂ → ℂ := fun ξ => (ξ - g u) / (ξ + star (g u))
  let ψ : Cn n → ℂ := φ_cay ∘ g
  have hden_ne : ∀ ζ ∈ Ω, g ζ + star (g u) ≠ 0 := by
    intro ζ hζ h0
    have hre : (g ζ + star (g u)).re = (g ζ).re + (g u).re := by simp
    rw [h0, Complex.zero_re] at hre
    have hζ_pos : 0 < (g ζ).re := by rw [hg_eq]; exact hpos ζ hζ
    linarith
  have hψ_maps : MapsTo ψ Ω (Metric.ball (0 : ℂ) 1) := by
    intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right]
    dsimp only [ψ, φ_cay, Function.comp_apply]
    have hζ_pos : 0 < (g ζ).re := by rw [hg_eq]; exact hpos ζ hζ
    have hid : ‖g ζ + star (g u)‖ ^ 2 - ‖g ζ - g u‖ ^ 2 = 4 * (g ζ).re * (g u).re := by
      rw [Complex.sq_norm, Complex.sq_norm]
      simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.sub_re, Complex.sub_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    have hden_pos : 0 < ‖g ζ + star (g u)‖ := norm_pos_iff.mpr (hden_ne ζ hζ)
    rw [norm_div]
    refine (div_lt_one hden_pos).mpr ?_
    exact (sq_lt_sq₀ (norm_nonneg _) hden_pos.le).mp (by nlinarith)
  have hψ_diff : DifferentiableOn ℂ ψ Ω := by
    intro ζ hζ
    have hd1 : HasDerivAt (fun ξ : ℂ => ξ - g u) 1 (g ζ) := (hasDerivAt_id (g ζ)).sub_const (g u)
    have hd2 : HasDerivAt (fun ξ : ℂ => ξ + star (g u)) 1 (g ζ) :=
      (hasDerivAt_id (g ζ)).add_const (star (g u))
    have hφ_at : DifferentiableAt ℂ φ_cay (g ζ) := (hd1.div hd2 (hden_ne ζ hζ)).differentiableAt
    have hg_at : DifferentiableAt ℂ g ζ := (ℓ.differentiableAt).sub_const (ℓ q)
    exact (hφ_at.comp ζ hg_at).differentiableWithinAt
  have hψ_u : ψ u = 0 := by simp [ψ, φ_cay]
  have hden_u : g u + star (g u) = ((2 * (g u).re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  have hden_u_ne : g u + star (g u) ≠ 0 := hden_ne u hu
  have hφ_deriv : HasDerivAt φ_cay (((2 * (g u).re : ℝ) : ℂ)⁻¹) (g u) := by
    have hd1 : HasDerivAt (fun ξ : ℂ => ξ - g u) 1 (g u) := (hasDerivAt_id (g u)).sub_const (g u)
    have hd2 : HasDerivAt (fun ξ : ℂ => ξ + star (g u)) 1 (g u) :=
      (hasDerivAt_id (g u)).add_const (star (g u))
    have hdiv := hd1.div hd2 hden_u_ne
    have hval : (1 * (g u + star (g u)) - (g u - g u) * 1) / (g u + star (g u)) ^ 2 =
        (((2 * (g u).re : ℝ) : ℂ)⁻¹) := by
      rw [sub_self, zero_mul, sub_zero, one_mul, hden_u]
      have h2_ne : ((2 * (g u).re : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (by positivity)
      field_simp [h2_ne]
    exact hval ▸ hdiv
  have hg_fderiv : HasFDerivAt g ℓ u := (ℓ.hasFDerivAt).sub_const (ℓ q)
  have hψ_fderiv : HasFDerivAt ψ ((((2 * (g u).re : ℝ) : ℂ)⁻¹) • ℓ) u :=
    hφ_deriv.comp_hasFDerivAt u hg_fderiv
  have hfderiv_norm : ‖fderiv ℂ ψ u v‖ = ‖⟪e', v⟫_ℂ‖ / (2 * (g u).re) := by
    rw [hψ_fderiv.fderiv, _root_.smul_apply, hℓ_apply, smul_eq_mul,
      norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
  calc |(⟪e', v⟫_ℂ).re| / (2 * (⟪e', u - q⟫_ℂ).re)
      = |(⟪e', v⟫_ℂ).re| / (2 * (g u).re) := by rw [hg_eq]
    _ ≤ ‖⟪e', v⟫_ℂ‖ / (2 * (g u).re) :=
        div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)
    _ = ‖fderiv ℂ ψ u v‖ := hfderiv_norm.symm
    _ ≤ caratheodoryReiffen Ω u v :=
        norm_fderiv_le_caratheodoryReiffen hΩ hu v hψ_diff hψ_maps hψ_u
    _ ≤ kobayashiRoyden Ω u v := caratheodoryReiffen_le_kobayashiRoyden hΩ hu v

/-- Sharpened Mercer `1 / 2` distance-to-boundary lower bound `(6.25)` on bounded convex domains:
`(1 / 2) * |log (bdist Ω z / bdist Ω w)| ≤ kobayashiDist Ω z w`. -/
private lemma half_abs_log_bdist_le_kobayashiDist {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    {z w : Cn n} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    (1 / 2 : ℝ) * |Real.log (bdist Ω z / bdist Ω w)| ≤ kobayashiDist Ω z w := by
  have hΩ : IsOpen Ω := hD.isOpen
  have hc : IsCConvex Ω := hD.isCConvex_of_convex hconv
  have hm_kob : IsMetricOn (kobayashiDist Ω) Ω := (lem_2_4_2 Ω hb hc).2.1
  wlog hbw_le : bdist Ω w ≤ bdist Ω z generalizing z w
  · have hle' : bdist Ω z ≤ bdist Ω w := le_of_not_ge hbw_le
    have hbz_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
    have hbw_pos : 0 < bdist Ω w := bdist_pos_of_isBounded hn hΩ hb hw
    have habs_eq : |Real.log (bdist Ω z / bdist Ω w)| = |Real.log (bdist Ω w / bdist Ω z)| := by
      rw [Real.log_div hbz_pos.ne' hbw_pos.ne', Real.log_div hbw_pos.ne' hbz_pos.ne', abs_sub_comm]
    rw [habs_eq, hm_kob.symm hz hw]
    exact this hw hz hle'
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  have hbz_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
  have hbw_pos : 0 < bdist Ω w := bdist_pos_of_isBounded hn hΩ hb hw
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded hn ⟨w, hw⟩ hb
  obtain ⟨q, hq_fr, hq_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne w
  have hbw_eq : bdist Ω w = dist w q := hq_dist
  have hq_not_mem : q ∉ Ω := fun hqΩ => hq_fr.2 (by rwa [hΩ.interior_eq])
  -- Supporting real hyperplane at `q` via Hahn–Banach separation.
  obtain ⟨L_sep, hL_sep⟩ := geometric_hahn_banach_point_open hconv hΩ hq_not_mem
  let v₀ : Cn n := realLinearToVec L_sep
  have hv₀_re : ∀ x : Cn n, (⟪v₀, x⟫_ℂ).re = L_sep x := re_inner_realLinearToVec L_sep
  have hv₀_ne : v₀ ≠ 0 := by
    intro h0
    have hlt : L_sep q < L_sep w := hL_sep w hw
    have hsub : 0 < L_sep (w - q) := by rw [map_sub]; linarith
    rw [← hv₀_re, h0, inner_zero_left, Complex.zero_re] at hsub
    linarith
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
  let e' : Cn n := ((‖v₀‖⁻¹ : ℝ) : ℂ) • v₀
  have he'_norm : ‖e'‖ = 1 := by
    dsimp only [e']
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_pos.le),
      inv_mul_cancel₀ hv₀_pos.ne']
  have he'_re : ∀ x : Cn n, (⟪e', x⟫_ℂ).re = ‖v₀‖⁻¹ * L_sep x := by
    intro x
    dsimp only [e']
    rw [inner_smul_left, Complex.mul_re, Complex.conj_ofReal,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hv₀_re]
  have hre_pos : ∀ u ∈ Ω, 0 < (⟪e', u - q⟫_ℂ).re := by
    intro u hu
    rw [he'_re, map_sub]
    exact mul_pos (inv_pos.mpr hv₀_pos) (sub_pos.mpr (hL_sep u hu))
  have hbdist_le_re : ∀ x ∈ Ω, bdist Ω x ≤ (⟪e', x - q⟫_ℂ).re := by
    intro x hx
    by_contra hlt
    push Not at hlt
    have hx_pos : 0 < (⟪e', x - q⟫_ℂ).re := hre_pos x hx
    let t : ℝ := ((⟪e', x - q⟫_ℂ).re + bdist Ω x) / 2
    have ht_pos : 0 < t := by dsimp [t]; linarith
    have ht_lt : t < bdist Ω x := by dsimp [t]; linarith
    have hball_mem : x - (t : ℂ) • e' ∈ Metric.ball x (bdist Ω x) := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Complex.norm_real, Real.norm_of_nonneg ht_pos.le, he'_norm, mul_one]
      exact ht_lt
    have hu_mem : x - (t : ℂ) • e' ∈ Ω := ball_bdist_subset_of_isOpen hΩ hx hball_mem
    have hu_pos : 0 < (⟪e', (x - (t : ℂ) • e') - q⟫_ℂ).re := hre_pos _ hu_mem
    have hu_eq : (⟪e', (x - (t : ℂ) • e') - q⟫_ℂ).re = (⟪e', x - q⟫_ℂ).re - t := by
      have hsub : (x - (t : ℂ) • e') - q = x + ((-t : ℝ) : ℂ) • e' - q := by
        rw [Complex.ofReal_neg, neg_smul]; abel
      rw [hsub, inner_re_add_real_smul_unit he'_norm]
      ring
    rw [hu_eq] at hu_pos
    dsimp [t] at hu_pos
    linarith
  have hw_re_eq : (⟪e', w - q⟫_ℂ).re = bdist Ω w := by
    apply le_antisymm
    · calc (⟪e', w - q⟫_ℂ).re
          ≤ |(⟪e', w - q⟫_ℂ).re| := le_abs_self _
        _ ≤ ‖⟪e', w - q⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖e'‖ * ‖w - q‖ := norm_inner_le_norm e' (w - q)
        _ = bdist Ω w := by rw [he'_norm, one_mul, ← dist_eq_norm, hbw_eq]
    · exact hbdist_le_re w hw
  -- Integrate `cayley_re_div_le_kobayashiRoyden` from `w` to `z`.
  have hseg_mem : ∀ t ∈ Icc (0 : ℝ) 1, w + t • (z - w) ∈ Ω := by
    intro t ht
    have heq : w + t • (z - w) = (1 - t) • w + t • z := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    exact hconv hw hz (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hσ₀ : IsAdmissibleCurve Ω w z (segmentCurve w z) :=
    isAdmissibleCurve_segmentCurve hseg_mem
  have hσ₀_fin : gaugeLength (kobayashiRoyden Ω) (segmentCurve w z) ≠ ⊤ := by
    rcases hσ₀ with ⟨⟨K₀, hlip₀⟩, _, _, hmem₀⟩
    obtain ⟨t₀, ht₀, hmin₀⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
      (((continuous_bdist Ω).comp hlip₀.continuous).continuousOn)
    set δ₀ := bdist Ω (segmentCurve w z t₀)
    have hδ₀_pos : 0 < δ₀ := bdist_pos_of_isBounded hn hΩ hb (hmem₀ t₀ ht₀)
    have hle : gaugeLength (kobayashiRoyden Ω) (segmentCurve w z) ≤
        ENNReal.ofReal ((K₀ : ℝ) / δ₀) := by
      unfold gaugeLength
      have hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
          ENNReal.ofReal (kobayashiRoyden Ω (segmentCurve w z t) (deriv (segmentCurve w z) t)) ≤
            ENNReal.ofReal ((K₀ : ℝ) / δ₀) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal ?_
        have hbd_ge : δ₀ ≤ bdist Ω (segmentCurve w z t) := hmin₀ ht
        have hbd_pos : 0 < bdist Ω (segmentCurve w z t) := hδ₀_pos.trans_le hbd_ge
        calc kobayashiRoyden Ω (segmentCurve w z t) (deriv (segmentCurve w z) t)
            ≤ ‖deriv (segmentCurve w z) t‖ / bdist Ω (segmentCurve w z t) :=
              kobayashiRoyden_le_div_of_ball_subset hbd_pos
                (ball_bdist_subset_of_isOpen hΩ (hmem₀ t ht)) _
          _ ≤ ‖deriv (segmentCurve w z) t‖ / δ₀ :=
              div_le_div_of_nonneg_left (norm_nonneg _) hδ₀_pos hbd_ge
          _ ≤ (K₀ : ℝ) / δ₀ :=
              div_le_div_of_nonneg_right (norm_deriv_le_of_lipschitzWith hlip₀ t) hδ₀_pos.le
      calc ∫⁻ t in Icc (0 : ℝ) 1,
              ENNReal.ofReal (kobayashiRoyden Ω (segmentCurve w z t) (deriv (segmentCurve w z) t))
          ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal ((K₀ : ℝ) / δ₀) := lintegral_mono_ae hae
        _ = ENNReal.ofReal ((K₀ : ℝ) / δ₀) := by simp [Real.volume_Icc]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  let L_re : Cn n →L[ℝ] ℝ := Complex.reCLM.comp ((innerSL ℂ e').restrictScalars ℝ)
  have hL_re_apply : ∀ x : Cn n, L_re x = (⟪e', x⟫_ℂ).re := fun _ => rfl
  have hk_wz_ge :
      (1 / 2 : ℝ) * Real.log ((⟪e', z - q⟫_ℂ).re / (⟪e', w - q⟫_ℂ).re) ≤ kobayashiDist Ω w z := by
    refine le_integratedDist_of_forall ⟨segmentCurve w z, hσ₀, hσ₀_fin⟩ fun σ hσ => ?_
    rcases hσ with ⟨⟨K, hσ_lip⟩, hσ0, hσ1, hσ_mem⟩
    let σ₁ : ℝ → Cn n := fun t => σ (clampUnit t)
    have hσ₁_mem : ∀ t : ℝ, σ₁ t ∈ Ω := fun t => hσ_mem (clampUnit t) (clampUnit_mem_Icc t)
    have hσ₁_lip : LipschitzWith K σ₁ := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      calc dist (σ₁ x) (σ₁ y)
          ≤ (K : ℝ) * dist (clampUnit x) (clampUnit y) := hσ_lip.dist_le_mul _ _
        _ ≤ (K : ℝ) * (1 * dist x y) :=
            mul_le_mul_of_nonneg_left (lipschitzWith_clampUnit.dist_le_mul x y)
              (NNReal.coe_nonneg K)
        _ = (K : ℝ) * dist x y := by ring
    let r : ℝ → ℝ := fun t => L_re (σ₁ t) - L_re q
    have hr_eq : ∀ t : ℝ, r t = (⟪e', σ₁ t - q⟫_ℂ).re := by
      intro t
      dsimp [r]
      rw [← map_sub, hL_re_apply]
    have hr_cont : Continuous r :=
      (L_re.continuous.comp hσ₁_lip.continuous).sub continuous_const
    obtain ⟨t₁, _, ht₁_min⟩ :=
      isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩ hr_cont.continuousOn
    let m₀ : ℝ := r t₁
    have hm₀_pos : 0 < m₀ := by
      dsimp [m₀]
      rw [hr_eq]
      exact hre_pos _ (hσ₁_mem t₁)
    have hr_ge : ∀ t : ℝ, m₀ ≤ r t := by
      intro t
      have hclamp_idem : clampUnit (clampUnit t) = clampUnit t :=
        clampUnit_eq_self (clampUnit_mem_Icc t)
      have hrt : r t = r (clampUnit t) := by simp [r, σ₁, hclamp_idem]
      rw [hrt]
      exact ht₁_min (clampUnit_mem_Icc t)
    have hr_pos : ∀ t : ℝ, 0 < r t := fun t => hm₀_pos.trans_le (hr_ge t)
    have hr_lip : LipschitzWith K r := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      rw [Real.dist_eq]
      have hdiff : r x - r y = (⟪e', σ₁ x - σ₁ y⟫_ℂ).re := by
        dsimp [r]
        rw [sub_sub_sub_cancel_right, ← map_sub, hL_re_apply]
      calc |r x - r y|
          = |(⟪e', σ₁ x - σ₁ y⟫_ℂ).re| := by rw [hdiff]
        _ ≤ ‖⟪e', σ₁ x - σ₁ y⟫_ℂ‖ := Complex.abs_re_le_norm _
        _ ≤ ‖e'‖ * ‖σ₁ x - σ₁ y‖ := norm_inner_le_norm e' _
        _ = dist (σ₁ x) (σ₁ y) := by rw [he'_norm, one_mul, dist_eq_norm]
        _ ≤ (K : ℝ) * dist x y := hσ₁_lip.dist_le_mul x y
    let φ_log : ℝ → ℝ := fun t => (1 / 2 : ℝ) * Real.log (r t)
    let L_φ : ℝ≥0 := ⟨(K : ℝ) / (2 * m₀), div_nonneg (NNReal.coe_nonneg K) (by positivity)⟩
    have hL_φ_coe : (L_φ : ℝ) = (K : ℝ) / (2 * m₀) := rfl
    have hφ_lip : LipschitzWith L_φ φ_log := by
      refine LipschitzWith.of_dist_le_mul fun x y => ?_
      wlog hle : r x ≤ r y generalizing x y
      · rw [dist_comm, dist_comm x y]
        exact this y x (le_of_not_ge hle)
      have hrx : 0 < r x := hr_pos x
      have hry : 0 < r y := hr_pos y
      have hdiv_ge : 1 ≤ r y / r x := by
        rw [le_div_iff₀ hrx, one_mul]
        exact hle
      have hsub_eq : φ_log y - φ_log x = (1 / 2 : ℝ) * Real.log (r y / r x) := by
        dsimp [φ_log]
        rw [Real.log_div hry.ne' hrx.ne']
        ring
      have hsub_nn : 0 ≤ φ_log y - φ_log x := by
        rw [hsub_eq]
        exact mul_nonneg (by norm_num) (Real.log_nonneg hdiv_ge)
      rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg hsub_nn, hsub_eq]
      have hlog_step : Real.log (r y / r x) ≤ (K : ℝ) * dist x y / m₀ := by
        calc Real.log (r y / r x)
            ≤ r y / r x - 1 := Real.log_le_sub_one_of_pos (div_pos hry hrx)
          _ = (r y - r x) / r x := by field_simp [hrx.ne']
          _ ≤ (r y - r x) / m₀ := div_le_div_of_nonneg_left (sub_nonneg.mpr hle) hm₀_pos (hr_ge x)
          _ ≤ |r x - r y| / m₀ := div_le_div_of_nonneg_right
              (by rw [abs_sub_comm]; exact le_abs_self _) hm₀_pos.le
          _ ≤ ((K : ℝ) * dist x y) / m₀ :=
              div_le_div_of_nonneg_right (by simpa [Real.dist_eq] using hr_lip.dist_le_mul x y)
                hm₀_pos.le
      calc (1 / 2 : ℝ) * Real.log (r y / r x)
          ≤ (1 / 2 : ℝ) * ((K : ℝ) * dist x y / m₀) :=
            mul_le_mul_of_nonneg_left hlog_step (by norm_num)
        _ = (L_φ : ℝ) * dist x y := by rw [hL_φ_coe]; ring
    have hφ_ends :
        (1 / 2 : ℝ) * Real.log ((⟪e', z - q⟫_ℂ).re / (⟪e', w - q⟫_ℂ).re) = φ_log 1 - φ_log 0 := by
      have hφ0 : φ_log 0 = (1 / 2 : ℝ) * Real.log ((⟪e', w - q⟫_ℂ).re) := by
        simp [φ_log, hr_eq, σ₁, clampUnit, hσ0]
      have hφ1 : φ_log 1 = (1 / 2 : ℝ) * Real.log ((⟪e', z - q⟫_ℂ).re) := by
        simp [φ_log, hr_eq, σ₁, clampUnit, hσ1]
      rw [hφ0, hφ1, Real.log_div (hre_pos z hz).ne' (hre_pos w hw).ne']
      ring
    have h_ae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ENNReal.ofReal |deriv φ_log t| ≤
          ENNReal.ofReal (kobayashiRoyden Ω (σ t) (deriv σ t)) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [ae_ne volume (0 : ℝ), ae_ne volume (1 : ℝ),
        lipschitz_cnn_ae_differentiableAt hσ_lip] with t ht0 ht1 hσ_diff ht_icc
      have ht_ioo : t ∈ Ioo (0 : ℝ) 1 :=
        ⟨lt_of_le_of_ne ht_icc.1 ht0.symm, lt_of_le_of_ne ht_icc.2 ht1⟩
      have hσ₁_nhds : σ₁ =ᶠ[𝓝 t] σ := by
        filter_upwards [isOpen_Ioo.mem_nhds ht_ioo] with s hs
        exact congrArg σ (clampUnit_eq_self ⟨hs.1.le, hs.2.le⟩)
      have hσ₁_deriv : HasDerivAt σ₁ (deriv σ t) t :=
        hσ_diff.hasDerivAt.congr_of_eventuallyEq hσ₁_nhds
      have hr_deriv : HasDerivAt r (L_re (deriv σ t)) t :=
        (L_re.hasFDerivAt.comp_hasDerivAt t hσ₁_deriv).sub_const (L_re q)
      have hφ_deriv : HasDerivAt φ_log ((1 / 2 : ℝ) * (L_re (deriv σ t) / r t)) t :=
        (hr_deriv.log (hr_pos t).ne').const_mul (1 / 2 : ℝ)
      have hrt_eq : r t = (⟪e', σ t - q⟫_ℂ).re := by
        rw [hr_eq]
        simp [σ₁, clampUnit_eq_self ht_icc]
      have h_abs : |deriv φ_log t| = |(⟪e', deriv σ t⟫_ℂ).re| / (2 * (⟪e', σ t - q⟫_ℂ).re) := by
        rw [hφ_deriv.deriv, hL_re_apply, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_div, abs_of_pos (hr_pos t), hrt_eq]
        ring
      refine ENNReal.ofReal_le_ofReal ?_
      rw [h_abs]
      exact cayley_re_div_le_kobayashiRoyden hΩ hre_pos (hσ_mem t ht_icc) (deriv σ t)
    rw [hφ_ends]
    exact (ofReal_sub_le_lintegral_abs_deriv_Icc hφ_lip zero_le_one).trans (lintegral_mono_ae h_ae)
  have hrat_ge_one : 1 ≤ bdist Ω z / bdist Ω w := (le_div_iff₀ hbw_pos).mpr (by linarith)
  have hrat_le : bdist Ω z / bdist Ω w ≤ (⟪e', z - q⟫_ℂ).re / (⟪e', w - q⟫_ℂ).re := by
    rw [hw_re_eq]
    exact div_le_div_of_nonneg_right (hbdist_le_re z hz) hbw_pos.le
  have hlog_le : Real.log (bdist Ω z / bdist Ω w) ≤
      Real.log ((⟪e', z - q⟫_ℂ).re / (⟪e', w - q⟫_ℂ).re) :=
    Real.log_le_log (div_pos hbz_pos hbw_pos) hrat_le
  rw [abs_of_nonneg (Real.log_nonneg hrat_ge_one), hm_kob.symm hz hw]
  exact (mul_le_mul_of_nonneg_left hlog_le (by norm_num)).trans hk_wz_ge

/-- Radial `1 / 2` lower bound on `kobayashiDist Ω o w` in terms of `log (R / bdist Ω w)` on a
bounded convex domain `Ω`. -/
private lemma radial_kobayashiDist_lower_convex {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    {o : Cn n} (ho : o ∈ Ω) {R : ℝ} (hR_pos : 0 < R) :
    ∃ b₁ : ℝ, 0 ≤ b₁ ∧
      ∀ w ∈ Ω, (1 / 2 : ℝ) * Real.log (R / bdist Ω w) - b₁ ≤ kobayashiDist Ω o w := by
  have hΩ : IsOpen Ω := hD.isOpen
  have hbo_pos : 0 < bdist Ω o := bdist_pos_of_isBounded hn hΩ hb ho
  let b₁ : ℝ := max 0 ((1 / 2 : ℝ) * Real.log (R / bdist Ω o))
  refine ⟨b₁, le_max_left _ _, fun w hw => ?_⟩
  have hbw_pos : 0 < bdist Ω w := bdist_pos_of_isBounded hn hΩ hb hw
  have hmercer := half_abs_log_bdist_le_kobayashiDist hn hD hb hconv ho hw
  have hlog_le : Real.log (bdist Ω o / bdist Ω w) ≤ |Real.log (bdist Ω o / bdist Ω w)| :=
    le_abs_self _
  have hk_lo : (1 / 2 : ℝ) * Real.log (bdist Ω o / bdist Ω w) ≤ kobayashiDist Ω o w :=
    (mul_le_mul_of_nonneg_left hlog_le (by norm_num)).trans hmercer
  have hlog_split :
      Real.log (R / bdist Ω w) - Real.log (R / bdist Ω o) = Real.log (bdist Ω o / bdist Ω w) := by
    rw [Real.log_div hR_pos.ne' hbw_pos.ne', Real.log_div hR_pos.ne' hbo_pos.ne',
      Real.log_div hbo_pos.ne' hbw_pos.ne']
    ring
  have hb₁_ge : (1 / 2 : ℝ) * Real.log (R / bdist Ω o) ≤ b₁ := le_max_right _ _
  linarith

/-! ### 3. Sharpened `1 / 2` interior Gromov-product lower bound and sequential boundary helpers -/

/-- Horizontal bridge bound `(6.15)` at common height `h` in a nested Lipschitz boundary chart. -/
private lemma chart_bridge_kobayashiDist_le {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {c e p_x p_y : Cn n} {r_small r_big h₀ h : ℝ} {L_lip : ℝ≥0} {φ : Cn n → ℝ}
    (he : ‖e‖ = 1) (hLip : LipschitzWith L_lip φ)
    (hinv : ∀ (z : Cn n) (t : ℝ), φ (z + (t : ℂ) • e) = φ z)
    (hchart : ∀ z ∈ Metric.ball c r_big, z ∈ Ω ↔ φ z < (⟪e, z - c⟫_ℂ).re)
    (hr_nest : r_small + 2 * h₀ ≤ r_big)
    (hpx_ball : p_x ∈ Metric.ball c r_small)
    (hpy_ball : p_y ∈ Metric.ball c r_small)
    (hpx_eq : (⟪e, p_x - c⟫_ℂ).re = φ p_x)
    (hpy_eq : (⟪e, p_y - c⟫_ℂ).re = φ p_y)
    (hh_pos : 0 < h) (hh_le : h ≤ h₀ / 2)
    (hlip_step : (L_lip : ℝ) * ‖p_x - p_y‖ ≤ h / 2) :
    kobayashiDist Ω (p_x + (h : ℂ) • e) (p_y + (h : ℂ) • e) ≤
      ‖p_x - p_y‖ / ((1 / (2 * (1 + (L_lip : ℝ)))) * h) := by
  let u : Cn n := p_x + (h : ℂ) • e
  let v : Cn n := p_y + (h : ℂ) • e
  let c₂ : ℝ := 1 / (2 * (1 + (L_lip : ℝ)))
  have hL_nn : 0 ≤ (L_lip : ℝ) := NNReal.coe_nonneg L_lip
  have hc₂_pos : 0 < c₂ := div_pos one_pos (by linarith)
  have hc₂_mul : c₂ * (2 * (1 + (L_lip : ℝ))) = 1 := one_div_mul_cancel (by linarith)
  have hc₂_le_one : c₂ ≤ 1 := by
    dsimp [c₂]
    rw [div_le_one (by linarith)]
    linarith
  have hvu : v - u = p_y - p_x := by
    dsimp [u, v]
    abel
  have hseg_bd : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      u + θ • (v - u) ∈ Ω ∧ c₂ * h ≤ bdist Ω (u + θ • (v - u)) := by
    intro θ hθ
    let p_θ : Cn n := (1 - θ) • p_x + θ • p_y
    let w_θ : Cn n := u + θ • (v - u)
    have hwθ_eq : w_θ = p_θ + (h : ℂ) • e := by
      change u + θ • (v - u) = p_θ + (h : ℂ) • e
      rw [hvu]
      dsimp [p_θ, u]
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have hpθ_ball : p_θ ∈ Metric.ball c r_small :=
      convex_ball c r_small hpx_ball hpy_ball (sub_nonneg.mpr hθ.2) hθ.1 (by ring)
    have hpθ_c : dist p_θ c < r_small := Metric.mem_ball.mp hpθ_ball
    have hwθ_pθ : dist w_θ p_θ = h := by
      rw [hwθ_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hh_pos.le, he, mul_one]
    have hwθ_c : dist w_θ c < r_small + h₀ / 2 := by
      have htri := dist_triangle w_θ p_θ c
      linarith
    have hwθ_ball : w_θ ∈ Metric.ball c r_big := Metric.mem_ball.mpr (by linarith)
    have hpθ_sub_c : p_θ - c = (1 - θ) • (p_x - c) + θ • (p_y - c) := by
      dsimp [p_θ]
      simp only [smul_sub, sub_smul, one_smul]
      abel
    have hpθ_re : (⟪e, p_θ - c⟫_ℂ).re = (1 - θ) * φ p_x + θ * φ p_y := by
      rw [hpθ_sub_c, inner_add_right, Complex.add_re,
        inner_re_real_smul_right, inner_re_real_smul_right, hpx_eq, hpy_eq]
    have hpθ_px : dist p_θ p_x ≤ ‖p_x - p_y‖ := by
      have h1 : p_θ - p_x = θ • (p_y - p_x) := by
        dsimp [p_θ]
        simp only [smul_sub, sub_smul, one_smul]
        abel
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg hθ.1, norm_sub_rev]
      exact mul_le_of_le_one_left (norm_nonneg _) hθ.2
    have hpθ_py : dist p_θ p_y ≤ ‖p_x - p_y‖ := by
      have h1 : p_θ - p_y = (1 - θ) • (p_x - p_y) := by
        dsimp [p_θ]
        simp only [smul_sub, sub_smul, one_smul]
        abel
      rw [dist_eq_norm, h1, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr hθ.2)]
      exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self 1 hθ.1)
    have hφ_px : φ p_θ - φ p_x ≤ (L_lip : ℝ) * ‖p_x - p_y‖ := by
      calc φ p_θ - φ p_x
          ≤ |φ p_θ - φ p_x| := le_abs_self _
        _ = dist (φ p_θ) (φ p_x) := (Real.dist_eq _ _).symm
        _ ≤ (L_lip : ℝ) * dist p_θ p_x := hLip.dist_le_mul p_θ p_x
        _ ≤ (L_lip : ℝ) * ‖p_x - p_y‖ := mul_le_mul_of_nonneg_left hpθ_px hL_nn
    have hφ_py : φ p_θ - φ p_y ≤ (L_lip : ℝ) * ‖p_x - p_y‖ := by
      calc φ p_θ - φ p_y
          ≤ |φ p_θ - φ p_y| := le_abs_self _
        _ = dist (φ p_θ) (φ p_y) := (Real.dist_eq _ _).symm
        _ ≤ (L_lip : ℝ) * dist p_θ p_y := hLip.dist_le_mul p_θ p_y
        _ ≤ (L_lip : ℝ) * ‖p_x - p_y‖ := mul_le_mul_of_nonneg_left hpθ_py hL_nn
    have hφ_conv : φ p_θ - ((1 - θ) * φ p_x + θ * φ p_y) ≤ h / 2 := by
      have hid : φ p_θ - ((1 - θ) * φ p_x + θ * φ p_y) =
          (1 - θ) * (φ p_θ - φ p_x) + θ * (φ p_θ - φ p_y) := by ring
      have hle1 : (1 - θ) * (φ p_θ - φ p_x) ≤ (1 - θ) * ((L_lip : ℝ) * ‖p_x - p_y‖) :=
        mul_le_mul_of_nonneg_left hφ_px (sub_nonneg.mpr hθ.2)
      have hle2 : θ * (φ p_θ - φ p_y) ≤ θ * ((L_lip : ℝ) * ‖p_x - p_y‖) :=
        mul_le_mul_of_nonneg_left hφ_py hθ.1
      linarith
    have hwθ_height : h / 2 ≤ (⟪e, w_θ - c⟫_ℂ).re - φ w_θ := by
      rw [hwθ_eq, hinv p_θ h, inner_re_add_real_smul_unit he p_θ c h, hpθ_re]
      linarith
    have hwθ_mem : w_θ ∈ Ω := (hchart w_θ hwθ_ball).mpr (by linarith)
    refine ⟨hwθ_mem, ?_⟩
    have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded hn ⟨w_θ, hwθ_mem⟩ hb
    change c₂ * h ≤ Metric.infDist w_θ (frontier Ω)
    rw [Metric.le_infDist hfr_ne]
    intro q hq_fr
    by_cases hq_ball : q ∈ Metric.ball c r_big
    · have hq_not_mem : q ∉ Ω := fun hqΩ => hq_fr.2 (by rwa [hΩ.interior_eq])
      have hq_le : (⟪e, q - c⟫_ℂ).re ≤ φ q := not_lt.mp (mt (hchart q hq_ball).mpr hq_not_mem)
      have hdecomp : (⟪e, w_θ - c⟫_ℂ).re - φ w_θ ≤ (⟪e, w_θ - q⟫_ℂ).re + (φ q - φ w_θ) := by
        have hsub : w_θ - c = (w_θ - q) + (q - c) := by abel
        rw [hsub, inner_add_right, Complex.add_re]
        linarith
      have h1 : (⟪e, w_θ - q⟫_ℂ).re ≤ dist w_θ q := by
        calc (⟪e, w_θ - q⟫_ℂ).re
            ≤ |(⟪e, w_θ - q⟫_ℂ).re| := le_abs_self _
          _ ≤ ‖⟪e, w_θ - q⟫_ℂ‖ := Complex.abs_re_le_norm _
          _ ≤ ‖e‖ * ‖w_θ - q‖ := norm_inner_le_norm e (w_θ - q)
          _ = dist w_θ q := by rw [he, one_mul, dist_eq_norm]
      have h2 : φ q - φ w_θ ≤ (L_lip : ℝ) * dist w_θ q := by
        calc φ q - φ w_θ
            ≤ |φ q - φ w_θ| := le_abs_self _
          _ = dist (φ q) (φ w_θ) := (Real.dist_eq _ _).symm
          _ ≤ (L_lip : ℝ) * dist q w_θ := hLip.dist_le_mul q w_θ
          _ = (L_lip : ℝ) * dist w_θ q := by rw [dist_comm]
      have h3 : h ≤ 2 * (1 + (L_lip : ℝ)) * dist w_θ q := by linarith
      calc c₂ * h
          ≤ c₂ * (2 * (1 + (L_lip : ℝ)) * dist w_θ q) := mul_le_mul_of_nonneg_left h3 hc₂_pos.le
        _ = (c₂ * (2 * (1 + (L_lip : ℝ)))) * dist w_θ q := by ring
        _ = dist w_θ q := by rw [hc₂_mul, one_mul]
    · have hq_dist : r_big ≤ dist q c := not_lt.mp (mt Metric.mem_ball.mpr hq_ball)
      have htri := dist_triangle_left q c w_θ
      have hh_le_dist : h ≤ dist w_θ q := by linarith
      calc c₂ * h
          ≤ 1 * h := mul_le_mul_of_nonneg_right hc₂_le_one hh_pos.le
        _ ≤ dist w_θ q := by linarith
  unfold kobayashiDist
  refine integratedDist_le_of_segment (fun θ hθ => (hseg_bd θ hθ).1)
    (div_nonneg (norm_nonneg _) (mul_pos hc₂_pos hh_pos).le) fun θ hθ => ?_
  obtain ⟨hwθ_mem, hwθ_bd⟩ := hseg_bd θ ⟨hθ.1.le, hθ.2.le⟩
  have hbd_pos : 0 < bdist Ω (u + θ • (v - u)) := (mul_pos hc₂_pos hh_pos).trans_le hwθ_bd
  calc kobayashiRoyden Ω (u + θ • (v - u)) (v - u)
      ≤ ‖v - u‖ / bdist Ω (u + θ • (v - u)) :=
        kobayashiRoyden_le_div_of_ball_subset hbd_pos
          (ball_bdist_subset_of_isOpen hΩ hwθ_mem) (v - u)
    _ ≤ ‖v - u‖ / (c₂ * h) :=
        div_le_div_of_nonneg_left (norm_nonneg _) (mul_pos hc₂_pos hh_pos) hwθ_bd
    _ = ‖p_x - p_y‖ / (c₂ * h) := by rw [hvu, norm_sub_rev]

/-- Sharpened `1 / 2` version of Lemma 6.7 for bounded convex domains. -/
private lemma cor_6_11_lower {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    {o : Cn n} (ho : o ∈ Ω) {R : ℝ} (hR : max 1 (3 * Metric.diam Ω) < R) :
    ∃ C₆ : ℝ, 0 ≤ C₆ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        (1 / 2 : ℝ) * Real.log (R / boundarySep Ω x y) - C₆ ≤
          gromovProductAt (kobayashiDist Ω) o x y := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hR.le)
  have hc : IsCConvex Ω := hD.isCConvex_of_convex hconv
  have hL : HasLipschitzBoundary Ω := hasLipschitzBoundary_of_convex hn hD hb hconv
  have hΩ : IsOpen Ω := hD.isOpen
  have hm_kob : IsMetricOn (kobayashiDist Ω) Ω := hG.isMetricOn
  have hgeo_kob : IsGeodesicFor (kobayashiDist Ω) Ω := hG.isGeodesicFor
  obtain ⟨b₁, hb₁_nn, hrad⟩ := radial_kobayashiDist_lower_convex hn hD hb hconv ho hR_pos
  obtain ⟨N, c, V, φ, P, r_small, r_big, h₀, c_h, C₁, s₀, L_lip, K_comp,
      _, _, hh₀, hr_nest, hch_pos, hch_le, hC₁_ge, hs₀_pos,
      hK_comp, hK_sub, _, hcharts, hpair⟩ :=
    lem_6_4 hn Ω hD hb hL
  obtain ⟨K₀, hK₀_nn, hfellow⟩ :=
    lem_6_5_fellow hn Ω hb hc hG o ho h₀ c_h hh₀ hch_pos hch_le K_comp hK_comp hK_sub
  have hL_nn : 0 ≤ (L_lip : ℝ) := NNReal.coe_nonneg L_lip
  have hC₁_nn : 0 ≤ C₁ := by linarith
  let D_lift : ℝ := max c_h⁻¹ (2 * (L_lip : ℝ) * C₁ + 1)
  have hD_ge_one : 1 ≤ D_lift := by
    have h1 : 1 ≤ 2 * (L_lip : ℝ) * C₁ + 1 := by nlinarith
    exact h1.trans (le_max_right _ _)
  have hD_pos : 0 < D_lift := zero_lt_one.trans_le hD_ge_one
  let s_thresh : ℝ := min s₀ (h₀ / (2 * D_lift))
  have hs_thresh_pos : 0 < s_thresh := lt_min hs₀_pos (div_pos hh₀ (by positivity))
  let c₂ : ℝ := 1 / (2 * (1 + (L_lip : ℝ)))
  have hc₂_pos : 0 < c₂ := div_pos one_pos (by linarith)
  let J : ℝ := C₁ / (c₂ * D_lift)
  have hJ_nn : 0 ≤ J := div_nonneg hC₁_nn (mul_pos hc₂_pos hD_pos).le
  let C_small : ℝ := (1 / 2 : ℝ) * Real.log D_lift + b₁ + 2 * K₀ + J / 2
  have hC_small_nn : 0 ≤ C_small := by
    have hlogD : 0 ≤ Real.log D_lift := Real.log_nonneg hD_ge_one
    dsimp [C_small]
    linarith
  let C_large : ℝ := max 0 ((1 / 2 : ℝ) * Real.log (R / s_thresh))
  let C₆ : ℝ := max C_small C_large
  refine ⟨C₆, hC_small_nn.trans (le_max_left _ _), fun x hx y hy => ?_⟩
  set s := boundarySep Ω x y
  by_cases hs_lt : s < s_thresh
  · have hbx_pos : 0 < bdist Ω x := bdist_pos_of_isBounded hn hΩ hb hx
    have hby_pos : 0 < bdist Ω y := bdist_pos_of_isBounded hn hΩ hb hy
    have hbx_le_s : bdist Ω x ≤ s := by linarith [bdist_add_bdist_le_boundarySep Ω x y]
    have hby_le_s : bdist Ω y ≤ s := by linarith [bdist_add_bdist_le_boundarySep Ω x y]
    have hs_pos : 0 < s := hbx_pos.trans_le hbx_le_s
    have hs_lt_s₀ : s < s₀ := lt_of_lt_of_le hs_lt (min_le_left _ _)
    obtain ⟨i, p_x, p_y, t_x, t_y, hpx_P, hpy_P, htx_pos, htx_lt, hty_pos, hty_lt,
        hx_eq, hy_eq, htx_le, hty_le, hpxy_norm⟩ :=
      hpair x hx y hy hs_lt_s₀
    obtain ⟨_, hVi_norm, hφi_lip, hφi_inv, hφi_chart, hPi_sub, hPi_eq, hPi_K, hPi_lift⟩ :=
      hcharts i
    let h : ℝ := D_lift * s
    have hh_pos : 0 < h := mul_pos hD_pos hs_pos
    have hh_le_half : h ≤ h₀ / 2 := by
      have hs_le_div : s ≤ h₀ / (2 * D_lift) := hs_lt.le.trans (min_le_right _ _)
      have hmul : s * (2 * D_lift) ≤ h₀ := (le_div_iff₀ (by positivity)).mp hs_le_div
      dsimp [h]
      linarith
    have hh_le_h₀ : h ≤ h₀ := by linarith
    have htx_le_h : t_x ≤ h := by
      calc t_x
          ≤ c_h⁻¹ * bdist Ω x := htx_le
        _ ≤ c_h⁻¹ * s := mul_le_mul_of_nonneg_left hbx_le_s (inv_pos.mpr hch_pos).le
        _ ≤ D_lift * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs_pos.le
    have hty_le_h : t_y ≤ h := by
      calc t_y
          ≤ c_h⁻¹ * bdist Ω y := hty_le
        _ ≤ c_h⁻¹ * s := mul_le_mul_of_nonneg_left hby_le_s (inv_pos.mpr hch_pos).le
        _ ≤ D_lift * s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs_pos.le
    have hlip_step : (L_lip : ℝ) * ‖p_x - p_y‖ ≤ h / 2 := by
      have h1 : (L_lip : ℝ) * ‖p_x - p_y‖ ≤ (L_lip : ℝ) * (C₁ * s) :=
        mul_le_mul_of_nonneg_left hpxy_norm hL_nn
      have h2 : 2 * (L_lip : ℝ) * C₁ ≤ D_lift := by
        have : 2 * (L_lip : ℝ) * C₁ ≤ 2 * (L_lip : ℝ) * C₁ + 1 := by linarith
        exact this.trans (le_max_right _ _)
      have h3 : (2 * (L_lip : ℝ) * C₁) * s ≤ D_lift * s :=
        mul_le_mul_of_nonneg_right h2 hs_pos.le
      dsimp [h]
      linarith
    let u : Cn n := p_x + (h : ℂ) • V i
    let v : Cn n := p_y + (h : ℂ) • V i
    obtain ⟨hu_mem, _, hu_bdist⟩ := hPi_lift p_x hpx_P h hh_pos hh_le_h₀
    obtain ⟨hv_mem, _, hv_bdist⟩ := hPi_lift p_y hpy_P h hh_pos hh_le_h₀
    have hduv_le_J : kobayashiDist Ω u v ≤ J := by
      have hbr := chart_bridge_kobayashiDist_le hn hΩ hb hVi_norm hφi_lip hφi_inv hφi_chart
        hr_nest (hPi_sub hpx_P).2 (hPi_sub hpy_P).2 (hPi_eq p_x hpx_P) (hPi_eq p_y hpy_P)
        hh_pos hh_le_half hlip_step
      calc kobayashiDist Ω u v
          ≤ ‖p_x - p_y‖ / (c₂ * h) := hbr
        _ ≤ (C₁ * s) / (c₂ * h) :=
            div_le_div_of_nonneg_right hpxy_norm (mul_pos hc₂_pos hh_pos).le
        _ = J := by
            dsimp [J, h]
            have hs_ne : s ≠ 0 := hs_pos.ne'
            have hc₂_ne : c₂ ≠ 0 := hc₂_pos.ne'
            have hD_ne : D_lift ≠ 0 := hD_pos.ne'
            field_simp [hs_ne, hc₂_ne, hD_ne]
    set d := kobayashiDist Ω
    obtain ⟨γ_x, hγ_x⟩ := hgeo_kob.2 o ho x hx
    obtain ⟨γ_y, hγ_y⟩ := hgeo_kob.2 o ho y hy
    have hγ_x' : IsGeodesicSegmentFor d Ω γ_x o (p_x + (t_x : ℂ) • V i) := hx_eq ▸ hγ_x
    have hγ_y' : IsGeodesicSegmentFor d Ω γ_y o (p_y + (t_y : ℂ) • V i) := hy_eq ▸ hγ_y
    obtain ⟨s_x, hs_x', hdu_u'⟩ := hfellow p_x (V i) hVi_norm (hPi_K p_x hpx_P)
      (hPi_lift p_x hpx_P) t_x htx_pos htx_lt.le h htx_le_h hh_le_h₀ γ_x hγ_x'
    obtain ⟨s_y, hs_y', hdv_v'⟩ := hfellow p_y (V i) hVi_norm (hPi_K p_y hpy_P)
      (hPi_lift p_y hpy_P) t_y hty_pos hty_lt.le h hty_le_h hh_le_h₀ γ_y hγ_y'
    have hs_x : s_x ∈ Set.Icc 0 (d o x) := by rwa [hx_eq]
    have hs_y : s_y ∈ Set.Icc 0 (d o y) := by rwa [hy_eq]
    let u' : Cn n := γ_x s_x
    let v' : Cn n := γ_y s_y
    have hu'_mem : u' ∈ Ω := hγ_x.2.2.1 s_x hs_x
    have hv'_mem : v' ∈ Ω := hγ_y.2.2.1 s_y hs_y
    have hdou'_add : d o u' + d u' x = d o x := by
      rw [hγ_x.dist_start hs_x, hγ_x.dist_end hs_x]
      ring
    have hdov'_add : d o v' + d v' y = d o y := by
      rw [hγ_y.dist_start hs_y, hγ_y.dist_end hs_y]
      ring
    have hdu'v' : d u' v' ≤ J + 2 * K₀ := by
      have h1 : d u' v' ≤ d u' u + d u v' := hm_kob.triangle hu'_mem hu_mem hv'_mem
      have h2 : d u v' ≤ d u v + d v v' := hm_kob.triangle hu_mem hv_mem hv'_mem
      have h3 : d u' u = d u u' := hm_kob.symm hu'_mem hu_mem
      linarith
    have hdxy : d x y ≤ d u' x + d u' v' + d v' y := by
      have h1 : d x y ≤ d x u' + d u' y := hm_kob.triangle hx hu'_mem hy
      have h2 : d u' y ≤ d u' v' + d v' y := hm_kob.triangle hu'_mem hv'_mem hy
      have h3 : d x u' = d u' x := hm_kob.symm hx hu'_mem
      linarith
    have hbu_pos : 0 < bdist Ω u := bdist_pos_of_isBounded hn hΩ hb hu_mem
    have hbv_pos : 0 < bdist Ω v := bdist_pos_of_isBounded hn hΩ hb hv_mem
    have hdou_lo : (1 / 2 : ℝ) * Real.log (R / h) - b₁ ≤ d o u := by
      have hlog : Real.log (R / h) ≤ Real.log (R / bdist Ω u) :=
        Real.log_le_log (div_pos hR_pos hh_pos)
          (div_le_div_of_nonneg_left hR_pos.le hbu_pos hu_bdist)
      linarith [hrad u hu_mem]
    have hdov_lo : (1 / 2 : ℝ) * Real.log (R / h) - b₁ ≤ d o v := by
      have hlog : Real.log (R / h) ≤ Real.log (R / bdist Ω v) :=
        Real.log_le_log (div_pos hR_pos hh_pos)
          (div_le_div_of_nonneg_left hR_pos.le hbv_pos hv_bdist)
      linarith [hrad v hv_mem]
    have hdou'_lo : (1 / 2 : ℝ) * Real.log (R / h) - b₁ - K₀ ≤ d o u' := by
      have htri : d o u ≤ d o u' + d u' u := hm_kob.triangle ho hu'_mem hu_mem
      have hsym : d u' u = d u u' := hm_kob.symm hu'_mem hu_mem
      linarith
    have hdov'_lo : (1 / 2 : ℝ) * Real.log (R / h) - b₁ - K₀ ≤ d o v' := by
      have htri : d o v ≤ d o v' + d v' v := hm_kob.triangle ho hv'_mem hv_mem
      have hsym : d v' v = d v v' := hm_kob.symm hv'_mem hv_mem
      linarith
    have hlog_Rh : Real.log (R / h) = Real.log (R / s) - Real.log D_lift := by
      have hdiv : R / h = (R / s) / D_lift := by
        dsimp [h]
        rw [div_div, mul_comm]
      rw [hdiv, Real.log_div (div_pos hR_pos hs_pos).ne' hD_pos.ne']
    rw [hlog_Rh] at hdou'_lo hdov'_lo
    have hC_le : C_small ≤ C₆ := le_max_left _ _
    dsimp [C_small] at hC_le
    change (1 / 2 : ℝ) * Real.log (R / s) - C₆ ≤ (d o x + d o y - d x y) / 2
    linarith
  · have hs_ge : s_thresh ≤ s := not_lt.mp hs_lt
    have hgp_nn : 0 ≤ gromovProductAt (kobayashiDist Ω) o x y :=
      gromovProductAt_nonneg hm_kob ho hx hy
    have hlog_le : Real.log (R / s) ≤ Real.log (R / s_thresh) :=
      Real.log_le_log (div_pos hR_pos (hs_thresh_pos.trans_le hs_ge))
        (div_le_div_of_nonneg_left hR_pos.le hs_thresh_pos hs_ge)
    have hC_le : (1 / 2 : ℝ) * Real.log (R / s_thresh) ≤ C₆ :=
      (le_max_right 0 _).trans (le_max_right C_small C_large)
    linarith

/-- Filter equivalence `(u_i | v_i)_o → +∞ ↔ boundarySep Ω (u_i) (v_i) → 0` from two-sided
interior Gromov-product bounds. -/
private lemma gromovProduct_tendsto_atTop_iff_boundarySep_tendsto_zero {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {o : Cn n} {R M_up C₀ : ℝ} (hR_pos : 0 < R) (hM_pos : 0 < M_up)
    (hgp : ∀ x ∈ Ω, ∀ y ∈ Ω,
      (1 / 2 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
        gromovProductAt (kobayashiDist Ω) o x y ∧
      gromovProductAt (kobayashiDist Ω) o x y ≤
        M_up * Real.log (R / boundarySep Ω x y) + C₀)
    {ι : Type*} {F : Filter ι} {u v : ι → Cn n}
    (hu : ∀ i : ι, u i ∈ Ω) (hv : ∀ i : ι, v i ∈ Ω) :
    Filter.Tendsto (fun i : ι => gromovProductAt (kobayashiDist Ω) o (u i) (v i))
        F Filter.atTop ↔
      Filter.Tendsto (fun i : ι => boundarySep Ω (u i) (v i)) F (𝓝 0) := by
  have hc_compl : Ωᶜ.Nonempty := compl_nonempty_of_isBounded hn hb
  have hs_pos : ∀ i : ι, 0 < boundarySep Ω (u i) (v i) :=
    fun i => boundarySep_pos_of_isOpen hΩ hc_compl (hu i) (v i)
  constructor
  · intro htop
    rw [Metric.tendsto_nhds]
    intro ε hε
    let M : ℝ := M_up * Real.log (R / ε) + C₀ + 1
    filter_upwards [Filter.tendsto_atTop.mp htop M] with i hi
    have hhi := (hgp (u i) (hu i) (v i) (hv i)).2
    have hlog_gt : M_up * Real.log (R / ε) < M_up * Real.log (R / boundarySep Ω (u i) (v i)) := by
      dsimp [M] at hi
      linarith
    have hlog_lt : Real.log (R / ε) < Real.log (R / boundarySep Ω (u i) (v i)) :=
      lt_of_mul_lt_mul_left hlog_gt hM_pos.le
    have hsi_lt : boundarySep Ω (u i) (v i) < ε := by
      by_contra hge
      push Not at hge
      have hle : Real.log (R / boundarySep Ω (u i) (v i)) ≤ Real.log (R / ε) :=
        Real.log_le_log (div_pos hR_pos (hs_pos i))
          (div_le_div_of_nonneg_left hR_pos.le hε hge)
      linarith
    rw [Real.dist_eq, sub_zero, abs_of_pos (hs_pos i)]
    exact hsi_lt
  · intro hzero
    rw [Filter.tendsto_atTop]
    intro M
    let X : ℝ := 2 * (max M 0 + C₀ + 1)
    let ε : ℝ := R * Real.exp (-X)
    have hε_pos : 0 < ε := mul_pos hR_pos (Real.exp_pos _)
    filter_upwards [hzero.eventually (Iio_mem_nhds hε_pos)] with i (hi : boundarySep Ω (u i) (v i) < ε)
    have hlo := (hgp (u i) (hu i) (v i) (hv i)).1
    have hdiv_eq : R / ε = Real.exp X := by
      dsimp [ε]
      rw [div_mul_eq_div_div, div_self hR_pos.ne', one_div, Real.exp_neg, inv_inv]
    have hlog_ge : X ≤ Real.log (R / boundarySep Ω (u i) (v i)) := by
      have hle : Real.log (R / ε) ≤ Real.log (R / boundarySep Ω (u i) (v i)) :=
        Real.log_le_log (div_pos hR_pos hε_pos)
          (div_le_div_of_nonneg_left hR_pos.le (hs_pos i) hi.le)
      rwa [hdiv_eq, Real.log_exp] at hle
    have hM_le : M ≤ max M 0 := le_max_left _ _
    dsimp [X] at hlog_ge
    linarith

/-- Sequential boundary characterization and asymptotic Gromov-product bounds derived from two-sided
interior Gromov-product bounds with lower coefficient `1 / 2` and upper coefficient `M_up > 0`. -/
private lemma boundary_seq_of_gromov_product {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Cn n)} (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω)
    {o : Cn n} (ho : o ∈ Ω) {R M_up C₀ : ℝ}
    (hR_pos : 0 < R) (hM_pos : 0 < M_up) (hC₀_nn : 0 ≤ C₀)
    (hgp : ∀ x ∈ Ω, ∀ y ∈ Ω,
      (1 / 2 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
        gromovProductAt (kobayashiDist Ω) o x y ∧
      gromovProductAt (kobayashiDist Ω) o x y ≤
        M_up * Real.log (R / boundarySep Ω x y) + C₀) :
    (∀ x : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) →
      (Filter.Tendsto
        (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (x jk.2))
        (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
        ∃ p ∈ frontier Ω, Filter.Tendsto x Filter.atTop (𝓝 p))) ∧
    (∀ p ∈ frontier Ω, ∀ x y : ℕ → Cn n,
      (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
      Filter.Tendsto x Filter.atTop (𝓝 p) →
        (Filter.Tendsto
          (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (y jk.2))
          (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
          Filter.Tendsto y Filter.atTop (𝓝 p))) ∧
    (∃ C₀' : ℝ, 0 ≤ C₀' ∧
      ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, p ≠ q →
        ∀ x y : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
          Filter.Tendsto x Filter.atTop (𝓝 p) → Filter.Tendsto y Filter.atTop (𝓝 q) →
          ∀ η : ℝ, 0 < η →
            ∀ᶠ j in Filter.atTop,
              (1 / 2 : ℝ) * Real.log (R / ‖p - q‖) - C₀' - η ≤
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
              gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                M_up * Real.log (R / ‖p - q‖) + C₀' + η) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  have hΩ : IsOpen Ω := hD.isOpen
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded hn ⟨o, ho⟩ hb
  have hdiag : Filter.Tendsto (fun j : ℕ => (j, j)) Filter.atTop (Filter.atTop ×ˢ Filter.atTop) :=
    Filter.tendsto_id.prodMk Filter.tendsto_id
  refine ⟨?_, ?_, ⟨C₀, hC₀_nn, ?_⟩⟩
  · -- Conjunct 1: Gromov sequences ↔ convergence to `frontier Ω`.
    intro x hx
    rw [gromovProduct_tendsto_atTop_iff_boundarySep_tendsto_zero hn hΩ hb hR_pos hM_pos hgp
      (fun jk : ℕ × ℕ => hx jk.1) (fun jk : ℕ × ℕ => hx jk.2)]
    constructor
    · intro hs_zero
      have hcauchy : CauchySeq x := by
        rw [Metric.cauchySeq_iff]
        intro ε hε
        have hev : ∀ᶠ jk : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop,
            boundarySep Ω (x jk.1) (x jk.2) < ε :=
          hs_zero.eventually (Iio_mem_nhds hε)
        rcases Filter.mem_prod_same_iff.mp hev with ⟨s_set, hs_atTop, hs_sub⟩
        rcases Filter.mem_atTop_sets.mp hs_atTop with ⟨N, hN⟩
        refine ⟨N, fun j hj k hk => ?_⟩
        have hjk : boundarySep Ω (x j) (x k) < ε := @hs_sub (j, k) ⟨hN j hj, hN k hk⟩
        rw [dist_eq_norm]
        exact (norm_sub_le_boundarySep Ω (x j) (x k)).trans_lt hjk
      obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
      have hs_diag : Filter.Tendsto (fun j : ℕ => boundarySep Ω (x j) (x j))
          Filter.atTop (𝓝 0) := by
        have h := hs_zero.comp hdiag
        dsimp only [Function.comp_def] at h
        exact h
      have hbd_zero : Filter.Tendsto (fun j : ℕ => bdist Ω (x j)) Filter.atTop (𝓝 0) := by
        refine squeeze_zero (fun j => bdist_nonneg Ω (x j))
          (fun j => by linarith [bdist_add_bdist_le_boundarySep Ω (x j) (x j),
            bdist_nonneg Ω (x j)]) hs_diag
      have hbd_p : Filter.Tendsto (fun j : ℕ => bdist Ω (x j)) Filter.atTop (𝓝 (bdist Ω p)) := by
        have h := (continuous_bdist Ω).continuousAt.tendsto.comp hp_lim
        dsimp only [Function.comp_def] at h
        exact h
      have hbp_eq : bdist Ω p = 0 := tendsto_nhds_unique hbd_p hbd_zero
      have hp_fr : p ∈ frontier Ω := (isClosed_frontier.mem_iff_infDist_zero hfr_ne).mpr hbp_eq
      exact ⟨p, hp_fr, hp_lim⟩
    · rintro ⟨p, hp_fr, hp_lim⟩
      have hbp : bdist Ω p = 0 := bdist_eq_zero_of_mem_frontier hp_fr
      have hx1 : Filter.Tendsto (fun jk : ℕ × ℕ => x jk.1)
          (Filter.atTop ×ˢ Filter.atTop) (𝓝 p) := hp_lim.comp Filter.tendsto_fst
      have hx2 : Filter.Tendsto (fun jk : ℕ × ℕ => x jk.2)
          (Filter.atTop ×ˢ Filter.atTop) (𝓝 p) := hp_lim.comp Filter.tendsto_snd
      have hnorm : Filter.Tendsto (fun jk : ℕ × ℕ => ‖x jk.1 - x jk.2‖)
          (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
        simpa using (hx1.sub hx2).norm
      have hb1 : Filter.Tendsto (fun jk : ℕ × ℕ => bdist Ω (x jk.1))
          (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
        have h := (continuous_bdist Ω).continuousAt.tendsto.comp hx1
        dsimp only [Function.comp_def] at h
        rwa [hbp] at h
      have hb2 : Filter.Tendsto (fun jk : ℕ × ℕ => bdist Ω (x jk.2))
          (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
        have h := (continuous_bdist Ω).continuousAt.tendsto.comp hx2
        dsimp only [Function.comp_def] at h
        rwa [hbp] at h
      have hsum := (hnorm.add hb1).add hb2
      simpa [boundarySep] using hsum
  · -- Conjunct 2: Equivalence against `x → p ∈ frontier Ω`.
    intro p hp_fr x y hx hy hx_lim
    rw [gromovProduct_tendsto_atTop_iff_boundarySep_tendsto_zero hn hΩ hb hR_pos hM_pos hgp
      (fun jk : ℕ × ℕ => hx jk.1) (fun jk : ℕ × ℕ => hy jk.2)]
    constructor
    · intro hs_zero
      have hs_diag : Filter.Tendsto (fun j : ℕ => boundarySep Ω (x j) (y j))
          Filter.atTop (𝓝 0) := by
        have h := hs_zero.comp hdiag
        dsimp only [Function.comp_def] at h
        exact h
      have hxy_zero : Filter.Tendsto (fun j : ℕ => ‖x j - y j‖) Filter.atTop (𝓝 0) :=
        squeeze_zero (fun j => norm_nonneg _)
          (fun j => norm_sub_le_boundarySep Ω (x j) (y j)) hs_diag
      have hyx_zero : Filter.Tendsto (fun j : ℕ => y j - x j) Filter.atTop (𝓝 0) :=
        tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [norm_sub_rev] using hxy_zero)
      have hsum := hx_lim.add hyx_zero
      simpa using hsum
    · intro hy_lim
      have hbp : bdist Ω p = 0 := bdist_eq_zero_of_mem_frontier hp_fr
      have hx1 : Filter.Tendsto (fun jk : ℕ × ℕ => x jk.1)
          (Filter.atTop ×ˢ Filter.atTop) (𝓝 p) := hx_lim.comp Filter.tendsto_fst
      have hy2 : Filter.Tendsto (fun jk : ℕ × ℕ => y jk.2)
          (Filter.atTop ×ˢ Filter.atTop) (𝓝 p) := hy_lim.comp Filter.tendsto_snd
      have hnorm : Filter.Tendsto (fun jk : ℕ × ℕ => ‖x jk.1 - y jk.2‖)
          (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
        simpa using (hx1.sub hy2).norm
      have hb1 : Filter.Tendsto (fun jk : ℕ × ℕ => bdist Ω (x jk.1))
          (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
        have h := (continuous_bdist Ω).continuousAt.tendsto.comp hx1
        dsimp only [Function.comp_def] at h
        rwa [hbp] at h
      have hb2 : Filter.Tendsto (fun jk : ℕ × ℕ => bdist Ω (y jk.2))
          (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) := by
        have h := (continuous_bdist Ω).continuousAt.tendsto.comp hy2
        dsimp only [Function.comp_def] at h
        rwa [hbp] at h
      have hsum := (hnorm.add hb1).add hb2
      simpa [boundarySep] using hsum
  · -- Conjunct 3: Asymptotic two-sided bounds for distinct `p ≠ q ∈ frontier Ω`.
    intro p hp_fr q hq_fr hpq x y hx hy hx_lim hy_lim η hη
    have hpq_pos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    have hbp : bdist Ω p = 0 := bdist_eq_zero_of_mem_frontier hp_fr
    have hbq : bdist Ω q = 0 := bdist_eq_zero_of_mem_frontier hq_fr
    have hs_lim : Filter.Tendsto (fun j : ℕ => boundarySep Ω (x j) (y j))
        Filter.atTop (𝓝 ‖p - q‖) := by
      have hnorm : Filter.Tendsto (fun j : ℕ => ‖x j - y j‖) Filter.atTop (𝓝 ‖p - q‖) :=
        (hx_lim.sub hy_lim).norm
      have hb1 : Filter.Tendsto (fun j : ℕ => bdist Ω (x j)) Filter.atTop (𝓝 0) := by
        have h := (continuous_bdist Ω).continuousAt.tendsto.comp hx_lim
        dsimp only [Function.comp_def] at h
        rwa [hbp] at h
      have hb2 : Filter.Tendsto (fun j : ℕ => bdist Ω (y j)) Filter.atTop (𝓝 0) := by
        have h := (continuous_bdist Ω).continuousAt.tendsto.comp hy_lim
        dsimp only [Function.comp_def] at h
        rwa [hbq] at h
      simpa [boundarySep] using (hnorm.add hb1).add hb2
    have hlog_cont : ContinuousAt (fun t : ℝ => Real.log (R / t)) ‖p - q‖ :=
      (continuousAt_const.div continuousAt_id hpq_pos.ne').log (div_pos hR_pos hpq_pos).ne'
    have hlog_lim : Filter.Tendsto (fun j : ℕ => Real.log (R / boundarySep Ω (x j) (y j)))
        Filter.atTop (𝓝 (Real.log (R / ‖p - q‖))) := by
      have h := hlog_cont.tendsto.comp hs_lim
      dsimp only [Function.comp_def] at h
      exact h
    have hlo_lim : Filter.Tendsto
        (fun j : ℕ => (1 / 2 : ℝ) * Real.log (R / boundarySep Ω (x j) (y j)))
        Filter.atTop (𝓝 ((1 / 2 : ℝ) * Real.log (R / ‖p - q‖))) :=
      hlog_lim.const_mul (1 / 2 : ℝ)
    have hhi_lim : Filter.Tendsto
        (fun j : ℕ => M_up * Real.log (R / boundarySep Ω (x j) (y j)))
        Filter.atTop (𝓝 (M_up * Real.log (R / ‖p - q‖))) :=
      hlog_lim.const_mul M_up
    have hev_lo := hlo_lim.eventually
      (Ioi_mem_nhds (sub_lt_self ((1 / 2 : ℝ) * Real.log (R / ‖p - q‖)) hη))
    have hev_hi := hhi_lim.eventually
      (Iio_mem_nhds (lt_add_of_pos_right (M_up * Real.log (R / ‖p - q‖)) hη))
    filter_upwards [hev_lo, hev_hi] with j hj_lo hj_hi
    obtain ⟨hgp_lo, hgp_hi⟩ := hgp (x j) (hx j) (y j) (hy j)
    exact ⟨by linarith, by linarith⟩

end ConvexAux

/-- [cor:convex] **Corollary 6.11, Part 1** (Sharpened `1 / 2` interior Gromov-product lower bound
`(6.24)` on convex domains). Let `Ω ⋐ ℂⁿ` (`n ≥ 1`) be a bounded convex domain satisfying `(6.1)`
with `m ≥ 1` and `C_r > 0` such that `(Ω, kobayashiDist Ω)` is Gromov hyperbolic. Fix `o ∈ Ω` and
`R > max 1 (3 * Metric.diam Ω)`, and suppose `A ≥ 0`, `B > 0` satisfy `(6.3)`. Then there exists
`C₀ ≥ 0` such that for all `x, y ∈ Ω`,
`(1 / 2) * log (R / boundarySep Ω x y) - C₀ ≤ (x | y)_o ≤ B * m * log (R / boundarySep Ω x y) + C₀`. -/
theorem cor_6_11_gromov_product {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (o : Cn n) (ho : o ∈ Ω) (R A B : ℝ)
    (hR : max 1 (3 * Metric.diam Ω) < R) (hA : 0 ≤ A) (hB : 0 < B)
    (hlog : ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        (1 / 2 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
          gromovProductAt (kobayashiDist Ω) o x y ∧
        gromovProductAt (kobayashiDist Ω) o x y ≤
          B * m * Real.log (R / boundarySep Ω x y) + C₀ := by
  have hc : IsCConvex Ω := hD.isCConvex_of_convex hconv
  obtain ⟨C₆, hC₆_nn, hlo⟩ := cor_6_11_lower hn hD hb hconv hG ho hR
  obtain ⟨C₃, _, hhi⟩ := lem_6_6_upper hn Ω hb hc m C_r hm hCr hmc o ho R A B hR hA hB hlog
  refine ⟨max C₆ C₃, hC₆_nn.trans (le_max_left _ _), fun x hx y hy => ⟨?_, ?_⟩⟩
  · have h1 := hlo x hx y hy
    have h2 : C₆ ≤ max C₆ C₃ := le_max_left _ _
    linarith
  · have h1 := hhi x hx y hy
    have h2 : C₃ ≤ max C₆ C₃ := le_max_right _ _
    linarith

/-- [cor:convex] **Corollary 6.11, Part 2** (Sequential Gromov-boundary comparison with sharpened
`1 / 2` lower coefficient on convex domains). Under the hypotheses of `cor_6_11_gromov_product`,
Gromov sequences and equivalence classes in `Ω` correspond topologically to `frontier Ω`, and
distinct boundary points `p ≠ q ∈ frontier Ω` satisfy the asymptotic Gromov-product bounds `(6.20)`
with `(1 / 2)` on the left and `B * m` on the right (corresponding to replacing `ε / 4` by `ε / 2`
in `(6.6)`). -/
theorem cor_6_11_boundary_seq {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (o : Cn n) (ho : o ∈ Ω) (R A B : ℝ)
    (hR : max 1 (3 * Metric.diam Ω) < R) (hA : 0 ≤ A) (hB : 0 < B)
    (hlog : ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) :
    (∀ x : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) →
      (Filter.Tendsto
        (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (x jk.2))
        (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
        ∃ p ∈ frontier Ω, Filter.Tendsto x Filter.atTop (𝓝 p))) ∧
    (∀ p ∈ frontier Ω, ∀ x y : ℕ → Cn n,
      (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
      Filter.Tendsto x Filter.atTop (𝓝 p) →
        (Filter.Tendsto
          (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (y jk.2))
          (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
          Filter.Tendsto y Filter.atTop (𝓝 p))) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, p ≠ q →
        ∀ x y : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
          Filter.Tendsto x Filter.atTop (𝓝 p) → Filter.Tendsto y Filter.atTop (𝓝 q) →
          ∀ η : ℝ, 0 < η →
            ∀ᶠ j in Filter.atTop,
              (1 / 2 : ℝ) * Real.log (R / ‖p - q‖) - C₀ - η ≤
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
              gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                B * m * Real.log (R / ‖p - q‖) + C₀ + η) := by
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one ((le_max_left 1 _).trans hR.le)
  have hBm_pos : 0 < B * m := mul_pos hB (zero_lt_one.trans_le hm)
  obtain ⟨C₀, hC₀_nn, hgp⟩ :=
    cor_6_11_gromov_product hn Ω hD hb hconv hG m C_r hm hCr hmc o ho R A B hR hA hB hlog
  exact boundary_seq_of_gromov_product hn hD hb ho hR_pos hBm_pos hC₀_nn hgp

/-- [cor:convex] **Corollary 6.11, Part 3** (Convex Dini-smooth case `(6.25)`). If `Ω ⋐ ℂⁿ`
(`n ≥ 1`) is a bounded convex domain satisfying `(6.1)` such that `(Ω, kobayashiDist Ω)` is Gromov
hyperbolic and `∂Ω` is `C¹` Dini-smooth, then `(6.3)` holds with `B = 1 / 2` and both the interior
and sequential boundary Gromov-product bounds hold with coefficients `(1 / 2, m / 2)` (encoding
visual exponents `(ε / 2, ε m / 2)` in `(6.25)`). -/
theorem cor_6_11_dini {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (hdini : ∀ p ∈ frontier Ω, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsLocalDefiningFunction 1 Ω p ρ ∧
      w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
      (∀ q ∈ frontier Ω ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
      (∀ q₁ ∈ frontier Ω ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r,
        ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖))
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    (∃ A : ℝ, 0 ≤ A ∧
      ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + (1 / 2 : ℝ) * Real.log (R / bdist Ω z)) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        (1 / 2 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
          gromovProductAt (kobayashiDist Ω) o x y ∧
        gromovProductAt (kobayashiDist Ω) o x y ≤
          (1 / 2 : ℝ) * m * Real.log (R / boundarySep Ω x y) + C₀) ∧
    ((∀ x : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) →
      (Filter.Tendsto
        (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (x jk.2))
        (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
        ∃ p ∈ frontier Ω, Filter.Tendsto x Filter.atTop (𝓝 p))) ∧
    (∀ p ∈ frontier Ω, ∀ x y : ℕ → Cn n,
      (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
      Filter.Tendsto x Filter.atTop (𝓝 p) →
        (Filter.Tendsto
          (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (y jk.2))
          (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
          Filter.Tendsto y Filter.atTop (𝓝 p))) ∧
    (∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, p ≠ q →
        ∀ x y : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
          Filter.Tendsto x Filter.atTop (𝓝 p) → Filter.Tendsto y Filter.atTop (𝓝 q) →
          ∀ η : ℝ, 0 < η →
            ∀ᶠ j in Filter.atTop,
              (1 / 2 : ℝ) * Real.log (R / ‖p - q‖) - C₀ - η ≤
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
              gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                (1 / 2 : ℝ) * m * Real.log (R / ‖p - q‖) + C₀ + η)) := by
  obtain ⟨A, hA, hlog⟩ := cor_6_9_log_upper hn Ω hD hb hdini o ho R hR
  have hB : (0 : ℝ) < 1 / 2 := by norm_num
  exact ⟨⟨A, hA, hlog⟩,
    cor_6_11_gromov_product hn Ω hD hb hconv hG m C_r hm hCr hmc o ho R A (1 / 2) hR hA hB hlog,
    cor_6_11_boundary_seq hn Ω hD hb hconv hG m C_r hm hCr hmc o ho R A (1 / 2) hR hA hB hlog⟩

/-- [cor:convex] **Corollary 6.11** (The convex case). Let `Ω ⋐ ℂⁿ` (`n ≥ 1`) be a bounded convex
domain satisfying `(6.1)` with `m ≥ 1` and `C_r > 0` such that `(Ω, kobayashiDist Ω)` is Gromov
hyperbolic, and fix `o ∈ Ω` and `R > max 1 (3 * Metric.diam Ω)`.
1. *(General convex case `(6.24)`)* For any `A ≥ 0` and `B > 0` satisfying `(6.3)`, there exists
 `C₀ ≥ 0` such that
 `(1 / 2) * log (R / boundarySep Ω x y) - C₀ ≤ (x | y)_o ≤ B * m * log (R / boundarySep Ω x y) + C₀`
 for all `x, y ∈ Ω`, and the sequential Gromov-boundary bounds `(6.20)` hold with `(1 / 2, B * m)`
 (replacing `ε / 4` by `ε / 2` in `(6.6)`).
2. *(Convex Dini-smooth case `(6.25)`)* If `∂Ω` is also `C¹` Dini-smooth, then `(6.3)` holds with
 `B = 1 / 2` and some `A ≥ 0`, and both the interior and sequential boundary Gromov-product
 bounds hold with `(1 / 2, m / 2)` (corresponding to visual exponents `(ε / 2, ε m / 2)`).

Encoding notes:
- No redundant hypotheses: `IsCConvex Ω` (`hD.isCConvex_of_convex hconv`) and
 `HasLipschitzBoundary Ω` (every bounded convex domain has Lipschitz boundary) are omitted from
 the hypotheses because Paper Corollary 6.11 assumes only that `Ω` is a bounded convex domain.
- Constant dependency: `C₀` is chosen after `(Ω, m, C_r, o, R, A, B)` (or Dini data) and before
 `(x, y)` or `(p, q, η)`.
- Multi-part split: conjunction of `cor_6_11_gromov_product`, `cor_6_11_boundary_seq`, and
 `cor_6_11_dini`. -/
theorem cor_6_11 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω) (hconv : Convex ℝ Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    (∀ A B : ℝ, 0 ≤ A → 0 < B →
      (∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) →
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω,
          (1 / 2 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
            gromovProductAt (kobayashiDist Ω) o x y ∧
          gromovProductAt (kobayashiDist Ω) o x y ≤
            B * m * Real.log (R / boundarySep Ω x y) + C₀) ∧
      (∀ x : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) →
        (Filter.Tendsto
          (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (x jk.2))
          (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
          ∃ p ∈ frontier Ω, Filter.Tendsto x Filter.atTop (𝓝 p))) ∧
      (∀ p ∈ frontier Ω, ∀ x y : ℕ → Cn n,
        (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
        Filter.Tendsto x Filter.atTop (𝓝 p) →
          (Filter.Tendsto
            (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (y jk.2))
            (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
            Filter.Tendsto y Filter.atTop (𝓝 p))) ∧
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, p ≠ q →
          ∀ x y : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
            Filter.Tendsto x Filter.atTop (𝓝 p) → Filter.Tendsto y Filter.atTop (𝓝 q) →
            ∀ η : ℝ, 0 < η →
              ∀ᶠ j in Filter.atTop,
                (1 / 2 : ℝ) * Real.log (R / ‖p - q‖) - C₀ - η ≤
                  gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                  B * m * Real.log (R / ‖p - q‖) + C₀ + η)) ∧
    ((∀ p ∈ frontier Ω, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
        0 < r ∧ r ≤ 1 / 2 ∧
        IsLocalDefiningFunction 1 Ω p ρ ∧
        w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
        MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
        (∀ q ∈ frontier Ω ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
        (∀ q₁ ∈ frontier Ω ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r,
          ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖)) →
      (∃ A : ℝ, 0 ≤ A ∧
        ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + (1 / 2 : ℝ) * Real.log (R / bdist Ω z)) ∧
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω,
          (1 / 2 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
            gromovProductAt (kobayashiDist Ω) o x y ∧
          gromovProductAt (kobayashiDist Ω) o x y ≤
            (1 / 2 : ℝ) * m * Real.log (R / boundarySep Ω x y) + C₀) ∧
      (∀ x : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) →
        (Filter.Tendsto
          (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (x jk.2))
          (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
          ∃ p ∈ frontier Ω, Filter.Tendsto x Filter.atTop (𝓝 p))) ∧
      (∀ p ∈ frontier Ω, ∀ x y : ℕ → Cn n,
        (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
        Filter.Tendsto x Filter.atTop (𝓝 p) →
          (Filter.Tendsto
            (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω) o (x jk.1) (y jk.2))
            (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
            Filter.Tendsto y Filter.atTop (𝓝 p))) ∧
      (∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, p ≠ q →
          ∀ x y : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
            Filter.Tendsto x Filter.atTop (𝓝 p) → Filter.Tendsto y Filter.atTop (𝓝 q) →
            ∀ η : ℝ, 0 < η →
              ∀ᶠ j in Filter.atTop,
                (1 / 2 : ℝ) * Real.log (R / ‖p - q‖) - C₀ - η ≤
                  gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                  (1 / 2 : ℝ) * m * Real.log (R / ‖p - q‖) + C₀ + η)) := by
  refine ⟨fun A B hA hB hlog =>
    ⟨cor_6_11_gromov_product hn Ω hD hb hconv hG m C_r hm hCr hmc o ho R A B hR hA hB hlog,
      cor_6_11_boundary_seq hn Ω hD hb hconv hG m C_r hm hCr hmc o ho R A B hR hA hB hlog⟩,
    fun hdini => cor_6_11_dini hn Ω hD hb hconv hG m C_r hm hCr hmc hdini o ho R hR⟩

end CConvexGromov.Paper
