import CConvexGromov.Foundations.Bergman
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.Spectral
import CConvexGromov.Foundations.API.Bergman
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Cited.NpzCaratheodory
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Cited.WzQuadrilaterals
import CConvexGromov.Cited.NpzBergmanMetric
import CConvexGromov.Paper.S01.Thm_1_5
import CConvexGromov.Paper.S01.Thm_1_6
import CConvexGromov.Paper.S02.Lem_2_4
import Mathlib.Analysis.Convex.Basic

/-!
# Corollary 16.3: Gromov Hyperbolic Convex Domains

Paper, §16.2, Corollary 16.3 (`[cor:gh-convex]`): on a bounded convex domain `D ⋐ ℂⁿ` (`n ≥ 2`)
whose Kobayashi or Bergman distance is Gromov hyperbolic, `m_⋆(D) < ∞` (`D` is `m`-convex for
some `m ≥ 1`), all conclusions of Theorem 1.5 hold for every `m ≥ 1` for which `D` is `m`-convex,
the zero-extension estimate `(16.4)` holds for every `0 < s < 1 / m_⋆(D)`, `N_q ∈ 𝔖_p` for every
`p > n m_⋆(D)`, and when the infimum `m_⋆(D)` in `(16.1)` is attained, `(1.10)` and `(1.11)` hold
with `m = m_⋆(D)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Paper

section Aux

open CConvexGromov Set Filter Metric
open scoped ENNReal NNReal InnerProductSpace Topology

private lemma real_smul_eq_complex_smul {n : ℕ} (r : ℝ) (z : Cn n) :
    r • z = (r : ℂ) • z := by
  ext j
  simp [Complex.real_smul]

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

/-- On a bounded `ℂ`-convex domain `D ⊂ ℂⁿ` (`n ≥ 1`), the Bergman and Kobayashi distances are
bi-Lipschitz equivalent, so Gromov hyperbolicity of `(D, d_{B,D})` implies Gromov hyperbolicity
of `(D, k_D)`. -/
private lemma kobayashi_gromov_of_bergman {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hb : Bornology.IsBounded D) (hc : IsCConvex D)
    (hGb : IsGromovHyperbolicFor (bergmanDist D) D) :
    IsGromovHyperbolicFor (kobayashiDist D) D := by
  have hsupp : HasComplexSupports D := Cited.cconvex_hasComplexSupports D hb hc
  obtain ⟨_, C_n, _, hC_n_pos, hnpz⟩ := Cited.npz_bergmanMetric_equiv n hn
  let L : ℝ := max 4 (4 * ((2 : ℝ) ^ n * C_n))
  have hL_ge : 1 ≤ L := by
    calc (1 : ℝ) ≤ 4 := by norm_num
      _ ≤ L := le_max_left _ _
  have hbi : BiLipschitzEquivOn (bergmanDist D) (kobayashiDist D) D := by
    change BiLipschitzEquivOn (integratedDist D (bergmanMetric D))
      (integratedDist D (kobayashiRoyden D)) D
    refine biLipschitzEquivOn_integratedDist hL_ge fun z hz v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · simp [kobayashiRoyden_zero hz]
    · have hβ := bergmanMetric_dirRadius_bounds hn hc.isOpen hb hsupp hC_n_pos.le hz hv
        (Cited.npz_caratheodory_lower D hb hc z hz v hv)
        (fun u hu => (hnpz D hb hc z hz u hu v).2)
      have hκ_low : ‖v‖ / (4 * dirRadius D z v) ≤ kobayashiRoyden D z v :=
        Cited.npz_kobayashi_lower D hb hc z hz v hv
      have hκ_up : kobayashiRoyden D z v ≤ ‖v‖ / dirRadius D z v := by
        simpa [dirSupportGauge] using kobayashiRoyden_le_dirSupportGauge hc.isOpen hb hz v
      constructor
      · calc kobayashiRoyden D z v
            ≤ ‖v‖ / dirRadius D z v := hκ_up
          _ = 4 * (‖v‖ / (4 * dirRadius D z v)) := by ring
          _ ≤ 4 * bergmanMetric D z v :=
              mul_le_mul_of_nonneg_left hβ.1 (by norm_num)
          _ ≤ L * bergmanMetric D z v :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (bergmanMetric_nonneg D z v)
      · calc bergmanMetric D z v
            ≤ ((2 : ℝ) ^ n * C_n) * ‖v‖ / dirRadius D z v := hβ.2
          _ = (4 * ((2 : ℝ) ^ n * C_n)) * (‖v‖ / (4 * dirRadius D z v)) := by ring
          _ ≤ (4 * ((2 : ℝ) ^ n * C_n)) * kobayashiRoyden D z v :=
              mul_le_mul_of_nonneg_left hκ_low (by positivity)
          _ ≤ L * kobayashiRoyden D z v :=
              mul_le_mul_of_nonneg_right (le_max_right _ _) (kobayashiRoyden_nonneg D z v)
  exact Cited.gromov_of_biLipschitz D (bergmanDist D) (kobayashiDist D)
    hGb.isGeodesicFor (lem_2_4_2 D hb hc).2 hbi hGb

private lemma kobayashi_gromov_of_or {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hb : Bornology.IsBounded D) (hc : IsCConvex D)
    (hG : IsGromovHyperbolicFor (kobayashiDist D) D ∨
      IsGromovHyperbolicFor (bergmanDist D) D) :
    IsGromovHyperbolicFor (kobayashiDist D) D :=
  hG.elim id (kobayashi_gromov_of_bergman hn hb hc)

end Aux

/-- Corollary 16.3, part 1 (`m_⋆(D) < ∞` and Theorem 1.5 for every admissible `m ≥ 1`): on a
bounded convex domain `D ⋐ ℂⁿ` (`n ≥ 2`) whose Kobayashi or Bergman distance is Gromov hyperbolic,
there exists `m ≥ 1` with `DirPowerBound m D`, and for every such `m` all conclusions of Theorem 1.5
hold. -/
theorem cor_16_3_1 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsDomain D) (hconv : Convex ℝ D)
    (hG : IsGromovHyperbolicFor (kobayashiDist D) D ∨
      IsGromovHyperbolicFor (bergmanDist D) D) :
    (∃ m : ℝ, 1 ≤ m ∧ DirPowerBound m D) ∧
    (∀ m : ℝ, 1 ≤ m → DirPowerBound m D →
      (∀ b : ℝ, 1 / 2 < b → ∃ C_b : ℝ, 0 < C_b ∧ ∀ q : ℕ, q < n →
        ZeroExtensionEstimate D q (1 / m) b C_b ∧
        IsCompactOp (dbarNeumannOp D q) ∧
        ∀ j : ℕ, 1 ≤ j →
          eigenvalueSeq (dbarNeumannOp D q) j ≤
            C_b * (j : ℝ) ^ (-1 / ((n : ℝ) * m)) *
              (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b)) ∧
      (∀ q : ℕ, q < n → ∀ s : ℝ, 0 < s → s < 1 / m → SubellipticEstimate D q s) ∧
      (∀ q : ℕ, q < n → ∀ p : ℝ, (n : ℝ) * m < p →
        InSchattenClass p (dbarNeumannOp D q))) := by
  have hn1 : 1 ≤ n := by omega
  have hc : IsCConvex D := hD.isCConvex_of_convex hconv
  have hL : HasLipschitzBoundary D := hasLipschitzBoundary_of_convex hn1 hD hb hconv
  have hGk : IsGromovHyperbolicFor (kobayashiDist D) D := kobayashi_gromov_of_or hn1 hb hc hG
  constructor
  · obtain ⟨C, α, hC_pos, hα_pos, hα_lt, hdir⟩ := thm_1_6_1 D hb hc hL hGk
    refine ⟨1 / α, (le_div_iff₀ hα_pos).mpr (by linarith), C, 1, hC_pos, zero_lt_one, ?_⟩
    intro z hz _ v hv
    rw [one_div_one_div]
    exact hdir z hz v hv
  · intro m hm hpow
    exact thm_1_5 hn D m ⟨zero_lt_one.trans_le hm, hb, hc, hpow⟩

/-- Corollary 16.3, part 2 (estimates up to `1 / m_⋆(D)` and Schatten classes above `n m_⋆(D)`):
with `m_⋆(D) = sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D}`, for every `0 < s < 1 / m_⋆(D)` and
`0 ≤ q < n` there exists `C_s > 0` with `ZeroExtensionEstimate D q s 0 C_s` (`(16.4)`), and for
every `p > n m_⋆(D)` and `0 ≤ q < n` we have `InSchattenClass p (dbarNeumannOp D q)`. -/
theorem cor_16_3_2 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsDomain D) (hconv : Convex ℝ D)
    (hG : IsGromovHyperbolicFor (kobayashiDist D) D ∨
      IsGromovHyperbolicFor (bergmanDist D) D) :
    (∀ s : ℝ, 0 < s → s < 1 / sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D} →
      ∀ q : ℕ, q < n → ∃ C_s : ℝ, 0 < C_s ∧ ZeroExtensionEstimate D q s 0 C_s) ∧
    (∀ p : ℝ, (n : ℝ) * sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D} < p →
      ∀ q : ℕ, q < n → InSchattenClass p (dbarNeumannOp D q)) := by
  have h1 := cor_16_3_1 hn D hb hD hconv hG
  let M : Set ℝ := {m : ℝ | 1 ≤ m ∧ DirPowerBound m D}
  have hM_ne : M.Nonempty := h1.1
  have hM_bdd : BddBelow M := ⟨1, fun _ hm => hm.1⟩
  have hm_star_ge : 1 ≤ sInf M := le_csInf hM_ne (fun _ hm => hm.1)
  have hm_star_pos : 0 < sInf M := zero_lt_one.trans_le hm_star_ge
  constructor
  · intro s hs_pos hs_lt q hq
    have hmul : s * sInf M < 1 := (lt_div_iff₀ hm_star_pos).mp hs_lt
    have hlt_inv : sInf M < 1 / s := (lt_div_iff₀ hs_pos).mpr (by linarith)
    obtain ⟨m, ⟨hm_ge, hm_pow⟩, hm_lt⟩ := (csInf_lt_iff hM_bdd hM_ne).mp hlt_inv
    have hm_pos : 0 < m := zero_lt_one.trans_le hm_ge
    have hm_mul : m * s < 1 := (lt_div_iff₀ hs_pos).mp hm_lt
    have hs_lt_m : s < 1 / m := (lt_div_iff₀ hm_pos).mpr (by linarith)
    obtain ⟨C₁, hC₁_pos, hq_all⟩ := (h1.2 m hm_ge hm_pow).1 1 (by norm_num)
    obtain ⟨C₂, hC₂_pos, hsob⟩ := exists_sobolevNormSq_le_of_lt hs_lt_m 0 1
    refine ⟨C₂ * C₁, mul_pos hC₂_pos hC₁_pos, fun u hu => ?_⟩
    calc sobolevNormSq s 0 u
        ≤ ENNReal.ofReal C₂ * sobolevNormSq (1 / m) 1 u := hsob u
      _ ≤ ENNReal.ofReal C₂ * ENNReal.ofReal (C₁ * Qform D u) := by
          gcongr
          exact (hq_all q hq).1 u hu
      _ = ENNReal.ofReal ((C₂ * C₁) * Qform D u) := by
          rw [← ENNReal.ofReal_mul hC₂_pos.le, mul_assoc]
  · intro p hp q hq
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlt_div : sInf M < p / (n : ℝ) := (lt_div_iff₀ hn_pos).mpr (by linarith)
    obtain ⟨m, ⟨hm_ge, hm_pow⟩, hm_lt⟩ := (csInf_lt_iff hM_bdd hM_ne).mp hlt_div
    have hnm_lt : (n : ℝ) * m < p := by
      have := (lt_div_iff₀ hn_pos).mp hm_lt
      linarith
    exact (h1.2 m hm_ge hm_pow).2.2 q hq p hnm_lt

/-- Corollary 16.3, part 3 (attainment of `m_⋆(D)`): if the infimum in `(16.1)` is attained
(`DirPowerBound (sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D}) D`), then `(1.10)` and `(1.11)` hold
with `m = m_⋆(D)`. -/
theorem cor_16_3_3 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsDomain D) (hconv : Convex ℝ D)
    (hG : IsGromovHyperbolicFor (kobayashiDist D) D ∨
      IsGromovHyperbolicFor (bergmanDist D) D)
    (hatt : DirPowerBound (sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D}) D) :
    ∀ b : ℝ, 1 / 2 < b → ∃ C_b : ℝ, 0 < C_b ∧ ∀ q : ℕ, q < n →
      ZeroExtensionEstimate D q
        (1 / sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D}) b C_b ∧
      IsCompactOp (dbarNeumannOp D q) ∧
      ∀ j : ℕ, 1 ≤ j →
        eigenvalueSeq (dbarNeumannOp D q) j ≤
          C_b * (j : ℝ) ^
            (-1 / ((n : ℝ) * sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D})) *
              (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) := by
  have h1 := cor_16_3_1 hn D hb hD hconv hG
  have hm_star_ge : 1 ≤ sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D} :=
    le_csInf h1.1 (fun _ hm => hm.1)
  exact (h1.2 _ hm_star_ge hatt).1

/-- [cor:gh-convex] **Corollary 16.3** (Gromov hyperbolic convex domains). Let `D ⋐ ℂⁿ`, `n ≥ 2`,
be a bounded convex domain whose Kobayashi or Bergman distance is Gromov hyperbolic, and write
`m_⋆(D) = inf {m ≥ 1 : D is m-convex}` (`sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D}`). Then:
1. `m_⋆(D) < ∞` (`∃ m ≥ 1, DirPowerBound m D`), and all conclusions of Theorem 1.5 hold for every
 `m ≥ 1` for which `D` is `m`-convex.
2. For every `0 < s < 1 / m_⋆(D)` and `0 ≤ q < n`, `‖E₀u‖²_{H^s(ℝ²ⁿ)} ≤ C_s Q_D(u)` (`(16.4)`)
 for all `u ∈ 𝒱_{q+1}(D)`, and `N_{q+1} ∈ 𝔖_p` for every `p > n m_⋆(D)`.
3. If the infimum `m_⋆(D)` in `(16.1)` is attained, then `(1.10)` and `(1.11)` hold with
 `m = m_⋆(D)`. -/
theorem cor_16_3 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsDomain D) (hconv : Convex ℝ D)
    (hG : IsGromovHyperbolicFor (kobayashiDist D) D ∨
      IsGromovHyperbolicFor (bergmanDist D) D) :
    (∃ m : ℝ, 1 ≤ m ∧ DirPowerBound m D) ∧
    (∀ m : ℝ, 1 ≤ m → DirPowerBound m D →
      (∀ b : ℝ, 1 / 2 < b → ∃ C_b : ℝ, 0 < C_b ∧ ∀ q : ℕ, q < n →
        ZeroExtensionEstimate D q (1 / m) b C_b ∧
        IsCompactOp (dbarNeumannOp D q) ∧
        ∀ j : ℕ, 1 ≤ j →
          eigenvalueSeq (dbarNeumannOp D q) j ≤
            C_b * (j : ℝ) ^ (-1 / ((n : ℝ) * m)) *
              (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b)) ∧
      (∀ q : ℕ, q < n → ∀ s : ℝ, 0 < s → s < 1 / m → SubellipticEstimate D q s) ∧
      (∀ q : ℕ, q < n → ∀ p : ℝ, (n : ℝ) * m < p →
        InSchattenClass p (dbarNeumannOp D q))) ∧
    (∀ s : ℝ, 0 < s → s < 1 / sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D} →
      ∀ q : ℕ, q < n → ∃ C_s : ℝ, 0 < C_s ∧ ZeroExtensionEstimate D q s 0 C_s) ∧
    (∀ p : ℝ, (n : ℝ) * sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D} < p →
      ∀ q : ℕ, q < n → InSchattenClass p (dbarNeumannOp D q)) ∧
    (DirPowerBound (sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D}) D →
      ∀ b : ℝ, 1 / 2 < b → ∃ C_b : ℝ, 0 < C_b ∧ ∀ q : ℕ, q < n →
        ZeroExtensionEstimate D q
          (1 / sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D}) b C_b ∧
        IsCompactOp (dbarNeumannOp D q) ∧
        ∀ j : ℕ, 1 ≤ j →
          eigenvalueSeq (dbarNeumannOp D q) j ≤
            C_b * (j : ℝ) ^
              (-1 / ((n : ℝ) * sInf {m : ℝ | 1 ≤ m ∧ DirPowerBound m D})) *
                (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b)) := by
  have h1 := cor_16_3_1 hn D hb hD hconv hG
  have h2 := cor_16_3_2 hn D hb hD hconv hG
  exact ⟨h1.1, h1.2, h2.1, h2.2, cor_16_3_3 hn D hb hD hconv hG⟩

end CConvexGromov.Paper
