import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Metric

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 5.4: Height-distance comparison in uniform Lipschitz boundary charts

On a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 1`) with Lipschitz boundary, compactness of `∂Ω`
provides uniform Lipschitz boundary chart parameters `(r_chart, K)` (`r_chart > 0`) covering `∂Ω`
together with a collar width `δ₁ > 0` inside which every `z ∈ Ω` decomposes as `z = p + r • e`
above a boundary point `p ∈ ∂Ω` carrying an `(r_chart, K)`-chart, with height `r` comparable to
`bdist Ω z` via `bdist Ω z ≤ r ≤ √(1 + K²) * bdist Ω z`.
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped NNReal

open scoped InnerProductSpace in
private lemma norm_smul_add_sq {n : ℕ} {e w : Cn n} (he : ‖e‖ = 1)
    (hew : (⟪e, w⟫_ℂ).re = 0) (s : ℝ) :
    ‖(s : ℂ) • e + w‖ ^ 2 = s ^ 2 + ‖w‖ ^ 2 := by
  rw [norm_add_sq (𝕜 := ℂ), norm_smul, Complex.norm_real, Real.norm_eq_abs, he, mul_one, sq_abs,
    inner_smul_left, Complex.conj_ofReal]
  have hre : RCLike.re ((s : ℂ) * ⟪e, w⟫_ℂ) = s * (⟪e, w⟫_ℂ).re := by simp
  rw [hre, hew]
  ring

open scoped InnerProductSpace in
private lemma graphPt_mem_frontier {n : ℕ} {Ω : Set (Cn n)} {q e w : Cn n} {R₀ : ℝ}
    {g : Cn n → ℝ} (he : ‖e‖ = 1) (hew : (⟪e, w⟫_ℂ).re = 0)
    (hinv : ∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • e) = g x)
    (hq_iff : ∀ x ∈ Metric.ball q R₀, x ∈ Ω ↔ g x < (⟪e, x - q⟫_ℂ).re)
    (hp_ball : dist (q + w + (g (q + w) : ℂ) • e) q < R₀) :
    q + w + (g (q + w) : ℂ) • e ∈ frontier Ω := by
  set s₀ : ℝ := g (q + w)
  set p : Cn n := q + w + (s₀ : ℂ) • e
  have hre_coord : ∀ s : ℝ, (⟪e, (q + w + (s : ℂ) • e) - q⟫_ℂ).re = s := by
    intro s
    have hsub : (q + w + (s : ℂ) • e) - q = w + (s : ℂ) • e := by abel
    rw [hsub, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he]
    simp [hew]
  refine ⟨?_, ?_⟩
  · rw [Metric.mem_closure_iff]
    intro ε hε
    have hδ_pos : 0 < R₀ - dist p q := sub_pos.mpr hp_ball
    set η : ℝ := min (ε / 2) ((R₀ - dist p q) / 2)
    have hη_pos : 0 < η := lt_min (half_pos hε) (half_pos hδ_pos)
    have hη_lt_ε : η < ε := (min_le_left _ _).trans_lt (half_lt_self hε)
    have hη_lt_δ : η < R₀ - dist p q := (min_le_right _ _).trans_lt (half_lt_self hδ_pos)
    set y : Cn n := q + w + ((s₀ + η : ℝ) : ℂ) • e
    have hyp_sub : p - y = -((η : ℂ) • e) := by
      simp only [p, y, Complex.ofReal_add, add_smul]
      abel
    have hdist_py : dist p y = η := by
      rw [dist_eq_norm, hyp_sub, norm_neg, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg hη_pos.le, he, mul_one]
    have hy_ball : y ∈ Metric.ball q R₀ := by
      rw [Metric.mem_ball]
      have htri : dist y q ≤ dist y p + dist p q := dist_triangle y p q
      rw [dist_comm y p, hdist_py] at htri
      linarith
    have hy_Ω : y ∈ Ω := by
      rw [hq_iff y hy_ball, hinv (q + w) (s₀ + η), hre_coord (s₀ + η)]
      change s₀ < s₀ + η
      linarith
    exact ⟨y, hy_Ω, hdist_py.trans_lt hη_lt_ε⟩
  · intro hp_int
    have hp_Ω : p ∈ Ω := interior_subset hp_int
    have hp_mem_ball : p ∈ Metric.ball q R₀ := Metric.mem_ball.mpr hp_ball
    have hlt := (hq_iff p hp_mem_ball).mp hp_Ω
    rw [hinv (q + w) s₀, hre_coord s₀] at hlt
    exact lt_irrefl s₀ hlt

open scoped InnerProductSpace in
private lemma chart_height_decomp {n : ℕ} {Ω : Set (Cn n)} {q e z : Cn n} {R₀ : ℝ} {K : ℝ≥0}
    (hq : q ∈ frontier Ω) (hchart_q : IsLipschitzBoundaryChart Ω q e R₀ K)
    (hz : z ∈ Ω) (hq_dist : Metric.infDist z (frontier Ω) = dist z q)
    (hbd_lt : bdist Ω z < R₀ / (4 * (1 + (K : ℝ)))) :
    ∃ (p : Cn n) (r : ℝ),
      p ∈ frontier Ω ∧
      IsLipschitzBoundaryChart Ω p e (R₀ / 2) K ∧
      0 < r ∧
      z = p + (r : ℂ) • e ∧
      bdist Ω z ≤ r ∧
      r ≤ Real.sqrt (1 + (K : ℝ) ^ 2) * bdist Ω z := by
  obtain ⟨hR₀_pos, he_norm, g, hLip, hinv, hq_iff⟩ := id hchart_q
  have hgq : g q = 0 := lipschitzChart_apply_eq_zero hq hR₀_pos he_norm hLip hinv hq_iff
  have h1K_pos : 0 < 1 + (K : ℝ) := by positivity
  have hbd_eq : bdist Ω z = ‖z - q‖ := by rw [bdist, hq_dist, dist_eq_norm]
  set t : ℝ := (⟪e, z - q⟫_ℂ).re
  set w : Cn n := (z - q) - (t : ℂ) • e
  have hew : (⟪e, w⟫_ℂ).re = 0 := by
    rw [show w = (z - q) - (t : ℂ) • e from rfl, inner_sub_right, inner_smul_right,
      inner_self_eq_norm_sq_to_K, he_norm]
    simp [t]
  have hz_decomp : z = q + w + (t : ℂ) • e := by
    simp only [w]
    abel
  have hzq_decomp : z - q = (t : ℂ) • e + w := by
    simp only [w]
    abel
  have hbd_sq : bdist Ω z ^ 2 = t ^ 2 + ‖w‖ ^ 2 := by
    rw [hbd_eq, hzq_decomp, norm_smul_add_sq he_norm hew t]
  have hw_le : ‖w‖ ≤ bdist Ω z := by
    rw [← abs_of_nonneg (norm_nonneg w), ← abs_of_nonneg (bdist_nonneg Ω z), ← sq_le_sq]
    linarith [sq_nonneg t]
  set s₀ : ℝ := g (q + w)
  set p : Cn n := q + w + (s₀ : ℂ) • e
  set r : ℝ := t - s₀
  have hs₀_abs : |s₀| ≤ (K : ℝ) * ‖w‖ := by
    have h1 := hLip.dist_le_mul (q + w) q
    simpa [s₀, hgq, Real.dist_eq, dist_eq_norm] using h1
  have hpq_le : dist p q ≤ (1 + (K : ℝ)) * ‖w‖ := by
    have hpq_sub : p - q = w + (s₀ : ℂ) • e := by simp only [p]; abel
    rw [dist_eq_norm, hpq_sub]
    calc ‖w + (s₀ : ℂ) • e‖
        ≤ ‖w‖ + ‖(s₀ : ℂ) • e‖ := norm_add_le _ _
      _ = ‖w‖ + |s₀| := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, he_norm, mul_one]
      _ ≤ ‖w‖ + (K : ℝ) * ‖w‖ := by linarith
      _ = (1 + (K : ℝ)) * ‖w‖ := by ring
  have hpq_lt_half : dist p q < R₀ / 2 := by
    calc dist p q
        ≤ (1 + (K : ℝ)) * ‖w‖ := hpq_le
      _ ≤ (1 + (K : ℝ)) * bdist Ω z := mul_le_mul_of_nonneg_left hw_le h1K_pos.le
      _ < (1 + (K : ℝ)) * (R₀ / (4 * (1 + (K : ℝ)))) := mul_lt_mul_of_pos_left hbd_lt h1K_pos
      _ = R₀ / 4 := by field_simp [h1K_pos.ne']
      _ < R₀ / 2 := by linarith
  have hpq_lt : dist p q < R₀ := by linarith
  have hp_fr : p ∈ frontier Ω := graphPt_mem_frontier he_norm hew hinv hq_iff hpq_lt
  have hp_chart : IsLipschitzBoundaryChart Ω p e (R₀ / 2) K :=
    hchart_q.recenter (half_pos hR₀_pos) (by linarith)
  have hz_ball : z ∈ Metric.ball q R₀ := by
    rw [Metric.mem_ball, ← hq_dist, ← bdist]
    have hdiv_le : R₀ / (4 * (1 + (K : ℝ))) ≤ R₀ :=
      div_le_self hR₀_pos.le (by linarith [NNReal.coe_nonneg K])
    exact hbd_lt.trans_le hdiv_le
  have hr_pos : 0 < r := by
    have hgt : g z < t := (hq_iff z hz_ball).mp hz
    have hgz : g z = s₀ := by
      rw [hz_decomp, hinv (q + w) t]
    dsimp [r]
    linarith
  have hz_eq : z = p + (r : ℂ) • e := by
    rw [hz_decomp]
    simp only [p, r, Complex.ofReal_sub, sub_smul]
    abel
  have hbdist_le_r : bdist Ω z ≤ r := by
    calc bdist Ω z
        ≤ dist z p := bdist_le_dist_of_mem_frontier z hp_fr
      _ = r := by
          rw [hz_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Complex.norm_real,
            Real.norm_of_nonneg hr_pos.le, he_norm, mul_one]
  have hr_le_sqrt : r ≤ Real.sqrt (1 + (K : ℝ) ^ 2) * bdist Ω z := by
    have hr_le_lin : r ≤ t + (K : ℝ) * ‖w‖ := by
      dsimp [r]
      linarith [neg_abs_le s₀]
    set A : ℝ := Real.sqrt (1 + (K : ℝ) ^ 2) * bdist Ω z
    have hA_nonneg : 0 ≤ A := mul_nonneg (Real.sqrt_nonneg _) (bdist_nonneg Ω z)
    have hA_sq : A ^ 2 = (1 + (K : ℝ) ^ 2) * (t ^ 2 + ‖w‖ ^ 2) := by
      dsimp [A]
      rw [mul_pow, Real.sq_sqrt (by positivity), hbd_sq]
    have hr_sq_le : r ^ 2 ≤ A ^ 2 := by
      have h1 : r ^ 2 ≤ (t + (K : ℝ) * ‖w‖) ^ 2 := by
        nlinarith [hr_pos]
      have h2 : (t + (K : ℝ) * ‖w‖) ^ 2 ≤ (1 + (K : ℝ) ^ 2) * (t ^ 2 + ‖w‖ ^ 2) := by
        nlinarith [sq_nonneg ((K : ℝ) * t - ‖w‖)]
      linarith [hA_sq]
    rw [← abs_of_nonneg hr_pos.le, ← abs_of_nonneg hA_nonneg, ← sq_le_sq]
    exact hr_sq_le
  exact ⟨p, r, hp_fr, hp_chart, hr_pos, hz_eq, hbdist_le_r, hr_le_sqrt⟩

/-- `[lem:height-distance]` **Lemma 5.4** (Height-distance comparison). Let `Ω ⋐ ℂⁿ` (`1 ≤ n`) be
a bounded `ℂ`-convex domain with Lipschitz boundary (`HasLipschitzBoundary Ω`). There exist uniform
chart parameters `r_chart > 0` and `K : ℝ≥0` together with `δ₁ > 0`, all depending only on `Ω`
(chosen before `z`), such that:
1. Every boundary point `p ∈ frontier Ω` admits an inward unit chart direction `e` satisfying
 `IsLipschitzBoundaryChart Ω p e r_chart K`; and
2. Every `z ∈ Ω` with `bdist Ω z < δ₁` can be written as `z = p + r • e` for some
 `p ∈ frontier Ω`, inward chart direction `e` with `IsLipschitzBoundaryChart Ω p e r_chart K`,
 and height `r > 0` satisfying `bdist Ω z ≤ r ≤ √(1 + K²) * bdist Ω z`. -/
theorem lem_5_4 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hL : HasLipschitzBoundary Ω) :
    ∃ (r_chart : ℝ) (K : ℝ≥0) (δ₁ : ℝ), 0 < r_chart ∧ 0 < δ₁ ∧
      (∀ p ∈ frontier Ω, ∃ e : Cn n, IsLipschitzBoundaryChart Ω p e r_chart K) ∧
      (∀ z ∈ Ω, bdist Ω z < δ₁ →
        ∃ (p e : Cn n) (r : ℝ),
          p ∈ frontier Ω ∧
          IsLipschitzBoundaryChart Ω p e r_chart K ∧
          0 < r ∧
          z = p + (r : ℂ) • e ∧
          bdist Ω z ≤ r ∧
          r ≤ Real.sqrt (1 + (K : ℝ) ^ 2) * bdist Ω z) := by
  obtain ⟨R₀, K, hR₀_pos, hchart₀⟩ := HasLipschitzBoundary.exists_uniform_chart hb hL
  have hr_chart_pos : 0 < R₀ / 2 := half_pos hR₀_pos
  have hδ₁_pos : 0 < R₀ / (4 * (1 + (K : ℝ))) := div_pos hR₀_pos (by positivity)
  refine ⟨R₀ / 2, K, R₀ / (4 * (1 + (K : ℝ))), hr_chart_pos, hδ₁_pos, ?_, ?_⟩
  · intro p hp
    obtain ⟨e, he⟩ := hchart₀ p hp
    exact ⟨e, he.mono_radius hr_chart_pos (half_le_self hR₀_pos.le)⟩
  · intro z hz hbd_lt
    have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
    have hfr_ne : (frontier Ω).Nonempty :=
      frontier_nonempty_of_bounded_nonempty hn hb hc.nonempty
    obtain ⟨q, hq, hq_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne z
    obtain ⟨e, hchart_q⟩ := hchart₀ q hq
    obtain ⟨p, r, hp_fr, hp_chart, hr_pos, hz_eq, hle1, hle2⟩ :=
      chart_height_decomp hq hchart_q hz hq_dist hbd_lt
    exact ⟨p, e, r, hp_fr, hp_chart, hr_pos, hz_eq, hle1, hle2⟩

end CConvexGromov.Paper
