import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Cited.WzQuadrilaterals
import CConvexGromov.Paper.S02.Lem_2_2
import CConvexGromov.Paper.S02.Lem_2_4
import CConvexGromov.Paper.S06.Lem_6_4

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 6.5: Inward logarithmic rays, logarithmic upper bound, and geodesic fellowship

Paper reference: Section 6.2, Lemma 6.5 (`[lem:inward]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov

section Aux

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology InnerProductSpace

private lemma ofLp_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cn n) (k : Fin n) :
    (∑ j ∈ s, f j).ofLp k = ∑ j ∈ s, (f j).ofLp k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Distance-to-boundary lower bound `(6.6)` / `(2.8)`: on any bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ`
(`n ≥ 1`), `k_Ω(x, y) ≥ (1 / 4) * |log (bdist Ω x / bdist Ω y)|` for all `x, y ∈ Ω`. -/
private lemma quarter_abs_log_bdist_le_kobayashiDist {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) {x y : Cn n} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    (1 / 4 : ℝ) * |Real.log (bdist Ω x / bdist Ω y)| ≤ kobayashiDist Ω x y := by
  have hm : IsMetricOn (kobayashiDist Ω) Ω := (lem_2_4_2 Ω hb hc).2.1
  wlog hle : bdist Ω x ≤ bdist Ω y generalizing x y
  · rw [← inv_div (bdist Ω y) (bdist Ω x), Real.log_inv, abs_neg, hm.symm hx hy]
    exact this hy hx (le_of_not_ge hle)
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  have hx_pos : 0 < bdist Ω x := bdist_pos_of_isBounded hn hc.isOpen hb hx
  have hy_pos : 0 < bdist Ω y := bdist_pos_of_isBounded hn hc.isOpen hb hy
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded hn hc.nonempty hb
  obtain ⟨p_x, hpx_fr, hpx_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
  change bdist Ω x = dist x p_x at hpx_dist
  obtain ⟨ℓ, hsupp⟩ := (Cited.cconvex_hasComplexSupports Ω hb hc).exists_at hpx_fr
  let w₀ : Cn n := WithLp.toLp 2 (fun j : Fin n => star (ℓ (EuclideanSpace.single j (1 : ℂ))))
  have h_riesz : ∀ u : Cn n, ℓ u = ⟪w₀, u⟫_ℂ := by
    intro u
    have hu_eq : u = ∑ j : Fin n, (u.ofLp j) • EuclideanSpace.single j (1 : ℂ) := by
      ext k
      rw [eq_comm, ofLp_sum]
      simp
    conv_lhs => rw [hu_eq, map_sum]
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul]
    simp [w₀]
  have hw₀_ne : w₀ ≠ 0 := by
    intro hw0
    apply hsupp.ne_zero
    ext u
    simp [h_riesz u, hw0]
  have hw₀_pos : 0 < ‖w₀‖ := norm_pos_iff.mpr hw₀_ne
  have hx_ell_pos : 0 < ‖ℓ x - ℓ p_x‖ :=
    norm_pos_iff.mpr (sub_ne_zero.mpr (hsupp.apply_ne_of_mem hx))
  have hx_up : ‖ℓ x - ℓ p_x‖ ≤ ‖w₀‖ * bdist Ω x := by
    calc ‖ℓ x - ℓ p_x‖
        = ‖ℓ (x - p_x)‖ := by rw [map_sub]
      _ = ‖⟪w₀, x - p_x⟫_ℂ‖ := by rw [h_riesz]
      _ ≤ ‖w₀‖ * ‖x - p_x‖ := norm_inner_le_norm w₀ (x - p_x)
      _ = ‖w₀‖ * dist x p_x := by rw [dist_eq_norm]
      _ = ‖w₀‖ * bdist Ω x := by rw [← hpx_dist]
  let c_y : ℂ := (ℓ y - ℓ p_x) / ((‖w₀‖ : ℂ) ^ 2)
  let q : Cn n := y - c_y • w₀
  have hq_not_mem : q ∉ Ω := by
    intro hqΩ
    apply hsupp.apply_ne_of_mem hqΩ
    have hw₀_inner : ℓ w₀ = (‖w₀‖ : ℂ) ^ 2 := by
      rw [h_riesz]
      simp
    have hden_ne : ((‖w₀‖ : ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hw₀_pos.ne')
    dsimp [q, c_y]
    rw [map_sub, map_smul, smul_eq_mul, hw₀_inner, div_mul_cancel₀ _ hden_ne, sub_sub_cancel]
  have hbd_y : bdist Ω y ≤ dist y q := by
    by_contra hlt
    push Not at hlt
    apply hq_not_mem
    apply ball_bdist_subset_of_isOpen hc.isOpen hy
    rwa [Metric.mem_ball, dist_comm]
  have hdist_yq : dist y q = ‖ℓ y - ℓ p_x‖ / ‖w₀‖ := by
    have hsub : y - q = c_y • w₀ := by dsimp [q]; abel
    rw [dist_eq_norm, hsub, norm_smul]
    dsimp [c_y]
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hw₀_pos.le]
    field_simp [hw₀_pos.ne']
  have hy_lo : ‖w₀‖ * bdist Ω y ≤ ‖ℓ y - ℓ p_x‖ := by
    rw [hdist_yq, le_div_iff₀ hw₀_pos, mul_comm] at hbd_y
    exact hbd_y
  have hrat_ge_one : 1 ≤ bdist Ω y / bdist Ω x := (one_le_div hx_pos).mpr hle
  have hrat_le : bdist Ω y / bdist Ω x ≤ ‖ℓ y - ℓ p_x‖ / ‖ℓ x - ℓ p_x‖ := by
    calc bdist Ω y / bdist Ω x
        = (‖w₀‖ * bdist Ω y) / (‖w₀‖ * bdist Ω x) :=
          (mul_div_mul_left (bdist Ω y) (bdist Ω x) hw₀_pos.ne').symm
      _ ≤ ‖ℓ y - ℓ p_x‖ / (‖w₀‖ * bdist Ω x) :=
          div_le_div_of_nonneg_right hy_lo (mul_pos hw₀_pos hx_pos).le
      _ ≤ ‖ℓ y - ℓ p_x‖ / ‖ℓ x - ℓ p_x‖ :=
          div_le_div_of_nonneg_left (norm_nonneg _) hx_ell_pos hx_up
  have hlog_eq : |Real.log (bdist Ω x / bdist Ω y)| = Real.log (bdist Ω y / bdist Ω x) := by
    rw [← inv_div, Real.log_inv, abs_neg, abs_of_nonneg (Real.log_nonneg hrat_ge_one)]
  have hlog_le : Real.log (bdist Ω y / bdist Ω x) ≤
      |Real.log (‖ℓ y - ℓ p_x‖ / ‖ℓ x - ℓ p_x‖)| :=
    (Real.log_le_log (div_pos hy_pos hx_pos) hrat_le).trans (le_abs_self _)
  have h223 := lem_2_2_3 Ω hb hc ℓ (ℓ p_x) hsupp.ne_zero
    (fun _ hu => hsupp.apply_ne_of_mem hu) y hy x hx
  rw [hm.symm hy hx] at h223
  rw [hlog_eq]
  exact (mul_le_mul_of_nonneg_left hlog_le (by norm_num)).trans h223

/-- Upper bound `k_Ω(σ_p(s), σ_p(t)) ≤ c_h⁻¹ * (t - s)` for `0 ≤ s < t` along an inward vertical
logarithmic ray satisfying the chart height estimate `(6.7)`. -/
private lemma inward_ray_dist_le {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    {h₀ c_h : ℝ} (hh₀ : 0 < h₀) (hch_pos : 0 < c_h)
    {p V : Cn n} (hV : ‖V‖ = 1)
    (hchart : ∀ h : ℝ, 0 < h → h ≤ h₀ →
      p + (h : ℂ) • V ∈ Ω ∧
      c_h * h ≤ bdist Ω (p + (h : ℂ) • V) ∧
      bdist Ω (p + (h : ℂ) • V) ≤ h)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    kobayashiDist Ω (p + ((h₀ * Real.exp (-s) : ℝ) : ℂ) • V)
      (p + ((h₀ * Real.exp (-t) : ℝ) : ℂ) • V) ≤ c_h⁻¹ * (t - s) := by
  have hΔ_pos : 0 < t - s := sub_pos.mpr hst
  let φ_aff : ℝ → ℝ := fun u => h₀ * Real.exp (-(s + u * (t - s)))
  let τ : ℝ → Cn n := fun u => p + (φ_aff u : ℂ) • V
  have hτ_real : τ = fun u => p + φ_aff u • V := rfl
  have hτ0 : τ 0 = p + ((h₀ * Real.exp (-s) : ℝ) : ℂ) • V := by
    change p + ((h₀ * Real.exp (-(s + 0 * (t - s))) : ℝ) : ℂ) • V = _
    have heq : -(s + 0 * (t - s)) = -s := by ring
    rw [heq]
  have hτ1 : τ 1 = p + ((h₀ * Real.exp (-t) : ℝ) : ℂ) • V := by
    change p + ((h₀ * Real.exp (-(s + 1 * (t - s))) : ℝ) : ℂ) • V = _
    have heq : -(s + 1 * (t - s)) = -t := by ring
    rw [heq]
  have hφ_bounds : ∀ u ∈ Icc (0 : ℝ) 1, 0 < φ_aff u ∧ φ_aff u ≤ h₀ := by
    intro u hu
    have hr_nn : 0 ≤ s + u * (t - s) := add_nonneg hs (mul_nonneg hu.1 hΔ_pos.le)
    refine ⟨mul_pos hh₀ (Real.exp_pos _), ?_⟩
    exact mul_le_of_le_one_right hh₀.le (Real.exp_le_one_iff.mpr (by linarith))
  have hτ_mem : ∀ u ∈ Icc (0 : ℝ) 1, τ u ∈ Ω :=
    fun u hu => (hchart (φ_aff u) (hφ_bounds u hu).1 (hφ_bounds u hu).2).1
  have hτ_bdist : ∀ u ∈ Icc (0 : ℝ) 1, c_h * φ_aff u ≤ bdist Ω (τ u) :=
    fun u hu => (hchart (φ_aff u) (hφ_bounds u hu).1 (hφ_bounds u hu).2).2.1
  let K : ℝ≥0 := ⟨h₀ * (t - s), mul_nonneg hh₀.le hΔ_pos.le⟩
  have hK_coe : (K : ℝ) = h₀ * (t - s) := rfl
  have hτ_lip : LipschitzOnWith K τ (Icc 0 1) := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u hu v hv
    wlog huv : u ≤ v generalizing u v
    · rw [dist_comm, dist_comm u v]
      exact this v hv u hu (le_of_not_ge huv)
    let a : ℝ := s + u * (t - s)
    let b : ℝ := s + v * (t - s)
    have ha_nn : 0 ≤ a := add_nonneg hs (mul_nonneg hu.1 hΔ_pos.le)
    have hba_eq : b - a = (t - s) * (v - u) := by dsimp [a, b]; ring
    have hba_nn : 0 ≤ b - a := by
      rw [hba_eq]
      exact mul_nonneg hΔ_pos.le (sub_nonneg.mpr huv)
    have hexp_a_le : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_b_le : Real.exp (-b) ≤ Real.exp (-a) := Real.exp_le_exp.mpr (by linarith)
    have hexp_split : Real.exp (-b) = Real.exp (-a) * Real.exp (-(b - a)) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have hexp_one : 1 - Real.exp (-(b - a)) ≤ b - a := by
      linarith [Real.add_one_le_exp (-(b - a))]
    have hexp_diff : Real.exp (-a) - Real.exp (-b) ≤ (t - s) * (v - u) := by
      calc Real.exp (-a) - Real.exp (-b)
          = Real.exp (-a) * (1 - Real.exp (-(b - a))) := by rw [hexp_split]; ring
        _ ≤ Real.exp (-a) * (b - a) :=
            mul_le_mul_of_nonneg_left hexp_one (Real.exp_pos (-a)).le
        _ ≤ 1 * (b - a) := mul_le_mul_of_nonneg_right hexp_a_le hba_nn
        _ = (t - s) * (v - u) := by rw [one_mul, hba_eq]
    have hφ_nn : 0 ≤ φ_aff u - φ_aff v := by
      change 0 ≤ h₀ * Real.exp (-a) - h₀ * Real.exp (-b)
      nlinarith
    have hφ_le : φ_aff u - φ_aff v ≤ (K : ℝ) * dist u v := by
      have hdist_uv : dist u v = v - u := by
        rw [Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
      rw [hK_coe, hdist_uv]
      change h₀ * Real.exp (-a) - h₀ * Real.exp (-b) ≤ h₀ * (t - s) * (v - u)
      nlinarith
    have hsub_τ : τ u - τ v = ((φ_aff u - φ_aff v : ℝ) : ℂ) • V := by
      dsimp [τ]
      rw [add_sub_add_left_eq_sub, ← sub_smul]
    calc dist (τ u) (τ v)
        = ‖τ u - τ v‖ := dist_eq_norm _ _
      _ = ‖((φ_aff u - φ_aff v : ℝ) : ℂ) • V‖ := by rw [hsub_τ]
      _ = |φ_aff u - φ_aff v| := by
          rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hV, mul_one]
      _ = φ_aff u - φ_aff v := abs_of_nonneg hφ_nn
      _ ≤ (K : ℝ) * dist u v := hφ_le
  have hτ_deriv_norm : ∀ u : ℝ, ‖deriv τ u‖ = (t - s) * φ_aff u := by
    intro u
    have hd_lin : HasDerivAt (fun x : ℝ => -(s + x * (t - s))) (-(t - s)) u := by
      have h1 : HasDerivAt (fun x : ℝ => x * (t - s)) (t - s) u := by
        simpa using (hasDerivAt_id u).mul_const (t - s)
      exact (h1.const_add s).neg
    have hd_φ : HasDerivAt φ_aff (h₀ * (Real.exp (-(s + u * (t - s))) * (-(t - s)))) u :=
      (hd_lin.exp).const_mul h₀
    have hd_τ : HasDerivAt τ ((h₀ * (Real.exp (-(s + u * (t - s))) * (-(t - s)))) • V) u := by
      rw [hτ_real]
      exact (hd_φ.smul_const V).const_add p
    rw [hd_τ.deriv, norm_smul, Real.norm_eq_abs, hV, mul_one]
    have heq : h₀ * (Real.exp (-(s + u * (t - s))) * (-(t - s))) = -((t - s) * φ_aff u) := by
      dsimp [φ_aff]
      ring
    have hpos : 0 < (t - s) * φ_aff u := mul_pos hΔ_pos (mul_pos hh₀ (Real.exp_pos _))
    rw [heq, abs_neg, abs_of_pos hpos]
  let M : ℝ := c_h⁻¹ * (t - s)
  have hM_nn : 0 ≤ M := mul_nonneg (inv_nonneg.mpr hch_pos.le) hΔ_pos.le
  have hadm : IsAdmissibleCurve Ω
      (p + ((h₀ * Real.exp (-s) : ℝ) : ℂ) • V)
      (p + ((h₀ * Real.exp (-t) : ℝ) : ℂ) • V)
      (fun u => τ (clampUnit u)) :=
    isAdmissibleCurve_comp_clampUnit hτ_lip hτ0 hτ1 hτ_mem
  have hlen_le : gaugeLength (kobayashiRoyden Ω) (fun u => τ (clampUnit u)) ≤
      ENNReal.ofReal M := by
    rw [gaugeLength_comp_clampUnit]
    unfold gaugeLength
    have hae : ∀ᵐ u ∂volume.restrict (Icc (0 : ℝ) 1),
        ENNReal.ofReal (kobayashiRoyden Ω (τ u) (deriv τ u)) ≤ ENNReal.ofReal M := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun u hu => ENNReal.ofReal_le_ofReal ?_
      have hu_mem : τ u ∈ Ω := hτ_mem u hu
      have hφ_pos : 0 < φ_aff u := (hφ_bounds u hu).1
      have hbd_pos : 0 < bdist Ω (τ u) := bdist_pos_of_isBounded hn hc.isOpen hb hu_mem
      have hch_φ_pos : 0 < c_h * φ_aff u := mul_pos hch_pos hφ_pos
      calc kobayashiRoyden Ω (τ u) (deriv τ u)
          ≤ ‖deriv τ u‖ / bdist Ω (τ u) :=
            kobayashiRoyden_le_div_of_ball_subset hbd_pos
              (ball_bdist_subset_of_isOpen hc.isOpen hu_mem) (deriv τ u)
        _ ≤ ‖deriv τ u‖ / (c_h * φ_aff u) :=
            div_le_div_of_nonneg_left (norm_nonneg _) hch_φ_pos (hτ_bdist u hu)
        _ = ((t - s) * φ_aff u) / (c_h * φ_aff u) := by rw [hτ_deriv_norm u]
        _ = M := by
            dsimp [M]
            field_simp [hch_pos.ne', hφ_pos.ne']
    calc ∫⁻ u in Icc (0 : ℝ) 1, ENNReal.ofReal (kobayashiRoyden Ω (τ u) (deriv τ u))
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal M := lintegral_mono_ae hae
      _ = ENNReal.ofReal M := by simp [Real.volume_Icc]
  exact integratedDist_le_of_isAdmissibleCurve hadm hM_nn hlen_le

private lemma continuousOn_dist_from {α : Type*} [TopologicalSpace α]
    {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S) (htop : InducesTopologyOn d S)
    {o : α} (ho : o ∈ S) : ContinuousOn (d o) S := by
  intro x hx
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin, (inducesTopologyOn_iff.mp htop x hx).1 ε hε] with y hy hdxy
  rw [Real.dist_eq, hm.symm ho hy, hm.symm ho hx, abs_sub_comm]
  exact (hm.abs_sub_le hx hy ho).trans_lt hdxy

private lemma exists_dist_le_of_isCompact {α : Type*} [TopologicalSpace α]
    {d : α → α → ℝ} {S : Set α} (hm : IsMetricOn d S) (htop : InducesTopologyOn d S)
    {o : α} (ho : o ∈ S) {K : Set α} (hK : IsCompact K) (hKS : K ⊆ S) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ w ∈ K, d o w ≤ M := by
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · exact ⟨0, le_rfl, fun _ hw => False.elim hw⟩
  · obtain ⟨w₀, hw₀, hmax⟩ :=
      hK.exists_isMaxOn hKne ((continuousOn_dist_from hm htop ho).mono hKS)
    exact ⟨d o w₀, hm.nonneg ho (hKS hw₀), fun w hw => hmax hw⟩

private lemma ray_apply_log_div {n : ℕ} (p V : Cn n) {h₀ h : ℝ} (hh₀ : 0 < h₀) (hh : 0 < h) :
    p + ((h₀ * Real.exp (-Real.log (h₀ / h)) : ℝ) : ℂ) • V = p + (h : ℂ) • V := by
  have heq : h₀ * Real.exp (-Real.log (h₀ / h)) = h := by
    rw [Real.exp_neg, Real.exp_log (div_pos hh₀ hh), inv_div, mul_div_cancel₀ _ hh₀.ne']
  rw [heq]

end Aux

/-- [lem:inward] **Lemma 6.5, Part 1** (Uniform quasi-geodesicity of inward vertical rays `(6.10)`).
On a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 1`), for any height parameters `h₀ > 0` and
`c_h ∈ (0, 1]`, there exist quasi-geodesic constants `lam ≥ 1` and `beta ≥ 0` (independent of `p`
and `V`) such that whenever a boundary point `p` and inward unit vector `V` (`‖V‖ = 1`) satisfy the
chart height estimate `c_h * h ≤ bdist Ω (p + h V) ≤ h` inside `Ω` for `0 < h ≤ h₀`, the inward
curve `σ_p(t) = p + (h₀ * exp (-t)) V` (`t ≥ 0`) is a `(lam, beta)`-quasi-geodesic for
`kobayashiDist Ω` on `[0, T]` for every `T ≥ 0`. -/
theorem lem_6_5_quasi {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (h₀ c_h : ℝ) (hh₀ : 0 < h₀) (hch_pos : 0 < c_h) (hch_le : c_h ≤ 1) :
    ∃ lam beta : ℝ, 1 ≤ lam ∧ 0 ≤ beta ∧
      ∀ (p V : Cn n), ‖V‖ = 1 →
        (∀ h : ℝ, 0 < h → h ≤ h₀ →
          p + (h : ℂ) • V ∈ Ω ∧
          c_h * h ≤ bdist Ω (p + (h : ℂ) • V) ∧
          bdist Ω (p + (h : ℂ) • V) ≤ h) →
        ∀ T : ℝ, 0 ≤ T →
          IsQuasiGeodesicFor (kobayashiDist Ω) Ω lam beta
            (fun t : ℝ => p + ((h₀ * Real.exp (-t) : ℝ) : ℂ) • V) 0 T := by
  have hm : IsMetricOn (kobayashiDist Ω) Ω := (lem_2_4_2 Ω hb hc).2.1
  let lam : ℝ := max 4 c_h⁻¹
  let beta : ℝ := (1 / 4 : ℝ) * Real.log (c_h⁻¹)
  have hlam_four : 4 ≤ lam := le_max_left 4 c_h⁻¹
  have hlam_ge : 1 ≤ lam := by linarith
  have hch_inv_le_lam : c_h⁻¹ ≤ lam := le_max_right 4 c_h⁻¹
  have hlam_inv_le : lam⁻¹ ≤ 1 / 4 := by
    have h := inv_anti₀ (by norm_num : (0 : ℝ) < 4) hlam_four
    simpa [one_div] using h
  have hch_inv_ge : 1 ≤ c_h⁻¹ := (one_le_inv₀ hch_pos).mpr hch_le
  have hbeta_nn : 0 ≤ beta := mul_nonneg (by norm_num) (Real.log_nonneg hch_inv_ge)
  refine ⟨lam, beta, hlam_ge, hbeta_nn, ?_⟩
  intro p V hV hchart T hT
  let σ : ℝ → Cn n := fun t => p + ((h₀ * Real.exp (-t) : ℝ) : ℂ) • V
  have hσ_ray : ∀ t : ℝ, 0 ≤ t →
      σ t ∈ Ω ∧
      c_h * (h₀ * Real.exp (-t)) ≤ bdist Ω (σ t) ∧
      bdist Ω (σ t) ≤ h₀ * Real.exp (-t) := by
    intro t ht
    have hh_pos : 0 < h₀ * Real.exp (-t) := mul_pos hh₀ (Real.exp_pos (-t))
    have hh_le : h₀ * Real.exp (-t) ≤ h₀ :=
      mul_le_of_le_one_right hh₀.le (Real.exp_le_one_iff.mpr (by linarith))
    exact hchart (h₀ * Real.exp (-t)) hh_pos hh_le
  have hmem : ∀ t ∈ Set.Icc 0 T, σ t ∈ Ω := fun t ht => (hσ_ray t ht.1).1
  refine ⟨hT, hlam_ge, hbeta_nn, hmem, ?_⟩
  intro s hs t ht
  wlog hst : s ≤ t generalizing s t
  · rw [abs_sub_comm, hm.symm (hmem s hs) (hmem t ht)]
    exact this t ht s hs (le_of_not_ge hst)
  have h_abs : |s - t| = t - s := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  rw [h_abs]
  refine ⟨?_, ?_⟩
  · -- Lower bound `lam⁻¹ * (t - s) - beta ≤ kobayashiDist Ω (σ s) (σ t)`.
    have hlam_step : lam⁻¹ * (t - s) ≤ (1 / 4 : ℝ) * (t - s) :=
      mul_le_mul_of_nonneg_right hlam_inv_le (sub_nonneg.mpr hst)
    rcases le_or_gt 1 (c_h * Real.exp (t - s)) with hcase | hcase
    · have hs_ray := hσ_ray s hs.1
      have ht_ray := hσ_ray t ht.1
      have hbd_t_pos : 0 < bdist Ω (σ t) := bdist_pos_of_isBounded hn hc.isOpen hb ht_ray.1
      have hht_pos : 0 < h₀ * Real.exp (-t) := mul_pos hh₀ (Real.exp_pos (-t))
      have hrat_eq : (c_h * (h₀ * Real.exp (-s))) / (h₀ * Real.exp (-t)) =
          c_h * Real.exp (t - s) := by
        have heq : t - s = -s - (-t) := by ring
        rw [heq, Real.exp_sub]
        field_simp [hh₀.ne', (Real.exp_pos (-t)).ne']
      have hrat_le : c_h * Real.exp (t - s) ≤ bdist Ω (σ s) / bdist Ω (σ t) := by
        rw [← hrat_eq]
        calc (c_h * (h₀ * Real.exp (-s))) / (h₀ * Real.exp (-t))
            ≤ bdist Ω (σ s) / (h₀ * Real.exp (-t)) :=
              div_le_div_of_nonneg_right hs_ray.2.1 hht_pos.le
          _ ≤ bdist Ω (σ s) / bdist Ω (σ t) :=
              div_le_div_of_nonneg_left (bdist_nonneg Ω (σ s)) hbd_t_pos ht_ray.2.2
      have hlog_lhs : Real.log (c_h * Real.exp (t - s)) = Real.log c_h + (t - s) := by
        rw [Real.log_mul hch_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
      have hbeta_eq : beta = -(1 / 4 : ℝ) * Real.log c_h := by
        dsimp [beta]
        rw [Real.log_inv]
        ring
      have hlog_le : Real.log c_h + (t - s) ≤
          |Real.log (bdist Ω (σ s) / bdist Ω (σ t))| := by
        rw [← hlog_lhs]
        exact (Real.log_le_log (zero_lt_one.trans_le hcase) hrat_le).trans (le_abs_self _)
      have hq := quarter_abs_log_bdist_le_kobayashiDist hn hb hc hs_ray.1 ht_ray.1
      linarith
    · have hexp_lt : Real.exp (t - s) < c_h⁻¹ := by
        rwa [← one_div, lt_div_iff₀' hch_pos]
      have hts_lt : t - s < Real.log (c_h⁻¹) := by
        have h := Real.log_lt_log (Real.exp_pos (t - s)) hexp_lt
        rwa [Real.log_exp] at h
      have hneg : (1 / 4 : ℝ) * (t - s) - beta < 0 := by
        dsimp [beta]
        linarith
      linarith [kobayashiDist_nonneg Ω (σ s) (σ t)]
  · -- Upper bound `kobayashiDist Ω (σ s) (σ t) ≤ lam * (t - s) + beta`.
    rcases eq_or_lt_of_le hst with rfl | hlt
    · rw [sub_self, mul_zero, zero_add, kobayashiDist_self (hmem s hs)]
      exact hbeta_nn
    · have h_up := inward_ray_dist_le hn hb hc hh₀ hch_pos hV hchart hs.1 hlt
      calc kobayashiDist Ω (σ s) (σ t)
          ≤ c_h⁻¹ * (t - s) := h_up
        _ ≤ lam * (t - s) := mul_le_mul_of_nonneg_right hch_inv_le_lam (sub_nonneg.mpr hst)
        _ ≤ lam * (t - s) + beta := le_add_of_nonneg_right hbeta_nn

/-- [lem:inward] **Lemma 6.5, Part 2** (Logarithmic upper bound `(6.3)` for `kobayashiDist`).
On a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 1`) with Lipschitz boundary, for every `o ∈ Ω` and
`R > max 1 (3 * Metric.diam Ω)`, there exist `A ≥ 0` and `B > 0` such that
`kobayashiDist Ω o z ≤ A + B * log (R / bdist Ω z)` for all `z ∈ Ω`. -/
theorem lem_6_5_log_upper {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) (hL : HasLipschitzBoundary Ω)
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
      ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨N, c, V, φ, P, r_small, r_big, h₀, c_h, C₁, s₀, L_lip, K_comp,
    _, _, hh₀, _, hch_pos, hch_le, _, hs₀, hK_comp, hK_sub,
    _, hcharts, hpair⟩ := lem_6_4 hn Ω hc.isDomain hb hL
  obtain ⟨lam, beta, hlam_ge, hbeta_nn, hquasi⟩ :=
    lem_6_5_quasi hn Ω hb hc h₀ c_h hh₀ hch_pos hch_le
  obtain ⟨hprop, hgeo⟩ := lem_2_4_2 Ω hb hc
  have hm : IsMetricOn (kobayashiDist Ω) Ω := hgeo.1
  let δ₀ : ℝ := min (s₀ / 3) h₀
  have hδ₀_pos : 0 < δ₀ := lt_min (by linarith) hh₀
  let K_far : Set (Cn n) := closure Ω ∩ {z : Cn n | δ₀ ≤ bdist Ω z}
  have hK_far_comp : IsCompact K_far :=
    hb.isCompact_closure.inter_right (isClosed_le continuous_const (continuous_bdist Ω))
  have hK_far_sub : K_far ⊆ Ω := by
    rintro z ⟨hz_cl, hz_bd⟩
    change δ₀ ≤ bdist Ω z at hz_bd
    by_contra hz_not
    have hz_fr : z ∈ frontier Ω := by
      rw [frontier, hc.isOpen.interior_eq]
      exact ⟨hz_cl, hz_not⟩
    have h0 : bdist Ω z = 0 := bdist_eq_zero_of_mem_frontier hz_fr
    linarith
  let K_all : Set (Cn n) := K_far ∪ K_comp
  obtain ⟨M₀, hM₀_nn, hM₀⟩ := exists_dist_le_of_isCompact hm hprop.1 ho
    (hK_far_comp.union hK_comp) (Set.union_subset hK_far_sub hK_sub)
  have hR_gt_one : 1 < R := (le_max_left 1 (3 * Metric.diam Ω)).trans_lt hR
  have hR_gt_diam : 3 * Metric.diam Ω < R := (le_max_right 1 (3 * Metric.diam Ω)).trans_lt hR
  have hR_pos : 0 < R := zero_lt_one.trans hR_gt_one
  have hlam_pos : 0 < lam := zero_lt_one.trans_le hlam_ge
  let A : ℝ := M₀ + beta + lam * max 0 (Real.log (h₀ / R))
  let B : ℝ := lam
  have hA_nn : 0 ≤ A :=
    add_nonneg (add_nonneg hM₀_nn hbeta_nn) (mul_nonneg hlam_pos.le (le_max_left 0 _))
  refine ⟨A, B, hA_nn, hlam_pos, ?_⟩
  intro z hz
  have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hc.isOpen hb hz
  have hbd_diam : bdist Ω z ≤ Metric.diam Ω :=
    bdist_le_diam_of_isBounded hn hc.nonempty hb (subset_closure hz)
  have hR_div_gt : 1 < R / bdist Ω z := (one_lt_div hbd_pos).mpr (by linarith)
  have hlog_pos : 0 < Real.log (R / bdist Ω z) := Real.log_pos hR_div_gt
  rcases le_or_gt δ₀ (bdist Ω z) with hfar | hnear
  · have hz_all : z ∈ K_all := Or.inl ⟨subset_closure hz, hfar⟩
    have hd_le : kobayashiDist Ω o z ≤ M₀ := hM₀ z hz_all
    have h1 : 0 ≤ lam * max 0 (Real.log (h₀ / R)) := mul_nonneg hlam_pos.le (le_max_left 0 _)
    have h2 : 0 ≤ B * Real.log (R / bdist Ω z) := mul_nonneg hlam_pos.le hlog_pos.le
    dsimp [A, B]
    linarith
  · have hbd_lt_s : bdist Ω z < s₀ / 3 := hnear.trans_le (min_le_left _ _)
    have hsep : boundarySep Ω z z < s₀ := by
      unfold boundarySep
      rw [sub_self, norm_zero]
      linarith
    obtain ⟨i, p_z, _, t_z, _, hpz_P, _, htz_pos, htz_lt, _, _, hz_eq, _, _, _, _⟩ :=
      hpair z hz z hz hsep
    obtain ⟨_, hVi_norm, _, _, _, _, _, hPi_K, hPi_lift⟩ := hcharts i
    have hbd_le_tz : bdist Ω z ≤ t_z := by
      have := (hPi_lift p_z hpz_P t_z htz_pos htz_lt.le).2.2
      rwa [← hz_eq] at this
    let T_z : ℝ := Real.log (h₀ / t_z)
    have hTz_nn : 0 ≤ T_z := Real.log_nonneg ((one_le_div htz_pos).mpr htz_lt.le)
    let σ_z : ℝ → Cn n := fun t => p_z + ((h₀ * Real.exp (-t) : ℝ) : ℂ) • V i
    have hσ0_eq : σ_z 0 = p_z + (h₀ : ℂ) • V i := by simp [σ_z]
    have hσTz_eq : σ_z T_z = z :=
      (ray_apply_log_div p_z (V i) hh₀ htz_pos).trans hz_eq.symm
    have hw₀_K : σ_z 0 ∈ K_comp := by
      rw [hσ0_eq]
      exact hPi_K p_z hpz_P
    have hw₀_Ω : σ_z 0 ∈ Ω := hK_sub hw₀_K
    have hw₀_dist : kobayashiDist Ω o (σ_z 0) ≤ M₀ := hM₀ (σ_z 0) (Or.inr hw₀_K)
    have hqg := hquasi p_z (V i) hVi_norm (hPi_lift p_z hpz_P) T_z hTz_nn
    have hray_dist : kobayashiDist Ω (σ_z 0) z ≤ lam * T_z + beta := by
      have hhi := (hqg.2.2.2.2 0 ⟨le_rfl, hTz_nn⟩ T_z ⟨hTz_nn, le_rfl⟩).2
      change kobayashiDist Ω (σ_z 0) (σ_z T_z) ≤ lam * |0 - T_z| + beta at hhi
      rw [hσTz_eq, zero_sub, abs_neg, abs_of_nonneg hTz_nn] at hhi
      exact hhi
    have hTz_le : T_z ≤ Real.log (h₀ / R) + Real.log (R / bdist Ω z) := by
      have hdiv_le : h₀ / t_z ≤ h₀ / bdist Ω z :=
        div_le_div_of_nonneg_left hh₀.le hbd_pos hbd_le_tz
      have hprod : (h₀ / R) * (R / bdist Ω z) = h₀ / bdist Ω z :=
        div_mul_div_cancel₀ hR_pos.ne'
      calc T_z
          ≤ Real.log (h₀ / bdist Ω z) := Real.log_le_log (div_pos hh₀ htz_pos) hdiv_le
        _ = Real.log ((h₀ / R) * (R / bdist Ω z)) := by rw [hprod]
        _ = Real.log (h₀ / R) + Real.log (R / bdist Ω z) :=
            Real.log_mul (div_pos hh₀ hR_pos).ne' (div_pos hR_pos hbd_pos).ne'
    have htri : kobayashiDist Ω o z ≤ kobayashiDist Ω o (σ_z 0) + kobayashiDist Ω (σ_z 0) z :=
      hm.triangle ho hw₀_Ω hz
    have hmax_le : Real.log (h₀ / R) ≤ max 0 (Real.log (h₀ / R)) := le_max_right 0 _
    have hlam_Tz : lam * T_z ≤
        lam * max 0 (Real.log (h₀ / R)) + lam * Real.log (R / bdist Ω z) := by
      calc lam * T_z
          ≤ lam * (Real.log (h₀ / R) + Real.log (R / bdist Ω z)) :=
            mul_le_mul_of_nonneg_left hTz_le hlam_pos.le
        _ ≤ lam * (max 0 (Real.log (h₀ / R)) + Real.log (R / bdist Ω z)) :=
            mul_le_mul_of_nonneg_left (add_le_add hmax_le le_rfl) hlam_pos.le
        _ = lam * max 0 (Real.log (h₀ / R)) + lam * Real.log (R / bdist Ω z) := mul_add _ _ _
    dsimp [A, B]
    linarith

/-- [lem:inward] **Lemma 6.5, Part 3** (Uniform distance from inward curves to geodesics `[o, x]`).
Let `Ω ⋐ ℂⁿ` (`n ≥ 1`) be a bounded `ℂ`-convex domain such that `(Ω, kobayashiDist Ω)` is Gromov
hyperbolic, and fix `o ∈ Ω`, chart parameters `h₀ > 0`, `c_h ∈ (0, 1]`, and a compact subset
`K_comp ⊆ Ω` containing the height-`h₀` endpoints `p + h₀ V`. Then there exists `K₀ ≥ 0` (uniform
over all smaller-chart points `p` and unit vectors `V` satisfying `(6.7)` with `p + h₀ V ∈ K_comp`)
such that for every `0 < t_x ≤ h₀`, every `h ∈ [t_x, h₀]`, and every `kobayashiDist Ω`-geodesic
segment `γ` from `o` to `x = p + t_x V`, `p + h V` lies within `kobayashiDist Ω`-distance `K₀` of
some point on `γ`. -/
theorem lem_6_5_fellow {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (o : Cn n) (ho : o ∈ Ω)
    (h₀ c_h : ℝ) (hh₀ : 0 < h₀) (hch_pos : 0 < c_h) (hch_le : c_h ≤ 1)
    (K_comp : Set (Cn n)) (hK_comp : IsCompact K_comp) (hK_sub : K_comp ⊆ Ω) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧
      ∀ (p V : Cn n), ‖V‖ = 1 → p + (h₀ : ℂ) • V ∈ K_comp →
        (∀ h : ℝ, 0 < h → h ≤ h₀ →
          p + (h : ℂ) • V ∈ Ω ∧
          c_h * h ≤ bdist Ω (p + (h : ℂ) • V) ∧
          bdist Ω (p + (h : ℂ) • V) ≤ h) →
        ∀ t_x : ℝ, 0 < t_x → t_x ≤ h₀ →
        ∀ h : ℝ, t_x ≤ h → h ≤ h₀ →
        ∀ γ : ℝ → Cn n, IsGeodesicSegmentFor (kobayashiDist Ω) Ω γ o (p + (t_x : ℂ) • V) →
          ∃ s ∈ Set.Icc 0 (kobayashiDist Ω o (p + (t_x : ℂ) • V)),
            kobayashiDist Ω (p + (h : ℂ) • V) (γ s) ≤ K₀ := by
  let d := kobayashiDist Ω
  obtain ⟨hprop, _⟩ := lem_2_4_2 Ω hb hc
  have hm : IsMetricOn d Ω := hG.isMetricOn
  obtain ⟨L₀, hL₀_nn, hL₀⟩ := exists_dist_le_of_isCompact hm hprop.1 ho hK_comp hK_sub
  obtain ⟨lam, beta, hlam_ge, hbeta_nn, hquasi⟩ :=
    lem_6_5_quasi hn Ω hb hc h₀ c_h hh₀ hch_pos hch_le
  obtain ⟨D₀, hD₀_nn, hWZ⟩ :=
    Cited.wangZimmer_quadrilaterals Ω d hG lam beta hlam_ge hbeta_nn
  refine ⟨D₀ + L₀, add_nonneg hD₀_nn hL₀_nn, ?_⟩
  intro p V hV hw₀_K hchart t_x htx_pos htx_le h htx_h hh_le γ hγ
  let w₀ : Cn n := p + (h₀ : ℂ) • V
  let x : Cn n := p + (t_x : ℂ) • V
  let z_h : Cn n := p + (h : ℂ) • V
  have hw₀_Ω : w₀ ∈ Ω := hK_sub hw₀_K
  have hx_Ω : x ∈ Ω := (hchart t_x htx_pos htx_le).1
  have hh_pos : 0 < h := htx_pos.trans_le htx_h
  have hzh_Ω : z_h ∈ Ω := (hchart h hh_pos hh_le).1
  have hd_ox_nn : 0 ≤ d o x := hm.nonneg ho hx_Ω
  let T_x : ℝ := Real.log (h₀ / t_x)
  have hTx_nn : 0 ≤ T_x := Real.log_nonneg ((one_le_div htx_pos).mpr htx_le)
  let σ_p : ℝ → Cn n := fun t => p + ((h₀ * Real.exp (-t) : ℝ) : ℂ) • V
  have hqg₁ : IsQuasiGeodesicFor d Ω lam beta σ_p 0 T_x :=
    hquasi p V hV hchart T_x hTx_nn
  have hqg₂ : IsQuasiGeodesicFor d Ω lam beta (fun _ => x) 0 0 := by
    refine ⟨le_rfl, hlam_ge, hbeta_nn, fun _ _ => hx_Ω, ?_⟩
    intro u hu v hv
    have hu0 : u = 0 := le_antisymm hu.2 hu.1
    have hv0 : v = 0 := le_antisymm hv.2 hv.1
    subst hu0 hv0
    rw [hm.self hx_Ω]
    simp [hbeta_nn]
  have hqg₃ : IsQuasiGeodesicFor d Ω lam beta (fun t => γ (0 + d o x - t)) 0 (d o x) :=
    ((hγ.isQuasiGeodesicFor hm ho hx_Ω).reverse).mono_params hlam_ge hbeta_nn
  obtain ⟨α_geo, hα_geo⟩ := hG.isGeodesicFor.2 o ho w₀ hw₀_Ω
  have hqg₄ : IsQuasiGeodesicFor d Ω lam beta α_geo 0 (d o w₀) :=
    (hα_geo.isQuasiGeodesicFor hm ho hw₀_Ω).mono_params hlam_ge hbeta_nn
  have hquad : IsQuasiGeodesicQuadFor d Ω lam beta
      σ_p (fun _ => x) (fun t => γ (0 + d o x - t)) α_geo
      0 T_x 0 0 0 (d o x) 0 (d o w₀) := by
    refine ⟨hqg₁, hqg₂, hqg₃, hqg₄, ?_, ?_, ?_, ?_⟩
    · exact ray_apply_log_div p V hh₀ htx_pos
    · change x = γ (0 + d o x - 0)
      rw [zero_add, sub_zero]
      exact hγ.2.1.symm
    · simp [hγ.1, hα_geo.1]
    · have hσ0 : σ_p 0 = w₀ := by
        change p + ((h₀ * Real.exp (-0) : ℝ) : ℂ) • V = p + (h₀ : ℂ) • V
        rw [neg_zero, Real.exp_zero, mul_one]
      exact hα_geo.2.1.trans hσ0.symm
  let t_h : ℝ := Real.log (h₀ / h)
  have hth_mem : t_h ∈ Set.Icc 0 T_x := by
    refine ⟨Real.log_nonneg ((one_le_div hh_pos).mpr hh_le), ?_⟩
    exact Real.log_le_log (div_pos hh₀ hh_pos)
      (div_le_div_of_nonneg_left hh₀.le htx_pos htx_h)
  have hσ_th : σ_p t_h = z_h := ray_apply_log_div p V hh₀ hh_pos
  rcases hWZ _ _ _ _ _ _ _ _ _ _ _ _ hquad t_h hth_mem with
    ⟨_, _, hs₂⟩ | ⟨u, hu, hs₃⟩ | ⟨u, hu, hs₄⟩
  · refine ⟨d o x, ⟨hd_ox_nn, le_rfl⟩, ?_⟩
    rw [hσ_th] at hs₂
    rw [hγ.2.1]
    linarith
  · refine ⟨0 + d o x - u, ⟨by linarith [hu.2], by linarith [hu.1]⟩, ?_⟩
    rw [hσ_th] at hs₃
    linarith
  · refine ⟨0, ⟨le_rfl, hd_ox_nn⟩, ?_⟩
    rw [hσ_th] at hs₄
    have hαu_Ω : α_geo u ∈ Ω := hα_geo.2.2.1 u hu
    have hαu_dist : d o (α_geo u) = u := hα_geo.dist_start hu
    have hw₀_le : d o w₀ ≤ L₀ := hL₀ w₀ hw₀_K
    have htri : d z_h o ≤ d z_h (α_geo u) + d (α_geo u) o := hm.triangle hzh_Ω hαu_Ω ho
    rw [hm.symm hαu_Ω ho] at htri
    rw [hγ.1]
    linarith [hu.2]

/-- [lem:inward] **Lemma 6.5** (Inward curves, logarithmic upper bound, and geodesic fellowship).
Let `Ω ⋐ ℂⁿ` (`n ≥ 1`) be a bounded `ℂ`-convex domain with Lipschitz boundary.
1. For chart constants `h₀ > 0` and `c_h ∈ (0, 1]` as in Lemma 6.4, the inward vertical curves
 `σ_p(t) = p + h₀ exp(-t) V` (`t ≥ 0`) over chart points `p` satisfying `(6.7)` are
 `kobayashiDist Ω` quasi-geodesics with uniform constants `(lam, beta)` independent of `p` and `V`.
2. For every `o ∈ Ω` and `R > max 1 (3 * Metric.diam Ω)`, there exist `A ≥ 0` and `B > 0` such that
 `kobayashiDist Ω o z ≤ A + B * log (R / bdist Ω z)` for all `z ∈ Ω`.
3. If `(Ω, kobayashiDist Ω)` is Gromov hyperbolic, then for every `o ∈ Ω`, `h₀ > 0`,
 `c_h ∈ (0, 1]`, and compact `K_comp ⊆ Ω` containing the height-`h₀` points `p + h₀ V`, there
 exists `K₀ ≥ 0` such that for every `x = p + t_x V` with `0 < t_x ≤ h₀` and every
 `t_x ≤ h ≤ h₀`, `p + h V` has `kobayashiDist Ω`-distance at most `K₀` from any geodesic segment
 joining `o` to `x`.

Encoding notes:
- Constant dependency: `(lam, beta)` are chosen before `(p, V, T)`; `(A, B)` are chosen after
 `(o, R)` and before `z`; `K₀` is chosen after `(o, h₀, c_h, K_comp)` and before `(p, V, t_x, h, γ)`.
- Multi-part split: conjunction of `lem_6_5_quasi`, `lem_6_5_log_upper`, and `lem_6_5_fellow`. -/
theorem lem_6_5 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) (hL : HasLipschitzBoundary Ω) :
    (∀ (h₀ c_h : ℝ), 0 < h₀ → 0 < c_h → c_h ≤ 1 →
      ∃ lam beta : ℝ, 1 ≤ lam ∧ 0 ≤ beta ∧
        ∀ (p V : Cn n), ‖V‖ = 1 →
          (∀ h : ℝ, 0 < h → h ≤ h₀ →
            p + (h : ℂ) • V ∈ Ω ∧
            c_h * h ≤ bdist Ω (p + (h : ℂ) • V) ∧
            bdist Ω (p + (h : ℂ) • V) ≤ h) →
          ∀ T : ℝ, 0 ≤ T →
            IsQuasiGeodesicFor (kobayashiDist Ω) Ω lam beta
              (fun t : ℝ => p + ((h₀ * Real.exp (-t) : ℝ) : ℂ) • V) 0 T) ∧
    (∀ o ∈ Ω, ∀ R : ℝ, max 1 (3 * Metric.diam Ω) < R →
      ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
        ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) ∧
    (IsGromovHyperbolicFor (kobayashiDist Ω) Ω →
      ∀ o ∈ Ω, ∀ (h₀ c_h : ℝ), 0 < h₀ → 0 < c_h → c_h ≤ 1 →
        ∀ K_comp : Set (Cn n), IsCompact K_comp → K_comp ⊆ Ω →
          ∃ K₀ : ℝ, 0 ≤ K₀ ∧
            ∀ (p V : Cn n), ‖V‖ = 1 → p + (h₀ : ℂ) • V ∈ K_comp →
              (∀ h : ℝ, 0 < h → h ≤ h₀ →
                p + (h : ℂ) • V ∈ Ω ∧
                c_h * h ≤ bdist Ω (p + (h : ℂ) • V) ∧
                bdist Ω (p + (h : ℂ) • V) ≤ h) →
              ∀ t_x : ℝ, 0 < t_x → t_x ≤ h₀ →
              ∀ h : ℝ, t_x ≤ h → h ≤ h₀ →
              ∀ γ : ℝ → Cn n, IsGeodesicSegmentFor (kobayashiDist Ω) Ω γ o (p + (t_x : ℂ) • V) →
                ∃ s ∈ Set.Icc 0 (kobayashiDist Ω o (p + (t_x : ℂ) • V)),
                  kobayashiDist Ω (p + (h : ℂ) • V) (γ s) ≤ K₀) :=
  ⟨fun h₀ c_h hh₀ hch_pos hch_le => lem_6_5_quasi hn Ω hb hc h₀ c_h hh₀ hch_pos hch_le,
   fun o ho R hR => lem_6_5_log_upper hn Ω hb hc hL o ho R hR,
   fun hG o ho h₀ c_h hh₀ hch_pos hch_le K_comp hK_comp hK_sub =>
     lem_6_5_fellow hn Ω hb hc hG o ho h₀ c_h hh₀ hch_pos hch_le K_comp hK_comp hK_sub⟩

end CConvexGromov.Paper
