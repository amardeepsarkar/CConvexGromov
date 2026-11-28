import CConvexGromov.Standard.Restriction.HardyMain
import CConvexGromov.Standard.Restriction.Split
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.API.Domains

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Restriction / zero extension: bounded Lipschitz domains

For a bounded open set `D ⊂ ℂⁿ` (`n ≥ 1`) with Lipschitz boundary and `0 < s < 1/2`,
`∫_D |F|² W_D ≤ C (∫ |F|² + ∬ |F(x+z) - F(x)|² ‖z‖^{-(2n+2s)})` for every measurable `F`, where
`W_D(x) = ∫_{x + z ∉ D} ‖z‖^{-(2n+2s)} dz`.
-/

namespace CConvexGromov.Standard.Restriction

open CConvexGromov MeasureTheory
open scoped ENNReal NNReal

variable {n : ℕ}

/-- `W_D(x) ≤ C dist(x, Dᶜ)^{-2s}`. -/
theorem Wfun_le_infDist (n : ℕ) {s : ℝ} (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : Set (Cn n)) (x : Cn n), 0 < Metric.infDist x Dᶜ →
      Wfun D s x ≤ ENNReal.ofReal (C * Metric.infDist x Dᶜ ^ (-(2 * s))) := by
  obtain ⟨C, hC, hT⟩ := lintegral_kern_tail n hs
  refine ⟨C, hC, fun D x hδ => ?_⟩
  refine (lintegral_mono fun z => ?_).trans (hT _ hδ)
  refine Set.indicator_le_indicator_of_subset ?_ (fun _ => zero_le) z
  intro w hw
  have hw' : x + w ∈ Dᶜ := hw
  have h1 := Metric.infDist_le_dist_of_mem (x := x) hw'
  rwa [dist_self_add_right] at h1

/-- The height above the graph of `g` in the direction `e`, measured from `p`. -/
noncomputable def chartH (e p : Cn n) (g : Cn n → ℝ) (x : Cn n) : ℝ :=
  (inner ℂ e (x - p)).re - g x

lemma chartH_measurable (e p : Cn n) {g : Cn n → ℝ} {K : ℝ≥0} (hg : LipschitzWith K g) :
    Measurable (chartH e p g) := by
  have hgc : Continuous g := hg.continuous
  have hc : Continuous (chartH e p g) := by
    unfold chartH
    fun_prop
  exact hc.measurable

lemma chartH_lipschitz {e : Cn n} (he : ‖e‖ = 1) (p : Cn n) {g : Cn n → ℝ} {K : ℝ≥0}
    (hg : LipschitzWith K g) (x y : Cn n) :
    |chartH e p g x - chartH e p g y| ≤ ((K : ℝ) + 3) * ‖x - y‖ := by
  unfold chartH
  have h1 : (inner ℂ e (x - p)).re - (inner ℂ e (y - p)).re = (inner ℂ e (x - y)).re := by
    rw [← Complex.sub_re, ← inner_sub_right]
    have hxy : x - p - (y - p) = x - y := by abel
    rw [hxy]
  have h2 : |(inner ℂ e (x - y)).re| ≤ ‖x - y‖ :=
    (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans (by rw [he, one_mul]))
  have h3 : |g x - g y| ≤ K * ‖x - y‖ := by
    have := hg.dist_le_mul x y
    rwa [Real.dist_eq, dist_eq_norm] at this
  have hrw : (inner ℂ e (x - p)).re - g x - ((inner ℂ e (y - p)).re - g y) =
      (inner ℂ e (x - y)).re - (g x - g y) := by
    rw [← h1]
    ring
  rw [hrw]
  have h4 := abs_sub (inner ℂ e (x - y)).re (g x - g y)
  nlinarith [norm_nonneg (x - y)]

lemma chartH_add_smul {e : Cn n} (he : ‖e‖ = 1) (p : Cn n) {g : Cn n → ℝ}
    (hinv : ∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • e) = g x) (x : Cn n) (t : ℝ) :
    chartH e p g (x + t • e) = chartH e p g x + t := by
  unfold chartH
  have hsm : t • e = (t : ℂ) • e := (Complex.coe_smul t e).symm
  have hxp : x + (t : ℂ) • e - p = (x - p) + (t : ℂ) • e := by abel
  rw [hsm, hinv x t, hxp, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he]
  simp
  ring

/-- **Hardy-type bound for the weight `W_D` on a bounded Lipschitz domain.** -/
theorem lintegral_Wfun_le (hn : 1 ≤ n) {D : Set (Cn n)} (hb : Bornology.IsBounded D)
    (hDo : IsOpen D) (hL : HasLipschitzBoundary D) {s : ℝ} (hs : 0 < s ∧ s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : Cn n → ℂ, Measurable F →
      ∫⁻ x in D, ‖F x‖ₑ ^ 2 * Wfun D s x ≤
        ENNReal.ofReal C * ((∫⁻ x, ‖F x‖ₑ ^ 2) + gagl s F) := by
  have hs0 := hs.1
  obtain ⟨r, K, hr, hchart⟩ := hL.exists_uniform_chart hb
  have hdata : ∀ p ∈ frontier D, ∃ (e : Cn n) (g : Cn n → ℝ), ‖e‖ = 1 ∧ LipschitzWith K g ∧
      (∀ (x : Cn n) (t : ℝ), g (x + (t : ℂ) • e) = g x) ∧
      ∀ x ∈ Metric.ball p r, x ∈ D ↔ g x < (inner ℂ e (x - p)).re := by
    intro p hp
    obtain ⟨e, -, he, g, hg, hinv, hmem⟩ := hchart p hp
    exact ⟨e, g, he, hg, hinv, hmem⟩
  choose! eOf gOf heOf hgOf hinvOf hmemOf using hdata
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Cn n)
  have hcomp : IsCompact (frontier D) :=
    (isCompact_closedBall (0 : Cn n) R).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hR Metric.isClosed_closedBall))
  have hne : D ≠ Set.univ := by
    intro hD
    have hmem : ((|R| + 1) • EuclideanSpace.single (⟨0, hn⟩ : Fin n) (1 : ℂ) : Cn n) ∈ D := by
      rw [hD]
      exact Set.mem_univ _
    have h1 := hR hmem
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, EuclideanSpace.norm_single, norm_one,
      mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)] at h1
    linarith [le_abs_self R]
  have hDcne : (Dᶜ : Set (Cn n)).Nonempty := Set.nonempty_compl.mpr hne
  obtain ⟨t, ht_fr, ht_cov⟩ := hcomp.elim_nhds_subcover (fun p => Metric.ball p (r / 8))
    (fun p _ => Metric.ball_mem_nhds p (by positivity))
  obtain ⟨CT, hCT, hW⟩ := Wfun_le_infDist n hs0
  have hKnn : (0 : ℝ) ≤ K := K.coe_nonneg
  have hLr : (3 : ℝ) ≤ (K : ℝ) + 3 := by linarith
  have hLrpos : (0 : ℝ) < (K : ℝ) + 3 := by linarith
  obtain ⟨CH, hCH, hH⟩ := hardy_graph n hs hLr
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = CT * (r / 8) ^ (-(2 * s)) := ⟨_, rfl⟩
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℝ, c1 = CT * ((K : ℝ) + 3) ^ (2 * s) := ⟨_, rfl⟩
  have hc0pos : 0 < c0 := by rw [hc0]; positivity
  have hc1pos : 0 < c1 := by rw [hc1]; positivity
  have hCpos : 0 < c0 + (t.card : ℝ) * (c1 * CH) := by positivity
  refine ⟨c0 + (t.card : ℝ) * (c1 * CH), hCpos, fun F hF => ?_⟩
  have hφ : Measurable fun x : Cn n => ‖F x‖ₑ ^ 2 := hF.enorm.pow_const 2
  have hDm : MeasurableSet D := hDo.measurableSet
  -- pointwise bound of the weight
  have hpt : ∀ x ∈ D, ‖F x‖ₑ ^ 2 * Wfun D s x ≤ ENNReal.ofReal c0 * ‖F x‖ₑ ^ 2 +
      ∑ p ∈ t, {x | 0 < chartH (eOf p) p (gOf p) x}.indicator
        (fun x => ENNReal.ofReal c1 *
          (‖F x‖ₑ ^ 2 * ENNReal.ofReal (chartH (eOf p) p (gOf p) x ^ (-(2 * s))))) x := by
    intro x hx
    have hδ : 0 < Metric.infDist x Dᶜ :=
      (hDo.isClosed_compl.notMem_iff_infDist_pos hDcne).mp (fun hc => hc hx)
    obtain ⟨y, hyfr, hyd⟩ := exists_mem_frontier_infDist_compl_eq_dist hx hne
    have hWx := hW D x hδ
    by_cases hcase : r / 8 ≤ Metric.infDist x Dᶜ
    · have h1 : Metric.infDist x Dᶜ ^ (-(2 * s)) ≤ (r / 8) ^ (-(2 * s)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hcase (by linarith)
      have h2 : Wfun D s x ≤ ENNReal.ofReal c0 := by
        rw [hc0]
        exact hWx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left h1 hCT.le))
      calc ‖F x‖ₑ ^ 2 * Wfun D s x ≤ ‖F x‖ₑ ^ 2 * ENNReal.ofReal c0 := mul_le_mul' le_rfl h2
        _ = ENNReal.ofReal c0 * ‖F x‖ₑ ^ 2 := mul_comm _ _
        _ ≤ _ := le_self_add
    · rw [not_le] at hcase
      obtain ⟨p, hpt, hyp⟩ := Set.mem_iUnion₂.mp (ht_cov hyfr)
      have hp : p ∈ frontier D := ht_fr p hpt
      have hyp' : dist y p < r / 8 := hyp
      have hxy : dist x y < r / 8 := by rw [← hyd]; exact hcase
      have hxball : x ∈ Metric.ball p r := by
        rw [Metric.mem_ball]
        linarith [dist_triangle x y p]
      have hyball : y ∈ Metric.ball p r := by
        rw [Metric.mem_ball]
        linarith
      have hHx : 0 < chartH (eOf p) p (gOf p) x := by
        have := (hmemOf p hp x hxball).mp hx
        unfold chartH
        linarith
      have hynot : y ∉ D := by
        rw [hDo.frontier_eq] at hyfr
        exact hyfr.2
      have hHy : chartH (eOf p) p (gOf p) y ≤ 0 := by
        have := fun hh => hynot ((hmemOf p hp y hyball).mpr hh)
        unfold chartH
        linarith [not_lt.mp this]
      have hlip := chartH_lipschitz (heOf p hp) p (hgOf p hp) x y
      have hle : chartH (eOf p) p (gOf p) x ≤ ((K : ℝ) + 3) * Metric.infDist x Dᶜ := by
        rw [hyd, dist_eq_norm]
        linarith [(abs_le.mp hlip).2]
      have hdiv : chartH (eOf p) p (gOf p) x / ((K : ℝ) + 3) ≤ Metric.infDist x Dᶜ := by
        rw [div_le_iff₀ hLrpos]
        linarith
      have h1 : Metric.infDist x Dᶜ ^ (-(2 * s)) ≤
          chartH (eOf p) p (gOf p) x ^ (-(2 * s)) * ((K : ℝ) + 3) ^ (2 * s) := by
        calc Metric.infDist x Dᶜ ^ (-(2 * s))
            ≤ (chartH (eOf p) p (gOf p) x / ((K : ℝ) + 3)) ^ (-(2 * s)) :=
              Real.rpow_le_rpow_of_nonpos (div_pos hHx hLrpos) hdiv (by linarith)
          _ = chartH (eOf p) p (gOf p) x ^ (-(2 * s)) * ((K : ℝ) + 3) ^ (2 * s) := by
              rw [Real.div_rpow hHx.le hLrpos.le, Real.rpow_neg hLrpos.le, div_inv_eq_mul]
      have h2 : Wfun D s x ≤ ENNReal.ofReal c1 *
          ENNReal.ofReal (chartH (eOf p) p (gOf p) x ^ (-(2 * s))) := by
        rw [← ENNReal.ofReal_mul hc1pos.le, hc1]
        refine hWx.trans (ENNReal.ofReal_le_ofReal ?_)
        calc CT * Metric.infDist x Dᶜ ^ (-(2 * s))
            ≤ CT * (chartH (eOf p) p (gOf p) x ^ (-(2 * s)) * ((K : ℝ) + 3) ^ (2 * s)) :=
              mul_le_mul_of_nonneg_left h1 hCT.le
          _ = CT * ((K : ℝ) + 3) ^ (2 * s) * chartH (eOf p) p (gOf p) x ^ (-(2 * s)) := by ring
      have hmemS : x ∈ {x | 0 < chartH (eOf p) p (gOf p) x} := hHx
      calc ‖F x‖ₑ ^ 2 * Wfun D s x
          ≤ ‖F x‖ₑ ^ 2 * (ENNReal.ofReal c1 *
              ENNReal.ofReal (chartH (eOf p) p (gOf p) x ^ (-(2 * s)))) :=
            mul_le_mul' le_rfl h2
        _ = {x | 0 < chartH (eOf p) p (gOf p) x}.indicator
              (fun x => ENNReal.ofReal c1 *
                (‖F x‖ₑ ^ 2 * ENNReal.ofReal (chartH (eOf p) p (gOf p) x ^ (-(2 * s))))) x := by
            rw [Set.indicator_of_mem hmemS]
            ring
        _ ≤ ∑ p ∈ t, {x | 0 < chartH (eOf p) p (gOf p) x}.indicator
              (fun x => ENNReal.ofReal c1 *
                (‖F x‖ₑ ^ 2 * ENNReal.ofReal (chartH (eOf p) p (gOf p) x ^ (-(2 * s))))) x :=
            Finset.single_le_sum
              (f := fun p => {x | 0 < chartH (eOf p) p (gOf p) x}.indicator
                (fun x => ENNReal.ofReal c1 *
                  (‖F x‖ₑ ^ 2 * ENNReal.ofReal (chartH (eOf p) p (gOf p) x ^ (-(2 * s))))) x)
              (fun _ _ => zero_le) hpt
        _ ≤ _ := le_add_self
  -- each chart term
  have hHm : ∀ p ∈ t, Measurable (chartH (eOf p) p (gOf p)) := fun p hpt =>
    chartH_measurable (eOf p) p (hgOf p (ht_fr p hpt))
  have hSm : ∀ p ∈ t, MeasurableSet {x | 0 < chartH (eOf p) p (gOf p) x} := fun p hpt =>
    measurableSet_lt measurable_const (hHm p hpt)
  have hterm_m : ∀ p ∈ t, Measurable fun x : Cn n => ENNReal.ofReal c1 *
      (‖F x‖ₑ ^ 2 * ENNReal.ofReal (chartH (eOf p) p (gOf p) x ^ (-(2 * s)))) := fun p hpt =>
    (hφ.mul ((hHm p hpt).pow_const _).ennreal_ofReal).const_mul _
  have hterm : ∀ p ∈ t, ∫⁻ x, {x | 0 < chartH (eOf p) p (gOf p) x}.indicator
      (fun x => ENNReal.ofReal c1 *
        (‖F x‖ₑ ^ 2 * ENNReal.ofReal (chartH (eOf p) p (gOf p) x ^ (-(2 * s))))) x ≤
      ENNReal.ofReal c1 * (ENNReal.ofReal CH * ((∫⁻ x, ‖F x‖ₑ ^ 2) + gagl s F)) := by
    intro p hpt
    have hp : p ∈ frontier D := ht_fr p hpt
    rw [lintegral_indicator (hSm p hpt), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact mul_le_mul' le_rfl
      (hH (chartH (eOf p) p (gOf p)) (eOf p) (hHm p hpt) (heOf p hp)
        (chartH_lipschitz (heOf p hp) p (hgOf p hp))
        (chartH_add_smul (heOf p hp) p (hinvOf p hp)) F hF)
  have hofC : ENNReal.ofReal (c0 + (t.card : ℝ) * (c1 * CH)) =
      ENNReal.ofReal c0 + (t.card : ℝ≥0∞) * (ENNReal.ofReal c1 * ENNReal.ofReal CH) := by
    rw [ENNReal.ofReal_add hc0pos.le (by positivity), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_natCast, ENNReal.ofReal_mul hc1pos.le]
  calc ∫⁻ x in D, ‖F x‖ₑ ^ 2 * Wfun D s x
      ≤ ∫⁻ x in D, (ENNReal.ofReal c0 * ‖F x‖ₑ ^ 2 +
          ∑ p ∈ t, {x | 0 < chartH (eOf p) p (gOf p) x}.indicator
            (fun x => ENNReal.ofReal c1 *
              (‖F x‖ₑ ^ 2 * ENNReal.ofReal (chartH (eOf p) p (gOf p) x ^ (-(2 * s))))) x) :=
        setLIntegral_mono' hDm hpt
    _ ≤ ∫⁻ x, (ENNReal.ofReal c0 * ‖F x‖ₑ ^ 2 +
          ∑ p ∈ t, {x | 0 < chartH (eOf p) p (gOf p) x}.indicator
            (fun x => ENNReal.ofReal c1 *
              (‖F x‖ₑ ^ 2 * ENNReal.ofReal (chartH (eOf p) p (gOf p) x ^ (-(2 * s))))) x) :=
        setLIntegral_le_lintegral _ _
    _ = ENNReal.ofReal c0 * (∫⁻ x, ‖F x‖ₑ ^ 2) +
          ∑ p ∈ t, ∫⁻ x, {x | 0 < chartH (eOf p) p (gOf p) x}.indicator
            (fun x => ENNReal.ofReal c1 *
              (‖F x‖ₑ ^ 2 * ENNReal.ofReal (chartH (eOf p) p (gOf p) x ^ (-(2 * s))))) x := by
        rw [lintegral_add_left (hφ.const_mul _),
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_finsetSum _ (fun p hpt => (hterm_m p hpt).indicator (hSm p hpt))]
    _ ≤ ENNReal.ofReal c0 * (∫⁻ x, ‖F x‖ₑ ^ 2) +
          ∑ _p ∈ t, ENNReal.ofReal c1 *
            (ENNReal.ofReal CH * ((∫⁻ x, ‖F x‖ₑ ^ 2) + gagl s F)) :=
        add_le_add le_rfl (Finset.sum_le_sum hterm)
    _ ≤ ENNReal.ofReal c0 * ((∫⁻ x, ‖F x‖ₑ ^ 2) + gagl s F) +
          ∑ _p ∈ t, ENNReal.ofReal c1 *
            (ENNReal.ofReal CH * ((∫⁻ x, ‖F x‖ₑ ^ 2) + gagl s F)) :=
        add_le_add (mul_le_mul' le_rfl le_self_add) le_rfl
    _ = ENNReal.ofReal (c0 + (t.card : ℝ) * (c1 * CH)) *
          ((∫⁻ x, ‖F x‖ₑ ^ 2) + gagl s F) := by
        rw [hofC, Finset.sum_const, nsmul_eq_mul]
        ring

end CConvexGromov.Standard.Restriction

