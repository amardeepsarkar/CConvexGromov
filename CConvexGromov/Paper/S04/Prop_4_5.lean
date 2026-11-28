import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.SignedDistance
import CConvexGromov.Paper.S02.Lem_2_6
import CConvexGromov.Paper.S04.Lem_4_3
import CConvexGromov.Paper.S04.Lem_4_4
import Mathlib.Topology.Order.IntermediateValue

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 4, Proposition 4.5: Two-depth contraction

Paper, §4.1 (`[prop:two-depth]`): uniform two-depth contraction `(4.8)` of `planeRadius` and
normal exponential expansion `(4.9)` of `collarTransverseGauge` with exponent `1 / M_k(Ω)`.
-/

namespace CConvexGromov.Paper

open CConvexGromov Set
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### 1. Isometric frames and `planeRadius` characterization -/

private lemma exists_isometry_onto_submodule {n k : ℕ} (V : Submodule ℂ (Cn n))
    (hfin : Module.finrank ℂ V = k) :
    ∃ E : Cn k →L[ℂ] Cn n, Isometry E ∧
      (∀ ζ : Cn k, E ζ ∈ V) ∧
      (∀ ζ : Cn k, ‖E ζ‖ = ‖ζ‖) ∧
      (∀ w ∈ V, ∃ ζ : Cn k, E ζ = w ∧ ‖ζ‖ = ‖w‖) := by
  let b : OrthonormalBasis (Fin k) ℂ V :=
    (stdOrthonormalBasis ℂ V).reindex (finCongr hfin)
  let embLI : Cn k →ₗᵢ[ℂ] Cn n :=
    V.subtypeₗᵢ.comp b.repr.symm.toLinearIsometry
  let E : Cn k →L[ℂ] Cn n := embLI.toContinuousLinearMap
  refine ⟨E, embLI.isometry, fun ζ => (b.repr.symm ζ).2, fun ζ => embLI.norm_map ζ, ?_⟩
  intro w hw
  refine ⟨b.repr ⟨w, hw⟩, ?_, ?_⟩
  · change ((b.repr.symm (b.repr ⟨w, hw⟩) : V) : Cn n) = w
    rw [b.repr.symm_apply_apply]
  · rw [b.repr.norm_map]
    rfl

private lemma planeRadius_eq_sSup_isometry {n k : ℕ} (Ω : Set (Cn n)) (z : Cn n)
    (V : Submodule ℂ (Cn n)) (E : Cn k →L[ℂ] Cn n)
    (hEV : ∀ ζ : Cn k, E ζ ∈ V) (hEnorm : ∀ ζ : Cn k, ‖E ζ‖ = ‖ζ‖)
    (hsurj : ∀ w ∈ V, ∃ ζ : Cn k, E ζ = w ∧ ‖ζ‖ = ‖w‖) :
    planeRadius Ω z V = sSup {R : ℝ | 0 < R ∧ ∀ ζ : Cn k, ‖ζ‖ < R → z + E ζ ∈ Ω} := by
  unfold planeRadius
  congr 1
  ext R
  refine and_congr_right fun _ => ⟨fun h ζ hζ => ?_, fun h w hwV hw => ?_⟩
  · exact h (E ζ) (hEV ζ) (by rwa [hEnorm])
  · obtain ⟨ζ, rfl, hnorm⟩ := hsurj w hwV
    exact h ζ (by rwa [hnorm])

private lemma bddAbove_planeRadius_isometry_set {n k : ℕ} (hk1 : 1 ≤ k) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) {z : Cn n} (hz : z ∈ Ω)
    (E : Cn k →L[ℂ] Cn n) (hEnorm : ∀ ζ : Cn k, ‖E ζ‖ = ‖ζ‖) :
    BddAbove {R : ℝ | 0 < R ∧ ∀ ζ : Cn k, ‖ζ‖ < R → z + E ζ ∈ Ω} := by
  refine ⟨Metric.diam Ω + 1, ?_⟩
  rintro R ⟨_, hR⟩
  by_contra! hgt
  let e₀ : Cn k := EuclideanSpace.single ⟨0, by omega⟩ 1
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let s : ℝ := Metric.diam Ω + 1 / 2
  have hs_pos : 0 < s := by
    have : 0 ≤ Metric.diam Ω := Metric.diam_nonneg
    dsimp [s]; positivity
  let ζ₀ : Cn k := s • e₀
  have hζ₀ : ‖ζ₀‖ = s := by
    dsimp [ζ₀]
    rw [norm_smul, Real.norm_of_nonneg hs_pos.le, he₀, mul_one]
  have hlt : ‖ζ₀‖ < R := by rw [hζ₀]; dsimp [s]; linarith
  have hw : z + E ζ₀ ∈ Ω := hR ζ₀ hlt
  have hdist := Metric.dist_le_diam_of_mem hb hz hw
  rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hEnorm, hζ₀] at hdist
  dsimp [s] at hdist
  linarith

private lemma bdist_mem_planeRadius_isometry_set {n k : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {z : Cn n} (hz : z ∈ Ω)
    (E : Cn k →L[ℂ] Cn n) (hEnorm : ∀ ζ : Cn k, ‖E ζ‖ = ‖ζ‖) :
    bdist Ω z ∈ {R : ℝ | 0 < R ∧ ∀ ζ : Cn k, ‖ζ‖ < R → z + E ζ ∈ Ω} := by
  refine ⟨bdist_pos_of_isBounded hn hΩ hb hz, fun ζ hζ => ?_⟩
  apply ball_bdist_subset_of_isOpen hΩ hz
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hEnorm]
  exact hζ

/-! ### 2. Inverse of the majorant polynomial and slice maximum helpers -/

private lemma poly_zero_eval {M : ℕ} (a : Fin M → ℝ) :
    (∑ j : Fin M, a j * (0 : ℝ) ^ (j.1 + 1)) = 0 := by
  apply Finset.sum_eq_zero
  intro j _
  rw [zero_pow (by omega), mul_zero]

private lemma poly_strictMonoOn_nonneg {M : ℕ} (a : Fin M → ℝ)
    (ha : ∀ j : Fin M, 0 ≤ a j) (hapos : 0 < ∑ j : Fin M, a j)
    {x y : ℝ} (hx : 0 ≤ x) (hxy : x < y) :
    ∑ j : Fin M, a j * x ^ (j.1 + 1) < ∑ j : Fin M, a j * y ^ (j.1 + 1) := by
  have hex : ∃ j₀ : Fin M, 0 < a j₀ := by
    by_contra! h
    have hle : ∑ j : Fin M, a j ≤ 0 := Finset.sum_nonpos (fun j _ => h j)
    linarith
  obtain ⟨j₀, hj₀⟩ := hex
  apply Finset.sum_lt_sum
  · intro j _
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hxy.le (j.1 + 1)) (ha j)
  · exact ⟨j₀, Finset.mem_univ j₀,
      mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hxy hx (by omega)) hj₀⟩

private lemma le_of_poly_le_nonneg {M : ℕ} (a : Fin M → ℝ)
    (ha : ∀ j : Fin M, 0 ≤ a j) (hapos : 0 < ∑ j : Fin M, a j)
    {x y : ℝ} (hy : 0 ≤ y)
    (hJ : ∑ j : Fin M, a j * x ^ (j.1 + 1) ≤ ∑ j : Fin M, a j * y ^ (j.1 + 1)) :
    x ≤ y := by
  by_contra! hlt
  have hJlt := poly_strictMonoOn_nonneg a ha hapos hy hlt
  linarith

private lemma lt_of_poly_lt_nonneg {M : ℕ} (a : Fin M → ℝ)
    (ha : ∀ j : Fin M, 0 ≤ a j) (hapos : 0 < ∑ j : Fin M, a j)
    {x y : ℝ} (hy : 0 ≤ y)
    (hJ : ∑ j : Fin M, a j * x ^ (j.1 + 1) < ∑ j : Fin M, a j * y ^ (j.1 + 1)) :
    x < y := by
  by_contra! hle
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact lt_irrefl _ hJ
  · have hJlt := poly_strictMonoOn_nonneg a ha hapos hy hlt
    linarith

private lemma pow_le_pow_of_le_one_nat {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {m n : ℕ} (hmn : m ≤ n) : c ^ n ≤ c ^ m := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    rw [pow_succ]
    calc c ^ k * c ≤ c ^ k * 1 := mul_le_mul_of_nonneg_left hc1 (pow_nonneg hc0 k)
      _ = c ^ k := mul_one _
      _ ≤ c ^ m := ih

private lemma le_pow_succ_of_one_le_real {b : ℝ} (hb : 1 ≤ b) (k : ℕ) :
    b ≤ b ^ (k + 1) := by
  have hb0 : 0 ≤ b := by linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    calc b ≤ b ^ (k + 1) := ih
      _ = b ^ (k + 1) * 1 := (mul_one _).symm
      _ ≤ b ^ (k + 1) * b := mul_le_mul_of_nonneg_left hb (pow_nonneg hb0 (k + 1))

private lemma exists_poly_inv_point {M : ℕ} (a : Fin M → ℝ)
    (ha : ∀ j : Fin M, 0 ≤ a j) (hapos : 0 < ∑ j : Fin M, a j)
    {s : ℝ} (hs : 0 ≤ s) :
    ∃ x : ℝ, 0 ≤ x ∧ (∑ j : Fin M, a j * x ^ (j.1 + 1)) = s := by
  let J : ℝ → ℝ := fun R => ∑ j : Fin M, a j * R ^ (j.1 + 1)
  have hJ_cont : Continuous J :=
    continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_pow (j.1 + 1))
  let S_a : ℝ := ∑ j : Fin M, a j
  let B : ℝ := max 1 (s / S_a)
  have hB1 : 1 ≤ B := le_max_left _ _
  have hB0 : 0 ≤ B := zero_le_one.trans hB1
  have hs_le : s ≤ J B := by
    have hsB : s ≤ S_a * B := by
      have hdiv : s / S_a ≤ B := le_max_right _ _
      calc s = S_a * (s / S_a) := (mul_div_cancel₀ s hapos.ne').symm
        _ ≤ S_a * B := mul_le_mul_of_nonneg_left hdiv hapos.le
    have hSB : S_a * B ≤ J B := by
      dsimp [S_a, J]
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      exact mul_le_mul_of_nonneg_left (le_pow_succ_of_one_le_real hB1 j.1) (ha j)
    exact hsB.trans hSB
  have hJ0 : J 0 = 0 := poly_zero_eval a
  have hmem : s ∈ Set.Icc (J 0) (J B) := ⟨by rw [hJ0]; exact hs, hs_le⟩
  obtain ⟨x, ⟨hx0, _⟩, hJx⟩ := intermediate_value_Icc hB0 hJ_cont.continuousOn hmem
  exact ⟨x, hx0, hJx⟩

private lemma exists_poly_inv_fn {M : ℕ} (a : Fin M → ℝ)
    (ha : ∀ j : Fin M, 0 ≤ a j) (hapos : 0 < ∑ j : Fin M, a j) :
    ∃ σ : ℝ → ℝ,
      (∀ s : ℝ, 0 ≤ s → 0 ≤ σ s) ∧
      (∀ s : ℝ, 0 ≤ s → (∑ j : Fin M, a j * (σ s) ^ (j.1 + 1)) = s) ∧
      (∀ s : ℝ, 0 < s → 0 < σ s) ∧
      (∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → σ s₁ ≤ σ s₂) := by
  have hex : ∀ s : ℝ, ∃ x : ℝ, 0 ≤ s →
      0 ≤ x ∧ (∑ j : Fin M, a j * x ^ (j.1 + 1)) = s := by
    intro s
    by_cases hs : 0 ≤ s
    · obtain ⟨x, hx0, hJx⟩ := exists_poly_inv_point a ha hapos hs
      exact ⟨x, fun _ => ⟨hx0, hJx⟩⟩
    · exact ⟨0, fun h => False.elim (hs h)⟩
  choose σ hσ using hex
  have hσ_nn : ∀ s : ℝ, 0 ≤ s → 0 ≤ σ s := fun s hs => (hσ s hs).1
  have hJσ : ∀ s : ℝ, 0 ≤ s → (∑ j : Fin M, a j * (σ s) ^ (j.1 + 1)) = s :=
    fun s hs => (hσ s hs).2
  have hσ_pos : ∀ s : ℝ, 0 < s → 0 < σ s := by
    intro s hs
    rcases eq_or_lt_of_le (hσ_nn s hs.le) with h0 | hpos
    · exfalso
      have hJ := hJσ s hs.le
      rw [← h0, poly_zero_eval a] at hJ
      linarith
    · exact hpos
  have hσ_mono : ∀ s₁ s₂ : ℝ, 0 ≤ s₁ → s₁ ≤ s₂ → σ s₁ ≤ σ s₂ := by
    intro s₁ s₂ hs₁ hs₁₂
    have hs₂ : 0 ≤ s₂ := hs₁.trans hs₁₂
    apply le_of_poly_le_nonneg a ha hapos (hσ_nn s₂ hs₂)
    rw [hJσ s₁ hs₁, hJσ s₂ hs₂]
    exact hs₁₂
  exact ⟨σ, hσ_nn, hJσ, hσ_pos, hσ_mono⟩

private lemma continuousOn_slice_closedBall {n k : ℕ} {f : Cn n → ℝ} {p : Cn n} {Rstar : ℝ}
    (hRstar : 0 < Rstar) (hcd : ContDiffOn ℝ ∞ f (Metric.ball p (2 * Rstar)))
    (E : Cn k →L[ℂ] Cn n) (hEnorm : ∀ ζ : Cn k, ‖E ζ‖ = ‖ζ‖)
    {R : ℝ} (hR_le : R ≤ Rstar) :
    ContinuousOn (fun ζ : Cn k => f (p + E ζ)) (Metric.closedBall 0 R) := by
  refine hcd.continuousOn.comp (continuous_const.add E.continuous).continuousOn ?_
  intro ζ hζ
  have hζ_norm : ‖ζ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
  rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, hEnorm]
  linarith

private lemma apply_le_sSup_closedBall {k : ℕ} {g : Cn k → ℝ} {R : ℝ}
    (hcont : ContinuousOn g (Metric.closedBall 0 R)) {ζ : Cn k} (hζ : ‖ζ‖ ≤ R) :
    g ζ ≤ sSup (g '' Metric.closedBall 0 R) := by
  have : ProperSpace (Cn k) := FiniteDimensional.proper ℂ (Cn k)
  have hcomp : IsCompact (g '' Metric.closedBall 0 R) :=
    (isCompact_closedBall (0 : Cn k) R).image_of_continuousOn hcont
  have hmem : ζ ∈ Metric.closedBall (0 : Cn k) R := by
    rwa [Metric.mem_closedBall, dist_zero_right]
  exact le_csSup hcomp.bddAbove ⟨ζ, hmem, rfl⟩

private lemma sSup_closedBall_le_of_ball {k : ℕ} {g : Cn k → ℝ} {R r : ℝ}
    (hR : 0 < R) (hcont : ContinuousOn g (Metric.closedBall 0 R))
    (hball : ∀ ζ : Cn k, ‖ζ‖ < R → g ζ < r) :
    sSup (g '' Metric.closedBall 0 R) ≤ r := by
  refine csSup_le ⟨g 0, 0, Metric.mem_closedBall_self hR.le, rfl⟩ ?_
  rintro _ ⟨ζ, hζ, rfl⟩
  have hζ_norm : ‖ζ‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hζ
  by_contra! hgt
  let ε : ℝ := g ζ - r
  have hε : 0 < ε := sub_pos.mpr hgt
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousWithinAt_iff.mp (hcont ζ hζ) ε hε
  let θ : ℝ := max 0 (1 - δ / (2 * (R + 1)))
  have hθ_nn : 0 ≤ θ := le_max_left _ _
  have hR1_pos : 0 < 2 * (R + 1) := by positivity
  have hθ_lt1 : θ < 1 := max_lt zero_lt_one (sub_lt_self 1 (div_pos hδ_pos hR1_pos))
  have h1_sub_θ : 1 - θ ≤ δ / (2 * (R + 1)) := by
    have : 1 - δ / (2 * (R + 1)) ≤ θ := le_max_right _ _
    linarith
  let w : Cn k := θ • ζ
  have hw_norm : ‖w‖ < R := by
    dsimp [w]
    rw [norm_smul, Real.norm_of_nonneg hθ_nn]
    calc θ * ‖ζ‖ ≤ θ * R := mul_le_mul_of_nonneg_left hζ_norm hθ_nn
      _ < 1 * R := mul_lt_mul_of_pos_right hθ_lt1 hR
      _ = R := one_mul R
  have hw_cb : w ∈ Metric.closedBall (0 : Cn k) R := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hw_norm.le
  have hw_dist : dist w ζ < δ := by
    dsimp [w]
    have hsub : θ • ζ - ζ = (θ - 1) • ζ := by rw [sub_smul, one_smul]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_neg (by linarith), neg_sub]
    calc (1 - θ) * ‖ζ‖
        ≤ (δ / (2 * (R + 1))) * R :=
          mul_le_mul h1_sub_θ hζ_norm (norm_nonneg ζ) (div_pos hδ_pos hR1_pos).le
      _ ≤ (δ / (2 * (R + 1))) * (R + 1) :=
          mul_le_mul_of_nonneg_left (by linarith) (div_pos hδ_pos hR1_pos).le
      _ = δ / 2 := by field_simp [(by positivity : (R + 1) ≠ 0)]
      _ < δ := half_lt_self hδ_pos
  have hclose : dist (g w) (g ζ) < ε := hδ hw_cb hw_dist
  have hgw_lt : g w < r := hball w hw_norm
  rw [Real.dist_eq] at hclose
  linarith [(abs_lt.mp hclose).1]

/-! ### 3. Passing from `planeRadius` to `truncDirGauge` -/

private lemma exists_submodule_finrank_eq_of_ne_zero_aux {n : ℕ} {v : Cn n} (hv : v ≠ 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k ∧ v ∈ V := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
      intro _
      exact ⟨Submodule.span ℂ {v}, finrank_span_singleton hv, Submodule.mem_span_singleton_self v⟩
  | succ m _ ih =>
      intro hmn
      obtain ⟨V, hfin, hvV⟩ := ih (by omega)
      have hfin_Cn : Module.finrank ℂ (Cn n) = n := by simp [Cn]
      have hV_ne_top : V ≠ ⊤ := by
        rw [ne_eq, Submodule.eq_top_iff_finrank_eq, hfin, hfin_Cn]
        omega
      obtain ⟨x, hx⟩ : ∃ x : Cn n, x ∉ V := by
        by_contra! hall
        apply hV_ne_top
        ext y
        simp [hall y]
      exact ⟨V ⊔ Submodule.span ℂ {x},
        by rw [Submodule.finrank_sup_span_singleton hx, hfin],
        Submodule.mem_sup_left hvV⟩

private lemma bdist_le_planeRadius_and_le_dirRadius_aux {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {z : Cn n} (hz : z ∈ Ω)
    {v : Cn n} (hv : v ≠ 0) {V : Submodule ℂ (Cn n)} (hvV : v ∈ V) :
    bdist Ω z ≤ planeRadius Ω z V ∧ planeRadius Ω z V ≤ dirRadius Ω z v := by
  have hn : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    exact hv (Subsingleton.elim v 0)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
  let SV : Set ℝ := {r : ℝ | 0 < r ∧ ∀ y ∈ V, ‖y‖ < r → z + y ∈ Ω}
  let Sv : Set ℝ := {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ Ω}
  have hsub : SV ⊆ Sv := by
    rintro r ⟨hr, hmem⟩
    refine ⟨hr, fun ζ hζ => hmem ((ζ / (‖v‖ : ℂ)) • v) (V.smul_mem _ hvV) ?_⟩
    rwa [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      div_mul_cancel₀ _ hv_pos.ne']
  have hbdd_v : BddAbove Sv := bddAbove_dirRadius_set_of_isBounded hb hv
  have hbdd_V : BddAbove SV := hbdd_v.mono hsub
  have hbd_mem : bdist Ω z ∈ SV := by
    refine ⟨hbd_pos, fun y _ hy => ball_bdist_subset_of_isOpen hΩ hz ?_⟩
    rwa [Metric.mem_ball, dist_self_add_left]
  exact ⟨le_csSup hbdd_V hbd_mem, csSup_le_csSup hbdd_v ⟨bdist Ω z, hbd_mem⟩ hsub⟩

private lemma truncDirGauge_le_of_planeRadius_le {n k : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {z₁ z₂ : Cn n} (hz₁ : z₁ ∈ Ω) (hz₂ : z₂ ∈ Ω) {A : ℝ} (hA : 0 < A)
    (hplane : ∀ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k →
      planeRadius Ω z₁ V ≤ A * planeRadius Ω z₂ V)
    (w : Cn n) :
    truncDirGauge Ω k z₂ w ≤ A * truncDirGauge Ω k z₁ w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · have hn : 1 ≤ n := hk1.trans hkn
    obtain ⟨V₀, hfin₀, hwV₀⟩ := exists_submodule_finrank_eq_of_ne_zero_aux hw k hk1 hkn
    let T₁ : Set ℝ := {R : ℝ | ∃ V : Submodule ℂ (Cn n),
      Module.finrank ℂ V = k ∧ w ∈ V ∧ R = planeRadius Ω z₁ V}
    let T₂ : Set ℝ := {R : ℝ | ∃ V : Submodule ℂ (Cn n),
      Module.finrank ℂ V = k ∧ w ∈ V ∧ R = planeRadius Ω z₂ V}
    have hbdd₁ : BddAbove T₁ := ⟨dirRadius Ω z₁ w, by
      rintro _ ⟨V, _, hwV, rfl⟩
      exact (bdist_le_planeRadius_and_le_dirRadius_aux hΩ hb hz₁ hw hwV).2⟩
    have hbdd₂ : BddAbove T₂ := ⟨dirRadius Ω z₂ w, by
      rintro _ ⟨V, _, hwV, rfl⟩
      exact (bdist_le_planeRadius_and_le_dirRadius_aux hΩ hb hz₂ hw hwV).2⟩
    have hd₁_pos : 0 < kDirRadius Ω k z₁ w :=
      (bdist_pos_of_isBounded hn hΩ hb hz₁).trans_le
        ((bdist_le_planeRadius_and_le_dirRadius_aux hΩ hb hz₁ hw hwV₀).1.trans
          (le_csSup hbdd₁ ⟨V₀, hfin₀, hwV₀, rfl⟩))
    have hd₂_pos : 0 < kDirRadius Ω k z₂ w :=
      (bdist_pos_of_isBounded hn hΩ hb hz₂).trans_le
        ((bdist_le_planeRadius_and_le_dirRadius_aux hΩ hb hz₂ hw hwV₀).1.trans
          (le_csSup hbdd₂ ⟨V₀, hfin₀, hwV₀, rfl⟩))
    have hk_le : kDirRadius Ω k z₁ w ≤ A * kDirRadius Ω k z₂ w := by
      refine csSup_le ⟨planeRadius Ω z₁ V₀, V₀, hfin₀, hwV₀, rfl⟩ ?_
      rintro _ ⟨V, hfin, hwV, rfl⟩
      calc planeRadius Ω z₁ V
          ≤ A * planeRadius Ω z₂ V := hplane V hfin
        _ ≤ A * kDirRadius Ω k z₂ w :=
          mul_le_mul_of_nonneg_left (le_csSup hbdd₂ ⟨V, hfin, hwV, rfl⟩) hA.le
    rw [truncDirGauge, truncDirGauge, ← mul_div_assoc, div_le_div_iff₀ hd₂_pos hd₁_pos]
    calc ‖w‖ * kDirRadius Ω k z₁ w
        ≤ ‖w‖ * (A * kDirRadius Ω k z₂ w) := mul_le_mul_of_nonneg_left hk_le (norm_nonneg w)
      _ = A * ‖w‖ * kDirRadius Ω k z₂ w := by ring

/-- Plane-radius part `(4.8)` of `[prop:two-depth]`: when `maxPlaneType Ω k < ⊤`, there exist a
depth threshold `r_* > 0` and `C > 0` (chosen before `p`, `V`, `r`, `u`, hence independent of them)
such that `R_Ω(p_r; V) ≤ C (r / u)^{1/M} R_Ω(p_u; V)` for all `p ∈ frontier Ω`, complex `k`-planes
`V`, and `0 < r ≤ u ≤ r_*`, where `M = (maxPlaneType Ω k).toReal`. -/
theorem prop_4_5_radius {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k < ⊤) :
    ∃ rstar C : ℝ, 0 < rstar ∧ 0 < C ∧
      ∀ p ∈ frontier Ω, ∀ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k →
        ∀ r u : ℝ, 0 < r → r ≤ u → u ≤ rstar →
          planeRadius Ω (normalCollarPt Ω p r) V ≤
            C * (r / u) ^ (1 / (maxPlaneType Ω k).toReal) *
              planeRadius Ω (normalCollarPt Ω p u) V := by
  have hn : 1 ≤ n := hk1.trans hkn
  obtain ⟨r_tub, hr_tub, _, _, hray, _⟩ :=
    Cited.signedDist_contDiff hn 2 le_rfl Ω hb hD (by simpa using hs.hasCkBoundary 2)
  obtain ⟨M, Rstar, c₁, c, C_jet, ρ,
      hM1, hM_eq, hRstar, hc₁, hc_pos, hcC, hjet_all⟩ :=
    lem_4_3_jet Ω hb hD hs hcs k hk1 hkn hM
  have hC_jet_pos : 0 < C_jet := hc_pos.trans_le hcC
  have hM_toReal : (maxPlaneType Ω k).toReal = (M : ℝ) := by
    rw [← hM_eq, ENNReal.toReal_natCast]
  set R₁ : ℝ := min Rstar 1
  have hR₁_pos : 0 < R₁ := lt_min hRstar zero_lt_one
  have hR₁_le_Rstar : R₁ ≤ Rstar := min_le_left _ _
  have hR₁_le_one : R₁ ≤ 1 := min_le_right _ _
  have hR₁_pow_pos : 0 < c * (c₁ * R₁ ^ M) :=
    mul_pos hc_pos (mul_pos hc₁ (pow_pos hR₁_pos M))
  set rstar : ℝ := min (R₁ / 2) (min (r_tub / 2) (c * (c₁ * R₁ ^ M) / 2))
  have hrstar_pos : 0 < rstar :=
    lt_min (half_pos hR₁_pos) (lt_min (half_pos hr_tub) (half_pos hR₁_pow_pos))
  set B₁ : ℝ := max 1 (1 / c)
  set B₂ : ℝ := max 1 (2 * C_jet)
  set C_rad : ℝ := 2 * B₁ * B₂
  have hB₁_ge1 : 1 ≤ B₁ := le_max_left _ _
  have hB₂_ge1 : 1 ≤ B₂ := le_max_left _ _
  have hC_rad_pos : 0 < C_rad := by dsimp [C_rad]; positivity
  refine ⟨rstar, C_rad, hrstar_pos, hC_rad_pos, ?_⟩
  intro p hp V hfin r u hr hru hu_le
  have hu : 0 < u := lt_of_lt_of_le hr hru
  obtain ⟨E, hE_iso, hEV, hEnorm, hEsurj⟩ := exists_isometry_onto_submodule V hfin
  obtain ⟨_, hρ_cd, hE_all⟩ := hjet_all p hp
  obtain ⟨hslice, hsum_ge, hF_cmp⟩ := hE_all E hE_iso
  let g : Cn k → ℝ := fun ζ => ρ p (p + E ζ)
  let a : Fin M → ℝ := fun j => ‖iteratedFDeriv ℝ (j.1 + 1) g 0‖
  have ha : ∀ j : Fin M, 0 ≤ a j := fun j => norm_nonneg _
  have hapos : 0 < ∑ j : Fin M, a j := hc₁.trans_le hsum_ge
  obtain ⟨σ, hσ_nn, hJσ, hσ_pos, hσ_mono⟩ := exists_poly_inv_fn a ha hapos
  -- Uniform positive lower bound for `J(R₁)` and `F(R₁)`
  have hJR₁_ge : c₁ * R₁ ^ M ≤ ∑ j : Fin M, a j * R₁ ^ (j.1 + 1) := by
    have h1 : c₁ * R₁ ^ M ≤ (∑ j : Fin M, a j) * R₁ ^ M :=
      mul_le_mul_of_nonneg_right hsum_ge (pow_nonneg hR₁_pos.le M)
    refine h1.trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun j _ => ?_
    have hjM : j.1 + 1 ≤ M := by omega
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one_nat hR₁_pos.le hR₁_le_one hjM) (ha j)
  have hFR₁_ge : c * (c₁ * R₁ ^ M) ≤ sSup (g '' Metric.closedBall 0 R₁) :=
    (mul_le_mul_of_nonneg_left hJR₁_ge hc_pos.le).trans
      (hF_cmp R₁ hR₁_pos hR₁_le_Rstar).1
  -- Two-sided comparison between `planeRadius Ω (normalCollarPt Ω p d) V` and `σ` for `0 < d ≤ rstar`
  have htau_cmp : ∀ d : ℝ, 0 < d → d ≤ rstar →
      σ (d / (2 * C_jet)) ≤ planeRadius Ω (normalCollarPt Ω p d) V ∧
        planeRadius Ω (normalCollarPt Ω p d) V ≤ 2 * σ (d / c) := by
    intro d hd_pos hd_le
    have hd_lt_R₁ : d < R₁ :=
      (hd_le.trans (min_le_left _ _)).trans_lt (half_lt_self hR₁_pos)
    have hd_le_Rstar : d ≤ Rstar := hd_lt_R₁.le.trans hR₁_le_Rstar
    have hd_lt_tub : d < r_tub :=
      (hd_le.trans ((min_le_right _ _).trans (min_le_left _ _))).trans_lt (half_lt_self hr_tub)
    have hd_lt_F1 : d < c * (c₁ * R₁ ^ M) :=
      (hd_le.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
        (half_lt_self hR₁_pow_pos)
    set p_d := normalCollarPt Ω p d
    have hp_d : p_d ∈ Ω := normalCollarPt_mem hD.isOpen hray hp hd_pos hd_lt_tub
    let S_d : Set ℝ := {R : ℝ | 0 < R ∧ ∀ ζ : Cn k, ‖ζ‖ < R → p_d + E ζ ∈ Ω}
    have htau_eq : planeRadius Ω p_d V = sSup S_d :=
      planeRadius_eq_sSup_isometry Ω p_d V E hEV hEnorm hEsurj
    have hbdd_d : BddAbove S_d :=
      bddAbove_planeRadius_isometry_set hk1 hb hp_d E hEnorm
    have hbd_mem_d : bdist Ω p_d ∈ S_d :=
      bdist_mem_planeRadius_isometry_set hn hD.isOpen hb hp_d E hEnorm
    have htau_pos : 0 < planeRadius Ω p_d V := by
      rw [htau_eq]
      exact hbd_mem_d.1.trans_le (le_csSup hbdd_d hbd_mem_d)
    refine ⟨?_, ?_⟩
    · -- Lower bound: `σ (d / (2 * C_jet)) ≤ planeRadius Ω p_d V`
      set s_lo : ℝ := d / (2 * C_jet)
      have hs_lo_pos : 0 < s_lo := div_pos hd_pos (mul_pos two_pos hC_jet_pos)
      set R_lo : ℝ := σ s_lo
      have hR_lo_pos : 0 < R_lo := hσ_pos s_lo hs_lo_pos
      have hJR_lo_lt : ∑ j : Fin M, a j * R_lo ^ (j.1 + 1) <
          ∑ j : Fin M, a j * R₁ ^ (j.1 + 1) := by
        rw [hJσ s_lo hs_lo_pos.le]
        have h1 : d < C_jet * (c₁ * R₁ ^ M) :=
          hd_lt_F1.trans_le (mul_le_mul_of_nonneg_right hcC (mul_pos hc₁ (pow_pos hR₁_pos M)).le)
        have h2 : s_lo < c₁ * R₁ ^ M := by
          dsimp [s_lo]
          rw [div_lt_iff₀ (mul_pos two_pos hC_jet_pos)]
          nlinarith
        exact h2.trans_le hJR₁_ge
      have hR_lo_lt_R₁ : R_lo < R₁ := lt_of_poly_lt_nonneg a ha hapos hR₁_pos.le hJR_lo_lt
      have hR_lo_le_Rstar : R_lo ≤ Rstar := hR_lo_lt_R₁.le.trans hR₁_le_Rstar
      have hcont_lo : ContinuousOn g (Metric.closedBall 0 R_lo) :=
        continuousOn_slice_closedBall hRstar hρ_cd E hEnorm hR_lo_le_Rstar
      have hmem_lo : R_lo ∈ S_d := by
        refine ⟨hR_lo_pos, (hslice d R_lo hd_pos hd_le_Rstar hR_lo_pos hR_lo_le_Rstar).mpr ?_⟩
        intro ζ hζ
        calc g ζ
            ≤ sSup (g '' Metric.closedBall 0 R_lo) :=
              apply_le_sSup_closedBall hcont_lo hζ.le
          _ ≤ C_jet * ∑ j : Fin M, a j * R_lo ^ (j.1 + 1) :=
              (hF_cmp R_lo hR_lo_pos hR_lo_le_Rstar).2
          _ = C_jet * s_lo := by rw [hJσ s_lo hs_lo_pos.le]
          _ = d / 2 := by dsimp [s_lo]; field_simp [hC_jet_pos.ne']
          _ < d := half_lt_self hd_pos
      rw [htau_eq]
      exact le_csSup hbdd_d hmem_lo
    · -- Upper bound: `planeRadius Ω p_d V ≤ 2 * σ (d / c)`
      set R_hi : ℝ := planeRadius Ω p_d V / 2
      have hR_hi_pos : 0 < R_hi := half_pos htau_pos
      have hR_hi_lt_tau : R_hi < planeRadius Ω p_d V := half_lt_self htau_pos
      have hR_hi_slice : ∀ ζ : Cn k, ‖ζ‖ < R_hi → p_d + E ζ ∈ Ω := by
        intro ζ hζ
        rw [htau_eq] at hR_hi_lt_tau
        obtain ⟨R', hR'S, hR'_gt⟩ :=
          (lt_csSup_iff hbdd_d ⟨bdist Ω p_d, hbd_mem_d⟩).mp hR_hi_lt_tau
        exact hR'S.2 ζ (hζ.trans hR'_gt)
      have hR_hi_lt_R₁ : R_hi < R₁ := by
        by_contra! hge
        have hR₁_slice : ∀ ζ : Cn k, ‖ζ‖ < R₁ → p_d + E ζ ∈ Ω :=
          fun ζ hζ => hR_hi_slice ζ (hζ.trans_le hge)
        have hR₁_rho : ∀ ζ : Cn k, ‖ζ‖ < R₁ → g ζ < d :=
          (hslice d R₁ hd_pos hd_le_Rstar hR₁_pos hR₁_le_Rstar).mp hR₁_slice
        have hcont_R₁ : ContinuousOn g (Metric.closedBall 0 R₁) :=
          continuousOn_slice_closedBall hRstar hρ_cd E hEnorm hR₁_le_Rstar
        have hFR₁_le : sSup (g '' Metric.closedBall 0 R₁) ≤ d :=
          sSup_closedBall_le_of_ball hR₁_pos hcont_R₁ hR₁_rho
        linarith
      have hR_hi_le_Rstar : R_hi ≤ Rstar := hR_hi_lt_R₁.le.trans hR₁_le_Rstar
      have hR_hi_rho : ∀ ζ : Cn k, ‖ζ‖ < R_hi → g ζ < d :=
        (hslice d R_hi hd_pos hd_le_Rstar hR_hi_pos hR_hi_le_Rstar).mp hR_hi_slice
      have hcont_hi : ContinuousOn g (Metric.closedBall 0 R_hi) :=
        continuousOn_slice_closedBall hRstar hρ_cd E hEnorm hR_hi_le_Rstar
      have hF_hi_le : sSup (g '' Metric.closedBall 0 R_hi) ≤ d :=
        sSup_closedBall_le_of_ball hR_hi_pos hcont_hi hR_hi_rho
      have hcJ_le : c * (∑ j : Fin M, a j * R_hi ^ (j.1 + 1)) ≤ d :=
        (hF_cmp R_hi hR_hi_pos hR_hi_le_Rstar).1.trans hF_hi_le
      have hdc_nn : 0 ≤ d / c := (div_pos hd_pos hc_pos).le
      have hJ_le : ∑ j : Fin M, a j * R_hi ^ (j.1 + 1) ≤
          ∑ j : Fin M, a j * (σ (d / c)) ^ (j.1 + 1) := by
        rw [hJσ (d / c) hdc_nn, le_div_iff₀' hc_pos]
        exact hcJ_le
      have hR_hi_le_sigma : R_hi ≤ σ (d / c) :=
        le_of_poly_le_nonneg a ha hapos (hσ_nn (d / c) hdc_nn) hJ_le
      dsimp [R_hi] at hR_hi_le_sigma
      linarith
  -- Combine `htau_cmp` at `r` and `u` with `lem_4_4_mul` and `lem_4_4_div`
  have hr_le : r ≤ rstar := hru.trans hu_le
  have htau_r_hi : planeRadius Ω (normalCollarPt Ω p r) V ≤ 2 * σ (r / c) :=
    (htau_cmp r hr hr_le).2
  have htau_u_lo : σ (u / (2 * C_jet)) ≤ planeRadius Ω (normalCollarPt Ω p u) V :=
    (htau_cmp u hu hu_le).1
  have hsigma_rc : σ (r / c) ≤ B₁ * σ r := by
    have hrc_le : r / c ≤ B₁ * r := by
      rw [div_eq_inv_mul, ← one_div]
      exact mul_le_mul_of_nonneg_right (le_max_right 1 (1 / c)) hr.le
    calc σ (r / c)
        ≤ σ (B₁ * r) := hσ_mono (r / c) (B₁ * r) (div_pos hr hc_pos).le hrc_le
      _ ≤ B₁ * σ r := lem_4_4_mul M hM1 a ha hapos σ hσ_nn hJσ r B₁ hr.le hB₁_ge1
  have hsigma_u : σ u ≤ B₂ * planeRadius Ω (normalCollarPt Ω p u) V := by
    set s_u : ℝ := u / (2 * C_jet)
    have hs_u_pos : 0 < s_u := div_pos hu (mul_pos two_pos hC_jet_pos)
    have hu_le_B₂ : u ≤ B₂ * s_u := by
      have heq : u = (2 * C_jet) * s_u := by
        dsimp [s_u]; field_simp [hC_jet_pos.ne']
      calc u = (2 * C_jet) * s_u := heq
        _ ≤ B₂ * s_u := mul_le_mul_of_nonneg_right (le_max_right 1 (2 * C_jet)) hs_u_pos.le
    calc σ u
        ≤ σ (B₂ * s_u) := hσ_mono u (B₂ * s_u) hu.le hu_le_B₂
      _ ≤ B₂ * σ s_u := lem_4_4_mul M hM1 a ha hapos σ hσ_nn hJσ s_u B₂ hs_u_pos.le hB₂_ge1
      _ ≤ B₂ * planeRadius Ω (normalCollarPt Ω p u) V :=
          mul_le_mul_of_nonneg_left htau_u_lo (zero_le_one.trans hB₂_ge1)
  have hsigma_div : σ r ≤ (r / u) ^ (1 / (M : ℝ)) * σ u := by
    have hdiv := lem_4_4_div M hM1 a ha hapos σ hσ_nn hJσ r u hr hru
    exact (div_le_iff₀ (hσ_pos u hu)).mp hdiv
  rw [hM_toReal]
  have hrpow_nn : 0 ≤ (r / u) ^ (1 / (M : ℝ)) := Real.rpow_nonneg (div_pos hr hu).le _
  have hB₁_nn : 0 ≤ B₁ := zero_le_one.trans hB₁_ge1
  calc planeRadius Ω (normalCollarPt Ω p r) V
      ≤ 2 * σ (r / c) := htau_r_hi
    _ ≤ 2 * (B₁ * σ r) := mul_le_mul_of_nonneg_left hsigma_rc zero_le_two
    _ = (2 * B₁) * σ r := (mul_assoc 2 B₁ (σ r)).symm
    _ ≤ (2 * B₁) * ((r / u) ^ (1 / (M : ℝ)) * σ u) :=
        mul_le_mul_of_nonneg_left hsigma_div (mul_nonneg zero_le_two hB₁_nn)
    _ ≤ (2 * B₁) * ((r / u) ^ (1 / (M : ℝ)) * (B₂ * planeRadius Ω (normalCollarPt Ω p u) V)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hsigma_u hrpow_nn)
          (mul_nonneg zero_le_two hB₁_nn)
    _ = C_rad * (r / u) ^ (1 / (M : ℝ)) * planeRadius Ω (normalCollarPt Ω p u) V := by
        dsimp [C_rad]; ring

/-- Transverse-collar expansion part `(4.9)` of `[prop:two-depth]`: when `maxPlaneType Ω k < ⊤`,
there exist a collar threshold `r_* > 0` and `C' > 0` (chosen before `r₀`, `p`, `v`, `s`, `t`,
hence independent of them) such that for every collar scale `0 < r₀ ≤ r_*`, every `p ∈ frontier Ω`,
every real tangent vector `v ∈ T_p ∂Ω` (`(⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0`), and `0 ≤ s ≤ t`,
`H_s^{(k)}(p; v) ≤ C' exp(-(t - s) / M) H_t^{(k)}(p; v)`. -/
theorem prop_4_5_collar {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k < ⊤) :
    ∃ rstar C' : ℝ, 0 < rstar ∧ 0 < C' ∧
      ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
        ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
          ∀ s t : ℝ, 0 ≤ s → s ≤ t →
            collarTransverseGauge Ω r₀ k s p v ≤
              C' * Real.exp (-(t - s) / (maxPlaneType Ω k).toReal) *
                collarTransverseGauge Ω r₀ k t p v := by
  have hn : 1 ≤ n := hk1.trans hkn
  obtain ⟨r_tub, hr_tub, _, _, hray, _⟩ :=
    Cited.signedDist_contDiff hn 2 le_rfl Ω hb hD (by simpa using hs.hasCkBoundary 2)
  obtain ⟨rstar₁, C_rad, hrstar₁, hC_rad, hrad⟩ :=
    prop_4_5_radius Ω hb hD hs hcs k hk1 hkn hM
  obtain ⟨rstar₂, C₂, hrstar₂, hC₂_ge1, hcol_vec⟩ :=
    lem_2_6_1 Ω hb hD (hs.hasCkBoundary 2) hcs
  have hC₂_pos : 0 < C₂ := zero_lt_one.trans_le hC₂_ge1
  set rstar : ℝ := min rstar₁ (min rstar₂ (r_tub / 2))
  have hrstar_pos : 0 < rstar :=
    lt_min hrstar₁ (lt_min hrstar₂ (half_pos hr_tub))
  set C' : ℝ := C₂ * C_rad * C₂
  have hC'_pos : 0 < C' := mul_pos (mul_pos hC₂_pos hC_rad) hC₂_pos
  refine ⟨rstar, C', hrstar_pos, hC'_pos, ?_⟩
  intro r₀ hr₀_pos hr₀_le p hp v hv s t hs_nn hst
  set u : ℝ := r₀ * Real.exp (-s)
  set r : ℝ := r₀ * Real.exp (-t)
  have hu_pos : 0 < u := mul_pos hr₀_pos (Real.exp_pos (-s))
  have hr_pos : 0 < r := mul_pos hr₀_pos (Real.exp_pos (-t))
  have hru : r ≤ u :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) hr₀_pos.le
  have hu_le_r₀ : u ≤ r₀ :=
    mul_le_of_le_one_right hr₀_pos.le (Real.exp_le_one_iff.mpr (by linarith))
  have hu_le_rstar : u ≤ rstar := hu_le_r₀.trans hr₀_le
  have hu_le₁ : u ≤ rstar₁ := hu_le_rstar.trans (min_le_left _ _)
  have hu_le₂ : u ≤ rstar₂ := hu_le_rstar.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr_le₂ : r ≤ rstar₂ := hru.trans hu_le₂
  have hu_lt_tub : u < r_tub :=
    (hu_le_rstar.trans ((min_le_right _ _).trans (min_le_right _ _))).trans_lt
      (half_lt_self hr_tub)
  have hr_lt_tub : r < r_tub := hru.trans_lt hu_lt_tub
  set p_u := normalCollarPt Ω p u
  set p_r := normalCollarPt Ω p r
  have hp_u : p_u ∈ Ω := normalCollarPt_mem hD.isOpen hray hp hu_pos hu_lt_tub
  have hp_r : p_r ∈ Ω := normalCollarPt_mem hD.isOpen hray hp hr_pos hr_lt_tub
  set M_real : ℝ := (maxPlaneType Ω k).toReal
  have hratio_exp : (r / u) ^ (1 / M_real) = Real.exp (-(t - s) / M_real) := by
    have hdiv : r / u = Real.exp (-(t - s)) := by
      dsimp [r, u]
      rw [mul_div_mul_left _ _ hr₀_pos.ne', ← Real.exp_sub]
      congr 1
      ring
    rw [hdiv, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, mul_one_div]
  set A : ℝ := C_rad * Real.exp (-(t - s) / M_real)
  have hA_pos : 0 < A := mul_pos hC_rad (Real.exp_pos _)
  have hplane_cmp : ∀ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k →
      planeRadius Ω p_r V ≤ A * planeRadius Ω p_u V := by
    intro V hfin
    have h := hrad p hp V hfin r u hr_pos hru hu_le₁
    rwa [hratio_exp] at h
  have hq_cmp : truncDirGauge Ω k p_u v ≤ A * truncDirGauge Ω k p_r v :=
    truncDirGauge_le_of_planeRadius_le hD.isOpen hb hk1 hkn hp_r hp_u hA_pos hplane_cmp v
  have hHs_le : collarTransverseGauge Ω r₀ k s p v ≤ C₂ * truncDirGauge Ω k p_u v :=
    (hcol_vec p hp k hk1 hkn v hv u hu_pos hu_le₂).2
  have hHt_ge : truncDirGauge Ω k p_r v ≤ C₂ * collarTransverseGauge Ω r₀ k t p v := by
    have hlo := (hcol_vec p hp k hk1 hkn v hv r hr_pos hr_le₂).1
    calc truncDirGauge Ω k p_r v
        = C₂ * (C₂⁻¹ * truncDirGauge Ω k p_r v) := (mul_inv_cancel_left₀ hC₂_pos.ne' _).symm
      _ ≤ C₂ * collarTransverseGauge Ω r₀ k t p v :=
        mul_le_mul_of_nonneg_left hlo hC₂_pos.le
  calc collarTransverseGauge Ω r₀ k s p v
      ≤ C₂ * truncDirGauge Ω k p_u v := hHs_le
    _ ≤ C₂ * (A * truncDirGauge Ω k p_r v) :=
        mul_le_mul_of_nonneg_left hq_cmp hC₂_pos.le
    _ ≤ C₂ * (A * (C₂ * collarTransverseGauge Ω r₀ k t p v)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHt_ge hA_pos.le) hC₂_pos.le
    _ = C' * Real.exp (-(t - s) / M_real) * collarTransverseGauge Ω r₀ k t p v := by
        dsimp [C', A]; ring

/-- [prop:two-depth] **Proposition 4.5** (Two-depth contraction). Let `Ω ⋐ ℂⁿ` be a bounded domain
with `C^∞` boundary (`HasSmoothBoundary Ω`) satisfying `HasComplexSupports Ω`, and let `1 ≤ k ≤ n`.
Suppose that `maxPlaneType Ω k < ⊤`, and write `M = (maxPlaneType Ω k).toReal`. Then there exist a
collar depth threshold `r_* > 0` (encoding "after decreasing `r₀`"), `C > 0` (independent of `p`,
`V`, `r`, `u`, quantified before them), and `C' > 0` (independent of `r₀ ∈ (0, r_*]`, `p`, `v`,
`s`, `t`, quantified before them) such that:
1. For all `p ∈ frontier Ω`, `V : Submodule ℂ (Cn n)` with `Module.finrank ℂ V = k`, and
 `0 < r ≤ u ≤ r_*`,
 `planeRadius Ω (normalCollarPt Ω p r) V ≤ C * (r / u) ^ (1 / M) * planeRadius Ω (normalCollarPt Ω p u) V`.
2. For every collar scale `0 < r₀ ≤ r_*`, every `p ∈ frontier Ω`, every real tangent vector
 `v ∈ T_p ∂Ω` (`(⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0`), and `0 ≤ s ≤ t`,
 `collarTransverseGauge Ω r₀ k s p v ≤ C' * exp(-(t - s) / M) * collarTransverseGauge Ω r₀ k t p v`. -/
theorem prop_4_5 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    (hs : HasSmoothBoundary Ω) (hcs : HasComplexSupports Ω)
    (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) (hM : maxPlaneType Ω k < ⊤) :
    ∃ rstar C C' : ℝ, 0 < rstar ∧ 0 < C ∧ 0 < C' ∧
      (∀ p ∈ frontier Ω, ∀ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k →
        ∀ r u : ℝ, 0 < r → r ≤ u → u ≤ rstar →
          planeRadius Ω (normalCollarPt Ω p r) V ≤
            C * (r / u) ^ (1 / (maxPlaneType Ω k).toReal) *
              planeRadius Ω (normalCollarPt Ω p u) V) ∧
      (∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
        ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
          ∀ s t : ℝ, 0 ≤ s → s ≤ t →
            collarTransverseGauge Ω r₀ k s p v ≤
              C' * Real.exp (-(t - s) / (maxPlaneType Ω k).toReal) *
                collarTransverseGauge Ω r₀ k t p v) := by
  obtain ⟨rstar₁, C, hr₁, hC, hrad⟩ := prop_4_5_radius Ω hb hD hs hcs k hk1 hkn hM
  obtain ⟨rstar₂, C', hr₂, hC', hcol⟩ := prop_4_5_collar Ω hb hD hs hcs k hk1 hkn hM
  refine ⟨min rstar₁ rstar₂, C, C', lt_min hr₁ hr₂, hC, hC', ?_, ?_⟩
  · intro p hp V hfin r u hr hru hu
    exact hrad p hp V hfin r u hr hru (hu.trans (min_le_left _ _))
  · intro r₀ hr₀_pos hr₀_le p hp v hv s t hs_nn hst
    exact hcol r₀ hr₀_pos (hr₀_le.trans (min_le_right _ _)) p hp v hv s t hs_nn hst

end CConvexGromov.Paper
