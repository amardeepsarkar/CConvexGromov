import CConvexGromov.Foundations.Basic
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Cited.Hurwitz
import Mathlib.Topology.Sequences

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 2.5: Shrinking of the maximal directional radius (`[lem:shrinking]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov

/-- [lem:shrinking] **Lemma 2.5.** Let `D ⊂ ℂⁿ`, `n ≥ 2`, be a bounded `ℂ`-convex domain with no
nontrivial affine complex disc in its boundary (`HasNoAffineDiscInBoundary D`). Then
`𝓡_D(z) → 0` as `z → ∂D`: for every `ε > 0` there is `η > 0` such that `maxDirRadius D z < ε` for
all `z ∈ D` with `bdist D z < η`. -/
theorem lem_2_5 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hc : IsCConvex D) (hd : HasNoAffineDiscInBoundary D) :
    ∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∀ z ∈ D, bdist D z < η → maxDirRadius D z < ε := by
  intro ε hε
  by_contra h_not
  have hn1 : 1 ≤ n := by omega
  have hex_z : ∀ k : ℕ, ∃ z : Cn n,
      z ∈ D ∧ bdist D z < 1 / ((k : ℝ) + 1) ∧ ε ≤ maxDirRadius D z := by
    intro k
    by_contra hk
    apply h_not
    refine ⟨1 / ((k : ℝ) + 1), by positivity, fun z hz hbd => ?_⟩
    by_contra hge
    exact hk ⟨z, hz, hbd, le_of_not_gt hge⟩
  choose z hz_spec using hex_z
  let a : ℝ := ε / 2
  have ha_pos : 0 < a := half_pos hε
  have ha_lt : a < ε := half_lt_self hε
  have : Nonempty {u : Cn n // ‖u‖ = 1} :=
    ⟨⟨EuclideanSpace.single ⟨0, by omega⟩ 1, by simp⟩⟩
  have hex_v : ∀ k : ℕ, ∃ v : Cn n, ‖v‖ = 1 ∧ a < dirRadius D (z k) v := by
    intro k
    have hlt_max : a < maxDirRadius D (z k) := ha_lt.trans_le (hz_spec k).2.2
    by_contra hk
    have hle_all : ∀ u : {u : Cn n // ‖u‖ = 1}, dirRadius D (z k) u.1 ≤ a := by
      intro u
      by_contra hgt
      exact hk ⟨u.1, u.2, lt_of_not_ge hgt⟩
    have hmax_le : maxDirRadius D (z k) ≤ a := ciSup_le hle_all
    linarith
  choose v hv_spec using hex_v
  have hv_norm : ∀ k : ℕ, ‖v k‖ = 1 := fun k => (hv_spec k).1
  have hv_rad : ∀ k : ℕ, a < dirRadius D (z k) (v k) := fun k => (hv_spec k).2
  have h_disc_mem : ∀ (k : ℕ) {ζ : ℂ}, ‖ζ‖ < 1 → z k + ζ • ((a : ℂ) • v k) ∈ D := by
    intro k ζ hζ
    have hζa : ‖(a : ℂ) * ζ‖ < dirRadius D (z k) (v k) := by
      calc ‖(a : ℂ) * ζ‖
          = a * ‖ζ‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le]
        _ < a * 1 := mul_lt_mul_of_pos_left hζ ha_pos
        _ = a := mul_one a
        _ < dirRadius D (z k) (v k) := hv_rad k
    have hmem := mem_of_lt_dirRadius (D := D) (z := z k) (v := v k) hζa
    have heq : (((a : ℂ) * ζ) / (‖v k‖ : ℂ)) • v k = ζ • ((a : ℂ) • v k) := by
      rw [hv_norm k, Complex.ofReal_one, div_one, mul_comm, mul_smul]
    rwa [heq] at hmem
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨p, _, φ₁, hφ₁_mono, hp_lim₁⟩ :=
    hb.isCompact_closure.tendsto_subseq (fun k => subset_closure (hz_spec k).1)
  have hv_mem_sp : ∀ k : ℕ, v (φ₁ k) ∈ Metric.sphere (0 : Cn n) 1 := by
    intro k
    rw [Metric.mem_sphere, dist_zero_right]
    exact hv_norm (φ₁ k)
  obtain ⟨v₀, hv₀_sp, φ₂, hφ₂_mono, hv_lim⟩ :=
    (isCompact_sphere (0 : Cn n) 1).tendsto_subseq hv_mem_sp
  let φ : ℕ → ℕ := φ₁ ∘ φ₂
  have hφ_mono : StrictMono φ := hφ₁_mono.comp hφ₂_mono
  have hp_lim : Filter.Tendsto (fun k => z (φ k)) Filter.atTop (nhds p) :=
    hp_lim₁.comp hφ₂_mono.tendsto_atTop
  have hv_lim' : Filter.Tendsto (fun k => v (φ k)) Filter.atTop (nhds v₀) := hv_lim
  have hv₀_norm : ‖v₀‖ = 1 := by
    simpa [Metric.mem_sphere, dist_zero_right] using hv₀_sp
  have hbdist_lim : Filter.Tendsto (fun k => bdist D (z (φ k))) Filter.atTop (nhds (bdist D p)) :=
    ((continuous_bdist D).tendsto p).comp hp_lim
  have hbdist_le_zero : bdist D p ≤ 0 := by
    refine le_of_tendsto_of_tendsto hbdist_lim tendsto_one_div_add_atTop_nhds_zero_nat ?_
    refine Filter.Eventually.of_forall fun k => ?_
    have hk_le : (k : ℝ) + 1 ≤ (φ k : ℝ) + 1 := by
      exact_mod_cast Nat.add_le_add_right (hφ_mono.id_le k) 1
    have h_inv_le : 1 / ((φ k : ℝ) + 1) ≤ 1 / ((k : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) hk_le
    exact ((hz_spec (φ k)).2.1).le.trans h_inv_le
  have hbdist_zero : bdist D p = 0 := le_antisymm hbdist_le_zero (bdist_nonneg D p)
  have hfr_ne : (frontier D).Nonempty := frontier_nonempty_of_isBounded hn1 hc.nonempty hb
  have hp_fr : p ∈ frontier D :=
    (isClosed_frontier.mem_iff_infDist_zero hfr_ne).mpr hbdist_zero
  let w₀ : Cn n := (a : ℂ) • v₀
  let w' : ℕ → Cn n := fun k => (a : ℂ) • v (φ k)
  have hw₀_ne : w₀ ≠ 0 := by
    intro hw0
    have h0 : ‖w₀‖ = 0 := by simp [hw0]
    have hnorm : ‖w₀‖ = a := by
      change ‖(a : ℂ) • v₀‖ = a
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le, hv₀_norm, mul_one]
    linarith
  have hw'_lim : Filter.Tendsto w' Filter.atTop (nhds w₀) :=
    (((continuous_const : Continuous fun _ : Cn n => (a : ℂ)).smul continuous_id).tendsto v₀).comp
      hv_lim'
  have h_lim_closure : ∀ {ζ : ℂ}, ‖ζ‖ < 1 → p + ζ • w₀ ∈ closure D := by
    intro ζ hζ
    have hζw_lim : Filter.Tendsto (fun k => ζ • w' k) Filter.atTop (nhds (ζ • w₀)) :=
      (((continuous_const : Continuous fun _ : Cn n => ζ).smul continuous_id).tendsto w₀).comp
        hw'_lim
    have hpt_lim : Filter.Tendsto (fun k => z (φ k) + ζ • w' k) Filter.atTop (nhds (p + ζ • w₀)) :=
      hp_lim.add hζw_lim
    exact isClosed_closure.mem_of_tendsto hpt_lim
      (Filter.Eventually.of_forall fun k => subset_closure (h_disc_mem (φ k) hζ))
  obtain ⟨ℓ, hsupp⟩ := (Cited.cconvex_hasComplexSupports D hb hc).exists_at hp_fr
  let U : Set ℂ := Metric.ball (0 : ℂ) 1
  let f : ℕ → ℂ → ℂ := fun k ζ => ℓ (z (φ k) + ζ • w' k) - ℓ p
  let g : ℂ → ℂ := fun ζ => ℓ (p + ζ • w₀) - ℓ p
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_conn : IsConnected U :=
    (convex_ball (0 : ℂ) 1).isConnected (Metric.nonempty_ball.mpr zero_lt_one)
  have hf_diff : ∀ k : ℕ, DifferentiableOn ℂ (f k) U := by
    intro k
    have heq : f k = fun ζ : ℂ => (ℓ (z (φ k)) - ℓ p) + ζ * ℓ (w' k) := by
      ext ζ
      simp only [f, map_add, map_smul, smul_eq_mul]
      ring
    rw [heq]
    intro ζ _
    exact ((differentiableAt_const _).add
      (differentiableAt_id.mul (differentiableAt_const _))).differentiableWithinAt
  have h_unif : TendstoUniformlyOn f g Filter.atTop U := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro δ hδ
    have hℓz : Filter.Tendsto (fun k => ℓ (z (φ k))) Filter.atTop (nhds (ℓ p)) :=
      (ℓ.continuous.tendsto p).comp hp_lim
    have hℓw : Filter.Tendsto (fun k => ℓ (w' k)) Filter.atTop (nhds (ℓ w₀)) :=
      (ℓ.continuous.tendsto w₀).comp hw'_lim
    have hev_z := (Metric.tendsto_nhds.mp hℓz) (δ / 2) (half_pos hδ)
    have hev_w := (Metric.tendsto_nhds.mp hℓw) (δ / 2) (half_pos hδ)
    filter_upwards [hev_z, hev_w] with k hkz hkw ζ hζ
    have hζ_norm : ‖ζ‖ < 1 := by simpa [U, Metric.mem_ball, dist_zero_right] using hζ
    rw [dist_eq_norm] at hkz hkw ⊢
    have hdiff : g ζ - f k ζ = (ℓ p - ℓ (z (φ k))) + ζ * (ℓ w₀ - ℓ (w' k)) := by
      simp only [f, g, map_add, map_smul, smul_eq_mul]
      ring
    rw [hdiff]
    have h1 : ‖ℓ p - ℓ (z (φ k))‖ < δ / 2 := by rwa [norm_sub_rev]
    have h2 : ‖ζ * (ℓ w₀ - ℓ (w' k))‖ < δ / 2 := by
      rw [norm_mul]
      have h2' : ‖ℓ w₀ - ℓ (w' k)‖ < δ / 2 := by rwa [norm_sub_rev]
      calc ‖ζ‖ * ‖ℓ w₀ - ℓ (w' k)‖
          ≤ 1 * ‖ℓ w₀ - ℓ (w' k)‖ := mul_le_mul_of_nonneg_right hζ_norm.le (norm_nonneg _)
        _ = ‖ℓ w₀ - ℓ (w' k)‖ := one_mul _
        _ < δ / 2 := h2'
    calc ‖(ℓ p - ℓ (z (φ k))) + ζ * (ℓ w₀ - ℓ (w' k))‖
        ≤ ‖ℓ p - ℓ (z (φ k))‖ + ‖ζ * (ℓ w₀ - ℓ (w' k))‖ := norm_add_le _ _
      _ < δ / 2 + δ / 2 := add_lt_add h1 h2
      _ = δ := add_halves δ
  have hf_nz : ∀ k : ℕ, ∀ ζ ∈ U, f k ζ ≠ 0 := by
    intro k ζ hζ
    have hζ_norm : ‖ζ‖ < 1 := by simpa [U, Metric.mem_ball, dist_zero_right] using hζ
    have hmem : z (φ k) + ζ • w' k ∈ D := h_disc_mem (φ k) hζ_norm
    exact sub_ne_zero.mpr (hsupp.apply_ne_of_mem hmem)
  have h_hurwitz :=
    Cited.hurwitz U hU_open hU_conn f g hf_diff h_unif.tendstoLocallyUniformlyOn hf_nz
  have hg_zero_at_0 : g 0 = 0 := by simp [g]
  have hg_zero : ∀ ζ ∈ U, g ζ = 0 := by
    rcases h_hurwitz with h_nz | h_zero
    · exact False.elim (h_nz 0 (Metric.mem_ball_self zero_lt_one) hg_zero_at_0)
    · exact h_zero
  apply hd p w₀ hw₀_ne
  intro ζ hζ
  have hcl : p + ζ • w₀ ∈ closure D := h_lim_closure hζ
  have hζU : ζ ∈ U := by simpa [U, Metric.mem_ball, dist_zero_right] using hζ
  have hℓ_eq : ℓ (p + ζ • w₀) = ℓ p := sub_eq_zero.mp (hg_zero ζ hζU)
  have hnotD : p + ζ • w₀ ∉ D := fun hD_mem => hsupp.apply_ne_of_mem hD_mem hℓ_eq
  have hnot_int : p + ζ • w₀ ∉ interior D := by rwa [hc.isOpen.interior_eq]
  exact ⟨hcl, hnot_int⟩

end CConvexGromov.Paper
