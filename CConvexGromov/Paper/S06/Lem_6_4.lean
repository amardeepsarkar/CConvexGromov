import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Metric

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 6.4: Nested Lipschitz boundary charts

Paper reference: Section 6.2, Lemma 6.4 (`[lem:charts]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped InnerProductSpace NNReal

private lemma norm_real_smul_of_norm_one {n : ℕ} {e : Cn n} (he : ‖e‖ = 1) (t : ℝ) :
    ‖(t : ℂ) • e‖ = |t| := by
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, he, mul_one]

private lemma sub_real_smul_sub {n : ℕ} (x y e : Cn n) (t_x t_y : ℝ) :
    (x - (t_x : ℂ) • e) - (y - (t_y : ℂ) • e) = (x - y) + ((t_y - t_x : ℝ) : ℂ) • e := by
  rw [Complex.ofReal_sub, sub_smul]
  abel

private lemma inner_re_add_real_smul {n : ℕ} {e : Cn n} (he : ‖e‖ = 1)
    (z c : Cn n) (t : ℝ) :
    (⟪e, z + (t : ℂ) • e - c⟫_ℂ).re = (⟪e, z - c⟫_ℂ).re + t := by
  have hsub : z + (t : ℂ) • e - c = (z - c) + (t : ℂ) • e := by abel
  rw [hsub, inner_add_right, inner_smul_right, inner_self_eq_norm_sq_to_K, he]
  simp

private lemma chart_graph_eq_of_mem_frontier {n : ℕ} {Ω : Set (Cn n)} {c e q : Cn n}
    {R : ℝ} {L : ℝ≥0} {φ : Cn n → ℝ}
    (he : ‖e‖ = 1) (hLip : LipschitzWith L φ)
    (hinv : ∀ (x : Cn n) (t : ℝ), φ (x + (t : ℂ) • e) = φ x)
    (hchart : ∀ x ∈ Metric.ball c R, x ∈ Ω ↔ φ x < (⟪e, x - c⟫_ℂ).re)
    (hq_fr : q ∈ frontier Ω) (hq_ball : q ∈ Metric.ball c R) :
    (⟪e, q - c⟫_ℂ).re = φ q := by
  have hr' : 0 < R - dist q c := sub_pos.mpr (Metric.mem_ball.mp hq_ball)
  let g' : Cn n → ℝ := fun x => φ x - (⟪e, q - c⟫_ℂ).re
  have hLip' : LipschitzWith L g' := by
    intro x y
    have hed : edist (g' x) (g' y) = edist (φ x) (φ y) := by
      simp only [g', edist_dist, Real.dist_eq]
      ring_nf
    rw [hed]
    exact hLip x y
  have hinv' : ∀ (x : Cn n) (t : ℝ), g' (x + (t : ℂ) • e) = g' x :=
    fun x t => congrArg (fun u => u - (⟪e, q - c⟫_ℂ).re) (hinv x t)
  have hchart' : ∀ x ∈ Metric.ball q (R - dist q c), x ∈ Ω ↔ g' x < (⟪e, x - q⟫_ℂ).re := by
    intro x hx
    have hx_ball : x ∈ Metric.ball c R := by
      rw [Metric.mem_ball] at hx ⊢
      linarith [dist_triangle x q c]
    have hre : (⟪e, x - c⟫_ℂ).re - (⟪e, q - c⟫_ℂ).re = (⟪e, x - q⟫_ℂ).re := by
      rw [← Complex.sub_re, ← inner_sub_right]
      have hsub : x - c - (q - c) = x - q := by abel
      rw [hsub]
    rw [hchart x hx_ball, ← sub_lt_sub_iff_right (⟪e, q - c⟫_ℂ).re, hre]
  have h0 : g' q = 0 := lipschitzChart_apply_eq_zero hq_fr hr' he hLip' hinv' hchart'
  dsimp [g'] at h0
  linarith

private lemma mem_frontier_of_chart_graph_eq {n : ℕ} {Ω : Set (Cn n)} {c e p : Cn n}
    {R : ℝ} {φ : Cn n → ℝ}
    (he : ‖e‖ = 1)
    (hinv : ∀ (x : Cn n) (t : ℝ), φ (x + (t : ℂ) • e) = φ x)
    (hchart : ∀ x ∈ Metric.ball c R, x ∈ Ω ↔ φ x < (⟪e, x - c⟫_ℂ).re)
    (hp_ball : p ∈ Metric.ball c R) (hp_eq : (⟪e, p - c⟫_ℂ).re = φ p) :
    p ∈ frontier Ω := by
  refine ⟨Metric.mem_closure_iff.mpr fun ε hε => ?_, fun hp_int => ?_⟩
  · have hR_pos : 0 < R - dist p c := sub_pos.mpr (Metric.mem_ball.mp hp_ball)
    let δ : ℝ := min (ε / 2) ((R - dist p c) / 2)
    have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hR_pos)
    have hδ_le1 : δ ≤ ε / 2 := min_le_left _ _
    have hδ_le2 : δ ≤ (R - dist p c) / 2 := min_le_right _ _
    let b : Cn n := p + (δ : ℂ) • e
    have hb_dist_p : dist b p = δ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_real_smul_of_norm_one he δ, abs_of_pos hδ_pos]
    have hb_ball : b ∈ Metric.ball c R := by
      rw [Metric.mem_ball]
      have htri := dist_triangle b p c
      linarith
    have hb_mem : b ∈ Ω := by
      rw [hchart b hb_ball, hinv p δ, inner_re_add_real_smul he p c δ, hp_eq]
      linarith
    refine ⟨b, hb_mem, ?_⟩
    rw [dist_comm, hb_dist_p]
    linarith
  · have hp_mem : p ∈ Ω := interior_subset hp_int
    have hlt := (hchart p hp_ball).mp hp_mem
    linarith

private lemma chart_height_le_mul_norm_sub {n : ℕ} {c e : Cn n} {L : ℝ≥0} {φ : Cn n → ℝ}
    (he : ‖e‖ = 1) (hLip : LipschitzWith L φ) {q : Cn n} (hq : (⟪e, q - c⟫_ℂ).re = φ q)
    (z : Cn n) :
    (⟪e, z - c⟫_ℂ).re - φ z ≤ (1 + (L : ℝ)) * ‖z - q‖ := by
  have hdecomp : (⟪e, z - c⟫_ℂ).re - φ z = (⟪e, z - q⟫_ℂ).re + (φ q - φ z) := by
    have hsub : z - c = (z - q) + (q - c) := by abel
    rw [hsub, inner_add_right, Complex.add_re, hq]
    ring
  have h1 : (⟪e, z - q⟫_ℂ).re ≤ ‖z - q‖ := by
    calc (⟪e, z - q⟫_ℂ).re
        ≤ |((⟪e, z - q⟫_ℂ).re)| := le_abs_self _
      _ ≤ ‖⟪e, z - q⟫_ℂ‖ := Complex.abs_re_le_norm _
      _ ≤ ‖e‖ * ‖z - q‖ := norm_inner_le_norm e (z - q)
      _ = ‖z - q‖ := by rw [he, one_mul]
  have h2 : φ q - φ z ≤ (L : ℝ) * ‖z - q‖ := by
    calc φ q - φ z
        ≤ |φ q - φ z| := le_abs_self _
      _ = dist (φ q) (φ z) := (Real.dist_eq _ _).symm
      _ ≤ (L : ℝ) * dist q z := hLip.dist_le_mul q z
      _ = (L : ℝ) * ‖z - q‖ := by rw [dist_comm, dist_eq_norm]
  linarith

private lemma chart_lift_mem_and_dist {n : ℕ} {Ω : Set (Cn n)} {c e p : Cn n}
    {R h : ℝ} {L : ℝ≥0} {φ : Cn n → ℝ}
    (he : ‖e‖ = 1) (hLip : LipschitzWith L φ)
    (hinv : ∀ (x : Cn n) (t : ℝ), φ (x + (t : ℂ) • e) = φ x)
    (hchart : ∀ x ∈ Metric.ball c R, x ∈ Ω ↔ φ x < (⟪e, x - c⟫_ℂ).re)
    (hp_fr : p ∈ frontier Ω) (hp_dist : dist p c ≤ R / 4)
    (hh_pos : 0 < h) (hh_le : h ≤ R / 8) :
    p + (h : ℂ) • e ∈ Ω ∧ dist (p + (h : ℂ) • e) c ≤ 3 * R / 8 := by
  have hp_ball : p ∈ Metric.ball c R := by
    rw [Metric.mem_ball]
    linarith
  have hp_eq : (⟪e, p - c⟫_ℂ).re = φ p :=
    chart_graph_eq_of_mem_frontier he hLip hinv hchart hp_fr hp_ball
  have hz_dist_p : dist (p + (h : ℂ) • e) p = h := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_real_smul_of_norm_one he h, abs_of_pos hh_pos]
  have hz_dist_c : dist (p + (h : ℂ) • e) c ≤ 3 * R / 8 := by
    have htri := dist_triangle (p + (h : ℂ) • e) p c
    linarith
  have hz_ball : p + (h : ℂ) • e ∈ Metric.ball c R := by
    rw [Metric.mem_ball]
    linarith
  have hz_mem : p + (h : ℂ) • e ∈ Ω := by
    rw [hchart _ hz_ball, hinv p h, inner_re_add_real_smul he p c h, hp_eq]
    linarith
  exact ⟨hz_mem, hz_dist_c⟩

private lemma chart_proj_mem_patch {n : ℕ} {Ω : Set (Cn n)} {c e z q : Cn n}
    {R : ℝ} {L : ℝ≥0} {φ : Cn n → ℝ}
    (hR : 0 < R) (he : ‖e‖ = 1) (hLip : LipschitzWith L φ)
    (hinv : ∀ (x : Cn n) (t : ℝ), φ (x + (t : ℂ) • e) = φ x)
    (hchart : ∀ x ∈ Metric.ball c R, x ∈ Ω ↔ φ x < (⟪e, x - c⟫_ℂ).re)
    (hz : z ∈ Ω) (hz_dist : dist z c < 3 * R / 16)
    (hq_fr : q ∈ frontier Ω) (hq_ball : q ∈ Metric.ball c R)
    (hq_bdist : bdist Ω z = dist z q)
    (hbz_lt : (1 + (L : ℝ)) * bdist Ω z < R / 16) :
    let t : ℝ := (⟪e, z - c⟫_ℂ).re - φ z
    let p : Cn n := z - (t : ℂ) • e
    p ∈ frontier Ω ∩ Metric.ball c (R / 4) ∧
      0 < t ∧ t < R / 8 ∧ z = p + (t : ℂ) • e ∧ t ≤ (1 + (L : ℝ)) * bdist Ω z := by
  intro t p
  have hz_ball : z ∈ Metric.ball c R := by
    rw [Metric.mem_ball]
    linarith
  have ht_pos : 0 < t := sub_pos.mpr ((hchart z hz_ball).mp hz)
  have hq_eq : (⟪e, q - c⟫_ℂ).re = φ q :=
    chart_graph_eq_of_mem_frontier he hLip hinv hchart hq_fr hq_ball
  have ht_le : t ≤ (1 + (L : ℝ)) * bdist Ω z := by
    have hle := chart_height_le_mul_norm_sub he hLip hq_eq z
    rwa [← dist_eq_norm, ← hq_bdist] at hle
  have ht_lt16 : t < R / 16 := lt_of_le_of_lt ht_le hbz_lt
  have ht_lt8 : t < R / 8 := by linarith
  have hz_eq : z = p + (t : ℂ) • e := by
    dsimp [p]
    abel
  have hp_add : p = z + ((-t : ℝ) : ℂ) • e := by
    change z - (t : ℂ) • e = z + ((-t : ℝ) : ℂ) • e
    rw [Complex.ofReal_neg, neg_smul, sub_eq_add_neg]
  have hp_dist_z : dist p z = t := by
    rw [hp_add, dist_eq_norm, add_sub_cancel_left, norm_real_smul_of_norm_one he (-t),
      abs_neg, abs_of_pos ht_pos]
  have hp_dist_c : dist p c < R / 4 := by
    have htri := dist_triangle p z c
    linarith
  have hp_ball4 : p ∈ Metric.ball c (R / 4) := Metric.mem_ball.mpr hp_dist_c
  have hp_ballR : p ∈ Metric.ball c R := by
    rw [Metric.mem_ball]
    linarith
  have hp_eq : (⟪e, p - c⟫_ℂ).re = φ p := by
    rw [hp_add, hinv z (-t), inner_re_add_real_smul he z c (-t)]
    dsimp [t]
    ring
  have hp_fr : p ∈ frontier Ω := mem_frontier_of_chart_graph_eq he hinv hchart hp_ballR hp_eq
  exact ⟨⟨hp_fr, hp_ball4⟩, ht_pos, ht_lt8, hz_eq, ht_le⟩

/-- [lem:charts] **Lemma 6.4** (Nested Lipschitz boundary charts). Let `Ω ⋐ ℂⁿ` (`n ≥ 1`) be a
bounded domain (`IsDomain Ω`, `Bornology.IsBounded Ω`) with Lipschitz boundary
(`HasLipschitzBoundary Ω`). Then there exist a finite collection of `N > 0` nested Lipschitz graph
charts indexed by `i : Fin N` — with boundary centers `c i ∈ frontier Ω`, inward vertical unit
vectors `V i` (`‖V i‖ = 1`), `L_lip`-Lipschitz graph functions `φ i : Cn n → ℝ` invariant along
`V i`, nested ball radii `0 < r_small` and `r_big` satisfying `r_small + 2 * h₀ ≤ r_big`, and
smaller boundary graph regions `P i ⊆ frontier Ω ∩ Metric.ball (c i) r_small` covering
`frontier Ω` — together with chart-independent constants `h₀ > 0`, `c_h ∈ (0, 1]`, `L_lip : ℝ≥0`,
`C₁ ≥ 1`, a compact subset `K_comp ⊆ Ω`, and a separation threshold `s₀ > 0` such that:
1. *(Graph epigraph representation)* On each larger chart ball `Metric.ball (c i) r_big`, `Ω` is
 the strict epigraph `{z | φ i z < (⟪V i, z - c i⟫_ℂ).re}`, and every `p ∈ P i` lies on the
 graph (`(⟪V i, p - c i⟫_ℂ).re = φ i p`).
2. *(Two-sided boundary-distance height bound)* For every `i : Fin N`, every `p ∈ P i`, and every
 `0 < h ≤ h₀`, `p + (h : ℂ) • V i ∈ Ω` and
 `c_h * h ≤ bdist Ω (p + (h : ℂ) • V i) ≤ h`.
3. *(Compactness at height `h₀`)* Every point `p + (h₀ : ℂ) • V i` with `p ∈ P i` belongs to the
 fixed compact set `K_comp ⊆ Ω`.
4. *(Common-chart representation of nearby pairs)* Whenever `x, y ∈ Ω` satisfy
 `boundarySep Ω x y < s₀`, there exist a chart `i : Fin N`, smaller-chart boundary points
 `p_x ∈ P i` and `p_y ∈ P i`, and heights `0 < t_x < h₀`, `0 < t_y < h₀` such that
 `x = p_x + (t_x : ℂ) • V i`, `y = p_y + (t_y : ℂ) • V i`, `t_x ≤ c_h⁻¹ * bdist Ω x`,
 `t_y ≤ c_h⁻¹ * bdist Ω y`, and `‖p_x - p_y‖ ≤ C₁ * boundarySep Ω x y`.

Encoding notes:
- Constant dependency: the finite chart family `(N, c, V, φ, P, r_small, r_big)` and constants
 `(h₀, c_h, C₁, L_lip, K_comp, s₀)` depend only on `Ω` and are chosen once before `(x, y)`.
- Intrinsic graph coordinates: following `IsLipschitzBoundaryChart` in `Foundations/Domains.lean`,
 each chart graph is represented intrinsically on `Cn n` via a `V i`-invariant `L_lip`-Lipschitz
 function `φ i` and vertical coordinate `(⟪V i, · - c i⟫_ℂ).re`, avoiding choices of real bases
 on `ℝ^{2n-1}`. The nesting `P i ⊆ frontier Ω ∩ Metric.ball (c i) r_small` with
 `r_small + 2 * h₀ ≤ r_big` ensures that convex combinations of smaller-chart points lifted by
 `h ∈ [0, h₀]` stay inside `Metric.ball (c i) r_big` with margin `≥ h₀` (used in Lemma 6.7).
- Dimension `1 ≤ n`: required because in `Cn 0 = {0}`, `Ω = Set.univ` satisfies `IsDomain Ω`,
 `Bornology.IsBounded Ω`, and `HasLipschitzBoundary Ω` with `frontier Ω = ∅` and
 `boundarySep Ω 0 0 = 0`, where no unit vector `V` or frontier point `p_x` exists. -/
theorem lem_6_4 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω) (hL : HasLipschitzBoundary Ω) :
    ∃ (N : ℕ) (c V : Fin N → Cn n) (φ : Fin N → Cn n → ℝ) (P : Fin N → Set (Cn n))
      (r_small r_big h₀ c_h C₁ s₀ : ℝ) (L_lip : ℝ≥0) (K_comp : Set (Cn n)),
      0 < N ∧ 0 < r_small ∧ 0 < h₀ ∧ r_small + 2 * h₀ ≤ r_big ∧
      0 < c_h ∧ c_h ≤ 1 ∧ 1 ≤ C₁ ∧ 0 < s₀ ∧
      IsCompact K_comp ∧ K_comp ⊆ Ω ∧
      (⋃ i : Fin N, P i) = frontier Ω ∧
      (∀ i : Fin N,
        c i ∈ frontier Ω ∧
        ‖V i‖ = 1 ∧
        LipschitzWith L_lip (φ i) ∧
        (∀ (z : Cn n) (t : ℝ), φ i (z + (t : ℂ) • V i) = φ i z) ∧
        (∀ z ∈ Metric.ball (c i) r_big, z ∈ Ω ↔ φ i z < (⟪V i, z - c i⟫_ℂ).re) ∧
        P i ⊆ frontier Ω ∩ Metric.ball (c i) r_small ∧
        (∀ p ∈ P i, (⟪V i, p - c i⟫_ℂ).re = φ i p) ∧
        (∀ p ∈ P i, p + (h₀ : ℂ) • V i ∈ K_comp) ∧
        (∀ p ∈ P i, ∀ h : ℝ, 0 < h → h ≤ h₀ →
          p + (h : ℂ) • V i ∈ Ω ∧
          c_h * h ≤ bdist Ω (p + (h : ℂ) • V i) ∧
          bdist Ω (p + (h : ℂ) • V i) ≤ h)) ∧
      (∀ x ∈ Ω, ∀ y ∈ Ω, boundarySep Ω x y < s₀ →
        ∃ (i : Fin N) (p_x p_y : Cn n) (t_x t_y : ℝ),
          p_x ∈ P i ∧ p_y ∈ P i ∧
          0 < t_x ∧ t_x < h₀ ∧ 0 < t_y ∧ t_y < h₀ ∧
          x = p_x + (t_x : ℂ) • V i ∧
          y = p_y + (t_y : ℂ) • V i ∧
          t_x ≤ c_h⁻¹ * bdist Ω x ∧
          t_y ≤ c_h⁻¹ * bdist Ω y ∧
          ‖p_x - p_y‖ ≤ C₁ * boundarySep Ω x y) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨R_bnd, hR_bnd⟩ := hb.subset_closedBall (0 : Cn n)
  have hK_fr : IsCompact (frontier Ω) :=
    (isCompact_closedBall (0 : Cn n) R_bnd).of_isClosed_subset isClosed_frontier
      (frontier_subset_closure.trans (closure_minimal hR_bnd Metric.isClosed_closedBall))
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded hn hD.2.nonempty hb
  obtain ⟨R_u, L_lip, hR_u, hunif⟩ := hL.exists_uniform_chart hb
  have hR_u8 : 0 < R_u / 8 := by linarith
  obtain ⟨t, ht_fr, ht_cov⟩ := hK_fr.elim_nhds_subcover
    (fun p => Metric.ball p (R_u / 8)) (fun p _ => Metric.ball_mem_nhds p hR_u8)
  have ht_ne : t.Nonempty := by
    obtain ⟨p₀, hp₀⟩ := hfr_ne
    obtain ⟨p, hpt, _⟩ := Set.mem_iUnion₂.mp (ht_cov hp₀)
    exact ⟨p, hpt⟩
  let N : ℕ := t.card
  have hN_pos : 0 < N := Finset.card_pos.mpr ht_ne
  let e_fin : Fin N ≃ {x // x ∈ t} := t.equivFin.symm
  let c : Fin N → Cn n := fun i => (e_fin i).1
  have hc_fr : ∀ i : Fin N, c i ∈ frontier Ω := fun i => ht_fr (c i) (e_fin i).2
  have hchart_ex : ∀ i : Fin N, ∃ (e : Cn n) (g : Cn n → ℝ),
      ‖e‖ = 1 ∧ LipschitzWith L_lip g ∧
      (∀ (z : Cn n) (s : ℝ), g (z + (s : ℂ) • e) = g z) ∧
      (∀ z ∈ Metric.ball (c i) R_u, z ∈ Ω ↔ g z < (⟪e, z - c i⟫_ℂ).re) := by
    intro i
    obtain ⟨e, _, he, g, hLip, hinv, hch⟩ := hunif (c i) (hc_fr i)
    exact ⟨e, g, he, hLip, hinv, hch⟩
  choose V φ hV_norm hφ_lip hφ_inv hφ_chart using hchart_ex
  let r_small : ℝ := R_u / 4
  let r_big : ℝ := R_u
  let h₀ : ℝ := R_u / 8
  let C₁ : ℝ := 1 + (L_lip : ℝ)
  let c_h : ℝ := C₁⁻¹
  let s₀ : ℝ := R_u / (16 * C₁)
  let P : Fin N → Set (Cn n) := fun i => frontier Ω ∩ Metric.ball (c i) r_small
  let K_comp : Set (Cn n) :=
    ⋃ i : Fin N,
      (fun p : Cn n => p + (h₀ : ℂ) • V i) '' (frontier Ω ∩ Metric.closedBall (c i) r_small)
  have hC₁_ge : 1 ≤ C₁ := by
    dsimp [C₁]
    linarith [NNReal.coe_nonneg L_lip]
  have hC₁_pos : 0 < C₁ := by linarith
  have hc_h_pos : 0 < c_h := inv_pos.mpr hC₁_pos
  have hc_h_mul : c_h * C₁ = 1 := inv_mul_cancel₀ hC₁_pos.ne'
  have hc_h_le : c_h ≤ 1 := by nlinarith
  have hc_h_inv : c_h⁻¹ = C₁ := inv_inv C₁
  have hs₀_pos : 0 < s₀ := div_pos hR_u (by linarith)
  have hs₀_mul : C₁ * s₀ = R_u / 16 := by
    dsimp [s₀]
    have h16 : (16 : ℝ) * C₁ ≠ 0 := by linarith
    field_simp
  have hs₀_le : s₀ ≤ R_u / 16 := by nlinarith
  refine ⟨N, c, V, φ, P, r_small, r_big, h₀, c_h, C₁, s₀, L_lip, K_comp,
    hN_pos, by dsimp [r_small]; linarith, hR_u8, by dsimp [r_small, h₀, r_big]; linarith,
    hc_h_pos, hc_h_le, hC₁_ge, hs₀_pos, ?_, ?_, ?_, ?_, ?_⟩
  · exact isCompact_iUnion fun i =>
      (hK_fr.inter_right Metric.isClosed_closedBall).image (continuous_id.add continuous_const)
  · intro z hz
    obtain ⟨i, p, ⟨hp_fr, hp_cb⟩, rfl⟩ := Set.mem_iUnion.mp hz
    exact (chart_lift_mem_and_dist (hV_norm i) (hφ_lip i) (hφ_inv i) (hφ_chart i)
      hp_fr (Metric.mem_closedBall.mp hp_cb) hR_u8 le_rfl).1
  · ext q
    constructor
    · intro hq
      obtain ⟨i, hpP⟩ := Set.mem_iUnion.mp hq
      exact hpP.1
    · intro hq
      obtain ⟨p, hpt, hq_ball⟩ := Set.mem_iUnion₂.mp (ht_cov hq)
      let i : Fin N := e_fin.symm ⟨p, hpt⟩
      have hci : c i = p := by simp [c, e_fin, i]
      refine Set.mem_iUnion.mpr ⟨i, hq, ?_⟩
      rw [Metric.mem_ball, hci]
      have hqb := Metric.mem_ball.mp hq_ball
      dsimp [r_small]
      linarith
  · intro i
    refine ⟨hc_fr i, hV_norm i, hφ_lip i, hφ_inv i, hφ_chart i, Set.Subset.rfl, ?_, ?_, ?_⟩
    · intro p hp
      have hp_ball : p ∈ Metric.ball (c i) R_u := by
        rw [Metric.mem_ball]
        have hpb := Metric.mem_ball.mp hp.2
        dsimp [r_small] at hpb
        linarith
      exact chart_graph_eq_of_mem_frontier (hV_norm i) (hφ_lip i) (hφ_inv i) (hφ_chart i)
        hp.1 hp_ball
    · intro p hp
      exact Set.mem_iUnion.mpr ⟨i, p, ⟨hp.1, Metric.ball_subset_closedBall hp.2⟩, rfl⟩
    · intro p hp h hh_pos hh_le
      have hp_dist : dist p (c i) ≤ R_u / 4 := (Metric.mem_ball.mp hp.2).le
      obtain ⟨hz_mem, hz_dist_c⟩ :=
        chart_lift_mem_and_dist (hV_norm i) (hφ_lip i) (hφ_inv i) (hφ_chart i)
          hp.1 hp_dist hh_pos hh_le
      let z : Cn n := p + (h : ℂ) • V i
      refine ⟨hz_mem, ?_, ?_⟩
      · change c_h * h ≤ Metric.infDist z (frontier Ω)
        rw [Metric.le_infDist hfr_ne]
        intro q hq_fr
        by_cases hq_ball : q ∈ Metric.ball (c i) R_u
        · have hq_eq : (⟪V i, q - c i⟫_ℂ).re = φ i q :=
            chart_graph_eq_of_mem_frontier (hV_norm i) (hφ_lip i) (hφ_inv i) (hφ_chart i)
              hq_fr hq_ball
          have hp_ball : p ∈ Metric.ball (c i) R_u := by
            rw [Metric.mem_ball]
            linarith
          have hp_eq : (⟪V i, p - c i⟫_ℂ).re = φ i p :=
            chart_graph_eq_of_mem_frontier (hV_norm i) (hφ_lip i) (hφ_inv i) (hφ_chart i)
              hp.1 hp_ball
          have hle := chart_height_le_mul_norm_sub (hV_norm i) (hφ_lip i) hq_eq z
          have hz_eq : (⟪V i, z - c i⟫_ℂ).re - φ i z = h := by
            change (⟪V i, p + (h : ℂ) • V i - c i⟫_ℂ).re - φ i (p + (h : ℂ) • V i) = h
            rw [hφ_inv i p h, inner_re_add_real_smul (hV_norm i) p (c i) h, hp_eq]
            ring
          rw [hz_eq, ← dist_eq_norm] at hle
          change h ≤ C₁ * dist z q at hle
          nlinarith [dist_nonneg (x := z) (y := q)]
        · rw [Metric.mem_ball, not_lt] at hq_ball
          have htri := dist_triangle_left q (c i) z
          have h_le_dist : h ≤ dist z q := by
            dsimp [h₀] at hh_le
            linarith
          nlinarith [dist_nonneg (x := z) (y := q)]
      · have hle := bdist_le_dist_of_mem_frontier z hp.1
        have hz_dist_p : dist z p = h := by
          change dist (p + (h : ℂ) • V i) p = h
          rw [dist_eq_norm, add_sub_cancel_left, norm_real_smul_of_norm_one (hV_norm i) h,
            abs_of_pos hh_pos]
        linarith
  · intro x hx y hy hsep
    have hbx_nn : 0 ≤ bdist Ω x := bdist_nonneg Ω x
    have hby_nn : 0 ≤ bdist Ω y := bdist_nonneg Ω y
    have hxy_nn : 0 ≤ ‖x - y‖ := norm_nonneg (x - y)
    have hbx_lt : bdist Ω x < s₀ := by
      unfold boundarySep at hsep
      linarith
    have hby_lt : bdist Ω y < s₀ := by
      unfold boundarySep at hsep
      linarith
    have hxy_bx_lt : ‖x - y‖ + bdist Ω x < s₀ := by
      unfold boundarySep at hsep
      linarith
    obtain ⟨q_x, hqx_fr, hqx_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne x
    obtain ⟨q_y, hqy_fr, hqy_dist⟩ := isClosed_frontier.exists_infDist_eq_dist hfr_ne y
    change bdist Ω x = dist x q_x at hqx_dist
    change bdist Ω y = dist y q_y at hqy_dist
    obtain ⟨p₀, hp₀t, hqx_p₀⟩ := Set.mem_iUnion₂.mp (ht_cov hqx_fr)
    let i : Fin N := e_fin.symm ⟨p₀, hp₀t⟩
    have hci : c i = p₀ := by simp [c, e_fin, i]
    have hqx_ci : dist q_x (c i) < R_u / 8 := by
      rw [hci]
      exact Metric.mem_ball.mp hqx_p₀
    have hqx_ball : q_x ∈ Metric.ball (c i) R_u := by
      rw [Metric.mem_ball]
      linarith
    have hx_ci : dist x (c i) < 3 * R_u / 16 := by
      have htri := dist_triangle x q_x (c i)
      linarith
    have hy_x : dist y x = ‖x - y‖ := by
      rw [dist_comm, dist_eq_norm]
    have hy_ci : dist y (c i) < 3 * R_u / 16 := by
      have htri1 := dist_triangle y x (c i)
      have htri2 := dist_triangle x q_x (c i)
      linarith
    have hqy_ci : dist q_y (c i) < R_u := by
      have htri := dist_triangle q_y y (c i)
      have hqy_y : dist q_y y = bdist Ω y := by rw [dist_comm, ← hqy_dist]
      linarith
    have hqy_ball : q_y ∈ Metric.ball (c i) R_u := Metric.mem_ball.mpr hqy_ci
    have hbx_C₁ : (1 + (L_lip : ℝ)) * bdist Ω x < R_u / 16 := by
      change C₁ * bdist Ω x < R_u / 16
      nlinarith
    have hby_C₁ : (1 + (L_lip : ℝ)) * bdist Ω y < R_u / 16 := by
      change C₁ * bdist Ω y < R_u / 16
      nlinarith
    let t_x : ℝ := (⟪V i, x - c i⟫_ℂ).re - φ i x
    let p_x : Cn n := x - (t_x : ℂ) • V i
    let t_y : ℝ := (⟪V i, y - c i⟫_ℂ).re - φ i y
    let p_y : Cn n := y - (t_y : ℂ) • V i
    obtain ⟨hpx_P, htx_pos, htx_lt, hx_eq, htx_le⟩ :=
      chart_proj_mem_patch hR_u (hV_norm i) (hφ_lip i) (hφ_inv i) (hφ_chart i)
        hx hx_ci hqx_fr hqx_ball hqx_dist hbx_C₁
    obtain ⟨hpy_P, hty_pos, hty_lt, hy_eq, hty_le⟩ :=
      chart_proj_mem_patch hR_u (hV_norm i) (hφ_lip i) (hφ_inv i) (hφ_chart i)
        hy hy_ci hqy_fr hqy_ball hqy_dist hby_C₁
    refine ⟨i, p_x, p_y, t_x, t_y, hpx_P, hpy_P, htx_pos, htx_lt, hty_pos, hty_lt,
      hx_eq, hy_eq, ?_, ?_, ?_⟩
    · rw [hc_h_inv]
      exact htx_le
    · rw [hc_h_inv]
      exact hty_le
    · have hdiff : p_x - p_y = (x - y) + ((t_y - t_x : ℝ) : ℂ) • V i :=
        sub_real_smul_sub x y (V i) t_x t_y
      have hnorm_le : ‖p_x - p_y‖ ≤ ‖x - y‖ + |t_y - t_x| := by
        rw [hdiff]
        calc ‖(x - y) + ((t_y - t_x : ℝ) : ℂ) • V i‖
            ≤ ‖x - y‖ + ‖((t_y - t_x : ℝ) : ℂ) • V i‖ := norm_add_le _ _
          _ = ‖x - y‖ + |t_y - t_x| := by
              rw [norm_real_smul_of_norm_one (hV_norm i) (t_y - t_x)]
      have habs_le : |t_y - t_x| ≤ t_x + t_y := abs_le.mpr ⟨by linarith, by linarith⟩
      change t_x ≤ C₁ * bdist Ω x at htx_le
      change t_y ≤ C₁ * bdist Ω y at hty_le
      unfold boundarySep
      nlinarith

end CConvexGromov.Paper
