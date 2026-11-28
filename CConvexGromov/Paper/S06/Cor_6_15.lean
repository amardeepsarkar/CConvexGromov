import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Paper.S02.Lem_2_4
import CConvexGromov.Paper.S06.Thm_6_1
import CConvexGromov.Paper.S06.Cor_6_9

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Corollary 6.15: Boundary extension of surjective Kobayashi isometries

Paper reference: Section 6.6, Corollary 6.15 (`[cor:isometry]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped Topology

section Aux

private lemma exists_seq_mem_tendsto_of_mem_closure {n : ℕ} {S : Set (Cn n)} {p : Cn n}
    (hp : p ∈ closure S) :
    ∃ x : ℕ → Cn n, (∀ j : ℕ, x j ∈ S) ∧ Filter.Tendsto x Filter.atTop (𝓝 p) := by
  have hex : ∀ j : ℕ, ∃ w ∈ S, dist w p < 1 / ((j : ℝ) + 1) := by
    intro j
    obtain ⟨w, hwS, hdist⟩ := Metric.mem_closure_iff.mp hp (1 / ((j : ℝ) + 1)) (by positivity)
    exact ⟨w, hwS, by rwa [dist_comm]⟩
  choose x hxS hx_dist using hex
  refine ⟨x, hxS, Metric.tendsto_atTop.mpr fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun j hj => (hx_dist j).trans ?_⟩
  have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  rw [div_lt_iff₀ hj_pos]
  have h1 : 1 < ε * (N : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hε).mp hN
  have hN_le : (N : ℝ) ≤ (j : ℝ) + 1 := by
    have : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
    linarith
  exact h1.trans_le (mul_le_mul_of_nonneg_left hN_le hε.le)

private lemma continuousOn_of_kobayashi_isometry {n : ℕ} {Ω₁ Ω₂ : Set (Cn n)}
    (htop₁ : InducesTopologyOn (kobayashiDist Ω₁) Ω₁)
    (htop₂ : InducesTopologyOn (kobayashiDist Ω₂) Ω₂)
    {F : Cn n → Cn n} (hmaps : Set.MapsTo F Ω₁ Ω₂)
    (hiso : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, kobayashiDist Ω₂ (F x) (F y) = kobayashiDist Ω₁ x y) :
    ContinuousOn F Ω₁ := by
  intro x hx
  rw [ContinuousWithinAt, Filter.tendsto_def]
  intro U hU
  obtain ⟨r, hr, hsub⟩ :=
    (inducesTopologyOn_iff.mp htop₂ (F x) (hmaps hx)).2 U (mem_nhdsWithin_of_mem_nhds hU)
  filter_upwards [self_mem_nhdsWithin,
    (inducesTopologyOn_iff.mp htop₁ x hx).1 r hr] with y hyΩ₁ hd
  exact hsub (F y) (hmaps hyΩ₁) (by rwa [hiso x hx y hyΩ₁])

private lemma exists_kobayashi_isometry_inv {n : ℕ} {Ω₁ Ω₂ : Set (Cn n)}
    (hm₁ : IsMetricOn (kobayashiDist Ω₁) Ω₁)
    (hm₂ : IsMetricOn (kobayashiDist Ω₂) Ω₂)
    {F : Cn n → Cn n} (hmaps : Set.MapsTo F Ω₁ Ω₂) (hsurj : Set.SurjOn F Ω₁ Ω₂)
    (hiso : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, kobayashiDist Ω₂ (F x) (F y) = kobayashiDist Ω₁ x y) :
    ∃ G : Cn n → Cn n,
      Set.MapsTo G Ω₂ Ω₁ ∧
      (∀ x ∈ Ω₁, G (F x) = x) ∧
      (∀ y ∈ Ω₂, F (G y) = y) ∧
      (∀ u ∈ Ω₂, ∀ v ∈ Ω₂, kobayashiDist Ω₁ (G u) (G v) = kobayashiDist Ω₂ u v) := by
  classical
  have hinj : Set.InjOn F Ω₁ := by
    intro x hx y hy hFxy
    apply hm₁.eq_of_dist_eq_zero hx hy
    rw [← hiso x hx y hy, hFxy, hm₂.self (hmaps hy)]
  have hex : ∀ y, y ∈ Ω₂ → ∃ x, x ∈ Ω₁ ∧ F x = y := fun y hy => hsurj hy
  let G : Cn n → Cn n := fun y =>
    if hy : y ∈ Ω₂ then Classical.choose (hex y hy) else 0
  have hG_spec : ∀ y (hy : y ∈ Ω₂), G y ∈ Ω₁ ∧ F (G y) = y := by
    intro y hy
    have hdif : G y = Classical.choose (hex y hy) := by simp [G, hy]
    rw [hdif]
    exact Classical.choose_spec (hex y hy)
  refine ⟨G, fun y hy => (hG_spec y hy).1, ?_, fun y hy => (hG_spec y hy).2, ?_⟩
  · intro x hx
    have hFx : F x ∈ Ω₂ := hmaps hx
    exact hinj (hG_spec (F x) hFx).1 hx (hG_spec (F x) hFx).2
  · intro u hu v hv
    rw [← hiso (G u) (hG_spec u hu).1 (G v) (hG_spec v hv).1,
      (hG_spec u hu).2, (hG_spec v hv).2]

private lemma exists_boundary_extension_one_way {n : ℕ} (hn : 1 ≤ n) (Ω₁ Ω₂ : Set (Cn n))
    (hb₁ : Bornology.IsBounded Ω₁) (hc₁ : IsCConvex Ω₁)
    (hL₁ : HasLipschitzBoundary Ω₁) (hG₁ : IsGromovHyperbolicFor (kobayashiDist Ω₁) Ω₁)
    (m₁ C_r₁ : ℝ) (hm₁ : 1 ≤ m₁) (hCr₁ : 0 < C_r₁)
    (hmc₁ : ∀ z ∈ Ω₁, ∀ v : Cn n, v ≠ 0 → dirRadius Ω₁ z v ≤ C_r₁ * bdist Ω₁ z ^ (1 / m₁))
    (hb₂ : Bornology.IsBounded Ω₂) (hc₂ : IsCConvex Ω₂)
    (hL₂ : HasLipschitzBoundary Ω₂) (hG₂ : IsGromovHyperbolicFor (kobayashiDist Ω₂) Ω₂)
    (m₂ C_r₂ : ℝ) (hm₂ : 1 ≤ m₂) (hCr₂ : 0 < C_r₂)
    (hmc₂ : ∀ z ∈ Ω₂, ∀ v : Cn n, v ≠ 0 → dirRadius Ω₂ z v ≤ C_r₂ * bdist Ω₂ z ^ (1 / m₂))
    (F : Cn n → Cn n) (hmaps : Set.MapsTo F Ω₁ Ω₂)
    (hiso : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, kobayashiDist Ω₂ (F x) (F y) = kobayashiDist Ω₁ x y) :
    ∃ Fbar : Cn n → Cn n,
      ContinuousOn Fbar (closure Ω₁) ∧
      Set.MapsTo Fbar (closure Ω₁) (closure Ω₂) ∧
      Set.EqOn Fbar F Ω₁ ∧
      Set.MapsTo Fbar (frontier Ω₁) (frontier Ω₂) := by
  classical
  have hF_cont : ContinuousOn F Ω₁ :=
    continuousOn_of_kobayashi_isometry
      (lem_2_4_2 Ω₁ hb₁ hc₁).1.inducesTopologyOn
      (lem_2_4_2 Ω₂ hb₂ hc₂).1.inducesTopologyOn hmaps hiso
  obtain ⟨o₁, ho₁⟩ := hc₁.nonempty
  let o₂ : Cn n := F o₁
  have ho₂ : o₂ ∈ Ω₂ := hmaps ho₁
  let R₁ : ℝ := max 1 (3 * Metric.diam Ω₁) + 1
  have hR₁ : max 1 (3 * Metric.diam Ω₁) < R₁ := lt_add_one _
  obtain ⟨A₁, B₁, hA₁, hB₁, hlog₁⟩ := thm_6_1_log_upper hn Ω₁ hb₁ hc₁ hL₁ o₁ ho₁ R₁ hR₁
  let R₂ : ℝ := max 1 (3 * Metric.diam Ω₂) + 1
  have hR₂ : max 1 (3 * Metric.diam Ω₂) < R₂ := lt_add_one _
  obtain ⟨A₂, B₂, hA₂, hB₂, hlog₂⟩ := thm_6_1_log_upper hn Ω₂ hb₂ hc₂ hL₂ o₂ ho₂ R₂ hR₂
  obtain ⟨hseq₁_grom, hseq₁_eq, _⟩ :=
    thm_6_1_boundary_seq hn Ω₁ hb₁ hc₁ hL₁ hG₁ m₁ C_r₁ hm₁ hCr₁ hmc₁ o₁ ho₁ R₁ A₁ B₁ hR₁ hA₁ hB₁
      hlog₁
  obtain ⟨hseq₂_grom, hseq₂_eq, _⟩ :=
    thm_6_1_boundary_seq hn Ω₂ hb₂ hc₂ hL₂ hG₂ m₂ C_r₂ hm₂ hCr₂ hmc₂ o₂ ho₂ R₂ A₂ B₂ hR₂ hA₂ hB₂
      hlog₂
  have hgrom_eq : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁,
      gromovProductAt (kobayashiDist Ω₂) o₂ (F x) (F y) =
        gromovProductAt (kobayashiDist Ω₁) o₁ x y := by
    intro x hx y hy
    simp only [gromovProductAt, o₂, hiso o₁ ho₁ x hx, hiso o₁ ho₁ y hy, hiso x hx y hy]
  have hbdy_lim : ∀ p, p ∈ frontier Ω₁ → ∃ q, q ∈ frontier Ω₂ ∧
      ∀ y : ℕ → Cn n, (∀ j : ℕ, y j ∈ Ω₁) →
        Filter.Tendsto y Filter.atTop (𝓝 p) →
        Filter.Tendsto (fun j => F (y j)) Filter.atTop (𝓝 q) := by
    intro p hp
    obtain ⟨x₀, hx₀_mem, hx₀_lim⟩ := exists_seq_mem_tendsto_of_mem_closure hp.1
    have hg₁ := (hseq₁_grom x₀ hx₀_mem).mpr ⟨p, hp, hx₀_lim⟩
    have hfun₀ :
        (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω₂) o₂ (F (x₀ jk.1)) (F (x₀ jk.2))) =
          (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω₁) o₁ (x₀ jk.1) (x₀ jk.2)) :=
      funext fun jk => hgrom_eq (x₀ jk.1) (hx₀_mem jk.1) (x₀ jk.2) (hx₀_mem jk.2)
    have hg₂ : Filter.Tendsto
        (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω₂) o₂ (F (x₀ jk.1)) (F (x₀ jk.2)))
        (Filter.atTop ×ˢ Filter.atTop) Filter.atTop := by
      rwa [hfun₀]
    obtain ⟨q, hq_fr, hFx₀_lim⟩ :=
      (hseq₂_grom (fun j => F (x₀ j)) (fun j => hmaps (hx₀_mem j))).mp hg₂
    refine ⟨q, hq_fr, fun y hy_mem hy_lim => ?_⟩
    have heq₁ := (hseq₁_eq p hp x₀ y hx₀_mem hy_mem hx₀_lim).mpr hy_lim
    have hfun_y :
        (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω₂) o₂ (F (x₀ jk.1)) (F (y jk.2))) =
          (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω₁) o₁ (x₀ jk.1) (y jk.2)) :=
      funext fun jk => hgrom_eq (x₀ jk.1) (hx₀_mem jk.1) (y jk.2) (hy_mem jk.2)
    have heq₂ : Filter.Tendsto
        (fun jk : ℕ × ℕ => gromovProductAt (kobayashiDist Ω₂) o₂ (F (x₀ jk.1)) (F (y jk.2)))
        (Filter.atTop ×ˢ Filter.atTop) Filter.atTop := by
      rwa [hfun_y]
    exact (hseq₂_eq q hq_fr (fun j => F (x₀ j)) (fun j => F (y j))
      (fun j => hmaps (hx₀_mem j)) (fun j => hmaps (hy_mem j)) hFx₀_lim).mp heq₂
  let Fbar : Cn n → Cn n := fun z =>
    if z ∈ Ω₁ then F z
    else if hz : z ∈ frontier Ω₁ then Classical.choose (hbdy_lim z hz)
    else 0
  have hFbar_eq : Set.EqOn Fbar F Ω₁ := fun z hz => by simp [Fbar, hz]
  have hnot_in_of_fr : ∀ p ∈ frontier Ω₁, p ∉ Ω₁ := by
    intro p hp hpΩ₁
    apply hp.2
    rwa [hc₁.isOpen.interior_eq]
  have hFbar_fr_spec : ∀ p (hp : p ∈ frontier Ω₁),
      Fbar p ∈ frontier Ω₂ ∧
        ∀ y : ℕ → Cn n, (∀ j : ℕ, y j ∈ Ω₁) →
          Filter.Tendsto y Filter.atTop (𝓝 p) →
          Filter.Tendsto (fun j => F (y j)) Filter.atTop (𝓝 (Fbar p)) := by
    intro p hp
    have hp_eq : Fbar p = Classical.choose (hbdy_lim p hp) := by
      simp [Fbar, hnot_in_of_fr p hp, hp]
    rw [hp_eq]
    exact Classical.choose_spec (hbdy_lim p hp)
  have hFbar_fr : Set.MapsTo Fbar (frontier Ω₁) (frontier Ω₂) :=
    fun p hp => (hFbar_fr_spec p hp).1
  have hmem_fr_of_cl_not_in : ∀ z ∈ closure Ω₁, z ∉ Ω₁ → z ∈ frontier Ω₁ := by
    intro z hz_cl hz_not
    exact ⟨hz_cl, by rwa [hc₁.isOpen.interior_eq]⟩
  have hFbar_maps : Set.MapsTo Fbar (closure Ω₁) (closure Ω₂) := by
    intro z hz
    by_cases hzΩ₁ : z ∈ Ω₁
    · rw [hFbar_eq hzΩ₁]
      exact subset_closure (hmaps hzΩ₁)
    · exact frontier_subset_closure (hFbar_fr (hmem_fr_of_cl_not_in z hz hzΩ₁))
  have h_approx : ∀ z ∈ closure Ω₁, ∀ η : ℝ, 0 < η →
      ∃ w ∈ Ω₁, dist w z < η ∧ dist (F w) (Fbar z) < η := by
    intro z hz η hη
    by_cases hzΩ₁ : z ∈ Ω₁
    · refine ⟨z, hzΩ₁, by simp [hη], ?_⟩
      rw [hFbar_eq hzΩ₁, dist_self]
      exact hη
    · have hz_fr : z ∈ frontier Ω₁ := hmem_fr_of_cl_not_in z hz hzΩ₁
      obtain ⟨y, hy_mem, hy_lim⟩ := exists_seq_mem_tendsto_of_mem_closure hz
      have hFy_lim := (hFbar_fr_spec z hz_fr).2 y hy_mem hy_lim
      obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.mp hy_lim η hη
      obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hFy_lim η hη
      let k := max N₁ N₂
      exact ⟨y k, hy_mem k, hN₁ k (le_max_left _ _), hN₂ k (le_max_right _ _)⟩
  have hFbar_cont : ContinuousOn Fbar (closure Ω₁) := by
    rw [Metric.continuousOn_iff]
    intro z₀ hz₀ ε hε
    by_cases hz₀_in : z₀ ∈ Ω₁
    · obtain ⟨r₁, hr₁, hball⟩ := Metric.isOpen_iff.mp hc₁.isOpen z₀ hz₀_in
      obtain ⟨r₂, hr₂, hclose⟩ := Metric.continuousOn_iff.mp hF_cont z₀ hz₀_in ε hε
      refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun z _ hdist => ?_⟩
      have hz_in : z ∈ Ω₁ := hball (Metric.mem_ball.mpr (hdist.trans_le (min_le_left _ _)))
      rw [hFbar_eq hz_in, hFbar_eq hz₀_in]
      exact hclose z hz_in (hdist.trans_le (min_le_right _ _))
    · have hz₀_fr : z₀ ∈ frontier Ω₁ := hmem_fr_of_cl_not_in z₀ hz₀ hz₀_in
      by_contra! hbad
      have hstep : ∀ j : ℕ, ∃ w ∈ Ω₁,
          dist w z₀ < 1 / ((j : ℝ) + 1) ∧ ε / 2 ≤ dist (F w) (Fbar z₀) := by
        intro j
        let δ_j : ℝ := (1 / ((j : ℝ) + 1)) / 2
        have hδ_j : 0 < δ_j := by positivity
        obtain ⟨z, hz_cl, hzz₀, hdist_ge⟩ := hbad δ_j hδ_j
        obtain ⟨w, hwΩ₁, hwz, hFw⟩ :=
          h_approx z hz_cl (min δ_j (ε / 2)) (lt_min hδ_j (half_pos hε))
        refine ⟨w, hwΩ₁, ?_, ?_⟩
        · have hwz_δ : dist w z < δ_j := hwz.trans_le (min_le_left _ _)
          have hsum : δ_j + δ_j = 1 / ((j : ℝ) + 1) := by
            dsimp [δ_j]
            ring
          calc dist w z₀ ≤ dist w z + dist z z₀ := dist_triangle w z z₀
            _ < δ_j + δ_j := add_lt_add hwz_δ hzz₀
            _ = 1 / ((j : ℝ) + 1) := hsum
        · have hFw_half : dist (Fbar z) (F w) < ε / 2 := by
            rw [dist_comm]
            exact hFw.trans_le (min_le_right _ _)
          have htri : dist (Fbar z) (Fbar z₀) ≤ dist (Fbar z) (F w) + dist (F w) (Fbar z₀) :=
            dist_triangle _ _ _
          linarith
      choose w hw_mem hw_step using hstep
      have hw_lim : Filter.Tendsto w Filter.atTop (𝓝 z₀) := by
        refine Metric.tendsto_atTop.mpr fun η hη => ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / η)
        refine ⟨N, fun j hj => (hw_step j).1.trans ?_⟩
        have hj_pos : (0 : ℝ) < (j : ℝ) + 1 := by positivity
        rw [div_lt_iff₀ hj_pos]
        have h1 : 1 < η * (N : ℝ) := by
          rw [mul_comm]
          exact (div_lt_iff₀ hη).mp hN
        have hN_le : (N : ℝ) ≤ (j : ℝ) + 1 := by
          have : (N : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj
          linarith
        exact h1.trans_le (mul_le_mul_of_nonneg_left hN_le hη.le)
      have hFw_lim := (hFbar_fr_spec z₀ hz₀_fr).2 w hw_mem hw_lim
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hFw_lim (ε / 2) (half_pos hε)
      have hlt := hN N le_rfl
      have hge := (hw_step N).2
      linarith
  exact ⟨Fbar, hFbar_cont, hFbar_maps, hFbar_eq, hFbar_fr⟩

private lemma left_inv_on_closure_of_eqOn {n : ℕ} {Ω₁ Ω₂ : Set (Cn n)}
    {F G Fbar Fbar_inv : Cn n → Cn n}
    (hmaps : Set.MapsTo F Ω₁ Ω₂)
    (hGF : ∀ x ∈ Ω₁, G (F x) = x)
    (hFbar_cont : ContinuousOn Fbar (closure Ω₁))
    (hFbar_maps : Set.MapsTo Fbar (closure Ω₁) (closure Ω₂))
    (hFbar_eq : Set.EqOn Fbar F Ω₁)
    (hFbar_inv_cont : ContinuousOn Fbar_inv (closure Ω₂))
    (hFbar_inv_eq : Set.EqOn Fbar_inv G Ω₂) :
    ∀ x ∈ closure Ω₁, Fbar_inv (Fbar x) = x := by
  intro x hx
  have hcomp_cont : ContinuousOn (Fbar_inv ∘ Fbar) (closure Ω₁) :=
    hFbar_inv_cont.comp hFbar_cont hFbar_maps
  by_contra hne
  have hpos : 0 < dist ((Fbar_inv ∘ Fbar) x) x := dist_pos.mpr hne
  obtain ⟨δ, hδ, hclose⟩ :=
    Metric.continuousOn_iff.mp hcomp_cont x hx (dist ((Fbar_inv ∘ Fbar) x) x / 2) (half_pos hpos)
  obtain ⟨y, hyΩ₁, hy_dist⟩ :=
    Metric.mem_closure_iff.mp hx (min δ (dist ((Fbar_inv ∘ Fbar) x) x / 2))
      (lt_min hδ (half_pos hpos))
  have hy_cl : y ∈ closure Ω₁ := subset_closure hyΩ₁
  have hyx_δ : dist y x < δ := by
    rw [dist_comm]
    exact hy_dist.trans_le (min_le_left _ _)
  have hyx_half : dist y x < dist ((Fbar_inv ∘ Fbar) x) x / 2 := by
    rw [dist_comm]
    exact hy_dist.trans_le (min_le_right _ _)
  have hval : (Fbar_inv ∘ Fbar) y = y := by
    simp only [Function.comp_apply, hFbar_eq hyΩ₁, hFbar_inv_eq (hmaps hyΩ₁), hGF y hyΩ₁]
  have hc := hclose y hy_cl hyx_δ
  rw [hval] at hc
  have htri : dist ((Fbar_inv ∘ Fbar) x) x ≤ dist y ((Fbar_inv ∘ Fbar) x) + dist y x := by
    rw [dist_comm y ((Fbar_inv ∘ Fbar) x)]
    exact dist_triangle _ _ _
  linarith

private lemma holder_bound_one_way {n : ℕ} (hn : 1 ≤ n) (Ω₁ Ω₂ : Set (Cn n))
    (hb₁ : Bornology.IsBounded Ω₁) (hc₁ : IsCConvex Ω₁)
    (hL₁ : HasLipschitzBoundary Ω₁) (hG₁ : IsGromovHyperbolicFor (kobayashiDist Ω₁) Ω₁)
    (m₁ C_r₁ : ℝ) (hm₁ : 1 ≤ m₁) (hCr₁ : 0 < C_r₁)
    (hmc₁ : ∀ z ∈ Ω₁, ∀ v : Cn n, v ≠ 0 → dirRadius Ω₁ z v ≤ C_r₁ * bdist Ω₁ z ^ (1 / m₁))
    (o₁ : Cn n) (ho₁ : o₁ ∈ Ω₁) (R₁ A₁ B₁ : ℝ)
    (hR₁ : max 1 (3 * Metric.diam Ω₁) < R₁) (hA₁ : 0 ≤ A₁) (hB₁ : 0 < B₁)
    (hlog₁ : ∀ z ∈ Ω₁, kobayashiDist Ω₁ o₁ z ≤ A₁ + B₁ * Real.log (R₁ / bdist Ω₁ z))
    (hb₂ : Bornology.IsBounded Ω₂) (hc₂ : IsCConvex Ω₂)
    (hL₂ : HasLipschitzBoundary Ω₂) (hG₂ : IsGromovHyperbolicFor (kobayashiDist Ω₂) Ω₂)
    (m₂ C_r₂ : ℝ) (hm₂ : 1 ≤ m₂) (hCr₂ : 0 < C_r₂)
    (hmc₂ : ∀ z ∈ Ω₂, ∀ v : Cn n, v ≠ 0 → dirRadius Ω₂ z v ≤ C_r₂ * bdist Ω₂ z ^ (1 / m₂))
    (o₂ : Cn n) (ho₂ : o₂ ∈ Ω₂) (R₂ A₂ B₂ : ℝ)
    (hR₂ : max 1 (3 * Metric.diam Ω₂) < R₂) (hA₂ : 0 ≤ A₂) (hB₂ : 0 < B₂)
    (hlog₂ : ∀ z ∈ Ω₂, kobayashiDist Ω₂ o₂ z ≤ A₂ + B₂ * Real.log (R₂ / bdist Ω₂ z))
    (F Fbar : Cn n → Cn n) (hmaps : Set.MapsTo F Ω₁ Ω₂)
    (hiso : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, kobayashiDist Ω₂ (F x) (F y) = kobayashiDist Ω₁ x y)
    (hFbar_cont : ContinuousOn Fbar (closure Ω₁))
    (hFbar_eq : Set.EqOn Fbar F Ω₁)
    (hFbar_fr : Set.MapsTo Fbar (frontier Ω₁) (frontier Ω₂))
    (hFbar_inj : Set.InjOn Fbar (frontier Ω₁)) :
    ∃ K : ℝ, 0 < K ∧
      ∀ p ∈ frontier Ω₁, ∀ q ∈ frontier Ω₁,
        ‖Fbar p - Fbar q‖ ≤ K * ‖p - q‖ ^ (1 / (4 * B₂ * m₂)) := by
  have hR₁_pos : 0 < R₁ := by linarith [le_max_left (1 : ℝ) (3 * Metric.diam Ω₁)]
  have hR₂_pos : 0 < R₂ := by linarith [le_max_left (1 : ℝ) (3 * Metric.diam Ω₂)]
  have hm₂_pos : 0 < m₂ := by linarith
  have hB₂m₂_pos : 0 < B₂ * m₂ := mul_pos hB₂ hm₂_pos
  obtain ⟨C₀₁, _, hbdy₁⟩ := (thm_6_1_boundary_seq hn Ω₁ hb₁ hc₁ hL₁ hG₁ m₁ C_r₁ hm₁ hCr₁ hmc₁
    o₁ ho₁ R₁ A₁ B₁ hR₁ hA₁ hB₁ hlog₁).2.2
  obtain ⟨C₀₂, _, hbdy₂⟩ := (thm_6_1_boundary_seq hn Ω₂ hb₂ hc₂ hL₂ hG₂ m₂ C_r₂ hm₂ hCr₂ hmc₂
    o₂ ho₂ R₂ A₂ B₂ hR₂ hA₂ hB₂ hlog₂).2.2
  have hm₂_met : IsMetricOn (kobayashiDist Ω₂) Ω₂ := hG₂.isMetricOn
  let D_shift : ℝ := kobayashiDist Ω₂ (F o₁) o₂
  let M : ℝ := C₀₁ + C₀₂ + 2 + D_shift
  let α : ℝ := 1 / (4 * B₂ * m₂)
  let L_const : ℝ := (B₂ * m₂ * Real.log R₂ + M - (1 / 4 : ℝ) * Real.log R₁) / (B₂ * m₂)
  let K : ℝ := Real.exp L_const
  have hK_pos : 0 < K := Real.exp_pos L_const
  refine ⟨K, hK_pos, fun p hp q hq => ?_⟩
  rcases eq_or_ne p q with rfl | hpq
  · simp only [sub_self, norm_zero]
    exact mul_nonneg hK_pos.le (Real.rpow_nonneg le_rfl _)
  · have hpq_pos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
    have hpq_F : Fbar p ≠ Fbar q := fun h => hpq (hFbar_inj hp hq h)
    have hFpq_pos : 0 < ‖Fbar p - Fbar q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq_F)
    obtain ⟨x, hx_mem, hx_lim⟩ := exists_seq_mem_tendsto_of_mem_closure hp.1
    obtain ⟨y, hy_mem, hy_lim⟩ := exists_seq_mem_tendsto_of_mem_closure hq.1
    have hF_seq : ∀ {r : Cn n}, r ∈ frontier Ω₁ → ∀ z : ℕ → Cn n,
        (∀ j : ℕ, z j ∈ Ω₁) → Filter.Tendsto z Filter.atTop (𝓝 r) →
        Filter.Tendsto (fun j => F (z j)) Filter.atTop (𝓝 (Fbar r)) := by
      intro r hr z hz_mem hz_lim
      refine Metric.tendsto_atTop.mpr fun ε hε => ?_
      obtain ⟨δ, hδ, hclose⟩ := Metric.continuousOn_iff.mp hFbar_cont r hr.1 ε hε
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hz_lim δ hδ
      refine ⟨N, fun j hj => ?_⟩
      rw [← hFbar_eq (hz_mem j)]
      exact hclose (z j) (subset_closure (hz_mem j)) (hN j hj)
    have hFx_lim := hF_seq hp x hx_mem hx_lim
    have hFy_lim := hF_seq hq y hy_mem hy_lim
    have hev₁ := hbdy₁ p hp q hq hpq x y hx_mem hy_mem hx_lim hy_lim 1 zero_lt_one
    have hev₂ := hbdy₂ (Fbar p) (hFbar_fr hp) (Fbar q) (hFbar_fr hq) hpq_F
      (fun j => F (x j)) (fun j => F (y j))
      (fun j => hmaps (hx_mem j)) (fun j => hmaps (hy_mem j)) hFx_lim hFy_lim 1 zero_lt_one
    rw [Filter.eventually_atTop] at hev₁ hev₂
    obtain ⟨N₁, hN₁⟩ := hev₁
    obtain ⟨N₂, hN₂⟩ := hev₂
    let j := max N₁ N₂
    have hj₁ := (hN₁ j (le_max_left _ _)).1
    have hj₂ := (hN₂ j (le_max_right _ _)).2
    have hgrom_eq :
        gromovProductAt (kobayashiDist Ω₂) (F o₁) (F (x j)) (F (y j)) =
          gromovProductAt (kobayashiDist Ω₁) o₁ (x j) (y j) := by
      simp only [gromovProductAt, hiso o₁ ho₁ (x j) (hx_mem j),
        hiso o₁ ho₁ (y j) (hy_mem j), hiso (x j) (hx_mem j) (y j) (hy_mem j)]
    have hgrom_shift :
        gromovProductAt (kobayashiDist Ω₁) o₁ (x j) (y j) ≤
          gromovProductAt (kobayashiDist Ω₂) o₂ (F (x j)) (F (y j)) + D_shift := by
      have habs := abs_gromovProductAt_sub_le_basepoint hm₂_met
        (hmaps ho₁) ho₂ (hmaps (hx_mem j)) (hmaps (hy_mem j))
      have hle := (abs_le.mp habs).2
      rw [hgrom_eq] at hle
      dsimp [D_shift]
      linarith
    have hcomb :
        (1 / 4 : ℝ) * Real.log (R₁ / ‖p - q‖) - M ≤
          B₂ * m₂ * Real.log (R₂ / ‖Fbar p - Fbar q‖) := by
      dsimp [M]
      linarith
    rw [Real.log_div hR₁_pos.ne' hpq_pos.ne',
      Real.log_div hR₂_pos.ne' hFpq_pos.ne'] at hcomb
    have hmul_le :
        B₂ * m₂ * Real.log ‖Fbar p - Fbar q‖ ≤
          B₂ * m₂ * (L_const + α * Real.log ‖p - q‖) := by
      have hrhs :
          B₂ * m₂ * (L_const + α * Real.log ‖p - q‖) =
            B₂ * m₂ * Real.log R₂ + M - (1 / 4 : ℝ) * Real.log R₁ +
              (1 / 4 : ℝ) * Real.log ‖p - q‖ := by
        dsimp [L_const, α]
        have hne : B₂ * m₂ ≠ 0 := hB₂m₂_pos.ne'
        field_simp [hne, hB₂.ne', hm₂_pos.ne']
      rw [hrhs]
      linarith
    have hlog_le : Real.log ‖Fbar p - Fbar q‖ ≤ L_const + α * Real.log ‖p - q‖ :=
      le_of_mul_le_mul_left hmul_le hB₂m₂_pos
    calc ‖Fbar p - Fbar q‖
        = Real.exp (Real.log ‖Fbar p - Fbar q‖) := (Real.exp_log hFpq_pos).symm
      _ ≤ Real.exp (L_const + α * Real.log ‖p - q‖) := Real.exp_le_exp.mpr hlog_le
      _ = Real.exp L_const * Real.exp (α * Real.log ‖p - q‖) := Real.exp_add _ _
      _ = K * ‖p - q‖ ^ α := by
          rw [Real.rpow_def_of_pos hpq_pos]
          dsimp [K]
          congr 2
          ring

private theorem cor_6_15_aux {n : ℕ} (hn : 1 ≤ n) (Ω₁ Ω₂ : Set (Cn n))
    (hb₁ : Bornology.IsBounded Ω₁) (hc₁ : IsCConvex Ω₁)
    (hL₁ : HasLipschitzBoundary Ω₁) (hG₁ : IsGromovHyperbolicFor (kobayashiDist Ω₁) Ω₁)
    (m₁ C_r₁ : ℝ) (hm₁ : 1 ≤ m₁) (hCr₁ : 0 < C_r₁)
    (hmc₁ : ∀ z ∈ Ω₁, ∀ v : Cn n, v ≠ 0 → dirRadius Ω₁ z v ≤ C_r₁ * bdist Ω₁ z ^ (1 / m₁))
    (hb₂ : Bornology.IsBounded Ω₂) (hc₂ : IsCConvex Ω₂)
    (hL₂ : HasLipschitzBoundary Ω₂) (hG₂ : IsGromovHyperbolicFor (kobayashiDist Ω₂) Ω₂)
    (m₂ C_r₂ : ℝ) (hm₂ : 1 ≤ m₂) (hCr₂ : 0 < C_r₂)
    (hmc₂ : ∀ z ∈ Ω₂, ∀ v : Cn n, v ≠ 0 → dirRadius Ω₂ z v ≤ C_r₂ * bdist Ω₂ z ^ (1 / m₂))
    (F : Cn n → Cn n) (hmaps : Set.MapsTo F Ω₁ Ω₂) (hsurj : Set.SurjOn F Ω₁ Ω₂)
    (hiso : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, kobayashiDist Ω₂ (F x) (F y) = kobayashiDist Ω₁ x y) :
    ∃ (Fbar Fbar_inv : Cn n → Cn n),
      ContinuousOn Fbar (closure Ω₁) ∧
      ContinuousOn Fbar_inv (closure Ω₂) ∧
      Set.MapsTo Fbar (closure Ω₁) (closure Ω₂) ∧
      Set.MapsTo Fbar_inv (closure Ω₂) (closure Ω₁) ∧
      (∀ x ∈ closure Ω₁, Fbar_inv (Fbar x) = x) ∧
      (∀ y ∈ closure Ω₂, Fbar (Fbar_inv y) = y) ∧
      Set.EqOn Fbar F Ω₁ ∧
      Set.MapsTo Fbar (frontier Ω₁) (frontier Ω₂) ∧
      Set.MapsTo Fbar_inv (frontier Ω₂) (frontier Ω₁) ∧
      (∀ (o₁ : Cn n), o₁ ∈ Ω₁ → ∀ (R₁ A₁ B₁ : ℝ),
        max 1 (3 * Metric.diam Ω₁) < R₁ → 0 ≤ A₁ → 0 < B₁ →
        (∀ z ∈ Ω₁, kobayashiDist Ω₁ o₁ z ≤ A₁ + B₁ * Real.log (R₁ / bdist Ω₁ z)) →
        ∀ (o₂ : Cn n), o₂ ∈ Ω₂ → ∀ (R₂ A₂ B₂ : ℝ),
        max 1 (3 * Metric.diam Ω₂) < R₂ → 0 ≤ A₂ → 0 < B₂ →
        (∀ z ∈ Ω₂, kobayashiDist Ω₂ o₂ z ≤ A₂ + B₂ * Real.log (R₂ / bdist Ω₂ z)) →
        ∃ C : ℝ, 0 < C ∧
          (∀ p ∈ frontier Ω₁, ∀ q ∈ frontier Ω₁,
            ‖Fbar p - Fbar q‖ ≤ C * ‖p - q‖ ^ (1 / (4 * B₂ * m₂))) ∧
          (∀ u ∈ frontier Ω₂, ∀ v ∈ frontier Ω₂,
            ‖Fbar_inv u - Fbar_inv v‖ ≤ C * ‖u - v‖ ^ (1 / (4 * B₁ * m₁)))) ∧
      ((∀ p ∈ frontier Ω₁, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
          0 < r ∧ r ≤ 1 / 2 ∧
          IsLocalDefiningFunction 1 Ω₁ p ρ ∧
          w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
          MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
          (∀ q ∈ frontier Ω₁ ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
          (∀ q₁ ∈ frontier Ω₁ ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω₁ ∩ Metric.ball p r,
            ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖)) →
        (∀ p ∈ frontier Ω₂, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
          0 < r ∧ r ≤ 1 / 2 ∧
          IsLocalDefiningFunction 1 Ω₂ p ρ ∧
          w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
          MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
          (∀ q ∈ frontier Ω₂ ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
          (∀ q₁ ∈ frontier Ω₂ ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω₂ ∩ Metric.ball p r,
            ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖)) →
        ∃ C : ℝ, 0 < C ∧
          (∀ p ∈ frontier Ω₁, ∀ q ∈ frontier Ω₁,
            ‖Fbar p - Fbar q‖ ≤ C * ‖p - q‖ ^ (1 / (2 * m₂))) ∧
          (∀ u ∈ frontier Ω₂, ∀ v ∈ frontier Ω₂,
            ‖Fbar_inv u - Fbar_inv v‖ ≤ C * ‖u - v‖ ^ (1 / (2 * m₁)))) := by
  obtain ⟨G, hG_maps, hGF, hFG, hG_iso⟩ :=
    exists_kobayashi_isometry_inv hG₁.isMetricOn hG₂.isMetricOn hmaps hsurj hiso
  obtain ⟨Fbar, hFbar_cont, hFbar_maps, hFbar_eq, hFbar_fr⟩ :=
    exists_boundary_extension_one_way hn Ω₁ Ω₂ hb₁ hc₁ hL₁ hG₁ m₁ C_r₁ hm₁ hCr₁ hmc₁
      hb₂ hc₂ hL₂ hG₂ m₂ C_r₂ hm₂ hCr₂ hmc₂ F hmaps hiso
  obtain ⟨Fbar_inv, hFbar_inv_cont, hFbar_inv_maps, hFbar_inv_eq, hFbar_inv_fr⟩ :=
    exists_boundary_extension_one_way hn Ω₂ Ω₁ hb₂ hc₂ hL₂ hG₂ m₂ C_r₂ hm₂ hCr₂ hmc₂
      hb₁ hc₁ hL₁ hG₁ m₁ C_r₁ hm₁ hCr₁ hmc₁ G hG_maps hG_iso
  have hleft_inv : ∀ x ∈ closure Ω₁, Fbar_inv (Fbar x) = x :=
    left_inv_on_closure_of_eqOn hmaps hGF hFbar_cont hFbar_maps hFbar_eq
      hFbar_inv_cont hFbar_inv_eq
  have hright_inv : ∀ y ∈ closure Ω₂, Fbar (Fbar_inv y) = y :=
    left_inv_on_closure_of_eqOn hG_maps hFG hFbar_inv_cont hFbar_inv_maps hFbar_inv_eq
      hFbar_cont hFbar_eq
  have hFbar_inj : Set.InjOn Fbar (frontier Ω₁) := by
    intro p hp q hq h
    calc p = Fbar_inv (Fbar p) := (hleft_inv p hp.1).symm
      _ = Fbar_inv (Fbar q) := congrArg Fbar_inv h
      _ = q := hleft_inv q hq.1
  have hFbar_inv_inj : Set.InjOn Fbar_inv (frontier Ω₂) := by
    intro u hu v hv h
    calc u = Fbar (Fbar_inv u) := (hright_inv u hu.1).symm
      _ = Fbar (Fbar_inv v) := congrArg Fbar h
      _ = v := hright_inv v hv.1
  have hgen : ∀ (o₁ : Cn n), o₁ ∈ Ω₁ → ∀ (R₁ A₁ B₁ : ℝ),
      max 1 (3 * Metric.diam Ω₁) < R₁ → 0 ≤ A₁ → 0 < B₁ →
      (∀ z ∈ Ω₁, kobayashiDist Ω₁ o₁ z ≤ A₁ + B₁ * Real.log (R₁ / bdist Ω₁ z)) →
      ∀ (o₂ : Cn n), o₂ ∈ Ω₂ → ∀ (R₂ A₂ B₂ : ℝ),
      max 1 (3 * Metric.diam Ω₂) < R₂ → 0 ≤ A₂ → 0 < B₂ →
      (∀ z ∈ Ω₂, kobayashiDist Ω₂ o₂ z ≤ A₂ + B₂ * Real.log (R₂ / bdist Ω₂ z)) →
      ∃ C : ℝ, 0 < C ∧
        (∀ p ∈ frontier Ω₁, ∀ q ∈ frontier Ω₁,
          ‖Fbar p - Fbar q‖ ≤ C * ‖p - q‖ ^ (1 / (4 * B₂ * m₂))) ∧
        (∀ u ∈ frontier Ω₂, ∀ v ∈ frontier Ω₂,
          ‖Fbar_inv u - Fbar_inv v‖ ≤ C * ‖u - v‖ ^ (1 / (4 * B₁ * m₁))) := by
    intro o₁ ho₁ R₁ A₁ B₁ hR₁ hA₁ hB₁ hlog₁ o₂ ho₂ R₂ A₂ B₂ hR₂ hA₂ hB₂ hlog₂
    obtain ⟨K₁₂, hK₁₂_pos, hK₁₂_bd⟩ :=
      holder_bound_one_way hn Ω₁ Ω₂ hb₁ hc₁ hL₁ hG₁ m₁ C_r₁ hm₁ hCr₁ hmc₁
        o₁ ho₁ R₁ A₁ B₁ hR₁ hA₁ hB₁ hlog₁
        hb₂ hc₂ hL₂ hG₂ m₂ C_r₂ hm₂ hCr₂ hmc₂
        o₂ ho₂ R₂ A₂ B₂ hR₂ hA₂ hB₂ hlog₂
        F Fbar hmaps hiso hFbar_cont hFbar_eq hFbar_fr hFbar_inj
    obtain ⟨K₂₁, _, hK₂₁_bd⟩ :=
      holder_bound_one_way hn Ω₂ Ω₁ hb₂ hc₂ hL₂ hG₂ m₂ C_r₂ hm₂ hCr₂ hmc₂
        o₂ ho₂ R₂ A₂ B₂ hR₂ hA₂ hB₂ hlog₂
        hb₁ hc₁ hL₁ hG₁ m₁ C_r₁ hm₁ hCr₁ hmc₁
        o₁ ho₁ R₁ A₁ B₁ hR₁ hA₁ hB₁ hlog₁
        G Fbar_inv hG_maps hG_iso hFbar_inv_cont hFbar_inv_eq hFbar_inv_fr hFbar_inv_inj
    refine ⟨max K₁₂ K₂₁, lt_max_of_lt_left hK₁₂_pos, ?_, ?_⟩
    · intro p hp q hq
      exact (hK₁₂_bd p hp q hq).trans
        (mul_le_mul_of_nonneg_right (le_max_left K₁₂ K₂₁) (Real.rpow_nonneg (norm_nonneg _) _))
    · intro u hu v hv
      exact (hK₂₁_bd u hu v hv).trans
        (mul_le_mul_of_nonneg_right (le_max_right K₁₂ K₂₁) (Real.rpow_nonneg (norm_nonneg _) _))
  refine ⟨Fbar, Fbar_inv, hFbar_cont, hFbar_inv_cont, hFbar_maps, hFbar_inv_maps,
    hleft_inv, hright_inv, hFbar_eq, hFbar_fr, hFbar_inv_fr, hgen, ?_⟩
  intro hdini₁ hdini₂
  obtain ⟨o₁, ho₁⟩ := hc₁.nonempty
  let R₁ : ℝ := max 1 (3 * Metric.diam Ω₁) + 1
  have hR₁ : max 1 (3 * Metric.diam Ω₁) < R₁ := lt_add_one _
  obtain ⟨A₁, hA₁, hlog₁⟩ :=
    cor_6_9_log_upper hn Ω₁ hc₁.isDomain hb₁ hdini₁ o₁ ho₁ R₁ hR₁
  obtain ⟨o₂, ho₂⟩ := hc₂.nonempty
  let R₂ : ℝ := max 1 (3 * Metric.diam Ω₂) + 1
  have hR₂ : max 1 (3 * Metric.diam Ω₂) < R₂ := lt_add_one _
  obtain ⟨A₂, hA₂, hlog₂⟩ :=
    cor_6_9_log_upper hn Ω₂ hc₂.isDomain hb₂ hdini₂ o₂ ho₂ R₂ hR₂
  obtain ⟨C, hC_pos, hpq, huv⟩ :=
    hgen o₁ ho₁ R₁ A₁ (1 / 2) hR₁ hA₁ (by norm_num) hlog₁
      o₂ ho₂ R₂ A₂ (1 / 2) hR₂ hA₂ (by norm_num) hlog₂
  have hexp₂ : (1 : ℝ) / (4 * (1 / 2 : ℝ) * m₂) = 1 / (2 * m₂) := by ring
  have hexp₁ : (1 : ℝ) / (4 * (1 / 2 : ℝ) * m₁) = 1 / (2 * m₁) := by ring
  refine ⟨C, hC_pos, ?_, ?_⟩
  · intro p hp q hq
    simpa only [hexp₂] using hpq p hp q hq
  · intro u hu v hv
    simpa only [hexp₁] using huv u hu v hv

end Aux

/-- [cor:isometry] **Corollary 6.15, Part 1** (Homeomorphic closure extension and bi-Hölder boundary
estimates `(6.28)`–`(6.29)` for general `(B₁, B₂)`). For `i = 1, 2`, let `Ωᵢ ⋐ ℂⁿ` (`n ≥ 1`) satisfy
the hypotheses of Theorem 6.1 with exponent `mᵢ ≥ 1` in `(6.1)` and constant `Bᵢ > 0` in `(6.3)`.
Then every surjective Kobayashi isometry `F : Ω₁ → Ω₂` extends to a homeomorphism
`Fbar : closure Ω₁ ↔ closure Ω₂` (with continuous inverse `Fbar_inv`) carrying `frontier Ω₁`
bijectively onto `frontier Ω₂`, and there exists `C > 0` such that
`‖Fbar p - Fbar q‖ ≤ C * ‖p - q‖ ^ (1 / (4 * B₂ * m₂))` for all `p, q ∈ frontier Ω₁` and
`‖Fbar_inv u - Fbar_inv v‖ ≤ C * ‖u - v‖ ^ (1 / (4 * B₁ * m₁))` for all `u, v ∈ frontier Ω₂`. -/
theorem cor_6_15_general {n : ℕ} (hn : 1 ≤ n) (Ω₁ Ω₂ : Set (Cn n))
    (hb₁ : Bornology.IsBounded Ω₁) (hc₁ : IsCConvex Ω₁)
    (hL₁ : HasLipschitzBoundary Ω₁) (hG₁ : IsGromovHyperbolicFor (kobayashiDist Ω₁) Ω₁)
    (m₁ C_r₁ : ℝ) (hm₁ : 1 ≤ m₁) (hCr₁ : 0 < C_r₁)
    (hmc₁ : ∀ z ∈ Ω₁, ∀ v : Cn n, v ≠ 0 → dirRadius Ω₁ z v ≤ C_r₁ * bdist Ω₁ z ^ (1 / m₁))
    (o₁ : Cn n) (ho₁ : o₁ ∈ Ω₁) (R₁ A₁ B₁ : ℝ)
    (hR₁ : max 1 (3 * Metric.diam Ω₁) < R₁) (hA₁ : 0 ≤ A₁) (hB₁ : 0 < B₁)
    (hlog₁ : ∀ z ∈ Ω₁, kobayashiDist Ω₁ o₁ z ≤ A₁ + B₁ * Real.log (R₁ / bdist Ω₁ z))
    (hb₂ : Bornology.IsBounded Ω₂) (hc₂ : IsCConvex Ω₂)
    (hL₂ : HasLipschitzBoundary Ω₂) (hG₂ : IsGromovHyperbolicFor (kobayashiDist Ω₂) Ω₂)
    (m₂ C_r₂ : ℝ) (hm₂ : 1 ≤ m₂) (hCr₂ : 0 < C_r₂)
    (hmc₂ : ∀ z ∈ Ω₂, ∀ v : Cn n, v ≠ 0 → dirRadius Ω₂ z v ≤ C_r₂ * bdist Ω₂ z ^ (1 / m₂))
    (o₂ : Cn n) (ho₂ : o₂ ∈ Ω₂) (R₂ A₂ B₂ : ℝ)
    (hR₂ : max 1 (3 * Metric.diam Ω₂) < R₂) (hA₂ : 0 ≤ A₂) (hB₂ : 0 < B₂)
    (hlog₂ : ∀ z ∈ Ω₂, kobayashiDist Ω₂ o₂ z ≤ A₂ + B₂ * Real.log (R₂ / bdist Ω₂ z))
    (F : Cn n → Cn n) (hmaps : Set.MapsTo F Ω₁ Ω₂) (hsurj : Set.SurjOn F Ω₁ Ω₂)
    (hiso : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, kobayashiDist Ω₂ (F x) (F y) = kobayashiDist Ω₁ x y) :
    ∃ (Fbar Fbar_inv : Cn n → Cn n) (C : ℝ),
      0 < C ∧
      ContinuousOn Fbar (closure Ω₁) ∧
      ContinuousOn Fbar_inv (closure Ω₂) ∧
      Set.MapsTo Fbar (closure Ω₁) (closure Ω₂) ∧
      Set.MapsTo Fbar_inv (closure Ω₂) (closure Ω₁) ∧
      (∀ x ∈ closure Ω₁, Fbar_inv (Fbar x) = x) ∧
      (∀ y ∈ closure Ω₂, Fbar (Fbar_inv y) = y) ∧
      Set.EqOn Fbar F Ω₁ ∧
      Set.MapsTo Fbar (frontier Ω₁) (frontier Ω₂) ∧
      Set.MapsTo Fbar_inv (frontier Ω₂) (frontier Ω₁) ∧
      (∀ p ∈ frontier Ω₁, ∀ q ∈ frontier Ω₁,
        ‖Fbar p - Fbar q‖ ≤ C * ‖p - q‖ ^ (1 / (4 * B₂ * m₂))) ∧
      (∀ u ∈ frontier Ω₂, ∀ v ∈ frontier Ω₂,
        ‖Fbar_inv u - Fbar_inv v‖ ≤ C * ‖u - v‖ ^ (1 / (4 * B₁ * m₁))) := by
  obtain ⟨Fbar, Fbar_inv, h1, h2, h3, h4, h5, h6, h7, h8, h9, hgen, _⟩ :=
    cor_6_15_aux hn Ω₁ Ω₂ hb₁ hc₁ hL₁ hG₁ m₁ C_r₁ hm₁ hCr₁ hmc₁
      hb₂ hc₂ hL₂ hG₂ m₂ C_r₂ hm₂ hCr₂ hmc₂ F hmaps hsurj hiso
  obtain ⟨C, hC, hpq, huv⟩ :=
    hgen o₁ ho₁ R₁ A₁ B₁ hR₁ hA₁ hB₁ hlog₁ o₂ ho₂ R₂ A₂ B₂ hR₂ hA₂ hB₂ hlog₂
  exact ⟨Fbar, Fbar_inv, C, hC, h1, h2, h3, h4, h5, h6, h7, h8, h9, hpq, huv⟩

/-- [cor:isometry] **Corollary 6.15, Part 2** (Sharpened bi-Hölder boundary exponents
`1 / (2 * m₂)` and `1 / (2 * m₁)` when both boundaries are Dini-smooth). If in addition both
`∂Ω₁` and `∂Ω₂` are `C¹` Dini-smooth, then every surjective Kobayashi isometry `F : Ω₁ → Ω₂`
extends to a homeomorphism `Fbar : closure Ω₁ ↔ closure Ω₂` (with continuous inverse `Fbar_inv`)
satisfying the boundary Hölder bounds with exponents `1 / (2 * m₂)` and `1 / (2 * m₁)`. -/
theorem cor_6_15_dini {n : ℕ} (hn : 1 ≤ n) (Ω₁ Ω₂ : Set (Cn n))
    (hb₁ : Bornology.IsBounded Ω₁) (hc₁ : IsCConvex Ω₁)
    (hL₁ : HasLipschitzBoundary Ω₁) (hG₁ : IsGromovHyperbolicFor (kobayashiDist Ω₁) Ω₁)
    (m₁ C_r₁ : ℝ) (hm₁ : 1 ≤ m₁) (hCr₁ : 0 < C_r₁)
    (hmc₁ : ∀ z ∈ Ω₁, ∀ v : Cn n, v ≠ 0 → dirRadius Ω₁ z v ≤ C_r₁ * bdist Ω₁ z ^ (1 / m₁))
    (hdini₁ : ∀ p ∈ frontier Ω₁, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsLocalDefiningFunction 1 Ω₁ p ρ ∧
      w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
      (∀ q ∈ frontier Ω₁ ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
      (∀ q₁ ∈ frontier Ω₁ ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω₁ ∩ Metric.ball p r,
        ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖))
    (hb₂ : Bornology.IsBounded Ω₂) (hc₂ : IsCConvex Ω₂)
    (hL₂ : HasLipschitzBoundary Ω₂) (hG₂ : IsGromovHyperbolicFor (kobayashiDist Ω₂) Ω₂)
    (m₂ C_r₂ : ℝ) (hm₂ : 1 ≤ m₂) (hCr₂ : 0 < C_r₂)
    (hmc₂ : ∀ z ∈ Ω₂, ∀ v : Cn n, v ≠ 0 → dirRadius Ω₂ z v ≤ C_r₂ * bdist Ω₂ z ^ (1 / m₂))
    (hdini₂ : ∀ p ∈ frontier Ω₂, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsLocalDefiningFunction 1 Ω₂ p ρ ∧
      w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
      (∀ q ∈ frontier Ω₂ ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
      (∀ q₁ ∈ frontier Ω₂ ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω₂ ∩ Metric.ball p r,
        ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖))
    (F : Cn n → Cn n) (hmaps : Set.MapsTo F Ω₁ Ω₂) (hsurj : Set.SurjOn F Ω₁ Ω₂)
    (hiso : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, kobayashiDist Ω₂ (F x) (F y) = kobayashiDist Ω₁ x y) :
    ∃ (Fbar Fbar_inv : Cn n → Cn n) (C : ℝ),
      0 < C ∧
      ContinuousOn Fbar (closure Ω₁) ∧
      ContinuousOn Fbar_inv (closure Ω₂) ∧
      Set.MapsTo Fbar (closure Ω₁) (closure Ω₂) ∧
      Set.MapsTo Fbar_inv (closure Ω₂) (closure Ω₁) ∧
      (∀ x ∈ closure Ω₁, Fbar_inv (Fbar x) = x) ∧
      (∀ y ∈ closure Ω₂, Fbar (Fbar_inv y) = y) ∧
      Set.EqOn Fbar F Ω₁ ∧
      Set.MapsTo Fbar (frontier Ω₁) (frontier Ω₂) ∧
      Set.MapsTo Fbar_inv (frontier Ω₂) (frontier Ω₁) ∧
      (∀ p ∈ frontier Ω₁, ∀ q ∈ frontier Ω₁,
        ‖Fbar p - Fbar q‖ ≤ C * ‖p - q‖ ^ (1 / (2 * m₂))) ∧
      (∀ u ∈ frontier Ω₂, ∀ v ∈ frontier Ω₂,
        ‖Fbar_inv u - Fbar_inv v‖ ≤ C * ‖u - v‖ ^ (1 / (2 * m₁))) := by
  obtain ⟨Fbar, Fbar_inv, h1, h2, h3, h4, h5, h6, h7, h8, h9, _, hdini_part⟩ :=
    cor_6_15_aux hn Ω₁ Ω₂ hb₁ hc₁ hL₁ hG₁ m₁ C_r₁ hm₁ hCr₁ hmc₁
      hb₂ hc₂ hL₂ hG₂ m₂ C_r₂ hm₂ hCr₂ hmc₂ F hmaps hsurj hiso
  obtain ⟨C, hC, hpq, huv⟩ := hdini_part hdini₁ hdini₂
  exact ⟨Fbar, Fbar_inv, C, hC, h1, h2, h3, h4, h5, h6, h7, h8, h9, hpq, huv⟩

/-- [cor:isometry] **Corollary 6.15** (Boundary extension of isometries). For `i = 1, 2`, let
`Ωᵢ ⋐ ℂⁿ` (`n ≥ 1`) satisfy the hypotheses of Theorem 6.1 with exponent `mᵢ ≥ 1` in `(6.1)`. Then
every surjective Kobayashi isometry `F : Ω₁ → Ω₂` extends to a homeomorphism
`Fbar : closure Ω₁ ↔ closure Ω₂` (with continuous inverse `Fbar_inv`) carrying `frontier Ω₁`
bijectively onto `frontier Ω₂` such that:
1. *(General Hölder bounds `(6.28)`–`(6.29)`)* Whenever `(o₁, R₁, A₁, B₁)` and `(o₂, R₂, A₂, B₂)`
 satisfy the logarithmic upper bound `(6.3)` on `Ω₁` and `Ω₂` respectively, there exists `C > 0`
 such that
 `‖Fbar p - Fbar q‖ ≤ C * ‖p - q‖ ^ (1 / (4 * B₂ * m₂))` on `frontier Ω₁` and
 `‖Fbar_inv u - Fbar_inv v‖ ≤ C * ‖u - v‖ ^ (1 / (4 * B₁ * m₁))` on `frontier Ω₂`.
2. *(Dini-smooth sharpening)* If both `∂Ω₁` and `∂Ω₂` are `C¹` Dini-smooth, there exists `C > 0`
 such that the displayed boundary Hölder bounds hold with exponents `1 / (2 * m₂)` and
 `1 / (2 * m₁)`.

Encoding notes:
- Exact hypotheses: `B₁, B₂` are required to satisfy `(6.3)`, and the conclusion includes full
 homeomorphicity (`Fbar_inv` and continuity of the inverse), the inverse Hölder estimate
 `(6.29)`, and omitted the Dini-smooth sharpening. All four are restored here.
- Constant dependency: `Fbar` and `Fbar_inv` depend only on `(Ω₁, Ω₂, F)` (unique by density of
 `Ωᵢ` in `closure Ωᵢ`), while `C > 0` is chosen after `F` (and `(oᵢ, Rᵢ, Aᵢ, Bᵢ)` / Dini data) and
 before boundary point pairs `(p, q)` and `(u, v)`.
- Multi-part split: accompanied by standalone `cor_6_15_general` and `cor_6_15_dini`. -/
theorem cor_6_15 {n : ℕ} (hn : 1 ≤ n) (Ω₁ Ω₂ : Set (Cn n))
    (hb₁ : Bornology.IsBounded Ω₁) (hc₁ : IsCConvex Ω₁)
    (hL₁ : HasLipschitzBoundary Ω₁) (hG₁ : IsGromovHyperbolicFor (kobayashiDist Ω₁) Ω₁)
    (m₁ C_r₁ : ℝ) (hm₁ : 1 ≤ m₁) (hCr₁ : 0 < C_r₁)
    (hmc₁ : ∀ z ∈ Ω₁, ∀ v : Cn n, v ≠ 0 → dirRadius Ω₁ z v ≤ C_r₁ * bdist Ω₁ z ^ (1 / m₁))
    (hb₂ : Bornology.IsBounded Ω₂) (hc₂ : IsCConvex Ω₂)
    (hL₂ : HasLipschitzBoundary Ω₂) (hG₂ : IsGromovHyperbolicFor (kobayashiDist Ω₂) Ω₂)
    (m₂ C_r₂ : ℝ) (hm₂ : 1 ≤ m₂) (hCr₂ : 0 < C_r₂)
    (hmc₂ : ∀ z ∈ Ω₂, ∀ v : Cn n, v ≠ 0 → dirRadius Ω₂ z v ≤ C_r₂ * bdist Ω₂ z ^ (1 / m₂))
    (F : Cn n → Cn n) (hmaps : Set.MapsTo F Ω₁ Ω₂) (hsurj : Set.SurjOn F Ω₁ Ω₂)
    (hiso : ∀ x ∈ Ω₁, ∀ y ∈ Ω₁, kobayashiDist Ω₂ (F x) (F y) = kobayashiDist Ω₁ x y) :
    ∃ (Fbar Fbar_inv : Cn n → Cn n),
      ContinuousOn Fbar (closure Ω₁) ∧
      ContinuousOn Fbar_inv (closure Ω₂) ∧
      Set.MapsTo Fbar (closure Ω₁) (closure Ω₂) ∧
      Set.MapsTo Fbar_inv (closure Ω₂) (closure Ω₁) ∧
      (∀ x ∈ closure Ω₁, Fbar_inv (Fbar x) = x) ∧
      (∀ y ∈ closure Ω₂, Fbar (Fbar_inv y) = y) ∧
      Set.EqOn Fbar F Ω₁ ∧
      Set.MapsTo Fbar (frontier Ω₁) (frontier Ω₂) ∧
      Set.MapsTo Fbar_inv (frontier Ω₂) (frontier Ω₁) ∧
      (∀ (o₁ : Cn n), o₁ ∈ Ω₁ → ∀ (R₁ A₁ B₁ : ℝ),
        max 1 (3 * Metric.diam Ω₁) < R₁ → 0 ≤ A₁ → 0 < B₁ →
        (∀ z ∈ Ω₁, kobayashiDist Ω₁ o₁ z ≤ A₁ + B₁ * Real.log (R₁ / bdist Ω₁ z)) →
        ∀ (o₂ : Cn n), o₂ ∈ Ω₂ → ∀ (R₂ A₂ B₂ : ℝ),
        max 1 (3 * Metric.diam Ω₂) < R₂ → 0 ≤ A₂ → 0 < B₂ →
        (∀ z ∈ Ω₂, kobayashiDist Ω₂ o₂ z ≤ A₂ + B₂ * Real.log (R₂ / bdist Ω₂ z)) →
        ∃ C : ℝ, 0 < C ∧
          (∀ p ∈ frontier Ω₁, ∀ q ∈ frontier Ω₁,
            ‖Fbar p - Fbar q‖ ≤ C * ‖p - q‖ ^ (1 / (4 * B₂ * m₂))) ∧
          (∀ u ∈ frontier Ω₂, ∀ v ∈ frontier Ω₂,
            ‖Fbar_inv u - Fbar_inv v‖ ≤ C * ‖u - v‖ ^ (1 / (4 * B₁ * m₁)))) ∧
      ((∀ p ∈ frontier Ω₁, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
          0 < r ∧ r ≤ 1 / 2 ∧
          IsLocalDefiningFunction 1 Ω₁ p ρ ∧
          w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
          MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
          (∀ q ∈ frontier Ω₁ ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
          (∀ q₁ ∈ frontier Ω₁ ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω₁ ∩ Metric.ball p r,
            ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖)) →
        (∀ p ∈ frontier Ω₂, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
          0 < r ∧ r ≤ 1 / 2 ∧
          IsLocalDefiningFunction 1 Ω₂ p ρ ∧
          w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
          MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
          (∀ q ∈ frontier Ω₂ ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
          (∀ q₁ ∈ frontier Ω₂ ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω₂ ∩ Metric.ball p r,
            ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖)) →
        ∃ C : ℝ, 0 < C ∧
          (∀ p ∈ frontier Ω₁, ∀ q ∈ frontier Ω₁,
            ‖Fbar p - Fbar q‖ ≤ C * ‖p - q‖ ^ (1 / (2 * m₂))) ∧
          (∀ u ∈ frontier Ω₂, ∀ v ∈ frontier Ω₂,
            ‖Fbar_inv u - Fbar_inv v‖ ≤ C * ‖u - v‖ ^ (1 / (2 * m₁)))) := by
  exact cor_6_15_aux hn Ω₁ Ω₂ hb₁ hc₁ hL₁ hG₁ m₁ C_r₁ hm₁ hCr₁ hmc₁
    hb₂ hc₂ hL₂ hG₂ m₂ C_r₂ hm₂ hCr₂ hmc₂ F hmaps hsurj hiso

end CConvexGromov.Paper
