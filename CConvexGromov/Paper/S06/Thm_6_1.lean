import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Paper.S06.Lem_6_5
import CConvexGromov.Paper.S06.Lem_6_6
import CConvexGromov.Paper.S06.Lem_6_7

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Theorem 6.1: Quantitative Euclidean and Gromov boundary comparison

Paper reference: Section 6, Theorem 6.1 (`[thm:boundary-comparison]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped Topology

section Aux

private lemma tendsto_boundarySep {n : ℕ} (Ω : Set (Cn n))
    {ι : Type*} {l : Filter ι} {u v : ι → Cn n} {p q : Cn n}
    (hu : Filter.Tendsto u l (𝓝 p)) (hv : Filter.Tendsto v l (𝓝 q)) :
    Filter.Tendsto (fun i => boundarySep Ω (u i) (v i)) l (𝓝 (boundarySep Ω p q)) := by
  unfold boundarySep
  exact (((hu.sub hv).norm).add (((continuous_bdist Ω).tendsto p).comp hu)).add
    (((continuous_bdist Ω).tendsto q).comp hv)

private lemma boundarySep_of_mem_frontier {n : ℕ} {Ω : Set (Cn n)} {p q : Cn n}
    (hp : p ∈ frontier Ω) (hq : q ∈ frontier Ω) :
    boundarySep Ω p q = ‖p - q‖ := by
  simp [boundarySep, bdist_eq_zero_of_mem_frontier hp, bdist_eq_zero_of_mem_frontier hq]

private lemma tendsto_diag_of_prod {α : Type*} {f : ℕ × ℕ → α} {l : Filter α}
    (h : Filter.Tendsto f (Filter.atTop ×ˢ Filter.atTop) l) :
    Filter.Tendsto (fun j : ℕ => f (j, j)) Filter.atTop l := by
  rw [Filter.tendsto_def] at h ⊢
  intro s hs
  rcases Filter.mem_prod_iff.mp (h s hs) with ⟨a, ha, b, hb, hab⟩
  filter_upwards [ha, hb] with j hja hjb
  exact hab (Set.mk_mem_prod hja hjb)

private lemma tendsto_atTop_of_tendsto_boundarySep_zero {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Cn n)} (hopen : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {P : Cn n → Cn n → ℝ} {R c_lo C₀ : ℝ} (hR : 0 < R) (hclo : 0 < c_lo)
    (hlo : ∀ x ∈ Ω, ∀ y ∈ Ω, c_lo * Real.log (R / boundarySep Ω x y) - C₀ ≤ P x y)
    {ι : Type*} {l : Filter ι} {u v : ι → Cn n}
    (hu : ∀ i, u i ∈ Ω) (hv : ∀ i, v i ∈ Ω)
    (hzero : Filter.Tendsto (fun i => boundarySep Ω (u i) (v i)) l (𝓝 0)) :
    Filter.Tendsto (fun i => P (u i) (v i)) l Filter.atTop := by
  have hc_ne : Ωᶜ.Nonempty := compl_nonempty_of_isBounded hn hb
  rw [Filter.tendsto_atTop]
  intro M
  let E : ℝ := Real.exp ((M + C₀) / c_lo)
  have hE_pos : 0 < E := Real.exp_pos _
  let δ : ℝ := R / E
  have hδ_pos : 0 < δ := div_pos hR hE_pos
  filter_upwards [Metric.tendsto_nhds.mp hzero δ hδ_pos] with i hi
  have hs_pos : 0 < boundarySep Ω (u i) (v i) :=
    boundarySep_pos_of_isOpen hopen hc_ne (hu i) (v i)
  rw [Real.dist_eq, sub_zero, abs_of_pos hs_pos] at hi
  have hdiv : E ≤ R / boundarySep Ω (u i) (v i) := by
    have h1 : R / δ ≤ R / boundarySep Ω (u i) (v i) :=
      div_le_div_of_nonneg_left hR.le hs_pos hi.le
    have h2 : R / δ = E := by
      dsimp [δ]
      field_simp [hR.ne', hE_pos.ne']
    rwa [h2] at h1
  have hlog : (M + C₀) / c_lo ≤ Real.log (R / boundarySep Ω (u i) (v i)) := by
    have h1 := Real.log_le_log hE_pos hdiv
    rwa [Real.log_exp] at h1
  have hmul : M + C₀ ≤ c_lo * Real.log (R / boundarySep Ω (u i) (v i)) := by
    calc M + C₀
        = c_lo * ((M + C₀) / c_lo) := (mul_div_cancel₀ (M + C₀) hclo.ne').symm
      _ ≤ c_lo * Real.log (R / boundarySep Ω (u i) (v i)) :=
          mul_le_mul_of_nonneg_left hlog hclo.le
  linarith [hlo (u i) (hu i) (v i) (hv i)]

private lemma tendsto_boundarySep_zero_of_tendsto_atTop {n : ℕ} (hn : 1 ≤ n)
    {Ω : Set (Cn n)} (hopen : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {P : Cn n → Cn n → ℝ} {R c_hi C₀ : ℝ} (hR : 0 < R) (hchi : 0 < c_hi)
    (hhi : ∀ x ∈ Ω, ∀ y ∈ Ω, P x y ≤ c_hi * Real.log (R / boundarySep Ω x y) + C₀)
    {ι : Type*} {l : Filter ι} {u v : ι → Cn n}
    (hu : ∀ i, u i ∈ Ω) (hv : ∀ i, v i ∈ Ω)
    (htop : Filter.Tendsto (fun i => P (u i) (v i)) l Filter.atTop) :
    Filter.Tendsto (fun i => boundarySep Ω (u i) (v i)) l (𝓝 0) := by
  have hc_ne : Ωᶜ.Nonempty := compl_nonempty_of_isBounded hn hb
  rw [Metric.tendsto_nhds]
  intro ε hε
  let M : ℝ := c_hi * Real.log (R / ε) + C₀
  filter_upwards [Filter.tendsto_atTop.mp htop (M + 1)] with i hi
  have hs_pos : 0 < boundarySep Ω (u i) (v i) :=
    boundarySep_pos_of_isOpen hopen hc_ne (hu i) (v i)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs_pos.le]
  by_contra! hge
  have hdiv : R / boundarySep Ω (u i) (v i) ≤ R / ε :=
    div_le_div_of_nonneg_left hR.le hε hge
  have hlog : Real.log (R / boundarySep Ω (u i) (v i)) ≤ Real.log (R / ε) :=
    Real.log_le_log (div_pos hR hs_pos) hdiv
  have hmul : c_hi * Real.log (R / boundarySep Ω (u i) (v i)) ≤ c_hi * Real.log (R / ε) :=
    mul_le_mul_of_nonneg_left hlog hchi.le
  have hup := hhi (u i) (hu i) (v i) (hv i)
  dsimp [M] at hi
  linarith

private lemma eventually_atTop_prod_self {p : ℕ × ℕ → Prop}
    (h : ∀ᶠ jk : ℕ × ℕ in Filter.atTop ×ˢ Filter.atTop, p jk) :
    ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, p (j, k) := by
  rcases Filter.mem_prod_iff.mp h with ⟨a, ha, b, hb, hab⟩
  rcases Filter.mem_atTop_sets.mp ha with ⟨N₁, hN₁⟩
  rcases Filter.mem_atTop_sets.mp hb with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun j hj k hk => ?_⟩
  exact hab (Set.mk_mem_prod (hN₁ j ((le_max_left N₁ N₂).trans hj))
    (hN₂ k ((le_max_right N₁ N₂).trans hk)))

private lemma cauchySeq_of_tendsto_boundarySep_zero {n : ℕ} {Ω : Set (Cn n)} {x : ℕ → Cn n}
    (hsep0 : Filter.Tendsto (fun jk : ℕ × ℕ => boundarySep Ω (x jk.1) (x jk.2))
      (Filter.atTop ×ˢ Filter.atTop) (𝓝 0)) :
    CauchySeq x := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop_prod_self (Metric.tendsto_nhds.mp hsep0 ε hε)
  refine ⟨N, fun j hj k hk => ?_⟩
  have hjk : dist (boundarySep Ω (x j) (x k)) 0 < ε := hN j hj k hk
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (boundarySep_nonneg Ω (x j) (x k))] at hjk
  rw [dist_eq_norm]
  exact (norm_sub_le_boundarySep Ω (x j) (x k)).trans_lt hjk

private lemma boundary_seq_part1 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hopen : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {P : Cn n → Cn n → ℝ} {R c_lo c_hi C₀ : ℝ}
    (hR : 0 < R) (hclo : 0 < c_lo) (hchi : 0 < c_hi)
    (hP : ∀ x ∈ Ω, ∀ y ∈ Ω,
      c_lo * Real.log (R / boundarySep Ω x y) - C₀ ≤ P x y ∧
      P x y ≤ c_hi * Real.log (R / boundarySep Ω x y) + C₀)
    (x : ℕ → Cn n) (hx : ∀ j : ℕ, x j ∈ Ω) :
    Filter.Tendsto (fun jk : ℕ × ℕ => P (x jk.1) (x jk.2))
      (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
      ∃ p ∈ frontier Ω, Filter.Tendsto x Filter.atTop (𝓝 p) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  constructor
  · intro htop
    have hsep0 : Filter.Tendsto (fun jk : ℕ × ℕ => boundarySep Ω (x jk.1) (x jk.2))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) :=
      tendsto_boundarySep_zero_of_tendsto_atTop hn hopen hb hR hchi
        (fun z hz w hw => (hP z hz w hw).2)
        (fun jk => hx jk.1) (fun jk => hx jk.2) htop
    obtain ⟨p, hxp⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_tendsto_boundarySep_zero hsep0)
    have hp_cl : p ∈ closure Ω := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      rcases Metric.tendsto_atTop.mp hxp ε hε with ⟨N, hN⟩
      exact ⟨x N, hx N, by rw [dist_comm]; exact hN N le_rfl⟩
    have hsep_pp : boundarySep Ω p p = 0 :=
      tendsto_nhds_unique (tendsto_boundarySep Ω hxp hxp) (tendsto_diag_of_prod hsep0)
    have hbdist_p : bdist Ω p = 0 := by
      linarith [bdist_nonneg Ω p, bdist_add_bdist_le_boundarySep Ω p p, hsep_pp]
    have hp_not_Ω : p ∉ Ω := fun hpΩ => by
      linarith [bdist_pos_of_isBounded hn hopen hb hpΩ]
    have hp_fr : p ∈ frontier Ω := by
      rw [frontier, hopen.interior_eq]
      exact ⟨hp_cl, hp_not_Ω⟩
    exact ⟨p, hp_fr, hxp⟩
  · rintro ⟨p, hp_fr, hxp⟩
    have hsep_p : Filter.Tendsto (fun jk : ℕ × ℕ => boundarySep Ω (x jk.1) (x jk.2))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (boundarySep Ω p p)) :=
      tendsto_boundarySep Ω (hxp.comp Filter.tendsto_fst) (hxp.comp Filter.tendsto_snd)
    rw [boundarySep_of_mem_frontier hp_fr hp_fr, sub_self, norm_zero] at hsep_p
    exact tendsto_atTop_of_tendsto_boundarySep_zero hn hopen hb hR hclo
      (fun z hz w hw => (hP z hz w hw).1)
      (fun jk => hx jk.1) (fun jk => hx jk.2) hsep_p

private lemma boundary_seq_part2 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hopen : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {P : Cn n → Cn n → ℝ} {R c_lo c_hi C₀ : ℝ}
    (hR : 0 < R) (hclo : 0 < c_lo) (hchi : 0 < c_hi)
    (hP : ∀ x ∈ Ω, ∀ y ∈ Ω,
      c_lo * Real.log (R / boundarySep Ω x y) - C₀ ≤ P x y ∧
      P x y ≤ c_hi * Real.log (R / boundarySep Ω x y) + C₀)
    {p : Cn n} (hp_fr : p ∈ frontier Ω) {x y : ℕ → Cn n}
    (hx : ∀ j : ℕ, x j ∈ Ω) (hy : ∀ j : ℕ, y j ∈ Ω)
    (hxp : Filter.Tendsto x Filter.atTop (𝓝 p)) :
    Filter.Tendsto (fun jk : ℕ × ℕ => P (x jk.1) (y jk.2))
      (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
      Filter.Tendsto y Filter.atTop (𝓝 p) := by
  constructor
  · intro htop
    have hsep0 : Filter.Tendsto (fun jk : ℕ × ℕ => boundarySep Ω (x jk.1) (y jk.2))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 0) :=
      tendsto_boundarySep_zero_of_tendsto_atTop hn hopen hb hR hchi
        (fun z hz w hw => (hP z hz w hw).2)
        (fun jk => hx jk.1) (fun jk => hy jk.2) htop
    have hsep_diag := tendsto_diag_of_prod hsep0
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [Metric.tendsto_nhds.mp hxp (ε / 2) (half_pos hε),
      Metric.tendsto_nhds.mp hsep_diag (ε / 2) (half_pos hε)] with j hxj hsepj
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (boundarySep_nonneg Ω (x j) (y j))] at hsepj
    have hyx : dist (y j) (x j) ≤ boundarySep Ω (x j) (y j) := by
      rw [dist_comm, dist_eq_norm]
      exact norm_sub_le_boundarySep Ω (x j) (y j)
    linarith [dist_triangle (y j) (x j) p]
  · intro hyp
    have hsep_p : Filter.Tendsto (fun jk : ℕ × ℕ => boundarySep Ω (x jk.1) (y jk.2))
        (Filter.atTop ×ˢ Filter.atTop) (𝓝 (boundarySep Ω p p)) :=
      tendsto_boundarySep Ω (hxp.comp Filter.tendsto_fst) (hyp.comp Filter.tendsto_snd)
    rw [boundarySep_of_mem_frontier hp_fr hp_fr, sub_self, norm_zero] at hsep_p
    exact tendsto_atTop_of_tendsto_boundarySep_zero hn hopen hb hR hclo
      (fun z hz w hw => (hP z hz w hw).1)
      (fun jk => hx jk.1) (fun jk => hy jk.2) hsep_p

private lemma eventually_log_div_bounds {R s₀ c_lo c_hi C₀ η : ℝ}
    (hR : 0 < R) (hs₀ : 0 < s₀) (hclo : 0 < c_lo) (hchi : 0 < c_hi) (hη : 0 < η)
    {s P_seq : ℕ → ℝ} (hs : Filter.Tendsto s Filter.atTop (𝓝 s₀))
    (hP : ∀ j : ℕ,
      c_lo * Real.log (R / s j) - C₀ ≤ P_seq j ∧
      P_seq j ≤ c_hi * Real.log (R / s j) + C₀) :
    ∀ᶠ j in Filter.atTop,
      c_lo * Real.log (R / s₀) - C₀ - η ≤ P_seq j ∧
      P_seq j ≤ c_hi * Real.log (R / s₀) + C₀ + η := by
  have hdiv : Filter.Tendsto (fun j : ℕ => R / s j) Filter.atTop (𝓝 (R / s₀)) :=
    tendsto_const_nhds.div hs hs₀.ne'
  have hlog : Filter.Tendsto (fun j : ℕ => Real.log (R / s j))
      Filter.atTop (𝓝 (Real.log (R / s₀))) :=
    (Real.continuousAt_log (div_ne_zero hR.ne' hs₀.ne')).tendsto.comp hdiv
  let δ : ℝ := min (η / c_lo) (η / c_hi)
  have hδ_pos : 0 < δ := lt_min (div_pos hη hclo) (div_pos hη hchi)
  filter_upwards [Metric.tendsto_nhds.mp hlog δ hδ_pos] with j hj
  rw [Real.dist_eq, abs_sub_lt_iff] at hj
  obtain ⟨hPj_lo, hPj_hi⟩ := hP j
  have hlo_diff : c_lo * (Real.log (R / s₀) - Real.log (R / s j)) < η := by
    calc c_lo * (Real.log (R / s₀) - Real.log (R / s j))
        < c_lo * (η / c_lo) :=
          mul_lt_mul_of_pos_left (hj.2.trans_le (min_le_left _ _)) hclo
      _ = η := mul_div_cancel₀ η hclo.ne'
  have hhi_diff : c_hi * (Real.log (R / s j) - Real.log (R / s₀)) < η := by
    calc c_hi * (Real.log (R / s j) - Real.log (R / s₀))
        < c_hi * (η / c_hi) :=
          mul_lt_mul_of_pos_left (hj.1.trans_le (min_le_right _ _)) hchi
      _ = η := mul_div_cancel₀ η hchi.ne'
  rw [mul_sub] at hlo_diff hhi_diff
  exact ⟨by linarith, by linarith⟩

private lemma boundary_seq_of_bounds {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hopen : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {P : Cn n → Cn n → ℝ} {R c_lo c_hi C₀ : ℝ}
    (hR : 0 < R) (hclo : 0 < c_lo) (hchi : 0 < c_hi) (hC₀ : 0 ≤ C₀)
    (hP : ∀ x ∈ Ω, ∀ y ∈ Ω,
      c_lo * Real.log (R / boundarySep Ω x y) - C₀ ≤ P x y ∧
      P x y ≤ c_hi * Real.log (R / boundarySep Ω x y) + C₀) :
    (∀ x : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) →
      (Filter.Tendsto (fun jk : ℕ × ℕ => P (x jk.1) (x jk.2))
        (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
        ∃ p ∈ frontier Ω, Filter.Tendsto x Filter.atTop (𝓝 p))) ∧
    (∀ p ∈ frontier Ω, ∀ x y : ℕ → Cn n,
      (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
      Filter.Tendsto x Filter.atTop (𝓝 p) →
        (Filter.Tendsto (fun jk : ℕ × ℕ => P (x jk.1) (y jk.2))
          (Filter.atTop ×ˢ Filter.atTop) Filter.atTop ↔
          Filter.Tendsto y Filter.atTop (𝓝 p))) ∧
    (∃ C₀' : ℝ, 0 ≤ C₀' ∧
      ∀ p ∈ frontier Ω, ∀ q ∈ frontier Ω, p ≠ q →
        ∀ x y : ℕ → Cn n, (∀ j : ℕ, x j ∈ Ω) → (∀ j : ℕ, y j ∈ Ω) →
          Filter.Tendsto x Filter.atTop (𝓝 p) → Filter.Tendsto y Filter.atTop (𝓝 q) →
          ∀ η : ℝ, 0 < η →
            ∀ᶠ j in Filter.atTop,
              c_lo * Real.log (R / ‖p - q‖) - C₀' - η ≤ P (x j) (y j) ∧
              P (x j) (y j) ≤ c_hi * Real.log (R / ‖p - q‖) + C₀' + η) := by
  refine ⟨fun x hx => boundary_seq_part1 hn hopen hb hR hclo hchi hP x hx,
    fun p hp_fr x y hx hy hxp => boundary_seq_part2 hn hopen hb hR hclo hchi hP hp_fr hx hy hxp,
    ⟨C₀, hC₀, fun p hp_fr q hq_fr hpq x y hx hy hxp hyq η hη => ?_⟩⟩
  have hpq_pos : 0 < ‖p - q‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hpq)
  have hsep_pq : Filter.Tendsto (fun j : ℕ => boundarySep Ω (x j) (y j))
      Filter.atTop (𝓝 ‖p - q‖) := by
    simpa [boundarySep_of_mem_frontier hp_fr hq_fr] using tendsto_boundarySep Ω hxp hyq
  exact eventually_log_div_bounds hR hpq_pos hclo hchi hη hsep_pq
    (fun j => hP (x j) (hx j) (y j) (hy j))

end Aux

/-- [thm:boundary-comparison] **Theorem 6.1, Part 1** (Logarithmic upper bound `(6.3)`).
Let `Ω ⋐ ℂⁿ` (`n ≥ 1`) be a bounded `ℂ`-convex domain with Lipschitz boundary, and fix `o ∈ Ω` and
`R > max 1 (3 * Metric.diam Ω)`. Then there exist `A ≥ 0` and `B > 0` such that
`kobayashiDist Ω o z ≤ A + B * log (R / bdist Ω z)` for all `z ∈ Ω`. -/
theorem thm_6_1_log_upper {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω)
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
      ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z) := by
  exact lem_6_5_log_upper hn Ω hb hc hL o ho R hR

/-- [thm:boundary-comparison] **Theorem 6.1, Part 2** (Two-sided interior Gromov-product bound `(6.4)`).
Let `Ω ⋐ ℂⁿ` (`n ≥ 1`) be a bounded `ℂ`-convex domain with Lipschitz boundary such that
`(Ω, kobayashiDist Ω)` is Gromov hyperbolic, and let `m ≥ 1` and `C_r > 0` satisfy `(6.1)`. Fix
`o ∈ Ω` and `R > max 1 (3 * Metric.diam Ω)`, and fix `A ≥ 0`, `B > 0` satisfying `(6.3)`. Then
there exists `C₀ ≥ 0` such that for all `x, y ∈ Ω`,
`(1 / 4) * log (R / boundarySep Ω x y) - C₀ ≤ (x | y)_o ≤ B * m * log (R / boundarySep Ω x y) + C₀`. -/
theorem thm_6_1_gromov_product {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (o : Cn n) (ho : o ∈ Ω) (R A B : ℝ)
    (hR : max 1 (3 * Metric.diam Ω) < R) (hA : 0 ≤ A) (hB : 0 < B)
    (hlog : ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ x ∈ Ω, ∀ y ∈ Ω,
        (1 / 4 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
          gromovProductAt (kobayashiDist Ω) o x y ∧
        gromovProductAt (kobayashiDist Ω) o x y ≤
          B * m * Real.log (R / boundarySep Ω x y) + C₀ := by
  obtain ⟨C₃, hC₃, hup⟩ := lem_6_6_upper hn Ω hb hc m C_r hm hCr hmc o ho R A B hR hA hB hlog
  obtain ⟨C₆, hC₆, hlo⟩ := lem_6_7 hn Ω hb hc hL hG o ho R hR
  refine ⟨max C₃ C₆, le_trans hC₃ (le_max_left C₃ C₆), fun x hx y hy => ⟨?_, ?_⟩⟩
  · linarith [hlo x hx y hy, le_max_right C₃ C₆]
  · linarith [hup x hx y hy, le_max_left C₃ C₆]

/-- [thm:boundary-comparison] **Theorem 6.1, Part 3** (Sequential Gromov-boundary identification and
two-sided boundary Gromov-product bounds, Section 6.4). Under the hypotheses of
`thm_6_1_gromov_product`:
1. A sequence `x : ℕ → Cn n` in `Ω` is a Gromov sequence (`(x j | x k)_o → +∞` as `j, k → ∞`) if
 and only if it converges in Euclidean topology to a boundary point `p ∈ frontier Ω`.
2. For any `p ∈ frontier Ω`, any sequence `x` in `Ω` converging to `p`, and any sequence `y` in `Ω`,
 `(x j | y k)_o → +∞` as `j, k → ∞` if and only if `y` converges to `p` (so Gromov equivalence
 classes of Gromov sequences correspond bijectively and topologically to `frontier Ω`).
3. There exists `C₀ ≥ 0` such that for all distinct `p, q ∈ frontier Ω`, all sequences `x, y` in `Ω`
 converging to `p` and `q`, and every `η > 0`, eventually
 `(1 / 4) * log (R / ‖p - q‖) - C₀ - η ≤ (x j | y j)_o ≤ B * m * log (R / ‖p - q‖) + C₀ + η`
 (paper `(6.20)`). -/
theorem thm_6_1_boundary_seq {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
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
              (1 / 4 : ℝ) * Real.log (R / ‖p - q‖) - C₀ - η ≤
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
              gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                B * m * Real.log (R / ‖p - q‖) + C₀ + η) := by
  have hR_pos : 0 < R := zero_lt_one.trans ((le_max_left 1 (3 * Metric.diam Ω)).trans_lt hR)
  have hBm_pos : 0 < B * m := mul_pos hB (zero_lt_one.trans_le hm)
  obtain ⟨C₀, hC₀, hprod⟩ :=
    thm_6_1_gromov_product hn Ω hb hc hL hG m C_r hm hCr hmc o ho R A B hR hA hB hlog
  exact boundary_seq_of_bounds hn hc.isOpen hb hR_pos (by norm_num : (0 : ℝ) < 1 / 4)
    hBm_pos hC₀ hprod

/-- [thm:boundary-comparison] **Theorem 6.1** (Quantitative boundary comparison). Let `Ω ⋐ ℂⁿ`
(`n ≥ 1`) be a bounded `ℂ`-convex domain with Lipschitz boundary such that `(Ω, kobayashiDist Ω)`
is Gromov hyperbolic, and let `m ≥ 1` and `C_r > 0` satisfy `(6.1)`. Fix `o ∈ Ω` and
`R > max 1 (3 * Metric.diam Ω)`. Then:
1. *(Logarithmic upper bound `(6.3)`)* There exist `A ≥ 0` and `B > 0` such that
 `kobayashiDist Ω o z ≤ A + B * log (R / bdist Ω z)` for all `z ∈ Ω`.
2. *(Two-sided Gromov-product bound `(6.4)`)* For any `A ≥ 0` and `B > 0` satisfying `(6.3)`, there
 exists `C₀ ≥ 0` such that
 `(1 / 4) * log (R / boundarySep Ω x y) - C₀ ≤ (x | y)_o ≤ B * m * log (R / boundarySep Ω x y) + C₀`
 for all `x, y ∈ Ω`.
3. *(Sequential Gromov-boundary comparison, Section 6.4)* For any `A ≥ 0` and `B > 0` satisfying
 `(6.3)`, Gromov sequences in `Ω` are precisely the sequences converging in Euclidean topology to
 points of `frontier Ω`, Gromov product divergence `(x j | y k)_o → +∞` against `x → p ∈ frontier Ω`
 characterizes Euclidean convergence `y → p`, and distinct boundary points `p ≠ q ∈ frontier Ω`
 satisfy the two-sided asymptotic Gromov-product estimate `(6.20)`.

Encoding notes:
- Constant dependency: `C₀` is chosen after `(Ω, m, C_r, o, R, A, B)` (and the Lipschitz/hyperbolicity
 data of `Ω`) and before `(x, y)` or `(p, q)`.
- Gromov compactification & visual metrics: `Foundations/MetricGeometry.lean` defines `gromovProductAt`
 and `IsGromovHyperbolicFor` without constructing the quotient topological space `Ω̄^G` or abstract
 visual metrics `ρ_ε`; Part 3 records the sequential boundary identification and boundary
 Gromov-product bounds `(6.20)` directly in `Foundations/` vocabulary (and an author question has
 been filed regarding optional `Foundations` definitions for `Ω̄^G` and `ρ_ε`).
- Multi-part split: conjunction of `thm_6_1_log_upper`, `thm_6_1_gromov_product`, and
 `thm_6_1_boundary_seq`. -/
theorem thm_6_1 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (m C_r : ℝ) (hm : 1 ≤ m) (hCr : 0 < C_r)
    (hmc : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C_r * bdist Ω z ^ (1 / m))
    (o : Cn n) (ho : o ∈ Ω) (R : ℝ) (hR : max 1 (3 * Metric.diam Ω) < R) :
    (∃ A B : ℝ, 0 ≤ A ∧ 0 < B ∧
      ∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) ∧
    (∀ A B : ℝ, 0 ≤ A → 0 < B →
      (∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) →
      ∃ C₀ : ℝ, 0 ≤ C₀ ∧
        ∀ x ∈ Ω, ∀ y ∈ Ω,
          (1 / 4 : ℝ) * Real.log (R / boundarySep Ω x y) - C₀ ≤
            gromovProductAt (kobayashiDist Ω) o x y ∧
          gromovProductAt (kobayashiDist Ω) o x y ≤
            B * m * Real.log (R / boundarySep Ω x y) + C₀) ∧
    (∀ A B : ℝ, 0 ≤ A → 0 < B →
      (∀ z ∈ Ω, kobayashiDist Ω o z ≤ A + B * Real.log (R / bdist Ω z)) →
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
                (1 / 4 : ℝ) * Real.log (R / ‖p - q‖) - C₀ - η ≤
                  gromovProductAt (kobayashiDist Ω) o (x j) (y j) ∧
                gromovProductAt (kobayashiDist Ω) o (x j) (y j) ≤
                  B * m * Real.log (R / ‖p - q‖) + C₀ + η)) := by
  exact ⟨thm_6_1_log_upper hn Ω hb hc hL o ho R hR,
    fun A B hA hB hlog =>
      thm_6_1_gromov_product hn Ω hb hc hL hG m C_r hm hCr hmc o ho R A B hR hA hB hlog,
    fun A B hA hB hlog =>
      thm_6_1_boundary_seq hn Ω hb hc hL hG m C_r hm hCr hmc o ho R A B hR hA hB hlog⟩

end CConvexGromov.Paper
