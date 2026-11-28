import CConvexGromov.Paper.S18.Lem_18_28_1
import CConvexGromov.Paper.S18.Lem_18_28_3
import CConvexGromov.Paper.S18.Lem_18_28_4
import CConvexGromov.Paper.S18.Lem_18_28_5
import CConvexGromov.Paper.S18.Lem_18_28_6
import CConvexGromov.Paper.S18.Lem_18_28_7
import CConvexGromov.Paper.S18.Lem_18_28_8
import CConvexGromov.Paper.S18.Lem_18_28_9
import CConvexGromov.Paper.S18.Lem_18_23_12
import CConvexGromov.Foundations.API.Domains

/-!
# Helper for node 18.28.10 (`prop:N-uniform`): a uniform collar

The statements of nodes 18.28.1, 18.28.3–18.28.9 and `lem_18_23_12` compose into the statement
of node 18.28.10:

* `n10_chart_package`: nodes 4–9 at one chart;
* `n10_unitNormal_eq_of_charts`: the unit normal does not depend on the chart (`lem_18_23_12`);
* `n10_foot_of_chart`: node 3 at a nearest boundary point;
* `n10_cover`: compactness of `∂Ω`, a finite subcover and the choice of the uniform constants;
* `n10_collar`: the conclusion `IsUniformCollar`.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.NikolovAndreev

open CConvexGromov CConvexGromov.Paper MeasureTheory Filter Topology

variable {n : ℕ}

/-- Nodes 4–9 at one chart. -/
theorem n10_chart_package {Ω : Set (Cn n)} {p : Cn n} (C : DiniChart Ω p) (hΩ : IsOpen Ω) :
    ∃ r₁ s₁ A : ℝ, 0 < r₁ ∧ r₁ ≤ 1 / 10 ∧ Metric.ball p (5 * r₁) ⊆ C.V ∩ Metric.ball p C.r ∧
      0 < s₁ ∧ s₁ ≤ 1 / 16 ∧ 0 ≤ A ∧
      ∀ q ∈ frontier Ω ∩ Metric.ball p (r₁ / 2),
        (∀ h : ℝ, 0 < h → h ≤ s₁ → q + h • (-unitNormal C.ρ q) ∈ Ω ∧
          h / 2 ≤ bdist Ω (q + h • (-unitNormal C.ρ q)) ∧
          bdist Ω (q + h • (-unitNormal C.ρ q)) ≤ h) ∧
        (∀ s t : ℝ, 0 < s → s ≤ t → t ≤ s₁ →
          kobayashiDist Ω (q + s • (-unitNormal C.ρ q)) (q + t • (-unitNormal C.ρ q)) ≤
              1 / 2 * Real.log (t / s) + A ∧
          ∃ σ : ℝ → Cn n,
            IsAdmissibleCurve Ω (q + s • (-unitNormal C.ρ q)) (q + t • (-unitNormal C.ρ q)) σ ∧
            gaugeLength (kobayashiRoyden Ω) σ ≠ ⊤) := by
  obtain ⟨r₁, hr₁, hr₁', hsub, hcurve⟩ := lem_18_28_4 C hΩ
  have hflat := lem_18_28_5 C hΩ hr₁ hr₁' hsub hcurve
  obtain ⟨r₂, hr₂, hr₂', hw, hG⟩ := lem_18_28_6 C hΩ hr₁ hr₁' hsub hflat
  obtain ⟨s₁, hs₁, hs₁', -, -, hκ⟩ := lem_18_28_8 C hΩ hr₁ hr₁' hsub hr₂ hr₂' hw hG
  have h7 := lem_18_28_7 C hΩ hr₁ hr₁' hsub hr₂ hr₂' hw hG
  have h9 := lem_18_28_9 C hΩ hr₁ hr₁' hsub hr₂ hr₂' hw hG hs₁ hs₁' hκ
  have htheta : ∀ u, 0 ≤ theta C.w u := fun u => le_max_of_le_right (Real.sqrt_nonneg u)
  refine ⟨r₁, s₁, ∫ u in Set.Ioc 0 s₁, theta C.w u / u, hr₁, hr₁', hsub, hs₁, by linarith, ?_,
    fun q hq => ⟨fun h h0 hh => h7 q hq h h0 (hh.trans hs₁'),
      fun s t hs hst ht => h9 q hq s t hs hst ht⟩⟩
  exact setIntegral_nonneg measurableSet_Ioc fun u hu => div_nonneg (htheta u) hu.1.le

/-- Chart independence of the unit normal (via `lem_18_23_12`). -/
theorem n10_unitNormal_eq_of_charts {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {p p' : Cn n}
    (C : DiniChart Ω p) (C' : DiniChart Ω p') {x : Cn n} (hx : x ∈ frontier Ω)
    (hxV : x ∈ C.V) (hxV' : x ∈ C'.V) (hxr : x ∈ Metric.ball p C.r)
    (hxr' : x ∈ Metric.ball p' C'.r) :
    unitNormal C.ρ x = unitNormal C'.ρ x := by
  have hd : DifferentiableAt ℝ C.ρ x :=
    (C.contDiffOn.differentiableOn one_ne_zero).differentiableAt (C.isOpen_V.mem_nhds hxV)
  have hd' : DifferentiableAt ℝ C'.ρ x :=
    (C'.contDiffOn.differentiableOn one_ne_zero).differentiableAt (C'.isOpen_V.mem_nhds hxV')
  obtain ⟨-, -, h⟩ := lem_18_23_12 Ω (C.V ∩ C'.V) hΩ (C.isOpen_V.inter C'.isOpen_V) C.ρ C'.ρ x
    ⟨hxV, hxV'⟩ hx (fun y hy => C.mem_iff y hy.1) (fun y hy => C'.mem_iff y hy.2) hd hd'
  have hg : realGrad C.ρ x ≠ 0 := C.grad_ne x ⟨hx, hxr⟩
  have hg' : realGrad C'.ρ x ≠ 0 := C'.grad_ne x ⟨hx, hxr'⟩
  have hf : fderiv ℝ C.ρ x ≠ 0 := fun h0 => hg (by simp [realGrad, h0, realLinearToVec_zero])
  have hf' : fderiv ℝ C'.ρ x ≠ 0 := fun h0 => hg' (by simp [realGrad, h0, realLinearToVec_zero])
  obtain ⟨c, hc, hcf⟩ := h hf hf'
  have hgr : realGrad C.ρ x = c • realGrad C'.ρ x := by
    simp only [realGrad, hcf]
    rw [← realLinearToVecCLM_apply, ← realLinearToVecCLM_apply, map_smul]
  have hn' : ‖realGrad C'.ρ x‖ ≠ 0 := norm_ne_zero_iff.mpr hg'
  unfold unitNormal
  rw [hgr, norm_smul, Real.norm_of_nonneg hc.le, smul_smul]
  congr 1
  field_simp

/-- Node 18.28.3 at a nearest boundary point. -/
theorem n10_foot_of_chart {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {p : Cn n} (C : DiniChart Ω p)
    {x q : Cn n} (hx : x ∈ Ω) (hq : q ∈ frontier Ω) (hqV : q ∈ C.V)
    (hqr : q ∈ Metric.ball p C.r) (hdist : ‖x - q‖ = bdist Ω x) :
    x = q + bdist Ω x • (-unitNormal C.ρ q) := by
  have hd : DifferentiableAt ℝ C.ρ q :=
    (C.contDiffOn.differentiableOn one_ne_zero).differentiableAt (C.isOpen_V.mem_nhds hqV)
  have h3 := lem_18_28_3 hΩ (C.isOpen_V.mem_nhds hqV) C.mem_iff hq hd (C.grad_ne q ⟨hq, hqr⟩) hx
    (by rw [hdist]; exact ball_bdist_subset hx)
  rw [hdist] at h3
  rw [smul_neg, ← neg_smul, ← h3]
  abel

/-- Below finitely many positive numbers there is a positive number `< 1`. -/
theorem n10_exists_pos_le_finset {ι : Type*} (t : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ t, 0 < f i) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ∀ i ∈ t, s ≤ f i := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨1 / 2, by norm_num, by norm_num, by simp⟩
  | insert a t ha ih =>
    obtain ⟨s, hs, hs1, hle⟩ := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    refine ⟨min s (f a), lt_min hs (hf a (Finset.mem_insert_self a t)),
      (min_le_left _ _).trans_lt hs1, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hle i hi)

/-- The finite-cover step of node 10 (compactness of `∂Ω`, node 1(ii), chart packages). -/
theorem n10_cover {Ω : Set (Cn n)} (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω)
    (hch : ∀ p ∈ frontier Ω, Nonempty (DiniChart Ω p)) :
    ∃ s₀ A : ℝ, 0 < s₀ ∧ s₀ < 1 ∧ 0 ≤ A ∧ ∀ q ∈ frontier Ω, ∃ (p : Cn n) (C : DiniChart Ω p)
      (r₁ : ℝ), q ∈ Metric.ball p (r₁ / 4) ∧ s₀ ≤ r₁ / 4 ∧ 0 < r₁ ∧
      Metric.ball p (5 * r₁) ⊆ C.V ∩ Metric.ball p C.r ∧
      (∀ t ∈ Set.Icc 0 s₀, C.w t ≤ 1 / 16) ∧
      ∀ q' ∈ frontier Ω ∩ Metric.ball p (r₁ / 2),
        (∀ h : ℝ, 0 < h → h ≤ s₀ → q' + h • (-unitNormal C.ρ q') ∈ Ω ∧
          h / 2 ≤ bdist Ω (q' + h • (-unitNormal C.ρ q')) ∧
          bdist Ω (q' + h • (-unitNormal C.ρ q')) ≤ h) ∧
        (∀ s t : ℝ, 0 < s → s ≤ t → t ≤ s₀ →
          kobayashiDist Ω (q' + s • (-unitNormal C.ρ q')) (q' + t • (-unitNormal C.ρ q')) ≤
              1 / 2 * Real.log (t / s) + A ∧
          ∃ σ : ℝ → Cn n,
            IsAdmissibleCurve Ω (q' + s • (-unitNormal C.ρ q')) (q' + t • (-unitNormal C.ρ q')) σ ∧
            gaugeLength (kobayashiRoyden Ω) σ ≠ ⊤) := by
  classical
  have hΩ : IsOpen Ω := hD.1
  -- a chart at every boundary point
  obtain ⟨C⟩ : Nonempty (∀ i : frontier Ω, DiniChart Ω i.1) := ⟨fun i => (hch i.1 i.2).some⟩
  -- nodes 4–9 in every chart
  choose r₁ s₁ A' hr₁ _ hsub hs₁ _ hA' hpkg using fun i : frontier Ω => n10_chart_package (C i) hΩ
  -- node 1(ii): `w ≤ 1/16` on `[0, a]`
  choose a ha hwa using fun i : frontier Ω =>
    (lem_18_28_1 (C i).w (C i).w_zero (C i).w_mono (C i).w_integrable).2.1 (1 / 16)
      (by norm_num)
  -- `∂Ω` is compact; a finite subcover by the balls `B(p, r₁(p)/4)`
  have hcpt : IsCompact (frontier Ω) :=
    Metric.isCompact_of_isClosed_isBounded isClosed_frontier
      (hb.closure.subset frontier_subset_closure)
  have hcov : frontier Ω ⊆ ⋃ i : frontier Ω, Metric.ball i.1 (r₁ i / 4) := by
    intro q hq
    exact Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (by linarith [hr₁ ⟨q, hq⟩])⟩
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover (fun i : frontier Ω => Metric.ball i.1 (r₁ i / 4))
    (fun _ => Metric.isOpen_ball) hcov
  -- the uniform constants
  obtain ⟨s₀, hs₀, hs₀1, hle⟩ := n10_exists_pos_le_finset t
    (fun i => min (s₁ i) (min (r₁ i / 4) (a i)))
    (fun i _ => lt_min (hs₁ i) (lt_min (by linarith [hr₁ i]) (ha i).1))
  refine ⟨s₀, ∑ i ∈ t, A' i, hs₀, hs₀1, Finset.sum_nonneg fun i _ => hA' i, ?_⟩
  intro q hq
  obtain ⟨i, hi, hqi⟩ : ∃ i ∈ t, q ∈ Metric.ball i.1 (r₁ i / 4) := by
    simpa only [Set.mem_iUnion, exists_prop] using ht hq
  have hle' := hle i hi
  have hs₀s₁ : s₀ ≤ s₁ i := hle'.trans (min_le_left _ _)
  have hs₀r : s₀ ≤ r₁ i / 4 := hle'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs₀a : s₀ ≤ a i := hle'.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hAi : A' i ≤ ∑ j ∈ t, A' j :=
    Finset.single_le_sum (fun j _ => hA' j) hi
  refine ⟨i.1, C i, r₁ i, hqi, hs₀r, hr₁ i, hsub i,
    fun u hu => hwa i u ⟨hu.1, hu.2.trans hs₀a⟩, ?_⟩
  intro q' hq'
  refine ⟨fun h h0 hh => (hpkg i q' hq').1 h h0 (hh.trans hs₀s₁), ?_⟩
  intro s u hs hsu hu
  obtain ⟨hdist, hcurve⟩ := (hpkg i q' hq').2 s u hs hsu (hu.trans hs₀s₁)
  exact ⟨hdist.trans (by linarith), hcurve⟩

/-- The statement of node 18.28.10 follows from `n10_cover`, `n10_foot_of_chart` (node 3) and
`n10_unitNormal_eq_of_charts` (`lem_18_23_12`). -/
theorem n10_collar {Ω : Set (Cn n)} (hn : 1 ≤ n) (hD : IsDomain Ω)
    (hb : Bornology.IsBounded Ω) (hch : ∀ p ∈ frontier Ω, Nonempty (DiniChart Ω p)) :
    ∃ (s₀ A : ℝ) (nhat : Cn n → Cn n), IsUniformCollar Ω s₀ A nhat := by
  classical
  have hΩ : IsOpen Ω := hD.1
  obtain ⟨s₀, A, hs₀, hs₀1, hA, hcov⟩ := n10_cover hD hb hch
  choose P C r₁ hqP hs₀r hr₁ hsub hw hpkg using hcov
  let nhat : Cn n → Cn n := fun q =>
    if hq : q ∈ frontier Ω then -unitNormal (C q hq).ρ q else 0
  have hnhat : ∀ q (hq : q ∈ frontier Ω), nhat q = -unitNormal (C q hq).ρ q := by
    intro q hq
    simp only [nhat, hq, dite_true]
  -- `q` lies in `B(P q, r₁/2)`, in `V` and in `B(P q, r)`.
  have hhalf : ∀ q (hq : q ∈ frontier Ω), q ∈ Metric.ball (P q hq) (r₁ q hq / 2) := by
    intro q hq
    have := hqP q hq
    rw [Metric.mem_ball] at this ⊢
    linarith [hr₁ q hq]
  have hin5 : ∀ q (hq : q ∈ frontier Ω) (y : Cn n), y ∈ Metric.ball (P q hq) (r₁ q hq / 2) →
      y ∈ (C q hq).V ∩ Metric.ball (P q hq) (C q hq).r := by
    intro q hq y hy
    apply hsub q hq
    rw [Metric.mem_ball] at hy ⊢
    linarith [hr₁ q hq]
  refine ⟨s₀, A, nhat, ⟨hs₀, hs₀1, hA, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · -- (a)
    intro q hq
    rw [hnhat q hq, norm_neg]
    exact norm_unitNormal ((C q hq).grad_ne q ⟨hq, (hin5 q hq q (hhalf q hq)).2⟩)
  · intro q hq h h0 hh
    rw [hnhat q hq]
    exact ((hpkg q hq q ⟨hq, hhalf q hq⟩).1 h h0 hh).1
  · intro q hq h h0 hh
    rw [hnhat q hq]
    exact ((hpkg q hq q ⟨hq, hhalf q hq⟩).1 h h0 hh).2.1
  · intro q hq h h0 hh
    rw [hnhat q hq]
    exact ((hpkg q hq q ⟨hq, hhalf q hq⟩).1 h h0 hh).2.2
  · intro q hq s t hs hst ht
    rw [hnhat q hq]
    exact ((hpkg q hq q ⟨hq, hhalf q hq⟩).2 s t hs hst ht).1
  · intro q hq s t hs hst ht
    rw [hnhat q hq]
    exact ((hpkg q hq q ⟨hq, hhalf q hq⟩).2 s t hs hst ht).2
  · -- (d)
    intro q hq q' hq' hqq'
    rw [hnhat q hq, hnhat q' hq']
    have hq'half : q' ∈ Metric.ball (P q hq) (r₁ q hq / 2) := by
      have h1 := hqP q hq
      rw [Metric.mem_ball] at h1 ⊢
      have h2 : dist q' q ≤ s₀ := by rw [dist_eq_norm, norm_sub_rev]; exact hqq'
      linarith [dist_triangle q' q (P q hq), hs₀r q hq]
    have hA1 := hin5 q hq q (hhalf q hq)
    have hA2 := hin5 q hq q' hq'half
    have hB := hin5 q' hq' q' (hhalf q' hq')
    have heq : unitNormal (C q' hq').ρ q' = unitNormal (C q hq).ρ q' :=
      n10_unitNormal_eq_of_charts hΩ (C q' hq') (C q hq) hq' hB.1 hA2.1 hB.2 hA2.2
    rw [heq, neg_sub_neg, norm_sub_rev]
    calc ‖unitNormal (C q hq).ρ q - unitNormal (C q hq).ρ q'‖
        ≤ (C q hq).w ‖q - q'‖ := (C q hq).dini q ⟨hq, hA1.2⟩ q' ⟨hq', hA2.2⟩
      _ ≤ 1 / 16 := hw q hq _ ⟨norm_nonneg _, hqq'⟩
  · -- (e)
    intro x hx _
    have hfr : (frontier Ω).Nonempty := frontier_nonempty_of_bounded_nonempty hn hb ⟨x, hx⟩
    have hcpt : IsCompact (frontier Ω) :=
      Metric.isCompact_of_isClosed_isBounded isClosed_frontier
        (hb.closure.subset frontier_subset_closure)
    obtain ⟨q, hq, hqd⟩ := hcpt.exists_infDist_eq_dist hfr x
    refine ⟨q, hq, ?_⟩
    rw [hnhat q hq]
    have hA1 := hin5 q hq q (hhalf q hq)
    exact n10_foot_of_chart hΩ (C q hq) hx hq hA1.1 hA1.2
      (by rw [← dist_eq_norm]; exact hqd.symm)

end CConvexGromov.Standard.NikolovAndreev
