import CConvexGromov.Standard.ApsSupports.Homotopy
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.Compact

namespace CConvexGromov.Paper

open CConvexGromov.Standard.ApsSupports unitInterval

private noncomputable def bMid : I := ⟨1 / 2, by constructor <;> norm_num⟩

private noncomputable def bLeftSub (t : I) : I :=
  ⟨(t : ℝ) / 2, ⟨div_nonneg t.2.1 (by norm_num), by linarith [t.2.2]⟩⟩

private noncomputable def bRightSub (t : I) : I :=
  ⟨(1 + (t : ℝ)) / 2, ⟨div_nonneg (by linarith [t.2.1]) (by norm_num), by linarith [t.2.2]⟩⟩

private noncomputable def bLeft {X : Type*} [TopologicalSpace X] {a b : X}
    (η : Path a b) : Path a (η bMid) where
  toContinuousMap := η.toContinuousMap.comp
    ⟨bLeftSub, (continuous_subtype_val.div_const 2).subtype_mk _⟩
  source' := by
    change η (bLeftSub 0) = a
    have h0 : bLeftSub 0 = 0 := by ext; simp [bLeftSub]
    rw [h0, η.source]
  target' := rfl

private noncomputable def bRight {X : Type*} [TopologicalSpace X] {a b : X}
    (η : Path a b) : Path (η bMid) b where
  toContinuousMap := η.toContinuousMap.comp
    ⟨bRightSub, (((continuous_const.add continuous_subtype_val).div_const 2).subtype_mk _)⟩
  source' := by
    change η (bRightSub 0) = η bMid
    congr 1
    ext
    simp [bRightSub, bMid]
  target' := by
    change η (bRightSub 1) = b
    have h1 : bRightSub 1 = 1 := by ext; simp [bRightSub]
    rw [h1, η.target]

private lemma bLeft_trans_bRight {X : Type*} [TopologicalSpace X] {a b : X}
    (η : Path a b) : (bLeft η).trans (bRight η) = η := by
  ext t
  rw [Path.trans_apply]
  split_ifs with h
  · change η (bLeftSub _) = η t
    congr 1; ext; dsimp [bLeftSub]; ring
  · change η (bRightSub _) = η t
    congr 1; ext; dsimp [bRightSub]; ring

private lemma mem_ball_combo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a x y : E} {r c : ℝ} (hx : dist x a < r) (hy : dist y a < r)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (1 - c) • x + c • y ∈ Metric.ball a r := by
  rw [Metric.mem_ball, dist_eq_norm]
  rw [dist_eq_norm] at hx hy
  have heq : ((1 - c) • x + c • y) - a = (1 - c) • (x - a) + c • (y - a) := by
    symm
    rw [smul_sub, smul_sub, ← add_sub_add_comm, ← add_smul, sub_add_cancel, one_smul]
  rw [heq]
  have h1c : 0 ≤ 1 - c := sub_nonneg.mpr hc1
  calc ‖(1 - c) • (x - a) + c • (y - a)‖
      ≤ ‖(1 - c) • (x - a)‖ + ‖c • (y - a)‖ := norm_add_le _ _
    _ = (1 - c) * ‖x - a‖ + c * ‖y - a‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h1c, Real.norm_of_nonneg hc0]
    _ < (1 - c) * r + c * r := by
        by_cases h0 : c = 0
        · subst h0; simp [hx]
        · have hc_pos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm h0)
          have h1 : (1 - c) * ‖x - a‖ ≤ (1 - c) * r := mul_le_mul_of_nonneg_left hx.le h1c
          have h2 : c * ‖y - a‖ < c * r := mul_lt_mul_of_pos_left hy hc_pos
          linarith
    _ = r := by ring

private lemma seg_homotopic_in_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {a b : Ω} (η : Path a b) {r : ℝ}
    (hball : Metric.ball a.1 r ⊆ Ω)
    (hdist : ∀ s : I, dist (η s).1 a.1 < r) :
    ∃ hchain : ValidSegChain Ω a [] b,
      Path.Homotopic.Quotient.mk η = segChainQuot a [] b hchain := by
  have hr_pos : 0 < r := lt_of_le_of_lt dist_nonneg (hdist 0)
  have hb_dist : dist b.1 a.1 < r := by
    have h1 : (η 1).1 = b.1 := congrArg Subtype.val η.target
    simpa [h1] using hdist 1
  have hseg_ball : ∀ t : I, (1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1 ∈ Metric.ball a.1 r := by
    intro t
    exact mem_ball_combo (Metric.mem_ball_self hr_pos) hb_dist t.2.1 t.2.2
  have hseg : segMem Ω a.1 b.1 := fun t => hball (hseg_ball t)
  refine ⟨hseg, ?_⟩
  change Path.Homotopic.Quotient.mk η = Path.Homotopic.Quotient.mk (segPath a b hseg)
  apply Quotient.sound
  let g : I × I → E := fun p =>
    (1 - (p.1 : ℝ)) • (η p.2).1 +
      (p.1 : ℝ) • ((1 - (p.2 : ℝ)) • a.1 + (p.2 : ℝ) • b.1)
  have hg_cont : Continuous g := by
    have hτ : Continuous (fun p : I × I => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
    have ht : Continuous (fun p : I × I => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    have hη : Continuous (fun p : I × I => (η p.2).1) :=
      continuous_subtype_val.comp (η.continuous.comp continuous_snd)
    exact ((continuous_const.sub hτ).smul hη).add
      (hτ.smul (((continuous_const.sub ht).smul continuous_const).add (ht.smul continuous_const)))
  have hg_mem : ∀ p : I × I, g p ∈ Ω := fun p =>
    hball (mem_ball_combo (hdist p.2) (hseg_ball p.2) p.1.2.1 p.1.2.2)
  refine ⟨{
    toContinuousMap := ⟨fun p => ⟨g p, hg_mem p⟩, hg_cont.subtype_mk _⟩
    map_zero_left := fun t => by
      ext
      change (1 - (0 : ℝ)) • (η t).1 + (0 : ℝ) • ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1) = (η t).1
      simp
    map_one_left := fun t => by
      ext
      change (1 - (1 : ℝ)) • (η t).1 + (1 : ℝ) • ((1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1) =
        (1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1
      simp
    prop' := fun τ t ht => by
      rcases ht with rfl | rfl
      · ext
        have h0 : (η 0).1 = a.1 := congrArg Subtype.val η.source
        change (1 - (τ : ℝ)) • (η 0).1 + (τ : ℝ) • ((1 - (0 : ℝ)) • a.1 + (0 : ℝ) • b.1) = (η 0).1
        rw [h0]
        simp only [sub_zero, one_smul, zero_smul, add_zero]
        rw [← add_smul, sub_add_cancel, one_smul]
      · ext
        have h1 : (η 1).1 = b.1 := congrArg Subtype.val η.target
        change (1 - (τ : ℝ)) • (η 1).1 + (τ : ℝ) • ((1 - (1 : ℝ)) • a.1 + (1 : ℝ) • b.1) = (η 1).1
        rw [h1]
        simp only [sub_self, zero_smul, one_smul, zero_add]
        rw [← add_smul, sub_add_cancel, one_smul]
  }⟩

private lemma poly_approx_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} {r δ : ℝ} :
    ∀ (k : ℕ) {a b : Ω} (η : Path a b) (L : ℝ),
      0 ≤ L → L ≤ (2 : ℝ) ^ k * (δ / 2) → 0 < δ →
      (∀ s : I, Metric.ball (η s).1 r ⊆ Ω) →
      (∀ s t : I, |(s : ℝ) - (t : ℝ)| * L < δ → dist (η s).1 (η t).1 < r) →
      ∃ (vs : List Ω) (hchain : ValidSegChain Ω a vs b),
        Path.Homotopic.Quotient.mk η = segChainQuot a vs b hchain
  | 0, a, b, η, L, hL0, hL_bound, hδ, hballs, hosc => by
      obtain ⟨hchain, hq⟩ := seg_homotopic_in_ball η
        (by
          have h0 : (η 0).1 = a.1 := congrArg Subtype.val η.source
          simpa [h0] using hballs 0)
        (fun s => by
          have h0 : (η 0).1 = a.1 := congrArg Subtype.val η.source
          rw [← h0]
          apply hosc s 0
          have hs : |(s : ℝ) - ((0 : I) : ℝ)| ≤ 1 := by
            change |(s : ℝ) - (0 : ℝ)| ≤ 1
            rw [sub_zero, abs_of_nonneg s.2.1]
            exact s.2.2
          have h1 : |(s : ℝ) - ((0 : I) : ℝ)| * L ≤ 1 * L :=
            mul_le_mul_of_nonneg_right hs hL0
          have hp0 : (2 : ℝ) ^ (0 : ℕ) = 1 := rfl
          linarith)
      exact ⟨[], hchain, hq⟩
  | k + 1, a, b, η, L, hL0, hL_bound, hδ, hballs, hosc => by
      have hL2_nonneg : 0 ≤ L / 2 := div_nonneg hL0 (by norm_num)
      have hL2_bound : L / 2 ≤ (2 : ℝ) ^ k * (δ / 2) := by
        rw [pow_succ'] at hL_bound
        linarith
      obtain ⟨vs₁, hc₁, hq₁⟩ := poly_approx_aux k (bLeft η) (L / 2) hL2_nonneg hL2_bound hδ
        (fun s => hballs (bLeftSub s))
        (fun s t hst => by
          change dist (η (bLeftSub s)).1 (η (bLeftSub t)).1 < r
          apply hosc
          have heq : |(bLeftSub s : ℝ) - (bLeftSub t : ℝ)| * L = |(s : ℝ) - (t : ℝ)| * (L / 2) := by
            change |(s : ℝ) / 2 - (t : ℝ) / 2| * L = |(s : ℝ) - (t : ℝ)| * (L / 2)
            rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            ring
          linarith)
      obtain ⟨vs₂, hc₂, hq₂⟩ := poly_approx_aux k (bRight η) (L / 2) hL2_nonneg hL2_bound hδ
        (fun s => hballs (bRightSub s))
        (fun s t hst => by
          change dist (η (bRightSub s)).1 (η (bRightSub t)).1 < r
          apply hosc
          have heq : |(bRightSub s : ℝ) - (bRightSub t : ℝ)| * L = |(s : ℝ) - (t : ℝ)| * (L / 2) := by
            change |(1 + (s : ℝ)) / 2 - (1 + (t : ℝ)) / 2| * L = |(s : ℝ) - (t : ℝ)| * (L / 2)
            have hsub : (1 + (s : ℝ)) / 2 - (1 + (t : ℝ)) / 2 = ((s : ℝ) - (t : ℝ)) / 2 := by ring
            rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            ring
          linarith)
      refine ⟨vs₁ ++ (η bMid) :: vs₂, validSegChain_append hc₁ hc₂, ?_⟩
      rw [segChainQuot_append hc₁ hc₂, ← hq₁, ← hq₂, ← Path.Homotopic.Quotient.mk_trans,
        bLeft_trans_bRight]

private lemma nat_le_two_pow_real (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

/-- `[lem:R-polygonal-loop]` Every path in an open subset `Ω` of a real normed space is
endpoint-homotopic in `Ω` to a polygonal chain of affine segments inside `Ω`. -/
lemma lem_18_13_3 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} (hΩ : IsOpen Ω) (x y : Ω) (γ : Path x y) :
    ∃ (vs : List Ω) (hchain : ValidSegChain Ω x vs y),
      Path.Homotopic.Quotient.mk γ = segChainQuot x vs y hchain := by
  have hex : ∀ t : I, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (γ t).1 (2 * ρ) ⊆ Ω := by
    intro t
    obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp hΩ (γ t).1 (γ t).2
    refine ⟨R / 2, half_pos hR_pos, ?_⟩
    rwa [mul_div_cancel₀ _ two_ne_zero]
  choose ρ hρ_pos hρ_ball using hex
  let U : I → Set I := fun t => {s : I | dist (γ s).1 (γ t).1 < ρ t}
  have hU_open : ∀ t : I, IsOpen (U t) := fun t =>
    isOpen_lt ((continuous_subtype_val.comp γ.continuous).dist continuous_const) continuous_const
  have hU_cover : (Set.univ : Set I) ⊆ ⋃ t : I, U t := fun s _ =>
    Set.mem_iUnion.mpr ⟨s, by simp [U, hρ_pos s]⟩
  obtain ⟨F, hF_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  have hF_ne : F.Nonempty := by
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hF_cover (Set.mem_univ (0 : I)))
    obtain ⟨htF, _⟩ := Set.mem_iUnion.mp ht
    exact ⟨t, htF⟩
  let r : ℝ := F.inf' hF_ne ρ
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hF_ne).mpr fun t _ => hρ_pos t
  have hballs : ∀ s : I, Metric.ball (γ s).1 r ⊆ Ω := by
    intro s z hz
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hF_cover (Set.mem_univ s))
    obtain ⟨htF, hst⟩ := Set.mem_iUnion.mp ht
    have hr_le : r ≤ ρ t := Finset.inf'_le ρ htF
    have hzt : dist z (γ t).1 < 2 * ρ t := by
      have h1 : dist z (γ s).1 < r := Metric.mem_ball.mp hz
      have h2 : dist (γ s).1 (γ t).1 < ρ t := hst
      have h3 : dist z (γ t).1 ≤ dist z (γ s).1 + dist (γ s).1 (γ t).1 := dist_triangle _ _ _
      linarith
    exact hρ_ball t (Metric.mem_ball.mpr hzt)
  have huc := CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp γ.continuous)
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc r hr_pos
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / (δ / 2))
  have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := nat_le_two_pow_real k
  have hk_bound : (1 : ℝ) ≤ (2 : ℝ) ^ k * (δ / 2) := by
    have hδ2 : 0 < δ / 2 := half_pos hδ_pos
    have h1 : 1 < (k : ℝ) * (δ / 2) := (div_lt_iff₀ hδ2).mp hk
    nlinarith
  exact poly_approx_aux k γ 1 zero_le_one hk_bound hδ_pos hballs fun s t hst => by
    apply hδ
    rw [Subtype.dist_eq, Real.dist_eq]
    linarith

end CConvexGromov.Paper
