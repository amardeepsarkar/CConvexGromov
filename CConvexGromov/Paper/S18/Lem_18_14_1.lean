import CConvexGromov.Foundations.CConvex
import CConvexGromov.Paper.S18.Lem_18_13
import CConvexGromov.Standard.ApsSupports.Homotopy
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UniformSpace.Compact

namespace CConvexGromov.Paper

open CConvexGromov unitInterval

/-! ### Private helpers for `lem_18_14_1` -/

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
  apply Path.ext
  funext t
  rw [Path.trans_apply]
  split_ifs with h
  · change η (bLeftSub _) = η t
    congr 1; ext; dsimp [bLeftSub]; ring
  · change η (bRightSub _) = η t
    congr 1; ext; dsimp [bRightSub]; ring

private lemma nat_le_two_pow_real (k : ℕ) : (k : ℝ) ≤ (2 : ℝ) ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    push_cast
    rw [pow_succ]
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num)
    linarith

/-- Pick `v₀` with `ℓ v₀ ≠ 0`. -/
private noncomputable def pickNonzero {n : ℕ} (ℓ : Cn n →L[ℂ] ℂ) (hℓ : ℓ ≠ 0) : Cn n :=
  Classical.choose (show ∃ x, ℓ x ≠ 0 from by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext fun x => by simp [h x]))

private lemma pickNonzero_spec {n : ℕ} (ℓ : Cn n →L[ℂ] ℂ) (hℓ : ℓ ≠ 0) :
    ℓ (pickNonzero ℓ hℓ) ≠ 0 :=
  Classical.choose_spec (show ∃ x, ℓ x ≠ 0 from by
    by_contra! h
    exact hℓ (ContinuousLinearMap.ext fun x => by simp [h x]))

/-- A vector `e` with `ℓ e = 1`. -/
private noncomputable def liftVec {n : ℕ} (ℓ : Cn n →L[ℂ] ℂ) (hℓ : ℓ ≠ 0) : Cn n :=
  (ℓ (pickNonzero ℓ hℓ))⁻¹ • pickNonzero ℓ hℓ

private lemma liftVec_apply {n : ℕ} (ℓ : Cn n →L[ℂ] ℂ) (hℓ : ℓ ≠ 0) :
    ℓ (liftVec ℓ hℓ) = 1 := by
  unfold liftVec
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ (pickNonzero_spec ℓ hℓ)]

private def projImg {n : ℕ} (Ω : Set (Cn n)) (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ) : Set ℂ :=
  (fun z : Cn n => ℓ z + c) '' Ω

private def projMap {n : ℕ} {Ω : Set (Cn n)} (ℓ : Cn n →L[ℂ] ℂ) (c : ℂ) :
    C(Ω, projImg Ω ℓ c) :=
  ⟨fun z => ⟨ℓ z.1 + c, ⟨z.1, z.2, rfl⟩⟩,
   ((ℓ.continuous.comp continuous_subtype_val).add continuous_const).subtype_mk _⟩

/-- Fiber path: if `z₁, z₂ : Ω` have `ℓ z₁ = ℓ z₂`, find a path in `Ω` from `z₁` to `z₂`
whose `ℓ`-image is constant. -/
private lemma fiber_path {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    {ℓ : Cn n →L[ℂ] ℂ} (z₁ z₂ : Ω) (hfib : ℓ z₁.1 = ℓ z₂.1) :
    ∃ p : Path z₁ z₂, ∀ t : I, ℓ (p t).1 = ℓ z₁.1 := by
  by_cases hzeq : z₁ = z₂
  · subst hzeq
    exact ⟨Path.refl z₁, fun _ => rfl⟩
  · have hne : z₁.1 ≠ z₂.1 := fun h => hzeq (Subtype.ext h)
    set v := z₂.1 - z₁.1
    have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
    have hℓv : ℓ v = 0 := by simp [v, map_sub, hfib]
    have h0_mem : (0 : ℂ) ∈ lineSlice Ω z₁.1 v := by simp [lineSlice, z₁.2]
    have h1_mem : (1 : ℂ) ∈ lineSlice Ω z₁.1 v := by
      show z₁.1 + (1 : ℂ) • v ∈ Ω
      simp [v, z₂.2]
    have hS_ne : (lineSlice Ω z₁.1 v).Nonempty := ⟨0, h0_mem⟩
    have hS_isc : IsSimplyConnected (lineSlice Ω z₁.1 v) :=
      ((hc.2 z₁.1 v hv_ne).resolve_left (Set.Nonempty.ne_empty hS_ne)).2
    obtain ⟨α, hα⟩ := hS_isc.isPathConnected.joinedIn 0 h0_mem 1 h1_mem
    let f : ℂ → Cn n := fun ζ => z₁.1 + ζ • v
    have hf_cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    have hsrc : f (α 0) = z₁.1 := by simp [f, α.source]
    have htgt : f (α 1) = z₂.1 := by simp [f, v, α.target]
    let p : Path z₁ z₂ :=
      { toContinuousMap :=
          ⟨fun t => ⟨f (α t), hα t⟩, by
            apply Continuous.subtype_mk
            show Continuous (fun t : I => f (α t))
            exact hf_cont.comp α.continuous⟩
        source' := Subtype.ext hsrc
        target' := Subtype.ext htgt }
    exact ⟨p, fun t => by
      show ℓ (z₁.1 + (α t) • v) = ℓ z₁.1
      rw [map_add, map_smul, hℓv, smul_zero, add_zero]⟩

private lemma lift_small_path {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    {ℓ : Cn n →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) (c : ℂ)
    {z_a z_b z_0 : Ω} (η : Path (projMap ℓ c z_a) (projMap ℓ c z_b))
    (hz_0 : projMap ℓ c z_0 = η 0)
    (hmem : ∀ u : I, z_0.1 + ((η u).1 - (η 0).1) • liftVec ℓ hℓ ∈ Ω) :
    ∃ p : Path z_a z_b,
      Path.Homotopic.Quotient.mk (p.map (projMap ℓ c).continuous) =
        Path.Homotopic.Quotient.mk η := by
  let g : I → Cn n := fun u => z_0.1 + ((η u).1 - (η 0).1) • liftVec ℓ hℓ
  have hg_cont : Continuous g :=
    continuous_const.add
      (((continuous_subtype_val.comp η.continuous).sub continuous_const).smul continuous_const)
  let y_1 : Ω := ⟨g 1, hmem 1⟩
  let p_mid : Path z_0 y_1 :=
    { toContinuousMap := ⟨fun u => ⟨g u, hmem u⟩, hg_cont.subtype_mk _⟩
      source' := by ext; simp [g]
      target' := rfl }
  have hp_mid_proj : ∀ u : I, projMap ℓ c (p_mid u) = η u := by
    intro u
    apply Subtype.ext
    have h0_val : ℓ z_0.1 + c = (η 0).1 := congrArg Subtype.val hz_0
    change ℓ (z_0.1 + ((η u).1 - (η 0).1) • liftVec ℓ hℓ) + c = (η u).1
    rw [map_add, map_smul, liftVec_apply, smul_eq_mul, mul_one]
    calc ℓ z_0.1 + ((η u).1 - (η 0).1) + c
        = (ℓ z_0.1 + c) + ((η u).1 - (η 0).1) := by ring
      _ = (η 0).1 + ((η u).1 - (η 0).1) := by rw [h0_val]
      _ = (η u).1 := by ring
  have hw0 : projMap ℓ c z_0 = projMap ℓ c z_a := hz_0.trans η.source
  have hw1 : projMap ℓ c y_1 = projMap ℓ c z_b := (hp_mid_proj 1).trans η.target
  have hfib_a : ℓ z_a.1 = ℓ z_0.1 := by
    have h := congrArg Subtype.val hw0.symm
    change ℓ z_a.1 + c = ℓ z_0.1 + c at h
    exact add_right_cancel h
  have hfib_b : ℓ y_1.1 = ℓ z_b.1 := by
    have h := congrArg Subtype.val hw1
    change ℓ y_1.1 + c = ℓ z_b.1 + c at h
    exact add_right_cancel h
  obtain ⟨p_left, hp_left⟩ := fiber_path hc z_a z_0 hfib_a
  obtain ⟨p_right, hp_right⟩ := fiber_path hc y_1 z_b hfib_b
  refine ⟨p_left.trans (p_mid.trans p_right), ?_⟩
  have hcont := (projMap (Ω := Ω) ℓ c).continuous
  rw [p_left.map_trans (p_mid.trans p_right) hcont, p_mid.map_trans p_right hcont]
  have hq₁ : p_left.map hcont = (Path.refl (projMap ℓ c z_a)).cast rfl hw0 := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change ℓ (p_left t).1 + c = ℓ z_a.1 + c
    rw [hp_left t]
  have hq₂ : p_mid.map hcont = η.cast hw0 hw1 := by
    apply Path.ext
    funext t
    exact hp_mid_proj t
  have hq₃ : p_right.map hcont = (Path.refl (projMap ℓ c z_b)).cast hw1 rfl := by
    apply Path.ext
    funext t
    apply Subtype.ext
    change ℓ (p_right t).1 + c = ℓ z_b.1 + c
    rw [hp_right t, hfib_b]
  have htrans23 :
      (η.cast hw0 hw1).trans ((Path.refl (projMap ℓ c z_b)).cast hw1 rfl) =
        (η.trans (Path.refl (projMap ℓ c z_b))).cast hw0 rfl :=
    (Path.cast_trans η (Path.refl _) hw0 hw1 rfl).symm
  have htrans123 :
      ((Path.refl (projMap ℓ c z_a)).cast rfl hw0).trans
        ((η.trans (Path.refl (projMap ℓ c z_b))).cast hw0 rfl) =
        ((Path.refl (projMap ℓ c z_a)).trans
          (η.trans (Path.refl (projMap ℓ c z_b)))).cast rfl rfl :=
    (Path.cast_trans (Path.refl _) (η.trans (Path.refl _)) rfl hw0 rfl).symm
  rw [hq₁, hq₂, hq₃, htrans23, htrans123, Path.cast_rfl_rfl]
  simp

private lemma lift_path_aux {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    {ℓ : Cn n →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ (k : ℕ) {z_a z_b : Ω} (η : Path (projMap ℓ c z_a) (projMap ℓ c z_b)) (L : ℝ),
      0 ≤ L → L ≤ (2 : ℝ) ^ k * (δ / 2) →
      (∀ s : I, ∃ z_s : Ω, projMap ℓ c z_s = η s ∧
        ∀ u : I, |(u : ℝ) - (s : ℝ)| * L < δ →
          z_s.1 + ((η u).1 - (η s).1) • liftVec ℓ hℓ ∈ Ω) →
      ∃ p : Path z_a z_b,
        Path.Homotopic.Quotient.mk (p.map (projMap ℓ c).continuous) =
          Path.Homotopic.Quotient.mk η
  | 0, _, _, η, L, hL0, hL_bound, hcov => by
      obtain ⟨z_0, hz_0, hmem_0⟩ := hcov 0
      refine lift_small_path hc hℓ c η hz_0 (fun u => hmem_0 u ?_)
      have hu : |(u : ℝ) - ((0 : I) : ℝ)| ≤ 1 := by
        change |(u : ℝ) - (0 : ℝ)| ≤ 1
        rw [sub_zero, abs_of_nonneg u.2.1]
        exact u.2.2
      have h1 : |(u : ℝ) - ((0 : I) : ℝ)| * L ≤ 1 * L :=
        mul_le_mul_of_nonneg_right hu hL0
      have hp0 : (2 : ℝ) ^ (0 : ℕ) = 1 := rfl
      linarith
  | k + 1, z_a, z_b, η, L, hL0, hL_bound, hcov => by
      have hL2_nonneg : 0 ≤ L / 2 := div_nonneg hL0 (by norm_num)
      have hL2_bound : L / 2 ≤ (2 : ℝ) ^ k * (δ / 2) := by
        rw [pow_succ'] at hL_bound
        linarith
      obtain ⟨z_m, hm, _⟩ := hcov bMid
      let η₁ : Path (projMap ℓ c z_a) (projMap ℓ c z_m) := (bLeft η).cast rfl hm
      let η₂ : Path (projMap ℓ c z_m) (projMap ℓ c z_b) := (bRight η).cast hm rfl
      obtain ⟨p₁, hp₁⟩ := lift_path_aux hc hℓ c hδ k η₁ (L / 2) hL2_nonneg hL2_bound
        (fun s => by
          obtain ⟨z_s, hz_s, hmem_s⟩ := hcov (bLeftSub s)
          refine ⟨z_s, hz_s, fun u hu => hmem_s (bLeftSub u) ?_⟩
          have heq : |(bLeftSub u : ℝ) - (bLeftSub s : ℝ)| * L =
              |(u : ℝ) - (s : ℝ)| * (L / 2) := by
            change |(u : ℝ) / 2 - (s : ℝ) / 2| * L = |(u : ℝ) - (s : ℝ)| * (L / 2)
            rw [← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            ring
          linarith)
      obtain ⟨p₂, hp₂⟩ := lift_path_aux hc hℓ c hδ k η₂ (L / 2) hL2_nonneg hL2_bound
        (fun s => by
          obtain ⟨z_s, hz_s, hmem_s⟩ := hcov (bRightSub s)
          refine ⟨z_s, hz_s, fun u hu => hmem_s (bRightSub u) ?_⟩
          have heq : |(bRightSub u : ℝ) - (bRightSub s : ℝ)| * L =
              |(u : ℝ) - (s : ℝ)| * (L / 2) := by
            change |(1 + (u : ℝ)) / 2 - (1 + (s : ℝ)) / 2| * L = |(u : ℝ) - (s : ℝ)| * (L / 2)
            have hsub : (1 + (u : ℝ)) / 2 - (1 + (s : ℝ)) / 2 = ((u : ℝ) - (s : ℝ)) / 2 := by ring
            rw [hsub, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
            ring
          linarith)
      refine ⟨p₁.trans p₂, ?_⟩
      have hcont := (projMap (Ω := Ω) ℓ c).continuous
      rw [p₁.map_trans p₂ hcont, Path.Homotopic.Quotient.mk_trans, hp₁, hp₂,
        ← Path.Homotopic.Quotient.mk_trans]
      congr 1
      change ((bLeft η).cast rfl hm).trans ((bRight η).cast hm rfl) = η
      rw [← Path.cast_trans, Path.cast_rfl_rfl, bLeft_trans_bRight]

/-- `[lem:R-projection-c1]` The image of a `ℂ`-convex domain `Ω ⊂ ℂⁿ` under any nonconstant
complex affine map `z ↦ ℓ z + c` (`ℓ ≠ 0`) is an open, connected, simply connected subset of `ℂ`. -/
lemma lem_18_14_1 {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    {ℓ : Cn n →L[ℂ] ℂ} (hℓ : ℓ ≠ 0) (c : ℂ) :
    IsOpen ((fun z : Cn n => ℓ z + c) '' Ω) ∧
    IsConnected ((fun z : Cn n => ℓ z + c) '' Ω) ∧
    SimplyConnectedSpace ((fun z : Cn n => ℓ z + c) '' Ω) := by
  change IsOpen (projImg Ω ℓ c) ∧ IsConnected (projImg Ω ℓ c) ∧
    SimplyConnectedSpace (projImg Ω ℓ c)
  set e := liftVec ℓ hℓ
  have he : ℓ e = 1 := liftVec_apply ℓ hℓ
  have he1_pos : (0 : ℝ) < ‖e‖ + 1 := by positivity
  -- Part 1: IsOpen
  have hG_open : IsOpen (projImg Ω ℓ c) := by
    rw [Metric.isOpen_iff]
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp hc.1.1 z hz
    refine ⟨R / (‖e‖ + 1), div_pos hR_pos he1_pos, fun w' hw' => ?_⟩
    have hw'_close : ‖w' - (ℓ z + c)‖ < R / (‖e‖ + 1) := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hw'
    refine ⟨z + (w' - (ℓ z + c)) • e, hR_ball ?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      calc ‖w' - (ℓ z + c)‖ * ‖e‖
          ≤ ‖w' - (ℓ z + c)‖ * (‖e‖ + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
        _ < R / (‖e‖ + 1) * (‖e‖ + 1) := mul_lt_mul_of_pos_right hw'_close he1_pos
        _ = R := div_mul_cancel₀ R he1_pos.ne'
    · show ℓ (z + (w' - (ℓ z + c)) • e) + c = w'
      rw [map_add, map_smul, he, smul_eq_mul, mul_one]
      ring
  -- Part 2: IsConnected
  have hG_conn : IsConnected (projImg Ω ℓ c) :=
    hc.1.2.image _ (ℓ.continuous.add continuous_const).continuousOn
  -- Part 3: SimplyConnectedSpace
  have hG_sc : SimplyConnectedSpace (projImg Ω ℓ c) := by
    rw [simply_connected_iff_loops_nullhomotopic]
    have hπ_surj : Function.Surjective (projMap (Ω := Ω) ℓ c) := by
      rintro ⟨_, z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
    have : SimplyConnectedSpace Ω := (lem_18_13 hc).2
    refine ⟨hπ_surj.pathConnectedSpace (projMap ℓ c).continuous, ?_⟩
    intro w₀
    rcases hπ_surj w₀ with ⟨z₀, rfl⟩
    intro γ
    have hex : ∀ t : I, ∃ (z_t : Ω) (ρ : ℝ),
        projMap ℓ c z_t = γ t ∧ 0 < ρ ∧ Metric.ball z_t.1 (2 * ρ) ⊆ Ω := by
      intro t
      obtain ⟨z_t, hz_t⟩ := hπ_surj (γ t)
      obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp hc.1.1 z_t.1 z_t.2
      refine ⟨z_t, R / 2, hz_t, half_pos hR_pos, ?_⟩
      rwa [mul_div_cancel₀ _ two_ne_zero]
    choose z_t ρ hzt_proj hρ_pos hρ_ball using hex
    let U : I → Set I := fun t => {s : I | ‖(γ s).1 - (γ t).1‖ * (‖e‖ + 1) < ρ t}
    have hU_open : ∀ t : I, IsOpen (U t) := fun t =>
      isOpen_lt
        ((((continuous_subtype_val.comp γ.continuous).sub continuous_const).norm).mul
          continuous_const)
        continuous_const
    have hU_cover : (Set.univ : Set I) ⊆ ⋃ t : I, U t := fun s _ =>
      Set.mem_iUnion.mpr ⟨s, by simp [U, hρ_pos s]⟩
    obtain ⟨F, hF_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
    have hF_ne : F.Nonempty := by
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hF_cover (Set.mem_univ (0 : I)))
      obtain ⟨htF, _⟩ := Set.mem_iUnion.mp ht
      exact ⟨t, htF⟩
    let r : ℝ := F.inf' hF_ne ρ
    have hr_pos : 0 < r := (Finset.lt_inf'_iff hF_ne).mpr fun t _ => hρ_pos t
    have hballs : ∀ s : I, ∃ z_s : Ω, projMap ℓ c z_s = γ s ∧ Metric.ball z_s.1 r ⊆ Ω := by
      intro s
      obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hF_cover (Set.mem_univ s))
      obtain ⟨htF, hst⟩ := Set.mem_iUnion.mp ht
      have hr_le : r ≤ ρ t := Finset.inf'_le ρ htF
      let zs_val : Cn n := (z_t t).1 + ((γ s).1 - (γ t).1) • e
      have hzs_dist : dist zs_val (z_t t).1 < ρ t := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
        calc ‖(γ s).1 - (γ t).1‖ * ‖e‖
            ≤ ‖(γ s).1 - (γ t).1‖ * (‖e‖ + 1) :=
              mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
          _ < ρ t := hst
      have hzs_mem : zs_val ∈ Ω := by
        apply hρ_ball t
        rw [Metric.mem_ball]
        linarith [hρ_pos t]
      refine ⟨⟨zs_val, hzs_mem⟩, ?_, ?_⟩
      · apply Subtype.ext
        have ht_val : ℓ (z_t t).1 + c = (γ t).1 := congrArg Subtype.val (hzt_proj t)
        change ℓ ((z_t t).1 + ((γ s).1 - (γ t).1) • e) + c = (γ s).1
        rw [map_add, map_smul, he, smul_eq_mul, mul_one]
        calc ℓ (z_t t).1 + ((γ s).1 - (γ t).1) + c
            = (ℓ (z_t t).1 + c) + ((γ s).1 - (γ t).1) := by ring
          _ = (γ t).1 + ((γ s).1 - (γ t).1) := by rw [ht_val]
          _ = (γ s).1 := by ring
      · intro x hx
        apply hρ_ball t
        rw [Metric.mem_ball] at hx ⊢
        have htri : dist x (z_t t).1 ≤ dist x zs_val + dist zs_val (z_t t).1 :=
          dist_triangle _ _ _
        linarith
    have huc :=
      CompactSpace.uniformContinuous_of_continuous (continuous_subtype_val.comp γ.continuous)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuous_iff.mp huc (r / (‖e‖ + 1)) (div_pos hr_pos he1_pos)
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / (δ / 2))
    have hk_pow : (k : ℝ) ≤ (2 : ℝ) ^ k := nat_le_two_pow_real k
    have hk_bound : (1 : ℝ) ≤ (2 : ℝ) ^ k * (δ / 2) := by
      have hδ2 : 0 < δ / 2 := half_pos hδ_pos
      have h1 : 1 < (k : ℝ) * (δ / 2) := (div_lt_iff₀ hδ2).mp hk
      nlinarith
    obtain ⟨p, hp⟩ := lift_path_aux hc hℓ c hδ_pos k γ 1 zero_le_one hk_bound (fun s => by
      obtain ⟨z_s, hz_s, hball_s⟩ := hballs s
      refine ⟨z_s, hz_s, fun u hu => hball_s ?_⟩
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      have hu_close : ‖(γ u).1 - (γ s).1‖ < r / (‖e‖ + 1) := by
        rw [← dist_eq_norm]
        apply hδ
        rw [Subtype.dist_eq, Real.dist_eq]
        linarith
      calc ‖(γ u).1 - (γ s).1‖ * ‖e‖
          ≤ ‖(γ u).1 - (γ s).1‖ * (‖e‖ + 1) :=
            mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)
        _ < r / (‖e‖ + 1) * (‖e‖ + 1) := mul_lt_mul_of_pos_right hu_close he1_pos
        _ = r := div_mul_cancel₀ r he1_pos.ne')
    have hp_refl : Path.Homotopic.Quotient.mk p = Path.Homotopic.Quotient.mk (Path.refl z₀) :=
      Subsingleton.elim _ _
    have hrefl_map :
        (Path.refl z₀).map (projMap ℓ c).continuous = Path.refl (projMap ℓ c z₀) := by
      apply Path.ext
      funext _
      rfl
    have hmap_eq :
        Path.Homotopic.Quotient.mk (p.map (projMap ℓ c).continuous) =
          Path.Homotopic.Quotient.mk (Path.refl (projMap ℓ c z₀)) := by
      calc Path.Homotopic.Quotient.mk (p.map (projMap ℓ c).continuous)
          = (Path.Homotopic.Quotient.mk p).map (projMap ℓ c) := rfl
        _ = (Path.Homotopic.Quotient.mk (Path.refl z₀)).map (projMap ℓ c) := by rw [hp_refl]
        _ = Path.Homotopic.Quotient.mk ((Path.refl z₀).map (projMap ℓ c).continuous) := rfl
        _ = Path.Homotopic.Quotient.mk (Path.refl (projMap ℓ c z₀)) := by rw [hrefl_map]
    exact Path.Homotopic.Quotient.exact (hp.symm.trans hmap_eq)
  exact ⟨hG_open, hG_conn, hG_sc⟩

end CConvexGromov.Paper
