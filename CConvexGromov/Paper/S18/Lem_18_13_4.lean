import CConvexGromov.Foundations.CConvex
import CConvexGromov.Standard.ApsSupports.Homotopy
import Mathlib.Topology.Compactness.Compact

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.ApsSupports unitInterval

private noncomputable def liftRadialPath {n : ℕ} {Ω : Set (Cn n)} {z₀ : Cn n} (hz₀ : z₀ ∈ Ω)
    (p : Ω) (α : Path (0 : ℂ) (1 : ℂ))
    (hα : ∀ u : I, z₀ + (α u) • (p.1 - z₀) ∈ Ω) :
    Path (⟨z₀, hz₀⟩ : Ω) p where
  toContinuousMap :=
    ⟨fun u => ⟨z₀ + (α u) • (p.1 - z₀), hα u⟩,
      (continuous_const.add (α.continuous.smul continuous_const)).subtype_mk _⟩
  source' := by
    apply Subtype.ext
    change z₀ + (α 0) • (p.1 - z₀) = z₀
    rw [α.source, zero_smul, add_zero]
  target' := by
    apply Subtype.ext
    change z₀ + (α 1) • (p.1 - z₀) = p.1
    rw [α.target, one_smul, add_sub_cancel]

private lemma exists_radial_slice_path {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    {z₀ : Cn n} (hz₀ : z₀ ∈ Ω) (w : Cn n) (hw_mem : w ∈ Ω) (hw : w ≠ z₀) :
    ∃ α : Path (0 : ℂ) (1 : ℂ), ∀ u : I, z₀ + (α u) • (w - z₀) ∈ Ω := by
  let S : Set ℂ := lineSlice Ω z₀ (w - z₀)
  have hv : w - z₀ ≠ 0 := sub_ne_zero.mpr hw
  have h0S : (0 : ℂ) ∈ S := by simpa [S, lineSlice] using hz₀
  have h1S : (1 : ℂ) ∈ S := by simpa [S, lineSlice] using hw_mem
  have hS_ne : S ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨0, h0S⟩
  have hS_sc : IsSimplyConnected S := ((hc.2 z₀ (w - z₀) hv).resolve_left hS_ne).2
  exact hS_sc.isPathConnected.joinedIn 0 h0S 1 h1S

private noncomputable def chosenRadialClass {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    {z₀ : Cn n} (hz₀ : z₀ ∈ Ω) (p : Ω) (hp : p.1 ≠ z₀) :
    Path.Homotopic.Quotient (⟨z₀, hz₀⟩ : Ω) p :=
  let hex := exists_radial_slice_path hc hz₀ p.1 p.2 hp
  Path.Homotopic.Quotient.mk
    (liftRadialPath hz₀ p (Classical.choose hex) (Classical.choose_spec hex))

private lemma liftRadialPath_eq_chosen {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    {z₀ : Cn n} (hz₀ : z₀ ∈ Ω) (p : Ω) (hp : p.1 ≠ z₀)
    (α : Path (0 : ℂ) (1 : ℂ)) (hα : ∀ u : I, z₀ + (α u) • (p.1 - z₀) ∈ Ω) :
    Path.Homotopic.Quotient.mk (liftRadialPath hz₀ p α hα) = chosenRadialClass hc hz₀ p hp := by
  dsimp [chosenRadialClass]
  set hex := exists_radial_slice_path hc hz₀ p.1 p.2 hp
  let γ := Classical.choose hex
  have hγ : ∀ u : I, z₀ + (γ u) • (p.1 - z₀) ∈ Ω := Classical.choose_spec hex
  let S : Set ℂ := lineSlice Ω z₀ (p.1 - z₀)
  have hv : p.1 - z₀ ≠ 0 := sub_ne_zero.mpr hp
  have h0S : (0 : ℂ) ∈ S := by simpa [S, lineSlice] using hz₀
  have h1S : (1 : ℂ) ∈ S := by simp [S, lineSlice, p.2]
  have hS_ne : S ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨0, h0S⟩
  have : SimplyConnectedSpace S := ((hc.2 z₀ (p.1 - z₀) hv).resolve_left hS_ne).2
  let αS : Path (⟨0, h0S⟩ : S) (⟨1, h1S⟩ : S) :=
    { toContinuousMap := ⟨fun u => ⟨α u, hα u⟩, α.continuous.subtype_mk _⟩
      source' := by apply Subtype.ext; exact α.source
      target' := by apply Subtype.ext; exact α.target }
  let γS : Path (⟨0, h0S⟩ : S) (⟨1, h1S⟩ : S) :=
    { toContinuousMap := ⟨fun u => ⟨γ u, hγ u⟩, γ.continuous.subtype_mk _⟩
      source' := by apply Subtype.ext; exact γ.source
      target' := by apply Subtype.ext; exact γ.target }
  rcases SimplyConnectedSpace.paths_homotopic αS γS with ⟨H⟩
  apply Quotient.sound
  let emb : S → Ω := fun ζ => ⟨z₀ + ζ.1 • (p.1 - z₀), ζ.2⟩
  have hemb : Continuous emb :=
    (continuous_const.add (continuous_subtype_val.smul continuous_const)).subtype_mk _
  refine ⟨{
    toContinuousMap := ⟨fun x => emb (H x), hemb.comp H.continuous⟩
    map_zero_left := fun u => congrArg emb (H.map_zero_left u)
    map_one_left := fun u => congrArg emb (H.map_one_left u)
    prop' := fun τ x hx => congrArg emb (H.prop' τ x hx)
  }⟩

private lemma cast_symm_trans {X : Type*} [TopologicalSpace X] {x₀ a b p q : X}
    (L : Path.Homotopic.Quotient x₀ a) (R : Path.Homotopic.Quotient x₀ b)
    (ha : p = a) (hb : q = b) :
    (L.symm.trans R).cast ha hb =
      (L.cast rfl ha).symm.trans (R.cast rfl hb) := by
  subst ha
  subst hb
  simp

private lemma short_seg_factor {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    {z₀ : Cn n} (hz₀ : z₀ ∈ Ω) (p q : Ω) (hseg : segMem Ω p.1 q.1)
    (hp : p.1 ≠ z₀) (hq : q.1 ≠ z₀)
    (α : Path (0 : ℂ) (1 : ℂ))
    (hα : ∀ u s : I, z₀ + (α u) • (((1 - (s : ℝ)) • p.1 + (s : ℝ) • q.1) - z₀) ∈ Ω) :
    Path.Homotopic.Quotient.mk (segPath p q hseg) =
      (chosenRadialClass hc hz₀ p hp).symm.trans (chosenRadialClass hc hz₀ q hq) := by
  let f : I × I → Cn n := fun x =>
    z₀ + (α x.1) • (((1 - (x.2 : ℝ)) • p.1 + (x.2 : ℝ) • q.1) - z₀)
  have hf_cont : Continuous f := by
    have hu : Continuous (fun x : I × I => α x.1) := α.continuous.comp continuous_fst
    have hs : Continuous (fun x : I × I => (x.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
    exact continuous_const.add (hu.smul
      ((((continuous_const.sub hs).smul continuous_const).add
        (hs.smul continuous_const)).sub continuous_const))
  let F : C(I × I, Ω) := ⟨fun x => ⟨f x, hα x.1 x.2⟩, hf_cont.subtype_mk _⟩
  have hbot : ∀ s : I, F (0, s) = ⟨z₀, hz₀⟩ := by
    intro s
    apply Subtype.ext
    change z₀ + (α 0) • _ = z₀
    rw [α.source, zero_smul, add_zero]
  have hF10 : F (1, 0) = p := by
    apply Subtype.ext
    change z₀ + (α 1) • (((1 - (0 : ℝ)) • p.1 + (0 : ℝ) • q.1) - z₀) = p.1
    rw [α.target, one_smul]
    simp
  have hF11 : F (1, 1) = q := by
    apply Subtype.ext
    change z₀ + (α 1) • (((1 - (1 : ℝ)) • p.1 + (1 : ℝ) • q.1) - z₀) = q.1
    rw [α.target, one_smul]
    simp
  have hsq := topClass_eq_symm_trans_of_square F hbot
  have htop_eq : Path.Homotopic.Quotient.mk (segPath p q hseg) =
      (Path.Homotopic.Quotient.mk (squareTopPath F)).cast hF10.symm hF11.symm := by
    rw [← Path.Homotopic.Quotient.mk_cast]
    congr 1
    apply Path.ext
    funext s
    apply Subtype.ext
    change (1 - (s : ℝ)) • p.1 + (s : ℝ) • q.1 =
      z₀ + (α 1) • (((1 - (s : ℝ)) • p.1 + (s : ℝ) • q.1) - z₀)
    rw [α.target, one_smul, add_sub_cancel]
  have hαp : ∀ u : I, z₀ + (α u) • (p.1 - z₀) ∈ Ω := fun u => by simpa using hα u 0
  have hαq : ∀ u : I, z₀ + (α u) • (q.1 - z₀) ∈ Ω := fun u => by simpa using hα u 1
  have hleft_eq : Path.Homotopic.Quotient.mk (liftRadialPath hz₀ p α hαp) =
      (Path.Homotopic.Quotient.mk (squareLeftPath F (hbot 0))).cast rfl hF10.symm := by
    rw [← Path.Homotopic.Quotient.mk_cast]
    congr 1
    apply Path.ext
    funext u
    apply Subtype.ext
    change z₀ + (α u) • (p.1 - z₀) =
      z₀ + (α u) • (((1 - (0 : ℝ)) • p.1 + (0 : ℝ) • q.1) - z₀)
    simp
  have hright_eq : Path.Homotopic.Quotient.mk (liftRadialPath hz₀ q α hαq) =
      (Path.Homotopic.Quotient.mk (squareRightPath F (hbot 1))).cast rfl hF11.symm := by
    rw [← Path.Homotopic.Quotient.mk_cast]
    congr 1
    apply Path.ext
    funext u
    apply Subtype.ext
    change z₀ + (α u) • (q.1 - z₀) =
      z₀ + (α u) • (((1 - (1 : ℝ)) • p.1 + (1 : ℝ) • q.1) - z₀)
    simp
  rw [← liftRadialPath_eq_chosen hc hz₀ p hp α hαp,
    ← liftRadialPath_eq_chosen hc hz₀ q hq α hαq,
    htop_eq, hleft_eq, hright_eq, hsq]
  exact cast_symm_trans _ _ hF10.symm hF11.symm

private lemma local_radial_tube {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    {z₀ : Cn n} (hz₀ : z₀ ∈ Ω) (w : Cn n) (hw_mem : w ∈ Ω) (hw : w ≠ z₀) :
    ∃ (ε : ℝ) (α : Path (0 : ℂ) (1 : ℂ)),
      0 < ε ∧ ∀ y : Cn n, ‖y - w‖ < ε → ∀ u : I, z₀ + (α u) • (y - z₀) ∈ Ω := by
  obtain ⟨α, hα⟩ := exists_radial_slice_path hc hz₀ w hw_mem hw
  let curve : I → Cn n := fun u => z₀ + (α u) • (w - z₀)
  have hcurve_cont : Continuous curve :=
    continuous_const.add (α.continuous.smul continuous_const)
  have hex_r : ∀ u : I, ∃ ρ : ℝ, 0 < ρ ∧ Metric.ball (curve u) (2 * ρ) ⊆ Ω := by
    intro u
    obtain ⟨R, hR_pos, hR_ball⟩ := Metric.isOpen_iff.mp hc.1.1 (curve u) (hα u)
    refine ⟨R / 2, half_pos hR_pos, ?_⟩
    rwa [mul_div_cancel₀ _ two_ne_zero]
  choose ρ hρ_pos hρ_ball using hex_r
  let U : I → Set I := fun u => {v : I | dist (curve v) (curve u) < ρ u}
  have hU_open : ∀ u : I, IsOpen (U u) := fun u =>
    isOpen_lt (hcurve_cont.dist continuous_const) continuous_const
  have hU_cover : (Set.univ : Set I) ⊆ ⋃ u : I, U u := fun v _ =>
    Set.mem_iUnion.mpr ⟨v, by simp [U, hρ_pos v]⟩
  obtain ⟨F, hF_cover⟩ := isCompact_univ.elim_finite_subcover U hU_open hU_cover
  have hF_ne : F.Nonempty := by
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (hF_cover (Set.mem_univ (0 : I)))
    obtain ⟨huF, _⟩ := Set.mem_iUnion.mp hu
    exact ⟨u, huF⟩
  let r : ℝ := F.inf' hF_ne ρ
  have hr_pos : 0 < r := (Finset.lt_inf'_iff hF_ne).mpr fun u _ => hρ_pos u
  have hballs : ∀ v : I, Metric.ball (curve v) r ⊆ Ω := by
    intro v z hz
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (hF_cover (Set.mem_univ v))
    obtain ⟨huF, hvu⟩ := Set.mem_iUnion.mp hu
    have hr_le : r ≤ ρ u := Finset.inf'_le ρ huF
    have hzu : dist z (curve u) < 2 * ρ u := by
      have h1 : dist z (curve v) < r := Metric.mem_ball.mp hz
      have h2 : dist (curve v) (curve u) < ρ u := hvu
      have h3 : dist z (curve u) ≤ dist z (curve v) + dist (curve v) (curve u) :=
        dist_triangle _ _ _
      linarith
    exact hρ_ball u (Metric.mem_ball.mpr hzu)
  -- Bound ‖α u‖ on compact I via a finite cover by unit balls
  let V : I → Set I := fun u => {v : I | dist (α v) (α u) < 1}
  have hV_open : ∀ u : I, IsOpen (V u) := fun u =>
    isOpen_lt (α.continuous.dist continuous_const) continuous_const
  have hV_cover : (Set.univ : Set I) ⊆ ⋃ u : I, V u := fun v _ =>
    Set.mem_iUnion.mpr ⟨v, by simp [V]⟩
  obtain ⟨G, hG_cover⟩ := isCompact_univ.elim_finite_subcover V hV_open hV_cover
  have hG_ne : G.Nonempty := by
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (hG_cover (Set.mem_univ (0 : I)))
    obtain ⟨huG, _⟩ := Set.mem_iUnion.mp hu
    exact ⟨u, huG⟩
  let M : ℝ := G.sup' hG_ne (fun u => ‖α u‖ + 1)
  have hM_pos : 0 < M := by
    obtain ⟨u₀, hu₀⟩ := hG_ne
    have h0 : 0 < ‖α u₀‖ + 1 := by positivity
    exact lt_of_lt_of_le h0 (Finset.le_sup' (fun u => ‖α u‖ + 1) hu₀)
  have hα_bound : ∀ v : I, ‖α v‖ ≤ M := by
    intro v
    obtain ⟨u, hu⟩ := Set.mem_iUnion.mp (hG_cover (Set.mem_univ v))
    obtain ⟨huG, hvu⟩ := Set.mem_iUnion.mp hu
    have hvu' : dist (α v) (α u) < 1 := hvu
    have h1 : ‖α v - α u‖ < 1 := by rwa [dist_eq_norm] at hvu'
    have h2 : ‖α v‖ ≤ ‖α v - α u‖ + ‖α u‖ :=
      calc ‖α v‖ = ‖(α v - α u) + α u‖ := congrArg norm (sub_add_cancel (α v) (α u)).symm
        _ ≤ ‖α v - α u‖ + ‖α u‖ := norm_add_le (α v - α u) (α u)
    have h3 : ‖α u‖ + 1 ≤ M := Finset.le_sup' (fun x => ‖α x‖ + 1) huG
    linarith
  refine ⟨r / M, α, div_pos hr_pos hM_pos, fun y hy u => ?_⟩
  apply hballs u
  rw [Metric.mem_ball, dist_eq_norm]
  have hdiff : (z₀ + (α u) • (y - z₀)) - curve u = (α u) • (y - w) := by
    dsimp [curve]
    rw [add_sub_add_left_eq_sub, ← smul_sub, sub_sub_sub_cancel_right]
  rw [hdiff, norm_smul]
  have hle : ‖α u‖ * ‖y - w‖ ≤ M * ‖y - w‖ :=
    mul_le_mul_of_nonneg_right (hα_bound u) (norm_nonneg _)
  have hlt : M * ‖y - w‖ < r := by
    have h := mul_lt_mul_of_pos_left hy hM_pos
    rwa [mul_div_cancel₀ _ (ne_of_gt hM_pos)] at h
  exact lt_of_le_of_lt hle hlt

private noncomputable def halfLeftSub (t : I) : I :=
  ⟨(t : ℝ) / 2, ⟨div_nonneg t.2.1 (by norm_num), by linarith [t.2.2]⟩⟩

private noncomputable def halfRightSub (t : I) : I :=
  ⟨(1 + (t : ℝ)) / 2, ⟨div_nonneg (by linarith [t.2.1]) (by norm_num), by linarith [t.2.2]⟩⟩

private lemma combo_left {E : Type*} [AddCommGroup E] [Module ℝ E] (t : ℝ) (a b : E) :
    (1 - t) • a + t • ((1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b) =
      (1 - t / 2) • a + (t / 2) • b := by
  rw [smul_add, smul_smul, smul_smul, ← add_assoc, ← add_smul]
  refine congrArg₂ (· + ·) (congrArg (· • a) ?_) (congrArg (· • b) ?_) <;> ring

private lemma combo_right {E : Type*} [AddCommGroup E] [Module ℝ E] (t : ℝ) (a b : E) :
    (1 - t) • ((1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b) + t • b =
      (1 - (1 + t) / 2) • a + ((1 + t) / 2) • b := by
  rw [smul_add, smul_smul, smul_smul, add_assoc, ← add_smul]
  refine congrArg₂ (· + ·) (congrArg (· • a) ?_) (congrArg (· • b) ?_) <;> ring

private lemma mid_sub_left {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    ((1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b) - a = (1 / 2 : ℝ) • (b - a) := by
  calc ((1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b) - a
      = (1 / 2 : ℝ) • b + ((1 - (1 / 2 : ℝ)) • a - (1 : ℝ) • a) := by
          rw [one_smul, add_comm, add_sub_assoc]
    _ = (1 / 2 : ℝ) • b + ((1 - (1 / 2 : ℝ) - 1) • a) := by rw [← sub_smul]
    _ = (1 / 2 : ℝ) • b - (1 / 2 : ℝ) • a := by
          have h : (1 : ℝ) - 1 / 2 - 1 = -(1 / 2) := by ring
          rw [h, neg_smul, sub_eq_add_neg]
    _ = (1 / 2 : ℝ) • (b - a) := by rw [smul_sub]

private lemma right_sub_mid {E : Type*} [AddCommGroup E] [Module ℝ E] (a b : E) :
    b - ((1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b) = (1 / 2 : ℝ) • (b - a) := by
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by ring
  calc b - ((1 - (1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • b)
      = ((1 : ℝ) • b - (1 / 2 : ℝ) • b) - (1 / 2 : ℝ) • a := by
          rw [h1, one_smul, add_comm, sub_add_eq_sub_sub]
    _ = ((1 - 1 / 2 : ℝ) • b) - (1 / 2 : ℝ) • a := by rw [← sub_smul]
    _ = (1 / 2 : ℝ) • (b - a) := by rw [h1, smul_sub]

private lemma seg_bisect_factor {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    {z₀ : Cn n} (hz₀ : z₀ ∈ Ω) {S_pq : Set (Cn n)} {δ : ℝ}
    (hcover : ∀ x ∈ S_pq, ∃ α : Path (0 : ℂ) (1 : ℂ),
      ∀ y : Cn n, ‖y - x‖ < δ → ∀ u : I, z₀ + (α u) • (y - z₀) ∈ Ω) :
    ∀ (k : ℕ) (a b : Ω) (hseg : segMem Ω a.1 b.1),
      (∀ t : I, (1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1 ≠ z₀) →
      (∀ t : I, (1 - (t : ℝ)) • a.1 + (t : ℝ) • b.1 ∈ S_pq) →
      (ha : a.1 ≠ z₀) → (hb : b.1 ≠ z₀) →
      ‖b.1 - a.1‖ < (2 : ℝ) ^ k * δ →
      Path.Homotopic.Quotient.mk (segPath a b hseg) =
        (chosenRadialClass hc hz₀ a ha).symm.trans (chosenRadialClass hc hz₀ b hb)
  | 0, a, b, hseg, _havoid, hsub, ha, hb, hsmall => by
      have ha_in : a.1 ∈ S_pq := by
        simpa using hsub 0
      obtain ⟨α, hα⟩ := hcover a.1 ha_in
      have hsmall0 : ‖b.1 - a.1‖ < δ := by simpa using hsmall
      refine short_seg_factor hc hz₀ a b hseg ha hb α fun u s => hα _ ?_ u
      have hdiff : ((1 - (s : ℝ)) • a.1 + (s : ℝ) • b.1) - a.1 = (s : ℝ) • (b.1 - a.1) := by
        calc ((1 - (s : ℝ)) • a.1 + (s : ℝ) • b.1) - a.1
            = (s : ℝ) • b.1 + ((1 - (s : ℝ)) • a.1 - (1 : ℝ) • a.1) := by
                rw [one_smul, add_comm, add_sub_assoc]
          _ = (s : ℝ) • b.1 + ((1 - (s : ℝ) - 1) • a.1) := by rw [← sub_smul]
          _ = (s : ℝ) • b.1 - (s : ℝ) • a.1 := by
                have h : (1 : ℝ) - (s : ℝ) - 1 = -(s : ℝ) := by ring
                rw [h, neg_smul, sub_eq_add_neg]
          _ = (s : ℝ) • (b.1 - a.1) := by rw [smul_sub]
      rw [hdiff, norm_smul, Real.norm_of_nonneg s.2.1]
      have hs1 : (s : ℝ) * ‖b.1 - a.1‖ ≤ 1 * ‖b.1 - a.1‖ :=
        mul_le_mul_of_nonneg_right s.2.2 (norm_nonneg _)
      linarith
  | k + 1, a, b, hseg, havoid, hsub, ha, hb, hsmall => by
      let m : Ω := (segPath a b hseg) halfI
      have hm_val : m.1 = (1 - (1 / 2 : ℝ)) • a.1 + (1 / 2 : ℝ) • b.1 := rfl
      have hm_ne : m.1 ≠ z₀ := havoid halfI
      have hseg_am : segMem Ω a.1 m.1 := fun t => by
        rw [hm_val, combo_left]
        exact hseg (halfLeftSub t)
      have hseg_mb : segMem Ω m.1 b.1 := fun t => by
        rw [hm_val, combo_right]
        exact hseg (halfRightSub t)
      have havoid_am : ∀ t : I, (1 - (t : ℝ)) • a.1 + (t : ℝ) • m.1 ≠ z₀ := fun t => by
        rw [hm_val, combo_left]
        exact havoid (halfLeftSub t)
      have havoid_mb : ∀ t : I, (1 - (t : ℝ)) • m.1 + (t : ℝ) • b.1 ≠ z₀ := fun t => by
        rw [hm_val, combo_right]
        exact havoid (halfRightSub t)
      have hsub_am : ∀ t : I, (1 - (t : ℝ)) • a.1 + (t : ℝ) • m.1 ∈ S_pq := fun t => by
        rw [hm_val, combo_left]
        exact hsub (halfLeftSub t)
      have hsub_mb : ∀ t : I, (1 - (t : ℝ)) • m.1 + (t : ℝ) • b.1 ∈ S_pq := fun t => by
        rw [hm_val, combo_right]
        exact hsub (halfRightSub t)
      have hsmall_am : ‖m.1 - a.1‖ < (2 : ℝ) ^ k * δ := by
        rw [hm_val, mid_sub_left, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        rw [pow_succ'] at hsmall
        linarith
      have hsmall_mb : ‖b.1 - m.1‖ < (2 : ℝ) ^ k * δ := by
        rw [hm_val, right_sub_mid, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        rw [pow_succ'] at hsmall
        linarith
      have ih₁ := seg_bisect_factor hc hz₀ hcover k a m hseg_am havoid_am hsub_am ha hm_ne hsmall_am
      have ih₂ := seg_bisect_factor hc hz₀ hcover k m b hseg_mb havoid_mb hsub_mb hm_ne hb hsmall_mb
      have hpath_am : segPath a m hseg_am = pathFirstHalf (segPath a b hseg) := by
        apply Path.ext; funext t; apply Subtype.ext
        exact combo_left (t : ℝ) a.1 b.1
      have hpath_mb : segPath m b hseg_mb = pathSecondHalf (segPath a b hseg) := by
        apply Path.ext; funext t; apply Subtype.ext
        exact combo_right (t : ℝ) a.1 b.1
      have htrans : (segPath a m hseg_am).trans (segPath m b hseg_mb) = segPath a b hseg := by
        rw [hpath_am, hpath_mb, pathFirstHalf_trans_pathSecondHalf]
      rw [← htrans, Path.Homotopic.Quotient.mk_trans, ih₁, ih₂,
        Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc (chosenRadialClass hc hz₀ m hm_ne),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- `[lem:R-radial-nullhomotopy]` Given `z₀ ∈ Ω` in a `ℂ`-convex domain `Ω`, every point
`p ∈ Ω \ {z₀}` carries a radial path class `r(p)` from `z₀` to `p` such that every affine
segment `[p, q] ⊆ Ω \ {z₀}` factors in `Path.Homotopic.Quotient` as `r(p)⁻¹ · r(q)`. -/
lemma lem_18_13_4 {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω) {z₀ : Cn n} (hz₀ : z₀ ∈ Ω) :
    ∃ r : ∀ p : Ω, p.1 ≠ z₀ → Path.Homotopic.Quotient (⟨z₀, hz₀⟩ : Ω) p,
      ∀ (p q : Ω) (hseg : segMem Ω p.1 q.1)
        (_havoid : ∀ t : unitInterval, (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1 ≠ z₀)
        (hp : p.1 ≠ z₀) (hq : q.1 ≠ z₀),
        Path.Homotopic.Quotient.mk (segPath p q hseg) =
          (r p hp).symm.trans (r q hq) := by
  refine ⟨chosenRadialClass hc hz₀, fun p q hseg havoid hp hq => ?_⟩
  let seg : I → Cn n := fun t => (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1
  have hseg_cont : Continuous seg :=
    ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)
  have hex_tube : ∀ t : I, ∃ (ε : ℝ) (α : Path (0 : ℂ) (1 : ℂ)),
      0 < ε ∧ ∀ y : Cn n, ‖y - seg t‖ < ε → ∀ u : I, z₀ + (α u) • (y - z₀) ∈ Ω :=
    fun t => local_radial_tube hc hz₀ (seg t) (hseg t) (havoid t)
  choose ε α hε_pos hα_tube using hex_tube
  let W : I → Set I := fun t => {s : I | ‖seg s - seg t‖ < ε t / 2}
  have hW_open : ∀ t : I, IsOpen (W t) := fun t =>
    isOpen_lt ((hseg_cont.sub continuous_const).norm) continuous_const
  have hW_cover : (Set.univ : Set I) ⊆ ⋃ t : I, W t := fun s _ =>
    Set.mem_iUnion.mpr ⟨s, by simp [W, half_pos (hε_pos s)]⟩
  obtain ⟨F, hF_cover⟩ := isCompact_univ.elim_finite_subcover W hW_open hW_cover
  have hF_ne : F.Nonempty := by
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hF_cover (Set.mem_univ (0 : I)))
    obtain ⟨htF, _⟩ := Set.mem_iUnion.mp ht
    exact ⟨t, htF⟩
  let δ : ℝ := F.inf' hF_ne (fun t => ε t / 2)
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hF_ne).mpr fun t _ => half_pos (hε_pos t)
  let S_pq : Set (Cn n) := {x : Cn n | ∃ s : I, x = seg s}
  have hcover : ∀ x ∈ S_pq, ∃ β : Path (0 : ℂ) (1 : ℂ),
      ∀ y : Cn n, ‖y - x‖ < δ → ∀ u : I, z₀ + (β u) • (y - z₀) ∈ Ω := by
    rintro x ⟨s, rfl⟩
    obtain ⟨t, ht⟩ := Set.mem_iUnion.mp (hF_cover (Set.mem_univ s))
    obtain ⟨htF, hst⟩ := Set.mem_iUnion.mp ht
    have hδ_le : δ ≤ ε t / 2 := Finset.inf'_le (fun t => ε t / 2) htF
    refine ⟨α t, fun y hy u => hα_tube t y ?_ u⟩
    have htri : ‖y - seg t‖ ≤ ‖y - seg s‖ + ‖seg s - seg t‖ := by
      have heq : y - seg t = (y - seg s) + (seg s - seg t) := by abel
      rw [heq]
      exact norm_add_le _ _
    have hst' : ‖seg s - seg t‖ < ε t / 2 := hst
    linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (‖q.1 - p.1‖ / δ)
  have hk_pow : ∀ m : ℕ, (m : ℝ) ≤ (2 : ℝ) ^ m := by
    intro m
    induction m with
    | zero => norm_num
    | succ m ih =>
      push_cast
      rw [pow_succ]
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
      linarith
  have hsmall : ‖q.1 - p.1‖ < (2 : ℝ) ^ k * δ :=
    calc ‖q.1 - p.1‖ < (k : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hk
      _ ≤ (2 : ℝ) ^ k * δ := mul_le_mul_of_nonneg_right (hk_pow k) hδ_pos.le
  exact seg_bisect_factor hc hz₀ hcover k p q hseg havoid (fun t => ⟨t, rfl⟩) hp hq hsmall

end CConvexGromov.Paper
