import CConvexGromov.Foundations.CConvex
import CConvexGromov.Paper.S18.Lem_18_19_1
import CConvexGromov.Paper.S18.Lem_18_19_2

namespace CConvexGromov.Paper

open CConvexGromov
open CConvexGromov.Standard.ApsSupports

private lemma finset_to_fin {α : Type*} (s : Finset α) :
    ∃ (M : ℕ) (g : Fin M → α), ∀ x ∈ s, ∃ k : Fin M, g k = x := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨0, Fin.elim0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨M, g, hg⟩ := ih
    refine ⟨M + 1, Fin.cons a g, fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact ⟨0, rfl⟩
    · obtain ⟨k, rfl⟩ := hg x hxs
      exact ⟨k.succ, rfl⟩

private lemma exists_pos_forall_lt_finset {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ s, 0 < f x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ s, δ < f x := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨1, one_pos, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    have ha_pos : 0 < f a := hf a (Finset.mem_insert_self a s)
    refine ⟨min δ₀ (f a / 2), lt_min hδ₀_pos (half_pos ha_pos), fun x hx => ?_⟩
    rcases Finset.mem_insert.mp hx with rfl | hxs
    · exact lt_of_le_of_lt (min_le_right _ _) (half_lt_self ha_pos)
    · exact lt_of_le_of_lt (min_le_left _ _) (hδ₀ x hxs)

private def mCoord (z : ℂ) : ℝ :=
  max |z.re| |z.im|

private lemma continuous_mCoord : Continuous mCoord :=
  (continuous_abs.comp Complex.continuous_re).max (continuous_abs.comp Complex.continuous_im)

private lemma mCoord_le_norm (z : ℂ) : mCoord z ≤ ‖z‖ :=
  max_le (Complex.abs_re_le_norm z) (Complex.abs_im_le_norm z)

private lemma mCoord_sub_dist_le (z w : ℂ) : mCoord z - dist w z ≤ mCoord w := by
  have hre : |z.re| ≤ |w.re| + dist w z := by
    have h1 : |z.re| - |w.re| ≤ |z.re - w.re| := abs_sub_abs_le_abs_sub z.re w.re
    have h2 : |z.re - w.re| = |(w - z).re| := by
      rw [Complex.sub_re, ← abs_neg, neg_sub]
    have h3 : |(w - z).re| ≤ dist w z := by
      rw [dist_eq_norm]
      exact Complex.abs_re_le_norm (w - z)
    linarith
  have him : |z.im| ≤ |w.im| + dist w z := by
    have h1 : |z.im| - |w.im| ≤ |z.im - w.im| := abs_sub_abs_le_abs_sub z.im w.im
    have h2 : |z.im - w.im| = |(w - z).im| := by
      rw [Complex.sub_im, ← abs_neg, neg_sub]
    have h3 : |(w - z).im| ≤ dist w z := by
      rw [dist_eq_norm]
      exact Complex.abs_im_le_norm (w - z)
    linarith
  have hw_re : |w.re| ≤ mCoord w := le_max_left _ _
  have hw_im : |w.im| ≤ mCoord w := le_max_right _ _
  have hm : mCoord z ≤ mCoord w + dist w z := max_le (by linarith) (by linarith)
  linarith

private lemma isCompact_mCoord_le (A : ℝ) : IsCompact {z : ℂ | mCoord z ≤ A} := by
  let φ : ℝ × ℝ → ℂ := fun p => (p.1 : ℂ) + (p.2 : ℂ) * Complex.I
  have hφ_cont : Continuous φ := by fun_prop
  have heq : {z : ℂ | mCoord z ≤ A} = φ '' (Set.Icc (-A) A ×ˢ Set.Icc (-A) A) := by
    ext z
    change mCoord z ≤ A ↔ z ∈ φ '' (Set.Icc (-A) A ×ˢ Set.Icc (-A) A)
    simp only [mCoord, max_le_iff, abs_le, Set.mem_image,
      Set.mem_prod, Set.mem_Icc, Prod.exists, φ]
    constructor
    · intro ⟨hre, him⟩
      refine ⟨z.re, z.im, ⟨hre, him⟩, ?_⟩
      apply Complex.ext <;> simp
    · rintro ⟨x, y, ⟨hx, hy⟩, rfl⟩
      simp [hx, hy]
  rw [heq]
  exact (isCompact_Icc.prod isCompact_Icc).image hφ_cont

private lemma path_trans_mem {a b c : CStar} {U : Set ℂ}
    (p₁ : Path a b) (p₂ : Path b c)
    (hp₁ : ∀ t, (p₁ t).1 ∈ U) (hp₂ : ∀ t, (p₂ t).1 ∈ U) :
    ∀ t, ((p₁.trans p₂) t).1 ∈ U := by
  intro t
  have hmem : (p₁.trans p₂) t ∈ Set.range (p₁.trans p₂) := ⟨t, rfl⟩
  rw [Path.trans_range] at hmem
  rcases hmem with ⟨s, hs⟩ | ⟨s, hs⟩
  · rw [← hs]; exact hp₁ s
  · rw [← hs]; exact hp₂ s

private lemma path_persist {D' : Set (Cn 2)} (hD' : IsOpen D')
    {vVec : ℂ → Cn 2} (hvVec : Continuous vVec)
    {a b : CStar} (γ : Path a b) (y : ℂ)
    (hγ : ∀ t : unitInterval, (γ t).1 • vVec y ∈ D') :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ w : ℂ, dist w y < ρ → ∀ t : unitInterval, (γ t).1 • vVec w ∈ D' := by
  let F : unitInterval × ℂ → Cn 2 := fun p => (γ p.1).1 • vVec p.2
  have hF_cont : Continuous F :=
    (continuous_subtype_val.comp (γ.continuous.comp continuous_fst)).smul
      (hvVec.comp continuous_snd)
  have hF_open : IsOpen (F ⁻¹' D') := hD'.preimage hF_cont
  have hex : ∀ t : unitInterval, ∃ ε : ℝ, 0 < ε ∧
      ∀ (s : unitInterval) (w : ℂ), dist s t < ε → dist w y < ε → (s, w) ∈ F ⁻¹' D' := by
    intro t
    obtain ⟨ε, hε_pos, hball⟩ := Metric.isOpen_iff.mp hF_open (t, y) (hγ t)
    refine ⟨ε, hε_pos, fun s w hs hw => hball ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq]
    exact max_lt hs hw
  choose ε hε_pos hε_mem using hex
  obtain ⟨fin, hfin⟩ := isCompact_univ.elim_finite_subcover
    (fun t : unitInterval => Metric.ball t (ε t))
    (fun _ => Metric.isOpen_ball)
    (fun t _ => Set.mem_iUnion.mpr ⟨t, Metric.mem_ball_self (hε_pos t)⟩)
  obtain ⟨ρ, hρ_pos, hρ_lt⟩ :=
    exists_pos_forall_lt_finset fin (fun t => ε t) (fun t _ => hε_pos t)
  refine ⟨ρ, hρ_pos, fun w hw t => ?_⟩
  have ht_cov : t ∈ ⋃ t₀ ∈ fin, Metric.ball t₀ (ε t₀) := hfin (Set.mem_univ t)
  rcases Set.mem_iUnion₂.mp ht_cov with ⟨t₀, ht₀_fin, ht_ball⟩
  exact hε_mem t₀ t w (Metric.mem_ball.mp ht_ball) (lt_trans hw (hρ_lt t₀ ht₀_fin))

private lemma seg_dist_left (z₁ z₂ : ℂ) (t : unitInterval) :
    dist ((1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂) z₁ ≤ dist z₂ z₁ := by
  have hsub : (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂ - z₁ = (t : ℝ) • (z₂ - z₁) := by
    have hz₁ : z₁ = (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₁ := by
      rw [← add_smul, sub_add_cancel, one_smul]
    calc (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂ - z₁
        = (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂ - ((1 - (t : ℝ)) • z₁ + (t : ℝ) • z₁) :=
          congr_arg (((1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂) - ·) hz₁
      _ = (t : ℝ) • (z₂ - z₁) := by rw [smul_sub]; abel
  rw [dist_eq_norm, dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg t.2.1]
  exact mul_le_of_le_one_left (norm_nonneg _) t.2.2

private lemma gridVertex_re (R : ℝ) (N i j : ℕ) :
    (gridVertex R N i j).re = -R + 2 * R * (i : ℝ) / (N : ℝ) := by
  simp [gridVertex]

private lemma gridVertex_im (R : ℝ) (N i j : ℕ) :
    (gridVertex R N i j).im = -R + 2 * R * (j : ℝ) / (N : ℝ) := by
  simp [gridVertex]

private lemma gridVertex_mCoord_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N) :
    mCoord (gridVertex R N i j) ≤ R := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hiN : (i : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hi
  have hjN : (j : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hj
  have hre_lo : 0 ≤ 2 * R * (i : ℝ) / (N : ℝ) := by positivity
  have hre_hi : 2 * R * (i : ℝ) / (N : ℝ) ≤ 2 * R := by
    calc 2 * R * (i : ℝ) / (N : ℝ)
        ≤ 2 * R * (N : ℝ) / (N : ℝ) := by gcongr
      _ = 2 * R := mul_div_cancel_right₀ (2 * R) hN_pos.ne'
  have him_lo : 0 ≤ 2 * R * (j : ℝ) / (N : ℝ) := by positivity
  have him_hi : 2 * R * (j : ℝ) / (N : ℝ) ≤ 2 * R := by
    calc 2 * R * (j : ℝ) / (N : ℝ)
        ≤ 2 * R * (N : ℝ) / (N : ℝ) := by gcongr
      _ = 2 * R := mul_div_cancel_right₀ (2 * R) hN_pos.ne'
  refine max_le ?_ ?_
  · rw [gridVertex_re, abs_le]; constructor <;> linarith
  · rw [gridVertex_im, abs_le]; constructor <;> linarith

private lemma gridVertex_bdry_mCoord {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    {i j : ℕ} (hi : i ≤ N) (hj : j ≤ N)
    (hbd : i = 0 ∨ i = N ∨ j = 0 ∨ j = N) :
    mCoord (gridVertex R N i j) = R := by
  have hN_ne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  apply le_antisymm (gridVertex_mCoord_le hR hN hi hj)
  rcases hbd with h_i0 | h_iN | h_j0 | h_jN
  · rw [h_i0]
    calc R = |(-R : ℝ)| := by rw [abs_neg, abs_of_pos hR]
      _ = |(gridVertex R N 0 j).re| := by simp [gridVertex_re]
      _ ≤ mCoord (gridVertex R N 0 j) := le_max_left _ _
  · rw [h_iN]
    have hreN : (gridVertex R N N j).re = R := by
      rw [gridVertex_re, mul_div_cancel_right₀ (2 * R) hN_ne]; ring
    calc R = |R| := (abs_of_pos hR).symm
      _ = |(gridVertex R N N j).re| := by rw [hreN]
      _ ≤ mCoord (gridVertex R N N j) := le_max_left _ _
  · rw [h_j0]
    calc R = |(-R : ℝ)| := by rw [abs_neg, abs_of_pos hR]
      _ = |(gridVertex R N i 0).im| := by simp [gridVertex_im]
      _ ≤ mCoord (gridVertex R N i 0) := le_max_right _ _
  · rw [h_jN]
    have himN : (gridVertex R N i N).im = R := by
      rw [gridVertex_im, mul_div_cancel_right₀ (2 * R) hN_ne]; ring
    calc R = |R| := (abs_of_pos hR).symm
      _ = |(gridVertex R N i N).im| := by rw [himN]
      _ ≤ mCoord (gridVertex R N i N) := le_max_right _ _

private lemma gridVertex_dist_le {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    (i₁ j₁ i₂ j₂ : ℕ)
    (hi : |(i₁ : ℝ) - (i₂ : ℝ)| ≤ 1) (hj : |(j₁ : ℝ) - (j₂ : ℝ)| ≤ 1) :
    dist (gridVertex R N i₁ j₁) (gridVertex R N i₂ j₂) ≤ 4 * R / (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  let dx : ℝ := 2 * R * ((i₁ : ℝ) - (i₂ : ℝ)) / (N : ℝ)
  let dy : ℝ := 2 * R * ((j₁ : ℝ) - (j₂ : ℝ)) / (N : ℝ)
  have hdiff : gridVertex R N i₁ j₁ - gridVertex R N i₂ j₂ =
      (dx : ℂ) + (dy : ℂ) * Complex.I := by
    apply Complex.ext <;> simp [gridVertex, dx, dy] <;> ring
  rw [dist_eq_norm, hdiff]
  have hnorm : ‖(dx : ℂ) + (dy : ℂ) * Complex.I‖ ≤ |dx| + |dy| := by
    calc ‖(dx : ℂ) + (dy : ℂ) * Complex.I‖
        ≤ ‖(dx : ℂ)‖ + ‖(dy : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = |dx| + |dy| := by simp [Complex.norm_real]
  have hdx : |dx| ≤ 2 * R / (N : ℝ) := by
    dsimp [dx]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * R), abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hi) hN_pos.le
  have hdy : |dy| ≤ 2 * R / (N : ℝ) := by
    dsimp [dy]
    rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < 2 * R), abs_of_pos hN_pos]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (by positivity) hj) hN_pos.le
  have hsum : 2 * R / (N : ℝ) + 2 * R / (N : ℝ) = 4 * R / (N : ℝ) := by ring
  linarith

private noncomputable def secCStar {M : ℕ} (c_pt : Fin M → CStar) :
    Option (Fin M) → ℂ → CStar
  | none, z =>
      open Classical in
      if hz : z ≠ 0 then ⟨z⁻¹, inv_ne_zero hz⟩ else ⟨1, one_ne_zero⟩
  | some k, _ => c_pt k

private noncomputable def idxOf {M : ℕ} (R : ℝ) (z_pt : Fin M → ℂ) (r_pt : Fin M → ℝ)
    (z : ℂ) : Option (Fin M) :=
  open Classical in
  if 7 * R / 8 < mCoord z then none
  else if h : ∃ k : Fin M, dist z (z_pt k) < r_pt k then some (Classical.choose h)
  else none

private def ValidDom {M : ℕ} (R : ℝ) (z_pt : Fin M → ℂ) (r_pt : Fin M → ℝ) :
    Option (Fin M) → Set ℂ
  | none => {z : ℂ | mCoord z ≤ R ∧ 3 * R / 4 ≤ mCoord z}
  | some k => {z : ℂ | mCoord z ≤ R ∧ dist z (z_pt k) ≤ 2 * r_pt k}

private lemma secCStar_none_eq {M : ℕ} (c_pt : Fin M → CStar) {R : ℝ} (hR : 0 < R)
    {z : ℂ} (hz : 3 * R / 4 ≤ mCoord z) :
    z⁻¹ = (secCStar c_pt none z).1 := by
  have hz_ne : z ≠ 0 := by
    have hpos : 0 < ‖z‖ := lt_of_lt_of_le (by positivity) (le_trans hz (mCoord_le_norm z))
    exact norm_pos_iff.mp hpos
  simp [secCStar, hz_ne]

private lemma exists_core_cover {D' : Set (Cn 2)} (hD' : IsOpen D') (h0D' : (0 : Cn 2) ∉ D')
    {vVec : ℂ → Cn 2} (hvVec : Continuous vVec) (R : ℝ)
    (hS_ne : ∀ z : ℂ, {ξ : ℂ | ξ • vVec z ∈ D'}.Nonempty) :
    ∃ (M : ℕ) (z_pt : Fin M → ℂ) (r_pt : Fin M → ℝ) (c_pt : Fin M → CStar),
      (∀ k, 0 < r_pt k) ∧
      (∀ k w, dist w (z_pt k) < 3 * r_pt k → (c_pt k).1 • vVec w ∈ D') ∧
      (∀ z, mCoord z ≤ 7 * R / 8 → ∃ k, dist z (z_pt k) < r_pt k) := by
  let K_core : Set ℂ := {z : ℂ | mCoord z ≤ 7 * R / 8}
  have hK_core_compact : IsCompact K_core := isCompact_mCoord_le (7 * R / 8)
  have hex_pt : ∀ p : K_core, ∃ (c : CStar) (r : ℝ),
      0 < r ∧ ∀ w : ℂ, dist w p.1 < 3 * r → c.1 • vVec w ∈ D' := by
    intro p
    obtain ⟨ξ, hξ⟩ := hS_ne p.1
    have hξ_ne : ξ ≠ 0 := by
      rintro rfl
      change (0 : ℂ) • vVec p.1 ∈ D' at hξ
      rw [zero_smul] at hξ
      exact h0D' hξ
    let c : CStar := ⟨ξ, hξ_ne⟩
    have hopen_c : IsOpen {w : ℂ | c.1 • vVec w ∈ D'} :=
      hD'.preimage (by fun_prop)
    obtain ⟨r', hr'_pos, hball⟩ := Metric.isOpen_iff.mp hopen_c p.1 hξ
    refine ⟨c, r' / 3, by positivity, fun w hw => hball ?_⟩
    rw [Metric.mem_ball]
    linarith
  choose c_p r_p hr_p_pos hc_p_mem using hex_pt
  obtain ⟨fin_core, hfin_core⟩ := hK_core_compact.elim_finite_subcover
    (fun p : K_core => Metric.ball p.1 (r_p p))
    (fun _ => Metric.isOpen_ball)
    (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_p_pos ⟨z, hz⟩)⟩)
  obtain ⟨M, g, hg⟩ := finset_to_fin fin_core
  refine ⟨M, fun k => (g k).1, fun k => r_p (g k), fun k => c_p (g k),
    fun k => hr_p_pos (g k), fun k w hw => hc_p_mem (g k) w hw, fun z hz => ?_⟩
  have hz_cov : z ∈ ⋃ p ∈ fin_core, Metric.ball p.1 (r_p p) := hfin_core hz
  rcases Set.mem_iUnion₂.mp hz_cov with ⟨p, hp_fin, hz_ball⟩
  obtain ⟨k, rfl⟩ := hg p hp_fin
  exact ⟨k, Metric.mem_ball.mp hz_ball⟩

private lemma exists_overlap_radii {D' : Set (Cn 2)} (hD' : IsOpen D') (h0D' : (0 : Cn 2) ∉ D')
    {vVec : ℂ → Cn 2} (hvVec : Continuous vVec)
    (hS_sc : ∀ z : ℂ, SimplyConnectedSpace {ξ : ℂ | ξ • vVec z ∈ D'})
    {R η₀ r_min : ℝ} (hR : 0 < R) (hη₀ : 0 < η₀) (hr_min : 0 < r_min)
    (hcollar_ne : ∀ z₁ z₂ : ℂ, 3 * R / 4 ≤ mCoord z₁ → dist z₂ z₁ ≤ η₀ →
      ∀ t : unitInterval, (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂ ≠ 0)
    (hcollar_mem : ∀ z₁ z₂ w : ℂ, 3 * R / 4 ≤ mCoord z₁ → dist z₂ z₁ ≤ η₀ → dist w z₁ ≤ η₀ →
      ∀ t : unitInterval, (((1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂)⁻¹) • vVec w ∈ D')
    {M : ℕ} (z_pt : Fin M → ℂ) (r_pt : Fin M → ℝ) (c_pt : Fin M → CStar)
    (hr_pos : ∀ k, 0 < r_pt k) (hr_min_lt : ∀ k, r_min < r_pt k)
    (hc_mem : ∀ k w, dist w (z_pt k) < 3 * r_pt k → (c_pt k).1 • vVec w ∈ D') :
    ∃ δ_pair : Option (Fin M) × Option (Fin M) → ℝ,
      (∀ p, 0 < δ_pair p) ∧
      ∀ (p : Option (Fin M) × Option (Fin M)) (a : ℂ),
        a ∈ ValidDom R z_pt r_pt p.1 →
        ∀ b ∈ ValidDom R z_pt r_pt p.2,
          a ∈ ValidDom R z_pt r_pt p.2 → dist b a < δ_pair p →
          ∃ γ : Path (secCStar c_pt p.1 a) (secCStar c_pt p.2 b),
            ∀ w : ℂ, dist w a < δ_pair p →
              ∀ t : unitInterval, (γ t).1 • vVec w ∈ D' := by
  let S : ℂ → Set ℂ := fun z => {ξ : ℂ | ξ • vVec z ∈ D'}
  have h0S : ∀ z : ℂ, (0 : ℂ) ∉ S z := by
    intro z hz
    change (0 : ℂ) • vVec z ∈ D' at hz
    rw [zero_smul] at hz
    exact h0D' hz
  have hValid_closed : ∀ α : Option (Fin M), IsClosed (ValidDom R z_pt r_pt α) := by
    intro α
    cases α with
    | none =>
      exact (isClosed_le continuous_mCoord continuous_const).inter
        (isClosed_le continuous_const continuous_mCoord)
    | some k =>
      exact (isClosed_le continuous_mCoord continuous_const).inter
        (isClosed_le (continuous_id.dist continuous_const) continuous_const)
  have hValid_sub : ∀ α : Option (Fin M),
      ValidDom R z_pt r_pt α ⊆ {z : ℂ | mCoord z ≤ R} := by
    intro α z hz
    cases α <;> exact hz.1
  have hValid_mem : ∀ (α : Option (Fin M)) (y : ℂ),
      y ∈ ValidDom R z_pt r_pt α → (secCStar c_pt α y).1 ∈ S y := by
    intro α y hy
    cases α with
    | none =>
      rw [← secCStar_none_eq c_pt hR hy.2]
      have hmem := hcollar_mem y y y hy.2 (by simp [hη₀.le]) (by simp [hη₀.le]) 0
      simpa [S] using hmem
    | some k =>
      exact hc_mem k y (by linarith [hy.2, hr_pos k])
  have hex_one : ∀ p : Option (Fin M) × Option (Fin M), ∃ δ : ℝ, 0 < δ ∧
      ∀ a ∈ ValidDom R z_pt r_pt p.1, ∀ b ∈ ValidDom R z_pt r_pt p.2,
        a ∈ ValidDom R z_pt r_pt p.2 → dist b a < δ →
        ∃ γ : Path (secCStar c_pt p.1 a) (secCStar c_pt p.2 b),
          ∀ w : ℂ, dist w a < δ → ∀ t : unitInterval, (γ t).1 ∈ S w := by
    rintro ⟨α, β⟩
    let O : Set ℂ := ValidDom R z_pt r_pt α ∩ ValidDom R z_pt r_pt β
    have hO_compact : IsCompact O :=
      (isCompact_mCoord_le R).of_isClosed_subset
        ((hValid_closed α).inter (hValid_closed β))
        (fun z hz => hValid_sub α hz.1)
    have hex_y : ∀ y : O, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ a ∈ ValidDom R z_pt r_pt α, ∀ b ∈ ValidDom R z_pt r_pt β,
          dist a y.1 < ρ → dist b y.1 < ρ →
          ∃ γ : Path (secCStar c_pt α a) (secCStar c_pt β b),
            ∀ w : ℂ, dist w y.1 < ρ → ∀ t : unitInterval, (γ t).1 ∈ S w := by
      intro y
      have hyα : (secCStar c_pt α y.1).1 ∈ S y.1 := hValid_mem α y.1 y.2.1
      have hyβ : (secCStar c_pt β y.1).1 ∈ S y.1 := hValid_mem β y.1 y.2.2
      have hpc : IsPathConnected (S y.1) := IsSimplyConnected.isPathConnected (hS_sc y.1)
      obtain ⟨γ₀, hγ₀⟩ := hpc.joinedIn _ hyα _ hyβ
      let γ_mid : Path (secCStar c_pt α y.1) (secCStar c_pt β y.1) :=
        { toFun := fun t => ⟨γ₀ t, fun h0t => h0S y.1 (h0t ▸ hγ₀ t)⟩
          continuous_toFun := Continuous.subtype_mk γ₀.continuous _
          source' := Subtype.ext γ₀.source
          target' := Subtype.ext γ₀.target }
      obtain ⟨ρ_mid, hρ_mid_pos, hρ_mid_mem⟩ :=
        path_persist hD' hvVec γ_mid y.1 (fun t => hγ₀ t)
      let ρ : ℝ := min ρ_mid (min (η₀ / 2) r_min)
      have hρ_pos : 0 < ρ := lt_min hρ_mid_pos (lt_min (half_pos hη₀) hr_min)
      have hρ_le_mid : ρ ≤ ρ_mid := min_le_left _ _
      have hρ_le_η2 : ρ ≤ η₀ / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
      have hρ_le_rmin : ρ ≤ r_min := le_trans (min_le_right _ _) (min_le_right _ _)
      refine ⟨ρ, hρ_pos, fun a ha b hb hay hby => ?_⟩
      have hex_L : ∃ γ_L : Path (secCStar c_pt α a) (secCStar c_pt α y.1),
          ∀ w : ℂ, dist w y.1 < ρ → ∀ t : unitInterval, (γ_L t).1 ∈ S w := by
        cases α with
        | none =>
          have hya_η : dist y.1 a ≤ η₀ := by rw [dist_comm]; linarith
          refine ⟨invSegPath (hcollar_ne a y.1 ha.2 hya_η)
            (secCStar_none_eq c_pt hR ha.2) (secCStar_none_eq c_pt hR y.2.1.2),
            fun w hwy t => ?_⟩
          have hwa_η : dist w a ≤ η₀ := by
            have htri : dist w a ≤ dist w y.1 + dist y.1 a := dist_triangle w y.1 a
            rw [dist_comm y.1 a] at htri
            linarith
          exact hcollar_mem a y.1 w ha.2 hya_η hwa_η t
        | some k =>
          refine ⟨Path.refl (c_pt k), fun w hwy _ => ?_⟩
          apply hc_mem k w
          have hr_lt : r_min < r_pt k := hr_min_lt k
          have htri : dist w (z_pt k) ≤ dist w y.1 + dist y.1 (z_pt k) :=
            dist_triangle w y.1 (z_pt k)
          linarith [y.2.1.2]
      have hex_R : ∃ γ_R : Path (secCStar c_pt β y.1) (secCStar c_pt β b),
          ∀ w : ℂ, dist w y.1 < ρ → ∀ t : unitInterval, (γ_R t).1 ∈ S w := by
        cases β with
        | none =>
          have hby_η : dist b y.1 ≤ η₀ := by linarith
          refine ⟨invSegPath (hcollar_ne y.1 b y.2.2.2 hby_η)
            (secCStar_none_eq c_pt hR y.2.2.2) (secCStar_none_eq c_pt hR hb.2),
            fun w hwy t => ?_⟩
          have hwy_η : dist w y.1 ≤ η₀ := by linarith
          exact hcollar_mem y.1 b w y.2.2.2 hby_η hwy_η t
        | some k =>
          refine ⟨Path.refl (c_pt k), fun w hwy _ => ?_⟩
          apply hc_mem k w
          have hr_lt : r_min < r_pt k := hr_min_lt k
          have htri : dist w (z_pt k) ≤ dist w y.1 + dist y.1 (z_pt k) :=
            dist_triangle w y.1 (z_pt k)
          linarith [y.2.2.2]
      obtain ⟨γ_L, hγ_L⟩ := hex_L
      obtain ⟨γ_R, hγ_R⟩ := hex_R
      refine ⟨(γ_L.trans γ_mid).trans γ_R, fun w hwy => ?_⟩
      apply path_trans_mem _ _ _ (hγ_R w hwy)
      exact path_trans_mem _ _ (hγ_L w hwy) (hρ_mid_mem w (lt_of_lt_of_le hwy hρ_le_mid))
    choose ρ_y hρ_y_pos hρ_y_spec using hex_y
    obtain ⟨fin_O, hfin_O⟩ := hO_compact.elim_finite_subcover
      (fun y : O => Metric.ball y.1 (ρ_y y / 2))
      (fun _ => Metric.isOpen_ball)
      (fun z hz => Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (half_pos (hρ_y_pos ⟨z, hz⟩))⟩)
    obtain ⟨δ, hδ_pos, hδ_lt⟩ :=
      exists_pos_forall_lt_finset fin_O (fun y => ρ_y y / 2) (fun y _ => half_pos (hρ_y_pos y))
    refine ⟨δ, hδ_pos, fun a haα b hbβ haβ hba => ?_⟩
    have haO : a ∈ O := ⟨haα, haβ⟩
    have ha_cov : a ∈ ⋃ y ∈ fin_O, Metric.ball y.1 (ρ_y y / 2) := hfin_O haO
    rcases Set.mem_iUnion₂.mp ha_cov with ⟨y₀, hy₀_fin, hay₀_ball⟩
    have hay₀ : dist a y₀.1 < ρ_y y₀ / 2 := Metric.mem_ball.mp hay₀_ball
    have hδ_y₀ : δ < ρ_y y₀ / 2 := hδ_lt y₀ hy₀_fin
    have hby₀ : dist b y₀.1 < ρ_y y₀ := by
      have htri : dist b y₀.1 ≤ dist b a + dist a y₀.1 := dist_triangle b a y₀.1
      linarith
    obtain ⟨γ, hγ⟩ := hρ_y_spec y₀ a haα b hbβ (by linarith) hby₀
    refine ⟨γ, fun w hwa => hγ w ?_⟩
    have htri : dist w y₀.1 ≤ dist w a + dist a y₀.1 := dist_triangle w a y₀.1
    linarith
  choose δ_pair hδ_pos hδ_spec using hex_one
  exact ⟨δ_pair, hδ_pos, hδ_spec⟩

/-- `[lem:R-disjoint-line-c2]` Every `ℂ`-convex domain `D ⊂ ℂ²` avoiding the origin misses
some complex line `ℂ • v` (`v ≠ 0`) through the origin. -/
lemma lem_18_19_3 {D : Set (Cn 2)} (hc : IsCConvex D) (h0 : (0 : Cn 2) ∉ D) :
    ∃ v : Cn 2, v ≠ 0 ∧ ∀ ζ : ℂ, ζ • v ∉ D := by
  classical
  by_contra! hall
  -- Step 1: Rescale D to D' so that e₁ ∈ D'
  let e₀ : Cn 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  let e₁ : Cn 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℂ)
  have he₁_ne : e₁ ≠ 0 := by
    intro h
    have h1 : e₁ 1 = 0 := by rw [h]; rfl
    simp [e₁] at h1
  obtain ⟨ζ₁, hζ₁D⟩ := hall e₁ he₁_ne
  have hζ₁_ne : ζ₁ ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hζ₁D
    exact h0 hζ₁D
  let D' : Set (Cn 2) := (fun x : Cn 2 => ζ₁ • x) ⁻¹' D
  have hD'_open : IsOpen D' := hc.1.1.preimage (by fun_prop)
  have h0D' : (0 : Cn 2) ∉ D' := by simp [D', h0]
  have he₁D' : e₁ ∈ D' := hζ₁D
  let vVec : ℂ → Cn 2 := fun z => e₀ + z • e₁
  have hvVec_cont : Continuous vVec := by fun_prop
  have hvVec_ne : ∀ z : ℂ, vVec z ≠ 0 := by
    intro z h
    have h0c : (vVec z) 0 = 0 := by rw [h]; rfl
    have h01 : (0 : Fin 2) ≠ 1 := by decide
    simp [vVec, e₀, e₁, h01] at h0c
  let S : ℂ → Set ℂ := fun z => {ξ : ℂ | ξ • vVec z ∈ D'}
  have hS_open : ∀ z : ℂ, IsOpen (S z) := fun z => hD'_open.preimage (by fun_prop)
  have h0S : ∀ z : ℂ, (0 : ℂ) ∉ S z := fun z => by simp [S, h0D']
  have hS_ne : ∀ z : ℂ, (S z).Nonempty := by
    intro z
    obtain ⟨ζ, hζ⟩ := hall (vVec z) (hvVec_ne z)
    refine ⟨ζ₁⁻¹ * ζ, ?_⟩
    change ζ₁ • ((ζ₁⁻¹ * ζ) • vVec z) ∈ D
    rw [smul_smul, ← mul_assoc, mul_inv_cancel₀ hζ₁_ne, one_mul]
    exact hζ
  have hS_sc : ∀ z : ℂ, SimplyConnectedSpace (S z) := by
    intro z
    let uζ₁ : ℂˣ := Units.mk0 ζ₁ hζ₁_ne
    have hpre : S z = (Homeomorph.smul uζ₁) ⁻¹' lineSlice D 0 (vVec z) := by
      ext ξ
      change ζ₁ • (ξ • vVec z) ∈ D ↔ (0 : Cn 2) + (uζ₁ • ξ) • vVec z ∈ D
      simp [uζ₁, Units.smul_def, smul_eq_mul, smul_smul]
    have hslice_ne : lineSlice D 0 (vVec z) ≠ ∅ := by
      obtain ⟨ξ, hξ⟩ := hS_ne z
      rw [hpre] at hξ
      exact Set.nonempty_iff_ne_empty.mp ⟨uζ₁ • ξ, hξ⟩
    have hslice_sc : IsSimplyConnected (lineSlice D 0 (vVec z)) :=
      ((hc.2 0 (vVec z) (hvVec_ne z)).resolve_left hslice_ne).2
    change IsSimplyConnected (S z)
    rw [hpre]
    exact (Homeomorph.smul uζ₁).isSimplyConnected_preimage.mpr hslice_sc
  -- Step 2: Explicit boundary radius R > 0 and collar persistence for z ↦ z⁻¹
  obtain ⟨r₀, hr₀_pos, hball_e₁⟩ := Metric.isOpen_iff.mp hD'_open e₁ he₁D'
  let M_e : ℝ := ‖e₀‖ + ‖e₁‖ + 1
  have hMe_pos : 0 < M_e := by positivity
  let R : ℝ := 8 * M_e / r₀ + 8
  have hR_gt8 : 8 < R := by
    have : 0 < 8 * M_e / r₀ := div_pos (by positivity) hr₀_pos
    linarith
  have hR_pos : 0 < R := by linarith
  have hinv_mem_S : ∀ u w : ℂ, R / 2 ≤ ‖u‖ → dist w u ≤ 1 → u ≠ 0 ∧ u⁻¹ ∈ S w := by
    intro u w hu hw
    have hu_pos : 0 < ‖u‖ := by linarith
    have hu_ne : u ≠ 0 := norm_pos_iff.mp hu_pos
    refine ⟨hu_ne, ?_⟩
    apply hball_e₁
    rw [Metric.mem_ball, dist_eq_norm]
    have halg : u⁻¹ • vVec w - e₁ = u⁻¹ • e₀ + (u⁻¹ * (w - u)) • e₁ := by
      dsimp [vVec]
      rw [smul_add, smul_smul, mul_sub, inv_mul_cancel₀ hu_ne, sub_smul, one_smul]
      abel
    rw [halg]
    have hwu : ‖w - u‖ ≤ 1 := by rwa [← dist_eq_norm]
    have he₀_le : ‖e₀‖ ≤ M_e := by dsimp [M_e]; linarith [norm_nonneg e₁]
    have he₁_le : ‖e₁‖ ≤ M_e := by dsimp [M_e]; linarith [norm_nonneg e₀]
    have hn1 : ‖u⁻¹ • e₀ + (u⁻¹ * (w - u)) • e₁‖ ≤ 2 * M_e / ‖u‖ := by
      calc ‖u⁻¹ • e₀ + (u⁻¹ * (w - u)) • e₁‖
          ≤ ‖u⁻¹ • e₀‖ + ‖(u⁻¹ * (w - u)) • e₁‖ := norm_add_le _ _
        _ = ‖u‖⁻¹ * ‖e₀‖ + (‖u‖⁻¹ * ‖w - u‖) * ‖e₁‖ := by
            rw [norm_smul, norm_smul, norm_mul, norm_inv]
        _ ≤ ‖u‖⁻¹ * M_e + (‖u‖⁻¹ * 1) * M_e := by gcongr
        _ = 2 * M_e / ‖u‖ := by ring
    have hn2 : 2 * M_e / ‖u‖ ≤ 4 * M_e / R := by
      have h4 : 4 * M_e / R = 2 * M_e / (R / 2) := by ring
      rw [h4]
      exact div_le_div_of_nonneg_left (by positivity) (by linarith) hu
    have hn3 : 4 * M_e / R < r₀ := by
      have hR_ge : 8 * M_e / r₀ < R := by dsimp [R]; linarith
      have h48 : 4 * M_e / R < 4 * M_e / (8 * M_e / r₀) :=
        div_lt_div_of_pos_left (by positivity) (div_pos (by positivity) hr₀_pos) hR_ge
      have hsimp : 4 * M_e / (8 * M_e / r₀) = r₀ / 2 := by
        field_simp [hMe_pos.ne', hr₀_pos.ne']
        ring
      linarith
    linarith
  let η₀ : ℝ := min (R / 8) (1 / 3)
  have hη₀_pos : 0 < η₀ := lt_min (by positivity) (by norm_num)
  have hη₀_le_R8 : η₀ ≤ R / 8 := min_le_left _ _
  have hη₀_le_third : η₀ ≤ 1 / 3 := min_le_right _ _
  have hcollar_seg_ne : ∀ (z₁ z₂ : ℂ), 3 * R / 4 ≤ mCoord z₁ → dist z₂ z₁ ≤ η₀ →
      ∀ t : unitInterval, (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂ ≠ 0 := by
    intro z₁ z₂ hz₁ hz₂ t
    set u := (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂
    have hdu : dist u z₁ ≤ η₀ := le_trans (seg_dist_left z₁ z₂ t) hz₂
    have hmu : R / 2 ≤ mCoord u := by
      have := mCoord_sub_dist_le z₁ u
      linarith
    exact (hinv_mem_S u z₁ (le_trans hmu (mCoord_le_norm u)) (by rw [dist_comm]; linarith)).1
  have hcollar_seg_mem : ∀ (z₁ z₂ w : ℂ), 3 * R / 4 ≤ mCoord z₁ →
      dist z₂ z₁ ≤ η₀ → dist w z₁ ≤ η₀ →
      ∀ t : unitInterval, (((1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂)⁻¹) ∈ S w := by
    intro z₁ z₂ w hz₁ hz₂ hw t
    set u := (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂
    have hdu : dist u z₁ ≤ η₀ := le_trans (seg_dist_left z₁ z₂ t) hz₂
    have hmu : R / 2 ≤ mCoord u := by
      have := mCoord_sub_dist_le z₁ u
      linarith
    have hdwu : dist w u ≤ 1 := by
      have htri : dist w u ≤ dist w z₁ + dist z₁ u := dist_triangle w z₁ u
      rw [dist_comm z₁ u] at htri
      linarith
    exact (hinv_mem_S u w (le_trans hmu (mCoord_le_norm u)) hdwu).2
  -- Step 3: Finite constant-section cover of K_core indexed by Fin M
  obtain ⟨M, z_pt, r_pt, c_pt, hr_pt_pos, hc_pt_mem, hcore_cov⟩ :=
    exists_core_cover hD'_open h0D' hvVec_cont R hS_ne
  obtain ⟨r_min, hr_min_pos, hr_min_lt⟩ :=
    exists_pos_forall_lt_finset (Finset.univ : Finset (Fin M)) r_pt (fun k _ => hr_pt_pos k)
  let δ_dom : ℝ := min (R / 8) r_min
  have hδ_dom_pos : 0 < δ_dom := lt_min (by positivity) hr_min_pos
  have hidxOf_bdry : ∀ z : ℂ, mCoord z = R → idxOf R z_pt r_pt z = none := by
    intro z hz
    have hlt : 7 * R / 8 < mCoord z := by rw [hz]; linarith
    simp [idxOf, hlt]
  have hnone_mCoord : ∀ z : ℂ, mCoord z ≤ R → idxOf R z_pt r_pt z = none →
      7 * R / 8 < mCoord z := by
    intro z _ hnone
    by_contra hnot
    have hle : mCoord z ≤ 7 * R / 8 := le_of_not_gt hnot
    have hex : ∃ k : Fin M, dist z (z_pt k) < r_pt k := hcore_cov z hle
    simp [idxOf, hnot, hex] at hnone
  have hmem_dom : ∀ (u z : ℂ), mCoord u ≤ R → mCoord z ≤ R → dist u z < δ_dom →
      u ∈ ValidDom R z_pt r_pt (idxOf R z_pt r_pt z) := by
    intro u z huK _ huz
    by_cases hlt : 7 * R / 8 < mCoord z
    · have hidx : idxOf R z_pt r_pt z = none := by simp [idxOf, hlt]
      rw [hidx]
      refine ⟨huK, ?_⟩
      have hsub := mCoord_sub_dist_le z u
      have huz_R8 : dist u z < R / 8 := lt_of_lt_of_le huz (min_le_left _ _)
      linarith
    · have hle : mCoord z ≤ 7 * R / 8 := le_of_not_gt hlt
      have hex : ∃ k : Fin M, dist z (z_pt k) < r_pt k := hcore_cov z hle
      have hidx : idxOf R z_pt r_pt z = some (Classical.choose hex) := by
        simp [idxOf, hlt, hex]
      rw [hidx]
      set k₀ := Classical.choose hex
      have hzk₀ : dist z (z_pt k₀) < r_pt k₀ := Classical.choose_spec hex
      have hr_lt : r_min < r_pt k₀ := hr_min_lt k₀ (Finset.mem_univ k₀)
      have huz_rmin : dist u z < r_min := lt_of_lt_of_le huz (min_le_right _ _)
      refine ⟨huK, ?_⟩
      have htri : dist u (z_pt k₀) ≤ dist u z + dist z (z_pt k₀) :=
        dist_triangle u z (z_pt k₀)
      linarith
  -- Step 4: Uniform overlap radii across Option (Fin M) × Option (Fin M) BEFORE choosing N
  obtain ⟨δ_pair, hδ_pair_pos, hpair_spec⟩ :=
    exists_overlap_radii hD'_open h0D' hvVec_cont hS_sc hR_pos hη₀_pos hr_min_pos
      hcollar_seg_ne hcollar_seg_mem z_pt r_pt c_pt hr_pt_pos
      (fun k => hr_min_lt k (Finset.mem_univ k)) hc_pt_mem
  obtain ⟨δ_pairs, hδ_pairs_pos, hδ_pairs_lt⟩ :=
    exists_pos_forall_lt_finset (Finset.univ : Finset (Option (Fin M) × Option (Fin M)))
      δ_pair (fun p _ => hδ_pair_pos p)
  -- Step 5: Choose grid size N ≥ 1 AFTER all uniform radii are fixed
  let δ_all : ℝ := min δ_pairs (min δ_dom η₀)
  have hδ_all_pos : 0 < δ_all := lt_min hδ_pairs_pos (lt_min hδ_dom_pos hη₀_pos)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (4 * R / δ_all)
  let N : ℕ := N₀ + 1
  have hN_ge : 1 ≤ N := by omega
  have hstep_lt : 4 * R / (N : ℝ) < δ_all := by
    have hN_gt : 4 * R / δ_all < (N : ℝ) := by
      have : (N₀ : ℝ) < (N : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    calc 4 * R / (N : ℝ)
        < 4 * R / (4 * R / δ_all) :=
          div_lt_div_of_pos_left (by positivity) (div_pos (by positivity) hδ_all_pos) hN_gt
      _ = δ_all := by field_simp [hR_pos.ne', hδ_all_pos.ne']
  have hstep_lt_dom : 4 * R / (N : ℝ) < δ_dom :=
    lt_of_lt_of_le hstep_lt (le_trans (min_le_right _ _) (min_le_left _ _))
  have hstep_le_η₀ : 4 * R / (N : ℝ) ≤ η₀ :=
    le_of_lt (lt_of_lt_of_le hstep_lt (le_trans (min_le_right _ _) (min_le_right _ _)))
  have hstep_lt_pair : ∀ p : Option (Fin M) × Option (Fin M), 4 * R / (N : ℝ) < δ_pair p :=
    fun p => lt_of_lt_of_le hstep_lt
      (le_trans (min_le_left _ _) (le_of_lt (hδ_pairs_lt p (Finset.mem_univ p))))
  -- Step 6: Unified edge constructor on K
  have hex_edge : ∀ (a b : ℂ), mCoord a ≤ R → mCoord b ≤ R →
      dist b a ≤ 4 * R / (N : ℝ) →
      ∃ γ : Path (secCStar c_pt (idxOf R z_pt r_pt a) a)
                 (secCStar c_pt (idxOf R z_pt r_pt b) b),
        (∀ w : ℂ, dist w a ≤ 4 * R / (N : ℝ) → ∀ t : unitInterval, (γ t).1 ∈ S w) ∧
        (mCoord a = R → mCoord b = R →
          ∀ t : unitInterval, (γ t).1 = ((1 - (t : ℝ)) • a + (t : ℝ) • b)⁻¹) := by
    intro a b haK hbK hab
    by_cases hnn : idxOf R z_pt r_pt a = none ∧ idxOf R z_pt r_pt b = none
    · have ha_mc : 3 * R / 4 ≤ mCoord a := by linarith [hnone_mCoord a haK hnn.1]
      have hb_mc : 3 * R / 4 ≤ mCoord b := by linarith [hnone_mCoord b hbK hnn.2]
      have ha_eq : a⁻¹ = (secCStar c_pt (idxOf R z_pt r_pt a) a).1 := by
        rw [hnn.1]; exact secCStar_none_eq c_pt hR_pos ha_mc
      have hb_eq : b⁻¹ = (secCStar c_pt (idxOf R z_pt r_pt b) b).1 := by
        rw [hnn.2]; exact secCStar_none_eq c_pt hR_pos hb_mc
      refine ⟨invSegPath (hcollar_seg_ne a b ha_mc (le_trans hab hstep_le_η₀)) ha_eq hb_eq,
        fun w hwa t => hcollar_seg_mem a b w ha_mc (le_trans hab hstep_le_η₀)
          (le_trans hwa hstep_le_η₀) t,
        fun _ _ _ => rfl⟩
    · obtain ⟨γ, hγ⟩ := hpair_spec (idxOf R z_pt r_pt a, idxOf R z_pt r_pt b)
        a (hmem_dom a a haK haK (by simpa using hδ_dom_pos))
        b (hmem_dom b b hbK hbK (by simpa using hδ_dom_pos))
        (hmem_dom a b haK hbK (by rw [dist_comm]; exact lt_of_le_of_lt hab hstep_lt_dom))
        (lt_of_le_of_lt hab (hstep_lt_pair _))
      refine ⟨γ, fun w hwa t => hγ w (lt_of_le_of_lt hwa (hstep_lt_pair _)) t,
        fun haR hbR => False.elim (hnn ⟨hidxOf_bdry a haR, hidxOf_bdry b hbR⟩)⟩
  -- Step 7: Grid assignment (ζ, h, u) and contradiction via lem_18_19_1 & lem_18_19_2
  let gv (i j : Fin (N + 1)) : ℂ := gridVertex R N i.1 j.1
  have hgv_K : ∀ i j : Fin (N + 1), mCoord (gv i j) ≤ R := fun i j =>
    gridVertex_mCoord_le hR_pos hN_ge (Nat.le_of_lt_succ i.2) (Nat.le_of_lt_succ j.2)
  have hgv_hdist : ∀ (i : Fin N) (j : Fin (N + 1)),
      dist (gv i.succ j) (gv i.castSucc j) ≤ 4 * R / (N : ℝ) := by
    intro i j
    apply gridVertex_dist_le hR_pos hN_ge
    · simp [Fin.val_succ, Fin.val_castSucc]
    · simp
  have hgv_udist : ∀ (i : Fin (N + 1)) (j : Fin N),
      dist (gv i j.succ) (gv i j.castSucc) ≤ 4 * R / (N : ℝ) := by
    intro i j
    apply gridVertex_dist_le hR_pos hN_ge
    · simp
    · simp [Fin.val_succ, Fin.val_castSucc]
  let ζ : Fin (N + 1) → Fin (N + 1) → CStar := fun i j =>
    secCStar c_pt (idxOf R z_pt r_pt (gv i j)) (gv i j)
  choose h hh_spec using fun (i : Fin N) (j : Fin (N + 1)) =>
    hex_edge (gv i.castSucc j) (gv i.succ j)
      (hgv_K i.castSucc j) (hgv_K i.succ j) (hgv_hdist i j)
  choose u hu_spec using fun (i : Fin (N + 1)) (j : Fin N) =>
    hex_edge (gv i j.castSucc) (gv i j.succ)
      (hgv_K i j.castSucc) (hgv_K i j.succ) (hgv_udist i j)
  have hbot : ∀ (i : Fin N) (t : unitInterval),
      (h i 0 t).1 =
        ((1 - (t : ℝ)) • gridVertex R N i.1 0 + (t : ℝ) • gridVertex R N (i.1 + 1) 0)⁻¹ := by
    intro i t
    exact (hh_spec i 0).2
      (gridVertex_bdry_mCoord hR_pos hN_ge (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl))))
      (gridVertex_bdry_mCoord hR_pos hN_ge (by omega) (by omega) (Or.inr (Or.inr (Or.inl rfl)))) t
  have htop : ∀ (i : Fin N) (t : unitInterval),
      (h i (Fin.last N) t).1 =
        ((1 - (t : ℝ)) • gridVertex R N i.1 N + (t : ℝ) • gridVertex R N (i.1 + 1) N)⁻¹ := by
    intro i t
    exact (hh_spec i (Fin.last N)).2
      (gridVertex_bdry_mCoord hR_pos hN_ge (by omega) (by simp) (Or.inr (Or.inr (Or.inr rfl))))
      (gridVertex_bdry_mCoord hR_pos hN_ge (by omega) (by simp) (Or.inr (Or.inr (Or.inr rfl)))) t
  have hleft : ∀ (j : Fin N) (t : unitInterval),
      (u 0 j t).1 =
        ((1 - (t : ℝ)) • gridVertex R N 0 j.1 + (t : ℝ) • gridVertex R N 0 (j.1 + 1))⁻¹ := by
    intro j t
    exact (hu_spec 0 j).2
      (gridVertex_bdry_mCoord hR_pos hN_ge (by omega) (by omega) (Or.inl rfl))
      (gridVertex_bdry_mCoord hR_pos hN_ge (by omega) (by omega) (Or.inl rfl)) t
  have hright : ∀ (j : Fin N) (t : unitInterval),
      (u (Fin.last N) j t).1 =
        ((1 - (t : ℝ)) • gridVertex R N N j.1 + (t : ℝ) • gridVertex R N N (j.1 + 1))⁻¹ := by
    intro j t
    exact (hu_spec (Fin.last N) j).2
      (gridVertex_bdry_mCoord hR_pos hN_ge (by simp) (by omega) (Or.inr (Or.inl rfl)))
      (gridVertex_bdry_mCoord hR_pos hN_ge (by simp) (by omega) (Or.inr (Or.inl rfl))) t
  have hsq : ∀ (i j : Fin N),
      logVar (h i j.castSucc) + logVar (u i.succ j) -
        logVar (h i j.succ) - logVar (u i.castSucc j) = 0 := by
    intro i j
    let w₀ := gv i.castSucc j.castSucc
    have hw_bot : dist w₀ (gv i.castSucc j.castSucc) ≤ 4 * R / (N : ℝ) := by
      rw [dist_self]; positivity
    have hw_right : dist w₀ (gv i.succ j.castSucc) ≤ 4 * R / (N : ℝ) := by
      apply gridVertex_dist_le hR_pos hN_ge
      · rw [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        have : (i.1 : ℝ) - ((i.1 : ℝ) + 1) = -1 := by ring
        rw [this]; norm_num
      · simp
    have hw_top : dist w₀ (gv i.castSucc j.succ) ≤ 4 * R / (N : ℝ) := by
      apply gridVertex_dist_le hR_pos hN_ge
      · simp
      · rw [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
        have : (j.1 : ℝ) - ((j.1 : ℝ) + 1) = -1 := by ring
        rw [this]; norm_num
    exact lem_18_19_1.2.2 (hS_open w₀) (hS_sc w₀) (h0S w₀)
      (h i j.castSucc) (u i.succ j) (h i j.succ) (u i.castSucc j)
      ((hh_spec i j.castSucc).1 w₀ hw_bot)
      ((hu_spec i.succ j).1 w₀ hw_right)
      ((hh_spec i j.succ).1 w₀ hw_top)
      ((hu_spec i.castSucc j).1 w₀ hw_bot)
  exact lem_18_19_2 hR_pos hN_ge ζ h u hbot htop hleft hright hsq

end CConvexGromov.Paper
