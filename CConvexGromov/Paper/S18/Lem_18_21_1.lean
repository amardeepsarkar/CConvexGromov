import CConvexGromov.Standard.WzQuadrilaterals.Basic

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.WzQuadrilaterals Set

private lemma tame_step {α : Type*} {S : Set α} {d : α → α → ℝ}
    (hgeo : IsGeodesicFor d S) {L C u v : ℝ} {γ : ℝ → α}
    (hγ : IsQuasiGeodesicFor d S L C γ u v) (huv1 : 1 ≤ v - u) (huv2 : v - u ≤ 2) :
    ∃ c : ℝ → α,
      c u = γ u ∧ c v = γ v ∧
      IsLipschitzCurveFor d S (L + C) c u v ∧
      ∀ t ∈ Icc u v, d (γ t) (c t) ≤ 4 * L + 3 * C := by
  have hm : IsMetricOn d S := hgeo.1
  have hL : 1 ≤ L := hγ.2.1
  have hC : 0 ≤ C := hγ.2.2.1
  have huv_pos : 0 < v - u := by linarith
  have huv_lt : u < v := by linarith
  have hu_mem : u ∈ Icc u v := ⟨le_rfl, huv_lt.le⟩
  have hv_mem : v ∈ Icc u v := ⟨huv_lt.le, le_rfl⟩
  have huS : γ u ∈ S := hγ.2.2.2.1 u hu_mem
  have hvS : γ v ∈ S := hγ.2.2.2.1 v hv_mem
  obtain ⟨σ, hσ⟩ := hgeo.2 (γ u) huS (γ v) hvS
  set c : ℝ → α := fun t => σ ((t - u) / (v - u) * d (γ u) (γ v))
  obtain ⟨hcu, hcv, hclip₀⟩ := IsGeodesicSegmentFor.reparam_lipschitz hm huS hvS hσ huv_lt
  have hduv : d (γ u) (γ v) ≤ L * (v - u) + C := by
    have h := (hγ.2.2.2.2 u hu_mem v hv_mem).2
    rwa [abs_sub_comm, abs_of_nonneg huv_pos.le] at h
  have hspeed : d (γ u) (γ v) / (v - u) ≤ L + C := by
    rw [div_le_iff₀ huv_pos]
    have hC_mul : C * 1 ≤ C * (v - u) := mul_le_mul_of_nonneg_left huv1 hC
    linarith
  have hclip : IsLipschitzCurveFor d S (L + C) c u v := hclip₀.mono_K hspeed
  refine ⟨c, hcu, hcv, hclip, fun t ht => ?_⟩
  have htS : γ t ∈ S := hγ.2.2.2.1 t ht
  have hctS : c t ∈ S := hclip.2.2.1 t ht
  have htu_nn : 0 ≤ t - u := sub_nonneg.mpr ht.1
  have htu_le : t - u ≤ 2 := by linarith [ht.2]
  have hd_γ : d (γ t) (γ u) ≤ 2 * L + C := by
    have h := (hγ.2.2.2.2 t ht u hu_mem).2
    rw [abs_of_nonneg htu_nn] at h
    have hL_mul : L * (t - u) ≤ L * 2 := mul_le_mul_of_nonneg_left htu_le (by linarith)
    linarith
  have hd_c : d (γ u) (c t) ≤ 2 * (L + C) := by
    rw [← hcu]
    have h := hclip.2.2.2 u hu_mem t ht
    rw [abs_sub_comm, abs_of_nonneg htu_nn] at h
    have hLC_mul : (L + C) * (t - u) ≤ (L + C) * 2 :=
      mul_le_mul_of_nonneg_left htu_le (by linarith)
    linarith
  have htri : d (γ t) (c t) ≤ d (γ t) (γ u) + d (γ u) (c t) := hm.triangle htS huS hctS
  linarith

private lemma tame_steps {α : Type*} {S : Set α} {d : α → α → ℝ}
    (hgeo : IsGeodesicFor d S) {L C a h : ℝ} {γ : ℝ → α}
    (hh1 : 1 ≤ h) (hh2 : h ≤ 2) (n : ℕ)
    (hγ : IsQuasiGeodesicFor d S L C γ a (a + ((n : ℝ) + 1) * h)) :
    ∃ c : ℝ → α,
      c a = γ a ∧
      c (a + ((n : ℝ) + 1) * h) = γ (a + ((n : ℝ) + 1) * h) ∧
      IsLipschitzCurveFor d S (L + C) c a (a + ((n : ℝ) + 1) * h) ∧
      ∀ t ∈ Icc a (a + ((n : ℝ) + 1) * h), d (γ t) (c t) ≤ 4 * L + 3 * C := by
  induction n with
  | zero =>
    exact tame_step hgeo hγ (by push_cast; linarith) (by push_cast; linarith)
  | succ n ih =>
    set m := a + ((n : ℝ) + 1) * h
    set b' := a + (((n + 1 : ℕ) : ℝ) + 1) * h
    have ham : a ≤ m := by
      have : 0 ≤ ((n : ℝ) + 1) * h := mul_nonneg (by positivity) (by linarith)
      linarith
    have hmb' : m ≤ b' := by
      dsimp [m, b']
      push_cast
      linarith
    have hsub₁ : IsQuasiGeodesicFor d S L C γ a m := hγ.subinterval le_rfl ham hmb'
    have hsub₂ : IsQuasiGeodesicFor d S L C γ m b' := hγ.subinterval ham hmb' le_rfl
    obtain ⟨c₁, hc₁a, hc₁m, hlip₁, hd₁⟩ := ih hsub₁
    have hdiff : b' - m = h := by
      dsimp [m, b']
      push_cast
      ring
    obtain ⟨c₂, hc₂m, hc₂b, hlip₂, hd₂⟩ :=
      tame_step hgeo hsub₂ (by linarith) (by linarith)
    have hjoin : c₁ m = c₂ m := hc₁m.trans hc₂m.symm
    refine ⟨Standard.WzQuadrilaterals.concatCurve m c₁ c₂, ?_, ?_,
      hlip₁.concat hgeo.1 hlip₂ hjoin, ?_⟩
    · rw [Standard.WzQuadrilaterals.concatCurve_start c₁ c₂ ham, hc₁a]
    · rw [Standard.WzQuadrilaterals.concatCurve_end c₁ c₂ hmb' hjoin, hc₂b]
    · intro t ht
      rcases Standard.WzQuadrilaterals.concatCurve_cases c₁ c₂ ht with ⟨ht₁, heq⟩ | ⟨ht₂, heq⟩
      · rw [heq]; exact hd₁ t ht₁
      · rw [heq]; exact hd₂ t ht₂

/-- `[lem:R-tame-qg]` Piecewise-geodesic taming of a rough `(L, C)`-quasi-geodesic on `[a, b]`
when `1 ≤ b - a` (Bridson–Haefliger 1999, Lemma III.H.1.11): produces an `(L + C)`-Lipschitz
curve `c` on `[a, b]` with the same endpoints, pointwise within `4 * L + 3 * C` of `γ`, and
satisfying the coarse lower bound `L⁻¹ * |s - t| - (8 * L + 7 * C) ≤ d (c s) (c t)`. -/
lemma lem_18_21_1 {α : Type*} {S : Set α} {d : α → α → ℝ}
    (hgeo : IsGeodesicFor d S) {L C a b : ℝ} {γ : ℝ → α}
    (hγ : IsQuasiGeodesicFor d S L C γ a b) (hab1 : 1 ≤ b - a) :
    ∃ c : ℝ → α,
      c a = γ a ∧ c b = γ b ∧
      IsLipschitzCurveFor d S (L + C) c a b ∧
      (∀ t ∈ Icc a b, d (γ t) (c t) ≤ 4 * L + 3 * C) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc a b, L⁻¹ * |s - t| - (8 * L + 7 * C) ≤ d (c s) (c t)) := by
  have hm : IsMetricOn d S := hgeo.1
  set m : ℕ := ⌊b - a⌋₊
  have hm1 : 1 ≤ m := Nat.le_floor (by simpa using hab1)
  set n : ℕ := m - 1
  have hnm : n + 1 = m := Nat.sub_add_cancel hm1
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have hm_le : (m : ℝ) ≤ b - a := Nat.floor_le (by linarith)
  have hm_gt : b - a < (m : ℝ) + 1 := Nat.lt_floor_add_one (b - a)
  set h : ℝ := (b - a) / (m : ℝ)
  have hh1 : 1 ≤ h := (one_le_div hm_pos).mpr hm_le
  have hh2 : h ≤ 2 := (div_le_iff₀ hm_pos).mpr (by linarith)
  have hb_eq : a + ((n : ℝ) + 1) * h = b := by
    have hcast : (n : ℝ) + 1 = (m : ℝ) := by exact_mod_cast hnm
    rw [hcast]
    dsimp [h]
    rw [mul_div_cancel₀ (b - a) hm_pos.ne']
    ring
  have hγ' : IsQuasiGeodesicFor d S L C γ a (a + ((n : ℝ) + 1) * h) := by
    rwa [hb_eq]
  obtain ⟨c, hca, hcb, hclip, hd⟩ := tame_steps hgeo hh1 hh2 n hγ'
  rw [hb_eq] at hcb hclip hd
  refine ⟨c, hca, hcb, hclip, hd, fun s hs t ht => ?_⟩
  have hγs : γ s ∈ S := hγ.2.2.2.1 s hs
  have hγt : γ t ∈ S := hγ.2.2.2.1 t ht
  have hcs : c s ∈ S := hclip.2.2.1 s hs
  have hct : c t ∈ S := hclip.2.2.1 t ht
  have hlo : L⁻¹ * |s - t| - C ≤ d (γ s) (γ t) := (hγ.2.2.2.2 s hs t ht).1
  have hds : d (γ s) (c s) ≤ 4 * L + 3 * C := hd s hs
  have hdt : d (γ t) (c t) ≤ 4 * L + 3 * C := hd t ht
  have htri₁ : d (γ s) (γ t) ≤ d (γ s) (c s) + d (c s) (γ t) := hm.triangle hγs hcs hγt
  have htri₂ : d (c s) (γ t) ≤ d (c s) (c t) + d (c t) (γ t) := hm.triangle hcs hct hγt
  have hsym : d (c t) (γ t) = d (γ t) (c t) := hm.symm hct hγt
  linarith

end CConvexGromov.Paper
