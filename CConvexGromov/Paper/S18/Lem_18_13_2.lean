import CConvexGromov.Foundations.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank

namespace CConvexGromov.Paper

open CConvexGromov

private lemma span_pair_ne_top {n : ℕ} (hn : 2 ≤ n) (u v : Cn n) :
    Submodule.span ℝ ({u, v} : Set (Cn n)) ≠ ⊤ := by
  intro htop
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  have hi : i₀ ≠ i₁ := by simp [i₀, i₁]
  let Ψ : Cn n →ₗ[ℝ] (Fin 3 → ℝ) :=
    { toFun := fun z => ![(z i₀).re, (z i₀).im, (z i₁).re]
      map_add' := fun x y => by ext k; fin_cases k <;> simp
      map_smul' := fun r x => by ext k; fin_cases k <;> simp }
  have hΨ_surj : Function.Surjective Ψ := by
    intro w
    refine ⟨((w 0 : ℂ) + (w 1 : ℂ) * Complex.I) • EuclideanSpace.single i₀ 1 +
        (w 2 : ℂ) • EuclideanSpace.single i₁ 1, ?_⟩
    ext k
    fin_cases k <;> simp [Ψ, hi, hi.symm]
  have hmap : Submodule.map Ψ (Submodule.span ℝ ({u, v} : Set (Cn n))) = ⊤ := by
    rw [htop, Submodule.map_top, LinearMap.range_eq_top.mpr hΨ_surj]
  rw [Submodule.map_span, Set.image_pair] at hmap
  classical
  let s : Finset (Fin 3 → ℝ) := {Ψ u, Ψ v}
  have hs_le : s.card ≤ 2 := Finset.card_le_two
  have hfin : Module.finrank ℝ (Submodule.span ℝ (s : Set (Fin 3 → ℝ))) ≤ s.card :=
    finrank_span_finset_le_card s
  have hcoe : (s : Set (Fin 3 → ℝ)) = {Ψ u, Ψ v} := by simp [s]
  rw [hcoe, hmap, finrank_top, Module.finrank_fin_fun] at hfin
  omega

private lemma exists_notMem_submodules {V : Type*} [AddCommGroup V] [Module ℝ V] [Nontrivial V]
    (Ws : List (Submodule ℝ V)) (hproper : ∀ W ∈ Ws, W ≠ ⊤) :
    ∃ y : V, ∀ W ∈ Ws, y ∉ W := by
  induction Ws with
  | nil =>
    exact ⟨0, by simp⟩
  | cons W₀ Ws ih =>
    obtain ⟨u, hu⟩ := ih (fun W hW => hproper W (List.mem_cons_of_mem _ hW))
    have hW₀ : W₀ ≠ ⊤ := hproper W₀ List.mem_cons_self
    obtain ⟨v, hv⟩ : ∃ v : V, v ∉ W₀ := by
      by_contra! hall
      exact hW₀ (Submodule.eq_top_iff'.mpr hall)
    classical
    have huniq : ∀ W ∈ W₀ :: Ws, ∀ t₁ t₂ : ℝ,
        u + t₁ • v ∈ W → u + t₂ • v ∈ W → t₁ = t₂ := by
      intro W hW t₁ t₂ ht₁ ht₂
      by_contra hne
      have hsub : (t₁ - t₂) • v ∈ W := by
        have := W.sub_mem ht₁ ht₂
        rwa [add_sub_add_left_eq_sub, ← sub_smul] at this
      have hvW : v ∈ W := by
        have hinv := W.smul_mem (t₁ - t₂)⁻¹ hsub
        rwa [inv_smul_smul₀ (sub_ne_zero.mpr hne)] at hinv
      rcases List.mem_cons.mp hW with rfl | hW'
      · exact hv hvW
      · have huW : u ∈ W := by
          have := W.sub_mem ht₁ (W.smul_mem t₁ hvW)
          rwa [add_sub_cancel_right] at this
        exact hu W hW' huW
    let bad : List ℝ := (W₀ :: Ws).filterMap fun W =>
      if h : ∃ t : ℝ, u + t • v ∈ W then some (Classical.choose h) else none
    obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset bad.toFinset
    refine ⟨u + t • v, fun W hW hmem => ?_⟩
    have hex : ∃ s : ℝ, u + s • v ∈ W := ⟨t, hmem⟩
    have hs_eq : Classical.choose hex = t :=
      huniq W hW (Classical.choose hex) t (Classical.choose_spec hex) hmem
    have h_in_bad : t ∈ bad := by
      rw [List.mem_filterMap]
      exact ⟨W, hW, by simp [hex, hs_eq]⟩
    exact ht (List.mem_toFinset.mpr h_in_bad)

/-- `[lem:R-avoid-segments]` Every nonempty open set in `ℂⁿ` (`n ≥ 2`) contains a point
avoiding finitely many real affine lines `t ↦ (1 - t) • p + t • q`. -/
lemma lem_18_13_2 {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (segs : List (Cn n × Cn n)) :
    ∃ z₀ ∈ Ω, ∀ pq ∈ segs, ∀ t : ℝ, z₀ ≠ (1 - t) • pq.1 + t • pq.2 := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hΩ a ha
  have : Nontrivial (Cn n) := by
    refine ⟨⟨0, EuclideanSpace.single ⟨0, by omega⟩ 1, ?_⟩⟩
    intro h
    have := congr_arg (fun z : Cn n => z ⟨0, by omega⟩) h
    simp at this
  let Ws : List (Submodule ℝ (Cn n)) :=
    segs.map fun pq => Submodule.span ℝ ({pq.1 - a, pq.2 - a} : Set (Cn n))
  have hproper : ∀ W ∈ Ws, W ≠ ⊤ := by
    intro W hW
    rcases List.mem_map.mp hW with ⟨pq, _, rfl⟩
    exact span_pair_ne_top hn (pq.1 - a) (pq.2 - a)
  obtain ⟨y, hy⟩ := exists_notMem_submodules Ws hproper
  let δ : ℝ := r / (2 * (‖y‖ + 1))
  have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  refine ⟨a + δ • y, ?_, ?_⟩
  · apply hr_ball
    rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hδ_pos.le]
    have h1 : δ * ‖y‖ ≤ δ * (‖y‖ + 1) := by nlinarith [norm_nonneg y]
    have h2 : δ * (‖y‖ + 1) = r / 2 := by
      dsimp [δ]
      have hpos : (2 : ℝ) * (‖y‖ + 1) ≠ 0 := by positivity
      field_simp
    linarith
  · intro pq hpq t heq
    set W : Submodule ℝ (Cn n) := Submodule.span ℝ ({pq.1 - a, pq.2 - a} : Set (Cn n))
    have hW_mem : W ∈ Ws := List.mem_map_of_mem hpq
    apply hy W hW_mem
    have hcomb : δ • y = (1 - t) • (pq.1 - a) + t • (pq.2 - a) := by
      have ha_split : a = (1 - t) • a + t • a := by
        rw [← add_smul, sub_add_cancel, one_smul]
      calc δ • y = (a + δ • y) - a := by abel
        _ = ((1 - t) • pq.1 + t • pq.2) - a := by rw [heq]
        _ = ((1 - t) • pq.1 + t • pq.2) - ((1 - t) • a + t • a) :=
          congr_arg (((1 - t) • pq.1 + t • pq.2) - ·) ha_split
        _ = (1 - t) • (pq.1 - a) + t • (pq.2 - a) := by
          rw [smul_sub, smul_sub]
          abel
    have hδy_mem : δ • y ∈ W := by
      rw [hcomb]
      exact W.add_mem
        (W.smul_mem (1 - t) (Submodule.subset_span (Set.mem_insert _ _)))
        (W.smul_mem t (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hy_mem := W.smul_mem δ⁻¹ hδy_mem
    rwa [inv_smul_smul₀ hδ_ne] at hy_mem

end CConvexGromov.Paper
