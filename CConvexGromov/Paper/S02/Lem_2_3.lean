import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Paper.S02.Lem_2_1
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 2.3: Continuity and quasi-triangle inequality for `q^{(k)}_Ω` (`[lem:quasitriangle]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov Set
open scoped Topology InnerProductSpace

/-! ### 1. Finite-dimensional subspaces, unit spheres, and the minimax formula `(2.9)` -/

private lemma finrank_cn (n : ℕ) : Module.finrank ℂ (Cn n) = n := by
  simp [Cn]

private lemma norm_smul_inv_norm_smul {n : ℕ} {v : Cn n} (hv : v ≠ 0) :
    (‖v‖ : ℂ) • (((‖v‖ : ℂ)⁻¹) • v) = v := by
  rw [smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (norm_pos_iff.mpr hv).ne'), one_smul]

private lemma exists_mem_unit_sphere_of_pos_finrank {n : ℕ} {V : Submodule ℂ (Cn n)}
    (hV : 1 ≤ Module.finrank ℂ V) : ∃ u : Cn n, u ∈ V ∧ ‖u‖ = 1 := by
  have hne : V ≠ ⊥ := by
    intro h
    rw [h, finrank_bot] at hV
    omega
  obtain ⟨w, hwV, hw0⟩ := V.exists_mem_ne_zero_of_ne_bot hne
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
  refine ⟨((‖w‖ : ℂ)⁻¹) • w, V.smul_mem _ hwV, ?_⟩
  rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
    inv_mul_cancel₀ hw_pos.ne']

private lemma isCompact_unit_sphere_submodule {n : ℕ} (V : Submodule ℂ (Cn n)) :
    IsCompact {u : Cn n | u ∈ V ∧ ‖u‖ = 1} := by
  have heq : {u : Cn n | u ∈ V ∧ ‖u‖ = 1} = (V : Set (Cn n)) ∩ Metric.sphere 0 1 := by
    ext u
    simp [Set.mem_inter_iff]
  rw [heq]
  exact (isCompact_sphere (0 : Cn n) 1).inter_left V.closed_of_finiteDimensional

private lemma exists_submodule_le_finrank_eq {n : ℕ} (K : Submodule ℂ (Cn n)) :
    ∀ m : ℕ, m ≤ Module.finrank ℂ K →
      ∃ W : Submodule ℂ (Cn n), W ≤ K ∧ Module.finrank ℂ W = m := by
  intro m
  induction m with
  | zero =>
      intro _
      exact ⟨⊥, bot_le, finrank_bot ℂ (Cn n)⟩
  | succ m ih =>
      intro hm
      obtain ⟨W, hWK, hfinW⟩ := ih (by omega)
      have hnot_le : ¬ (K ≤ W) := by
        intro hKW
        have hEq : K = W := le_antisymm hKW hWK
        rw [hEq, hfinW] at hm
        omega
      obtain ⟨x, hxK, hxW⟩ := SetLike.not_le_iff_exists.mp hnot_le
      exact ⟨W ⊔ Submodule.span ℂ {x},
        sup_le hWK ((Submodule.span_singleton_le_iff_mem x K).mpr hxK),
        by rw [Submodule.finrank_sup_span_singleton hxW, hfinW]⟩

private lemma exists_submodule_finrank_eq_of_ne_zero {n : ℕ} {v : Cn n} (hv : v ≠ 0) :
    ∀ k : ℕ, 1 ≤ k → k ≤ n →
      ∃ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k ∧ v ∈ V := by
  intro k hk1
  induction k, hk1 using Nat.le_induction with
  | base =>
      intro _
      exact ⟨Submodule.span ℂ {v}, finrank_span_singleton hv, Submodule.mem_span_singleton_self v⟩
  | succ m _ ih =>
      intro hmn
      obtain ⟨V, hfin, hvV⟩ := ih (by omega)
      have hV_ne_top : V ≠ ⊤ := by
        rw [ne_eq, Submodule.eq_top_iff_finrank_eq, hfin, finrank_cn]
        omega
      obtain ⟨x, hx⟩ : ∃ x : Cn n, x ∉ V := by
        by_contra! hall
        apply hV_ne_top
        ext y
        simp [hall y]
      exact ⟨V ⊔ Submodule.span ℂ {x},
        by rw [Submodule.finrank_sup_span_singleton hx, hfin],
        Submodule.mem_sup_left hvV⟩

private lemma bdist_le_planeRadius_and_le_dirRadius {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {z : Cn n} (hz : z ∈ Ω)
    {v : Cn n} (hv : v ≠ 0) {V : Submodule ℂ (Cn n)} (hvV : v ∈ V) :
    bdist Ω z ≤ planeRadius Ω z V ∧ planeRadius Ω z V ≤ dirRadius Ω z v := by
  have hn : 1 ≤ n := by
    by_contra hn0
    have h0 : n = 0 := by omega
    subst h0
    exact hv (Subsingleton.elim v 0)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
  let SV : Set ℝ := {r : ℝ | 0 < r ∧ ∀ y ∈ V, ‖y‖ < r → z + y ∈ Ω}
  let Sv : Set ℝ := {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ Ω}
  have hsub : SV ⊆ Sv := by
    rintro r ⟨hr, hmem⟩
    refine ⟨hr, fun ζ hζ => hmem ((ζ / (‖v‖ : ℂ)) • v) (V.smul_mem _ hvV) ?_⟩
    rwa [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      div_mul_cancel₀ _ hv_pos.ne']
  have hbdd_v : BddAbove Sv := bddAbove_dirRadius_set_of_isBounded hb hv
  have hbdd_V : BddAbove SV := hbdd_v.mono hsub
  have hbd_mem : bdist Ω z ∈ SV := by
    refine ⟨hbd_pos, fun y _ hy => ball_bdist_subset_of_isOpen hΩ hz ?_⟩
    rwa [Metric.mem_ball, dist_self_add_left]
  exact ⟨le_csSup hbdd_V hbd_mem, csSup_le_csSup hbdd_v ⟨bdist Ω z, hbd_mem⟩ hsub⟩

/-- Supremum of a function `f` over the Euclidean unit sphere of a complex subspace `V`. -/
private noncomputable def planeSupGauge {n : ℕ} (f : Cn n → ℝ) (V : Submodule ℂ (Cn n)) : ℝ :=
  sSup (f '' {u : Cn n | u ∈ V ∧ ‖u‖ = 1})

private lemma planeSupGauge_le {n : ℕ} {f : Cn n → ℝ} {V : Submodule ℂ (Cn n)}
    (hV : 1 ≤ Module.finrank ℂ V) {C : ℝ} (h : ∀ u ∈ V, ‖u‖ = 1 → f u ≤ C) :
    planeSupGauge f V ≤ C := by
  obtain ⟨u₀, hu₀V, hu₀1⟩ := exists_mem_unit_sphere_of_pos_finrank hV
  refine csSup_le ⟨f u₀, u₀, ⟨hu₀V, hu₀1⟩, rfl⟩ ?_
  rintro _ ⟨u, ⟨huV, hu1⟩, rfl⟩
  exact h u huV hu1

private lemma le_planeSupGauge_of_continuous {n : ℕ} {f : Cn n → ℝ} (hf : Continuous f)
    {V : Submodule ℂ (Cn n)} {u : Cn n} (huV : u ∈ V) (hu1 : ‖u‖ = 1) :
    f u ≤ planeSupGauge f V := by
  have hcomp : IsCompact (f '' {w : Cn n | w ∈ V ∧ ‖w‖ = 1}) :=
    (isCompact_unit_sphere_submodule V).image hf
  exact le_csSup hcomp.bddAbove ⟨u, ⟨huV, hu1⟩, rfl⟩

private lemma exists_eq_planeSupGauge_of_continuous {n : ℕ} {f : Cn n → ℝ} (hf : Continuous f)
    {V : Submodule ℂ (Cn n)} (hV : 1 ≤ Module.finrank ℂ V) :
    ∃ u ∈ V, ‖u‖ = 1 ∧ planeSupGauge f V = f u := by
  let S : Set (Cn n) := {w : Cn n | w ∈ V ∧ ‖w‖ = 1}
  obtain ⟨u₁, hu₁V, hu₁1⟩ := exists_mem_unit_sphere_of_pos_finrank hV
  obtain ⟨u₀, ⟨hu₀V, hu₀1⟩, hmax⟩ :=
    (isCompact_unit_sphere_submodule V).exists_isMaxOn ⟨u₁, hu₁V, hu₁1⟩ hf.continuousOn
  refine ⟨u₀, hu₀V, hu₀1, le_antisymm ?_ (le_planeSupGauge_of_continuous hf hu₀V hu₀1)⟩
  exact planeSupGauge_le hV fun u huV hu1 => hmax ⟨huV, hu1⟩

private lemma continuous_dirSupportGauge_at {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    {z : Cn n} (hz : z ∈ Ω) :
    Continuous (dirSupportGauge Ω z) := by
  change Continuous ((fun p : Cn n × Cn n => dirSupportGauge Ω p.1 p.2) ∘ fun u => (z, u))
  exact (lem_2_1_3 Ω hb hD hs).comp_continuous
    (continuous_const.prodMk continuous_id) (fun _ => ⟨hz, trivial⟩)

private lemma planeSupGauge_dirSupportGauge_nonneg {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    {z : Cn n} (hz : z ∈ Ω) {V : Submodule ℂ (Cn n)} (hV : 1 ≤ Module.finrank ℂ V) :
    0 ≤ planeSupGauge (dirSupportGauge Ω z) V := by
  obtain ⟨u, huV, hu1⟩ := exists_mem_unit_sphere_of_pos_finrank hV
  exact (div_nonneg (norm_nonneg u) (dirRadius_nonneg Ω z u)).trans
    (le_planeSupGauge_of_continuous (continuous_dirSupportGauge_at hb hD hs hz) huV hu1)

/-- For `z ∈ Ω` and any positive-dimensional subspace `V`, `planeRadius Ω z V` is the reciprocal
of `Q(V) = sup_{u ∈ V, ‖u‖ = 1} q^{(1)}_Ω(z; u)`. -/
private lemma planeRadius_eq_inv_planeSupGauge {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    {z : Cn n} (hz : z ∈ Ω) {V : Submodule ℂ (Cn n)} (hV : 1 ≤ Module.finrank ℂ V) :
    0 < planeSupGauge (dirSupportGauge Ω z) V ∧
      planeRadius Ω z V = (planeSupGauge (dirSupportGauge Ω z) V)⁻¹ := by
  have hq_cont : Continuous (dirSupportGauge Ω z) := continuous_dirSupportGauge_at hb hD hs hz
  obtain ⟨u₀, hu₀V, hu₀1, hatt⟩ := exists_eq_planeSupGauge_of_continuous hq_cont hV
  have hu₀_ne : u₀ ≠ 0 := norm_ne_zero_iff.mp (hu₀1 ▸ one_ne_zero)
  have hQ_pos : 0 < planeSupGauge (dirSupportGauge Ω z) V := by
    rw [hatt]
    exact (lem_2_1_2 Ω hb hD hs).2.2 z hz u₀ hu₀_ne
  have hQ_inv : (planeSupGauge (dirSupportGauge Ω z) V)⁻¹ = dirRadius Ω z u₀ := by
    rw [hatt, dirSupportGauge, hu₀1, one_div, inv_inv]
  refine ⟨hQ_pos, le_antisymm ?_ ?_⟩
  · rw [hQ_inv]
    exact (bdist_le_planeRadius_and_le_dirRadius hD.isOpen hb hz hu₀_ne hu₀V).2
  · let SV : Set ℝ := {r : ℝ | 0 < r ∧ ∀ w ∈ V, ‖w‖ < r → z + w ∈ Ω}
    have hbdd_SV : BddAbove SV := by
      refine ⟨dirRadius Ω z u₀, ?_⟩
      rintro r ⟨hr, hmem⟩
      refine le_dirRadius_of_isBounded hb hu₀_ne hr fun ζ hζ => ?_
      rw [hu₀1, Complex.ofReal_one, div_one]
      exact hmem (ζ • u₀) (V.smul_mem ζ hu₀V) (by rwa [norm_smul, hu₀1, mul_one])
    refine le_csSup hbdd_SV ⟨inv_pos.mpr hQ_pos, fun w hwV hw_lt => ?_⟩
    rcases eq_or_ne w 0 with rfl | hw0
    · simpa using hz
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      let u : Cn n := ((‖w‖ : ℂ)⁻¹) • w
      have huV : u ∈ V := V.smul_mem _ hwV
      have hu1 : ‖u‖ = 1 := by
        dsimp [u]
        rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
          inv_mul_cancel₀ hw_pos.ne']
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu1 ▸ one_ne_zero)
      have hRu_pos : 0 < dirRadius Ω z u := dirRadius_pos hD.isOpen hb hz hu_ne
      have hqu_le : (dirRadius Ω z u)⁻¹ ≤ planeSupGauge (dirSupportGauge Ω z) V := by
        have := le_planeSupGauge_of_continuous hq_cont huV hu1
        rwa [dirSupportGauge, hu1, one_div] at this
      have hR_le_Ru : (planeSupGauge (dirSupportGauge Ω z) V)⁻¹ ≤ dirRadius Ω z u := by
        rw [inv_le_comm₀ hQ_pos hRu_pos]
        exact hqu_le
      have hζ_lt : ‖(‖w‖ : ℂ)‖ < dirRadius Ω z u := by
        rw [Complex.norm_real, Real.norm_of_nonneg hw_pos.le]
        exact hw_lt.trans_le hR_le_Ru
      have hmem := mem_of_lt_dirRadius hζ_lt
      have hstep : ((‖w‖ : ℂ) / (‖u‖ : ℂ)) • u = w := by
        dsimp [u]
        rw [hu1, Complex.ofReal_one, div_one, smul_smul,
          mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hw_pos.ne'), one_smul]
      rwa [hstep] at hmem

/-- Upper bound rule for `truncDirGauge` (`v ≠ 0`) from any `k`-plane `V` containing `v`. -/
private lemma truncDirGauge_le_of_plane {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    {k : ℕ} (hk1 : 1 ≤ k) {z : Cn n} (hz : z ∈ Ω) {v : Cn n} (hv : v ≠ 0)
    {V : Submodule ℂ (Cn n)} (hfin : Module.finrank ℂ V = k) (hvV : v ∈ V) :
    truncDirGauge Ω k z v ≤ ‖v‖ * planeSupGauge (dirSupportGauge Ω z) V := by
  let T : Set ℝ := {r : ℝ | ∃ W : Submodule ℂ (Cn n),
    Module.finrank ℂ W = k ∧ v ∈ W ∧ r = planeRadius Ω z W}
  have hbdd : BddAbove T := by
    refine ⟨dirRadius Ω z v, ?_⟩
    rintro _ ⟨W, _, hvW, rfl⟩
    exact (bdist_le_planeRadius_and_le_dirRadius hD.isOpen hb hz hv hvW).2
  have hV_pos : 1 ≤ Module.finrank ℂ V := hfin ▸ hk1
  obtain ⟨hQ_pos, hR_eq⟩ := planeRadius_eq_inv_planeSupGauge hb hD hs hz hV_pos
  have hR_pos : 0 < planeRadius Ω z V := by rw [hR_eq]; exact inv_pos.mpr hQ_pos
  have hR_le : planeRadius Ω z V ≤ kDirRadius Ω k z v :=
    le_csSup hbdd ⟨V, hfin, hvV, rfl⟩
  calc truncDirGauge Ω k z v
      = ‖v‖ / kDirRadius Ω k z v := rfl
    _ ≤ ‖v‖ / planeRadius Ω z V := div_le_div_of_nonneg_left (norm_nonneg v) hR_pos hR_le
    _ = ‖v‖ * planeSupGauge (dirSupportGauge Ω z) V := by rw [hR_eq, div_inv_eq_mul]

/-- Lower bound rule for `truncDirGauge` (`v ≠ 0`) by testing all `k`-planes containing `v`. -/
private lemma le_truncDirGauge_of_forall_plane {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {z : Cn n} (hz : z ∈ Ω) {v : Cn n} (hv : v ≠ 0)
    {c : ℝ}
    (hall : ∀ V : Submodule ℂ (Cn n), Module.finrank ℂ V = k → v ∈ V →
      c ≤ ‖v‖ * planeSupGauge (dirSupportGauge Ω z) V) :
    c ≤ truncDirGauge Ω k z v := by
  rcases le_or_gt c 0 with hc_np | hc_pos
  · exact hc_np.trans (truncDirGauge_nonneg Ω k z v)
  · have hn : 1 ≤ n := hk1.trans hkn
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let T : Set ℝ := {r : ℝ | ∃ W : Submodule ℂ (Cn n),
      Module.finrank ℂ W = k ∧ v ∈ W ∧ r = planeRadius Ω z W}
    obtain ⟨V₀, hfin₀, hvV₀⟩ := exists_submodule_finrank_eq_of_ne_zero hv k hk1 hkn
    have hV₀_mem : planeRadius Ω z V₀ ∈ T := ⟨V₀, hfin₀, hvV₀, rfl⟩
    have hbdd : BddAbove T := by
      refine ⟨dirRadius Ω z v, ?_⟩
      rintro _ ⟨W, _, hvW, rfl⟩
      exact (bdist_le_planeRadius_and_le_dirRadius hD.isOpen hb hz hv hvW).2
    have hkR_pos : 0 < kDirRadius Ω k z v :=
      (bdist_pos_of_isBounded hn hD.isOpen hb hz).trans_le
        ((bdist_le_planeRadius_and_le_dirRadius hD.isOpen hb hz hv hvV₀).1.trans
          (le_csSup hbdd hV₀_mem))
    have hkR_le : kDirRadius Ω k z v ≤ ‖v‖ / c := by
      refine csSup_le ⟨_, hV₀_mem⟩ ?_
      rintro _ ⟨V, hfin, hvV, rfl⟩
      obtain ⟨hQ_pos, hR_eq⟩ := planeRadius_eq_inv_planeSupGauge hb hD hs hz (hfin ▸ hk1)
      have hc_le := hall V hfin hvV
      rw [hR_eq, inv_eq_one_div, div_le_div_iff₀ hQ_pos hc_pos, one_mul]
      exact hc_le
    rw [truncDirGauge, le_div_iff₀ hkR_pos]
    calc c * kDirRadius Ω k z v
        ≤ c * (‖v‖ / c) := mul_le_mul_of_nonneg_left hkR_le hc_pos.le
      _ = ‖v‖ := mul_div_cancel₀ ‖v‖ hc_pos.ne'

private lemma truncDirGauge_le_div_bdist {n : ℕ} {Ω : Set (Cn n)}
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {z : Cn n} (hz : z ∈ Ω) (v : Cn n) :
    truncDirGauge Ω k z v ≤ ‖v‖ / bdist Ω z := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [truncDirGauge]
  · have hn : 1 ≤ n := hk1.trans hkn
    have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hΩ hb hz
    obtain ⟨V₀, hfin₀, hvV₀⟩ := exists_submodule_finrank_eq_of_ne_zero hv k hk1 hkn
    let T : Set ℝ := {r : ℝ | ∃ W : Submodule ℂ (Cn n),
      Module.finrank ℂ W = k ∧ v ∈ W ∧ r = planeRadius Ω z W}
    have hbdd : BddAbove T := by
      refine ⟨dirRadius Ω z v, ?_⟩
      rintro _ ⟨W, _, hvW, rfl⟩
      exact (bdist_le_planeRadius_and_le_dirRadius hΩ hb hz hv hvW).2
    have hbd_le : bdist Ω z ≤ kDirRadius Ω k z v :=
      (bdist_le_planeRadius_and_le_dirRadius hΩ hb hz hv hvV₀).1.trans
        (le_csSup hbdd ⟨V₀, hfin₀, hvV₀, rfl⟩)
    exact div_le_div_of_nonneg_left (norm_nonneg v) hbd_pos hbd_le

/-! ### 2. Auerbach's lemma and Hermitian norm comparison -/

private def rowMat {n : ℕ} (b : Fin n → Cn n) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (b i).ofLp j

private lemma continuous_det_rowMat (n : ℕ) :
    Continuous (fun b : Fin n → Cn n => ‖(rowMat b).det‖) := by
  refine continuous_norm.comp ?_
  have heq : (fun b : Fin n → Cn n => (rowMat b).det) =
      fun b => ∑ σ : Equiv.Perm (Fin n),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin n, (b (σ i)).ofLp i := by
    ext b
    simp [Matrix.det_apply', rowMat]
  rw [heq]
  refine continuous_finsetSum _ fun σ _ => continuous_const.mul ?_
  refine continuous_finsetProd _ fun i _ => ?_
  exact ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp (continuous_apply (σ i))

private lemma dirSupportGauge_sum_le {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    {z : Cn n} (hz : z ∈ Ω) {ι : Type*} (s : Finset ι) (f : ι → Cn n) :
    dirSupportGauge Ω z (∑ i ∈ s, f i) ≤ ∑ i ∈ s, dirSupportGauge Ω z (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact ((lem_2_1_2 Ω hb hD hs).1 z hz _ _).trans (add_le_add le_rfl ih)

private lemma ofLp_finset_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cn n) (j : Fin n) :
    (∑ i ∈ s, f i).ofLp j = ∑ i ∈ s, (f i).ofLp j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- Auerbach's lemma applied to `q = dirSupportGauge Ω z`: when `1 ≤ n` and `z ∈ Ω`, there is a
`ℂ`-linear map `L : Cn n →ₗ[ℂ] Cn n` such that `‖L u‖ ≤ q u ≤ n * ‖L u‖` for all `u : Cn n`. -/
private lemma exists_hermitian_map_equiv {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    {z : Cn n} (hz : z ∈ Ω) :
    ∃ L : Cn n →ₗ[ℂ] Cn n, ∀ u : Cn n,
      ‖L u‖ ≤ dirSupportGauge Ω z u ∧ dirSupportGauge Ω z u ≤ (n : ℝ) * ‖L u‖ := by
  classical
  set q : Cn n → ℝ := dirSupportGauge Ω z
  have hq_cont : Continuous q := continuous_dirSupportGauge_at hb hD hs hz
  obtain ⟨_, hq_smul, hq_pos⟩ := lem_2_1_2 Ω hb hD hs
  have hq_smul' : ∀ (a : ℂ) (v : Cn n), q (a • v) = ‖a‖ * q v := hq_smul z hz
  have hnorm_le_diam_mul : ∀ u : Cn n, ‖u‖ ≤ Metric.diam Ω * q u := by
    intro u
    rcases eq_or_ne u 0 with rfl | hu
    · simp [q]
    · have hR_pos : 0 < dirRadius Ω z u := dirRadius_pos hD.isOpen hb hz hu
      have hR_le : dirRadius Ω z u ≤ Metric.diam Ω := dirRadius_le_diam hD.isOpen hb hz hu
      calc ‖u‖
          = dirRadius Ω z u * (‖u‖ / dirRadius Ω z u) := (mul_div_cancel₀ _ hR_pos.ne').symm
        _ ≤ Metric.diam Ω * q u :=
            mul_le_mul_of_nonneg_right hR_le (div_nonneg (norm_nonneg u) hR_pos.le)
  let Bq : Set (Cn n) := {u : Cn n | q u ≤ 1}
  have hBq_comp : IsCompact Bq := by
    refine (isCompact_closedBall (0 : Cn n) (Metric.diam Ω)).of_isClosed_subset
      (isClosed_Iic.preimage hq_cont) fun u hu => ?_
    rw [Metric.mem_closedBall, dist_zero_right]
    calc ‖u‖ ≤ Metric.diam Ω * q u := hnorm_le_diam_mul u
      _ ≤ Metric.diam Ω * 1 := mul_le_mul_of_nonneg_left hu Metric.diam_nonneg
      _ = Metric.diam Ω := mul_one _
  let Kq : Set (Fin n → Cn n) := Set.univ.pi fun _ => Bq
  have hKq_comp : IsCompact Kq := isCompact_univ_pi fun _ => hBq_comp
  have hKq_ne : Kq.Nonempty := ⟨0, fun _ _ => by simp [Bq, q]⟩
  obtain ⟨b₀, hb₀_mem, hb₀_max⟩ :=
    hKq_comp.exists_isMaxOn hKq_ne (continuous_det_rowMat n).continuousOn
  -- Compare with the scaled standard basis to see `det (rowMat b₀) ≠ 0`.
  let b_std : Fin n → Cn n := fun i =>
    ((q (EuclideanSpace.single i (1 : ℂ)) : ℂ)⁻¹) • EuclideanSpace.single i (1 : ℂ)
  have hqe_pos : ∀ i : Fin n, 0 < q (EuclideanSpace.single i (1 : ℂ)) := by
    intro i
    apply hq_pos z hz
    intro h0
    have : ‖(EuclideanSpace.single i (1 : ℂ) : Cn n)‖ = 0 := by simp [h0]
    simp at this
  have hb_std_mem : b_std ∈ Kq := by
    intro i _
    show q (b_std i) ≤ 1
    dsimp [b_std]
    rw [hq_smul', norm_inv, Complex.norm_real, Real.norm_of_nonneg (hqe_pos i).le,
      inv_mul_cancel₀ (hqe_pos i).ne']
  have hrow_std : rowMat b_std =
      Matrix.diagonal (fun i : Fin n => (q (EuclideanSpace.single i (1 : ℂ)) : ℂ)⁻¹) := by
    ext i j
    dsimp [rowMat, b_std]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hdet_std_pos : 0 < ‖(rowMat b_std).det‖ := by
    rw [hrow_std, Matrix.det_diagonal, norm_prod]
    refine Finset.prod_pos fun i _ => ?_
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (hqe_pos i).le]
    exact inv_pos.mpr (hqe_pos i)
  have hdet_b₀_pos : 0 < ‖(rowMat b₀).det‖ :=
    hdet_std_pos.trans_le (hb₀_max hb_std_mem)
  have hdet_b₀_ne : (rowMat b₀).det ≠ 0 := norm_ne_zero_iff.mp hdet_b₀_pos.ne'
  -- Build the `ℂ`-basis `B` from the rows of `rowMat b₀`.
  let eLp : Cn n ≃ₗ[ℂ] (Fin n → ℂ) :=
    (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Fin n => ℂ)).toLinearEquiv
  have hli_rows : LinearIndependent ℂ (fun i : Fin n => (rowMat b₀) i) :=
    Matrix.linearIndependent_rows_of_det_ne_zero hdet_b₀_ne
  have hli_b₀ : LinearIndependent ℂ b₀ := by
    have hb₀_eq : b₀ = fun i => eLp.symm ((rowMat b₀) i) := by
      ext i j
      rfl
    rw [hb₀_eq]
    exact hli_rows.map' eLp.symm.toLinearMap eLp.symm.ker
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let B : Module.Basis (Fin n) ℂ (Cn n) :=
    basisOfLinearIndependentOfCardEqFinrank hli_b₀ (by simp)
  have hB_coe : (B : Fin n → Cn n) = b₀ :=
    coe_basisOfLinearIndependentOfCardEqFinrank hli_b₀ (by simp)
  -- Auerbach bound: `‖B.coord j u‖ ≤ q u` for every `j` and `u`.
  have hcoord_le : ∀ (u : Cn n) (j : Fin n), ‖B.coord j u‖ ≤ q u := by
    intro u j
    rcases eq_or_ne u 0 with rfl | hu
    · simp [q]
    · have hqu_pos : 0 < q u := hq_pos z hz u hu
      let b' : Fin n → Cn n := Function.update b₀ j (((q u : ℂ)⁻¹) • u)
      have hb'_mem : b' ∈ Kq := by
        intro i _
        dsimp [b']
        rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self]
          show q (((q u : ℂ)⁻¹) • u) ≤ 1
          rw [hq_smul', norm_inv, Complex.norm_real, Real.norm_of_nonneg hqu_pos.le,
            inv_mul_cancel₀ hqu_pos.ne']
        · rw [Function.update_of_ne hij]
          exact hb₀_mem i (Set.mem_univ i)
      have hu_sc : ((q u : ℂ)⁻¹) • u =
          ∑ k : Fin n, ((q u : ℂ)⁻¹ * B.coord k u) • b₀ k := by
        have hu_sum : u = ∑ k : Fin n, B.coord k u • b₀ k := by
          simpa [hB_coe, Module.Basis.coord_apply] using (B.sum_repr u).symm
        calc ((q u : ℂ)⁻¹) • u
            = ((q u : ℂ)⁻¹) • ∑ k : Fin n, B.coord k u • b₀ k := congrArg _ hu_sum
          _ = ∑ k : Fin n, ((q u : ℂ)⁻¹) • (B.coord k u • b₀ k) := Finset.smul_sum
          _ = ∑ k : Fin n, ((q u : ℂ)⁻¹ * B.coord k u) • b₀ k :=
              Finset.sum_congr rfl fun k _ => smul_smul _ _ _
      have hrow_eq : rowMat b' =
          (rowMat b₀).updateRow j (∑ k : Fin n, ((q u : ℂ)⁻¹ * B.coord k u) • (rowMat b₀) k) := by
        ext i m
        dsimp [rowMat, b']
        rcases eq_or_ne i j with rfl | hij
        · rw [Function.update_self, Matrix.updateRow_self, hu_sc, ofLp_finset_sum]
          simp [Finset.sum_apply]
        · rw [Function.update_of_ne hij, Matrix.updateRow_ne hij]
          rfl
      have hdet_b' : (rowMat b').det = ((q u : ℂ)⁻¹ * B.coord j u) * (rowMat b₀).det := by
        rw [hrow_eq, Matrix.det_updateRow_sum]
        rfl
      have hle_det : ‖(rowMat b').det‖ ≤ ‖(rowMat b₀).det‖ := hb₀_max hb'_mem
      rw [hdet_b', norm_mul, norm_mul, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hqu_pos.le] at hle_det
      have hmul_le : (q u)⁻¹ * ‖B.coord j u‖ ≤ 1 := by
        nlinarith
      simpa using (inv_mul_le_iff₀ hqu_pos).mp hmul_le
  -- Define `L u` with coordinates `(√n)⁻¹ * B.coord j u`.
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hsqrtn_pos : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn_pos
  let L : Cn n →ₗ[ℂ] Cn n :=
    eLp.symm.toLinearMap.comp (LinearMap.pi fun j => ((Real.sqrt n)⁻¹ : ℂ) • B.coord j)
  have hL_apply : ∀ (u : Cn n) (j : Fin n),
      (L u).ofLp j = ((Real.sqrt n)⁻¹ : ℂ) * B.coord j u := fun _ _ => rfl
  refine ⟨L, fun u => ⟨?_, ?_⟩⟩
  · -- Lower bound `‖L u‖ ≤ q u`.
    have hqu_nn : 0 ≤ q u := div_nonneg (norm_nonneg u) (dirRadius_nonneg Ω z u)
    rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hqu_nn]
    refine Real.sqrt_le_sqrt ?_
    have hterm : ∀ j : Fin n, ‖(L u).ofLp j‖ ^ 2 ≤ (n : ℝ)⁻¹ * (q u) ^ 2 := by
      intro j
      rw [hL_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrtn_pos.le,
        mul_pow, inv_pow, Real.sq_sqrt hn_pos.le]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (norm_nonneg _) (hcoord_le u j) 2) (inv_nonneg.mpr hn_pos.le)
    calc ∑ j : Fin n, ‖(L u).ofLp j‖ ^ 2
        ≤ ∑ _ : Fin n, (n : ℝ)⁻¹ * (q u) ^ 2 := Finset.sum_le_sum fun j _ => hterm j
      _ = (n : ℝ) * ((n : ℝ)⁻¹ * (q u) ^ 2) := by simp
      _ = (q u) ^ 2 := by rw [← mul_assoc, mul_inv_cancel₀ hn_pos.ne', one_mul]
  · -- Upper bound `q u ≤ n * ‖L u‖` via Cauchy–Schwarz.
    have hu_sum : u = ∑ j : Fin n, B.coord j u • b₀ j := by
      simpa [hB_coe, Module.Basis.coord_apply] using (B.sum_repr u).symm
    have hq_le_sum : q u ≤ ∑ j : Fin n, ‖B.coord j u‖ := by
      calc q u
          = q (∑ j : Fin n, B.coord j u • b₀ j) := by rw [← hu_sum]
        _ ≤ ∑ j : Fin n, q (B.coord j u • b₀ j) := dirSupportGauge_sum_le hb hD hs hz _ _
        _ = ∑ j : Fin n, ‖B.coord j u‖ * q (b₀ j) := by
            refine Finset.sum_congr rfl fun j _ => hq_smul z hz _ _
        _ ≤ ∑ j : Fin n, ‖B.coord j u‖ * 1 := by
            refine Finset.sum_le_sum fun j _ =>
              mul_le_mul_of_nonneg_left (hb₀_mem j (Set.mem_univ j)) (norm_nonneg _)
        _ = ∑ j : Fin n, ‖B.coord j u‖ := by simp
    have hcoord_norm : ∀ j : Fin n, ‖B.coord j u‖ = Real.sqrt n * ‖(L u).ofLp j‖ := by
      intro j
      rw [hL_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hsqrtn_pos.le,
        ← mul_assoc, mul_inv_cancel₀ hsqrtn_pos.ne', one_mul]
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun j : Fin n => ‖(L u).ofLp j‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← EuclideanSpace.norm_sq_eq] at hcs
    have hsum_L : ∑ j : Fin n, ‖(L u).ofLp j‖ ≤ Real.sqrt n * ‖L u‖ := by
      have hnn : 0 ≤ Real.sqrt n * ‖L u‖ := by positivity
      rw [← Real.sqrt_sq (Finset.sum_nonneg fun j _ => norm_nonneg _), ← Real.sqrt_sq hnn]
      refine Real.sqrt_le_sqrt (hcs.trans_eq ?_)
      rw [mul_pow, Real.sq_sqrt hn_pos.le]
    calc q u
        ≤ ∑ j : Fin n, ‖B.coord j u‖ := hq_le_sum
      _ = ∑ j : Fin n, Real.sqrt n * ‖(L u).ofLp j‖ :=
          Finset.sum_congr rfl fun j _ => hcoord_norm j
      _ = Real.sqrt n * ∑ j : Fin n, ‖(L u).ofLp j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt n * (Real.sqrt n * ‖L u‖) :=
          mul_le_mul_of_nonneg_left hsum_L hsqrtn_pos.le
      _ = (n : ℝ) * ‖L u‖ := by rw [← mul_assoc, Real.mul_self_sqrt hn_pos.le]

/-! ### 3. Spectral principal axes of `h(u) = ‖L u‖` and minimax comparison with `N_k` -/

/-- Principal axes of `u ↦ ‖L u‖` (`L : Cn n →ₗ[ℂ] Cn n`): an orthonormal basis `e` of `Cn n`
and nondecreasing rates `0 ≤ λ_0 ≤ ⋯ ≤ λ_{n-1}` such that `‖L u‖² = ∑ i, λ_i² ‖⟪e i, u⟫_ℂ‖²`. -/
private lemma exists_principal_axes {n : ℕ} (L : Cn n →ₗ[ℂ] Cn n) :
    ∃ (e : OrthonormalBasis (Fin n) ℂ (Cn n)) (lam : Fin n → ℝ),
      (∀ i, 0 ≤ lam i) ∧ Monotone lam ∧
        ∀ u : Cn n, ‖L u‖ ^ 2 = ∑ i : Fin n, lam i ^ 2 * ‖⟪e i, u⟫_ℂ‖ ^ 2 := by
  let S : Cn n →ₗ[ℂ] Cn n := L.adjoint ∘ₗ L
  have hS : S.IsSymmetric := LinearMap.isSymmetric_adjoint_comp_self L
  have hn_fin : Module.finrank ℂ (Cn n) = n := finrank_cn n
  let e : OrthonormalBasis (Fin n) ℂ (Cn n) := (hS.eigenvectorBasis hn_fin).reindex Fin.revPerm
  let μ : Fin n → ℝ := fun i => hS.eigenvalues hn_fin i.rev
  have he_apply : ∀ i : Fin n, e i = hS.eigenvectorBasis hn_fin i.rev := by
    intro i
    simp [e]
  have hSe : ∀ i : Fin n, S (e i) = (μ i : ℂ) • e i := by
    intro i
    rw [he_apply]
    exact hS.apply_eigenvectorBasis hn_fin i.rev
  have hμ_mono : Monotone μ := fun i j hij =>
    hS.eigenvalues_antitone hn_fin (Fin.rev_le_rev.mpr hij)
  have hL_sq_μ : ∀ u : Cn n, ‖L u‖ ^ 2 = ∑ i : Fin n, μ i * ‖⟪e i, u⟫_ℂ‖ ^ 2 := by
    intro u
    have h1 : ‖L u‖ ^ 2 = RCLike.re ⟪L u, L u⟫_ℂ := (inner_self_eq_norm_sq (L u)).symm
    have h2 : ⟪L u, L u⟫_ℂ = ⟪u, S u⟫_ℂ := by
      dsimp [S]
      rw [LinearMap.adjoint_inner_right]
    rw [h1, h2, ← e.sum_inner_mul_inner u (S u), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h_in : ⟪e i, S u⟫_ℂ = (μ i : ℂ) * ⟪e i, u⟫_ℂ := by
      rw [← hS (e i) u, hSe i, inner_smul_left]
      simp
    rw [h_in, ← mul_assoc, mul_comm ⟪u, e i⟫_ℂ (μ i : ℂ), mul_assoc]
    have hre : RCLike.re ((μ i : ℂ) * (⟪u, e i⟫_ℂ * ⟪e i, u⟫_ℂ)) =
        μ i * RCLike.re (⟪u, e i⟫_ℂ * ⟪e i, u⟫_ℂ) := by simp
    have hsymm : ‖⟪u, e i⟫_ℂ‖ = ‖⟪e i, u⟫_ℂ‖ := norm_inner_symm u (e i)
    rw [hre, inner_mul_symm_re_eq_norm, norm_mul, hsymm]
    ring
  have hμ_nn : ∀ i : Fin n, 0 ≤ μ i := by
    intro i
    have h := hL_sq_μ (e i)
    have hsum : (∑ j : Fin n, μ j * ‖⟪e j, e i⟫_ℂ‖ ^ 2) = μ i := by
      rw [Finset.sum_eq_single i]
      · simp [e.orthonormal.1 i]
      · intro j _ hji
        simp [e.orthonormal.2 hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hsum] at h
    exact h ▸ sq_nonneg ‖L (e i)‖
  let lam : Fin n → ℝ := fun i => Real.sqrt (μ i)
  refine ⟨e, lam, fun i => Real.sqrt_nonneg _, fun i j hij => Real.sqrt_le_sqrt (hμ_mono hij),
    fun u => ?_⟩
  rw [hL_sq_μ u]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Real.sq_sqrt (hμ_nn i)]

/-- Two-sided comparison `N_k(v) ≤ truncDirGauge Ω k z v ≤ √2 * n * N_k(v)` where
`N_k(v) = max ‖L v‖ (λ_{k-1} ‖v‖)`. -/
private lemma truncDirGauge_equiv_Nk {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasComplexSupports Ω)
    {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {z : Cn n} (hz : z ∈ Ω)
    (L : Cn n →ₗ[ℂ] Cn n)
    (hL_equiv : ∀ u : Cn n, ‖L u‖ ≤ dirSupportGauge Ω z u ∧ dirSupportGauge Ω z u ≤ (n : ℝ) * ‖L u‖)
    (e : OrthonormalBasis (Fin n) ℂ (Cn n)) (lam : Fin n → ℝ)
    (hlam_nn : ∀ i, 0 ≤ lam i) (hlam_mono : Monotone lam)
    (hL_sq : ∀ u : Cn n, ‖L u‖ ^ 2 = ∑ i : Fin n, lam i ^ 2 * ‖⟪e i, u⟫_ℂ‖ ^ 2)
    (v : Cn n) :
    let kIdx : Fin n := ⟨k - 1, by omega⟩
    let Nk : Cn n → ℝ := fun x => max ‖L x‖ (lam kIdx * ‖x‖)
    Nk v ≤ truncDirGauge Ω k z v ∧
      truncDirGauge Ω k z v ≤ Real.sqrt 2 * (n : ℝ) * Nk v := by
  intro kIdx Nk
  have hq_cont : Continuous (dirSupportGauge Ω z) := continuous_dirSupportGauge_at hb hD hs hz
  rcases eq_or_ne v 0 with rfl | hv
  · simp [Nk]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let vhat : Cn n := ((‖v‖ : ℂ)⁻¹) • v
    have hvhat_norm : ‖vhat‖ = 1 := by
      dsimp [vhat]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
        inv_mul_cancel₀ hv_pos.ne']
    have hv_eq : v = (‖v‖ : ℂ) • vhat := (norm_smul_inv_norm_smul hv).symm
    have hL_v : ‖L v‖ = ‖v‖ * ‖L vhat‖ := by
      conv_lhs => rw [hv_eq]
      rw [map_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le]
    refine ⟨?_, ?_⟩
    · -- Lower bound: `Nk v ≤ truncDirGauge Ω k z v`.
      refine le_truncDirGauge_of_forall_plane hb hD hs hk1 hkn hz hv fun V hfinV hvV => ?_
      refine max_le ?_ ?_
      · have hvhat_V : vhat ∈ V := V.smul_mem _ hvV
        have h1 : ‖L vhat‖ ≤ planeSupGauge (dirSupportGauge Ω z) V :=
          (hL_equiv vhat).1.trans (le_planeSupGauge_of_continuous hq_cont hvhat_V hvhat_norm)
        rw [hL_v]
        exact mul_le_mul_of_nonneg_left h1 hv_pos.le
      · -- Dimension intersection `V ⊓ F` where `F = span {e_{k-1}, ..., e_{n-1}}`.
        let m : ℕ := n - (k - 1)
        let idx_hi : Fin m → Fin n := fun j => ⟨(k - 1) + j.1, by omega⟩
        have hidx_hi : Function.Injective idx_hi := by
          intro j₁ j₂ h
          ext
          have := congrArg Fin.val h
          dsimp [idx_hi] at this
          omega
        let b_hi : Fin m → Cn n := e ∘ idx_hi
        let F : Submodule ℂ (Cn n) := Submodule.span ℂ (Set.range b_hi)
        have hfinF : Module.finrank ℂ F = m := by
          rw [finrank_span_eq_card (e.orthonormal.linearIndependent.comp idx_hi hidx_hi),
            Fintype.card_fin]
        have hgrass := Submodule.finrank_sup_add_finrank_inf_eq V F
        have hsup_le : Module.finrank ℂ (V ⊔ F : Submodule ℂ (Cn n)) ≤ n := by
          simpa [finrank_cn] using Submodule.finrank_le (V ⊔ F)
        have hinf_pos : 1 ≤ Module.finrank ℂ (V ⊓ F : Submodule ℂ (Cn n)) := by
          rw [hfinV, hfinF] at hgrass
          omega
        obtain ⟨u₀, ⟨hu₀V, hu₀F⟩, hu₀1⟩ := exists_mem_unit_sphere_of_pos_finrank hinf_pos
        have hu₀_orth : ∀ i : Fin n, i < kIdx → ⟪e i, u₀⟫_ℂ = 0 := by
          intro i hi
          have hF_le : F ≤ LinearMap.ker (innerSL ℂ (e i)).toLinearMap := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨j, rfl⟩
            change ⟪e i, b_hi j⟫_ℂ = 0
            refine e.orthonormal.2 ?_
            intro heq_idx
            have : i.1 = (k - 1) + j.1 := congrArg Fin.val heq_idx
            have hi_lt : i.1 < k - 1 := hi
            omega
          exact hF_le hu₀F
        have hlam_sq_le : lam kIdx ^ 2 ≤ ‖L u₀‖ ^ 2 := by
          calc lam kIdx ^ 2
              = lam kIdx ^ 2 * 1 ^ 2 := by ring
            _ = lam kIdx ^ 2 * ‖u₀‖ ^ 2 := by rw [hu₀1]
            _ = lam kIdx ^ 2 * ∑ i : Fin n, ‖⟪e i, u₀⟫_ℂ‖ ^ 2 := by
                rw [e.sum_sq_norm_inner_right u₀]
            _ = ∑ i : Fin n, lam kIdx ^ 2 * ‖⟪e i, u₀⟫_ℂ‖ ^ 2 := Finset.mul_sum _ _ _
            _ ≤ ∑ i : Fin n, lam i ^ 2 * ‖⟪e i, u₀⟫_ℂ‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                rcases lt_or_ge i kIdx with hi_lt | hi_ge
                · simp [hu₀_orth i hi_lt]
                · exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (hlam_nn kIdx) (hlam_mono hi_ge) 2) (sq_nonneg _)
            _ = ‖L u₀‖ ^ 2 := (hL_sq u₀).symm
        have hlam_le_Lu₀ : lam kIdx ≤ ‖L u₀‖ := by
          rw [← Real.sqrt_sq (hlam_nn kIdx), ← Real.sqrt_sq (norm_nonneg (L u₀))]
          exact Real.sqrt_le_sqrt hlam_sq_le
        have hlam_le_sup : lam kIdx ≤ planeSupGauge (dirSupportGauge Ω z) V :=
          hlam_le_Lu₀.trans ((hL_equiv u₀).1.trans
            (le_planeSupGauge_of_continuous hq_cont hu₀V hu₀1))
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_left hlam_le_sup hv_pos.le
    · -- Upper bound: `truncDirGauge Ω k z v ≤ √2 * n * Nk v`.
      let b_lo : Fin k → Cn n := e ∘ Fin.castLE hkn
      let Ek : Submodule ℂ (Cn n) := Submodule.span ℂ (Set.range b_lo)
      have hfinEk : Module.finrank ℂ Ek = k := by
        rw [finrank_span_eq_card
          (e.orthonormal.linearIndependent.comp (Fin.castLE hkn) (Fin.castLE_injective hkn)),
          Fintype.card_fin]
      have hEk_rate : ∀ w ∈ Ek, ‖L w‖ ≤ lam kIdx * ‖w‖ := by
        intro w hwEk
        have hw_orth : ∀ i : Fin n, kIdx < i → ⟪e i, w⟫_ℂ = 0 := by
          intro i hi
          have hEk_le : Ek ≤ LinearMap.ker (innerSL ℂ (e i)).toLinearMap := by
            refine Submodule.span_le.mpr ?_
            rintro _ ⟨j, rfl⟩
            change ⟪e i, b_lo j⟫_ℂ = 0
            refine e.orthonormal.2 ?_
            intro heq_idx
            have : i.1 = j.1 := congrArg Fin.val heq_idx
            have hi_gt : k - 1 < i.1 := hi
            omega
          exact hEk_le hwEk
        have hsq : ‖L w‖ ^ 2 ≤ (lam kIdx * ‖w‖) ^ 2 := by
          calc ‖L w‖ ^ 2
              = ∑ i : Fin n, lam i ^ 2 * ‖⟪e i, w⟫_ℂ‖ ^ 2 := hL_sq w
            _ ≤ ∑ i : Fin n, lam kIdx ^ 2 * ‖⟪e i, w⟫_ℂ‖ ^ 2 := by
                refine Finset.sum_le_sum fun i _ => ?_
                rcases le_or_gt i kIdx with hi_le | hi_gt
                · exact mul_le_mul_of_nonneg_right
                    (pow_le_pow_left₀ (hlam_nn i) (hlam_mono hi_le) 2) (sq_nonneg _)
                · simp [hw_orth i hi_gt]
            _ = lam kIdx ^ 2 * ∑ i : Fin n, ‖⟪e i, w⟫_ℂ‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            _ = (lam kIdx * ‖w‖) ^ 2 := by rw [e.sum_sq_norm_inner_right w, mul_pow]
        have hnn : 0 ≤ lam kIdx * ‖w‖ := mul_nonneg (hlam_nn kIdx) (norm_nonneg w)
        rw [← Real.sqrt_sq (norm_nonneg (L w)), ← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt hsq
      -- Intersect `Ek` with `(ℂ • vhat)ᗮ`.
      let φ : Ek →ₗ[ℂ] ℂ := (innerSL ℂ vhat).toLinearMap.comp Ek.subtype
      have hrk := LinearMap.finrank_range_add_finrank_ker φ
      have hrange_le : Module.finrank ℂ (LinearMap.range φ) ≤ 1 := by
        simpa using Submodule.finrank_le (LinearMap.range φ)
      let K₀ : Submodule ℂ (Cn n) := (LinearMap.ker φ).map Ek.subtype
      have hfinK₀ : k - 1 ≤ Module.finrank ℂ K₀ := by
        have hmap : Module.finrank ℂ K₀ = Module.finrank ℂ (LinearMap.ker φ) :=
          Submodule.finrank_map_subtype_eq Ek (LinearMap.ker φ)
        rw [hmap]
        rw [hfinEk] at hrk
        omega
      obtain ⟨W, hWK₀, hfinW⟩ := exists_submodule_le_finrank_eq K₀ (k - 1) hfinK₀
      have hvhat_not_W : vhat ∉ W := by
        intro hvW
        rcases hWK₀ hvW with ⟨x, hxker, hval⟩
        have hx0 : ⟪vhat, (x : Cn n)⟫_ℂ = 0 := hxker
        change (x : Cn n) = vhat at hval
        rw [hval, inner_self_eq_norm_sq_to_K, hvhat_norm] at hx0
        norm_num at hx0
      let V : Submodule ℂ (Cn n) := W ⊔ Submodule.span ℂ {vhat}
      have hfinV : Module.finrank ℂ V = k := by
        rw [Submodule.finrank_sup_span_singleton hvhat_not_W, hfinW]
        omega
      have hvV : v ∈ V := by
        rw [hv_eq]
        exact Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      let Mv : ℝ := max ‖L vhat‖ (lam kIdx)
      have hMv_nn : 0 ≤ Mv := (norm_nonneg _).trans (le_max_left _ _)
      have hsup_V : planeSupGauge (dirSupportGauge Ω z) V ≤ Real.sqrt 2 * (n : ℝ) * Mv := by
        refine planeSupGauge_le (hfinV ▸ hk1) fun u huV hu1 => ?_
        obtain ⟨w, hwW, y, hy_span, rfl⟩ := Submodule.mem_sup.mp huV
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy_span
        rcases hWK₀ hwW with ⟨x, hxker, rfl⟩
        have hw_orth : ⟪a • vhat, (x : Cn n)⟫_ℂ = 0 := by
          have hx0 : ⟪vhat, (x : Cn n)⟫_ℂ = 0 := hxker
          rw [inner_smul_left, hx0, mul_zero]
        have hpyth : ‖(x : Cn n)‖ ^ 2 + ‖a‖ ^ 2 = 1 := by
          change ‖(x : Cn n) + a • vhat‖ = 1 at hu1
          have horth' : ⟪(x : Cn n), a • vhat⟫_ℂ = 0 := by
            rw [← inner_conj_symm (x : Cn n) (a • vhat), hw_orth, map_zero]
          have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (x : Cn n) (a • vhat) horth'
          rw [hu1, mul_one, norm_smul, hvhat_norm, mul_one] at hadd
          rw [sq, sq]
          exact hadd.symm
        have hsum_aw : ‖(x : Cn n)‖ + ‖a‖ ≤ Real.sqrt 2 := by
          have hsq2 : (‖(x : Cn n)‖ + ‖a‖) ^ 2 ≤ 2 := by
            nlinarith [sq_nonneg (‖(x : Cn n)‖ - ‖a‖)]
          rw [← Real.sqrt_sq (add_nonneg (norm_nonneg _) (norm_nonneg _))]
          exact Real.sqrt_le_sqrt hsq2
        have hLu_le : ‖L ((x : Cn n) + a • vhat)‖ ≤ Real.sqrt 2 * Mv := by
          calc ‖L ((x : Cn n) + a • vhat)‖
              = ‖L (x : Cn n) + a • L vhat‖ := by rw [map_add, map_smul]
            _ ≤ ‖L (x : Cn n)‖ + ‖a • L vhat‖ := norm_add_le _ _
            _ = ‖L (x : Cn n)‖ + ‖a‖ * ‖L vhat‖ := by rw [norm_smul]
            _ ≤ lam kIdx * ‖(x : Cn n)‖ + ‖a‖ * ‖L vhat‖ :=
                add_le_add (hEk_rate (x : Cn n) x.2) le_rfl
            _ ≤ Mv * ‖(x : Cn n)‖ + ‖a‖ * Mv :=
                add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
                  (mul_le_mul_of_nonneg_left (le_max_left _ _) (norm_nonneg _))
            _ = (‖(x : Cn n)‖ + ‖a‖) * Mv := by ring
            _ ≤ Real.sqrt 2 * Mv := mul_le_mul_of_nonneg_right hsum_aw hMv_nn
        calc dirSupportGauge Ω z ((x : Cn n) + a • vhat)
            ≤ (n : ℝ) * ‖L ((x : Cn n) + a • vhat)‖ := (hL_equiv _).2
          _ ≤ (n : ℝ) * (Real.sqrt 2 * Mv) :=
              mul_le_mul_of_nonneg_left hLu_le (Nat.cast_nonneg n)
          _ = Real.sqrt 2 * (n : ℝ) * Mv := by ring
      have hvMv : ‖v‖ * Mv = Nk v := by
        dsimp [Mv, Nk]
        rw [mul_max_of_nonneg _ _ hv_pos.le, ← hL_v, mul_comm ‖v‖ (lam kIdx)]
      calc truncDirGauge Ω k z v
          ≤ ‖v‖ * planeSupGauge (dirSupportGauge Ω z) V :=
            truncDirGauge_le_of_plane hb hD hs hk1 hz hv hfinV hvV
        _ ≤ ‖v‖ * (Real.sqrt 2 * (n : ℝ) * Mv) :=
            mul_le_mul_of_nonneg_left hsup_V hv_pos.le
        _ = Real.sqrt 2 * (n : ℝ) * (‖v‖ * Mv) := by ring
        _ = Real.sqrt 2 * (n : ℝ) * Nk v := by rw [hvMv]

/-! ### 4. Rank-one linear plane transport for joint continuity (`lem_2_3_1`) -/

private lemma norm_unit_sub_unit_le {n : ℕ} {v v₀ : Cn n} (hv : v ≠ 0) (hv₀ : v₀ ≠ 0) :
    ‖((‖v‖ : ℂ)⁻¹) • v - ((‖v₀‖ : ℂ)⁻¹) • v₀‖ ≤ (2 / ‖v₀‖) * ‖v - v₀‖ := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
  set u : Cn n := ((‖v‖ : ℂ)⁻¹) • v
  set u₀ : Cn n := ((‖v₀‖ : ℂ)⁻¹) • v₀
  have hu_norm : ‖u‖ = 1 := by
    dsimp [u]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      inv_mul_cancel₀ hv_pos.ne']
  have hid : (‖v₀‖ : ℂ) • (u - u₀) = ((‖v₀‖ : ℂ) - (‖v‖ : ℂ)) • u + (v - v₀) := by
    have h1 : (‖v₀‖ : ℂ) • u₀ = v₀ := norm_smul_inv_norm_smul hv₀
    have h2 : (‖v‖ : ℂ) • u = v := norm_smul_inv_norm_smul hv
    rw [smul_sub, sub_smul, h1, h2]
    abel
  have hnorm_id : ‖v₀‖ * ‖u - u₀‖ ≤ 2 * ‖v - v₀‖ := by
    calc ‖v₀‖ * ‖u - u₀‖
        = ‖(‖v₀‖ : ℂ) • (u - u₀)‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hv₀_pos.le]
      _ = ‖((‖v₀‖ : ℂ) - (‖v‖ : ℂ)) • u + (v - v₀)‖ := by rw [hid]
      _ ≤ ‖((‖v₀‖ : ℂ) - (‖v‖ : ℂ)) • u‖ + ‖v - v₀‖ := norm_add_le _ _
      _ = |‖v₀‖ - ‖v‖| + ‖v - v₀‖ := by
            rw [norm_smul, hu_norm, mul_one, ← Complex.ofReal_sub, Complex.norm_real,
              Real.norm_eq_abs]
      _ ≤ ‖v - v₀‖ + ‖v - v₀‖ := by
            rw [abs_sub_comm]
            exact add_le_add (abs_norm_sub_norm_le v v₀) le_rfl
      _ = 2 * ‖v - v₀‖ := by ring
  rw [div_mul_eq_mul_div, le_div_iff₀ hv₀_pos, mul_comm]
  exact hnorm_id

/-- Rank-one perturbation `x ↦ x + ⟪a, x⟫_ℂ • (b - a)` sending a unit vector `a` to `b`. -/
private noncomputable def rankOneShift {n : ℕ} (a b : Cn n) : Cn n →ₗ[ℂ] Cn n :=
  LinearMap.id + (innerSL ℂ a).toLinearMap.smulRight (b - a)

private lemma rankOneShift_apply {n : ℕ} (a b x : Cn n) :
    rankOneShift a b x = x + ⟪a, x⟫_ℂ • (b - a) := rfl

private lemma rankOneShift_self {n : ℕ} {a : Cn n} (ha : ‖a‖ = 1) (b : Cn n) :
    rankOneShift a b a = b := by
  rw [rankOneShift_apply, inner_self_eq_norm_sq_to_K, ha]
  simp

private lemma rankOneShift_sub_self_norm_le {n : ℕ} {a : Cn n} (ha : ‖a‖ = 1) (b x : Cn n) :
    ‖rankOneShift a b x - x‖ ≤ ‖b - a‖ * ‖x‖ := by
  rw [rankOneShift_apply, add_sub_cancel_left, norm_smul]
  calc ‖⟪a, x⟫_ℂ‖ * ‖b - a‖
      ≤ (‖a‖ * ‖x‖) * ‖b - a‖ :=
        mul_le_mul_of_nonneg_right (norm_inner_le_norm a x) (norm_nonneg _)
    _ = ‖b - a‖ * ‖x‖ := by rw [ha]; ring

private lemma rankOneShift_injective {n : ℕ} {a b : Cn n} (ha : ‖a‖ = 1)
    (hba : ‖b - a‖ < 1 / 2) : Function.Injective (rankOneShift a b) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have htx : rankOneShift a b x = 0 := hx
  have hle := rankOneShift_sub_self_norm_le ha b x
  rw [htx, zero_sub, norm_neg] at hle
  have : ‖x‖ ≤ 0 := by nlinarith [norm_nonneg x]
  exact norm_le_zero_iff.mp this

private lemma finrank_map_rankOneShift {n : ℕ} {a b : Cn n} (ha : ‖a‖ = 1)
    (hba : ‖b - a‖ < 1 / 2) (V : Submodule ℂ (Cn n)) :
    Module.finrank ℂ (V.map (rankOneShift a b)) = Module.finrank ℂ V := by
  have hinj : Function.Injective ((rankOneShift a b).comp V.subtype) :=
    (rankOneShift_injective ha hba).comp Subtype.coe_injective
  have hmap_eq : V.map (rankOneShift a b) = LinearMap.range ((rankOneShift a b).comp V.subtype) := by
    ext w
    simp
  rw [hmap_eq, LinearMap.finrank_range_of_inj hinj]

/-- Every unit vector in `V.map (rankOneShift a b)` lies within `4 ‖b - a‖` of some unit vector
in `V`. -/
private lemma exists_unit_close_of_mem_map_rankOneShift {n : ℕ} {a b : Cn n}
    (ha : ‖a‖ = 1) (hba : ‖b - a‖ < 1 / 2) {V : Submodule ℂ (Cn n)} {w : Cn n}
    (hwV : w ∈ V.map (rankOneShift a b)) (hw1 : ‖w‖ = 1) :
    ∃ x ∈ V, ‖x‖ = 1 ∧ ‖w - x‖ ≤ 4 * ‖b - a‖ := by
  rcases Submodule.mem_map.mp hwV with ⟨x₀, hx₀V, hTx₀⟩
  have hx₀_ne : x₀ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hTx₀
    rw [← hTx₀, norm_zero] at hw1
    norm_num at hw1
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀_ne
  let x : Cn n := ((‖x₀‖ : ℂ)⁻¹) • x₀
  have hxV : x ∈ V := V.smul_mem _ hx₀V
  have hx1 : ‖x‖ = 1 := by
    dsimp [x]
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le,
      inv_mul_cancel₀ hx₀_pos.ne']
  have hTx_eq : rankOneShift a b x = ((‖x₀‖ : ℂ)⁻¹) • w := by
    dsimp [x]
    rw [map_smul, hTx₀]
  have hTx_norm : ‖rankOneShift a b x‖ = (‖x₀‖)⁻¹ := by
    rw [hTx_eq, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hx₀_pos.le,
      hw1, mul_one]
  have hw_eq : w = ((‖rankOneShift a b x‖ : ℂ)⁻¹) • rankOneShift a b x := by
    rw [hTx_norm, hTx_eq, smul_smul, Complex.ofReal_inv,
      inv_inv, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hx₀_pos.ne'), one_smul]
  have hdiff_le : ‖rankOneShift a b x - x‖ ≤ ‖b - a‖ := by
    simpa [hx1] using rankOneShift_sub_self_norm_le ha b x
  have hTx_ge_half : 1 / 2 ≤ ‖rankOneShift a b x‖ := by
    have htri : ‖x‖ - ‖rankOneShift a b x‖ ≤ ‖rankOneShift a b x - x‖ := by
      rw [norm_sub_rev]
      exact norm_sub_norm_le x (rankOneShift a b x)
    linarith
  have hTx_pos : 0 < ‖rankOneShift a b x‖ := by linarith
  have hid : (‖rankOneShift a b x‖ : ℂ) • (w - x) =
      ((1 : ℂ) - (‖rankOneShift a b x‖ : ℂ)) • x + (rankOneShift a b x - x) := by
    rw [smul_sub, hw_eq, smul_smul,
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hTx_pos.ne'), one_smul, sub_smul, one_smul]
    abel
  have hprod_le : ‖rankOneShift a b x‖ * ‖w - x‖ ≤ 2 * ‖b - a‖ := by
    calc ‖rankOneShift a b x‖ * ‖w - x‖
        = ‖(‖rankOneShift a b x‖ : ℂ) • (w - x)‖ := by
            rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hTx_pos.le]
      _ = ‖((1 : ℂ) - (‖rankOneShift a b x‖ : ℂ)) • x + (rankOneShift a b x - x)‖ := by rw [hid]
      _ ≤ ‖((1 : ℂ) - (‖rankOneShift a b x‖ : ℂ)) • x‖ + ‖rankOneShift a b x - x‖ :=
            norm_add_le _ _
      _ = |1 - ‖rankOneShift a b x‖| + ‖rankOneShift a b x - x‖ := by
            rw [norm_smul, hx1, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_sub,
              Complex.norm_real, Real.norm_eq_abs]
      _ ≤ ‖rankOneShift a b x - x‖ + ‖rankOneShift a b x - x‖ := by
            have h1 : |1 - ‖rankOneShift a b x‖| = |‖rankOneShift a b x‖ - ‖x‖| := by
              rw [hx1, abs_sub_comm]
            rw [h1]
            exact add_le_add (abs_norm_sub_norm_le _ _) le_rfl
      _ ≤ ‖b - a‖ + ‖b - a‖ := add_le_add hdiff_le hdiff_le
      _ = 2 * ‖b - a‖ := by ring
  refine ⟨x, hxV, hx1, ?_⟩
  nlinarith [norm_nonneg (w - x)]

/-! ### 5. Proof of Lemma 2.3 (`lem_2_3_1`, `lem_2_3_2`, `lem_2_3`) -/

/-- Part 1 of Lemma 2.3: under the hypotheses of Lemma 2.1, each truncated directional gauge
`q^{(k)}_Ω` (`1 ≤ k ≤ n`) is jointly continuous on `Ω × ℂⁿ`. -/
theorem lem_2_3_1 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hD : IsDomain Ω) (hs : HasComplexSupports Ω) (k : ℕ) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ContinuousOn (fun p : Cn n × Cn n => truncDirGauge Ω k p.1 p.2) (Ω ×ˢ Set.univ) := by
  have hn : 1 ≤ n := hk1.trans hkn
  intro ⟨z₀, v₀⟩ hp
  have hz₀ : z₀ ∈ Ω := hp.1
  refine ContinuousAt.continuousWithinAt ?_
  rw [Metric.continuousAt_iff]
  intro ε hε
  rcases eq_or_ne v₀ 0 with rfl | hv₀
  · -- Continuity at `(z₀, 0)` from `0 ≤ truncDirGauge Ω k z v ≤ ‖v‖ / bdist Ω z`.
    set δ₀ := bdist Ω z₀
    have hδ₀_pos : 0 < δ₀ := bdist_pos_of_isBounded hn hD.isOpen hb hz₀
    let η : ℝ := min (δ₀ / 2) (ε * δ₀ / 4)
    have hη_pos : 0 < η := lt_min (half_pos hδ₀_pos) (by positivity)
    refine ⟨η, hη_pos, ?_⟩
    rintro ⟨z, v⟩ hp_dist
    rw [Prod.dist_eq, max_lt_iff] at hp_dist
    rcases hp_dist with ⟨hz_dist, hv_dist⟩
    have hz_half : dist z z₀ < δ₀ / 2 := hz_dist.trans_le (min_le_left _ _)
    have hz_mem : z ∈ Ω :=
      ball_bdist_subset_of_isOpen hD.isOpen hz₀ (hz_half.trans (half_lt_self hδ₀_pos))
    have hbd_half : δ₀ / 2 ≤ bdist Ω z := by
      have hlip := abs_bdist_sub_bdist_le Ω z z₀
      linarith [(abs_le.mp hlip).1]
    have hv_norm : ‖v‖ < ε * δ₀ / 4 := by
      simpa [dist_zero_right] using hv_dist.trans_le (min_le_right _ _)
    have hdiv_eq : (ε * δ₀ / 4) / (δ₀ / 2) = ε / 2 := by
      rw [div_eq_iff (half_pos hδ₀_pos).ne']
      ring
    have hgauge_lt : truncDirGauge Ω k z v < ε := by
      calc truncDirGauge Ω k z v
          ≤ ‖v‖ / bdist Ω z := truncDirGauge_le_div_bdist hD.isOpen hb hk1 hkn hz_mem v
        _ ≤ ‖v‖ / (δ₀ / 2) :=
            div_le_div_of_nonneg_left (norm_nonneg v) (half_pos hδ₀_pos) hbd_half
        _ < (ε * δ₀ / 4) / (δ₀ / 2) := div_lt_div_of_pos_right hv_norm (half_pos hδ₀_pos)
        _ = ε / 2 := hdiv_eq
        _ < ε := half_lt_self hε
    rw [truncDirGauge_zero, Real.dist_eq, sub_zero,
      abs_of_nonneg (truncDirGauge_nonneg Ω k z v)]
    exact hgauge_lt
  · -- Continuity at `(z₀, v₀)` with `v₀ ≠ 0`.
    have hv₀_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀
    set q₀ := truncDirGauge Ω k z₀ v₀
    set δ₀ := bdist Ω z₀
    have hδ₀_pos : 0 < δ₀ := bdist_pos_of_isBounded hn hD.isOpen hb hz₀
    let r₀ : ℝ := δ₀ / 2
    have hr₀_pos : 0 < r₀ := half_pos hδ₀_pos
    have hcb_sub : Metric.closedBall z₀ r₀ ⊆ Ω :=
      (Metric.closedBall_subset_ball (half_lt_self hδ₀_pos)).trans
        (ball_bdist_subset_of_isOpen hD.isOpen hz₀)
    let M : ℝ := max 1 (1 / r₀)
    have hM_pos : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
    have hsup_le_M : ∀ z' ∈ Metric.closedBall z₀ r₀, ∀ W : Submodule ℂ (Cn n),
        Module.finrank ℂ W = k → planeSupGauge (dirSupportGauge Ω z') W ≤ M := by
      intro z' hz' W hfinW
      have hz'_mem : z' ∈ Ω := hcb_sub hz'
      have hbd_z' : r₀ ≤ bdist Ω z' := by
        have hlip := abs_bdist_sub_bdist_le Ω z' z₀
        have hz'_le : dist z' z₀ ≤ r₀ := Metric.mem_closedBall.mp hz'
        dsimp [r₀] at hz'_le ⊢
        linarith [(abs_le.mp hlip).1]
      refine planeSupGauge_le (hfinW ▸ hk1) fun u _ hu1 => ?_
      have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (hu1 ▸ one_ne_zero)
      calc dirSupportGauge Ω z' u
          = 1 / dirRadius Ω z' u := by rw [dirSupportGauge, hu1]
        _ ≤ 1 / bdist Ω z' :=
            div_le_div_of_nonneg_left zero_le_one (hr₀_pos.trans_le hbd_z')
              (bdist_le_dirRadius hD.isOpen hb hz'_mem hu_ne)
        _ ≤ 1 / r₀ := div_le_div_of_nonneg_left zero_le_one hr₀_pos hbd_z'
        _ ≤ M := le_max_right _ _
    -- Uniform continuity of `dirSupportGauge Ω` on `closedBall z₀ r₀ ×ˢ closedBall 0 1`.
    let K : Set (Cn n × Cn n) := Metric.closedBall z₀ r₀ ×ˢ Metric.closedBall (0 : Cn n) 1
    have hK_comp : IsCompact K :=
      (isCompact_closedBall z₀ r₀).prod (isCompact_closedBall (0 : Cn n) 1)
    have hK_sub : K ⊆ Ω ×ˢ Set.univ :=
      Set.prod_mono hcb_sub (Set.subset_univ _)
    have huc : UniformContinuousOn (fun p : Cn n × Cn n => dirSupportGauge Ω p.1 p.2) K :=
      hK_comp.uniformContinuousOn_of_continuous ((lem_2_1_3 Ω hb hD hs).mono hK_sub)
    let ε₁ : ℝ := ε / (8 * (‖v₀‖ + 1))
    have hε₁_pos : 0 < ε₁ := by dsimp [ε₁]; positivity
    obtain ⟨η_uc, hη_uc_pos, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp huc ε₁ hε₁_pos
    -- Master plane-perturbation step on `K`.
    have hplane_shift : ∀ {z₁ z₂ : Cn n}, z₁ ∈ Metric.closedBall z₀ r₀ →
        z₂ ∈ Metric.closedBall z₀ r₀ → dist z₁ z₂ < η_uc →
        ∀ {a b : Cn n}, ‖a‖ = 1 → ‖b - a‖ < min (1 / 2) (η_uc / 4) →
        ∀ W : Submodule ℂ (Cn n), Module.finrank ℂ W = k →
          planeSupGauge (dirSupportGauge Ω z₁) (W.map (rankOneShift a b)) ≤
            planeSupGauge (dirSupportGauge Ω z₂) W + ε₁ := by
      intro z₁ z₂ hz₁ hz₂ hdist_z a b ha hba W hfinW
      have hba_half : ‖b - a‖ < 1 / 2 := hba.trans_le (min_le_left _ _)
      have hba_uc : 4 * ‖b - a‖ < η_uc := by
        have := hba.trans_le (min_le_right _ _)
        linarith
      have hfin_map : Module.finrank ℂ (W.map (rankOneShift a b)) = k := by
        rw [finrank_map_rankOneShift ha hba_half, hfinW]
      refine planeSupGauge_le (hfin_map ▸ hk1) fun w hw_map hw1 => ?_
      obtain ⟨x, hxW, hx1, hwx⟩ := exists_unit_close_of_mem_map_rankOneShift ha hba_half hw_map hw1
      have hp₁_K : (z₁, w) ∈ K := ⟨hz₁, by simp [Metric.mem_closedBall, hw1]⟩
      have hp₂_K : (z₂, x) ∈ K := ⟨hz₂, by simp [Metric.mem_closedBall, hx1]⟩
      have hp_dist : dist (z₁, w) (z₂, x) < η_uc := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨hdist_z, (dist_eq_norm w x).trans_lt (hwx.trans_lt hba_uc)⟩
      have hq_close : dirSupportGauge Ω z₁ w - dirSupportGauge Ω z₂ x < ε₁ := by
        have hd := hη_uc (z₁, w) hp₁_K (z₂, x) hp₂_K hp_dist
        rw [Real.dist_eq] at hd
        linarith [(abs_lt.mp hd).2]
      have hx_sup : dirSupportGauge Ω z₂ x ≤ planeSupGauge (dirSupportGauge Ω z₂) W :=
        le_planeSupGauge_of_continuous (continuous_dirSupportGauge_at hb hD hs (hcb_sub hz₂)) hxW hx1
      linarith
    -- Choose an almost-optimal `k`-plane `V₀` at `(z₀, v₀)`.
    obtain ⟨V₀, hfinV₀, hv₀V₀, hV₀_opt⟩ :
        ∃ V₀ : Submodule ℂ (Cn n), Module.finrank ℂ V₀ = k ∧ v₀ ∈ V₀ ∧
          ‖v₀‖ * planeSupGauge (dirSupportGauge Ω z₀) V₀ < q₀ + ε / 4 := by
      by_contra! hall
      have hle := le_truncDirGauge_of_forall_plane hb hD hs hk1 hkn hz₀ hv₀ hall
      linarith
    -- Combine all radius requirements into `η > 0`.
    let η_dir : ℝ := min (1 / 2) (η_uc / 4)
    have hη_dir_pos : 0 < η_dir := lt_min (by norm_num) (by positivity)
    let η_z : ℝ := min r₀ η_uc
    have hη_z_pos : 0 < η_z := lt_min hr₀_pos hη_uc_pos
    let η_v : ℝ := min (min 1 (‖v₀‖ / 2)) (min (ε / (4 * M)) ((‖v₀‖ / 2) * η_dir))
    have hη_v_pos : 0 < η_v :=
      lt_min (lt_min zero_lt_one (half_pos hv₀_pos))
        (lt_min (by positivity) (mul_pos (half_pos hv₀_pos) hη_dir_pos))
    let η : ℝ := min η_z η_v
    have hη_pos : 0 < η := lt_min hη_z_pos hη_v_pos
    refine ⟨η, hη_pos, ?_⟩
    rintro ⟨z, v⟩ hp_dist
    rw [Prod.dist_eq, max_lt_iff] at hp_dist
    rcases hp_dist with ⟨hz_dist, hv_dist⟩
    have hz_ηz : dist z z₀ < η_z := hz_dist.trans_le (min_le_left _ _)
    have hv_ηv : dist v v₀ < η_v := hv_dist.trans_le (min_le_right _ _)
    have hz_cb : z ∈ Metric.closedBall z₀ r₀ :=
      Metric.mem_closedBall.mpr (hz_ηz.le.trans (min_le_left _ _))
    have hz₀_cb : z₀ ∈ Metric.closedBall z₀ r₀ := Metric.mem_closedBall_self hr₀_pos.le
    have hz_mem : z ∈ Ω := hcb_sub hz_cb
    have hz_uc : dist z z₀ < η_uc := hz_ηz.trans_le (min_le_right _ _)
    have hv_lt_one : ‖v - v₀‖ < 1 := by
      rw [← dist_eq_norm]
      exact hv_ηv.trans_le ((min_le_left _ _).trans (min_le_left _ _))
    have hv_lt_half : ‖v - v₀‖ < ‖v₀‖ / 2 := by
      rw [← dist_eq_norm]
      exact hv_ηv.trans_le ((min_le_left _ _).trans (min_le_right _ _))
    have hv_lt_εM : ‖v - v₀‖ < ε / (4 * M) := by
      rw [← dist_eq_norm]
      exact hv_ηv.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hv_lt_dir : ‖v - v₀‖ < (‖v₀‖ / 2) * η_dir := by
      rw [← dist_eq_norm]
      exact hv_ηv.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    have hv_pos : 0 < ‖v‖ := by
      have htri : ‖v₀‖ - ‖v‖ ≤ ‖v - v₀‖ := by
        rw [norm_sub_rev]
        exact norm_sub_norm_le v₀ v
      linarith
    have hv_ne : v ≠ 0 := norm_ne_zero_iff.mp hv_pos.ne'
    have hv_le_v₀1 : ‖v‖ ≤ ‖v₀‖ + 1 := by
      have htri : ‖v‖ - ‖v₀‖ ≤ ‖v - v₀‖ := norm_sub_norm_le v v₀
      linarith
    -- Unit directions `u₀ = v₀ / ‖v₀‖` and `u = v / ‖v‖`.
    let u₀ : Cn n := ((‖v₀‖ : ℂ)⁻¹) • v₀
    let u : Cn n := ((‖v‖ : ℂ)⁻¹) • v
    have hu₀1 : ‖u₀‖ = 1 := by
      dsimp [u₀]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv₀_pos.le,
        inv_mul_cancel₀ hv₀_pos.ne']
    have hu1 : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
        inv_mul_cancel₀ hv_pos.ne']
    have hu_diff : ‖u - u₀‖ < η_dir := by
      have hle := norm_unit_sub_unit_le hv_ne hv₀
      have hprod : (2 / ‖v₀‖) * ((‖v₀‖ / 2) * η_dir) = η_dir := by
        field_simp [hv₀_pos.ne']
      calc ‖u - u₀‖
          ≤ (2 / ‖v₀‖) * ‖v - v₀‖ := hle
        _ < (2 / ‖v₀‖) * ((‖v₀‖ / 2) * η_dir) :=
            mul_lt_mul_of_pos_left hv_lt_dir (div_pos two_pos hv₀_pos)
        _ = η_dir := hprod
    have hε₁_mul : (‖v₀‖ + 1) * ε₁ = ε / 8 := by
      dsimp [ε₁]
      have hpos : (‖v₀‖ + 1) ≠ 0 := by positivity
      field_simp [hpos]
    -- 1. Upper semicontinuity: `truncDirGauge Ω k z v < q₀ + ε`.
    have hhi : truncDirGauge Ω k z v < q₀ + ε := by
      let V₁ : Submodule ℂ (Cn n) := V₀.map (rankOneShift u₀ u)
      have hfinV₁ : Module.finrank ℂ V₁ = k := by
        rw [finrank_map_rankOneShift hu₀1 (hu_diff.trans_le (min_le_left _ _)), hfinV₀]
      have hvV₁ : v ∈ V₁ := by
        have hu₀V₀ : u₀ ∈ V₀ := V₀.smul_mem _ hv₀V₀
        have huV₁ : u ∈ V₁ := ⟨u₀, hu₀V₀, rankOneShift_self hu₀1 u⟩
        have hv_eq : v = (‖v‖ : ℂ) • u := (norm_smul_inv_norm_smul hv_ne).symm
        rw [hv_eq]
        exact V₁.smul_mem _ huV₁
      have hshift := hplane_shift hz_cb hz₀_cb hz_uc hu₀1 hu_diff V₀ hfinV₀
      set P₀ := planeSupGauge (dirSupportGauge Ω z₀) V₀
      have hP₀_nn : 0 ≤ P₀ := planeSupGauge_dirSupportGauge_nonneg hb hD hs hz₀ (hfinV₀ ▸ hk1)
      have hP₀_M : P₀ ≤ M := hsup_le_M z₀ hz₀_cb V₀ hfinV₀
      have hterm_diff : (‖v‖ - ‖v₀‖) * P₀ ≤ ε / 4 := by
        have habs : |‖v‖ - ‖v₀‖| < ε / (4 * M) :=
          (abs_norm_sub_norm_le v v₀).trans_lt hv_lt_εM
        calc (‖v‖ - ‖v₀‖) * P₀
            ≤ |‖v‖ - ‖v₀‖| * P₀ := mul_le_mul_of_nonneg_right (le_abs_self _) hP₀_nn
          _ ≤ (ε / (4 * M)) * M :=
              mul_le_mul habs.le hP₀_M hP₀_nn (by positivity)
          _ = ε / 4 := by
              have hM_ne : M ≠ 0 := hM_pos.ne'
              field_simp [hM_ne]
      have hterm_ε₁ : ‖v‖ * ε₁ ≤ ε / 8 := by
        calc ‖v‖ * ε₁ ≤ (‖v₀‖ + 1) * ε₁ := mul_le_mul_of_nonneg_right hv_le_v₀1 hε₁_pos.le
          _ = ε / 8 := hε₁_mul
      have hle_z : truncDirGauge Ω k z v ≤ ‖v‖ * (P₀ + ε₁) :=
        (truncDirGauge_le_of_plane hb hD hs hk1 hz_mem hv_ne hfinV₁ hvV₁).trans
          (mul_le_mul_of_nonneg_left hshift hv_pos.le)
      have hexpand : ‖v‖ * (P₀ + ε₁) = ‖v₀‖ * P₀ + (‖v‖ - ‖v₀‖) * P₀ + ‖v‖ * ε₁ := by ring
      linarith
    -- 2. Lower semicontinuity: `q₀ - ε < truncDirGauge Ω k z v`.
    have hlo : q₀ - ε < truncDirGauge Ω k z v := by
      suffices hle_lo : q₀ - ε / 2 ≤ truncDirGauge Ω k z v by linarith
      refine le_truncDirGauge_of_forall_plane hb hD hs hk1 hkn hz_mem hv_ne fun W hfinW hvW => ?_
      have hu₀_sub_u : ‖u₀ - u‖ < η_dir := by rwa [norm_sub_rev]
      have hz₀_z_uc : dist z₀ z < η_uc := by rwa [dist_comm]
      let W₀ : Submodule ℂ (Cn n) := W.map (rankOneShift u u₀)
      have hfinW₀ : Module.finrank ℂ W₀ = k := by
        rw [finrank_map_rankOneShift hu1 (hu₀_sub_u.trans_le (min_le_left _ _)), hfinW]
      have hv₀W₀ : v₀ ∈ W₀ := by
        have huW : u ∈ W := W.smul_mem _ hvW
        have hu₀W₀ : u₀ ∈ W₀ := ⟨u, huW, rankOneShift_self hu1 u₀⟩
        have hv₀_eq : v₀ = (‖v₀‖ : ℂ) • u₀ := (norm_smul_inv_norm_smul hv₀).symm
        rw [hv₀_eq]
        exact W₀.smul_mem _ hu₀W₀
      have hshift := hplane_shift hz₀_cb hz_cb hz₀_z_uc hu1 hu₀_sub_u W hfinW
      set P := planeSupGauge (dirSupportGauge Ω z) W
      have hP_nn : 0 ≤ P := planeSupGauge_dirSupportGauge_nonneg hb hD hs hz_mem (hfinW ▸ hk1)
      have hP_M : P ≤ M := hsup_le_M z hz_cb W hfinW
      have hq₀_le : q₀ ≤ ‖v₀‖ * (P + ε₁) :=
        (truncDirGauge_le_of_plane hb hD hs hk1 hz₀ hv₀ hfinW₀ hv₀W₀).trans
          (mul_le_mul_of_nonneg_left hshift hv₀_pos.le)
      have hterm_diff : (‖v₀‖ - ‖v‖) * P ≤ ε / 4 := by
        have habs : |‖v₀‖ - ‖v‖| < ε / (4 * M) := by
          rw [abs_sub_comm]
          exact (abs_norm_sub_norm_le v v₀).trans_lt hv_lt_εM
        calc (‖v₀‖ - ‖v‖) * P
            ≤ |‖v₀‖ - ‖v‖| * P := mul_le_mul_of_nonneg_right (le_abs_self _) hP_nn
          _ ≤ (ε / (4 * M)) * M :=
              mul_le_mul habs.le hP_M hP_nn (by positivity)
          _ = ε / 4 := by
              have hM_ne : M ≠ 0 := hM_pos.ne'
              field_simp [hM_ne]
      have hterm_ε₁ : ‖v₀‖ * ε₁ ≤ ε / 8 := by
        calc ‖v₀‖ * ε₁ ≤ (‖v₀‖ + 1) * ε₁ :=
              mul_le_mul_of_nonneg_right (by linarith) hε₁_pos.le
          _ = ε / 8 := hε₁_mul
      have hexpand : ‖v₀‖ * (P + ε₁) = ‖v‖ * P + (‖v₀‖ - ‖v‖) * P + ‖v₀‖ * ε₁ := by ring
      linarith
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩

/-- Part 2 of Lemma 2.3 (paper, (2.8)): there is a dimensional constant `J_n ≥ 1`, chosen after `n`
and before `Ω`, `k`, `z`, `u`, `v`, such that under the hypotheses of Lemma 2.1,
`q^{(k)}_Ω(z; u + v) ≤ J_n (q^{(k)}_Ω(z; u) + q^{(k)}_Ω(z; v))` for all `1 ≤ k ≤ n`, `z ∈ Ω`, and
`u, v ∈ ℂⁿ`. -/
theorem lem_2_3_2 (n : ℕ) :
    ∃ J_n : ℝ, 1 ≤ J_n ∧
      ∀ (Ω : Set (Cn n)), Bornology.IsBounded Ω → IsDomain Ω → HasComplexSupports Ω →
        ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ z ∈ Ω, ∀ u v : Cn n,
          truncDirGauge Ω k z (u + v) ≤
            J_n * (truncDirGauge Ω k z u + truncDirGauge Ω k z v) := by
  let J_n : ℝ := max 1 (Real.sqrt 2 * (n : ℝ))
  refine ⟨J_n, le_max_left _ _, ?_⟩
  intro Ω hb hD hs k hk1 hkn z hz u v
  have hn : 1 ≤ n := hk1.trans hkn
  obtain ⟨L, hL_equiv⟩ := exists_hermitian_map_equiv hn hb hD hs hz
  obtain ⟨e, lam, hlam_nn, hlam_mono, hL_sq⟩ := exists_principal_axes L
  let kIdx : Fin n := ⟨k - 1, by omega⟩
  let Nk : Cn n → ℝ := fun x => max ‖L x‖ (lam kIdx * ‖x‖)
  have hNk_nn : ∀ x : Cn n, 0 ≤ Nk x := fun x => (norm_nonneg _).trans (le_max_left _ _)
  have hNk_add : Nk (u + v) ≤ Nk u + Nk v := by
    refine max_le ?_ ?_
    · calc ‖L (u + v)‖
          = ‖L u + L v‖ := by rw [map_add]
        _ ≤ ‖L u‖ + ‖L v‖ := norm_add_le _ _
        _ ≤ Nk u + Nk v := add_le_add (le_max_left _ _) (le_max_left _ _)
    · calc lam kIdx * ‖u + v‖
          ≤ lam kIdx * (‖u‖ + ‖v‖) :=
            mul_le_mul_of_nonneg_left (norm_add_le u v) (hlam_nn kIdx)
        _ = lam kIdx * ‖u‖ + lam kIdx * ‖v‖ := mul_add _ _ _
        _ ≤ Nk u + Nk v := add_le_add (le_max_right _ _) (le_max_right _ _)
  have h_uv := (truncDirGauge_equiv_Nk hb hD hs hk1 hkn hz L hL_equiv e lam hlam_nn hlam_mono hL_sq
    (u + v)).2
  have h_u := (truncDirGauge_equiv_Nk hb hD hs hk1 hkn hz L hL_equiv e lam hlam_nn hlam_mono hL_sq
    u).1
  have h_v := (truncDirGauge_equiv_Nk hb hD hs hk1 hkn hz L hL_equiv e lam hlam_nn hlam_mono hL_sq
    v).1
  have hJ_ge_zero : 0 ≤ J_n := zero_le_one.trans (le_max_left _ _)
  calc truncDirGauge Ω k z (u + v)
      ≤ Real.sqrt 2 * (n : ℝ) * Nk (u + v) := h_uv
    _ ≤ J_n * Nk (u + v) := mul_le_mul_of_nonneg_right (le_max_right _ _) (hNk_nn (u + v))
    _ ≤ J_n * (Nk u + Nk v) := mul_le_mul_of_nonneg_left hNk_add hJ_ge_zero
    _ ≤ J_n * (truncDirGauge Ω k z u + truncDirGauge Ω k z v) :=
        mul_le_mul_of_nonneg_left (add_le_add h_u h_v) hJ_ge_zero

/-- [lem:quasitriangle] **Lemma 2.3.** Under the hypotheses of Lemma 2.1 (`Bornology.IsBounded Ω`,
`IsDomain Ω`, `HasComplexSupports Ω`), the gauges `q^{(k)}_Ω` (`1 ≤ k ≤ n`) are continuous on
`Ω × ℂⁿ`, and there is `J_n ≥ 1`, depending only on `n` (encoded by quantifying `J_n` immediately
after `n` and before `Ω`, `k`, `z`, `u`, `v`), such that
`q^{(k)}_Ω(z; u + v) ≤ J_n (q^{(k)}_Ω(z; u) + q^{(k)}_Ω(z; v))` for all `z ∈ Ω`, `u, v ∈ ℂⁿ`, and
`1 ≤ k ≤ n`. -/
theorem lem_2_3 (n : ℕ) :
    (∀ (Ω : Set (Cn n)), Bornology.IsBounded Ω → IsDomain Ω → HasComplexSupports Ω →
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        ContinuousOn (fun p : Cn n × Cn n => truncDirGauge Ω k p.1 p.2) (Ω ×ˢ Set.univ)) ∧
    (∃ J_n : ℝ, 1 ≤ J_n ∧
      ∀ (Ω : Set (Cn n)), Bornology.IsBounded Ω → IsDomain Ω → HasComplexSupports Ω →
        ∀ k : ℕ, 1 ≤ k → k ≤ n → ∀ z ∈ Ω, ∀ u v : Cn n,
          truncDirGauge Ω k z (u + v) ≤
            J_n * (truncDirGauge Ω k z u + truncDirGauge Ω k z v)) :=
  ⟨fun Ω hb hD hs k hk1 hkn => lem_2_3_1 Ω hb hD hs k hk1 hkn, lem_2_3_2 n⟩

end CConvexGromov.Paper
