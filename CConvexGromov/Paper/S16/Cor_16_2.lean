import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Paper.S01.Thm_1_5
import CConvexGromov.Paper.S15.Prop_15_6

/-!
# Corollary 16.2: Directional Index and Attainment

Paper, §16.1, Corollary 16.2 (`[cor:index]`): for a bounded `ℂ`-convex domain `D ⋐ ℂⁿ` (`n ≥ 2`),
the directional index `α_dir(D)` satisfies `α_dir(D) ≤ 1/2`, every order `0 < s < α_dir(D)` gives a
zero-extension estimate `‖E₀u‖²_{H^s(ℝ²ⁿ)} ≤ C_s Q_D(u)` in every degree, attainment at
`α = α_dir(D) > 0` gives the logarithmic endpoint zero-extension estimate for every `b > 1/2`, and
when `D` is `m`-`ℂ`-convex for some `m`, `α_dir(D) = 1 / m_⋆^ℂ(D)`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Paper

private lemma le_one_div_of_le_one_div {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : b ≤ 1 / a) :
    a ≤ 1 / b := by
  rw [le_div_iff₀ hb]
  calc a * b = b * a := mul_comm a b
    _ ≤ (1 / a) * a := mul_le_mul_of_nonneg_right h ha.le
    _ = 1 := one_div_mul_cancel ha.ne'

private lemma one_div_le_of_one_div_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (h : 1 / a ≤ b) :
    1 / b ≤ a := by
  rw [div_le_iff₀ hb]
  calc (1 : ℝ) = (1 / a) * a := (one_div_mul_cancel ha.ne').symm
    _ ≤ b * a := mul_le_mul_of_nonneg_right h ha.le
    _ = a * b := mul_comm b a

private lemma mem_dirIndexSet_le_half {n : ℕ} (hn : 2 ≤ n) {D : Set (Cn n)}
    (hb : Bornology.IsBounded D) (hD : IsCConvex D) {α : ℝ}
    (hα : α ∈ {α : ℝ | 0 < α ∧ DirPowerBound (1 / α) D}) :
    α ≤ 1 / 2 := by
  rcases hα with ⟨hα_pos, hpow⟩
  exact le_one_div_of_le_one_div hα_pos zero_lt_two
    (prop_15_6 hn D hb hD.1 (1 / α) (one_div_pos.mpr hα_pos) hpow)

private lemma bddAbove_dirIndexSet {n : ℕ} (hn : 2 ≤ n) {D : Set (Cn n)}
    (hb : Bornology.IsBounded D) (hD : IsCConvex D) :
    BddAbove {α : ℝ | 0 < α ∧ DirPowerBound (1 / α) D} :=
  ⟨1 / 2, fun _ hα => mem_dirIndexSet_le_half hn hb hD hα⟩

/-- Corollary 16.2, part 1: on a bounded `ℂ`-convex domain `D ⋐ ℂⁿ` (`n ≥ 2`), the directional
index satisfies `dirIndex D ≤ 1 / 2`. -/
theorem cor_16_2_1 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsCConvex D) :
    dirIndex D ≤ 1 / 2 := by
  unfold dirIndex
  by_cases hS : ({α : ℝ | 0 < α ∧ DirPowerBound (1 / α) D}).Nonempty
  · exact csSup_le hS fun _ hα => mem_dirIndexSet_le_half hn hb hD hα
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Real.sSup_empty]
    norm_num

/-- Corollary 16.2, part 2: for every `0 < s < dirIndex D` and `0 ≤ q < n`, there exists
`C_s > 0` such that `‖E₀u‖²_{H^s(ℝ²ⁿ)} ≤ C_s Q_D(u)` (`ZeroExtensionEstimate D q s 0 C_s`) holds
for all `u ∈ 𝒱_{q+1}(D)`. -/
theorem cor_16_2_2 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsCConvex D) :
    ∀ s : ℝ, 0 < s → s < dirIndex D → ∀ q : ℕ, q < n →
      ∃ C_s : ℝ, 0 < C_s ∧ ZeroExtensionEstimate D q s 0 C_s := by
  intro s hs_pos hs_lt q hq
  unfold dirIndex at hs_lt
  set S : Set ℝ := {α : ℝ | 0 < α ∧ DirPowerBound (1 / α) D}
  have hS_ne : S.Nonempty := by
    by_contra h_empty
    rw [Set.not_nonempty_iff_eq_empty.mp h_empty, Real.sSup_empty] at hs_lt
    linarith
  obtain ⟨α, ⟨hα_pos, hpow⟩, hs_α⟩ := exists_lt_of_lt_csSup hS_ne hs_lt
  have hmc : IsMCConvex (1 / α) D := ⟨one_div_pos.mpr hα_pos, hb, hD, hpow⟩
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := thm_1_5_1 hn D (1 / α) hmc 1 (by norm_num)
  have h_ze_α : ZeroExtensionEstimate D q α 1 C₁ := by
    have hq1 := hC₁ q hq
    rwa [one_div_one_div] at hq1
  obtain ⟨M, hM_pos, hM⟩ := exists_sobolevNormSq_le_of_lt hs_α 0 1
  refine ⟨M * C₁, mul_pos hM_pos hC₁_pos, fun u hu => ?_⟩
  calc sobolevNormSq s 0 u
      ≤ ENNReal.ofReal M * sobolevNormSq α 1 u := hM u
    _ ≤ ENNReal.ofReal M * ENNReal.ofReal (C₁ * Qform D u) := by
        gcongr
        exact h_ze_α u hu
    _ = ENNReal.ofReal ((M * C₁) * Qform D u) := by
        rw [← ENNReal.ofReal_mul hM_pos.le, ← mul_assoc]

/-- Corollary 16.2, part 3 (attainment): if the supremum defining `dirIndex D` is attained at
`α = dirIndex D > 0` (`0 < dirIndex D` and `DirPowerBound (1 / dirIndex D) D`), then for every
`b > 1/2` and `0 ≤ q < n` there exists `C_b > 0` such that
`ZeroExtensionEstimate D q (dirIndex D) b C_b` holds. -/
theorem cor_16_2_3 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsCConvex D)
    (hpos : 0 < dirIndex D) (hatt : DirPowerBound (1 / dirIndex D) D) :
    ∀ b : ℝ, 1 / 2 < b → ∀ q : ℕ, q < n →
      ∃ C_b : ℝ, 0 < C_b ∧ ZeroExtensionEstimate D q (dirIndex D) b C_b := by
  intro b hb_gt q hq
  have hmc : IsMCConvex (1 / dirIndex D) D := ⟨one_div_pos.mpr hpos, hb, hD, hatt⟩
  obtain ⟨C_b, hC_pos, hC⟩ := thm_1_5_1 hn D (1 / dirIndex D) hmc b hb_gt
  refine ⟨C_b, hC_pos, ?_⟩
  have hq1 := hC q hq
  rwa [one_div_one_div] at hq1

/-- Corollary 16.2, part 4 (reciprocity with `m_⋆^ℂ(D)`): if `D` is `m`-`ℂ`-convex for some `m`,
then `dirIndex D = 1 / sInf {m : ℝ | IsMCConvex m D}`. -/
theorem cor_16_2_4 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsCConvex D)
    (hm : ∃ m : ℝ, IsMCConvex m D) :
    dirIndex D = 1 / sInf {m : ℝ | IsMCConvex m D} := by
  unfold dirIndex
  set S : Set ℝ := {α : ℝ | 0 < α ∧ DirPowerBound (1 / α) D}
  set M : Set ℝ := {m : ℝ | IsMCConvex m D}
  rcases hm with ⟨m₀, hm₀⟩
  have hM_ne : M.Nonempty := ⟨m₀, hm₀⟩
  have hM_ge_two : ∀ m ∈ M, 2 ≤ m := fun m hm_mem =>
    prop_15_6 hn D hb hD.1 m hm_mem.1 hm_mem.2.2.2
  have hM_bdd : BddBelow M := ⟨2, hM_ge_two⟩
  have hsInf_ge_two : 2 ≤ sInf M := le_csInf hM_ne hM_ge_two
  have hsInf_pos : 0 < sInf M := by linarith
  have hm₀_inv_mem : 1 / m₀ ∈ S := by
    refine ⟨one_div_pos.mpr hm₀.1, ?_⟩
    rw [one_div_one_div]
    exact hm₀.2.2.2
  have hS_ne : S.Nonempty := ⟨1 / m₀, hm₀_inv_mem⟩
  have hS_bdd : BddAbove S := bddAbove_dirIndexSet hn hb hD
  have hsSup_pos : 0 < sSup S :=
    (one_div_pos.mpr hm₀.1).trans_le (le_csSup hS_bdd hm₀_inv_mem)
  apply le_antisymm
  · refine csSup_le hS_ne fun α hα => ?_
    have h_inv_mem : 1 / α ∈ M := ⟨one_div_pos.mpr hα.1, hb, hD, hα.2⟩
    exact le_one_div_of_le_one_div hα.1 hsInf_pos (csInf_le hM_bdd h_inv_mem)
  · refine one_div_le_of_one_div_le hsSup_pos hsInf_pos (le_csInf hM_ne fun m hm_mem => ?_)
    have h_inv_mem : 1 / m ∈ S := by
      refine ⟨one_div_pos.mpr hm_mem.1, ?_⟩
      rw [one_div_one_div]
      exact hm_mem.2.2.2
    exact one_div_le_of_one_div_le hm_mem.1 hsSup_pos (le_csSup hS_bdd h_inv_mem)

/-- [cor:index] **Corollary 16.2** (directional index and attainment). Let `D ⋐ ℂⁿ`, `n ≥ 2`, be
`ℂ`-convex. Then:
1. `α_dir(D) ≤ 1/2`.
2. For every `0 < s < α_dir(D)` and `0 ≤ q < n`, there exists `C_s > 0` such that
 `‖E₀u‖²_{H^s(ℝ²ⁿ)} ≤ C_s Q_D(u)` (`ZeroExtensionEstimate D q s 0 C_s`) for all
 `u ∈ 𝒱_{q+1}(D)`.
3. If the supremum defining `α_dir(D)` is attained at `α = α_dir(D) > 0`, then for every
 `b > 1/2` and `0 ≤ q < n` there exists `C_b > 0` such that
 `‖E₀u‖²_{H^{α,-b}(ℝ²ⁿ)} ≤ C_b Q_D(u)` (`ZeroExtensionEstimate D q (dirIndex D) b C_b`).
4. If `D` is `m`-`ℂ`-convex for some `m`, then `α_dir(D) = 1 / m_⋆^ℂ(D)`, where
 `m_⋆^ℂ(D) = inf {m > 0 : D is m-ℂ-convex}`. -/
theorem cor_16_2 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsCConvex D) :
    dirIndex D ≤ 1 / 2 ∧
    (∀ s : ℝ, 0 < s → s < dirIndex D → ∀ q : ℕ, q < n →
      ∃ C_s : ℝ, 0 < C_s ∧ ZeroExtensionEstimate D q s 0 C_s) ∧
    (0 < dirIndex D → DirPowerBound (1 / dirIndex D) D →
      ∀ b : ℝ, 1 / 2 < b → ∀ q : ℕ, q < n →
        ∃ C_b : ℝ, 0 < C_b ∧ ZeroExtensionEstimate D q (dirIndex D) b C_b) ∧
    ((∃ m : ℝ, IsMCConvex m D) →
      dirIndex D = 1 / sInf {m : ℝ | IsMCConvex m D}) := by
  exact ⟨cor_16_2_1 hn D hb hD, cor_16_2_2 hn D hb hD, cor_16_2_3 hn D hb hD,
    cor_16_2_4 hn D hb hD⟩

end CConvexGromov.Paper
