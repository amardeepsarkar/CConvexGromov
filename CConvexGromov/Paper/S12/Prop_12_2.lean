import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Paper.S09.Thm_9_1
import CConvexGromov.Paper.S10.Lem_10_1
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Proposition 12.2: Sharp half-order logarithmic obstruction

Paper reference: Section 12, Proposition 12.2 (`[prop:half-order]`).
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped ContDiff ENNReal

section HalfOrderHelpers

open Filter Set Topology
open scoped InnerProductSpace

/-! ### 1. Wedge-sign identities and tangential `(0, q+1)`-form coefficients -/

private lemma wedgeSign_mul_self {n : ℕ} (S : Finset (Fin n)) (x : Fin n) :
    wedgeSign S x * wedgeSign S x = 1 := by
  unfold wedgeSign
  rw [← pow_add, ← two_mul]
  simp [pow_mul]

private lemma star_wedgeSign {n : ℕ} (S : Finset (Fin n)) (x : Fin n) :
    star (wedgeSign S x) = wedgeSign S x := by
  unfold wedgeSign
  simp

private lemma wedgeSign_insert_of_notMem {n : ℕ} {S : Finset (Fin n)} {x : Fin n}
    (hx : x ∉ S) (y : Fin n) :
    wedgeSign (insert x S) y = (if x < y then (-1 : ℂ) else 1) * wedgeSign S y := by
  unfold wedgeSign
  by_cases hxy : x < y
  · have hfilt : (insert x S).filter (· < y) = insert x (S.filter (· < y)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hiS, hiy⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hiS, hiy⟩
      · rintro (rfl | ⟨hiS, hiy⟩)
        · exact ⟨Or.inl rfl, hxy⟩
        · exact ⟨Or.inr hiS, hiy⟩
    have hx_not : x ∉ S.filter (· < y) := by simp [hx]
    simp only [hxy, ↓reduceIte, hfilt, Finset.card_insert_of_notMem hx_not, pow_succ']
  · have hfilt : (insert x S).filter (· < y) = S.filter (· < y) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hiS, hiy⟩
        · exact (hxy hiy).elim
        · exact ⟨hiS, hiy⟩
      · exact fun ⟨hiS, hiy⟩ => ⟨Or.inr hiS, hiy⟩
    simp only [hxy, ↓reduceIte, hfilt, one_mul]

private lemma wedgeSign_triple_cancel {n : ℕ} {S : Finset (Fin n)} {m a b : Fin n}
    (hm : m ∉ S) (ha : a ∉ S) (hb : b ∉ S)
    (ham : a ≠ m) (hbm : b ≠ m) (hab : a ≠ b) :
    wedgeSign (insert m S) a * wedgeSign (insert a S) b * wedgeSign (insert a S) m +
      wedgeSign (insert m S) b * wedgeSign (insert b S) a * wedgeSign (insert b S) m = 0 := by
  rw [wedgeSign_insert_of_notMem hm a, wedgeSign_insert_of_notMem ha b,
    wedgeSign_insert_of_notMem ha m, wedgeSign_insert_of_notMem hm b,
    wedgeSign_insert_of_notMem hb a, wedgeSign_insert_of_notMem hb m]
  have h_am : (if m < a then (-1 : ℂ) else 1) * (if a < m then (-1 : ℂ) else 1) = -1 := by
    rcases lt_trichotomy a m with hlt | rfl | hgt
    · have hnot : ¬ m < a := asymm hlt
      simp only [hnot, hlt, ↓reduceIte]; ring
    · exact (ham rfl).elim
    · have hnot : ¬ a < m := asymm hgt
      simp only [hgt, hnot, ↓reduceIte]; ring
  have h_bm : (if m < b then (-1 : ℂ) else 1) * (if b < m then (-1 : ℂ) else 1) = -1 := by
    rcases lt_trichotomy b m with hlt | rfl | hgt
    · have hnot : ¬ m < b := asymm hlt
      simp only [hnot, hlt, ↓reduceIte]; ring
    · exact (hbm rfl).elim
    · have hnot : ¬ b < m := asymm hgt
      simp only [hgt, hnot, ↓reduceIte]; ring
  have h_ab : (if a < b then (-1 : ℂ) else 1) + (if b < a then (-1 : ℂ) else 1) = 0 := by
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hnot : ¬ b < a := asymm hlt
      simp only [hlt, hnot, ↓reduceIte]; ring
    · exact (hab rfl).elim
    · have hnot : ¬ a < b := asymm hgt
      simp only [hnot, hgt, ↓reduceIte]; ring
  calc ((if m < a then (-1 : ℂ) else 1) * wedgeSign S a) *
          ((if a < b then (-1 : ℂ) else 1) * wedgeSign S b) *
          ((if a < m then (-1 : ℂ) else 1) * wedgeSign S m) +
        ((if m < b then (-1 : ℂ) else 1) * wedgeSign S b) *
          ((if b < a then (-1 : ℂ) else 1) * wedgeSign S a) *
          ((if b < m then (-1 : ℂ) else 1) * wedgeSign S m)
      = (((if m < a then (-1 : ℂ) else 1) * (if a < m then (-1 : ℂ) else 1)) *
            (if a < b then (-1 : ℂ) else 1) +
          ((if m < b then (-1 : ℂ) else 1) * (if b < m then (-1 : ℂ) else 1)) *
            (if b < a then (-1 : ℂ) else 1)) *
          (wedgeSign S a * wedgeSign S b * wedgeSign S m) := by ring
    _ = (-((if a < b then (-1 : ℂ) else 1) + (if b < a then (-1 : ℂ) else 1))) *
          (wedgeSign S a * wedgeSign S b * wedgeSign S m) := by
        rw [h_am, h_bm]; ring
    _ = 0 := by rw [h_ab]; ring

/-- Explicit coefficients of the local tangential `(0, q+1)`-form
`χ(z) (dz̄_{i_0} + α_{i_0}(z) dz̄_m) ∧ ⋯ ∧ (dz̄_{i_q} + α_{i_q}(z) dz̄_m)`. -/
private noncomputable def tangentialFormCoeff {n q : ℕ} (m : Fin n)
    (I₀ : MultiIdx n (q + 1)) (χ : Cn n → ℝ) (α : Fin n → Cn n → ℂ)
    (I : MultiIdx n (q + 1)) (z : Cn n) : ℂ :=
  (if I.1 = I₀.1 then (χ z : ℂ) else 0) +
    ∑ l ∈ I₀.1,
      if I.1 = insert m (I₀.1.erase l) then
        (χ z : ℂ) * wedgeSign (I₀.1.erase l) l * wedgeSign (I₀.1.erase l) m * α l z
      else 0

private lemma tangentialFormCoeff_at_base {n q : ℕ} {m : Fin n}
    {I₀ : MultiIdx n (q + 1)} (hm : m ∉ I₀.1) (χ : Cn n → ℝ) (α : Fin n → Cn n → ℂ)
    (z : Cn n) :
    tangentialFormCoeff m I₀ χ α I₀ z = (χ z : ℂ) := by
  unfold tangentialFormCoeff
  simp only [↓reduceIte]
  have hsum : (∑ l ∈ I₀.1,
      if I₀.1 = insert m (I₀.1.erase l) then
        (χ z : ℂ) * wedgeSign (I₀.1.erase l) l * wedgeSign (I₀.1.erase l) m * α l z
      else 0) = 0 := by
    refine Finset.sum_eq_zero fun l _ => ?_
    have hne : I₀.1 ≠ insert m (I₀.1.erase l) := fun h => hm (h ▸ Finset.mem_insert_self m _)
    simp only [hne, ↓reduceIte]
  rw [hsum, add_zero]

private lemma insert_m_erase_inj {n : ℕ} {S : Finset (Fin n)} {m : Fin n} (hm : m ∉ S)
    {l₁ l₂ : Fin n} (hl₁ : l₁ ∈ S) (_hl₂ : l₂ ∈ S)
    (heq : insert m (S.erase l₁) = insert m (S.erase l₂)) : l₁ = l₂ := by
  have hm₁ : m ∉ S.erase l₁ := fun h => hm (Finset.mem_of_mem_erase h)
  have hm₂ : m ∉ S.erase l₂ := fun h => hm (Finset.mem_of_mem_erase h)
  have her : S.erase l₁ = S.erase l₂ := by
    have h := congrArg (fun T : Finset (Fin n) => T.erase m) heq
    simpa [Finset.erase_insert hm₁, Finset.erase_insert hm₂] using h
  by_contra hne
  have hmem : l₁ ∈ S.erase l₂ := Finset.mem_erase.mpr ⟨hne, hl₁⟩
  rw [← her] at hmem
  exact (Finset.notMem_erase l₁ S) hmem

/-- Pointwise Morrey–Kohn normal contraction identity:
`∑_j β_j · (tangentialFormCoeff)_{j K} = 0` whenever `α_l(z) = -β_l / β_m` (`β_m ≠ 0`) or `χ(z) = 0`. -/
private lemma tangentialFormCoeff_contract_eq_zero {n q : ℕ} {m : Fin n}
    {I₀ : MultiIdx n (q + 1)} (hm : m ∉ I₀.1)
    (χ : Cn n → ℝ) (α : Fin n → Cn n → ℂ) (β : Fin n → ℂ) (z : Cn n)
    (hα : χ z = 0 ∨ (β m ≠ 0 ∧ ∀ l ∈ I₀.1, α l z = -β l / β m))
    (K : MultiIdx n q) :
    (∑ j : Fin n,
      β j * formCoeffExt (fun I => tangentialFormCoeff m I₀ χ α I z) j K) = 0 := by
  rcases hα with hχ0 | ⟨hβm, hα_eq⟩
  · refine Finset.sum_eq_zero fun j _ => ?_
    unfold formCoeffExt tangentialFormCoeff
    split_ifs <;> simp [hχ0]
  let term : Fin n → ℂ := fun j =>
    β j * formCoeffExt (fun I => tangentialFormCoeff m I₀ χ α I z) j K
  change (∑ j : Fin n, term j) = 0
  by_cases hmK : m ∉ K.1
  · -- Case 1: `m ∉ K.1`
    by_cases hsub : K.1 ⊆ I₀.1
    · have hcard_sdiff : (I₀.1 \ K.1).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, I₀.2, K.2]
        omega
      obtain ⟨l₀, hl₀_eq⟩ := Finset.card_eq_one.mp hcard_sdiff
      have hl₀_mem_sdiff : l₀ ∈ I₀.1 \ K.1 := by rw [hl₀_eq]; simp
      obtain ⟨hl₀_I₀, hl₀_notK⟩ := Finset.mem_sdiff.mp hl₀_mem_sdiff
      have hK_eq : K.1 = I₀.1.erase l₀ := by
        ext x
        simp only [Finset.mem_erase]
        constructor
        · intro hxK
          exact ⟨fun hxl => hl₀_notK (hxl ▸ hxK), hsub hxK⟩
        · rintro ⟨hxne, hxI₀⟩
          by_contra hxnotK
          have hxs : x ∈ I₀.1 \ K.1 := Finset.mem_sdiff.mpr ⟨hxI₀, hxnotK⟩
          rw [hl₀_eq, Finset.mem_singleton] at hxs
          exact hxne hxs
      have hl₀_ne_m : l₀ ≠ m := fun h => hm (h ▸ hl₀_I₀)
      have h_other : ∀ j : Fin n, j ≠ l₀ → j ≠ m → term j = 0 := by
        intro j hjl₀ hjm
        dsimp only [term]
        by_cases hjK : j ∈ K.1
        · rw [formCoeffExt_of_mem _ hjK, mul_zero]
        · rw [formCoeffExt_of_notMem _ hjK]
          unfold tangentialFormCoeff
          dsimp only
          have hne_base : insert j K.1 ≠ I₀.1 := by
            intro heq
            have hjI₀ : j ∈ I₀.1 := heq ▸ Finset.mem_insert_self j K.1
            have hjs : j ∈ I₀.1 \ K.1 := Finset.mem_sdiff.mpr ⟨hjI₀, hjK⟩
            rw [hl₀_eq, Finset.mem_singleton] at hjs
            exact hjl₀ hjs
          have hne_ins : ∀ l ∈ I₀.1, insert j K.1 ≠ insert m (I₀.1.erase l) := by
            intro l _ heq
            have hm_mem : m ∈ insert j K.1 := heq ▸ Finset.mem_insert_self m _
            rcases Finset.mem_insert.mp hm_mem with hmj | hm_in_K
            · exact hjm hmj.symm
            · exact hmK hm_in_K
          have hsum0 : (∑ l ∈ I₀.1,
              if insert j K.1 = insert m (I₀.1.erase l) then
                (χ z : ℂ) * wedgeSign (I₀.1.erase l) l * wedgeSign (I₀.1.erase l) m * α l z
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun l hl => ?_
            have hne := hne_ins l hl
            simp only [hne, ↓reduceIte]
          simp only [hne_base, ↓reduceIte, hsum0]
          ring
      have hsum_pair : (∑ j : Fin n, term j) = term l₀ + term m := by
        calc (∑ j : Fin n, term j)
            = ∑ j ∈ ({l₀, m} : Finset (Fin n)), term j := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot => ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
                exact h_other j hjnot.1 hjnot.2
          _ = term l₀ + term m := Finset.sum_pair hl₀_ne_m
      rw [hsum_pair]
      dsimp only [term]
      rw [formCoeffExt_of_notMem _ hl₀_notK, formCoeffExt_of_notMem _ hmK]
      have h_val_l₀ : tangentialFormCoeff m I₀ χ α
          ⟨insert l₀ K.1, by rw [Finset.card_insert_of_notMem hl₀_notK, K.2]⟩ z = (χ z : ℂ) := by
        have hins_eq : insert l₀ K.1 = I₀.1 := by
          rw [hK_eq, Finset.insert_erase hl₀_I₀]
        have hsub_eq : (⟨insert l₀ K.1, by rw [Finset.card_insert_of_notMem hl₀_notK, K.2]⟩ :
            MultiIdx n (q + 1)) = I₀ := Subtype.ext hins_eq
        rw [hsub_eq, tangentialFormCoeff_at_base hm]
      have hm_ins_eq : insert m K.1 = insert m (I₀.1.erase l₀) := by rw [hK_eq]
      have h_val_m : tangentialFormCoeff m I₀ χ α
          ⟨insert m K.1, by rw [Finset.card_insert_of_notMem hmK, K.2]⟩ z =
          (χ z : ℂ) * wedgeSign K.1 l₀ * wedgeSign K.1 m * α l₀ z := by
        unfold tangentialFormCoeff
        dsimp only
        have hne_base : insert m K.1 ≠ I₀.1 := fun heq =>
          hm (heq ▸ Finset.mem_insert_self m K.1)
        simp only [hne_base, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single l₀]
        · simp only [hm_ins_eq, ↓reduceIte, ← hK_eq]
        · intro l hl hll₀
          have hne : insert m K.1 ≠ insert m (I₀.1.erase l) := fun heq =>
            hll₀ (insert_m_erase_inj hm hl hl₀_I₀ (heq.symm.trans hm_ins_eq))
          simp only [hne, ↓reduceIte]
        · exact fun hnot => (hnot hl₀_I₀).elim
      rw [h_val_l₀, h_val_m, hα_eq l₀ hl₀_I₀]
      have hw_sq : wedgeSign K.1 m * wedgeSign K.1 m = 1 := wedgeSign_mul_self K.1 m
      calc β l₀ * (wedgeSign K.1 l₀ * (χ z : ℂ)) +
            β m * (wedgeSign K.1 m *
              ((χ z : ℂ) * wedgeSign K.1 l₀ * wedgeSign K.1 m * (-β l₀ / β m)))
          = (wedgeSign K.1 m * wedgeSign K.1 m) *
              ((χ z : ℂ) * wedgeSign K.1 l₀ * (β m * (-β l₀ / β m))) +
              β l₀ * (wedgeSign K.1 l₀ * (χ z : ℂ)) := by ring
        _ = 1 * ((χ z : ℂ) * wedgeSign K.1 l₀ * (-β l₀)) +
              β l₀ * (wedgeSign K.1 l₀ * (χ z : ℂ)) := by
            rw [hw_sq, mul_div_cancel₀ (-β l₀) hβm]
        _ = 0 := by ring
    · refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only [term]
      by_cases hjK : j ∈ K.1
      · rw [formCoeffExt_of_mem _ hjK, mul_zero]
      · rw [formCoeffExt_of_notMem _ hjK]
        unfold tangentialFormCoeff
        dsimp only
        have hne_base : insert j K.1 ≠ I₀.1 := fun heq =>
          hsub (heq ▸ Finset.subset_insert j K.1)
        have hne_ins : ∀ l ∈ I₀.1, insert j K.1 ≠ insert m (I₀.1.erase l) := by
          intro l _ heq
          have hm_mem : m ∈ insert j K.1 := heq ▸ Finset.mem_insert_self m _
          rcases Finset.mem_insert.mp hm_mem with rfl | hm_in_K
          · have hm_not_er : m ∉ I₀.1.erase l := fun h => hm (Finset.mem_of_mem_erase h)
            have hK_er : K.1 = I₀.1.erase l := by
              have h := congrArg (fun T : Finset (Fin n) => T.erase m) heq
              simpa [Finset.erase_insert hjK, Finset.erase_insert hm_not_er] using h
            exact hsub (hK_er ▸ Finset.erase_subset l I₀.1)
          · exact hmK hm_in_K
        have hsum0 : (∑ l ∈ I₀.1,
            if insert j K.1 = insert m (I₀.1.erase l) then
              (χ z : ℂ) * wedgeSign (I₀.1.erase l) l * wedgeSign (I₀.1.erase l) m * α l z
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          have hne := hne_ins l hl
          simp only [hne, ↓reduceIte]
        simp only [hne_base, ↓reduceIte, hsum0]
        ring
  · -- Case 2: `m ∈ K.1`
    push Not at hmK
    let S : Finset (Fin n) := K.1.erase m
    have hmS : m ∉ S := Finset.notMem_erase m K.1
    have hK_ins : K.1 = insert m S := (Finset.insert_erase hmK).symm
    have hq_pos : 1 ≤ q := by
      have hc : 1 ≤ K.1.card := Finset.one_le_card.mpr ⟨m, hmK⟩
      rwa [K.2] at hc
    have hS_card : S.card = q - 1 := by
      rw [Finset.card_erase_of_mem hmK, K.2]
    by_cases hsub : S ⊆ I₀.1
    · have hcard_sdiff : (I₀.1 \ S).card = 2 := by
        rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, I₀.2, hS_card]
        omega
      obtain ⟨a, b, hab, hsdiff_eq⟩ := Finset.card_eq_two.mp hcard_sdiff
      have ha_sdiff : a ∈ I₀.1 \ S := by rw [hsdiff_eq]; simp
      have hb_sdiff : b ∈ I₀.1 \ S := by rw [hsdiff_eq]; simp
      obtain ⟨haI₀, haS⟩ := Finset.mem_sdiff.mp ha_sdiff
      obtain ⟨hbI₀, hbS⟩ := Finset.mem_sdiff.mp hb_sdiff
      have ham : a ≠ m := fun h => hm (h ▸ haI₀)
      have hbm : b ≠ m := fun h => hm (h ▸ hbI₀)
      have haK : a ∉ K.1 := by rw [hK_ins, Finset.mem_insert]; push Not; exact ⟨ham, haS⟩
      have hbK : b ∉ K.1 := by rw [hK_ins, Finset.mem_insert]; push Not; exact ⟨hbm, hbS⟩
      have hI₀_eq : I₀.1 = insert a (insert b S) := by
        ext x
        simp only [Finset.mem_insert]
        constructor
        · intro hxI₀
          by_cases hxS : x ∈ S
          · exact Or.inr (Or.inr hxS)
          · have hxs : x ∈ I₀.1 \ S := Finset.mem_sdiff.mpr ⟨hxI₀, hxS⟩
            rw [hsdiff_eq] at hxs
            rcases Finset.mem_insert.mp hxs with rfl | hxb
            · exact Or.inl rfl
            · exact Or.inr (Or.inl (Finset.mem_singleton.mp hxb))
        · rintro (rfl | rfl | hxS)
          · exact haI₀
          · exact hbI₀
          · exact hsub hxS
      have her_a : I₀.1.erase a = insert b S := by
        have ha_not : a ∉ insert b S := by
          rw [Finset.mem_insert]; push Not; exact ⟨hab, haS⟩
        rw [hI₀_eq, Finset.erase_insert ha_not]
      have her_b : I₀.1.erase b = insert a S := by
        have hI₀_eq' : I₀.1 = insert b (insert a S) := by
          rw [hI₀_eq, Finset.insert_comm]
        have hb_not : b ∉ insert a S := by
          rw [Finset.mem_insert]; push Not; exact ⟨hab.symm, hbS⟩
        rw [hI₀_eq', Finset.erase_insert hb_not]
      have h_other : ∀ j : Fin n, j ≠ a → j ≠ b → term j = 0 := by
        intro j hja hjb
        dsimp only [term]
        by_cases hjK : j ∈ K.1
        · rw [formCoeffExt_of_mem _ hjK, mul_zero]
        · rw [formCoeffExt_of_notMem _ hjK]
          have hjm : j ≠ m := fun h => hjK (h ▸ hmK)
          have hjS : j ∉ S := fun h => hjK (Finset.mem_of_mem_erase h)
          unfold tangentialFormCoeff
          dsimp only
          have hne_base : insert j K.1 ≠ I₀.1 := fun heq =>
            hm (heq ▸ Finset.mem_insert_of_mem hmK)
          have hne_ins : ∀ l ∈ I₀.1, insert j K.1 ≠ insert m (I₀.1.erase l) := by
            intro l _ heq
            have hm_not_jS : m ∉ insert j S := by
              rw [Finset.mem_insert]; push Not; exact ⟨hjm.symm, hmS⟩
            have hm_not_er : m ∉ I₀.1.erase l := fun h => hm (Finset.mem_of_mem_erase h)
            have hjK_eq : insert j K.1 = insert m (insert j S) := by
              rw [hK_ins, Finset.insert_comm]
            have h_er_eq : insert j S = I₀.1.erase l := by
              have h := congrArg (fun T : Finset (Fin n) => T.erase m) (hjK_eq.symm.trans heq)
              simpa [Finset.erase_insert hm_not_jS, Finset.erase_insert hm_not_er] using h
            have hjI₀ : j ∈ I₀.1 :=
              Finset.mem_of_mem_erase (h_er_eq ▸ Finset.mem_insert_self j S)
            have hjs : j ∈ I₀.1 \ S := Finset.mem_sdiff.mpr ⟨hjI₀, hjS⟩
            rw [hsdiff_eq] at hjs
            rcases Finset.mem_insert.mp hjs with rfl | hjb'
            · exact hja rfl
            · exact hjb (Finset.mem_singleton.mp hjb')
          have hsum0 : (∑ l ∈ I₀.1,
              if insert j K.1 = insert m (I₀.1.erase l) then
                (χ z : ℂ) * wedgeSign (I₀.1.erase l) l * wedgeSign (I₀.1.erase l) m * α l z
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun l hl => ?_
            have hne := hne_ins l hl
            simp only [hne, ↓reduceIte]
          simp only [hne_base, ↓reduceIte, hsum0]
          ring
      have hsum_pair : (∑ j : Fin n, term j) = term a + term b := by
        calc (∑ j : Fin n, term j)
            = ∑ j ∈ ({a, b} : Finset (Fin n)), term j := by
                symm
                refine Finset.sum_subset (Finset.subset_univ _) fun j _ hjnot => ?_
                simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hjnot
                exact h_other j hjnot.1 hjnot.2
          _ = term a + term b := Finset.sum_pair hab
      rw [hsum_pair]
      dsimp only [term]
      rw [formCoeffExt_of_notMem _ haK, formCoeffExt_of_notMem _ hbK]
      have ha_ins_eq : insert a K.1 = insert m (I₀.1.erase b) := by
        rw [hK_ins, her_b, Finset.insert_comm]
      have h_val_a : tangentialFormCoeff m I₀ χ α
          ⟨insert a K.1, by rw [Finset.card_insert_of_notMem haK, K.2]⟩ z =
          (χ z : ℂ) * wedgeSign (insert a S) b * wedgeSign (insert a S) m * α b z := by
        unfold tangentialFormCoeff
        dsimp only
        have hne_base : insert a K.1 ≠ I₀.1 := fun heq =>
          hm (heq ▸ Finset.mem_insert_of_mem hmK)
        simp only [hne_base, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single b]
        · simp only [ha_ins_eq, ↓reduceIte, her_b]
        · intro l hl hlb
          have hne : insert a K.1 ≠ insert m (I₀.1.erase l) := fun heq =>
            hlb (insert_m_erase_inj hm hl hbI₀ (heq.symm.trans ha_ins_eq))
          simp only [hne, ↓reduceIte]
        · exact fun hnot => (hnot hbI₀).elim
      have hb_ins_eq : insert b K.1 = insert m (I₀.1.erase a) := by
        rw [hK_ins, her_a, Finset.insert_comm]
      have h_val_b : tangentialFormCoeff m I₀ χ α
          ⟨insert b K.1, by rw [Finset.card_insert_of_notMem hbK, K.2]⟩ z =
          (χ z : ℂ) * wedgeSign (insert b S) a * wedgeSign (insert b S) m * α a z := by
        unfold tangentialFormCoeff
        dsimp only
        have hne_base : insert b K.1 ≠ I₀.1 := fun heq =>
          hm (heq ▸ Finset.mem_insert_of_mem hmK)
        simp only [hne_base, ↓reduceIte, zero_add]
        rw [Finset.sum_eq_single a]
        · simp only [hb_ins_eq, ↓reduceIte, her_a]
        · intro l hl hla
          have hne : insert b K.1 ≠ insert m (I₀.1.erase l) := fun heq =>
            hla (insert_m_erase_inj hm hl haI₀ (heq.symm.trans hb_ins_eq))
          simp only [hne, ↓reduceIte]
        · exact fun hnot => (hnot haI₀).elim
      rw [h_val_a, h_val_b, hK_ins, hα_eq a haI₀, hα_eq b hbI₀]
      have hcancel := wedgeSign_triple_cancel hmS haS hbS ham hbm hab
      calc β a * (wedgeSign (insert m S) a *
              ((χ z : ℂ) * wedgeSign (insert a S) b * wedgeSign (insert a S) m * (-β b / β m))) +
            β b * (wedgeSign (insert m S) b *
              ((χ z : ℂ) * wedgeSign (insert b S) a * wedgeSign (insert b S) m * (-β a / β m)))
          = (-(χ z : ℂ) * β a * β b / β m) *
              (wedgeSign (insert m S) a * wedgeSign (insert a S) b * wedgeSign (insert a S) m +
                wedgeSign (insert m S) b * wedgeSign (insert b S) a * wedgeSign (insert b S) m) := by
            ring
        _ = 0 := by rw [hcancel, mul_zero]
    · refine Finset.sum_eq_zero fun j _ => ?_
      dsimp only [term]
      by_cases hjK : j ∈ K.1
      · rw [formCoeffExt_of_mem _ hjK, mul_zero]
      · rw [formCoeffExt_of_notMem _ hjK]
        have hjm : j ≠ m := fun h => hjK (h ▸ hmK)
        unfold tangentialFormCoeff
        dsimp only
        have hne_base : insert j K.1 ≠ I₀.1 := fun heq =>
          hm (heq ▸ Finset.mem_insert_of_mem hmK)
        have hne_ins : ∀ l ∈ I₀.1, insert j K.1 ≠ insert m (I₀.1.erase l) := by
          intro l _ heq
          have hm_not_jS : m ∉ insert j S := by
            rw [Finset.mem_insert]; push Not; exact ⟨hjm.symm, hmS⟩
          have hm_not_er : m ∉ I₀.1.erase l := fun h => hm (Finset.mem_of_mem_erase h)
          have hjK_eq : insert j K.1 = insert m (insert j S) := by
            rw [hK_ins, Finset.insert_comm]
          have h_er_eq : insert j S = I₀.1.erase l := by
            have h := congrArg (fun T : Finset (Fin n) => T.erase m) (hjK_eq.symm.trans heq)
            simpa [Finset.erase_insert hm_not_jS, Finset.erase_insert hm_not_er] using h
          exact hsub ((Finset.subset_insert j S).trans
            (h_er_eq ▸ Finset.erase_subset l I₀.1))
        have hsum0 : (∑ l ∈ I₀.1,
            if insert j K.1 = insert m (I₀.1.erase l) then
              (χ z : ℂ) * wedgeSign (I₀.1.erase l) l * wedgeSign (I₀.1.erase l) m * α l z
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun l hl => ?_
          have hne := hne_ins l hl
          simp only [hne, ↓reduceIte]
        simp only [hne_base, ↓reduceIte, hsum0]
        ring

/-! ### 2. Classical `∂̄*`, interior smooth truncation, and `InV D u` -/

/-- Classical formal `L²` adjoint `ϑ V` of a smooth `(0, q+1)`-form `V`:
`(ϑ V)_K(x) = - ∑_{j=1}^n ∂(V_{jK}) / ∂z_j (x)`. -/
private noncomputable def classicalDbarStarCoeff {n q : ℕ}
    (V : MultiIdx n (q + 1) → Cn n → ℂ) (K : MultiIdx n q) (x : Cn n) : ℂ :=
  - ∑ j : Fin n, dPartial j (fun y => formCoeffExt (fun I => V I y) j K) x

private lemma star_dbarPartial_conj {n : ℕ} (j : Fin n) (ψ : Cn n → ℂ) (x : Cn n) :
    star (dbarPartial j (fun y => star (ψ y)) x) = dPartial j ψ x := by
  have hconj : ∀ z : ℂ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) z = (starRingEnd ℂ) z := fun _ => rfl
  unfold dbarPartial dPartial
  rw [fderiv_star_comp]
  simp only [ContinuousLinearMap.comp_apply, hconj, RCLike.star_def, map_mul, map_add,
    map_div₀, map_one, map_ofNat, Complex.conj_I, RCLike.conj_conj]
  ring

private lemma dPartial_add_at {n : ℕ} (j : Fin n) {f g : Cn n → ℂ} {x : Cn n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dPartial j (fun y => f y + g y) x = dPartial j f x + dPartial j g x := by
  have hfd : fderiv ℝ (fun y => f y + g y) x = fderiv ℝ f x + fderiv ℝ g x :=
    (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  unfold dPartial
  rw [hfd]
  simp only [add_apply]
  ring

private lemma dPartial_finset_sum_at {n : ℕ} {ι : Type*} (s : Finset ι) (j : Fin n)
    {f : ι → Cn n → ℂ} {x : Cn n}
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) x) :
    dPartial j (fun y => ∑ i ∈ s, f i y) x = ∑ i ∈ s, dPartial j (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dPartial_const]
  | @insert a s ha ih =>
      have heq : (fun y => ∑ i ∈ insert a s, f i y) =
          fun y => f a y + ∑ i ∈ s, f i y := by
        ext y; exact Finset.sum_insert ha
      have hsum_diff : DifferentiableAt ℝ (fun y => ∑ i ∈ s, f i y) x :=
        DifferentiableAt.fun_sum fun i hi => hf i (Finset.mem_insert_of_mem hi)
      rw [heq, dPartial_add_at j (hf a (Finset.mem_insert_self a s)) hsum_diff,
        Finset.sum_insert ha, ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))]

private lemma dPartial_const_mul_at {n : ℕ} (j : Fin n) (c : ℂ) {f : Cn n → ℂ} {x : Cn n}
    (hf : DifferentiableAt ℝ f x) :
    dPartial j (fun y => c * f y) x = c * dPartial j f x := by
  have hfd : fderiv ℝ (fun y => c * f y) x = c • fderiv ℝ f x :=
    (hf.hasFDerivAt.const_mul c).fderiv
  unfold dPartial
  rw [hfd]
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma dPartial_mul_at {n : ℕ} (j : Fin n) {f g : Cn n → ℂ} {x : Cn n}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    dPartial j (fun y => f y * g y) x = dPartial j f x * g x + f x * dPartial j g x := by
  have hfd : fderiv ℝ (fun y => f y * g y) x =
      f x • fderiv ℝ g x + g x • fderiv ℝ f x :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  unfold dPartial
  rw [hfd]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

private lemma dPartial_comp_real {n : ℕ} (j : Fin n) {h : ℝ → ℝ} {ρ : Cn n → ℝ} {x : Cn n}
    (hh : DifferentiableAt ℝ h (ρ x)) (hρ : DifferentiableAt ℝ ρ x) :
    dPartial j (fun y => (h (ρ y) : ℂ)) x =
      (fderiv ℝ h (ρ x) 1 : ℂ) * dPartial j (fun y => (ρ y : ℂ)) x := by
  have hcomp : HasFDerivAt (fun y => h (ρ y))
      ((fderiv ℝ h (ρ x)).comp (fderiv ℝ ρ x)) x :=
    hh.hasFDerivAt.comp x hρ.hasFDerivAt
  have hlin : ∀ t : ℝ, fderiv ℝ h (ρ x) t = t * fderiv ℝ h (ρ x) 1 := fun t => by
    have ht : t = t • (1 : ℝ) := by simp
    conv_lhs => rw [ht]
    rw [map_smul, smul_eq_mul]
  unfold dPartial
  rw [fderiv_ofReal_comp (fun y => h (ρ y)) x, fderiv_ofReal_comp ρ x, hcomp.fderiv]
  simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
  rw [hlin (fderiv ℝ ρ x (EuclideanSpace.single j 1)),
    hlin (fderiv ℝ ρ x (EuclideanSpace.single j Complex.I))]
  push_cast
  ring

private lemma contDiff_formCoeffExt {n q : ℕ} {V : MultiIdx n (q + 1) → Cn n → ℂ}
    (hV : ∀ I, ContDiff ℝ (∞ : ℕ∞ω) (V I)) (j : Fin n) (K : MultiIdx n q) :
    ContDiff ℝ (∞ : ℕ∞ω) (fun y => formCoeffExt (fun I => V I y) j K) := by
  unfold formCoeffExt
  split_ifs with hj
  · exact contDiff_const
  · exact contDiff_const.mul (hV _)

private lemma tsupport_formCoeffExt_subset {n q : ℕ} (V : MultiIdx n (q + 1) → Cn n → ℂ)
    (j : Fin n) (K : MultiIdx n q) {S : Set (Cn n)} (hS : IsClosed S)
    (hV : ∀ I, tsupport (V I) ⊆ S) :
    tsupport (fun y => formCoeffExt (fun I => V I y) j K) ⊆ S := by
  unfold formCoeffExt
  split_ifs with hj
  · simp [tsupport]
  · refine closure_minimal (fun x hx => ?_) hS
    apply hV ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩
    refine subset_tsupport _ fun h0 => hx ?_
    simp [h0]

private lemma isTestFn_formCoeffExt {n q : ℕ} {D : Set (Cn n)}
    {V : MultiIdx n (q + 1) → Cn n → ℂ} (hV : ∀ I, IsTestFn D (V I))
    (j : Fin n) (K : MultiIdx n q) :
    IsTestFn D (fun y => formCoeffExt (fun I => V I y) j K) := by
  unfold formCoeffExt
  split_ifs with hj
  · exact isTestFn_zero D
  · let I : MultiIdx n (q + 1) := ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hj, K.2]⟩
    refine ⟨contDiff_const.mul (hV I).1, (hV I).2.1.mul_left, ?_⟩
    refine Subset.trans (closure_minimal (fun x hx => subset_tsupport _ fun h0 => hx ?_)
      (isClosed_tsupport _)) (hV I).2.2
    simp [I, h0]

private lemma isTestFn_classicalDbarStarCoeff {n q : ℕ} {D : Set (Cn n)}
    {V : MultiIdx n (q + 1) → Cn n → ℂ} (hV : ∀ I, IsTestFn D (V I)) :
    ∀ K : MultiIdx n q, IsTestFn D (classicalDbarStarCoeff V K) := by
  intro K
  have hsum : IsTestFn D (fun x => ∑ j : Fin n,
      dPartial j (fun y => formCoeffExt (fun I => V I y) j K) x) := by
    classical
    have hmem : ∀ s : Finset (Fin n),
        IsTestFn D (fun x => ∑ j ∈ s,
          dPartial j (fun y => formCoeffExt (fun I => V I y) j K) x) := by
      intro s
      induction s using Finset.induction_on with
      | empty => exact isTestFn_zero D
      | @insert a s ha ih =>
          have heq : (fun x => ∑ j ∈ insert a s,
              dPartial j (fun y => formCoeffExt (fun I => V I y) j K) x) =
              dPartial a (fun y => formCoeffExt (fun I => V I y) a K) +
                fun x => ∑ j ∈ s, dPartial j (fun y => formCoeffExt (fun I => V I y) j K) x := by
            ext x; exact Finset.sum_insert ha
          rw [heq]
          exact ((isTestFn_formCoeffExt hV a K).dPartial a).add ih
    exact hmem Finset.univ
  have heq : classicalDbarStarCoeff V K =
      (-1 : ℂ) • (fun x => ∑ j : Fin n,
        dPartial j (fun y => formCoeffExt (fun I => V I y) j K) x) := by
    ext x; simp [classicalDbarStarCoeff]
  rw [heq]
  exact hsum.smul (-1 : ℂ)

private lemma wedgeSign_insert_self {n : ℕ} (K : Finset (Fin n)) (j : Fin n) :
    wedgeSign (insert j K) j = wedgeSign K j := by
  unfold wedgeSign
  have hfilt : (insert j K).filter (· < j) = K.filter (· < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hij⟩ => ⟨h.resolve_left hij.ne, hij⟩, fun ⟨hiK, hij⟩ => ⟨Or.inr hiK, hij⟩⟩
  rw [hfilt]

/-- Every compactly supported smooth `(0, q+1)`-form inside `D` lies in `dom ∂̄*` with
`∂̄* V = classicalDbarStarCoeff V`. -/
private lemma isDbarStar_testForm {n q : ℕ} {D : Set (Cn n)}
    (V : MultiIdx n (q + 1) → Cn n → ℂ) (hV : ∀ I, IsTestFn D (V I)) :
    IsDbarStar D (testFormToL2 V hV)
      (testFormToL2 (classicalDbarStarCoeff V) (isTestFn_classicalDbarStarCoeff hV)) := by
  let hGV := isTestFn_classicalDbarStarCoeff hV
  have hconjCLM : ∀ z : ℂ, (Complex.conjCLE : ℂ →L[ℝ] ℂ) z = star z := fun _ => rfl
  refine ⟨supportedIn_testFormToL2 _ hGV, fun w f _hw hwf => ?_⟩
  -- Express `⟪f, testFormToL2 V hV⟫_ℂ` by evaluating `hwf.2` at `star ∘ V I`
  have hlhs : ⟪f, testFormToL2 V hV⟫_ℂ =
      ∑ I : MultiIdx n (q + 1),
        - ∑ j ∈ I.1.attach, wedgeSign I.1 j.1 *
          ∫ x, star (((w.ofLp (I.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x) *
            dPartial j.1 (V I) x := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun I _ => ?_
    let φ : Cn n → ℂ := fun x => star (V I x)
    have hφ_tsupp : tsupport φ = tsupport (V I) := by
      unfold tsupport
      congr 1
      ext x
      simp [φ]
    have hφ : IsTestFn D φ :=
      ⟨Complex.conjCLE.contDiff.comp (hV I).1, (hV I).2.1.comp_left (star_zero ℂ),
        hφ_tsupp ▸ (hV I).2.2⟩
    have hid := hwf.2 I φ hφ
    have hconj := congrArg (fun z : ℂ => (Complex.conjCLE : ℂ →L[ℝ] ℂ) z) hid
    have hint_lhs : Integrable (fun x => ((f.ofLp I : L2Fn n) : Cn n → ℂ) x * φ x) volume :=
      integrable_l2Fn_mul_compactSupport (f.ofLp I) hφ.1.continuous hφ.2.1
    rw [← (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint_lhs] at hconj
    have hlhs_I : ⟪f.ofLp I, (testFormToL2 V hV).ofLp I⟫_ℂ =
        ∫ x, (Complex.conjCLE : ℂ →L[ℝ] ℂ) (((f.ofLp I : L2Fn n) : Cn n → ℂ) x * φ x) := by
      rw [L2.inner_def, testFormToL2_ofLp]
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 (hV I).1.continuous (hV I).2.1] with x hx
      rw [hx, hconjCLM]
      dsimp only [φ]
      rw [star_mul', star_star, RCLike.inner_apply, RCLike.star_def]
      ring
    rw [hlhs_I, hconj, map_neg, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    have hφj := hφ.dbarPartial j.1
    have hint_j : Integrable (fun x =>
        ((w.ofLp (I.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x) volume :=
      integrable_l2Fn_mul_compactSupport _ hφj.1.continuous hφj.2.1
    have hmul_conj : (Complex.conjCLE : ℂ →L[ℝ] ℂ)
        (wedgeSign I.1 j.1 * ∫ x,
          ((w.ofLp (I.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x) =
        wedgeSign I.1 j.1 * (Complex.conjCLE : ℂ →L[ℝ] ℂ)
          (∫ x, ((w.ofLp (I.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x * dbarPartial j.1 φ x) := by
      rw [hconjCLM, hconjCLM, star_mul', star_wedgeSign]
    rw [hmul_conj, ← (Complex.conjCLE : ℂ →L[ℝ] ℂ).integral_comp_comm hint_j]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only
    rw [hconjCLM, star_mul', show star (dbarPartial j.1 φ x) = dPartial j.1 (V I) x from
      star_dbarPartial_conj j.1 (V I) x]
  -- Express `⟪w, testFormToL2 (classicalDbarStarCoeff V) hGV⟫_ℂ`
  have hrhs : ⟪w, testFormToL2 (classicalDbarStarCoeff V) hGV⟫_ℂ =
      ∑ K : MultiIdx n q,
        - ∑ j : Fin n,
          ∫ x, star (((w.ofLp K : L2Fn n) : Cn n → ℂ) x) *
            dPartial j (fun y => formCoeffExt (fun I => V I y) j K) x := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun K _ => ?_
    rw [L2.inner_def, testFormToL2_ofLp]
    have hlhs_K : (∫ x, ⟪((w.ofLp K : L2Fn n) : Cn n → ℂ) x,
        ((testFnToL2 (hGV K).1.continuous (hGV K).2.1 : L2Fn n) :
          Cn n → ℂ) x⟫_ℂ) =
        ∫ x, star (((w.ofLp K : L2Fn n) : Cn n → ℂ) x) * classicalDbarStarCoeff V K x := by
      refine integral_congr_ae ?_
      filter_upwards [coeFn_testFnToL2 (hGV K).1.continuous (hGV K).2.1] with x hx
      rw [hx, RCLike.inner_apply, RCLike.star_def]
      ring
    rw [hlhs_K]
    have h_expand : (fun x => star (((w.ofLp K : L2Fn n) : Cn n → ℂ) x) *
        classicalDbarStarCoeff V K x) =
        fun x => - ∑ j : Fin n, star (((w.ofLp K : L2Fn n) : Cn n → ℂ) x) *
          dPartial j (fun y => formCoeffExt (fun I => V I y) j K) x := by
      ext x; unfold classicalDbarStarCoeff; rw [mul_neg, Finset.mul_sum]
    have hint_each : ∀ j ∈ (Finset.univ : Finset (Fin n)),
        Integrable (fun x => star (((w.ofLp K : L2Fn n) : Cn n → ℂ) x) *
          dPartial j (fun y => formCoeffExt (fun I => V I y) j K) x) volume := by
      intro j _
      let ψj := dPartial j (fun y => formCoeffExt (fun I => V I y) j K)
      have hψj : IsTestFn D ψj := (isTestFn_formCoeffExt hV j K).dPartial j
      have hint_conj := integrable_l2Fn_mul_compactSupport (w.ofLp K)
        (continuous_star.comp hψj.1.continuous) (hψj.2.1.comp_left (star_zero ℂ))
      have heq : (fun x => star (((w.ofLp K : L2Fn n) : Cn n → ℂ) x) * ψj x) =
          fun x => (Complex.conjCLE : ℂ →L[ℝ] ℂ)
            (((w.ofLp K : L2Fn n) : Cn n → ℂ) x * star (ψj x)) := by
        ext x; simp
      rw [heq]
      exact (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hint_conj
    rw [h_expand, integral_neg, integral_finsetSum Finset.univ hint_each]
  rw [hlhs, hrhs, Finset.sum_neg_distrib, Finset.sum_neg_distrib]
  congr 1
  -- Bijection between `(I, j ∈ I)` and `(K, j ∉ K)`
  let P := {p : MultiIdx n q × Fin n // p.2 ∉ p.1.1}
  let S := {s : MultiIdx n (q + 1) × Fin n // s.2 ∈ s.1.1}
  let e : P ≃ S :=
    { toFun := fun p =>
        ⟨(⟨insert p.1.2 p.1.1.1, by rw [Finset.card_insert_of_notMem p.2, p.1.1.2]⟩, p.1.2),
          Finset.mem_insert_self p.1.2 p.1.1.1⟩
      invFun := fun s =>
        ⟨(s.1.1.erase s.1.2 s.2, s.1.2), Finset.notMem_erase s.1.2 s.1.1.1⟩
      left_inv := fun p => by
        rcases p with ⟨⟨⟨K, hK⟩, j⟩, hj⟩
        ext <;> simp [MultiIdx.erase, Finset.erase_insert hj]
      right_inv := fun s => by
        rcases s with ⟨⟨⟨I, hI⟩, j⟩, hj⟩
        ext <;> simp [MultiIdx.erase, Finset.insert_erase hj] }
  let termS : S → ℂ := fun s =>
    wedgeSign s.1.1.1 s.1.2 *
      ∫ x, star (((w.ofLp (s.1.1.erase s.1.2 s.2) : L2Fn n) : Cn n → ℂ) x) *
        dPartial s.1.2 (V s.1.1) x
  let termKJ : MultiIdx n q × Fin n → ℂ := fun p =>
    ∫ x, star (((w.ofLp p.1 : L2Fn n) : Cn n → ℂ) x) *
      dPartial p.2 (fun y => formCoeffExt (fun I => V I y) p.2 p.1) x
  have hlhs_S : (∑ I : MultiIdx n (q + 1), ∑ j ∈ I.1.attach,
      wedgeSign I.1 j.1 *
        ∫ x, star (((w.ofLp (I.erase j.1 j.2) : L2Fn n) : Cn n → ℂ) x) *
          dPartial j.1 (V I) x) = ∑ s : S, termS s := by
    have h1 : ∑ s : S, termS s =
        ∑ s : MultiIdx n (q + 1) × Fin n,
          if hs : s.2 ∈ s.1.1 then termS ⟨s, hs⟩ else 0 := by
      have hsplit := (Fintype.sum_subtype_add_sum_subtype
        (fun s : MultiIdx n (q + 1) × Fin n => s.2 ∈ s.1.1)
        (fun s => if hs : s.2 ∈ s.1.1 then termS ⟨s, hs⟩ else 0)).symm
      have hnot : (∑ s : {s : MultiIdx n (q + 1) × Fin n // ¬ s.2 ∈ s.1.1},
          (if hs : s.1.2 ∈ s.1.1.1 then termS ⟨s.1, hs⟩ else 0)) = 0 :=
        Finset.sum_eq_zero fun s _ => by simp [s.2]
      have hin : (∑ s : S, (if hs : s.1.2 ∈ s.1.1.1 then termS ⟨s.1, hs⟩ else 0)) =
          ∑ s : S, termS s :=
        Finset.sum_congr rfl fun s _ => by simp [s.2]
      rw [hsplit, hnot, add_zero, hin]
    rw [h1, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun I _ => ?_
    have h2 : (∑ j : Fin n, if hs : j ∈ I.1 then termS ⟨(I, j), hs⟩ else 0) =
        ∑ j ∈ I.1, if hs : j ∈ I.1 then termS ⟨(I, j), hs⟩ else 0 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by simp [hj]
    rw [h2, ← Finset.sum_attach I.1]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [j.2, ↓reduceDIte]
    rfl
  have hrhs_P : (∑ K : MultiIdx n q, ∑ j : Fin n,
      ∫ x, star (((w.ofLp K : L2Fn n) : Cn n → ℂ) x) *
        dPartial j (fun y => formCoeffExt (fun I => V I y) j K) x) =
      ∑ p : P, termKJ p.1 := by
    rw [← Fintype.sum_prod_type termKJ]
    have hsplit := (Fintype.sum_subtype_add_sum_subtype
      (fun p : MultiIdx n q × Fin n => p.2 ∈ p.1.1) termKJ).symm
    have hmem0 : (∑ p : {p : MultiIdx n q × Fin n // p.2 ∈ p.1.1}, termKJ p.1) = 0 := by
      refine Finset.sum_eq_zero fun p _ => ?_
      dsimp only [termKJ]
      have h0 : (fun y => formCoeffExt (fun I => V I y) p.1.2 p.1.1) = fun _ => 0 := by
        ext y; exact formCoeffExt_of_mem _ p.2
      simp [h0, dPartial_const]
    rw [hsplit, hmem0, zero_add]
  rw [hlhs_S, hrhs_P, ← e.sum_comp termS]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases p with ⟨⟨K, j⟩, hj⟩
  have hjK : j ∉ K.1 := hj
  let I_ins : MultiIdx n (q + 1) := ⟨insert j K.1, by rw [Finset.card_insert_of_notMem hjK, K.2]⟩
  have her_eq : I_ins.erase j (Finset.mem_insert_self j K.1) = K := by
    ext x; simp [I_ins, MultiIdx.erase, Finset.erase_insert hjK]
  have hw_eq : wedgeSign I_ins.1 j = wedgeSign K.1 j := wedgeSign_insert_self K.1 j
  have hext_eq : (fun y => formCoeffExt (fun I => V I y) j K) =
      fun y => wedgeSign K.1 j * V I_ins y := by
    ext y; exact formCoeffExt_of_notMem _ hjK
  change wedgeSign I_ins.1 j *
      (∫ x, star (((w.ofLp (I_ins.erase j (Finset.mem_insert_self j K.1)) : L2Fn n) : Cn n → ℂ) x) *
        dPartial j (V I_ins) x) =
    ∫ x, star (((w.ofLp K : L2Fn n) : Cn n → ℂ) x) *
      dPartial j (fun y => formCoeffExt (fun I => V I y) j K) x
  rw [her_eq, hw_eq, hext_eq, ← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  have hdiff : DifferentiableAt ℝ (V I_ins) x :=
    (hV I_ins).1.contDiffAt.differentiableAt (by simp)
  rw [dPartial_const_mul_at j (wedgeSign K.1 j) hdiff]
  ring

/-- `L²` convergence of boundedly truncated continuous compactly supported functions on `D`. -/
private lemma tendsto_l2Fn_trunc {n : ℕ} {D K_supp : Set (Cn n)} (hD_open : IsOpen D)
    {F : Cn n → ℂ} (hF_cont : Continuous F) (hF_cs : HasCompactSupport F)
    (hF_tsupp : tsupport F ⊆ K_supp)
    {θ : ℕ → Cn n → ℝ}
    (hθ_test : ∀ m, IsTestFn D (fun x => (θ m x : ℂ) * F x))
    (hθ_bound : ∀ m x, 0 ≤ θ m x ∧ θ m x ≤ 1)
    (hθ_out : ∀ m x, x ∈ K_supp → x ∉ D → θ m x = 0)
    (hθ_in : ∀ x, x ∈ D → x ∈ K_supp → Tendsto (fun m => θ m x) atTop (𝓝 1)) :
    let hF_lp : MemLp (D.indicator F) 2 volume :=
      (hF_cont.memLp_of_hasCompactSupport hF_cs).indicator hD_open.measurableSet
    Tendsto
      (fun m => testFnToL2 (φ := fun x => (θ m x : ℂ) * F x)
        (hθ_test m).1.continuous (hθ_test m).2.1)
      atTop (𝓝 (hF_lp.toLp (D.indicator F))) := by
  intro hF_lp
  let f : L2Fn n := hF_lp.toLp (D.indicator F)
  let fm : ℕ → L2Fn n := fun m =>
    testFnToL2 (φ := fun x => (θ m x : ℂ) * F x) (hθ_test m).1.continuous (hθ_test m).2.1
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hε_sq : 0 < ε ^ 2 := sq_pos_of_pos hε
  -- Pointwise convergence of `‖(θ m x) * F x - D.indicator F x‖ ^ 2` to `0`
  have hpt : ∀ x : Cn n,
      Tendsto (fun m => ‖(θ m x : ℂ) * F x - D.indicator F x‖ ^ 2) atTop (𝓝 0) := by
    intro x
    have h0 : (0 : ℝ) = ‖(0 : ℂ)‖ ^ 2 := by simp
    rw [h0]
    refine ((continuous_norm.pow 2).tendsto 0).comp ?_
    by_cases hxK : x ∈ K_supp
    · by_cases hxD : x ∈ D
      · rw [Set.indicator_of_mem hxD]
        have h1 : Tendsto (fun m => (θ m x : ℂ) * F x - F x) atTop
            (𝓝 (((1 : ℝ) : ℂ) * F x - F x)) :=
          (((Complex.continuous_ofReal.tendsto 1).comp (hθ_in x hxD hxK)).mul_const (F x)).sub_const _
        simpa using h1
      · rw [Set.indicator_of_notMem hxD]
        exact tendsto_const_nhds.congr' (Eventually.of_forall fun m => by simp [hθ_out m x hxK hxD])
    · have hFx : F x = 0 := image_eq_zero_of_notMem_tsupport fun hm => hxK (hF_tsupp hm)
      have hind0 : D.indicator F x = 0 := by
        by_cases hxD : x ∈ D <;> simp [hxD, hFx]
      exact tendsto_const_nhds.congr' (Eventually.of_forall fun m => by simp [hFx, hind0])
  -- Dominated convergence by `4 * ‖F x‖ ^ 2`
  have hdom_int : Integrable (fun x : Cn n => 4 * ‖F x‖ ^ 2) volume := by
    refine Integrable.const_mul ?_ 4
    have hsq_cs : HasCompactSupport (fun x : Cn n => ‖F x‖ ^ 2) :=
      HasCompactSupport.of_support_subset_isCompact hF_cs fun x hx => by
        refine subset_tsupport F fun h0 => hx ?_
        simp [h0]
    exact (hF_cont.norm.pow 2).integrable_of_hasCompactSupport hsq_cs
  have hmeas : ∀ m : ℕ,
      AEStronglyMeasurable (fun x : Cn n => ‖(θ m x : ℂ) * F x - D.indicator F x‖ ^ 2) volume := by
    intro m
    have h1 : AEStronglyMeasurable (fun x : Cn n => (θ m x : ℂ) * F x) volume :=
      (hθ_test m).1.continuous.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (D.indicator F) volume :=
      hF_cont.aestronglyMeasurable.indicator hD_open.measurableSet
    exact ((h1.sub h2).norm.pow 2)
  have hbound : ∀ m : ℕ, ∀ᵐ x ∂volume,
      ‖‖(θ m x : ℂ) * F x - D.indicator F x‖ ^ 2‖ ≤ 4 * ‖F x‖ ^ 2 := by
    intro m
    refine Eventually.of_forall fun x => ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hb := hθ_bound m x
    have hn1 : ‖(θ m x : ℂ) * F x‖ ≤ ‖F x‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1]
      exact mul_le_of_le_one_left (norm_nonneg _) hb.2
    have hn2 : ‖D.indicator F x‖ ≤ ‖F x‖ := by
      by_cases hx : x ∈ D <;> simp [hx]
    have htri : ‖(θ m x : ℂ) * F x - D.indicator F x‖ ≤ 2 * ‖F x‖ := by
      calc ‖(θ m x : ℂ) * F x - D.indicator F x‖
          ≤ ‖(θ m x : ℂ) * F x‖ + ‖D.indicator F x‖ := norm_sub_le _ _
        _ ≤ ‖F x‖ + ‖F x‖ := add_le_add hn1 hn2
        _ = 2 * ‖F x‖ := by ring
    calc ‖(θ m x : ℂ) * F x - D.indicator F x‖ ^ 2
        ≤ (2 * ‖F x‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) htri 2
      _ = 4 * ‖F x‖ ^ 2 := by ring
  have hint_lim : Tendsto
      (fun m => ∫ x : Cn n, ‖(θ m x : ℂ) * F x - D.indicator F x‖ ^ 2)
      atTop (𝓝 (∫ _ : Cn n, (0 : ℝ))) :=
    tendsto_integral_of_dominated_convergence (fun x => 4 * ‖F x‖ ^ 2)
      hmeas hdom_int hbound (Eventually.of_forall hpt)
  rw [integral_zero] at hint_lim
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hint_lim) (ε ^ 2) hε_sq
  refine ⟨N, fun m hm => ?_⟩
  have hnorm_sq : ‖fm m - f‖ ^ 2 =
      ∫ x : Cn n, ‖(θ m x : ℂ) * F x - D.indicator F x‖ ^ 2 := by
    rw [← L2Fn.integral_norm_sq (fm m - f)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (fm m) f,
      coeFn_testFnToL2 (hθ_test m).1.continuous (hθ_test m).2.1,
      hF_lp.coeFn_toLp] with x hsub hfm hf
    dsimp only [fm, f] at hsub ⊢
    rw [hsub, Pi.sub_apply, hfm, hf]
  have hlt : ‖fm m - f‖ ^ 2 < ε ^ 2 := by
    have hd := hN m hm
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _),
      ← hnorm_sq] at hd
    exact hd
  rw [dist_eq_norm]
  change ‖fm m - f‖ < ε
  nlinarith [norm_nonneg (fm m - f)]

/-- If `U` is globally smooth on `ℂⁿ`, compactly supported in `K_supp ⊆ B₁`, and satisfies
the pointwise Morrey–Kohn normal contraction `∑_j ∂_j ρ · U_{j K} = 0` on `B₁`, then
`u = E₀(U|_D)` belongs to `InV D u`. -/
private lemma inV_of_tangential_smooth {n q : ℕ} {D B₁ K_supp : Set (Cn n)}
    (hD_open : IsOpen D) (hB₁_open : IsOpen B₁)
    (hK_cpt : IsCompact K_supp) (hK_sub : K_supp ⊆ B₁)
    {ρ : Cn n → ℝ} (hρ_smooth : ContDiffOn ℝ (∞ : ℕ∞ω) ρ B₁)
    (hρ_D : ∀ z ∈ B₁, z ∈ D ↔ ρ z < 0)
    {U : MultiIdx n (q + 1) → Cn n → ℂ}
    (hU_smooth : ∀ I, ContDiff ℝ (∞ : ℕ∞ω) (U I))
    (hU_tsupp : ∀ I, tsupport (U I) ⊆ K_supp)
    (hU_contract : ∀ z ∈ B₁, ∀ K : MultiIdx n q,
      (∑ j : Fin n,
        dPartial j (fun y => (ρ y : ℂ)) z * formCoeffExt (fun I => U I z) j K) = 0) :
    ∃ u : L2Form n (q + 1), InV D u ∧
      ∀ I : MultiIdx n (q + 1),
        ((u.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume] D.indicator (U I) := by
  have hK_closed : IsClosed K_supp := hK_cpt.isClosed
  have hU_cs : ∀ I, HasCompactSupport (U I) := fun I =>
    HasCompactSupport.of_support_subset_isCompact hK_cpt
      ((subset_tsupport (U I)).trans (hU_tsupp I))
  -- Construct `u : L2Form n (q + 1)` as `D.indicator (U I)`
  have hU_lp : ∀ I, MemLp (D.indicator (U I)) 2 volume := fun I =>
    ((hU_smooth I).continuous.memLp_of_hasCompactSupport (hU_cs I)).indicator hD_open.measurableSet
  let u : L2Form n (q + 1) := WithLp.toLp 2 fun I => (hU_lp I).toLp (D.indicator (U I))
  have hu_ae_all : ∀ I, ((u.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume] D.indicator (U I) :=
    fun I => (hU_lp I).coeFn_toLp
  have hu_supp : SupportedIn D u := by
    intro I
    filter_upwards [ae_restrict_of_ae (hu_ae_all I),
      ae_restrict_mem hD_open.measurableSet.compl] with x hx hxD
    rw [hx, Pi.zero_apply, Set.indicator_of_notMem hxD]
  have hu_ae_D : ∀ I, ((u.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D] U I := by
    intro I
    filter_upwards [ae_restrict_of_ae (hu_ae_all I),
      ae_restrict_mem hD_open.measurableSet] with x hx hxD
    rw [hx, Set.indicator_of_mem hxD]
  -- Part 1: `IsDbar D u f` via `isDbar_of_contDiffOn`
  let F_dbar : MultiIdx n (q + 1 + 1) → Cn n → ℂ := classicalDbarCoeff U
  have hF_smooth : ∀ J, ContDiff ℝ (∞ : ℕ∞ω) (F_dbar J) := by
    intro J
    unfold F_dbar classicalDbarCoeff
    exact ContDiff.sum fun j _ => contDiff_const.mul
      (contDiff_dbarPartial (hU_smooth _) (by simp) j.1)
  have hF_cs : ∀ J, HasCompactSupport (F_dbar J) := by
    intro J
    refine HasCompactSupport.of_support_subset_isCompact hK_cpt
      ((subset_tsupport _).trans (closure_minimal (fun x hx => ?_) hK_closed))
    by_contra hxK
    have h0 : ∀ j ∈ J.1.attach, dbarPartial j.1 (U (J.erase j.1 j.2)) x = 0 := fun j _ =>
      image_eq_zero_of_notMem_tsupport fun hm =>
        hxK (hU_tsupp _ (tsupport_dbarPartial_subset j.1 _ hm))
    exact hx (by unfold F_dbar classicalDbarCoeff; simp [h0])
  have hF_lp : ∀ J, MemLp (D.indicator (F_dbar J)) 2 volume := fun J =>
    ((hF_smooth J).continuous.memLp_of_hasCompactSupport (hF_cs J)).indicator hD_open.measurableSet
  let f : L2Form n (q + 1 + 1) := WithLp.toLp 2 fun J => (hF_lp J).toLp (D.indicator (F_dbar J))
  have hf_supp : SupportedIn D f := by
    intro J
    filter_upwards [ae_restrict_of_ae (hF_lp J).coeFn_toLp,
      ae_restrict_mem hD_open.measurableSet.compl] with x hx hxD
    rw [hx, Pi.zero_apply, Set.indicator_of_notMem hxD]
  have hf_ae_D : ∀ J, ((f.ofLp J : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D] F_dbar J := by
    intro J
    filter_upwards [ae_restrict_of_ae (hF_lp J).coeFn_toLp,
      ae_restrict_mem hD_open.measurableSet] with x hx hxD
    rw [hx, Set.indicator_of_mem hxD]
  have hu_dbar : IsDbar D u f :=
    isDbar_of_contDiffOn hD_open U hf_supp
      (fun I => ((hU_smooth I).of_le (by simp)).contDiffOn) hu_ae_D hf_ae_D
  -- Part 2: `IsDbarStar D u g` via interior smooth truncations `θ_m = bump_m ∘ ρ`
  let G : MultiIdx n q → Cn n → ℂ := classicalDbarStarCoeff U
  have hG_smooth : ∀ K, ContDiff ℝ (∞ : ℕ∞ω) (G K) := by
    intro K
    unfold G classicalDbarStarCoeff
    exact (ContDiff.sum fun j _ =>
      contDiff_dPartial (contDiff_formCoeffExt hU_smooth j K) (by simp) j).neg
  have hG_tsupp : ∀ K, tsupport (G K) ⊆ K_supp := by
    intro K
    refine closure_minimal (fun x hx => ?_) hK_closed
    by_contra hxK
    have h0 : ∀ j : Fin n, dPartial j (fun y => formCoeffExt (fun I => U I y) j K) x = 0 :=
      fun j => image_eq_zero_of_notMem_tsupport fun hm =>
        hxK (tsupport_formCoeffExt_subset U j K hK_closed hU_tsupp
          (tsupport_dPartial_subset j _ hm))
    exact hx (by unfold G classicalDbarStarCoeff; simp [h0])
  have hG_cs : ∀ K, HasCompactSupport (G K) := fun K =>
    HasCompactSupport.of_support_subset_isCompact hK_cpt
      ((subset_tsupport (G K)).trans (hG_tsupp K))
  have hG_lp : ∀ K, MemLp (D.indicator (G K)) 2 volume := fun K =>
    ((hG_smooth K).continuous.memLp_of_hasCompactSupport (hG_cs K)).indicator hD_open.measurableSet
  let g : L2Form n q := WithLp.toLp 2 fun K => (hG_lp K).toLp (D.indicator (G K))
  -- Lower bound `-M ≤ ρ z` on compact `K_supp ⊆ B₁`
  have hρ_cont_K : ContinuousOn ρ K_supp := hρ_smooth.continuousOn.mono hK_sub
  obtain ⟨M₀, hM₀⟩ : ∃ M₀ : ℝ, ∀ z ∈ K_supp, -M₀ ≤ ρ z := by
    by_cases hne : K_supp.Nonempty
    · obtain ⟨z₀, hz₀, hmin⟩ :=
        (hK_cpt.image_of_continuousOn hρ_cont_K).exists_isLeast (hne.image ρ)
      rcases hz₀ with ⟨w₀, hw₀, rfl⟩
      exact ⟨-ρ w₀, fun z hz => by linarith [hmin ⟨z, hz, rfl⟩]⟩
    · exact ⟨0, fun z hz => (hne ⟨z, hz⟩).elim⟩
  let M : ℝ := max M₀ 0 + 2
  have hM_gt_one : 1 < M := by dsimp [M]; linarith [le_max_right M₀ 0]
  have hρ_ge_negM : ∀ z ∈ K_supp, -M ≤ ρ z := fun z hz => by
    have := hM₀ z hz
    have : M₀ ≤ max M₀ 0 := le_max_left M₀ 0
    dsimp [M]; linarith
  -- Define 1D smooth bumps `bump m : ℝ → ℝ` equal to `1` on `[-M, -ε_m]` and `0` on `[-ε_m / 2, ∞)`
  let εseq : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 2)
  have hε_pos : ∀ m, 0 < εseq m := fun m => by dsimp [εseq]; positivity
  have hε_lt_one : ∀ m, εseq m < 1 := fun m => by
    dsimp [εseq]
    rw [div_lt_one (by positivity)]
    linarith
  let bump : ℕ → ContDiffBump (-M) := fun m =>
    ⟨M - εseq m, M - εseq m / 2, by linarith [hε_lt_one m], by linarith [hε_pos m]⟩
  let θ : ℕ → Cn n → ℝ := fun m z =>
    open Classical in if z ∈ B₁ then bump m (ρ z) else 0
  have hθ_bound : ∀ m z, 0 ≤ θ m z ∧ θ m z ≤ 1 := by
    intro m z
    dsimp only [θ]
    split_ifs
    · exact ⟨(bump m).nonneg, (bump m).le_one⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hθ_out : ∀ m z, z ∈ K_supp → z ∉ D → θ m z = 0 := by
    intro m z hzK hzD
    have hzB₁ : z ∈ B₁ := hK_sub hzK
    have hρ_nonneg : 0 ≤ ρ z := le_of_not_gt fun hlt => hzD ((hρ_D z hzB₁).mpr hlt)
    dsimp only [θ]
    simp only [hzB₁, ↓reduceIte]
    by_contra hne
    have hmem_supp : ρ z ∈ Function.support (bump m) := hne
    rw [(bump m).support_eq, Metric.mem_ball, Real.dist_eq] at hmem_supp
    have hrOut : (bump m).rOut = M - εseq m / 2 := rfl
    have := (abs_lt.mp hmem_supp).2
    linarith [hε_pos m]
  have hθ_in : ∀ z, z ∈ D → z ∈ K_supp → Tendsto (fun m => θ m z) atTop (𝓝 1) := by
    intro z hzD hzK
    have hzB₁ : z ∈ B₁ := hK_sub hzK
    have hρ_neg : ρ z < 0 := (hρ_D z hzB₁).mp hzD
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / (-ρ z))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop N] with m hm
    dsimp only [θ]
    simp only [hzB₁, ↓reduceIte]
    refine ((bump m).one_of_mem_closedBall ?_).symm
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    have hε_le : εseq m ≤ -ρ z := by
      have hm_gt : 1 / (-ρ z) < (m : ℝ) + 2 := by
        calc 1 / (-ρ z) < (N : ℝ) := hN
          _ ≤ (m : ℝ) := Nat.cast_le.mpr hm
          _ ≤ (m : ℝ) + 2 := by linarith
      have hpos : 0 < -ρ z := neg_pos.mpr hρ_neg
      have hmul := (div_lt_iff₀ hpos).mp hm_gt
      dsimp only [εseq]
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hrIn : (bump m).rIn = M - εseq m := rfl
    rw [hrIn]
    constructor <;> linarith [hρ_ge_negM z hzK]
  -- Smoothness and compact support inside `D` for `(θ m) * F` whenever `tsupport F ⊆ K_supp`
  have hθ_mul_isTest : ∀ (F : Cn n → ℂ), ContDiff ℝ (∞ : ℕ∞ω) F →
      tsupport F ⊆ K_supp → ∀ m, IsTestFn D (fun z => (θ m z : ℂ) * F z) := by
    intro F hF_cd hF_ts m
    -- Smoothness on `B₁` and on `K_suppᶜ`
    have hcd : ContDiff ℝ (∞ : ℕ∞ω) (fun z => (θ m z : ℂ) * F z) := by
      rw [contDiff_iff_contDiffAt]
      intro z
      by_cases hzB₁ : z ∈ B₁
      · have heq : (fun y => (θ m y : ℂ) * F y) =ᶠ[𝓝 z]
            fun y => ((bump m (ρ y) : ℝ) : ℂ) * F y := by
          filter_upwards [hB₁_open.mem_nhds hzB₁] with y hy
          dsimp only [θ]
          simp only [hy, ↓reduceIte]
        have hcomp_cd : ContDiffAt ℝ (∞ : ℕ∞ω)
            (fun y => ((bump m (ρ y) : ℝ) : ℂ) * F y) z := by
          have hb_cd : ContDiff ℝ (∞ : ℕ∞ω) (bump m : ℝ → ℝ) := (bump m).contDiff
          have hρ_cd : ContDiffAt ℝ (∞ : ℕ∞ω) ρ z :=
            hρ_smooth.contDiffAt (hB₁_open.mem_nhds hzB₁)
          exact ((Complex.ofRealCLM.contDiff.comp hb_cd).contDiffAt.comp z hρ_cd).mul
            hF_cd.contDiffAt
        exact hcomp_cd.congr_of_eventuallyEq heq
      · have hz_notK : z ∉ K_supp := fun hzK => hzB₁ (hK_sub hzK)
        have heq0 : (fun y => (θ m y : ℂ) * F y) =ᶠ[𝓝 z] 0 := by
          filter_upwards [hK_closed.isOpen_compl.mem_nhds hz_notK] with y hy
          have hFy : F y = 0 := image_eq_zero_of_notMem_tsupport fun hm => hy (hF_ts hm)
          simp [hFy]
        exact contDiffAt_const.congr_of_eventuallyEq heq0
    -- Support lies in the closed compact subset `K_m := {z ∈ K_supp | ρ z ≤ -εseq m / 2} ⊆ D`
    let Km : Set (Cn n) := {z ∈ K_supp | ρ z ≤ -εseq m / 2}
    have hKm_closed : IsClosed Km :=
      hρ_cont_K.preimage_isClosed_of_isClosed hK_closed isClosed_Iic
    have hKm_cpt : IsCompact Km := hK_cpt.of_isClosed_subset hKm_closed fun _ hz => hz.1
    have hsupp_sub : Function.support (fun z => (θ m z : ℂ) * F z) ⊆ Km := by
      intro z hz
      rw [Function.mem_support] at hz
      have hzF : F z ≠ 0 := right_ne_zero_of_mul hz
      have hzK : z ∈ K_supp := hF_ts (subset_tsupport F hzF)
      have hzB₁ : z ∈ B₁ := hK_sub hzK
      have hθ_ne : bump m (ρ z) ≠ 0 := by
        intro hb0
        apply hz
        dsimp only [θ]
        simp [hzB₁, hb0]
      have hmem_ball : ρ z ∈ Metric.ball (-M) (M - εseq m / 2) := by
        rw [← (bump m).support_eq]
        exact hθ_ne
      rw [Metric.mem_ball, Real.dist_eq] at hmem_ball
      exact ⟨hzK, by linarith [(abs_lt.mp hmem_ball).2]⟩
    have htsupp_Km : tsupport (fun z => (θ m z : ℂ) * F z) ⊆ Km :=
      closure_minimal hsupp_sub hKm_closed
    have hKm_D : Km ⊆ D := fun z ⟨hzK, hρ_le⟩ =>
      (hρ_D z (hK_sub hzK)).mpr (lt_of_le_of_lt hρ_le (by linarith [hε_pos m]))
    exact ⟨hcd, HasCompactSupport.of_support_subset_isCompact hKm_cpt hsupp_sub,
      htsupp_Km.trans hKm_D⟩
  -- Define `U_m` and check `classicalDbarStarCoeff (U_m m) K = (θ m) * G K`
  let U_m : ℕ → MultiIdx n (q + 1) → Cn n → ℂ := fun m I z => (θ m z : ℂ) * U I z
  have hUm_test : ∀ m I, IsTestFn D (U_m m I) := fun m I =>
    hθ_mul_isTest (U I) (hU_smooth I) (hU_tsupp I) m
  have hGm_test : ∀ m K, IsTestFn D (fun z => (θ m z : ℂ) * G K z) := fun m K =>
    hθ_mul_isTest (G K) (hG_smooth K) (hG_tsupp K) m
  have hGm_eq : ∀ m K, classicalDbarStarCoeff (U_m m) K = fun z => (θ m z : ℂ) * G K z := by
    intro m K
    ext z
    by_cases hzB₁ : z ∈ B₁
    · -- On `B₁`, apply product rule + chain rule + Morrey–Kohn normal contraction
      have hterm_eq : ∀ j : Fin n,
          dPartial j (fun y => formCoeffExt (fun I => U_m m I y) j K) z =
            (fderiv ℝ (bump m) (ρ z) 1 : ℂ) *
                (dPartial j (fun y => (ρ y : ℂ)) z * formCoeffExt (fun I => U I z) j K) +
              (θ m z : ℂ) * dPartial j (fun y => formCoeffExt (fun I => U I y) j K) z := by
        intro j
        have hev : (fun y => formCoeffExt (fun I => U_m m I y) j K) =ᶠ[𝓝 z]
            fun y => (bump m (ρ y) : ℂ) * formCoeffExt (fun I => U I y) j K := by
          filter_upwards [hB₁_open.mem_nhds hzB₁] with y hy
          dsimp only [U_m, θ]
          simp only [hy, ↓reduceIte]
          unfold formCoeffExt
          split_ifs <;> ring
        have hfd_eq : fderiv ℝ (fun y => formCoeffExt (fun I => U_m m I y) j K) z =
            fderiv ℝ (fun y => (bump m (ρ y) : ℂ) * formCoeffExt (fun I => U I y) j K) z :=
          hev.fderiv_eq
        have hdp_eq : dPartial j (fun y => formCoeffExt (fun I => U_m m I y) j K) z =
            dPartial j (fun y => (bump m (ρ y) : ℂ) * formCoeffExt (fun I => U I y) j K) z := by
          unfold dPartial; rw [hfd_eq]
        have hb_cd : ContDiff ℝ (∞ : ℕ∞ω) (bump m : ℝ → ℝ) := (bump m).contDiff
        have hb_diff : DifferentiableAt ℝ (bump m : ℝ → ℝ) (ρ z) :=
          hb_cd.contDiffAt.differentiableAt (by simp)
        have hρ_diff : DifferentiableAt ℝ ρ z :=
          (hρ_smooth.contDiffAt (hB₁_open.mem_nhds hzB₁)).differentiableAt (by simp)
        have hθ_diff : DifferentiableAt ℝ (fun y => (bump m (ρ y) : ℂ)) z :=
          Complex.ofRealCLM.differentiableAt.comp z (hb_diff.comp z hρ_diff)
        have hU_diff : DifferentiableAt ℝ (fun y => formCoeffExt (fun I => U I y) j K) z :=
          (contDiff_formCoeffExt hU_smooth j K).contDiffAt.differentiableAt (by simp)
        rw [hdp_eq, dPartial_mul_at j hθ_diff hU_diff, dPartial_comp_real j hb_diff hρ_diff]
        dsimp only [θ]
        simp only [hzB₁, ↓reduceIte]
        ring
      unfold G classicalDbarStarCoeff
      simp_rw [hterm_eq]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, hU_contract z hzB₁ K, mul_zero, zero_add,
        ← Finset.mul_sum]
      ring
    · -- Outside `B₁` (hence outside `K_supp`), both sides vanish in a neighborhood of `z`
      have hz_notK : z ∉ K_supp := fun hzK => hzB₁ (hK_sub hzK)
      have hG0 : G K z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz_notK (hG_tsupp K hm)
      have hUm0 : ∀ j : Fin n,
          dPartial j (fun y => formCoeffExt (fun I => U_m m I y) j K) z = 0 := by
        intro j
        have hev0 : (fun y => formCoeffExt (fun I => U_m m I y) j K) =ᶠ[𝓝 z] 0 := by
          filter_upwards [hK_closed.isOpen_compl.mem_nhds hz_notK] with y hy
          have hUy : ∀ I, U_m m I y = 0 := fun I => by
            have h0 : U I y = 0 :=
              image_eq_zero_of_notMem_tsupport fun hm => hy (hU_tsupp I hm)
            simp [U_m, h0]
          unfold formCoeffExt
          split_ifs <;> simp [hUy]
        unfold dPartial
        rw [hev0.fderiv_eq]
        simp
      unfold classicalDbarStarCoeff
      simp [hUm0, hG0]
  -- Pass `IsDbarStar D (u_m m) (g_m m)` to the `L²` limit as `m → ∞`
  let u_seq : ℕ → L2Form n (q + 1) := fun m => testFormToL2 (U_m m) (hUm_test m)
  let g_seq : ℕ → L2Form n q := fun m =>
    testFormToL2 (classicalDbarStarCoeff (U_m m)) (isTestFn_classicalDbarStarCoeff (hUm_test m))
  have h_star_seq : ∀ m, IsDbarStar D (u_seq m) (g_seq m) := fun m =>
    isDbarStar_testForm (U_m m) (hUm_test m)
  have hu_lim : Tendsto u_seq atTop (𝓝 u) := by
    have hcoord : Tendsto (fun m I => (u_seq m).ofLp I) atTop (𝓝 (fun I => u.ofLp I)) :=
      tendsto_pi_nhds.mpr fun I =>
        tendsto_l2Fn_trunc hD_open (hU_smooth I).continuous (hU_cs I) (hU_tsupp I)
          (fun m => hUm_test m I) hθ_bound hθ_out hθ_in
    exact ((PiLp.continuous_toLp 2 (fun _ : MultiIdx n (q + 1) => L2Fn n)).tendsto _).comp hcoord
  have hg_lim : Tendsto g_seq atTop (𝓝 g) := by
    have hcoord : Tendsto (fun m K => (g_seq m).ofLp K) atTop (𝓝 (fun K => g.ofLp K)) := by
      refine tendsto_pi_nhds.mpr fun K => ?_
      have hg_congr : (fun m => (g_seq m).ofLp K) =
          fun m => testFnToL2 (φ := fun z => (θ m z : ℂ) * G K z)
            (hGm_test m K).1.continuous (hGm_test m K).2.1 := by
        ext m : 1
        rw [testFormToL2_ofLp, Lp.ext_iff]
        filter_upwards [coeFn_testFnToL2 (isTestFn_classicalDbarStarCoeff (hUm_test m) K).1.continuous
            (isTestFn_classicalDbarStarCoeff (hUm_test m) K).2.1,
          coeFn_testFnToL2 (hGm_test m K).1.continuous (hGm_test m K).2.1] with z hz1 hz2
        rw [hz1, hz2, hGm_eq m K]
      rw [hg_congr]
      exact tendsto_l2Fn_trunc hD_open (hG_smooth K).continuous (hG_cs K) (hG_tsupp K)
        (fun m => hGm_test m K) hθ_bound hθ_out hθ_in
    exact ((PiLp.continuous_toLp 2 (fun _ : MultiIdx n q => L2Fn n)).tendsto _).comp hcoord
  have hu_dbarStar : IsDbarStar D u g :=
    (isClosed_isDbarStar D q).isSeqClosed h_star_seq (hu_lim.prodMk_nhds hg_lim)
  exact ⟨u, ⟨hu_supp, ⟨f, hu_dbar⟩, ⟨g, hu_dbarStar⟩⟩, hu_ae_all⟩

/-! ### 3. Local tangential smooth `(0, q+1)`-form construction near `p ∈ frontier D` -/

private noncomputable def unitBallVol (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : Cn n) 1)).toReal

private lemma unitBallVol_pos (n : ℕ) : 0 < unitBallVol n :=
  ENNReal.toReal_pos
    (Metric.measure_ball_pos volume (0 : Cn n) zero_lt_one).ne'
    measure_ball_lt_top.ne

private lemma volume_ball_eq {n : ℕ} (x : Cn n) {r : ℝ} (hr : 0 < r) :
    volume (Metric.ball x r) = ENNReal.ofReal (r ^ (2 * n) * unitBallVol n) := by
  rw [volume.addHaar_ball_of_pos x hr, finrank_real_cn,
    ← ENNReal.ofReal_toReal (measure_ball_lt_top (x := (0 : Cn n)) (r := 1)).ne,
    ← ENNReal.ofReal_mul (pow_nonneg hr.le _)]
  rfl

private lemma sum_setLIntegral_le_of_disjoint {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {S : ℕ → Set α} {A : Set α} (hS_meas : ∀ k, MeasurableSet (S k))
    (hS_disj : ∀ i j, i ≠ j → Disjoint (S i) (S j)) (hS_sub : ∀ k, S k ⊆ A)
    (F : α → ℝ≥0∞) (K : ℕ) :
    (∑ k ∈ Finset.range K, ∫⁻ x in S k, F x ∂μ) ≤ ∫⁻ x in A, F x ∂μ := by
  have h_eq : ∀ m : ℕ,
      (∑ k ∈ Finset.range m, ∫⁻ x in S k, F x ∂μ) =
        ∫⁻ x in (⋃ k ∈ Finset.range m, S k), F x ∂μ := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
        have hunion : (⋃ k ∈ Finset.range (m + 1), S k) =
            (⋃ k ∈ Finset.range m, S k) ∪ S m := by
          ext x
          simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_range]
          constructor
          · rintro ⟨k, hk, hxk⟩
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
            · exact Or.inl ⟨k, hlt, hxk⟩
            · exact Or.inr hxk
          · rintro (⟨k, hk, hxk⟩ | hxm)
            · exact ⟨k, Nat.lt_succ_of_lt hk, hxk⟩
            · exact ⟨m, Nat.lt_succ_self m, hxm⟩
        have hdisj_m : Disjoint (⋃ k ∈ Finset.range m, S k) (S m) :=
          Set.disjoint_iUnion₂_left.mpr fun k hk =>
            hS_disj k m (ne_of_lt (Finset.mem_range.mp hk))
        rw [Finset.sum_range_succ, ih, hunion,
          Measure.restrict_union hdisj_m (hS_meas m), lintegral_add_measure]
  rw [h_eq K]
  exact lintegral_mono' (Measure.restrict_mono
    (Set.iUnion₂_subset fun k _ => hS_sub k) le_rfl) le_rfl

private lemma exists_harmonic_shift_ge {M : ℝ} (hM : 0 < M) (B : ℝ) :
    ∃ K : ℕ, B ≤ ∑ k ∈ Finset.range K, ((k : ℝ) + M)⁻¹ := by
  let N₀ : ℕ := Nat.ceil M + 1
  have hN₀_pos : 1 ≤ N₀ := Nat.le_add_left 1 _
  have hN₀_real_pos : (0 : ℝ) < (N₀ : ℝ) := by exact_mod_cast hN₀_pos
  have hM_le : M ≤ (N₀ : ℝ) := by
    dsimp [N₀]
    push_cast
    linarith [Nat.le_ceil M]
  have h_doubling : ∀ m : ℕ,
      (m : ℝ) / 3 ≤ ∑ k ∈ Finset.range (N₀ * 2 ^ m), ((k : ℝ) + (N₀ : ℝ))⁻¹ := by
    intro m
    induction m with
    | zero =>
        simp only [Nat.cast_zero, zero_div]
        exact Finset.sum_nonneg fun k _ => by positivity
    | succ m ih =>
        have hpow_pos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        have hL_pos_nat : 1 ≤ N₀ * 2 ^ m := Nat.mul_pos hN₀_pos hpow_pos
        let L_nat : ℕ := N₀ * 2 ^ m
        have hL_pos : (0 : ℝ) < (L_nat : ℝ) := by exact_mod_cast hL_pos_nat
        have hN₀_le_L : (N₀ : ℝ) ≤ (L_nat : ℝ) := by
          dsimp [L_nat]
          push_cast
          have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          nlinarith
        have hsplit_len : N₀ * 2 ^ (m + 1) = L_nat + L_nat := by
          dsimp [L_nat]; ring
        rw [hsplit_len, Finset.sum_range_add]
        have htail : (1 : ℝ) / 3 ≤
            ∑ j ∈ Finset.range L_nat, (((L_nat + j : ℕ) : ℝ) + (N₀ : ℝ))⁻¹ := by
          have hterm : ∀ j ∈ Finset.range L_nat,
              (3 * (L_nat : ℝ))⁻¹ ≤ (((L_nat + j : ℕ) : ℝ) + (N₀ : ℝ))⁻¹ := by
            intro j hj
            have hj_lt : (j : ℝ) < (L_nat : ℝ) := by exact_mod_cast Finset.mem_range.mp hj
            have hpos_d : 0 < ((L_nat + j : ℕ) : ℝ) + (N₀ : ℝ) := by positivity
            have hle_d : ((L_nat + j : ℕ) : ℝ) + (N₀ : ℝ) ≤ 3 * (L_nat : ℝ) := by
              push_cast; linarith
            exact inv_anti₀ hpos_d hle_d
          calc (1 : ℝ) / 3
              = (L_nat : ℝ) * (3 * (L_nat : ℝ))⁻¹ := by field_simp [hL_pos.ne']
            _ = ∑ _ ∈ Finset.range L_nat, (3 * (L_nat : ℝ))⁻¹ := by
                  simp [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ∑ j ∈ Finset.range L_nat, (((L_nat + j : ℕ) : ℝ) + (N₀ : ℝ))⁻¹ :=
                  Finset.sum_le_sum hterm
        have hm_succ : ((m + 1 : ℕ) : ℝ) / 3 = (m : ℝ) / 3 + 1 / 3 := by push_cast; ring
        rw [hm_succ]
        exact add_le_add ih htail
  let m_big : ℕ := Nat.ceil (3 * max B 0) + 1
  refine ⟨N₀ * 2 ^ m_big, ?_⟩
  have hm_ge : B ≤ (m_big : ℝ) / 3 := by
    dsimp [m_big]
    push_cast
    have h1 : 3 * max B 0 ≤ (Nat.ceil (3 * max B 0) : ℝ) := Nat.le_ceil _
    have h2 : B ≤ max B 0 := le_max_left B 0
    linarith
  refine hm_ge.trans ((h_doubling m_big).trans (Finset.sum_le_sum fun k _ => ?_))
  exact inv_anti₀ (by positivity) (by linarith)

private lemma inv_ell_ge_of_rpow_two {c_low r_base : ℝ} (hc : 0 < c_low) (hr : 0 < r_base) :
    ∃ M_log : ℝ, 0 < M_log ∧ ∀ (k : ℕ) {t : ℝ},
      c_low * (r_base * (2⁻¹ : ℝ) ^ k) ≤ t → t < 1 →
      ((k : ℝ) + M_log)⁻¹ ≤ (ell t) ^ (-1 : ℝ) := by
  let A : ℝ := Real.exp 1 / (c_low * r_base)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  let M_log : ℝ := max (Real.log A) 0 + 1
  refine ⟨M_log, by dsimp [M_log]; positivity, fun k {t} ht_ge ht_lt1 => ?_⟩
  have ht_pos : 0 < t := lt_of_lt_of_le (by positivity) ht_ge
  have hell_pos : 0 < ell t := zero_lt_one.trans (one_lt_ell_of_pos_of_lt_one ht_pos ht_lt1)
  have hdiv_le : Real.exp 1 / t ≤ A * (2 : ℝ) ^ k := by
    calc Real.exp 1 / t
        ≤ Real.exp 1 / (c_low * (r_base * (2⁻¹ : ℝ) ^ k)) :=
          div_le_div_of_nonneg_left (Real.exp_pos 1).le (by positivity) ht_ge
      _ = A * (2 : ℝ) ^ k := by
          dsimp [A]
          rw [inv_pow]
          field_simp [hc.ne', hr.ne']
  have hlog2_le : Real.log 2 ≤ 1 := by
    calc Real.log 2 ≤ Real.log (Real.exp 1) :=
          Real.log_le_log zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
      _ = 1 := Real.log_exp 1
  have hell_le : ell t ≤ (k : ℝ) + M_log := by
    unfold ell
    calc Real.log (Real.exp 1 / t)
        ≤ Real.log (A * (2 : ℝ) ^ k) :=
          Real.log_le_log (div_pos (Real.exp_pos 1) ht_pos) hdiv_le
      _ = Real.log A + (k : ℝ) * Real.log 2 := by
          rw [Real.log_mul hA_pos.ne' (by positivity), Real.log_pow]
      _ ≤ max (Real.log A) 0 + (k : ℝ) * 1 :=
          add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg k))
      _ ≤ (k : ℝ) + M_log := by dsimp [M_log]; linarith
  rw [Real.rpow_neg_one]
  exact inv_anti₀ hell_pos hell_le

private lemma half_pow_le_of_lt {i j : ℕ} (hij : i < j) :
    (2⁻¹ : ℝ) ^ j ≤ (1 / 2) * (2⁻¹ : ℝ) ^ i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hij
  have hd_le : (2⁻¹ : ℝ) ^ d ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hpow_eq : (2⁻¹ : ℝ) ^ (i + d + 1) = (1 / 2) * ((2⁻¹ : ℝ) ^ i * (2⁻¹ : ℝ) ^ d) := by
    rw [pow_succ, pow_add]; ring
  rw [hpow_eq]
  have hprod : (2⁻¹ : ℝ) ^ i * (2⁻¹ : ℝ) ^ d ≤ (2⁻¹ : ℝ) ^ i :=
    mul_le_of_le_one_right (by positivity) hd_le
  linarith

private lemma exists_nat_step_mem_Ico {f : ℕ → ℝ} {a b : ℝ} {M : ℕ}
    (hf0 : f 0 < a) (hfM : a ≤ f M) (hstep : ∀ m < M, f (m + 1) - f m ≤ b - a) :
    ∃ m ∈ Finset.range (M + 1), a ≤ f m ∧ f m < b := by
  induction M with
  | zero => linarith
  | succ M ih =>
      by_cases hM : a ≤ f M
      · obtain ⟨m, hm_mem, hm_ab⟩ := ih hM (fun m hm => hstep m (Nat.lt_succ_of_lt hm))
        exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hm_mem)), hm_ab⟩
      · have hlt_M : f M < a := not_le.mp hM
        have hdiff := hstep M (Nat.lt_succ_self M)
        exact ⟨M + 1, Finset.mem_range.mpr (Nat.lt_succ_self (M + 1)), hfM, by linarith⟩

private lemma isPseudoconvex_ball_center {n : ℕ} (p : Cn n) {r : ℝ} (hr : 0 < r) :
    IsPseudoconvex (Metric.ball p r) := by
  rcases ball_isPseudoconvex n with ⟨_, u₀, hu₀_psh, hu₀_exh⟩
  let T : Cn n → Cn n := fun z => r⁻¹ • (z - p)
  let T_inv : Cn n → Cn n := fun w => p + r • w
  have hT_cont : Continuous T := by fun_prop
  have hTinv_cont : Continuous T_inv := by fun_prop
  have h_left : ∀ z : Cn n, T_inv (T z) = z := fun z => by
    dsimp [T, T_inv]
    rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul, add_sub_cancel]
  have h_right : ∀ w : Cn n, T (T_inv w) = w := fun w => by
    dsimp [T, T_inv]
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  have h_mem : ∀ z : Cn n, z ∈ Metric.ball p r ↔ T z ∈ Metric.ball (0 : Cn n) 1 := fun z => by
    rw [Metric.mem_ball, Metric.mem_ball, dist_eq_norm, dist_zero_right]
    dsimp [T]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    exact ⟨fun h => (inv_mul_lt_iff₀ hr).mpr (by linarith),
      fun h => by have := (inv_mul_lt_iff₀ hr).mp h; linarith⟩
  refine ⟨Metric.isOpen_ball, fun z => u₀ (T z), ?_, fun c => ?_⟩
  · refine ⟨hu₀_psh.1.comp hT_cont.continuousOn (fun z hz => (h_mem z).mp hz),
      fun a b hdisc => ?_⟩
    have hT_disc : ∀ ζ : ℂ, T (a + ζ • b) = T a + ζ • (r⁻¹ • b) := fun ζ => by
      ext i
      simp [T, Complex.real_smul]
      ring
    have hdisc₀ : ∀ ζ : ℂ, ‖ζ‖ ≤ 1 → T a + ζ • (r⁻¹ • b) ∈ Metric.ball (0 : Cn n) 1 :=
      fun ζ hζ => hT_disc ζ ▸ (h_mem _).mp (hdisc ζ hζ)
    simpa [hT_disc] using hu₀_psh.2 (T a) (r⁻¹ • b) hdisc₀
  · have heq : {z : Cn n | z ∈ Metric.ball p r ∧ u₀ (T z) ≤ c} =
        T_inv '' {w : Cn n | w ∈ Metric.ball (0 : Cn n) 1 ∧ u₀ w ≤ c} := by
      ext z
      constructor
      · rintro ⟨hz, hu⟩
        exact ⟨T z, ⟨(h_mem z).mp hz, hu⟩, h_left z⟩
      · rintro ⟨w, ⟨hw, hu⟩, rfl⟩
        exact ⟨(h_mem (T_inv w)).mpr (by rwa [h_right w]), by rwa [h_right w]⟩
    rw [heq]
    exact (hu₀_exh c).image hTinv_cont

private lemma contDiffAt_complex_div {n : ℕ} {f g : Cn n → ℂ} {z : Cn n}
    (hf : ContDiffAt ℝ (∞ : ℕ∞ω) f z) (hg : ContDiffAt ℝ (∞ : ℕ∞ω) g z) (hgz : g z ≠ 0) :
    ContDiffAt ℝ (∞ : ℕ∞ω) (fun y => f y / g y) z := by
  let g_re : Cn n → ℝ := fun y => (g y).re
  let g_im : Cn n → ℝ := fun y => (g y).im
  let g_nsq : Cn n → ℝ := fun y => g_re y * g_re y + g_im y * g_im y
  have hg_re : ContDiffAt ℝ (∞ : ℕ∞ω) g_re z :=
    (Complex.reCLM.contDiff.contDiffAt (x := g z)).comp z hg
  have hg_im : ContDiffAt ℝ (∞ : ℕ∞ω) g_im z :=
    (Complex.imCLM.contDiff.contDiffAt (x := g z)).comp z hg
  have hg_nsq : ContDiffAt ℝ (∞ : ℕ∞ω) g_nsq z :=
    (hg_re.mul hg_re).add (hg_im.mul hg_im)
  have hnsq_pos : ∀ {w : ℂ}, w ≠ 0 → 0 < w.re * w.re + w.im * w.im := by
    intro w hw
    by_contra hle
    push Not at hle
    have hre0 : w.re = 0 := by nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
    have him0 : w.im = 0 := by nlinarith [mul_self_nonneg w.re, mul_self_nonneg w.im]
    exact hw (Complex.ext hre0 him0)
  have hgz_nsq : g_nsq z ≠ 0 := (hnsq_pos hgz).ne'
  let inv_nsq : Cn n → ℝ := fun y => (1 : ℝ) / g_nsq y
  have hinv_nsq : ContDiffAt ℝ (∞ : ℕ∞ω) inv_nsq z :=
    (contDiffAt_const (c := (1 : ℝ))).div hg_nsq hgz_nsq
  let inv_g : Cn n → ℂ := fun y =>
    ((g_re y * inv_nsq y : ℝ) : ℂ) - Complex.I * ((g_im y * inv_nsq y : ℝ) : ℂ)
  have hinv_cd : ContDiffAt ℝ (∞ : ℕ∞ω) inv_g z := by
    have h1 : ContDiffAt ℝ (∞ : ℕ∞ω) (fun y => ((g_re y * inv_nsq y : ℝ) : ℂ)) z :=
      (Complex.ofRealCLM.contDiff.contDiffAt (x := g_re z * inv_nsq z)).comp z
        (hg_re.mul hinv_nsq)
    have h2 : ContDiffAt ℝ (∞ : ℕ∞ω) (fun y => ((g_im y * inv_nsq y : ℝ) : ℂ)) z :=
      (Complex.ofRealCLM.contDiff.contDiffAt (x := g_im z * inv_nsq z)).comp z
        (hg_im.mul hinv_nsq)
    exact h1.sub ((contDiffAt_const (c := Complex.I)).mul h2)
  refine (hf.mul hinv_cd).congr_of_eventuallyEq ?_
  have hg_ev : ∀ᶠ y in 𝓝 z, g y ∈ ({0}ᶜ : Set ℂ) :=
    hg.continuousAt (isOpen_compl_singleton.mem_nhds hgz)
  filter_upwards [hg_ev] with y hy
  have hy_ne0 : g y ≠ 0 := by simpa using hy
  have hy_pos : 0 < g_nsq y := hnsq_pos hy_ne0
  have h_cancel_real : g_nsq y * inv_nsq y = 1 := by
    dsimp only [inv_nsq]
    field_simp [hy_pos.ne']
  have h_cancel_c : (g_nsq y : ℂ) * (inv_nsq y : ℂ) = 1 := by exact_mod_cast h_cancel_real
  have hgy_decomp : g y = ((g y).re : ℂ) + Complex.I * ((g y).im : ℂ) := by
    apply Complex.ext <;> simp
  have hmul_one : inv_g y * g y = 1 := by
    calc inv_g y * g y
        = inv_g y * (((g y).re : ℂ) + Complex.I * ((g y).im : ℂ)) :=
          congrArg (fun w => inv_g y * w) hgy_decomp
      _ = (((g y).re : ℂ) * ((g y).re : ℂ) -
            (Complex.I * Complex.I) * (((g y).im : ℂ) * ((g y).im : ℂ))) *
            (inv_nsq y : ℂ) := by
          dsimp only [inv_g, g_re, g_im]; push_cast; ring
      _ = (g_nsq y : ℂ) * (inv_nsq y : ℂ) := by
          rw [Complex.I_mul_I]; dsimp only [g_nsq, g_re, g_im]; push_cast; ring
      _ = 1 := h_cancel_c
  have hinv_eq : (g y)⁻¹ = inv_g y := inv_eq_of_mul_eq_one_left hmul_one
  show f y / g y = f y * inv_g y
  rw [div_eq_mul_inv, hinv_eq]

/-- Given a local `C^∞` defining function `ρ` for `D` at `p ∈ frontier D ∩ W₀`, constructs a
globally smooth defining function `ρ_glob` near `p`, a unit outward direction `e` with uniform
Lipschitz and directional derivative bounds on `B(p, 3 r₀)`, and a globally smooth tangential
`(0, q+1)`-form `U` supported in `closedBall p (2 r₀) ⊆ W₀` with `U I₀ = 1` on `B(p, r₀)`. -/
private lemma exists_local_tangential_data {n q : ℕ} (hq : q + 1 < n)
    {D W₀ : Set (Cn n)} (hW₀_open : IsOpen W₀)
    {p : Cn n} (hp : p ∈ frontier D) (hpW₀ : p ∈ W₀)
    {ρ : Cn n → ℝ} (hρ : IsLocalDefiningFunction ∞ D p ρ) :
    ∃ (r₀ : ℝ), 0 < r₀ ∧ r₀ < 1 / 4 ∧ Metric.closedBall p (4 * r₀) ⊆ W₀ ∧
    ∃ (ρ_glob : Cn n → ℝ), ContDiff ℝ (∞ : ℕ∞ω) ρ_glob ∧
      (∀ z ∈ Metric.ball p (3 * r₀), z ∈ D ↔ ρ_glob z < 0) ∧
      (∀ z ∈ Metric.ball p (3 * r₀), z ∈ frontier D → ρ_glob z = 0) ∧
      ρ_glob p = 0 ∧
    ∃ (e : Cn n) (c₀ L : ℝ), ‖e‖ = 1 ∧ 0 < c₀ ∧ 2 * c₀ ≤ L ∧
      (∀ x ∈ Metric.ball p (3 * r₀), ∀ y ∈ Metric.ball p (3 * r₀),
        |ρ_glob x - ρ_glob y| ≤ L * ‖x - y‖) ∧
      (∀ (w : Cn n) (t₁ t₂ : ℝ), t₁ ≤ t₂ →
        (∀ s ∈ Set.Icc t₁ t₂, w + s • e ∈ Metric.ball p (3 * r₀)) →
        (c₀ / 2) * (t₂ - t₁) ≤ ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e) ∧
          ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e) ≤ 2 * c₀ * (t₂ - t₁)) ∧
    ∃ (I₀ : MultiIdx n (q + 1)) (U : MultiIdx n (q + 1) → Cn n → ℂ),
      (∀ I, ContDiff ℝ (∞ : ℕ∞ω) (U I)) ∧
      (∀ I, tsupport (U I) ⊆ Metric.closedBall p (2 * r₀)) ∧
      (∀ z ∈ Metric.ball p (3 * r₀), ∀ K : MultiIdx n q,
        (∑ j : Fin n,
          dPartial j (fun y => (ρ_glob y : ℂ)) z * formCoeffExt (fun I => U I z) j K) = 0) ∧
      (∀ z ∈ Metric.ball p r₀, U I₀ z = 1) := by
  obtain ⟨V, hV_open, hpV, hρ_V, hρ_D_V, hρ_fr_V⟩ := hρ.exists_open_nhds
  have hfd_p_ne : fderiv ℝ ρ p ≠ 0 := by rcases hρ with ⟨_, _, _, _, hne⟩; exact hne
  -- Globalize `ρ` on a neighborhood inside `V ∩ W₀`
  obtain ⟨r_VW, hr_VW_pos, hball_VW⟩ :=
    Metric.isOpen_iff.mp (hV_open.inter hW₀_open) p ⟨hpV, hpW₀⟩
  let r₁ : ℝ := r_VW / 2
  have hr₁_pos : 0 < r₁ := half_pos hr_VW_pos
  have hcb_VW : Metric.closedBall p r₁ ⊆ V ∩ W₀ :=
    (Metric.closedBall_subset_ball (half_lt_self hr_VW_pos)).trans hball_VW
  let ψ_V : ContDiffBump p := ⟨3 * r₁ / 4, 7 * r₁ / 8, by positivity, by linarith⟩
  let ρ_glob : Cn n → ℝ := fun z => open Classical in if z ∈ V then ψ_V z * ρ z else 0
  have hρ_glob_smooth : ContDiff ℝ (∞ : ℕ∞ω) ρ_glob := by
    refine contDiff_iff_contDiffAt.mpr fun x => ?_
    by_cases hx_cb : x ∈ Metric.closedBall p (7 * r₁ / 8)
    · have hxV : x ∈ V := (hcb_VW (Metric.closedBall_subset_closedBall (by linarith) hx_cb)).1
      have hψV_cd : ContDiff ℝ (∞ : ℕ∞ω) (ψ_V : Cn n → ℝ) := ψ_V.contDiff
      have hcd : ContDiffAt ℝ (∞ : ℕ∞ω) (fun z => ψ_V z * ρ z) x :=
        hψV_cd.contDiffAt.mul (hρ_V.contDiffAt (hV_open.mem_nhds hxV))
      refine hcd.congr_of_eventuallyEq ?_
      filter_upwards [hV_open.mem_nhds hxV] with y hyV
      dsimp only [ρ_glob]
      simp only [hyV, ↓reduceIte]
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hx_cb] with y hy
      have hdist : 7 * r₁ / 8 < dist y p := not_le.mp ( by simpa [Metric.mem_closedBall] using hy )
      have hψ0 : ψ_V y = 0 := ψ_V.zero_of_le_dist hdist.le
      dsimp only [ρ_glob]
      split_ifs <;> simp [hψ0]
  have hρ_glob_eq_on : ∀ z ∈ Metric.ball p (3 * r₁ / 4), ρ_glob z = ρ z := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall p (3 * r₁ / 4) := Metric.ball_subset_closedBall hz
    have hzV : z ∈ V :=
      (hcb_VW (Metric.closedBall_subset_closedBall (by linarith) hz_cb)).1
    have hψ1 : ψ_V z = 1 := ψ_V.one_of_mem_closedBall hz_cb
    dsimp only [ρ_glob]
    simp [hzV, hψ1]
  have hρ_glob_ev : ρ_glob =ᶠ[𝓝 p] ρ := by
    filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (by positivity : 0 < 3 * r₁ / 4))]
      with z hz
    exact hρ_glob_eq_on z hz
  have hfd_eq_p : fderiv ℝ ρ_glob p = fderiv ℝ ρ p := hρ_glob_ev.fderiv_eq
  have hfd_glob_ne : fderiv ℝ ρ_glob p ≠ 0 := hfd_eq_p.symm ▸ hfd_p_ne
  -- Find coordinate `m : Fin n` with `∂_m ρ_glob(p) ≠ 0` and unit vector `e` with `dρ_glob(p)(e) > 0`
  have hvec_ne : realLinearToVec (fderiv ℝ ρ_glob p) ≠ 0 :=
    (realLinearToVec_eq_zero_iff _).not.mpr hfd_glob_ne
  obtain ⟨m, hm_ne⟩ : ∃ m : Fin n, (realLinearToVec (fderiv ℝ ρ_glob p)).ofLp m ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hvec_ne (by ext m; exact hall m)
  rw [realLinearToVec_ofLp] at hm_ne
  let a₁ : ℝ := fderiv ℝ ρ_glob p (EuclideanSpace.single m (1 : ℂ))
  let a₂ : ℝ := fderiv ℝ ρ_glob p (EuclideanSpace.single m Complex.I)
  have ha_or : a₁ ≠ 0 ∨ a₂ ≠ 0 := by
    by_contra hboth
    push Not at hboth
    exact hm_ne (by dsimp [a₁, a₂] at hboth; simp [hboth.1, hboth.2])
  have hdp_m_ne_p : dPartial m (fun y => (ρ_glob y : ℂ)) p ≠ 0 := by
    unfold dPartial
    rw [fderiv_ofReal_comp ρ_glob p]
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply]
    intro h0
    have hsub0 : (a₁ : ℂ) - Complex.I * (a₂ : ℂ) = 0 := by
      have := mul_eq_zero.mp h0
      rcases this with hhalf | hsub
      · norm_num at hhalf
      · exact hsub
    have ha₁0 : a₁ = 0 := by
      have hre := congrArg Complex.re hsub0
      simpa using hre
    have ha₂0 : a₂ = 0 := by
      have him := congrArg Complex.im hsub0
      simp at him
      exact him
    rcases ha_or with h1 | h2
    · exact h1 ha₁0
    · exact h2 ha₂0
  obtain ⟨e, he_norm, hfd_e_pos⟩ : ∃ e : Cn n, ‖e‖ = 1 ∧ 0 < fderiv ℝ ρ_glob p e := by
    obtain ⟨w₀, hw₀⟩ : ∃ w₀ : Cn n, fderiv ℝ ρ_glob p w₀ ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hfd_glob_ne (ContinuousLinearMap.ext hall)
    let v₀ : Cn n := if 0 < fderiv ℝ ρ_glob p w₀ then w₀ else -w₀
    have hv₀_pos : 0 < fderiv ℝ ρ_glob p v₀ := by
      dsimp [v₀]
      split_ifs with hpos
      · exact hpos
      · rw [map_neg]
        have hlt : fderiv ℝ ρ_glob p w₀ < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hw₀
        linarith
    have hv₀_ne : v₀ ≠ 0 := fun h0 => by simp [h0] at hv₀_pos
    have hv₀_norm_pos : 0 < ‖v₀‖ := norm_pos_iff.mpr hv₀_ne
    refine ⟨‖v₀‖⁻¹ • v₀, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv₀_norm_pos.le),
        inv_mul_cancel₀ hv₀_norm_pos.ne']
    · rw [map_smul, smul_eq_mul]
      exact mul_pos (inv_pos.mpr hv₀_norm_pos) hv₀_pos
  let c₀ : ℝ := fderiv ℝ ρ_glob p e
  have hc₀_pos : 0 < c₀ := hfd_e_pos
  let L : ℝ := max (‖fderiv ℝ ρ_glob p‖ + 1) (2 * c₀)
  have hL_ge : 2 * c₀ ≤ L := le_max_right _ _
  -- Choose `I₀ : MultiIdx n (q + 1)` with `m ∉ I₀.1`
  have hcard_er : (Finset.univ.erase m : Finset (Fin n)).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ m), Finset.card_univ, Fintype.card_fin]
  have hle_card : q + 1 ≤ (Finset.univ.erase m : Finset (Fin n)).card := by
    rw [hcard_er]; omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hle_card
  let I₀ : MultiIdx n (q + 1) := ⟨S₀, hS₀_card⟩
  have hm_not_I₀ : m ∉ I₀.1 := fun hm => (Finset.notMem_erase m Finset.univ) (hS₀_sub hm)
  -- Shrink to a ball `Metric.ball p r_all` on which all derivative bounds hold simultaneously
  have hfd_smooth : ContDiff ℝ (∞ : ℕ∞ω) (fderiv ℝ ρ_glob) :=
    hρ_glob_smooth.fderiv_right (by simp)
  have hfd_cont : Continuous (fderiv ℝ ρ_glob) := hfd_smooth.continuous
  have hdp_smooth : ∀ j : Fin n, ContDiff ℝ (∞ : ℕ∞ω) (dPartial j (fun y => (ρ_glob y : ℂ))) :=
    fun j => contDiff_dPartial (Complex.ofRealCLM.contDiff.comp hρ_glob_smooth) (by simp) j
  let Ω_good : Set (Cn n) :=
    Metric.ball p (3 * r₁ / 4) ∩
      ({z | dPartial m (fun y => (ρ_glob y : ℂ)) z ≠ 0} ∩
        ({z | c₀ / 2 < fderiv ℝ ρ_glob z e ∧ fderiv ℝ ρ_glob z e < 2 * c₀} ∩
          {z | ‖fderiv ℝ ρ_glob z‖ < L}))
  have hΩ_open : IsOpen Ω_good :=
    Metric.isOpen_ball.inter
      (((hdp_smooth m).continuous.isOpen_preimage {0}ᶜ isOpen_compl_singleton).inter
        (((isOpen_lt (continuous_const : Continuous fun _ : Cn n => c₀ / 2)
              (((ContinuousLinearMap.apply ℝ ℝ e).continuous).comp hfd_cont)).inter
          (isOpen_lt (((ContinuousLinearMap.apply ℝ ℝ e).continuous).comp hfd_cont)
              (continuous_const : Continuous fun _ : Cn n => 2 * c₀))).inter
          (isOpen_lt (continuous_norm.comp hfd_cont)
              (continuous_const : Continuous fun _ : Cn n => L))))
  have hp_Ω : p ∈ Ω_good := by
    refine ⟨Metric.mem_ball_self (by positivity), hdp_m_ne_p, ⟨?_, ?_⟩, ?_⟩
    · dsimp [c₀]; linarith
    · dsimp [c₀]; linarith
    · dsimp [L]; linarith [le_max_left (‖fderiv ℝ ρ_glob p‖ + 1) (2 * c₀)]
  obtain ⟨r_all, hr_all_pos, hball_good⟩ := Metric.isOpen_iff.mp hΩ_open p hp_Ω
  let r₀ : ℝ := min (r_all / 5) (1 / 8)
  have hr₀_pos : 0 < r₀ := lt_min (by positivity) (by norm_num)
  have hr₀_lt : r₀ < 1 / 4 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have h4r₀_good : Metric.closedBall p (4 * r₀) ⊆ Ω_good := by
    have hlt : 4 * r₀ < r_all := by
      have : r₀ ≤ r_all / 5 := min_le_left _ _
      linarith
    exact (Metric.closedBall_subset_ball hlt).trans hball_good
  have hcb_W₀ : Metric.closedBall p (4 * r₀) ⊆ W₀ := by
    intro z hz
    have hz_b : z ∈ Metric.ball p (3 * r₁ / 4) := (h4r₀_good hz).1
    have hz_cb1 : z ∈ Metric.closedBall p r₁ :=
      Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz_b)
    exact (hcb_VW hz_cb1).2
  have hB₁_good : Metric.ball p (3 * r₀) ⊆ Ω_good :=
    (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by linarith))).trans h4r₀_good
  have hρ_D_B₁ : ∀ z ∈ Metric.ball p (3 * r₀), z ∈ D ↔ ρ_glob z < 0 := by
    intro z hz
    have hz_b : z ∈ Metric.ball p (3 * r₁ / 4) := (hB₁_good hz).1
    have hzV : z ∈ V :=
      (hcb_VW (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz_b))).1
    rw [hρ_glob_eq_on z hz_b, hρ_D_V z hzV]
  have hρ_fr_B₁ : ∀ z ∈ Metric.ball p (3 * r₀), z ∈ frontier D → ρ_glob z = 0 := by
    intro z hz hzfr
    have hz_b : z ∈ Metric.ball p (3 * r₁ / 4) := (hB₁_good hz).1
    have hzV : z ∈ V :=
      (hcb_VW (Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz_b))).1
    rw [hρ_glob_eq_on z hz_b, hρ_fr_V z hzV hzfr]
  have hρ_p0 : ρ_glob p = 0 := hρ_fr_B₁ p (Metric.mem_ball_self (by positivity)) hp
  -- Prove Lipschitz and directional bounds on `Metric.ball p (3 * r₀)` via 1D MVT
  have hρ_diff : Differentiable ℝ ρ_glob := hρ_glob_smooth.differentiable (by simp)
  have hρ_lip : ∀ x ∈ Metric.ball p (3 * r₀), ∀ y ∈ Metric.ball p (3 * r₀),
      |ρ_glob x - ρ_glob y| ≤ L * ‖x - y‖ := by
    intro x hx y hy
    let γ : ℝ → ℝ := fun t => ρ_glob (y + t • (x - y))
    have hγ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivAt γ (fderiv ℝ ρ_glob (y + t • (x - y)) (x - y)) t := by
      intro t _
      have hpath : HasDerivAt (fun t : ℝ => y + t • (x - y)) (x - y) t := by
        simpa [one_smul] using ((hasDerivAt_id' t).smul_const (x - y)).const_add y
      exact (hρ_diff _).hasFDerivAt.comp_hasDerivAt t hpath
    have hγ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖fderiv ℝ ρ_glob (y + t • (x - y)) (x - y)‖ ≤ L * ‖x - y‖ := by
      intro t ht
      have hconv_pt : (1 - t) • y + t • x ∈ Metric.ball p (3 * r₀) :=
        convex_ball p (3 * r₀) hy hx (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
      have hpt_eq : y + t • (x - y) = (1 - t) • y + t • x := by module
      have hmem_Ω : y + t • (x - y) ∈ Ω_good := hB₁_good (hpt_eq.symm ▸ hconv_pt)
      have hnorm_fd : ‖fderiv ℝ ρ_glob (y + t • (x - y))‖ ≤ L := hmem_Ω.2.2.2.le
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_right hnorm_fd (norm_nonneg _))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t ht => (hγ_deriv t ht).hasDerivWithinAt) hγ_bound (convex_Icc 0 1)
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    have hγ1 : γ 1 = ρ_glob x := by simp [γ]
    have hγ0 : γ 0 = ρ_glob y := by simp [γ]
    rw [hγ1, hγ0, sub_zero, Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one] at hmvt
    exact hmvt
  have hρ_dir : ∀ (w : Cn n) (t₁ t₂ : ℝ), t₁ ≤ t₂ →
      (∀ s ∈ Set.Icc t₁ t₂, w + s • e ∈ Metric.ball p (3 * r₀)) →
      (c₀ / 2) * (t₂ - t₁) ≤ ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e) ∧
        ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e) ≤ 2 * c₀ * (t₂ - t₁) := by
    intro w t₁ t₂ ht hseg
    let g : ℝ → ℝ := fun s => ρ_glob (w + s • e) - (5 * c₀ / 4) * s
    have hg_deriv : ∀ s ∈ Set.Icc t₁ t₂,
        HasDerivAt g (fderiv ℝ ρ_glob (w + s • e) e - 5 * c₀ / 4) s := by
      intro s _
      have hpath : HasDerivAt (fun s : ℝ => w + s • e) e s := by
        simpa [one_smul] using ((hasDerivAt_id' s).smul_const e).const_add w
      have hlin : HasDerivAt (fun s : ℝ => (5 * c₀ / 4) * s) (5 * c₀ / 4) s := by
        simpa using (hasDerivAt_id' s).const_mul (5 * c₀ / 4)
      exact ((hρ_diff _).hasFDerivAt.comp_hasDerivAt s hpath).sub hlin
    have hg_bound : ∀ s ∈ Set.Icc t₁ t₂,
        ‖fderiv ℝ ρ_glob (w + s • e) e - 5 * c₀ / 4‖ ≤ 3 * c₀ / 4 := by
      intro s hs
      have hmem_Ω : w + s • e ∈ Ω_good := hB₁_good (hseg s hs)
      rcases hmem_Ω.2.2.1 with ⟨hlo, hhi⟩
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith, by linarith⟩
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun s hs => (hg_deriv s hs).hasDerivWithinAt) hg_bound (convex_Icc t₁ t₂)
      (Set.left_mem_Icc.mpr ht) (Set.right_mem_Icc.mpr ht)
    have hgt : g t₂ - g t₁ =
        (ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e)) - (5 * c₀ / 4) * (t₂ - t₁) := by
      dsimp [g]; ring
    rw [hgt, Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.mpr ht), abs_le] at hmvt
    exact ⟨by linarith [hmvt.1], by linarith [hmvt.2]⟩
  -- Construct smooth tangential coefficients `U`
  let χ_bump : ContDiffBump p := ⟨r₀, 2 * r₀, hr₀_pos, by linarith⟩
  let ψ_α : ContDiffBump p := ⟨5 * r₀ / 2, 11 * r₀ / 4, by positivity, by linarith⟩
  let α : Fin n → Cn n → ℂ := fun l z =>
    (ψ_α z : ℂ) *
      (-dPartial l (fun y => (ρ_glob y : ℂ)) z / dPartial m (fun y => (ρ_glob y : ℂ)) z)
  have hα_smooth : ∀ l : Fin n, ContDiff ℝ (∞ : ℕ∞ω) (α l) := by
    intro l
    refine contDiff_iff_contDiffAt.mpr fun z => ?_
    by_cases hz_cb : z ∈ Metric.closedBall p (11 * r₀ / 4)
    · have hz_Ω : z ∈ Ω_good :=
        h4r₀_good (Metric.closedBall_subset_closedBall (by linarith) hz_cb)
      have hden_ne : dPartial m (fun y => (ρ_glob y : ℂ)) z ≠ 0 := hz_Ω.2.1
      have hψα_cd : ContDiff ℝ (∞ : ℕ∞ω) (ψ_α : Cn n → ℝ) := ψ_α.contDiff
      have hψ_cd : ContDiffAt ℝ (∞ : ℕ∞ω) (fun y => (ψ_α y : ℂ)) z :=
        (Complex.ofRealCLM.contDiff.comp hψα_cd).contDiffAt
      exact hψ_cd.mul (contDiffAt_complex_div (hdp_smooth l).contDiffAt.neg
        (hdp_smooth m).contDiffAt hden_ne)
    · refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq ?_
      filter_upwards [Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz_cb] with y hy
      have hdist : 11 * r₀ / 4 < dist y p := not_le.mp (by simpa [Metric.mem_closedBall] using hy)
      have hψ0 : ψ_α y = 0 := ψ_α.zero_of_le_dist hdist.le
      simp [α, hψ0]
  let U : MultiIdx n (q + 1) → Cn n → ℂ := fun I => tangentialFormCoeff m I₀ χ_bump α I
  have hχ_cd : ContDiff ℝ (∞ : ℕ∞ω) (χ_bump : Cn n → ℝ) := χ_bump.contDiff
  have hχ_smooth : ContDiff ℝ (∞ : ℕ∞ω) (fun z => (χ_bump z : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp hχ_cd
  have hU_smooth : ∀ I, ContDiff ℝ (∞ : ℕ∞ω) (U I) := by
    intro I
    dsimp only [U, tangentialFormCoeff]
    refine ContDiff.add ?_ (ContDiff.sum fun l _ => ?_)
    · split_ifs
      · exact hχ_smooth
      · exact contDiff_const
    · split_ifs
      · exact ((hχ_smooth.mul contDiff_const).mul contDiff_const).mul (hα_smooth l)
      · exact contDiff_const
  have hU_tsupp : ∀ I, tsupport (U I) ⊆ Metric.closedBall p (2 * r₀) := by
    intro I
    refine closure_minimal (fun z hz => ?_) Metric.isClosed_closedBall
    by_contra hz_not
    have hdist : 2 * r₀ < dist z p := not_le.mp (by simpa [Metric.mem_closedBall] using hz_not)
    have hχ0 : χ_bump z = 0 := χ_bump.zero_of_le_dist hdist.le
    exact hz (by simp [U, tangentialFormCoeff, hχ0])
  have hU_contract : ∀ z ∈ Metric.ball p (3 * r₀), ∀ K : MultiIdx n q,
      (∑ j : Fin n,
        dPartial j (fun y => (ρ_glob y : ℂ)) z * formCoeffExt (fun I => U I z) j K) = 0 := by
    intro z hz K
    refine tangentialFormCoeff_contract_eq_zero hm_not_I₀ χ_bump α
      (fun j => dPartial j (fun y => (ρ_glob y : ℂ)) z) z ?_ K
    by_cases hz_mid : z ∈ Metric.closedBall p (5 * r₀ / 2)
    · right
      have hden_ne : dPartial m (fun y => (ρ_glob y : ℂ)) z ≠ 0 := (hB₁_good hz).2.1
      have hψ1 : ψ_α z = 1 := ψ_α.one_of_mem_closedBall hz_mid
      refine ⟨hden_ne, fun l _ => ?_⟩
      simp [α, hψ1]
    · left
      have hdist : 5 * r₀ / 2 < dist z p := not_le.mp (by simpa [Metric.mem_closedBall] using hz_mid)
      exact χ_bump.zero_of_le_dist (by linarith)
  have hU_one : ∀ z ∈ Metric.ball p r₀, U I₀ z = 1 := by
    intro z hz
    rw [show U I₀ z = tangentialFormCoeff m I₀ χ_bump α I₀ z from rfl,
      tangentialFormCoeff_at_base hm_not_I₀]
    have hχ1 : χ_bump z = 1 := χ_bump.one_of_mem_closedBall (Metric.ball_subset_closedBall hz)
    simp [hχ1]
  exact ⟨r₀, hr₀_pos, hr₀_lt, hcb_W₀, ρ_glob, hρ_glob_smooth, hρ_D_B₁, hρ_fr_B₁, hρ_p0,
    e, c₀, L, he_norm, hc₀_pos, hL_ge, hρ_lip, hρ_dir,
    I₀, U, hU_smooth, hU_tsupp, hU_contract, hU_one⟩

/-! ### 4. Dyadic `ρ`-shell volume lower bound and logarithmic divergence -/

private lemma bdist_bounds_of_mem_shell {n : ℕ} {D : Set (Cn n)}
    {p : Cn n} (hp : p ∈ frontier D) {δ : ℝ} (_hδ_pos : 0 < δ)
    {ρ_glob : Cn n → ℝ} (hρ_smooth : ContDiff ℝ (∞ : ℕ∞ω) ρ_glob)
    (hρ_D : ∀ z ∈ Metric.ball p δ, z ∈ D ↔ ρ_glob z < 0)
    (hρ_fr : ∀ z ∈ Metric.ball p δ, z ∈ frontier D → ρ_glob z = 0)
    {e : Cn n} {c₀ L : ℝ} (he_norm : ‖e‖ = 1) (hc₀ : 0 < c₀) (hL : 2 * c₀ ≤ L)
    (hρ_lip : ∀ x ∈ Metric.ball p δ, ∀ y ∈ Metric.ball p δ, |ρ_glob x - ρ_glob y| ≤ L * ‖x - y‖)
    (hρ_dir : ∀ (w : Cn n) (t₁ t₂ : ℝ), t₁ ≤ t₂ →
      (∀ s ∈ Set.Icc t₁ t₂, w + s • e ∈ Metric.ball p δ) →
      (c₀ / 2) * (t₂ - t₁) ≤ ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e) ∧
        ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e) ≤ 2 * c₀ * (t₂ - t₁))
    {r : ℝ} (hr_pos : 0 < r) (hr_δ : 16 * r ≤ δ / 4)
    {z : Cn n} (hz_ball : z ∈ Metric.ball p (δ / 2))
    (hz_lo : -2 * c₀ * r ≤ ρ_glob z) (hz_hi : ρ_glob z < -c₀ * r) :
    (c₀ / L) * r ≤ bdist D z ∧ bdist D z ≤ 5 * r := by
  have hL_pos : 0 < L := by linarith
  have hcL_le : c₀ / L ≤ 1 / 2 := (div_le_iff₀ hL_pos).mpr (by linarith)
  have hfr_ne : (frontier D).Nonempty := ⟨p, hp⟩
  have hz_δ : z ∈ Metric.ball p δ := Metric.ball_subset_ball (by linarith) hz_ball
  refine ⟨?_, ?_⟩
  · refine (Metric.le_infDist hfr_ne).mpr fun w hw => ?_
    by_cases hw_δ : w ∈ Metric.ball p δ
    · have hw0 : ρ_glob w = 0 := hρ_fr w hw_δ hw
      have hlip := hρ_lip z hz_δ w hw_δ
      rw [hw0, sub_zero, ← dist_eq_norm] at hlip
      have hpos_z : c₀ * r ≤ |ρ_glob z| := by
        rw [abs_of_neg (lt_trans hz_hi (by nlinarith))]
        linarith
      rw [div_mul_eq_mul_div, div_le_iff₀ hL_pos]
      linarith [hpos_z, hlip]
    · have hw_dist : δ ≤ dist w p := not_lt.mp (by simpa [Metric.mem_ball] using hw_δ)
      have hz_dist : dist z p < δ / 2 := hz_ball
      have htri : δ / 2 ≤ dist z w := by
        have := dist_triangle p z w
        rw [dist_comm p w, dist_comm p z] at this
        linarith
      have hr_small : (c₀ / L) * r ≤ δ / 2 := by
        have h1 : (c₀ / L) * r ≤ (1 / 2) * r :=
          mul_le_mul_of_nonneg_right hcL_le hr_pos.le
        linarith
      exact hr_small.trans htri
  · let T_max : ℝ := 5 * r
    have hT_pos : 0 < T_max := by dsimp [T_max]; positivity
    have hseg_T : ∀ s ∈ Set.Icc 0 T_max, z + s • e ∈ Metric.ball p δ := by
      intro s hs
      rw [Metric.mem_ball, dist_eq_norm]
      have hz_norm : ‖z - p‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hz_ball
      have hsub : z + s • e - p = (z - p) + s • e := by abel
      rw [hsub]
      calc ‖(z - p) + s • e‖
          ≤ ‖z - p‖ + ‖s • e‖ := norm_add_le _ _
        _ = ‖z - p‖ + s := by rw [norm_smul, Real.norm_of_nonneg hs.1, he_norm, mul_one]
        _ < δ / 2 + 5 * r := by dsimp [T_max] at hs; linarith [hs.2]
        _ < δ := by linarith
    let φ_s : ℝ → ℝ := fun s => ρ_glob (z + s • e)
    have hφ_cont : ContinuousOn φ_s (Set.Icc 0 T_max) :=
      (hρ_smooth.continuous.comp
        (continuous_const.add (continuous_id.smul continuous_const))).continuousOn
    have hφ0 : φ_s 0 < 0 := by
      dsimp [φ_s]; simp only [zero_smul, add_zero]
      exact lt_trans hz_hi (by nlinarith)
    have hφT : 0 < φ_s T_max := by
      have hd := (hρ_dir z 0 T_max hT_pos.le hseg_T).1
      simp only [zero_smul, add_zero, sub_zero] at hd
      dsimp [φ_s, T_max] at hd ⊢
      nlinarith
    obtain ⟨s_star, hs_mem, hs_zero⟩ :=
      intermediate_value_Icc hT_pos.le hφ_cont ⟨hφ0.le, hφT.le⟩
    let q_pt : Cn n := z + s_star • e
    have hq_δ : q_pt ∈ Metric.ball p δ := hseg_T s_star hs_mem
    have hq_not_D : q_pt ∉ D := by
      intro hqD
      have hlt := (hρ_D q_pt hq_δ).mp hqD
      change φ_s s_star < 0 at hlt
      linarith
    have hq_cl : q_pt ∈ closure D := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      let r_rem : ℝ := δ - dist q_pt p
      have hr_rem_pos : 0 < r_rem := sub_pos.mpr (Metric.mem_ball.mp hq_δ)
      let τ : ℝ := min (ε / 2) (r_rem / 2)
      have hτ_pos : 0 < τ := lt_min (half_pos hε) (half_pos hr_rem_pos)
      have hseg_τ : ∀ u ∈ Set.Icc (-τ) 0, q_pt + u • e ∈ Metric.ball p δ := by
        intro u hu
        rw [Metric.mem_ball, dist_eq_norm]
        have hsub : q_pt + u • e - p = (q_pt - p) + u • e := by abel
        rw [hsub]
        have hu_abs : |u| ≤ τ := abs_le.mpr ⟨hu.1, by linarith [hu.2]⟩
        have hτ_rem : τ ≤ r_rem / 2 := min_le_right _ _
        have hq_norm : ‖q_pt - p‖ = dist q_pt p := (dist_eq_norm q_pt p).symm
        calc ‖(q_pt - p) + u • e‖
            ≤ ‖q_pt - p‖ + ‖u • e‖ := norm_add_le _ _
          _ = dist q_pt p + |u| := by
              rw [hq_norm, norm_smul, Real.norm_eq_abs, he_norm, mul_one]
          _ ≤ dist q_pt p + r_rem / 2 := by linarith
          _ < δ := by dsimp [r_rem] at hr_rem_pos ⊢; linarith
      have hd_τ := (hρ_dir q_pt (-τ) 0 (by linarith) hseg_τ).1
      simp only [zero_smul, add_zero, sub_neg_eq_add] at hd_τ
      have hρ_q0 : ρ_glob q_pt = 0 := hs_zero
      have hρ_neg : ρ_glob (q_pt + (-τ) • e) < 0 := by nlinarith
      have h_in_D : q_pt + (-τ) • e ∈ D :=
        (hρ_D _ (hseg_τ (-τ) ⟨le_rfl, by linarith⟩)).mpr hρ_neg
      refine ⟨q_pt + (-τ) • e, h_in_D, ?_⟩
      rw [dist_eq_norm]
      have hdiff_q : q_pt - (q_pt + (-τ) • e) = τ • e := by module
      rw [hdiff_q, norm_smul, Real.norm_of_nonneg hτ_pos.le, he_norm, mul_one]
      exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    have hq_fr : q_pt ∈ frontier D := ⟨hq_cl, fun hint => hq_not_D (interior_subset hint)⟩
    calc bdist D z ≤ dist z q_pt := Metric.infDist_le_dist_of_mem hq_fr
      _ = ‖z - (z + s_star • e)‖ := dist_eq_norm _ _
      _ = s_star := by
          have hsub : z - (z + s_star • e) = (-s_star) • e := by module
          rw [hsub, norm_smul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hs_mem.1, he_norm, mul_one]
      _ ≤ 5 * r := hs_mem.2

private lemma exists_dyadic_shells {n : ℕ} {D : Set (Cn n)} (_hD_open : IsOpen D)
    {p : Cn n} (hp : p ∈ frontier D) {δ : ℝ} (hδ_pos : 0 < δ) (_hδ_lt : δ < 1 / 4)
    {ρ_glob : Cn n → ℝ} (hρ_smooth : ContDiff ℝ (∞ : ℕ∞ω) ρ_glob)
    (hρ_D : ∀ z ∈ Metric.ball p δ, z ∈ D ↔ ρ_glob z < 0)
    (hρ_fr : ∀ z ∈ Metric.ball p δ, z ∈ frontier D → ρ_glob z = 0)
    (hρ_p0 : ρ_glob p = 0)
    {e : Cn n} {c₀ L : ℝ} (he_norm : ‖e‖ = 1) (hc₀ : 0 < c₀) (hL : 2 * c₀ ≤ L)
    (hρ_lip : ∀ x ∈ Metric.ball p δ, ∀ y ∈ Metric.ball p δ, |ρ_glob x - ρ_glob y| ≤ L * ‖x - y‖)
    (hρ_dir : ∀ (w : Cn n) (t₁ t₂ : ℝ), t₁ ≤ t₂ →
      (∀ s ∈ Set.Icc t₁ t₂, w + s • e ∈ Metric.ball p δ) →
      (c₀ / 2) * (t₂ - t₁) ≤ ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e) ∧
        ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e) ≤ 2 * c₀ * (t₂ - t₁)) :
    ∃ (r_base c_vol : ℝ) (S_shell : ℕ → Set (Cn n)),
      0 < r_base ∧ r_base ≤ 1 / 32 ∧ 16 * r_base ≤ δ / 4 ∧ 0 < c_vol ∧
      (∀ k, MeasurableSet (S_shell k)) ∧
      (∀ i j, i ≠ j → Disjoint (S_shell i) (S_shell j)) ∧
      (∀ k, S_shell k ⊆ D ∩ Metric.ball p (δ / 2)) ∧
      (∀ k, ∀ z ∈ S_shell k,
        -2 * c₀ * (r_base * (2⁻¹ : ℝ) ^ k) ≤ ρ_glob z ∧
          ρ_glob z < -c₀ * (r_base * (2⁻¹ : ℝ) ^ k)) ∧
      (∀ k, ENNReal.ofReal (c_vol * (r_base * (2⁻¹ : ℝ) ^ k)) ≤ volume (S_shell k)) ∧
      (∀ k, ∀ z ∈ S_shell k,
        (c₀ / L) * (r_base * (2⁻¹ : ℝ) ^ k) ≤ bdist D z ∧
          bdist D z ≤ 5 * (r_base * (2⁻¹ : ℝ) ^ k)) := by
  have hL_pos : 0 < L := by linarith
  let δ₀ : ℝ := min (δ / 8) ((c₀ / (16 * L)) * δ)
  have hδ₀_pos : 0 < δ₀ := lt_min (by positivity) (by positivity)
  have hδ₀_le : δ₀ ≤ δ / 8 := min_le_left _ _
  have hLδ₀_le : L * δ₀ ≤ (c₀ / 16) * δ := by
    calc L * δ₀ ≤ L * ((c₀ / (16 * L)) * δ) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
      _ = (c₀ / 16) * δ := by field_simp [hL_pos.ne']
  let r_base : ℝ := min δ₀ (min (δ / 64) (1 / 32))
  have hr_base_pos : 0 < r_base := lt_min hδ₀_pos (lt_min (by positivity) (by norm_num))
  have hr_base_32 : r_base ≤ 1 / 32 := (min_le_right _ _).trans (min_le_right _ _)
  have hr_base_δ : 16 * r_base ≤ δ / 4 := by
    have h64 : r_base ≤ δ / 64 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  let r_seq : ℕ → ℝ := fun k => r_base * (2⁻¹ : ℝ) ^ k
  have hr_pos : ∀ k, 0 < r_seq k := fun k => by dsimp [r_seq]; positivity
  have hr_le_base : ∀ k, r_seq k ≤ r_base := fun k => by
    dsimp [r_seq]
    exact mul_le_of_le_one_right hr_base_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
  let S_shell : ℕ → Set (Cn n) := fun k =>
    Metric.ball p (δ / 2) ∩ ρ_glob ⁻¹' Set.Ico (-2 * c₀ * r_seq k) (-c₀ * r_seq k)
  have hS_meas : ∀ k, MeasurableSet (S_shell k) := fun _ =>
    Metric.isOpen_ball.measurableSet.inter
      (measurableSet_Ico.preimage hρ_smooth.continuous.measurable)
  have hS_disj : ∀ i j, i ≠ j → Disjoint (S_shell i) (S_shell j) := by
    have hlt_disj : ∀ i j, i < j → Disjoint (S_shell i) (S_shell j) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun z hzi hzj => ?_
      have hpow := half_pow_le_of_lt hij
      have hr_ij : 2 * r_seq j ≤ r_seq i := by
        dsimp [r_seq]
        linarith [mul_le_mul_of_nonneg_left hpow hr_base_pos.le]
      have h_ord : -c₀ * r_seq i ≤ -2 * c₀ * r_seq j := by
        have hmul := mul_le_mul_of_nonneg_left hr_ij hc₀.le
        linarith
      linarith [hzi.2.2, hzj.2.1]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt_disj i j h
    · exact (hlt_disj j i h).symm
  have hS_sub : ∀ k, S_shell k ⊆ D ∩ Metric.ball p (δ / 2) := by
    intro k z hz
    have hz_δ : z ∈ Metric.ball p δ := Metric.ball_subset_ball (by linarith) hz.1
    have hneg : ρ_glob z < 0 := lt_trans hz.2.2 (by nlinarith [hc₀, hr_pos k])
    exact ⟨(hρ_D z hz_δ).mpr hneg, hz.1⟩
  have hS_val : ∀ k, ∀ z ∈ S_shell k,
      -2 * c₀ * r_seq k ≤ ρ_glob z ∧ ρ_glob z < -c₀ * r_seq k :=
    fun _ _ hz => hz.2
  -- Volume lower bound via discrete translation pigeonhole along `e`
  let C_N : ℝ := (8 * L * δ₀) / c₀ + 23 * r_base
  have hC_N_pos : 0 < C_N := by dsimp [C_N]; positivity
  let V_δ₀ : ℝ := δ₀ ^ (2 * n) * unitBallVol n
  have hV_δ₀_pos : 0 < V_δ₀ := mul_pos (pow_pos hδ₀_pos _) (unitBallVol_pos n)
  let c_vol : ℝ := V_δ₀ / C_N
  have hc_vol_pos : 0 < c_vol := div_pos hV_δ₀_pos hC_N_pos
  have hS_vol : ∀ k, ENNReal.ofReal (c_vol * r_seq k) ≤ volume (S_shell k) := by
    intro k
    let h_step : ℝ := r_seq k / 2
    have hh_pos : 0 < h_step := half_pos (hr_pos k)
    let N₀ : ℕ := Nat.ceil ((2 * L * δ₀) / (c₀ * h_step))
    let N : ℕ := N₀ + 10
    have hN_low : L * δ₀ + (5 / 2) * c₀ * r_seq k ≤ (c₀ / 2) * ((N : ℝ) * h_step) := by
      have hceil : (2 * L * δ₀) / (c₀ * h_step) ≤ (N₀ : ℝ) := Nat.le_ceil _
      have hmul : 2 * L * δ₀ ≤ (N₀ : ℝ) * (c₀ * h_step) :=
        (div_le_iff₀ (by positivity)).mp hceil
      dsimp [N, h_step] at hmul ⊢
      push_cast
      linarith
    have hN_high : (N : ℝ) * h_step < 3 * δ / 8 := by
      have hceil_lt : (N₀ : ℝ) < (2 * L * δ₀) / (c₀ * h_step) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      have hmul_lt : (N₀ : ℝ) * h_step < (2 * L * δ₀) / c₀ + h_step := by
        have h := mul_lt_mul_of_pos_right hceil_lt hh_pos
        have hsimp : ((2 * L * δ₀) / (c₀ * h_step) + 1) * h_step =
            (2 * L * δ₀) / c₀ + h_step := by field_simp [hc₀.ne', hh_pos.ne']
        rwa [hsimp] at h
      have h2L : (2 * L * δ₀) / c₀ ≤ δ / 8 :=
        (div_le_iff₀ hc₀).mpr (by linarith [hLδ₀_le])
      have hrk_δ : 16 * r_seq k ≤ δ / 4 := by linarith [hr_le_base k, hr_base_δ]
      dsimp [N, h_step] at hmul_lt ⊢
      push_cast
      linarith
    let t_m : ℕ → ℝ := fun m => ((m : ℝ) - (N : ℝ)) * h_step
    have ht0_val : t_m 0 = -(N : ℝ) * h_step := by dsimp [t_m]; push_cast; ring
    have ht2N_val : t_m (2 * N) = (N : ℝ) * h_step := by dsimp [t_m]; push_cast; ring
    have h_in_ball : ∀ w ∈ Metric.ball p δ₀,
        ∀ t ∈ Set.Icc (-(N : ℝ) * h_step) ((N : ℝ) * h_step),
        w + t • e ∈ Metric.ball p (δ / 2) := by
      intro w hw t ht
      rw [Metric.mem_ball, dist_eq_norm]
      have hw_norm : ‖w - p‖ < δ₀ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      have ht_abs : |t| ≤ (N : ℝ) * h_step := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
      have hsub : w + t • e - p = (w - p) + t • e := by abel
      rw [hsub]
      calc ‖(w - p) + t • e‖
          ≤ ‖w - p‖ + ‖t • e‖ := norm_add_le _ _
        _ = ‖w - p‖ + |t| * ‖e‖ := by rw [norm_smul, Real.norm_eq_abs]
        _ = ‖w - p‖ + |t| := by rw [he_norm, mul_one]
        _ < δ / 8 + 3 * δ / 8 := by linarith
        _ = δ / 2 := by ring
    have htm_in_Icc : ∀ m ≤ 2 * N,
        t_m m ∈ Set.Icc (-(N : ℝ) * h_step) ((N : ℝ) * h_step) := by
      intro m hm
      have hm_nonneg : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hm
      dsimp [t_m]
      exact ⟨by nlinarith, by nlinarith⟩
    have hcover : Metric.ball p δ₀ ⊆
        ⋃ m ∈ Finset.range (2 * N + 1), (fun z => z + t_m m • e) ⁻¹' (S_shell k) := by
      intro w hw
      have hw_δ : w ∈ Metric.ball p δ := Metric.ball_subset_ball (by linarith) hw
      have hw_ρ : |ρ_glob w| ≤ L * δ₀ := by
        have hlip := hρ_lip w hw_δ p (Metric.mem_ball_self hδ_pos)
        rw [hρ_p0, sub_zero, ← dist_eq_norm] at hlip
        exact hlip.trans (mul_le_mul_of_nonneg_left (Metric.mem_ball.mp hw).le hL_pos.le)
      rcases abs_le.mp hw_ρ with ⟨hw_ρ_lo, hw_ρ_hi⟩
      have h_at_0 : ρ_glob (w + t_m 0 • e) < -2 * c₀ * r_seq k := by
        have ht0_le : t_m 0 ≤ 0 := by
          rw [ht0_val]
          linarith [show (0 : ℝ) ≤ (N : ℝ) * h_step by positivity]
        have ht0_seg : ∀ s ∈ Set.Icc (t_m 0) 0, w + s • e ∈ Metric.ball p δ := fun s hs =>
          Metric.ball_subset_ball (by linarith)
            (h_in_ball w hw s ⟨by linarith [hs.1, ht0_val],
              by linarith [hs.2, show (0 : ℝ) ≤ (N : ℝ) * h_step by positivity]⟩)
        have hd0 := (hρ_dir w (t_m 0) 0 ht0_le ht0_seg).1
        simp only [zero_smul, add_zero] at hd0
        have hsub0 : (c₀ / 2) * (0 - t_m 0) = (c₀ / 2) * ((N : ℝ) * h_step) := by
          rw [ht0_val]; ring
        rw [hsub0] at hd0
        have hcr_pos : 0 < c₀ * r_seq k := mul_pos hc₀ (hr_pos k)
        linarith [hw_ρ_hi, hN_low, hd0, hcr_pos]
      have h_at_2N : -2 * c₀ * r_seq k ≤ ρ_glob (w + t_m (2 * N) • e) := by
        have ht2_ge : 0 ≤ t_m (2 * N) := by rw [ht2N_val]; positivity
        have ht2_seg : ∀ s ∈ Set.Icc 0 (t_m (2 * N)), w + s • e ∈ Metric.ball p δ := fun s hs =>
          Metric.ball_subset_ball (by linarith)
            (h_in_ball w hw s ⟨by linarith [hs.1, show (0 : ℝ) ≤ (N : ℝ) * h_step by positivity],
              by linarith [hs.2, ht2N_val]⟩)
        have hd2 := (hρ_dir w 0 (t_m (2 * N)) ht2_ge ht2_seg).1
        simp only [zero_smul, add_zero, sub_zero] at hd2
        have hsub2 : (c₀ / 2) * t_m (2 * N) = (c₀ / 2) * ((N : ℝ) * h_step) := by
          rw [ht2N_val]
        rw [hsub2] at hd2
        have hcr_pos : 0 < c₀ * r_seq k := mul_pos hc₀ (hr_pos k)
        linarith [hw_ρ_lo, hN_low, hd2, hcr_pos]
      have h_step_inc : ∀ m < 2 * N,
          ρ_glob (w + t_m (m + 1) • e) - ρ_glob (w + t_m m • e) ≤
            (-c₀ * r_seq k) - (-2 * c₀ * r_seq k) := by
        intro m hm
        have hm_le : t_m m ≤ t_m (m + 1) := by dsimp [t_m]; push_cast; linarith
        have hm_diff : t_m (m + 1) - t_m m = h_step := by dsimp [t_m]; push_cast; ring
        have hm1_icc := htm_in_Icc m (Nat.le_of_lt hm)
        have hm2_icc := htm_in_Icc (m + 1) hm
        have hseg_m : ∀ s ∈ Set.Icc (t_m m) (t_m (m + 1)), w + s • e ∈ Metric.ball p δ :=
          fun s hs => Metric.ball_subset_ball (by linarith)
            (h_in_ball w hw s ⟨hm1_icc.1.trans hs.1, hs.2.trans hm2_icc.2⟩)
        have hd := (hρ_dir w (t_m m) (t_m (m + 1)) hm_le hseg_m).2
        rw [hm_diff] at hd
        dsimp [h_step] at hd
        linarith
      obtain ⟨m_star, hm_mem, hm_lo, hm_hi⟩ :=
        exists_nat_step_mem_Ico (f := fun m => ρ_glob (w + t_m m • e))
          h_at_0 h_at_2N h_step_inc
      have hm_le_2N : m_star ≤ 2 * N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm_mem)
      have hm_ball : w + t_m m_star • e ∈ Metric.ball p (δ / 2) :=
        h_in_ball w hw (t_m m_star) (htm_in_Icc m_star hm_le_2N)
      exact Set.mem_iUnion₂.mpr ⟨m_star, hm_mem, ⟨hm_ball, hm_lo, hm_hi⟩⟩
    have hvol_le : volume (Metric.ball p δ₀) ≤
        ((2 * N + 1 : ℕ) : ℝ≥0∞) * volume (S_shell k) := by
      calc volume (Metric.ball p δ₀)
          ≤ volume (⋃ m ∈ Finset.range (2 * N + 1), (fun z => z + t_m m • e) ⁻¹' (S_shell k)) :=
            measure_mono hcover
        _ ≤ ∑ m ∈ Finset.range (2 * N + 1),
              volume ((fun z => z + t_m m • e) ⁻¹' (S_shell k)) :=
            measure_biUnion_finset_le _ _
        _ = ∑ _ ∈ Finset.range (2 * N + 1), volume (S_shell k) := by
            refine Finset.sum_congr rfl fun m _ => ?_
            exact (measurePreserving_add_right volume (t_m m • e)).measure_preimage
              (hS_meas k).nullMeasurableSet
        _ = ((2 * N + 1 : ℕ) : ℝ≥0∞) * volume (S_shell k) := by
            simp [Finset.sum_const, nsmul_eq_mul]
    have hcount_le : ((2 * N + 1 : ℕ) : ℝ) ≤ C_N / r_seq k := by
      have hceil_lt : (N₀ : ℝ) ≤ (2 * L * δ₀) / (c₀ * h_step) + 1 :=
        (Nat.ceil_lt_add_one (by positivity)).le
      have hdiv_eq : (2 * L * δ₀) / (c₀ * h_step) = (4 * L * δ₀) / (c₀ * r_seq k) := by
        dsimp [h_step]; field_simp [hc₀.ne', (hr_pos k).ne']; ring
      have h1_le : (1 : ℝ) ≤ r_base / r_seq k :=
        (one_le_div (hr_pos k)).mpr (hr_le_base k)
      calc ((2 * N + 1 : ℕ) : ℝ)
          = 2 * (N₀ : ℝ) + 21 := by dsimp [N]; push_cast; ring
        _ ≤ 2 * ((4 * L * δ₀) / (c₀ * r_seq k) + 1) + 21 := by linarith
        _ = (8 * L * δ₀) / (c₀ * r_seq k) + 23 * 1 := by ring
        _ ≤ (8 * L * δ₀) / (c₀ * r_seq k) + 23 * (r_base / r_seq k) := by linarith
        _ = C_N / r_seq k := by dsimp [C_N]; field_simp [hc₀.ne', (hr_pos k).ne']
    have hnat_ofReal : ((2 * N + 1 : ℕ) : ℝ≥0∞) ≤ ENNReal.ofReal (C_N / r_seq k) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hcount_le
    have hvol_chain : ENNReal.ofReal V_δ₀ ≤
        ENNReal.ofReal (C_N / r_seq k) * volume (S_shell k) := by
      rw [volume_ball_eq p hδ₀_pos] at hvol_le
      exact hvol_le.trans (mul_le_mul_of_nonneg_right hnat_ofReal zero_le)
    have h_lhs_eq : ENNReal.ofReal (c_vol * r_seq k) =
        ENNReal.ofReal (r_seq k / C_N) * ENNReal.ofReal V_δ₀ := by
      rw [← ENNReal.ofReal_mul (div_nonneg (hr_pos k).le hC_N_pos.le)]
      congr 1
      dsimp [c_vol]
      field_simp [hC_N_pos.ne']
    have h_inv_eq : ENNReal.ofReal (r_seq k / C_N) * ENNReal.ofReal (C_N / r_seq k) = 1 := by
      rw [← ENNReal.ofReal_mul (div_nonneg (hr_pos k).le hC_N_pos.le)]
      have h1 : (r_seq k / C_N) * (C_N / r_seq k) = 1 := by
        field_simp [hC_N_pos.ne', (hr_pos k).ne']
      rw [h1, ENNReal.ofReal_one]
    calc ENNReal.ofReal (c_vol * r_seq k)
        = ENNReal.ofReal (r_seq k / C_N) * ENNReal.ofReal V_δ₀ := h_lhs_eq
      _ ≤ ENNReal.ofReal (r_seq k / C_N) *
            (ENNReal.ofReal (C_N / r_seq k) * volume (S_shell k)) :=
          mul_le_mul_of_nonneg_left hvol_chain zero_le
      _ = (ENNReal.ofReal (r_seq k / C_N) * ENNReal.ofReal (C_N / r_seq k)) *
            volume (S_shell k) := (mul_assoc _ _ _).symm
      _ = volume (S_shell k) := by rw [h_inv_eq, one_mul]
  have hS_bdist : ∀ k, ∀ z ∈ S_shell k,
      (c₀ / L) * r_seq k ≤ bdist D z ∧ bdist D z ≤ 5 * r_seq k := fun k z hz =>
    bdist_bounds_of_mem_shell hp hδ_pos hρ_smooth hρ_D hρ_fr he_norm hc₀ hL hρ_lip hρ_dir
      (hr_pos k) (by linarith [hr_le_base k, hr_base_δ]) hz.1 hz.2.1 hz.2.2
  exact ⟨r_base, c_vol, S_shell, hr_base_pos, hr_base_32, hr_base_δ, hc_vol_pos,
    hS_meas, hS_disj, hS_sub, hS_val, hS_vol, hS_bdist⟩

/-- Logarithmic Gagliardo seminorm divergence at `(s, b) = (1/2, 1/2)` for `f =ᵐ D.indicator φ`
with `φ = 1` on `B(p, δ)`. -/
private lemma logGagliardoSeminormSqFn_eq_top {n : ℕ} {D : Set (Cn n)} (hD_open : IsOpen D)
    {p : Cn n} (hp : p ∈ frontier D) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 4)
    {ρ_glob : Cn n → ℝ} (hρ_smooth : ContDiff ℝ (∞ : ℕ∞ω) ρ_glob)
    (hρ_D : ∀ z ∈ Metric.ball p δ, z ∈ D ↔ ρ_glob z < 0)
    (hρ_fr : ∀ z ∈ Metric.ball p δ, z ∈ frontier D → ρ_glob z = 0)
    (hρ_p0 : ρ_glob p = 0)
    {e : Cn n} {c₀ L : ℝ} (he_norm : ‖e‖ = 1) (hc₀ : 0 < c₀) (hL : 2 * c₀ ≤ L)
    (hρ_lip : ∀ x ∈ Metric.ball p δ, ∀ y ∈ Metric.ball p δ, |ρ_glob x - ρ_glob y| ≤ L * ‖x - y‖)
    (hρ_dir : ∀ (w : Cn n) (t₁ t₂ : ℝ), t₁ ≤ t₂ →
      (∀ s ∈ Set.Icc t₁ t₂, w + s • e ∈ Metric.ball p δ) →
      (c₀ / 2) * (t₂ - t₁) ≤ ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e) ∧
        ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e) ≤ 2 * c₀ * (t₂ - t₁))
    {φ : Cn n → ℂ} (hφ_one : ∀ z ∈ Metric.ball p δ, φ z = 1)
    {f : L2Fn n} (hf_ae : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume] D.indicator φ) :
    logGagliardoSeminormSqFn (1 / 2) (1 / 2) f = ⊤ := by
  have hL_pos : 0 < L := by linarith
  obtain ⟨r_base, c_vol, S_shell, hr_base_pos, hr_base_32, hr_base_δ, hc_vol_pos,
    hS_meas, _hS_disj, hS_sub, hS_val, hS_vol, _hS_bdist⟩ :=
    exists_dyadic_shells hD_open hp hδ_pos hδ_lt hρ_smooth hρ_D hρ_fr hρ_p0
      he_norm hc₀ hL hρ_lip hρ_dir
  let r_seq : ℕ → ℝ := fun k => r_base * (2⁻¹ : ℝ) ^ k
  have hr_pos : ∀ k, 0 < r_seq k := fun k => by dsimp [r_seq]; positivity
  have hr_le_base : ∀ k, r_seq k ≤ r_base := fun k => by
    dsimp [r_seq]
    exact mul_le_of_le_one_right hr_base_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
  -- Disjoint increment balls `Y_ball k` in the outer integration variable `y`
  let η_rad : ℝ := min (1 / 2) (c₀ / (4 * L))
  have hη_pos : 0 < η_rad := lt_min (by norm_num) (by positivity)
  have hη_half : η_rad ≤ 1 / 2 := min_le_left _ _
  have hLη_le : L * η_rad ≤ c₀ / 4 := by
    calc L * η_rad ≤ L * (c₀ / (4 * L)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hL_pos.le
      _ = c₀ / 4 := by field_simp [hL_pos.ne']
  let Y_ball : ℕ → Set (Cn n) := fun k => Metric.ball ((5 * r_seq k) • e) (η_rad * r_seq k)
  have hY_meas : ∀ k, MeasurableSet (Y_ball k) := fun _ => Metric.isOpen_ball.measurableSet
  have hY_norm : ∀ k, ∀ y ∈ Y_ball k, (9 / 2) * r_seq k < ‖y‖ ∧ ‖y‖ < (11 / 2) * r_seq k := by
    intro k y hy
    have hdist : ‖y - (5 * r_seq k) • e‖ < η_rad * r_seq k := by
      simpa [Y_ball, Metric.mem_ball, dist_eq_norm] using hy
    have hdist_half : ‖y - (5 * r_seq k) • e‖ < (1 / 2) * r_seq k :=
      lt_of_lt_of_le hdist (mul_le_mul_of_nonneg_right hη_half (hr_pos k).le)
    have hcenter : ‖(5 * r_seq k) • e‖ = 5 * r_seq k := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity), he_norm, mul_one]
    have h1 : ‖(5 * r_seq k) • e‖ ≤ ‖y‖ + ‖y - (5 * r_seq k) • e‖ := by
      have h := norm_add_le y ((5 * r_seq k) • e - y)
      rw [add_sub_cancel, norm_sub_rev] at h
      exact h
    have h2 : ‖y‖ ≤ ‖(5 * r_seq k) • e‖ + ‖y - (5 * r_seq k) • e‖ := by
      have h := norm_add_le ((5 * r_seq k) • e) (y - (5 * r_seq k) • e)
      rw [add_sub_cancel] at h
      exact h
    exact ⟨by linarith, by linarith⟩
  have hY_disj : ∀ i j, i ≠ j → Disjoint (Y_ball i) (Y_ball j) := by
    have hlt_disj : ∀ i j, i < j → Disjoint (Y_ball i) (Y_ball j) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun y hyi hyj => ?_
      have hpow := half_pow_le_of_lt hij
      have hr_ij : r_seq j ≤ (1 / 2) * r_seq i := by
        dsimp [r_seq]
        linarith [mul_le_mul_of_nonneg_left hpow hr_base_pos.le]
      linarith [(hY_norm i y hyi).1, (hY_norm j y hyj).2, hr_pos i, hr_ij]
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt_disj i j h
    · exact (hlt_disj j i h).symm
  obtain ⟨M_log, hM_log_pos, h_ell_lb⟩ :=
    inv_ell_ge_of_rpow_two (by norm_num : (0 : ℝ) < 4) hr_base_pos
  -- Lower bound on each `Y_ball k` integral
  let c_gag : ℝ := c_vol * ((6 : ℝ) ^ (2 * n + 1))⁻¹ * (η_rad ^ (2 * n) * unitBallVol n)
  have hc_gag_pos : 0 < c_gag := by
    dsimp [c_gag]
    exact mul_pos (mul_pos hc_vol_pos (by positivity))
      (mul_pos (pow_pos hη_pos _) (unitBallVol_pos n))
  let F_outer : Cn n → ℝ≥0∞ := fun y =>
    ∫⁻ x : Cn n,
      ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
        ENNReal.ofReal (logGagliardoKernel n (1 / 2) (1 / 2) y)
  have h_each_k : ∀ k : ℕ,
      ENNReal.ofReal (c_gag * ((k : ℝ) + M_log)⁻¹) ≤ ∫⁻ y in Y_ball k, F_outer y := by
    intro k
    have hpt_y : ∀ y ∈ Y_ball k,
        ENNReal.ofReal (c_vol * ((6 : ℝ) ^ (2 * n + 1))⁻¹ * (r_seq k ^ (2 * n))⁻¹ *
          ((k : ℝ) + M_log)⁻¹) ≤ F_outer y := by
      intro y hy
      rcases hY_norm k y hy with ⟨hy_lo, hy_hi⟩
      have hy_pos : 0 < ‖y‖ := lt_trans (by positivity) hy_lo
      have hy_lt1 : ‖y‖ < 1 := by
        have : r_seq k ≤ 1 / 32 := (hr_le_base k).trans hr_base_32
        linarith
      -- For every `x ∈ S_shell k`, `x ∈ D ∩ B(p, δ)` while `x + y ∉ D`
      have hx_out : ∀ x ∈ S_shell k, x + y ∉ D := by
        intro x hx
        have hx_half : x ∈ Metric.ball p (δ / 2) := (hS_sub k hx).2
        have hrk_δ : 16 * r_seq k ≤ δ / 4 := by linarith [hr_le_base k, hr_base_δ]
        have hseg : ∀ s ∈ Set.Icc 0 (5 * r_seq k), x + s • e ∈ Metric.ball p δ := by
          intro s hs
          rw [Metric.mem_ball, dist_eq_norm]
          have hx_norm : ‖x - p‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx_half
          have hsub : x + s • e - p = (x - p) + s • e := by abel
          rw [hsub]
          calc ‖(x - p) + s • e‖
              ≤ ‖x - p‖ + ‖s • e‖ := norm_add_le _ _
            _ = ‖x - p‖ + s := by rw [norm_smul, Real.norm_of_nonneg hs.1, he_norm, mul_one]
            _ < δ / 2 + 5 * r_seq k := by linarith [hs.2]
            _ < δ := by linarith
        let z₁ : Cn n := x + (5 * r_seq k) • e
        have hz₁_δ : z₁ ∈ Metric.ball p δ := hseg (5 * r_seq k) ⟨by positivity, le_rfl⟩
        have hz₁_ρ : (1 / 2) * c₀ * r_seq k ≤ ρ_glob z₁ := by
          have hd := (hρ_dir x 0 (5 * r_seq k) (by positivity) hseg).1
          simp only [zero_smul, add_zero, sub_zero] at hd
          have hx_lo : -2 * c₀ * r_seq k ≤ ρ_glob x := (hS_val k x hx).1
          dsimp [z₁]
          nlinarith [hc₀, hr_pos k]
        have hxy_δ : x + y ∈ Metric.ball p δ := by
          rw [Metric.mem_ball, dist_eq_norm]
          have hx_norm : ‖x - p‖ < δ / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hx_half
          have hsub : x + y - p = (x - p) + y := by abel
          rw [hsub]
          calc ‖(x - p) + y‖ ≤ ‖x - p‖ + ‖y‖ := norm_add_le _ _
            _ < δ / 2 + (11 / 2) * r_seq k := by linarith
            _ < δ := by linarith
        have hdiff_yz : (x + y) - z₁ = y - (5 * r_seq k) • e := by dsimp [z₁]; abel
        have hwy_norm : ‖(x + y) - z₁‖ < η_rad * r_seq k := by
          rw [hdiff_yz]
          simpa [Y_ball, Metric.mem_ball, dist_eq_norm] using hy
        have hlip_xy := hρ_lip (x + y) hxy_δ z₁ hz₁_δ
        have hdiff_ρ : |ρ_glob (x + y) - ρ_glob z₁| ≤ (1 / 4) * c₀ * r_seq k := by
          calc |ρ_glob (x + y) - ρ_glob z₁|
              ≤ L * (η_rad * r_seq k) :=
                hlip_xy.trans (mul_le_mul_of_nonneg_left hwy_norm.le hL_pos.le)
            _ = (L * η_rad) * r_seq k := by ring
            _ ≤ (c₀ / 4) * r_seq k := mul_le_mul_of_nonneg_right hLη_le (hr_pos k).le
            _ = (1 / 4) * c₀ * r_seq k := by ring
        have hρ_pos : 0 < ρ_glob (x + y) := by
          rcases abs_le.mp hdiff_ρ with ⟨hlo, _⟩
          nlinarith [hc₀, hr_pos k]
        exact fun hmem => asymm hρ_pos ((hρ_D (x + y) hxy_δ).mp hmem)
      -- Pointwise a.e. equality on `S_shell k`
      have hf_shift : (fun x : Cn n => ((f : L2Fn n) : Cn n → ℂ) (x + y)) =ᵐ[volume]
          (fun x : Cn n => D.indicator φ (x + y)) :=
        (measurePreserving_add_right volume y).quasiMeasurePreserving.ae_eq_comp hf_ae
      have hae_shell :
          (fun x : Cn n =>
            ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
              ENNReal.ofReal (logGagliardoKernel n (1 / 2) (1 / 2) y)) =ᵐ[volume.restrict (S_shell k)]
          fun _ => ENNReal.ofReal (logGagliardoKernel n (1 / 2) (1 / 2) y) := by
        filter_upwards [ae_restrict_of_ae hf_shift, ae_restrict_of_ae hf_ae,
          ae_restrict_mem (hS_meas k)] with x hx1 hx0 hxS
        have hxD : x ∈ D := (hS_sub k hxS).1
        have hx_ball : x ∈ Metric.ball p δ :=
          Metric.ball_subset_ball (by linarith) (hS_sub k hxS).2
        rw [hx1, hx0, Set.indicator_of_notMem (hx_out x hxS), Set.indicator_of_mem hxD,
          hφ_one x hx_ball]
        simp
      have hinner_ge : ENNReal.ofReal (logGagliardoKernel n (1 / 2) (1 / 2) y) * volume (S_shell k) ≤
          F_outer y := by
        calc ENNReal.ofReal (logGagliardoKernel n (1 / 2) (1 / 2) y) * volume (S_shell k)
            = ∫⁻ _ in S_shell k, ENNReal.ofReal (logGagliardoKernel n (1 / 2) (1 / 2) y) := by
                rw [lintegral_const, Measure.restrict_apply_univ]
          _ = ∫⁻ x in S_shell k,
                ‖((f : L2Fn n) : Cn n → ℂ) (x + y) - ((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 *
                  ENNReal.ofReal (logGagliardoKernel n (1 / 2) (1 / 2) y) :=
                lintegral_congr_ae hae_shell.symm
          _ ≤ F_outer y := lintegral_mono' Measure.restrict_le_self le_rfl
      -- Kernel lower bound at `y`
      have hkern_ge : ((6 : ℝ) ^ (2 * n + 1))⁻¹ * (r_seq k ^ (2 * n + 1))⁻¹ * ((k : ℝ) + M_log)⁻¹ ≤
          logGagliardoKernel n (1 / 2) (1 / 2) y := by
        unfold logGagliardoKernel
        simp only [hy_pos, hy_lt1, and_self, ↓reduceIte]
        have hexp1 : -(2 * (n : ℝ) + 2 * (1 / 2 : ℝ)) = -((2 * n + 1 : ℕ) : ℝ) := by
          push_cast; ring
        have hexp2 : -2 * (1 / 2 : ℝ) = -1 := by norm_num
        rw [hexp1, hexp2, Real.rpow_neg hy_pos.le, Real.rpow_natCast]
        have hy_le6 : ‖y‖ ≤ 6 * r_seq k := by linarith
        have hpow_le : ‖y‖ ^ (2 * n + 1) ≤ (6 * r_seq k) ^ (2 * n + 1) :=
          pow_le_pow_left₀ hy_pos.le hy_le6 _
        have hinv_pow : ((6 : ℝ) ^ (2 * n + 1))⁻¹ * (r_seq k ^ (2 * n + 1))⁻¹ ≤
            (‖y‖ ^ (2 * n + 1))⁻¹ := by
          rw [← mul_inv, ← mul_pow]
          exact inv_anti₀ (pow_pos hy_pos _) hpow_le
        have hell_y : ((k : ℝ) + M_log)⁻¹ ≤ (ell ‖y‖) ^ (-1 : ℝ) :=
          h_ell_lb k (by dsimp [r_seq] at hy_lo; linarith) hy_lt1
        exact mul_le_mul hinv_pow hell_y (by positivity)
          (inv_nonneg.mpr (pow_nonneg hy_pos.le _))
      have hprod_eq :
          (c_vol * r_seq k) *
            (((6 : ℝ) ^ (2 * n + 1))⁻¹ * (r_seq k ^ (2 * n + 1))⁻¹ * ((k : ℝ) + M_log)⁻¹) =
          c_vol * ((6 : ℝ) ^ (2 * n + 1))⁻¹ * (r_seq k ^ (2 * n))⁻¹ * ((k : ℝ) + M_log)⁻¹ := by
        rw [pow_succ' (r_seq k) (2 * n), mul_inv]
        field_simp [(hr_pos k).ne']
      calc ENNReal.ofReal (c_vol * ((6 : ℝ) ^ (2 * n + 1))⁻¹ * (r_seq k ^ (2 * n))⁻¹ *
              ((k : ℝ) + M_log)⁻¹)
          = ENNReal.ofReal (((6 : ℝ) ^ (2 * n + 1))⁻¹ * (r_seq k ^ (2 * n + 1))⁻¹ *
              ((k : ℝ) + M_log)⁻¹) * ENNReal.ofReal (c_vol * r_seq k) := by
              rw [← hprod_eq, mul_comm (c_vol * r_seq k),
                ENNReal.ofReal_mul (by positivity)]
        _ ≤ ENNReal.ofReal (logGagliardoKernel n (1 / 2) (1 / 2) y) * volume (S_shell k) :=
              mul_le_mul (ENNReal.ofReal_le_ofReal hkern_ge) (hS_vol k) zero_le zero_le
        _ ≤ F_outer y := hinner_ge
    have hvol_Y : volume (Y_ball k) =
        ENNReal.ofReal ((η_rad * r_seq k) ^ (2 * n) * unitBallVol n) :=
      volume_ball_eq _ (mul_pos hη_pos (hr_pos k))
    have hc_eq :
        (c_vol * ((6 : ℝ) ^ (2 * n + 1))⁻¹ * (r_seq k ^ (2 * n))⁻¹ * ((k : ℝ) + M_log)⁻¹) *
          ((η_rad * r_seq k) ^ (2 * n) * unitBallVol n) =
        c_gag * ((k : ℝ) + M_log)⁻¹ := by
      dsimp only [c_gag]
      have hpow_cancel : (r_seq k ^ (2 * n))⁻¹ * (η_rad * r_seq k) ^ (2 * n) = η_rad ^ (2 * n) := by
        rw [mul_pow η_rad (r_seq k) (2 * n), mul_comm (η_rad ^ (2 * n)),
          inv_mul_cancel_left₀ (pow_pos (hr_pos k) _).ne']
      calc (c_vol * ((6 : ℝ) ^ (2 * n + 1))⁻¹ * (r_seq k ^ (2 * n))⁻¹ * ((k : ℝ) + M_log)⁻¹) *
            ((η_rad * r_seq k) ^ (2 * n) * unitBallVol n)
          = c_vol * ((6 : ℝ) ^ (2 * n + 1))⁻¹ *
              ((r_seq k ^ (2 * n))⁻¹ * (η_rad * r_seq k) ^ (2 * n)) *
              unitBallVol n * ((k : ℝ) + M_log)⁻¹ := by ring
        _ = (c_vol * ((6 : ℝ) ^ (2 * n + 1))⁻¹ * (η_rad ^ (2 * n) * unitBallVol n)) *
              ((k : ℝ) + M_log)⁻¹ := by rw [hpow_cancel]; ring
    calc ENNReal.ofReal (c_gag * ((k : ℝ) + M_log)⁻¹)
        = ENNReal.ofReal (c_vol * ((6 : ℝ) ^ (2 * n + 1))⁻¹ * (r_seq k ^ (2 * n))⁻¹ *
            ((k : ℝ) + M_log)⁻¹) * volume (Y_ball k) := by
            rw [hvol_Y, ← ENNReal.ofReal_mul (by positivity), hc_eq]
      _ = ∫⁻ _ in Y_ball k,
            ENNReal.ofReal (c_vol * ((6 : ℝ) ^ (2 * n + 1))⁻¹ * (r_seq k ^ (2 * n))⁻¹ *
              ((k : ℝ) + M_log)⁻¹) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ y in Y_ball k, F_outer y :=
            setLIntegral_mono' (hY_meas k) hpt_y
  -- Sum over `k ∈ Finset.range K` and let `K → ∞`
  refine ENNReal.eq_top_of_forall_nnreal_le fun B => ?_
  obtain ⟨K, hK⟩ := exists_harmonic_shift_ge hM_log_pos ((B : ℝ) / c_gag)
  have hB_le : (B : ℝ) ≤ c_gag * ∑ k ∈ Finset.range K, ((k : ℝ) + M_log)⁻¹ := by
    have := (div_le_iff₀ hc_gag_pos).mp hK
    linarith
  calc (B : ℝ≥0∞)
      = ENNReal.ofReal (B : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (c_gag * ∑ k ∈ Finset.range K, ((k : ℝ) + M_log)⁻¹) :=
          ENNReal.ofReal_le_ofReal hB_le
    _ = ∑ k ∈ Finset.range K, ENNReal.ofReal (c_gag * ((k : ℝ) + M_log)⁻¹) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    _ ≤ ∑ k ∈ Finset.range K, ∫⁻ y in Y_ball k, F_outer y :=
          Finset.sum_le_sum fun k _ => h_each_k k
    _ ≤ ∫⁻ y in Set.univ, F_outer y :=
          sum_setLIntegral_le_of_disjoint volume hY_meas hY_disj (fun _ => Set.subset_univ _)
            F_outer K
    _ = logGagliardoSeminormSqFn (1 / 2) (1 / 2) f := by
          rw [Measure.restrict_univ]; rfl

/-- Divergence of the critical collar weight `δ_D⁻¹ ℓ(δ_D)^{-2b}` (`b ≤ 1/2`) on `D ∩ B(p, δ)`. -/
private lemma lintegral_collar_weight_eq_top {n : ℕ} {D : Set (Cn n)} (hD_open : IsOpen D)
    {p : Cn n} (hp : p ∈ frontier D) {δ : ℝ} (hδ_pos : 0 < δ) (hδ_lt : δ < 1 / 4)
    {ρ_glob : Cn n → ℝ} (hρ_smooth : ContDiff ℝ (∞ : ℕ∞ω) ρ_glob)
    (hρ_D : ∀ z ∈ Metric.ball p δ, z ∈ D ↔ ρ_glob z < 0)
    (hρ_fr : ∀ z ∈ Metric.ball p δ, z ∈ frontier D → ρ_glob z = 0)
    (hρ_p0 : ρ_glob p = 0)
    {e : Cn n} {c₀ L : ℝ} (he_norm : ‖e‖ = 1) (hc₀ : 0 < c₀) (hL : 2 * c₀ ≤ L)
    (hρ_lip : ∀ x ∈ Metric.ball p δ, ∀ y ∈ Metric.ball p δ, |ρ_glob x - ρ_glob y| ≤ L * ‖x - y‖)
    (hρ_dir : ∀ (w : Cn n) (t₁ t₂ : ℝ), t₁ ≤ t₂ →
      (∀ s ∈ Set.Icc t₁ t₂, w + s • e ∈ Metric.ball p δ) →
      (c₀ / 2) * (t₂ - t₁) ≤ ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e) ∧
        ρ_glob (w + t₂ • e) - ρ_glob (w + t₁ • e) ≤ 2 * c₀ * (t₂ - t₁))
    {b : ℝ} (hb_le : b ≤ 1 / 2) :
    (∫⁻ x in D ∩ Metric.ball p δ,
      ENNReal.ofReal ((bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b))) = ⊤ := by
  have hL_pos : 0 < L := by linarith
  obtain ⟨r_base, c_vol, S_shell, hr_base_pos, hr_base_32, _hr_base_δ, hc_vol_pos,
    hS_meas, hS_disj, hS_sub, _hS_val, hS_vol, hS_bdist⟩ :=
    exists_dyadic_shells hD_open hp hδ_pos hδ_lt hρ_smooth hρ_D hρ_fr hρ_p0
      he_norm hc₀ hL hρ_lip hρ_dir
  let r_seq : ℕ → ℝ := fun k => r_base * (2⁻¹ : ℝ) ^ k
  have hr_pos : ∀ k, 0 < r_seq k := fun k => by dsimp [r_seq]; positivity
  have hr_le_base : ∀ k, r_seq k ≤ r_base := fun k => by
    dsimp [r_seq]
    exact mul_le_of_le_one_right hr_base_pos.le (pow_le_one₀ (by norm_num) (by norm_num))
  obtain ⟨M_log, hM_log_pos, h_ell_lb⟩ :=
    inv_ell_ge_of_rpow_two (div_pos hc₀ hL_pos) hr_base_pos
  have hS_sub_δ : ∀ k, S_shell k ⊆ D ∩ Metric.ball p δ := fun k z hz =>
    ⟨(hS_sub k hz).1, Metric.ball_subset_ball (by linarith) (hS_sub k hz).2⟩
  let c_col : ℝ := c_vol / 5
  have hc_col_pos : 0 < c_col := div_pos hc_vol_pos (by norm_num)
  have h_each_k : ∀ k : ℕ,
      ENNReal.ofReal (c_col * ((k : ℝ) + M_log)⁻¹) ≤
        ∫⁻ x in S_shell k,
          ENNReal.ofReal ((bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b)) := by
    intro k
    have hpt : ∀ x ∈ S_shell k,
        ENNReal.ofReal ((5 * r_seq k)⁻¹ * ((k : ℝ) + M_log)⁻¹) ≤
          ENNReal.ofReal ((bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b)) := by
      intro x hx
      rcases hS_bdist k x hx with ⟨hbd_lo, hbd_hi⟩
      have hbd_pos : 0 < bdist D x := lt_of_lt_of_le (by positivity) hbd_lo
      have hbd_lt1 : bdist D x < 1 := by
        have hrk32 : r_seq k ≤ 1 / 32 := (hr_le_base k).trans hr_base_32
        dsimp [r_seq] at hrk32
        linarith
      have h_inv_bd : (5 * r_seq k)⁻¹ ≤ (bdist D x) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one]
        exact inv_anti₀ hbd_pos hbd_hi
      have hell_gt1 : 1 < ell (bdist D x) := one_lt_ell_of_pos_of_lt_one hbd_pos hbd_lt1
      have h_ell_b : ((k : ℝ) + M_log)⁻¹ ≤ (ell (bdist D x)) ^ (-2 * b) := by
        refine (h_ell_lb k hbd_lo hbd_lt1).trans ?_
        exact Real.rpow_le_rpow_of_exponent_le hell_gt1.le (by linarith)
      exact ENNReal.ofReal_le_ofReal
        (mul_le_mul h_inv_bd h_ell_b (by positivity) (Real.rpow_nonneg hbd_pos.le _))
    have hc_eq :
        ((5 * r_seq k)⁻¹ * ((k : ℝ) + M_log)⁻¹) * (c_vol * r_seq k) =
        c_col * ((k : ℝ) + M_log)⁻¹ := by
      dsimp only [c_col]
      field_simp [(hr_pos k).ne']
    calc ENNReal.ofReal (c_col * ((k : ℝ) + M_log)⁻¹)
        = ENNReal.ofReal ((5 * r_seq k)⁻¹ * ((k : ℝ) + M_log)⁻¹) *
            ENNReal.ofReal (c_vol * r_seq k) := by
            rw [← ENNReal.ofReal_mul (by positivity), hc_eq]
      _ ≤ ENNReal.ofReal ((5 * r_seq k)⁻¹ * ((k : ℝ) + M_log)⁻¹) * volume (S_shell k) :=
            mul_le_mul_of_nonneg_left (hS_vol k) zero_le
      _ = ∫⁻ _ in S_shell k, ENNReal.ofReal ((5 * r_seq k)⁻¹ * ((k : ℝ) + M_log)⁻¹) := by
            rw [lintegral_const, Measure.restrict_apply_univ]
      _ ≤ ∫⁻ x in S_shell k,
            ENNReal.ofReal ((bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b)) :=
            setLIntegral_mono' (hS_meas k) hpt
  refine ENNReal.eq_top_of_forall_nnreal_le fun B => ?_
  obtain ⟨K, hK⟩ := exists_harmonic_shift_ge hM_log_pos ((B : ℝ) / c_col)
  have hB_le : (B : ℝ) ≤ c_col * ∑ k ∈ Finset.range K, ((k : ℝ) + M_log)⁻¹ := by
    have := (div_le_iff₀ hc_col_pos).mp hK
    linarith
  calc (B : ℝ≥0∞)
      = ENNReal.ofReal (B : ℝ) := (ENNReal.ofReal_coe_nnreal).symm
    _ ≤ ENNReal.ofReal (c_col * ∑ k ∈ Finset.range K, ((k : ℝ) + M_log)⁻¹) :=
          ENNReal.ofReal_le_ofReal hB_le
    _ = ∑ k ∈ Finset.range K, ENNReal.ofReal (c_col * ((k : ℝ) + M_log)⁻¹) := by
          rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg fun k _ => by positivity]
    _ ≤ ∑ k ∈ Finset.range K,
          ∫⁻ x in S_shell k,
            ENNReal.ofReal ((bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b)) :=
          Finset.sum_le_sum fun k _ => h_each_k k
    _ ≤ ∫⁻ x in D ∩ Metric.ball p δ,
          ENNReal.ofReal ((bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b)) :=
          sum_setLIntegral_le_of_disjoint volume hS_meas hS_disj hS_sub_δ _ K

end HalfOrderHelpers

/-- [prop:half-order] **Proposition 12.2, Part (i)** (Form construction and failure of half-order
zero extension). Let `D ⋐ ℂⁿ` be a bounded domain, `1 ≤ q + 1 < n`, and `W` an open neighborhood
of `p ∈ ∂D` on which `W ∩ ∂D` is a `C^∞` hypersurface with `W ∩ D` on one side of it (encoded via
local `C^∞` defining functions on `W ∩ frontier D`). Then there exists `u ∈ 𝒱_{q+1}(D)`, represented
on `D` by coefficients smooth on `closure D ∩ W` with topological support contained in `W`, such
that `E₀ u ∉ H^{1/2, -b}(ℝ²ⁿ)` (i.e. `sobolevNormSq (1 / 2) b u = ⊤`) for every `0 ≤ b ≤ 1 / 2`. -/
theorem prop_12_2_1 {n : ℕ} (D : Set (Cn n)) (hD : IsDomain D) (hb : Bornology.IsBounded D)
    (q : ℕ) (hq : q + 1 < n)
    (p : Cn n) (hp : p ∈ frontier D) (W : Set (Cn n)) (hW_open : IsOpen W) (hpW : p ∈ W)
    (hW_smooth : ∀ x ∈ W ∩ frontier D, ∃ ρ : Cn n → ℝ, IsLocalDefiningFunction ∞ D x ρ) :
    ∃ u : L2Form n (q + 1), InV D u ∧
      (∃ U : MultiIdx n (q + 1) → Cn n → ℂ,
        (∀ I : MultiIdx n (q + 1), ContDiffOn ℝ ∞ (U I) (closure D ∩ W) ∧ tsupport (U I) ⊆ W) ∧
        (∀ I : MultiIdx n (q + 1),
          ((u.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[MeasureTheory.volume.restrict D] U I)) ∧
      (∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → sobolevNormSq (1 / 2) b u = ⊤) := by
  let _ := hb
  have hn : 1 ≤ n := by omega
  have hD_open : IsOpen D := hD.1
  obtain ⟨ρ, hρ⟩ := hW_smooth p ⟨hpW, hp⟩
  obtain ⟨r₀, hr₀_pos, hr₀_lt, hcb_W, ρ_glob, hρ_glob, hρ_D_B₁, hρ_fr_B₁, hρ_p0,
    e, c₀, L, he_norm, hc₀, hL, hρ_lip, hρ_dir,
    I₀, U, hU_smooth, hU_tsupp, hU_contract, hU_one⟩ :=
    exists_local_tangential_data hq hW_open hp hpW hρ
  obtain ⟨u, hu_inV, hu_ae⟩ :=
    inV_of_tangential_smooth hD_open Metric.isOpen_ball
      (isCompact_closedBall p (2 * r₀))
      (Metric.closedBall_subset_ball (by linarith : 2 * r₀ < 3 * r₀))
      hρ_glob.contDiffOn hρ_D_B₁ hU_smooth hU_tsupp hU_contract
  have h_sub_r₀ : Metric.ball p r₀ ⊆ Metric.ball p (3 * r₀) :=
    Metric.ball_subset_ball (by linarith)
  have hgag_I₀ : logGagliardoSeminormSqFn (1 / 2) (1 / 2) (u.ofLp I₀) = ⊤ :=
    logGagliardoSeminormSqFn_eq_top hD_open hp hr₀_pos hr₀_lt hρ_glob
      (fun z hz => hρ_D_B₁ z (h_sub_r₀ hz))
      (fun z hz => hρ_fr_B₁ z (h_sub_r₀ hz)) hρ_p0
      he_norm hc₀ hL
      (fun x hx y hy => hρ_lip x (h_sub_r₀ hx) y (h_sub_r₀ hy))
      (fun w t₁ t₂ ht hseg => hρ_dir w t₁ t₂ ht (fun s hs => h_sub_r₀ (hseg s hs)))
      hU_one (hu_ae I₀)
  have hgag_top : logGagliardoSeminormSq (1 / 2) (1 / 2) u = ⊤ := by
    refine top_unique ?_
    rw [← hgag_I₀]
    unfold logGagliardoSeminormSq
    exact Finset.single_le_sum
      (f := fun I : MultiIdx n (q + 1) => logGagliardoSeminormSqFn (1 / 2) (1 / 2) (u.ofLp I))
      (fun _ _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_univ I₀)
  obtain ⟨C₂, _hC₂_pos, hlem⟩ :=
    lem_10_1_2 hn (1 / 2) (1 / 2) (by constructor <;> norm_num) (by norm_num)
  have hsob_half : sobolevNormSq (1 / 2) (1 / 2) u = ⊤ := by
    have hineq := hlem u
    rw [hgag_top, add_top] at hineq
    have hprod_top : ENNReal.ofReal C₂ * sobolevNormSq (1 / 2) (1 / 2) u = ⊤ :=
      top_unique hineq
    by_contra hne_top
    exact (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne_top) hprod_top
  refine ⟨u, hu_inV, ⟨U, ?_, ?_⟩, ?_⟩
  · intro I
    refine ⟨(hU_smooth I).contDiffOn, (hU_tsupp I).trans ?_⟩
    exact (Metric.closedBall_subset_closedBall (by linarith : 2 * r₀ ≤ 4 * r₀)).trans hcb_W
  · intro I
    filter_upwards [ae_restrict_of_ae (hu_ae I),
      ae_restrict_mem hD_open.measurableSet] with x hx hxD
    rw [hx, Set.indicator_of_mem hxD]
  · intro b _hb0 hb_le
    refine top_unique ?_
    rw [← hsob_half]
    exact sobolevNormSq_anti_b (1 / 2) hb_le u

/-- [prop:half-order] **Proposition 12.2, Part (ii)** (Nonexistence of bounded weights at critical
logarithmic exponent). Let `D ⋐ ℂⁿ` be a bounded pseudoconvex domain, `1 ≤ q + 1 < n`, `0 ≤ b ≤ 1 / 2`,
and `W` an open neighborhood of `p ∈ ∂D` on which `W ∩ ∂D` is a `C^∞` hypersurface with `W ∩ D` on
one side of it. Then there is no `λ ∈ L^∞(D; ℝ)` satisfying `H^{[q+1]}_λ ≥ 0` in distributions on `D`
and `H^{[q+1]}_λ ≥ c δ_D⁻¹ ℓ(δ_D)^{-2b} Id` in distributions on `W ∩ {z ∈ D : δ_D(z) < t₀}` for some
`c, t₀ > 0`. -/
theorem prop_12_2_2 {n : ℕ} (D : Set (Cn n)) (hD : IsDomain D) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) (q : ℕ) (hq : q + 1 < n)
    (p : Cn n) (hp : p ∈ frontier D) (W : Set (Cn n)) (hW_open : IsOpen W) (hpW : p ∈ W)
    (hW_smooth : ∀ x ∈ W ∩ frontier D, ∃ ρ : Cn n → ℝ, IsLocalDefiningFunction ∞ D x ρ)
    (b : ℝ) (hb_nonneg : 0 ≤ b) (hb_le : b ≤ 1 / 2) :
    ¬ ∃ (lam : Cn n → ℝ) (c t₀ : ℝ),
      0 < c ∧ 0 < t₀ ∧
      MeasureTheory.MemLp lam ⊤ (MeasureTheory.volume.restrict D) ∧
      HessGeOn (q := q) D lam (fun _ => 0) ∧
      HessGeOn (q := q) {x | x ∈ D ∧ x ∈ W ∧ bdist D x < t₀} lam
        (fun x => c * (bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b)) := by
  let _ := hb_nonneg
  rintro ⟨lam, c, t₀, hc_pos, ht₀_pos, hlam_bdd, _hhess_D, hhess_collar⟩
  have hD_open : IsOpen D := hD.1
  have hfr_ne : (frontier D).Nonempty := ⟨p, hp⟩
  have hq_lt_n : q < n := by omega
  obtain ⟨r_W, hr_W_pos, hball_W⟩ := Metric.isOpen_iff.mp hW_open p hpW
  let r_star : ℝ := min (r_W / 2) (min (t₀ / 2) (1 / 2))
  have hr_star_pos : 0 < r_star := lt_min (half_pos hr_W_pos) (lt_min (half_pos ht₀_pos) (by norm_num))
  have hr_star_W : r_star < r_W := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr_W_pos)
  have hr_star_t₀ : r_star < t₀ :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self ht₀_pos)
  have hr_star_1 : r_star < 1 :=
    lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (by norm_num)
  -- Localize to the bounded pseudoconvex domain `D' = D ∩ B(p, r_star)`
  let D' : Set (Cn n) := D ∩ Metric.ball p r_star
  let W₀ : Set (Cn n) := W ∩ Metric.ball p r_star
  have hD'_open : IsOpen D' := hD_open.inter Metric.isOpen_ball
  have hD'_bdd : Bornology.IsBounded D' := hb.subset Set.inter_subset_left
  have hD'_pc : IsPseudoconvex D' := hpc.inter (isPseudoconvex_ball_center p hr_star_pos)
  have hW₀_open : IsOpen W₀ := hW_open.inter Metric.isOpen_ball
  have hpW₀ : p ∈ W₀ := ⟨hpW, Metric.mem_ball_self hr_star_pos⟩
  have hbdist_D' : ∀ x ∈ D', 0 < bdist D x ∧ bdist D x < r_star := by
    intro x hx
    have hx_not_fr : x ∉ frontier D := fun hfr =>
      hfr.2 (hD_open.interior_eq.symm ▸ hx.1)
    have hpos : 0 < bdist D x := by
      rcases eq_or_lt_of_le (Metric.infDist_nonneg (x := x) (s := frontier D)) with h0 | hgt
      · exact False.elim (hx_not_fr ((isClosed_frontier.mem_iff_infDist_zero hfr_ne).mpr h0.symm))
      · exact hgt
    have hlt : bdist D x < r_star :=
      lt_of_le_of_lt (Metric.infDist_le_dist_of_mem hp) hx.2
    exact ⟨hpos, hlt⟩
  have hD'_sub_collar : D' ⊆ {x | x ∈ D ∧ x ∈ W ∧ bdist D x < t₀} := by
    intro x hx
    exact ⟨hx.1, hball_W (Metric.ball_subset_ball hr_star_W.le hx.2),
      (hbdist_D' x hx).2.trans hr_star_t₀⟩
  let a : Cn n → ℝ := fun x => c * (bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b)
  have hlam_D' : MemLp lam ⊤ (volume.restrict D') :=
    hlam_bdd.mono_measure (Measure.restrict_mono Set.inter_subset_left le_rfl)
  have ha_nonneg : ∀ x ∈ D', 0 ≤ a x := by
    intro x hx
    rcases hbdist_D' x hx with ⟨hpos, hlt⟩
    have hell_pos : 0 < ell (bdist D x) :=
      zero_lt_one.trans (one_lt_ell_of_pos_of_lt_one hpos (hlt.trans hr_star_1))
    dsimp [a]
    exact mul_nonneg (mul_nonneg hc_pos.le (Real.rpow_nonneg hpos.le _))
      (Real.rpow_nonneg hell_pos.le _)
  have ha_cont : ContinuousOn a D' := by
    intro x hx
    rcases hbdist_D' x hx with ⟨hpos, hlt⟩
    have hell_pos : 0 < ell (bdist D x) :=
      zero_lt_one.trans (one_lt_ell_of_pos_of_lt_one hpos (hlt.trans hr_star_1))
    have hbd_cont : ContinuousAt (bdist D) x :=
      (Metric.continuous_infDist_pt (frontier D)).continuousAt
    have h1 : ContinuousAt (fun y => (bdist D y) ^ (-1 : ℝ)) x :=
      (Real.continuousAt_rpow_const _ _ (Or.inl hpos.ne')).comp hbd_cont
    have hdiv_cont : ContinuousAt (fun y => Real.exp 1 / bdist D y) x :=
      continuousAt_const.div hbd_cont hpos.ne'
    have hell_cont : ContinuousAt (fun y => ell (bdist D y)) x :=
      ContinuousAt.comp (g := Real.log) (f := fun y => Real.exp 1 / bdist D y)
        (Real.continuousAt_log (div_pos (Real.exp_pos 1) hpos).ne') hdiv_cont
    have h2 : ContinuousAt (fun y => (ell (bdist D y)) ^ (-2 * b)) x :=
      ContinuousAt.comp (g := fun t : ℝ => t ^ (-2 * b)) (f := fun y => ell (bdist D y))
        (Real.continuousAt_rpow_const _ _ (Or.inl hell_pos.ne')) hell_cont
    exact ((continuousAt_const.mul h1).mul h2).continuousWithinAt
  have hhess_D' : HessGeOn (q := q) D' lam a := hhess_collar.mono_set hD'_sub_collar
  -- Construct `u' ∈ InV D'` supported in `W₀`
  obtain ⟨ρ, hρ⟩ := hW_smooth p ⟨hpW, hp⟩
  obtain ⟨r₀, hr₀_pos, hr₀_lt, hcb_W₀, ρ_glob, hρ_glob, hρ_D_B₁, hρ_fr_B₁, hρ_p0,
    e, c₀, L, he_norm, hc₀, hL, hρ_lip, hρ_dir,
    I₀, U, hU_smooth, hU_tsupp, hU_contract, hU_one⟩ :=
    exists_local_tangential_data hq hW₀_open hp hpW₀ hρ
  have hB₁_sub_star : Metric.ball p (3 * r₀) ⊆ Metric.ball p r_star := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall p (4 * r₀) :=
      Metric.closedBall_subset_closedBall (by linarith) (Metric.ball_subset_closedBall hz)
    exact (hcb_W₀ hz_cb).2
  have hρ_D'_B₁ : ∀ z ∈ Metric.ball p (3 * r₀), z ∈ D' ↔ ρ_glob z < 0 := by
    intro z hz
    exact ⟨fun hzD' => (hρ_D_B₁ z hz).mp hzD'.1,
      fun hneg => ⟨(hρ_D_B₁ z hz).mpr hneg, hB₁_sub_star hz⟩⟩
  obtain ⟨u', hu'_inV, hu'_ae⟩ :=
    inV_of_tangential_smooth hD'_open Metric.isOpen_ball
      (isCompact_closedBall p (2 * r₀))
      (Metric.closedBall_subset_ball (by linarith : 2 * r₀ < 3 * r₀))
      hρ_glob.contDiffOn hρ_D'_B₁ hU_smooth hU_tsupp hU_contract
  -- Apply Theorem 9.1 on `D'` and contradict divergence on `D ∩ B(p, r₀) ⊆ D'`
  obtain ⟨C, _hC_pos, hthm⟩ := thm_9_1
  have h_upper :=
    hthm hq_lt_n D' lam a hD'_bdd hD'_pc hlam_D' ha_cont ha_nonneg hhess_D' u' hu'_inV
  have h_sub_r₀ : Metric.ball p r₀ ⊆ Metric.ball p (3 * r₀) :=
    Metric.ball_subset_ball (by linarith)
  have h_sub_D' : D ∩ Metric.ball p r₀ ⊆ D' := fun z hz =>
    ⟨hz.1, hB₁_sub_star (h_sub_r₀ hz.2)⟩
  have h_div : (∫⁻ x in D ∩ Metric.ball p r₀,
      ENNReal.ofReal ((bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b))) = ⊤ :=
    lintegral_collar_weight_eq_top hD_open hp hr₀_pos hr₀_lt hρ_glob
      (fun z hz => hρ_D_B₁ z (h_sub_r₀ hz))
      (fun z hz => hρ_fr_B₁ z (h_sub_r₀ hz)) hρ_p0
      he_norm hc₀ hL
      (fun x hx y hy => hρ_lip x (h_sub_r₀ hx) y (h_sub_r₀ hy))
      (fun w t₁ t₂ ht hseg => hρ_dir w t₁ t₂ ht (fun s hs => h_sub_r₀ (hseg s hs)))
      hb_le
  have hae_on_r₀ :
      (fun x : Cn n =>
        ENNReal.ofReal c *
          ENNReal.ofReal ((bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b))) ≤ᵐ[volume.restrict (D ∩ Metric.ball p r₀)]
      fun x : Cn n =>
        ENNReal.ofReal (a x) *
          ∑ I : MultiIdx n (q + 1), ‖((u'.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
    filter_upwards [ae_restrict_of_ae (hu'_ae I₀),
      ae_restrict_mem (hD_open.inter Metric.isOpen_ball).measurableSet] with x hx_u hx_mem
    have hxD' : x ∈ D' := h_sub_D' hx_mem
    have hu_val : ((u'.ofLp I₀ : L2Fn n) : Cn n → ℂ) x = 1 := by
      rw [hx_u, Set.indicator_of_mem hxD', hU_one x hx_mem.2]
    have hsum_ge : (1 : ℝ≥0∞) ≤
        ∑ I : MultiIdx n (q + 1), ‖((u'.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
      calc (1 : ℝ≥0∞) = ‖((u'.ofLp I₀ : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by simp [hu_val]
        _ ≤ ∑ I : MultiIdx n (q + 1), ‖((u'.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 :=
            Finset.single_le_sum
              (f := fun I : MultiIdx n (q + 1) => ‖((u'.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2)
              (fun _ _ => (zero_le : (0 : ℝ≥0∞) ≤ _)) (Finset.mem_univ I₀)
    have ha_eq : ENNReal.ofReal c *
        ENNReal.ofReal ((bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b)) =
        ENNReal.ofReal (a x) := by
      rw [← ENNReal.ofReal_mul hc_pos.le]
      dsimp [a]; ring_nf
    rw [ha_eq]
    calc ENNReal.ofReal (a x) = ENNReal.ofReal (a x) * 1 := (mul_one _).symm
      _ ≤ ENNReal.ofReal (a x) *
            ∑ I : MultiIdx n (q + 1), ‖((u'.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_ge zero_le
  have h_top_le : (⊤ : ℝ≥0∞) ≤ ENNReal.ofReal (C * max 1 (essOsc D' lam) * Qform D' u') := by
    have hc_ne0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc_pos).ne'
    calc (⊤ : ℝ≥0∞)
        = ENNReal.ofReal c * ⊤ := (ENNReal.mul_top hc_ne0).symm
      _ = ENNReal.ofReal c *
            ∫⁻ x in D ∩ Metric.ball p r₀,
              ENNReal.ofReal ((bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b)) := by
            rw [h_div]
      _ = ∫⁻ x in D ∩ Metric.ball p r₀,
            ENNReal.ofReal c *
              ENNReal.ofReal ((bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b)) := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ∫⁻ x in D ∩ Metric.ball p r₀,
            ENNReal.ofReal (a x) *
              ∑ I : MultiIdx n (q + 1), ‖((u'.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 :=
            lintegral_mono_ae hae_on_r₀
      _ ≤ ∫⁻ x in D',
            ENNReal.ofReal (a x) *
              ∑ I : MultiIdx n (q + 1), ‖((u'.ofLp I : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 :=
            lintegral_mono' (Measure.restrict_mono h_sub_D' le_rfl) le_rfl
      _ ≤ ENNReal.ofReal (C * max 1 (essOsc D' lam) * Qform D' u') := h_upper
  exact (h_top_le.trans_lt ENNReal.ofReal_lt_top).false

/-- [prop:half-order] **Proposition 12.2** (Sharp half-order logarithmic obstruction). Let `D ⋐ ℂⁿ`
be a bounded domain, `1 ≤ q + 1 < n`, and `W` an open neighborhood of `p ∈ ∂D` such that `W ∩ ∂D` is
a `C^∞` hypersurface and `W ∩ D` lies on one side of it. Then:
(i) there exists `u ∈ 𝒱_{q+1}(D)`, smooth on `closure D ∩ W` and supported in `W`, such that
`E₀ u ∉ H^{1/2, -b}(ℝ²ⁿ)` for all `0 ≤ b ≤ 1 / 2`; and
(ii) if `D` is pseudoconvex and `0 ≤ b ≤ 1 / 2`, no `λ ∈ L^∞(D; ℝ)` satisfies `H^{[q+1]}_λ ≥ 0` in
distributions on `D` and `H^{[q+1]}_λ ≥ c δ_D⁻¹ ℓ(δ_D)^{-2b} Id` in distributions on
`W ∩ {z ∈ D : δ_D(z) < t₀}` for any `c, t₀ > 0`. -/
theorem prop_12_2 {n : ℕ} (D : Set (Cn n)) (hD : IsDomain D) (hb : Bornology.IsBounded D)
    (q : ℕ) (hq : q + 1 < n)
    (p : Cn n) (hp : p ∈ frontier D) (W : Set (Cn n)) (hW_open : IsOpen W) (hpW : p ∈ W)
    (hW_smooth : ∀ x ∈ W ∩ frontier D, ∃ ρ : Cn n → ℝ, IsLocalDefiningFunction ∞ D x ρ) :
    (∃ u : L2Form n (q + 1), InV D u ∧
      (∃ U : MultiIdx n (q + 1) → Cn n → ℂ,
        (∀ I : MultiIdx n (q + 1), ContDiffOn ℝ ∞ (U I) (closure D ∩ W) ∧ tsupport (U I) ⊆ W) ∧
        (∀ I : MultiIdx n (q + 1),
          ((u.ofLp I : L2Fn n) : Cn n → ℂ) =ᵐ[MeasureTheory.volume.restrict D] U I)) ∧
      (∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 → sobolevNormSq (1 / 2) b u = ⊤)) ∧
    (IsPseudoconvex D → ∀ b : ℝ, 0 ≤ b → b ≤ 1 / 2 →
      ¬ ∃ (lam : Cn n → ℝ) (c t₀ : ℝ),
        0 < c ∧ 0 < t₀ ∧
        MeasureTheory.MemLp lam ⊤ (MeasureTheory.volume.restrict D) ∧
        HessGeOn (q := q) D lam (fun _ => 0) ∧
        HessGeOn (q := q) {x | x ∈ D ∧ x ∈ W ∧ bdist D x < t₀} lam
          (fun x => c * (bdist D x) ^ (-1 : ℝ) * (ell (bdist D x)) ^ (-2 * b))) :=
  ⟨prop_12_2_1 D hD hb q hq p hp W hW_open hpW hW_smooth,
    fun hpc b hb0 hb1 => prop_12_2_2 D hD hb hpc q hq p hp W hW_open hpW hW_smooth b hb0 hb1⟩

end CConvexGromov.Paper
