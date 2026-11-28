import CConvexGromov.Foundations.Bergman
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Foundations.API.Bergman
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Foundations.API.Psh
import CConvexGromov.Cited.BergmanReproducing
import CConvexGromov.Paper.S14.Cor_14_2
import Mathlib.Analysis.InnerProductSpace.Spectrum

/-!
# Corollary 15.1: Degree-Dependent Bergman Criterion

Paper, §15.1, Corollary 15.1 (`[cor:bergman-criterion]`): on a bounded pseudoconvex open set
`D ⋐ ℂⁿ` (with no `ℂ`-convexity assumption) whose log-Bergman kernel satisfies the self-bounded
gradient condition `(15.2)` and whose `(q + 1)`-trace of the Bergman metric satisfies `(15.3)` on
`{δ_D < t₀}`, the collar weighted `L²` estimate `(14.5)` holds in every degree `q' ≥ q`; under a
power bound `ρ(t) ≤ C₀ t^α` (`0 < α < 1`), the logarithmic zero-extension estimate `(14.6)` holds
in every degree `q' ≥ q`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Paper

section

open MeasureTheory Set
open scoped ContDiff InnerProductSpace

private lemma finrank_cn (n : ℕ) : Module.finrank ℂ (Cn n) = n := by
  simp [Cn]

private lemma star_wedgeSign {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    star (wedgeSign S j) = wedgeSign S j := by
  unfold wedgeSign
  simp

private lemma wedgeSign_mul_self {n : ℕ} (S : Finset (Fin n)) (j : Fin n) :
    wedgeSign S j * wedgeSign S j = 1 := by
  unfold wedgeSign
  rw [← mul_pow]
  norm_num

private lemma wedgeSign_insert_pair_of_lt {n : ℕ} {S : Finset (Fin n)} {j k : Fin n}
    (hj : j ∉ S) (_hk : k ∉ S) (hjk : j < k) :
    wedgeSign (insert j (insert k S)) k * wedgeSign (insert j (insert k S)) j =
      -(wedgeSign S j * wedgeSign S k) := by
  unfold wedgeSign
  have hf_j : (insert j (insert k S)).filter (· < j) = S.filter (· < j) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | rfl | hiS, hij⟩
      · exact (lt_irrefl _ hij).elim
      · exact (lt_asymm hjk hij).elim
      · exact ⟨hiS, hij⟩
    · exact fun ⟨hiS, hij⟩ => ⟨Or.inr (Or.inr hiS), hij⟩
  have hf_k : (insert j (insert k S)).filter (· < k) = insert j (S.filter (· < k)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_insert]
    constructor
    · rintro ⟨rfl | rfl | hiS, hik⟩
      · exact Or.inl rfl
      · exact (lt_irrefl _ hik).elim
      · exact Or.inr ⟨hiS, hik⟩
    · rintro (rfl | ⟨hiS, hik⟩)
      · exact ⟨Or.inl rfl, hjk⟩
      · exact ⟨Or.inr (Or.inr hiS), hik⟩
  have hj_not : j ∉ S.filter (· < k) := fun h => hj (Finset.mem_filter.mp h).1
  rw [hf_j, hf_k, Finset.card_insert_of_notMem hj_not, pow_succ]
  ring

private lemma wedgeSign_insert_pair {n : ℕ} {S : Finset (Fin n)} {j k : Fin n}
    (hj : j ∉ S) (hk : k ∉ S) (hjk : j ≠ k) :
    wedgeSign (insert j (insert k S)) k * wedgeSign (insert j (insert k S)) j =
      -(wedgeSign S j * wedgeSign S k) := by
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact wedgeSign_insert_pair_of_lt hj hk hlt
  · rw [Finset.insert_comm, mul_comm, wedgeSign_insert_pair_of_lt hk hj hgt, mul_comm]

private lemma ofReal_norm_sq_eq_mul_star (w : ℂ) : ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
  simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Pointwise interior-product norm bound `|z ⌟ η|² ≤ |z|² |η|²` on `(0, q+1)`-forms, proved via
the exact algebraic Lagrange identity `|z ⌟ η|² + |z̄ ∧ η|² = |z|² |η|²` on exterior subsets. -/
private lemma interior_prod_norm_sq_le {n q : ℕ} (z : Fin n → ℂ) (η : MultiIdx n (q + 1) → ℂ) :
    (∑ K : MultiIdx n q, ‖∑ j : Fin n, z j * formCoeffExt η j K‖ ^ 2) ≤
      (∑ j : Fin n, ‖z j‖ ^ 2) * (∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2) := by
  classical
  let f : Finset (Fin n) → ℂ := fun S => if h : S.card = q + 1 then η ⟨S, h⟩ else 0
  let a : Finset (Fin n) → Fin n → ℂ := fun S j =>
    if j ∈ S then 0 else z j * wedgeSign S j * f (insert j S)
  let b : Finset (Fin n) → Fin n → ℂ := fun S k =>
    if k ∈ S then star (z k) * wedgeSign S k * f (S.erase k) else 0
  let Aterm : Finset (Fin n) → ℂ := fun S => ∑ j : Fin n, a S j
  let Bterm : Finset (Fin n) → ℂ := fun S => ∑ k : Fin n, b S k
  let toggle : Fin n → Equiv.Perm (Finset (Fin n)) := fun m =>
    { toFun := fun S => if m ∈ S then S.erase m else insert m S
      invFun := fun S => if m ∈ S then S.erase m else insert m S
      left_inv := fun S => by
        by_cases hm : m ∈ S
        · simp [hm, Finset.insert_erase hm]
        · simp [hm, Finset.erase_insert hm]
      right_inv := fun S => by
        by_cases hm : m ∈ S
        · simp [hm, Finset.insert_erase hm]
        · simp [hm, Finset.erase_insert hm] }
  have hK_eq : ∀ K : MultiIdx n q, (∑ j : Fin n, z j * formCoeffExt η j K) = Aterm K.1 := by
    intro K
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j ∈ K.1
    · simp [a, hj, formCoeffExt_of_mem η hj]
    · have hcard : (insert j K.1).card = q + 1 := by
        rw [Finset.card_insert_of_notMem hj, K.2]
      have hf_ins : f (insert j K.1) = η ⟨insert j K.1, hcard⟩ := by
        simp [f, hcard]
      rw [formCoeffExt_of_notMem η hj]
      simp only [a, hj, ite_false, hf_ins]
      ring
  let emb_q : MultiIdx n q ↪ Finset (Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  have h_lhs_le :
      (∑ K : MultiIdx n q, ‖∑ j : Fin n, z j * formCoeffExt η j K‖ ^ 2) ≤
        ∑ S : Finset (Fin n), ‖Aterm S‖ ^ 2 := by
    calc (∑ K : MultiIdx n q, ‖∑ j : Fin n, z j * formCoeffExt η j K‖ ^ 2)
        = ∑ K : MultiIdx n q, ‖Aterm K.1‖ ^ 2 :=
          Finset.sum_congr rfl fun K _ => by rw [hK_eq K]
      _ = ∑ S ∈ Finset.univ.map emb_q, ‖Aterm S‖ ^ 2 :=
          (Finset.sum_map Finset.univ emb_q (fun S => ‖Aterm S‖ ^ 2)).symm
      _ ≤ ∑ S : Finset (Fin n), ‖Aterm S‖ ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun S => sq_nonneg ‖Aterm S‖
  let emb_q1 : MultiIdx n (q + 1) ↪ Finset (Fin n) := ⟨Subtype.val, Subtype.val_injective⟩
  have hf_sum : (∑ S : Finset (Fin n), ‖f S‖ ^ 2) = ∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map emb_q1)),
      Finset.sum_map Finset.univ emb_q1 (fun S => ‖f S‖ ^ 2)]
    · refine Finset.sum_congr rfl fun I _ => ?_
      dsimp [f, emb_q1]
      split_ifs with h
      · rfl
      · exact (h I.2).elim
    · intro S _ hS
      have hcard : S.card ≠ q + 1 := fun hc =>
        hS (Finset.mem_map.mpr ⟨⟨S, hc⟩, Finset.mem_univ _, rfl⟩)
      simp [f, hcard]
  have h_id : (∑ S : Finset (Fin n), ‖Aterm S‖ ^ 2) + (∑ S : Finset (Fin n), ‖Bterm S‖ ^ 2) =
      (∑ j : Fin n, ‖z j‖ ^ 2) * (∑ S : Finset (Fin n), ‖f S‖ ^ 2) := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum]
    have hA_expand : ∀ S : Finset (Fin n),
        ((‖Aterm S‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin n, ∑ k : Fin n, a S j * star (a S k) := by
      intro S
      rw [ofReal_norm_sq_eq_mul_star]
      dsimp [Aterm]
      rw [map_sum, Finset.sum_mul_sum]
    have hB_expand : ∀ S : Finset (Fin n),
        ((‖Bterm S‖ ^ 2 : ℝ) : ℂ) = ∑ j : Fin n, ∑ k : Fin n, b S k * star (b S j) := by
      intro S
      rw [ofReal_norm_sq_eq_mul_star]
      dsimp [Bterm]
      rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    simp_rw [hA_expand, hB_expand]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin n)))),
      Finset.sum_comm (s := (Finset.univ : Finset (Finset (Fin n))))]
    have h_inner_comm : ∀ j : Fin n,
        (∑ S : Finset (Fin n), ∑ k : Fin n, a S j * star (a S k)) =
          ∑ k : Fin n, ∑ S : Finset (Fin n), a S j * star (a S k) :=
      fun _ => Finset.sum_comm
    have h_inner_comm' : ∀ j : Fin n,
        (∑ S : Finset (Fin n), ∑ k : Fin n, b S k * star (b S j)) =
          ∑ k : Fin n, ∑ S : Finset (Fin n), b S k * star (b S j) :=
      fun _ => Finset.sum_comm
    simp_rw [h_inner_comm, h_inner_comm']
    have mem_toggle_self : ∀ (m : Fin n) (S : Finset (Fin n)),
        m ∈ toggle m S ↔ m ∉ S := by
      intro m S
      by_cases hm : m ∈ S
      · simp [toggle, hm]
      · simp [toggle, hm]
    have mem_toggle_of_ne : ∀ {m r : Fin n}, r ≠ m → ∀ (S : Finset (Fin n)),
        r ∈ toggle m S ↔ r ∈ S := by
      intro m r hrm S
      by_cases hm : m ∈ S
      · simp [toggle, hm, hrm]
      · simp [toggle, hm, hrm]
    have hpair : ∀ j k : Fin n,
        (∑ S : Finset (Fin n), a S j * star (a S k)) +
          (∑ S : Finset (Fin n), b S k * star (b S j)) =
          if j = k then ((‖z j‖ ^ 2 : ℝ) : ℂ) * (∑ S : Finset (Fin n), ((‖f S‖ ^ 2 : ℝ) : ℂ))
          else 0 := by
      intro j k
      by_cases hjk : j = k
      · subst hjk
        simp only [ite_true]
        rw [← Finset.sum_add_distrib]
        have hterm : ∀ S : Finset (Fin n),
            a S j * star (a S j) + b S j * star (b S j) =
              ((‖z j‖ ^ 2 : ℝ) : ℂ) * ((‖f (toggle j S)‖ ^ 2 : ℝ) : ℂ) := by
          intro S
          rw [ofReal_norm_sq_eq_mul_star, ofReal_norm_sq_eq_mul_star]
          by_cases hj : j ∈ S
          · have htog : toggle j S = S.erase j := by simp [toggle, hj]
            simp only [a, b, hj, ite_true, zero_mul, zero_add, htog, star_mul, star_star,
              star_wedgeSign]
            have hw := wedgeSign_mul_self S j
            linear_combination (z j * star (z j) * f (S.erase j) * star (f (S.erase j))) * hw
          · have htog : toggle j S = insert j S := by simp [toggle, hj]
            simp only [a, b, hj, ite_false, zero_mul, add_zero, htog, star_mul, star_wedgeSign]
            have hw := wedgeSign_mul_self S j
            linear_combination (z j * star (z j) * f (insert j S) * star (f (insert j S))) * hw
        simp_rw [hterm, ← Finset.mul_sum]
        rw [Equiv.sum_comp (toggle j) (fun S => ((‖f S‖ ^ 2 : ℝ) : ℂ))]
      · simp only [hjk, ite_false]
        rw [← Equiv.sum_comp ((toggle k).trans (toggle j)) (fun L => b L k * star (b L j)),
          ← Finset.sum_add_distrib]
        refine Finset.sum_eq_zero fun S _ => ?_
        change a S j * star (a S k) +
          b (toggle j (toggle k S)) k * star (b (toggle j (toggle k S)) j) = 0
        by_cases hj : j ∈ S
        · have hj_L : j ∉ toggle j (toggle k S) := by
            rw [mem_toggle_self, not_not, mem_toggle_of_ne hjk]
            exact hj
          have ha0 : a S j = 0 := by simp [a, hj]
          have hb0 : b (toggle j (toggle k S)) j = 0 := by simp [b, hj_L]
          rw [ha0, hb0]
          simp
        · by_cases hk : k ∈ S
          · have hk_L : k ∉ toggle j (toggle k S) := by
              rw [mem_toggle_of_ne (Ne.symm hjk), mem_toggle_self, not_not]
              exact hk
            have ha0 : a S k = 0 := by simp [a, hk]
            have hb0 : b (toggle j (toggle k S)) k = 0 := by simp [b, hk_L]
            rw [ha0, hb0]
            simp
          · have htk : toggle k S = insert k S := by simp [toggle, hk]
            have hj_not_ins : j ∉ insert k S := by simp [hj, hjk]
            have hL : toggle j (toggle k S) = insert j (insert k S) := by
              rw [htk]
              simp [toggle, hj_not_ins]
            rw [hL]
            have hj_L : j ∈ insert j (insert k S) := Finset.mem_insert_self j (insert k S)
            have hk_L : k ∈ insert j (insert k S) :=
              Finset.mem_insert_of_mem (Finset.mem_insert_self k S)
            have herase_j : (insert j (insert k S)).erase j = insert k S :=
              Finset.erase_insert hj_not_ins
            have hk_not_ins : k ∉ insert j S := by simp [hk, Ne.symm hjk]
            have herase_k : (insert j (insert k S)).erase k = insert j S := by
              rw [Finset.insert_comm]
              exact Finset.erase_insert hk_not_ins
            simp only [a, b, hj, hk, hk_L, hj_L, ite_true, ite_false, herase_k, herase_j,
              star_mul, star_star, star_wedgeSign]
            have hw := wedgeSign_insert_pair hj hk hjk
            linear_combination
              (z j * star (z k) * f (insert j S) * star (f (insert k S))) * hw
    rw [← Finset.sum_add_distrib]
    calc ∑ j : Fin n, ((∑ k : Fin n, ∑ S : Finset (Fin n), a S j * star (a S k)) +
            (∑ k : Fin n, ∑ S : Finset (Fin n), b S k * star (b S j)))
        = ∑ j : Fin n, ∑ k : Fin n,
            ((∑ S : Finset (Fin n), a S j * star (a S k)) +
              (∑ S : Finset (Fin n), b S k * star (b S j))) :=
          Finset.sum_congr rfl fun j _ => (Finset.sum_add_distrib).symm
      _ = ∑ j : Fin n, ∑ k : Fin n,
            (if j = k then ((‖z j‖ ^ 2 : ℝ) : ℂ) * (∑ S : Finset (Fin n), ((‖f S‖ ^ 2 : ℝ) : ℂ))
              else 0) :=
          Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => hpair j k
      _ = (∑ j : Fin n, ((‖z j‖ ^ 2 : ℝ) : ℂ)) *
            (∑ S : Finset (Fin n), ((‖f S‖ ^ 2 : ℝ) : ℂ)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_ite_eq]
          simp
  rw [hf_sum] at h_id
  have hB_nn : 0 ≤ ∑ S : Finset (Fin n), ‖Bterm S‖ ^ 2 :=
    Finset.sum_nonneg fun S _ => sq_nonneg ‖Bterm S‖
  linarith

/-- Summation-splitting bound: if `θ` is nondecreasing on `Fin n`, `0 ≤ w_i ≤ S`, and
`∑_i w_i = (q + 1) S`, then `∑_i θ_i w_i ≥ (θ_0 + ⋯ + θ_q) S`. -/
private lemma monotone_weighted_sum_ge {n q : ℕ} (hq : q < n)
    (θ w : Fin n → ℝ) (hθ : Monotone θ) (S : ℝ)
    (hw_nn : ∀ i : Fin n, 0 ≤ w i) (hw_le : ∀ i : Fin n, w i ≤ S)
    (hw_sum : ∑ i : Fin n, w i = ((q : ℝ) + 1) * S) :
    (∑ m : Fin (q + 1), θ (Fin.castLE (by omega) m)) * S ≤ ∑ i : Fin n, θ i * w i := by
  classical
  have hle : q + 1 ≤ n := by omega
  let qIdx : Fin n := ⟨q, hq⟩
  let emb : Fin (q + 1) ↪ Fin n := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  let low : Finset (Fin n) := Finset.univ.map emb
  have hlow_card : (low.card : ℝ) = (q : ℝ) + 1 := by
    simp [low]
  have hlow_sum_θ : ∑ i ∈ low, θ i = ∑ m : Fin (q + 1), θ (Fin.castLE hle m) :=
    Finset.sum_map Finset.univ emb θ
  have h_low_ineq : ∀ i ∈ low, θ qIdx * w i - θ qIdx * S ≤ θ i * w i - θ i * S := by
    intro i hi
    rcases Finset.mem_map.mp hi with ⟨m, _, rfl⟩
    have hi_le : emb m ≤ qIdx := Fin.le_def.mpr (by simp [emb, qIdx]; omega)
    have hθ_le : θ (emb m) ≤ θ qIdx := hθ hi_le
    have hw_i : w (emb m) ≤ S := hw_le (emb m)
    nlinarith
  have h_high_ineq : ∀ i ∈ lowᶜ, θ qIdx * w i ≤ θ i * w i := by
    intro i hi
    have hnot : ¬ (i.val < q + 1) := by
      intro hlt
      exact (Finset.mem_compl.mp hi) (Finset.mem_map.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, by ext; rfl⟩)
    have hi_ge : qIdx ≤ i := Fin.le_def.mpr (by simp [qIdx]; omega)
    exact mul_le_mul_of_nonneg_right (hθ hi_ge) (hw_nn i)
  have h1 := Finset.sum_le_sum h_low_ineq
  have h2 := Finset.sum_le_sum h_high_ineq
  have h_w_split : (∑ i ∈ low, w i) + (∑ i ∈ lowᶜ, w i) = ∑ i : Fin n, w i :=
    Finset.sum_add_sum_compl low w
  have h_θw_split : (∑ i ∈ low, θ i * w i) + (∑ i ∈ lowᶜ, θ i * w i) = ∑ i : Fin n, θ i * w i :=
    Finset.sum_add_sum_compl low (fun i => θ i * w i)
  have hlhs_simp :
      (∑ i ∈ low, (θ qIdx * w i - θ qIdx * S)) + (∑ i ∈ lowᶜ, θ qIdx * w i) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum lowᶜ, Finset.sum_const,
      nsmul_eq_mul, hlow_card]
    calc θ qIdx * (∑ i ∈ low, w i) - ((q : ℝ) + 1) * (θ qIdx * S) + θ qIdx * (∑ i ∈ lowᶜ, w i)
        = θ qIdx * ((∑ i ∈ low, w i) + (∑ i ∈ lowᶜ, w i)) - ((q : ℝ) + 1) * (θ qIdx * S) := by
          ring
      _ = θ qIdx * (((q : ℝ) + 1) * S) - ((q : ℝ) + 1) * (θ qIdx * S) := by
          rw [h_w_split, hw_sum]
      _ = 0 := by ring
  have hrhs_simp :
      (∑ i ∈ low, (θ i * w i - θ i * S)) + (∑ i ∈ lowᶜ, θ i * w i) =
        (∑ i : Fin n, θ i * w i) - (∑ m : Fin (q + 1), θ (Fin.castLE hle m)) * S := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hlow_sum_θ]
    linarith [h_θw_split]
  linarith [add_le_add h1 h2, hlhs_simp, hrhs_simp]

/-- Spectral diagonalization of `v ↦ leviFormVec Ψ z v` at a fixed point `z ∈ ℂⁿ`: there exist
an orthonormal basis `b` of `ℂⁿ` and nondecreasing real eigenvalues `θ_0 ≤ ⋯ ≤ θ_{n-1}` such that
`leviFormVec Ψ z v = ∑_i θ_i ‖⟪b_i, v⟫_ℂ‖²` for every `v ∈ ℂⁿ`. -/
private lemma leviFormVec_spectral_decomp {n : ℕ} (Ψ : Cn n → ℝ) (z : Cn n) :
    ∃ (b : OrthonormalBasis (Fin n) ℂ (Cn n)) (θ : Fin n → ℝ),
      Monotone θ ∧ ∀ v : Cn n, leviFormVec Ψ z v = ∑ i : Fin n, θ i * ‖⟪b i, v⟫_ℂ‖ ^ 2 := by
  let H : Fin n → Fin n → ℂ := fun k j =>
    (ddbarTest Ψ j k z + star (ddbarTest Ψ k j z)) / 2
  have hH_symm : ∀ j k : Fin n, star (H j k) = H k j := by
    intro j k
    dsimp [H]
    simp only [map_div₀, map_add, RingHomCompTriple.comp_apply, RingHom.id_apply, map_ofNat]
    rw [add_comm]
  let T : Cn n →ₗ[ℂ] Cn n :=
    { toFun := fun v => WithLp.toLp 2 fun k => ∑ j : Fin n, H k j * v.ofLp j
      map_add' := fun u v => by
        apply PiLp.ext
        intro k
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        apply PiLp.ext
        intro k
        simp [Finset.mul_sum, mul_left_comm] }
  have hT : T.IsSymmetric := by
    intro u v
    rw [PiLp.inner_apply, PiLp.inner_apply]
    simp only [T, RCLike.inner_apply, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
      ← Complex.star_def, star_sum, star_mul]
    have hlhs : (∑ j : Fin n, v.ofLp j * ∑ k : Fin n, star (u.ofLp k) * star (H j k)) =
        ∑ j : Fin n, ∑ k : Fin n, v.ofLp j * (star (u.ofLp k) * star (H j k)) :=
      Finset.sum_congr rfl fun j _ => Finset.mul_sum _ _ _
    rw [hlhs]
    have hrhs' : (∑ k : Fin n, (∑ j : Fin n, H k j * v.ofLp j) * star (u.ofLp k)) =
        ∑ j : Fin n, ∑ k : Fin n, (H k j * v.ofLp j) * star (u.ofLp k) := by
      calc (∑ k : Fin n, (∑ j : Fin n, H k j * v.ofLp j) * star (u.ofLp k))
          = ∑ k : Fin n, ∑ j : Fin n, (H k j * v.ofLp j) * star (u.ofLp k) :=
            Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
        _ = ∑ j : Fin n, ∑ k : Fin n, (H k j * v.ofLp j) * star (u.ofLp k) :=
            Finset.sum_comm
    rw [hrhs']
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hH_symm j k]
    ring
  have hlevi_eq_re : ∀ v : Cn n, leviFormVec Ψ z v = RCLike.re ⟪v, T v⟫_ℂ := by
    intro v
    let M : Fin n → Fin n → ℂ := fun j k => ddbarTest Ψ j k z * v.ofLp j * star (v.ofLp k)
    have hinner : ⟪v, T v⟫_ℂ =
        ((∑ j : Fin n, ∑ k : Fin n, M j k) + star (∑ j : Fin n, ∑ k : Fin n, M j k)) / 2 := by
      rw [PiLp.inner_apply]
      simp only [T, RCLike.inner_apply, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        ← Complex.star_def]
      have h1 : (∑ k : Fin n, (∑ j : Fin n, H k j * v.ofLp j) * star (v.ofLp k)) =
          ∑ j : Fin n, ∑ k : Fin n, (M j k + star (M k j)) / 2 := by
        calc (∑ k : Fin n, (∑ j : Fin n, H k j * v.ofLp j) * star (v.ofLp k))
            = ∑ k : Fin n, ∑ j : Fin n, (H k j * v.ofLp j) * star (v.ofLp k) :=
              Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
          _ = ∑ j : Fin n, ∑ k : Fin n, (H k j * v.ofLp j) * star (v.ofLp k) :=
              Finset.sum_comm
          _ = ∑ j : Fin n, ∑ k : Fin n, (M j k + star (M k j)) / 2 := by
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
              simp only [H, M, star_mul, star_star]
              ring
      rw [h1]
      simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div, star_sum]
      congr 2
      exact Finset.sum_comm
    rw [hinner]
    let Z : ℂ := ∑ j : Fin n, ∑ k : Fin n, M j k
    have hre : RCLike.re ((Z + star Z) / 2) = Z.re := by
      change ((Z + (starRingEnd ℂ) Z) / 2).re = Z.re
      simp [Complex.add_re, Complex.conj_re, Complex.div_ofNat_re]
    rw [hre]
    simp [Z, M, leviFormVec, Complex.re_sum]
  have hn_fin : Module.finrank ℂ (Cn n) = n := finrank_cn n
  let b : OrthonormalBasis (Fin n) ℂ (Cn n) := (hT.eigenvectorBasis hn_fin).reindex Fin.revPerm
  let θ : Fin n → ℝ := fun i => hT.eigenvalues hn_fin i.rev
  have hb_apply : ∀ i : Fin n, b i = hT.eigenvectorBasis hn_fin i.rev := fun i => by simp [b]
  have hTb : ∀ i : Fin n, T (b i) = (θ i : ℂ) • b i := fun i => by
    rw [hb_apply]
    exact hT.apply_eigenvectorBasis hn_fin i.rev
  have hθ_mono : Monotone θ := fun i j hij =>
    hT.eigenvalues_antitone hn_fin (Fin.rev_le_rev.mpr hij)
  refine ⟨b, θ, hθ_mono, fun v => ?_⟩
  rw [hlevi_eq_re v, ← b.sum_inner_mul_inner v (T v), map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_in : ⟪b i, T v⟫_ℂ = (θ i : ℂ) * ⟪b i, v⟫_ℂ := by
    rw [← hT (b i) v, hTb i, inner_smul_left]
    simp
  rw [h_in, ← mul_assoc, mul_comm ⟪v, b i⟫_ℂ (θ i : ℂ), mul_assoc]
  have hre : RCLike.re ((θ i : ℂ) * (⟪v, b i⟫_ℂ * ⟪b i, v⟫_ℂ)) =
      θ i * RCLike.re (⟪v, b i⟫_ℂ * ⟪b i, v⟫_ℂ) := by simp
  have hsymm : ‖⟪v, b i⟫_ℂ‖ = ‖⟪b i, v⟫_ℂ‖ := norm_inner_symm v (b i)
  rw [hre, inner_mul_symm_re_eq_norm, norm_mul, hsymm]
  ring

/-- Global lower bound `B₀ ≤ log K_D` on any bounded open set `D ⊆ ℂⁿ`. -/
private lemma logBergman_bdd_below {n : ℕ} {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) :
    ∃ B₀ : ℝ, ∀ z ∈ D, B₀ ≤ Real.log (bergmanKernelDiag D z) := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, fun _ hz => False.elim hz⟩
  · have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
    obtain ⟨R, hsubR⟩ := hb.subset_closedBall (0 : Cn n)
    have hvol_lt_top : volume D < ⊤ :=
      (measure_mono hsubR).trans_lt (isCompact_closedBall (0 : Cn n) R).measure_lt_top
    have hvol_pos : 0 < volume D := hD.measure_pos volume ⟨z₀, hz₀⟩
    have hreal_pos : 0 < volume.real D := ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
    refine ⟨Real.log ((volume.real D)⁻¹), fun z hz => ?_⟩
    exact Real.log_le_log (inv_pos.mpr hreal_pos) (inv_measureReal_le_bergmanKernelDiag hD hb hz)

/-- Logarithmic upper bound `log K_D(x) ≤ C * ell (bdist D x)` on `{x ∈ D : bdist D x < t₀'}`
for `t₀' ≤ 1` (`1 ≤ n`). -/
private lemma logBergman_upper_ell {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)} (hD : IsOpen D)
    (hb : Bornology.IsBounded D) {t₀' : ℝ} (ht₀' : t₀' ≤ 1) :
    ∃ C : ℝ, ∀ x ∈ {x : Cn n | x ∈ D ∧ bdist D x < t₀'},
      Real.log (bergmanKernelDiag D x) ≤ C * ell (bdist D x) := by
  let C_const : ℝ := ((n : ℝ) / Real.pi) ^ n
  refine ⟨|Real.log C_const| + 2 * (n : ℝ), fun x hx => ?_⟩
  have hxD : x ∈ D := hx.1
  have hbd_pos : 0 < bdist D x := bdist_pos_of_isBounded hn hD hb hxD
  have hbd_le_one : bdist D x ≤ 1 := hx.2.le.trans ht₀'
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  obtain ⟨R, hsubR⟩ := hb.subset_closedBall (0 : Cn n)
  have hvol_lt_top : volume D < ⊤ :=
    (measure_mono hsubR).trans_lt (isCompact_closedBall (0 : Cn n) R).measure_lt_top
  have hvol_pos : 0 < volume D := hD.measure_pos volume ⟨x, hxD⟩
  have hreal_pos : 0 < volume.real D := ENNReal.toReal_pos hvol_pos.ne' hvol_lt_top.ne
  have hK_pos : 0 < bergmanKernelDiag D x :=
    (inv_pos.mpr hreal_pos).trans_le (inv_measureReal_le_bergmanKernelDiag hD hb hxD)
  have hC_pos : 0 < C_const := pow_pos (div_pos (Nat.cast_pos.mpr hn) Real.pi_pos) n
  have hrpow_pos : 0 < (bdist D x) ^ (-2 * (n : ℝ)) := Real.rpow_pos_of_pos hbd_pos _
  have hK_le : bergmanKernelDiag D x ≤ C_const * (bdist D x) ^ (-2 * (n : ℝ)) :=
    bergmanKernelDiag_le_const_mul_bdist_rpow hn hD hb hxD
  have hlog_le : Real.log (bergmanKernelDiag D x) ≤
      Real.log C_const + (-2 * (n : ℝ)) * Real.log (bdist D x) := by
    calc Real.log (bergmanKernelDiag D x)
        ≤ Real.log (C_const * (bdist D x) ^ (-2 * (n : ℝ))) := Real.log_le_log hK_pos hK_le
      _ = Real.log C_const + Real.log ((bdist D x) ^ (-2 * (n : ℝ))) :=
          Real.log_mul hC_pos.ne' hrpow_pos.ne'
      _ = Real.log C_const + (-2 * (n : ℝ)) * Real.log (bdist D x) := by
          rw [Real.log_rpow hbd_pos]
  have hell_ge_one : 1 ≤ ell (bdist D x) := one_le_ell hbd_pos hbd_le_one
  have hneg_log_le : -Real.log (bdist D x) ≤ ell (bdist D x) := by
    rw [ell_eq_one_sub_log hbd_pos]
    linarith
  have hterm1 : Real.log C_const ≤ |Real.log C_const| * ell (bdist D x) := by
    calc Real.log C_const
        ≤ |Real.log C_const| := le_abs_self _
      _ = |Real.log C_const| * 1 := (mul_one _).symm
      _ ≤ |Real.log C_const| * ell (bdist D x) :=
          mul_le_mul_of_nonneg_left hell_ge_one (abs_nonneg _)
  have hterm2 : (-2 * (n : ℝ)) * Real.log (bdist D x) ≤ (2 * (n : ℝ)) * ell (bdist D x) := by
    have hn_nn : (0 : ℝ) ≤ 2 * (n : ℝ) := by positivity
    calc (-2 * (n : ℝ)) * Real.log (bdist D x)
        = (2 * (n : ℝ)) * (-Real.log (bdist D x)) := by ring
      _ ≤ (2 * (n : ℝ)) * ell (bdist D x) := mul_le_mul_of_nonneg_left hneg_log_le hn_nn
  linarith

/-- Distributional `(q + 1)`-Hessian lower bound for `Ψ = log K_D` on
`{x ∈ D : bdist D x < min t₀ 1}` from the orthonormal `(q + 1)`-frame trace lower bound `(15.3)`. -/
private lemma logBergman_hessGeOn {n : ℕ} {D : Set (Cn n)}
    (hD : IsOpen D) (hb : Bornology.IsBounded D)
    {q : ℕ} (hq : q < n) {t₀ c : ℝ}
    {ρ : ℝ → ℝ} (hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀))
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (heig : ∀ z ∈ D, bdist D z < t₀ → ∀ e : Fin (q + 1) → Cn n, Orthonormal ℂ e →
      c * (ρ (bdist D z)) ^ (-2 : ℝ) ≤ ∑ j : Fin (q + 1), bergmanMetricSq D z (e j)) :
    HessGeOn (q := q) {x : Cn n | x ∈ D ∧ bdist D x < min t₀ 1}
      (fun z => Real.log (bergmanKernelDiag D z))
      (fun x => c * (ρ (bdist D x)) ^ (-2 : ℝ)) := by
  have hn : 1 ≤ n := by omega
  let Ψ : Cn n → ℝ := fun z => Real.log (bergmanKernelDiag D z)
  let U : Set (Cn n) := {x : Cn n | x ∈ D ∧ bdist D x < min t₀ 1}
  obtain ⟨hΨ_smooth, _, hΨ_levi, _⟩ := Cited.bergmanKernel_reproducing D hD hb
  have hU_open : IsOpen U := hD.inter (isOpen_lt (continuous_bdist D) continuous_const)
  have hΨ_c2_U : ContDiffOn ℝ 2 Ψ U := (hΨ_smooth.of_le (by simp)).mono fun _ hx => hx.1
  have hmaps : MapsTo (bdist D) U (Set.Ioo 0 t₀) := fun x hx =>
    ⟨bdist_pos_of_isBounded hn hD hb hx.1, lt_of_lt_of_le hx.2 (min_le_left t₀ 1)⟩
  have ha_cont : ContinuousOn (fun x => c * (ρ (bdist D x)) ^ (-2 : ℝ)) U :=
    continuousOn_const.mul ((hρ_cont.comp (continuous_bdist D).continuousOn hmaps).rpow_const
      fun x hx => Or.inl (hρ_pos (bdist D x) (hmaps hx)).ne')
  refine hessGeOn_of_contDiffOn hU_open hΨ_c2_U ha_cont fun x hx η => ?_
  obtain ⟨b, θ, hθ_mono, hlevi_spec⟩ := leviFormVec_spectral_decomp Ψ x
  have hθ_eq : ∀ i : Fin n, θ i = bergmanMetricSq D x (b i) := by
    intro i
    have hspec_i := hlevi_spec (b i)
    have hsum_i : (∑ j : Fin n, θ j * ‖⟪b j, b i⟫_ℂ‖ ^ 2) = θ i := by
      rw [Finset.sum_eq_single i]
      · simp [b.orthonormal.1 i]
      · intro j _ hji
        simp [b.orthonormal.2 hji]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    rw [hsum_i, hΨ_levi x hx.1 (b i)] at hspec_i
    exact hspec_i.symm
  have hle : q + 1 ≤ n := by omega
  let e : Fin (q + 1) → Cn n := fun m => b (Fin.castLE hle m)
  have he_ortho : Orthonormal ℂ e := by
    rw [orthonormal_iff_ite]
    intro i j
    have hb_ij := orthonormal_iff_ite.mp b.orthonormal (Fin.castLE hle i) (Fin.castLE hle j)
    simpa [e, (Fin.castLE_injective hle).eq_iff] using hb_ij
  have htrace_ge : c * (ρ (bdist D x)) ^ (-2 : ℝ) ≤
      ∑ m : Fin (q + 1), θ (Fin.castLE hle m) := by
    have h := heig x hx.1 (lt_of_lt_of_le hx.2 (min_le_left t₀ 1)) e he_ortho
    refine h.trans_eq ?_
    refine Finset.sum_congr rfl fun m _ => ?_
    exact (hθ_eq (Fin.castLE hle m)).symm
  let vK : MultiIdx n q → Cn n := fun K => WithLp.toLp 2 (fun j => formCoeffExt η j K)
  let w : Fin n → ℝ := fun i => ∑ K : MultiIdx n q, ‖⟪b i, vK K⟫_ℂ‖ ^ 2
  let S : ℝ := ∑ I : MultiIdx n (q + 1), ‖η I‖ ^ 2
  have hw_nn : ∀ i : Fin n, 0 ≤ w i := fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_le : ∀ i : Fin n, w i ≤ S := by
    intro i
    have hinner_eq : ∀ K : MultiIdx n q,
        ⟪b i, vK K⟫_ℂ = ∑ j : Fin n, star ((b i).ofLp j) * formCoeffExt η j K := by
      intro K
      rw [PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [vK, RCLike.inner_apply]
      rw [← Complex.star_def, mul_comm]
    have hbi_norm : (∑ j : Fin n, ‖star ((b i).ofLp j)‖ ^ 2) = 1 := by
      simp_rw [norm_star]
      rw [← EuclideanSpace.norm_sq_eq, b.orthonormal.1 i, one_pow]
    calc w i
        = ∑ K : MultiIdx n q, ‖∑ j : Fin n, star ((b i).ofLp j) * formCoeffExt η j K‖ ^ 2 :=
          Finset.sum_congr rfl fun K _ => by rw [hinner_eq K]
      _ ≤ (∑ j : Fin n, ‖star ((b i).ofLp j)‖ ^ 2) * S :=
          interior_prod_norm_sq_le (fun j => star ((b i).ofLp j)) η
      _ = S := by rw [hbi_norm, one_mul]
  have hw_sum : ∑ i : Fin n, w i = ((q : ℝ) + 1) * S := by
    have hparseval : ∀ v : Cn n, (∑ i : Fin n, ‖⟪b i, v⟫_ℂ‖ ^ 2) = ‖v‖ ^ 2 := by
      intro v
      have h1 : ‖v‖ ^ 2 = RCLike.re ⟪v, v⟫_ℂ := (inner_self_eq_norm_sq v).symm
      rw [h1, ← b.sum_inner_mul_inner v v, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hsymm : ‖⟪v, b i⟫_ℂ‖ = ‖⟪b i, v⟫_ℂ‖ := norm_inner_symm v (b i)
      rw [inner_mul_symm_re_eq_norm, norm_mul, hsymm, sq]
    calc (∑ i : Fin n, w i)
        = ∑ K : MultiIdx n q, ∑ i : Fin n, ‖⟪b i, vK K⟫_ℂ‖ ^ 2 := Finset.sum_comm
      _ = ∑ K : MultiIdx n q, ‖vK K‖ ^ 2 :=
          Finset.sum_congr rfl fun K _ => hparseval (vK K)
      _ = ∑ K : MultiIdx n q, ∑ j : Fin n, ‖formCoeffExt η j K‖ ^ 2 := by
          refine Finset.sum_congr rfl fun K _ => ?_
          rw [EuclideanSpace.norm_sq_eq]
      _ = ((q : ℝ) + 1) * S := sum_norm_sq_formCoeffExt η
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrhs_eq :
      (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
          ddbarTest Ψ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re =
        ∑ i : Fin n, θ i * w i := by
    calc (∑ K : MultiIdx n q, ∑ j : Fin n, ∑ k : Fin n,
            ddbarTest Ψ j k x * formCoeffExt η j K * star (formCoeffExt η k K)).re
        = ∑ K : MultiIdx n q, leviFormVec Ψ x (vK K) := by
          simp only [Complex.re_sum, leviFormVec, vK]
      _ = ∑ K : MultiIdx n q, ∑ i : Fin n, θ i * ‖⟪b i, vK K⟫_ℂ‖ ^ 2 :=
          Finset.sum_congr rfl fun K _ => hlevi_spec (vK K)
      _ = ∑ i : Fin n, ∑ K : MultiIdx n q, θ i * ‖⟪b i, vK K⟫_ℂ‖ ^ 2 := Finset.sum_comm
      _ = ∑ i : Fin n, θ i * w i :=
          Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
  rw [hrhs_eq]
  calc c * (ρ (bdist D x)) ^ (-2 : ℝ) * S
      ≤ (∑ m : Fin (q + 1), θ (Fin.castLE hle m)) * S :=
        mul_le_mul_of_nonneg_right htrace_ge hS_nn
    _ ≤ ∑ i : Fin n, θ i * w i :=
        monotone_weighted_sum_ge hq θ w hθ_mono S hw_nn hw_le hw_sum

end

/-- Corollary 15.1, part 1 (collar weighted `L²` estimate `(14.5)`): under the self-bounded
gradient condition `(15.2)` and the `(q + 1)`-frame trace lower bound `(15.3)` for the Bergman
metric on a bounded pseudoconvex `D ⋐ ℂⁿ`, for every `a > 0`, `0 < t₁ < min t₀ 1`, and
`q ≤ q' < n`, there exists `C_a > 0` such that the collar weighted `L²` norm on `{δ_D < t₁}` is
integrable and bounded by `C_a Q_D(u)` for all `u ∈ 𝒱_{q'+1}(D)`. -/
theorem cor_15_1_1 {n : ℕ} (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D)
    (A : ℝ) (hA : 0 < A)
    (hsbg : ∀ z ∈ D, ∀ v : Cn n,
      ‖dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v‖ ^ 2 ≤
        A * bergmanMetricSq D z v)
    (q : ℕ) (hq : q < n)
    (t₀ c : ℝ) (ht₀ : 0 < t₀) (hc : 0 < c)
    (ρ : ℝ → ℝ) (hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀))
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (heig : ∀ z ∈ D, bdist D z < t₀ → ∀ e : Fin (q + 1) → Cn n, Orthonormal ℂ e →
      c * (ρ (bdist D z)) ^ (-2 : ℝ) ≤ ∑ j : Fin (q + 1), bergmanMetricSq D z (e j)) :
    ∀ (a t₁ : ℝ), 0 < a → 0 < t₁ → t₁ < min t₀ 1 →
      ∀ (q' : ℕ), q ≤ q' → q' < n →
        ∃ C_a : ℝ, 0 < C_a ∧ ∀ u : L2Form n (q' + 1), InV D u →
          MeasureTheory.IntegrableOn
            (fun x =>
              (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
                ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a)))
            {x : Cn n | x ∈ D ∧ bdist D x < t₁} MeasureTheory.volume ∧
          (∫ x in {x : Cn n | x ∈ D ∧ bdist D x < t₁},
            (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
              ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a))) ≤
            C_a * Qform D u := by
  have hD : IsOpen D := hpc.isOpen
  have hn : 1 ≤ n := by omega
  let Ψ : Cn n → ℝ := fun z => Real.log (bergmanKernelDiag D z)
  obtain ⟨hΨ_smooth, hΨ_psh, hΨ_levi, _⟩ := Cited.bergmanKernel_reproducing D hD hb
  have hΨ_c2 : ContDiffOn ℝ 2 Ψ D := hΨ_smooth.of_le (by simp)
  have hΨ_bdd : ∃ B₀ : ℝ, ∀ z ∈ D, B₀ ≤ Ψ z := logBergman_bdd_below hD hb
  have hsbg' : ∀ z ∈ D, ∀ v : Cn n, ‖dFormReal Ψ z v‖ ^ 2 ≤ A * leviFormVec Ψ z v := by
    intro z hz v
    rw [hΨ_levi z hz v]
    exact hsbg z hz v
  let t₀' : ℝ := min t₀ 1
  have ht₀' : 0 < t₀' ∧ t₀' ≤ 1 := ⟨lt_min ht₀ zero_lt_one, min_le_right t₀ 1⟩
  have hsub_t₀ : Set.Ioo 0 t₀' ⊆ Set.Ioo 0 t₀ :=
    Set.Ioo_subset_Ioo_right (min_le_left t₀ 1)
  obtain ⟨C, hΨ_upper⟩ := logBergman_upper_ell hn hD hb (min_le_right t₀ 1)
  have hΨ_hess := logBergman_hessGeOn hD hb hq hρ_cont hρ_pos heig
  intro a t₁ ha ht₁₀ ht₁₁ q' hqq' hq'n
  exact cor_14_2_1 D hb hpc Ψ hΨ_c2 hΨ_psh hΨ_bdd A hA hsbg' q hq t₀' C c ht₀' hc ρ
    (hρ_cont.mono hsub_t₀) (fun t ht => hρ_pos t (hsub_t₀ ht)) hΨ_upper hΨ_hess
    a ha t₁ ⟨ht₁₀, ht₁₁⟩ q' hqq' hq'n

/-- Corollary 15.1, part 2 (zero-extension estimate `(14.6)` under power profile): if moreover
`ρ(t) ≤ C₀ t^α` on `(0, t₀)` with `C₀ > 0` and `0 < α < 1`, then for every `b > 1/2` and every
degree `q ≤ q' < n` there exists `C_b > 0` such that `ZeroExtensionEstimate D q' α b C_b` holds. -/
theorem cor_15_1_2 {n : ℕ} (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D)
    (A : ℝ) (hA : 0 < A)
    (hsbg : ∀ z ∈ D, ∀ v : Cn n,
      ‖dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v‖ ^ 2 ≤
        A * bergmanMetricSq D z v)
    (q : ℕ) (hq : q < n)
    (t₀ c : ℝ) (ht₀ : 0 < t₀) (hc : 0 < c)
    (ρ : ℝ → ℝ) (hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀))
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (heig : ∀ z ∈ D, bdist D z < t₀ → ∀ e : Fin (q + 1) → Cn n, Orthonormal ℂ e →
      c * (ρ (bdist D z)) ^ (-2 : ℝ) ≤ ∑ j : Fin (q + 1), bergmanMetricSq D z (e j))
    (C₀ α : ℝ) (hC₀ : 0 < C₀) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ_pow : ∀ t ∈ Set.Ioo 0 t₀, ρ t ≤ C₀ * t ^ α) :
    ∀ (b : ℝ), 1 / 2 < b → ∀ (q' : ℕ), q ≤ q' → q' < n →
      ∃ C_b : ℝ, 0 < C_b ∧ ZeroExtensionEstimate D q' α b C_b := by
  have _ := hC₀
  have hD : IsOpen D := hpc.isOpen
  have hn : 1 ≤ n := by omega
  let Ψ : Cn n → ℝ := fun z => Real.log (bergmanKernelDiag D z)
  obtain ⟨hΨ_smooth, hΨ_psh, hΨ_levi, _⟩ := Cited.bergmanKernel_reproducing D hD hb
  have hΨ_c2 : ContDiffOn ℝ 2 Ψ D := hΨ_smooth.of_le (by simp)
  have hΨ_bdd : ∃ B₀ : ℝ, ∀ z ∈ D, B₀ ≤ Ψ z := logBergman_bdd_below hD hb
  have hsbg' : ∀ z ∈ D, ∀ v : Cn n, ‖dFormReal Ψ z v‖ ^ 2 ≤ A * leviFormVec Ψ z v := by
    intro z hz v
    rw [hΨ_levi z hz v]
    exact hsbg z hz v
  let t₀' : ℝ := min t₀ 1
  have ht₀' : 0 < t₀' ∧ t₀' ≤ 1 := ⟨lt_min ht₀ zero_lt_one, min_le_right t₀ 1⟩
  have hsub_t₀ : Set.Ioo 0 t₀' ⊆ Set.Ioo 0 t₀ :=
    Set.Ioo_subset_Ioo_right (min_le_left t₀ 1)
  obtain ⟨C, hΨ_upper⟩ := logBergman_upper_ell hn hD hb (min_le_right t₀ 1)
  have hΨ_hess := logBergman_hessGeOn hD hb hq hρ_cont hρ_pos heig
  exact cor_14_2_2 D hb hpc Ψ hΨ_c2 hΨ_psh hΨ_bdd A hA hsbg' q hq t₀' C c ht₀' hc ρ
    (hρ_cont.mono hsub_t₀) (fun t ht => hρ_pos t (hsub_t₀ ht)) hΨ_upper hΨ_hess
    C₀ α ⟨hα₀, hα₁⟩ (fun t ht => hρ_pow t (hsub_t₀ ht))

/-- [cor:bergman-criterion] **Corollary 15.1** (degree-dependent Bergman criterion). Let
`D ⋐ ℂⁿ` be pseudoconvex and assume `(15.2)` `|∂ log K_D(z)(v)|² ≤ A β_D(z; v)²` for all `z ∈ D`,
`v ∈ ℂⁿ`. Fix `0 ≤ q < n` (paper degree `q + 1`) and a positive continuous function `ρ` on
`(0, t₀)` such that on `{z ∈ D : δ_D(z) < t₀}` the sum of the `q + 1` smallest eigenvalues of the
Bergman metric matrix (equivalently, every orthonormal `(q + 1)`-frame trace) is bounded below by
`c ρ(δ_D(z))⁻²` (`(15.3)`). Then:
1. For every `a > 0`, `0 < t₁ < min t₀ 1`, and `q ≤ q' < n`, there exists `C_a > 0` such that the
 collar weighted `L²` estimate `(14.5)` holds on `{z ∈ D : δ_D(z) < t₁}` (with explicit
 `IntegrableOn` witness) for all `u ∈ 𝒱_{q'+1}(D)`.
2. If moreover `ρ(t) ≤ C₀ t^α` on `(0, t₀)` with `C₀ > 0` and `0 < α < 1`, then for every
 `b > 1/2` and `q ≤ q' < n` there exists `C_b > 0` such that `ZeroExtensionEstimate D q' α b C_b`
 (`(14.6)`) holds. -/
theorem cor_15_1 {n : ℕ} (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D)
    (A : ℝ) (hA : 0 < A)
    (hsbg : ∀ z ∈ D, ∀ v : Cn n,
      ‖dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v‖ ^ 2 ≤
        A * bergmanMetricSq D z v)
    (q : ℕ) (hq : q < n)
    (t₀ c : ℝ) (ht₀ : 0 < t₀) (hc : 0 < c)
    (ρ : ℝ → ℝ) (hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀))
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (heig : ∀ z ∈ D, bdist D z < t₀ → ∀ e : Fin (q + 1) → Cn n, Orthonormal ℂ e →
      c * (ρ (bdist D z)) ^ (-2 : ℝ) ≤ ∑ j : Fin (q + 1), bergmanMetricSq D z (e j)) :
    (∀ (a t₁ : ℝ), 0 < a → 0 < t₁ → t₁ < min t₀ 1 →
      ∀ (q' : ℕ), q ≤ q' → q' < n →
        ∃ C_a : ℝ, 0 < C_a ∧ ∀ u : L2Form n (q' + 1), InV D u →
          MeasureTheory.IntegrableOn
            (fun x =>
              (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
                ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a)))
            {x : Cn n | x ∈ D ∧ bdist D x < t₁} MeasureTheory.volume ∧
          (∫ x in {x : Cn n | x ∈ D ∧ bdist D x < t₁},
            (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
              ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a))) ≤
            C_a * Qform D u) ∧
    (∀ (C₀ α : ℝ), 0 < C₀ → 0 < α → α < 1 →
      (∀ t ∈ Set.Ioo 0 t₀, ρ t ≤ C₀ * t ^ α) →
      ∀ (b : ℝ), 1 / 2 < b → ∀ (q' : ℕ), q ≤ q' → q' < n →
        ∃ C_b : ℝ, 0 < C_b ∧ ZeroExtensionEstimate D q' α b C_b) := by
  exact ⟨cor_15_1_1 D hb hpc A hA hsbg q hq t₀ c ht₀ hc ρ hρ_cont hρ_pos heig,
    fun C₀ α hC₀ hα₀ hα₁ hρ_pow =>
      cor_15_1_2 D hb hpc A hA hsbg q hq t₀ c ht₀ hc ρ hρ_cont hρ_pos heig
        C₀ α hC₀ hα₀ hα₁ hρ_pow⟩

end CConvexGromov.Paper
