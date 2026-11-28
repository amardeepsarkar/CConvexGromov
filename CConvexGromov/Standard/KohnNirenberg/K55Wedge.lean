import CConvexGromov.Standard.KohnNirenberg.K55Et
import CConvexGromov.Paper.S18.Lem_18_27_53

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.55, helper part (ii): the term `P⌟(b ∧ γ(Θ))`

By 53(c), `γ_k = Σ_{i,l} G_{k,il} Θ_{il}` with
`G_{k,il} := τ₀(conj c_k, β_l, c_i) + Σ_j τ₀(m_{kj}, N̄_{jl}, c_i) + [l = k] τ₀(1, c_i, 1)`, so
`(P⌟(b∧γ))_k = Σ_j P^S_j (b_j • γ_k − b_k • γ_j) = Σ_{i,l} T^W_{k,il} Θ_{il}` with
`T^W_{k,il} := Σ_j (P^S_j ∘ b_j • ∘ G_{k,il} − P^S_j ∘ b_k • ∘ G_{j,il})`; each term is admissible by
45(c) and 45(a) (derivative outside).
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov CConvexGromov.Paper MeasureTheory
open scoped ENNReal SchwartzMap

variable {n : ℕ}

/-- `G_{k,il}` of 53(c). -/
noncomputable def k55G (S : ShearData n) (s δ : ℝ) (k i l : Fin n) :
    𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ) :=
  k2Tau0 S.e s δ (fun x => star (S.coeffC k x)) (S.beta l) (S.coeffC i) +
    ∑ j, k2Tau0 S.e s δ (S.mcoef k j) (fun x => star (S.Ncoef j l x)) (S.coeffC i) +
    (if l = k then k2Tau0 S.e s δ (fun _ => 1) (S.coeffC i) (fun _ => 1) else 0)

/-- 53(c): `γ_k = Σ_{i,l} G_{k,il} Θ_{il}`. -/
theorem k55G_gamma (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (hΘ : ∀ j k, Θ k j = -Θ j k) (k : Fin n) :
    k2GammaS S s δ Θ k = ∑ i, ∑ l, k55G S s δ k i l (Θ i l) := by
  rw [((lem_18_27_53 S 0 hs0 hs1 hδ Θ hΘ).2.2.1).2 k]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
  simp only [k55G, add_apply, sum_apply]
  split_ifs <;> simp

/-- `X ∘ (b •) ∘ G_{k,il}` is admissible for every tangent `X` and coefficient `b`. -/
theorem k55G_admL (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (k i l : Fin n) :
    k55AdmL S s (fun δ => k55G S s δ k i l) := by
  have h1 : IsTanCoeff S.e (fun _ => (1 : ℂ)) := IsTanCoeff.const S.e 1
  have hci : IsTanCoeff S.e (S.coeffC i) := (S.isTanCoeffInv_coeffC i).isTanCoeff
  unfold k55G
  refine k55AdmL_add (k55AdmL_add ?_ (k55AdmL_sum _ fun j _ => ?_)) ?_
  · exact k55AdmL_tau0 S hs0 hs1 (S.isTanCoeffInv_star_coeffC k).isTanCoeff
      (S.isTanCoeffInv_beta l).isTanCoeff hci
  · exact k55AdmL_tau0 S hs0 hs1 (k2d_isTanCoeffInv_mcoef S k j).isTanCoeff
      (S.isTanCoeffInv_star_Ncoef j l).isTanCoeff hci
  · by_cases h : l = k
    · simp only [h, ↓reduceIte]
      exact k55AdmL_tau0 S hs0 hs1 h1 hci h1
    · simp only [h, ↓reduceIte]
      exact k55AdmL_zero S s

/-- `T^W_{k,il} := Σ_j (P^S_j ∘ b_j • ∘ G_{k,il} − P^S_j ∘ b_k • ∘ G_{j,il})`. -/
noncomputable def k55TW (S : ShearData n) (s δ : ℝ) (k i l : Fin n) :
    𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ) :=
  ∑ j, (tanDbarS S.e j ∘L SchwartzMap.smulLeftCLM ℂ (S.bcoef j) ∘L k55G S s δ k i l -
    tanDbarS S.e j ∘L SchwartzMap.smulLeftCLM ℂ (S.bcoef k) ∘L k55G S s δ j i l)

theorem k55_sum3_comm' {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ j, ∑ i, ∑ l, f j i l = ∑ i, ∑ l, ∑ j, f j i l := by
  calc ∑ j, ∑ i, ∑ l, f j i l = ∑ i, ∑ j, ∑ l, f j i l := Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ j, f j i l := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- `(P⌟(b∧γ(Θ)))_k = Σ_{i,l} T^W_{k,il} Θ_{il}` (antisymmetric `Θ`). -/
theorem k55TW_expand (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (hΘ : ∀ j k, Θ k j = -Θ j k) (k : Fin n) :
    k2PContrS S.e (k2WedgeS S.bcoef (k2GammaS S s δ Θ)) k =
      ∑ i, ∑ l, k55TW S s δ k i l (Θ i l) := by
  simp only [k2d_PContrS_apply, k2d_wedgeS_apply, k55G_gamma S hs0 hs1 hδ Θ hΘ, k55TW, sum_apply,
    sub_apply, ContinuousLinearMap.comp_apply, map_sum, map_sub, Finset.sum_sub_distrib]
  rw [k55_sum3_comm' (fun j i l => (tanDbarS S.e j) ((SchwartzMap.smulLeftCLM ℂ (S.bcoef j))
      ((k55G S s δ k i l) (Θ i l)))),
    k55_sum3_comm' (fun j i l => (tanDbarS S.e j) ((SchwartzMap.smulLeftCLM ℂ (S.bcoef k))
      ((k55G S s δ j i l) (Θ i l))))]

/-- Each `T^W_{k,il}` is admissible. -/
theorem k55TW_adm (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (k i l : Fin n) :
    k55Adm S s (fun δ => k55TW S s δ k i l) := by
  unfold k55TW
  exact k55Adm_sum _ fun j _ => k55Adm_sub
    (k55G_admL S hs0 hs1 k i l (.P j) trivial _ (S.isTanCoeffInv_bcoef j).isTanCoeff)
    (k55G_admL S hs0 hs1 j i l (.P j) trivial _ (S.isTanCoeffInv_bcoef k).isTanCoeff)

end CConvexGromov.Standard.KohnNirenberg
