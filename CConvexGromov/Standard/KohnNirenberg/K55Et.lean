import CConvexGromov.Standard.KohnNirenberg.K55Adm

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.55, helper part (i): the term `E^t_cl(P⌟Θ)`

`(E^t_cl(P⌟Θ))_k = Σ_{i,l} H_{k,l}(P^S_i Θ_{il})` with
`H_{k,l} := τ₀(conj c_k, β_l, 1) + Σ_j τ₀(m_{kj}, N̄_{jl}, 1)`.
Each `H_{k,l} ∘ P^S_i` is admissible by 45(b) (derivative inside).
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov CConvexGromov.Paper MeasureTheory
open scoped ENNReal SchwartzMap

variable {n : ℕ}

/-- `T^E_{k,il} := τ₀(conj c_k, β_l, 1) ∘ P^S_i + Σ_j τ₀(m_{kj}, N̄_{jl}, 1) ∘ P^S_i`. -/
noncomputable def k55TE (S : ShearData n) (s δ : ℝ) (k i l : Fin n) :
    𝓢(Cn n, ℂ) →L[ℂ] 𝓢(Cn n, ℂ) :=
  k2Tau0 S.e s δ (fun x => star (S.coeffC k x)) (S.beta l) (fun _ => 1) ∘L tanDbarS S.e i +
    ∑ j, k2Tau0 S.e s δ (S.mcoef k j) (fun x => star (S.Ncoef j l x)) (fun _ => 1) ∘L
      tanDbarS S.e i

theorem k55_sum3_comm {M : Type*} [AddCommMonoid M] (f : Fin n → Fin n → Fin n → M) :
    ∑ j, ∑ l, ∑ i, f j l i = ∑ i, ∑ l, ∑ j, f j l i := by
  calc ∑ j, ∑ l, ∑ i, f j l i = ∑ j, ∑ i, ∑ l, f j l i :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i, ∑ j, ∑ l, f j l i := Finset.sum_comm
    _ = ∑ i, ∑ l, ∑ j, f j l i := Finset.sum_congr rfl fun i _ => Finset.sum_comm

/-- `(E^t_cl(P⌟Θ))_k = Σ_{i,l} T^E_{k,il} Θ_{il}` (any `Θ`). -/
theorem k55TE_expand (S : ShearData n) (s δ : ℝ) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) (k : Fin n) :
    k2EtCl S s δ (k2PContrS S.e Θ) k = ∑ i, ∑ l, k55TE S s δ k i l (Θ i l) := by
  simp only [k2d_EtCl_apply, k2d_PContrS_apply, k55TE, add_apply, sum_apply,
    ContinuousLinearMap.comp_apply, map_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun l i => (k2Tau0 S.e s δ (fun x => star (S.coeffC k x)) (S.beta l)
    fun _ => 1) ((tanDbarS S.e i) (Θ i l))), k55_sum3_comm]

/-- Each `T^E_{k,il}` is admissible. -/
theorem k55TE_adm (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) (k i l : Fin n) :
    k55Adm S s (fun δ => k55TE S s δ k i l) := by
  have h1 : IsTanCoeff S.e (fun _ => (1 : ℂ)) := IsTanCoeff.const S.e 1
  refine k55Adm_add ?_ (k55Adm_sum _ fun j _ => ?_)
  · exact k55Adm_tau0_comp S hs0 hs1 (S.isTanCoeffInv_star_coeffC k).isTanCoeff
      (S.isTanCoeffInv_beta l).isTanCoeff h1 (.P i) trivial
  · exact k55Adm_tau0_comp S hs0 hs1 (k2d_isTanCoeffInv_mcoef S k j).isTanCoeff
      (S.isTanCoeffInv_star_Ncoef j l).isTanCoeff h1 (.P i) trivial

end CConvexGromov.Standard.KohnNirenberg
