import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.32 (K2.11(iv), `lem:K2-coeff-alg`): pointwise algebra of the coefficients

Lemma 18.27.32. Notation:
`c_k = S.coeffC k`, `|c|² = S.cNormSq` (real, coerced), `β_k = S.beta k`, `b_k = S.bcoef k`,
`N_{jk} = S.Ncoef j k`, `N̄_{jk} = star (S.Ncoef j k y)`, `(I−N)_{kj} = S.IsubN k j`,
`(I−N̄)_{kj} = S.IsubNbar k j`, `m_{kj} = S.mcoef k j`, `ϱ = S.rho`; all evaluated at `y`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg

/-- Node 18.27.32: the pointwise identities between `c, β, b, N, N̄, I − N, I − N̄, m, ϱ`. -/
theorem lem_18_27_32 {n : ℕ} (S : ShearData n) :
    -- (a)
    ((∀ y : Cn n, ∑ k, S.coeffC k y * S.bcoef k y = 1) ∧
      (∀ y : Cn n, ∑ k, star (S.coeffC k y) * S.beta k y = 1) ∧
      (∀ y : Cn n, ∑ k, S.coeffC k y * star (S.coeffC k y) = (S.cNormSq y : ℂ)) ∧
      (∀ y : Cn n, S.rho y * (S.cNormSq y : ℂ) = 1) ∧
      (∀ (k : Fin n) (y : Cn n), (S.cNormSq y : ℂ) * S.beta k y = S.coeffC k y) ∧
      (∀ (k : Fin n) (y : Cn n), star (S.bcoef k y) = S.beta k y)) ∧
    -- (b)
    ((∀ (j k : Fin n) (y : Cn n), S.Ncoef j k y = S.beta j y * star (S.coeffC k y)) ∧
      (∀ (j k : Fin n) (y : Cn n), S.Ncoef j k y = S.coeffC j y * S.bcoef k y) ∧
      (∀ (j k : Fin n) (y : Cn n), star (S.Ncoef j k y) = S.bcoef j y * S.coeffC k y) ∧
      (∀ (j k : Fin n) (y : Cn n), star (S.Ncoef j k y) = star (S.coeffC j y) * S.beta k y) ∧
      (∀ (j k : Fin n) (y : Cn n), star (S.Ncoef j k y) = S.Ncoef k j y) ∧
      (∀ (j k : Fin n) (y : Cn n), star (S.Ncoef k j y) = S.Ncoef j k y) ∧
      (∀ (k j : Fin n) (y : Cn n), star (S.IsubN k j y) = S.IsubN j k y) ∧
      (∀ (k j : Fin n) (y : Cn n), S.IsubNbar k j y = S.IsubN j k y) ∧
      (∀ (k j : Fin n) (y : Cn n), S.mcoef k j y = -S.IsubNbar k j y)) ∧
    -- (c)
    ((∀ (j k : Fin n) (y : Cn n),
        ∑ l, star (S.Ncoef j l y) * star (S.Ncoef l k y) = star (S.Ncoef j k y)) ∧
      (∀ (j k : Fin n) (y : Cn n), ∑ l, S.IsubNbar j l y * star (S.Ncoef l k y) = 0) ∧
      (∀ (j : Fin n) (y : Cn n), ∑ k, S.coeffC k y * S.IsubNbar k j y = 0) ∧
      (∀ (k : Fin n) (y : Cn n) (x : Fin n → ℂ),
        ∑ l, star (S.Ncoef k l y) * x l = S.bcoef k y * ∑ l, S.coeffC l y * x l) ∧
      (∀ (k : Fin n) (y : Cn n) (x : Fin n → ℂ),
        ∑ l, star (S.Ncoef k l y) * x l = star (S.coeffC k y) * ∑ l, S.beta l y * x l)) := by
  -- (b4) is used in (c5); (c1) is used in (c2).
  have hb4 : ∀ (j k : Fin n) (y : Cn n),
      star (S.Ncoef j k y) = star (S.coeffC j y) * S.beta k y := fun j k y => by
    rw [S.star_Ncoef, S.Ncoef_eq_beta_mul, mul_comm]
  have hc1 : ∀ (j k : Fin n) (y : Cn n),
      ∑ l, star (S.Ncoef j l y) * star (S.Ncoef l k y) = star (S.Ncoef j k y) := fun j k y => by
    simp only [S.star_Ncoef]
    rw [← S.sum_Ncoef_mul_Ncoef y k j]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  refine ⟨⟨fun y => S.sum_coeffC_mul_bcoef y, fun y => S.sum_star_coeffC_mul_beta y,
      fun y => S.sum_coeffC_mul_star y, fun y => ?_, fun k y => ?_, fun k y => ?_⟩,
    ⟨fun j k y => S.Ncoef_eq_beta_mul y j k, fun j k y => S.Ncoef_eq_mul_bcoef y j k,
      fun j k y => ?_, hb4, fun j k y => S.star_Ncoef y j k, fun j k y => S.star_Ncoef y k j,
      fun k j y => ?_, fun k j y => ?_, fun k j y => ?_⟩,
    ⟨hc1, fun j k y => ?_, fun j y => ?_, fun k y x => S.sum_star_Ncoef_mul y k x,
      fun k y x => ?_⟩⟩
  · -- `ϱ |c|² = 1`
    rw [ShearData.rho]
    exact inv_mul_cancel₀ (S.cNormSq_ne_zero y)
  · rw [mul_comm]
    exact S.beta_mul_cNormSq y k
  · rw [S.bcoef_eq_star_beta, star_star]
  · rw [S.star_Ncoef, S.Ncoef_eq_mul_bcoef, mul_comm]
  · -- `I − N` is Hermitian
    rw [ShearData.IsubN, ShearData.IsubN, star_sub, S.star_Ncoef]
    congr 1
    by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [ShearData.IsubNbar, ShearData.IsubN, S.star_Ncoef]
    congr 1
    by_cases h : k = j
    · subst h; simp
    · simp [h, Ne.symm h]
  · rw [ShearData.mcoef, ShearData.IsubNbar]
    ring
  · simp only [ShearData.IsubNbar, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, hc1, sub_self]
  · simp only [ShearData.IsubNbar, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, S.sum_coeffC_mul_star_Ncoef, sub_self]
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun l _ => by rw [hb4]; ring

end CConvexGromov.Paper
