import CConvexGromov.Standard.Mkh.PartAClifford

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.Mkh

/-- `[lem:R-clifford]` Clifford relations between the wedge `e_k = extMul k` and the contraction
`ι_j = formCoeffExt · j` on pointwise forms: (i) `⟨e_k α, β⟩ = ⟨α, ι_k β⟩`;
(ii) `ι_j e_k η + e_k ι_j η = δ_{jk} η`; (iii) `⟨e_j A, e_k B⟩ = δ_{jk} ⟨A, B⟩ - ⟨ι_k A, ι_j B⟩`. -/
theorem lem_18_23_4 {n m : ℕ} :
    (∀ (k : Fin n) (α : MultiIdx n m → ℂ) (β : MultiIdx n (m + 1) → ℂ),
      ∑ J, extMul k α J * star (β J) = ∑ K, α K * star (formCoeffExt β k K)) ∧
    (∀ (j k : Fin n) (η : MultiIdx n (m + 1) → ℂ) (I : MultiIdx n (m + 1)),
      formCoeffExt (extMul k η) j I + extMul k (formCoeffExt η j) I = if j = k then η I else 0) ∧
    (∀ (j k : Fin n) (A B : MultiIdx n (m + 1) → ℂ),
      ∑ J, extMul j A J * star (extMul k B J) =
        (if j = k then ∑ I, A I * star (B I) else 0) -
          ∑ K, formCoeffExt A k K * star (formCoeffExt B j K)) := by
  exact ⟨sum_extMul_mul_star, formCoeffExt_extMul_add, sum_extMul_mul_star_extMul⟩

end CConvexGromov.Paper
