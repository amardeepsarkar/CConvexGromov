import CConvexGromov.Foundations.CConvex
import CConvexGromov.Paper.S18.Lem_18_13
import CConvexGromov.Paper.S18.Thm_18_14
import CConvexGromov.Paper.S18.Lem_18_19_3

namespace CConvexGromov.Paper

open CConvexGromov

private lemma cn_sum_apply {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Cn n) (k : Fin n) :
    (∑ j ∈ s, f j) k = ∑ j ∈ s, (f j) k :=
  map_sum (EuclideanSpace.proj (𝕜 := ℂ) k) f s

private lemma exists_succAbove_of_ne {m : ℕ} (i₂ j : Fin (m + 2)) (hj : j ≠ i₂) :
    ∃ k : Fin (m + 1), i₂.succAbove k = j := by
  by_cases hlt : j.1 < i₂.1
  · refine ⟨⟨j.1, by omega⟩, ?_⟩
    apply Fin.ext
    simp [Fin.succAbove, Fin.lt_def, hlt]
  · have hgt : i₂.1 < j.1 := by
      have hne : j.1 ≠ i₂.1 := fun h => hj (Fin.ext h)
      omega
    have hnot : ¬ j.1 - 1 < i₂.1 := by omega
    refine ⟨⟨j.1 - 1, by omega⟩, ?_⟩
    apply Fin.ext
    simp only [Fin.succAbove, Fin.lt_def, Fin.val_castSucc, hnot, ↓reduceIte, Fin.val_succ]
    omega

private noncomputable def dropProj {m : ℕ} (i₂ : Fin (m + 2)) (v₀ : Cn (m + 2)) :
    Cn (m + 2) →L[ℂ] Cn (m + 1) :=
  ∑ j : Fin (m + 1),
    ((EuclideanSpace.proj (𝕜 := ℂ) (i₂.succAbove j)) -
      (v₀ (i₂.succAbove j) / v₀ i₂) • (EuclideanSpace.proj (𝕜 := ℂ) i₂)).smulRight
      (EuclideanSpace.single j (1 : ℂ))

private lemma dropProj_apply {m : ℕ} (i₂ : Fin (m + 2)) (v₀ z : Cn (m + 2)) (k : Fin (m + 1)) :
    (dropProj i₂ v₀ z) k =
      z (i₂.succAbove k) - (v₀ (i₂.succAbove k) / v₀ i₂) * z i₂ := by
  rw [dropProj, sum_apply, cn_sum_apply]
  have hterm : ∀ j : Fin (m + 1),
      ((((EuclideanSpace.proj (𝕜 := ℂ) (i₂.succAbove j)) -
        (v₀ (i₂.succAbove j) / v₀ i₂) • (EuclideanSpace.proj (𝕜 := ℂ) i₂)).smulRight
        (EuclideanSpace.single j (1 : ℂ))) z) k =
        if j = k then z (i₂.succAbove j) - (v₀ (i₂.succAbove j) / v₀ i₂) * z i₂ else 0 := by
    intro j
    rw [ContinuousLinearMap.smulRight_apply, PiLp.smul_apply, PiLp.single_apply]
    by_cases hjk : j = k
    · subst hjk
      simp [smul_eq_mul]
    · have hkj : k ≠ j := Ne.symm hjk
      simp [hjk, hkj]
  simp_rw [hterm]
  simp

private lemma dropProj_ker_span {m : ℕ} {i₂ : Fin (m + 2)} {v₀ : Cn (m + 2)}
    (hv₀i : v₀ i₂ ≠ 0) (z : Cn (m + 2)) (hz : dropProj i₂ v₀ z = 0) :
    ∃ ζ : ℂ, z = ζ • v₀ := by
  refine ⟨z i₂ / v₀ i₂, ?_⟩
  apply PiLp.ext
  intro j
  by_cases hj : j = i₂
  · subst hj
    rw [PiLp.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hv₀i]
  · obtain ⟨k, rfl⟩ := exists_succAbove_of_ne i₂ j hj
    have hk : (dropProj i₂ v₀ z) k = 0 := by rw [hz]; rfl
    rw [dropProj_apply, sub_eq_zero] at hk
    rw [PiLp.smul_apply, smul_eq_mul, hk]
    ring

private lemma dropProj_surj {m : ℕ} (i₂ : Fin (m + 2)) (v₀ : Cn (m + 2)) :
    Function.Surjective (dropProj i₂ v₀) := by
  intro y
  let z : Cn (m + 2) :=
    ∑ j : Fin (m + 1), (y j) • EuclideanSpace.single (i₂.succAbove j) (1 : ℂ)
  have hzi₂ : z i₂ = 0 := by
    rw [cn_sum_apply]
    apply Finset.sum_eq_zero
    intro j _
    have hne : i₂ ≠ i₂.succAbove j := (Fin.succAbove_ne i₂ j).symm
    simp [hne]
  have hz_sa : ∀ k : Fin (m + 1), z (i₂.succAbove k) = y k := by
    intro k
    rw [cn_sum_apply]
    have hterm : ∀ j : Fin (m + 1),
        ((y j) • EuclideanSpace.single (i₂.succAbove j) (1 : ℂ)) (i₂.succAbove k) =
          if j = k then y j else 0 := by
      intro j
      rw [PiLp.smul_apply, PiLp.single_apply]
      by_cases hjk : j = k
      · subst hjk; simp
      · have hne : i₂.succAbove k ≠ i₂.succAbove j :=
          fun h => hjk (Fin.succAbove_right_injective h.symm)
        simp [hjk, hne]
    simp_rw [hterm]
    simp
  refine ⟨z, ?_⟩
  apply PiLp.ext
  intro k
  rw [dropProj_apply, hz_sa k, hzi₂, mul_zero, sub_zero]

private lemma lem_18_19_4_aux (m : ℕ) :
    ∀ {Ω : Set (Cn (m + 1))} (_ : IsCConvex Ω) {p : Cn (m + 1)} (_ : p ∉ Ω),
      ∃ ℓ : Cn (m + 1) →L[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ z ∈ Ω, ℓ z ≠ ℓ p := by
  induction m with
  | zero =>
    intro Ω _ p hp
    refine ⟨EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1), ?_, ?_⟩
    · intro h
      have h1 : (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 1))
          (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) = 1 := by
        change (EuclideanSpace.single (0 : Fin 1) (1 : ℂ)) 0 = 1
        simp
      rw [h] at h1
      simp at h1
    · intro z hz heq
      have hzp : z = p := PiLp.ext fun i => by fin_cases i; exact heq
      exact hp (hzp ▸ hz)
  | succ m ih =>
    intro Ω hc p hp
    set Ω₀ : Set (Cn (m + 2)) := (fun z => p + z) ⁻¹' Ω
    have h0_nmem : (0 : Cn (m + 2)) ∉ Ω₀ := by simp [Ω₀, hp]
    have hΩ₀_ne : Ω₀.Nonempty := by
      obtain ⟨w, hw⟩ := hc.1.2.nonempty
      exact ⟨w - p, by simp [Ω₀, hw]⟩
    have hc₀ : IsCConvex Ω₀ := by
      have heq : Ω₀ = (fun y : Cn (m + 2) => p + (ContinuousLinearMap.id ℂ _) y) ⁻¹' Ω := by
        simp [Ω₀]
      rw [heq]
      exact (lem_18_13 hc).1 p (fun _ _ h => h) (by rw [← heq]; exact hΩ₀_ne)
    obtain ⟨a, ha⟩ := hΩ₀_ne
    have ha_ne : a ≠ 0 := fun h => h0_nmem (h ▸ ha)
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin (m + 2), a i₀ ≠ 0 := by
      by_contra! hall; exact ha_ne (PiLp.ext fun i => hall i)
    obtain ⟨i₁, hi₁⟩ : ∃ i₁ : Fin (m + 2), i₁ ≠ i₀ :=
      Fintype.exists_ne_of_one_lt_card (by simp) i₀
    let b : Cn (m + 2) := EuclideanSpace.single i₁ (1 : ℂ)
    let ι : Cn 2 →L[ℂ] Cn (m + 2) :=
      (EuclideanSpace.proj (𝕜 := ℂ) (0 : Fin 2)).smulRight a +
        (EuclideanSpace.proj (𝕜 := ℂ) (1 : Fin 2)).smulRight b
    have hι_apply : ∀ w : Cn 2, ι w = w 0 • a + w 1 • b := by
      intro w
      simp [ι]
    have hι_inj : Function.Injective ι := by
      intro w₁ w₂ heq
      have h : ι (w₁ - w₂) = 0 := by rw [map_sub, sub_eq_zero.mpr heq]
      let d := w₁ - w₂
      have hd_eq : d 0 • a + d 1 • b = 0 := by simpa [d, hι_apply] using h
      have hbi₀ : b i₀ = 0 := by
        change (EuclideanSpace.single i₁ (1 : ℂ)) i₀ = 0
        simp [hi₁.symm]
      have hd0 : d 0 = 0 := by
        have h_i₀ : (d 0 • a + d 1 • b) i₀ = 0 := by rw [hd_eq]; rfl
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hbi₀,
          smul_eq_mul, smul_eq_mul, mul_zero, add_zero] at h_i₀
        exact (mul_eq_zero.mp h_i₀).resolve_right hi₀
      have hbi₁ : b i₁ = 1 := by
        change (EuclideanSpace.single i₁ (1 : ℂ)) i₁ = 1
        simp
      have hd1 : d 1 = 0 := by
        have h_i₁ : (d 0 • a + d 1 • b) i₁ = 0 := by rw [hd_eq]; rfl
        rw [PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply, hd0, hbi₁,
          smul_eq_mul, smul_eq_mul, zero_mul, zero_add, mul_one] at h_i₁
        exact h_i₁
      have hd_zero : d = 0 := PiLp.ext fun j => by fin_cases j <;> assumption
      exact sub_eq_zero.mp hd_zero
    have hpre_ne : ((fun y : Cn 2 => (0 : Cn (m + 2)) + ι y) ⁻¹' Ω₀).Nonempty := by
      refine ⟨EuclideanSpace.single (0 : Fin 2) (1 : ℂ), ?_⟩
      change (0 : Cn (m + 2)) + ι (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) ∈ Ω₀
      have he₀_0 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 0 = 1 := by
        simp
      have he₀_1 : (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) 1 = 0 := by
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        simp [h10]
      rw [zero_add, hι_apply, he₀_0, he₀_1, one_smul, zero_smul, add_zero]
      exact ha
    set D₂ := (fun y : Cn 2 => (0 : Cn (m + 2)) + ι y) ⁻¹' Ω₀
    have hD₂_cc : IsCConvex D₂ := (lem_18_13 hc₀).1 0 hι_inj hpre_ne
    have h0_D₂ : (0 : Cn 2) ∉ D₂ := by
      simp only [D₂, Set.mem_preimage, zero_add, map_zero]
      exact h0_nmem
    obtain ⟨u, hu_ne, hu_line⟩ := lem_18_19_3 hD₂_cc h0_D₂
    set v₀ := ι u
    have hv₀_ne : v₀ ≠ 0 := fun h => hu_ne (hι_inj (by rw [map_zero]; exact h))
    have hv₀_line : ∀ ζ : ℂ, ζ • v₀ ∉ Ω₀ := by
      intro ζ habs
      apply hu_line ζ
      show (0 : Cn (m + 2)) + ι (ζ • u) ∈ Ω₀
      rw [zero_add, map_smul]
      exact habs
    obtain ⟨i₂, hi₂⟩ : ∃ i₂ : Fin (m + 2), v₀ i₂ ≠ 0 := by
      by_contra! hall; exact hv₀_ne (PiLp.ext fun i => hall i)
    let P : Cn (m + 2) →L[ℂ] Cn (m + 1) := dropProj i₂ v₀
    have hP_surj : Function.Surjective P := dropProj_surj i₂ v₀
    have hD'_cc_raw : IsCConvex ((fun z => P z + (0 : Cn (m + 1))) '' Ω₀) :=
      (thm_18_14 hc₀).2 hP_surj 0
    have hD'_eq : (fun z => P z + (0 : Cn (m + 1))) '' Ω₀ = P '' Ω₀ := by
      ext x; simp
    rw [hD'_eq] at hD'_cc_raw
    have h0_D' : (0 : Cn (m + 1)) ∉ P '' Ω₀ := by
      rintro ⟨z, hz, hPz⟩
      obtain ⟨ζ, hζ⟩ := dropProj_ker_span hi₂ z hPz
      exact hv₀_line ζ (hζ ▸ hz)
    obtain ⟨ℓ', hℓ'_ne, hℓ'_sep⟩ := ih hD'_cc_raw h0_D'
    let ℓ₀ : Cn (m + 2) →L[ℂ] ℂ := ℓ'.comp P
    have hℓ₀_ne : ℓ₀ ≠ 0 := by
      intro h
      apply hℓ'_ne
      ext x
      obtain ⟨y, rfl⟩ := hP_surj x
      exact congr_fun (congr_arg DFunLike.coe h) y
    have hℓ₀_sep : ∀ z ∈ Ω₀, ℓ₀ z ≠ 0 := by
      intro z hz habs
      exact hℓ'_sep (P z) ⟨z, hz, rfl⟩ (by simpa [ℓ₀] using habs)
    refine ⟨ℓ₀, hℓ₀_ne, fun z hz habs => ?_⟩
    have hzp : z - p ∈ Ω₀ := by simp [Ω₀, hz]
    apply hℓ₀_sep (z - p) hzp
    rw [map_sub, sub_eq_zero]
    exact habs

/-- `[lem:R-linearly-convex]` Linear convexity of `ℂ`-convex domains: for `n ≥ 1`, every point
`p ∉ Ω` outside a `ℂ`-convex domain `Ω ⊂ ℂⁿ` lies on a complex affine hyperplane `{z : ℓ z = ℓ p}`
disjoint from `Ω`. -/
lemma lem_18_19_4 {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    {p : Cn n} (hp : p ∉ Ω) :
    ∃ ℓ : Cn n →L[ℂ] ℂ, ℓ ≠ 0 ∧ ∀ z ∈ Ω, ℓ z ≠ ℓ p := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact lem_18_19_4_aux m hc hp

end CConvexGromov.Paper
