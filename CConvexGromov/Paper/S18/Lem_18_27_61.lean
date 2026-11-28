import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_33
import CConvexGromov.Paper.S18.Lem_18_27_34
import CConvexGromov.Paper.S18.Lem_18_27_37
import CConvexGromov.Paper.S18.Lem_18_27_46
import CConvexGromov.Paper.S18.Lem_18_27_49
import CConvexGromov.Paper.S18.Lem_18_27_53
import CConvexGromov.Paper.S18.Lem_18_27_57

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.61 (K2.16, `lem:K2-key1`): key identity in degree 1

Kohn–Nirenberg boundary regularity step. Notation: `Ω = k2Omega S D`, `B̃ = k2BallY S p r`, `T̃ = k2Ttilde S s δ`,
`T̃^t_cl = k2TtCl S s δ`, `δ̃_S = deltaTildeYS S`, `Θ'(Θ) = k2ThetaPrimeS S s δ Θ`,
`cutΩ = k2CutOmegaForm S D`, `(Ďθ)∧z = k2DbarYWedge S θ z`. Antisymmetric Schwartz 2-forms:
`Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)` with `∀ j k, Θ k j = -Θ j k`. The operators `R₂`, `R₃` are any
operators satisfying the pairing identities 55(i), 56(i) for this `δ` (hypotheses `hR₂`, `hR₃`).

Proof: steps (1)–(6), citing 30(b,c), 33(b,c,d), 34(a,b,c,e),
37, 46(b), 49, 53(a,d), 57(d), X4(iii) (`k2d_pair2_wedgeL2`). Helpers `k61_*`: additivity of `pair2`
in the form against Schwartz 2-forms, and of `pair1` in the test vector.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap

/-- `pair2` is additive in the form, against a Schwartz 2-form. -/
theorem k61_pair2_add {n : ℕ} (ζ ζ' : L2Form n 2) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) :
    pair2 (ζ + ζ') (fun j k => ⇑(Θ j k)) =
      pair2 ζ (fun j k => ⇑(Θ j k)) + pair2 ζ' (fun j k => ⇑(Θ j k)) := by
  simp only [pair2]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [k2Coeff2_add, ← integral_add (k2b_integrable_l2Fn_mul_schwartz _ _)
      (k2b_integrable_l2Fn_mul_schwartz _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (k2Coeff2 ζ j k) (k2Coeff2 ζ' j k)] with x hx
    rw [hx, Pi.add_apply, add_mul]
  · simp

/-- `pair2` is subtractive in the form, against a Schwartz 2-form. -/
theorem k61_pair2_sub {n : ℕ} (ζ ζ' : L2Form n 2) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)) :
    pair2 (ζ - ζ') (fun j k => ⇑(Θ j k)) =
      pair2 ζ (fun j k => ⇑(Θ j k)) - pair2 ζ' (fun j k => ⇑(Θ j k)) := by
  simp only [pair2]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [k2Coeff2_sub, ← integral_sub (k2b_integrable_l2Fn_mul_schwartz _ _)
      (k2b_integrable_l2Fn_mul_schwartz _ _)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (k2Coeff2 ζ j k) (k2Coeff2 ζ' j k)] with x hx
    rw [hx, Pi.sub_apply, sub_mul]
  · simp

/-- `pair1` is subtractive in the test vector, when both pairings are integrable. -/
theorem k61_pair1_sub {n : ℕ} (z : L2Form n 1) (Ψ Ψ' : Fin n → Cn n → ℂ)
    (h : ∀ k, Integrable (fun x : Cn n => ((z.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * Ψ k x) volume)
    (h' : ∀ k, Integrable (fun x : Cn n => ((z.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * Ψ' k x) volume) :
    pair1 z (fun k x => Ψ k x - Ψ' k x) = pair1 z Ψ - pair1 z Ψ' := by
  simp only [pair1]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_sub (h k) (h' k)]
  simp only [mul_sub]


/-- Node 18.27.61. Let `δ > 0`, `R₂`, `R₃` satisfy 55(i), 56(i), `θ` smooth with compact support,
`tsupport θ ⊆ B̃`, `K ⊆ B̃` compact, `z` vanishing off `K` and off `Ω`, `ζ` vanishing off `K`,
`IsDbar D (pullForm z) (pullForm ζ)`. Put `v := θ T̃ z` and
`ζ^v := cutΩ (θ R₃ ζ − θ R₂ z + (Ďθ) ∧ T̃ z)`. Then `v` vanishes off `Ω` and
`IsDbar D (pullForm v) (pullForm ζ^v)`. -/
theorem lem_18_27_61 {n : ℕ} (S : ShearData n) (D : Set (Cn n)) (hpc : IsPseudoconvex D)
    (p : Cn n) (r : ℝ) (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (R₂ : L2Form n 1 →L[ℂ] L2Form n 2) (R₃ : L2Form n 2 →L[ℂ] L2Form n 2)
    (hR₂ : ∀ (z : L2Form n 1) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)), (∀ j k, Θ k j = -Θ j k) →
      pair1 z (fun k => ⇑(k2TtCl S s δ (deltaTildeYS S Θ) k)) =
        pair1 z (fun k => ⇑(deltaTildeYS S (k2ThetaPrimeS S s δ Θ) k)) +
          pair2 (R₂ z) (fun j k => ⇑(Θ j k)))
    (hR₃ : ∀ (ζ : L2Form n 2) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)), (∀ j k, Θ k j = -Θ j k) →
      pair2 ζ (fun j k => ⇑(k2ThetaPrimeS S s δ Θ j k)) = pair2 (R₃ ζ) (fun j k => ⇑(Θ j k)))
    (θ : Cn n → ℂ) (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ)
    (hθB : tsupport θ ⊆ k2BallY S p r) (K : Set (Cn n)) (hK : IsCompact K)
    (hKB : K ⊆ k2BallY S p r) :
    ∀ (z : L2Form n 1) (ζ : L2Form n 2),
      SupportedIn K z → SupportedIn (k2Omega S D) z → SupportedIn K ζ →
      IsDbar D (S.pullForm z) (S.pullForm ζ) →
      SupportedIn (k2Omega S D) (mulForm θ (k2Ttilde S s δ z)) ∧
        IsDbar D (S.pullForm (mulForm θ (k2Ttilde S s δ z)))
          (S.pullForm (k2CutOmegaForm S D
            (mulForm θ (R₃ ζ) - mulForm θ (R₂ z) + k2DbarYWedge S θ (k2Ttilde S s δ z)))) := by
  intro z ζ hzK hzΩ hζK hzζ
  subst hG
  -- the cited clauses
  obtain ⟨-, ⟨-, h30b⟩, h30c, -⟩ := lem_18_27_30 G.toShearData
  obtain ⟨-, ⟨-, -, -, -, h33dt⟩, h33c, ⟨-, -, -, -, -, h33d⟩⟩ := lem_18_27_33 G.toShearData
  obtain ⟨⟨-, h34a, -⟩, h34b, h34c, -, h34e⟩ := lem_18_27_34 G.toShearData p r
  have hΩm := (h34a D hpc).2
  obtain ⟨-, -, -, -, -, c6, -, -, -, -, c11⟩ := h30c D hΩm
  obtain ⟨-, he2, -, he4⟩ := h34e D G rfl hr
  have hb := h34b D G rfl hr
  obtain ⟨-, h46b, -⟩ := lem_18_27_46 G.toShearData hs0 hs1 hδ
  obtain ⟨-, h49H, -⟩ := lem_18_27_49 G.toShearData p hs0 hs1
  -- `θ` is bounded, continuous, and vanishes off `B̃`
  have hθcont : Continuous θ := hθ.continuous
  obtain ⟨Cθ, hCθ⟩ := hθcont.bounded_above_of_compact_support hθc
  have hθout : ∀ y ∉ k2BallY G.toShearData p r, θ y = 0 := fun y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy (hθB h))
  obtain ⟨-, -, -, -, hθ1, hθ2, -⟩ := h30b θ Cθ hθcont.aestronglyMeasurable hCθ
  -- (1) supports
  have hzH := he2 K hKB 1 z hzΩ hzK
  have hTzH := (h49H δ hδ z hzH).1
  refine ⟨he4 θ hθout 1 _ hTzH,
    (lem_18_27_37 G.toShearData D _ _).2 ⟨c6 2 _, fun Θ hΘt hΘa => ?_⟩⟩
  have hΘΩ : ∀ j k, ∀ y ∉ k2Omega G.toShearData D, Θ j k y = 0 := fun j k y hy =>
    image_eq_zero_of_notMem_tsupport (fun h => hy ((hΘt j k).2.2 h))
  rw [c11 _ Θ hΘΩ]
  -- `Θ` as a Schwartz 2-form
  let Θs : Fin n → Fin n → 𝓢(Cn n, ℂ) := fun j k => (hΘt j k).2.1.toSchwartzMap (hΘt j k).1
  have hΘsa : ∀ j k, Θs k j = -Θs j k := fun j k => by
    ext x
    show Θ k j x = -(Θ j k x)
    rw [hΘa j k]
    rfl
  -- (2) `Θ₁ := θΘ`, antisymmetric Schwartz, vanishing outside some `H_η`
  have hΘ₁ : ∀ j k, HasCompactSupport (fun y => θ y * Θ j k y) ∧
      ContDiff ℝ ∞ (fun y => θ y * Θ j k y) :=
    fun j k => ⟨hθc.mul_right, hθ.mul (hΘt j k).1⟩
  let Θ₁ : Fin n → Fin n → 𝓢(Cn n, ℂ) := fun j k => (hΘ₁ j k).1.toSchwartzMap (hΘ₁ j k).2
  have hΘ₁a : ∀ j k, Θ₁ k j = -Θ₁ j k := fun j k => by
    ext x
    show θ x * Θ k j x = -(θ x * Θ j k x)
    rw [hΘa j k, Pi.neg_apply, mul_neg]
  have hK'c : IsCompact (⋃ j, ⋃ k, tsupport fun y => θ y * Θ j k y) :=
    isCompact_iUnion fun j => isCompact_iUnion fun k => (hΘ₁ j k).1
  have hK'H : (⋃ j, ⋃ k, tsupport fun y => θ y * Θ j k y) ⊆ k2H G.toShearData p := by
    intro y hy
    simp only [Set.mem_iUnion] at hy
    obtain ⟨j, k, hy⟩ := hy
    have h1 : y ∈ k2Omega G.toShearData D ∩ k2BallY G.toShearData p r :=
      ⟨(hΘt j k).2.2 (tsupport_mul_subset_right hy), hθB (tsupport_mul_subset_left hy)⟩
    rw [hb] at h1
    exact h1.1
  obtain ⟨η, hη, hK'η⟩ := h34c _ hK'c hK'H
  have hΘ₁η : ∀ j k, ∀ y ∉ k2Heta G.toShearData p η, Θ₁ j k y = 0 := fun j k y hy =>
    image_eq_zero_of_notMem_tsupport (f := fun y => θ y * Θ j k y)
      fun h => hy (hK'η (Set.mem_iUnion.2 ⟨j, Set.mem_iUnion.2 ⟨k, h⟩⟩))
  -- (3) the left side: `θ` moved by 30(b), the wedge term by X4(iii)
  have hdc : ∀ j, Continuous (dbarY G.toShearData j θ) ∧
      ∃ C : ℝ, ∀ x, ‖dbarY G.toShearData j θ x‖ ≤ C := fun j =>
    ⟨(h33c θ hθ hθc j).1.continuous,
      (h33c θ hθ hθc j).1.continuous.bounded_above_of_compact_support (h33c θ hθ hθc j).2.1⟩
  have eW := k2d_pair2_wedgeL2 (fun j => dbarY G.toShearData j θ) hdc
    (k2Ttilde G.toShearData s δ z) Θs hΘsa
  have eX : pair2 (mulForm θ (R₃ ζ) - mulForm θ (R₂ z) +
      k2DbarYWedge G.toShearData θ (k2Ttilde G.toShearData s δ z)) Θ =
      pair2 (R₃ ζ) (fun j k => ⇑(Θ₁ j k)) - pair2 (R₂ z) (fun j k => ⇑(Θ₁ j k)) +
        pair1 (k2Ttilde G.toShearData s δ z)
          (fun k x => ∑ j, dbarY G.toShearData j θ x * Θ j k x) := by
    have h1 := k61_pair2_add (mulForm θ (R₃ ζ) - mulForm θ (R₂ z))
      (k2DbarYWedge G.toShearData θ (k2Ttilde G.toShearData s δ z)) Θs
    rw [k61_pair2_sub] at h1
    refine h1.trans ?_
    have hA : pair2 (mulForm θ (R₃ ζ)) (fun j k => ⇑(Θs j k)) =
        pair2 (R₃ ζ) (fun j k => ⇑(Θ₁ j k)) := hθ2 (R₃ ζ) Θ
    have hB : pair2 (mulForm θ (R₂ z)) (fun j k => ⇑(Θs j k)) =
        pair2 (R₂ z) (fun j k => ⇑(Θ₁ j k)) := hθ2 (R₂ z) Θ
    rw [hA, hB]
    exact congrArg _ eW
  -- (3) the right side: `θ δ̃Θ = δ̃_S Θ₁ − (Ďθ)⌟Θ` (33(b),(d))
  have eV : pair1 (mulForm θ (k2Ttilde G.toShearData s δ z)) (deltaTildeY G.toShearData Θ) =
      pair1 (k2Ttilde G.toShearData s δ z)
        (fun k x => θ x * deltaTildeY G.toShearData Θ k x) := hθ1 _ _
  have eL : (fun k x => θ x * deltaTildeY G.toShearData Θ k x) =
      fun k x => (deltaTildeYS G.toShearData Θ₁ k) x -
        ∑ j, dbarY G.toShearData j θ x * Θ j k x := by
    funext k x
    rw [h33d Θ₁ k]
    have h1 := h33dt θ Θ (hθ.differentiable (by simp))
      (fun j k => (hΘt j k).1.differentiable (by simp)) k x
    have hs : ∑ j, Θ j k x * dbarY G.toShearData j θ x =
        ∑ j, dbarY G.toShearData j θ x * Θ j k x :=
      Finset.sum_congr rfl fun j _ => mul_comm _ _
    change _ = deltaTildeY G.toShearData (fun j k x => θ x * Θ j k x) k x - _
    rw [h1, hs]
    ring
  have hint1 : ∀ k, Integrable (fun x =>
      (((k2Ttilde G.toShearData s δ z).ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x *
        (deltaTildeYS G.toShearData Θ₁ k) x) volume :=
    fun k => k2b_integrable_l2Fn_mul_schwartz _ _
  have hint2 : ∀ k, Integrable (fun x =>
      (((k2Ttilde G.toShearData s δ z).ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x *
        ∑ j, dbarY G.toShearData j θ x * Θ j k x) volume := fun k => by
    simp only [Finset.mul_sum]
    exact integrable_finsetSum _ fun j _ => k2d_integrable_mul_coef (hdc j) _ (Θs j k)
  have eS := k61_pair1_sub (k2Ttilde G.toShearData s δ z)
    (fun k => ⇑(deltaTildeYS G.toShearData Θ₁ k))
    (fun k x => ∑ j, dbarY G.toShearData j θ x * Θ j k x) hint1 hint2
  -- (3) `T̃` moved by 46(b); (4) 55(i)
  have e46 := h46b z (deltaTildeYS G.toShearData Θ₁)
  have e55 := hR₂ z Θ₁ hΘ₁a
  -- (5) `Θ'₁`, cut off by `θ'` of 57, tested against `(z, ζ)` by 37; 56(i)
  obtain ⟨e53a, -, -, e53d⟩ := lem_18_27_53 G.toShearData p hs0 hs1 hδ Θ₁ hΘ₁a
  have hΘ'η := e53d η hη hΘ₁η
  have hKB' : K ⊆ k2BallY G.toShearData p G.r :=
    hKB.trans (Set.image_mono (Metric.ball_subset_ball hr))
  obtain ⟨θ', -, -, -, V, -, -, -, h57'⟩ := lem_18_27_57 G hK hKB'
  obtain ⟨-, -, -, h57d⟩ := h57' η hη
  obtain ⟨t1, t2, t3, t4⟩ := h57d (fun j k => ⇑(k2ThetaPrimeS G.toShearData s δ Θ₁ j k))
    (fun j k => (k2ThetaPrimeS G.toShearData s δ Θ₁ j k).smooth ⊤)
    (fun j k => by rw [e53a j k]; rfl) hΘ'η
  have e5e := t4 z hzK
  have e5f := ((lem_18_27_37 G.toShearData D z ζ).1 hzζ).2 _ t2 t1
  have e5g := t3 ζ hζK
  have e56 := hR₃ ζ Θ₁ hΘ₁a
  have e33 : (fun k => ⇑(deltaTildeYS G.toShearData (k2ThetaPrimeS G.toShearData s δ Θ₁) k)) =
      deltaTildeY G.toShearData (fun j k => ⇑(k2ThetaPrimeS G.toShearData s δ Θ₁ j k)) :=
    funext fun k => h33d _ k
  -- (6) collect
  rw [eX, eV, eL, eS, ← e46, e55, e33]
  linear_combination (-1 : ℂ) * e5e + e5f - e5g - e56

end CConvexGromov.Paper
