import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Standard.KohnNirenberg.K2Coeff
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_33
import CConvexGromov.Paper.S18.Lem_18_27_36
import CConvexGromov.Paper.S18.Lem_18_27_37

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.58 (K2.4(a),(b), `lem:K2-cutoff`): cut-offs preserve the `∂̄`-graphs

Kohn–Nirenberg boundary regularity step. Notation: `Ω = k2Omega S D`, `M_θ = mulFn θ`, `θz = mulForm θ z`,
`(Ďθ)W = k2DbarYSmul S θ W`, `(Ďθ)∧z = k2DbarYWedge S θ z`; "`W` vanishes off `Ω`" is
`(W : Cn n → ℂ) =ᵐ[volume.restrict Ωᶜ] 0`, for forms `SupportedIn Ω`.

Proof: (a) via 36(a), 33(b) (Leibniz), 30(b); (b) via 37,
33(b) (Leibniz for `δ̃`), 30(b), X4(iii) (`k2d_pair2_wedgeL2`). Helpers `k58_*` above the theorem.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap

/-- `L²` times a smooth compactly supported function is integrable. -/
theorem k58_integrable {n : ℕ} (f : L2Fn n) {g : Cn n → ℂ} (hg : ContDiff ℝ ∞ g)
    (hgc : HasCompactSupport g) : Integrable (fun x => (f : Cn n → ℂ) x * g x) volume :=
  k2b_integrable_l2Fn_mul_schwartz f (hgc.toSchwartzMap hg)

/-- `L²` times a product of smooth functions, the second compactly supported, is integrable. -/
theorem k58_integrable_mul {n : ℕ} (f : L2Fn n) {g₁ g₂ : Cn n → ℂ} (h₁ : ContDiff ℝ ∞ g₁)
    (h₂ : ContDiff ℝ ∞ g₂) (hc : HasCompactSupport g₂) :
    Integrable (fun x => (f : Cn n → ℂ) x * (g₁ x * g₂ x)) volume :=
  k58_integrable f (h₁.mul h₂) (HasCompactSupport.mul_left (f := g₁) hc)

/-- `M_a w` vanishes a.e. off `A` when `w` does (`a` bounded continuous). -/
theorem k58_mulFn_ae {n : ℕ} {a : Cn n → ℂ} (ha : Continuous a) {C : ℝ} (hC : ∀ y, ‖a y‖ ≤ C)
    {A : Set (Cn n)} {w : L2Fn n} (hw : (w : Cn n → ℂ) =ᵐ[volume.restrict Aᶜ] 0) :
    ((mulFn a w : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Aᶜ] 0 := by
  filter_upwards [ae_restrict_of_ae (coeFn_mulFn ha hC w), hw] with y h1 h2
  simp [h1, h2]

theorem k58_ae_sub {n : ℕ} {A : Set (Cn n)} {u v : L2Fn n}
    (hu : (u : Cn n → ℂ) =ᵐ[volume.restrict Aᶜ] 0) (hv : (v : Cn n → ℂ) =ᵐ[volume.restrict Aᶜ] 0) :
    ((u - v : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Aᶜ] 0 := by
  filter_upwards [ae_restrict_of_ae (Lp.coeFn_sub u v), hu, hv] with y h1 h2 h3
  rw [h1, Pi.sub_apply, h2, h3, Pi.zero_apply, sub_zero]

/-- `θψ` is a test function on `U` when `ψ` is and `θ` is smooth. -/
theorem k58_isTestFn_mul {n : ℕ} {U : Set (Cn n)} {θ ψ : Cn n → ℂ} (hθ : ContDiff ℝ ∞ θ)
    (hψ : IsTestFn U ψ) : IsTestFn U (fun x => θ x * ψ x) :=
  ⟨hθ.mul hψ.1, HasCompactSupport.mul_left (f := θ) hψ.2.1,
    tsupport_mul_subset_right.trans hψ.2.2⟩

/-- `pair1 z` is additive on smooth compactly supported vectors. -/
theorem k58_pair1_add {n : ℕ} (z : L2Form n 1) (Ψ Ψ' : Fin n → Cn n → ℂ)
    (hΨ : ∀ k, ContDiff ℝ ∞ (Ψ k) ∧ HasCompactSupport (Ψ k))
    (hΨ' : ∀ k, ContDiff ℝ ∞ (Ψ' k) ∧ HasCompactSupport (Ψ' k)) :
    pair1 z (fun k x => Ψ k x + Ψ' k x) = pair1 z Ψ + pair1 z Ψ' := by
  simp only [pair1, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← integral_add (k58_integrable _ (hΨ k).1 (hΨ k).2) (k58_integrable _ (hΨ' k).1 (hΨ' k).2)]
  congr 1
  funext x
  ring

/-- `pair2 · Θ` is additive for smooth compactly supported `Θ`. -/
theorem k58_pair2_add {n : ℕ} (ζ η : L2Form n 2) (Θ : Fin n → Fin n → Cn n → ℂ)
    (hΘ : ∀ j k, ContDiff ℝ ∞ (Θ j k) ∧ HasCompactSupport (Θ j k)) :
    pair2 (ζ + η) Θ = pair2 ζ Θ + pair2 η Θ := by
  simp only [pair2, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  split_ifs
  · rw [k2Coeff2_add, ← integral_add (k58_integrable _ (hΘ j k).1 (hΘ j k).2)
      (k58_integrable _ (hΘ j k).1 (hΘ j k).2)]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add (k2Coeff2 ζ j k) (k2Coeff2 η j k)] with x hx
    rw [hx, Pi.add_apply, add_mul]
  · simp

/-- Node 18.27.58. Let `θ` be smooth with compact support (complex-valued).
(a) If `W` vanishes off `Ω` and `IsDbar D (pullForm (form0 W)) (pullForm F)`, then `M_θ W` vanishes
off `Ω` and `IsDbar D (pullForm (form0 (M_θ W))) (pullForm (θF + (Ďθ)W))`.
(b) If `z` vanishes off `Ω` and `IsDbar D (pullForm z) (pullForm ζ)`, then `θz` vanishes off `Ω` and
`IsDbar D (pullForm (θz)) (pullForm (θζ + (Ďθ)∧z))`. -/
theorem lem_18_27_58 {n : ℕ} (S : ShearData n) (D : Set (Cn n)) (θ : Cn n → ℂ)
    (hθ : ContDiff ℝ ∞ θ) (hθc : HasCompactSupport θ) :
    -- (a)
    (∀ (W : L2Fn n) (F : L2Form n 1),
      (W : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 →
      IsDbar D (S.pullForm (k2Form0 W)) (S.pullForm F) →
      ((mulFn θ W : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 ∧
        IsDbar D (S.pullForm (k2Form0 (mulFn θ W)))
          (S.pullForm (mulForm θ F + k2DbarYSmul S θ W))) ∧
    -- (b)
    (∀ (z : L2Form n 1) (ζ : L2Form n 2),
      SupportedIn (k2Omega S D) z →
      IsDbar D (S.pullForm z) (S.pullForm ζ) →
      SupportedIn (k2Omega S D) (mulForm θ z) ∧
        IsDbar D (S.pullForm (mulForm θ z))
          (S.pullForm (mulForm θ ζ + k2DbarYWedge S θ z))) := by
  have h30 := lem_18_27_30 S
  have h33 := lem_18_27_33 S
  have hθT : IsTanCoeff S.e θ := IsTanCoeff.of_hasCompactSupport S.e hθ hθc
  obtain ⟨Cθ, hCθ⟩ := hθT.bounded
  have hθm : AEStronglyMeasurable θ volume := hθT.continuous.aestronglyMeasurable
  have hθd : Differentiable ℝ θ := hθ.differentiable (by simp)
  have hD := fun k => h33.2.2.1 θ hθ hθc k
  -- 30(b): `∫ (M_a w) φ = ∫ w (a φ)`
  have hmul : ∀ (a : Cn n → ℂ), IsTanCoeff S.e a → ∀ (w : L2Fn n) (φ : Cn n → ℂ),
      (∫ x, (mulFn a w : Cn n → ℂ) x * φ x) = ∫ x, (w : Cn n → ℂ) x * (a x * φ x) := by
    intro a ha w φ
    obtain ⟨A, hA⟩ := ha.bounded
    exact (h30.2.1.2 a A ha.continuous.aestronglyMeasurable hA).2.1 w φ
  have ha : ∀ (W : L2Fn n) (F : L2Form n 1),
      (W : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 →
      IsDbar D (S.pullForm (k2Form0 W)) (S.pullForm F) →
      ((mulFn θ W : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 ∧
        IsDbar D (S.pullForm (k2Form0 (mulFn θ W)))
          (S.pullForm (mulForm θ F + k2DbarYSmul S θ W)) := by
    intro W F hW hWF
    obtain ⟨hFs, hF⟩ := (lem_18_27_36 S D W F).1.1 hWF
    refine ⟨k58_mulFn_ae hθT.continuous hCθ hW, ?_⟩
    rw [(lem_18_27_36 S D (mulFn θ W) _).1]
    refine ⟨?_, fun k ψ hψ => ?_⟩
    · refine SupportedIn.add (fun I => k58_mulFn_ae hθT.continuous hCθ (hFs I)) (fun I => ?_)
      obtain ⟨A, hA⟩ := (hD (k2Idx1Equiv I)).2.2.2.1.bounded
      exact k58_mulFn_ae (a := dbarY S (k2Idx1Equiv I) θ) (hD _).2.2.2.1.continuous hA hW
    · have hψs := hψ.1
      have hψc := hψ.2.1
      have hψd : Differentiable ℝ ψ := hψs.differentiable (by simp)
      obtain ⟨hDψ, hDψc, -⟩ := h33.2.2.1 ψ hψs hψc k
      obtain ⟨hDθ, -, -, hDθT, -⟩ := hD k
      have hcomp : (mulForm θ F + k2DbarYSmul S θ W).ofLp (singleIdx k) =
          mulFn θ (F.ofLp (singleIdx k)) + mulFn (dbarY S k θ) W := by
        simp [k2DbarYSmul]
      rw [hcomp]
      have e1 : (∫ x, ((mulFn θ (F.ofLp (singleIdx k)) + mulFn (dbarY S k θ) W : L2Fn n) :
            Cn n → ℂ) x * ψ x) =
          (∫ x, ((F.ofLp (singleIdx k) : L2Fn n) : Cn n → ℂ) x * (θ x * ψ x)) +
            ∫ x, (W : Cn n → ℂ) x * (dbarY S k θ x * ψ x) := by
        rw [← hmul θ hθT (F.ofLp (singleIdx k)) ψ, ← hmul _ hDθT W ψ,
          ← integral_add (k58_integrable _ hψs hψc) (k58_integrable _ hψs hψc)]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (mulFn θ (F.ofLp (singleIdx k))) (mulFn (dbarY S k θ) W)]
          with x hx
        rw [hx, Pi.add_apply, add_mul]
      have e2 : (∫ x, (mulFn θ W : Cn n → ℂ) x * dbarY S k ψ x) =
          ∫ x, (W : Cn n → ℂ) x * (θ x * dbarY S k ψ x) := hmul θ hθT W _
      have e3 := hF k (fun x => θ x * ψ x) (k58_isTestFn_mul hθ hψ)
      have e4 : (∫ x, (W : Cn n → ℂ) x * dbarY S k (fun x => θ x * ψ x) x) =
          (∫ x, (W : Cn n → ℂ) x * (θ x * dbarY S k ψ x)) +
            ∫ x, (W : Cn n → ℂ) x * (dbarY S k θ x * ψ x) := by
        rw [← integral_add (k58_integrable_mul W hθ hDψ hDψc)
          (k58_integrable_mul W hDθ hψs hψc)]
        congr 1
        funext x
        rw [h33.2.1.1 θ ψ hθd hψd k x]
        ring
      rw [e1, e2, e3, e4]
      ring
  have hb : ∀ (z : L2Form n 1) (ζ : L2Form n 2),
      SupportedIn (k2Omega S D) z →
      IsDbar D (S.pullForm z) (S.pullForm ζ) →
      SupportedIn (k2Omega S D) (mulForm θ z) ∧
        IsDbar D (S.pullForm (mulForm θ z))
          (S.pullForm (mulForm θ ζ + k2DbarYWedge S θ z)) := by
    intro z ζ hz hzζ
    obtain ⟨hζs, hζ⟩ := (lem_18_27_37 S D z ζ).1 hzζ
    refine ⟨fun I => k58_mulFn_ae hθT.continuous hCθ (hz I), ?_⟩
    rw [lem_18_27_37 S D]
    refine ⟨?_, fun Θ hΘ hanti => ?_⟩
    · refine SupportedIn.add (fun I => k58_mulFn_ae hθT.continuous hCθ (hζs I)) (fun J => ?_)
      obtain ⟨A₁, hA₁⟩ := (hD (k2Idx2Equiv J).1.1).2.2.2.1.bounded
      obtain ⟨A₂, hA₂⟩ := (hD (k2Idx2Equiv J).1.2).2.2.2.1.bounded
      exact k58_ae_sub
        (u := mulFn (dbarY S (k2Idx2Equiv J).1.1 θ) (z.ofLp (singleIdx (k2Idx2Equiv J).1.2)))
        (v := mulFn (dbarY S (k2Idx2Equiv J).1.2 θ) (z.ofLp (singleIdx (k2Idx2Equiv J).1.1)))
        (k58_mulFn_ae (hD _).2.2.2.1.continuous hA₁ (hz _))
        (k58_mulFn_ae (hD _).2.2.2.1.continuous hA₂ (hz _))
    · have hΘs : ∀ j k, ContDiff ℝ ∞ (Θ j k) ∧ HasCompactSupport (Θ j k) :=
        fun j k => ⟨(hΘ j k).1, (hΘ j k).2.1⟩
      set ΘS : Fin n → Fin n → 𝓢(Cn n, ℂ) := fun j k => (hΘ j k).2.1.toSchwartzMap (hΘ j k).1
        with hΘS
      have hΘSanti : ∀ j k, ΘS k j = -ΘS j k := fun j k => by
        ext x
        simp [hΘS, hanti j k]
      -- X4(iii): `pair2 ((Ďθ)∧z) Θ = pair1 z ((Ďθ)⌟Θ)`
      have hw : pair2 (k2DbarYWedge S θ z) Θ =
          pair1 z (fun k x => ∑ j, dbarY S j θ x * Θ j k x) :=
        k2d_pair2_wedgeL2 (fun k => dbarY S k θ)
          (fun j => ⟨(hD j).2.2.2.1.continuous, (hD j).2.2.2.1.bounded⟩) z ΘS hΘSanti
      -- 30(b)
      have hmζ : pair2 (mulForm θ ζ) Θ = pair2 ζ (fun j k x => θ x * Θ j k x) :=
        (h30.2.1.2 θ Cθ hθm hCθ).2.2.2.2.2.1 ζ Θ
      have hmz : pair1 (mulForm θ z) (deltaTildeY S Θ) =
          pair1 z (fun k x => θ x * deltaTildeY S Θ k x) :=
        (h30.2.1.2 θ Cθ hθm hCθ).2.2.2.2.1 z _
      -- the hypothesis on the test form `θΘ`
      have hθΘ := hζ (fun j k x => θ x * Θ j k x) (fun j k => k58_isTestFn_mul hθ (hΘ j k))
        (fun j k => by
          funext x
          simp only [hanti j k, Pi.neg_apply]
          ring)
      -- 33(b): `δ̃(θΘ) = θ δ̃Θ + (Ďθ)⌟Θ`
      have hL : deltaTildeY S (fun j k x => θ x * Θ j k x) =
          fun k x => θ x * deltaTildeY S Θ k x + ∑ j, Θ j k x * dbarY S j θ x := by
        funext k x
        exact h33.2.1.2.2.2.2 θ Θ hθd (fun j k => (hΘ j k).1.differentiable (by simp)) k x
      have hδs : ∀ k, ContDiff ℝ ∞ (deltaTildeY S Θ k) := fun k => by
        show ContDiff ℝ ∞ (fun y => ∑ j, dbarY S j (Θ j k) y)
        exact ContDiff.sum fun j _ => (h33.2.2.1 (Θ j k) (hΘ j k).1 (hΘ j k).2.1 j).1
      have hsplit : pair1 z (fun k x => θ x * deltaTildeY S Θ k x +
            ∑ j, Θ j k x * dbarY S j θ x) =
          pair1 z (fun k x => θ x * deltaTildeY S Θ k x) +
            pair1 z (fun k x => ∑ j, Θ j k x * dbarY S j θ x) := by
        refine k58_pair1_add z (fun k x => θ x * deltaTildeY S Θ k x)
          (fun k x => ∑ j, Θ j k x * dbarY S j θ x) (fun k => ⟨hθ.mul (hδs k),
            HasCompactSupport.mul_right (f' := deltaTildeY S Θ k) hθc⟩) (fun k => ⟨?_, ?_⟩)
        · exact ContDiff.sum fun j _ => (hΘ j k).1.mul (hD j).1
        · refine HasCompactSupport.intro hθc.isCompact fun y hy => ?_
          refine Finset.sum_eq_zero fun j _ => ?_
          have : dbarY S j θ y = 0 := by
            simp [dbarY, tanDbar, fderiv_of_notMem_tsupport ℝ hy]
          rw [this, mul_zero]
      have hcomm : (fun k x => ∑ j, dbarY S j θ x * Θ j k x) =
          (fun k x => ∑ j, Θ j k x * dbarY S j θ x) := by
        funext k x
        exact Finset.sum_congr rfl fun j _ => mul_comm _ _
      rw [k58_pair2_add _ _ Θ hΘs, hmζ, hθΘ, hL, hsplit, hw, hcomm, hmz]
      ring
  exact ⟨ha, hb⟩

end CConvexGromov.Paper
