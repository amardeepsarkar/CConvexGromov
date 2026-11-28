import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.40 (K2.6(e), T6, `lem:K2-Lambda-S`): `Λ` on Schwartz functions

Lemma 18.27.40.
`Λ_S = tanBesselSchwartz S.e s δ`, `a • φ = SchwartzMap.smulLeftCLM ℂ a φ`, `∂_v = lineDerivOp`,
`[Λ_S,a] = k2CommS S.e s δ a`, `P^S_k = tanDbarS S.e k`, `P̄^S_k = tanDzS S.e k`,
`∂_v a = fun y => fderiv ℝ a y v`, `P_k a = tanDbar S.e k a`, `P̄_k a = tanDz S.e k a`;
"`e`-invariant" is `IsTanCoeffInv S.e a`; `H_η = k2Heta S p η`
(the point `p` and `η` are quantified in (d); the clause holds for every `η`).
Clause (b) also states the product rule for `P^S_k`, `P̄^S_k` (the complex directions of 45).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ContDiff SchwartzMap LineDeriv

/-- `⇑(a • φ) = a · φ` for a tangential coefficient `a`. -/
theorem k40_coe_smulLeftCLM {n : ℕ} {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a) (φ : 𝓢(Cn n, ℂ)) :
    ⇑(SchwartzMap.smulLeftCLM ℂ a φ) = fun y => a y * φ y := by
  funext y
  rw [SchwartzMap.smulLeftCLM_apply_apply ha.hasTemperateGrowth, smul_eq_mul]

/-- Pointwise product rule for `a • φ`. -/
theorem k40_fderiv_smulLeftCLM {n : ℕ} {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a)
    (φ : 𝓢(Cn n, ℂ)) (y v : Cn n) :
    fderiv ℝ (⇑(SchwartzMap.smulLeftCLM ℂ a φ)) y v =
      fderiv ℝ a y v * φ y + a y * fderiv ℝ φ y v := by
  rw [k40_coe_smulLeftCLM ha φ,
    fderiv_fun_mul (ha.contDiff.differentiable (by simp) y) (φ.differentiableAt)]
  simp only [add_apply, smul_apply, smul_eq_mul]
  ring

/-- `toLp` commutes with subtraction of Schwartz functions. -/
theorem k40_toLp_sub {n : ℕ} (f g : 𝓢(Cn n, ℂ)) :
    (f - g).toLp 2 volume = f.toLp 2 volume - g.toLp 2 volume := by
  apply Lp.ext
  filter_upwards [(f - g).coeFn_toLp 2 volume, f.coeFn_toLp 2 volume, g.coeFn_toLp 2 volume,
    Lp.coeFn_sub (f.toLp 2 volume) (g.toLp 2 volume)] with x h1 h2 h3 h4
  rw [h1, h4, Pi.sub_apply, h2, h3, sub_apply]

/-- Node 18.27.40: `toLp` intertwines `a •`, `Λ_S`, `[Λ_S,a]` with `M_a`, `Λ`, `[Λ,a]`; `Λ_S` commutes
with the derivatives; product and commutator rules; supports outside `H_η`; test functions are
Schwartz functions. -/
theorem lem_18_27_40 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {δ : ℝ}
    (hδ : 0 < δ) :
    -- (a)
    ((∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ φ : 𝓢(Cn n, ℂ),
        (SchwartzMap.smulLeftCLM ℂ a φ).toLp 2 volume = mulFn a (φ.toLp 2 volume)) ∧
      (∀ φ : 𝓢(Cn n, ℂ),
        (tanBesselSchwartz S.e s δ φ).toLp 2 volume = tanBessel S.e s δ (φ.toLp 2 volume)) ∧
      (∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ φ : 𝓢(Cn n, ℂ),
        (k2CommS S.e s δ a φ).toLp 2 volume = tanCommutator S.e s δ a (φ.toLp 2 volume))) ∧
    -- (b)
    ((∀ (v : Cn n) (φ : 𝓢(Cn n, ℂ)),
        tanBesselSchwartz S.e s δ (∂_{v} φ) = ∂_{v} (tanBesselSchwartz S.e s δ φ)) ∧
      (∀ (k : Fin n) (φ : 𝓢(Cn n, ℂ)),
        tanBesselSchwartz S.e s δ (tanDbarS S.e k φ) = tanDbarS S.e k (tanBesselSchwartz S.e s δ φ)) ∧
      (∀ (k : Fin n) (φ : 𝓢(Cn n, ℂ)),
        tanBesselSchwartz S.e s δ (tanDzS S.e k φ) = tanDzS S.e k (tanBesselSchwartz S.e s δ φ)) ∧
      (∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ (v : Cn n) (φ : 𝓢(Cn n, ℂ)),
        ∂_{v} (SchwartzMap.smulLeftCLM ℂ a φ) =
          SchwartzMap.smulLeftCLM ℂ (fun y => fderiv ℝ a y v) φ +
            SchwartzMap.smulLeftCLM ℂ a (∂_{v} φ)) ∧
      (∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ (k : Fin n) (φ : 𝓢(Cn n, ℂ)),
        tanDbarS S.e k (SchwartzMap.smulLeftCLM ℂ a φ) =
          SchwartzMap.smulLeftCLM ℂ (tanDbar S.e k a) φ +
            SchwartzMap.smulLeftCLM ℂ a (tanDbarS S.e k φ)) ∧
      (∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ (k : Fin n) (φ : 𝓢(Cn n, ℂ)),
        tanDzS S.e k (SchwartzMap.smulLeftCLM ℂ a φ) =
          SchwartzMap.smulLeftCLM ℂ (tanDz S.e k a) φ +
            SchwartzMap.smulLeftCLM ℂ a (tanDzS S.e k φ)) ∧
      (∀ a : Cn n → ℂ, IsTanCoeffInv S.e a → ∀ φ : 𝓢(Cn n, ℂ),
        ∂_{S.e} (SchwartzMap.smulLeftCLM ℂ a φ) = SchwartzMap.smulLeftCLM ℂ a (∂_{S.e} φ))) ∧
    -- (c)
    (∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ (v : Cn n) (φ : 𝓢(Cn n, ℂ)),
      ∂_{v} (k2CommS S.e s δ a φ) =
        k2CommS S.e s δ a (∂_{v} φ) + k2CommS S.e s δ (fun y => fderiv ℝ a y v) φ) ∧
    -- (d)
    (∀ (p : Cn n) (η : ℝ) (φ : 𝓢(Cn n, ℂ)), (∀ y ∉ k2Heta S p η, φ y = 0) →
      (∀ y ∉ k2Heta S p η, tanBesselSchwartz S.e s δ φ y = 0) ∧
      ∀ a : Cn n → ℂ, IsTanCoeff S.e a →
        (∀ y ∉ k2Heta S p η, SchwartzMap.smulLeftCLM ℂ a φ y = 0) ∧
        (∀ y ∉ k2Heta S p η, k2CommS S.e s δ a φ y = 0)) ∧
    -- (e)
    (∀ (φ : Cn n → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
      ⇑(hc.toSchwartzMap hφ) = φ) := by
  have ha1 : ∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ φ : 𝓢(Cn n, ℂ),
      (SchwartzMap.smulLeftCLM ℂ a φ).toLp 2 volume = mulFn a (φ.toLp 2 volume) :=
    fun a ha φ => k2b_isTanCoeff_smulLeftCLM_toLp ha φ
  have ha2 : ∀ φ : 𝓢(Cn n, ℂ),
      (tanBesselSchwartz S.e s δ φ).toLp 2 volume = tanBessel S.e s δ (φ.toLp 2 volume) :=
    fun φ => (k15_schwartz S.e hs1 hδ φ).symm
  have ha3 : ∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ φ : 𝓢(Cn n, ℂ),
      (k2CommS S.e s δ a φ).toLp 2 volume = tanCommutator S.e s δ a (φ.toLp 2 volume) := by
    intro a ha φ
    rw [k2d_commS_apply, tanCommutator, ← ha1 a ha φ, ← ha2 (SchwartzMap.smulLeftCLM ℂ a φ),
      ← ha2 φ, ← ha1 a ha (tanBesselSchwartz S.e s δ φ), k40_toLp_sub]
  have hb1 : ∀ (v : Cn n) (φ : 𝓢(Cn n, ℂ)),
      tanBesselSchwartz S.e s δ (∂_{v} φ) = ∂_{v} (tanBesselSchwartz S.e s δ φ) :=
    fun v φ => k15_lineDeriv S.e s hδ v φ
  have hb2 : ∀ (k : Fin n) (φ : 𝓢(Cn n, ℂ)),
      tanBesselSchwartz S.e s δ (tanDbarS S.e k φ) = tanDbarS S.e k (tanBesselSchwartz S.e s δ φ) :=
    fun k φ => k2d_tanBesselSchwartz_tanDbarS S.e S.e s hδ k φ
  have hb3 : ∀ (k : Fin n) (φ : 𝓢(Cn n, ℂ)),
      tanBesselSchwartz S.e s δ (tanDzS S.e k φ) = tanDzS S.e k (tanBesselSchwartz S.e s δ φ) :=
    fun k φ => k2d_tanBesselSchwartz_tanDzS S.e S.e s hδ k φ
  have hb4 : ∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ (v : Cn n) (φ : 𝓢(Cn n, ℂ)),
      ∂_{v} (SchwartzMap.smulLeftCLM ℂ a φ) =
        SchwartzMap.smulLeftCLM ℂ (fun y => fderiv ℝ a y v) φ +
          SchwartzMap.smulLeftCLM ℂ a (∂_{v} φ) := by
    intro a ha v φ
    ext y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, k40_fderiv_smulLeftCLM ha, add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (ha.fderiv_apply v).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply ha.hasTemperateGrowth,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul, smul_eq_mul]
  have hb5 : ∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ (k : Fin n) (φ : 𝓢(Cn n, ℂ)),
      tanDbarS S.e k (SchwartzMap.smulLeftCLM ℂ a φ) =
        SchwartzMap.smulLeftCLM ℂ (tanDbar S.e k a) φ +
          SchwartzMap.smulLeftCLM ℂ a (tanDbarS S.e k φ) := by
    intro a ha k φ
    ext y
    rw [add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (k2b_isTanCoeff_tanDbar ha S.e k).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply ha.hasTemperateGrowth, k2d_coe_tanDbarS,
      k2d_coe_tanDbarS]
    simp only [tanDbar, k40_fderiv_smulLeftCLM ha, smul_eq_mul]
    ring
  have hb6 : ∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ (k : Fin n) (φ : 𝓢(Cn n, ℂ)),
      tanDzS S.e k (SchwartzMap.smulLeftCLM ℂ a φ) =
        SchwartzMap.smulLeftCLM ℂ (tanDz S.e k a) φ +
          SchwartzMap.smulLeftCLM ℂ a (tanDzS S.e k φ) := by
    intro a ha k φ
    ext y
    rw [add_apply,
      SchwartzMap.smulLeftCLM_apply_apply (k2b_isTanCoeff_tanDz ha S.e k).hasTemperateGrowth,
      SchwartzMap.smulLeftCLM_apply_apply ha.hasTemperateGrowth, k2d_coe_tanDzS,
      k2d_coe_tanDzS]
    simp only [tanDz, k40_fderiv_smulLeftCLM ha, smul_eq_mul]
    ring
  have hb7 : ∀ a : Cn n → ℂ, IsTanCoeffInv S.e a → ∀ φ : 𝓢(Cn n, ℂ),
      ∂_{S.e} (SchwartzMap.smulLeftCLM ℂ a φ) = SchwartzMap.smulLeftCLM ℂ a (∂_{S.e} φ) := by
    intro a ha φ
    ext y
    rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, k40_fderiv_smulLeftCLM ha.isTanCoeff,
      ha.fderiv_apply_self y, SchwartzMap.smulLeftCLM_apply_apply ha.hasTemperateGrowth,
      SchwartzMap.lineDerivOp_apply_eq_fderiv, smul_eq_mul, zero_mul, zero_add]
  have hc : ∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∀ (v : Cn n) (φ : 𝓢(Cn n, ℂ)),
      ∂_{v} (k2CommS S.e s δ a φ) =
        k2CommS S.e s δ a (∂_{v} φ) + k2CommS S.e s δ (fun y => fderiv ℝ a y v) φ := by
    intro a ha v φ
    simp only [k2d_commS_apply, sub_eq_add_neg, LineDeriv.lineDerivOp_add,
      LineDeriv.lineDerivOp_neg]
    rw [← hb1 v (SchwartzMap.smulLeftCLM ℂ a φ), hb4 a ha v φ,
      hb4 a ha v (tanBesselSchwartz S.e s δ φ), map_add, hb1 v φ]
    abel
  have hd : ∀ (p : Cn n) (η : ℝ) (φ : 𝓢(Cn n, ℂ)), (∀ y ∉ k2Heta S p η, φ y = 0) →
      (∀ y ∉ k2Heta S p η, tanBesselSchwartz S.e s δ φ y = 0) ∧
      ∀ a : Cn n → ℂ, IsTanCoeff S.e a →
        (∀ y ∉ k2Heta S p η, SchwartzMap.smulLeftCLM ℂ a φ y = 0) ∧
        (∀ y ∉ k2Heta S p η, k2CommS S.e s δ a φ y = 0) := by
    intro p η φ hφ
    have hΛ : ∀ ψ : 𝓢(Cn n, ℂ), (∀ y ∉ k2Heta S p η, ψ y = 0) →
        ∀ y ∉ k2Heta S p η, tanBesselSchwartz S.e s δ ψ y = 0 := by
      intro ψ hψ y hy
      have h := tanBesselFn_coe_eq_zero_of_notMem_slab (s := s) (δ := δ) S.norm_e hs1 hδ
        (isClosed_Iic (a := inner ℝ p S.e - η)) ψ hψ hy
      rwa [tanBesselFn_coe] at h
    refine ⟨hΛ φ hφ, fun a ha => ?_⟩
    have hm : ∀ ψ : 𝓢(Cn n, ℂ), (∀ y ∉ k2Heta S p η, ψ y = 0) →
        ∀ y ∉ k2Heta S p η, SchwartzMap.smulLeftCLM ℂ a ψ y = 0 := by
      intro ψ hψ y hy
      rw [SchwartzMap.smulLeftCLM_apply_apply ha.hasTemperateGrowth, hψ y hy, smul_zero]
    refine ⟨hm φ hφ, fun y hy => ?_⟩
    rw [k2d_commS_apply, sub_apply, hΛ _ (hm φ hφ) y hy,
      hm _ (hΛ φ hφ) y hy, sub_zero]
  have he : ∀ (φ : Cn n → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ),
      ⇑(hc.toSchwartzMap hφ) = φ := fun _ _ _ => rfl
  exact ⟨⟨ha1, ha2, ha3⟩, ⟨hb1, hb2, hb3, hb4, hb5, hb6, hb7⟩, hc, hd, he⟩

end CConvexGromov.Paper
