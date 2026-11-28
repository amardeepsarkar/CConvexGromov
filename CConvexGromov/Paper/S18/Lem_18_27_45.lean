import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Paper.S18.Lem_18_27_40

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Elementary operators: calculus and supports, node 18.27.45 (K2.10(d),(e), `lem:K2-elem-calc`)

Schwartz level: `τ₀(a₁,a₂,a₃) = k2Tau0 S.e s δ a₁ a₂ a₃`, `τ₁(a₁,a₂,X,a₃) = k2Tau1 S.e s δ a₁ a₂ X a₃`,
`X φ = X.toSchwartz S.e φ` (`∂_v φ`, `P^S_k φ`, `P̄^S_k φ`), `X a = X.onCoeff S.e a`
(`fun y => fderiv ℝ a y v`, `tanDbar S.e k a`, `tanDz S.e k a`), `b • φ = SchwartzMap.smulLeftCLM ℂ b φ`,
`H_η = k2Heta S p η`. Clauses (a), (b) are stated for every `X : K2Dir n` (real `v` and, by linearity,
`P_k`, `P̄_k`); the product rule and 40(c) hold for every real `v`, so `X.IsTangent S.e` is not assumed.
"`e`-invariant" in (d) is `IsTanCoeffInv S.e`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap LineDeriv

section K45

variable {n : ℕ}

/-- Additivity of `b ↦ b • ·` in the coefficient (`IsTanCoeff` gives temperate growth). -/
theorem k45_smulLeft_add {e : Cn n} {f g : Cn n → ℂ} (hf : IsTanCoeff e f) (hg : IsTanCoeff e g) :
    SchwartzMap.smulLeftCLM ℂ (fun x => f x + g x) =
      SchwartzMap.smulLeftCLM ℂ f + SchwartzMap.smulLeftCLM ℂ g :=
  SchwartzMap.smulLeftCLM_add hf.hasTemperateGrowth hg.hasTemperateGrowth

/-- `ℂ`-linear combinations in the coefficient of `b ↦ b • ·`. -/
theorem k45_smulLeft_comb {e : Cn n} {f g : Cn n → ℂ} (hf : IsTanCoeff e f) (hg : IsTanCoeff e g)
    (c d : ℂ) :
    SchwartzMap.smulLeftCLM ℂ (fun y => c * f y + d * g y) =
      c • SchwartzMap.smulLeftCLM ℂ f + d • SchwartzMap.smulLeftCLM ℂ g := by
  have hfg : IsTanCoeff e (fun y => c * f y + d * g y) := (hf.const_mul c).add (hg.const_mul d)
  ext φ x
  simp only [add_apply,
    smul_apply,
    SchwartzMap.smulLeftCLM_apply_apply hfg.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply hf.hasTemperateGrowth,
    SchwartzMap.smulLeftCLM_apply_apply hg.hasTemperateGrowth, smul_eq_mul]
  ring

/-- `[Λ_S, f + g] = [Λ_S, f] + [Λ_S, g]`. -/
theorem k45_commS_add {e : Cn n} (s δ : ℝ) {f g : Cn n → ℂ} (hf : IsTanCoeff e f)
    (hg : IsTanCoeff e g) (ψ : 𝓢(Cn n, ℂ)) :
    k2CommS e s δ (fun x => f x + g x) ψ = k2CommS e s δ f ψ + k2CommS e s δ g ψ := by
  simp only [k2d_commS_apply, k45_smulLeft_add hf hg, add_apply, map_add]
  abel

/-- `[Λ_S, c f + d g] = c [Λ_S, f] + d [Λ_S, g]`. -/
theorem k45_commS_comb {e : Cn n} (s δ : ℝ) {f g : Cn n → ℂ} (hf : IsTanCoeff e f)
    (hg : IsTanCoeff e g) (c d : ℂ) (ψ : 𝓢(Cn n, ℂ)) :
    k2CommS e s δ (fun y => c * f y + d * g y) ψ =
      c • k2CommS e s δ f ψ + d • k2CommS e s δ g ψ := by
  rw [k2d_commS_apply, k2d_commS_apply, k2d_commS_apply, k45_smulLeft_comb hf hg c d]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, map_add,
    map_smul]
  module

/-- `[Λ_S, const] = 0`. -/
theorem k45_commS_const (e : Cn n) (s δ : ℝ) (c : ℂ) (ψ : 𝓢(Cn n, ℂ)) :
    k2CommS e s δ (fun _ => c) ψ = 0 := by
  simp only [k2d_commS_apply, SchwartzMap.smulLeftCLM_const, FunLike.coe_smul,
    Pi.smul_apply, ContinuousLinearMap.id_apply, map_smul, sub_self]

/-- Product rule for every `X ∈ 𝒳` (40(b)). -/
theorem k45_dir_smul (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {a : Cn n → ℂ} (ha : IsTanCoeff S.e a) (X : K2Dir n) (φ : 𝓢(Cn n, ℂ)) :
    X.toSchwartz S.e (SchwartzMap.smulLeftCLM ℂ a φ) =
      SchwartzMap.smulLeftCLM ℂ (X.onCoeff S.e a) φ +
        SchwartzMap.smulLeftCLM ℂ a (X.toSchwartz S.e φ) := by
  obtain ⟨-, ⟨-, -, -, hr, hP, hPb, -⟩, -⟩ := lem_18_27_40 S hs0 hs1 hδ
  cases X with
  | real v => exact hr a ha v φ
  | P k => exact hP a ha k φ
  | Pbar k => exact hPb a ha k φ

/-- Commutator rule for every `X ∈ 𝒳`: 40(c) for real `v`, by linearity for `P^S_k`, `P̄^S_k`. -/
theorem k45_dir_commS (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {a : Cn n → ℂ} (ha : IsTanCoeff S.e a) (X : K2Dir n) (ψ : 𝓢(Cn n, ℂ)) :
    X.toSchwartz S.e (k2CommS S.e s δ a ψ) =
      k2CommS S.e s δ a (X.toSchwartz S.e ψ) + k2CommS S.e s δ (X.onCoeff S.e a) ψ := by
  have h40c := (lem_18_27_40 S hs0 hs1 hδ).2.2.1 a ha
  cases X with
  | real v => exact h40c v ψ
  | P k =>
    have hco : K2Dir.onCoeff S.e (.P k) a = fun y =>
        (1 / 2 : ℂ) * fderiv ℝ a y (tanPart S.e (EuclideanSpace.single k 1)) +
          ((1 / 2 : ℂ) * Complex.I) * fderiv ℝ a y (tanPart S.e (EuclideanSpace.single k Complex.I)) := by
      funext y
      simp only [k2d_onCoeff_P, tanDbar]
      ring
    rw [hco, k45_commS_comb s δ (ha.fderiv_apply _) (ha.fderiv_apply _)]
    simp only [k2d_toSchwartz_P, k2d_tanDbarS_apply, map_add, map_smul, h40c]
    module
  | Pbar k =>
    have hco : K2Dir.onCoeff S.e (.Pbar k) a = fun y =>
        (1 / 2 : ℂ) * fderiv ℝ a y (tanPart S.e (EuclideanSpace.single k 1)) +
          (-((1 / 2 : ℂ) * Complex.I)) *
            fderiv ℝ a y (tanPart S.e (EuclideanSpace.single k Complex.I)) := by
      funext y
      simp only [k2d_onCoeff_Pbar, tanDz]
      ring
    rw [hco, k45_commS_comb s δ (ha.fderiv_apply _) (ha.fderiv_apply _)]
    simp only [k2d_toSchwartz_Pbar, k2d_tanDzS_apply, map_sub, map_smul, h40c]
    module

end K45

/-- `[lem:K2-elem-calc]` Derivative outside (a) and inside (b) of `τ₀`; module and additivity rules
and `τ₀(a₁, const, a₃) = 0` (c); commutation with `∂_e` for `e`-invariant coefficients (d); `τ₀`
preserves "vanishing everywhere outside `H_η`" (e). -/
theorem lem_18_27_45 {n : ℕ} (S : ShearData n) (p : Cn n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {a₁ a₂ a₃ : Cn n → ℂ} (ha₁ : IsTanCoeff S.e a₁) (ha₂ : IsTanCoeff S.e a₂)
    (ha₃ : IsTanCoeff S.e a₃) :
    -- (a)
    (∀ δ : ℝ, 0 < δ → ∀ (X : K2Dir n) (φ : 𝓢(Cn n, ℂ)),
      X.toSchwartz S.e (k2Tau0 S.e s δ a₁ a₂ a₃ φ) =
        k2Tau0 S.e s δ (X.onCoeff S.e a₁) a₂ a₃ φ + k2Tau1 S.e s δ a₁ a₂ X a₃ φ) ∧
    -- (b)
    (∀ δ : ℝ, 0 < δ → ∀ (X : K2Dir n) (φ : 𝓢(Cn n, ℂ)),
      k2Tau0 S.e s δ a₁ a₂ a₃ (X.toSchwartz S.e φ) =
        k2Tau1 S.e s δ a₁ a₂ X a₃ φ - k2Tau0 S.e s δ a₁ (X.onCoeff S.e a₂) a₃ φ -
          k2Tau0 S.e s δ a₁ a₂ (X.onCoeff S.e a₃) φ) ∧
    -- (c)
    (∀ δ : ℝ, 0 < δ →
      (∀ b : Cn n → ℂ, IsTanCoeff S.e b → ∀ φ : 𝓢(Cn n, ℂ),
        SchwartzMap.smulLeftCLM ℂ b (k2Tau0 S.e s δ a₁ a₂ a₃ φ) =
          k2Tau0 S.e s δ (fun x => b x * a₁ x) a₂ a₃ φ) ∧
      (∀ b : Cn n → ℂ, IsTanCoeff S.e b → ∀ φ : 𝓢(Cn n, ℂ),
        k2Tau0 S.e s δ (fun x => a₁ x + b x) a₂ a₃ φ =
            k2Tau0 S.e s δ a₁ a₂ a₃ φ + k2Tau0 S.e s δ b a₂ a₃ φ ∧
          k2Tau0 S.e s δ a₁ (fun x => a₂ x + b x) a₃ φ =
            k2Tau0 S.e s δ a₁ a₂ a₃ φ + k2Tau0 S.e s δ a₁ b a₃ φ ∧
          k2Tau0 S.e s δ a₁ a₂ (fun x => a₃ x + b x) φ =
            k2Tau0 S.e s δ a₁ a₂ a₃ φ + k2Tau0 S.e s δ a₁ a₂ b φ) ∧
      (∀ b : Cn n → ℂ, IsTanCoeff S.e b → ∀ (X : K2Dir n) (φ : 𝓢(Cn n, ℂ)),
        k2Tau1 S.e s δ (fun x => a₁ x + b x) a₂ X a₃ φ =
            k2Tau1 S.e s δ a₁ a₂ X a₃ φ + k2Tau1 S.e s δ b a₂ X a₃ φ ∧
          k2Tau1 S.e s δ a₁ (fun x => a₂ x + b x) X a₃ φ =
            k2Tau1 S.e s δ a₁ a₂ X a₃ φ + k2Tau1 S.e s δ a₁ b X a₃ φ ∧
          k2Tau1 S.e s δ a₁ a₂ X (fun x => a₃ x + b x) φ =
            k2Tau1 S.e s δ a₁ a₂ X a₃ φ + k2Tau1 S.e s δ a₁ a₂ X b φ) ∧
      (∀ (c : ℂ) (φ : 𝓢(Cn n, ℂ)), k2Tau0 S.e s δ a₁ (fun _ => c) a₃ φ = 0)) ∧
    -- (d)
    (∀ δ : ℝ, 0 < δ → IsTanCoeffInv S.e a₁ → IsTanCoeffInv S.e a₂ → IsTanCoeffInv S.e a₃ →
      ∀ φ : 𝓢(Cn n, ℂ),
        ∂_{S.e} (k2Tau0 S.e s δ a₁ a₂ a₃ φ) = k2Tau0 S.e s δ a₁ a₂ a₃ (∂_{S.e} φ)) ∧
    -- (e)
    (∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∀ φ : 𝓢(Cn n, ℂ),
      (∀ y, y ∉ k2Heta S p η → φ y = 0) →
        ∀ y, y ∉ k2Heta S p η → k2Tau0 S.e s δ a₁ a₂ a₃ φ y = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (a): product rule 40(b) for `a₁`
    intro δ hδ X φ
    exact k45_dir_smul S hs0 hs1 hδ ha₁ X _
  · -- (b): 40(b) for `a₃`, commutator rule for `a₂`
    intro δ hδ X φ
    have hb := k45_dir_smul S hs0 hs1 hδ ha₃ X φ
    have hc := k45_dir_commS S hs0 hs1 hδ ha₂ X (SchwartzMap.smulLeftCLM ℂ a₃ φ)
    have h3 : SchwartzMap.smulLeftCLM ℂ a₃ (X.toSchwartz S.e φ) =
        X.toSchwartz S.e (SchwartzMap.smulLeftCLM ℂ a₃ φ) -
          SchwartzMap.smulLeftCLM ℂ (X.onCoeff S.e a₃) φ := by
      rw [hb]; abel
    have h2 : k2CommS S.e s δ a₂ (X.toSchwartz S.e (SchwartzMap.smulLeftCLM ℂ a₃ φ)) =
        X.toSchwartz S.e (k2CommS S.e s δ a₂ (SchwartzMap.smulLeftCLM ℂ a₃ φ)) -
          k2CommS S.e s δ (X.onCoeff S.e a₂) (SchwartzMap.smulLeftCLM ℂ a₃ φ) := by
      rw [hc]; abel
    simp only [k2d_tau0_apply, k2d_tau1_apply]
    rw [h3, map_sub, h2]
    simp only [map_sub]
  · -- (c): definitions
    intro δ hδ
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro b hb φ
      rw [k2d_tau0_apply, k2d_tau0_apply,
        SchwartzMap.smulLeftCLM_smulLeftCLM_apply hb.hasTemperateGrowth ha₁.hasTemperateGrowth]
      rfl
    · intro b hb φ
      refine ⟨?_, ?_, ?_⟩
      · simp only [k2d_tau0_apply, k45_smulLeft_add ha₁ hb, add_apply]
      · simp only [k2d_tau0_apply, k45_commS_add s δ ha₂ hb, map_add]
      · simp only [k2d_tau0_apply, k45_smulLeft_add ha₃ hb, add_apply, map_add]
    · intro b hb X φ
      refine ⟨?_, ?_, ?_⟩
      · simp only [k2d_tau1_apply, k45_smulLeft_add ha₁ hb, add_apply]
      · simp only [k2d_tau1_apply, k45_commS_add s δ ha₂ hb, map_add]
      · simp only [k2d_tau1_apply, k45_smulLeft_add ha₃ hb, add_apply, map_add]
    · intro c φ
      rw [k2d_tau0_apply, k45_commS_const, map_zero]
  · -- (d): 40(b) for `v = e` with `∂_e a_i = 0`, and 40(c)
    intro δ hδ hi₁ hi₂ hi₃ φ
    obtain ⟨-, ⟨-, -, -, -, -, -, hinv⟩, hc, -⟩ := lem_18_27_40 S hs0 hs1 hδ
    have h0 : (fun y => fderiv ℝ a₂ y S.e) = fun _ => (0 : ℂ) := funext hi₂.fderiv_apply_self
    simp only [k2d_tau0_apply]
    rw [hinv a₁ hi₁, hc a₂ ha₂, h0, hinv a₃ hi₃, k45_commS_const, add_zero]
  · -- (e): 40(d) three times
    intro δ hδ η hη φ hφ
    have h40d := (lem_18_27_40 S hs0 hs1 hδ).2.2.2.1
    have h3 := ((h40d p η φ hφ).2 a₃ ha₃).1
    have h2 := ((h40d p η _ h3).2 a₂ ha₂).2
    exact ((h40d p η _ h2).2 a₁ ha₁).1

end CConvexGromov.Paper
