import CConvexGromov.Standard.ApsSupports.LogVariation
import Mathlib.Analysis.Complex.BranchLogRoot

namespace CConvexGromov.Paper

open CConvexGromov.Standard.ApsSupports

/-- Part (1): If `L` is any continuous logarithm along `γ`, then `logVar γ = L 1 - L 0`. -/
private lemma lem_18_19_1_part1 :
    ∀ {a b : CStar} (γ : Path a b) (L : unitInterval → ℂ),
      Continuous L → (∀ t : unitInterval, Complex.exp (L t) = (γ t).1) →
      logVar γ = L 1 - L 0 := by
  intro a b γ L hL_cont hL_exp
  set L' : C(unitInterval, ℂ) :=
    ⟨fun t => L t - L 0 + Complex.log a.1, by fun_prop⟩
  have h_base : γ.toContinuousMap 0 = expCStar (Complex.log a.1) := by
    change γ 0 = expCStar (Complex.log a.1)
    rw [γ.source]
    exact Subtype.ext (Complex.exp_log a.2).symm
  -- L' lifts γ through exp
  have hL'_comp : (fun z : ℂ => (⟨Complex.exp z, Complex.exp_ne_zero z⟩ : CStar)) ∘ L' =
      γ.toContinuousMap := by
    funext t
    apply Subtype.ext
    simp only [Function.comp, L', ContinuousMap.coe_mk, Complex.exp_add, Complex.exp_sub]
    rw [hL_exp t, hL_exp 0, Complex.exp_log a.2]
    have h_src : (γ 0).1 = a.1 := congr_arg Subtype.val γ.source
    rw [h_src, div_mul_cancel₀ (γ t).1 a.2]
    rfl
  have hL'_zero : L' 0 = Complex.log a.1 := by simp [L']
  have hL'_eq : L' = logLift γ := by
    show L' = Complex.isCoveringMap_exp.liftPath γ.toContinuousMap (Complex.log a.1) h_base
    exact (Complex.isCoveringMap_exp.eq_liftPath_iff' h_base).mpr ⟨hL'_comp, hL'_zero⟩
  unfold logVar
  have h1 : logLift γ 1 = L 1 - L 0 + Complex.log a.1 := by
    rw [← hL'_eq]; rfl
  have h0 : logLift γ 0 = Complex.log a.1 := by
    rw [← hL'_eq]; simp [L']
  rw [h1, h0]
  ring

/-- Part (2): `logVar γ.symm = -logVar γ`. -/
private lemma lem_18_19_1_part2 :
    ∀ {a b : CStar} (γ : Path a b), logVar γ.symm = -logVar γ := by
  intro a b γ
  have h1 := lem_18_19_1_part1 γ.symm (fun t => logLift γ (unitInterval.symm t))
    ((logLift γ).continuous.comp unitInterval.continuous_symm)
    (fun t => exp_logLift γ (unitInterval.symm t))
  rw [h1]
  simp [unitInterval.symm_zero, unitInterval.symm_one]
  unfold logVar
  ring

/-- Part (3): Subsquare vanishing. -/
private lemma lem_18_19_1_part3 :
    ∀ {U : Set ℂ}, IsOpen U → SimplyConnectedSpace U → (0 : ℂ) ∉ U →
      ∀ {a b c d : CStar} (h₀ : Path a b) (u₁ : Path b c) (h₁ : Path d c) (u₀ : Path a d),
        (∀ t, (h₀ t).1 ∈ U) → (∀ t, (u₁ t).1 ∈ U) →
        (∀ t, (h₁ t).1 ∈ U) → (∀ t, (u₀ t).1 ∈ U) →
        logVar h₀ + logVar u₁ - logVar h₁ - logVar u₀ = 0 := by
  intro U hU_open hU_sc h0U a b c d h₀ u₁ h₁ u₀ hh₀ hu₁ hh₁ hu₀
  have hU_nz : (0 : ℂ) ∉ id '' U := by simp [h0U]
  obtain ⟨f, hf_cont, hf_exp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp (hU_sc : IsSimplyConnected U) hU_open
      continuousOn_id hU_nz
  have apply_part1 : ∀ {p q : CStar} (γ : Path p q),
      (∀ t, (γ t).1 ∈ U) →
      logVar γ = f (γ 1).1 - f (γ 0).1 := by
    intro p q γ hγ
    apply lem_18_19_1_part1 γ (fun t => f (γ t).1)
    · exact hf_cont.comp_continuous
        (Continuous.subtype_val γ.continuous_toFun) hγ
    · intro t
      have := hf_exp (hγ t)
      simp [Function.comp] at this
      exact this
  rw [apply_part1 h₀ hh₀, apply_part1 u₁ hu₁, apply_part1 h₁ hh₁, apply_part1 u₀ hu₀]
  simp only [h₀.source, h₀.target, u₁.source, u₁.target,
             h₁.source, h₁.target, u₀.source, u₀.target]
  ring

/-- `[lem:R-path-log-variation]` Properties of logarithmic variation `logVar` in `ℂ \ {0}`:
(1) agreement with any continuous logarithm branch `L` along a path; (2) negation under path
reversal; (3) zero counterclockwise circulation around any four-edge subsquare whose edges lie
inside an open simply connected subset `U ⊆ ℂ \ {0}`. -/
lemma lem_18_19_1 :
    (∀ {a b : CStar} (γ : Path a b) (L : unitInterval → ℂ),
      Continuous L → (∀ t : unitInterval, Complex.exp (L t) = (γ t).1) →
      logVar γ = L 1 - L 0) ∧
    (∀ {a b : CStar} (γ : Path a b), logVar γ.symm = -logVar γ) ∧
    (∀ {U : Set ℂ}, IsOpen U → SimplyConnectedSpace U → (0 : ℂ) ∉ U →
      ∀ {a b c d : CStar} (h₀ : Path a b) (u₁ : Path b c) (h₁ : Path d c) (u₀ : Path a d),
        (∀ t, (h₀ t).1 ∈ U) → (∀ t, (u₁ t).1 ∈ U) →
        (∀ t, (h₁ t).1 ∈ U) → (∀ t, (u₀ t).1 ∈ U) →
        logVar h₀ + logVar u₁ - logVar h₁ - logVar u₀ = 0) := by
  exact ⟨lem_18_19_1_part1, lem_18_19_1_part2, lem_18_19_1_part3⟩

end CConvexGromov.Paper
