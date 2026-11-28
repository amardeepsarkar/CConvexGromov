import CConvexGromov.Standard.BergmanReproducing.Space
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# Smoothness of the kernel vector `z ↦ kv μ D z`

The evaluation map `z ↦ evCLM μ D z` is holomorphic into the dual of `holSubmodule μ D`
(`evCLM_differentiableAt`), hence smooth in finite dimension. Composing with the conjugate-linear
Riesz isometry (`rieszR`, a real-linear continuous map) gives that `kv μ D` is real-smooth with
"anti-holomorphic" derivative `dkv μ D z`.
-/

namespace CConvexGromov.Standard.BergmanReproducing

open MeasureTheory Metric Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ContDiff

section Riesz

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The inverse Riesz isometry `H* → H` as a real-linear continuous map. -/
noncomputable def rieszR : StrongDual ℂ H →L[ℝ] H where
  toFun := (InnerProductSpace.toDual ℂ H).symm
  map_add' := map_add _
  map_smul' := fun c φ => by
    simp only [RingHom.id_apply]
    rw [← Complex.coe_smul c φ, LinearIsometryEquiv.map_smulₛₗ]
    simp
  cont := (InnerProductSpace.toDual ℂ H).symm.continuous

variable {H}

lemma inner_rieszR (φ : StrongDual ℂ H) (x : H) : ⟪rieszR H φ, x⟫_ℂ = φ x :=
  InnerProductSpace.toDual_symm_apply

lemma rieszR_I_smul (φ : StrongDual ℂ H) :
    rieszR H (Complex.I • φ) = -(Complex.I • rieszR H φ) := by
  show (InnerProductSpace.toDual ℂ H).symm (Complex.I • φ) =
    -(Complex.I • (InnerProductSpace.toDual ℂ H).symm φ)
  rw [LinearIsometryEquiv.map_smulₛₗ]
  simp

section comp

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [NormedSpace ℝ V]
  [IsScalarTower ℝ ℂ V]

lemma hasFDerivAt_rieszR_comp {T : V → StrongDual ℂ H} {T' : V →L[ℂ] StrongDual ℂ H} {z : V}
    (h : HasFDerivAt T T' z) :
    HasFDerivAt (𝕜 := ℝ) (fun x => rieszR H (T x))
      ((rieszR H).comp (T'.restrictScalars ℝ)) z :=
  (rieszR H).hasFDerivAt.comp z (h.restrictScalars ℝ)

/-- `rieszR ∘ L` for a complex-linear `L : V → H*`, as a real-linear map `V → H`. -/
noncomputable def rieszComp (L : V →L[ℂ] StrongDual ℂ H) : V →L[ℝ] H :=
  (rieszR H).comp (L.restrictScalars ℝ)

lemma rieszComp_apply (L : V →L[ℂ] StrongDual ℂ H) (h : V) : rieszComp L h = rieszR H (L h) :=
  rfl

lemma rieszComp_I_smul (L : V →L[ℂ] StrongDual ℂ H) (h : V) :
    rieszComp L (Complex.I • h) = -(Complex.I • rieszComp L h) := by
  rw [rieszComp_apply, rieszComp_apply, map_smul]
  exact rieszR_I_smul _

lemma contDiffOn_rieszR_comp {T : V → StrongDual ℂ H} {s : Set V} {n : WithTop ℕ∞}
    (h : ContDiffOn ℂ n T s) : ContDiffOn ℝ n (fun x => rieszR H (T x)) s :=
  (rieszR H).contDiff.comp_contDiffOn (h.restrict_scalars ℝ)

end comp

end Riesz

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [MeasurableSpace V] [BorelSpace V]
  [NormedSpace ℝ V] [IsScalarTower ℝ ℂ V]
  {μ : Measure V} {D : Set V} [μ.IsOpenPosMeasure]

/-- Evaluation is holomorphic into the dual, with derivative "evaluation of the derivative". -/
lemma evCLM_differentiableAt (hD : IsOpen D) (hB : HolL2Bound μ D) {z : V} (hz : z ∈ D) :
    DifferentiableAt ℂ (evCLM μ D) z ∧
      ∀ (h : V) (g : holSubmodule μ D), fderiv ℂ (evCLM μ D) z h g = fderiv ℂ (rep g) z h := by
  obtain ⟨r, hr, C, hC0, hsub, hC⟩ := exists_ball_norm_rep_le hB hz
  have hEq : ∀ g : holSubmodule μ D, EqOn (fun x => evCLM μ D x g) (rep g) (ball z r) :=
    fun g x hx => evCLM_apply hD hB (hsub hx) g
  obtain ⟨h1, h2⟩ := differentiableAt_clm_of_apply (T := evCLM μ D) (x := z) (M := C) hr
    (fun g => ((rep_differentiableOn g).mono hsub).congr (hEq g))
    (fun x hx => ContinuousLinearMap.opNorm_le_bound _ hC0 fun g => by
      rw [evCLM_apply hD hB (hsub hx)]; exact hC g x hx)
  refine ⟨h1, fun h g => ?_⟩
  rw [h2, Filter.EventuallyEq.fderiv_eq ((hEq g).eventuallyEq_of_mem (ball_mem_nhds z hr))]

lemma evCLM_differentiableOn (hD : IsOpen D) (hB : HolL2Bound μ D) :
    DifferentiableOn ℂ (evCLM μ D) D := fun _ hz =>
  (evCLM_differentiableAt hD hB hz).1.differentiableWithinAt

variable [CompleteSpace (holSubmodule μ D)]

/-- The real derivative of `kv μ D` at `z`. -/
noncomputable def dkv (μ : Measure V) (D : Set V) [CompleteSpace (holSubmodule μ D)] (z : V) :=
  rieszComp (H := holSubmodule μ D) (fderiv ℂ (evCLM μ D) z)

/-- The real derivative of `x ↦ dkv μ D x v` at `z`. -/
noncomputable def d2kv (μ : Measure V) (D : Set V) [CompleteSpace (holSubmodule μ D)] (z v : V) :=
  rieszComp (H := holSubmodule μ D) (fderiv ℂ (fun x => fderiv ℂ (evCLM μ D) x v) z)

lemma hasFDerivAt_kv (hD : IsOpen D) (hB : HolL2Bound μ D) {z : V} (hz : z ∈ D) :
    HasFDerivAt (𝕜 := ℝ) (kv μ D) (dkv μ D z) z :=
  hasFDerivAt_rieszR_comp (H := holSubmodule μ D) (T := evCLM μ D)
    (evCLM_differentiableAt hD hB hz).1.hasFDerivAt

lemma dkv_I_smul (z h : V) : dkv μ D z (Complex.I • h) = -(Complex.I • dkv μ D z h) :=
  rieszComp_I_smul _ h

lemma d2kv_I_smul (z v h : V) : d2kv μ D z v (Complex.I • h) = -(Complex.I • d2kv μ D z v h) :=
  rieszComp_I_smul _ h

lemma inner_dkv (hD : IsOpen D) (hB : HolL2Bound μ D) {z : V} (hz : z ∈ D) (h : V)
    (g : holSubmodule μ D) : ⟪dkv μ D z h, g⟫_ℂ = fderiv ℂ (rep g) z h := by
  show ⟪rieszR (holSubmodule μ D) (fderiv ℂ (evCLM μ D) z h), g⟫_ℂ = _
  rw [inner_rieszR, (evCLM_differentiableAt hD hB hz).2]

lemma hasFDerivAt_dkv_apply (hD : IsOpen D) (hB : HolL2Bound μ D) {z : V} (hz : z ∈ D) (v : V) :
    HasFDerivAt (𝕜 := ℝ) (fun x => dkv μ D x v) (d2kv μ D z v) z := by
  have hE : DifferentiableOn ℂ (evCLM μ D) D := evCLM_differentiableOn hD hB
  have hG := (differentiableOn_fderiv_apply (F := holSubmodule μ D →L[ℂ] ℂ) (f := evCLM μ D)
    hD hE v).differentiableAt (hD.mem_nhds hz)
  exact hasFDerivAt_rieszR_comp (H := holSubmodule μ D)
    (T := fun x => fderiv ℂ (evCLM μ D) x v) hG.hasFDerivAt

lemma contDiffOn_kv [FiniteDimensional ℂ V] (hD : IsOpen D) (hB : HolL2Bound μ D) :
    ContDiffOn ℝ ∞ (kv μ D) D :=
  contDiffOn_rieszR_comp (H := holSubmodule μ D) (T := evCLM μ D)
    (contDiffOn_infty_of_differentiableOn (F := holSubmodule μ D →L[ℂ] ℂ) (f := evCLM μ D) hD
      (evCLM_differentiableOn hD hB))

end CConvexGromov.Standard.BergmanReproducing

