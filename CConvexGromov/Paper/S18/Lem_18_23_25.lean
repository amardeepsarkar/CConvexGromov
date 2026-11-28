import CConvexGromov.Standard.Mkh.PartFTang

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov.Standard.Mkh MeasureTheory Filter Topology
open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- `[lem:R-tangential-smoothing]` The tangential mollifier gains tangential derivatives: for
`v ∈ L²` and `w ⟂ e`, `D_w (J v) (y) = ∫ v(y - Pτ) (D_w η)(τ) dτ` weakly, with
`‖D_w (J v)‖₂ ≤ ‖D_w η‖₁ ‖v‖₂`. -/
theorem lem_18_23_25 (e : E) (he : ‖e‖ = 1) (φ : ContDiffBump (0 : E)) (w : E)
    (hw : inner ℝ w e = 0) (v : E → ℂ) (hv : MemLp v 2 volume) :
    HasWeakDeriv w (tmoll e φ v)
      (tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ w) v) ∧
    eLpNorm (tavg (tproj e) (fun τ => fderiv ℝ (φ.normed volume) τ w) v) 2 volume ≤
      ENNReal.ofReal (∫ τ, |fderiv ℝ (φ.normed volume) τ w|) * eLpNorm v 2 volume :=
  ⟨hasWeakDeriv_tmoll_tangential φ he hw hv, (eLpNorm_tavg_dnormed_le φ e w hv).2⟩

end CConvexGromov.Paper
