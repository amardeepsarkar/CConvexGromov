import CConvexGromov.Standard.KohnNirenberg.Basic
import CConvexGromov.Paper.S08.Lem_8_1

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The canonical solution data is a KN triple, node 18.27.1
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace

/-- For a `∂̄`-closed `f` on a bounded pseudoconvex open set (`n ≥ 1`), `u = N₁ f` and `g = S₁ f`
form a `KNTriple`: `u ∈ 𝒱₁(D)`, `∂̄u = 0`, `∂̄*u = g`, `∂̄g = f`. -/
theorem lem_18_27_1 {n : ℕ} (hn : 1 ≤ n) (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) (f : L2Form n 1) (hf : IsDbarClosed D f) :
    KNTriple D f (dbarNeumannOp D 0 f) (canonicalSolOp D 0 f) := by
  obtain ⟨R, hR⟩ := hb.subset_ball (0 : Cn n)
  obtain ⟨C_R, -, hops⟩ := lem_8_1_operators n R
  obtain ⟨hspec, -, -, -, -⟩ := hops D hR hpc 0 (by omega)
  obtain ⟨hsol, hstar⟩ := hspec f hf.1
  obtain ⟨hdbar, hclosed⟩ := hsol.isDbar_of_isDbarClosed hpc.isOpen hf hstar
  exact ⟨hf, hsol.1, hclosed.2, hstar, hdbar⟩

end CConvexGromov.Paper
