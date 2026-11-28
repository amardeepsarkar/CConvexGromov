import CConvexGromov.Paper.S18.Lem_18_31_2

/-!
# Lemma 18.31.3 (`lem:R-closed`)

The Bergman space `A²(D)` of an open set `D ⊆ ℂⁿ` is a closed subspace of `L²(D)`, hence a
Hilbert space. The general statement is `isClosed_holSubmodule` in
`CConvexGromov/Standard/BergmanReproducing/Space.lean`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open CConvexGromov.Standard.BergmanReproducing

/-- [lem:R-closed] The classes in `L²(D)` with a holomorphic representative form a closed
subspace. -/
theorem lem_18_31_3 {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D) :
    IsClosed (holSubmodule (volume : Measure (Cn n)) D :
      Set (Lp ℂ 2 ((volume : Measure (Cn n)).restrict D))) :=
  isClosed_holSubmodule hD (lem_18_31_2 D hD)

/-- The Bergman space of an open set is complete. -/
theorem completeSpace_holSubmodule {n : ℕ} (D : Set (Cn n)) (hD : IsOpen D) :
    CompleteSpace (holSubmodule (volume : Measure (Cn n)) D) :=
  (lem_18_31_3 D hD).completeSpace_coe

end CConvexGromov.Paper

