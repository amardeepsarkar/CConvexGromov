import CConvexGromov.Cited.BergmanReproducing
import CConvexGromov.Paper.S18.Thm_18_31

/-!
# Connection certificate

This file compiles exactly when `CConvexGromov.Paper.thm_18_31` has the type of the axiom `CConvexGromov.Cited.bergmanKernel_reproducing`.
When the target is proved, the main project replaces the axiom by this theorem.
If universe levels make the `example` fail, state the type explicitly instead; never change the target.
-/

example : type_of% @CConvexGromov.Cited.bergmanKernel_reproducing := @CConvexGromov.Paper.thm_18_31
