import CConvexGromov.Cited.HormanderExhaustion
import CConvexGromov.Paper.S18.Thm_18_29

/-!
# Connection certificate

This file compiles exactly when `CConvexGromov.Paper.thm_18_29` has the type of the axiom `CConvexGromov.Cited.hormander_smooth_pseudoconvex_exhaustion`.
When the target is proved, the main project replaces the axiom by this theorem.
If universe levels make the `example` fail, state the type explicitly instead; never change the target.
-/

example : type_of% @CConvexGromov.Cited.hormander_smooth_pseudoconvex_exhaustion := @CConvexGromov.Paper.thm_18_29
