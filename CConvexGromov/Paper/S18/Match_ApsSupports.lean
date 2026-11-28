import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Paper.S18.Thm_18_19

/-!
# Connection certificate

This file compiles exactly when `CConvexGromov.Paper.thm_18_19` has the type of the axiom `CConvexGromov.Cited.cconvex_hasComplexSupports`.
When the target is proved, the main project replaces the axiom by this theorem.
If universe levels make the `example` fail, state the type explicitly instead; never change the target.
-/

example : type_of% @CConvexGromov.Cited.cconvex_hasComplexSupports := @CConvexGromov.Paper.thm_18_19
