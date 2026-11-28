import CConvexGromov.Cited.Dangelo
import CConvexGromov.Paper.S18.Thm_18_10

/-!
# Connection certificate

This file compiles exactly when `CConvexGromov.Paper.thm_18_10` has the type of the axiom `CConvexGromov.Cited.definingFunction_order_independent`.
When the target is proved, the main project replaces the axiom by this theorem.
If universe levels make the `example` fail, state the type explicitly instead; never change the target.
-/

example : type_of% @CConvexGromov.Cited.definingFunction_order_independent := @CConvexGromov.Paper.thm_18_10
