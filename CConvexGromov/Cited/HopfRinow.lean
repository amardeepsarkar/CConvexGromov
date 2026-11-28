import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Standard.HopfRinow

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Cited

open CConvexGromov

/-- [cite:hopf-rinow] Hopf–Rinow–Cohn-Vossen (Bridson–Haefliger 1999, Prop. I.3.7;
blueprint Theorem `cite:hopf-rinow`), now proved in
`CConvexGromov.Standard.HopfRinow` with zero custom axioms: a proper metric space (`IsProperFor`,
bundling `InducesTopologyOn`) with approximate midpoints is geodesic. Used in Lemma 2.4. -/
theorem hopfRinow {α : Type*} [TopologicalSpace α] (S : Set α) (d : α → α → ℝ)
    (hm : IsMetricOn d S) (hmid : HasApproxMidpoints d S) (hp : IsProperFor d S) :
    IsGeodesicFor d S :=
  Standard.hopfRinow S d hm hmid hp

end CConvexGromov.Cited
