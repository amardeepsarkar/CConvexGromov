import CConvexGromov.Foundations.DbarComplex

/-!
# Eigenvalues, Schatten classes, and the `∂̄`-Neumann and canonical solution operators

Paper, §1.3, §7.1, §8.1, §13, §17:
* `singularValueSeq T j` is the `j`-th singular value (approximation number) `s_j(T)` (`j ≥ 1`)
 of a bounded operator between complex Hilbert spaces, defined by the minimum-error
 characterisation `inf {‖T - R‖ : rank R < j}` (paper, §13, (13.3)).
* `eigenvalueSeq T j` is the `j`-th eigenvalue `μ_j(T)` in nonincreasing order of a compact
 positive operator `T` on a complex Hilbert space.
* `InSchattenClass p T` is membership in the Schatten class `𝔖_p`.
* `dbarNeumannOp D q` is the `∂̄`-Neumann operator `N_{q+1}` on `L²_{(0,q+1)}(D)`, and
 `canonicalSolOp D q` is the canonical solution operator `S_{q+1} = ∂̄* N_{q+1}`.
-/

namespace CConvexGromov

open scoped InnerProductSpace

variable {n : ℕ}

/-- A continuous linear operator between normed spaces is compact if the closure of the
image of the unit ball is compact. -/
def IsCompactOp {E₁ E₂ : Type*} [SeminormedAddCommGroup E₁] [NormedSpace ℂ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℂ E₂] (T : E₁ →L[ℂ] E₂) : Prop :=
  IsCompact (closure (T '' Metric.ball (0 : E₁) 1))

/-- The `j`-th singular value (approximation number) `s_j(T)` of a bounded operator between
complex Hilbert spaces (`j ≥ 1`), defined by the minimum-error characterisation
`inf {‖T - R‖ : rank R < j}` (paper, §13, (13.3)). -/
noncomputable def singularValueSeq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (T : H₁ →L[ℂ] H₂) (j : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ R : H₁ →L[ℂ] H₂,
    FiniteDimensional ℂ (LinearMap.range R.toLinearMap) ∧
    Module.finrank ℂ (LinearMap.range R.toLinearMap) < j ∧ r = ‖T - R‖}

/-- The `j`-th eigenvalue `μ_j(T)` (in nonincreasing order, `j ≥ 1`) of a compact positive
operator `T` on a complex Hilbert space, coinciding with `s_j(T)` (paper, §1.3, §13). -/
noncomputable def eigenvalueSeq {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : H →L[ℂ] H) (j : ℕ) : ℝ :=
  singularValueSeq T j

/-- `[def:spectral]` Membership in the Schatten class `𝔖_p` (`p > 0`): `T` is compact and
`∑_{j ≥ 1} s_j(T)^p < ∞` (paper, §1.3, §13). -/
def InSchattenClass {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂]
    (p : ℝ) (T : H₁ →L[ℂ] H₂) : Prop :=
  IsCompactOp T ∧ Summable (fun j : ℕ => (singularValueSeq T (j + 1)) ^ p)

/-- `u ∈ 𝒱_{q+1}(D)` is the `∂̄`-Neumann solution `N_{q+1} f` for `f ∈ L²_{(0,q+1)}(D)`:
`⟪∂̄u, ∂̄v⟫ + ⟪∂̄*u, ∂̄*v⟫ = ⟪f, v⟫` for all `v ∈ 𝒱_{q+1}(D)` (paper, §1.3, §13). -/
def IsDbarNeumannSol (D : Set (Cn n)) {q : ℕ} (f u : L2Form n (q + 1)) : Prop :=
  InV D u ∧ ∀ (v : L2Form n (q + 1)) (du dv : L2Form n (q + 1 + 1)) (dsu dsv : L2Form n q),
    InV D v → IsDbar D u du → IsDbar D v dv → IsDbarStar D u dsu → IsDbarStar D v dsv →
    ⟪du, dv⟫_ℂ + ⟪dsu, dsv⟫_ℂ = ⟪f, v⟫_ℂ

/-- The `∂̄`-Neumann operator `N_{q+1} : L²_{(0,q+1)}(D) →L[ℂ] L²_{(0,q+1)}(D)` in degree
`q + 1` (paper, §1.3, §7.1, §13). -/
noncomputable def dbarNeumannOp (D : Set (Cn n)) (q : ℕ) :
    L2Form n (q + 1) →L[ℂ] L2Form n (q + 1) :=
  open Classical in
  if h : ∃ N : L2Form n (q + 1) →L[ℂ] L2Form n (q + 1),
      (∀ f, SupportedIn D f → IsDbarNeumannSol D f (N f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → N f = 0)
  then Classical.choose h else 0

/-- The canonical (minimum-norm) solution operator `S_{q+1} = ∂̄* N_{q+1} :
L²_{(0,q+1)}(D) →L[ℂ] L²_{(0,q)}(D)` (paper, §7.1, §8.1, §13, §17). -/
noncomputable def canonicalSolOp (D : Set (Cn n)) (q : ℕ) :
    L2Form n (q + 1) →L[ℂ] L2Form n q :=
  open Classical in
  if h : ∃ S : L2Form n (q + 1) →L[ℂ] L2Form n q,
      (∀ f : L2Form n (q + 1), SupportedIn D f → IsDbarStar D (dbarNeumannOp D q f) (S f)) ∧
      (∀ f, (∀ g, SupportedIn D g → ⟪g, f⟫_ℂ = 0) → S f = 0)
  then Classical.choose h else 0

end CConvexGromov
