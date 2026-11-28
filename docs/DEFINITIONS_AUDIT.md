# Auditing the Definitions

In any formalization checked by the Lean 4 kernel, **proof validity is guaranteed by the kernel** (and can be replayed independently with `lake env leanchecker --fresh CConvexGromov`). The essential mathematical step for a human referee is therefore checking that the **definitions** appearing in the headline theorem statements faithfully capture the standard mathematical objects of:

> Amar Deep Sarkar, *Gromov hyperbolicity, finite type, and subellipticity on $\mathbb{C}$-convex domains*, [arXiv:2610.10445](https://arxiv.org/abs/2610.10445) (2026).

This guide indexes the core definitions in the statement closure of `CConvexGromov.Paper.thm_1_1`, `thm_1_4`, `thm_1_5`, and `thm_1_6`, along with the non-vacuity test suite in `CConvexGromov/Sanity/`.

---

## 1. Ambient Space, Domains, and $\mathbb{C}$-Convexity

- **`CConvexGromov.Cn n`** ([`CConvexGromov/Foundations/Basic.lean`](../CConvexGromov/Foundations/Basic.lean)): models $\mathbb{C}^n$ as `EuclideanSpace ℂ (Fin n)` with the standard Hermitian inner product and Euclidean norm.
- **`CConvexGromov.bdist D z`** ([`CConvexGromov/Foundations/Basic.lean`](../CConvexGromov/Foundations/Basic.lean)): boundary distance $\delta_D(z) = \operatorname{dist}(z, \partial D)$ (with logarithmic factor `ell t = Real.log (Real.exp 1 + t⁻¹)` and truncated collar distance `truncBdist`).
- **`CConvexGromov.IsDomain D`** ([`CConvexGromov/Foundations/Basic.lean`](../CConvexGromov/Foundations/Basic.lean)): open, connected, nonempty subset of $\mathbb{C}^n$.
- **`CConvexGromov.IsCConvex Ω`** ([`CConvexGromov/Foundations/CConvex.lean`](../CConvexGromov/Foundations/CConvex.lean)): domain $\Omega \subset \mathbb{C}^n$ whose intersection with every complex affine line $\ell(a, v) = \{a + \zeta v : \zeta \in \mathbb{C}\}$ is connected and simply connected (`lineSlice`).
- **`CConvexGromov.dirRadius D z v` & `IsMCConvex m D`** ([`Basic.lean`](../CConvexGromov/Foundations/Basic.lean), [`CConvex.lean`](../CConvexGromov/Foundations/CConvex.lean)): directional boundary distance $r_D(z; v) = \operatorname{dist}(0, (\text{lineSlice } D\,z\,(v/\|v\|))^c)$, directional power bound `DirPowerBound m D` ($r_D(z; v) \le C_0 \delta_D(z)^{1/m}$ near $\partial D$), and $m$-$\mathbb{C}$-convexity `IsMCConvex m D` ($m > 0$, bounded, $\mathbb{C}$-convex, `DirPowerBound m D`).
- **`CConvexGromov.HasSmoothBoundary Ω` & `HasLipschitzBoundary Ω`** ([`CConvexGromov/Foundations/Domains.lean`](../CConvexGromov/Foundations/Domains.lean)): local $C^\infty$ defining functions (`IsLocalDefiningFunction ⊤`) with non-vanishing gradient at every $p \in \partial\Omega$, and local $K$-Lipschitz boundary graph charts (`IsLipschitzBoundaryChart`) with admissible frames (`IsAdmissibleFrame`).

---

## 2. Invariant Metrics and Gromov Hyperbolicity

- **`CConvexGromov.kobayashiRoyden Ω z v` & `kobayashiDist Ω z w`** ([`CConvexGromov/Foundations/Kobayashi.lean`](../CConvexGromov/Foundations/Kobayashi.lean)): infinitesimal Kobayashi–Royden metric $\kappa_\Omega(z; v)$ defined via holomorphic discs $f : \mathbb{D} \to \Omega$ with $f(0) = z$ and $f'(0) \parallel v$, and the integrated Kobayashi distance $k_\Omega(z, w) = \text{integratedDist } \Omega\, \kappa_\Omega\, z\, w$ over piecewise-$C^1$ / Lipschitz admissible curves (`IsAdmissibleCurve`, `gaugeLength`).
- **`CConvexGromov.caratheodoryReiffen`, `bergmanKernelDiag`, `bergmanMetric`, `bergmanDist`** ([`Kobayashi.lean`](../CConvexGromov/Foundations/Kobayashi.lean), [`Bergman.lean`](../CConvexGromov/Foundations/Bergman.lean)): Carathéodory–Reiffen metric $\gamma_\Omega$, Bergman kernel diagonal $K_D(z)$, Bergman metric $\beta_D(z; v)$, and integrated Bergman distance $d_{B,D}$.
- **`CConvexGromov.IsGromovHyperbolicFor d S`** ([`CConvexGromov/Foundations/MetricGeometry.lean`](../CConvexGromov/Foundations/MetricGeometry.lean)): requires $(S, d)$ to be a geodesic metric space (`IsMetricOn`, `IsGeodesicFor`) admitting a uniform $\delta_0 \ge 0$ such that every geodesic triangle is $\delta_0$-thin (equivalently Gromov four-point $\delta$-hyperbolic). Properness (`IsProperFor`) explicitly requires `InducesTopologyOn d S` so closed $d$-ball compactness in the subspace topology implies completeness and geodesicness.

---

## 3. D'Angelo Finite Type

- **`CConvexGromov.realVanishingOrder`, `contactRatio`, `oneTypeWith`, `oneType`** ([`CConvexGromov/Foundations/FiniteType.lean`](../CConvexGromov/Foundations/FiniteType.lean)): for a nonconstant holomorphic curve germ $\gamma : (\mathbb{C}, 0) \to (\mathbb{C}^n, p)$ (`IsHolCurveGerm p γ`) and smooth local defining function $\rho$, the contact ratio $\operatorname{ord}_0(\rho \circ \gamma) / \operatorname{ord}_0(\gamma)$; D'Angelo 1-type $\Delta_1(\partial\Omega, p) = \sup_\gamma \operatorname{contactRatio}(\rho, p, \gamma)$ (proved defining-function independent in [`CConvexGromov/Cited/Dangelo.lean`](../CConvexGromov/Cited/Dangelo.lean)).
- **`CConvexGromov.IsFiniteType Ω` & `maxType Ω`** ([`FiniteType.lean`](../CConvexGromov/Foundations/FiniteType.lean)): finiteness of $\Delta_1(\partial\Omega, p) < \infty$ at every $p \in \partial\Omega$ and global supremum $M = \sup_{p \in \partial\Omega} \Delta_1(\partial\Omega, p)$.

---

## 4. Sobolev Spaces, $\bar\partial$-Complex, and $\bar\partial$-Neumann Operator

- **`CConvexGromov.L2Form n q`, `SupportedIn D u`** ([`CConvexGromov/Foundations/Sobolev.lean`](../CConvexGromov/Foundations/Sobolev.lean)): $(0,q)$-forms modeled as `PiLp 2` over strictly ordered multi-indices `MultiIdx n q` with values in `L2Fn n = Lp (α := Cn n) ℂ 2`, supported a.e. inside $D$.
- **`CConvexGromov.sobolevNormSq s b u` & `restrSobolevNormSq D s u`** ([`Sobolev.lean`](../CConvexGromov/Foundations/Sobolev.lean)): Fourier-weighted logarithmic Sobolev squared norm $\int_{\mathbb{R}^{2n}} (1 + |\xi|^2)^s [\log(e + |\xi|)]^{2b} |\widehat{u}(\xi)|^2\,d\xi$ for zero-extended forms, and restriction Sobolev squared norm $\inf \{ \|v\|_{H^s(\mathbb{R}^{2n})}^2 : v|_D = u \}$.
- **`CConvexGromov.IsDbar`, `IsDbarStar`, `InV`, `Qform`** ([`CConvexGromov/Foundations/DbarComplex.lean`](../CConvexGromov/Foundations/DbarComplex.lean)): weak distributional $\bar\partial$, Hilbert-space adjoint $\bar\partial^*$ (encoding the $\bar\partial$-Neumann boundary condition via test forms without compact support restriction), variational domain $\mathcal{V}_{q+1}(D) = \operatorname{Dom}(\bar\partial) \cap \operatorname{Dom}(\bar\partial^*)$ (`InV D`), and energy quadratic form $Q_D(u) = \|\bar\partial u\|^2 + \|\bar\partial^* u\|^2$ (`Qform D u`).
- **`CConvexGromov.ZeroExtensionEstimate`, `SubellipticEstimate`** ([`DbarComplex.lean`](../CConvexGromov/Foundations/DbarComplex.lean)): zero-extension estimate $\|E_0 u\|^2_{H^{s,-b}(\mathbb{R}^{2n})} \le C Q_D(u)$ and subelliptic estimate $\|u\|^2_{H^s(D)} \le C (Q_D(u) + \|u\|^2_{L^2(D)})$ on $\mathcal{V}_{q+1}(D)$.
- **`CConvexGromov.IsPseudoconvex`, `HessGeOn`, `essOsc`** ([`CConvexGromov/Foundations/Pluripotential.lean`](../CConvexGromov/Foundations/Pluripotential.lean)): continuous plurisubharmonic exhaustion (`IsContinuousPSH`), distributional $q$-Hessian lower bound $\mathcal{L}_{q+1}(\lambda) \ge a$ (`HessGeOn`), and essential oscillation $\operatorname{osc}_D \lambda$.
- **`CConvexGromov.dbarNeumannOp`, `canonicalSolOp`, `IsCompactOp`, `eigenvalueSeq`, `InSchattenClass`** ([`CConvexGromov/Foundations/Spectral.lean`](../CConvexGromov/Foundations/Spectral.lean)): the $\bar\partial$-Neumann operator $N_{q+1}$, canonical solution operator $S_{q+1} = \bar\partial^* N_{q+1}$ (each vanishing on `(SupportedIn D)ᗮ` and proved unique in [`Foundations/API/Spectral.lean`](../CConvexGromov/Foundations/API/Spectral.lean)), compactness, min-max singular values / eigenvalues, and Schatten $p$-classes $\mathfrak{S}_p$.

---

## 5. Non-Vacuity & Sanity Checks (`CConvexGromov/Sanity/`)

To verify that definitions are non-vacuous and match exact classical values on concrete domains, [`CConvexGromov/Sanity/`](../CConvexGromov/Sanity/) provides compiled witness proofs on the Euclidean unit ball $\mathbb{B}^n$ and unit disc $\mathbb{D}$:

- [`CConvexGromov/Sanity/Ball.lean`](../CConvexGromov/Sanity/Ball.lean): $\mathbb{B}^n$ is a bounded $\mathbb{C}$-convex domain (`ball_isDomain`, `ball_isBounded`, `ball_isCConvex`) with $\partial\mathbb{B}^n = S^{2n-1}$, exact boundary distance $\delta_{\mathbb{B}^n}(z) = 1 - \|z\|$, and exact disc directional radius $r_{\mathbb{D}}(z; v) = 1 - |z|$.
- [`CConvexGromov/Sanity/BallType.lean`](../CConvexGromov/Sanity/BallType.lean): $\mathbb{B}^n$ has smooth boundary (`ball_hasSmoothBoundary`), exact D'Angelo 1-type $\Delta_1(\partial\mathbb{B}^n, p) = 2$ for $n \ge 2$ (`ball_oneType`, `ball_maxType`), $\Delta_1(\partial\mathbb{D}, p) = 1$ (`disc_oneType`), and finite type (`ball_isFiniteType`).
- [`CConvexGromov/Sanity/Disc.lean`](../CConvexGromov/Sanity/Disc.lean): exact Poincaré–Kobayashi–Royden metric $\kappa_{\mathbb{D}}(z; v) = |v| / (1 - |z|^2)$ (`disc_kobayashiRoyden`) and exact integrated Kobayashi distance $k_{\mathbb{D}}(0, z) = \operatorname{artanh}|z|$ (`disc_kobayashiDist`).
- [`CConvexGromov/Foundations/API/Bergman.lean`](../CConvexGromov/Foundations/API/Bergman.lean): exact Bergman kernel diagonal $K_{\mathbb{D}}(z) = 1 / (\pi (1 - |z|^2)^2)$ on the unit disc (`bergmanKernelDiag_unitDisc`).
