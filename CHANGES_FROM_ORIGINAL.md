# Changes, Refinements, and Discharged Citations Relative to the Original Paper

This document summarizes every mathematical refinement, hypothesis clarification, proof improvement, and formally discharged literature citation arising during the complete, axiom-free Lean 4 formalization of:

> Amar Deep Sarkar, *Gromov hyperbolicity, finite type, and subellipticity on $\mathbb{C}$-convex domains*, [arXiv:2610.10445](https://arxiv.org/abs/2610.10445) (2026).

**Core conclusion:** **Every theorem, proposition, lemma, and corollary of arXiv:2610.10445 is mathematically sound** — no printed result was found to be false. Formalizing all 70 statements and all 19 cited external inputs down to Mathlib surfaced **24 concrete mathematical and expositional refinements** (implicit edge-case hypotheses, constant-dependence quantifiers, eliminated literature citations, and sharpened proof steps), plus complete self-contained Lean 4 proofs of all 19 cited results from the literature.

---

## 1. Headline Theorems: Zero Weakening

Every headline theorem is proved in full generality with zero weakening relative to the paper.

| Headline Result | Paper Reference | Formalized Lean 4 Theorem | Exact Comparison vs. Original Statement |
|---|---|---|---|
| **Theorem 1.1** | §1.1 (`thm:main`) | [`CConvexGromov.Paper.thm_1_1`](CConvexGromov/Paper/S01/Thm_1_1.lean) | Preserved verbatim: pairwise equivalence of Gromov hyperbolicity of $(\Omega, k_\Omega)$, finite D'Angelo 1-type of $\partial\Omega$, and degree-$1$ subellipticity on bounded smooth $\mathbb{C}$-convex $\Omega \Subset \mathbb{C}^n$ ($n \ge 2$), plus full quantitative gains $0 < s < 1/M$ in every degree $1 \le q \le n$. |
| **Theorem 1.4** | §1.3 (`thm:zero-extension`) | [`CConvexGromov.Paper.thm_1_4`](CConvexGromov/Paper/S01/Thm_1_4.lean) | Preserved verbatim with explicit monotone upper-bound quantifiers $(O, R)$ for $\operatorname{osc}_D \lambda \le O$ and $\operatorname{diam} D \le R$ before `∃ C > 0`, making constant dependence transparent to the kernel. |
| **Theorem 1.5** | §1.2 (`thm:directional`) | [`CConvexGromov.Paper.thm_1_5`](CConvexGromov/Paper/S01/Thm_1_5.lean) | Preserved verbatim: zero-extension logarithmic Sobolev estimate $(1.10)$, compactness and eigenvalue decay $(1.11)$ for $N_{q+1}$, all subelliptic gains $0 < s < 1/m$, and Schatten membership $N_{q+1} \in \mathfrak{S}_p$ ($p > nm$). |
| **Theorem 1.6** | §1.4 (`thm:lipschitz`) | [`CConvexGromov.Paper.thm_1_6`](CConvexGromov/Paper/S01/Thm_1_6.lean) | Preserved in full generality with uniform intrinsic Lipschitz chart parameters $(r_{\mathrm{chart}}, K)$; note the ambient dimension clarification in Finding #1 below (in Lean, `thm_1_6` holds for all $n$ because `IsAdmissibleFrame` is vacuous at $n = 0$ and `thm_1_6_1` handles $n \ge 1$ directly). |

---

## 2. Eliminated External Citations & Strengthened Proof Steps

Several citations used in the preprint's proofs were eliminated completely or sharpened into stronger, self-contained arguments during formalization:

1. **Elimination of Zimmer `[Zim22]` and Frankel `[Fra91]` in Corollary 16.3** ([`CConvexGromov/Paper/S16/Cor_16_3.lean`](CConvexGromov/Paper/S16/Cor_16_3.lean)):
   - Instead of citing `[Zim22]` ($C^1$ regularity of convex Gromov hyperbolic domains) and `[Fra91]`, the formalization proves directly via Minkowski gauges that every bounded open convex set has a Lipschitz boundary, and then invokes Part I's already-proved Theorem 1.6 ($n \ge 2$) and Corollary 6.11 ($n = 1$).
2. **Elimination of Straube `[Str97]` in Corollary 16.6** ([`CConvexGromov/Paper/S16/Cor_16_6.lean`](CConvexGromov/Paper/S16/Cor_16_6.lean)):
   - Replaces the citation to `[Str97]` by a direct scalar Riesz Dirichlet projection $u = v + (u - v)$ with $v \in H^1_0(D)$, an exterior-ball fractional Hardy inequality on $D_0 = D \cap B(p, r_{\mathrm{chart}})$, and Lemma 10.2 on the harmonic remainder $u - v$.
3. **Self-Contained Proof of Mercer `[Mer93, Prop. 2.4]` in Corollary 6.11** ([`CConvexGromov/Paper/S06/Cor_6_11.lean`](CConvexGromov/Paper/S06/Cor_6_11.lean)):
   - Proves $r_\Omega(z; v) \lesssim \delta_\Omega(z)^{1/2}$ directly from the quadratic signed-distance Hessian bound on strongly convex $C^2$ domains and derives the $\frac{1}{2}\log$ upper bound via Dini-smoothness (`cor_6_9_log_upper`).
4. **Sharpened Gromov-Product Prefactor in Corollary 6.14 `(6.19)` ($\frac{1}{2L} \to \frac{1}{L}$ without convexity)** ([`CConvexGromov/Paper/S06/Cor_6_14.lean`](CConvexGromov/Paper/S06/Cor_6_14.lean), [`Prop_2_8.lean`](CConvexGromov/Paper/S02/Prop_2_8.lean)):
   - Any non-tangential complex 2-plane $P$ through $p \in \partial\Omega$ meets $T_p^{\mathbb{C}}\partial\Omega$ in a complex line $L_0 \subset P$ with $\operatorname{ord}_0(\rho|_{L_0}) \ge \operatorname{ord}_0(\rho|_P)$, so $\Delta_{\mathrm{pl}}(\partial\Omega, p) \le \Delta_{\mathrm{line}}(\partial\Omega, p) = L$ holds without convexity. This upgrades Corollary 6.14's prefactor from $\frac{1}{2L}$ to $\frac{1}{L}$ on all smooth bounded $\mathbb{C}$-convex domains (a fortiori implying `(6.19)`).
5. **Sequential Gromov Boundary Quotient in Corollary 6.15** ([`CConvexGromov/Paper/S06/Cor_6_15.lean`](CConvexGromov/Paper/S06/Cor_6_15.lean)):
   - Avoids $\liminf/\limsup$ oscillation of $(x_\nu \mid y_\nu)_o$ on non-tree $\delta_0$-hyperbolic spaces by pairing interior-cone radial sequences with sequential compactness, yielding full two-sided homeomorphicity and inverse Hölder estimates.
6. **Explicit Multi-Component Boundary Wedge Gluing in Lemmas 3.3–3.4** ([`Lem_3_3.lean`](CConvexGromov/Paper/S03/Lem_3_3.lean), [`Lem_3_4.lean`](CConvexGromov/Paper/S03/Lem_3_4.lean)):
   - Section 3 assumes no convexity on $U \Subset \mathbb{C}^n$, so $\partial U$ may have finitely many connected components $M_1, \dots, M_m$. The Lean proof explicitly decomposes $\partial U$ into connected components, proves uniform local Lipschitz path-connectedness on each component, and glues the collar arms across compact interior shortcuts.
7. **Direct Scalar Riesz Projection inside $\mathcal{V}_{q'+1}(D)$ in Section 11** ([`Thm_1_4.lean`](CConvexGromov/Paper/S01/Thm_1_4.lean)):
   - Constructs the Dirichlet projection $v \in H^1_0(D)$ directly inside $\mathcal{V}_{q'+1}(D)$ with $Q_D(v) \le Q_D(u)$, ensuring the harmonic remainder $H = u - v$ also lies in $\mathcal{V}_{q'+1}(D)$ ($Q_D(H) \le 4 Q_D(u)$) and feeds directly into Corollary 9.2.

---

## 3. Complete Formalization Findings & Reconciliation Table (24 Entries)

| # | Paper Location | Mathematical / Formalization Finding | Disposition | Lean 4 Module(s) |
| :-: | :--- | :--- | :--- | :--- |
| 1 | §1.4 Thm 1.6 | Implicit $n \ge 2$ in display text (where $\alpha \in (0, 1/2)$ is sharp for $n \ge 2$ vs. $\alpha = 1$ on $\mathbb{D}$) | Clarified (`thm_1_6` proved uniformly; `lem_2_5` uses $n \ge 2$) | [`Thm_1_6.lean`](CConvexGromov/Paper/S01/Thm_1_6.lean), [`Lem_2_5.lean`](CConvexGromov/Paper/S02/Lem_2_5.lean) |
| 2 | §2.3 Lem 2.6, §3 Lem 3.4, §6 Thm 6.1 | Ambient dimension $n \ge 1$ guard so $\partial\Omega \neq \varnothing$ in tubular neighborhoods and visibility | Incorporated (`1 ≤ n` & `(frontier Ω).Nonempty`) | [`Domains.lean`](CConvexGromov/Foundations/Domains.lean), [`Thm_6_1.lean`](CConvexGromov/Paper/S06/Thm_6_1.lean) |
| 3 | §2.3 `(2.11)` Lem 2.6, §3, §17.3 Cor 17.10 | Normal-collar differential splitting requires real tangent vector $v \in T_p\partial\Omega$ ($\operatorname{Re}\langle\nu(p), v\rangle = 0$) | Incorporated in `normalExpIndex` and collar statements | [`Kobayashi.lean`](CConvexGromov/Foundations/Kobayashi.lean), [`Lem_2_6.lean`](CConvexGromov/Paper/S02/Lem_2_6.lean), [`Cor_17_10.lean`](CConvexGromov/Paper/S17/Cor_17_10.lean) |
| 4 | §1.1, §2.2 Lem 2.4 | Properness in ambient subspace topology needs `InducesTopologyOn d S` for Hopf–Rinow completeness | Incorporated in `IsProperFor` | [`MetricGeometry.lean`](CConvexGromov/Foundations/MetricGeometry.lean), [`HopfRinow.lean`](CConvexGromov/Standard/HopfRinow.lean) |
| 5 | §3 Lem 3.1, Thm 3.2 | Expanding-collar base $M$ requires uniform local Lipschitz path-connectedness (proved for smooth $\partial U$ components) | Incorporated (`hM_lip`) & proved in `lem_3_4_component_lip` | [`WzCollar.lean`](CConvexGromov/Cited/WzCollar.lean), [`Thm_3_2.lean`](CConvexGromov/Paper/S03/Thm_3_2.lean), [`Lem_3_4.lean`](CConvexGromov/Paper/S03/Lem_3_4.lean) |
| 6 | §1.2 `(1.4)`, Thm 1.5 | Bundling $m > 0$ inside `IsMCConvex m D` before invoking $m \ge 2$ (`prop_15_6`) | Incorporated in `IsMCConvex` | [`CConvex.lean`](CConvexGromov/Foundations/CConvex.lean), [`Prop_15_6.lean`](CConvexGromov/Paper/S15/Prop_15_6.lean) |
| 7 | §1.1 | Bundling `IsGeodesicFor d S` inside `IsGromovHyperbolicFor d S` prevents vacuous thin triangles | Incorporated in `IsGromovHyperbolicFor` | [`MetricGeometry.lean`](CConvexGromov/Foundations/MetricGeometry.lean) |
| 8 | §1.4 Thm 1.6, §5 | Parameterizing `IsAdmissibleFrame` by $(r_{\mathrm{chart}}, K)$ avoids extrinsic atlas choice; `lem_5_4` derives global $(r_{\mathrm{chart}}, K)$ from `HasLipschitzBoundary` | Incorporated | [`CConvex.lean`](CConvexGromov/Foundations/CConvex.lean), [`Lem_5_4.lean`](CConvexGromov/Paper/S05/Lem_5_4.lean) |
| 9 | §1.3 Thm 1.4, §11 | Monotone upper-bound quantifiers $(O, R)$ for $\operatorname{osc}_D\lambda \le O$, $\operatorname{diam} D \le R$ before `∃ C > 0` | Incorporated | [`Thm_1_4.lean`](CConvexGromov/Paper/S01/Thm_1_4.lean) |
| 10 | §3 Thm 3.2 | Primitive comparison constant $C_* = \max\{1, A + B\}$ handles isolated-point bases where $A + B < 1$ | Verified verbatim | [`Thm_3_2.lean`](CConvexGromov/Paper/S03/Thm_3_2.lean) |
| 11 | §16.2 Cor 16.3 | Eliminates external citations `[Zim22]` & `[Fra91]` via Minkowski-gauge Lipschitz boundary proof + Thm 1.6 | Strengthened (citations eliminated) | [`Cor_16_3.lean`](CConvexGromov/Paper/S16/Cor_16_3.lean) |
| 12 | §16.3 Cor 16.6 | Eliminates Straube `[Str97]` via scalar Riesz projection + exterior-ball fractional Hardy + Lem 10.2 | Strengthened (citation eliminated) | [`Cor_16_6.lean`](CConvexGromov/Paper/S16/Cor_16_6.lean) |
| 13 | §6.5 Cor 6.11 | Proves Mercer `[Mer93, Prop. 2.4]` directly from $C^2$ signed-distance quadratic bound | Strengthened (citation eliminated) | [`Cor_6_11.lean`](CConvexGromov/Paper/S06/Cor_6_11.lean) |
| 14 | §2.2 `(2.6)`, §5.3 Prop 5.8, §17.4 | Stating `[NPZ11, Prop. 1]` for Carathéodory norm $\gamma_\Omega$ (subadditive) and deriving $\kappa_\Omega$ via Schwarz | Refined & proved in S18 | [`NpzCaratheodory.lean`](CConvexGromov/Cited/NpzCaratheodory.lean), [`Thm_18_15.lean`](CConvexGromov/Paper/S18/Thm_18_15.lean) |
| 15 | §1.1, §4 | Hadamard division invariance needed for both curve and $k$-plane contact orders (`planeType_independent`) | Incorporated & proved in S18 | [`Dangelo.lean`](CConvexGromov/Cited/Dangelo.lean), [`Thm_18_10.lean`](CConvexGromov/Paper/S18/Thm_18_10.lean) |
| 16 | §15.1 Cor 15.1, §15.2 Lem 15.4 | Separating general Bergman reproducing properties (no $\mathbb{C}$-convexity) from NPZ $\mathbb{C}$-convex bounds proves `lem_15_4` directly | Refined & proved in S18 | [`BergmanReproducing.lean`](CConvexGromov/Cited/BergmanReproducing.lean), [`Lem_15_4.lean`](CConvexGromov/Paper/S15/Lem_15_4.lean) |
| 17 | §6.6 Cor 6.14 `(6.19)` | Improves Gromov-product prefactor from $\frac{1}{2L}$ to $\frac{1}{L}$ on all smooth $\mathbb{C}$-convex domains without convexity | Strengthened | [`Cor_6_14.lean`](CConvexGromov/Paper/S06/Cor_6_14.lean), [`Prop_2_8.lean`](CConvexGromov/Paper/S02/Prop_2_8.lean) |
| 18 | §6.4, §6.6 Cor 6.15 | Sequential Gromov boundary quotient avoids $\liminf/\limsup$ oscillation on general $\delta_0$-hyperbolic spaces | Proof-internal upgrade | [`Cor_6_15.lean`](CConvexGromov/Paper/S06/Cor_6_15.lean) |
| 19 | §3 Lem 3.3–3.4 | Explicit finite boundary-component decomposition and metric-wedge gluing across compact interior | Proof-internal completion | [`Lem_3_3.lean`](CConvexGromov/Paper/S03/Lem_3_3.lean), [`Lem_3_4.lean`](CConvexGromov/Paper/S03/Lem_3_4.lean) |
| 20 | §8 Lem 8.1, §9 Thm 9.1 | Smoothly bounded pseudoconvex exhaustion `[Hor65, Thm. 2.6.11]` via mollification + Morse–Sard made explicit and proved | Discharged in S18 | [`HormanderExhaustion.lean`](CConvexGromov/Cited/HormanderExhaustion.lean), [`Thm_18_29.lean`](CConvexGromov/Paper/S18/Thm_18_29.lean) |
| 21 | §11 Proof of Thm 1.4 | Scalar Riesz Dirichlet projection $v \in H^1_0(D)$ constructed directly inside $\mathcal{V}_{q'+1}(D)$ | Proof-internal upgrade | [`Thm_1_4.lean`](CConvexGromov/Paper/S01/Thm_1_4.lean) |
| 22 | §§2–5, 9, 12 | Local hypothesis weakenings verified across 8 results (`lem_2_2_1`, `lem_3_3`, `cor_3_7`, `thm_4_1`, `lem_4_7`, `lem_5_5`, `lem_5_9_1`, `prop_12_2_1`; scalar $a(z)\,\mathrm{Id}$ suffices in `thm_9_1`) | Strengthened | [`S02`](CConvexGromov/Paper/S02/), [`S03`](CConvexGromov/Paper/S03/), [`S04`](CConvexGromov/Paper/S04/), [`S05`](CConvexGromov/Paper/S05/), [`S09`](CConvexGromov/Paper/S09/), [`S12`](CConvexGromov/Paper/S12/) |
| 23 | §13, §17 Lem 17.2 | Vanishing of $N_{q+1}, S_{q+1}$ on `(SupportedIn D)ᗮ` and `ℝ≥0∞` `lintegral` formulation of fractional Hardy avoids `⊤.toReal = 0` | Formal encoding fix | [`Spectral.lean`](CConvexGromov/Foundations/Spectral.lean), [`Lem_17_2.lean`](CConvexGromov/Paper/S17/Lem_17_2.lean) |
| 24 | §17.4 Cor 17.10 | Clarifies invariant-distance equivalence holds for $k_\Omega, d_{\gamma,\Omega}, d_{B,\Omega}, d_\Omega^{(1)}, d_\Omega^{(2)}$, whereas $d_\Omega^{(n)}$ is always Gromov hyperbolic | Verified verbatim | [`Cor_17_10.lean`](CConvexGromov/Paper/S17/Cor_17_10.lean) |

---

## 4. All 19 Discharged Classical & Literature Pillars (Zero Custom Axioms)

Every external result cited in arXiv:2610.10445 is **fully proved in Lean 4 on top of Mathlib** with zero custom axioms — 4 in `CConvexGromov/Standard/` and 15 in Chapter 18 (`CConvexGromov/Paper/S18/` + supporting libraries in `CConvexGromov/Standard/`):

| # | Lean Theorem (`CConvexGromov.Cited.*`) | Literature Source | Proved In |
| :-: | :--- | :--- | :--- |
| 1 | `hurwitz` | Hurwitz's theorem on locally uniform limits of zero-free holomorphic functions | [`Standard/Hurwitz.lean`](CConvexGromov/Standard/Hurwitz.lean) |
| 2 | `hopfRinow` | Hopf–Rinow–Cohn-Vossen (Bridson–Haefliger 1999, Prop. I.3.7) | [`Standard/HopfRinow.lean`](CConvexGromov/Standard/HopfRinow.lean) |
| 3 | `gromov_of_biLipschitz` | Bi-Lipschitz invariance of Gromov hyperbolicity (Bridson–Haefliger 1999, Thm. III.H.1.9) | [`Standard/GromovHyperbolic.lean`](CConvexGromov/Standard/GromovHyperbolic.lean) |
| 4 | `gagliardo_equiv_core` / `gagliardo_equiv` | Gagliardo–Fourier Sobolev norm equivalence (Gagliardo 1957; Di Nezza–Palatucci–Valdinoci 2012, Prop. 3.4) | [`Standard/Gagliardo.lean`](CConvexGromov/Standard/Gagliardo.lean) |
| 5 | `definingFunction_order_independent` | D'Angelo (1982, 1993): defining-function independence of curve & plane contact orders | [`Paper/S18/Thm_18_10.lean`](CConvexGromov/Paper/S18/Thm_18_10.lean) |
| 6 | `npz_caratheodory_lower` | Nikolov–Pflug–Zwonek (2011, Prop. 1) / Nikolov (2014, Prop. 2) | [`Paper/S18/Thm_18_15.lean`](CConvexGromov/Paper/S18/Thm_18_15.lean) |
| 7 | `signedDist_contDiff` | Gilbarg–Trudinger (2001, Lem. 14.16): $C^k$ regularity of tubular signed distance | [`Paper/S18/Thm_18_18.lean`](CConvexGromov/Paper/S18/Thm_18_18.lean) |
| 8 | `cconvex_hasComplexSupports` | Andersson–Passare–Sigurdsson (2004, Thm. 2.3.9) / Hörmander (1994, §4.6) | [`Paper/S18/Thm_18_19.lean`](CConvexGromov/Paper/S18/Thm_18_19.lean) |
| 9 | `bgnt_noAffineDisc` | Bracci–Gaussier–Nikolov–Thomas (2024, Prop. 4.2) | [`Paper/S18/Thm_18_20.lean`](CConvexGromov/Paper/S18/Thm_18_20.lean) |
| 10 | `wangZimmer_quadrilaterals` | Bridson–Haefliger (1999, Thm. III.H.1.7) & Wang–Zimmer (2024, Thms. 1.5, 1.6, 3.1) | [`Paper/S18/Thm_18_21.lean`](CConvexGromov/Paper/S18/Thm_18_21.lean) |
| 11 | `wangZimmer_expandingCollar` | Wang–Zimmer (2024, Thm. 1.1): Gromov hyperbolicity of expanding collars | [`Paper/S18/Thm_18_22.lean`](CConvexGromov/Paper/S18/Thm_18_22.lean) |
| 12 | `morreyKohnHormander` | Morrey (1958), Kohn (1963–64), Hörmander (1965, Prop. 2.1.2): weighted basic inequality | [`Paper/S18/Thm_18_23.lean`](CConvexGromov/Paper/S18/Thm_18_23.lean) |
| 13 | `restriction_zeroExtension` | McLean (2000, Thms. 3.33, 3.40) & Hewett–Moiola (2017, Lem. 2.1) | [`Paper/S18/Thm_18_24.lean`](CConvexGromov/Paper/S18/Thm_18_24.lean) |
| 14 | `npz_bergmanKernel_lower` | Nikolov–Pflug–Zwonek (2011, Thm. 13): Bergman kernel lower bound via minimal basis | [`Paper/S18/Thm_18_25.lean`](CConvexGromov/Paper/S18/Thm_18_25.lean) |
| 15 | `kohnNirenberg` | Kohn–Nirenberg (1965): subelliptic regularity of the canonical solution operator $S_1$ | [`Paper/S18/Thm_18_27.lean`](CConvexGromov/Paper/S18/Thm_18_27.lean) |
| 16 | `nikolovAndreev_dini` | Nikolov–Andreev (2017, Cor. 8): Kobayashi distance upper bound on $C^1$ Dini-smooth domains | [`Paper/S18/Thm_18_28.lean`](CConvexGromov/Paper/S18/Thm_18_28.lean) |
| 17 | `hormander_smooth_pseudoconvex_exhaustion` | Hörmander (1965, Thm. 2.6.11): smooth pseudoconvex exhaustion | [`Paper/S18/Thm_18_29.lean`](CConvexGromov/Paper/S18/Thm_18_29.lean) |
| 18 | `npz_bergmanMetric_equiv` | Nikolov–Pflug–Zwonek (2011, Thm. 12 & Prop. 14): Bergman metric comparability | [`Paper/S18/Thm_18_30.lean`](CConvexGromov/Paper/S18/Thm_18_30.lean) |
| 19 | `bergmanKernel_reproducing` | Bergman (1970), Krantz (2001, Ch. 1), Jarnicki–Pflug (2013, Ch. 12): reproducing kernel & Levi form | [`Paper/S18/Thm_18_31.lean`](CConvexGromov/Paper/S18/Thm_18_31.lean) |
