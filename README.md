# CConvexGromov

A complete, axiom-free Lean 4 formalization of **Gromov hyperbolicity, finite type, and subellipticity on $\mathbb{C}$-convex domains**:

> Amar Deep Sarkar, *Gromov hyperbolicity, finite type, and subellipticity on $\mathbb{C}$-convex domains*, [arXiv:2610.10445](https://arxiv.org/abs/2610.10445) (2026) (LaTeX source in [`paper/`](paper/)).

Every theorem, proposition, lemma, and corollary of Sections 1–17 — together with all 19 cited external results from the literature (including Kohn–Nirenberg subelliptic regularity, the Morrey–Kohn–Hörmander weighted inequality, Hörmander's smooth pseudoconvex exhaustion, Nikolov–Pflug–Zwonek invariant-metric and Bergman estimates, Wang–Zimmer expanding collars and thick quadrilaterals, Bracci–Gaussier–Nikolov–Thomas, D'Angelo defining-function independence, Hopf–Rinow, Hurwitz, and Gagliardo–Fourier Sobolev equivalence) — is proved from scratch in Lean 4 on top of Mathlib. There are **zero `sorry`s**, **zero `native_decide`**, and **zero custom axioms**: every theorem depends solely on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

**Resources:**
- **Interactive Companion Site:** [amardeepsarkar.github.io/CConvexGromov](https://amardeepsarkar.github.io/CConvexGromov/) — interactive dependency graph and side-by-side paper/Lean 4 browser covering Sections 1–17 and Chapter 18.
- **Refinements & Discharged Citations:** [`CHANGES_FROM_ORIGINAL.md`](CHANGES_FROM_ORIGINAL.md) — all 24 formalization refinements, eliminated literature citations, and the complete table of 19 discharged classical pillars.
- **Paper:** [arXiv:2610.10445](https://arxiv.org/abs/2610.10445) (TeX source in [`paper/`](paper/)).
- **Independent Verification & Definition Audit:** [`docs/VERIFICATION.md`](docs/VERIFICATION.md) · [`docs/DEFINITIONS_AUDIT.md`](docs/DEFINITIONS_AUDIT.md).

---

## Verified Headline Theorems

### 1. Theorem 1.1 (Main Equivalence & Quantitative Gains) — [`CConvexGromov.Paper.thm_1_1`](CConvexGromov/Paper/S01/Thm_1_1.lean)

Let $\Omega \Subset \mathbb{C}^n$ ($n \ge 2$) be a bounded $\mathbb{C}$-convex domain with $C^\infty$ boundary. The following three conditions are pairwise equivalent:
1. $(\Omega, k_\Omega)$ is Gromov hyperbolic, where $k_\Omega$ is the Kobayashi distance;
2. $\partial\Omega$ is of finite D'Angelo 1-type;
3. a subelliptic estimate of some gain $s > 0$ holds for the $\bar\partial$-Neumann problem in degree $1$ (`q = 0` in 0-indexed `(0, q+1)`-form notation).

When these hold, the maximal type $M = \sup_{p \in \partial\Omega} \Delta_1(\partial\Omega, p)$ is finite and a subelliptic estimate of every gain $0 < s < 1/M$ holds in every degree $1 \le q + 1 \le n$.

```lean
theorem CConvexGromov.Paper.thm_1_1 {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    (IsGromovHyperbolicFor (kobayashiDist Ω) Ω ↔ IsFiniteType Ω) ∧
    (IsFiniteType Ω ↔ ∃ s : ℝ, 0 < s ∧ SubellipticEstimate Ω 0 s) ∧
    (IsGromovHyperbolicFor (kobayashiDist Ω) Ω ↔
      ∃ s : ℝ, 0 < s ∧ SubellipticEstimate Ω 0 s) ∧
    (IsFiniteType Ω → maxType Ω < ⊤ ∧
      ∀ q : ℕ, q < n → ∀ s : ℝ, 0 < s →
        s < 1 / (maxType Ω).toReal → SubellipticEstimate Ω q s)
```

### 2. Theorem 1.4 (Weighted Kohn $L^2$ Zero-Extension Transfer) — [`CConvexGromov.Paper.thm_1_4`](CConvexGromov/Paper/S01/Thm_1_4.lean)

On any bounded pseudoconvex open set $D \Subset \mathbb{C}^n$ with $\operatorname{osc}_D \lambda \le O$, $\operatorname{diam} D \le R$, and a bounded weight $\lambda$ whose $q$-Hessian is nonnegative on $D$ and satisfies $\mathcal{L}_{q+1}(\lambda) \ge c\,\delta_D^{-2s}[\log(e + \delta_D^{-1})]^{-2b}$ in the collar $\{\delta_D < t_0\}$, a uniform zero-extension logarithmic Sobolev estimate $\|E_0 u\|^2_{H^{s,-b}(\mathbb{R}^{2n})} \le C Q_D(u)$ holds in every degree $q \le q' < n$ with $C$ depending only on $(n, s, b, c, t_0, O, R)$.

```lean
theorem CConvexGromov.Paper.thm_1_4 (n : ℕ) (s b c t₀ O R : ℝ)
    (hs : 0 < s ∧ s < 1) (hb : 0 ≤ b) (hc : 0 < c)
    (ht : 0 < t₀ ∧ t₀ < 1) (hO : 0 ≤ O) (hR : 0 < R) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {q q' : ℕ}, q ≤ q' → q' < n →
      ∀ (D : Set (Cn n)) (lam : Cn n → ℝ),
        Bornology.IsBounded D → IsPseudoconvex D →
        MemLp lam ⊤ (volume.restrict D) →
        essOsc D lam ≤ O → Metric.diam D ≤ R →
        HessGeOn (q := q) D lam (fun _ => 0) →
        HessGeOn (q := q) {x | x ∈ D ∧ bdist D x < t₀} lam
          (fun x => c * bdist D x ^ (-2 * s) * ell (bdist D x) ^ (-2 * b)) →
        ZeroExtensionEstimate D q' s b C
```

### 3. Theorem 1.5 (Directional Power Geometry, Compactness & Schatten Classes) — [`CConvexGromov.Paper.thm_1_5`](CConvexGromov/Paper/S01/Thm_1_5.lean)

On any $m$-$\mathbb{C}$-convex domain $D \Subset \mathbb{C}^n$ ($n \ge 2$), for every $b > 1/2$ there exists $C_b > 0$ such that in every degree $0 \le q < n$, the zero-extension estimate `ZeroExtensionEstimate D q (1/m) b C_b` holds, $N_{q+1}$ is compact with eigenvalue decay $\mu_j(N_{q+1}) \le C_b j^{-1/(nm)}[\log(e+j)]^{2b}$, every subelliptic gain $0 < s < 1/m$ holds, and $N_{q+1} \in \mathfrak{S}_p$ for all $p > nm$.

```lean
theorem CConvexGromov.Paper.thm_1_5 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n))
    (m : ℝ) (hD : IsMCConvex m D) :
    (∀ b : ℝ, 1 / 2 < b → ∃ C_b : ℝ, 0 < C_b ∧ ∀ q : ℕ, q < n →
      ZeroExtensionEstimate D q (1 / m) b C_b ∧
      IsCompactOp (dbarNeumannOp D q) ∧
      ∀ j : ℕ, 1 ≤ j →
        eigenvalueSeq (dbarNeumannOp D q) j ≤
          C_b * (j : ℝ) ^ (-1 / ((n : ℝ) * m)) *
            (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b)) ∧
    (∀ q : ℕ, q < n → ∀ s : ℝ, 0 < s → s < 1 / m → SubellipticEstimate D q s) ∧
    (∀ q : ℕ, q < n → ∀ p : ℝ, (n : ℝ) * m < p →
      InSchattenClass p (dbarNeumannOp D q))
```

### 4. Theorem 1.6 (Directional Power Law on Lipschitz $\mathbb{C}$-Convex Domains) — [`CConvexGromov.Paper.thm_1_6`](CConvexGromov/Paper/S01/Thm_1_6.lean)

If $\Omega \Subset \mathbb{C}^n$ is a bounded $\mathbb{C}$-convex domain with Lipschitz boundary whose Kobayashi metric $(\Omega, k_\Omega)$ is Gromov hyperbolic, then there exist $C > 0$, $A \ge 1$, $t_1 > 0$, and $0 < \alpha < 1/2$ such that $r_\Omega(z; v) \le C\,\delta_\Omega(z)^\alpha$ for all $z \in \Omega$, $v \neq 0$, together with the uniform two-depth scaling bound along every admissible frame.

```lean
theorem CConvexGromov.Paper.thm_1_6 {n : ℕ} (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (hL : HasLipschitzBoundary Ω) (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω)
    (r_chart : ℝ) (K : ℝ≥0) (hr_chart : 0 < r_chart) :
    ∃ C A t₁ α : ℝ, 0 < C ∧ 1 ≤ A ∧ 0 < t₁ ∧ 0 < α ∧ α < 1 / 2 ∧
      (∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C * bdist Ω z ^ α) ∧
      (∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
        IsAdmissibleFrame Ω r_chart K p e ℓ v →
        ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ t₁ →
          dirRadius Ω (p + (s : ℂ) • e) v ≤
            A * (s / t) ^ α * dirRadius Ω (p + (t : ℂ) • e) v)
```

---

## Summary of Formalization Findings & Discharged Literature

Kernel verification confirmed that **all results of arXiv:2610.10445 are mathematically sound** (no printed theorem is false), while surfacing **24 concrete mathematical and expositional refinements** and replacing all external citations by self-contained Lean 4 proofs:

| Theme | Highlights | Lean 4 Modules |
|---|---|---|
| **Eliminated paper citations** | Eliminated `[Zim22]` & `[Fra91]` (Minkowski-gauge Lipschitz proof), Straube `[Str97]` (scalar Riesz projection + fractional Hardy), and Mercer `[Mer93, Prop. 2.4]` (direct $C^2$ Hessian bound) | [`Cor_16_3.lean`](CConvexGromov/Paper/S16/Cor_16_3.lean), [`Cor_16_6.lean`](CConvexGromov/Paper/S16/Cor_16_6.lean), [`Cor_6_11.lean`](CConvexGromov/Paper/S06/Cor_6_11.lean) |
| **Sharpened estimates & proofs** | Upgraded Corollary 6.14 `(6.19)` Gromov-product prefactor from $\frac{1}{2L}$ to $\frac{1}{L}$ without convexity; sequential Gromov boundary quotient; multi-component boundary wedge gluing | [`Cor_6_14.lean`](CConvexGromov/Paper/S06/Cor_6_14.lean), [`Cor_6_15.lean`](CConvexGromov/Paper/S06/Cor_6_15.lean), [`Lem_3_3.lean`](CConvexGromov/Paper/S03/Lem_3_3.lean) |
| **All 19 cited results proved** | Kohn–Nirenberg, Morrey–Kohn–Hörmander, Hörmander exhaustion, NPZ (Carathéodory, Bergman kernel & metric), Bergman reproducing, Wang–Zimmer collar & quadrilaterals, BGNT, D'Angelo, Nikolov–Andreev, Gilbarg–Trudinger, McLean/Hewett–Moiola, Hurwitz, Hopf–Rinow, Gagliardo | [`CConvexGromov/Cited/`](CConvexGromov/Cited/), [`CConvexGromov/Paper/S18/`](CConvexGromov/Paper/S18/), [`CConvexGromov/Standard/`](CConvexGromov/Standard/) |

See [`CHANGES_FROM_ORIGINAL.md`](CHANGES_FROM_ORIGINAL.md) for the complete 24-entry reconciliation table and full provenance of all 19 discharged classical pillars.

---

## Library Scale and Trust Metrics

| Metric | Count |
|---|---:|
| Lean 4 modules (`CConvexGromov.lean` + `CConvexGromov/**/*.lean`) | 498 |
| Lines of Lean 4 source code | 141,279 |
| Public declarations (3,166 theorems, 433 defs, 14 structures/inductives) | 3,613 |
| Paper statements proved (Sections 1–17) | 70 |
| External / classical literature results proved from scratch (`Cited/` + `Paper/S18/` + `Standard/`) | 19 |
| `sorry`, `admit`, `native_decide`, `unsafe`, `implemented_by`, custom `axiom` | **0** |
| Axioms of `thm_1_1`, `thm_1_4`, `thm_1_5`, `thm_1_6` and all 19 `Cited.*` theorems | `propext`, `Classical.choice`, `Quot.sound` |

---

## Checking It Yourself

Requires [elan](https://github.com/leanprover/elan). The Lean toolchain (`leanprover/lean4:v4.34.1`) and Mathlib (`v4.34.1`) are pinned in [`lean-toolchain`](lean-toolchain), [`lakefile.toml`](lakefile.toml), and [`lake-manifest.json`](lake-manifest.json). **Do not run `lake update`.**

```bash
git clone https://github.com/amardeepsarkar/CConvexGromov.git
cd CConvexGromov
lake exe cache get          # downloads precompiled Mathlib (~2 min)
lake build                  # builds all 498 CConvexGromov modules
```

### Independent Axiom & Hygiene Audit

Run the included verification script to scan all 498 Lean files for forbidden constructs (`sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `implemented_by`, `@[extern]`, `debug.skipKernelTC`) and check `#print axioms` on all headline theorems, all 19 discharged cited results, and sanity checks:

```bash
python3 scripts/check_axioms.py
```

Or run `#print axioms` directly in Lean:

```bash
lake env lean scripts/verify.lean
```

For an independent kernel replay of the entire compiled environment from scratch:

```bash
lake env leanchecker --fresh CConvexGromov
```

See [`docs/VERIFICATION.md`](docs/VERIFICATION.md) for clean-build timing, resource notes, and verbatim `#print axioms` output.

---

## Auditing the Definitions

| Mathematical Object | Lean Declaration | File |
|---|---|---|
| $\mathbb{C}^n$, boundary distance $\delta_D$, directional radius $r_D$ | `Cn`, `bdist`, `dirRadius` | [`CConvexGromov/Foundations/Basic.lean`](CConvexGromov/Foundations/Basic.lean) |
| $\mathbb{C}$-convexity, $m$-$\mathbb{C}$-convexity, admissible frames | `IsCConvex`, `IsMCConvex`, `IsAdmissibleFrame` | [`CConvexGromov/Foundations/CConvex.lean`](CConvexGromov/Foundations/CConvex.lean) |
| Smooth & Lipschitz boundaries, signed distance, normal collar | `HasSmoothBoundary`, `HasLipschitzBoundary`, `signedDist` | [`CConvexGromov/Foundations/Domains.lean`](CConvexGromov/Foundations/Domains.lean) |
| Kobayashi–Royden metric & distance, Carathéodory metric | `kobayashiRoyden`, `kobayashiDist`, `caratheodoryReiffen` | [`CConvexGromov/Foundations/Kobayashi.lean`](CConvexGromov/Foundations/Kobayashi.lean) |
| Gromov hyperbolicity, geodesicness, properness | `IsGromovHyperbolicFor`, `IsGeodesicFor`, `IsProperFor` | [`CConvexGromov/Foundations/MetricGeometry.lean`](CConvexGromov/Foundations/MetricGeometry.lean) |
| D'Angelo 1-type, plane contact orders, finite type | `oneType`, `planeType`, `IsFiniteType`, `maxType` | [`CConvexGromov/Foundations/FiniteType.lean`](CConvexGromov/Foundations/FiniteType.lean) |
| Logarithmic & restriction Sobolev spaces on $(0,q)$-forms | `L2Form`, `sobolevNormSq`, `restrSobolevNormSq` | [`CConvexGromov/Foundations/Sobolev.lean`](CConvexGromov/Foundations/Sobolev.lean) |
| Weak $\bar\partial$, $\bar\partial^*$, energy $Q_D$, subelliptic & zero-extension estimates | `IsDbar`, `IsDbarStar`, `InV`, `Qform`, `SubellipticEstimate`, `ZeroExtensionEstimate` | [`CConvexGromov/Foundations/DbarComplex.lean`](CConvexGromov/Foundations/DbarComplex.lean) |
| Pseudoconvexity, $q$-Hessian lower bounds, essential oscillation | `IsPseudoconvex`, `HessGeOn`, `essOsc` | [`CConvexGromov/Foundations/Pluripotential.lean`](CConvexGromov/Foundations/Pluripotential.lean) |
| Bergman kernel & metric, $\bar\partial$-Neumann operator & Schatten classes | `bergmanKernelDiag`, `bergmanMetric`, `dbarNeumannOp`, `InSchattenClass` | [`Bergman.lean`](CConvexGromov/Foundations/Bergman.lean), [`Spectral.lean`](CConvexGromov/Foundations/Spectral.lean) |

Non-vacuity checks on the unit ball $\mathbb{B}^n$ and unit disc $\mathbb{D}$ (exact boundary distance, D'Angelo 1-type $\Delta_1(\partial\mathbb{B}^n) = 2$, Poincaré–Kobayashi metric/distance, and Bergman kernel diagonal) live in [`CConvexGromov/Sanity/`](CConvexGromov/Sanity/) and are indexed in [`docs/DEFINITIONS_AUDIT.md`](docs/DEFINITIONS_AUDIT.md).

---

## Repository Layout

| Path | Contents |
|---|---|
| `CConvexGromov.lean` | Root library aggregator importing all modules |
| `CConvexGromov/Foundations/` | Core definitions and foundational API (`Foundations/API/*`) |
| `CConvexGromov/Paper/S01` … `S17/` | Sections 1–17 of arXiv:2610.10445 (70 formalized statements across 85 files) |
| `CConvexGromov/Paper/S18/` | Chapter 18: self-contained Lean 4 proofs of the 15 deep cited literature theorems (249 files) |
| `CConvexGromov/Cited.lean`, `Cited/` | Aggregator and 18 per-theorem modules connecting `Paper/` to `Paper/S18/` and `Standard/` |
| `CConvexGromov/Standard/` | Reusable classical & Mathlib-level libraries (Hurwitz, Hopf–Rinow, Gromov hyperbolicity, Gagliardo, Kohn–Nirenberg, MKH, NPZ, Wang–Zimmer, Hörmander, etc.; 119 files) |
| `CConvexGromov/Sanity/` | Non-vacuity witness proofs on $\mathbb{B}^n$ and $\mathbb{D}$ (`Ball.lean`, `BallType.lean`, `Disc.lean`) |
| `paper/` | LaTeX source of arXiv:2610.10445 and manuscript copyright notice |
| `docs/` | Independent verification guide ([`VERIFICATION.md`](docs/VERIFICATION.md)) and definition-audit guide ([`DEFINITIONS_AUDIT.md`](docs/DEFINITIONS_AUDIT.md)) |
| `scripts/` | Automated hygiene & axiom audit ([`check_axioms.py`](scripts/check_axioms.py), [`verify.lean`](scripts/verify.lean)) |
| `CHANGES_FROM_ORIGINAL.md` | Complete mathematical comparison, 24 formalization findings, and 19 discharged cited results |

---

## Citation & License

- **Lean 4 code and verification scripts:** Apache License 2.0 ([`LICENSE`](LICENSE)).
- **Preprint manuscript (`paper/`):** Copyright © 2026 Amar Deep Sarkar (see [`paper/README.md`](paper/README.md)).
- Citation metadata: [`CITATION.cff`](CITATION.cff).
