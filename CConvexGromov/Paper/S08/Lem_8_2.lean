import CConvexGromov.Foundations.Spectral
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Foundations.API.Dbar
import CConvexGromov.Foundations.API.Spectral
import CConvexGromov.Paper.S08.Lem_8_1
import Mathlib.Analysis.InnerProductSpace.Adjoint

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Lemma 8.2: Canonical identities (`[lem:canonical]`)
-/

namespace CConvexGromov.Paper

open CConvexGromov Set
open scoped InnerProductSpace

/-- Canonical and `∂̄`-Neumann operator specification on any bounded pseudoconvex open set `D ⊂ ℂⁿ`
(`q < n`, paper §8.1 lines 2155, 2170, 2194): `dbarNeumannOp D q` and `canonicalSolOp D q` satisfy
their defining `IsDbarNeumannSol` and `IsDbarStar` relations on `SupportedIn D`, `canonicalSolOp D q`
vanishes on `(ker ∂̄_{q+1})ᗮ`, and for `g ∈ ker ∂̄_{q+1}`, `canonicalSolOp D q g` is the minimum-norm
solution of `∂̄a = g` supported in `D`. -/
theorem lem_8_2_neumann_canonical {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) (q : ℕ) (hq : q < n) :
    (∀ f : L2Form n (q + 1), SupportedIn D f →
      IsDbarNeumannSol D f (dbarNeumannOp D q f) ∧
      IsDbarStar D (dbarNeumannOp D q f) (canonicalSolOp D q f)) ∧
    (∀ f : L2Form n (q + 1),
      (∀ h : L2Form n (q + 1), IsDbarClosed D h → ⟪h, f⟫_ℂ = 0) →
        canonicalSolOp D q f = 0) ∧
    (∀ g : L2Form n (q + 1), IsDbarClosed D g →
      IsDbar D (canonicalSolOp D q g) g ∧
      ∀ a : L2Form n q, SupportedIn D a → IsDbar D a g →
        ‖canonicalSolOp D q g‖ ≤ ‖a‖) := by
  obtain ⟨R, hR⟩ := hb.subset_closedBall (0 : Cn n)
  have hsub : D ⊆ Metric.ball (0 : Cn n) (R + 1) :=
    fun x hx => Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hR hx)).trans_lt (lt_add_one R))
  obtain ⟨_, _, hop⟩ := lem_8_1_operators n (R + 1)
  obtain ⟨h1, _, _, h2, h3⟩ := hop D hsub hpc q hq
  exact ⟨h1, h2, h3⟩

/-- Part 1 of Lemma 8.2: on a bounded pseudoconvex open set `D ⊂ ℂⁿ`, for `q < n` (`1 ≤ j ≤ n` in
paper indexing) and every `b ∈ dom ∂̄_q` with `∂̄b = tb`, `canonicalSolOp D q tb` equals the
orthogonal projection `P_q b` of `b` onto `(ker ∂̄_q)ᗮ ⊂ ℋ_q(D)`: it is supported in `D`,
orthogonal to `ker ∂̄_q`, and `b - canonicalSolOp D q tb ∈ ker ∂̄_q`. -/
theorem lem_8_2_comp_dbar {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) (q : ℕ) (hq : q < n) :
    ∀ (b : L2Form n q) (tb : L2Form n (q + 1)),
      SupportedIn D b → IsDbar D b tb →
        SupportedIn D (canonicalSolOp D q tb) ∧
        (∀ h : L2Form n q, IsDbarClosed D h → ⟪h, canonicalSolOp D q tb⟫_ℂ = 0) ∧
        IsDbarClosed D (b - canonicalSolOp D q tb) := by
  intro b tb hb_supp htb
  have hs_supp : SupportedIn D (canonicalSolOp D q tb) := canonicalSolOp_supportedIn D q tb
  have hs_dbar : IsDbar D (canonicalSolOp D q tb) tb :=
    ((lem_8_2_neumann_canonical D hb hpc q hq).2.2 tb htb.isDbarClosed).1
  refine ⟨hs_supp,
    fun h hh => canonicalSolOp_inner_eq_zero_of_isDbarClosed D q tb hh,
    ⟨(supportedInSubmodule D q).sub_mem hb_supp hs_supp, by simpa using htb.sub hs_dbar⟩⟩

/-- Part 2 of Lemma 8.2 (paper, (8.2)): on a bounded pseudoconvex open set `D ⊂ ℂⁿ`, for `q < n`
and every `f ∈ ℋ_q(D)` (`SupportedIn D f`), `(canonicalSolOp D q).adjoint f` belongs to
`ker ∂̄_{q+1} ∩ dom ∂̄*_q` (hence to `𝒱_{q+1}(D)`), and its `∂̄*`-derivative equals the orthogonal
projection `P_q f` of `f` onto `(ker ∂̄_q)ᗮ ⊂ ℋ_q(D)`. -/
theorem lem_8_2_adjoint {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) (q : ℕ) (hq : q < n) :
    ∀ f : L2Form n q, SupportedIn D f →
      IsDbarClosed D ((canonicalSolOp D q).adjoint f) ∧
      InV D ((canonicalSolOp D q).adjoint f) ∧
      ∃ pf : L2Form n q,
        IsDbarStar D ((canonicalSolOp D q).adjoint f) pf ∧
        (∀ h : L2Form n q, IsDbarClosed D h → ⟪h, pf⟫_ℂ = 0) ∧
        IsDbarClosed D (f - pf) := by
  intro f hf
  have hspec := lem_8_2_neumann_canonical D hb hpc q hq
  let K₁ : Submodule ℂ (L2Form n (q + 1)) :=
    { carrier := {h : L2Form n (q + 1) | IsDbarClosed D h}
      zero_mem' := isDbarClosed_zero D
      add_mem' := IsDbarClosed.add
      smul_mem' := fun c _ hh => hh.smul c }
  have : CompleteSpace K₁ := (isClosed_isDbarClosed D (q + 1)).completeSpace_coe
  have hu_bidual : (canonicalSolOp D q).adjoint f ∈ K₁ᗮᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw_orth : ∀ h : L2Form n (q + 1), IsDbarClosed D h → ⟪h, w⟫_ℂ = 0 :=
      fun h hh => (K₁.mem_orthogonal w).mp hw h hh
    have hSw : canonicalSolOp D q w = 0 := hspec.2.1 w hw_orth
    rw [ContinuousLinearMap.adjoint_inner_right, hSw, inner_zero_left]
  rw [K₁.orthogonal_orthogonal] at hu_bidual
  have hu_closed : IsDbarClosed D ((canonicalSolOp D q).adjoint f) := hu_bidual
  let K₀ : Submodule ℂ (L2Form n q) :=
    { carrier := {h : L2Form n q | IsDbarClosed D h}
      zero_mem' := isDbarClosed_zero D
      add_mem' := IsDbarClosed.add
      smul_mem' := fun c _ hh => hh.smul c }
  have : CompleteSpace K₀ := (isClosed_isDbarClosed D q).completeSpace_coe
  let pf : L2Form n q := f - K₀.starProjection f
  have hproj_closed : IsDbarClosed D (K₀.starProjection f) := K₀.starProjection_apply_mem f
  have hf_sub_pf : IsDbarClosed D (f - pf) := by
    simpa [pf, sub_sub_cancel] using hproj_closed
  have hpf_supp : SupportedIn D pf :=
    (supportedInSubmodule D q).sub_mem hf hproj_closed.1
  have hpf_orth : ∀ h : L2Form n q, IsDbarClosed D h → ⟪h, pf⟫_ℂ = 0 :=
    fun h hh => (K₀.mem_orthogonal pf).mp (K₀.sub_starProjection_mem_orthogonal f) h hh
  have hu_star : IsDbarStar D ((canonicalSolOp D q).adjoint f) pf := by
    refine ⟨hpf_supp, fun w tw hw hwtw => ?_⟩
    obtain ⟨_, hSw_orth, hw_diff⟩ := lem_8_2_comp_dbar D hb hpc q hq w tw hw hwtw
    have h1 : ⟪canonicalSolOp D q tw, f⟫_ℂ = ⟪canonicalSolOp D q tw, pf⟫_ℂ := by
      have hz : ⟪canonicalSolOp D q tw, f - pf⟫_ℂ = 0 :=
        inner_eq_zero_symm.mp (hSw_orth (f - pf) hf_sub_pf)
      exact sub_eq_zero.mp (by rwa [inner_sub_right] at hz)
    have h2 : ⟪w, pf⟫_ℂ = ⟪canonicalSolOp D q tw, pf⟫_ℂ := by
      have hz : ⟪w - canonicalSolOp D q tw, pf⟫_ℂ = 0 :=
        hpf_orth (w - canonicalSolOp D q tw) hw_diff
      exact sub_eq_zero.mp (by rwa [inner_sub_left] at hz)
    rw [ContinuousLinearMap.adjoint_inner_right, h1, h2]
  exact ⟨hu_closed, ⟨hu_closed.1, ⟨0, hu_closed.2⟩, ⟨pf, hu_star⟩⟩,
    ⟨pf, hu_star, hpf_orth, hf_sub_pf⟩⟩

/-- Part 3 of Lemma 8.2: on a bounded pseudoconvex open set `D ⊂ ℂⁿ`, if `q + 1 < n` (`j ≤ n - 1`
in paper indexing) and `g ∈ ker ∂̄_{q+2}` (`IsDbarClosed D g`), then `canonicalSolOp D (q + 1) g`
belongs to `𝒱_{q+1}(D)` and satisfies `∂̄(canonicalSolOp D (q + 1) g) = g` and
`∂̄*(canonicalSolOp D (q + 1) g) = 0`. -/
theorem lem_8_2_higher_deg {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) (q : ℕ) (hq : q + 1 < n) :
    ∀ g : L2Form n (q + 1 + 1), IsDbarClosed D g →
      InV D (canonicalSolOp D (q + 1) g) ∧
      IsDbar D (canonicalSolOp D (q + 1) g) g ∧
      IsDbarStar D (canonicalSolOp D (q + 1) g) 0 := by
  intro g hg
  have hs_supp : SupportedIn D (canonicalSolOp D (q + 1) g) :=
    canonicalSolOp_supportedIn D (q + 1) g
  have hs_dbar : IsDbar D (canonicalSolOp D (q + 1) g) g :=
    ((lem_8_2_neumann_canonical D hb hpc (q + 1) hq).2.2 g hg).1
  have hs_star : IsDbarStar D (canonicalSolOp D (q + 1) g) 0 := by
    refine ⟨supportedIn_zero D, fun w tw _ hwtw => ?_⟩
    rw [canonicalSolOp_inner_eq_zero_of_isDbarClosed D (q + 1) g hwtw.isDbarClosed,
      inner_zero_right]
  exact ⟨⟨hs_supp, ⟨g, hs_dbar⟩, ⟨0, hs_star⟩⟩, hs_dbar, hs_star⟩

/-- [lem:canonical] **Lemma 8.2** (Canonical identities). Let `D ⋐ ℂⁿ` be a bounded
pseudoconvex open set (`hb : Bornology.IsBounded D`, `hpc : IsPseudoconvex D`), and let `q < n`
(corresponding to paper degree `1 ≤ j ≤ n` via `j = q + 1`, where `S_j = canonicalSolOp D q` and
`P_{j-1}` is the orthogonal projection of `ℋ_q(D)` onto `(ker ∂̄_q)ᗮ`, uniquely characterized on
`x ∈ ℋ_q(D)` by `p ∈ ℋ_q(D)`, `p ⊥ ker ∂̄_q`, and `x - p ∈ ker ∂̄_q`). Then:
1. For every `b ∈ dom ∂̄_q` with `∂̄b = tb`, `S_j(∂̄b) = P_q b`.
2. (`(8.2)`) For every `f ∈ ℋ_q(D)` (`SupportedIn D f`), `S_j^* f = (canonicalSolOp D q).adjoint f`
 lies in `ker ∂̄_{q+1} ∩ dom ∂̄*_q` (`IsDbarClosed D` and `InV D`), with `∂̄*(S_j^* f) = P_q f`.
3. If `q + 1 < n` (`j ≤ n - 1`) and `g ∈ ker ∂̄_{q+2}` (`IsDbarClosed D g`), then
 `S_{j+1} g = canonicalSolOp D (q + 1) g` lies in `𝒱_{q+1}(D)` and has `∂̄`-derivative `g` and
 `∂̄*`-derivative `0`.

See `lem_8_2_neumann_canonical` for the companion `dbarNeumannOp` / `canonicalSolOp` solution and
minimum-norm specification on `D`. -/
theorem lem_8_2 {n : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) (q : ℕ) (hq : q < n) :
    (∀ (b : L2Form n q) (tb : L2Form n (q + 1)),
      SupportedIn D b → IsDbar D b tb →
        SupportedIn D (canonicalSolOp D q tb) ∧
        (∀ h : L2Form n q, IsDbarClosed D h → ⟪h, canonicalSolOp D q tb⟫_ℂ = 0) ∧
        IsDbarClosed D (b - canonicalSolOp D q tb)) ∧
    (∀ f : L2Form n q, SupportedIn D f →
      IsDbarClosed D ((canonicalSolOp D q).adjoint f) ∧
      InV D ((canonicalSolOp D q).adjoint f) ∧
      ∃ pf : L2Form n q,
        IsDbarStar D ((canonicalSolOp D q).adjoint f) pf ∧
        (∀ h : L2Form n q, IsDbarClosed D h → ⟪h, pf⟫_ℂ = 0) ∧
        IsDbarClosed D (f - pf)) ∧
    (q + 1 < n →
      ∀ g : L2Form n (q + 1 + 1), IsDbarClosed D g →
        InV D (canonicalSolOp D (q + 1) g) ∧
        IsDbar D (canonicalSolOp D (q + 1) g) g ∧
        IsDbarStar D (canonicalSolOp D (q + 1) g) 0) := by
  exact ⟨lem_8_2_comp_dbar D hb hpc q hq,
    lem_8_2_adjoint D hb hpc q hq,
    fun hq1 => lem_8_2_higher_deg D hb hpc q hq1⟩

end CConvexGromov.Paper
