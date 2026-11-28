import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.RealStructure
import CConvexGromov.Foundations.API.Domains
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# Shared definitions for Nikolov–Andreev boundary comparison (Theorem 18.28)

* `unitNormal ρ q = ‖∇ρ(q)‖⁻¹ ∇ρ(q)`, the (outward) unit normal of a defining function, written
 exactly as in the hypothesis of `CConvexGromov.Paper.thm_18_28`.
* `DiniChart Ω p`: the data of the hypothesis of the target at one boundary point `p`, with the
 local defining function restricted to an open neighbourhood `V` of `p` (the *chart* of the plan).
* `exists_diniChart`: the hypothesis `hdini` of the target yields a chart at every boundary point.
* `wTilde w t = 4 w(4t)`, `theta w s = max (w̃(√s)) (√s)` (node 18.28.1).
* `diniParaboloid w q e r₂`: the Dini paraboloid `G(q)` of node 18.28.6 around the direction `e`.
* `IsUniformCollar Ω s₀ A nhat`: the conclusion of node 18.28.10, used by nodes 18.28.13, 18.28.14.

The real inner product on `Cn n` is `inner ℝ a b = Re ⟪a, b⟫_ℂ`
(`CConvexGromov.instInnerProductSpaceRealCn`).
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.NikolovAndreev

open CConvexGromov MeasureTheory
open scoped ContDiff

variable {n : ℕ}

/-- The unit normal `ν(q) = ‖∇ρ(q)‖⁻¹ ∇ρ(q)` of a real function `ρ` (outward if `ρ` is a
defining function, `Ω = {ρ < 0}`). It is `0` where `∇ρ(q) = 0`. -/
noncomputable def unitNormal (ρ : Cn n → ℝ) (q : Cn n) : Cn n :=
  ‖realGrad ρ q‖⁻¹ • realGrad ρ q

/-- A *Dini chart* of `Ω` at `p ∈ ∂Ω` (plan, start of section 2): an open `V ∋ p`, a function `ρ`
of class `C¹` on `V` with `Ω ∩ V = {ρ < 0} ∩ V`, a radius `r ∈ (0, 1/2]` and a Dini modulus `w`
(`w 0 = 0`, monotone on `[0,1]`, `w(t)/t` integrable on `(0,1]`) such that `∇ρ ≠ 0` on
`∂Ω ∩ B(p,r)` and `‖ν(q₁) - ν(q₂)‖ ≤ w(‖q₁ - q₂‖)` for `q₁, q₂ ∈ ∂Ω ∩ B(p,r)`. -/
structure DiniChart (Ω : Set (Cn n)) (p : Cn n) where
  /-- The open neighbourhood of `p` on which `ρ` is a defining function. -/
  V : Set (Cn n)
  /-- The defining function. -/
  ρ : Cn n → ℝ
  /-- The radius of the Dini hypothesis. -/
  r : ℝ
  /-- The Dini modulus. -/
  w : ℝ → ℝ
  mem_frontier : p ∈ frontier Ω
  isOpen_V : IsOpen V
  mem_V : p ∈ V
  contDiffOn : ContDiffOn ℝ 1 ρ V
  mem_iff : ∀ x ∈ V, x ∈ Ω ↔ ρ x < 0
  /-- `ρ` vanishes on `∂Ω ∩ V` (a consequence of the other fields, recorded for convenience). -/
  eq_zero_of_mem_frontier : ∀ x ∈ V, x ∈ frontier Ω → ρ x = 0
  r_pos : 0 < r
  r_le : r ≤ 1 / 2
  w_zero : w 0 = 0
  w_mono : MonotoneOn w (Set.Icc 0 1)
  w_integrable : IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) volume
  grad_ne : ∀ q ∈ frontier Ω ∩ Metric.ball p r, realGrad ρ q ≠ 0
  dini : ∀ q₁ ∈ frontier Ω ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r,
    ‖unitNormal ρ q₁ - unitNormal ρ q₂‖ ≤ w ‖q₁ - q₂‖

/-- The hypothesis `hdini` of `CConvexGromov.Paper.thm_18_28` yields a Dini chart at every
boundary point. -/
theorem exists_diniChart {Ω : Set (Cn n)}
    (hdini : ∀ p ∈ frontier Ω, ∃ (r : ℝ) (ρ : Cn n → ℝ) (w : ℝ → ℝ),
      0 < r ∧ r ≤ 1 / 2 ∧
      IsLocalDefiningFunction 1 Ω p ρ ∧
      w 0 = 0 ∧ MonotoneOn w (Set.Icc 0 1) ∧
      MeasureTheory.IntegrableOn (fun t : ℝ => w t / t) (Set.Ioc 0 1) MeasureTheory.volume ∧
      (∀ q ∈ frontier Ω ∩ Metric.ball p r, realGrad ρ q ≠ 0) ∧
      (∀ q₁ ∈ frontier Ω ∩ Metric.ball p r, ∀ q₂ ∈ frontier Ω ∩ Metric.ball p r,
        ‖‖realGrad ρ q₁‖⁻¹ • realGrad ρ q₁ - ‖realGrad ρ q₂‖⁻¹ • realGrad ρ q₂‖ ≤ w ‖q₁ - q₂‖))
    (p : Cn n) (hp : p ∈ frontier Ω) : Nonempty (DiniChart Ω p) := by
  obtain ⟨r, ρ, w, hr, hr2, hloc, hw0, hwm, hwi, hgrad, hd⟩ := hdini p hp
  obtain ⟨V, hVo, hpV, hcd, hiff, hzero⟩ := hloc.exists_open_nhds
  exact ⟨⟨V, ρ, r, w, hp, hVo, hpV, hcd, hiff, hzero, hr, hr2, hw0, hwm, hwi, hgrad, hd⟩⟩

/-- A Dini modulus is nonnegative on `[0,1]`. -/
theorem DiniChart.w_nonneg {Ω : Set (Cn n)} {p : Cn n} (C : DiniChart Ω p) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ C.w t := by
  have h := C.w_mono ⟨le_refl (0 : ℝ), zero_le_one⟩ ht ht.1
  rwa [C.w_zero] at h

/-- `‖ν(q)‖ = 1` where `∇ρ(q) ≠ 0`. -/
theorem norm_unitNormal {ρ : Cn n → ℝ} {q : Cn n} (h : realGrad ρ q ≠ 0) :
    ‖unitNormal ρ q‖ = 1 := by
  unfold unitNormal
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]

/-- `w̃(t) = 4 w(4t)` (node 18.28.6). -/
noncomputable def wTilde (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  4 * w (4 * t)

/-- `θ(s) = max (w̃(√s)) (√s)` (nodes 18.28.1, 18.28.8). -/
noncomputable def theta (w : ℝ → ℝ) (s : ℝ) : ℝ :=
  max (wTilde w (Real.sqrt s)) (Real.sqrt s)

/-- The Dini paraboloid of node 18.28.6 at `q` around the direction `e` (in use `e = -ν(q)`, the
inward unit normal): `{q + s e + τ : ⟨τ, e⟩ = 0, ‖τ‖ < r₂, ‖τ‖ w̃(‖τ‖) < s < r₂}`. -/
def diniParaboloid (w : ℝ → ℝ) (q e : Cn n) (r₂ : ℝ) : Set (Cn n) :=
  {x | ∃ (s : ℝ) (τ : Cn n), inner ℝ τ e = 0 ∧ ‖τ‖ < r₂ ∧ ‖τ‖ * wTilde w ‖τ‖ < s ∧ s < r₂ ∧
    x = q + s • e + τ}

/-- The conclusion of node 18.28.10 (`prop:N-uniform`): a uniform collar of depth `s₀` with inward
unit normal field `nhat` and normal-distance constant `A`. -/
structure IsUniformCollar (Ω : Set (Cn n)) (s₀ A : ℝ) (nhat : Cn n → Cn n) : Prop where
  s₀_pos : 0 < s₀
  s₀_lt_one : s₀ < 1
  A_nonneg : 0 ≤ A
  /-- (a) -/
  norm_nhat : ∀ p ∈ frontier Ω, ‖nhat p‖ = 1
  /-- (b) -/
  mem : ∀ p ∈ frontier Ω, ∀ h : ℝ, 0 < h → h ≤ s₀ → p + h • nhat p ∈ Ω
  /-- (b) -/
  half_le_bdist : ∀ p ∈ frontier Ω, ∀ h : ℝ, 0 < h → h ≤ s₀ → h / 2 ≤ bdist Ω (p + h • nhat p)
  /-- (b) -/
  bdist_le : ∀ p ∈ frontier Ω, ∀ h : ℝ, 0 < h → h ≤ s₀ → bdist Ω (p + h • nhat p) ≤ h
  /-- (c) -/
  dist_le : ∀ p ∈ frontier Ω, ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ s₀ →
    kobayashiDist Ω (p + s • nhat p) (p + t • nhat p) ≤ 1 / 2 * Real.log (t / s) + A
  /-- (c) -/
  curve : ∀ p ∈ frontier Ω, ∀ s t : ℝ, 0 < s → s ≤ t → t ≤ s₀ →
    ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω (p + s • nhat p) (p + t • nhat p) σ ∧
      gaugeLength (kobayashiRoyden Ω) σ ≠ ⊤
  /-- (d) -/
  nhat_close : ∀ p ∈ frontier Ω, ∀ p' ∈ frontier Ω, ‖p - p'‖ ≤ s₀ → ‖nhat p - nhat p'‖ ≤ 1 / 16
  /-- (e) -/
  foot : ∀ x ∈ Ω, bdist Ω x < s₀ → ∃ p ∈ frontier Ω, x = p + bdist Ω x • nhat p

end CConvexGromov.Standard.NikolovAndreev
