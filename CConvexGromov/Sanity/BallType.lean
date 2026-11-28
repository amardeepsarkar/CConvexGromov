import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Sanity.Ball
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Sanity instances on the unit ball and unit disc: smooth boundary and D'Angelo one-type

This file verifies that the boundary regularity definitions in `Foundations/Domains.lean` and the
D'Angelo type definitions in `Foundations/FiniteType.lean` evaluate to their textbook values on the
unit ball `Metric.ball (0 : Cn n) 1` in `ℂⁿ` and the unit disc `Metric.ball (0 : Cn 1) 1` in `ℂ¹`,
with **zero custom axioms** (not even `Cited.oneType_independent`):

* `ball_isLocalDefiningFunction`: `ρ(z) = ‖z‖ ^ 2 - 1` is a `C^∞` local defining function for
 `Metric.ball (0 : Cn n) 1` at every boundary point `p ∈ frontier (Metric.ball (0 : Cn n) 1)`.
* `ball_hasSmoothBoundary`: `HasSmoothBoundary (Metric.ball (0 : Cn n) 1)` for every `n : ℕ`.
* `ball_oneType`: `oneType (Metric.ball (0 : Cn n) 1) p = 2` for `2 ≤ n` and every
 `p ∈ frontier (Metric.ball (0 : Cn n) 1)`.
* `disc_oneType`: `oneType (Metric.ball (0 : Cn 1) 1) p = 1` for every
 `p ∈ frontier (Metric.ball (0 : Cn 1) 1)`, showing that `2 ≤ n` in `ball_oneType` is sharp.
* `ball_maxType`, `disc_maxType`, `ball_maxType_zero`, and `ball_isFiniteType`: global maximal
 type `maxType` and `IsFiniteType` for the unit ball in all dimensions `n : ℕ`.
* `ball_planeType_one` and `ball_maxLineType`: complex affine line type `planeType · 1` and
 `maxLineType` equal `2` on the unit ball for `2 ≤ n`.
-/

namespace CConvexGromov.Sanity

open CConvexGromov Set Filter
open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ### Part 1: Frontier geometry and local defining function `‖z‖² - 1` -/

/-- At dimension `n = 0`, `Metric.ball (0 : Cn 0) 1 = Set.univ` has empty frontier. -/
theorem ball_frontier_zero : frontier (Metric.ball (0 : Cn 0) 1) = ∅ := by
  have huniv : Metric.ball (0 : Cn 0) 1 = Set.univ := by
    ext x
    simp [Subsingleton.elim x 0]
  rw [huniv, frontier_univ]

/-- Any boundary point `p ∈ frontier (Metric.ball (0 : Cn n) 1)` forces `1 ≤ n` (since the
`n = 0` frontier is empty). -/
lemma one_le_of_mem_ball_frontier {n : ℕ} {p : Cn n}
    (hp : p ∈ frontier (Metric.ball (0 : Cn n) 1)) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [ball_frontier_zero] at hp
    exact hp.elim
  · exact hn

/-- Every point on `frontier (Metric.ball (0 : Cn n) 1)` has unit Euclidean norm `‖p‖ = 1`. -/
theorem norm_eq_one_of_mem_ball_frontier {n : ℕ} {p : Cn n}
    (hp : p ∈ frontier (Metric.ball (0 : Cn n) 1)) : ‖p‖ = 1 := by
  have hn : 1 ≤ n := one_le_of_mem_ball_frontier hp
  rw [ball_frontier hn] at hp
  simpa using hp

private lemma fderiv_ballDefining_ne_zero {n : ℕ} {p : Cn n} (hp : ‖p‖ = 1) :
    fderiv ℝ (fun z : Cn n => ‖z‖ ^ 2 - 1) p ≠ 0 := by
  let q : Cn n → ℂ := fun z => ⟪z, z⟫_ℂ
  have hq_diff : DifferentiableAt ℝ q p :=
    differentiableAt_id.inner ℂ differentiableAt_id
  have hq_apply : fderiv ℝ q p p = ⟪p, p⟫_ℂ + ⟪p, p⟫_ℂ := by
    have h := fderiv_inner_apply ℂ (differentiableAt_id (x := p)) (differentiableAt_id (x := p)) p
    have hid : fderiv ℝ (id : Cn n → Cn n) p = ContinuousLinearMap.id ℝ (Cn n) :=
      (hasFDerivAt_id p).fderiv
    simpa only [q, id_eq, hid, ContinuousLinearMap.id_apply] using h
  have hnorm_eq : (fun z : Cn n => ‖z‖ ^ 2) = Complex.reCLM ∘ q := by
    ext z
    simp only [Function.comp_apply, q, Complex.reCLM_apply, ← RCLike.re_eq_complex_re,
      inner_self_eq_norm_sq]
  have hsq_fderiv : HasFDerivAt (fun z : Cn n => ‖z‖ ^ 2)
      (Complex.reCLM.comp (fderiv ℝ q p)) p := by
    rw [hnorm_eq]
    exact Complex.reCLM.hasFDerivAt.comp p hq_diff.hasFDerivAt
  have h_fderiv : HasFDerivAt (fun z : Cn n => ‖z‖ ^ 2 - 1)
      (Complex.reCLM.comp (fderiv ℝ q p)) p :=
    hsq_fderiv.sub_const (1 : ℝ)
  intro h0
  have hval : fderiv ℝ (fun z : Cn n => ‖z‖ ^ 2 - 1) p p = 0 := by simp [h0]
  rw [h_fderiv.fderiv] at hval
  simp only [ContinuousLinearMap.comp_apply, hq_apply, map_add, Complex.reCLM_apply,
    ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, hp, one_pow] at hval
  norm_num at hval

/-- Sanity check for `CConvexGromov.IsLocalDefiningFunction` (`Foundations/Domains.lean`):
`ρ(z) = ‖z‖ ^ 2 - 1` is a global `C^∞` defining function for the unit ball at every boundary
point `p ∈ frontier (Metric.ball (0 : Cn n) 1)`. -/
theorem ball_isLocalDefiningFunction {n : ℕ} {p : Cn n}
    (hp : p ∈ frontier (Metric.ball (0 : Cn n) 1)) :
    IsLocalDefiningFunction ∞ (Metric.ball (0 : Cn n) 1) p (fun z => ‖z‖ ^ 2 - 1) := by
  refine ⟨Set.univ, Filter.univ_mem, ?_, ?_, fderiv_ballDefining_ne_zero
    (norm_eq_one_of_mem_ball_frontier hp)⟩
  · exact ((contDiff_norm_sq ℂ).sub contDiff_const).contDiffOn
  · intro x _
    rw [Metric.mem_ball, dist_zero_right, sub_lt_zero, sq_lt_one_iff₀ (norm_nonneg x)]

/-- Sanity check for `CConvexGromov.HasSmoothBoundary` (`Foundations/Domains.lean`):
the unit ball `Metric.ball (0 : Cn n) 1` in `ℂⁿ` has smooth (`C^∞`) boundary for every `n : ℕ`. -/
theorem ball_hasSmoothBoundary (n : ℕ) :
    HasSmoothBoundary (Metric.ball (0 : Cn n) 1) :=
  fun _ hp => ⟨fun z => ‖z‖ ^ 2 - 1, ball_isLocalDefiningFunction hp⟩

/-! ### Part 2: 1D real iterated-derivative and analytic Taylor tools -/

/-- Leibniz shortcut at `0`: the `m`-th real derivative of `t ↦ t ^ m * φ t` at `t = 0` is
`m! * φ 0`. -/
private lemma iteratedDeriv_pow_mul_zero {m : ℕ} {φ : ℝ → ℝ} (hφ : ContDiffAt ℝ m φ 0) :
    iteratedDeriv m (fun t : ℝ => t ^ m * φ t) 0 = (m.factorial : ℝ) * φ 0 := by
  rw [iteratedDeriv_fun_mul (by fun_prop) hφ]
  simp only [iteratedDeriv_fun_pow_zero]
  simp

/-- Iterated derivative of a finite sum of `C^m` functions at `0`. -/
private lemma iteratedDeriv_finset_sum_zero {ι : Type*} (s : Finset ι) {m : ℕ}
    {f : ι → ℝ → ℝ} (hf : ∀ j ∈ s, ContDiffAt ℝ m (f j) 0) :
    ContDiffAt ℝ m (fun t : ℝ => ∑ j ∈ s, f j t) 0 ∧
      iteratedDeriv m (fun t : ℝ => ∑ j ∈ s, f j t) 0 =
        ∑ j ∈ s, iteratedDeriv m (f j) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      refine ⟨contDiffAt_const, ?_⟩
      rcases m with _ | m <;> simp
  | insert a s ha ih =>
      rcases ih (fun j hj => hf j (Finset.mem_insert_of_mem hj)) with ⟨hcd_s, hder_s⟩
      have hcd_a : ContDiffAt ℝ m (f a) 0 := hf a (Finset.mem_insert_self a s)
      have hfun_eq : (fun t : ℝ => ∑ j ∈ insert a s, f j t) =
          fun t : ℝ => f a t + ∑ j ∈ s, f j t := by
        ext t
        exact Finset.sum_insert ha
      rw [hfun_eq, Finset.sum_insert ha]
      exact ⟨hcd_a.add hcd_s, (iteratedDeriv_fun_add hcd_a hcd_s).trans (by rw [hder_s])⟩

/-- Smoothness of a `C^∞` map on `ℂ` restricted to a real ray `t ↦ (t : ℂ) * u` at `t = 0`. -/
private lemma contDiffAt_comp_ray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℂ → E} (hF : ContDiffAt ℝ ∞ F 0) (m : ℕ) (u : ℂ) :
    ContDiffAt ℝ m (fun t : ℝ => F ((t : ℂ) * u)) 0 := by
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hcomp_eq : (fun t : ℝ => F ((t : ℂ) * u)) = F ∘ L := by
    ext t
    simp [L, Complex.real_smul]
  have hFL0 : ContDiffAt ℝ m F (L 0) := by
    simpa [L] using (hF.of_le (by simp) : ContDiffAt ℝ m F 0)
  rw [hcomp_eq]
  exact hFL0.comp 0 L.contDiff.contDiffAt

/-- Restriction to a real line `t ↦ (t : ℂ) * u`: if `F : ℂ → ℝ` is `C^∞` at `0` and
`iteratedFDeriv ℝ m F 0 = 0`, then `t ↦ F ((t : ℂ) * u)` has vanishing `m`-th derivative at `0`. -/
private lemma iteratedDeriv_comp_ray_eq_zero {F : ℂ → ℝ} (hF : ContDiffAt ℝ ∞ F 0)
    {m : ℕ} (hm0 : iteratedFDeriv ℝ m F 0 = 0) (u : ℂ) :
    ContDiffAt ℝ m (fun t : ℝ => F ((t : ℂ) * u)) 0 ∧
      iteratedDeriv m (fun t : ℝ => F ((t : ℂ) * u)) 0 = 0 := by
  refine ⟨contDiffAt_comp_ray hF m u, ?_⟩
  let L : ℝ →L[ℝ] ℂ := (ContinuousLinearMap.id ℝ ℝ).smulRight u
  have hcomp_eq : (fun t : ℝ => F ((t : ℂ) * u)) = F ∘ L := by
    ext t
    simp [L, Complex.real_smul]
  have hcd_within : ContDiffWithinAt ℝ ∞ F Set.univ 0 := hF.contDiffWithinAt
  rcases hcd_within.contDiffOn' (m := (m : WithTop ℕ∞)) (by simp) (by simp) with
    ⟨O, hO_open, h0O, hcdO'⟩
  have hcdO : ContDiffOn ℝ m F O := by simpa using hcdO'
  let V : Set ℝ := L ⁻¹' O
  have hV_open : IsOpen V := hO_open.preimage L.continuous
  have h0V : (0 : ℝ) ∈ V := by simpa [V, L] using h0O
  have hfderiv_ray : iteratedFDeriv ℝ m (F ∘ L) 0 = 0 := by
    rw [← iteratedFDerivWithin_of_isOpen m hV_open h0V,
      L.iteratedFDerivWithin_comp_right hcdO hO_open.uniqueDiffOn hV_open.uniqueDiffOn
        (by simpa [L] using h0O) le_rfl]
    simp only [L, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, zero_smul,
      iteratedFDerivWithin_of_isOpen m hO_open h0O, hm0]
    ext
    simp
  rw [hcomp_eq, iteratedDeriv, hfderiv_ray]
  simp

/-- Finite complex Taylor expansion with analytic remainder at `0`: every `H : ℂ → ℂ` analytic at
`0` decomposes locally as `∑_{d < M} c d * ζ ^ d + ζ ^ M * R ζ` with `R` analytic at `0`. -/
private lemma analyticAt_taylor_decomp (M : ℕ) {H : ℂ → ℂ} (hH : AnalyticAt ℂ H 0) :
    ∃ (c : ℕ → ℂ) (R : ℂ → ℂ), AnalyticAt ℂ R 0 ∧
      (0 < M → c 0 = H 0) ∧
      ∀ᶠ ζ in 𝓝 (0 : ℂ), H ζ = (∑ d ∈ Finset.range M, c d * ζ ^ d) + ζ ^ M * R ζ := by
  induction M generalizing H with
  | zero =>
      exact ⟨fun _ => 0, H, hH, fun h => (Nat.not_lt_zero 0 h).elim,
        Eventually.of_forall fun ζ => by simp⟩
  | succ M ih =>
      have hsub_an : AnalyticAt ℂ (fun ζ => H ζ - H 0) 0 := hH.sub analyticAt_const
      have h1 : (1 : ℕ∞) ≤ analyticOrderAt (fun ζ => H ζ - H 0) 0 :=
        Order.one_le_iff_ne_zero.mpr (analyticOrderAt_ne_zero.mpr ⟨hsub_an, sub_self (H 0)⟩)
      rcases (natCast_le_analyticOrderAt hsub_an (n := 1)).mp h1 with ⟨H₁, hH₁_an, hH₁_eq⟩
      rcases ih hH₁_an with ⟨c₁, R, hR_an, _, hH₁_decomp⟩
      let c : ℕ → ℂ := fun d => match d with | 0 => H 0 | d + 1 => c₁ d
      refine ⟨c, R, hR_an, fun _ => rfl, ?_⟩
      filter_upwards [hH₁_eq, hH₁_decomp] with ζ hζ₁ hζ₂
      have hHζ : H ζ = H 0 + ζ * H₁ ζ := by
        have h' : H ζ - H 0 = ζ * H₁ ζ := by simpa using hζ₁
        exact eq_add_of_sub_eq' h'
      rw [hHζ, hζ₂, Finset.sum_range_succ']
      simp only [c, pow_zero, mul_one, mul_add, Finset.mul_sum]
      have hsum : (∑ x ∈ Finset.range M, ζ * (c₁ x * ζ ^ x)) =
          ∑ x ∈ Finset.range M, c₁ x * ζ ^ (x + 1) :=
        Finset.sum_congr rfl fun x _ => by rw [pow_succ]; ring
      rw [hsum]
      ring

/-! ### Part 3: Root-of-unity cancellation and upper bound `oneTypeWith ≤ 2` -/

/-- Primitive `N`-th root of unity `exp(2πi / N)` in `ℂ`. -/
private noncomputable def primRootC (N : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / N)

/-- Root-of-unity geometric cancellation: for `N ≥ 1`, `ζ₀ = exp(2πi / N)`, and `1 ≤ d < N`,
`∑_{j < N} (ζ₀ ^ j) ^ d = 0`. -/
private lemma sum_primRootC_pow_eq_zero {N d : ℕ} (hN : N ≠ 0) (hd_pos : 0 < d) (hd_lt : d < N) :
    ∑ j ∈ Finset.range N, (primRootC N ^ j) ^ d = 0 := by
  have h_pow : ∀ m : ℕ, primRootC N ^ m = Complex.exp (2 * Real.pi * Complex.I * m / N) :=
    fun m => by
      dsimp [primRootC]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
  have hN1 : primRootC N ^ N = 1 := by
    rw [h_pow N, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN), Complex.exp_two_pi_mul_I]
  have hd_ne : primRootC N ^ d ≠ 1 := by
    intro heq
    rw [h_pow d, Complex.exp_two_pi_mul_I_mul_div_eq_one_iff hN] at heq
    exact Nat.not_dvd_of_pos_of_lt hd_pos hd_lt heq
  have hcomm : (∑ j ∈ Finset.range N, (primRootC N ^ j) ^ d) =
      ∑ j ∈ Finset.range N, (primRootC N ^ d) ^ j :=
    Finset.sum_congr rfl fun j _ => pow_right_comm (primRootC N) j d
  rw [hcomm, geom_sum_eq hd_ne, ← pow_right_comm (primRootC N) N d, hN1, one_pow,
    sub_self, zero_div]

/-- Even power of the complex modulus along a unit-direction real ray: for `‖u‖ = 1` and `t : ℝ`,
`‖((t : ℂ) * u) ^ k • w‖ ^ 2 = t ^ (2 * k) * ‖w‖ ^ 2`. -/
private lemma norm_ray_pow_smul_sq {n : ℕ} {u : ℂ} (hu : ‖u‖ = 1) (k : ℕ) (t : ℝ) (w : Cn n) :
    ‖(((t : ℂ) * u) ^ k) • w‖ ^ 2 = t ^ (2 * k) * ‖w‖ ^ 2 := by
  rw [norm_smul, mul_pow, norm_pow, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu, mul_one,
    ← pow_mul, mul_comm k 2, pow_mul, sq_abs, ← pow_mul]

/-- Key contact-order bound on the unit sphere: if `‖p‖ = 1` and `γ` is a nonconstant holomorphic
curve germ through `p` of multiplicity `k` at `0`, then `‖γ ζ‖ ^ 2 - 1` has real vanishing order
at most `2 * k` at `0`. -/
private lemma realVanishingOrder_ballDefining_comp_le {n : ℕ} {p : Cn n} (hp : ‖p‖ = 1)
    {γ : ℂ → Cn n} (hγ : IsHolCurveGerm p γ) {k : ℕ} (hk_pos : 0 < k)
    (hk : analyticOrderAt (fun ζ => γ ζ - p) 0 = k) :
    realVanishingOrder ((fun z : Cn n => ‖z‖ ^ 2 - 1) ∘ γ) 0 ≤ (2 * k : ℕ) := by
  set ρ : Cn n → ℝ := fun z => ‖z‖ ^ 2 - 1
  rcases ((hγ.1.sub analyticAt_const).analyticOrderAt_eq_natCast.mp hk) with
    ⟨g, hg_an, hg0_ne, hγ_eq⟩
  have hγ_eq' : ∀ᶠ ζ in 𝓝 (0 : ℂ), γ ζ = p + ζ ^ k • g ζ := by
    filter_upwards [hγ_eq] with ζ hζ
    exact eq_add_of_sub_eq' (by simpa using hζ)
  -- Harmonic cross-term H(ζ) = ⟪p, ζ^k • g ζ⟫_ℂ is complex-analytic at 0 with H(0) = 0.
  let H : ℂ → ℂ := fun ζ => ζ ^ k * ⟪p, g ζ⟫_ℂ
  have h_inner_an : AnalyticAt ℂ (fun ζ => ⟪p, g ζ⟫_ℂ) 0 :=
    ((innerSL ℂ p).analyticAt (g 0)).comp hg_an
  have hH_an : AnalyticAt ℂ H 0 := (analyticAt_id.pow k).mul h_inner_an
  have hH0 : H 0 = 0 := by simp [H, zero_pow hk_pos.ne']
  let N : ℕ := 2 * k + 1
  have hN_pos : 0 < N := by omega
  have hN_ne : N ≠ 0 := hN_pos.ne'
  rcases analyticAt_taylor_decomp N hH_an with ⟨c, R, hR_an, hc0_eq, hH_decomp⟩
  have hc0 : c 0 = 0 := (hc0_eq hN_pos).trans hH0
  -- Choose r > 0 so both local decompositions hold on Metric.ball 0 r.
  rcases Metric.eventually_nhds_iff.mp (hγ_eq'.and hH_decomp) with ⟨r, hr_pos, hball⟩
  let ζ₀ : ℂ := primRootC N
  have hζ₀_norm : ‖ζ₀‖ = 1 := by
    dsimp [ζ₀, primRootC]
    have heq : (2 * Real.pi * Complex.I / N : ℂ) = ((2 * Real.pi / N : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [heq]
    exact Complex.norm_exp_ofReal_mul_I _
  have hζ₀j_norm : ∀ j : ℕ, ‖ζ₀ ^ j‖ = 1 := fun j => by rw [norm_pow, hζ₀_norm, one_pow]
  have hζ₀N : ζ₀ ^ N = 1 := by
    have heq : ζ₀ ^ N = Complex.exp (2 * Real.pi * Complex.I * N / N) := by
      dsimp [ζ₀, primRootC]
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    rw [heq, mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr hN_ne), Complex.exp_two_pi_mul_I]
  -- Average (ρ ∘ γ)(t * ζ₀^j) over j ∈ range N.
  let S : ℝ → ℝ := fun t => ∑ j ∈ Finset.range N, (ρ ∘ γ) ((t : ℂ) * ζ₀ ^ j)
  let Φ : ℝ → ℝ := fun t =>
    t * (∑ j ∈ Finset.range N, 2 * (R ((t : ℂ) * ζ₀ ^ j)).re) +
      ∑ j ∈ Finset.range N, ‖g ((t : ℂ) * ζ₀ ^ j)‖ ^ 2
  have hS_eq : S =ᶠ[𝓝 (0 : ℝ)] fun t => t ^ (2 * k) * Φ t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
    have ht_abs : |t| < r := by simpa [Real.dist_eq] using ht
    have h_pt : ∀ j : ℕ, dist ((t : ℂ) * ζ₀ ^ j) 0 < r := fun j => by
      rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, hζ₀j_norm j, mul_one]
      exact ht_abs
    -- Expand each summand (ρ ∘ γ)(t * ζ₀^j).
    have hterm : ∀ j : ℕ, (ρ ∘ γ) ((t : ℂ) * ζ₀ ^ j) =
        2 * (H ((t : ℂ) * ζ₀ ^ j)).re + t ^ (2 * k) * ‖g ((t : ℂ) * ζ₀ ^ j)‖ ^ 2 := fun j => by
      rcases hball (h_pt j) with ⟨hγ_j, _⟩
      dsimp [ρ, H]
      rw [hγ_j, norm_add_sq (𝕜 := ℂ), hp, one_pow, inner_smul_right, RCLike.re_eq_complex_re,
        norm_ray_pow_smul_sq (hζ₀j_norm j) k t (g ((t : ℂ) * ζ₀ ^ j))]
      ring
    -- Sum of H(t * ζ₀^j) over j ∈ range N kills all powers < N!
    have hH_sum : ∑ j ∈ Finset.range N, H ((t : ℂ) * ζ₀ ^ j) =
        (t : ℂ) ^ N * ∑ j ∈ Finset.range N, R ((t : ℂ) * ζ₀ ^ j) := by
      have hrewrite : ∀ j ∈ Finset.range N, H ((t : ℂ) * ζ₀ ^ j) =
          (∑ d ∈ Finset.range N, c d * (t : ℂ) ^ d * (ζ₀ ^ j) ^ d) +
            (t : ℂ) ^ N * R ((t : ℂ) * ζ₀ ^ j) := by
        intro j _
        rcases hball (h_pt j) with ⟨_, hH_j⟩
        rw [hH_j, mul_pow, ← pow_right_comm ζ₀ N j, hζ₀N, one_pow, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [mul_pow]
        ring
      rw [Finset.sum_congr rfl hrewrite, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hpoly_zero : ∑ j ∈ Finset.range N,
          ∑ d ∈ Finset.range N, c d * (t : ℂ) ^ d * (ζ₀ ^ j) ^ d = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun d hd => ?_
        rw [← Finset.mul_sum]
        rcases Nat.eq_zero_or_pos d with rfl | hd_pos
        · simp [hc0]
        · have hd_lt : d < N := Finset.mem_range.mp hd
          rw [sum_primRootC_pow_eq_zero hN_ne hd_pos hd_lt, mul_zero]
      rw [hpoly_zero, zero_add]
    have hre_sum : ∑ j ∈ Finset.range N, 2 * (H ((t : ℂ) * ζ₀ ^ j)).re =
        t ^ (2 * k) * (t * ∑ j ∈ Finset.range N, 2 * (R ((t : ℂ) * ζ₀ ^ j)).re) := by
      have h1 : ∑ j ∈ Finset.range N, 2 * (H ((t : ℂ) * ζ₀ ^ j)).re =
          2 * (∑ j ∈ Finset.range N, H ((t : ℂ) * ζ₀ ^ j)).re := by
        rw [← Finset.mul_sum, Complex.re_sum]
      rw [h1, hH_sum]
      have htN : (t : ℂ) ^ N = ((t ^ N : ℝ) : ℂ) := (Complex.ofReal_pow t N).symm
      rw [htN, Complex.re_ofReal_mul, Complex.re_sum, ← Finset.mul_sum]
      have ht_pow : t ^ N = t ^ (2 * k) * t := pow_succ t (2 * k)
      rw [ht_pow]
      ring
    have hnorm_sum : ∑ j ∈ Finset.range N, t ^ (2 * k) * ‖g ((t : ℂ) * ζ₀ ^ j)‖ ^ 2 =
        t ^ (2 * k) * ∑ j ∈ Finset.range N, ‖g ((t : ℂ) * ζ₀ ^ j)‖ ^ 2 :=
      (Finset.mul_sum _ _ _).symm
    dsimp only [S, Φ]
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, hre_sum, hnorm_sum]
    ring
  -- Φ is smooth at t = 0 and Φ(0) = N * ‖g 0‖^2 > 0.
  have hR_cd : ContDiffAt ℝ ∞ R 0 := (hR_an.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hg_cd : ContDiffAt ℝ ∞ g 0 := (hg_an.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hΦ_cd : ContDiffAt ℝ (2 * k) Φ 0 := by
    dsimp [Φ]
    have hsum1 : ContDiffAt ℝ (2 * k)
        (fun t : ℝ => ∑ j ∈ Finset.range N, 2 * (R ((t : ℂ) * ζ₀ ^ j)).re) 0 := by
      refine (iteratedDeriv_finset_sum_zero (Finset.range N) (m := 2 * k) fun j _ => ?_).1
      have hRj : ContDiffAt ℝ (2 * k) (fun t : ℝ => R ((t : ℂ) * ζ₀ ^ j)) 0 :=
        contDiffAt_comp_ray hR_cd (2 * k) (ζ₀ ^ j)
      exact contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp 0 hRj)
    have hsum2 : ContDiffAt ℝ (2 * k)
        (fun t : ℝ => ∑ j ∈ Finset.range N, ‖g ((t : ℂ) * ζ₀ ^ j)‖ ^ 2) 0 := by
      refine (iteratedDeriv_finset_sum_zero (Finset.range N) (m := 2 * k) fun j _ => ?_).1
      exact (contDiffAt_comp_ray hg_cd (2 * k) (ζ₀ ^ j)).norm_sq ℂ
    exact (contDiffAt_id.mul hsum1).add hsum2
  have hΦ0 : Φ 0 = (N : ℝ) * ‖g 0‖ ^ 2 := by
    simp [Φ]
  have hder_S_pos : 0 < iteratedDeriv (2 * k) S 0 := by
    rw [hS_eq.iteratedDeriv_eq (2 * k), iteratedDeriv_pow_mul_zero hΦ_cd, hΦ0]
    have hg0_pos : 0 < ‖g 0‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hg0_ne)
    have hfac_pos : 0 < ((2 * k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
    have hN_real_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN_pos
    positivity
  -- Hence iteratedFDeriv ℝ (2 * k) (ρ ∘ γ) 0 ≠ 0!
  have hργ_cd : ContDiffAt ℝ ∞ (ρ ∘ γ) 0 := by
    have hρ_cd : ContDiff ℝ ∞ ρ := (contDiff_norm_sq ℂ).sub contDiff_const
    have hγ_cd : ContDiffAt ℝ ∞ γ 0 := (hγ.1.restrictScalars (𝕜 := ℝ)).contDiffAt
    exact (hρ_cd.contDiffAt (x := γ 0)).comp 0 hγ_cd
  have h_fderiv_ne : iteratedFDeriv ℝ (2 * k) (ρ ∘ γ) 0 ≠ 0 := by
    intro h0
    have hall : ∀ j ∈ Finset.range N,
        ContDiffAt ℝ (2 * k) (fun t : ℝ => (ρ ∘ γ) ((t : ℂ) * ζ₀ ^ j)) 0 ∧
          iteratedDeriv (2 * k) (fun t : ℝ => (ρ ∘ γ) ((t : ℂ) * ζ₀ ^ j)) 0 = 0 :=
      fun j _ => iteratedDeriv_comp_ray_eq_zero hργ_cd h0 (ζ₀ ^ j)
    have hS0 : iteratedDeriv (2 * k) S 0 = 0 := by
      dsimp only [S]
      rw [(iteratedDeriv_finset_sum_zero (Finset.range N) fun j hj => (hall j hj).1).2]
      exact Finset.sum_eq_zero fun j hj => (hall j hj).2
    linarith
  exact realVanishingOrder_le_natCast h_fderiv_ne

/-- At every unit vector `p : Cn n` (`‖p‖ = 1`), `oneTypeWith (fun z => ‖z‖ ^ 2 - 1) p ≤ 2`. -/
theorem oneTypeWith_ballDefining_le_two {n : ℕ} {p : Cn n} (hp : ‖p‖ = 1) :
    oneTypeWith (fun z : Cn n => ‖z‖ ^ 2 - 1) p ≤ 2 := by
  rw [oneTypeWith_le_iff]
  intro γ hγ
  rcases hγ.exists_pos_analyticOrderAt with ⟨k, hk_pos, hk_eq⟩
  have hvan := realVanishingOrder_ballDefining_comp_le hp hγ hk_pos hk_eq
  unfold contactRatio
  rw [hk_eq]
  calc (realVanishingOrder ((fun z : Cn n => ‖z‖ ^ 2 - 1) ∘ γ) 0 : ℝ≥0∞) / (k : ℝ≥0∞)
      ≤ ((2 * k : ℕ) : ℝ≥0∞) / (k : ℝ≥0∞) := by
        gcongr
        exact ENat.toENNReal_mono hvan
    _ = 2 * (k : ℝ≥0∞) / (k : ℝ≥0∞) := by simp [Nat.cast_mul]
    _ = 2 := ENNReal.mul_div_cancel_right
        (Nat.cast_ne_zero.mpr hk_pos.ne') (ENNReal.natCast_ne_top k)

/-! ### Part 4: `ball_oneType`, `disc_oneType`, `ball_maxType`, and `ball_isFiniteType` -/

/-- Sanity check for `CConvexGromov.oneType` (`Foundations/FiniteType.lean`):
at every boundary point `p ∈ frontier (Metric.ball (0 : Cn n) 1)` in `ℂⁿ` (`2 ≤ n`),
the D'Angelo one-type of the unit ball equals `2`. -/
theorem ball_oneType {n : ℕ} (hn : 2 ≤ n) {p : Cn n}
    (hp : p ∈ frontier (Metric.ball (0 : Cn n) 1)) :
    oneType (Metric.ball (0 : Cn n) 1) p = 2 := by
  apply le_antisymm
  · exact (oneType_le_oneTypeWith (ball_isLocalDefiningFunction hp)).trans
      (oneTypeWith_ballDefining_le_two (norm_eq_one_of_mem_ball_frontier hp))
  · exact two_le_oneType hn hp

/-- Helper for `disc_oneType`: for any nonzero `c : ℂ` and `k ≥ 1`, there is a unit complex
number `u` (`‖u‖ = 1`) with `(u ^ k * c).re ≠ 0`. -/
private lemma exists_unit_pow_mul_re_ne_zero {c : ℂ} (hc : c ≠ 0) {k : ℕ} (hk : 0 < k) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ (u ^ k * c).re ≠ 0 := by
  by_cases hre : c.re ≠ 0
  · refine ⟨1, norm_one, ?_⟩
    simpa using hre
  · push Not at hre
    have him : c.im ≠ 0 := by
      intro him0
      apply hc
      apply Complex.ext <;> simp [hre, him0]
    let u : ℂ := Complex.exp (((Real.pi / (2 * k) : ℝ) : ℂ) * Complex.I)
    have hu_norm : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    have huk : u ^ k = Complex.I := by
      dsimp [u]
      rw [← Complex.exp_nat_mul]
      have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
      have harg : (k : ℂ) * (((Real.pi / (2 * k) : ℝ) : ℂ) * Complex.I) =
          ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
        push_cast
        field_simp [hk_ne]
      rw [harg, Complex.exp_mul_I]
      norm_cast
      simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
    refine ⟨u, hu_norm, ?_⟩
    rw [huk]
    simpa using him

/-- Sharp `n = 1` companion to `ball_oneType`: at every boundary point
`p ∈ frontier (Metric.ball (0 : Cn 1) 1)` of the unit disc in `ℂ¹`, the D'Angelo one-type is `1`
(since `ℂ¹` has zero-dimensional complex tangent space). -/
theorem disc_oneType {p : Cn 1} (hp : p ∈ frontier (Metric.ball (0 : Cn 1) 1)) :
    oneType (Metric.ball (0 : Cn 1) 1) p = 1 := by
  apply le_antisymm _ (one_le_oneType le_rfl hp)
  refine (oneType_le_oneTypeWith (ball_isLocalDefiningFunction hp)).trans ?_
  rw [oneTypeWith_le_iff]
  intro γ hγ
  have hp_norm : ‖p‖ = 1 := norm_eq_one_of_mem_ball_frontier hp
  rcases hγ.exists_pos_analyticOrderAt with ⟨k, hk_pos, hk_eq⟩
  rcases ((hγ.1.sub analyticAt_const).analyticOrderAt_eq_natCast.mp hk_eq) with
    ⟨g, hg_an, hg0_ne, hγ_eq⟩
  have hγ_eq' : ∀ᶠ ζ in 𝓝 (0 : ℂ), γ ζ = p + ζ ^ k • g ζ := by
    filter_upwards [hγ_eq] with ζ hζ
    exact eq_add_of_sub_eq' (by simpa using hζ)
  -- In Cn 1, ‖p‖ = 1 and g 0 ≠ 0 force ⟪p, g 0⟫_ℂ ≠ 0.
  have hp0_ne : p.ofLp 0 ≠ 0 := by
    intro h0
    have : ‖p‖ = 0 := by
      rw [EuclideanSpace.norm_eq]
      simp [h0]
    linarith
  have hg00_ne : (g 0).ofLp 0 ≠ 0 := by
    intro h0
    apply hg0_ne
    ext i
    fin_cases i
    exact h0
  have hc_ne : ⟪p, g 0⟫_ℂ ≠ 0 := by
    rw [PiLp.inner_apply]
    simp only [Fin.sum_univ_one, RCLike.inner_apply]
    exact mul_ne_zero hg00_ne fun h => hp0_ne ((starRingEnd ℂ).injective (by simp [h]))
  rcases exists_unit_pow_mul_re_ne_zero hc_ne hk_pos with ⟨u, hu_norm, hu_re⟩
  set ρ : Cn 1 → ℝ := fun z => ‖z‖ ^ 2 - 1
  let Ψ : ℝ → ℝ := fun t =>
    2 * (u ^ k * ⟪p, g ((t : ℂ) * u)⟫_ℂ).re + t ^ k * ‖g ((t : ℂ) * u)‖ ^ 2
  rcases Metric.eventually_nhds_iff.mp hγ_eq' with ⟨r, hr_pos, hball⟩
  have hray_eq : (fun t : ℝ => (ρ ∘ γ) ((t : ℂ) * u)) =ᶠ[𝓝 (0 : ℝ)] fun t => t ^ k * Ψ t := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t ht
    have ht_abs : |t| < r := by simpa [Real.dist_eq] using ht
    have hpt : dist ((t : ℂ) * u) 0 < r := by
      rw [dist_zero_right, norm_mul, Complex.norm_real, Real.norm_eq_abs, hu_norm, mul_one]
      exact ht_abs
    have hγ_t := hball hpt
    dsimp [ρ, Ψ]
    rw [hγ_t, norm_add_sq (𝕜 := ℂ), hp_norm, one_pow, inner_smul_right, RCLike.re_eq_complex_re,
      norm_ray_pow_smul_sq hu_norm k t (g ((t : ℂ) * u))]
    have htk : (((t : ℂ) * u) ^ k * ⟪p, g ((t : ℂ) * u)⟫_ℂ).re =
        t ^ k * (u ^ k * ⟪p, g ((t : ℂ) * u)⟫_ℂ).re := by
      rw [mul_pow, mul_assoc, ← Complex.ofReal_pow, Complex.re_ofReal_mul]
    rw [htk]
    have hpow2k : t ^ (2 * k) = t ^ k * t ^ k := by rw [two_mul, pow_add]
    rw [hpow2k]
    ring
  have hg_cd : ContDiffAt ℝ ∞ g 0 := (hg_an.restrictScalars (𝕜 := ℝ)).contDiffAt
  have hgu_cd : ContDiffAt ℝ k (fun t : ℝ => g ((t : ℂ) * u)) 0 :=
    contDiffAt_comp_ray hg_cd k u
  have h_inner_an : AnalyticAt ℂ (fun ζ => ⟪p, g ζ⟫_ℂ) 0 :=
    ((innerSL ℂ p).analyticAt (g 0)).comp hg_an
  have h_inner_cd : ContDiffAt ℝ ∞ (fun ζ => ⟪p, g ζ⟫_ℂ) 0 :=
    (h_inner_an.restrictScalars (𝕜 := ℝ)).contDiffAt
  have h_inner_u : ContDiffAt ℝ k (fun t : ℝ => ⟪p, g ((t : ℂ) * u)⟫_ℂ) 0 :=
    contDiffAt_comp_ray h_inner_cd k u
  have hΨ_cd : ContDiffAt ℝ k Ψ 0 := by
    dsimp [Ψ]
    have h1 : ContDiffAt ℝ k (fun t : ℝ => 2 * (u ^ k * ⟪p, g ((t : ℂ) * u)⟫_ℂ).re) 0 :=
      contDiffAt_const.mul (Complex.reCLM.contDiff.contDiffAt.comp 0 (contDiffAt_const.mul h_inner_u))
    have h2 : ContDiffAt ℝ k (fun t : ℝ => t ^ k * ‖g ((t : ℂ) * u)‖ ^ 2) 0 :=
      (contDiffAt_id.pow k).mul (hgu_cd.norm_sq ℂ)
    exact h1.add h2
  have hΨ0 : Ψ 0 = 2 * (u ^ k * ⟪p, g 0⟫_ℂ).re := by
    simp [Ψ, zero_pow hk_pos.ne']
  have hder_ne : iteratedDeriv k (fun t : ℝ => (ρ ∘ γ) ((t : ℂ) * u)) 0 ≠ 0 := by
    rw [hray_eq.iteratedDeriv_eq k, iteratedDeriv_pow_mul_zero hΨ_cd, hΨ0]
    exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))
      (mul_ne_zero two_ne_zero hu_re)
  have hργ_cd : ContDiffAt ℝ ∞ (ρ ∘ γ) 0 := by
    have hρ_cd : ContDiff ℝ ∞ ρ := (contDiff_norm_sq ℂ).sub contDiff_const
    have hγ_cd : ContDiffAt ℝ ∞ γ 0 := (hγ.1.restrictScalars (𝕜 := ℝ)).contDiffAt
    exact (hρ_cd.contDiffAt (x := γ 0)).comp 0 hγ_cd
  have hfderiv_ne : iteratedFDeriv ℝ k (ρ ∘ γ) 0 ≠ 0 := fun h0 =>
    hder_ne (iteratedDeriv_comp_ray_eq_zero hργ_cd h0 u).2
  have hvan : realVanishingOrder (ρ ∘ γ) 0 ≤ k := realVanishingOrder_le_natCast hfderiv_ne
  unfold contactRatio
  rw [hk_eq]
  calc (realVanishingOrder (ρ ∘ γ) 0 : ℝ≥0∞) / (k : ℝ≥0∞)
      ≤ (k : ℝ≥0∞) / (k : ℝ≥0∞) := by
        gcongr
        exact ENat.toENNReal_mono hvan
    _ = 1 := ENNReal.div_self (Nat.cast_ne_zero.mpr hk_pos.ne') (ENNReal.natCast_ne_top k)

/-- Sanity check for `CConvexGromov.maxType` (`Foundations/FiniteType.lean`):
for `2 ≤ n`, the maximal D'Angelo one-type of the unit ball `Metric.ball (0 : Cn n) 1` is `2`. -/
theorem ball_maxType {n : ℕ} (hn : 2 ≤ n) :
    maxType (Metric.ball (0 : Cn n) 1) = 2 := by
  apply le_antisymm
  · rw [maxType_le_iff]
    intro p hp
    exact (ball_oneType hn hp).le
  · exact two_le_maxType hn (ball_isBounded n) (ball_isDomain n)

/-- Maximal D'Angelo one-type of the unit disc `Metric.ball (0 : Cn 1) 1` in `ℂ¹` is `1`. -/
theorem disc_maxType :
    maxType (Metric.ball (0 : Cn 1) 1) = 1 := by
  apply le_antisymm
  · rw [maxType_le_iff]
    intro p hp
    exact (disc_oneType hp).le
  · exact one_le_maxType le_rfl (ball_isBounded 1) (ball_isDomain 1)

/-- Degenerate `n = 0` value of `maxType`: `frontier (Metric.ball (0 : Cn 0) 1) = ∅`, so
`maxType (Metric.ball (0 : Cn 0) 1) = 0`. -/
theorem ball_maxType_zero :
    maxType (Metric.ball (0 : Cn 0) 1) = 0 := by
  unfold maxType
  rw [ball_frontier_zero]
  simp

/-- Sanity check for `CConvexGromov.IsFiniteType` (`Foundations/FiniteType.lean`):
the unit ball `Metric.ball (0 : Cn n) 1` has finite D'Angelo type in every dimension `n : ℕ`. -/
theorem ball_isFiniteType (n : ℕ) :
    IsFiniteType (Metric.ball (0 : Cn n) 1) := by
  intro p hp
  have hn : 1 ≤ n := one_le_of_mem_ball_frontier hp
  rcases eq_or_lt_of_le hn with h1 | h2
  · subst h1
    rw [disc_oneType hp]
    exact ENNReal.one_lt_top
  · rw [ball_oneType h2 hp]
    exact ENNReal.ofNat_lt_top

/-- Sanity check for `CConvexGromov.planeType` (`Foundations/FiniteType.lean`):
for `2 ≤ n` and `p ∈ frontier (Metric.ball (0 : Cn n) 1)`, the complex affine line contact order
`planeType (Metric.ball (0 : Cn n) 1) 1 p` equals `2`. -/
theorem ball_planeType_one {n : ℕ} (hn : 2 ≤ n) {p : Cn n}
    (hp : p ∈ frontier (Metric.ball (0 : Cn n) 1)) :
    planeType (Metric.ball (0 : Cn n) 1) 1 p = 2 := by
  apply le_antisymm
  · exact (planeType_one_le_oneType (Metric.ball (0 : Cn n) 1) p).trans_eq (ball_oneType hn hp)
  · exact two_le_planeType (by omega) hp

/-- Sanity check for `CConvexGromov.maxLineType` (`Foundations/FiniteType.lean`):
for `2 ≤ n`, the maximal complex affine line contact order `maxLineType` of the unit ball is `2`. -/
theorem ball_maxLineType {n : ℕ} (hn : 2 ≤ n) :
    maxLineType (Metric.ball (0 : Cn n) 1) = 2 := by
  apply le_antisymm
  · exact (maxLineType_le_maxType (Metric.ball (0 : Cn n) 1)).trans_eq (ball_maxType hn)
  · exact two_le_maxPlaneType (by omega) (by omega) (ball_isBounded n) (ball_isDomain n)

end CConvexGromov.Sanity
