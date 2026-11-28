import CConvexGromov.Foundations.Kobayashi
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Proved API for `Foundations/Kobayashi.lean`

This file provides a proved interface for the Kobayashi–Royden metric, the Carathéodory–Reiffen
metric, and the directional and collar gauges defined in `CConvexGromov.Foundations.Kobayashi`, so
that downstream provers do not need to unfold the underlying `sInf`/`sSup` definitions.
-/

namespace CConvexGromov

open Metric Set MeasureTheory
open scoped ENNReal InnerProductSpace NNReal Topology

section CauchySchwarzEstimate

/-- Cauchy/Schwarz derivative estimate on a disc into any complete complex normed space:
if `f : ℂ → E` is holomorphic on `ball c R₁` (`R₁ > 0`) and maps `ball c R₁` into
`closedBall (f c) R₂`, then `‖deriv f c‖ ≤ R₂ / R₁`.
(Proved directly from `DifferentiableOn.deriv_eq_smul_circleIntegral` in
`Mathlib.Analysis.Complex.CauchyIntegral`, avoiding `Mathlib.Analysis.Complex.AbsMax`.) -/
theorem cauchy_norm_deriv_le_div_of_mapsTo_ball {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] {f : ℂ → E} {c : ℂ} {R₁ R₂ : ℝ}
    (hd : DifferentiableOn ℂ f (ball c R₁))
    (h_maps : MapsTo f (ball c R₁) (closedBall (f c) R₂)) (h₀ : 0 < R₁) :
    ‖deriv f c‖ ≤ R₂ / R₁ := by
  have hR₂ : 0 ≤ R₂ := by
    simpa using mem_closedBall.mp (h_maps (mem_ball_self h₀))
  have h_circle : ∀ r : ℝ, 0 < r → r < R₁ → ‖deriv f c‖ ≤ R₂ / r := by
    intro r hr hrR₁
    let g : ℂ → E := fun z => f z - f c
    have hg_diff : DifferentiableOn ℂ g (closedBall c r) :=
      (hd.mono (closedBall_subset_ball hrR₁)).sub_const (f c)
    have h_eq : ∮ z in C(c, r), (1 / (z - c) ^ 2) • g z =
        (2 * Real.pi * Complex.I) • deriv g c :=
      hg_diff.deriv_eq_smul_circleIntegral hr
    have hderiv_g : deriv g c = deriv f c := by
      have hf_at : DifferentiableAt ℂ f c := hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self h₀))
      exact (hf_at.hasDerivAt.sub_const (f c)).deriv
    rw [hderiv_g] at h_eq
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h_inv : deriv f c =
        (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C(c, r), (1 / (z - c) ^ 2) • g z := by
      rw [h_eq, inv_smul_smul₀ h2pi_ne]
    rw [h_inv]
    have h_est := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const
      (f := fun z => (1 / (z - c) ^ 2) • g z) (c := c) (R := r) (C := R₂ / r ^ 2) hr.le ?_
    · refine h_est.trans_eq ?_
      field_simp [hr.ne']
    · intro z hz
      have hzc : ‖z - c‖ = r := by simpa [dist_eq_norm] using mem_sphere.mp hz
      have hzb : z ∈ ball c R₁ := sphere_subset_closedBall hz |> closedBall_subset_ball hrR₁
      have hgz : ‖g z‖ ≤ R₂ := by simpa [g, dist_eq_norm] using mem_closedBall.mp (h_maps hzb)
      rw [norm_smul, one_div, norm_inv, norm_pow, hzc]
      rw [inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hgz (sq_nonneg r)
  by_contra! hgt
  have hd_pos : 0 < ‖deriv f c‖ := (div_nonneg hR₂ h₀.le).trans_lt hgt
  have hlt : R₂ / ‖deriv f c‖ < R₁ := by
    rw [div_lt_iff₀ hd_pos, mul_comm]
    exact (div_lt_iff₀ h₀).mp hgt
  let r : ℝ := (R₂ / ‖deriv f c‖ + R₁) / 2
  have hr_pos : 0 < r := by
    have : 0 ≤ R₂ / ‖deriv f c‖ := div_nonneg hR₂ hd_pos.le
    dsimp [r]; linarith
  have hr_lt : r < R₁ := by dsimp [r]; linarith
  have hle := h_circle r hr_pos hr_lt
  have hr_le : r ≤ R₂ / ‖deriv f c‖ := by
    rw [le_div_iff₀ hd_pos, mul_comm]
    exact (le_div_iff₀ hr_pos).mp hle
  dsimp [r] at hr_le
  linarith

/-- Directional Cauchy/Schwarz derivative estimate on a ball in `ℂⁿ`: if `f : Cn n → E` is
holomorphic on `ball z R₁` (`R₁ > 0`) and maps `ball z R₁` into `closedBall (f z) R₂`, then
`‖fderiv ℂ f z v‖ ≤ (R₂ / R₁) * ‖v‖`. -/
lemma cauchy_norm_fderiv_apply_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] {n : ℕ} {f : Cn n → E} {z : Cn n} {R₁ R₂ : ℝ}
    (hd : DifferentiableOn ℂ f (ball z R₁))
    (h_maps : MapsTo f (ball z R₁) (closedBall (f z) R₂)) (h₀ : 0 < R₁) (v : Cn n) :
    ‖fderiv ℂ f z v‖ ≤ (R₂ / R₁) * ‖v‖ := by
  have hR₂ : 0 ≤ R₂ := by
    simpa using mem_closedBall.mp (h_maps (mem_ball_self h₀))
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let g : ℂ → E := fun ζ => f (z + ζ • v)
    have hR' : 0 < R₁ / ‖v‖ := div_pos h₀ hv_pos
    have h_emb : MapsTo (fun ζ : ℂ => z + ζ • v) (ball 0 (R₁ / ‖v‖)) (ball z R₁) := by
      intro ζ hζ
      rw [mem_ball_zero_iff] at hζ
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul]
      exact (lt_div_iff₀ hv_pos).mp hζ
    have hg_diff : DifferentiableOn ℂ g (ball 0 (R₁ / ‖v‖)) :=
      hd.comp ((differentiable_const z).add (differentiable_id.smul_const v)).differentiableOn h_emb
    have hg_maps : MapsTo g (ball 0 (R₁ / ‖v‖)) (closedBall (g 0) R₂) := by
      have hg0 : g 0 = f z := by simp [g]
      rw [hg0]
      exact h_maps.comp h_emb
    have h_est := cauchy_norm_deriv_le_div_of_mapsTo_ball hg_diff hg_maps hR'
    have hf_at : DifferentiableAt ℂ f (z + (0 : ℂ) • v) := by
      simpa using hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self h₀))
    have hg_deriv : deriv g 0 = fderiv ℂ f z v := by
      have h_lin : HasDerivAt (fun ζ : ℂ => z + ζ • v) v (0 : ℂ) := by
        simpa [one_smul] using ((hasDerivAt_id (0 : ℂ)).smul_const v).const_add z
      have h_comp := (hf_at.hasFDerivAt.comp_hasDerivAt (0 : ℂ) h_lin).deriv
      have h0 : fderiv ℂ f (z + (0 : ℂ) • v) v = fderiv ℂ f z v := by simp
      exact h_comp.trans h0
    rw [hg_deriv, div_div_eq_mul_div] at h_est
    exact h_est.trans_eq (mul_div_right_comm R₂ ‖v‖ R₁)

end CauchySchwarzEstimate

section KobayashiRoyden

variable {m n : ℕ}

/-- The set of candidate norms defining `kobayashiRoyden Ω z v` is always bounded below by `0`. -/
lemma kobayashiRoyden_bddBelow (Ω : Set (Cn n)) (z v : Cn n) :
    BddBelow {r : ℝ | ∃ (f : ℂ → Cn n) (a : ℂ),
      DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) Ω ∧
      f 0 = z ∧ a • deriv f 0 = v ∧ r = ‖a‖} := by
  refine ⟨0, ?_⟩
  rintro r ⟨_, a, _, _, _, _, rfl⟩
  exact norm_nonneg a

/-- On an open set `Ω`, for every `z ∈ Ω` and `v ∈ ℂⁿ`, there exists a holomorphic disc into `Ω`
centred at `z` whose derivative at `0` scales to `v`. -/
lemma kobayashiRoyden_admissible_nonempty {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {z : Cn n}
    (hz : z ∈ Ω) (v : Cn n) :
    {r : ℝ | ∃ (f : ℂ → Cn n) (a : ℂ),
      DifferentiableOn ℂ f (ball 0 1) ∧ MapsTo f (ball 0 1) Ω ∧
      f 0 = z ∧ a • deriv f 0 = v ∧ r = ‖a‖}.Nonempty := by
  rcases eq_or_ne v 0 with rfl | hv
  · refine ⟨0, fun _ => z, 0, differentiableOn_const z, fun _ _ => hz, rfl, ?_, by simp⟩
    simp
  · rcases Metric.isOpen_iff.mp hΩ z hz with ⟨ε, hε, hball⟩
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let c : ℂ := ((ε / (2 * ‖v‖) : ℝ) : ℂ)
    let a : ℂ := ((2 * ‖v‖ / ε : ℝ) : ℂ)
    let f : ℂ → Cn n := fun ζ => z + (c * ζ) • v
    refine ⟨‖a‖, f, a, ?_, ?_, ?_, ?_, rfl⟩
    · refine Differentiable.differentiableOn ?_
      exact (differentiable_const z).add (((differentiable_id.const_mul c)).smul_const v)
    · intro ζ hζ
      apply hball
      rw [mem_ball_zero_iff] at hζ
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul]
      have hc_norm : ‖c‖ = ε / (2 * ‖v‖) := by
        dsimp [c]
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      rw [hc_norm]
      have h1 : ε / (2 * ‖v‖) * ‖ζ‖ * ‖v‖ = (ε / 2) * ‖ζ‖ := by
        field_simp [hv_pos.ne']
      rw [h1]
      nlinarith
    · simp [f]
    · have hdf : HasDerivAt f (c • v) 0 := by
        simpa [f] using (((hasDerivAt_id (0 : ℂ)).const_mul c).smul_const v).const_add z
      rw [hdf.deriv, smul_smul]
      have hac : a * c = 1 := by
        dsimp [a, c]
        norm_cast
        field_simp [hε.ne', hv_pos.ne']
      rw [hac, one_smul]

/-- Introduction rule for upper bounds on `kobayashiRoyden`: any admissible holomorphic disc
`(f, a)` gives `kobayashiRoyden Ω z v ≤ ‖a‖`. -/
lemma kobayashiRoyden_le_of_disc {Ω : Set (Cn n)} {z v : Cn n} (f : ℂ → Cn n) (a : ℂ)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) Ω)
    (hf0 : f 0 = z) (ha : a • deriv f 0 = v) :
    kobayashiRoyden Ω z v ≤ ‖a‖ :=
  csInf_le (kobayashiRoyden_bddBelow Ω z v) ⟨f, a, hf, hmaps, hf0, ha, rfl⟩

/-- Characterization of lower bounds on `kobayashiRoyden` at interior points of `Ω`. -/
lemma le_kobayashiRoyden_iff {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {z : Cn n} (hz : z ∈ Ω)
    (v : Cn n) (c : ℝ) :
    c ≤ kobayashiRoyden Ω z v ↔
      ∀ (f : ℂ → Cn n) (a : ℂ),
        DifferentiableOn ℂ f (ball 0 1) → MapsTo f (ball 0 1) Ω →
        f 0 = z → a • deriv f 0 = v → c ≤ ‖a‖ := by
  constructor
  · intro hc f a hf hmaps hf0 ha
    exact hc.trans (kobayashiRoyden_le_of_disc f a hf hmaps hf0 ha)
  · intro h
    refine le_csInf (kobayashiRoyden_admissible_nonempty hΩ hz v) ?_
    rintro r ⟨f, a, hf, hmaps, hf0, ha, rfl⟩
    exact h f a hf hmaps hf0 ha

/-- `kobayashiRoyden` is nonnegative on an open set `Ω` (without relying on `sInf ∅ = 0`). -/
theorem kobayashiRoyden_nonneg_of_isOpen {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {z : Cn n}
    (hz : z ∈ Ω) (v : Cn n) :
    0 ≤ kobayashiRoyden Ω z v :=
  (le_kobayashiRoyden_iff hΩ hz v 0).mpr fun _ a _ _ _ _ => norm_nonneg a

/-- `kobayashiRoyden Ω z v` is nonnegative for all `Ω`, `z`, `v` (outside `interior Ω` the empty
infimum evaluates to `0`). -/
theorem kobayashiRoyden_nonneg (Ω : Set (Cn n)) (z v : Cn n) :
    0 ≤ kobayashiRoyden Ω z v := by
  refine Real.sInf_nonneg ?_
  rintro r ⟨_, a, _, _, _, _, rfl⟩
  exact norm_nonneg a

/-- At any `z ∈ Ω`, the Kobayashi–Royden metric vanishes on the zero tangent vector. -/
@[simp]
theorem kobayashiRoyden_zero {Ω : Set (Cn n)} {z : Cn n} (hz : z ∈ Ω) :
    kobayashiRoyden Ω z 0 = 0 := by
  refine le_antisymm ?_ (kobayashiRoyden_nonneg Ω z 0)
  simpa using kobayashiRoyden_le_of_disc (fun _ => z) 0 (differentiableOn_const z)
    (fun _ _ => hz) rfl (by simp)

/-- Absolute complex homogeneity of `kobayashiRoyden` in the tangent vector `v` on an open set `Ω`. -/
theorem kobayashiRoyden_smul {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {z : Cn n} (hz : z ∈ Ω)
    (c : ℂ) (v : Cn n) :
    kobayashiRoyden Ω z (c • v) = ‖c‖ * kobayashiRoyden Ω z v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [kobayashiRoyden_zero hz]
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    apply le_antisymm
    · rw [← div_le_iff₀' hc_pos, le_kobayashiRoyden_iff hΩ hz v]
      intro f a hf hmaps hf0 ha
      rw [div_le_iff₀' hc_pos, ← norm_mul]
      exact kobayashiRoyden_le_of_disc f (c * a) hf hmaps hf0
        (by rw [mul_smul, ha])
    · rw [le_kobayashiRoyden_iff hΩ hz (c • v)]
      intro f a hf hmaps hf0 ha
      have hle : kobayashiRoyden Ω z v ≤ ‖c⁻¹ * a‖ :=
        kobayashiRoyden_le_of_disc f (c⁻¹ * a) hf hmaps hf0
          (by rw [mul_smul, ha, inv_smul_smul₀ hc])
      calc ‖c‖ * kobayashiRoyden Ω z v
          ≤ ‖c‖ * ‖c⁻¹ * a‖ := mul_le_mul_of_nonneg_left hle (norm_nonneg c)
        _ = ‖c * (c⁻¹ * a)‖ := (norm_mul c (c⁻¹ * a)).symm
        _ = ‖a‖ := by rw [mul_inv_cancel_left₀ hc]

/-- Real scalar homogeneity of `kobayashiRoyden` in `v` on an open set `Ω`. -/
theorem kobayashiRoyden_real_smul {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {z : Cn n} (hz : z ∈ Ω)
    (c : ℝ) (v : Cn n) :
    kobayashiRoyden Ω z (c • v) = |c| * kobayashiRoyden Ω z v := by
  have hsmul : c • v = (c : ℂ) • v := by ext i; simp [Complex.real_smul]
  rw [hsmul, kobayashiRoyden_smul hΩ hz, Complex.norm_real, Real.norm_eq_abs]

/-- Symmetry `κ_Ω(z; -v) = κ_Ω(z; v)` on an open set `Ω`. -/
@[simp]
theorem kobayashiRoyden_neg {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {z : Cn n} (hz : z ∈ Ω)
    (v : Cn n) :
    kobayashiRoyden Ω z (-v) = kobayashiRoyden Ω z v := by
  simpa using kobayashiRoyden_smul hΩ hz (-1 : ℂ) v

/-- Holomorphic maps between domains are `kobayashiRoyden`-decreasing:
`κ_{Ω₂}(F(z); dF_z(v)) ≤ κ_{Ω₁}(z; v)`. -/
theorem kobayashiRoyden_map_le {Ω₁ : Set (Cn m)} {Ω₂ : Set (Cn n)} (hΩ₁ : IsOpen Ω₁)
    {F : Cn m → Cn n} (hF : DifferentiableOn ℂ F Ω₁) (hmaps : MapsTo F Ω₁ Ω₂)
    {z : Cn m} (hz : z ∈ Ω₁) (v : Cn m) :
    kobayashiRoyden Ω₂ (F z) (fderiv ℂ F z v) ≤ kobayashiRoyden Ω₁ z v := by
  rw [le_kobayashiRoyden_iff hΩ₁ hz v]
  intro f a hf hf_maps hf0 ha
  have hf_at : DifferentiableAt ℂ f 0 :=
    hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hF_at : DifferentiableAt ℂ F (f 0) :=
    hF.differentiableAt (hΩ₁.mem_nhds (hf0.symm ▸ hz))
  have hcomp_deriv : deriv (F ∘ f) 0 = fderiv ℂ F z (deriv f 0) := by
    simpa [hf0] using (hF_at.hasFDerivAt.comp_hasDerivAt 0 hf_at.hasDerivAt).deriv
  refine kobayashiRoyden_le_of_disc (F ∘ f) a (hF.comp hf hf_maps) (hmaps.comp hf_maps)
    (by simp [hf0]) ?_
  rw [hcomp_deriv, ← ContinuousLinearMap.map_smul, ha]

/-- Domain monotonicity of `kobayashiRoyden`: if `Ω₁ ⊆ Ω₂` with `Ω₁` open and `z ∈ Ω₁`, then
`κ_{Ω₂}(z; v) ≤ κ_{Ω₁}(z; v)`. -/
theorem kobayashiRoyden_mono {Ω₁ Ω₂ : Set (Cn n)} (hΩ₁ : IsOpen Ω₁) (hsub : Ω₁ ⊆ Ω₂)
    {z : Cn n} (hz : z ∈ Ω₁) (v : Cn n) :
    kobayashiRoyden Ω₂ z v ≤ kobayashiRoyden Ω₁ z v := by
  simpa using kobayashiRoyden_map_le hΩ₁ differentiableOn_id hsub hz v

/-- Exact value of `kobayashiRoyden` at the centre of any Euclidean ball `B(c, R) ⊂ ℂⁿ`:
`κ_{B(c, R)}(c; v) = ‖v‖ / R`. -/
theorem kobayashiRoyden_ball_center (c : Cn n) {R : ℝ} (hR : 0 < R) (v : Cn n) :
    kobayashiRoyden (ball c R) c v = ‖v‖ / R := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [kobayashiRoyden_zero (mem_ball_self hR)]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    apply le_antisymm
    · let s : ℂ := ((R / ‖v‖ : ℝ) : ℂ)
      let a : ℂ := ((‖v‖ / R : ℝ) : ℂ)
      let f : ℂ → Cn n := fun ζ => c + (s * ζ) • v
      have ha_norm : ‖a‖ = ‖v‖ / R := by
        dsimp [a]
        rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hv_pos.le hR.le)]
      rw [← ha_norm]
      refine kobayashiRoyden_le_of_disc f a ?_ ?_ (by simp [f]) ?_
      · exact ((differentiable_const c).add
          ((differentiable_id.const_mul s).smul_const v)).differentiableOn
      · intro ζ hζ
        rw [mem_ball_zero_iff] at hζ
        rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul]
        have hs_norm : ‖s‖ = R / ‖v‖ := by
          dsimp [s]
          rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hR.le hv_pos.le)]
        rw [hs_norm]
        have h1 : R / ‖v‖ * ‖ζ‖ * ‖v‖ = R * ‖ζ‖ := by field_simp [hv_pos.ne']
        rw [h1]
        nlinarith
      · have hdf : HasDerivAt f (s • v) 0 := by
          simpa [f] using (((hasDerivAt_id (0 : ℂ)).const_mul s).smul_const v).const_add c
        rw [hdf.deriv, smul_smul]
        have has : a * s = 1 := by
          dsimp [a, s]
          norm_cast
          field_simp [hR.ne', hv_pos.ne']
        rw [has, one_smul]
    · rw [le_kobayashiRoyden_iff isOpen_ball (mem_ball_self hR) v]
      intro f a hf hmaps hf0 ha
      have hmaps_cl : MapsTo f (ball (0 : ℂ) 1) (closedBall (f 0) R) := by
        rw [hf0]
        exact hmaps.mono_right ball_subset_closedBall
      have hderiv : ‖deriv f 0‖ ≤ R := by
        simpa using cauchy_norm_deriv_le_div_of_mapsTo_ball hf hmaps_cl zero_lt_one
      rw [div_le_iff₀ hR]
      calc ‖v‖ = ‖a • deriv f 0‖ := by rw [ha]
        _ = ‖a‖ * ‖deriv f 0‖ := norm_smul a (deriv f 0)
        _ ≤ ‖a‖ * R := mul_le_mul_of_nonneg_left hderiv (norm_nonneg a)

/-- Normalisation of `kobayashiRoyden` at the origin of the unit ball `B(0, 1) ⊂ ℂⁿ`:
`κ_{B(0,1)}(0; v) = ‖v‖`. -/
@[simp]
theorem kobayashiRoyden_unitBall_zero (v : Cn n) :
    kobayashiRoyden (ball (0 : Cn n) 1) 0 v = ‖v‖ := by
  simpa using kobayashiRoyden_ball_center (0 : Cn n) zero_lt_one v

/-- Normalisation of `kobayashiRoyden` at the origin of the unit disc `𝔻 = B(0, 1) ⊂ ℂ¹`:
`κ_𝔻(0; v) = ‖v‖` (paper, §1.1). -/
theorem kobayashiRoyden_unitDisc_zero (v : Cn 1) :
    kobayashiRoyden (ball (0 : Cn 1) 1) 0 v = ‖v‖ :=
  kobayashiRoyden_unitBall_zero v

/-- If `B(z, R) ⊆ Ω` with `R > 0`, then `kobayashiRoyden Ω z v ≤ ‖v‖ / R`. -/
lemma kobayashiRoyden_le_div_of_ball_subset {Ω : Set (Cn n)} {z : Cn n} {R : ℝ}
    (hR : 0 < R) (hsub : ball z R ⊆ Ω) (v : Cn n) :
    kobayashiRoyden Ω z v ≤ ‖v‖ / R :=
  (kobayashiRoyden_mono isOpen_ball hsub (mem_ball_self hR) v).trans_eq
    (kobayashiRoyden_ball_center z hR v)

/-- On any bounded open set `Ω ⊂ ℂⁿ`, `kobayashiRoyden Ω z v ≤ dirSupportGauge Ω z v` for `z ∈ Ω`
(the upper comparison `κ_Ω ≤ q^{(1)}_Ω` of Lemma 2.2). -/
theorem kobayashiRoyden_le_dirSupportGauge {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) {z : Cn n} (hz : z ∈ Ω) (v : Cn n) :
    kobayashiRoyden Ω z v ≤ dirSupportGauge Ω z v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [dirSupportGauge, kobayashiRoyden_zero hz]
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let S : Set ℝ := {r : ℝ | 0 < r ∧ ∀ ζ : ℂ, ‖ζ‖ < r → z + (ζ / (‖v‖ : ℂ)) • v ∈ Ω}
    have hS_ne : S.Nonempty := by
      rcases Metric.isOpen_iff.mp hΩ z hz with ⟨ε, hε, hball⟩
      refine ⟨ε, hε, fun ζ hζ => hball ?_⟩
      rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_div,
        Complex.norm_real, Real.norm_of_nonneg hv_pos.le, div_mul_cancel₀ _ hv_pos.ne']
      exact hζ
    have hS_bdd : BddAbove S := by
      refine ⟨Metric.diam Ω + 1, ?_⟩
      rintro r ⟨hr, hmem⟩
      by_contra! hgt
      have hlt : Metric.diam Ω + 1 / 2 < r := by linarith
      let ζ₀ : ℂ := ((Metric.diam Ω + 1 / 2 : ℝ) : ℂ)
      have hζ₀_norm : ‖ζ₀‖ = Metric.diam Ω + 1 / 2 := by
        have hnn : 0 ≤ Metric.diam Ω + 1 / 2 := by positivity
        dsimp [ζ₀]
        rw [Complex.norm_real, Real.norm_of_nonneg hnn]
      have hζ₀ : ‖ζ₀‖ < r := by linarith
      have hw : z + (ζ₀ / (‖v‖ : ℂ)) • v ∈ Ω := hmem ζ₀ hζ₀
      have hdist := Metric.dist_le_diam_of_mem hb hz hw
      rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_smul, norm_div, hζ₀_norm,
        Complex.norm_real, Real.norm_of_nonneg hv_pos.le, div_mul_cancel₀ _ hv_pos.ne'] at hdist
      linarith
    have hr_pos : 0 < dirRadius Ω z v := by
      rcases hS_ne with ⟨ε, hε⟩
      exact hε.1.trans_le (le_csSup hS_bdd hε)
    -- Every `r ∈ S` gives a holomorphic disc of radius `r` in direction `v`, hence `κ_Ω(z;v) ≤ ‖v‖/r`.
    have h_each : ∀ r ∈ S, r ≤ ‖v‖ / kobayashiRoyden Ω z v ∨ kobayashiRoyden Ω z v = 0 := by
      intro r ⟨hr, hmem⟩
      by_cases hk0 : kobayashiRoyden Ω z v = 0
      · exact Or.inr hk0
      · left
        have hk_pos : 0 < kobayashiRoyden Ω z v :=
          (kobayashiRoyden_nonneg_of_isOpen hΩ hz v).lt_of_ne' hk0
        rw [le_div_iff₀ hk_pos]
        let f : ℂ → Cn n := fun ζ => z + (((r : ℂ) * ζ) / (‖v‖ : ℂ)) • v
        let a : ℂ := ((‖v‖ / r : ℝ) : ℂ)
        have hle : kobayashiRoyden Ω z v ≤ ‖a‖ := by
          refine kobayashiRoyden_le_of_disc f a ?_ ?_ (by simp [f]) ?_
          · exact ((differentiable_const z).add
              ((((differentiable_id.const_mul (r : ℂ)).div_const (‖v‖ : ℂ))).smul_const v)).differentiableOn
          · intro ζ hζ
            rw [mem_ball_zero_iff] at hζ
            apply hmem ((r : ℂ) * ζ)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
            nlinarith
          · have hdf : HasDerivAt f (((r : ℂ) / (‖v‖ : ℂ)) • v) 0 := by
              have h1 : HasDerivAt (fun ζ : ℂ => ((r : ℂ) * ζ) / (‖v‖ : ℂ))
                  ((r : ℂ) / (‖v‖ : ℂ)) 0 := by
                simpa using ((hasDerivAt_id (0 : ℂ)).const_mul (r : ℂ)).div_const (‖v‖ : ℂ)
              simpa [f] using (h1.smul_const v).const_add z
            rw [hdf.deriv, smul_smul]
            have ha_mul : a * ((r : ℂ) / (‖v‖ : ℂ)) = 1 := by
              dsimp [a]
              push_cast
              field_simp [hr.ne', hv_pos.ne']
            rw [ha_mul, one_smul]
        have ha_norm : ‖a‖ = ‖v‖ / r := by
          dsimp [a]
          rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg hv_pos.le hr.le)]
        rw [ha_norm, le_div_iff₀ hr, mul_comm] at hle
        exact hle
    by_cases hk0 : kobayashiRoyden Ω z v = 0
    · rw [hk0]
      exact div_nonneg hv_pos.le hr_pos.le
    · have hk_pos : 0 < kobayashiRoyden Ω z v :=
        (kobayashiRoyden_nonneg_of_isOpen hΩ hz v).lt_of_ne' hk0
      have hsup : dirRadius Ω z v ≤ ‖v‖ / kobayashiRoyden Ω z v := by
        refine csSup_le hS_ne fun r hr => ?_
        rcases h_each r hr with hle | h0
        · exact hle
        · exact absurd h0 hk0
      rw [dirSupportGauge, le_div_iff₀ hr_pos, mul_comm]
      exact (le_div_iff₀ hk_pos).mp hsup

/-- Scalar Möbius map `w ↦ (w + ζ) / (1 + conj ζ * w)` maps the unit disc in `ℂ` into itself
for `‖ζ‖ < 1`. -/
private lemma complex_mobius_mapsTo {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    MapsTo (fun w : ℂ => (w + ζ) / (1 + star ζ * w)) (ball 0 1) (ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff] at hw ⊢
  have h_id : ‖1 + star ζ * w‖ ^ 2 - ‖w + ζ‖ ^ 2 = (1 - ‖ζ‖ ^ 2) * (1 - ‖w‖ ^ 2) := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm, Complex.sq_norm]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.one_re,
      Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im]
    ring
  have h_pos : 0 < (1 - ‖ζ‖ ^ 2) * (1 - ‖w‖ ^ 2) :=
    mul_pos (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hζ))
      (sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg _)).mpr hw))
  have h_den : 0 < ‖1 + star ζ * w‖ := by
    by_contra! hle
    have h0 : ‖1 + star ζ * w‖ = 0 := le_antisymm hle (norm_nonneg _)
    nlinarith [sq_nonneg ‖w + ζ‖]
  dsimp only
  rw [norm_div, div_lt_one h_den, ← sq_lt_sq₀ (norm_nonneg _) h_den.le]
  linarith

/-- For any holomorphic disc `f : 𝔻 → Ω` and any `ζ ∈ 𝔻`,
`kobayashiRoyden Ω (f ζ) (deriv f ζ) ≤ 1 / (1 - ‖ζ‖ ^ 2)`. -/
theorem kobayashiRoyden_holomorphic_disc_le {Ω : Set (Cn n)} {f : ℂ → Cn n}
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hmaps : MapsTo f (ball 0 1) Ω)
    {ζ : ℂ} (hζ : ‖ζ‖ < 1) :
    kobayashiRoyden Ω (f ζ) (deriv f ζ) ≤ 1 / (1 - ‖ζ‖ ^ 2) := by
  have hζ_sq : 0 < 1 - ‖ζ‖ ^ 2 := sub_pos.mpr ((sq_lt_one_iff₀ (norm_nonneg ζ)).mpr hζ)
  let m : ℂ → ℂ := fun w => (w + ζ) / (1 + star ζ * w)
  have hm_diff : DifferentiableOn ℂ m (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff] at hw
    have h_den : 1 + star ζ * w ≠ 0 := by
      intro h0
      have h_mul : ‖star ζ * w‖ < 1 := by
        rw [norm_mul, norm_star]
        nlinarith [norm_nonneg ζ, norm_nonneg w]
      have h1 : (1 : ℝ) ≤ ‖1 + star ζ * w‖ + ‖star ζ * w‖ := by
        simpa using norm_sub_le (1 + star ζ * w) (star ζ * w)
      rw [h0, norm_zero, zero_add] at h1
      linarith
    exact ((differentiableAt_id.add (differentiableAt_const ζ)).div
      ((differentiableAt_const 1).add ((differentiableAt_const (star ζ)).mul differentiableAt_id))
      h_den).differentiableWithinAt
  have hm_maps : MapsTo m (ball 0 1) (ball 0 1) := complex_mobius_mapsTo hζ
  have hm0 : m 0 = ζ := by simp [m]
  have hm_deriv : HasDerivAt m ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) 0 := by
    have hd1 : HasDerivAt (fun w : ℂ => w + ζ) 1 0 := (hasDerivAt_id 0).add_const ζ
    have hd2 : HasDerivAt (fun w : ℂ => 1 + star ζ * w) (star ζ) 0 := by
      simpa using ((hasDerivAt_id 0).const_mul (star ζ)).const_add 1
    have hdiv := hd1.div hd2 (by simp)
    have hval : (1 * (1 + star ζ * 0) - (0 + ζ) * star ζ) / (1 + star ζ * 0) ^ 2 =
        ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) := by
      simp only [mul_zero, add_zero, mul_one, zero_add, one_pow, div_one,
        Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, sub_right_inj]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    exact hval ▸ hdiv
  have hf_at : DifferentiableAt ℂ f (m 0) := by
    rw [hm0]
    exact hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.mpr hζ))
  have hcomp_deriv : deriv (f ∘ m) 0 = ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) • deriv f ζ := by
    have h1 := (hf_at.hasDerivAt.scomp (0 : ℂ) hm_deriv).deriv
    rwa [hm0] at h1
  let a : ℂ := ((1 / (1 - ‖ζ‖ ^ 2) : ℝ) : ℂ)
  have ha_norm : ‖a‖ = 1 / (1 - ‖ζ‖ ^ 2) := by
    dsimp [a]
    rw [Complex.norm_real, Real.norm_of_nonneg (one_div_nonneg.mpr hζ_sq.le)]
  rw [← ha_norm]
  refine kobayashiRoyden_le_of_disc (f ∘ m) a (hf.comp hm_diff hm_maps) (hmaps.comp hm_maps)
    (by simp [hm0]) ?_
  rw [hcomp_deriv, smul_smul]
  have ha_mul : a * ((1 - ‖ζ‖ ^ 2 : ℝ) : ℂ) = 1 := by
    dsimp [a]
    norm_cast
    exact one_div_mul_cancel hζ_sq.ne'
  rw [ha_mul, one_smul]

end KobayashiRoyden

section KobayashiDist

variable {n : ℕ}

/-- The Kobayashi distance is always nonnegative. -/
theorem kobayashiDist_nonneg (Ω : Set (Cn n)) (z w : Cn n) :
    0 ≤ kobayashiDist Ω z w :=
  ENNReal.toReal_nonneg

/-- For `z ∈ Ω`, `kobayashiDist Ω z z = 0`. -/
@[simp]
theorem kobayashiDist_self {Ω : Set (Cn n)} {z : Cn n} (hz : z ∈ Ω) :
    kobayashiDist Ω z z = 0 := by
  unfold kobayashiDist integratedDist
  have hadm : IsAdmissibleCurve Ω z z (fun _ : ℝ => z) :=
    ⟨⟨0, LipschitzWith.const z⟩, rfl, rfl, fun _ _ => hz⟩
  have hlen : gaugeLength (kobayashiRoyden Ω) (fun _ : ℝ => z) = 0 := by
    simp [gaugeLength, kobayashiRoyden_zero hz]
  have hle : (⨅ (σ : ℝ → Cn n) (_ : IsAdmissibleCurve Ω z z σ),
      gaugeLength (kobayashiRoyden Ω) σ) ≤ 0 :=
    iInf₂_le_of_le (fun _ => z) hadm hlen.le
  rw [nonpos_iff_eq_zero.mp hle, ENNReal.toReal_zero]

end KobayashiDist

section Caratheodory

variable {m n : ℕ}

/-- On an open set `Ω`, the candidate set defining `caratheodoryReiffen Ω z v` at `z ∈ Ω` is
bounded above (by `‖v‖ / ε` whenever `B(z, ε) ⊆ Ω`). -/
lemma caratheodoryReiffen_bddAbove {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {z : Cn n} (hz : z ∈ Ω)
    (v : Cn n) :
    BddAbove {r : ℝ | ∃ f : Cn n → ℂ,
      DifferentiableOn ℂ f Ω ∧ MapsTo f Ω (ball 0 1) ∧
      f z = 0 ∧ r = ‖fderiv ℂ f z v‖} := by
  rcases Metric.isOpen_iff.mp hΩ z hz with ⟨ε, hε, hball⟩
  refine ⟨‖v‖ / ε, ?_⟩
  rintro r ⟨f, hf, hmaps, hfz, rfl⟩
  have hmaps_cl : MapsTo f (ball z ε) (closedBall (f z) 1) := by
    rw [hfz]
    exact (hmaps.mono_left hball).mono_right ball_subset_closedBall
  have hnorm := cauchy_norm_fderiv_apply_le (hf.mono hball) hmaps_cl hε v
  exact hnorm.trans_eq (one_div_mul_eq_div ε ‖v‖)

/-- Introduction rule for lower bounds on `caratheodoryReiffen`: any admissible holomorphic
function `f : Ω → 𝔻` with `f z = 0` on an open set `Ω` (`z ∈ Ω`) satisfies
`‖fderiv ℂ f z v‖ ≤ caratheodoryReiffen Ω z v`. -/
lemma norm_fderiv_le_caratheodoryReiffen {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {z : Cn n}
    (hz : z ∈ Ω) (v : Cn n) {f : Cn n → ℂ}
    (hf : DifferentiableOn ℂ f Ω) (hmaps : MapsTo f Ω (ball 0 1)) (hfz : f z = 0) :
    ‖fderiv ℂ f z v‖ ≤ caratheodoryReiffen Ω z v :=
  le_csSup (caratheodoryReiffen_bddAbove hΩ hz v) ⟨f, hf, hmaps, hfz, rfl⟩

/-- `caratheodoryReiffen` is nonnegative. -/
theorem caratheodoryReiffen_nonneg (Ω : Set (Cn n)) (z v : Cn n) :
    0 ≤ caratheodoryReiffen Ω z v := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨f, _, _, _, rfl⟩
  exact norm_nonneg _

/-- `caratheodoryReiffen Ω z 0 = 0`. -/
@[simp]
theorem caratheodoryReiffen_zero (Ω : Set (Cn n)) (z : Cn n) :
    caratheodoryReiffen Ω z 0 = 0 := by
  refine le_antisymm ?_ (caratheodoryReiffen_nonneg Ω z 0)
  have hne : {r : ℝ | ∃ f : Cn n → ℂ,
      DifferentiableOn ℂ f Ω ∧ MapsTo f Ω (ball 0 1) ∧
      f z = 0 ∧ r = ‖fderiv ℂ f z (0 : Cn n)‖}.Nonempty :=
    ⟨0, fun _ => 0, differentiableOn_const 0, fun _ _ => mem_ball_self zero_lt_one, rfl, by simp⟩
  refine csSup_le hne ?_
  rintro r ⟨f, _, _, _, rfl⟩
  simp

/-- Absolute complex homogeneity of `caratheodoryReiffen` in `v` on an open set `Ω`. -/
theorem caratheodoryReiffen_smul {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {z : Cn n} (hz : z ∈ Ω)
    (c : ℂ) (v : Cn n) :
    caratheodoryReiffen Ω z (c • v) = ‖c‖ * caratheodoryReiffen Ω z v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hne : ∀ w : Cn n, {r : ℝ | ∃ f : Cn n → ℂ,
        DifferentiableOn ℂ f Ω ∧ MapsTo f Ω (ball 0 1) ∧
        f z = 0 ∧ r = ‖fderiv ℂ f z w‖}.Nonempty :=
      fun w => ⟨0, fun _ => 0, differentiableOn_const 0,
        fun _ _ => mem_ball_self zero_lt_one, rfl, by simp⟩
    apply le_antisymm
    · refine csSup_le (hne (c • v)) ?_
      rintro r ⟨f, hf, hmaps, hfz, rfl⟩
      rw [ContinuousLinearMap.map_smul, norm_smul]
      exact mul_le_mul_of_nonneg_left
        (norm_fderiv_le_caratheodoryReiffen hΩ hz v hf hmaps hfz) (norm_nonneg c)
    · rw [← le_div_iff₀' hc_pos]
      refine csSup_le (hne v) ?_
      rintro r ⟨f, hf, hmaps, hfz, rfl⟩
      rw [le_div_iff₀' hc_pos, ← norm_smul, ← ContinuousLinearMap.map_smul]
      exact norm_fderiv_le_caratheodoryReiffen hΩ hz (c • v) hf hmaps hfz

/-- Subadditivity (triangle inequality) of `caratheodoryReiffen` in `v` on an open set `Ω`. -/
theorem caratheodoryReiffen_add_le {Ω : Set (Cn n)} (hΩ : IsOpen Ω) {z : Cn n} (hz : z ∈ Ω)
    (u v : Cn n) :
    caratheodoryReiffen Ω z (u + v) ≤
      caratheodoryReiffen Ω z u + caratheodoryReiffen Ω z v := by
  have hne : {r : ℝ | ∃ f : Cn n → ℂ,
      DifferentiableOn ℂ f Ω ∧ MapsTo f Ω (ball 0 1) ∧
      f z = 0 ∧ r = ‖fderiv ℂ f z (u + v)‖}.Nonempty :=
    ⟨0, fun _ => 0, differentiableOn_const 0, fun _ _ => mem_ball_self zero_lt_one, rfl, by simp⟩
  refine csSup_le hne ?_
  rintro r ⟨f, hf, hmaps, hfz, rfl⟩
  calc ‖fderiv ℂ f z (u + v)‖
      = ‖fderiv ℂ f z u + fderiv ℂ f z v‖ := by rw [ContinuousLinearMap.map_add]
    _ ≤ ‖fderiv ℂ f z u‖ + ‖fderiv ℂ f z v‖ := norm_add_le _ _
    _ ≤ caratheodoryReiffen Ω z u + caratheodoryReiffen Ω z v :=
        add_le_add (norm_fderiv_le_caratheodoryReiffen hΩ hz u hf hmaps hfz)
          (norm_fderiv_le_caratheodoryReiffen hΩ hz v hf hmaps hfz)

/-- Holomorphic maps between open sets are `caratheodoryReiffen`-decreasing. -/
theorem caratheodoryReiffen_map_le {Ω₁ : Set (Cn m)} {Ω₂ : Set (Cn n)}
    (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂) {F : Cn m → Cn n}
    (hF : DifferentiableOn ℂ F Ω₁) (hmaps : MapsTo F Ω₁ Ω₂)
    {z : Cn m} (hz : z ∈ Ω₁) (v : Cn m) :
    caratheodoryReiffen Ω₂ (F z) (fderiv ℂ F z v) ≤ caratheodoryReiffen Ω₁ z v := by
  have hne : {r : ℝ | ∃ g : Cn n → ℂ,
      DifferentiableOn ℂ g Ω₂ ∧ MapsTo g Ω₂ (ball 0 1) ∧
      g (F z) = 0 ∧ r = ‖fderiv ℂ g (F z) (fderiv ℂ F z v)‖}.Nonempty :=
    ⟨0, fun _ => 0, differentiableOn_const 0, fun _ _ => mem_ball_self zero_lt_one, rfl, by simp⟩
  refine csSup_le hne ?_
  rintro r ⟨g, hg, hg_maps, hgFz, rfl⟩
  have hF_at : DifferentiableAt ℂ F z := hF.differentiableAt (hΩ₁.mem_nhds hz)
  have hg_at : DifferentiableAt ℂ g (F z) := hg.differentiableAt (hΩ₂.mem_nhds (hmaps hz))
  have hcomp : fderiv ℂ (g ∘ F) z v = fderiv ℂ g (F z) (fderiv ℂ F z v) := by
    rw [fderiv_comp z hg_at hF_at, ContinuousLinearMap.comp_apply]
  rw [← hcomp]
  exact norm_fderiv_le_caratheodoryReiffen hΩ₁ hz v (hg.comp hF hmaps) (hg_maps.comp hmaps)
    (by simp [hgFz])

/-- Domain monotonicity of `caratheodoryReiffen`. -/
theorem caratheodoryReiffen_mono {Ω₁ Ω₂ : Set (Cn n)} (hΩ₁ : IsOpen Ω₁) (hΩ₂ : IsOpen Ω₂)
    (hsub : Ω₁ ⊆ Ω₂) {z : Cn n} (hz : z ∈ Ω₁) (v : Cn n) :
    caratheodoryReiffen Ω₂ z v ≤ caratheodoryReiffen Ω₁ z v := by
  simpa using caratheodoryReiffen_map_le hΩ₁ hΩ₂ differentiableOn_id hsub hz v

/-- Fundamental comparison `γ_Ω(z; v) ≤ κ_Ω(z; v)` on any open set `Ω` (the middle inequality of
Lemma 2.2, proved directly from the Schwarz lemma). -/
theorem caratheodoryReiffen_le_kobayashiRoyden {Ω : Set (Cn n)} (hΩ : IsOpen Ω)
    {z : Cn n} (hz : z ∈ Ω) (v : Cn n) :
    caratheodoryReiffen Ω z v ≤ kobayashiRoyden Ω z v := by
  rw [le_kobayashiRoyden_iff hΩ hz v]
  intro f a hf hf_maps hf0 ha
  have hne : {r : ℝ | ∃ g : Cn n → ℂ,
      DifferentiableOn ℂ g Ω ∧ MapsTo g Ω (ball 0 1) ∧
      g z = 0 ∧ r = ‖fderiv ℂ g z v‖}.Nonempty :=
    ⟨0, fun _ => 0, differentiableOn_const 0, fun _ _ => mem_ball_self zero_lt_one, rfl, by simp⟩
  refine csSup_le hne ?_
  rintro r ⟨g, hg, hg_maps, hgz, rfl⟩
  have hf_at : DifferentiableAt ℂ f 0 :=
    hf.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self zero_lt_one))
  have hg_at : DifferentiableAt ℂ g (f 0) :=
    hg.differentiableAt (hΩ.mem_nhds (hf0.symm ▸ hz))
  have hcomp_deriv : deriv (g ∘ f) 0 = fderiv ℂ g z (deriv f 0) := by
    simpa [hf0] using (hg_at.hasFDerivAt.comp_hasDerivAt 0 hf_at.hasDerivAt).deriv
  have hgf_maps : MapsTo (g ∘ f) (ball 0 1) (closedBall ((g ∘ f) 0) 1) := by
    have h0 : (g ∘ f) 0 = 0 := by simp [hf0, hgz]
    rw [h0]
    exact (hg_maps.comp hf_maps).mono_right ball_subset_closedBall
  have hschwarz : ‖deriv (g ∘ f) 0‖ ≤ 1 := by
    simpa using cauchy_norm_deriv_le_div_of_mapsTo_ball (hg.comp hf hf_maps) hgf_maps zero_lt_one
  calc ‖fderiv ℂ g z v‖
      = ‖fderiv ℂ g z (a • deriv f 0)‖ := by rw [ha]
    _ = ‖a‖ * ‖fderiv ℂ g z (deriv f 0)‖ := by
        rw [ContinuousLinearMap.map_smul, norm_smul]
    _ = ‖a‖ * ‖deriv (g ∘ f) 0‖ := by rw [hcomp_deriv]
    _ ≤ ‖a‖ * 1 := mul_le_mul_of_nonneg_left hschwarz (norm_nonneg a)
    _ = ‖a‖ := mul_one ‖a‖

end Caratheodory

section DirectionalGauges

variable {n : ℕ}

/-- `dirRadius` is invariant under nonzero complex scalar multiplication in the direction `v`. -/
private lemma dirRadius_smul (Ω : Set (Cn n)) (z : Cn n) {c : ℂ} (hc : c ≠ 0) (v : Cn n) :
    dirRadius Ω z (c • v) = dirRadius Ω z v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    unfold dirRadius
    congr 1
    ext r
    refine and_congr_right fun _ => ?_
    let u : ℂ := c / (‖c‖ : ℂ)
    have hu_norm : ‖u‖ = 1 := by
      dsimp [u]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hc_pos.le, div_self hc_pos.ne']
    have hu_ne : u ≠ 0 := by
      intro h0
      rw [h0, norm_zero] at hu_norm
      norm_num at hu_norm
    have hunit : ∀ ζ : ℂ, (ζ / (‖c • v‖ : ℂ)) • (c • v) = ((ζ * u) / (‖v‖ : ℂ)) • v := by
      intro ζ
      rw [norm_smul, Complex.ofReal_mul, smul_smul]
      congr 1
      dsimp [u]
      have hcn : (‖c‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
      have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
      field_simp [hcn, hvn]
    constructor
    · intro h ζ hζ
      have hζ' : ‖ζ * u⁻¹‖ < r := by
        rwa [norm_mul, norm_inv, hu_norm, inv_one, mul_one]
      have hmem := h (ζ * u⁻¹) hζ'
      rwa [hunit, inv_mul_cancel_right₀ hu_ne] at hmem
    · intro h ζ hζ
      rw [hunit]
      apply h (ζ * u)
      rwa [norm_mul, hu_norm, mul_one]

/-- `dirSupportGauge Ω z 0 = 0`. -/
@[simp]
theorem dirSupportGauge_zero (Ω : Set (Cn n)) (z : Cn n) :
    dirSupportGauge Ω z 0 = 0 := by
  simp [dirSupportGauge]

/-- Absolute complex homogeneity of `dirSupportGauge` in `v`. -/
theorem dirSupportGauge_smul (Ω : Set (Cn n)) (z : Cn n) (c : ℂ) (v : Cn n) :
    dirSupportGauge Ω z (c • v) = ‖c‖ * dirSupportGauge Ω z v := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · simp [dirSupportGauge, dirRadius_smul Ω z hc v, norm_smul, mul_div_assoc]

/-- For a nonzero vector `v`, the 1-plane inradius along `ℂ ∙ v` equals `dirRadius Ω z v`. -/
lemma planeRadius_span_singleton (Ω : Set (Cn n)) (z : Cn n) {v : Cn n} (hv : v ≠ 0) :
    planeRadius Ω z (Submodule.span ℂ {v}) = dirRadius Ω z v := by
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hvn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv_pos.ne'
  unfold planeRadius dirRadius
  congr 1
  ext r
  refine and_congr_right fun _ => ?_
  constructor
  · intro h ζ hζ
    apply h ((ζ / (‖v‖ : ℂ)) • v)
      (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v))
    rwa [norm_smul, norm_div, Complex.norm_real, Real.norm_of_nonneg hv_pos.le,
      div_mul_cancel₀ _ hv_pos.ne']
  · intro h w hw hwn
    rcases Submodule.mem_span_singleton.mp hw with ⟨c, rfl⟩
    have heq : c • v = (((c * (‖v‖ : ℂ)) / (‖v‖ : ℂ)) • v) := by
      rw [mul_div_cancel_right₀ _ hvn]
    rw [heq]
    apply h (c * (‖v‖ : ℂ))
    rwa [norm_mul, Complex.norm_real, Real.norm_of_nonneg hv_pos.le, ← norm_smul]

/-- For `k = 1` and `v ≠ 0`, `kDirRadius Ω 1 z v = dirRadius Ω z v`. -/
theorem kDirRadius_one_eq_dirRadius (Ω : Set (Cn n)) (z : Cn n) {v : Cn n} (hv : v ≠ 0) :
    kDirRadius Ω 1 z v = dirRadius Ω z v := by
  unfold kDirRadius
  have hset : {r : ℝ | ∃ V : Submodule ℂ (Cn n), Module.finrank ℂ V = 1 ∧ v ∈ V ∧
      r = planeRadius Ω z V} = {planeRadius Ω z (Submodule.span ℂ {v})} := by
    ext r
    constructor
    · rintro ⟨V, hfin, hvV, rfl⟩
      have hle : Submodule.span ℂ {v} ≤ V := (Submodule.span_singleton_le_iff_mem v V).mpr hvV
      have heq : Submodule.span ℂ {v} = V :=
        Submodule.eq_of_le_of_finrank_eq hle (by rw [finrank_span_singleton hv, hfin])
      rw [heq]
      rfl
    · rintro rfl
      exact ⟨Submodule.span ℂ {v}, finrank_span_singleton hv,
        Submodule.mem_span_singleton_self v, rfl⟩
  rw [hset, csSup_singleton, planeRadius_span_singleton Ω z hv]

/-- `truncDirGauge Ω 1` coincides identically with `dirSupportGauge Ω` (`q^{(1)}_Ω`). -/
@[simp]
theorem truncDirGauge_one_eq_dirSupportGauge (Ω : Set (Cn n)) (z v : Cn n) :
    truncDirGauge Ω 1 z v = dirSupportGauge Ω z v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [truncDirGauge, dirSupportGauge]
  · simp [truncDirGauge, dirSupportGauge, kDirRadius_one_eq_dirRadius Ω z hv]

/-- `truncDirGaugeDist Ω 1` coincides identically with `dirGaugeDist Ω` (`d^{(1)}_Ω`). -/
@[simp]
theorem truncDirGaugeDist_one_eq_dirGaugeDist (Ω : Set (Cn n)) (z w : Cn n) :
    truncDirGaugeDist Ω 1 z w = dirGaugeDist Ω z w := by
  unfold truncDirGaugeDist dirGaugeDist
  have hfun : truncDirGauge Ω 1 = dirSupportGauge Ω := by
    funext x u
    exact truncDirGauge_one_eq_dirSupportGauge Ω x u
  rw [hfun]

/-- `truncDirGauge Ω k z 0 = 0`. -/
@[simp]
theorem truncDirGauge_zero (Ω : Set (Cn n)) (k : ℕ) (z : Cn n) :
    truncDirGauge Ω k z 0 = 0 := by
  simp [truncDirGauge]

/-- If `H` is nonnegative at `(t, p, v)`, then `collarGauge H (p, t) (v, a)` is nonnegative. -/
lemma collarGauge_nonneg {H : ℝ → Cn n → Cn n → ℝ} {pt va : Cn n × ℝ}
    (hH : 0 ≤ H pt.2 pt.1 va.1) :
    0 ≤ collarGauge H pt va :=
  add_nonneg (abs_nonneg _) hH

/-- Real homogeneity of `collarGauge H` whenever `H` is real-homogeneous in `v`. -/
lemma collarGauge_real_smul {H : ℝ → Cn n → Cn n → ℝ} {pt va : Cn n × ℝ} (c : ℝ)
    (hH : H pt.2 pt.1 (c • va.1) = |c| * H pt.2 pt.1 va.1) :
    collarGauge H pt (c • va) = |c| * collarGauge H pt va := by
  simp only [collarGauge, Prod.smul_snd, smul_eq_mul, abs_mul, Prod.smul_fst, hH, mul_add]

lemma planeRadius_nonneg (Ω : Set (Cn n)) (z : Cn n) (V : Submodule ℂ (Cn n)) :
    0 ≤ planeRadius Ω z V :=
  Real.sSup_nonneg fun _ hr => hr.1.le

lemma kDirRadius_nonneg (Ω : Set (Cn n)) (k : ℕ) (z v : Cn n) :
    0 ≤ kDirRadius Ω k z v := by
  refine Real.sSup_nonneg ?_
  rintro _ ⟨V, _, _, rfl⟩
  exact planeRadius_nonneg Ω z V

lemma truncDirGauge_nonneg (Ω : Set (Cn n)) (k : ℕ) (z v : Cn n) :
    0 ≤ truncDirGauge Ω k z v :=
  div_nonneg (norm_nonneg v) (kDirRadius_nonneg Ω k z v)

lemma collarTransverseGauge_nonneg (Ω : Set (Cn n)) (r₀ : ℝ) (k : ℕ) (t : ℝ) (p v : Cn n) :
    0 ≤ collarTransverseGauge Ω r₀ k t p v :=
  truncDirGauge_nonneg Ω k _ _

/-- The normal expansion exponent `normalExpIndex Ω r₀` is always nonnegative. -/
lemma normalExpIndex_nonneg (Ω : Set (Cn n)) (r₀ : ℝ) : 0 ≤ normalExpIndex Ω r₀ :=
  Real.sSup_nonneg fun _ h => h.1.le

/-- Any positive tangent collar contraction exponent bounds `normalExpIndex Ω r₀` from below
when the admissible exponent set is bounded above. -/
lemma le_normalExpIndex_of_bddAbove {Ω : Set (Cn n)} {r₀ lam : ℝ}
    (hbdd : BddAbove {lam' : ℝ | 0 < lam' ∧ ∃ C : ℝ, 0 < C ∧
      ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t →
          collarTransverseGauge Ω r₀ 1 s p v ≤
            C * Real.exp (-lam' * (t - s)) * collarTransverseGauge Ω r₀ 1 t p v})
    (hlam : 0 < lam)
    (hC : ∃ C : ℝ, 0 < C ∧
      ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t →
          collarTransverseGauge Ω r₀ 1 s p v ≤
            C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ 1 t p v) :
    lam ≤ normalExpIndex Ω r₀ :=
  le_csSup hbdd ⟨hlam, hC⟩

/-- Every `0 < lam < normalExpIndex Ω r₀` is realized as a tangent collar contraction exponent
(with no external `BddAbove` assumption needed since `Real.sSup` vanishes on empty or unbounded-above
sets). -/
theorem exists_contraction_of_lt_normalExpIndex {Ω : Set (Cn n)} {r₀ lam : ℝ}
    (hlam_pos : 0 < lam) (hlt : lam < normalExpIndex Ω r₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
        ∀ s t : ℝ, 0 ≤ s → s ≤ t →
          collarTransverseGauge Ω r₀ 1 s p v ≤
            C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ 1 t p v := by
  unfold normalExpIndex at hlt
  set S := {lam' : ℝ | 0 < lam' ∧ ∃ C : ℝ, 0 < C ∧
    ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        collarTransverseGauge Ω r₀ 1 s p v ≤
          C * Real.exp (-lam' * (t - s)) * collarTransverseGauge Ω r₀ 1 t p v}
  have hpos : 0 < sSup S := hlam_pos.trans hlt
  have hne : S.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty.mp hemp, Real.sSup_empty] at hpos
    exact lt_irrefl 0 hpos
  have hbdd : BddAbove S := by
    by_contra hnb
    rw [Real.sSup_of_not_bddAbove hnb] at hpos
    exact lt_irrefl 0 hpos
  obtain ⟨lam', ⟨_, C, hC_pos, hC⟩, hlam'⟩ := (lt_csSup_iff hbdd hne).mp hlt
  refine ⟨C, hC_pos, fun p hp v hv s t hs hst => (hC p hp v hv s t hs hst).trans ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (collarTransverseGauge_nonneg Ω r₀ 1 t p v)
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hC_pos.le
  have hts : 0 ≤ t - s := sub_nonneg.mpr hst
  nlinarith

end DirectionalGauges

end CConvexGromov
