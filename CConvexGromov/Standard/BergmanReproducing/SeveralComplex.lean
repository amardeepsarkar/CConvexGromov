import Mathlib.Analysis.Complex.Schwarz
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Asymptotics.Lemmas

/-!
# Holomorphic maps of several complex variables with values in a Banach space

General complex-analytic facts for the Bergman reproducing kernel proof, in Mathlib's vocabulary
(`E`, `F` complex normed spaces, "holomorphic" = `DifferentiableOn ℂ`):

* `norm_fderiv_le_of_norm_le`: the Cauchy estimate `‖f'(c)‖ ≤ 2M/R`.
* `norm_sub_sub_fderiv_le`: the second-order Taylor estimate
 `‖f z - f c - f'(c)(z - c)‖ ≤ 4M (‖z - c‖/R)²`.
* `differentiableAt_of_tendstoUniformlyOn_ball`: a uniform limit of holomorphic maps is holomorphic.
* `differentiableOn_fderiv_apply`: `z ↦ f'(z) v` is holomorphic.
* `contDiffOn_of_differentiableOn`: holomorphic maps on open subsets of a finite-dimensional
 space are `C^n` for every `n`.
* `differentiableAt_clm_of_apply`: a locally bounded, pointwise holomorphic family of continuous
 linear maps is holomorphic in operator norm.
-/

namespace CConvexGromov.Standard.BergmanReproducing

open Metric Filter Topology Set

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- Cauchy estimate for the derivative of a bounded holomorphic map on a ball. -/
theorem norm_fderiv_le_of_norm_le {f : E → F} {c : E} {R M : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (ball c R)) (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M) :
    ‖fderiv ℂ f c‖ ≤ 2 * M / R := by
  refine Complex.norm_fderiv_le_div_of_mapsTo_ball hd (fun z hz => ?_) hR
  rw [mem_closedBall, dist_eq_norm]
  calc ‖f z - f c‖ ≤ ‖f z‖ + ‖f c‖ := norm_sub_le _ _
    _ ≤ M + M := add_le_add (hM z hz) (hM c (mem_ball_self hR))
    _ = 2 * M := by ring

/-- Second-order Taylor estimate for a bounded holomorphic map on a ball. -/
theorem norm_sub_sub_fderiv_le {f : E → F} {c : E} {R M : ℝ} (hR : 0 < R)
    (hd : DifferentiableOn ℂ f (ball c R)) (hM : ∀ z ∈ ball c R, ‖f z‖ ≤ M) {z : E}
    (hz : z ∈ ball c R) :
    ‖f z - f c - fderiv ℂ f c (z - c)‖ ≤ 4 * M * (‖z - c‖ / R) ^ 2 := by
  have hL : ‖fderiv ℂ f c‖ ≤ 2 * M / R := norm_fderiv_le_of_norm_le hR hd hM
  have hfd : HasFDerivAt f (fderiv ℂ f c) c :=
    (hd.differentiableAt (ball_mem_nhds c hR)).hasFDerivAt
  generalize fderiv ℂ f c = L at hL hfd
  let g : E → F := fun w => f w - L (w - c)
  have hgc : g c = f c := by simp [g]
  have hgd : DifferentiableOn ℂ g (ball c R) :=
    hd.sub (L.differentiable.comp (differentiable_id.sub_const c)).differentiableOn
  have hmaps : MapsTo g (ball c R) (closedBall (g c) (4 * M)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm, hgc]
    have hwc : ‖w - c‖ ≤ R := (mem_ball_iff_norm.mp hw).le
    have h1 : ‖L (w - c)‖ ≤ 2 * M := by
      calc ‖L (w - c)‖ ≤ ‖L‖ * ‖w - c‖ := L.le_opNorm _
        _ ≤ (2 * M / R) * R := mul_le_mul hL hwc (norm_nonneg _) ((norm_nonneg _).trans hL)
        _ = 2 * M := by field_simp
    have h2 : ‖g w‖ ≤ ‖f w‖ + ‖L (w - c)‖ := norm_sub_le _ _
    have h3 := hM _ hw
    have h4 := hM _ (mem_ball_self hR)
    calc ‖g w - f c‖ ≤ ‖g w‖ + ‖f c‖ := norm_sub_le _ _
      _ ≤ 4 * M := by linarith
  have hlo : (g · - g c) =o[𝓝 c] (fun w ↦ ‖w - c‖ ^ 1) := by
    have h := hfd.isLittleO
    simp only [pow_one]
    refine (h.congr_left ?_).norm_right
    intro w
    simp only [g, sub_self, map_zero, sub_zero]
    abel
  have key := Complex.dist_le_mul_div_pow_of_mapsTo_ball_of_isLittleO hgd hmaps hlo hz
  have e : g z - g c = f z - f c - L (z - c) := by
    simp only [g, sub_self, map_zero, sub_zero]
    abel
  rw [dist_eq_norm, e, dist_eq_norm] at key
  simpa using key

/-- A uniform limit on a ball of holomorphic maps is holomorphic at the centre. -/
theorem differentiableAt_of_tendstoUniformlyOn_ball [CompleteSpace F] {f : ℕ → E → F} {g : E → F}
    {x : E} {r : ℝ} (hr : 0 < r) (hf : ∀ i, DifferentiableOn ℂ (f i) (ball x r))
    (hfg : TendstoUniformlyOn f g atTop (ball x r)) : DifferentiableAt ℂ g x := by
  have hc := hfg.uniformCauchySeqOn
  rw [Metric.uniformCauchySeqOn_iff] at hc
  have hc' : UniformCauchySeqOn (fun i => fderiv ℂ (f i)) atTop (ball x (r / 2)) := by
    rw [Metric.uniformCauchySeqOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hc (ε * r / 8) (by positivity)
    refine ⟨N, fun m hm k hk y hy => ?_⟩
    have hsub : ball y (r / 2) ⊆ ball x r :=
      ball_subset_ball' (by linarith [mem_ball.mp hy])
    have hyx : y ∈ ball x r := hsub (mem_ball_self (half_pos hr))
    have hd : DifferentiableOn ℂ (f m - f k) (ball y (r / 2)) := ((hf m).sub (hf k)).mono hsub
    have hb := norm_fderiv_le_of_norm_le (half_pos hr) hd (M := ε * r / 8) (fun w hw => by
      have := hN m hm k hk w (hsub hw)
      rw [dist_eq_norm] at this
      exact this.le)
    have e : fderiv ℂ (f m - f k) y = fderiv ℂ (f m) y - fderiv ℂ (f k) y :=
      fderiv_sub ((hf m).differentiableAt (isOpen_ball.mem_nhds hyx))
        ((hf k).differentiableAt (isOpen_ball.mem_nhds hyx))
    rw [dist_eq_norm, ← e]
    calc ‖fderiv ℂ (f m - f k) y‖ ≤ 2 * (ε * r / 8) / (r / 2) := hb
      _ = ε / 2 := by field_simp; ring
      _ < ε := half_lt_self hε
  have htend : ∀ y ∈ ball x (r / 2), Tendsto (fun i => fderiv ℂ (f i) y) atTop
      (𝓝 (limUnder atTop fun i => fderiv ℂ (f i) y)) := fun y hy =>
by
    obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete (hc'.cauchy_map hy)
    rw [ha.limUnder_eq]
    exact ha
  have hsub : ball x (r / 2) ⊆ ball x r := ball_subset_ball (by linarith)
  exact (hasFDerivAt_of_tendstoUniformlyOn isOpen_ball
    (hc'.tendstoUniformlyOn_of_tendsto htend)
    (fun n y hy => ((hf n).differentiableAt (isOpen_ball.mem_nhds (hsub hy))).hasFDerivAt)
    (fun y hy => hfg.tendsto_at (hsub hy)) (mem_ball_self (half_pos hr))).differentiableAt

/-- If `f` is holomorphic on an open set, so is `z ↦ f'(z) v` for every direction `v`. -/
theorem differentiableOn_fderiv_apply [CompleteSpace F] {U : Set E} (hU : IsOpen U) {f : E → F}
    (hf : DifferentiableOn ℂ f U) (v : E) :
    DifferentiableOn ℂ (fun z => fderiv ℂ f z v) U := by
  intro x hx
  refine DifferentiableAt.differentiableWithinAt ?_
  -- a ball on which `f` is bounded
  obtain ⟨R, hR, hRU, hRM⟩ : ∃ R > 0, ball x R ⊆ U ∧ ∀ y ∈ ball x R, ‖f y‖ ≤ ‖f x‖ + 1 := by
    have hcont : ContinuousAt f x := (hf.differentiableAt (hU.mem_nhds hx)).continuousAt
    have h1 : ∀ᶠ y in 𝓝 x, y ∈ U ∧ dist (f y) (f x) < 1 :=
      Filter.Eventually.and (hU.eventually_mem hx) (hcont (ball_mem_nhds _ one_pos))
    obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.mp h1
    refine ⟨R, hR, fun y hy => (hball y hy).1, fun y hy => ?_⟩
    have := (hball y hy).2
    rw [dist_eq_norm] at this
    calc ‖f y‖ = ‖f x + (f y - f x)‖ := by congr 1; abel
      _ ≤ ‖f x‖ + ‖f y - f x‖ := norm_add_le _ _
      _ ≤ ‖f x‖ + 1 := by gcongr
  set M := ‖f x‖ + 1 with hMdef
  have hM0 : 0 < M := by positivity
  set r := R / 3 with hrdef
  have hr : 0 < r := by positivity
  set δ : ℝ := r / (‖v‖ + 1) with hδdef
  have hδ : 0 < δ := by positivity
  let t : ℕ → ℝ := fun k => δ * (1 / ((k : ℝ) + 1))
  have ht0 : ∀ k, 0 < t k := fun k => by positivity
  have htδ : ∀ k, t k ≤ δ := fun k => by
    have : 1 / ((k : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc t k ≤ δ * 1 := mul_le_mul_of_nonneg_left this hδ.le
      _ = δ := mul_one _
  have htv : ∀ k, ‖((t k : ℂ)) • v‖ < r := fun k => by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (ht0 k).le]
    calc t k * ‖v‖ ≤ δ * ‖v‖ := by gcongr; exact htδ k
      _ < δ * (‖v‖ + 1) := by gcongr; linarith
      _ = r := by rw [hδdef]; field_simp
  let Q : ℕ → E → F := fun k y => ((t k : ℂ))⁻¹ • (f (y + (t k : ℂ) • v) - f y)
  have hQ : ∀ k, DifferentiableOn ℂ (Q k) (ball x r) := by
    intro k
    have hsub1 : ball x r ⊆ U := (ball_subset_ball (by linarith)).trans hRU
    have hmap : MapsTo (fun y : E => y + (t k : ℂ) • v) (ball x r) U := by
      intro y hy
      refine hRU ?_
      rw [mem_ball_iff_norm] at hy ⊢
      calc ‖y + (t k : ℂ) • v - x‖ = ‖(y - x) + (t k : ℂ) • v‖ := by congr 1; abel
        _ ≤ ‖y - x‖ + ‖(t k : ℂ) • v‖ := norm_add_le _ _
        _ < r + r := add_lt_add hy (htv k)
        _ ≤ R := by linarith
    exact ((hf.comp (differentiable_id.add_const _).differentiableOn hmap).sub
      (hf.mono hsub1)).const_smul _
  refine differentiableAt_of_tendstoUniformlyOn_ball hr hQ ?_
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hlim : Tendsto (fun k : ℕ => 4 * M * ‖v‖ ^ 2 / r ^ 2 * t k) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h := (h0.const_mul δ).const_mul (4 * M * ‖v‖ ^ 2 / r ^ 2)
    simp only [mul_zero] at h
    exact h
  filter_upwards [hlim.eventually (gt_mem_nhds hε)] with k hk y hy
  have hsub : ball y r ⊆ ball x R := ball_subset_ball' (by linarith [mem_ball.mp hy])
  have hd : DifferentiableOn ℂ f (ball y r) := hf.mono (hsub.trans hRU)
  have hz : y + (t k : ℂ) • v ∈ ball y r := by
    rw [mem_ball_iff_norm]; simpa using htv k
  have key := norm_sub_sub_fderiv_le hr hd (fun w hw => hRM w (hsub hw)) hz
  have htk : ‖(t k : ℂ)‖ = t k := by rw [Complex.norm_real, Real.norm_of_nonneg (ht0 k).le]
  have hne : (t k : ℂ) ≠ 0 := by exact_mod_cast (ht0 k).ne'
  have e1 : y + (t k : ℂ) • v - y = (t k : ℂ) • v := by abel
  rw [e1, map_smul] at key
  have e2 : fderiv ℂ f y v - Q k y =
      -(((t k : ℂ))⁻¹ • (f (y + (t k : ℂ) • v) - f y - (t k : ℂ) • fderiv ℂ f y v)) := by
    simp only [Q, smul_sub, inv_smul_smul₀ hne]
    abel
  rw [dist_eq_norm, e2, norm_neg, norm_smul, norm_inv, htk]
  have hnv : ‖(t k : ℂ) • v‖ = t k * ‖v‖ := by rw [norm_smul, htk]
  rw [hnv] at key
  calc (t k)⁻¹ * ‖f (y + (t k : ℂ) • v) - f y - (t k : ℂ) • fderiv ℂ f y v‖
      ≤ (t k)⁻¹ * (4 * M * (t k * ‖v‖ / r) ^ 2) := by
        gcongr
    _ = 4 * M * ‖v‖ ^ 2 / r ^ 2 * t k := by
        have := (ht0 k).ne'
        field_simp
    _ < ε := hk

/-- A holomorphic map on an open subset of a finite-dimensional complex space is `C^n`. -/
theorem contDiffOn_of_differentiableOn [FiniteDimensional ℂ E] [CompleteSpace F] {U : Set E}
    (hU : IsOpen U) (n : ℕ) : ∀ {f : E → F}, DifferentiableOn ℂ f U → ContDiffOn ℂ n f U := by
  induction n with
  | zero => intro f hf; exact contDiffOn_zero.mpr hf.continuousOn
  | succ n ih =>
    intro f hf
    have h := (contDiffOn_succ_iff_fderiv_apply (𝕜 := ℂ) (n := (n : WithTop ℕ∞)) (f := f)
      hU.uniqueDiffOn).mpr
      ⟨hf, by simp, fun v => (ih (differentiableOn_fderiv_apply hU hf v)).congr
        (fun z hz => by rw [fderivWithin_of_isOpen hU hz])⟩
    exact_mod_cast h

/-- A holomorphic map on an open subset of a finite-dimensional complex space is smooth. -/
theorem contDiffOn_infty_of_differentiableOn [FiniteDimensional ℂ E] [CompleteSpace F] {U : Set E}
    (hU : IsOpen U) {f : E → F} (hf : DifferentiableOn ℂ f U) :
    ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f U :=
  contDiffOn_infty.mpr fun n => contDiffOn_of_differentiableOn hU n hf

section clm

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- A family of continuous linear maps `T z : X →L[ℂ] F` that is bounded on a ball and such that
`z ↦ T z u` is holomorphic there for every `u`, is holomorphic at the centre in operator norm,
and its derivative is computed pointwise. -/
theorem differentiableAt_clm_of_apply {T : E → (X →L[ℂ] F)} {x : E} {r M : ℝ} (hr : 0 < r)
    (hT : ∀ u : X, DifferentiableOn ℂ (fun z => T z u) (ball x r))
    (hM : ∀ z ∈ ball x r, ‖T z‖ ≤ M) :
    DifferentiableAt ℂ T x ∧
      ∀ (h : E) (u : X), fderiv ℂ T x h u = fderiv ℂ (fun z => T z u) x h := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x (mem_ball_self hr))
  have hdx : ∀ u : X, DifferentiableAt ℂ (fun z => T z u) x := fun u =>
    (hT u).differentiableAt (ball_mem_nhds x hr)
  have hMu : ∀ u : X, ∀ z ∈ ball x r, ‖T z u‖ ≤ M * ‖u‖ := fun u z hz =>
    ((T z).le_opNorm u).trans (by gcongr; exact hM z hz)
  let B : E →ₗ[ℂ] X →ₗ[ℂ] F := LinearMap.mk₂ ℂ (fun h u => fderiv ℂ (fun z => T z u) x h)
    (fun h₁ h₂ u => map_add _ _ _) (fun c h u => map_smul _ _ _)
    (fun h u₁ u₂ => by
      have e : (fun z => T z (u₁ + u₂)) = (fun z => T z u₁) + fun z => T z u₂ := by
        ext z; simp
      rw [e, fderiv_add (hdx u₁) (hdx u₂)]; rfl)
    (fun c h u => by
      have e : (fun z => T z (c • u)) = c • fun z => T z u := by
        ext z; simp
      rw [e, fderiv_const_smul (hdx u)]; rfl)
  have hB : ∀ h u, ‖B h u‖ ≤ 2 * M / r * ‖h‖ * ‖u‖ := by
    intro h u
    have h1 := norm_fderiv_le_of_norm_le hr (hT u) (hMu u)
    calc ‖B h u‖ ≤ ‖fderiv ℂ (fun z => T z u) x‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ (2 * (M * ‖u‖) / r) * ‖h‖ := by gcongr
      _ = 2 * M / r * ‖h‖ * ‖u‖ := by ring
  let L : E →L[ℂ] X →L[ℂ] F := B.mkContinuous₂ (2 * M / r) hB
  have hL : ∀ h u, L h u = fderiv ℂ (fun z => T z u) x h := fun h u => rfl
  have hfd : HasFDerivAt T L x := by
    rw [hasFDerivAt_iff_isLittleO_nhds_zero]
    have hO : (fun h : E => T (x + h) - T x - L h) =O[𝓝 0] fun h : E => ‖h‖ ^ 2 := by
      refine Asymptotics.IsBigO.of_bound (4 * M / r ^ 2) ?_
      filter_upwards [ball_mem_nhds (0 : E) hr] with h hh
      have hxh : x + h ∈ ball x r := by
        rw [mem_ball_iff_norm]; simpa using hh
      rw [Real.norm_of_nonneg (by positivity)]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
      have key := norm_sub_sub_fderiv_le hr (hT u) (hMu u) hxh
      simp only [add_sub_cancel_left] at key
      calc ‖(T (x + h) - T x - L h) u‖
          = ‖T (x + h) u - T x u - fderiv ℂ (fun z => T z u) x h‖ := by
            simp [hL]
        _ ≤ 4 * (M * ‖u‖) * (‖h‖ / r) ^ 2 := key
        _ = 4 * M / r ^ 2 * ‖h‖ ^ 2 * ‖u‖ := by field_simp
    exact hO.trans_isLittleO (Asymptotics.isLittleO_norm_pow_id one_lt_two)
  refine ⟨hfd.differentiableAt, fun h u => ?_⟩
  rw [hfd.fderiv, hL]

end clm

end CConvexGromov.Standard.BergmanReproducing

