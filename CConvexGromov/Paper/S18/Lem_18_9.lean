import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import CConvexGromov.Foundations.Domains
import CConvexGromov.Paper.S18.Lem_18_10_1

namespace CConvexGromov.Paper

open CConvexGromov
open scoped ContDiff Topology

/-- `[lem:R-hadamard]` Hadamard division: if `ρ₁`, `ρ₂` are smooth local defining functions of `Ω`
at `p` and `ρ₁ p = 0`, then for every `N` there is `H` of class `C^N` at `p` with `ρ₂ = H * ρ₁`
near `p`. -/
theorem lem_18_9 {n : ℕ} (Ω : Set (Cn n)) (p : Cn n) (ρ₁ ρ₂ : Cn n → ℝ)
    (h₁ : IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω p ρ₁)
    (h₂ : IsLocalDefiningFunction (∞ : WithTop ℕ∞) Ω p ρ₂)
    (hp : ρ₁ p = 0) (N : ℕ) :
    ∃ H : Cn n → ℝ, ContDiffAt ℝ N H p ∧ ∀ᶠ y in 𝓝 p, ρ₂ y = H y * ρ₁ y := by
  obtain ⟨U₁, hU₁, hc₁, hs₁, hd₁⟩ := h₁
  obtain ⟨U₂, hU₂, hc₂, hs₂, hd₂⟩ := h₂
  have hρ₁ : ContDiffAt ℝ (∞ : WithTop ℕ∞) ρ₁ p := hc₁.contDiffAt hU₁
  set ℓ : Cn n →L[ℝ] ℝ := fderiv ℝ ρ₁ p with hℓ
  obtain ⟨v, hv⟩ : ∃ v, ℓ v = 1 := by
    obtain ⟨v0, hv0⟩ := ContinuousLinearMap.exists_ne_zero hd₁
    exact ⟨(ℓ v0)⁻¹ • v0, by simp [hv0]⟩
  -- the straightening map
  let Φ : Cn n → Cn n := fun y => y + (ρ₁ y - ℓ (y - p)) • v
  have hΦp : Φ p = p := by simp [Φ, hp]
  have hΦℓ : ∀ y, ℓ (Φ y - p) = ρ₁ y := by
    intro y
    have : Φ y - p = (y - p) + (ρ₁ y - ℓ (y - p)) • v := by simp only [Φ]; abel
    rw [this, map_add, map_smul, hv]
    simp
  have hΦc : ContDiffAt ℝ (∞ : WithTop ℕ∞) Φ p :=
    contDiffAt_id.add ((hρ₁.sub (ℓ.contDiff.contDiffAt.comp p
      (contDiffAt_id.sub contDiffAt_const))).smul contDiffAt_const)
  have hΦ' : HasFDerivAt Φ
      ((ContinuousLinearEquiv.refl ℝ (Cn n) : Cn n ≃L[ℝ] Cn n) : Cn n →L[ℝ] Cn n) p := by
    have h1 : HasFDerivAt ρ₁ ℓ p := (hρ₁.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun y => ℓ (y - p)) (ℓ.comp (ContinuousLinearMap.id ℝ (Cn n))) p :=
      ℓ.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)
    have h3 := (hasFDerivAt_id p).add ((h1.sub h2).smul_const v)
    refine h3.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
  have hn0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hstrict := hΦc.hasStrictFDerivAt' hΦ' hn0
  set Ψ : Cn n → Cn n := hΦc.localInverse hΦ' hn0 with hΨ
  have hΨp : Ψ p = p := by
    have := hΦc.localInverse_apply_image hΦ' hn0
    rwa [hΦp] at this
  have hΨc : ContDiffAt ℝ (∞ : WithTop ℕ∞) Ψ p := by
    have := hΦc.to_localInverse hΦ' hn0
    rwa [hΦp] at this
  have hN1 : (((N + 1 : ℕ)) : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
  have hΨN : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) Ψ z :=
    (hΨc.of_le hN1).eventually (by simp)
  have hleft : ∀ᶠ y in 𝓝 p, Ψ (Φ y) = y := hstrict.eventually_left_inverse
  have hright : ∀ᶠ z in 𝓝 p, Φ (Ψ z) = z := by
    have := hstrict.eventually_right_inverse
    rwa [hΦp] at this
  have hΨt : Filter.Tendsto Ψ (𝓝 p) (𝓝 p) := by
    have := hΨc.continuousAt.tendsto
    rwa [hΨp] at this
  have hW : ∀ᶠ z in 𝓝 p, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) Ψ z ∧ Φ (Ψ z) = z ∧
      Ψ z ∈ interior U₁ ∧ Ψ z ∈ interior U₂ := by
    filter_upwards [hΨN, hright, hΨt.eventually (interior_mem_nhds.mpr hU₁),
      hΨt.eventually (interior_mem_nhds.mpr hU₂)] with z a b c d using ⟨a, b, c, d⟩
  obtain ⟨r, hr, hB⟩ := Metric.eventually_nhds_iff_ball.mp hW
  -- `ρ₂` in the straightened coordinates
  set σ : Cn n → ℝ := fun z => ρ₂ (Ψ z) with hσ
  have hσc : ∀ z ∈ Metric.ball p r, ContDiffAt ℝ ((N + 1 : ℕ) : WithTop ℕ∞) σ z := by
    intro z hz
    obtain ⟨a, b, c, d⟩ := hB z hz
    have : ContDiffAt ℝ (∞ : WithTop ℕ∞) ρ₂ (Ψ z) :=
      hc₂.contDiffAt (mem_interior_iff_mem_nhds.mp d)
    exact (this.of_le hN1).comp z a
  have hρΨ : ∀ z ∈ Metric.ball p r, ρ₁ (Ψ z) = ℓ (z - p) := by
    intro z hz
    rw [← hΦℓ (Ψ z), (hB z hz).2.1]
  have hσ0 : ∀ z ∈ Metric.ball p r, ℓ (z - p) = 0 → σ z = 0 := by
    intro z hz hz0
    obtain ⟨a, b, c, d⟩ := hB z hz
    apply le_antisymm
    · have hcont : ContinuousAt σ z := (hσc z hz).continuousAt
      have hpath : Filter.Tendsto (fun ε : ℝ => z - ε • v) (𝓝[>] 0) (𝓝 z) := by
        have hcp : Continuous fun ε : ℝ => z - ε • v := by fun_prop
        have h := hcp.tendsto 0
        simp only [zero_smul, sub_zero] at h
        exact h.mono_left nhdsWithin_le_nhds
      have ht : Filter.Tendsto (fun ε : ℝ => σ (z - ε • v)) (𝓝[>] 0) (𝓝 (σ z)) :=
        hcont.tendsto.comp hpath
      refine le_of_tendsto ht ?_
      filter_upwards [hpath.eventually (Metric.isOpen_ball.mem_nhds hz), self_mem_nhdsWithin]
        with ε hε hpos
      obtain ⟨a', b', c', d'⟩ := hB _ hε
      have h1 : ρ₁ (Ψ (z - ε • v)) < 0 := by
        rw [hρΨ _ hε]
        have : z - ε • v - p = (z - p) - ε • v := by abel
        rw [this, map_sub, hz0, map_smul, hv]
        simpa using hpos
      have hΩ : Ψ (z - ε • v) ∈ Ω := (hs₁ _ (interior_subset c')).mpr h1
      exact ((hs₂ _ (interior_subset d')).mp hΩ).le
    · have h1 : ρ₁ (Ψ z) = 0 := by rw [hρΨ z hz, hz0]
      have hΩ : Ψ z ∉ Ω := fun h => by
        have := (hs₁ _ (interior_subset c)).mp h
        rw [h1] at this
        exact lt_irrefl _ this
      exact not_lt.mp fun h => hΩ ((hs₂ _ (interior_subset d)).mpr h)
  -- cut off to get a globally defined function
  let b : ContDiffBump p := ⟨r / 4, r / 2, by positivity, by linarith⟩
  set σ' : Cn n → ℝ := fun z => b z * σ z with hσ'
  have hσ'c : ContDiff ℝ ((N + 1 : ℕ) : WithTop ℕ∞) σ' := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : z ∈ Metric.ball p r
    · exact b.contDiffAt.mul (hσc z hz)
    · have hev : σ' =ᶠ[𝓝 z] fun _ => (0 : ℝ) := by
        have hopen : IsOpen (Metric.closedBall p (r / 2))ᶜ :=
          Metric.isClosed_closedBall.isOpen_compl
        have hzc : z ∈ (Metric.closedBall p (r / 2))ᶜ := by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, Metric.mem_ball, not_le,
            not_lt] at hz ⊢
          linarith
        filter_upwards [hopen.mem_nhds hzc] with y hy
        have hy' : r / 2 < dist y p := not_le.mp hy
        have hb0 : b y = 0 := b.zero_of_le_dist hy'.le
        simp [σ', hb0]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- the quotient as a parametric integral
  let c : Cn n × ℝ → Cn n := fun q => (q.1 - ℓ (q.1 - p) • v) + (q.2 * ℓ (q.1 - p)) • v
  have hcc : ContDiff ℝ (N : WithTop ℕ∞) c := by fun_prop
  let G : Cn n × ℝ → ℝ := fun q => fderiv ℝ σ' (c q) v
  have hGc : ContDiff ℝ (N : WithTop ℕ∞) G :=
    ((hσ'c.fderiv_right (m := N) (by norm_cast)).comp hcc).clm_apply contDiff_const
  set h : Cn n → ℝ := fun z => ∫ t in (0 : ℝ)..1, G (z, t) with hh
  have hhc : ContDiff ℝ (N : WithTop ℕ∞) h := lem_18_10_1 N G hGc
  have hftc : ∀ z, σ' z - σ' (z - ℓ (z - p) • v) = ℓ (z - p) * h z := by
    intro z
    have hd : Differentiable ℝ σ' := hσ'c.differentiable (by simp)
    have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => σ' (c (z, t))) (ℓ (z - p) * G (z, t)) t := by
      intro t _
      have hc1 : HasDerivAt (fun t : ℝ => c (z, t)) (ℓ (z - p) • v) t := by
        have := (((hasDerivAt_id t).mul_const (ℓ (z - p))).smul_const v).const_add
          (z - ℓ (z - p) • v)
        simpa [c] using this
      have := (hd (c (z, t))).hasFDerivAt.comp_hasDerivAt t hc1
      simpa [G, Function.comp_def] using this
    have hint : IntervalIntegrable (fun t : ℝ => ℓ (z - p) * G (z, t)) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (hGc.continuous.comp (Continuous.prodMk_right z))).intervalIntegrable
        _ _
    have key := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
    rw [intervalIntegral.integral_const_mul] at key
    have e1 : c (z, 1) = z := by simp [c]
    have e0 : c (z, 0) = z - ℓ (z - p) • v := by simp [c]
    beta_reduce at key
    rw [e1, e0] at key
    exact key.symm
  refine ⟨fun y => h (Φ y), hhc.contDiffAt.comp p (hΦc.of_le (by exact_mod_cast le_top)), ?_⟩
  have hΦt : Filter.Tendsto Φ (𝓝 p) (𝓝 p) := by
    have := hΦc.continuousAt.tendsto
    rwa [hΦp] at this
  have hθt : Filter.Tendsto (fun y => Φ y - ℓ (Φ y - p) • v) (𝓝 p) (𝓝 p) := by
    have hθ : Continuous fun z : Cn n => z - ℓ (z - p) • v := by fun_prop
    have := (hθ.tendsto p).comp hΦt
    simpa [Function.comp_def] using this
  have hq : Metric.ball p (r / 4) ∈ 𝓝 p := Metric.ball_mem_nhds p (by positivity)
  filter_upwards [hleft, hΦt.eventually hq, hθt.eventually hq] with y hy h1 h2
  have hb1 : b (Φ y) = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall h1)
  have hb2 : b (Φ y - ℓ (Φ y - p) • v) = 1 :=
    b.one_of_mem_closedBall (Metric.ball_subset_closedBall h2)
  have hin : Φ y - ℓ (Φ y - p) • v ∈ Metric.ball p r :=
    Metric.ball_subset_ball (by linarith) h2
  have hzero : σ (Φ y - ℓ (Φ y - p) • v) = 0 := by
    apply hσ0 _ hin
    have : Φ y - ℓ (Φ y - p) • v - p = (Φ y - p) - ℓ (Φ y - p) • v := by abel
    rw [this, map_sub, map_smul, hv]
    simp
  have key := hftc (Φ y)
  simp only [σ', hb1, hb2, hzero, one_mul, mul_zero, sub_zero] at key
  rw [hΦℓ] at key
  have e : σ (Φ y) = ρ₂ y := by simp only [σ]; rw [hy]
  rw [← e, key, mul_comm]

end CConvexGromov.Paper
