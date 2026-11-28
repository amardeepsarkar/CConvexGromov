import CConvexGromov.Foundations.FiniteType
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# API for D'Angelo one-type and affine plane contact orders

Proved interface for `CConvexGromov/Foundations/FiniteType.lean` so downstream sections (§1, §3,
§4, §5, §6, §17, and `Sanity`) do not need to unfold `realVanishingOrder`, `IsHolCurveGerm`,
`contactRatio`, `oneTypeWith`, `oneType`, `IsFiniteType`, `maxType`, `planeVanishingOrder`,
`planeTypeWith`, `planeType`, `maxPlaneType`, or `maxLineType`.
-/

namespace CConvexGromov

open scoped ContDiff ENNReal InnerProductSpace Topology

/-! ## 1. Boundary and local defining function preliminaries -/

/-- A bounded domain in `ℂⁿ` (`n ≥ 1`) has nonempty frontier. -/
theorem frontier_nonempty_of_isBounded_isDomain {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) : (frontier Ω).Nonempty := by
  by_contra hfr
  rw [Set.not_nonempty_iff_eq_empty] at hfr
  have hcl : closure Ω = Ω := by
    rw [closure_eq_interior_union_frontier, hfr, Set.union_empty, hD.1.interior_eq]
  have hclopen : IsClopen Ω := ⟨isClosed_of_closure_subset hcl.le, hD.1⟩
  rcases isClopen_iff.mp hclopen with h_empty | h_univ
  · exact hD.2.nonempty.ne_empty h_empty
  · rcases hb.subset_closedBall (0 : Cn n) with ⟨R, hR⟩
    let e₀ : Cn n := EuclideanSpace.single ⟨0, by omega⟩ 1
    have he₀ : ‖e₀‖ = 1 := by simp [e₀]
    let z : Cn n := ((max R 0 + 1 : ℝ) : ℂ) • e₀
    have hz_mem : z ∈ Metric.closedBall (0 : Cn n) R := hR (h_univ ▸ Set.mem_univ z)
    rw [Metric.mem_closedBall, dist_zero_right] at hz_mem
    have hz_norm : ‖z‖ = max R 0 + 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), he₀, mul_one]
    linarith [le_max_left R 0]

/-- If `Ω` is bounded in `ℂⁿ`, its frontier is compact. -/
theorem isCompact_frontier_of_isBounded {n : ℕ} {Ω : Set (Cn n)} (hb : Bornology.IsBounded Ω) :
    IsCompact (frontier Ω) := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  rcases hb.subset_closedBall (0 : Cn n) with ⟨R, hR⟩
  exact (isCompact_closedBall (0 : Cn n) R).of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans (closure_minimal hR Metric.isClosed_closedBall))

/-- Any `C^k` local defining function for `Ω` at a boundary point `p ∈ frontier Ω` vanishes at `p`. -/
theorem IsLocalDefiningFunction.eval_eq_zero {n : ℕ} {k : WithTop ℕ∞} {Ω : Set (Cn n)} {p : Cn n}
    {ρ : Cn n → ℝ} (hp : p ∈ frontier Ω) (hρ : IsLocalDefiningFunction k Ω p ρ) :
    ρ p = 0 := by
  rcases hρ with ⟨U, hU, hcd, hiff, -⟩
  have hcont : ContinuousAt ρ p := hcd.continuousOn.continuousAt hU
  apply le_antisymm
  · by_contra hpos
    have hpos' : 0 < ρ p := lt_of_not_ge hpos
    have hnhds : U ∩ ρ ⁻¹' Set.Ioi 0 ∈ 𝓝 p :=
      Filter.inter_mem hU (hcont.preimage_mem_nhds (isOpen_Ioi.mem_nhds hpos'))
    rcases mem_closure_iff_nhds.mp hp.1 _ hnhds with ⟨x, ⟨hxU, hxρ⟩, hxΩ⟩
    exact absurd ((hiff x hxU).mp hxΩ) (not_lt_of_gt hxρ)
  · by_contra hneg
    have hneg' : ρ p < 0 := lt_of_not_ge hneg
    have hnhds : U ∩ ρ ⁻¹' Set.Iio 0 ∈ 𝓝 p :=
      Filter.inter_mem hU (hcont.preimage_mem_nhds (isOpen_Iio.mem_nhds hneg'))
    have hsub : U ∩ ρ ⁻¹' Set.Iio 0 ⊆ Ω := fun x ⟨hxU, hxρ⟩ => (hiff x hxU).mpr hxρ
    exact hp.2 (mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset hnhds hsub))

/-- Any `C^k` local defining function for `Ω` at `p` is `ContDiffAt ℝ k` at `p`. -/
theorem IsLocalDefiningFunction.contDiffAt {n : ℕ} {k : WithTop ℕ∞} {Ω : Set (Cn n)} {p : Cn n}
    {ρ : Cn n → ℝ} (hρ : IsLocalDefiningFunction k Ω p ρ) : ContDiffAt ℝ k ρ p := by
  rcases hρ with ⟨U, hU, hcd, -, -⟩
  exact hcd.contDiffAt hU

/-- Any `C^k` local defining function (`k ≠ 0`) for `Ω` at `p` is differentiable over `ℝ` at `p`. -/
private theorem isLocalDefiningFunction_differentiableAt {n : ℕ} {k : WithTop ℕ∞} (hk : k ≠ 0)
    {Ω : Set (Cn n)} {p : Cn n} {ρ : Cn n → ℝ} (hρ : IsLocalDefiningFunction k Ω p ρ) :
    DifferentiableAt ℝ ρ p :=
  hρ.contDiffAt.differentiableAt hk

/-! ## 2. `realVanishingOrder` and `planeVanishingOrder` -/

/-- `realVanishingOrder f z` is bounded above by `m` whenever `iteratedFDeriv ℝ m f z ≠ 0`. -/
theorem realVanishingOrder_le_natCast {f : ℂ → ℝ} {z : ℂ} {m : ℕ}
    (h : iteratedFDeriv ℝ m f z ≠ 0) : realVanishingOrder f z ≤ m :=
  sInf_le ⟨m, h, rfl⟩

/-- `(N : ℕ∞) ≤ realVanishingOrder f z` iff all real Fréchet derivatives of order `< N` vanish at `z`. -/
theorem natCast_le_realVanishingOrder_iff {f : ℂ → ℝ} {z : ℂ} {N : ℕ} :
    (N : ℕ∞) ≤ realVanishingOrder f z ↔ ∀ m < N, iteratedFDeriv ℝ m f z = 0 := by
  unfold realVanishingOrder
  constructor
  · intro h m hm
    by_contra hne
    have hle : (N : ℕ∞) ≤ (m : ℕ∞) := h.trans (sInf_le ⟨m, hne, rfl⟩)
    exact (not_le_of_gt hm) (ENat.natCast_le_natCast.mp hle)
  · intro h
    refine le_sInf ?_
    rintro _ ⟨m, hne, rfl⟩
    refine ENat.natCast_le_natCast.mpr ?_
    by_contra hlt
    exact hne (h m (lt_of_not_ge hlt))

/-- `realVanishingOrder f z = ⊤` iff all real Fréchet derivatives of `f` vanish at `z`. -/
theorem realVanishingOrder_eq_top_iff {f : ℂ → ℝ} {z : ℂ} :
    realVanishingOrder f z = ⊤ ↔ ∀ m : ℕ, iteratedFDeriv ℝ m f z = 0 := by
  unfold realVanishingOrder
  rw [sInf_eq_top]
  constructor
  · intro h m
    by_contra hne
    exact ENat.natCast_ne_top m (h (m : ℕ∞) ⟨m, hne, rfl⟩)
  · rintro h _ ⟨m, hne, rfl⟩
    exact absurd (h m) hne

/-- `1 ≤ realVanishingOrder f z` iff `f z = 0`. -/
theorem one_le_realVanishingOrder_iff {f : ℂ → ℝ} {z : ℂ} :
    1 ≤ realVanishingOrder f z ↔ f z = 0 := by
  have h := natCast_le_realVanishingOrder_iff (f := f) (z := z) (N := 1)
  simp only [Nat.cast_one, Nat.lt_one_iff] at h
  rw [h]
  constructor
  · intro hm
    simpa using congr_arg (fun L => L 0) (hm 0 rfl)
  · intro hf0 m hm
    subst hm
    ext x
    simp [hf0]

/-- `realVanishingOrder f z = 0` iff `f z ≠ 0`. -/
theorem realVanishingOrder_eq_zero_iff {f : ℂ → ℝ} {z : ℂ} :
    realVanishingOrder f z = 0 ↔ f z ≠ 0 := by
  rw [← not_iff_not, not_ne_iff, ← one_le_realVanishingOrder_iff]
  rcases eq_or_ne (realVanishingOrder f z) 0 with h | h
  · simp [h]
  · simp [h, Order.one_le_iff_ne_zero]

/-- `2 ≤ realVanishingOrder f z` iff `f z = 0` and `fderiv ℝ f z = 0`. -/
theorem two_le_realVanishingOrder_iff {f : ℂ → ℝ} {z : ℂ} :
    2 ≤ realVanishingOrder f z ↔ f z = 0 ∧ fderiv ℝ f z = 0 := by
  have h := natCast_le_realVanishingOrder_iff (f := f) (z := z) (N := 2)
  simp only [Nat.cast_ofNat] at h
  rw [h]
  constructor
  · intro hm
    refine ⟨?_, ?_⟩
    · simpa using congr_arg (fun L => L 0) (hm 0 (by omega))
    · have h1 := hm 1 (by omega)
      ext v
      have hv := congr_arg (fun L => L (fun _ => v)) h1
      simpa [iteratedFDeriv_one_apply] using hv
  · rintro ⟨hf0, hf1⟩ m hm
    interval_cases m
    · ext x
      simp [hf0]
    · ext x
      simp [iteratedFDeriv_one_apply, hf1]

/-- `realVanishingOrder` depends only on the germ of `f` at `z`. -/
theorem realVanishingOrder_congr_nhds {f g : ℂ → ℝ} {z : ℂ} (h : f =ᶠ[𝓝 z] g) :
    realVanishingOrder f z = realVanishingOrder g z := by
  unfold realVanishingOrder
  congr 1
  ext x
  simp only [Set.mem_image]
  congr! 3 with m
  exact Iff.ne ((h.iteratedFDeriv ℝ m).eq_of_nhds ▸ Iff.rfl)

/-- `planeVanishingOrder f` is bounded above by `m` whenever `iteratedFDeriv ℝ m f 0 ≠ 0`. -/
theorem planeVanishingOrder_le_natCast {k : ℕ} {f : Cn k → ℝ} {m : ℕ}
    (h : iteratedFDeriv ℝ m f 0 ≠ 0) : planeVanishingOrder f ≤ m :=
  sInf_le ⟨m, h, rfl⟩

/-- `(N : ℕ∞) ≤ planeVanishingOrder f` iff all real Fréchet derivatives of order `< N` vanish at `0`. -/
theorem natCast_le_planeVanishingOrder_iff {k : ℕ} {f : Cn k → ℝ} {N : ℕ} :
    (N : ℕ∞) ≤ planeVanishingOrder f ↔ ∀ m < N, iteratedFDeriv ℝ m f 0 = 0 := by
  unfold planeVanishingOrder
  constructor
  · intro h m hm
    by_contra hne
    have hle : (N : ℕ∞) ≤ (m : ℕ∞) := h.trans (sInf_le ⟨m, hne, rfl⟩)
    exact (not_le_of_gt hm) (ENat.natCast_le_natCast.mp hle)
  · intro h
    refine le_sInf ?_
    rintro _ ⟨m, hne, rfl⟩
    refine ENat.natCast_le_natCast.mpr ?_
    by_contra hlt
    exact hne (h m (lt_of_not_ge hlt))

/-- `planeVanishingOrder f = ⊤` iff all real Fréchet derivatives of `f` vanish at `0`. -/
theorem planeVanishingOrder_eq_top_iff {k : ℕ} {f : Cn k → ℝ} :
    planeVanishingOrder f = ⊤ ↔ ∀ m : ℕ, iteratedFDeriv ℝ m f 0 = 0 := by
  unfold planeVanishingOrder
  rw [sInf_eq_top]
  constructor
  · intro h m
    by_contra hne
    exact ENat.natCast_ne_top m (h (m : ℕ∞) ⟨m, hne, rfl⟩)
  · rintro h _ ⟨m, hne, rfl⟩
    exact absurd (h m) hne

/-- `1 ≤ planeVanishingOrder f` iff `f 0 = 0`. -/
theorem one_le_planeVanishingOrder_iff {k : ℕ} {f : Cn k → ℝ} :
    1 ≤ planeVanishingOrder f ↔ f 0 = 0 := by
  have h := natCast_le_planeVanishingOrder_iff (f := f) (N := 1)
  simp only [Nat.cast_one, Nat.lt_one_iff] at h
  rw [h]
  constructor
  · intro hm
    simpa using congr_arg (fun L => L 0) (hm 0 rfl)
  · intro hf0 m hm
    subst hm
    ext x
    simp [hf0]

/-- `planeVanishingOrder f = 0` iff `f 0 ≠ 0`. -/
theorem planeVanishingOrder_eq_zero_iff {k : ℕ} {f : Cn k → ℝ} :
    planeVanishingOrder f = 0 ↔ f 0 ≠ 0 := by
  rw [← not_iff_not, not_ne_iff, ← one_le_planeVanishingOrder_iff]
  rcases eq_or_ne (planeVanishingOrder f) 0 with h | h
  · simp [h]
  · simp [h, Order.one_le_iff_ne_zero]

/-- `2 ≤ planeVanishingOrder f` iff `f 0 = 0` and `fderiv ℝ f 0 = 0`. -/
theorem two_le_planeVanishingOrder_iff {k : ℕ} {f : Cn k → ℝ} :
    2 ≤ planeVanishingOrder f ↔ f 0 = 0 ∧ fderiv ℝ f 0 = 0 := by
  have h := natCast_le_planeVanishingOrder_iff (f := f) (N := 2)
  simp only [Nat.cast_ofNat] at h
  rw [h]
  constructor
  · intro hm
    refine ⟨?_, ?_⟩
    · simpa using congr_arg (fun L => L 0) (hm 0 (by omega))
    · have h1 := hm 1 (by omega)
      ext v
      have hv := congr_arg (fun L => L (fun _ => v)) h1
      simpa [iteratedFDeriv_one_apply] using hv
  · rintro ⟨hf0, hf1⟩ m hm
    interval_cases m
    · ext x
      simp [hf0]
    · ext x
      simp [iteratedFDeriv_one_apply, hf1]

/-- `planeVanishingOrder` depends only on the germ of `f` at `0`. -/
theorem planeVanishingOrder_congr_nhds {k : ℕ} {f g : Cn k → ℝ} (h : f =ᶠ[𝓝 0] g) :
    planeVanishingOrder f = planeVanishingOrder g := by
  unfold planeVanishingOrder
  congr 1
  ext x
  simp only [Set.mem_image]
  congr! 3 with m
  exact Iff.ne ((h.iteratedFDeriv ℝ m).eq_of_nhds ▸ Iff.rfl)

/-! ## 3. `IsHolCurveGerm` and `contactRatio` -/

/-- Every nonconstant holomorphic curve germ through `p` has positive finite multiplicity `k ≥ 1`. -/
theorem IsHolCurveGerm.exists_pos_analyticOrderAt {n : ℕ} {p : Cn n} {γ : ℂ → Cn n}
    (hγ : IsHolCurveGerm p γ) :
    ∃ k : ℕ, 0 < k ∧ analyticOrderAt (fun ζ => γ ζ - p) 0 = k := by
  rcases ENat.ne_top_iff_exists.mp hγ.2.2 with ⟨k, hk⟩
  refine ⟨k, Nat.pos_of_ne_zero fun hk0 => ?_, hk.symm⟩
  have hne0 : analyticOrderAt (fun ζ => γ ζ - p) 0 ≠ 0 :=
    analyticOrderAt_ne_zero.mpr ⟨hγ.1.sub analyticAt_const, by simp [hγ.2.1]⟩
  exact hne0 (by simp [← hk, hk0])

/-- Every nonconstant holomorphic curve germ through `p` has `1 ≤ analyticOrderAt (γ · - p) 0`. -/
theorem IsHolCurveGerm.one_le_analyticOrderAt {n : ℕ} {p : Cn n} {γ : ℂ → Cn n}
    (hγ : IsHolCurveGerm p γ) :
    1 ≤ analyticOrderAt (fun ζ => γ ζ - p) 0 := by
  rcases hγ.exists_pos_analyticOrderAt with ⟨k, hk_pos, hk_eq⟩
  rw [hk_eq]
  exact ENat.natCast_le_natCast.mpr hk_pos

/-- An affine complex line `ζ ↦ p + ζ • v` (`v ≠ 0`) has analytic order `1` at `0`. -/
theorem analyticOrderAt_affineLine {n : ℕ} (p : Cn n) {v : Cn n} (hv : v ≠ 0) :
    analyticOrderAt (fun ζ : ℂ => (p + ζ • v) - p) 0 = 1 := by
  have h_an : AnalyticAt ℂ (fun ζ : ℂ => (p + ζ • v) - p) 0 :=
    (analyticAt_const.add (analyticAt_id.smul analyticAt_const)).sub analyticAt_const
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, h_an.analyticOrderAt_eq_natCast]
  exact ⟨fun _ => v, analyticAt_const, hv, Filter.Eventually.of_forall fun ζ => by simp⟩

/-- Every nonzero vector `v ≠ 0` defines an affine line holomorphic curve germ `ζ ↦ p + ζ • v`
through `p`. -/
theorem isHolCurveGerm_affineLine {n : ℕ} (p : Cn n) {v : Cn n} (hv : v ≠ 0) :
    IsHolCurveGerm p (fun ζ : ℂ => p + ζ • v) := by
  refine ⟨analyticAt_const.add (analyticAt_id.smul analyticAt_const), by simp, ?_⟩
  rw [analyticOrderAt_affineLine p hv]
  exact ENat.one_ne_top

/-- On an affine line `ζ ↦ p + ζ • v` (`v ≠ 0`), `contactRatio` equals `realVanishingOrder`. -/
theorem contactRatio_affineLine {n : ℕ} (ρ : Cn n → ℝ) (p : Cn n) {v : Cn n} (hv : v ≠ 0) :
    contactRatio ρ p (fun ζ : ℂ => p + ζ • v) =
      (realVanishingOrder (fun ζ : ℂ => ρ (p + ζ • v)) 0 : ℝ≥0∞) := by
  unfold contactRatio
  rw [analyticOrderAt_affineLine p hv]
  simp [Function.comp_def]

/-- For `hγ : IsHolCurveGerm p γ`, `contactRatio ρ p γ = ⊤` iff `ρ ∘ γ` vanishes to infinite
real order at `0`. -/
theorem IsHolCurveGerm.contactRatio_eq_top_iff {n : ℕ} {ρ : Cn n → ℝ} {p : Cn n} {γ : ℂ → Cn n}
    (hγ : IsHolCurveGerm p γ) :
    contactRatio ρ p γ = ⊤ ↔ realVanishingOrder (ρ ∘ γ) 0 = ⊤ := by
  rcases hγ.exists_pos_analyticOrderAt with ⟨k, hk_pos, hk_eq⟩
  unfold contactRatio
  rw [hk_eq, ENat.toENNReal_coe, ENNReal.div_eq_top]
  have hk_ne_zero : (k : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
  have hk_ne_top : (k : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top k
  simp [hk_ne_zero, hk_ne_top]

/-! ## 4. `oneTypeWith`, `oneType`, `IsFiniteType`, and `maxType` -/

/-- Any nonconstant holomorphic curve germ through `p` bounds `oneTypeWith ρ p` from below. -/
theorem le_oneTypeWith_of_isHolCurveGerm {n : ℕ} {ρ : Cn n → ℝ} {p : Cn n} {γ : ℂ → Cn n}
    (hγ : IsHolCurveGerm p γ) :
    contactRatio ρ p γ ≤ oneTypeWith ρ p :=
  le_iSup₂ (f := fun (γ : ℂ → Cn n) (_ : IsHolCurveGerm p γ) => contactRatio ρ p γ) γ hγ

/-- Upper-bound characterization of `oneTypeWith ρ p`. -/
theorem oneTypeWith_le_iff {n : ℕ} {ρ : Cn n → ℝ} {p : Cn n} {c : ℝ≥0∞} :
    oneTypeWith ρ p ≤ c ↔ ∀ γ : ℂ → Cn n, IsHolCurveGerm p γ → contactRatio ρ p γ ≤ c :=
  iSup₂_le_iff

/-- Whenever `n ≥ 1` and `ρ p = 0`, `1 ≤ oneTypeWith ρ p`. -/
theorem one_le_oneTypeWith {n : ℕ} (hn : 1 ≤ n) {ρ : Cn n → ℝ} {p : Cn n} (hρ0 : ρ p = 0) :
    (1 : ℝ≥0∞) ≤ oneTypeWith ρ p := by
  let v : Cn n := EuclideanSpace.single ⟨0, by omega⟩ 1
  have hv : v ≠ 0 := by
    intro h
    have : ‖v‖ = 0 := by simp [h]
    simp [v] at this
  refine le_trans ?_ (le_oneTypeWith_of_isHolCurveGerm (isHolCurveGerm_affineLine p hv))
  rw [contactRatio_affineLine ρ p hv]
  have hvan : (1 : ℕ∞) ≤ realVanishingOrder (fun ζ : ℂ => ρ (p + ζ • v)) 0 := by
    rw [one_le_realVanishingOrder_iff]
    simpa using hρ0
  simpa using ENat.toENNReal_mono hvan

/-- Along any nonzero complex-tangent vector `v` (`∀ ζ : ℂ, fderiv ℝ ρ p (ζ • v) = 0`), a
differentiable function `ρ` with `ρ p = 0` satisfies `2 ≤ oneTypeWith ρ p`. -/
theorem two_le_oneTypeWith_of_complexTangent {n : ℕ} {ρ : Cn n → ℝ} {p v : Cn n}
    (hv : v ≠ 0) (hρ0 : ρ p = 0) (hdiff : DifferentiableAt ℝ ρ p)
    (htan : ∀ ζ : ℂ, fderiv ℝ ρ p (ζ • v) = 0) :
    (2 : ℝ≥0∞) ≤ oneTypeWith ρ p := by
  refine le_trans ?_ (le_oneTypeWith_of_isHolCurveGerm (isHolCurveGerm_affineLine p hv))
  rw [contactRatio_affineLine ρ p hv]
  have hvan : (2 : ℕ∞) ≤ realVanishingOrder (fun ζ : ℂ => ρ (p + ζ • v)) 0 := by
    rw [two_le_realVanishingOrder_iff]
    refine ⟨by simpa using hρ0, ?_⟩
    have hγ_fderiv : HasFDerivAt (fun ζ : ℂ => p + ζ • v)
        ((ContinuousLinearMap.id ℝ ℂ).smulRight v) 0 :=
      (hasFDerivAt_const_add_iff p).mpr
        (((ContinuousLinearMap.id ℝ ℂ).smulRight v).hasFDerivAt (x := (0 : ℂ)))
    have hρ_fderiv : HasFDerivAt ρ (fderiv ℝ ρ p) (p + (0 : ℂ) • v) := by
      simpa using hdiff.hasFDerivAt
    have hcomp := hρ_fderiv.comp (0 : ℂ) hγ_fderiv
    rw [show (fun ζ : ℂ => ρ (p + ζ • v)) = ρ ∘ (fun ζ : ℂ => p + ζ • v) from rfl, hcomp.fderiv]
    ext ζ
    simpa using htan ζ
  simpa using ENat.toENNReal_mono hvan

private lemma complex_smul_decomp {n : ℕ} (c : ℂ) (w : Cn n) :
    c • w = c.re • w + c.im • (Complex.I • w) := by
  refine PiLp.ext fun i => ?_
  simp only [PiLp.add_apply, PiLp.smul_apply, Complex.real_smul, smul_eq_mul]
  nth_rw 1 [← Complex.re_add_im c]
  ring

/-- Complexified `(1,0)` linear form `v ↦ D v - i D (i • v)` associated to a real linear
functional `D : Cn n →L[ℝ] ℝ`; its kernel is the complex tangent space `{v | ∀ ζ : ℂ, D (ζ • v) = 0}`. -/
private noncomputable def complexifyLinearForm {n : ℕ} (D : Cn n →L[ℝ] ℝ) : Cn n →ₗ[ℂ] ℂ where
  toFun v := (D v : ℂ) - Complex.I * (D (Complex.I • v) : ℂ)
  map_add' u v := by
    simp only [smul_add, map_add, Complex.ofReal_add]
    ring
  map_smul' c v := by
    have hv := complex_smul_decomp c v
    have hvI : c • (Complex.I • v) = c.re • (Complex.I • v) - c.im • v := by
      rw [complex_smul_decomp c (Complex.I • v), ← mul_smul, Complex.I_mul_I, neg_one_smul,
        smul_neg, sub_eq_add_neg]
    have hLHS1 : D (c • v) = c.re * D v + c.im * D (Complex.I • v) := by
      rw [hv, D.map_add, D.map_smul, D.map_smul, smul_eq_mul, smul_eq_mul]
    have hLHS2 : D (Complex.I • (c • v)) = c.re * D (Complex.I • v) - c.im * D v := by
      rw [smul_comm Complex.I c v, hvI, D.map_sub, D.map_smul, D.map_smul, smul_eq_mul, smul_eq_mul]
    rw [hLHS1, hLHS2]
    apply Complex.ext
    · simp
    · simp
      ring

private lemma mem_ker_complexifyLinearForm_iff {n : ℕ} (D : Cn n →L[ℝ] ℝ) (v : Cn n) :
    v ∈ LinearMap.ker (complexifyLinearForm D) ↔ ∀ ζ : ℂ, D (ζ • v) = 0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro hv ζ
    have hre : D v = 0 := by
      have := congr_arg Complex.re hv
      simpa [complexifyLinearForm] using this
    have him : D (Complex.I • v) = 0 := by
      have := congr_arg Complex.im hv
      simpa [complexifyLinearForm] using this
    rw [complex_smul_decomp ζ v, map_add, map_smul, map_smul, hre, him]
    simp
  · intro h
    have h1 := h 1
    have hI := h Complex.I
    simp only [one_smul] at h1
    simp [complexifyLinearForm, h1, hI]

private lemma le_finrank_ker_complexifyLinearForm {n : ℕ} (D : Cn n →L[ℝ] ℝ) :
    n - 1 ≤ Module.finrank ℂ (LinearMap.ker (complexifyLinearForm D)) := by
  have hrk := LinearMap.finrank_range_add_finrank_ker (complexifyLinearForm D)
  have hdom : Module.finrank ℂ (Cn n) = n := by simp [Cn]
  have hran : Module.finrank ℂ (LinearMap.range (complexifyLinearForm D)) ≤ 1 := by
    simpa using Submodule.finrank_le (LinearMap.range (complexifyLinearForm D))
  omega

/-- On `ℂⁿ` with `n ≥ 2`, any differentiable `ρ : Cn n → ℝ` with `ρ p = 0` satisfies
`2 ≤ oneTypeWith ρ p` (paper, §3 proof of Theorem 3.5, l. 633). -/
theorem two_le_oneTypeWith {n : ℕ} (hn : 2 ≤ n) {ρ : Cn n → ℝ} {p : Cn n}
    (hρ0 : ρ p = 0) (hdiff : DifferentiableAt ℝ ρ p) :
    (2 : ℝ≥0∞) ≤ oneTypeWith ρ p := by
  let V : Submodule ℂ (Cn n) := LinearMap.ker (complexifyLinearForm (fderiv ℝ ρ p))
  have hker_pos : 0 < Module.finrank ℂ V := by
    dsimp only [V]
    have := le_finrank_ker_complexifyLinearForm (fderiv ℝ ρ p)
    omega
  let w : V := stdOrthonormalBasis ℂ V ⟨0, hker_pos⟩
  have hw_norm : ‖w‖ = 1 := (stdOrthonormalBasis ℂ V).orthonormal.1 ⟨0, hker_pos⟩
  have hw_ne : (w : Cn n) ≠ 0 := by
    intro h0
    rw [show ‖w‖ = ‖(w : Cn n)‖ from rfl, h0, norm_zero] at hw_norm
    norm_num at hw_norm
  exact two_le_oneTypeWith_of_complexTangent hw_ne hρ0 hdiff
    ((mem_ker_complexifyLinearForm_iff (fderiv ℝ ρ p) (w : Cn n)).mp w.2)

/-- Any `C^∞` local defining function bounds `oneType Ω p` from above. -/
theorem oneType_le_oneTypeWith {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} {ρ : Cn n → ℝ}
    (hρ : IsLocalDefiningFunction ∞ Ω p ρ) :
    oneType Ω p ≤ oneTypeWith ρ p :=
  iInf₂_le ρ hρ

/-- Lower-bound characterization of `oneType Ω p`. -/
theorem le_oneType_iff {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} {c : ℝ≥0∞} :
    c ≤ oneType Ω p ↔ ∀ ρ : Cn n → ℝ, IsLocalDefiningFunction ∞ Ω p ρ → c ≤ oneTypeWith ρ p :=
  le_iInf₂_iff

/-- Given defining-function independence at `p`, `oneType Ω p` equals `oneTypeWith ρ₀ p` for any
single `C^∞` local defining function `ρ₀`. -/
theorem oneType_eq_oneTypeWith_of_indep {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} {ρ₀ : Cn n → ℝ}
    (hρ₀ : IsLocalDefiningFunction ∞ Ω p ρ₀)
    (hindep : ∀ ρ : Cn n → ℝ, IsLocalDefiningFunction ∞ Ω p ρ → oneTypeWith ρ p = oneTypeWith ρ₀ p) :
    oneType Ω p = oneTypeWith ρ₀ p := by
  apply le_antisymm (oneType_le_oneTypeWith hρ₀)
  rw [le_oneType_iff]
  intro ρ hρ
  rw [hindep ρ hρ]

/-- At every boundary point `p ∈ frontier Ω` in `ℂⁿ` (`n ≥ 1`), `1 ≤ oneType Ω p`. -/
theorem one_le_oneType {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)} {p : Cn n} (hp : p ∈ frontier Ω) :
    (1 : ℝ≥0∞) ≤ oneType Ω p := by
  rw [le_oneType_iff]
  intro ρ hρ
  exact one_le_oneTypeWith hn (hρ.eval_eq_zero hp)

/-- At every boundary point `p ∈ frontier Ω` in `ℂⁿ` (`n ≥ 2`), `2 ≤ oneType Ω p`
(paper, §3 proof of Theorem 3.5, l. 633). -/
theorem two_le_oneType {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Cn n)} {p : Cn n} (hp : p ∈ frontier Ω) :
    (2 : ℝ≥0∞) ≤ oneType Ω p := by
  rw [le_oneType_iff]
  intro ρ hρ
  exact two_le_oneTypeWith hn (hρ.eval_eq_zero hp)
    (isLocalDefiningFunction_differentiableAt (by simp) hρ)

/-- Pointwise bound by `maxType`: for every `p ∈ frontier Ω`, `oneType Ω p ≤ maxType Ω`. -/
theorem oneType_le_maxType {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} (hp : p ∈ frontier Ω) :
    oneType Ω p ≤ maxType Ω :=
  le_iSup₂ (f := fun p (_ : p ∈ frontier Ω) => oneType Ω p) p hp

/-- Upper-bound characterization of `maxType Ω`. -/
theorem maxType_le_iff {n : ℕ} {Ω : Set (Cn n)} {c : ℝ≥0∞} :
    maxType Ω ≤ c ↔ ∀ p ∈ frontier Ω, oneType Ω p ≤ c :=
  iSup₂_le_iff

/-- Uniform finiteness `maxType Ω < ⊤` implies pointwise `IsFiniteType Ω`. -/
theorem isFiniteType_of_maxType_lt_top {n : ℕ} {Ω : Set (Cn n)} (h : maxType Ω < ⊤) :
    IsFiniteType Ω :=
  fun _ hp => (oneType_le_maxType hp).trans_lt h

/-- Any uniform upper bound `c < ⊤` on `oneType Ω p` over `frontier Ω` implies `maxType Ω < ⊤`. -/
theorem maxType_lt_top_of_forall_oneType_le {n : ℕ} {Ω : Set (Cn n)} {c : ℝ≥0∞}
    (hc : c < ⊤) (h : ∀ p ∈ frontier Ω, oneType Ω p ≤ c) :
    maxType Ω < ⊤ :=
  (maxType_le_iff.mpr h).trans_lt hc

/-- Any uniform upper bound `c < ⊤` on `oneType Ω p` over `frontier Ω` implies `IsFiniteType Ω`. -/
theorem isFiniteType_of_forall_oneType_le {n : ℕ} {Ω : Set (Cn n)} {c : ℝ≥0∞}
    (hc : c < ⊤) (h : ∀ p ∈ frontier Ω, oneType Ω p ≤ c) :
    IsFiniteType Ω :=
  isFiniteType_of_maxType_lt_top (maxType_lt_top_of_forall_oneType_le hc h)

/-- On any bounded domain `Ω ⊂ ℂⁿ` (`n ≥ 1`), `1 ≤ maxType Ω`. -/
theorem one_le_maxType {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) :
    (1 : ℝ≥0∞) ≤ maxType Ω := by
  rcases frontier_nonempty_of_isBounded_isDomain hn hb hD with ⟨p, hp⟩
  exact (one_le_oneType hn hp).trans (oneType_le_maxType hp)

/-- On any bounded domain `Ω ⊂ ℂⁿ` (`n ≥ 2`), `2 ≤ maxType Ω` (paper, §17.3 l. 3039). -/
theorem two_le_maxType {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) :
    (2 : ℝ≥0∞) ≤ maxType Ω := by
  rcases frontier_nonempty_of_isBounded_isDomain (by omega) hb hD with ⟨p, hp⟩
  exact (two_le_oneType hn hp).trans (oneType_le_maxType hp)

/-- On a bounded domain `Ω ⊂ ℂⁿ` (`n ≥ 1`) with `maxType Ω < ⊤`, `0 < (maxType Ω).toReal`. -/
theorem maxType_toReal_pos {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hM : maxType Ω < ⊤) :
    0 < (maxType Ω).toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le (one_le_maxType hn hb hD)).ne' hM.ne

/-- On a bounded domain `Ω ⊂ ℂⁿ` (`n ≥ 2`) with `maxType Ω < ⊤`, `2 ≤ (maxType Ω).toReal`. -/
theorem two_le_maxType_toReal {n : ℕ} (hn : 2 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hM : maxType Ω < ⊤) :
    2 ≤ (maxType Ω).toReal := by
  have h2 := ENNReal.toReal_mono hM.ne (two_le_maxType hn hb hD)
  simpa using h2

/-- Equivalence between `ENNReal.ofReal s < 1 / maxType Ω` and `s < 1 / (maxType Ω).toReal`
when `0 < s` and `maxType Ω ≠ 0` (used in `thm_1_1` and `cor_17_8`). -/
theorem ofReal_lt_one_div_maxType_iff {n : ℕ} {Ω : Set (Cn n)} {s : ℝ} (hs : 0 < s)
    (hM0 : maxType Ω ≠ 0) :
    ENNReal.ofReal s < 1 / maxType Ω ↔ s < 1 / (maxType Ω).toReal := by
  have hinv_ne_top : (1 / maxType Ω : ℝ≥0∞) ≠ ⊤ := by
    rw [one_div, ENNReal.inv_ne_top]
    exact hM0
  rw [← ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hinv_ne_top,
    ENNReal.toReal_ofReal hs.le, one_div, ENNReal.toReal_inv, ← one_div]

/-! ## 5. `planeTypeWith`, `planeType`, `maxPlaneType`, and `maxLineType` -/

/-- Any complex linear isometry `E : Cn k →L[ℂ] Cn n` bounds `planeTypeWith k ρ p` from below. -/
theorem le_planeTypeWith_of_isometry {n k : ℕ} {ρ : Cn n → ℝ} {p : Cn n}
    {E : Cn k →L[ℂ] Cn n} (hE : Isometry E) :
    (planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) : ℝ≥0∞) ≤ planeTypeWith k ρ p :=
  le_iSup₂ (f := fun (E : Cn k →L[ℂ] Cn n) (_ : Isometry E) =>
    (planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) : ℝ≥0∞)) E hE

/-- Upper-bound characterization of `planeTypeWith k ρ p`. -/
theorem planeTypeWith_le_iff {n k : ℕ} {ρ : Cn n → ℝ} {p : Cn n} {c : ℝ≥0∞} :
    planeTypeWith k ρ p ≤ c ↔
      ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
        (planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) : ℝ≥0∞) ≤ c :=
  iSup₂_le_iff

/-- Any `C^∞` local defining function bounds `planeType Ω k p` from above. -/
theorem planeType_le_planeTypeWith {n k : ℕ} {Ω : Set (Cn n)} {p : Cn n} {ρ : Cn n → ℝ}
    (hρ : IsLocalDefiningFunction ∞ Ω p ρ) :
    planeType Ω k p ≤ planeTypeWith k ρ p :=
  iInf₂_le ρ hρ

/-- Lower-bound characterization of `planeType Ω k p`. -/
theorem le_planeType_iff {n k : ℕ} {Ω : Set (Cn n)} {p : Cn n} {c : ℝ≥0∞} :
    c ≤ planeType Ω k p ↔
      ∀ ρ : Cn n → ℝ, IsLocalDefiningFunction ∞ Ω p ρ → c ≤ planeTypeWith k ρ p :=
  le_iInf₂_iff

/-- Given defining-function independence of `planeTypeWith` at `p`, `planeType Ω k p` equals
`planeTypeWith k ρ₀ p` for any `C^∞` local defining function `ρ₀`. -/
theorem planeType_eq_planeTypeWith_of_indep {n k : ℕ} {Ω : Set (Cn n)} {p : Cn n} {ρ₀ : Cn n → ℝ}
    (hρ₀ : IsLocalDefiningFunction ∞ Ω p ρ₀)
    (hindep : ∀ ρ : Cn n → ℝ, IsLocalDefiningFunction ∞ Ω p ρ →
      planeTypeWith k ρ p = planeTypeWith k ρ₀ p) :
    planeType Ω k p = planeTypeWith k ρ₀ p := by
  apply le_antisymm (planeType_le_planeTypeWith hρ₀)
  rw [le_planeType_iff]
  intro ρ hρ
  rw [hindep ρ hρ]

/-- Pointwise bound by `maxPlaneType`: for `p ∈ frontier Ω`, `planeType Ω k p ≤ maxPlaneType Ω k`. -/
theorem planeType_le_maxPlaneType {n k : ℕ} {Ω : Set (Cn n)} {p : Cn n} (hp : p ∈ frontier Ω) :
    planeType Ω k p ≤ maxPlaneType Ω k :=
  le_iSup₂ (f := fun p (_ : p ∈ frontier Ω) => planeType Ω k p) p hp

/-- Upper-bound characterization of `maxPlaneType Ω k`. -/
theorem maxPlaneType_le_iff {n k : ℕ} {Ω : Set (Cn n)} {c : ℝ≥0∞} :
    maxPlaneType Ω k ≤ c ↔ ∀ p ∈ frontier Ω, planeType Ω k p ≤ c :=
  iSup₂_le_iff

/-- `maxLineType Ω` unfolds to `maxPlaneType Ω 1`. -/
@[simp]
theorem maxLineType_eq_maxPlaneType_one {n : ℕ} (Ω : Set (Cn n)) :
    maxLineType Ω = maxPlaneType Ω 1 :=
  rfl

/-- Degenerate case `k > n`: no `ℂ`-linear isometry `Cn k →L[ℂ] Cn n` exists, so
`planeTypeWith k ρ p = 0`. -/
theorem planeTypeWith_eq_zero_of_gt {n k : ℕ} (h : n < k) (ρ : Cn n → ℝ) (p : Cn n) :
    planeTypeWith k ρ p = 0 := by
  rw [ ← nonpos_iff_eq_zero, planeTypeWith_le_iff]
  intro E hE
  have hinj : Function.Injective E.toLinearMap := hE.injective
  have hle := LinearMap.finrank_le_finrank_of_injective hinj
  simp [Cn] at hle
  omega

/-- Degenerate case `k = 0`: when `ρ p = 0`, the zero isometry `Cn 0 →L[ℂ] Cn n` pulls `ρ` back
to `0`, so `planeTypeWith 0 ρ p = ⊤`. -/
theorem planeTypeWith_zero_of_eval_eq_zero {n : ℕ} {ρ : Cn n → ℝ} {p : Cn n} (hρ0 : ρ p = 0) :
    planeTypeWith 0 ρ p = ⊤ := by
  rw [eq_top_iff]
  let E : Cn 0 →L[ℂ] Cn n := 0
  have hE : Isometry E := by
    rw [isometry_iff_dist_eq]
    intro x y
    have hxy : x = y := Subsingleton.elim x y
    simp [hxy]
  refine le_trans ?_ (le_planeTypeWith_of_isometry (E := E) hE)
  have htop : planeVanishingOrder (fun ζ : Cn 0 => ρ (p + E ζ)) = ⊤ := by
    rw [planeVanishingOrder_eq_top_iff]
    intro m
    rcases m with _ | m
    · ext x
      simp [E, hρ0]
    · ext x
      have hx : x = 0 := Subsingleton.elim x 0
      subst hx
      simp
  rw [htop, ENat.toENNReal_top]

/-! ### Isometric coordinate embeddings and comparison with `oneType` -/

/-- Real linear isometric equivalence `ℂ ≃ₗᵢ[ℝ] Cn 1` sending `ζ ↦ ζ • e₀`. -/
private noncomputable def complexEquivCn1 : ℂ ≃ₗᵢ[ℝ] Cn 1 where
  toFun ζ := ζ • EuclideanSpace.single 0 (1 : ℂ)
  invFun z := z.ofLp 0
  map_add' x y := add_smul x y _
  map_smul' r x := by
    refine PiLp.ext fun i => ?_
    fin_cases i
    apply Complex.ext <;> simp
  left_inv ζ := by simp
  right_inv z := by
    ext i
    fin_cases i
    simp
  norm_map' ζ := by simp [norm_smul]

/-- Complex affine lines are holomorphic curve germs of order `1`, so
`planeTypeWith 1 ρ p ≤ oneTypeWith ρ p` for every `ρ` and `p`. -/
theorem planeTypeWith_one_le_oneTypeWith {n : ℕ} (ρ : Cn n → ℝ) (p : Cn n) :
    planeTypeWith 1 ρ p ≤ oneTypeWith ρ p := by
  rw [planeTypeWith_le_iff]
  intro E hE
  let e₀ : Cn 1 := EuclideanSpace.single 0 (1 : ℂ)
  have he₀ : ‖e₀‖ = 1 := by simp [e₀]
  let v : Cn n := E e₀
  have hv_norm : ‖v‖ = 1 := by
    have := hE.dist_eq e₀ 0
    simpa [v, dist_zero_right, map_zero, he₀] using this
  have hv : v ≠ 0 := by
    intro h0
    simp [h0] at hv_norm
  refine le_trans ?_ (le_oneTypeWith_of_isHolCurveGerm (isHolCurveGerm_affineLine p hv))
  rw [contactRatio_affineLine ρ p hv]
  have hcomp : (fun ζ : ℂ => ρ (p + ζ • v)) =
      (fun z : Cn 1 => ρ (p + E z)) ∘ complexEquivCn1 := by
    ext ζ
    simp [complexEquivCn1, v, e₀, map_smul]
  have hnorm : ∀ m : ℕ,
      ‖iteratedFDeriv ℝ m ((fun z : Cn 1 => ρ (p + E z)) ∘ complexEquivCn1) 0‖ =
        ‖iteratedFDeriv ℝ m (fun z : Cn 1 => ρ (p + E z)) 0‖ := fun m => by
    simpa using complexEquivCn1.norm_iteratedFDeriv_comp_right (fun z : Cn 1 => ρ (p + E z)) 0 m
  have hiff : ∀ m : ℕ,
      iteratedFDeriv ℝ m (fun z : Cn 1 => ρ (p + E z)) 0 ≠ 0 ↔
        iteratedFDeriv ℝ m ((fun z : Cn 1 => ρ (p + E z)) ∘ complexEquivCn1) 0 ≠ 0 := fun m => by
    refine ⟨fun hm => norm_ne_zero_iff.mp ?_, fun hm => norm_ne_zero_iff.mp ?_⟩
    · rw [hnorm m]
      exact norm_ne_zero_iff.mpr hm
    · rw [← hnorm m]
      exact norm_ne_zero_iff.mpr hm
  have hord : planeVanishingOrder (fun z : Cn 1 => ρ (p + E z)) =
      realVanishingOrder (fun ζ : ℂ => ρ (p + ζ • v)) 0 := by
    unfold planeVanishingOrder realVanishingOrder
    rw [hcomp]
    simp_rw [hiff]
  rw [hord]

/-- At every point `p`, `planeType Ω 1 p ≤ oneType Ω p`. -/
theorem planeType_one_le_oneType {n : ℕ} (Ω : Set (Cn n)) (p : Cn n) :
    planeType Ω 1 p ≤ oneType Ω p :=
  iInf₂_mono fun ρ _ => planeTypeWith_one_le_oneTypeWith ρ p

/-- Global line type is bounded above by maximal D'Angelo one-type:
`maxLineType Ω ≤ maxType Ω` (paper, §6 l. 2019–2020, §17 Cor. 17.8 l. 3005). -/
theorem maxLineType_le_maxType {n : ℕ} (Ω : Set (Cn n)) :
    maxLineType Ω ≤ maxType Ω :=
  iSup₂_mono fun p _ => planeType_one_le_oneType Ω p

/-! ### Dimension monotonicity (`k₁ ≤ k₂ ⇒ M_{k₂}(Ω) ≤ M_{k₁}(Ω)`) and lower bounds -/

private noncomputable def cnSuccLI (m : ℕ) : Cn m →ₗᵢ[ℂ] Cn (m + 1) where
  toFun x := (WithLp.equiv 2 (Fin (m + 1) → ℂ)).symm (Fin.snoc x.ofLp 0)
  map_add' x y := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc]
    · simp [Fin.snoc]
  map_smul' c x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [Fin.snoc]
    · simp [Fin.snoc]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [Fin.sum_univ_castSucc]

/-- Canonical complex linear isometric embedding `Cn k₁ →ₗᵢ[ℂ] Cn k₂` for `k₁ ≤ k₂`. -/
noncomputable def cnCastLE {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) : Cn k₁ →ₗᵢ[ℂ] Cn k₂ :=
  Nat.leRec LinearIsometry.id (fun m _ ih => (cnSuccLI m).comp ih) hk

/-- Iterated real Fréchet derivative at `0` of the pullback `ζ ↦ ρ (p + E ζ)` for `ρ` smooth at `p`. -/
theorem iteratedFDeriv_comp_affine_zero {n k : ℕ} {ρ : Cn n → ℝ} {p : Cn n}
    (hρ : ContDiffAt ℝ ∞ ρ p) (E : Cn k →L[ℂ] Cn n) (m : ℕ) :
    iteratedFDeriv ℝ m (fun ζ : Cn k => ρ (p + E ζ)) 0 =
      (iteratedFDeriv ℝ m ρ p).compContinuousLinearMap (fun _ => E.restrictScalars ℝ) := by
  have hcd_within : ContDiffWithinAt ℝ ∞ ρ Set.univ p := hρ.contDiffWithinAt
  rcases hcd_within.contDiffOn' (m := (m : WithTop ℕ∞)) (by simp) (by simp) with
    ⟨O, hO_open, hpO, hcdO'⟩
  have hcdO : ContDiffOn ℝ m ρ O := by simpa using hcdO'
  let g : Cn n → ℝ := fun x => ρ (p + x)
  let V : Set (Cn n) := (fun x => p + x) ⁻¹' O
  have hV_open : IsOpen V := hO_open.preimage (continuous_const.add continuous_id)
  have h0V : (0 : Cn n) ∈ V := by simpa [V] using hpO
  have hcdV : ContDiffOn ℝ m g V :=
    hcdO.comp (contDiff_const.add contDiff_id).contDiffOn (fun x hx => hx)
  let L : Cn k →L[ℝ] Cn n := E.restrictScalars ℝ
  have hLV_open : IsOpen (L ⁻¹' V) := hV_open.preimage L.continuous
  have h0LV : (0 : Cn k) ∈ L ⁻¹' V := by simpa [L] using h0V
  have hcomp_eq : (fun ζ : Cn k => ρ (p + E ζ)) = g ∘ L := rfl
  rw [hcomp_eq, ← iteratedFDerivWithin_of_isOpen m hLV_open h0LV,
    L.iteratedFDerivWithin_comp_right hcdV hV_open.uniqueDiffOn hLV_open.uniqueDiffOn
      (by simpa [L] using h0V) le_rfl]
  simp only [L, map_zero, iteratedFDerivWithin_of_isOpen m hV_open h0V]
  congr 1
  simpa [g] using iteratedFDeriv_comp_add_left m p (0 : Cn n) (f := ρ) (𝕜 := ℝ)

/-- Antitonicity of `planeTypeWith` in the plane dimension `k`: for `k₁ ≤ k₂` and `ρ` smooth at `p`,
`planeTypeWith k₂ ρ p ≤ planeTypeWith k₁ ρ p`. -/
theorem planeTypeWith_anti_of_contDiffAt {n k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) {ρ : Cn n → ℝ} {p : Cn n}
    (hρ : ContDiffAt ℝ ∞ ρ p) :
    planeTypeWith k₂ ρ p ≤ planeTypeWith k₁ ρ p := by
  rw [planeTypeWith_le_iff]
  intro E hE
  let F : Cn k₁ →L[ℂ] Cn k₂ := (cnCastLE hk).toContinuousLinearMap
  have hEF : Isometry (E.comp F) := hE.comp (cnCastLE hk).isometry
  refine le_trans ?_ (le_planeTypeWith_of_isometry hEF)
  refine ENat.toENNReal_mono ?_
  unfold planeVanishingOrder
  refine le_sInf ?_
  rintro _ ⟨m, hne, rfl⟩
  refine sInf_le ⟨m, ?_, rfl⟩
  intro hzero
  apply hne
  rw [iteratedFDeriv_comp_affine_zero hρ (E.comp F) m]
  rw [iteratedFDeriv_comp_affine_zero hρ E m] at hzero
  ext v
  have hv := congr_arg (fun M => M (fun i => F (v i))) hzero
  simpa [ContinuousMultilinearMap.compContinuousLinearMap_apply] using hv

/-- Antitonicity of `planeType` in the plane dimension `k`: `k₁ ≤ k₂ → planeType Ω k₂ p ≤ planeType Ω k₁ p`. -/
theorem planeType_anti {n : ℕ} (Ω : Set (Cn n)) (p : Cn n) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    planeType Ω k₂ p ≤ planeType Ω k₁ p :=
  iInf₂_mono fun _ hρ => planeTypeWith_anti_of_contDiffAt hk hρ.contDiffAt

/-- Antitonicity of `maxPlaneType` in `k`: `k₁ ≤ k₂ → maxPlaneType Ω k₂ ≤ maxPlaneType Ω k₁`. -/
theorem maxPlaneType_anti {n : ℕ} (Ω : Set (Cn n)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    maxPlaneType Ω k₂ ≤ maxPlaneType Ω k₁ :=
  iSup₂_mono fun p _ => planeType_anti Ω p hk

/-- For every `1 ≤ k`, `maxPlaneType Ω k ≤ maxLineType Ω`. -/
theorem maxPlaneType_le_maxLineType {n : ℕ} (Ω : Set (Cn n)) {k : ℕ} (hk : 1 ≤ k) :
    maxPlaneType Ω k ≤ maxLineType Ω :=
  maxPlaneType_anti Ω hk

/-- For every `1 ≤ k`, `maxPlaneType Ω k ≤ maxType Ω`. -/
theorem maxPlaneType_le_maxType {n : ℕ} (Ω : Set (Cn n)) {k : ℕ} (hk : 1 ≤ k) :
    maxPlaneType Ω k ≤ maxType Ω :=
  (maxPlaneType_le_maxLineType Ω hk).trans (maxLineType_le_maxType Ω)

/-- For `k ≤ n` and `ρ p = 0`, `1 ≤ planeTypeWith k ρ p`. -/
theorem one_le_planeTypeWith {n k : ℕ} (hkn : k ≤ n) {ρ : Cn n → ℝ} {p : Cn n} (hρ0 : ρ p = 0) :
    (1 : ℝ≥0∞) ≤ planeTypeWith k ρ p := by
  let E : Cn k →L[ℂ] Cn n := (cnCastLE hkn).toContinuousLinearMap
  have hE : Isometry E := (cnCastLE hkn).isometry
  refine le_trans ?_ (le_planeTypeWith_of_isometry (E := E) hE)
  have hvan : (1 : ℕ∞) ≤ planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) := by
    rw [one_le_planeVanishingOrder_iff]
    simp only [map_zero, add_zero]
    exact hρ0
  simpa using ENat.toENNReal_mono hvan

/-- At every `p ∈ frontier Ω` and `k ≤ n`, `1 ≤ planeType Ω k p`. -/
theorem one_le_planeType {n k : ℕ} (hkn : k ≤ n) {Ω : Set (Cn n)} {p : Cn n} (hp : p ∈ frontier Ω) :
    (1 : ℝ≥0∞) ≤ planeType Ω k p := by
  rw [le_planeType_iff]
  intro ρ hρ
  exact one_le_planeTypeWith hkn (hρ.eval_eq_zero hp)

/-- On any bounded domain `Ω ⊂ ℂⁿ` (`1 ≤ n`) and `k ≤ n`, `1 ≤ maxPlaneType Ω k`. -/
theorem one_le_maxPlaneType {n k : ℕ} (hn : 1 ≤ n) (hkn : k ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) :
    (1 : ℝ≥0∞) ≤ maxPlaneType Ω k := by
  rcases frontier_nonempty_of_isBounded_isDomain hn hb hD with ⟨p, hp⟩
  exact (one_le_planeType hkn hp).trans (planeType_le_maxPlaneType hp)

/-- For `k < n`, a differentiable `ρ` with `ρ p = 0` admits a complex `k`-plane in its complex
tangent space, hence `2 ≤ planeTypeWith k ρ p` (paper, §4 proof of Theorem 4.1, l. 945). -/
theorem two_le_planeTypeWith {n k : ℕ} (hkn : k < n) {ρ : Cn n → ℝ} {p : Cn n}
    (hρ0 : ρ p = 0) (hdiff : DifferentiableAt ℝ ρ p) :
    (2 : ℝ≥0∞) ≤ planeTypeWith k ρ p := by
  let V : Submodule ℂ (Cn n) := LinearMap.ker (complexifyLinearForm (fderiv ℝ ρ p))
  have hkV : k ≤ Module.finrank ℂ V := by
    dsimp only [V]
    have := le_finrank_ker_complexifyLinearForm (fderiv ℝ ρ p)
    omega
  let embLI : Cn k →ₗᵢ[ℂ] Cn n :=
    V.subtypeₗᵢ.comp ((stdOrthonormalBasis ℂ V).repr.symm.toLinearIsometry.comp (cnCastLE hkV))
  let E : Cn k →L[ℂ] Cn n := embLI.toContinuousLinearMap
  have hE : Isometry E := embLI.isometry
  refine le_trans ?_ (le_planeTypeWith_of_isometry (E := E) hE)
  have hvan : (2 : ℕ∞) ≤ planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) := by
    rw [two_le_planeVanishingOrder_iff]
    refine ⟨by simp only [map_zero, add_zero]; exact hρ0, ?_⟩
    have hE_fderiv : HasFDerivAt (fun ζ : Cn k => p + E ζ) (E.restrictScalars ℝ) 0 :=
      (hasFDerivAt_const_add_iff p).mpr ((E.restrictScalars ℝ).hasFDerivAt (x := (0 : Cn k)))
    have hρ_fderiv : HasFDerivAt ρ (fderiv ℝ ρ p) (p + E 0) := by
      simpa only [map_zero, add_zero] using hdiff.hasFDerivAt
    have hcomp := hρ_fderiv.comp (0 : Cn k) hE_fderiv
    rw [show (fun ζ : Cn k => ρ (p + E ζ)) = ρ ∘ (fun ζ : Cn k => p + E ζ) from rfl, hcomp.fderiv]
    ext ζ
    have hmem : E ζ ∈ V := ((stdOrthonormalBasis ℂ V).repr.symm (cnCastLE hkV ζ)).2
    have htan := (mem_ker_complexifyLinearForm_iff (fderiv ℝ ρ p) (E ζ)).mp hmem 1
    simpa using htan
  simpa using ENat.toENNReal_mono hvan

/-- At every `p ∈ frontier Ω` and `k < n`, `2 ≤ planeType Ω k p`
(paper, §4 proof of Theorem 4.1, l. 945). -/
theorem two_le_planeType {n k : ℕ} (hkn : k < n) {Ω : Set (Cn n)} {p : Cn n}
    (hp : p ∈ frontier Ω) :
    (2 : ℝ≥0∞) ≤ planeType Ω k p := by
  rw [le_planeType_iff]
  intro ρ hρ
  exact two_le_planeTypeWith hkn (hρ.eval_eq_zero hp)
    (isLocalDefiningFunction_differentiableAt (by simp) hρ)

/-- On any bounded domain `Ω ⊂ ℂⁿ` and `k < n` (`1 ≤ n`), `2 ≤ maxPlaneType Ω k`. -/
theorem two_le_maxPlaneType {n k : ℕ} (hn : 1 ≤ n) (hkn : k < n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) :
    (2 : ℝ≥0∞) ≤ maxPlaneType Ω k := by
  rcases frontier_nonempty_of_isBounded_isDomain hn hb hD with ⟨p, hp⟩
  exact (two_le_planeType hkn hp).trans (planeType_le_maxPlaneType hp)

/-- Top-degree value (`k = n`): at any point `p` where `ρ p = 0`, `DifferentiableAt ℝ ρ p`,
and `fderiv ℝ ρ p ≠ 0`, `planeTypeWith n ρ p = 1` (paper, §4 proof of Theorem 4.1, l. 945). -/
theorem planeTypeWith_self_eq_one {n : ℕ} {ρ : Cn n → ℝ} {p : Cn n}
    (hρ0 : ρ p = 0) (hdiff : DifferentiableAt ℝ ρ p) (hne : fderiv ℝ ρ p ≠ 0) :
    planeTypeWith n ρ p = 1 := by
  apply le_antisymm _ (one_le_planeTypeWith le_rfl hρ0)
  rw [planeTypeWith_le_iff]
  intro E hE
  have hsurj : Function.Surjective E.toLinearMap :=
    LinearMap.injective_iff_surjective.mp hE.injective
  have hcomp_ne : iteratedFDeriv ℝ 1 (fun ζ : Cn n => ρ (p + E ζ)) 0 ≠ 0 := by
    have hE_fderiv : HasFDerivAt (fun ζ : Cn n => p + E ζ) (E.restrictScalars ℝ) 0 :=
      (hasFDerivAt_const_add_iff p).mpr ((E.restrictScalars ℝ).hasFDerivAt (x := (0 : Cn n)))
    have hρ_fderiv : HasFDerivAt ρ (fderiv ℝ ρ p) (p + E 0) := by
      simpa only [map_zero, add_zero] using hdiff.hasFDerivAt
    have hcomp := hρ_fderiv.comp (0 : Cn n) hE_fderiv
    intro h0
    apply hne
    ext w
    rcases hsurj w with ⟨ζ, rfl⟩
    have hv := congr_arg (fun M => M (fun _ => ζ)) h0
    simp only [iteratedFDeriv_one_apply, zero_apply] at hv
    rw [show (fun ζ : Cn n => ρ (p + E ζ)) = ρ ∘ (fun ζ : Cn n => p + E ζ) from rfl,
      hcomp.fderiv] at hv
    simpa using hv
  simpa using ENat.toENNReal_mono (planeVanishingOrder_le_natCast hcomp_ne)

/-- Top-degree value (`k = n`) at any smooth boundary point `p ∈ frontier Ω`: `planeType Ω n p = 1`. -/
theorem planeType_self_eq_one {n : ℕ} {Ω : Set (Cn n)} {p : Cn n} (hp : p ∈ frontier Ω)
    (hex : ∃ ρ : Cn n → ℝ, IsLocalDefiningFunction ∞ Ω p ρ) :
    planeType Ω n p = 1 := by
  rcases hex with ⟨ρ₀, hρ₀⟩
  have ⟨_, _, _, _, hne⟩ := hρ₀
  apply le_antisymm _ (one_le_planeType le_rfl hp)
  refine (planeType_le_planeTypeWith (k := n) hρ₀).trans ?_
  rw [planeTypeWith_self_eq_one (hρ₀.eval_eq_zero hp)
    (isLocalDefiningFunction_differentiableAt (by simp) hρ₀) hne]

/-- On every bounded smooth domain `Ω ⊂ ℂⁿ` (`n ≥ 1`), `maxPlaneType Ω n = 1`
(regardless of whether `Ω` has finite D'Angelo type). -/
theorem maxPlaneType_self_eq_one {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hsm : HasSmoothBoundary Ω) :
    maxPlaneType Ω n = 1 := by
  apply le_antisymm _ (one_le_maxPlaneType hn le_rfl hb hD)
  rw [maxPlaneType_le_iff]
  intro p hp
  exact (planeType_self_eq_one hp (hsm p hp)).le

/-! ### Integer attainment of `maxPlaneType` and Stiefel compactness -/

private lemma mem_nat_or_top_planeTypeWith {n k : ℕ} (hk : k ≤ n) (ρ : Cn n → ℝ) (p : Cn n) :
    planeTypeWith k ρ p ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) ∨ planeTypeWith k ρ p = ⊤ := by
  by_cases htop : planeTypeWith k ρ p = ⊤
  · exact Or.inr htop
  · left
    have hlt : planeTypeWith k ρ p < ⊤ := lt_top_iff_ne_top.mpr htop
    rcases exists_nat_ge (planeTypeWith k ρ p).toReal with ⟨B, hB⟩
    have hB_ge : planeTypeWith k ρ p ≤ (B : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal htop, ← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal hB
    let S : Set ℕ := {m : ℕ | ∃ E : Cn k →L[ℂ] Cn n, Isometry E ∧
      planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) = m}
    have hS_ne : S.Nonempty := by
      let E₀ : Cn k →L[ℂ] Cn n := (cnCastLE hk).toContinuousLinearMap
      have hE₀ : Isometry E₀ := (cnCastLE hk).isometry
      have hle := (le_planeTypeWith_of_isometry (ρ := ρ) (p := p) (E := E₀) hE₀).trans_lt hlt
      have hne_top : planeVanishingOrder (fun ζ : Cn k => ρ (p + E₀ ζ)) ≠ ⊤ := by
        intro ht
        simp [ht] at hle
      rcases ENat.ne_top_iff_exists.mp hne_top with ⟨m, hm⟩
      exact ⟨m, E₀, hE₀, hm.symm⟩
    have hS_bdd : BddAbove S := by
      refine ⟨B, ?_⟩
      rintro m ⟨E, hE, hm⟩
      have hle := (le_planeTypeWith_of_isometry (ρ := ρ) (p := p) (E := E) hE).trans hB_ge
      rw [hm] at hle
      simpa using hle
    refine ⟨sSup S, le_antisymm ?_ ?_⟩
    · rcases Nat.sSup_mem hS_ne hS_bdd with ⟨E, hE, hm⟩
      have hle := le_planeTypeWith_of_isometry (ρ := ρ) (p := p) (E := E) hE
      simpa [hm] using hle
    · rw [planeTypeWith_le_iff]
      intro E hE
      have hle := (le_planeTypeWith_of_isometry (ρ := ρ) (p := p) (E := E) hE).trans_lt hlt
      have hne_top : planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) ≠ ⊤ := by
        intro ht
        simp [ht] at hle
      rcases ENat.ne_top_iff_exists.mp hne_top with ⟨m, hm⟩
      rw [← hm]
      simpa using le_csSup hS_bdd ⟨E, hE, hm.symm⟩

private lemma mem_nat_or_top_planeType {n k : ℕ} (hk : k ≤ n) (Ω : Set (Cn n)) (p : Cn n) :
    planeType Ω k p ∈ Set.range (Nat.cast : ℕ → ℝ≥0∞) ∨ planeType Ω k p = ⊤ := by
  by_cases htop : planeType Ω k p = ⊤
  · exact Or.inr htop
  · left
    let S : Set ℕ := {m : ℕ | ∃ ρ : Cn n → ℝ, IsLocalDefiningFunction ∞ Ω p ρ ∧
      planeTypeWith k ρ p = m}
    have hS_ne : S.Nonempty := by
      by_contra hempty
      rw [Set.not_nonempty_iff_eq_empty] at hempty
      refine htop (eq_top_iff.mpr (le_iInf₂ fun ρ hρ => ?_))
      rcases mem_nat_or_top_planeTypeWith hk ρ p with ⟨m, hm⟩ | ht
      · exfalso
        have hmem : m ∈ S := ⟨ρ, hρ, hm.symm⟩
        rw [hempty] at hmem
        exact hmem
      · rw [ht]
    refine ⟨sInf S, le_antisymm ?_ ?_⟩
    · rw [le_planeType_iff]
      intro ρ hρ
      rcases mem_nat_or_top_planeTypeWith hk ρ p with ⟨m, hm⟩ | ht
      · rw [← hm]
        exact Nat.cast_le.mpr (Nat.sInf_le ⟨ρ, hρ, hm.symm⟩)
      · rw [ht]
        exact le_top
    · rcases Nat.sInf_mem hS_ne with ⟨ρ, hρ, hm⟩
      rw [← hm]
      exact planeType_le_planeTypeWith (k := k) hρ

/-- On a bounded domain `Ω ⊂ ℂⁿ` (`1 ≤ k ≤ n`) with `maxPlaneType Ω k < ⊤`, `maxPlaneType Ω k`
is a positive integer `M ≥ 1` (used directly in `lem_4_3`). -/
theorem exists_nat_eq_maxPlaneType {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hM : maxPlaneType Ω k < ⊤) :
    ∃ M : ℕ, 1 ≤ M ∧ (M : ℝ≥0∞) = maxPlaneType Ω k := by
  have hn : 1 ≤ n := hk1.trans hkn
  rcases exists_nat_ge (maxPlaneType Ω k).toReal with ⟨B, hB⟩
  have hB_ge : maxPlaneType Ω k ≤ (B : ℝ≥0∞) := by
    rw [← ENNReal.ofReal_toReal hM.ne, ← ENNReal.ofReal_natCast]
    exact ENNReal.ofReal_le_ofReal hB
  let S : Set ℕ := {m : ℕ | ∃ p ∈ frontier Ω, planeType Ω k p = m}
  have hS_ne : S.Nonempty := by
    rcases frontier_nonempty_of_isBounded_isDomain hn hb hD with ⟨p, hp⟩
    have hle := (planeType_le_maxPlaneType (k := k) hp).trans_lt hM
    rcases mem_nat_or_top_planeType hkn Ω p with ⟨m, hm⟩ | ht
    · exact ⟨m, p, hp, hm.symm⟩
    · simp [ht] at hle
  have hS_bdd : BddAbove S := by
    refine ⟨B, ?_⟩
    rintro m ⟨p, hp, hm⟩
    have hle := (planeType_le_maxPlaneType (k := k) hp).trans hB_ge
    rw [hm] at hle
    exact Nat.cast_le.mp hle
  have hMeq : ((sSup S : ℕ) : ℝ≥0∞) = maxPlaneType Ω k := by
    apply le_antisymm
    · rcases Nat.sSup_mem hS_ne hS_bdd with ⟨p, hp, hm⟩
      simpa [hm] using planeType_le_maxPlaneType (k := k) hp
    · rw [maxPlaneType_le_iff]
      intro p hp
      have hle := (planeType_le_maxPlaneType (k := k) hp).trans_lt hM
      rcases mem_nat_or_top_planeType hkn Ω p with ⟨m, hm⟩ | ht
      · rw [← hm]
        exact Nat.cast_le.mpr (le_csSup hS_bdd ⟨p, hp, hm.symm⟩)
      · simp [ht] at hle
  refine ⟨sSup S, ?_, hMeq⟩
  have h1 : (1 : ℝ≥0∞) ≤ ((sSup S : ℕ) : ℝ≥0∞) := by
    rw [hMeq]
    exact one_le_maxPlaneType hn hkn hb hD
  exact_mod_cast h1

/-- The complex Stiefel manifold `{E : Cn k →L[ℂ] Cn n | Isometry E}` is compact. -/
theorem isCompact_isometry_clm (k n : ℕ) :
    IsCompact {E : Cn k →L[ℂ] Cn n | Isometry E} := by
  have : ProperSpace (Cn k →L[ℂ] Cn n) := FiniteDimensional.proper ℂ (Cn k →L[ℂ] Cn n)
  have heq : {E : Cn k →L[ℂ] Cn n | Isometry E} =
      ⋂ (x : Cn k) (y : Cn k), {E : Cn k →L[ℂ] Cn n | dist (E x) (E y) = dist x y} := by
    ext E
    simp [isometry_iff_dist_eq]
  have hclosed : IsClosed {E : Cn k →L[ℂ] Cn n | Isometry E} := by
    rw [heq]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_eq ?_ continuous_const
    exact ((ContinuousLinearMap.apply ℂ (Cn n) x).continuous.dist
      (ContinuousLinearMap.apply ℂ (Cn n) y).continuous)
  refine (isCompact_closedBall (0 : Cn k →L[ℂ] Cn n) 1).of_isClosed_subset hclosed fun E hE => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  refine ContinuousLinearMap.opNorm_le_bound E zero_le_one fun x => ?_
  have hd := hE.dist_eq x 0
  simpa [dist_zero_right, map_zero, one_mul] using hd.le

private noncomputable def frameMap {n k : ℕ} (u : Fin k → Cn n) : Cn k →L[ℂ] Cn n :=
  ∑ j : Fin k, (EuclideanSpace.proj (𝕜 := ℂ) j).smulRight (u j)

private lemma continuous_frameMap_apply {n k : ℕ} (ζ : Cn k) :
    Continuous (fun u : Fin k → Cn n => frameMap u ζ) := by
  have heq : (fun u : Fin k → Cn n => frameMap u ζ) = fun u => ∑ j : Fin k, ζ j • u j := by
    ext u
    simp [frameMap]
  rw [heq]
  exact continuous_finsetSum Finset.univ fun j _ => (continuous_apply j).const_smul (ζ j)

private lemma frameMap_basis {n k : ℕ} (E : Cn k →L[ℂ] Cn n) :
    frameMap (fun j : Fin k => E (EuclideanSpace.single j 1)) = E := by
  refine ContinuousLinearMap.ext fun ζ => ?_
  have hζ : ζ = ∑ j : Fin k, ζ j • EuclideanSpace.single j (1 : ℂ) := by
    simpa [EuclideanSpace.basisFun_apply] using
      ((EuclideanSpace.basisFun (Fin k) ℂ).sum_repr ζ).symm
  have hE : E ζ = ∑ j : Fin k, ζ j • E (EuclideanSpace.single j (1 : ℂ)) := by
    conv_lhs => rw [hζ]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => E.map_smul _ _
  have hfm : frameMap (fun j : Fin k => E (EuclideanSpace.single j 1)) ζ =
      ∑ j : Fin k, ζ j • E (EuclideanSpace.single j (1 : ℂ)) := by
    simp [frameMap]
  exact hfm.trans hE.symm

private lemma isCompact_isometricFrames (k n : ℕ) :
    IsCompact {u : Fin k → Cn n | Isometry (frameMap u)} := by
  have : ProperSpace (Cn n) := FiniteDimensional.proper ℂ (Cn n)
  have hK0 : IsCompact (Set.pi Set.univ fun _ : Fin k => Metric.closedBall (0 : Cn n) 1) :=
    isCompact_univ_pi fun _ => isCompact_closedBall (0 : Cn n) 1
  have heq : {u : Fin k → Cn n | Isometry (frameMap u)} =
      ⋂ (x : Cn k) (y : Cn k), {u : Fin k → Cn n | dist (frameMap u x) (frameMap u y) = dist x y} := by
    ext u
    simp [isometry_iff_dist_eq]
  have hclosed : IsClosed {u : Fin k → Cn n | Isometry (frameMap u)} := by
    rw [heq]
    refine isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq ((continuous_frameMap_apply x).dist (continuous_frameMap_apply y)) continuous_const
  refine hK0.of_isClosed_subset hclosed fun u hu j _ => ?_
  have huj : frameMap u (EuclideanSpace.single j (1 : ℂ)) = u j := by
    simp [frameMap, PiLp.single_apply]
  have hd := hu.dist_eq (EuclideanSpace.single j (1 : ℂ)) 0
  rw [huj, map_zero, dist_zero_right, dist_zero_right] at hd
  rw [Metric.mem_closedBall, dist_zero_right, hd]
  simp

private lemma exists_plane_deriv_ne_zero_of_ne_top {n k : ℕ} {U : Set (Cn n)} {ρ : Cn n → ℝ}
    {p : Cn n} (hU : IsOpen U) (hpU : p ∈ U) (hρ : ContDiffOn ℝ ∞ ρ U) (E : Cn k →L[ℂ] Cn n)
    (hne_top : planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) ≠ ⊤) :
    ∃ m : ℕ, ∃ v : Fin m → Cn k, iteratedFDeriv ℝ m ρ p (fun i => E (v i)) ≠ 0 := by
  have hnot_all : ¬ ∀ m : ℕ, iteratedFDeriv ℝ m (fun ζ : Cn k => ρ (p + E ζ)) 0 = 0 :=
    mt planeVanishingOrder_eq_top_iff.mpr hne_top
  push Not at hnot_all
  rcases hnot_all with ⟨m, hm_ne⟩
  have hcdAt : ContDiffAt ℝ ∞ ρ p := hρ.contDiffAt (hU.mem_nhds hpU)
  rw [iteratedFDeriv_comp_affine_zero hcdAt E m] at hm_ne
  refine ⟨m, ?_⟩
  by_contra hall
  push Not at hall
  apply hm_ne
  ext v
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply]
  exact hall v

private lemma planeVanishingOrder_le_of_exists_eval_ne_zero {n k : ℕ} {U : Set (Cn n)}
    {ρ : Cn n → ℝ} {p : Cn n} (hU : IsOpen U) (hpU : p ∈ U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (E : Cn k →L[ℂ] Cn n) {m : ℕ}
    (hex : ∃ v : Fin m → Cn k, iteratedFDeriv ℝ m ρ p (fun i => E (v i)) ≠ 0) :
    planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) ≤ m := by
  rcases hex with ⟨v, hv_ne⟩
  have hcdAt : ContDiffAt ℝ ∞ ρ p := hρ.contDiffAt (hU.mem_nhds hpU)
  refine planeVanishingOrder_le_natCast ?_
  rw [iteratedFDeriv_comp_affine_zero hcdAt E m]
  intro h0
  apply hv_ne
  have hv0 : ((iteratedFDeriv ℝ m ρ p).compContinuousLinearMap (fun _ => E.restrictScalars ℝ)) v = 0 := by
    rw [h0]
    rfl
  rwa [ContinuousMultilinearMap.compContinuousLinearMap_apply] at hv0

private lemma exists_nhds_bound_planeVanishingOrder {n k : ℕ} {U : Set (Cn n)} {ρ : Cn n → ℝ}
    {p₀ : Cn n} (hU : IsOpen U) (hp₀U : p₀ ∈ U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hfin₀ : ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
      planeVanishingOrder (fun ζ : Cn k => ρ (p₀ + E ζ)) < ⊤) :
    ∃ N₀ : ℕ, ∃ W ∈ 𝓝 p₀, ∀ p ∈ W, ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
      planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) ≤ N₀ := by
  let S : Set (Fin k → Cn n) := {u : Fin k → Cn n | Isometry (frameMap u)}
  have hS : IsCompact S := isCompact_isometricFrames k n
  have hex_u : ∀ u ∈ S, ∃ m : ℕ, ∃ v : Fin m → Cn k,
      iteratedFDeriv ℝ m ρ p₀ (fun i => frameMap u (v i)) ≠ 0 := fun u hu =>
    exists_plane_deriv_ne_zero_of_ne_top hU hp₀U hρ (frameMap u) (hfin₀ (frameMap u) hu).ne
  choose! mOf vOf hmOf using hex_u
  let rOf : (Fin k → Cn n) → ℝ := fun u =>
    ‖iteratedFDeriv ℝ (mOf u) ρ p₀ (fun i => frameMap u (vOf u i))‖ / 2
  let V : (Fin k → Cn n) → Set (Fin k → Cn n) := fun u₀ =>
    {u | rOf u₀ < ‖iteratedFDeriv ℝ (mOf u₀) ρ p₀ (fun i => frameMap u (vOf u₀ i))‖}
  have hV_nhds : ∀ u₀ ∈ S, V u₀ ∈ 𝓝 u₀ := by
    intro u₀ hu₀
    have hcont : Continuous (fun u : Fin k → Cn n =>
        ‖iteratedFDeriv ℝ (mOf u₀) ρ p₀ (fun i => frameMap u (vOf u₀ i))‖) :=
      ((iteratedFDeriv ℝ (mOf u₀) ρ p₀).cont.comp
        (continuous_pi fun i => continuous_frameMap_apply (vOf u₀ i))).norm
    have hpos : 0 < ‖iteratedFDeriv ℝ (mOf u₀) ρ p₀ (fun i => frameMap u₀ (vOf u₀ i))‖ :=
      norm_pos_iff.mpr (hmOf u₀ hu₀)
    have hmem : rOf u₀ < ‖iteratedFDeriv ℝ (mOf u₀) ρ p₀ (fun i => frameMap u₀ (vOf u₀ i))‖ := by
      change ‖iteratedFDeriv ℝ (mOf u₀) ρ p₀ (fun i => frameMap u₀ (vOf u₀ i))‖ / 2 < _
      linarith
    exact hcont.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hmem)
  obtain ⟨t, htS, ht_cov⟩ := hS.elim_nhds_subcover V hV_nhds
  have hcdAt : ContDiffAt ℝ ∞ ρ p₀ := hρ.contDiffAt (hU.mem_nhds hp₀U)
  let W₁ : (Fin k → Cn n) → Set (Cn n) := fun u₀ =>
    {p : Cn n | ‖iteratedFDeriv ℝ (mOf u₀) ρ p - iteratedFDeriv ℝ (mOf u₀) ρ p₀‖ *
      (∏ i : Fin (mOf u₀), ‖vOf u₀ i‖) < rOf u₀}
  have hW₁_nhds : ∀ u₀ ∈ t, W₁ u₀ ∈ 𝓝 p₀ := by
    intro u₀ hu₀t
    have hr_pos : 0 < rOf u₀ :=
      half_pos (norm_pos_iff.mpr (hmOf u₀ (htS u₀ hu₀t)))
    have hcont_p : ContinuousAt (fun p : Cn n =>
        ‖iteratedFDeriv ℝ (mOf u₀) ρ p - iteratedFDeriv ℝ (mOf u₀) ρ p₀‖ *
          (∏ i : Fin (mOf u₀), ‖vOf u₀ i‖)) p₀ :=
      (((hcdAt.continuousAt_iteratedFDeriv (by simp)).sub continuousAt_const).norm).mul
        continuousAt_const
    have hval0 : ‖iteratedFDeriv ℝ (mOf u₀) ρ p₀ - iteratedFDeriv ℝ (mOf u₀) ρ p₀‖ *
        (∏ i : Fin (mOf u₀), ‖vOf u₀ i‖) < rOf u₀ := by
      simpa using hr_pos
    exact hcont_p.preimage_mem_nhds (isOpen_Iio.mem_nhds hval0)
  let W : Set (Cn n) := U ∩ ⋂ u₀ ∈ t, W₁ u₀
  have hW_nhds : W ∈ 𝓝 p₀ :=
    Filter.inter_mem (hU.mem_nhds hp₀U) ((Filter.biInter_finset_mem t).mpr hW₁_nhds)
  refine ⟨t.sup mOf, W, hW_nhds, fun p hpW E hES => ?_⟩
  let u : Fin k → Cn n := fun j => E (EuclideanSpace.single j 1)
  have huE : frameMap u = E := frameMap_basis E
  have huS : u ∈ S := by
    change Isometry (frameMap u)
    rwa [huE]
  rcases Set.mem_iUnion₂.mp (ht_cov huS) with ⟨u₀, hu₀t, huV⟩
  have hpU : p ∈ U := hpW.1
  have hpW₁ : p ∈ W₁ u₀ := Set.mem_iInter₂.mp hpW.2 u₀ hu₀t
  change ‖iteratedFDeriv ℝ (mOf u₀) ρ p - iteratedFDeriv ℝ (mOf u₀) ρ p₀‖ *
    (∏ i : Fin (mOf u₀), ‖vOf u₀ i‖) < rOf u₀ at hpW₁
  have hr_lt : rOf u₀ < ‖iteratedFDeriv ℝ (mOf u₀) ρ p₀ (fun i => E (vOf u₀ i))‖ := by
    change rOf u₀ < ‖iteratedFDeriv ℝ (mOf u₀) ρ p₀ (fun i => frameMap u (vOf u₀ i))‖ at huV
    rwa [huE] at huV
  have hdiff_lt : ‖(iteratedFDeriv ℝ (mOf u₀) ρ p - iteratedFDeriv ℝ (mOf u₀) ρ p₀)
      (fun i => E (vOf u₀ i))‖ < rOf u₀ := by
    have hle := (iteratedFDeriv ℝ (mOf u₀) ρ p - iteratedFDeriv ℝ (mOf u₀) ρ p₀).le_opNorm
      (fun i => E (vOf u₀ i))
    have hprod : (∏ i : Fin (mOf u₀), ‖E (vOf u₀ i)‖) = ∏ i : Fin (mOf u₀), ‖vOf u₀ i‖ := by
      refine Finset.prod_congr rfl fun i _ => ?_
      simpa [dist_zero_right, map_zero] using hES.dist_eq (vOf u₀ i) 0
    rw [hprod] at hle
    exact hle.trans_lt hpW₁
  have hne : iteratedFDeriv ℝ (mOf u₀) ρ p (fun i => E (vOf u₀ i)) ≠ 0 := by
    intro h0
    have heq : (iteratedFDeriv ℝ (mOf u₀) ρ p - iteratedFDeriv ℝ (mOf u₀) ρ p₀)
        (fun i => E (vOf u₀ i)) = -iteratedFDeriv ℝ (mOf u₀) ρ p₀ (fun i => E (vOf u₀ i)) := by
      simp [h0]
    rw [heq, norm_neg] at hdiff_lt
    linarith
  have hle_m : planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) ≤ mOf u₀ :=
    planeVanishingOrder_le_of_exists_eval_ne_zero hU hpU hρ E ⟨vOf u₀, hne⟩
  exact hle_m.trans (ENat.natCast_le_natCast.mpr (Finset.le_sup (f := mOf) hu₀t))

private lemma exists_nat_bound_planeVanishingOrder_of_isCompact {n k : ℕ} {K U : Set (Cn n)}
    {ρ : Cn n → ℝ} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hfin : ∀ p ∈ K, ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
      planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) < ⊤) :
    ∃ N : ℕ, ∀ p ∈ K, ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
      planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) ≤ N := by
  have hloc : ∀ p₀ ∈ K, ∃ N₀ : ℕ, ∃ W ∈ 𝓝 p₀, ∀ p ∈ W, ∀ E : Cn k →L[ℂ] Cn n,
      Isometry E → planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) ≤ N₀ :=
    fun p₀ hp₀K => exists_nhds_bound_planeVanishingOrder hU (hKU hp₀K) hρ (hfin p₀ hp₀K)
  choose! NOf WOf hWOf_nhds hWOf_le using hloc
  obtain ⟨t, htK, ht_cov⟩ := hK.elim_nhds_subcover WOf hWOf_nhds
  refine ⟨t.sup NOf, fun p hpK E hES => ?_⟩
  rcases Set.mem_iUnion₂.mp (ht_cov hpK) with ⟨p₀, hp₀t, hpW⟩
  exact (hWOf_le p₀ (htK p₀ hp₀t) p hpW E hES).trans
    (ENat.natCast_le_natCast.mpr (Finset.le_sup (f := NOf) hp₀t))

/-- Paper §4 (l. 697) and §5 (proof of Proposition 5.10, l. 1269): if `K ⊆ U` is compact, `U` is
open, `ρ` is `C^∞` on `U`, and every affine `k`-plane `(p, E)` over `p ∈ K` has finite contact
order with `ρ`, then `⨆ p ∈ K, planeTypeWith k ρ p < ⊤`. -/
theorem iSup_planeTypeWith_lt_top_of_isCompact {n k : ℕ} {K U : Set (Cn n)} {ρ : Cn n → ℝ}
    (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hρ : ContDiffOn ℝ ∞ ρ U)
    (hfin : ∀ p ∈ K, ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
      planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) < ⊤) :
    (⨆ p ∈ K, planeTypeWith k ρ p) < ⊤ := by
  rcases exists_nat_bound_planeVanishingOrder_of_isCompact hK hU hKU hρ hfin with ⟨N, hN⟩
  have hle : (⨆ p ∈ K, planeTypeWith k ρ p) ≤ (N : ℝ≥0∞) := by
    refine iSup₂_le fun p hpK => planeTypeWith_le_iff.mpr fun E hES => ?_
    exact ENat.toENNReal_mono (hN p hpK E hES)
  exact hle.trans_lt (ENNReal.natCast_lt_top N)

/-- Corollary for `maxPlaneType Ω k`: on a bounded set `Ω` with a smooth global defining function
`ρ` on an open neighbourhood `U ⊇ frontier Ω`, pointwise finiteness of `planeVanishingOrder` for
all `(p, E)` implies `maxPlaneType Ω k < ⊤` (paper §4 l. 697, §5 l. 1269, §17 l. 3001). -/
theorem maxPlaneType_lt_top_of_globalDefiningFunction {n k : ℕ} {Ω U : Set (Cn n)} {ρ : Cn n → ℝ}
    (hb : Bornology.IsBounded Ω) (hU : IsOpen U) (hfrU : frontier Ω ⊆ U)
    (hρ : ContDiffOn ℝ ∞ ρ U)
    (hloc : ∀ p ∈ frontier Ω, IsLocalDefiningFunction ∞ Ω p ρ)
    (hfin : ∀ p ∈ frontier Ω, ∀ E : Cn k →L[ℂ] Cn n, Isometry E →
      planeVanishingOrder (fun ζ : Cn k => ρ (p + E ζ)) < ⊤) :
    maxPlaneType Ω k < ⊤ := by
  refine lt_of_le_of_lt
    (iSup₂_mono fun p hp => planeType_le_planeTypeWith (k := k) (hloc p hp)) ?_
  exact iSup_planeTypeWith_lt_top_of_isCompact
    (isCompact_frontier_of_isBounded hb) hU hfrU hρ hfin

end CConvexGromov
