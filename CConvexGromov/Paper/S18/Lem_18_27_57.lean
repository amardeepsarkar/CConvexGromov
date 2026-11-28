import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Paper.S18.Lem_18_27_34
import CConvexGromov.Paper.S18.Lem_18_27_35

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The shared cut-off lemma, node 18.27.57/K2.16(5)/K2.25(2))

Chart data: `G : GraphChart D p`, `S = G.toShearData`, `r = G.r` (so `B̃ = k2BallY S p G.r` and
`Ω ∩ B̃ = H ∩ B̃`, node 34(b)). "Vanishes everywhere outside `H_η`" is `∀ y ∉ H_η, φ y = 0`; "`w`
vanishes off `K`" is `w =ᵐ[volume.restrict Kᶜ] 0` (scalars) or `SupportedIn K` (forms). Products with
the real cut-off are written `fun y => (θ' y : ℂ) * φ y`.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory Filter Topology
open scoped ContDiff

variable {n : ℕ}

/-- Two integrands `w f`, `w g` have the same integral when `f = g` on an open `V ⊇ K` and `w`
vanishes a.e. off `K` (no integrability needed: the integrands agree a.e.). -/
theorem k57_integral_congr {K V : Set (Cn n)} (hK : MeasurableSet K) (hKV : K ⊆ V)
    (w f g : Cn n → ℂ) (hw : w =ᵐ[volume.restrict Kᶜ] 0) (hfg : ∀ y ∈ V, f y = g y) :
    (∫ x, w x * f x) = ∫ x, w x * g x := by
  apply integral_congr_ae
  have h : ∀ᵐ x ∂volume, x ∈ Kᶜ → w x = (0 : Cn n → ℂ) x := (ae_restrict_iff' hK.compl).1 hw
  filter_upwards [h] with x hx
  by_cases hxK : x ∈ K
  · rw [hfg x (hKV hxK)]
  · rw [hx hxK, Pi.zero_apply, zero_mul, zero_mul]

/-- `Ď_k` at `y` only sees the germ of the function at `y`. -/
theorem k57_dbarY_congr (S : ShearData n) (k : Fin n) {f g : Cn n → ℂ} {y : Cn n}
    (h : f =ᶠ[𝓝 y] g) : dbarY S k f y = dbarY S k g y := by
  simp only [dbarY, tanDbar, h.fderiv_eq]

/-- `θφ = φ` near every point of an open set on which `θ = 1`. -/
theorem k57_eventuallyEq {θ : Cn n → ℝ} {V : Set (Cn n)} (hV : IsOpen V)
    (h1 : ∀ y ∈ V, θ y = 1) (φ : Cn n → ℂ) {y : Cn n} (hy : y ∈ V) :
    (fun x => (θ x : ℂ) * φ x) =ᶠ[𝓝 y] φ := by
  filter_upwards [hV.mem_nhds hy] with x hx
  rw [h1 x hx, Complex.ofReal_one, one_mul]

/-- 57(a): `θφ` is a test function on `Ω` when `tsupport θ ⊆ B̃` and `φ` vanishes outside `H_η`. -/
theorem k57_isTestFn {D : Set (Cn n)} {p : Cn n} (G : GraphChart D p) {θ : Cn n → ℝ}
    (hθ : ContDiff ℝ ∞ θ) (hc : HasCompactSupport θ)
    (ht : tsupport θ ⊆ k2BallY G.toShearData p G.r) {η : ℝ} (hη : 0 < η) {φ : Cn n → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hφη : ∀ y ∉ k2Heta G.toShearData p η, φ y = 0) :
    IsTestFn (k2Omega G.toShearData D) (fun y => (θ y : ℂ) * φ y) := by
  obtain ⟨hs, hcc, hts⟩ := CConvexGromov.Paper.k35_ofReal hθ hc
  have h34 := (CConvexGromov.Paper.lem_18_27_34 G.toShearData p G.r).1.2.2.2.2 η
  have htφ : tsupport φ ⊆ k2Heta G.toShearData p η :=
    closure_minimal (fun y hy => by_contra fun h => hy (hφη y h)) h34.2.2.2.2
  refine ⟨hs.mul hφ, hcc.mul_right, fun y hy => ?_⟩
  have hy1 : y ∈ tsupport fun y => (θ y : ℂ) :=
    tsupport_mul_subset_left (f := fun y => (θ y : ℂ)) (g := φ) hy
  have hy2 : y ∈ tsupport φ := tsupport_mul_subset_right (f := fun y => (θ y : ℂ)) (g := φ) hy
  have hmem : y ∈ k2H G.toShearData p ∩ k2BallY G.toShearData p G.r :=
    ⟨h34.2.1 hη (htφ hy2), ht (hts ▸ hy1)⟩
  rw [← k34_inter_ball G.toShearData p G.r D G rfl le_rfl] at hmem
  exact hmem.1

end CConvexGromov.Standard.KohnNirenberg

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal ContDiff

/-- `[lem:K2-testcut]` Let `K ⊆ B̃` be compact. There are `θ' : Cn n → ℝ` smooth with compact support,
`tsupport θ' ⊆ B̃`, and an open `V ⊇ K` with `θ' = 1` on `V`, such that for every `η > 0` and every
smooth `φ` vanishing everywhere outside `H_η`: (a) `IsTestFn Ω (θ'φ)`; (b) for every `w ∈ L²`
vanishing off `K`: `(∫ w · θ'φ) = (∫ w φ)` and `(∫ w · Ď_k(θ'φ)) = (∫ w · Ď_kφ)`; (c) the same for
vectors `Ψ` (with `div̄` and `pair1`); (d) the same for antisymmetric matrices `Θ` (with `δ̃`, `pair1`,
`pair2`), and `θ'Θ` is again antisymmetric. -/
theorem lem_18_27_57 {n : ℕ} {D : Set (Cn n)} {p : Cn n} (G : GraphChart D p)
    {K : Set (Cn n)} (hK : IsCompact K) (hKB : K ⊆ k2BallY G.toShearData p G.r) :
    ∃ θ' : Cn n → ℝ, ContDiff ℝ ∞ θ' ∧ HasCompactSupport θ' ∧
      tsupport θ' ⊆ k2BallY G.toShearData p G.r ∧
      ∃ V : Set (Cn n), IsOpen V ∧ K ⊆ V ∧ (∀ y ∈ V, θ' y = 1) ∧
      ∀ η : ℝ, 0 < η →
        -- (a)
        (∀ φ : Cn n → ℂ, ContDiff ℝ ∞ φ → (∀ y ∉ k2Heta G.toShearData p η, φ y = 0) →
          IsTestFn (k2Omega G.toShearData D) (fun y => (θ' y : ℂ) * φ y)) ∧
        -- (b)
        (∀ φ : Cn n → ℂ, ContDiff ℝ ∞ φ → (∀ y ∉ k2Heta G.toShearData p η, φ y = 0) →
          ∀ w : L2Fn n, (w : Cn n → ℂ) =ᵐ[volume.restrict Kᶜ] 0 →
            (∫ x, (w : Cn n → ℂ) x * ((θ' x : ℂ) * φ x)) = (∫ x, (w : Cn n → ℂ) x * φ x) ∧
            ∀ k : Fin n,
              (∫ x, (w : Cn n → ℂ) x * dbarY G.toShearData k (fun y => (θ' y : ℂ) * φ y) x) =
                (∫ x, (w : Cn n → ℂ) x * dbarY G.toShearData k φ x)) ∧
        -- (c) vectors
        (∀ Ψ : Fin n → Cn n → ℂ, (∀ k, ContDiff ℝ ∞ (Ψ k)) →
          (∀ k, ∀ y ∉ k2Heta G.toShearData p η, Ψ k y = 0) →
          (∀ k, IsTestFn (k2Omega G.toShearData D) (fun y => (θ' y : ℂ) * Ψ k y)) ∧
          (∀ z : L2Form n 1, SupportedIn K z →
            pair1 z (fun k y => (θ' y : ℂ) * Ψ k y) = pair1 z Ψ) ∧
          (∀ W : L2Fn n, (W : Cn n → ℂ) =ᵐ[volume.restrict Kᶜ] 0 →
            (∫ x, (W : Cn n → ℂ) x * divbarY G.toShearData (fun k y => (θ' y : ℂ) * Ψ k y) x) =
              (∫ x, (W : Cn n → ℂ) x * divbarY G.toShearData Ψ x))) ∧
        -- (d) antisymmetric matrices
        (∀ Θ : Fin n → Fin n → Cn n → ℂ, (∀ j k, ContDiff ℝ ∞ (Θ j k)) →
          (∀ j k, Θ k j = -Θ j k) →
          (∀ j k, ∀ y ∉ k2Heta G.toShearData p η, Θ j k y = 0) →
          (∀ j k, (fun y => (θ' y : ℂ) * Θ k j y) = -fun y => (θ' y : ℂ) * Θ j k y) ∧
          (∀ j k, IsTestFn (k2Omega G.toShearData D) (fun y => (θ' y : ℂ) * Θ j k y)) ∧
          (∀ ζ : L2Form n 2, SupportedIn K ζ →
            pair2 ζ (fun j k y => (θ' y : ℂ) * Θ j k y) = pair2 ζ Θ) ∧
          (∀ z : L2Form n 1, SupportedIn K z →
            pair1 z (deltaTildeY G.toShearData fun j k y => (θ' y : ℂ) * Θ j k y) =
              pair1 z (deltaTildeY G.toShearData Θ))) := by
  obtain ⟨θ', hθs, hθc, hθt, -, V, hVo, hKV, hθ1⟩ :=
    k35_urysohn hK (lem_18_27_34 G.toShearData p G.r).1.1 hKB
  refine ⟨θ', hθs, hθc, hθt, V, hVo, hKV, hθ1, fun η hη => ?_⟩
  have hKm : MeasurableSet K := hK.measurableSet
  have hv : ∀ (φ : Cn n → ℂ) (y : Cn n), y ∈ V → (θ' y : ℂ) * φ y = φ y := fun φ y hy => by
    rw [hθ1 y hy, Complex.ofReal_one, one_mul]
  have hd : ∀ (k : Fin n) (φ : Cn n → ℂ) (y : Cn n), y ∈ V →
      dbarY G.toShearData k (fun x => (θ' x : ℂ) * φ x) y = dbarY G.toShearData k φ y :=
    fun k φ y hy => k57_dbarY_congr _ k (k57_eventuallyEq hVo hθ1 φ hy)
  have hT : ∀ φ : Cn n → ℂ, ContDiff ℝ ∞ φ → (∀ y ∉ k2Heta G.toShearData p η, φ y = 0) →
      IsTestFn (k2Omega G.toShearData D) (fun y => (θ' y : ℂ) * φ y) :=
    fun φ hφ hφη => k57_isTestFn G hθs hθc hθt hη hφ hφη
  refine ⟨hT, fun φ _ _ w hw => ⟨k57_integral_congr hKm hKV _ _ _ hw (hv φ),
      fun k => k57_integral_congr hKm hKV _ _ _ hw (hd k φ)⟩,
    fun Ψ hΨ hΨη => ⟨fun k => hT (Ψ k) (hΨ k) (hΨη k), fun z hz => ?_, fun W hW => ?_⟩,
    fun Θ hΘ hanti hΘη => ⟨?_, fun j k => hT _ (hΘ j k) (hΘη j k), fun ζ hζ => ?_,
      fun z hz => ?_⟩⟩
  · unfold pair1
    exact Finset.sum_congr rfl fun k _ =>
      k57_integral_congr hKm hKV _ _ _ (hz _) (hv (Ψ k))
  · refine k57_integral_congr hKm hKV _ _ _ hW fun y hy => ?_
    unfold divbarY
    exact Finset.sum_congr rfl fun k _ => hd k (Ψ k) y hy
  · intro j k
    funext y
    simp only [Pi.neg_apply, hanti j k, mul_neg]
  · unfold pair2
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs
    · exact k57_integral_congr hKm hKV _ _ _ ((k2_supportedIn_two_iff K ζ).1 hζ j k)
        (hv (Θ j k))
    · rfl
  · unfold pair1
    refine Finset.sum_congr rfl fun k _ =>
      k57_integral_congr hKm hKV _ _ _ (hz _) fun y hy => ?_
    unfold deltaTildeY
    exact Finset.sum_congr rfl fun j _ => hd j (Θ j k) y hy

end CConvexGromov.Paper
