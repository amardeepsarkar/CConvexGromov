import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Foundations.Pluripotential

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.34 (K2.2(iii), K2.5(b–d), `lem:K2-geom`): chart geometry and supports

Lemma 18.27.34. `Ω = k2Omega S D`, `B̃ = k2BallY S p r`,
`H = k2H S p`, `H_η = k2Heta S p η`.

Only clauses (b) and (e) need the chart; they take `(G : GraphChart D p)` with `G.toShearData = S`
(pass `rfl` when `S := G.toShearData`) and `r ≤ G.r` (node 74 uses `r = G.r`). Clauses (a), (c), (d)
hold for every `ShearData`, so nodes without a chart (35, 40) can cite them; in (a) the openness of `Ω`
takes `IsPseudoconvex D` (openness of `D`). Clause (a) also records `IsOpen H` and `IsClosed H_η`;
clause (e) is stated for scalars (`=ᵐ[volume.restrict ·ᶜ] 0`) and for forms of every degree
(`SupportedIn`, `mulForm`).
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory

variable {n : ℕ}

/-- `a · w` vanishes a.e. on `s` as soon as the pointwise product does (also in the junk branch). -/
theorem k34_mulFn_ae_zero (a : Cn n → ℂ) (w : L2Fn n) (s : Set (Cn n))
    (h : ∀ᵐ y ∂(volume.restrict s), a y * (w : Cn n → ℂ) y = 0) :
    (mulFn a w : Cn n → ℂ) =ᵐ[volume.restrict s] 0 := by
  unfold mulFn
  split_ifs with hm
  · filter_upwards [ae_restrict_of_ae hm.coeFn_toLp, h] with y h1 h2
    rw [h1, h2]
    rfl
  · exact ae_restrict_of_ae (Lp.coeFn_zero _ _ _)

/-- 34(b): `Ω ∩ B̃ = H ∩ B̃` for `r ≤ G.r`. -/
theorem k34_inter_ball (S : ShearData n) (p : Cn n) (r : ℝ) (D : Set (Cn n))
    (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r) :
    k2Omega S D ∩ k2BallY S p r = k2H S p ∩ k2BallY S p r := by
  ext y
  simp only [k2Omega, k2BallY, Set.mem_inter_iff, Set.mem_image, k2d_H_eq, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨⟨x, hxD, rfl⟩, x', hx', hx'eq⟩
    have hxx : x' = x := S.shear.injective hx'eq
    subst hxx
    exact ⟨(S.k2sh_graphChart_mem_iff G hG (Metric.ball_subset_ball hr hx')).mp hxD, x', hx', rfl⟩
  · rintro ⟨hy, x, hx, rfl⟩
    exact ⟨⟨x, (S.k2sh_graphChart_mem_iff G hG (Metric.ball_subset_ball hr hx)).mpr hy, rfl⟩,
      x, hx, rfl⟩

end CConvexGromov.Standard.KohnNirenberg

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory

/-- Node 18.27.34: openness/measurability of `B̃, Ω, H, H_η`; `Ω ∩ B̃ = H ∩ B̃`; compact subsets of
`H` lie in some `H_η`; continuity upgrades a.e. vanishing on open sets; support transfer. -/
theorem lem_18_27_34 {n : ℕ} (S : ShearData n) (p : Cn n) (r : ℝ) :
    -- (a)
    (IsOpen (k2BallY S p r) ∧
      (∀ D : Set (Cn n), IsPseudoconvex D →
        IsOpen (k2Omega S D) ∧ MeasurableSet (k2Omega S D)) ∧
      MeasurableSet (k2H S p) ∧ IsOpen (k2H S p) ∧
      ∀ η : ℝ, MeasurableSet (k2Heta S p η) ∧ (0 < η → k2Heta S p η ⊆ k2H S p) ∧
        (k2Heta S p η)ᶜ = slab S.e (Set.Ioi (inner ℝ p S.e - η)) ∧
        IsOpen (k2Heta S p η)ᶜ ∧ IsClosed (k2Heta S p η)) ∧
    -- (b)
    (∀ (D : Set (Cn n)) (G : GraphChart D p), G.toShearData = S → r ≤ G.r →
      k2Omega S D ∩ k2BallY S p r = k2H S p ∩ k2BallY S p r) ∧
    -- (c)
    (∀ K : Set (Cn n), IsCompact K → K ⊆ k2H S p → ∃ η : ℝ, 0 < η ∧ K ⊆ k2Heta S p η) ∧
    -- (d)
    (∀ (U : Set (Cn n)) (φ : Cn n → ℂ), IsOpen U → Continuous φ →
      φ =ᵐ[volume.restrict U] 0 → ∀ y ∈ U, φ y = 0) ∧
    -- (e)
    (∀ (D : Set (Cn n)) (G : GraphChart D p), G.toShearData = S → r ≤ G.r →
      (∀ K : Set (Cn n), K ⊆ k2BallY S p r → ∀ w : L2Fn n,
        (w : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 →
        (w : Cn n → ℂ) =ᵐ[volume.restrict Kᶜ] 0 →
        (w : Cn n → ℂ) =ᵐ[volume.restrict (k2H S p)ᶜ] 0) ∧
      (∀ K : Set (Cn n), K ⊆ k2BallY S p r → ∀ (q : ℕ) (u : L2Form n q),
        SupportedIn (k2Omega S D) u → SupportedIn K u → SupportedIn (k2H S p) u) ∧
      (∀ a : Cn n → ℂ, (∀ y ∉ k2BallY S p r, a y = 0) → ∀ w : L2Fn n,
        (w : Cn n → ℂ) =ᵐ[volume.restrict (k2H S p)ᶜ] 0 →
        (mulFn a w : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0) ∧
      (∀ a : Cn n → ℂ, (∀ y ∉ k2BallY S p r, a y = 0) →
        ∀ (q : ℕ) (u : L2Form n q), SupportedIn (k2H S p) u →
          SupportedIn (k2Omega S D) (mulForm a u))) := by
  have hball : IsOpen (k2BallY S p r) := S.shear.isOpenMap _ Metric.isOpen_ball
  have hcont : Continuous fun y : Cn n => (inner ℝ y S.e : ℝ) := continuous_id.inner continuous_const
  have hHopen : IsOpen (k2H S p) := isOpen_Iio.preimage hcont
  -- (a)
  have ha : IsOpen (k2BallY S p r) ∧
      (∀ D : Set (Cn n), IsPseudoconvex D →
        IsOpen (k2Omega S D) ∧ MeasurableSet (k2Omega S D)) ∧
      MeasurableSet (k2H S p) ∧ IsOpen (k2H S p) ∧
      ∀ η : ℝ, MeasurableSet (k2Heta S p η) ∧ (0 < η → k2Heta S p η ⊆ k2H S p) ∧
        (k2Heta S p η)ᶜ = slab S.e (Set.Ioi (inner ℝ p S.e - η)) ∧
        IsOpen (k2Heta S p η)ᶜ ∧ IsClosed (k2Heta S p η) := by
    refine ⟨hball, fun D hD => ?_, hHopen.measurableSet, hHopen, fun η => ?_⟩
    · have hO : IsOpen (k2Omega S D) := S.shear.isOpenMap _ hD.1
      exact ⟨hO, hO.measurableSet⟩
    · have hcl : IsClosed (k2Heta S p η) := isClosed_Iic.preimage hcont
      refine ⟨hcl.measurableSet, fun hη y hy => ?_, ?_, hcl.isOpen_compl, hcl⟩
      · simp only [k2Heta, k2H, slab, Set.mem_ofPred_eq, Set.mem_Iic, Set.mem_Iio] at hy ⊢
        linarith
      · ext y
        simp [k2Heta, slab, not_le]
  -- (c)
  have hc : ∀ K : Set (Cn n), IsCompact K → K ⊆ k2H S p →
      ∃ η : ℝ, 0 < η ∧ K ⊆ k2Heta S p η := by
    intro K hK hKH
    rcases K.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, Set.empty_subset _⟩
    obtain ⟨x, hxK, hmax⟩ := hK.exists_isMaxOn hne hcont.continuousOn
    have hx : inner ℝ x S.e < inner ℝ p S.e := hKH hxK
    refine ⟨inner ℝ p S.e - inner ℝ x S.e, by linarith, fun y hy => ?_⟩
    have hy' : inner ℝ y S.e ≤ inner ℝ x S.e := isMaxOn_iff.mp hmax y hy
    show inner ℝ y S.e ≤ inner ℝ p S.e - (inner ℝ p S.e - inner ℝ x S.e)
    linarith
  -- (d)
  have hd : ∀ (U : Set (Cn n)) (φ : Cn n → ℂ), IsOpen U → Continuous φ →
      φ =ᵐ[volume.restrict U] 0 → ∀ y ∈ U, φ y = 0 := by
    intro U φ hU hφ h y hy
    exact Measure.eqOn_open_of_ae_eq h hU hφ.continuousOn continuousOn_const hy
  refine ⟨ha, fun D G hG hr => k34_inter_ball S p r D G hG hr, hc, hd, ?_⟩
  -- (e)
  intro D G hG hr
  have hb := k34_inter_ball S p r D G hG hr
  have hsub : ∀ K ⊆ k2BallY S p r, (k2H S p)ᶜ ⊆ (k2Omega S D)ᶜ ∪ Kᶜ := by
    intro K hK y hy
    by_contra hcon
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hcon
    have hmem : y ∈ k2Omega S D ∩ k2BallY S p r := ⟨hcon.1, hK hcon.2⟩
    rw [hb] at hmem
    exact hy hmem.1
  have hsub2 : (k2Omega S D)ᶜ ⊆ (k2BallY S p r)ᶜ ∪ (k2H S p)ᶜ := by
    intro y hy
    by_contra hcon
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hcon
    have hmem : y ∈ k2H S p ∩ k2BallY S p r := ⟨hcon.2, hcon.1⟩
    rw [← hb] at hmem
    exact hy hmem.1
  have e1 : ∀ K ⊆ k2BallY S p r, ∀ f : Cn n → ℂ, f =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 →
      f =ᵐ[volume.restrict Kᶜ] 0 → f =ᵐ[volume.restrict (k2H S p)ᶜ] 0 := by
    intro K hK f h1 h2
    exact ae_restrict_of_ae_restrict_of_subset (hsub K hK)
      ((ae_restrict_union_iff _ _ _).2 ⟨h1, h2⟩)
  have e3 : ∀ a : Cn n → ℂ, (∀ y ∉ k2BallY S p r, a y = 0) → ∀ w : L2Fn n,
      (w : Cn n → ℂ) =ᵐ[volume.restrict (k2H S p)ᶜ] 0 →
      (mulFn a w : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0 := by
    intro a ha w hw
    apply k34_mulFn_ae_zero
    have hB : ∀ᵐ y ∂(volume.restrict (k2BallY S p r)ᶜ), a y * (w : Cn n → ℂ) y = 0 :=
      (ae_restrict_iff' hball.measurableSet.compl).2
        (Filter.Eventually.of_forall fun y hy => by rw [ha y hy, zero_mul])
    have hH : ∀ᵐ y ∂(volume.restrict (k2H S p)ᶜ), a y * (w : Cn n → ℂ) y = 0 := by
      filter_upwards [hw] with y hy
      rw [hy, Pi.zero_apply, mul_zero]
    exact ae_restrict_of_ae_restrict_of_subset hsub2
      ((ae_restrict_union_iff _ _ _).2 ⟨hB, hH⟩)
  refine ⟨fun K hK w h1 h2 => e1 K hK _ h1 h2,
    fun K hK q u h1 h2 I => e1 K hK _ (h1 I) (h2 I), e3, fun a ha q u hu I => ?_⟩
  rw [mulForm_ofLp]
  exact e3 a ha _ (hu I)

end CConvexGromov.Paper
