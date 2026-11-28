import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric

/-!
# Helpers for node 18.28.11 (`lem:N-interior`)

* `n11_segment`, `n11_kobayashiDist_le`: if `B(x, R) ⊂ Ω` and `‖y - x‖ ≤ R/2`, the segment from `x`
 to `y` is admissible with `κ_Ω`-length at most `2‖y - x‖/R`.
* `n11_reach`: in a domain any two points are joined by an admissible curve of finite length.
* `n11_triangle`, `n11_symm`: triangle inequality and symmetry of `k_Ω` on a domain.
* `n11_isCompact`, `n11_bounded`: `{δ ≥ δ₀}` is compact and `k_Ω` is bounded on it.
-/

set_option autoImplicit false

namespace CConvexGromov.Standard.NikolovAndreev

open CConvexGromov Metric Set

variable {n : ℕ}

/-- The segment from `x` to `y` is admissible with `κ_Ω`-length at most `2‖y - x‖/R` when
`B(x, R) ⊂ Ω` and `‖y - x‖ ≤ R/2`. -/
theorem n11_segment {Ω : Set (Cn n)} {x y : Cn n} {R : ℝ} (hR : 0 < R)
    (hsub : ball x R ⊆ Ω) (hy : ‖y - x‖ ≤ R / 2) :
    IsAdmissibleCurve Ω x y (segmentCurve x y) ∧
      gaugeLength (kobayashiRoyden Ω) (segmentCurve x y) ≤ ENNReal.ofReal (2 * ‖y - x‖ / R) := by
  have hR2 : 0 < R / 2 := half_pos hR
  have hball : ∀ t ∈ Icc (0 : ℝ) 1, ball (x + t • (y - x)) (R / 2) ⊆ ball x R := by
    intro t ht w hw
    rw [mem_ball] at hw ⊢
    have h1 : dist (x + t • (y - x)) x ≤ R / 2 := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
      calc t * ‖y - x‖ ≤ 1 * ‖y - x‖ := mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)
        _ ≤ R / 2 := by rw [one_mul]; exact hy
    calc dist w x ≤ dist w (x + t • (y - x)) + dist (x + t • (y - x)) x := dist_triangle _ _ _
      _ < R / 2 + R / 2 := by linarith
      _ = R := by ring
  have hmem : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ Ω := fun t ht =>
    hsub (hball t ht (mem_ball_self hR2))
  refine ⟨isAdmissibleCurve_segmentCurve hmem, gaugeLength_segmentCurve_le fun t ht => ?_⟩
  have h := kobayashiRoyden_le_div_of_ball_subset hR2
    ((hball t ⟨ht.1.le, ht.2.le⟩).trans hsub) (y - x)
  calc kobayashiRoyden Ω (x + t • (y - x)) (y - x) ≤ ‖y - x‖ / (R / 2) := h
    _ = 2 * ‖y - x‖ / R := by rw [div_div_eq_mul_div]; ring

/-- Node 18.28.11 (i): `k_Ω(x, y) ≤ 2‖y - x‖/R` when `B(x, R) ⊂ Ω` and `‖y - x‖ ≤ R/2`. -/
theorem n11_kobayashiDist_le {Ω : Set (Cn n)} {x y : Cn n} {R : ℝ} (hR : 0 < R)
    (hsub : ball x R ⊆ Ω) (hy : ‖y - x‖ ≤ R / 2) :
    kobayashiDist Ω x y ≤ 2 * ‖y - x‖ / R := by
  obtain ⟨hσ, hlen⟩ := n11_segment hR hsub hy
  exact integratedDist_le_of_isAdmissibleCurve hσ (by positivity) hlen

/-- `κ_Ω(w; 2v) ≤ 2 κ_Ω(w; v)` on an open set. -/
theorem n11_hom {Ω : Set (Cn n)} (hΩ : IsOpen Ω) :
    ∀ w ∈ Ω, ∀ v : Cn n, kobayashiRoyden Ω w ((2 : ℝ) • v) ≤ 2 * kobayashiRoyden Ω w v := by
  intro w hw v
  rw [kobayashiRoyden_real_smul hΩ hw, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- Node 18.28.11 (ii): in a domain, any two points are joined by an admissible curve of finite
`κ_Ω`-length. -/
theorem n11_reach {Ω : Set (Cn n)} (hD : IsDomain Ω) :
    ∀ x ∈ Ω, ∀ y ∈ Ω, ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω x y σ ∧
      gaugeLength (kobayashiRoyden Ω) σ ≠ ⊤ := by
  have hΩ : IsOpen Ω := hD.1
  have hF2 := n11_hom hΩ
  have hloc : ∀ y ∈ Ω, ∃ r > 0, ball y r ⊆ Ω ∧ ∀ w ∈ ball y r,
      (∃ τ : ℝ → Cn n, IsAdmissibleCurve Ω y w τ ∧ gaugeLength (kobayashiRoyden Ω) τ ≠ ⊤) ∧
      (∃ τ : ℝ → Cn n, IsAdmissibleCurve Ω w y τ ∧ gaugeLength (kobayashiRoyden Ω) τ ≠ ⊤) := by
    intro y hy
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hΩ y hy
    refine ⟨r / 4, by positivity, (ball_subset_ball (by linarith)).trans hsub,
      fun w hw => ⟨?_, ?_⟩⟩
    · have hwy : ‖w - y‖ ≤ r / 2 := by
        rw [mem_ball, dist_eq_norm] at hw; linarith
      obtain ⟨h1, h2⟩ := n11_segment hr hsub hwy
      exact ⟨_, h1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2⟩
    · have hsub' : ball w (r / 2) ⊆ Ω := by
        refine Subset.trans ?_ hsub
        intro z hz
        rw [mem_ball] at hz hw ⊢
        calc dist z y ≤ dist z w + dist w y := dist_triangle _ _ _
          _ < r / 2 + r / 4 := add_lt_add hz hw
          _ ≤ r := by linarith
      have hyw : ‖y - w‖ ≤ r / 2 / 2 := by
        rw [mem_ball, dist_eq_norm] at hw
        rw [norm_sub_rev]; linarith
      obtain ⟨h1, h2⟩ := n11_segment (half_pos hr) hsub' hyw
      exact ⟨_, h1, ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2⟩
  intro x hx
  let S : Set (Cn n) := {y | y ∈ Ω ∧
    ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω x y σ ∧ gaugeLength (kobayashiRoyden Ω) σ ≠ ⊤}
  have hxS : x ∈ S := ⟨hx, fun _ => x, IsAdmissibleCurve.const hx, by
    rw [gaugeLength_const_eq_zero (kobayashiRoyden_zero hx).le]; exact ENNReal.zero_ne_top⟩
  have hS_open : IsOpen S := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyΩ, σ₁, hσ₁, hfin₁⟩
    obtain ⟨r, hr, hball, hr'⟩ := hloc y hyΩ
    refine ⟨r, hr, fun w hw => ⟨hball hw, ?_⟩⟩
    obtain ⟨τ, hτ, hfin₂⟩ := (hr' w hw).1
    exact ⟨concatCurve σ₁ τ, hσ₁.concat hτ,
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩)
        (gaugeLength_concatCurve_le hF2 hσ₁ hτ)⟩
  have hT_open : IsOpen (Ω \ S) := by
    rw [Metric.isOpen_iff]
    rintro y ⟨hyΩ, hyS⟩
    obtain ⟨r, hr, hball, hr'⟩ := hloc y hyΩ
    refine ⟨r, hr, fun w hw => ⟨hball hw, fun hwS => hyS ⟨hyΩ, ?_⟩⟩⟩
    obtain ⟨_, σ₁, hσ₁, hfin₁⟩ := hwS
    obtain ⟨τ, hτ, hfin₂⟩ := (hr' w hw).2
    exact ⟨concatCurve σ₁ τ, hσ₁.concat hτ,
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin₁, hfin₂⟩)
        (gaugeLength_concatCurve_le hF2 hσ₁ hτ)⟩
  have hcov : Ω ⊆ S ∪ (Ω \ S) := fun z hz => by
    by_cases h : z ∈ S
    · exact Or.inl h
    · exact Or.inr ⟨hz, h⟩
  have hall : Ω ⊆ S :=
    hD.2.isPreconnected.subset_left_of_subset_union hS_open hT_open
      disjoint_sdiff_self_right hcov ⟨x, hx, hxS⟩
  exact fun y hy => (hall hy).2

/-- Triangle inequality for `k_Ω` on a domain. -/
theorem n11_triangle {Ω : Set (Cn n)} (hD : IsDomain Ω) {x y z : Cn n}
    (hx : x ∈ Ω) (hy : y ∈ Ω) (hz : z ∈ Ω) :
    kobayashiDist Ω x z ≤ kobayashiDist Ω x y + kobayashiDist Ω y z :=
  integratedDist_triangle (n11_hom hD.1) (n11_reach hD x hx y hy) (n11_reach hD y hy z hz)

/-- Symmetry of `k_Ω` on an open set. -/
theorem n11_symm {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (x y : Cn n) :
    kobayashiDist Ω x y = kobayashiDist Ω y x :=
  integratedDist_symm (fun _ hz v => kobayashiRoyden_neg hΩ hz v) x y

/-- `{x ∈ Ω : δ₀ ≤ δ(x)}` is compact for a bounded open `Ω` and `δ₀ > 0`. -/
theorem n11_isCompact {Ω : Set (Cn n)} (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    {δ₀ : ℝ} (hδ : 0 < δ₀) :
    IsCompact {x | x ∈ Ω ∧ δ₀ ≤ bdist Ω x} := by
  have heq : {x | x ∈ Ω ∧ δ₀ ≤ bdist Ω x} = closure Ω ∩ bdist Ω ⁻¹' Ici δ₀ := by
    ext x
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨subset_closure hx, h⟩
    · rintro ⟨hx, h⟩
      refine ⟨?_, h⟩
      by_contra hxΩ
      have hfr : x ∈ frontier Ω := ⟨hx, by rwa [hΩ.interior_eq]⟩
      have h0 := bdist_eq_zero_of_mem_frontier hfr
      simp only [mem_preimage, mem_Ici] at h
      linarith
  rw [heq]
  exact Metric.isCompact_of_isClosed_isBounded
    (isClosed_closure.inter (isClosed_Ici.preimage (continuous_bdist Ω)))
    (hb.closure.subset inter_subset_left)

/-- Node 18.28.11 (iii): `k_Ω` is bounded on `{δ ≥ δ₀}`. -/
theorem n11_bounded {Ω : Set (Cn n)} (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω)
    {δ₀ : ℝ} (hδ : 0 < δ₀) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ x ∈ Ω, ∀ y ∈ Ω,
      δ₀ ≤ bdist Ω x → δ₀ ≤ bdist Ω y → kobayashiDist Ω x y ≤ M := by
  have hΩ : IsOpen Ω := hD.1
  obtain ⟨t, htK, htfin, hcov⟩ :=
    finite_cover_balls_of_compact (n11_isCompact hΩ hb hδ) (half_pos hδ)
  obtain ⟨B, hB⟩ :=
    ((htfin.prod htfin).image (fun p : Cn n × Cn n => kobayashiDist Ω p.1 p.2)).bddAbove
  refine ⟨2 + max B 0, by linarith [le_max_right B 0], fun x hx y hy hδx hδy => ?_⟩
  have hnear : ∀ xi ∈ t, ∀ w ∈ ball xi (δ₀ / 2), kobayashiDist Ω xi w ≤ 1 := by
    intro xi hxi w hw
    obtain ⟨hxiΩ, hxiδ⟩ := htK hxi
    have hsub : ball xi δ₀ ⊆ Ω := (ball_subset_ball hxiδ).trans (ball_bdist_subset hxiΩ)
    have hw' : ‖w - xi‖ ≤ δ₀ / 2 := by
      rw [mem_ball, dist_eq_norm] at hw
      exact hw.le
    have h1 := n11_kobayashiDist_le hδ hsub hw'
    have h2 : 2 * ‖w - xi‖ / δ₀ ≤ 1 := by
      rw [div_le_one₀ hδ]
      linarith
    linarith
  obtain ⟨xi, hxi, hx'⟩ := mem_iUnion₂.mp (hcov ⟨hx, hδx⟩)
  obtain ⟨xj, hxj, hy'⟩ := mem_iUnion₂.mp (hcov ⟨hy, hδy⟩)
  obtain ⟨hxiΩ, -⟩ := htK hxi
  obtain ⟨hxjΩ, -⟩ := htK hxj
  have hmem : (xi, xj) ∈ t ×ˢ t := mk_mem_prod hxi hxj
  have hBij' := hB (mem_image_of_mem (fun p : Cn n × Cn n => kobayashiDist Ω p.1 p.2) hmem)
  have hBij : kobayashiDist Ω xi xj ≤ B := hBij'
  have t1 := n11_triangle hD hx hxiΩ hy
  have t2 := n11_triangle hD hxiΩ hxjΩ hy
  have s1 := n11_symm hΩ x xi
  have n1 := hnear xi hxi x hx'
  have n2 := hnear xj hxj y hy'
  linarith [le_max_left B 0]

end CConvexGromov.Standard.NikolovAndreev
