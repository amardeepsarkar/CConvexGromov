import CConvexGromov.Foundations.API.Metric
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact

set_option autoImplicit false

/-!
# General metric and Lipschitz-curve primitives for `wz-quadrilaterals`

This file provides reusable, `sorry`-free definitions and lemmas for subset metric spaces `(S, d)`
on a bare type `α` (without requiring `[TopologicalSpace α]` or `[MetricSpace α]`):

* `IsDeltaHyperbolicFor d S δ₀`: explicit `δ₀`-hyperbolicity unpacking `IsGromovHyperbolicFor`,
 together with midpoint-triangle thinness `IsDeltaHyperbolicFor.thin_midpoint`.
* `IsGeodesicSegmentFor.subsegment`: restricting a geodesic segment to `[u₁, u₂] ⊆ [0, d x y]`.
* `IsLipschitzCurveFor d S K c a b`: `K`-Lipschitz curves on real intervals `Icc a b` in `(S, d)`,
 with subinterval restriction, translation, geodesic reparametrization, bidirectional chord
 extraction `curveBetween`, and junction concatenation `concatCurve`.
* `minDistToCurve d c a b x`: minimum distance from `x ∈ S` to `c '' Icc a b`, attained by
 compactness of `Icc a b ⊆ ℝ`, `1`-Lipschitz in `x`, and continuous along any Lipschitz curve.
-/

noncomputable section

namespace CConvexGromov.Standard.WzQuadrilaterals

open CConvexGromov Set

section Hyperbolic

variable {α : Type*} {d : α → α → ℝ} {S : Set α}

/-- Explicit `δ₀`-thinness of geodesic triangles in a geodesic subset metric space `(S, d)`. -/
def IsDeltaHyperbolicFor (d : α → α → ℝ) (S : Set α) (δ₀ : ℝ) : Prop :=
  IsGeodesicFor d S ∧ 0 ≤ δ₀ ∧
    ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ γ₁ γ₂ γ₃ : ℝ → α,
      IsGeodesicSegmentFor d S γ₁ x y → IsGeodesicSegmentFor d S γ₂ y z →
      IsGeodesicSegmentFor d S γ₃ z x →
      ∀ t ∈ Icc 0 (d x y),
        (∃ s ∈ Icc 0 (d y z), d (γ₁ t) (γ₂ s) ≤ δ₀) ∨
        (∃ s ∈ Icc 0 (d z x), d (γ₁ t) (γ₃ s) ≤ δ₀)

theorem isDeltaHyperbolicFor_of_isGromovHyperbolicFor (hG : IsGromovHyperbolicFor d S) :
    ∃ δ₀ : ℝ, IsDeltaHyperbolicFor d S δ₀ := by
  obtain ⟨hgeo, δ₀, hδ₀, hthin⟩ := hG
  exact ⟨δ₀, hgeo, hδ₀, hthin⟩

theorem IsDeltaHyperbolicFor.isGeodesicFor {δ₀ : ℝ} (hδ : IsDeltaHyperbolicFor d S δ₀) :
    IsGeodesicFor d S := hδ.1

theorem IsDeltaHyperbolicFor.isMetricOn {δ₀ : ℝ} (hδ : IsDeltaHyperbolicFor d S δ₀) :
    IsMetricOn d S := hδ.1.1

theorem IsDeltaHyperbolicFor.nonneg {δ₀ : ℝ} (hδ : IsDeltaHyperbolicFor d S δ₀) :
    0 ≤ δ₀ := hδ.2.1

/-- Triangle thinness when all three geodesic segments are oriented forward (`x → y`, `x → m`,
`m → y`), avoiding manual parameter reversal at call sites. -/
theorem IsDeltaHyperbolicFor.thin_midpoint {δ₀ : ℝ} (hδ : IsDeltaHyperbolicFor d S δ₀)
    {x m y : α} (hx : x ∈ S) (hm_mem : m ∈ S) (hy : y ∈ S)
    {σ σ₁ σ₂ : ℝ → α}
    (hσ : IsGeodesicSegmentFor d S σ x y)
    (hσ₁ : IsGeodesicSegmentFor d S σ₁ x m)
    (hσ₂ : IsGeodesicSegmentFor d S σ₂ m y)
    {t : ℝ} (ht : t ∈ Icc 0 (d x y)) :
    (∃ s ∈ Icc 0 (d x m), d (σ t) (σ₁ s) ≤ δ₀) ∨
    (∃ s ∈ Icc 0 (d m y), d (σ t) (σ₂ s) ≤ δ₀) := by
  have hmet : IsMetricOn d S := hδ.isMetricOn
  have hσ₂_rev := hσ₂.symm hmet hm_mem hy
  have hσ₁_rev := hσ₁.symm hmet hx hm_mem
  rcases hδ.2.2 x hx y hy m hm_mem σ _ _ hσ hσ₂_rev hσ₁_rev t ht with
    ⟨s, hs, hle⟩ | ⟨s, hs, hle⟩
  · right
    rw [hmet.symm hy hm_mem] at hs
    exact ⟨d m y - s, ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩, hle⟩
  · left
    rw [hmet.symm hm_mem hx] at hs
    exact ⟨d x m - s, ⟨sub_nonneg.mpr hs.2, sub_le_self _ hs.1⟩, hle⟩

/-- Restricting a geodesic segment `σ` on `[0, d x y]` to `[u₁, u₂] ⊆ [0, d x y]` yields a
geodesic segment from `σ u₁` to `σ u₂` of length `u₂ - u₁`. -/
theorem IsGeodesicSegmentFor.subsegment {x y : α} {σ : ℝ → α}
    (hσ : IsGeodesicSegmentFor d S σ x y) {u₁ u₂ : ℝ}
    (hu₁ : u₁ ∈ Icc 0 (d x y)) (hu₂ : u₂ ∈ Icc 0 (d x y)) (hle : u₁ ≤ u₂) :
    d (σ u₁) (σ u₂) = u₂ - u₁ ∧
      IsGeodesicSegmentFor d S (fun t => σ (u₁ + t)) (σ u₁) (σ u₂) := by
  have hdist : d (σ u₁) (σ u₂) = u₂ - u₁ := by
    rw [hσ.2.2.2 u₁ hu₁ u₂ hu₂, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle)]
  refine ⟨hdist, ?_, ?_, ?_, ?_⟩
  · simp
  · dsimp
    rw [hdist, add_sub_cancel]
  · intro t ht
    rw [hdist] at ht
    exact hσ.2.2.1 (u₁ + t) ⟨by linarith [hu₁.1, ht.1], by linarith [hu₂.2, ht.2]⟩
  · intro s hs t ht
    rw [hdist] at hs ht
    have hs' : u₁ + s ∈ Icc 0 (d x y) := ⟨by linarith [hu₁.1, hs.1], by linarith [hu₂.2, hs.2]⟩
    have ht' : u₁ + t ∈ Icc 0 (d x y) := ⟨by linarith [hu₁.1, ht.1], by linarith [hu₂.2, ht.2]⟩
    rw [hσ.2.2.2 _ hs' _ ht']
    have heq : (u₁ + s) - (u₁ + t) = s - t := by ring
    rw [heq]

end Hyperbolic

section LipschitzCurves

variable {α : Type*} {d : α → α → ℝ} {S : Set α}

/-- `c : ℝ → α` is a `K`-Lipschitz curve on `Icc a b` in `(S, d)`. -/
def IsLipschitzCurveFor (d : α → α → ℝ) (S : Set α) (K : ℝ) (c : ℝ → α) (a b : ℝ) : Prop :=
  a ≤ b ∧ 0 ≤ K ∧ (∀ t ∈ Icc a b, c t ∈ S) ∧
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, d (c s) (c t) ≤ K * |s - t|

theorem IsLipschitzCurveFor.start_mem {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) : c a ∈ S :=
  hc.2.2.1 a ⟨le_rfl, hc.1⟩

theorem IsLipschitzCurveFor.end_mem {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) : c b ∈ S :=
  hc.2.2.1 b ⟨hc.1, le_rfl⟩

theorem IsLipschitzCurveFor.dist_endpoints_le {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) : d (c a) (c b) ≤ K * (b - a) := by
  have h := hc.2.2.2 a ⟨le_rfl, hc.1⟩ b ⟨hc.1, le_rfl⟩
  rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hc.1)] at h

theorem IsLipschitzCurveFor.mono_K {K K' a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) (hKK' : K ≤ K') :
    IsLipschitzCurveFor d S K' c a b :=
  ⟨hc.1, hc.2.1.trans hKK', hc.2.2.1, fun s hs t ht =>
    (hc.2.2.2 s hs t ht).trans (mul_le_mul_of_nonneg_right hKK' (abs_nonneg _))⟩

theorem IsLipschitzCurveFor.subinterval {K a b a' b' : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) (ha : a ≤ a') (hab' : a' ≤ b') (hb : b' ≤ b) :
    IsLipschitzCurveFor d S K c a' b' := by
  have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha hb
  exact ⟨hab', hc.2.1, fun t ht => hc.2.2.1 t (hsub ht),
    fun s hs t ht => hc.2.2.2 s (hsub hs) t (hsub ht)⟩

theorem IsLipschitzCurveFor.shift {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) (t₀ : ℝ) :
    IsLipschitzCurveFor d S K (fun t => c (t - t₀)) (a + t₀) (b + t₀) := by
  refine ⟨by linarith [hc.1], hc.2.1, ?_, ?_⟩
  · intro t ht
    exact hc.2.2.1 (t - t₀) ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · intro s hs t ht
    have hs' : s - t₀ ∈ Icc a b := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have ht' : t - t₀ ∈ Icc a b := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hbd := hc.2.2.2 (s - t₀) hs' (t - t₀) ht'
    have heq : (s - t₀) - (t - t₀) = s - t := by ring
    rwa [heq] at hbd

theorem IsGeodesicSegmentFor.isLipschitzCurveFor (hm : IsMetricOn d S)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) {σ : ℝ → α}
    (hσ : IsGeodesicSegmentFor d S σ x y) :
    IsLipschitzCurveFor d S 1 σ 0 (d x y) := by
  refine ⟨hm.nonneg hx hy, zero_le_one, hσ.2.2.1, fun s hs t ht => ?_⟩
  rw [hσ.2.2.2 s hs t ht, one_mul]

/-- Linearly reparametrizing a geodesic segment from `x` to `y` onto `[a, b]` (`a < b`). -/
theorem IsGeodesicSegmentFor.reparam_lipschitz (hm : IsMetricOn d S)
    {x y : α} (hx : x ∈ S) (hy : y ∈ S) {σ : ℝ → α}
    (hσ : IsGeodesicSegmentFor d S σ x y) {a b : ℝ} (hab : a < b) :
    let c := fun t => σ ((t - a) / (b - a) * d x y)
    c a = x ∧ c b = y ∧ IsLipschitzCurveFor d S (d x y / (b - a)) c a b := by
  intro c
  have hba_pos : 0 < b - a := sub_pos.mpr hab
  have hd_nn : 0 ≤ d x y := hm.nonneg hx hy
  have hca : c a = x := by simp [c, hσ.1]
  have hcb : c b = y := by simp [c, div_self hba_pos.ne', hσ.2.1]
  refine ⟨hca, hcb, hab.le, div_nonneg hd_nn hba_pos.le, ?_, ?_⟩
  · intro t ht
    apply hσ.2.2.1
    refine ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr ht.1) hba_pos.le) hd_nn, ?_⟩
    have hle1 : (t - a) / (b - a) ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right ht.2 a)
    calc (t - a) / (b - a) * d x y ≤ 1 * d x y := mul_le_mul_of_nonneg_right hle1 hd_nn
      _ = d x y := one_mul _
  · intro s hs t ht
    have hmem : ∀ u ∈ Icc a b, (u - a) / (b - a) * d x y ∈ Icc 0 (d x y) := by
      intro u hu
      refine ⟨mul_nonneg (div_nonneg (sub_nonneg.mpr hu.1) hba_pos.le) hd_nn, ?_⟩
      have hle1 : (u - a) / (b - a) ≤ 1 := (div_le_one hba_pos).mpr (sub_le_sub_right hu.2 a)
      linarith [mul_le_mul_of_nonneg_right hle1 hd_nn]
    dsimp [c]
    rw [hσ.2.2.2 _ (hmem s hs) _ (hmem t ht)]
    have heq : (s - a) / (b - a) * d x y - (t - a) / (b - a) * d x y =
        (d x y / (b - a)) * (s - t) := by ring
    rw [heq, abs_mul, abs_of_nonneg (div_nonneg hd_nn hba_pos.le)]

/-- Bidirectional subcurve of `c` running from `c s₁` to `c s₂` on `Icc 0 |s₁ - s₂|`. -/
def curveBetween (c : ℝ → α) (s₁ s₂ t : ℝ) : α :=
  if s₁ ≤ s₂ then c (s₁ + t) else c (s₁ - t)

@[simp]
theorem curveBetween_zero (c : ℝ → α) (s₁ s₂ : ℝ) :
    curveBetween c s₁ s₂ 0 = c s₁ := by
  unfold curveBetween
  split_ifs <;> simp

theorem curveBetween_end (c : ℝ → α) (s₁ s₂ : ℝ) :
    curveBetween c s₁ s₂ |s₁ - s₂| = c s₂ := by
  unfold curveBetween
  split_ifs with h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), add_sub_cancel]
  · push Not at h
    rw [abs_of_nonneg (sub_nonneg.mpr h.le), sub_sub_cancel]

theorem curveBetween_mem_Icc {a b s₁ s₂ t : ℝ} (c : ℝ → α)
    (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) (ht : t ∈ Icc 0 |s₁ - s₂|) :
    ∃ s ∈ Icc a b, curveBetween c s₁ s₂ t = c s := by
  unfold curveBetween
  split_ifs with h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at ht
    exact ⟨s₁ + t, ⟨by linarith [hs₁.1, ht.1], by linarith [hs₂.2, ht.2]⟩, rfl⟩
  · push Not at h
    rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at ht
    exact ⟨s₁ - t, ⟨by linarith [hs₂.1, ht.2], by linarith [hs₁.2, ht.1]⟩, rfl⟩

theorem IsLipschitzCurveFor.curveBetween {K a b s₁ s₂ : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) (hs₁ : s₁ ∈ Icc a b) (hs₂ : s₂ ∈ Icc a b) :
    IsLipschitzCurveFor d S K (curveBetween c s₁ s₂) 0 |s₁ - s₂| := by
  refine ⟨abs_nonneg _, hc.2.1, ?_, ?_⟩
  · intro t ht
    obtain ⟨s, hs, heq⟩ := curveBetween_mem_Icc c hs₁ hs₂ ht
    rw [heq]
    exact hc.2.2.1 s hs
  · intro u hu v hv
    unfold WzQuadrilaterals.curveBetween
    split_ifs with h
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)] at hu hv
      have hu' : s₁ + u ∈ Icc a b := ⟨by linarith [hs₁.1, hu.1], by linarith [hs₂.2, hu.2]⟩
      have hv' : s₁ + v ∈ Icc a b := ⟨by linarith [hs₁.1, hv.1], by linarith [hs₂.2, hv.2]⟩
      have hbd := hc.2.2.2 _ hu' _ hv'
      have heq : (s₁ + u) - (s₁ + v) = u - v := by ring
      rwa [heq] at hbd
    · push Not at h
      rw [abs_of_nonneg (sub_nonneg.mpr h.le)] at hu hv
      have hu' : s₁ - u ∈ Icc a b := ⟨by linarith [hs₂.1, hu.2], by linarith [hs₁.2, hu.1]⟩
      have hv' : s₁ - v ∈ Icc a b := ⟨by linarith [hs₂.1, hv.2], by linarith [hs₁.2, hv.1]⟩
      have hbd := hc.2.2.2 _ hu' _ hv'
      have heq : |(s₁ - u) - (s₁ - v)| = |u - v| := by
        have : (s₁ - u) - (s₁ - v) = -(u - v) := by ring
        rw [this, abs_neg]
      rwa [heq] at hbd

/-- Concatenation of `c₁` on `[a, m]` with `c₂` on `[m, b]` at junction `m`. -/
def concatCurve (m : ℝ) (c₁ c₂ : ℝ → α) (t : ℝ) : α :=
  if t ≤ m then c₁ t else c₂ t

theorem concatCurve_start {a m : ℝ} (c₁ c₂ : ℝ → α) (ham : a ≤ m) :
    concatCurve m c₁ c₂ a = c₁ a := by
  simp [concatCurve, ham]

theorem concatCurve_end {m b : ℝ} (c₁ c₂ : ℝ → α) (hmb : m ≤ b) (hjoin : c₁ m = c₂ m) :
    concatCurve m c₁ c₂ b = c₂ b := by
  unfold concatCurve
  split_ifs with h
  · have hbm : b = m := le_antisymm h hmb
    subst hbm
    exact hjoin
  · rfl

theorem concatCurve_cases {a m b t : ℝ} (c₁ c₂ : ℝ → α) (ht : t ∈ Icc a b) :
    (t ∈ Icc a m ∧ concatCurve m c₁ c₂ t = c₁ t) ∨
    (t ∈ Icc m b ∧ concatCurve m c₁ c₂ t = c₂ t) := by
  unfold concatCurve
  split_ifs with h
  · exact Or.inl ⟨⟨ht.1, h⟩, rfl⟩
  · push Not at h
    exact Or.inr ⟨⟨h.le, ht.2⟩, rfl⟩

theorem IsLipschitzCurveFor.concat (hm : IsMetricOn d S) {K a m b : ℝ} {c₁ c₂ : ℝ → α}
    (hc₁ : IsLipschitzCurveFor d S K c₁ a m)
    (hc₂ : IsLipschitzCurveFor d S K c₂ m b)
    (hjoin : c₁ m = c₂ m) :
    IsLipschitzCurveFor d S K (concatCurve m c₁ c₂) a b := by
  refine ⟨hc₁.1.trans hc₂.1, hc₁.2.1, ?_, ?_⟩
  · intro t ht
    rcases concatCurve_cases c₁ c₂ ht with ⟨ht₁, heq⟩ | ⟨ht₂, heq⟩
    · rw [heq]; exact hc₁.2.2.1 t ht₁
    · rw [heq]; exact hc₂.2.2.1 t ht₂
  · have hstep : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b, u ≤ v →
        d (concatCurve m c₁ c₂ u) (concatCurve m c₁ c₂ v) ≤ K * (v - u) := by
      intro u hu v hv huv
      unfold concatCurve
      split_ifs with hum hvm hvm'
      · have h := hc₁.2.2.2 u ⟨hu.1, hum⟩ v ⟨hu.1.trans huv, hvm⟩
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)] at h
      · push Not at hvm
        have hm_mem₁ : m ∈ Icc a m := ⟨hc₁.1, le_rfl⟩
        have hm_mem₂ : m ∈ Icc m b := ⟨le_rfl, hc₂.1⟩
        have hu_mem₁ : u ∈ Icc a m := ⟨hu.1, hum⟩
        have hv_mem₂ : v ∈ Icc m b := ⟨hvm.le, hv.2⟩
        have htri : d (c₁ u) (c₂ v) ≤ d (c₁ u) (c₁ m) + d (c₂ m) (c₂ v) :=
          calc d (c₁ u) (c₂ v)
            _ ≤ d (c₁ u) (c₁ m) + d (c₁ m) (c₂ v) :=
              hm.triangle (hc₁.2.2.1 u hu_mem₁) (hc₁.2.2.1 m hm_mem₁) (hc₂.2.2.1 v hv_mem₂)
            _ = d (c₁ u) (c₁ m) + d (c₂ m) (c₂ v) := by rw [hjoin]
        have h1 := hc₁.2.2.2 u hu_mem₁ m hm_mem₁
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hum)] at h1
        have h2 := hc₂.2.2.2 m hm_mem₂ v hv_mem₂
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hvm.le)] at h2
        calc d (c₁ u) (c₂ v) ≤ K * (m - u) + K * (v - m) := htri.trans (add_le_add h1 h2)
          _ = K * (v - u) := by ring
      · exfalso; linarith
      · push Not at hum hvm'
        have h := hc₂.2.2.2 u ⟨hum.le, hu.2⟩ v ⟨hvm'.le, hv.2⟩
        rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)] at h
    intro s hs t ht
    rcases le_total s t with hst | hts
    · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact hstep s hs t ht hst
    · have hsS : concatCurve m c₁ c₂ s ∈ S := by
        rcases concatCurve_cases c₁ c₂ hs with ⟨h1, e1⟩ | ⟨h2, e2⟩
        · rw [e1]; exact hc₁.2.2.1 s h1
        · rw [e2]; exact hc₂.2.2.1 s h2
      have htS : concatCurve m c₁ c₂ t ∈ S := by
        rcases concatCurve_cases c₁ c₂ ht with ⟨h1, e1⟩ | ⟨h2, e2⟩
        · rw [e1]; exact hc₁.2.2.1 t h1
        · rw [e2]; exact hc₂.2.2.1 t h2
      rw [hm.symm hsS htS, abs_of_nonneg (sub_nonneg.mpr hts)]
      exact hstep t ht s hs hts

end LipschitzCurves

section MinDist

variable {α : Type*} {d : α → α → ℝ} {S : Set α}

/-- Minimum `d`-distance from `x` to the image `c '' Icc a b`. -/
def minDistToCurve (d : α → α → ℝ) (c : ℝ → α) (a b : ℝ) (x : α) : ℝ :=
  sInf ((fun s => d x (c s)) '' Icc a b)

theorem continuousOn_dist_lipschitzCurve (hm : IsMetricOn d S) {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) {x : α} (hx : x ∈ S) :
    ContinuousOn (fun s => d x (c s)) (Icc a b) := by
  have hlip : LipschitzOnWith ⟨K, hc.2.1⟩ (fun s => d x (c s)) (Icc a b) := by
    refine LipschitzOnWith.of_dist_le_mul fun s₁ hs₁ s₂ hs₂ => ?_
    simp only [Real.dist_eq]
    have hcs₁ : c s₁ ∈ S := hc.2.2.1 s₁ hs₁
    have hcs₂ : c s₂ ∈ S := hc.2.2.1 s₂ hs₂
    rw [hm.symm hx hcs₁, hm.symm hx hcs₂]
    exact (hm.abs_sub_le hcs₁ hcs₂ hx).trans (hc.2.2.2 s₁ hs₁ s₂ hs₂)
  exact hlip.continuousOn

theorem exists_eq_minDistToCurve (hm : IsMetricOn d S) {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) {x : α} (hx : x ∈ S) :
    ∃ s₀ ∈ Icc a b, d x (c s₀) = minDistToCurve d c a b x ∧
      ∀ s ∈ Icc a b, d x (c s₀) ≤ d x (c s) := by
  obtain ⟨s₀, hs₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨a, left_mem_Icc.mpr hc.1⟩
    (continuousOn_dist_lipschitzCurve hm hc hx)
  have hleast : IsLeast ((fun s => d x (c s)) '' Icc a b) (d x (c s₀)) :=
    ⟨⟨s₀, hs₀, rfl⟩, by rintro _ ⟨s, hs, rfl⟩; exact hmin hs⟩
  exact ⟨s₀, hs₀, hleast.csInf_eq.symm, fun s hs => hmin hs⟩

theorem minDistToCurve_le (hm : IsMetricOn d S) {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) {x : α} (hx : x ∈ S) {s : ℝ} (hs : s ∈ Icc a b) :
    minDistToCurve d c a b x ≤ d x (c s) := by
  obtain ⟨s₀, _, heq, hle⟩ := exists_eq_minDistToCurve hm hc hx
  rw [← heq]
  exact hle s hs

theorem le_minDistToCurve_iff (hm : IsMetricOn d S) {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) {x : α} (hx : x ∈ S) {r : ℝ} :
    r ≤ minDistToCurve d c a b x ↔ ∀ s ∈ Icc a b, r ≤ d x (c s) := by
  obtain ⟨s₀, hs₀, heq, hle⟩ := exists_eq_minDistToCurve hm hc hx
  rw [← heq]
  exact ⟨fun hr s hs => hr.trans (hle s hs), fun hall => hall s₀ hs₀⟩

theorem minDistToCurve_le_iff (hm : IsMetricOn d S) {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) {x : α} (hx : x ∈ S) {r : ℝ} :
    minDistToCurve d c a b x ≤ r ↔ ∃ s ∈ Icc a b, d x (c s) ≤ r := by
  obtain ⟨s₀, hs₀, heq, hle⟩ := exists_eq_minDistToCurve hm hc hx
  rw [← heq]
  exact ⟨fun hr => ⟨s₀, hs₀, hr⟩, fun ⟨s, hs, hsr⟩ => (hle s hs).trans hsr⟩

theorem minDistToCurve_nonneg (hm : IsMetricOn d S) {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) {x : α} (hx : x ∈ S) :
    0 ≤ minDistToCurve d c a b x :=
  (le_minDistToCurve_iff hm hc hx).mpr fun s hs => hm.nonneg hx (hc.2.2.1 s hs)

theorem abs_minDistToCurve_sub_le (hm : IsMetricOn d S) {K a b : ℝ} {c : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b) {x y : α} (hx : x ∈ S) (hy : y ∈ S) :
    |minDistToCurve d c a b x - minDistToCurve d c a b y| ≤ d x y := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · obtain ⟨sy, hsy, heqy, _⟩ := exists_eq_minDistToCurve hm hc hy
    have h1 : minDistToCurve d c a b x ≤ d x (c sy) := minDistToCurve_le hm hc hx hsy
    have h2 : d x (c sy) ≤ d x y + d y (c sy) := hm.triangle hx hy (hc.2.2.1 sy hsy)
    linarith
  · obtain ⟨sx, hsx, heqx, _⟩ := exists_eq_minDistToCurve hm hc hx
    have h1 : minDistToCurve d c a b y ≤ d y (c sx) := minDistToCurve_le hm hc hy hsx
    have h2 : d y (c sx) ≤ d y x + d x (c sx) := hm.triangle hy hx (hc.2.2.1 sx hsx)
    rw [hm.symm hy hx] at h2
    linarith

theorem continuousOn_minDistToCurve_comp (hm : IsMetricOn d S)
    {K a b K₁ a₁ b₁ : ℝ} {c c₁ : ℝ → α}
    (hc : IsLipschitzCurveFor d S K c a b)
    (hc₁ : IsLipschitzCurveFor d S K₁ c₁ a₁ b₁) :
    ContinuousOn (fun t => minDistToCurve d c a b (c₁ t)) (Icc a₁ b₁) := by
  have hlip : LipschitzOnWith ⟨K₁, hc₁.2.1⟩ (fun t => minDistToCurve d c a b (c₁ t)) (Icc a₁ b₁) := by
    refine LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ => ?_
    simp only [Real.dist_eq]
    exact (abs_minDistToCurve_sub_le hm hc (hc₁.2.2.1 t₁ ht₁) (hc₁.2.2.1 t₂ ht₂)).trans
      (hc₁.2.2.2 t₁ ht₁ t₂ ht₂)
  exact hlip.continuousOn

end MinDist

end CConvexGromov.Standard.WzQuadrilaterals
