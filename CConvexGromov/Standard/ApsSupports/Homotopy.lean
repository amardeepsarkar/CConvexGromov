import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Normed.Module.Basic

/-!
# General path-homotopy and polygonal-chain primitives

Reusable Mathlib-style constructions for `Path` and `Path.Homotopic.Quotient`:
* `pathFirstHalf` / `pathSecondHalf` and exact bisection `(pathFirstHalf γ).trans (pathSecondHalf γ) = γ`.
* `homotopic_of_square`: given `F : C(I × I, X)` constant along the bottom edge `F(0, ·) = z₀`,
 the homotopy classes of the left, top, and right edges satisfy `⟦L⟧.trans ⟦T⟧ = ⟦R⟧` and
 `⟦T⟧ = ⟦L⟧.symm.trans ⟦R⟧` in `Path.Homotopic.Quotient`.
* `segMem`, `segPath`, `ValidSegChain`, `segChainQuot`, and `segChainPairs` for polygonal paths
 in subsets of real normed spaces.
-/

noncomputable section

namespace CConvexGromov.Standard.ApsSupports

open unitInterval

section PathBisect

variable {X : Type*} [TopologicalSpace X] {x y : X}

/-- The midpoint `1/2 ∈ I`. -/
def halfI : I := ⟨1 / 2, by constructor <;> norm_num⟩

private def halfLeft (t : I) : I :=
  ⟨(t : ℝ) / 2, ⟨div_nonneg t.2.1 (by norm_num), by linarith [t.2.2]⟩⟩

private def halfRight (t : I) : I :=
  ⟨(1 + (t : ℝ)) / 2, ⟨div_nonneg (by linarith [t.2.1]) (by norm_num), by linarith [t.2.2]⟩⟩

/-- First half `t ↦ γ(t/2)` of a path `γ : Path x y`. -/
def pathFirstHalf (γ : Path x y) : Path x (γ halfI) where
  toContinuousMap := γ.toContinuousMap.comp
    ⟨halfLeft, (continuous_subtype_val.div_const 2).subtype_mk _⟩
  source' := by
    change γ (halfLeft 0) = x
    have h0 : halfLeft 0 = 0 := by ext; simp [halfLeft]
    rw [h0, γ.source]
  target' := rfl

/-- Second half `t ↦ γ((1 + t)/2)` of a path `γ : Path x y`. -/
def pathSecondHalf (γ : Path x y) : Path (γ halfI) y where
  toContinuousMap := γ.toContinuousMap.comp
    ⟨halfRight, (((continuous_const.add continuous_subtype_val).div_const 2).subtype_mk _)⟩
  source' := by
    change γ (halfRight 0) = γ halfI
    congr 1
    ext
    simp [halfRight, halfI]
  target' := by
    change γ (halfRight 1) = y
    have h1 : halfRight 1 = 1 := by ext; simp [halfRight]
    rw [h1, γ.target]

/-- Concatenating the first and second halves of a path recovers the path pointwise. -/
theorem pathFirstHalf_trans_pathSecondHalf (γ : Path x y) :
    (pathFirstHalf γ).trans (pathSecondHalf γ) = γ := by
  ext t
  rw [Path.trans_apply]
  split_ifs with h
  · change γ (halfLeft _) = γ t
    congr 1
    ext
    dsimp [halfLeft]
    ring
  · change γ (halfRight _) = γ t
    congr 1
    ext
    dsimp [halfRight]
    ring

end PathBisect

section SquareHomotopy

variable {X : Type*} [TopologicalSpace X]

private def sqU (τ t : I) : I :=
  ⟨(1 - (τ : ℝ)) * min (2 * (t : ℝ)) 1 + (τ : ℝ) * (t : ℝ), by
    have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
    have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.2.2
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hmin0 : 0 ≤ min (2 * (t : ℝ)) 1 := le_min (by linarith) zero_le_one
    have hmin1 : min (2 * (t : ℝ)) 1 ≤ 1 := min_le_right _ _
    constructor
    · nlinarith
    · nlinarith⟩

private theorem continuous_sqU : Continuous (fun p : I × I => sqU p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun p : I × I => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun p : I × I => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub h1).mul ((continuous_const.mul h2).min continuous_const)).add
    (h1.mul h2)

private def sqS (τ t : I) : I :=
  ⟨(1 - (τ : ℝ)) * max 0 (2 * (t : ℝ) - 1) + (τ : ℝ), by
    have hτ0 : 0 ≤ (τ : ℝ) := τ.2.1
    have hτ1 : 0 ≤ 1 - (τ : ℝ) := sub_nonneg.mpr τ.2.2
    have ht0 : 0 ≤ (t : ℝ) := t.2.1
    have ht1 : (t : ℝ) ≤ 1 := t.2.2
    have hmax0 : 0 ≤ max 0 (2 * (t : ℝ) - 1) := le_max_left _ _
    have hmax1 : max 0 (2 * (t : ℝ) - 1) ≤ 1 := max_le zero_le_one (by linarith)
    constructor
    · nlinarith
    · nlinarith⟩

private theorem continuous_sqS : Continuous (fun p : I × I => sqS p.1 p.2) := by
  refine Continuous.subtype_mk ?_ _
  have h1 : Continuous (fun p : I × I => (p.1 : ℝ)) := continuous_subtype_val.comp continuous_fst
  have h2 : Continuous (fun p : I × I => (p.2 : ℝ)) := continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub h1).mul
    (continuous_const.max ((continuous_const.mul h2).sub continuous_const))).add h1

/-- Left edge `u ↦ F(u, 0)` of a square `F : C(I × I, X)` with `F(0, 0) = z₀`. -/
def squareLeftPath (F : C(I × I, X)) {z₀ : X} (h0 : F (0, 0) = z₀) :
    Path z₀ (F (1, 0)) where
  toFun u := F (u, 0)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
  source' := h0
  target' := rfl

/-- Top edge `s ↦ F(1, s)` of a square `F : C(I × I, X)`. -/
def squareTopPath (F : C(I × I, X)) : Path (F (1, 0)) (F (1, 1)) where
  toFun s := F (1, s)
  continuous_toFun := F.continuous.comp (continuous_const.prodMk continuous_id)
  source' := rfl
  target' := rfl

/-- Right edge `u ↦ F(u, 1)` of a square `F : C(I × I, X)` with `F(0, 1) = z₀`. -/
def squareRightPath (F : C(I × I, X)) {z₀ : X} (h1 : F (0, 1) = z₀) :
    Path z₀ (F (1, 1)) where
  toFun u := F (u, 1)
  continuous_toFun := F.continuous.comp (continuous_id.prodMk continuous_const)
  source' := h1
  target' := rfl

/-- If `F : C(I × I, X)` is constant with value `z₀` along the bottom edge `(0, s)`, then the
concatenation of its left and top edges is endpoint-homotopic to its right edge. -/
theorem homotopic_of_square (F : C(I × I, X)) {z₀ : X} (hbot : ∀ s : I, F (0, s) = z₀) :
    (Path.Homotopic.Quotient.mk (squareLeftPath F (hbot 0))).trans
      (Path.Homotopic.Quotient.mk (squareTopPath F)) =
      Path.Homotopic.Quotient.mk (squareRightPath F (hbot 1)) := by
  rw [← Path.Homotopic.Quotient.mk_trans]
  apply Quotient.sound
  refine ⟨{
    toFun := fun p => F (sqU p.1 p.2, sqS p.1 p.2)
    continuous_toFun := F.continuous.comp (continuous_sqU.prodMk continuous_sqS)
    map_zero_left := fun t => by
      change F (sqU 0 t, sqS 0 t) = ((squareLeftPath F (hbot 0)).trans (squareTopPath F)) t
      rw [Path.trans_apply]
      split_ifs with ht
      · dsimp [squareLeftPath]
        congr 1
        refine Prod.ext ?_ ?_
        · ext
          change (1 - (0 : ℝ)) * min (2 * (t : ℝ)) 1 + (0 : ℝ) * (t : ℝ) = 2 * (t : ℝ)
          rw [min_eq_left (by linarith)]
          ring
        · ext
          change (1 - (0 : ℝ)) * max 0 (2 * (t : ℝ) - 1) + (0 : ℝ) = 0
          rw [max_eq_left (by linarith)]
          ring
      · dsimp [squareTopPath]
        congr 1
        refine Prod.ext ?_ ?_
        · ext
          change (1 - (0 : ℝ)) * min (2 * (t : ℝ)) 1 + (0 : ℝ) * (t : ℝ) = 1
          rw [min_eq_right (by linarith)]
          ring
        · ext
          change (1 - (0 : ℝ)) * max 0 (2 * (t : ℝ) - 1) + (0 : ℝ) = 2 * (t : ℝ) - 1
          rw [max_eq_right (by linarith)]
          ring
    map_one_left := fun t => by
      change F (sqU 1 t, sqS 1 t) = squareRightPath F (hbot 1) t
      dsimp [squareRightPath]
      congr 1
      refine Prod.ext ?_ ?_
      · ext
        change (1 - (1 : ℝ)) * min (2 * (t : ℝ)) 1 + (1 : ℝ) * (t : ℝ) = (t : ℝ)
        ring
      · ext
        change (1 - (1 : ℝ)) * max 0 (2 * (t : ℝ) - 1) + (1 : ℝ) = 1
        ring
    prop' := fun τ x hx => by
      rcases hx with rfl | rfl
      · have hu : sqU τ 0 = 0 := by
          ext
          change (1 - (τ : ℝ)) * min (2 * (0 : ℝ)) 1 + (τ : ℝ) * (0 : ℝ) = 0
          rw [min_eq_left (by norm_num)]
          ring
        simp [hu, hbot]
      · have hu : sqU τ 1 = 1 := by
          ext
          change (1 - (τ : ℝ)) * min (2 * (1 : ℝ)) 1 + (τ : ℝ) * (1 : ℝ) = 1
          rw [min_eq_right (by norm_num)]
          ring
        have hs : sqS τ 1 = 1 := by
          ext
          change (1 - (τ : ℝ)) * max 0 (2 * (1 : ℝ) - 1) + (τ : ℝ) = 1
          rw [max_eq_right (by norm_num)]
          ring
        simp [hu, hs]
  }⟩

/-- Groupoid rearrangement of `homotopic_of_square`: `⟦T⟧ = ⟦L⟧⁻¹ · ⟦R⟧`. -/
theorem topClass_eq_symm_trans_of_square (F : C(I × I, X)) {z₀ : X}
    (hbot : ∀ s : I, F (0, s) = z₀) :
    Path.Homotopic.Quotient.mk (squareTopPath F) =
      (Path.Homotopic.Quotient.mk (squareLeftPath F (hbot 0))).symm.trans
        (Path.Homotopic.Quotient.mk (squareRightPath F (hbot 1))) := by
  rw [← homotopic_of_square F hbot, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.symm_trans, Path.Homotopic.Quotient.refl_trans]

end SquareHomotopy

section PolygonalChains

/-- The real affine segment `[x, y]` lies inside `Ω`. -/
def segMem {E : Type*} [AddCommGroup E] [Module ℝ E] (Ω : Set E) (x y : E) : Prop :=
  ∀ t : I, (1 - (t : ℝ)) • x + (t : ℝ) • y ∈ Ω

/-- The affine segment path in `Ω` from `x` to `y`. -/
def segPath {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}
    (x y : Ω) (h : segMem Ω x.1 y.1) : Path x y where
  toFun t := ⟨(1 - (t : ℝ)) • x.1 + (t : ℝ) • y.1, h t⟩
  continuous_toFun :=
    (((continuous_const.sub continuous_subtype_val).smul continuous_const).add
      (continuous_subtype_val.smul continuous_const)).subtype_mk _
  source' := by ext; simp
  target' := by ext; simp

/-- Every consecutive segment in the polygonal chain `x :: vs ++ [y]` lies inside `Ω`. -/
def ValidSegChain {E : Type*} [AddCommGroup E] [Module ℝ E] (Ω : Set E) :
    Ω → List Ω → Ω → Prop
  | x, [], y => segMem Ω x.1 y.1
  | x, v :: vs, y => segMem Ω x.1 v.1 ∧ ValidSegChain Ω v vs y

/-- Concatenated path-homotopy class of a valid polygonal segment chain in `Ω`. -/
noncomputable def segChainQuot {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set E} : ∀ (x : Ω) (vs : List Ω) (y : Ω),
      ValidSegChain Ω x vs y → Path.Homotopic.Quotient x y
  | x, [], y, h => Path.Homotopic.Quotient.mk (segPath x y h)
  | x, v :: vs, y, h =>
      (Path.Homotopic.Quotient.mk (segPath x v h.1)).trans (segChainQuot v vs y h.2)

/-- Endpoint pairs of the segments in a chain `x :: vs ++ [y]`. -/
def segChainPairs {α : Type*} : α → List α → α → List (α × α)
  | x, [], y => [(x, y)]
  | x, v :: vs, y => (x, v) :: segChainPairs v vs y

theorem validSegChain_append {E : Type*} [AddCommGroup E] [Module ℝ E] {Ω : Set E}
    {x m y : Ω} {vs₁ vs₂ : List Ω}
    (h₁ : ValidSegChain Ω x vs₁ m) (h₂ : ValidSegChain Ω m vs₂ y) :
    ValidSegChain Ω x (vs₁ ++ m :: vs₂) y := by
  induction vs₁ generalizing x with
  | nil => simpa only [List.nil_append, ValidSegChain] using ⟨h₁, h₂⟩
  | cons v vs ih => simpa only [List.cons_append, ValidSegChain] using ⟨h₁.1, ih h₁.2⟩

theorem segChainQuot_append {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Set E}
    {x m y : Ω} {vs₁ vs₂ : List Ω}
    (h₁ : ValidSegChain Ω x vs₁ m) (h₂ : ValidSegChain Ω m vs₂ y) :
    segChainQuot x (vs₁ ++ m :: vs₂) y (validSegChain_append h₁ h₂) =
      (segChainQuot x vs₁ m h₁).trans (segChainQuot m vs₂ y h₂) := by
  induction vs₁ generalizing x with
  | nil =>
    simp only [List.nil_append, segChainQuot]
  | cons v vs ih =>
    simp only [List.cons_append, segChainQuot, ih h₁.2, Path.Homotopic.Quotient.trans_assoc]

end PolygonalChains

end CConvexGromov.Standard.ApsSupports
