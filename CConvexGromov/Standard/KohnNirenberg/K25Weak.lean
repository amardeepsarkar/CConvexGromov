import CConvexGromov.Standard.KohnNirenberg.K25Reflect
import CConvexGromov.Standard.KohnNirenberg.K4Fourier

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# The reflected weak equation (helper for node 18.27.25)

Let `H = {⟨y, e⟩ < b}`, `R = halfReflect e b`, and suppose `∂_e G = F₀ + ∑_j ∂_{v_j} F_j` weakly on
`H` (`v_j ⊥ e`), with `G` and the `F_j` vanishing on `{⟨y, e⟩ > b}`.

* `weak_identity_odd`: the equation holds against every `ψ ∈ C_c^∞(ℝ^N)` vanishing on `∂H`, with
 `F₀` replaced by `1_H F₀` (cut off by `η((⟨y,e⟩ - b)/τ)` and let `τ → 0`).
* `weak_identity_reflected`: `∂_e Gᵉ = F̃₀ + ∑_j ∂_{v_j} F̃_j` weakly on all of `ℝ^N`, with
 `Gᵉ = G + G ∘ R`, `F̃₀ = 1_H F₀ - (1_H F₀) ∘ R`, `F̃_j = F_j - F_j ∘ R` (test with
 `ψ = φ - φ ∘ R`).
* `identity_schwartz_of_compactSupport`: such an identity extends from `C_c^∞` to Schwartz test
 functions.
-/

namespace CConvexGromov.Standard.KohnNirenberg

open CConvexGromov MeasureTheory FourierTransform Filter Topology
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap LineDeriv

variable {n : ℕ}

lemma k25_measurableSet_slab (e : Cn n) {A : Set ℝ} (hA : MeasurableSet A) :
    MeasurableSet (slab e A) :=
  (by fun_prop : Measurable fun y : Cn n => inner ℝ y e) hA

lemma measurableSet_slab_Iio (e : Cn n) (b : ℝ) : MeasurableSet (slab e (Set.Iio b)) :=
  k25_measurableSet_slab e measurableSet_Iio

/-- `1_H w` as an element of `L²`. -/
noncomputable def slabIndL2 (e : Cn n) (b : ℝ) (w : L2Fn n) : L2Fn n :=
  ((Lp.memLp w).indicator (measurableSet_slab_Iio e b)).toLp _

lemma coeFn_slabIndL2 (e : Cn n) (b : ℝ) (w : L2Fn n) :
    ((slabIndL2 e b w : L2Fn n) : Cn n → ℂ) =ᵐ[volume]
      (slab e (Set.Iio b)).indicator (w : Cn n → ℂ) :=
  MemLp.coeFn_toLp _

lemma norm_slabIndL2_le (e : Cn n) (b : ℝ) (w : L2Fn n) : ‖slabIndL2 e b w‖ ≤ ‖w‖ := by
  rw [slabIndL2, Lp.norm_toLp, Lp.norm_def]
  exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top w) (eLpNorm_indicator_le _ (measurableSet_slab_Iio e b))

lemma integral_l2_add_mul (u w : L2Fn n) {f : Cn n → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    ∫ x, ((u + w : L2Fn n) : Cn n → ℂ) x * f x =
      (∫ x, (u : Cn n → ℂ) x * f x) + ∫ x, (w : Cn n → ℂ) x * f x := by
  rw [← integral_add (integrable_l2Fn_mul_compactSupport u hf hfc)
    (integrable_l2Fn_mul_compactSupport w hf hfc)]
  refine integral_congr_ae ((Lp.coeFn_add u w).mono fun x hx => ?_)
  simp only [hx, Pi.add_apply, add_mul]

lemma integral_l2_sub_mul (u w : L2Fn n) {f : Cn n → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) :
    ∫ x, ((u - w : L2Fn n) : Cn n → ℂ) x * f x =
      (∫ x, (u : Cn n → ℂ) x * f x) - ∫ x, (w : Cn n → ℂ) x * f x := by
  rw [← integral_sub (integrable_l2Fn_mul_compactSupport u hf hfc)
    (integrable_l2Fn_mul_compactSupport w hf hfc)]
  refine integral_congr_ae ((Lp.coeFn_sub u w).mono fun x hx => ?_)
  simp only [hx, Pi.sub_apply, sub_mul]

lemma integral_mul_add_fun (u : L2Fn n) {f g : Cn n → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ x, (u : Cn n → ℂ) x * (f x + g x) =
      (∫ x, (u : Cn n → ℂ) x * f x) + ∫ x, (u : Cn n → ℂ) x * g x := by
  rw [← integral_add (integrable_l2Fn_mul_compactSupport u hf hfc)
    (integrable_l2Fn_mul_compactSupport u hg hgc)]
  congr 1
  ext x
  ring

lemma integral_mul_sub_fun (u : L2Fn n) {f g : Cn n → ℂ} (hf : Continuous f)
    (hfc : HasCompactSupport f) (hg : Continuous g) (hgc : HasCompactSupport g) :
    ∫ x, (u : Cn n → ℂ) x * (f x - g x) =
      (∫ x, (u : Cn n → ℂ) x * f x) - ∫ x, (u : Cn n → ℂ) x * g x := by
  rw [← integral_sub (integrable_l2Fn_mul_compactSupport u hf hfc)
    (integrable_l2Fn_mul_compactSupport u hg hgc)]
  congr 1
  ext x
  ring

lemma integral_compL2_halfReflect_mul {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) (u : L2Fn n)
    (f : Cn n → ℂ) :
    ∫ x, ((compL2 (halfReflect e b) u : L2Fn n) : Cn n → ℂ) x * f x =
      ∫ x, (u : Cn n → ℂ) x * f (halfReflect e b x) := by
  have h1 : (fun x => ((compL2 (halfReflect e b) u : L2Fn n) : Cn n → ℂ) x * f x) =ᵐ[volume]
      fun x => (u : Cn n → ℂ) (halfReflect e b x) * f x :=
    (coeFn_compL2_halfReflect he b u).mono fun x hx => by simp only [hx, Function.comp_apply]
  rw [integral_congr_ae h1,
    ← integral_comp_halfReflect he b (fun x => (u : Cn n → ℂ) x * f (halfReflect e b x))]
  congr 1
  ext x
  rw [halfReflect_halfReflect he]

lemma fderiv_comp_halfReflect {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) {φ : Cn n → ℂ}
    (hφ : Differentiable ℝ φ) (y w : Cn n) :
    fderiv ℝ (fun x => φ (halfReflect e b x)) y w =
      fderiv ℝ φ (halfReflect e b y) (reflLin e w) := by
  have hR : HasFDerivAt (halfReflect e b)
      ((reflLin e).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n) y := by
    have := (((reflLin e).toContinuousLinearEquiv : Cn n →L[ℝ] Cn n).hasFDerivAt
      (x := y)).add_const ((2 * b) • e)
    convert this using 1
    funext x
    simp [halfReflect_eq he]
  have h := ((hφ (halfReflect e b y)).hasFDerivAt.comp y hR).fderiv
  change fderiv ℝ (φ ∘ halfReflect e b) y w = _
  rw [h]
  rfl

/-! ### The cutoff `η` in the normal direction -/

/-- `η(t) = 1` for `t ≤ -2` and `η(t) = 0` for `t ≥ -1`. -/
noncomputable def k25eta (t : ℝ) : ℝ := Real.smoothTransition (-t - 1)

lemma k25eta_contDiff : ContDiff ℝ ∞ k25eta :=
  (Real.smoothTransition.contDiff (n := ⊤)).comp (contDiff_neg.sub contDiff_const)

lemma k25eta_eq_one {t : ℝ} (ht : t ≤ -2) : k25eta t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

lemma k25eta_eq_zero {t : ℝ} (ht : -1 ≤ t) : k25eta t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

lemma k25eta_nonneg (t : ℝ) : 0 ≤ k25eta t := Real.smoothTransition.nonneg _

lemma k25eta_le_one (t : ℝ) : k25eta t ≤ 1 := Real.smoothTransition.le_one _

lemma deriv_k25eta_eq_zero {t : ℝ} (ht : t < -2 ∨ -1 < t) : deriv k25eta t = 0 := by
  rcases ht with ht | ht
  · have h : k25eta =ᶠ[𝓝 t] fun _ => 1 :=
      (eventually_lt_nhds ht).mono fun x hx => k25eta_eq_one hx.le
    rw [h.deriv_eq, deriv_const]
  · have h : k25eta =ᶠ[𝓝 t] fun _ => 0 :=
      (eventually_gt_nhds ht).mono fun x hx => k25eta_eq_zero hx.le
    rw [h.deriv_eq, deriv_const]

lemma deriv_k25eta_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ t, |deriv k25eta t| ≤ M := by
  have hc : Continuous (deriv k25eta) := k25eta_contDiff.continuous_deriv (by simp)
  have hcs : HasCompactSupport (deriv k25eta) := by
    refine HasCompactSupport.intro (isCompact_Icc (a := (-2 : ℝ)) (b := -1)) fun t ht => ?_
    apply deriv_k25eta_eq_zero
    simp only [Set.mem_Icc, not_and_or, not_le] at ht
    exact ht
  obtain ⟨M, hM⟩ := hc.bounded_above_of_compact_support hcs
  exact ⟨M, (norm_nonneg _).trans (hM 0), fun t => by simpa [Real.norm_eq_abs] using hM t⟩

/-- A function vanishing a.e. on `{⟨y,e⟩ > b}` vanishes a.e. on `{⟨y,e⟩ ≥ b}`. -/
lemma ae_eq_zero_of_ge {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) {u : Cn n → ℂ}
    (hu : u =ᵐ[volume.restrict (slab e (Set.Ioi b))] 0) :
    ∀ᵐ y ∂volume, b ≤ inner ℝ y e → u y = 0 := by
  have h1 := (ae_restrict_iff' (k25_measurableSet_slab e (measurableSet_Ioi (a := b)))).1 hu
  have h2 : ∀ᵐ y ∂volume, y ∉ {y : Cn n | inner ℝ y e = b} :=
    measure_eq_zero_iff_ae_notMem.1 (volume_hyperplane he b)
  filter_upwards [h1, h2] with y hy1 hy2 hb
  have hlt : b < inner ℝ y e := lt_of_le_of_ne hb fun h => hy2 h.symm
  exact hy1 hlt

/-- The weak equation tested with a function vanishing on the hyperplane `∂H`. -/
theorem weak_identity_odd {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) {m : ℕ} (v : Fin m → Cn n)
    (hv : ∀ j, inner ℝ (v j) e = 0) (G F₀ : L2Fn n) (F : Fin m → L2Fn n)
    (hG : (G : Cn n → ℂ) =ᵐ[volume.restrict (slab e (Set.Ioi b))] 0)
    (hF : ∀ j, ((F j : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (slab e (Set.Ioi b))] 0)
    (heq : ∀ φ : Cn n → ℂ, IsTestFn (slab e (Set.Iio b)) φ →
      ∫ x, (G : Cn n → ℂ) x * fderiv ℝ φ x e =
        -(∫ x, (F₀ : Cn n → ℂ) x * φ x) +
          ∑ j, ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x (v j))
    (ψ : Cn n → ℂ) (hψ : ContDiff ℝ ∞ ψ) (hψc : HasCompactSupport ψ)
    (hψ0 : ∀ y, inner ℝ y e = b → ψ y = 0) :
    ∫ x, (G : Cn n → ℂ) x * fderiv ℝ ψ x e =
      -(∫ x, ((slabIndL2 e b F₀ : L2Fn n) : Cn n → ℂ) x * ψ x) +
        ∑ j, ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ ψ x (v j) := by
  -- the functional `ℓ y = ⟨y, e⟩`
  set ℓ : Cn n →L[ℝ] ℝ := innerSL ℝ e with hℓ
  have hℓy : ∀ y, ℓ y = inner ℝ y e := fun y => by
    rw [hℓ, innerSL_apply_apply, real_inner_comm]
  have hℓe : ℓ e = 1 := by rw [hℓy]; exact k25_inner_self he
  have hℓv : ∀ j, ℓ (v j) = 0 := fun j => by rw [hℓy]; exact hv j
  have hG' := ae_eq_zero_of_ge he b hG
  have hF' := fun j => ae_eq_zero_of_ge he b (hF j)
  obtain ⟨M, hM0, hM⟩ := deriv_k25eta_bound
  obtain ⟨L, hL⟩ : ∃ L, ∀ y, ‖fderiv ℝ ψ y‖ ≤ L :=
    (hψ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hψc.fderiv ℝ)
  have hL0 : 0 ≤ L := (norm_nonneg _).trans (hL 0)
  have hψd : Differentiable ℝ ψ := hψ.differentiable (by simp)
  -- `ψ` vanishes on the hyperplane, hence `|ψ(y)| ≤ L |⟨y,e⟩ - b|`
  have hψlip : ∀ y, ‖ψ y‖ ≤ L * |ℓ y - b| := by
    intro y
    set z := y - (ℓ y - b) • e with hz
    have hzb : inner ℝ z e = b := by
      rw [hz, inner_sub_left, inner_smul_left, k25_inner_self he, ← hℓy]
      simp
    have h1 := convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun x _ => hψd x)
      (fun x _ => hL x) (Set.mem_univ z) (Set.mem_univ y)
    rw [hψ0 z hzb, sub_zero] at h1
    have h2 : y - z = (ℓ y - b) • e := by rw [hz]; abel
    rw [h2, norm_smul, he, mul_one, Real.norm_eq_abs] at h1
    exact h1
  -- the cutoffs `Θ_k(y) = η((k+1)(⟨y,e⟩ - b))`
  let c : ℕ → ℝ := fun k => (k : ℝ) + 1
  have hc0 : ∀ k, 0 < c k := fun k => by positivity
  let Θ : ℕ → Cn n → ℂ := fun k y => ((k25eta (c k * (ℓ y - b)) : ℝ) : ℂ)
  have hΘs : ∀ k, ContDiff ℝ ∞ (Θ k) := fun k =>
    Complex.ofRealCLM.contDiff.comp
      (k25eta_contDiff.comp (contDiff_const.mul (ℓ.contDiff.sub contDiff_const)))
  have hΘfd : ∀ k y w, fderiv ℝ (Θ k) y w =
      ((deriv k25eta (c k * (ℓ y - b)) * (c k * ℓ w) : ℝ) : ℂ) := by
    intro k y w
    have h1 : HasDerivAt k25eta (deriv k25eta (c k * (ℓ y - b))) (c k * (ℓ y - b)) :=
      ((k25eta_contDiff.differentiable (by simp)) _).hasDerivAt
    have h2 : HasFDerivAt (fun y : Cn n => c k * (ℓ y - b)) (c k • ℓ) y :=
      (ℓ.hasFDerivAt.sub_const b).const_mul (c k)
    have h3 := (Complex.ofRealCLM.hasFDerivAt (x := k25eta (c k * (ℓ y - b)))).comp y
      (h1.comp_hasFDerivAt y h2)
    rw [show Θ k = Complex.ofRealCLM ∘ (k25eta ∘ fun y : Cn n => c k * (ℓ y - b)) from rfl,
      h3.fderiv]
    simp [smul_eq_mul]
  have hΘ1 : ∀ k y, ‖Θ k y‖ ≤ 1 := fun k y => by
    simp only [Θ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (k25eta_nonneg _)]
    exact k25eta_le_one _
  let ind : Cn n → ℂ := fun y => if inner ℝ y e < b then 1 else 0
  have hev : ∀ y, ∀ᶠ k in atTop, Θ k y = ind y ∧ deriv k25eta (c k * (ℓ y - b)) = 0 := by
    intro y
    by_cases hy : inner ℝ y e < b
    · have hd : 0 < b - ℓ y := by rw [hℓy]; linarith
      obtain ⟨N, hN⟩ := exists_nat_gt (2 / (b - ℓ y))
      filter_upwards [eventually_ge_atTop N] with k hk
      have hk' : 2 / (b - ℓ y) < c k := by
        have : (N : ℝ) ≤ k := by exact_mod_cast hk
        simp only [c]
        linarith
      have ht : c k * (ℓ y - b) < -2 := by
        rw [div_lt_iff₀ hd] at hk'
        nlinarith
      refine ⟨?_, deriv_k25eta_eq_zero (Or.inl ht)⟩
      simp only [Θ, ind, if_pos hy, k25eta_eq_one ht.le, Complex.ofReal_one]
    · refine Filter.Eventually.of_forall fun k => ?_
      have h0 : 0 ≤ ℓ y - b := by rw [hℓy]; linarith [not_lt.1 hy]
      have ht : -1 < c k * (ℓ y - b) := by nlinarith [hc0 k]
      refine ⟨?_, deriv_k25eta_eq_zero (Or.inr ht)⟩
      simp only [Θ, ind, if_neg hy, k25eta_eq_zero ht.le, Complex.ofReal_zero]
  -- the error term `ψ ∂_e Θ_k` is bounded uniformly in `k`
  have hstrip : ∀ k y, ‖ψ y * fderiv ℝ (Θ k) y e‖ ≤ 2 * L * M := by
    intro k y
    rw [hΘfd, hℓe, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (hc0 k)]
    by_cases ht : c k * (ℓ y - b) < -2 ∨ -1 < c k * (ℓ y - b)
    · rw [deriv_k25eta_eq_zero ht, abs_zero, zero_mul, mul_zero]
      positivity
    · simp only [not_or, not_lt] at ht
      have h1 : |ℓ y - b| * c k ≤ 2 := by
        have h2 : |c k * (ℓ y - b)| ≤ 2 := abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
        rw [abs_mul, abs_of_pos (hc0 k)] at h2
        linarith
      calc ‖ψ y‖ * (|deriv k25eta (c k * (ℓ y - b))| * c k)
          ≤ (L * |ℓ y - b|) * (M * c k) := by
            gcongr
            · exact hψlip y
            · exact hM _
        _ = L * M * (|ℓ y - b| * c k) := by ring
        _ ≤ L * M * 2 := by gcongr
        _ = 2 * L * M := by ring
  -- the test functions `Θ_k ψ`
  let φ : ℕ → Cn n → ℂ := fun k y => Θ k y * ψ y
  have hφs : ∀ k, ContDiff ℝ ∞ (φ k) := fun k => (hΘs k).mul hψ
  have hφfd : ∀ k y w, fderiv ℝ (φ k) y w =
      Θ k y * fderiv ℝ ψ y w + ψ y * fderiv ℝ (Θ k) y w := fun k y w => by
    have e' := fderiv_fun_mul (𝕜 := ℝ)
      (((hΘs k).differentiable (by simp)).differentiableAt (x := y)) (hψd y)
    change fderiv ℝ (fun y => Θ k y * ψ y) y w = _
    rw [e']
    simp [smul_eq_mul]
  have hφtest : ∀ k, IsTestFn (slab e (Set.Iio b)) (φ k) := by
    intro k
    refine ⟨hφs k, hψc.mul_left, ?_⟩
    have hsupp : Function.support (φ k) ⊆ {y | ℓ y ≤ b - 1 / c k} := by
      intro y hy
      by_contra hcon
      simp only [Set.mem_setOf_eq, not_le] at hcon
      apply hy
      have hck : c k * (1 / c k) = 1 := by rw [mul_one_div, div_self (hc0 k).ne']
      have ht : -1 ≤ c k * (ℓ y - b) := by nlinarith [hc0 k]
      simp only [φ, Θ, k25eta_eq_zero ht, Complex.ofReal_zero, zero_mul]
    refine (closure_minimal hsupp (isClosed_le ℓ.continuous continuous_const)).trans ?_
    intro y hy
    simp only [Set.mem_setOf_eq] at hy
    show inner ℝ y e < b
    rw [← hℓy]
    have : 0 < 1 / c k := by have := hc0 k; positivity
    linarith
  have key : ∀ k, ∫ x, (G : Cn n → ℂ) x * fderiv ℝ (φ k) x e =
      -(∫ x, (F₀ : Cn n → ℂ) x * φ k x) +
        ∑ j, ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ (φ k) x (v j) :=
    fun k => heq (φ k) (hφtest k)
  have hcd : ∀ w, Continuous (fun y => fderiv ℝ ψ y w) := fun w =>
    (hψ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcdc : ∀ w, HasCompactSupport (fun y => fderiv ℝ ψ y w) := fun w =>
    hψc.fderiv_apply (𝕜 := ℝ) w
  -- the `G` term
  have hint_K : IntegrableOn (G : Cn n → ℂ) (tsupport ψ) volume :=
    ((Lp.memLp G).locallyIntegrable (by norm_num)).integrableOn_isCompact hψc
  have T_G : Tendsto (fun k => ∫ x, (G : Cn n → ℂ) x * fderiv ℝ (φ k) x e) atTop
      (𝓝 (∫ x, (G : Cn n → ℂ) x * (ind x * fderiv ℝ ψ x e))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖(G : Cn n → ℂ) y‖ * ‖fderiv ℝ ψ y e‖ +
        (tsupport ψ).indicator (fun y => 2 * L * M * ‖(G : Cn n → ℂ) y‖) y)
      (fun k => ?_) ?_ (fun k => ?_) ?_
    · exact (Lp.aestronglyMeasurable G).mul
        ((((hφs k).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
    · refine Integrable.add ?_ ?_
      · exact (integrable_l2Fn_mul_compactSupport G (hcd e) (hcdc e)).norm.congr
          (Filter.Eventually.of_forall fun y => norm_mul _ _)
      · exact IntegrableOn.integrable_indicator
          (f := fun y => 2 * L * M * ‖(G : Cn n → ℂ) y‖) (hint_K.norm.const_mul (2 * L * M))
          (isClosed_tsupport ψ).measurableSet
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [hφfd, norm_mul]
      have hΘψ : ‖Θ k y * fderiv ℝ ψ y e‖ ≤ ‖fderiv ℝ ψ y e‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hΘ1 k y)
      by_cases hy : y ∈ tsupport ψ
      · rw [Set.indicator_of_mem hy]
        calc ‖(G : Cn n → ℂ) y‖ * ‖Θ k y * fderiv ℝ ψ y e + ψ y * fderiv ℝ (Θ k) y e‖
            ≤ ‖(G : Cn n → ℂ) y‖ * (‖fderiv ℝ ψ y e‖ + 2 * L * M) := by
              gcongr
              exact (norm_add_le _ _).trans (add_le_add hΘψ (hstrip k y))
          _ = _ := by ring
      · have hψy : ψ y = 0 := image_eq_zero_of_notMem_tsupport hy
        rw [Set.indicator_of_notMem hy, hψy, zero_mul, add_zero, add_zero]
        gcongr
    · refine Filter.Eventually.of_forall fun y => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev y] with k hk
      rw [hφfd, hΘfd, hk.1, hk.2]
      simp
  have hlimG : ∫ x, (G : Cn n → ℂ) x * (ind x * fderiv ℝ ψ x e) =
      ∫ x, (G : Cn n → ℂ) x * fderiv ℝ ψ x e := by
    refine integral_congr_ae (hG'.mono fun y hy => ?_)
    by_cases h : inner ℝ y e < b
    · simp only [ind, if_pos h, one_mul]
    · simp only [ind, if_neg h, hy (not_lt.1 h), zero_mul]
  rw [hlimG] at T_G
  -- the `F₀` term
  have T_F₀ : Tendsto (fun k => ∫ x, (F₀ : Cn n → ℂ) x * φ k x) atTop
      (𝓝 (∫ x, (F₀ : Cn n → ℂ) x * (ind x * ψ x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun y => ‖(F₀ : Cn n → ℂ) y‖ * ‖ψ y‖) (fun k => ?_) ?_ (fun k => ?_) ?_
    · exact (Lp.aestronglyMeasurable F₀).mul (hφs k).continuous.aestronglyMeasurable
    · exact (integrable_l2Fn_mul_compactSupport F₀ hψ.continuous hψc).norm.congr
        (Filter.Eventually.of_forall fun y => norm_mul _ _)
    · refine Filter.Eventually.of_forall fun y => ?_
      simp only [φ, norm_mul]
      gcongr
      exact mul_le_of_le_one_left (norm_nonneg _) (hΘ1 k y)
    · refine Filter.Eventually.of_forall fun y => ?_
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hev y] with k hk
      simp only [φ, hk.1]
  have hlimF₀ : ∫ x, (F₀ : Cn n → ℂ) x * (ind x * ψ x) =
      ∫ x, ((slabIndL2 e b F₀ : L2Fn n) : Cn n → ℂ) x * ψ x := by
    refine integral_congr_ae ((coeFn_slabIndL2 e b F₀).mono fun y hy => ?_)
    simp only [hy]
    by_cases h : inner ℝ y e < b
    · have hm : y ∈ slab e (Set.Iio b) := h
      simp only [ind, if_pos h, Set.indicator_of_mem hm, one_mul]
    · have hm : y ∉ slab e (Set.Iio b) := h
      simp only [ind, if_neg h, Set.indicator_of_notMem hm, zero_mul, mul_zero]
  rw [hlimF₀] at T_F₀
  -- the tangential terms
  have T_F : ∀ j, Tendsto
      (fun k => ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ (φ k) x (v j)) atTop
      (𝓝 (∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ ψ x (v j))) := by
    intro j
    have hφv : ∀ k y, fderiv ℝ (φ k) y (v j) = Θ k y * fderiv ℝ ψ y (v j) := fun k y => by
      rw [hφfd, hΘfd, hℓv j]
      simp
    have T : Tendsto
        (fun k => ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ (φ k) x (v j)) atTop
        (𝓝 (∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * (ind x * fderiv ℝ ψ x (v j)))) := by
      refine tendsto_integral_of_dominated_convergence
        (fun y => ‖((F j : L2Fn n) : Cn n → ℂ) y‖ * ‖fderiv ℝ ψ y (v j)‖)
        (fun k => ?_) ?_ (fun k => ?_) ?_
      · exact (Lp.aestronglyMeasurable _).mul
          ((((hφs k).continuous_fderiv (by simp)).clm_apply
            continuous_const).aestronglyMeasurable)
      · exact (integrable_l2Fn_mul_compactSupport _ (hcd _) (hcdc _)).norm.congr
          (Filter.Eventually.of_forall fun y => norm_mul _ _)
      · refine Filter.Eventually.of_forall fun y => ?_
        rw [hφv, norm_mul, norm_mul]
        gcongr
        exact mul_le_of_le_one_left (norm_nonneg _) (hΘ1 k y)
      · refine Filter.Eventually.of_forall fun y => ?_
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hev y] with k hk
        rw [hφv, hk.1]
    have hlim : ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * (ind x * fderiv ℝ ψ x (v j)) =
        ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ ψ x (v j) := by
      refine integral_congr_ae ((hF' j).mono fun y hy => ?_)
      by_cases h : inner ℝ y e < b
      · simp only [ind, if_pos h, one_mul]
      · simp only [ind, if_neg h, hy (not_lt.1 h), zero_mul]
    rwa [hlim] at T
  exact tendsto_nhds_unique (T_G.congr key)
    (T_F₀.neg.add (tendsto_finset_sum _ fun j _ => T_F j))

/-- The reflected equation `∂_e Gᵉ = F̃₀ + ∑_j ∂_{v_j} F̃_j`, tested with `C_c^∞` functions. -/
theorem weak_identity_reflected {e : Cn n} (he : ‖e‖ = 1) (b : ℝ) {m : ℕ} (v : Fin m → Cn n)
    (hv : ∀ j, inner ℝ (v j) e = 0) (G F₀ : L2Fn n) (F : Fin m → L2Fn n)
    (hG : (G : Cn n → ℂ) =ᵐ[volume.restrict (slab e (Set.Ioi b))] 0)
    (hF : ∀ j, ((F j : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (slab e (Set.Ioi b))] 0)
    (heq : ∀ φ : Cn n → ℂ, IsTestFn (slab e (Set.Iio b)) φ →
      ∫ x, (G : Cn n → ℂ) x * fderiv ℝ φ x e =
        -(∫ x, (F₀ : Cn n → ℂ) x * φ x) +
          ∑ j, ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x (v j))
    (φ : Cn n → ℂ) (hφ : ContDiff ℝ ∞ φ) (hφc : HasCompactSupport φ) :
    ∫ x, ((G + compL2 (halfReflect e b) G : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x e =
      -(∫ x, ((slabIndL2 e b F₀ - compL2 (halfReflect e b) (slabIndL2 e b F₀) : L2Fn n) :
          Cn n → ℂ) x * φ x) +
        ∑ j, ∫ x, ((F j - compL2 (halfReflect e b) (F j) : L2Fn n) : Cn n → ℂ) x *
          fderiv ℝ φ x (v j) := by
  set R := halfReflect e b with hR
  set ψ : Cn n → ℂ := fun y => φ y - φ (R y) with hψdef
  have hφd : Differentiable ℝ φ := hφ.differentiable (by simp)
  have hφR : ContDiff ℝ ∞ (fun y => φ (R y)) := hφ.comp (contDiff_halfReflect e b)
  have hφRc : HasCompactSupport (fun y => φ (R y)) := hφc.comp_homeomorph (halfReflectHomeo he b)
  have hψ : ContDiff ℝ ∞ ψ := hφ.sub hφR
  have hψc : HasCompactSupport ψ := hφc.sub hφRc
  have hψ0 : ∀ y, inner ℝ y e = b → ψ y = 0 := fun y hy => by
    simp only [ψ, R, halfReflect_of_inner_eq b hy, sub_self]
  have hdψ : ∀ y w, fderiv ℝ ψ y w = fderiv ℝ φ y w - fderiv ℝ φ (R y) (reflLin e w) := by
    intro y w
    have h1 := fderiv_sub (𝕜 := ℝ) (hφd y) ((hφR.differentiable (by simp)) y)
    have h2 : fderiv ℝ ψ y = fderiv ℝ φ y - fderiv ℝ (fun y => φ (R y)) y := h1
    rw [h2, ContinuousLinearMap.sub_apply, fderiv_comp_halfReflect he b hφd]
  have hodd := weak_identity_odd he b v hv G F₀ F hG hF heq ψ hψ hψc hψ0
  have hcd : ∀ w, Continuous (fun y => fderiv ℝ φ y w) := fun w =>
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcdc : ∀ w, HasCompactSupport (fun y => fderiv ℝ φ y w) := fun w =>
    hφc.fderiv_apply (𝕜 := ℝ) w
  have hcdR : ∀ w, Continuous (fun y => fderiv ℝ φ (R y) w) := fun w =>
    (hcd w).comp (continuous_halfReflect e b)
  have hcdRc : ∀ w, HasCompactSupport (fun y => fderiv ℝ φ (R y) w) := fun w =>
    (hcdc w).comp_homeomorph (halfReflectHomeo he b)
  have e1 : ∫ x, (G : Cn n → ℂ) x * fderiv ℝ ψ x e =
      (∫ x, (G : Cn n → ℂ) x * fderiv ℝ φ x e) +
        ∫ x, (G : Cn n → ℂ) x * fderiv ℝ φ (R x) e := by
    have : ∀ x, fderiv ℝ ψ x e = fderiv ℝ φ x e + fderiv ℝ φ (R x) e := fun x => by
      rw [hdψ, reflLin_e he, map_neg, sub_neg_eq_add]
    simp_rw [this]
    exact integral_mul_add_fun G (hcd e) (hcdc e) (hcdR e) (hcdRc e)
  have e2 : ∫ x, ((slabIndL2 e b F₀ : L2Fn n) : Cn n → ℂ) x * ψ x =
      (∫ x, ((slabIndL2 e b F₀ : L2Fn n) : Cn n → ℂ) x * φ x) -
        ∫ x, ((slabIndL2 e b F₀ : L2Fn n) : Cn n → ℂ) x * φ (R x) :=
    integral_mul_sub_fun _ hφ.continuous hφc hφR.continuous hφRc
  have e3 : ∀ j, ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ ψ x (v j) =
      (∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x (v j)) -
        ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ (R x) (v j) := fun j => by
    have : ∀ x, fderiv ℝ ψ x (v j) = fderiv ℝ φ x (v j) - fderiv ℝ φ (R x) (v j) := fun x => by
      rw [hdψ, reflLin_of_perp he (hv j)]
    simp_rw [this]
    exact integral_mul_sub_fun _ (hcd _) (hcdc _) (hcdR _) (hcdRc _)
  have lhs : ∫ x, ((G + compL2 R G : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x e =
      (∫ x, (G : Cn n → ℂ) x * fderiv ℝ φ x e) +
        ∫ x, (G : Cn n → ℂ) x * fderiv ℝ φ (R x) e := by
    rw [integral_l2_add_mul G _ (hcd e) (hcdc e), integral_compL2_halfReflect_mul he b]
  have rhs0 : ∫ x, ((slabIndL2 e b F₀ - compL2 R (slabIndL2 e b F₀) : L2Fn n) : Cn n → ℂ) x *
      φ x = (∫ x, ((slabIndL2 e b F₀ : L2Fn n) : Cn n → ℂ) x * φ x) -
        ∫ x, ((slabIndL2 e b F₀ : L2Fn n) : Cn n → ℂ) x * φ (R x) := by
    rw [integral_l2_sub_mul _ _ hφ.continuous hφc, integral_compL2_halfReflect_mul he b]
  have rhsj : ∀ j, ∫ x, ((F j - compL2 R (F j) : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x (v j) =
      (∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x (v j)) -
        ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ (R x) (v j) := fun j => by
    rw [integral_l2_sub_mul _ _ (hcd _) (hcdc _), integral_compL2_halfReflect_mul he b]
  rw [lhs, rhs0, Finset.sum_congr rfl fun j _ => rhsj j, ← e1, hodd, e2,
    Finset.sum_congr rfl fun j _ => e3 j]

/-- An identity `∫ U ∂_e φ = -∫ F₀ φ + ∑_j ∫ F_j ∂_{v_j} φ` between `L²` functions extends from
`C_c^∞` to Schwartz test functions. -/
theorem identity_schwartz_of_compactSupport {e : Cn n} {m : ℕ} (v : Fin m → Cn n)
    (U F₀ : L2Fn n) (F : Fin m → L2Fn n)
    (h : ∀ φ : Cn n → ℂ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∫ x, (U : Cn n → ℂ) x * fderiv ℝ φ x e =
        -(∫ x, (F₀ : Cn n → ℂ) x * φ x) +
          ∑ j, ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ φ x (v j))
    (g : 𝓢(Cn n, ℂ)) :
    ∫ x, (U : Cn n → ℂ) x * fderiv ℝ g x e =
      -(∫ x, (F₀ : Cn n → ℂ) x * g x) +
        ∑ j, ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ g x (v j) := by
  let θ : ContDiffBump (0 : Cn n) := ⟨1, 2, one_pos, one_lt_two⟩
  let Θ : Cn n → ℂ := fun y => ((θ y : ℝ) : ℂ)
  have hΘ : ContDiff ℝ ∞ Θ := Complex.ofRealCLM.contDiff.comp θ.contDiff
  have hΘc : HasCompactSupport Θ :=
    θ.hasCompactSupport.comp_left (g := fun r : ℝ => (r : ℂ)) Complex.ofReal_zero
  obtain ⟨C, hC⟩ : ∃ C, ∀ y, ‖fderiv ℝ Θ y‖ ≤ C :=
    (hΘ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hΘc.fderiv ℝ)
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let r : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
  have hr0 : ∀ k, 0 < r k := fun k => by positivity
  have hr1 : ∀ k, r k ≤ 1 := fun k => by
    simp only [r]
    rw [div_le_one (by positivity)]
    have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    linarith
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let c : ℕ → Cn n → ℂ := fun k x => Θ (r k • x)
  have hc : ∀ k, ContDiff ℝ ∞ (c k) := fun k => hΘ.comp (contDiff_const_smul (r k))
  have hc1 : ∀ k x, ‖c k x‖ ≤ 1 := fun k x => by
    simp only [c, Θ, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg θ.nonneg]
    exact θ.le_one
  have hcsupp : ∀ k, HasCompactSupport (c k) := fun k => by
    refine HasCompactSupport.intro (isCompact_closedBall (0 : Cn n) (2 / r k)) fun x hx => ?_
    simp only [c, Θ]
    rw [θ.zero_of_le_dist, Complex.ofReal_zero]
    rw [Metric.mem_closedBall, dist_zero_right, not_le, div_lt_iff₀ (hr0 k)] at hx
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k), mul_comm]
    exact hx.le
  have hcfd : ∀ k x (a : Cn n), fderiv ℝ (c k) x a = r k • fderiv ℝ Θ (r k • x) a :=
    fun k x a => by
    have h1 : HasFDerivAt Θ (fderiv ℝ Θ (r k • x)) (r k • x) :=
      ((hΘ.differentiable (by simp)).differentiableAt).hasFDerivAt
    have h2 : HasFDerivAt (fun x : Cn n => r k • x) (r k • ContinuousLinearMap.id ℝ (Cn n)) x :=
      (hasFDerivAt_id x).const_smul (r k)
    have h3 := (h1.comp x h2).fderiv
    rw [show c k = Θ ∘ fun x : Cn n => r k • x from rfl, h3]
    simp
  have hcfd_le : ∀ k x (a : Cn n), ‖fderiv ℝ (c k) x a‖ ≤ r k * (C * ‖a‖) := fun k x a => by
    rw [hcfd, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
    exact mul_le_mul_of_nonneg_left
      (((fderiv ℝ Θ (r k • x)).le_opNorm a).trans
        (mul_le_mul_of_nonneg_right (hC _) (norm_nonneg a))) (hr0 k).le
  have hc_lim : ∀ x, Tendsto (fun k => c k x) atTop (𝓝 1) := fun x => by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop ⌈‖x‖⌉₊] with k hk
    simp only [c, Θ]
    rw [θ.one_of_mem_closedBall, Complex.ofReal_one]
    rw [Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (hr0 k)]
    change 1 / ((k : ℝ) + 1) * ‖x‖ ≤ 1
    rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one]
    have : ‖x‖ ≤ (k : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hk)
    linarith
  have hcfd_lim : ∀ x (a : Cn n), Tendsto (fun k => fderiv ℝ (c k) x a) atTop (𝓝 0) :=
    fun x a => by
    refine squeeze_zero_norm (fun k => hcfd_le k x a) ?_
    simpa using hr.mul_const (C * ‖a‖)
  -- the test functions
  let φ : ℕ → Cn n → ℂ := fun k x => c k x * g x
  have hφ : ∀ k, ContDiff ℝ ∞ (φ k) := fun k => (hc k).mul (g.smooth ⊤)
  have hφc : ∀ k, HasCompactSupport (φ k) := fun k => (hcsupp k).mul_right
  have hφfd : ∀ k x (a : Cn n), fderiv ℝ (φ k) x a =
      c k x * fderiv ℝ g x a + g x * fderiv ℝ (c k) x a := fun k x a => by
    have e := fderiv_fun_mul (𝕜 := ℝ)
      (((hc k).differentiable (by simp)).differentiableAt (x := x))
      (((g.smooth ⊤).differentiable (by simp)).differentiableAt (x := x))
    change fderiv ℝ (fun y => c k y * g y) x a = _
    rw [e]
    simp [smul_eq_mul]
  have hS2 : ∀ f : 𝓢(Cn n, ℂ), MemLp (f : Cn n → ℂ) 2 volume :=
    fun f => SchwartzMap.memLp f 2 _
  have hg2 : MemLp (g : Cn n → ℂ) 2 volume := hS2 g
  have hg'2 : ∀ a : Cn n, MemLp (fun x => fderiv ℝ g x a) 2 volume := fun a => by
    have := hS2 (∂_{a} g)
    refine this.congr_norm ?_ ?_
    · exact (((g.smooth ⊤).continuous_fderiv (by simp)).clm_apply
        continuous_const).aestronglyMeasurable
    · exact Filter.Eventually.of_forall fun x => by
        rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  -- convergence of the derivative terms
  have T1 : ∀ (u : L2Fn n) (a : Cn n), Tendsto (fun k => ∫ x, (u : Cn n → ℂ) x *
      fderiv ℝ (φ k) x a) atTop (𝓝 (∫ x, (u : Cn n → ℂ) x * fderiv ℝ g x a)) := by
    intro u a
    have i1 : Integrable (fun x => ‖(u : Cn n → ℂ) x‖ * ‖fderiv ℝ g x a‖) :=
      (Lp.memLp u).norm.integrable_mul (hg'2 a).norm
    have i2 : Integrable (fun x => ‖(u : Cn n → ℂ) x‖ * ‖g x‖) :=
      (Lp.memLp u).norm.integrable_mul hg2.norm
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖(u : Cn n → ℂ) x‖ * ‖fderiv ℝ g x a‖ +
        C * ‖a‖ * (‖(u : Cn n → ℂ) x‖ * ‖g x‖))
      (fun k => ?_) (i1.add (i2.const_mul _)) (fun k => ?_) ?_
    · exact (Lp.aestronglyMeasurable u).mul
        ((((hφ k).continuous_fderiv (by simp)).clm_apply continuous_const).aestronglyMeasurable)
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_mul, hφfd]
      have b1 : ‖c k x * fderiv ℝ g x a‖ ≤ ‖fderiv ℝ g x a‖ := by
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) (hc1 k x)
      have b2 : ‖g x * fderiv ℝ (c k) x a‖ ≤ C * ‖a‖ * ‖g x‖ := by
        rw [norm_mul, mul_comm]
        refine mul_le_mul_of_nonneg_right ((hcfd_le k x a).trans ?_) (norm_nonneg _)
        exact mul_le_of_le_one_left (by positivity) (hr1 k)
      calc ‖(u : Cn n → ℂ) x‖ * ‖c k x * fderiv ℝ g x a + g x * fderiv ℝ (c k) x a‖
          ≤ ‖(u : Cn n → ℂ) x‖ * (‖fderiv ℝ g x a‖ + C * ‖a‖ * ‖g x‖) :=
            mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add b1 b2))
              (norm_nonneg _)
        _ = _ := by ring
    · refine Filter.Eventually.of_forall fun x => ?_
      have t := ((hc_lim x).mul_const (fderiv ℝ g x a)).add ((hcfd_lim x a).const_mul (g x))
      simp only [one_mul, mul_zero, add_zero] at t
      have t2 := t.const_mul ((u : Cn n → ℂ) x)
      refine t2.congr fun k => ?_
      rw [hφfd]
  have T0 : ∀ u : L2Fn n, Tendsto (fun k => ∫ x, (u : Cn n → ℂ) x * φ k x) atTop
      (𝓝 (∫ x, (u : Cn n → ℂ) x * g x)) := by
    intro u
    have i3 : Integrable (fun x => ‖(u : Cn n → ℂ) x‖ * ‖g x‖) :=
      (Lp.memLp u).norm.integrable_mul hg2.norm
    refine tendsto_integral_of_dominated_convergence
      (fun x => ‖(u : Cn n → ℂ) x‖ * ‖g x‖) (fun k => ?_) i3 (fun k => ?_) ?_
    · exact (Lp.aestronglyMeasurable u).mul (hφ k).continuous.aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun x => ?_
      rw [norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (norm_nonneg _) (hc1 k x))
        (norm_nonneg _)
    · refine Filter.Eventually.of_forall fun x => ?_
      have t := ((hc_lim x).mul_const (g x)).const_mul ((u : Cn n → ℂ) x)
      simpa only [one_mul] using t
  have key : ∀ k, ∫ x, (U : Cn n → ℂ) x * fderiv ℝ (φ k) x e =
      -(∫ x, (F₀ : Cn n → ℂ) x * φ k x) +
        ∑ j, ∫ x, ((F j : L2Fn n) : Cn n → ℂ) x * fderiv ℝ (φ k) x (v j) :=
    fun k => h (φ k) (hφ k) (hφc k)
  have R := (T0 F₀).neg.add (tendsto_finset_sum Finset.univ fun j _ => T1 (F j) (v j))
  exact tendsto_nhds_unique ((T1 U e).congr key) R

end CConvexGromov.Standard.KohnNirenberg
