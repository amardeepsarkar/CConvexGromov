import CConvexGromov.Standard.KohnNirenberg.Basic
import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Standard.KohnNirenberg.Mul
import CConvexGromov.Standard.KohnNirenberg.K2Shear
import CConvexGromov.Standard.KohnNirenberg.K2Coords
import CConvexGromov.Standard.KohnNirenberg.K17Symbol
import CConvexGromov.Paper.S18.Lem_18_27_10
import CConvexGromov.Paper.S18.Lem_18_27_11
import CConvexGromov.Paper.S18.Lem_18_27_12
import CConvexGromov.Paper.S18.Lem_18_27_13
import CConvexGromov.Paper.S18.Lem_18_27_25
import CConvexGromov.Paper.S18.Lem_18_27_35
import CConvexGromov.Paper.S18.Lem_18_27_72
import CConvexGromov.Paper.S18.Lem_18_27_73


set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Boundary local estimate for the canonical solution, node 18.27.5

Proof: the graph chart (N10), the cut-offs
(35(b)), the normal equation (73) fed into the reflection estimate (N25), the tangential bound
(72), and the transport back by the shear (11.4, 11.17, 13.2) after a cut-off (N12).
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff

/-- The `H^{s,-b}` norm of a function viewed as a `(0,0)`-form is the norm of the function. -/
lemma k74_sobolevNormSq_form0 {n : ℕ} (s b : ℝ) (w : L2Fn n) :
    sobolevNormSq s b (k2Form0 w) = sobolevNormSqFn s b w := by
  unfold sobolevNormSq
  rw [Finset.sum_eq_single (default : MultiIdx n 0)]
  · rfl
  · intro I _ hI
    exact absurd (k2_multiIdx_zero_eq_default I) hI
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- Arithmetic of the right side of N25. -/
lemma k74_sum_bound {m : ℕ} {a : ℝ≥0∞} {x : Fin m → ℝ≥0∞} {A B y F : ℝ}
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hF : 0 ≤ F)
    (ha : a ≤ ENNReal.ofReal (A * y ^ 2)) (hFB : F ≤ B * y)
    (hx : ∀ j, x j ≤ ENNReal.ofReal B * a) :
    a + ENNReal.ofReal (F ^ 2) + ∑ j, x j ≤
      ENNReal.ofReal ((A + B ^ 2 + (m : ℝ) * B * A) * y ^ 2) := by
  have h1 : ENNReal.ofReal (F ^ 2) ≤ ENNReal.ofReal (B ^ 2 * y ^ 2) := by
    refine ENNReal.ofReal_le_ofReal ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ hF hFB 2
  have h2 : ∑ j, x j ≤ ENNReal.ofReal ((m : ℝ) * B * A * y ^ 2) := by
    calc ∑ j, x j ≤ ∑ _j : Fin m, ENNReal.ofReal (B * (A * y ^ 2)) := by
          refine Finset.sum_le_sum fun j _ => (hx j).trans ?_
          rw [ENNReal.ofReal_mul hB]
          gcongr
      _ = ENNReal.ofReal ((m : ℝ) * B * A * y ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          ring
  calc a + ENNReal.ofReal (F ^ 2) + ∑ j, x j ≤
        ENNReal.ofReal (A * y ^ 2) + ENNReal.ofReal (B ^ 2 * y ^ 2) +
          ENNReal.ofReal ((m : ℝ) * B * A * y ^ 2) := add_le_add (add_le_add ha h1) h2
    _ = ENNReal.ofReal ((A + B ^ 2 + (m : ℝ) * B * A) * y ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- Step (4) of the blueprint: `pull (M_{χ₁} Gᵉ)` agrees with `χ g` a.e. on `D`. -/
lemma k74_agree {n : ℕ} (S : ShearData n) (D : Set (Cn n)) (p : Cn n) (r : ℝ)
    {χ χ₁ : Cn n → ℂ} (g E : L2Fn n)
    (hχc : Continuous χ) {M : ℝ} (hχM : ∀ x, ‖χ x‖ ≤ M) (hχs : tsupport χ ⊆ Metric.ball p r)
    (hχ₁c : Continuous χ₁) (hχ₁M : ∀ y, ‖χ₁ y‖ ≤ 1) (hχ₁s : tsupport χ₁ ⊆ k2BallY S p r)
    (hfix : ∀ y, k2ChiY S χ y * χ₁ y = k2ChiY S χ y)
    (hDH : ∀ x ∈ D, x ∈ Metric.ball p r → S.shear x ∈ k2H S p)
    (hE : (E : Cn n → ℂ) =ᵐ[volume.restrict (k2H S p)]
      (mulFn (k2ChiY S χ) (S.push g) : Cn n → ℂ)) :
    (S.pull (mulFn χ₁ E) : Cn n → ℂ) =ᵐ[volume.restrict D] (mulFn χ g : Cn n → ℂ) := by
  have hc : k2ChiY S χ ∘ S.shear = χ := by
    funext x
    simp only [k2ChiY, Function.comp_apply, Homeomorph.symm_apply_apply]
  have hpullG : S.pull (mulFn (k2ChiY S χ) (S.push g)) = mulFn χ g := by
    rw [S.k2sh_pull_mulFn, S.k11_pull_push, hc]
  have hH : MeasurableSet (k2H S p) := by
    show MeasurableSet ((fun y : Cn n => inner ℝ y S.e) ⁻¹' Set.Iio (inner ℝ p S.e))
    exact (continuous_id.inner continuous_const).measurable measurableSet_Iio
  have hHΦ : MeasurableSet (S.shear ⁻¹' k2H S p) := S.shear.continuous.measurable hH
  -- `pull Gᵉ = pull G = χ g` on `Φ⁻¹ H`
  have hP : (S.pull E : Cn n → ℂ) =ᵐ[volume.restrict (S.shear ⁻¹' k2H S p)]
      (mulFn χ g : Cn n → ℂ) := by
    rw [← hpullG]
    have hmp := S.k11_measurePreserving_shear.restrict_preimage_emb
      S.shear.measurableEmbedding (k2H S p)
    have h2 := hmp.quasiMeasurePreserving.ae_eq_comp hE
    filter_upwards [ae_restrict_of_ae (S.k2sh_coeFn_pull E),
      ae_restrict_of_ae (S.k2sh_coeFn_pull (mulFn (k2ChiY S χ) (S.push g))), h2]
      with x h1 h2 h3
    rw [h1, h2]
    exact h3
  have hT : MeasurableSet (S.shear ⁻¹' k2H S p ∪ (Metric.ball p r)ᶜ) :=
    hHΦ.union Metric.isOpen_ball.measurableSet.compl
  have hDT : D ⊆ S.shear ⁻¹' k2H S p ∪ (Metric.ball p r)ᶜ := fun x hx => by
    by_cases hxb : x ∈ Metric.ball p r
    · exact Or.inl (hDH x hx hxb)
    · exact Or.inr hxb
  have hχ₁Φ : Continuous (χ₁ ∘ S.shear) := hχ₁c.comp S.shear.continuous
  refine ae_restrict_of_ae_restrict_of_subset hDT ?_
  rw [S.k2sh_pull_mulFn]
  filter_upwards [ae_restrict_mem hT,
    ae_restrict_of_ae (coeFn_mulFn hχ₁Φ (fun x => hχ₁M (S.shear x)) (S.pull E)),
    ae_restrict_of_ae (coeFn_mulFn hχc hχM g),
    ae_restrict_of_ae ((ae_restrict_iff' hHΦ).1 hP)] with x hx h1 h2 h3
  rw [h1]
  rcases hx with hx | hx
  · rw [h3 hx, h2]
    have hx' := hfix (S.shear x)
    simp only [k2ChiY, Function.comp_apply, Homeomorph.symm_apply_apply] at hx' ⊢
    rw [← mul_assoc, mul_comm (χ₁ _), hx']
  · have h0 : χ x = 0 := image_eq_zero_of_notMem_tsupport (fun h => hx (hχs h))
    have h0' : χ₁ (S.shear x) = 0 := image_eq_zero_of_notMem_tsupport (fun h => by
      obtain ⟨y, hy, hyx⟩ := hχ₁s h
      rw [S.shear.injective hyx] at hy
      exact hx hy)
    rw [h2]
    simp only [Function.comp_apply, h0, h0', zero_mul]

/-- The local Kohn–Nirenberg estimate at a boundary point: near every `p ∈ ∂D` there is a ball
`B(p, r)` such that for every test function `χ` in `B(p, r)` the localized canonical solution
`χ g` lies in `H^ε(D)` with norm controlled by `‖f‖`. -/
theorem lem_18_27_5 {n : ℕ} (hn : 1 ≤ n) (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) (hs : HasSmoothBoundary D) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : SubellipticEstimate D 0 ε) (p : Cn n) (hp : p ∈ frontier D) :
    ∃ r : ℝ, 0 < r ∧ ∀ χ : Cn n → ℂ, IsTestFn (Metric.ball p r) χ →
      ∃ C : ℝ, 0 < C ∧ ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
        restrSobolevNormSq D ε (mulForm χ g) ≤ ENNReal.ofReal (C * ‖f‖ ^ 2) := by
  -- (1) the chart (N10)
  obtain ⟨Gc⟩ := lem_18_27_10 hs hp
  obtain ⟨S, hGS⟩ : ∃ S : ShearData n, Gc.toShearData = S := ⟨_, rfl⟩
  refine ⟨Gc.r, Gc.r_pos, fun χ hχ => ?_⟩
  -- (2) the cut-offs (35(b)) and the constants (N25, N12, 13.2, 72, 73(c))
  obtain ⟨-, ⟨Ξ⟩, h35⟩ := (lem_18_27_35 S p Gc.r).2 χ hχ
  obtain ⟨hfix, -, -, -, -, -, -, -, -, -, -, h35n⟩ := h35 Ξ
  obtain ⟨C72, hC72, h72⟩ := lem_18_27_72 hn S D hb hpc p Gc.r Gc hGS le_rfl hε hε1
    hsub χ hχ Ξ
  obtain ⟨h73a, h73b, C73, hC73, h73c⟩ :=
    lem_18_27_73 hn S D hb hpc p Gc.r Gc hGS le_rfl hε hε1 χ hχ
  have hv : ∀ j, inner ℝ (Fin.append (fun k => tanPart S.e (EuclideanSpace.single k 1))
      (fun k => tanPart S.e (EuclideanSpace.single k Complex.I)) j) S.e = 0 := by
    intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · rw [Fin.append_left]; exact k17_inner_tanPart_e S.norm_e _
    · rw [Fin.append_right]; exact k17_inner_tanPart_e S.norm_e _
  obtain ⟨C25, hC25, h25⟩ := lem_18_27_25 S.norm_e (inner ℝ p S.e) hε.le hε1 _ hv
  obtain ⟨L, hL⟩ : ∃ L : ℝ, ∀ x, ‖fderiv ℝ Ξ.χ₁ x‖ ≤ L :=
    (Ξ.smooth₁.continuous_fderiv (by simp)).bounded_above_of_compact_support (Ξ.compact₁.fderiv (𝕜 := ℝ))
  obtain ⟨C12, hC12, h12⟩ :=
    lem_18_27_12 hn Ξ.smooth₁ (M := 1) (fun x => (h35n x).1) hL hε.le hε1
  obtain ⟨C13, hC13, h13⟩ := lem_18_27_13 hn S hε.le hε1
  have h1117 := (lem_18_27_11 S).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 D p Gc hGS
  obtain ⟨Mχ, hMχ⟩ := hχ.1.continuous.bounded_above_of_compact_support hχ.2.1
  set K : ℝ := C72 + C73 ^ 2 + ((n + n : ℕ) : ℝ) * C73 * C72 with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨max 1 (C13 * C12 * C25 * K), lt_of_lt_of_le one_pos (le_max_left _ _),
    fun f u g hT => ?_⟩
  -- (3) N25 for `G := M_{χ̌} ǧ`, `F₀`, `F := Fin.append F¹ F²` (73(a),(b))
  have ha := h73a f u g hT
  have hbT := h73b f u g hT
  obtain ⟨hF0, hFk⟩ := h73c f u g hT
  have hG72 := (h72 f u g hT).2
  set Gt := mulFn (k2ChiY S χ) (S.push (g.ofLp default)) with hGt
  set Ff : Fin (n + n) → L2Fn n := Fin.append
    (fun k => mulFn (fun y => -S.bcoef k y / 2) Gt)
    (fun k => mulFn (fun y => -(Complex.I * S.bcoef k y) / 2) Gt) with hFf
  have hFj : ∀ j, ((Ff j : L2Fn n) : Cn n → ℂ)
      =ᵐ[volume.restrict (slab S.e (Set.Ioi (inner ℝ p S.e)))] 0 := by
    intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [hFf, Fin.append_left]; exact (ha.2 k).1
    · simp only [hFf, Fin.append_right]; exact (ha.2 k).2
  have hFjb : ∀ j, tanNormSq S.e ε (Ff j) ≤ ENNReal.ofReal C73 * tanNormSq S.e ε Gt := by
    intro j
    refine Fin.addCases (fun k => ?_) (fun k => ?_) j
    · simp only [hFf, Fin.append_left]; exact (hFk k).1
    · simp only [hFf, Fin.append_right]; exact (hFk k).2
  obtain ⟨h25eq, h25bd⟩ := h25 Gt _ Ff ha.1 hFj (fun φ hφ => by
    rw [hbT φ hφ, Fin.sum_univ_add]
    simp only [hFf, Fin.append_left, Fin.append_right, add_assoc]
    rfl)
  set E := Gt + compL2 (halfReflect S.e (inner ℝ p S.e)) Gt with hE
  -- (4) `U := pull (M_{χ₁} Gᵉ)` agrees with `χ g` on `D`
  have hagree := k74_agree S D p Gc.r (g.ofLp default) E hχ.1.continuous hMχ hχ.2.2
    Ξ.smooth₁.continuous (fun y => (h35n y).1) Ξ.tsupport₁ hfix
    (fun x hxD hxb => by
      have h := (h1117 x hxb).1 hxD
      show inner ℝ (S.shear x) S.e < inner ℝ p S.e
      rw [inner_sub_left] at h
      linarith) h25eq
  have hle : restrSobolevNormSq D ε (mulForm χ g) ≤
      sobolevNormSq ε 0 (k2Form0 (S.pull (mulFn Ξ.χ₁ E))) := by
    refine iInf₂_le _ (fun I => ?_)
    obtain rfl := k2_multiIdx_zero_eq_default I
    exact hagree
  rw [k74_sobolevNormSq_form0] at hle
  -- (5) the chain 13.2, N12, N25, 72, 73(c)
  refine hle.trans ?_
  have hsum := k74_sum_bound hC72 hC73 (norm_nonneg _) hG72 hF0 hFjb
  have hK' : (C72 + C73 ^ 2 + ((n + n : ℕ) : ℝ) * C73 * C72) = K := rfl
  rw [hK'] at hsum
  calc sobolevNormSqFn ε 0 (S.pull (mulFn Ξ.χ₁ E))
      ≤ ENNReal.ofReal C13 * sobolevNormSqFn ε 0 (mulFn Ξ.χ₁ E) := (h13 _).2
    _ ≤ ENNReal.ofReal C13 * (ENNReal.ofReal C12 * sobolevNormSqFn ε 0 E) := by
        gcongr; exact h12 E
    _ ≤ ENNReal.ofReal C13 * (ENNReal.ofReal C12 *
          (ENNReal.ofReal C25 * ENNReal.ofReal (K * ‖f‖ ^ 2))) := by
        gcongr; exact h25bd.trans (by gcongr)
    _ = ENNReal.ofReal (C13 * (C12 * (C25 * (K * ‖f‖ ^ 2)))) := by
        rw [← ENNReal.ofReal_mul hC25.le, ← ENNReal.ofReal_mul hC12.le,
          ← ENNReal.ofReal_mul hC13.le]
    _ ≤ ENNReal.ofReal (max 1 (C13 * C12 * C25 * K) * ‖f‖ ^ 2) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [show C13 * (C12 * (C25 * (K * ‖f‖ ^ 2))) = C13 * C12 * C25 * K * ‖f‖ ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

end CConvexGromov.Paper
