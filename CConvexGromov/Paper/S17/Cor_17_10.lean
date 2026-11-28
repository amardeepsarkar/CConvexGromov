import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.Bergman
import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Bergman
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.NpzCaratheodory
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Cited.WzQuadrilaterals
import CConvexGromov.Cited.HopfRinow
import CConvexGromov.Cited.NpzBergmanMetric
import CConvexGromov.Paper.S02.Lem_2_4
import CConvexGromov.Paper.S04.Thm_4_1
import CConvexGromov.Paper.S05.Lem_5_9
import CConvexGromov.Paper.S06.Cor_6_14
import CConvexGromov.Paper.S17.Thm_17_3
import CConvexGromov.Paper.S17.Lem_17_5
import CConvexGromov.Paper.S17.Cor_17_8

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Section 17, Corollary 17.10: Equality of the three critical exponents and invariant distances

Paper reference: Section 17.1, Corollary 17.10 (`[cor:critical]`) and Section 17.2 ("Other
invariant distances").
-/

namespace CConvexGromov.Paper

open CConvexGromov
open scoped InnerProductSpace

section InvariantDistAux

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

private lemma exists_isAdmissibleCurve_of_isDomain {n : ℕ} {Ω : Set (Cn n)} (hD : IsDomain Ω)
    {z w : Cn n} (hz : z ∈ Ω) (hw : w ∈ Ω) :
    ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω z w σ := by
  let U : Set (Cn n) := {x | x ∈ Ω ∧ ∃ σ : ℝ → Cn n, IsAdmissibleCurve Ω z x σ}
  have hseg_ball : ∀ {x y : Cn n} {ε : ℝ}, y ∈ Metric.ball x ε → Metric.ball x ε ⊆ Ω →
      IsAdmissibleCurve Ω x y (segmentCurve x y) := by
    intro x y ε hy hball
    refine isAdmissibleCurve_segmentCurve fun t ht => hball ?_
    have heq : x + t • (y - x) = (1 - t) • x + t • y := by
      rw [sub_smul, one_smul, smul_sub]
      abel
    rw [heq]
    have hx_mem : x ∈ Metric.ball x ε :=
      Metric.mem_ball_self (dist_nonneg.trans_lt (Metric.mem_ball.mp hy))
    exact convex_ball x ε hx_mem hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hU_open : IsOpen U := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxΩ, σ₁, hσ₁⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD.isOpen x hxΩ
    exact ⟨ε, hε, fun y hy => ⟨hball hy, _, hσ₁.concat (hseg_ball hy hball)⟩⟩
  have hV_open : IsOpen (Ω \ U) := by
    rw [Metric.isOpen_iff]
    rintro x ⟨hxΩ, hxU⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hD.isOpen x hxΩ
    refine ⟨ε, hε, fun y hy => ⟨hball hy, ?_⟩⟩
    rintro ⟨_, σ₁, hσ₁⟩
    have hseg_yx : IsAdmissibleCurve Ω y x (segmentCurve y x) := by
      refine isAdmissibleCurve_segmentCurve fun t ht => hball ?_
      have heq : y + t • (x - y) = (1 - t) • y + t • x := by
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [heq]
      exact convex_ball x ε hy (Metric.mem_ball_self hε) (sub_nonneg.mpr ht.2) ht.1 (by ring)
    exact hxU ⟨hxΩ, _, hσ₁.concat hseg_yx⟩
  have hzU : z ∈ U := ⟨hz, _, IsAdmissibleCurve.const hz⟩
  by_contra hnw
  have hwV : w ∈ Ω \ U := ⟨hw, fun hwU => hnw hwU.2⟩
  have hsub : Ω ⊆ U ∪ (Ω \ U) := fun x hx => by
    by_cases hxU : x ∈ U
    · exact Or.inl hxU
    · exact Or.inr ⟨hx, hxU⟩
  obtain ⟨x, _, hxU, hxV⟩ :=
    hD.isConnected.isPreconnected U (Ω \ U) hU_open hV_open hsub ⟨z, hz, hzU⟩ ⟨w, hw, hwV⟩
  exact hxV.2 hxU

private lemma norm_deriv_le_of_lipschitzWith {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {σ : ℝ → E} {K : ℝ≥0} (hσ : LipschitzWith K σ) (t : ℝ) :
    ‖deriv σ t‖ ≤ K := by
  by_cases hd : DifferentiableAt ℝ σ t
  · have h := hd.hasDerivAt
    rw [hasDerivAt_iff_tendsto_slope] at h
    have h_norm : Tendsto (fun s => ‖(s - t)⁻¹ • (σ s - σ t)‖) (𝓝[>] t) (𝓝 ‖deriv σ t‖) :=
      (continuous_norm.continuousAt.tendsto.comp h).mono_left (nhdsGT_le_nhdsNE t)
    refine le_of_tendsto h_norm ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : t < s)
    have hst : 0 < s - t := sub_pos.mpr hs
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hst, ← dist_eq_norm, inv_mul_le_iff₀ hst]
    simpa [Real.dist_eq, abs_of_pos hst, mul_comm] using hσ.dist_le_mul s t
  · rw [deriv_zero_of_not_differentiableAt hd, norm_zero]
    exact NNReal.coe_nonneg K

private lemma gaugeLength_ne_top_of_le_const_div_bdist {n : ℕ} {Ω : Set (Cn n)}
    (hn : 1 ≤ n) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    {F : Cn n → Cn n → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF_bd : ∀ z ∈ Ω, ∀ v : Cn n, F z v ≤ C * (‖v‖ / bdist Ω z))
    {z w : Cn n} {σ : ℝ → Cn n} (hσ : IsAdmissibleCurve Ω z w σ) :
    gaugeLength F σ ≠ ⊤ := by
  rcases hσ with ⟨⟨K, hσ_lip⟩, _, _, hσ_mem⟩
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (((continuous_bdist Ω).comp hσ_lip.continuous).continuousOn)
  set δ := bdist Ω (σ t₀)
  have hδ_pos : 0 < δ := bdist_pos_of_isBounded hn hD.isOpen hb (hσ_mem t₀ ht₀)
  have hle : gaugeLength F σ ≤ ENNReal.ofReal (C * ((K : ℝ) / δ)) := by
    unfold gaugeLength
    have hae : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1),
        ENNReal.ofReal (F (σ t) (deriv σ t)) ≤ ENNReal.ofReal (C * ((K : ℝ) / δ)) := by
      rw [ae_restrict_iff' measurableSet_Icc]
      refine Eventually.of_forall fun t ht => ENNReal.ofReal_le_ofReal ?_
      have hbd_ge : δ ≤ bdist Ω (σ t) := hmin ht
      calc F (σ t) (deriv σ t)
          ≤ C * (‖deriv σ t‖ / bdist Ω (σ t)) := hF_bd (σ t) (hσ_mem t ht) (deriv σ t)
        _ ≤ C * (‖deriv σ t‖ / δ) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (norm_nonneg _) hδ_pos hbd_ge) hC
        _ ≤ C * ((K : ℝ) / δ) :=
            mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (norm_deriv_le_of_lipschitzWith hσ_lip t) hδ_pos.le) hC
    calc ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal (F (σ t) (deriv σ t))
        ≤ ∫⁻ _ in Icc (0 : ℝ) 1, ENNReal.ofReal (C * ((K : ℝ) / δ)) := lintegral_mono_ae hae
      _ = ENNReal.ofReal (C * ((K : ℝ) / δ)) := by simp [Real.volume_Icc]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle

private lemma deriv_comp_affine {n : ℕ} (σ : ℝ → Cn n) {a : ℝ} (ha : a ≠ 0) (b s : ℝ) :
    deriv (fun r : ℝ => σ (a * r + b)) s = a • deriv σ (a * s + b) := by
  by_cases hd : DifferentiableAt ℝ σ (a * s + b)
  · have hcomp : HasDerivAt (σ ∘ fun r : ℝ => a * r + b) (a • deriv σ (a * s + b)) s := by
      simpa using hd.hasDerivAt.scomp s (((hasDerivAt_id s).const_mul a).add_const b)
    exact hcomp.deriv
  · have hd' : ¬ DifferentiableAt ℝ (fun r : ℝ => σ (a * r + b)) s := by
      intro hc
      apply hd
      have harg : (fun u : ℝ => a⁻¹ * (u - b)) (a * s + b) = s := by
        field_simp [ha]
        ring
      have hc' : DifferentiableAt ℝ (fun r : ℝ => σ (a * r + b))
          ((fun u : ℝ => a⁻¹ * (u - b)) (a * s + b)) := harg.symm ▸ hc
      have hin : DifferentiableAt ℝ (fun u : ℝ => a⁻¹ * (u - b)) (a * s + b) :=
        (differentiableAt_id.sub_const b).const_mul a⁻¹
      have hcomp := DifferentiableAt.comp (a * s + b) hc' hin
      have heq : ((fun r : ℝ => σ (a * r + b)) ∘ fun u : ℝ => a⁻¹ * (u - b)) = σ := by
        funext u
        exact congrArg σ (by field_simp [ha]; ring)
      rwa [heq] at hcomp
    rw [deriv_zero_of_not_differentiableAt hd, deriv_zero_of_not_differentiableAt hd', smul_zero]

private lemma isAdmissibleCurve_comp_affine {n : ℕ} {Ω : Set (Cn n)} {x y : Cn n}
    {σ : ℝ → Cn n} (hσ : IsAdmissibleCurve Ω x y σ)
    {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hab : a + b ≤ 1) :
    IsAdmissibleCurve Ω (σ b) (σ (a + b)) (fun s : ℝ => σ (a * s + b)) := by
  rcases hσ with ⟨⟨K, hlip⟩, _, _, hmem⟩
  refine ⟨⟨Real.toNNReal ((K : ℝ) * a), ?_⟩, by simp, by simp, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun s r => ?_
    calc dist (σ (a * s + b)) (σ (a * r + b))
        ≤ (K : ℝ) * dist (a * s + b) (a * r + b) := hlip.dist_le_mul _ _
      _ = (K : ℝ) * (a * dist s r) := by
          congr 1
          rw [Real.dist_eq, Real.dist_eq]
          have hsub : (a * s + b) - (a * r + b) = a * (s - r) := by ring
          rw [hsub, abs_mul, abs_of_pos ha]
      _ = (Real.toNNReal ((K : ℝ) * a) : ℝ) * dist s r := by
          rw [Real.coe_toNNReal _ (mul_nonneg (NNReal.coe_nonneg K) ha.le), mul_assoc]
  · intro s hs
    have h0 : 0 ≤ a * s + b := add_nonneg (mul_nonneg ha.le hs.1) hb0
    have h1 : a * s + b ≤ 1 := by
      have has_le : a * s ≤ a := mul_le_of_le_one_right ha.le hs.2
      linarith
    exact hmem (a * s + b) ⟨h0, h1⟩

private lemma gaugeLength_comp_affine {n : ℕ} {Ω : Set (Cn n)} {x y : Cn n}
    {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ Ω, ∀ (c : ℝ) (v : Cn n), F z (c • v) = |c| * F z v)
    {σ : ℝ → Cn n} (hσ : IsAdmissibleCurve Ω x y σ)
    {a b : ℝ} (ha : 0 < a) (hb0 : 0 ≤ b) (hab : a + b ≤ 1) :
    gaugeLength F (fun s : ℝ => σ (a * s + b)) =
      ∫⁻ t in Ioo b (a + b), ENNReal.ofReal (F (σ t) (deriv σ t)) := by
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (F (σ t) (deriv σ t))
  let στ : ℝ → Cn n := fun s => σ (a * s + b)
  have hlen_eq : gaugeLength F στ = ENNReal.ofReal a * ∫⁻ s in Ioo (0 : ℝ) 1, g (a * s + b) := by
    unfold gaugeLength
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    have hae : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) 1),
        ENNReal.ofReal (F (στ s) (deriv στ s)) = ENNReal.ofReal a * g (a * s + b) := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun s hs => ?_
      have has_pos : 0 < a * s := mul_pos ha hs.1
      have has_lt : a * s < a := (mul_lt_iff_lt_one_right ha).mpr hs.2
      have hmem_t : σ (a * s + b) ∈ Ω :=
        hσ.2.2.2 (a * s + b) ⟨by linarith, by linarith⟩
      dsimp [στ, g]
      rw [deriv_comp_affine σ ha.ne' b s, hF_hom _ hmem_t a _, abs_of_pos ha,
        ENNReal.ofReal_mul ha.le]
    rw [lintegral_congr_ae hae, lintegral_const_mul' (ENNReal.ofReal a) _ ENNReal.ofReal_ne_top]
  let f : ℝ → ℝ≥0∞ := (Ioo b (a + b)).indicator g
  have hind : ((Ioo (0 : ℝ) 1).indicator fun s => g (a * s + b)) = fun s => f (a * s + b) := by
    ext s
    have hiff : s ∈ Ioo (0 : ℝ) 1 ↔ a * s + b ∈ Ioo b (a + b) := by
      simp only [mem_Ioo]
      constructor
      · rintro ⟨hs0, hs1⟩
        have h1 : 0 < a * s := mul_pos ha hs0
        have h2 : a * s < a := (mul_lt_iff_lt_one_right ha).mpr hs1
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨hbs, hsab⟩
        have h1 : 0 < a * s := by linarith
        have h2 : a * s < a := by linarith
        exact ⟨(mul_pos_iff_of_pos_left ha).mp h1, (mul_lt_iff_lt_one_right ha).mp h2⟩
    by_cases hs : s ∈ Ioo (0 : ℝ) 1
    · rw [indicator_of_mem hs]
      dsimp only [f]
      rw [indicator_of_mem (hiff.mp hs)]
    · rw [indicator_of_notMem hs]
      dsimp only [f]
      rw [indicator_of_notMem (mt hiff.mpr hs)]
  have hmap_mul : ENNReal.ofReal a • Measure.map (a * ·) volume = volume := by
    have := Real.smul_map_volume_mul_left (a := a) ha.ne'
    simpa [abs_of_pos ha] using this
  have hemb_mul : MeasurableEmbedding (fun s : ℝ => a * s) :=
    (Homeomorph.mulLeft₀ a ha.ne').measurableEmbedding
  have hemb_add : MeasurableEmbedding (fun u : ℝ => u + b) :=
    (Homeomorph.addRight b).measurableEmbedding
  rw [hlen_eq]
  symm
  calc ∫⁻ t in Ioo b (a + b), g t
      = ∫⁻ t, f t ∂volume := (lintegral_indicator measurableSet_Ioo g).symm
    _ = ∫⁻ t, f t ∂(Measure.map (fun u : ℝ => u + b) volume) := by
        rw [map_add_right_eq_self volume b]
    _ = ∫⁻ u, f (u + b) ∂volume := hemb_add.lintegral_map f
    _ = ∫⁻ u, f (u + b) ∂(ENNReal.ofReal a • Measure.map (a * ·) volume) := by
        rw [hmap_mul]
    _ = ENNReal.ofReal a * ∫⁻ s, f (a * s + b) ∂volume := by
        rw [lintegral_smul_measure, smul_eq_mul,
          hemb_mul.lintegral_map (fun u : ℝ => f (u + b))]
    _ = ENNReal.ofReal a * ∫⁻ s, (Ioo (0 : ℝ) 1).indicator (fun s => g (a * s + b)) s ∂volume := by
        rw [← hind]
    _ = ENNReal.ofReal a * ∫⁻ s in Ioo (0 : ℝ) 1, g (a * s + b) := by
        rw [lintegral_indicator measurableSet_Ioo]

private lemma hasApproxMidpoints_integratedDist_of_le_const_div_bdist {n : ℕ} {Ω : Set (Cn n)}
    (hn : 1 ≤ n) (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω)
    {F : Cn n → Cn n → ℝ}
    (hF_hom : ∀ z ∈ Ω, ∀ (c : ℝ) (v : Cn n), F z (c • v) = |c| * F z v)
    {C : ℝ} (hC : 0 ≤ C)
    (hF_bd : ∀ z ∈ Ω, ∀ v : Cn n, F z v ≤ C * (‖v‖ / bdist Ω z)) :
    HasApproxMidpoints (integratedDist Ω F) Ω := by
  have hF0 : ∀ z ∈ Ω, F z 0 ≤ 0 := fun z hz => by
    have := hF_hom z hz 0 0
    simp at this
    exact this.le
  intro x hx y hy ε hε
  set d := integratedDist Ω F
  obtain ⟨σ₀, hσ₀⟩ := exists_isAdmissibleCurve_of_isDomain hD hx hy
  have hfin₀ : gaugeLength F σ₀ ≠ ⊤ :=
    gaugeLength_ne_top_of_le_const_div_bdist hn hb hD hC hF_bd hσ₀
  have hed_ne_top : integratedEdist Ω F x y ≠ ⊤ :=
    ne_top_of_le_ne_top hfin₀ (integratedEdist_le_gaugeLength hσ₀)
  have hd_nn : 0 ≤ d x y := integratedDist_nonneg Ω F x y
  have hed_eq : integratedEdist Ω F x y = ENNReal.ofReal (d x y) :=
    (ENNReal.ofReal_toReal hed_ne_top).symm
  have hed_lt : integratedEdist Ω F x y < ENNReal.ofReal (d x y + ε) := by
    rw [hed_eq]
    exact ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
  unfold integratedEdist at hed_lt
  obtain ⟨σ, hlt_σ⟩ := iInf_lt_iff.mp hed_lt
  obtain ⟨hσ, hlen_lt⟩ := iInf_lt_iff.mp hlt_σ
  have hlen_ne_top : gaugeLength F σ ≠ ⊤ := ne_top_of_lt hlen_lt
  obtain ⟨⟨K, hσ_lip⟩, hσ0, hσ1, hσ_mem⟩ := hσ
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr zero_le_one⟩
    (((continuous_bdist Ω).comp hσ_lip.continuous).continuousOn)
  set δ := bdist Ω (σ t₀)
  have hδ_pos : 0 < δ := bdist_pos_of_isBounded hn hD.isOpen hb (hσ_mem t₀ ht₀)
  set M : ℝ := C * ((K : ℝ) / δ)
  have hM_nn : 0 ≤ M := mul_nonneg hC (div_nonneg (NNReal.coe_nonneg K) hδ_pos.le)
  let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (F (σ t) (deriv σ t))
  have hg_le : ∀ t ∈ Icc (0 : ℝ) 1, g t ≤ ENNReal.ofReal M := by
    intro t ht
    refine ENNReal.ofReal_le_ofReal ?_
    have hbd_ge : δ ≤ bdist Ω (σ t) := hmin ht
    calc F (σ t) (deriv σ t)
        ≤ C * (‖deriv σ t‖ / bdist Ω (σ t)) := hF_bd (σ t) (hσ_mem t ht) (deriv σ t)
      _ ≤ C * (‖deriv σ t‖ / δ) :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_left (norm_nonneg _) hδ_pos hbd_ge) hC
      _ ≤ M :=
          mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (norm_deriv_le_of_lipschitzWith hσ_lip t) hδ_pos.le) hC
  let E_seg : ℝ → ℝ≥0∞ := fun u => ∫⁻ t in Icc (0 : ℝ) u, g t
  have hE_split : ∀ {u v : ℝ}, 0 ≤ u → u ≤ v →
      E_seg v = E_seg u + ∫⁻ t in Ioc u v, g t := by
    intro u v hu huv
    have hset : Icc (0 : ℝ) v = Icc 0 u ∪ Ioc u v := by
      ext t
      simp only [mem_Icc, mem_union, mem_Ioc]
      constructor
      · intro ⟨ht0, htv⟩
        rcases le_or_gt t u with htu | htu
        · exact Or.inl ⟨ht0, htu⟩
        · exact Or.inr ⟨htu, htv⟩
      · rintro (⟨ht0, htu⟩ | ⟨htu, htv⟩)
        · exact ⟨ht0, htu.trans huv⟩
        · exact ⟨hu.trans htu.le, htv⟩
    have hdisj : Disjoint (Icc (0 : ℝ) u) (Ioc u v) :=
      disjoint_left.mpr fun _ h1 h2 => h1.2.not_gt h2.1
    dsimp [E_seg]
    rw [hset, Measure.restrict_union hdisj measurableSet_Ioc, lintegral_add_measure]
  have hIoc_le : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      (∫⁻ t in Ioc u v, g t) ≤ ENNReal.ofReal (M * (v - u)) := by
    intro u v hu hv huv
    calc ∫⁻ t in Ioc u v, g t
        ≤ ∫⁻ _ in Ioc u v, ENNReal.ofReal M := by
          refine lintegral_mono_ae ((ae_restrict_iff' measurableSet_Ioc).mpr ?_)
          exact Eventually.of_forall fun t ht => hg_le t ⟨hu.1.trans ht.1.le, ht.2.trans hv.2⟩
      _ = ENNReal.ofReal M * ENNReal.ofReal (v - u) := by
          rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]
      _ = ENNReal.ofReal (M * (v - u)) := (ENNReal.ofReal_mul hM_nn).symm
  have hE0 : E_seg 0 = 0 := by
    dsimp [E_seg]
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm, Ioo_self]
    simp
  have hE1 : E_seg 1 = gaugeLength F σ := rfl
  have hE_ne_top : ∀ u ∈ Icc (0 : ℝ) 1, E_seg u ≠ ⊤ := by
    intro u hu
    have hle : E_seg u ≤ E_seg 1 := by
      rw [hE_split hu.1 hu.2]
      exact le_self_add
    exact ne_top_of_le_ne_top (hE1 ▸ hlen_ne_top) hle
  let L : ℝ → ℝ := fun u => (E_seg u).toReal
  have hL0 : L 0 = 0 := by simp [L, hE0]
  have hL1_lt : L 1 < d x y + ε := by
    dsimp [L]
    rw [hE1]
    have h1 := (ENNReal.toReal_lt_toReal hlen_ne_top ENNReal.ofReal_ne_top).mpr hlen_lt
    rwa [ENNReal.toReal_ofReal (by linarith)] at h1
  have hL_sub : ∀ {u v : ℝ}, u ∈ Icc (0 : ℝ) 1 → v ∈ Icc (0 : ℝ) 1 → u ≤ v →
      0 ≤ L v - L u ∧ L v - L u ≤ M * (v - u) := by
    intro u v hu hv huv
    have hrem_le := hIoc_le hu hv huv
    have hrem_ne_top : (∫⁻ t in Ioc u v, g t) ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top hrem_le
    have hadd : L v = L u + (∫⁻ t in Ioc u v, g t).toReal := by
      dsimp [L]
      rw [hE_split hu.1 huv, ENNReal.toReal_add (hE_ne_top u hu) hrem_ne_top]
    have hdiff : L v - L u = (∫⁻ t in Ioc u v, g t).toReal := by linarith
    rw [hdiff]
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have hmono := ENNReal.toReal_mono ENNReal.ofReal_ne_top hrem_le
    rwa [ENNReal.toReal_ofReal (mul_nonneg hM_nn (sub_nonneg.mpr huv))] at hmono
  have hL_cont : ContinuousOn L (Icc 0 1) := by
    rw [Metric.continuousOn_iff]
    intro u hu η hη
    refine ⟨η / (M + 1), div_pos hη (by positivity), fun v hv huv_lt => ?_⟩
    rw [Real.dist_eq] at huv_lt ⊢
    have habs : |L v - L u| ≤ M * |v - u| := by
      rcases le_total u v with hle | hge
      · rw [abs_of_nonneg (hL_sub hu hv hle).1, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact (hL_sub hu hv hle).2
      · rw [abs_sub_comm, abs_of_nonneg (hL_sub hv hu hge).1,
          abs_sub_comm v u, abs_of_nonneg (sub_nonneg.mpr hge)]
        exact (hL_sub hv hu hge).2
    calc |L v - L u|
        ≤ M * |v - u| := habs
      _ ≤ (M + 1) * |v - u| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
      _ < (M + 1) * (η / (M + 1)) := mul_lt_mul_of_pos_left huv_lt (by positivity)
      _ = η := mul_div_cancel₀ η (by positivity)
  have hL1_nn : 0 ≤ L 1 := ENNReal.toReal_nonneg
  have hhalf_mem : L 1 / 2 ∈ Icc (L 0) (L 1) := by
    rw [hL0]
    exact ⟨div_nonneg hL1_nn zero_le_two, half_le_self hL1_nn⟩
  obtain ⟨u₀, hu₀, hLu₀⟩ := intermediate_value_Icc zero_le_one hL_cont hhalf_mem
  have hhalf_le_target : L 1 / 2 ≤ d x y / 2 + ε := by linarith
  refine ⟨σ u₀, hσ_mem u₀ hu₀, ?_, ?_⟩
  · have hσ_full : IsAdmissibleCurve Ω x y σ := ⟨⟨K, hσ_lip⟩, hσ0, hσ1, hσ_mem⟩
    rcases eq_or_lt_of_le hu₀.1 with hu₀_zero | hu₀_pos
    · rw [← hu₀_zero, hσ0]
      have h0 : d x x = 0 := integratedDist_self hx (hF0 x hx)
      rw [h0]
      linarith
    · have hadm₁ := isAdmissibleCurve_comp_affine hσ_full hu₀_pos le_rfl (by linarith [hu₀.2])
      rw [hσ0, add_zero] at hadm₁
      have hlen₁ := gaugeLength_comp_affine hF_hom hσ_full hu₀_pos le_rfl (by linarith [hu₀.2])
      rw [add_zero, Measure.restrict_congr_set Ioo_ae_eq_Icc] at hlen₁
      have hlen₁_le : gaugeLength F (fun s : ℝ => σ (u₀ * s + 0)) ≤ ENNReal.ofReal (L u₀) := by
        rw [hlen₁]
        exact (ENNReal.ofReal_toReal (hE_ne_top u₀ hu₀)).symm.le
      have hd₁ : d x (σ u₀) ≤ L u₀ :=
        integratedDist_le_of_isAdmissibleCurve hadm₁ ENNReal.toReal_nonneg hlen₁_le
      linarith
  · have hσ_full : IsAdmissibleCurve Ω x y σ := ⟨⟨K, hσ_lip⟩, hσ0, hσ1, hσ_mem⟩
    rcases eq_or_lt_of_le hu₀.2 with hu₀_one | hu₀_lt
    · rw [hu₀_one, hσ1]
      have h0 : d y y = 0 := integratedDist_self hy (hF0 y hy)
      rw [h0]
      linarith
    · have ha_pos : 0 < 1 - u₀ := sub_pos.mpr hu₀_lt
      have hab_eq : (1 - u₀) + u₀ = 1 := sub_add_cancel 1 u₀
      have hadm₂ := isAdmissibleCurve_comp_affine hσ_full ha_pos hu₀.1 hab_eq.le
      rw [hab_eq, hσ1] at hadm₂
      have hlen₂ := gaugeLength_comp_affine hF_hom hσ_full ha_pos hu₀.1 hab_eq.le
      rw [hab_eq, Measure.restrict_congr_set Ioo_ae_eq_Ioc] at hlen₂
      have hrem_ne_top : (∫⁻ t in Ioc u₀ 1, g t) ≠ ⊤ :=
        ne_top_of_le_ne_top ENNReal.ofReal_ne_top
          (hIoc_le hu₀ (right_mem_Icc.mpr zero_le_one) hu₀.2)
      have hsplit1 : L 1 = L u₀ + (∫⁻ t in Ioc u₀ 1, g t).toReal := by
        dsimp [L]
        rw [hE_split hu₀.1 hu₀.2, ENNReal.toReal_add (hE_ne_top u₀ hu₀) hrem_ne_top]
      have hrem_toReal : (∫⁻ t in Ioc u₀ 1, g t).toReal = L 1 / 2 := by linarith
      have hlen₂_le :
          gaugeLength F (fun s : ℝ => σ ((1 - u₀) * s + u₀)) ≤ ENNReal.ofReal (L 1 / 2) := by
        rw [hlen₂, ← hrem_toReal, ENNReal.ofReal_toReal hrem_ne_top]
      have hd₂ : d (σ u₀) y ≤ L 1 / 2 :=
        integratedDist_le_of_isAdmissibleCurve hadm₂ (div_nonneg hL1_nn zero_le_two) hlen₂_le
      linarith

private lemma invariantDist_package_of_equiv_kobayashiRoyden {n : ℕ} (hn : 1 ≤ n)
    (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    (F : Cn n → Cn n → ℝ)
    (hF_smul : ∀ z ∈ Ω, ∀ (c : ℂ) (v : Cn n), F z (c • v) = ‖c‖ * F z v)
    {L : ℝ} (hL : 1 ≤ L)
    (hF_equiv : ∀ z ∈ Ω, ∀ v : Cn n,
      F z v ≤ L * kobayashiRoyden Ω z v ∧ kobayashiRoyden Ω z v ≤ L * F z v) :
    BiLipschitzEquivOn (kobayashiDist Ω) (integratedDist Ω F) Ω ∧
    IsProperFor (integratedDist Ω F) Ω ∧
    IsGeodesicFor (integratedDist Ω F) Ω ∧
    (IsGromovHyperbolicFor (kobayashiDist Ω) Ω ↔
      IsGromovHyperbolicFor (integratedDist Ω F) Ω) := by
  have hD : IsDomain Ω := hc.isDomain
  obtain ⟨hprop_kob, hgeo_kob⟩ := lem_2_4_2 Ω hb hc
  have hm_kob : IsMetricOn (kobayashiDist Ω) Ω := hgeo_kob.1
  have hbi : BiLipschitzEquivOn (kobayashiDist Ω) (integratedDist Ω F) Ω :=
    biLipschitzEquivOn_integratedDist hL hF_equiv
  have hL_nn : 0 ≤ L := zero_le_one.trans hL
  have hF_real_smul : ∀ z ∈ Ω, ∀ (a : ℝ) (v : Cn n), F z (a • v) = |a| * F z v := by
    intro z hz a v
    have hsmul : a • v = (a : ℂ) • v := by ext i; simp [Complex.real_smul]
    rw [hsmul, hF_smul z hz, Complex.norm_real, Real.norm_eq_abs]
  have hF0 : ∀ z ∈ Ω, F z 0 ≤ 0 := by
    intro z hz
    have h0 := hF_real_smul z hz 0 0
    simp at h0
    exact h0.le
  have hF_symm : ∀ z ∈ Ω, ∀ v : Cn n, F z (-v) = F z v := by
    intro z hz v
    simpa using hF_smul z hz (-1 : ℂ) v
  have hF_bd : ∀ z ∈ Ω, ∀ v : Cn n, F z v ≤ L * (‖v‖ / bdist Ω z) := by
    intro z hz v
    have hkr : kobayashiRoyden Ω z v ≤ ‖v‖ / bdist Ω z :=
      kobayashiRoyden_le_div_of_ball_subset
        (bdist_pos_of_isBounded hn hD.isOpen hb hz)
        (ball_bdist_subset_of_isOpen hD.isOpen hz) v
    exact (hF_equiv z hz v).1.trans (mul_le_mul_of_nonneg_left hkr hL_nn)
  have hm_F : IsMetricOn (integratedDist Ω F) Ω := by
    refine isMetricOn_integratedDist hF0 hF_symm
      (fun z hz v => by rw [hF_real_smul z hz 2 v]; norm_num)
      (fun x hx y hy => ?_)
      (fun x hx y hy hd0 => ?_)
    · obtain ⟨σ, hσ⟩ := exists_isAdmissibleCurve_of_isDomain hD hx hy
      exact ⟨σ, hσ, gaugeLength_ne_top_of_le_const_div_bdist hn hb hD hL_nn hF_bd hσ⟩
    · obtain ⟨L', _, hbd⟩ := hbi
      have hle : kobayashiDist Ω x y ≤ 0 := by
        have h := (hbd x hx y hy).2
        rw [hd0, mul_zero] at h
        exact h
      exact hm_kob.eq_of_dist_eq_zero hx hy
        (le_antisymm hle (kobayashiDist_nonneg Ω x y))
  have hprop_F : IsProperFor (integratedDist Ω F) Ω :=
    IsProperFor.of_biLipschitzEquivOn hbi hm_F hprop_kob
  have hmid_F : HasApproxMidpoints (integratedDist Ω F) Ω :=
    hasApproxMidpoints_integratedDist_of_le_const_div_bdist hn hb hD hF_real_smul hL_nn hF_bd
  have hgeo_F : IsGeodesicFor (integratedDist Ω F) Ω :=
    Cited.hopfRinow Ω (integratedDist Ω F) hm_F hmid_F hprop_F
  have hgh_iff : IsGromovHyperbolicFor (kobayashiDist Ω) Ω ↔
      IsGromovHyperbolicFor (integratedDist Ω F) Ω :=
    ⟨Cited.gromov_of_biLipschitz Ω (kobayashiDist Ω) (integratedDist Ω F) hgeo_kob hgeo_F hbi,
     Cited.gromov_of_biLipschitz Ω (integratedDist Ω F) (kobayashiDist Ω) hgeo_F hgeo_kob hbi.symm⟩
  exact ⟨hbi, hprop_F, hgeo_F, hgh_iff⟩

end InvariantDistAux

/-- Part 1 of Corollary 17.10: under the hypotheses of Corollary 17.8, the directional index
`α_dir(Ω)` equals `1 / M` (`M = (maxType Ω).toReal`) and its defining supremum is attained. -/
theorem cor_17_10_dirIndex {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) (hf : IsFiniteType Ω) :
    dirIndex Ω = 1 / (maxType Ω).toReal ∧ DirPowerBound (1 / dirIndex Ω) Ω := by
  obtain ⟨_, hM_lt, _, hdpb⟩ := cor_6_14_type_and_power hn Ω hb hc hs hf
  set M : ℝ := (maxType Ω).toReal
  have hM_pos : 0 < M := maxType_toReal_pos (by omega) hb hc.isDomain hM_lt
  have hinv_pos : 0 < 1 / M := one_div_pos.mpr hM_pos
  have hdpb_inv : DirPowerBound (1 / (1 / M)) Ω := by
    rwa [one_div_one_div]
  have hlo : 1 / M ≤ dirIndex Ω :=
    le_dirIndex (by omega) hc.isOpen hb hc.isDomain.nonempty hinv_pos hdpb_inv
  have hhi : dirIndex Ω ≤ 1 / M := by
    unfold dirIndex
    refine csSup_le ⟨1 / M, hinv_pos, hdpb_inv⟩ ?_
    rintro α ⟨hα_pos, hpow⟩
    obtain ⟨C, hC, hglob⟩ := (dirPowerBound_iff_global hb (one_div_pos.mpr hα_pos)).mp hpow
    have hglob' : ∀ z ∈ Ω, ∀ v : Cn n, v ≠ 0 → dirRadius Ω z v ≤ C * bdist Ω z ^ α := by
      simpa [one_div_one_div] using hglob
    have hone := lem_5_9_2 hn Ω hb hc hs C α hC hα_pos hglob'
    have hM_le : maxType Ω ≤ ENNReal.ofReal (1 / α) := maxType_le_iff.mpr hone
    have hM_real : M ≤ 1 / α := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM_le
      rwa [ENNReal.toReal_ofReal (one_div_nonneg.mpr hα_pos.le)] at h
    have hmul : α * M ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hα_pos).mp hM_real
    exact (le_div_iff₀ hM_pos).mpr hmul
  have heq : dirIndex Ω = 1 / M := le_antisymm hhi hlo
  refine ⟨heq, ?_⟩
  rw [heq, one_div_one_div]
  exact hdpb

/-- Part 2 of Corollary 17.10: under the hypotheses of Corollary 17.8, there is a collar threshold
`r_* > 0` such that for every initial collar depth `0 < r₀ ≤ r_*`, the normal expansion exponent
`λ_nor(Ω)` (`normalExpIndex Ω r₀`) equals `1 / M` (`M = (maxType Ω).toReal`) and its defining
supremum is attained. -/
theorem cor_17_10_normalExpIndex {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω)
    (hf : IsFiniteType Ω) :
    ∃ rstar : ℝ, 0 < rstar ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
      normalExpIndex Ω r₀ = 1 / (maxType Ω).toReal ∧
      ∃ C : ℝ, 0 < C ∧
        ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
          ∀ s t : ℝ, 0 ≤ s → s ≤ t →
            collarTransverseGauge Ω r₀ 1 s p v ≤
              C * Real.exp (-normalExpIndex Ω r₀ * (t - s)) *
                collarTransverseGauge Ω r₀ 1 t p v := by
  obtain ⟨_, hM_lt, hM_eq, _⟩ := cor_6_14_type_and_power hn Ω hb hc hs hf
  have hM₁_eq : maxPlaneType Ω 1 = maxType Ω := hM_eq.symm
  have hM₁_lt : maxPlaneType Ω 1 < ⊤ := hM₁_eq ▸ hM_lt
  have hM_pos : 0 < (maxType Ω).toReal := maxType_toReal_pos (by omega) hb hc.isDomain hM_lt
  have hinv_pos : 0 < 1 / (maxType Ω).toReal := one_div_pos.mpr hM_pos
  have hcs : HasComplexSupports Ω := Cited.cconvex_hasComplexSupports Ω hb hc
  obtain ⟨rstar, hrstar_pos, hrstar⟩ :=
    thm_4_1_sharp_exponent Ω hb hc.isDomain hs hcs 1 le_rfl (by omega) hM₁_lt
  refine ⟨rstar, hrstar_pos, fun r₀ hr₀_pos hr₀_le => ?_⟩
  obtain ⟨hatt, hno⟩ := hrstar r₀ hr₀_pos hr₀_le
  rw [hM₁_eq] at hatt hno
  let S : Set ℝ := {lam : ℝ | 0 < lam ∧ ∃ C : ℝ, 0 < C ∧
    ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
      ∀ s t : ℝ, 0 ≤ s → s ≤ t →
        collarTransverseGauge Ω r₀ 1 s p v ≤
          C * Real.exp (-lam * (t - s)) * collarTransverseGauge Ω r₀ 1 t p v}
  have hmem : 1 / (maxType Ω).toReal ∈ S := ⟨hinv_pos, hatt⟩
  have hub : ∀ lam ∈ S, lam ≤ 1 / (maxType Ω).toReal := by
    rintro lam ⟨_, hC⟩
    by_contra! hgt
    exact hno lam hgt hC
  have heq : normalExpIndex Ω r₀ = 1 / (maxType Ω).toReal :=
    le_antisymm (csSup_le ⟨_, hmem⟩ hub) (le_csSup ⟨1 / (maxType Ω).toReal, hub⟩ hmem)
  refine ⟨heq, ?_⟩
  rwa [heq]

/-- Part 3 of Corollary 17.10: under the hypotheses of Corollary 17.8, the subelliptic exponent
`ε_sub(Ω)` in degree 1 equals `1 / M` (`M = (maxType Ω).toReal`). -/
theorem cor_17_10_subellipticIndex {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω)
    (hf : IsFiniteType Ω) :
    subellipticIndex Ω = 1 / (maxType Ω).toReal := by
  obtain ⟨_, hM_lt⟩ := cor_17_8_maxType hn Ω hb hc hs hf
  set M : ℝ := (maxType Ω).toReal
  have hM_pos : 0 < M := maxType_toReal_pos (by omega) hb hc.isDomain hM_lt
  have hinv_pos : 0 < 1 / M := one_div_pos.mpr hM_pos
  let S : Set ℝ := {ε : ℝ | 0 < ε ∧ SubellipticEstimate Ω 0 ε}
  have hhalf_pos : 0 < 1 / (2 * M) := by positivity
  have hhalf_lt : 1 / (2 * M) < 1 / M :=
    one_div_lt_one_div_of_lt hM_pos (by linarith)
  have hhalf_mem : 1 / (2 * M) ∈ S :=
    ⟨hhalf_pos, cor_17_8_subelliptic hn Ω hb hc hs hf 0 (by omega) (1 / (2 * M)) hhalf_pos hhalf_lt⟩
  have hub : ∀ ε ∈ S, ε ≤ 1 / M := by
    rintro ε ⟨hε_pos, hsub⟩
    by_contra! hgt
    have hε_le_half : ε ≤ 1 / 2 := by
      by_contra! hgt_half
      exact lem_17_5 hn Ω hb hc.isDomain hs ε hgt_half hsub
    set s : ℝ := (1 / M + ε) / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_gt : 1 / M < s := by dsimp [s]; linarith
    have hs_lt_min : s < min ε (1 / 2) := lt_min (by dsimp [s]; linarith) (by dsimp [s]; linarith)
    have hone := thm_17_3_oneType hn Ω hb hc hs ε hε_pos hsub s hs_pos hs_lt_min
    have hM_le : maxType Ω ≤ ENNReal.ofReal (1 / s) := maxType_le_iff.mpr hone
    have hM_real : M ≤ 1 / s := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hM_le
      rwa [ENNReal.toReal_ofReal (one_div_nonneg.mpr hs_pos.le)] at h
    have hs_le : s ≤ 1 / M := by
      have hmul : s * M ≤ 1 := by
        rw [mul_comm]
        exact (le_div_iff₀ hs_pos).mp hM_real
      exact (le_div_iff₀ hM_pos).mpr hmul
    linarith
  have hbdd : BddAbove S := ⟨1 / M, hub⟩
  have hhi : subellipticIndex Ω ≤ 1 / M := csSup_le ⟨_, hhalf_mem⟩ hub
  have hlo : 1 / M ≤ subellipticIndex Ω := by
    by_contra! hlt
    have hsup_pos : 0 < subellipticIndex Ω := hhalf_pos.trans_le (le_csSup hbdd hhalf_mem)
    set s : ℝ := (subellipticIndex Ω + 1 / M) / 2
    have hs_pos : 0 < s := by dsimp [s]; linarith
    have hs_lt : s < 1 / M := by dsimp [s]; linarith
    have hs_mem : s ∈ S :=
      ⟨hs_pos, cor_17_8_subelliptic hn Ω hb hc hs hf 0 (by omega) s hs_pos hs_lt⟩
    have hs_le : s ≤ subellipticIndex Ω := le_csSup hbdd hs_mem
    dsimp [s] at hs_le
    linarith
  exact le_antisymm hhi hlo

/-- Section 17.2 ("Other invariant distances"): on any bounded `ℂ`-convex domain `Ω ⊂ ℂⁿ`
(`n ≥ 1`), the integrated Carathéodory distance `d_{γ,Ω}` and the Bergman distance `d_{B,Ω}` are
proper geodesic metrics bi-Lipschitz equivalent to `k_Ω`; consequently Gromov hyperbolicity of
`(Ω, k_Ω)` is equivalent to Gromov hyperbolicity of `(Ω, d_{B,Ω})` and of `(Ω, d_{γ,Ω})`. -/
theorem cor_17_10_invariant_dists {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n))
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω) :
    BiLipschitzEquivOn (kobayashiDist Ω) (bergmanDist Ω) Ω ∧
    BiLipschitzEquivOn (kobayashiDist Ω) (caratheodoryDist Ω) Ω ∧
    IsProperFor (bergmanDist Ω) Ω ∧ IsGeodesicFor (bergmanDist Ω) Ω ∧
    IsProperFor (caratheodoryDist Ω) Ω ∧ IsGeodesicFor (caratheodoryDist Ω) Ω ∧
    (IsGromovHyperbolicFor (kobayashiDist Ω) Ω ↔ IsGromovHyperbolicFor (bergmanDist Ω) Ω) ∧
    (IsGromovHyperbolicFor (kobayashiDist Ω) Ω ↔ IsGromovHyperbolicFor (caratheodoryDist Ω) Ω) := by
  have hcara_pkg := invariantDist_package_of_equiv_kobayashiRoyden hn Ω hb hc
    (caratheodoryReiffen Ω)
    (fun z hz c v => caratheodoryReiffen_smul hc.isOpen hz c v)
    (L := 4) (by norm_num)
    (fun z hz v => by
      refine ⟨?_, ?_⟩
      · calc caratheodoryReiffen Ω z v
            ≤ kobayashiRoyden Ω z v := caratheodoryReiffen_le_kobayashiRoyden hc.isOpen hz v
          _ ≤ 4 * kobayashiRoyden Ω z v := by linarith [kobayashiRoyden_nonneg Ω z v]
      · rcases eq_or_ne v 0 with rfl | hv
        · simp [kobayashiRoyden_zero hz]
        · calc kobayashiRoyden Ω z v
              ≤ dirSupportGauge Ω z v := kobayashiRoyden_le_dirSupportGauge hc.isOpen hb hz v
            _ = ‖v‖ / dirRadius Ω z v := rfl
            _ = (4 * ‖v‖) / (4 * dirRadius Ω z v) := (mul_div_mul_left _ _ (by norm_num)).symm
            _ = 4 * (‖v‖ / (4 * dirRadius Ω z v)) := mul_div_assoc _ _ _
            _ ≤ 4 * caratheodoryReiffen Ω z v :=
                mul_le_mul_of_nonneg_left (Cited.npz_caratheodory_lower Ω hb hc z hz v hv)
                  (by norm_num))
  obtain ⟨_, C_n, _, hC_n, hnpz⟩ := Cited.npz_bergmanMetric_equiv n hn
  have hcs : HasComplexSupports Ω := Cited.cconvex_hasComplexSupports Ω hb hc
  set L_B : ℝ := max 4 (4 * ((2 : ℝ) ^ n * C_n))
  have hL_B : 1 ≤ L_B := (by norm_num : (1 : ℝ) ≤ 4).trans (le_max_left _ _)
  have hberg_pkg := invariantDist_package_of_equiv_kobayashiRoyden hn Ω hb hc
    (bergmanMetric Ω)
    (fun z _ c v => bergmanMetric_smul Ω z c v)
    (L := L_B) hL_B
    (fun z hz v => by
      rcases eq_or_ne v 0 with rfl | hv
      · simp [kobayashiRoyden_zero hz]
      · obtain ⟨hβ_lo, hβ_hi⟩ := bergmanMetric_dirRadius_bounds hn hc.isOpen hb hcs hC_n.le hz hv
          (Cited.npz_caratheodory_lower Ω hb hc z hz v hv)
          (fun u hu => (hnpz Ω hb hc z hz u hu v).2)
        refine ⟨?_, ?_⟩
        · calc bergmanMetric Ω z v
              ≤ ((2 : ℝ) ^ n * C_n) * ‖v‖ / dirRadius Ω z v := hβ_hi
            _ = ((2 : ℝ) ^ n * C_n) * (‖v‖ / dirRadius Ω z v) := mul_div_assoc _ _ _
            _ = ((2 : ℝ) ^ n * C_n) * ((4 * ‖v‖) / (4 * dirRadius Ω z v)) := by
                rw [mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]
            _ = (4 * ((2 : ℝ) ^ n * C_n)) * (‖v‖ / (4 * dirRadius Ω z v)) := by
                rw [mul_div_assoc 4, ← mul_assoc, mul_comm ((2 : ℝ) ^ n * C_n) 4]
            _ ≤ (4 * ((2 : ℝ) ^ n * C_n)) * kobayashiRoyden Ω z v :=
                mul_le_mul_of_nonneg_left (Cited.npz_kobayashi_lower Ω hb hc z hz v hv)
                  (by positivity)
            _ ≤ L_B * kobayashiRoyden Ω z v :=
                mul_le_mul_of_nonneg_right (le_max_right _ _) (kobayashiRoyden_nonneg Ω z v)
        · calc kobayashiRoyden Ω z v
              ≤ dirSupportGauge Ω z v := kobayashiRoyden_le_dirSupportGauge hc.isOpen hb hz v
            _ = ‖v‖ / dirRadius Ω z v := rfl
            _ = (4 * ‖v‖) / (4 * dirRadius Ω z v) := (mul_div_mul_left _ _ (by norm_num)).symm
            _ = 4 * (‖v‖ / (4 * dirRadius Ω z v)) := mul_div_assoc _ _ _
            _ ≤ 4 * bergmanMetric Ω z v := mul_le_mul_of_nonneg_left hβ_lo (by norm_num)
            _ ≤ L_B * bergmanMetric Ω z v :=
                mul_le_mul_of_nonneg_right (le_max_left _ _) (bergmanMetric_nonneg Ω z v))
  rcases hberg_pkg with ⟨hbi_B, hprop_B, hgeo_B, hgh_B⟩
  rcases hcara_pkg with ⟨hbi_C, hprop_C, hgeo_C, hgh_C⟩
  exact ⟨hbi_B, hbi_C, hprop_B, hgeo_B, hprop_C, hgeo_C, hgh_B, hgh_C⟩

/-- [cor:critical] **Corollary 17.10** (Equality of the three critical exponents and Gromov
hyperbolicity of other invariant distances). Let `Ω ⋐ ℂⁿ`, `n ≥ 2`, be a bounded `ℂ`-convex domain
with `C^∞` boundary.
1. If `∂Ω` has finite D'Angelo one-type (`IsFiniteType Ω`), then there exists a collar threshold
 `r_* > 0` such that for every initial collar depth `0 < r₀ ≤ r_*`,
 `α_dir(Ω) = λ_nor(Ω) = ε_sub(Ω) = 1 / M` where `M = (maxType Ω).toReal`, and the suprema
 defining `α_dir(Ω)` and `λ_nor(Ω)` are attained.
2. Gromov hyperbolicity of `(Ω, k_Ω)` is equivalent to Gromov hyperbolicity of the Bergman distance
 `(Ω, d_{B,Ω})` and to Gromov hyperbolicity of the integrated Carathéodory distance
 `(Ω, d_{γ,Ω})`. -/
theorem cor_17_10 {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    (IsFiniteType Ω →
      ∃ rstar : ℝ, 0 < rstar ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ rstar →
        dirIndex Ω = normalExpIndex Ω r₀ ∧
        normalExpIndex Ω r₀ = subellipticIndex Ω ∧
        subellipticIndex Ω = 1 / (maxType Ω).toReal ∧
        DirPowerBound (1 / dirIndex Ω) Ω ∧
        (∃ C : ℝ, 0 < C ∧
          ∀ p ∈ frontier Ω, ∀ v : Cn n, (⟪outwardUnitNormal Ω p, v⟫_ℂ).re = 0 →
            ∀ s t : ℝ, 0 ≤ s → s ≤ t →
              collarTransverseGauge Ω r₀ 1 s p v ≤
                C * Real.exp (-normalExpIndex Ω r₀ * (t - s)) *
                  collarTransverseGauge Ω r₀ 1 t p v)) ∧
    (IsGromovHyperbolicFor (kobayashiDist Ω) Ω ↔ IsGromovHyperbolicFor (bergmanDist Ω) Ω) ∧
    (IsGromovHyperbolicFor (kobayashiDist Ω) Ω ↔ IsGromovHyperbolicFor (caratheodoryDist Ω) Ω) := by
  refine ⟨fun hf => ?_, ?_⟩
  · obtain ⟨hdir_eq, hdir_att⟩ := cor_17_10_dirIndex hn Ω hb hc hs hf
    obtain ⟨rstar, hrstar_pos, hrstar⟩ := cor_17_10_normalExpIndex hn Ω hb hc hs hf
    have hsub_eq := cor_17_10_subellipticIndex hn Ω hb hc hs hf
    refine ⟨rstar, hrstar_pos, fun r₀ hr₀_pos hr₀_le => ?_⟩
    obtain ⟨hnor_eq, hnor_att⟩ := hrstar r₀ hr₀_pos hr₀_le
    exact ⟨hdir_eq.trans hnor_eq.symm, hnor_eq.trans hsub_eq.symm, hsub_eq, hdir_att, hnor_att⟩
  · exact (cor_17_10_invariant_dists (by omega) Ω hb hc).2.2.2.2.2.2

end CConvexGromov.Paper
