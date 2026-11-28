import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Cited.NpzCaratheodory
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Paper.S05.Lem_5_2
import CConvexGromov.Paper.S05.Lem_5_4
import CConvexGromov.Paper.S05.Prop_5_7

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Proposition 5.8: Near-boundary lower power estimate for the Carathéodory–Reiffen metric

Combining the height-distance decomposition in a uniform Lipschitz boundary chart (Lemma 5.4), the
one-depth power bound in complex-support directions (Proposition 5.7), the Nikolov–Pflug–Zwonek
Carathéodory comparison (`Cited.npz_caratheodory_lower`), and subadditivity of the Carathéodory
metric yields a uniform near-boundary lower bound `c * (bdist Ω z) ^ (-α) * ‖w‖ ≤ γ_Ω(z; w)` in
all directions `w ∈ ℂⁿ` with `0 < α < 1 / 2`.
-/

namespace CConvexGromov.Paper

open CConvexGromov

open scoped NNReal in
private lemma exists_normalized_support {n : ℕ} {Ω : Set (Cn n)} {p e : Cn n}
    {r_chart : ℝ} {K : ℝ≥0}
    (hs : HasComplexSupports Ω) (hp : p ∈ frontier Ω)
    (hp_chart : IsLipschitzBoundaryChart Ω p e r_chart K) :
    ∃ ℓ : Cn n →L[ℂ] ℂ, IsComplexSupport Ω ℓ (ℓ p) ∧ ℓ e = 1 := by
  obtain ⟨ℓ₀, hsupp₀⟩ := hs.exists_at hp
  have ht_pos : 0 < r_chart / 2 := half_pos hp_chart.pos
  have ht_abs : |r_chart / 2| < r_chart := by
    rw [abs_of_pos ht_pos]
    exact half_lt_self hp_chart.pos
  have hmem : p + ((r_chart / 2 : ℝ) : ℂ) • e ∈ Ω :=
    (hp_chart.line_mem_iff hp ht_abs).mpr ht_pos
  have hℓ₀e : ℓ₀ e ≠ 0 := by
    intro he0
    apply hsupp₀.apply_ne_of_mem hmem
    simp [map_add, map_smul, he0]
  let ℓ : Cn n →L[ℂ] ℂ := (ℓ₀ e)⁻¹ • ℓ₀
  have hℓe : ℓ e = 1 := by
    change (ℓ₀ e)⁻¹ * ℓ₀ e = 1
    exact inv_mul_cancel₀ hℓ₀e
  have hℓ_ne : ℓ ≠ 0 := by
    intro h0
    have : ℓ e = 0 := by simp [h0]
    rw [hℓe] at this
    exact one_ne_zero this
  have hdisj : ∀ z ∈ Ω, ℓ z ≠ ℓ p := by
    intro z hz heq
    apply hsupp₀.apply_ne_of_mem hz
    exact mul_left_cancel₀ (inv_ne_zero hℓ₀e) heq
  exact ⟨ℓ, IsComplexSupport.of_mem_frontier hℓ_ne hdisj hp, hℓe⟩

private lemma normal_lower_bound {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    {p e z : Cn n} {r : ℝ} {ℓ : Cn n →L[ℂ] ℂ}
    (hr : 0 < r) (hz : z ∈ Ω) (hz_eq : z = p + (r : ℂ) • e)
    (hsupp : IsComplexSupport Ω ℓ (ℓ p)) (hℓe : ℓ e = 1) (w : Cn n) :
    ‖ℓ w‖ ≤ 4 * r * caratheodoryReiffen Ω z w := by
  by_cases hlam : ℓ w = 0
  · rw [hlam, norm_zero]
    exact mul_nonneg (by positivity) (caratheodoryReiffen_nonneg Ω z w)
  · have hw : w ≠ 0 := by
      intro hw0
      apply hlam
      simp [hw0]
    have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hlam_pos : 0 < ‖ℓ w‖ := norm_pos_iff.mpr hlam
    have hdir_pos : 0 < dirRadius Ω z w := dirRadius_pos hc.isOpen hb hz hw
    have hdir_le : dirRadius Ω z w ≤ r * ‖w‖ / ‖ℓ w‖ := by
      by_contra hgt
      push Not at hgt
      let c_bad : ℂ := -(r : ℂ) / (ℓ w)
      let ζ_bad : ℂ := c_bad * (‖w‖ : ℂ)
      have hζ_norm : ‖ζ_bad‖ = r * ‖w‖ / ‖ℓ w‖ := by
        dsimp [ζ_bad, c_bad]
        rw [norm_mul, norm_div, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hr.le, Real.norm_of_nonneg hw_pos.le, div_mul_eq_mul_div]
      have hmem_bad : z + (ζ_bad / (‖w‖ : ℂ)) • w ∈ Ω :=
        mem_of_lt_dirRadius (hζ_norm.trans_lt hgt)
      have hwn : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_pos.ne'
      have hζ_div : ζ_bad / (‖w‖ : ℂ) = c_bad := mul_div_cancel_right₀ c_bad hwn
      rw [hζ_div] at hmem_bad
      apply hsupp.apply_ne_of_mem hmem_bad
      rw [hz_eq, map_add, map_add, map_smul, map_smul, hℓe, smul_eq_mul, smul_eq_mul, mul_one]
      have hcancel : c_bad * ℓ w = -(r : ℂ) := div_mul_cancel₀ (-(r : ℂ)) hlam
      rw [hcancel]
      ring
    have hnpz := Cited.npz_caratheodory_lower Ω hb hc z hz w hw
    have h1 : dirRadius Ω z w * ‖ℓ w‖ ≤ r * ‖w‖ := (le_div_iff₀ hlam_pos).mp hdir_le
    have h2 : ‖w‖ ≤ 4 * dirRadius Ω z w * caratheodoryReiffen Ω z w := by
      have hmul := (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hdir_pos)).mp hnpz
      linarith
    have h3 : dirRadius Ω z w * ‖ℓ w‖ ≤
        dirRadius Ω z w * (4 * r * caratheodoryReiffen Ω z w) := by
      calc dirRadius Ω z w * ‖ℓ w‖
          ≤ r * ‖w‖ := h1
        _ ≤ r * (4 * dirRadius Ω z w * caratheodoryReiffen Ω z w) :=
            mul_le_mul_of_nonneg_left h2 hr.le
        _ = dirRadius Ω z w * (4 * r * caratheodoryReiffen Ω z w) := by ring
    exact le_of_mul_le_mul_left h3 hdir_pos

open scoped NNReal in
private lemma tangential_lower_bound {n : ℕ} {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hc : IsCConvex Ω)
    {p e z w_T : Cn n} {r_chart r r₀ Cα α : ℝ} {K : ℝ≥0} {ℓ : Cn n →L[ℂ] ℂ}
    (hp : p ∈ frontier Ω) (hp_chart : IsLipschitzBoundaryChart Ω p e r_chart K)
    (hsupp : IsComplexSupport Ω ℓ (ℓ p))
    (hr_pos : 0 < r) (hr_le_r₀ : r ≤ r₀) (hz : z ∈ Ω) (hz_eq : z = p + (r : ℂ) • e)
    (h1depth : ∀ (p e : Cn n) (ℓ : Cn n →L[ℂ] ℂ) (v : Cn n),
      IsAdmissibleFrame Ω r_chart K p e ℓ v →
      ∀ r : ℝ, 0 < r → r ≤ r₀ → dirRadius Ω (p + (r : ℂ) • e) v ≤ Cα * r ^ α)
    (hw_T_ker : ℓ w_T = 0) :
    ‖w_T‖ ≤ 4 * Cα * r ^ α * caratheodoryReiffen Ω z w_T := by
  by_cases hw_T : w_T = 0
  · simp [hw_T]
  · have hw_pos : 0 < ‖w_T‖ := norm_pos_iff.mpr hw_T
    let v_u : Cn n := ((‖w_T‖ : ℂ)⁻¹) • w_T
    have hv_norm : ‖v_u‖ = 1 := by
      dsimp [v_u]
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hw_pos.le,
        inv_mul_cancel₀ hw_pos.ne']
    have hℓ_vu : ℓ v_u = 0 := by
      simp [v_u, map_smul, hw_T_ker]
    have hframe : IsAdmissibleFrame Ω r_chart K p e ℓ v_u :=
      ⟨hp, hp_chart, hsupp, hv_norm, hℓ_vu⟩
    have hdir_eq : dirRadius Ω z v_u = dirRadius Ω z w_T :=
      dirRadius_smul z (inv_ne_zero (Complex.ofReal_ne_zero.mpr hw_pos.ne'))
    have hdir_le : dirRadius Ω z w_T ≤ Cα * r ^ α := by
      rw [← hdir_eq, hz_eq]
      exact h1depth p e ℓ v_u hframe r hr_pos hr_le_r₀
    have hdir_pos : 0 < dirRadius Ω z w_T := dirRadius_pos hc.isOpen hb hz hw_T
    have hnpz := Cited.npz_caratheodory_lower Ω hb hc z hz w_T hw_T
    have h1 : ‖w_T‖ ≤ caratheodoryReiffen Ω z w_T * (4 * dirRadius Ω z w_T) :=
      (div_le_iff₀ (mul_pos (by norm_num : (0 : ℝ) < 4) hdir_pos)).mp hnpz
    have h2 : 4 * dirRadius Ω z w_T ≤ 4 * (Cα * r ^ α) := by linarith
    calc ‖w_T‖
        ≤ caratheodoryReiffen Ω z w_T * (4 * dirRadius Ω z w_T) := h1
      _ ≤ caratheodoryReiffen Ω z w_T * (4 * (Cα * r ^ α)) :=
          mul_le_mul_of_nonneg_left h2 (caratheodoryReiffen_nonneg Ω z w_T)
      _ = 4 * Cα * r ^ α * caratheodoryReiffen Ω z w_T := by ring

open scoped NNReal InnerProductSpace in
private lemma kobayashiRoyden_normal_le {n : ℕ} {Ω : Set (Cn n)}
    {p e z : Cn n} {r_chart r : ℝ} {K : ℝ≥0}
    (hp : p ∈ frontier Ω) (hp_chart : IsLipschitzBoundaryChart Ω p e r_chart K)
    (hr_pos : 0 < r) (hr_lt_half : r < r_chart / 2) (hz_eq : z = p + (r : ℂ) • e) :
    kobayashiRoyden Ω z e ≤ ((2 * (1 + (K : ℝ)))⁻¹ * r)⁻¹ := by
  obtain ⟨hr_chart, he_norm, g, hLip, hinv, hchart⟩ := hp_chart
  have hgp : g p = 0 := lipschitzChart_apply_eq_zero hp hr_chart he_norm hLip hinv hchart
  let c₀ : ℝ := (2 * (1 + (K : ℝ)))⁻¹
  have h2_1K_pos : 0 < 2 * (1 + (K : ℝ)) := by positivity
  have hc₀_pos : 0 < c₀ := inv_pos.mpr h2_1K_pos
  have hc₀_mul : c₀ * (2 * (1 + (K : ℝ))) = 1 := inv_mul_cancel₀ h2_1K_pos.ne'
  have hc₀_le_half : c₀ ≤ 1 / 2 := by nlinarith [NNReal.coe_nonneg K, hc₀_pos, hc₀_mul]
  have hKc₀_le : (K : ℝ) * c₀ ≤ 1 - c₀ := by nlinarith [NNReal.coe_nonneg K, hc₀_pos, hc₀_mul]
  have hcr_pos : 0 < c₀ * r := mul_pos hc₀_pos hr_pos
  let s : ℂ := ((c₀ * r : ℝ) : ℂ)
  let a : ℂ := (((c₀ * r)⁻¹ : ℝ) : ℂ)
  let f : ℂ → Cn n := fun ζ => z + (s * ζ) • e
  have ha_norm : ‖a‖ = (c₀ * r)⁻¹ := by
    dsimp [a]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hcr_pos.le)]
  change kobayashiRoyden Ω z e ≤ (c₀ * r)⁻¹
  rw [← ha_norm]
  refine kobayashiRoyden_le_of_disc f a ?_ ?_ (by simp [f]) ?_
  · exact ((differentiable_const z).add
      ((differentiable_id.const_mul s).smul_const e)).differentiableOn
  · intro ζ hζ
    rw [Metric.mem_ball, dist_zero_right] at hζ
    let η : ℂ := s * ζ
    have hs_norm : ‖s‖ = c₀ * r := by
      dsimp [s]
      rw [Complex.norm_real, Real.norm_of_nonneg hcr_pos.le]
    have hη_lt : ‖η‖ < c₀ * r := by
      dsimp [η]
      rw [norm_mul, hs_norm]
      exact mul_lt_of_lt_one_right hcr_pos hζ
    have hη_lt_r : ‖η‖ < r := by nlinarith
    have hfζ_eq : f ζ = p + ((r : ℂ) + η) • e := by
      simp only [f, hz_eq, η, add_smul]
      abel
    have hfζ_ball : f ζ ∈ Metric.ball p r_chart := by
      rw [Metric.mem_ball, dist_eq_norm, hfζ_eq, add_sub_cancel_left, norm_smul, he_norm, mul_one]
      have htri : ‖(r : ℂ) + η‖ ≤ r + ‖η‖ := by
        calc ‖(r : ℂ) + η‖ ≤ ‖(r : ℂ)‖ + ‖η‖ := norm_add_le _ _
          _ = r + ‖η‖ := by rw [Complex.norm_real, Real.norm_of_nonneg hr_pos.le]
      linarith
    rw [hchart (f ζ) hfζ_ball]
    have hre_coord : (⟪e, f ζ - p⟫_ℂ).re = r + η.re := by
      rw [hfζ_eq, add_sub_cancel_left, inner_smul_right, inner_self_eq_norm_sq_to_K, he_norm]
      simp [Complex.add_re]
    have h_re_im : (r : ℂ) + η = ((η.im : ℂ) * Complex.I) + ((r + η.re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [add_comm]
    have hfζ_decomp :
        f ζ = (p + ((η.im : ℂ) * Complex.I) • e) + ((r + η.re : ℝ) : ℂ) • e := by
      rw [hfζ_eq, h_re_im, add_smul, ← add_assoc]
    have hg_eq : g (f ζ) = g (p + ((η.im : ℂ) * Complex.I) • e) := by
      rw [hfζ_decomp, hinv]
    have hg_le : g (f ζ) ≤ (K : ℝ) * (c₀ * r) := by
      rw [hg_eq]
      have hlip := hLip.dist_le_mul (p + ((η.im : ℂ) * Complex.I) • e) p
      rw [Real.dist_eq, hgp, sub_zero, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_mul,
        Complex.norm_real, Complex.norm_I, Real.norm_eq_abs, he_norm, mul_one, mul_one] at hlip
      have him_le : |η.im| ≤ c₀ * r := (Complex.abs_im_le_norm η).trans hη_lt.le
      calc g (p + ((η.im : ℂ) * Complex.I) • e)
          ≤ |g (p + ((η.im : ℂ) * Complex.I) • e)| := le_abs_self _
        _ ≤ (K : ℝ) * |η.im| := hlip
        _ ≤ (K : ℝ) * (c₀ * r) := mul_le_mul_of_nonneg_left him_le (NNReal.coe_nonneg K)
    have hre_gt : (1 - c₀) * r < r + η.re := by
      have hre_abs : |η.re| < c₀ * r := (Complex.abs_re_le_norm η).trans_lt hη_lt
      have hre_lo : -(c₀ * r) < η.re := (abs_lt.mp hre_abs).1
      linarith
    have hK_le_re : (K : ℝ) * (c₀ * r) ≤ (1 - c₀) * r := by
      calc (K : ℝ) * (c₀ * r) = ((K : ℝ) * c₀) * r := by ring
        _ ≤ (1 - c₀) * r := mul_le_mul_of_nonneg_right hKc₀_le hr_pos.le
    rw [hre_coord]
    linarith
  · have hdf : HasDerivAt f (s • e) 0 := by
      simpa [f] using (((hasDerivAt_id (0 : ℂ)).const_mul s).smul_const e).const_add z
    rw [hdf.deriv, smul_smul]
    have has : a * s = 1 := by
      dsimp [a, s]
      norm_cast
      exact inv_mul_cancel₀ hcr_pos.ne'
    rw [has, one_smul]

/-- `[prop:caratheodory-power]` **Proposition 5.8** (Carathéodory power lower bound). Let `Ω ⋐ ℂⁿ`
be a bounded `ℂ`-convex domain with Lipschitz boundary (`HasLipschitzBoundary Ω`) such that
`(Ω, k_Ω)` is Gromov hyperbolic (`IsGromovHyperbolicFor (kobayashiDist Ω) Ω`). There exist an
exponent `0 < α < 1 / 2` and constants `c > 0` and `δ₀ > 0`, all depending only on `Ω` (chosen
before `z` and `w`), such that for every `z ∈ Ω` with `bdist Ω z < δ₀` and every `w ∈ ℂⁿ`,
`c * bdist Ω z ^ (-α) * ‖w‖ ≤ caratheodoryReiffen Ω z w`. -/
theorem prop_5_8 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hL : HasLipschitzBoundary Ω)
    (hG : IsGromovHyperbolicFor (kobayashiDist Ω) Ω) :
    ∃ α c δ₀ : ℝ, 0 < α ∧ α < 1 / 2 ∧ 0 < c ∧ 0 < δ₀ ∧
      ∀ z ∈ Ω, bdist Ω z < δ₀ → ∀ w : Cn n,
        c * bdist Ω z ^ (-α) * ‖w‖ ≤ caratheodoryReiffen Ω z w := by
  by_cases hn : 1 ≤ n
  · have hs : HasComplexSupports Ω := Cited.cconvex_hasComplexSupports Ω hb hc
    obtain ⟨r_chart, K, δ₁, hr_chart, hδ₁, _, hdecomp⟩ := lem_5_4 hn Ω hb hc hL
    obtain ⟨α, r₀, Cα, hα_pos, hα_lt, hr₀, hCα, h1depth⟩ :=
      prop_5_7_2 Ω hb hc hL hG r_chart K hr_chart
    let c₀ : ℝ := (2 * (1 + (K : ℝ)))⁻¹
    have hc₀_pos : 0 < c₀ := inv_pos.mpr (by positivity)
    let S_K : ℝ := Real.sqrt (1 + (K : ℝ) ^ 2)
    have hSK_pos : 0 < S_K := Real.sqrt_pos.mpr (by positivity)
    let r_max : ℝ := min r₀ (min (r_chart / 2) 1)
    have hrmax_pos : 0 < r_max := lt_min hr₀ (lt_min (half_pos hr_chart) zero_lt_one)
    let δ₀ : ℝ := min δ₁ (r_max / S_K)
    have hδ₀_pos : 0 < δ₀ := lt_min hδ₁ (div_pos hrmax_pos hSK_pos)
    let C₁ : ℝ := 4 * Cα * (1 + 4 / c₀) + 4
    have hC₁_pos : 0 < C₁ := by positivity
    have hSKα_pos : 0 < S_K ^ α := Real.rpow_pos_of_pos hSK_pos α
    let c : ℝ := (C₁ * S_K ^ α)⁻¹
    have hc_pos : 0 < c := inv_pos.mpr (mul_pos hC₁_pos hSKα_pos)
    refine ⟨α, c, δ₀, hα_pos, hα_lt, hc_pos, hδ₀_pos, ?_⟩
    intro z hz hbd w
    have hbd_pos : 0 < bdist Ω z := bdist_pos_of_isBounded hn hc.isOpen hb hz
    have hbd_δ₁ : bdist Ω z < δ₁ := hbd.trans_le (min_le_left _ _)
    have hbd_rmax : bdist Ω z < r_max / S_K := hbd.trans_le (min_le_right _ _)
    obtain ⟨p, e, r, hp, hp_chart, hr_pos, hz_eq, _, hr_le_SK⟩ := hdecomp z hz hbd_δ₁
    have hr_lt_rmax : r < r_max := by
      calc r ≤ S_K * bdist Ω z := hr_le_SK
        _ < S_K * (r_max / S_K) := mul_lt_mul_of_pos_left hbd_rmax hSK_pos
        _ = r_max := mul_div_cancel₀ r_max hSK_pos.ne'
    have hr_le_r₀ : r ≤ r₀ := (hr_lt_rmax.trans_le (min_le_left _ _)).le
    have hr_lt_half : r < r_chart / 2 :=
      hr_lt_rmax.trans_le ((min_le_right _ _).trans (min_le_left _ _))
    have hr_le_one : r ≤ 1 :=
      (hr_lt_rmax.trans_le ((min_le_right _ _).trans (min_le_right _ _))).le
    have hr_le_rα : r ≤ r ^ α := by
      calc r = r ^ (1 : ℝ) := (Real.rpow_one r).symm
        _ ≤ r ^ α := Real.rpow_le_rpow_of_exponent_ge hr_pos hr_le_one (by linarith)
    obtain ⟨ℓ, hsupp, hℓe⟩ := exists_normalized_support hs hp hp_chart
    let lam : ℂ := ℓ w
    let w_T : Cn n := w - lam • e
    have hw_T_ker : ℓ w_T = 0 := by simp [w_T, lam, map_sub, map_smul, hℓe]
    have hw_norm : ‖w‖ ≤ ‖w_T‖ + ‖lam‖ := by
      have hw_eq : w = w_T + lam • e := by simp [w_T]
      calc ‖w‖ = ‖w_T + lam • e‖ := congrArg norm hw_eq
        _ ≤ ‖w_T‖ + ‖lam • e‖ := norm_add_le _ _
        _ = ‖w_T‖ + ‖lam‖ := by rw [norm_smul, hp_chart.norm_e, mul_one]
    have h_norm : ‖lam‖ ≤ 4 * r * caratheodoryReiffen Ω z w :=
      normal_lower_bound hb hc hr_pos hz hz_eq hsupp hℓe w
    have h_tang : ‖w_T‖ ≤ 4 * Cα * r ^ α * caratheodoryReiffen Ω z w_T :=
      tangential_lower_bound hb hc hp hp_chart hsupp hr_pos hr_le_r₀ hz hz_eq h1depth hw_T_ker
    have hk_e : kobayashiRoyden Ω z e ≤ (c₀ * r)⁻¹ :=
      kobayashiRoyden_normal_le hp hp_chart hr_pos hr_lt_half hz_eq
    have hγ_neg_lam :
        caratheodoryReiffen Ω z ((-lam) • e) ≤ (4 / c₀) * caratheodoryReiffen Ω z w := by
      have hcr_pos : 0 < c₀ * r := mul_pos hc₀_pos hr_pos
      calc caratheodoryReiffen Ω z ((-lam) • e)
          = ‖-lam‖ * caratheodoryReiffen Ω z e :=
            caratheodoryReiffen_smul hc.isOpen hz (-lam) e
        _ = ‖lam‖ * caratheodoryReiffen Ω z e := by rw [norm_neg]
        _ ≤ ‖lam‖ * kobayashiRoyden Ω z e :=
            mul_le_mul_of_nonneg_left
              (caratheodoryReiffen_le_kobayashiRoyden hc.isOpen hz e) (norm_nonneg lam)
        _ ≤ ‖lam‖ * (c₀ * r)⁻¹ := mul_le_mul_of_nonneg_left hk_e (norm_nonneg lam)
        _ ≤ (4 * r * caratheodoryReiffen Ω z w) * (c₀ * r)⁻¹ :=
            mul_le_mul_of_nonneg_right h_norm (inv_nonneg.mpr hcr_pos.le)
        _ = (4 / c₀) * caratheodoryReiffen Ω z w := by
            rw [← div_eq_mul_inv]
            field_simp [hc₀_pos.ne', hr_pos.ne']
    have hγ_wT :
        caratheodoryReiffen Ω z w_T ≤ (1 + 4 / c₀) * caratheodoryReiffen Ω z w := by
      have hwT_add : w_T = w + (-lam) • e := by simp [w_T, sub_eq_add_neg]
      calc caratheodoryReiffen Ω z w_T
          = caratheodoryReiffen Ω z (w + (-lam) • e) := congrArg _ hwT_add
        _ ≤ caratheodoryReiffen Ω z w + caratheodoryReiffen Ω z ((-lam) • e) :=
            caratheodoryReiffen_add_le hc.isOpen hz w ((-lam) • e)
        _ ≤ caratheodoryReiffen Ω z w + (4 / c₀) * caratheodoryReiffen Ω z w :=
            add_le_add le_rfl hγ_neg_lam
        _ = (1 + 4 / c₀) * caratheodoryReiffen Ω z w := by ring
    have hrα_pos : 0 < r ^ α := Real.rpow_pos_of_pos hr_pos α
    have hγ_nonneg : 0 ≤ caratheodoryReiffen Ω z w := caratheodoryReiffen_nonneg Ω z w
    have hw_le_rα : ‖w‖ ≤ C₁ * r ^ α * caratheodoryReiffen Ω z w := by
      have h1 : ‖w_T‖ ≤ 4 * Cα * (1 + 4 / c₀) * r ^ α * caratheodoryReiffen Ω z w := by
        calc ‖w_T‖
            ≤ 4 * Cα * r ^ α * caratheodoryReiffen Ω z w_T := h_tang
          _ ≤ 4 * Cα * r ^ α * ((1 + 4 / c₀) * caratheodoryReiffen Ω z w) :=
              mul_le_mul_of_nonneg_left hγ_wT (by positivity)
          _ = 4 * Cα * (1 + 4 / c₀) * r ^ α * caratheodoryReiffen Ω z w := by ring
      have h2 : ‖lam‖ ≤ 4 * r ^ α * caratheodoryReiffen Ω z w := by
        calc ‖lam‖
            ≤ 4 * r * caratheodoryReiffen Ω z w := h_norm
          _ ≤ 4 * r ^ α * caratheodoryReiffen Ω z w :=
              mul_le_mul_of_nonneg_right (by linarith) hγ_nonneg
      calc ‖w‖
          ≤ ‖w_T‖ + ‖lam‖ := hw_norm
        _ ≤ 4 * Cα * (1 + 4 / c₀) * r ^ α * caratheodoryReiffen Ω z w +
              4 * r ^ α * caratheodoryReiffen Ω z w := add_le_add h1 h2
        _ = C₁ * r ^ α * caratheodoryReiffen Ω z w := by dsimp [C₁]; ring
    have hrα_le : r ^ α ≤ S_K ^ α * bdist Ω z ^ α := by
      calc r ^ α
          ≤ (S_K * bdist Ω z) ^ α := Real.rpow_le_rpow hr_pos.le hr_le_SK hα_pos.le
        _ = S_K ^ α * bdist Ω z ^ α := Real.mul_rpow hSK_pos.le hbd_pos.le
    have hw_le_bd : ‖w‖ ≤ (C₁ * S_K ^ α) * bdist Ω z ^ α * caratheodoryReiffen Ω z w := by
      calc ‖w‖
          ≤ C₁ * r ^ α * caratheodoryReiffen Ω z w := hw_le_rα
        _ ≤ C₁ * (S_K ^ α * bdist Ω z ^ α) * caratheodoryReiffen Ω z w :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hrα_le hC₁_pos.le) hγ_nonneg
        _ = (C₁ * S_K ^ α) * bdist Ω z ^ α * caratheodoryReiffen Ω z w := by ring
    have hbd_negα_pos : 0 < bdist Ω z ^ (-α) := Real.rpow_pos_of_pos hbd_pos (-α)
    calc c * bdist Ω z ^ (-α) * ‖w‖
        ≤ c * bdist Ω z ^ (-α) *
            ((C₁ * S_K ^ α) * bdist Ω z ^ α * caratheodoryReiffen Ω z w) :=
          mul_le_mul_of_nonneg_left hw_le_bd (mul_nonneg hc_pos.le hbd_negα_pos.le)
      _ = (c * (C₁ * S_K ^ α)) * (bdist Ω z ^ (-α) * bdist Ω z ^ α) *
            caratheodoryReiffen Ω z w := by ring
      _ = caratheodoryReiffen Ω z w := by
          have hc_cancel : c * (C₁ * S_K ^ α) = 1 :=
            inv_mul_cancel₀ (mul_pos hC₁_pos hSKα_pos).ne'
          have hbd_cancel : bdist Ω z ^ (-α) * bdist Ω z ^ α = 1 := by
            rw [← Real.rpow_add hbd_pos, neg_add_cancel, Real.rpow_zero]
          rw [hc_cancel, hbd_cancel, one_mul, one_mul]
  · have hn0 : n = 0 := by omega
    subst hn0
    refine ⟨1 / 4, 1, 1, by norm_num, by norm_num, zero_lt_one, zero_lt_one, ?_⟩
    intro z _ _ w
    rw [Subsingleton.elim w 0, norm_zero, mul_zero, caratheodoryReiffen_zero]

end CConvexGromov.Paper
