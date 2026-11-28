import CConvexGromov.Standard.NpzCaratheodory.Basic
import CConvexGromov.Paper.S18.Lem_18_15_10
import CConvexGromov.Paper.S18.Lem_18_15_11
import CConvexGromov.Paper.S18.Lem_18_15_12
import CConvexGromov.Paper.S18.Lem_18_15_13

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NpzCaratheodory Metric Set MeasureTheory Real

/-- `[lem:R-koebe]` Sharp planar Carathéodory bound: on an open simply connected `U ⊂ ℂ` omitting
`c`, for every `t < 1` there is a holomorphic `F : U → 𝔻` with `F p = 0` and
`t ≤ 4 |c - p| |F'(p)|`. -/
theorem prop_18_12 {U : Set ℂ} (hUo : IsOpen U) (hUc : IsSimplyConnected U) {p : ℂ} (hp : p ∈ U)
    {c : ℂ} (hc : c ∉ U) {t : ℝ} (ht : t < 1) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F U ∧ MapsTo F U (ball 0 1) ∧ F p = 0 ∧
      t ≤ 4 * ‖c - p‖ * ‖deriv F p‖ := by
  have hU : U ≠ univ := fun h => hc (h ▸ mem_univ c)
  obtain ⟨F0, hF0⟩ := lem_18_15_13 hUo hUc hU hp
  by_cases ht0 : t ≤ 0
  · exact ⟨F0, hF0.1, hF0.2.1, hF0.2.2.2.1, ht0.trans (by positivity)⟩
  push Not at ht0
  -- the derivatives of disc embeddings at `p` are bounded (Schwarz)
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hUo p hp
  have hbound : ∀ F : ℂ → ℂ, IsDiscEmbedding U p F → ‖deriv F p‖ ≤ 1 / δ := by
    intro F hF
    refine Complex.norm_deriv_le_div_of_mapsTo_ball (hF.1.mono hball) ?_ hδ
    intro z hz
    rw [hF.2.2.2.1]
    exact ball_subset_closedBall (hF.2.1 (hball hz))
  have hSne : {x : ℝ | ∃ F : ℂ → ℂ, IsDiscEmbedding U p F ∧ x = ‖deriv F p‖}.Nonempty :=
    ⟨_, F0, hF0, rfl⟩
  have hSb : BddAbove {x : ℝ | ∃ F : ℂ → ℂ, IsDiscEmbedding U p F ∧ x = ‖deriv F p‖} :=
    ⟨1 / δ, by rintro x ⟨F, hF, rfl⟩; exact hbound F hF⟩
  have hspos : 0 < sSup {x : ℝ | ∃ F : ℂ → ℂ, IsDiscEmbedding U p F ∧ x = ‖deriv F p‖} :=
    lt_of_lt_of_le (norm_pos_iff.mpr (hF0.2.2.2.2 p hp)) (le_csSup hSb ⟨F0, hF0, rfl⟩)
  have hsqrt : 0 < √t := Real.sqrt_pos.mpr ht0
  have hs1 : √t < 1 := by
    rw [Real.sqrt_lt' one_pos]
    simpa using ht
  have hη : 1 < (1 + t) / (2 * √t) := by
    rw [lt_div_iff₀ (by positivity)]
    nlinarith [Real.sq_sqrt ht0.le, sq_pos_of_pos (sub_pos.mpr hs1)]
  obtain ⟨x, ⟨F, hF, rfl⟩, hx⟩ := exists_lt_of_lt_csSup hSne
    (div_lt_self hspos hη)
  have hFpos : 0 < ‖deriv F p‖ := norm_pos_iff.mpr (hF.2.2.2.2 p hp)
  have hx' : sSup {x : ℝ | ∃ F : ℂ → ℂ, IsDiscEmbedding U p F ∧ x = ‖deriv F p‖} * (2 * √t) <
      ‖deriv F p‖ * (1 + t) := by
    have h1 := (div_lt_iff₀ (lt_trans one_pos hη)).mp hx
    rw [← mul_div_assoc, lt_div_iff₀ (by positivity)] at h1
    exact h1
  have hcover : ball (0 : ℂ) t ⊆ F '' U := by
    intro w hw
    by_contra hnot
    have hw1 : w ∈ ball (0 : ℂ) 1 := ball_subset_ball ht.le hw
    obtain ⟨F', hF', heq⟩ := lem_18_15_11 hUo hUc hp hF hw1 hnot
    have hle := le_csSup hSb (show ‖deriv F' p‖ ∈
      {x : ℝ | ∃ F : ℂ → ℂ, IsDiscEmbedding U p F ∧ x = ‖deriv F p‖} from ⟨F', hF', rfl⟩)
    have hw0 : 0 < ‖w‖ := by
      rw [norm_pos_iff]
      rintro rfl
      exact hnot ⟨p, hp, hF.2.2.2.1⟩
    have hwt : ‖w‖ < t := mem_ball_zero_iff.mp hw
    have ha : 0 < √‖w‖ := Real.sqrt_pos.mpr hw0
    have hab : √‖w‖ < √t := Real.sqrt_lt_sqrt hw0.le hwt
    have hab1 : √‖w‖ * √t < 1 := by nlinarith
    have key : (1 + t) * (2 * √‖w‖) ≤ (1 + ‖w‖) * (2 * √t) := by
      nlinarith [Real.sq_sqrt hw0.le, Real.sq_sqrt ht0.le,
        mul_pos (sub_pos.mpr hab) (sub_pos.mpr hab1)]
    have h1 : ‖deriv F p‖ * (1 + ‖w‖) ≤
        sSup {x : ℝ | ∃ F : ℂ → ℂ, IsDiscEmbedding U p F ∧ x = ‖deriv F p‖} * (2 * √‖w‖) := by
      rw [← heq]
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    have e1 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ 2 * √t by positivity)
    have e2 := mul_lt_mul_of_pos_right hx' (show 0 < 2 * √‖w‖ by positivity)
    have e3 := mul_le_mul_of_nonneg_left key hFpos.le
    nlinarith
  obtain ⟨ψ, hψd, hψi, hψm, hψ0, hψder⟩ := lem_18_15_12 hUo hp hF ht0 hcover
  have hcψ : c ∉ ψ '' ball 0 t := by
    rintro ⟨w, hw, rfl⟩
    exact hc (hψm hw)
  have hk := lem_18_15_10 ht0 hψd hψi hcψ
  rw [hψ0] at hk
  refine ⟨F, hF.1, hF.2.1, hF.2.2.2.1, ?_⟩
  have hn : ‖deriv ψ 0‖ * ‖deriv F p‖ = 1 := by rw [← norm_mul, hψder, norm_one]
  calc t = t * (‖deriv ψ 0‖ * ‖deriv F p‖) := by rw [hn, mul_one]
    _ = (t * ‖deriv ψ 0‖) * ‖deriv F p‖ := by ring
    _ ≤ (4 * ‖c - p‖) * ‖deriv F p‖ := mul_le_mul_of_nonneg_right hk hFpos.le

end CConvexGromov.Paper

