import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Paper.S18.Lem_18_28_11

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- Helper for 18.28.14: the lift of a point along its normal to depth `s₀`. For `x ∈ Ω` with
`0 < δ(x) ≤ Δ` there is `x̃ ∈ Ω` with `δ(x̃) ≥ s₀/2` and `k_Ω(x, x̃) ≤ ½ log(Δ/δ(x)) + A`. -/
theorem lem_18_28_14_lift {n : ℕ} {Ω : Set (Cn n)} {s₀ A : ℝ} {nhat : Cn n → Cn n}
    (hC : IsUniformCollar Ω s₀ A nhat) {Δ : ℝ} (hΔ : s₀ ≤ Δ) {x : Cn n} (hx : x ∈ Ω)
    (hxpos : 0 < bdist Ω x) (hxΔ : bdist Ω x ≤ Δ) :
    ∃ x' ∈ Ω, s₀ / 2 ≤ bdist Ω x' ∧
      kobayashiDist Ω x x' ≤ 1 / 2 * Real.log (Δ / bdist Ω x) + A := by
  by_cases hlt : bdist Ω x < s₀
  · obtain ⟨p, hp, hxp⟩ := hC.foot x hx hlt
    refine ⟨p + s₀ • nhat p, hC.mem p hp s₀ hC.s₀_pos le_rfl,
      hC.half_le_bdist p hp s₀ hC.s₀_pos le_rfl, ?_⟩
    have h1 := hC.dist_le p hp (bdist Ω x) s₀ hxpos hlt.le le_rfl
    rw [← hxp] at h1
    have h2 : Real.log (s₀ / bdist Ω x) ≤ Real.log (Δ / bdist Ω x) :=
      Real.log_le_log (div_pos hC.s₀_pos hxpos) (div_le_div_of_nonneg_right hΔ hxpos.le)
    linarith
  · push Not at hlt
    refine ⟨x, hx, by linarith [hC.s₀_pos], ?_⟩
    rw [kobayashiDist_self hx]
    have : 0 ≤ Real.log (Δ / bdist Ω x) := Real.log_nonneg ((one_le_div hxpos).mpr hxΔ)
    linarith [hC.A_nonneg]

/-- `[lem:N-case-far]` (18.28.14) Points far apart: with a uniform collar `(s₀, A, n̂)` (node
18.28.10), a bound `M` for `k_Ω` on `{δ ≥ s₀/2}` (node 18.28.11) and an upper bound `Δ ≥ s₀` for
`δ` on `Ω`: `k_Ω(x,y) ≤ log(e^(2A+M) Δ/√(δ(x)δ(y)))` for all `x, y ∈ Ω`. -/
theorem lem_18_28_14 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n)) (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω)
    {s₀ A : ℝ} {nhat : Cn n → Cn n} (hC : IsUniformCollar Ω s₀ A nhat)
    {M : ℝ} (hM : ∀ x ∈ Ω, ∀ y ∈ Ω, s₀ / 2 ≤ bdist Ω x → s₀ / 2 ≤ bdist Ω y →
      kobayashiDist Ω x y ≤ M)
    {Δ : ℝ} (hΔ : s₀ ≤ Δ) (hΔΩ : ∀ x ∈ Ω, bdist Ω x ≤ Δ) :
    ∀ x ∈ Ω, ∀ y ∈ Ω,
      kobayashiDist Ω x y ≤
        Real.log (Real.exp (2 * A + M) * Δ / Real.sqrt (bdist Ω x * bdist Ω y)) := by
  intro x hx y hy
  have hΩo : IsOpen Ω := hD.1
  have hxpos : 0 < bdist Ω x := bdist_pos_of_isBounded hn hΩo hb hx
  have hypos : 0 < bdist Ω y := bdist_pos_of_isBounded hn hΩo hb hy
  have hΔpos : 0 < Δ := hC.s₀_pos.trans_le hΔ
  obtain ⟨x', hx', hx'b, hxx'⟩ := lem_18_28_14_lift hC hΔ hx hxpos (hΔΩ x hx)
  obtain ⟨y', hy', hy'b, hyy'⟩ := lem_18_28_14_lift hC hΔ hy hypos (hΔΩ y hy)
  have hcurve := (lem_18_28_11 Ω hD hb).2.1
  have hhom : ∀ w ∈ Ω, ∀ v : Cn n,
      kobayashiRoyden Ω w ((2 : ℝ) • v) ≤ 2 * kobayashiRoyden Ω w v := by
    intro w hw v
    rw [kobayashiRoyden_real_smul hΩo hw]
    norm_num
  have hsymm : ∀ z ∈ Ω, ∀ v : Cn n, kobayashiRoyden Ω z (-v) = kobayashiRoyden Ω z v :=
    fun z hz v => kobayashiRoyden_neg hΩo hz v
  have hy'y : kobayashiDist Ω y' y ≤ 1 / 2 * Real.log (Δ / bdist Ω y) + A := by
    have : kobayashiDist Ω y' y = kobayashiDist Ω y y' := integratedDist_symm hsymm y' y
    rw [this]
    exact hyy'
  have htri1 : kobayashiDist Ω x y ≤ kobayashiDist Ω x x' + kobayashiDist Ω x' y :=
    integratedDist_triangle hhom (hcurve x hx x' hx') (hcurve x' hx' y hy)
  have htri2 : kobayashiDist Ω x' y ≤ kobayashiDist Ω x' y' + kobayashiDist Ω y' y :=
    integratedDist_triangle hhom (hcurve x' hx' y' hy') (hcurve y' hy' y hy)
  have hmid : kobayashiDist Ω x' y' ≤ M := hM x' hx' y' hy' hx'b hy'b
  have hxy : 0 < bdist Ω x * bdist Ω y := mul_pos hxpos hypos
  have hlog : Real.log (Real.exp (2 * A + M) * Δ / Real.sqrt (bdist Ω x * bdist Ω y)) =
      1 / 2 * Real.log (Δ / bdist Ω x) + A + M + (1 / 2 * Real.log (Δ / bdist Ω y) + A) := by
    rw [Real.log_div (mul_pos (Real.exp_pos _) hΔpos).ne' (Real.sqrt_pos.mpr hxy).ne',
      Real.log_mul (Real.exp_pos _).ne' hΔpos.ne', Real.log_exp, Real.log_sqrt hxy.le,
      Real.log_mul hxpos.ne' hypos.ne', Real.log_div hΔpos.ne' hxpos.ne',
      Real.log_div hΔpos.ne' hypos.ne']
    ring
  rw [hlog]
  linarith

end CConvexGromov.Paper
