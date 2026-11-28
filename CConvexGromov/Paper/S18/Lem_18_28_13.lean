import CConvexGromov.Standard.NikolovAndreev.Defs
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Paper.S18.Lem_18_28_11

set_option autoImplicit false

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.NikolovAndreev MeasureTheory Filter Topology

/-- `[lem:N-case-boundary]` (18.28.13) Nearby points, both near the boundary: with a uniform
collar `(s₀, A, n̂)` (node 18.28.10), if `t = ‖x - y‖ > 0`, `32t ≤ s₀`, `δ(x) < 2t` and `δ(y) < 2t`,
then `k_Ω(x,y) ≤ log(32 e^(2A+1) t/√(δ(x)δ(y)))`. -/
theorem lem_18_28_13 {n : ℕ} (hn : 1 ≤ n) (Ω : Set (Cn n)) (hD : IsDomain Ω) (hb : Bornology.IsBounded Ω)
    {s₀ A : ℝ} {nhat : Cn n → Cn n} (hC : IsUniformCollar Ω s₀ A nhat)
    {x y : Cn n} (hx : x ∈ Ω) (hy : y ∈ Ω) (ht : 0 < ‖x - y‖) (hts : 32 * ‖x - y‖ ≤ s₀)
    (hδx : bdist Ω x < 2 * ‖x - y‖) (hδy : bdist Ω y < 2 * ‖x - y‖) :
    kobayashiDist Ω x y ≤
      Real.log (32 * Real.exp (2 * A + 1) * ‖x - y‖ / Real.sqrt (bdist Ω x * bdist Ω y)) := by
  have hΩo : IsOpen Ω := hD.1
  -- positivity of the boundary distances
  have hapos : 0 < bdist Ω x := bdist_pos_of_isBounded hn hΩo hb hx
  have hbpos : 0 < bdist Ω y := bdist_pos_of_isBounded hn hΩo hb hy
  -- feet on the boundary (node 10(e))
  obtain ⟨p, hp, hxp⟩ := hC.foot x hx (by linarith)
  obtain ⟨p', hp', hyp⟩ := hC.foot y hy (by linarith)
  -- node 11
  obtain ⟨h11i, h11ii, -⟩ := CConvexGromov.Paper.lem_18_28_11 Ω hD hb
  -- abbreviations
  generalize hadef : bdist Ω x = a at hapos hδx hxp ⊢
  generalize hbdef : bdist Ω y = b at hbpos hδy hyp ⊢
  generalize htdef : ‖x - y‖ = t at ht hts hδx hδy ⊢
  have h32 : 0 < 32 * t := by linarith
  -- the lifted points
  have hx'Ω : p + (32 * t) • nhat p ∈ Ω := hC.mem p hp _ h32 hts
  have hy'Ω : p' + (32 * t) • nhat p' ∈ Ω := hC.mem p' hp' _ h32 hts
  -- the two normal legs (node 10(c))
  have hkx : kobayashiDist Ω x (p + (32 * t) • nhat p) ≤ 1 / 2 * Real.log (32 * t / a) + A := by
    have h := hC.dist_le p hp a (32 * t) hapos (by linarith) hts
    rwa [← hxp] at h
  have hky : kobayashiDist Ω y (p' + (32 * t) • nhat p') ≤ 1 / 2 * Real.log (32 * t / b) + A := by
    have h := hC.dist_le p' hp' b (32 * t) hbpos (by linarith) hts
    rwa [← hyp] at h
  -- distance between the feet
  have hnp : ‖nhat p‖ = 1 := hC.norm_nhat p hp
  have hnp' : ‖nhat p'‖ = 1 := hC.norm_nhat p' hp'
  have hpp : ‖p - p'‖ ≤ t + a + b := by
    have e : p - p' = (x - y) - a • nhat p + b • nhat p' := by
      rw [hxp, hyp]; abel
    rw [e, ← htdef]
    calc ‖(x - y) - a • nhat p + b • nhat p'‖
        ≤ ‖(x - y) - a • nhat p‖ + ‖b • nhat p'‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + ‖a • nhat p‖ + ‖b • nhat p'‖ := by
          gcongr; exact norm_sub_le _ _
      _ = ‖x - y‖ + a + b := by
          rw [norm_smul, norm_smul, hnp, hnp', Real.norm_of_nonneg hapos.le,
            Real.norm_of_nonneg hbpos.le, mul_one, mul_one]
  have hpp5 : ‖p - p'‖ ≤ s₀ := by linarith
  have hnn : ‖nhat p - nhat p'‖ ≤ 1 / 16 := hC.nhat_close p hp p' hp' hpp5
  -- distance between the lifted points
  have hx'y' : ‖(p' + (32 * t) • nhat p') - (p + (32 * t) • nhat p)‖ ≤ 7 * t := by
    have e : (p' + (32 * t) • nhat p') - (p + (32 * t) • nhat p)
        = -((p - p') + (32 * t) • (nhat p - nhat p')) := by
      rw [smul_sub]; abel
    rw [e, norm_neg]
    calc ‖(p - p') + (32 * t) • (nhat p - nhat p')‖
        ≤ ‖p - p'‖ + ‖(32 * t) • (nhat p - nhat p')‖ := norm_add_le _ _
      _ = ‖p - p'‖ + 32 * t * ‖nhat p - nhat p'‖ := by
          rw [norm_smul, Real.norm_of_nonneg h32.le]
      _ ≤ (t + a + b) + 32 * t * (1 / 16) := by gcongr
      _ ≤ 7 * t := by linarith
  -- the crossing leg (node 11(i))
  have hball : Metric.ball (p + (32 * t) • nhat p) (16 * t) ⊆ Ω := by
    have hbd := hC.half_le_bdist p hp (32 * t) h32 hts
    refine subset_trans (Metric.ball_subset_ball ?_) (ball_bdist_subset hx'Ω)
    linarith
  obtain ⟨hkcross, -⟩ := h11i (p + (32 * t) • nhat p) (p' + (32 * t) • nhat p') (16 * t)
    (by linarith) hball (by linarith)
  have hkc : kobayashiDist Ω (p + (32 * t) • nhat p) (p' + (32 * t) • nhat p') ≤ 1 := by
    refine hkcross.trans ?_
    rw [div_le_one (by linarith)]
    linarith
  -- triangle inequality and symmetry
  have hhom : ∀ w ∈ Ω, ∀ v : Cn n,
      kobayashiRoyden Ω w ((2 : ℝ) • v) ≤ 2 * kobayashiRoyden Ω w v := by
    intro w hw v
    rw [kobayashiRoyden_real_smul hΩo hw, abs_two]
  have hneg : ∀ z ∈ Ω, ∀ v : Cn n, kobayashiRoyden Ω z (-v) = kobayashiRoyden Ω z v :=
    fun z hz v => kobayashiRoyden_neg hΩo hz v
  have htri : kobayashiDist Ω x y ≤
      kobayashiDist Ω x (p + (32 * t) • nhat p)
        + kobayashiDist Ω (p + (32 * t) • nhat p) (p' + (32 * t) • nhat p')
        + kobayashiDist Ω y (p' + (32 * t) • nhat p') := by
    have h1 : kobayashiDist Ω x y ≤ kobayashiDist Ω x (p + (32 * t) • nhat p)
        + kobayashiDist Ω (p + (32 * t) • nhat p) y :=
      integratedDist_triangle hhom (h11ii _ hx _ hx'Ω) (h11ii _ hx'Ω _ hy)
    have h2 : kobayashiDist Ω (p + (32 * t) • nhat p) y ≤
        kobayashiDist Ω (p + (32 * t) • nhat p) (p' + (32 * t) • nhat p')
        + kobayashiDist Ω (p' + (32 * t) • nhat p') y :=
      integratedDist_triangle hhom (h11ii _ hx'Ω _ hy'Ω) (h11ii _ hy'Ω _ hy)
    have h3 : kobayashiDist Ω (p' + (32 * t) • nhat p') y =
        kobayashiDist Ω y (p' + (32 * t) • nhat p') :=
      integratedDist_symm hneg _ _
    linarith
  -- the logarithms
  have hab : 0 < a * b := mul_pos hapos hbpos
  have hsq : 0 < Real.sqrt (a * b) := Real.sqrt_pos.mpr hab
  have hlog : Real.log (32 * Real.exp (2 * A + 1) * t / Real.sqrt (a * b)) =
      Real.log (32 * t) + (2 * A + 1) - 1 / 2 * Real.log a - 1 / 2 * Real.log b := by
    have e : 32 * Real.exp (2 * A + 1) * t = Real.exp (2 * A + 1) * (32 * t) := by ring
    rw [e, Real.log_div (by positivity) hsq.ne', Real.log_mul (Real.exp_pos _).ne' h32.ne',
      Real.log_exp, Real.log_sqrt hab.le, Real.log_mul hapos.ne' hbpos.ne']
    ring
  have hla : Real.log (32 * t / a) = Real.log (32 * t) - Real.log a :=
    Real.log_div h32.ne' hapos.ne'
  have hlb : Real.log (32 * t / b) = Real.log (32 * t) - Real.log b :=
    Real.log_div h32.ne' hbpos.ne'
  rw [hlog]
  rw [hla] at hkx
  rw [hlb] at hky
  linarith

end CConvexGromov.Paper
