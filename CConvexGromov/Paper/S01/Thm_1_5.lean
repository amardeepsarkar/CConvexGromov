import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Spectral
import CConvexGromov.Cited.NpzBergmanKernel
import CConvexGromov.Cited.BergmanReproducing
import CConvexGromov.Foundations.API.Bergman
import CConvexGromov.Paper.S13.Thm_13_1
import CConvexGromov.Paper.S15.Prop_15_6
import CConvexGromov.Paper.S15.Thm_15_5

/-!
# Theorem 1.5: Directional Power Geometry

Paper, §1.3, Theorem 1.5 (`[thm:directional]`): on a bounded `m`-`ℂ`-convex domain `D ⋐ ℂⁿ`
(`n ≥ 2`), for every `b > 1/2` there exists `C_b > 0` such that in every degree `1 ≤ q ≤ n`
the logarithmic zero-extension estimate `(1.10)` holds on `𝒱_q(D)`, the `∂̄`-Neumann operator
`N_q` is compact, and its eigenvalues satisfy `(1.11)`. Consequently, subelliptic estimates of
every gain `0 < s < 1/m` hold in every degree and `N_q ∈ 𝔖_p` for every `p > nm`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Paper

private lemma zeroExtensionEstimate_mono {n q : ℕ} {D : Set (Cn n)} {s b C₁ C₂ : ℝ}
    (hC : C₁ ≤ C₂) (h : ZeroExtensionEstimate D q s b C₁) :
    ZeroExtensionEstimate D q s b C₂ := fun u hu =>
  (h u hu).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hC (Qform_nonneg D u)))

private lemma isPseudoconvex_of_bounded_isCConvex {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)}
    (hb : Bornology.IsBounded D) (hcc : IsCConvex D) :
    IsPseudoconvex D := by
  obtain ⟨a_n, ha_n, hnpz⟩ := Cited.npz_bergmanKernel_lower n hn
  have hpsh := (Cited.bergmanKernel_reproducing D hcc.1.isOpen hb).2.1
  exact isPseudoconvex_of_bergmanKernel_lower hn hcc.1.isOpen hb hpsh ha_n (hnpz D hb hcc)

/-- Theorem 1.5, part 1 (equation `(1.10)`): on an `m`-`ℂ`-convex domain `D ⋐ ℂⁿ` (`n ≥ 2`), for
every `b > 1/2` there exists `C_b > 0` such that `‖E₀u‖²_{H^{1/m,-b}(ℝ²ⁿ)} ≤ C_b Q_D(u)` for all
`u ∈ 𝒱_{q+1}(D)` in every degree `0 ≤ q < n`. -/
theorem thm_1_5_1 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n)) (m : ℝ) (hD : IsMCConvex m D)
    (b : ℝ) (hb : 1 / 2 < b) :
    ∃ C_b : ℝ, 0 < C_b ∧ ∀ q : ℕ, q < n → ZeroExtensionEstimate D q (1 / m) b C_b := by
  rcases hD with ⟨hm_pos, hbnd, hcc, hpow⟩
  have hm_ge_two : 2 ≤ m := prop_15_6 hn D hbnd hcc.1 m hm_pos hpow
  rcases hpow with ⟨C₀, t₀, hC₀, ht₀, hdir⟩
  have hα₀ : 0 < 1 / m := one_div_pos.mpr hm_pos
  have hα₁ : 1 / m < 1 := (div_lt_one hm_pos).mpr (by linarith)
  let ρ : ℝ → ℝ := fun t => C₀ * t ^ (1 / m)
  have hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun _ _ => Or.inr hα₀.le)
  have hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t :=
    fun t ht => mul_pos hC₀ (Real.rpow_pos_of_pos ht.1 (1 / m))
  have hcollapse : ∀ z ∈ D, bdist D z < t₀ →
      ∃ u : Fin n → Cn n, IsMinimalBasisAt D z u ∧
        minimalBasisRadii D z u ⟨n - 1 - 0, by omega⟩ ≤ ρ (bdist D z) := by
    intro z hz hbd
    obtain ⟨u, hu⟩ := exists_isMinimalBasisAt hcc.1.isOpen hbnd hz
    let idx : Fin n := ⟨n - 1 - 0, by omega⟩
    have hu_ne : u idx ≠ 0 := by
      intro h0
      have h1 : ‖u idx‖ = 1 := hu.1.1 idx
      simp [h0] at h1
    exact ⟨u, hu, hdir z hz hbd (u idx) hu_ne⟩
  have hq_each := thm_15_5_2 D hbnd hcc 0 (by omega) t₀ ht₀ ρ hρ_cont hρ_pos hcollapse
    C₀ (1 / m) hC₀ hα₀ hα₁ (fun _ _ => le_rfl) b hb
  let c : Fin n → ℝ := fun j => Classical.choose (hq_each j.1 (Nat.zero_le j.1) j.2)
  have hc_spec : ∀ j : Fin n, 0 < c j ∧ ZeroExtensionEstimate D j.1 (1 / m) b (c j) :=
    fun j => Classical.choose_spec (hq_each j.1 (Nat.zero_le j.1) j.2)
  refine ⟨1 + ∑ j : Fin n, c j, ?_, ?_⟩
  · have hsum_nn : 0 ≤ ∑ j : Fin n, c j := Finset.sum_nonneg fun j _ => (hc_spec j).1.le
    linarith
  · intro q hq
    let j : Fin n := ⟨q, hq⟩
    have hcj_le : c j ≤ 1 + ∑ i : Fin n, c i := by
      have hle : c j ≤ ∑ i : Fin n, c i :=
        Finset.single_le_sum (fun i _ => (hc_spec i).1.le) (Finset.mem_univ j)
      linarith
    exact zeroExtensionEstimate_mono hcj_le (hc_spec j).2

/-- Theorem 1.5, part 2 (compactness and eigenvalue bound `(1.11)`): on an `m`-`ℂ`-convex domain
`D ⋐ ℂⁿ` (`n ≥ 2`), for every `b > 1/2` there exists `C_b > 0` such that in every degree
`0 ≤ q < n`, `N_{q+1}` is compact and `μ_j(N_{q+1}) ≤ C_b j^{-1/(nm)} [log(e + j)]^{2b}` for all
`j ≥ 1`. -/
theorem thm_1_5_2 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n)) (m : ℝ) (hD : IsMCConvex m D)
    (b : ℝ) (hb : 1 / 2 < b) :
    ∃ C_b : ℝ, 0 < C_b ∧ ∀ q : ℕ, q < n →
      IsCompactOp (dbarNeumannOp D q) ∧
      ∀ j : ℕ, 1 ≤ j →
        eigenvalueSeq (dbarNeumannOp D q) j ≤
          C_b * (j : ℝ) ^ (-1 / ((n : ℝ) * m)) *
            (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) := by
  obtain ⟨C₁, _, hze⟩ := thm_1_5_1 hn D m hD b hb
  have hm_pos : 0 < m := hD.1
  have hbnd : Bornology.IsBounded D := hD.2.1
  have hcc : IsCConvex D := hD.2.2.1
  have hm_ge_two : 2 ≤ m := prop_15_6 hn D hbnd hcc.1 m hm_pos hD.2.2.2
  have hs : 0 < 1 / m ∧ 1 / m < 1 := ⟨one_div_pos.mpr hm_pos, (div_lt_one hm_pos).mpr (by linarith)⟩
  have hpc : IsPseudoconvex D := isPseudoconvex_of_bounded_isCConvex (by omega) hbnd hcc
  obtain ⟨C', hC'_pos, hspec⟩ := thm_13_1 n (1 / m) b C₁ (Metric.diam D) hs (by linarith)
  have hexp : -(1 / m) / (n : ℝ) = -1 / ((n : ℝ) * m) := by
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    have hm_ne : m ≠ 0 := hm_pos.ne'
    field_simp [hn_ne, hm_ne]
  refine ⟨C', hC'_pos, fun q hq => ?_⟩
  have hq_spec := hspec q hq D hbnd hpc le_rfl (hze q hq)
  refine ⟨hq_spec.1, fun j hj => ?_⟩
  simpa only [hexp] using hq_spec.2.1 j hj

/-- Theorem 1.5, part 3 (subelliptic gains and Schatten class membership): on an `m`-`ℂ`-convex
domain `D ⋐ ℂⁿ` (`n ≥ 2`), in every degree `0 ≤ q < n`, a subelliptic estimate holds for every
gain `0 < s < 1/m` and `N_{q+1} ∈ 𝔖_p` for every `p > nm`. -/
theorem thm_1_5_3 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n)) (m : ℝ) (hD : IsMCConvex m D) :
    (∀ q : ℕ, q < n → ∀ s : ℝ, 0 < s → s < 1 / m → SubellipticEstimate D q s) ∧
    (∀ q : ℕ, q < n → ∀ p : ℝ, (n : ℝ) * m < p →
      InSchattenClass p (dbarNeumannOp D q)) := by
  obtain ⟨C₁, hC₁_pos, hze⟩ := thm_1_5_1 hn D m hD 1 (by norm_num)
  constructor
  · intro q hq s _hs_pos hs_lt
    obtain ⟨M, hM_pos, hM⟩ := exists_restrSobolevNormSq_le_sobolevNormSq_of_lt hs_lt 1
    refine ⟨M * C₁, mul_pos hM_pos hC₁_pos, fun u hu => ?_⟩
    calc restrSobolevNormSq D s u
        ≤ ENNReal.ofReal M * sobolevNormSq (1 / m) 1 u := hM D u
      _ ≤ ENNReal.ofReal M * ENNReal.ofReal (C₁ * Qform D u) := by
          gcongr
          exact hze q hq u hu
      _ = ENNReal.ofReal (M * (C₁ * Qform D u)) :=
          (ENNReal.ofReal_mul hM_pos.le).symm
      _ ≤ ENNReal.ofReal ((M * C₁) * (Qform D u + ‖u‖ ^ 2)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          have hMC₁ : 0 ≤ M * C₁ := (mul_pos hM_pos hC₁_pos).le
          have hnorm : 0 ≤ ‖u‖ ^ 2 := sq_nonneg ‖u‖
          linarith [mul_nonneg hMC₁ hnorm]
  · intro q hq p hp
    have hm_pos : 0 < m := hD.1
    have hbnd : Bornology.IsBounded D := hD.2.1
    have hcc : IsCConvex D := hD.2.2.1
    have hm_ge_two : 2 ≤ m := prop_15_6 hn D hbnd hcc.1 m hm_pos hD.2.2.2
    have hs : 0 < 1 / m ∧ 1 / m < 1 :=
      ⟨one_div_pos.mpr hm_pos, (div_lt_one hm_pos).mpr (by linarith)⟩
    have hpc : IsPseudoconvex D := isPseudoconvex_of_bounded_isCConvex (by omega) hbnd hcc
    obtain ⟨_, _, hspec⟩ := thm_13_1 n (1 / m) 1 C₁ (Metric.diam D) hs zero_le_one
    have hthresh : (n : ℝ) / (1 / m) < p := by
      have hm_ne : m ≠ 0 := hm_pos.ne'
      have heq : (n : ℝ) / (1 / m) = (n : ℝ) * m := by field_simp [hm_ne]
      rwa [heq]
    exact (hspec q hq D hbnd hpc le_rfl (hze q hq)).2.2 p hthresh

/-- [thm:directional] **Theorem 1.5** (directional power geometry). Let `D ⋐ ℂⁿ`, `n ≥ 2`, be
`m`-`ℂ`-convex. For every `b > 1/2` there exists `C_b > 0`, depending only on `D`, `m`, `b`, and
`n`, such that for every `0 ≤ q < n`:
1. `‖E₀u‖²_{H^{1/m,-b}(ℝ²ⁿ)} ≤ C_b Q_D(u)` for all `u ∈ 𝒱_{q+1}(D)` (`(1.10)`),
2. `N_{q+1}` is compact and `μ_j(N_{q+1}) ≤ C_b j^{-1/(nm)} [log(e + j)]^{2b}` for all `j ≥ 1`
 (`(1.11)`).
In particular, a subelliptic estimate of every gain `0 < s < 1/m` holds in every degree, and
`N_{q+1} ∈ 𝔖_p` for every `p > nm`. -/
theorem thm_1_5 {n : ℕ} (hn : 2 ≤ n) (D : Set (Cn n)) (m : ℝ) (hD : IsMCConvex m D) :
    (∀ b : ℝ, 1 / 2 < b → ∃ C_b : ℝ, 0 < C_b ∧ ∀ q : ℕ, q < n →
      ZeroExtensionEstimate D q (1 / m) b C_b ∧
      IsCompactOp (dbarNeumannOp D q) ∧
      ∀ j : ℕ, 1 ≤ j →
        eigenvalueSeq (dbarNeumannOp D q) j ≤
          C_b * (j : ℝ) ^ (-1 / ((n : ℝ) * m)) *
            (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b)) ∧
    (∀ q : ℕ, q < n → ∀ s : ℝ, 0 < s → s < 1 / m → SubellipticEstimate D q s) ∧
    (∀ q : ℕ, q < n → ∀ p : ℝ, (n : ℝ) * m < p →
      InSchattenClass p (dbarNeumannOp D q)) := by
  refine ⟨fun b hb => ?_, thm_1_5_3 hn D m hD⟩
  obtain ⟨C₁, hC₁_pos, h1⟩ := thm_1_5_1 hn D m hD b hb
  obtain ⟨C₂, _, h2⟩ := thm_1_5_2 hn D m hD b hb
  refine ⟨max C₁ C₂, lt_max_of_lt_left hC₁_pos, fun q hq => ?_⟩
  refine ⟨zeroExtensionEstimate_mono (le_max_left C₁ C₂) (h1 q hq), (h2 q hq).1, fun j _hj => ?_⟩
  refine ((h2 q hq).2 j _hj).trans ?_
  have hj_nn : 0 ≤ (j : ℝ) ^ (-1 / ((n : ℝ) * m)) :=
    Real.rpow_nonneg (Nat.cast_nonneg j) _
  have hlog_pos : 0 < Real.log (Real.exp 1 + (j : ℝ)) := by
    have hexp_le : Real.exp 1 ≤ Real.exp 1 + (j : ℝ) :=
      le_add_of_nonneg_right (Nat.cast_nonneg j)
    have h1_le : (1 : ℝ) ≤ Real.log (Real.exp 1 + (j : ℝ)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 + (j : ℝ)) := Real.log_le_log (Real.exp_pos 1) hexp_le
    linarith
  have hlog_nn : 0 ≤ (Real.log (Real.exp 1 + (j : ℝ))) ^ (2 * b) :=
    Real.rpow_nonneg hlog_pos.le _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C₁ C₂) hj_nn) hlog_nn

end CConvexGromov.Paper
