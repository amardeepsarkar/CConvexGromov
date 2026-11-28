import CConvexGromov.Cited.NpzBergmanKernel
import CConvexGromov.Cited.NpzBergmanMetric
import CConvexGromov.Cited.BergmanReproducing
import CConvexGromov.Foundations.API.Bergman
import CConvexGromov.Foundations.Bergman
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.DbarComplex
import CConvexGromov.Paper.S15.Cor_15_1
import CConvexGromov.Paper.S15.Lem_15_4

/-!
# Theorem 15.5: Partial Directional Collapse

Paper, §15.2, Theorem 15.5 (`[thm:partial-collapse]`): on a bounded `ℂ`-convex domain `D ⋐ ℂⁿ`,
if in paper degree `q + 1` (`0 ≤ q < n`) some minimal basis at each `z ∈ D` with `δ_D(z) < t₀`
satisfies `(15.9)` `τ_{n-q}(z) ≤ ρ(δ_D(z))` (in 0-based `Fin n` indexing, index `n - 1 - q`), then
the collar weighted `L²` estimate `(14.5)` holds in every degree `q' ≥ q`; if moreover
`ρ(t) ≤ C₀ t^α` with `0 < α < 1`, then the logarithmic zero-extension estimate `(14.6)` holds for
every `b > 1/2` in every degree `q' ≥ q`.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CConvexGromov.Paper

private lemma cconvex_bergman_inputs {n : ℕ} (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsCConvex D)
    (q : ℕ) (hq : q < n)
    (t₀ : ℝ) (ρ : ℝ → ℝ)
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (hcollapse : ∀ z ∈ D, bdist D z < t₀ →
      ∃ u : Fin n → Cn n, IsMinimalBasisAt D z u ∧
        minimalBasisRadii D z u ⟨n - 1 - q, by omega⟩ ≤ ρ (bdist D z)) :
    IsPseudoconvex D ∧
    (∃ A : ℝ, 0 < A ∧ ∀ z ∈ D, ∀ v : Cn n,
      ‖dFormReal (fun w => Real.log (bergmanKernelDiag D w)) z v‖ ^ 2 ≤
        A * bergmanMetricSq D z v) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ z ∈ D, bdist D z < t₀ → ∀ e : Fin (q + 1) → Cn n, Orthonormal ℂ e →
        c * (ρ (bdist D z)) ^ (-2 : ℝ) ≤ ∑ j : Fin (q + 1), bergmanMetricSq D z (e j)) := by
  have hn : 1 ≤ n := by omega
  have hD_open : IsOpen D := hD.1.1
  obtain ⟨a_n, ha_n, hK_npz⟩ := Cited.npz_bergmanKernel_lower n hn
  obtain ⟨c_n, _, hc_n, _, hβ_npz⟩ := Cited.npz_bergmanMetric_equiv n hn
  obtain ⟨A, hA, hsbg_all⟩ := lem_15_4 n
  have hpc : IsPseudoconvex D :=
    isPseudoconvex_of_bergmanKernel_lower hn hD_open hb
      (Cited.bergmanKernel_reproducing D hD_open hb).2.1 ha_n (hK_npz D hb hD)
  refine ⟨hpc, ⟨A, hA, (hsbg_all D hb hD).2.2⟩, ⟨c_n ^ 2, sq_pos_of_pos hc_n, ?_⟩⟩
  intro z hz hbz e he
  obtain ⟨u, hu, hu_rad⟩ := hcollapse z hz hbz
  have hbd_pos : 0 < bdist D z := bdist_pos_of_isBounded hn hD_open hb hz
  exact bergmanMetricSq_trace_lower_of_partial_collapse hq hu.1 hc_n
    (hρ_pos (bdist D z) ⟨hbd_pos, hbz⟩)
    (minimalBasisRadii_pos hn hD_open hb hz hu)
    (fun k hk => (hu.2.1 (Fin.le_def.mpr (by dsimp; omega))).trans hu_rad)
    (fun v => (hβ_npz D hb hD z hz u hu v).1) e he

/-- Theorem 15.5, part 1 (collar weighted `L²` estimate `(14.5)` under partial directional
collapse): if on `{z ∈ D : δ_D(z) < t₀}` some minimal basis satisfies `(15.9)` at 0-based index
`n - 1 - q`, then for every `a > 0`, `0 < t₁ < min t₀ 1`, and `q ≤ q' < n` there exists `C_a > 0`
such that the collar weighted `L²` integral on `{δ_D < t₁}` is integrable and bounded by
`C_a Q_D(u)` for all `u ∈ 𝒱_{q'+1}(D)`. -/
theorem thm_15_5_1 {n : ℕ} (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsCConvex D)
    (q : ℕ) (hq : q < n)
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (ρ : ℝ → ℝ) (hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀))
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (hcollapse : ∀ z ∈ D, bdist D z < t₀ →
      ∃ u : Fin n → Cn n, IsMinimalBasisAt D z u ∧
        minimalBasisRadii D z u ⟨n - 1 - q, by omega⟩ ≤ ρ (bdist D z)) :
    ∀ (a t₁ : ℝ), 0 < a → 0 < t₁ → t₁ < min t₀ 1 →
      ∀ (q' : ℕ), q ≤ q' → q' < n →
        ∃ C_a : ℝ, 0 < C_a ∧ ∀ u : L2Form n (q' + 1), InV D u →
          MeasureTheory.IntegrableOn
            (fun x =>
              (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
                ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a)))
            {x : Cn n | x ∈ D ∧ bdist D x < t₁} MeasureTheory.volume ∧
          (∫ x in {x : Cn n | x ∈ D ∧ bdist D x < t₁},
            (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
              ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a))) ≤
            C_a * Qform D u := by
  obtain ⟨hpc, ⟨A, hA, hsbg⟩, ⟨c, hc, heig⟩⟩ :=
    cconvex_bergman_inputs D hb hD q hq t₀ ρ hρ_pos hcollapse
  exact cor_15_1_1 D hb hpc A hA hsbg q hq t₀ c ht₀ hc ρ hρ_cont hρ_pos heig

/-- Theorem 15.5, part 2 (zero-extension estimate `(14.6)` under power-law partial collapse): if
moreover `ρ(t) ≤ C₀ t^α` on `(0, t₀)` with `C₀ > 0` and `0 < α < 1`, then for every `b > 1/2` and
every degree `q ≤ q' < n` there exists `C_b > 0` such that `ZeroExtensionEstimate D q' α b C_b`
holds. -/
theorem thm_15_5_2 {n : ℕ} (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsCConvex D)
    (q : ℕ) (hq : q < n)
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (ρ : ℝ → ℝ) (hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀))
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (hcollapse : ∀ z ∈ D, bdist D z < t₀ →
      ∃ u : Fin n → Cn n, IsMinimalBasisAt D z u ∧
        minimalBasisRadii D z u ⟨n - 1 - q, by omega⟩ ≤ ρ (bdist D z))
    (C₀ α : ℝ) (hC₀ : 0 < C₀) (hα₀ : 0 < α) (hα₁ : α < 1)
    (hρ_pow : ∀ t ∈ Set.Ioo 0 t₀, ρ t ≤ C₀ * t ^ α) :
    ∀ (b : ℝ), 1 / 2 < b → ∀ (q' : ℕ), q ≤ q' → q' < n →
      ∃ C_b : ℝ, 0 < C_b ∧ ZeroExtensionEstimate D q' α b C_b := by
  obtain ⟨hpc, ⟨A, hA, hsbg⟩, ⟨c, hc, heig⟩⟩ :=
    cconvex_bergman_inputs D hb hD q hq t₀ ρ hρ_pos hcollapse
  exact cor_15_1_2 D hb hpc A hA hsbg q hq t₀ c ht₀ hc ρ hρ_cont hρ_pos heig
    C₀ α hC₀ hα₀ hα₁ hρ_pow

/-- [thm:partial-collapse] **Theorem 15.5** (partial directional collapse). Let `D ⋐ ℂⁿ` be
`ℂ`-convex, let `0 ≤ q < n` (paper form degree `q + 1`), and let `ρ` be positive and continuous on
`(0, t₀)`. Suppose that for every `z ∈ D` with `δ_D(z) < t₀` some minimal basis at `z` satisfies
`(15.9)` `τ_{n-q}(z) ≤ ρ(δ_D(z))` (i.e. `minimalBasisRadii D z u ⟨n - 1 - q, _⟩ ≤ ρ(δ_D(z))` in
0-based `Fin n` indexing). Then:
1. For every `a > 0`, `0 < t₁ < min t₀ 1`, and `q ≤ q' < n`, there exists `C_a > 0` such that the
 collar weighted `L²` estimate `(14.5)` holds on `{z ∈ D : δ_D(z) < t₁}` (with explicit
 `IntegrableOn` witness) for all `u ∈ 𝒱_{q'+1}(D)`.
2. If moreover `ρ(t) ≤ C₀ t^α` on `(0, t₀)` with `C₀ > 0` and `0 < α < 1`, then for every
 `b > 1/2` and `q ≤ q' < n` there exists `C_b > 0` such that `ZeroExtensionEstimate D q' α b C_b`
 (`(14.6)`) holds. -/
theorem thm_15_5 {n : ℕ} (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hD : IsCConvex D)
    (q : ℕ) (hq : q < n)
    (t₀ : ℝ) (ht₀ : 0 < t₀)
    (ρ : ℝ → ℝ) (hρ_cont : ContinuousOn ρ (Set.Ioo 0 t₀))
    (hρ_pos : ∀ t ∈ Set.Ioo 0 t₀, 0 < ρ t)
    (hcollapse : ∀ z ∈ D, bdist D z < t₀ →
      ∃ u : Fin n → Cn n, IsMinimalBasisAt D z u ∧
        minimalBasisRadii D z u ⟨n - 1 - q, by omega⟩ ≤ ρ (bdist D z)) :
    (∀ (a t₁ : ℝ), 0 < a → 0 < t₁ → t₁ < min t₀ 1 →
      ∀ (q' : ℕ), q ≤ q' → q' < n →
        ∃ C_a : ℝ, 0 < C_a ∧ ∀ u : L2Form n (q' + 1), InV D u →
          MeasureTheory.IntegrableOn
            (fun x =>
              (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
                ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a)))
            {x : Cn n | x ∈ D ∧ bdist D x < t₁} MeasureTheory.volume ∧
          (∫ x in {x : Cn n | x ∈ D ∧ bdist D x < t₁},
            (∑ I : MultiIdx n (q' + 1), ‖((u.ofLp I : L2Fn n) : Cn n → ℂ) x‖ ^ 2) /
              ((ρ (bdist D x)) ^ 2 * (ell (bdist D x)) ^ (1 + a))) ≤
            C_a * Qform D u) ∧
    (∀ (C₀ α : ℝ), 0 < C₀ → 0 < α → α < 1 →
      (∀ t ∈ Set.Ioo 0 t₀, ρ t ≤ C₀ * t ^ α) →
      ∀ (b : ℝ), 1 / 2 < b → ∀ (q' : ℕ), q ≤ q' → q' < n →
        ∃ C_b : ℝ, 0 < C_b ∧ ZeroExtensionEstimate D q' α b C_b) := by
  exact ⟨thm_15_5_1 D hb hD q hq t₀ ht₀ ρ hρ_cont hρ_pos hcollapse,
    fun C₀ α hC₀ hα₀ hα₁ hρ_pow =>
      thm_15_5_2 D hb hD q hq t₀ ht₀ ρ hρ_cont hρ_pos hcollapse C₀ α hC₀ hα₀ hα₁ hρ_pow⟩

end CConvexGromov.Paper
