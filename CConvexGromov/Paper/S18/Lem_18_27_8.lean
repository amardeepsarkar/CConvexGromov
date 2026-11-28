import CConvexGromov.Standard.KohnNirenberg.Basic
import CConvexGromov.Paper.S18.Lem_18_27_2
import CConvexGromov.Paper.S18.Lem_18_27_4
import CConvexGromov.Paper.S18.Lem_18_27_5
import CConvexGromov.Paper.S18.Lem_18_27_6
import CConvexGromov.Paper.S18.Lem_18_27_7

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Global estimate for the canonical solution, node 18.27.8
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace

/-- The restriction norm of a finite sum is at most `2 ^ card` times the sum of the norms. -/
private lemma restrSobolevNormSq_sum_le {n q : ℕ} {ι : Type*} (D : Set (Cn n)) (a : ℝ)
    (s : Finset ι) (v : ι → L2Form n q) :
    restrSobolevNormSq D a (∑ i ∈ s, v i) ≤
      (2 : ℝ≥0∞) ^ s.card * ∑ i ∈ s, restrSobolevNormSq D a (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [restrSobolevNormSq_zero]
  | insert b t hb ih =>
    rw [Finset.sum_insert hb, Finset.sum_insert hb, Finset.card_insert_of_notMem hb]
    have h1 : (2 : ℝ≥0∞) ≤ 2 ^ (t.card + 1) := by
      calc (2 : ℝ≥0∞) = 2 ^ 1 := (pow_one _).symm
        _ ≤ 2 ^ (t.card + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    calc restrSobolevNormSq D a (v b + ∑ i ∈ t, v i)
        ≤ 2 * (restrSobolevNormSq D a (v b) + restrSobolevNormSq D a (∑ i ∈ t, v i)) :=
          restrSobolevNormSq_add_le D a _ _
      _ ≤ 2 * (restrSobolevNormSq D a (v b) +
            2 ^ t.card * ∑ i ∈ t, restrSobolevNormSq D a (v i)) := by gcongr
      _ = 2 * restrSobolevNormSq D a (v b) +
            2 ^ (t.card + 1) * ∑ i ∈ t, restrSobolevNormSq D a (v i) := by ring
      _ ≤ 2 ^ (t.card + 1) * restrSobolevNormSq D a (v b) +
            2 ^ (t.card + 1) * ∑ i ∈ t, restrSobolevNormSq D a (v i) := by gcongr
      _ = _ := by ring

/-- The global estimate: on a smoothly bounded pseudoconvex domain with a subelliptic estimate of
gain `0 < ε ≤ 1` in degree one, every `KNTriple D f u g` has `‖g‖²_{H^ε(D)} ≤ C ‖f‖²`. -/
theorem lem_18_27_8 {n : ℕ} (hn : 1 ≤ n) (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hpc : IsPseudoconvex D) (hs : HasSmoothBoundary D) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hsub : SubellipticEstimate D 0 ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
      restrSobolevNormSq D ε g ≤ ENNReal.ofReal (C * ‖f‖ ^ 2) := by
  classical
  obtain ⟨C₂, hC₂, hbd⟩ := lem_18_27_2 hn D hb hpc
  have hloc := fun p (hp : p ∈ frontier D) => lem_18_27_5 hn D hb hpc hs ε hε hε1 hsub p hp
  choose! r hr hrχ using hloc
  obtain ⟨χ₀, s, χ, hχ₀, hχs, hsum⟩ := lem_18_27_6 D hpc.isOpen hb r hr
  obtain ⟨C₀, hC₀, h0⟩ := lem_18_27_4 D hpc.isOpen χ₀ hχ₀
  have hCp : ∀ p ∈ s, ∃ C : ℝ, 0 < C ∧ ∀ (f u : L2Form n 1) (g : L2Form n 0),
      KNTriple D f u g →
        restrSobolevNormSq D ε (mulForm (χ p) g) ≤ ENNReal.ofReal (C * ‖f‖ ^ 2) :=
    fun p hp => hrχ p (hχs p hp).1 (χ p) (hχs p hp).2
  choose! Cb hCb hCbe using hCp
  have hSum : 0 ≤ ∑ p ∈ s, Cb p := Finset.sum_nonneg fun p hp => (hCb p hp).le
  refine ⟨2 * (C₀ * (C₂ ^ 2 + 1) + 2 ^ s.card * ∑ p ∈ s, Cb p), by positivity,
    fun f u g ht => ?_⟩
  have hgsupp : SupportedIn D g := ht.dbarStar_u.1
  -- decomposition of `g`
  let χ' : Option (Cn n) → Cn n → ℂ := fun o => o.elim χ₀ χ
  have hχ' : ∀ o ∈ Finset.insertNone s, Continuous (χ' o) ∧ HasCompactSupport (χ' o) := by
    intro o ho
    cases o with
    | none => exact ⟨hχ₀.contDiff.continuous, hχ₀.hasCompactSupport⟩
    | some p =>
      have hp : p ∈ s := by simpa using ho
      exact ⟨(hχs p hp).2.contDiff.continuous, (hχs p hp).2.hasCompactSupport⟩
  have hsum' : ∀ x ∈ D, ∑ o ∈ Finset.insertNone s, χ' o x = 1 := by
    intro x hx
    rw [Finset.sum_insertNone]
    exact hsum x hx
  have hdec : g = mulForm χ₀ g + ∑ p ∈ s, mulForm (χ p) g := by
    have := lem_18_27_7 D hpc.isOpen.measurableSet (Finset.insertNone s) χ' hχ' hsum' g hgsupp
    rw [Finset.sum_insertNone] at this
    exact this
  -- interior term
  have hg_le : ‖g‖ ^ 2 ≤ C₂ ^ 2 * ‖f‖ ^ 2 := by
    have := (hbd f u g ht).2
    calc ‖g‖ ^ 2 ≤ (C₂ * ‖f‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg g) this 2
      _ = C₂ ^ 2 * ‖f‖ ^ 2 := by ring
  have hint : restrSobolevNormSq D ε (mulForm χ₀ g) ≤
      ENNReal.ofReal (C₀ * (C₂ ^ 2 + 1) * ‖f‖ ^ 2) := by
    calc restrSobolevNormSq D ε (mulForm χ₀ g)
        ≤ sobolevNormSq ε 0 (mulForm χ₀ g) := restrSobolevNormSq_le_sobolevNormSq D ε _
      _ ≤ sobolevNormSq 1 0 (mulForm χ₀ g) := sobolevNormSq_mono_s hε1 0 _
      _ ≤ ENNReal.ofReal (C₀ * (‖g‖ ^ 2 + ‖f‖ ^ 2)) := h0 g f hgsupp ht.dbar_g
      _ ≤ ENNReal.ofReal (C₀ * (C₂ ^ 2 + 1) * ‖f‖ ^ 2) := by
          apply ENNReal.ofReal_le_ofReal
          nlinarith [sq_nonneg ‖f‖]
  -- boundary terms
  have hbdry : restrSobolevNormSq D ε (∑ p ∈ s, mulForm (χ p) g) ≤
      ENNReal.ofReal (2 ^ s.card * (∑ p ∈ s, Cb p) * ‖f‖ ^ 2) := by
    calc restrSobolevNormSq D ε (∑ p ∈ s, mulForm (χ p) g)
        ≤ (2 : ℝ≥0∞) ^ s.card * ∑ p ∈ s, restrSobolevNormSq D ε (mulForm (χ p) g) :=
          restrSobolevNormSq_sum_le D ε s _
      _ ≤ (2 : ℝ≥0∞) ^ s.card * ∑ p ∈ s, ENNReal.ofReal (Cb p * ‖f‖ ^ 2) := by
          gcongr with p hp
          exact hCbe p hp f u g ht
      _ = ENNReal.ofReal (2 ^ s.card * (∑ p ∈ s, Cb p) * ‖f‖ ^ 2) := by
          rw [← ENNReal.ofReal_sum_of_nonneg
            (fun p hp => mul_nonneg (hCb p hp).le (sq_nonneg _)), ← Finset.sum_mul]
          have h2 : (2 : ℝ≥0∞) ^ s.card = ENNReal.ofReal (2 ^ s.card) := by
            rw [ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat]
          rw [h2, ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  calc restrSobolevNormSq D ε g
      = restrSobolevNormSq D ε (mulForm χ₀ g + ∑ p ∈ s, mulForm (χ p) g) := by rw [← hdec]
    _ ≤ 2 * (restrSobolevNormSq D ε (mulForm χ₀ g) +
          restrSobolevNormSq D ε (∑ p ∈ s, mulForm (χ p) g)) :=
        restrSobolevNormSq_add_le D ε _ _
    _ ≤ 2 * (ENNReal.ofReal (C₀ * (C₂ ^ 2 + 1) * ‖f‖ ^ 2) +
          ENNReal.ofReal (2 ^ s.card * (∑ p ∈ s, Cb p) * ‖f‖ ^ 2)) := by gcongr
    _ = ENNReal.ofReal (2 * (C₀ * (C₂ ^ 2 + 1) + 2 ^ s.card * ∑ p ∈ s, Cb p) * ‖f‖ ^ 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        have key : ∀ X : ℝ, (2 : ℝ≥0∞) * ENNReal.ofReal X = ENNReal.ofReal (2 * X) := fun X => by
          rw [ENNReal.ofReal_mul (by norm_num)]; norm_num
        rw [key]
        congr 1
        ring

end CConvexGromov.Paper
