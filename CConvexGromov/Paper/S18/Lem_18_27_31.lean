import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Standard.KohnNirenberg.K25Fourier
import CConvexGromov.Paper.S18.Lem_18_27_17

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.31 (K2.9, `lem:K2-tanmul`): tangential multiplication for vectors and matrices

Lemma 18.27.31. Clause (a) is the matrix statement; clause (b)
is "in particular": the form versions for `θ u` (`mulForm`, any degree), `A z` (`k2MatL2`), and for a
vector `a` of coefficients `a w` (`k2SmulL2`), `a·z` (`k2DotL2`), `a ∧ z` (`k2WedgeL2`), `a ⌟ ζ`
(`k2ContrL2`). Each constant depends only on the coefficients (and `S`, `s`).

Proof: 17.4 for each coefficient, then the finite-sum bound `|||Σ_i x_i|||² ≤ 2^{#I} Σ_i |||x_i|||²`
(`k31_tanNormSq_sum_le`, by induction from `tanNormSq_add_le` of `K25Fourier`) for the sums.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal

/-- Finite sums: `|||Σ_{i ∈ I} x_i|||² ≤ 2^{#I} Σ_{i ∈ I} |||x_i|||²`. -/
lemma k31_tanNormSq_sum_le {n : ℕ} (e : Cn n) (s : ℝ) {ι : Type*} (I : Finset ι)
    (x : ι → L2Fn n) :
    tanNormSq e s (∑ i ∈ I, x i) ≤ 2 ^ I.card * ∑ i ∈ I, tanNormSq e s (x i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp [tanNormSq_zero]
  | insert a t ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    calc tanNormSq e s (x a + ∑ i ∈ t, x i)
        ≤ 2 * tanNormSq e s (x a) + 2 * tanNormSq e s (∑ i ∈ t, x i) := tanNormSq_add_le e s _ _
      _ ≤ 2 * tanNormSq e s (x a) + 2 * (2 ^ t.card * ∑ i ∈ t, tanNormSq e s (x i)) := by
          gcongr
      _ ≤ 2 ^ t.card * 2 * tanNormSq e s (x a) +
            2 ^ t.card * 2 * ∑ i ∈ t, tanNormSq e s (x i) := by
          refine add_le_add ?_ (le_of_eq (by ring))
          gcongr
          exact le_mul_of_one_le_left (zero_le) (one_le_pow₀ one_le_two)
      _ = 2 ^ (t.card + 1) * (tanNormSq e s (x a) + ∑ i ∈ t, tanNormSq e s (x i)) := by
          rw [pow_succ]; ring

/-- One row: if every `M_{a_l}` is bounded by `C` for the tangential norm, then
`|||Σ_l M_{a_l} w_l|||² ≤ 2^m C Σ_l |||w_l|||²`. -/
lemma k31_row {n m : ℕ} (e : Cn n) (s : ℝ) (a : Fin m → Cn n → ℂ) {C : ℝ}
    (hC : ∀ l w, tanNormSq e s (mulFn (a l) w) ≤ ENNReal.ofReal C * tanNormSq e s w)
    (w : Fin m → L2Fn n) :
    tanNormSq e s (∑ l, mulFn (a l) (w l)) ≤
      ENNReal.ofReal (2 ^ m * C) * ∑ l, tanNormSq e s (w l) := by
  refine (k31_tanNormSq_sum_le e s _ _).trans ?_
  rw [Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
  gcongr
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => hC l (w l)

/-- A coordinate of a 2-form is bounded by the whole form. -/
lemma k31_coeff2_le {n : ℕ} (e : Cn n) (s : ℝ) (ζ : L2Form n 2) (j k : Fin n) :
    tanNormSq e s (k2Coeff2 ζ j k) ≤ tanNormSqForm e s ζ := by
  have hI : ∀ I, tanNormSq e s (ζ.ofLp I) ≤ tanNormSqForm e s ζ := fun I =>
    Finset.single_le_sum (f := fun I => tanNormSq e s (ζ.ofLp I)) (fun _ _ => zero_le)
      (Finset.mem_univ I)
  rcases lt_trichotomy j k with h | rfl | h
  · rw [k2Coeff2_of_lt ζ h]; exact hI _
  · simp [tanNormSq_zero]
  · rw [k2Coeff2_of_gt ζ h, tanNormSq_neg]; exact hI _

/-- A coordinate of a vector is bounded by the whole vector. -/
lemma k31_coord_le {n : ℕ} (e : Cn n) (s : ℝ) (z : L2Form n 1) (k : Fin n) :
    tanNormSq e s (z.ofLp (singleIdx k)) ≤ tanNormSqForm e s z :=
  Finset.single_le_sum (f := fun I => tanNormSq e s (z.ofLp I)) (fun _ _ => zero_le)
    (Finset.mem_univ _)

/-- Node 18.27.31: multiplication by a matrix of `IsTanCoeff` functions is bounded for the
tangential norm, uniformly; the form versions. -/
theorem lem_18_27_31 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    -- (a)
    (∀ {m m' : ℕ} (A : Fin m → Fin m' → Cn n → ℂ), (∀ k l, IsTanCoeff S.e (A k l)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : Fin m' → L2Fn n) (k : Fin m),
        tanNormSq S.e s (∑ l, mulFn (A k l) (w l)) ≤
          ENNReal.ofReal C * ∑ l, tanNormSq S.e s (w l)) ∧
    -- (b)
    ((∀ θ : Cn n → ℂ, IsTanCoeff S.e θ → ∃ C : ℝ, 0 ≤ C ∧ ∀ (q : ℕ) (u : L2Form n q),
        tanNormSqForm S.e s (mulForm θ u) ≤ ENNReal.ofReal C * tanNormSqForm S.e s u) ∧
      (∀ A : Fin n → Fin n → Cn n → ℂ, (∀ k l, IsTanCoeff S.e (A k l)) → ∃ C : ℝ, 0 ≤ C ∧
        ∀ z : L2Form n 1,
          tanNormSqForm S.e s (k2MatL2 A z) ≤ ENNReal.ofReal C * tanNormSqForm S.e s z) ∧
      (∀ a : Fin n → Cn n → ℂ, (∀ k, IsTanCoeff S.e (a k)) → ∃ C : ℝ, 0 ≤ C ∧
        (∀ w : L2Fn n,
          tanNormSqForm S.e s (k2SmulL2 a w) ≤ ENNReal.ofReal C * tanNormSq S.e s w) ∧
        (∀ z : L2Form n 1,
          tanNormSq S.e s (k2DotL2 a z) ≤ ENNReal.ofReal C * tanNormSqForm S.e s z) ∧
        (∀ z : L2Form n 1,
          tanNormSqForm S.e s (k2WedgeL2 a z) ≤ ENNReal.ofReal C * tanNormSqForm S.e s z) ∧
        (∀ ζ : L2Form n 2,
          tanNormSqForm S.e s (k2ContrL2 a ζ) ≤ ENNReal.ofReal C * tanNormSqForm S.e s ζ))) := by
  -- 17.4 for one coefficient
  have hcoef : ∀ a : Cn n → ℂ, IsTanCoeff S.e a → ∃ C : ℝ, 0 ≤ C ∧
      ∀ w, tanNormSq S.e s (mulFn a w) ≤ ENNReal.ofReal C * tanNormSq S.e s w := by
    intro a ha
    obtain ⟨C, hC0, -, hC⟩ := lem_18_27_17 S.norm_e hs0.le hs1 ha
    exact ⟨C, hC0, hC⟩
  -- a uniform constant for a finite family
  have hfam : ∀ {ι : Type} [Fintype ι] (a : ι → Cn n → ℂ), (∀ l, IsTanCoeff S.e (a l)) →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ l w,
        tanNormSq S.e s (mulFn (a l) w) ≤ ENNReal.ofReal C * tanNormSq S.e s w := by
    intro ι _ a ha
    choose C hC0 hC using fun l => hcoef (a l) (ha l)
    refine ⟨∑ l, C l, Finset.sum_nonneg fun l _ => hC0 l, fun l w => (hC l w).trans ?_⟩
    gcongr
    exact Finset.single_le_sum (fun l _ => hC0 l) (Finset.mem_univ l)
  have hmono : ∀ {c K : ℝ}, c ≤ K → ∀ x : ℝ≥0∞, ENNReal.ofReal c * x ≤ ENNReal.ofReal K * x :=
    fun h x => by gcongr
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (a)
    intro m m' A hA
    obtain ⟨C, hC0, hC⟩ := hfam (fun p : Fin m × Fin m' => A p.1 p.2) fun p => hA p.1 p.2
    exact ⟨2 ^ m' * C, by positivity, fun w k => k31_row S.e s (A k) (fun l => hC (k, l)) w⟩
  · -- (b), `mulForm θ`
    intro θ hθ
    obtain ⟨C, hC0, hC⟩ := hcoef θ hθ
    refine ⟨C, hC0, fun q u => ?_⟩
    rw [tanNormSqForm, tanNormSqForm, Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => by rw [mulForm_ofLp]; exact hC _
  · -- (b), `k2MatL2`
    intro A hA
    obtain ⟨C, hC0, hC⟩ := hfam (fun p : Fin n × Fin n => A p.1 p.2) fun p => hA p.1 p.2
    refine ⟨n * (2 ^ n * C), by positivity, fun z => ?_⟩
    rw [k2d_tanNormSqForm_one, k2d_tanNormSqForm_one]
    simp only [k2d_matL2_ofLp]
    calc ∑ k, tanNormSq S.e s (∑ l, mulFn (A k l) (z.ofLp (singleIdx l)))
        ≤ ∑ _k : Fin n, ENNReal.ofReal (2 ^ n * C) *
            ∑ l, tanNormSq S.e s (z.ofLp (singleIdx l)) :=
          Finset.sum_le_sum fun k _ => k31_row S.e s (A k) (fun l => hC (k, l)) _
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast, mul_assoc]
  · -- (b), the vector `a`
    intro a ha
    obtain ⟨C, hC0, hC⟩ := hfam a ha
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have h2n : (0 : ℝ) ≤ 2 ^ n := by positivity
    set K : ℝ := n * C + 2 ^ n * C + n * (n * (4 * C)) + n * (2 ^ n * C * n) with hK
    have hnC : 0 ≤ (n : ℝ) * C := mul_nonneg hn hC0
    have h2C : 0 ≤ (2 : ℝ) ^ n * C := mul_nonneg h2n hC0
    have h4C : 0 ≤ (n : ℝ) * (n * (4 * C)) := by positivity
    have h5C : 0 ≤ (n : ℝ) * (2 ^ n * C * n) := by positivity
    refine ⟨K, by positivity, ?_, ?_, ?_, ?_⟩
    · -- `a w`
      intro w
      rw [k2d_tanNormSqForm_one]
      simp only [k2d_smulL2_ofLp]
      calc ∑ k, tanNormSq S.e s (mulFn (a k) w)
          ≤ ∑ _k : Fin n, ENNReal.ofReal C * tanNormSq S.e s w :=
            Finset.sum_le_sum fun k _ => hC k w
        _ = ENNReal.ofReal (n * C) * tanNormSq S.e s w := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.ofReal_mul hn, ENNReal.ofReal_natCast, mul_assoc]
        _ ≤ _ := hmono (by linarith) _
    · -- `a·z`
      intro z
      have h := k31_row S.e s a hC fun k => z.ofLp (singleIdx k)
      rw [← k2d_tanNormSqForm_one] at h
      exact h.trans (hmono (by linarith) _)
    · -- `a ∧ z`
      intro z
      rw [k2d_tanNormSqForm_two]
      simp only [k2d_k2Coeff2_wedgeL2]
      have hterm : ∀ j k : Fin n,
          (if j < k then tanNormSq S.e s (mulFn (a j) (z.ofLp (singleIdx k)) -
            mulFn (a k) (z.ofLp (singleIdx j))) else 0) ≤
          ENNReal.ofReal (4 * C) * tanNormSqForm S.e s z := by
        intro j k
        split_ifs
        · calc _ ≤ 2 * tanNormSq S.e s (mulFn (a j) (z.ofLp (singleIdx k))) +
                2 * tanNormSq S.e s (mulFn (a k) (z.ofLp (singleIdx j))) := tanNormSq_sub_le _ _ _ _
            _ ≤ 2 * (ENNReal.ofReal C * tanNormSqForm S.e s z) +
                2 * (ENNReal.ofReal C * tanNormSqForm S.e s z) := by
                gcongr
                · exact (hC j _).trans (by gcongr; exact k31_coord_le _ _ _ _)
                · exact (hC k _).trans (by gcongr; exact k31_coord_le _ _ _ _)
            _ = ENNReal.ofReal (4 * C) * tanNormSqForm S.e s z := by
                rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; ring
        · exact zero_le
      calc _ ≤ ∑ _j : Fin n, ∑ _k : Fin n, ENNReal.ofReal (4 * C) * tanNormSqForm S.e s z :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => hterm j k
        _ = ENNReal.ofReal (n * (n * (4 * C))) * tanNormSqForm S.e s z := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [ENNReal.ofReal_mul hn, ENNReal.ofReal_mul hn, ENNReal.ofReal_natCast]
            ring
        _ ≤ _ := hmono (by linarith) _
    · -- `a ⌟ ζ`
      intro ζ
      rw [k2d_tanNormSqForm_one]
      simp only [k2d_contrL2_ofLp]
      calc ∑ k, tanNormSq S.e s (∑ j, mulFn (a j) (k2Coeff2 ζ j k))
          ≤ ∑ k : Fin n, ENNReal.ofReal (2 ^ n * C) *
              ∑ j, tanNormSq S.e s (k2Coeff2 ζ j k) :=
            Finset.sum_le_sum fun k _ => k31_row S.e s a hC _
        _ ≤ ∑ _k : Fin n, ENNReal.ofReal (2 ^ n * C) *
              ∑ _j : Fin n, tanNormSqForm S.e s ζ := by
            gcongr with k _ j _
            exact k31_coeff2_le _ _ _ _ _
        _ = ENNReal.ofReal (n * (2 ^ n * C * n)) * tanNormSqForm S.e s ζ := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            rw [ENNReal.ofReal_mul hn, ENNReal.ofReal_mul h2C, ENNReal.ofReal_natCast]
            ring
        _ ≤ _ := hmono (by linarith) _

end CConvexGromov.Paper
