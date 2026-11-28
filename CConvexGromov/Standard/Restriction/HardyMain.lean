import CConvexGromov.Standard.Restriction.Hardy

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Restriction / zero extension: the fractional Hardy inequality (summation over the layers)
-/

namespace CConvexGromov.Standard.Restriction

open CConvexGromov MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- Far from the graph the weight is at most `1`. -/
lemma lintegral_far_le {h : Cn n → ℝ} (hm : Measurable h) {s : ℝ} (hs : 0 < s)
    (F : Cn n → ℂ) :
    ∫⁻ y in {y | 1 < h y}, ‖F y‖ₑ ^ 2 * ENNReal.ofReal (h y ^ (-(2 * s))) ≤
      ∫⁻ x, ‖F x‖ₑ ^ 2 := by
  have hmeas : MeasurableSet {y : Cn n | 1 < h y} := measurableSet_lt measurable_const hm
  refine (setLIntegral_mono' hmeas fun y hy => ?_).trans (setLIntegral_le_lintegral _ _)
  have hy' : (1 : ℝ) ≤ h y := le_of_lt hy
  calc ‖F y‖ₑ ^ 2 * ENNReal.ofReal (h y ^ (-(2 * s))) ≤ ‖F y‖ₑ ^ 2 * 1 :=
        mul_le_mul' le_rfl (by
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_one_of_one_le_of_nonpos hy' (by linarith)))
    _ = ‖F y‖ₑ ^ 2 := mul_one _

/-- The partial sums over the dyadic layers are bounded (absorption step). -/
lemma partial_sum_le {h : Cn n → ℝ} (hm : Measurable h) {e : Cn n} (he : ‖e‖ = 1)
    {L : ℝ} (hL : 3 ≤ L) (hLip : ∀ x y, |h x - h y| ≤ L * ‖x - y‖)
    (hinv : ∀ (x : Cn n) (t : ℝ), h (x + t • e) = h x + t) {J : ℕ} (hJ : 1 ≤ J) {s : ℝ}
    (hs : 0 < s)
    (hε : 2 ^ (2 * s) * 2 ^ (2 * n + 1) / ((J : ℝ) + 1) *
      ((1 - (2 : ℝ) ^ (-(2 * s)))⁻¹ * (L * J + 2) ^ (2 * s)) ≤ 1 / 2)
    {F : Cn n → ℂ} (hF : Measurable F) (hΦ : ∫⁻ x, ‖F x‖ₑ ^ 2 ≠ ⊤) (N : ℕ) :
    ∑ k ∈ Finset.range (N + 1),
        ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s))) ≤
      (∫⁻ x, ‖F x‖ₑ ^ 2) + 2 * (ENNReal.ofReal (C2 n s L J) * gagl s F) := by
  obtain ⟨X, hX⟩ : ∃ X : ℝ≥0∞, X = ∑ k ∈ Finset.range (N + 1),
      ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s))) := ⟨_, rfl⟩
  rw [← hX]
  have hp : 0 < 2 * s := by linarith
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hΓ : 0 < L * J + 2 := by
    have : 0 ≤ L * J := mul_nonneg (by linarith) (by linarith)
    linarith
  obtain ⟨e1, he1def⟩ : ∃ e1 : ℝ, e1 = 2 ^ (2 * s) * 2 ^ (2 * n + 1) / ((J : ℝ) + 1) :=
    ⟨_, rfl⟩
  have he1 : 0 < e1 := by rw [he1def]; positivity
  rw [← he1def] at hε
  have hφ : Measurable fun x : Cn n => ‖F x‖ₑ ^ 2 := hF.enorm.pow_const 2
  -- finiteness of the partial sum
  have hXfin : X ≠ ⊤ := by
    rw [hX]
    refine (ENNReal.sum_lt_top.mpr fun k _ => ?_).ne
    refine lt_of_le_of_lt (layer_weight_le hm hs F k) ?_
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) hΦ.lt_top)
  -- the sum of the layer inequalities
  have hsum : X ≤ ∑ k ∈ Finset.range (N + 1),
        ENNReal.ofReal (e1 * tk k ^ (-(2 * s))) * (∫⁻ y in Yset h L J k, ‖F y‖ₑ ^ 2)
      + ENNReal.ofReal (C2 n s L J) * ∑ k ∈ Finset.range (N + 1),
        ∫⁻ z in Eset e L J k, ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2 * kern n s z := by
    rw [hX, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [he1def]
    exact layer_ineq hm he hL hLip hinv hJ hs hF k
  -- (i) the balls are disjoint
  have hG : ∑ k ∈ Finset.range (N + 1),
      ∫⁻ z in Eset e L J k, ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2 * kern n s z ≤ gagl s F := by
    rw [← lintegral_biUnion_finset (Eset_pairwiseDisjoint he hL J _)
      (fun k _ => measurableSet_Eset e L J k)]
    exact setLIntegral_le_lintegral _ _
  -- (ii) the smallness
  have hmeasN : MeasurableSet {y : Cn n | tk N < h y} := measurableSet_lt measurable_const hm
  have hpt : ∀ y, ∑ k ∈ Finset.range (N + 1), (Yset h L J k).indicator
        (fun y => ENNReal.ofReal (e1 * tk k ^ (-(2 * s))) * ‖F y‖ₑ ^ 2) y
      ≤ {y | tk N < h y}.indicator (fun y => ENNReal.ofReal (1 / 2) *
        (‖F y‖ₑ ^ 2 * ENNReal.ofReal (h y ^ (-(2 * s))))) y := by
    intro y
    have hterm : ∀ k, (Yset h L J k).indicator
        (fun y => ENNReal.ofReal (e1 * tk k ^ (-(2 * s))) * ‖F y‖ₑ ^ 2) y
          = ENNReal.ofReal (e1 * (if tk k < h y ∧ h y ≤ (L * J + 2) * tk k
              then tk k ^ (-(2 * s)) else 0)) * ‖F y‖ₑ ^ 2 := by
      intro k
      by_cases hy : tk k < h y ∧ h y ≤ (L * J + 2) * tk k
      · have hmem : y ∈ Yset h L J k := hy
        rw [Set.indicator_of_mem hmem, if_pos hy]
      · have hmem : y ∉ Yset h L J k := hy
        rw [Set.indicator_of_notMem hmem, if_neg hy, mul_zero, ENNReal.ofReal_zero, zero_mul]
    simp only [hterm]
    have hnn : ∀ k ∈ Finset.range (N + 1), 0 ≤ e1 * (if tk k < h y ∧ h y ≤ (L * J + 2) * tk k
        then tk k ^ (-(2 * s)) else 0) := by
      intro k _
      refine mul_nonneg he1.le ?_
      split_ifs
      · exact Real.rpow_nonneg (tk_pos k).le _
      · exact le_rfl
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.mul_sum]
    by_cases hτ : 0 < h y
    · have hsumY := sum_Y_le hp hΓ hτ N
      by_cases hN : tk N < h y
      · have hmem : y ∈ {y : Cn n | tk N < h y} := hN
        rw [Set.indicator_of_mem hmem]
        rw [if_pos hN] at hsumY
        have hreal : e1 * ∑ k ∈ Finset.range (N + 1),
            (if tk k < h y ∧ h y ≤ (L * J + 2) * tk k then tk k ^ (-(2 * s)) else 0)
              ≤ 1 / 2 * h y ^ (-(2 * s)) := by
          calc e1 * ∑ k ∈ Finset.range (N + 1),
                (if tk k < h y ∧ h y ≤ (L * J + 2) * tk k then tk k ^ (-(2 * s)) else 0)
              ≤ e1 * ((1 - (2 : ℝ) ^ (-(2 * s)))⁻¹ * (L * J + 2) ^ (2 * s) *
                  h y ^ (-(2 * s))) := mul_le_mul_of_nonneg_left hsumY he1.le
            _ = e1 * ((1 - (2 : ℝ) ^ (-(2 * s)))⁻¹ * (L * J + 2) ^ (2 * s)) *
                  h y ^ (-(2 * s)) := by ring
            _ ≤ 1 / 2 * h y ^ (-(2 * s)) :=
                mul_le_mul_of_nonneg_right hε (Real.rpow_nonneg hτ.le _)
        calc ENNReal.ofReal (e1 * ∑ k ∈ Finset.range (N + 1),
                (if tk k < h y ∧ h y ≤ (L * J + 2) * tk k then tk k ^ (-(2 * s)) else 0)) *
              ‖F y‖ₑ ^ 2
            ≤ ENNReal.ofReal (1 / 2 * h y ^ (-(2 * s))) * ‖F y‖ₑ ^ 2 :=
              mul_le_mul' (ENNReal.ofReal_le_ofReal hreal) le_rfl
          _ = ENNReal.ofReal (1 / 2) * (‖F y‖ₑ ^ 2 * ENNReal.ofReal (h y ^ (-(2 * s)))) := by
              rw [ENNReal.ofReal_mul (by norm_num)]
              ring
      · have hmem : y ∉ {y : Cn n | tk N < h y} := hN
        rw [Set.indicator_of_notMem hmem]
        rw [if_neg hN] at hsumY
        have hzero : ∑ k ∈ Finset.range (N + 1),
            (if tk k < h y ∧ h y ≤ (L * J + 2) * tk k then tk k ^ (-(2 * s)) else 0) = 0 := by
          refine le_antisymm hsumY (Finset.sum_nonneg fun k _ => ?_)
          split_ifs
          · exact Real.rpow_nonneg (tk_pos k).le _
          · exact le_rfl
        rw [hzero, mul_zero, ENNReal.ofReal_zero, zero_mul]
    · have hz : ∀ k ∈ Finset.range (N + 1),
          (if tk k < h y ∧ h y ≤ (L * J + 2) * tk k then tk k ^ (-(2 * s)) else 0) = 0 :=
        fun k _ => if_neg (fun hh => hτ ((tk_pos k).trans hh.1))
      rw [Finset.sum_eq_zero hz, mul_zero, ENNReal.ofReal_zero, zero_mul]
      exact zero_le
  have hY : ∑ k ∈ Finset.range (N + 1),
        ENNReal.ofReal (e1 * tk k ^ (-(2 * s))) * (∫⁻ y in Yset h L J k, ‖F y‖ₑ ^ 2)
      ≤ ENNReal.ofReal (1 / 2) *
        ∫⁻ y in {y | tk N < h y}, ‖F y‖ₑ ^ 2 * ENNReal.ofReal (h y ^ (-(2 * s))) := by
    have hterm_int : ∀ k, ENNReal.ofReal (e1 * tk k ^ (-(2 * s))) *
        (∫⁻ y in Yset h L J k, ‖F y‖ₑ ^ 2) =
          ∫⁻ y, (Yset h L J k).indicator
            (fun y => ENNReal.ofReal (e1 * tk k ^ (-(2 * s))) * ‖F y‖ₑ ^ 2) y := by
      intro k
      rw [lintegral_indicator (measurableSet_Yset hm L J k),
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    simp only [hterm_int]
    rw [← lintegral_finsetSum _
      (fun k _ => ((hφ.const_mul _).indicator (measurableSet_Yset hm L J k))),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_indicator hmeasN]
    exact lintegral_mono hpt
  -- (iii) the region `tk N < h` is covered by the layers and the far region
  have hcov : ∫⁻ y in {y | tk N < h y}, ‖F y‖ₑ ^ 2 * ENNReal.ofReal (h y ^ (-(2 * s))) ≤
      X + ∫⁻ x, ‖F x‖ₑ ^ 2 := by
    have hsub : {y : Cn n | tk N < h y} ⊆
        (⋃ k ∈ Finset.range (N + 1), layer h k) ∪ {y | 1 < h y} := by
      intro y hy
      by_cases h1 : h y ≤ 1
      · left
        have hy' : tk N < h y := hy
        have htN := tk_pos N
        obtain ⟨k, hk, hk2⟩ := layer_cover N (by linarith) h1
        exact Set.mem_iUnion₂.mpr ⟨k, hk, hk2⟩
      · right
        exact not_le.mp h1
    calc ∫⁻ y in {y | tk N < h y}, ‖F y‖ₑ ^ 2 * ENNReal.ofReal (h y ^ (-(2 * s)))
        ≤ ∫⁻ y in (⋃ k ∈ Finset.range (N + 1), layer h k) ∪ {y | 1 < h y},
            ‖F y‖ₑ ^ 2 * ENNReal.ofReal (h y ^ (-(2 * s))) := lintegral_mono_set hsub
      _ ≤ (∫⁻ y in (⋃ k ∈ Finset.range (N + 1), layer h k),
            ‖F y‖ₑ ^ 2 * ENNReal.ofReal (h y ^ (-(2 * s)))) +
          ∫⁻ y in {y | 1 < h y}, ‖F y‖ₑ ^ 2 * ENNReal.ofReal (h y ^ (-(2 * s))) :=
          lintegral_union_le _ _ _
      _ ≤ X + ∫⁻ x, ‖F x‖ₑ ^ 2 := by
          rw [lintegral_biUnion_finset (layer_pairwiseDisjoint h _)
            (fun k _ => measurableSet_layer hm k), ← hX]
          exact add_le_add le_rfl (lintegral_far_le hm hs F)
  have hfinal : X ≤ ENNReal.ofReal (1 / 2) * (X + ∫⁻ x, ‖F x‖ₑ ^ 2) +
      ENNReal.ofReal (C2 n s L J) * gagl s F := by
    calc X ≤ _ := hsum
      _ ≤ ENNReal.ofReal (1 / 2) *
            (∫⁻ y in {y | tk N < h y}, ‖F y‖ₑ ^ 2 * ENNReal.ofReal (h y ^ (-(2 * s)))) +
          ENNReal.ofReal (C2 n s L J) * gagl s F :=
          add_le_add hY (mul_le_mul' le_rfl hG)
      _ ≤ ENNReal.ofReal (1 / 2) * (X + ∫⁻ x, ‖F x‖ₑ ^ 2) +
          ENNReal.ofReal (C2 n s L J) * gagl s F :=
          add_le_add (mul_le_mul' le_rfl hcov) le_rfl
  exact absorb hXfin hfinal

/-- **Fractional Hardy inequality above a Lipschitz graph**, `0 < s < 1/2`. The constant depends
only on `n`, `s` and the Lipschitz constant `L`. -/
theorem hardy_graph (n : ℕ) {s : ℝ} (hs : 0 < s ∧ s < 1 / 2) {L : ℝ} (hL : 3 ≤ L) :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : Cn n → ℝ) (e : Cn n), Measurable h → ‖e‖ = 1 →
      (∀ x y, |h x - h y| ≤ L * ‖x - y‖) →
      (∀ (x : Cn n) (t : ℝ), h (x + t • e) = h x + t) →
      ∀ F : Cn n → ℂ, Measurable F →
        ∫⁻ x in {x | 0 < h x}, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s)))
          ≤ ENNReal.ofReal C * ((∫⁻ x, ‖F x‖ₑ ^ 2) + gagl s F) := by
  have hs0 := hs.1
  have hq : (2 : ℝ) ^ (-(2 * s)) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hcs : 0 < (1 - (2 : ℝ) ^ (-(2 * s)))⁻¹ := inv_pos.mpr (by linarith)
  obtain ⟨J, hJ1, hJ⟩ := exists_J hs (L := L)
    (B := 2 * (2 ^ (2 * s) * 2 ^ (2 * n + 1) * (1 - (2 : ℝ) ^ (-(2 * s)))⁻¹))
    (by linarith) (by positivity)
  have hJpos : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  have hε : 2 ^ (2 * s) * 2 ^ (2 * n + 1) / ((J : ℝ) + 1) *
      ((1 - (2 : ℝ) ^ (-(2 * s)))⁻¹ * (L * J + 2) ^ (2 * s)) ≤ 1 / 2 := by
    have hrw : 2 ^ (2 * s) * 2 ^ (2 * n + 1) / ((J : ℝ) + 1) *
        ((1 - (2 : ℝ) ^ (-(2 * s)))⁻¹ * (L * J + 2) ^ (2 * s)) =
        (2 ^ (2 * s) * 2 ^ (2 * n + 1) * (1 - (2 : ℝ) ^ (-(2 * s)))⁻¹ *
          (L * J + 2) ^ (2 * s)) / ((J : ℝ) + 1) := by ring
    rw [hrw, div_le_iff₀ hJpos]
    linarith
  have hCpos : 0 < 2 + 2 * max (C2 n s L J) 0 := by
    have := le_max_right (C2 n s L J) 0
    linarith
  refine ⟨2 + 2 * max (C2 n s L J) 0, hCpos, ?_⟩
  intro h e hm he hLip hinv F hF
  by_cases hΦ : ∫⁻ x, ‖F x‖ₑ ^ 2 = ⊤
  · rw [hΦ, top_add, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hCpos).ne']
    exact le_top
  have htsum : ∑' k, ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s))) ≤
      (∫⁻ x, ‖F x‖ₑ ^ 2) + 2 * (ENNReal.ofReal (C2 n s L J) * gagl s F) := by
    refine ENNReal.tsum_le_of_sum_range_le fun m => ?_
    cases m with
    | zero => simp
    | succ N => exact partial_sum_le hm he hL hLip hinv hJ1 hs0 hε hF hΦ N
  have hsub : {x : Cn n | 0 < h x} ⊆ (⋃ k, layer h k) ∪ {y | 1 < h y} := by
    intro y hy
    by_cases h1 : h y ≤ 1
    · left
      have hy' : 0 < h y := hy
      obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one hy' (show (1 / 2 : ℝ) < 1 by norm_num)
      have hN' : tk N < h y := hN
      have htN := tk_pos N
      obtain ⟨k, -, hk2⟩ := layer_cover N (by linarith) h1
      exact Set.mem_iUnion.mpr ⟨k, hk2⟩
    · right
      exact not_le.mp h1
  have hofC : ENNReal.ofReal (2 + 2 * max (C2 n s L J) 0) =
      2 + 2 * ENNReal.ofReal (max (C2 n s L J) 0) := by
    rw [ENNReal.ofReal_add (by norm_num) (mul_nonneg (by norm_num) (le_max_right _ _)),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have hle : ENNReal.ofReal (C2 n s L J) ≤ ENNReal.ofReal (max (C2 n s L J) 0) :=
    ENNReal.ofReal_le_ofReal (le_max_left _ _)
  calc ∫⁻ x in {x | 0 < h x}, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s)))
      ≤ ∫⁻ x in (⋃ k, layer h k) ∪ {y | 1 < h y},
          ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s))) := lintegral_mono_set hsub
    _ ≤ (∫⁻ x in (⋃ k, layer h k), ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s)))) +
          ∫⁻ x in {y | 1 < h y}, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s))) :=
        lintegral_union_le _ _ _
    _ ≤ ((∫⁻ x, ‖F x‖ₑ ^ 2) + 2 * (ENNReal.ofReal (C2 n s L J) * gagl s F)) +
          ∫⁻ x, ‖F x‖ₑ ^ 2 :=
        add_le_add ((lintegral_iUnion_le _ _).trans htsum) (lintegral_far_le hm hs0 F)
    _ ≤ ((∫⁻ x, ‖F x‖ₑ ^ 2) +
          2 * (ENNReal.ofReal (max (C2 n s L J) 0) * gagl s F)) + ∫⁻ x, ‖F x‖ₑ ^ 2 :=
        add_le_add (add_le_add le_rfl (mul_le_mul' le_rfl (mul_le_mul' hle le_rfl))) le_rfl
    _ ≤ ENNReal.ofReal (2 + 2 * max (C2 n s L J) 0) * ((∫⁻ x, ‖F x‖ₑ ^ 2) + gagl s F) := by
        rw [hofC]
        have hid : (2 + 2 * ENNReal.ofReal (max (C2 n s L J) 0)) *
            ((∫⁻ x, ‖F x‖ₑ ^ 2) + gagl s F) =
            ((∫⁻ x, ‖F x‖ₑ ^ 2) + 2 * (ENNReal.ofReal (max (C2 n s L J) 0) * gagl s F)) +
              (∫⁻ x, ‖F x‖ₑ ^ 2) +
              (2 * gagl s F + 2 * ENNReal.ofReal (max (C2 n s L J) 0) * ∫⁻ x, ‖F x‖ₑ ^ 2) := by
          ring
        rw [hid]
        exact le_self_add

end CConvexGromov.Standard.Restriction

