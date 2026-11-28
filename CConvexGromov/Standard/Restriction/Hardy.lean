import CConvexGromov.Standard.Restriction.Dyadic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Restriction / zero extension: the fractional Hardy inequality above a Lipschitz graph

Let `h : ℂⁿ → ℝ` be Lipschitz with `h (x + t e) = h x + t` for a unit vector `e` (the height
above a Lipschitz graph). For `0 < s < 1/2` and every measurable `F`,
`∫_{h > 0} |F|² h^{-2s} ≤ C (∫ |F|² + ∬ |F(x+z) - F(x)|² ‖z‖^{-(2n+2s)})`.

The proof compares `F(x)` for `x` in the dyadic layer `2^{-k-1} < h ≤ 2^{-k}` with the average of
`F` over the translate `x + E_k` of a fixed ball `E_k` of radius `(J/2) 2^{-k}` placed at height
`≈ L (J/2) 2^{-k}`; the smallness needed for the absorption comes from `slab_measure_le`.
-/

namespace CConvexGromov.Standard.Restriction

open CConvexGromov MeasureTheory
open scoped ENNReal

variable {n : ℕ}

/-- The dyadic layer `tk k / 2 < h ≤ tk k`. -/
def layer (h : Cn n → ℝ) (k : ℕ) : Set (Cn n) := {x | tk k / 2 < h x ∧ h x ≤ tk k}

/-- The averaging ball at scale `k`. -/
def Eset (e : Cn n) (L : ℝ) (J k : ℕ) : Set (Cn n) :=
  Metric.ball (((L * ((J : ℝ) / 2) + 1) * tk k) • e) ((J : ℝ) / 2 * tk k)

/-- The region reached from the layer `k` by the translations in `Eset`. -/
def Yset (h : Cn n → ℝ) (L : ℝ) (J k : ℕ) : Set (Cn n) :=
  {y | tk k < h y ∧ h y ≤ (L * J + 2) * tk k}

/-- The constant in front of the Gagliardo integral in `layer_ineq`. -/
noncomputable def C2 (n : ℕ) (s L : ℝ) (J : ℕ) : ℝ :=
  2 * 2 ^ (2 * s) * (L * ((J : ℝ) / 2) + 1 + (J : ℝ) / 2) ^ (2 * (n : ℝ) + 2 * s) /
    (((J : ℝ) / 2) ^ (2 * n) * ballVol n)

lemma measurableSet_layer {h : Cn n → ℝ} (hm : Measurable h) (k : ℕ) :
    MeasurableSet (layer h k) :=
  (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

lemma measurableSet_Yset {h : Cn n → ℝ} (hm : Measurable h) (L : ℝ) (J k : ℕ) :
    MeasurableSet (Yset h L J k) :=
  (measurableSet_lt measurable_const hm).inter (measurableSet_le hm measurable_const)

lemma measurableSet_Eset (e : Cn n) (L : ℝ) (J k : ℕ) : MeasurableSet (Eset e L J k) :=
  Metric.isOpen_ball.measurableSet

lemma layer_disjoint (h : Cn n → ℝ) {k k' : ℕ} (hk : k < k') :
    Disjoint (layer h k) (layer h k') := by
  rw [Set.disjoint_left]
  intro x hx hx'
  have := tk_lt hk
  linarith [hx.1, hx'.2]

lemma layer_pairwiseDisjoint (h : Cn n → ℝ) (t : Set ℕ) : t.PairwiseDisjoint (layer h) := by
  intro k _ k' _ hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact layer_disjoint h hlt
  · exact (layer_disjoint h hlt).symm

lemma Eset_norm {e : Cn n} (he : ‖e‖ = 1) {L : ℝ} (hL : 3 ≤ L) (J k : ℕ) {z : Cn n}
    (hz : z ∈ Eset e L J k) :
    (L * ((J : ℝ) / 2) + 1 - (J : ℝ) / 2) * tk k < ‖z‖ ∧
      ‖z‖ < (L * ((J : ℝ) / 2) + 1 + (J : ℝ) / 2) * tk k := by
  have htk := tk_pos k
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) / 2 := by positivity
  have hM : 0 ≤ (L * ((J : ℝ) / 2) + 1) * tk k := by
    have : 0 ≤ L * ((J : ℝ) / 2) := mul_nonneg (by linarith) hJ0
    positivity
  obtain ⟨c, hc⟩ : ∃ c : Cn n, c = ((L * ((J : ℝ) / 2) + 1) * tk k) • e := ⟨_, rfl⟩
  have hcn : ‖c‖ = (L * ((J : ℝ) / 2) + 1) * tk k := by
    rw [hc, norm_smul, he, mul_one, Real.norm_eq_abs, abs_of_nonneg hM]
  have hz' : ‖z - c‖ < (J : ℝ) / 2 * tk k := by
    have h1 : z ∈ Metric.ball c ((J : ℝ) / 2 * tk k) := by rw [hc]; exact hz
    rwa [Metric.mem_ball, dist_eq_norm] at h1
  have h1 : ‖z‖ ≤ ‖z - c‖ + ‖c‖ := by
    have := norm_add_le (z - c) c
    rwa [sub_add_cancel] at this
  have h2 : ‖c‖ ≤ ‖z‖ + ‖z - c‖ := by
    have := norm_sub_le z (z - c)
    rwa [sub_sub_cancel] at this
  constructor
  · rw [sub_mul]
    linarith
  · rw [add_mul]
    linarith

lemma Eset_disjoint {e : Cn n} (he : ‖e‖ = 1) {L : ℝ} (hL : 3 ≤ L) (J : ℕ) {k k' : ℕ}
    (hk : k < k') : Disjoint (Eset e L J k) (Eset e L J k') := by
  rw [Set.disjoint_left]
  intro z hz hz'
  have h1 := (Eset_norm he hL J k hz).1
  have h2 := (Eset_norm he hL J k' hz').2
  have hJ0 : (0 : ℝ) ≤ (J : ℝ) / 2 := by positivity
  have hLJ : 3 * ((J : ℝ) / 2) ≤ L * ((J : ℝ) / 2) := mul_le_mul_of_nonneg_right hL hJ0
  have htk := tk_pos k
  have h3 : (L * ((J : ℝ) / 2) + 1 + (J : ℝ) / 2) * tk k' ≤
      (L * ((J : ℝ) / 2) + 1 + (J : ℝ) / 2) * (tk k / 2) :=
    mul_le_mul_of_nonneg_left (tk_lt hk) (by linarith)
  have h4 : (L * ((J : ℝ) / 2) + 1 + (J : ℝ) / 2) / 2 * tk k ≤
      (L * ((J : ℝ) / 2) + 1 - (J : ℝ) / 2) * tk k :=
    mul_le_mul_of_nonneg_right (by linarith) htk.le
  linarith

lemma Eset_pairwiseDisjoint {e : Cn n} (he : ‖e‖ = 1) {L : ℝ} (hL : 3 ≤ L) (J : ℕ)
    (t : Set ℕ) : t.PairwiseDisjoint (Eset e L J) := by
  intro k _ k' _ hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact Eset_disjoint he hL J hlt
  · exact (Eset_disjoint he hL J hlt).symm

/-- The fibre `{x ∈ layer k : y - x ∈ E_k}` is empty unless `y ∈ Yset k`, and its measure is at
most `2^{2n}/(J+1)` times the measure of `E_k`. -/
lemma fiber_measure_le {h : Cn n → ℝ} (hm : Measurable h) {e : Cn n} (he : ‖e‖ = 1)
    {L : ℝ} (hL : 3 ≤ L) (hLip : ∀ x y, |h x - h y| ≤ L * ‖x - y‖)
    (hinv : ∀ (x : Cn n) (t : ℝ), h (x + t • e) = h x + t) {J : ℕ} (hJ : 1 ≤ J) (k : ℕ)
    (y : Cn n) :
    volume (layer h k ∩ {x | y - x ∈ Eset e L J k}) ≤
      Set.indicator (Yset h L J k)
        (fun _ => volume (Eset e L J k) * ENNReal.ofReal (2 ^ (2 * n) / ((J : ℝ) + 1))) y := by
  have htk := tk_pos k
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (J : ℝ) / 2 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  obtain ⟨c, hc⟩ : ∃ c : Cn n, c = ((L * ((J : ℝ) / 2) + 1) * tk k) • e := ⟨_, rfl⟩
  have hE : Eset e L J k = Metric.ball c (ρ * tk k) := by rw [hc, hρ]; rfl
  have hset : {x | y - x ∈ Eset e L J k} = Metric.ball (y - c) (ρ * tk k) := by
    ext x
    rw [hE]
    simp only [Set.mem_setOf_eq, Metric.mem_ball, dist_eq_norm]
    rw [show y - x - c = -(x - (y - c)) by abel, norm_neg]
  rw [hset]
  have hRpos : 0 < ρ * tk k := mul_pos hρpos htk
  by_cases hy : y ∈ Yset h L J k
  · rw [Set.indicator_of_mem hy]
    have hslab := slab_measure_le hm he hinv (α := tk k / 2) (β := tk k) (τ := tk k / 2)
      (by linarith) (by linarith) (y - c) (ρ * tk k) J
    have hR : ρ * tk k + J * (tk k / 2) = 2 * (ρ * tk k) := by rw [hρ]; ring
    rw [hR, volume_ball_eq _ (by linarith)] at hslab
    rw [hE, volume_ball_eq _ hRpos]
    have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
    have hcast : ((J : ℝ≥0∞) + 1) = ENNReal.ofReal ((J : ℝ) + 1) := by
      rw [ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_natCast,
        ENNReal.ofReal_one]
    have hω := ballVol_pos n
    calc volume (layer h k ∩ Metric.ball (y - c) (ρ * tk k))
        = ENNReal.ofReal (((J : ℝ) + 1)⁻¹) *
            (((J : ℝ≥0∞) + 1) * volume (layer h k ∩ Metric.ball (y - c) (ρ * tk k))) := by
          rw [← mul_assoc, hcast, ← ENNReal.ofReal_mul (by positivity),
            inv_mul_cancel₀ hJ1.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal (((J : ℝ) + 1)⁻¹) *
            ENNReal.ofReal ((2 * (ρ * tk k)) ^ (2 * n) * ballVol n) :=
          mul_le_mul' le_rfl hslab
      _ = ENNReal.ofReal ((ρ * tk k) ^ (2 * n) * ballVol n) *
            ENNReal.ofReal (2 ^ (2 * n) / ((J : ℝ) + 1)) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [mul_pow 2 (ρ * tk k)]
          ring
  · rw [Set.indicator_of_notMem hy, nonpos_iff_eq_zero]
    have hempty : layer h k ∩ Metric.ball (y - c) (ρ * tk k) = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro x ⟨hxl, hxb⟩
      apply hy
      rw [Metric.mem_ball, dist_eq_norm] at hxb
      obtain ⟨w, hw⟩ : ∃ w : Cn n, w = y - x - c := ⟨_, rfl⟩
      have hwn : ‖w‖ < ρ * tk k := by
        rw [hw, show y - x - c = -(x - (y - c)) by abel, norm_neg]
        exact hxb
      have hyeq : y = (x + w) + ((L * ((J : ℝ) / 2) + 1) * tk k) • e := by
        rw [hw, hc]
        abel
      have hhy : h y = h (x + w) + (L * ((J : ℝ) / 2) + 1) * tk k :=
        calc h y = h ((x + w) + ((L * ((J : ℝ) / 2) + 1) * tk k) • e) := congrArg h hyeq
          _ = h (x + w) + (L * ((J : ℝ) / 2) + 1) * tk k := hinv _ _
      have hlip := hLip (x + w) x
      rw [add_sub_cancel_left] at hlip
      have habs := abs_le.mp hlip
      have hLw : L * ‖w‖ ≤ L * (ρ * tk k) := mul_le_mul_of_nonneg_left hwn.le (by linarith)
      rw [hρ] at hLw
      obtain ⟨hx1, hx2⟩ := hxl
      constructor
      · rw [hhy]
        nlinarith [habs.1]
      · rw [hhy]
        nlinarith [habs.2]
    rw [hempty, measure_empty]

/-- On the layer `k` the weight `h^{-2s}` is at most `(tk k / 2)^{-2s}`. -/
lemma layer_weight_le {h : Cn n → ℝ} (hm : Measurable h) {s : ℝ} (hs : 0 < s)
    (F : Cn n → ℂ) (k : ℕ) :
    ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s))) ≤
      ENNReal.ofReal ((tk k / 2) ^ (-(2 * s))) * ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2 := by
  have htk := tk_pos k
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' (measurableSet_layer hm k) fun x hx => ?_
  rw [mul_comm]
  exact mul_le_mul' (ENNReal.ofReal_le_ofReal
    (Real.rpow_le_rpow_of_nonpos (half_pos htk) hx.1.le (by linarith))) le_rfl

/-- The inequality for one dyadic layer. -/
lemma layer_ineq {h : Cn n → ℝ} (hm : Measurable h) {e : Cn n} (he : ‖e‖ = 1)
    {L : ℝ} (hL : 3 ≤ L) (hLip : ∀ x y, |h x - h y| ≤ L * ‖x - y‖)
    (hinv : ∀ (x : Cn n) (t : ℝ), h (x + t • e) = h x + t) {J : ℕ} (hJ : 1 ≤ J) {s : ℝ}
    (hs : 0 < s) {F : Cn n → ℂ} (hF : Measurable F) (k : ℕ) :
    ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s))) ≤
      ENNReal.ofReal (2 ^ (2 * s) * 2 ^ (2 * n + 1) / ((J : ℝ) + 1) * tk k ^ (-(2 * s))) *
          (∫⁻ y in Yset h L J k, ‖F y‖ₑ ^ 2)
        + ENNReal.ofReal (C2 n s L J) *
          ∫⁻ z in Eset e L J k, ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2 * kern n s z := by
  have htk := tk_pos k
  have hJr : (1 : ℝ) ≤ J := by exact_mod_cast hJ
  have hJ1 : (0 : ℝ) < (J : ℝ) + 1 := by positivity
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = (J : ℝ) / 2 := ⟨_, rfl⟩
  have hρpos : 0 < ρ := by rw [hρ]; positivity
  have hρne : ρ ≠ 0 := hρpos.ne'
  have hω := ballVol_pos n
  have hωne : ballVol n ≠ 0 := hω.ne'
  have hRpos : 0 < ρ * tk k := mul_pos hρpos htk
  obtain ⟨V, hV⟩ : ∃ V : ℝ≥0∞, V = volume (Eset e L J k) := ⟨_, rfl⟩
  have hVeq : V = ENNReal.ofReal ((ρ * tk k) ^ (2 * n) * ballVol n) := by
    rw [hV, hρ]
    exact volume_ball_eq _ (by rw [← hρ]; exact hRpos)
  have hV0 : V ≠ 0 := by
    rw [hVeq]
    exact (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hRpos _) hω)).ne'
  have hVtop : V ≠ ⊤ := by rw [hVeq]; exact ENNReal.ofReal_ne_top
  have hEm : MeasurableSet (Eset e L J k) := measurableSet_Eset e L J k
  have hLm : MeasurableSet (layer h k) := measurableSet_layer hm k
  have hφ : Measurable fun x : Cn n => ‖F x‖ₑ ^ 2 := hF.enorm.pow_const 2
  have hDm : Measurable fun p : Cn n × Cn n => ‖F (p.1 + p.2) - F p.1‖ₑ ^ 2 :=
    (((hF.comp (measurable_fst.add measurable_snd)).sub (hF.comp measurable_fst)).enorm).pow_const 2
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ≥0∞, c0 = ENNReal.ofReal ((tk k / 2) ^ (-(2 * s))) := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ≥0∞, κ = ENNReal.ofReal (2 ^ (2 * n) / ((J : ℝ) + 1)) := ⟨_, rfl⟩
  have h3 : (tk k / 2) ^ (-(2 * s)) = tk k ^ (-(2 * s)) * 2 ^ (2 * s) := by
    rw [Real.div_rpow htk.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      div_inv_eq_mul]
  -- (1) the weight on the layer
  have step1 : ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s))) ≤
      c0 * ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2 := by
    rw [hc0]
    exact layer_weight_le hm hs F k
  -- (2) averaging over the ball
  have step2 : V * ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2 ≤
      2 * (∫⁻ x in layer h k, ∫⁻ z in Eset e L J k, ‖F (x + z)‖ₑ ^ 2) +
        2 * ∫⁻ x in layer h k, ∫⁻ z in Eset e L J k, ‖F (x + z) - F x‖ₑ ^ 2 := by
    have hm1 : Measurable fun x : Cn n => ∫⁻ z in Eset e L J k, ‖F (x + z)‖ₑ ^ 2 :=
      Measurable.lintegral_prod_right' (ν := volume.restrict (Eset e L J k))
        (f := fun p : Cn n × Cn n => ‖F (p.1 + p.2)‖ₑ ^ 2)
        (hφ.comp (measurable_fst.add measurable_snd))
    have hm2 : Measurable fun x : Cn n => ∫⁻ z in Eset e L J k, ‖F (x + z) - F x‖ₑ ^ 2 :=
      Measurable.lintegral_prod_right' (ν := volume.restrict (Eset e L J k))
        (f := fun p : Cn n × Cn n => ‖F (p.1 + p.2) - F p.1‖ₑ ^ 2) hDm
    rw [← lintegral_const_mul 2 hm1, ← lintegral_const_mul 2 hm2,
      ← lintegral_add_left (hm1.const_mul 2), ← lintegral_const_mul' V _ hVtop]
    refine lintegral_mono fun x => ?_
    have hmx : Measurable fun z : Cn n => ‖F (x + z)‖ₑ ^ 2 :=
      hφ.comp (measurable_const_add x)
    calc V * ‖F x‖ₑ ^ 2 = ∫⁻ _z in Eset e L J k, ‖F x‖ₑ ^ 2 := by
          rw [setLIntegral_const, hV, mul_comm]
      _ ≤ ∫⁻ z in Eset e L J k, (2 * ‖F (x + z)‖ₑ ^ 2 + 2 * ‖F (x + z) - F x‖ₑ ^ 2) :=
          lintegral_mono fun z => enorm_sq_le_two_mul (F x) (F (x + z))
      _ = 2 * (∫⁻ z in Eset e L J k, ‖F (x + z)‖ₑ ^ 2) +
            2 * ∫⁻ z in Eset e L J k, ‖F (x + z) - F x‖ₑ ^ 2 := by
          rw [lintegral_add_left (hmx.const_mul 2), lintegral_const_mul 2 hmx,
            lintegral_const_mul' 2 _ ENNReal.ofNat_ne_top]
  -- (3) the first term: Tonelli and the fibre estimate
  have step3 : ∫⁻ x in layer h k, ∫⁻ z in Eset e L J k, ‖F (x + z)‖ₑ ^ 2 ≤
      V * κ * ∫⁻ y in Yset h L J k, ‖F y‖ₑ ^ 2 := by
    obtain ⟨Sq, hSq⟩ : ∃ Sq : Set (Cn n × Cn n),
        Sq = {p : Cn n × Cn n | p.1 ∈ layer h k ∧ p.2 - p.1 ∈ Eset e L J k} := ⟨_, rfl⟩
    have hSqm : MeasurableSet Sq := by
      rw [hSq]
      exact (measurable_fst hLm).inter ((measurable_snd.sub measurable_fst) hEm)
    obtain ⟨q, hq⟩ : ∃ q : Cn n → Cn n → ℝ≥0∞,
        q = fun x y => Set.indicator Sq (fun p => ‖F p.2‖ₑ ^ 2) (x, y) := ⟨_, rfl⟩
    have hqm : Measurable (Function.uncurry q) := by
      have hrw : Function.uncurry q = Set.indicator Sq (fun p => ‖F p.2‖ₑ ^ 2) := by
        funext p
        rw [hq]
        rfl
      rw [hrw]
      exact (hφ.comp measurable_snd).indicator hSqm
    have h1 : ∫⁻ x in layer h k, ∫⁻ z in Eset e L J k, ‖F (x + z)‖ₑ ^ 2 =
        ∫⁻ x, ∫⁻ y, q x y := by
      rw [← lintegral_indicator hLm]
      refine lintegral_congr fun x => ?_
      by_cases hx : x ∈ layer h k
      · rw [Set.indicator_of_mem hx]
        calc ∫⁻ z in Eset e L J k, ‖F (x + z)‖ₑ ^ 2
            = ∫⁻ z, (Eset e L J k).indicator (fun z => ‖F (x + z)‖ₑ ^ 2) z :=
              (lintegral_indicator hEm _).symm
          _ = ∫⁻ y, (Eset e L J k).indicator (fun z => ‖F (x + z)‖ₑ ^ 2) (y - x) :=
              (lintegral_sub_right_eq_self
                (fun z => (Eset e L J k).indicator (fun z => ‖F (x + z)‖ₑ ^ 2) z) x).symm
          _ = ∫⁻ y, q x y := by
              refine lintegral_congr fun y => ?_
              rw [hq]
              by_cases hyx : y - x ∈ Eset e L J k
              · have hmem : (x, y) ∈ Sq := by rw [hSq]; exact ⟨hx, hyx⟩
                rw [Set.indicator_of_mem hyx]
                simp only [Set.indicator_of_mem hmem, add_sub_cancel]
              · have hmem : (x, y) ∉ Sq := by rw [hSq]; exact fun hh => hyx hh.2
                rw [Set.indicator_of_notMem hyx]
                simp only [Set.indicator_of_notMem hmem]
      · rw [Set.indicator_of_notMem hx]
        have hz : ∀ y, q x y = 0 := by
          intro y
          have hmem : (x, y) ∉ Sq := by rw [hSq]; exact fun hh => hx hh.1
          rw [hq]
          simp only [Set.indicator_of_notMem hmem]
        simp only [hz, lintegral_zero]
    have h2 : ∫⁻ x, ∫⁻ y, q x y = ∫⁻ y, ∫⁻ x, q x y :=
      lintegral_lintegral_swap hqm.aemeasurable
    have h3' : ∀ y, ∫⁻ x, q x y =
        ‖F y‖ₑ ^ 2 * volume (layer h k ∩ {x | y - x ∈ Eset e L J k}) := by
      intro y
      have hSm : MeasurableSet (layer h k ∩ {x | y - x ∈ Eset e L J k}) :=
        hLm.inter ((measurable_const.sub measurable_id) hEm)
      have hqi : ∀ x, q x y =
          Set.indicator (layer h k ∩ {x | y - x ∈ Eset e L J k}) (fun _ => ‖F y‖ₑ ^ 2) x := by
        intro x
        rw [hq]
        by_cases hx : x ∈ layer h k ∩ {x | y - x ∈ Eset e L J k}
        · have hmem : (x, y) ∈ Sq := by rw [hSq]; exact hx
          rw [Set.indicator_of_mem hx]
          simp only [Set.indicator_of_mem hmem]
        · have hmem : (x, y) ∉ Sq := by rw [hSq]; exact hx
          rw [Set.indicator_of_notMem hx]
          simp only [Set.indicator_of_notMem hmem]
      simp only [hqi]
      rw [lintegral_indicator hSm, setLIntegral_const]
    rw [h1, h2]
    calc ∫⁻ y, ∫⁻ x, q x y
        = ∫⁻ y, ‖F y‖ₑ ^ 2 * volume (layer h k ∩ {x | y - x ∈ Eset e L J k}) :=
          lintegral_congr h3'
      _ ≤ ∫⁻ y, Set.indicator (Yset h L J k) (fun y => V * κ * ‖F y‖ₑ ^ 2) y := by
          refine lintegral_mono fun y => ?_
          have hf := fiber_measure_le hm he hL hLip hinv hJ k y
          by_cases hy : y ∈ Yset h L J k
          · rw [Set.indicator_of_mem hy] at hf ⊢
            rw [mul_comm, hV, hκ]
            exact mul_le_mul' hf le_rfl
          · rw [Set.indicator_of_notMem hy] at hf ⊢
            rw [nonpos_iff_eq_zero.mp hf, mul_zero]
      _ = V * κ * ∫⁻ y in Yset h L J k, ‖F y‖ₑ ^ 2 := by
          rw [lintegral_indicator (measurableSet_Yset hm L J k),
            lintegral_const_mul' _ _ (ENNReal.mul_ne_top hVtop (by rw [hκ]; exact ENNReal.ofReal_ne_top))]
  -- (4) the second term: Tonelli
  have step4 : ∫⁻ x in layer h k, ∫⁻ z in Eset e L J k, ‖F (x + z) - F x‖ₑ ^ 2 ≤
      ∫⁻ z in Eset e L J k, ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2 := by
    calc ∫⁻ x in layer h k, ∫⁻ z in Eset e L J k, ‖F (x + z) - F x‖ₑ ^ 2
        ≤ ∫⁻ x, ∫⁻ z in Eset e L J k, ‖F (x + z) - F x‖ₑ ^ 2 :=
          setLIntegral_le_lintegral _ _
      _ = ∫⁻ z in Eset e L J k, ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2 :=
          lintegral_lintegral_swap (f := fun x z : Cn n => ‖F (x + z) - F x‖ₑ ^ 2)
            hDm.aemeasurable
  -- (5) comparison with the kernel on the ball
  have step5 : c0 * 2 * ∫⁻ z in Eset e L J k, ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2 ≤
      V * (ENNReal.ofReal (C2 n s L J) *
        ∫⁻ z in Eset e L J k, ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2 * kern n s z) := by
    have hc0top : c0 * 2 ≠ ⊤ :=
      ENNReal.mul_ne_top (by rw [hc0]; exact ENNReal.ofReal_ne_top) ENNReal.ofNat_ne_top
    rw [← lintegral_const_mul' (c0 * 2) _ hc0top,
      ← lintegral_const_mul' (ENNReal.ofReal (C2 n s L J)) _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' V _ hVtop]
    refine setLIntegral_mono' hEm fun z hz => ?_
    rw [lintegral_mul_const' _ _ (kern_ne_top s z)]
    obtain ⟨α, hα⟩ : ∃ α : ℝ, α = 2 * (n : ℝ) + 2 * s := ⟨_, rfl⟩
    have hk : kern n s z = ENNReal.ofReal (‖z‖ ^ (-α)) := by rw [hα]; rfl
    have hαpos : 0 < α := by
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    obtain ⟨P, hP⟩ : ∃ P : ℝ, P = L * ((J : ℝ) / 2) + 1 + (J : ℝ) / 2 := ⟨_, rfl⟩
    have hPpos : 0 < P := by
      have : 0 ≤ L * ((J : ℝ) / 2) := mul_nonneg (by linarith) (by positivity)
      rw [hP]
      positivity
    obtain ⟨hzlo, hzhi⟩ := Eset_norm he hL J k hz
    rw [← hP] at hzhi
    have hzpos : 0 < ‖z‖ := by
      have h1 : 3 * ((J : ℝ) / 2) ≤ L * ((J : ℝ) / 2) :=
        mul_le_mul_of_nonneg_right hL (by positivity)
      have h2 : 0 < (L * ((J : ℝ) / 2) + 1 - (J : ℝ) / 2) * tk k :=
        mul_pos (by linarith) htk
      linarith
    have hr1 : (P * tk k) ^ (-α) ≤ ‖z‖ ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hzpos hzhi.le (by linarith)
    have hr2 : (P * tk k) ^ (-α) = P ^ (-α) * tk k ^ (-α) :=
      Real.mul_rpow hPpos.le htk.le
    have hr4 : tk k ^ (2 * n) * tk k ^ (-α) = tk k ^ (-(2 * s)) := by
      have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; ring
      rw [← Real.rpow_natCast (tk k) (2 * n), ← Real.rpow_add htk, hcast, hα]
      congr 1
      ring
    have hr5 : P ^ α * P ^ (-α) = 1 := by
      rw [← Real.rpow_add hPpos, add_neg_cancel, Real.rpow_zero]
    have hC2 : C2 n s L J = 2 * 2 ^ (2 * s) * P ^ α / (ρ ^ (2 * n) * ballVol n) := by
      rw [hP, hα, hρ]
      rfl
    have h2s : (0 : ℝ) ≤ 2 ^ (2 * s) := by positivity
    have hPα : 0 ≤ P ^ α := Real.rpow_nonneg hPpos.le _
    have hreal : (tk k / 2) ^ (-(2 * s)) * 2 ≤
        (ρ * tk k) ^ (2 * n) * ballVol n * C2 n s L J * ‖z‖ ^ (-α) := by
      calc (tk k / 2) ^ (-(2 * s)) * 2
          = 2 * 2 ^ (2 * s) * (tk k ^ (2 * n) * (P ^ α * (P ^ (-α) * tk k ^ (-α)))) := by
            rw [h3, ← mul_assoc (P ^ α), hr5, one_mul, hr4]
            ring
        _ ≤ 2 * 2 ^ (2 * s) * (tk k ^ (2 * n) * (P ^ α * ‖z‖ ^ (-α))) := by
            rw [← hr2]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hr1 hPα)
                (pow_nonneg htk.le _)) (by positivity)
        _ = (ρ * tk k) ^ (2 * n) * ballVol n * C2 n s L J * ‖z‖ ^ (-α) := by
            rw [hC2, mul_pow ρ (tk k)]
            field_simp
    have hker : c0 * 2 ≤ V * ENNReal.ofReal (C2 n s L J) * kern n s z := by
      have hC2nn : 0 ≤ C2 n s L J := by
        rw [hC2]
        positivity
      have hA : 0 ≤ (ρ * tk k) ^ (2 * n) * ballVol n := by positivity
      calc c0 * 2 = ENNReal.ofReal ((tk k / 2) ^ (-(2 * s)) * 2) := by
            rw [hc0, ENNReal.ofReal_mul (Real.rpow_nonneg (half_pos htk).le _),
              ENNReal.ofReal_ofNat]
        _ ≤ ENNReal.ofReal ((ρ * tk k) ^ (2 * n) * ballVol n * C2 n s L J * ‖z‖ ^ (-α)) :=
            ENNReal.ofReal_le_ofReal hreal
        _ = V * ENNReal.ofReal (C2 n s L J) * kern n s z := by
            rw [hVeq, hk, ENNReal.ofReal_mul (mul_nonneg hA hC2nn), ENNReal.ofReal_mul hA]
    calc c0 * 2 * ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2
        ≤ V * ENNReal.ofReal (C2 n s L J) * kern n s z * ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2 :=
          mul_le_mul' hker le_rfl
      _ = V * (ENNReal.ofReal (C2 n s L J) *
            ((∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2) * kern n s z)) := by ring
  have hcoef : c0 * 2 * κ =
      ENNReal.ofReal (2 ^ (2 * s) * 2 ^ (2 * n + 1) / ((J : ℝ) + 1) * tk k ^ (-(2 * s))) := by
    rw [hc0, hκ, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    rw [h3, pow_succ]
    ring
  have hcancel : V * ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s))) ≤
      V * (ENNReal.ofReal (2 ^ (2 * s) * 2 ^ (2 * n + 1) / ((J : ℝ) + 1) * tk k ^ (-(2 * s))) *
          (∫⁻ y in Yset h L J k, ‖F y‖ₑ ^ 2)
        + ENNReal.ofReal (C2 n s L J) *
          ∫⁻ z in Eset e L J k, ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2 * kern n s z) := by
    calc V * ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2 * ENNReal.ofReal (h x ^ (-(2 * s)))
        ≤ V * (c0 * ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2) := mul_le_mul' le_rfl step1
      _ = c0 * (V * ∫⁻ x in layer h k, ‖F x‖ₑ ^ 2) := by ring
      _ ≤ c0 * (2 * (∫⁻ x in layer h k, ∫⁻ z in Eset e L J k, ‖F (x + z)‖ₑ ^ 2) +
            2 * ∫⁻ x in layer h k, ∫⁻ z in Eset e L J k, ‖F (x + z) - F x‖ₑ ^ 2) :=
          mul_le_mul' le_rfl step2
      _ ≤ c0 * (2 * (V * κ * ∫⁻ y in Yset h L J k, ‖F y‖ₑ ^ 2) +
            2 * ∫⁻ z in Eset e L J k, ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2) :=
          mul_le_mul' le_rfl
            (add_le_add (mul_le_mul' le_rfl step3) (mul_le_mul' le_rfl step4))
      _ = V * (c0 * 2 * κ * ∫⁻ y in Yset h L J k, ‖F y‖ₑ ^ 2) +
            c0 * 2 * ∫⁻ z in Eset e L J k, ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2 := by ring
      _ ≤ V * (c0 * 2 * κ * ∫⁻ y in Yset h L J k, ‖F y‖ₑ ^ 2) +
            V * (ENNReal.ofReal (C2 n s L J) *
              ∫⁻ z in Eset e L J k, ∫⁻ x, ‖F (x + z) - F x‖ₑ ^ 2 * kern n s z) :=
          add_le_add le_rfl step5
      _ = _ := by rw [← hcoef]; ring
  exact (ENNReal.mul_le_mul_iff_right hV0 hVtop).mp hcancel

end CConvexGromov.Standard.Restriction

