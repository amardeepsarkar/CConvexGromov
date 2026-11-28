import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Standard.KohnNirenberg.K2Bridge
import CConvexGromov.Standard.KohnNirenberg.K4Interior
import CConvexGromov.Paper.S18.Lem_18_27_17
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_39
import CConvexGromov.Paper.S18.Lem_18_27_41
import CConvexGromov.Paper.S18.Lem_18_27_42

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Elementary operators: bounds and adjoints, node 18.27.44 (K2.10(a),(b),(c), `lem:K2-elem-bound`)

`Z = k2Z`, `Y = k2Y`, `Y' = k2Y'` (§2.6), `ā = fun x => star (a x)`, `X̄ = X.bar`.

Constants: in (a), (b), (c) the constant is chosen before `δ` (it depends on `a₁, a₂, a₃` and, in (b),
(c), on `X`); the constants of (b), (c) are `≥ 1`, so these bounds are `⊤ ≤ ⊤` exactly when
`tanNormSq S.e s w = ⊤`. Clause (d) is the sentence "for fixed `δ` all of `Z, Y, Y'` are bounded
operators on `L²`", stated as ℂ-linearity plus a bound with a constant `C_δ` chosen after `δ` (and `X`);
it is what is needed to package `Z, Y, Y'` (and the sums built from them in 52, 55, 56) as continuous
linear maps with `LinearMap.mkContinuous`.

Proof (blueprint): (a) 17.1 for `a₂` and the sup bounds of `a₁, a₃`; adjoint 30(b), 39(c), 30(b).
(b) 42(f)(d) for `K_{a₂,X}`, 17.4 for `a₃`; adjoint 30(b), 42(f)(c), 30(b). (c) 41(f)(e) and 17.4.
All inequalities in `ℝ≥0∞` with `ENNReal.ofReal_mul`, `C := max 1 (A₁² C_K C₁₇)` (audit c9).
(d) linearity of `mulFn a` (`k17_mulFn_eq_mulLinf`), of `[Λ,a]` (`k41_comm_add`, `k41_comm_smul`), of
`K'_{a,X}` (41(f)(b)), and of `K_{a,X} = K'_{a,X} − [Λ, X a]` (42(f)(0)); bounds from 41(f)(b), 17.1.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap LineDeriv

section K44
variable {n : ℕ}

/-- A tangential coefficient is bounded by a nonnegative constant (C3). -/
lemma k44_bound {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x, ‖a x‖ ≤ A := by
  obtain ⟨A, hA⟩ := ha.bounded
  exact ⟨A, (norm_nonneg _).trans (hA 0), hA⟩

/-- `X a` is again a tangential coefficient (C2). -/
lemma k44_isTanCoeff_onCoeff {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a) (X : K2Dir n) :
    IsTanCoeff e (X.onCoeff e a) := by
  cases X with
  | real v => exact ha.fderiv_apply v
  | P k => exact k2b_isTanCoeff_tanDbar ha e k
  | Pbar k => exact k2b_isTanCoeff_tanDz ha e k

/-- `M_a` is additive (`a` bounded continuous, `k17_mulFn_eq_mulLinf`). -/
lemma k44_mul_add {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a) (w w' : L2Fn n) :
    mulFn a (w + w') = mulFn a w + mulFn a w' := by
  obtain ⟨A, hA⟩ := ha.bounded
  simp only [k17_mulFn_eq_mulLinf ha.continuous hA, map_add]

/-- `M_a` is ℂ-homogeneous. -/
lemma k44_mul_smul {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a) (c : ℂ) (w : L2Fn n) :
    mulFn a (c • w) = c • mulFn a w := by
  obtain ⟨A, hA⟩ := ha.bounded
  simp only [k17_mulFn_eq_mulLinf ha.continuous hA, map_smul]

/-- `⟨M_a w, g⟩ = ⟨w, M_ā g⟩` (30(b)). -/
lemma k44_inner (S : ShearData n) {a : Cn n → ℂ} (ha : IsTanCoeff S.e a) (w g : L2Fn n) :
    ⟪mulFn a w, g⟫_ℂ = ⟪w, mulFn (fun x => star (a x)) g⟫_ℂ :=
  ((lem_18_27_30 S).2.1.1 a ha.continuous ha.bounded w g).2.1

/-- The `ℝ≥0∞` chain of (b), (c) [audit c9]: `‖M₁ K M₃ w‖² ≤ A₁² ‖K M₃ w‖²
≤ A₁² C₁ T(M₃ w) ≤ A₁² C₁ C₃ T(w)`, with the constant `max 1 (A₁² C₁ C₃)`. -/
lemma k44_chain {T : L2Fn n → ℝ≥0∞} {K M₁ M₃ : L2Fn n → L2Fn n} {A₁ C₁ C₃ : ℝ}
    (hC₁ : 0 ≤ C₁)
    (h₁ : ∀ x, ‖M₁ x‖ ≤ A₁ * ‖x‖)
    (hK : ∀ u, ENNReal.ofReal (‖K u‖ ^ 2) ≤ ENNReal.ofReal C₁ * T u)
    (h₃ : ∀ w, T (M₃ w) ≤ ENNReal.ofReal C₃ * T w) (w : L2Fn n) :
    ENNReal.ofReal (‖M₁ (K (M₃ w))‖ ^ 2) ≤ ENNReal.ofReal (max 1 (A₁ ^ 2 * C₁ * C₃)) * T w := by
  calc ENNReal.ofReal (‖M₁ (K (M₃ w))‖ ^ 2)
      ≤ ENNReal.ofReal (A₁ ^ 2 * ‖K (M₃ w)‖ ^ 2) := by
        apply ENNReal.ofReal_le_ofReal
        calc ‖M₁ (K (M₃ w))‖ ^ 2 ≤ (A₁ * ‖K (M₃ w)‖) ^ 2 :=
              pow_le_pow_left₀ (norm_nonneg _) (h₁ _) 2
          _ = A₁ ^ 2 * ‖K (M₃ w)‖ ^ 2 := by ring
    _ = ENNReal.ofReal (A₁ ^ 2) * ENNReal.ofReal (‖K (M₃ w)‖ ^ 2) :=
        ENNReal.ofReal_mul (by positivity)
    _ ≤ ENNReal.ofReal (A₁ ^ 2) * (ENNReal.ofReal C₁ * (ENNReal.ofReal C₃ * T w)) := by
        gcongr
        exact (hK _).trans (by gcongr; exact h₃ w)
    _ = ENNReal.ofReal (A₁ ^ 2 * C₁ * C₃) * T w := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity)]
        ring
    _ ≤ ENNReal.ofReal (max 1 (A₁ ^ 2 * C₁ * C₃)) * T w := by
        gcongr
        exact le_max_right _ _

end K44

/-- `[lem:K2-elem-bound]` `Z` is `L²`-bounded and `Y`, `Y'` are bounded against the tangential norm,
uniformly in `δ`; the adjoints are `Z(a₁,a₂,a₃)* = −Z(ā₃,ā₂,ā₁)` and `Y(a₁,a₂,X,a₃)* = Y'(ā₃,ā₂,X̄,ā₁)`;
for fixed `δ` all three are bounded linear operators on `L²`. -/
theorem lem_18_27_44 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {a₁ a₂ a₃ : Cn n → ℂ} (ha₁ : IsTanCoeff S.e a₁) (ha₂ : IsTanCoeff S.e a₂)
    (ha₃ : IsTanCoeff S.e a₃) :
    -- (a)
    ((∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ w : L2Fn n,
        ‖k2Z S.e s δ a₁ a₂ a₃ w‖ ≤ C * ‖w‖) ∧
      ∀ δ : ℝ, 0 < δ → ∀ w z : L2Fn n,
        ⟪k2Z S.e s δ a₁ a₂ a₃ w, z⟫_ℂ =
          -⟪w, k2Z S.e s δ (fun x => star (a₃ x)) (fun x => star (a₂ x))
            (fun x => star (a₁ x)) z⟫_ℂ) ∧
    -- (b)
    (∀ X : K2Dir n, X.IsTangent S.e →
      (∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ w : L2Fn n,
          ENNReal.ofReal (‖k2Y S.e s δ a₁ a₂ X a₃ w‖ ^ 2) ≤
            ENNReal.ofReal C * tanNormSq S.e s w) ∧
        ∀ δ : ℝ, 0 < δ → ∀ w z : L2Fn n,
          ⟪k2Y S.e s δ a₁ a₂ X a₃ w, z⟫_ℂ =
            ⟪w, k2Y' S.e s δ (fun x => star (a₃ x)) (fun x => star (a₂ x)) X.bar
              (fun x => star (a₁ x)) z⟫_ℂ) ∧
    -- (c)
    (∀ X : K2Dir n, X.IsTangent S.e →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∀ w : L2Fn n,
        ENNReal.ofReal (‖k2Y' S.e s δ a₁ a₂ X a₃ w‖ ^ 2) ≤
          ENNReal.ofReal C * tanNormSq S.e s w) ∧
    -- (d) for fixed `δ`, `Z`, `Y`, `Y'` are bounded ℂ-linear operators on `L²`
    (∀ δ : ℝ, 0 < δ →
      (∀ w w' : L2Fn n, k2Z S.e s δ a₁ a₂ a₃ (w + w') =
        k2Z S.e s δ a₁ a₂ a₃ w + k2Z S.e s δ a₁ a₂ a₃ w') ∧
      (∀ (c : ℂ) (w : L2Fn n), k2Z S.e s δ a₁ a₂ a₃ (c • w) = c • k2Z S.e s δ a₁ a₂ a₃ w) ∧
      ∀ X : K2Dir n, X.IsTangent S.e →
        (∀ w w' : L2Fn n, k2Y S.e s δ a₁ a₂ X a₃ (w + w') =
          k2Y S.e s δ a₁ a₂ X a₃ w + k2Y S.e s δ a₁ a₂ X a₃ w') ∧
        (∀ (c : ℂ) (w : L2Fn n),
          k2Y S.e s δ a₁ a₂ X a₃ (c • w) = c • k2Y S.e s δ a₁ a₂ X a₃ w) ∧
        (∀ w w' : L2Fn n, k2Y' S.e s δ a₁ a₂ X a₃ (w + w') =
          k2Y' S.e s δ a₁ a₂ X a₃ w + k2Y' S.e s δ a₁ a₂ X a₃ w') ∧
        (∀ (c : ℂ) (w : L2Fn n),
          k2Y' S.e s δ a₁ a₂ X a₃ (c • w) = c • k2Y' S.e s δ a₁ a₂ X a₃ w) ∧
        ∃ C : ℝ, 0 ≤ C ∧ ∀ w : L2Fn n,
          ‖k2Y S.e s δ a₁ a₂ X a₃ w‖ ≤ C * ‖w‖ ∧ ‖k2Y' S.e s δ a₁ a₂ X a₃ w‖ ≤ C * ‖w‖) := by
  obtain ⟨A₁, hA₁, hA₁'⟩ := k44_bound ha₁
  obtain ⟨A₃, hA₃, hA₃'⟩ := k44_bound ha₃
  have hM₁ : ∀ x : L2Fn n, ‖mulFn a₁ x‖ ≤ A₁ * ‖x‖ := norm_mulFn_le ha₁.continuous hA₁'
  have hM₃ : ∀ x : L2Fn n, ‖mulFn a₃ x‖ ≤ A₃ * ‖x‖ := norm_mulFn_le ha₃.continuous hA₃'
  obtain ⟨C₂, hC₂, h17₂, -⟩ := lem_18_27_17 S.norm_e hs0.le hs1 ha₂
  obtain ⟨C₃, hC₃, -, h17₃⟩ := lem_18_27_17 S.norm_e hs0.le hs1 ha₃
  obtain ⟨-, -, -, -, -, h41fb, -, -, h41fe⟩ := lem_18_27_41 S hs0 hs1 ha₂
  obtain ⟨-, -, -, -, -, h42f0, -, -, h42fc, h42fd, -⟩ := lem_18_27_42 S hs0 hs1 ha₂
  refine ⟨⟨⟨A₁ * C₂ * A₃, by positivity, fun δ hδ w => ?_⟩, fun δ hδ w z => ?_⟩,
    fun X hX => ⟨?_, fun δ hδ w z => ?_⟩, fun X hX => ?_, fun δ hδ => ?_⟩
  · -- (a), the bound
    calc ‖k2Z S.e s δ a₁ a₂ a₃ w‖ ≤ A₁ * ‖tanCommutator S.e s δ a₂ (mulFn a₃ w)‖ := hM₁ _
      _ ≤ A₁ * (C₂ * ‖mulFn a₃ w‖) := by gcongr; exact (h17₂ δ hδ).1 _
      _ ≤ A₁ * (C₂ * (A₃ * ‖w‖)) := by gcongr; exact hM₃ w
      _ = A₁ * C₂ * A₃ * ‖w‖ := by ring
  · -- (a), the adjoint
    simp only [k2Z]
    rw [k44_inner S ha₁, (lem_18_27_39 S hs0 hs1 hδ).2.2.1 a₂ ha₂, k44_inner S ha₃]
  · -- (b), the bound
    obtain ⟨CK, hCK, hK⟩ := h42fd X hX
    refine ⟨max 1 (A₁ ^ 2 * CK * C₃), le_max_left _ _, fun δ hδ w => ?_⟩
    exact k44_chain (zero_le_one.trans hCK) hM₁ (hK δ hδ) h17₃ w
  · -- (b), the adjoint
    simp only [k2Y, k2Y']
    rw [k44_inner S ha₁, (h42fc δ hδ X hX _ _).2, k44_inner S ha₃]
  · -- (c)
    obtain ⟨CK, hCK, hK⟩ := h41fe X hX
    refine ⟨max 1 (A₁ ^ 2 * CK * C₃), le_max_left _ _, fun δ hδ w => ?_⟩
    exact k44_chain (zero_le_one.trans hCK) hM₁ (hK δ hδ) h17₃ w
  · -- (d)
    refine ⟨fun w w' => ?_, fun c w => ?_, fun X hX => ?_⟩
    · simp only [k2Z, k44_mul_add ha₃, k41_comm_add S ha₂, k44_mul_add ha₁]
    · simp only [k2Z, k44_mul_smul ha₃, k41_comm_smul S ha₂, k44_mul_smul ha₁]
    have hXa := k44_isTanCoeff_onCoeff ha₂ X
    obtain ⟨hKadd', hKsmul', CK', hCK', hK'⟩ := h41fb δ hδ X hX
    obtain ⟨CX, hCX, h17X, -⟩ := lem_18_27_17 S.norm_e hs0.le hs1 hXa
    have hKadd : ∀ u u' : L2Fn n, k2KDir S.e s δ a₂ X (u + u') =
        k2KDir S.e s δ a₂ X u + k2KDir S.e s δ a₂ X u' := by
      intro u u'
      rw [h42f0 δ hδ, h42f0 δ hδ, h42f0 δ hδ, hKadd', k41_comm_add S hXa]
      abel
    have hKsmul : ∀ (c : ℂ) (u : L2Fn n), k2KDir S.e s δ a₂ X (c • u) =
        c • k2KDir S.e s δ a₂ X u := by
      intro c u
      rw [h42f0 δ hδ, h42f0 δ hδ, hKsmul', k41_comm_smul S hXa, smul_sub]
    have hKb : ∀ u : L2Fn n, ‖k2KDir S.e s δ a₂ X u‖ ≤ (CK' + CX) * ‖u‖ := by
      intro u
      rw [h42f0 δ hδ]
      calc _ ≤ ‖k2KPrimeDir S.e s δ a₂ X u‖ + ‖tanCommutator S.e s δ (X.onCoeff S.e a₂) u‖ :=
            norm_sub_le _ _
        _ ≤ CK' * ‖u‖ + CX * ‖u‖ := add_le_add (hK' u) ((h17X δ hδ).1 u)
        _ = (CK' + CX) * ‖u‖ := by ring
    refine ⟨fun w w' => ?_, fun c w => ?_, fun w w' => ?_, fun c w => ?_,
      A₁ * (CK' + CX) * A₃, by positivity, fun w => ⟨?_, ?_⟩⟩
    · simp only [k2Y, k44_mul_add ha₃, hKadd, k44_mul_add ha₁]
    · simp only [k2Y, k44_mul_smul ha₃, hKsmul, k44_mul_smul ha₁]
    · simp only [k2Y', k44_mul_add ha₃, hKadd', k44_mul_add ha₁]
    · simp only [k2Y', k44_mul_smul ha₃, hKsmul', k44_mul_smul ha₁]
    · calc ‖k2Y S.e s δ a₁ a₂ X a₃ w‖ ≤ A₁ * ‖k2KDir S.e s δ a₂ X (mulFn a₃ w)‖ := hM₁ _
        _ ≤ A₁ * ((CK' + CX) * ‖mulFn a₃ w‖) := by gcongr; exact hKb _
        _ ≤ A₁ * ((CK' + CX) * (A₃ * ‖w‖)) := by gcongr; exact hM₃ w
        _ = A₁ * (CK' + CX) * A₃ * ‖w‖ := by ring
    · calc ‖k2Y' S.e s δ a₁ a₂ X a₃ w‖ ≤ A₁ * ‖k2KPrimeDir S.e s δ a₂ X (mulFn a₃ w)‖ := hM₁ _
        _ ≤ A₁ * (CK' * ‖mulFn a₃ w‖) := by gcongr; exact hK' _
        _ ≤ A₁ * ((CK' + CX) * (A₃ * ‖w‖)) := by
            gcongr
            · linarith
            · exact hM₃ w
        _ = A₁ * (CK' + CX) * A₃ * ‖w‖ := by ring

end CConvexGromov.Paper
