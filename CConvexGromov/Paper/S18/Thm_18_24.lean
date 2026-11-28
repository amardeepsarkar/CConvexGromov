import CConvexGromov.Foundations.API.Sobolev
import CConvexGromov.Foundations.Domains
import CConvexGromov.Cited.Gagliardo
import CConvexGromov.Paper.S18.Lem_18_24_1
import CConvexGromov.Paper.S18.Lem_18_24_4

/-!
# Proof of `CConvexGromov.Cited.restriction_zeroExtension`

Self-contained proof of `CConvexGromov.Cited.restriction_zeroExtension`.
-/

namespace CConvexGromov.Paper

open CConvexGromov MeasureTheory
open scoped ENNReal

/-- Scalar form of the zero-extension estimate: if `f` vanishes a.e. outside `D` and `F = f` a.e.
on `D`, then `‖f‖²_{H^s} ≤ C ‖F‖²_{H^s}`. Gagliardo equivalence, the difference inequality
`lem_18_24_1` and the Hardy-type bound `lem_18_24_4`. -/
private lemma scalar_bound {n : ℕ} (hn : 1 ≤ n) {D : Set (Cn n)} (hb : Bornology.IsBounded D)
    (hDo : IsOpen D) (hL : HasLipschitzBoundary D) {s : ℝ} (hs : 0 < s ∧ s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ f F : L2Fn n,
      ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict Dᶜ] 0 →
      ((F : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict D] ((f : L2Fn n) : Cn n → ℂ) →
      sobolevNormSqFn s 0 f ≤ ENNReal.ofReal C * sobolevNormSqFn s 0 F := by
  obtain ⟨A, c₁, c₂, hA, hc₁, hc₂, -, hequiv⟩ :=
    Cited.gagliardo_equiv hn s ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨C, hC, hW⟩ := lem_18_24_4 hn hb hDo hL hs
  refine ⟨(1 + 2 * C) * c₂ / c₁, by positivity, fun f F hf hF => ?_⟩
  have hDm : MeasurableSet D := hDo.measurableSet
  have hFm : Measurable ((F : L2Fn n) : Cn n → ℂ) := (Lp.stronglyMeasurable F).measurable
  -- `f = 1_D F` almost everywhere
  have hae : ((f : L2Fn n) : Cn n → ℂ) =ᵐ[volume] D.indicator ((F : L2Fn n) : Cn n → ℂ) := by
    have h1' : ∀ᵐ x ∂(volume.restrict Dᶜ), ((f : L2Fn n) : Cn n → ℂ) x = 0 := hf
    have h2' : ∀ᵐ x ∂(volume.restrict D),
        ((F : L2Fn n) : Cn n → ℂ) x = ((f : L2Fn n) : Cn n → ℂ) x := hF
    have h1 := (ae_restrict_iff' hDm.compl).mp h1'
    have h2 := (ae_restrict_iff' hDm).mp h2'
    filter_upwards [h1, h2] with x hx1 hx2
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      exact (hx2 hx).symm
    · rw [Set.indicator_of_notMem hx]
      exact hx1 hx
  -- the Gagliardo integral of `f` is that of `1_D F`
  have hg : gagliardoSeminormSqFn s f =
      Standard.Restriction.gagl s (D.indicator ((F : L2Fn n) : Cn n → ℂ)) := by
    rw [Standard.Restriction.gagliardoSeminormSqFn_eq_gagl]
    unfold Standard.Restriction.gagl
    refine lintegral_congr fun z => lintegral_congr_ae ?_
    have hz : (((f : L2Fn n) : Cn n → ℂ) ∘ fun x => x + z) =ᵐ[volume]
        (D.indicator ((F : L2Fn n) : Cn n → ℂ) ∘ fun x => x + z) :=
      (measurePreserving_add_right volume z).quasiMeasurePreserving.ae_eq_comp hae
    filter_upwards [hae, hz] with x hx1 hx2
    have hx2' : ((f : L2Fn n) : Cn n → ℂ) (x + z) =
        D.indicator ((F : L2Fn n) : Cn n → ℂ) (x + z) := hx2
    rw [hx2', hx1]
  -- the `L²` norm of `f` is at most that of `F`
  have hnorm : ENNReal.ofReal (‖f‖ ^ 2) ≤ ∫⁻ x, ‖((F : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
    rw [← L2Fn.lintegral_enorm_sq f]
    have hcongr : ∫⁻ x, ‖((f : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 =
        ∫⁻ x, ‖D.indicator ((F : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2 := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with x hx
      rw [hx]
    rw [hcongr]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, enorm_zero]
      simp
  have hsplit := lem_18_24_1 hDm s hFm
  have hWF := hW _ hFm
  have h1 := (hequiv f).1
  have h2 := (hequiv F).2
  rw [← L2Fn.lintegral_enorm_sq F, Standard.Restriction.gagliardoSeminormSqFn_eq_gagl] at h2
  have hmain : ENNReal.ofReal c₁ * sobolevNormSqFn s 0 f ≤
      (1 + 2 * ENNReal.ofReal C) * (ENNReal.ofReal c₂ * sobolevNormSqFn s 0 F) := by
    calc ENNReal.ofReal c₁ * sobolevNormSqFn s 0 f
        ≤ ENNReal.ofReal (‖f‖ ^ 2) + gagliardoSeminormSqFn s f := h1
      _ ≤ (∫⁻ x, ‖((F : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) +
            (Standard.Restriction.gagl s ((F : L2Fn n) : Cn n → ℂ) +
              2 * (ENNReal.ofReal C * ((∫⁻ x, ‖((F : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) +
                Standard.Restriction.gagl s ((F : L2Fn n) : Cn n → ℂ)))) := by
          rw [hg]
          exact add_le_add hnorm
            (hsplit.trans (add_le_add le_rfl (mul_le_mul' le_rfl hWF)))
      _ = (1 + 2 * ENNReal.ofReal C) * ((∫⁻ x, ‖((F : L2Fn n) : Cn n → ℂ) x‖ₑ ^ 2) +
            Standard.Restriction.gagl s ((F : L2Fn n) : Cn n → ℂ)) := by ring
      _ ≤ (1 + 2 * ENNReal.ofReal C) * (ENNReal.ofReal c₂ * sobolevNormSqFn s 0 F) :=
          mul_le_mul' le_rfl h2
  have hconst : ENNReal.ofReal ((1 + 2 * C) * c₂ / c₁) =
      ENNReal.ofReal c₁⁻¹ * ((1 + 2 * ENNReal.ofReal C) * ENNReal.ofReal c₂) := by
    rw [show (1 + 2 * C) * c₂ / c₁ = c₁⁻¹ * ((1 + 2 * C) * c₂) by
        rw [div_eq_mul_inv, mul_comm],
      ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le), ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  calc sobolevNormSqFn s 0 f
      = ENNReal.ofReal c₁⁻¹ * (ENNReal.ofReal c₁ * sobolevNormSqFn s 0 f) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc₁.le),
          inv_mul_cancel₀ hc₁.ne', ENNReal.ofReal_one, one_mul]
    _ ≤ ENNReal.ofReal c₁⁻¹ *
          ((1 + 2 * ENNReal.ofReal C) * (ENNReal.ofReal c₂ * sobolevNormSqFn s 0 F)) :=
        mul_le_mul' le_rfl hmain
    _ = ENNReal.ofReal ((1 + 2 * C) * c₂ / c₁) * sobolevNormSqFn s 0 F := by
        rw [hconst]
        ring


/-- [cite:restriction-extension] McLean (2000, Thm. 3.33, 3.40) and Hewett–Moiola (2017,
Lemma 2.1), blueprint Theorem `cite:restriction-extension`: on a bounded Lipschitz
domain `D`, for `0 < s < 1/2`, the zero-extension norm `‖E₀u‖_{H^s(ℝ²ⁿ)}` is bounded by a
constant multiple of the restriction norm `‖u‖_{H^s(D)}` on forms supported in `D`.
Used in Lemma 17.2. -/
theorem thm_18_24 {n q : ℕ} (D : Set (Cn n)) (hb : Bornology.IsBounded D)
    (hD : IsDomain D) (hL : HasLipschitzBoundary D) (s : ℝ) (hs : 0 < s ∧ s < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ u : L2Form n q, SupportedIn D u →
      sobolevNormSq s 0 u ≤ ENNReal.ofReal C * restrSobolevNormSq D s u := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · -- `n = 0`: `D` is the whole (one-point) space and the two norms coincide
    subst hn
    refine ⟨1, one_pos, fun u _ => ?_⟩
    rw [ENNReal.ofReal_one, one_mul]
    have hDuniv : D = Set.univ := by
      have : Subsingleton (Cn 0) := ⟨fun a b => by ext i; exact i.elim0⟩
      obtain ⟨y, hy⟩ := hD.2.nonempty
      exact Set.eq_univ_iff_forall.mpr fun x => by rwa [Subsingleton.elim x y]
    unfold restrSobolevNormSq
    refine le_iInf₂ fun U hU => ?_
    have hUu : ∀ I, U.ofLp I = u.ofLp I := by
      intro I
      have h1 := hU I
      rw [hDuniv, Measure.restrict_univ] at h1
      exact Lp.ext h1
    unfold sobolevNormSq
    exact le_of_eq (Finset.sum_congr rfl fun I _ => by rw [hUu I])
  · obtain ⟨C, hC, hsc⟩ := scalar_bound hn hb hD.1 hL hs
    refine ⟨C, hC, fun u hu => ?_⟩
    unfold restrSobolevNormSq
    rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun U => ?_
    rw [ENNReal.mul_iInf_of_ne (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top]
    refine le_iInf fun hU => ?_
    unfold sobolevNormSq
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun I _ => hsc (u.ofLp I) (U.ofLp I) (hu I) (hU I)


end CConvexGromov.Paper
