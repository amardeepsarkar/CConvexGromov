import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Standard.KohnNirenberg.K56Ops
import CConvexGromov.Paper.S18.Lem_18_27_15
import CConvexGromov.Paper.S18.Lem_18_27_31
import CConvexGromov.Paper.S18.Lem_18_27_39
import CConvexGromov.Paper.S18.Lem_18_27_46
import CConvexGromov.Paper.S18.Lem_18_27_49

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Existence of `R₃ = T̃^{(2)}`, node 18.27.56,(e))

`T̃^{(2)}` (the transpose of `Θ ↦ Θ'(Θ)`) is not a Lean definition; it is stated
existentially. The pairing identity (i) is exactly the form consumed by node 61, step (5).

Proof: `R₃` is the closed form, `R₃ ζ = Λζ + c ∧ T̃(b⌟ζ) − Λ(c ∧ (b⌟ζ))`
(`k56_R3`, `K56Ops.lean`). (i): `Θ' = Λ_SΘ + b∧γ`, `γ = T̃^t_cl(c⌟Θ) − c⌟(Λ_SΘ)`; the `Λ` transfer
(39(a), 15.δ6), X4(iii) on `L²` (`k2d_pair2_wedge_contrL2`, `k2d_pair2_wedgeL2`) and 46(b).
(ii): 15.δ5 for `Λ`, 49 for `T̃` (uniform in `δ`), 31(b) for `b⌟`, `c∧` on `tanNormSqForm`, and the
`L²` bound of `c∧`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal SchwartzMap

/-- The scalar `Λ` transfer: `(∫ (Λw) φ) = (∫ w Λ_Sφ)` (39(a) and 15.δ6). -/
theorem k56_integral_tanBessel_schwartz {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) {δ : ℝ} (hδ : 0 < δ) (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)) :
    (∫ x, ((tanBessel S.e s δ w : L2Fn n) : Cn n → ℂ) x * φ x) =
      ∫ x, (w : Cn n → ℂ) x * (tanBesselSchwartz S.e s δ φ) x := by
  have h39 := (lem_18_27_39 S hs0 hs1 hδ).1.1 w (φ.toLp 2 volume)
  have h15 := ((lem_18_27_15 S.norm_e hs0.le hs1).1 δ hδ).2.2.2.2.2.1 φ
  rw [h15] at h39
  calc (∫ x, ((tanBessel S.e s δ w : L2Fn n) : Cn n → ℂ) x * φ x)
      = ∫ x, ((tanBessel S.e s δ w : L2Fn n) : Cn n → ℂ) x *
          ((φ.toLp 2 volume : L2Fn n) : Cn n → ℂ) x := by
        refine integral_congr_ae ?_
        filter_upwards [φ.coeFn_toLp 2 volume] with x hx
        rw [hx]
    _ = ∫ x, (w : Cn n → ℂ) x *
          (((tanBesselSchwartz S.e s δ φ).toLp 2 volume : L2Fn n) : Cn n → ℂ) x := h39
    _ = ∫ x, (w : Cn n → ℂ) x * (tanBesselSchwartz S.e s δ φ) x := by
        refine integral_congr_ae ?_
        filter_upwards [(tanBesselSchwartz S.e s δ φ).coeFn_toLp 2 volume] with x hx
        rw [hx]

/-- `[lem:K2-T2]` There is `C ≥ 0` (independent of `δ`) such that for every `δ > 0` there is
`R₃ : L2Form n 2 →L[ℂ] L2Form n 2` (depending on `δ`) with
(i) `pair2 ζ (Θ'(Θ)) = pair2 (R₃ ζ) Θ` for all `ζ ∈ L2Form n 2` and antisymmetric Schwartz 2-forms `Θ`;
(ii) `ofReal ‖R₃ ζ‖² ≤ ofReal C · tanNormSqForm e s ζ` for all `ζ`. -/
theorem lem_18_27_56 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ → ∃ R₃ : L2Form n 2 →L[ℂ] L2Form n 2,
      -- (i)
      (∀ (ζ : L2Form n 2) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)), (∀ j k, Θ k j = -Θ j k) →
        pair2 ζ (fun j k => ⇑(k2ThetaPrimeS S s δ Θ j k)) =
          pair2 (R₃ ζ) (fun j k => ⇑(Θ j k))) ∧
      -- (ii)
      (∀ ζ : L2Form n 2,
        ENNReal.ofReal (‖R₃ ζ‖ ^ 2) ≤ ENNReal.ofReal C * tanNormSqForm S.e s ζ) := by
  classical
  -- the coefficients
  have hb : ∀ k, Continuous (S.bcoef k) ∧ ∃ C : ℝ, ∀ x, ‖S.bcoef k x‖ ≤ C :=
    fun k => k2d_bddCont (S.isTanCoeffInv_bcoef k)
  have hc : ∀ k, Continuous (S.coeffC k) ∧ ∃ C : ℝ, ∀ x, ‖S.coeffC k x‖ ≤ C :=
    fun k => k2d_bddCont (S.isTanCoeffInv_coeffC k)
  have hbT : ∀ k, Function.HasTemperateGrowth (S.bcoef k) :=
    fun k => (S.isTanCoeffInv_bcoef k).hasTemperateGrowth
  have hcT : ∀ k, Function.HasTemperateGrowth (S.coeffC k) :=
    fun k => (S.isTanCoeffInv_coeffC k).hasTemperateGrowth
  -- the constants, chosen before `δ`
  obtain ⟨C49, hC49, h49⟩ := (lem_18_27_49 S 0 hs0 hs1).1
  have h31 := (lem_18_27_31 S hs0 hs1).2.2.2
  obtain ⟨Cb, hCb, -, -, -, hCbcontr⟩ :=
    h31 S.bcoef fun k => (S.isTanCoeffInv_bcoef k).isTanCoeff
  obtain ⟨Cc, hCc, -, -, hCcwedge, -⟩ :=
    h31 S.coeffC fun k => (S.isTanCoeffInv_coeffC k).isTanCoeff
  obtain ⟨A, hA⟩ : ∃ A : ℝ, ∀ j x, ‖S.coeffC j x‖ ≤ A := by
    choose B hB using fun j => (hc j).2
    refine ⟨∑ j, |B j|, fun j x => (hB j x).trans ((le_abs_self _).trans ?_)⟩
    exact Finset.single_le_sum (f := fun j => |B j|) (fun i _ => abs_nonneg _)
      (Finset.mem_univ j)
  set K : ℝ := 4 * (n : ℝ) ^ 2 * A ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  clear_value K
  refine ⟨3 * (1 + K * C49 * Cb + Cc * Cb), by positivity, fun δ hδ =>
    ⟨k56_R3 S s δ, ?_, ?_⟩⟩
  · -- (i)
    intro ζ Θ hΘ
    have hΛ := k56_integral_tanBessel_schwartz S hs0 hs1 hδ
    rw [k56_R3_apply]
    set y : L2Form n 1 := k2ContrL2 S.bcoef ζ with hy
    have hΛΘ : ∀ j k, k2LamS2 S.e s δ Θ k j = -k2LamS2 S.e s δ Θ j k := by
      intro j k
      rw [k2d_lamS2_apply, k2d_lamS2_apply, hΘ j k, map_neg]
    -- `Θ' = Λ_SΘ + b ∧ γ`
    have e1 : pair2 ζ (fun j k => ⇑(k2ThetaPrimeS S s δ Θ j k)) =
        pair2 ζ (fun j k => ⇑(k2LamS2 S.e s δ Θ j k)) +
          pair2 ζ (fun j k => ⇑(k2WedgeS S.bcoef (k2GammaS S s δ Θ) j k)) :=
      k56_pair2_add_right ζ (k2LamS2 S.e s δ Θ) (k2WedgeS S.bcoef (k2GammaS S s δ Θ))
    -- the `Λ` transfer
    have e2 := k56_pair2_lamS2 S.e s δ hΛ ζ Θ
    -- X4(iii): `pair2 ζ (b ∧ γ) = pair1 (b⌟ζ) γ`
    have e3 : pair2 ζ (fun j k => ⇑(k2WedgeS S.bcoef (k2GammaS S s δ Θ) j k)) =
        pair1 y (fun k => ⇑(k2GammaS S s δ Θ k)) := by
      simp only [k56_coe_wedgeS S.bcoef hbT]
      exact k2d_pair2_wedge_contrL2 S.bcoef hb ζ _
    -- `γ = T̃^t_cl (c⌟Θ) − c⌟(Λ_SΘ)`
    have e4 : pair1 y (fun k => ⇑(k2GammaS S s δ Θ k)) =
        pair1 y (fun k => ⇑(k2TtCl S s δ (k2ContrS S.coeffC Θ) k)) -
          pair1 y (fun k => ⇑(k2ContrS S.coeffC (k2LamS2 S.e s δ Θ) k)) :=
      k56_pair1_sub_right y (k2TtCl S s δ (k2ContrS S.coeffC Θ))
        (k2ContrS S.coeffC (k2LamS2 S.e s δ Θ))
    -- 46(b)
    have e5 := (lem_18_27_46 S hs0 hs1 hδ).2.1 y (k2ContrS S.coeffC Θ)
    -- X4(iii) again, twice
    have e6 : pair1 (k2Ttilde S s δ y) (fun k => ⇑(k2ContrS S.coeffC Θ k)) =
        pair2 (k2WedgeL2 S.coeffC (k2Ttilde S s δ y)) (fun j k => ⇑(Θ j k)) := by
      rw [k2d_pair2_wedgeL2 S.coeffC hc _ Θ hΘ]
      simp only [k56_coe_contrS S.coeffC hcT]
    have e7 : pair1 y (fun k => ⇑(k2ContrS S.coeffC (k2LamS2 S.e s δ Θ) k)) =
        pair2 (k2LamForm2 S.e s δ (k2WedgeL2 S.coeffC y)) (fun j k => ⇑(Θ j k)) := by
      rw [← k56_pair2_lamS2 S.e s δ hΛ, k2d_pair2_wedgeL2 S.coeffC hc _ _ hΛΘ]
      simp only [k56_coe_contrS S.coeffC hcT]
    rw [k56_pair2_sub_left, k56_pair2_add_left, e1, e2, e3, e4, e5, e6, e7]
    ring
  · -- (ii)
    intro ζ
    have hΛb : ∀ w : L2Fn n, ENNReal.ofReal (‖tanBessel S.e s δ w‖ ^ 2) ≤ tanNormSq S.e s w :=
      ((lem_18_27_15 S.norm_e hs0.le hs1).1 δ hδ).2.2.2.2.1
    rw [k56_R3_apply]
    set y : L2Form n 1 := k2ContrL2 S.bcoef ζ with hy
    set P := k2LamForm2 S.e s δ ζ with hP
    set Q := k2WedgeL2 S.coeffC (k2Ttilde S s δ y) with hQ
    set R := k2LamForm2 S.e s δ (k2WedgeL2 S.coeffC y) with hR
    set T := tanNormSqForm S.e s ζ with hT
    have hyT : tanNormSqForm S.e s y ≤ ENNReal.ofReal Cb * T := hCbcontr ζ
    have hPb : ENNReal.ofReal (‖P‖ ^ 2) ≤ T := k56_lamForm2_bound S.e s δ hΛb ζ
    have hQb : ENNReal.ofReal (‖Q‖ ^ 2) ≤ ENNReal.ofReal (K * C49 * Cb) * T := by
      have h1 : ‖Q‖ ^ 2 ≤ K * ‖k2Ttilde S s δ y‖ ^ 2 :=
        hK ▸ k56_norm_sq_wedgeL2_le S.coeffC (fun j => (hc j).1) hA _
      have h2 : ENNReal.ofReal (‖k2Ttilde S s δ y‖ ^ 2) ≤
          ENNReal.ofReal C49 * (ENNReal.ofReal Cb * T) :=
        (h49 δ hδ y).trans (by gcongr)
      calc ENNReal.ofReal (‖Q‖ ^ 2) ≤ ENNReal.ofReal (K * ‖k2Ttilde S s δ y‖ ^ 2) :=
            ENNReal.ofReal_le_ofReal h1
        _ = ENNReal.ofReal K * ENNReal.ofReal (‖k2Ttilde S s δ y‖ ^ 2) := ENNReal.ofReal_mul hK0
        _ ≤ ENNReal.ofReal K * (ENNReal.ofReal C49 * (ENNReal.ofReal Cb * T)) :=
            by gcongr
        _ = ENNReal.ofReal (K * C49 * Cb) * T := by
            rw [ENNReal.ofReal_mul (mul_nonneg hK0 hC49), ENNReal.ofReal_mul hK0]
            ring
    have hRb : ENNReal.ofReal (‖R‖ ^ 2) ≤ ENNReal.ofReal (Cc * Cb) * T := by
      calc ENNReal.ofReal (‖R‖ ^ 2) ≤ tanNormSqForm S.e s (k2WedgeL2 S.coeffC y) :=
            k56_lamForm2_bound S.e s δ hΛb _
        _ ≤ ENNReal.ofReal Cc * tanNormSqForm S.e s y := hCcwedge y
        _ ≤ ENNReal.ofReal Cc * (ENNReal.ofReal Cb * T) := by gcongr
        _ = ENNReal.ofReal (Cc * Cb) * T := by
            rw [ENNReal.ofReal_mul hCc]
            ring
    have hsq : ‖P + Q - R‖ ^ 2 ≤ 3 * (‖P‖ ^ 2 + ‖Q‖ ^ 2 + ‖R‖ ^ 2) := by
      have h1 : ‖P + Q - R‖ ≤ ‖P‖ + ‖Q‖ + ‖R‖ := by
        have := norm_add_le P Q
        have := norm_sub_le (P + Q) R
        linarith
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      nlinarith [sq_nonneg (‖P‖ - ‖Q‖), sq_nonneg (‖Q‖ - ‖R‖), sq_nonneg (‖P‖ - ‖R‖)]
    calc ENNReal.ofReal (‖P + Q - R‖ ^ 2)
        ≤ ENNReal.ofReal (3 * (‖P‖ ^ 2 + ‖Q‖ ^ 2 + ‖R‖ ^ 2)) := ENNReal.ofReal_le_ofReal hsq
      _ = ENNReal.ofReal 3 * (ENNReal.ofReal (‖P‖ ^ 2) + ENNReal.ofReal (‖Q‖ ^ 2) +
            ENNReal.ofReal (‖R‖ ^ 2)) := by
          rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
            ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ ‖P‖ ^ 2 + ‖Q‖ ^ 2)
              (by positivity : (0 : ℝ) ≤ ‖R‖ ^ 2),
            ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ ‖P‖ ^ 2)
              (by positivity : (0 : ℝ) ≤ ‖Q‖ ^ 2)]
      _ ≤ ENNReal.ofReal 3 * (T + ENNReal.ofReal (K * C49 * Cb) * T +
            ENNReal.ofReal (Cc * Cb) * T) := by
          gcongr
      _ = ENNReal.ofReal (3 * (1 + K * C49 * Cb + Cc * Cb)) * T := by
          have e3 : ENNReal.ofReal (3 * (1 + K * C49 * Cb + Cc * Cb)) = ENNReal.ofReal 3 *
              (1 + ENNReal.ofReal (K * C49 * Cb) + ENNReal.ofReal (Cc * Cb)) := by
            rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 3),
              ENNReal.ofReal_add (by positivity : (0 : ℝ) ≤ 1 + K * C49 * Cb)
                (by positivity : (0 : ℝ) ≤ Cc * Cb),
              ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ 1)
                (by positivity : (0 : ℝ) ≤ K * C49 * Cb), ENNReal.ofReal_one]
          rw [e3]
          ring

end CConvexGromov.Paper
