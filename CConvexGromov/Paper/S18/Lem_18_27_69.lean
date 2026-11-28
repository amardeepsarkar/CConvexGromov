import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs
import CConvexGromov.Foundations.Pluripotential
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_35
import CConvexGromov.Paper.S18.Lem_18_27_38
import CConvexGromov.Paper.S18.Lem_18_27_49
import CConvexGromov.Paper.S18.Lem_18_27_63
import CConvexGromov.Paper.S18.Lem_18_27_64
import CConvexGromov.Paper.S18.Lem_18_27_65
import CConvexGromov.Paper.S18.Lem_18_27_66
import CConvexGromov.Paper.S18.Lem_18_27_67
import CConvexGromov.Paper.S18.Lem_18_27_68

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.69 (K2.21, `lem:K2-v-in-V`): `v ∈ 𝒱` and its tangential norm

Kohn–Nirenberg boundary regularity step. For a KN triple `(f, u, g)`: `ǔ = S.pushForm u`, `ǧ = S.push (g.ofLp default)`,
`v := χ₂ T̃ (χ₁ ǔ)`, `G_δ := M_{χ₂} Λ (M_{χ₁} ǧ)`. "Admissible with constants `C_R, C₂', C₃'`":
`R` satisfies 52(i) and `ofReal ‖R† z‖² ≤ ofReal C_R · tanNormSqForm z`; `R₂` satisfies 55(i) and
`ofReal ‖R₂ z‖² ≤ ofReal C₂' · tanNormSqForm z`; `R₃` satisfies 56(i) and
`ofReal ‖R₃ ζ‖² ≤ ofReal C₃' · tanNormSqForm ζ`.

Proof: from 30, 35(b), 38, 49, 63–68; helpers `k69_*`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace ContDiff SchwartzMap

/-- From `a ^ 2 ≤ K * b ^ 2` (all nonnegative) to `a ≤ (K + 1) * b`. -/
theorem k69_le_of_sq_le {a b K : ℝ} (_ha : 0 ≤ a) (hb : 0 ≤ b) (hK : 0 ≤ K)
    (h : a ^ 2 ≤ K * b ^ 2) : a ≤ (K + 1) * b := by
  by_contra hc'
  have hc : (K + 1) * b < a := not_le.mp hc'
  have h1 : 0 ≤ (K + 1) * b := by positivity
  have h2 : ((K + 1) * b) * ((K + 1) * b) < a * a := mul_self_lt_mul_self h1 hc
  have h3 : 0 ≤ (K ^ 2 + K + 1) * b ^ 2 := by positivity
  nlinarith

/-- Converting a chain `ofReal x ≤ ofReal A * t ≤ ofReal A * ofReal B` into `x ≤ A * B`. -/
theorem k69_real_of_ennreal {x A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) {t : ℝ≥0∞}
    (h1 : ENNReal.ofReal x ≤ ENNReal.ofReal A * t) (h2 : t ≤ ENNReal.ofReal B) :
    x ≤ A * B := by
  have h : ENNReal.ofReal x ≤ ENNReal.ofReal (A * B) := by
    rw [ENNReal.ofReal_mul hA]
    exact h1.trans (by gcongr)
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hA hB)).1 h

/-- The final real inequality of node 69 (`X = ‖G_δ‖`, `F = ‖f‖`). -/
theorem k69_arith {z γ v X F a b c C : ℝ} (hX : 0 ≤ X) (hF : 0 ≤ F) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hC : 0 ≤ C) (hγ0 : 0 ≤ γ) (hv0 : 0 ≤ v) (hz : z ^ 2 ≤ b * F ^ 2)
    (hγ : γ ≤ X + (a + 1) * F) (hv : v ≤ c * F) :
    C * (z ^ 2 + γ ^ 2 + v ^ 2) ≤ (c + C * (b + c ^ 2 + (a + 2) ^ 2)) * (X + F) ^ 2 := by
  have hF2 : F ^ 2 ≤ (X + F) ^ 2 := by nlinarith
  have hγ1 : γ ≤ (a + 2) * (X + F) := by nlinarith [mul_nonneg ha hX]
  have hγ2 : γ ^ 2 ≤ (a + 2) ^ 2 * (X + F) ^ 2 := by
    have h0 : 0 ≤ (a + 2) * (X + F) := by positivity
    nlinarith [mul_le_mul hγ1 hγ1 hγ0 h0]
  have hv1 : v ≤ c * (X + F) := by nlinarith [mul_nonneg hc hX]
  have hv2 : v ^ 2 ≤ c ^ 2 * (X + F) ^ 2 := by
    have h0 : 0 ≤ c * (X + F) := by positivity
    nlinarith [mul_le_mul hv1 hv1 hv0 h0]
  have hz2 : z ^ 2 ≤ b * (X + F) ^ 2 := hz.trans (mul_le_mul_of_nonneg_left hF2 hb)
  have hsum : z ^ 2 + γ ^ 2 + v ^ 2 ≤ (b + c ^ 2 + (a + 2) ^ 2) * (X + F) ^ 2 := by
    nlinarith [hz2, hγ2, hv2]
  calc C * (z ^ 2 + γ ^ 2 + v ^ 2) ≤ C * ((b + c ^ 2 + (a + 2) ^ 2) * (X + F) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum hC
    _ ≤ (c + C * (b + c ^ 2 + (a + 2) ^ 2)) * (X + F) ^ 2 := by
        nlinarith [mul_nonneg hc (sq_nonneg (X + F))]

/-- Node 18.27.69. For all `C_R, C₂', C₃' ≥ 0` there is `C ≥ 0` such that for every `δ > 0`,
admissible `R, R₂, R₃` with these constants, and every KN triple: `InV D (pullForm v)`,
`‖v‖ ≤ C ‖f‖`, and `tanNormSqForm e s v ≤ ofReal (C (‖G_δ‖ + ‖f‖)²)`. -/
theorem lem_18_27_69 {n : ℕ} (hn : 1 ≤ n) (S : ShearData n) (D : Set (Cn n))
    (hb : Bornology.IsBounded D) (hpc : IsPseudoconvex D) (p : Cn n) (r : ℝ)
    (G : GraphChart D p) (hG : G.toShearData = S) (hr : r ≤ G.r) {s : ℝ} (hs0 : 0 < s)
    (hs1 : s ≤ 1) (hsub : SubellipticEstimate D 0 s)
    (χ : Cn n → ℂ) (hχ : IsTestFn (Metric.ball p r) χ)
    (Ξ : K2Cutoffs S p r χ) :
    ∀ CR C₂' C₃' : ℝ, 0 ≤ CR → 0 ≤ C₂' → 0 ≤ C₃' → ∃ C : ℝ, 0 ≤ C ∧ ∀ δ : ℝ, 0 < δ →
      ∀ (R : L2Fn n →L[ℂ] L2Form n 1) (R₂ : L2Form n 1 →L[ℂ] L2Form n 2)
        (R₃ : L2Form n 2 →L[ℂ] L2Form n 2),
      (∀ (W : L2Fn n) (Ψ : Fin n → 𝓢(Cn n, ℂ)),
        (∫ x, (W : Cn n → ℂ) x * (divbarYS S (k2TcCl S s δ Ψ)) x) =
            (∫ x, (W : Cn n → ℂ) x * (tanBesselSchwartz S.e s δ (divbarYS S Ψ)) x) +
              pair1 (R W) (fun k => ⇑(Ψ k))) →
      (∀ z : L2Form n 1, ENNReal.ofReal (‖ContinuousLinearMap.adjoint R z‖ ^ 2) ≤
        ENNReal.ofReal CR * tanNormSqForm S.e s z) →
      (∀ (z : L2Form n 1) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)), (∀ j k, Θ k j = -Θ j k) →
        pair1 z (fun k => ⇑(k2TtCl S s δ (deltaTildeYS S Θ) k)) =
          pair1 z (fun k => ⇑(deltaTildeYS S (k2ThetaPrimeS S s δ Θ) k)) +
            pair2 (R₂ z) (fun j k => ⇑(Θ j k))) →
      (∀ z : L2Form n 1, ENNReal.ofReal (‖R₂ z‖ ^ 2) ≤
        ENNReal.ofReal C₂' * tanNormSqForm S.e s z) →
      (∀ (ζ : L2Form n 2) (Θ : Fin n → Fin n → 𝓢(Cn n, ℂ)), (∀ j k, Θ k j = -Θ j k) →
        pair2 ζ (fun j k => ⇑(k2ThetaPrimeS S s δ Θ j k)) =
          pair2 (R₃ ζ) (fun j k => ⇑(Θ j k))) →
      (∀ ζ : L2Form n 2, ENNReal.ofReal (‖R₃ ζ‖ ^ 2) ≤
        ENNReal.ofReal C₃' * tanNormSqForm S.e s ζ) →
      ∀ (f u : L2Form n 1) (g : L2Form n 0), KNTriple D f u g →
        InV D (S.pullForm (mulForm Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ (S.pushForm u))))) ∧
        ‖mulForm Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ (S.pushForm u)))‖ ≤ C * ‖f‖ ∧
        tanNormSqForm S.e s (mulForm Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ (S.pushForm u)))) ≤
          ENNReal.ofReal
            (C * (‖mulFn Ξ.χ₂ (tanBessel S.e s δ (mulFn Ξ.χ₁ (S.push (g.ofLp default))))‖ +
              ‖f‖) ^ 2) := by
  intro CR C₂' C₃' hCR hC₂ hC₃
  obtain ⟨C67, hC67, h67⟩ := lem_18_27_67 S p r hs0 hs1 χ hχ Ξ CR hCR
  obtain ⟨C68, hC68, h68⟩ :=
    (lem_18_27_68 S D hpc p r G hG hr hs0 hs1 χ hχ Ξ).2 C₂' C₃' hC₂ hC₃
  obtain ⟨C65, hC65, h65⟩ := lem_18_27_65 hn S D hb hpc p r G hG hr hs0 hs1 hsub χ hχ Ξ
  obtain ⟨C64, hC64, h64⟩ := lem_18_27_64 S p r hs0 hs1 χ hχ Ξ
  obtain ⟨-, -, -, -, -, -, -, ⟨hK2c, hK2r⟩, -, -, -, hnorm⟩ :=
    ((lem_18_27_35 S p r).2 χ hχ).2.2 Ξ
  obtain ⟨C63, hC63, h63⟩ := lem_18_27_63 hn S D p G hG hs0 hs1 hsub _ hK2c
    (hK2r.trans (Metric.ball_subset_ball hr))
  obtain ⟨C49, hC49, h49b⟩ := (lem_18_27_49 S p hs0 hs1).1
  -- constants: `‖v‖ ≤ C2 ‖f‖`, `‖X^v‖ ≤ (C67 C65 + 1) ‖f‖`, `‖ζ^v‖² ≤ C68 C65 ‖f‖²`
  have hC65' : 0 ≤ C65 := hC65.le
  have hC63' : 0 ≤ C63 := hC63.le
  refine ⟨(C49 * (C64 * C65) + 1) + C63 * (C68 * C65 + (C49 * (C64 * C65) + 1) ^ 2 +
      (C67 * C65 + 2) ^ 2), by positivity,
    fun δ hδ R R₂ R₃ hR hRb hR₂ hR₂b hR₃ hR₃b f u g hT => ?_⟩
  obtain ⟨-, ⟨hu, -, -⟩, hc, -, he, -⟩ := lem_18_27_38 S D hT
  have h66 := lem_18_27_66 S D hpc p r G hG hr hs0 hs1 hδ χ Ξ R hR (S.pushForm u)
    (S.push (g.ofLp default)) hu he
  have h68a := (lem_18_27_68 S D hpc p r G hG hr hs0 hs1 χ hχ Ξ).1 δ hδ R₂ R₃ hR₂ hR₃
    (S.pushForm u) hu hc
  have hΩm : MeasurableSet (k2Omega S D) := (S.shear.isOpenMap D hpc.1).measurableSet
  have h65' := h65 f u g hT
  -- clause 2: `‖v‖ ≤ ‖T̃(χ₁ǔ)‖` (30(a), `‖χ₂‖ ≤ 1`) and 49, 64, 65
  have hv : ‖mulForm Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ (S.pushForm u)))‖ ≤
      (C49 * (C64 * C65) + 1) * ‖f‖ := by
    have hχ1 : tanNormSqForm S.e s (mulForm Ξ.χ₁ (S.pushForm u)) ≤
        ENNReal.ofReal (C64 * (C65 * ‖f‖ ^ 2)) := by
      rw [ENNReal.ofReal_mul hC64]
      exact (le_add_right (le_add_right le_rfl)).trans
        ((h64 (S.pushForm u)).trans (mul_le_mul_of_nonneg_left h65' (by positivity)))
    have hT2 := k69_real_of_ennreal hC49 (by positivity) (h49b δ hδ _) hχ1
    have hvT := ((lem_18_27_30 S).1.2.1 Ξ.χ₂ 1 Ξ.smooth₂.continuous.aestronglyMeasurable
      (fun y => (hnorm y).2.1)).2.2.2.2.2 1
      (k2Ttilde S s δ (mulForm Ξ.χ₁ (S.pushForm u)))
    have hTf := k69_le_of_sq_le (K := C49 * (C64 * C65)) (norm_nonneg _) (norm_nonneg f)
      (by positivity) (hT2.trans_eq (by ring))
    linarith
  refine ⟨⟨(k2d_supportedIn_pullForm_iff_image S).2 h66.1, ⟨_, h68a⟩, ⟨_, h66.2.2.2⟩⟩,
    hv.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity))
      (norm_nonneg _)), ?_⟩
  -- clause 3: 63, with `‖γ^v‖ ≤ ‖G_δ‖ + ‖X^v‖` (66, 30(c)) and 67, 68(b), 65
  have hvK : SupportedIn (S.shear '' (S.shear.symm '' tsupport Ξ.χ₂))
      (mulForm Ξ.χ₂ (k2Ttilde S s δ (mulForm Ξ.χ₁ (S.pushForm u)))) := by
    have hA : S.shear '' (S.shear.symm '' tsupport Ξ.χ₂) = tsupport Ξ.χ₂ :=
      S.shear.toEquiv.image_symm_image _
    rw [hA]
    exact k66_supportedIn_mulForm_fn Ξ.smooth₂.continuous (fun y => (hnorm y).2.1)
      (isClosed_tsupport _).measurableSet (fun y hy => image_eq_zero_of_notMem_tsupport hy) _
  have h63' := h63 _ _ _ h66.1 hvK h68a h66.2.2.2
  have hX2 := k69_real_of_ennreal hC67 (by positivity) (h67 δ hδ R hRb (S.pushForm u)) h65'
  have hX := k69_le_of_sq_le (K := C67 * C65) (norm_nonneg _) (norm_nonneg f) (by positivity)
    (hX2.trans_eq (by ring))
  have hζ2 := k69_real_of_ennreal hC68 (by positivity)
    (h68 δ hδ R₂ R₃ hR₂b hR₃b (S.pushForm u)) h65'
  obtain ⟨-, -, hcut, -⟩ := (lem_18_27_30 S).2.2.1 D hΩm
  refine h63'.trans (ENNReal.ofReal_le_ofReal ?_)
  exact k69_arith (norm_nonneg _) (norm_nonneg f) (by positivity) (by positivity)
    (by positivity) hC63' (norm_nonneg _) (norm_nonneg _) (hζ2.trans_eq (by ring))
    ((hcut _).trans ((norm_sub_le _ _).trans (add_le_add le_rfl hX))) hv

end CConvexGromov.Paper
