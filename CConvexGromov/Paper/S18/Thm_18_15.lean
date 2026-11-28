import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Paper.S18.Thm_18_14
import CConvexGromov.Paper.S18.Prop_18_12
import CConvexGromov.Paper.S18.Lem_18_15_14
import CConvexGromov.Foundations.API.Metric

/-!
# Proof of `CConvexGromov.Cited.npz_caratheodory_lower`

Self-contained proof of `CConvexGromov.Cited.npz_caratheodory_lower`.
-/

namespace CConvexGromov.Paper

open CConvexGromov

/-- [cite:npz-comparison] Nikolov–Pflug–Zwonek (Trans. AMS 2011, Prop. 1) and Nikolov
(Ann. Mat. Pura Appl. 2014, Prop. 2): on a bounded ℂ-convex domain,
`γ_Ω(z;v) ≥ |v| / (4 r_Ω(z;v))`. Used in Lemma 2.2, (2.6),
Proposition 5.8, and Corollary 17.10. -/
theorem thm_18_15 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (z : Cn n) (hz : z ∈ Ω) (v : Cn n) (hv : v ≠ 0) :
    ‖v‖ / (4 * dirRadius Ω z v) ≤ caratheodoryReiffen Ω z v := by
  have hΩo : IsOpen Ω := hc.1.1
  have hvn : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hr : 0 < dirRadius Ω z v := dirRadius_pos hΩo hb hz hv
  obtain ⟨ζ, hζ, ha⟩ := lem_18_15_14 hΩo hb hz hv
  obtain ⟨ℓ, c, ⟨hℓ0, hmiss, _⟩, hℓa⟩ := Cited.cconvex_hasComplexSupports Ω hb hc _ ha
  obtain ⟨hUo, -, hUsc⟩ := (thm_18_14 hc).1 hℓ0 0
  have hU : (fun w : Cn n => ℓ w + 0) '' Ω = ℓ '' Ω := by
    congr 1
    funext w
    simp
  rw [hU] at hUo hUsc
  have hp : ℓ z ∈ ℓ '' Ω := Set.mem_image_of_mem _ hz
  have hcU : c ∉ ℓ '' Ω := by
    rintro ⟨w, hw, hwc⟩
    exact hmiss w hw hwc
  have hcp : c - ℓ z = (ζ / (‖v‖ : ℂ)) * ℓ v := by
    rw [← hℓa]
    simp [map_add, map_smul]
  have hnorm : ‖c - ℓ z‖ = dirRadius Ω z v / ‖v‖ * ‖ℓ v‖ := by
    rw [hcp, norm_mul, norm_div, hζ, Complex.norm_real, Real.norm_of_nonneg hvn.le]
  have hne : c ≠ ℓ z := fun h => hcU (h ▸ hp)
  have hℓv : 0 < ‖ℓ v‖ := by
    by_contra h
    have h0 : ‖ℓ v‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
    apply hne
    rw [← sub_eq_zero, ← norm_eq_zero, hnorm, h0, mul_zero]
  have key : ∀ t : ℝ, t < 1 →
      t * (‖v‖ / (4 * dirRadius Ω z v)) ≤ caratheodoryReiffen Ω z v := by
    intro t ht
    obtain ⟨F, hF, hFm, hFp, hbd⟩ := prop_18_12 hUo hUsc hp hcU ht
    have hf : DifferentiableOn ℂ (F ∘ ℓ) Ω :=
      hF.comp ℓ.differentiableOn (Set.mapsTo_image _ _)
    have hfm : Set.MapsTo (F ∘ ℓ) Ω (Metric.ball 0 1) :=
      fun w hw => hFm (Set.mem_image_of_mem _ hw)
    have hle := norm_fderiv_le_caratheodoryReiffen hΩo hz v hf hfm (by simpa using hFp)
    have hFd : DifferentiableAt ℂ F (ℓ z) := hF.differentiableAt (hUo.mem_nhds hp)
    have hfd : fderiv ℂ (F ∘ ℓ) z v = deriv F (ℓ z) * ℓ v := by
      rw [fderiv_comp z hFd ℓ.differentiableAt, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.fderiv, fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
    rw [hfd, norm_mul] at hle
    refine le_trans ?_ hle
    rw [hnorm] at hbd
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    have h3 := mul_le_mul_of_nonneg_right hbd hvn.le
    calc t * ‖v‖ ≤ 4 * (dirRadius Ω z v / ‖v‖ * ‖ℓ v‖) * ‖deriv F (ℓ z)‖ * ‖v‖ := h3
      _ = ‖deriv F (ℓ z)‖ * ‖ℓ v‖ * (4 * dirRadius Ω z v) := by
        field_simp
  have hA : 0 < ‖v‖ / (4 * dirRadius Ω z v) := by positivity
  by_contra hlt
  rw [not_le] at hlt
  have hγ := caratheodoryReiffen_nonneg Ω z v
  have ht : (caratheodoryReiffen Ω z v / (‖v‖ / (4 * dirRadius Ω z v)) + 1) / 2 < 1 := by
    have : caratheodoryReiffen Ω z v / (‖v‖ / (4 * dirRadius Ω z v)) < 1 :=
      (div_lt_one hA).mpr hlt
    linarith
  have h4 := key _ ht
  have h5 : (caratheodoryReiffen Ω z v / (‖v‖ / (4 * dirRadius Ω z v)) + 1) / 2 *
      (‖v‖ / (4 * dirRadius Ω z v)) =
      (caratheodoryReiffen Ω z v + ‖v‖ / (4 * dirRadius Ω z v)) / 2 := by
    field_simp
  rw [h5] at h4
  linarith

end CConvexGromov.Paper
