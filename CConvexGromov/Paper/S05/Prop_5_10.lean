import CConvexGromov.Foundations.Domains
import CConvexGromov.Foundations.CConvex
import CConvexGromov.Foundations.Kobayashi
import CConvexGromov.Foundations.MetricGeometry
import CConvexGromov.Foundations.FiniteType
import CConvexGromov.Foundations.API.Domains
import CConvexGromov.Foundations.API.FiniteType
import CConvexGromov.Foundations.API.Kobayashi
import CConvexGromov.Foundations.API.Metric
import CConvexGromov.Cited.ApsSupports
import CConvexGromov.Cited.Dangelo
import CConvexGromov.Cited.WzQuadrilaterals
import CConvexGromov.Cited.SignedDistance
import CConvexGromov.Paper.S02.Lem_2_2
import CConvexGromov.Paper.S02.Lem_2_4
import CConvexGromov.Paper.S04.Thm_4_1
import CConvexGromov.Paper.S05.Prop_5_10_mp

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Proposition 5.10: Gromov hyperbolicity and finite type on smooth `ℂ`-convex domains

On a bounded `ℂ`-convex domain `Ω ⋐ ℂⁿ` (`n ≥ 2`) with `C^∞` boundary, `(Ω, k_Ω)` is Gromov
hyperbolic if and only if `∂Ω` is of finite D'Angelo one-type (`IsFiniteType Ω`). The forward
implication is `prop_5_10_mp` (`Prop_5_10_mp.lean`); the converse implication `prop_5_10_mpr` and
the full equivalence `prop_5_10` are stated here.
-/

namespace CConvexGromov.Paper

open CConvexGromov

section Aux

open scoped ContDiff ENNReal Topology

private lemma signedDist_isLocalDefiningFunction {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hcd : ContDiffOn ℝ ∞ (signedDist Ω) (tubularNbhd Ω r₀))
    (hgrad : ∀ x ∈ tubularNbhd Ω r₀, ‖realGrad (signedDist Ω) x‖ = 1)
    {p : Cn n} (hp : p ∈ frontier Ω) :
    IsLocalDefiningFunction ∞ Ω p (signedDist Ω) := by
  have hfr_ne : (frontier Ω).Nonempty := frontier_nonempty_of_isBounded_isDomain hn hb hD
  refine ⟨tubularNbhd Ω r₀, tubularNbhd_mem_nhds hr₀ hp, hcd,
    fun x _ => (signedDist_neg_iff hD.isOpen hfr_ne x).symm, ?_⟩
  have hnorm : ‖realGrad (signedDist Ω) p‖ = 1 :=
    hgrad p (frontier_subset_tubularNbhd hr₀ hp)
  have hrg_ne : realGrad (signedDist Ω) p ≠ 0 :=
    norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  exact (realLinearToVec_eq_zero_iff (fderiv ℝ (signedDist Ω) p)).not.mp hrg_ne

private lemma maxPlaneType_one_lt_top_of_isFiniteType {n : ℕ} (hn : 1 ≤ n) {Ω : Set (Cn n)}
    (hb : Bornology.IsBounded Ω) (hD : IsDomain Ω) (hs : HasSmoothBoundary Ω)
    (hf : IsFiniteType Ω) :
    maxPlaneType Ω 1 < ⊤ := by
  obtain ⟨r₀, hr₀, hcd, hgrad, -, -⟩ :=
    Cited.signedDist_contDiff hn ⊤ le_top Ω hb hD (hs.hasCkBoundary_enat ⊤)
  have hloc : ∀ p ∈ frontier Ω, IsLocalDefiningFunction ∞ Ω p (signedDist Ω) :=
    fun p hp => signedDist_isLocalDefiningFunction hn hb hD hr₀ hcd hgrad hp
  refine maxPlaneType_lt_top_of_globalDefiningFunction hb (isOpen_tubularNbhd Ω r₀)
    (frontier_subset_tubularNbhd hr₀) hcd hloc fun p hp E hE => ?_
  have hone : oneTypeWith (signedDist Ω) p = oneType Ω p :=
    (oneType_eq_oneTypeWith_of_indep (hloc p hp)
      (fun ρ hρ => Cited.oneType_independent Ω p ρ (signedDist Ω) hρ (hloc p hp))).symm
  have hlt : (planeVanishingOrder (fun ζ : Cn 1 => signedDist Ω (p + E ζ)) : ℝ≥0∞) < ⊤ :=
    calc (planeVanishingOrder (fun ζ : Cn 1 => signedDist Ω (p + E ζ)) : ℝ≥0∞)
        ≤ planeTypeWith 1 (signedDist Ω) p := le_planeTypeWith_of_isometry hE
      _ ≤ oneTypeWith (signedDist Ω) p := planeTypeWith_one_le_oneTypeWith (signedDist Ω) p
      _ = oneType Ω p := hone
      _ < ⊤ := hf p hp
  rw [lt_top_iff_ne_top]
  intro ht
  simp [ht] at hlt

end Aux

/-- Converse direction of Proposition 5.10: let `Ω ⋐ ℂⁿ`, `n ≥ 2`, be a bounded `ℂ`-convex domain
with `C^∞` boundary (`HasSmoothBoundary Ω`). If `∂Ω` is of finite type (`IsFiniteType Ω`), then
`(Ω, k_Ω)` is Gromov hyperbolic (`IsGromovHyperbolicFor (kobayashiDist Ω) Ω`). -/
theorem prop_5_10_mpr {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    IsFiniteType Ω → IsGromovHyperbolicFor (kobayashiDist Ω) Ω := by
  intro hf
  have hn1 : 1 ≤ n := by omega
  have hD : IsDomain Ω := hc.isDomain
  have hcs : HasComplexSupports Ω := Cited.cconvex_hasComplexSupports Ω hb hc
  have hM1 : maxPlaneType Ω 1 < ⊤ :=
    maxPlaneType_one_lt_top_of_isFiniteType hn1 hb hD hs hf
  have hgrom_trunc : IsGromovHyperbolicFor (truncDirGaugeDist Ω 1) Ω :=
    (thm_4_1_planeType_iff_gromov Ω hb hD hs hcs 1 le_rfl hn1).mp hM1
  have hdist_eq : truncDirGaugeDist Ω 1 = dirGaugeDist Ω := by
    funext z w
    exact truncDirGaugeDist_one_eq_dirGaugeDist Ω z w
  have hgrom_dir : IsGromovHyperbolicFor (dirGaugeDist Ω) Ω := hdist_eq ▸ hgrom_trunc
  have hbi : BiLipschitzEquivOn (dirGaugeDist Ω) (kobayashiDist Ω) Ω := by
    refine biLipschitzEquivOn_integratedDist (L := 4) (by norm_num) fun z hz v => ?_
    obtain ⟨hlo, hmid_c, hhi⟩ := lem_2_2_2 Ω hb hc z hz v
    have hnn : 0 ≤ dirSupportGauge Ω z v := div_nonneg (norm_nonneg v) (dirRadius_nonneg Ω z v)
    exact ⟨by linarith, by linarith⟩
  exact Cited.gromov_of_biLipschitz Ω (dirGaugeDist Ω) (kobayashiDist Ω)
    hgrom_dir.isGeodesicFor (lem_2_4_2 Ω hb hc).2 hbi hgrom_dir

/-- `[prop:geometric-half]` **Proposition 5.10** (Gromov hyperbolicity and finite type). Let
`Ω ⋐ ℂⁿ`, `n ≥ 2`, be a bounded `ℂ`-convex domain with `C^∞` boundary (`HasSmoothBoundary Ω`). Then
`(Ω, k_Ω)` is Gromov hyperbolic (`IsGromovHyperbolicFor (kobayashiDist Ω) Ω`) if and only if `∂Ω` is
of finite type (`IsFiniteType Ω`). -/
theorem prop_5_10 {n : ℕ} (hn : 2 ≤ n) (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) (hs : HasSmoothBoundary Ω) :
    IsGromovHyperbolicFor (kobayashiDist Ω) Ω ↔ IsFiniteType Ω := by
  exact ⟨prop_5_10_mp hn Ω hb hc hs, prop_5_10_mpr hn Ω hb hc hs⟩

end CConvexGromov.Paper
