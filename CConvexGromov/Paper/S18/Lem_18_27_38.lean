import CConvexGromov.Standard.KohnNirenberg.K2Cutoffs

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Node 18.27.38 (K2.3(v), `lem:K2-triple`): a KN triple in the sheared picture

Lemma 18.27.38. `ǔ = S.pushForm u`, `f̌ = S.pushForm f`,
`ǧ = S.push (g.ofLp default)` (`coef0 g = g.ofLp default`), `form0 = k2Form0`, `Ω = k2Omega S D`.
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory

/-- Node 18.27.38: push a KN triple through the shear: inverse/isometry identities, supports in
`Ω`, and the four `∂̄`/`∂̄*` relations written with `pullForm`. -/
theorem lem_18_27_38 {n : ℕ} (S : ShearData n) (D : Set (Cn n)) {f u : L2Form n 1}
    {g : L2Form n 0} (hT : KNTriple D f u g) :
    -- (a)
    (S.pullForm (S.pushForm u) = u ∧ S.pullForm (S.pushForm f) = f ∧
      S.pullForm (k2Form0 (S.push (g.ofLp default))) = g ∧
      ‖S.pushForm u‖ = ‖u‖ ∧ ‖S.pushForm f‖ = ‖f‖ ∧ ‖S.push (g.ofLp default)‖ = ‖g‖) ∧
    -- (b)
    (SupportedIn (k2Omega S D) (S.pushForm u) ∧ SupportedIn (k2Omega S D) (S.pushForm f) ∧
      ((S.push (g.ofLp default) : L2Fn n) : Cn n → ℂ) =ᵐ[volume.restrict (k2Omega S D)ᶜ] 0) ∧
    -- (c)
    IsDbar D (S.pullForm (S.pushForm u)) (S.pullForm (0 : L2Form n 2)) ∧
    -- (d)
    IsDbar D (S.pullForm (k2Form0 (S.push (g.ofLp default)))) (S.pullForm (S.pushForm f)) ∧
    -- (e)
    IsDbarStar D (S.pullForm (S.pushForm u)) (S.pullForm (k2Form0 (S.push (g.ofLp default)))) ∧
    -- (f)
    InV D (S.pullForm (S.pushForm u)) := by
  have hu : S.pullForm (S.pushForm u) = u := k2d_pullForm_pushForm S u
  have hf : S.pullForm (S.pushForm f) = f := k2d_pullForm_pushForm S f
  have hg : S.pullForm (k2Form0 (S.push (g.ofLp default))) = g := by
    rw [k2d_pullForm_k2Form0, S.k11_pull_push, k2Form0_ofLp_default]
  have h0 : S.pullForm (0 : L2Form n 2) = 0 := by
    apply WithLp.ofLp_injective 2
    funext I
    simp [ShearData.pullForm]
  refine ⟨⟨hu, hf, hg, k2d_norm_pushForm S u, k2d_norm_pushForm S f, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · rw [S.k2sh_norm_push, ← k2_norm_zero]
  · exact (k2d_supportedIn_pushForm_iff S).2 hT.inV.1
  · exact (k2d_supportedIn_pushForm_iff S).2 hT.closed.1
  · exact (S.k2sh_push_ae_zero_iff).2 (hT.dbarStar_u.1 default)
  · rw [hu, h0]; exact hT.dbar_u
  · rw [hg, hf]; exact hT.dbar_g
  · rw [hu, hg]; exact hT.dbarStar_u
  · rw [hu]; exact hT.inV

end CConvexGromov.Paper
