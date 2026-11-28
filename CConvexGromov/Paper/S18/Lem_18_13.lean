import CConvexGromov.Foundations.CConvex
import CConvexGromov.Paper.S18.Lem_18_13_1
import CConvexGromov.Paper.S18.Lem_18_13_2
import CConvexGromov.Paper.S18.Lem_18_13_3
import CConvexGromov.Paper.S18.Lem_18_13_4

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.ApsSupports

private lemma isPathConnected_of_isCConvex {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω) :
    IsPathConnected Ω := by
  obtain ⟨x, hx⟩ := hc.1.2.nonempty
  refine ⟨x, hx, fun y hy => ?_⟩
  by_cases hxy : x = y
  · subst hxy
    exact JoinedIn.refl hx
  · have hv : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
    set S : Set ℂ := lineSlice Ω x (y - x)
    have h0S : (0 : ℂ) ∈ S := by
      change x + (0 : ℂ) • (y - x) ∈ Ω
      rw [zero_smul, add_zero]
      exact hx
    have h1S : (1 : ℂ) ∈ S := by
      change x + (1 : ℂ) • (y - x) ∈ Ω
      rw [one_smul, add_sub_cancel]
      exact hy
    have hS_ne : S ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨0, h0S⟩
    have hS_sc : IsSimplyConnected S := ((hc.2 x (y - x) hv).resolve_left hS_ne).2
    obtain ⟨γ, hγ⟩ := hS_sc.isPathConnected.joinedIn 0 h0S 1 h1S
    let f : ℂ → Cn n := fun ζ => x + ζ • (y - x)
    have hf_cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
    refine ⟨(γ.map hf_cont).cast (by simp [f]) (by simp [f]), fun t => ?_⟩
    change x + (γ t) • (y - x) ∈ Ω
    exact hγ t

private lemma exists_snd_mem_segChainPairs {α : Type*} (a : α) (l : List α) (b : α) :
    ∃ q : α, (a, q) ∈ segChainPairs a l b := by
  cases l with
  | nil => exact ⟨b, List.mem_cons_self⟩
  | cons w ws => exact ⟨w, List.mem_cons_self⟩

private lemma segChainQuot_factor {n : ℕ} {Ω : Set (Cn n)} {z₀ : Cn n} {hz₀ : z₀ ∈ Ω}
    (r : ∀ p : Ω, p.1 ≠ z₀ → Path.Homotopic.Quotient (⟨z₀, hz₀⟩ : Ω) p)
    (hfactor : ∀ (p q : Ω) (hseg : segMem Ω p.1 q.1)
      (_havoid : ∀ t : unitInterval, (1 - (t : ℝ)) • p.1 + (t : ℝ) • q.1 ≠ z₀)
      (hp : p.1 ≠ z₀) (hq : q.1 ≠ z₀),
      Path.Homotopic.Quotient.mk (segPath p q hseg) = (r p hp).symm.trans (r q hq)) :
    ∀ (vs : List Ω) (a b : Ω) (hchain : ValidSegChain Ω a vs b)
      (_havoid : ∀ pq ∈ segChainPairs a.1 (vs.map Subtype.val) b.1,
        ∀ t : ℝ, z₀ ≠ (1 - t) • pq.1 + t • pq.2)
      (ha : a.1 ≠ z₀) (hb : b.1 ≠ z₀),
      segChainQuot a vs b hchain = (r a ha).symm.trans (r b hb)
  | [], a, b, hchain, havoid, ha, hb =>
      hfactor a b hchain
        (fun t => (havoid (a.1, b.1) List.mem_cons_self (t : ℝ)).symm) ha hb
  | v :: vs, a, b, hchain, havoid, ha, hb => by
      have hv1 := havoid (a.1, v.1) List.mem_cons_self 1
      rw [sub_self, zero_smul, one_smul, zero_add] at hv1
      have hv : v.1 ≠ z₀ := hv1.symm
      have havoid_av : ∀ t : unitInterval, (1 - (t : ℝ)) • a.1 + (t : ℝ) • v.1 ≠ z₀ :=
        fun t => (havoid (a.1, v.1) List.mem_cons_self (t : ℝ)).symm
      have havoid_tail : ∀ pq ∈ segChainPairs v.1 (vs.map Subtype.val) b.1,
          ∀ t : ℝ, z₀ ≠ (1 - t) • pq.1 + t • pq.2 :=
        fun pq hpq t => havoid pq (List.mem_cons_of_mem _ hpq) t
      have h₁ := hfactor a v hchain.1 havoid_av ha hv
      have h₂ := segChainQuot_factor r hfactor vs v b hchain.2 havoid_tail hv hb
      rw [segChainQuot, h₁, h₂, Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (r v hv),
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]

/-- `[lem:R-cconvex-slice]` For any `ℂ`-convex domain `Ω ⊂ ℂⁿ`: (1) every nonempty pullback
of `Ω` along an injective complex affine map `y ↦ p₀ + ι y` is `ℂ`-convex; (2) `Ω` is simply
connected. -/
lemma lem_18_13 {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω) :
    (∀ {k : ℕ} (p₀ : Cn n) {ι : Cn k →L[ℂ] Cn n},
      Function.Injective ι → ((fun y : Cn k => p₀ + ι y) ⁻¹' Ω).Nonempty →
      IsCConvex ((fun y : Cn k => p₀ + ι y) ⁻¹' Ω)) ∧
    SimplyConnectedSpace Ω := by
  refine ⟨fun {_} p₀ {_} hι hne => lem_18_13_1 hc p₀ hι hne, ?_⟩
  rcases n with _ | _ | n'
  · have hpc : PathConnectedSpace Ω :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_of_isCConvex hc)
    refine simply_connected_iff_loops_nullhomotopic.mpr ⟨hpc, fun x γ => ?_⟩
    have hsub : ∀ a b : Ω, a = b := by
      intro a b
      apply Subtype.ext
      ext i
      exact Fin.elim0 i
    have hγ : γ = Path.refl x := by
      apply Path.ext
      funext t
      exact hsub (γ t) x
    exact Path.Homotopic.Quotient.exact (congrArg Path.Homotopic.Quotient.mk hγ)
  · let e₀ : Cn 1 := EuclideanSpace.single 0 1
    have he₀ : e₀ ≠ 0 := by
      intro h
      have h0 := congr_arg (fun z : Cn 1 => z 0) h
      simp [e₀] at h0
    let φ : ℂ ≃ₜ Cn 1 :=
      { toFun := fun ζ => ζ • e₀
        invFun := fun z => EuclideanSpace.proj (0 : Fin 1) z
        left_inv := fun ζ => by simp [e₀]
        right_inv := fun z => by
          ext i
          rw [Subsingleton.elim i 0]
          simp [e₀]
        continuous_toFun := continuous_id.smul continuous_const
        continuous_invFun := (EuclideanSpace.proj (0 : Fin 1)).continuous }
    have hpre : φ ⁻¹' Ω = lineSlice Ω 0 e₀ := by
      ext ζ
      change ζ • e₀ ∈ Ω ↔ 0 + ζ • e₀ ∈ Ω
      rw [zero_add (ζ • e₀)]
    obtain ⟨z₁, hz₁⟩ := hc.1.2.nonempty
    have hz₁_eq : (EuclideanSpace.proj (0 : Fin 1) z₁) • e₀ = z₁ := φ.right_inv z₁
    have hmem : EuclideanSpace.proj (0 : Fin 1) z₁ ∈ lineSlice Ω 0 e₀ := by
      change 0 + (EuclideanSpace.proj (0 : Fin 1) z₁) • e₀ ∈ Ω
      rw [zero_add ((EuclideanSpace.proj (0 : Fin 1) z₁) • e₀), hz₁_eq]
      exact hz₁
    have hS_ne : lineSlice Ω 0 e₀ ≠ ∅ :=
      Set.nonempty_iff_ne_empty.mp ⟨EuclideanSpace.proj (0 : Fin 1) z₁, hmem⟩
    have hS_sc : IsSimplyConnected (lineSlice Ω 0 e₀) := ((hc.2 0 e₀ he₀).resolve_left hS_ne).2
    show IsSimplyConnected Ω
    rwa [← φ.isSimplyConnected_preimage, hpre]
  · have hpc : PathConnectedSpace Ω :=
      isPathConnected_iff_pathConnectedSpace.mp (isPathConnected_of_isCConvex hc)
    refine simply_connected_iff_loops_nullhomotopic.mpr ⟨hpc, fun x γ => ?_⟩
    obtain ⟨vs, hchain, hγ_eq⟩ := lem_18_13_3 hc.1.1 x x γ
    obtain ⟨z₀, hz₀, havoid⟩ := lem_18_13_2 (by omega : 2 ≤ n' + 2) hc.1.1 hc.1.2.nonempty
      (segChainPairs x.1 (vs.map Subtype.val) x.1)
    obtain ⟨q, hq_mem⟩ := exists_snd_mem_segChainPairs x.1 (vs.map Subtype.val) x.1
    have hx0 := havoid (x.1, q) hq_mem 0
    rw [sub_zero, one_smul, zero_smul, add_zero] at hx0
    have hx : x.1 ≠ z₀ := hx0.symm
    obtain ⟨r, hfactor⟩ := lem_18_13_4 hc hz₀
    have hloop : Path.Homotopic.Quotient.mk γ = Path.Homotopic.Quotient.mk (Path.refl x) := by
      rw [hγ_eq, segChainQuot_factor r hfactor vs x x hchain havoid hx hx,
        Path.Homotopic.Quotient.symm_trans]
      rfl
    exact Path.Homotopic.Quotient.exact hloop

end CConvexGromov.Paper
