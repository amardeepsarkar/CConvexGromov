import CConvexGromov.Foundations.CConvex

namespace CConvexGromov.Paper

open CConvexGromov

/-- `[lem:R-cconvex-preimage]` Injective complex affine pullbacks of a `ℂ`-convex domain
whose preimage is nonempty remain `ℂ`-convex. -/
lemma lem_18_13_1 {n k : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω)
    (p₀ : Cn n) {ι : Cn k →L[ℂ] Cn n} (hι : Function.Injective ι)
    (hne : ((fun y : Cn k => p₀ + ι y) ⁻¹' Ω).Nonempty) :
    IsCConvex ((fun y : Cn k => p₀ + ι y) ⁻¹' Ω) := by
  set D : Set (Cn k) := (fun y : Cn k => p₀ + ι y) ⁻¹' Ω
  have hD_open : IsOpen D := hc.1.1.preimage (continuous_const.add ι.continuous)
  have hD_pc : IsPathConnected D := by
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, fun y hy => ?_⟩
    by_cases hxy : x = y
    · subst hxy
      exact JoinedIn.refl hx
    · have hv : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
      have hιv : ι (y - x) ≠ 0 := fun h => hv (hι (h.trans ι.map_zero.symm))
      set S : Set ℂ := lineSlice Ω (p₀ + ι x) (ι (y - x))
      have h0S : (0 : ℂ) ∈ S := by
        simpa [S, D, lineSlice] using hx
      have h1S : (1 : ℂ) ∈ S := by
        have : (p₀ + ι x) + (1 : ℂ) • ι (y - x) = p₀ + ι y := by
          rw [one_smul, add_assoc, ← map_add, add_sub_cancel]
        change (p₀ + ι x) + (1 : ℂ) • ι (y - x) ∈ Ω
        rw [this]
        exact hy
      have hS_ne : S ≠ ∅ := Set.nonempty_iff_ne_empty.mp ⟨0, h0S⟩
      have hS_sc : IsSimplyConnected S :=
        ((hc.2 (p₀ + ι x) (ι (y - x)) hιv).resolve_left hS_ne).2
      obtain ⟨γ, hγ⟩ := hS_sc.isPathConnected.joinedIn 0 h0S 1 h1S
      let f : ℂ → Cn k := fun ζ => x + ζ • (y - x)
      have hf_cont : Continuous f := continuous_const.add (continuous_id.smul continuous_const)
      refine ⟨(γ.map hf_cont).cast (by simp [f]) (by simp [f]), fun t => ?_⟩
      change p₀ + ι (f (γ t)) ∈ Ω
      have hmem : (p₀ + ι x) + (γ t) • ι (y - x) ∈ Ω := hγ t
      simpa [f, map_add, map_smul, add_assoc] using hmem
  refine ⟨⟨hD_open, hD_pc.isConnected⟩, fun a v hv => ?_⟩
  have hιv : ι v ≠ 0 := fun h => hv (hι (h.trans ι.map_zero.symm))
  have hslice : lineSlice D a v = lineSlice Ω (p₀ + ι a) (ι v) := by
    ext ζ
    simp [D, lineSlice, map_add, map_smul, add_assoc]
  rw [hslice]
  exact hc.2 (p₀ + ι a) (ι v) hιv

end CConvexGromov.Paper
