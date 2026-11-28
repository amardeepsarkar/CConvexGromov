import CConvexGromov.Foundations.CConvex
import CConvexGromov.Paper.S18.Lem_18_13
import CConvexGromov.Paper.S18.Lem_18_14_1
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace CConvexGromov.Paper

open CConvexGromov

/-- `[thm:projection]` Complex affine projections of a `ℂ`-convex domain `Ω ⊂ ℂⁿ`:
(1) for every nonzero `ℓ : ℂⁿ →L[ℂ] ℂ` and `c ∈ ℂ`, `(ℓ · + c) '' Ω` is an open, connected,
simply connected subset of `ℂ`; (2) for every surjective `Π : ℂⁿ →L[ℂ] ℂᵏ` and `b ∈ ℂᵏ`,
`(Π · + b) '' Ω` is `ℂ`-convex in `ℂᵏ`. -/
theorem thm_18_14 {n : ℕ} {Ω : Set (Cn n)} (hc : IsCConvex Ω) :
    (∀ {ℓ : Cn n →L[ℂ] ℂ}, ℓ ≠ 0 → ∀ c : ℂ,
      IsOpen ((fun z : Cn n => ℓ z + c) '' Ω) ∧
      IsConnected ((fun z : Cn n => ℓ z + c) '' Ω) ∧
      SimplyConnectedSpace ((fun z : Cn n => ℓ z + c) '' Ω)) ∧
    (∀ {k : ℕ} {P : Cn n →L[ℂ] Cn k}, Function.Surjective P → ∀ b : Cn k,
      IsCConvex ((fun z : Cn n => P z + b) '' Ω)) := by
  refine ⟨fun hℓ c => lem_18_14_1 hc hℓ c, ?_⟩
  intro k P hP b
  set D : Set (Cn k) := (fun z : Cn n => P z + b) '' Ω
  -- Part 2a: IsOpen D via a continuous linear right inverse of P
  have hD_open : IsOpen D := by
    obtain ⟨R_lin, hR_lin⟩ :=
      (P : Cn n →ₗ[ℂ] Cn k).exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hP)
    let R : Cn k →L[ℂ] Cn n := LinearMap.toContinuousLinearMap R_lin
    have hPR : ∀ y : Cn k, P (R y) = y := fun y => LinearMap.congr_fun hR_lin y
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨z, hz, rfl⟩
    let g : Cn k → Cn n := fun y' => z + R (y' - (P z + b))
    have hg_cont : Continuous g :=
      continuous_const.add (R.continuous.comp (continuous_id.sub continuous_const))
    have hU_open : IsOpen (g ⁻¹' Ω) := hc.1.1.preimage hg_cont
    have hyU : P z + b ∈ g ⁻¹' Ω := by
      show z + R ((P z + b) - (P z + b)) ∈ Ω
      simpa using hz
    refine Filter.mem_of_superset (hU_open.mem_nhds hyU) (fun y' hy' => ?_)
    refine ⟨g y', hy', ?_⟩
    calc P (z + R (y' - (P z + b))) + b
        = P z + P (R (y' - (P z + b))) + b := by rw [map_add]
      _ = P z + (y' - (P z + b)) + b := by rw [hPR]
      _ = y' := by abel
  -- Part 2b: IsConnected D
  have hD_conn : IsConnected D :=
    hc.1.2.image _ (P.continuous.add continuous_const).continuousOn
  -- Part 2c: Every complex affine line slice of D is empty or connected & simply connected
  refine ⟨⟨hD_open, hD_conn⟩, fun a v hv => ?_⟩
  by_cases h_emp : lineSlice D a v = ∅
  · exact Or.inl h_emp
  · obtain ⟨ζ₀, hζ₀⟩ := Set.nonempty_iff_ne_empty.mpr h_emp
    obtain ⟨z₀, hz₀, hz₀_eq : P z₀ + b = a + ζ₀ • v⟩ := hζ₀
    -- Coordinate where v ≠ 0 and left-inverse linear functional lam_lin on ℂ v
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin k, v i₀ ≠ 0 := by
      by_contra! hall
      exact hv (by ext i; simp [hall i])
    let lam_lin : Cn k →ₗ[ℂ] ℂ :=
      { toFun := fun y => (v i₀)⁻¹ * y i₀
        map_add' := fun x y => by simp [mul_add]
        map_smul' := fun r x => by simp; ring }
    have hlam_v : lam_lin v = 1 := inv_mul_cancel₀ hi₀
    have hlam_smul : ∀ ξ : ℂ, lam_lin (ξ • v) = ξ := fun ξ => by
      rw [map_smul, hlam_v, smul_eq_mul, mul_one]
    -- Subspace W = P⁻¹(ℂ v) and injective continuous linear parametrization ι : Cn m →L[ℂ] Cn n
    let W : Submodule ℂ (Cn n) :=
      (Submodule.span ℂ ({v} : Set (Cn k))).comap (P : Cn n →ₗ[ℂ] Cn k)
    let m : ℕ := Module.finrank ℂ W
    let e_W : Cn m ≃ₗ[ℂ] W :=
      LinearEquiv.ofFinrankEq (Cn m) W (finrank_euclideanSpace_fin (𝕜 := ℂ) (n := m))
    let ι : Cn m →L[ℂ] Cn n :=
      LinearMap.toContinuousLinearMap (W.subtype.comp e_W.toLinearMap)
    have hι_inj : Function.Injective ι := Subtype.val_injective.comp e_W.injective
    let ℓ_W : Cn m →L[ℂ] ℂ := (LinearMap.toContinuousLinearMap lam_lin).comp (P.comp ι)
    have hPι : ∀ y : Cn m, P (ι y) = (ℓ_W y) • v := by
      intro y
      have hmem : (e_W y).1 ∈ W := (e_W y).2
      rw [Submodule.mem_comap, Submodule.mem_span_singleton] at hmem
      obtain ⟨ξ, hξ⟩ := hmem
      have hP_eq : P (e_W y).1 = ξ • v := hξ.symm
      have hξ_eq : ℓ_W y = ξ := by
        change lam_lin (P (e_W y).1) = ξ
        rw [hP_eq, hlam_smul]
      change P (e_W y).1 = (ℓ_W y) • v
      rw [hξ_eq, hP_eq]
    have hℓ_W_ne : ℓ_W ≠ 0 := by
      obtain ⟨u, hu⟩ := hP v
      have huW : u ∈ W := by
        rw [Submodule.mem_comap, Submodule.mem_span_singleton]
        exact ⟨1, by simpa using hu.symm⟩
      let y₀ : Cn m := e_W.symm ⟨u, huW⟩
      have hιy₀ : ι y₀ = u := congrArg Subtype.val (e_W.apply_symm_apply ⟨u, huW⟩)
      intro hzero
      have h0 : ℓ_W y₀ = 0 := by simp [hzero]
      have h1 : ℓ_W y₀ = 1 := by
        change lam_lin (P (ι y₀)) = 1
        rw [hιy₀, hu]
        exact hlam_v
      exact one_ne_zero (h1.symm.trans h0)
    -- Preimage Ω' in Cn m is C-convex by lem_18_13, and its ℓ_W-projection equals lineSlice D a v
    let Ω' : Set (Cn m) := (fun y : Cn m => z₀ + ι y) ⁻¹' Ω
    have h0_mem : (0 : Cn m) ∈ Ω' := by
      show z₀ + ι 0 ∈ Ω
      simpa using hz₀
    have hc' : IsCConvex Ω' := (lem_18_13 hc).1 z₀ hι_inj ⟨0, h0_mem⟩
    have hslice_eq : lineSlice D a v = (fun y : Cn m => ℓ_W y + ζ₀) '' Ω' := by
      ext ζ
      constructor
      · intro hζ
        obtain ⟨z, hz, hz_eq : P z + b = a + ζ • v⟩ := hζ
        have hP_sub : P (z - z₀) = (ζ - ζ₀) • v := by
          calc P (z - z₀)
              = (P z + b) - (P z₀ + b) := by rw [map_sub]; abel
            _ = (a + ζ • v) - (a + ζ₀ • v) := by rw [hz_eq, hz₀_eq]
            _ = (ζ - ζ₀) • v := by rw [sub_smul]; abel
        have hwW : z - z₀ ∈ W := by
          rw [Submodule.mem_comap, Submodule.mem_span_singleton]
          exact ⟨ζ - ζ₀, hP_sub.symm⟩
        let y : Cn m := e_W.symm ⟨z - z₀, hwW⟩
        have hιy : ι y = z - z₀ := congrArg Subtype.val (e_W.apply_symm_apply ⟨z - z₀, hwW⟩)
        refine ⟨y, ?_, ?_⟩
        · show z₀ + ι y ∈ Ω
          rw [hιy, add_sub_cancel]
          exact hz
        · show ℓ_W y + ζ₀ = ζ
          have hℓy : ℓ_W y = ζ - ζ₀ := by
            change lam_lin (P (ι y)) = ζ - ζ₀
            rw [hιy, hP_sub, hlam_smul]
          rw [hℓy, sub_add_cancel]
      · rintro ⟨y, hy, rfl⟩
        show a + (ℓ_W y + ζ₀) • v ∈ D
        refine ⟨z₀ + ι y, hy, ?_⟩
        calc P (z₀ + ι y) + b
            = (P z₀ + b) + P (ι y) := by rw [map_add]; abel
          _ = (a + ζ₀ • v) + (ℓ_W y) • v := by rw [hz₀_eq, hPι y]
          _ = a + (ℓ_W y + ζ₀) • v := by rw [add_smul]; abel
    have hproj := lem_18_14_1 hc' hℓ_W_ne ζ₀
    rw [hslice_eq]
    exact Or.inr ⟨hproj.2.1, hproj.2.2⟩

end CConvexGromov.Paper
