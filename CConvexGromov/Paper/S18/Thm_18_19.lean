import CConvexGromov.Foundations.CConvex
import CConvexGromov.Paper.S18.Lem_18_13
import CConvexGromov.Paper.S18.Thm_18_14
import CConvexGromov.Paper.S18.Lem_18_19_4

/-!
# Proof of `CConvexGromov.Cited.cconvex_hasComplexSupports`

Self-contained proof of `CConvexGromov.Cited.cconvex_hasComplexSupports`.
-/

namespace CConvexGromov.Paper

open CConvexGromov

/-- [cite:aps-supports] Andersson–Passare–Sigurdsson (2004, Thm. 2.3.9), Hörmander
(1994): a ℂ-convex domain is linearly convex, so every boundary point of a bounded
ℂ-convex domain lies on a complex affine hyperplane disjoint from the domain. Used in §2
("support condition") and Proposition 5.10. -/
theorem thm_18_19 {n : ℕ} (Ω : Set (Cn n)) (hb : Bornology.IsBounded Ω)
    (hc : IsCConvex Ω) : HasComplexSupports Ω := by
  let _ := hb
  intro p hp
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    obtain ⟨z₀, hz₀⟩ := hc.1.2.nonempty
    have hΩ : Ω = Set.univ := Set.eq_univ_of_forall fun z => by
      simpa [Subsingleton.elim z z₀] using hz₀
    simp [hΩ] at hp
  · have hp_not_mem : p ∉ Ω := fun hpΩ =>
      hp.2 (interior_maximal subset_rfl hc.1.1 hpΩ)
    obtain ⟨ℓ, hℓ_ne, hℓ_disj⟩ := lem_18_19_4 hn hc hp_not_mem
    exact ⟨ℓ, ℓ p, ⟨hℓ_ne, hℓ_disj, ⟨p, hp, rfl⟩⟩, rfl⟩

end CConvexGromov.Paper
