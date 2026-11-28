import CConvexGromov.Standard.KohnNirenberg.K2DefsAPI
import CConvexGromov.Paper.S18.Lem_18_27_15
import CConvexGromov.Paper.S18.Lem_18_27_27
import CConvexGromov.Paper.S18.Lem_18_27_30
import CConvexGromov.Paper.S18.Lem_18_27_32

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Duality of `T̃` and its classical relatives, node 18.27.46)
-/

namespace CConvexGromov.Paper

open CConvexGromov CConvexGromov.Standard.KohnNirenberg MeasureTheory
open scoped ENNReal InnerProductSpace SchwartzMap

section K46

variable {n : ℕ}

/-- `M_a` commutes with finite sums (`a` bounded continuous). -/
theorem k46_mulFn_sum {a : Cn n → ℂ} (ha : Continuous a ∧ ∃ C : ℝ, ∀ x, ‖a x‖ ≤ C)
    {ι : Type*} (s : Finset ι) (w : ι → L2Fn n) :
    mulFn a (∑ i ∈ s, w i) = ∑ i ∈ s, mulFn a (w i) := by
  obtain ⟨hc, C, hC⟩ := ha
  rw [k17_mulFn_eq_mulLinf hc hC, map_sum]
  exact Finset.sum_congr rfl fun i _ => (k17_mulFn_eq_mulLinf hc hC _).symm

/-- Moving `a •` across the bilinear pairing `L² × 𝓢`. -/
theorem k46_int_smul {e : Cn n} {a : Cn n → ℂ} (ha : IsTanCoeff e a) (w : L2Fn n)
    (φ : 𝓢(Cn n, ℂ)) :
    (∫ x, (w : Cn n → ℂ) x * SchwartzMap.smulLeftCLM ℂ a φ x) =
      ∫ x, (mulFn a w : Cn n → ℂ) x * φ x := by
  rw [k2d_integral_mulFn_mul ⟨ha.continuous, ha.bounded⟩]
  congr 1
  funext x
  rw [SchwartzMap.smulLeftCLM_apply_apply ha.hasTemperateGrowth, smul_eq_mul]

/-- Moving `Λ_S` across the bilinear pairing `L² × 𝓢` (15, 27). -/
theorem k46_int_lam {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)) :
    (∫ x, (w : Cn n → ℂ) x * tanBesselSchwartz e s δ φ x) =
      ∫ x, (tanBessel e s δ w : Cn n → ℂ) x * φ x := by
  have h1 : (∫ x, (w : Cn n → ℂ) x * tanBesselSchwartz e s δ φ x) =
      ∫ x, (w : Cn n → ℂ) x * ((tanBesselSchwartz e s δ φ).toLp 2 volume : Cn n → ℂ) x := by
    refine integral_congr_ae ?_
    filter_upwards [(tanBesselSchwartz e s δ φ).coeFn_toLp 2 volume] with x hx
    rw [hx]
  have h2 : (∫ x, (tanBessel e s δ w : Cn n → ℂ) x * φ x) =
      ∫ x, (tanBessel e s δ w : Cn n → ℂ) x * (φ.toLp 2 volume : Cn n → ℂ) x := by
    refine integral_congr_ae ?_
    filter_upwards [φ.coeFn_toLp 2 volume] with x hx
    rw [hx]
  rw [h1, h2, ← ((lem_18_27_15 he hs0 hs1).1 δ hδ).2.2.2.2.2.1 φ]
  exact ((lem_18_27_27 he hs0 hs1 hδ).2 w _).symm

theorem k46_int_add_schwartz (w : L2Fn n) (φ φ' : 𝓢(Cn n, ℂ)) :
    (∫ x, (w : Cn n → ℂ) x * (φ + φ') x) =
      (∫ x, (w : Cn n → ℂ) x * φ x) + ∫ x, (w : Cn n → ℂ) x * φ' x := by
  rw [← integral_add (k2b_integrable_l2Fn_mul_schwartz w φ)
    (k2b_integrable_l2Fn_mul_schwartz w φ')]
  congr 1
  funext x
  rw [add_apply, mul_add]

theorem k46_int_sum_schwartz (w : L2Fn n) {ι : Type*} (s : Finset ι) (φ : ι → 𝓢(Cn n, ℂ)) :
    (∫ x, (w : Cn n → ℂ) x * (∑ i ∈ s, φ i) x) = ∑ i ∈ s, ∫ x, (w : Cn n → ℂ) x * φ i x := by
  rw [← integral_finsetSum s (fun i _ => k2b_integrable_l2Fn_mul_schwartz w (φ i))]
  congr 1
  funext x
  rw [sum_apply, Finset.mul_sum]

theorem k46_int_add_l2 (u v : L2Fn n) (φ : 𝓢(Cn n, ℂ)) :
    (∫ x, ((u + v : L2Fn n) : Cn n → ℂ) x * φ x) =
      (∫ x, (u : Cn n → ℂ) x * φ x) + ∫ x, (v : Cn n → ℂ) x * φ x := by
  rw [← integral_add (k2b_integrable_l2Fn_mul_schwartz u φ)
    (k2b_integrable_l2Fn_mul_schwartz v φ)]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_add u v] with x hx
  rw [hx, Pi.add_apply, add_mul]

/-- `Σ_a Σ_b Σ_c X a b c = Σ_c Σ_b Σ_a X a b c`. -/
theorem k46_sum_rev {M : Type*} [AddCommMonoid M] (X : Fin n → Fin n → Fin n → M) :
    ∑ a, ∑ b, ∑ c, X a b c = ∑ c, ∑ b, ∑ a, X a b c :=
  Finset.sum_comm.trans ((Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans Finset.sum_comm)

/-- Generic form of (a), (b): `Σ_k (∫ F_k (A'Λ_S A' Ψ + p Λ_S(q·Ψ))_k)
= Σ_l (∫ (AΛ(A F) + qΛ(p·F))_l ψ_l)` when `A'_{kj} = A_{jk}`. -/
theorem k46_pair_gen {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (A A' : Fin n → Fin n → Cn n → ℂ) (p q : Fin n → Cn n → ℂ)
    (hA : ∀ j k, IsTanCoeff e (A j k)) (hA' : ∀ k j, A' k j = A j k)
    (hp : ∀ k, IsTanCoeff e (p k)) (hq : ∀ k, IsTanCoeff e (q k))
    (F : Fin n → L2Fn n) (Ψ : Fin n → 𝓢(Cn n, ℂ)) :
    ∑ k, (∫ x, (F k : Cn n → ℂ) x *
        (∑ j, SchwartzMap.smulLeftCLM ℂ (A' k j) (tanBesselSchwartz e s δ
          (∑ l, SchwartzMap.smulLeftCLM ℂ (A' j l) (Ψ l))) +
        SchwartzMap.smulLeftCLM ℂ (p k) (tanBesselSchwartz e s δ
          (∑ l, SchwartzMap.smulLeftCLM ℂ (q l) (Ψ l)))) x) =
    ∑ l, (∫ x, ((∑ j, mulFn (A l j) (tanBessel e s δ (∑ k, mulFn (A j k) (F k))) +
        mulFn (q l) (tanBessel e s δ (∑ k, mulFn (p k) (F k))) : L2Fn n) : Cn n → ℂ) x *
        Ψ l x) := by
  obtain rfl : A' = fun k j => A j k := funext fun k => funext fun j => hA' k j
  have hsA : ∀ j k (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)),
      (∫ x, (w : Cn n → ℂ) x * SchwartzMap.smulLeftCLM ℂ (A j k) φ x) =
        ∫ x, (mulFn (A j k) w : Cn n → ℂ) x * φ x := fun j k => k46_int_smul (hA j k)
  have hsp : ∀ k (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)),
      (∫ x, (w : Cn n → ℂ) x * SchwartzMap.smulLeftCLM ℂ (p k) φ x) =
        ∫ x, (mulFn (p k) w : Cn n → ℂ) x * φ x := fun k => k46_int_smul (hp k)
  have hsq : ∀ k (w : L2Fn n) (φ : 𝓢(Cn n, ℂ)),
      (∫ x, (w : Cn n → ℂ) x * SchwartzMap.smulLeftCLM ℂ (q k) φ x) =
        ∫ x, (mulFn (q k) w : Cn n → ℂ) x * φ x := fun k => k46_int_smul (hq k)
  have hmA : ∀ j k (w : Fin n → L2Fn n), mulFn (A j k) (∑ i, w i) = ∑ i, mulFn (A j k) (w i) :=
    fun j k w => k46_mulFn_sum ⟨(hA j k).continuous, (hA j k).bounded⟩ _ w
  have hmq : ∀ k (w : Fin n → L2Fn n), mulFn (q k) (∑ i, w i) = ∑ i, mulFn (q k) (w i) :=
    fun k w => k46_mulFn_sum ⟨(hq k).continuous, (hq k).bounded⟩ _ w
  simp only [k46_int_add_schwartz, k46_int_sum_schwartz, hsA, hsp, hsq,
    k46_int_lam he hs0.le hs1 hδ, k46_int_add_l2, k2d_integral_finsetSum_mul, map_sum,
    hmA, hmq]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · exact k46_sum_rev _
  · exact Finset.sum_comm

/-- Generic form of (c). -/
theorem k46_inner_gen {e : Cn n} (he : ‖e‖ = 1) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) (A : Fin n → Fin n → Cn n → ℂ) (p q p' q' : Fin n → Cn n → ℂ)
    (hA : ∀ j k, Continuous (A j k) ∧ ∃ C : ℝ, ∀ x, ‖A j k x‖ ≤ C)
    (hp : ∀ k, Continuous (p k) ∧ ∃ C : ℝ, ∀ x, ‖p k x‖ ≤ C)
    (hq : ∀ k, Continuous (q k) ∧ ∃ C : ℝ, ∀ x, ‖q k x‖ ≤ C)
    (hH : ∀ j k, (fun y => star (A j k y)) = A k j)
    (hp' : ∀ k, (fun y => star (p k y)) = p' k) (hq' : ∀ k, (fun y => star (q k y)) = q' k)
    (hM : ∀ a : Cn n → ℂ, Continuous a → (∃ A, ∀ y, ‖a y‖ ≤ A) → ∀ w g : L2Fn n,
      ⟪mulFn a w, g⟫_ℂ = ⟪w, mulFn (fun x => star (a x)) g⟫_ℂ)
    (F z : Fin n → L2Fn n) :
    ∑ l, ⟪∑ j, mulFn (A l j) (tanBessel e s δ (∑ k, mulFn (A j k) (F k))) +
        mulFn (q l) (tanBessel e s δ (∑ k, mulFn (p k) (F k))), z l⟫_ℂ =
    ∑ k, ⟪F k, ∑ j, mulFn (A k j) (tanBessel e s δ (∑ l, mulFn (A j l) (z l))) +
        mulFn (p' k) (tanBessel e s δ (∑ l, mulFn (q' l) (z l)))⟫_ℂ := by
  have hp'bc : ∀ k, Continuous (p' k) ∧ ∃ C : ℝ, ∀ x, ‖p' k x‖ ≤ C := by
    intro k
    rw [← hp' k]
    obtain ⟨hc, C, hC⟩ := hp k
    exact ⟨hc.star, C, fun x => by rw [norm_star]; exact hC x⟩
  have hMA : ∀ j k (w g : L2Fn n), ⟪mulFn (A j k) w, g⟫_ℂ = ⟪w, mulFn (A k j) g⟫_ℂ := by
    intro j k w g; rw [hM _ (hA j k).1 (hA j k).2, hH]
  have hMp : ∀ k (w g : L2Fn n), ⟪mulFn (p k) w, g⟫_ℂ = ⟪w, mulFn (p' k) g⟫_ℂ := by
    intro k w g; rw [hM _ (hp k).1 (hp k).2, hp']
  have hMq : ∀ k (w g : L2Fn n), ⟪mulFn (q k) w, g⟫_ℂ = ⟪w, mulFn (q' k) g⟫_ℂ := by
    intro k w g; rw [hM _ (hq k).1 (hq k).2, hq']
  have hΛ : ∀ v w : L2Fn n, ⟪tanBessel e s δ v, w⟫_ℂ = ⟪v, tanBessel e s δ w⟫_ℂ :=
    ((lem_18_27_15 he hs0.le hs1).1 δ hδ).2.2.1
  have hmA : ∀ j k (w : Fin n → L2Fn n), mulFn (A j k) (∑ i, w i) = ∑ i, mulFn (A j k) (w i) :=
    fun j k w => k46_mulFn_sum (hA j k) _ w
  have hmp' : ∀ k (w : Fin n → L2Fn n), mulFn (p' k) (∑ i, w i) = ∑ i, mulFn (p' k) (w i) :=
    fun k w => k46_mulFn_sum (hp'bc k) _ w
  simp only [inner_add_left, inner_add_right, sum_inner, inner_sum, hMA, hMp, hMq, hΛ, map_sum,
    hmA, hmp']
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · exact k46_sum_rev _
  · exact Finset.sum_comm

end K46

/-- `[lem:K2-T-dual]` For `δ > 0`: (a) `pair1 F (T̃^c_cl Ψ) = pair1 (T̃^* F) Ψ`;
(b) `pair1 z (T̃^t_cl α) = pair1 (T̃ z) α`; (c) `⟨T̃^* F, z⟩ = ⟨F, T̃ z⟩`. -/
theorem lem_18_27_46 {n : ℕ} (S : ShearData n) {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1)
    {δ : ℝ} (hδ : 0 < δ) :
    -- (a)
    (∀ (F : L2Form n 1) (Ψ : Fin n → 𝓢(Cn n, ℂ)),
      pair1 F (fun k => ⇑(k2TcCl S s δ Ψ k)) =
        pair1 (k2TtildeStar S s δ F) (fun k => ⇑(Ψ k))) ∧
    -- (b)
    (∀ (z : L2Form n 1) (α : Fin n → 𝓢(Cn n, ℂ)),
      pair1 z (fun k => ⇑(k2TtCl S s δ α k)) =
        pair1 (k2Ttilde S s δ z) (fun k => ⇑(α k))) ∧
    -- (c)
    (∀ F z : L2Form n 1, ⟪k2TtildeStar S s δ F, z⟫_ℂ = ⟪F, k2Ttilde S s δ z⟫_ℂ) := by
  have h32 := lem_18_27_32 S
  have hIN : ∀ j k, IsTanCoeff S.e (S.IsubN j k) := fun j k =>
    (k2d_isTanCoeffInv_IsubN S j k).isTanCoeff
  have hc : ∀ k, IsTanCoeff S.e (S.coeffC k) := fun k => (S.isTanCoeffInv_coeffC k).isTanCoeff
  have hb : ∀ k, IsTanCoeff S.e (S.bcoef k) := fun k => (S.isTanCoeffInv_bcoef k).isTanCoeff
  have hβ : ∀ k, IsTanCoeff S.e (S.beta k) := fun k => (S.isTanCoeffInv_beta k).isTanCoeff
  have hcs : ∀ k, IsTanCoeff S.e (fun x => star (S.coeffC k x)) := fun k =>
    (S.isTanCoeffInv_star_coeffC k).isTanCoeff
  have hbar : ∀ k j, S.IsubNbar k j = S.IsubN j k := fun k j => funext fun y => h32.2.1.2.2.2.2.2.2.2.1 k j y
  refine ⟨?_, ?_, ?_⟩
  · -- (a)
    intro F Ψ
    simp only [pair1, k2d_TcCl_apply, k2d_TtildeStar_apply]
    exact k46_pair_gen S.norm_e hs0 hs1 hδ S.IsubN S.IsubNbar S.bcoef S.coeffC hIN hbar hb hc
      (fun k => F.ofLp (singleIdx k)) Ψ
  · -- (b)
    intro z α
    simp only [pair1, k2d_TtCl_apply, k2d_Ttilde_apply]
    exact k46_pair_gen S.norm_e hs0 hs1 hδ S.IsubN S.IsubNbar (fun k x => star (S.coeffC k x))
      S.beta hIN hbar hcs hβ (fun k => z.ofLp (singleIdx k)) α
  · -- (c)
    intro F z
    rw [k2_inner_one, k2_inner_one]
    simp only [k2d_TtildeStar_apply, k2d_Ttilde_apply]
    exact k46_inner_gen S.norm_e hs0 hs1 hδ S.IsubN S.bcoef S.coeffC S.beta
      (fun l x => star (S.coeffC l x))
      (fun j k => ⟨(hIN j k).continuous, (hIN j k).bounded⟩)
      (fun k => ⟨(hb k).continuous, (hb k).bounded⟩)
      (fun k => ⟨(hc k).continuous, (hc k).bounded⟩)
      (fun j k => funext fun y => h32.2.1.2.2.2.2.2.2.1 j k y)
      (fun k => funext fun y => h32.1.2.2.2.2.2 k y)
      (fun k => rfl) (fun a ha hA w g => (((lem_18_27_30 S).2.1.1 a ha hA w g)).2.1)
      (fun k => F.ofLp (singleIdx k)) (fun k => z.ofLp (singleIdx k))

end CConvexGromov.Paper
