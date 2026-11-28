import CConvexGromov.Paper.S18.Lem_18_19_1
import Mathlib.Algebra.BigOperators.Fin

namespace CConvexGromov.Paper

open CConvexGromov.Standard.ApsSupports

private lemma fin_sum_sub_castSucc {m : ℕ} (f : Fin (m + 1) → ℂ) :
    ∑ k : Fin m, (f k.succ - f k.castSucc) = f (Fin.last m) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h : f 0 + ∑ k : Fin m, f k.succ = (∑ k : Fin m, f k.castSucc) + f (Fin.last m) := by
    rw [← Fin.sum_univ_succ, ← Fin.sum_univ_castSucc]
  calc (∑ k : Fin m, f k.succ) - (∑ k : Fin m, f k.castSucc)
      = (f 0 + ∑ k : Fin m, f k.succ) - f 0 - (∑ k : Fin m, f k.castSucc) := by ring
    _ = ((∑ k : Fin m, f k.castSucc) + f (Fin.last m)) - f 0 - (∑ k : Fin m, f k.castSucc) := by
        rw [h]
    _ = f (Fin.last m) - f 0 := by ring

private lemma sum_fin_nat_sub (N : ℕ) (g : ℕ → ℂ) :
    ∑ k : Fin N, (g (k.1 + 1) - g k.1) = g N - g 0 := by
  have h := fin_sum_sub_castSucc (fun k : Fin (N + 1) => g k.1)
  simpa using h

private lemma logVar_of_slitPlane {a b : CStar} (γ : Path a b)
    (hγ : ∀ t : unitInterval, (γ t).1 ∈ Complex.slitPlane) :
    logVar γ = Complex.log (γ 1).1 - Complex.log (γ 0).1 := by
  refine lem_18_19_1.1 γ (fun t => Complex.log (γ t).1) ?_ ?_
  · exact (Continuous.subtype_val γ.continuous_toFun).clog hγ
  · intro t
    exact Complex.exp_log (γ t).2

private lemma logVar_of_neg_slitPlane {a b : CStar} (γ : Path a b)
    (hγ : ∀ t : unitInterval, -(γ t).1 ∈ Complex.slitPlane) :
    logVar γ = Complex.log (-(γ 1).1) - Complex.log (-(γ 0).1) := by
  have h := lem_18_19_1.1 γ (fun t => Complex.log (-(γ t).1) + Real.pi * Complex.I)
    (((Continuous.subtype_val γ.continuous_toFun).neg.clog hγ).add continuous_const)
    (fun t => by
      rw [Complex.exp_add, Complex.exp_log (neg_ne_zero.mpr (γ t).2), Complex.exp_pi_mul_I]
      ring)
  rw [h]
  ring

private lemma gridVertex_re (R : ℝ) (N i j : ℕ) :
    (gridVertex R N i j).re = -R + 2 * R * (i : ℝ) / (N : ℝ) := by
  simp [gridVertex]

private lemma gridVertex_im (R : ℝ) (N i j : ℕ) :
    (gridVertex R N i j).im = -R + 2 * R * (j : ℝ) / (N : ℝ) := by
  simp [gridVertex]

private lemma gridVertex_im_zero (R : ℝ) (N i : ℕ) :
    (gridVertex R N i 0).im = -R := by
  rw [gridVertex_im]
  simp

private lemma gridVertex_im_last (R : ℝ) {N : ℕ} (hN : 1 ≤ N) (i : ℕ) :
    (gridVertex R N i N).im = R := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [gridVertex_im, mul_div_cancel_right₀ (2 * R) hN0]
  ring

private lemma gridVertex_re_zero (R : ℝ) (N j : ℕ) :
    (gridVertex R N 0 j).re = -R := by
  rw [gridVertex_re]
  simp

private lemma gridVertex_re_last (R : ℝ) {N : ℕ} (hN : 1 ≤ N) (j : ℕ) :
    (gridVertex R N N j).re = R := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [gridVertex_re, mul_div_cancel_right₀ (2 * R) hN0]
  ring

private lemma seg_zero (z₁ z₂ : ℂ) :
    (1 - ((0 : unitInterval) : ℝ)) • z₁ + ((0 : unitInterval) : ℝ) • z₂ = z₁ := by
  simp

private lemma seg_one (z₁ z₂ : ℂ) :
    (1 - ((1 : unitInterval) : ℝ)) • z₁ + ((1 : unitInterval) : ℝ) • z₂ = z₂ := by
  simp

private lemma seg_re (z₁ z₂ : ℂ) (t : unitInterval) :
    ((1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂).re = (1 - (t : ℝ)) * z₁.re + (t : ℝ) * z₂.re := by
  rw [Complex.add_re, Complex.smul_re, Complex.smul_re, smul_eq_mul, smul_eq_mul]

private lemma seg_im (z₁ z₂ : ℂ) (t : unitInterval) :
    ((1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂).im = (1 - (t : ℝ)) * z₁.im + (t : ℝ) * z₂.im := by
  rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul]

private lemma inv_seg_mem_slitPlane_of_im {z₁ z₂ : ℂ} {c : ℝ}
    (hz₁ : z₁.im = c) (hz₂ : z₂.im = c) (hc : c ≠ 0) (t : unitInterval) :
    ((1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂)⁻¹ ∈ Complex.slitPlane := by
  set w : ℂ := (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂
  have hw_im : w.im = c := by
    rw [seg_im, hz₁, hz₂]
    ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, Complex.zero_im] at hw_im
    exact hc hw_im.symm
  have hnorm_ne : Complex.normSq w ≠ 0 := (Complex.normSq_pos.mpr hw_ne).ne'
  rw [Complex.mem_slitPlane_iff]
  right
  rw [Complex.inv_im, hw_im]
  exact div_ne_zero (neg_ne_zero.mpr hc) hnorm_ne

private lemma inv_seg_mem_slitPlane_of_re_pos {R : ℝ} (hR : 0 < R) {z₁ z₂ : ℂ}
    (hz₁ : z₁.re = R) (hz₂ : z₂.re = R) (t : unitInterval) :
    ((1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂)⁻¹ ∈ Complex.slitPlane := by
  set w : ℂ := (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂
  have hw_re : w.re = R := by
    rw [seg_re, hz₁, hz₂]
    ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, Complex.zero_re] at hw_re
    linarith
  rw [Complex.mem_slitPlane_iff]
  left
  rw [Complex.inv_re, hw_re]
  exact div_pos hR (Complex.normSq_pos.mpr hw_ne)

private lemma neg_inv_seg_mem_slitPlane_of_re_neg {R : ℝ} (hR : 0 < R) {z₁ z₂ : ℂ}
    (hz₁ : z₁.re = -R) (hz₂ : z₂.re = -R) (t : unitInterval) :
    -(((1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂)⁻¹) ∈ Complex.slitPlane := by
  set w : ℂ := (1 - (t : ℝ)) • z₁ + (t : ℝ) • z₂
  have hw_re : w.re = -R := by
    rw [seg_re, hz₁, hz₂]
    ring
  have hw_ne : w ≠ 0 := by
    intro hw0
    rw [hw0, Complex.zero_re] at hw_re
    linarith
  have hpos : 0 < R / Complex.normSq w := div_pos hR (Complex.normSq_pos.mpr hw_ne)
  rw [Complex.mem_slitPlane_iff]
  left
  have heq : (-w⁻¹).re = R / Complex.normSq w := by
    rw [Complex.neg_re, Complex.inv_re, hw_re]
    ring
  linarith

private lemma arg_pos_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < Complex.arg z := by
  have hnonneg : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr hz.le
  have hne : Complex.arg z ≠ 0 := by
    intro h0
    rw [Complex.arg_eq_zero_iff] at h0
    linarith [h0.2]
  exact lt_of_le_of_ne hnonneg hne.symm

/-- `[lem:R-grid-winding-contradiction]` On `[-R, R]² ⊂ ℂ` (`R > 0`, `N ≥ 1`), there is no
assignment of `CStar`-valued grid vertices and edge paths matching `z ↦ z⁻¹` along the outer
boundary whose counterclockwise `logVar` circulation vanishes on every subsquare. -/
lemma lem_18_19_2 {R : ℝ} (hR : 0 < R) {N : ℕ} (hN : 1 ≤ N)
    (ζ : Fin (N + 1) → Fin (N + 1) → CStar)
    (h : ∀ (i : Fin N) (j : Fin (N + 1)), Path (ζ i.castSucc j) (ζ i.succ j))
    (u : ∀ (i : Fin (N + 1)) (j : Fin N), Path (ζ i j.castSucc) (ζ i j.succ))
    (hbot : ∀ (i : Fin N) (t : unitInterval),
      (h i 0 t).1 = ((1 - (t : ℝ)) • gridVertex R N i.1 0 + (t : ℝ) • gridVertex R N (i.1 + 1) 0)⁻¹)
    (htop : ∀ (i : Fin N) (t : unitInterval),
      (h i (Fin.last N) t).1 =
        ((1 - (t : ℝ)) • gridVertex R N i.1 N + (t : ℝ) • gridVertex R N (i.1 + 1) N)⁻¹)
    (hleft : ∀ (j : Fin N) (t : unitInterval),
      (u 0 j t).1 = ((1 - (t : ℝ)) • gridVertex R N 0 j.1 + (t : ℝ) • gridVertex R N 0 (j.1 + 1))⁻¹)
    (hright : ∀ (j : Fin N) (t : unitInterval),
      (u (Fin.last N) j t).1 =
        ((1 - (t : ℝ)) • gridVertex R N N j.1 + (t : ℝ) • gridVertex R N N (j.1 + 1))⁻¹)
    (hsq : ∀ (i j : Fin N),
      logVar (h i j.castSucc) + logVar (u i.succ j) -
        logVar (h i j.succ) - logVar (u i.castSucc j) = 0) :
    False := by
  -- Step 1: Grid telescoping
  have hgrid :
      (∑ i : Fin N, logVar (h i 0)) + (∑ j : Fin N, logVar (u (Fin.last N) j)) -
        (∑ i : Fin N, logVar (h i (Fin.last N))) - (∑ j : Fin N, logVar (u 0 j)) = 0 := by
    have hu : ∑ i : Fin N, ∑ j : Fin N, (logVar (u i.succ j) - logVar (u i.castSucc j)) =
        (∑ j : Fin N, logVar (u (Fin.last N) j)) - (∑ j : Fin N, logVar (u 0 j)) := by
      rw [Finset.sum_comm]
      have hu' : ∀ j : Fin N,
          ∑ i : Fin N, (logVar (u i.succ j) - logVar (u i.castSucc j)) =
            logVar (u (Fin.last N) j) - logVar (u 0 j) :=
        fun j => fin_sum_sub_castSucc (fun i => logVar (u i j))
      simp_rw [hu']
      rw [Finset.sum_sub_distrib]
    have hh : ∑ i : Fin N, ∑ j : Fin N, (logVar (h i j.succ) - logVar (h i j.castSucc)) =
        (∑ i : Fin N, logVar (h i (Fin.last N))) - (∑ i : Fin N, logVar (h i 0)) := by
      have hh' : ∀ i : Fin N,
          ∑ j : Fin N, (logVar (h i j.succ) - logVar (h i j.castSucc)) =
            logVar (h i (Fin.last N)) - logVar (h i 0) :=
        fun i => fin_sum_sub_castSucc (fun j => logVar (h i j))
      simp_rw [hh']
      rw [Finset.sum_sub_distrib]
    have h0 : (∑ i : Fin N, ∑ j : Fin N, (logVar (u i.succ j) - logVar (u i.castSucc j))) -
        (∑ i : Fin N, ∑ j : Fin N, (logVar (h i j.succ) - logVar (h i j.castSucc))) = 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_eq_zero fun j _ => ?_
      calc (logVar (u i.succ j) - logVar (u i.castSucc j)) -
            (logVar (h i j.succ) - logVar (h i j.castSucc))
          = logVar (h i j.castSucc) + logVar (u i.succ j) -
              logVar (h i j.succ) - logVar (u i.castSucc j) := by ring
        _ = 0 := hsq i j
    rw [hu, hh] at h0
    calc (∑ i : Fin N, logVar (h i 0)) + (∑ j : Fin N, logVar (u (Fin.last N) j)) -
          (∑ i : Fin N, logVar (h i (Fin.last N))) - (∑ j : Fin N, logVar (u 0 j))
        = ((∑ j : Fin N, logVar (u (Fin.last N) j)) - (∑ j : Fin N, logVar (u 0 j))) -
            ((∑ i : Fin N, logVar (h i (Fin.last N))) - (∑ i : Fin N, logVar (h i 0))) := by ring
      _ = 0 := h0
  -- Step 2: Boundary evaluation
  have hbot_edge : ∀ i : Fin N,
      logVar (h i 0) =
        Complex.log ((gridVertex R N (i.1 + 1) 0)⁻¹) -
          Complex.log ((gridVertex R N i.1 0)⁻¹) := by
    intro i
    rw [logVar_of_slitPlane (h i 0)]
    · rw [hbot i 1, hbot i 0, seg_one, seg_zero]
    · intro t
      rw [hbot i t]
      exact inv_seg_mem_slitPlane_of_im
        (gridVertex_im_zero R N i.1) (gridVertex_im_zero R N (i.1 + 1))
        (neg_ne_zero.mpr hR.ne') t
  have hB : ∑ i : Fin N, logVar (h i 0) =
      Complex.log ((gridVertex R N N 0)⁻¹) - Complex.log ((gridVertex R N 0 0)⁻¹) := by
    simp_rw [hbot_edge]
    exact sum_fin_nat_sub N (fun k => Complex.log ((gridVertex R N k 0)⁻¹))
  have htop_edge : ∀ i : Fin N,
      logVar (h i (Fin.last N)) =
        Complex.log ((gridVertex R N (i.1 + 1) N)⁻¹) -
          Complex.log ((gridVertex R N i.1 N)⁻¹) := by
    intro i
    rw [logVar_of_slitPlane (h i (Fin.last N))]
    · rw [htop i 1, htop i 0, seg_one, seg_zero]
    · intro t
      rw [htop i t]
      exact inv_seg_mem_slitPlane_of_im
        (gridVertex_im_last R hN i.1) (gridVertex_im_last R hN (i.1 + 1))
        hR.ne' t
  have hT : ∑ i : Fin N, logVar (h i (Fin.last N)) =
      Complex.log ((gridVertex R N N N)⁻¹) - Complex.log ((gridVertex R N 0 N)⁻¹) := by
    simp_rw [htop_edge]
    exact sum_fin_nat_sub N (fun k => Complex.log ((gridVertex R N k N)⁻¹))
  have hright_edge : ∀ j : Fin N,
      logVar (u (Fin.last N) j) =
        Complex.log ((gridVertex R N N (j.1 + 1))⁻¹) -
          Complex.log ((gridVertex R N N j.1)⁻¹) := by
    intro j
    rw [logVar_of_slitPlane (u (Fin.last N) j)]
    · rw [hright j 1, hright j 0, seg_one, seg_zero]
    · intro t
      rw [hright j t]
      exact inv_seg_mem_slitPlane_of_re_pos hR
        (gridVertex_re_last R hN j.1) (gridVertex_re_last R hN (j.1 + 1)) t
  have hR_sum : ∑ j : Fin N, logVar (u (Fin.last N) j) =
      Complex.log ((gridVertex R N N N)⁻¹) - Complex.log ((gridVertex R N N 0)⁻¹) := by
    simp_rw [hright_edge]
    exact sum_fin_nat_sub N (fun k => Complex.log ((gridVertex R N N k)⁻¹))
  have hleft_edge : ∀ j : Fin N,
      logVar (u 0 j) =
        Complex.log (-(gridVertex R N 0 (j.1 + 1))⁻¹) -
          Complex.log (-(gridVertex R N 0 j.1)⁻¹) := by
    intro j
    rw [logVar_of_neg_slitPlane (u 0 j)]
    · rw [hleft j 1, hleft j 0, seg_one, seg_zero]
    · intro t
      rw [hleft j t]
      exact neg_inv_seg_mem_slitPlane_of_re_neg hR
        (gridVertex_re_zero R N j.1) (gridVertex_re_zero R N (j.1 + 1)) t
  have hL_sum : ∑ j : Fin N, logVar (u 0 j) =
      Complex.log (-(gridVertex R N 0 N)⁻¹) - Complex.log (-(gridVertex R N 0 0)⁻¹) := by
    simp_rw [hleft_edge]
    exact sum_fin_nat_sub N (fun k => Complex.log (-(gridVertex R N 0 k)⁻¹))
  -- Step 3: Strict imaginary-part contradiction at corners (0,0) and (0,N)
  rw [hB, hR_sum, hT, hL_sum] at hgrid
  set v₀₀ : ℂ := gridVertex R N 0 0
  set v₀₁ : ℂ := gridVertex R N 0 N
  have hcorners :
      -Complex.log v₀₀⁻¹ + Complex.log v₀₁⁻¹ -
        Complex.log (-v₀₁⁻¹) + Complex.log (-v₀₀⁻¹) = 0 := by
    calc -Complex.log v₀₀⁻¹ + Complex.log v₀₁⁻¹ -
          Complex.log (-v₀₁⁻¹) + Complex.log (-v₀₀⁻¹)
        = (Complex.log ((gridVertex R N N 0)⁻¹) - Complex.log v₀₀⁻¹) +
            (Complex.log ((gridVertex R N N N)⁻¹) - Complex.log ((gridVertex R N N 0)⁻¹)) -
            (Complex.log ((gridVertex R N N N)⁻¹) - Complex.log v₀₁⁻¹) -
            (Complex.log (-v₀₁⁻¹) - Complex.log (-v₀₀⁻¹)) := by ring
      _ = 0 := hgrid
  have him_eq :
      -(v₀₀⁻¹).arg + (v₀₁⁻¹).arg - (-v₀₁⁻¹).arg + (-v₀₀⁻¹).arg = 0 := by
    have him := congr_arg Complex.im hcorners
    simpa [Complex.log_im] using him
  have hv₀₀_im : v₀₀.im = -R := gridVertex_im_zero R N 0
  have hv₀₀_ne : v₀₀ ≠ 0 := by
    intro h0
    have : v₀₀.im = 0 := by rw [h0, Complex.zero_im]
    linarith
  have hv₀₀_inv_im : 0 < (v₀₀⁻¹).im := by
    rw [Complex.inv_im, hv₀₀_im, neg_neg]
    exact div_pos hR (Complex.normSq_pos.mpr hv₀₀_ne)
  have hneg_v₀₀_inv_im : (-v₀₀⁻¹).im < 0 := by
    rw [Complex.neg_im]
    linarith
  have hv₀₁_im : v₀₁.im = R := gridVertex_im_last R hN 0
  have hv₀₁_ne : v₀₁ ≠ 0 := by
    intro h0
    have : v₀₁.im = 0 := by rw [h0, Complex.zero_im]
    linarith
  have hv₀₁_inv_im : (v₀₁⁻¹).im < 0 := by
    have hpos : 0 < R / Complex.normSq v₀₁ := div_pos hR (Complex.normSq_pos.mpr hv₀₁_ne)
    have heq : (v₀₁⁻¹).im = -(R / Complex.normSq v₀₁) := by
      rw [Complex.inv_im, hv₀₁_im]
      ring
    linarith
  have hneg_v₀₁_inv_im : 0 < (-v₀₁⁻¹).im := by
    rw [Complex.neg_im]
    linarith
  have harg1 : 0 < (v₀₀⁻¹).arg := arg_pos_of_im_pos hv₀₀_inv_im
  have harg2 : (v₀₁⁻¹).arg < 0 := Complex.arg_neg_iff.mpr hv₀₁_inv_im
  have harg3 : 0 < (-v₀₁⁻¹).arg := arg_pos_of_im_pos hneg_v₀₁_inv_im
  have harg4 : (-v₀₀⁻¹).arg < 0 := Complex.arg_neg_iff.mpr hneg_v₀₀_inv_im
  linarith

end CConvexGromov.Paper
