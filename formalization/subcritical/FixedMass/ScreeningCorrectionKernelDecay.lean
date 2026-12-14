import FixedMass.ScreeningCorrectionLatticeBounds
import FixedMass.ScreeningPeriodicGrid

/-! Discrete summation by parts for the physical correction kernel. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 600000

private theorem unitKernelMode_norm (k : Grid 4) (x : UnitTorus) : ‖torusOperatorModeFn 1 k x‖ = 1 := by
  simp [torusOperatorModeFn, norm_prod, Circle.norm_coe]

private theorem unitKernelMode_add (k l : Grid 4) (x : UnitTorus) :
    torusOperatorModeFn 1 (k + l) x = torusOperatorModeFn 1 k x * torusOperatorModeFn 1 l x := by
  simp only [torusOperatorModeFn, inv_one, one_pow, Complex.ofReal_one, one_mul, Pi.add_apply,
    fourier_add, Finset.prod_mul_distrib]

private def unitKernelSeries (a : Grid 4 → ℂ) (x : UnitTorus) : ℂ :=
  ∑' k, a k * torusOperatorModeFn 1 k x

private theorem unitKernelSeries_norm_le {a : Grid 4 → ℂ} (ha : Summable (fun k => ‖a k‖))
    (x : UnitTorus) : ‖unitKernelSeries a x‖ ≤ ∑' k, ‖a k‖ := by
  unfold unitKernelSeries
  have h : (fun k : Grid 4 => ‖a k * torusOperatorModeFn 1 k x‖) = fun k => ‖a k‖ := by
    funext k
    rw [norm_mul, unitKernelMode_norm, mul_one]
  exact (norm_tsum_le_tsum_norm (h.symm ▸ ha)).trans_eq (congrArg tsum h)

private theorem unitKernelSeries_difference {a : Grid 4 → ℂ} (ha : Summable (fun k => ‖a k‖))
    (i : Fin 4) (x : UnitTorus) :
    unitKernelSeries (fun k => a (k + Pi.single i (1 : ℤ)) - a k) x =
      (torusOperatorModeFn 1 (- (Pi.single i (1 : ℤ) : Grid 4)) x - 1) * unitKernelSeries a x := by
  let e : Grid 4 := Pi.single i (1 : ℤ)
  have hS : Summable (fun k => a k * torusOperatorModeFn 1 k x) := by
    apply Summable.of_norm
    simpa only [norm_mul, unitKernelMode_norm, mul_one] using ha
  have hT : Summable (fun k => a (k + e) * torusOperatorModeFn 1 k x) := by
    apply Summable.of_norm
    simp only [norm_mul, unitKernelMode_norm, mul_one]
    exact ha.comp_injective (fun _ _ h => add_right_cancel h)
  unfold unitKernelSeries
  change (∑' k, (a (k + e) - a k) * torusOperatorModeFn 1 k x) = _
  simp only [sub_mul, hT.tsum_sub hS, one_mul]
  congr 1
  have hEq (k : Grid 4) : a (k + e) * torusOperatorModeFn 1 k x =
      (a (k + e) * torusOperatorModeFn 1 (k + e) x) * torusOperatorModeFn 1 (-e) x := by
    rw [mul_assoc, ← unitKernelMode_add, add_neg_cancel_right]
  simp_rw [hEq, tsum_mul_right]
  rw [show (∑' k : Grid 4, a (k + e) * torusOperatorModeFn 1 (k + e) x) =
      ∑' k, a k * torusOperatorModeFn 1 k x from
        (Equiv.addRight e).tsum_eq (fun k : Grid 4 => a k * torusOperatorModeFn 1 k x)]
  ring

private theorem unitKernelSeries_gridDifference {n : ℕ} (a : Grid 4 → ℂ) (i : Fin 4)
    (ha : ∀ t < n, Summable (fun k => ‖correctionGridDifference i a t k‖)) (x : UnitTorus) :
    unitKernelSeries (correctionGridDifference i a n) x =
      (torusOperatorModeFn 1 (- (Pi.single i (1 : ℤ) : Grid 4)) x - 1) ^ n * unitKernelSeries a x := by
  induction n with
  | zero => simp [correctionGridDifference]
  | succ n ih =>
    change unitKernelSeries (fun k => correctionGridDifference i a n (k + Pi.single i (1 : ℤ)) -
        correctionGridDifference i a n k) x = _
    rw [unitKernelSeries_difference (ha n (Nat.lt_succ_self _)),
      ih (fun t ht => ha t (Nat.lt_succ_of_lt ht)), pow_succ]
    ring

private theorem freeCorrectionKernel_zero_eq_series (m r : ℝ) (x : UnitTorus) :
    freeCorrectionKernel m (r ^ 2) (x,0) =
      unitKernelSeries (fun k => (correctionSymbol (r ^ 2) (massiveFrequency m k) : ℂ)) x := by
  unfold freeCorrectionKernel unitKernelSeries
  apply tsum_congr
  intro k
  have hZero : torusOperatorModeFn 1 k (0 : UnitTorus) = 1 := by simp [torusOperatorModeFn]
  rw [hZero,map_one,mul_one]

private theorem unitKernelMode_single (i : Fin 4) (x : UnitTorus) :
    torusOperatorModeFn 1 (Pi.single i (1 : ℤ)) x = fourier (1 : ℤ) (x i) := by
  simp only [torusOperatorModeFn, inv_one, one_pow, Complex.ofReal_one, one_mul]
  rw [Finset.prod_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

private theorem unitKernelMode_neg (k : Grid 4) (x : UnitTorus) :
    torusOperatorModeFn 1 (-k) x = conj (torusOperatorModeFn 1 k x) := by
  simp only [torusOperatorModeFn, inv_one, one_pow, Complex.ofReal_one, one_mul, Pi.neg_apply, fourier_neg, map_prod]

private theorem dist_coord_le_unitKernelMode_sub_one (i : Fin 4) (x : UnitTorus) :
    dist (x i) 0 ≤ ‖torusOperatorModeFn 1 (- (Pi.single i (1 : ℤ) : Grid 4)) x - 1‖ := by
  rw [unitKernelMode_neg, ← map_one (starRingEnd ℂ), ← map_sub, Complex.norm_conj, unitKernelMode_single]
  let z : ℂ := fourier (1 : ℤ) (x i)
  let d := dist (x i) (0 : AddCircle (1 : ℝ))
  have hd₀ : 0 ≤ d := dist_nonneg
  have hd : d ≤ 1 / 2 := by
    dsimp only [d]
    rw [dist_zero_right]
    simpa only [abs_one] using AddCircle.norm_le_half_period (1 : ℝ) (x := x i) one_ne_zero
  have hLower : 2 * d ≤ Real.sin (Real.pi * d) := by
    have h := Real.mul_le_sin (mul_nonneg Real.pi_pos.le hd₀) (by linarith only [mul_le_mul_of_nonneg_left hd Real.pi_pos.le])
    convert h using 1
    field_simp [Real.pi_ne_zero]
    ring
  have hGauge := unitCutoffGauge_eq_sin_dist (0 : UnitTorus) x (1 : ℝ) i
  change ((1 - (fourier 1 (x i - (0 : AddCircle (1 : ℝ)))).re) / 2) / (1 : ℝ) ^ 2 =
    Real.sin (Real.pi * d) ^ 2 / (1 : ℝ) ^ 2 at hGauge
  rw [sub_zero] at hGauge
  change ((1 - z.re) / 2) / (1 : ℝ) ^ 2 = Real.sin (Real.pi * d) ^ 2 / (1 : ℝ) ^ 2 at hGauge
  have hZ : Complex.normSq z = 1 := by
    rw [← Complex.sq_norm, show ‖z‖ = 1 from Circle.norm_coe _, one_pow]
  have hDsq : ‖z - 1‖ ^ 2 = 4 * Real.sin (Real.pi * d) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sub_zero]
    rw [Complex.normSq_apply] at hZ
    norm_num at hGauge
    nlinarith only [hGauge,hZ]
  have hLower₂ := pow_le_pow_left₀ (mul_nonneg (by norm_num) hd₀) hLower 2
  apply (sq_le_sq₀ hd₀ (norm_nonneg _)).1
  change d ^ 2 ≤ ‖z - 1‖ ^ 2
  rw [hDsq]
  nlinarith only [hLower₂,sq_nonneg d]

theorem exists_freeCorrectionKernel_pointwise_bounds {m : ℝ} (hm : 0 < m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 → ∀ x : UnitTorus,
      ‖freeCorrectionKernel m (r ^ 2) (x,0)‖ ≤ B / r ^ 6 ∧
      dist x 0 ^ 8 * ‖freeCorrectionKernel m (r ^ 2) (x,0)‖ ≤ B * r ^ 2 := by
  obtain ⟨B₀,hB₀,hL₀⟩ := exists_tsum_norm_correctionGridDifference_le hm 0 (by decide)
  obtain ⟨B₈,hB₈,hL₈⟩ := exists_tsum_norm_correctionGridDifference_le hm 8 (by decide)
  let B := max B₀ B₈
  refine ⟨B,hB₀.trans (le_max_left _ _),?_⟩
  intro r hr hr₁ hStep x
  let a (k : Grid 4) : ℂ := correctionSymbol (r ^ 2) (massiveFrequency m k)
  let i₀ : Fin 4 := 0
  have ⟨hA,hSum₀⟩ := hL₀ hr hr₁ hStep i₀
  rw [freeCorrectionKernel_zero_eq_series]
  constructor
  · exact (unitKernelSeries_norm_le hA x).trans
      ((by simpa only [correctionGridDifference, pow_zero, mul_one] using hSum₀ : ∑' k, ‖a k‖ ≤ B₀ / r ^ 6).trans
        (div_le_div_of_nonneg_right (le_max_left _ _) (pow_nonneg hr.le _)))
  · obtain ⟨i,hi⟩ := Finite.exists_max (fun i : Fin 4 => dist (x i) (0 : AddCircle (1 : ℝ)))
    have hiDist : dist x 0 = dist (x i) (0 : AddCircle (1 : ℝ)) := by
      apply le_antisymm
      · exact (dist_pi_le_iff (dist_nonneg : 0 ≤ dist (x i) (0 : AddCircle (1 : ℝ)))).2 hi
      · exact (dist_pi_le_iff (dist_nonneg : 0 ≤ dist x (0 : UnitTorus))).1
          (show dist x (0 : UnitTorus) ≤ dist x 0 from le_rfl) i
    have hℓ (n : ℕ) (hn : n < 8) : Summable (fun k => ‖correctionGridDifference i a n k‖) := by
      have h := exists_tsum_norm_correctionGridDifference_le hm n (by omega)
      obtain ⟨_,_,h⟩ := h
      exact (h hr hr₁ hStep i).1
    have ⟨hℓ₈,hBound₈⟩ := hL₈ hr hr₁ hStep i
    have hAbs := (unitKernelSeries_norm_le hℓ₈ x).trans hBound₈
    have hIdentity := unitKernelSeries_gridDifference a i hℓ x
    rw [hIdentity, norm_mul, Complex.norm_pow] at hAbs
    calc
      _ ≤ ‖torusOperatorModeFn 1 (- (Pi.single i (1 : ℤ) : Grid 4)) x - 1‖ ^ 8 * ‖unitKernelSeries a x‖ := by
        rw [hiDist]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ dist_nonneg (dist_coord_le_unitKernelMode_sub_one i x) _) (norm_nonneg _)
      _ ≤ B₈ * r ^ 8 / r ^ 6 := hAbs
      _ = B₈ * r ^ 2 := by field_simp [hr.ne']; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- Exponential decay on the physical length scale. The difference
order is chosen proportional to the distance in rescaled coordinates. -/
theorem exists_freeCorrectionKernel_exponential_bound {m : ℝ} (hm : 0 < m) :
    ∃ B γ : ℝ, 0 ≤ B ∧ 0 < γ ∧ ∀ {r : ℝ}, 0 < r → r ≤ 1 → 2 * Real.pi * r ≤ 1 →
      ∀ x y : UnitTorus, ‖freeCorrectionKernel m (r ^ 2) (x,y)‖ ≤
        (B / r ^ 6) * Real.exp (-γ * (dist x y / r)) := by
  obtain ⟨B,hB,hDiff⟩ := exists_tsum_norm_correctionGridDifference_le_high hm
  let D := correctionDifferenceConstant
  have hD : 0 < D := correctionDifferenceConstant_pos
  let γ := Real.log 2 / (4 * D)
  have hLog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hγ : 0 < γ := div_pos hLog (by positivity)
  refine ⟨2 * B,γ,by positivity,hγ,?_⟩
  intro r hr hr₁ hStep x y
  let z := x - y
  let d := dist z (0 : UnitTorus)
  have hd : d = dist x y := by simpa only [d,z,sub_self] using dist_sub_right x y y
  let a (k : Grid 4) : ℂ := correctionSymbol (r ^ 2) (massiveFrequency m k)
  let t := d / (4 * D * r)
  have ht : 0 ≤ t := div_nonneg dist_nonneg (by positivity)
  have hRewrite : -γ * (dist x y / r) = -Real.log 2 * t := by
    rw [← hd]
    dsimp only [γ,t]
    ring
  rw [hRewrite, freeCorrectionKernel_sub m (r ^ 2) x y, freeCorrectionKernel_zero_eq_series]
  obtain ⟨i,hi⟩ := Finite.exists_max (fun i : Fin 4 => dist (z i) (0 : AddCircle (1 : ℝ)))
  have hiDist : d = dist (z i) (0 : AddCircle (1 : ℝ)) := by
    apply le_antisymm
    · exact (dist_pi_le_iff (dist_nonneg : 0 ≤ dist (z i) (0 : AddCircle (1 : ℝ)))).2 hi
    · exact (dist_pi_le_iff (dist_nonneg : 0 ≤ dist z (0 : UnitTorus))).1
        (show dist z (0 : UnitTorus) ≤ d from le_rfl) i
  have hAll (n : ℕ) : d ^ n * ‖unitKernelSeries a z‖ ≤ (B / r ^ 6) * (D * (n + 1 : ℝ) * r) ^ n := by
    have ⟨hℓ,hSum⟩ := hDiff hr hr₁ hStep i n
    have hAbs := (unitKernelSeries_norm_le hℓ z).trans hSum
    have hIdent := unitKernelSeries_gridDifference (n := n) a i (fun j _ => (hDiff hr hr₁ hStep i j).1) z
    rw [hIdent, norm_mul, Complex.norm_pow] at hAbs
    have hDistBound : d ≤ ‖torusOperatorModeFn 1 (- (Pi.single i (1 : ℤ) : Grid 4)) z - 1‖ := by
      rw [hiDist]
      exact dist_coord_le_unitKernelMode_sub_one i z
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (dist_nonneg : 0 ≤ d)
      hDistBound _) (norm_nonneg _)).trans hAbs
  have hNear : ‖unitKernelSeries a z‖ ≤ B / r ^ 6 := by simpa only [pow_zero, one_mul, mul_one] using hAll 0
  by_cases ht₁ : 1 ≤ t
  · let n := ⌊t⌋₊
    have hN : (n : ℝ) ≤ t := Nat.floor_le ht
    have hN₁ : t < (n : ℝ) + 1 := Nat.lt_floor_add_one _
    have hd₀ : 0 < d := by
      have h := (le_div_iff₀ (by positivity : 0 < 4 * D * r)).1 ht₁
      exact (by positivity : 0 < 1 * (4 * D * r)).trans_le h
    have hRatio : D * (n + 1 : ℝ) * r ≤ d / 2 := by
      have h : (n + 1 : ℝ) ≤ 2 * t := by linarith only [hN,ht₁]
      have hMul := mul_le_mul_of_nonneg_left h (show 0 ≤ D * r by positivity)
      have hScale : (D * r) * (2 * t) = d / 2 := by dsimp only [t]; field_simp [hD.ne',hr.ne']; ring
      rw [hScale] at hMul
      linarith only [hMul, show D * (n + 1 : ℝ) * r = (D * r) * (n + 1 : ℝ) by ring]
    have hPow := pow_le_pow_left₀ (show 0 ≤ D * (n + 1 : ℝ) * r by positivity) hRatio n
    have hTerm : ‖unitKernelSeries a z‖ ≤ (B / r ^ 6) * (1 / 2 : ℝ) ^ n := by
      have h := (hAll n).trans (mul_le_mul_of_nonneg_left hPow (div_nonneg hB (pow_nonneg hr.le _)))
      have hEq : (B / r ^ 6) * (d / 2) ^ n = ((B / r ^ 6) * (1 / 2 : ℝ) ^ n) * d ^ n := by
        rw [show d / 2 = d * (1 / 2) by ring, mul_pow]
        ring
      rw [hEq, mul_comm (d ^ n)] at h
      exact le_of_mul_le_mul_right h (pow_pos hd₀ _)
    have hExp : (1 / 2 : ℝ) ^ n ≤ 2 * Real.exp (-Real.log 2 * t) := by
      calc
        _ = Real.exp ((n : ℝ) * -Real.log 2) := by
          rw [Real.exp_nat_mul, Real.exp_neg, Real.exp_log (by norm_num)]
          norm_num
        _ ≤ Real.exp (Real.log 2 + -Real.log 2 * t) := Real.exp_le_exp.mpr (by
          have h := mul_le_mul_of_nonneg_right hN₁.le hLog.le
          nlinarith only [h])
        _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    exact hTerm.trans ((mul_le_mul_of_nonneg_left hExp (by positivity)).trans_eq (by ring))
  · have hExp : 1 ≤ 2 * Real.exp (-Real.log 2 * t) := by
      calc
        _ ≤ Real.exp (Real.log 2 + -Real.log 2 * t) := Real.one_le_exp_iff.mpr (by
          have h := mul_le_mul_of_nonneg_right (le_of_not_ge ht₁) hLog.le
          nlinarith only [h])
        _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    calc
      _ ≤ B / r ^ 6 := hNear
      _ ≤ (B / r ^ 6) * (2 * Real.exp (-Real.log 2 * t)) := le_mul_of_one_le_right (by positivity) hExp
      _ = _ := by ring

end FixedMass
