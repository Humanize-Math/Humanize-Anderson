import FixedMass.RareBesselPowerEnergy
import FixedMass.RareBesselSmooth

/-! For nonnegative smooth compact sources, the Bessel Lᵖ gain follows
from the nonlinear energy test, Talenti's inequality, and Hölder. -/

open Filter Function MeasureTheory PAM4D Set TopologicalSpace
open scoped BigOperators ContDiff ENNReal InnerProductSpace Topology FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 850000
set_option maxRecDepth 3000

theorem integrable_rpow_of_bounded_nonneg_L2
    {v : Coordinates 4 → ℝ} (hv : MemLp v 2 volume) (hv₀ : ∀ x, 0 ≤ v x)
    {M : ℝ} (_hM : 0 < M) (hV : ∀ x, v x ≤ M) {q : ℝ} (hq : 2 ≤ q) :
    Integrable (fun x => (v x)^q) := by
  have hI := (memLp_two_iff_integrable_sq hv.aestronglyMeasurable).1 hv
  have hMeas : AEStronglyMeasurable (fun x => (v x)^q) volume :=
    (Real.continuous_rpow_const (by linarith : 0 ≤ q)).comp_aestronglyMeasurable hv.aestronglyMeasurable
  refine (hI.const_mul (M^(q-2))).mono' hMeas (.of_forall fun x => ?_)
  change ‖(v x)^q‖ ≤ M^(q-2)*(v x)^2
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (hv₀ x) _)]
  have hPow : (v x)^q = (v x)^(q-2)*(v x)^2 := by
    by_cases h : v x = 0
    · rw [h,Real.zero_rpow (by linarith : q ≠ 0)]
      simp
    · have hPos : 0 < v x := lt_of_le_of_ne (hv₀ x) (Ne.symm (show v x ≠ 0 from h))
      rw [← Real.rpow_natCast (v x) 2,← Real.rpow_add hPos]
      norm_num
  rw [hPow]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hv₀ x) (hV x) (sub_nonneg.mpr hq)) (sq_nonneg _)

private theorem tendsto_rareShiftPower_zero {a : ℕ → ℝ}
    (hA : Tendsto a atTop (𝓝 0)) {β t : ℝ} (hβ : 0 < β) :
    Tendsto (fun n => rareShiftPower (a n) β t) atTop (𝓝 (t^β)) := by
  have hC := Real.continuous_rpow_const hβ.le
  have hPlus : Tendsto (fun n => a n+t) atTop (𝓝 t) := by simpa only [zero_add] using hA.add_const t
  have h₁ := (hC.continuousAt (x := t)).tendsto.comp hPlus
  have h₂ := (hC.continuousAt (x := 0)).tendsto.comp hA
  simpa only [rareShiftPower,Function.comp_def,Real.zero_rpow hβ.ne',sub_zero] using h₁.sub h₂

theorem rare_smooth_positive_bessel_energy_limit
    (hSobolev : TalentiSharpSobolev4) (k : RareWeakPDETest) (hk₀ : ∀ x, 0 ≤ k.value x)
    {r : ℝ} (hr : 1 < r) (hr₂ : r ≤ 2) :
    let v := rareBesselConvolution k.value
    Real.sqrt sobolevSq * Real.sqrt (∫ x,(v x)^(2*r)) ≤
      (r^2/(4*(r-1)))*(∫ x,k.value x*(v x)^(r-1)) := by
  let v := rareBesselConvolution k.value
  let β := r/2
  let γ := r-1
  let a (n : ℕ) := (1/2 : ℝ)^n
  have ha (n : ℕ) : 0 < a n := by dsimp [a]; positivity
  have hA : Tendsto a atTop (𝓝 0) := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hβ : 0 < β := by dsimp [β]; linarith only [hr]
  have hβ₁ : β ≤ 1 := by dsimp [β]; linarith only [hr₂]
  have hγ : 0 < γ := sub_pos.mpr hr
  have hγ₁ : γ ≤ 1 := by dsimp [γ]; linarith only [hr₂]
  have hv := rareBesselConvolution_contDiff k.smooth k.compact
  have hv₀ := rareBesselConvolution_nonneg hk₀
  have hv₂ := rareBesselConvolution_test_memLp_two k.smooth.continuous k.compact
  have hF : MemLp k.value 2 volume := k.smooth.continuous.memLp_of_hasCompactSupport k.compact
  have hv₁ (i : Fin 4) : MemLp (rareDirectionalDerivative (Pi.single i 1) v) 2 volume := by
    rw [show v = rareBesselConvolution k.value from rfl,rareDirectionalDerivative_rareBesselConvolution k.smooth k.compact]
    exact rareBesselConvolution_test_memLp_two (rareDirectionalDerivative_contDiff k.smooth _).continuous
      (k.compact.fderiv_apply (𝕜 := ℝ) _)
  have hvD₂ (i : Fin 4) : MemLp (rareDirectionalDerivative (Pi.single i 1)
      (rareDirectionalDerivative (Pi.single i 1) v)) 2 volume := by
    let d : Coordinates 4 := Pi.single i 1
    change MemLp (rareDirectionalDerivative d (rareDirectionalDerivative d (rareBesselConvolution k.value))) 2 volume
    rw [rareDirectionalDerivative_rareBesselConvolution k.smooth k.compact,
      rareDirectionalDerivative_rareBesselConvolution (rareDirectionalDerivative_contDiff k.smooth d)
        (k.compact.fderiv_apply (𝕜 := ℝ) d)]
    exact rareBesselConvolution_test_memLp_two
      (rareDirectionalDerivative_contDiff (rareDirectionalDerivative_contDiff k.smooth d) d).continuous
      ((k.compact.fderiv_apply (𝕜 := ℝ) d).fderiv_apply (𝕜 := ℝ) d)
  obtain ⟨M,hM,hK⟩ := exists_rareWeakPDETest_bound k
  have hvR : Integrable (fun x => (v x)^(2*r)) :=
    integrable_rpow_of_bounded_nonneg_L2 hv₂ hv₀ (by linarith only [hM] : 0 < M+1)
      (fun x => ((le_abs_self (v x)).trans_eq (Real.norm_eq_abs _).symm).trans
        ((rareBesselConvolution_bound hK x).trans (by linarith))) (by linarith only [hr])
  have hMix : Integrable (fun x => k.value x*(v x)^γ) :=
    (k.smooth.continuous.mul ((Real.continuous_rpow_const hγ.le).comp hv.continuous)).integrable_of_hasCompactSupport
      k.compact.mul_right
  have hPow (x : Coordinates 4) : ((v x)^β)^4 = (v x)^(2*r) := by
    rw [← Real.rpow_natCast ((v x)^β) 4,← Real.rpow_mul (hv₀ x)]
    congr 1
    dsimp only [β]
    push_cast
    ring
  have hLeft : Tendsto (fun n => ∫ x,(rareShiftPower (a n) β (v x))^4) atTop (𝓝 (∫ x,(v x)^(2*r))) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ((2 : ℝ)^β)^4*(v x)^(2*r))
      (.of_forall fun n => ((rareShiftPower_contDiff_comp (β := β) (ha n) hv hv₀).continuous.pow 4).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun x => ?_) (hvR.const_mul _)
      (.of_forall fun x => ?_)
    · rw [Real.norm_of_nonneg (pow_nonneg (rareShiftPower_nonneg (ha n) hβ.le (hv₀ x)) _)]
      refine (pow_le_pow_left₀ (rareShiftPower_nonneg (ha n) hβ.le (hv₀ x))
        (rareShiftPower_le_power (ha n) hβ hβ₁ (hv₀ x)) 4).trans_eq ?_
      rw [mul_pow,hPow]
    · simpa only [hPow] using (tendsto_rareShiftPower_zero (t := v x) hA hβ).pow 4
  have hRight : Tendsto (fun n => ∫ x,k.value x*rareShiftPower (a n) γ (v x)) atTop (𝓝 (∫ x,k.value x*(v x)^γ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => (2 : ℝ)^γ*(k.value x*(v x)^γ))
      (.of_forall fun n => (k.smooth.continuous.mul
        (rareShiftPower_contDiff_comp (β := γ) (ha n) hv hv₀).continuous).aestronglyMeasurable)
      (.of_forall fun n => .of_forall fun x => ?_) (hMix.const_mul _)
      (.of_forall fun x => (tendsto_rareShiftPower_zero (t := v x) hA hγ).const_mul (k.value x))
    rw [Real.norm_of_nonneg (mul_nonneg (hk₀ x) (rareShiftPower_nonneg (ha n) hγ.le (hv₀ x)))]
    exact (mul_le_mul_of_nonneg_left (rareShiftPower_le_power (ha n) hγ hγ₁ (hv₀ x)) (hk₀ x)).trans_eq (by ring)
  change Real.sqrt sobolevSq * Real.sqrt (∫ x,(v x)^(2*r)) ≤
    (r^2/(4*(r-1)))*(∫ x,k.value x*(v x)^(r-1))
  exact le_of_tendsto_of_tendsto'
    ((Real.continuous_sqrt.continuousAt.tendsto.comp hLeft).const_mul (Real.sqrt sobolevSq))
    (hRight.const_mul (r^2/(4*(r-1)))) (fun n =>
      rare_shiftPower_gradient_energy hSobolev hv hv₀ hv₂ hv₁ hvD₂ hF
        (rareBesselConvolution_test_resolves k) (ha n) hr hr₂)

theorem rare_smooth_positive_bessel_gain
    (hSobolev : TalentiSharpSobolev4) (k : RareWeakPDETest) (hk₀ : ∀ x, 0 ≤ k.value x)
    {r s b : ℝ} (hr : 1 < r) (hr₂ : r ≤ 2) (hs : s.HolderConjugate b)
    (hExp : (r-1)*b = 2*r) (hS : 0 < Real.sqrt sobolevSq) :
    let v := rareBesselConvolution k.value
    (∫ x,(v x)^(2*r))^(1/(2*r)) ≤
      (r^2/(4*(r-1))/Real.sqrt sobolevSq)*(∫ x,(k.value x)^s)^(1/s) := by
  let v := rareBesselConvolution k.value
  let A : ℝ := ∫ x,(v x)^(2*r)
  let K : ℝ := (∫ x,(k.value x)^s)^(1/s)
  let C := r^2/(4*(r-1))
  have hV₀ := rareBesselConvolution_nonneg hk₀
  have hv := rareBesselConvolution_contDiff k.smooth k.compact
  have hv₂ := rareBesselConvolution_test_memLp_two k.smooth.continuous k.compact
  have hA : 0 ≤ A := integral_nonneg (fun x => Real.rpow_nonneg (hV₀ x) _)
  have hK : 0 ≤ K := Real.rpow_nonneg (integral_nonneg (fun x => Real.rpow_nonneg (hk₀ x) _)) _
  have hC : 0 ≤ C := div_nonneg (sq_nonneg r) (mul_nonneg (by norm_num) (sub_nonneg.mpr hr.le))
  change A^(1/(2*r)) ≤ (C/Real.sqrt sobolevSq)*K
  rcases hA.eq_or_lt with hAz | hAz
  · rw [← hAz,Real.zero_rpow (ne_of_gt (one_div_pos.mpr (mul_pos (by norm_num) (zero_lt_one.trans hr))))]
    exact mul_nonneg (div_nonneg hC hS.le) hK
  obtain ⟨M,hM,hBound⟩ := exists_rareWeakPDETest_bound k
  have hI := integrable_rpow_of_bounded_nonneg_L2 hv₂ hV₀ (by linarith only [hM] : 0 < M+1)
    (fun x => ((le_abs_self (v x)).trans_eq (Real.norm_eq_abs _).symm).trans
      ((rareBesselConvolution_bound hBound x).trans (by linarith)))
    (by linarith only [hr] : 2 ≤ 2*r)
  let g (x : Coordinates 4) := (v x)^(r-1)
  have hG₀ (x : Coordinates 4) : 0 ≤ g x := Real.rpow_nonneg (hV₀ x) _
  have hGpow (x : Coordinates 4) : (g x)^b = (v x)^(2*r) := by
    dsimp only [g]
    rw [← Real.rpow_mul (hV₀ x),hExp]
  have hG : MemLp g (ENNReal.ofReal b) volume := by
    have hGMeas : AEStronglyMeasurable g volume :=
      ((Real.continuous_rpow_const (sub_nonneg.mpr hr.le)).comp hv.continuous).aestronglyMeasurable
    apply (integrable_norm_rpow_iff hGMeas (ENNReal.ofReal_pos.mpr hs.symm.pos).ne' ENNReal.ofReal_ne_top).mp
    simpa only [ENNReal.toReal_ofReal hs.symm.pos.le,Real.norm_of_nonneg (hG₀ _),hGpow] using hI
  have hHolder := integral_mul_le_Lp_mul_Lq_of_nonneg hs (.of_forall hk₀) (.of_forall hG₀)
    (k.smooth.continuous.memLp_of_hasCompactSupport k.compact) hG
  simp_rw [hGpow] at hHolder
  have hEnergy := rare_smooth_positive_bessel_energy_limit hSobolev k hk₀ hr hr₂
  change Real.sqrt sobolevSq * Real.sqrt A ≤ C*(∫ x,k.value x*g x) at hEnergy
  have hTotal : Real.sqrt sobolevSq * Real.sqrt A ≤ C*(K*A^(1/b)) :=
    hEnergy.trans (mul_le_mul_of_nonneg_left hHolder hC)
  have hPow : Real.sqrt A = A^(1/(2*r))*A^(1/b) := by
    rw [Real.sqrt_eq_rpow,← Real.rpow_add hAz]
    congr 1
    have hβ : b ≠ 0 := hs.symm.pos.ne'
    have hr₀ : r ≠ 0 := by linarith only [hr]
    field_simp [hβ,hr₀]
    nlinarith only [hExp]
  rw [hPow,← mul_assoc,← mul_assoc] at hTotal
  have hCancel := le_of_mul_le_mul_right hTotal (Real.rpow_pos_of_pos hAz (1/b))
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hS).2
  rw [mul_comm (A^(1/(2*r))) _]
  exact hCancel

end FixedMass
