import FixedMass.PhysicalCoarsePeriodicHeatContinuity

/-! Uniform regularity and mass bounds for the deterministic heat tests
used in the coarse covariance test. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ENNReal NNReal FixedMass Topology

noncomputable section
namespace FixedMass

private theorem unitCoarseProjection_add (L : ℝ) (x y : Coordinates 4) :
    torusProjection4 L (x+y) = torusProjection4 L x + torusProjection4 L y := by
  funext j
  exact AddCircle.coe_add L (x j) (y j)

set_option maxHeartbeats 1300000 in
theorem exists_coarsePeriodicHeatProfile_lipschitz_on_window
    {τ T R : ℝ} (hτ : 0 < τ) (hT : 0 < T) (_hR : 0 ≤ R)
    (f : Coordinates 4 → ℝ) (hf : Measurable f) (hfi : Integrable f)
    (hSupp : ∀ y, R < ‖y‖ → f y = 0) {K : ℝ≥0} (hK : LipschitzWith K f) :
    ∃ B : ℝ≥0, ∀ {L t : ℝ} [Fact (0 < L)], 2*Real.sqrt T ≤ L → t ∈ Icc τ T →
      LipschitzWith B (coarsePeriodicHeatProfile L t f) := by
  obtain ⟨A,hA,hHeat⟩ := exists_coarsePeriodic_heat_gaussian_bound_on_window hτ hT
  let E := Metric.closedBall (0 : Coordinates 4) (R+1)
  let v := (volume : Measure (Coordinates 4)).real E
  have hv : 0 ≤ v := measureReal_nonneg
  let B₀ := A * (K : ℝ) * v
  let B₁ := 2 * A * ∫ z, ‖f z‖
  have hB₀ : 0 ≤ B₀ := mul_nonneg (mul_nonneg hA K.coe_nonneg) hv
  have hB₁ : 0 ≤ B₁ := mul_nonneg (by positivity) (integral_nonneg (fun _ ↦ norm_nonneg _))
  refine ⟨⟨B₀+B₁,add_nonneg hB₀ hB₁⟩,?_⟩
  intro L t _ hL ht
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let π := torusProjection4 L
  let H := compactTorusHeat4 L t
  have hπ := (torusProjection4_measurePreserving L).measurable
  have hKern (z : PAMTorus L) : ‖H z‖ ≤ A := by
    rw [Real.norm_of_nonneg (show 0 ≤ H z from periodHeat4Real_nonneg _ _ _)]
    exact (hHeat hL ht z).trans (mul_le_of_le_one_right hA
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))
  let P (x : PAMTorus L) (z : Coordinates 4) := H (x-π z) * f z
  have hP (x : PAMTorus L) : Integrable (P x) := by
    have hPm : Measurable (P x) := ((compactTorusHeat4_measurable L t).comp
      (measurable_const.sub hπ)).mul hf
    refine (hfi.norm.const_mul A).mono' hPm.aestronglyMeasurable (.of_forall fun z ↦ ?_)
    change ‖H (x-π z) * f z‖ ≤ A*‖f z‖
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hKern _) (norm_nonneg _)
  obtain ⟨b,hb,hbNorm⟩ := exists_coarseCenteredLift_norm_eq L (y-x)
  have hDist : ‖b‖ = dist x y := by rw [hbNorm,dist_comm,dist_eq_norm]
  change |(∫ z, P x z) - (∫ z, P y z)| ≤ (B₀+B₁)*dist x y
  by_cases h : ‖b‖ ≤ 1
  · have hShift := MeasurePreserving.integral_comp' (f := MeasurableEquiv.addRight b)
      (measurePreserving_add_right (volume : Measure (Coordinates 4)) b) (P y)
    change (∫ z, P y (z+b)) = ∫ z, P y z at hShift
    rw [← hShift]
    have hShiftI : Integrable (fun z ↦ P y (z+b)) := ((measurePreserving_add_right (volume : Measure (Coordinates 4)) b).integrable_comp
      (hP y).aestronglyMeasurable).2 (hP y)
    have hEq : (fun z ↦ P x z - P y (z+b)) = fun z ↦ H (x-π z)*(f z-f (z+b)) := by
      funext z
      have hArg : y-π (z+b) = x-π z := by
        dsimp only [π]
        rw [unitCoarseProjection_add,hb]
        abel
      dsimp only [P]
      rw [hArg,mul_sub]
    have hIntEq : (∫ z, P x z) - (∫ z, P y (z+b)) = ∫ z, H (x-π z)*(f z-f (z+b)) := by
      rw [← integral_sub (hP x) hShiftI]
      exact congrArg (fun g : Coordinates 4 → ℝ ↦ ∫ z, g z) hEq
    rw [hIntEq,← Real.norm_eq_abs]
    let c := A * (K : ℝ) * ‖b‖
    have hc : 0 ≤ c := by dsimp only [c]; positivity
    have hDom (z : Coordinates 4) : ‖H (x-π z)*(f z-f (z+b))‖ ≤ E.indicator (fun _ ↦ c) z := by
      by_cases hz : z ∈ E
      · rw [indicator_of_mem hz,norm_mul]
        have hLip := hK.dist_le_mul z (z+b)
        have hD : dist z (z+b) = ‖b‖ := by rw [dist_eq_norm,show z-(z+b) = -b by abel,norm_neg]
        rw [hD,dist_eq_norm] at hLip
        exact (mul_le_mul (hKern _) hLip (norm_nonneg (f z-f (z+b))) hA).trans_eq (by dsimp only [c]; ring)
      · have hz' : R+1 < ‖z‖ := by
          simpa only [E,Metric.mem_closedBall,dist_zero_right,not_le] using hz
        have hzb : R < ‖z+b‖ := by
          have hTri := norm_add_le (z+b) (-b)
          rw [add_neg_cancel_right,norm_neg] at hTri
          linarith only [hTri,hz',h]
        rw [indicator_of_not_mem hz,hSupp z (by linarith only [hz']),hSupp _ hzb,sub_zero,mul_zero,norm_zero]
    have hE : MeasurableSet E := Metric.isClosed_closedBall.measurableSet
    have hEInt : IntegrableOn (fun _ ↦ c) E volume := integrableOn_const.mpr
      (.inr (isCompact_closedBall (0 : Coordinates 4) (R+1)).measure_lt_top)
    have hDInt : Integrable (E.indicator (fun _ ↦ c)) := hEInt.integrable_indicator hE
    have hFI : Integrable (fun z ↦ P x z-P y (z+b)) := (hP x).sub hShiftI
    rw [hEq] at hFI
    refine (norm_integral_le_integral_norm _).trans ((integral_mono hFI.norm hDInt hDom).trans ?_)
    rw [integral_indicator (Metric.isClosed_closedBall.measurableSet : MeasurableSet E),setIntegral_const,smul_eq_mul]
    have hC : (volume : Measure (Coordinates 4)).real E * c = B₀ * dist x y := by dsimp only [c,B₀,v]; rw [hDist]; ring
    rw [hC]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB₁) dist_nonneg
  · have hN (u : PAMTorus L) : |∫ z, P u z| ≤ A * (∫ z, ‖f z‖) := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_integral_norm _).trans ((integral_mono (hP u).norm (hfi.norm.const_mul A) ?_).trans_eq ?_)
      · intro z
        change ‖H (u-π z) * f z‖ ≤ A * ‖f z‖
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (hKern _) (norm_nonneg _)
      · rw [integral_const_mul]
    have hD : 1 ≤ dist x y := (lt_of_not_ge h).le.trans_eq hDist
    refine (abs_sub _ _).trans (((add_le_add (hN x) (hN y)).trans_eq (show _ = B₁ by dsimp only [B₁]; ring)).trans ?_)
    exact (le_mul_of_one_le_right hB₁ hD).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hB₀) dist_nonneg)

set_option maxHeartbeats 1300000 in
theorem exists_coarsePeriodicHeatProfile_sup_l1_on_window {τ T : ℝ} (hτ : 0 < τ) (hT : 0 < T) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {L t : ℝ} [Fact (0 < L)], 2*Real.sqrt T ≤ L → t ∈ Icc τ T →
      ∀ (f : Coordinates 4 → ℝ), Measurable f → Integrable f →
        (∀ x, ‖coarsePeriodicHeatProfile L t f x‖ ≤ B * (∫ y, ‖f y‖)) ∧
        (∫ x, ‖coarsePeriodicHeatProfile L t f x‖) ≤ ∫ y, ‖f y‖ := by
  obtain ⟨B,hB,hHeat⟩ := exists_coarsePeriodic_heat_gaussian_bound_on_window hτ hT
  refine ⟨B,hB,?_⟩
  intro L t _ hL ht f hf hfi
  let π := torusProjection4 L
  let H := compactTorusHeat4 L t
  let F (p : PAMTorus L × Coordinates 4) := H (p.1-π p.2) * ‖f p.2‖
  have hπ := (torusProjection4_measurePreserving L).measurable
  have hH (z : PAMTorus L) : 0 ≤ H z := periodHeat4Real_nonneg _ _ _
  have hK (z : PAMTorus L) : H z ≤ B := (hHeat hL ht z).trans (mul_le_mul_of_nonneg_left
    (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))) hB |>.trans_eq (mul_one _))
  have hFm : Measurable F :=
    ((compactTorusHeat4_measurable L t).comp (measurable_fst.sub (hπ.comp measurable_snd))).mul
      (hf.norm.comp measurable_snd)
  have hF (x : PAMTorus L) : Integrable (fun y ↦ F (x,y)) := (hfi.norm.const_mul B).mono'
    (hFm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (show 0 ≤ F (x,y) from mul_nonneg (hH _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg (f y)))
  have hFn (x : PAMTorus L) :
      ‖coarsePeriodicHeatProfile L t f x‖ ≤ ∫ y, F (x,y) := by
    unfold coarsePeriodicHeatProfile
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    exact integral_congr_ae (.of_forall fun y ↦ by
      dsimp only [F]
      rw [norm_mul,Real.norm_of_nonneg (hH _)])
  have hFI : Integrable F ((volume : Measure (PAMTorus L)).prod volume) :=
    ((integrable_const B).mul_prod hfi.norm).mono' hFm.aestronglyMeasurable
      (.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (show 0 ≤ F p from mul_nonneg (hH _) (norm_nonneg _))]
        exact mul_le_mul_of_nonneg_right (hK _) (norm_nonneg (f p.2)))
  refine ⟨fun x ↦ (hFn x).trans ?_,?_⟩
  · rw [← integral_const_mul]
    exact integral_mono (hF x) (hfi.norm.const_mul B) fun y ↦
      mul_le_mul_of_nonneg_right (hK _) (norm_nonneg (f y))
  · have hInt : Integrable (fun x ↦ ‖coarsePeriodicHeatProfile L t f x‖) :=
      (continuous_coarsePeriodicHeatProfile (hτ.trans_le ht.1) f hf hfi).norm.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    refine (integral_mono hInt hFI.integral_prod_left hFn).trans_eq ?_
    rw [integral_integral_swap hFI]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hShift := MeasurePreserving.integral_comp' (f := MeasurableEquiv.addRight (-π y))
      (measurePreserving_add_right (volume : Measure (PAMTorus L)) (-π y)) H
    change (∫ x, H (x-π y)) = ∫ x, compactTorusHeat4 L t x at hShift
    rw [compactTorusHeat4_mass L (hτ.trans_le ht.1)] at hShift
    change (∫ x, H (x-π y) * ‖f y‖) = ‖f y‖
    rw [integral_mul_const,hShift,one_mul]

end FixedMass
