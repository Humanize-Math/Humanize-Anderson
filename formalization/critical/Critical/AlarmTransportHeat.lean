import Critical.AlarmTransportShift

/-! Propagation of a projected kernel using its actual first moment.
One power of radius is sufficient for the integral along the prefix.
For other kernels the plain L¹ contraction is used. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass
open Filter MeasureTheory ProbabilityTheory PAM4D FixedMass Set
open scoped FixedMass InnerProductSpace Topology ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

set_option maxHeartbeats 920000

theorem coeff_zero (u : UnitTorusL2) : coeff u 0 = ∫ z, u z := by
  rw [coeff,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [unit_ae] with z hz
  change ⟪unitVector z,u z⟫_ℂ = _
  rw [hz,RCLike.inner_apply]
  simp

def firstMoment (u : UnitTorusL2) : ℝ := ∫ z, ‖z‖ * ‖u z‖

theorem first_integrable (u : UnitTorusL2) : Integrable (fun z => ‖z‖ * ‖u z‖) := by
  obtain ⟨B,hB⟩ := (isCompact_range (show Continuous (fun z : UnitTorus => ‖z‖) from continuous_norm)).bddAbove
  have hh := ((Lp.memLp u).integrable (by norm_num)).norm
  refine (hh.const_mul B).mono' (continuous_norm.aestronglyMeasurable.mul
    hh.aestronglyMeasurable) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right (hB (Set.mem_range_self z)) (norm_nonneg _)

theorem heat_dual {t : ℝ} (ht : 0 < t) (u : UnitTorusL2) {F : UnitTorus → ℝ}
    (hi : Integrable (fun z => F z * ‖u z‖))
    (h : ∀ w : UnitTorusL2, (∀ᵐ z ∂(volume : Measure UnitTorus), ‖w z‖ ≤ 1) →
      ∃ c : ℂ, coeff u 0 * conj c = 0 ∧ ∀ x, ‖unitHeat ht w x - c‖ ≤ F x) :
    volumeCost (torusFourierHeat t ht.le u) ≤ ∫ z, F z * ‖u z‖ := by
  obtain ⟨w,hw,he⟩ := volumeCost_phase (torusFourierHeat t ht.le u)
  obtain ⟨c,hc,hc'⟩ := h w hw
  rw [coeff_zero,← integral_mul_const] at hc
  rw [← he,← torusFourierHeat_inner_symmetric]
  refine (Complex.re_le_norm _).trans ?_
  rw [L2.inner_def,← sub_zero (∫ z, ⟪torusFourierHeat t ht.le w z,u z⟫_ℂ),← hc,
    ← integral_sub (L2.integrable_inner (torusFourierHeat t ht.le w) u)
      (((Lp.memLp u).integrable (by norm_num)).mul_const _)]
  refine norm_integral_le_of_norm_le hi ?_
  filter_upwards [physicalHeat_apply_eventuallyEq_inner ht w] with z hz
  rw [hz,RCLike.inner_apply]
  change ‖u z * conj (unitHeat ht w z) - u z * conj c‖ ≤ _
  rw [← mul_sub,← map_sub, norm_mul,Complex.norm_conj,mul_comm]
  exact mul_le_mul_of_nonneg_right (hc' z) (norm_nonneg _)

theorem heat_l1 {t : ℝ} (ht : 0 < t) (u : UnitTorusL2) :
    volumeCost (torusFourierHeat t ht.le u) ≤ volumeCost u := by
  have hi := ((Lp.memLp u).integrable (by norm_num)).norm.const_mul 1
  simpa only [one_mul,volumeCost] using heat_dual ht u (F := fun _ => 1) hi
    (fun w hw => ⟨0,by simp,fun x => by simpa using unitHeat_bound ht hw x⟩)

theorem heat_zero_l1 {t : ℝ} (ht : 0 < t) (u : UnitTorusL2) (hu : coeff u 0 = 0) :
    volumeCost (torusFourierHeat t ht.le u) ≤ (3842/Real.sqrt t) * firstMoment u := by
  let c := 3842/Real.sqrt t
  have hi : Integrable (fun z => (c*‖z‖)*‖u z‖) := by
    simp_rw [mul_assoc]
    exact (first_integrable u).const_mul _
  refine (heat_dual ht u (F := fun z => c*‖z‖) hi ?_).trans_eq ?_
  · intro w hw
    refine ⟨unitHeat ht w 0,by rw [hu,zero_mul],fun z => ?_⟩
    exact (unitHeat_lipschitz ht hw z).trans_eq (by unfold c; ring)
  · simp_rw [mul_assoc]
    rw [integral_const_mul]
    rfl

end Critical.Shield.Alarm.Mass
