import Critical.ContactSurveyLower
import FixedMass.ScreeningWeightedSchur
import FixedMass.PhysicalCoarseTestPairing

/-! A stationary integral kernel has identical absolute row masses
and identical absolute column masses. Both equal the global mass. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact.HeatBudget
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm.Mass Shield.Alarm.Mass.Force
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 440000

local notation "ν" => (volume : Measure UnitTorus)
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
variable {Z : Type} [MeasurableSpace Z] {V : Z → UnitTorusOperator}
  (μ : Measure Z) [IsProbabilityMeasure μ] {x : ℝ}

theorem flat_mass {F : UnitTorus × UnitTorus → ℝ} (hc : Continuous F)
    (ht : ∀ a x y, F (x+a,y+a) = F (x,y)) (p : UnitTorus) :
    (∫ y, F (p,y)) = (∫ z, F z ∂ρ) ∧ (∫ x, F (x,p)) = (∫ z, F z ∂ρ) := by
  have hi := hc.integrable_of_hasCompactSupport (μ := ρ) (HasCompactSupport.of_compactSpace _)
  constructor
  · rw [integral_prod _ hi]
    have he (x : UnitTorus) : (∫ y, F (x,y)) = ∫ y, F (p,y) := by
      rw [← integral_add_right_eq_self (fun y => F (x,y)) (x-p)]
      exact integral_congr_ae (.of_forall fun y => by simpa only [show p + (x-p) = x by abel] using ht (x-p) p y)
    simp only [he,integral_const,measureReal_univ_eq_one,one_smul]
  · rw [integral_prod_symm _ hi]
    have he (y : UnitTorus) : (∫ x, F (x,y)) = ∫ x, F (x,p) := by
      rw [← integral_add_right_eq_self (fun x => F (x,y)) (y-p)]
      exact integral_congr_ae (.of_forall fun x => by simpa only [show p + (y-p) = y by abel] using ht (y-p) x p)
    simp only [he,integral_const,measureReal_univ_eq_one,one_smul]

theorem stationary_op {t : ℝ} (ht : 0 < t) (U : UnitTorusOperator)
    (hs : ∀ a x y, physicalHeatSmoothedKernel ht U (x+a,y+a) =
      physicalHeatSmoothedKernel ht U (x,y)) :
    ‖torusFourierHeat t ht.le * U * torusFourierHeat t ht.le‖ ≤
      ∫ z, ‖physicalHeatSmoothedKernel ht U z‖ ∂ρ := by
  let K := physicalHeatSmoothedKernel ht U
  have hc : Continuous K := continuous_physicalHeatSmoothedKernel ht U
  obtain ⟨D,hD⟩ := (isCompact_range hc).isBounded.exists_norm_le
  have hb (z) : ‖K z‖ ≤ |D| := (hD _ (Set.mem_range_self z)).trans (le_abs_self D)
  have he := flat_mass hc.norm (fun a x y => congrArg norm (hs a x y))
  have hk : torusFourierHeat t ht.le * U * torusFourierHeat t ht.le =
      (boundedIntegralKernelOperator hc.measurable (abs_nonneg D) hb : UnitTorusOperator) := by
    ext1 f
    apply Lp.ext
    exact (physicalHeatSmoothedKernel_is_integral_kernel ht U f).symm.trans
      (boundedIntegralKernelOperator_coe hc.measurable (abs_nonneg D) hb f).symm
  rw [hk]
  exact norm_boundedIntegralKernelOperator_le_of_schur hc.measurable (abs_nonneg D) hb
    (integral_nonneg (fun _ => norm_nonneg _)) (fun p => (he p).1.le) (fun p => (he p).2.le)

end Critical.Trajectory.FirstContact.Contact.HeatBudget
