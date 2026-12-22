import Critical.TransitHeatEnergy
import Critical.AlarmPulseChart

import FixedMass.PhysicalHeatCumulantSymmetry

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitHeatTranslateInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 680000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge.Shot
namespace Backheat
open Finset


variable {τ R M E : ℝ} {c d : UnitTorus} {f g : UnitTorusL2}

theorem Confined.move (e : Confined d R g) (a : UnitTorus) :
    Confined (d+a) R (torusTranslationIsometry a g) := by
  have ht : MeasurePreserving (fun z : UnitTorus => z-a) volume volume :=
    by simpa only [sub_eq_add_neg,MeasurableEquiv.coe_addRight] using
      (measurePreserving_add_right (volume : Measure UnitTorus) (-a))
  filter_upwards [torusTranslationIsometry_coe a g,ht.quasiMeasurePreserving.ae e] with z hz hy
  intro hv
  rw [hz]
  apply hy
  simpa only [sub_add_cancel] using (show R < dist ((z-a)+a) (d+a) by
    rwa [sub_add_cancel]) |>.trans_eq (dist_add_right _ _ _)

theorem Tight.move {hτ : 0 < τ} (e : Tight hτ d R M E g) (a : UnitTorus) :
    Tight hτ (d+a) R M E (torusTranslationIsometry a g) := by
  obtain ⟨u,hu,hm,he⟩ := e
  have hh : torusFourierHeat τ hτ.le (torusTranslationIsometry a u) =
      torusTranslationIsometry a (torusFourierHeat τ hτ.le u) := by
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [torusFourierHeat_repr,Stay.repr_shift,Stay.repr_shift,torusFourierHeat_repr,mul_assoc]
  refine ⟨_,hu.move a,((torusTranslationIsometry a).norm_map _).trans_le hm,?_⟩
  rwa [hh,← map_sub,LinearIsometryEquiv.norm_map]

/-- Move only the second heat coordinate. This gives a rectangular local
energy and preserves its operator norm and pointwise moment budgets. -/
def leg (a : UnitTorus) : UnitTorusOperator :=
  (torusTranslationIsometry a).toContinuousLinearEquiv.toContinuousLinearMap

theorem leg_cost (a : UnitTorus) (T : UnitTorusOperator) : ‖T * leg a‖ ≤ ‖T‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact (T.le_opNorm _).trans_eq (congrArg (‖T‖ * ·) ((torusTranslationIsometry a).norm_map x))

theorem Tight.rectangle {hτ : 0 < τ} (hu : Tight hτ c R M E f) (hv : Tight hτ d R M E g)
    (hR : 0 < R) (T : UnitTorusOperator) :
    ‖⟪f,T g⟫_ℂ‖ ≤ Real.sqrt (localEnergy hτ (T * leg (d-c)) c R) * M^2 +
      ‖T‖ * (E*(2*M+E)) := by
  have hv' := hv.move (c-d)
  rw [add_sub_cancel] at hv'
  have he : leg (d-c) (torusTranslationIsometry (c-d) g) = g := by
    change torusTranslationIsometry (d-c) _ = _
    rw [show c-d = -(d-c) by abel,← torusTranslationIsometry_symm,
      LinearIsometryEquiv.apply_symm_apply]
  have hb := hu.bound hv' hR (T * leg (d-c))
  rw [ContinuousLinearMap.mul_apply,he] at hb
  obtain ⟨u,_,hm,hf⟩ := hu
  have h₀ := (norm_nonneg _).trans hm
  have h₁ := (norm_nonneg _).trans hf
  exact hb.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (leg_cost _ _) (by positivity)))

theorem leg_kernel (hτ : 0 < τ) (T : UnitTorusOperator) (a : UnitTorus)
    (p : UnitTorus × UnitTorus) :
    physicalHeatSmoothedKernel hτ (T * leg a) p = physicalHeatSmoothedKernel hτ T (p.1,a+p.2) := by
  unfold physicalHeatSmoothedKernel
  rw [← physicalHeatVector_translate]
  rfl

end Backheat
end Gauge.Shot
end Critical.Shield.Method.Vary
