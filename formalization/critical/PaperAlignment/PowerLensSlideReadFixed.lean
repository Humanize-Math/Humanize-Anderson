import PaperAlignment.PowerLensSlideReadNorm
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter Set
open Shield.Method.Vary.Gauge.Shot Shield.Alarm.Mass
open Tangent Tangent.Even Tangent.FreeSum.RealOrder
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensSlideContactFixedFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option maxRecDepth 2200
set_option Elab.async false
variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (a : Contact Ω δ)
variable [HeatRatio]
local notation "Pair" => UnitTorus × UnitTorus
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → UnitTorusOperator}
  {p L : ℝ} {G : KineticMatrix}

variable (b : Contact Ω δ)
def inverseAt (x : UnitTorus) :=
  b.a.screened b.s b.a.D (physicalHeatDomain (mul_pos a.positive heatRatio_pos) x)

theorem inverseAt_bridge (h : a.a = b.a) (x : UnitTorus) :
    Reading.bridge a b (ratioSource a x) = a.inverseAt b x := by
  rw [Reading.bridge,ContinuousLinearMap.sub_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.sub_apply,ratioSource,
    a.frozen_free.inverse_apply,inverseAt,screened_apply,screened_apply,h]
  abel

theorem inversePoint_fixed (h : a.a = b.a) (T : UnitTorusOperator) (q : Pair) :
    a.inversePoint (((a.base^2:ℝ):ℂ) • Reading.carry a b T) q =
      ((a.S^3:ℝ):ℂ)*⟪a.inverseAt b q.1,
        ((((b.base^2:ℝ):ℂ) • T) (a.inverseAt b q.2))⟫_ℂ := by
  rw [inversePoint,ContinuousLinearMap.smul_apply,inner_smul_right,
    Reading.carry_entry a b h,a.inverseAt_bridge b h,a.inverseAt_bridge b h,
    ContinuousLinearMap.smul_apply,inner_smul_right,←mul_assoc ((a.base^2:ℝ):ℂ),
    ←Complex.ofReal_mul,←mul_pow,←mul_div_assoc,mul_comm a.base b.base,mul_div_cancel_right₀ _ a.base_pos.ne']

end Critical.Trajectory.FirstContact.Contact
end

