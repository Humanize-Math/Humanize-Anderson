import PaperAlignment.PowerRealBridge
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis RealAxis.HeatSymbol Stay Filter Set
open Shield.Method.Vary.Gauge.Shot Shield.Alarm.Mass
open Tangent Tangent.Even Tangent.FreeSum.RealOrder
open scoped ENNReal FixedMass InnerProductSpace ComplexConjugate
local instance lensSlideContactSplitFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 960000
set_option maxRecDepth 2200
set_option Elab.async false
variable {Ω : Type} [MeasurableSpace Ω] {δ : ℝ} (a : Contact Ω δ)
variable [HeatRatio]
local notation "Pair" => UnitTorus × UnitTorus
variable {μ : Measure Ω} [IsProbabilityMeasure μ] {V : Ω → UnitTorusOperator}
  {p L : ℝ} {G : KineticMatrix}

def inverseHalf (x : UnitTorus) :=
  a.a.screened a.s a.a.D (physicalHeatDomain a.half_ratio_pos x)

def inverseProbe (x : UnitTorus) := (a.base:ℂ) • a.inverseHalf x

theorem inverseHalf_heat (x : UnitTorus) :
    torusFourierHeat _ a.half_ratio_pos.le (a.inverseHalf x) = ratioSource a x := by
  have hi : Function.Injective (a.a.shortGreen a.s) := by
    intro f g h
    have hu : (⟨a.a.shortGreen a.s f,a.frozen_free.inDomain _⟩ : UnitTorusDomain) =
        ⟨a.a.shortGreen a.s g,a.frozen_free.inDomain _⟩ := Subtype.ext h
    exact (a.frozen_free.apply_inverse f).symm.trans
      ((congrArg (a.a.screened a.s a.a.D) hu).trans (a.frozen_free.apply_inverse g))
  apply hi
  rw [←a.heat_short a.half_ratio_pos,inverseHalf,a.frozen_free.inverse_apply,
    ratioSource,a.frozen_free.inverse_apply]
  change torusFourierHeat _ a.half_ratio_pos.le (physicalHeatVector a.half_ratio_pos x) =
    physicalHeatVector (mul_pos a.positive heatRatio_pos) x
  rw [physicalHeatVector_add a.half_ratio_pos a.half_ratio_pos]
  exact pulse_congr _ _ (add_halves _) x

theorem inverseProbe_pair (U : UnitTorusOperator) (q : Pair) :
    a.inversePoint (((a.base^2:ℝ):ℂ) • U) q =
      ((a.S^3:ℝ):ℂ)*⟪torusFourierHeat _ a.half_ratio_pos.le (a.inverseProbe q.1),
        U (torusFourierHeat _ a.half_ratio_pos.le (a.inverseProbe q.2))⟫_ℂ := by
  rw [inverseProbe,inverseProbe,map_smul,map_smul,a.inverseHalf_heat,a.inverseHalf_heat,
    inversePoint,ContinuousLinearMap.smul_apply,inner_smul_right,
    inner_smul_left,map_smul,inner_smul_right,Complex.conj_ofReal]
  push_cast
  ring

theorem inverseHalf_eq {r : ℝ} {hG : matrixCube G (1/8)} (he : a.a = matrixHeat G hG)
    (hs : a.S = r^2) (x : UnitTorus) :
    a.inverseHalf x = Shield.Alarm.principal (matrixHeat G hG) (matrixKinetic G hG)
      r a.half_ratio_pos x := by
  have hc : Screen.corr a.a a.S = a.a.L a.s := by
    rw [Contact.S,RealAxis.HeatSymbol.time,Screen.corr_radius a.a (Real.exp_pos _),Real.log_exp,neg_neg]
  rw [inverseHalf,RealAxis.HeatSymbol.screened_apply,Shield.Alarm.principal,
    Shield.Alarm.diagonal,matrixKinetic_eq_heat,← he,← hs,hc]

end Critical.Trajectory.FirstContact.Contact
end

