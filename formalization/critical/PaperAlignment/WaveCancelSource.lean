import PaperAlignment.WaveCancelPair
import Critical.AnnulusFreeRareField

/-! Explicit representation using the native kinetic matrix and the
new reference correction. The same formula can be tested on a tape. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelSourceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelSourceTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


open Gauge.Board Gauge.Shot

section
variable {Ξ : Type} [MeasurableSpace Ξ] {a : Contact Ξ β}

def cancelSource (q : Reference a) (x : UnitTorus) :=
  q.heat.screened a.s a.a.D (physicalHeatDomain (warm_pos a.positive) x)

theorem cancel_source_eq (q : Reference a) (hG : matrixCube G₀ (1/8))
    (ha : a.a = matrixHeat G₀ hG) (hs : a.S = w^2) {ht : 0 < t} (he : t = a.S/16)
    (x : UnitTorus) : cancelSource q x =
      Alarm.diagonal q.heat (matrixKinetic G₀ hG) (w^2) (physicalHeatDomain ht x) := by
  subst t
  rw [cancelSource,RealAxis.HeatSymbol.screened_apply,Alarm.diagonal,matrixKinetic_eq_heat,
    ← ha,← hs,a.corr_eq]
end

theorem cancel_source_shift (hs : 0 < y.S/16) (x : UnitTorus) :
    cancelSource p x = windowSource y x - marker p (physicalHeatVector hs x) := by
  rw [cancelSource,windowSource,screened_apply,screened_apply,marker,
    ContinuousLinearMap.sub_apply,add_sub_assoc]
  simp only [physicalHeatDomain,sub_sub_cancel]

theorem cancelNative (hv : v.heat = y.a) (ω : Space Ω) (hs : 0 < y.S/16) (x : UnitTorus) :
    K₀ (y.field ω (physicalHeatVector hs x)) =
    v.R ω (windowSource y x) - physicalHeatVector hs x := by
  have hh := DFunLike.congr_fun (native_relative v hv ω) (windowSource y x)
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,window_inverse] at hh
  exact hh.symm

theorem cancelMiddle_native (hv : v.heat = y.a) (ω : Space Ω) (f : UnitTorusL2) :
    cancelMiddle p ω (v.R ω f) = marker p (p.R ω f) := by
  have hi : p.R ω - v.R ω = p.R ω * marker p * v.R ω := by
    rw [marker,←hv]
    exact p.inverse_difference v ω
  have hh := DFunLike.congr_fun hi f
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply] at hh
  rw [cancelMiddle,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,←hh,map_sub,add_sub_cancel]

theorem cancel_decompose (hv : v.heat = y.a) (ω : Space Ω)
    (f g H J : UnitTorusL2) :
    ⟪v.R ω f-H,cancelMiddle p ω (v.R ω g-J)⟫_ℂ =
    ⟪f-marker p H,p.R ω (g-marker p J)⟫_ℂ - ⟪f-marker p H,J⟫_ℂ -
      ⟪f,v.R ω g-J⟫_ℂ := by
  have h₀ : ⟪v.R ω f,cancelMiddle p ω (v.R ω g)⟫_ℂ =
      ⟪f,p.R ω g⟫_ℂ-⟪f,v.R ω g⟫_ℂ := by
    rw [←inner_sub_right,←ContinuousLinearMap.sub_apply,cancelMiddle_exact p v hv ω,
      ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,measured_sym]
  rw [map_sub,inner_sub_left,inner_sub_right,inner_sub_right,h₀,
    ←cancelMiddle_symm p ω _ J,cancelMiddle_native p v hv ω f,cancelMiddle_native p v hv ω g]
  simp only [cancelMiddle,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    map_sub,inner_add_right,inner_sub_left,inner_sub_right,marker_sym,measured_sym]
  ring

theorem cancel_kernel_eq (hv : v.heat = y.a) (hs : 0 < y.S/16) (ω : Space Ω) (u : Pair) :
    cancelKernel p hs ω u = ((y.S^3:ℝ):ℂ) *
      (⟪cancelSource p u.1,p.R ω (cancelSource p u.2)⟫_ℂ -
       ⟪cancelSource p u.1,physicalHeatVector hs u.2⟫_ℂ -
       physicalHeatSmoothedKernel hs (y.field ω) u) := by
  rw [cancelKernel,cancelEntry,cancelNative v hv ω hs,cancelNative v hv ω hs,
    cancel_decompose p v hv ω,cancel_source_shift p hs,cancel_source_shift p hs,
    window_value,ContinuousLinearMap.sub_apply,window_inverse,physical_inverse v hv]

end Critical.Shield.Reset.Comparison
end
