import PaperAlignment.WaveCancelPair
import PaperAlignment.CommonAnchorDiagonal

/-! Exact extraction of the measurable constant change from a local kernel. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelMassFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelMassTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


open TwoLoop.Return.Difference.Fourth

theorem cancel_real (ω : Space Ω) (f : UnitTorusL2) :
    ↑(cancelEntry p ω f f).re = cancelEntry p ω f f := by
  apply Complex.conj_eq_iff_re.mp
  rw [cancelEntry,inner_conj_symm,cancelMiddle_symm]

def cancelOp (ω : Space Ω) :=
  ContinuousLinearMap.adjoint (K₀ * y.field ω) * cancelMiddle p ω * (K₀ * y.field ω)

theorem cancel_smear (hs : 0 < y.S/16) (ω : Space Ω) (u : Pair) :
    cancelKernel p hs ω u = ((y.S^3:ℝ):ℂ) * physicalHeatSmoothedKernel hs (cancelOp p ω) u := by
  rw [physicalHeatSmoothedKernel,cancelOp,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem cancel_mass (hs : 0 < y.S/16) (ω : Space Ω) :
    mass (cancelKernel p hs) ω = ((y.S^3:ℝ):ℂ) * cancelEntry p ω e₀ e₀ := by
  have hh : torusHeatSymbol 1 (y.S/16) 0 = 1 := by
    simp [torusHeatSymbol,squareSum,periodicFrequency,gridPoint]
  have he (x : UnitTorus) : torusOperatorModeFn 1 0 x = 1 := by simp [torusOperatorModeFn]
  have hk := integral_physicalHeatSmoothedKernel_modePairing hs (cancelOp p ω) 0 0
  simp only [hh,he,map_one,one_mul] at hk
  unfold mass
  simp_rw [cancel_smear]
  rw [integral_const_mul,hk,cancelOp,torusOperatorKernelCoeff,ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,ContinuousLinearMap.adjoint_inner_right]
  rfl

theorem cancel_mass_change (hv : v.heat = y.a) (ha : y.a.ω = matrixSymbol G₀)
    (hs : 0 < y.S/16) (ω : Space Ω) :
    mass (cancelKernel p hs) ω =
      ((y.S^3:ℝ):ℂ) * ((p.measureAt 1 0 ω - v.measureAt 1 0 ω : ℝ):ℂ) := by
  rw [cancel_mass,constant_delta p v hv ha,cancel_real]

end Critical.Shield.Reset.Comparison
end
