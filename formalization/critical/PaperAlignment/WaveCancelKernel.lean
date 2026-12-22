import PaperAlignment.WaveAverageAdjust
import PaperAlignment.SingleRecordRead
import Critical.ScreenTail

/-! A same-sample, finite change of the measurement correction. The
middle operator is exact and the kinetic operator remains unchanged. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelKernelFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelKernelTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


def cancelMiddle (ω : Space Ω) : UnitTorusOperator :=
  marker p + marker p * p.R ω * marker p

theorem cancelMiddle_symm (ω : Space Ω) (f g : UnitTorusL2) :
    ⟪cancelMiddle p ω f,g⟫_ℂ = ⟪f,cancelMiddle p ω g⟫_ℂ := by
  simp only [cancelMiddle,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,
    inner_add_left,inner_add_right,marker_sym,measured_sym]

theorem cancelMiddle_zero (ha : y.a.ω = matrixSymbol G₀) (ω : Space Ω) :
    cancelMiddle p ω e₀ = 0 := by
  have he : marker p e₀ = 0 := by
    rw [marker,ContinuousLinearMap.sub_apply,←torusOperatorFourierBasis_apply,
      L_mode,L_mode,ha,zero_symbol,show p.heat.ω 0 = 1 from zero_symbol p.G,sub_self]
  rw [cancelMiddle,ContinuousLinearMap.add_apply,ContinuousLinearMap.mul_apply,he,
    map_zero,zero_add]

theorem cancelMiddle_exact (hv : v.heat = y.a) (ω : Space Ω) :
    p.R ω - v.R ω = v.R ω * cancelMiddle p ω * v.R ω := by
  have h₁ : p.R ω - v.R ω = p.R ω * marker p * v.R ω := by
    rw [marker,←hv]
    exact p.inverse_difference v ω
  have h₂ : p.R ω - v.R ω = v.R ω * marker p * p.R ω := by
    have hh := v.inverse_difference p ω
    rw [hv,← neg_sub (y.a.L y.s) (p.heat.L y.s),mul_neg,neg_mul] at hh
    unfold marker
    exact neg_injective (by rw [←hh,neg_sub])
  rw [h₁,cancelMiddle,mul_add,add_mul]
  have he := congrArg (fun a : UnitTorusOperator => a * marker p * v.R ω) h₂
  dsimp only at he
  rw [sub_mul,sub_mul] at he
  exact (sub_eq_iff_eq_add'.mp he).trans (by simp only [mul_assoc])

theorem native_relative (hv : v.heat = y.a) (ω : Space Ω) :
    v.R ω - K₀ = K₀ * y.field ω * K₀ := by
  rw [physical_inverse v hv]
  exact Contact.screened_expansion y.frozen_free (y.inverse ω) (y.screened_add ω)

end Critical.Shield.Reset.Comparison
end
