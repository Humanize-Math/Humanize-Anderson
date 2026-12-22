import PaperAlignment.WaveCancelKernel

/-! Exact cancellation of the two bare constant columns. No smallness
assumption is needed for this identity once the two references exist. -/
noncomputable section
namespace Critical.Shield.Reset.Comparison
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set
open Alarm Alarm.Mass Method Method.MeanPath Method.Vary Trajectory.Body
open RealAxis RealAxis.HeatSymbol Trajectory.FirstContact MatrixSmoothing
open Alarm.OffBall.Source Alarm.OffBall.Source.Arc Alarm.Mass.Force
open Stay.Source.EndpointKernel Cluster ProbabilityTheory Topology
open scoped FixedMass InnerProductSpace ComplexConjugate NNReal ENNReal
local instance waveCancelConstantFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 480000
local instance waveCancelConstantTorus : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {β N K B L : ℝ} {q : Plan β} {m : Method q.setup}
  {y : Contact (Space Ω) β} (p v : Reference y) {G₀ : KineticMatrix}
  {w d C D t : ℝ}

local notation "e₀" => torusOperatorMode 1 (0 : Grid 4)
local notation "K₀" => y.a.shortGreen y.s
local notation "ρ" => (Measure.prod (volume : Measure UnitTorus) (volume : Measure UnitTorus))
local notation "Pair" => UnitTorus × UnitTorus


def cancelEntry (p : Reference y) (ω : Space Ω) (f g : UnitTorusL2) : ℂ :=
  ⟪K₀ (y.field ω f),cancelMiddle p ω (K₀ (y.field ω g))⟫_ℂ

theorem native_constant (hv : v.heat = y.a) (ω : Space Ω) :
    v.R ω e₀ = ((Reference.base y 0):ℂ) • (e₀ + K₀ (y.field ω e₀)) := by
  have he := DFunLike.congr_fun (native_relative v hv ω) e₀
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.mul_apply,shortGreen_mode,
    map_smul] at he
  rw [sub_eq_iff_eq_add'.mp he,smul_add]
  rfl

theorem constant_cancel (hv : v.heat = y.a) (ha : y.a.ω = matrixSymbol G₀) (ω : Space Ω) :
    ⟪e₀,(p.R ω - v.R ω) e₀⟫_ℂ =
      ((Reference.base y 0:ℂ)^2)*cancelEntry p ω e₀ e₀ := by
  rw [cancelMiddle_exact p v hv,ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,
    ←measured_sym v ω,native_constant v hv,map_smul,inner_smul_left,Complex.conj_ofReal,
    inner_smul_right,map_add,cancelMiddle_zero p ha,zero_add,inner_add_left,
    ←cancelMiddle_symm p ω,cancelMiddle_zero p ha,inner_zero_left,zero_add,
    cancelEntry,sq,mul_assoc]

theorem constant_delta (hv : v.heat = y.a) (ha : y.a.ω = matrixSymbol G₀) (ω : Space Ω) :
    p.measureAt 1 0 ω - v.measureAt 1 0 ω = (cancelEntry p ω e₀ e₀).re := by
  let a := Reference.coefficient y.S 1 0
  have he : a*Reference.base y 0 = 1 := Reference.ratio_zero ha
  change a^2 * (⟪e₀,p.R ω e₀⟫_ℂ).re - a - (a^2 * (⟪e₀,v.R ω e₀⟫_ℂ).re - a) = _
  rw [sub_sub_sub_cancel_right,←mul_sub,←Complex.sub_re,←inner_sub_right,
    ←ContinuousLinearMap.sub_apply,constant_cancel p v hv ha,
    ←Complex.ofReal_pow,Complex.re_ofReal_mul,←mul_assoc,←mul_pow,he,one_pow,one_mul]

theorem constant_physical (hv : v.heat = y.a)
    {x : Trajectory.Body} (hx : ‖kinetic x‖ ≤ 1/8) (ha : y.a.ω = matrixSymbol (G x))
    (ω : Space Ω) :
    p.measureAt 1 0 ω - Alarm.Kernel.constant y.field ω = (cancelEntry p ω e₀ e₀).re := by
  rw [←measure_original v hx ha hv]
  have he : v.measureAt v.G 0 = v.measureAt 1 0 := by
    funext w
    rw [Reference.measureAt,Reference.measureAt,Reference.coefficient,Reference.coefficient,
      zero_symbol,zero_symbol]
  rw [he,constant_delta p v hv ha]


end Critical.Shield.Reset.Comparison
end
