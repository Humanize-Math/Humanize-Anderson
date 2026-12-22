import Critical.ShortSpatialLaw

/-! A continuous representative of the quarter heat, and the kernel
of the localized potential used in the Schur estimate. -/
noncomputable section
namespace Critical.ShortTest.ShortAt
open PAM4D FixedMass MeasureTheory Modes Readout Shield.Alarm Filter HeatVectors
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w) (z : Record.Box)

def sensor (x : UnitTorus) :=
  tailHeat w z (heatStep hw (physicalHeatVector (smoothing_pos hw) x))

theorem sensor_cont : Continuous (sensor hw z) :=
  (tailHeat w z).continuous.comp ((heatStep hw).continuous.comp
    (continuous_physicalHeatVector _))

theorem sensor_ae (f : UnitTorusL2) :
    ∀ᵐ x ∂(volume : Measure UnitTorus), quarter w z f x = ⟪sensor hw z x,f⟫_ℂ := by
  rw [← heatStep_twice hw z f]
  filter_upwards [physicalHeat_apply_eventuallyEq_inner (smoothing_pos hw)
    (heatStep hw (tailHeat w z f))] with x hx
  rw [sensor,tailHeat_symm,heatStep,torusFourierHeat_inner_symmetric]
  exact hx

def smoothKernel (V : UnitTorusOperator) (p : Ends) :=
  ⟪sensor hw z p.1,V (sensor hw z p.2)⟫_ℂ

theorem smooth_cont (V : UnitTorusOperator) : Continuous (smoothKernel hw z V) :=
  ((sensor_cont hw z).comp continuous_fst).inner
    (V.continuous.comp ((sensor_cont hw z).comp continuous_snd))

theorem sensor_pair (u f : UnitTorusL2) :
    ⟪u,quarter w z f⟫_ℂ = ∫ y, ⟪u,sensor hw z y⟫_ℂ * f y := by
  rw [← ContinuousLinearMap.adjoint_inner_left,quarter_adjoint,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [sensor_ae hw z u] with y hy
  rw [hy,RCLike.inner_apply,← inner_conj_symm (𝕜 := ℂ) u (sensor hw z y)]
  exact mul_comm _ _

theorem smooth_apply (V : UnitTorusOperator) (f : UnitTorusL2) :
    ∀ᵐ x ∂(volume : Measure UnitTorus),
      (quarter w z * V * quarter w z) f x = ∫ y, smoothKernel hw z V (x,y) * f y := by
  filter_upwards [sensor_ae hw z (V (quarter w z f))] with x hx
  rw [ContinuousLinearMap.mul_apply,ContinuousLinearMap.mul_apply,hx,
    ← ContinuousLinearMap.adjoint_inner_left,sensor_pair hw z]
  simp only [ContinuousLinearMap.adjoint_inner_left,smoothKernel]

end Critical.ShortTest.ShortAt
