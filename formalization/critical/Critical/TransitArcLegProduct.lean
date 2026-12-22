import Critical.TransitArcLegTiltIntegral

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 260000
local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2
local instance arcLegProductSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 :=
  separableSpace_unitTorusL2
local instance arcLegProductFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance arcLegProductProb : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩

open Shield Shield.Alarm Shield.Alarm.Mass Seed ProbabilityTheory
local notation "ν₁" => (volume : Measure UnitTorus)
variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {t w A B K D κ R r : ℝ} {b : Seed.Cover w} {x y : UnitTorus} {u v : E₀}
  {M : Op}


variable {f : Grid 4 → ℝ} {a : Coordinates.Kinetic}

theorem leg_heat_product (hr : 0 < r) (V U : Op) (p q : UnitTorus) :
    physicalHeatSmoothedKernel hr (V * padded hr 1 * U) (p,q) =
      ∫ z, physicalHeatSmoothedKernel hr V (p,z)*physicalHeatSmoothedKernel hr U (z,q) := by
  let g := U (physicalHeatVector hr q)
  let H : Op := torusFourierHeat r hr.le
  change ⟪physicalHeatVector hr p,V (H (H g))⟫_ℂ = _
  rw [← physicalHeatSmoothedKernel_integral_apply hr V (H g) p]
  apply integral_congr_ae
  filter_upwards [physicalHeat_apply_eventuallyEq_inner hr g] with z hz
  rw [hz]
  rfl

theorem stripValue_factor (ht : 0 < t) (ha : ‖a‖ ≤ 1/8) (hr : 0 < t/512) :
    screen t a = padded hr 1 * harmonics (stripValue t a) ∧
    screen t a = harmonics (stripValue t a) * padded hr 1 := by
  have he (k : Grid 4) :
      (Real.exp (-stripRate flatLeg t k):ℂ) * (Real.exp (-stripRate flatLeg t k):ℂ) *
        (stripValue t a k:ℂ) = refShift t a k := by
    rw [stripValue,Complex.ofReal_mul,mul_left_comm _ (refShift t a k:ℂ),
      ← Complex.ofReal_mul,← Complex.ofReal_mul,← Real.exp_add,← Real.exp_add]
    rw [show -stripRate flatLeg t k + -stripRate flatLeg t k + 2*stripRate flatLeg t k = 0 by ring,
      Real.exp_zero,Complex.ofReal_one,mul_one]
  rw [padded,flat_heat ht hr |>.symm,mul_one]
  constructor <;> apply ContinuousLinearMap.ext <;> intro u <;>
    apply (torusOperatorFourierBasis 1).repr.injective <;> ext k
  · rw [screen,harmonics_repr (shift_sum ht ha),ContinuousLinearMap.mul_apply,
      ContinuousLinearMap.mul_apply,strip_repr flatLeg ht,strip_repr flatLeg ht,
      harmonics_repr (stripValue_sum ht ha),← he k]
    ring
  rw [screen,harmonics_repr (shift_sum ht ha),ContinuousLinearMap.mul_apply,
    ContinuousLinearMap.mul_apply,harmonics_repr (stripValue_sum ht ha),
    strip_repr flatLeg ht,strip_repr flatLeg ht,← he k]
  ring

end Critical.LinearFlow.Meter
