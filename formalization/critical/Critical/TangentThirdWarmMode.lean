import Critical.TangentThirdWarmSlot
import Critical.TangentThirdWarmWeight
import Critical.TangentThirdResonance
import FixedMass.PhysicalHeatModePairing


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmModeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

namespace Warm
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

def leg (s : ℝ) (k : I) := Real.exp (-(s/32)*frequency k)

theorem leg_pos (s : ℝ) (k : I) : 0 < leg s k := Real.exp_pos _
theorem zero (s : ℝ) : leg s 0 = 1 := by
  simp [leg,frequency,squareSum,periodicFrequency,gridPoint]

theorem leg_symbol (s : ℝ) (k : I) : torusHeatSymbol 1 (s/32) k = (leg s k:ℂ) := by
  rw [torusHeatSymbol,leg,neg_mul,Complex.ofReal_exp,Complex.ofReal_neg]
  rfl

theorem refund (s : ℝ) (k : I) :
    (leg s k)^2 * warmWeight s k = s*(1+s*frequency k) := by
  rw [leg,warmWeight,mul_left_comm,← Real.exp_nat_mul,← Real.exp_add]
  push_cast
  rw [show 2*(-(s/32)*frequency k)+s/16*frequency k = 0 by ring,Real.exp_zero,mul_one]

def slots (s : ℝ) (V : Channels Ω) : Channels Ω :=
  fun i j => scale ((leg s i:ℂ)*leg s j) (V i j)

theorem coeff {s : ℝ} (hs : 0 < s) (V : Op) (i j : I) :
    ((leg s i:ℂ)*leg s j)*⟪e i,V (e j)⟫_ℂ =
    ∫ z, (conj (torusOperatorModeFn 1 i z.1) * torusOperatorModeFn 1 j z.2) *
      physicalHeatSmoothedKernel (show 0 < s/32 by positivity) V z
        ∂(volume : Measure UnitTorus).prod volume := by
  rw [integral_physicalHeatSmoothedKernel_modePairing,leg_symbol,leg_symbol,
    Complex.conj_ofReal,torusOperatorKernelCoeff]

variable (μ) (s : ℝ) (V : Channels Ω) (k l : I)

omit [MeasurableSpace Ω] in
theorem origin : slots s V 0 0 = V 0 0 := by simp [slots,scale,zero]

theorem one_four :
    fourthRoute μ (slots s V) k l =
      ((leg s k:ℂ)^2*(leg s l:ℂ)^2)*fourthRoute μ V k l := by
  simp only [fourthRoute,slots,marked_four,zero,Complex.ofReal_one]
  ring

theorem one_split :
    splitRoute μ (slots s V) k l =
      ((leg s k:ℂ)^2*(leg s l:ℂ)^2)*splitRoute μ V k l := by
  rw [splitRoute,one_four,splitRoute]
  simp only [thirdSource,slots,marked_source,zero,Complex.ofReal_one]
  ring

theorem one_third : third μ (slots s V) k = (leg s k:ℂ)^2 * third μ V k := by
  simp only [third,slots,marked_three,zero,Complex.ofReal_one]
  ring

theorem one_pair : variance μ (slots s V) = variance μ V := by rw [variance,origin,variance]

end Warm

end Critical.Tangent.Cubic
