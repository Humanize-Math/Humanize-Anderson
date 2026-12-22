import Critical.TangentThirdAlgebra
import Critical.AlarmMassSpectrum


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowWarmSlotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

/-! Each physical leg is multiplied by its own homogeneous heat
factor. Scalar multilinearity is used before the absolute estimates. -/
namespace Warm
variable (μ) (a b c d : ℂ) (X Y Z W : Random Ω)

def scale (a : ℂ) (X : Slot Ω) : Slot Ω := ⟨a • X.value,a • X.tangent⟩

omit [MeasurableSpace Ω] in
theorem times : (a • X)*(b • Y) = (a*b) • (X*Y) := by
  ext1 z
  simp only [Pi.mul_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem mean : avg μ (a • X) = a*avg μ X := by
  simp only [avg,Pi.smul_apply,smul_eq_mul,integral_const_mul]

theorem two : pair μ (a • X) (b • Y) = a*b*pair μ X Y := by
  simp only [pair,times,mean]
  ring

theorem three : triple μ (a • X) (b • Y) (c • Z) = a*b*c*triple μ X Y Z := by
  simp only [triple,times,mean]
  ring

theorem four : fourth μ (a • X) (b • Y) (c • Z) (d • W) = a*b*c*d*fourth μ X Y Z W := by
  simp only [fourth,times,mean]
  ring

variable (R S T U : Slot Ω)

theorem marked_two :
    d2 μ (scale a R) (scale b S) = a*b*d2 μ R S := by
  simp only [d2,scale,two,mul_add]

theorem marked_three :
    d3 μ (scale a R) (scale b S) (scale c T) = a*b*c*d3 μ R S T := by
  simp only [d3,scale,three,mul_add]

theorem marked_four :
    d4 μ (scale a R) (scale b S) (scale c T) (scale d U) = a*b*c*d*d4 μ R S T U := by
  simp only [d4,scale,four,mul_add]

theorem marked_source :
    source3 μ (scale a R) (scale b S) (scale c T) (scale d U) =
      a*b*c*d*source3 μ R S T U := by
  simp only [source3,scale,times,three,mul_add]
  ring

end Warm

end Critical.Tangent.Cubic
