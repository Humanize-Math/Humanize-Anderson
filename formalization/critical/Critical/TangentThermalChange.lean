import Critical.TangentThermalSymbol
import Critical.AnnulusPointMove

noncomputable section
namespace Critical.Tangent.Reading
open PAM4D FixedMass MeasureTheory Modes Lifts Match TwoLoop.Physical TwoLoop.Return.Difference
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thermalChangePriceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

local notation "I" => Grid 4
variable {G : KineticMatrix} {t R : ℝ} {f : I → ℝ}


local notation "Op" => UnitTorusOperator
variable {T : Op}


open Trajectory.FirstContact RealAxis
variable {Y : Type} [MeasurableSpace Y] {β : ℝ} (a b : Contact Y β)
local notation "H" => UnitTorusL2



theorem change_thermal (h : a.a = b.a) (hG : matrixCube G (1/8))
    (ha : a.a.ω = matrixSymbol G) (ht : a.S ≤ 1) {U : Op} {g : I → ℝ}
    (hf : f = released G b.S T) (hg : g = released G a.S U)
    (hv : Fourth.Thermal.Estimate a.S (g-f) R)
    (x : UnitTorus × UnitTorus) :
    ‖report a.positive (projected U - carry a b (projected T)) x‖ ≤
      charge * (|a.S*(g 0-f 0)| + ‖project (g-f)‖ + Fourth.Thermal.limit a.S a.S (g-f)) := by
  refine report_thermal hG a.positive ht hv ?_ x
  intro u k
  rw [ContinuousLinearMap.sub_apply,map_sub,lp.coeFn_sub,Pi.sub_apply,carry_projected a b h hG ha hf,
    projected,torusFourierMultiplier_repr]
  have he : dressed G a.S g k = raw U k := by rw [hg,cancel hG a.positive]
  rw [← he]
  unfold dressed
  rw [Pi.sub_apply]
  push_cast
  ring

end Critical.Tangent.Reading

