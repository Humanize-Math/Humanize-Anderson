import PaperAlignment.CommonPhiCoarseGreen
import PaperAlignment.CommonPhiLowPhysical
import Critical.AlarmMeanFrame

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCoarseHeatFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)
local notation "mode" => torusOperatorMode 1
variable {κ C r t δ η : ℝ} {U : UnitTorusOperator}



def twiceHeat (ht : 0 < t) : UnitTorusOperator :=
  torusFourierHeat t ht.le * torusFourierHeat t ht.le

theorem twice_heat_apply (ht : 0 < t) (v : UnitTorusL2) :
    twiceHeat ht v = torusFourierHeat (t+t) (add_nonneg ht.le ht.le) v :=
  torusFourierHeat_unit_add_apply ht.le ht.le _

theorem twice_heat_sym (ht : 0 < t) (u v : UnitTorusL2) :
    ⟪twiceHeat ht u,v⟫_ℂ = ⟪u,twiceHeat ht v⟫_ℂ := by
  rw [twice_heat_apply,twice_heat_apply,torusFourierHeat_inner_symmetric]

theorem twice_heat_shift (ht : 0 < t) (y : UnitTorus) (v : UnitTorusL2) :
    twiceHeat ht (torusTranslationIsometry y v) =
      torusTranslationIsometry y (twiceHeat ht v) := by
  rw [twice_heat_apply,twice_heat_apply]
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [torusFourierHeat_repr,Stay.repr_shift,Stay.repr_shift,torusFourierHeat_repr,mul_assoc]

theorem twice_heat_repr (ht : 0 < t) (v : UnitTorusL2) (k : Grid 4) :
    (torusOperatorFourierBasis 1).repr (twiceHeat ht v) k =
      (Real.exp (-(t+t)*frequency k):ℂ) * (torusOperatorFourierBasis 1).repr v k := by
  rw [twice_heat_apply,←Mass.coeff_eq,←Mass.coeff_eq,Mass.coeff_heat (add_pos ht ht)]

open private Screen.parseval from Critical.GapSymbol
theorem twice_heat_cost (a : RealAxis.HeatSymbol) (ht : 0 < t) (hu : t ≤ 1) (v : UnitTorusL2) :
    ‖twiceHeat ht v‖^2 ≤ Real.exp 2 ^ 2 * ‖Mass.heat a t v‖^2 := by
  refine hasSum_le (fun k => ?_) (Screen.parseval _)
    ((Screen.parseval _).mul_left (Real.exp 2 ^ 2))
  rw [twice_heat_repr,Mass.heat_repr a ht,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,Real.norm_of_nonneg (freeHeatSymbol_pos _ _).le,
    mul_pow,mul_pow,←mul_assoc,←mul_pow (Real.exp 2)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le ?_ 2) (sq_nonneg _)
  rw [freeHeatSymbol,←Real.exp_add,Real.exp_le_exp]
  have hh := a.upper k
  linarith only [hu,mul_le_mul_of_nonneg_left hh ht.le]

end PhiPlane
end Critical.Shield.Prescribed
