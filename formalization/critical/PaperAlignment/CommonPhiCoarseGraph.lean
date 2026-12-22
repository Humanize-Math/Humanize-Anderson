import PaperAlignment.CommonPhiCoarseHeat

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiCoarseGraphFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)
local notation "mode" => torusOperatorMode 1
variable {κ C r t δ η : ℝ} {U : UnitTorusOperator}



open private Screen.parseval from Critical.GapSymbol
theorem twice_heat_close (ht : 0 < t) (v : UnitTorusDomain) :
    ‖(v:UnitTorusL2)-twiceHeat ht v‖ ≤ (t+t)*‖bareDomainOperator 1 v‖ := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow]
  refine hasSum_le (fun k => ?_) (Screen.parseval _)
    ((Screen.parseval _).mul_left ((t+t)^2))
  rw [map_sub,lp.coeFn_sub,Pi.sub_apply,twice_heat_repr,
    ← one_sub_mul,← Complex.ofReal_one,← Complex.ofReal_sub,bareDomainOperator_repr,
    norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,
    Real.norm_of_nonneg (massiveFrequency_pos zero_lt_one _).le,mul_pow,mul_pow,←mul_assoc,
    ←mul_pow (t+t)]
  have hp : 0 ≤ frequency k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (neg_nonpos.mpr (add_nonneg ht.le ht.le)) hp)
  rw [Real.norm_of_nonneg (sub_nonneg.mpr he)]
  refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sub_nonneg.mpr he) ?_ 2) (sq_nonneg _)
  rw [show massiveFrequency 1 k = 1+frequency k from rfl]
  linarith only [ht,Real.add_one_le_exp (-(t+t)*frequency k)]

end PhiPlane
end Critical.Shield.Prescribed
