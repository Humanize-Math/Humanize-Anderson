import PaperAlignment.CommonPhiInitialCorrection

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiInitialScalarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


/-- The order-q estimate uses only the second moment and the physical
mass box. The heat radius may be anywhere on the initial arc. -/
theorem initial_scalar {ε Q C D V X : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (he : 0 < ε) (hq : 0 ≤ Q) (hc : 0 ≤ C) (ht' : t ≤ ε^2)
    (hm : |c| ≤ C*Q*(ε⁻¹)^2) (hb : t*|c| ≤ 1)
    (hs : X ≤ Q*(D/ε^2)^2+c^2)
    (hv : |V+t*c| ≤ t*(t/δ*X)) :
    |V| ≤ (C+(D^2+C)/δ)*Q := by
  have hh : t*|c| ≤ C*Q := by
    refine (mul_le_mul_of_nonneg_left hm ht.le).trans ?_
    rw [mul_left_comm,inv_pow,←div_eq_mul_inv]
    exact mul_le_of_le_one_right (mul_nonneg hc hq) (div_le_one_of_le₀ ht' (sq_nonneg ε))
  have hz : t^2*c^2 ≤ C*Q := by
    rw [←sq_abs c,←mul_pow]
    rw [sq]
    exact (mul_le_of_le_one_right (mul_nonneg ht.le (abs_nonneg _)) hb).trans hh
  have hx : t^2*(Q*(D/ε^2)^2) ≤ D^2*Q := by
    rw [mul_left_comm,←mul_pow,←mul_div_assoc,mul_comm t, mul_div_assoc]
    have hu : t/ε^2 ≤ 1 := div_le_one_of_le₀ ht' (sq_nonneg _)
    have h1 : (t/ε^2)^2 ≤ t/ε^2 := by
      rw [sq]
      exact mul_le_of_le_one_right (div_nonneg ht.le (sq_nonneg ε)) hu
    rw [mul_pow,mul_comm (D^2) Q]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (sq_nonneg _) (h1.trans hu)) hq
  have hp : |V+t*c| ≤ (D^2+C)/δ * Q := by
    refine hv.trans ?_
    rw [div_mul_eq_mul_div,←mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd]
    have h₀ := mul_le_mul_of_nonneg_left hs (sq_nonneg t)
    linarith only [hx,hz,h₀]
  have hi := abs_sub (V+t*c) (t*c)
  rw [add_sub_cancel_right,abs_mul,abs_of_pos ht] at hi
  linarith only [hi,hp,hh]

end Micro
end PhiPlane
end Critical.Shield.Prescribed
