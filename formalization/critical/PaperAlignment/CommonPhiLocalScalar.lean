import PaperAlignment.CommonPhiInitialScalar

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLocalScalarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


theorem local_scalar {Q C D V X Y Z U F K : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (hD : 0 < D) (hU : 0 ≤ U)
    (ht' : t ≤ U*D) (hm : D*|c| ≤ C*Q)
    (hb : D^2 * X ≤ K*Q) (hx : 0 ≤ Y) (hs : Y ≤ 2*X + 4*F*(Z-c))
    (hf : D*|Z-c| ≤ Q) (hf' : D^2*(4*F)*(Z-c) ≤ Q)
    (hv : |V+t*Z| ≤ t*(t/δ*Y)) :
    |V| ≤ (U*(C+1)+U^2*(2*K+1)/δ)*Q := by
  have he : D*|Z| ≤ (C+1)*Q := by
    have hh := abs_sub (Z-c) (-c)
    rw [sub_neg_eq_add,sub_add_cancel,abs_neg] at hh
    linarith only [mul_le_mul_of_nonneg_left hh hD.le,hm,hf]
  have ha : t*|Z| ≤ U*(C+1)*Q := by
    refine (mul_le_mul_of_nonneg_right ht' (abs_nonneg _)).trans ?_
    rw [mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left he hU
  have hy : D^2 * Y ≤ (2*K+1)*Q := by
    linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg D),hb,hf']
  have hz : t*(t/δ*Y) ≤ U^2*(2*K+1)/δ * Q := by
    rw [div_mul_eq_mul_div,←mul_div_assoc,div_mul_eq_mul_div,div_le_div_iff_of_pos_right hd,
      ←mul_assoc,←sq]
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht.le ht' 2) hx).trans ?_
    rw [mul_pow,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (sq_nonneg _)
  have hi := abs_sub (V+t*Z) (t*Z)
  rw [add_sub_cancel_right,abs_mul,abs_of_pos ht] at hi
  linarith only [hi,hv,ha,hz]

end Micro
end PhiPlane
end Critical.Shield.Prescribed
