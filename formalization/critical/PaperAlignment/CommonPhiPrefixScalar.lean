import PaperAlignment.CommonPhiInitialScalar

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiPrefixScalarFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


theorem prefix_scalar {ε Q C D V X : ℝ} (ht : 0 < t) (hd : 0 < δ)
    (he : 0 < ε) (hq : 0 ≤ Q) (hc : 0 ≤ C) (ht' : t ≤ ε^2)
    (hm : |c| ≤ C*Q*(ε⁻¹)^2) (hb : t*|c| ≤ 1) (hx : 0 ≤ X)
    (hs : X ≤ Q*(D/ε^2)^2+c^2) (hp : M ≤ Q)
    (hv : |V+t*c| ≤ t*(t/δ*X)+M) :
    |V| ≤ (C+(D^2+C)/δ+1)*Q := by
  let W := t*(t/δ*X)+t*|c|
  have hw : |W+t*(-|c|)| ≤ t*(t/δ*X) := by
    unfold W
    rw [mul_neg,add_neg_cancel_right,abs_of_nonneg (by positivity)]
  have hw' := initial_scalar (D:=D) (X:=X) ht hd he hq hc ht' (c:=-|c|)
    (by rwa [abs_neg,abs_abs]) (by rwa [abs_neg,abs_abs]) (by rwa [neg_sq,sq_abs]) hw
  have hh := abs_sub (V+t*c) (t*c)
  rw [add_sub_cancel_right,abs_mul,abs_of_pos ht] at hh
  have ha := (le_abs_self W).trans hw'
  unfold W at ha
  linarith only [hh,hp,ha,hv]

end Micro
end PhiPlane
end Critical.Shield.Prescribed
