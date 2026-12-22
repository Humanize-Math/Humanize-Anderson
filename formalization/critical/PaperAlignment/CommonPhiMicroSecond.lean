import PaperAlignment.CommonPhiMicroStep

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroSecondFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


variable {W : UnitTorusOperator}

theorem Coercive.second (h : Coercive A t δ) (hu : A u = e)
    (hx : (x:UnitTorusL2) = (c:ℂ) • e) (hf : ‖e‖ = 1) (ha : A x = e + W x) :
    δ*‖(u:UnitTorusL2)‖^2 ≤
      δ*c^2+(t+2*δ*c)*((⟪e,(u:UnitTorusL2)⟫_ℂ).re-c)+t*c^2*price W e := by
  have he : ‖(x:UnitTorusL2)-(u:UnitTorusL2)‖^2 =
      c^2 + ‖(u:UnitTorusL2)‖^2 - 2*c*(⟪e,(u:UnitTorusL2)⟫_ℂ).re := by
    rw [hx,norm_sub_sq (𝕜:=ℂ),inner_smul_left,Complex.conj_ofReal]
    change _ - 2*((c:ℂ)*⟪e,(u:UnitTorusL2)⟫_ℂ).re + _ = _
    rw [Complex.re_ofReal_mul,norm_smul,hf,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]
    ring
  have hh := h.trial hu hx hf ha
  rw [he] at hh
  linarith only [hh]

end Micro
end PhiPlane
end Critical.Shield.Prescribed
