import PaperAlignment.CommonPhiMicroEnergy

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLowSolveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


variable {s : ℝ} {a : RealAxis.HeatSymbol}

/-- Normalize the departure of the response from the free solution by
the zero-frequency free Green coefficient. -/
def correctionVector (u x : UnitTorusDomain) (c : ℝ) : UnitTorusDomain :=
  ((c⁻¹:ℝ):ℂ) • (u-x)

theorem correction_coe (hx : (x:UnitTorusL2) = (c:ℂ) • e) (hc : 0 < c) :
    (correctionVector u x c:UnitTorusL2) = ((c⁻¹:ℝ):ℂ) • (u:UnitTorusL2) - e := by
  rw [correctionVector,Submodule.coe_smul_of_tower,Submodule.coe_sub,hx,
    smul_sub,smul_smul,←Complex.ofReal_mul,inv_mul_cancel₀ hc.ne',Complex.ofReal_one,one_smul]

theorem correction_solution (hx : (x:UnitTorusL2) = (c:ℂ) • e) (hc : 0 < c)
    (hu : A u = e) (ha : A x = e + V x) :
    A (correctionVector u x c) = -(V e) := by
  rw [correctionVector,map_smul,map_sub,hu,ha,sub_add_cancel_left,hx,map_smul,smul_neg,
    smul_smul,←Complex.ofReal_mul,inv_mul_cancel₀ hc.ne',Complex.ofReal_one,one_smul]

theorem correction_scalar (h : Coercive A t δ)
    (hx : (x:UnitTorusL2) = (c:ℂ) • e) (hc : 0 < c)
    (hu : A u = e) (ha : A x = e + V x) (he : ‖e‖ = 1) :
    (⟪-(V e),(correctionVector u x c:UnitTorusL2)⟫_ℂ).re =
      ((⟪e,(u:UnitTorusL2)⟫_ℂ).re - c)/c^2 + price V e := by
  have hh : (⟪A x,(u:UnitTorusL2)⟫_ℂ).re = c := by
    rw [h.symmetric,hu,hx,inner_smul_left,Complex.conj_ofReal,inner_self_eq_norm_sq_to_K,he]
    simp
  rw [ha,hx,map_smul,inner_add_left,Complex.add_re,inner_smul_left,
    Complex.conj_ofReal,Complex.re_ofReal_mul] at hh
  rw [correction_coe hx hc,inner_neg_left,inner_sub_right,inner_smul_right,
    Complex.neg_re,Complex.sub_re,Complex.re_ofReal_mul,price]
  have hz := congrArg (fun y : ℝ => y*c) hh
  dsimp only at hz
  field_simp
  <;> linarith only [hz,hh]

end Micro
end PhiPlane
end Critical.Shield.Prescribed
