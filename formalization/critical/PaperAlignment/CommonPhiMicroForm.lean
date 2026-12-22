import PaperAlignment.CommonPhiConeField

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiMicroFormFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


def diag (A : Hamiltonian) (x : UnitTorusDomain) :=
  (⟪A x,(x:UnitTorusL2)⟫_ℂ).re

def price (P : UnitTorusOperator) (f : UnitTorusL2) := (⟪P f,f⟫_ℂ).re

structure Coercive (A : Hamiltonian) (t δ : ℝ) : Prop where
  positive : 0 < t
  symmetric : ∀ x y : UnitTorusDomain, ⟪A x,(y:UnitTorusL2)⟫_ℂ = ⟪(x:UnitTorusL2),A y⟫_ℂ
  lower : ∀ x : UnitTorusDomain, δ*‖(x:UnitTorusL2)‖^2 ≤ t * diag A x

structure Added (P : UnitTorusOperator) (t M : ℝ) : Prop where
  positive : ∀ y, 0 ≤ price P y
  upper : ∀ y, t * price P y ≤ M * ‖y‖^2

theorem Coercive.residual (h : Coercive A t δ) (hu : A u = e) (v : UnitTorusDomain) :
    δ*‖(v:UnitTorusL2)-(u:UnitTorusL2)‖^2 ≤
      t * (diag A v - 2*(⟪e,(v:UnitTorusL2)⟫_ℂ).re + (⟪e,(u:UnitTorusL2)⟫_ℂ).re) := by
  refine (h.lower (v-u)).trans_eq ?_
  unfold diag
  have he : (⟪A v,(u:UnitTorusL2)⟫_ℂ).re = (⟪e,(v:UnitTorusL2)⟫_ℂ).re := by
    rw [h.symmetric,hu,←inner_conj_symm e (v:UnitTorusL2),Complex.conj_re]
  rw [map_sub,Submodule.coe_sub,inner_sub_left,inner_sub_right,inner_sub_right,
    Complex.sub_re,Complex.sub_re,Complex.sub_re,he,hu]
  ring

theorem Coercive.jump (h : Coercive A t δ) (hu : A u = e)
    (hv : A v + P (v:UnitTorusL2) = e) :
    δ*‖(v:UnitTorusL2)-(u:UnitTorusL2)‖^2 + t*price P v ≤
      t*((⟪e,(u:UnitTorusL2)⟫_ℂ).re - (⟪e,(v:UnitTorusL2)⟫_ℂ).re) := by
  have he : diag A v + price P v = (⟪e,(v:UnitTorusL2)⟫_ℂ).re := by
    unfold diag price
    rw [← Complex.add_re,← inner_add_left,hv]
  have he₁ := congrArg (fun r : ℝ => t*r) he
  dsimp only at he₁
  linarith only [h.residual hu v,he₁]

theorem price_smul (c : ℝ) (P : UnitTorusOperator) (e : UnitTorusL2) :
    price P ((c:ℂ) • e) = c^2 * price P e := by
  rw [price,map_smul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal,Complex.re_ofReal_mul,Complex.re_ofReal_mul,price]
  ring

theorem Added.shift (h : Added P t M) (f g : UnitTorusL2) :
    price P f ≤ 2*price P g + 2*price P (f-g) := by
  have hp := h.positive (f-(g+g))
  unfold price at hp ⊢
  simp only [map_add,map_sub,inner_sub_left,inner_add_left,inner_sub_right,inner_add_right,
    Complex.add_re,Complex.sub_re] at hp ⊢
  linarith only [hp]

end Micro
end PhiPlane
end Critical.Shield.Prescribed
