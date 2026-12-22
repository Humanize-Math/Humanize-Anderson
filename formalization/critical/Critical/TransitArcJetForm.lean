import Critical.MeterAffine
import Critical.RingsShape

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body Collar
open scoped FixedMass NNReal InnerProductSpace ComplexConjugate ContDiff
local instance arcKineticFormInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
local notation "State" => Trajectory.Body
local notation "H" => UnitTorusL2
local notation "D₀" => UnitTorusDomain

namespace Gauge
namespace JetCut

private theorem complex_entry (x y : ℂ) (r s : ℝ) :
    ⟪(Complex.I * (r:ℂ)) * x,(Complex.I * (s:ℂ)) * y⟫_ℂ =
      (r:ℂ)*s*⟪x,y⟫_ℂ := by
  change ⟪(Complex.I * (r:ℂ)) • x,(Complex.I * (s:ℂ)) • y⟫_ℂ = _
  rw [inner_smul_left,inner_smul_right,← mul_assoc,map_mul,Complex.conj_I,
    Complex.conj_ofReal,show -Complex.I*(r:ℂ)*(Complex.I*(s:ℂ)) = (r:ℂ)*(s:ℂ) by
      rw [show -Complex.I*(r:ℂ)*(Complex.I*(s:ℂ)) = -Complex.I^2*(r:ℂ)*(s:ℂ) by ring,
        Complex.I_sq,neg_neg,one_mul]]

private theorem complex_pair (u v : UnitTorusL2) :
    HasSum (fun k : Grid 4 => ⟪(torusOperatorFourierBasis 1).repr u k,
      (torusOperatorFourierBasis 1).repr v k⟫_ℂ) ⟪u,v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  rw [← e.inner_map_map u v]
  exact lp.hasSum_inner _ _

theorem kinetic_cross (x : State) (u v : D₀) :
    ⟪kineticJet x u,(v:H)⟫_ℂ = ∑ i, ∑ j, ((G x i j - (1:KineticMatrix) i j : ℝ):ℂ) *
      ⟪unitDomainDerivative i u,unitDomainDerivative j v⟫_ℂ := by
  let e := (torusOperatorFourierBasis 1).repr
  let M := G x - 1
  have hg : HasSum (fun k : Grid 4 => ∑ i, ∑ j, (M i j:ℂ) *
      ⟪e (unitDomainDerivative i u) k,e (unitDomainDerivative j v) k⟫_ℂ)
      (∑ i, ∑ j, (M i j:ℂ) * ⟪unitDomainDerivative i u,unitDomainDerivative j v⟫_ℂ) :=
    hasSum_sum (fun i _ => hasSum_sum (fun j _ => (complex_pair _ _).mul_left (M i j:ℂ)))
  apply (complex_pair (kineticJet x u) v).unique
  apply hg.congr_fun
  intro k
  dsimp only [e]
  simp only [kineticJet_repr,unitDomainDerivative_repr,complex_entry]
  let a := (torusOperatorFourierBasis 1).repr (u:H) k
  let b := (torusOperatorFourierBasis 1).repr (v:H) k
  change ⟪((matrixSymbol (G x) k - matrixSymbol 1 k:ℝ):ℂ) • a,b⟫_ℂ = _
  rw [inner_smul_left,Complex.conj_ofReal,matrixSymbol,matrixSymbol,matrixForm,matrixForm,
    add_sub_add_left_eq_sub]
  simp only [M,Matrix.sub_apply,Complex.ofReal_sub,Complex.ofReal_sum,Complex.ofReal_mul,
    sub_mul,Finset.sum_mul,mul_assoc,Finset.sum_sub_distrib]
  rfl

theorem kinetic_symm (x : State) (u v : D₀) :
    ⟪kineticJet x u,(v:H)⟫_ℂ = ⟪(u:H),kineticJet x v⟫_ℂ := by
  apply (complex_pair (kineticJet x u) v).unique
  apply (complex_pair u (kineticJet x v)).congr_fun
  intro k
  simp only [kineticJet_repr,← smul_eq_mul,inner_smul_left,inner_smul_right,
    Complex.conj_ofReal]

end JetCut
end Gauge
end Critical.Shield.Method.Vary
