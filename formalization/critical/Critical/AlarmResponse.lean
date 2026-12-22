import Critical.AlarmTensor
import FixedMass.PhysicalHeatDomainApproximation

/-! Algebra of the screened response at a fixed realization. The local
comparison involves only one application of the change in potential
between the two distorted heat vectors. -/
noncomputable section
namespace Critical.Shield.Alarm
open FixedMass PAM4D MeasureTheory ProbabilityTheory Filter Set Function
open scoped FixedMass InnerProductSpace ContinuousMap Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 960000
set_option maxRecDepth 2200

open Readout Modes

structure Medium (a : RealAxis.HeatSymbol) (d : Kinetic) (s δ : ℝ) where
  U : UnitTorusOperator
  symm : ∀ x y, ⟪U x,y⟫_ℂ = ⟪x,U y⟫_ℂ
  step : Stage a (d.D + U.toLinearMap.comp UnitTorusDomain.subtype) s δ

def diagonal (a : RealAxis.HeatSymbol) (d : Kinetic) (s : ℝ) (u : UnitTorusDomain) :=
  d.D u + Screen.corr a s (u:UnitTorusL2)

namespace Medium
variable {a : RealAxis.HeatSymbol} {d : Kinetic} {s δ t : ℝ} (p q : Medium a d s δ)

def effective : UnitTorusOperator := -p.U + p.U * p.step.R * p.U

def state (x : UnitTorusL2) := x - p.step.R (p.U x)

theorem R_symm (x y : UnitTorusL2) :
    ⟪p.step.R x,y⟫_ℂ = ⟪x,p.step.R y⟫_ℂ := by
  let u : UnitTorusDomain := ⟨p.step.R x,p.step.eqn.inDomain _⟩
  let v : UnitTorusDomain := ⟨p.step.R y,p.step.eqn.inDomain _⟩
  have he := Local.op_symm a s p.step.symm u v
  rw [show Local.op a _ s u = x from p.step.eqn.apply_inverse _,
    show Local.op a _ s v = y from p.step.eqn.apply_inverse _] at he
  exact he.symm

theorem R_norm (hd : 0 < δ) : ‖p.step.R‖ ≤ s/δ := by
  have hc : Coercive (Local.op a (d.D + p.U.toLinearMap.comp UnitTorusDomain.subtype) s)
      (s/δ) 0 := by
    intro u
    rw [zero_mul,add_zero]
    have hh := p.step.lower u
    rw [level_eq,Screen.mass] at hh
    rw [div_mul_eq_mul_div,div_le_iff₀ p.step.pos] at hh
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    linarith only [hh]
  simpa only [abs_of_pos (div_pos p.step.pos hd),abs_zero,add_zero] using hc.estimate p.step.eqn

theorem symm_eff (x y : UnitTorusL2) :
    ⟪p.effective x,y⟫_ℂ = ⟪x,p.effective y⟫_ℂ := by
  simp only [effective,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,inner_add_left,inner_add_right,inner_neg_left,
    inner_neg_right,p.symm,p.R_symm]

theorem act (x : UnitTorusL2) : p.effective x = -p.U (p.state x) := by
  simp only [effective,ContinuousLinearMap.add_apply,ContinuousLinearMap.neg_apply,
    ContinuousLinearMap.mul_apply,state,map_sub]
  abel

theorem solve (u : UnitTorusDomain) :
    p.state u = p.step.R (diagonal a d s u) := by
  have he := p.step.eqn.inverse_apply u
  rw [Local.op_apply] at he
  change p.step.R (d.D u + p.U u + Screen.corr a s u) = (u:UnitTorusL2) at he
  rw [add_right_comm, map_add] at he
  exact sub_eq_of_eq_add he.symm

theorem formula (u v : UnitTorusDomain) :
    ⟪(u:UnitTorusL2),p.effective v⟫_ℂ =
      ⟪p.state u - (u:UnitTorusL2),diagonal a d s v⟫_ℂ := by
  rw [p.act,p.solve v,inner_neg_right,← p.symm,← p.R_symm]
  simp only [state,sub_right_comm,sub_self,zero_sub,inner_neg_left]

theorem perturb (u : UnitTorusDomain) :
    p.state u = q.state u - q.step.R ((p.U-q.U) (p.state u)) := by
  let x := diagonal a d s u
  let v : UnitTorusDomain := ⟨p.step.R x,p.step.eqn.inDomain x⟩
  have he : Local.op a (d.D + p.U.toLinearMap.comp UnitTorusDomain.subtype) s v = x :=
    p.step.eqn.apply_inverse _
  rw [Local.op_apply] at he
  change d.D v + p.U v + Screen.corr a s v = x at he
  have he' : Local.op a (d.D + q.U.toLinearMap.comp UnitTorusDomain.subtype) s v =
      x - (p.U-q.U) v := by
    rw [Local.op_apply,ContinuousLinearMap.sub_apply,← he]
    change d.D v + q.U v + Screen.corr a s v = _
    abel
  have H := q.step.eqn.inverse_apply v
  rw [he', map_sub] at H
  rw [p.solve,q.solve]
  exact H.symm

theorem difference (u : UnitTorusDomain) (y : UnitTorusL2) :
    ⟪(u:UnitTorusL2),p.effective y⟫_ℂ - ⟪(u:UnitTorusL2),q.effective y⟫_ℂ =
      -⟪(p.U-q.U) (p.state u),q.state y⟫_ℂ := by
  have he : q.state u = p.state u + q.step.R ((p.U-q.U) (p.state u)) :=
    (eq_sub_iff_add_eq.mp (p.perturb q u)).symm
  rw [← p.symm_eff,← q.symm_eff,p.act,q.act,he,map_add,inner_neg_left,inner_neg_left,
    inner_add_left,q.symm (q.step.R _),q.R_symm]
  rw [show q.state y = y - q.step.R (q.U y) by rfl,inner_sub_right,ContinuousLinearMap.sub_apply,inner_sub_left,inner_sub_left]
  abel

end Medium
end Critical.Shield.Alarm
