import Critical.TangentFlowJump


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowJumpIdentityFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)

open Shield.Alarm.Mass (green heat connector deriv_green heat_repr multiplier_sum)
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
local notation "e" => torusOperatorMode 1

open Shield.Method.Vary (kineticJet kineticJet_repr)
open Shield.Alarm.Mass (green_repr norm_heat heat_cont radius_deriv)
open Trajectory.Body (G kinetic cube)
local notation "State" => Trajectory.Body

variable {U V : Ω → Op}

def wave (a : RealAxis.HeatSymbol) (U : Ω → Op) (t : ℝ) (z : Ω) :=
  liftWave a t (analytic a U t z)

theorem Active.wave_resolves (h : Active a t U) (z : Ω) (f : H) :
    U z (wave a U t z f) = -(analytic a U t z f) := by
  have hh := congrArg (fun T => T f) (effective_resolves (h.inv z))
  change analytic a U t z f - -U z (green a (radiusTime t) (analytic a U t z f)) = -U z f at hh
  rw [wave,liftWave,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,map_add]
  rw [sub_neg_eq_add] at hh
  rw [← neg_neg (U z f),← hh]
  abel

theorem Active.sym (h : Active a t U) (z : Ω) (f g : H) :
    ⟪analytic a U t z f,g⟫_ℂ = ⟪f,analytic a U t z g⟫_ℂ :=
  h.regular.choose_spec.self_of_nhds.symmetric z f g

/-- Two-sided resolvent identity at a fixed heat time. -/
theorem Active.difference (h : Active a t U) (p : Active a t V) (z : Ω) (f g : H) :
    ⟪f,analytic a V t z g⟫_ℂ - ⟪f,analytic a U t z g⟫_ℂ =
      -⟪wave a V t z f,(V z - U z) (wave a U t z g)⟫_ℂ := by
  rw [ContinuousLinearMap.sub_apply,inner_sub_right,← p.symm,p.wave_resolves,h.wave_resolves,
    inner_neg_left,inner_neg_right]
  simp only [wave,liftWave,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,inner_add_right,inner_add_left]
  rw [p.sym,show ⟪green a (radiusTime t) (analytic a V t z f),analytic a U t z g⟫_ℂ =
      ⟪analytic a V t z f,green a (radiusTime t) (analytic a U t z g)⟫_ℂ
    from a.sym_short _ _ _]
  abel

theorem Active.wave_left (h : Active a t U) (p : Active a t V) (z : Ω) (f g : H) :
    ⟪wave a V t z f - wave a U t z f,g⟫_ℂ =
      -⟪wave a V t z f,(V z - U z) (wave a U t z (green a (radiusTime t) g))⟫_ℂ := by
  rw [← h.difference p]
  simp only [wave,liftWave,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,add_sub_add_left_eq_sub,inner_sub_left]
  have hg (x y : H) : ⟪green a (radiusTime t) x,y⟫_ℂ = ⟪x,green a (radiusTime t) y⟫_ℂ :=
    a.sym_short _ _ _
  rw [hg,hg,p.sym,h.sym]

theorem Active.wave_right (h : Active a t U) (p : Active a t V) (z : Ω) (f g : H) :
    ⟪f,wave a V t z g - wave a U t z g⟫_ℂ =
      -⟪wave a V t z (green a (radiusTime t) f),(V z - U z) (wave a U t z g)⟫_ℂ := by
  rw [← h.difference p]
  simp only [wave,liftWave,ContinuousLinearMap.add_apply,ContinuousLinearMap.one_apply,
    ContinuousLinearMap.mul_apply,add_sub_add_left_eq_sub,inner_sub_right]
  have hg (x y : H) : ⟪green a (radiusTime t) x,y⟫_ℂ = ⟪x,green a (radiusTime t) y⟫_ℂ :=
    a.sym_short _ _ _
  rw [hg,hg]

end Critical.Tangent.Cubic
