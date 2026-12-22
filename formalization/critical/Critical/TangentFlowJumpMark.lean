import Critical.TangentFlowJumpIdentity


noncomputable section
namespace Critical.Tangent.Cubic
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance ovNextFlowJumpMarkFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

variable {U V M L : Ω → Op} {E F : Set Ω} {v : State}

/-! Each summand contains exactly one new insertion or its derivative.
The left row is transported by the adjoint, so this identity even
applies outside the almost-sure set of symmetric jets. -/

def pushed (a : RealAxis.HeatSymbol) (U : Ω → Op) (t : ℝ) (v : State)
    (M : Op) (z : Ω) (i : I) :=
  wave a U t z (green a (radiusTime t) (drive a v M t (analytic a U t z) i))

def markChange (a : RealAxis.HeatSymbol) (t : ℝ) (v : State)
    (U V M L : Ω → Op) (z : Ω) (i j : I) :=
  -⟪wave a V t z (e i),(V z - U z) (pushed a U t v (M z) z j)⟫_ℂ -
   ⟪pushed a V t v (L z).adjoint z i,(V z - U z) (wave a U t z (e j))⟫_ℂ -
   ⟪wave a V t z (e i),(L z - M z) (wave a U t z (e j))⟫_ℂ

theorem drive_across (a : RealAxis.HeatSymbol) (t : ℝ) (v : State) (U V M L : Op)
    (i j : I) :
    ⟪drive a v L.adjoint t V i,liftWave a t U (e j)⟫_ℂ -
      ⟪liftWave a t V (e i),drive a v M t U j⟫_ℂ =
    -⟪liftWave a t V (e i),(L-M) (liftWave a t U (e j))⟫_ℂ := by
  rw [drive,drive,inner_neg_right,inner_neg_left,inner_add_right,inner_add_left,
    gradient_symmetric,ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.sub_apply,inner_sub_right]
  abel

theorem Active.mark_change (h : Active a t U) (p : Active a t V) (z : Ω) (i j : I) :
    ⟪wave a V t z (e i),drive a v (L z) t (analytic a V t z) j⟫_ℂ -
    ⟪wave a U t z (e i),drive a v (M z) t (analytic a U t z) j⟫_ℂ =
    markChange a t v U V M L z i j := by
  unfold markChange pushed
  conv_rhs => rw [sub_eq_add_neg,sub_eq_add_neg,← h.wave_left p,← h.wave_right p]
  unfold wave
  rw [← drive_across,inner_sub_left,inner_sub_right]
  have he := drive_across a t v (analytic a V t z) (analytic a V t z) (L z) (L z) i j
  rw [sub_self,ContinuousLinearMap.zero_apply,inner_zero_right,neg_zero,sub_eq_zero] at he
  rw [he]
  abel

end Critical.Tangent.Cubic
