import Critical.TangentFlowRegular
import Critical.TangentThirdBridge
import Critical.ContactArcFlow

noncomputable section
namespace Critical.Shield.Method.Vary.Gauge.Shot
open PAM4D FixedMass MeasureTheory Modes Readout Seed Trajectory.FirstContact
open Tangent Tangent.Match Trajectory.Body TwoLoop.Physical Outer.Modulation
open Outer Outer.Start Outer.Residual Outer.Residual.ThirdLocal
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance thirdFlowContactInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
local notation "I" => PAM4D.Grid 4
variable {Z : Type} [MeasurableSpace Z] {δ : ℝ} (a : Contact Z δ)
local notation "e" => torusOperatorMode 1
local notation "H" => UnitTorusL2
local notation "Op" => UnitTorusOperator
variable {P : ProbabilityMeasure Z} {k : I} {C D r t : ℝ}
local notation "State" => Trajectory.Body
variable {Q : KineticMatrix}

theorem flow_active (hv : Measurable a.b.V) (hc : 0 ≤ C) (hV : ∀ z, ‖a.b.V z‖ ≤ C) :
    Cubic.Active a.a (-a.s) a.b.V := by
  refine ⟨hv,a.b.symm,fun z => ?_,?_⟩
  · rw [a.green_eq]
    exact (Shield.Alarm.Mass.frozen a.frozen_free (a.inverse z) (a.screened_add z)).1
  have hs := a.positive
  have hp := a.pos
  refine ⟨C+C*(a.S/δ)*C,by positivity,fun z => ?_⟩
  change ‖arcPotential a.a a.b (-a.s) z‖ ≤ _
  rw [a.arc_field]
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun u => a.field_bound hc hV u z)

theorem flow_wave (z : Z) (j : I) :
    (waveAt a z j : H) = Cubic.liftWave a.a (-a.s) (a.field z) (e j) := by
  rw [Cubic.liftWave,a.green_eq]
  rfl

theorem flow_read (E : Set Z) (M : Z → Op) (v : State) (i j : I) (z : Z) :
    (Cubic.readings a.a a.b.V v E M (-a.s) i j).tangent z =
      E.indicator (fun x => (a.base^2/(shortAt a i*shortAt a j)) •
        ⟪e i,sandwich a x v (M x) (e j)⟫_ℂ) z := by
  change ⟪Cubic.liftWave a.a (-a.s) (arcPotential a.a a.b (-a.s) z) (e i),
    E.indicator (fun x => Cubic.drive a.a v (M x) (-a.s)
      (arcPotential a.a a.b (-a.s) x) j) z⟫_ℂ = _
  rw [a.arc_field]
  by_cases hz : z ∈ E
  · rw [Set.indicator_of_mem hz,Set.indicator_of_mem hz,a.arc_field,Cubic.drive,
      inner_neg_right,inner_add_right,
      Cubic.gradient_action _ _ _ _ _ _ (flow_wave a z j),
      ← flow_wave,← flow_wave,remove_green,responsePair,Outer.Residual.variation,
      ← shifted_state,← shifted_state]
  rw [Set.indicator_of_not_mem hz,Set.indicator_of_not_mem hz,inner_zero_right]


end Critical.Shield.Method.Vary.Gauge.Shot
