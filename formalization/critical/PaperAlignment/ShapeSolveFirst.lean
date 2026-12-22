import Critical.TransitLevelFree
import Critical.TransitPulseResult
import Critical.TangentFlowPulseBoard

/-! Activation and admissibility of the initial heat observation. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance solveFirstOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option synthInstance.maxHeartbeats 120000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
local notation "Input" => ℝ × State × State
open MeanPath
variable {L R A M y : ℝ} {w u : Input} {s : Gauge W φ m B A} {j : ℕ}
open Tangent
namespace Gauge
local notation "ν₀" => (Seed.product P : Measure (ℕ → Ω))
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)

open VaryMatrix
open scoped ContinuousMap

open Tangent.Cylindrical

open Channel
open Tangent.Cylindrical.Local
open Tangent.Cylindrical.Local.Lattice
open scoped ScoreNoise
open Tangent.Radii
open Lifts (MatrixData)

variable {θ C : ℝ}

open Trajectory (direction)
namespace Board
variable {x : State}
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "rad" => Tangent.Radii.radius N A θ

theorem pulse_activation (d : Board s w N θ M) (hp : d.Pulses) {j : ℕ} (hj : j ≤ endIndex) :
    d.room.self_of_nhds.Activation (s.grid.firstFace (Real.log (rad j))) (Real.exp (-β*A)) := by
  intro l hl i
  exact (hp hj l hl i).trans (Real.exp_le_exp.mpr
    (by linarith only [mul_le_mul_of_nonneg_right d.small s.pos.le,s.pos]))

theorem free_safe (d : Board s (-A,x,0) N θ M) (hf : s.FreeLevel x) {j : ℕ}
    (hj : j ≤ endIndex) :
    (ν₀).real (d.room.self_of_nhds.safe (s.grid.firstFace (Real.log (rad j))))ᶜ ≤
      Real.exp (-(crudePrice m+2)*A) := by
  have he : Real.log (rad j) ≤ -β*A := (d.radius_upper hj).trans
    (by linarith only [mul_le_mul_of_nonneg_right d.small s.pos.le,s.pos])
  exact hf.rare (s.scheduled d.fit d.small hj) he _

theorem first_probe (d : Board s (-A,x,0) N θ M) (hf : s.FreeLevel x) (hp : d.Pulses) :
    let j := s.grid.firstFace (Real.log (rad 0))
    let h := d.room.self_of_nhds
    h.Activation j (Real.exp (-β*A)) ∧ (ν₀).real (h.safe j)ᶜ ≤ Real.exp (-100*A) := by
  have hh : 100 ≤ crudePrice m + 2 := by
    linarith only [crudePrice_history m,historyExponent_nonneg m]
  exact ⟨d.pulse_activation hp (Nat.zero_le _), (d.free_safe hf (Nat.zero_le _)).trans
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith only [hh]) s.pos.le))⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
end
