import Critical.AnnulusFreeCompensation
import Critical.AnnulusFreeCellsPrice

/-! Reconstruction of the two centered physical coefficients from uncut cells. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance whirlDirectionMapFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "r₀" => Tangent.Radii.radius N A θ 0
local notation "h₀" => d.room.self_of_nhds
local notation "TangentV" => Tangent.Match.Velocity MatrixData


open Tangent.Match


local notation "rad" => Tangent.Radii.radius N A θ
open TwoLoop.Return.Difference
local notation "table₀" => s.table d.fit d.small d.room
local notation "load₀" => d.physicalReadings
variable {g H : ℝ} {X : TangentV}


open scoped ENNReal



local notation "Op" => UnitTorusOperator
local notation "PT" => UnitTorus × UnitTorus


variable {k : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)




local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)



open FreeSum LinearFlow TwoLoop.Physical
open scoped Classical

def rowBackground (hj : j ≤ endIndex) (z : ℕ → Ω) : Op := -(d.site hj).field z

def rowDirection (hj : j ≤ endIndex) (X : TangentV) (z : ℕ → Ω) : Op :=
  let p := s.scheduled d.fit d.small hj
  let Z := fun t => p.forwardMap (h₀) (r₀) t X
  let E := (h₀).safe (level s N θ j)
  E.indicator Z z - (∫ t in E, Z t ∂ν₀) +
    rowArm (d.site hj) z (d.U hj X (level s N θ j) z)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem rowBackground_entry (hj : j ≤ endIndex) (z : ℕ → Ω) :
    d.rowPotential hj z = View.constantEntry (d.rowBackground hj z) := by
  let p := s.scheduled d.fit d.small hj
  change -p.observedMode 0 w z = obs 0 (-(d.site hj).field z)
  rw [map_neg,p.mode_eq 0 (h₀)]
  rfl

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem rowTest_entry (hj : j ≤ endIndex) (z : ℕ → Ω) (T : D₀) :
    d.rowFunctional hj z T = View.constantEntry (d.rowTest hj z T) := by
  exact d.negative_mode hj z (d.freeRowRate (level s N θ j) z T)

theorem rowDirection_entry (hj : j ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :
    d.centeredCurrent hj X z = View.constantEntry (d.rowDirection hj X z) := by
  let p := s.scheduled d.fit d.small hj
  let Z := fun t => p.forwardMap (h₀) (r₀) t X
  let E := (h₀).safe (level s N θ j)
  let Y := d.U hj X (level s N θ j) z
  have hi : IntegrableOn Z E (ν₀) := p.finite_forward (h₀) d.room (r₀) X
  have he : obs 0 (E.indicator Z z) = E.indicator (d.rowVelocity hj X) z := by
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz,indicator_of_mem hz]; rfl
    · rw [indicator_of_not_mem hz,indicator_of_not_mem hz,map_zero]
  change d.centeredForward hj X z - p.modeFunctional (h₀) 0 z Y =
    obs 0 (E.indicator Z z - (∫ t in E, Z t ∂ν₀) + rowArm (d.site hj) z Y)
  rw [sub_eq_add_neg, d.negative_mode hj z Y, map_add,map_sub,he,
    ← (obs 0).integral_comp_comm hi]
  rfl

end Board
end Gauge
end Critical.Shield.Method.Vary
