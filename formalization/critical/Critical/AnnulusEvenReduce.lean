import Critical.AnnulusEvenOutput

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointReduceFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 120000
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


def rowCost (β M N : ℝ) := Shot.readingCost (M*Real.log N) * 2 * (4/β^2)

theorem rowCost_nn (β M N : ℝ) : 0 ≤ rowCost β M N := by
  have hh := Shot.readingCost_pos (M*Real.log N)
  unfold rowCost
  positivity


def initialBill (s : Gauge W φ m B A) (v : Input) (K : ℝ) :=
  (kineticCost s + K)*‖v‖


def JetCap (d : Board s w N θ M) (X : TangentV) (K : ℝ) : Prop :=
  ∀ l ≤ s.grid.k, Even.Capped ν₀ 128 (fun z => d.room.self_of_nhds.tangentJet l z
    (forward (r₀) w.2.1.2.1 X)) (K*‖forward (r₀) w.2.1.2.1 X‖)

theorem row_reduce (hk : k ≤ endIndex) (X : TangentV) (hj : j < k)
    (ht : d.JetCap X K) {E : ℝ}
    (hu : Even.Capped ν₀ 128 (d.U (hj.le.trans hk) X (level s N θ j)) E)
    (u : UnitTorus) :
    Even.Bound ν₀ 128 ((d.walk X k j).read u)
      (rowCost β M N * (initialBill s (forward (r₀) w.2.1.2.1 X) K + E) / scaling w A (r₀) X) := by
  let i := hj.le.trans hk
  let p := s.scheduled d.fit d.small i
  have ha := d.current_128 i i X (ht _ p.bound) hu
  refine (d.row_128 hk X hj ha u).mono (le_of_eq ?_)
  have hp := (d.site (hj.le.trans hk)).positive
  unfold rowCost initialBill
  congr 1
  field_simp [hp.ne',q.beta.ne']
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
