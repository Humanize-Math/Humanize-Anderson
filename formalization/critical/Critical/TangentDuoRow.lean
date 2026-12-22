import Critical.TangentDuoGrid
import Critical.TangentDuoField
import Critical.TangentSlotNearMix

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance duoShotFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 600000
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



variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal


local notation "last" => s.grid.firstFace (-β*A)


local notation "D₁" => Directions ((last)+1)
local notation "π₁" => coord ((last)+1)
variable {ρ : ℝ} {i j k l : ℕ}

open Even.Pieces Room Board
local instance duoShotSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance duoShotBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Shot.Backheat Shot.Thermal Tangent.Even Cubic.Warm
local notation "H₀" => UnitTorusL2
local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Op" => UnitTorusOperator
variable {γ t c H a : ℝ} {p : Ends} {v : Input} {U : (ℕ → Ω) → Op}
local notation "w₀" => (L*A*Real.exp t)
local notation "B₀" => 1024*(Real.exp A^39)^11*Real.sqrt (Room.leak A γ)



open Shot
local notation "Z₀" => (ℕ → Ω)
variable {X : Column} {μ : Measure (ℕ → Ω)}


def earlierJet (k : ℕ) (X : Column) (v : Input) (a : ℝ) (i : ℕ) :=
  h.correctedJet ((b.terminalMotion k X).response i) a i v

def earlierMark (k : ℕ) (X : Column) (v : Input) (a : ℝ) (r : s.Shot y) (z : Z₀) :=
  Shot.sandwich (h.contact r.bound r.arc) z v.2.1
    (b.earlierJet k X v a (s.grid.firstFace y) z)

def earlierRead (k : ℕ) (X : Column) (v : Input) (a : ℝ) (r : s.Shot y)
    (F G : Z₀ → H₀) (z : Z₀) :=
  (((h.contact r.bound r.arc).base^2:ℝ):ℂ)*⟪F z,b.earlierMark k X v a r z (G z)⟫_ℂ

def EarlierSize (k : ℕ) (X : Column) (v : Input) (a H c : ℝ) : Prop :=
  ‖v‖ ≤ Real.exp (c*A)*H ∧ ∀ i ≤ s.grid.k,
    Capped (ν₀) 128 (b.earlierJet k X v a i) (2*(Real.exp (c*A)*H))

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
