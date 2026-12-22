import Critical.AnnulusFrozenBudget
import Critical.AnnulusFrozenDepth
import Critical.AnnulusBallSpread
import Critical.AnnulusFrozenLedger
import Critical.AnnulusEvenCell
import Critical.AnnulusHeatCondition

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFrozenScheduleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000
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



open Shot.Backheat Room

variable {i l n f o : ℕ} {η b ε D κ c : ℝ}
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => s.grid.t (l+1)
local notation "window" => f+2+2*(4*n)
local notation "raise" => ((window)+2)*(6*n+7)
local notation "E₀" => Real.exp (c*A)*H

open Even
variable {E : Set (ℕ → Ω)} {a v : ℕ} {u γ : ℝ}
local notation "μ₀" => Measure.restrict (ν₀) (Room.frozenSafe (h₀) (level s N θ k))
local notation "entryOrder" => Board.order (window) (raise)




local instance annulusFrozenScheduleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFrozenScheduleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩

open Even.Pieces
variable {ρ a₁ a₂ r₁ : ℝ}





/-- A deterministic weighted list of actual cells, with an optional lower
cutoff on their original indices. The list can depend on the offset. -/
structure WindowList (hk : k ≤ endIndex) (X : TangentV) (lo D : ℕ)
    (Z : (ℕ → Ω) → ℝ) where
  S : Finset (Marker N A θ k × Marker N A θ k)
  hs : S ⊆ (d.pairs hk).active
  after : ∀ i ∈ S, lo ≤ (i.1.1.1 : ℕ)
  L : UnitTorus → Marker N A θ k × Marker N A θ k → ℝ
  measured : ∀ i, Measurable (fun t => L t i)
  size : ∀ t, ∀ i ∈ S, ‖L t i‖ ≤ 1
  x : UnitTorus
  near : ∀ t, ∀ i ∈ S, L t i ≠ 0 →
    dist x (place i.1 t) < A^D/lattice N A θ k i.1.1.1
  value : let b := d.motion hk X
    Z = fun z => ∫ t, ∑ i ∈ S, L t i * ‖b.perturb.term t i z‖ ∂(b.offset : Measure UnitTorus)

def normalizedRow (hi : i < endIndex) (X : TangentV) (t : UnitTorus) (z : ℕ → Ω) :=
  d.reading hi X t z / Shot.factor A (r₀) w.2.1.2.1 X

def amount (A θ : ℝ) (D j k : ℕ) := (A^(5*D+17))^(k - (j - depth θ))

def sensorRadius (s : Gauge W φ m B A) (l : ℕ) := Real.sqrt (s.grid.t (l+1))/A^20

structure Register (J : ℝ) (j l lo D : ℕ) (H a₁ a₂ : ℝ) (X : TangentV) : Prop where
  last : j < endIndex
  slot : l ∈ between s N θ j
  plate : w ∈ Plate β J A
  length : ((j+1:ℕ):ℝ) ≤ A
  calibrated : ∀ i < j+1, ∀ hi : i ≤ endIndex, d.Calibrated hi
  price : Price A D H
  one : 0 ≤ a₁
  two : Real.exp (10*A) ≤ a₂
  rows : ∀ i, lo ≤ i → i ≤ j → ∀ t,
    Bound ν₀ 128 ((d.walk X (j+1) i).read t) a₁

def NextCost (hk : k ≤ endIndex) (X : TangentV) (l lo D : ℕ) (a₁ a₂ H : ℝ)
    (Y : (ℕ → Ω) → ℝ) :=
  ∃ U Z : (ℕ → Ω) → ℝ, Bill W (sensorRadius s l) a₁ a₂ (Real.exp (-H*A)) 1 U ∧
    Nonempty (d.WindowList hk X lo D Z) ∧
    ∀ᵐ z ∂ν₀, ‖Y z‖ ≤ ‖U z‖ + A^D*‖Z z‖

end Board
end Gauge
end Critical.Shield.Method.Vary
