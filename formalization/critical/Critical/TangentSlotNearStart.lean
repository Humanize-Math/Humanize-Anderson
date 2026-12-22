import Critical.TangentSlotNearTwin
import Critical.TangentSlotNearBase
import Critical.TangentSlotNearCut
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearStartSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearStartBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



/-- Cut at an actual grid point before the observation.  Above the cut there
are only logarithmically many steps.  Below it the physical potentials and
both directional variations agree exactly on every input in the inner ball. -/
theorem near_start (hd : DecisionJets W φ m B) (h : Regime C N θ)
    (hθ : 0 < θ) (hk : k ≤ endIndex) (X : TangentV) (hw : w ∈ Plate β J A)
    (hl : l < s.grid.k) {S F : ℝ} (ht : rad k ≤ Real.sqrt S) (hs : s.grid.t l ≤ S)
    (hF : nearThreshold m φ M ≤ F) (hr : Cubic.Warm.zone N F θ S ≤ R)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    (x : UnitTorus) (v : Input) :
    ∃ i ≤ l, s.grid.t l ≤ A^20*s.grid.t i ∧
      ((l:ℝ)-i)*Real.log (1+q.setup.g) ≤ 20*Real.log A ∧
      ∀ᵐ z ∂twins W (testing R x),
        (∀ u : H₀, Inside u x (R/5) → s.potentialAt i w z.1 u = s.potentialAt i w z.2 u) ∧
        (z.1 ∈ (h₀).safe i → z.2 ∈ (h₀).safe i →
          ∀ u : H₀, Inside u x (R/5) →
            (h₀).tangentJet i z.1 v u = (h₀).tangentJet i z.2 v u ∧
            (d.motion hk X).response i z.1 u = (d.motion hk X).response i z.2 u) := by
  obtain ⟨hl',hr',hp⟩ := d.near_base hw hθ hl
    ((d.fit.site_le h (Nat.zero_le k) hk).trans ht) hs hF hr
  obtain ⟨i,hi,hu,hh,hlog⟩ := cut_grid s hl ((Real.sqrt_le_sqrt hs).trans hl')
  refine ⟨i,hi,hh,hlog,?_⟩
  have he := hi.trans_lt hl
  rcases hu with rfl|hu
  · refine d.near_twin hd h hθ hk X hw he ht hF hr x v ?_ ?_
    · simp only [Method.cost,Finset.range_zero,Finset.sum_empty,add_zero]
      positivity
    · simp only [Method.cost,Finset.range_zero,Finset.sum_empty,add_zero]
      linarith only [hp 0 hi,hr']
  obtain ⟨h₁,_,h₂⟩ := d.long_interior hw he hB hφ hm ha hu
  exact d.near_twin hd h hθ hk X hw he ht hF hr x v h₁ h₂

end Board
end Gauge
end Critical.Shield.Method.Vary

