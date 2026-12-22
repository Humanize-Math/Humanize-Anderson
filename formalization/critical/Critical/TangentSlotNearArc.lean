import Critical.TangentSlotPulseShot
import Critical.TangentSlotPulseLine
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearArcFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearArcSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearArcBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot

theorem pulse_alignment (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) (z : ℕ → Ω) :
    d.force hi hk X z - d.force hi hi X z =
      d.changeResponse X hi hk (indices i) z := by
  simp only [force,U,value,changeResponse,motion,sub_sub_sub_cancel_left,smul_sub,Complex.coe_smul]
  rfl

theorem live_report (hi : i ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV)
    (p : Ends) (z : ℕ → Ω) :
    let a := d.site hi
    let V := d.changeResponse X hi hk (indices i)
    Reading.report a.positive (d.current hi hk X z) p =
      Reading.report a.positive (d.current hi hi X z) p -
      ((a.S^3:ℝ):ℂ)*pulseChange a 0 V p z := by
  intro a V
  have he (k : ℕ) (hk : k ≤ endIndex) :
      Reading.report a.positive (d.current hi hk X z) p =
        Reading.report a.positive (Reading.carry a a (d.current hi hi X z)) p +
        Reading.drift a a z (d.current hi hi X z) p -
        Reading.jump a z (d.force hi hk X z-d.force hi hi X z) p := by
    rw [d.current_eq hi hk,d.current_eq hi hi]
    exact Reading.entry_restart a a z rfl rfl _ _ _ p
  rw [he k hk,he i hi,d.pulse_alignment hi hk,sub_self,←pulse_jump]
  simp only [Pi.zero_apply,sub_zero]
  have hz : Reading.jump a z 0 p = 0 := by simp [Reading.jump]
  rw [hz,sub_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
