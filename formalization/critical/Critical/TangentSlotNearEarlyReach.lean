import Critical.TangentSlotNearMix
import Critical.TangentSlotNearEarly
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearEarlyReachFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearEarlyReachSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearEarlyReachBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)



open Shot

theorem supplied_reach (hs : d.DecisionSignals) (hk : k ≤ endIndex) (X : TangentV)
    (hl : l < s.grid.k) :
    ∀ᵐ z ∂ν₀, z ∈ (h₀).safe l → Reach s l (d.supplied X hk l z) := by
  have he := (ae_restrict_iff' ((h₀).safe_meas hl.le)).mp (d.supplied_scale hk X hl.le)
  filter_upwards [d.sample_reach hs hk X hl,he] with z hz hv h₁
  rw [hv h₁,←hs.state hl.le hk X z]
  intro x y r f g hf hg hxy
  rw [ContinuousLinearMap.smul_apply,←Complex.coe_smul,inner_smul_left,hz h₁ hf hg hxy,mul_zero]

theorem initial_entry (hk : k ≤ endIndex) (X : TangentV) (hl : l ≤ s.grid.k)
    {t : ℝ} (ht : t ∈ s.grid.arc l) (p : Ends) {z : Z₀} (hz : z ∈ (h₀).safe l) :
    let a := (h₀).contact hl ht
    d.testedMark X hk hl ht p z =
      -slotOutput a z (forward (r₀) w.2.1.2.1 X).2.1 (d.supplied X hk l z)
        (markedSource a p.1) (markedSource a p.2) := by
  intro a
  simp only [testedMark,keptMark,indicator_of_mem hz]
  rfl


end Board
end Gauge
end Critical.Shield.Method.Vary
