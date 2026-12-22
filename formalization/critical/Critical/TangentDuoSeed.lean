import Critical.TangentSlotStart
import Critical.TangentDuoFlat
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentDuoSeedslotStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance tangentDuoSeedslotStartSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance tangentDuoSeedslotStartBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)

open TwoLoop.Physical

theorem flat_pulse_seed (h : Regime C N θ) (hf : d.FlatScale X H) (hj : j < endIndex)
    (hi : i < level s N θ (j+1)) (hr : j ≤ r)
    (ha : seedPulseFactor q B ≤ A) (hl : i < s.grid.k) (p : PT) (z : ℕ → Ω) :
    let a := (h₀).contact hl.le (s.grid.arc_right i)
    ‖seedWarm N A θ w X a p z‖ ≤ A^(oldPower r)*H/(s.grid.t (i+1))^3 := by
  intro a
  have hs : a.S = s.grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-s.grid.logPoint (i+1)) = _
    rw [Mesh.logPoint_time,min_eq_left hl]
  have hh : a.S ≤ 1 := hs.trans_le (s.grid.unit _ hl)
  have hm : ‖a.b.V z‖ ≤ q.setup.potential/s.startTime := (h₀).bounded hl.le (restore W z)
  have he := pulse_propagate N A θ w X a p z hh hm (pulse_norm a hh)
  rw [hs] at he
  let v := forward (r₀) w.2.1.2.1 X
  have hl' : ‖Trajectory.Body.kinetic v.2.1‖ ≤ A^9 * H :=
    (le_add_of_nonneg_left (show 0 ≤ ‖v.1‖ + s.startTime*‖v.2.1.1‖ + ‖v.2.1.2.1‖ by
      have := s.startTime_pos
      positivity)).trans hf.initial
  have hs' := hf.nonneg
  have hp := q.beta
  have hb := s.pos
  have he' : (4/β^2*(2*Reading.pulseCost)^2)*8*(β+q.setup.potential/s.startTime*s.grid.t (i+1)+1) ≤
      A*A^(historyWidth r) := by
    refine (mul_le_mul_of_nonneg_left (d.pulse_microscopic h hj hi hr) (by positivity)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (pow_nonneg s.pos.le _)
  refine he.trans (div_le_div_of_nonneg_right
    ((mul_le_mul he' hl' (norm_nonneg _) (by positivity)).trans ?_) (pow_nonneg (s.grid.pos _).le _))
  rw [←mul_assoc,←pow_succ',←pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low)
    (by unfold historyWidth oldPower;omega)) hs'

end Board
end Gauge
end Critical.Shield.Method.Vary
