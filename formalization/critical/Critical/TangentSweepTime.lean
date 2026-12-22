import Critical.TangentSweepEarlier
import Critical.TransitFineTime
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance sweepTimeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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



open Shot.Sparse Alarm.Thermal
variable {k : ℕ}

def sweepLog (A t : ℝ) := Real.log (Real.exp t/(⌊A⌋₊:ℝ))
def sweepBase (A : ℝ) (a : Contact (ℕ → Ω) β) := (⌊A⌋₊:ℝ)^4*a.base

theorem sweep_time {t : ℝ} (hn : 0 < (⌊A⌋₊:ℝ)) :
    radiusTime (sweepLog A t) = radiusTime t/(⌊A⌋₊:ℝ)^2 := by
  rw [radiusTime,sweepLog,Real.exp_log (by positivity),div_pow]
  rfl

theorem sweep_fine {t : ℝ} (hn : 0 < (⌊A⌋₊:ℝ)) :
    radiusTime (sweepLog A t)/16 = Shot.Sparse.fineTime A t := by
  rw [sweep_time hn,Shot.Sparse.fineTime,two_mul,Real.exp_add]
  unfold radiusTime
  rw [sq,div_right_comm]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem sweep_lower {t : ℝ} (hn : 1 ≤ (⌊A⌋₊:ℝ)) (hu : radiusTime t ≤ 1)
    (a : Contact (ℕ → Ω) β) (ht : radiusTime t = a.S) :
    0 < sweepBase A a ∧ radiusTime (sweepLog A t) ≤ radiusTime t ∧
      radiusTime (sweepLog A t) ≤ 2*sweepBase A a ∧
      radiusTime t ^ 2 ≤ 2*radiusTime (sweepLog A t)*sweepBase A a := by
  have hn' := zero_lt_one.trans_le hn
  have hs := one_le_pow₀ (n:=2) hn
  have hp := a.base_pos
  have ha := a.positive
  have hbase := Tangent.Reading.base_lower a (ht.symm.trans_le hu)
  rw [sweep_time hn',ht]
  unfold sweepBase
  have hd : a.S/(⌊A⌋₊:ℝ)^2 ≤ a.S := div_le_self ha.le hs
  refine ⟨by positivity,hd,(hd.trans hbase).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left hp.le (one_le_pow₀ hn)) (by norm_num)),?_⟩
  refine le_trans (b:=2*(a.S/(⌊A⌋₊:ℝ)^2)*((⌊A⌋₊:ℝ)^2*a.base)) ?_
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hn (by decide : 2 ≤ 4)) hp.le) (by positivity))
  rw [show 2*(a.S/(⌊A⌋₊:ℝ)^2)*((⌊A⌋₊:ℝ)^2*a.base) = a.S*(2*a.base) by field_simp; ring,sq]
  exact mul_le_mul_of_nonneg_left hbase ha.le

def sweepChange (a : Contact (ℕ → Ω) β) (u c₀ : ℝ)
    (U V : (ℕ → Ω) → Op) (p : Ends) (z : ℕ → Ω) :=
  ⟪a.G z (warmPulse u c₀ p.1),(V z - U z) (a.G z (warmPulse u c₀ p.2))⟫_ℂ


end Board
end Gauge
end Critical.Shield.Method.Vary
