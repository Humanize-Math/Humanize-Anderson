import Critical.TangentFlowSpacePairTrial
import Critical.TangentFlowSpaceAllFaces
import Critical.TangentFlowSpaceMirror
import Critical.TangentFlowSpaceCovered
import Critical.AnnulusHeatWalk
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowSpacePairRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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

def CrossingTrial (h : s.Room w) {l : ℕ} (hl : l < s.grid.k)
    (U V : (ℕ → Ω) → Operator) : Prop :=
  let a := h.contact hl.le (s.grid.arc_right l)
  let a' := h.contact hl (s.grid.arc_left (l+1))
  StationaryDerivative ν₀ (fun z => (a.G z,a'.G z))
    (fun z => (Shot.MotionData.sandwich (a.G z) (U z),
               Shot.MotionData.sandwich (a'.G z) (V z)))

def Parallel : Prop :=
  ∀ {i} (hi : i ≤ endIndex) (X : TangentV) {l} (hl : l < s.grid.k),
    CrossingTrial (h₀) hl ((d.motion hi X).response l) ((d.motion hi X).response (l+1))

attribute [local instance] Room.dual

theorem parallel (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (φ : UnitTorusMollifier) (m : Method q.setup) (B : ℝ) :
    ∀ᶠ N in atTop, ∀ {A θ M : ℝ} {w : Input} {s : Gauge W φ m B A} (d : Board s w N θ M),
      A/2 ≤ -w.1 → d.Parallel := by
  obtain ⟨T,hT⟩ := eventually_atTop.1 <| Room.coord_small (W:=W) (B:=B) φ m
  filter_upwards [eventually_ge_atTop T,eventually_ge_atTop (4*φ.radius),eventually_ge_atTop (1:ℝ)] with N ht hφ hn
  intro A θ M w s d hl i hi X l hj
  have heps : d.room.self_of_nhds.data.i.ε * φ.radius < 1 / 2 := by
    let r := d.room.self_of_nhds
    have hu : r.data.i.ε = Real.exp (-(-w.1)) := record_scale r.pos w.2.1
    rw [hu,Real.exp_neg,inv_mul_lt_iff₀ (Real.exp_pos _)]
    linarith only [d.fit.low,hφ,hl,Real.add_one_le_exp (-w.1)]
  have hc := hT A (ht.trans d.fit.low) d.room.self_of_nhds heps
  obtain ⟨r⟩ := (d.motion hi X).swirls_all (hn.trans d.fit.low) (l+1)
  intro G D C hG hD
  exact r.along (Nat.le_succ l) hj (s.grid.arc_right l) (s.grid.arc_left (l+1)) (hc _) hG hD

end Board
end Gauge
end Critical.Shield.Method.Vary
