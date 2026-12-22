import Critical.AnnulusFreeRaw
import Critical.AnnulusFreeApprox
import Critical.AnnulusPointRoute

/-! Free transport at an actual pair of neighboring mesoscopic levels.
The remaining input is a localized row expansion, its calibration and
its localization error. -/

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularEntryFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 430000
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


omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
private theorem available (hj : j < endIndex) :
    4*annulus N θ ≤ Tangent.Radii.order N A θ j :=
  (d.grids (k:=j+1) hj).cells ⟨j,Nat.lt_succ_self j⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
private theorem index_pos (hj : j < endIndex) : NeZero (Tangent.Radii.order N A θ j) :=
  ⟨(lt_of_lt_of_le (Nat.mul_pos (by decide : (0:ℕ)<4)
    (d.grids (k:=j+1) hj).annulus) (d.available hj)).ne'⟩

def FreeOffsets (X : TangentV) (j : ℕ) (g H C : ℝ) : Prop :=
  ∀ (hj : j < endIndex) (x : PT),
    letI := d.index_pos hj
    FreeSum.Represents (OffBall.regions W) N θ C ((load₀).D j X) g ((load₀).b j X)
      (reserve N H) (d.available hj) (d.moved hj X x)
        ((h₀).safe (level s N θ (j+1)))

def FreeRoom (N θ C : ℝ) : Prop :=
  ∀ {n : ℕ}, 4*annulus N θ ≤ n → FreeSum.Clearance N θ C n (annulus N θ)

theorem free_room (ht : 0 < θ) (hc : 0 < C) :
    ∀ᶠ N in atTop, FreeRoom N θ C := by
  filter_upwards [FreeSum.eventual_clearance ht hc,annular_powers ht hc] with N hf hh
  exact fun {_} h => hf hh.2.2.2.2.1 h

variable {d}
theorem FreeOffsets.free (hu : d.FreeOffsets X j g H C) (hg : 0 < g)
    (hr : FreeRoom N θ C) (hj : j < endIndex) (x : PT) :
    eLpNorm (d.moved hj X x) 128 (d.pointLaw (j+1)) ≤
      ENNReal.ofReal (d.propagationCost X j g + reserve N H) := by
  letI := d.index_pos hj
  exact (hu hj x).bill (hr (d.available hj)) hg
    (fun k y => move_lower (Nat.pos_of_ne_zero (NeZero.ne _)) (d.available hj) k y)

end Board
end Gauge
end Critical.Shield.Method.Vary
