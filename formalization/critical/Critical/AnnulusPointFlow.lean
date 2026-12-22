import Critical.AnnulusPointMeas
import Critical.TransitCloudRun

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointFlowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

def scaling (w : Input) (A r : ℝ) (X : TangentV) := Shot.factor A r w.2.1.2.1 X

def passing (w : Input) (A r : ℝ) (X : TangentV) :=
  -(scaling w A r X)⁻¹ • (forward r w.2.1.2.1 X)


def state (hk : k ≤ endIndex) (X : TangentV) :=
  Shot.combined (h₀) (passing w A (r₀) X) (d.motion hk X).response

theorem force_eq (hj : j ≤ endIndex) (hk : k ≤ endIndex) (X : TangentV) :
    ∀ᵐ z ∂d.pointLaw j, d.force hj hk X z =
      -(scaling w A (r₀) X) • d.state hk X z (level s N θ j) := by
  let i := level s N θ j
  let v := passing w A (r₀) X
  let c := scaling w A (r₀) X
  have hc : c ≠ 0 := (Shot.factor_pos A (r₀) w.2.1.2.1 X).ne'
  have hv : (-c) • v = forward (r₀) w.2.1.2.1 X := by
    unfold v passing
    rw [smul_smul,neg_mul_neg,mul_inv_cancel₀ hc,one_smul]
  have hi : i ≤ s.grid.k := (s.scheduled d.fit d.small hj).bound
  filter_upwards [(h₀).tangentJet_eq d.room hi v] with z hz
  change (h₀).tangentJet i z (forward (r₀) w.2.1.2.1 X) - c • (d.motion hk X).response i z =
    (-c) • ((h₀).jet v s.surface i z + (d.motion hk X).response i z)
  rw [←hv,map_smul,hz,smul_add,neg_smul,neg_smul,sub_eq_add_neg]

theorem follows (hj : j < endIndex) (hr : Regime C N θ) {X : TangentV}
    (ho : Room.WindowResponse (h₀) (d.motion hj X).response (d.motion hj X).off) :
    ∀ᵐ z ∂d.pointLaw (j+1), (h₀).Follows z (passing w A (r₀) X) (d.state hj X z)
      (level s N θ j) (level s N θ (j+1)) := by
  apply Shot.Propagates.along
  apply ho.carry (s.scheduled d.fit d.small hj).bound
  intro l hl
  rw [d.motion_off]
  intro i hi
  exact Nat.lt_succ.mpr ((d.level_le hj.le (Nat.le_of_lt_succ hi) hr).trans
    (Finset.mem_Ico.mp hl).1)

end Board
end Gauge
end Critical.Shield.Method.Vary
