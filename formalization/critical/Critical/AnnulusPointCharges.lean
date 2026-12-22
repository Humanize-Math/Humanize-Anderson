import Critical.AnnulusPointFlow

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularPointChargesFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 135000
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


variable (hj : j < Tangent.Radii.count N A θ)

def shiftedMask (X : TangentV) (z : ℕ → Ω) (l : ℕ) : C(UnitTorus,ℝ) :=
  d.room.self_of_nhds.maskRate l z (passing w A (r₀) X) (d.state (k:=j+1) hj X z l)

def maskEntry (X : TangentV) (x : PT) (z : ℕ → Ω) (l : ℕ) :=
  Reading.jump (d.site (j:=j+1) hj) z (s.update l (d.shiftedMask hj X z l)) x

theorem jump_sum (hr : Regime C N θ)
    (ho : Room.WindowResponse (h₀) (d.motion (k:=j+1) hj X).response (d.motion (k:=j+1) hj X).off)
    (x : PT) :
    ∀ᵐ z ∂d.pointLaw (j+1), d.transferJump hj X x z =
      -(scaling w A (r₀) X:ℂ) * ∑ l ∈ Finset.Ico (level s N θ j) (level s N θ (j+1)),
        d.maskEntry hj X x z l := by
  let i := level s N θ j
  let k := level s N θ (j+1)
  have hi : i ≤ k := d.level_le hj (Nat.le_succ j) hr
  have ht : d.pointLaw (j+1) ≤ d.pointLaw j :=
    Measure.restrict_mono (Shot.later_safe (h₀) hi) le_rfl
  filter_upwards [d.follows hj hr ho,d.force_eq (j:=j+1) (k:=j+1) hj hj X,
    ae_mono ht (d.force_eq (k:=j+1) hj.le hj X)] with z hz h₁ h₂
  let v := passing w A (r₀) X
  have hu : d.state (k:=j+1) hj X z k - d.state (k:=j+1) hj X z i =
      ∑ l ∈ Finset.Ico i k, s.update l (d.shiftedMask hj X z l) :=
    (h₀).charges z v (d.state (k:=j+1) hj X z) hz hi le_rfl
  rw [transferJump,h₁,h₂,←smul_sub,hu]
  simp only [maskEntry,Reading.jump,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.sum_apply,inner_sum,← Complex.coe_smul,inner_smul_right,
    Complex.ofReal_neg,← Finset.mul_sum]
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
