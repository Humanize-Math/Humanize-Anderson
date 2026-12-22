import Critical.AnnulusBallRMS

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularBallVersionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 190000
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

theorem early_meas (hk : k ≤ endIndex) (X : TangentV) (hi : i < level s N θ k) :
    AEStronglyMeasurable (d.earlyOperator hk X
      (hi.trans_le (s.scheduled d.fit d.small hk).bound)) (d.pointLaw k) := by
  let hi' := hi.trans_le (s.scheduled d.fit d.small hk).bound
  let a := (h₀).faceContact hi'
  let v := passing w A (r₀) X
  have hb : StronglyMeasurable a.b.V := by
    have hh := s.potential_meas i w
    rw [funext ((h₀).potential i)] at hh
    exact hh
  have hg := Shot.green_meas a hb
  have hv := Shot.insertion_meas a hb v.2.1
  have hu := (d.motion ((pause_le s N θ k i).trans hk) X).moment (by decide : (2:ℕ) ≠ 0) hi'.le
  have ht := ((h₀).jet_meas d.room hi'.le v).add hu.1
  refine AEStronglyMeasurable.mono_measure ?_
    (Measure.restrict_mono (Shot.later_safe (h₀) hi.le) le_rfl)
  exact (hg.aestronglyMeasurable.mul
    (hv.aestronglyMeasurable.add (ht.mul hg.aestronglyMeasurable))).const_smul
      ((-(a.base^2)⁻¹ : ℝ):ℂ)

def faceVersion (hk : k ≤ endIndex) (X : TangentV) (hi : i < level s N θ k) :=
  (d.early_meas hk X hi).mk _

theorem face_measured (hk : k ≤ endIndex) (X : TangentV) (hi : i < level s N θ k) :
    StronglyMeasurable (d.faceVersion hk X hi) :=
  (d.early_meas hk X hi).stronglyMeasurable_mk

def oldEntry (hk : k ≤ endIndex) (X : TangentV) (hi : i < level s N θ k)
    (u : PT) (z : ℕ → Ω) :=
  (scaling w A (r₀) X * (s.grid.t (i+1))^3) *
    ‖physicalHeatSmoothedKernel (Shot.warm_pos (s.grid.pos (i+1)))
      (d.faceVersion hk X hi z) u‖

theorem old_meas (hk : k ≤ endIndex) (X : TangentV) (hi : i < level s N θ k)
    (u : PT) : Measurable (d.oldEntry hk X hi u) := by
  have hc : Continuous (fun T : Op => physicalHeatSmoothedKernel
        (Shot.warm_pos (s.grid.pos (i+1))) T u) := by
    unfold physicalHeatSmoothedKernel
    fun_prop
  exact measurable_const.mul (hc.comp_stronglyMeasurable (d.face_measured hk X hi)).norm.measurable

end Board
end Gauge
end Critical.Shield.Method.Vary

