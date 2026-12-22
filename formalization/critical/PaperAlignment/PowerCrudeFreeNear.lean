import PaperAlignment.PowerCrudeFreeIncoming
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeNearFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 520000
set_option maxRecDepth 3500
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



open Even
variable {κ : ℝ}

open Alarm.OffBall
local notation "ind" => level s N θ
variable {χ ρ c u v : ℝ}


open Cubic.Feed (duoScale)
open Shot.Backheat Room FreeSum

set_option Elab.async false

open Even.Pieces

theorem incoming_reports {E : ℝ} (hj : j < endIndex) (h : d.Incoming hj X E)
    (hh : 0 ≤ H) (hcost : 2*E ≤ N^(-80:ℝ)*H) :
    d.NearReports hj X H ∧ d.TightReports hj X H ∧ d.OffAxis hj X H := by
  have hn := d.fit.positive.le
  have hp (e : ℝ) (he : -80 ≤ e) : 2*E ≤ N^e*H :=
    hcost.trans (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn he) hh)
  refine ⟨?_,?_,?_⟩
  · intro _ S t i p h₁ h₂
    exact ((d.incoming_refresh hj h t i p h₁ h₂ le_rfl).mono_measure
      Measure.restrict_le_self).mono (hp (-1/6) (by norm_num))
  · intro _ S t i p h₁ h₂
    exact ((d.incoming_refresh hj h t i p h₁ h₂ (by decide : 2 ≤ 128)).mono_measure
      Measure.restrict_le_self).mono (hp (-64) (by norm_num))
  intro p h₁ _ S F
  have hf := h.far p h₁
  refine ⟨?_,?_⟩
  · exact (hf.mono_measure Measure.restrict_le_self).capped.mono
      (by linarith only [hf.pos,hp (-15) (by norm_num)])
  exact ((hf.limit (by decide : 2 ≤ 128)).mono_measure Measure.restrict_le_self).capped.mono
    (by linarith only [hf.pos,hcost])

end Board
end Gauge
end Critical.Shield.Method.Vary
end
