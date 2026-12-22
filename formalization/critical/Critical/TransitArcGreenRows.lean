import Critical.TransitArcGreenImage
import Critical.SpatialRestartGreenProof
import Critical.AnnulusPointMeas
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenRowsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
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

theorem green_image_row (hj : j < endIndex) (X : TangentV) (p : PT) :
    (fun z => Green.image (d.site (j:=j+1) hj) (d.site hj.le) z
      (d.current (k:=j+1) hj.le hj X z) p) =
      d.sampleEntry (j:=j+1) hj X p + d.transferJump hj X p := by
  funext z
  rw [Pi.add_apply, d.sample_eq hj, d.current_eq (k:=j+1) hj.le hj,
    d.current_eq (j:=j+1) (k:=j+1) hj hj]
  exact Green.image_restart (d.site_pair hj) z _ _ _ p

theorem green_from_rows (hr : Regime C N θ)
    (hprev : ∀ hj : j < endIndex, ∀ u : PT, Bound (d.pointLaw (j+1)) 128
      (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) u)
      (N^(1/100:ℝ)*H))
    (hrare : ∀ hj : j < endIndex, ∀ p : PT,
      let ν := (d.pointLaw (j+1)).restrict (d.greenFailure hj κ p)
      (∀ u : PT, Bound ν 128
        (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) u)
        (N^(-1/5:ℝ)*H)) ∧
      Capped ν 128 (d.sampleEntry (j:=j+1) hj X p) (N^(-1/5:ℝ)*H/2) ∧
      Capped ν 128 (d.transferJump hj X p) (N^(-1/5:ℝ)*H/2)) :
    d.GreenReadings X j H κ := by
  intro hj a b V μ
  refine ⟨hprev hj,?_⟩
  intro p ν
  obtain ⟨hu,he,hj'⟩ := hrare hj p
  refine ⟨hu,?_⟩
  unfold a b V
  rw [d.green_image_row hj]
  have hv := (he.bound ((d.entry_meas hj X p).mono_measure (Measure.restrict_le_self))).add
    (hj'.bound ((d.jump_meas hj hr X p).mono_measure (Measure.restrict_le_self))) (by decide)
  rwa [add_halves] at hv

end Board
end Gauge
end Critical.Shield.Method.Vary
