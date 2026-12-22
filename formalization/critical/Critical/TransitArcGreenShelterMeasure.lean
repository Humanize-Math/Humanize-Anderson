import Critical.TransitArcGreenSubpieces
import Critical.TransitArcGreenShelterPrice
import Critical.TransitArcGreenFee
import Critical.AnnulusFreeRareShelter
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenShelterMeasureFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 475000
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


def SensorBound (ρ : ℝ) (D : ℕ) (c : ℝ) (μ : Measure (ℕ → Ω)) : Prop :=
  ∀ y T, MeasurableSet[(rawInfo W (Metric.closedBall y ρ)).space] T →
    μ.real T ≤ Real.exp (-greenRate D A*A)*(ν₀).real T + Real.exp (-(256*(c+2))*A)

def ShelterMeasures (hj : j < endIndex) (X : TangentV) (H : ℝ) (D : ℕ) (c : ℝ) : Prop :=
  pdepth θ 32 < j →
  ∀ i < (j-1), j-(pdepth θ 32+1) ≤ i → rad (j-1) ≤ A^17*rad i →
  ∀ x : UnitTorus, ∀ μ ≤ d.pointLaw j, μ.real Set.univ ≤ Real.exp (-A/80) →
  let ρ := sensorRadius s (ind (j-1))
  let S := (h₀).safe (ind j) \ d.shelter i j x
  (SensorBound (W:=W) (A:=A) ρ D c ((ν₀).restrict S) →
   SensorBound (W:=W) (A:=A) ρ D c μ) →
  ∀ p : PT, Capped μ 128
    (fun z => Reading.report (d.site hj.le).positive (d.current hj.le hj.le X z) p)
    (N^(-15:ℝ)*H)

theorem shelter_single (q : Plan β) (B θ : ℝ)
    (Ω : Type) [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω] :
    ∀ᶠ A in atTop, ∀ {P : ProbabilityMeasure Ω}
      {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
      {φ : UnitTorusMollifier} {m : Method q.setup} {N M C : ℝ}
      {s : Gauge W φ m B A} {w : Input} (d : Board s w N θ M),
      Regime C N θ → ∀ {j : ℕ} (hj : j < Tangent.Radii.count N A θ),
      d.room.self_of_nhds.Activation (level s N θ j) (Real.exp (-A/50)) →
      ∀ {X : TangentV} {H c : ℝ} {D : ℕ}, d.ShelterMeasures hj X H D c →
      d.ShelterAlarm hj X H := by
  filter_upwards [relay_outage q B θ Ω] with A ho
  intro P W φ m N M C s w d h j hj ha X H c D hμ hj' i hi hi' hr x p
  let S := d.room.self_of_nhds.safe (level s N θ j) \ d.shelter i j x
  have he := ho d h hj ha x
  have hm := d.shelter_failure hj.le h hj' (by omega : i ≤ j) hi' x
  refine hμ hj' i hi hi' hr x ((Seed.product P : Measure (ℕ → Ω)).restrict S)
    (Measure.restrict_mono Set.diff_subset le_rfl) ?_ (fun h => h) p
  rw [Measure.real,Measure.restrict_apply_univ]
  refine (measureReal_mono hm).trans ?_
  linarith only [he,Real.exp_pos (-A/80)]

end Board
end Gauge
end Critical.Shield.Method.Vary
