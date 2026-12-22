import Critical.AnnulusFreeGradientTwinPass
import Critical.AnnulusFreeGradientTwinCloud
import Critical.AnnulusFreeGradientActivation
import Critical.AnnulusPowerBoard
import Critical.AnnulusPowerSupply
import Critical.AlarmIdentified
import Critical.MeterSensorSignals
import Critical.MeterSensorCandidate
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pairedOutputFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 760000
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
variable (d : Board s w N θ M)
local notation "endIndex" => Tangent.Radii.count N A θ
local notation "h₀" => d.room.self_of_nhds
local notation "rad" => Tangent.Radii.radius N A θ
local notation "i₀" => level s N θ j
local notation "D₄" => Real.exp (-256*((historyExponent m+65)*A))


open Alarm.OffBall Room
variable [StandardBorelSpace Ω] [Nonempty Ω]


theorem SensorSetup.paired_rows {u : ℝ} (h : SensorSetup W φ m B K u)
    (hcover : RestartCover W φ m B K)
    (hB : 0 < B) (family : Alarm.Family m)
    (hT : TalentiSharpSobolev4) (hh : 103 < m.H) (hδ : q.δ ≤ β)
    (hβ : β ≤ 1/100000000) (hg : ∀ᶠ M in atTop, Nonempty (Gauge W φ m B M)) :
    ∀ᶠ R in atTop, ∀ᶠ J in atTop, ∀ {θ : ℝ}, 0 < θ → θ ≤ 1/5000 →
    ∀ᶠ M in atTop, ∀ᶠ N in atTop, ∀ {A : ℝ} {s : Gauge W φ m B A} {w : Input}
      (d : Board s w N θ M), 0 ≤ w.2.1.2.1 → w.2.1.2.1 ≤ 1 →
      w ∈ Plate β J A →
      Through (s.rolling (-w.1) w.2.1) P (-A/100) (2*R) →
      (∀ j, ∀ hj : j ≤ Tangent.Radii.count N A θ, d.RowSource hj 3) ∧
        ∀ j, ∀ hj : j < Tangent.Radii.count N A θ, d.PointPatterns hj w.2.1.2.1 := by
  have hw : sensorWidth W φ m B K ≤ m.C := (le_max_right _ _).trans h.width
  obtain ⟨hc,hs⟩ := Room.power_inputs (ζ₀:=plateDepth (frozenExponent q m.H K))
    W φ m hB family h.spatial_plus hT hh hδ hβ
  exact paired_rows_core W φ m hB family K hcover hc hT hh hδ hβ hg
    (energy_prefix W φ m hB family K hw h.localized hc hT hh hδ hβ hg)
    (observed_single W φ m hB family K hw h.localized hs (sensor_jets W φ m B) hc hT hh hδ hβ hg)
    (fun {_} ht hu => twin_columns W φ m B family.profiles ht hu)
    (twin_readings W φ m B K family.profiles)

end Board
end Gauge
end Critical.Shield.Method.Vary
