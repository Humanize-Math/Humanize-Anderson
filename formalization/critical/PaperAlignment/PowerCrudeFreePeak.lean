import PaperAlignment.PowerCrudeFreeEntries
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreePeakFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

/-- The pointwise supremum for the original probability law. -/
def sourcePeak (hj : j < endIndex) (X : TangentV) : ℝ≥0∞ :=
  ⨆ p, eLpNorm (d.sourceEntry hj X p) 128 ν₀

theorem physical_peak (hj : j < endIndex) (X : TangentV)
    (h : d.sourcePeak hj X ≠ ⊤) :
    d.physicalReadings.D j X ≤ (d.sourcePeak hj X).toReal := by
  rw [d.reading_charge j hj.le,charge]
  apply ENNReal.toReal_mono h
  rw [Shot.blockNorm,sourcePeak]
  refine iSup_mono fun p => ?_
  change eLpNorm (d.sourceEntry hj X p) 128 (d.pointLaw j) ≤ _
  exact eLpNorm_mono_measure _ Measure.restrict_le_self

theorem sourcePeak_finite (hj : j < endIndex) (X : TangentV)
    (hh : ∀ p : PT, Bound ν₀ 256 (d.sourceEntry hj X p) H) :
    d.sourcePeak hj X ≠ ⊤ := by
  apply ne_of_lt
  refine lt_of_le_of_lt (b:=ENNReal.ofReal H) ?_ ENNReal.ofReal_lt_top
  unfold sourcePeak
  refine iSup_le fun p => ?_
  simpa only [Nat.cast_ofNat] using ((hh p).limit (by decide : 128 ≤ 256)).upper

theorem peak_cost (hj : j < endIndex) (X : TangentV)
    (h : d.sourcePeak hj X ≠ ⊤) (g : ℝ) :
    d.propagationCost X j g ≤
      (N^θ)^(1/8:ℝ)*((N^θ)⁻¹*(d.sourcePeak hj X).toReal + |d.physicalReadings.b j X|/g) := by
  have hn := zero_lt_one.trans d.fit.positive
  unfold propagationCost
  gcongr
  exact d.physical_peak hj X h

end Board
end Gauge
end Critical.Shield.Method.Vary
end
