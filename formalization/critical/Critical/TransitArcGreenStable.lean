import Critical.TransitArcGreenHalf
import Critical.TransitArcGreenSmall
import Critical.TransitArcGreenSplit
import Critical.TransitArcGreenDiscount
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance transitArcGreenStableFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Even.Pieces
variable {n D : ℕ}

def insideRefresh (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (y : UnitTorus) (ρ : ℝ) :=
  Twin.law (ν₀) (rawInfo W (Metric.closedBall y ρ)ᶜ).le

/-- Stability is needed only for a pair that is quiet at the coarser scales
near the disclosed ball. The exceptional set can depend on both centers. -/
def PressureStability (hj : j < endIndex) (κ ρ c : ℝ) (n : ℕ) : Prop :=
  ∀ y x : UnitTorus, ∃ F : Set ((ℕ → Ω) × (ℕ → Ω)),
    (insideRefresh W y ρ).real F ≤ Real.exp (-(256*(c+2))*A)/8 ∧
    ∀ᵐ z ∂insideRefresh W y ρ, z ∉ F →
      (h₀).Quiet (ind j) n y z.1 → (h₀).Quiet (ind j) n y z.2 →
      Green.pressure (d.site hj.le) z.1 x (rad (j+1)) κ ≤
        Green.pressure (d.site hj.le) z.2 x (rad (j+1)) κ + N^(-1/3:ℝ)/2

omit [Nonempty Ω] in
theorem green_stable_test (hj : j < endIndex)
    (ht : ∀ x, (ν₀).real (d.halfExcess hj κ x) ≤ Real.exp (-greenRate D A*A)/8)
    (ha : ∀ (y : UnitTorus) (V : Set (ℕ → Ω)),
      MeasurableSet[(rawInfo W (Metric.closedBall y ρ)).space] V →
      (ν₀).real ({z | ¬ (h₀).Quiet (ind j) n y z} ∩ V) ≤
        Real.exp (-greenRate D A*A)/16 * (ν₀).real V + Real.exp (-(256*(c+2))*A)/16)
    (hd : d.PressureStability hj κ ρ c n) :
    d.LocalPressure hj κ ρ c D := by
  intro y S hS x
  obtain ⟨F,hF,h⟩ := hd y x
  let U := Metric.closedBall y ρ
  have hi : Indep (rawInfo W U).space (rawInfo W Uᶜ).space (ν₀) :=
    rawRead_indep W disjoint_compl_right
  refine Twin.refreshed_small (rawInfo W Uᶜ).le (rawInfo W U).le hi hS
    (d.halfExcess_meas hj κ x) (d.excessive_meas hj κ x) (F:=F)
    (Real.exp_pos _).le (ht x) hF (ha y) ?_
  filter_upwards [h] with z hz hf h₁ h₂ he
  have hu := hz hf (not_not.mp h₁) (not_not.mp h₂)
  change N^(-1/3:ℝ) < Green.pressure (d.site hj.le) z.1 x (rad (j+1)) κ at he
  change N^(-1/3:ℝ)/2 < Green.pressure (d.site hj.le) z.2 x (rad (j+1)) κ
  linarith only [hu,he]

end Board
end Gauge
end Critical.Shield.Method.Vary
