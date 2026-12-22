import PaperAlignment.PowerLensPrefixMotion
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensPrefixAllFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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

open scoped ProbabilityTheory
variable {k n l : ℕ} {δ : ℝ} (hδ : 0 < δ)

theorem prefix_response_all (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ l)
    (hl : ∀ i < k, level s N θ i ≤ l) :
    ∀ᵐ z ∂(ν₀).prod ν₀, d.U hk X j (prefixJoin l z) = d.U hk X j z.1 := by
  have he := (d.motion_off hk X (l+1)).mpr (fun i hi => Nat.lt_succ.mpr (hl i hi))
  filter_upwards [(d.motion hk X).prefix_response he hj] with z hz
  exact congrArg (fun T => Shot.factor A (r₀) w.2.1.2.1 X • T) hz

theorem prefix_short_all (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    (ht : y ∈ s.grid.arc j) (hl : ∀ i < k, level s N θ i ≤ j) (p : PT) :
    ∀ᵐ z ∂(ν₀).prod ν₀, d.shortRowEntry hδ hk X hj ht p (prefixJoin j z) =
      d.shortRowEntry hδ hk X hj ht p z.1 :=
  d.prefix_short hδ hk X hj ht le_rfl (d.prefix_response_all hk X le_rfl hl) p

/-- All generated rows before the incoming face may be retained.
Only finite source information in the ball is required in the approximant. -/
theorem prefix_short_all_local (hk : k ≤ endIndex) (X : TangentV)
    (hr : Regime C N θ) (hj : j ≤ s.grid.k) (ht : y ∈ s.grid.arc j)
    (ht' : rad k ≤ Real.exp y) (p : PT) {r : ℝ} (hn : n ≠ 0)
    (h : let V := d.shortRowEntry hδ hk X hj ht p
         Bound ν₀ n (fun z => V z - (ν₀)[V | (rawInfo W (testing r p.1)).space] z) H) :
    ∃ Z : (ℕ → Ω) → ℂ, Measurable[sourceInfo W j p.1 r] Z ∧
      Bound ν₀ n (fun z => d.shortRowEntry hδ hk X hj ht p z - Z z) H := by
  have hl : ∀ i < k, level s N θ i ≤ j := by
    intro i hi
    refine (d.level_le hk hi.le hr).trans (s.grid.first_le ?_)
    exact ((Real.log_le_iff_le_exp (d.fit.pos hk)).mpr ht').trans ht.2
  exact prefix_slice hn (d.prefix_short_all hδ hk X hj ht hl p)
    stronglyMeasurable_condExp.measurable h

end Board
end Gauge
end Critical.Shield.Method.Vary
end
