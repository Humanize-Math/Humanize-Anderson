import PaperAlignment.PowerLensPrefixSlice
import PaperAlignment.PowerLensPrefixJet
import PaperAlignment.PowerLensGlobal
import PaperAlignment.PowerCrudeLocalized
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcLensPrefixRowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open private same_row_global from PaperAlignment.PowerCrudeLocalized
open scoped ProbabilityTheory
variable {k n l : ℕ} {δ : ℝ} (hδ : 0 < δ)

theorem prefix_running (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    (ht : y ∈ s.grid.arc j) (hl : j ≤ l)
    (hU : ∀ᵐ z ∂(ν₀).prod ν₀, d.U hk X j (prefixJoin l z) = d.U hk X j z.1) :
    ∀ᵐ z ∂(ν₀).prod ν₀, d.runningRow hk X hj ht (prefixJoin l z) =
      d.runningRow hk X hj ht z.1 := by
  filter_upwards [(h₀).prefix_potential hl,(h₀).prefix_tangent d.room hj hl,hU]
    with z hp hj' hu
  let a := (h₀).contact hj ht
  have hh : a.b.V (prefixJoin l z) = a.b.V z.1 := by
    rw [(h₀).potential,(h₀).potential] at hp
    exact hp
  simp only [runningRow,hj',hu]
  exact same_row_global _ _ hh

theorem prefix_short (hk : k ≤ endIndex) (X : TangentV) (hj : j ≤ s.grid.k)
    (ht : y ∈ s.grid.arc j) (hl : j ≤ l)
    (hU : ∀ᵐ z ∂(ν₀).prod ν₀, d.U hk X j (prefixJoin l z) = d.U hk X j z.1) (p : PT) :
    ∀ᵐ z ∂(ν₀).prod ν₀, d.shortRowEntry hδ hk X hj ht p (prefixJoin l z) =
      d.shortRowEntry hδ hk X hj ht p z.1 := by
  filter_upwards [d.prefix_running hk X hj ht hl hU] with z hz
  simp only [shortRowEntry,hz]

theorem prefix_short_initial (X : TangentV) (hj : j ≤ s.grid.k) (ht : y ∈ s.grid.arc j)
    (p : PT) :
    ∀ᵐ z ∂(ν₀).prod ν₀, d.shortRowEntry hδ (Nat.zero_le _) X hj ht p (prefixJoin j z) =
      d.shortRowEntry hδ (Nat.zero_le _) X hj ht p z.1 := by
  refine d.prefix_short hδ (Nat.zero_le _) X hj ht le_rfl ?_ p
  simp only [d.U_first,Pi.zero_apply,Filter.eventually_true]

/-- Every mean-free local estimate for the actual first row admits a
representative measurable with respect to the finite incoming levels. -/
theorem prefix_short_initial_local (X : TangentV) (hj : j ≤ s.grid.k) (ht : y ∈ s.grid.arc j)
    (p : PT) {r : ℝ} (hn : n ≠ 0)
    (h : let V := d.shortRowEntry hδ (Nat.zero_le _) X hj ht p
         Bound ν₀ n (fun z => V z - (ν₀)[V | (rawInfo W (testing r p.1)).space] z) H) :
    ∃ Z : (ℕ → Ω) → ℂ, Measurable[sourceInfo W j p.1 r] Z ∧
      Bound ν₀ n (fun z => d.shortRowEntry hδ (Nat.zero_le _) X hj ht p z - Z z) H :=
  prefix_slice hn (d.prefix_short_initial hδ X hj ht p) stronglyMeasurable_condExp.measurable h

end Board
end Gauge
end Critical.Shield.Method.Vary
end
