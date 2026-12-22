import Critical.AnnulusFreeAngles
import Critical.AnnulusFreeCurrent

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlFormulaFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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




open Even.Pieces
local notation "D₀" => Directions (endLevel+1)
local notation "ord" => Tangent.Radii.order N A θ j
local notation "lag" => lattice N A θ (j+1)
local notation "L₁" => annulus N θ
local notation "C₁" => FreeSum.Cell (ord)

local instance annularWhirlFormulaSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlFormulaBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


attribute [local instance] Room.dual

def rowPotential (hj : j ≤ endIndex) (z : ℕ → Ω) :=
  -(s.scheduled d.fit d.small hj).observedMode 0 w z

def rowFunctional (hj : j ≤ endIndex) (z : ℕ → Ω) : D₀ →L[ℝ] ℝ :=
  -((s.scheduled d.fit d.small hj).modeFunctional h₀ 0 z).comp
    (d.freeRowRate (level s N θ j) z)

theorem row_identity (hj : j < endIndex) (X : TangentV) (ha : 1 ≤ A) :
    ∀ᵐ t ∂(volume : Measure UnitTorus), ∀ i : C₁,
    Integrable (fun z => d.rowFunctional hj.le z (d.rowGradient hj X t i z)) ν₀ ∧
    Integrable (fun z => d.rowValue hj X t i z * d.rowPotential hj.le z) ν₀ ∧
    (∫ z, d.rowFunctional hj.le z (d.rowGradient hj X t i z) ∂ν₀) =
      ∫ z, d.rowValue hj X t i z * d.rowPotential hj.le z ∂ν₀ := by
  let p := s.scheduled d.fit d.small hj.le
  let a := d.motion (k:=j+1) hj X
  obtain ⟨e⟩ := a.swirls ha
  have he : level s N θ j ≤ endLevel := s.grid.first_le ((d.radius_upper hj.le).trans (by
    rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
    exact (s.endShot d.fit d.small).arc.2))
  have hr := e.at_mode p he
  filter_upwards [hr] with t ht
  intro i
  let u : Step (L₁) := fun _ => (false,⟨0,(d.grids (k:=j+1) hj).annulus⟩)
  let k := FreeSum.finalLink (lag) i u
  have hk : k ∈ a.perturb.active t := by
    change k ∈ edges (lag) (L₁)
    rw [edges,Finset.mem_image]
    exact ⟨⟨Fin.last j,i,u⟩, Finset.mem_univ _,rfl⟩
  obtain ⟨h₁,h₂,h₃⟩ := ht k hk
  unfold rowFunctional rowPotential
  simp only [ContinuousLinearMap.neg_apply,mul_neg,integral_neg]
  exact ⟨h₁.neg,h₂.neg,congrArg Neg.neg h₃⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
