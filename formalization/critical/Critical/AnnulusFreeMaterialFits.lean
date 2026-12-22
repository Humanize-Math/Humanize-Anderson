import Critical.AnnulusFreeMaterialResponse
import Critical.AnnulusFreeGround
import Critical.MeterSensorJets

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularCycleRateFitsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularCycleRateFitsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularCycleRateFitsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


local instance annularCycleFitsVolume :
    IsProbabilityMeasure (volume : Measure UnitTorus) := ⟨by rw [torusVolume4]; norm_num⟩

local notation "c₁" => 256*(1+|M|)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem physical_rates : (h₀).FrozenMatch :=
  ⟨fun _i hi z => (h₀).layer_sensor hi.le z,
    fun _i hi z v => (h₀).frozenJet_eq hi v s.surface z⟩

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem preserved_safe (hm : MovingProbes m) (k : ℕ)
    (he : d.good = (h₀).safe k) : d.Preserved := by
  intro x π
  filter_upwards [(h₀).moved_data π] with z hz
  rw [he]
  exact (hz.safe hm k).symm

def MaterialRows (X : TangentV) (j : ℕ) (g H : ℝ) : Prop :=
  ∀ (hp : GreenSum.Room N θ (GreenSum.roomCost β)) (hj : j < endIndex),
    letI := d.slice_pos hj
    let v := d.exactView hj hp
    ∀ᵐ t ∂(volume : Measure UnitTorus),
      ∀ H₁ : Set (ℕ → Ω), MeasurableSet H₁ → (∀ᵐ z ∂ν₀, z ∈ H₁) →
      let bY := fun i z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z
      let bp := fun i z => Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z
      let bD := d.cellScreen hj t H₁ (c₁*Real.log N/(Tangent.Radii.order N A θ j : ℝ)) (localCap N θ/8*g)
      ∀ b : Response (ν₀) (Tangent.Radii.order N A θ j) (D₀),
        b.Y = bY → b.primitive = bp → b.basis = d.rowBasis hj t → b.D = bD →
        ∃ f : Fitted (OffBall.regions W) H₁ t (c₁)
          ((load₀).D j X + reserve N H/2) g (d.rowDen hj)
          ((reserve N H/2)/(2+4*v.envelope)) (localCap N θ) H (d.slice_order hj)
          v (d.rowNoise hj t) b (d.readRoot hj.le X) (d.rowTest hj.le)
          ((h₀).safe (level s N θ (j+1))) (d.rowBackground hj.le)
          (d.rowDirection hj.le X), f.ℓ = M*Real.log N

variable {d}
theorem MaterialRows.projected (h : d.MaterialRows X j g H)
    (hm : MovingProbes m) (hs : d.Preserved)
    (hc : 0 ≤ localCap N θ) (hg : 0 ≤ g) : d.ProjectedRows X j g H := by
  intro hp hj
  letI := d.slice_pos hj
  filter_upwards [h hp hj] with t ht
  intro H₁ h₁ hh
  let b := d.paidResponse hm d.physical_rates hs hj X t h₁ hh
    (c₁*Real.log N/(ord:ℝ)) (show 0 ≤ localCap N θ/8*g by positivity)
  exact ⟨b,rfl,rfl,rfl,ht H₁ h₁ hh b rfl rfl rfl rfl⟩


end Board
end Gauge
end Critical.Shield.Method.Vary
