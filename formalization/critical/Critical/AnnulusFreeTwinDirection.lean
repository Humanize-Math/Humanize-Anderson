import Critical.AnnulusFreeTwinRaw
import Critical.AnnulusFreeMaterialBill
import Critical.AnnulusFreeCoordinate
import Critical.AnnulusFreeCurrent



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularTwinDirectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularTwinDirectionSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularTwinDirectionBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))


theorem step_256 [NeZero (ord)] (hj : j < endIndex)
    (t : UnitTorus) (hn : 64 ≤ N) (hl : 100 ≤ Real.log N)
    (hh : 0 ≤ H) (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hg : 0 < g) (hx : 1 ≤ g*A) (hd : g/4 ≤ |d.rowDen hj|)
    (h₁ : normal256 ≤ N) (h₂ : Turn.stop ≤ N) :
    Even.Bound (ν₀) 256 (fun z => d.stepDirection hj X z t) (Real.exp (36*A)*H) := by
  let c := Shot.factor A (r₀) w.2.1.2.1 X
  have he : (fun z => d.stepDirection hj X z t) = whirl (d.slice_order hj)
      (fun i z => c*d.rowValue hj X t i z) (d.rowNoise hj t) (d.rowBasis hj t)
      (fun i z => c • d.rowGradient hj X t i z) (d.rowDen hj) :=
    funext fun z => (whirl_scale _ _ _ _ _ _ _ z).symm
  have hp : (0:ℝ) < ord := by exact_mod_cast NeZero.pos (ord)
  have ht := Turn.stop_nonneg
  have hnorm (i : C₁) : ‖d.rowBasis hj t i‖ = 1 :=
    test_one (endLevel) (FreeSum.tile t i) (inv_pos.mpr hp)
  rw [he]
  refine Even.Bound.mono ?_ (cost_total hn d.fit.low hh hg hx hd h₁ h₂ (d.fit.order_high hl hj))
  refine whirl_large (d.slice_order hj) _ _ _ _ (d.grids (k:=j+1) hj).annulus
    (fun i => (hnorm i).le) (by positivity) (by positivity) ?_
    (fun i => (d.projected_mem hj X t i).1) (fun i => d.row_cap_scaled hj t i hh hv)
    (fun i => scalar_256 W _ (hnorm i))
  intro i
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  exact measurable_const.mul (((a.realize W S).tested (d.rowTag hj i)).comp
    (measurable_const.prodMk measurable_id))

end Board
end Gauge
end Critical.Shield.Method.Vary
