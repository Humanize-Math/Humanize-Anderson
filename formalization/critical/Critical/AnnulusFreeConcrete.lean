import Critical.AnnulusFreeAtlas
import Critical.AnnulusFreeBinding
import Critical.AnnulusFreeProbeLaw
import Critical.AnnulusEvenScan

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularWhirlCellsFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularWhirlCellsSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularWhirlCellsBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric


theorem row_window (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {r : ℝ} (hw : 16*(M*Real.log N)/(ord:ℝ) ≤ r) :
    Measurable[(OffBall.regions W).completed.info (closedBall (FreeSum.tile t i) r)]
      (d.rowValue hj X t i) := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  apply a.inside W S (d.rowTag hj i) t
  intro u l
  let P' := d.pairs (k:=j+1) hj
  let p := d.rowTag hj i
  have hh := (tube (endLevel) (P'.level p) (P'.center p t) (P'.radius p)).mem.mp
    (Window.include_mem (tube_open (endLevel) _ _ (P'.width p)) u) l
  filter_upwards [hh] with z hz
  intro he
  apply hz
  simp only [tube]
  split
  · exact fun hz => he (closedBall_subset_closedBall hw (ball_subset_closedBall hz))
  simp

theorem row_extreme (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {π : ℝ} (h : Even.Bound ν₀ 128 ((d.walk X (j+1) j).read (FreeSum.tile t i)) (π/Shot.factor A (r₀) w.2.1.2.1 X)) :
    FreeSum.Bill ν₀ (fun z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) (π+π) := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  let b := scan (d.walk X (j+1)) N θ (j+1)
  have he := b.conditional_even W ((h₀).channels (endLevel)) S (d.rowTag hj i) t
    (by decide : (128:ℕ) ≠ 0) h
  have hm : Measurable (d.rowValue hj X t i) :=
    ((a.realize W S).tested (d.rowTag hj i)).comp (measurable_const.prodMk measurable_id)
  have hh : FreeSum.Bill ν₀ (d.rowValue hj X t i) (π/Shot.factor A (r₀) w.2.1.2.1 X + π/Shot.factor A (r₀) w.2.1.2.1 X) :=
    ⟨he.pos,hm,by simpa only [Nat.cast_ofNat] using he.upper⟩
  have hc : 0 < Shot.factor A (r₀) w.2.1.2.1 X := Shot.factor_pos A (r₀) w.2.1.2.1 X
  refine (hh.scale (Shot.factor A (r₀) w.2.1.2.1 X)).mono ?_
  rw [abs_of_pos hc,← add_div,mul_div_cancel₀ _ hc.ne']

theorem row_primitive (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁)
    {π : ℝ} (hy : FreeSum.Bill ν₀ (fun z => Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z) π) :
    FreeSum.Bill ν₀ (fun z => ‖Shot.factor A (r₀) w.2.1.2.1 X • d.rowGradient hj X t i z‖) (Turn.stop*π) := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  let u : Step (L₁) := fun _ => (false,⟨0,(d.grids (k:=j+1) hj).annulus⟩)
  let p := FreeSum.finalLink (lag) i u
  have hp : p ∈ S.active := by
    change p ∈ edges (lag) (L₁)
    rw [edges,Finset.mem_image]
    exact ⟨⟨Fin.last j,i,u⟩, Finset.mem_univ _,rfl⟩
  exact a.primitive_bound W S p hp t (c:=Shot.factor A (r₀) w.2.1.2.1 X) (B:=π) hy

theorem row_zero (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁) :
    (∫ z, Shot.factor A (r₀) w.2.1.2.1 X * d.rowValue hj X t i z ∂ν₀) = 0 := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  rw [integral_const_mul,show (∫ z, d.rowValue hj X t i z ∂ν₀) = 0 from
    a.centered W S (d.rowTag hj i) t, mul_zero]

end Board
end Gauge
end Critical.Shield.Method.Vary
