import Critical.AnnulusFreeBinding
import Critical.AnnulusFreeTwinNoise
import Critical.AnnulusFreeReceipt
import Critical.AnnulusEssential



noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularTwinRawFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularTwinRawSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularTwinRawBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))


open Shot.Backheat Room


theorem row_cap (hj : j < endIndex) (X : TangentV) (t : UnitTorus) (i : C₁) :
    ∀ᵐ z ∂ν₀, |d.rowValue hj X t i z| ≤ 2*Real.exp (10*A) ∧
      ‖d.rowGradient hj X t i z‖ ≤ Turn.stop*(2*Real.exp (10*A)) := by
  let S := (d.pairs (k:=j+1) hj).stencil (endLevel)
  let a := (d.motion (k:=j+1) hj X).measures
  let u : Lattice.Step (L₁) := fun _ => (false,⟨0,(d.grids (k:=j+1) hj).annulus⟩)
  let p := FreeSum.finalLink (lag) i u
  have hp : p ∈ S.active := by
    change p ∈ edges (lag) (L₁)
    rw [edges,Finset.mem_image]
    exact ⟨⟨Fin.last j,i,u⟩, Finset.mem_univ _,rfl⟩
  have hm : ∀ᵐ z ∂ν₀, |d.rowValue hj X t i z| ≤ 2*Real.exp (10*A) := by
    filter_upwards [(a.realize W S).local_test (d.rowTag hj i) t] with z hz
    change |(a.realize W S).Y (d.rowTag hj i) t z| ≤ _
    rw [hz,two_mul]
    exact a.bound_F W S _ _ _
  obtain ⟨b,hr,hi,_⟩ := a.single W S t p hp
  exact hm.and (b.primitive_essential hr hi (by positivity) hm)

theorem row_cap_scaled (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hh : 0 ≤ H) (hv : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H) :
    ∀ᵐ z ∂ν₀, |(Shot.factor A (r₀) w.2.1.2.1 X)*d.rowValue hj X t i z| ≤ 2*Real.exp (10*A)*(Real.exp (13*A)*H) ∧
      ‖(Shot.factor A (r₀) w.2.1.2.1 X) • d.rowGradient hj X t i z‖ ≤ Turn.stop*(2*Real.exp (10*A)*(Real.exp (13*A)*H)) := by
  have ht := Turn.stop_nonneg
  by_cases hx : forward (r₀) w.2.1.2.1 X = 0
  · have hy := d.row_extreme hj X t i (d.idle_row_charge hj hx _)
    rw [zero_add] at hy
    have hp := d.row_primitive hj X t i hy
    rw [mul_zero] at hp
    filter_upwards [hy.vanish,hp.vanish] with z hz hu
    change (Shot.factor A (r₀) w.2.1.2.1 X)*d.rowValue hj X t i z = 0 at hz
    change ‖(Shot.factor A (r₀) w.2.1.2.1 X) • d.rowGradient hj X t i z‖ = 0 at hu
    rw [hu,hz,abs_zero]
    exact ⟨by positivity,by positivity⟩
  have hf : (Shot.factor A (r₀) w.2.1.2.1 X) ≤ Real.exp (13*A)*H := (balancing_norm s.pos.le hx).trans hv
  have hp := Shot.factor_pos A (r₀) w.2.1.2.1 X
  filter_upwards [d.row_cap hj X t i] with z hz
  rw [abs_mul,abs_of_pos hp,norm_smul,Real.norm_of_nonneg hp.le]
  constructor
  · rw [mul_comm (Shot.factor A (r₀) w.2.1.2.1 X)]
    exact mul_le_mul hz.1 hf hp.le (by positivity)
  rw [mul_comm (Shot.factor A (r₀) w.2.1.2.1 X),←mul_assoc]
  exact mul_le_mul hz.2 hf hp.le (by positivity)

end Board
end Gauge
end Critical.Shield.Method.Vary
