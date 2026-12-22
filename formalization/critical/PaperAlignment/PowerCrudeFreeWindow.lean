import PaperAlignment.PowerCrudeFreeCodec
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance pcFreeWindowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

open Even.Pieces Metric
local notation "ord" => Tangent.Radii.order N A θ j
local notation "C₁" => FreeSum.Cell (ord)
local notation "ell" => M*Real.log N
local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)

/-- Raw white-noise data in the ball of radius eight cutoffs about a
nearby point can be recovered modulo null sets from the tape of the cell.
This includes the current level and excludes every later auxiliary field. -/
theorem source_window (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    {u : UnitTorus} (hu : dist u (tile t i) ≤ 3/2*((ell)*rad j)) :
    sourceInfo W (level s N θ j) u (8*(ell)*rad j) ≤ rawFill ν₀ (d.localRead hj t i) := by
  let g := d.pairs (k:=j+1) hj
  let p := d.rowTag hj i
  have hmatch := Window.matches W ((h₀).channels (endLevel))
    (tube_open (endLevel) (g.level p) (g.center p t) (g.width p))
  have hl : level s N θ j ≤ endLevel := by
    exact s.grid.first_le ((d.radius_upper hj.le).trans (by
      rw [show -A/100 = -Critical.Budget.a*A by unfold Critical.Budget.a; ring]
      exact (s.endShot d.fit d.small).arc.2))
  have hw : 0 < 16*(ell) := (d.grids (k:=j+1) hj).width
  have hr := d.fit.pos hj.le
  have he : 0 < (ell)*rad j := mul_pos (by linarith only [hw]) hr
  refine sourceInfo_le hmatch ?_
  intro l h
  have he' : l < (endLevel)+1 := Nat.lt_succ_of_le (h.trans hl)
  change closedBall u (8*(ell)*rad j) ⊆
    (tube (endLevel) (level s N θ j) (tile t i) (16*(ell)/(ord:ℝ))).parts l
  simp only [Window.parts,dif_pos he',tube,if_pos h,div_eq_mul_inv,inv_order hj]
  intro y hy
  exact mem_ball.mpr (by linarith only [mem_closedBall.mp hy,hu,dist_triangle y u (tile t i),he])

end Board
end Gauge
end Critical.Shield.Method.Vary
end
