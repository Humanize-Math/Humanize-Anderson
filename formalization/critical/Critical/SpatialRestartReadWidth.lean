import Critical.SpatialRestartReadMove
import Critical.TangentSlotNearFinish
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance restartReadWidthFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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


local notation "rtime" => (fun i => Real.log (rad i))
local notation "indices" => (fun i => Mesh.firstFace (Gauge.grid s) (rtime i))
local notation "history" => Room.records (h₀) (r₀)

open Cubic.Warm


open Tangent.Even
local notation "Op" => UnitTorusOperator

open Shot.Thermal
local notation "H₀" => UnitTorusL2
local notation "Z₀" => (ℕ → Ω)
variable {i l : ℕ} {c : ℝ} {μ : Measure ((ℕ → Ω) × (ℕ → Ω))} [IsFiniteMeasure μ] {ℓ : ℕ}


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance restartReadWidthSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance restartReadWidthBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
variable {ρ : ℝ}
open Even.Pieces

local notation "size" => 15*(M*Real.log N)*rad j

omit [Nonempty Ω] in
theorem saved_prefix (hj : j < endIndex) (t : UnitTorus) (a : Local.Lattice.Site (Tangent.Radii.order N A θ j)) :
    SharedPrefix W (level s N θ j) (testing (size) (t + Local.Lattice.center a)) (d.savedLaw hj t a) := by
  refine ⟨Twin.first _ _,Twin.second _ _,?_⟩
  intro l hl u hu
  have hh : 0 < M*Real.log N := by
    have := (d.grids (k:=j+1) hj).width
    unfold Tangent.Radii.window at this
    linarith
  have he : testing (size) (t + Local.Lattice.center a) ⊆
      Metric.ball (t + Local.Lattice.center a) (16*(M*Real.log N)*rad j) :=
    Metric.closedBall_subset_ball (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_right (by norm_num) hh) (d.fit.pos hj.le))
  apply d.saved_test hj t a hl
  filter_upwards [hu] with x hx hn
  exact hx fun ha => hn (he ha)

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem saved_width (h : Regime C N θ) (hj : j < endIndex) (hm : 2 ≤ M*Real.log N)
    (a : Fin j) :
    let δ := 8*(annulus N θ:ℝ)
    (size)/2 + δ/lattice N A θ j a + δ/2/lattice N A θ j a ≤ size := by
  let L := (annulus N θ:ℝ)
  have hn := d.fit.positive
  have hh₀ : 0 ≤ N^(θ/2)/2 := by have := zero_lt_one.trans hn; positivity
  have h₁ : L ≤ N^θ/2 :=
    (Nat.floor_le hh₀).trans (div_le_div_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le hn.le (half_le_self h.power.le)) zero_le_two)
  have hi := a.isLt.trans hj
  have h₂ : L*rad a ≤ rad j :=
    (mul_le_mul_of_nonneg_right h₁ (d.fit.pos hi.le).le).trans
      (((le_div_iff₀ (d.fit.pos hi.le)).mp (d.fit.ratio hi).1).trans
        (d.fit.site_le h a.isLt hj.le))
  have h₃ := mul_le_mul_of_nonneg_right hm (d.fit.pos hj.le).le
  intro δ
  rw [div_right_comm δ 2,div_eq_mul_inv _ (lattice N A θ j a:ℝ),lattice,inv_order hi]
  change ((size)/2 + 8*L*rad a + 8*L*rad a/2) ≤ size
  linarith only [h₂,h₃,d.fit.pos hj.le]

end Board
end Gauge
end Critical.Shield.Method.Vary
