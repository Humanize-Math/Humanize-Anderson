import PaperAlignment.EarlierNearPrice
import PaperAlignment.EarlierNearDifference
import PaperAlignment.EarlierStep

/-! Actual motion price on an observation cell. The loss is quadratic in the scale ratio. -/
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance iEarlierNearActualMeasurable : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance iEarlierNearActualBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))



local notation "Q₀" => allowance N θ




open Room Even

theorem earlier_motion_cell (hj : j < endIndex) [NeZero (ord)]
    (h : ∀ t, d.Genuine hj X H t) (hl : 1 ≤ Real.log N)
    (hc : Clearance N θ (c₁) (ord) (L₁))
    (hcol : colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    (hg : 0 < g) (hr : 0 ≤ ((load₀).D j X + reserve N H/2))
    (hd : g/4 ≤ |d.rowDen hj|) {r : ℝ} (ht : r ≤ (σ₁)/4)
    (hr₁ : 0 < r) (hr₂ : r ≤ 1) {s₁ : ℝ} (hs : 0 < s₁) (a : Seed.Cover s₁) (i : Fin a.n) :
    Bound ν₀ 128 (fun z => crudeCell a i (d.annularVelocity hj X z))
      ((2*(s₁/r+2)+1)^2 * ((Q₀)^6*((N^θ)⁻¹*(((load₀).D j X + reserve N H/2))/g))) := by
  obtain ⟨b⟩ := Seed.cover hr₁
  have hm : AEStronglyMeasurable (d.annularVelocity hj X) (ν₀) :=
    ((d.direction_meas hj X).comp_measurable measurable_swap).integral_prod_right'.aestronglyMeasurable
  exact motion_larger_cell b a i hr₁ hr₂ hs _ hm (by decide : (64:ℕ) ≠ 0)
    (fun x => d.earlier_step_average hj x h hl hc hcol hg hr hd ht)

end Board
end Gauge
end Critical.Shield.Method.Vary