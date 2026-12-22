import Critical.TransitArcGreenMotion
import Critical.AnnulusFreeReceipt
import Critical.AnnulusFreeTwinDirection
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance arcGreenLiveFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance arcGreenLiveSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance arcGreenLiveBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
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
open Even
variable {κ Y : ℝ}

theorem green_old_from_patterns (hj : j < endIndex) (hr : Regime C N θ)
    {v : View (ord) N θ} (hv : v.old = (d.site hj.le).S)
    (hb : d.RowBudget) (h₁ : Reading.report_bound.choose ≤ N)
    (hq : Shortage N θ M) (hθ : 0 ≤ θ) (hu : θ ≤ 1) (hg : 0 < g) (hM : 1 ≤ M)
    (hc : Clearance N θ (c₁) (ord) (L₁))
    (hk : FreeSum.colours (FreeSum.depth N (c₁))^2 ≤ Q₀)
    (hd₀ : g/4 ≤ |d.rowDen hj|) (hH : 0 ≤ H) (hD : (load₀).D j X ≤ H)
    (hret : d.Retention) (hs : d.SafeCost) (hn : 64 ≤ N) (hl : 100 ≤ Real.log N)
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hw : normalPrice ≤ Q₀) (hx : 1 ≤ g*A)
    (hσ : normal256 ≤ N) (hτ : Turn.stop ≤ N)
    (ha : ∀ᵐ t ∂(volume : Measure UnitTorus), ∃ κ Y, d.Patterns hj v t g κ Y) (p : PT) :
    Bound (d.pointLaw (j+1)) 128
      (fun z => Reading.report (d.site hj.le).positive (d.current (k:=j+1) hj.le hj X z) p)
      (10*H) := by
  letI := d.slice_pos hj
  exact d.green_motion hj hr hv hb h₁ hq hθ hu hg hM hc hk hd₀ hH hD
    (d.genuine hret hs hj hn hH hf hq hw)
    (fun t => d.step_256 hj t hn hl hH hf hg hx hd₀ hσ hτ) ha p

end Board
end Gauge
end Critical.Shield.Method.Vary
