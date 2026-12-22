import PaperAlignment.PowerLensSlideReadCenter
import PaperAlignment.PowerLensSlideBeamPhysical

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slideBeamReadCurrentFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 300000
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

local instance slideBeamReadCurrentSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slideBeamReadCurrentBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)

set_option Elab.async false
open Shot Even
variable {dP : ℝ}

variable {σ : ℝ} (hσ : 0 < σ)
theorem current_integrable_beam (hj : j ≤ endIndex) (hk : k ≤ endIndex)
    (hh : d.ShortPointOrders hσ X 128 H) :
    Integrable (d.current hj hk X) ν₀ := by
  let e := s.scheduled d.fit d.small hj
  let a := (h₀).contact e.bound e.arc
  have ha := a.positive
  have hp := a.base_pos
  have hi := (((hh hk e.bound e.arc).1.2 1 (by norm_num)).1.integrable (by norm_num))
  have he : d.current hj hk X = fun z =>
      ((a.S/(a.base^2):ℝ):ℂ) • d.rawDerivative hk X e.bound e.arc z := by
    funext z
    have he : d.current hj hk X z = d.runningRow hk X e.bound e.arc z :=
      (d.runningRow_block hk X e z).symm
    rw [he]
    unfold rawDerivative runningRow
    dsimp only
    rw [Shot.sandwich,smul_smul,←Complex.ofReal_mul]
    congr 2
    change -(a.base^2)⁻¹ = a.S/a.base^2 * (-a.S⁻¹)
    field_simp
    <;> ring
  rw [he]
  exact hi.smul ((a.S/(a.base^2):ℝ):ℂ)

theorem carry_integrable_beam (hj : j < endIndex)
    (hh : d.ShortPointOrders hσ X 128 H) :
    Integrable (fun z => Reading.carry (d.site (j:=j+1) hj) (d.site hj.le)
      (d.current hj.le hj X z)) ν₀ := by
  have hi := d.current_integrable_beam hσ hj.le hj hh
  let a := d.site (j:=j+1) hj
  let b := d.site hj.le
  let Z := Reading.bridge a b
  have he : Integrable (fun z => Z * d.current hj.le hj X z * Z) ν₀ :=
    (hi.const_mul Z).mul_const Z
  exact he.smul (((b.base/a.base)^2:ℝ):ℂ)

end Board
end Gauge
end Critical.Shield.Method.Vary
end


