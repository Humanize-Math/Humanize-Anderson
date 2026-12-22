import Critical.AnnulusFreePointClamp

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePointResidueFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 420000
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

local instance annulusFreePointResidueSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreePointResidueBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




theorem point_residue (hj : j < endIndex) (hr : Regime C N θ)
    (X : TangentV) (hshift : d.projectedShift hj.le X = 0)
    (L : Op →L[ℝ] ℝ) (G : (ℕ → Ω) → ℝ) (hg : Measurable G)
    {r : ℝ} (hh : Bound ν₀ 128 (fun z => L (d.rowDirection hj.le X z) - G z) r) :
    Bill (d.pointLaw (j+1)) (fun z => L (d.readRoot hj.le X z) - G z) r := by
  have ha := hh.mono_measure (Measure.restrict_le_self (s:=(h₀).safe (level s N θ (j+1))))
  have he := ha.upper
  simp only [Nat.cast_ofNat] at he
  refine ⟨hh.pos,(L.continuous.measurable.comp (d.readRoot_strong hj.le X).measurable).sub hg,
    le_trans ?_ he⟩
  apply le_of_eq
  apply eLpNorm_congr_ae
  filter_upwards [ae_restrict_mem ((h₀).safe_meas
    (s.scheduled d.fit d.small (show j+1 ≤ endIndex from hj)).bound),d.readRoot_eq hj hr X] with z hz hy
  have hz' := Shot.later_safe (h₀) (d.level_le hj (Nat.le_succ j) hr) hz
  have heq : d.seedEntry hj.le X = Reading.projected (d.seedEntry hj.le X) := sub_eq_zero.mp hshift
  rw [hy,rowRoot,d.row_direction_at hj.le X z hz',← heq]

end Board
end Gauge
end Critical.Shield.Method.Vary
