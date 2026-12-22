import Critical.AnnulusFreeApertureTrack
import Critical.AnnulusFreeRawUniform
import Critical.AnnulusFreeGradientPrice

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularProjectedColumnFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annularProjectedColumnSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularProjectedColumnBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))

private theorem column_compose {E D Z : Type} [MeasurableSpace Z] {μ : Measure Z}
    [NormedAddCommGroup D] [NormedSpace ℝ D]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : Z → D →L[ℝ] E} (h : Integrable T μ) (a : E →L[ℝ] ℝ) :
    Integrable (fun z => a.comp (T z)) μ :=
  ContinuousLinearMap.integrable_comp (𝕜:=ℝ) (H:=D →L[ℝ] E) (E:=D →L[ℝ] ℝ)
    (φ:=T) (ContinuousLinearMap.compL ℝ D E ℝ a) h


omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem fullRate_integrable (hj : j < endIndex) (v : View (ord) N θ)
    (t : UnitTorus) (i : C₁) :
    Integrable (d.fullRate hj v t i) (ν₀) := by
  exact column_compose (D:=(D₀)) (E:=(Op)) (T:=d.rowTest hj.le)
    (d.rowTest_integrable hj.le) (v.rawForm t i)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem raw_maximum [NeZero (ord)] (hr : d.RowBudget) (hj : j < endIndex)
    {v : View (ord) N θ} (hv : v.old = (1/(ord:ℝ))^2)
    (t : UnitTorus) (i : C₁) (z : ℕ → Ω) :
    ‖d.fullRate hj v t i z‖ ≤ Reading.report_bound.choose * (ord:ℝ)^6 * Shot.speed m A := by
  exact ((v.rawForm t i).opNorm_comp_le (d.rowTest hj.le z)).trans
    (mul_le_mul (v.raw_uniform hv t i) (d.rowTest_cost hr hj.le z)
      (norm_nonneg _) (mul_nonneg Reading.report_bound.choose_spec.1 (by positivity)))

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem column_maximum [NeZero (ord)] (hr : d.RowBudget) (hj : j < endIndex)
    {v : View (ord) N θ} (hv : v.old = (1/(ord:ℝ))^2)
    (h₁ : Reading.report_bound.choose ≤ N) (hq : Shortage N θ M)
    (hu : θ ≤ 1) (hl : 100 ≤ Real.log N)
    (t : UnitTorus) (i : C₁) (z : ℕ → Ω) :
    ‖d.cellRate hj t i z - d.fullRate hj v t i z‖ ≤ Real.exp ((historyExponent m+24)*A) ∧
    ‖d.fullRate hj v t i z‖ ≤ Real.exp ((historyExponent m+24)*A) := by
  have hh := hidden_cost (P:=historyExponent m) (hq.large.trans d.fit.low)
    d.fit.low h₁ (d.fit.order_high hl hj) (Nat.cast_nonneg _)
  have he := d.raw_maximum hr hj hv t i z
  exact ⟨(norm_sub_le _ _).trans ((add_le_add (d.track_maximum hr hj h₁ hq hu t i z) he).trans hh),
    he.trans ((le_add_of_nonneg_left (Real.exp_pos _).le).trans hh)⟩

end Board
end Gauge
end Critical.Shield.Method.Vary
