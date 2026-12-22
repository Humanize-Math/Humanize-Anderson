import Critical.AnnulusFreeTwinTrack
import Critical.AnnulusFreeTwinDrop








noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annularTwinRowFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1600000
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

local instance annularTwinRowSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annularTwinRowBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical
open FreeSum
variable {x : UnitTorus} (π : Coupling W (shiftNoise x))


open Metric
local notation "c₁" => 256*(1+|M|)
local notation "σ₁" => c₁*Real.log N/(ord:ℝ)


local notation "K₀" => localCap N θ
local notation "M₀" => Real.exp ((historyExponent m+18)*A)
local notation "D₁" => Real.exp (-256*((historyExponent m+62)*A))



local notation "u₀" => Real.exp (-((historyExponent m+62)*A))

local notation "Q₀" => allowance N θ

theorem test_cost_low (hq : Shortage N θ M) (hu : θ ≤ 1) :
    View.testCost (M*Real.log N) ≤ N := by
  have ht := Turn.stop_nonneg
  exact le_trans (le_mul_of_one_le_left (View.testCost_nn _)
    (show 1 ≤ 4*(1+Turn.stop) by linarith)) (hq.budget.trans (cap_small hq hu))

variable {d} {κ Y : ℝ}

omit [Nonempty Ω] in
theorem Patterns.traces [NeZero (ord)] (hj : j < endIndex)
    {v : View (ord) N θ} {t : UnitTorus} (h : d.Patterns hj v t g κ Y)
    (he : ∀ i T, d.cellProbe hj t i T = v.cellMean (M*Real.log N) t T i)
    (hr : d.RowBudget) (h₁ : Reading.report_bound.choose ≤ N) (hq : Shortage N θ M)
    (hu : θ ≤ 1) (hg : 0 < g) (hM : 1 ≤ M) :
    TraceFees (s:=s) (j:=j) (N:=N) (θ:=θ) (M:=M) t g κ (d.cellRate hj t) := by
  obtain ⟨S,hS,hd,hz,hpair⟩ := h.regular
  have hcap := zero_lt_one.trans_le hq.low
  have hcost := h.cost.trans (div_le_div_of_nonneg_right (cap_small hq hu)
    (by norm_num : (0:ℝ) ≤ 16))
  refine ⟨h.positive,h.small,?_,d.track_maximum hr hj h₁ hq hu t,
    S,hS,hd,?_,?_,?_⟩
  · intro i
    exact ((ContinuousLinearMap.compL ℝ (D₀) (Op) ℝ (d.cellProbe hj t i)).continuous).comp_stronglyMeasurable
      (d.rowTest_regular hj.le).1
  · intro i
    filter_upwards [hz] with z hz
    intro hs'
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) ?_
    intro u
    change |d.cellProbe hj t i (d.rowTest hj.le z u)| ≤ _
    rw [he]
    refine ((hz hs').cut h.positive h.size hg i u).trans ?_
    calc
      _ = decayVolume h.positive * Y * g * ‖u‖ := by ring
      _ ≤ ((K₀)/16)*g*‖u‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right h.cost hg.le) (norm_nonneg u)
      _ = _ := by ring
  · intro i
    filter_upwards [hz] with z hz
    intro hs k u hb
    change |d.cellProbe hj t i (d.rowTest hj.le z _)| ≤ _
    rw [he]
    exact View.beam_stripe (hz hs) h.positive h.size hq.large hcost hg hM h.wide hb
  intro i
  filter_upwards [hpair i] with z hz
  intro h₁ h₂ u
  let a := beams (endLevel+1) (tile t i) ((σ₁)/4) u
  change |d.cellProbe hj t i (d.rowTest hj.le z.1 a) - d.cellProbe hj t i (d.rowTest hj.le z.2 a)| ≤ _
  rw [he,he]
  exact (v.mean_drop hq.large (mul_nonneg hg.le (norm_nonneg a)) (test_cost_low hq hu)
    t i _ _ (hz h₁ h₂ u)).trans_eq (by ring)

end Board
end Gauge
end Critical.Shield.Method.Vary
