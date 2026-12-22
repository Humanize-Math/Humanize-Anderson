import Critical.AnnulusFreeGlobalTail

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusFreePaymentCostFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance annulusFreePaymentCostSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance annulusFreePaymentCostBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical


open Metric

open Even FreeSum

local notation "ℓ₀" => M*Real.log N




theorem tail_integral_exponent {α δ : ℝ} (hn : 64 ≤ N) (ha : N ≤ A)
    (hu : 0 ≤ α) (hα : α ≤ Real.exp A * Real.exp A) (hh : 0 ≤ H) :
    let D := 9*α*(Real.exp ((δ+52)*A)*H)
    (D+D)*Real.exp (-((δ+62)*A)) ≤ N^(-1/6:ℝ)*H := by
  intro D
  have hn' : 1 ≤ N := by linarith
  have hr : N ≤ Real.exp A := by linarith only [ha,Real.add_one_le_exp A]
  have hl : Real.exp (-A) ≤ N^(-1/6:ℝ) := by
    rw [Real.exp_neg]
    exact (inv_anti₀ (zero_lt_one.trans_le hn') hr).trans
      ((Real.rpow_neg_one N).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hn' (by norm_num)))
  have ht : 18*α ≤ Real.exp (9*A) := by
    have hu' : 18 ≤ Real.exp (7*A) := by linarith only [hn,ha,Real.add_one_le_exp (7*A)]
    refine (mul_le_mul hu' hα hu (Real.exp_pos _).le).trans_eq ?_
    rw [←Real.exp_add,←Real.exp_add]
    ring_nf
  refine le_trans (b:=Real.exp (-A)*H) ?_ (mul_le_mul_of_nonneg_right hl hh)
  calc
    _ = (18*α*Real.exp ((δ+52)*A)*Real.exp (-((δ+62)*A)))*H := by unfold D; ring
    _ ≤ (Real.exp (9*A)*Real.exp ((δ+52)*A)*Real.exp (-((δ+62)*A)))*H := by gcongr
    _ = _ := by rw [←Real.exp_add,←Real.exp_add]; ring_nf

theorem fullRead_price (hj : j < endIndex) (t : UnitTorus) (i : C₁)
    (hb : d.RowBudget) (hm : d.Retention)
    (hh : d.Higher X 256 H (historyExponent m+52))
    (hf : ‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp (13*A)*H)
    (hn : 64 ≤ N) (hw : (2*(|M * Real.log N| + 1))^4 ≤ N) :
    ∃ D : ℝ, Bound ν₀ 256 (d.fullRead hj X t i) D ∧
      (D+D)*Real.exp (-((historyExponent m+62)*A)) ≤ N^(-1/6:ℝ)*H := by
  have hp := s.pos
  have hy : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hf) (Real.exp_pos _)
  have hc : kineticCost s ≤ Real.exp ((historyExponent m + 11)*A) :=
    (le_add_of_nonneg_right (Real.exp_pos _).le).trans hm.first
  have hz : kineticCost s*‖forward (r₀) w.2.1.2.1 X‖ ≤ Real.exp ((historyExponent m+52)*A)*H := by
    refine (mul_le_mul hc hf (norm_nonneg _) (Real.exp_pos _).le).trans ?_
    rw [←mul_assoc,←Real.exp_add]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith only [hp])) hy
  refine ⟨_,d.fullRead_bound hj t i hb hh hz,tail_integral_exponent hn d.fit.low
    (mul_nonneg (Shot.readingCost_pos _) (by positivity)) ?_ hy⟩
  have hm' : (2*(|M * Real.log N| + 1))^4 ≤ Real.exp A :=
    by linarith only [hw,d.fit.low,Real.add_one_le_exp A]
  rw [Shot.readingCost,mul_right_comm]
  exact mul_le_mul hm.report hm' (by positivity) (Real.exp_pos _).le

end Board
end Gauge
end Critical.Shield.Method.Vary
