import Critical.TangentSlotNearClear
import Critical.TangentSlotNearPatch
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearEventFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 540000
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
variable {i l : ℕ} {c : ℝ} {μ : Measure (ℕ → Ω)} [IsFiniteMeasure μ]


local notation "endLevel" => s.grid.firstFace (-Critical.Budget.a*A)
local notation "D₀" => Directions (endLevel+1)
local notation "π₀" => coord (endLevel+1)
variable {k n r o : ℕ}
open Shot.Backheat Room

local instance slotNearEventSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearEventBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem rest_event (h : s.Room w) (x : UnitTorus) (R : ℝ) (i j : ℕ) :
    MeasurableSet {z | Rest h i j x R z} := by
  let S := {F : ℕ → C(UnitTorus,ℝ) | ∀ l ∈ Finset.Ico i j,
    ∀ y, dist y x ≤ R+Real.sqrt (s.grid.t (l+1))/10 → F l y = 0}
  have hs : IsClosed S := by
    unfold S
    simp only [Set.setOf_forall]
    repeat' refine isClosed_iInter (fun _ => ?_)
    exact isClosed_eq ((continuous_eval_const _).comp (continuous_apply _)) continuous_const
  have he : Measurable (fun z l => h.mask l z) := measurable_pi_lambda _ fun l =>
    (m.measurable W s.grid h.symbol ⌊A⌋₊ l (h.stage l)).comp (restore_measurable W)
  exact hs.measurableSet.preimage he

def calm (i l : ℕ) (x : UnitTorus) (t : ℝ) :=
  (h₀).safe l ∩ {z | Rest (h₀) i l x (A^3*Real.exp t) z}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem calm_measured (i : ℕ) (hl : l ≤ s.grid.k) (x : UnitTorus) (t : ℝ) :
    MeasurableSet (d.calm i l x t) :=
  ((h₀).safe_meas hl).inter (rest_event _ _ _ _ _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem calm_safe (hi : i ≤ l) (x : UnitTorus) (t : ℝ) :
    d.calm i l x t ⊆ (h₀).safe i := fun _ hz => Shot.later_safe (h₀) hi hz.1

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem calm_shift {x y : UnitTorus} {t : ℝ}
    (hxy : dist y x ≤ A^3*Real.exp t/2) {z : Z₀}
    (hz : z ∈ d.calm i l x t) :
    Rest (h₀) i l y (A^2*Real.exp t) z := by
  refine Rest.shift hz.2 ?_
  have hq : 2*(A^2*Real.exp t) ≤ A^3*Real.exp t := by
    rw [←mul_assoc,pow_succ' A 2]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith only [s.large] : 2 ≤ A) (sq_nonneg _))
      (Real.exp_pos _).le
  linarith only [hxy,hq]

end Board
end Gauge
end Critical.Shield.Method.Vary
