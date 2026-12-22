import Critical.TangentSlotNearQuiet
import Critical.TangentThermalPrecost
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearBudgetFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearBudgetSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearBudgetBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




open Shot

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Rest.response {h : s.Room w} {x : UnitTorus} {z : ℕ → Ω}
    (hv : Rest h i l x R z) (hi : i ≤ l)
    {f : H₀} {g : UnitTorusDomain} (hg : Screen.Supported g (testing R x)) :
    ‖(s.potentialAt l w z - s.potentialAt i w z) f‖ ≤
      Shot.price s i l * ‖f-(g:H₀)‖ := by
  induction hi with
  | refl => simp [Shot.price]
  | @step j hj ih =>
    have hv' : Rest h i j x R z := fun a ha =>
      hv a (Finset.mem_Ico.mpr ⟨(Finset.mem_Ico.mp ha).1,
        (Finset.mem_Ico.mp ha).2.trans (Nat.lt_succ_self j)⟩)
    have h₀' : s.update j (h.mask j z) (g:H₀) = 0 :=
      quiet_insert s j _ hg (hv j (Finset.mem_Ico.mpr ⟨hj,Nat.lt_succ_self j⟩))
    have hh : ‖s.update j (h.mask j z)‖ ≤ priceAt s j := by
      refine (update_norm s j (h.mask j z) zero_le_one ?_).trans_eq (mul_one _)
      intro y
      have hr : h.mask j z y ∈ Set.Icc (0:ℝ) 1 := ψ_range _
      rw [abs_of_nonneg hr.1]
      exact hr.2
    rw [h.evolve,add_sub_right_comm,ContinuousLinearMap.add_apply,
      Shot.price,Finset.sum_Ico_succ_top hj,add_mul]
    refine (norm_add_le _ _).trans (add_le_add (ih hv') ?_)
    have he := (s.update j (h.mask j z)).le_of_opNorm_le hh (f-(g:H₀))
    rwa [map_sub,h₀',sub_zero] at he

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem Rest.shift {h : s.Room w} {x y : UnitTorus} {z : ℕ → Ω}
    (hv : Rest h i l x R z) (hR : L + dist y x ≤ R) :
    Rest h i l y L z := by
  intro j hj a ha
  exact hv j hj a ((dist_triangle _ y _).trans (by linarith only [hR,ha]))

end Board
end Gauge
end Critical.Shield.Method.Vary
