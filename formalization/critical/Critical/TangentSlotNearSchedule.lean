import Critical.TangentSlotNearLinear
import Critical.AnnulusFrozenSpan
import Critical.TangentThermalPrestride
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearScheduleFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearScheduleSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearScheduleBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




/-- Start of the short interval used for a two-sample comparison. -/
def nearFace (s : Gauge W φ m B A) (N θ : ℝ) (j : ℕ) :=
  if j ≤ pdepth θ 32 then 0 else level s N θ (j-(pdepth θ 32+1))

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem nearFace_range (h : Regime C N θ) (hj : j < endIndex)
    (hl : indices j ≤ l) (hl' : l < s.grid.k) {t : ℝ} (ht : t ∈ s.grid.arc l)
    (hx : t ≤ rtime (j+1)) (hA : Room.startFactor B ≤ A) :
    nearFace s N θ j ≤ l ∧
    s.grid.t l ≤ A^(4*(pdepth θ 32+2)+5) * s.grid.t (nearFace s N θ j) := by
  let v := j - (pdepth θ 32+1)
  have he : v ≤ j := Nat.sub_le _ _
  have hn := d.fit.positive.le.trans d.fit.low
  have ha := s.pos
  have hh : nearFace s N θ j ≤ l := by
    unfold nearFace
    split
    · exact Nat.zero_le _
    exact (d.level_le hj.le he h).trans hl
  have h₀' : rad v^2 ≤ A^2*s.grid.t (nearFace s N θ j) := by
    rw [nearFace]
    split
    next hi =>
      have hv : v = 0 := by unfold v;omega
      rw [hv,s.grid.start]
      refine ((div_le_iff₀ s.startTime_pos).mp (Room.radius_ratio s d.fit)).trans ?_
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA ha.le) s.startTime_pos.le
    next hi =>
      have hl₀ := (d.level_le hj.le he h).trans_lt (hl.trans_lt hl')
      have hr := (s.scheduled d.fit d.small (he.trans hj.le)).arc.2
      change Real.log (rad v) ≤ s.grid.logPoint (indices v +1) at hr
      rw [Mesh.logPoint,min_eq_left hl₀] at hr
      have hv := (Real.le_sqrt (d.fit.pos (he.trans hj.le)).le (s.grid.pos _).le).mp
        ((Real.log_le_log_iff (d.fit.pos (he.trans hj.le)) (Real.sqrt_pos.mpr (s.grid.pos _))).mp hr)
      refine hv.trans ((s.grid.step _ hl₀).2.trans ?_)
      exact mul_le_mul_of_nonneg_right
        ((show 1+q.setup.g ≤ A by linarith only [s.large,q.setup.step,q.setup.small]).trans
          (le_self_pow₀ hn (by decide : (2:ℕ) ≠ 0))) (s.grid.pos _).le
  have hw := (s.grid.onArc hl'.le ht).before
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at hw
  rw [RealAxis.HeatSymbol.time,neg_neg] at hw
  have hu := (Real.le_log_iff_exp_le (d.fit.pos hj)).mp hx
  have hv := d.fit.site_ratio h (he.trans (Nat.le_succ j)) hj
  refine ⟨hh,(hw.trans (pow_le_pow_left₀ (Real.exp_pos _).le hu 2)).trans
    (hv.trans ((mul_le_mul_of_nonneg_left h₀' (by positivity)).trans ?_))⟩
  rw [←mul_assoc,←pow_add]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hn (by unfold v;omega)) (s.grid.pos _).le

end Board
end Gauge
end Critical.Shield.Method.Vary
