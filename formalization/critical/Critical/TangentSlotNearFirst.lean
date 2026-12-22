import Critical.TangentSlotNearSchedule
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotNearFirstFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotNearFirstSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotNearFirstBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)




include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem nearFace_first (hj : j < endIndex) (hl : indices j ≤ l) (hl' : l < s.grid.k)
    (_hi : i ≤ l) (hu : s.grid.t l ≤ A^20*s.grid.t i) :
    nearFace s N θ j ≤ i := by
  let v := j - (pdepth θ 32+1)
  have he : v ≤ j := Nat.sub_le _ _
  have hn := d.fit.positive.le.trans d.fit.low
  have ha := s.pos
  rw [nearFace]
  split
  · exact Nat.zero_le _
  next hp =>
    have hN : 2 ≤ N := by linarith only [s.large,d.fit.high]
    have hgap : A^32*rad v < rad j := by
      by_contra! hh
      have hh' := span_depth d.fit hN hj.le he hh
      unfold v at hh'
      omega
    have hs : s.grid.t (indices v) ≤ rad v^2 := by
      have hw := (s.grid.onArc (s.scheduled d.fit d.small (he.trans hj.le)).bound
        (s.scheduled d.fit d.small (he.trans hj.le)).arc).before
      change s.grid.t (indices v) ≤ RealAxis.HeatSymbol.time (-(Real.log (rad v))) at hw
      rw [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (d.fit.pos (he.trans hj.le))] at hw
      exact hw
    have hu' : rad j ^ 2 ≤ s.grid.t (l+1) := by
      have hb := (s.scheduled d.fit d.small hj.le).arc.2.trans
        (s.grid.logPoint_mono (Nat.succ_le_succ hl))
      rw [Mesh.logPoint,min_eq_left hl'] at hb
      exact (Real.le_sqrt (d.fit.pos hj.le).le (s.grid.pos _).le).mp
        ((Real.log_le_log_iff (d.fit.pos hj.le) (Real.sqrt_pos.mpr (s.grid.pos _))).mp hb)
    have hh : rad j ^2 ≤ A^21 * s.grid.t i := by
      rw [pow_succ' A 20,mul_assoc]
      exact hu'.trans ((s.grid.step l hl').2.trans (mul_le_mul
        (by linarith only [s.large,q.setup.step,q.setup.small]) hu (s.grid.pos _).le ha.le))
    refine le_of_not_gt fun hi' => ?_
    have h₁ : s.grid.t i ≤ rad v^2 :=
      (s.grid.increasing hi'.le (s.scheduled d.fit d.small (he.trans hj.le)).bound).trans hs
    have h₂ := pow_lt_pow_left₀ hgap
      (mul_nonneg (pow_nonneg ha.le _) (d.fit.pos (he.trans hj.le)).le) (by decide : (2:ℕ) ≠ 0)
    rw [mul_pow,←pow_mul] at h₂
    exact (not_le_of_gt h₂) (hh.trans (mul_le_mul (pow_le_pow_right₀ hn (by decide))
      h₁ (s.grid.pos _).le (by positivity)))

end Board
end Gauge
end Critical.Shield.Method.Vary
