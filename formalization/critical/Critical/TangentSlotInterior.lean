import Critical.TangentSlotDrive
import Critical.TangentSlotSilence
import Critical.TangentSlotSignals

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotInteriorFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotInteriorSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotInteriorBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

local notation "t₀" => Real.sqrt (s.grid.t (i+1))
local notation "Dᵣ" => UnitTorusDomain

local notation "S₀" => s.grid.t (i+1)
local notation "cost₀" => m.cost s.grid (⌊A⌋₊:ℝ) i
local notation "a₀" => 5*(A^4*(t₀)) + (cost₀)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_mollifier (hw : w ∈ Plate β J A) (hi : i < s.grid.k)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2) :
    (h₀).data.i.ε ≤ A*(t₀) := by
  have hh : 0 < 8*(2+1+B+1) := by have := (s.start 0).hb; positivity
  have hA := s.pos
  have he : (h₀).data.i.ε^2 ≤ Real.exp 2 * (8*(2+1+B+1)) * s.startTime := by
    rw [show (h₀).data.i.ε = Real.exp (-(-w.1)) from record_scale (h₀).pos w.2.1,
      Gauge.startTime,Seed.micro,record_length,← mul_div_assoc, mul_right_comm (Real.exp 2),
      mul_div_cancel_right₀ _ hh.ne',← Real.exp_add, sq,← Real.exp_add,Real.exp_le_exp]
    linarith only [hw.1,Nat.floor_le hA.le]
  apply le_of_sq_le_sq
  · rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le]
    exact he.trans (mul_le_mul hB (s.grid.first _ hi) s.startTime_pos.le (sq_nonneg _))
  positivity

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_interior (hw : w ∈ Plate β J A) (hi : i < s.grid.k)
    (hB : Real.exp 2 * (8*(2+1+B+1)) ≤ A^2)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A) (ha : m.dependency ≤ A)
    {f : ℕ} (hf : 60 ≤ f) (ht : A^f*s.grid.t (i+1) ≤ s.grid.t (l+1)) :
    0 < (a₀) ∧ 0 ≤ (m.padding φ (h₀).data.i s.grid i) ∧ 2*(a₀) + 2*(m.padding φ (h₀).data.i s.grid i) ≤ sensorRadius s l := by
  have hA : 1 ≤ A := by linarith only [s.large]
  have hs : 0 < (t₀) := Real.sqrt_pos.mpr (s.grid.pos _)
  have he := d.slot_mollifier hw hi hB
  have hp : (m.padding φ (h₀).data.i s.grid i) ≤ A^8*(t₀) := by
    refine le_trans (b:=A^2*(t₀)) ?_ (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ hA (by decide)) hs.le)
    unfold Method.padding
    refine max_le ?_ ?_
    · have hφ' : φ.radius ≤ A := by linarith only [hφ,hA]
      exact (mul_le_mul he hφ' φ.radius_nonneg (by positivity)).trans_eq (by ring)
    rw [mul_comm (t₀)]
    exact mul_le_mul_of_nonneg_right (hm.trans (le_self_pow₀ hA (by decide))) hs.le
  have hu : 0 ≤ (m.padding φ (h₀).data.i s.grid i) := by
    unfold Method.padding
    exact le_trans (mul_nonneg (h₀).data.i.positive.le φ.radius_nonneg) (le_max_left _ _)
  have hc : 0 ≤ (cost₀) := Finset.sum_nonneg fun a _ =>
    (Real.sqrt_nonneg _).trans (m.reach_large (by
      exact_mod_cast (Nat.le_floor (show ((1:ℕ):ℝ) ≤ A by push_cast;linarith only [s.large])))
        (Real.sqrt_pos.mpr (s.grid.pos (a+1))))
  refine ⟨by positivity,hu,le_trans ?_ (slot_gap s hf ht)⟩
  have hw' : 4*A^8 ≤ A^10 := by
    refine (mul_le_mul_of_nonneg_right (show 4 ≤ A^2 by nlinarith only [s.large])
      (by positivity : 0 ≤ A^8)).trans_eq ?_
    ring
  linarith only [hp,muted_radius (s:=s) hi ha,mul_le_mul_of_nonneg_right hw' hs.le]

end Board
end Gauge
end Critical.Shield.Method.Vary
