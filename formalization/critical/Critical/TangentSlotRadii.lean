import Critical.TangentSlotDirections
import Critical.AnnulusFrozenSchedule
import Critical.AnnulusBallPause
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotRadiiFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1300000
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

local instance slotRadiiSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotRadiiBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

include d in
omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_past (hk : k ≤ endIndex) (hi : i < s.grid.k)
    (a : Fin (pause s N θ k i)) :
    A^2/lattice N A θ (pause s N θ k i) a ≤ A^2 * Real.sqrt (s.grid.t (i+1)) := by
  have hh := a.isLt.trans_le ((pause_le s N θ k i).trans hk)
  have he := (s.scheduled d.fit d.small hh.le).arc.2.trans
    (s.grid.logPoint_mono (Nat.succ_le_succ (pause_before a.isLt)))
  rw [Mesh.logPoint,min_eq_left hi] at he
  rw [div_eq_mul_inv,lattice,inv_order hh]
  exact mul_le_mul_of_nonneg_left ((Real.log_le_log_iff (d.fit.pos hh.le)
    (Real.sqrt_pos.mpr (s.grid.pos _))).mp he) (sq_nonneg _)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem slot_gap (s : Gauge W φ m B A) {f : ℕ} (hf : 60 ≤ f)
    (ht : A^f * s.grid.t (i+1) ≤ s.grid.t (l+1)) :
    A^10 * Real.sqrt (s.grid.t (i+1)) ≤ sensorRadius s l := by
  have ha := s.pos
  have h₁ : 1 ≤ A := by linarith only [s.large]
  rw [sensorRadius,le_div_iff₀ (by positivity),mul_right_comm,← pow_add]
  refine (Real.le_sqrt_of_sq_le ?_)
  rw [mul_pow,Real.sq_sqrt (s.grid.pos _).le,←pow_mul]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h₁ hf) (s.grid.pos _).le).trans ht

theorem paused_same (hk : k ≤ endIndex) (X : TangentV)
    (hi : i < s.grid.k) (hw : w ∈ Plate β J A) (nh : (k : ℝ) ≤ A)
    (hφ : 2*φ.radius ≤ A) (hm : m.d.φ.radius ≤ A)
    {f : ℕ} (hf : 60 ≤ f) (ht : A^f*s.grid.t (i+1) ≤ s.grid.t (l+1)) (x : UnitTorus) :
    let V := (d.motion ((pause_le s N θ k i).trans hk) X).perturb
    ∀ᵐ z ∂twins W (Metric.closedBall x (sensorRadius s l)), ∀ b ≤ i, ∀ y,
      dist y x ≤ A^8 * Real.sqrt (s.grid.t (i+1)) →
      (h₀).bareSpot (π₀) b (V.average volume z.1 - V.average volume z.2) y = 0 := by
  apply d.same_directions _ X hi hw ((Nat.cast_le.mpr (pause_le s N θ k i)).trans nh) hφ hm _ x
  intro a
  have h₂ : 3 ≤ A := by linarith only [s.large]
  have h₁ : 1 ≤ A := by linarith
  have he := d.slot_past hk hi a
  rw [div_right_comm (A^2) 2]
  refine le_trans ?_ (slot_gap s hf ht)
  have hq : A^8 + A^2 + A^2/2 ≤ A^10 := by
    have hu := pow_le_pow_right₀ h₁ (show 2 ≤ 8 by decide)
    have hv := mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ A^8)
    rw [←pow_succ] at hv
    refine le_trans ?_ (hv.trans (pow_le_pow_right₀ h₁ (show 8+1 ≤ 10 by decide)))
    linarith only [hu,sq_nonneg A]
  linarith only [he,mul_le_mul_of_nonneg_right hq (Real.sqrt_nonneg (s.grid.t (i+1)))]

end Board
end Gauge
end Critical.Shield.Method.Vary

