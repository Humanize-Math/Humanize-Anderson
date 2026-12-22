import Critical.TangentSlotSeed
import Critical.TangentSlotPositions
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance slotStartFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

local instance slotStartSpace : MeasurableSpace C(UnitTorus, ℝ) := borel _
local instance slotStartBorel : BorelSpace C(UnitTorus, ℝ) := ⟨rfl⟩
open scoped Classical

open Even.Pieces

open Shot
local notation "PT" => UnitTorus × UnitTorus
local notation "Dᵣ" => UnitTorusDomain
local notation "ℓ₀" => level s N θ k
local notation "σ₀" => scaling w A (r₀) X
local notation "v₀" => passing w A (r₀) X
local notation "t₀" => Real.sqrt (s.grid.t (ℓ₀+1))
local notation "window₀" => A^4*(t₀)
local notation "size₀" => A^3*(rad k)

open TwoLoop.Physical

def seedPulseFactor (q : Plan β) (B : ℝ) :=
  4/β^2 * (2*Reading.pulseCost)^2 * 8 * (β+q.setup.potential*Room.startFactor B+1)

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem pulse_microscopic (h : Regime C N θ) (hj : j < endIndex)
    (hi : i < level s N θ (j+1)) (hr : j ≤ r) :
    β+q.setup.potential/s.startTime*s.grid.t (i+1)+1 ≤
      (β+q.setup.potential*Room.startFactor B+1)*A^(historyWidth r) := by
  have ha := d.fit.positive.le.trans d.fit.low
  have he : s.grid.t (i+1) ≤ (rad (j+1))^2 := by
    have hu := (s.grid.logPoint_mono hi).trans (s.scheduled d.fit d.small hj).arc.1
    have hl : i < s.grid.k := hi.trans_le (s.scheduled d.fit d.small hj).bound
    rw [Mesh.logPoint,min_eq_left hl] at hu
    exact (Real.sqrt_le_iff.mp
      ((Real.log_le_log_iff (Real.sqrt_pos.mpr (s.grid.pos _)) (d.fit.pos hj)).mp hu)).2
  have ht : s.grid.t (i+1) ≤ A^(4*(r+2))*(Room.startFactor B*A*s.startTime) := by
    refine he.trans ((d.fit.site_ratio h (Nat.zero_le _) hj).trans ?_)
    exact mul_le_mul (pow_le_pow_right₀ ha (Nat.mul_le_mul_left 4 (by omega)))
      ((div_le_iff₀ s.startTime_pos).mp (Room.radius_ratio s d.fit))
      (sq_nonneg _) (by positivity)
  have he' : q.setup.potential/s.startTime*s.grid.t (i+1) ≤
      q.setup.potential*Room.startFactor B*A^(historyWidth r) := by
    have hs := s.startTime_pos
    refine (mul_le_mul_of_nonneg_left ht (div_nonneg q.setup.bound hs.le)).trans_eq ?_
    rw [historyWidth,pow_succ]
    field_simp
    ring
  have hu := one_le_pow₀ ha (n:=historyWidth r)
  linarith only [he',hu,mul_le_mul_of_nonneg_left hu q.beta.le]

theorem pulse_seed_limit (h : Regime C N θ) (hg : 0 < w.2.1.2.1)
    (hq : w.2.1.2.1^2*N ≤ 64) (x X : TangentV) (hj : j < endIndex)
    (hi : i < level s N θ (j+1)) (hr : j ≤ r) (hv : X.2.2.2 = x.2.2.2)
    (ha : seedPulseFactor q B ≤ A) (hl : i < s.grid.k) (p : PT) (z : ℕ → Ω) :
    let e := h.geometry d.fit hg hq
    let b := e.budget h.ready
    let H := d.request b e.size x X j
    let a := (h₀).contact hl.le (s.grid.arc_right i)
    ‖seedWarm N A θ w X a p z‖ ≤ A^(oldPower r)*H/(s.grid.t (i+1))^3 := by
  intro e b H a
  have hs : a.S = s.grid.t (i+1) := by
    change RealAxis.HeatSymbol.time (-s.grid.logPoint (i+1)) = _
    rw [Mesh.logPoint_time,min_eq_left hl]
  have hh : a.S ≤ 1 := hs.trans_le (s.grid.unit _ hl)
  have hm : ‖a.b.V z‖ ≤ q.setup.potential/s.startTime := (h₀).bounded hl.le (restore W z)
  have he := pulse_propagate N A θ w X a p z hh hm (pulse_norm a hh)
  rw [hs] at he
  let v := forward (r₀) w.2.1.2.1 X
  have hl' : ‖Trajectory.Body.kinetic v.2.1‖ ≤ A^r * H :=
    d.kinetic_lag h hg hq x X hj.le hr hv
  have hs' : 0 ≤ H := nonneg_of_mul_nonneg_right ((norm_nonneg _).trans hl') (pow_pos s.pos _)
  have hp := q.beta
  have hb := s.pos
  have he' : (4/β^2*(2*Reading.pulseCost)^2)*8*(β+q.setup.potential/s.startTime*s.grid.t (i+1)+1) ≤
      A*A^(historyWidth r) := by
    refine (mul_le_mul_of_nonneg_left (d.pulse_microscopic h hj hi hr) (by positivity)).trans ?_
    rw [←mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (pow_nonneg s.pos.le _)
  refine he.trans (div_le_div_of_nonneg_right
    ((mul_le_mul he' hl' (norm_nonneg _) (by positivity)).trans ?_) (pow_nonneg (s.grid.pos _).le _))
  rw [←mul_assoc,←pow_succ',←pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (d.fit.positive.le.trans d.fit.low)
    (by unfold historyWidth oldPower;omega)) hs'

end Board
end Gauge
end Critical.Shield.Method.Vary
