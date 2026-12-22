import Critical.TangentThermalPresection
import Critical.AnnulusBallOpening
noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentThermalSeedRangeFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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


open Shot.Backheat Room
variable {k r : ℕ} {t : ℝ}

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem level_inside (h : Regime C N θ) (hj : j < endIndex) :
    level s N θ j ∈ between s N θ j := by
  refine Finset.mem_Ico.mpr ⟨le_rfl,lt_of_le_of_ne (d.level_le hj (Nat.le_succ _) h) ?_⟩
  intro he
  let k := level s N θ j
  have hk : k < s.grid.k := d.level_open hj.le
  have hc : s.grid.t k ≤ rad j ^ 2 := by
    have hu := (s.grid.onArc hk.le (s.scheduled d.fit d.small hj.le).arc).before
    change s.grid.t k ≤ RealAxis.HeatSymbol.time (-(rtime j)) at hu
    rwa [RealAxis.HeatSymbol.time,neg_neg,Real.exp_log (d.fit.pos hj.le)] at hu
  have hb : rtime (j+1) ≤ s.grid.logPoint (k+1) := by
    unfold k
    rw [he]
    exact (s.scheduled d.fit d.small hj).arc.2
  rw [Mesh.logPoint,min_eq_left hk] at hb
  have ht := (Real.le_sqrt (d.fit.pos hj).le (s.grid.pos _).le).mp
    ((Real.log_le_log_iff (d.fit.pos hj) (Real.sqrt_pos.mpr (s.grid.pos _))).mp hb)
  have he' : (rad (j+1))^2 ≤ 2*rad j^2 :=
    ht.trans ((s.grid.step k hk).2.trans
      (mul_le_mul (by linarith only [q.setup.step,q.setup.small]) hc (s.grid.pos _).le (by norm_num)))
  have hp := d.fit.pos hj.le
  have hd := (le_div_iff₀ hp).mp (h.bounds d.fit hj).1
  nlinarith only [he',pow_le_pow_left₀ (by positivity) hd 2,sq_pos_of_pos hp]

def initialWidth (r : ℕ) := 4*(r+2)+3

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem early_interval (h : Regime C N θ) (hj : j+1 < endIndex)
    (hi : j < r) (ha : Room.startFactor B ≤ A) (hl : l ≤ indices (j+2))
    (ht : t ∈ s.grid.arc l) (hu : t ∈ Icc (rtime (j+1)) (rtime (j+2))) :
    s.grid.t (l+1) ≤ A^(initialWidth r) * s.grid.t 0 := by
  have hk := hl.trans_lt (d.level_open hj)
  have he := (s.grid.onArc hk.le ht).before
  change s.grid.t l ≤ RealAxis.HeatSymbol.time (-t) at he
  rw [RealAxis.HeatSymbol.time,neg_neg] at he
  have hd : 1 + q.setup.g ≤ A := by linarith only [s.large,q.setup.step,q.setup.small]
  have hw := (s.grid.step l hk).2.trans (mul_le_mul hd
    (he.trans (d.microscopic_time h hj hi hu)) (s.grid.pos _).le s.pos.le)
  rw [s.grid.start]
  refine hw.trans ?_
  have hA := s.pos
  have hτ := s.startTime_pos
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha hA.le) hτ.le)
    (pow_nonneg hA.le _)) hA.le).trans_eq ?_
  rw [initialWidth,pow_add]
  ring

end Board
end Gauge
end Critical.Shield.Method.Vary
