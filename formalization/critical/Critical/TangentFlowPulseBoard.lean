import Critical.TangentFlowPulseDark
import Critical.TransitPulseResult

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance tangentFlowPulseBoardFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 900000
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



omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem pulse_faces (hn : 100 ≤ Real.log N) {i : ℕ} (hi : i ≤ endIndex) :
    -A ≤ rtime i ∧ rtime i ≤ -A/100 ∧ indices i < s.grid.k := by
  obtain ⟨hl,hu⟩ := d.fit.brackets hi
  have he : -A ≤ rtime i := by
    refine le_trans ?_ (Real.log_le_log (half_pos (Real.exp_pos _)) hl)
    rw [Real.log_div (Real.exp_pos _).ne' (by norm_num : (2:ℝ) ≠ 0),Real.log_exp]
    have ht := d.fit.time_zero
    have hg := mul_nonneg (Nat.cast_nonneg (α:=ℝ) i) d.fit.width.le
    simp only [Tangent.Radii.phase,Nat.cast_zero,sub_zero] at ht ⊢
    linarith only [ht,hg,hn,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have he' := d.radius_upper hi
  refine ⟨he,he',?_⟩
  have hb : s.grid.logPoint s.grid.k = -β*A := final_radius (s.sample 0)
  by_contra! h
  have hf := (s.grid.logPoint_mono h).trans (s.scheduled d.fit d.small hi).arc.1
  rw [hb] at hf
  linarith only [hf,he',mul_le_mul_of_nonneg_right d.small s.pos.le,s.pos]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
include d in
theorem pulse_time (hn : 100 ≤ Real.log N) {i : ℕ} (hi : i < endIndex)
    {l : ℕ} (hl : l ∈ Set.Ico (indices i) (indices (i+1))) :
    -A ≤ s.grid.logPoint (l+1) ∧ s.grid.logPoint (l+1) ≤ -A/100 := by
  have h₀' := s.scheduled d.fit d.small hi.le
  have h₁' := s.scheduled d.fit d.small hi
  have h₂' := d.pulse_faces hn hi.le
  have h₃' := d.pulse_faces hn hi
  exact ⟨h₂'.1.trans (h₀'.arc.2.trans (s.grid.logPoint_mono (Nat.succ_le_succ hl.1))),
    (s.grid.logPoint_mono hl.2).trans (h₁'.arc.1.trans h₃'.2.1)⟩

def tangentChange {i : ℕ} (hi : i ≤ endIndex) (X : TangentV) {l : ℕ} (hj : l < s.grid.k)
    (g H c d' : ℝ) : Prop :=
  let v := forward (r₀) w.2.1.2.1 X
  let r := d.motion hi X
  let a := Shot.factor A (r₀) w.2.1.2.1 X
  let t := s.grid.logPoint (l+1)
  let U := (h₀).heatedForm hj.le (s.grid.arc_right l) v
  let V := (h₀).heatedForm hj (s.grid.arc_left (l+1)) v
  let U' := (h₀).adjustedForm (r.response l) a hj.le (s.grid.arc_right l) v
  let V' := (h₀).adjustedForm (r.response (l+1)) a hj (s.grid.arc_left (l+1)) v
  DirectionWindows W U' N θ c d' (radiusTime t) H (Cubic.Warm.reach N) ∧
  DirectionWindows W V' N θ c d' (radiusTime t) H (Cubic.Warm.reach N) ∧
  DirectionWindows W (rotatedSwitch Set.univ U V U' V') N θ c d' (radiusTime t)
    H (insertionRate N*g^2)


def DirectionMoments (X : TangentV) {j : ℕ} (hj : j < endIndex) (g H c d' : ℝ) : Prop :=
  let v := forward (r₀) w.2.1.2.1 X
  (∀ l, ∀ hl : l ∈ Set.Icc (indices j) (indices (j+1)), ∀ b, ∀ hx : b ∈ s.grid.arc l,
      b ∈ Set.Icc (rtime j) (rtime (j+1)) →
      let h₁ := hl.2.trans (s.scheduled d.fit d.small hj).bound
      let U := (d.motion (lagged hj) X).response l
      let a := Shot.factor A (r₀) w.2.1.2.1 X
      DirectionWindows W ((h₀).adjustedForm U a h₁ hx v) N θ c d' (radiusTime b) H (Cubic.Warm.reach N)) ∧
    ∀ l, ∀ hl : l ∈ Set.Ico (indices j) (indices (j+1)),
      let h₁ := hl.2.trans_le (s.scheduled d.fit d.small hj).bound
      d.tangentChange (lagged hj) X h₁ g H c d'



end Board
end Gauge
end Critical.Shield.Method.Vary


