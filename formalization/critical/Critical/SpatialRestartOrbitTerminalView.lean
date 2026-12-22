import Critical.SpatialRestartOrbitTerminalPanel


noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance orbitTerminalViewInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 1080000
set_option maxRecDepth 3500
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

variable {h : s.Room w} {D₀ : ℝ}

namespace FlatBoard
variable [StandardBorelSpace Ω] [Nonempty Ω]
variable (b : FlatBoard h θ D₀)
local notation "Ix" => Tag b.grid.cells (annulus A θ)
local notation "Column" => Tangent.Match.Velocity MatrixData
local notation "r₀" => Tangent.Radii.radius A A θ 0
local notation "endIndex" => b.grid.part.count
local notation "level" => fun i => s.grid.firstFace (b.grid.atTime i)
open scoped ENNReal

open Shot TwoLoop.Return.Difference Tangent.Match
variable {i : ℕ} {X : Column} {g H : ℝ}


open Cubic.Feed (duoScale)
local notation "Atom" => UnitTorus × UnitTorus

open Shot.Backheat Shot.Thermal Room Even Board
local notation "Op" => UnitTorusOperator
variable {c κ : ℝ}


open FreeSum

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turn_spacing (hi : i < endIndex) :
    1 ≤ (b.grid.cells ⟨i,hi⟩:ℝ)*b.grid.scale i ∧ (b.grid.cells ⟨i,hi⟩:ℝ)*b.grid.scale i ≤ 2 := by
  have hh : 0 < b.grid.scale i := Real.exp_pos _
  have hx : b.grid.scale i ≤ 1 := Real.exp_le_one_iff.mpr ((b.grid.interval i).2.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le))
  have hs : Real.exp (-b.grid.atTime i)*b.grid.scale i = 1 := by
    rw [FlatGrid.scale,Real.exp_neg,inv_mul_cancel₀ (Real.exp_pos _).ne']
  have hu : (b.grid.cells ⟨i,hi⟩:ℝ) ≤ Real.exp (-b.grid.atTime i)+1 :=
    (Nat.ceil_lt_add_one (Real.exp_pos _).le).le
  constructor
  · exact hs.ge.trans (mul_le_mul_of_nonneg_right (Nat.le_ceil _) hh.le)
  · refine (mul_le_mul_of_nonneg_right hu hh.le).trans ?_
    rw [add_mul,hs,one_mul]
    linarith only [hx]

omit [StandardBorelSpace Ω] [Nonempty Ω] in
theorem turn_dilation (hi : i < endIndex) :
    A^θ ≤ (b.grid.cells ⟨i,hi⟩:ℝ)*b.grid.scale (i+1) := by
  have ha := s.pos
  have hh : 0 < b.grid.scale i := Real.exp_pos _
  have he := (le_div_iff₀ hh).mp (b.grid.ratio hi).1
  refine (le_mul_of_one_le_right (Real.rpow_nonneg ha.le θ) (b.turn_spacing hi).1).trans ?_
  rw [←mul_assoc,mul_comm (A^θ),mul_assoc]
  exact mul_le_mul_of_nonneg_left he (Nat.cast_nonneg _)

def turnView (hi : i < endIndex) (hl : 1 ≤ θ*Real.log A) (hu : θ ≤ 1/50000) :
    View (b.grid.cells ⟨i,hi⟩) A θ where
  a := (b.front i).a
  w := b.grid.scale (i+1)
  old := (b.front i).S
  positive := Real.exp_pos _
  active := (b.front i).positive
  spans := by
    have hh := (b.front_ratio hi hl hu).1
    rw [b.front_time (i+1),two_mul,Real.exp_add,←sq] at hh
    exact (mul_le_mul_of_nonneg_right (by norm_num : (2:ℝ) ≤ 4) (b.front i).positive.le).trans hh
  small := by
    have he := (b.grid.interval (i+1)).2.trans
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr q.beta.le) s.pos.le)
    exact pow_le_one₀ (Real.exp_pos _).le (Real.exp_le_one_iff.mpr he)
  spacing := by
    have hn : (0:ℝ) < b.grid.cells ⟨i,hi⟩ := by
      exact_mod_cast Nat.pos_of_ne_zero (b.turn_pos hi).out
    exact (div_le_iff₀' hn).mpr ((b.turn_spacing hi).1.trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (b.grid.ordered (Nat.le_succ i))) hn.le))
  dilation := (half_le_self (Real.rpow_nonneg s.pos.le θ)).trans (b.turn_dilation hi)

end FlatBoard
end Gauge
end Critical.Shield.Method.Vary
end
