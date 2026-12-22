import Critical.AnnulusEvenUpdate
import Critical.AnnulusEvenWalk

noncomputable section
namespace Critical.Shield.Method.Vary
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory Trajectory.FirstContact
open Alarm Topology Alarm.Mass Set Trajectory.Body
open scoped FixedMass NNReal InnerProductSpace
local instance annulusEvenGrowthInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 320000

variable {Ω : Type} [MeasurableSpace Ω] {P : ProbabilityMeasure Ω}
  {W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω)}
  {φ : UnitTorusMollifier}
  {β N K B J : ℝ} {q : Plan β} {m : Method q.setup}
  {D : Set ℝ}
local notation "State" => Trajectory.Body
open MeanPath
local notation "Input" => ℝ × State × State
namespace Gauge
variable {A : ℝ} {s : Gauge W φ m B A} {w : Input} {j : ℕ}


open Shot
open scoped ContinuousMap


open VaryMatrix
namespace Room
variable (h : s.Room w)
local notation "τ" => s.grid.t (j+1)
local notation "δ₀" => 10*q.setup.δ
local notation "Op" => UnitTorusOperator
local notation "H" => UnitTorusL2
local notation "n₀" => (⌊A⌋₊:ℝ)




theorem global_jet (hj : j ≤ s.grid.k) (z : ℕ → Ω) (v : Input) (hp : RateProbes s K) :
    ‖h.jet v s.surface j z‖ ≤ (1+allGain m K)^j *
      (‖v‖ * s.reserve + ‖h.initialJet v s.surface z‖) := by
  induction j with
  | zero =>
    rw [pow_zero,one_mul]
    exact le_add_of_nonneg_left (mul_nonneg (norm_nonneg _) s.reserve_pos.le)
  | succ j ih =>
    let U := ‖v‖ * s.reserve + ‖h.initialJet v s.surface z‖
    have hh := allGain_nn m K
    have hu : ‖v‖ * s.reserve ≤ U := le_add_of_nonneg_right (norm_nonneg _)
    have h₀ : 0 ≤ U := (mul_nonneg (norm_nonneg _) s.reserve_pos.le).trans hu
    have hv : ‖v‖ * s.reserve ≤ (1+allGain m K)^j*U :=
      hu.trans (le_mul_of_one_le_left h₀ (one_le_pow₀ (le_add_of_nonneg_right hh)))
    have hd := ih (Nat.le_of_succ_le hj)
    change ‖h.jet v s.surface j z + s.update j (h.maskRate j z v (h.jet v s.surface j z))‖ ≤ _
    refine ((norm_add_le _ _).trans (add_le_add hd (h.global_update hj z hp hv hd))).trans_eq ?_
    unfold U
    ring

end Room
end Gauge
end Critical.Shield.Method.Vary
