import Critical.TransitArcPinSpread
import Critical.FastWaveFinish

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinTerminalSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}


open Trajectory.FirstContact.Outer.Modulation Trajectory.Body
variable {L : Coordinates.Kinetic} {k : I}

open TwoLoop.Return.Difference
variable {i j : Fin 4} {R T U : Op} {w C A B p q : ℝ} {e : E₀}

local notation "modShift" => Trajectory.FirstContact.Outer.Modulation.shift
local notation "mode" => torusOperatorMode 1

variable {μ : Measure Ω} {κ δ : ℝ}
open Trajectory.FirstContact.Outer.Residual


variable {P : Ω → Op} {H N : ℝ} {D : Ω → ℝ}

open Shield.Alarm.Mass ProbabilityTheory
variable [IsProbabilityMeasure μ] {G : Ω → Op} {X Y : Ω → ℝ}
  {σ ρ : ℝ}

variable {β : ℝ}

def endSpread (β N : ℝ) := Real.sqrt ((256/β)/N)

theorem Secure.final_cov (g : Secure d t a M) (hb : 0 < β) (hn : 0 < N)
    (hx : N*primary μ d t a ≤ 256/β)
    (hy : SpreadAt μ (jetEnergy d t a L) (A/N/(2*endSpread β N))) :
    |2*cov μ (ordinary d t a 0) (jetEnergy d t a L)| ≤ A/N := by
  have he : 0 < endSpread β N := by unfold endSpread; positivity
  have hv : SpreadAt μ (ordinary d t a 0) (endSpread β N) := by
    refine ⟨g.ordinary_mem _,he.le,?_⟩
    rw [g.ordinary_cov,endSpread,Real.sq_sqrt (by positivity)]
    exact (le_div_iff₀ hn).mpr (by rw [mul_comm];exact hx)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  refine (mul_le_mul_of_nonneg_left (hv.covariance hy) zero_le_two).trans_eq ?_
  rw [← mul_assoc,mul_div_cancel₀ _ (by positivity)]

end Critical.LinearFlow.Meter
