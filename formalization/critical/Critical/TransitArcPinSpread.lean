import Critical.TransitArcPinDrift
import Critical.FastGainBound

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcPinSpreadSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

structure SpreadAt (μ : Measure Ω) (X : Ω → ℝ) (A : ℝ) : Prop where
  mem : MemLp X 2 μ
  positive : 0 ≤ A
  bound : variance X μ ≤ A^2

theorem SpreadAt.covariance (h : SpreadAt μ X A) (g : SpreadAt μ Y B) :
    |cov μ X Y| ≤ A*B := by
  have ha := h.positive
  have hb := g.positive
  have ht : Tendsto (fun u : ℝ => (A+u)*(B+u)) (𝓝[>] 0) (𝓝 (A*B)) := by
    simpa only [id_eq,add_zero] using ((continuous_const.add continuous_id).mul
      (continuous_const.add continuous_id) :
      Continuous (fun u : ℝ => (A+u)*(B+u))).continuousWithinAt
        (s:=Ioi 0) (x:=0) |>.tendsto
  refine ge_of_tendsto ht ?_
  filter_upwards [self_mem_nhdsWithin] with u hu
  have h₀ : 0 < u := hu
  refine cov_product h.mem g.mem (by positivity) (by positivity) ?_ ?_
  · rw [cov_self h.mem]
    exact h.bound.trans (pow_le_pow_left₀ ha (le_add_of_nonneg_right h₀.le) 2)
  rw [cov_self g.mem]
  exact g.bound.trans (pow_le_pow_left₀ hb (le_add_of_nonneg_right h₀.le) 2)

local instance arcPinSpreadOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
theorem one_le_jetPrice : 1 ≤ jetPrice := by
  have hh := Cube.heat_sum.choose_spec.2 zero_lt_one le_rfl {(0 : I)}
  have h₀ : frequency (0:I) = 0 := by
    simp [frequency,periodicFrequency,gridPoint,squareSum]
  rw [Finset.sum_singleton,h₀,mul_zero,Real.exp_zero,one_pow,div_one] at hh
  unfold jetPrice
  linarith only [hh]

end Critical.LinearFlow.Meter
