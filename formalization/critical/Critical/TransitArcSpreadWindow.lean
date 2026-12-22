import Critical.TransitArcSpreadEnd

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcSpreadWindowSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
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

open Seed Shield.Alarm
local notation "e₀" => torusOperatorMode 1 (0:Grid 4)
variable {b : Seed.Cover w} {F G₁ : Ω → E₀}

variable {G₂ F₁ : Ω → E₀} {D₀ : ℝ} {ν : ProbabilityMeasure Ω}
local notation "μ₀" => (ν : Measure Ω)

open RealAxis
variable {η Z K : ℝ} {a₀ : HeatSymbol} {b₀ : Seed.Cover (Real.sqrt t)}


variable {β ξ : ℝ}


theorem end_leg_window (hb : 0 < β) (hd : δ < 1/200) (hx : 2*ξ+δ < 1/2) :
    ∀ᶠ N : ℝ in atTop, Real.sqrt (N^ξ)/N ≤ N^(-(2*δ))/N/(2*endSpread β N) := by
  have he : 0 < 1-4*δ-ξ := by linarith only [hd,hx]
  filter_upwards [(tendsto_rpow_atTop he).eventually (eventually_ge_atTop (1024/β)),
    eventually_gt_atTop (0:ℝ)] with N hN hn
  have hp := Real.rpow_pos_of_pos hn ξ
  rw [le_div_iff₀ (by unfold endSpread; positivity),div_mul_eq_mul_div]
  refine div_le_div_of_nonneg_right ?_ hn.le
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow,Real.sq_sqrt hp.le,endSpread,mul_pow,Real.sq_sqrt (by positivity)]
  have he' : (N^(-(2*δ)))^2 * N = N^ξ * N^(1-4*δ-ξ) := by
    rw [← Real.rpow_mul_natCast hn.le,← Real.rpow_add hn,← Real.rpow_add_one hn.ne']
    congr 1
    push_cast
    ring
  apply le_of_mul_le_mul_right _ hn
  rw [he']
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hN hp.le)
  field_simp
  ring

end Critical.LinearFlow.Meter
