import Critical.TransitArcShiftedEntry

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance arcShiftCellSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

local instance arcShiftCellOne : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
variable {F G : Ω → E₀} {X : Ω → ℝ} {w : I → ℝ}


namespace Drop
variable {b f : ℝ → Modes.Sample Ω} {Q : Ω → Op} {r h u : ℝ} {ρ : ℝ}
open Seed

open Shield.Alarm

def cellRead (p : Cover ρ) (d : Modes.Sample Ω) (t : ℝ) (a : Coordinates.Kinetic)
    (i : Fin p.n) (z : Ω) :=
  (refSum t a 0)^2*(⟪slice p i unitVector,reaction d t a z unitVector⟫_ℂ).re/ρ^2

def cellSlope (p : Cover ρ) (b : ℝ → Modes.Sample Ω) (r t : ℝ)
    (a L : Coordinates.Kinetic) (σ h : ℝ) (i : Fin p.n) (z : Ω) :=
  h⁻¹*(cellRead p (b (shiftBy r σ h)) t (a+h • L) i z - cellRead p (b r) t a i z)

theorem read_cells (p : Cover ρ) (hw : 0 < ρ) (d : Modes.Sample Ω) (t : ℝ)
    (a : Coordinates.Kinetic) (z : Ω) :
    ordinary d t a 0 z + refSum t a 0 = ρ^2*∑ i, cellRead p d t a i z := by
  simp only [cellRead,← Finset.sum_div,mul_div_cancel₀ _ (sq_pos_of_pos hw).ne',
    ← Finset.mul_sum,← Complex.re_sum,← sum_inner,slice_sum]
  exact sub_add_cancel _ _

theorem measured_cells (p : Cover ρ) (hw : 0 < ρ) (b : ℝ → Modes.Sample Ω)
    (r t : ℝ) (a L : Coordinates.Kinetic) (σ h : ℝ) (z : Ω) :
    measuredSlope b r t a L σ h z = ρ^2*∑ i, cellSlope p b r t a L σ h i z := by
  simp only [cellSlope,← Finset.mul_sum,Finset.sum_sub_distrib]
  rw [mul_left_comm, mul_sub (ρ^2),← read_cells p hw,← read_cells p hw,shift_price,
    add_sub_add_right_eq_sub]
  rfl

end Drop
end Critical.LinearFlow.Meter
