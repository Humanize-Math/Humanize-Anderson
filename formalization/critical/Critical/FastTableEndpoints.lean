import Critical.FastTable

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local instance fasttableundefinedSeparable : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω} [IsProbabilityMeasure μ]

open Compare
variable {K ε : ℝ} {w y : Fast} {J C : ℝ}

namespace Table
variable {b : Table Ω}

structure Checks (b : Table Ω) (μ : Measure Ω) (a L : Coordinates.Kinetic)
    (w y : Fast) (W K N ε : ℝ) where
  E : ℕ → ℝ
  F : ℕ → ℝ
  G : ℕ → ℝ
  intervals : Intervals b μ a L W N E F G
  window : Window b μ a L W N K
  total : b.total μ a L W N E F G ≤ K/N*ε
  D : ℝ
  C : ℝ
  A : ℝ
  H : ℝ
  control : Control D C
  input : Close w y a L ((b.data μ a L W N).b 0)
    ((b.data μ a L W N).v 0) W N D A H
  finish : Finish μ (b.d b.n) (b.t b.n) a L (b.P b.n) W N D A H
  error : C*(1+H)*A ≤ K*ε

theorem Checks.linearized (h : Checks b μ a L w y W K N ε)
    (hv : Valid b a) (hn : 0 < N) (hw : 0 < W) :
    Nonempty (Linearized w y (reading μ N (b.t b.n) (b.d b.n) a)
      (measuredShift μ N (b.t b.n) a (b.d b.n) (b.P b.n) a) a W K N ε) := by
  let d := h.intervals.bounds hv hn h.window h.total
  refine ⟨⟨d.path,L,rfl,rfl,d.bounds,h.D,h.C,h.H,h.A,h.control,?_,?_,h.error⟩⟩
  · rw [d.point,d.mark]
    exact h.input
  rw [d.point,d.mark]
  obtain ⟨_,hs⟩ := hv.start b.n le_rfl
  exact h.finish.close hs hw (hv.marked b.n le_rfl)

end Table
end Critical.LinearFlow.Meter

