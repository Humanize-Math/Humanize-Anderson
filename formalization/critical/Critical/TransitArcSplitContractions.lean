import Critical.TransitArcStoppedTable

noncomputable section
namespace Critical.LinearFlow.Meter
open Set MeasureTheory Filter Topology PAM4D FixedMass Readout
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000

local notation "Op" => UnitTorusOperator
local notation "E₀" => UnitTorusL2

local notation "I" => Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {d : Modes.Sample Ω} {z : Ω}
  {a x : Coordinates.Kinetic} {s t M : ℝ}

open Shield.Alarm.Mass
variable {L : Coordinates.Kinetic} {σ H N W A B D : ℝ} {P : Ω → Op}
  {μ : Measure Ω}

open Compare
variable {K ε : ℝ} {w y : Fast} {J C : ℝ}

namespace Table
variable {b : Table Ω} {i j : ℕ} {u : ℝ} {Q : Ω → Op}

theorem split_contractions {E : ℕ → ℝ}
    (h : let S := b.stop i u t Q
         ∀ j < S.n, Contractions μ (S.d j) (S.t j) (S.t (j+1)) a L (S.P j)
           (W/N) (S.duration j) (E j)) :
    (∀ j < i, Contractions μ (b.d j) (b.t j) (b.t (j+1)) a L (b.P j)
      (W/N) (b.duration j) (E j)) ∧
    Contractions μ (b.d i) (b.t i) t a L (b.P i) (W/N) (u-b.time i) (E i) := by
  constructor
  · intro j hj
    simpa only [duration,Table.stop,if_pos hj.le,if_pos (Nat.succ_le_of_lt hj)] using
      h j (Nat.lt_succ_of_lt hj)
  simpa only [duration,Table.stop,if_pos le_rfl,if_neg (Nat.not_succ_le_self _)] using
    h i (Nat.lt_succ_self i)

end Table
end Critical.LinearFlow.Meter
