import Critical.FastTableEndpoints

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

/-- Stop in a heat interval. The last row uses the same sample as row i.
Only the screening time and its derivative have changed. -/
def stop (b : Table Ω) (i : ℕ) (u t : ℝ) (Q : Ω → Op) : Table Ω where
  n := i+1
  time l := if l ≤ i then b.time l else u
  t l := if l ≤ i then b.t l else t
  d l := if l ≤ i then b.d l else b.d i
  P l := if l ≤ i then b.P l else Q

theorem Valid.stopped (h : Valid b a) (hi : i ≤ b.n) (hu : b.time i ≤ u)
    (hs : Safe (b.d i) t a M) (hq : Mark Q) : Valid (b.stop i u t Q) a := by
  constructor
  · intro j k hj
    by_cases hk : k ≤ i
    · simpa only [Table.stop,if_pos hk,if_pos (hj.trans hk)] using h.order hj
    by_cases hl : j ≤ i
    · simpa only [Table.stop,if_neg hk,if_pos hl] using (h.order hl).trans hu
    simp only [Table.stop,if_neg hk,if_neg hl,le_refl]
  · intro j _
    by_cases hj : j ≤ i
    · simpa only [Table.stop,if_pos hj] using h.marked _ (hj.trans hi)
    simpa only [Table.stop,if_neg hj] using hq
  · intro j _
    by_cases hj : j ≤ i
    · simpa only [Table.stop,if_pos hj] using h.start _ (hj.trans hi)
    exact ⟨M,by simpa only [Table.stop,if_neg hj] using hs⟩
  intro j hj
  change j < i+1 at hj
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji|rfl
  · simpa only [Table.stop,if_pos hji.le,if_pos (Nat.succ_le_of_lt hji)] using
      h.stop j (hji.trans_le hi)
  exact ⟨M,by simpa only [Table.stop,if_pos le_rfl,if_neg (Nat.not_succ_le_self _)] using hs.origin⟩

theorem Intervals.stop {E F G : ℕ → ℝ}
    (hc : ∀ j < i, Contractions μ (b.d j) (b.t j) (b.t (j+1)) a L (b.P j)
      (W/N) (b.duration j) (E j))
    (ha : ∀ j < i, Insertion μ (b.d j) (b.d (j+1)) (b.t (j+1)) a L
      (changeScreen (b.d j) (b.t j) (b.t (j+1)) a (b.P j)) (b.P (j+1))
      (W/N) (F j) (G j))
    (he : Contractions μ (b.d i) (b.t i) t a L (b.P i) (W/N) (u-b.time i) (E i))
    (hf : Insertion μ (b.d i) (b.d i) t a L
      (changeScreen (b.d i) (b.t i) t a (b.P i)) Q (W/N) (F i) (G i)) :
    Intervals (b.stop i u t Q) μ a L W N E F G := by
  constructor <;> intro j hj <;> change j < i+1 at hj
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji|rfl
    · simpa only [duration,Table.stop,if_pos hji.le,if_pos (Nat.succ_le_of_lt hji)] using hc j hji
    simpa only [duration,Table.stop,if_pos le_rfl,if_neg (Nat.not_succ_le_self _)] using he
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hji|rfl
  · simpa only [Table.stop,if_pos hji.le,if_pos (Nat.succ_le_of_lt hji)] using ha j hji
  simpa only [Table.stop,if_pos le_rfl,if_neg (Nat.not_succ_le_self _)] using hf

end Table
end Critical.LinearFlow.Meter
