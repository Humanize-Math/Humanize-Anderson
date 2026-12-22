import Critical.StripFrozen

/-! All switches of the measurement up to an interior observation
are controlled by the same partition, for every coordinate. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}


namespace StripChain
open Chart Lifts Modes
variable [CompleteSpace E] {p : StripChain E a b} {π : E →L[ℝ] MatrixData}
    {x : E} {K N δ c d : ℝ} {j : ℕ}


variable {F : ℕ → ℝ × E × E → ℝ} {U : ℕ → ℝ → Prop} {V H y : ℝ}

theorem Varying.track (h : p.Varying π x U F K N δ c d)
    (hb : p.Budget π x K N δ c) (hj : j < p.n) (ht : t ∈ p.arc j)
    (hu : p.Until U j t)
    (hr : p.Refresh π x F (fieldCost K N c) (sensitivity K N δ d) j t y) :
    (hb.prefix hj ht).Track (p.seen x F 0 (p.time 0)) y d := by
  let z (i : ℕ) := if i ≤ j then p.seen x F i (p.time i) else y
  let w (i : ℕ) := p.seen x F i (p.cut t (i+1))
  have hz (i) (hi : i ≤ j) : z i = p.seen x F i (p.time i) := if_pos hi
  have he (i) (hi : i ≤ j) : ∃ q, |q-w i| ≤ fieldCost K N c ∧
      |z (i+1)-q| ≤ sensitivity K N δ d *
        ‖π (p.tip x j t (i+1))-π (p.tip x j t i)‖ := by
    rw [tip_eq ht hi,tip,if_pos hi]
    unfold w
    rcases hi.eq_or_lt with rfl|hil
    · have hlast : z (i+1) = y := if_neg (Nat.not_succ_le_self _)
      rw [hlast,cut,min_eq_right ht.2]
      exact hr
    rw [cut_eq ht hil,hz _ hil,p.right]
    exact h.change i (Nat.lt_of_le_of_lt hil hj)
      (hu.1 i hil _ (right_mem_Icc.mpr (p.le i)))
      (hu.at_time hil (left_mem_Icc.mpr (p.le (i+1))) ((p.order hil).trans ht.1))
  choose! q hq using he
  refine Partition.of_changes (z := z) (w := w) (u := q) (hz 0 (Nat.zero_le _))
    (show z (j+1) = y from if_neg (Nat.not_succ_le_self _)) ?_
    (fun i hi => (hq i (Nat.le_of_lt_succ hi)).1)
    (fun i hi => (hq i (Nat.le_of_lt_succ hi)).2)
  intro i hi
  have hi' : i ≤ j := Nat.le_of_lt_succ hi
  change |w i - z i| ≤ (p.cut t (i+1)-p.cut t i)*_
  rw [cut_eq ht hi',hz i hi']
  exact h.fixed.bound hj ht hu hi'

end StripChain
end Critical.Trajectory
