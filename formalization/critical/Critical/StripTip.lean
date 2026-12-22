import Critical.StripFollowing
import Critical.StripPartition
import Critical.ClockVariation

/-! The clock and kinetic partition up to a possibly interior point.
The last displacement is paid for by the actual elapsed time. -/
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

def cut (p : StripChain E a b) (t : ℝ) (i : ℕ) := min (p.time i) t

def tip (p : StripChain E a b) (x : E) (j : ℕ) (t : ℝ) (i : ℕ) :=
  if i ≤ j then p.node x i else p.piece x j t

omit [NormedSpace ℝ E] [CompleteSpace E] in
theorem cut_eq (ht : t ∈ p.arc j) {i : ℕ} (hi : i ≤ j) :
    p.cut t i = p.time i := min_eq_left ((p.order hi).trans ht.1)

theorem tip_eq (ht : t ∈ p.arc j) {i : ℕ} (hi : i ≤ j) :
    p.tip x j t (i+1) = p.piece x i (p.cut t (i+1)) := by
  rcases hi.eq_or_lt with rfl|hl
  · rw [tip,if_neg (Nat.not_succ_le_self _),cut,min_eq_right ht.2]
  rw [tip,if_pos (show i+1 ≤ j from hl),cut_eq ht hl,p.right]

def Budget.prefix (h : p.Budget π x K N δ c) (hj : j < p.n) (ht : t ∈ p.arc j) :
    Partition K N δ c where
  n := j+1
  θ i := p.cut t (i+1) - p.cut t i
  count := (Nat.cast_le.mpr (show j+1 ≤ p.n from hj)).trans h.count
  length := by
    rw [Finset.sum_range_sub,cut_eq ht (Nat.zero_le _),p.start]
    have hh := ht.2.trans ((p.order (show j+1 ≤ p.n from hj)).trans_eq p.stop)
    exact (sub_le_sub_right ((min_le_right _ _).trans hh) a).trans h.length
  nonneg i _ := sub_nonneg.mpr (min_le_min (p.le i) le_rfl)
  anchor i := π (p.tip x j t i)
  speed i hi := by
    have hi' : i ≤ j := Nat.le_of_lt_succ hi
    have he : p.cut t (i+1) ∈ p.arc i :=
      ⟨le_min (p.le i) ((p.order hi').trans ht.1),min_le_left _ _⟩
    rw [tip_eq ht hi',tip,if_pos hi',cut_eq ht hi']
    apply Secant.chord
    rw [← dist_eq_norm,mul_comm]
    exact p.anchor π x h.speed (hi'.trans_lt hj) he
  rate := h.rate

end StripChain
end Critical.Trajectory
