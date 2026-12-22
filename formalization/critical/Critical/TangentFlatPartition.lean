import Critical.PivotRadii

/-! Split a logarithmic interval at prescribed observation times, keeping
the lengths of all the resulting blocks within one of the chosen width. -/
noncomputable section
namespace Critical.Tangent.Radii
open Filter Set
set_option maxHeartbeats 320000

structure Partition (t x y : ℝ) where
  count : ℕ
  time : ℕ → ℝ
  start : time 0 = x
  stop : time count = y
  widths : ∀ i < count, time (i+1) - time i ∈ Icc t (t+1)

namespace Partition
variable {t x y z u : ℝ}

def equal (ht : 0 < t) (h : t*(t+1) ≤ y-x) : Partition t x y where
  count := ⌊(y-x)/t⌋₊
  time i := x + i*((y-x)/⌊(y-x)/t⌋₊)
  start := by simp
  stop := by
    have hk := (round_step ht h).1
    rw [mul_div_cancel₀ _ hk.ne',add_sub_cancel]
  widths i _ := by
    push_cast
    rw [show x+((i:ℝ)+1)*((y-x)/⌊(y-x)/t⌋₊)-(x+i*((y-x)/⌊(y-x)/t⌋₊)) =
      (y-x)/⌊(y-x)/t⌋₊ by ring]
    exact (round_step ht h).2.2

def join (a : Partition t x y) (b : Partition t y z) : Partition t x z where
  count := a.count+b.count
  time i := if i ≤ a.count then a.time i else b.time (i-a.count)
  start := by simp [a.start]
  stop := by
    split
    · rename_i h
      rw [show a.count+b.count = a.count by omega,a.stop,← b.stop,show b.count = 0 by omega,b.start]
    · rw [Nat.add_sub_cancel_left,b.stop]
  widths i hi := by
    by_cases h : i < a.count
    · rw [if_pos (show i+1 ≤ a.count from h),if_pos h.le]
      exact a.widths i h
    have he : (if i ≤ a.count then a.time i else b.time (i-a.count)) = b.time (i-a.count) := by
      split
      · rw [show i = a.count by omega,Nat.sub_self,a.stop,b.start]
      · rfl
    rw [he,if_neg (show ¬ i+1 ≤ a.count by omega),show i+1-a.count = i-a.count+1 by omega]
    exact b.widths _ (by omega)

theorem left (a : Partition t x y) (b : Partition t y z) (i : ℕ) (hi : i ≤ a.count) :
    (a.join b).time i = a.time i := if_pos hi

theorem mono (a : Partition t x y) (ht : 0 ≤ t) : MonotoneOn a.time (Iic a.count) := by
  intro i _ j hj hij
  change j ≤ a.count at hj
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih =>
    exact (ih (Nat.le_of_succ_le hj)).trans (sub_nonneg.mp (ht.trans (a.widths k hj).1))

theorem total (a : Partition t x y) :
    (a.count:ℝ)*t ≤ y-x ∧ y-x ≤ (a.count:ℝ)*(t+1) := by
  have hh (i : ℕ) (hi : i ≤ a.count) :
      (i:ℝ)*t ≤ a.time i-x ∧ a.time i-x ≤ (i:ℝ)*(t+1) := by
    induction i with
    | zero => simp [a.start]
    | succ i ih =>
      have h := ih (Nat.le_of_succ_le hi)
      have hd := a.widths i hi
      push_cast
      constructor <;> linarith only [h.1,h.2,hd.1,hd.2]
  simpa only [a.stop] using hh a.count le_rfl

end Partition
end Critical.Tangent.Radii
