import Critical.StripChain

/-! Exact anchor grid. Time runs from -L₀ to -L₁. Each integer strip
has its own mesh size and may be truncated at either endpoint. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}


def mark (n k : ℕ) : ℝ := -(n:ℝ)-1+k/(n:ℝ)^4

structure Slot (n : ℕ) (u v : ℝ) : Prop where
  pos : 0 < n
  order : u ≤ v
  sub : ∃ k < n^4, mark n k ≤ u ∧ v ≤ mark n (k+1)

namespace Slot
variable {n : ℕ} {u v : ℝ}

theorem length (h : Slot n u v) : v-u ≤ 1/(n:ℝ)^4 := by
  obtain ⟨k,_,hl,hr⟩ := h.sub
  refine (sub_le_sub hr hl).trans_eq ?_
  unfold mark
  push_cast
  ring

theorem strip (h : Slot n u v) : -(n:ℝ)-1 ≤ u ∧ v ≤ -(n:ℝ) := by
  obtain ⟨k,hk,hl,hr⟩ := h.sub
  constructor
  · exact (le_add_of_nonneg_right (by positivity : 0 ≤ (k:ℝ)/(n:ℝ)^4)).trans hl
  have hn := h.pos
  have hh : ((k+1:ℕ):ℝ)/(n:ℝ)^4 ≤ 1 := by
    rw [div_le_one (by positivity)]
    exact_mod_cast (show k+1 ≤ n^4 from hk)
  unfold mark at hr
  linarith only [hr,hh]

end Slot

structure Grid (a b : ℝ) where
  n : ℕ
  time : ℕ → ℝ
  label : ℕ → ℕ
  start : time 0 = a
  stop : time n = b
  slot : ∀ j < n, Slot (label j) (time j) (time (j+1))

namespace Grid
variable {c : ℝ} (p : Grid a b)

theorem mono {i j : ℕ} (h : i ≤ j) (hj : j ≤ p.n) : p.time i ≤ p.time j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ k _ ih => exact (ih (Nat.le_of_succ_le hj)).trans (p.slot k hj).order

def schedule (field : ℕ → StripField E) : StripChain E a b where
  n := p.n
  time j := p.time (min j p.n)
  start := by simp [p.start]
  stop := by simp [p.stop]
  order := fun _ _ h => p.mono (min_le_min_right _ h) (min_le_right _ _)
  field j := field (p.label j)

omit [NormedSpace ℝ E] in
theorem scheduled (field : ℕ → StripField E) {j : ℕ} (hj : j < p.n) :
    Slot (p.label j) ((p.schedule field).time j) ((p.schedule field).time (j+1)) := by
  simpa only [schedule,min_eq_left hj.le,min_eq_left (show j+1 ≤ p.n from hj)] using p.slot j hj

def join (q : Grid b c) : Grid a c where
  n := p.n+q.n
  time j := if j ≤ p.n then p.time j else q.time (j-p.n)
  label j := if j < p.n then p.label j else q.label (j-p.n)
  start := by simp [p.start]
  stop := by
    split
    · have hh : q.n = 0 := by omega
      rw [hh,Nat.add_zero,p.stop,← q.stop,hh,q.start]
    · rw [Nat.add_sub_cancel_left,q.stop]
  slot j hj := by
    by_cases h : j < p.n
    · rw [if_pos h,if_pos h.le,if_pos (show j+1 ≤ p.n by omega)]
      exact p.slot j h
    rw [if_neg h,if_neg (show ¬ j+1 ≤ p.n by omega),
      show j+1-p.n = (j-p.n)+1 by omega]
    have he : (if j ≤ p.n then p.time j else q.time (j-p.n)) = q.time (j-p.n) := by
      split
      · rw [show j = p.n by omega,Nat.sub_self,p.stop,q.start]
      · rfl
    rw [he]
    exact q.slot _ (by omega)

end Grid
end Critical.Trajectory
