import Critical.StripMean

/-! Stop the comparison at any time on the current piece. The final
measurement may include a fresh change of scheme or merely the
uncorrected final value. -/
noncomputable section
namespace Critical.Trajectory
open Filter Set Metric
open scoped NNReal Topology
set_option maxHeartbeats 260000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b t : ℝ}


namespace StripChain
variable [CompleteSpace E] {p : StripChain E a b} {x : E} {j : ℕ} {V J y : ℝ}
    {F : ℕ → ℝ × E × E → ℝ}

def seen (p : StripChain E a b) (x : E) (F : ℕ → ℝ × E × E → ℝ) (i : ℕ) (u : ℝ) :=
  F i (p.frame x i u)

def Partial (p : StripChain E a b) (x : E) (F : ℕ → ℝ × E × E → ℝ)
    (j : ℕ) (t V J y : ℝ) : Prop :=
  (∀ i ≤ j, Slow (p.seen x F i) (p.time i) (min (p.time (i+1)) t) V) ∧
  (∀ i < j, |p.seen x F (i+1) (p.time (i+1))-p.seen x F i (p.time (i+1))| ≤ J) ∧
  |y-p.seen x F j t| ≤ J

theorem Partial.held {L : ℝ} {p : StripChain E (-L) b}
    (h : p.Partial x F j t V J y) (ht : t ∈ p.arc j) :
    ∃ r : Cap.HeldMean L (-t) (p.seen x F 0 (p.time 0)) y,
      r.k = j+1 ∧ r.V = V ∧ r.J = J := by
  let s (i : ℕ) := min (p.time i) t
  let z (i : ℕ) := if i ≤ j then p.seen x F i (p.time i) else y
  let w (i : ℕ) := p.seen x F i (s (i+1))
  have he (i) (hi : i ≤ j) : s i = p.time i := min_eq_left ((p.order hi).trans ht.1)
  have hs : s (j+1) = t := min_eq_right ht.2
  have hm : Monotone s := fun _ _ h => min_le_min (p.order h) le_rfl
  have hv (i) (hi : i < j+1) : |w i-z i| ≤ V*(s (i+1)-s i) := by
    have hh := (h.1 i (Nat.le_of_lt_succ hi)).cost (by
      change p.time i ≤ s (i+1)
      exact (he _ (Nat.le_of_lt_succ hi)).ge.trans (hm (Nat.le_succ i)))
    rw [Real.dist_eq] at hh
    unfold z
    rw [if_pos (Nat.le_of_lt_succ hi),he _ (Nat.le_of_lt_succ hi)]
    exact hh
  have hj (i) (hi : i < j+1) : |z (i+1)-w i| ≤ J := by
    rcases (Nat.le_of_lt_succ hi).eq_or_lt with rfl|hil
    · simp only [w,z,if_neg (Nat.not_succ_le_self _),hs]
      exact h.2.2
    unfold z w
    rw [if_pos (show i+1 ≤ j from hil),he _ hil]
    exact h.2.1 i hil
  have hh : ∃ r : Cap.HeldMean L (-t) (z 0) (z (j+1)), r.k = j+1 ∧ r.V = V ∧ r.J = J :=
    ⟨Cap.HeldMean.of_variation _ s z w ((he _ (Nat.zero_le _)).trans p.start)
      (by rw [hs,neg_neg]) hm hv hj,rfl,rfl,rfl⟩
  have hz₀ : z 0 = p.seen x F 0 (p.time 0) := if_pos (Nat.zero_le _)
  have hz₁ : z (j+1) = y := if_neg (Nat.not_succ_le_self _)
  rwa [hz₀,hz₁] at hh

end StripChain
end Critical.Trajectory
