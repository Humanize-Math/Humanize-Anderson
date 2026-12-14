import FixedMass.ContinuationMeanPrefix

/-! A continuation history supplies the current entry bound. It also
allows the weak estimate at every point of the reached flow interval. -/

open Set

namespace FixedMass

theorem ContinuationData.rough_entry_of_history {d : ContinuationData}
    (hInitial : d.StrictRough (d.tailBefore 0 0))
    (hNext : ∀ i, d.tailBefore (i+1) 0 = d.tailDuringJump i 1)
    {i : ℕ} (hHistory : d.History i) :
    d.Rough (d.tailBefore i 0) := by
  cases i with
  | zero => exact d.rough_of_strict hInitial
  | succ i =>
    rw [hNext i]
    exact (hHistory i (Nat.lt_succ_self _)).2.2 1 ⟨zero_le_one,le_rfl⟩

theorem ContinuationData.weak_prefix_of_history {d : ContinuationData}
    (hInitial : d.StrictRough (d.tailBefore 0 0))
    (hNext : ∀ i, d.tailBefore (i+1) 0 = d.tailDuringJump i 1)
    (hWeak : ∀ i, d.History i → d.Rough (d.tailBefore i 0) →
      ∀ v ∈ Icc (0:ℝ) 1, d.weakBefore i v)
    {i : ℕ} (hHistory : d.History i) {u : ℝ} (hu : u ≤ 1) :
    ∀ v ∈ Icc (0:ℝ) u, d.weakBefore i v :=
  fun v hv ↦ hWeak i hHistory (d.rough_entry_of_history hInitial hNext hHistory) v
    ⟨hv.1,hv.2.trans hu⟩

end FixedMass
