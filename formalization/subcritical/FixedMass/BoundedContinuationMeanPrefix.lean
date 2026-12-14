import FixedMass.ContinuationMeanPrefix

/-! Continuation through the actual finite schedule, including the last
ordinary interval and only the jumps that occur before it. -/

open Set

namespace FixedMass

structure BoundedContinuationInputsWithMeanPrefix (N : ℕ) (d : ContinuationData) : Prop where
  initial : d.StrictRough (d.tailBefore 0 0)
  nextTail : ∀ i < N, d.tailBefore (i+1) 0 = d.tailDuringJump i 1
  weakOnInterval : ∀ i ≤ N, d.History i → d.Rough (d.tailBefore i 0) →
    ∀ u ∈ Icc (0:ℝ) 1, d.weakBefore i u
  momentEstimate : ∀ i ≤ N, d.History i → ∀ u ∈ Icc (0:ℝ) 1,
    d.MeanPrefix i u → d.weakBefore i u → d.momentsBefore i u
  roughImprovement : ∀ i ≤ N, d.History i → ∀ u ∈ Icc (0:ℝ) 1,
    d.MeanPrefix i u → d.weakBefore i u → d.momentsBefore i u → d.StrictRough (d.tailBefore i u)
  rareImprovement : ∀ i < N, d.History i → d.MeanPrefix i 1 →
    d.weakBefore i 1 → d.momentsBefore i 1 → d.activationProbability i ≤ d.rareBound i/2
  jumpMomentEstimate : ∀ i < N, d.Rare i → d.MeanPrefix i 1 → d.momentsBefore i 1 →
    ∀ u ∈ Icc (0:ℝ) 1, d.MeanJumpThrough i u → d.momentsDuringJump i u
  jumpRoughImprovement : ∀ i < N, d.History i → d.Rare i → d.MeanPrefix i 1 →
    ∀ u ∈ Icc (0:ℝ) 1, d.MeanJumpThrough i u → d.momentsDuringJump i u → d.StrictRough (d.tailDuringJump i u)

theorem ContinuationInputsWithMeanPrefix.bounded {d : ContinuationData}
    (h : ContinuationInputsWithMeanPrefix d) (N : ℕ) : BoundedContinuationInputsWithMeanPrefix N d :=
  ⟨h.initial,fun i _ ↦ h.nextTail i,fun i _ ↦ h.weakOnInterval i,
    fun i _ ↦ h.momentEstimate i,fun i _ ↦ h.roughImprovement i,
    fun i _ ↦ h.rareImprovement i,fun i _ ↦ h.jumpMomentEstimate i,fun i _ ↦ h.jumpRoughImprovement i⟩

namespace BoundedContinuationInputsWithMeanPrefix

variable {N : ℕ} {d : ContinuationData} (h : BoundedContinuationInputsWithMeanPrefix N d)
include h

theorem in_interval {i : ℕ} (hi : i ≤ N) (hHistory : d.History i) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hMean : d.MeanPrefix i u) :
    d.weakBefore i u ∧ d.momentsBefore i u ∧ d.StrictRough (d.tailBefore i u) := by
  have hLeft : d.Rough (d.tailBefore i 0) := by
    cases i with
    | zero => exact d.rough_of_strict h.initial
    | succ j =>
      rw [h.nextTail j ((Nat.lt_succ_self j).trans_le hi)]
      exact (hHistory j (Nat.lt_succ_self j)).2.2 1 (by norm_num)
  have hWeak := h.weakOnInterval i hi hHistory hLeft u hu
  have hMom := h.momentEstimate i hi hHistory u hu hMean hWeak
  exact ⟨hWeak,hMom,h.roughImprovement i hi hHistory u hu hMean hWeak hMom⟩

private theorem rare_of_pre_jump {i : ℕ} (hi : i < N) (hHistory : d.History i) (hMean : d.MeanPrefix i 1)
    (hWeak : d.weakBefore i 1) (hMom : d.momentsBefore i 1) : d.Rare i :=
  (h.rareImprovement i hi hHistory hMean hWeak hMom).trans
    (div_le_self (Real.exp_pos _).le (by norm_num))

private theorem jump_with_history {i : ℕ} (hi : i < N) (hHistory : d.History i) (hMean : d.MeanPrefix i 1)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hJumpMean : d.MeanJumpThrough i u) :
    d.Rare i ∧ ∀ t ∈ Icc (0:ℝ) u, d.momentsDuringJump i t ∧ d.StrictRough (d.tailDuringJump i t) := by
  obtain ⟨hWeak,hMom,_⟩ := h.in_interval hi.le hHistory (u := 1) (by norm_num) hMean
  have hRare := h.rare_of_pre_jump hi hHistory hMean hWeak hMom
  refine ⟨hRare,?_⟩
  intro t ht
  have htUnit : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hu.2⟩
  have hT : d.MeanJumpThrough i t := fun v hv ↦ hJumpMean v ⟨hv.1,hv.2.trans ht.2⟩
  have hMomJ := h.jumpMomentEstimate i hi hRare hMean hMom t htUnit hT
  exact ⟨hMomJ,h.jumpRoughImprovement i hi hHistory hRare hMean t htUnit hT hMomJ⟩

theorem on_mean_prefix {i : ℕ} (hi : i ≤ N) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hMean : d.MeanPrefix i u) :
    d.History i ∧ ∀ t ∈ Icc (0:ℝ) u, d.weakBefore i t ∧ d.momentsBefore i t ∧ d.StrictRough (d.tailBefore i t) := by
  have hHistory : d.History i := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hPrior : d.History j := fun k hk ↦ ih k hk (hk.trans hj)
      have hMeanJ := ContinuationData.meanPrefix_earlier hMean hj
      have hjN := hj.trans_le hi
      obtain ⟨hRare,hJump⟩ := h.jump_with_history hjN hPrior hMeanJ (u := 1) (by norm_num) (hMean.1 j hj).2
      refine ⟨?_,hRare,fun t ht ↦ d.rough_of_strict (hJump t ht).2⟩
      intro t ht
      exact d.rough_of_strict
        (h.in_interval hjN.le hPrior ht (ContinuationData.meanPrefix_mono hMeanJ ht.2)).2.2
  exact ⟨hHistory,fun t ht ↦ h.in_interval hi hHistory ⟨ht.1,ht.2.trans hu.2⟩
    (ContinuationData.meanPrefix_mono hMean ht.2)⟩

theorem before_jump {i : ℕ} (hi : i < N) (hMean : d.MeanPrefix i 1) : d.Rare i := by
  obtain ⟨hHistory,hBefore⟩ := h.on_mean_prefix hi.le (by norm_num) hMean
  obtain ⟨hWeak,hMom,_⟩ := hBefore 1 (by norm_num)
  exact h.rare_of_pre_jump hi hHistory hMean hWeak hMom

theorem into_jump {i : ℕ} (hi : i < N) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hMean : d.MeanPrefix i 1) (hJumpMean : d.MeanJumpThrough i u) :
    d.Rare i ∧ ∀ t ∈ Icc (0:ℝ) u, d.momentsDuringJump i t ∧ d.StrictRough (d.tailDuringJump i t) :=
  h.jump_with_history hi (h.on_mean_prefix hi.le (by norm_num) hMean).1 hMean hu hJumpMean

end BoundedContinuationInputsWithMeanPrefix
end FixedMass
