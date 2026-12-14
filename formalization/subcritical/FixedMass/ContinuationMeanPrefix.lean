import FixedMass.Bootstrap

/-! Cumulative estimates retain the mean bands of all elapsed pieces. -/

open Set

namespace FixedMass

structure ContinuationInputsWithMeanPrefix (d : ContinuationData) : Prop where
  initial : d.StrictRough (d.tailBefore 0 0)
  nextTail : ∀ i, d.tailBefore (i+1) 0 = d.tailDuringJump i 1
  weakOnInterval : ∀ i, d.History i → d.Rough (d.tailBefore i 0) →
    ∀ u ∈ Icc (0:ℝ) 1, d.weakBefore i u
  momentEstimate : ∀ i, d.History i → ∀ u ∈ Icc (0:ℝ) 1,
    d.MeanPrefix i u → d.weakBefore i u → d.momentsBefore i u
  roughImprovement : ∀ i, d.History i → ∀ u ∈ Icc (0:ℝ) 1,
    d.MeanPrefix i u → d.weakBefore i u → d.momentsBefore i u →
    d.StrictRough (d.tailBefore i u)
  rareImprovement : ∀ i, d.History i → d.MeanPrefix i 1 →
    d.weakBefore i 1 → d.momentsBefore i 1 → d.activationProbability i ≤ d.rareBound i/2
  jumpMomentEstimate : ∀ i, d.Rare i → d.MeanPrefix i 1 → d.momentsBefore i 1 →
    ∀ u ∈ Icc (0:ℝ) 1, d.MeanJumpThrough i u → d.momentsDuringJump i u
  jumpRoughImprovement : ∀ i, d.History i → d.Rare i → d.MeanPrefix i 1 →
    ∀ u ∈ Icc (0:ℝ) 1, d.MeanJumpThrough i u → d.momentsDuringJump i u →
    d.StrictRough (d.tailDuringJump i u)

theorem ContinuationInputs.withMeanPrefix {d : ContinuationData} (h : ContinuationInputs d) :
    ContinuationInputsWithMeanPrefix d :=
  ⟨h.initial,h.nextTail,h.weakOnInterval,
    fun i hi u hu hMean ↦ h.momentEstimate i hi u hu hMean.2,
    fun i hi u hu hMean ↦ h.roughImprovement i hi u hu hMean.2,
    fun i hi hMean ↦ h.rareImprovement i hi hMean.2,
    fun i hi _ ↦ h.jumpMomentEstimate i hi,
    fun i hi hj _ ↦ h.jumpRoughImprovement i hi hj⟩

theorem ContinuationData.meanPrefix_mono {d : ContinuationData} {i : ℕ} {u v : ℝ}
    (h : d.MeanPrefix i v) (hu : u ≤ v) : d.MeanPrefix i u :=
  ⟨h.1,fun t ht ↦ h.2 t ⟨ht.1,ht.2.trans hu⟩⟩

theorem ContinuationData.meanPrefix_earlier {d : ContinuationData} {i j : ℕ} {u : ℝ}
    (h : d.MeanPrefix i u) (hj : j < i) : d.MeanPrefix j 1 :=
  ⟨fun k hk ↦ h.1 k (hk.trans hj),(h.1 j hj).1⟩

private theorem continuation_in_interval_with_mean_prefix {d : ContinuationData}
    (h : ContinuationInputsWithMeanPrefix d)
    {i : ℕ} (hHistory : d.History i) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1)
    (hMean : d.MeanPrefix i u) :
    d.weakBefore i u ∧ d.momentsBefore i u ∧ d.StrictRough (d.tailBefore i u) := by
  have hLeft : d.Rough (d.tailBefore i 0) := by
    cases i with
    | zero => exact d.rough_of_strict h.initial
    | succ j =>
      rw [h.nextTail j]
      exact (hHistory j (Nat.lt_succ_self j)).2.2 1 (by norm_num)
  have hWeak := h.weakOnInterval i hHistory hLeft u hu
  have hMom := h.momentEstimate i hHistory u hu hMean hWeak
  exact ⟨hWeak,hMom,h.roughImprovement i hHistory u hu hMean hWeak hMom⟩

private theorem rare_of_pre_jump_with_mean_prefix {d : ContinuationData}
    (h : ContinuationInputsWithMeanPrefix d)
    {i : ℕ} (hHistory : d.History i) (hMean : d.MeanPrefix i 1)
    (hWeak : d.weakBefore i 1) (hMom : d.momentsBefore i 1) : d.Rare i :=
  (h.rareImprovement i hHistory hMean hWeak hMom).trans
    (div_le_self (Real.exp_pos _).le (by norm_num))

private theorem continuation_jump_with_mean_prefix {d : ContinuationData}
    (h : ContinuationInputsWithMeanPrefix d)
    {i : ℕ} (hHistory : d.History i) (hMean : d.MeanPrefix i 1)
    {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hJumpMean : d.MeanJumpThrough i u) :
    d.Rare i ∧ ∀ t ∈ Icc (0:ℝ) u, d.momentsDuringJump i t ∧ d.StrictRough (d.tailDuringJump i t) := by
  obtain ⟨hWeak,hMom,_⟩ := continuation_in_interval_with_mean_prefix h hHistory (u := 1) (by norm_num) hMean
  have hRare := rare_of_pre_jump_with_mean_prefix h hHistory hMean hWeak hMom
  refine ⟨hRare,?_⟩
  intro t ht
  have htUnit : t ∈ Icc (0:ℝ) 1 := ⟨ht.1,ht.2.trans hu.2⟩
  have hT : d.MeanJumpThrough i t := fun v hv ↦ hJumpMean v ⟨hv.1,hv.2.trans ht.2⟩
  have hJumpMom := h.jumpMomentEstimate i hRare hMean hMom t htUnit hT
  exact ⟨hJumpMom,h.jumpRoughImprovement i hHistory hRare hMean t htUnit hT hJumpMom⟩

theorem continuation_on_mean_prefix_with_mean_prefix {d : ContinuationData}
    (h : ContinuationInputsWithMeanPrefix d)
    {i : ℕ} {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hMean : d.MeanPrefix i u) :
    d.History i ∧ ∀ t ∈ Icc (0:ℝ) u, d.weakBefore i t ∧ d.momentsBefore i t ∧ d.StrictRough (d.tailBefore i t) := by
  have hHistory : d.History i := by
    intro j
    induction j using Nat.strong_induction_on with
    | h j ih =>
      intro hj
      have hPrior : d.History j := fun k hk ↦ ih k hk (hk.trans hj)
      have hMeanJ := ContinuationData.meanPrefix_earlier hMean hj
      obtain ⟨hRare,hJump⟩ := continuation_jump_with_mean_prefix h hPrior hMeanJ
        (u := 1) (by norm_num) (hMean.1 j hj).2
      refine ⟨?_,hRare,fun t ht ↦ d.rough_of_strict (hJump t ht).2⟩
      intro t ht
      exact d.rough_of_strict
        (continuation_in_interval_with_mean_prefix h hPrior ht (ContinuationData.meanPrefix_mono hMeanJ ht.2)).2.2
  exact ⟨hHistory,fun t ht ↦ continuation_in_interval_with_mean_prefix h hHistory
    ⟨ht.1,ht.2.trans hu.2⟩ (ContinuationData.meanPrefix_mono hMean ht.2)⟩

theorem continuation_before_jump_with_mean_prefix {d : ContinuationData}
    (h : ContinuationInputsWithMeanPrefix d) {i : ℕ} (hMean : d.MeanPrefix i 1) : d.Rare i := by
  obtain ⟨hHistory,hBefore⟩ := continuation_on_mean_prefix_with_mean_prefix h (by norm_num) hMean
  obtain ⟨hWeak,hMom,_⟩ := hBefore 1 (by norm_num)
  exact rare_of_pre_jump_with_mean_prefix h hHistory hMean hWeak hMom

theorem continuation_into_jump_with_mean_prefix {d : ContinuationData}
    (h : ContinuationInputsWithMeanPrefix d) {i : ℕ} {u : ℝ}
    (hu : u ∈ Icc (0:ℝ) 1) (hMean : d.MeanPrefix i 1) (hJumpMean : d.MeanJumpThrough i u) :
    d.Rare i ∧ ∀ t ∈ Icc (0:ℝ) u,
      d.momentsDuringJump i t ∧ d.StrictRough (d.tailDuringJump i t) :=
  continuation_jump_with_mean_prefix h
    (continuation_on_mean_prefix_with_mean_prefix h (by norm_num) hMean).1 hMean hu hJumpMean

end FixedMass
