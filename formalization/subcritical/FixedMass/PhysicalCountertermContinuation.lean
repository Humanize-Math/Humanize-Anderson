import FixedMass.PhysicalCountertermMeanPieces
import FixedMass.Bootstrap

/-! Read the continuation hypotheses from elapsed physical pieces and recover
the terminal rough probability in the original measure. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

set_option maxHeartbeats 450000 in
theorem continuation_meanPrefix_of_joined_path {d : ContinuationData}
    {piece : ℕ → ℝ → ℝ → ℝ} {C : ℝ} {n j : ℕ} (hj : j ≤ n)
    (hJoin : ∀ i, i+1 < 2*n+1 → piece i C 1 = piece (i+1) C 0)
    (hBefore : ∀ i ≤ n, d.meanBefore i = piece (2*i) C)
    (hJump : ∀ i < n, d.meanDuringJump i = piece (2*i+1) C)
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (hGood : ∀ t ∈ Icc 0 (((2*j : ℕ) : ℝ)+u),
      |joinedMeanPath piece (2*n+1) C t| ≤ d.meanBound) :
    d.MeanPrefix j u := by
  have hAt (i : ℕ) (hi : i < 2*n+1) (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 1)
      (hTime : (i : ℝ)+v ≤ ((2*j : ℕ) : ℝ)+u) : |piece i C v| ≤ d.meanBound := by
    rw [← joinedMeanPath_eq_piece hJoin hi hv]
    exact hGood _ ⟨add_nonneg (Nat.cast_nonneg _) hv.1,hTime⟩
  constructor
  · intro i hi
    have hPrior : i < n := hi.trans_le hj
    constructor
    · intro v hv
      rw [hBefore i hPrior.le]
      have hI : ((2*i : ℕ) : ℝ)+1 ≤ ((2*j : ℕ) : ℝ) := by
        exact_mod_cast (show 2*i+1 ≤ 2*j by omega)
      exact hAt (2*i) (by omega) v hv (by linarith only [hI,hv.2,hu.1])
    · intro v hv
      rw [hJump i hPrior]
      have hI : ((2*i+1 : ℕ) : ℝ)+1 ≤ ((2*j : ℕ) : ℝ) := by
        exact_mod_cast (show 2*i+1+1 ≤ 2*j by omega)
      exact hAt (2*i+1) (by omega) v hv (by linarith only [hI,hv.2,hu.1])
  · intro v hv
    rw [hBefore j hj]
    exact hAt (2*j) (by omega) v ⟨hv.1,hv.2.trans hu.2⟩ (add_le_add_left hv.2 _)

theorem continuation_meanPrefix_of_all_piece_bounds {d : ContinuationData}
    {piece : ℕ → ℝ → ℝ → ℝ} {C : ℝ} {n j : ℕ} (hj : j ≤ n)
    (hBefore : ∀ i ≤ n, d.meanBefore i = piece (2*i) C)
    (hJump : ∀ i < n, d.meanDuringJump i = piece (2*i+1) C)
    (hGood : ∀ i < 2*n+1, ∀ v ∈ Icc (0 : ℝ) 1, |piece i C v| ≤ d.meanBound) :
    d.MeanPrefix j 1 := by
  constructor
  · intro i hi
    have hPrior : i < n := hi.trans_le hj
    constructor
    · intro v hv
      rw [hBefore i hPrior.le]
      exact hGood (2*i) (by omega) v hv
    · intro v hv
      rw [hJump i hPrior]
      exact hGood (2*i+1) (by omega) v hv
  · intro v hv
    rw [hBefore j hj]
    exact hGood (2*j) (by omega) v hv

/-- Convert the continuation estimate to the actual terminal event probability. -/
theorem measure_terminal_event_le_of_continuation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {d : ContinuationData} (h : ContinuationInputs d)
    {n : ℕ} (hPrefix : d.MeanPrefix n 1) {z : ℝ} (hz : z ∈ Icc d.zMin d.zMax)
    {E : Set Ω} (hEvent : d.tailBefore n 1 z = μ.real E) :
    μ E ≤ ENNReal.ofReal (Real.exp (-d.tailConstant*d.logScale*z^2)) := by
  have hTail := ((continuation_on_mean_prefix h (u := 1) ⟨zero_le_one,le_rfl⟩ hPrefix).2
    1 ⟨zero_le_one,le_rfl⟩).2.2 z hz
  rw [hEvent] at hTail
  have hENN := ENNReal.ofReal_le_ofReal hTail.le
  rwa [Measure.real,ENNReal.ofReal_toReal (measure_ne_top μ E)] at hENN

end FixedMass
