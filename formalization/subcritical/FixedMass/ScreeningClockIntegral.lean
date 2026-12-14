import FixedMass.ScreeningClockIntegrable

/-! Integration of a right-continuous choice of screened clock piece.
The continuous pieces and the discrete jumps use the same clock. -/

open Filter Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem intervalIntegrable_integral_screeningClockCurve {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (t : ℕ → ℝ) (ht : Monotone t) (n : ℕ) {T : ℝ} (hT : t n ≤ T) (f : ℕ → ℝ → E)
    (hF : ∀ j ≤ n, IntervalIntegrable (f j) volume (t j) (if j=n then T else t (j+1))) :
    let F (s : ℝ) := f (screeningClockPrefixIndex t n s) s
    IntervalIntegrable F volume (t 0) T ∧
      (∫ s in (t 0)..T,F s) = (∫ s in (t n)..T,f n s)+∑ j ∈ Finset.range n,
        ∫ s in (t j)..(t (j+1)),f j s := by
  intro F
  let b (j : ℕ) := if j=n then T else t (j+1)
  have hb (j : ℕ) (hj : j ≤ n) : t j ≤ b j := by
    by_cases h : j=n
    · subst j
      simpa only [b,if_pos rfl] using hT
    · simpa only [b,if_neg h] using ht (Nat.le_succ j)
  have hEq (j : ℕ) (hj : j ≤ n) : F =ᵐ[(volume : Measure ℝ).restrict (Ioc (t j) (b j))] f j := by
    rw [← restrict_Ioo_eq_restrict_Ioc]
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioo] with s hs
    have he : screeningClockPrefixIndex t n s = j := by
      refine screeningClockPrefixIndex_eq_of_mem ht hj hs.1.le ?_
      by_cases h : j=n
      · exact Or.inl h
      · exact Or.inr (by simpa only [b,if_neg h] using hs.2)
    simp only [F,he]
  have hI (j : ℕ) (hj : j ≤ n) : IntervalIntegrable F volume (t j) (b j) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (hb j hj)).2 ((hF j hj).1.congr (hEq j hj).symm)
  have hE (j : ℕ) (hj : j ≤ n) :
      (∫ s in (t j)..(b j),F s) = ∫ s in (t j)..(b j),f j s := by
    rw [intervalIntegral.integral_of_le (hb j hj),intervalIntegral.integral_of_le (hb j hj)]
    exact integral_congr_ae (hEq j hj)
  have hStep {j : ℕ} (hj : j < n) : b j = t (j+1) := if_neg hj.ne
  have hLast : b n = T := if_pos rfl
  have hI' (j : ℕ) (hj : j < n) : IntervalIntegrable F volume (t j) (t (j+1)) :=
    hStep hj ▸ hI j hj.le
  have hJ (j : ℕ) (hj : j ≤ n) : IntervalIntegrable F volume (t 0) (t j) := by
    induction j with
    | zero => exact IntervalIntegrable.refl
    | succ j ih =>
      have h := Nat.lt_of_succ_le hj
      exact (ih h.le).trans (hI' j h)
  have hIT : IntervalIntegrable F volume (t n) T := hLast ▸ hI n le_rfl
  have hET : (∫ s in (t n)..T,F s) = ∫ s in (t n)..T,f n s := by
    simpa only [hLast] using hE n le_rfl
  refine ⟨(hJ n le_rfl).trans hIT,?_⟩
  rw [← intervalIntegral.integral_add_adjacent_intervals (hJ n le_rfl) hIT,←
    intervalIntegral.sum_integral_adjacent_intervals hI',hET,add_comm]
  exact congrArg ((∫ s in (t n)..T,f n s)+·)
    (Finset.sum_congr rfl fun j hj ↦ by
      have hj' := Finset.mem_range.mp hj
      simpa only [hStep hj'] using hE j hj'.le)

end FixedMass
