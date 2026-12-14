import FixedMass.ScreeningClockIndex

/-! Restricting the clock to the current screening prefix preserves
complete prior intervals and shortens the current one. -/

open Function Set

namespace FixedMass

theorem screeningClock_truncate {t : ℕ → ℝ} (ht : Monotone t) {n j : ℕ} (hj : j ≤ n)
    {S T : ℝ} (hn : t n ≤ S)
    (hT : T ∈ Icc (t j) (if j=n then S else t (j+1))) :
    T ≤ S ∧
      (∀ i ≤ j, (if i=j then T else t (i+1)) ≤ (if i=n then S else t (i+1))) ∧
      screeningClockPrefixIndex t j T = j := by
  have hTS : T ≤ S := hT.2.trans (by
    by_cases h : j=n
    · simp only [if_pos h,le_refl]
    · exact (if_neg h).le.trans ((ht (lt_of_le_of_ne hj h)).trans hn))
  refine ⟨hTS,?_,screeningClockPrefixIndex_eq_of_mem ht le_rfl hT.1 (Or.inl rfl)⟩
  intro i hi
  by_cases h : i=j
  · subst i
    exact (if_pos rfl).le.trans hT.2
  · have hn' : i≠n := ne_of_lt ((lt_of_le_of_ne hi h).trans_le hj)
    simp only [if_neg h,if_neg hn',le_refl]

end FixedMass
