import FixedMass.PhysicalTerminalShootingClock
import FixedMass.ScreeningClockTruncation

/-! A continuation parameter and its entire preceding history correspond
to a truncation of the strict geometric clock. -/

open Function MeasureTheory Set

namespace FixedMass

theorem physicalTerminalShootingClock_truncate {a S u : ℝ} (ha : 1 < a) {n i : ℕ} (hi : i ≤ n)
    (hn : (n:ℝ)*Real.log a ≤ S) (hn' : S ≤ ((n+1:ℕ):ℝ)*Real.log a)
    (hu : u ∈ Icc (0:ℝ) 1) :
    let s := physicalTerminalShootingClock a S
    let t (j : ℕ) := (j:ℝ)*Real.log a
    let T := s i+(s (i+1)-s i)*u
    let β (j : ℕ) := if j=i then T else t (j+1)
    T ∈ Icc (t i) (if i=n then S else t (i+1)) ∧ T ≤ S ∧
      (∀ j ≤ i, t j = s j) ∧
      (∀ j ≤ i, β j = if j=i then T else s (j+1)) ∧
      (∀ j ≤ i, β j ≤ if j=n then S else t (j+1)) := by
  intro s t T β
  have hs := physicalTerminalShootingClock_monotone (S := S) ha.le
  have ht : StrictMono t := fun _ _ hab ↦ mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hab) (Real.log_pos ha)
  have hLo (j : ℕ) (hj : j ≤ n) : t j = s j :=
    (physicalTerminalShootingClock_eq_at_prefix ha.le hn hj).symm
  have hEnd : s (i+1) = if i=n then S else t (i+1) := by
    by_cases h : i=n
    · subst i
      simpa only [if_pos rfl] using physicalTerminalShootingClock_eq_at_final hn'
    · exact (hLo (i+1) (by omega)).symm.trans (if_neg h).symm
  have hSpeed := sub_nonneg.mpr (hs (Nat.le_succ i))
  have hT : T ∈ Icc (t i) (if i=n then S else t (i+1)) := by
    rw [hLo i hi,← hEnd]
    exact ⟨le_add_of_nonneg_right (mul_nonneg hSpeed hu.1),
      (add_le_add_left (mul_le_of_le_one_right hSpeed hu.2) _).trans_eq (by ring)⟩
  obtain ⟨hTS,hBound,_⟩ := screeningClock_truncate ht.monotone hi hn hT
  refine ⟨hT,hTS,fun j hj ↦ hLo j (hj.trans hi),?_,hBound⟩
  intro j hj
  by_cases h : j=i
  · simp only [β,if_pos h]
  · rw [if_neg h]
    exact (if_neg h).trans (hLo (j+1) (by omega))

end FixedMass
