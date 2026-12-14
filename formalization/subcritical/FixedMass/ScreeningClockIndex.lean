import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Data.Finset.Lattice.Fold

/-! The latest reached screening step of a finite clock. -/

open Function MeasureTheory Set

noncomputable section
namespace FixedMass

def screeningClockPrefixIndex (t : ℕ → ℝ) (n : ℕ) (s : ℝ) : ℕ :=
  ((Finset.range (n+1)).filter fun j ↦ t j ≤ s).sup id

theorem screeningClockPrefixIndex_le (t : ℕ → ℝ) (n : ℕ) (s : ℝ) :
    screeningClockPrefixIndex t n s ≤ n := by
  apply Finset.sup_le
  intro j hj
  exact Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)

theorem le_screeningClockPrefixIndex {t : ℕ → ℝ} {n j : ℕ} {s : ℝ} (hj : j ≤ n) (hs : t j ≤ s) :
    j ≤ screeningClockPrefixIndex t n s :=
  Finset.le_sup (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hj),hs⟩)

theorem screeningClockPrefixIndex_eq_of_mem {t : ℕ → ℝ} (ht : Monotone t) {n j : ℕ} {s : ℝ}
    (hj : j ≤ n) (hs : t j ≤ s) (hNext : j = n ∨ s < t (j+1)) :
    screeningClockPrefixIndex t n s = j := by
  refine le_antisymm ?_ (le_screeningClockPrefixIndex hj hs)
  rcases hNext with he | hNext
  · exact he.symm ▸ screeningClockPrefixIndex_le t n s
  · refine Finset.sup_le fun i hi ↦ le_of_not_gt fun h ↦ ?_
    exact (not_le_of_gt (hNext.trans_le (ht h))) (Finset.mem_filter.mp hi).2

theorem monotone_screeningClockPrefixIndex (t : ℕ → ℝ) (n : ℕ) :
    Monotone (screeningClockPrefixIndex t n) := by
  intro a b hab
  refine Finset.sup_mono ?_
  intro j hj
  obtain ⟨hj,haj⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj,haj.trans hab⟩

theorem measurable_screeningClockPrefixIndex (t : ℕ → ℝ) (n : ℕ) :
    Measurable (screeningClockPrefixIndex t n) := (monotone_screeningClockPrefixIndex t n).measurable

theorem screeningClockPrefixIndex_time_le {t : ℕ → ℝ} {n : ℕ} {s : ℝ} (hs : t 0 ≤ s) :
    t (screeningClockPrefixIndex t n s) ≤ s := by
  let V := (Finset.range (n+1)).filter fun i ↦ t i ≤ s
  have hV : V.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_pos _),hs⟩⟩
  obtain ⟨i,hi,he⟩ := Finset.exists_mem_eq_sup V hV id
  change t (V.sup id) ≤ s
  rw [he]
  exact (Finset.mem_filter.mp hi).2

theorem screeningClockPrefixIndex_lt_next {t : ℕ → ℝ} {n : ℕ} {s : ℝ}
    (hj : screeningClockPrefixIndex t n s < n) :
    s < t (screeningClockPrefixIndex t n s+1) := by
  by_contra! h
  exact (Nat.not_succ_le_self _) (le_screeningClockPrefixIndex hj h)

theorem screeningClockPrefixIndex_mem_interval {t : ℕ → ℝ} {n : ℕ} {T s : ℝ}
    (hs : s ∈ Icc (t 0) T) :
    let j := screeningClockPrefixIndex t n s
    s ∈ Icc (t j) (if j=n then T else t (j+1)) := by
  intro j
  refine ⟨screeningClockPrefixIndex_time_le hs.1,?_⟩
  by_cases hj : j=n
  · rw [if_pos hj]
    exact hs.2
  · rw [if_neg hj]
    exact (screeningClockPrefixIndex_lt_next
      (Nat.lt_of_le_of_ne (screeningClockPrefixIndex_le t n s) hj)).le

theorem screeningClockPrefixIndex_of_truncation {t : ℕ → ℝ} {s : ℝ} {n j : ℕ}
    (hj : j ≤ n) (h : screeningClockPrefixIndex t n s ≤ j) :
    screeningClockPrefixIndex t j s = screeningClockPrefixIndex t n s := by
  refine le_antisymm (Finset.sup_mono ?_) (Finset.sup_le ?_)
  · intro l hl
    obtain ⟨hl,hs⟩ := Finset.mem_filter.mp hl
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((Finset.mem_range.mp hl).trans_le (Nat.succ_le_succ hj)),hs⟩
  · intro l hl
    have h₀ : l ≤ screeningClockPrefixIndex t n s := Finset.le_sup (f := id) hl
    exact le_screeningClockPrefixIndex (h₀.trans h) (Finset.mem_filter.mp hl).2

end FixedMass
