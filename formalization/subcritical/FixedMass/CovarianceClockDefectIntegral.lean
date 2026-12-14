import FixedMass.ScreeningClockIntegral
import FixedMass.FlowStability

/-! Integrated covariance defect with the actual locations of the
capable jumps retained on the clock. -/

open Function MeasureTheory Set
open scoped Interval

noncomputable section
namespace FixedMass

set_option maxHeartbeats 1300000 in
theorem covarianceClock_integrated_defect_le (n : ℕ) {t : ℕ → ℝ} (ht : Monotone t)
    {T κ : ℝ} (hT : t n ≤ T) (b E : ℕ → ℝ → ℂ) :
    let s (j : ℕ) := if j=n then T else t (j+1)
    let v (u : ℝ) := b (screeningClockPrefixIndex t n u) u
    let e (u : ℝ) := E (screeningClockPrefixIndex t n u) u
    (∀ j ≤ n, ContinuousOn (b j) (Icc (t j) (s j))) →
    (∀ j ≤ n, ∀ u ∈ Ioo (t j) (s j), HasDerivAt (b j) ((κ : ℂ)*(b j u)^2+E j u) u) →
    (∀ j ≤ n, IntervalIntegrable (fun u ↦ ((κ : ℂ)*(b j u)^2)) volume (t j) (s j)) →
    (∀ j ≤ n, IntervalIntegrable (E j) volume (t j) (s j)) →
    IntervalIntegrable (fun u ↦ (κ : ℂ)*(v u)^2) volume (t 0) T ∧ IntervalIntegrable e volume (t 0) T ∧
      ‖b n T-b 0 (t 0)-(∫ u in (t 0)..T,(κ : ℂ)*(v u)^2)‖ ≤
        (∫ u in (t 0)..T,‖e u‖)+∑ j ∈ Finset.range n,‖b (j+1) (t (j+1))-b j (t (j+1))‖ := by
  intro s v e hC hD hI hE
  let F (j : ℕ) (u : ℝ) := (κ : ℂ)*(b j u)^2
  obtain ⟨hFI,hFint⟩ := intervalIntegrable_integral_screeningClockCurve t ht n hT F hI
  obtain ⟨hEI,hEint⟩ := intervalIntegrable_integral_screeningClockCurve t ht n hT E hE
  have hs (j : ℕ) (hj : j ≤ n) : t j ≤ s j := by
    by_cases h : j=n
    · subst j
      simpa only [s,if_pos rfl] using hT
    · simpa only [s,if_neg h] using ht (Nat.le_succ j)
  have hPiece (j : ℕ) (hj : j ≤ n) : b j (s j)-b j (t j) =
      (∫ u in (t j)..(s j),F j u)+(∫ u in (t j)..(s j),E j u) := by
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (hs j hj) (hC j hj)
      (hD j hj) ((hI j hj).add (hE j hj))
    rw [intervalIntegral.integral_add (hI j hj) (hE j hj)] at h
    exact h.symm
  have hLast : s n = T := if_pos rfl
  let J (j : ℕ) := b (j+1) (t (j+1))-b j (t (j+1))
  have hTel (k : ℕ) : (∑ j ∈ Finset.range k,(b (j+1) (t (j+1))-b j (t j))) = b k (t k)-b 0 (t 0) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Finset.sum_range_succ,ih]; ring
  have hSum :
      (∑ j ∈ Finset.range n,(b (j+1) (t (j+1))-b j (t j))) = (∑ j ∈ Finset.range n,
        (((∫ u in (t j)..(t (j+1)),F j u)+(∫ u in (t j)..(t (j+1)),E j u))+J j)) := by
    apply Finset.sum_congr rfl
    intro j hj
    have h := hPiece j (Finset.mem_range.mp hj).le
    rw [show s j = t (j+1) from if_neg (Finset.mem_range.mp hj).ne] at h
    dsimp only [J]
    rw [← h]
    ring
  rw [hTel,Finset.sum_add_distrib,Finset.sum_add_distrib] at hSum
  have hLast' : b n T-b n (t n) = (∫ u in (t n)..T,F n u)+(∫ u in (t n)..T,E n u) := by
    simpa only [hLast] using hPiece n le_rfl
  have hWhole : b n T-b 0 (t 0)-(∫ u in (t 0)..T,(κ : ℂ)*(v u)^2) =
      (∫ u in (t 0)..T,e u)+∑ j ∈ Finset.range n,J j := by
    change b n T-b 0 (t 0)-
      (∫ u in (t 0)..T,F (screeningClockPrefixIndex t n u) u) =
      (∫ u in (t 0)..T,E (screeningClockPrefixIndex t n u) u)+_
    rw [hFint,hEint]
    linear_combination hSum + hLast'
  refine ⟨hFI,hEI,?_⟩
  rw [hWhole]
  exact (norm_add_le _ _).trans (add_le_add (intervalIntegral.norm_integral_le_integral_norm
    ((ht (Nat.zero_le n)).trans hT)) (norm_sum_le _ _))

end FixedMass
