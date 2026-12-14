import FixedMass.CumulantNormAlgebra
import FixedMass.ProjectedCumulantPrefix

/-! Weighted common-observation bounds for a finite sequence of
frozen intervals, jumps, and a final partial interval. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Interval

noncomputable section
namespace FixedMass

local instance cumulantRealClockPrefixUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem scaledCumulantNorm_le_add_jump {n : ℕ} {R : ℝ} (hR : 0 < R)
    (p : ℤ) {F G : (Fin n → UnitTorus) → ℂ} (hF : Integrable F) (hG : Integrable G) :
    scaledCumulantNorm p R G ≤ scaledCumulantNorm p R F+
      scaledCumulantNorm p R (fun z ↦ G z-F z) := by
  have h := scaledCumulantNorm_add_le hR p hF (hG.sub hF)
  have he : (fun z ↦ F z+(G z-F z)) = G := funext fun _ ↦ by ring
  change scaledCumulantNorm p R (fun z ↦ F z+(G z-F z)) ≤
    scaledCumulantNorm p R F+scaledCumulantNorm p R (fun z ↦ G z-F z) at h
  rwa [he] at h

set_option maxHeartbeats 850000 in
theorem scaledCumulantClockPrefix_le {k n : ℕ} {R T : ℝ} (hR : 0 < R)
    (p : ℤ) (a : ℕ → ℝ) (ha : Monotone a) (hnT : a n ≤ T) (D : ℝ → ℝ) (J : ℕ → ℝ)
    (before after : ℕ → (Fin k → UnitTorus) → ℂ) (F : (Fin k → UnitTorus) → ℂ) :
    let N := scaledCumulantNorm p R
    IntervalIntegrable D volume (a 0) T →
    (∀ j < n, Integrable (before j) ∧ Integrable (after (j+1))) →
    (∀ j < n, N (before j) ≤ N (after j)+(∫ s in (a j)..(a (j+1)),D s)) →
    (∀ j < n, N (fun z ↦ after (j+1) z-before j z) ≤ J j) →
    N F ≤ N (after n)+(∫ s in (a n)..T,D s) →
    N F ≤ N (after 0)+(∫ s in (a 0)..T,D s)+∑ j ∈ Finset.range n,J j := by
  intro N hD hI hFlow hJump hFinal
  have h₀T : a 0 ≤ T := (ha (Nat.zero_le n)).trans hnT
  have hWithin {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : IntervalIntegrable D volume (a i) (a j) :=
    hD.mono (by
      rw [uIcc_of_le (ha hij),uIcc_of_le h₀T]
      exact Icc_subset_Icc (ha (Nat.zero_le i)) ((ha hj).trans hnT)) le_rfl
  have hAll (j : ℕ) (hj : j ≤ n) :
      N (after j) ≤ N (after 0)+(∫ s in (a 0)..(a j),D s)+∑ i ∈ Finset.range j,J i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := Nat.lt_of_succ_le hj
      have hGlue := intervalIntegral.integral_add_adjacent_intervals
        (hWithin (Nat.zero_le j) h.le) (hWithin (Nat.le_succ j) hj)
      calc
        _ ≤ N (before j)+N (fun z ↦ after (j+1) z-before j z) :=
          scaledCumulantNorm_le_add_jump hR p (hI j h).1 (hI j h).2
        _ ≤ (N (after j)+(∫ s in (a j)..(a (j+1)),D s))+J j := add_le_add (hFlow j h) (hJump j h)
        _ ≤ _ := by
          rw [Finset.sum_range_succ,← hGlue]
          refine (add_le_add_right (add_le_add_right (ih h.le) _) _).trans_eq ?_
          ring
  have hI' : IntervalIntegrable D volume (a n) T :=
    hD.mono (by rw [uIcc_of_le hnT,uIcc_of_le h₀T]; exact Icc_subset_Icc_left (ha (Nat.zero_le n))) le_rfl
  have hGlue := intervalIntegral.integral_add_adjacent_intervals (hWithin (Nat.zero_le n) le_rfl) hI'
  rw [← hGlue]
  exact hFinal.trans ((add_le_add_right (hAll n le_rfl) _).trans_eq (by ring))

end FixedMass
