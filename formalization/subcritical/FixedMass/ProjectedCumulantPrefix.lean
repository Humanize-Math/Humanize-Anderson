import FixedMass.CumulantNormAlgebra

/-! Projected-norm accumulation at a common observation radius. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance projectedCumulantPrefixUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem integrable_removeDiagonal {n : ℕ} {t : ℝ} (ht : 0 < t)
    {F : (Fin n → UnitTorus) → ℂ} (hF : Integrable F) : Integrable (removeCumulantDiagonal t F) :=
  hF.sub ((compactDiagonalProfile4_integrable_mass (n := n) 1 ht).1.ofReal.const_mul (∫ x, F x))

theorem scaledCumulantNorm_projected_le_add_jump {n : ℕ} {R t : ℝ} (hR : 0 < R) (ht : 0 < t)
    (p : ℤ) {F G : (Fin n → UnitTorus) → ℂ} (hF : Integrable F) (hG : Integrable G) :
    scaledCumulantNorm p R (removeCumulantDiagonal t G) ≤
      scaledCumulantNorm p R (removeCumulantDiagonal t F) +
        scaledCumulantNorm p R (removeCumulantDiagonal t (fun z ↦ G z-F z)) := by
  have hD : Integrable (fun z ↦ G z-F z) := hG.sub hF
  have hEq : removeCumulantDiagonal t G = fun z ↦ removeCumulantDiagonal t F z +
      removeCumulantDiagonal t (fun u ↦ G u-F u) z := by
    funext z
    simp only [removeCumulantDiagonal,compactDiagonalProjection4,integral_sub hG hF]
    ring
  rw [hEq]
  exact scaledCumulantNorm_add_le hR p (integrable_removeDiagonal ht hF) (integrable_removeDiagonal ht hD)

theorem ordinaryProjectedCumulant_prefix_le {k n : ℕ} {R h : ℝ} (hR : 0 < R) (hh : 0 < h)
    (a : ℕ → ℝ) (ha : Monotone a) (D : ℝ → ℝ) (J : ℕ → ℝ)
    (before after : ℕ → (Fin (2*k-1) → UnitTorus) → ℂ) :
    let N (E : (Fin (2*k-1) → UnitTorus) → ℂ) := ordinaryCumulantNorm k R (removeCumulantDiagonal h E)
    IntervalIntegrable D volume (a 0) (a n) →
    (∀ j < n, Integrable (before j) ∧ Integrable (after (j+1))) →
    (∀ j < n, N (before j) ≤ N (after j)+(∫ s in a j..a (j+1), D s)) →
    (∀ j < n, N (fun z ↦ after (j+1) z-before j z) ≤ J j) →
    N (after n) ≤ N (after 0)+(∫ s in (a 0)..(a n), D s)+∑ j ∈ Finset.range n,J j := by
  intro N hD hI hFlow hJump
  have hWithin {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
      IntervalIntegrable D volume (a i) (a j) :=
    hD.mono (by
      rw [uIcc_of_le (ha hij),uIcc_of_le (ha (Nat.zero_le n))]
      exact Icc_subset_Icc (ha (Nat.zero_le i)) (ha hj)) le_rfl
  have hTel (j : ℕ) (hj : j ≤ n) :
      N (after j) ≤ N (after 0)+(∫ s in (a 0)..(a j),D s)+∑ i ∈ Finset.range j,J i := by
    induction j with
    | zero => simp
    | succ j ih =>
      have h := Nat.lt_of_succ_le hj
      have hGlue := intervalIntegral.integral_add_adjacent_intervals
        (hWithin (Nat.zero_le j) h.le) (hWithin (Nat.le_succ j) hj)
      calc
        _ ≤ N (before j)+N (fun z ↦ after (j+1) z-before j z) :=
          scaledCumulantNorm_projected_le_add_jump hR hh _ (hI j h).1 (hI j h).2
        _ ≤ (N (after j)+(∫ s in a j..a (j+1),D s))+J j := add_le_add (hFlow j h) (hJump j h)
        _ ≤ _ := by
          rw [Finset.sum_range_succ,← hGlue]
          have hEq : N (after 0) + ((∫ s in (a 0)..(a j),D s)+(∫ s in a j..a (j+1),D s)) +
              ((∑ i ∈ Finset.range j,J i)+J j) =
            ((N (after 0)+(∫ s in (a 0)..(a j),D s)+(∑ i ∈ Finset.range j,J i))+
              (∫ s in a j..a (j+1),D s))+J j := by ring
          rw [hEq]
          exact add_le_add_right (add_le_add_right (ih h.le) _) _
  exact hTel n le_rfl

end FixedMass
