import FixedMass.CumulantRealClockPrefix
import FixedMass.PhysicalMarkedPathMoments

/-! Projected one-slot marked mean along the full finite clock,
including the terminal partial interval. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical Interval

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem markedProjectedMean_clockPrefix_le {n : ℕ} {R t T : ℝ} (hR : 0 < R) (ht : 0 < t)
    (a : ℕ → ℝ) (ha : Monotone a) (hnT : a n ≤ T) (D : ℝ → ℝ) (J : ℕ → ℝ)
    (before after : ℕ → (Fin 1 → UnitTorus) → ℂ) (F : (Fin 1 → UnitTorus) → ℂ) :
    let N (E : (Fin 1 → UnitTorus) → ℂ) := scaledCumulantNorm 0 R (removeCumulantDiagonal t E)
    IntervalIntegrable D volume (a 0) T →
    (∀ j < n, Integrable (before j) ∧ Integrable (after (j+1))) →
    (∀ j < n, N (before j) ≤ N (after j)+(∫ s in (a j)..(a (j+1)),D s)) →
    (∀ j < n, N (fun z => after (j+1) z-before j z) ≤ J j) →
    N F ≤ N (after n)+(∫ s in (a n)..T,D s) →
    N F ≤ N (after 0)+(∫ s in (a 0)..T,D s)+∑ j ∈ Finset.range n,J j := by
  intro N hD hI hFlow hJump hFinal
  let Q := removeCumulantDiagonal (n := 1) (L := 1) t
  have hQ {F : (Fin 1 → UnitTorus) → ℂ} (hF : Integrable F) : Integrable (Q F) :=
    hF.sub ((compactDiagonalProfile4_integrable_mass (n := 1) 1 ht).1.ofReal.const_mul (∫ x,F x))
  have hQsub {F G : (Fin 1 → UnitTorus) → ℂ} (hF : Integrable F) (hG : Integrable G) :
      (fun z => Q G z-Q F z) = Q (fun z => G z-F z) := by
    funext z
    simp only [Q,removeCumulantDiagonal,compactDiagonalProjection4,integral_sub hG hF]
    ring
  have hJump' (j : ℕ) (hj : j < n) :
      scaledCumulantNorm 0 R (fun z => Q (after (j+1)) z-Q (before j) z) ≤ J j := by
    rw [hQsub (hI j hj).1 (hI j hj).2]
    exact hJump j hj
  exact scaledCumulantClockPrefix_le hR 0 a ha hnT D J (Q ∘ before) (Q ∘ after) (Q F) hD
    (fun j hj => ⟨hQ (hI j hj).1,hQ (hI j hj).2⟩) hFlow hJump' hFinal

theorem markedProjectedMean_clock_constantEnvelope_le {n : ℕ} {R t T A : ℝ} (hR : 0 < R) (ht : 0 < t)
    (a : ℕ → ℝ) (ha : Monotone a) (hnT : a n ≤ T) (hA : 0 ≤ A) (J : ℕ → ℝ)
    (before after : ℕ → (Fin 1 → UnitTorus) → ℂ) (F : (Fin 1 → UnitTorus) → ℂ) :
    let N (E : (Fin 1 → UnitTorus) → ℂ) := scaledCumulantNorm 0 R (removeCumulantDiagonal t E)
    let D (s : ℝ) := A*Real.exp (-2*(T-s))
    (∀ j < n, Integrable (before j) ∧ Integrable (after (j+1))) →
    (∀ j < n, N (before j) ≤ N (after j)+(∫ s in (a j)..(a (j+1)),D s)) →
    (∀ j < n, N (fun z => after (j+1) z-before j z) ≤ J j) →
    N F ≤ N (after n)+(∫ s in (a n)..T,D s) →
    N F ≤ N (after 0)+A/2+∑ j ∈ Finset.range n,J j := by
  intro N D hI hFlow hJump hFinal
  have hD : Continuous D := by dsimp only [D]; fun_prop
  have hWeight : (∫ s in (a 0)..T,Real.exp (-2*(T-s))) ≤ 1/2 := by
    let q (s : ℝ) := Real.exp (-2*(T-s))/2
    have hq (s : ℝ) : HasDerivAt q (Real.exp (-2*(T-s))) s := by
      have h := ((hasDerivAt_const s T).sub (hasDerivAt_id s)).const_mul (-2:ℝ)
      convert h.exp.div_const 2 using 1 <;> simp only [id_eq] <;> ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s _ => hq s) ((by fun_prop : Continuous (fun s : ℝ => Real.exp (-2*(T-s)))).intervalIntegrable _ _)]
    dsimp only [q]
    rw [sub_self,mul_zero,Real.exp_zero]
    exact sub_le_self _ (by positivity)
  have hFlowMass : (∫ s in (a 0)..T,D s) ≤ A/2 := by
    dsimp only [D]
    rw [intervalIntegral.integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hWeight hA).trans_eq (by ring)
  exact (markedProjectedMean_clockPrefix_le hR ht a ha hnT D J before after F
    (hD.intervalIntegrable _ _) hI hFlow hJump hFinal).trans
      (add_le_add_right (add_le_add_left hFlowMass _) _)

end FixedMass
