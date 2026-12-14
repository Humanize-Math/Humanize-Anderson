import FixedMass.ScreeningIndependentRareCells
import FixedMass.PoissonCandidateOccupancy

/-! The rare candidate count in v9, §10.3, is controlled by one occupancy
cap times the number of cells containing a rare centre. -/

open Function MeasureTheory PAM4D Set
open scoped BigOperators Classical FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

def physicalRareCandidateCount (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (E : Set UnitTorus) (p : Ω × UnitTorusCandidate) : ℝ :=
  ∑ j : Fin p.2.1, if (p.2.2 j).1 ∈ E ∧ screeningEnergy m hm q U p.1 (p.2.2 j).1 < 5 * q.delta
    then 1 else 0

theorem physicalRareCandidateCount_le_cellOccupancy (m : ℝ) (hm : 0 < m) (q : ScreeningRadius)
    (U : ScreeningPotentialSection Ω) (E : Set UnitTorus) (p : Ω × UnitTorusCandidate)
    (z : I → UnitTorus) (R : ℝ) {N : ℝ}
    (hCover : ∀ x ∈ E, ∃ i, x ∈ Metric.closedBall (z i) R)
    (hOcc : ∀ i, candidateOccupancy (Metric.closedBall (z i) R ×ˢ (univ : Set ℝ)) p.2 ≤ N) :
    physicalRareCandidateCount m hm q U E p ≤ N * ∑ i,
      (screeningCellException m hm q U (z i) R).indicator (fun _ ↦ (1 : ℝ)) p := by
  let F (i : I) := (screeningCellException m hm q U (z i) R).indicator (fun _ ↦ (1 : ℝ)) p
  let A (i : I) (j : Fin p.2.1) : ℝ := if (p.2.2 j).1 ∈ Metric.closedBall (z i) R then 1 else 0
  have hF (i : I) : 0 ≤ F i := indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have hA (i : I) (j : Fin p.2.1) : 0 ≤ A i j := by dsimp [A]; split_ifs <;> norm_num
  have hOcc' (i : I) : (∑ j, A i j) ≤ N := by
    have h := hOcc i
    simpa only [candidateOccupancy, indicator_apply, mem_prod, mem_univ, and_true, A] using h
  have hAt (j : Fin p.2.1) :
      (if (p.2.2 j).1 ∈ E ∧ screeningEnergy m hm q U p.1 (p.2.2 j).1 < 5 * q.delta then (1 : ℝ) else 0) ≤
        ∑ i, F i * A i j := by
    split_ifs with hj
    · obtain ⟨i,hi⟩ := hCover _ hj.1
      have hHit : p ∈ screeningCellException m hm q U (z i) R := by
        apply Or.inl ∘ Or.inl
        refine ⟨j,?_⟩
        exact ⟨Metric.closedBall_subset_closedBall
          (le_add_of_nonneg_right q.centreReach_nonneg) hi, hj.2⟩
      have h := Finset.single_le_sum (f := fun i ↦ F i * A i j)
        (fun i _ ↦ mul_nonneg (hF i) (hA i j)) (Finset.mem_univ i)
      simpa only [F, indicator_of_mem hHit, A, if_pos hi, mul_one] using h
    · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hF i) (hA i j)
  calc
    _ ≤ ∑ j : Fin p.2.1, ∑ i, F i * A i j := Finset.sum_le_sum fun j _ ↦ hAt j
    _ = ∑ i, F i * ∑ j, A i j := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ ≤ ∑ i, F i * N := Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hOcc' i) (hF i)
    _ = _ := by rw [← Finset.sum_mul, mul_comm]

end FixedMass
