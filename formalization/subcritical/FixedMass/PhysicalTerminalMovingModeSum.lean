import FixedMass.PhysicalTerminalLowModeExpansion

/-! Dominated limits for the finite moving Fourier windows used in
the tested terminal covariance calculation. -/

open Filter Function MeasureTheory PAM4D
open scoped BigOperators FixedMass Topology

namespace FixedMass
noncomputable section

theorem tendsto_finset_sum_of_modewise_summable_eventual
    {ι J E : Type*} [NormedAddCommGroup E] [CompleteSpace E] {l : Filter ι}
    (s : ι → Finset J) (X : ι → J → E) (Y : J → E) (B : J → ℝ)
    (hB : ∀ j, 0 ≤ B j) (hSum : Summable B)
    (hBound : ∀ᶠ i in l, ∀ j ∈ s i, ‖X i j‖ ≤ B j)
    (hCover : ∀ j, ∀ᶠ i in l, j ∈ s i)
    (hLimit : ∀ j, Tendsto (fun i ↦ X i j) l (𝓝 (Y j))) :
    Tendsto (fun i ↦ ∑ j ∈ s i, X i j) l (𝓝 (∑' j, Y j)) := by
  classical
  let Z (i : ι) (j : J) := if (∀ k ∈ s i, ‖X i k‖ ≤ B k) ∧ j ∈ s i then X i j else 0
  have hZ (j : J) : Tendsto (fun i ↦ Z i j) l (𝓝 (Y j)) := (hLimit j).congr' (by
    filter_upwards [hBound,hCover j] with i hB' hMem
    exact (if_pos ⟨hB',hMem⟩).symm)
  have hDom (i : ι) (j : J) : ‖Z i j‖ ≤ B j := by
    unfold Z
    split
    · rename_i h
      exact h.1 j h.2
    · simpa only [norm_zero] using hB j
  have h := tendsto_tsum_of_dominated_convergence hSum hZ (Eventually.of_forall hDom)
  refine h.congr' ?_
  filter_upwards [hBound] with i hi
  rw [tsum_eq_sum (s := s i)]
  · exact Finset.sum_congr rfl fun j hj ↦ if_pos ⟨hi,hj⟩
  · intro j hj
    exact if_neg fun h ↦ hj h.2

end
end FixedMass
