import PaperAlignment.WaveClockShift
import PaperAlignment.VaryPositiveForm

/-! Strict positive definiteness on the matrix cube used for the joint readout. -/
noncomputable section
namespace Critical.Twin
open PAM4D FixedMass Modes Waves
open scoped FixedMass

theorem definite {G : Four} (hs : ∀ i j, G i j = G j i) (hG : matrixCube G (1/32)) :
    VaryPositive.Positive G := by
  refine ⟨hs, ?_⟩
  intro x hx
  have hs' : 0 < squareSum x := by
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    have hh : 0 < (x i)^2 := sq_pos_of_ne_zero hi
    exact hh.trans_le (Finset.single_le_sum (f := fun j => (x j)^2)
      (fun j _ => sq_nonneg _) (Finset.mem_univ _))
  have hg : matrixCube G (1/8) := fun i j => (hG i j).trans (by norm_num)
  exact (half_pos hs').trans_le (hg.elliptic x).1

end Critical.Twin
end
