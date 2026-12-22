import PaperAlignment.WaveDirections
import PaperAlignment.WaveDensity

/-! Transfer ten scalar mean errors to the clipped determinant. -/
noncomputable section
namespace Critical.Waves
open PAM4D FixedMass MeasureTheory Readout Filter Topology
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 1300000

open Modes Finset

def directions : Finset (Grid 4) :=
  univ.image axis ∪ (univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≠ p.2)).image
    (fun p => axis p.1 + axis p.2)

theorem mem_one (i : Fin 4) : axis i ∈ directions :=
  mem_union.mpr (.inl (mem_image_of_mem _ (mem_univ i)))

theorem mem_pair (i l : Fin 4) (h : i ≠ l) : axis i + axis l ∈ directions :=
  mem_union.mpr (.inr (mem_image.mpr ⟨(i,l),mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩))

def diagonalError (j k : ℕ) (G : Four) (p : Grid 4) (x : Fourier) :=
  |(diag j k 0 x-diag j k p x)-coord G p|

variable {G : Four} {j k : ℕ}

theorem pointwise_density (hG : matrixCube G (1/32)) (hs : ∀ i l, G i l = G l i)
    (j k : ℕ) (x : Fourier) :
    |density j k x - Real.sqrt G.det| ≤
      2592 * ∑ p ∈ directions, diagonalError j k G p x := by
  apply capRoot_compare (B := tensor j k x) hG
  intro i l
  let f := fun p => diag j k 0 x-diag j k p x
  have hh (p) (hp : p ∈ directions) :
      |f p - coord G p| ≤ ∑ q ∈ directions, diagonalError j k G q x :=
    single_le_sum (f := fun q => diagonalError j k G q x) (fun _ _ => abs_nonneg _) hp
  have h := reconstruct_error (fun i => hh _ (mem_one i))
    (fun i l h => hh _ (mem_pair i l h)) i l
  rw [reconstruct_exact hs] at h
  exact h

theorem density_error (μ : Law) (hG : matrixCube G (1/32)) (hs : ∀ i l, G i l = G l i)
    {e : ℝ} (hi : ∀ p ∈ directions, Integrable (diagonalError j k G p) (μ : Measure Fourier))
    (he : ∀ p ∈ directions, (∫ x, diagonalError j k G p x ∂(μ : Measure Fourier)) ≤ e) :
    (∫ x, |density j k x-Real.sqrt G.det| ∂(μ : Measure Fourier)) ≤
      2592 * (directions.card * e) := by
  have h : Integrable (fun x => ∑ p ∈ directions, diagonalError j k G p x)
      (μ : Measure Fourier) := integrable_finset_sum _ hi
  refine (integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _) (h.const_mul 2592)
    (.of_forall (pointwise_density hG hs j k))).trans ?_
  rw [integral_const_mul,integral_finset_sum _ hi]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (sum_le_sum he).trans_eq (by rw [sum_const,nsmul_eq_mul])

end Critical.Waves
