import Critical.AnnulusFreeCells

/-! The signed annular average is a symmetric stochastic matrix.
Its nonzero coefficients have an exact denominator, and their support
stays outside the local noise balls. -/
noncomputable section
namespace Critical.Tangent.FreeSum
open MeasureTheory Metric FixedMass
open scoped ENNReal FixedMass
local instance annularRingFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 410000

variable {n L : ℕ} (hm : 4*L ≤ n)

def neighbors (hm : 4*L ≤ n) (i : Cell n) : Finset (Cell n) :=
  Finset.univ.image (fun d => i+offset hm d)

def size (L : ℕ) : ℝ := ((2:ℝ)*L)^2

def p (hm : 4*L ≤ n) (i j : Cell n) : ℝ :=
  if j ∈ neighbors hm i then (size L ^ 2)⁻¹ else 0

theorem size_pos (hl : 0 < L) : 0 < size L := by
  unfold size
  positivity

theorem card_steps : (Fintype.card (Step L):ℝ) = size L ^ 2 := by
  unfold Step size
  rw [Fintype.card_fun,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,Fintype.card_fin]
  push_cast
  ring

theorem add_injective (i : Cell n) : Function.Injective (fun d => i+offset hm d) :=
  fun _ _ h => offset_injective hm (add_left_cancel h)

theorem p_nonneg (i j : Cell n) : 0 ≤ p hm i j := by
  unfold p
  split <;> positivity

theorem p_square (i j : Cell n) : p hm i j ^ 2 = (size L ^ 2)⁻¹ * p hm i j := by
  unfold p
  split <;> ring

variable [NeZero n]

theorem reverse_neighbor (i j : Cell n) (h : j ∈ neighbors hm i) : i ∈ neighbors hm j := by
  obtain ⟨d,_,rfl⟩ := Finset.mem_image.mp h
  exact Finset.mem_image.mpr ⟨mirror d,Finset.mem_univ _,by rw [offset_mirror,add_neg_cancel_right]⟩

theorem p_comm (i j : Cell n) : p hm i j = p hm j i := by
  unfold p
  simp only [show j ∈ neighbors hm i ↔ i ∈ neighbors hm j from
    ⟨reverse_neighbor hm i j,reverse_neighbor hm j i⟩]

omit [NeZero n] in
theorem p_apply (i : Cell n) (f : Cell n → ℝ) :
    (∑ j, p hm i j * f j) = (size L ^ 2)⁻¹ * ∑ d, f (i+offset hm d) := by
  simp only [p,ite_mul,zero_mul,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter]
  rw [← Finset.mul_sum,neighbors,Finset.sum_image (add_injective hm i).injOn]

omit [NeZero n] in
theorem p_row (hl : 0 < L) (i : Cell n) : (∑ j, p hm i j) = 1 := by
  have ht := p_apply hm i (fun _ => 1)
  simp only [mul_one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_steps] at ht
  exact ht.trans (inv_mul_cancel₀ (sq_pos_of_pos (size_pos hl)).ne')

theorem p_col (hl : 0 < L) (j : Cell n) : (∑ i, p hm i j) = 1 := by
  exact (Finset.sum_congr rfl fun i _ => p_comm hm i j).trans (p_row hm hl j)

end Critical.Tangent.FreeSum
