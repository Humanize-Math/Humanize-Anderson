import PAM4D.HeatPathRegularity

/-! Quantitative estimate on all noncentral translates. The
integer lattice here has physical period L = ε⁻¹. -/
noncomputable section
namespace Critical.TwoLoop.Return
open Filter MeasureTheory Set
open scoped Topology
set_option maxHeartbeats 260000
variable {T U K D : ℝ} {f g : ℝ → ℝ}
open PAM4D
local notation "X" => Coordinates 4
variable {L t : ℝ} {x : X} {k : Grid 4}

def latticeSq (k : Grid 4) := squareSum (gridPoint 1 k)

theorem integer_min {n : ℤ} (h : n ≠ 0) : 1 ≤ |(n:ℝ)| := by
  exact_mod_cast (show (1:ℤ) ≤ |n| by have := abs_pos.mpr h;omega)

theorem lattice_min (hk : k ≠ 0) : 1 ≤ latticeSq k := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hk
  refine le_trans ?_ (Finset.single_le_sum (f := fun i => (gridPoint 1 k i)^2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  simp only [gridPoint,one_mul]
  have hh := integer_min (n := k i) hi
  nlinarith only [hh,sq_abs (k i:ℝ)]

theorem lattice_shift (hL : 0 < L) (hx : ‖x‖ ≤ L/2) (k : Grid 4) :
    L^2/4 * latticeSq k ≤ squareSum (x + gridPoint L k) := by
  unfold latticeSq squareSum
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.add_apply,gridPoint,one_mul]
  by_cases hz : k i = 0
  · simp [hz,sq_nonneg]
  have hh : |x i| ≤ L/2 := (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm x i).trans hx)
  have he := abs_add_le (x i + L*(k i:ℝ)) (-(x i))
  rw [show x i + L*(k i:ℝ) + -x i = L*(k i:ℝ) by ring,abs_neg,abs_mul,abs_of_pos hL] at he
  have ha := mul_le_mul_of_nonneg_left (integer_min hz) hL.le
  rw [show L^2/4*(k i:ℝ)^2 = (L/2*(k i:ℝ))^2 by ring]
  apply sq_le_sq.mpr
  rw [abs_mul,abs_of_pos (half_pos hL)]
  linarith only [hh,he,ha]

def envelope (k : Grid 4) := Real.exp (-latticeSq k / 32)

theorem envelope_sum : Summable envelope := by
  have h := (euclideanHeat4_summable_lattice (L := 1) (b := 8) zero_lt_one
    (by norm_num) 0).1.mul_left ((4*Real.pi*8)^2)
  refine h.congr fun k => ?_
  unfold envelope latticeSq euclideanHeat4
  rw [zero_add,mul_inv_cancel_left₀ (by positivity)]
  norm_num

end Critical.TwoLoop.Return
