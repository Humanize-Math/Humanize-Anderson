import Critical.StripObserve
import Critical.StripEntry

/-! The length of the initial strip need not be dyadic. A common
factor 4/3 in consecutive lengths suffices for both sums. -/
noncomputable section
namespace Critical.Trajectory.Body
open Filter Set Chart FixedMass
open scoped FixedMass Topology
set_option maxHeartbeats 260000
variable {x z : Body} {L M N D δ u y : ℝ}

def clock (x : Body) := 2*Real.pi^2/x.2.1^2 * Real.sqrt (G x).det

def deviation (M : ℝ) (x : Body) := couplingClock (clock x) - M

def clockCost (D δ : ℝ) := D / (1 - (4/3:ℝ)^(-δ))

theorem clockCost_pos (hD : 0 < D) (hδ : 0 < δ) : 0 < clockCost D δ :=
  div_pos hD (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (neg_lt_zero.mpr hδ)))

structure Balanced (u D δ N L : ℝ) (x : Body) : Prop where
  matrix : ‖kinetic x‖ ≤ 4*D/N
  tuned : |deviation L x-u| ≤ clockCost D δ*N^(-δ)

theorem entry_clock (i : Cutoff) (c : ℝ) : clock (entry i c) = i.y := by
  rw [clock,initial,Matrix.det_one,Real.sqrt_one,mul_one,i.reciprocal,inv_pow,div_eq_mul_inv]
  rfl

theorem entry_balanced (i : Cutoff) (c : ℝ) (hD : 0 < D) (hδ : 0 < δ) :
    Balanced (couplingClock i.y-i.length) D δ i.length i.length (entry i c) := by
  have hp := clockCost_pos hD hδ
  have hn := i.length_pos
  constructor
  · change ‖(0:Lifts.MatrixData)‖ ≤ _
    rw [norm_zero]
    positivity
  rw [deviation,entry_clock,sub_self,abs_zero]
  positivity

theorem Balanced.move (h : Balanced u D δ L L x) (hD : 0 < D) (hδ : 0 < δ)
    (hn : 0 < N) (hl : (4/3)*N ≤ L)
    (hm : ‖kinetic x-kinetic z‖ ≤ D/N)
    (ht : |deviation L x-deviation M z| ≤ D*N^(-δ)) : Balanced u D δ N M z := by
  have hf : 0 < (4/3:ℝ)*N := by positivity
  constructor
  · have hh := norm_add_le (kinetic z-kinetic x) (kinetic x)
    rw [sub_add_cancel,norm_sub_rev] at hh
    refine hh.trans ((add_le_add hm (h.matrix.trans
      (div_le_div_of_nonneg_left (by positivity) hf hl))).trans_eq ?_)
    ring
  have hc := clockCost_pos hD hδ
  have hh := abs_sub_le (deviation M z) (deviation L x) u
  rw [abs_sub_comm (deviation M z) (deviation L x)] at hh
  have hs := Real.rpow_le_rpow_of_nonpos hf hl (neg_nonpos.mpr hδ.le)
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 4/3) hn.le] at hs
  have he : clockCost D δ*(1-(4/3:ℝ)^(-δ)) = D :=
    div_mul_cancel₀ _ (sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg
      (by norm_num) (neg_lt_zero.mpr hδ))).ne'
  refine hh.trans ((add_le_add ht (h.tuned.trans
    (mul_le_mul_of_nonneg_left hs hc.le))).trans_eq ?_)
  linear_combination -(N^(-δ)) * he

end Critical.Trajectory.Body
