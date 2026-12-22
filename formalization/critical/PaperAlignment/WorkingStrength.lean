import PaperAlignment.WorkingOffset

/-! Working parameters in the fixed kinetic cube of the manuscript. -/
noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open Trajectory.FirstContact Trajectory.Body Method.Vary
open scoped FixedMass NNReal InnerProductSpace Matrix
set_option maxHeartbeats 890000
set_option maxRecDepth 3200

namespace Working
variable {β L J c g q x₀ r : ℝ} {M D : KineticMatrix}

theorem coupling_range (hM : matrixCube M (1/128))
    (hL : 0 < L) (hg : 0 < g) (hx : |offset L (g^2) M| ≤ 1/4) :
    Real.pi < g*Real.sqrt L ∧ g*Real.sqrt L < 2*Real.pi := by
  have hp := Real.pi_pos
  have hb := det_band hM
  rw [offset_eq] at hx
  have hl := (le_div_iff₀ hL).mp
    (show 3/4 ≤ (2*Real.pi^2/g^2)*Real.sqrt M.det/L by linarith only [abs_le.mp hx])
  have hu := (div_le_iff₀ hL).mp
    (show (2*Real.pi^2/g^2)*Real.sqrt M.det/L ≤ 5/4 by linarith only [abs_le.mp hx])
  rw [div_mul_eq_mul_div _ (g^2) (Real.sqrt M.det),le_div_iff₀ (sq_pos_of_pos hg)] at hl
  rw [div_mul_eq_mul_div _ (g^2) (Real.sqrt M.det),div_le_iff₀ (sq_pos_of_pos hg)] at hu
  constructor
  · rw [← sq_lt_sq₀ hp.le (by positivity),mul_pow,Real.sq_sqrt hL.le]
    linarith only [hu,mul_lt_mul_of_pos_left hb.1 (sq_pos_of_pos hp),sq_pos_of_pos hp]
  · rw [← sq_lt_sq₀ (by positivity) (by positivity),mul_pow,Real.sq_sqrt hL.le]
    linarith only [hl,mul_lt_mul_of_pos_left hb.2 (sq_pos_of_pos hp),sq_pos_of_pos hp]

theorem mass_range (hL : 0 < L) (hJ : 0 ≤ J) (hn : 64*J < L)
    (hg : g*Real.sqrt L ∈ Icc Real.pi (2*Real.pi))
    (hc : |c-1| ≤ J*g^2/(Real.exp (-L))^2) : |c| < 2*Real.exp (2*L) := by
  have hu := pow_le_pow_left₀ (Real.pi_pos.le.trans hg.1) hg.2 2
  rw [mul_pow,Real.sq_sqrt hL.le] at hu
  have hv : g^2*L ≤ 64 := hu.trans ((pow_le_pow_left₀ (by positivity)
    (show 2*Real.pi ≤ 8 by linarith only [Real.pi_le_four]) 2).trans (by norm_num))
  have hm : J*g^2 ≤ 1 := by
    apply le_of_mul_le_mul_right _ hL
    rw [mul_assoc,one_mul]
    linarith only [mul_le_mul_of_nonneg_left hv hJ,hn]
  have hh := hc.trans (div_le_div_of_nonneg_right hm (sq_nonneg _))
  rw [one_div,← Real.exp_nat_mul,← Real.exp_neg, Nat.cast_ofNat, mul_neg,neg_neg] at hh
  have h₀ := abs_add_le (c-1) 1
  rw [sub_add_cancel,abs_one] at h₀
  linarith only [h₀,hh,Real.add_one_le_exp (2*L),hL]

end Working
end Critical.Shield.Prescribed
