import Critical.PivotRadii

/-! The two rounding errors are uniform in the index. In particular
the loss in one block is independent of the total block count. -/
noncomputable section
namespace Critical.Tangent.Radii
open Filter Topology
set_option maxHeartbeats 320000

variable {N A B θ C L t x y g : ℝ} {j k : ℕ}


namespace Fit
variable (h : Fit N A θ)
include h

theorem jump :
    N^θ ≤ Real.exp (step N A θ) ∧ Real.exp (step N A θ) ≤ Real.exp 1*N^θ := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans h.positive),← Real.exp_add]
  exact ⟨Real.exp_le_exp.mpr (by rw [mul_comm];exact h.step_lo),
    Real.exp_le_exp.mpr (by rw [add_comm,mul_comm];exact h.step_hi)⟩

theorem ratio (hi : j < count N A θ) :
    N^θ/2 ≤ radius N A θ (j+1)/radius N A θ j ∧
    radius N A θ (j+1)/radius N A θ j ≤ 2*Real.exp 1*N^θ := by
  have he : Real.exp (phase N A θ (j+1)) =
      Real.exp (step N A θ) * Real.exp (phase N A θ j) := by
    rw [← Real.exp_add,phase,phase,Nat.cast_succ]; ring_nf
  obtain ⟨hp,hq⟩ := h.brackets hi.le
  obtain ⟨hu,hv⟩ := h.brackets hi
  rw [he] at hu hv
  have hn := zero_lt_one.trans h.positive
  constructor
  · rw [le_div_iff₀ (h.pos hi.le)]
    refine le_trans ?_ hu
    exact (mul_le_mul (div_le_div_of_nonneg_right h.jump.1 (by norm_num : (0:ℝ) ≤ 2)) hq
      (h.pos hi.le).le (by positivity)).trans_eq (by ring)
  · rw [div_le_iff₀ (h.pos hi.le)]
    refine hv.trans ((mul_le_mul_of_nonneg_right h.jump.2 (Real.exp_pos _).le).trans ?_)
    exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_left hp
      (by positivity : 0 ≤ 2*Real.exp 1*N^θ))

theorem first :
    Real.exp (-A)*N^(1/100:ℝ)/2 ≤ radius N A θ 0 ∧
    radius N A θ 0 ≤ Real.exp (-A)*N^(1/100:ℝ) := by
  have hh := h.brackets (Nat.zero_le _)
  rw [h.time_zero,Real.exp_add] at hh
  rw [Real.rpow_def_of_pos (zero_lt_one.trans h.positive),mul_one_div]
  exact hh

theorem origin :
    Real.exp (-3*N) ≤ radius N A θ 0 ∧ radius N A θ 0 ≤ Real.exp (-3*A/4) := by
  obtain ⟨hl,hu⟩ := h.brackets (Nat.zero_le _)
  rw [h.time_zero] at hl hu
  have hn := h.positive
  have hp := Real.log_pos hn
  have hh := Real.log_le_sub_one_of_pos (zero_lt_one.trans hn)
  constructor
  · refine le_trans ?_ hl
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul_of_nonneg_left (show 2 ≤ Real.exp 1 by
      linarith only [Real.add_one_le_exp 1]) (Real.exp_pos _).le).trans ?_
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hn,h.high,hp]
  exact hu.trans (Real.exp_le_exp.mpr (by linarith only [hh,h.low,hn]))

end Fit
end Critical.Tangent.Radii
