import Critical.FinalTrace

/-! Scale bookkeeping for the trace bound on the last radius
d = exp (−βN), including the damped high-energy shells. -/
noncomputable section
namespace Critical.FinalTrace
open Filter Real
set_option maxHeartbeats 650000

def allowance (β H : ℝ) : ℝ := 2*(2+H+40*exp 2*H*(1/(4*β)+1)+H)

theorem sufficient {N H D β C r : ℝ} (hn : 0 ≤ N) (hh : 0 ≤ H) (hb : 0 < β)
    (hd : 0 ≤ D) (hl : D ≤ exp (2*β*N)) (hr : r ≤ 1) (hc : allowance β H ≤ C) :
    2*(1+cost N H D+r) ≤ C*exp (4*β*N) := by
  let E := exp (4*β*N)
  have he : 1 ≤ E := one_le_exp_iff.mpr (by positivity)
  have hd' : D^2 ≤ E := by
    refine (pow_le_pow_left₀ hd hl 2).trans_eq ?_
    rw [sq,← exp_add,show 2*β*N + 2*β*N = 4*β*N by ring]
  have hN : N ≤ 1/(4*β)*E := by
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    unfold E
    linarith only [add_one_le_exp (4*β*N)]
  have he' : N+1 ≤ (1/(4*β)+1)*E := by
    rw [add_mul,one_mul]
    exact add_le_add hN he
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc (exp_pos _).le)
  change 2*(1+cost N H D+r) ≤ allowance β H * E
  unfold cost allowance
  linarith only [he,hr,mul_le_mul_of_nonneg_left hd' hh,
    mul_le_mul_of_nonneg_left he hh,
    mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 40 * exp 2 * H)]

end Critical.FinalTrace
