import Critical.TransitArcScalarRate

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin LinearFlow Set
set_option maxHeartbeats 320000

variable {N K d e b v R₀ R₁ r t : ℝ}
local notation "H" => Origin.root N

namespace Scalar

theorem jump_price (hn : Wide N) :
    4*((H)^75)^6*(1/N^9+1/N^9)/(1/N)^2/N ≤ 1/N^3 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hx := zero_lt_one.trans_le hh
  have h₀ : 8 ≤ (H)^50 := (by linarith only [hn.2.1] : 8 ≤ H).trans
    (le_self_pow₀ hh (by decide))
  have ha := hundred hp
  generalize he : Origin.root N = A at *
  subst N
  refine le_trans (le_of_eq ?_) ((mul_le_mul_of_nonneg_right h₀
    (show 0 ≤ 1/A^350 by positivity)).trans_eq ?_)
  · field_simp
    ring
  field_simp
  ring

theorem turn {b' v' : ℝ} (hn : Wide N) (hk : K ≤ (H)^75) (h : Range K N d e b)
    (h' : Range K N d e b') (hv : |v| ≤ 1/(H)^25) (hv' : |v'| ≤ 1/(H)^25)
    (hb : |b'-b| ≤ 1/N^9) (ha : |v'-v| ≤ 1/N^9) :
    |clock N d e b' v' - clock N d e b v| ≤ 1/N^3 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 0 < H := by linarith only [hn.2.1]
  have he : 1/(H)^25 = (H)^75*(1/N) := by
    field_simp
    linear_combination -(hundred hp)
  have hc : K*N ≤ (H)^75/(1/N) := by
    rw [one_div,div_inv_eq_mul]
    exact mul_le_mul_of_nonneg_right hk hp.le
  have hj := jump_bound (h.large.trans hk) h.positive (h.inverse.trans hk) (h.slope.trans hk)
    (one_div_pos.mpr hp) h.regular (h.floor.trans hc) (hv.trans_eq he)
    h'.regular (h'.floor.trans hc) (hv'.trans_eq he)
  rw [clock,clock,← sub_div,abs_div,abs_of_pos hp]
  exact (div_le_div_of_nonneg_right hj hp.le).trans (le_trans (by gcongr) (jump_price hn))

theorem total {L : ℝ} (hn : Wide N) (hl : L ≤ N^2/8) :
    L*(1/N^3) ≤ driftScale N 1 := by
  have hp := zero_lt_one.trans_le hn.1
  have hh : 1 ≤ H := by linarith only [hn.2.1]
  have hx := zero_lt_one.trans_le hh
  refine (mul_le_mul_of_nonneg_right (hl.trans
    (div_le_self (sq_nonneg _) (by norm_num))) (show 0 ≤ 1/N^3 by positivity)).trans ?_
  rw [show N^2*(1/N^3) = 1/N by field_simp;ring,driftScale]
  exact one_div_le_one_div_of_le (by positivity)
    ((pow_le_pow_right₀ hh (show 2 ≤ 100 by decide)).trans_eq (hundred hp))

end Scalar
end Critical.Tangent.Cubic.Feed
