import Critical.TransitArcSourceRate
import Critical.TransitArcSourceTime

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Shield.Alarm.Mass (radiusTime)
set_option maxHeartbeats 260000
variable {N M β σ t z : ℝ}

theorem Wide.small_mean (h : Wide N) : meanSize (Origin.root N) ≤ 1/16 := by
  have hp : 1 ≤ Origin.root N := by linarith only [h.2.1]
  have hr := zero_lt_one.trans_le hp
  unfold meanSize
  exact one_div_le_one_div_of_le (by norm_num)
    ((show 16 ≤ Origin.root N by linarith only [h.2.1]).trans (le_self_pow₀ hp (by decide)))

theorem Wide.small_fee (h : Wide N) (hs : 0 ≤ σ) :
    σ/N ≤ tangentSize (Origin.root N) σ/4 := by
  have hn := zero_lt_one.trans_le h.1
  have hp : 1 ≤ Origin.root N := by linarith only [h.2.1]
  have hr := zero_lt_one.trans_le hp
  have he : Origin.root N^30*4 ≤ N := by
    refine le_trans ?_ (Origin.hundred hn).le
    refine le_trans ?_ (pow_le_pow_right₀ hp (by decide : 31 ≤ 100))
    rw [pow_succ]
    exact mul_le_mul_of_nonneg_left (by linarith only [h.2.1]) (by positivity)
  rw [tangentSize,div_div]
  exact div_le_div_of_nonneg_left hs (by positivity) he

theorem Wide.terminal (h : Wide N) (hs : 0 ≤ σ) (hm : N ≤ M) (he : Early (β/4) M)
    (ht : t ≤ -(2*β)*M) (hz : z ≤ Real.exp (β/2*M)*σ) :
    Real.exp (t - -β*M)*z ≤ tangentSize (Origin.root N) σ/4 := by
  have hx := (he.small _ (le_refl (-(β/4)*M))).trans
    (one_div_le_one_div_of_le (zero_lt_one.trans_le h.1) hm)
  refine (mul_le_mul_of_nonneg_left hz (Real.exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add]
  refine le_trans ?_ (h.small_fee hs)
  rw [show σ/N = 1/N*σ by ring]
  refine mul_le_mul_of_nonneg_right (le_trans ?_ hx) hs
  rw [radiusTime,← Real.exp_nat_mul]
  push_cast
  exact Real.exp_le_exp.mpr (by linarith only [ht])

end Critical.Tangent.Cubic.Feed
