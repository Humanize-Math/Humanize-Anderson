import Critical.TransitArcLoopAge

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open Origin
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
variable {N σ s r t H x : ℝ}

def angularCost (N σ r t : ℝ) :=
  σ/Origin.root N^107 + σ/Origin.root N^7 * Real.exp (r-t)

theorem angularCost_eq (hn : 0 < N) (σ r t : ℝ) :
    angularCost N σ r t = pairSize N (packet N σ) r t / Origin.root N^3 := by
  have hh : 0 < Origin.root N := by unfold Origin.root;positivity
  rw [angularCost,pairSize,packet,show 1/N = 1/Origin.root N^100 by rw [hundred hn]]
  field_simp
  ring

private theorem angular_absorb (hh : 4000000000 ≤ H) (hs : 0 ≤ σ) (hx : 0 ≤ x) :
    8*(σ/H^114 + σ/H^66*x) + 33554432*(σ/H^111) + 32*(σ/H^136 + σ/H^88*x) ≤
      σ/H^107 + σ/H^7*x := by
  have hu : 1 ≤ H := by linarith only [hh]
  have hp := zero_lt_one.trans_le hu
  have he (m n : ℕ) (h : m ≤ n) : σ/H^n ≤ σ/H^m :=
    div_le_div_of_nonneg_left hs (by positivity) (pow_le_pow_right₀ hu h)
  have hc : 33554472 ≤ H^4 := (show 33554472 ≤ H by linarith only [hh]).trans
    (le_self_pow₀ hu (by decide))
  have hd : 40 ≤ H^4 := (show 40 ≤ H by linarith only [hh]).trans (le_self_pow₀ hu (by decide))
  have hv : 33554472*(σ/H^111) ≤ σ/H^107 :=
    (mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ σ/H^111)).trans_eq (by field_simp;ring)
  have hw : 40*(σ/H^11) ≤ σ/H^7 :=
    (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ σ/H^11)).trans_eq (by field_simp;ring)
  linarith only [hv,mul_le_mul_of_nonneg_right hw hx,
    he 111 114 (by decide),he 111 136 (by decide),
    mul_le_mul_of_nonneg_right (he 11 66 (by decide)) hx,
    mul_le_mul_of_nonneg_right (he 11 88 (by decide)) hx]

local notation "R" => Origin.root N
def reach (N s : ℝ) := 1/(s*Origin.root N^22)

theorem Wide.angular_pay (hn : Wide N) (hs : 0 ≤ σ) (ht : 0 < s) (r t : ℝ) :
    2*(4*(thirdCost N σ r t*s)/reach N s + (256*(σ/(R)^89)*s^3)*128^2*(4*reach N s) +
      2*(8*s)*(thirdCost N σ r t*s)) ≤ angularCost N σ r t*s^2 := by
  have hh : 0 < R := by linarith only [hn.2.1]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (angular_absorb hn.2.1 hs (Real.exp_pos (r-t)).le) (sq_nonneg s))
  unfold thirdCost reach
  field_simp
  ring

theorem Wide.reach_one (hn : Wide N) (ht : 0 < s) (hu : s ≤ 1/N) :
    1 ≤ reach N s ∧ s ≤ 1/16 := by
  have hh : 16 ≤ R := by linarith only [hn.2.1]
  have hp : 1 ≤ R := by linarith only [hh]
  have he := hundred (zero_lt_one.trans_le hn.1)
  have h₀ : (R)^22 ≤ N := (pow_le_pow_right₀ hp (by decide : 22 ≤ 100)).trans_eq he
  have h₁ : 16 ≤ N := (hh.trans (le_self_pow₀ hp (by decide))).trans h₀
  refine ⟨?_,hu.trans (one_div_le_one_div_of_le (by norm_num) h₁)⟩
  rw [reach,le_div_iff₀ (by positivity),one_mul]
  exact (le_div_iff₀ (by positivity)).mp
    (hu.trans (one_div_le_one_div_of_le (by positivity) h₀))

end Critical.Tangent.Cubic.Feed
