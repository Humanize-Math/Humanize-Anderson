import Critical.LinearClock

/-! The exact Riccati flow and its first variation between two
measurements. All errors are charged at the grid points. -/
noncomputable section
namespace Critical.LinearFlow.Compare
open Set MeasureTheory
set_option maxHeartbeats 410000

variable {b v d e c s t : ℝ}

def denom (d b c t : ℝ) := 1 - d*b*(t-c)
def advance (d b c t : ℝ) := b / denom d b c t
def push (d e b v c t : ℝ) := (v + e*b^2*(t-c)) / (denom d b c t)^2

theorem denom_derivative (d b c t : ℝ) :
    HasDerivAt (denom d b c) (-(d*b)) t := by
  simpa only [mul_one] using ((((hasDerivAt_id' t).sub_const c).const_mul (d*b)).const_sub 1)

theorem advance_derivative (h : 0 < denom d b c t) :
    HasDerivAt (advance d b c) (d*(advance d b c t)^2) t := by
  apply HasDerivAt.congr_deriv ((hasDerivAt_const t b).div (denom_derivative d b c t) h.ne')
  unfold advance
  field_simp
  ring

theorem push_derivative (h : 0 < denom d b c t) (v e : ℝ) :
    HasDerivAt (push d e b v c)
      (2*d*advance d b c t*push d e b v c t+e*(advance d b c t)^2) t := by
  have hn := (((hasDerivAt_id' t).sub_const c).const_mul (e*b^2)).const_add v
  apply HasDerivAt.congr_deriv (hn.div ((denom_derivative d b c t).pow 2) (pow_ne_zero _ h.ne'))
  unfold advance push
  field_simp
  ring

theorem advance_start (d b c : ℝ) : advance d b c c = b := by simp [advance,denom]
theorem push_start (d e b v c : ℝ) : push d e b v c c = v := by simp [push,denom]

theorem denom_range (hd : 0 < d) (hb : 0 < b) (hh : d*b*(s-c) ≤ 1/2)
    (ht : t ∈ Icc c s) : 1/2 ≤ denom d b c t ∧ denom d b c t ≤ 1 := by
  rw [denom]
  constructor
  · linarith only [hh,mul_le_mul_of_nonneg_left (sub_le_sub ht.2 (le_refl c))
      (mul_pos hd hb).le]
  exact sub_le_self _ (mul_nonneg (mul_pos hd hb).le (sub_nonneg.mpr ht.1))

theorem flow_range (hd : 0 < d) (hb : 0 < b) (hh : d*b*(s-c) ≤ 1/2)
    (ht : t ∈ Icc c s) : b ≤ advance d b c t ∧ advance d b c t ≤ 2*b := by
  obtain ⟨hl,hu⟩ := denom_range hd hb hh ht
  have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hl
  rw [advance]
  exact ⟨(le_div_iff₀ hp).mpr (mul_le_of_le_one_right hb.le hu),
    (div_le_iff₀ hp).mpr (by linarith only [mul_le_mul_of_nonneg_left hl hb.le])⟩

end Critical.LinearFlow.Compare

