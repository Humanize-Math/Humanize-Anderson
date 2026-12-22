import Critical.ClockShiftPolar

/-! Scale control of the finite-difference remainder before summation. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open PAM4D FixedMass Modes
set_option maxHeartbeats 450000
variable {x y z ρ t b m : ℝ}

theorem absorb_power (hx : 0 ≤ x) :
    Real.exp (-x)*(1+x)^3 ≤ 216*Real.exp (-(x/2)) := by
  have he : 1+x ≤ 6*Real.exp (x/6) := by linarith only [Real.add_one_le_exp (x/6)]
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) he 3)
    (Real.exp_pos (-x)).le).trans_eq ?_
  rw [mul_pow,mul_left_comm,← Real.exp_nat_mul,← Real.exp_add]
  norm_num
  ring_nf

theorem shift_price (hx : 0 ≤ x) (hρ : 0 < ρ) (hr : ρ ≤ 1) (ht : t = ρ^2)
    (hy : 0 ≤ y) (hu : y ≤ 192*t) (hz : |z| ≤ ρ*(x+192)) :
    5*y^2+3*(y+|z|)^3+2048*t*y ≤ 200000000*t*ρ*(1+x)^3 := by
  have hp : 0 < t := by rw [ht]; positivity
  have h₀ : t ≤ ρ := by rw [ht]; nlinarith only [hρ,hr]
  have h₁ : t^2 ≤ t*ρ := by rw [sq]; exact mul_le_mul_of_nonneg_left h₀ hp.le
  have h₂ : t*ρ ≤ t*ρ*(1+x)^3 :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_right hx))
  have h₃ : y^2 ≤ 192^2*(t*ρ*(1+x)^3) := by
    refine (pow_le_pow_left₀ hy hu 2).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (h₁.trans h₂) (by norm_num)
  have h₄ : t*y ≤ 192*(t*ρ*(1+x)^3) := by
    linarith only [mul_le_mul_of_nonneg_left hu hp.le,h₁,h₂]
  have h₅ : y+|z| ≤ 400*ρ*(1+x) := by
    linarith only [hu,h₀,hz,hρ,mul_nonneg hρ.le hx]
  have h₆ := pow_le_pow_left₀ (add_nonneg hy (abs_nonneg z)) h₅ 3
  have h₇ : 0 ≤ t*ρ*(1+x)^3 := by positivity
  rw [ht] at h₃ h₄ h₇ ⊢
  linarith only [h₃,h₄,h₆,h₇]

def correction (x y z t b m : ℝ) :=
  b*κ*(2*(1-cutoff y)+3*shiftedJ x y z)-2*t*m*cutoff y

theorem correction_error (hx : 0 ≤ x) (hρ : 0 < ρ) (hr : ρ ≤ 1) (ht : t = ρ^2)
    (hy : 0 ≤ y) (hu : y ≤ 192*t) (hz : |z| ≤ ρ*(x+192))
    (h₁ : 0 ≤ x+(y+z)) (h₂ : 0 ≤ x+(y-z)) (hm : |m| ≤ 1024) (hb : |b| ≤ 1) :
    |Real.exp (-x)*correction x y z t b m -
      Real.exp (-x)*(b*κ*(y+3*evenSlope x y z)-2*t*m)| ≤
      43200000000*t*ρ*Real.exp (-(x/2)) := by
  have hp : 0 < t := by rw [ht]; positivity
  obtain ⟨hl,hh⟩ := cutoff_error hy
  have he := log_shift hx hy h₁ h₂
  rw [← mul_sub,abs_mul,abs_of_pos (Real.exp_pos _)]
  have heq : correction x y z t b m-(b*κ*(y+3*evenSlope x y z)-2*t*m) =
      b*κ*((2*(1-cutoff y)-y)+3*(shiftedJ x y z-evenSlope x y z))+2*t*m*(1-cutoff y) := by
    unfold correction
    ring
  have h₀ : |b*κ| ≤ 1 := by rw [abs_mul,abs_of_pos κ_pos]; exact
    (mul_le_of_le_one_left κ_pos.le hb).trans κ_le
  have hu' : |correction x y z t b m-(b*κ*(y+3*evenSlope x y z)-2*t*m)| ≤
      5*y^2+3*(y+|z|)^3+2048*t*y := by
    rw [heq]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul (2*t*m),abs_mul (2*t),abs_of_pos (by positivity : 0 < 2*t)]
    have hk := abs_add_le (2*(1-cutoff y)-y) (3*(shiftedJ x y z-evenSlope x y z))
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)] at hk
    refine add_le_add ((mul_le_of_le_one_left (abs_nonneg _) h₀).trans (hk.trans ?_)) ?_
    · linarith only [hl,he]
    · have h := mul_le_mul (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 2*t))
        hh (abs_nonneg _) (by positivity)
      linarith only [h]
  refine (mul_le_mul_of_nonneg_left (hu'.trans (shift_price hx hρ hr ht hy hu hz))
    (Real.exp_pos _).le).trans ?_
  rw [mul_left_comm]
  linarith only [mul_le_mul_of_nonneg_left (absorb_power hx)
    (show 0 ≤ t*ρ by positivity)]

end Critical.TwoLoop.Quadrature

