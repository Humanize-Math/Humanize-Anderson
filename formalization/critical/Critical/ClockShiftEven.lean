import Critical.ClockShiftLog

/-! The symmetric logarithmic shift has an even Taylor remainder at the observation scale. -/
noncomputable section
namespace Critical.TwoLoop.Quadrature
open MeasureTheory Set
set_option maxHeartbeats 450000
variable {x y z : ℝ}

def evenEntry (x y z q : ℝ) :=
  ((q-1)/2*y+(1-q)*q/8*z^2)*Real.exp (-(q*x/2))

def evenSlope (x y z : ℝ) :=
  ∫ q in (0:ℝ)..1, evenEntry x y z q

def shiftedJ (x y z : ℝ) := (halfJ (x+(y+z)) + halfJ (x+(y-z)))/2-halfJ x

theorem entry_error (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 ≤ x+(y+z)) (hn : 0 ≤ x+(y-z)) {q : ℝ} (hq : q ∈ Ioc (0:ℝ) 1) :
    |(integrand (x+(y+z)) q+integrand (x+(y-z)) q)/2-integrand x q-evenEntry x y z q|
      ≤ y^2+(y+|z|)^3 := by
  have ha := integrand_error hx hp hq
  have hb := integrand_error hx hn hq
  rw [add_sub_cancel_left] at ha hb
  have ha' := ha.trans (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_add_le y z).trans_eq (by rw [abs_of_nonneg hy])) 3)
  have hb' := hb.trans (pow_le_pow_left₀ (abs_nonneg _)
    ((abs_sub y z).trans_eq (by rw [abs_of_nonneg hy])) 3)
  have hc : (linearEntry x (y+z) q+linearEntry x (y-z) q)/2-evenEntry x y z q =
      (1-q)*q/8*Real.exp (-(q*x/2))*y^2 := by
    unfold linearEntry evenEntry
    ring
  have hh := hq.1
  have hl := sub_nonneg.mpr hq.2
  have hu : (1-q)*q/8*Real.exp (-(q*x/2)) ≤ 1 :=
    mul_le_one₀ ((div_le_self (by positivity) (by norm_num : (1:ℝ) ≤ 8)).trans
      (mul_le_one₀ (sub_le_self _ hh.le) hh.le hq.2)) (Real.exp_pos _).le
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have he : 0 ≤ (1-q)*q/8*Real.exp (-(q*x/2))*y^2 := by positivity
  rw [abs_le]
  constructor <;> linarith only [abs_le.mp ha',abs_le.mp hb',hc,he,sq_nonneg y,
    mul_le_mul_of_nonneg_right hu (sq_nonneg y)]

theorem log_shift (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hp : 0 ≤ x+(y+z)) (hn : 0 ≤ x+(y-z)) :
    |shiftedJ x y z-evenSlope x y z| ≤ y^2+(y+|z|)^3 := by
  let f (q : ℝ) := (integrand (x+(y+z)) q+integrand (x+(y-z)) q)/2
  have h₁ := integrand_cont (x+(y+z))
  have h₂ := integrand_cont (x+(y-z))
  have hf : Continuous f := (h₁.add h₂).div_const _
  have hh : Continuous (evenEntry x y z) := by unfold evenEntry; fun_prop
  have he (q : ℝ) (hq : q ∈ uIoc (0:ℝ) 1) :
      ‖f q - integrand x q - evenEntry x y z q‖ ≤ y^2+(y+|z|)^3 := by
    rw [uIoc_of_le zero_le_one] at hq
    rw [Real.norm_eq_abs]
    exact entry_error hx hy hp hn hq
  have hz := intervalIntegral.norm_integral_le_of_norm_le_const he
  rw [Real.norm_eq_abs, sub_zero,abs_one,mul_one,
    intervalIntegral.integral_sub ((hf.sub (integrand_cont x)).intervalIntegrable _ _)
      (hh.intervalIntegrable _ _),
    intervalIntegral.integral_sub (hf.intervalIntegrable _ _) ((integrand_cont x).intervalIntegrable _ _)]
    at hz
  unfold shiftedJ evenSlope
  simp_rw [halfJ_eq]
  unfold f at hz
  rwa [intervalIntegral.integral_div,intervalIntegral.integral_add
    (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _)] at hz

end Critical.TwoLoop.Quadrature

